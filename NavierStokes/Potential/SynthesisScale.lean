module

public import NavierStokes.Potential.SynthesisFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Scaling and splitting the quadratic slip -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {B : Set (Point d)} {a b : ℝ}
  {ι : Type*} [Fintype ι]

theorem WallMode.smooth (P : D.WallMode B I) (i : Fin d) : D.ScalarFamily (P.components i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn P.generated.smooth

theorem WallMode.scale_slip (P : D.WallMode B I) (c : ℝ)
    (i : Fin d) (t : ℝ) {x : Point d} (hx : x ∈ closure D.carrier) :
    D.slip (P.scale c).components i t x = c ^ 2 * D.slip P.components i t x := by
  have he (j) : (P.scale c).components j t = c • P.components j t := rfl
  have hm (k j l) : (P.scale c).components k t x * D.wallDiff j ((P.scale c).components l t) x =
      c ^ 2 * (P.components k t x * D.wallDiff j (P.components l t) x) := by
    rw [he k,he l,wallDiff_smul ((P.smooth l).spatial t) hx,Pi.smul_apply,smul_eq_mul]
    ring
  rw [slip_apply,slip_apply]
  simp_rw [hm,← Finset.mul_sum]
  simp_rw [mul_left_comm (D.normalExtension x _ ) (c ^ 2),← Finset.mul_sum]
  ring

def weightedSlip (D : Domain d) (n : ι → ℕ) (P : ι → D.WallMode B I) : WallComponents d :=
  ∑ l, ((n l : ℝ)⁻¹) • D.slip (P l).components

theorem weightedSlip_smooth (n : ι → ℕ) (P : ι → D.WallMode B I) (i : Fin d) :
    D.ScalarFamily (D.weightedSlip n P i) := by
  rw [weightedSlip,Finset.sum_apply]
  exact ScalarFamily.sum _ fun l =>
    (slip_smooth (P l).smooth i).smooth.const_smul (n l : ℝ)⁻¹

theorem unitSlips_smooth (P : ι → D.WallMode B I) (i : Fin d) :
    D.ScalarFamily (D.unitSlips P i) := by
  rw [unitSlips,Finset.sum_apply]
  exact ScalarFamily.sum _ fun l => slip_smooth (P l).smooth i

theorem WallMode.bound (P : ι → D.WallMode B (Ioo a b)) :
    ∃ C : ℝ, ∀ l t, ∀ x ∈ closure D.carrier, ‖(P l).U t x‖ ≤ C := by
  choose C hC using fun i =>
    (isCompact_Icc (a := a) (b := b) |>.prod D.compact_closure)
      |>.exists_bound_of_continuousOn ((P i).generated.smooth.continuousOn.mono
        (prod_mono (subset_univ _) (Subset.refl _)))
  refine ⟨∑ i, |C i|,?_⟩
  intro i t x hx
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => |C i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  by_cases ht : t ∈ tsupport (P i).U
  · exact (hC i (t,x) ⟨Ioo_subset_Icc_self ((P i).support ht),hx⟩).trans (le_abs_self _)
  · rw [image_eq_zero_of_notMem_tsupport ht,Pi.zero_apply,norm_zero]
    exact abs_nonneg _

def splitModes {J M : ℕ} (P : ι → D.WallMode B I) (e : Fin J ≃ ι × Fin M)
    (n : Fin J → ℕ) (l : Fin J) : D.WallMode B I :=
  (P (e l).1).scale (Real.sqrt (n l) / Real.sqrt M)

theorem splitModes_slip {J M : ℕ} (P : ι → D.WallMode B I)
    (e : Fin J ≃ ι × Fin M) (n : Fin J → ℕ) (hn : ∀ l, 0 < n l) (hM : 0 < M)
    (i : Fin d) (t : ℝ) {x : Point d} (hx : x ∈ closure D.carrier) :
    D.weightedSlip n (splitModes P e n) i t x = D.unitSlips P i t x := by
  have h (l : Fin J) :
      (n l : ℝ)⁻¹ * D.slip (splitModes P e n l).components i t x =
        (M : ℝ)⁻¹ * D.slip (P (e l).1).components i t x := by
    rw [splitModes,WallMode.scale_slip _ _ _ _ hx,div_pow,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    have hl : 0 < (n l : ℝ) := by exact_mod_cast hn l
    field_simp
  simp only [weightedSlip,unitSlips,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h]
  let f := fun z : ι × Fin M => (M : ℝ)⁻¹ * D.slip (P z.1).components i t x
  rw [show (∑ l, (M : ℝ)⁻¹ * D.slip (P (e l).1).components i t x) = ∑ z, f z from
    e.sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  simp only [f,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

omit [Fintype ι] in
theorem splitModes_amplitude {J M : ℕ} (P : ι → D.WallMode B I)
    (e : Fin J ≃ ι × Fin M) (n : Fin J → ℕ) (hn : ∀ l, 0 < n l)
    (hM : 0 < M) {C κ : ℝ} (hC : ∀ l t, ∀ x ∈ closure D.carrier, ‖(P l).U t x‖ ≤ C)
    (he : C / Real.sqrt M ≤ κ) (l : Fin J) (t : ℝ) (x : Point d) (hx : x ∈ closure D.carrier) :
    ‖(splitModes P e n l).U t x‖ / Real.sqrt (n l) ≤ κ := by
  have hl : 0 < (n l : ℝ) := by exact_mod_cast hn l
  have hp := Real.sqrt_pos_of_pos hl
  change ‖(Real.sqrt (n l) / Real.sqrt M) • (P (e l).1).U t x‖ / _ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  calc
    _ = ‖(P (e l).1).U t x‖ / Real.sqrt M := by field_simp
    _ ≤ κ := (div_le_div_of_nonneg_right (hC _ _ _ hx) (Real.sqrt_nonneg _)).trans he

end NavierStokes.Domain
