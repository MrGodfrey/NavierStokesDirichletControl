module

public import NavierStokes.Potential.SynthesisContraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A positive square root for the isotropic stress amplitude -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {a b : ℝ} {q H : WallScalar d}

theorem ScalarFamily.phase (h : D.ScalarFamily H)
    {s : Point d → ℝ} (hs : ContDiff ℝ ∞ s) (N : ℝ) :
    D.ScalarFamily (phasePotential N s H) :=
  ((hs.comp contDiff_snd).contDiffOn.mul h.smooth).const_smul N⁻¹

theorem phasePotential_support (H : WallScalar d) (s : Point d → ℝ) (N : ℝ) :
    tsupport (phasePotential N s H) ⊆ tsupport H := by
  apply closure_mono
  intro t ht h0
  exact ht (by rw [phasePotential,h0,mul_zero,smul_zero])

theorem ScalarFamily.bound (h : D.ScalarFamily H) (hs : tsupport H ⊆ Ioo a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ x ∈ closure D.carrier, |H t x| < C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := b) |>.prod D.compact_closure)
    |>.exists_bound_of_continuousOn (h.smooth.continuousOn.mono
      (prod_mono (subset_univ _) (Subset.refl _)))
  have hp : 0 < |C| + 1 := by linarith [abs_nonneg C]
  refine ⟨_,hp,?_⟩
  intro t x hx
  by_cases ht : t ∈ tsupport H
  · have he : ‖H t x‖ ≤ C := hC (t,x) ⟨Ioo_subset_Icc_self (hs ht),hx⟩
    exact (Real.norm_eq_abs _).symm.trans_lt
      (he.trans_lt (by linarith [le_abs_self C]))
  · rwa [image_eq_zero_of_notMem_tsupport ht,Pi.zero_apply,abs_zero]

theorem ScalarFamily.square (h : D.ScalarFamily q) (hs : tsupport q ⊆ Ioo a b) :
    ∃ H : WallScalar d, D.ScalarFamily H ∧ tsupport H ⊆ Ioo a b ∧
      ∀ t, ∀ x ∈ closure D.carrier, ∀ i, 2 * H t x * D.wallDiff i (H t) x =
        D.wallDiff i (q t) x := by
  obtain ⟨C,_,hC⟩ := h.bound hs
  have hc := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (hs.trans Ioo_subset_Icc_self)
  obtain ⟨χ,_,hχ,_,hsχ,_,_,hw,h1⟩ := smooth_plateau hc isOpen_Ioo hs
  let H : WallScalar d := fun t x => χ t * Real.sqrt (C + q t x)
  have hp t x (hx : x ∈ closure D.carrier) : 0 < C + q t x :=
    by linarith [abs_lt.mp (hC t x hx) |>.1]
  have hH : D.ScalarFamily H :=
    (hχ.comp contDiff_fst).contDiffOn.mul
      (((contDiffOn_const (c := C)).add h.smooth).sqrt (fun p hx => (hp p.1 p.2 hx.2).ne'))
  have ht : tsupport H ⊆ tsupport χ := by
    apply closure_mono
    intro t ht h0
    exact ht (funext fun x => by simp [H,h0])
  refine ⟨H,hH,ht.trans hsχ,?_⟩
  intro t x hx i
  have he : EqOn (H t * H t) ((fun _ => χ t ^ 2 * C) + q t) (closure D.carrier) := by
    intro y hy
    change H t y * H t y = χ t ^ 2 * C + q t y
    rw [← sq,show H t y = χ t * Real.sqrt (C + q t y) from rfl,mul_pow,Real.sq_sqrt (hp t y hy).le]
    by_cases hh : t ∈ tsupport q
    · rw [h1 t (hw hh)]; ring
    · rw [image_eq_zero_of_notMem_tsupport hh,Pi.zero_apply]; ring
  have hd : D.wallDiff i (H t * H t) x = D.wallDiff i ((fun _ => χ t ^ 2 * C) + q t) x := by
    rw [wallDiff,wallDiff,fderivWithin_congr' he hx]
  rw [wallDiff_mul (hH.spatial t) (hH.spatial t) hx,
    wallDiff_add contDiffOn_const (h.spatial t) hx,
    show D.wallDiff i (fun _ => χ t ^ 2 * C) x = 0 by simp [wallDiff],zero_add] at hd
  linarith

theorem pairSlip_target (hd : d < 5) (h : D.ScalarFamily q) (hs : tsupport q ⊆ Ioo a b) :
    ∃ H : WallScalar d, D.ScalarFamily H ∧ tsupport H ⊆ Ioo a b ∧
      ∀ N : ℝ, N ≠ 0 → ∀ i t x, x ∈ frontier D.carrier →
      D.pairSlip N H i t x = D.tangential i q t x +
        (d : ℝ) * N⁻¹ ^ 2 * D.slip (D.surfaceGrad H) i t x := by
  let c := -8 / (4 - ((d : ℝ)-1))
  have hg : D.ScalarFamily (c • q) := h.smooth.const_smul c
  have ht : tsupport (c • q) ⊆ Ioo a b :=
    (tsupport_smul_subset_right (fun _ => c) q).trans hs
  obtain ⟨H,hH,hS,he⟩ := hg.square ht
  refine ⟨H,hH,hS,?_⟩
  intro N hN i t x hx
  rw [pairSlip_expansion hN hH hx]
  congr 1
  have hd' : (d : ℝ) < 5 := by exact_mod_cast hd
  have hn : 4 - ((d : ℝ)-1) ≠ 0 := by linarith
  have e := he t x (frontier_subset_closure hx) i
  rw [Pi.smul_apply,wallDiff_smul (h.spatial t) (frontier_subset_closure hx)] at e
  change _ = D.wallDiff i (q t) x
  unfold c at e
  field_simp at e
  linarith

end NavierStokes.Domain
