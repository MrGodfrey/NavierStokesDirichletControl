module

public import NavierStokes.NormalWave.LocalOp
public import NavierStokes.BoundaryLocal.Jet
import Mathlib.Tactic.Positivity

/-!
# Local bounds for derivatives in space and slow time

Spatial coefficients are allowed to be smooth on just a neighbourhood
of the compact patch. Time translations do not alter their estimates.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A B : ℝ} {k : ℕ} {x : E}

theorem jet_near [LocallyCompactSpace E] {S : Set E} {f : E → F}
    (hc : IsCompact S) (hf : ∀ᶠ x in 𝓝ˢ S, ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝ˢ S, JetBound k f x C := by
  obtain ⟨K,⟨hm,hK⟩,he⟩ := hc.nhdsSet_basis_isCompact.mem_iff.mp hf
  have h (x : E) (hx : x ∈ K) : ContDiffAt ℝ ∞ f x := he hx
  induction k with
  | zero =>
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
      (show ContinuousOn f K from fun x hx => (h x hx).continuousAt.continuousWithinAt)
    refine ⟨max C 0,le_max_right _ _,?_⟩
    filter_upwards [hm] with x hx
    exact JetBound.zero ((hC x hx).trans (le_max_left _ _))
  | succ k ih =>
    obtain ⟨A,hA,ha⟩ := ih
    have hh : ContinuousOn (iteratedFDeriv ℝ (k+1) f) K := fun x hx =>
      ((h x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hh
    refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
    filter_upwards [hm,ha] with x hx hy n hn
    rcases hn.eq_or_lt with rfl|he
    · exact (hB x hx).trans (le_max_right _ _)
    exact (hy n (Nat.le_of_lt_succ he)).trans (le_max_left _ _)

theorem jet_mul {f g : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (h : JetBound k f x A) (h' : JetBound k g x B) :
    JetBound k (fun z => f z * g z) x (2^k * A * B) := by
  have hi : (k : ℕ∞ω) ≠ ∞ := by simp
  obtain ⟨s,he,ho,hs⟩ := mem_nhds_iff.mp
    (((hf.of_le (by simp)).eventually hi).and ((hg.of_le (by simp)).eventually hi))
  have h₁ : ContDiffOn ℝ k f s := fun y hy => (he hy).1.contDiffWithinAt
  have h₂ : ContDiffOn ℝ k g s := fun y hy => (he hy).2.contDiffWithinAt
  intro n hn
  rw [← iteratedFDerivWithin_of_isOpen _ ho hs]
  refine (norm_iteratedFDerivWithin_mul_le h₁ h₂ ho.uniqueDiffOn hs (by exact_mod_cast hn :
    (n : ℕ∞ω) ≤ k)).trans ?_
  refine (Finset.sum_le_sum (g := fun i => (n.choose i : ℝ) * A * B) ?_).trans ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen _ ho hs,iteratedFDerivWithin_of_isOpen _ ho hs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h i
      ((Finset.mem_range_succ_iff.mp hi).trans hn)) (by positivity))
      (h' _ ((Nat.sub_le _ _).trans hn)) (norm_nonneg _) (mul_nonneg (by positivity) h.nonneg)
  rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,
    Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) h.nonneg) h'.nonneg

abbrev Pulse (d : ℕ) := SpaceTime d → ℂ

def static (f : Scalar d) (z : SpaceTime d) : ℂ := f z.2

theorem jet_static {S : Set (Point d)} {f : Scalar d}
    (hc : IsCompact S) (hf : Smooth S f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝ˢ S, ∀ t, JetBound k (static f) (t,x) C := by
  have hs : ∀ᶠ z in 𝓝ˢ ({(0:ℝ)} ×ˢ S), ContDiffAt ℝ ∞ (static f) z := by
    refine eventually_nhdsSet_iff_forall.mpr fun z hz => ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      (hf.filter_mono (nhds_le_nhdsSet hz.2))] with y hy
    exact hy.comp y contDiffAt_snd
  obtain ⟨C,hC,he⟩ := jet_near (isCompact_singleton.prod hc) hs k
  refine ⟨C,hC,eventually_nhdsSet_iff_forall.mpr fun x hx => ?_⟩
  have hm : Tendsto (fun z => ((0:ℝ),z)) (𝓝 x) (𝓝 (0,x)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hm.eventually (he.filter_mono (nhds_le_nhdsSet
    (show (0,x) ∈ ({(0:ℝ)} ×ˢ S) from ⟨rfl,hx⟩)))] with y hy t j hj
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := static f) j (t,0) (0,y)
  simp only [Prod.mk_add_mk,zero_add,add_zero] at h
  rw [← h]
  have eq : (fun z => static f (z + (t,0))) = static f := by
    funext z
    simp [static]
  rw [eq]
  exact hy j hj

theorem jet_part {f : E → F} {v : E} (hf : ContDiffAt ℝ ∞ f x)
    (hv : ‖v‖ ≤ 1) (h : JetBound (k+1) f x A) :
    JetBound k (fun y => fderiv ℝ f y v) x A := by
  intro j hj
  refine (norm_iteratedFDeriv_clm_apply_const (c := v) (hf.fderiv_right (by simp))
    (by simp : (j : ℕ∞ω) ≤ ∞)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (h _ (Nat.succ_le_succ hj))

theorem jet_zero (k : ℕ) (x : E) : JetBound k (fun _ => (0 : F)) x 0 := by
  intro j _
  rcases j with _ | j
  · simp
  simp

end NavierStokes.NormalWave
