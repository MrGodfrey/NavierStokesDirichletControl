module

public import NavierStokes.Three.ProfileStress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact amplitude scaling for compact profiles -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Linear Linear.Smoothing Stress Stress.Smooth Stress.Line

variable {D : Domain 3} {Q : Set (Point 3)} {I J : Set ℝ}
  {a h N B M : ℝ} {k m : ℕ} {χ : Smooth ℝ}


variable {δ σ : ℝ} {f g : Body}

theorem sameTime (I : Set ℝ) (σ : ℝ) : Retimes I I 0 1 (Smooth.const σ) :=
  ⟨one_ne_zero,fun t _ ht => by simpa using ht⟩

theorem jet_scale {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} {x : E}
    (hu : JetBound k u x B) (hs : ContDiff ℝ ∞ u) (hσ : 0 ≤ σ) :
    JetBound k (σ • u) x (σ*B) := by
  intro j hj
  rw [iteratedFDeriv_const_smul_apply (hs.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg hσ]
  exact mul_le_mul_of_nonneg_left (hu j hj) hσ

theorem full_scale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : SpaceTime 3 → F}
    (hu : Full k u B) (hs : ContDiff ℝ ∞ u) (hσ : 0 ≤ σ) :
    Full k (σ • u) (σ*B) := fun z => jet_scale (hu z) hs hσ

private theorem heat_scale (σ : ℝ) (f : Proto) :
    Osc.scalarHeat (σ • f) = σ • Osc.scalarHeat f := by
  simp only [Osc.scalarHeat,map_smul,smul_sub,Finset.smul_sum]

private theorem sameTime_velocity (W : Wave D I Q 2) (σ : ℝ) :
    ((sameTime I σ).wave W).A = σ • W.A := by
  funext t
  change σ • W.A (0+1*t) = σ • W.A t
  rw [one_mul,zero_add]

private theorem sameTime_pull (σ : ℝ) (f : Proto) :
    pull 0 1 (Smooth.const σ) f = σ • f := by
  apply Smooth.ext
  rintro ⟨t,x⟩
  change σ * f.val (0+1*t,x) = σ * f.val (t,x)
  rw [one_mul,zero_add]

private theorem sameTime_pull_sq (σ : ℝ) (f : Proto) :
    pull 0 1 (Smooth.const σ ^ 2) f = (σ^2) • f := by
  apply Smooth.ext
  rintro ⟨t,x⟩
  change σ^2 * f.val (0+1*t,x) = σ^2 * f.val (t,x)
  rw [one_mul,zero_add]

theorem CompactBounds.amplify {W : Wave D I Q 2} (hw : CompactBounds k B δ W)
    (hσ : 0 ≤ σ) : CompactBounds k (σ*B) δ ((sameTime I σ).wave W) := by
  have he : ((sameTime I σ).wave W).H = σ • W.H := sameTime_pull _ _
  have hv : ((sameTime I σ).wave W).A.uncurry = σ • W.A.uncurry := by
    rw [sameTime_velocity]
    rfl
  constructor
  · rw [hv]
    exact (tsupport_smul_subset_right (fun _ => σ) W.A.uncurry).trans hw.spatial
  · intro j hj
    rw [he,mul_assoc]
    exact full_scale (hw.input j hj) (regular _) hσ
  · intro t x
    rw [he]
    exact jet_scale (hw.slow t x) ((regular _).comp (contDiff_id.prodMk contDiff_const)) hσ
  · intro t x
    rw [sameTime_velocity]
    exact jet_scale (hw.velocity t x) (W.smooth.comp (contDiff_id.prodMk contDiff_const)) hσ
  · rw [hv,mul_assoc]
    exact full_scale hw.gradient W.smooth hσ
  · intro t x
    rw [he,heat_scale,mul_assoc]
    exact jet_scale (hw.heat t x) ((regular _).comp (contDiff_id.prodMk contDiff_const)) hσ
  · intro j hj
    rw [hv,mul_assoc]
    exact full_scale (hw.fullA j hj) W.smooth hσ

theorem CompactData.amplify {J : Type} [Fintype J] {W : J → Wave D I Q 2} {p F : Proto}
    {E : Body} (r : CompactData k B δ f W p F E) (hσ : 0 ≤ σ) {g : Body}
    (hg : ∀ i, g i = (σ^2) • f i) :
    CompactData k (σ*B) δ g ((sameTime I σ).wave ∘ W)
      ((σ^2) • p) ((σ^2) • F) (fun i => (σ^2) • E i) := by
  have hi {u : Proto} (hu : Inside (I ×ˢ Q) u) : Inside (I ×ˢ Q) ((σ^2) • u) := by
    rw [← sameTime_pull_sq]
    exact (sameTime I σ).sq.inside hu
  refine ⟨fun j => (r.wave j).amplify hσ,hi r.pressure,hi r.control,fun i => hi (r.error i),
    ?_,?_,?_⟩
  · intro i
    have he := congrArg (fun u => (σ^2) • u) (r.identity i)
    split_ifs at he ⊢ <;>
      simp only [corrected,Function.comp_apply,Retimes.wave,sameTime_pull_sq,hg,
        map_smul,smul_add,Finset.smul_sum,smul_zero] at he ⊢ <;> exact he
  · rw [mul_pow]
    exact full_scale r.full (regular _) (sq_nonneg _)
  · intro i
    rw [mul_pow,mul_assoc]
    exact full_scale (r.small i) (regular _) (sq_nonneg _)

end NavierStokes.Three
