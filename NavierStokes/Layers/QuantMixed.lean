module

public import NavierStokes.Layers.QuantPairs
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : SpaceTime d}

theorem jet_scale_const {g : SpaceTime d → V} (hg : ContDiff ℝ ∞ g)
    (hb : JetBound k g x B) {a C : ℝ} (hc : ‖a‖ ≤ C) :
    JetBound k (fun z => a • g z) x (C*B) := by
  intro j hj
  change ‖iteratedFDeriv ℝ j (a • g) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (by simp)),norm_smul]
  exact mul_le_mul hc (hb _ hj) (norm_nonneg _) ((norm_nonneg _).trans hc)

theorem ambientHeat_jet (ha : ContDiff ℝ ∞ A.uncurry)
    (hb : JetBound (k+2) A.uncurry x B) :
    JetBound k (ambientHeat A).uncurry x ((1+d:ℝ)*B) := by
  let v : SpaceTime d → Point d := fun z => fderiv ℝ A.uncurry z (1,0)
  have hv : ContDiff ℝ ∞ v := (ha.fderiv_right (by simp)).clm_apply contDiff_const
  have ht (z : SpaceTime d) : deriv (fun t => A t z.2) z.1 = v z :=
    ((ha.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt
      (f := fun r => (r,z.2)) z.1 ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ z.2))).deriv
  let U (i : Fin d) : Flow d := fun t y => fderiv ℝ (A t) y (axis i)
  have hu (i) : ContDiff ℝ ∞ (U i).uncurry := (spatial_smooth ha).clm_apply contDiff_const
  let W (i : Fin d) (z : SpaceTime d) := fderiv ℝ (U i).uncurry z (0,axis i)
  have hw (i) : ContDiff ℝ ∞ (W i) := ((hu i).fderiv_right (by simp)).clm_apply contDiff_const
  have he : (ambientHeat A).uncurry = v - (fun z => ∑ i, W i z) := by
    funext z
    apply congrArg₂ (· - ·) (ht z)
    exact Finset.sum_congr rfl fun i _ => space_differential (hu i) z _
  have hj (i) : JetBound k (W i) x B := by
    have he' : (U i).uncurry = fun z => fderiv ℝ A.uncurry z (0,axis i) :=
      funext fun z => space_differential ha z _
    have h₁ : JetBound (k+1) (U i).uncurry x B := by
      rw [he']
      exact jet_part ha.contDiffAt (by simp [Prod.norm_def,axis]) hb
    exact jet_part (hu i).contDiffAt (by simp [Prod.norm_def,axis]) h₁
  have h₀ : JetBound k v x B := (jet_part ha.contDiffAt (v := (1,0))
    (by simp [Prod.norm_def]) hb).lower (Nat.le_succ _)
  rw [he]
  apply (h₀.sub (sum_jet (C := fun _ => B) hw hj) hv.contDiffAt
    (ContDiff.sum fun i _ => hw i).contDiffAt).mono
  simp [add_mul]

def normalOp (A : Flow d) (t : ℝ) (x : Point d) : Piola.End d :=
  (innerSL ℝ (T.director x)).smulRight (A t x)

theorem normalOp_smooth (ha : ContDiff ℝ ∞ A.uncurry) :
    ContDiff ℝ ∞ (T.normalOp A).uncurry := by
  let L : (Point d →L[ℝ] ℝ) →L[ℝ] Point d →L[ℝ] Piola.End d := ContinuousLinearMap.smulRightL ℝ (Point d) (Point d)
  have hi : ContDiff ℝ ∞ (fun y => innerSL ℝ (T.director y)) :=
    (innerSL ℝ : Point d →L[ℝ] _).contDiff.comp T.director_smooth
  exact (L.contDiff.comp (hi.comp contDiff_snd)).clm_apply ha

theorem normalOp_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Flow d} {B : ℝ}, ContDiff ℝ ∞ A.uncurry →
      OnClosure D k A.uncurry B → OnClosure D k (T.normalOp A).uncurry (C*B) := by
  let L : (Point d →L[ℝ] ℝ) →L[ℝ] Point d →L[ℝ] Piola.End d := ContinuousLinearMap.smulRightL ℝ (Point d) (Point d)
  have hi : ContDiff ℝ ∞ (fun y => innerSL ℝ (T.director y)) :=
    (innerSL ℝ : Point d →L[ℝ] _).contDiff.comp T.director_smooth
  have hL : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := Point d →L[ℝ] ℝ) (F := Point d →L[ℝ] Piola.End d) L
  have hs := hL.comp hi
  obtain ⟨C,hC,h⟩ := fixed_bound D hs k
  refine ⟨2^k*C,by positivity,?_⟩
  intro A B ha hb z hz
  exact (h z hz).clm_apply (hb z hz) (hs.comp contDiff_snd).contDiffOn
    ha.contDiffOn isOpen_univ (mem_univ _)

def slowGrad (A : Flow d) (f : Profile) (δ z θ : ℝ) (t : ℝ) (x : Point d) : Piola.End d :=
  f z θ • fderiv ℝ (T.mainWeight (A t)) x +
    δ • (radialTail f z θ • fderiv ℝ (T.tailWeight (A t)) x) +
    dz (radialTail f) z θ • T.normalOp (fun r => T.tailWeight (A r)) t x

end NavierStokes.Domain.TubeWidth
