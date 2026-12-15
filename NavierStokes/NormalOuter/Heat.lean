module

public import NavierStokes.NormalOuter.Sum
import Mathlib.Tactic.Positivity

/-! # The slow heat operator on a profile at fixed angle -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

def part (v : SpaceTime d) (U : SpaceTime d → Point d) (z : SpaceTime d) :=
  fderiv ℝ U z v

def lap (U : SpaceTime d → Point d) (z : SpaceTime d) :=
  ∑ i, part (0,axis i) (part (0,axis i) U) z

def slow (U : SpaceTime d → Point d) := part (1,0) U - lap U

theorem part_smooth (hU : ContDiff ℝ ∞ U) (v) :
    ContDiff ℝ ∞ (part v U) :=
  (hU.fderiv_right (by simp)).clm_apply contDiff_const

theorem lap_smooth (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (lap U) :=
  ContDiff.sum fun _ _ => part_smooth (part_smooth hU _) _

theorem slow_smooth (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (slow U) :=
  (part_smooth hU _).sub (lap_smooth hU)

theorem part_off (hJ : IsCompact J) (hU : ContDiff ℝ ∞ U) (h : Quiet D J U) (v) :
    Quiet D J (part v U) := by
  apply quiet_closure (part_smooth hU v).continuous
  intro t ht x hx
  have he := quiet_near (z := (t,x)) hJ h ht hx
  simp [part,he.fderiv_eq]

theorem slow_off (hJ : IsCompact J) (hU : ContDiff ℝ ∞ U) (h : Quiet D J U) :
    Quiet D J (slow U) := by
  intro t ht x hx
  rw [slow,Pi.sub_apply,part_off hJ hU h _ t ht x hx,lap,Finset.sum_eq_zero,sub_zero]
  exact fun i _ => part_off hJ (part_smooth hU _) (part_off hJ hU h _) _ t ht x hx

theorem part_smul (r : ℝ) (v) : part v (r • U) = r • part v U := by
  funext z
  simp only [part,fderiv_const_smul_field,Pi.smul_apply,smul_apply]

theorem slow_smul (r : ℝ) : slow (r • U) = r • slow U := by
  funext z
  simp only [slow,Pi.sub_apply,lap,part_smul,Pi.smul_apply,smul_sub,Finset.smul_sum]

theorem slow_jet (hU : ContDiff ℝ ∞ U) {z : SpaceTime d} (h : JetBound (k+2) U z M) :
    JetBound k (slow U) z (M+d*M) := by
  have h₁ : JetBound k (part (1,0) U) z M :=
    jet_part hU.contDiffAt (by simp [Prod.norm_def]) (h.lower (Nat.le_succ _))
  have h₂ : JetBound k (lap U) z (d*M) := by
    apply jet_dsum (f := fun i => part (0,axis i) (part (0,axis i) U))
    · exact fun _ => part_smooth (part_smooth hU _) _
    intro i
    have hv : ‖((0:ℝ),axis (d := d) i)‖ ≤ 1 := by simp [axis,Prod.norm_def]
    exact jet_part (part_smooth hU _).contDiffAt hv (jet_part hU.contDiffAt hv h)
  exact h₁.sub h₂ (part_smooth hU _).contDiffAt (lap_smooth hU).contDiffAt

theorem space_at (hU : ContDiff ℝ ∞ U) (t : ℝ) (x v : Point d) :
    fderiv ℝ (sectionAt U t) x v = fderiv ℝ U (t,x) (0,v) := by
  let i := ContinuousLinearMap.inr ℝ ℝ (Point d)
  have h : HasFDerivAt (fun y : Point d => (t,y)) i x :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact DFunLike.congr_fun (((hU.differentiable (by simp) (t,x)).hasFDerivAt.comp x h).fderiv) v

theorem lap_at (hU : ContDiff ℝ ∞ U) (t : ℝ) {x : Point d} (hx : x ∈ D.carrier) :
    D.vectorLaplace (sectionAt U t) x = lap U (t,x) := by
  rw [D.vectorLaplace_eq _ hx]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y => fderiv ℝ (sectionAt U t) y (axis i)) =
      sectionAt (part (0,axis i) U) t := funext fun y => space_at hU t y _
  rw [he,space_at (part_smooth hU _)]
  rfl

theorem phasePart_smooth (h : ContDiff ℝ ∞ H.uncurry) (v : SpaceTime d) :
    ContDiff ℝ ∞ (Function.uncurry (fun θ => part v (H θ))) := by
  have he : Function.uncurry (fun θ => part v (H θ)) =
      fun z => fderiv ℝ H.uncurry z (0,v) := by
    funext z
    let i := ContinuousLinearMap.inr ℝ ℝ (SpaceTime d)
    have hm : HasFDerivAt (fun y : SpaceTime d => (z.1,y)) i z.2 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact DFunLike.congr_fun (((h.differentiable (by simp) z).hasFDerivAt.comp z.2 hm).fderiv) v
  rw [he]
  exact (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem phaseSlow_smooth (h : ContDiff ℝ ∞ H.uncurry) :
    ContDiff ℝ ∞ (Function.uncurry (fun θ => slow (H θ))) :=
  (phasePart_smooth h _).sub (ContDiff.sum fun _ _ =>
    phasePart_smooth (phasePart_smooth h _) _)

theorem phaseMix_smooth (hU : ContDiff ℝ ∞ U) (h : ContDiff ℝ ∞ H.uncurry) :
    ContDiff ℝ ∞ (Function.uncurry (fun θ => mix U (H θ))) := by
  have he : Function.uncurry (fun θ => adv (H θ) U) =
      fun z => fderiv ℝ H.uncurry z (0,0,U z.2) := by
    funext z
    let i := ContinuousLinearMap.inr ℝ ℝ (SpaceTime d)
    have hm : HasFDerivAt (fun y : SpaceTime d => (z.1,y)) i z.2 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact DFunLike.congr_fun (((h.differentiable (by simp) z).hasFDerivAt.comp z.2 hm).fderiv)
      (0,U z.2)
  have hg : ContDiff ℝ ∞ (Function.uncurry (fun θ => adv (H θ) U)) := by
    rw [he]
    exact (h.fderiv_right (by simp)).clm_apply
      (contDiff_const.prodMk (contDiff_const.prodMk (hU.comp contDiff_snd)))
  exact (((hU.fderiv_right (by simp)).comp contDiff_snd).clm_apply
    (contDiff_const.prodMk h)).add hg

end NavierStokes.NormalOuter
