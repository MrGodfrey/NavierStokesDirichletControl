module

public import NavierStokes.Stress.RotationTrace
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

open Layers Osc

variable {p : Point 3} (B : Data D I Q)

def phasePair (i j : Index) := spinPhase (tone i) (tone j) i.2 j.2

theorem phasePair_trig (i j : Index) : Trig (phasePair i j) := spinPhase_trig _ _ _ _

def Data.weight (p : Point 3) (t : ℝ) (i j : Index) :=
  ev t (B.α i.1) * ev t (B.α j.1) * pairing D p
    (φmode (B.M i.1) i.2) (φmode (B.M j.1) j.2)

theorem Data.weight_integral (p : Point 3) (t : ℝ) (i j : Index) :
    B.weight p t i j = ∫ x, ⟪(B.W i).A t x,field p x⟫ *
      D.surfaceDiv ((B.W j).A t) x ∂D.surface := by
  rw [weight,pairing,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [D.ae_boundary] with x hx
  rw [(B.trace i t x hx).1,(B.trace j t x hx).2,real_inner_smul_left,inner_gradient_left,act]
  ring

theorem Data.weight_zero (p : Point 3) {t : ℝ} (hz : ∀ i, (B.W i).A t = 0) (i j : Index) :
    B.weight p t i j = 0 := by simp [B.weight_integral,hz]

theorem Data.diagonal (T : D.TubeWidth) (hp : p ∈ tangentMotions D field)
    (t : ℝ) (k : Bool) :
    (∑ i : Bool, ∑ j : Bool, avg (phasePair (k,i) (k,j)) * B.weight p t (k,i) (k,j)) =
      ev t (B.α k) ^ 2 * ((Area.surfaceScale 3 : ℝ) * (B.M k).moment T (freq k) p) := by
  rw [← spinPhase_sum (B.M k) T (freq_pos k) hp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [phasePair,tone,weight]
  ring

theorem Data.total (T : D.TubeWidth) (hp : p ∈ tangentMotions D field) (t : ℝ) :
    (∑ i, ∑ j, avg (phasePair i j) * B.weight p t i j) =
      ∑ k, ev t (B.α k) ^ 2 * ((Area.surfaceScale 3 : ℝ) * (B.M k).moment T (freq k) p) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [← B.diagonal T hp t]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single k]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro l _
    exact mul_eq_zero_of_left (spinPhase_off (freq_pos k) (freq_pos j)
      (fun h => hj (freq_inj h.symm)) i l) _
  simp

def Data.pulseMoment (p : Point 3) (t θ : ℝ) : ℝ :=
  (∑ ij : Index × Index, phasePair ij.1 ij.2 θ * B.weight p t ij.1 ij.2) /
    (Area.surfaceScale 3 : ℝ)

theorem Data.average (hp : p ∈ tangentMotions D field) (h : B.Cancels p f) (t : ℝ) :
    (∑ ij : Index × Index, avg (phasePair ij.1 ij.2) * B.weight p t ij.1 ij.2) /
      (Area.surfaceScale 3 : ℝ) = -moment D f t p := by
  obtain ⟨T⟩ := D.tubeWidth_exists
  rw [Fintype.sum_prod_type,B.total T hp t,← eq_neg_of_add_eq_zero_right (h T t)]
  simp only [mul_left_comm _ (Area.surfaceScale 3 : ℝ),← Finset.mul_sum]
  exact mul_div_cancel_left₀ _ (NNReal.coe_pos.mpr (Area.surfaceScale_pos 3)).ne'


variable (P : UnitTorque D Q p)

def Data.correction (P : UnitTorque D Q p) : FourierSum 3 (Index × Index) where
  F ij t x := (B.weight p t ij.1 ij.2 / (Area.surfaceScale 3 : ℝ)) • P.P x
  g ij θ := -periodicPrimitive (phasePair ij.1 ij.2) θ
  smooth ij := by
    have hs : ContDiff ℝ ∞ (fun t => B.weight p t ij.1 ij.2) :=
      ((regular _).mul (regular _)).mul contDiff_const
    exact ((hs.div_const _).comp contDiff_fst).smul (P.smooth.comp contDiff_snd)
  trig ij := by
    simpa only [neg_one_mul] using (phasePair_trig ij.1 ij.2).primitive_spec.1.scale (-1)

theorem Data.correction_deriv (i : Index × Index) (θ : ℝ) :
    deriv ((B.correction P).g i) θ = avg (phasePair i.1 i.2) - phasePair i.1 i.2 θ :=
  ((phasePair_trig i.1 i.2).primitive_spec.2.2 θ).neg.deriv.trans (neg_sub _ _)

theorem Data.correction_identity (hp : p ∈ tangentMotions D field) (h : B.Cancels p f)
    (t θ : ℝ) (x : Point 3) :
    oscillation (B.correction P) t θ x = -(moment D f t p + B.pulseMoment p t θ) • P.P x := by
  simp only [oscillation,B.correction_deriv]
  simp only [correction,smul_smul,← Finset.sum_smul]
  simp only [← mul_div_assoc,sub_mul,Finset.sum_sub_distrib,← Finset.sum_div,sub_div,
    B.average hp h,pulseMoment]
  rw [neg_add,sub_eq_add_neg]

theorem Data.correction_vanishes {t : ℝ} (hz : ∀ i, (B.W i).A t = 0) (δ : ℝ) :
    fast (B.correction P) δ t = 0 := by
  funext x
  simp [fast_eq,FourierSum.eval,correction,B.weight_zero _ hz]

theorem Data.correction_wall (hQ : Q ⊆ D.carrier) (δ t : ℝ) {x : Point 3}
    (hx : x ∈ frontier D.carrier) : fast (B.correction P) δ t x = 0 := by
  have hz : P.P x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (D.isOpen.frontier_eq ▸ hx : x ∈ closure D.carrier \ D.carrier).2 (hQ (P.inside h)))
  simp [fast_eq,FourierSum.eval,correction,hz]

theorem Data.correction_div (δ t : ℝ) (x : Point 3) :
    Piola.div (fast (B.correction P) δ t) x = 0 := by
  apply synthesis_div _ (A := fun i => (B.correction P).F i t)
    (fun i => Regular.slice ((B.correction P).smooth i) t)
  intro i
  change Piola.div ((_ : ℝ) • P.P) x = 0
  rw [Piola.div,fderiv_const_smul (P.smooth.differentiable (by simp) _),map_smul,
    show Piola.tr _ = 0 from P.div x,smul_zero]

end
end NavierStokes.Stress.Rotation
