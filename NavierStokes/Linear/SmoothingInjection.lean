module

public import NavierStokes.Linear.SmoothingMean
public import NavierStokes.Stress.OscAdmissible
import Mathlib.Tactic.Ring

/-! # Heat operator on the actual modulated scalar control -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing

open Stress Stress.Line Stress.Osc Stress.Smooth
variable {n : ℕ} {D : Domain n} {I : Set ℝ} {Q : Set (Point n)} {j : Fin n}
    {ι : Type} (m : ι → ℕ) (δ : ℝ)

def freq (i : ι) := (m i : ℝ)/δ^2

theorem pulse_eval (i : ι) (t : ℝ) (x : Point n) :
    ev (t,x) (pulseFactor m δ i) = Real.cos (freq m δ i * t) := by
  change Real.cos ((m i:ℝ) * (t / δ^2)) = _
  unfold freq
  ring_nf

theorem pulse_time (i : ι) (t : ℝ) (x : Point n) :
    ev (t,x) (dt n (pulseFactor m δ i)) =
      -(freq m δ i * Real.sin (freq m δ i * t)) := by
  have h := atTime_dt (pulseFactor m δ i) t x
  simp only [atTime,pulse_eval] at h
  exact h.unique (((hasDerivAt_id' t).const_mul (freq m δ i)).cos.congr_deriv (by ring))

theorem pulse_space (i : ι) (l : Fin n) :
    (spatialAxes n).d l (pulseFactor m δ i) = 0 := by
  apply Smooth.ext
  rintro ⟨t,x⟩
  rw [← atTime_deriv]
  have h : atTime (pulseFactor m δ i : Smooth (SpaceTime n)) t =
      fun _ => Real.cos (freq m δ i * t) := funext (pulse_eval m δ i t)
  rw [h,map_zero]
  simp

theorem heat_pulse (i : ι) (g : Smooth (SpaceTime n)) :
    scalarHeat (pulseFactor m δ i * g) =
      dt n (pulseFactor m δ i) * g + pulseFactor m δ i * scalarHeat g := by
  simp only [scalarHeat,Osc.dt,D_mul,Axes.d_mul,pulse_space,zero_mul,zero_add,mul_sub,Finset.mul_sum]
  ring

variable [Fintype ι]

theorem heat_sum (f : ι → Smooth (SpaceTime n)) :
    scalarHeat (∑ i, f i) = ∑ i, scalarHeat (f i) := by
  simp only [scalarHeat,map_sum,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n))]

theorem injected_apply (W : ι → Wave D I Q j) (t : ℝ) (x : Point n) :
    atTime (injected m W δ) t x = ∑ i,
      (Real.cos (freq m δ i*t) * atTime (scalarHeat (W i).H) t x -
        (freq m δ i * Real.sin (freq m δ i*t)) * atTime (W i).H t x) := by
  simp only [injected,oscillate,heat_sum,heat_pulse,atTime,map_sum,map_add,map_mul,
    pulse_eval,pulse_time]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem loads_ae (W : ι → Wave D I Q j) (t : ℝ) {P H : ι → D.Path}
    (hp : ∀ i, ⇑(P i t) =ᵐ[D.bulk] fun x => atTime (scalarHeat (W i).H) t x • axis j)
    (hh : ∀ i, ⇑(H i t) =ᵐ[D.bulk] fun x => atTime (W i).H t x • axis j) :
    ⇑(loads (freq m δ) P H t) =ᵐ[D.bulk] fun x => atTime (injected m W δ) t x • axis j := by
  let c := fun i => Real.cos (freq m δ i*t)
  let s := fun i => freq m δ i * Real.sin (freq m δ i*t)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • P i t - s i • H i t),
    ae_all_iff.mpr (fun i => Lp.coeFn_sub (c i • P i t) (s i • H i t)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (P i t)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (s i) (H i t)),
    ae_all_iff.mpr hp,ae_all_iff.mpr hh] with x h h₁ h₂ h₃ h₄ h₅
  refine h.trans ?_
  simp only [Finset.sum_apply,injected_apply,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [h₁ i,Pi.sub_apply,h₂ i,h₃ i,Pi.smul_apply,Pi.smul_apply,h₄ i,h₅ i,sub_smul]
  simp only [c,s,mul_smul]

variable [NeZero n]

theorem physical_input (hd : n=2 ∨ n=3) {a b A B : ℝ} {k : ℕ}
    (W : ι → Wave D (Ioo a b) Q j) (f : Fin n → Smooth (SpaceTime n))
    (p : Smooth (SpaceTime n)) (he : ∀ i, i ≠ j → corrected f W p i = 0)
    {F g : D.Path} {P H U : ι → D.Path}
    (hF : ∀ t, ⇑(F t) =ᵐ[D.bulk] fun x => atTime (scalarBody m W δ f p) t x • axis j)
    (hg : ∀ t, ⇑(g t) =ᵐ[D.bulk] assemble f t)
    (hp : ∀ i t, ⇑(P i t) =ᵐ[D.bulk] fun x => atTime (scalarHeat (W i).H) t x • axis j)
    (hh : ∀ i t, ⇑(H i t) =ᵐ[D.bulk] fun x => atTime (W i).H t x • axis j)
    (hu : ∀ i t, ⇑(U i t) =ᵐ[D.bulk] (W i).A t)
    (hs : ∀ i, CompactJet a b k A (P i)) (hq : ∀ i, CompactJet a b (k+1) A (H i))
    (hw : ∀ i, ∃ V : ℝ → D.VelocityFour, CompactJet a b 1 B V ∧
      ∀ t, ⇑(V t) =ᵐ[D.bulk] U i t) :
    ∃ z, WaveInput D a b (freq m δ) k A B F g z P H U := by
  let z := fun t => F t - g t - loads (freq m δ) P H t
  refine ⟨z,hs,hq,hw,fun t _ => (sub_add_cancel _ _).symm,fun t _ v =>
    corrected_pair hd W f p t (fun i => hu i t) ?_ v⟩
  filter_upwards [Lp.coeFn_sub (F t - g t) (loads (freq m δ) P H t),Lp.coeFn_sub (F t) (g t),
    hF t,hg t,loads_ae m δ W t (fun i => hp i t) (fun i => hh i t)] with x h hk hf hg' hl
  have hb := body_eq m W δ f p he t x
  change assemble (corrected f W p) t x + atTime (injected m W δ) t x • axis j =
    atTime (scalarBody m W δ f p) t x • axis j at hb
  refine h.trans ?_
  rw [Pi.sub_apply,hk,Pi.sub_apply,hf,hg',hl,← hb]
  abel

end Smoothing
end NavierStokes.Linear
