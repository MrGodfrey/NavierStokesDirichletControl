module

public import NavierStokes.Harmonic.Forward
public import NavierStokes.Remainder.LayerNorm
public import NavierStokes.Remainder.ForceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Concentrated wall forcing and actual linear evolution -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

variable {n : ℕ} {D : Domain n} {G : Background n} {a b t s h B δ K M : ℝ}
    {j : Fin n} {I : Set ℝ} {Q : Set (Point n)} {k : ℕ}

open Layers

variable [NeZero n] {κ : ℝ}

theorem skin_primitive (D : Domain n) (hκ : 0 < κ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {a b δ B : ℝ}, δ ∈ Ioc 0 1 → 0 ≤ B →
      ∀ {F : Force n} (hf : Continuous F),
      (∀ t ∈ Icc a b, ∀ x ∈ D.carrier,
        ‖F (t,x)‖ ≤ B*δ^2 + B*envelope D κ δ x) →
      Primitive (V := D.VGraph) (H := D.Velocity) D.massInclusion δ (L*B*δ*√δ) a b
        (bodySlice D hf) := by
  obtain ⟨C,hC,hc⟩ := D.layer_norms hκ
  obtain ⟨H,hH,hh⟩ := D.hardy_exists
  refine ⟨2*C*(1+H),by positivity,?_⟩
  intro a b δ B hd hB F hf hu
  have hd' := hd.1
  have hs : δ ≤ √δ := Real.le_sqrt_of_sq_le (by nlinarith only [hd.1,hd.2])
  have he : δ^2 ≤ √δ :=
    (pow_le_of_le_one hd.1.le hd.2 (by decide : 2 ≠ (0:ℕ))).trans hs
  refine ⟨(bodySlice_continuous D hf).continuousOn,0,contDiff_const,fun t ht => ?_⟩
  have hm := hc hd.1 (show 0 ≤ B*δ^2 by positivity) hB
    (hf.comp (f := fun y => (t,y)) (continuous_const.prodMk continuous_id)) (hu t ht)
  rw [Pi.zero_apply,show deriv (0 : D.Path) t = 0 by simp]
  refine ⟨by positivity,by rw [norm_zero]; positivity,?_,by rw [norm_zero,mul_zero]; positivity,
    fun v => ?_⟩
  · have hq : ‖bodySlice D hf t‖ ≤ C*(B*δ^2+B*√δ) := by
      rw [bodySlice,Lp.norm_toLp]
      exact hm.1
    linarith only [mul_le_mul_of_nonneg_left hq hd'.le,mul_le_mul_of_nonneg_left he
      (show 0 ≤ C*B*δ by positivity),show 0 ≤ C*B*H*δ*√δ by positivity]
  · rw [sub_zero,real_inner_comm]
    refine (le_abs_self _).trans ((Remainder.force_bound hh hf hm.2 v).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ C*B*δ*H*‖v‖ by positivity),
      show 0 ≤ C*B*δ*√δ*‖v‖ by positivity]

variable {f g : D.Path} {U : Osc.Field n}

theorem trial_plus (h : ContDiff ℝ ∞ U.uncurry)
    (st : Setting (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a b M)
    (hd : δ ∈ Ioc 0 1) (hδ : δ*M ≤ 1/4)
    (hp : Primitive (V := D.VGraph) (H := D.Velocity) D.massInclusion δ K a b g)
    (hk : 0 ≤ K)
    (hG : ∀ t ∈ Icc a b, D.SmoothSolenoidal (G.slice t))
    (ha : U a = 0) (hs : ∀ t ∈ Icc a b, D.SmoothSolenoidal (U t))
    (hz : ∀ t ∈ Icc a b, EqOn (U t) 0 (frontier D.carrier))
    (he : ∀ t ∈ Ioo a b, ∃ p : Point n → ℝ, ContDiff ℝ ∞ p ∧
      ⇑(f t + g t) =ᵐ[D.bulk] fun x => linearForce G U t x + gradient p x) :
    Close (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a b
      0 f (bodySlice D h.continuous) (factor M*K) := by
  obtain ⟨w,d,hw,hh⟩ := linear_solution h hG st.ordered ha hs hz (f := f+g) he
  obtain ⟨v,r,hv,hr⟩ := st.close hd hδ hp (x := 0) (by simpa)
  have hm := hw.sub hv
  rw [sub_zero,add_sub_cancel_right] at hm
  refine ⟨_,_,hm,fun t ht => ?_⟩
  rw [Pi.sub_apply,map_sub,hh t ht,sub_right_comm,sub_self,zero_sub,norm_neg]
  simpa using hr t ht

end NavierStokes.Harmonic
