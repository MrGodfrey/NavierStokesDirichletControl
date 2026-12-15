module

public import NavierStokes.Linear.Temporal
import Mathlib.Tactic.Abel

/-! # Smooth dependence on time with an inhomogeneous load

A constant extra coordinate converts the forcing into a time-dependent
off-diagonal coefficient. The compact mass embedding and the equation
on the original coordinates are preserved.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff

noncomputable section

namespace NavierStokes.Linear

namespace Augment

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {i : V →L[ℝ] H} {B : ℝ → V →L[ℝ] H} {f : ℝ → H}

abbrev Plus (V : Type) := WithLp 2 (V × ℝ)

def left (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    V →L[ℝ] Plus V :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ V ℝ

def right (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ℝ →L[ℝ] Plus V :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ V ℝ

def point (x : V) : Plus V := WithLp.toLp 2 (x,1)

def mass (i : V →L[ℝ] H) : Plus V →L[ℝ] Plus H :=
  left H ∘L i ∘L WithLp.fstL 2 ℝ V ℝ + right H ∘L WithLp.sndL 2 ℝ V ℝ

theorem mass_apply (z : Plus V) : mass i z = WithLp.toLp 2 (i z.fst,z.snd) := by
  apply WithLp.ofLp_injective 2
  change (i z.fst + 0,0 + z.snd) = (i z.fst,z.snd)
  rw [add_zero,zero_add]

theorem compact (hi : IsCompactOperator i) : IsCompactOperator (mass i) :=
  ((hi.comp_clm (WithLp.fstL 2 ℝ V ℝ)).clm_comp (left H)).add
    (((isCompactOperator_id (E := ℝ)).comp_clm (WithLp.sndL 2 ℝ V ℝ)).clm_comp (right H))

theorem injective (hi : Function.Injective i) : Function.Injective (mass i) := by
  intro x y he
  rw [mass_apply,mass_apply] at he
  apply WithLp.ofLp_injective 2
  exact Prod.ext (hi (congrArg WithLp.fst he)) (congrArg (fun p : Plus H => p.snd) he)

def drift (B : ℝ → V →L[ℝ] H) (f : ℝ → H) (t : ℝ) : Plus V →L[ℝ] Plus H :=
  mass (B t) + left H ∘L
    (ContinuousLinearMap.smulRightL ℝ (Plus V) H (WithLp.sndL 2 ℝ V ℝ) (f t))

theorem drift_smooth (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (drift B f) :=
  by
    let R : H →L[ℝ] (Plus V →L[ℝ] H) :=
      ContinuousLinearMap.smulRightL ℝ (Plus V) H (WithLp.sndL 2 ℝ V ℝ)
    have hR : ContDiff ℝ ∞ R := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := H) (F := Plus V →L[ℝ] H) R
    have hs : ContDiff ℝ ∞ (fun t => left H ∘L R (f t)) :=
      (contDiff_const (c := left H)).clm_comp (hR.comp hf)
    exact ((contDiff_const.clm_comp (hB.clm_comp contDiff_const)).add contDiff_const).add hs

theorem drift_point (t : ℝ) (x : V) :
    drift B f t (point x) = point (f t + B t x) := by
  rw [drift,add_apply,mass_apply]
  apply WithLp.ofLp_injective 2
  change (B t x + (1 : ℝ) • f t, (1 : ℝ)+0) = (f t+B t x,1)
  rw [one_smul,add_comm (B t x),add_zero]

variable [CompleteSpace H] {a b : ℝ} {w : ℝ → V} {x : V} {d : ℝ → H}

theorem solution (h : Solution i B a b x f w d) :
    Solution (mass i) (drift B f) a b (point x) 0 (point ∘ w) (left H ∘ d) := by
  have hs := h.strong
  refine ⟨congrArg point hs.initial,?_,(left H).comp_memLp' hs.rate,?_,?_⟩
  · exact (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.continuous.comp_continuousOn
      (hs.continuous.prodMk continuousOn_const)
  · intro t ht
    have hm := (hs.rate.mono_measure (Energy.timeMeasure_Ioc_le le_rfl ht.2)).integrable
      (by norm_num)
    rw [Function.comp_apply,mass_apply,mass_apply,Function.comp_def,
      (left H).integral_comp_comm hm]
    apply WithLp.ofLp_injective 2
    change (i (w t), (1:ℝ)) = (i x + ∫ r in Ioc a t, d r, (1:ℝ)+0)
    rw [add_zero,hs.primitive _ ht]
  filter_upwards [hs.equation] with t ht z
  rw [rhs,Pi.zero_apply,zero_add,Function.comp_apply,Function.comp_apply,
    drift_point,mass_apply,WithLp.prod_inner_apply,WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  change (⟪z.fst,w t⟫ + ⟪z.snd,(1:ℝ)⟫) + (⟪i z.fst,d t⟫ + ⟪z.snd,(0:ℝ)⟫) =
    ⟪i z.fst,rhs B f w t⟫ + ⟪z.snd,(1:ℝ)⟫
  rw [inner_zero_right,← ht]
  abel

end Augment

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {i : V →L[ℝ] H} {B : ℝ → V →L[ℝ] H} {f : ℝ → H}
  {a b : ℝ} {w : ℝ → V} {x : V} {d : ℝ → H}

theorem Solution.forced_time_smooth (h : Solution i B a b x f w d)
    (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ w (Ioo a b) :=
  (WithLp.fstL 2 ℝ V ℝ).contDiff.comp_contDiffOn
    ((Augment.solution h).time_smooth (Augment.compact hc) (Augment.injective hi)
      (Augment.drift_smooth hB hf))

end NavierStokes.Linear
