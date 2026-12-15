module

public import NavierStokes.Linear.Invertible
public import NavierStokes.Strong.Clock
public import NavierStokes.Potential.Parameter
import Mathlib.Tactic.Abel

/-!
# A smooth one-parameter family of time-dilated solutions
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Strong Stokes

variable {a b : ℝ}

theorem dilation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E} (hB : ContDiff ℝ ∞ B) :
    ∃ P : ℝ → C(Icc a b,E), ContDiff ℝ ∞ P ∧ ∀ c t, P c t = B (dilate a c t) := by
  let f := fun c t => B (dilate a c t)
  have hf : ContDiff ℝ ∞ f.uncurry := by
    apply hB.comp
    unfold dilate
    fun_prop
  exact ⟨Potential.slice (Icc a b) hf,Potential.slice_smooth hf,fun _ _ => rfl⟩

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {i : V →L[ℝ] H} {x : V} {B : ℝ → V →L[ℝ] H} {c : ℝ}

structure Scaled (A : LinearFlow i a b) (B : ℝ → V →L[ℝ] H) (x : V)
    (c : ℝ) (y : Data V H a b) : Prop where
  initial : y.1 = x
  load : ∀ᵐ t ∂timeMeasure a b, c⁻¹ • A.rate y t + A.elliptic y t =
    B (dilate a c t) (A.velocity y t)

theorem scaled_of_data (A : LinearFlow i a b) (P : C(Icc a b,V →L[ℝ] H))
    {y : Data V H a b} (hp : ∀ t, P t = B (dilate a c t)) (hc : 0 < c)
    (he : y = (x,0) + c • response A P y + (1-c) • (0,A.elliptic y)) :
    Scaled A B x c y := by
  rw [response_apply] at he
  have hx : y.1 = x + c • (0 : V) + (1-c) • (0 : V) := congrArg Prod.fst he
  have hf : y.2 = 0 + c • drift A P y + (1-c) • A.elliptic y := congrArg Prod.snd he
  rw [zero_add] at hf
  have hrate : A.rate y = y.2 - A.elliptic y := by
    change A.rate y = y.2 - (y.2 - A.rate y)
    abel
  have hy : c⁻¹ • A.rate y + A.elliptic y = drift A P y := by
    rw [hrate,hf,sub_smul,one_smul,add_sub_assoc,sub_sub_cancel_left,
      smul_add,smul_neg,inv_smul_smul₀ hc.ne',inv_smul_smul₀ hc.ne']
    abel
  refine ⟨by simpa using hx,?_⟩
  filter_upwards [Lp.coeFn_add (c⁻¹ • A.rate y) (A.elliptic y),Lp.coeFn_smul c⁻¹ (A.rate y),
    drift_ae A P y,ae_restrict_mem measurableSet_Ioo] with t h₁ h₂ hm ht
  rw [Pi.add_apply,h₂,Pi.smul_apply] at h₁
  rw [← h₁,hy,hm,path_apply _ _ (Ioo_subset_Icc_self ht),hp]

variable [CompleteSpace V] [CompleteSpace H]

theorem time_family (A : LinearFlow i a b) (hc : IsCompactOperator i)
    (hi : Function.Injective i) (hB : ContDiff ℝ ∞ B) (x : V) :
    ∃ φ : ℝ → Data V H a b, ContDiffAt ℝ ∞ φ 1 ∧
      ∀ᶠ c in 𝓝 (1 : ℝ), Scaled A B x c (φ c) := by
  obtain ⟨P,hP,hp⟩ := dilation (a := a) (b := b) hB
  let G := (ContinuousLinearMap.inr ℝ V _).comp A.elliptic
  have hR := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(Icc a b,V →L[ℝ] H)) (F := Data V H a b →L[ℝ] Data V H a b) (response A)
  obtain ⟨φ,hφ,h⟩ := smooth_change (response A ∘ P) G (hR.comp hP)
    (response_invertible A (P 1) hc hi) (x,0)
  refine ⟨φ,hφ,?_⟩
  filter_upwards [lt_mem_nhds zero_lt_one,h] with c hc' he
  exact scaled_of_data A (P c) (hp c) hc' he

end NavierStokes.Linear
