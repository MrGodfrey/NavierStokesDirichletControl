module

public import NavierStokes.Remainder.SlowUnique
public import NavierStokes.Strong.Rescale
public import NavierStokes.Linear.Family
import Mathlib.Tactic.Abel

/-! # Smooth change of speed with non-autonomous coefficients and source -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Remainder

open Strong
open Linear (response response_apply drift drift_ae dilation)

private theorem speed_family {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {z : ℝ → X} {L : ℝ → X →L[ℝ] X} {B : X →L[ℝ] X →L[ℝ] X} {r : ℝ} {x u : X}
    (G : X →L[ℝ] X) (hz : ContDiff ℝ ∞ z) (hL : ContDiff ℝ ∞ L)
    (hs : ‖L 1‖ + 4 * ‖B‖ * r ≤ 1/2) (hx : ‖x‖ ≤ 2*r)
    (h : x = u + z 1 + L 1 x + B x x) :
    ∃ φ : ℝ → X, ContDiffAt ℝ ∞ φ 1 ∧ ∀ᶠ c in 𝓝 (1 : ℝ),
      φ c = u + c • (z c + L c (φ c) + B (φ c) (φ c)) + (1-c) • G (φ c) := by
  let F := fun p : ℝ × X => p.2 -
    (u + p.1 • (z p.1 + L p.1 p.2 + B p.2 p.2) + (1-p.1) • G p.2)
  have hf : ContDiffAt ℝ ∞ F (1,x) := by unfold F; fun_prop
  obtain ⟨φ,hφ,hc,he⟩ := smooth_family hf (fun y => by simp [F,add_assoc]) hs hx h
  refine ⟨φ,hc,?_⟩
  have ht : Tendsto (fun c => (c,φ c)) (𝓝 1) (𝓝 (1,x)) :=
    hφ ▸ tendsto_id.prodMk_nhds hc.continuousAt
  filter_upwards [ht.eventually he] with c hce
  exact sub_eq_zero.mp (hce.mpr rfl)

variable {a b : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H}

private theorem time_forcing (hab : a ≤ b) :
    ∃ L : C(Icc a b,H) →L[ℝ] Strong.Force H a b,
      ∀ W, ⇑(L W) =ᵐ[timeMeasure a b] path hab W := by
  choose F hF hn using fun W : C(Icc a b,H) =>
    norm_dominated hab (0 : Strong.Force ℝ a b) le_rfl (norm_nonneg W)
      (path_continuous hab W).aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa using path_bound hab W t)
  have ha (W Z) : F (W+Z) = F W + F Z := by
    apply Lp.ext
    filter_upwards [hF (W+Z),hF W,hF Z,Lp.coeFn_add (F W) (F Z)] with t h₁ h₂ h₃ h₄
    rw [h₁,h₄,Pi.add_apply,h₂,h₃]
    rfl
  have hs (c : ℝ) (W) : F (c • W) = c • F W := by
    apply Lp.ext
    filter_upwards [hF (c • W),hF W,Lp.coeFn_smul c (F W)] with t h₁ h₂ h₃
    rw [h₁,h₃,Pi.smul_apply,h₂]
    rfl
  let L : C(Icc a b,H) →ₗ[ℝ] Strong.Force H a b := ⟨⟨F,ha⟩,hs⟩
  exact ⟨L.mkContinuous (Real.sqrt (b-a)) (fun W => by
    simpa [L,mul_comm] using hn W),hF⟩

theorem dilate_force (hab : a ≤ b) (hf : ContDiff ℝ ∞ f) :
    ∃ F : ℝ → Strong.Force H a b, ContDiff ℝ ∞ F ∧
      ∀ c, ⇑(F c) =ᵐ[timeMeasure a b] fun t => f (dilate a c t) := by
  obtain ⟨P,hP,hp⟩ := dilation (a := a) (b := b) hf
  obtain ⟨L,hL⟩ := time_forcing (H := H) hab
  refine ⟨L ∘ P,L.contDiff.comp hP,fun c => (hL (P c)).trans ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [path_apply _ _ (Ioo_subset_Icc_self ht),hp]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {i : V →L[ℝ] H} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {A : LinearFlow i a b}
    {c : ℝ} {y : Data V H a b}

structure Scaled (A : LinearFlow i a b) (N : V →L[ℝ] H →L[ℝ] H)
    (B : ℝ → V →L[ℝ] H) (x : V) (f : ℝ → H) (c : ℝ) (y : Data V H a b) : Prop where
  initial : y.1 = x
  load : ∀ᵐ t ∂timeMeasure a b, c⁻¹ • A.rate y t + A.elliptic y t =
    f (dilate a c t) + B (dilate a c t) (A.velocity y t) - N (A.velocity y t) (A.elliptic y t)

theorem scaled_of_data (R : Response A N) (P : C(Icc a b,V →L[ℝ] H))
    (F : Strong.Force H a b) (hp : ∀ t, P t = B (dilate a c t))
    (hf : ⇑F =ᵐ[timeMeasure a b] fun t => f (dilate a c t)) (hc : 0 < c)
    (he : y = (x,0) + c • ((0,F) + response A P y + R.B y y) + (1-c) • (0,A.elliptic y)) :
    Scaled A N B x f c y := by
  rw [response_apply] at he
  have hx : y.1 = x + c • ((0 : V) + 0 + 0) + (1-c) • (0 : V) := congrArg Prod.fst he
  have hh : y.2 = 0 + c • (F + drift A P y + -(R.conv y y)) + (1-c) • A.elliptic y :=
    congrArg Prod.snd he
  rw [zero_add,← sub_eq_add_neg] at hh
  have hrate : A.rate y = y.2 - A.elliptic y := by
    change A.rate y = y.2 - (y.2 - A.rate y)
    abel
  have hy : c⁻¹ • A.rate y + A.elliptic y = F + drift A P y - R.conv y y := by
    rw [hrate,hh,sub_smul,one_smul,add_sub_assoc,sub_sub_cancel_left,
      smul_add,smul_neg,inv_smul_smul₀ hc.ne',inv_smul_smul₀ hc.ne']
    abel
  refine ⟨by simpa using hx,?_⟩
  filter_upwards [Lp.coeFn_add (c⁻¹ • A.rate y) (A.elliptic y),Lp.coeFn_smul c⁻¹ (A.rate y),
    Lp.coeFn_sub (F + drift A P y) (R.conv y y),Lp.coeFn_add F (drift A P y),
    hf,drift_ae A P y,R.conv_eq y y,ae_restrict_mem measurableSet_Ioo]
    with t h₁ h₂ h₃ h₄ hf' hm hv ht
  rw [Pi.add_apply,h₂,Pi.smul_apply] at h₁
  rw [← h₁,hy,h₃,Pi.sub_apply,h₄,Pi.add_apply,hf',hm,hv,path_apply _ _ (Ioo_subset_Icc_self ht),hp]

variable [CompleteSpace V] [CompleteSpace H]

theorem Scaled.evolution (h : Scaled A N B x f c y) (hc : 0 < c) :
    Evolution i N B a (dilate a c b) x f
      (fun t => A.velocity y (dilate a c⁻¹ t))
      (fun t => c⁻¹ • A.rate y (dilate a c⁻¹ t))
      (fun t => A.elliptic y (dilate a c⁻¹ t)) := by
  have hy := A.solution y
  refine ⟨?_,((A.continuous y).comp (dilate_continuous _ _)).continuousOn,
    dilate_memLp hc (Lp.memLp _),?_,?_,dilate_ae hc (A.adjoint y),?_⟩
  · rw [dilate_start]
    exact hy.initial.trans h.initial
  · exact ((Lp.memLp _).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
      (dilate_measure a b hc)
  · intro t ht
    rw [dilate_integral hc ht.1,← h.initial]
    exact hy.primitive _ (dilate_maps a b hc ht)
  · filter_upwards [dilate_ae hc h.load] with t he
    have heq : dilate a c (dilate a c⁻¹ t) = t := by
      simpa only [inv_inv] using dilate_cancel a t (inv_pos.mpr hc)
    rwa [heq] at he

theorem Evolution.time_family {w : ℝ → V} {d g : ℝ → H} {r : ℝ}
    (h : Evolution i N B a b x f w d g) (hc : IsCompactOperator i) (hi : Function.Injective i)
    (R : Response A N) (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f)
    (hs : ‖response A (coefficient hB.continuous.continuousOn)‖ + 4 * bnorm R.B * r ≤ 1/2)
    (hh : ‖h.datum‖ ≤ 2*r) :
    ∃ φ : ℝ → Data V H a b, ContDiffAt ℝ ∞ φ 1 ∧
      ∀ᶠ c in 𝓝 (1 : ℝ), Scaled A N B x f c (φ c) := by
  obtain ⟨P,hP,hp⟩ := dilation (a := a) (b := b) hB
  obtain ⟨F,hF,hf'⟩ := dilate_force A.ordered hf
  have he : P 1 = coefficient hB.continuous.continuousOn := by
    apply ContinuousMap.ext
    intro t
    rw [hp,dilate_one]
    rfl
  have hf₁ : ⇑(F 1) =ᵐ[timeMeasure a b] f := by simpa only [dilate_one] using hf' 1
  let Z := fun c => ((0,F c) : Data V H a b)
  have hz : ContDiff ℝ ∞ Z := contDiff_const.prodMk hF
  have hL : ContDiff ℝ ∞ (response A ∘ P) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := C(Icc a b,V →L[ℝ] H)) (F := Data V H a b →L[ℝ] Data V H a b) (response A)).comp hP
  rw [← he] at hs
  have hd : h.datum = (x,0) + Z 1 + response A (P 1) h.datum + R.B h.datum h.datum := by
    rw [he,show (x,0) + Z 1 = (x,F 1) by simp [Z]]
    exact h.datum_fixed hc hi R hB.continuous.continuousOn hf₁
  obtain ⟨φ,hφ,hc'⟩ := speed_family (Response.G (A := A)) hz hL hs hh hd
  refine ⟨φ,hφ,?_⟩
  filter_upwards [lt_mem_nhds zero_lt_one,hc'] with c hc heq
  exact scaled_of_data R (P c) (F c) (hp c) (hf' c) hc heq

end NavierStokes.Remainder
