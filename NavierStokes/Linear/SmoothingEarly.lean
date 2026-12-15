module

public import NavierStokes.Linear.SmoothingStress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Early adjoint tests reduced to the prescribed oscillation -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

variable {n : ℕ} {D : Domain n} {hd : n = 2 ∨ n = 3} {G : Background n}
    {a b s h σ m R M L : ℝ} {x : D.VGraph} {f d g e : ℝ → D.Velocity}
    {w u : ℝ → D.VGraph} {F H : NavierStokes.Force n} {K : Set (Point n)}

set_option maxHeartbeats 600000

open Smoothing

def profileTest (D : Domain n) (a s : ℝ) (f g U : D.Path) (v : ℝ → D.VGraph) (t : ℝ) :=
  ⟪f t - g t,D.massInclusion (v (reflect a s t))⟫ + stress (v (reflect a s t)) (U t) (U t)

def ProfileTests (D : Domain n) (G : Background n) (a h : ℝ) (f g U : D.Path) (L : ℝ) : Prop :=
  ∀ (y : D.VGraph) (v : ℝ → D.VGraph) (l : D.Path), ‖D.massInclusion y‖ = 1 →
    Solution D.massInclusion (G.reversed D a (a+7*h/8)) a (a+7*h/8) y 0 v l →
    Integrable (profileTest D a (a+7*h/8) f g U v) (timeMeasure a (a+3*h/4)) ∧
    (∫ t, profileTest D a (a+7*h/8) f g U v t ∂timeMeasure a (a+3*h/4)) ≤ L

variable {B E : ℝ} {U : D.Path}

theorem ProfileTests.early (hd : n = 2 ∨ n = 3)
    (hp : ProfileTests D G a h f g U L)
    (hh : h ∈ Ioc 0 1) (hf : Continuous f) (hg : Continuous g)
    (hw : ContinuousOn w (Icc a (a+h)))
    (hu : ∀ t ∈ Ioo a (a+3*h/4), ‖U t‖ ≤ B)
    (he : ∀ t ∈ Ioo a (a+3*h/4), ‖D.massInclusion (w t)-U t‖ ≤ E)
    {A : ℝ} (hA : 0 ≤ A)
    (hgrad : ∀ {y : D.VGraph} {v : ℝ → D.VGraph} {l : D.Path}, ‖D.massInclusion y‖ = 1 →
      Solution D.massInclusion (G.reversed D a (a+7*h/8)) a (a+7*h/8) y 0 v l →
      ∀ t ∈ Ioo a (a+3*h/4), ∀ j : Fin n,
        ∀ᵐ x ∂D.bulk, ‖(v (reflect a (a+7*h/8) t)).val.snd j x‖ ≤ A) :
    Early D hd G a h f g w (L + n * A * (2*B+E) * E) := by
  intro y v l hy hv
  let s := a+7*h/8
  let c := a+3*h/4
  let r := n * A * (2*B+E) * E
  have ha : a < c := by unfold c; linarith [hh.1]
  have hc : c ≤ s := by unfold c s; linarith [hh.1]
  have hs : s ≤ a+h := by unfold s; linarith [hh.1]
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr ha
  have hB := (norm_nonneg _).trans (hu z hz)
  have hE := (norm_nonneg _).trans (he z hz)
  have hr : 0 ≤ r := by unfold r; positivity
  have hi : Integrable (residual D hd a s f g w v) (timeMeasure a c) :=
    (residual_cont hd hf hg (hw.mono (Icc_subset_Icc le_rfl hs))
      hv.strong.continuous).integrableOn_Icc.mono_set
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hc))
  obtain ⟨hj,hk⟩ := hp y v l hy hv
  have hr' : Integrable (fun _ => r) (timeMeasure a c) := integrable_const _
  change (∫ t, residual D hd a s f g w v t ∂timeMeasure a c) ≤ L + r
  refine (integral_mono_ae hi (hj.add hr') ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Pi.add_apply,Smoothing.residual,profileTest,sub_eq_add_neg,add_assoc]
    exact add_le_add le_rfl (stress_approx hd hA (hgrad hy hv t ht) (hu t ht) (he t ht))
  simp only [Pi.add_apply]
  rw [integral_add hj hr']
  refine add_le_add hk ?_
  change (∫ _ in Ioo a c, r) ≤ r
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le ha.le]
  exact mul_le_of_le_one_left hr (by unfold c; linarith [hh.2])

theorem profile_cost [NeZero n] (D : Domain n) (G : Background n) (hd : n = 2 ∨ n = 3)
    (p q : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {a h : ℝ}, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 →
    ∀ {f g U : D.Path} {w : ℝ → D.VGraph} {B E L : ℝ},
      ProfileTests D G a h f g U L → Continuous f → Continuous g → ContinuousOn w (Icc a (a+h)) →
      (∀ t ∈ Ioo a (a+3*h/4), ‖U t‖ ≤ B) →
      (∀ t ∈ Ioo a (a+3*h/4), ‖D.massInclusion (w t)-U t‖ ≤ E) →
      Early D hd G a h f g w (L + n * (C * (h/8)⁻¹^N) * (2*B+E) * E) := by
  obtain ⟨C,hC,N,hN⟩ := adjoint_gradient D G hd p q
  refine ⟨C,hC,N,fun {a h} ha hb hh {f g U w B E L} hp hf hg hw hu he => ?_⟩
  have h₁ := zero_lt_one.trans_le hC
  have h₂ := hh.1
  exact hp.early hd hh hf hg hw hu he (by positivity) (hN ha hb hh)

end NavierStokes.Linear
