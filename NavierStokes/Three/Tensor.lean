module

public import NavierStokes.Three.Quadrature
public import NavierStokes.Linear.SmoothingWave
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Quadratic expansion and the mean-subtracted two-angle stress. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

variable [Fintype ι] {ν θ : ι → ℝ} {s t J₀ C : ℝ} {v : ℝ → D.VGraph}
    {f g z : D.Path} {P H U : ι → D.Path} {R : ℝ → D.VGraph →L[ℝ] ℝ}

def modes (ν θ : ι → ℝ) (U : ι → D.Path) : D.Path :=
  fun t => ∑ i, pulseAt ν θ i t • U i t

def loads (ν θ : ι → ℝ) (P H : ι → D.Path) : D.Path :=
  fun t => ∑ i, (pulseAt ν θ i t • P i t - (ν i * sin (ν i*t + θ i)) • H i t)

theorem expand [DecidableEq ι] (hA : 0 ≤ A)
    (hv : ∀ i, ∀ᵐ x ∂D.bulk, ‖(v (reflect a s t)).val.snd i x‖ ≤ A)
    (hf : f t - g t = z t + loads ν θ P H t)
    (hz : ⟪z t,D.massInclusion (v (reflect a s t))⟫ =
      -(∑ i, stress (v (reflect a s t)) (U i t) (U i t) / 2) + R t (v (reflect a s t))) :
    profileTest D a s f g (modes ν θ U) v t =
      family ν θ (modePair a s P v) (modePair a s H v) (tensorPair a s U v) t +
        R t (v (reflect a s t)) := by
  have he := stress_expand hA hv (fun i => U i t) (fun i => pulseAt ν θ i t)
  dsimp only at he
  simp only [profileTest,hf,inner_add_left,hz,loads,sum_inner,inner_sub_left,
    real_inner_smul_left,modes,he,family,modePair,tensorPair]
  have hh (i : ι) : (∑ j, stress (v (reflect a s t)) (U i t) (U j t) *
      (pulseAt ν θ i t * pulseAt ν θ j t - if i = j then 1/2 else 0)) =
      (∑ j, stress (v (reflect a s t)) (U i t) (U j t) *
        (pulseAt ν θ i t * pulseAt ν θ j t)) -
        stress (v (reflect a s t)) (U i t) (U i t) / 2 := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero]
    simp [div_eq_mul_inv]
  have hn (i : ι) : pulseAt ν θ i t * ⟪P i t,D.massInclusion (v (reflect a s t))⟫ -
      ν i * sin (ν i*t+θ i) * ⟪H i t,D.massInclusion (v (reflect a s t))⟫ =
      ⟪P i t,D.massInclusion (v (reflect a s t))⟫ * pulseAt ν θ i t -
      ν i * (⟪H i t,D.massInclusion (v (reflect a s t))⟫ * sin (ν i*t+θ i)) := by ring
  simp_rw [hn,hh,Finset.sum_sub_distrib]
  ring

structure Input (D : Domain 3) (a b : ℝ) (ν θ : ι → ℝ) (k : ℕ) (A B C : ℝ)
    (f g z : D.Path) (P H U : ι → D.Path) (R : ℝ → D.VGraph →L[ℝ] ℝ) : Prop where
  slow : ∀ i, CompactJet a b k A (P i)
  fast : ∀ i, CompactJet a b (k+1) A (H i)
  profile : ∀ i, ∃ V : ℝ → D.VelocityFour, CompactJet a b 1 B V ∧
    ∀ t, ⇑(V t) =ᵐ[D.bulk] U i t
  residual : CompactJet a b 0 C R
  force : ∀ t ∈ Ioo a b, f t - g t = z t + loads ν θ P H t
  mean : ∀ t ∈ Ioo a b, ∀ w : D.VGraph, ⟪z t,D.massInclusion w⟫ =
    -(∑ i, stress w (U i t) (U i t) / 2) + R t w

theorem captured_zero {p : ℝ → ℝ} (hp : Amplitude a b 0 A p)
    (ha : a ≤ b) (hl : b-a ≤ 1) (hA : 0 ≤ A) : Captured a b p A := by
  refine ⟨hp.smooth.continuous.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := A) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa [Real.norm_eq_abs] using hp.bound t ht
  · simp only [timeMeasure,measureReal_def,Measure.restrict_apply_univ]
    change A * volume.real (Ioo a b) ≤ A
    rw [Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr ha)]
    exact mul_le_of_le_one_right hA hl

theorem Input.quadratic (hw : Input D a b ν θ k A B C f g z P H U R)
    (hv : ContDiffOn ℝ ∞ (v ∘ reflect a s) (Ioo a b))
    (hj : ∀ t ∈ Ioo a b, JetBound (k+1) (v ∘ reflect a s) t J₀)
    (i j : ι) :
    Amplitude a b 1 (2^1*((3:ℝ)*(2^1*B*B))*J₀) (tensorPair a s U v i j) := by
  obtain ⟨V,hV,heV⟩ := hw.profile i
  obtain ⟨W,hW,heW⟩ := hw.profile j
  have hq := CompactJet.product_applied (E := D.VelocityFour) (G := D.VGraph)
    (C := (3:ℝ)) hV hW hv (fun t ht => (hj t ht).lower (by omega))
    (stressDual D) (by positivity) (stressDual_bound (D := D))
  have he : tensorPair a s U v i j =
      fun t => stressDual D (V t) (W t) ((v ∘ reflect a s) t) :=
    funext fun t => (stressDual_eq _ (heV t) (heW t)).symm
  rw [he]
  exact hq

theorem Input.test (hw : Input D a b ν θ k A B C f g z P H U R)
    (hν : Phases ν θ δ) (ha : a ≤ b) (hl : b-a ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hJ : 0 ≤ J₀)
    (hv : ContDiffOn ℝ ∞ (v ∘ reflect a s) (Ioo a b))
    (hj : ∀ t ∈ Ioo a b, JetBound (k+1) (v ∘ reflect a s) t J₀)
    (hgrad : ∀ t ∈ Ioo a b, ∃ R, 0 ≤ R ∧ ∀ i, ∀ᵐ x ∂D.bulk,
      ‖(v (reflect a s t)).val.snd i x‖ ≤ R) :
    Captured a b (profileTest D a s f g (modes ν θ U) v)
      (waveCost 3 (Fintype.card ι) k δ A B J₀ + C*J₀) := by
  classical
  have h₁ (i) : Amplitude a b k (2^(k+1)*A*J₀) (modePair a s P v i) := by
    have h := (hw.slow i).bulk hv (fun t ht => (hj t ht).lower (Nat.le_succ _))
    refine ⟨h.smooth,h.support,fun t ht => (h.bound t ht).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) hA) hJ
  have h₂ (i) : Amplitude a b (k+1) (2^(k+1)*A*J₀) (modePair a s H v i) :=
    (hw.fast i).bulk hv hj
  have h₃ := hw.quadratic hv hj
  have hn : 0 ≤ 2^1*((3:ℝ)*(2^1*B*B))*J₀ := by
    rw [mul_assoc (2^1) B,← sq]
    positivity
  have hr := hw.residual.applied hv (fun t ht => (hj t ht).lower (Nat.zero_le _))
  rw [pow_zero,one_mul] at hr
  refine ((family_bound ha hl hν (by positivity) hn h₁ h₂ h₃).add
    (captured_zero hr ha hl (by positivity))).congr ?_
  intro t ht
  obtain ⟨R',hR,hr'⟩ := hgrad t ht
  exact (expand hR hr' (hw.force t ht) (hw.mean t ht _)).symm

end NavierStokes.Three
