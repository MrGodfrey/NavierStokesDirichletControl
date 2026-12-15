module

public import NavierStokes.Linear.SmoothingFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Early-stage control estimates from physical wave inputs -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing


variable {ι : Type} [Fintype ι] {k : ℕ} {n : ℕ} {D : Domain n} {G : Background n}
  {a b h A B C δ J : ℝ} {ν : ι → ℝ} {f g z : D.Path} {P H U : ι → D.Path}

structure WaveInput (D : Domain n) (a b : ℝ) (ν : ι → ℝ) (k : ℕ) (A B : ℝ)
    (f g z : D.Path) (P H U : ι → D.Path) : Prop where
  slow : ∀ i, CompactJet a b k A (P i)
  fast : ∀ i, CompactJet a b (k+1) A (H i)
  profile : ∀ i, ∃ V : ℝ → D.VelocityFour, CompactJet a b 1 B V ∧
    ∀ t, ⇑(V t) =ᵐ[D.bulk] U i t
  force : ∀ t ∈ Ioo a b, f t - g t = z t + loads ν P H t
  mean : ∀ t ∈ Ioo a b, ∀ w : D.VGraph, ⟪z t,D.massInclusion w⟫ =
    -(∑ i, stress w (U i t) (U i t) / 2)


variable {v : ℝ → D.VGraph} {s : ℝ}

theorem WaveInput.quadratic (hw : WaveInput D a b ν k A B f g z P H U)
    (hv : ContDiffOn ℝ ∞ (v ∘ reflect a s) (Ioo a b))
    (hj : ∀ t ∈ Ioo a b, JetBound (k+1) (v ∘ reflect a s) t J)
    (i j : ι) :
    Amplitude a b 1 (2^1*((n:ℝ)*(2^1*B*B))*J) (tensorPair a s U v i j) := by
  obtain ⟨V,hV,heV⟩ := hw.profile i
  obtain ⟨W,hW,heW⟩ := hw.profile j
  have hq := CompactJet.product_applied (E := D.VelocityFour) (G := D.VGraph)
    (C := (n:ℝ)) hV hW hv (fun t ht => (hj t ht).lower (by omega))
    (stressDual D) (by positivity) (stressDual_bound (D := D))
  have he : tensorPair a s U v i j =
      fun t => stressDual D (V t) (W t) ((v ∘ reflect a s) t) :=
    funext fun t => (stressDual_eq _ (heV t) (heW t)).symm
  rw [he]
  exact hq

def waveCost (n m k : ℕ) (δ A B J : ℝ) :=
  2 * m * δ^(2*k) * (2^(k+1)*A*J) + (m:ℝ)^2 * δ^2 * (2^1*((n:ℝ)*(2^1*B*B))*J)

theorem WaveInput.test (hw : WaveInput D a b ν k A B f g z P H U)
    (hν : Separated ν δ) (ha : a ≤ b) (hl : b-a ≤ 1)
    (hA : 0 ≤ A) (hJ : 0 ≤ J)
    (hv : ContDiffOn ℝ ∞ (v ∘ reflect a s) (Ioo a b))
    (hj : ∀ t ∈ Ioo a b, JetBound (k+1) (v ∘ reflect a s) t J)
    (hgrad : ∀ t ∈ Ioo a b, ∃ R, 0 ≤ R ∧ ∀ i, ∀ᵐ x ∂D.bulk,
      ‖(v (reflect a s t)).val.snd i x‖ ≤ R) :
    Captured a b (profileTest D a s f g (modes ν U) v) (waveCost n (Fintype.card ι) k δ A B J) := by
  have h₁ (i) : Amplitude a b k (2^(k+1)*A*J) (modePair a s P v i) := by
    have h := (hw.slow i).bulk hv (fun t ht => (hj t ht).lower (Nat.le_succ _))
    refine ⟨h.smooth,h.support,fun t ht => (h.bound t ht).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) hA) hJ
  have h₂ (i) : Amplitude a b (k+1) (2^(k+1)*A*J) (modePair a s H v i) :=
    (hw.fast i).bulk hv hj
  have h₃ := hw.quadratic hv hj
  have hn : 0 ≤ 2^1*((n:ℝ)*(2^1*B*B))*J := by
    rw [mul_assoc (2^1) B,← sq]
    positivity
  refine (family_bound ha hl hν (by positivity) hn h₁ h₂ h₃).congr ?_
  intro t ht
  obtain ⟨R,hR,hr⟩ := hgrad t ht
  exact (expand hν.injective hR hr (hw.force t ht) (hw.mean t ht _)).symm


theorem wave_profile [NeZero n] (D : Domain n) (G : Background n) (hd : n=2 ∨ n=3)
    (p q : ℝ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {a h : ℝ}, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 →
    ∀ {ι : Type} [Fintype ι] {ν : ι → ℝ} {δ A B : ℝ} {f g z : D.Path} {P H U : ι → D.Path},
      WaveInput D a (a+3*h/4) ν k A B f g z P H U → Separated ν δ → 0 ≤ A →
      ProfileTests D G a h f g (modes ν U)
        (waveCost n (Fintype.card ι) k δ A B (C * (h/8)⁻¹^N)) := by
  obtain ⟨C,hC,N,hN⟩ := adjoint_time_bound D G p q (k+1)
  obtain ⟨R,hR,M,hM⟩ := adjoint_gradient D G hd p q
  refine ⟨C,hC,N,?_⟩
  intro a h ha hb hh ι _ ν δ A B f g z P H U hw hν hA y v l hy hv
  have ht := hh.1
  have hc := zero_lt_one.trans_le hC
  have hr := zero_lt_one.trans_le hR
  have hs : ContDiffOn ℝ ∞ (v ∘ reflect a (a+7*h/8)) (Ioo a (a+3*h/4)) := by
    apply (hv.time_smooth D.massInclusion_compact D.massInclusion_injective
      (G.reversed_smooth D _ _)).comp
    · exact (contDiff_const.sub contDiff_id).contDiffOn
    intro t h
    unfold reflect
    constructor <;> linarith [h.1,h.2]
  have cap := hw.test hν (by linarith) (by linarith [hh.2]) hA (by positivity)
    hs (hN ha hb hh hy hv) (fun t ht => ⟨R*(h/8)⁻¹^M,by positivity,hM ha hb hh hy hv t ht⟩)
  exact ⟨cap.1,(le_abs_self _).trans cap.2⟩

end Smoothing
end NavierStokes.Linear
