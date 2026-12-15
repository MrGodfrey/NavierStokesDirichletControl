module

public import NavierStokes.BoundaryDirection.WaveEstimate
public import NavierStokes.BoundaryDirection.ScalarStep
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! # Passage from a two-scale estimate to an actual smooth normal control -/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

open Linear NormalWave Domain

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k m n : ℕ} {A B C a h σ δ ε : ℝ} {U E G err : SpaceTime d → Point d}
    {g : SpaceTime d → ℝ} {z : Point d} {Γ : Set (Point d)}
    [Fintype (Index D z)] {S : Patch T z Γ}

theorem WaveEstimate.to_step (W : WaveEstimate D J k A δ U E)
    (hj : J = Icc (a+σ/2) (a+29*h/32))
    (ha : 0 ≤ A) (hc : A ≤ C) (hd : 0 < δ)
    (hg : InteriorControl K a (a+h) g)
    (hjg : ∀ y, JetBound m g y (C*(Real.sqrt δ)⁻¹*δ⁻¹^(2*m)))
    (hw : ∀ t, ∀ x ∈ frontier D.carrier, G (t,x) + err (t,x) + E (t,x) =
      g (t,x) • D.normal x) : Nonempty (WaveStep D K a h σ k m C δ U G err) := by
  subst J
  have hs : A*(Real.sqrt δ)⁻¹ ≤ C*(Real.sqrt δ)⁻¹ :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have ht := mul_le_mul_of_nonneg_right hs (sq_nonneg δ⁻¹)
  have hp := pow_le_pow_left₀ ha hc 2
  have hosc : LinearOscillation D a h σ k C (fun t θ x => W.R₁ θ (t,x)) := by
    refine ⟨?_,fun t θ x _ => ?_,fun t hn θ x hx => W.off₁ θ t hn x hx,
      fun t _ θ j hj => (W.bound t θ j hj).trans hc⟩
    · exact W.linear.comp ((contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
    rw [W.odd θ,Pi.neg_apply]
  refine ⟨⟨E,W.P,_,W.R₂,g,W.smooth,W.pressure,hosc,W.higher,W.off,W.off₂,W.div,
    fun t x hx => (W.speed t x hx).trans hs,fun t x hx => (W.space t x hx).mono ht,
    fun t x hx => (W.time t x hx).trans ht,?_,
    fun t _ => (W.weighted₁ t).trans (mul_le_mul_of_nonneg_right hc hd.le),
    fun t _ => (W.weighted₂ t).trans (mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _)),
    fun t _ => (W.norm₂ t).trans (mul_le_mul_of_nonneg_right hp (by positivity)),
    hg,hjg,hw⟩⟩
  intro t _ x hx
  have he := W.residual 0 contDiff_const t x hx
  rw [zero_add] at he
  exact he

theorem Family.scalar_wall {W : Window a (a+h)}
    (H : Family S W G n B ε) (hd : 0 < δ)
    (ht : tsupport G ⊆ Icc (a+σ) (a+7*h/8) ×ˢ univ)
    (hσ : 0 < σ) (hs : σ ≤ h/12)
    (hg : ∀ t, ∀ x ∈ frontier D.carrier,
      g (t,x) = ⟪D.normal x,G (t,x)⟫ - (Real.sqrt δ)⁻¹ * H.beta δ (t,x))
    {M R : ℝ} {l : ℕ} (X : Blocks T l M R U H.driver)
    (t : ℝ) (x : Point d) (hx : x ∈ frontier D.carrier) :
    G (t,x) + H.error (t,x) + X.field bandTone δ (t,x) = g (t,x) • D.normal x := by
  have he : H.drift (t,x) = project (D.normal x) (G (t,x)) + H.error (t,x) := by
    by_cases hi : t ∈ Icc a (a+h)
    · exact H.wall t hi x hx
    have ho : t ∉ W.span := fun h => hi (Ioo_subset_Icc_self (W.outer h))
    have hv : G (t,x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hi (Icc_subset_Icc
        (by linarith) (by linarith) (ht h).1)
    have hf (i) : (H.driver i).F (t,x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => ho ((H.driver i).support h).1
    simp [Family.drift,average,hf,hv,H.off t ho x (frontier_subset_closure hx)]
  have hw : X.field bandTone δ (t,x) =
      ((Real.sqrt δ)⁻¹ * H.beta δ (t,x)) • (-D.normal x) - H.drift (t,x) :=
    X.wall bandTone hd t hx
  rw [hw,he,hg t x hx,project_apply]
  module

end NavierStokes.BoundaryDirection
