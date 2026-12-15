module

public import NavierStokes.Stress.RotationTail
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

variable {p : Point 3} {T : D.TubeWidth} {a b t δ C κ ε : ℝ}
    {B : Data D (Ioo a b) Q} {U : Field 3}

variable {F : Split B U} (S : B.Layer T a b (mixCorrection F) δ C κ)
    (P : UnitTorque D Q p)

theorem size_scale {A : Point 3 → Point 3} (h : ContDiff ℝ ∞ A) (r : ℝ) (x : Point 3) :
    size (r • A) x = |r| * size A x := by
  rw [size,size,Pi.smul_apply,fderiv_const_smul (h.differentiable (by simp) x),
    norm_smul,norm_smul,Real.norm_eq_abs,mul_add]

theorem quadratic_size {ι : Type} [Fintype ι] (D : Domain 3) (c : FourierSum 3 ι) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ, ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier,
      size (fast c δ t) x ≤ M * δ^2 := by
  choose K hK hk using fun i => (c.trig i).bounded
  choose M hM hm using fun i => size_bound D a b (U := c.F i) (c.smooth i)
  refine ⟨∑ i, K i * M i,Finset.sum_nonneg fun i _ => mul_nonneg (hK i) (hM i),?_⟩
  intro δ t ht x hx
  apply (size_synthesis (fun i => waveWeight c δ i t)
    (A := fun i => c.F i t) (fun i => Regular.slice (c.smooth i) t) x).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [waveWeight,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg δ),mul_assoc,
    mul_comm _ (δ^2)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hk _ _) (hm i t ht x hx) (size_nonneg _ _) (hK i)) (sq_nonneg δ)

theorem repair_size (ht : t ∈ Icc a b) {x : Point 3} (hx : x ∈ closure D.carrier) :
    size (S.R t) x ≤ C*δ := by
  have hm : Continuous (fun y => size (S.R t) y) :=
    (size_joint (U := S.R) S.repair).comp (f := fun y : Point 3 => (t,y)) (continuous_const.prodMk continuous_id)
  exact closure_minimal (t := {y | size (S.R t) y ≤ C * δ}) (fun y hy => S.small t ht y hy)
    (isClosed_le hm continuous_const) hx

structure Bounds (F : Split B U) (P : UnitTorque D Q p) (T : D.TubeWidth) (C κ M : ℝ) : Prop where
  nonneg : 0 ≤ M
  large : C ≤ M
  bg : ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier, size (U t) x ≤ M
  sig : ∀ δ, ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier, size (spinSignal B δ t) x ≤ M
  mix : ∀ δ, ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier, size (fast (mixCorrection F) δ t) x ≤ M * δ^2
  corr : ∀ δ, ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier, size (fast (B.correction P) δ t) x ≤ M * δ^2
  slow : ∀ θ, ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier, ‖slowHeat D (mixCorrection F) t θ x‖ ≤ M
  slow' : ∀ θ, ∀ t ∈ Icc a b, ∀ x ∈ closure D.carrier, ‖slowHeat D (B.correction P) t θ x‖ ≤ M
  torque : ∀ δ, 0 < δ → ∀ S : B.Layer T a b (mixCorrection F) δ C κ, ∀ t ∈ Icc a b,
    ∀ x ∈ closure D.carrier, ‖smallTorque S P t x‖ ≤ M * δ

theorem bounds (F : Split B U) (P : UnitTorque D Q p) (T : D.TubeWidth) (hu : Regular U)
    (C κ : ℝ) : ∃ M, Bounds F P T C κ M := by
  obtain ⟨A,hA,ha⟩ := size_bound D a b hu
  obtain ⟨G,hG,hg⟩ := spinSignal_size B a b
  obtain ⟨J,hJ,hj⟩ := quadratic_size D (mixCorrection F) a b
  obtain ⟨K,hK,hk⟩ := quadratic_size D (B.correction P) a b
  obtain ⟨E,hE,he⟩ := slow_size D (mixCorrection F) a b
  obtain ⟨L,hL,hl⟩ := slow_size D (B.correction P) a b
  obtain ⟨H,hH,hh⟩ := uniform_wall_discrepancy (T := T) (c := mixCorrection F) (κ := κ) B p a b C
  obtain ⟨N,hn⟩ := D.compact_closure.exists_bound_of_continuousOn P.smooth.continuous.continuousOn
  let M := |C| + A + G + J + K + E + L + H*|N|
  have hN := mul_nonneg hH (abs_nonneg N)
  have h₀ := abs_nonneg C
  refine ⟨M,by unfold M; linarith,by unfold M; linarith [le_abs_self C],
    fun t ht x hx => (ha t ht x hx).trans (by unfold M; linarith),
    fun δ t ht x hx => (hg δ t ht x hx).trans (by unfold M; linarith),
    fun δ t ht x hx => (hj δ t ht x hx).trans
      (mul_le_mul_of_nonneg_right (by unfold M; linarith) (sq_nonneg _)),
    fun δ t ht x hx => (hk δ t ht x hx).trans
      (mul_le_mul_of_nonneg_right (by unfold M; linarith) (sq_nonneg _)),
    fun θ t ht x hx => (he θ t ht x hx).trans (by unfold M; linarith),
    fun θ t ht x hx => (hl θ t ht x hx).trans (by unfold M; linarith),?_⟩
  intro δ hδ S t ht x hx
  rw [smallTorque,norm_smul,Real.norm_eq_abs]
  apply (mul_le_mul (hh δ hδ S t ht) ((hn x hx).trans (le_abs_self _)) (norm_nonneg _)
    (mul_nonneg hH hδ.le)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by unfold M; linarith) hδ.le

end
end NavierStokes.Stress.Rotation
