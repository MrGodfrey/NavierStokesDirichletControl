module

public import NavierStokes.Observability.PressureElliptic
public import NavierStokes.Stokes.FiniteWords
public import NavierStokes.Spaces.TraceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Control of derivative traces by the finite Sobolev norm

Each ordered classical derivative is identified with the corresponding
word in the Sobolev graph. The square of its trace is then estimated
using one further derivative in the bulk.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

open Domain Domain.High Stress

variable {p : Point d → ℝ} {k : ℕ}

theorem dir_sum_sq (p : Point d → ℝ) (x : Point d) :
    (∑ i, ‖dir i p x‖^2) = ‖fderiv ℝ p x‖^2 := by
  have he : ‖gradient p x‖ = ‖fderiv ℝ p x‖ :=
    (toDual ℝ (Point d)).symm.norm_map _
  rw [← he,← real_inner_self_eq_norm_sq,← dir_sum]
  simp only [dir,← inner_gradient_left,Real.norm_eq_abs,sq_abs]
  simp only [sq]

theorem grad_sum_sq (p : Point d → ℝ) (x : Point d) :
    (∑ i, (dir i p x)^2) = ‖gradient p x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← dir_sum]
  simp only [dir,← inner_gradient_left,sq]

theorem sobolev_bulk_word {z : D.sobolev k} (a : Coeff d)
    (hz : ⇑(D.sobolevEmbed k z) =ᵐ[D.bulk] a.val)
    (l : List (Fin d)) (hl : l.length ≤ k) :
    (∫ x, ‖(smoothWord a l).val x‖^2 ∂D.bulk) ≤ ‖z‖^2 := by
  let j : Words d k := ⟨l,hl⟩
  have he := D.smoothWord_ae a l hz (D.sobolev_word k z j)
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z.val j) 2)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards [he] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

theorem trace_energy_components (D : Domain d) (hp : ContDiff ℝ ∞ p) :
    (∫ x, traceEnergy p x ∂D.bulk) = (∫ x, ‖p x‖^2 ∂D.bulk) +
      ∑ i, ∫ x, ‖dir i p x‖^2 ∂D.bulk := by
  have hi (i) : Integrable (fun x => ‖dir i p x‖^2) D.bulk :=
    integrable_bulk D ((dir_smooth hp i).continuous.norm.pow 2)
  have hj := integrable_bulk D (hp.continuous.norm.pow 2)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [dir_sum_sq]
  exact integral_add hj (integrable_bulk D ((hp.continuous_fderiv (by simp)).norm.pow 2))

theorem sobolev_trace_word [NeZero d] (D : Domain d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ} {z : D.sobolev k} (a : Coeff d),
      ⇑(D.sobolevEmbed k z) =ᵐ[D.bulk] a.val →
      ∀ l : List (Fin d), l.length + 1 ≤ k →
      (∫ x, ‖(smoothWord a l).val x‖^2 ∂D.surface) ≤ C * ‖z‖^2 := by
  obtain ⟨C,hC,h⟩ := D.trace_energy_estimate ℝ
  refine ⟨C * (1+d),by positivity,?_⟩
  intro k z a hz l hl
  refine (h _ (Smooth.regular (smoothWord a l))).trans ?_
  rw [trace_energy_components D (Smooth.regular (smoothWord a l)),mul_assoc C]
  have hi (i : Fin d) : (∫ x, ‖dir i (smoothWord a l).val x‖^2 ∂D.bulk) ≤ ‖z‖^2 :=
    sobolev_bulk_word a hz (i :: l) hl
  exact mul_le_mul_of_nonneg_left ((add_le_add
    (sobolev_bulk_word a hz l (Nat.le_of_succ_le hl))
    (Finset.sum_le_sum (fun i _ => hi i))).trans_eq (by simp [add_mul])) hC

theorem sobolev_trace_derivatives [NeZero d] (D : Domain d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z : D.sobolev 3} {p : Point d → ℝ}, ContDiff ℝ ∞ p →
      ⇑(D.sobolevEmbed 3 z) =ᵐ[D.bulk] p → ∀ i j : Fin d,
      (∫ x, ‖dir j p x‖^2 ∂D.surface) ≤ C * ‖z‖^2 ∧
      (∫ x, ‖dir i (dir j p) x‖^2 ∂D.surface) ≤ C * ‖z‖^2 := by
  obtain ⟨C,hC,h⟩ := sobolev_trace_word D
  refine ⟨C,hC,?_⟩
  intro z p hp hz i j
  let a : Coeff d := ⟨p,hp⟩
  exact ⟨h a hz [j] (by simp),h a hz [i,j] (by simp)⟩

end NavierStokes.Observability.Heat
