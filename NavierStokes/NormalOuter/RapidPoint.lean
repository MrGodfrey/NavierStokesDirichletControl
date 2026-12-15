module

public import NavierStokes.NormalOuter.RapidLayer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Velocity and strain in the normal-control scaling -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}


open Real Layers

variable {c C N : ℝ}

theorem Data.rapid_point
    (h : Data D J k M B U A L W H πA πL πW q)
    (hM : 0 ≤ M) (hB : B ∈ Icc 0 1) (hd : δ ∈ Ioc 0 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hv : ContDiff ℝ ∞ V) {t : ℝ} {x : Point d} (hx : x ∈ D.carrier)
    (hu : D.wallDist x ≤ N ∧ ‖U (t,x)‖ ≤ N ∧ ‖fderiv ℝ (sectionAt U t) x‖ ≤ N)
    (hl : ‖V (t,x)‖ ≤ C*(√δ)⁻¹ * envelope D c δ x ∧
      ‖fderiv ℝ (sectionAt V t) x‖ ≤ C*(√δ)⁻¹ * δ⁻¹ * envelope D c δ x) :
    √δ * ‖(U + velocity δ A L W H + V) (t,x)‖ ≤ N+4*M+C ∧
    √δ * D.wallDist x * ‖fderiv ℝ (sectionAt (U + velocity δ A L W H + V) t) x‖ ≤
      N*(N+4*M)+C*(2/c) ∧
    D.wallDist x^2 * ‖fderiv ℝ (sectionAt (U + velocity δ A L W H + V) t) x -
        (√δ)⁻¹ • oscillating δ A t x‖ ≤
      (N+3*M)*D.wallDist x^2 + C*(2/c)*(2/(c/2))*√δ := by
  have hr : 0 ≤ D.wallDist x := Metric.infDist_nonneg
  have hd₀ := hd.1
  have hs := sqrt_nonneg δ
  have hs' := sqrt_le_one.mpr hd.2
  have ha : √δ * ‖U (t,x)‖ ≤ N :=
    (mul_le_of_le_one_left (norm_nonneg _) hs').trans hu.2.1
  have ha' : √δ * ‖fderiv ℝ (sectionAt U t) x‖ ≤ N :=
    (mul_le_of_le_one_left (norm_nonneg _) hs').trans hu.2.2
  have hj := h.velocity_space hM hB hd t (subset_closure hx)
  have hb {s : ℝ} (h : s ≤ 4*M*B*(√δ)⁻¹) : √δ * s ≤ 4*M := by
    apply (mul_le_mul_of_nonneg_left h hs).trans
    rw [show √δ * (4*M*B*(√δ)⁻¹) = 4*M*B by field_simp]
    exact mul_le_of_le_one_right (by positivity) hB.2
  constructor
  · simp only [Pi.add_apply]
    apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add_left (norm_add_le _ _) _)) hs).trans
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add ha (hb hj.base)) (layer_speed D hc hC hd₀ x hl.1)
  have ht := (section_smooth h.smooth t).differentiable (by simp) x
  have ht' := (section_smooth (h.velocity_smooth δ) t).differentiable (by simp) x
  have ht'' := (section_smooth hv t).differentiable (by simp) x
  have he : sectionAt (U + velocity δ A L W H + V) t =
      sectionAt U t + sectionAt (velocity δ A L W H) t + sectionAt V t := rfl
  rw [he,fderiv_add (ht.add ht') ht'',fderiv_add ht ht']
  obtain ⟨hc₁,hc₂⟩ := layer_strain D hc hC hd₀ x hl.2
  constructor
  · apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg hs hr)).trans
    rw [mul_add]
    apply add_le_add _ hc₁
    rw [mul_comm (√δ),mul_assoc]
    apply mul_le_mul hu.1 _ (by positivity) hN
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hs).trans
      ((mul_add _ _ _).le.trans (add_le_add ha' (hb (jet_diff hj).base)))
  · have hb' := (h.velocity_gradient hM hB hd t (subset_closure hx)).trans
      ((mul_le_of_le_one_right (mul_nonneg (by positivity) hB.1) hd.2).trans
        (mul_le_of_le_one_right (by positivity) hB.2))
    rw [add_sub_right_comm,add_sub_assoc]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans
    rw [mul_add,mul_comm (N+3*M)]
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add hu.2.2 hb')) (sq_nonneg _)) hc₂

end NavierStokes.NormalOuter
