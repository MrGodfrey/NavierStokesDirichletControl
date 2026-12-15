module

public import NavierStokes.BoundaryDirection.InnerOrderSum
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {B M δ c H L : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K} {x : Point d} {F G : SpaceTime d → Point d} {f : Profile}
    {I : Set ℝ} {s : T.Sample I} {V W : Point d} {p : ℝ × ℝ}


namespace Blocks

theorem inner_order (T : D.TubeWidth) (a : ι → Tone) (M : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ {J : Set ℝ} {K : Set (Point d)} {k : ℕ} {B : ℝ}
        {U : SpaceTime d → Point d} {v : ι → Driver D J K} (X : Blocks T k M B U v),
      3 ≤ k → B ≤ 1 → ∀ {I : Set ℝ} (s : T.Sample I),
        ‖slope v a s‖ ≤ C*B*(Real.sqrt s.δ)⁻¹*Real.exp (-c*s.z) ∧
        |⟪T.inward s.x,X.innerLayer a s.δ (s.t,s.x)⟫| ≤ C*B*Real.sqrt s.δ*Real.exp (-c*s.z) ∧
        ‖X.nonlinear a s.δ (s.t,s.x)‖ ≤ C*B^2*Real.exp (-c*s.z) ∧
        (∀ w, ‖fderiv ℝ (sectionAt (X.innerLayer a s.δ) s.t) s.x w -
            (s.δ⁻¹ * ⟪T.inward s.x,w⟫) • slope v a s‖ ≤
            C*B*(Real.sqrt s.δ)⁻¹*Real.exp (-c*s.z)*‖w‖) ∧
        (∀ w, ‖fderiv ℝ (sectionAt (X.nonlinear a s.δ) s.t) s.x w‖ ≤
            C*B^2*s.δ⁻¹*Real.exp (-c*s.z)*‖w‖) ∧
        ‖X.innerLayer a s.δ (s.t,s.x)‖ ≤ C*B*(Real.sqrt s.δ)⁻¹*Real.exp (-c*s.z) := by
  have h₁ : ∀ᶠ p in rates, ∀ i, InnerSlope.Line T (a i) p :=
    eventually_all.mpr fun i => InnerSlope.line T (a i)
  have h₂ : ∀ᶠ p in rates, ∀ i j, InnerSlope.Pair T ((a i).second (a j)) p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      InnerSlope.pair T ((a i).second_mem (a j))
  have h₃ : ∀ᶠ p in rates, ∀ i j l, InnerSlope.Pair T ((a i).third (a j) (a l)) p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun l =>
      InnerSlope.pair T ((a i).third_mem (a j) (a l))
  obtain ⟨p,hp,hq,hl,hs,ht⟩ := ((rates_large 0).and (rates_pos.and (h₁.and
    (h₂.and h₃)))).exists
  let n : ℝ := Fintype.card ι
  let P := 17*n
  let Q := 3*n^2+3*n^3
  have hn : 0 ≤ n := by unfold n; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨(P+2*Q)*p.1*|M|,p.2,by positivity,hq,?_⟩
  intro J K k B U v X hk hb I s
  have hB := X.nonneg
  have hM := zero_le_one.trans X.positive
  rw [abs_of_nonneg hM]
  obtain ⟨hu,V,hv⟩ := order_sum a X hk hb s hp hl hs ht
  let C := (P+2*Q)*p.1*M
  have hm : InnerSlope s (X.innerLayer a s.δ) (slope v a s)
      (C*B*(Real.sqrt s.δ)⁻¹*Real.exp (-p.2*s.z)) := by
    apply hu.mono
    exact le_of_eq (by unfold C P Q n major; ring)
  have he : 2*(Q*(major p s.z*M)*B^2) ≤ C*B^2*Real.exp (-p.2*s.z) := by
    have h₀ := mul_nonneg hP (mul_nonneg (mul_nonneg hp hM)
      (mul_nonneg (sq_nonneg B) (Real.exp_pos (-p.2*s.z)).le))
    unfold C major
    linarith only [h₀]
  refine ⟨hm.slope,hm.normal.trans ?_,hv.value.trans ?_,hm.remainder,?_,hm.value⟩
  · have hd := Real.sqrt_pos.mpr s.pos
    change C*B*(Real.sqrt s.δ)⁻¹*Real.exp (-p.2*s.z)*s.δ ≤ C*B*Real.sqrt s.δ*Real.exp (-p.2*s.z)
    exact le_of_eq (by field_simp; rw [Real.sq_sqrt s.pos.le])
  · have h₀ := (norm_nonneg _).trans hv.value
    exact le_trans (show _ ≤ 2*(Q*(major p s.z*M)*B^2) by
      change 0 ≤ Q*(major p s.z*M)*B^2 at h₀
      linarith only [h₀]) he
  intro w
  apply (hv.grad w).trans
  rw [mul_right_comm ((P+2*Q)*p.1*M*B^2) s.δ⁻¹]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (inv_nonneg.mpr s.pos.le)) (norm_nonneg _)

end Blocks

end NavierStokes.BoundaryDirection
