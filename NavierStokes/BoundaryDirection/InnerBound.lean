module

public import NavierStokes.BoundaryDirection.InnerLinked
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


namespace Blocks

theorem inner_control (T : D.TubeWidth) (a : ι → Tone) (M : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ {J : Set ℝ} {K : Set (Point d)} {k : ℕ} {B : ℝ}
        {U : SpaceTime d → Point d} {v : ι → Driver D J K} (X : Blocks T k M B U v),
      3 ≤ k → B ≤ 1 → ∀ δ ∈ Ioc (0:ℝ) 1,
        InnerControl D δ c (C*B*(Real.sqrt δ)⁻¹) (X.innerLayer a δ) := by
  have h₁ : ∀ᶠ p in rates, ∀ i, InnerControl.Line T (a i) p :=
    eventually_all.mpr fun i => InnerControl.line T (a i)
  have h₂ : ∀ᶠ p in rates, ∀ i j, InnerControl.Pair T ((a i).second (a j)) p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      InnerControl.pair T ((a i).second_mem (a j))
  have h₃ : ∀ᶠ p in rates, ∀ i j l, InnerControl.Pair T ((a i).third (a j) (a l)) p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun l =>
      InnerControl.pair T ((a i).third_mem (a j) (a l))
  obtain ⟨p,hp,hq,hl,hs,ht⟩ := ((rates_large 0).and (rates_pos.and (h₁.and
    (h₂.and h₃)))).exists
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := by unfold n; positivity
  refine ⟨(n*7 + n*(n*2) + n*(n*(n*2)))*p.1*|M|,p.2,by positivity,hq,?_⟩
  intro J K k B U v X hk hb δ hδ
  have hB := X.nonneg
  have hM := zero_le_one.trans X.positive
  have hMB := mul_nonneg hM hB
  have hu : M*B^2 ≤ M*B := mul_le_mul_of_nonneg_left (pow_le_of_le_one hB hb (by decide)) hM
  have hv : M*B^3 ≤ M*B := mul_le_mul_of_nonneg_left (pow_le_of_le_one hB hb (by decide)) hM
  have ha : InnerControl D δ p.2 (n * (7*(p.1*(M*B))*(Real.sqrt δ)⁻¹)) (X.linear a δ) :=
    .sum fun i => hl i hk hMB (X.line i) δ hδ
  have hh : InnerControl D δ p.2 (n * (n * (2*(p.1*(M*B))))) (X.second a δ) :=
    .sum fun i => .sum fun j => hs i j hk hMB hu (X.quadratic i j) δ hδ
  have hw : InnerControl D δ p.2 (n * (n * (n * (2*(p.1*(M*B)))))) (X.third a δ) :=
    .sum fun i => .sum fun j => .sum fun l =>
      ht i j l hk hMB hv (X.cubic i j l) δ hδ
  have hq' := Real.sqrt_le_one.mpr hδ.2
  have hz := (one_le_inv₀ (Real.sqrt_pos.mpr hδ.1)).mpr hq'
  apply ((ha.add hh).add (hw.small hδ.1 (by positivity) (Real.sqrt_nonneg _) hq')).mono hδ.1
  rw [abs_of_nonneg hM,add_assoc]
  apply le_trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hz))
  exact le_of_eq (by ring)

theorem inner_bound (T : D.TubeWidth) (a : ι → Tone) (M : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ {J : Set ℝ} {K : Set (Point d)} {k : ℕ} {B : ℝ}
        {U : SpaceTime d → Point d} {v : ι → Driver D J K} (X : Blocks T k M B U v),
      3 ≤ k → B ≤ 1 → ∀ δ ∈ Ioc (0:ℝ) 1, ∀ t, ∀ x ∈ D.carrier,
        ‖X.innerLayer a δ (t,x)‖ ≤ C*B*(Real.sqrt δ)⁻¹*envelope D c δ x ∧
        ‖fderiv ℝ (sectionAt (X.innerLayer a δ) t) x‖ ≤ C*B*(Real.sqrt δ)⁻¹*δ⁻¹*envelope D c δ x ∧
        JetBound 2 (sectionAt (X.innerLayer a δ) t) x (C*B*(Real.sqrt δ)⁻¹*δ⁻¹^2) ∧
        ‖deriv (fun r => X.innerLayer a δ (r,x)) t‖ ≤ C*B*(Real.sqrt δ)⁻¹*δ⁻¹^2 := by
  obtain ⟨C,c,hC,hc,h⟩ := inner_control T a M
  refine ⟨C,c,hC,hc,?_⟩
  intro J K k B U v X hk hb δ hδ t x hx
  have he := h X hk hb δ hδ
  exact ⟨he.value t x hx,he.grad t x hx,he.space t x hx,he.time t x hx⟩

end Blocks

end NavierStokes.BoundaryDirection
