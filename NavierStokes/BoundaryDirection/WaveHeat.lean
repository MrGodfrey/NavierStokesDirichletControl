module

public import NavierStokes.BoundaryDirection.WaveCoupled
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Uniform cancellation of the nonlinear heat sources against normal transport -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J I : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {M B δ : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    (v : ι → Driver D J K) (a : ι → Tone) (s : T.Sample I)

def slope := (Real.sqrt s.δ)⁻¹ • firstSlope v a s + secondSlope v a s

private theorem heat_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A C V W : E) (r : ℝ) (hδ : 0 < δ) :
    A + Real.sqrt δ • C +
      (δ⁻¹ * ((Real.sqrt δ)⁻¹ * r)) • ((Real.sqrt δ)⁻¹ • V + W) =
      δ⁻¹ • ((δ • A - δ⁻¹ • ((-r) • V)) +
        Real.sqrt δ • (δ • C - δ⁻¹ • ((-r) • W))) := by
  have hp := Real.sqrt_pos.mpr hδ
  have h₁ : δ⁻¹ * ((Real.sqrt δ)⁻¹ * r) * (Real.sqrt δ)⁻¹ = δ⁻¹ * (δ⁻¹ * r) := by
    field_simp
    rw [Real.sq_sqrt hδ.le]
  have h₂ : δ⁻¹ * ((Real.sqrt δ)⁻¹ * r) = δ⁻¹ * (Real.sqrt δ * (δ⁻¹ * r)) := by
    field_simp
    rw [Real.sq_sqrt hδ.le]
  rw [smul_add,smul_smul,h₁,h₂,smul_add δ⁻¹,smul_sub,
    inv_smul_smul₀ hδ.ne',smul_sub,smul_sub,smul_comm δ⁻¹ (Real.sqrt δ),
    inv_smul_smul₀ hδ.ne']
  module

namespace Blocks

variable {v a s}

def nonlinear (X : Blocks T k M B U v) (a : ι → Tone) (δ : ℝ) :=
  X.second a δ + Real.sqrt δ • X.third a δ

theorem inner_eq (X : Blocks T k M B U v) (a : ι → Tone) (δ : ℝ) :
    X.innerLayer a δ = X.linear a δ + X.nonlinear a δ := add_assoc ..

theorem heat_bound (T : D.TubeWidth) (a : ι → Tone) (M : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ {J : Set ℝ} {K : Set (Point d)} {k : ℕ} {B : ℝ}
        {U : SpaceTime d → Point d} {v : ι → Driver D J K} (X : Blocks T k M B U v),
      3 ≤ k → B ≤ 1 → ∀ {I : Set ℝ} (s : T.Sample I),
        ‖thermal s (X.nonlinear a s.δ) +
          (s.δ⁻¹ * ((Real.sqrt s.δ)⁻¹ * normalSpeed v a s)) • slope v a s‖ ≤
          C*B^2*s.δ⁻¹*Real.exp (-c*s.z) := by
  have h₂ : ∀ᶠ p in rates, ∀ i j, HeatEvent T ((a i).second (a j)) p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => heat_event T ((a i).second_mem (a j))
  have h₃ : ∀ᶠ p in rates, ∀ i j l, HeatEvent T ((a i).third (a j) (a l)) p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun l =>
      heat_event T ((a i).third_mem (a j) (a l))
  obtain ⟨p,hp,hq,hs,ht⟩ := ((rates_large 0).and (rates_pos.and (h₂.and h₃))).exists
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := by unfold n; positivity
  refine ⟨(n*(n*2)+n*(n*(n*2)))*p.1*|M|,p.2,by positivity,hq,?_⟩
  intro J K k B U v X hk hb I s
  have hB := X.nonneg
  have hM := zero_le_one.trans X.positive
  have he := X.heat_second hs hk s
  have hf := X.heat_third ht hk s
  have hd := s.pos
  rw [nonlinear,thermal_add s he.smooth (G := Real.sqrt s.δ • X.third a s.δ)
    (hf.smooth.const_smul (Real.sqrt s.δ)),thermal_smul s hf.smooth,slope,
    heat_identity _ _ _ _ _ hd,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add he.estimate (le_trans (norm_smul_le _ _) _))) (inv_nonneg.mpr hd.le))
  · rw [abs_of_nonneg hM]
    change s.δ⁻¹ * (n * (n * (2 * (major p s.z * (M*B^2)))) + n * (n * (n *
      (2 * (major p s.z * (M*B^2)))))) ≤ _
    exact le_of_eq (by unfold major; ring)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr s.small)).trans
    (hf.estimate.trans ?_)
  have hz : 0 ≤ major p s.z := mul_nonneg hp (Real.exp_pos _).le
  have hc : B^3 ≤ B^2 := pow_le_pow_of_le_one hB hb (by decide)
  gcongr

end Blocks
end NavierStokes.BoundaryDirection
