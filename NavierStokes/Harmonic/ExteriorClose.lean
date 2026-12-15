module

public import NavierStokes.Harmonic.ExteriorSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Outer signals with their physical wall layer

The leading harmonic repair must stay in the bulk comparison field.
This is the term needed in the torque identity. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

open Three

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type} {T : D.TubeWidth}
    {G : Background 3} {a b s t h τ B C K κ δ m : ℝ} {M : Exterior D Q ι}
    {j : ι × Bool} {α : ι → Smooth ℝ} {X : Osc.Field 3}

theorem bounded_mass {w z : D.Velocity} (hK : 0 ≤ K)
    (h : ∀ᵐ x ∂D.bulk, ‖w x-z x‖ ≤ K) :
    ‖w-z‖ ≤ K * √(D.bulk.real univ) := by
  have hk : ‖Lp.const 2 D.bulk K‖ = K * √(D.bulk.real univ) := by
    rw [Lp.norm_const' _ _ _ (by norm_num) (by norm_num),Real.norm_of_nonneg hK,sqrt_eq_rpow]
    norm_num
  rw [← hk]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub w z,Lp.coeFn_const 2 D.bulk K,h] with x hx ht he
  rw [hx,Pi.sub_apply,ht,Function.const_apply,Real.norm_of_nonneg hK]
  exact he

variable [Fintype ι]

def ExteriorComparison (M : Exterior D Q ι) (T : D.TubeWidth) (G : Background 3)
    (s t m L κ : ℝ) : Prop :=
  ∀ {a b δ B : ℝ}, s ≤ a → b ≤ t → δ ∈ Ioc 0 1 → δ*m ≤ 1/4 → 0 ≤ B →
    Setting (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a b m →
    ∀ α : ι → Smooth ℝ, (∀ i τ, JetBound 3 (α i).val τ B) → (∀ i, (α i).val a = 0) →
    ∃ (Z : D.Path) (V : Osc.Field 3), ContDiff ℝ ∞ V.uncurry ∧
      (∀ τ, (∀ i, (α i).val τ = 0) → Z τ = 0) ∧
      (∀ τ ∈ Icc a b, LayerSize T κ δ (L*B) (V τ)) ∧
      (∀ τ, ⇑(Z τ) =ᵐ[D.bulk] M.outer T α δ τ + V τ) ∧
      Close (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a b 0
        (pulsePath D 2 (M.exteriorInput α δ)) Z (L*B*δ*√δ)

theorem exterior_comparison (M : Exterior D Q ι) (T : D.TubeWidth) (m : ℝ) (hst : s < t)
    (hg : ∀ τ ∈ Icc s t, D.SmoothSolenoidal (G.slice τ))
    (hw : ∀ τ ∈ Icc s t, EqOn (G.slice τ) 0 (frontier D.carrier)) :
    ∃ L κ, 0 ≤ L ∧ 0 < κ ∧ ExteriorComparison M T G s t m L κ := by
  let P : ∀ j, EdgeCancel M j G s t := fun j => (Three.cancels T hst (M.pos j.1)
    (Exterior.unit j.2) (X := edge M j G) (edge_smooth M j G)).some
  obtain ⟨C,k,hC,hk,hr⟩ := M.one_responses T hst (fun j => (P j).modes)
    (fun j _ => (P j).tangent)
  obtain ⟨A,κ,hA,hκ,hu⟩ := M.uniform_approx T s t (fun j => (P j).modes)
    (fun j => (hC j).le) hk
  obtain ⟨L,hL,hl⟩ := uniform_single M T P hg hw (fun j => (hC j).le) hk m
  let c := √(D.bulk.real univ)
  have hc : 0 ≤ c := sqrt_nonneg _
  refine ⟨A+L+A*c,κ,by positivity,hκ,?_⟩
  intro a b δ B ha hb hd hδ hB st α hα h₀
  have hd' := hd.1
  obtain ⟨R,hR⟩ := hr δ hd.1 hd.2
  obtain ⟨V,hv,hz,hp⟩ := hu R α hd.1.le hB (fun i τ => (hα i τ).base)
  obtain ⟨Z,he⟩ := outer_path M T α δ V hv
  refine ⟨Z,V,hv,?_,?_,he,?_⟩
  · intro τ hτ
    apply Lp.ext
    refine (he τ).trans ?_
    rw [hz τ hτ,add_zero,show M.outer T α δ τ = 0 by funext x; simp [Exterior.outer,hτ]]
    exact (Lp.coeFn_zero _ _ _).symm
  · intro τ ht
    exact (hp τ (Icc_subset_Icc ha hb ht)).1.mono hd.1.le
      (mul_le_mul_of_nonneg_right (by linarith only [hL,mul_nonneg hA hc]) hB)
  obtain ⟨w,d,hs,hg⟩ := hl R hR ha hb hd hδ hB st α hα h₀
  refine ⟨w,d,hs,fun τ ht => ?_⟩
  let u := (∑ j, trialPath (P j) T (R j) α) τ
  have hh : ‖u-Z τ‖ ≤ A*B*δ^2*c := by
    apply bounded_mass (by positivity)
    filter_upwards [trial_sum M T P R α τ,he τ,ae_restrict_mem D.isOpen.measurableSet]
      with x h₁ h₂ hx
    unfold u
    rw [h₁,h₂,Pi.add_apply]
    exact (hp τ (Icc_subset_Icc ha hb ht)).2 x hx
  have hsq : δ ≤ √δ := le_sqrt_of_sq_le (by nlinarith only [hd.1,hd.2])
  refine (norm_sub_le_norm_sub_add_norm_sub _ u _).trans ((add_le_add (hg τ ht) hh).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ A*B*δ*c by positivity),
    show 0 ≤ A*B*δ*√δ by positivity]

end NavierStokes.Harmonic
