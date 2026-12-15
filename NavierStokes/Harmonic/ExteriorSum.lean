module

public import NavierStokes.Harmonic.ExteriorTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite superposition on the exterior frequency scale -/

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

variable [Fintype ι]

theorem exterior_pulse (M : Exterior D Q ι) (α : ι → Smooth ℝ) (δ : ℝ) :
    pulsePath D 2 (M.exteriorInput α δ) =
      ∑ j, pulsePath D 2 (frequencyInput M α j δ) := by
  funext τ
  apply Lp.ext
  rw [Finset.sum_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j =>
    pulsePath D 2 (frequencyInput M α j δ) τ),pulse_ae D 2 (M.exteriorInput α δ) τ,
    ae_all_iff.mpr (fun j => pulse_ae D 2 (frequencyInput M α j δ) τ)] with x h₁ h₂ h₃
  rw [h₁,h₂,Finset.sum_apply]
  simp only [h₃]
  simp only [Exterior.exteriorInput,heat_sum,frequencyInput,atTime,map_sum,Finset.sum_smul]

theorem uniform_single (M : Exterior D Q ι) (T : D.TubeWidth)
    (P : ∀ j, EdgeCancel M j G s t)
    (hg : ∀ τ ∈ Icc s t, D.SmoothSolenoidal (G.slice τ))
    (hw : ∀ τ ∈ Icc s t, EqOn (G.slice τ) 0 (frontier D.carrier))
    {C k : ι × Bool → ℝ} (hC : ∀ j, 0 ≤ C j) (hk : ∀ j, 0 < k j) (m : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {a b δ B : ℝ}
      (R : ∀ j, M.oneResponse T s t j (P j).modes δ (C j) (k j)),
      (∀ j, (R j).LeadingC1) → s ≤ a → b ≤ t → δ ∈ Ioc 0 1 → δ*m ≤ 1/4 → 0 ≤ B →
      Setting (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a b m →
      ∀ α : ι → Smooth ℝ, (∀ i τ, JetBound 3 (α i).val τ B) → (∀ i, (α i).val a = 0) →
      Close (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a b 0
        (pulsePath D 2 (M.exteriorInput α δ)) (∑ j, trialPath (P j) T (R j) α)
        (L*B*δ*√δ) := by
  choose L hL hl using fun j => single_exterior (P j) T hg hw (hC j) (hk j) m
  let K := ∑ j, L j
  have hK : 0 ≤ K := Finset.sum_nonneg (fun j _ => hL j)
  refine ⟨(Finset.univ : Finset (ι × Bool)).card*K,by positivity,?_⟩
  intro a b δ B R hr ha hb hd hδ hB st α hα h₀
  have hh (j : ι × Bool) := hl j (R j) (hr j) ha hb hd hδ hB st α (hα j.1) (h₀ j.1)
  have hm (j : ι × Bool) : L j * B * δ * √δ ≤ K * B * δ * √δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hL j) (Finset.mem_univ j))
        hB) hd.1.le) (sqrt_nonneg _)
  rw [exterior_pulse M α δ]
  exact (Close.sum (fun j => (hh j).mono (hm j)) Finset.univ).mono (le_of_eq (by ring))

theorem trial_sum (M : Exterior D Q ι) (T : D.TubeWidth)
    (P : ∀ j, EdgeCancel M j G s t) {C k : ι × Bool → ℝ}
    (R : ∀ j, M.oneResponse T s t j (P j).modes δ (C j) (k j)) (α : ι → Smooth ℝ) (τ : ℝ) :
    ⇑((∑ j, trialPath (P j) T (R j) α) τ) =ᵐ[D.bulk]
      fun x => ∑ j : ι × Bool, (α j.1).val τ • M.oneField T j (R j) τ x := by
  rw [Finset.sum_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => trialPath (P j) T (R j) α τ),
    ae_all_iff.mpr (fun j => trial_ae (P j) T (R j) α τ)] with x hx he
  rw [hx,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => he j

theorem outer_path (M : Exterior D Q ι) (T : D.TubeWidth)
    (α : ι → Smooth ℝ) (δ : ℝ) (V : Osc.Field 3) (hv : ContDiff ℝ ∞ V.uncurry) :
    ∃ Z : D.Path, ∀ τ, ⇑(Z τ) =ᵐ[D.bulk] M.outer T α δ τ + V τ := by
  let U := fun τ x => (∑ j : ι × Bool,
    tone M j δ τ • (α j.1).val τ • M.base T δ j x) + V τ x
  have hc : ContDiff ℝ ∞ U.uncurry := by
    unfold U Function.uncurry
    exact (ContDiff.sum fun j _ =>
      (((Layers.Trig.basic (M.n j.1) (Exterior.unit j.2)).smooth.comp
        (contDiff_fst.div_const _)).smul (((α j.1).regular.comp contDiff_fst).smul
          ((M.base_smooth T δ j).comp contDiff_snd)))).add hv
  refine ⟨bodySlice D hc.continuous,fun τ => ?_⟩
  filter_upwards [bodySlice_ae D hc.continuous τ,ae_restrict_mem D.isOpen.measurableSet]
    with x hx hD
  rw [hx,Pi.add_apply]
  simp only [Function.uncurry_apply_pair,U,Exterior.outer,tone,Exterior.phase_eq,
    fun j => M.base_eq T δ j (subset_closure hD)]

end NavierStokes.Harmonic
