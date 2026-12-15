module

public import NavierStokes.BoundaryLocal.InteriorField
public import NavierStokes.Linear.SmoothingWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial dependence on the smoothing parameter in the larger domain -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Strong Pressure

variable {d : ℕ} [NeZero d] {D : Domain d} {G : Background d} {K : Set (Point d)}
    {a h σ R : ℝ} {y : D.VGraph} {F : NavierStokes.Force d} {w : ℝ → D.VGraph} {e : D.Path}

namespace SmoothControl

theorem localForm (H : SmoothControl D G K a h y σ R F w e) :
    LocalForm (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D)
      (Ioo a (a+h)) w (bodySlice D H.smooth.continuous) :=
  H.solve.localForm D.massInclusion_compact D.massInclusion_injective (G.forward_smooth D)
    (body_force_smooth D H.smooth)

theorem orders (H : SmoothControl D G K a h y σ R F w e) (hd : d = 2 ∨ d = 3) :
    ∀ k, SmoothOrder D k (D.massInclusion ∘ w) (Ioo a (a+h)) := by
  apply (H.localForm.orders (G.forward_smooth D) (fun k => G.forward_lift D k hd) ?_).1
  exact fun k => ⟨bodySobolev D H.smooth k,(bodySobolev_smooth D H.smooth k).contDiffOn,
    fun s _ => bodySobolev_apply D H.smooth k s⟩

def factor (D : Domain d) (k : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range (k+1), Smoothing.coeff D j

theorem factor_ge (D : Domain d) (k : ℕ) : 1 ≤ factor D k :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => Smoothing.coeff_nonneg D j)

theorem source_bound (H : SmoothControl D G K a h y σ R F w e) (k : ℕ)
    (hσ : 0 < σ) (hs : σ ≤ 1) (t : ℝ) (ht : t ∈ Ioo a (a+h)) :
    ‖w t‖ ≤ factor D k * σ⁻¹^(2*(d+1+k)) * R ∧
      ∀ x ∈ D.carrier, JetBound k F (t,x) (factor D k * σ⁻¹^(2*(d+1+k)) * R) := by
  have hw := H.form t (Ioo_subset_Icc_self ht)
  have hR := (norm_nonneg _).trans hw
  have hp := (one_le_inv₀ hσ).mpr hs
  refine ⟨hw.trans (le_mul_of_one_le_left hR (one_le_mul_of_one_le_of_one_le
    (factor_ge _ _) (one_le_pow₀ hp))),fun x _ j hj => (H.derivatives j (t,x)).trans ?_⟩
  have hc := Finset.single_le_sum (s := Finset.range (k+1))
    (f := Smoothing.coeff D) (fun i _ => Smoothing.coeff_nonneg D i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (hc.trans (le_add_of_nonneg_left zero_le_one)) (pow_le_pow_right₀ hp (by omega))
    (by positivity) (zero_le_one.trans (factor_ge _ _))) hR

theorem field_estimate (D : Domain d) (G : Background d) (hd : d = 2 ∨ d = 3)
    (p q : ℝ) (l : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {K : Set (Point d)} {a h σ R : ℝ}
        {y : D.VGraph} {F : NavierStokes.Force d} {w : ℝ → D.VGraph} {e : D.Path},
      SmoothControl D G K a h y σ R F w e → p ≤ a → a+h ≤ q → 0 < σ → σ ≤ 1 →
      ∀ t ∈ Ioo a (a+h), a+σ ≤ t → ∀ x ∈ closure D.carrier,
      ‖iteratedFDerivWithin ℝ l (field (D.massInclusion ∘ w))
        (Ioo a (a+h) ×ˢ closure D.carrier) (t,x)‖ ≤ C * σ⁻¹^N * R := by
  obtain ⟨M,hM⟩ := DriftJet.of_lift (G.forward_smooth D)
    (fun k => G.forward_lift D k hd) (isCompact_Icc (a := p) (b := q))
  obtain ⟨N,hN⟩ := interior_field_bound D l
  obtain ⟨C,hC,hc⟩ := hN M hM.nonneg
  let k := 3*l+2*d+1
  refine ⟨C*factor D k,one_le_mul_of_one_le_of_one_le hC (factor_ge _ _),N+2*(d+1+k),?_⟩
  intro K a h σ R y F w e H hp hq hσ hs t ht hgap x hx
  have hg := hc H.smooth H.localForm (hM.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hp hq)))
    (H.source_bound k hσ hs) hσ hs t ht hgap x hx
  refine hg.trans (le_of_eq ?_)
  rw [pow_add]
  ring

end SmoothControl

end NavierStokes.Linear
