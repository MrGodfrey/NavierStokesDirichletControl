module

public import NavierStokes.Layers.FourierSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Solving each half-line mode by two first-order factorizations

The resonant branch raises the polynomial degree by one. The other
branch uses a triangular recursion terminating at degree zero.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Complex
open scoped ContDiff Topology ComplexConjugate

namespace NavierStokes.Layers.Damped

variable {μ : ℂ} {f : ℝ → ℂ}

theorem linear_atom (ρ : ℂ) (hμ : 0 < μ.re) (k : ℕ) :
    ∃ g, Damped g ∧ ∀ z, HasDerivAt g (ρ * g z + atom μ k z) z := by
  by_cases h : μ + ρ = 0
  · have h₁ : (k:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    refine ⟨_,scale ((k+1:ℂ)⁻¹) (basis hμ (k+1)),fun z => ?_⟩
    have hd := (atom_deriv μ (k+1) z).const_mul ((k+1:ℂ)⁻¹)
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hd
    rw [show ρ = -μ from eq_neg_of_add_eq_zero_right h]
    convert hd using 1
    field_simp
    ring
  induction k with
  | zero =>
    refine ⟨_,scale (-(μ+ρ)⁻¹) (basis hμ 0),fun z => ?_⟩
    have hd := (atom_deriv μ 0 z).const_mul (-(μ+ρ)⁻¹)
    rw [Nat.cast_zero,zero_mul] at hd
    convert hd using 1
    field_simp
    ring
  | succ k ih =>
    obtain ⟨g,hg,hd⟩ := ih
    let c := (μ + ρ)⁻¹
    refine ⟨_,(scale ((k+1:ℂ)*c) hg).sub (scale c (basis hμ (k+1))),fun z => ?_⟩
    have hh := ((hd z).const_mul ((k+1:ℂ)*c)).sub ((atom_deriv μ (k+1) z).const_mul c)
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hh
    convert hh using 1
    unfold c
    field_simp
    ring

theorem linear (ρ : ℂ) (hf : Damped f) :
    ∃ g, Damped g ∧ ∀ z, HasDerivAt g (ρ * g z + f z) z := by
  induction hf with
  | basis hμ k => exact linear_atom _ hμ k
  | add _ _ ih ik =>
    obtain ⟨g,hg,hd⟩ := ih
    obtain ⟨u,hu,he⟩ := ik
    refine ⟨_,hg.add hu,fun z => ?_⟩
    convert (hd z).add (he z) using 1
    ring
  | scale c _ ih =>
    obtain ⟨g,hg,hd⟩ := ih
    refine ⟨_,scale c hg,fun z => ?_⟩
    convert (hd z).const_mul c using 1
    ring

theorem quadratic (ρ : ℂ) (hf : Damped f) :
    ∃ g, Damped g ∧ ∀ z, HasDerivAt (deriv g) (ρ^2 * g z + f z) z := by
  obtain ⟨u,hu,he⟩ := linear (-ρ) hf
  obtain ⟨g,hg,hd⟩ := linear ρ hu
  refine ⟨g,hg,fun z => ?_⟩
  have hh : deriv g = fun t => ρ * g t + u t := funext fun t => (hd t).deriv
  rw [hh]
  convert ((hd z).const_mul ρ).add (he z) using 1
  ring

theorem tail (hf : Damped f) :
    ∃ g, Damped g ∧ (∀ z, HasDerivAt g (-f z) z) ∧
      ∀ z, 0 ≤ z → g z = ∫ s in Ioi z, f s := by
  obtain ⟨g,hg,hd⟩ := linear 0 hf.neg
  simp only [zero_mul,zero_add] at hd
  refine ⟨g,hg,hd,fun z hz => ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := z)
    (fun x _ => hd x) (hf.integrable.mono_set (Ioi_subset_Ioi hz)).neg hg.decay
  simpa [integral_neg] using h.symm

end NavierStokes.Layers.Damped
