module

public import NavierStokes.BoundaryDirection.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative synthesis for a shrinking window

The normalized vector trace costs a fixed power of the inverse initial
gap. Spatial oscillation is then chosen once, before the fast temporal
scale is used. -/

@[expose] public section

open Set Filter
open scoped ContDiff Topology
noncomputable section

namespace NavierStokes.BoundaryDirection.Patch

open Linear NormalWave Linear.Boundary

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {z : Point d} {Γ K : Set (Point d)}
  [Fintype (Index D z)] (S : Patch T z Γ)
  {a h σ r R : ℝ} {G : SpaceTime d → Point d} {k : ℕ}
  {B : Background d} {x : D.VGraph} {u : ℝ → D.gradientGraph (Point d)}
  {e : D.Path} {N : ℕ → ℕ}

theorem step_input (p q : ℝ) (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {a h σ r R : ℝ} {K : Set (Point d)}
      {B : Background d} {x : D.VGraph} {u : ℝ → D.gradientGraph (Point d)}
      {e : D.Path} {G : SpaceTime d → Point d} {N : ℕ → ℕ},
      Step D B K a h σ x u e G (R*r) N → p ≤ a → a+h ≤ q →
      0 < r → 1 ≤ R → ∀ (hσ : 0 < σ) (hs : σ ≤ h/12), σ ≤ 1 →
      ∀ m, Bounded k (S.input (Window.shrinking a hσ hs) (r⁻¹ • G) m)
        (A*R*σ⁻¹^(k+order N k)) := by
  obtain ⟨C,hC,hc⟩ := S.input_bound (isCompact_Icc (a := p) (b := q)) k
  have hA : 1 ≤ C*(4:ℝ)^k*2 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))) (by norm_num)
  refine ⟨_,hA,?_⟩
  intro a h σ r R K B x u e G N hu hp hq hr hR hσ hs ht m
  have hR' := zero_le_one.trans hR
  have hC' := zero_le_one.trans hC
  let W := Window.shrinking a hσ hs
  have h₁ : σ/4 ≤ W.left := by dsimp [W,Window.shrinking];linarith
  have h₂ : σ/4 ≤ W.right := by dsimp [W,Window.shrinking];linarith
  have h₃ : W.span ⊆ Icc p q := W.outer.trans (Ioo_subset_Icc_self.trans (Icc_subset_Icc hp hq))
  have hb := hc W (by positivity) (by linarith) h₁ h₂ h₃
    (by positivity : 0 ≤ R*σ⁻¹^(order N k)) ((contDiff_const (c := r⁻¹)).smul hu.smooth)
    (fun t _ _ hx => step_jets hu hr hR' hσ ht k t hx) m
  have hj : 1 ≤ R * σ⁻¹^(order N k) :=
    one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ ((one_le_inv₀ hσ).mpr ht))
  apply hb.mono
  calc
    _ ≤ C * (σ/4)⁻¹^k * (2*(R*σ⁻¹^(order N k))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [inv_div,div_eq_mul_inv,mul_pow,pow_add];ring

theorem price_eq (C A R σ : ℝ) (j n : ℕ) :
    price C (A*R*σ⁻¹^j) σ n =
      (C*A*(C*A^2)^n) * R^(1+2*n) * σ⁻¹^(j+(2*j+1)*n) := by
  unfold price
  simp only [pow_add,pow_mul,mul_pow,pow_one]
  ring

theorem step_synthesis (h : S.Symbols k) (N : ℕ → ℕ) (p q : ℝ) :
    ∃ (L : ℝ) (l j : ℕ), 1 ≤ L ∧ ∀ {a h σ r R : ℝ} {K : Set (Point d)}
      {B : Background d} {x : D.VGraph} {u : ℝ → D.gradientGraph (Point d)}
      {e : D.Path} {G : SpaceTime d → Point d},
      Step D B K a h σ x u e G (R*r) N → K ⊆ S.inner → p ≤ a → a+h ≤ q →
      0 < r → 1 ≤ R → ∀ (hσ : 0 < σ) (hs : σ ≤ h/12), σ ≤ 1 →
      Nonempty (Family S (Window.shrinking a hσ hs) G k
        (Real.sqrt r * (L * R^l * σ⁻¹^j)) (r*σ)) := by
  obtain ⟨n,C,hC,hc⟩ := S.uniform h
  obtain ⟨A,hA,ha⟩ := S.step_input p q n
  let j := n + order N n
  have hL : 1 ≤ C*A*(C*A^2)^n :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hA)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hA)))
  refine ⟨_,1+2*n,j+(2*j+1)*n,hL,?_⟩
  intro a h σ r R K B x u e G hu hK hp hq hr hR hσ hs ht
  have hj : 1 ≤ A*R*σ⁻¹^j := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hA hR) (one_le_pow₀ ((one_le_inv₀ hσ).mpr ht))
  have hd := hc _ ((contDiff_const (c := r⁻¹)).smul hu.smooth)
    (S.localize_step hu hK hσ hs r) _ hj (ha hu hp hq hr hR hσ hs ht) σ hσ ht
  rw [price_eq] at hd
  exact ⟨Family.normalize hr hd.some⟩

end NavierStokes.BoundaryDirection.Patch
