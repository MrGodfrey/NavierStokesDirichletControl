module

public import NavierStokes.Harmonic.CompactLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Linear response of the compact three-dimensional modes

Use the length δ⁴ / √l for each compact tone l. This avoids any loss
in the maximum frequency and gives an error of order B δ². -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

variable {D : Domain 3} {G : Background 3} {I : Set ℝ} {S : Set (Point 3)}
    {a b h t δ B M C r : ℝ} {W : Wave D I S 2}


variable {J : Type} [Fintype J]

omit [Fintype J] in
private theorem tone_length (l : J → ℕ) (hl : ∀ j, 0 < l j) (hd : δ ∈ Ioc 0 1)
    (j : J) :
    ∃ r ∈ Ioc (0:ℝ) (δ^4), r ∈ Ioc (0:ℝ) 1 ∧ r ≤ δ ∧
      r^2 * freq l (δ^4) j = 1 := by
  have hm : 1 ≤ (l j:ℝ) := by exact_mod_cast (hl j)
  have hp := zero_lt_one.trans_le hm
  have hs : 1 ≤ √(l j:ℝ) := Real.one_le_sqrt.mpr hm
  have hδ := hd.1
  let r := δ^4 / √(l j:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ δ^4 := div_le_self (by positivity) hs
  have hr'' := hr'.trans (pow_le_of_le_one hd.1.le hd.2 (by decide))
  refine ⟨r,⟨hr,hr'⟩,⟨hr,hr''.trans hd.2⟩,hr'',?_⟩
  unfold r
  rw [freq,div_pow,Real.sq_sqrt hp.le]
  field_simp

theorem compact_modes_ae (l : J → ℕ) (W : J → Wave D (Ioo a b) S 2) (δ t : ℝ) :
    ⇑(modes (freq l (δ^4)) (wavePath W) t) =ᵐ[D.bulk] signal l W (δ^4) t :=
  modes_ae l (δ^4) W t

theorem compact_signal_off (l : J → ℕ) (W : J → Wave D I S 2) (δ : ℝ) (ht : t ∉ I) :
    signal l W (δ^4) t = 0 := by
  funext x
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨K,_,hk,hz⟩ := (W j).compact_time
  simp only [hz t (fun h => ht (hk h)),Pi.zero_apply,smul_zero]

theorem compact_modes_off (l : J → ℕ) (W : J → Wave D (Ioo a b) S 2)
    (δ : ℝ) (ht : t ∉ Ioo a b) :
    modes (freq l (δ^4)) (wavePath W) t = 0 := by
  apply Lp.ext
  refine (compact_modes_ae l W δ t).trans ?_
  rw [compact_signal_off l W δ ht]
  exact (Lp.coeFn_zero _ _ _).symm

theorem compact_signal_final (l : J → ℕ) (W : J → Wave D (Ioo a (a+2*h/3)) S 2) (δ : ℝ) :
    signal l W (δ^4) (a+h) = 0 :=
  compact_signal_off l W δ (by rintro ⟨h₁,h₂⟩; linarith)

theorem compact_modes_sum (l : J → ℕ) (W : J → Wave D (Ioo a b) S 2) (δ t : ℝ) :
    ∀ᵐ x ∂D.bulk, modes (freq l (δ^4)) (wavePath W) t x =
      ∑ j, Real.cos (freq l (δ^4) j * t) • (W j).A t x := by
  filter_upwards [compact_modes_ae l W δ t] with x hx
  rw [hx]
  apply Finset.sum_congr rfl
  intro j _
  change Real.cos ((l j:ℝ)*(t/(δ^4)^2)) • (W j).A t x = _
  unfold freq
  ring_nf

theorem compact_modes_final (l : J → ℕ) (W : J → Wave D (Ioo a (a+2*h/3)) S 2) (δ : ℝ) :
    modes (freq l (δ^4)) (wavePath W) (a+h) = 0 :=
  compact_modes_off l W δ (by rintro ⟨h₁,h₂⟩; linarith)

theorem compact_modes_sq (D : Domain 3) (M : ℝ) (l : J → ℕ)
    (hl : ∀ j, 0 < l j) (hS : S ⊆ D.carrier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Background 3} {a h δ B : ℝ},
      δ ∈ Ioc 0 1 → δ*M ≤ 1/4 → 0 ≤ B →
      Setting (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a (a+h) M →
      ∀ W : J → Wave D (Ioo a (a+2*h/3)) S 2, (∀ j, Three.CompactBounds 3 B δ (W j)) →
      Close (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a (a+h) 0
        (pulsePath D 2 (injected l W (δ^4))) (modes (freq l (δ^4)) (wavePath W))
        (C*B*δ^2) := by
  obtain ⟨C,hC,h⟩ := compact_law D
  refine ⟨Fintype.card J * (|cost M| * C),by positivity,?_⟩
  intro G a u δ B hd hs hB st W hw
  have hm := zero_le_one.trans st.drift.one
  have hj (j : J) : Close (V := D.VGraph) (H := D.Velocity) D.massInclusion
      (G.forward D) a (a+u) 0
      (forcing (freq l (δ^4) j) (pulsePath D 2 (scalarHeat (W j).H)) (pulsePath D 2 (W j).H))
      (fun t => cos (freq l (δ^4) j * t) • spatialPath D 2 (W j).smooth t)
      (cost M * (C*B*δ^2)) := by
    obtain ⟨r,hr,hr',hrδ,he⟩ := tone_length l hl hd j
    obtain ⟨ha,hp⟩ := h (a := a) (b := a+u) hS hB hd hr (hw j)
    have hz : spatialPath D 2 (W j).smooth a = 0 := by
      obtain ⟨K,_,hk,hz⟩ := (W j).compact_time
      exact slice_zero D _ (hz _ fun ha => (lt_irrefl a) (hk ha).1)
    exact st.single hr' ((mul_le_mul_of_nonneg_right hrδ hm).trans hs)
      he.ge (by rw [he]; norm_num) ha hp hz (fun t _ => wave_projection (W j) t)
  have he : modes (freq l (δ^4)) (wavePath W) =
      ∑ j, (fun t => cos (freq l (δ^4) j*t) • spatialPath D 2 (W j).smooth t) := by
    funext t
    rw [Finset.sum_apply]
    rfl
  rw [pulse_injected,he,abs_of_nonneg (cost_nonneg hm)]
  exact (Close.sum hj Finset.univ).mono (by rw [Finset.card_univ]; exact le_of_eq (by ring))

theorem compact_modes (D : Domain 3) (M : ℝ) (l : J → ℕ)
    (hl : ∀ j, 0 < l j) (hS : S ⊆ D.carrier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Background 3} {a h δ B : ℝ},
      δ ∈ Ioc 0 1 → δ*M ≤ 1/4 → 0 ≤ B →
      Setting (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a (a+h) M →
      ∀ W : J → Wave D (Ioo a (a+2*h/3)) S 2, (∀ j, Three.CompactBounds 3 B δ (W j)) →
      Close (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a (a+h) 0
        (pulsePath D 2 (injected l W (δ^4))) (modes (freq l (δ^4)) (wavePath W))
        (C*B*δ*Real.sqrt δ) := by
  obtain ⟨C,hC,h⟩ := compact_modes_sq D M l hl hS
  refine ⟨C,hC,?_⟩
  intro G a u δ B hd hs hB st W hw
  have hδ : δ ≤ √δ := Real.le_sqrt_of_sq_le (by nlinarith only [hd.1,hd.2])
  refine (h hd hs hB st W hw).mono ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hδ (mul_nonneg (mul_nonneg hC hB) hd.1.le)

end NavierStokes.Harmonic
