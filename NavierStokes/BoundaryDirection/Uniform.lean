module

public import NavierStokes.BoundaryDirection.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniform choice of the spatial frequency for a finite mode family -/

@[expose] public section

open Set Filter
open scoped ContDiff Topology
noncomputable section

namespace NavierStokes.BoundaryDirection.Patch

open Linear NormalWave

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {z : Point d} {Γ : Set (Point d)}
  [Fintype (Index D z)] (S : Patch T z Γ)
  {a b : ℝ} {G : SpaceTime d → Point d} {k : ℕ}

def Symbols (k : ℕ) :=
  ∀ i : Mode D z, ∃ (n : ℕ) (C : ℝ), 1 ≤ C ∧
    ∀ I : Set ℝ, IsCompact I → ∀ f : SpaceTime d → ℝ, ContDiff ℝ ∞ f →
      tsupport f ⊆ I ×ˢ tsupport S.χ → ∀ B : ℝ, 1 ≤ B → Bounded n f B →
      ∀ M : ℝ, 1 ≤ M → Nonempty (NormalWave.Mode D (orient i) f k
        (I ×ˢ tsupport S.χ) (C*B*M^n) (C*B^2*M⁻¹))

def price (C B ε : ℝ) (n : ℕ) := C * B * (C * B^2 * ε⁻¹)^n

theorem uniform (h : S.Symbols k) :
    ∃ (n : ℕ) (C : ℝ), 1 ≤ C ∧
      ∀ {a b : ℝ} (W : Window a b) {G : SpaceTime d → Point d},
      ContDiff ℝ ∞ G → S.Localized W G →
      ∀ B : ℝ, 1 ≤ B → (∀ i, Bounded n (S.input W G i) B) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Nonempty (Family S W G k (price C B ε n) ε) := by
  classical
  choose n C hC hp using h
  let N := ∑ i, n i
  let L := ∑ i, C i
  let m := (Fintype.card (Mode D z) : ℝ)
  let A := 1 + L + m*L
  have hc : ∀ i ∈ (Finset.univ : Finset (Mode D z)), 0 ≤ C i :=
    fun i _ => zero_le_one.trans (hC i)
  have hL : 0 ≤ L := Finset.sum_nonneg hc
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hA : 1 ≤ A := by unfold A; linarith [mul_nonneg hm hL]
  have hi (i) : C i ≤ L := Finset.single_le_sum hc (Finset.mem_univ i)
  have hj (i) : n i ≤ N :=
    Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨N,A,hA,?_⟩
  intro a b W G hG hW B hB hb ε hε he
  let M := A * B^2 * ε⁻¹
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hB)) ((one_le_inv₀ hε).mpr he)
  have hM' := zero_lt_one.trans_le hM
  have hB' := zero_lt_one.trans_le hB
  let H : Batch S W G k (fun i => C i*B*M^(n i)) (fun i => C i*B^2*M⁻¹) :=
    ⟨fun i => (hp i _ isCompact_Icc _ (S.input_smooth W hG i)
      (S.input_support W G i) _ hB (fun p => (hb i p).lower (hj i)) M hM).some⟩
  refine ⟨H.toFamily hW ?_ (E := L*B^2*M⁻¹) ?_ ?_⟩
  · intro i
    change C i * B * M ^ (n i) ≤ A * B * M ^ N
    have hA' := zero_le_one.trans hA
    gcongr
    · exact (hi i).trans (by unfold A; linarith [mul_nonneg hm hL])
    exact hj i
  · intro i
    gcongr
    exact hi i
  change m * (L*B^2*M⁻¹) ≤ ε
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ hM']
  calc
    _ = m * L * B^2 := by ring
    _ ≤ A * B^2 := mul_le_mul_of_nonneg_right (by unfold A; linarith) (sq_nonneg _)
    _ = ε * M := by unfold M;field_simp

theorem fixed (h : S.Symbols k) (W : Window a b) (hG : ContDiff ℝ ∞ G)
    (hW : S.Localized W G) {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) :
    ∃ B, Nonempty (Family S W G k B ε) := by
  obtain ⟨n,C,_,hp⟩ := S.uniform h
  obtain ⟨B,hB,hb⟩ := S.fixed_bound W hG n
  exact ⟨_,hp W hG hW B hB hb _ hε he⟩

end NavierStokes.BoundaryDirection.Patch
