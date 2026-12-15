module

public import NavierStokes.Spaces.HighRunge
import Mathlib.Tactic.Positivity

/-!
# Cᵏ estimates for the Neumann operator on compactly supported data

The input seminorm controls finitely many ambient derivatives. The
support may meet the boundary or extend beyond it.
-/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace
open scoped Distributions Topology ContDiff NNReal

noncomputable section

namespace NavierStokes.Domain

namespace High

theorem words_finite (d k : ℕ) : {l : List (Fin d) | l.length ≤ k}.Finite := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ((finite_singleton []).union
      (finite_iUnion (fun i : Fin d => ih.image (List.cons i)))).subset ?_
    rintro (_|⟨i,l⟩) h
    · exact Or.inl rfl
    · exact Or.inr (mem_iUnion.mpr ⟨i,l,Nat.succ_le_succ_iff.mp h,rfl⟩)

abbrev Words (d k : ℕ) := ↥{l : List (Fin d) | l.length ≤ k}

instance wordsFintype (d k : ℕ) : Fintype (Words d k) := (words_finite d k).fintype

variable {d : ℕ} {K : Compacts (Point d)}

theorem test_clm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : 𝓓_{K}(Point d, ℝ) →L[ℝ] E) :
    ∃ (n : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ φ, ‖L φ‖ ≤ B *
      ContDiffMapSupportedIn.supSeminorm ℝ _ ℝ ⊤ K n φ := by
  let p := ContDiffMapSupportedIn.seminorm ℝ (Point d) ℝ ⊤ K
  let q := (normSeminorm ℝ E).comp L.toLinearMap
  have hp : WithSeminorms p := ContDiffMapSupportedIn.withSeminorms ..
  obtain ⟨s,C,_,hC⟩ := Seminorm.bound_of_continuous hp q L.continuous.norm
  have hs : s ⊆ Finset.Iic (s.sup id) :=
    fun i hi => Finset.mem_Iic.mpr (Finset.le_sup (f := id) hi)
  refine ⟨s.sup id,C,C.coe_nonneg,fun φ => ?_⟩
  have ht : ‖L φ‖ ≤ C * s.sup p φ := hC φ
  exact ht.trans (mul_le_mul_of_nonneg_left ((Finset.sup_mono hs : s.sup p ≤ _) φ) C.coe_nonneg)

theorem tower_uniform (D : Domain d) [NeZero d] (K : Compacts (Point d)) (r : ℕ) :
    ∃ (n : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ φ : 𝓓_{K}(Point d, ℝ),
      ∃ g : List (Fin d) → D.Bulk ℝ, g [] = solution D K φ ∧ D.GradTower g ∧
        ∀ m : List (Fin d), m.length ≤ r → ‖g m‖ ≤ B *
          ContDiffMapSupportedIn.supSeminorm ℝ _ ℝ ⊤ K n φ := by
  have := test_baire K
  obtain ⟨A,h0,hA⟩ := exists_towerCLM (solution D K) (solution_all D)
  let L := ContinuousLinearMap.pi fun l : Words d r => A l.val
  obtain ⟨n,B,hB,hb⟩ := test_clm_bound L
  refine ⟨n,B,hB,fun φ => ⟨fun l => A l φ,DFunLike.congr_fun h0 φ,hA φ,?_⟩⟩
  intro m hm
  exact (norm_le_pi_norm (L φ) (⟨m,hm⟩ : Words d r)).trans (hb φ)

end High

variable {d : ℕ} (D : Domain d) [NeZero d]

theorem neumann_ck_bound (K : Compacts (Point d)) (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ : 𝓓_{K}(Point d, ℝ),
      ∀ j ≤ k, ∀ x ∈ closure D.carrier,
        ‖iteratedFDerivWithin ℝ j (D.highRep (High.solution D K φ)) (closure D.carrier) x‖ ≤
          C * ContDiffMapSupportedIn.supSeminorm ℝ _ ℝ ⊤ K n φ := by
  obtain ⟨C,hC,hb⟩ := D.highRep_iterated_bound
  obtain ⟨n,B,hB,ht⟩ := High.tower_uniform D K (k+d)
  refine ⟨n,(d:ℝ)^k * (C * B),by positivity,?_⟩
  intro φ j hj x hx
  obtain ⟨g,h0,hg,hm⟩ := ht φ
  rw [← h0]
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  refine (hb g hg [] j _ (fun m h => hm m (by simp only [List.length_nil] at h; omega)) x hx).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd hj)
    (mul_nonneg hC (mul_nonneg hB (apply_nonneg _ _)))

end NavierStokes.Domain
