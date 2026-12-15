module

public import NavierStokes.NormalWave.ProjectionGoal
import Mathlib.Tactic.Positivity

/-!
# Neumann estimates from interior Sobolev derivatives alone

Use the closed space of compatible L² derivatives as the domain of the Neumann operator.
Automatic continuity then uses only values inside the domain.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Domain TopologicalSpace
open scoped NNReal

variable (D : Domain d)

def towers : Submodule ℝ (List (Fin d) → D.Bulk ℝ) where
  carrier := {u | D.GradTower u}
  zero_mem' := by
    intro l j
    change Distribution.lineDerivCLM (axis j) (D.toDistribution (0 : D.Bulk ℝ)) =
      D.toDistribution (0 : D.Bulk ℝ)
    rw [map_zero,map_zero]
  add_mem' := by
    intro u v hu hv l j
    change Distribution.lineDerivCLM (axis j) (D.toDistribution (u l + v l)) =
      D.toDistribution (u (j::l) + v (j::l))
    rw [map_add,map_add,map_add,hu l j,hv l j]
  smul_mem' := by
    intro c u hu l j
    change Distribution.lineDerivCLM (axis j) (D.toDistribution (c • u l)) =
      D.toDistribution (c • u (j::l))
    rw [map_smul,map_smul,map_smul,hu l j]

theorem towers_closed : IsClosed (towers D : Set (List (Fin d) → D.Bulk ℝ)) := by
  let φ (l : List (Fin d)) (g : List (Fin d) → D.Bulk ℝ) : D.Jet ℝ :=
    WithLp.toLp 2 (g l,WithLp.toLp 2 (fun i => g (i::l)))
  have hc (l : List (Fin d)) : Continuous (φ l) :=
    (WithLp.prod_continuous_toLp 2 (D.Bulk ℝ) (D.Derivs ℝ)).comp
      ((continuous_apply l).prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin d => D.Bulk ℝ)).comp
        (continuous_pi fun i => continuous_apply (i::l))))
  have he : (towers D : Set (List (Fin d) → D.Bulk ℝ)) =
      ⋂ l, φ l ⁻¹' (D.gradientGraph ℝ : Set (D.Jet ℝ)) := by
    ext u
    rw [Set.mem_iInter]
    rfl
  rw [he]
  exact isClosed_iInter fun l => (D.gradientGraph_isClosed ℝ).preimage (hc l)

theorem towers_baire : BaireSpace (towers D) := by
  have h : IsCompletelyMetrizableSpace (D.Bulk ℝ) :=
    MetricSpace.toIsCompletelyMetrizableSpace (X := D.Bulk ℝ)
  have : IsCompletelyMetrizableSpace (towers D) :=
    (towers_closed D).isCompletelyMetrizableSpace
  infer_instance

theorem towers_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (towers D) →L[ℝ] E) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g : towers D, ∀ B : ℝ, 0 ≤ B →
      (∀ l : List (Fin d), l.length ≤ n → ‖g.val l‖ ≤ B) → ‖L g‖ ≤ C*B := by
  let p : SeminormFamily ℝ (towers D) (Σ _ : List (Fin d), Unit) :=
    fun j => (normSeminorm ℝ (D.Bulk ℝ)).comp ((LinearMap.proj j.1).comp (towers D).subtype)
  have hp : WithSeminorms p := (towers D).subtype.withSeminorms_induced
    (withSeminorms_pi (E := fun _ : List (Fin d) => D.Bulk ℝ)
      (fun _ => norm_withSeminorms ℝ (D.Bulk ℝ)))
  let q := (normSeminorm ℝ E).comp L.toLinearMap
  obtain ⟨s,C,_,hc⟩ := Seminorm.bound_of_continuous hp q L.continuous.norm
  let n := s.sup (fun j => j.1.length)
  refine ⟨n,C,C.coe_nonneg,fun g B hB hb => ?_⟩
  have h : ‖L g‖ ≤ C * s.sup p g := hc g
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
  have hs (t : Finset (Σ _ : List (Fin d), Unit)) (ht : t ⊆ s) : t.sup p g ≤ B := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using hB
    | @insert i t hi ih =>
      rw [Finset.sup_insert,Seminorm.coe_sup,Pi.sup_apply]
      exact sup_le (hb _ (Finset.le_sup (f := fun j => j.1.length)
        (ht (Finset.mem_insert_self ..)))) (ih (Finset.subset_insert .. |>.trans ht))
  exact hs s Finset.Subset.rfl

variable [NeZero d]

def towerSolution : (towers D) →L[ℝ] D.Bulk ℝ :=
  D.scalarEmbed ∘L D.neumann ∘L ContinuousLinearMap.proj [] ∘L (towers D).subtypeL

theorem tower_solution_all (g : towers D) : D.HasAllGrad (towerSolution D g) := by
  have hg : D.GradTower g.val := g.property
  exact D.neumann_all_on (hg.highRep_smoothOn []) (hg.highRep_ae []).symm

theorem interior_uniform (r : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g : towers D, ∀ B : ℝ, 0 ≤ B →
      (∀ l : List (Fin d), l.length ≤ n → ‖g.val l‖ ≤ B) →
      ∀ G, D.GradTower G → G [] = (D.neumann (g.val [])).val.fst →
      ∀ l : List (Fin d), l.length ≤ r → ‖G l‖ ≤ C * B := by
  have := towers_baire D
  obtain ⟨A,h₀,hA⟩ := exists_towerCLM (towerSolution D) (tower_solution_all D)
  let L := ContinuousLinearMap.pi fun l : High.Words d r => A l.val
  obtain ⟨n,C,hC,h⟩ := towers_bound D L
  refine ⟨n,C,hC,fun g B hB hb G hG hG₀ l hl => ?_⟩
  have he : G [] = A [] g := by rw [h₀,hG₀]; rfl
  have hi : G l = A l g :=
    High.ofL2_injective D (by rw [← hG.word,← (hA g).word,he])
  rw [hi]
  exact (norm_le_pi_norm (L g) (⟨l,hl⟩ : High.Words d r)).trans (h g B hB hb)

end NavierStokes.NormalWave
