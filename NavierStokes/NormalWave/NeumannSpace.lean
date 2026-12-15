module

public import NavierStokes.NormalWave.Approximation
public import NavierStokes.Spaces.HighEstimate
public import NavierStokes.Potential.MotionNeumannWall
public import NavierStokes.Potential.Values
public import NavierStokes.BoundaryLocal.JointJet
import Mathlib.Tactic.Positivity

/-!
# Fixed support spatial estimates for the Neumann correction

The full closed support of the differentiated source lies in one fixed
compact set. The Neumann estimate loses a finite number of derivatives
but its constant is independent of the frequency and time interval.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain Strong MeasureTheory TopologicalSpace
open scoped Distributions

variable {D : Domain d} {f : SpaceTime d → ℝ} {K : Compacts (Point d)}
  {g : List (Fin d) → D.Bulk ℝ} {n k : ℕ} {B t : ℝ}

def bulk (D : Domain d) (h : ContDiff ℝ ∞ f) :=
  D.family (f := Function.curry f) h

theorem bulk_ae (D : Domain d) (h : ContDiff ℝ ∞ f) (t : ℝ) :
    ⇑(bulk D h t) =ᵐ[D.bulk] fun x => f (t,x) := D.family_ae (f := Function.curry f) h t

theorem jet_space (h : ContDiff ℝ ∞ f) (hb : Bounded n f B) (t : ℝ) (x : Point d) :
    JetBound n (fun y => f (t,y)) x B := by
  let L := ContinuousLinearMap.inr ℝ ℝ (Point d)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by simp [L,Prod.norm_def]
  let g := fun z : SpaceTime d => f ((t,(0:Point d)) + z)
  have hg : ContDiff ℝ ∞ g := h.comp (contDiff_const.add contDiff_id)
  have he : (fun y => f (t,y)) = g ∘ L := by ext y; simp [L,g]
  rw [he]
  refine jet_linear L hL hg ?_
  intro j hj
  unfold g
  rw [iteratedFDeriv_comp_add_left]
  exact hb _ _ hj

theorem seminorm_bound {φ : 𝓓_{K}(Point d, ℝ)} (hB : 0 ≤ B)
    (h : ∀ x, JetBound n φ x B) :
    ContDiffMapSupportedIn.supSeminorm ℝ _ ℝ ⊤ K n φ ≤ B := by
  let q := ContDiffMapSupportedIn.seminorm ℝ (Point d) ℝ ⊤ K
  have H (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ n) : s.sup q φ ≤ B := by
    induction s using Finset.induction_on with
    | empty => simpa using hB
    | @insert i s hi ih =>
      rw [Finset.sup_insert,Seminorm.coe_sup,Pi.sup_apply]
      refine sup_le ?_ (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
      exact (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ hB i φ).mpr fun x _ =>
        h x i (hs i (Finset.mem_insert_self ..))
  exact H (Finset.Iic n) fun _ hi => Finset.mem_Iic.mp hi

variable [NeZero d]

theorem tower_estimate (D : Domain d) (K : Compacts (Point d)) (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ {f : SpaceTime d → ℝ} (h : ContDiff ℝ ∞ f), tsupport f ⊆ univ ×ˢ K →
      ∀ {B : ℝ}, 0 ≤ B → Bounded n f B →
      ∀ t : ℝ, ∀ g : List (Fin d) → D.Bulk ℝ, D.GradTower g →
        g [] = (D.neumann (bulk D h t)).val.fst →
      ∀ l : List (Fin d), l.length ≤ k → ‖g l‖ ≤ C * B := by
  obtain ⟨n,C,hC,hc⟩ := High.tower_uniform D K k
  refine ⟨n,C,hC,?_⟩
  intro f h hs B hB hb t g hg h₀ l hl
  let φ : 𝓓_{K}(Point d, ℝ) := ⟨fun y => f (t,y),h.comp (contDiff_const.prodMk contDiff_id),
    fun _ hy => image_eq_zero_of_notMem_tsupport fun he => hy (hs he).2⟩
  obtain ⟨G,hG,hg',he⟩ := hc φ
  have hφ : High.input D K φ = bulk D h t :=
    Lp.ext ((High.input_ae D φ).trans (bulk_ae D h t).symm)
  have hz : G [] = g [] := by rw [hG,High.solution,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,hφ,h₀]; rfl
  have hi : G l = g l := High.ofL2_injective D (by rw [← hg'.word,← hg.word,hz])
  rw [← hi]
  exact (he l hl).trans (mul_le_mul_of_nonneg_left
    (seminorm_bound (φ := φ) hB (jet_space h hb t)) hC)

end NavierStokes.NormalWave
