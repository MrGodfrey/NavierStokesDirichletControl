module

public import NavierStokes.BoundaryDirection.Synthesis
public import NavierStokes.Layers.CollarSpaceTime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Surface divergence on mixed ambient jets -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Linear NormalWave

variable {d : ℕ} {D : Domain d}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {B : ℝ} {k : ℕ}

theorem derivative_jets (h : JetBound (k+1) f x B) :
    JetBound k (fderiv ℝ f) x B := by
  intro j hj
  rw [norm_iteratedFDeriv_fderiv]
  exact h _ (Nat.succ_le_succ hj)

theorem slot_deriv {G : SpaceTime d → F} (hg : ContDiff ℝ ∞ G)
    (p : SpaceTime d) (v : Point d) :
    fderiv ℝ (sectionAt G p.1) p.2 v = fderiv ℝ G p (0,v) := by
  have h : HasFDerivAt (fun x : Point d => (p.1,x))
      (ContinuousLinearMap.inr ℝ ℝ (Point d)) p.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  change fderiv ℝ (G ∘ fun x : Point d => (p.1,x)) p.2 v = _
  rw [((hg.differentiable (by simp) p).hasFDerivAt.comp p.2 h).fderiv]
  rfl

variable (D) {G : SpaceTime d → Point d}

def surface (G : SpaceTime d → Point d) (p : SpaceTime d) :=
  D.surfaceDiv (sectionAt G p.1) p.2

theorem surface_smooth (h : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (surface D G) :=
  Domain.surfaceDiv_family (F := sectionAt G) h

theorem surface_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B : ℝ} {G : SpaceTime d → Point d},
      ContDiff ℝ ∞ G → OnClosure D (k+1) G B →
      OnClosure D k (surface D G) (C*B) := by
  let A := fun i x => ((0:ℝ),D.wallAxis i x)
  let L := fun i : Fin d => EuclideanSpace.proj (𝕜 := ℝ) i
  have ha (i) : ContDiff ℝ ∞ (A i) := contDiff_const.prodMk (D.wallAxis_smooth i)
  choose R hR hr using fun i => static_jets D.compact_closure (ha i) k
  let M := fun i => ‖L i‖ * 2^k * R i
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ M i :=
    fun i _ => mul_nonneg (by positivity) (hR i)
  have hM := Finset.sum_nonneg hm
  refine ⟨d * ∑ i, M i,by positivity,?_⟩
  intro B G h hb p hp
  let H := fun i (p : SpaceTime d) => L i (fderiv ℝ G p (A i p.2))
  have hu : surface D G = fun p => ∑ i, H i p := by
    funext p
    unfold surface Domain.surfaceDiv
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (L i) (slot_deriv h p (D.wallAxis i p.2))
  have hs (i) : ContDiff ℝ ∞ (fun p : SpaceTime d => fderiv ℝ G p (A i p.2)) :=
    (h.fderiv_right (by simp)).clm_apply ((ha i).comp contDiff_snd)
  rw [hu,mul_assoc]
  apply jet_dsum (fun i => (L i).contDiff.comp (hs i))
  intro i
  have h' := (derivative_jets (hb p hp)).clm_apply (hr i p hp)
    (h.fderiv_right (by simp)).contDiffOn ((ha i).comp contDiff_snd).contDiffOn
    isOpen_univ (mem_univ _)
  refine (h'.map (hs i).contDiffAt (L i)).mono ?_
  rw [show ‖L i‖ * (2^k * B * R i) = M i * B by unfold M;ring]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum hm (Finset.mem_univ i))
    (hb p hp).nonneg

end NavierStokes.BoundaryDirection
