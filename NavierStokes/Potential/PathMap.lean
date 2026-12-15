module

public import NavierStokes.Potential.PathTaylor
public import NavierStokes.Potential.Parameter

/-! Smooth superposition on the space of continuous paths in a closed cylinder. -/

@[expose] public section

open Set Filter Topology Metric
open scoped ContDiff NNReal

noncomputable section

namespace NavierStokes.Potential

abbrev UnitPath (E : Type) [TopologicalSpace E] := C(Icc (0:ℝ) 1,E)

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def pathMul : UnitPath (E →L[ℝ] V) →L[ℝ] UnitPath E →L[ℝ] UnitPath V := by
  let A (F : UnitPath (E →L[ℝ] V)) : UnitPath E →ₗ[ℝ] UnitPath V :=
    { toFun := fun v => ⟨fun x => F x (v x), F.continuous.clm_apply v.continuous⟩
      map_add' := fun v w => ContinuousMap.ext fun x => (F x).map_add _ _
      map_smul' := fun c v => ContinuousMap.ext fun x => (F x).map_smul _ _ }
  have h (F : UnitPath (E →L[ℝ] V)) (v : UnitPath E) : ‖A F v‖ ≤ ‖F‖ * ‖v‖ := by
    apply ((A F v).norm_le (by positivity)).mpr
    exact fun x => ((F x).le_opNorm _).trans
      (mul_le_mul (F.norm_coe_le_norm x) (v.norm_coe_le_norm x) (norm_nonneg (v x)) (norm_nonneg F))
  let L : UnitPath (E →L[ℝ] V) →ₗ[ℝ] UnitPath E →L[ℝ] UnitPath V :=
    { toFun := fun F => (A F).mkContinuous ‖F‖ (h F)
      map_add' := fun F G => by ext; rfl
      map_smul' := fun c F => by ext; rfl }
  refine LinearMap.mkContinuous (E := UnitPath (E →L[ℝ] V))
    (F := UnitPath E →L[ℝ] UnitPath V) (σ := RingHom.id ℝ) L 1 ?_
  intro F
  rw [one_mul]
  exact (L F).opNorm_le_bound (norm_nonneg F) (h F)

theorem pathMul_apply (A : UnitPath (E →L[ℝ] V)) (u : UnitPath E) (s : Icc (0:ℝ) 1) :
    pathMul A u s = A s (u s) := rfl

open Classical in
def pathMap (F : E → V) (u : UnitPath E) : UnitPath V :=
  if h : Continuous (F ∘ u) then ⟨_,h⟩ else 0

end NavierStokes.Potential

namespace NavierStokes.Domain

open Potential

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d : ℕ} {D : Domain d} {F : E × Point d → V}

def tracks (D : Domain d) (E : Type) [NormedAddCommGroup E] :
    Set (UnitPath (E × Point d)) := {u | ∀ s, u s ∈ D.closedTube E}

theorem pathMap_apply (hf : ContDiffOn ℝ ∞ F (D.closedTube E))
    {u : UnitPath (E × Point d)} (hu : u ∈ D.tracks E) (s : Icc (0:ℝ) 1) :
    pathMap F u s = F (u s) := by
  have hc : Continuous (F ∘ u) := hf.continuousOn.comp_continuous u.continuous hu
  rw [pathMap,dite_eq_left hc]
  rfl

theorem pathMap_derivative (hf : ContDiffOn ℝ ∞ F (D.closedTube E))
    {u : UnitPath (E × Point d)} (hu : u ∈ D.tracks E) :
    HasFDerivWithinAt (pathMap F) (pathMul (pathMap (fderivWithin ℝ F (D.closedTube E)) u))
      (D.tracks E) u := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hs : range u ⊆ D.closedTube E := range_subset_iff.mpr hu
  obtain ⟨δ,hδ,he⟩ := closedTube_uniform hf (isCompact_range u.continuous) hs hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hδ),self_mem_nhdsWithin]
    with v hv hv'
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro t
  simp only [ContinuousMap.sub_apply,pathMul_apply,pathMap_apply hf hu,pathMap_apply hf hv',
    pathMap_apply (hf.fderivWithin D.uniqueDiffOn_closedTube (by simp : ∞ + 1 ≤ ∞)) hu]
  exact (he _ (mem_range_self t) _ (hv' t)
    ((ContinuousMap.dist_apply_le_dist t).trans_lt hv)).trans
      (mul_le_mul_of_nonneg_left ((v-u).norm_coe_le_norm t) hε.le)

theorem pathMap_smooth (hf : ContDiffOn ℝ ∞ F (D.closedTube E)) :
    ContDiffOn ℝ ∞ (pathMap F) (D.tracks E) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing V with
  | zero =>
    exact contDiffOn_zero.mpr (fun _ hu => (pathMap_derivative hf hu).continuousWithinAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro u hu
    rw [insert_eq_of_mem hu]
    refine ⟨D.tracks E,self_mem_nhdsWithin,by simp,
      pathMul ∘ pathMap (fderivWithin ℝ F (D.closedTube E)),fun _ hv =>
        pathMap_derivative hf hv,?_⟩
    have hh := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n : ℕ∞ω))
      (E := UnitPath (E × Point d →L[ℝ] V)) (F := UnitPath (E × Point d) →L[ℝ] UnitPath V) pathMul
    exact hh.comp_contDiffOn (ih (hf.fderivWithin D.uniqueDiffOn_closedTube (by simp)))

end NavierStokes.Domain
