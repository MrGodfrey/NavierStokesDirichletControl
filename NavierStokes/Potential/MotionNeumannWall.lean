module

public import NavierStokes.Potential.MotionNeumann
public import NavierStokes.Potential.RungeWall
public import NavierStokes.Stokes.PressureBoundary
import NavierStokes.Spaces.KernelError
import NavierStokes.Spaces.SmoothGradient

/-! # The classical Neumann gradient and its pointwise normal trace -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

theorem trace_of_closed_smooth [NeZero d] {u : D.Bulk E} {F : Point d → E}
    (h : ContDiffOn ℝ ∞ F (closure D.carrier)) (he : F =ᵐ[D.bulk] u) :
    ∃ a : D.Wall E, D.HasTrace u a ∧ ⇑a =ᵐ[D.surface] F := by
  obtain ⟨G,hG,hc,heG⟩ := D.extend_closure h
  have hm (i : Fin d) : MemLp (fun x => fderiv ℝ G x (axis i)) 2 D.bulk :=
    D.continuous_mem_bulk ((hG.continuous_fderiv (by simp)).clm_apply continuous_const)
  let g : D.Derivs E := WithLp.toLp 2 fun i => (hm i).toLp _
  have hr : D.Represents (WithLp.toLp 2 (u,g)) G := by
    refine ⟨hG,he.symm.trans ?_,fun i => (hm i).coeFn_toLp⟩
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact heG (subset_closure hx)
  have ha : MemLp G 2 D.surface := hG.continuous.memLp_of_hasCompactSupport hc
  exact ⟨ha.toLp _,⟨g,hr.hasGrad,subset_closure ⟨G,hr,ha.coeFn_toLp⟩⟩,
    ha.coeFn_toLp.trans (D.ae_boundary.mono fun _ hx => (heG (frontier_subset_closure hx)).symm)⟩

variable [NeZero d] (D)

def neumannPotential (f : D.Bulk ℝ) := D.highRep (D.neumann f).val.fst

def neumannGradient (f : D.Bulk ℝ) :=
  gradientWithin (D.neumannPotential f) (closure D.carrier)

variable {f : D.Bulk ℝ} {F : Point d → ℝ} {x : Point d}

theorem neumann_all_on (h : ContDiffOn ℝ ∞ F (closure D.carrier)) (he : ⇑f =ᵐ[D.bulk] F) :
    D.HasAllGrad (D.neumann f).val.fst := by
  obtain ⟨G,hG,_,heG⟩ := D.extend_closure h
  apply D.neumann_all hG
  refine he.trans ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact heG (subset_closure hx)

theorem neumannGradient_smooth (ha : D.HasAllGrad (D.neumann f).val.fst) :
    ContDiffOn ℝ ∞ (D.neumannGradient f) (closure D.carrier) :=
  (InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp_contDiffOn
    (ha.highRep_smoothOn.1.fderivWithin D.uniqueDiffOn_closure (by simp))

theorem neumannGradient_coord {g : List (Fin d) → D.Bulk ℝ}
    (hg : D.GradTower g) (he : g [] = (D.neumann f).val.fst)
    (hx : x ∈ closure D.carrier) (i : Fin d) :
    D.neumannGradient f x i = D.highRep (g [i]) x := by
  have h : ⟪D.neumannGradient f x,axis i⟫ = D.highRep (g [i]) x := by
    rw [neumannGradient,inner_gradientWithin_left,neumannPotential,← he]
    exact hg.highRep_axis [] hx i
  simpa [axis,EuclideanSpace.inner_single_right] using h

theorem neumannGradient_ae (ha : D.HasAllGrad (D.neumann f).val.fst) :
    D.neumannGradient f =ᵐ[D.bulk] D.vectorize (D.neumann f).val.snd := by
  obtain ⟨g,he,hg⟩ := ha
  have hq : D.HasGrad (g []) (D.neumann f).val.snd := by
    rw [he]
    exact (D.neumann _).property
  rw [hq.unique (hg [])]
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
    D.vectorize_ae (WithLp.toLp 2 (fun i => g [i])),
    eventually_all.mpr (fun i => hg.highRep_ae [i])] with y hy hv hh
  apply PiLp.ext
  intro i
  rw [D.neumannGradient_coord hg he (subset_closure hy) i,hv i]
  exact hh i

theorem neumannGradient_wall (ha : D.HasAllGrad (D.neumann f).val.fst)
    (hx : x ∈ frontier D.carrier) : ⟪D.normal x,D.neumannGradient f x⟫ = 0 := by
  obtain ⟨a,ht,he⟩ := trace_of_closed_smooth (D.neumannGradient_smooth ha) (D.neumannGradient_ae ha)
  have h := D.componentWall_ae a
  rw [D.neumann_zero_normal f ht] at h
  refine wall_zero_of_integral hx isOpen_univ (mem_univ _)
    (D.normal_continuousOn.inner (𝕜 := ℝ)
      ((D.neumannGradient_smooth ha).continuousOn.mono frontier_subset_closure)) ?_
  intro φ _ _
  apply integral_eq_zero_of_ae
  filter_upwards [he,h,Lp.coeFn_zero ℝ 2 D.surface] with y hy hh hz
  change (0 : D.Wall ℝ) y = ⟪a y,D.normal y⟫ at hh
  rw [← hy,real_inner_comm,← hh,hz,Pi.zero_apply,mul_zero]

theorem neumannGradient_div (ha : D.HasAllGrad (D.neumann f).val.fst)
    (hc : ContinuousOn F (closure D.carrier)) (he : ⇑(D.centered f) =ᵐ[D.bulk] F)
    (hx : x ∈ D.carrier) :
    ∑ i, fderiv ℝ (fun y => D.neumannGradient f y i) x (axis i) = F x := by
  obtain ⟨g,h0,hg⟩ := ha
  rw [← D.neumann_classical_sum hg h0 hc he (subset_closure hx)]
  apply Finset.sum_congr rfl
  intro i _
  have h : EqOn (fun y => D.neumannGradient f y i) (D.highRep (g [i]))
      (closure D.carrier) := fun _ hy => D.neumannGradient_coord hg h0 hy i
  rw [← fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure),
    fderivWithin_congr' h (subset_closure hx),hg.highRep_axis _ (subset_closure hx)]

end NavierStokes.Domain
