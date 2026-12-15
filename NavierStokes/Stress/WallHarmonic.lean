module

public import NavierStokes.Stress.WallLocalGreen
public import NavierStokes.Stress.WallGraph

/-!
# Restricting a vertically constant harmonic function to a graph

Only interior equations are required. Their jets extend to the closed
patch by continuity, so either orientation of the graph is allowed.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Stress.External.WallPatch

open HarmonicJet NavierStokes.Potential

variable {D : Domain 3} (P : WallPatch D)

def param : Plane → Point 3 := Subtype.val ∘ P.graph

theorem param_proj (x : Plane) (hx : x ∈ P.U) : projectXY (P.param x) = x := P.proj x hx

theorem param_inj : InjOn P.param P.U := by
  intro x hx y hy he
  exact (P.param_proj x hx).symm.trans ((congrArg projectXY he).trans (P.param_proj y hy))

variable (hP : ContDiffOn ℝ ∞ P.param P.U)

include hP in
theorem param_deriv {x : Plane} (hx : x ∈ P.U) (v : Plane) :
    projectXY (fderiv ℝ P.param x v) = v := by
  have he : projectXY ∘ P.param =ᶠ[𝓝 x] id :=
    eventually_of_mem (P.ho.mem_nhds hx) P.param_proj
  have ht := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x projectXY.differentiableAt
    ((hP.contDiffAt (P.ho.mem_nhds hx)).differentiableAt (by simp)),
    projectXY.fderiv,fderiv_id] at ht
  exact DFunLike.congr_fun ht v

include hP in
theorem param_deriv_inj (x : Plane) (hx : x ∈ P.U) :
    Function.Injective (fderiv ℝ P.param x) :=
  Function.LeftInverse.injective (g := projectXY) (P.param_deriv hP hx)

variable {g : Point 3 → ℝ} {V : Set (Point 3)}

theorem wall_vanish (ho : IsOpen V) (hc : Continuous g)
    (hz : ∀ x ∈ D.carrier ∩ V, g x = 0) {x : Point 3} (hx : x ∈ frontier D.carrier)
    (hv : x ∈ V) : g x = 0 :=
  closure_minimal (s := V ∩ D.carrier) (t := {x | g x = 0})
    (fun y hy => hz y ⟨hy.2,hy.1⟩) (isClosed_eq hc continuous_const)
    (ho.inter_closure ⟨hv,frontier_subset_closure hx⟩)

theorem all_vertical (ho : IsOpen V) (hg : ContDiff ℝ ∞ g)
    (hz : ∀ x ∈ D.carrier ∩ V, dir (axis 2) g x = 0)
    {x : Point 3} (hx : x ∈ frontier D.carrier) (hv : x ∈ V) (v : Point 3) :
    dir (axis 2) (dir v g) x = 0 := by
  apply wall_vanish ho (dir_smooth _ (dir_smooth _ hg)).continuous _ hx hv
  intro y hy
  have he : dir (axis 2) g =ᶠ[𝓝 y] 0 :=
    eventually_of_mem ((D.isOpen.inter ho).mem_nhds hy) hz
  have h : dir v (dir (axis 2) g) y = 0 := by
    rw [dir,he.fderiv_eq];simp
  refine Eq.trans ?_ h
  have hd := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  unfold dir
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

include hP in
theorem graph_direction (hg : ContDiff ℝ ∞ g) {x : Plane} (hx : x ∈ P.U)
    (hz : dir (axis 2) g (P.param x) = 0) (v : Point 3) :
    fderiv ℝ (g ∘ P.param) x (projectXY v) = fderiv ℝ g (P.param x) v := by
  rw [fderiv_comp x (hg.differentiable (by simp) _) ((hP.contDiffAt
    (P.ho.mem_nhds hx)).differentiableAt (by simp)),ContinuousLinearMap.comp_apply]
  have h (w : Point 3) : fderiv ℝ g (P.param x) (Graph.embedXY (projectXY w)) =
      fderiv ℝ g (P.param x) w := by
    change fderiv ℝ g (P.param x) (axis 2) = 0 at hz
    have he := congrArg (fderiv ℝ g (P.param x)) (Graph.embed_project w)
    rwa [map_add,map_smul,hz,smul_zero,add_zero] at he
  rw [← h (fderiv ℝ P.param x _),P.param_deriv hP hx,h]

include hP in
theorem graph_partial (hg : ContDiff ℝ ∞ g) (hz : ∀ x ∈ P.U, dir (axis 2) g (P.param x) = 0)
    (b : Bool) :
    EqOn (HarmonicJet.D b (g ∘ P.param))
      (dir (axis (if b then 1 else 0)) g ∘ P.param) P.U := by
  intro x hx
  have he : projectXY (axis (if b then 1 else 0)) = (axis (if b then 1 else 0) : Plane) := by
    cases b <;> simp [projectXY,axis,EuclideanSpace.single,EuclideanSpace.proj]
  have h := P.graph_direction hP hg hx (hz x hx) (axis (if b then 1 else 0))
  rw [he] at h
  exact h

include hP in
theorem graph_harmonic (ho : IsOpen V) (hm : MapsTo P.param P.U V)
    (hg : ContDiff ℝ ∞ g)
    (hz : ∀ x ∈ D.carrier ∩ V, NavierStokes.Potential.lap g x = 0 ∧ dir (axis 2) g x = 0) :
    HarmonicOnPatch (g ∘ P.param) P.U ∧ ∀ x ∈ P.U,
      normalTrace (P.component 0) (P.component 1) (g ∘ P.param) x =
        fderiv ℝ g (P.param x) (D.normal (P.param x)) := by
  have hv := fun y hy => (hz y hy).2
  have hw (x) (hx : x ∈ P.U) : dir (axis 2) g (P.param x) = 0 :=
    wall_vanish ho (dir_smooth _ hg).continuous hv (P.graph x).property (hm hx)
  have hd (v : Point 3) (x) (hx : x ∈ P.U) : dir (axis 2) (dir v g) (P.param x) = 0 :=
    all_vertical ho hg hv (P.graph x).property (hm hx) v
  have h₂ (b : Bool) (x) (hx : x ∈ P.U) :
      HarmonicJet.D b (HarmonicJet.D b (g ∘ P.param)) x =
      dir (axis (if b then 1 else 0)) (dir (axis (if b then 1 else 0)) g) (P.param x) :=
    (D_congr P.ho (P.graph_partial hP hg hw b) b hx).trans
      (P.graph_partial hP (dir_smooth _ hg) (hd _) b hx)
  refine ⟨⟨hg.comp_contDiffOn hP,?_⟩,?_⟩
  · intro x hx
    have he := wall_vanish ho (lap_smooth hg).continuous
      (fun y hy => (hz y hy).1) (P.graph x).property (hm hx)
    rw [h₂ false x hx,h₂ true x hx]
    change NavierStokes.Potential.lap g (P.param x) = 0 at he
    rwa [NavierStokes.Potential.lap,Fin.sum_univ_three,hd _ x hx,add_zero] at he
  intro x hx
  rw [normalTrace_eq_inner,inner_gradient_left]
  exact P.graph_direction hP hg hx (hw x hx) _

end NavierStokes.Stress.External.WallPatch
