module

public import NavierStokes.Theorems.BoundaryDensity
public import NavierStokes.Spaces.Ball
public import NavierStokes.Equations.Rest
public import NavierStokes.Potential.MotionNeumannWall
public import NavierStokes.Remainder.BodyJet
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonzero normal traces in the unit ball

A divergence-free quadratic polynomial has trace xᵢ x on the sphere.
Its negative gives an initial state in the general boundary-control branch.
The polynomial itself is a distinct target with a nonzero prescribed terminal trace.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Examples

variable {d : ℕ}

open Domain Metric

variable (i : Fin d)

def radialField (x : Point d) : Point d :=
  x i • x - (((d:ℝ)+1)/2 * (‖x‖^2-1)) • axis i

theorem radial_smooth : ContDiff ℝ ∞ (radialField i) :=
  ((EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.smul contDiff_id).sub
    ((contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)).smul contDiff_const)

theorem radial_wall {x : Point d} (hx : x ∈ frontier (unitBall d).carrier) :
    radialField i x = x i • x := by
  rw [unitBall_wall,mem_sphere_zero_iff_norm] at hx
  simp [radialField,hx]

theorem radial_deriv (x : Point d) (j : Fin d) :
    fderiv ℝ (radialField i) x (axis j) =
      x i • axis j + (axis j i) • x -
        (((d:ℝ)+1) * x j) • axis i := by
  let A := EuclideanSpace.proj (𝕜:=ℝ) i
  let f := fun y : Point d => ‖y‖^2-1
  let c : ℝ := ((d:ℝ)+1)/2
  have hf : DifferentiableAt ℝ f x :=
    ((contDiff_norm_sq ℝ).sub contDiff_const).differentiable (by simp : ∞ ≠ 0) _
  have he : fderiv ℝ f x (axis j) = 2 * x j := by
    rw [← inner_gradient_left,ball_gradient,real_inner_smul_left]
    simp [axis,EuclideanSpace.inner_single_right]
  change fderiv ℝ (⇑A • (id : Point d → Point d) - (c • f) • (fun _ => axis i)) x (axis j) = _
  rw [fderiv_sub (A.differentiableAt.smul differentiableAt_id)
    ((hf.const_smul c).smul (differentiableAt_const _)),
    fderiv_smul A.differentiableAt differentiableAt_id,
    fderiv_smul (hf.const_smul c) (differentiableAt_const _),
    fderiv_const_smul hf, A.fderiv]
  have hc : c * (2 * x j) = ((d:ℝ)+1)*x j := by unfold c; ring
  simp [he,hc,A]

theorem radial_solenoidal : (unitBall d).SmoothSolenoidal (radialField i) := by
  refine ⟨(radial_smooth i).contDiffOn,fun x _ => ?_⟩
  have he (j : Fin d) : fderiv ℝ (fun y => radialField i y j) x (axis j) =
      x i + (if i = j then x j else 0) - (if i = j then ((d:ℝ)+1)*x j else 0) := by
    rw [axis_component_deriv ((radial_smooth i).differentiable (by simp) _),radial_deriv]
    by_cases h : i = j
    · subst j
      simp [axis,EuclideanSpace.inner_single_right]
    simp [axis,EuclideanSpace.inner_single_right,h,Ne.symm h]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp
  ring


def radialVelocity : (unitBall d).Velocity :=
  ((unitBall d).continuous_mem_bulk (radial_smooth i).continuous).toLp _

theorem radialVelocity_ae :
    ⇑(radialVelocity i) =ᵐ[(unitBall d).bulk] radialField i :=
  ((unitBall d).continuous_mem_bulk (radial_smooth i).continuous).coeFn_toLp

variable [NeZero d]

/-- The normal component is the coordinate function on the sphere.
Its restriction to the open positive hemisphere is nonzero. -/
theorem radial_trace :
    ∃ a : (unitBall d).Wall ℝ, a ≠ 0 ∧
      (⇑a =ᵐ[(unitBall d).surface] fun x => x i) ∧
      (unitBall d).HasTrace (radialVelocity i) ((unitBall d).normalWall a) := by
  let D := unitBall d
  obtain ⟨h,ht,he⟩ := trace_of_closed_smooth (D:=D) (u:=radialVelocity i)
    (radial_smooth i).contDiffOn (radialVelocity_ae i).symm
  let a := D.componentWall h
  have ha : ⇑a =ᵐ[D.surface] fun x => x i := by
    filter_upwards [D.componentWall_ae h,he,D.ae_boundary] with x hx hx' hx''
    change D.componentWall h x = _
    rw [hx,hx',radial_wall i hx'',real_inner_smul_left]
    change _ * ⟪D.normal x,D.normal x⟫ = _
    rw [real_inner_self_eq_norm_sq,D.normal_unit hx'',one_pow,mul_one]
  have hn : D.normalWall a = h := by
    apply Lp.ext
    filter_upwards [D.normalWall_ae a,ha,he,D.ae_boundary] with x hx hx' hy hy'
    rw [hx,hx',hy,radial_wall i hy']
    rfl
  refine ⟨a,?_,ha,hn.symm ▸ ht⟩
  intro hz
  have hzero : ⇑a =ᵐ[D.surface] 0 := by rw [hz]; exact Lp.coeFn_zero ℝ 2 D.surface
  have hm : ∀ᵐ x ∂D.surface, x ∉ hemisphere (axis i) := by
    filter_upwards [ha,hzero] with x hx hy
    intro hp
    have hp' : 0 < x i := by simpa [axis,EuclideanSpace.inner_single_left] using hp.2
    exact hp'.ne (hy.symm.trans hx)
  exact (ball_patches (axis_norm i)).2.1.surface_pos.ne' (by simpa [ae_iff] using hm)

/-- Opposite admissible states, both outside the homogeneous space. -/
theorem radial_data :
    radialVelocity i ∈ (unitBall d).VNormal (frontier (unitBall d).carrier) ∧
    -radialVelocity i ∈ (unitBall d).VNormal (frontier (unitBall d).carrier) ∧
    radialVelocity i ∉ (unitBall d).H ∧ -radialVelocity i ∉ (unitBall d).H ∧
    radialVelocity i ≠ 0 ∧ -radialVelocity i ≠ radialVelocity i := by
  let D := unitBall d
  obtain ⟨a,ha,_,ht⟩ := radial_trace i
  have hd : D.DivFree (radialVelocity i) :=
    Remainder.divFree_smooth (radial_solenoidal i) (radialVelocity_ae i)
  have hd' : D.DivFree (-radialVelocity i) := (D.solenoidal D.carrier).neg_mem hd
  have ht' : D.HasTrace (-radialVelocity i) (D.normalWall (-a)) := by
    rw [map_neg]
    simpa only [neg_one_smul] using ht.smul (-1)
  have ho (b : D.Wall ℝ) : D.OffPatchZero (frontier D.carrier) b := by
    filter_upwards [D.ae_boundary] with x hx using fun h => (h hx).elim
  have hn : radialVelocity i ∉ D.H := fun h => ha ((normalWall_mem_H_iff ht hd).mp h)
  have hz : radialVelocity i ≠ 0 := fun h => hn (h.symm ▸ (D.solenoidal univ).zero_mem)
  refine ⟨mem_VNormal_iff_scalar.mpr ⟨hd,a,ht,ho a⟩,
    mem_VNormal_iff_scalar.mpr ⟨hd',-a,ht',ho (-a)⟩, hn,
    fun h => (neg_ne_zero.mpr ha) ((normalWall_mem_H_iff ht' hd').mp h),
    hz,?_⟩
  intro he
  have he' : (2:ℝ) • radialVelocity i = 0 := by
    rw [two_smul]
    exact (congrArg (· + radialVelocity i) he.symm).trans (neg_add_cancel _)
  exact hz ((smul_eq_zero.mp he').resolve_left two_ne_zero)

/-- Strong continuity at a nonhomogeneous initial state forces the control
to be nonzero almost everywhere on a short initial interval. -/
theorem active_control {D : Domain d} {Γ : Set (Point d)} {x : D.Velocity}
    {g : ℝ → D.Wall ℝ} {u : D.Path} {T : ℝ}
    (hx : x ∉ D.H) (hT : 0 < T) (hu : D.NormalControlled Γ x g u 0 T) :
    ∃ r ∈ Ioc (0:ℝ) T, ∀ᵐ t ∂timeMeasure 0 r, g t ≠ 0 := by
  have h₀ : u 0 ∈ D.Hᶜ := by rw [hu.initial]; exact hx
  have hs : {t | u t ∈ D.Hᶜ} ∈ 𝓝[Icc 0 T] 0 :=
    hu.strong_initial (D.isClosed_H.isOpen_compl.mem_nhds h₀)
  obtain ⟨s,hs',hi⟩ := Metric.mem_nhdsWithin_iff.mp hs
  let r := min T s
  have hr : r ≤ T := min_le_left _ _
  have hm : ae (timeMeasure 0 r) ≤ ae (timeMeasure 0 T) :=
    ae_mono (Measure.restrict_mono_set _ (Ioo_subset_Ioo le_rfl hr))
  refine ⟨r,⟨lt_min hT hs',hr⟩,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hm hu.admissible,hm hu.normal] with t ht ha hn
  have ht' : t < T := ht.2.trans_le hr
  have ht'' : t ∈ ball (0:ℝ) s := by
    rw [mem_ball,dist_zero_right,Real.norm_of_nonneg ht.1.le]
    exact ht.2.trans_le (min_le_right _ _)
  have hx' : u t ∉ D.H := hi ⟨ht'',ht.1.le,ht'.le⟩
  obtain ⟨h,htr,he⟩ := hn
  have hh : h = D.normalWall (g t) := by
    apply Lp.ext
    filter_upwards [he,D.normalWall_ae (g t)] with y hy hy' using hy.trans hy'.symm
  rw [hh] at htr
  exact fun hz => hx' ((normalWall_mem_H_iff htr ha.1).mpr hz)

/-- Tracking starts at a smooth field with nonzero normal trace. The first
branch of Theorem 1.1 applies for every prescribed free trajectory. -/
theorem radial_tracking (hd : d = 2 ∨ d = 3) {τ T : ℝ} (hτ : 0 < τ) (hT : τ < T)
    (v : (unitBall d).Path) (hv : (unitBall d).Free v 0 T) :
    ∃ (g : ℝ → (unitBall d).Wall ℝ) (u : (unitBall d).Path),
      (unitBall d).NormalControlled (frontier (unitBall d).carrier) (-radialVelocity i) g u 0 T ∧
      (∃ r ∈ Ioc (0:ℝ) T, ∀ᵐ t ∂timeMeasure 0 r, g t ≠ 0) ∧
      ∀ t ∈ Icc τ T, u t = v t := by
  let D := unitBall d
  obtain ⟨_,hx,_,hn,_⟩ := radial_data i
  obtain ⟨g,u,hu,he⟩ := (boundaryTracking d hd D _ D.wall_patch τ T hτ hT _ v hv).1
    (D.VNormal_subset_L2Gamma _ hx)
  exact ⟨g,u,hu,active_control hn (hτ.trans hT) hu,he⟩

/-- A concrete free reference with no assumption on an unknown solution. -/
theorem radial_stop (hd : d = 2 ∨ d = 3) {τ T : ℝ} (hτ : 0 < τ) (hT : τ < T) :
    ∃ (g : ℝ → (unitBall d).Wall ℝ) (u : (unitBall d).Path),
      (unitBall d).NormalControlled (frontier (unitBall d).carrier) (-radialVelocity i) g u 0 T ∧
      (∃ r ∈ Ioc (0:ℝ) T, ∀ᵐ t ∂timeMeasure 0 r, g t ≠ 0) ∧
      ∀ t ∈ Icc τ T, u t = 0 :=
  radial_tracking i hd hτ hT 0 ((unitBall d).free_zero 0 T)

/-- The strict L² and H¹ errors of Theorem 1.2 hold together with equality
of the two traces to the same nonzero element of the wall space. -/
theorem radial_density (hd : d = 2 ∨ d = 3) {T η : ℝ} (hT : 0 < T) (hη : 0 < η) :
    ∃ (g : ℝ → (unitBall d).Wall ℝ) (u : (unitBall d).Path),
      (unitBall d).NormalControlled (frontier (unitBall d).carrier) (-radialVelocity i) g u 0 T ∧
      (∃ r ∈ Ioc (0:ℝ) T, ∀ᵐ t ∂timeMeasure 0 r, g t ≠ 0) ∧
      ContinuousWithinAt u (Icc 0 T) T ∧ ‖u T - radialVelocity i‖ < η ∧
      u T - radialVelocity i ∈ (unitBall d).V ∧
      (unitBall d).SmallH1 (u T - radialVelocity i) η ∧ u T ∉ (unitBall d).H ∧
      ∃ h : (unitBall d).Wall (Point d), h ≠ 0 ∧
        (⇑h =ᵐ[(unitBall d).surface] fun x => x i • x) ∧
        (unitBall d).HasTrace (radialVelocity i) h ∧ (unitBall d).HasTrace (u T) h := by
  let D := unitBall d
  obtain ⟨hy,hx,_,hn,_⟩ := radial_data i
  obtain ⟨g,u,hu,hc,hl,hs⟩ := boundaryDensity d hd D _ D.wall_patch T hT _
    (D.VNormal_subset_L2Gamma _ hx) _ (D.VNormal_subset_L2Gamma _ hy) η hη
  obtain ⟨hv,hsmall⟩ := hs hy
  obtain ⟨a,ha,he,ht⟩ := radial_trace i
  have ht' := hv.2.zero_trace.add ht
  rw [sub_add_cancel,zero_add] at ht'
  refine ⟨g,u,hu,active_control hn hT hu,hc,hl,hv,hsmall,?_,D.normalWall a,?_,?_,ht,ht'⟩
  · intro hh
    exact ha (by simpa only [D,component_normalWall] using (ht'.mem_H_iff.mp hh).2)
  · intro hh
    exact ha (by simpa only [D,component_normalWall,map_zero] using congrArg D.componentWall hh)
  filter_upwards [D.normalWall_ae a,he] with x hx he'
  rw [hx,he']
  rfl

end NavierStokes.Examples
