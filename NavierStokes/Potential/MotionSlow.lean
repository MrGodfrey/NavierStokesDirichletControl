module

public import NavierStokes.Potential.MotionBounds
public import NavierStokes.Layers.CollarSpaceTime

/-! # Smooth controlled slow fields and the mean slip signal -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {B ω₀ : Set (Point d)} {I : Set ℝ} {ε κ : ℝ}

namespace SlipFamily

variable (A : D.SlipFamily B I κ)

def signal (t : ℝ) (x : Point d) : Point d := WithLp.toLp 2 (fun i => A.mean i t x)

theorem signal_apply (t : ℝ) (x : Point d) (i : Fin d) : A.signal t x i = A.mean i t x := rfl

theorem smooth (i : Fin d) : D.ScalarFamily (A.mean i) := weightedSlip_smooth A.n A.mode i

theorem wallFamily : D.WallFamily A.signal := A.smooth

theorem signal_support : tsupport A.signal ⊆ I := by
  intro t ht
  by_contra hn
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
  have hz : ∀ᶠ s in 𝓝 t, ∀ l, (A.mode l).U s = 0 :=
    eventually_all.mpr fun l => notMem_tsupport_iff_eventuallyEq.mp
      (fun h => hn ((A.mode l).support h))
  filter_upwards [hz] with s hs
  funext x
  apply PiLp.ext
  intro i
  simp [signal_apply,mean,weightedSlip,D.slip_apply,WallMode.components,hs]

theorem signal_tangent (t : ℝ) {x : Point d} (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,A.signal t x⟫ = 0 := by
  have hU (l) : ∑ i, D.wallN i x * (A.mode l).components i t x = 0 := by
    have h := ((A.mode l).generated.spatial t).tangent x hx
    rw [← sum_axis ((A.mode l).U t x),inner_sum] at h
    simp only [real_inner_smul_right] at h
    simpa [wallN,D.normalExtension_eq hx,WallMode.components,axis,
      EuclideanSpace.inner_single_right,mul_comm] using h
  have hP (Y : WallComponents d) : ∑ i, D.wallN i x * D.projectWall Y i t x = 0 := by
    simp only [projectWall,normalFamily,Pi.sub_apply,Pi.mul_apply,Finset.sum_apply,
      mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul]
    change (∑ i, D.wallN i x * Y i t x) - (∑ i, D.wallN i x * D.wallN i x) *
      (∑ i, D.wallN i x * Y i t x) = 0
    rw [wallN_unit hx,one_mul,sub_self]
  have hE (l) : ∑ i, D.wallN i x * D.wallExpansion (A.mode l).components i t x = 0 := by
    simp only [wallExpansion,Finset.sum_apply,Pi.mul_apply,← Finset.mul_sum,← mul_assoc,
      ← Finset.sum_mul,hU,zero_mul]
  have hS (l) : ∑ i, D.wallN i x * D.slip (A.mode l).components i t x = 0 := by
    simp only [slip,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    simp_rw [mul_left_comm (D.wallN _ x) (-1/4:ℝ),← Finset.mul_sum,mul_add,
      Finset.sum_add_distrib,mul_left_comm (D.wallN _ x) (2:ℝ),← Finset.mul_sum,hP,hE]
    simp
  rw [← sum_axis (A.signal t x),inner_sum]
  simp only [real_inner_smul_right,signal_apply,mean,weightedSlip,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  simp_rw [mul_assoc,← Finset.mul_sum]
  rw [show (∑ i, D.slip (A.mode l).components i t x * ⟪D.normal x,axis i⟫) = 0 from by
    simpa [axis,EuclideanSpace.inner_single_right,wallN,D.normalExtension_eq hx,mul_comm] using
      hS l,mul_zero]

end SlipFamily

/-- The slow field of §3.3. The initial datum and terminal approximation
are stated separately so the same structure is usable on later layers. -/
structure SlowFlow (D : Domain d) (B ω₀ : Set (Point d)) (ε κ : ℝ) where
  A : D.SlipFamily B (Ioo 0 ε) κ
  U : ℝ → Point d → Point d
  p : ℝ → Point d → ℝ
  f : SpaceTime d → Point d
  smooth : ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ closure D.carrier)
  pressure : D.ScalarFamily p
  force : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  support : tsupport f ⊆ Ioo 0 ε ×ˢ ω₀
  solenoidal : ∀ t ∈ Icc 0 ε, D.SmoothSolenoidal (U t)
  equation : ∀ t ∈ Icc 0 ε, ∀ x ∈ D.carrier, D.pointNS U p t x = f (t,x)
  wall : ∀ t ∈ Icc 0 ε, ∀ x ∈ frontier D.carrier, ∀ i, U t x i = A.mean i t x

theorem SlowFlow.wall_zero (S : D.SlowFlow B ω₀ ε κ) {t : ℝ} (ht : t ∉ Ioo 0 ε) :
    ∀ᶠ s in 𝓝 t, s ∈ Icc 0 ε → EqOn (S.U s) 0 (frontier D.carrier) := by
  have h : t ∉ tsupport S.A.signal := fun h => ht (S.A.signal_support h)
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with s hs hi x hx
  apply PiLp.ext
  intro i
  rw [S.wall s hi x hx,← S.A.signal_apply,hs]
  rfl

end NavierStokes.Domain
