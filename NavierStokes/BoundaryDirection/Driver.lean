module

public import NavierStokes.BoundaryDirection.Sources
public import NavierStokes.NormalWave.Mode
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # A scalar temporal mode of a harmonic normal driver -/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {K : Set (Point d)}
  {x : Point d} {k : ℕ} {B : ℝ}

structure Driver (D : Domain d) (J : Set ℝ) (K : Set (Point d)) where
  F : SpaceTime d → ℝ
  p : SpaceTime d → ℝ
  regular : ContDiff ℝ ∞ F
  smooth : ContDiff ℝ ∞ p
  support : tsupport F ⊆ J ×ˢ K
  flux : ∀ t, (∫ x, F (t,x) ∂D.surface) = 0
  laplace : ∀ t x, x ∈ D.carrier → scalarLap (sectionAt p t) x = 0
  normal : ∀ t x, x ∈ frontier D.carrier →
    ⟪-D.normal x,gradient (sectionAt p t) x⟫ = F (t,x)
  off : ∀ t ∉ J, ∀ x ∈ closure D.carrier, p (t,x) = 0

namespace Driver

variable (A : Driver D J K)

def velocity (t : ℝ) := gradient (sectionAt A.p t)
def layer (t : ℝ) (x : Point d) := -(A.velocity t x + A.F (t,x) • D.normalExtension x)

theorem velocity_smooth : ContDiff ℝ ∞ A.velocity.uncurry := by
  have hs : ContDiff ℝ ∞ (Function.uncurry (fun z : SpaceTime d => sectionAt A.p z.1)) :=
    A.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact (InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp (hs.fderiv contDiff_snd (by simp))

theorem layer_smooth : ContDiff ℝ ∞ A.layer.uncurry :=
  (A.velocity_smooth.add (A.regular.smul (D.normalExtension_smooth.comp contDiff_snd))).neg

theorem div (t : ℝ) (hx : x ∈ D.carrier) : Piola.div (A.velocity t) x = 0 :=
  A.laplace _ _ hx

theorem layer_wall (t : ℝ) (hx : x ∈ frontier D.carrier) :
    A.layer t x = -NormalWave.tangential D A.p A.F t x := by
  rw [layer,D.normalExtension_eq hx]
  rfl

theorem tangent (t : ℝ) (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,A.layer t x⟫ = 0 := by
  have h := A.normal t x hx
  rw [inner_neg_left] at h
  rw [A.layer_wall t hx,NormalWave.tangential,inner_neg_right,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,D.normal_unit hx,one_pow,mul_one,← h,add_neg_cancel,neg_zero]

theorem wall (t : ℝ) (hx : x ∈ frontier D.carrier) :
    A.velocity t x + A.layer t x = A.F (t,x) • (-D.normal x) := by
  rw [layer,D.normalExtension_eq hx]
  module

theorem vanish (t : ℝ) (ht : t ∉ J) (x : Point d) : A.F (t,x) = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm => ht (A.support hm).1

theorem velocity_off (t : ℝ) (ht : t ∉ J) (hx : x ∈ closure D.carrier) :
    A.velocity t x = 0 := by
  have he : EqOn (A.velocity t) 0 D.carrier := by
    intro y hy
    have h : sectionAt A.p t =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [D.isOpen.eventually_mem hy] with z hz
      exact A.off t ht z (subset_closure hz)
    rw [velocity,gradient,h.fderiv_eq]
    simp
  exact he.of_subset_closure (grad_smooth (section_smooth A.smooth t)).continuous.continuousOn
    continuousOn_const subset_closure (Subset.refl _) hx

theorem layer_off (t : ℝ) (ht : t ∉ J) (hx : x ∈ closure D.carrier) :
    A.layer t x = 0 := by
  simp [layer,A.velocity_off t ht hx,A.vanish t ht]

def scale (c : ℝ) : Driver D J K where
  F := fun z => c * A.F z
  p := fun z => c * A.p z
  regular := contDiff_const.mul A.regular
  smooth := contDiff_const.mul A.smooth
  support := (closure_mono (show Function.support (fun z => c * A.F z) ⊆
    Function.support A.F from fun _ h => right_ne_zero_of_mul h)).trans A.support
  flux t := by rw [integral_const_mul,A.flux,mul_zero]
  laplace t x hx := by
    change scalarLap (fun y => c * sectionAt A.p t y) x = 0
    rw [scalarLap_scale (section_smooth A.smooth t),A.laplace t x hx,mul_zero]
  normal t x hx := by
    change ⟪-D.normal x,gradient (fun y => c * sectionAt A.p t y) x⟫ = _
    rw [grad_scale (section_smooth A.smooth t),real_inner_smul_right,A.normal t x hx]
  off t ht x hx := by rw [A.off t ht x hx,mul_zero]

theorem scale_layer (c t : ℝ) (x : Point d) : (A.scale c).layer t x = c • A.layer t x := by
  change -(gradient (fun y => c * sectionAt A.p t y) x + (c*A.F (t,x)) • D.normalExtension x) = _
  rw [grad_scale (section_smooth A.smooth t),layer,velocity]
  module

def Bound (k : ℕ) (B : ℝ) := Bounded k A.F B ∧ OnClosure D k A.p B

theorem scale_bound (h : A.Bound k B) (c : ℝ) : (A.scale c).Bound k (‖c‖*B) :=
  ⟨fun z => jet_scale A.regular.contDiffAt (h.1 z) c,
    fun z hz => jet_scale A.smooth.contDiffAt (h.2 z hz) c⟩

end Driver
end NavierStokes.BoundaryDirection
