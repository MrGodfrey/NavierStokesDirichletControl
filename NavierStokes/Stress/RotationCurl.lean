module

public import NavierStokes.Stress.RotationReach
public import NavierStokes.Stress.SpinMode
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

variable {p : Point 3} {φ : Smooth (Point 3)}

def curl (φ : Smooth (Point 3)) (x : Point 3) : Point 3 :=
  ev x (Smooth.D (axis 1) φ) • axis 0 - ev x (Smooth.D (axis 0) φ) • axis 1

theorem curl_smooth (φ : Smooth (Point 3)) : ContDiff ℝ ∞ (curl φ) :=
  ((regular (Smooth.D (axis 1) φ)).smul (contDiff_const (c := (axis 0 : Point 3)))).sub
    ((regular (Smooth.D (axis 0) φ)).smul (contDiff_const (c := (axis 1 : Point 3))))

theorem curl_support (φ : Smooth (Point 3)) : tsupport (curl φ) ⊆ tsupport φ.val := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have hz (v : Point 3) : ev x (Smooth.D v φ) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := (Smooth.D v φ).val) (mt (@tsupport_D _ _ _ v φ x) hn)
  exact hx (by simp [curl,hz])

theorem curl_div (φ : Smooth (Point 3)) (x : Point 3) : Piola.div (curl φ) x = 0 := by
  rw [Piola.div,Piola.tr_eq_sum]
  simp only [Osc.coordinate_deriv ((curl_smooth φ).differentiable (by simp) x)]
  have h₀ : (fun y => curl φ y 0) = (Smooth.D (axis 1) φ).val := by
    funext y
    simp [curl,axis,EuclideanSpace.single]; rfl
  have h₁ : (fun y => curl φ y 1) = -(Smooth.D (axis 0) φ).val := by
    funext y
    simp [curl,axis,EuclideanSpace.single]; rfl
  have h₂ : (fun y => curl φ y 2) = 0 := by
    funext y
    simp [curl,axis,EuclideanSpace.single]
  rw [Fin.sum_univ_three,h₀,h₁,h₂,fderiv_neg]
  simp only [neg_apply,← D_apply,D_comm (axis 0) (axis 1) φ]
  simp

theorem scalar_int (hc : HasCompactSupport φ.val) (g : Smooth (Point 3)) :
    Integrable (fun x => ev x φ * ev x g) volume :=
  ((regular φ).continuous.mul (regular g).continuous).integrable_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)

theorem curl_pair (hc : HasCompactSupport φ.val) (g : Smooth (Point 3)) (v : Point 3) :
    (∫ x, ev x (Smooth.D v φ) * ev x g) = -(∫ x, ev x φ * ev x (Smooth.D v g)) := by
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := φ.val) (g := g.val)
    (scalar_int (φ := Smooth.D v φ) (hc.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_D _ _)) g) (scalar_int hc (Smooth.D v g)) (scalar_int hc g)
    (fun x _ => diff φ x) (fun x _ => diff g x)
  rw [← neg_inj,neg_neg]
  exact hh.symm


theorem curl_torque (hc : HasCompactSupport φ.val) (hs : tsupport φ.val ⊆ D.carrier)
    (hp : p 2 = 1) :
    (∫ x, ⟪curl φ x,field p x⟫ ∂D.bulk) = 2 * ∫ x, φ.val x := by
  let P : Smooth (Point 3) := ⟨fun x => p 0 - x 1,
    (contDiff_const (n := ∞) (c := p 0)).sub (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff⟩
  let R : Smooth (Point 3) := ⟨fun x => p 1 + x 0,
    (contDiff_const (n := ∞) (c := p 1)).add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff⟩
  have hP (x : Point 3) : ev x (Smooth.D (axis 1) P) = -1 := by
    rw [D_apply]
    change fderiv ℝ (fun y : Point 3 => p 0 - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) y) x (axis 1) = _
    rw [fderiv_const_sub,ContinuousLinearMap.fderiv]
    simp [axis,EuclideanSpace.single]
  have hR (x : Point 3) : ev x (Smooth.D (axis 0) R) = 1 := by
    rw [D_apply]
    change fderiv ℝ (fun y : Point 3 => p 1 + EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) y) x (axis 0) = _
    rw [fderiv_const_add,ContinuousLinearMap.fderiv]
    simp [axis,EuclideanSpace.single]
  have he (x : Point 3) : ⟪curl φ x,field p x⟫ =
      ev x (Smooth.D (axis 1) φ) * ev x P - ev x (Smooth.D (axis 0) φ) * ev x R := by
    rw [curl,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm (field p x) (axis 0),real_inner_comm (field p x) (axis 1),NavierStokes.Potential.inner_axis,
      NavierStokes.Potential.inner_axis,field_apply,hp]
    simp [axis,EuclideanSpace.single]
    rfl
  have hi (v) (g : Smooth (Point 3)) := scalar_int (φ := Smooth.D v φ)
    (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_D _ _)) g
  change (∫ x in D.carrier, ⟪curl φ x,field p x⟫) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp_rw [he]
    rw [integral_sub (hi _ P) (hi _ R),curl_pair hc,curl_pair hc]
    simp only [hP,hR,mul_neg_one,mul_one,integral_neg,neg_neg,sub_neg_eq_add,two_mul]
    rfl
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (f := curl φ) (x := x)
    (fun h => hx (hs (curl_support φ h))),inner_zero_left]


structure UnitTorque (D : Domain 3) (Q : Set (Point 3)) (p : Point 3) where
  P : Point 3 → Point 3
  smooth : ContDiff ℝ ∞ P
  compact : HasCompactSupport P
  inside : tsupport P ⊆ Q
  div : ∀ x, Piola.div P x = 0
  unit : (∫ x, ⟪P x,field p x⟫ ∂D.bulk) = 1

theorem unitTorque (hQ : D.IsInteriorControl Q) (hp : p 2 = 1) :
    Nonempty (UnitTorque D Q p) := by
  obtain ⟨x,hx⟩ := hQ.1
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hQ.2.1.mem_nhds hx)
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let φ : Smooth (Point 3) := ⟨fun z => (1/2 : ℝ) * b.normed volume z,
    (contDiff_const (c := (1/2 : ℝ))).mul b.contDiff_normed⟩
  have hφ : tsupport φ.val ⊆ Q :=
    (tsupport_mul_subset_right (f := fun _ => (1/2 : ℝ)) (g := b.normed volume)).trans
      (by rw [b.tsupport_normed_eq];exact hs)
  have hc : HasCompactSupport φ.val :=
    (b.hasCompactSupport_normed (μ := volume)).of_isClosed_subset (isClosed_tsupport _)
      tsupport_mul_subset_right
  refine ⟨⟨curl φ,curl_smooth φ,hc.of_isClosed_subset (isClosed_tsupport _) (curl_support φ),
    (curl_support φ).trans hφ,curl_div φ,?_⟩⟩
  rw [curl_torque hc (hφ.trans hQ.2.2) hp]
  change 2 * (∫ z, (1/2 : ℝ) * b.normed volume z) = 1
  rw [integral_const_mul,b.integral_normed]
  norm_num

end
end NavierStokes.Stress.Rotation
