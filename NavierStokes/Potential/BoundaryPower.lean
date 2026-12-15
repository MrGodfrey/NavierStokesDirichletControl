module

public import NavierStokes.Spaces.ZeroExtend
public import NavierStokes.Spaces.TangentRadius
public import NavierStokes.Potential.BoundaryOrder
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! The principal coefficient of the Laplacian at a power of a defining function. -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Potential

variable {d : ℕ} {ρ h : Point d → ℝ}

def dir (v : Point d) (f : Point d → ℝ) (x : Point d) := fderiv ℝ f x v

def lap (f : Point d → ℝ) (x : Point d) :=
  ∑ i : Fin d, dir (axis i) (dir (axis i) f) x

def speed (ρ : Point d → ℝ) (x : Point d) :=
  ∑ i : Fin d, (dir (axis i) ρ x) ^ 2

theorem dir_smooth (v : Point d) (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (dir v h) :=
  (hh.fderiv_right (by simp)).clm_apply contDiff_const

theorem lap_smooth (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (lap h) :=
  ContDiff.sum fun _ _ => dir_smooth _ (dir_smooth _ hh)

theorem speed_smooth (hr : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (speed ρ) :=
  ContDiff.sum fun _ _ => (dir_smooth _ hr).pow _

theorem dir_pow (v : Point d) (hr : ContDiff ℝ ∞ ρ) (hh : ContDiff ℝ ∞ h) (k : ℕ) :
    dir v (fun x => ρ x ^ (k+1) * h x) =
      fun x => ρ x ^ k * (((k : ℝ)+1) * dir v ρ x * h x + ρ x * dir v h x) := by
  funext x
  have hd := hr.differentiable (by simp) x
  unfold dir
  rw [fderiv_fun_mul (hd.fun_pow (k+1)) (hh.differentiable (by simp) x),fderiv_fun_pow _ hd]
  simp only [add_apply,smul_apply,smul_eq_mul,
    Nat.add_sub_cancel,pow_succ]
  ring

theorem lap_pow (hr : ContDiff ℝ ∞ ρ) (hh : ContDiff ℝ ∞ h) (k : ℕ) :
    ∃ g : Point d → ℝ, ContDiff ℝ ∞ g ∧
      lap (fun x => ρ x ^ (k+2) * h x) = fun x =>
        (((k : ℝ)+1) * (k+2)) * (ρ x ^ k * (speed ρ x * h x)) + ρ x ^ (k+1) * g x := by
  let a (v : Point d) := fun x => (((k+1 : ℕ) : ℝ)+1) * dir v ρ x * h x + ρ x * dir v h x
  have ha v : ContDiff ℝ ∞ (a v) :=
    ((contDiff_const.mul (dir_smooth v hr)).mul hh).add (hr.mul (dir_smooth v hh))
  let b (v : Point d) := fun x => ((k : ℝ)+1) * dir v ρ x * dir v h x + dir v (a v) x
  have hb v : ContDiff ℝ ∞ (b v) :=
    ((contDiff_const.mul (dir_smooth v hr)).mul (dir_smooth v hh)).add (dir_smooth v (ha v))
  refine ⟨fun x => ∑ i, b (axis i) x,ContDiff.sum fun _ _ => hb _,?_⟩
  funext x
  simp only [lap,speed,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dir_pow _ hr hh (k+1),dir_pow _ hr (ha _) k]
  simp only [a,b,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem speed_wall (D : Domain d) {x : Point d} (hx : x ∈ frontier D.carrier)
    (hr : ∀ v, fderiv ℝ ρ x v = ⟪D.normal x,v⟫) : speed ρ x = 1 := by
  have h : ⟪D.normal x,D.normal x⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,D.normal_unit hx,one_pow]
  conv_lhs at h => arg 2; rw [← Domain.sum_axis (D.normal x)]
  simp only [sum_inner,real_inner_smul_left] at h
  simpa [speed,dir,hr,axis,EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_left,pow_two] using h

theorem speed_inv (hr : ContDiff ℝ ∞ ρ) :
    ∃ u : Point d → ℝ, ContDiff ℝ ∞ u ∧
      ∀ x, speed ρ x = 1 → ∀ᶠ y in 𝓝 x, speed ρ y * u y = 1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let a := fun x => speed ρ x + χ (speed ρ x)
  have hp (x) : a x ≠ 0 := by
    have hs : 0 ≤ speed ρ x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold a
    rcases hs.eq_or_lt with hz | h
    · simp [← hz,show χ 0 = 1 from χ.eventuallyEq_one.self_of_nhds]
    · exact (add_pos_of_pos_of_nonneg h χ.nonneg).ne'
  have ha : ContDiff ℝ ∞ a := (speed_smooth hr).add (χ.contDiff.comp (speed_smooth hr))
  refine ⟨fun x => (a x)⁻¹,ha.inv hp,?_⟩
  intro x hx
  filter_upwards [(speed_smooth hr).continuous.continuousAt.eventually
    (lt_mem_nhds (by rw [hx];norm_num : (1:ℝ)/2 < speed ρ x))] with y hy
  have hy' : (1:ℝ)/2 < speed ρ y := hy
  have he : χ (speed ρ y) = 0 := χ.zero_of_le_dist (by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact hy'.le.trans (le_abs_self _))
  simp only [a,he,add_zero]
  exact mul_inv_cancel₀ (by linarith)

end NavierStokes.Potential
