module

public import NavierStokes.Layers.CollarDerivative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Spatial calculus for complex phases

The quadratic form here is complex bilinear. It is the principal
symbol of the Laplacian, including for a decaying exponential.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

abbrev Scalar (d : ℕ) := Point d → ℂ

def part (i : Fin d) (f : Scalar d) (x : Point d) : ℂ := fderiv ℝ f x (axis i)

def pair (f g : Scalar d) (x : Point d) : ℂ := ∑ i, part i f x * part i g x

def lap (f : Scalar d) (x : Point d) : ℂ := ∑ i, part i (part i f) x

def transport (p u : Scalar d) (x : Point d) : ℂ := 2 * pair p u x + lap p x * u x

variable {x : Point d} {f g r p u : Scalar d}

theorem part_smooth (h : ContDiffAt ℝ ∞ f x) (i : Fin d) : ContDiffAt ℝ ∞ (part i f) x :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem pair_smooth (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (pair f g) x :=
  ContDiffAt.sum fun i _ => (part_smooth hf i).mul (part_smooth hg i)

theorem lap_smooth (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (lap f) x :=
  ContDiffAt.sum fun i _ => part_smooth (part_smooth hf i) i

theorem transport_smooth (hp : ContDiffAt ℝ ∞ p x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (transport p u) x :=
  (contDiffAt_const.mul (pair_smooth hp hu)).add ((lap_smooth hp).mul hu)

theorem pair_symm (f g : Scalar d) : pair f g = pair g f :=
  funext fun _ => Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem part_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (i : Fin d) :
    part i (fun z => f z + g z) x = part i f x + part i g x := by
  rw [part,fderiv_fun_add (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  rfl

theorem part_mul (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (i : Fin d) :
    part i (fun z => f z * g z) x = f x * part i g x + g x * part i f x := by
  rw [part,fderiv_fun_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  rfl

theorem part_pow (hr : ContDiffAt ℝ ∞ r x) (k : ℕ) (i : Fin d) :
    part i (fun z => r z ^ (k+1)) x = (k+1 : ℂ) * r x ^ k * part i r x := by
  simp only [part,fderiv_fun_pow (k+1) (hr.differentiableAt (by simp)),nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,smul_apply,smul_eq_mul]

theorem pair_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (p : Scalar d) :
    pair p (fun z => f z + g z) x = pair p f x + pair p g x := by
  simp only [pair,part_add hf hg,mul_add,Finset.sum_add_distrib]

theorem pair_mul (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (p : Scalar d) :
    pair p (fun z => f z * g z) x = f x * pair p g x + g x * pair p f x := by
  simp only [pair,part_mul hf hg,mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pair_power (hr : ContDiffAt ℝ ∞ r x) (hu : ContDiffAt ℝ ∞ u x)
    (k : ℕ) (p : Scalar d) :
    pair p (fun z => r z ^ (k+1) * u z) x =
      r x ^ k * ((k+1 : ℂ) * u x * pair p r x + r x * pair p u x) := by
  rw [pair_mul (hr.pow _) hu]
  simp only [pair,part_pow hr,mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem square_power (hr : ContDiffAt ℝ ∞ r x) (hu : ContDiffAt ℝ ∞ u x)
    (k : ℕ) :
    let f : Scalar d := fun z => r z ^ (k+1) * u z
    pair f f x = (r x ^ k)^2 * (((k+1 : ℂ)*u x)^2 * pair r r x +
      2*(k+1 : ℂ)*u x * r x * pair r u x + r x ^ 2 * pair u u x) := by
  dsimp only
  rw [pair_power hr hu, pair_symm _ r, pair_symm _ u, pair_power hr hu,
    pair_power hr hu,pair_symm u r]
  ring

theorem square_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    let v : Scalar d := fun z => f z + g z
    pair v v x = pair f f x + 2 * pair f g x + pair g g x := by
  dsimp only
  rw [pair_add hf hg,pair_symm _ f,pair_symm _ g,pair_add hf hg,pair_add hf hg,pair_symm g f]
  ring

theorem transport_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (p : Scalar d) :
    transport p (fun z => f z + g z) x = transport p f x + transport p g x := by
  simp only [transport,pair_add hf hg]
  ring

theorem transport_power (hr : ContDiffAt ℝ ∞ r x) (hu : ContDiffAt ℝ ∞ u x)
    (k : ℕ) (p : Scalar d) :
    transport p (fun z => r z ^ (k+1) * u z) x =
      r x ^ k * (2 * (k+1 : ℂ) * u x * pair p r x + r x * transport p u x) := by
  simp only [transport,pair_power hr hu]
  ring

end NavierStokes.NormalWave
