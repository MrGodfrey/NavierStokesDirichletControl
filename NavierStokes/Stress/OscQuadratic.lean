module

public import NavierStokes.Stress.OscHarmonic
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

open Layers

variable {ι : Type} [Fintype ι] {A : ι → Point d → Point d} {V : Point d → Point d}

def synthesis (c : ι → ℝ) (A : ι → Point d → Point d) (x : Point d) := ∑ i, c i • A i x

theorem synthesis_smooth (c : ι → ℝ) (h : ∀ i, ContDiff ℝ ∞ (A i)) :
    ContDiff ℝ ∞ (synthesis c A) :=
  ContDiff.sum fun i _ => (h i).const_smul (c i)

theorem synthesis_deriv (c : ι → ℝ) (h : ∀ i, ContDiff ℝ ∞ (A i))
    (x v : Point d) : fderiv ℝ (synthesis c A) x v =
      ∑ i, c i • fderiv ℝ (A i) x v := by
  have hd (i : ι) := (h i).differentiable (by simp) x
  unfold synthesis
  erw [fderiv_fun_sum (A := fun i => c i • A i) (fun i _ => (hd i).const_smul _)]
  simp only [fun i => fderiv_const_smul (hd i) (c i),sum_apply,smul_apply]

theorem crossForce_synthesis (c : ι → ℝ) (h : ∀ i, ContDiff ℝ ∞ (A i))
    (hv : ContDiff ℝ ∞ V) (x : Point d) :
    Domain.crossForce V (synthesis c A) x = ∑ i, c i • Domain.crossForce V (A i) x := by
  have hd := hv.differentiable (by simp) x
  have ha (i : ι) := (h i).differentiable (by simp) x
  apply ext_inner_right ℝ
  intro v
  simp only [Domain.crossForce,sum_inner,real_inner_smul_left,inner_sub_left,inner_add_left,
    inner_gradient_left,fderiv_inner_apply ℝ hd
      ((synthesis_smooth c h).differentiable (by simp) x),
    fun i => fderiv_inner_apply ℝ hd (ha i),synthesis_deriv c h]
  unfold synthesis
  simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem crossForce_symm (A B : Point d → Point d) (x : Point d) :
    Domain.crossForce A B x = Domain.crossForce B A x := by
  have he : (fun y => ⟪A y,B y⟫) = fun y => ⟪B y,A y⟫ := funext fun _ => real_inner_comm _ _
  rw [Domain.crossForce,Domain.crossForce,he,add_comm]

theorem crossForce_square (c : ι → ℝ) (h : ∀ i, ContDiff ℝ ∞ (A i)) (x : Point d) :
    Domain.crossForce (synthesis c A) (synthesis c A) x =
      ∑ i, ∑ k, (c i * c k) • Domain.crossForce (A i) (A k) x := by
  rw [crossForce_synthesis c h (synthesis_smooth c h)]
  apply Finset.sum_congr rfl
  intro i _
  rw [crossForce_symm,crossForce_synthesis c h (h i),Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => (mul_smul _ _ _).symm

theorem mixed_synthesis (c : ι → ℝ) (h : ∀ i, ContDiff ℝ ∞ (A i))
    (V : Point d → Point d) (x : Point d) :
    fderiv ℝ V x (synthesis c A x) + fderiv ℝ (synthesis c A) x (V x) =
      ∑ i, c i • (fderiv ℝ V x (A i x) + fderiv ℝ (A i) x (V x)) := by
  rw [synthesis_deriv c h]
  simp only [synthesis,map_sum,map_smul,smul_add,Finset.sum_add_distrib]

variable (n : ι → ℕ) (W : ι → Wave D I Q j) (U : Field d)

theorem mean_coefficients (hn : ∀ i, 0 < n i) (hi : Function.Injective n)
    (t : ℝ) (x : Point d) :
    (∑ l, avg (factor n l) • coefficient W U l t x) =
      ∑ i, Domain.meanForce ((W i).A t) x := by
  classical
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [factor_linear n hn,zero_smul,Finset.sum_const_zero,zero_add,
    factor_quadratic n hn hi,ite_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

def mainWave (t θ : ℝ) := cosineSum n (fun i => (W i).A) t θ

theorem instantaneous (t θ : ℝ) (x : Point d) :
    (∑ l, factor n l θ • coefficient W U l t x) =
      fderiv ℝ (U t) x (mainWave n W t θ x) + fderiv ℝ (mainWave n W t θ) x (U t x) +
        Domain.crossForce (mainWave n W t θ) (mainWave n W t θ) x := by
  let c := fun i => cosine (n i) θ
  let A := fun i => (W i).A t
  have hs (i) : ContDiff ℝ ∞ (A i) := Regular.slice (W i).smooth t
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,show mainWave n W t θ = synthesis c A from rfl,
    mixed_synthesis c hs,crossForce_square c hs]
  rfl

theorem averaged {a b : ℝ} {U : Field d} {W : ι → Wave D (Ioo a b) Q j}
    (P : Projections W U) (hn : ∀ i, 0 < n i) (hi : Function.Injective n)
    (t θ : ℝ) (x : Point d) :
    oscillation (corrector n P) t θ x + gradient (oscPressure n P t θ) x =
      (∑ i, Domain.meanForce ((W i).A t) x) -
      (fderiv ℝ (U t) x (mainWave n W t θ x) + fderiv ℝ (mainWave n W t θ) x (U t x) +
        Domain.crossForce (mainWave n W t θ) (mainWave n W t θ) x) := by
  rw [projection_identity,← mean_coefficients n W U hn hi,← instantaneous]
  simp only [sub_smul,Finset.sum_sub_distrib]

end
end NavierStokes.Stress.Osc
