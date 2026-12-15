module

public import NavierStokes.Spaces.HighPressure
public import NavierStokes.Spaces.HighRecovery
import Mathlib.Tactic.Abel

/-!
# Algebraic recovery of the normal pressure derivative

The normal component of the vector Laplacian equals the normal derivative
of divergence, plus a sum of tangential derivatives of velocity gradients.
The Stokes equations therefore recover the normal pressure derivative
without dividing by the normal extension. This also works for nonzero
divergence, as needed after differentiating the system.
-/

@[expose] public section

noncomputable section

namespace NavierStokes.Domain.High

variable {d : ℕ} {D : Domain d} {n : ℕ}

def div (U : Fin d → Dist D) : Dist D := ∑ j, deriv j (U j)

def stokes (U : Fin d → Dist D) (P : Dist D) (i : Fin d) : Dist D :=
  deriv i P - laplace (U i)

def normalD (T : Dist D) : Dist D := ∑ i, mul (normal D i) (deriv i T)

theorem deriv_via_normal (T : Dist D) (p : Fin d) :
    deriv p T = act (Pi.single p (deficit D)) T +
      (∑ i, mul (normal D i) (act (rotate D i p) T)) +
      mul (normal D p) (normalD T) := by
  rw [act_single,deficit,mul_sub,mul_one,mul_sum,normalD,map_sum]
  simp only [act_rotate,map_sub,Finset.sum_sub_distrib,mul_mul]
  have H : (∑ i, mul (normal D i) (mul (normal D p) (deriv i T))) =
      ∑ i, mul (normal D p) (mul (normal D i) (deriv i T)) :=
    Finset.sum_congr rfl fun i _ => mul_commute _ _ _
  rw [H]
  abel

theorem normal_laplace (U : Fin d → Dist D) :
    (∑ i, mul (normal D i) (laplace (U i))) =
      (∑ i, ∑ j, act (rotate D i j) (deriv j (U i))) + normalD (div U) := by
  simp only [normalD,div,laplace_eq,map_sum,act_rotate,Finset.sum_sub_distrib]
  have hh :
      (∑ i, ∑ j, mul (normal D j) (deriv i (deriv j (U i)))) =
        ∑ j, ∑ i, mul (normal D j) (deriv j (deriv i (U i))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => by rw [deriv_comm i j]
  rw [hh,sub_add_cancel]

theorem pressure_normal (U : Fin d → Dist D) (P : Dist D) :
    normalD P = (∑ i, mul (normal D i) (stokes U P i)) +
      ((∑ i, ∑ j, act (rotate D i j) (deriv j (U i))) + normalD (div U)) := by
  rw [← normal_laplace]
  simp only [stokes,normalD,map_sub,Finset.sum_sub_distrib,sub_add_cancel]

variable {U : Fin d → Dist D} {P : Dist D}

theorem Reg.normalD_reg {T : Dist D} (h : Reg (n+1) T) : Reg n (normalD T) :=
  Reg.sum fun i => (h.diff i).times _

theorem stokes_step (hu : ∀ i, Reg (n+1) (U i)) (hp : Reg n P)
    (hdiv : Reg (n+1) (div U)) (hf : ∀ i, Reg n (stokes U P i))
    (hX : ∀ a, Tangent D a → ∀ i, Reg (n+1) (act a (U i)))
    (hY : ∀ a, Tangent D a → Reg n (act a P)) :
    (∀ i, Reg (n+2) (U i)) ∧ Reg (n+1) P := by
  have hn : Reg n (normalD P) := by
    rw [pressure_normal U]
    refine (Reg.sum fun i => (hf i).times _).add ((Reg.sum fun i => Reg.sum fun j =>
      (hu i).act_deriv_reg _ (hX _ (rotate_tangent D i j) i) j).add hdiv.normalD_reg)
  have hgrad (i : Fin d) : Reg n (deriv i P) := by
    rw [deriv_via_normal]
    exact ((hY _ (deficit_tangent D i)).add (Reg.sum fun j =>
      (hY _ (rotate_tangent D j i)).times _)).add (hn.times _)
  refine ⟨fun i => (hu i).recover ?_ (fun a ha => hX a ha i),hp,hgrad⟩
  simpa only [stokes,sub_sub_cancel] using (hgrad i).sub (hf i)

end NavierStokes.Domain.High
