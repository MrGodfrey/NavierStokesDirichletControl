module

public import NavierStokes.Spaces.HighField
import Mathlib.Tactic.Abel

/-!
# Recovering normal derivatives from the scalar Laplacian

The algebra is global and does not require the normal extension to have
unit length away from the wall. The trace of the Hessian supplies the
missing component in the normal direction.
-/

@[expose] public section

open Set MeasureTheory NavierStokes.Stress
open scoped Distributions ContDiff

noncomputable section

namespace NavierStokes.Domain

namespace High

variable {d : ℕ} {D : Domain d} {n : ℕ} {T : Dist D}

theorem act_deriv (a : Field d) (T : Dist D) (i : Fin d) :
    deriv i (act a T) = act a (deriv i T) + act (fun j => Smooth.D (axis i) (a j)) T := by
  simp only [act,map_sum,deriv_mul,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [deriv_comm i j]

theorem Reg.act_reg (h : Reg (n+1) T) (a : Field d) : Reg n (act a T) :=
  Reg.sum fun i => (h.diff i).times (a i)

theorem Reg.act_deriv_reg (h : Reg (n+1) T) (a : Field d) (ha : Reg (n+1) (act a T))
    (i : Fin d) : Reg n (act a (deriv i T)) := by
  have hh := ha.diff i
  rw [act_deriv] at hh
  simpa only [add_sub_cancel_right] using hh.sub (h.act_reg (fun j => Smooth.D (axis i) (a j)))

theorem act_rotate (D : Domain d) (i j : Fin d) (T : Dist D) :
    act (rotate D i j) T = mul (normal D i) (deriv j T) - mul (normal D j) (deriv i T) := by
  rw [rotate,act_sub,act_single,act_single]

def flux (T : Dist D) (q : Fin d) : Dist D :=
  ∑ i, mul (normal D i) (deriv i (deriv q T))

theorem flux_eq (T : Dist D) (q : Fin d) :
    flux T q = (∑ i, act (rotate D i q) (deriv i T)) + mul (normal D q) (laplace T) := by
  simp only [flux,act_rotate,Finset.sum_sub_distrib,laplace_eq,map_sum,sub_add_cancel]
  exact Finset.sum_congr rfl fun i _ => by rw [deriv_comm q i]

theorem hessian_eq (T : Dist D) (p q : Fin d) :
    deriv p (deriv q T) =
      act (Pi.single p (deficit D)) (deriv q T) +
      (∑ i, mul (normal D i) (act (rotate D i p) (deriv q T))) +
      mul (normal D p) (flux T q) := by
  rw [act_single,deficit,mul_sub,mul_one,mul_sum,flux,map_sum]
  simp only [act_rotate,map_sub,Finset.sum_sub_distrib,mul_mul]
  have H : (∑ i, mul (normal D i) (mul (normal D p) (deriv i (deriv q T)))) =
      ∑ i, mul (normal D p) (mul (normal D i) (deriv i (deriv q T))) :=
    Finset.sum_congr rfl fun i _ => mul_commute _ _ _
  rw [H]
  abel

theorem Reg.recover (h : Reg (n+1) T) (hf : Reg n (laplace T))
    (ha : ∀ a, Tangent D a → Reg (n+1) (act a T)) : Reg (n+2) T := by
  have ht (a) (h' : Tangent D a) (i : Fin d) : Reg n (act a (deriv i T)) :=
    h.act_deriv_reg a (ha _ h') i
  have hflux (q : Fin d) : Reg n (flux T q) := by
    rw [flux_eq]
    exact (Reg.sum (fun i => ht _ (rotate_tangent D i q) i)).add (hf.times _)
  refine ⟨h,fun q => ⟨h.diff q,?_⟩⟩
  intro p
  rw [hessian_eq]
  exact ((ht _ (deficit_tangent D p) q).add (Reg.sum fun i =>
    (ht _ (rotate_tangent D i p) q).times (normal D i))).add ((hflux q).times _)

end High

open High

variable {d : ℕ} {D : Domain d} {u : D.ScalarH1} {f : D.Bulk ℝ}

theorem TGrad.hasTwoGrad (h : D.TGrad 1 u)
    (hf : ∀ φ, D.toDistribution u.val.fst (D.testLaplace φ) = D.toDistribution f φ) :
    D.HasTwoGrad u := by
  apply Reg.hasTwoGrad
  apply (reg_ofH1 u).recover
  · rw [laplace_ofL2 hf]
    exact reg_ofL2 _
  intro a ha
  obtain ⟨v,hv,_⟩ := h (vector a) (vector_smooth a) ha.inner
  rw [act_ofH1 a u hv]
  exact reg_ofH1 _

end NavierStokes.Domain
