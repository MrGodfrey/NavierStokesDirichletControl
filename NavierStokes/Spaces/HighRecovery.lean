module

public import NavierStokes.Spaces.HighHessian

/-!
# Iteration of normal derivative recovery

Commuting the Laplacian with a tangential field only costs second
derivatives of the original function. The finite-order induction first
recovers those derivatives and then applies the same assertion to each
tangential derivative, at one lower order.
-/

@[expose] public section

open Set MeasureTheory NavierStokes.Stress
open scoped Distributions ContDiff

noncomputable section

namespace NavierStokes.Domain

namespace High

variable {d : ℕ} {D : Domain d} {n : ℕ} {T : Dist D}

theorem act_sum (a : Field d) (A : Fin d → Dist D) :
    act a (∑ i, A i) = ∑ i, act a (A i) := by
  simp only [act,map_sum]
  rw [Finset.sum_comm]

theorem laplace_act (a : Field d) (T : Dist D) :
    laplace (act a T) = act a (laplace T) +
      ∑ i, (act (fun j => Smooth.D (axis i) (a j)) (deriv i T) +
        deriv i (act (fun j => Smooth.D (axis i) (a j)) T)) := by
  rw [laplace_eq,laplace_eq,act_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [act_deriv,map_add,act_deriv,add_assoc]

theorem Reg.laplace_act_reg (h : Reg (n+2) T) (hf : Reg (n+1) (laplace T))
    (a : Field d) : Reg n (laplace (act a T)) := by
  rw [laplace_act]
  exact (hf.act_reg a).add (Reg.sum fun i => ((h.diff i).act_reg _).add
    ((h.act_reg _).diff i))

end High

open High

variable {d : ℕ} {D : Domain d} {u : D.ScalarH1} {f : D.Bulk ℝ} {n : ℕ}

theorem TGrad.lower (h : D.TGrad (n+1) u) : D.TGrad n u := by
  induction n generalizing u with
  | zero => trivial
  | succ n ih =>
    rw [TGrad]
    intro X hs ht
    obtain ⟨v,hv,hg⟩ := h X hs ht
    exact ⟨v,hv,ih hg⟩

theorem TGrad.recover (h : D.TGrad (n+1) u)
    (hf : Reg n (laplace (ofL2 D u.val.fst))) :
    Reg (n+2) (ofL2 D u.val.fst) := by
  induction n generalizing u with
  | zero =>
    apply (reg_ofH1 u).recover hf
    intro a ha
    obtain ⟨v,hv,_⟩ := h (vector a) (vector_smooth a) ha.inner
    rw [act_ofH1 a u hv]
    exact reg_ofH1 _
  | succ n ih =>
    have hu := ih h.lower hf.lower
    apply hu.recover hf
    intro a ha
    obtain ⟨v,hv,hg⟩ := h (vector a) (vector_smooth a) ha.inner
    have hfv := hu.laplace_act_reg hf a
    rw [act_ofH1 a u hv] at hfv ⊢
    exact ih hg hfv

theorem hasAllGrad_of_tGrad (ht : ∀ n, D.TGrad n u)
    (hf : ∀ φ, D.toDistribution u.val.fst (D.testLaplace φ) = D.toDistribution f φ)
    (hr : D.HasAllGrad f) : D.HasAllGrad u.val.fst := by
  refine hasAllGrad_of_reg fun n => ?_
  have h : Reg n (laplace (ofL2 D u.val.fst)) := by
    rw [laplace_ofL2 hf]
    exact reg_of_all hr _
  exact ((ht (n+1)).recover h).lower.lower

end NavierStokes.Domain
