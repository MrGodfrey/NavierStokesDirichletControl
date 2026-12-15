module

public import NavierStokes.Stokes.NormalAlgebra

/-!
# Normal recovery at finite orders for the Stokes system

At each step the differentiated divergence is allowed to be nonzero.
Commuting a smooth vector field through divergence costs one derivative
of velocity. Commuting it through the Stokes operator costs two velocity
derivatives and one pressure derivative.
-/

@[expose] public section

noncomputable section

namespace NavierStokes.Domain.High

open NavierStokes.Stress

variable {d : ℕ} {D : Domain d} {n : ℕ} {U : Fin d → Dist D} {P : Dist D}

theorem div_act (U : Fin d → Dist D) (a : Field d) :
    div (fun i => act a (U i)) = act a (div U) +
      ∑ i, act (fun j => Smooth.D (axis i) (a j)) (U i) := by
  simp only [div,act_deriv,act_sum,Finset.sum_add_distrib]

theorem stokes_act (U : Fin d → Dist D) (P : Dist D) (a : Field d) (i : Fin d) :
    stokes (fun j => act a (U j)) (act a P) i =
      act a (stokes U P i) + act (fun j => Smooth.D (axis i) (a j)) P -
      ∑ j, (act (fun k => Smooth.D (axis j) (a k)) (deriv j (U i)) +
        deriv j (act (fun k => Smooth.D (axis j) (a k)) (U i))) := by
  rw [stokes,act_deriv,laplace_act,stokes]
  have h : act a (deriv i P - laplace (U i)) =
      act a (deriv i P) - act a (laplace (U i)) := by
    simp only [act,map_sub,Finset.sum_sub_distrib]
  rw [h]
  abel

theorem reg_div_act (hu : ∀ i, Reg (n+2) (U i)) (hd : Reg (n+2) (div U))
    (a : Field d) : Reg (n+1) (div (fun i => act a (U i))) := by
  rw [div_act]
  exact (hd.act_reg _).add (Reg.sum fun i => (hu i).act_reg _)

theorem reg_stokes_act (hu : ∀ i, Reg (n+2) (U i)) (hp : Reg (n+1) P)
    (hf : ∀ i, Reg (n+1) (stokes U P i)) (a : Field d) (i : Fin d) :
    Reg n (stokes (fun j => act a (U j)) (act a P) i) := by
  rw [stokes_act]
  exact (((hf i).act_reg _).add (hp.act_reg _)).sub
    (Reg.sum fun j => (((hu i).diff j).act_reg _).add (((hu i).act_reg _).diff j))

/-- H¹ components available for the next differentiation step. -/
def VelocityJets (n : ℕ) (U : Fin d → Dist D) : Prop :=
  ∀ i, ∃ u : D.ScalarH1, U i = ofL2 D u.val.fst ∧ D.TGrad n u

theorem VelocityJets.lower (h : VelocityJets (n+1) U) : VelocityJets n U := by
  intro i
  obtain ⟨u,hU,ht⟩ := h i
  exact ⟨u,hU,ht.lower⟩

theorem VelocityJets.base (h : VelocityJets n U) (i : Fin d) : Reg 1 (U i) := by
  obtain ⟨u,hU,_⟩ := h i
  rw [hU]
  exact reg_ofH1 _

theorem VelocityJets.diff (h : VelocityJets (n+1) U) {a : Field d} (ha : Tangent D a) :
    VelocityJets n (fun i => act a (U i)) := by
  intro i
  obtain ⟨u,hU,ht⟩ := h i
  obtain ⟨v,hv,hg⟩ := ht (vector a) (vector_smooth a) ha.inner
  exact ⟨v,by dsimp only; rw [hU,act_ofH1 a u hv],hg⟩

theorem stokes_recover (hu : VelocityJets (n+1) U) (hp : PGrad (n+1) P)
    (hd : Reg (n+1) (div U)) (hf : ∀ i, Reg n (stokes U P i)) :
    (∀ i, Reg (n+2) (U i)) ∧ Reg (n+1) P := by
  induction n generalizing U P with
  | zero =>
    exact stokes_step hu.base hp.base hd hf (fun _ ha => (hu.diff ha).base)
      (fun _ ha => (hp.diff ha).base)
  | succ n ih =>
    obtain ⟨hu',hp'⟩ := ih hu.lower hp.lower hd.lower (fun i => (hf i).lower)
    have ht (a : Field d) (ha : Tangent D a) :=
      ih (hu.diff ha) (hp.diff ha) (reg_div_act hu' hd a) (reg_stokes_act hu' hp' hf a)
    exact stokes_step hu' hp' hd hf (fun a ha => (ht a ha).1) (fun a ha => (ht a ha).2)

end NavierStokes.Domain.High
