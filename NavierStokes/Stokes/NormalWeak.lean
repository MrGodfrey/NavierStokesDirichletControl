module

public import NavierStokes.Stokes.NormalTest
import Mathlib.Tactic.Abel

/-!
# Normal regularity for weak solutions of the Dirichlet Stokes system

These implications use only tangential regularity, the weak equations
and the forcing in the indicated Sobolev space. In particular the H² × H¹
assertion does not require any derivative of the forcing.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

open High

variable {d : ℕ} (D : Domain d)

theorem High.reg_zero (n : ℕ) : Reg n (0 : Dist D) := by
  induction n with
  | zero => exact ⟨0,(map_zero _).symm⟩
  | succ n ih => exact ⟨ih,fun i => by rw [map_zero]; exact ih⟩

theorem High.Reg.h1 {D : Domain d} {v : D.Bulk ℝ}
    (h : Reg 1 (ofL2 D v)) : D.H1 v := by
  obtain ⟨z,rfl⟩ := h.exists_H1
  exact ⟨z.val.snd,z.property⟩

theorem h1_of_componentBulk {u : D.Velocity} (h : ∀ i, D.H1 (D.componentBulk i u)) :
    D.H1 u := by
  let g : D.Derivs ℝ := WithLp.toLp 2 (fun i => D.componentBulk i u)
  have he : D.vectorize g = u := D.velocity_ext fun i => D.component_vectorize g i
  exact he ▸ D.vectorize_h1 g h

theorem stokes_distribution (u : D.H10Graph) (p : D.Bulk ℝ) (f : D.Velocity)
    (hw : ∀ z : D.H10Graph,
      ⟪u.val.snd,z.val.snd⟫ - ⟪p,D.traceDerivs z.val.snd⟫ = ⟪f,z.val.fst⟫) (i : Fin d) :
    stokes (fun j => ofL2 D (D.componentBulk j u.val.fst)) (ofL2 D p) i =
      ofL2 D (D.componentBulk i f) := by
  ext φ
  have he := hw (D.testAxis i φ)
  rw [D.testAxis_parts,D.testAxis_trace,D.testScalar_inner,D.testAxis_inner] at he
  simp only [stokes,LinearMap.sub_apply,deriv_apply,laplace_eq,LinearMap.sum_apply,
    neg_neg,ofL2_apply,← he,testLaplace,map_sum]
  abel

variable [NeZero d]

theorem divergence_distribution (u : D.H10Graph) :
    High.div (fun i => ofL2 D (D.componentBulk i u.val.fst)) =
      ofL2 D (D.divergence u).val := by
  rw [High.div,D.divergence_val,D.traceDerivs_eq_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => deriv_ofH1 i (D.componentH1 i u)

theorem stokes_reg (u : D.H10Graph) (p : D.Bulk ℝ) (f : D.Velocity)
    (hd : D.divergence u = 0)
    (hw : ∀ z : D.H10Graph,
      ⟪u.val.snd,z.val.snd⟫ - ⟪p,D.traceDerivs z.val.snd⟫ = ⟪f,z.val.fst⟫)
    (n : ℕ) (hf : ∀ i, Reg n (ofL2 D (D.componentBulk i f)))
    (ht : ∀ i, D.TGrad (n+1) (D.componentH1 i u))
    (hp : PGrad (n+1) (ofL2 D p)) :
    (∀ i, Reg (n+2) (ofL2 D (D.componentBulk i u.val.fst))) ∧
      Reg (n+1) (ofL2 D p) := by
  apply stokes_recover (U := fun i => ofL2 D (D.componentBulk i u.val.fst))
    (fun i => ⟨D.componentH1 i u,rfl,ht i⟩) hp
  · rw [D.divergence_distribution,hd,Submodule.coe_zero,map_zero]
    exact reg_zero D _
  intro i
  rw [D.stokes_distribution u p f hw]
  exact hf i

theorem stokes_h2 (u : D.H10Graph) (p : D.Bulk ℝ) (f : D.Velocity)
    (hd : D.divergence u = 0)
    (hw : ∀ z : D.H10Graph,
      ⟪u.val.snd,z.val.snd⟫ - ⟪p,D.traceDerivs z.val.snd⟫ = ⟪f,z.val.fst⟫)
    (ht : ∀ i, D.TGrad 1 (D.componentH1 i u))
    (hp : PGrad 1 (ofL2 D p)) :
    (∀ j, D.H1 (u.val.snd j)) ∧ D.H1 p := by
  obtain ⟨hr,hq⟩ := D.stokes_reg u p f hd hw 0 (fun _ => reg_ofL2 _) ht hp
  refine ⟨fun j => D.h1_of_componentBulk fun i => ?_,hq.h1⟩
  have hi : Reg 1 (High.deriv j (ofL2 D (D.componentH1 i u).val.fst)) := (hr i).diff j
  rw [deriv_ofH1] at hi
  exact hi.h1

theorem stokes_all (u : D.H10Graph) (p : D.Bulk ℝ) (f : D.Velocity)
    (hd : D.divergence u = 0)
    (hw : ∀ z : D.H10Graph,
      ⟪u.val.snd,z.val.snd⟫ - ⟪p,D.traceDerivs z.val.snd⟫ = ⟪f,z.val.fst⟫)
    (hf : ∀ i, D.HasAllGrad (D.componentBulk i f))
    (ht : ∀ n i, D.TGrad (n+1) (D.componentH1 i u))
    (hp : ∀ n, PGrad (n+1) (ofL2 D p)) :
    (∀ i, D.HasAllGrad (D.componentBulk i u.val.fst)) ∧ D.HasAllGrad p := by
  have h (n : ℕ) := D.stokes_reg u p f hd hw n (fun i => reg_of_all (hf i) n) (ht n) (hp n)
  exact ⟨fun i => hasAllGrad_of_reg fun n => ((h n).1 i).lower.lower,
    hasAllGrad_of_reg fun n => (h n).2.lower⟩

end NavierStokes.Domain
