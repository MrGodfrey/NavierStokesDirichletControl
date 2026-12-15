module

public import NavierStokes.Products.Bound
public import NavierStokes.Stokes.NormalWords
public import NavierStokes.Spaces.Convection
public import NavierStokes.Spaces.ExtensionFour

/-!
# Regularity of scalar products in the finite Sobolev scale
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal

noncomputable section

namespace NavierStokes.Domain.High

variable {d k : ℕ} {D : Domain d} {u v z : D.Bulk ℝ}

theorem Reg.four (hd : d = 2 ∨ d = 3) (hu : Reg (k+1) (ofL2 D u)) :
    MemLp u 4 D.bulk := by
  obtain ⟨w,rfl⟩ := (hu.mono (Nat.succ_le_succ (Nat.zero_le _))).exists_H1
  exact gradientGraph_mem_four hd w

theorem Reg.product (hd : d = 2 ∨ d = 3) (hu : Reg (k+1) (ofL2 D u))
    (hv : Reg k (ofL2 D v)) (hz : ⇑z =ᵐ[D.bulk] fun x => u x * v x) :
    Reg k (ofL2 D z) := by
  have : NeZero d := ⟨by rcases hd with rfl | rfl <;> decide⟩
  induction k generalizing u v z with
  | zero => exact reg_ofL2 _
  | succ k ih =>
    refine ⟨ih hu.lower hv.lower hz,fun i => ?_⟩
    obtain ⟨a,rfl⟩ := (hu.mono (show 1 ≤ k+2 by omega)).exists_H1
    obtain ⟨b,rfl⟩ := (hv.mono (show 1 ≤ k+1 by omega)).exists_H1
    have ha := hu.diff i
    have hb := hv.diff i
    rw [deriv_ofH1] at ha hb
    have hr : MemLp (⇑a.val.fst * ⇑(b.val.snd i)) 2 D.bulk :=
      (Reg.bounded hd (hu.mono (show 2 ≤ k+2 by omega))).mul (Lp.memLp _)
    have hs : MemLp (⇑(a.val.snd i) * ⇑b.val.fst) 2 D.bulk :=
      (ha.four hd).mul (hv.four hd)
    rw [deriv_product a b i hz hr.coeFn_toLp hs.coeFn_toLp,map_add]
    exact (ih hu.lower hb hr.coeFn_toLp).add (ih ha hv.lower hs.coeFn_toLp)

end NavierStokes.Domain.High
