module

public import NavierStokes.Layers.OuterProjection

/-! # The two mixed interactions in the outer expansion -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {J K : Type} {ε κ t θ : ℝ}

/-- The symmetrized transport cross term. -/
def mixed (U V : Point d → Point d) (x : Point d) :=
  fderiv ℝ V x (U x) + fderiv ℝ U x (V x)

theorem mixed_smooth {U V : Flow d} (hU : ContDiff ℝ ∞ U.uncurry)
    (hV : ContDiff ℝ ∞ V.uncurry) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => mixed (U t) (V t))) :=
  ((spatial_smooth hV).clm_apply hU).add ((spatial_smooth hU).clm_apply hV)

namespace FourierSum

variable (a : FourierSum d J) (b : FourierSum d K) {U : Flow d}

def pair (U : Flow d) (hU : ContDiff ℝ ∞ U.uncurry) : FourierSum d J where
  F j t := mixed (a.F j t) (U t)
  g := a.g
  smooth j := mixed_smooth (a.smooth j) hU
  trig := a.trig

def cross : FourierSum d (J × K) where
  F j t := mixed (a.F j.1 t) (b.F j.2 t)
  g j θ := a.g j.1 θ * b.g j.2 θ
  smooth _ := mixed_smooth (a.smooth _) (b.smooth _)
  trig _ := (a.trig _).mul (b.trig _)

def append : FourierSum d (J ⊕ K) where
  F := Sum.elim a.F b.F
  g := Sum.elim a.g b.g
  smooth := by rintro (i|j); exact a.smooth i; exact b.smooth j
  trig := by rintro (i|j); exact a.trig i; exact b.trig j

def single (U : Flow d) (hU : ContDiff ℝ ∞ U.uncurry) : FourierSum d Unit where
  F _ := U
  g _ _ := 1
  smooth _ := hU
  trig _ := Trig.const _

def Active (ε : ℝ) : Prop := ∀ j, tsupport (a.F j) ⊆ Ioo 0 ε

variable {a b}

theorem Active.append (ha : a.Active ε) (hb : b.Active ε) : (a.append b).Active ε := by
  rintro (i|j)
  · exact ha i
  · exact hb j

theorem Active.pair (ha : a.Active ε) (hU : ContDiff ℝ ∞ U.uncurry) :
    (a.pair U hU).Active ε := by
  intro i
  apply active_of_zero (ha i)
  intro t ht
  funext x
  simp [FourierSum.pair,mixed,ht]

theorem Active.cross (ha : a.Active ε) (b : FourierSum d K) : (a.cross b).Active ε := by
  intro i
  apply active_of_zero (ha i.1)
  intro t ht
  funext x
  simp [FourierSum.cross,mixed,ht]

variable (a b) [Fintype J] [Fintype K]

theorem eval_smooth (t θ : ℝ) : ContDiff ℝ ∞ (a.eval t θ) :=
  ContDiff.sum (fun j _ => (flow_slice (a.smooth j) t).const_smul _)

theorem eval_grad (t θ : ℝ) (x : Point d) :
    fderiv ℝ (a.eval t θ) x = ∑ i, a.g i θ • fderiv ℝ (a.F i t) x := by
  have h (i) := (flow_slice (a.smooth i) t).differentiable (by simp) x
  change fderiv ℝ (fun z => ∑ i, (a.g i θ • a.F i t) z) x = _
  rw [fderiv_fun_sum (A := fun i => a.g i θ • a.F i t) (fun i _ => (h i).const_smul _)]
  simp_rw [fun i => fderiv_const_smul (h i) (a.g i θ)]

theorem eval_append (t θ : ℝ) :
    (a.append b).eval t θ = a.eval t θ + b.eval t θ := by
  funext x
  simp [eval,append,Fintype.sum_sum_type]

theorem eval_single (hU : ContDiff ℝ ∞ U.uncurry) (t θ : ℝ) : (single U hU).eval t θ = U t := by
  funext x
  simp [eval,single]

theorem eval_pair (hU : ContDiff ℝ ∞ U.uncurry) (t θ : ℝ) :
    (a.pair U hU).eval t θ = mixed (a.eval t θ) (U t) := by
  funext x
  rw [mixed,eval_grad]
  simp only [eval,pair,mixed,map_sum,map_smul,sum_apply,
    smul_apply,smul_add,Finset.sum_add_distrib]

theorem eval_cross (t θ : ℝ) :
    (a.cross b).eval t θ = mixed (a.eval t θ) (b.eval t θ) := by
  funext x
  rw [mixed,eval_grad,eval_grad]
  simp only [eval,cross,mixed,Fintype.sum_prod_type,map_sum,map_smul,sum_apply,
    smul_apply,smul_add,Finset.sum_add_distrib,Finset.smul_sum,smul_smul]
  congr 1
  rw [Finset.sum_comm]
  simp [mul_comm]

end FourierSum

end NavierStokes.Layers
