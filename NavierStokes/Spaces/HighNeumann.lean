module

public import NavierStokes.Spaces.HighRecovery
public import NavierStokes.Spaces.HighSmooth

/-!
# From tangential estimates to smooth Neumann potentials
-/

@[expose] public section

open Set MeasureTheory NavierStokes.Stress
open scoped Distributions ContDiff

noncomputable section

namespace NavierStokes.Domain

open High

variable {d : ℕ} {D : Domain d} {f : D.Bulk ℝ} {F : Point d → ℝ}

def High.smoothWord (a : Coeff d) : List (Fin d) → Coeff d
  | [] => a
  | i :: l => Smooth.D (axis i) (smoothWord a l)

theorem hasAllGrad_of_smooth (hs : ContDiff ℝ ∞ F) (he : ⇑f =ᵐ[D.bulk] F) :
    D.HasAllGrad f := by
  let a := smoothWord (d := d) ⟨F,hs⟩
  let g := fun l => coeffL2 D (a l) D.scalarOne
  have hg (l) : ⇑(g l) =ᵐ[D.bulk] (a l).val := by
    refine (coeffL2_ae _ _).trans ?_
    filter_upwards [D.scalarOne_ae] with x hx
    simp [hx]
  refine ⟨g,Lp.ext ((hg []).trans he.symm),?_⟩
  intro l
  let G : D.Derivs ℝ := WithLp.toLp 2 fun i => g (i::l)
  have hr : D.Represents (WithLp.toLp 2 (g l,G)) (a l).val :=
    ⟨Smooth.regular _,hg l,fun i => hg (i::l)⟩
  exact hr.hasGrad

theorem HasAllGrad.centered (h : D.HasAllGrad f) : D.HasAllGrad (D.centered f) := by
  let c := D.scalarMass f / volume.real D.carrier
  have hc : D.HasAllGrad (c • D.scalarOne) := by
    apply hasAllGrad_of_smooth (F := fun _ => c) contDiff_const
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [D.scalarOne_ae] with x hx
    simp [hx]
  rw [D.centered_apply]
  apply hasAllGrad_of_reg
  intro n
  rw [map_sub]
  exact (reg_of_all h n).sub (reg_of_all hc n)

variable [NeZero d]

theorem neumann_hasTwoGrad_of_tGrad (ht : D.TGrad 1 (D.neumann f)) :
    D.HasTwoGrad (D.neumann f) :=
  ht.hasTwoGrad (D.neumann_distribution f)

theorem neumann_hasAllGrad_of_tGrad (ht : ∀ n, D.TGrad n (D.neumann f))
    (hr : D.HasAllGrad f) : D.HasAllGrad (D.neumann f).val.fst :=
  hasAllGrad_of_tGrad ht (D.neumann_distribution f) hr.centered

theorem neumann_smoothOn_of_tGrad (ht : ∀ n, D.TGrad n (D.neumann f))
    (hs : ContDiff ℝ ∞ F) (he : ⇑f =ᵐ[D.bulk] F) :
    ContDiffOn ℝ ∞ (D.highRep (D.neumann f).val.fst) (closure D.carrier) ∧
    D.highRep (D.neumann f).val.fst =ᵐ[D.bulk] (D.neumann f).val.fst :=
  (neumann_hasAllGrad_of_tGrad ht (hasAllGrad_of_smooth hs he)).highRep_smoothOn

end NavierStokes.Domain
