module

public import NavierStokes.BoundaryDirection.Trial
public import NavierStokes.BoundaryDirection.MixedTail
public import NavierStokes.Pressure.LiftMomentum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace NavierStokes.Linear.Boundary

open Domain Strong BoundaryDirection Pressure Stress NormalWave
open Remainder (bodyJet bodyJet_rep)
variable {d : ℕ} [NeZero d] {D : Domain d} {a b t h S J T : ℝ}
  {G : Background d} {z : D.gradientGraph (Point d)} {v e : D.Path}
  {P : ℝ → Point d → ℝ} {K Γ : Set (Point d)} {x : D.VGraph} {m : ℕ}


open Domain.High

omit [NeZero d] in
private theorem column_jet (D : Domain d) (B : Background d) (u : D.Jet (Point d)) (t : ℝ) (l i j : Fin d) :
    ∀ᵐ x ∂D.bulk, columnProduct D (B.col l t) i j u x =
      B.slice t x l * u.snd j x i +
        fderiv ℝ (B.slice t) x (axis j) l * u.fst x i := by
  let a := B.col l t
  let b := Smooth.D (axis j) a
  let p := D.componentBulk i (u.snd j)
  let q := D.componentBulk i u.fst
  filter_upwards [coeffL2_ae a p,coeffL2_ae b q,D.componentBulk_ae i (u.snd j),
    D.componentBulk_ae i u.fst,Lp.coeFn_add (coeffL2 D a p) (coeffL2 D b q)]
    with x ha hb hp hq hs
  have he : b.val x = (fderiv ℝ (B.slice t) x (axis j)) l := by
    change fderiv ℝ (fun y => B.slice t y l) x (axis j) = _
    rw [axis_component_deriv ((B.slice_smooth t).differentiable (by simp) x),NormalWave.axes]
  change (coeffL2 D a p + coeffL2 D b q) x = _
  rw [hs,Pi.add_apply,ha,hb,he]
  unfold p q
  rw [hp,hq]
  rfl


theorem transport_solenoidal (hG : D.SmoothSolenoidal (G.slice t))
    (hz : D.DivFree (D.H1Embed z)) :
    ∀ᵐ x ∂D.bulk, transport D G t z.val x =
      (∑ j, G.slice t x j • z.val.snd j x) +
      ∑ j, z.val.fst x j • fderiv ℝ (G.slice t) x (axis j) := by
  let P := fun l i j => columnProduct D (G.col l t) i j z.val
  have hd := (hasTrace_traceMap z).weakDiv_zero z.property hz
  have he (i : Fin d) := D.componentBulk_ae i (transport D G t z.val)
  simp only [transport_component] at he
  filter_upwards [ae_all_iff.mpr he,hd,ae_restrict_mem D.isOpen.measurableSet,
    ae_all_iff.mpr (fun i => Lp.coeFn_finsetSum Finset.univ (fun j => P j i j + P i j j)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => Lp.coeFn_add (P j i j) (P i j j))),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => column_jet D G z.val t j i j)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => column_jet D G z.val t i j j))]
      with x hx hdiv hmem hsum hp h₁ h₂
  have hv := Osc.solenoidal_div hG hmem
  rw [Piola.div,Piola.tr_eq_sum] at hv
  change ∑ j, z.val.snd j x j = 0 at hdiv
  apply PiLp.ext
  intro i
  rw [← hx i]
  let L := EuclideanSpace.proj (𝕜 := ℝ) i
  change (∑ j, (P j i j + P i j j)) x = L (_+_)
  rw [hsum,Finset.sum_apply,map_add,map_sum,map_sum]
  simp only [hp,Pi.add_apply,P,h₁,h₂,map_smul,smul_eq_mul]
  change (∑ j, _) = (∑ j, G.slice t x j * z.val.snd j x i) +
    ∑ j, z.val.fst x j * fderiv ℝ (G.slice t) x (axis j) i
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hv,hdiv,
    zero_mul,add_zero]
  rw [show G.slice t x i * (0:ℝ) = 0 by ring,zero_add]
  exact congrArg (_ + ·) (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))


theorem total_self (hG : D.SmoothSolenoidal (G.slice t))
    (hz : D.DivFree (D.H1Embed z)) {c r : D.Velocity} (hc : SelfAt D z c)
    (hr : ⇑r =ᵐ[D.bulk] Osc.transport G.slice t) :
    SelfAt D (bodyJet D G t+z) (r+c+transport D G t z.val) := by
  have h := bodyJet_rep D G t
  unfold SelfAt at hc ⊢
  rw [map_add]
  filter_upwards [transport_solenoidal hG hz,h.2.1,ae_all_iff.mpr h.2.2,hr,hc,
    Lp.coeFn_add r c,Lp.coeFn_add (r+c) (transport D G t z.val),
    Lp.coeFn_add (D.H1Embed (bodyJet D G t)) (D.H1Embed z),
    ae_all_iff.mpr fun j => Lp.coeFn_add ((bodyJet D G t).val.snd j) (z.val.snd j)]
      with x ht hu hg hr hc h₁ h₂ h₃ h₄
  have he (j) : (bodyJet D G t+z).val.snd j x =
      fderiv ℝ (G.slice t) x (axis j) + z.val.snd j x := (h₄ j).trans (congrArg (· + _) (hg j))
  have ht' : Osc.transport G.slice t x =
      ∑ j, G.slice t x j • fderiv ℝ (G.slice t) x (axis j) := by
    unfold Osc.transport
    conv_lhs => rw [← sum_axis (G.slice t x),map_sum]
    simp only [map_smul]
  have hu' : D.H1Embed (bodyJet D G t) x = G.slice t x := hu
  rw [h₂,Pi.add_apply,h₁,Pi.add_apply,ht,hr,hc,ht',h₃,Pi.add_apply,hu']
  simp only [PiLp.add_apply,he,add_smul,smul_add,Finset.sum_add_distrib]
  rw [show D.H1Embed z = z.val.fst from rfl]
  abel

end NavierStokes.Linear.Boundary
