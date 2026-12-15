module

public import NavierStokes.Harmonic.Pulse
public import NavierStokes.Three.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Static work for compact waves with zero trace -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

variable {D : Domain 3} {G : Background 3} {I : Set ℝ} {S : Set (Point 3)}
    {a b h t δ B M C r : ℝ} {W : Wave D I S 2}


private theorem graph_bound (D : Domain 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B : ℝ} {v : D.VGraph}, 0 ≤ B →
      (∀ᵐ x ∂D.bulk, ‖v.val.fst x‖ ≤ B) →
      (∀ i, ∀ᵐ x ∂D.bulk, ‖v.val.snd i x‖ ≤ B) → ‖v‖ ≤ C*B := by
  have hm := D.continuous_mem_bulk (continuous_const (y := (1:ℝ)))
  let q := hm.toLp _
  refine ⟨2*‖q‖,by positivity,?_⟩
  intro B v hB hv hg
  have hq : ⇑q =ᵐ[D.bulk] fun _ => (1:ℝ) := hm.coeFn_toLp
  have hle (p : D.Velocity) (hp : ∀ᵐ x ∂D.bulk, ‖p x‖ ≤ B) : ‖p‖ ≤ B*‖q‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hp,hq] with x hx hx'
    rw [hx',norm_one,mul_one]
    exact hx
  apply le_of_sq_le_sq _ (by positivity)
  change ‖v.val‖^2 ≤ _
  rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hle _ (hg i)) 2
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hle _ hv) 2) hh).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

private theorem velocity_graph (hS : S ⊆ D.carrier)
    (hs : tsupport W.A.uncurry ⊆ I ×ˢ S) (hb : Full 1 W.A.uncurry B) (t : ℝ) :
    ∃ v : D.VGraph, spatialPath D 2 W.smooth t = D.VEmbed v ∧
      (∀ᵐ x ∂D.bulk, ‖v.val.fst x‖ ≤ B) ∧
      ∀ i, ∀ᵐ x ∂D.bulk, ‖v.val.snd i x‖ ≤ B := by
  have ha : ContDiff ℝ ∞ (W.A t) := W.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hz : EqOn (W.A t) 0 (frontier D.carrier) := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (f := W.A.uncurry) (x := (t,x))
      (fun he => hx.2 (D.isOpen.interior_eq.symm ▸ hS (hs he).2))
  obtain ⟨v,hv⟩ := smooth_dirichlet_graph ha (W.spatial t).solenoidal hz
  refine ⟨v,Lp.ext ((spatialPath_ae D 2 W.smooth t).trans hv.2.1.symm),?_,?_⟩
  · filter_upwards [hv.2.1] with x hx
    rw [hx]
    exact (hb (t,x)).base
  · intro i
    filter_upwards [hv.2.2 i] with x hx
    rw [hx]
    have hm := hb (t,x) 1 le_rfl
    rw [norm_iteratedFDeriv_one] at hm
    have hf := (W.smooth.differentiable (by simp) (t,x)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    change HasFDerivAt (W.A t) _ x at hf
    rw [hf.fderiv]
    change ‖fderiv ℝ W.A.uncurry (t,x) (0,axis i)‖ ≤ B
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    simpa only [Prod.norm_def,norm_zero,axis_norm,max_eq_right zero_le_one,mul_one] using
      mul_le_mul_of_nonneg_right hm (norm_nonneg ((0:ℝ),axis i))

private theorem work_embed {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : V →L[ℝ] H) {v : V} (hv : ‖v‖ ≤ B) (hr : 0 < r) : Work i r (r*B) (i v) := by
  intro q
  have hB := (norm_nonneg _).trans hv
  rw [← ContinuousLinearMap.adjoint_inner_left]
  refine (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg q))
    (by positivity))
  rw [mul_comm ‖i.adjoint q‖,mul_mul_mul_comm,mul_inv_cancel₀ hr.ne',one_mul]

theorem compact_work (D : Domain 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Set ℝ} {S : Set (Point 3)} (W : Wave D I S 2) {r B : ℝ},
      S ⊆ D.carrier → tsupport W.A.uncurry ⊆ I ×ˢ S → Full 1 W.A.uncurry B →
      0 < r → ∀ t, Work (V := D.VGraph) (H := D.Velocity) D.massInclusion
        r (r*(C*B)) (spatialPath D 2 W.smooth t) := by
  obtain ⟨C,hC,h⟩ := graph_bound D
  refine ⟨C,hC,?_⟩
  intro I S W r B hS hs hb hr t
  obtain ⟨v,he,hv,hg⟩ := velocity_graph hS hs hb t
  have hB := (hb (t,0)).nonneg
  rw [he]
  exact work_embed (V := D.VGraph) (H := D.Velocity) D.massInclusion (h hB hv hg) hr

end NavierStokes.Harmonic
