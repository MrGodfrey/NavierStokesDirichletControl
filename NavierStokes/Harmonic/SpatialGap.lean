module

public import NavierStokes.Harmonic.ExteriorClose
public import NavierStokes.Harmonic.Compact
public import NavierStokes.Harmonic.Nonlinear
public import NavierStokes.Three.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical three-dimensional approximation and the free terminal segment -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

open Three

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type} {T : D.TubeWidth}
    {G : Background 3} {a b s t h τ B C K κ δ m : ℝ} {M : Exterior D Q ι}
    {j : ι × Bool} {α : ι → Smooth ℝ} {X : Osc.Field 3}

open Strong

def bulkCost (D : Domain 3) (m : ℝ) := factor m * (1+‖spaceMap D 2‖)

theorem bulkCost_nonneg (D : Domain 3) (m : ℝ) : 0 ≤ bulkCost D m := by
  have := factor_pos m
  unfold bulkCost
  positivity

theorem amplitude_square (hB : 0 ≤ B) (hd : δ ∈ Ioc 0 1) (hb : B*δ⁻¹^18 ≤ 1) :
    B^2 ≤ B*δ*√δ := by
  have hδ := hd.1
  have he : B ≤ δ^18 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at hb
    exact hb
  have hh : δ ≤ √δ := le_sqrt_of_sq_le (by nlinarith only [hd.1,hd.2])
  have hl : B ≤ δ * √δ := he.trans ((pow_le_pow_of_le_one hδ.le hd.2 (by decide : 2 ≤ 18)).trans
    (by rw [sq];exact mul_le_mul_of_nonneg_left hh hδ.le))
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left hl hB

theorem bulk_close {F : Smooth (SpaceTime 3)} {x : D.VGraph}
    (hd : δ ∈ Ioc 0 1) (hδ : δ*m ≤ 1/4) (hB : 0 ≤ B) (hb : B*δ⁻¹^18 ≤ 1)
    (st : Setting (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a b m)
    (hf : Full 3 F.val (B^2)) (hx : ‖x‖ ≤ B^2) :
    Close (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D) a b x
      (pulsePath D 2 F) 0 (bulkCost D m*B*δ*√δ) := by
  have hm := factor_pos m
  let c := 1+‖spaceMap D 2‖
  have hc : 1 ≤ c := le_add_of_nonneg_right (norm_nonneg (spaceMap D 2))
  have hp := pulse_small D 2 F (a := a) (b := b) hd hf (K := c*B^2)
    (by unfold c; linarith only [sq_nonneg B])
  refine (st.close hd hδ hp (hx.trans (le_mul_of_one_le_left (sq_nonneg _) hc))).mono ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (amplitude_square hB hd hb)
    (mul_nonneg hm.le (zero_le_one.trans hc))).trans_eq (by unfold c bulkCost; ring)

variable [Fintype ι] [Fintype J]

theorem combined_gap (T : D.TubeWidth) (l : J → ℕ) (hl : ∀ j, 0 < l j)
    (hq : Q ⊆ D.carrier) {L : ℝ} (hl' : 0 ≤ L) (hk : 0 < κ)
    (he : ExteriorComparison M T G s t m L κ)
    (hm : Drift (V := D.VGraph) (H := D.Velocity) s t m (G.forward D)) :
    Three.StrongGap G M T l s t := by
  obtain ⟨Y,hY,hy⟩ := compact_modes D m l hl hq
  let A := tailCost m * (quadCost m + bulkCost D m + L + Y)
  have h₀ := zero_lt_one.trans_le hm.one
  have h₁ := zero_le_one.trans (tail_ge m)
  have h₂ := quad_pos m
  have h₃ := bulkCost_nonneg D m
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨L+A,1/4/m,κ,by positivity,by positivity,hk,?_⟩
  intro a h B δ ha ht hh hB hd hδ hb α W f g p F E hw x w e P hx hf r _ hr hp hg
  have hs := setting_of_drift hm ha ht hh
  have hδ' := (le_div_iff₀ h₀).mp hδ
  have hB' := hB.1
  have hd' := hd.1
  obtain ⟨Z,V,hv,hz,hsz,hrep,hclose⟩ := he ha ht hd hδ' hB' hs α hw.slow
    (fun i => image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl a) (hw.support i h).1)
  have hsmall := bulk_close hd hδ' hB' hb hs hw.inner.full hx
  have hc := (hsmall.add hclose).add (hy hd hδ' hB' hs W hw.inner.wave)
  rw [add_zero,add_zero,zero_add,← pulse_add,← pulse_add,
    ← body_pulse D 2 (F + M.exteriorInput α δ + injected l W (δ^4))] at hc
  have hcut : ∀ᵐ τ ∂timeMeasure (a+2*h/3) (a+h), bodySlice D hf τ = 0 := by
    refine switch_off D hf (fun τ hτ x _ => image_eq_zero_of_notMem_tsupport ?_)
    exact fun he => (hτ.1.not_ge (((hw.inside l).2 (singleForce_support 2 _ he)).1.2.le))
  have hzero : (Z + modes (freq l (δ^4)) (wavePath W)) (a+2*h/3) = 0 := by
    rw [Pi.add_apply,compact_modes_off l W δ (by simp),add_zero]
    exact hz _ fun i => image_eq_zero_of_notMem_tsupport fun h' =>
      (lt_irrefl _) (hw.support i h').2
  have hbound : tailCost m * (quadCost m * r^2 +
      (bulkCost D m*B*δ*√δ + L*B*δ*√δ + Y*B*δ*√δ)) ≤ (L+A)*B*δ*√δ := by
    unfold A
    linarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg h₁ h₂.le),
      show 0 ≤ L*B*δ*√δ by positivity]
  have hnl := nonlinear hh hs hc hp hg hcut hzero hbound
  refine ⟨_,V,hv,?_,?_,hnl⟩
  · intro τ hτ
    have hτ' : τ ∈ Icc a (a+h) := ⟨hτ.1.le,by linarith only [hh.1,hτ.2]⟩
    exact (hsz τ hτ').mono hd'.le
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA) hB')
  intro τ _
  rw [Pi.add_apply]
  filter_upwards [Lp.coeFn_add (Z τ) (modes (freq l (δ^4)) (wavePath W) τ),hrep τ,
    compact_modes_ae l W δ τ] with x hx he₁ he₂
  simp only [hx,Pi.add_apply,he₁,he₂]
  abel

theorem spatial_gap (D : Domain 3) (Q : Set (Point 3)) (hQ : D.IsInteriorControl Q) :
    Three.GapLaw D Q := by
  intro G s t hst _ hdiv hw ι J _ _ M T l _ hl
  obtain ⟨m,hm⟩ := Drift.exists_bound (V := D.VGraph) (H := D.Velocity)
    ((G.forward_smooth D).of_le (by simp)) s t
  obtain ⟨L,κ,hL,hκ,he⟩ := exterior_comparison M T m hst (G := G)
    (fun τ ht => SmoothSolenoidal.of_piola (G.slice_smooth τ).contDiffOn (hdiv τ ht))
    (fun τ ht _ hx => hw τ ht _ hx)
  exact combined_gap T l hl hQ.2.2 hL hκ he hm

end NavierStokes.Harmonic
