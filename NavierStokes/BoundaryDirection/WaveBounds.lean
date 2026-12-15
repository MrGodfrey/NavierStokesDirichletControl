module

public import NavierStokes.BoundaryDirection.WaveNorms
public import NavierStokes.BoundaryDirection.ScalarField
public import NavierStokes.NormalOuter.LineResidual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The uniform normal wave estimate, independent of the layer width and slow window -/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection.Blocks

open Domain Linear NormalWave NormalOuter Layers

variable {d : ℕ} {D : Domain d} {ι : Type} [Fintype ι]

set_option maxHeartbeats 800000 in
theorem wave_bounds [NeZero d] (T : D.TubeWidth) (a : ι → Tone) (l : ℕ) (M : ℝ) :
    WaveBounds D T a l M := by
  obtain ⟨F,hF,hf⟩ := field_bound T a M
  obtain ⟨C,c,hC,hc,hl⟩ := linear_residual T a l M
  obtain ⟨H,r,hH,hr,hh⟩ := remainder_bound T a M
  obtain ⟨L,hL,ho⟩ := odd_norms D hc
  obtain ⟨Y,hY,hy⟩ := higher_norms D hr
  let A := max (NormalOuter.linearCost d l (outerBound a M)) C
  let P := max (max 1 F) (max (L*A) (Y*H))
  have ha : 0 ≤ A := hC.trans (le_max_right ..)
  have h₁ : 1 ≤ P := (le_max_left ..).trans (le_max_left ..)
  have h₂ : F ≤ P := (le_max_right ..).trans (le_max_left ..)
  have h₃ : L*A ≤ P := (le_max_left ..).trans (le_max_right ..)
  have h₄ : Y*H ≤ P^2 := by
    have hm : Y*H ≤ P := (le_max_right ..).trans (le_max_right ..)
    exact hm.trans (le_self_pow₀ h₁ (by decide))
  refine ⟨P,h₁,?_⟩
  intro J K k B U v X hk hb δ hd
  have hB := X.nonneg
  have hp := hd.1
  have hk' : 3 ≤ k := by omega
  obtain ⟨hs,hq,hdiv,hv⟩ := hf X hk' hb δ hd
  obtain ⟨R,hR,ha',hq',hb',he⟩ := hl X hk hb δ hd
  have hw : X.LinearLayer a l C c δ R := ⟨hR,ha',hq',hb',he⟩
  obtain ⟨hpr,hlin,hodd,hquiet,hjet⟩ := hw.combined (by omega) hb hd
  obtain ⟨hrem,hrem',hrb⟩ := hh X hk' hb δ hd
  obtain ⟨he₁,hw₁⟩ := ho (k:=l) (R:=X.exteriorOdd a δ + R)
    (mul_nonneg ha hB) hd hlin hjet
  have he₂ := hy (mul_nonneg hH (sq_nonneg B)) hd hrem hrb
  have hs₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hB)
    (inv_nonneg.mpr (Real.sqrt_nonneg δ))
  have hs₁ := mul_le_mul_of_nonneg_right hs₀ (sq_nonneg δ⁻¹)
  have hg : L*(A*B) ≤ P*B := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ hB
  have hj : Y*(H*B^2) ≤ (P*B)^2 := by
    rw [← mul_assoc,mul_pow]
    exact mul_le_mul_of_nonneg_right h₄ (sq_nonneg B)
  refine ⟨⟨X.fastPressure a δ,X.exteriorOdd a δ + R,X.remainder a δ,
    hs,hpr,hlin,hodd,hrem,hq,hquiet,hrem',hdiv,
    fun t x hx => (hv t x hx).1.trans hs₀,
    fun t x hx => (hv t x hx).2.1.mono hs₁,
    fun t x hx => (hv t x hx).2.2.trans hs₁,?_,
    fun t θ j hj => (he₁ t θ j hj).trans hg,
    fun t => (hw₁ t).trans (mul_le_mul_of_nonneg_right hg hp.le),
    fun t => (he₂ t).2.trans (mul_le_mul_of_nonneg_right hj (Real.sqrt_nonneg δ)),
    fun t => (he₂ t).1.trans (mul_le_mul_of_nonneg_right hj (by positivity))⟩⟩
  exact fun p hf t _ hx => hw.split hk' hb hd p hf t hx

end NavierStokes.BoundaryDirection.Blocks
