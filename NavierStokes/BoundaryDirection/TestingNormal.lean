module

public import NavierStokes.BoundaryDirection.TestingMixed
public import NavierStokes.BoundaryDirection.TrialCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform nonlinear estimate for the normal boundary construction -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong BoundaryDirection Pressure NormalWave Real

variable {d : ℕ} {D : Domain d} {G : Background d} {a b t s h δ σ B T L₀ : ℝ}
    {k m : ℕ} {J : Set (Point d)}
    {x : D.VGraph} {U v err : SpaceTime d → Point d}
    (H : WaveStep D J a h σ k m B δ U v err)


private theorem size_scale {C P Y S : ℝ} (m : ℕ)
    (hC : 1+P+Y ≤ C) (hP : 0 ≤ P) (hY : 1 ≤ Y)
    (hB : 0 ≤ B) (hd : δ ∈ Ioc 0 1) (hb : B ≤ δ^2*√δ) (hs : S ≤ B^2) :
    S + P * (B*(√δ)⁻¹*δ⁻¹^2) + Y*B ≤ C * (B*(√δ)⁻¹*δ⁻¹^(2*m+2)) ∧
      B*(√δ)⁻¹*δ⁻¹^(2*m) ≤ C * (B*(√δ)⁻¹*δ⁻¹^(2*m+2)) := by
  have ht := hd.1
  have he : √δ ≤ 1 := Real.sqrt_le_one.mpr hd.2
  have h₁ : B ≤ 1 := hb.trans ((mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.le hd.2)).trans he)
  have hy := zero_lt_one.trans_le hY
  have hu := (one_le_inv₀ ht).mpr hd.2
  have hl := (one_le_inv₀ (Real.sqrt_pos.mpr ht)).mpr he
  let X := B*(√δ)⁻¹*δ⁻¹^(2*m+2)
  have hx : B ≤ X := (le_mul_of_one_le_right hB hl).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu))
  have hp : B*(√δ)⁻¹*δ⁻¹^2 ≤ X :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by omega)) (by positivity)
  have hm : B*(√δ)⁻¹*δ⁻¹^(2*m) ≤ X :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by omega)) (by positivity)
  have hs' := hs.trans ((pow_le_of_le_one hB h₁ (by decide : 2 ≠ 0)).trans hx)
  refine ⟨?_,hm.trans (le_mul_of_one_le_left (hB.trans hx) (by linarith))⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (hB.trans hx))
  rw [add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add hs' (mul_le_mul_of_nonneg_left hp hP))
    (mul_le_mul_of_nonneg_left hx hy.le)

private theorem last_scale {C Y P T : ℝ} (k n : ℕ) (hC : P*Y ≤ C)
    (hP : 1 ≤ P) (hY : 1 ≤ Y) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hh : 0 < h) (hT : 0 ≤ T) :
    P*h⁻¹^n*(T+B*δ^(2*k)+Y*B^2*√δ) ≤ C*h⁻¹^n*(T+B*δ^(2*k)+B^2*√δ) := by
  have hp := zero_lt_one.trans_le hP
  have hy := zero_lt_one.trans_le hY
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    hC (by positivity)) (by positivity))
  rw [show P * Y * h⁻¹^n = P*h⁻¹^n*Y by ring,mul_assoc (P*h⁻¹^n) Y,mul_add Y,mul_assoc Y]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left (by positivity) hY) le_rfl) (by positivity)

theorem normal_step_of_trial (D : Domain d) [NeZero d] (G : Background d)
    (hd : d = 2 ∨ d = 3) (s t : ℝ) (k : ℕ) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧ ∃ n : ℕ,
    ∀ {K a h σ m B δ x g err l S T L₀}
      (L : LinearStep D G a h σ x g err l S T L₀)
      (_H : WaveStep D K a h σ k m B δ (G.field+L.U) g err),
    s ≤ a → a+h ≤ t → h ∈ Ioc 0 1 → 0 < σ → 0 ≤ B → δ ∈ Ioc 0 1 →
    B ≤ ε*(δ^2*√δ) → S ≤ B^2 → (∀ r ∈ Icc a (a+h), D.SmoothSolenoidal (G.slice r)) →
    Nonempty (NormalStep D G a h x K m
      (C*(B*(√δ)⁻¹*δ⁻¹^(2*m+2))) (C*h⁻¹^n*(T+B*δ^(2*k)+B^2*√δ))) := by
  obtain ⟨Y,ε,hY,hε,hy⟩ := trial_correction D G hd s t
  obtain ⟨P,hP,n,hp⟩ := mixed_finish D G hd s t k
  let C := max (1+bodyCost D+Y) (P*Y)
  have hc : 1 ≤ C := (one_le_mul_of_one_le_of_one_le hP hY).trans (le_max_right ..)
  refine ⟨C,min ε 1,hc,lt_min hε zero_lt_one,n,?_⟩
  intro K a h σ m B δ x g err l S T L₀ L H ha hb hh hσ hB hδ hsmall hS hG
  have ht := hδ.1
  have he := hsmall.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
  obtain ⟨w,e,f,hw,hz⟩ := hy L H ha hb hh hB hδ he hS hG
  have hsm := hsmall.trans (mul_le_of_le_one_left (by positivity) (min_le_right ..))
  have hs := size_scale m (show 1+bodyCost D+Y ≤ C from le_max_left ..) (bodyCost_nonneg D)
    hY hB hδ hsm hS
  obtain ⟨Z⟩ := hp L H ha hb hh hσ hB ht hw hz hs.1 hs.2
  have hT := (norm_nonneg _).trans (L.terminal (a+h) ⟨by linarith [hh.1],le_rfl⟩).2
  exact ⟨Z.mono le_rfl (last_scale k n (le_max_right ..) hP hY hB ht.le hh.1 hT)⟩

end NavierStokes.Linear.Boundary
