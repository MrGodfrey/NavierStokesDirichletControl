module

public import NavierStokes.NormalOuter.Linear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The regular remainder, with no negative power of thickness -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

def higher (δ : ℝ) (U : SpaceTime d → Point d)
    (A L W H : ℝ → SpaceTime d → Point d) (θ : ℝ) :=
  δ • mix U (W θ) + δ • mix (A θ) (H θ) +
  δ^3 • mix (L θ) (H θ) + (δ^2 * Real.sqrt δ) • mix (W θ) (H θ) +
  δ^3 • adv (H θ) (H θ)

theorem phaseAdv_smooth (ha : ContDiff ℝ ∞ A.uncurry) (h : ContDiff ℝ ∞ H.uncurry) :
    ContDiff ℝ ∞ (Function.uncurry (fun θ => adv (A θ) (H θ))) := by
  have he : Function.uncurry (fun θ => adv (A θ) (H θ)) =
      fun z => fderiv ℝ A.uncurry z (0,0,H z.1 z.2) := by
    funext z
    let i := ContinuousLinearMap.inr ℝ ℝ (SpaceTime d)
    have hm : HasFDerivAt (fun y : SpaceTime d => (z.1,y)) i z.2 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact DFunLike.congr_fun (((ha.differentiable (by simp) z).hasFDerivAt.comp z.2 hm).fderiv)
      (0,H z.1 z.2)
  rw [he]
  exact (ha.fderiv_right (by simp)).clm_apply
      (contDiff_const.prodMk (contDiff_const.prodMk h))

theorem phaseMix₂_smooth (ha : ContDiff ℝ ∞ A.uncurry) (h : ContDiff ℝ ∞ H.uncurry) :
    ContDiff ℝ ∞ (Function.uncurry (fun θ => mix (A θ) (H θ))) :=
  (phaseAdv_smooth ha h).add (phaseAdv_smooth h ha)

namespace Data

variable (h : Data D J k M B U A L W H πA πL πW q)
include h

theorem higher_smooth (δ : ℝ) : ContDiff ℝ ∞ (NormalOuter.higher δ U A L W H).uncurry := by
  have hs := h.correction.smooth
  exact (((((phaseMix_smooth h.smooth h.higher.smooth).const_smul δ).add
    ((phaseMix₂_smooth h.leading.smooth hs).const_smul δ)).add
    ((phaseMix₂_smooth h.linear.smooth hs).const_smul (δ^3))).add
    ((phaseMix₂_smooth h.higher.smooth hs).const_smul (δ^2 * Real.sqrt δ))).add
    ((phaseAdv_smooth hs hs).const_smul (δ^3))

theorem higher_off (δ θ : ℝ) : Quiet D J (NormalOuter.higher δ U A L W H θ) := by
  intro t ht x hx
  have hv := slice_smooth h.correction.smooth θ
  have he {f : SpaceTime d → Point d} (hf : ContDiff ℝ ∞ f) :=
    mix_off h.compact hf hv (h.correction.off θ) t ht x hx
  have hz : adv (H θ) (H θ) (t,x) = 0 := by
    unfold adv
    rw [h.correction.off θ _ ht _ hx]
    exact map_zero _
  simp only [NormalOuter.higher,Pi.add_apply,Pi.smul_apply,
    mix_off h.compact h.smooth (slice_smooth h.higher.smooth θ) (h.higher.off θ) t ht x hx,
    he (slice_smooth h.leading.smooth θ),he (slice_smooth h.linear.smooth θ),
    he (slice_smooth h.higher.smooth θ),hz,smul_zero,add_zero]

theorem higher_bound (hM : 0 ≤ M) (hB : B ∈ Icc 0 1) (hδ : δ ∈ Icc 0 1) (θ : ℝ) :
    OnClosure D 0 (NormalOuter.higher δ U A L W H θ) (10*M^2*B^2*δ) := by
  intro z hx
  have h₀ := hB.1
  have hd := hδ.1
  by_cases ht : z.1 ∈ J
  case neg =>
    apply JetBound.zero
    rw [h.higher_off δ θ _ ht _ hx,norm_zero]
    positivity
  let P := 2*M^2*B^2
  have h₁ : 1 ≤ k+2 := by omega
  have hv := (h.correction.bound θ z hx).lower h₁
  have hw := (h.higher.bound θ z hx).lower h₁
  have hk := slice_smooth h.correction.smooth θ
  have hm : ‖mix U (W θ) z‖ ≤ P := by
    apply ((mix_jet h.smooth (slice_smooth h.higher.smooth θ)
      ((h.bound _ ht _ hx).lower h₁) hw).base).trans_eq
    unfold P mixCost
    ring
  have he {f : SpaceTime d → Point d} (hf : ContDiff ℝ ∞ f) (hb : JetBound 1 f z (M*B)) :
      ‖mix f (H θ) z‖ ≤ P := by
    apply (mix_jet hf hk hb hv).base.trans_eq
    unfold P mixCost
    ring
  have h₂ := he (slice_smooth h.leading.smooth θ) ((h.leading.bound θ z hx).lower h₁)
  have h₃ := he (slice_smooth h.linear.smooth θ) ((h.linear.bound θ z hx).lower h₁)
  have h₄ := he (slice_smooth h.higher.smooth θ) (hw.mono
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one hB.1 hB.2 (by decide)) hM))
  have h₅ : ‖adv (H θ) (H θ) z‖ ≤ P := by
    apply (adv_jet hk hk hv (hv.lower (Nat.zero_le _))).base.trans
    unfold P
    rw [pow_zero,one_mul]
    nlinarith [sq_nonneg (M*B)]
  have hs {a : ℝ} (ha : a ∈ Icc 0 δ) {x : Point d} (he : ‖x‖ ≤ P) : ‖a • x‖ ≤ δ*P := by
    rw [norm_smul,Real.norm_of_nonneg ha.1]
    exact mul_le_mul ha.2 he (norm_nonneg _) hd
  have hd₃ : δ^3 ∈ Icc 0 δ := ⟨by positivity,pow_le_of_le_one hd hδ.2 (by decide)⟩
  have hds : δ^2 * Real.sqrt δ ∈ Icc 0 δ :=
    ⟨by positivity,(mul_le_of_le_one_right (sq_nonneg _)
      (Real.sqrt_le_one.mpr hδ.2)).trans (pow_le_of_le_one hd hδ.2 (by decide))⟩
  have ha {x y : Point d} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) :=
    (norm_add_le x y).trans (add_le_add hx hy)
  let hh : δ ∈ Icc 0 δ := ⟨hd,le_rfl⟩
  apply JetBound.zero
  apply (ha (ha (ha (ha (hs hh hm) (hs hh h₂)) (hs hd₃ h₃)) (hs hds h₄))
    (hs hd₃ h₅)).trans_eq
  unfold P
  ring

end Data

end NavierStokes.NormalOuter
