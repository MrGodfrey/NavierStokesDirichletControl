module

public import NavierStokes.NormalOuter.Clock

/-! # The sampled harmonic part and its pressure -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G K : ℝ → SpaceTime d → E} {x : Point d}

theorem harmonic_smooth (hf : ContDiff ℝ ∞ F.uncurry) (hg : ContDiff ℝ ∞ G.uncurry)
    (hh : ContDiff ℝ ∞ K.uncurry) (δ : ℝ) :
    ContDiff ℝ ∞ (harmonicPart δ F G K) :=
  (((run_smooth hf δ).const_smul (Real.sqrt δ)⁻¹).add
    ((run_smooth hg δ).const_smul (δ*Real.sqrt δ))).add ((run_smooth hh δ).const_smul δ)

namespace Data

variable (h : Data D J k M B U A L W H πA πL πW q)
include h

theorem Z_smooth (δ : ℝ) : ContDiff ℝ ∞ (harmonicPart δ A L W) :=
  harmonic_smooth h.leading.smooth h.linear.smooth h.higher.smooth δ

theorem φ_smooth (δ : ℝ) : ContDiff ℝ ∞ (harmonicPart δ πA πL πW) :=
  harmonic_smooth h.leading.pressure h.linear.pressure h.higher.pressure δ

theorem velocity_smooth (δ : ℝ) : ContDiff ℝ ∞ (velocity δ A L W H) :=
  (h.Z_smooth δ).add ((run_smooth h.correction.smooth δ).const_smul (δ*Real.sqrt δ))

theorem velocity_off (δ : ℝ) : Quiet D J (velocity δ A L W H) := by
  intro t ht x hx
  simp only [velocity,harmonicPart,Pi.add_apply,Pi.smul_apply,run,
    fun θ => h.leading.off θ t ht x hx,fun θ => h.linear.off θ t ht x hx,
    fun θ => h.higher.off θ t ht x hx,fun θ => h.correction.off θ t ht x hx,smul_zero,add_zero]

theorem Z_grad (δ t : ℝ) (hx : x ∈ D.carrier) :
    gradient (sectionAt (harmonicPart δ πA πL πW) t) x = harmonicPart δ A L W (t,x) := by
  let θ := t/δ^2
  have ha := section_smooth (slice_smooth h.leading.pressure θ) t
  have hl := section_smooth (slice_smooth h.linear.pressure θ) t
  have hw := section_smooth (slice_smooth h.higher.pressure θ) t
  let r := (Real.sqrt δ)⁻¹
  let e := δ*Real.sqrt δ
  change gradient (r • sectionAt (πA θ) t + e • sectionAt (πL θ) t +
    δ • sectionAt (πW θ) t) x = _
  erw [grad_add ((ha.const_smul r).add (hl.const_smul e)) (hw.const_smul δ),
    grad_add (ha.const_smul r) (hl.const_smul e),grad_smul ha,grad_smul hl,grad_smul hw,
    h.leading.grad θ t x hx,h.linear.grad θ t x hx,h.higher.grad θ t x hx]
  rfl

theorem Z_div (δ t : ℝ) (hx : x ∈ D.carrier) :
    Piola.div (sectionAt (harmonicPart δ A L W) t) x = 0 := by
  let θ := t/δ^2
  have ha := section_smooth (slice_smooth h.leading.smooth θ) t
  have hl := section_smooth (slice_smooth h.linear.smooth θ) t
  have hw := section_smooth (slice_smooth h.higher.smooth θ) t
  let r := (Real.sqrt δ)⁻¹
  let e := δ*Real.sqrt δ
  change Piola.div (r • sectionAt (A θ) t + e • sectionAt (L θ) t +
    δ • sectionAt (W θ) t) x = _
  erw [div_add ((ha.const_smul r).add (hl.const_smul e)) (hw.const_smul δ),
    div_add (ha.const_smul r) (hl.const_smul e),div_smul ha,div_smul hl,div_smul hw,
    h.leading.div θ t x hx,h.linear.div θ t x hx,h.higher.div θ t x hx]
  simp

theorem velocity_div (δ t : ℝ) (hx : x ∈ D.carrier) :
    Piola.div (sectionAt (velocity δ A L W H) t) x = 0 := by
  have hs := section_smooth (slice_smooth h.correction.smooth (t/δ^2)) t
  change Piola.div (sectionAt (harmonicPart δ A L W) t +
    (δ*Real.sqrt δ) • sectionAt (H (t/δ^2)) t) x = _
  erw [div_add (section_smooth (h.Z_smooth δ) t) (hs.const_smul (δ*Real.sqrt δ)),
    h.Z_div δ t hx,div_smul hs,h.correction.div _ t x hx,mul_zero,zero_add]

end Data

end NavierStokes.NormalOuter
