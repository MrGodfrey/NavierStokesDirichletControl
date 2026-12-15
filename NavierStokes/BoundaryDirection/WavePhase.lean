module

public import NavierStokes.BoundaryDirection.WaveCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining spatial and angular estimates on harmonic and projected fields -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave NormalOuter

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {K : Set (Point d)} {k : ℕ} {R S B c : ℝ}
    {ι : Type} {U V : SpaceTime d → Point d} {v : Driver D J K}
    {A L H F : ℝ → SpaceTime d → Point d} {p q : ℝ → SpaceTime d → ℝ}

structure HarmonicBound (D : Domain d) (J : Set ℝ) (k : ℕ) (R : ℝ)
    (A : ℝ → SpaceTime d → Point d) (p : ℝ → SpaceTime d → ℝ) : Prop
    extends Harmonic D J k R A p where
  angle : Angle D A R

structure CorrectionBound (D : Domain d) (J : Set ℝ) (k : ℕ) (R : ℝ)
    (U : SpaceTime d → Point d) (A H : ℝ → SpaceTime d → Point d)
    (q : ℝ → SpaceTime d → ℝ) : Prop extends Corrects D J k R U A H q where
  angle : Angle D H R
  base : ContDiff ℝ ∞ A.uncurry

namespace HarmonicBound

theorem mono (h : HarmonicBound D J k R A p) (hr : R ≤ S) : HarmonicBound D J k S A p :=
  ⟨h.toHarmonic.mono hr,h.angle.mono hr⟩

theorem smul (h : HarmonicBound D J k R A p) (hc : ‖c‖ ≤ 1) :
    HarmonicBound D J k R (c • A) (c • p) :=
  ⟨h.toHarmonic.smul hc,h.angle.smul hc⟩

theorem add (h : HarmonicBound D J k R A p) (g : HarmonicBound D J k S L q) :
    HarmonicBound D J k (R+S) (A+L) (p+q) :=
  ⟨h.toHarmonic.add g.toHarmonic,h.angle.add g.angle⟩

theorem sum [Fintype ι] {A : ι → ℝ → SpaceTime d → Point d}
    {p : ι → ℝ → SpaceTime d → ℝ} {R : ι → ℝ}
    (h : ∀ i, HarmonicBound D J k (R i * B) (A i) (p i)) :
    HarmonicBound D J k ((∑ i, R i)*B) (∑ i, A i) (∑ i, p i) := by
  rw [Finset.sum_mul]
  exact ⟨Harmonic.sum (fun i => (h i).toHarmonic),Angle.sum (fun i => (h i).angle)⟩

end HarmonicBound

namespace CorrectionBound

theorem mono (h : CorrectionBound D J k R U A H q) (hr : R ≤ S) :
    CorrectionBound D J k S U A H q := ⟨h.toCorrects.mono hr,h.angle.mono hr,h.base⟩

theorem smul (h : CorrectionBound D J k R U A H q) (hc : ‖c‖ ≤ 1) :
    CorrectionBound D J k R U (c • A) (c • H) (c • q) :=
  ⟨h.toCorrects.smul h.base hc,h.angle.smul hc,h.base.const_smul c⟩

theorem add (h : CorrectionBound D J k R U A H p) (g : CorrectionBound D J k S U L F q) :
    CorrectionBound D J k (R+S) U (A+L) (H+F) (p+q) :=
  ⟨h.toCorrects.add g.toCorrects h.base g.base,h.angle.add g.angle,h.base.add g.base⟩

theorem sum [Fintype ι] {A H : ι → ℝ → SpaceTime d → Point d}
    {q : ι → ℝ → SpaceTime d → ℝ} {R : ι → ℝ}
    (h : ∀ i, CorrectionBound D J k (R i*B) U (A i) (H i) (q i)) :
    CorrectionBound D J k ((∑ i, R i)*B) U (∑ i, A i) (∑ i, H i) (∑ i, q i) := by
  rw [Finset.sum_mul]
  refine ⟨Corrects.sum (fun i => (h i).toCorrects) (fun i => (h i).base),
    Angle.sum (fun i => (h i).angle),?_⟩
  change ContDiff ℝ ∞ (fun z : ℝ × SpaceTime d => (∑ i, A i) z.1 z.2)
  simpa only [Function.uncurry,Finset.sum_apply] using
    ContDiff.sum (s := Finset.univ) (fun i _ => (h i).base)

end CorrectionBound

theorem Driver.harmonic (h : Active D J k v.velocity.uncurry B) (a : Tone) :
    HarmonicBound D J k (oscCost a.signal * B)
      (angular a.signal v.velocity.uncurry) (angular a.signal v.p) := by
  refine ⟨⟨⟨(a.trig.smooth.comp contDiff_fst).smul (h.smooth.comp contDiff_snd),?_,?_,?_⟩,
    (a.trig.smooth.comp contDiff_fst).smul (v.smooth.comp contDiff_snd),?_⟩,
      Angle.elementary a.trig h.bound⟩
  · intro θ t ht x hx
    rw [angular,Pi.smul_apply,h.off t ht x hx,smul_zero]
  · intro θ z hz
    exact (jet_scale h.smooth.contDiffAt (h.bound z hz) (a.signal θ)).mono
      (mul_le_mul_of_nonneg_right (oscCost_value a.trig θ) (h.bound z hz).nonneg)
  · intro θ t x hx
    change Piola.div (a.signal θ • v.velocity t) x = _
    rw [div_smul (F := v.velocity t) (section_smooth h.smooth t),v.div _ hx,mul_zero]
  intro θ t x hx
  change gradient (a.signal θ • sectionAt v.p t) x = _
  rw [grad_smul (section_smooth v.smooth t)]
  rfl

theorem Linked.estimate (X : Linked D J k B V) {f : Layers.Profile} (hf : Layers.Cell f) :
    HarmonicBound D J k (oscCost (Layers.radialTail f 0) * B) (X.value f) (X.potential f) :=
  let hg := hf.radialTail_spec.1.section_trig 0
  ⟨X.harmonic hf (oscCost_value hg),Angle.elementary hg X.outer.boundU⟩

def Tone.primitiveCost (a : Tone) := max ‖a.u / (a.n * Complex.I)‖ (oscCost a.primitive)

theorem corrected (a : Tone) (hV : ContDiff ℝ ∞ V) (P : Projected D J k B (mix U V) 0)
    (hB : 0 ≤ B) : CorrectionBound D J k (a.primitiveCost * B) U
      (angular a.signal V) (angular a.primitive P.U) (angular a.signal P.p) :=
  ⟨(mode_corrects a.odd a.u hV P).mono (mul_le_mul_of_nonneg_right (le_max_left ..) hB),
    (Angle.elementary a.primitive_trig P.boundU).mono
      (mul_le_mul_of_nonneg_right (le_max_right ..) hB),
    (a.trig.smooth.comp contDiff_fst).smul (hV.comp contDiff_snd)⟩

end NavierStokes.BoundaryDirection
