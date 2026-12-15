module

public import NavierStokes.Linear.SmoothingTones
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Planar wave data produced from a smoothed vector control -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing

open Stress Stress.Line Stress.Osc Pressure Real
open Stress.BoxVolume
variable {D : Domain 2} {a h r σ δ B : ℝ} {d k : ℕ} {S K : Set (Point 2)}
    {G : Background 2} {x : D.VGraph}
    {f : Fin 2 → Smooth (SpaceTime 2)} {p : Smooth (SpaceTime 2)}
    {W : Fin 4 → Wave D (Ioo a (a+3*h/4)) S 0}

def widen {I J : Set ℝ} (hIJ : I ⊆ J) (w : Wave D I S 0) : Wave D J S 0 where
  A := w.A
  φ := w.φ
  H := w.H
  F := w.F
  potential := ⟨w.potential.1,Set.Subset.trans w.potential.2 (prod_mono hIJ (Subset.refl _))⟩
  input := ⟨w.input.1,Set.Subset.trans w.input.2 (prod_mono hIJ (Subset.refl _))⟩
  force i := ⟨(w.force i).1,Set.Subset.trans (w.force i).2 (prod_mono hIJ (Subset.refl _))⟩
  smooth := w.smooth
  field := w.field
  div := w.div
  tangent := w.tangent
  normalized := w.normalized
  mean := w.mean

theorem WaveBounds.widened {I J : Set ℝ} (hIJ : I ⊆ J) {w : Wave D I S 0}
    {R : ℝ} (hw : WaveBounds d w B R) : WaveBounds d (widen hIJ w) B R :=
  ⟨hw.velocity,hw.potential,hw.input,hw.force⟩

structure PlanarData (W : Fin 4 → Wave D (Ioo a (a+3*h/4)) S 0)
    (f : Fin 2 → Smooth (SpaceTime 2)) (p : Smooth (SpaceTime 2))
    (d : ℕ) (B : ℝ) : Prop where
  source : ∀ i, Inside (Ioo a (a+3*h/4) ×ˢ S) (f i)
  pressure : Inside (Ioo a (a+3*h/4) ×ˢ S) p
  cancel : ∀ i, i ≠ 0 → corrected f W p i = 0
  wave : ∀ i, WaveBounds d (W i) B (B^2)
  full_p : Full d p.val (B^2)
  full_f : ∀ i, Full d (f i).val (B^2)
  early : ∀ i τ, a+2*h/3 ≤ τ → (W i).A τ = 0
  off : ∀ δ τ, a+2*h/3 ≤ τ → ∀ x, oscillating tones δ W f p (τ,x) = 0

theorem WaveBounds.lower {n : ℕ} {P : Domain n} {I : Set ℝ} {Q : Set (Point n)} {j : Fin n}
    {w : Wave P I Q j} {R : ℝ} (hw : WaveBounds d w B R) (hl : k ≤ d) :
    WaveBounds k w B R :=
  ⟨hw.velocity.lower hl,hw.potential.lower hl,hw.input.lower hl,fun i => (hw.force i).lower hl⟩

theorem PlanarData.lower (hw : PlanarData W f p d B) (hl : k ≤ d) : PlanarData W f p k B :=
  ⟨hw.source,hw.pressure,hw.cancel,fun i => (hw.wave i).lower hl,
    hw.full_p.lower hl,fun i => (hw.full_f i).lower hl,hw.early,hw.off⟩

theorem PlanarData.scalar_bound (hw : PlanarData W f p d B) (hk : k+2 ≤ d)
    (hd : δ ∈ Ioc 0 1) (hb : B ∈ Icc 0 1) :
    Full k (scalarBody tones W δ f p).val (controlCoeff k * B * δ⁻¹^(2*(k+2))) :=
  control_bound hw.wave hw.full_p hw.full_f hk hd hb

theorem PlanarData.support (hw : PlanarData W f p d B) (hh : 0 < h) (δ : ℝ) :
    InteriorControl S a (a+h) (scalarBody tones W δ f p).val := by
  have hs := scalarBody_inside hw.source hw.pressure tones W δ
  exact ⟨Smooth.regular _,hs.1,Set.Subset.trans hs.2
    (prod_mono (Ioo_subset_Ioo_right (by linarith)) (Subset.refl _))⟩

theorem planar_data {l u : Fin 2 → ℝ}
    (hlr : ∀ i, l i < u i) (hQ : D.IsInteriorControl (region l u))
    (hk : IsCompact K) (hi : K ⊆ region l u) (d k : ℕ) (hkd : k+2 ≤ d)
    {J : ℝ} (hJ : 1 ≤ J) :
    ∃ N : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∀ {a h r σ : ℝ}, h ∈ Ioc 0 1 → 0 < r → 0 < σ → σ ≤ h →
      ∀ {G : Background 2} {x : D.VGraph} {F : NavierStokes.Force 2}
        {v : ℝ → D.VGraph} {e : D.Path}
        (hc : SmoothControl D G K a h x σ (exp (J*(h⁻¹)^4)*r) F v e),
      let B := size T N h r σ
      ∃ (W : Fin 4 → Wave D (Ioo a (a+3*h/4)) (region l u) 0) (p : Smooth (SpaceTime 2)),
        PlanarData W (columns hc.smooth) p d B ∧ WaveJets W k B B := by
  obtain ⟨N,T,hT,H⟩ := smooth_box hlr hQ hk hi d hJ
  refine ⟨N,3+T,by linarith,?_⟩
  intro a h r σ hh hr hσ hs G x F v e hc
  obtain ⟨⟨W,p,hp,he,hW,hP⟩,hf⟩ := H hh hr hσ hs hc
  let A := size T N h r σ
  let B := size (3+T) N h r σ
  have ha : 0 < A := size_pos hr hσ _ _ _
  have hb : 3*A ≤ B := by
    unfold A B size
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (cost_shift (by norm_num : (0:ℝ) ≤ 3) T hh)
        (by positivity)) (by positivity)
  have hab : A ≤ B := by linarith
  have hab₂ := pow_le_pow_left₀ ha.le hab 2
  have ht : Ioo a (a+2*h/3) ⊆ Ioo a (a+3*h/4) := Ioo_subset_Ioo_right (by linarith [hh.1])
  have hs' (i) : Inside (Ioo a (a+2*h/3) ×ˢ region l u) (columns hc.smooth i) := by
    have hu := (columns_support hc.smooth i).trans hc.support
    exact ⟨(isCompact_Icc.prod hk).of_isClosed_subset (isClosed_tsupport _) hu,
      hu.trans (prod_mono (Icc_subset_Ioo (by linarith [hh.1]) (by linarith [hh.1])) hi)⟩
  have hW' := fun i => (hW i).widened ht
  refine ⟨widen ht ∘ W,p,⟨fun i => ⟨(hs' i).1,Set.Subset.trans (hs' i).2
    (prod_mono ht (Subset.refl _))⟩,⟨hp.1,Set.Subset.trans hp.2 (prod_mono ht (Subset.refl _))⟩,
    ?_,fun i => (hW' i).mono hab hab₂,hP.mono hab₂,fun i => (hf i).mono hab₂,?_,?_⟩,
    wave_jets hW' hkd ha.le ?_⟩
  · intro i h
    have hi : i = 1 := by omega
    subst i
    exact he
  · intro i τ hτ
    obtain ⟨Q,_,hQ,hz⟩ := (W i).compact_time
    exact hz τ (fun he => (hQ he).2.not_ge hτ)
  · intro δ τ hτ x
    exact image_eq_zero_of_notMem_tsupport
      (f := oscillating tones δ W (columns hc.smooth) p) (x := (τ,x))
      (fun h => (oscillating_support tones δ W hs' hp h).1.2.not_ge hτ)
  · norm_num
    linarith

end Smoothing
end NavierStokes.Linear
