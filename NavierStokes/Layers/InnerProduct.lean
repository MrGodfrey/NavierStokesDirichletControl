module

public import NavierStokes.Layers.InnerSeries

/-! # Bilinear operations on separated profiles -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {ε : ℝ} {D : Domain d} {T : D.TubeWidth}
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {I J : Set ℝ} {P Q : Profile → Prop}

theorem Flat.one : Flat (fun _ _ => 1) := ⟨_,.const 1,rfl⟩

theorem Flat.times {f g : Profile} (hf : Cell f) (hg : Flat g) : Cell (f * g) := by
  obtain ⟨a,ha,rfl⟩ := hg
  exact hf.times_trig ha

namespace Series

variable {A : Sheet d E} {B : Sheet d F}

theorem bilinear (h : Series P I A) (k : Series Q J B)
    (hm : ∀ {f g}, P f → Q g → P (f*g)) (L : E →L[ℝ] F →L[ℝ] G) :
    Series P I (fun t x z θ => L (A t x z θ) (B t x z θ)) := by
  induction h with
  | @basic a f hs hi hf =>
    induction k with
    | @basic b g ht _ hg =>
      let c (t : ℝ) (x : Point d) := L (a t x) (b t x)
      have hc : ContDiff ℝ ∞ c.uncurry := (L.contDiff.comp hs).clm_apply ht
      have hz : tsupport c ⊆ tsupport a := by
        apply closure_mono
        intro t h h'
        apply h
        funext x
        simp [c,show a t = 0 from h']
      apply (basic hc (hz.trans hi) (hm hf hg)).cong
      intro t x z θ
      simp only [Pi.mul_apply,c,map_smul,smul_apply,smul_smul,mul_comm]
    | add h k ih ik =>
      apply (ih.add ik).cong
      intro t x z θ
      simp only [Pi.add_apply,map_add]
  | add h k ih ik =>
    apply (ih.add ik).cong
    intro t x z θ
    simp only [Pi.add_apply,map_add,add_apply]

theorem pair (h : Inner ε A) (k : Inner ε B) (L : E →L[ℝ] F →L[ℝ] G) :
    Inner ε (fun t x z θ => L (A t x z θ) (B t x z θ)) :=
  h.bilinear k (fun hf hg => hf.mul hg) L

theorem right (h : Inner ε A) (k : OuterSeries B) (L : E →L[ℝ] F →L[ℝ] G) :
    Inner ε (fun t x z θ => L (A t x z θ) (B t x z θ)) :=
  h.bilinear k Flat.times L

theorem left (h : OuterSeries A) (k : Inner ε B) (L : E →L[ℝ] F →L[ℝ] G) :
    Inner ε (fun t x z θ => L (A t x z θ) (B t x z θ)) :=
  k.right h L.flip

theorem smooth {a : ℝ → Point d → E} (hs : ContDiff ℝ ∞ a.uncurry) :
    OuterSeries (fun t x _ _ => a t x) := by
  simpa only [one_smul] using basic hs (subset_univ _) Flat.one

theorem fourier {ι : Type} [Fintype ι] (a : FourierSum d ι) :
    OuterSeries (fun t x _ θ => a.eval t θ x) := by
  apply (sum Flat.one (G := fun i t x _ θ => a.g i θ • a.F i t x)
    (fun i => basic (a.smooth i) (subset_univ _) ⟨_,a.trig i,rfl⟩)).cong
  intro t x z θ
  simp only [Finset.sum_apply,FourierSum.eval]

theorem director (T : D.TubeWidth) : OuterSeries (fun _ x _ _ => T.director x) :=
  smooth (a := fun _ => T.director) (T.director_smooth.comp contDiff_snd)

theorem normal (T : D.TubeWidth) {U : Sheet d (Point d)} (h : Inner ε U) :
    Inner ε (fun t x z θ => ⟪T.director x,U t x z θ⟫) :=
  h.right (director T) (innerSL ℝ).flip

theorem transport {U : Sheet d (Point d)} (h : Inner ε A) (k : Inner ε U) :
    Inner ε (fun t x z θ => fderiv ℝ (fun y => A t y z θ) x (U t x z θ)) :=
  k.pair h.spaceD (ContinuousLinearMap.apply ℝ E)

theorem transport_right {U : Sheet d (Point d)} (h : Inner ε A) (k : OuterSeries U) :
    Inner ε (fun t x z θ => fderiv ℝ (fun y => A t y z θ) x (U t x z θ)) :=
  k.left h.spaceD (ContinuousLinearMap.apply ℝ E)

theorem transport_left {U : Sheet d (Point d)} (h : OuterSeries A) (k : Inner ε U) :
    Inner ε (fun t x z θ => fderiv ℝ (fun y => A t y z θ) x (U t x z θ)) :=
  k.right h.spaceD (ContinuousLinearMap.apply ℝ E)

theorem mul {U : Sheet d ℝ} (h : Inner ε U) (k : Inner ε A) :
    Inner ε (fun t x z θ => U t x z θ • A t x z θ) :=
  h.pair k (ContinuousLinearMap.lsmul ℝ ℝ)

theorem radial {U : Sheet d (Point d)} (T : D.TubeWidth) (h : Inner ε A) (k : Inner ε U) :
    Inner ε (fun t x z θ => ⟪T.director x,U t x z θ⟫ • A t x z θ) :=
  (k.normal T).mul h

theorem radial_right {U : Sheet d (Point d)} (T : D.TubeWidth) (h : Inner ε A)
    (k : OuterSeries U) :
    Inner ε (fun t x z θ => ⟪T.director x,U t x z θ⟫ • A t x z θ) := by
  have hn : OuterSeries (fun t x z θ => ⟪T.director x,U t x z θ⟫) := by
    exact (director T).bilinear k (fun ⟨a,ha,ea⟩ ⟨b,hb,eb⟩ =>
      ⟨_,ha.mul hb,by rw [ea,eb];rfl⟩) (innerSL ℝ)
  exact hn.left h (ContinuousLinearMap.lsmul ℝ ℝ)

end Series
end NavierStokes.Layers
