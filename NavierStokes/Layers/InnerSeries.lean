module

public import NavierStokes.Layers.InnerGap

/-! # Separated smooth amplitudes and fixed cell profiles -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

abbrev Sheet (d : ℕ) (E : Type) := ℝ → Point d → ℝ → ℝ → E

variable {d : ℕ} {ε : ℝ} {D : Domain d} {T : D.TubeWidth}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set ℝ} {P : Profile → Prop}

inductive Series (P : Profile → Prop) (I : Set ℝ) : Sheet d E → Prop
  | basic {A : ℝ → Point d → E} {f : Profile}
    (hs : ContDiff ℝ ∞ A.uncurry) (hi : tsupport A ⊆ I) (hf : P f) :
    Series P I (fun t x z θ => f z θ • A t x)
  | add {A B : Sheet d E} (h : Series P I A) (k : Series P I B) : Series P I (A+B)

abbrev Inner (ε : ℝ) (F : Sheet d E) := Series Cell (Ioo 0 ε) F

def Flat (f : Profile) := ∃ g : Osc, Trig g ∧ f = fun _ => g

abbrev OuterSeries (F : Sheet d E) := Series Flat univ F

namespace Series

variable {A B : Sheet d E}

theorem zero {f : Profile} (hf : P f) : Series (d := d) (E := E) P I 0 := by
  have h := basic (A := (0 : ℝ → Point d → E)) (I := I)
    contDiff_const (by simp) hf
  simpa only [Pi.zero_apply,smul_zero] using! h

theorem cong (h : Series P I A) (he : ∀ t x z θ, A t x z θ = B t x z θ) :
    Series P I B := (show A = B by funext t x z θ; exact he t x z θ) ▸ h

theorem sum {ι : Type} [Fintype ι] {G : ι → Sheet d E} {f : Profile} (hf : P f)
    (h : ∀ i, Series P I (G i)) : Series P I (∑ i, G i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero hf
  | @insert i a hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem neg (h : Series P I A) : Series P I (-A) := by
  induction h with
  | @basic A f hs hi hf =>
    simpa only [Pi.neg_apply,smul_neg] using!
      (basic (A := -A) hs.neg ((tsupport_neg _).subset.trans hi) hf)
  | add h k ih ik => rw [neg_add]; exact ih.add ik

theorem sub (h : Series P I A) (k : Series P I B) : Series P I (A-B) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem space (h : Series P I A) (t z θ : ℝ) :
    ContDiff ℝ ∞ (fun x => A t x z θ) := by
  induction h with
  | basic hs hi hf => exact contDiff_const.smul (hs.comp (contDiff_const.prodMk contDiff_id))
  | add h k ih ik => exact ih.add ik

theorem spaceD (h : Series P I A) :
    Series P I (fun t x z θ => fderiv ℝ (fun y => A t y z θ) x) := by
  induction h with
  | @basic A f hs hi hf =>
    have ha : tsupport (fun t => fderiv ℝ (A t)) ⊆ tsupport A := by
      apply closure_mono
      intro t ht ht'
      have hz : A t = 0 := ht'
      apply ht
      simp [hz]
    apply (basic (A := fun t => fderiv ℝ (A t)) (space_smooth hs) (ha.trans hi) hf).cong
    intro t x z θ
    exact (fderiv_const_smul (f := A t)
      ((hs.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable (by simp) x) (f z θ)).symm
  | add h k ih ik =>
    apply (ih.add ik).cong
    intro t x z θ
    exact (fderiv_add ((h.space t z θ).differentiable (by simp) x)
      ((k.space t z θ).differentiable (by simp) x)).symm

theorem divide [CompleteSpace E] (T : D.TubeWidth) (h : Series P I A) :
    ∃ B : Sheet d E, Series P I B ∧
      (∀ t x, x ∈ T.core → ∀ z θ, A t x z θ - A t (T.foot x) z θ =
        T.depth x • B t x z θ) ∧
      (∀ t x, x ∈ frontier D.carrier → ∀ z θ, B t x z θ =
        fderiv ℝ (fun y => A t y z θ) x (T.inward x)) := by
  induction h with
  | @basic A f hs hi hf =>
    refine ⟨_,basic (T.gap_smooth hs) (T.gap_support.trans hi) hf,?_,?_⟩
    · intro t x hx z θ
      rw [← smul_sub,T.gap_eq hs t hx,smul_comm]
    · intro t x hx z θ
      have ha : ContDiff ℝ ∞ (A t) := hs.comp (contDiff_const.prodMk contDiff_id)
      change _ = fderiv ℝ (f z θ • A t) x (T.inward x)
      rw [T.gap_wall A t hx,fderiv_const_smul (ha.differentiable (by simp) x)]
      rfl
  | add h k ih ik =>
    obtain ⟨F,hF,hf,hf'⟩ := ih
    obtain ⟨G,hG,hg,hg'⟩ := ik
    refine ⟨_,hF.add hG,?_,?_⟩
    · intro t x hx z θ
      simp only [Pi.add_apply,smul_add,← hf t x hx z θ,← hg t x hx z θ]
      abel
    · intro t x hx z θ
      simp only [Pi.add_apply,hf' t x hx z θ,hg' t x hx z θ]
      rw [fderiv_fun_add ((h.space t z θ).differentiable (by simp) x)
        ((k.space t z θ).differentiable (by simp) x)]
      rfl

theorem weight (h : Inner ε A) : Inner ε (fun t x z θ => z • A t x z θ) := by
  induction h with
  | basic hs hi hf => simp only [smul_smul]; exact basic hs hi hf.times_z
  | add h k ih ik =>
    apply (ih.add ik).cong
    intro t x z θ
    simp only [Pi.add_apply,smul_add]

theorem decay (h : Inner ε A) :
    Decays (fun s : T.Sample (Icc 0 ε) => A s.t s.x s.z s.angle) := by
  induction h with
  | @basic A f hs hi hf =>
    exact (Decays.profile hf).times (A := A) isCompact_Icc hs.continuous.continuousOn
  | add h k ih ik => exact ih.add ik

end Series
end NavierStokes.Layers
