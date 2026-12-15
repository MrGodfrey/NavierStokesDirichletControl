module

public import NavierStokes.BoundaryLocal.FormBounds
public import NavierStokes.Strong.Saddle
public import NavierStokes.Stokes.FiniteEstimate
import Mathlib.Tactic.Positivity

/-! # Time-integrated spatial norms and the two-derivative Stokes gain -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b R S : ℝ} {f g : ℝ → V} {u : ℝ → H}

def TimeBound (a b : ℝ) (f : ℝ → V) (R : ℝ) : Prop :=
  ∃ hf : MemLp f 2 (timeMeasure a b), ‖hf.toLp _‖ ≤ R

namespace TimeBound

omit [NormedSpace ℝ V] in
theorem mem (hf : TimeBound a b f R) : MemLp f 2 (timeMeasure a b) := hf.choose

omit [NormedSpace ℝ V] in
theorem mono (hf : TimeBound a b f R) (hle : R ≤ S) : TimeBound a b f S :=
  ⟨hf.choose,hf.choose_spec.trans hle⟩

omit [NormedSpace ℝ V] in
theorem add (hf : TimeBound a b f R) (hg : TimeBound a b g S) : TimeBound a b (f+g) (R+S) := by
  obtain ⟨hf,hr⟩ := hf
  obtain ⟨hg,hs⟩ := hg
  refine ⟨hf.add hg,?_⟩
  rw [hf.toLp_add hg]
  exact (norm_add_le _ _).trans (add_le_add hr hs)

omit [NormedSpace ℝ V] [NormedSpace ℝ H] in
theorem dominated (hf : TimeBound a b f R) (hu : AEStronglyMeasurable u (timeMeasure a b))
    (he : ∀ᵐ t ∂timeMeasure a b, ‖u t‖ ≤ ‖f t‖) : TimeBound a b u R := by
  obtain ⟨hf,hr⟩ := hf
  have hh := hf.mono hu he
  refine ⟨hh,le_trans (Lp.norm_le_norm_of_ae_le ?_) hr⟩
  filter_upwards [hh.coeFn_toLp,hf.coeFn_toLp,he] with t ht hg hr
  rw [ht,hg]
  exact hr

theorem map (hf : TimeBound a b f R) (L : V →L[ℝ] H) :
    TimeBound a b (L ∘ f) (‖L‖*R) := by
  obtain ⟨hf,hr⟩ := hf
  have hh := L.lipschitzWith.comp_memLp (map_zero L) hf
  refine ⟨hh,?_⟩
  have he : hh.toLp _ = L.compLp (hf.toLp _) := by
    apply Lp.ext
    filter_upwards [hh.coeFn_toLp,L.coeFn_compLp (hf.toLp _),hf.coeFn_toLp] with t ht hg he
    rw [ht,hg,he];rfl
  rw [he]
  exact (L.norm_compLp_le _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))

omit [NormedSpace ℝ V] in
theorem of_continuous (hab : a ≤ b) (hl : b-a ≤ 1) (hR : 0 ≤ R)
    (hc : ContinuousOn f (Icc a b)) (hf : ∀ t ∈ Icc a b, ‖f t‖ ≤ R) :
    TimeBound a b f R := by
  have hm := (Energy.Galerkin.continuous_memLp_two hc).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  exact ⟨hm,time_norm_bound hab hl hm hR hf⟩

theorem smul {χ : ℝ → ℝ} (hf : TimeBound a b f R) (hc : Continuous χ)
    (hn : ∀ t, ‖χ t‖ ≤ 1) : TimeBound a b (χ • f) R := by
  refine hf.dominated (hc.aestronglyMeasurable.smul hf.mem.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Pi.smul_apply',norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hn t)

end TimeBound

variable {d : ℕ} [NeZero d] (D : Domain d)

def shiftedH2 : D.Velocity →L[ℝ] D.vectorSobolev 2 :=
  D.stokesVelocityLift 0 ∘L D.vectorSobolev0 ∘L
    (ContinuousLinearMap.id ℝ D.Velocity - D.VEmbed ∘L D.VAdjoint)

theorem shiftedH2_apply (g : D.Velocity) :
    D.vectorSobolevEmbed 2 (shiftedH2 D g) = D.massInclusion (D.VAdjoint g) := by
  change D.vectorSobolevEmbed (0+2) (D.stokesVelocityLift 0
    (D.vectorSobolev0 (g-D.VEmbed (D.VAdjoint g)))) = _
  rw [D.stokesVelocityLift_apply,D.vectorSobolev0_apply,shifted_load]
  rfl

theorem FormBounds.h2 {w : ℝ → D.VGraph} {e : D.Path}
    (h : FormBounds D.massInclusion a b w e R) :
    ∃ U : ℝ → D.vectorSobolev 2, TimeBound a b U (‖shiftedH2 D‖ * R) ∧
      ∀ᵐ t ∂timeMeasure a b, D.vectorSobolevEmbed 2 (U t) = D.massInclusion (w t) := by
  obtain ⟨g,hg,hr,he⟩ := h.elliptic
  refine ⟨_,TimeBound.map (f := g) (a := a) (b := b) ⟨hg,hr⟩ (shiftedH2 D),?_⟩
  filter_upwards [he] with t ht
  rw [Function.comp_apply,shiftedH2_apply]
  apply congrArg D.massInclusion
  apply ext_inner_left ℝ
  intro z
  rw [ht,real_inner_comm (D.VAdjoint (g t)),real_inner_comm (g t)]
  exact D.load_apply _ _

end NavierStokes.Linear.Boundary
