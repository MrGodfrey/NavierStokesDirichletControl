module

public import NavierStokes.BoundaryEntry.Drift
public import NavierStokes.BoundaryEntry.Time
public import NavierStokes.BoundaryLocal.StrongState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! The unprojected correction map with an arbitrary wall field in L²H². -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear.Boundary

set_option maxHeartbeats 700000
open Domain Strong
variable {d : ℕ} [NeZero d] {D : Domain d} {a b M K R S : ℝ}
  {G : Background d} {w v : ℝ → D.VGraph} {e u f g : D.Path}
  {W V Z : ℝ → D.vectorSobolev 2}


structure Response (D : Domain d) (G : Background d) (a b : ℝ)
    (f : D.Path) (w : ℝ → D.VGraph) (e : D.Path) (W : ℝ → D.vectorSobolev 2) : Prop where
  solve : Solution D.massInclusion (G.forward D) a b 0 f w e
  agrees : ∀ᵐ t ∂timeMeasure a b, D.vectorSobolevEmbed 2 (W t) = D.massInclusion (w t)

omit [NeZero d] in
theorem Response.sub (h : Response D G a b f w e W) (h' : Response D G a b g v u V) :
    Response D G a b (f-g) (w-v) (e-u) (W-V) := by
  have hs := h.solve.sub h'.solve
  rw [sub_zero] at hs
  refine ⟨hs,?_⟩
  filter_upwards [h.agrees,h'.agrees] with t ht ht'
  rw [Pi.sub_apply,Pi.sub_apply,map_sub,map_sub,ht,ht']

def responseCost (D : Domain d) (M : ℝ) := (1+‖shiftedH2 D‖)*strongCost M

theorem responseCost_ge (D : Domain d) (hm : 0 ≤ M) : 1 ≤ responseCost D M :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg (shiftedH2 D))) (strongCost_ge hm)

theorem Response.bounds (h : Response D G a b f w e W)
    (hab : a ≤ b) (hl : b-a ≤ 1) (hG : BoundedDrift (G.forward D) a b M)
    (hf : TimeBound a b f R) :
    StrongState D a b (D.toH1Graph ∘ w) e (responseCost D M * R) ∧
    (∀ t ∈ Icc a b, ‖w t‖ ≤ responseCost D M * R) ∧
    TimeBound a b W (responseCost D M * R) := by
  have hh := form_bounds h.solve D.massInclusion_compact D.massInclusion_injective hab hl
    hG (by rw [norm_zero];exact hf.nonneg) hf.mem hf.choose_spec
  have hn := strongCost_ge ((norm_nonneg (G.forward D a)).trans (hG.bound a (left_mem_Icc.mpr hab)))
  have hr := hf.nonneg
  have h1 := StrongState.of_form h.solve hab hh
  rw [responseCost,mul_assoc]
  obtain ⟨U,hu,hu'⟩ := h1.h2
  refine ⟨h1,fun t ht => (hh.form t ht).trans (le_mul_of_one_le_left
    (by positivity) (le_add_of_nonneg_right (norm_nonneg (shiftedH2 D)))), hu.congr ?_⟩
  filter_upwards [hu',h.agrees] with t ht he
  exact D.vectorSobolevEmbed_injective _ (ht.trans he.symm)

omit [NeZero d] in
def mixedNorm (D : Domain d) (L : D.vectorSobolev 2 →L[ℝ] D.VGraph →L[ℝ] D.Velocity) :=
  Entry.driftNorm (E := D.vectorSobolev 2) (V := D.VGraph) (H := D.Velocity) L

omit [NeZero d] in
theorem mixed_product (L : D.vectorSobolev 2 →L[ℝ] D.VGraph →L[ℝ] D.Velocity)
    (hZ : TimeBound a b Z S) (hw : ContinuousOn w (Icc a b)) (hr : 0 ≤ R)
    (h : ∀ t ∈ Icc a b, ‖w t‖ ≤ R) :
    TimeBound a b (fun t => L (Z t) (w t)) (mixedNorm D L*S*R) :=
  TimeBound.bilinear (X := D.vectorSobolev 2) (Y := D.VGraph) (Z := D.Velocity) L hZ ((Energy.Galerkin.continuous_memLp_two hw).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).aestronglyMeasurable hr
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => h t (Ioo_subset_Icc_self ht))

def selfLoad (D : Domain d) (hd : d=2 ∨ d=3) :
    D.vectorSobolev 2 →L[ℝ] D.VGraph →L[ℝ] D.Velocity :=
  (Entry.advect D hd).bilinearComp (ContinuousLinearMap.id ℝ _) D.toH1Graph

def feedback (D : Domain d) (hd : d=2 ∨ d=3) (Z W : ℝ → D.vectorSobolev 2)
    (w : ℝ → D.VGraph) : D.Path :=
  fun t => Entry.interaction D hd (Z t) (w t) + selfLoad D hd (W t) (w t)

variable (hd : d=2 ∨ d=3)

theorem Response.feedback_bound (h : Response D G a b f w e W)
    (hab : a ≤ b) (hl : b-a ≤ 1) (hG : BoundedDrift (G.forward D) a b M)
    (hf : TimeBound a b f R) (hz : TimeBound a b Z S) :
    let K := responseCost D M
    TimeBound a b (feedback D hd Z W w)
      (mixedNorm D (Entry.interaction D hd)*S*(K*R) + mixedNorm D (selfLoad D hd)*(K*R)*(K*R)) := by
  obtain ⟨_,hw,hW⟩ := h.bounds hab hl hG hf
  exact (mixed_product _ hz h.solve.strong.continuous hW.nonneg hw).add
    (mixed_product _ hW h.solve.strong.continuous hW.nonneg hw)

theorem Response.feedback_sub (h : Response D G a b f w e W)
    (h' : Response D G a b g v u V)
    (hab : a ≤ b) (hl : b-a ≤ 1) (hG : BoundedDrift (G.forward D) a b M)
    (hf : TimeBound a b f R) (hg : TimeBound a b g R) (hs : TimeBound a b (f-g) K)
    (hz : TimeBound a b Z S) :
    let L := responseCost D M
    TimeBound a b (feedback D hd Z W w-feedback D hd Z V v)
      ((mixedNorm D (Entry.interaction D hd)*S*L + 2*mixedNorm D (selfLoad D hd)*L^2*R)*K) := by
  obtain ⟨_,hw,hW⟩ := h.bounds hab hl hG hf
  obtain ⟨_,_,hV⟩ := h'.bounds hab hl hG hg
  obtain ⟨_,hu,hU⟩ := (h.sub h').bounds hab hl hG hs
  have hc := (h.sub h').solve.strong.continuous
  have hh := ((mixed_product (Entry.interaction D hd) hz hc hU.nonneg hu).add
    (mixed_product (selfLoad D hd) hU h.solve.strong.continuous hW.nonneg hw)).add
      (mixed_product (selfLoad D hd) hV hc hU.nonneg hu)
  refine (hh.congr ?_).mono (le_of_eq (by ring))
  filter_upwards with t
  simp only [Pi.add_apply,Pi.sub_apply,feedback,map_sub,sub_apply]
  abel

end NavierStokes.Linear.Boundary
