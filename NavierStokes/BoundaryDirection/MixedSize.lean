module

public import NavierStokes.BoundaryDirection.MixedEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear.Boundary

open Domain Strong
variable {d : ℕ} [NeZero d] {D : Domain d} {a b M K R S : ℝ}
  {G : Background d} {w v : ℝ → D.VGraph} {e u f g : D.Path}
  {W V Z : ℝ → D.vectorSobolev 2}


open Real Pressure

variable {H : ℝ}

omit [NeZero d] in
theorem TimeBound.norm' {X : Type} [NormedAddCommGroup X] {z : ℝ → X}
    (h : TimeBound a b z R) : TimeBound a b (fun t => ‖z t‖) R := by
  exact h.dominated h.mem.norm.aestronglyMeasurable (ae_of_all _ (fun t => by simp))

theorem TimeBound.scale' {z : ℝ → ℝ} (h : TimeBound a b z R) (hc : 0 ≤ K) :
    TimeBound a b (fun t => K*z t) (K*R) := by
  obtain ⟨hz,hR⟩ := h
  refine ⟨hz.const_smul K,?_⟩
  change ‖(hz.const_smul K).toLp (K • z)‖ ≤ _
  rw [hz.toLp_const_smul,norm_smul,Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hR hc

omit [NeZero d] in
theorem maxH2 (D : Domain d) (hd : d=2 ∨ d=3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ U : D.vectorSobolev 2,
      ∀ᵐ x ∂D.bulk, ‖D.vectorSobolevEmbed 2 U x‖ ≤ C*‖U‖ := by
  choose L hL using Entry.bounded_component D hd
  let C := ∑ j, ‖L j‖
  refine ⟨1+C,le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg (L i)),?_⟩
  intro U
  have hu (j) : ∀ᵐ x ∂D.bulk, ‖D.vectorSobolevEmbed 2 U x j‖ ≤ ‖L j‖*‖U‖ := by
    filter_upwards [hL j U,ae_le_lpNorm_exponent_top (Lp.memLp (L j U))] with x he hb
    rw [← he]
    exact hb.trans ((L j).le_opNorm _)
  filter_upwards [ae_all_iff.mpr hu] with x hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (norm_nonneg U))
  unfold C
  rw [Finset.sum_mul,← sum_axis (D.vectorSobolevEmbed 2 U x)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    simpa [norm_smul,axis] using hx i)

def SupSize (D : Domain d) (a b : ℝ) (f : D.Path) (R : ℝ) : Prop :=
  ∃ m : ℝ → ℝ, TimeBound a b m R ∧
    ∀ᵐ t ∂timeMeasure a b, 0 ≤ m t ∧ ∀ᵐ x ∂D.bulk, ‖f t x‖ ≤ m t

omit [NeZero d] in
theorem SupSize.mono (h : SupSize D a b f R) (he : R ≤ S) : SupSize D a b f S := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm.mono he,h⟩

omit [NeZero d] in
theorem SupSize.add (h : SupSize D a b f R) (k : SupSize D a b g S) :
    SupSize D a b (f+g) (R+S) := by
  obtain ⟨m,hm,h⟩ := h
  obtain ⟨n,hn,k⟩ := k
  refine ⟨_,hm.add hn,?_⟩
  filter_upwards [h,k] with t ht kt
  refine ⟨add_nonneg ht.1 kt.1,?_⟩
  filter_upwards [ht.2,kt.2,Lp.coeFn_add (f t) (g t)] with x hx kx he
  rw [Pi.add_apply,he,Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add hx kx)

omit [NeZero d] in
theorem StrongState.supSize {z : ℝ → D.gradientGraph (Point d)}
    (h : StrongState D a b z e R) (hc : 1 ≤ K)
    (hb : ∀ U : D.vectorSobolev 2, ∀ᵐ x ∂D.bulk, ‖D.vectorSobolevEmbed 2 U x‖ ≤ K*‖U‖) :
    SupSize D a b (D.H1Embed ∘ z) (K*R) := by
  obtain ⟨U,hU,he⟩ := h.h2
  refine ⟨_,hU.norm'.scale' (zero_le_one.trans hc),?_⟩
  filter_upwards [he] with t ht
  rw [Function.comp_apply,← ht]
  exact ⟨by positivity,hb _⟩

omit [NeZero d] in
theorem DualSize.mono (h : DualSize D a b f R) (he : R ≤ S) : DualSize D a b f S := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm.mono he,h⟩

omit [NeZero d] in
theorem DualSize.congr (h : DualSize D a b f R) (he : f =ᵐ[timeMeasure a b] g) :
    DualSize D a b g R := by
  obtain ⟨m,hm,h⟩ := h
  refine ⟨m,hm,?_⟩
  filter_upwards [he,h] with t ht hl
  rw [← ht]
  exact hl

omit [NeZero d] in
theorem DualSize.add (h : DualSize D a b f R) (k : DualSize D a b g S) :
    DualSize D a b (f+g) (R+S) := by
  obtain ⟨m,hm,h⟩ := h
  obtain ⟨n,hn,k⟩ := k
  refine ⟨_,hm.add hn,?_⟩
  filter_upwards [h,k] with t ht kt x
  rw [Pi.add_apply,inner_add_left,Pi.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ht x) (kt x))

omit [NeZero d] in
theorem DualSize.neg (h : DualSize D a b f R) : DualSize D a b (-f) R := by
  obtain ⟨m,hm,h⟩ := h
  refine ⟨m,hm,?_⟩
  filter_upwards [h] with t ht x
  rw [Pi.neg_apply,inner_neg_left,abs_neg]
  exact ht x

omit [NeZero d] in
theorem DualSize.of_time (h : TimeBound a b f R) : DualSize D a b f R := by
  refine ⟨_,h.norm',ae_of_all _ fun t v => (abs_real_inner_le_norm _ _).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (D.VEmbed_norm_le v) (norm_nonneg _)

theorem DualSize.weighted (hH : 0 < H) (h : D.Hardy H) (hab : a ≤ b) (hl : b-a ≤ 1)
    (hR : 0 ≤ R) {F : NavierStokes.Force d} (hF : Continuous F)
    (hf : ∀ t ∈ Icc a b, lpNorm (fun x => D.wallDist x • F (t,x)) 2 D.bulk ≤ R) :
    DualSize D a b (bodySlice D hF) (R*H) := by
  have h0 : 0 ≤ R*H := by positivity
  refine ⟨fun _ => R*H,TimeBound.of_continuous hab hl h0 continuousOn_const
    (fun _ _ => (Real.norm_of_nonneg h0).le),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht v
  rw [mul_assoc]
  exact Remainder.force_bound h hF (hf _ (Ioo_subset_Icc_self ht)) v

end NavierStokes.Linear.Boundary
