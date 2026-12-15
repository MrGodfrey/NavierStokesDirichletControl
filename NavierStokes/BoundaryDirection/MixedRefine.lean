module

public import NavierStokes.BoundaryDirection.MixedMomentum
public import NavierStokes.BoundaryDirection.MixedDual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Two uses of the mixed tensor estimate. The first gives the improved mass
bound, the second gives the smaller error in the terminal duality argument. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear.Boundary

open Domain Strong
variable {d : ℕ} [NeZero d] {D : Domain d} {a b M K R S : ℝ}
  {G : Background d} {w v : ℝ → D.VGraph} {e u f g : D.Path}
  {W V Z : ℝ → D.vectorSobolev 2}

open Real

variable {z : ℝ → D.gradientGraph (Point d)} {F A L : D.Path}

theorem dual_feedback (D : Domain d) (hd : d=2 ∨ d=3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a b R S K : ℝ} {z : ℝ → D.gradientGraph (Point d)}
      {w : ℝ → D.VGraph} {f : D.Path},
      (∀ t ∈ Icc a b, D.DivFree (D.H1Embed (z t))) →
      (∀ᵐ t ∂timeMeasure a b, MixedAt D (z t) (w t) (f t)) →
      SupSize D a b (D.massInclusion ∘ w) R → SupSize D a b (D.H1Embed ∘ z) S →
      0 ≤ K → (∀ t ∈ Icc a b, ‖D.massInclusion (w t)‖ ≤ K) →
      DualSize D a b f (C*(R+S)*K) := by
  obtain ⟨C,hC,h⟩ := mixed_dual D hd
  refine ⟨C,hC,?_⟩
  rintro a b R S K z w f hdiv hmix ⟨m,hm,h₁⟩ ⟨n,hn,h₂⟩ hK hmass
  have he := ((hm.add hn).scale' (zero_le_one.trans hC)).scale' hK
  rw [mul_comm K] at he
  refine ⟨_,he,?_⟩
  filter_upwards [h₁,h₂,hmix,ae_restrict_mem measurableSet_Ioo] with t ht hu hv hmem v
  obtain ⟨A,B,L,hf,hA,hB,hL⟩ := hv
  have hm := Ioo_subset_Icc_self hmem
  rw [hf,Pi.add_apply,mul_comm K]
  exact (h (w t) (z t) A B L _ _ ht.1 hu.1 (hdiv t hm) ht.2 hu.2 hA hB hL v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmass t hm)
      (mul_nonneg (zero_le_one.trans hC) (add_nonneg ht.1 hu.1))) (norm_nonneg _))

structure MixedCorrection (D : Domain d) (G : Background d) (a b : ℝ)
    (z : ℝ → D.gradientGraph (Point d)) (u A : D.Path)
    (w : ℝ → D.VGraph) (e f : D.Path) (R S K : ℝ) : Prop where
  solve : Solution D.massInclusion (G.forward D) a b 0 f w e
  load : TimeBound a b f R
  state : StrongState D a b (D.toH1Graph ∘ w) e R
  small : ∀ t ∈ Icc a b, ‖D.massInclusion (w t)‖ ≤ S
  integral : TimeBound a b w S
  test : DualSize D a b (f+A) K
  momentum : ∃ p, Nonlinear D G a b (z+D.toH1Graph ∘ w) (u+e) p

omit [NeZero d] in
theorem MixedCorrection.mono (h : MixedCorrection D G a b z u A w e f R S K) {R' S' K' : ℝ}
    (hr : R ≤ R') (hs : S ≤ S') (hk : K ≤ K') :
    MixedCorrection D G a b z u A w e f R' S' K' :=
  ⟨h.solve,h.load.mono hr,h.state.mono hr,fun _ ht => (h.small _ ht).trans hs,
    h.integral.mono hs,h.test.mono hk,h.momentum⟩



structure DualEstimate (D : Domain d) (X Y : ℝ) : Prop where
  tensor : ∀ {a b R S K : ℝ} {z : ℝ → D.gradientGraph (Point d)}
      {w : ℝ → D.VGraph} {f : D.Path},
      (∀ t ∈ Icc a b, D.DivFree (D.H1Embed (z t))) →
      (∀ᵐ t ∂timeMeasure a b, MixedAt D (z t) (w t) (f t)) →
      SupSize D a b (D.massInclusion ∘ w) R → SupSize D a b (D.H1Embed ∘ z) S →
      0 ≤ K → (∀ t ∈ Icc a b, ‖D.massInclusion (w t)‖ ≤ K) →
      DualSize D a b f (X*(R+S)*K)
  maximum : ∀ U : D.vectorSobolev 2, ∀ᵐ x ∂D.bulk, ‖D.vectorSobolevEmbed 2 U x‖ ≤ Y*‖U‖
  positive : 1 ≤ Y

variable {X Y J L₀ T : ℝ}

theorem DualEstimate.exists_estimate (D : Domain d) (hd : d=2 ∨ d=3) :
    ∃ X Y, 1 ≤ X ∧ 1 ≤ Y ∧ DualEstimate D X Y := by
  obtain ⟨X,hX,he⟩ := dual_feedback D hd
  obtain ⟨Y,hY,hm⟩ := maxH2 D hd
  exact ⟨X,Y,hX,hY,he,hm,hY⟩

set_option maxHeartbeats 500000 in
theorem raw_correction (hd : d=2 ∨ d=3) (H : DualEstimate D X Y)
    (hab : a ≤ b) (hl : b-a ≤ 1) (hG : BoundedDrift (G.forward D) a b M)
    (hz : StrongState D a b z u T) (hmax : SupSize D a b (D.H1Embed ∘ z) S)
    (hdiv : ∀ t ∈ Icc a b, D.DivFree (D.H1Embed (z t)))
    (hf : TimeBound a b F R) (hF : DualSize D a b F J) (hA : DualSize D a b (A-F) L₀)
    {p : ℝ → D.Bulk ℝ} (hp : MemLp p 2 (timeMeasure a b))
    (hm : ∀ᵐ t ∂timeMeasure a b, ∃ c, SelfAt D (z t) c ∧
      MomentumAt D G t (z t).val (u t) (p t) (F t-c))
    (hs : mixedNorm D (Entry.interaction D hd)*T*responseCost D M +
      2*mixedNorm D (selfLoad D hd)*(responseCost D M)^2*(2*R) ≤ 1/2) :
    let r := responseCost D M * (2*R)
    let y := X*(Y*r+S)
    let j := dualCost M * (J+y*r)
    ∃ w e f, MixedCorrection D G a b z u A w e f r j (L₀+y*j) := by
  intro r y j
  obtain ⟨Z,hZ,hz'⟩ := hz.h2
  have hn : TimeBound a b (-F) R := by
    refine hf.dominated hf.mem.aestronglyMeasurable.neg ?_
    filter_upwards with t
    rw [Pi.neg_apply,norm_neg]
  obtain ⟨f,w,e,W,hw,hf',he⟩ := correction_fixed hd hab hl hG hn hZ hs
  obtain ⟨hstate,hform,_⟩ := hw.bounds hab hl hG hf'
  have hr := hstate.rate.nonneg
  have hmix := feedback_mixed hd hz' hw.agrees
  have hh : SupSize D a b (D.massInclusion ∘ w) (Y*r) :=
    hstate.supSize H.positive H.maximum
  have h1 := H.tensor hdiv hmix hh hmax hr (fun t ht =>
    (D.VEmbed_norm_le (w t)).trans (hform t ht))
  have hd' : DualSize D a b f (J+y*r) := (hF.neg.add h1.neg).congr (by
    rw [← sub_eq_add_neg]; exact he.symm)
  obtain ⟨hsmall,hint⟩ := hd'.energy hw.solve hab hl hG
  have hj := H.tensor hdiv hmix hh hmax hint.nonneg hsmall
  have hcost := responseCost_ge D ((norm_nonneg (G.forward D a)).trans
    (hG.bound a (left_mem_Icc.mpr hab)))
  refine ⟨w,e,f,hw.solve,hf'.mono (le_mul_of_one_le_left hf'.nonneg hcost),hstate,
    hsmall,hint,(hA.add hj.neg).congr ?_,momentum_corrected hp hm hw.solve hf'.mem hmix he⟩
  filter_upwards [he] with t ht
  simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply,ht]
  abel

end NavierStokes.Linear.Boundary
