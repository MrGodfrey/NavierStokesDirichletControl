module

public import NavierStokes.Strong.Joint

/-! # A jointly smooth representative on a closed reference cylinder -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open scoped ContDiff

variable {n : ℕ} {D : Domain n}

variable [NeZero n] {a b s t : ℝ} {u : D.Path} {I : Set ℝ}

def field (u : D.Path) (p : SpaceTime n) : Point n :=
  WithLp.toLp 2 fun j => D.highRep (D.componentBulk j (u p.1)) p.2

omit [NeZero n] in
theorem field_apply (u : D.Path) (p : SpaceTime n) (j : Fin n) :
    field u p j = D.highRep (D.componentBulk j (u p.1)) p.2 := rfl

theorem field_smooth (ho : IsOpen I) (h : ∀ k, SmoothOrder D k u I) :
    ContDiffOn ℝ ∞ (field u) (I ×ˢ closure D.carrier) := by
  apply contDiffOn_euclidean.mpr
  intro j
  obtain ⟨g,hg,he⟩ := component_tower h j
  refine (hg.joint_smooth ho []).congr fun p hp => ?_
  rw [field_apply,joint,he p.1 hp.1]

omit [NeZero n] in
theorem component_all (h : ∀ k, SmoothOrder D k u I) {t : ℝ} (ht : t ∈ I) (j : Fin n) :
    D.HasAllGrad (D.componentBulk j (u t)) := by
  obtain ⟨g,hg,he⟩ := component_tower h j
  exact ⟨g t,he t ht,hg.grad t ht⟩

theorem field_ae (h : ∀ k, SmoothOrder D k u I) {t : ℝ} (ht : t ∈ I) :
    (fun x => field u (t,x)) =ᵐ[D.bulk] u t := by
  filter_upwards [ae_all_iff.mpr (fun j => (component_all h ht j).highRep_smoothOn.2),
    ae_all_iff.mpr (fun j => D.componentBulk_ae j (u t))] with x hx hu
  exact PiLp.ext fun j => (hx j).trans (hu j)

structure Window (D : Domain n) (u : D.Path) (a b T : ℝ) : Prop where
  restart : D.Free u a T
  values : ∀ t ∈ Icc a b, u t ∈ D.V
  orders : ∀ k, SmoothOrder D k u (Icc a b)
  time : ContDiffOn ℝ ∞ u (Icc a b)
  joint : ContDiffOn ℝ ∞ (field u) (Icc a b ×ˢ closure D.carrier)
  represents : ∀ t ∈ Icc a b, (fun x => field u (t,x)) =ᵐ[D.bulk] u t

theorem free_window (hd : n = 2 ∨ n = 3) (hu : D.Free u a b)
    (ha : a ≤ s) (hst : s < t) (hb : t ≤ b)
    (hA : ∀ k, StokesGain D k) (hB : ∀ k, ConvectionGain D k) :
    ∃ p q : ℝ, s < p ∧ p < q ∧ q < t ∧ Window D u p q b := by
  obtain ⟨r,y,hs,hry,hy,_,⟨w,hw,he⟩,h,_⟩ := free_all_orders hd hu ha hst hb hA hB
  obtain ⟨p,hp,_,_,hr⟩ := hu.restart (ha.trans hs.le) hry (hy.le.trans hb)
  obtain ⟨q,hpq,hq⟩ := exists_between hp.2
  have hj : Icc p q ⊆ Ioo r y := fun _ hz => ⟨hp.1.trans_le hz.1,hz.2.trans_lt hq⟩
  refine ⟨p,q,hs.trans hp.1,hpq,hq.trans hy,⟨hr b (right_mem_Icc.mpr
    ((hp.2.trans hy).le.trans hb)),?_,?_,?_,?_,?_⟩⟩
  · intro z hz
    rw [← D.range_VEmbed]
    exact ⟨w z,(he (Ioo_subset_Icc_self (hj hz))).symm⟩
  · intro k
    obtain ⟨U,hU,hu⟩ := h k
    exact ⟨U,hU.mono hj,fun z hz => hu z (hj hz)⟩
  · exact (D.VEmbed.contDiff.comp_contDiffOn (hw.mono hj)).congr
      (fun _ hz => he (Ioo_subset_Icc_self (hj hz)))
  · exact (field_smooth isOpen_Ioo h).mono (prod_mono hj Subset.rfl)
  · exact fun _ hz => field_ae h (hj hz)

end NavierStokes.Strong
