module

public import NavierStokes.Iteration.LerayLimit

/-!
# Transporting solutions to a common representative and joining finite prefixes
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes

namespace Domain

variable {d : ℕ} {D : Domain d} {u v : D.Path} {x : D.Velocity} {a b r : ℝ}
  {f : Force d} {g : ℝ → D.Derivs (Point d)} {Γ : Set (Point d)} {h k : ℝ → D.Wall ℝ}

theorem TimeH1.congr_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u v : ℝ → D.Bulk E} {g : ℝ → D.Derivs E} (hg : D.TimeH1 u g a b)
    (he : u =ᵐ[timeMeasure a b] v) : D.TimeH1 v g a b := by
  refine ⟨hg.1.ae_eq he,hg.2.1,?_⟩
  filter_upwards [he,hg.2.2] with t ht ht' using ht ▸ ht'

theorem EnergyFrom.congr_path (hg : D.EnergyFrom u g f r b) (hr : r ∈ Icc a b)
    (he : EqOn u v (Icc a b)) : D.EnergyFrom v g f r b := by
  intro t ht
  have hw : (∫ y in Ioc r t, D.power v f y) = ∫ y in Ioc r t, D.power u f y := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    simp only [power,he (show y ∈ Icc a b from ⟨hr.1.trans hy.1.le,hy.2.trans ht.2⟩)]
  rw [hw,← he hr,← he (show t ∈ Icc a b from ⟨hr.1.trans ht.1,ht.2⟩)]
  exact hg _ ht

theorem LerayHopf.congr_path (hu : D.LerayHopf x f u a b) (hab : a ≤ b)
    (he : EqOn u v (Icc a b)) : D.LerayHopf x f v a b := by
  have h0 := left_mem_Icc.mpr hab
  have ha : u =ᵐ[timeMeasure a b] v :=
    ae_restrict_of_forall_mem measurableSet_Ioo (he.mono Ioo_subset_Icc_self)
  obtain ⟨p,hp⟩ := hu.momentum
  obtain ⟨g,hg,hi,hl⟩ := hu.energy
  refine ⟨(he h0).symm.trans hu.initial,hu.strong_initial.congr he.symm (he h0).symm,
    fun y => (hu.weak y).congr (fun t ht => by rw [← he ht]),
    fun t ht => by rw [← he ht]; exact hu.values _ ht,hu.bounded.ae_eq ha,?_,
    ⟨p,hp.congr_path ha⟩,?_,?_,g,hg.congr_path ha,hi.congr_path h0 he,?_⟩
  · filter_upwards [ha,hu.dirichlet] with t ht hm using ht ▸ hm
  · filter_upwards [ha,hu.spatial_work] with t ht hm using ht ▸ hm
  · apply hu.work.congr
    filter_upwards [ha] with t ht
    simp only [power,ht]
  · filter_upwards [hl,ae_restrict_mem measurableSet_Ioo] with r hr ht
    exact hr.congr_path (Ioo_subset_Icc_self ht) he

theorem NormalControlled.congr_path (hu : D.NormalControlled Γ x h u a b) (hab : a ≤ b)
    (he : EqOn u v (Icc a b)) (hk : h =ᵐ[timeMeasure a b] k) :
    D.NormalControlled Γ x k v a b := by
  have h0 := left_mem_Icc.mpr hab
  have ha : u =ᵐ[timeMeasure a b] v :=
    ae_restrict_of_forall_mem measurableSet_Ioo (he.mono Ioo_subset_Icc_self)
  obtain ⟨p,hp⟩ := hu.momentum
  obtain ⟨g,hg⟩ := hu.spatial
  obtain ⟨hm,w,G,hG,hw⟩ := hu.regular
  refine ⟨⟨(he h0).symm.trans hu.initial,hu.strong_initial.congr he.symm (he h0).symm,
    fun y => (hu.weak y).congr (fun t ht => by rw [← he ht]),
    fun t ht => by rw [← he ht]; exact hu.values _ ht,⟨g,hg.congr_path ha⟩,?_,
    ⟨p,hp.congr_path ha⟩⟩,⟨hm.ae_eq hk,w,G,hG,?_⟩,?_,?_,?_⟩
  · filter_upwards [ha,hu.admissible] with t ht hm using ht ▸ hm
  · filter_upwards [hk,hw] with t ht hm using ht ▸ hm
  · filter_upwards [hk,hu.off_patch] with t ht hm using ht ▸ hm
  · filter_upwards [hk,hu.flux] with t ht hm
    rwa [← ht]
  · filter_upwards [ha,hk,hu.normal] with t ht hs hm
    rwa [← ht,← hs]

end Domain

namespace Iteration.Exhaust

variable {a b : ℝ} (s : Exhaust a b) {d : ℕ} {D : Domain d} {u : D.Path}
  {f : Force d} {Γ : Set (Point d)} {h : ℝ → D.Wall ℝ}

theorem join_self {E : Type*} (c : ℝ) (v : ℝ → E) : joinPath c v v = v := by
  funext t
  simp [joinPath]

theorem finite_leray (hf : Continuous f)
    (hp : ∀ j, D.LerayHopf (u (s.time j)) f u (s.time j) (s.time (j+1))) (n : ℕ) :
    D.LerayHopf (u a) f u a (s.time (n+1)) := by
  induction n with
  | zero => simpa only [s.start] using hp 0
  | succ n ih =>
    simpa only [join_self] using ih.join (hp (n+1)) (s.above _)
      (s.inc (Nat.lt_succ_self _)).le rfl hf

theorem finite_normal
    (hp : ∀ j, D.NormalControlled Γ (u (s.time j)) h u (s.time j) (s.time (j+1))) (n : ℕ) :
    D.NormalControlled Γ (u a) h u a (s.time (n+1)) := by
  induction n with
  | zero => simpa only [s.start] using hp 0
  | succ n ih =>
    simpa only [join_self] using ih.join (hp (n+1)) (s.above _)
      (s.inc (Nat.lt_succ_self _)).le rfl

theorem leray_pieces (hf : Continuous f)
    (hp : ∀ j, D.LerayHopf (u (s.time j)) f u (s.time j) (s.time (j+1)))
    (hb : ContinuousWithinAt u (Icc a b) b) : D.LerayHopf (u a) f u a b :=
  s.lerayHopf hf (s.finite_leray hf hp) (fun _ => hb.inner continuousWithinAt_const)

end Iteration.Exhaust
end NavierStokes
