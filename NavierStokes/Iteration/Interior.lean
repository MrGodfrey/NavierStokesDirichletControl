module

public import NavierStokes.Iteration.Restart

/-!
# Scalar interior tracking through infinitely many Leray–Hopf intervals

The spatial support stays in one compact set. The gaps in time need not be
uniform, and the prescribed free solution can be restarted exactly at the
accumulation time if it is strongly continuous there.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

namespace NavierStokes.Iteration.Schedule

variable {L : ℝ} {p C : ℕ → ℝ} (s : Schedule L p C)
  {d : ℕ} {D : Domain d} {T : ℝ} {K ω₀ : Set (Point d)} {ζ : ℕ → SpaceTime d → ℝ}

theorem control_series (hK : IsCompact K)
    (hζ : ∀ j, InteriorControl K (s.time j) (s.time (j+1)) (ζ j))
    (hd : ∀ j k, k ≤ s.m j → ∀ z : SpaceTime d, z.1 ∈ Ioo (s.time j) (s.time (j+1)) →
      ‖iteratedFDeriv ℝ k (ζ j) z‖ ≤ s.h j) :
    ∃ g : SpaceTime d → ℝ, InteriorControl K 0 L g ∧
      (∀ j t, t ∈ Ioo (s.time j) (s.time (j+1)) → ∀ y, ζ j (t,y) = g (t,y)) ∧
      (∀ t, s.stop ≤ t → ∀ y, g (t,y) = 0) := by
  have hgap (j : ℕ) : ∃ a b : ℝ, s.time j < a ∧ b < s.time (j+1) ∧
      ∀ z : SpaceTime d, z.1 ∈ Ioo (s.time j) (s.time (j+1)) →
        ζ j z ≠ 0 → z ∈ Icc a b ×ˢ K := by
    have hc := (hζ j).2.1.isCompact
    have hs := (hζ j).2.2
    rcases (tsupport (ζ j)).eq_empty_or_nonempty with he | he
    · refine ⟨s.time (j+1),s.time j,s.time_strictMono (Nat.lt_succ_self j),
        s.time_strictMono (Nat.lt_succ_self j),?_⟩
      intro z _ hz
      have h : z ∈ tsupport (ζ j) := subset_closure hz
      rw [he] at h
      exact h.elim
    obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn he continuous_fst.continuousOn
    obtain ⟨b,hb,hmax⟩ := hc.exists_isMaxOn he continuous_fst.continuousOn
    refine ⟨a.1,b.1,(hs ha).1.1,(hs hb).1.2,?_⟩
    intro z _ hz
    have h : z ∈ tsupport (ζ j) := subset_closure hz
    exact ⟨⟨hmin h,hmax h⟩,(hs h).2⟩
  obtain ⟨g,hg,hc,hs,he,hz⟩ := s.glue hK (w := ζ)
    (fun j => (hζ j).1.contDiffOn) hgap hd
  refine ⟨g,⟨hg,hc,hs⟩,?_,fun t ht y => hz (t,y) ht⟩
  intro j t ht y
  rw [he j (t,y) (Ioo_subset_Icc_self ht),indicator_of_mem (show (t,y) ∈
    Ioo (s.time j) (s.time (j+1)) ×ˢ (univ : Set (Point d)) from ⟨ht,mem_univ _⟩)]

variable {e : Point d} {w : ℕ → D.Path} {v : D.Path} {x : ℕ → D.Velocity} {δ : ℕ → ℝ}

theorem interior (hK : IsCompact K) (hω₀ : K ⊆ ω₀) (hT : L ≤ T)
    (hζ : ∀ j, InteriorControl K (s.time j) (s.time (j+1)) (ζ j))
    (hd : ∀ j k, k ≤ s.m j → ∀ z : SpaceTime d, z.1 ∈ Ioo (s.time j) (s.time (j+1)) →
      ‖iteratedFDeriv ℝ k (ζ j) z‖ ≤ s.h j)
    (hp : ∀ j, D.LerayHopf (x j) (scalarForce e (ζ j)) (w j) (s.time j) (s.time (j+1)))
    (hj : ∀ j, w j (s.time (j+1)) = x (j+1))
    (hv : D.Free v 0 T) (hc : ContinuousWithinAt v (Icc 0 T) s.stop)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hb : ∀ j t, t ∈ s.cell j → ‖w j t - v t‖ ≤ δ j) :
    ∃ (g : SpaceTime d → ℝ) (u : D.Path), InteriorControl ω₀ 0 L g ∧
      D.LerayHopf (x 0) (scalarForce e g) u 0 T ∧
      (∀ t, s.stop ≤ t → u t = v t) ∧
      (∀ j, EqOn u (w j) (Icc (s.time j) (s.time (j+1)))) ∧
      (∀ j t, t ∈ Ioo (s.time j) (s.time (j+1)) → ∀ y, ζ j (t,y) = g (t,y)) := by
  obtain ⟨g,hg,he,hz⟩ := s.control_series hK hζ hd
  have ht : s.stop ≤ T := s.fits.le.trans hT
  have hf : Continuous (scalarForce e g) := hg.1.continuous.smul continuous_const
  have h := s.leray_follow hf (F := fun j => scalarForce e (ζ j))
    (fun j t ht y => by simp only [scalarForce,he j t ht y]) hp hj
    (hc.mono (Icc_subset_Icc le_rfl ht)) hδ hb
  have ht' := hv.restart_strong ⟨s.stop_pos.le,ht⟩ hc
  exact ⟨g,s.follow w v,⟨hg.1,hg.2.1,hg.2.2.trans (prod_mono Subset.rfl hω₀)⟩,
    s.leray_tail hf h ht ht' (fun t ht y => by simp [scalarForce,hz t ht.1.le]),
    fun _ => s.follow_after w v,s.follow_closed v (fun j => (hj j).trans (hp (j+1)).initial.symm),
    he⟩

end NavierStokes.Iteration.Schedule
