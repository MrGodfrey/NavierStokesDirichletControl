module

public import NavierStokes.Iteration.Pieces
public import NavierStokes.Iteration.Smooth

/-!
# Following a reference trajectory after a sequence of short solutions

The sequence approaches the given reference, which can be nonzero and
need not be smooth after the accumulation time.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

namespace NavierStokes.Iteration.Schedule

variable {L : ℝ} {p C : ℕ → ℝ} (s : Schedule L p C)
  {E : Type*} [NormedAddCommGroup E]

def follow (w : ℕ → ℝ → E) (v : ℝ → E) : ℝ → E :=
  s.paste (fun j => w j - v) + v

theorem follow_closed {w : ℕ → ℝ → E} (v : ℝ → E)
    (hj : ∀ j, w j (s.time (j+1)) = w (j+1) (s.time (j+1))) (j : ℕ) :
    EqOn (s.follow w v) (w j) (Icc (s.time j) (s.time (j+1))) := by
  have he : ∀ i, (w i - v) (s.time (i+1)) = (w (i+1) - v) (s.time (i+1)) := by
    intro i
    simp only [Pi.sub_apply,hj i]
  intro t ht
  rw [follow,Pi.add_apply,s.paste_closed (u := fun i => w i - v) he j ht,
    Pi.sub_apply,sub_add_cancel]

theorem follow_after (w : ℕ → ℝ → E) (v : ℝ → E) {t : ℝ} (ht : s.stop ≤ t) :
    s.follow w v t = v t := by
  rw [follow,Pi.add_apply,s.paste_after _ ht,zero_add]

theorem follow_initial (w : ℕ → ℝ → E) (v : ℝ → E) :
    s.follow w v 0 = w 0 0 := by
  rw [follow,Pi.add_apply,s.paste_before _ le_rfl,Pi.sub_apply,sub_add_cancel]

theorem follow_terminal {w : ℕ → ℝ → E} {v : ℝ → E} {δ : ℕ → ℝ}
    (hv : ContinuousWithinAt v (Icc 0 s.stop) s.stop)
    (hd : Tendsto δ atTop (𝓝 0))
    (hb : ∀ j t, t ∈ s.cell j → ‖w j t - v t‖ ≤ δ j) :
    ContinuousWithinAt (s.follow w v) (Icc 0 s.stop) s.stop := by
  suffices h : ContinuousAt (s.paste (fun j => w j - v)) s.stop from
    h.continuousWithinAt.add hv
  rw [Metric.continuousAt_iff',s.paste_after _ le_rfl]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.eventually (gt_mem_nhds hε))
  filter_upwards [Ioi_mem_nhds (s.time_lt N)] with t ht
  rw [dist_zero_right]
  rcases lt_or_ge t s.stop with hl | hl
  · have H : t ∈ ⋃ j, s.cell j := by
      rw [s.iUnion_cell]
      exact ⟨(s.time_nonneg N).trans_lt ht,hl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp H
    have hNj : N ≤ j := le_of_not_gt fun h =>
      (not_lt_of_ge (hj.2.trans (s.time_strictMono.monotone h))) ht
    rw [s.paste_cell _ j hj,Pi.sub_apply]
    exact (hb j t hj).trans_lt (hN _ hNj)
  · rwa [s.paste_after _ hl,norm_zero]

variable {d : ℕ} {D : Domain d} {w : ℕ → D.Path} {v : D.Path} {T : ℝ}
  {f : Force d} {F : ℕ → Force d} {x : ℕ → D.Velocity} {δ : ℕ → ℝ}

theorem leray_follow (hf : Continuous f)
    (he : ∀ j t, t ∈ Ioo (s.time j) (s.time (j+1)) → ∀ y, F j (t,y) = f (t,y))
    (hp : ∀ j, D.LerayHopf (x j) (F j) (w j) (s.time j) (s.time (j+1)))
    (hj : ∀ j, w j (s.time (j+1)) = x (j+1))
    (hv : ContinuousWithinAt v (Icc 0 s.stop) s.stop)
    (hd : Tendsto δ atTop (𝓝 0))
    (hb : ∀ j t, t ∈ s.cell j → ‖w j t - v t‖ ≤ δ j) :
    D.LerayHopf (x 0) f (s.follow w v) 0 s.stop := by
  have hinit : s.follow w v 0 = x 0 := by
    rw [s.follow_initial]
    simpa only [time_zero] using (hp 0).initial
  rw [← hinit]
  apply s.exhaust.leray_pieces hf _ (s.follow_terminal hv hd hb)
  intro j
  have h := s.follow_closed v (w := w) (fun i => (hj i).trans (hp (i+1)).initial.symm) j
  have hle := (s.time_strictMono (Nat.lt_succ_self j)).le
  have H := ((hp j).congr_force (he j)).congr_path hle h.symm
  rw [← H.initial] at H
  exact H

theorem leray_tail {y : D.Velocity} (hf : Continuous f)
    (hp : D.LerayHopf y f (s.follow w v) 0 s.stop)
    (ht : s.stop ≤ T) (hv : D.Free v s.stop T)
    (hz : ∀ t ∈ Ioo s.stop T, ∀ y, f (t,y) = 0) :
    D.LerayHopf y f (s.follow w v) 0 T := by
  have H : D.LerayHopf (v s.stop) f v s.stop T :=
    Domain.LerayHopf.congr_force hv (fun t ht y => (hz t ht y).symm)
  have he : EqOn v (s.follow w v) (Icc s.stop T) :=
    fun _ h => (s.follow_after w v h.1).symm
  simpa only [Exhaust.join_self] using hp.join (H.congr_path ht he) s.stop_pos.le ht rfl hf

end NavierStokes.Iteration.Schedule
