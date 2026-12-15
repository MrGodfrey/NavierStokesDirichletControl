module

public import NavierStokes.Iteration.NormalLimit

/-!
# Normal tracking by countably many controlled slabs

Only the sum of the squared gradient integrals on the separate slabs
is used in addition to convergence of the velocity to its reference.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

namespace NavierStokes.Iteration.Schedule

variable {L : ℝ} {p C : ℕ → ℝ} (s : Schedule L p C)
  {d : ℕ} [NeZero d] {D : Domain d} {T : ℝ} {Γ : Set (Point d)}
  {w : ℕ → D.Path} {v : D.Path} {x : ℕ → D.Velocity}
  {c : ℝ → D.Wall ℝ} {g : ℕ → ℝ → D.Wall ℝ} {δ : ℕ → ℝ}

omit [NeZero d] in
theorem follow_gradient
    (hp : ∀ j, D.NormalControlled Γ (x j) (g j) (w j) (s.time j) (s.time (j+1)))
    (hs : Summable (fun j => ∫ t in s.cell j, ‖grad (w j) t‖^2)) (v : D.Path) :
    Integrable (fun t => ‖grad (s.follow w v) t‖^2) (timeMeasure 0 s.stop) := by
  have he (j) : EqOn (fun t => ‖grad (s.follow w v) t‖^2)
      (fun t => ‖grad (w j) t‖^2) (s.cell j) := by
    intro t ht
    have ht' : s.follow w v t = w j t := by
      rw [follow,Pi.add_apply,s.paste_cell _ j ht,Pi.sub_apply,sub_add_cancel]
    exact congrArg (fun x : D.Velocity => ‖grad (D := D) (fun _ => x) 0‖^2) ht'
  have hi (j) : IntegrableOn (fun t => ‖grad (w j) t‖^2) (s.cell j) := by
    obtain ⟨_,hg⟩ := (hp j).spatial
    have H := (time_grad hg).2.1
    exact (integrableOn_Ioc_iff_integrableOn_Ioo (f := fun t => ‖grad (w j) t‖^2)).mpr
      ((memLp_two_iff_integrable_sq_norm H.aestronglyMeasurable).mp H)
  apply (integrableOn_Ioc_iff_integrableOn_Ioo (f := fun t => ‖grad (s.follow w v) t‖^2)).mp
  refine s.integrable_cells (fun j => (hi j).congr_fun (he j).symm (s.cell_measurable j)) ?_
  apply hs.congr
  intro j
  apply setIntegral_congr_fun (s.cell_measurable j)
  intro t ht
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (he j ht).symm

theorem normal_follow
    (hp : ∀ j, D.NormalControlled Γ (x j) (g j) (w j) (s.time j) (s.time (j+1)))
    (hj : ∀ j, w j (s.time (j+1)) = x (j+1))
    (he : ∀ j, g j =ᵐ[timeMeasure (s.time j) (s.time (j+1))] c)
    (hv : ContinuousWithinAt v (Icc 0 s.stop) s.stop) (hd : Tendsto δ atTop (𝓝 0))
    (hb : ∀ j t, t ∈ s.cell j → ‖w j t - v t‖ ≤ δ j)
    (hs : Summable (fun j => ∫ t in s.cell j, ‖grad (w j) t‖^2)) :
    D.NormalControlled Γ (x 0) c (s.follow w v) 0 s.stop := by
  have hinit : s.follow w v 0 = x 0 := by
    rw [s.follow_initial]
    simpa only [time_zero] using (hp 0).initial
  rw [← hinit]
  apply s.exhaust.normal_limit _ (s.follow_terminal hv hd hb) (s.follow_gradient hp hs v)
  apply s.exhaust.finite_normal
  intro j
  have h := s.follow_closed v (w := w) (fun i => (hj i).trans (hp (i+1)).initial.symm) j
  have hle := (s.time_strictMono (Nat.lt_succ_self j)).le
  have H := (hp j).congr_path hle h.symm (he j)
  rw [← H.initial] at H
  exact H

omit [NeZero d] in
theorem normal_tail {y : D.Velocity}
    (hp : D.NormalControlled Γ y c (s.follow w v) 0 s.stop)
    (ht : s.stop < T) (hv : D.Free v s.stop T) (hz : ∀ t, s.stop ≤ t → c t = 0) :
    D.NormalControlled Γ y c (s.follow w v) 0 T := by
  have he : EqOn v (s.follow w v) (Icc s.stop T) :=
    fun _ h => (s.follow_after w v h.1).symm
  have h0 : (0 : ℝ → D.Wall ℝ) =ᵐ[timeMeasure s.stop T] c :=
    ae_restrict_of_forall_mem measurableSet_Ioo (fun t h => (hz t h.1.le).symm)
  have H := (hv.asNormal Γ ht).congr_path ht.le he h0
  simpa only [Exhaust.join_self] using hp.join H s.stop_pos.le ht.le rfl

end NavierStokes.Iteration.Schedule
