module

public import NavierStokes.Potential.MotionLie

/-! # Stationary tails of the return trajectory and the transported field -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Interval

noncomputable section

namespace NavierStokes.Domain.ReturnMotion

variable {d : ℕ} {D : Domain d} {B C K : Set (Point d)}
  {M : D.ReturnMotion B C K} {w₀ w : Point d → Point d}
  (P : M.Material w₀ w) {a t : ℝ}

private theorem stationary_on {g : ℝ → Point d}
    (h : ∀ s ∈ uIcc a t, HasDerivAt g 0 s) : g t = g a := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g)
    (f' := fun _ => 0) h intervalIntegrable_const
  simpa only [intervalIntegral.integral_zero,eq_comm,sub_eq_zero] using he

theorem tail (M : D.ReturnMotion B C K) (h : ∀ s ∈ uIcc a t, s ∉ Ioo (0:ℝ) 1) :
    EqOn (M.X t) (M.X a) (closure D.carrier) := by
  intro x hx
  apply stationary_on (g := fun s => M.X s x)
  intro s hs
  have hd := M.flow.deriv x hx s
  rwa [image_eq_zero_of_notMem_tsupport (fun h' => h s hs (M.support h')),Pi.zero_apply] at hd

namespace Material

theorem field_tail (h : ∀ s ∈ uIcc a t, s ∉ Ioo (0:ℝ) 1)
    (ha : EqOn (M.X a) id (closure D.carrier)) :
    EqOn (P.field t) (P.F a) (closure D.carrier) := by
  apply (M.push_stationary P.F ((M.tail h).trans ha)).trans
  intro x _
  apply stationary_on (g := fun s => P.F s x)
  intro s hs
  have hz : P.S s x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := Function.uncurry P.S) (x := (s,x))
      (fun h' => h s hs (M.windows_inside (P.source_support h')).1)
  rw [← hz]
  exact P.derivative s x

theorem field_before (ht : t ≤ 0) : EqOn (P.field t) w₀ (closure D.carrier) := by
  suffices h : EqOn (P.field t) (P.F 0) (closure D.carrier) by
    rwa [P.initial.self_of_nhds] at h
  apply P.field_tail _ (fun _ hx => M.flow.initial _ hx)
  rw [uIcc_of_ge ht]
  exact fun _ hs hi => hi.1.not_ge hs.2

theorem field_after (ht : 1 ≤ t) : EqOn (P.field t) (w₀-w) (closure D.carrier) := by
  suffices h : EqOn (P.field t) (P.F 1) (closure D.carrier) by
    rwa [P.final.self_of_nhds] at h
  apply P.field_tail _ M.returns
  rw [uIcc_of_le ht]
  exact fun _ hs hi => hi.2.not_ge hs.1

theorem initial_near (ht : t ≤ 0) : ∀ᶠ s in 𝓝 t, EqOn (P.field s) w₀ (closure D.carrier) := by
  rcases ht.eq_or_lt with rfl|h
  · exact P.field_initial
  exact (eventually_lt_nhds h).mono fun _ hs => P.field_before hs.le

theorem final_near (ht : 1 ≤ t) :
    ∀ᶠ s in 𝓝 t, EqOn (P.field s) (w₀-w) (closure D.carrier) := by
  rcases ht.eq_or_lt with rfl|h
  · exact P.field_final
  exact (eventually_gt_nhds h).mono fun _ hs => P.field_after hs.le

end Material

end NavierStokes.Domain.ReturnMotion
