module

public import NavierStokes.Strong.Restart

/-! # Uniform time of existence and stability for physical data -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong


variable {n : ℕ} {D : Domain n} {r : ℝ}
set_option maxHeartbeats 600000

/-- A single time threshold works for all initial velocities and loads in the
closed ball, all initial times, and all shorter intervals. -/
theorem short_solver (D : Domain n) (hd : n = 2 ∨ n = 3) (hr : 0 ≤ r) :
    ∃ N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity,
      Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N ∧ Realizes D hd N ∧ Advects D N ∧
      ∃ T : ℝ, 0 < T ∧ ∀ {a b : ℝ} (hab : a ≤ b), b-a < T →
        ∃ R : Response (linearFlow (V := D.VGraph) (H := D.Velocity) D.VEmbed_isCompactOperator D.VEmbed_injective hab) N,
          Nonempty (Solver R r) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨N,h,hn,ha⟩ := (stokesH2 D).physical_exists hd
  exact ⟨N,h,hn,ha,h.local_solver D.VEmbed_isCompactOperator D.VEmbed_injective hr⟩

/-- Stability for arbitrary prescribed free weak trajectories, in the full
velocity graph norm, including both endpoints. -/
theorem free_stability (D : Domain n) (hd : n = 2 ∨ n = 3) (hr : 0 ≤ r) :
    ∃ T : ℝ, 0 < T ∧ ∀ {a b : ℝ}, a ≤ b → b-a < T →
      ∀ {u v : D.Path} {x y : D.VGraph}, D.Free u a b → D.Free v a b →
        D.VEmbed x = u a → D.VEmbed y = v a → ‖x‖ ≤ r → ‖y‖ ≤ r →
        ∃ w z : ℝ → D.VGraph, ContinuousOn w (Icc a b) ∧ ContinuousOn z (Icc a b) ∧
          EqOn u (D.VEmbed ∘ w) (Icc a b) ∧ EqOn v (D.VEmbed ∘ z) (Icc a b) ∧
          ∀ t ∈ Icc a b, ‖w t-z t‖ ≤ 4 * ‖x-y‖ := by
  obtain ⟨N,_,hn,_,T,hT,ht⟩ := short_solver D hd hr
  refine ⟨T,hT,fun {a b} hab hlen {u v x y} hu hv hx hy hxr hyr => ?_⟩
  obtain ⟨R,⟨S⟩⟩ := ht hab hlen
  have h := S.free_solution hxr
  have k := S.free_solution hyr
  refine ⟨_,_,h.continuous,k.continuous,h.eq_free hn hu hx,k.eq_free hn hv hy,fun t _ => ?_⟩
  have hz (p : D.VGraph) : ‖((p,0) : Data D.VGraph D.Velocity a b)‖ = ‖p‖ := by
    simp [Prod.norm_def]
  simpa only [Prod.mk_sub_mk,sub_zero,hz] using
    S.velocity_stability ((hz x).trans_le hxr) ((hz y).trans_le hyr) t

end NavierStokes.Strong
