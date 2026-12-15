module

public import NavierStokes.Energy.AubinLions

/-!
# From a uniform estimate on stage derivatives to a common time modulus
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace NavierStokes.Energy.Galerkin

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {j : V → H} (r : Frame j)

theorem Frame.mass_pair (n : ℕ) (z : V) (x : r.space n) :
    ⟪j z, j (r.J n x)⟫ = ⟪r.data n (j z), x⟫ := by
  have h := r.orth n (j z) x
  rw [inner_sub_left, sub_eq_zero] at h
  rw [r.image]
  exact h

theorem Frame.time_modulus {a b C : ℝ} (hab : a ≤ b) {u : ∀ n, ℝ → r.space n}
    (hac : ∀ n, AbsolutelyContinuousOnInterval (u n) a b)
    (hm : ∀ n, MemLp (fun t => r.J n (u n t)) 2 (timeMeasure a b))
    (hc : ∀ n, lpNorm (fun t => r.J n (u n t)) 2 (timeMeasure a b) ≤ C)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∀ᵐ t, t ∈ Icc a b →
      ∀ z : r.space n, ‖r.J n z‖ ≤ 1 →
        |deriv (fun s => ⟪z, u n s⟫) t| ≤ K + ε * ‖r.J n (u n t)‖ ^ 2) :
    PairingEquicontinuous j (fun n t => j (r.J n (u n t))) a b := by
  have hμ : timeMeasure a b = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [hμ] at hm hc
  intro ε hε
  obtain ⟨η, hη, hmod⟩ := small_modulus (C := C ^ 2) hε
  obtain ⟨K, hK, hk⟩ := hd η hη
  obtain ⟨δ, hδ, hbound⟩ := hmod K hK
  refine ⟨δ, hδ, fun n s t hs ht hst z hz => ?_⟩
  rw [r.mass_pair, r.mass_pair]
  have hC := pow_le_pow_left₀ lpNorm_nonneg (hc n) 2
  rw [lpNorm_two_sq hab (hm n)] at hC
  refine lt_of_le_of_lt (abs_change_le (p := fun s => ⟪r.data n (j z), u n s⟫)
    hη (pairing_ac (hac n) _) (interval_norm_sq hab (hm n)) (fun _ => sq_nonneg _)
    hC ?_ hs ht) (hbound _ hst)
  filter_upwards [hk n] with x hx hmem
  exact hx hmem _ ((r.norm n z).trans hz)

end NavierStokes.Energy.Galerkin
