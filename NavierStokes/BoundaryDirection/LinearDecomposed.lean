module

public import NavierStokes.Remainder.BodyJet
public import NavierStokes.BoundaryLocal.Step
public import NavierStokes.Linear.SmoothingControl
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear control with the zero-wall remainder retained

We keep the decomposition of the state before applying interior regularity
to the remainder. This strengthens the conclusion of `smooth_local`.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)}

set_option maxHeartbeats 650000 in
theorem smooth_decomposed (G : Background d) (hd : d = 2 ∨ d = 3) (hΓ : D.IsPatch Γ) (p q : ℝ) :
    ∃ K : Set (Point d), IsCompact K ∧ K ⊆ Γ ∧
    ∃ (c C : ℝ) (N : ℕ → ℕ), c ∈ Ioc 0 (1/12) ∧ 1 ≤ C ∧
      ∀ a h, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 → ∀ x : D.VGraph, ∀ r, ‖x‖ ≤ r →
      ∀ σ : ℝ, 0 < σ → σ ≤ c*h → ∃ u e g,
        ∃ H : Step D G K a h σ x u e g (Real.exp (C*(h^4)⁻¹) * r) N, ∃ v : ℝ → D.VGraph,
          u = Remainder.totalJet D ⟨g,H.smooth⟩ v := by
  have : NeZero d := ⟨by rcases hd with rfl|rfl <;> decide⟩
  obtain ⟨E⟩ := hΓ.enlarge
  obtain ⟨K,_,hK,c,C,hc,hC,hsolve⟩ := smooth_interior G hd E.control p q
  obtain ⟨A,_,ha⟩ := forward_bound G E.G p q
  obtain ⟨B,_,hb⟩ := forward_bound G D p q
  obtain ⟨M,_,hm⟩ := exists_drift_bound p q (G.backward_smooth D).continuous
  obtain ⟨N,hn⟩ := wall_powers E G hd p q
  let J := max 1 (max (stateCost E A B) (tailCost A B M))
  obtain ⟨L,hL,hle⟩ := absorb_cost C J
  refine ⟨closure E.patch,E.patch_compact,E.patch_sub,c,L,N,hc,hL,?_⟩
  intro a h hp hq hh x r hr σ hσ hs
  have hh' := hh.2
  have hs' : σ ≤ h/12 := hs.trans (by nlinarith [hc.2,hh.1])
  have hs'' : σ ≤ 1/12 := by linarith
  obtain ⟨F,w,e,H⟩ := hsolve a h hp hq hh (E.extendV x) σ hσ hs
  rw [E.extendV.norm_map] at H
  let R := Real.exp (C*(h^4)⁻¹) * ‖x‖
  let S := Real.exp (L*(h^4)⁻¹) * r
  have hx : ‖x‖ ≤ R := le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp (mul_nonneg (zero_le_one.trans hC) (by positivity)))
  have hR := (norm_nonneg _).trans hx
  have hcost (Z : ℝ) (hz : Z ≤ J) : Z * R ≤ S :=
    (mul_le_mul_of_nonneg_right hz hR).trans ((hle h hh _ (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le))
  have hRS : R ≤ S := by simpa only [one_mul] using hcost 1 (le_max_left _ _)
  have hsK := hcost (stateCost E A B) ((le_max_left _ _).trans (le_max_right _ _))
  have htK := hcost (tailCost A B M) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨v,s,Hv⟩ := corrected E H hx hσ hs' hh' (ha.restrict hp hq) (hb.restrict hp hq)
    (hm.restrict hp hq)
  obtain ⟨g,hg⟩ := wall_exists E hσ hs' (H.orders hd) (fun t _ => E.G.VEmbed_mem (w t))
  refine ⟨total E a h σ w v,totalRate E a h σ w e s,g,
    ⟨total_initial E hσ hs' Hv.solve.strong.initial,(total_strong E H Hv hσ hs' hh').mono ?_,
    total_div E _ _ _ _ _,total_momentum E H Hv hK,hg.smooth,hg.compact,hg.support,hg.wall,
    hg.total_trace E v,hg.flux E,?_,?_⟩,v,?_⟩
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hsK (by positivity)
  · intro l t y hy
    exact (hn H hg hp hq hσ hs'' hs' l t y hy).trans
      (mul_le_mul_of_nonneg_right hRS (by positivity))
  · intro t ht
    rw [total_tail E hσ hs' ht.1]
    exact ⟨D.VEmbed_mem _,(Hv.tail t ht).trans
      (mul_le_mul_of_nonneg_right htK (Real.sqrt_nonneg _))⟩

  funext t
  apply D.H1Embed_injective
  rw [total_value]
  change _ = (Remainder.totalJet D _ v t).val.fst
  rw [Remainder.totalJet_fst]
  exact congrArg (· + D.VEmbed (v t)) (Lp.ext ((hg.bulk t).symm.trans
    (Pressure.bodySlice_ae D hg.smooth.continuous t).symm))

end NavierStokes.Linear.Boundary
