module

public import NavierStokes.Iteration.Interior
public import NavierStokes.Spaces.Variation


/-!
# Applying a one-step gain to physical trajectories

The initial and final errors are in the zero-trace H¹ graph. Intermediate
errors need not have zero trace, so the rule uses the full H¹ norm there.
The factor two accommodates the strict inequality in SmallH1.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

namespace NavierStokes.Iteration

variable {d : ℕ} {D : Domain d} {v : D.Path} {K : Set (Point d)}
  {L T : ℝ} {p C : ℕ → ℝ}

abbrev Equation (D : Domain d) :=
  ℝ → ℝ → D.Velocity → (SpaceTime d → ℝ) → D.Path → Prop

def GainRule (v : D.Path) (K : Set (Point d)) (L : ℝ) (p C : ℕ → ℝ) (R : Equation D) : Prop :=
  ∀ (t h : ℝ) (m : ℕ) (r : ℝ) (z : D.VGraph),
    0 ≤ t → 0 < h → h ≤ 1 → t + h < L → 0 < r → r < 1 →
    gain (C m) h r (1/8) ≤ 1 → ‖z‖ ≤ r →
    ∃ (ζ : SpaceTime d → ℝ) (w : D.Path) (y : D.VGraph),
      R t (t+h) (v t + D.VEmbed z) ζ w ∧
      InteriorControl K t (t+h) ζ ∧
      (∀ k ≤ m, ∀ q : SpaceTime d, q.1 ∈ Ioo t (t+h) →
        ‖iteratedFDeriv ℝ k ζ q‖ ≤ gain (C m) h r (1/8)) ∧
      (∀ q ∈ Ioc t (t+h), D.SmallH1 (w q - v q) (2 * gain (C m) h r (1/8))) ∧
      w (t+h) = v (t+h) + D.VEmbed y ∧ ‖y‖ ≤ gain (C m) h r (1+p m)

def scalarEquation (D : Domain d) (e : Point d) : Equation D :=
  fun a b x ζ w => D.LerayHopf x (scalarForce e ζ) w a b

def wallEquation (D : Domain d) (Γ : Set (Point d)) : Equation D :=
  fun a b x ζ w => ∃ c : ℝ → D.Wall ℝ, D.NormalControlled Γ x c w a b ∧
    ∀ t ∈ Ioo a b, ⇑(c t) =ᵐ[D.surface] fun y => ζ (t,y)

namespace Schedule

variable (s : Schedule L p C) {R : Equation D} {x : D.Velocity}

theorem gain_steps (hr : GainRule v K L p C R)
    (hx : x - v 0 ∈ D.V) (h₀ : D.SmallH1 (x - v 0) (s.r 0)) :
    ∃ (X : ℕ → D.Velocity) (ζ : ℕ → SpaceTime d → ℝ) (w : ℕ → D.Path),
      X 0 = x ∧
      (∀ j, R (s.time j) (s.time (j+1)) (X j) (ζ j) (w j)) ∧
      (∀ j, w j (s.time (j+1)) = X (j+1)) ∧
      (∀ j, InteriorControl K (s.time j) (s.time (j+1)) (ζ j)) ∧
      (∀ j k, k ≤ s.m j → ∀ q : SpaceTime d, q.1 ∈ Ioo (s.time j) (s.time (j+1)) →
        ‖iteratedFDeriv ℝ k (ζ j) q‖ ≤ s.h j) ∧
      (∀ j q, q ∈ s.cell j → D.SmallH1 (w j q - v q) (2 * s.h j)) := by
  let P := fun (j : ℕ) (z : D.VGraph) => ‖z‖ ≤ s.r j
  let A := fun (j : ℕ) (z : D.VGraph) (u : (SpaceTime d → ℝ) × D.Path) (y : D.VGraph) =>
    R (s.time j) (s.time (j+1)) (v (s.time j) + D.VEmbed z) u.1 u.2 ∧
    u.2 (s.time (j+1)) = v (s.time (j+1)) + D.VEmbed y ∧
    InteriorControl K (s.time j) (s.time (j+1)) u.1 ∧
    (∀ k ≤ s.m j, ∀ q : SpaceTime d, q.1 ∈ Ioo (s.time j) (s.time (j+1)) →
      ‖iteratedFDeriv ℝ k u.1 q‖ ≤ s.h j) ∧
    (∀ q ∈ s.cell j, D.SmallH1 (u.2 q - v q) (2 * s.h j))
  have one (j) (z) (hz : P j z) : ∃ u y, A j z u y ∧ P (j+1) y := by
    obtain ⟨ζ,w,y,hR,hζ,hd,hb,he,hy⟩ := hr _ _ _ _ z (s.time_nonneg j)
      (s.length j).1 (s.length j).2 (s.end_lt j) (s.radius j).1 (s.radius j).2
      ((s.small j).trans (s.length j).2) hz
    rw [← s.time_succ] at hR hζ hd hb he
    refine ⟨(ζ,w),y,⟨hR,he,hζ,fun k hk q hq => (hd k hk q hq).trans (s.small j),?_⟩,
      hy.trans (s.improve j)⟩
    intro q hq
    obtain ⟨g,hg,hn⟩ := hb q hq
    exact ⟨g,hg,hn.trans_le (mul_le_mul_of_nonneg_left (s.small j) (by norm_num))⟩
  let a : D.VSpace := ⟨x - v 0,hx⟩
  have ha : P 0 (D.VGraphEquiv a) := ((D.smallH1_iff_VGraph_norm a _).mp h₀).le
  obtain ⟨z,u,hz,_,hA⟩ := chain (P := P) (R := A) one ha
  refine ⟨fun j => v (s.time j) + D.VEmbed (z j),fun j => (u j).1,fun j => (u j).2,?_,
    fun j => (hA j).1,fun j => (hA j).2.1,fun j => (hA j).2.2.1,
    fun j => (hA j).2.2.2.1,fun j => (hA j).2.2.2.2⟩
  change v (s.time 0) + D.VEmbed (z 0) = x
  rw [hz,time_zero]
  change v 0 + (x - v 0) = x
  rw [add_comm,sub_add_cancel]

theorem error_tendsto : Tendsto (fun j => 2 * s.h j) atTop (𝓝 0) := by
  simpa only [mul_zero] using s.finite.tendsto_atTop_zero.const_mul (2 : ℝ)

end Schedule

end NavierStokes.Iteration
