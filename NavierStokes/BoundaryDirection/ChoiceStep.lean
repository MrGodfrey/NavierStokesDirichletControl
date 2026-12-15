module

public import NavierStokes.BoundaryDirection.ChoiceInput
public import NavierStokes.BoundaryDirection.TestingNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing all parameters of the one-step estimate

The common spatial support is fixed before the order m. The wave and
linear estimates then determine the number of time derivatives and the
power N. The last choice is one exponential coefficient controlling
the contraction, all control jets and the endpoint error. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Linear.Boundary

open Domain Strong

variable {d : ℕ} {D : Domain d} {G : Background d} {a b t s h δ K R S M : ℝ}
open Iteration Real
open Iteration.Mode (normal)

variable {m n j N : ℕ} {r c δ₀ A B C W ε σ : ℝ}
open BoundaryDirection NormalWave

variable {T : D.TubeWidth} {z : Point d} {Γ J : Set (Point d)} [Fintype (Index D z)]
  {P : Patch T z Γ} {κ : ℕ} {x : D.VGraph} {g : SpaceTime d → Point d}
  {u : ℝ → D.gradientGraph (Point d)} {e : D.Path} {l : ℕ → ℕ}

def WaveSupply (P : Patch T z Γ) (s t : ℝ) : Prop :=
  ∀ k m : ℕ, ∃ n : ℕ, ∀ M : ℝ, 0 ≤ M → ∃ A : ℝ, 1 ≤ A ∧
    ∀ {a h σ B δ ε : ℝ} {g U : SpaceTime d → Point d}, s ≤ a → a+h ≤ t →
      0 < B → B ≤ 1 → δ ∈ Ioc 0 1 →
      ∀ (hσ : 0 < σ) (hs : σ ≤ h/12)
        (H : Family P (BoundaryDirection.Window.shrinking a hσ hs) g n B ε),
      ContDiff ℝ ∞ U → NormalOuter.BoundOn D (Icc (a+σ/2) (a+29*h/32)) n U M →
      ContDiff ℝ ∞ g → tsupport g ⊆ Icc (a+σ) (a+7*h/8) ×ˢ univ →
      (∀ t y, y ∈ frontier D.carrier → g (t,y) ≠ 0 → y ∈ P.inner) →
      OnClosure D m g B →
      Nonempty (WaveStep D (tsupport P.χ) a h σ k m (A*B) δ U g H.error)

private theorem choose_degree (m j : ℕ) (l : ℕ → ℕ) :
    ∃ N : ℕ, j ≤ N ∧ 1 ≤ N ∧ ∀ i ≤ m, l i ≤ N := by
  let F := Finset.range (m+1)
  refine ⟨max (max j 1) (F.sup l),(le_max_left ..).trans (le_max_left ..),
    (le_max_right ..).trans (le_max_left ..),fun i hi => ?_⟩
  exact (Finset.le_sup (f := l) (s := F) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
    (le_max_right ..)

set_option maxHeartbeats 1000000 in
theorem WaveSupply.step [NeZero d] (hP : WaveSupply P s t) (hd : d=2 ∨ d=3)
    (hG : ∀ r ∈ Icc s t, D.SmoothSolenoidal (G.slice r)) (m : ℕ) :
    ∃ p X : ℝ, 0 < p ∧ 1 ≤ X ∧
    ∀ a h r, s ≤ a → a+h ≤ t → h ∈ Ioc 0 1 → r ∈ Ioo 0 1 → gain X h r (1/8) ≤ 1 →
    ∀ x : D.VGraph, ‖x‖ ≤ r →
      Nonempty (NormalStep D G a h x (tsupport P.χ) m (gain X h r (1/8)) (gain X h r (1+p))) := by
  obtain ⟨n,hw⟩ := hP (normal.count m) m
  obtain ⟨M,hM,hm⟩ := compact_jets ((isCompact_Icc (a := s) (b := t)).prod D.compact_closure)
    G.smooth n
  have hb : NormalOuter.BoundOn D (Icc s t) n G.field M := fun r hr y hy =>
    hm (r,y) ⟨hr,hy⟩
  obtain ⟨A,hA,ha⟩ := hw (M+1) (by linarith)
  obtain ⟨J,_,hJ,κ,l,c,W,j,hκ,hc,hW,hl⟩ := P.linear_step G hd s t n
  obtain ⟨C,ε,hC,hε,q,hq⟩ := normal_step_of_trial D G hd s t (normal.count m)
  obtain ⟨N,hj,h₁,hn⟩ := choose_degree m j l
  obtain ⟨X,hX,hx⟩ := wall_budget m N q hc W hA (zero_le_one.trans hC) hε
  refine ⟨normal.p m N,X,normal.p_pos m N,hX,?_⟩
  intro a h r hat hbt hh hr hg x hxr
  let δ := normal.delta m r
  let σ := normal.sigma m N c h r
  let B := normal.amp m N c W h r
  let E := exp (W*(h^4)⁻¹)
  obtain ⟨hδ,hσ,hs,hB,hsmall,hcost,hend⟩ := hx h r hh hr hg
  have hs' : σ ∈ Ioc 0 1 := ⟨hσ.1,hs.trans (by linarith [hh.2])⟩
  have he : 1 ≤ E := Real.one_le_exp (by have := zero_le_one.trans hW; positivity)
  have hle : √r * (E * σ⁻¹^j) ≤ B := by
    unfold B
    rw [wall_amp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ((one_le_inv₀ hs'.1).mpr hs'.2) hj)
      (zero_le_one.trans he)) (sqrt_nonneg _)
  obtain ⟨u,e,g,H,F,⟨L⟩⟩ := hl a h hat hbt hh x r hr.1 hxr σ hσ.1 hσ.2 hs
  let Z := restrict_family F hκ hle
  have hL : E*r*σ⁻¹^j ≤ 1 := by
    have hle' : E*r*σ⁻¹^j ≤ B := by
      unfold B
      rw [wall_amp]
      exact wall_jet_bound hr hs' (zero_le_one.trans he) hj
    exact hle'.trans hB.2
  have hg' : OnClosure D m g B := by
    unfold B
    rw [wall_amp]
    exact step_bound H hr hs' (zero_le_one.trans he) hn
  obtain ⟨Y⟩ := ha hat hbt hB.1 hB.2 hδ hσ.1 hs Z (G.smooth.add L.smooth)
    (step_background L hL hb hat hbt hh.1 hσ.1) H.smooth H.support (step_wall H hJ) hg'
  have hS : E*r*σ⁻¹ ≤ (A*B)^2 := by
    unfold B
    rw [wall_amp]
    exact wall_strong_bound hr.1 hs' he h₁ hA
  have hd' : 0 ≤ A*B := mul_nonneg (zero_le_one.trans hA) hB.1.le
  obtain ⟨Y'⟩ := hq L Y hat hbt hh hσ.1 hd' hδ hsmall hS
    (fun r hr => hG r (Icc_subset_Icc hat hbt hr))
  exact ⟨Y'.mono hcost hend⟩

end NavierStokes.Linear.Boundary
