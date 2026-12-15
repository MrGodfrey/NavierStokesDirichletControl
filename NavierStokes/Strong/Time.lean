module

public import NavierStokes.Strong.Rescale
import Mathlib.Tactic.Linarith

/-! # Positive-time smoothness by varying the speed of the flow -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open scoped ContDiff

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b : ℝ}


variable {N : V →L[ℝ] H →L[ℝ] H} {A : LinearFlow i a b} {R : Response A N} {r T : ℝ}

theorem Solver.free_solution (S : Solver R r) {x : V} (hx : ‖x‖ ≤ r) :
    Solution i N a b x 0 (S.velocity (x,0)) (S.rate (x,0)) (S.elliptic (x,0)) := by
  let z : Data V H a b := (x,0)
  have hz : ‖z‖ ≤ r := max_le hx (by rw [norm_zero]; exact (norm_nonneg _).trans hx)
  have h := S.solution hz
  refine ⟨h.initial,h.continuous,h.rate,h.elliptic,h.primitive,h.adjoint,?_⟩
  filter_upwards [h.equation,Lp.coeFn_zero H 2 (timeMeasure a b)] with t ht ht'
  rw [← ht']
  exact ht

theorem Solver.time_smooth (S : Solver R r) (hi : Function.Injective i)
    {x : V} (hx : ‖x‖ ≤ r) (hb : b < T) {u : ℝ → H}
    (hu : ∀ {q : ℝ}, q < T → ∀ {w : ℝ → V} {d g : ℝ → H},
      Solution i N a q x 0 w d g → EqOn u (fun s => i (w s)) (Icc a q)) :
    ContDiffOn ℝ ∞ (S.velocity (x,0)) (Ioo a b) := by
  have hs := S.free_solution hx
  have he := hu hb hs
  obtain ⟨φ,_,hφ,hh⟩ := S.time_family hx
  intro t ht
  let p := fun s : ℝ => (s-a) / (t-a)
  have hp : ContDiff ℝ ∞ p := (contDiff_id.sub contDiff_const).div_const _
  have hpt : p t = 1 := div_self (sub_pos.mpr ht.1).ne'
  have hp' : Tendsto p (𝓝 t) (𝓝 1) := hpt ▸ hp.continuous.tendsto t
  have hnear : ∀ᶠ c in 𝓝 (1 : ℝ), dilate a c b < T := by
    have hc : Continuous (fun c => dilate a c b) := by unfold dilate; fun_prop
    exact (hc.tendsto 1).eventually (gt_mem_nhds (by simpa))
  let E : Data V H a b →L[ℝ] V :=
    (ContinuousMap.evalCLM ℝ (⟨t,Ioo_subset_Icc_self ht⟩ : Icc a b)).comp A.state
  have hcomp : ContDiffAt ℝ ∞ (fun s => E (φ (p s))) t :=
    E.contDiff.contDiffAt.comp t ((show ContDiffAt ℝ ∞ φ (p t) by rw [hpt]; exact hφ).comp t
      hp.contDiffAt)
  refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [Icc_mem_nhds ht.1 ht.2,hp'.eventually (lt_mem_nhds zero_lt_one),
    hp'.eventually hnear,hp'.eventually hh] with s hm hpos hq hsc
  have hst : dilate a (p s) t = s := by
    have hm' : p s * (t-a) = s-a := div_mul_cancel₀ _ (sub_pos.mpr ht.1).ne'
    unfold dilate
    linarith only [hm']
  have hq' : s ≤ dilate a (p s) b :=
    hst.ge.trans ((dilate_mono a hpos).monotone ht.2.le)
  have he' := hu hq (hsc.solution hpos) (show s ∈ Icc a (dilate a (p s) b) from ⟨hm.1,hq'⟩)
  have hts : dilate a (p s)⁻¹ s = t := by
    simpa only [hst] using dilate_cancel a t hpos
  dsimp only at he'
  rw [hts] at he'
  have heval : A.velocity (φ (p s)) t = E (φ (p s)) :=
    path_apply A.ordered _ (Ioo_subset_Icc_self ht)
  rw [heval] at he'
  exact hi ((he hm).symm.trans he')

end NavierStokes.Strong
