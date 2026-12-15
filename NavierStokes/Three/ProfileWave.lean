module

public import NavierStokes.Three.ProfilePull
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Estimates for a compact vertical wave -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Linear Linear.Smoothing Stress Stress.Smooth Stress.Line

variable {D : Domain 3} {Q : Set (Point 3)} {I J : Set ℝ}
  {a h N B M : ℝ} {k m : ℕ} {χ : Smooth ℝ}


variable {W : Wave D I Q 2} {δ : ℝ}

theorem CompactBounds.increase (hw : CompactBounds k B δ W) (h : B ≤ M) (hδ : 0 < δ) :
    CompactBounds k M δ W := by
  refine ⟨hw.spatial,fun j hj => (hw.input j hj).mono ?_,
    fun t x => (hw.slow t x).mono h,fun t x => (hw.velocity t x).mono h,
    hw.gradient.mono ?_,fun t x => (hw.heat t x).mono ?_,
    fun j hj => (hw.fullA j hj).mono ?_⟩ <;>
    exact mul_le_mul_of_nonneg_right h (by positivity)

private def coordCost (C : Fin 3 → ℝ) :=
  ∑ i, ‖ContinuousLinearMap.toSpanSingleton ℝ (axis (d := 3) i)‖ * C i

private theorem coordCost_nonneg {C : Fin 3 → ℝ} (hC : ∀ i, 0 ≤ C i) : 0 ≤ coordCost C :=
  Finset.sum_nonneg fun i _ => mul_nonneg
    (norm_nonneg (ContinuousLinearMap.toSpanSingleton ℝ (axis i))) (hC i)

variable {p : ℝ → Fin 3 → Proto}

private theorem assemble_full (hp : ∀ i, Profile 0 (fun N => p N i))
    (hχ : HasCompactSupport χ.val) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ k, ∀ N : ℝ, 1 ≤ N → ∀ a h : ℝ, h ∈ Ioc 0 1 →
      Full j (fun z => χ.val z.1 • assemble (p N) (a+h*z.1) z.2) (C*N^j) := by
  choose C hC hc using fun i => (hp i).pull_full hχ k
  refine ⟨coordCost C,coordCost_nonneg hC,?_⟩
  intro j hj N hn a h hh z
  let g := fun i => pull a h χ (p N i)
  have he (y : SpaceTime 3) : χ.val y.1 • assemble (p N) (a+h*y.1) y.2 =
      ∑ i, (g i).val y • axis i := (sum_axis _).symm
  have hb := synth_jet axis (f := fun i => (g i).val) he
    (fun i => regular _) (fun i => hc i j hj N hn a h hh z)
  simp_rw [← mul_assoc,← Finset.sum_mul] at hb
  exact hb

private theorem assemble_time (hp : ∀ i, Profile 0 (fun N => p N i))
    (hχ : HasCompactSupport χ.val) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a h : ℝ, h ∈ Ioc 0 1 → ∀ t x,
      JetBound k (fun s => χ.val s • assemble (p N) (a+h*s) x) t C := by
  choose C hC hc using fun i => (hp i).pull_time hχ k
  refine ⟨coordCost C,coordCost_nonneg hC,?_⟩
  intro N hn a h hh t x
  let g := fun i => pull a h χ (p N i)
  have he (s : ℝ) : χ.val s • assemble (p N) (a+h*s) x =
      ∑ i, (g i).val (s,x) • axis i := (sum_axis _).symm
  have hb := synth_jet axis (f := fun i s => (g i).val (s,x)) he
    (fun i => (regular _).comp (contDiff_id.prodMk contDiff_const))
    (fun i => hc i N hn a h hh t x)
  simp only [pow_zero,mul_one] at hb
  exact hb

private theorem assemble_support {f : Fin 3 → Proto} (hf : ∀ i, Inside (I ×ˢ Q) (f i)) :
    tsupport (Function.uncurry (assemble f)) ⊆ I ×ˢ Q :=
  (Rotation.vectorInside hf).2

theorem wave_cost {U : ℝ → Wave D I Q 2}
    (hp : ∀ i, Profile 0 (fun N => p N i))
    (hA : ∀ N, (U N).A = assemble (p N)) (hH : Profile 0 (fun N => (U N).H))
    (hs : ∀ N i, Inside (I ×ˢ Q) (p N i)) (hχ : HasCompactSupport χ.val) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a h : ℝ, h ∈ Ioc 0 1 →
      ∀ hr : Retimes I J a h χ, CompactBounds k C N⁻¹ (hr.wave (U N)) := by
  obtain ⟨A,hA₀,ha⟩ := assemble_full hp hχ (k+1)
  obtain ⟨T,hT,ht⟩ := assemble_time hp hχ k
  obtain ⟨F,hF,hf⟩ := hH.pull_full hχ k
  obtain ⟨V,hV,hv⟩ := hH.pull_time hχ k
  obtain ⟨R,hR,hr⟩ := hH.pull_heat hχ k
  let C := A+T+F+V+R
  refine ⟨C,by unfold C; positivity,?_⟩
  intro N hn a h hh H
  have hn' := zero_le_one.trans hn
  have le {x : ℝ} (hx : x ≤ C) (j : ℕ) : x*N^j ≤ C*(N⁻¹)⁻¹^j := by
    rw [inv_inv]
    exact mul_le_mul_of_nonneg_right hx (pow_nonneg hn' _)
  have e : (H.wave (U N)).A = assemble (fun i => pull a h χ (p N i)) := by
    funext t x
    change χ.val t • (U N).A _ _ = _
    rw [hA N]
    rfl
  have hfull (j : ℕ) (hj : j ≤ k+1) :
      Full j (H.wave (U N)).A.uncurry (C*(N⁻¹)⁻¹^j) := by
    change Full j (fun z => χ.val z.1 • (U N).A (a+h*z.1) z.2) _
    rw [hA N]
    exact (ha j hj N hn a h hh).mono (le (by unfold C; linarith) _)
  refine ⟨?_,fun j hj => (hf j hj N hn a h hh).mono (le (by unfold C; linarith) _),
    ?_,?_,?_,fun t x => (hr N hn a h hh t x).mono (le (by unfold C; linarith) _),
    fun j hj => hfull j (Nat.le_succ_of_le hj)⟩
  · rw [e]
    exact assemble_support fun i => H.inside (hs N i)
  · intro t x
    exact (hv N hn a h hh t x).mono (by rw [pow_zero,mul_one]; unfold C; linarith)
  · intro t x
    change JetBound k (fun s => χ.val s • (U N).A (a+h*s) x) t _
    rw [hA N]
    exact (ht N hn a h hh t x).mono (by unfold C; linarith)
  · simpa only [pow_one] using hfull 1 (by omega)

end NavierStokes.Three
