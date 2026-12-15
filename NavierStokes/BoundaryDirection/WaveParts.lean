module

public import NavierStokes.BoundaryDirection.WaveSplit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise bounds for both residuals after summing the interior and wall terms -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection.Blocks

open Domain Linear NormalWave NormalOuter Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {K : Set (Point d)}
    {k l : ℕ} {M B C c δ t : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K} {x : Point d} {a : ι → Tone}
    {R : ℝ → SpaceTime d → Point d} {X : Blocks T k M B U v}

theorem LinearLayer.combined (h : X.LinearLayer a l C c δ R)
    (hk : l+2 ≤ k) (hb : B ≤ 1) (hd : δ ∈ Ioc 0 1) :
    ContDiff ℝ ∞ (X.fastPressure a δ) ∧
    ContDiff ℝ ∞ (X.exteriorOdd a δ + R).uncurry ∧ Anti (X.exteriorOdd a δ + R) ∧
    (∀ θ, Quiet D J ((X.exteriorOdd a δ + R) θ)) ∧
    ∀ θ t, ∀ x ∈ D.carrier,
      let A := max (NormalOuter.linearCost d l (outerBound a M)) C * B
      JetBound l (fun r => (X.exteriorOdd a δ + R) θ (r,x)) t
        (A*(δ*Real.sqrt δ) + A*(Real.sqrt δ)⁻¹*envelope D c δ x) := by
  have ho := (X.outer_data a hk hb hd).1
  have hu : ContDiff ℝ ∞ (X.exteriorOdd a δ).uncurry := ho.linear_smooth δ
  refine ⟨ho.pressure_smooth δ,hu.add h.smooth,(ho.linear_anti δ).add h.anti,?_,?_⟩
  · intro θ t ht x hx
    exact (congrArg₂ (· + ·) (ho.linear_off δ θ t ht x hx) (h.off θ t ht x hx)).trans (zero_add _)
  intro θ t x hx
  have hm := (zero_le_one.trans X.positive).trans (outerBound_ge a M)
  have hB := X.nonneg
  have hδ := hd.1
  have hf : ContDiff ℝ ∞ (fun r => X.exteriorOdd a δ θ (r,x)) :=
    (slice_smooth hu θ).comp (contDiff_id.prodMk contDiff_const)
  have hg : ContDiff ℝ ∞ (fun r => R θ (r,x)) :=
    (slice_smooth h.smooth θ).comp (contDiff_id.prodMk contDiff_const)
  have ht := temporal_jet (slice_smooth hu θ)
    (ho.linear_bound hm hB hδ.le θ (t,x) (subset_closure hx))
  refine (ht.add (h.bound θ t x hx) hf.contDiffAt hg.contDiffAt).mono ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hB)
    (by positivity)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) hB) (by positivity)) (Real.exp_pos _).le)

theorem remainder_bound (T : D.TubeWidth) (a : ι → Tone) (M : ℝ) :
    ∃ H c : ℝ, 0 ≤ H ∧ 0 < c ∧ ∀ {J K k B U} {v : ι → Driver D J K}
      (X : Blocks T k M B U v), 3 ≤ k → B ≤ 1 → ∀ δ ∈ Ioc (0:ℝ) 1,
      ContDiff ℝ ∞ (X.remainder a δ) ∧ Quiet D J (X.remainder a δ) ∧
      ∀ t, ∀ x ∈ D.carrier, ‖X.remainder a δ (t,x)‖ ≤
        H*B^2*δ + H*B^2*δ⁻¹*envelope D c δ x := by
  obtain ⟨C,c,hC,hc,h⟩ := collision_bound T a M
  let H := max (10*(outerBound a M)^2) C
  refine ⟨H,c,hC.trans (le_max_right ..),hc,?_⟩
  intro J K k B U v X hk hb δ hd
  have ho := (X.outer_data a (l:=1) hk hb hd).1
  obtain ⟨hs,hq⟩ := X.collision_regular a hk hb hd
  refine ⟨(run_smooth (ho.higher_smooth δ) δ).add hs,?_,?_⟩
  · intro t ht x hx
    exact (congrArg₂ (· + ·) (ho.higher_off δ (t/δ^2) t ht x hx)
      (hq t ht x hx)).trans (zero_add _)
  intro t x hx
  have hm := (zero_le_one.trans X.positive).trans (outerBound_ge a M)
  have hv := (ho.higher_bound hm ⟨X.nonneg,hb⟩ (Ioc_subset_Icc_self hd)
    (t/δ^2) (t,x) (subset_closure hx)).base
  have hδ := hd.1
  rw [remainder,Pi.add_apply]
  refine (norm_add_le ..).trans ((add_le_add hv (h X hk hb δ hd t x hx)).trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..)
    (sq_nonneg _)) hδ.le) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)) (by positivity)) (Real.exp_pos _).le)

end NavierStokes.BoundaryDirection.Blocks
