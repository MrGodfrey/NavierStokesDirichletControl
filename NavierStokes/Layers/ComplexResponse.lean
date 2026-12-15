module

public import NavierStokes.Layers.ComplexAssemble
import Mathlib.Tactic.Module

/-! # The full linear boundary layer of §12.5 with uniform physical estimates -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} [NeZero d]

/-- The derivative is taken in the physical space variable, before evaluating at `x`. -/
def ComplexResponse.LeadingC1 {D : Domain d} {T : D.TubeWidth} {a b δ C κ : ℝ}
    {ι J : Type} [Fintype ι] [Fintype J] {n : ι → ℕ} {u : ι → ℂ}
    {A : ι → ℝ → Point d → Point d} {c : FourierSum d J}
    (R : ComplexResponse T a b n u A c δ C κ) : Prop :=
  ∀ t ∈ Icc a b, ∀ x ∈ D.carrier,
    ‖fderiv ℝ (fun y => R.R t y - δ • ∑ i, wave (n i) (-(u i) / root (n i)) (t / δ^2) •
      T.repair (D.surfaceDiv (A i t)) y) x‖ ≤ C * δ^2

theorem complex_response_c1 {D : Domain d} (T : D.TubeWidth) {a b : ℝ} (_hab : a < b)
    {ι J : Type} [Fintype ι] [Fintype J] (n : ι → ℕ) (u : ι → ℂ)
    (A : ι → ℝ → Point d → Point d) (hn : ∀ i, 0 < n i)
    (hs : ∀ i, ContDiff ℝ ∞ (Function.uncurry (A i)))
    (ht : ∀ i t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,A i t x⟫ = 0)
    (c : FourierSum d J)
    (hc : ∀ j t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,c.F j t x⟫ = 0) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ R : ComplexResponse T a b n u A c δ C κ, R.LeadingC1 := by
  let Z := {t | t ∈ Icc a b ∧ (∀ i, A i t = 0) ∧ ∀ j, c.F j t = 0}
  have hZ : Z ⊆ Icc a b := fun _ h => h.1
  choose L R V hL hV hR hEq using fun i => T.complex_patch hZ (hs i) (ht i)
    (fun _ h => h.2.1 i) (hn i) (u i)
  have hVent (j : J) := T.patch_vent (I := Icc a b) (Z := Z) isCompact_Icc (c.smooth j)
    (hc j) (fun _ h => h.2.2 j) (c.trig j)
  have hW (j : J) := T.second_balanced (I := Icc a b) isCompact_Icc (c.smooth j)
    (hc j) (c.trig j).vent_mem
  let U := (∑ i, L i) + ∑ j, (fun δ : ℝ => δ^2 • T.moving (c.F j) (vent (c.g j)) δ)
  let B := ∑ i, R i
  have hu : T.Balanced (Icc a b) U := (Balanced.sum hL).add (Balanced.sum hW)
  have hp := (Patch.sum hR).add (Patch.sum hVent)
  rw [Finset.sum_const_zero,add_zero] at hp
  have hwall (δ t) (hti : t ∈ Icc a b) (x) (hx : x ∈ frontier D.carrier) :
      complexSum n u A t (t/δ^2) x + B δ t x + δ^2 • c.eval t (t/δ^2) x + U δ t x = 0 := by
    have he := hp.wall δ t hti x hx
    change U δ t x + B δ t x = _ at he
    simp only [Pi.add_apply,Finset.sum_apply,neg_smul,Finset.sum_neg_distrib,
      mul_smul,← Finset.smul_sum] at he
    rw [show U δ t x = _ from eq_sub_of_add_eq he]
    unfold complexSum FourierSum.eval
    abel
  obtain ⟨M,hM,hm⟩ := hp.outer.small
  obtain ⟨N,hN,hv⟩ := (Outer.sum hV).small
  have hs' := hu.toOrdered.estimates hu.heat
  obtain ⟨p,he,hno,hm',h₁,h₂⟩ := (hs'.and (hu.toOrdered.normal.eventually.and ((rates_large (max M N)).and
    ((rates_large 1).and rates_pos)))).exists
  refine ⟨p.1,p.2,zero_lt_one.trans_le h₁,h₂,fun δ hδ h1 => ?_⟩
  obtain ⟨H,hH⟩ := hp.outer.data δ
  change H.R = B δ at hH
  refine ⟨⟨U δ,H.R,H.P,hu.smooth _,H.field,H.pressure,?_,?_,H.grad,?_,
    fun t _ x hx => hp.div _ hδ _ _ hx,H.sol,?_,?_,hu.off δ,?_,?_,?_,?_⟩,?_⟩
  · intro t hti ha hb x hx
    rw [hH]
    exact hp.zero δ t ⟨hti,ha,hb⟩ x hx
  · intro t hti x hx
    rw [hH]
    exact hwall δ t hti x hx
  · intro t hti x hx
    exact laplace_of_gradient (flow_slice H.field t) (flow_slice H.pressure t)
      (H.grad t hti) (H.sol t hti) hx
  · intro t hti x hx
    rw [hH]
    exact (hm δ hδ h1 t hti x hx).trans (mul_le_mul_of_nonneg_right
      ((le_max_left M N).trans hm') hδ.le)
  · intro t hti x hx
    have h : B δ t x = δ • ∑ i, wave (n i) (-(u i) / root (n i)) (t/δ^2) •
        T.repair (D.surfaceDiv (A i t)) x + δ • (∑ i, V i) δ t x := by
      unfold B
      simp only [Finset.sum_apply, fun i => hEq i δ t hti x hx, Finset.sum_add_distrib,
        ← Finset.smul_sum]
    rw [hH,h,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hδ.le]
    have hw : ‖(∑ i,V i) δ t x‖ ≤ N * δ :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hv δ hδ h1 t hti x hx)
    exact (mul_le_mul_of_nonneg_left hw hδ.le).trans <| by
      rw [mul_left_comm,← pow_two]
      exact mul_le_mul_of_nonneg_right ((le_max_right M N).trans hm') (sq_nonneg _)
  · intro t ht x hx
    have hp' : 0 ≤ p.1 := zero_le_one.trans h₁
    by_cases hs : x ∈ T.core
    · let s : T.Sample (Icc a b) := ⟨δ,t,x,hδ,h1,ht,hx,hs⟩
      have h := (hno s).trans (s.envelope_le hp' h₂)
      rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr s.pos.le),Real.norm_eq_abs,
        inv_mul_le_iff₀ s.pos] at h
      exact h
    · rw [hu.off δ t x hs,inner_zero_right,abs_zero]
      exact mul_nonneg hδ.le (mul_nonneg hp' (Real.exp_pos _).le)
  · exact fun t ht x hx => (he δ hδ h1 t ht x hx).1
  · exact fun t ht x hx => (he δ hδ h1 t ht x hx).2.1
  · exact fun t ht m h Y hY hB hN x hx => (he δ hδ h1 t ht x hx).2.2 m h Y hY hB hN

  · intro t hti x hx
    let F := fun y => H.R t y - δ • ∑ i, wave (n i) (-(u i) / root (n i)) (t / δ^2) •
      T.repair (D.surfaceDiv (A i t)) y
    have hF : F =ᶠ[𝓝 x] δ • ((∑ i,V i) δ t) := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      unfold F
      rw [hH]
      unfold B
      simp only [Finset.sum_apply,fun i => hEq i δ t hti y hy,Finset.sum_add_distrib,
        ← Finset.smul_sum,add_sub_cancel_left,Pi.smul_apply]
    change ‖fderiv ℝ F x‖ ≤ _
    rw [hF.fderiv_eq,fderiv_const_smul_field,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hδ.le]
    have hw : ‖fderiv ℝ ((∑ i,V i) δ t) x‖ ≤ N * δ :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hv δ hδ h1 t hti x hx)
    exact (mul_le_mul_of_nonneg_left hw hδ.le).trans <| by
      rw [mul_left_comm,← pow_two]
      exact mul_le_mul_of_nonneg_right ((le_max_right M N).trans hm') (sq_nonneg _)

theorem complex_response {D : Domain d} (T : D.TubeWidth) {a b : ℝ} (_hab : a < b)
    {ι J : Type} [Fintype ι] [Fintype J] (n : ι → ℕ) (u : ι → ℂ)
    (A : ι → ℝ → Point d → Point d) (hn : ∀ i, 0 < n i)
    (hs : ∀ i, ContDiff ℝ ∞ (Function.uncurry (A i)))
    (ht : ∀ i t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,A i t x⟫ = 0)
    (c : FourierSum d J)
    (hc : ∀ j t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,c.F j t x⟫ = 0) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Nonempty (ComplexResponse T a b n u A c δ C κ) := by
  obtain ⟨C,κ,hC,hκ,h⟩ := complex_response_c1 T _hab n u A hn hs ht c hc
  refine ⟨C,κ,hC,hκ,fun δ hδ h1 => ?_⟩
  obtain ⟨R,_⟩ := h δ hδ h1
  exact ⟨R⟩

end NavierStokes.Layers
