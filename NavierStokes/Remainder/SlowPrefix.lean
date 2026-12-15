module

public import NavierStokes.Remainder.SlowStart
import Mathlib.Tactic.Linarith

/-! # A free prehistory for the correction, in the same evolution equation -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.ApproxSlow.Data

open Strong Remainder Pressure Linear

variable {d : ℕ} [NeZero d] {D : Domain d} {B ω₀ : Set (Point d)} {ε κ L t : ℝ}
    {w₀ w : Point d → Point d} {S : D.ApproxSlow B ω₀ ε κ L w₀ w}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity} {x : D.VGraph}
    (P : S.Data)

omit [NeZero d] in
private theorem advect_value (ha : Advects D N) (hx : D.Represents x.val w₀)
    (v : D.VGraph) {q : D.Velocity} (hq : D.VAdjoint q = x) :
    ⇑(N v q) =ᵐ[D.bulk] fun y => fderiv ℝ w₀ y (D.VEmbed v y) := by
  have h := ha v q
  rw [hq] at h
  filter_upwards [h,ae_all_iff.mpr hx.2.2] with y hy he
  rw [hy]
  conv_rhs => rw [← sum_axis (D.VEmbed v y),map_sum]
  simp only [map_smul,he]

private theorem drift_value (ha : Advects D N) (hx : D.Represents x.val w₀)
    {q : D.Velocity} (hq : D.VAdjoint q = x)
    (he : EqOn (P.G.slice t) w₀ (closure D.carrier))
    (hs : D.SmoothSolenoidal (P.G.slice t))
    (v : D.VGraph) (z : D.Velocity) (hz : D.VAdjoint z = v) :
    P.G.forward D t v = D.VEmbed v - N x z - N v q := by
  have h := ha x z
  rw [hz] at h
  apply Lp.ext
  filter_upwards [P.G.forward_vector hs v,Lp.coeFn_sub (D.VEmbed v - N x z) (N v q),
    Lp.coeFn_sub (D.VEmbed v) (N x z),h,advect_value ha hx v hq,hx.2.1,
    ae_restrict_mem D.isOpen.measurableSet] with y hy h₁ h₂ h₃ h₄ h₅ hm
  have hd : P.G.slice t =ᶠ[𝓝 y] w₀ :=
    mem_of_superset (D.isOpen.mem_nhds hm) fun _ hx => he (subset_closure hx)
  rw [hy,h₁,Pi.sub_apply,h₂,Pi.sub_apply,h₃,h₄,hd.fderiv_eq,hd.eq_of_nhds]
  have h₅' : D.VEmbed x y = w₀ y := h₅
  rw [h₅']

theorem prehistory (ha : Advects D N) (hx : D.Represents x.val w₀)
    (hp : D.Prepared N x) (he : 0 < ε) :
    ∃ a ∈ Ico (-1:ℝ) 0, ∃ y v r g, Evolution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion N (P.G.forward D) a 0 y P.forcing v r g ∧ v 0 = 0 := by
  obtain ⟨Q,hQ,h⟩ := P.start_load hx he
  obtain ⟨s,hs,y,u,r,g,hu,hu₀⟩ := hp.before 0
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp (h.and
    ((lt_mem_nhds hs).and (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))))
  let a := -δ/2
  have ha' : a < 0 := by unfold a; linarith
  have hd (t : ℝ) (ht : t ∈ Icc a 0) : dist t 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonpos ht.2]
    have := ht.1
    unfold a at this
    linarith
  have has := (hnear (y := a) (hd a (left_mem_Icc.mpr ha'.le))).2
  have hu' := (Evolution.of_solution hu).restrict has.1.le ha'.le le_rfl
  let q (t : ℝ) := D.VEmbed x - P.forcing t - Q
  have hq : MemLp q 2 (timeMeasure a 0) :=
    ((memLp_const _).sub (P.forcing_mem a 0)).sub (memLp_const _)
  have hv (t) (ht : t ∈ Ioo a 0) := (hnear (y := t) (hd t (Ioo_subset_Icc_self ht))).1 ht.2.le
  refine ⟨a,⟨has.2.le,ha'⟩,_,_,_,_,subtract_fixed hu'.to_solution hq
    (fun t ht => (hv t ht).1) ?_ ?_,by rw [hu₀,sub_self]⟩
  · intro t ht
    have hn : N x (q t) = Q := by
      apply Lp.ext
      refine (advect_value ha hx x (q := q t) (hv t ht).1).trans (EventuallyEq.trans ?_ hQ.symm)
      filter_upwards [hx.2.1] with y hy
      rw [VEmbed_apply,hy]
    rw [hn]
    rfl
  · intro t ht
    exact P.drift_value ha hx (q := q t) (hv t ht).1 (hv t ht).2.1 (hv t ht).2.2

end NavierStokes.Domain.ApproxSlow.Data
