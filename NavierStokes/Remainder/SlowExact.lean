module

public import NavierStokes.Remainder.SlowExtend
import Mathlib.Tactic.Abel

/-! # Exact controlled slow flow including pressure and traces -/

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
    {v : ℝ → D.VGraph} {r g : D.Path}

omit [NeZero d] in
theorem pointNS_correct {W : ℝ → Point d → Point d} {q : ℝ → Point d → ℝ}
    (hW : ContDiff ℝ ∞ (Function.uncurry W)) (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (ht : t ∈ Icc 0 ε) {z : Point d} (hz : z ∈ D.carrier)
    (h : D.pointNS W q t z + fderiv ℝ (W t) z (S.U t z) +
        fderiv ℝ (S.U t) z (W t z) = P.F (t,z)) :
    D.pointNS (S.U + W) (S.p + q) t z = S.f (t,z) := by
  have he := P.source t (mid ht) z (subset_closure hz)
  rw [D.closedNS_eq _ _ t hz] at he
  have hp : DifferentiableAt ℝ (S.p t) z := closure_diff_at (S.pressure.spatial t) hz
  have hq' : ContDiff ℝ ∞ (q t) := hq.comp (contDiff_const.prodMk contDiff_id)
  have hgrad : gradient ((S.p+q) t) z = gradient (S.p t) z + gradient (q t) z := by
    simp only [Pi.add_apply,gradient,fderiv_add hp (hq'.differentiable (by simp) z),map_add]
  rw [← sub_eq_zero,← sub_add_cancel (S.f (t,z)) (D.pointNS S.U S.p t z),← he,← h,
    sub_add_eq_sub_sub_swap, (sub_eq_iff_eq_add.mp (pointNS_add S.smooth hW (S.p + q) t hz))]
  unfold pointNS
  rw [hgrad]
  abel

theorem exact_flow (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) (hx : D.Represents x.val w₀) (hp : D.Prepared N x) (he : 0 < ε)
    (hv : Evolution (V := D.VGraph) (H := D.Velocity) D.massInclusion N (P.G.forward D)
      0 ε 0 P.forcing v r g) {u : D.VGraph} (hu : D.Represents u.val w) :
    ∃ Y : D.SlowFlow B ω₀ ε κ, Y.U 0 =ᵐ[D.bulk] D.VEmbed x ∧
      Y.U ε =ᵐ[D.bulk] D.VEmbed (x-u+v ε) := by
  obtain ⟨W,q,hW,hq,h⟩ := P.classical hd hn ha hx hp he hv
  let Y : D.SlowFlow B ω₀ ε κ := {
    A := S.A
    U := S.U + W
    p := S.p + q
    f := S.f
    smooth := S.smooth.add hW.contDiffOn
    pressure := S.pressure.smooth.add hq.contDiffOn
    force := S.force
    compact := S.compact
    support := S.support
    solenoidal := fun t ht => (S.solenoidal t).add (represents_solenoidal (v := v t) (h t ht).1)
    equation := fun t ht z hz => P.pointNS_correct hW hq ht hz ((h t ht).2.2 z hz)
    wall := by
      intro t ht z hz i
      rw [Pi.add_apply,Pi.add_apply,(h t ht).2.1 hz,Pi.zero_apply,add_zero,S.wall t z hz]
  }
  refine ⟨Y,?_,?_⟩
  · have hv₀ : ⇑(D.VEmbed (v 0)) =ᵐ[D.bulk] W 0 := (h 0 (left_mem_Icc.mpr he.le)).1.2.1
    rw [hv.initial,map_zero] at hv₀
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet,hx.2.1,hv₀,Lp.coeFn_zero (Point d) 2 D.bulk]
      with z hz hx' hv' hz'
    change S.U 0 z + W 0 z = x.val.fst z
    have add_W : W 0 z = (0 : Point d → Point d) z := hv'.symm.trans hz'
    rw [S.initial.self_of_nhds (subset_closure hz),add_W,Pi.zero_apply,add_zero,hx']
  · change (S.U ε + W ε) =ᵐ[D.bulk] D.VEmbed (x-u+v ε)
    rw [map_add,map_sub]
    have hvε : ⇑(D.VEmbed (v ε)) =ᵐ[D.bulk] W ε := (h ε (right_mem_Icc.mpr he.le)).1.2.1
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet,hx.2.1,hu.2.1,hvε,
      Lp.coeFn_add (D.VEmbed x - D.VEmbed u) (D.VEmbed (v ε)),Lp.coeFn_sub (D.VEmbed x) (D.VEmbed u)]
      with z hz hx' hu' hv' hs hd'
    rw [Pi.add_apply,S.final.self_of_nhds (subset_closure hz),Pi.sub_apply,
      hs,Pi.add_apply,hd',Pi.sub_apply,hv']
    exact congrArg (· + W ε z) (congrArg₂ (· - ·) hx'.symm hu'.symm)

end NavierStokes.Domain.ApproxSlow.Data
