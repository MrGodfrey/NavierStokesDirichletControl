module

public import NavierStokes.BoundaryEntry.Solve
import Mathlib.Tactic.Abel

/-! # Exact interior equation and unchanged boundary values after correction -/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Domain Pressure Remainder Strong

variable {d : ℕ} {D : Domain d} {a b s t r : ℝ}
    {Z : Pair d} {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}

private theorem cancel {W : ℝ → Point d → Point d} {q : ℝ → Point d → ℝ}
    (hW : ContDiff ℝ ∞ W.uncurry) (hq : ContDiff ℝ ∞ q.uncurry)
    {x : Point d} (hx : x ∈ D.carrier)
    (h : D.pointNS W q t x + fderiv ℝ (W t) x (Z.U t x) +
        fderiv ℝ (Z.U t) x (W t x) = -D.pointNS Z.U Z.p t x) :
    D.pointNS (Z.U+W) (Z.p+q) t x = 0 := by
  have hp := (Z.scalar t).differentiable (by simp) x
  have hq' : ContDiff ℝ ∞ (q t) := hq.comp (contDiff_const.prodMk contDiff_id)
  have hg : gradient ((Z.p+q) t) x = gradient (Z.p t) x + gradient (q t) x := by
    simp only [Pi.add_apply,gradient,fderiv_add hp (hq'.differentiable (by simp) x),map_add]
  rw [sub_eq_iff_eq_add.mp (pointNS_add Z.smooth.contDiffOn hW (Z.p+q) t hx),
    ← add_neg_cancel (D.pointNS Z.U Z.p t x),← h]
  unfold pointNS
  rw [hg]
  abel

variable [NeZero d] {F : NavierStokes.Force d} {hF : ContDiff ℝ ∞ F}
    {v : ℝ → D.VGraph} {e g : D.Path}

/-- The correction is classical on every smaller closed interval.
The pressure is part of the returned smooth pair. -/
theorem correct (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) (hr : a < r) (hs : s < b)
    (hz : ∀ t ∈ Icc a b, D.SmoothSolenoidal (Z.U t))
    (hf : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, F (t,x) = -D.pointNS Z.U Z.p t x)
    (hv : Evolution (V := D.VGraph) (H := D.Velocity) D.massInclusion N (Z.bg.forward D)
      a b 0 (bodySlice D hF.continuous) v e g) :
    ∃ Y : Pair d, ∀ t ∈ Icc r s, Y.ExactAt D t ∧
      EqOn (Y.U t) (Z.U t) (frontier D.carrier) ∧
      ⇑(D.VEmbed (v t)) =ᵐ[D.bulk] fun x => Y.U t x - Z.U t x := by
  obtain ⟨l,hl⟩ := hv.smooth_load (B := Z.bg) (hF := hF) hn ha (fun t ht => hz t (Ioo_subset_Icc_self ht))
  obtain ⟨ho,hl'⟩ := hl.orders (hF := hF) hd
  let V := Function.curry (Strong.field (D.massInclusion ∘ v))
  let p := Function.curry (pressureField D l)
  obtain ⟨W,q,hW,hq,_,_,hE⟩ := extend_pair (D := D) (U := V) (p := p)
    (field_smooth isOpen_Ioo ho) (pressureField_smooth isOpen_Ioo hl') hr hs
  let Y : Pair d := ⟨Z.U+W,Z.p+q,Z.smooth.add hW,Z.pressure.add hq⟩
  refine ⟨Y,fun t ht => ?_⟩
  have ht' : t ∈ Ioo a b := ⟨hr.trans_le ht.1,ht.2.trans_lt hs⟩
  have hV := (hE t ht).1
  have he : ⇑(D.VEmbed (v t)) =ᵐ[D.bulk] W t := (field_ae ho ht').symm.trans
    ((ae_restrict_mem D.isOpen.measurableSet).mono fun _ hm => hV (subset_closure hm))
  have hrep := represents_of_velocity (v := v t)
    (hW.comp (contDiff_const.prodMk contDiff_id)) he
  refine ⟨fun x hx => ⟨?_,?_⟩,fun x hx => ?_,?_⟩
  · unfold Piola.div
    rw [trace_fderiv ((Y.slice t).differentiable (by simp) x)]
    exact ((hz _ (Ioo_subset_Icc_self ht')).add
      (represents_solenoidal (v := v t) hrep)).div x hx
  · refine cancel (Z := Z) hW hq hx ?_
    have h := hl.pointwise (hF := hF) ho hl' ht' hx
    change D.pointNS V p t x + fderiv ℝ (V t) x (Z.U t x) +
      fderiv ℝ (Z.U t) x (V t x) = F (t,x) at h
    have h₁ : V t =ᶠ[𝓝 x] W t :=
      mem_of_superset (D.isOpen.mem_nhds hx) fun _ hm => hV (subset_closure hm)
    rw [((hE t ht).2.2 x hx).1,h₁.fderiv_eq,h₁.eq_of_nhds,
      hf _ (Ioo_subset_Icc_self ht') _ hx] at h
    exact h
  · change Z.U t x + W t x = _
    rw [← hV (frontier_subset_closure hx),show V t x = 0 from
      field_boundary_zero ho ht' (D.VEmbed_mem (v t)) hx,add_zero]
  filter_upwards [he] with x h
  change D.VEmbed (v t) x = Z.U t x + W t x - Z.U t x
  rw [h,add_sub_cancel_left]

end NavierStokes.Linear.Boundary.Entry
