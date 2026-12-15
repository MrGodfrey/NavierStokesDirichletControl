module

public import NavierStokes.Remainder.SlowBracket
public import NavierStokes.Stokes.NormalClassical
public import NavierStokes.Strong.Saddle
public import NavierStokes.Spaces.SmoothGradient

/-! # Classical representatives and the form domain -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {W : Point d → Point d} {v : D.VGraph}

theorem represents_of_velocity (hW : ContDiff ℝ ∞ W) (he : ⇑(D.VEmbed v) =ᵐ[D.bulk] W) :
    D.Represents v.val W := by
  have hm (i : Fin d) := D.continuous_mem_bulk
    ((hW.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i)))
  let g : D.Derivs (Point d) := WithLp.toLp 2 fun i => (hm i).toLp _
  have h : D.Represents (WithLp.toLp 2 (D.VEmbed v,g)) W :=
    ⟨hW,he,fun i => (hm i).coeFn_toLp⟩
  have hg : v.val.snd = g := (D.VEmbed_hasGrad v).unique h.hasGrad
  exact ⟨hW,he,by rw [hg]; exact h.2.2⟩

private theorem div_rep_ae [NeZero d] {z : D.H10Graph} (h : D.Represents z.val W) :
    ⇑(D.divergence z).val =ᵐ[D.bulk] fun x => Piola.tr (fderiv ℝ W x) := by
  refine (D.divergence_ae z).trans ?_
  filter_upwards [ae_all_iff.mpr h.2.2] with x hx
  simp only [Gauss.weakDiv,hx,Piola.tr_eq_sum]

variable [NeZero d]

theorem represents_solenoidal (h : D.Represents v.val W) : D.SmoothSolenoidal W := by
  have ha := div_rep_ae (z := D.vToDirichlet v) h
  rw [(D.divergence_eq_zero_iff (D.vToDirichlet v)).mpr v.property] at ha
  have hm : (fun x => Piola.tr (fderiv ℝ W x)) =ᵐ[D.bulk] 0 :=
    ha.symm.trans (Lp.coeFn_zero ℝ 2 D.bulk)
  have hc : Continuous (fun x => Piola.tr (fderiv ℝ W x)) :=
    ((Piola.tr (d := d)).continuous_of_finiteDimensional).comp (h.1.continuous_fderiv (by simp))
  refine ⟨h.1.contDiffOn,fun x hx => ?_⟩
  rw [← trace_fderiv (h.1.differentiable (by simp) x)]
  exact Strong.highRep_zero hc.continuousOn hm (subset_closure hx)

theorem smooth_dirichlet_graph (hW : ContDiff ℝ ∞ W) (hw : D.SmoothSolenoidal W)
    (hz : EqOn W 0 (frontier D.carrier)) : ∃ v : D.VGraph, D.Represents v.val W := by
  let u := (D.continuous_mem_bulk hW.continuous).toLp _
  have he : ⇑u =ᵐ[D.bulk] W := (D.continuous_mem_bulk hW.continuous).coeFn_toLp
  obtain ⟨a,ht,ha⟩ := trace_of_closed_smooth hW.contDiffOn he.symm
  have ha' : a = 0 := by
    apply Lp.ext
    exact ha.trans (EventuallyEq.trans (D.ae_boundary.mono fun _ hx => hz hx) (Lp.coeFn_zero (Point d) 2 D.surface).symm)
  rw [ha'] at ht
  obtain ⟨g,hg,hc⟩ := ht.h10
  let z : D.H10Graph := ⟨WithLp.toLp 2 (u,g),hc⟩
  have hm (i : Fin d) := D.continuous_mem_bulk
    ((hW.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i)))
  let G : D.Derivs (Point d) := WithLp.toLp 2 fun i => (hm i).toLp _
  have h : D.Represents (WithLp.toLp 2 (u,G)) W := ⟨hW,he,fun i => (hm i).coeFn_toLp⟩
  have hg' : g = G := hg.unique h.hasGrad
  have h' : D.Represents z.val W := by
    change D.Represents (WithLp.toLp 2 (u,g)) W
    rwa [hg']
  have hd : D.divergence z = 0 := by
    apply Subtype.ext
    apply Lp.ext
    refine (div_rep_ae (z := z) h').trans (EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 D.bulk).symm)
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (trace_fderiv (hW.differentiable (by simp) x)).trans (hw.div x hx)
  exact ⟨⟨z.val,(D.divergence_eq_zero_iff z).mp hd⟩,h'⟩

end NavierStokes.Domain
