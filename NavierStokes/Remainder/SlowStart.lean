module

public import NavierStokes.Remainder.SlowSubtract
import Mathlib.Tactic.Abel

/-! # Matching the free trajectory at the initial end of the slow interval -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain

open Strong Remainder Pressure

variable {d : ℕ} [NeZero d] {D : Domain d} {B ω₀ : Set (Point d)} {ε κ L t : ℝ}
    {w₀ w : Point d → Point d} {S : D.ApproxSlow B ω₀ ε κ L w₀ w}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity} {x : D.VGraph}

theorem Prepared.smooth (h : D.Prepared N x) (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (ha : Advects D N) :
    ∃ W, D.Represents x.val W ∧ EqOn W 0 (frontier D.carrier) := by
  obtain ⟨a,b,h₁,h₂,y,v,r,g,hv,hx⟩ := h.window hn 0
  have hz : ContDiff ℝ ∞ (0 : SpaceTime d → Point d) := contDiff_const
  have he : (0 : D.Path) =ᵐ[timeMeasure a b] bodySlice D hz.continuous := by
    filter_upwards with t
    apply Lp.ext
    exact (Lp.coeFn_zero _ _ _).trans (bodySlice_ae D hz.continuous t).symm
  have ho := (hv.replace_force he).body_smooth (hF := hz) hd hn ha
  let Y := D.massInclusion ∘ v
  let U := fun z => Strong.field Y (0,z)
  have ht : (0:ℝ) ∈ Ioo a b := ⟨h₁,h₂⟩
  have hu : ContDiffOn ℝ ∞ U (closure D.carrier) :=
    (field_smooth isOpen_Ioo ho).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hz => ⟨ht,hz⟩)
  obtain ⟨W,hW,_,heW⟩ := D.extend_closure hu
  have hv' : Y 0 = D.VEmbed x := congrArg D.VEmbed hx
  refine ⟨W,represents_of_velocity hW ?_,?_⟩
  · rw [← hv']
    exact (field_ae ho ht).symm.trans
      ((ae_restrict_mem D.isOpen.measurableSet).mono fun _ hm => heW (subset_closure hm))
  · intro z hz
    rw [← heW (frontier_subset_closure hz)]
    exact field_boundary_zero ho ht (D.VEmbed_mem (v 0)) hz

omit [NeZero d] in
theorem vectorLaplace_congr {A V : Point d → Point d} (h : EqOn A V (closure D.carrier))
    {z : Point d} (hz : z ∈ closure D.carrier) : D.vectorLaplace A z = D.vectorLaplace V z := by
  unfold vectorLaplace
  apply Finset.sum_congr rfl
  intro j _
  have he : EqOn (fun y => fderivWithin ℝ A (closure D.carrier) y (axis j))
      (fun y => fderivWithin ℝ V (closure D.carrier) y (axis j)) (closure D.carrier) := by
    intro y hy
    dsimp only
    rw [fderivWithin_congr' h hy]
  rw [fderivWithin_congr' he hz]

namespace ApproxSlow.Data

variable (P : S.Data)

omit [NeZero d] in
private theorem start_steady (h : ∀ᶠ s in 𝓝 t, EqOn (S.U s) w₀ (closure D.carrier))
    {z : Point d} (hz : z ∈ D.carrier) :
    D.closedNS S.U S.p t z = -D.vectorLaplace w₀ z +
      fderiv ℝ w₀ z (w₀ z) + gradient (S.p t) z := by
  have hu : (fun s => S.U s z) =ᶠ[𝓝 t] fun _ => w₀ z :=
    h.mono fun _ he => he (subset_closure hz)
  have hs : S.U t =ᶠ[𝓝 z] w₀ :=
    mem_of_superset (D.isOpen.mem_nhds hz) fun _ hx => h.self_of_nhds (subset_closure hx)
  rw [D.closedNS_eq _ _ _ hz,pointNS,hu.deriv_eq,deriv_const,zero_sub,
    vectorLaplace_congr h.self_of_nhds (subset_closure hz),hs.fderiv_eq,hs.eq_of_nhds]

theorem start_load (hx : D.Represents x.val w₀) (he : 0 < ε) :
    ∃ Q : D.Velocity, ⇑Q =ᵐ[D.bulk] (fun z => fderiv ℝ w₀ z (w₀ z)) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), t ≤ 0 → D.VAdjoint (D.VEmbed x - P.forcing t - Q) = x ∧
        EqOn (P.G.slice t) w₀ (closure D.carrier) ∧ D.SmoothSolenoidal (P.G.slice t) := by
  have hc : Continuous (fun z => fderiv ℝ w₀ z (w₀ z)) :=
    (hx.1.continuous_fderiv (by simp)).clm_apply hx.1.continuous
  let Q := (D.continuous_mem_bulk hc).toLp _
  have hQ : ⇑Q =ᵐ[D.bulk] (fun z => fderiv ℝ w₀ z (w₀ z)) :=
    (D.continuous_mem_bulk hc).coeFn_toLp
  refine ⟨Q,hQ,?_⟩
  have ht : Icc (-1:ℝ) (ε+1) ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) (by positivity)
  filter_upwards [S.initial.eventually_nhds,ht] with t hs ht' h₀
  refine ⟨?_,(P.background t ht').symm.trans hs.self_of_nhds,P.solenoidal ht'⟩
  obtain ⟨p,hp,_,hep⟩ := D.extend_closure (S.pressure.spatial t)
  apply elliptic_adjoint hx hp
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
    Lp.coeFn_sub (D.VEmbed x - P.forcing t) Q,Lp.coeFn_sub (D.VEmbed x) (P.forcing t),
    hx.2.1,bodySlice_ae D P.smooth.continuous t,hQ] with z hz h₁ h₂ h₃ h₄ h₅
  have hz' : S.f (t,z) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => h₀.not_gt (S.support h).1.1)
  have hp' : S.p t =ᶠ[𝓝 z] p :=
    mem_of_superset (D.isOpen.mem_nhds hz) fun _ hx => hep (subset_closure hx)
  rw [h₁,Pi.sub_apply,h₂,Pi.sub_apply,VEmbed_apply,h₃,forcing,h₄,h₅,
    P.source t ht' z (subset_closure hz),hz',start_steady hs hz]
  unfold gradient
  rw [hp'.fderiv_eq]
  abel

end ApproxSlow.Data

end NavierStokes.Domain
