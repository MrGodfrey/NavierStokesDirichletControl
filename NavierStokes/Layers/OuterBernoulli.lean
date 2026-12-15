module

public import NavierStokes.Layers.OuterPotential
import Mathlib.Tactic.Abel

/-! # The singular part of the force is supported in the control -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {J K : Type} {ε κ t θ : ℝ}

variable {D : Domain d} {B Q : Set (Point d)} {δ : ℝ} {A : Family d} {x : Point d}

theorem Quiet.support {E : Type*} [Zero E] {Y : ℝ → ℝ → E}
    (h : Quiet ε Y) (δ : ℝ) : tsupport (Y δ) ⊆ Ioo 0 ε := by
  intro t ht
  by_contra hn
  exact (notMem_tsupport_iff_eventuallyEq.mpr ((h t hn).mono fun s hs => hs δ)) ht

theorem time_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → Point d → E} (hu : ContDiff ℝ ∞ u.uncurry) :
    ContDiff ℝ ∞ (Function.uncurry (fun t x => deriv (fun s => u s x) t)) := by
  have he : Function.uncurry (fun t x => deriv (fun s => u s x) t) =
      fun z => fderiv ℝ u.uncurry z (1,0) := by
    funext z
    exact (ReturnMotion.time_partial (hu.differentiable (by simp) _)).deriv
  rw [he]
  exact (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem pointNS_zero_of_quiet {U : Flow d} {p : ℝ → Point d → ℝ}
    (hu : U =ᶠ[𝓝 t] 0) (hp : p t = 0) (hx : x ∈ D.carrier) :
    D.pointNS U p t x = 0 := by
  have he : (fun s => U s x) =ᶠ[𝓝 t] fun _ => 0 :=
    hu.mono fun _ h => congrFun h x
  rw [pointNS,he.deriv_eq,hu.eq_of_nhds,hp,D.vectorLaplace_eq _ hx]
  simp [gradient]

namespace Exterior

variable (H : Exterior D B ε A)

def pressure (δ t : ℝ) (x : Point d) :=
  -(deriv (fun s => H.φ δ s x) t + kinetic (A δ t) x)

theorem pressure_smooth (δ : ℝ) : ContDiff ℝ ∞ (H.pressure δ).uncurry :=
  ((time_smooth (H.scalar δ)).add (contDiff_const.mul
    ((H.field δ).inner ℝ (H.field δ)))).neg

theorem pressure_zero (ha : A δ t = 0) (hφ : H.φ δ =ᶠ[𝓝 t] 0) :
    H.pressure δ t = 0 := by
  funext x
  have he : (fun s => H.φ δ s x) =ᶠ[𝓝 t] fun _ => 0 :=
    hφ.mono fun _ h => congrFun h x
  simp [pressure,he.deriv_eq,ha,kinetic]

theorem pressure_quiet : Quiet ε H.pressure := by
  intro t ht
  filter_upwards [H.quiet t ht,(H.potential_quiet t ht).eventually_nhds] with s hs hφ δ
  exact H.pressure_zero (hs δ) (hφ.mono fun _ h => h δ)

include H in
theorem symmetric (δ : ℝ) (ht : t ∈ Icc 0 ε) (hx : x ∈ D.carrier) (hb : x ∉ closure B) :
    ContinuousLinearMap.adjoint (fderiv ℝ (A δ t) x) = fderiv ℝ (A δ t) x := by
  have he : gradient (H.φ δ t) =ᶠ[𝓝 x] A δ t :=
    (H.grad δ t ht).eventuallyEq_of_mem (mem_of_superset
      (inter_mem (D.isOpen.mem_nhds hx) (isClosed_closure.isOpen_compl.mem_nhds hb))
      fun _ h => ⟨h.1,fun h' => h.2 (subset_closure h')⟩)
  rw [← he.fderiv_eq]
  exact gradient_adjoint (flow_slice (H.scalar δ) t).contDiffAt

include H in
theorem laplace (δ : ℝ) (ht : t ∈ Icc 0 ε) (hx : x ∈ D.carrier) (hb : x ∉ closure B) :
    D.vectorLaplace (A δ t) x = 0 := by
  have h := flow_slice (H.field δ) t
  have hs : D.SmoothSolenoidal (A δ t) := by
    refine ⟨h.contDiffOn,fun y hy => ?_⟩
    rw [← Piola.div_coords (h.differentiable (by simp) y),H.sol δ t ht y hy]
  apply hs.laplace_of_symmetric hx
  filter_upwards [D.isOpen.mem_nhds hx,isClosed_closure.isOpen_compl.mem_nhds hb] with y hy hy'
  exact H.symmetric δ ht hy hy'

theorem vanishes (δ : ℝ) (ht : t ∈ Ioo 0 ε) (hx : x ∈ D.carrier) (hb : x ∉ closure B) :
    D.pointNS (A δ) (H.pressure δ) t x = 0 := by
  have he : (fun s => A δ s x) =ᶠ[𝓝 t] (fun s => gradient (H.φ δ s) x) :=
    (isOpen_Ioo.eventually_mem ht).mono fun _ h =>
      (H.grad δ _ (Ioo_subset_Icc_self h) ⟨hx,fun h' => hb (subset_closure h')⟩).symm
  have hφ : D.ScalarFamily (H.φ δ) := (H.scalar δ).contDiffOn
  have hu := (flow_slice (H.field δ) t).differentiable (by simp) x
  have h₁ := closure_diff_at (hφ.time_smooth.spatial t) hx
  have h₂ : DifferentiableAt ℝ (kinetic (A δ t)) x := (hu.inner ℝ hu).const_mul _
  have hg : gradient (H.pressure δ t) x =
      -(deriv (fun s => A δ s x) t + fderiv ℝ (A δ t) x (A δ t x)) := by
    rw [he.deriv_eq,(hφ.gradient_time t hx).deriv]
    have hk := kinetic_gradient hu
    rw [H.symmetric δ (Ioo_subset_Icc_self ht) hx hb] at hk
    rw [← hk]
    unfold pressure
    rw [gradient,fderiv_fun_neg,fderiv_fun_add h₁ h₂,map_neg,map_add]
    rfl
  rw [pointNS,hg,H.laplace δ (Ioo_subset_Icc_self ht) hx hb]
  abel

theorem force (hB : D.IsInteriorControl B) (hsub : closure B ⊆ Q)
    (hQ : D.IsInteriorControl Q) (δ : ℝ) :
    ∃ F : SpaceTime d → Point d, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      tsupport F ⊆ Ioo 0 ε ×ˢ Q ∧ ∀ t ∈ Icc 0 ε, ∀ x ∈ D.carrier,
      D.pointNS (A δ) (H.pressure δ) t x = F (t,x) := by
  let K := tsupport (A δ) ∪ tsupport (H.φ δ)
  have hK : K ⊆ Ioo 0 ε := union_subset (H.quiet.support δ) (H.potential_quiet.support δ)
  have hc : IsCompact K := isCompact_Icc.of_isClosed_subset
    ((isClosed_tsupport _).union (isClosed_tsupport _)) (hK.trans Ioo_subset_Icc_self)
  have hb := D.compact_closure.of_isClosed_subset isClosed_closure (closure_mono hB.2.2)
  obtain ⟨χ,_,hχ,hcχ,hsχ,_,_,hw,h1⟩ := smooth_plateau (hc.prod hb)
    (isOpen_Ioo.prod hQ.2.1) (prod_mono hK hsub)
  have hn := D.closedNS_joint (H.field δ).contDiffOn (H.pressure_smooth δ).contDiffOn
  obtain ⟨G,hG,_,he⟩ := D.extend_cylinder (a := 0) (b := ε)
    (hn.mono (prod_mono (subset_univ _) (Subset.refl _)))
  refine ⟨χ • G,hχ.smul hG,hcχ.smul_right,(tsupport_smul_subset_left _ _).trans hsχ,?_⟩
  intro t ht x hx
  have hm : D.pointNS (A δ) (H.pressure δ) t x = G (t,x) :=
    (D.closedNS_eq _ _ t hx).symm.trans (@he (t,x) ⟨ht,subset_closure hx⟩)
  change _ = χ (t,x) • G (t,x)
  rw [← hm]
  by_cases hk : t ∈ K
  · by_cases h : x ∈ closure B
    · rw [h1 _ (hw ⟨hk,h⟩),one_smul]
    rw [H.vanishes δ (hK hk) hx h,smul_zero]
  have ha := notMem_tsupport_iff_eventuallyEq.mp (show t ∉ tsupport (A δ) from
    fun h => hk (Or.inl h))
  have hp := notMem_tsupport_iff_eventuallyEq.mp (show t ∉ tsupport (H.φ δ) from
    fun h => hk (Or.inr h))
  rw [pointNS_zero_of_quiet ha (H.pressure_zero ha.eq_of_nhds hp) hx,smul_zero]

end Exterior

end NavierStokes.Layers
