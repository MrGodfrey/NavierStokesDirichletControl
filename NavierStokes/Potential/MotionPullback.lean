module

public import NavierStokes.Potential.MotionInverse
public import NavierStokes.Potential.MotionMaterial

/-! # Eulerian one-forms and compactly supported Eulerian source -/

@[expose] public section

open Set Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain.ReturnMotion

variable {d : ℕ} {D : Domain d} {B C K : Set (Point d)}
  (M : D.ReturnMotion B C K) {x : Point d}

/-- Push a covector forward by the return flow. -/
def push (G : ℝ → Point d → Point d) (t : ℝ) (x : Point d) : Point d :=
  adjoint (M.DB t x) (G t (M.back t x))

theorem push_smooth {G : ℝ → Point d → Point d}
    (h : ContDiffOn ℝ ∞ (Function.uncurry G) (univ ×ˢ closure D.carrier)) :
    ContDiffOn ℝ ∞ (Function.uncurry (M.push G)) (univ ×ˢ closure D.carrier) := by
  let A : (Point d →L[ℝ] Point d) ≃ₗᵢ[ℝ] (Point d →L[ℝ] Point d) := adjoint
  exact (A.contDiff.contDiffOn.comp M.DB_smooth (mapsTo_univ _ _)).clm_apply
    (h.comp (contDiffOn_fst.prodMk M.back_smooth) (fun p hp => ⟨hp.1,M.back_maps p.1 hp.2⟩))

theorem pull_push (G : ℝ → Point d → Point d) (t : ℝ) (hx : x ∈ closure D.carrier) :
    adjoint (M.DX t x) (M.push G t (M.X t x)) = G t x := by
  rw [push,M.back_forward t hx,← comp_apply,← adjoint_comp,M.DB_DX t hx,adjoint_id,id_apply]

theorem push_stationary (G : ℝ → Point d → Point d) {t : ℝ}
    (ht : EqOn (M.X t) _root_.id (closure D.carrier)) :
    EqOn (M.push G t) (G t) (closure D.carrier) := by
  intro x hx
  have he := M.pull_push G t hx
  rw [DX,fderivWithin_congr' ht hx,fderivWithin_id (D.uniqueDiffOn_closure x hx),
    adjoint_id,id_apply,ht hx] at he
  exact he

theorem transport_windows_interior :
    M.transport '' M.windows ⊆ univ ×ˢ D.carrier := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨mem_univ _,M.flow.interior M.generated.wall p.1 (M.windows_inside hp).2⟩

namespace Material

variable {M} {w₀ w : Point d → Point d} (P : M.Material w₀ w)

/-- Eulerian one-form in the transport equation. -/
def field := M.push P.F

/-- Extend the Eulerian source by zero outside the fluid. -/
def source (t : ℝ) := D.carrier.indicator (M.push P.S t)

theorem field_smooth :
    ContDiffOn ℝ ∞ (Function.uncurry P.field) (univ ×ˢ closure D.carrier) :=
  M.push_smooth P.smooth

theorem field_pullback (t : ℝ) (hx : x ∈ closure D.carrier) :
    adjoint (M.DX t x) (P.field t (M.X t x)) = P.F t x :=
  M.pull_push P.F t hx

theorem field_wall (hK : K ⊆ D.carrier) (h₀ : EqOn w₀ 0 (frontier D.carrier))
    (t : ℝ) : EqOn (P.field t) 0 (frontier D.carrier) := by
  intro x hx
  rw [field,push,P.wall hK h₀ t (M.back_wall t hx),Pi.zero_apply,map_zero,Pi.zero_apply]

theorem field_initial : ∀ᶠ t in 𝓝 0, EqOn (P.field t) w₀ (closure D.carrier) := by
  filter_upwards [M.start,P.initial] with t ht hp
  exact (M.push_stationary P.F ht).trans (fun _ _ => congrFun hp _)

theorem field_final : ∀ᶠ t in 𝓝 1, EqOn (P.field t) (w₀ - w) (closure D.carrier) := by
  filter_upwards [M.finish,P.final] with t ht hp
  exact (M.push_stationary P.F ht).trans (fun _ _ => congrFun hp _)

theorem source_on (t : ℝ) (hx : x ∈ D.carrier) : P.source t x = M.push P.S t x :=
  indicator_of_mem hx _

theorem source_pullback (t : ℝ) (hx : x ∈ D.carrier) :
    adjoint (M.DX t x) (P.source t (M.X t x)) = P.S t x := by
  rw [P.source_on t (M.flow.interior M.generated.wall t hx),M.pull_push P.S t (subset_closure hx)]

theorem source_windows :
    tsupport (Function.uncurry P.source) ⊆ M.transport '' M.windows := by
  refine closure_minimal ?_ M.transport_windows_compact.isClosed
  rintro ⟨t,x⟩ hp
  by_cases hx : x ∈ D.carrier
  · refine ⟨(t,M.back t x),P.source_support (subset_closure ?_),?_⟩
    · change P.S t (M.back t x) ≠ 0
      intro he
      apply hp
      change P.source t x = 0
      rw [P.source_on t hx,push,he,map_zero]
    · exact Prod.ext rfl (M.forward_back t (subset_closure hx))
  · exact (hp (indicator_of_notMem hx _)).elim

theorem source_hasCompactSupport : HasCompactSupport (Function.uncurry P.source) :=
  M.transport_windows_compact.of_isClosed_subset (isClosed_tsupport _) P.source_windows

theorem source_inside : tsupport (Function.uncurry P.source) ⊆ Ioo (0:ℝ) 1 ×ˢ C :=
  P.source_windows.trans M.transport_windows_inside

theorem source_global_smooth : ContDiff ℝ ∞ (Function.uncurry P.source) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ tsupport (Function.uncurry P.source)
  · have hm : univ ×ˢ D.carrier ∈ 𝓝 p :=
      (isOpen_univ.prod D.isOpen).mem_nhds (M.transport_windows_interior (P.source_windows hp))
    apply ((M.push_smooth P.source_smooth.contDiffOn).contDiffAt
      (mem_of_superset hm (prod_mono (Subset.refl _) subset_closure))).congr_of_eventuallyEq
    filter_upwards [hm] with q hq
    exact P.source_on q.1 hq.2
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hp)

end Material

end NavierStokes.Domain.ReturnMotion
