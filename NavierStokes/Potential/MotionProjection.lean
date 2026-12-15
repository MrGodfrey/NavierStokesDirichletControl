module

public import NavierStokes.Potential.MotionEndpoints
public import NavierStokes.Potential.MotionLeray

/-! # The projected material field, its endpoint values and surface potential -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {w₀ w : Point d → Point d}

theorem SmoothSolenoidal.sub (h₀ : D.SmoothSolenoidal w₀) (h : D.SmoothSolenoidal w) :
    D.SmoothSolenoidal (w₀-w) := by
  refine ⟨h₀.smooth.sub h.smooth,?_⟩
  intro x hx
  have hd (i : Fin d) : DifferentiableAt ℝ (fun y => w₀ y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp _ (closure_diff_at h₀.smooth hx)
  have hb (i : Fin d) : DifferentiableAt ℝ (fun y => w y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp _ (closure_diff_at h.smooth hx)
  change ∑ i, fderiv ℝ ((fun y => w₀ y i) - (fun y => w y i)) x (axis i) = 0
  simp_rw [fun i => fderiv_sub (hd i) (hb i),sub_apply]
  rw [Finset.sum_sub_distrib,h₀.div x hx,h.div x hx,sub_zero]

theorem SmoothSolenoidal.congr (h₀ : D.SmoothSolenoidal w₀)
    (he : EqOn w w₀ (closure D.carrier)) : D.SmoothSolenoidal w := by
  refine ⟨h₀.smooth.congr (fun _ hx => he hx),?_⟩
  intro x hx
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h₀.div x hx)
  have hh : (fun y => w y i) =ᶠ[𝓝 x] fun y => w₀ y i := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    rw [he (subset_closure hy)]
  rw [hh.fderiv_eq]

namespace ReturnMotion.Material

variable [NeZero d] {B C K : Set (Point d)} {M : D.ReturnMotion B C K}
  (P : M.Material w₀ w) {x : Point d} {t : ℝ}

def q (t : ℝ) := D.lerayPressure (P.field t)
def v (t : ℝ) := D.lerayVelocity (P.field t)

omit [NeZero d] in
theorem field_fixed (t : ℝ) : ContDiffOn ℝ ∞ (P.field t) (closure D.carrier) :=
  P.field_smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨mem_univ _,hx⟩

theorem q_smooth : D.ScalarFamily P.q := D.lerayPressure_joint P.field_smooth

theorem v_smooth : ContDiffOn ℝ ∞ (Function.uncurry P.v) (univ ×ˢ closure D.carrier) :=
  D.lerayVelocity_joint P.field_smooth

theorem v_eq (t : ℝ) (hx : x ∈ closure D.carrier) :
    P.v t x = P.field t x - gradientWithin (P.q t) (closure D.carrier) x :=
  D.lerayVelocity_eq (P.field t) hx

theorem v_interior (t : ℝ) (hx : x ∈ D.carrier) :
    P.v t x = P.field t x - gradient (P.q t) x := by
  rw [P.v_eq t (subset_closure hx),gradientWithin,gradient,
    fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)]

theorem q_mass (t : ℝ) : (∫ x, P.q t x ∂D.bulk) = 0 :=
  D.lerayPressure_mean (P.field_fixed t)

theorem q_normal (t : ℝ) (hx : x ∈ frontier D.carrier) :
    fderivWithin ℝ (P.q t) (closure D.carrier) x (D.normal x) = 0 :=
  D.lerayPressure_normal (P.field_fixed t) hx

theorem v_wall (hK : K ⊆ D.carrier) (hz : EqOn w₀ 0 (frontier D.carrier))
    (t : ℝ) (hx : x ∈ frontier D.carrier) (i : Fin d) :
    P.v t x i = -D.surfaceGrad P.q i t x :=
  D.lerayVelocity_wall (P.field_fixed t) (P.field_wall hK hz t) hx i

theorem v_solenoidal (hK : K ⊆ D.carrier) (hz : EqOn w₀ 0 (frontier D.carrier))
    (t : ℝ) : D.SmoothSolenoidal (P.v t) :=
  D.lerayVelocity_solenoidal (P.field_fixed t) (P.field_wall hK hz t)

theorem v_initial (h₀ : D.SmoothSolenoidal w₀) (ht : t ≤ 0) :
    ∀ᶠ s in 𝓝 t, EqOn (P.v s) w₀ (closure D.carrier) := by
  filter_upwards [P.initial_near ht] with s hs
  exact (D.lerayVelocity_id (P.field_fixed s) (h₀.congr hs).div).trans hs

theorem v_final (h₀ : D.SmoothSolenoidal w₀) (hw : D.SmoothSolenoidal w) (ht : 1 ≤ t) :
    ∀ᶠ s in 𝓝 t, EqOn (P.v s) (w₀-w) (closure D.carrier) := by
  filter_upwards [P.final_near ht] with s hs
  exact (D.lerayVelocity_id (P.field_fixed s) ((h₀.sub hw).congr hs).div).trans hs

theorem q_support (h₀ : D.SmoothSolenoidal w₀) (hw : D.SmoothSolenoidal w) :
    tsupport P.q ⊆ Ioo 0 1 := by
  intro t ht
  by_contra hn
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
  rcases not_and_or.mp hn with h|h
  · filter_upwards [P.initial_near (le_of_not_gt h)] with s hs
    exact D.lerayPressure_zero (P.field_fixed s) (h₀.congr hs).div
  · filter_upwards [P.final_near (le_of_not_gt h)] with s hs
    exact D.lerayPressure_zero (P.field_fixed s) ((h₀.sub hw).congr hs).div

end ReturnMotion.Material

end NavierStokes.Domain
