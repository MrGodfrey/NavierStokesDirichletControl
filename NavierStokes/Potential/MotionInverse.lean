module

public import NavierStokes.Potential.MotionWindows

/-! # The return diffeomorphism and its inverse on the closed domain -/

@[expose] public section

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain.ReturnMotion

variable {d : ℕ} {D : Domain d} {B C K : Set (Point d)}
  (M : D.ReturnMotion B C K) {x : Point d}

def back (t : ℝ) : Point d → Point d := M.generated.wall.evolve t 0

theorem back_smooth :
    ContDiffOn ℝ ∞ (Function.uncurry M.back) (univ ×ˢ closure D.carrier) :=
  M.generated.wall.smooth_evolve.comp
    (contDiffOn_fst.prodMk (contDiffOn_const.prodMk contDiffOn_snd))
    (fun _ hp => ⟨mem_univ _,mem_univ _,hp.2⟩)

theorem back_maps (t : ℝ) : MapsTo (M.back t) (closure D.carrier) (closure D.carrier) :=
  fun x hx => (M.generated.wall.flow t).stays x hx 0

theorem back_wall (t : ℝ) : MapsTo (M.back t) (frontier D.carrier) (frontier D.carrier) :=
  fun _ hx => M.generated.wall.wall t 0 hx

theorem back_inside (t : ℝ) : MapsTo (M.back t) D.carrier D.carrier :=
  fun _ hx => M.generated.wall.interior t 0 hx

theorem back_forward (t : ℝ) (hx : x ∈ closure D.carrier) : M.back t (M.X t x) = x := by
  rw [M.flow.eq_evolve M.generated.wall t hx]
  exact M.generated.wall.undo 0 t hx

theorem forward_back (t : ℝ) (hx : x ∈ closure D.carrier) : M.X t (M.back t x) = x := by
  rw [M.flow.eq_evolve M.generated.wall t (M.back_maps t hx)]
  exact M.generated.wall.undo t 0 hx

theorem X_smooth (t : ℝ) : ContDiffOn ℝ ∞ (M.X t) (closure D.carrier) :=
  (M.flow.smooth M.generated.wall).comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hx => ⟨mem_univ _,hx⟩)

theorem back_fixed (t : ℝ) : ContDiffOn ℝ ∞ (M.back t) (closure D.carrier) :=
  M.generated.wall.smooth_fixed t 0

/-- The spatial differential, defined intrinsically up to the wall. -/
def DX (t : ℝ) (x : Point d) := fderivWithin ℝ (M.X t) (closure D.carrier) x

def DB (t : ℝ) (x : Point d) := fderivWithin ℝ (M.back t) (closure D.carrier) x

theorem spatial_diff_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Point d → E}
    (h : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ closure D.carrier)) :
    ContDiffOn ℝ ∞ (fun p : SpaceTime d => fderivWithin ℝ (F p.1) (closure D.carrier) p.2)
      (univ ×ˢ closure D.carrier) := by
  have hu := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod D.uniqueDiffOn_closure
  apply ((h.fderivWithin hu (by simp : ∞ + 1 ≤ ∞)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ (Point d)))).congr
  rintro ⟨t,x⟩ hx
  have hd : HasFDerivAt (fun y : Point d => (t,y))
      (ContinuousLinearMap.inr ℝ ℝ (Point d)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) (x := x))
  exact ((h.differentiableOn (by simp) (t,x) hx).hasFDerivWithinAt.comp x
    hd.hasFDerivWithinAt (s := closure D.carrier) (fun _ hy => ⟨hx.1,hy⟩)).fderivWithin
      (D.uniqueDiffOn_closure x hx.2)

theorem DX_smooth : ContDiffOn ℝ ∞ (Function.uncurry M.DX) (univ ×ˢ closure D.carrier) :=
  spatial_diff_smooth (M.flow.smooth M.generated.wall)

theorem DB_smooth : ContDiffOn ℝ ∞ (Function.uncurry M.DB) (univ ×ˢ closure D.carrier) :=
  spatial_diff_smooth M.back_smooth

theorem DB_DX (t : ℝ) (hx : x ∈ closure D.carrier) :
    (M.DB t (M.X t x)).comp (M.DX t x) = ContinuousLinearMap.id ℝ (Point d) := by
  have hm : MapsTo (M.X t) (closure D.carrier) (closure D.carrier) :=
    fun y hy => M.flow.stays y hy t
  have he : EqOn (M.back t ∘ M.X t) id (closure D.carrier) := fun _ hy => M.back_forward t hy
  have hu := D.uniqueDiffOn_closure x hx
  exact (fderivWithin_comp x ((M.back_fixed t).differentiableOn (by simp) _ (hm hx))
    ((M.X_smooth t).differentiableOn (by simp) _ hx) hm hu).symm.trans
      ((fderivWithin_congr' he hx).trans (fderivWithin_id hu))

theorem DX_DB (t : ℝ) (hx : x ∈ closure D.carrier) :
    (M.DX t (M.back t x)).comp (M.DB t x) = ContinuousLinearMap.id ℝ (Point d) := by
  have he : EqOn (M.X t ∘ M.back t) id (closure D.carrier) := fun _ hy => M.forward_back t hy
  have hu := D.uniqueDiffOn_closure x hx
  exact (fderivWithin_comp x ((M.X_smooth t).differentiableOn (by simp) _ (M.back_maps t hx))
    ((M.back_fixed t).differentiableOn (by simp) _ hx) (M.back_maps t) hu).symm.trans
      ((fderivWithin_congr' he hx).trans (fderivWithin_id hu))

theorem stationary {s : ℝ} (hs : s ∉ tsupport M.U) :
    ∀ᶠ t in 𝓝 s, EqOn (M.X t) (M.X s) (closure D.carrier) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp hs)
  filter_upwards [ball_mem_nhds s hr] with t ht x hx
  apply isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s r).isPreconnected
    (f := fun u => M.X u x) (fun u _ => (M.flow.deriv x hx u).differentiableAt.differentiableWithinAt)
    _ ht (mem_ball_self hr)
  intro u hu
  have he : M.U u = 0 := hb hu
  rw [(M.flow.deriv x hx u).deriv,he]
  rfl

theorem start : ∀ᶠ t in 𝓝 0, EqOn (M.X t) id (closure D.carrier) :=
  (M.stationary (s := 0) (fun h => (M.support h).1.false)).mono fun _ ht _ hx =>
    (ht hx).trans (M.flow.initial _ hx)

theorem finish : ∀ᶠ t in 𝓝 1, EqOn (M.X t) id (closure D.carrier) :=
  (M.stationary (s := 1) (fun h => (M.support h).2.false)).mono fun _ ht =>
    ht.trans M.returns

end NavierStokes.Domain.ReturnMotion
