module

public import NavierStokes.Layers.CollarJacobian

/-! # Transfer the divergence of a collar field to the wall

The auxiliary offset `a` shifts the profile but leaves the geometry at
the point of evaluation unchanged. This separates transport in the
collar from the first-derivative computation at the wall.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {x y : Point d} {r : ℝ}

def sample {E : Type*} (W : ℝ → Point d → E) (a : ℝ) (x : Point d) :=
  W (a + T.depth x) (T.foot x)

def layer (W : ℝ → Point d → Point d) (a : ℝ) (x : Point d) :=
  T.piola (T.depth x) (T.foot x) (T.sample W a x)

theorem sample_wall {E : Type*} (W : ℝ → Point d → E) (a : ℝ) (hy : y ∈ frontier D.carrier) :
    T.sample W a y = W a y := by
  rw [sample,T.depth_wall hy,T.foot_wall hy,add_zero]

theorem layer_wall (W : ℝ → Point d → Point d) (a : ℝ) (hy : y ∈ frontier D.carrier) :
    T.layer W a y = W a y := by
  rw [layer,T.sample_wall _ _ hy,T.depth_wall hy,T.piola_zero]
  rfl

theorem layer_eval (W : ℝ → Point d → Point d) (a : ℝ) (hr : |r| < T.radius)
    (hy : y ∈ frontier D.carrier) :
    T.layer W a (D.tubePoint r y) = T.piola r y (W (a+r) y) := by
  rw [layer,sample,T.depth_tubePoint hr hy,T.foot_tubePoint hr hy]

theorem sample_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : ℝ → Point d → E} {a : ℝ} (hx : x ∈ T.tube)
    (hw : ContDiffAt ℝ ∞ W.uncurry (a + T.depth x,T.foot x)) :
    ContDiffAt ℝ ∞ (T.sample W a) x :=
  hw.comp (f := fun z => (a + T.depth z,T.foot z)) x
    (((contDiffAt_const (c := a)).add (T.depth_smooth hx)).prodMk (T.foot_smooth hx))

theorem layer_smooth {W : ℝ → Point d → Point d} {a : ℝ} (hx : x ∈ T.tube)
    (hw : ContDiffAt ℝ ∞ W.uncurry (a + T.depth x,T.foot x)) :
    ContDiffAt ℝ ∞ (T.layer W a) x := by
  have hp := T.piola_smooth (T.wall_subset (T.foot_mem hx)) (r := T.depth x)
    (by rw [T.depth_wall (T.foot_mem hx),add_zero]; exact T.depth_lt hx)
  exact (hp.comp (f := fun z => (T.depth z,T.foot z)) x
    ((T.depth_smooth hx).prodMk (T.foot_smooth hx))).clm_apply (T.sample_smooth hx hw)

theorem layer_balance (W : ℝ → Point d → Point d) (a : ℝ) (hx : x ∈ T.tube) :
    T.jac (T.depth x) (T.foot x) • T.layer W a x =
      T.matrix (T.depth x) (T.foot x) (T.sample W a x) := by
  rw [layer,piola,smul_apply,smul_smul,
    mul_inv_cancel₀ (T.jac_wall_pos (T.depth_lt hx) (T.foot_mem hx)).ne',one_smul]

theorem shift_layer (W : ℝ → Point d → Point d) (hx : x ∈ T.tube)
    (hr : |r + T.depth x| < T.radius) :
    T.jac r x • T.layer W 0 (T.shift r x) = T.matrix r x (T.layer W r x) := by
  have hy := T.foot_mem hx
  have ht : |T.depth x + T.depth (T.foot x)| < T.radius := by
    rw [T.depth_wall hy,add_zero]; exact T.depth_lt hx
  have es : T.shift (T.depth x) (T.foot x) = x := by
    rw [T.shift_wall _ hy,T.tubePoint_coords hx]
  have ej := T.jac_add (T.wall_subset hy) ht r
  have em := T.matrix_add (T.wall_subset hy) ht r
  rw [es] at ej em
  apply (smul_right_injective (M := Point d) (T.jac_wall_pos (T.depth_lt hx) hy).ne')
  dsimp only
  rw [smul_smul,mul_comm,ej,← map_smul,T.layer_balance _ _ hx,
    ← ContinuousLinearMap.comp_apply,em]
  have hb := T.layer_balance W 0 (T.shift_mem hx hr)
  rwa [sample,T.depth_shift hx hr,T.foot_shift hx hr,zero_add] at hb

theorem div_layer_wall {W : ℝ → Point d → Point d} (hr : |r| < T.radius)
    (hy : y ∈ frontier D.carrier) (hw : ContDiffAt ℝ ∞ W.uncurry (r,y)) :
    T.jac r y * Piola.div (T.layer W 0) (D.tubePoint r y) = Piola.div (T.layer W r) y := by
  have hx := T.wall_subset hy
  have hh : |r + T.depth y| < T.radius := by rwa [T.depth_wall hy,add_zero]
  have hu : ContDiffAt ℝ ∞ (T.layer W r) y :=
    T.layer_smooth hx (by rwa [T.depth_wall hy,add_zero,T.foot_wall hy])
  have hv : ContDiffAt ℝ ∞ (T.layer W 0) (T.shift r y) :=
    T.layer_smooth (T.shift_mem hx hh) (by
      rwa [T.depth_shift hx hh,T.foot_shift hx hh,T.depth_wall hy,add_zero,zero_add,T.foot_wall hy])
  have he : ∀ᶠ z in 𝓝 y, (fderiv ℝ (T.shift r) z).det • T.layer W 0 (T.shift r z) =
      fderiv ℝ (T.shift r) z (T.layer W r z) := by
    filter_upwards [T.shift_eventually hx hh] with z hz
    rw [T.shift_deriv r hz.1]
    exact T.shift_layer W hz.1 hz.2
  have ht := Piola.transport (T.shift_smooth r hx) (hu.differentiableAt (by simp))
    (hv.differentiableAt (by simp)) (T.matrix (-r) (T.shift r y))
    (by rw [T.shift_deriv r hx]; exact T.matrix_inv_right hx hh)
    (by rw [T.shift_deriv r hx]; exact T.matrix_inv_left hx hh) he
  rwa [T.shift_deriv r hx,T.shift_wall r hy] at ht

end NavierStokes.Domain.TubeWidth
