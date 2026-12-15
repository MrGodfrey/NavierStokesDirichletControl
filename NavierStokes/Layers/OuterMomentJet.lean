module

public import NavierStokes.Layers.InnerSource
public import NavierStokes.Layers.FourierSlip
public import NavierStokes.Layers.OuterCancel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Tangential values and derivatives of the leading wall signals -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.SlipFamily

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B Q : Set (Point d)} {ε κ t θ z : ℝ} {x : Point d}
  (S : D.SlipFamily B (Ioo 0 ε) κ) (T : D.TubeWidth)
  (A : ∀ i, (S.mode i).Ambient)


theorem sum_coord {ι : Type} [Fintype ι] (F : ι → Point d) (i : Fin d) :
    (∑ j, F j) i = ∑ j, F j i := by
  rw [← axis_inner,sum_inner]
  simp only [axis_inner]

theorem inner_coord (v w : Point d) :
    ⟪v,w⟫ = ∑ i, v i * w i := by
  conv_lhs => rw [← sum_axis v,sum_inner]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left,real_inner_comm,axis_inner]

theorem deriv_tangent (hx : x ∈ frontier D.carrier) {v : Point d}
    (hv : ⟪D.normal x,v⟫ = 0) (L : Point d →L[ℝ] Point d) (i : Fin d) :
    L v i = ∑ j, v j * L (D.wallAxis j x) i := by
  have h : ∑ j, v j • D.wallAxis j x = v := by
    rw [real_inner_comm,inner_coord] at hv
    simp only [wallAxis,D.normalExtension_eq hx,smul_sub,Finset.sum_sub_distrib,
      sum_axis,← mul_smul,← Finset.sum_smul,hv,zero_smul,sub_zero]
  conv_lhs => rw [← h,map_sum,sum_coord]
  simp only [map_smul,PiLp.smul_apply,smul_eq_mul]

theorem wall_deriv (hx : x ∈ frontier D.carrier) {F : Point d → Point d}
    (hF : ContDiff ℝ ∞ F) (j i : Fin d) :
    fderiv ℝ F x (D.wallAxis j x) i = D.wallDiff j (fun y => F y i) x := by
  have he : HasFDerivAt (fun y => F y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i ∘L fderiv ℝ F x) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      (hF.differentiable (by simp) x).hasFDerivAt
  rw [wallDiff,he.hasFDerivWithinAt.fderivWithin
    (D.uniqueDiffOn_closure _ (frontier_subset_closure hx))]
  rfl

theorem mode_deriv (hx : x ∈ frontier D.carrier) {F : Point d → Point d}
    (hF : ContDiff ℝ ∞ F) {l : Fin S.count} (he : EqOn F ((S.mode l).U t) (frontier D.carrier))
    (j i : Fin d) :
    fderiv ℝ F x (D.wallAxis j x) i = S.modeDiff t x j i l := by
  rw [wall_deriv hx hF]
  exact wallDiff_congr (contDiffOn_euclidean.mp hF.contDiffOn i)
    (((S.mode l).smooth i).spatial t)
    (fun y hy => congrArg (fun v : Point d => v i) (he hy)) j hx

theorem amplitudeDiv (hx : x ∈ frontier D.carrier) (l : Fin S.count) :
    D.surfaceDiv (S.amplitudeLift T l t) x = ∑ j, S.modeDiff t x j j l := by
  apply Finset.sum_congr rfl
  intro j _
  exact S.mode_deriv hx (flow_slice (S.amplitudeLift_smooth T l) t)
    (fun _ hy => T.traceLift_wall _ hy) j j

def wallSignal (u : Fin S.count → ℂ) (t θ : ℝ) (x : Point d) :=
  ∑ l, wave (S.n l) (u l) θ • (S.mode l).U t x

structure Matches (t θ : ℝ) (u : Fin S.count → ℂ) (V : Point d → Point d) : Prop where
  smooth : ContDiff ℝ ∞ V
  eq : EqOn V (S.wallSignal u t θ) (frontier D.carrier)

namespace Matches

variable {S} {u v : Fin S.count → ℂ} {V W : Point d → Point d}

theorem tangent (h : S.Matches t θ u V) (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,V x⟫ = 0 := by
  rw [h.eq hx,wallSignal,inner_sum]
  simp only [real_inner_smul_right,fun l => ((S.mode l).generated.spatial t).tangent x hx,
    mul_zero,Finset.sum_const_zero]

theorem value (h : S.Matches t θ u V) (hx : x ∈ frontier D.carrier) (i : Fin d) :
    V x i = Layers.signal S.n u (S.modeValue t x i) θ := by
  rw [h.eq hx,wallSignal,sum_coord]
  simp [Layers.signal,modeValue,mul_comm]

theorem add (h : S.Matches t θ u V) (k : S.Matches t θ v W) :
    S.Matches t θ (u+v) (V+W) := by
  refine ⟨h.smooth.add k.smooth,fun y hy => ?_⟩
  rw [Pi.add_apply,h.eq hy,k.eq hy]
  simp [wallSignal,wave,add_mul,add_smul,Finset.sum_add_distrib]

include T in
theorem deriv (h : S.Matches t θ u V) (hx : x ∈ frontier D.carrier) (j i : Fin d) :
    fderiv ℝ V x (D.wallAxis j x) i = Layers.signal S.n u (S.modeDiff t x j i) θ := by
  let F := fun l => S.amplitudeLift T l t
  have hF (l) : ContDiff ℝ ∞ (F l) := flow_slice (S.amplitudeLift_smooth T l) t
  let b := fun l => wave (S.n l) (u l) θ
  let R := fun y => ∑ l, b l • F l y
  have hR : ContDiff ℝ ∞ R := ContDiff.sum (fun l _ => (hF l).const_smul (b l))
  have he : EqOn V R (frontier D.carrier) := by
    intro y hy
    rw [h.eq hy]
    simp [R,F,b,amplitudeLift,T.traceLift_wall _ hy,wallSignal]
  have hm := wallDiff_congr (D := D) (contDiffOn_euclidean.mp h.smooth.contDiffOn i)
    (contDiffOn_euclidean.mp hR.contDiffOn i)
    (fun y hy => congrArg (fun v : Point d => v i) (he hy)) j hx
  rw [wall_deriv hx h.smooth,hm,← wall_deriv hx hR]
  have hd (l) := (hF l).differentiable (by simp) x
  change fderiv ℝ (fun y => ∑ l, (b l • F l) y) x (D.wallAxis j x) i = _
  rw [fderiv_fun_sum (A := fun l => b l • F l) (fun l _ => (hd l).const_smul _),
    sum_apply,sum_coord]
  apply Finset.sum_congr rfl
  intro l _
  rw [fderiv_const_smul (hd l),smul_apply,PiLp.smul_apply,smul_eq_mul,
    S.mode_deriv hx (hF l) (l := l) (t := t) (fun _ hy => T.traceLift_wall _ hy),mul_comm]

include T in
theorem advect (h : S.Matches t θ u V) (hx : x ∈ frontier D.carrier) (i : Fin d) :
    fderiv ℝ V x (V x) i = ∑ j, Layers.signal S.n u (S.modeValue t x j) θ *
      Layers.signal S.n u (S.modeDiff t x j i) θ := by
  rw [deriv_tangent hx (h.tangent hx)]
  exact Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) (h.value hx j) (h.deriv T hx j i)

end Matches

end NavierStokes.Domain.SlipFamily
