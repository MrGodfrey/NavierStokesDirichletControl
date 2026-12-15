module

public import NavierStokes.Linear.SmoothingSize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Slow amplitude derivatives for the physical wave family -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain

open scoped ContDiff
namespace Smoothing

open Stress Stress.Line Stress.Smooth
variable {n : ℕ} {D : Domain n} {Q : Set (Point n)} {j : Fin n}
    {I J : Set ℝ} {a h : ℝ} {χ : Smooth ℝ}

open Stress.Osc
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b A B R : ℝ} {k d : ℕ} {ι : Type} [Fintype ι]

theorem Full.lower {f : SpaceTime n → E} (hb : Full d f A) (h : k ≤ d) :
    Full k f A := fun z => (hb z).lower h

theorem Full.time {f : SpaceTime n → E} (hb : Full k f A) (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (x : Point n) : JetBound k (fun s => f (s,x)) t A := by
  let P := ContinuousLinearMap.inl ℝ ℝ (Point n)
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun y => by simp [P,Prod.norm_def]
  let G := fun z : SpaceTime n => f ((0,x) + z)
  have hg : ContDiff ℝ ∞ G := hf.comp (contDiff_const.add contDiff_id)
  have he : (fun s => f (s,x)) = G ∘ P := by funext s; simp [P,G]
  intro l hl
  rw [he,P.iteratedFDeriv_comp_right hg _ (by simp : (l : ℕ∞ω) ≤ ∞)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hP)) ?_
  unfold G
  rw [iteratedFDeriv_comp_add_left]
  simpa [P] using hb (t,x) l hl

theorem Full.direction {f : Smooth (SpaceTime n)} (hb : Full (k+1) f.val A)
    (y : SpaceTime n) (hy : ‖y‖ = 1) : Full k (Smooth.D y f).val A := by
  intro z l hl
  refine (norm_iteratedFDeriv_clm_apply_const (f := fderiv ℝ f.val)
    (c := y) (((regular f).fderiv_right (by simp : ∞+1 ≤ ∞)).contDiffAt)
    (x := z) (n := l) (by simp)).trans ?_
  rw [hy,one_mul,norm_iteratedFDeriv_fderiv]
  exact hb z _ (Nat.succ_le_succ hl)

theorem Full.spatial {f : Smooth (SpaceTime n)} (hb : Full (k+1) f.val A)
    (i : Fin n) : Full k ((spatialAxes n).d i f).val A :=
  hb.direction _ (by simp [spatialAxes,Prod.norm_def])

theorem Full.total {F : ι → Smooth (SpaceTime n)}
    (hb : ∀ i, Full k (F i).val A) :
    Full k (∑ i, F i).val (Fintype.card ι * A) := by
  have he : (∑ i, F i).val = fun z => ∑ i, (F i).val z := by
    funext z
    exact map_sum (ev z) F _
  rw [he]
  intro z l hl
  rw [iteratedFDeriv_fun_sum_apply (f := fun i => (F i).val)
    (fun i _ => (regular (F i)).contDiffAt.of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i z l hl)

theorem Full.heat {f : Smooth (SpaceTime n)} (hb : Full (k+2) f.val A) :
    Full k (scalarHeat f).val (A+n*A) := by
  have ht : Full k (Osc.dt n f).val A :=
    (hb.lower (Nat.le_succ (k+1))).direction _ (by simp [Prod.norm_def])
  have hl := Full.total fun i => (hb.spatial i).spatial i
  rw [Fintype.card_fin] at hl
  intro z
  exact (ht z).sub (hl z) (regular _).contDiffAt (regular _).contDiffAt

theorem Full.axis_pulse {f : Smooth (SpaceTime n)} (hb : Full k f.val A) (i : Fin n) :
    Full k (pulse i f).uncurry A := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun t => by
    change ‖t • axis i‖ ≤ _
    simp [norm_smul,axis]
  intro z
  exact ((hb z).map (regular f).contDiffAt L).mono (mul_le_of_le_one_left (hb z).nonneg hL)

omit [Fintype ι] in
theorem wave_jets {W : ι → Wave D (Ioo a b) Q j} (hw : ∀ i, WaveBounds d (W i) A R)
    (hk : k+2 ≤ d) (ha : 0 ≤ A) (hb : A+n*A ≤ B) : WaveJets W k B B := by
  have h : A ≤ B := (le_add_of_nonneg_right (by positivity)).trans hb
  refine ⟨fun i t _ x _ => ?_,fun i t _ x _ => ?_,fun i t _ x _ => ?_⟩
  · exact ((((hw i).input.lower hk).heat.axis_pulse j).mono hb).time (pulse_smooth _ _) t x
  · exact ((((hw i).input.lower ((Nat.le_succ _).trans hk)).axis_pulse j).mono h).time
      (pulse_smooth _ _) t x
  · exact (((hw i).velocity.lower (show 1 ≤ d by omega)).mono h).time (W i).smooth t x

end Smoothing
end NavierStokes.Linear
