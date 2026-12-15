module

public import NavierStokes.Three.Compact
public import NavierStokes.Stress.RotationStress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From coordinate growth to full and time-only differential bounds -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Linear Linear.Smoothing Stress Stress.Smooth Stress.Line

variable {D : Domain 3} {Q : Set (Point 3)} {I J : Set ℝ}
  {a h N B M : ℝ} {k m : ℕ} {χ : Smooth ℝ}


variable {ι E F : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem synth_jet (w : ι → F) {f : ι → E → ℝ} {g : E → F} {x : E}
    (hg : ∀ y, g y = ∑ i, f i y • w i)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {C : ι → ℝ}
    (hb : ∀ i, JetBound k (f i) x (C i)) :
    JetBound k g x (∑ i, ‖ContinuousLinearMap.toSpanSingleton ℝ (w i)‖ * C i) := by
  let L := fun i => ContinuousLinearMap.toSpanSingleton ℝ (w i)
  have he : g = fun y => ∑ i, (L i ∘ f i) y := funext hg
  rw [he]
  intro l hl
  rw [iteratedFDeriv_fun_sum_apply (f := fun i => L i ∘ f i)
    (fun i _ => ((L i).contDiff.comp (hf i)).contDiffAt.of_le (by simp))]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (hb i).map (hf i).contDiffAt (L i) l hl)

abbrev Proto := Smooth (SpaceTime 3)

def diff3 := (spatialAxes 3).spacetimeD (1,0)

def Profile (m : ℕ) (f : ℝ → Proto) : Prop :=
  ∀ js, Growth ev (m + order spatialWeight js) (fun N => mixed diff3 js (f N))

def coframe : Option (Fin 3) → SpaceTime 3 →L[ℝ] ℝ
  | none => ContinuousLinearMap.fst ℝ _ _
  | some i => (spatialAxes 3).coord i

private theorem frame_expansion (f : Proto) (x : SpaceTime 3) :
    fderiv ℝ f.val x = ∑ i, (diff3 i f).val x • coframe i := by
  apply ContinuousLinearMap.ext
  intro u
  have he : u = u.1 • ((1,0) : SpaceTime 3) + ∑ i, u.2 i • ((0,axis i) : SpaceTime 3) := by
    let L := ContinuousLinearMap.inr ℝ ℝ (Point 3)
    have h := congrArg L (sum_axis u.2)
    rw [map_sum] at h
    simp only [map_smul] at h
    change u = u.1 • ((1,0) : SpaceTime 3) + ∑ i, u.2 i • L (axis i)
    rw [h]
    simp [L]
  rw [Fintype.sum_option,add_apply,sum_apply,
    smul_apply,smul_eq_mul]
  conv_lhs => rw [he,map_add,map_sum,map_smul,smul_eq_mul]
  apply congrArg₂ (· + ·)
  · exact mul_comm _ _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_comm _ _

variable {f : ℝ → Proto}

theorem Profile.derivative (h : Profile m f) (i : Option (Fin 3)) :
    Profile (m+spatialWeight i) (fun N => diff3 i (f N)) := by
  intro js
  rw [add_assoc]
  exact h (i :: js)

theorem Profile.base (h : Profile m f) : Growth ev m f :=
  h []

theorem Profile.full (h : Profile m f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → Full k (f N).val (C*N^(m+k)) := by
  induction k generalizing m f with
  | zero =>
    obtain ⟨C,hC,hb⟩ := h.base
    exact ⟨C,hC,fun N hn z => JetBound.zero (hb N hn z)⟩
  | succ k ih =>
    obtain ⟨A,hA,ha⟩ := h.base
    choose C hC hc using fun i => ih (h.derivative i)
    let b := fun i => ‖ContinuousLinearMap.toSpanSingleton ℝ (coframe i)‖ * C i
    have hb : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg (ContinuousLinearMap.toSpanSingleton ℝ (coframe i))) (hC i)
    refine ⟨A+∑ i, b i,add_nonneg hA hb,?_⟩
    intro N hn z
    have hn' := zero_le_one.trans hn
    have hh (i) : Full k (diff3 i (f N)).val (C i * N^(m+(k+1))) := by
      refine (hc i N hn).mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn ?_) (hC i))
      cases i <;> simp only [spatialWeight] <;> omega
    have hg := synth_jet coframe (frame_expansion (f N)) (fun i => regular (diff3 i (f N)))
      (fun i => hh i z)
    rintro (_|l) hl
    · rw [norm_iteratedFDeriv_zero]
      exact (ha N hn z).trans (mul_le_mul (le_add_of_nonneg_right hb)
        (pow_le_pow_right₀ hn (by omega)) (pow_nonneg hn' _) (add_nonneg hA hb))
    rw [← norm_iteratedFDeriv_fderiv]
    refine (hg l (Nat.le_of_succ_le_succ hl)).trans ?_
    simp_rw [← mul_assoc,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (pow_nonneg hn' _)

theorem Profile.time (h : Profile m f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ t x,
      JetBound k (fun s => (f N).val (s,x)) t (C*N^m) := by
  induction k generalizing f with
  | zero =>
    obtain ⟨C,hC,hb⟩ := h.base
    exact ⟨C,hC,fun N hn t x => JetBound.zero (hb N hn (t,x))⟩
  | succ k ih =>
    obtain ⟨A,hA,ha⟩ := h.base
    obtain ⟨C,hC,hc⟩ := ih (f := fun N => diff3 none (f N)) (h.derivative none)
    refine ⟨A+C,add_nonneg hA hC,?_⟩
    intro N hn t x
    have hn' := zero_le_one.trans hn
    refine JetBound.succ ((ha N hn (t,x)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hC) (pow_nonneg hn' _))) ?_
    have he : deriv (fun s => (f N).val (s,x)) = fun s => (diff3 none (f N)).val (s,x) :=
      funext fun s => (Osc.atTime_dt (f N) s x).deriv
    rw [he]
    exact (hc N hn t x).mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA)
      (pow_nonneg hn' _))

end NavierStokes.Three
