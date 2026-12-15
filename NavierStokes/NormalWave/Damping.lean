module

public import NavierStokes.NormalWave.Jets
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Powers times a decaying exponential on the entire real line

The auxiliary cutoff acts only on positive arguments. Thus the
extension of a volume defect is small on both sides of the wall.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ℝ} {k : ℕ} {x : E}

theorem jet_scale {𝕂 : Type*} [RCLike 𝕂] [NormedSpace 𝕂 F] [SMulCommClass ℝ 𝕂 F]
    {f : E → F} (hf : ContDiffAt ℝ ∞ f x) (h : JetBound k f x A) (c : 𝕂) :
    JetBound k (fun z => c • f z) x (‖c‖ * A) := by
  intro i hi
  change ‖iteratedFDeriv ℝ i (c • f) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (by simp)),norm_smul]
  exact mul_le_mul_of_nonneg_left (h _ hi) (norm_nonneg _)

def moment (m : ℕ) (t : ℝ) := t^m * Real.exp t

theorem moment_smooth (m : ℕ) : ContDiff ℝ ∞ (moment m) :=
  (contDiff_id.pow _).mul Real.contDiff_exp

theorem moment_deriv (m : ℕ) :
    deriv (moment m) = fun t => m * moment (m-1) t + moment m t := by
  funext t
  have h := ((hasDerivAt_pow m t).mul (Real.hasDerivAt_exp t)).deriv
  change deriv ((fun x : ℝ => x^m) * Real.exp) t = _
  rw [h]
  unfold moment
  ring

theorem moment_bound (m : ℕ) {t : ℝ} (ht : t ≤ 0) :
    ‖moment m t‖ ≤ (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [moment,norm_mul,norm_pow,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_eq_abs,abs_of_nonpos ht,mul_comm,← neg_neg t,
    Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),neg_neg]
  exact (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (-t) (neg_nonneg.mpr ht) m)

theorem moment_jet (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ 0, JetBound k (moment m) t C := by
  induction k generalizing m with
  | zero =>
    exact ⟨m.factorial,by positivity,fun _ ht => JetBound.zero (moment_bound m ht)⟩
  | succ k ih =>
    obtain ⟨A,hA,ha⟩ := ih (m-1)
    obtain ⟨B,hB,hb⟩ := ih m
    refine ⟨max (m.factorial : ℝ) (‖(m:ℝ)‖ * A + B),by positivity,fun t ht =>
      JetBound.succ ((moment_bound _ ht).trans (le_max_left ..)) ?_⟩
    rw [moment_deriv]
    have h := jet_scale (moment_smooth _).contDiffAt (ha _ ht) (m:ℝ)
    exact (h.add (hb _ ht) ((moment_smooth (m-1)).contDiffAt.const_smul (m:ℝ))
      (moment_smooth _).contDiffAt).mono (le_max_right ..)

def damped (m : ℕ) (x : ℝ) := Real.smoothTransition (2-x) * moment m x

theorem damped_smooth (m : ℕ) : ContDiff ℝ ∞ (damped m) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul (moment_smooth m)

theorem damped_left (m : ℕ) {x : ℝ} (hx : x ≤ 1) : damped m x = moment m x := by
  rw [damped,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2-x),one_mul]

theorem damped_bound (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, JetBound k (damped m) t C := by
  obtain ⟨A,hA,ha⟩ := moment_jet k m
  obtain ⟨B,_,hb⟩ := jet_near (isCompact_Icc (a := (0:ℝ)) (b := 2))
    (Eventually.of_forall fun _ => (damped_smooth m).contDiffAt) k
  refine ⟨max A B,hA.trans (le_max_left ..),fun t => ?_⟩
  rcases lt_or_ge t 0 with ht|ht
  · refine ((ha t ht.le).mono (le_max_left ..)).congr ?_
    filter_upwards [gt_mem_nhds (ht.trans zero_lt_one)] with y hy
    exact (damped_left m hy.le).symm
  rcases le_or_gt t 2 with he|he
  · exact ((hb.filter_mono (nhds_le_nhdsSet (show t ∈ Icc (0:ℝ) 2 from
      ⟨ht,he⟩))).self_of_nhds).mono (le_max_right ..)
  refine ((jet_zero k t).mono (hA.trans (le_max_left ..))).congr ?_
  filter_upwards [lt_mem_nhds he] with y hy
  rw [damped,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le),zero_mul]

end NavierStokes.NormalWave
