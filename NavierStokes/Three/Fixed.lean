module

public import NavierStokes.Three.Force
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Bounds for the fixed spatial shapes and their multiplication by the slow amplitudes. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Stress Stress.Line Stress.Osc

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem pull_one {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (L : F →L[ℝ] E) (hL : ‖L‖ ≤ 1)
    (hb : ∀ x, JetBound k f x A) (x : F) : JetBound k (f ∘ L) x A := by
  intro j hj
  rw [L.iteratedFDeriv_comp_right hf _ (by simp : (j : ℕ∞ω) ≤ ∞)]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hL)).trans (hb _ j hj))

theorem scale_jet {f : Smooth ℝ} {t : ℝ} (hf : JetBound k f.val t A) (y : Point 3) :
    JetBound k (fun s => f.val s • y) t (‖y‖*A) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ y
  have hl : ‖L‖ ≤ ‖y‖ := L.opNorm_le_bound (norm_nonneg _) fun s => by
    change ‖s • y‖ ≤ _
    rw [norm_smul,mul_comm]
  exact (hf.map f.regular.contDiffAt L).mono (mul_le_mul_of_nonneg_right hl hf.nonneg)

theorem pulse_jet_at {f : Smooth (SpaceTime 3)} {t : ℝ} {x : Point 3}
    (hf : JetBound k (fun s => f.val (s,x)) t A) :
    JetBound k (fun s => Smoothing.pulse 2 f s x) t A := by
  let g : Smooth ℝ := ⟨fun s => f.val (s,x), f.regular.comp (contDiff_id.prodMk contDiff_const)⟩
  refine (scale_jet (f := g) hf (axis 2)).mono ?_
  simp [axis]

structure Fixed (M : Exterior D Q ι) (T : D.TubeWidth) (k : ℕ) (C : ℝ) : Prop where
  large : 1 ≤ C
  spatial : ∀ δ ∈ Ioc 0 1, ∀ i, ∀ x ∈ closure D.carrier, ‖M.base T δ i x‖ ≤ C
  input : ∀ {B : ℝ} {α : ι → Smooth ℝ} (i : ι × Bool),
    (∀ t, JetBound k (α i.1).val t B) → Full k (M.amplitude α i).val (C*B)

variable [Fintype ι] (M : Exterior D Q ι) (T : D.TubeWidth)

theorem Exterior.fixed (k : ℕ) : ∃ C, Fixed M T k C := by
  choose u hU using fun i => D.compact_closure.exists_bound_of_continuousOn
    (M.smooth i).continuous.continuousOn
  choose v hV using fun i => D.compact_closure.exists_bound_of_continuousOn
    (grad_cont (M.ψ_smooth T i)).continuousOn
  choose w hw hW using fun i => (M.H i).hasCompactSupport.exists_bound_iteratedFDeriv
    (M.H i).contDiff k
  let f := fun i => |u i| + |v i| + 2^k * w i
  have hf (i) : 0 ≤ f i := by unfold f; have := hw i; positivity
  let C := 1 + ∑ i, f i
  have hc : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hf i)
  have hm (i) : f i ≤ C :=
    (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨C,hc,?_,?_⟩
  · intro δ hd i x hx
    rw [base,Pi.add_apply,Pi.smul_apply]
    apply (norm_add_le _ _).trans
    refine le_trans (add_le_add ((hU i x hx).trans (le_abs_self _)) ?_) (le_trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (hw i))) (hm i))
    rw [norm_smul,Real.norm_of_nonneg hd.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hd.2).trans ((hV i x hx).trans (le_abs_self _))
  intro B α i ha
  let L := ContinuousLinearMap.fst ℝ ℝ (Point 3)
  let P := ContinuousLinearMap.snd ℝ ℝ (Point 3)
  let a : Smooth (SpaceTime 3) := ⟨(α i.1).val ∘ L,(α i.1).regular.comp L.contDiff⟩
  let b : Smooth (SpaceTime 3) := ⟨(M.H i) ∘ P,(M.H i).contDiff.comp P.contDiff⟩
  have ha' : Full k a.val B := pull_one (α i.1).regular L
    (L.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact norm_fst_le _) ha
  have hb' : Full k b.val (w i) := pull_one (M.H i).contDiff P
    (P.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact norm_snd_le _)
    (fun x j hj => hW i j hj x)
  refine (ha'.mul hb').mono ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (by positivity :
    0 ≤ |u i| + |v i|)).trans (hm i)) (ha 0).nonneg

end NavierStokes.Three
