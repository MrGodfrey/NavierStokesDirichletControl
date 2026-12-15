module

public import NavierStokes.NormalWave.Damping
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Globally bounded damped waves

Extending the residual independently of the potential avoids an
exponentially growing factor outside the fluid.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Complex

def spin (t : ℝ) := exp (ofRealCLM t * I)

theorem spin_smooth : ContDiff ℝ ∞ spin := (ofRealCLM.contDiff.mul contDiff_const).cexp

theorem spin_deriv : deriv spin = fun z => I • spin z := by
  funext t
  have h := (((hasDerivAt_id' (t:ℂ)).mul_const I).cexp).comp_ofReal
  change deriv (fun y : ℝ => exp ((y:ℂ)*I)) t = _
  simpa [spin] using h.deriv.trans (by rw [one_mul,mul_comm])

theorem spin_bound (k : ℕ) (t : ℝ) : JetBound k spin t 1 := by
  have hb : ‖spin t‖ ≤ 1 := by simp [spin,norm_exp]
  induction k with
  | zero => exact JetBound.zero hb
  | succ k ih =>
    refine JetBound.succ hb ?_
    rw [spin_deriv]
    simpa only [norm_I,one_mul] using jet_scale spin_smooth.contDiffAt ih I

def damping (m : ℕ) (z : ℂ) := ofRealCLM (damped m (reCLM z)) * spin (imCLM z)

theorem damping_smooth (m : ℕ) : ContDiff ℝ ∞ (damping m) :=
  (ofRealCLM.contDiff.comp ((damped_smooth m).comp reCLM.contDiff)).mul
    (spin_smooth.comp imCLM.contDiff)

theorem damping_eq (m : ℕ) {z : ℂ} (hz : z.re ≤ 1) :
    damping m z = (z.re : ℂ)^m * exp z := by
  have he := congrArg exp (re_add_im z)
  rw [exp_add,← ofReal_exp] at he
  simp only [damping,ofRealCLM_apply,reCLM_apply,imCLM_apply,damped_left m hz,moment,
    ofReal_mul,ofReal_pow,spin]
  rw [← he,mul_assoc]

theorem jet_linear {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {x : G} {k : ℕ} {A : ℝ} (L : G →L[ℝ] E) (hL : ‖L‖ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (h : JetBound k f (L x) A) : JetBound k (f ∘ L) x A := by
  intro j hj
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  exact ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _)
      (by rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hL))).trans (h _ hj)

theorem damping_bound (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, JetBound k (damping m) z C := by
  obtain ⟨A,hA,ha⟩ := damped_bound k m
  refine ⟨2^k * (‖ofRealCLM‖ * A) * 1,by positivity,fun z => ?_⟩
  have h₁ := jet_linear (x := z) reCLM (reCLM.opNorm_le_bound zero_le_one (fun z => by rw [one_mul]; exact abs_re_le_norm _)) (damped_smooth m) (ha _)
  have h₂ := jet_linear (x := z) imCLM (imCLM.opNorm_le_bound zero_le_one (fun z => by rw [one_mul]; exact abs_im_le_norm _)) spin_smooth (spin_bound k _)
  have h₃ := ((damped_smooth m).comp reCLM.contDiff).contDiffAt (x := z)
  exact jet_mul (ofRealCLM.contDiff.contDiffAt.comp z h₃)
    (spin_smooth.comp imCLM.contDiff).contDiffAt (h₁.map h₃ ofRealCLM) h₂

theorem jet_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} {k : ℕ} {A B : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiff ℝ ∞ g) (hA : 1 ≤ A)
    (h : JetBound k f x A) (h' : JetBound k g (f x) B) :
    JetBound k (g ∘ f) x ((k.factorial : ℝ)*B*A^k) := by
  have hi : (k : ℕ∞ω) ≠ ∞ := by simp
  obtain ⟨s,he,ho,hs⟩ := mem_nhds_iff.mp ((hf.of_le (by simp)).eventually hi)
  have h₁ : ContDiffOn ℝ k f s := fun _ hy => (he hy).contDiffWithinAt
  intro n hn
  rw [← iteratedFDerivWithin_of_isOpen _ ho hs]
  refine (norm_iteratedFDerivWithin_comp_le (t := univ) (D := A) (C := B)
    (hg.of_le (by simp)).contDiffOn h₁ (by exact_mod_cast hn : (n : ℕ∞ω) ≤ k)
    uniqueDiffOn_univ ho.uniqueDiffOn (fun _ _ => mem_univ _) hs ?_ ?_).trans ?_
  · intro i hi
    rw [iteratedFDerivWithin_univ]
    exact h' i (hi.trans hn)
  · intro i hi hi'
    rw [iteratedFDerivWithin_of_isOpen _ ho hs]
    exact (h i (hi'.trans hn)).trans (le_self_pow₀ hA (Nat.ne_of_gt hi))
  · exact mul_le_mul (mul_le_mul_of_nonneg_right
      (show (n.factorial:ℝ) ≤ k.factorial by exact_mod_cast Nat.factorial_le hn) h'.nonneg)
      (pow_le_pow_right₀ hA hn) (pow_nonneg h.nonneg _)
      (mul_nonneg (by positivity) h'.nonneg)

end NavierStokes.NormalWave
