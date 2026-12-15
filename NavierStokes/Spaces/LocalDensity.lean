module

public import NavierStokes.Spaces.KernelError
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Positivity

/-!
# Approximation of a localized jet

The product rule is applied to the smooth approximants. Inside the
cutoff support, differentiation of the one-sided regularisation agrees
with regularisation of the weak derivative. Outside it, the derivative
term multiplied by the cutoff is zero.
-/

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped ContDiff ENNReal Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ambient compact support is allowed to cross the wall. -/
def smoothJets (D : Domain d) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    AddSubgroup (D.Jet E) :=
  AddSubgroup.ofSub {z | ∃ f : Point d → E, D.Represents z f ∧ HasCompactSupport f}
    (by
      obtain ⟨f,hf,hc,_⟩ := D.zero_mem_compactJets (E := E)
      exact ⟨0,f,hf,hc⟩)
    (by
      rintro a ⟨f,hf,hc⟩ b ⟨g,hg,hc'⟩
      rw [← sub_eq_add_neg]
      exact ⟨f-g,hf.sub hg,hc.sub hc'⟩)

structure Cutoff (d : ℕ) where
  val : Point d → ℝ
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val

namespace Cutoff

variable (χ : Cutoff d)

def deriv (i : Fin d) : Cutoff d where
  val x := fderiv ℝ χ.val x (axis i)
  smooth := (χ.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  compact := χ.compact.fderiv_apply ℝ _

def act (D : Domain d) : D.Bulk E →L[ℝ] D.Bulk E :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL D.bulk ∞ 2 2
    ((χ.smooth.continuous.memLp_top_of_hasCompactSupport χ.compact D.bulk).toLp _)

theorem act_ae (u : D.Bulk E) :
    ⇑(χ.act D u) =ᵐ[D.bulk] (fun x => χ.val x • u x) := by
  have hm := χ.smooth.continuous.memLp_top_of_hasCompactSupport χ.compact D.bulk
  refine ((ContinuousLinearMap.lsmul ℝ ℝ (E := E)).coeFn_holder (r := 2) (hm.toLp _) u).trans ?_
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx]
  rfl

def localJet (u : D.Bulk E) (g : D.Derivs E) : D.Jet E :=
  WithLp.toLp 2 (χ.act D u, WithLp.toLp 2 fun i : Fin d =>
    χ.act D (g i) + (χ.deriv i).act D u)

theorem localJet_ae (u : D.Bulk E) (g : D.Derivs E) (i : Fin d) :
    ⇑((χ.localJet u g).snd i) =ᵐ[D.bulk]
      fun x => χ.val x • g i x + fderiv ℝ χ.val x (axis i) • u x :=
  (Lp.coeFn_add (χ.act D (g i)) ((χ.deriv i).act D u)).trans
    ((χ.act_ae (g i)).add ((χ.deriv i).act_ae u))

def approxJet (k : Kernel d) (u : D.Bulk E) (g : D.Derivs E) : D.Jet E :=
  χ.localJet (k.approx u) (WithLp.toLp 2 fun i : Fin d => k.approx (g i))

theorem approxJet_mem {u : D.Bulk E} {g : D.Derivs E} (hg : D.HasGrad u g) (k : Kernel d)
    (hk : ∀ x ∈ D.carrier ∩ tsupport χ.val, ∀ z ∈ tsupport k.weight, x-z ∈ D.carrier) :
    χ.approxJet k u g ∈ D.smoothJets E := by
  let F := k.mollify (D.zeroExtend u)
  have hF : ContDiff ℝ ∞ F := k.mollify_smooth _
  refine ⟨fun x => χ.val x • F x, ⟨χ.smooth.smul hF,?_,?_⟩,χ.compact.smul_right⟩
  · refine (χ.act_ae (k.approx u)).trans ?_
    filter_upwards [k.approx_ae u] with x hx
    rw [hx]
  · intro i
    refine (χ.localJet_ae (k.approx u) (WithLp.toLp 2 fun j : Fin d => k.approx (g j)) i).trans ?_
    filter_upwards [k.approx_ae u,k.approx_ae (g i),ae_restrict_mem D.isOpen.measurableSet]
      with x hx hi hxD
    change χ.val x • k.approx (g i) x + _ = _
    rw [hx,hi,fderiv_fun_smul (χ.smooth.differentiable (by simp) x)
      (hF.differentiable (by simp) x), add_apply,
      smul_apply,ContinuousLinearMap.smulRight_apply]
    by_cases h : x ∈ tsupport χ.val
    · rw [show fderiv ℝ F x (axis i) = _ from k.mollify_gradient hg (hk x ⟨hxD,h⟩) i]
    · rw [image_eq_zero_of_notMem_tsupport h,zero_smul,zero_smul]

theorem localJet_mem [CompleteSpace E] {u : D.Bulk E} {g : D.Derivs E}
    (hg : D.HasGrad u g) {U : Set (Point d)} (hU : D.Inward U) (hs : tsupport χ.val ⊆ U) :
    χ.localJet u g ∈ (D.smoothJets E).topologicalClosure := by
  let r := fun n : ℕ => (1 : ℝ) / (n + 1)
  choose k hδ hk using fun n : ℕ => hU (r n) (by unfold r; positivity)
  have ht (v : D.Bulk E) : Tendsto (fun n => (k n).approx v) atTop (𝓝 v) :=
    Kernel.approx_tendsto tendsto_one_div_add_atTop_nhds_zero_nat hδ v
  have hf := ((χ.act D).continuous.tendsto _).comp (ht u)
  have hi (i : Fin d) := (((χ.act D).continuous.tendsto _).comp (ht (g i))).add
    ((((χ.deriv i).act D).continuous.tendsto _).comp (ht u))
  have hd : Tendsto (fun n => (χ.approxJet (k n) u g).snd) atTop (𝓝 (χ.localJet u g).snd) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d => D.Bulk E)).continuousAt.tendsto.comp ?_
    exact tendsto_pi_nhds.mpr hi
  have H : Tendsto (fun n => χ.approxJet (k n) u g) atTop (𝓝 (χ.localJet u g)) :=
    (WithLp.prod_continuous_toLp 2 (D.Bulk E) (D.Derivs E)).continuousAt.tendsto.comp
      (hf.prodMk_nhds hd)
  exact mem_closure_of_tendsto H (Eventually.of_forall fun n =>
    χ.approxJet_mem hg (k n) fun x hx => hk n x ⟨hx.1,hs hx.2⟩)

end Cutoff

end NavierStokes.Domain
