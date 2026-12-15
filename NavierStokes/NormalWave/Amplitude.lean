module

public import NavierStokes.NormalWave.Jets
import Mathlib.Tactic.Positivity

/-!
# Uniform estimates for the transport amplitudes

The loss in spatial and temporal derivatives is finite, and the bound
is linear in the amplitude seminorm.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear

variable {S : Set (Point d)} {A B : Operator d} {f : Pulse d} {z : SpaceTime d}

def run (A : Operator d) (f : Pulse d) (z : SpaceTime d) := A (fun y => f (z.1,y)) z.2

theorem run_diff (i : Fin d) (hf : ContDiffAt ℝ ∞ (run A f) z) :
    run (fun u => part i (A u)) f z = fderiv ℝ (run A f) z (0,axis i) := by
  have h : HasFDerivAt (fun y => (z.1,y)) (ContinuousLinearMap.inr ℝ ℝ (Point d)) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have he := (hf.differentiableAt (by simp)).hasFDerivAt.comp z.2 h
  exact DFunLike.congr_fun he.fderiv (axis i)

theorem run_diff_local (i : Fin d) (hf : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (run A f) w) :
    run (fun u => part i (A u)) f =ᶠ[𝓝 z] fun w => fderiv ℝ (run A f) w (0,axis i) :=
  hf.mono fun _ h => run_diff i h

theorem localize {P : Point d → Prop} (h : ∀ᶠ x in 𝓝ˢ S, P x) :
    ∀ᶠ x in 𝓝ˢ S, ∀ t : ℝ, ∀ᶠ z in 𝓝 (t,x), P z.2 := by
  refine eventually_nhdsSet_iff_forall.mpr fun _ hx => ?_
  filter_upwards [(h.filter_mono (nhds_le_nhdsSet hx)).eventually_nhds] with x hx t
  exact continuous_snd.continuousAt.eventually hx

def Tame (S : Set (Point d)) (A : Operator d) (k : ℕ) :=
  ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ x in 𝓝ˢ S,
    ∀ (t : ℝ) (f : Pulse d), ContDiff ℝ ∞ f → ContDiffAt ℝ ∞ (run A f) (t,x) ∧
      ∀ R, JetBound n f (t,x) R → JetBound k (run A f) (t,x) (C*R)

theorem LocalOp.tame (hA : LocalOp S A) (hc : IsCompact S) (k : ℕ) : Tame S A k := by
  induction hA generalizing k with
  | input =>
    exact ⟨k,1,zero_le_one,Eventually.of_forall fun _ _ _ hf =>
      ⟨hf.contDiffAt,fun _ h => by rw [one_mul]; exact h⟩⟩
  | zero =>
    exact ⟨k,0,le_rfl,Eventually.of_forall fun _ _ _ _ =>
      ⟨contDiffAt_const,fun _ _ => by rw [zero_mul]; exact jet_zero _ _⟩⟩
  | add _ _ ih ih' =>
    obtain ⟨m,C,hC,hm⟩ := ih k
    obtain ⟨n,B,hB,hn⟩ := ih' k
    refine ⟨max m n,C+B,add_nonneg hC hB,?_⟩
    filter_upwards [hm,hn] with x hu hv t f hf
    obtain ⟨ha,h₁⟩ := hu t f hf
    obtain ⟨hb,h₂⟩ := hv t f hf
    refine ⟨ha.add hb,fun R hR => ?_⟩
    rw [add_mul]
    exact (h₁ R (hR.lower (le_max_left ..))).add (h₂ R (hR.lower (le_max_right ..))) ha hb
  | @mul A c h _ ih =>
    obtain ⟨m,C,hC,hm⟩ := ih k
    obtain ⟨B,hB,hb⟩ := jet_static hc h k
    refine ⟨m,2^k*B*C,by positivity,?_⟩
    filter_upwards [hm,hb,h] with x hu hv hx t f hf
    obtain ⟨ha,h₁⟩ := hu t f hf
    have h₂ : ContDiffAt ℝ ∞ (static c) (t,x) := hx.comp _ contDiffAt_snd
    refine ⟨h₂.mul ha,fun R hR => ?_⟩
    rw [mul_assoc (2^k*B)]
    exact jet_mul h₂ ha (hv t) (h₁ R hR)
  | @diff A i _ ih =>
    obtain ⟨m,C,hC,hm⟩ := ih (k+1)
    refine ⟨m,C,hC,?_⟩
    filter_upwards [hm,localize hm] with x hu hv t f hf
    obtain ⟨ha,h₁⟩ := hu t f hf
    have he := run_diff_local (A := A) (f := f) i ((hv t).mono fun z hz => (hz z.1 f hf).1)
    refine ⟨((ha.fderiv_right (by simp)).clm_apply contDiffAt_const).congr_of_eventuallyEq he,
      fun R hR => ?_⟩
    exact (jet_part ha (v := (0,axis i)) (by simp [Prod.norm_def,axis]) (h₁ R hR)).congr he.symm

theorem LocalOp.zero_at (h : LocalOp S A) {u : Scalar d} {x : Point d}
    (hu : u =ᶠ[𝓝 x] 0) : A u x = 0 := by
  induction h generalizing x with
  | input => exact hu.self_of_nhds
  | zero => rfl
  | add _ _ ih ih' => simp only [ih hu,ih' hu,zero_add]
  | mul _ _ ih => simp only [ih hu,mul_zero]
  | @diff A i _ ih =>
    have he : A u =ᶠ[𝓝 x] 0 := hu.eventually_nhds.mono fun _ hy => ih hy
    simp [part,he.fderiv_eq]

theorem LocalOp.vanish (h : LocalOp S A) (hf : (fun y => f (z.1,y)) =ᶠ[𝓝 z.2] 0) :
    run A f z = 0 := h.zero_at hf

theorem LocalOp.support (h : LocalOp S A) (f : Pulse d) :
    tsupport (run A f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro z hz
  by_contra hne
  exact hz (h.vanish ((notMem_tsupport_iff_eventuallyEq.mp hne).comp_tendsto
    (show Tendsto (fun y => (z.1,y)) (𝓝 z.2) (𝓝 z) from
      (continuous_const.prodMk continuous_id).continuousAt)))

end NavierStokes.NormalWave
