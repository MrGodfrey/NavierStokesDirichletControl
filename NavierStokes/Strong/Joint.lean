module

public import NavierStokes.Strong.Tower
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Abel

/-! # Joint differentiation up to the boundary

Freeze the spatial tower at the base time, adding the time tangent evaluated
at the variable spatial point. Its joint error is bounded by the time
Taylor remainder in a finite product of L² spaces.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open scoped ContDiff
open Domain Asymptotics

variable {n : ℕ} {D : Domain n}

variable [NeZero n] {I : Set ℝ} {g : ℝ → List (Fin n) → D.Bulk ℝ}

def joint (g : ℝ → List (Fin n) → D.Bulk ℝ) (l : List (Fin n))
    (p : ℝ × Point n) : ℝ := D.highRep (g p.1 l) p.2

private theorem replace_model {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {p : X} {u v : X → ℝ} {L : X →L[ℝ] ℝ}
    (he : u p = v p) (hd : HasFDerivWithinAt v L s p)
    (ho : (fun q => u q - v q) =o[𝓝[s] p] (fun q => q-p)) :
    HasFDerivWithinAt u L s p := by
  apply hasFDerivWithinAt_iff_isLittleO.mpr
  refine (ho.add hd.isLittleO).congr (fun q => ?_) (fun _ => rfl)
  rw [he]
  abel

theorem Tower.model_error (h : Tower D I g) (ho : IsOpen I)
    (l : List (Fin n)) {p : ℝ × Point n} (hp : p ∈ I ×ˢ closure D.carrier) :
    (fun q : ℝ × Point n => joint g l q -
      (D.highRep (g p.1 l) q.2 + (q.1-p.1) * D.highRep (dt g p.1 l) q.2))
        =o[𝓝[I ×ˢ closure D.carrier] p] (fun q => q-p) := by
  let k := l.length + n
  let U : ℝ → High.Words n k → D.Bulk ℝ := fun t m => g t m.val
  let v : High.Words n k → D.Bulk ℝ := fun m => dt g p.1 m.val
  have hd : HasDerivAt U v p.1 := (hasDerivAt_pi (φ := U) (φ' := v) (x := p.1)).mpr fun m => h.hasDeriv ho hp.1 m.val
  have hu := (hd.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ))).hasFDerivWithinAt
    (s := I ×ˢ closure D.carrier)
  obtain ⟨C,_,hC⟩ := D.highRep_value_bound
  refine IsBigO.trans_isLittleO (IsBigO.of_bound C ?_) hu.isLittleO
  filter_upwards [self_mem_nhdsWithin] with q hq
  let e := g q.1 - g p.1 - (q.1-p.1) • dt g p.1
  have hq' := h.grad q.1 hq.1
  have hp' := h.grad p.1 hp.1
  have ht := (h.derivative ho).grad p.1 hp.1
  have hs := grad_smul ht (q.1-p.1)
  have he := (hq'.sub hp').sub hs
  have hr : joint g l q - (D.highRep (g p.1 l) q.2 +
      (q.1-p.1) * D.highRep (dt g p.1 l) q.2) = D.highRep (e l) q.2 := by
    rw [show e = g q.1 - g p.1 - (q.1-p.1) • dt g p.1 from rfl,
      (hq'.sub hp').highRep_sub hs l hq.2,Pi.sub_apply,hq'.highRep_sub hp' l hq.2,
      Pi.sub_apply,highRep_smul ht _ l hq.2]
    unfold joint
    abel
  rw [hr]
  refine hC _ he l _ (fun m hm => ?_) _ hq.2
  exact norm_le_pi_norm (U q.1 - U p.1 - (q.1-p.1) • v) (⟨m,hm⟩ : High.Words n k)

def jointDiff (g : ℝ → List (Fin n) → D.Bulk ℝ) (l : List (Fin n)) (p : ℝ × Point n) :
    (ℝ × Point n) →L[ℝ] ℝ :=
  (towerDiff (D.highRep ∘ g p.1) l p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Point n)) +
    joint (dt g) l p • ContinuousLinearMap.fst ℝ ℝ (Point n)

theorem Tower.joint_deriv (h : Tower D I g) (ho : IsOpen I)
    (l : List (Fin n)) {p : ℝ × Point n} (hp : p ∈ I ×ˢ closure D.carrier) :
    HasFDerivWithinAt (joint g l) (jointDiff g l p) (I ×ˢ closure D.carrier) p := by
  let K := I ×ˢ closure D.carrier
  have hs : MapsTo Prod.snd K (closure D.carrier) := fun _ h => h.2
  have hg := ((h.grad p.1 hp.1).highRep_hasFDerivWithinAt l hp.2).comp p
    hasFDerivAt_snd.hasFDerivWithinAt hs
  have hd := (((h.derivative ho).grad p.1 hp.1).highRep_hasFDerivWithinAt l hp.2).comp p
    hasFDerivAt_snd.hasFDerivWithinAt hs
  have ht := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const p.1).hasFDerivWithinAt (s := K)
  have H := hg.add (ht.mul hd)
  simp only [sub_self,zero_smul,zero_add] at H
  exact replace_model (by simp [joint]) H (h.model_error ho l hp)

theorem Tower.joint_smooth (h : Tower D I g) (ho : IsOpen I) (l : List (Fin n)) :
    ContDiffOn ℝ ∞ (joint g l) (I ×ˢ closure D.carrier) := by
  have hd := (ho.uniqueDiffOn (𝕜 := ℝ)).prod D.uniqueDiffOn_closure
  rw [contDiffOn_infty]
  intro k
  induction k generalizing g l with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hp => (h.joint_deriv ho l hp).continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hd]
    refine ⟨fun _ hp => (h.joint_deriv ho l hp).differentiableWithinAt,by simp,?_⟩
    have H : ContDiffOn ℝ k (jointDiff g l) (I ×ˢ closure D.carrier) := by
      have hs : ContDiffOn ℝ k (fun p : ℝ × Point n =>
          towerDiff (D.highRep ∘ g p.1) l p.2) (I ×ˢ closure D.carrier) := by
        unfold towerDiff
        exact ContDiffOn.sum fun i _ => (ih h (i::l)).smul contDiffOn_const
      exact (hs.clm_comp contDiffOn_const).add
        ((ih (h.derivative ho) l).smul contDiffOn_const)
    exact H.congr fun p hp => (h.joint_deriv ho l hp).fderivWithin (hd p hp)

end NavierStokes.Strong
