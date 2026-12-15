module

public import NavierStokes.Strong.Restart
public import NavierStokes.Stokes.NormalEstimate
import Mathlib.Tactic.Abel

/-! # Smooth time dependence in every Sobolev norm

At each stage, two spatial orders are gained by the stationary solve.
The time derivative preserves both orders and convection loses only one.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open scoped ContDiff

variable {n : ℕ} {D : Domain n}

variable [NeZero n] {a b s t : ℝ} {u f : D.Path} {k : ℕ}

def SmoothOrder (D : Domain n) (k : ℕ) (u : D.Path) (I : Set ℝ) : Prop :=
  ∃ U : ℝ → D.vectorSobolev k, ContDiffOn ℝ ∞ U I ∧
    ∀ t ∈ I, D.vectorSobolevEmbed k (U t) = u t

def StokesGain (D : Domain n) (k : ℕ) : Prop :=
  ∃ A : D.vectorSobolev k →L[ℝ] D.vectorSobolev (k+2), ∀ z,
    D.vectorSobolevEmbed (k+2) (A z) = (D.stokesSolve (D.vectorSobolevEmbed k z)).1.val.fst

def ConvectionGain (D : Domain n) (k : ℕ) : Prop :=
  ∃ B : D.vectorSobolev (k+2) →L[ℝ] D.vectorSobolev (k+2) →L[ℝ] D.vectorSobolev (k+1),
    ∀ u v g, D.HasGrad (D.vectorSobolevEmbed (k+2) v) g →
      ∀ᵐ x ∂D.bulk, D.vectorSobolevEmbed (k+1) (B u v) x =
        ∑ j, D.vectorSobolevEmbed (k+2) u x j • g j x

omit [NeZero n] in
theorem SmoothOrder.mono {l : ℕ} (hu : SmoothOrder D k u (Ioo a b)) (hl : l ≤ k) :
    SmoothOrder D l u (Ioo a b) := by
  obtain ⟨U,hU,he⟩ := hu
  exact ⟨_,(D.vectorSobolevLower hl).contDiff.comp_contDiffOn hU,
    fun t ht => (D.vectorSobolevLower_apply hl (U t)).trans (he t ht)⟩

theorem SmoothLoad.gain (h : SmoothLoad D u a b f) (hA : StokesGain D k)
    (hf : SmoothOrder D k f (Ioo a b)) :
    SmoothOrder D (k+2) u (Ioo a b) := by
  obtain ⟨A,hA⟩ := hA
  obtain ⟨F,hF,he⟩ := hf
  refine ⟨_,A.contDiff.comp_contDiffOn hF,fun t ht => ?_⟩
  rw [Function.comp_apply,hA,he t ht,h.velocity t ht]

private theorem map_deriv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (J : X →L[ℝ] Y)
    {U : ℝ → X} {u : ℝ → Y} (h : ContDiffOn ℝ ∞ U (Ioo a b))
    (he : ∀ t ∈ Ioo a b, J (U t) = u t) (ht : t ∈ Ioo a b) :
    J (deriv U t) = deriv u t := by
  have hd := ((h.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  exact ((J.hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq
    (show u =ᶠ[𝓝 t] J ∘ U from Set.EqOn.eventuallyEq_of_mem (fun s hs => (he s hs).symm) (isOpen_Ioo.mem_nhds ht))).deriv.symm

private theorem smooth_bilin {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : X →L[ℝ] X →L[ℝ] Y)
    {u : ℝ → X} (h : ContDiffOn ℝ ∞ u (Ioo a b)) :
    ContDiffOn ℝ ∞ (fun t => B (u t) (u t)) (Ioo a b) :=
  (B.contDiff.comp_contDiffOn h).clm_apply h

theorem SmoothLoad.step (h : SmoothLoad D u a b f) (hB : ConvectionGain D k)
    (hu : SmoothOrder D (k+2) u (Ioo a b)) :
    SmoothOrder D (k+1) f (Ioo a b) := by
  obtain ⟨B,hB⟩ := hB
  obtain ⟨U,hU,he⟩ := hu
  let L := D.vectorSobolevLower (Nat.le_succ (k+1))
  have hd := hU.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)
  refine ⟨fun s => -L (deriv U s) - B (U s) (U s),
    (L.contDiff.comp_contDiffOn hd).neg.sub (smooth_bilin B hU),?_⟩
  intro t ht
  have hg : D.HasGrad (D.vectorSobolevEmbed (k+2) (U t)) (D.stokesSolve (f t)).1.val.snd := by
    rw [he t ht,← h.velocity t ht]
    exact D.h10Graph_hasGrad _
  have hh : D.vectorSobolevEmbed (k+1) (B (U t) (U t)) = -deriv u t - f t := by
    have hm := hB (U t) _ _ hg
    rw [he t ht] at hm
    apply Lp.ext
    filter_upwards [hm,h.equation t ht] with x hx hy using hx.trans hy.symm
  rw [map_sub,map_neg,hh,D.vectorSobolevLower_apply,map_deriv _ hU he ht]
  abel

theorem SmoothLoad.bootstrap (h : SmoothLoad D u a b f)
    (hA : ∀ k, StokesGain D k) (hB : ∀ k, ConvectionGain D k) :
    ∀ k, SmoothOrder D k f (Ioo a b) ∧ SmoothOrder D (k+2) u (Ioo a b) := by
  intro k
  suffices hf : SmoothOrder D k f (Ioo a b) from ⟨hf,h.gain (hA k) hf⟩
  induction k with
  | zero => exact ⟨_,D.vectorSobolev0.contDiff.comp_contDiffOn h.smooth,
      fun t _ => D.vectorSobolev0_apply (f t)⟩
  | succ k ih => exact h.step (hB k) (h.gain (hA k) ih)

theorem free_all_orders (hd : n = 2 ∨ n = 3) (hu : D.Free u a b)
    (ha : a ≤ s) (hst : s < t) (hb : t ≤ b)
    (hA : ∀ k, StokesGain D k) (hB : ∀ k, ConvectionGain D k) :
    ∃ r q : ℝ, s < r ∧ r < q ∧ q < t ∧ D.Free u r b ∧
      (∃ w : ℝ → D.VGraph, ContDiffOn ℝ ∞ w (Ioo r q) ∧
        EqOn u (fun y => D.VEmbed (w y)) (Icc r q)) ∧
      (∀ k, SmoothOrder D k u (Ioo r q)) ∧
      ∃ f, SmoothLoad D u r q f ∧ ∀ k, SmoothOrder D k f (Ioo r q) := by
  obtain ⟨r,q,hr,hrq,hq,hfree,hw,f,hf⟩ := free_regular hd hu ha hst hb
  have h := hf.bootstrap hA hB
  exact ⟨r,q,hr,hrq,hq,hfree,hw,fun k => (h k).2.mono (by omega),f,hf,fun k => (h k).1⟩

end NavierStokes.Strong
