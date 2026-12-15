module

public import NavierStokes.Linear.SmoothingJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Time jets of compact amplitudes paired with the adjoint -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing


variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {a b A B : ℝ} {k : ℕ}

structure CompactJet (a b : ℝ) (k : ℕ) (A : ℝ) (f : ℝ → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  support : tsupport f ⊆ Ioo a b
  bound : ∀ t ∈ Ioo a b, JetBound k f t A

theorem CompactJet.pair {f : ℝ → E} {v : ℝ → G}
    (hf : CompactJet a b k A f)
    (hv : ContDiffOn ℝ ∞ v (Ioo a b)) (hj : ∀ t ∈ Ioo a b, JetBound k v t B)
    (T : E →L[ℝ] G →L[ℝ] ℝ) :
    Amplitude a b k (‖T‖*(2^k*A*B)) (fun t => T (f t) (v t)) := by
  have hs : tsupport (fun t => T (f t) (v t)) ⊆ tsupport f := by
    refine closure_mono (fun t ht => ?_)
    change T (f t) (v t) ≠ 0 at ht
    intro he
    change f t = 0 at he
    simp [he] at ht
  refine ⟨contDiff_iff_contDiffAt.mpr (fun t => ?_),hs.trans hf.support,fun t ht => ?_⟩
  · by_cases ht : t ∈ Ioo a b
    · exact ((T.contDiff.comp hf.smooth).contDiffAt.clm_apply
        (hv.contDiffAt (isOpen_Ioo.mem_nhds ht)))
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => ht (hf.support (hs h))))
  · have h := (hf.bound t ht).bilinear (hj t ht) hf.smooth.contDiffOn hv isOpen_Ioo ht T k le_rfl
    rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at h

variable {n : ℕ} {D : Domain n} {s : ℝ}

def bulkPair (D : Domain n) : D.Velocity →L[ℝ] D.VGraph →L[ℝ] ℝ :=
  (D.massInclusion.precomp (σ := RingHom.id ℝ) (τ := RingHom.id ℝ) ℝ) ∘L innerSL ℝ

theorem CompactJet.boundedPair {f : ℝ → E} {v : ℝ → G}
    (hf : CompactJet a b k A f)
    (hv : ContDiffOn ℝ ∞ v (Ioo a b)) (hj : ∀ t ∈ Ioo a b, JetBound k v t B)
    (T : E →L[ℝ] G →L[ℝ] ℝ) (hb : ∀ u v, ‖T u v‖ ≤ ‖u‖ * ‖v‖) :
    Amplitude a b k (2^k*A*B) (fun t => T (f t) (v t)) := by
  have h := hf.pair hv hj T
  refine ⟨h.smooth,h.support,fun t ht => (h.bound t ht).trans ?_⟩
  have ha := (hf.bound t ht).nonneg
  have hb' := (hj t ht).nonneg
  exact mul_le_of_le_one_left (by positivity) (T.opNorm_le_bound₂ zero_le_one
    (fun u v => by rw [one_mul]; exact hb u v))

theorem CompactJet.bulk {f : D.Path} {v : ℝ → D.VGraph}
    (hf : CompactJet a b k A f)
    (hv : ContDiffOn ℝ ∞ v (Ioo a b)) (hj : ∀ t ∈ Ioo a b, JetBound k v t B) :
    Amplitude a b k (2^k*A*B) (fun t => ⟪f t,D.massInclusion (v t)⟫) := by
  refine hf.boundedPair hv hj (bulkPair D) (fun u z => ?_)
  exact (norm_inner_le_norm u (D.massInclusion z)).trans
    (mul_le_mul_of_nonneg_left (D.VEmbed_norm_le z) (norm_nonneg _))

end Smoothing
end NavierStokes.Linear
