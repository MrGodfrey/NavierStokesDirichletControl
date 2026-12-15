module

public import NavierStokes.Control.VectorClassical
import Mathlib.Tactic.Linarith

/-!
# A free tail of uniform length after a vector control

The length is chosen before the initial state, shooting time and
accuracy. It depends on the target via one fixed free solution.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

open Pressure

variable {d : ℕ} {D : Domain d} {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {Q : Set (Point d)} {a b T : ℝ} {x y z : D.VGraph}


theorem ShortDrive.vector_tail (h : D.ShortDrive N Q)
    (hn : Strong.Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N)
    (y : D.VGraph) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ {a τ b η : ℝ}, a < τ → τ < b → 0 < η → ∀ x : D.VGraph,
      ∃ A : D.VectorArc N Q a τ b x, b+T < A.stop ∧ ‖A.w b-y‖ < η ∧
        ∀ t ∈ Icc b (b+T), ‖A.w t-y‖ < ε := by
  obtain ⟨s,hs,u,v,p,hu⟩ := hn.free_next D.VEmbed_isCompactOperator D.VEmbed_injective 0 y
  obtain ⟨r,hr,hr'⟩ := Metric.continuousWithinAt_iff.mp
    (hu.continuous 0 (left_mem_Icc.mpr hs.le)) (ε/2) (half_pos hε)
  obtain ⟨T,hT,hTs⟩ := exists_between (lt_min hs hr)
  obtain ⟨hst,hrt⟩ := lt_min_iff.mp hTs
  obtain ⟨δ,hδ,hnear⟩ := hu.stable_initial D.VEmbed_isCompactOperator D.VEmbed_injective hn
    hs.le MemLp.zero (half_pos hε)
  refine ⟨T,hT,?_⟩
  intro a τ b η ha hb hη x
  obtain ⟨A,hA⟩ := h.vector_arc hn x y ha hb (lt_min hη hδ)
  obtain ⟨U,V,P,hU,hU'⟩ := hnear (A.w b) (lt_min_iff.mp hA).2
  have hsol := hU.translate b
  rw [zero_add] at hsol
  have hf : bodySlice D A.smooth.continuous =ᵐ[timeMeasure b (s+b)] 0 :=
    bodySlice_zero A.smooth.continuous (fun t ht z => image_eq_zero_of_notMem_tsupport
      (fun h' => ht.1.not_ge (A.support h').1.2.le))
  have hs' := A.solution.append (hsol.replace_force hf.symm) (ha.trans hb).le
    (le_add_of_nonneg_left hs.le)
  refine ⟨⟨A.start,s+b,A.early,hb,lt_add_of_pos_left _ hs,A.F,A.smooth,A.compact,
    A.support,_,_,_,hs'⟩,by dsimp; linarith only [hst],?_,?_⟩
  · change ‖joinPath b A.w (fun t => U (t-b)) b - y‖ < η
    rw [joinPath_left le_rfl]
    exact (lt_min_iff.mp hA).1
  intro t ht
  change ‖joinPath b A.w (fun t => U (t-b)) t - y‖ < ε
  have he : joinPath b A.w (fun t => U (t-b)) t = U (t-b) := by
    rcases ht.1.eq_or_lt with h' | h'
    · rw [← h',joinPath_left le_rfl,sub_self,hU.initial]
    exact joinPath_right h'
  rw [he]
  have ht' : t-b ≤ T := by linarith only [ht.2]
  have hm : t-b ∈ Icc 0 s := ⟨sub_nonneg.mpr ht.1, ht'.trans hst.le⟩
  have hh := hr' hm (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hm.1]; exact ht'.trans_lt hrt)
  rw [dist_eq_norm,hu.initial] at hh
  rw [← dist_eq_norm]
  refine (dist_triangle _ (u (t-b)) _).trans_lt ?_
  rw [dist_eq_norm,dist_eq_norm]
  linarith only [hh,hU' (t-b) hm]

theorem VectorArc.classical_to [NeZero d] {τ c r : ℝ} (A : D.VectorArc N Q a τ b x)
    (hd : d = 2 ∨ d = 3)
    (hn : Strong.Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N)
    (ha : Strong.Advects D N) (hr : a < r) (hc : c < A.stop) :
    ∃ U : ℝ → Point d → Point d, ∃ p : ℝ → Point d → ℝ,
      ContDiff ℝ ∞ (Function.uncurry U) ∧ ContDiff ℝ ∞ (Function.uncurry p) ∧
      ∀ t ∈ Icc r c, ⇑(D.VEmbed (A.w t)) =ᵐ[D.bulk] U t ∧
        (∀ x ∈ frontier D.carrier, U t x = 0) ∧
        ∀ x ∈ D.carrier, Piola.div (U t) x = 0 ∧ D.pointNS U p t x = A.F (t,x) := by
  let W : D.VectorArc N Q a τ (max b c) x :=
    ⟨A.start,A.stop,A.early,A.ordered.trans_le (le_max_left ..),max_lt A.late hc,
      A.F,A.smooth,A.compact,A.support.trans
        (prod_mono (Ioo_subset_Ioo le_rfl (le_max_left ..)) Subset.rfl),
      A.w,A.r,A.g,A.strong⟩
  obtain ⟨U,p,hU,hp,he⟩ := W.classical_from hd hn ha hr
  exact ⟨U,p,hU,hp,fun t ht => he t ⟨ht.1,ht.2.trans (le_max_right ..)⟩⟩

end NavierStokes.Domain
