module

public import NavierStokes.BoundaryLocal.MassJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform mixed estimates for the physical time-reversed adjoint -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear

open Domain Strong

variable {d : ℕ} [NeZero d] (D : Domain d)

theorem adjoint_field_bound (G : Background d) (hd : d = 2 ∨ d = 3) (p q : ℝ) (l : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {a b δ : ℝ} {y : D.VGraph} {w : ℝ → D.VGraph} {e : D.Path},
      Solution (V := D.VGraph) (H := D.Velocity)
        D.massInclusion (G.reversed D a b) a b y 0 w e →
      p ≤ a → b ≤ q → b-a ≤ 1 → 0 < δ → δ ≤ 1 → ∀ t ∈ Ioo a b, a+δ ≤ t →
      ∀ x ∈ closure D.carrier,
      ‖iteratedFDerivWithin ℝ l (field (D.massInclusion ∘ w))
        (Ioo a b ×ˢ closure D.carrier) (t,x)‖ ≤ C * δ⁻¹^N * ‖D.massInclusion y‖ := by
  obtain ⟨M,hM⟩ := DriftJet.of_lift (G.backward_smooth D)
    (fun k => G.backward_lift D k hd) (isCompact_Icc (a := p) (b := q))
  obtain ⟨N,hN⟩ := interior_joint D l
  obtain ⟨C,hC,hc⟩ := hN M hM.nonneg
  let K := 1 + (2 + M 0 0 ^ 2) * Real.exp (M 0 0 ^ 2)
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨C*2^N*K,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))) hk,N+1,?_⟩
  intro a b δ y w e h hp hq hlen hδ hd' t ht hgap x hx
  have hB : DriftJet D (G.reversed D a b) (Icc a b) M := (hM.mono (Icc_subset_Icc hp hq)).reverse
  have hr := h.regular_mass D.massInclusion_compact D.massInclusion_injective
    (half_pos hδ) (by linarith [ht.2]) hlen
    ⟨hB.smooth.continuous.continuousOn,fun z hz => (hB.base 0 z hz).base⟩
  have hs : Ioo (a+δ/2) b ⊆ Ioo a b := Ioo_subset_Ioo (by linarith) le_rfl
  have hst : t ∈ Ioo (a+δ/2) b := ⟨by linarith,ht.2⟩
  have hu := (h.localForm D.massInclusion_compact D.massInclusion_injective
    hB.smooth contDiff_const).mono isOpen_Ioo hs
  have hj := hB.mono (hs.trans Ioo_subset_Icc_self)
  have hw := (hu.orders hj.smooth (fun k => by
    obtain ⟨A,hA,_,he⟩ := hj.lift k
    exact ⟨A,hA,he⟩) (fun k => ⟨0,contDiffOn_const,fun s _ => by simp⟩)).1
  have he : Ioo a b ×ˢ closure D.carrier =ᶠ[𝓝 (t,x)] Ioo (a+δ/2) b ×ˢ closure D.carrier := by
    filter_upwards [continuous_fst.continuousAt (x := (t,x)) (isOpen_Ioo.mem_nhds hst)] with z hz
    exact and_congr_left fun _ => iff_of_true (hs hz) hz
  rw [iteratedFDerivWithin_congr_set he]
  have hp' : 0 ≤ K*δ⁻¹*‖D.massInclusion y‖ :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hk) (by positivity)) (norm_nonneg _)
  have ha := hc hu hj hw (R := K*δ⁻¹*‖D.massInclusion y‖)
    (fun z hz => ⟨(hr z (Ioo_subset_Icc_self hz)).trans
      (mul_le_mul_of_nonneg_right (regularCost_le _ hδ hd') (norm_nonneg _)),
      JetBound.zero_fun _ _ hp',fun k _ => ⟨0,contDiffOn_const,fun s _ => by simp,
        JetBound.zero_fun _ _ hp'⟩⟩) (half_pos hδ) (by linarith) t hst (by linarith) x hx
  refine ha.trans (le_of_eq ?_)
  rw [inv_div,div_eq_mul_inv,mul_pow,pow_succ]
  ring

end NavierStokes.Linear
