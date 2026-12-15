module

public import NavierStokes.Potential.MotionSurface

/-! # Uniform reference bounds on the compressed interval -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : ℝ → Point d → E}

def spatialBound (k : ℕ) (A : Point d → E) (C : ℝ) :=
  ∀ j ≤ k, ∀ x ∈ closure D.carrier, ‖iteratedFDerivWithin ℝ j A (closure D.carrier) x‖ ≤ C

theorem spatial_order_bound
    (h : ContDiffOn ℝ ∞ (Function.uncurry G) (univ ×ˢ closure D.carrier)) (j : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ closure D.carrier,
      ‖iteratedFDerivWithin ℝ j (G t) (closure D.carrier) x‖ ≤ C := by
  induction j generalizing E with
  | zero =>
    have hc := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod D.compact_closure
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
      (h.continuousOn.mono (prod_mono (subset_univ _) Subset.rfl))
    refine ⟨C,fun t ht x hx => ?_⟩
    rw [norm_iteratedFDerivWithin_zero]
    exact hC (t,x) ⟨ht,hx⟩
  | succ j ih =>
    obtain ⟨C,hC⟩ := ih (G := fun t => fderivWithin ℝ (G t) (closure D.carrier))
      (ReturnMotion.spatial_diff_smooth h)
    refine ⟨C,fun t ht x hx => ?_⟩
    rw [← norm_iteratedFDerivWithin_fderivWithin D.uniqueDiffOn_closure hx]
    exact hC t ht x hx

theorem spatial_family_bound
    (h : ContDiffOn ℝ ∞ (Function.uncurry G) (univ ×ˢ closure D.carrier)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, D.spatialBound k (G t) C := by
  choose C hC using D.spatial_order_bound h
  obtain ⟨n,_,hn⟩ := (Finset.range (k+1)).exists_max_image C
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  exact ⟨max 0 (C n),le_max_left _ _,fun t ht j hj x hx =>
    (hC j t ht x hx).trans ((hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
      (le_max_right _ _))⟩

theorem bulk_bound {u : Point d → Point d} {C : ℝ} (h : ContinuousOn u (closure D.carrier))
    (hb : ∀ x ∈ D.carrier, ‖u x‖ ≤ C) :
    MemLp u 2 D.bulk ∧ lpNorm u 2 D.bulk ≤ lpNorm (fun _ => C) 2 D.bulk := by
  have hm : AEStronglyMeasurable u D.bulk :=
    (h.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have hh : ∀ᵐ x ∂D.bulk, ‖u x‖ ≤ C :=
    (ae_restrict_mem D.isOpen.measurableSet).mono hb
  refine ⟨MemLp.of_bound hm C hh,?_⟩
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono (memLp_const C).eLpNorm_ne_top
    (eLpNorm_mono_ae hm (hh.mono fun _ hx => hx.trans (le_abs_self C)))

theorem family_bulk_bound {V : ℝ → Point d → Point d}
    (h : ContinuousOn (Function.uncurry V) (univ ×ˢ closure D.carrier)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0:ℝ) 1,
      MemLp (V t) 2 D.bulk ∧ lpNorm (V t) 2 D.bulk ≤ L := by
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod D.compact_closure
  obtain ⟨a,ha⟩ := hc.exists_bound_of_continuousOn
    (h.mono (prod_mono (subset_univ _) Subset.rfl))
  refine ⟨lpNorm (fun _ => a) 2 D.bulk,lpNorm_nonneg,fun t ht => ?_⟩
  have hv : ContinuousOn (V t) (closure D.carrier) :=
    h.comp (continuous_const (y := t) |>.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨mem_univ _,hx⟩)
  exact D.bulk_bound hv (fun x hx => ha (t,x) ⟨ht,subset_closure hx⟩)

namespace ReturnMotion.Material

variable [NeZero d] {D} {B C K : Set (Point d)} {M : D.ReturnMotion B C K}
  {w₀ w : Point d → Point d} (P : M.Material w₀ w)

theorem reference_bound (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∀ t ∈ Icc 0 ε,
      D.spatialBound k (P.reference ε t) (L/ε) := by
  obtain ⟨a,ha,hA⟩ := D.spatial_family_bound M.generated.smooth k
  obtain ⟨b,hb,hV⟩ := D.spatial_family_bound P.v_smooth k
  refine ⟨a+b,add_nonneg ha hb,?_⟩
  intro ε hε hε' t ht j hj x hx
  have hs : t/ε ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hε.le,(div_le_one hε).mpr ht.2⟩
  have hu := D.uniqueDiffOn_closure
  have h₁ := ((M.generated.spatial (t/ε)).smooth x hx).of_le (by simp : (j : ℕ∞ω) ≤ ∞)
  have h₂ := (P.v_fixed (t/ε) x hx).of_le (by simp : (j : ℕ∞ω) ≤ ∞)
  rw [reference,iteratedFDerivWithin_add_apply (f := ε⁻¹ • M.U (t/ε))
    (h₁.const_smul ε⁻¹) h₂ hu hx,iteratedFDerivWithin_const_smul_apply h₁ hu hx]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),inv_mul_eq_div,add_div]
  exact add_le_add (div_le_div_of_nonneg_right (hA _ hs j hj x hx) hε.le)
    ((hV _ hs j hj x hx).trans (by simpa using div_le_div_of_nonneg_left hb hε hε'))

theorem remainder_bound :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0:ℝ) 1,
      MemLp (P.remainder t) 2 D.bulk ∧ lpNorm (P.remainder t) 2 D.bulk ≤ L :=
  D.family_bulk_bound (V := P.remainder) P.remainder_smooth.continuousOn

end ReturnMotion.Material

end NavierStokes.Domain
