module

public import NavierStokes.Iteration.Path
public import NavierStokes.Iteration.Limit
import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Countable integration across the accumulation time

The disjoint cells cover (0,stop). The extra endpoint of (0,stop]
has Lebesgue measure zero. The integrands need not be continuous at
the joins; the trace terms in the weak formulation are handled separately.
-/

@[expose] public section

open Set MeasureTheory

namespace NavierStokes.Iteration.Schedule

variable {L : ℝ} {p C : ℕ → ℝ} (s : Schedule L p C)
  {E : Type*} [NormedAddCommGroup E]

theorem cell_measurable (j : ℕ) : MeasurableSet (s.cell j) := measurableSet_Ioc

theorem cell_restrict :
    volume.restrict (⋃ j, s.cell j) = volume.restrict (Ioc 0 s.stop) := by
  rw [s.iUnion_cell, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- Local integrability and a summable series of L¹ norms suffice. -/
theorem integrable_cells {f : ℝ → E}
    (hi : ∀ j, IntegrableOn f (s.cell j))
    (hs : Summable (fun j => ∫ t in s.cell j, ‖f t‖)) :
    IntegrableOn f (Ioc 0 s.stop) := by
  rw [IntegrableOn, ← s.cell_restrict]
  exact integrableOn_iUnion_of_summable_integral_norm hi hs

theorem integrable_paste {u : ℕ → ℝ → E}
    (hi : ∀ j, IntegrableOn (u j) (s.cell j))
    (hs : Summable (fun j => ∫ t in s.cell j, ‖u j t‖)) :
    IntegrableOn (s.paste u) (Ioc 0 s.stop) := by
  apply s.integrable_cells
  · exact fun j => (hi j).congr_fun (s.paste_cell u j).symm (s.cell_measurable j)
  · exact hs.congr fun j => setIntegral_congr_fun (s.cell_measurable j)
      (fun t ht => congrArg norm (s.paste_cell u j ht).symm)

/-- The L² pieces can be independent representatives of equivalence classes. -/
theorem memLp_paste {u : ℕ → ℝ → E}
    (hi : ∀ j, MemLp (u j) 2 (volume.restrict (s.cell j)))
    (hs : Summable (fun j => ∫ t in s.cell j, ‖u j t‖^2)) :
    MemLp (s.paste u) 2 (volume.restrict (Ioc 0 L)) := by
  have hm (j : ℕ) := (hi j).aestronglyMeasurable.congr
    (g := s.paste u) (ae_restrict_of_forall_mem (s.cell_measurable j)
      (fun _ ht => (s.paste_cell u j ht).symm))
  have hm' : AEStronglyMeasurable (s.paste u) (volume.restrict (Ioc 0 L)) := by
    rw [← Ioc_union_Ioc_eq_Ioc s.stop_pos.le s.fits.le, aestronglyMeasurable_union_iff,
      ← s.cell_restrict]
    exact ⟨AEStronglyMeasurable.iUnion hm, aestronglyMeasurable_const.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => (s.paste_after u ht.1.le).symm))⟩
  have eq (j : ℕ) : EqOn (fun t => ‖u j t‖^2) (fun t => ‖s.paste u t‖^2) (s.cell j) :=
    fun t ht => by simp only [s.paste_cell u j ht]
  have hsq : IntegrableOn (fun t => ‖s.paste u t‖^2) (Ioc 0 s.stop) := by
    apply s.integrable_cells
    · intro j
      have h := (integrable_norm_rpow_iff (hi j).aestronglyMeasurable
        two_ne_zero ENNReal.ofNat_ne_top).mpr (hi j)
      have h' : IntegrableOn (fun t => ‖u j t‖^2) (s.cell j) := by
        simpa [IntegrableOn] using h
      exact h'.congr_fun (eq j) (s.cell_measurable j)
    · apply hs.congr
      intro j
      apply setIntegral_congr_fun (s.cell_measurable j)
      intro t ht
      dsimp only
      rw [s.paste_cell u j ht, Real.norm_of_nonneg (sq_nonneg _)]
  have tail : IntegrableOn (fun t => ‖s.paste u t‖^2) (Ioc s.stop L) := by
    apply integrableOn_zero.congr_fun _ measurableSet_Ioc
    intro t ht
    simp [s.paste_after u ht.1.le]
  rw [← integrable_norm_rpow_iff hm' two_ne_zero ENNReal.ofNat_ne_top]
  simpa [IntegrableOn, Ioc_union_Ioc_eq_Ioc s.stop_pos.le s.fits.le] using hsq.union tail

variable [NormedSpace ℝ E]

/-- Order-independent sum of the signed cell integrals. -/
theorem hasSum_cells {f : ℝ → E} (hf : IntegrableOn f (Ioc 0 s.stop)) :
    HasSum (fun j => ∫ t in s.cell j, f t) (∫ t in Ioc 0 s.stop, f t) := by
  rw [IntegrableOn, ← s.cell_restrict] at hf
  rw [← s.cell_restrict]
  exact hasSum_integral_iUnion s.cell_measurable s.cell_disjoint hf

theorem hasSum_paste {u : ℕ → ℝ → E}
    (hi : ∀ j, IntegrableOn (u j) (s.cell j))
    (hs : Summable (fun j => ∫ t in s.cell j, ‖u j t‖)) :
    HasSum (fun j => ∫ t in s.cell j, u j t) (∫ t in Ioc 0 L, s.paste u t) := by
  have h := s.integrable_paste hi hs
  have eq : (fun j => ∫ t in s.cell j, u j t) =
      (fun j => ∫ t in s.cell j, s.paste u t) :=
    funext fun j => setIntegral_congr_fun (s.cell_measurable j) (s.paste_cell u j).symm
  have hz : ∀ t ∈ Ioc s.stop L, s.paste u t = 0 := fun _ ht => s.paste_after u ht.1.le
  have ht : IntegrableOn (s.paste u) (Ioc s.stop L) :=
    integrableOn_zero.congr_fun (fun _ hx => (hz _ hx).symm) measurableSet_Ioc
  rw [eq, ← Ioc_union_Ioc_eq_Ioc s.stop_pos.le s.fits.le,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h ht,
    setIntegral_eq_zero_of_forall_eq_zero hz, add_zero]
  exact s.hasSum_cells h

/-- Summing weak identities leaves the initial pairing only. -/
theorem integral_of_traces [CompleteSpace E] {f : ℝ → E} {trace : ℕ → E}
    (hf : IntegrableOn f (Ioc 0 s.stop))
    (step : ∀ j, (∫ t in s.cell j, f t) + trace (j+1) = trace j)
    {A : ℝ} (hA : 0 ≤ A) (bound : ∀ j, ‖trace j‖ ≤ A * s.r j) :
    (∫ t in Ioc 0 s.stop, f t) = trace 0 :=
  (s.hasSum_cells hf).unique (s.hasSum_of_bound step hA bound)

/-- Local version for weak integrands given independently on the cells,
including the final interval on which the extension vanishes. -/
theorem integral_paste_of_traces [CompleteSpace E] {u : ℕ → ℝ → E} {trace : ℕ → E}
    (hi : ∀ j, IntegrableOn (u j) (s.cell j))
    (hs : Summable (fun j => ∫ t in s.cell j, ‖u j t‖))
    (step : ∀ j, (∫ t in s.cell j, u j t) + trace (j+1) = trace j)
    {A : ℝ} (hA : 0 ≤ A) (bound : ∀ j, ‖trace j‖ ≤ A * s.r j) :
    (∫ t in Ioc 0 L, s.paste u t) = trace 0 :=
  (s.hasSum_paste hi hs).unique (s.hasSum_of_bound step hA bound)


/-- Transfer a local integration-by-parts identity across every join and
the accumulation time. For a test function φ take ψ = φ'. Writing the pair
explicitly also allows other continuous test weights. The derivative pieces
v need no trace or continuity condition. -/
theorem integration_by_parts [CompleteSpace E] {u v : ℕ → ℝ → E}
    (join : ∀ j, u j (s.time (j+1)) = u (j+1) (s.time (j+1)))
    (cont : ∀ j, ContinuousOn (u j) (Icc (s.time j) (s.time (j+1))))
    (bound : ∀ j, ∀ t ∈ Icc (s.time j) (s.time (j+1)), ‖u j t‖ ≤ s.h j)
    (hi : ∀ j, MemLp (v j) 2 (volume.restrict (s.cell j)))
    (hs : Summable (fun j => ∫ t in s.cell j, ‖v j t‖^2))
    {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (step : ∀ j, (∫ t in s.cell j, ψ t • u j t + φ t • v j t) =
      φ (s.time (j+1)) • u j (s.time (j+1)) - φ (s.time j) • u j (s.time j)) :
    (∫ t in Ioc 0 L, ψ t • s.paste u t + φ t • s.paste v t) = -(φ 0 • u 0 0) := by
  let f := fun t => ψ t • s.paste u t + φ t • s.paste v t
  let T := fun j => -(φ (s.time j) • u j (s.time j))
  have hT : Summable T := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
      hφ.continuousOn
    apply Summable.of_norm_bounded (s.finite.mul_left M)
    intro j
    dsimp only [T]
    rw [norm_neg, norm_smul]
    exact mul_le_mul (hM _ ⟨s.time_nonneg j, ((s.time_lt j).trans s.fits).le⟩)
      (bound j _ ⟨le_rfl, (s.time_strictMono (Nat.lt_succ_self j)).le⟩)
      (norm_nonneg _) ((norm_nonneg _).trans (hM _ ⟨s.time_nonneg j, ((s.time_lt j).trans s.fits).le⟩))
  have hF : IntegrableOn f (Ioc 0 L) := by
    have hv : IntegrableOn (s.paste v) (Ioc 0 L) :=
      (s.memLp_paste hi hs).integrable (by norm_num)
    exact (hψ.smul (s.continuous_paste join cont bound)).integrableOn_Ioc.add
      (hv.continuousOn_smul_of_subset hφ.continuousOn isCompact_Icc measurableSet_Ioc
        Ioc_subset_Icc_self)
  have hb (j : ℕ) : (∫ t in s.cell j, f t) + T (j+1) = T j := by
    have eq : EqOn f (fun t => ψ t • u j t + φ t • v j t) (s.cell j) := by
      intro t ht
      simp only [f, s.paste_cell u j ht, s.paste_cell v j ht]
    rw [setIntegral_congr_fun (s.cell_measurable j) eq, step j, join j]
    dsimp only [T]
    rw [sub_eq_add_neg, add_right_comm, add_neg_cancel, zero_add]
  have hL : s.stop ≤ L := s.fits.le
  have h₁ := hF.mono_set (Ioc_subset_Ioc_right hL)
  have h₂ := hF.mono_set (Ioc_subset_Ioc_left s.stop_pos.le)
  have hz : ∀ t ∈ Ioc s.stop L, f t = 0 := by
    intro t ht
    simp [f, s.paste_after u ht.1.le, s.paste_after v ht.1.le]
  change (∫ t in Ioc 0 L, f t) = _
  rw [← Ioc_union_Ioc_eq_Ioc s.stop_pos.le hL,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h₁ h₂,
    setIntegral_eq_zero_of_forall_eq_zero hz, add_zero,
    (s.hasSum_cells h₁).unique (hasSum_of_traces hb hT)]
  simp [T]

end NavierStokes.Iteration.Schedule
