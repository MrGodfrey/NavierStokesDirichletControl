module

public import NavierStokes.BoundaryEntry.Track
public import NavierStokes.Control.VectorTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform control of the free tail near a fixed form datum

The maximal identity controls both integrated norms using only the change in
the squared form norm and the interval length. The approximation accuracy
can therefore be chosen after the transition length.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Domain Stokes Remainder

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {N : V →L[ℝ] H →L[ℝ] H} {x y : V}
    {a b K C δ ε : ℝ} {w : ℝ → V} {e g : ℝ → H}

private theorem relative (hn : Strong.Relative i N) (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v q, ‖v‖ ≤ K → ContinuousLinearMap.adjoint i q = v →
      ‖i v - N v q‖^2 ≤ C+1/2*‖q‖^2 := by
  obtain ⟨A,hA,h⟩ := hn (K⁻¹*(1/2)) (by positivity)
  let L := ‖i‖*K + K*(A*K)
  refine ⟨2*L^2,by positivity,fun v q hv hq => ?_⟩
  have hu := h v q
  rw [hq] at hu
  have hh : ‖N v q‖ ≤ 1/2*‖q‖+K*(A*K) := by
    refine hu.trans ((mul_le_mul hv (add_le_add_right
      (mul_le_mul_of_nonneg_left hv hA) _) (by positivity) hK.le).trans ?_)
    rw [mul_add,← mul_assoc K _ ‖q‖,← mul_assoc K K⁻¹,mul_inv_cancel₀ hK.ne',one_mul]
  have hi := (i.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have hl : ‖i v - N v q‖ ≤ L + 1/2*‖q‖ := by
    unfold L
    linarith only [hi,hh,norm_sub_le (i v) (N v q)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans (by linarith only [sq_nonneg (L-1/2*‖q‖)])

private theorem uniform_bound (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hab : a ≤ b) (hw : Strong.Solution i N a b x 0 w e g)
    (hC : ∀ v q, ‖v‖ ≤ K → ContinuousLinearMap.adjoint i q = v →
      ‖i v - N v q‖^2 ≤ C+1/2*‖q‖^2)
    (hK : ∀ t ∈ Icc a b, ‖w t‖ ≤ K)
    (hε : ∀ t ∈ Icc a b, ‖w t-y‖ < ε) :
    ‖hw.rate.toLp e‖^2 + 1/2*‖hw.elliptic.toLp g‖^2 ≤ 4*K*ε+(b-a)*C := by
  have h := Evolution.of_solution hw
  have he := h.stokes.maximal hc hi (h.rate.add h.elliptic) (right_mem_Icc.mpr hab)
  simp only [sub_add_cancel_left,Pi.neg_apply,norm_neg] at he
  have hm := intervalIntegral.integral_mono_ae_restrict hab
    (sq_interval (h.rate.add h.elliptic) hab)
    ((intervalIntegrable_const (c := C)).add ((sq_interval h.elliptic hab).const_mul (1/2))) (by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      filter_upwards [hw.equation,hw.adjoint,ae_restrict_mem measurableSet_Ioo] with t ht ht' hs
      rw [Pi.add_apply,ht,Pi.zero_apply,zero_add]
      exact hC _ _ (hK _ (Ioo_subset_Icc_self hs)) ht')
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((sq_interval h.elliptic hab).const_mul (1/2)),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,smul_eq_mul] at hm
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hu : ‖w a‖ - ‖w b‖ ≤ 2*ε := by
    have h' := norm_sub_le_norm_sub_add_norm_sub (w a) y (w b)
    rw [norm_sub_rev y] at h'
    linarith only [norm_sub_norm_le (w a) (w b),h',hε a ha,hε b hb]
  have hs : ‖w a‖ + ‖w b‖ ≤ 2*K := by linarith only [hK a ha,hK b hb]
  have hp : 0 ≤ ε := (norm_nonneg _).trans (hε a ha).le
  have hd := mul_le_mul hu hs (by positivity) (by positivity)
  rw [hw.initial] at hd
  rw [norm_sq_interval hw.rate hab,norm_sq_interval hw.elliptic hab]
  linarith only [he,hm,hd]

theorem small_free_tail (hc : IsCompactOperator i) (hi : Function.Injective i)
    (hn : Strong.Relative i N) (y : V) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {a b : ℝ} {x : V} {w : ℝ → V} {e g : ℝ → H},
      a ≤ b → b-a ≤ ε → Strong.Solution i N a b x 0 w e g →
      (∀ t ∈ Icc a b, ‖w t-y‖ < ε) →
      (∀ t ∈ Icc a b, ‖w t‖ ≤ ‖y‖+1) ∧ TimeBound a b e δ ∧ TimeBound a b g δ := by
  let K := ‖y‖ + 1
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨C,hC,h⟩ := relative hn hK
  let ε := min 1 ((δ^2 / 2)/(4*K+C))
  have hε : 0 < ε := by unfold ε; positivity
  have hs : ε*(4*K+C) ≤ δ^2/2 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨ε,hε,?_⟩
  intro a b x w e g hab hh hw hy
  have hm (t) (ht : t ∈ Icc a b) : ‖w t‖ ≤ K := by
    unfold K
    linarith only [norm_sub_norm_le (w t) y,hy t ht,show ε ≤ 1 from min_le_left ..]
  have hu := uniform_bound hc hi hab hw h hm hy
  have hc' := mul_le_mul_of_nonneg_right hh hC
  refine ⟨hm,⟨hw.rate,le_of_pow_le_pow_left₀ two_ne_zero hδ.le ?_⟩,
    ⟨hw.elliptic,le_of_pow_le_pow_left₀ two_ne_zero hδ.le ?_⟩⟩
  · linarith only [hu,hs,hc',sq_nonneg ‖hw.elliptic.toLp g‖,sq_nonneg δ]
  · linarith only [hu,hs,hc',sq_nonneg ‖hw.rate.toLp e‖]


variable {d : ℕ} [NeZero d] {D : Domain d}
    {N₀ : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {Q : Set (Point d)} {r : ℝ}

theorem vector_tail_track (h : D.ShortDrive N₀ Q)
    (hn : Strong.Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N₀)
    (y : D.VGraph) (hr : 0 < r) :
    ∃ T : ℝ, 0 < T ∧ ∀ {a τ b c η : ℝ}, a < τ → τ < b → b < c → c ≤ b+T →
      0 < η → ∀ x : D.VGraph, ∃ A : D.VectorArc N₀ Q a τ b x, c < A.stop ∧
        ‖D.massInclusion (A.w b) - D.massInclusion y‖ < η ∧
        Track D b c (D.massInclusion ∘ A.w) (‖y‖+1) r := by
  let δ := r / (1+‖shiftedH2 D‖)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨ε,hε,hfree⟩ := small_free_tail (V := D.VGraph) (H := D.Velocity) (i := D.massInclusion)
    D.massInclusion_compact D.massInclusion_injective hn y hδ
  obtain ⟨T,hT,htail⟩ := h.vector_tail hn y hε
  refine ⟨min T ε,by positivity,?_⟩
  intro a τ b c η ha hb hc hcb hη x
  have ht : c ≤ b+T := hcb.trans (add_le_add_right (min_le_left _ _) _)
  have he : c-b ≤ ε := by linarith only [hcb,min_le_right T ε]
  obtain ⟨A,hA,hgap,hnear⟩ := htail ha hb (show 0 < η/(1+‖D.massInclusion‖) by positivity) x
  have hstop := ht.trans_lt hA
  have hsol := ((Evolution.of_solution A.strong).restrict (ha.trans hb).le hc.le hstop.le).to_solution
  have hz : Pressure.bodySlice D A.smooth.continuous =ᵐ[timeMeasure b c] 0 :=
    bodySlice_zero A.smooth.continuous (fun t ht' z => image_eq_zero_of_notMem_tsupport
      (fun h' => ht'.1.not_ge (A.support h').1.2.le))
  have h₀ := hsol.replace_force hz
  obtain ⟨hk,he,hg⟩ := hfree hc.le he h₀ (fun _ hs => hnear _ ⟨hs.1,hs.2.trans ht⟩)
  refine ⟨A,hstop,?_,(track_of_solution h₀ (by positivity) hk he hg).mono le_rfl ?_⟩
  · rw [← map_sub]
    apply (D.massInclusion.le_opNorm _).trans_lt
    have h₁ := (lt_div_iff₀ (by positivity)).mp hgap
    linarith only [h₁,norm_nonneg (A.w b-y)]
  rw [← one_add_mul,show (1+‖shiftedH2 D‖)*δ = r from mul_div_cancel₀ _ (by positivity)]

end NavierStokes.Linear.Boundary.Entry
