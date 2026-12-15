module

public import NavierStokes.Remainder.Local
import Mathlib.Tactic.Linarith

/-! # Uniqueness for strong evolutions with continuous drifts

On each sufficiently short subinterval both solutions are small fixed points
of the same quadratic equation in the space of full Stokes data.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Remainder.Evolution

open Strong Linear

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {f d g e q : ℝ → H} {w u : ℝ → V}
    {A : LinearFlow i a b} (h : Evolution i N B a b x f w d g)
    (hc : IsCompactOperator i) (hi : Function.Injective i)

def datum (h : Evolution i N B a b x f w d g) : Data V H a b :=
  (x,(h.rate.add h.elliptic).toLp _)

include hc hi h

theorem datum_rep (A : LinearFlow i a b) :
    EqOn (A.velocity h.datum) w (Icc a b) ∧
      ⇑(A.elliptic h.datum) =ᵐ[timeMeasure a b] g := by
  have hh := change_representatives A.ordered h.stokes (fun _ _ => rfl)
    (h.rate.add h.elliptic).coeFn_toLp.symm h.rate.coeFn_toLp.symm
  obtain ⟨hv,hd⟩ := MaximalBound.unique (maximalBound hc hi A.ordered) A.ordered
    (z := h.datum) (A.solution h.datum) hh
  refine ⟨hv,?_⟩
  change ⇑(h.datum.2 - A.rate h.datum) =ᵐ[timeMeasure a b] g
  rw [hd]
  filter_upwards [Lp.coeFn_sub h.datum.2 (h.rate.toLp _),
    (h.rate.add h.elliptic).coeFn_toLp,h.rate.coeFn_toLp] with t ht ha hb
  change h.datum.2 t = d t + g t at ha
  rw [ht,Pi.sub_apply,ha,hb,add_sub_cancel_left]

theorem datum_fixed (R : Response A N) (hB : ContinuousOn B (Icc a b))
    {F : Strong.Force H a b} (hf : ⇑F =ᵐ[timeMeasure a b] f) :
    h.datum = (x,F) + response A (coefficient hB) h.datum + R.B h.datum h.datum := by
  obtain ⟨hv,hg⟩ := h.datum_rep hc hi A
  let y := h.datum
  let P := coefficient hB
  apply Prod.ext
  · change x = x + 0 + 0
    simp
  change y.2 = F + drift A P y + -(R.conv y y)
  rw [← sub_eq_add_neg]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (F + drift A P y) (R.conv y y),Lp.coeFn_add F (drift A P y),
    drift_ae A P y,R.conv_eq y y,hf,hg,h.equation,(h.rate.add h.elliptic).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with t hs ha hp hn hf' hg' he ht hm
  change y.2 t = d t + g t at ht
  change A.elliptic y t = g t at hg'
  have hv' : A.velocity y t = w t := hv (Ioo_subset_Icc_self hm)
  rw [ht,hs,Pi.sub_apply,ha,Pi.add_apply,hp,hn,hf',hg',hv',
    path_apply _ _ (Ioo_subset_Icc_self hm)]
  exact he

omit hc hi in
theorem datum_radius :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b),
      ‖(h.restrict hs hst ht).datum‖ ≤ r := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuous
  let hf := h.rate.add h.elliptic
  refine ⟨max M ‖hf.toLp _‖,(norm_nonneg _).trans (le_max_right ..),?_⟩
  intro s t hs hst ht
  rw [datum,Prod.norm_def]
  apply max_le_max (hM _ ⟨hs,hst.trans ht⟩)
  rw [Lp.norm_toLp,Lp.norm_toLp]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ (timeMeasure_mono hs ht))

theorem unique (h' : Evolution i N B a b x f u e q)
    (hn : Relative i N) (hB : ContinuousOn B (Icc a b)) (hf : MemLp f 2 (timeMeasure a b)) :
    EqOn w u (Icc a b) := by
  obtain ⟨r,hr,hw⟩ := h.datum_radius
  obtain ⟨r',_,hu⟩ := h'.datum_radius
  let R := max r r'
  have hR : 0 ≤ R := hr.trans (le_max_left ..)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  obtain ⟨T,hT,ht⟩ := small_interval hn hR |M|
  have step {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
      (hlen : t-s < T) (he : w s = u s) : w t = u t := by
    let A := linearFlow hc hi hst
    obtain ⟨J⟩ := response_exists A N
    let hh := h.restrict hs hst htb
    let kk := h'.restrict hs hst htb
    let F := coefficient (hB.mono (Icc_subset_Icc hs htb))
    have hF : ‖F‖ ≤ |M| := (ContinuousMap.norm_le _ (abs_nonneg _)).mpr
      fun t => (hM _ (Icc_subset_Icc hs htb t.property)).trans (le_abs_self _)
    have hs' := ht J F hF hlen
    have hf' := hf.mono_measure (timeMeasure_mono hs htb)
    have ha := hh.datum_fixed hc hi J (hB.mono (Icc_subset_Icc hs htb)) hf'.coeFn_toLp
    have hb := kk.datum_fixed hc hi J (hB.mono (Icc_subset_Icc hs htb)) hf'.coeFn_toLp
    have hw' : ‖hh.datum‖ ≤ 2*R := (hw hs hst htb).trans
      ((show r ≤ R from le_max_left ..).trans (by linarith only [hR]))
    have hu' : ‖kk.datum‖ ≤ 2*R := (hu hs hst htb).trans
      ((show r' ≤ R from le_max_right ..).trans (by linarith only [hR]))
    have hle := Energy.small_response_lipschitz (L := response A F) (B := J.B)
      le_rfl hs' hw' hu' ha hb
    conv_rhs at hle => rw [he,sub_self,norm_zero,mul_zero]
    have he' := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    have h₁ := (hh.datum_rep hc hi A).1 (right_mem_Icc.mpr hst)
    rw [he'] at h₁
    exact h₁.symm.trans ((kk.datum_rep hc hi A).1 (right_mem_Icc.mpr hst))
  have H (n : ℕ) (t : ℝ) (hm : t ∈ Icc a b) (hl : t-a ≤ n*(T/2)) : w t = u t := by
    induction n generalizing t with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at hl
      exact step le_rfl hm.1 hm.2 (hl.trans_lt hT) (h.initial.trans h'.initial.symm)
    | succ n ih =>
      let s := max a (t-T/2)
      have hs : a ≤ s := le_max_left ..
      have hst : s ≤ t := max_le hm.1 (sub_le_self _ (by linarith))
      have hl' : s-a ≤ n*(T/2) := by
        rw [sub_le_iff_le_add]
        apply max_le
        · exact le_add_of_nonneg_left (mul_nonneg (by positivity) (by linarith))
        rw [Nat.cast_succ,add_mul] at hl
        linarith only [hl]
      exact step hs hst hm.2 (by linarith only [hT,show t-T/2 ≤ s from le_max_right ..])
        (ih s ⟨hs,hst.trans hm.2⟩ hl')
  intro t hm
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-a)/(T/2))
  exact H n t hm ((div_lt_iff₀ (by linarith : 0 < T/2)).mp hn).le

end NavierStokes.Remainder.Evolution
