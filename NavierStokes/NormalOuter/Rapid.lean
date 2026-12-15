module

public import NavierStokes.NormalOuter.RapidPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform rapid-correction criterion for the normal exterior field plus layer -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}


open Real Layers Pressure MeasureTheory Remainder

theorem rapid (D : Domain d) (a b : ℝ) (hu : ContDiff ℝ ∞ U)
    {C c κ : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hc : 0 < c) (hκ : 0 < κ) :
    ∃ M' ρ : ℝ, 0 ≤ M' ∧ 0 < ρ ∧
    (∀ t ∈ Icc a b, ∀ x ∈ D.carrier, ‖U (t,x)‖ ≤ M' ∧
      D.wallDist x * ‖fderiv ℝ (sectionAt U t) x‖ ≤ M') ∧
    ∀ {J k B δ A L W H πA πL πW q} {V R : SpaceTime d → Point d},
      Data D J k M B U A L W H πA πL πW q → B ∈ Icc 0 1 → δ ∈ Ioc 0 ρ →
      ContDiff ℝ ∞ V →
      (∀ t ∈ Icc a b, ∀ x ∈ D.carrier,
        ‖V (t,x)‖ ≤ C*(√δ)⁻¹ * envelope D c δ x ∧
        ‖fderiv ℝ (sectionAt V t) x‖ ≤ C*(√δ)⁻¹ * δ⁻¹ * envelope D c δ x) →
      ∀ hR : Continuous R, (∀ t ∈ Icc a b, lpNorm (sectionAt R t) 2 D.bulk ≤ C*(√δ)⁻¹) →
      (∀ t ∈ Icc a b, lpNorm (fun x => D.wallDist x • R (t,x)) 2 D.bulk ≤ C*√δ) →
      Rapid D (sectionAt (U + velocity δ A L W H + V)) hR a b (√δ) M' κ := by
  obtain ⟨N,hN,hn⟩ := background_bound D a b hu
  let K := C*(2/c)*(2/(c/2))
  have hK : 0 ≤ K := by unfold K; positivity
  let ρ := min 1 ((κ/(K+1))^2)
  let M' := N+4*M+C + (N*(N+4*M)+C*(2/c)) + π/2*M
  have hm : N+4*M+C ≤ M' := by
    unfold M'
    apply le_add_of_le_of_nonneg
    · exact le_add_of_nonneg_right (by positivity)
    · positivity
  have hm' : N*(N+4*M)+C*(2/c) ≤ M' := by
    unfold M'
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hp : π/2*M ≤ M' := le_add_of_nonneg_left (by positivity)
  have hcm : C ≤ M' := (le_add_of_nonneg_left (by positivity)).trans hm
  refine ⟨M',ρ,hC.trans hcm,by unfold ρ; positivity,fun t ht x hx => ?_,?_⟩
  · obtain ⟨hr,hs,hd⟩ := hn t ht x hx
    refine ⟨hs.trans (by linarith),?_⟩
    exact (mul_le_mul hr (hd.trans (le_add_of_nonneg_right (by positivity)))
      (norm_nonneg _) hN).trans ((le_add_of_nonneg_right (by positivity)).trans hm')
  intro J k B δ A L W H πA πL πW q V R h hb hd hv hl hR hr hw
  have hδ : δ ∈ Ioc (0:ℝ) 1 := ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  have hd₀ := hd.1
  have hκ' : K*√δ ≤ κ := by
    have hs := sqrt_le_sqrt (hd.2.trans (min_le_right _ _))
    rw [sqrt_sq (by positivity)] at hs
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sqrt_nonneg _)
      ).trans ((le_div_iff₀' (by positivity : 0 < K+1)).mp hs)
  have hpt (t) (ht : t ∈ Ioo a b) (x) (hx : x ∈ D.carrier) :=
    h.rapid_point hM hb hδ hc hC hN hv hx (hn t (Ioo_subset_Icc_self ht) x hx)
      (hl t (Ioo_subset_Icc_self ht) x hx)
  have hp' : π/2*(M*B)*δ ≤ M' := by
    have hb₀ := hb.1
    exact (mul_le_of_le_one_right (by positivity) hδ.2).trans
      ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hM hb.2) (by positivity)).trans hp)
  have hpA := h.leading.toProfile
  refine ⟨fun t ht x hx => (hpt t ht x hx).1.trans hm,
    fun t ht x hx => (hpt t ht x hx).2.1.trans hm',fun t ht => ?_,
    fun t ht => (hw t (Ioo_subset_Icc_self ht)).trans (mul_le_mul_of_nonneg_right hcm
      (sqrt_nonneg _)),multiplier δ A,multiplier_smooth h.leading.smooth δ,
    fun t _ x hx => (hpA.multiplier_bound hd₀ t (subset_closure hx)).trans hp',?_⟩
  · rw [bodySlice,Lp.norm_toLp]
    apply (mul_le_mul_of_nonneg_left (hr t (Ioo_subset_Icc_self ht)) (sqrt_nonneg _)).trans
    rw [mul_left_comm,mul_inv_cancel₀ (sqrt_pos.mpr hd₀).ne',mul_one]
    exact hcm
  · intro t ht
    refine ⟨oscillating δ A t,oscillating_cont h.leading.smooth δ t,fun x hx => ?_⟩
    rw [sq_sqrt hd₀.le]
    exact ⟨(hpA.oscillating_bound δ t (subset_closure hx)).trans
      ((mul_le_of_le_one_right hM hb.2).trans (by linarith)),
      (hpA.multiplier_rate h.oddA hd₀ t (subset_closure hx)).trans hp',
      (hpt t ht x hx).2.2.trans (add_le_add
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hκ')⟩

end NavierStokes.NormalOuter
