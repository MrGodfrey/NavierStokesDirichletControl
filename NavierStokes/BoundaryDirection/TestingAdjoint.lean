module

public import NavierStokes.BoundaryDirection.TestingPath
public import NavierStokes.Linear.SmoothingWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalized adjoint tests of the antiperiodic error -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Linear.Smoothing Real

variable {d : ℕ} {D : Domain d} {G : Background d} {a b p q s t h δ B M σ : ℝ}
  {R : ℝ → ℝ → Point d → Point d} {k : ℕ}


open Strong Stokes
theorem adjoint_testing_jets (D : Domain d) (G : Background d) (p q : ℝ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {a h : ℝ}, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 →
    ∀ {y : D.VGraph} {v : ℝ → D.VGraph} {l : D.Path}, ‖D.massInclusion y‖ = 1 →
    Linear.Solution D.massInclusion (G.reversed D a (a+15*h/16)) a (a+15*h/16) y 0 v l →
    ∀ t ∈ Ioo a (a+59*h/64), JetBound k (v ∘ reflect a (a+15*h/16)) t (C * (h/64)⁻¹^N) := by
  obtain ⟨M,hM,hj⟩ := JetBound.compact (G.backward_smooth D) (isCompact_Icc (a := p) (b := q)) k
  obtain ⟨N,hN⟩ := time_jet_bound (V := D.VGraph) (H := D.Velocity) k
  obtain ⟨C,hC,hc⟩ := hN M hM
  let K := 1+(2+M^2)*Real.exp (M^2)
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨C*2^N*K,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))) hk,N+1,?_⟩
  intro a h ha hb hh y v l hy hv t ht
  let s := a+15*h/16
  let δ := h/64
  have hδ : 0 < δ := by unfold δ; linarith [hh.1]
  have hδ' : δ ≤ 1 := by unfold δ; linarith [hh.2]
  have hs : s ≤ q := by unfold s; linarith [hh.1]
  have hs' : s-a ≤ 1 := by unfold s; linarith [hh.2]
  have he : a+δ/2 ≤ s := by unfold δ s; linarith [hh.1]
  have hB (z : ℝ) (hz : z ∈ Icc a s) : JetBound k (G.reversed D a s) z M :=
    (hj _ (Icc_subset_Icc ha hs (reflect_mem hz))).reflect
  have hsm := G.reversed_smooth D a s
  have hr := hv.regular_mass D.massInclusion_compact D.massInclusion_injective
    (half_pos hδ) he hs' ⟨hsm.continuous.continuousOn,fun z hz => (hB z hz).base⟩
  rw [hy,mul_one] at hr
  have hi : Ioo (a+δ/2) s ⊆ Ioo a s := Ioo_subset_Ioo (by linarith) le_rfl
  have hu := (hv.localForm D.massInclusion_compact D.massInclusion_injective
    hsm contDiff_const).mono isOpen_Ioo hi
  have ht' : reflect a s t ∈ Ioo (a+δ/2) s := by
    unfold reflect δ s
    constructor <;> linarith [ht.1,ht.2,hh.1]
  have hgap : a+δ/2+δ/2 ≤ reflect a s t := by unfold reflect δ s; linarith [ht.2]
  have hn : 0 ≤ K*δ⁻¹ := mul_nonneg (zero_le_one.trans hk) (by positivity)
  have hu' := hc D.massInclusion_compact D.massInclusion_injective hsm hu
    (fun z hz => hB z (Ioo_subset_Icc_self (hi hz)))
    (fun z hz => ⟨(hr z (Ioo_subset_Icc_self hz)).trans (regularCost_le M hδ hδ'),
      JetBound.zero_fun k z hn⟩) (half_pos hδ) (by linarith) _ ht' hgap
  refine hu'.reflect.mono (le_of_eq ?_)
  change C * (δ/2)⁻¹ ^ N * (K * δ⁻¹) = C*2^N*K * δ⁻¹^(N+1)
  rw [inv_div,div_eq_mul_inv,mul_pow,pow_succ]
  ring

theorem test_oscillation (D : Domain d) (G : Background d) (p q : ℝ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, ∀ {a h σ δ B : ℝ}, p ≤ a → a+h ≤ q → h ∈ Ioc 0 1 →
    0 < σ → 0 < δ → 0 ≤ B →
    ∀ {R} (r : LinearOscillation D a h σ k B R)
      {y : D.VGraph} {v : ℝ → D.VGraph} {l : D.Path}, ‖D.massInclusion y‖ = 1 →
    Linear.Solution D.massInclusion (G.reversed D a (a+15*h/16)) a (a+15*h/16) y 0 v l →
    |∫ t, ⟪r.path t (t/δ^2),D.massInclusion (v (reflect a (a+15*h/16) t))⟫
      ∂timeMeasure a (a+15*h/16)| ≤ C*h⁻¹^N*(B*δ^(2*k)) := by
  obtain ⟨C,hC,N,hN⟩ := adjoint_testing_jets D G p q k
  have hc := zero_lt_one.trans_le hC
  let K := (π/2)^k * 2^k * C * 64^N
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨1+K,le_add_of_nonneg_right hk,N,?_⟩
  intro a h σ δ B ha hb hh hσ hd hB R r y v l hy hv
  have ht := hh.1
  let s := a+15*h/16
  let c := a+59*h/64
  have hs : ContDiffOn ℝ ∞ (v ∘ reflect a s) (Ioo a c) := by
    apply (hv.time_smooth D.massInclusion_compact D.massInclusion_injective
      (G.reversed_smooth D _ _)).comp
    · exact (contDiff_const.sub contDiff_id).contDiffOn
    intro t hz
    unfold reflect s
    unfold c at hz
    constructor <;> linarith [hz.1,hz.2]
  have htest := r.pair hσ hh (by unfold c; linarith : a+29*h/32 < c) (by unfold c; linarith)
    hd hB (by positivity) hs (hN ha hb hh hy hv)
  let F := fun t => ⟪r.path t (t/δ^2),D.massInclusion (v (reflect a s t))⟫
  have he (b : ℝ) (hbc : c ≤ b) :
      (∫ t, F t ∂timeMeasure a b) = ∫ t, F t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht'
    have hzero : t ∉ Icc (a+σ/2) (a+29*h/32) := by
      intro hm
      apply ht'
      unfold c at hbc
      constructor <;> linarith [hm.1,hm.2]
    unfold F
    rw [r.path_off hzero,inner_zero_left]
  change |∫ t, F t ∂timeMeasure a s| ≤ _
  rw [he s (by unfold s c; linarith),← he c le_rfl]
  refine htest.trans ?_
  rw [inv_div,div_eq_mul_inv (64:ℝ) h,mul_pow]
  calc
    _ = K*h⁻¹^N*(B*δ^(2*k)) := by unfold K; ring
    _ ≤ _ := by gcongr; linarith

end NavierStokes.BoundaryDirection
