module

public import NavierStokes.Layers.QuantSum
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


theorem curvature_core_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Flow d} {B : ℝ}, ContDiff ℝ ∞ A.uncurry →
      OnClosure D (k+1) A.uncurry B → ∀ z : SpaceTime d,
        z.2 ∈ closure D.carrier → z.2 ∈ T.core →
        JetBound k (fun w : SpaceTime d => T.curvature (A w.1) w.2) z (C*B) := by
  have hu := T.director_smooth.const_smul (2:ℝ)
  have hv : ContDiff ℝ ∞ (Piola.div T.director) :=
    (Piola.tr (d := d)).toContinuousLinearMap.contDiff.comp
      (T.director_smooth.fderiv_right (by simp))
  obtain ⟨U,hU,h₁⟩ := fixed_bound D hu k
  obtain ⟨V,hV,h₂⟩ := fixed_bound D hv k
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := Point d)
  refine ⟨2^k*U + ‖L‖*(2^k*V),add_nonneg (by positivity)
    (mul_nonneg (norm_nonneg _) (by positivity)),?_⟩
  intro A B ha hb z hz hx
  have hs := spatial_smooth ha
  have h₃ := (space_jet ha z (hb z hz)).clm_apply (h₁ z hz) hs.contDiffOn
    (hu.comp contDiff_snd).contDiffOn isOpen_univ (mem_univ _)
  have h₄ := (h₂ z hz).bilinear ((hb z hz).lower (Nat.le_succ _))
    (hv.comp contDiff_snd).contDiffOn ha.contDiffOn isOpen_univ (mem_univ _) L
  apply ((h₃.add h₄ (hs.clm_apply (hu.comp contDiff_snd)).contDiffAt
    ((hv.comp contDiff_snd).smul ha).contDiffAt).mono (le_of_eq (by ring))).congr
  filter_upwards [continuousAt_snd.eventually (T.director_eq hx).eventuallyEq_nhds] with w hw
  change fderiv ℝ (A w.1) w.2 ((2:ℝ) • T.director w.2) +
      Piola.div T.director w.2 • A w.1 w.2 = _
  rw [curvature,Piola.div,Piola.div,hw.self_of_nhds,hw.fderiv_eq,map_smul]

theorem bend_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Flow d} {B : ℝ}, ContDiff ℝ ∞ A.uncurry → 0 ≤ B →
      OnClosure D (k+1) A.uncurry B → OnClosure D k (T.bend A).uncurry (C*B) := by
  obtain ⟨U,hU,h₁⟩ := T.main_bound (k+1)
  obtain ⟨V,hV,h₂⟩ := T.curvature_core_bound k
  refine ⟨V*U,mul_nonneg hV hU,?_⟩
  intro A B ha hB hb z hz
  by_cases hx : z.2 ∈ T.core
  · rw [mul_assoc]
    exact h₂ (A := fun t => T.mainWeight (A t)) (T.mainWeight_family ha) (h₁ ha hB hb) z hz hx
  apply T.off_core_jet (by positivity) _ hx
  intro t x ho
  have h := T.extend_vanish (T.mainJet_capped (A t)) ho
  simp [bend,curvature,mainWeight,h.self_of_nhds,h.fderiv_eq]

theorem weight_bounds (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Flow d} {B : ℝ}, ContDiff ℝ ∞ A.uncurry → 0 ≤ B →
      OnClosure D (k+1) A.uncurry B →
        OnClosure D k (fun z => T.mainWeight (A z.1) z.2) (C*B) ∧
        OnClosure D k (fun z => T.tailWeight (A z.1) z.2) (C*B) ∧
        OnClosure D k (T.bend A).uncurry (C*B) := by
  obtain ⟨U,hU,h₁⟩ := T.main_bound k
  obtain ⟨V,hV,h₂⟩ := T.tail_bound k
  obtain ⟨W,hW,h₃⟩ := T.bend_bound k
  refine ⟨U+V+W,by positivity,?_⟩
  intro A B ha hB hb
  exact ⟨fun z hz => (h₁ ha hB (fun y hy => (hb y hy).lower (Nat.le_succ _)) z hz).mono
    (mul_le_mul_of_nonneg_right (by linarith) hB),
    fun z hz => (h₂ ha hB hb z hz).mono (mul_le_mul_of_nonneg_right (by linarith) hB),
    fun z hz => (h₃ ha hB hb z hz).mono (mul_le_mul_of_nonneg_right (by linarith) hB)⟩

theorem weight_travel {I : Set ℝ} (s : T.Sample I) (ha : ContDiff ℝ ∞ A.uncurry)
    (hb : OnClosure D 1 A.uncurry B) :
    ‖A s.t s.x - A s.t (T.foot s.x)‖ ≤ B * T.depth s.x := by
  have hr : ContDiff ℝ ∞ (A s.t) := ha.comp (contDiff_const.prodMk contDiff_id)
  exact s.travel (fun y _ => hr.differentiable (by simp) y)
    fun y hy => (space_jet ha (s.t,y) (hb _ hy.2)).base

theorem weight_differences :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Flow d} {B : ℝ}, ContDiff ℝ ∞ A.uncurry → 0 ≤ B →
      OnClosure D 2 A.uncurry B → ∀ {I : Set ℝ} (s : T.Sample I),
        ‖T.mainWeight (A s.t) s.x - A s.t (T.foot s.x)‖ ≤ C*B*T.depth s.x ∧
        ‖T.tailWeight (A s.t) s.x - T.tailWeight (A s.t) (T.foot s.x)‖ ≤ C*B*T.depth s.x ∧
        ‖T.bend A s.t s.x - T.bend A s.t (T.foot s.x)‖ ≤ C*B*T.depth s.x := by
  obtain ⟨C,hC,h⟩ := T.weight_bounds 1
  refine ⟨C,hC,?_⟩
  intro A B ha hB hb I s
  obtain ⟨u,v,w⟩ := h ha hB hb
  have h₁ := T.weight_travel (A := fun t => T.mainWeight (A t)) s (T.mainWeight_family ha) u
  rw [T.mainWeight_wall _ (T.foot_mem s.tube)] at h₁
  exact ⟨h₁,T.weight_travel (A := fun t => T.tailWeight (A t)) s (T.tailWeight_family ha) v,
    T.weight_travel s (T.bend_smooth ha) w⟩

end NavierStokes.Domain.TubeWidth
