module

public import NavierStokes.BoundaryEntry.Quadratic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # L² control of the actual residual of a splice -/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Domain Pressure

variable {d : ℕ} {D : Domain d} {a b s t K L M R r : ℝ}
    {u v f : D.Path} {P Q Z : Pair d}

def Cancels (D : Domain d) (Z : Pair d) (a b : ℝ) (f : D.Path) : Prop :=
  ∀ t ∈ Icc a b, ⇑(f t) =ᵐ[D.bulk] fun x => -D.pointNS Z.U Z.p t x

theorem Cancels.zero (h : Cancels D Z a b f) (ht : t ∈ Icc a b)
    (he : Z.ExactAt D t) : f t = 0 := by
  apply Lp.ext
  filter_upwards [h t ht,ae_restrict_mem D.isOpen.measurableSet,
    Lp.coeFn_zero (Point d) 2 D.bulk] with x hx hm hz
  rw [hx,(he x hm).2,neg_zero,hz];rfl

theorem Cancels.restrict (h : Cancels D Z a b f) {c e : ℝ} (ha : a ≤ c) (hb : e ≤ b) :
    Cancels D Z c e f := fun t ht => h t (Icc_subset_Icc ha hb ht)

private def weight₂ (a s t : ℝ) := weight a s t * (weight a s t - 1)

private theorem weight₂_bound (a s t : ℝ) : ‖weight₂ a s t‖ ≤ 1 := by
  have ht := weight_mem a s t
  rw [weight₂,norm_mul,Real.norm_of_nonneg ht.1,norm_sub_rev,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (mul_le_of_le_one_right ht.1 (sub_le_self _ ht.1)).trans ht.2

private theorem error_eq (h : Link D a s b u v P Q)
    (hz : ∀ t ∈ Icc a b, Z.SameNear (splice P Q a s) t)
    (hf : Cancels D Z a b f) {y : D.Velocity}
    (hy : ∀ W : Point d → Point d, ContDiff ℝ ∞ W →
      ⇑((v-u) t) =ᵐ[D.bulk] W → ⇑y =ᵐ[D.bulk] fun x => fderiv ℝ W x (W x))
    (ht : t ∈ Icc a s) :
    deriv (weight a s) t • (v-u) t + weight₂ a s t • y = -f t := by
  have ht' : t ∈ Icc a b := ⟨ht.1,ht.2.trans h.last⟩
  have hq := h.before t ht
  have hnear := hz t ht'
  by_cases hl : t < a+(s-a)/3
  · have he := splice_left P Q h.short hl
    have hzero := hf.zero ht' (hnear.exactAt (he.exactAt hq.1))
    have hc : weight a s =ᶠ[𝓝 t] fun _ => 1 := weight_left h.short hl
    rw [hzero,neg_zero,hc.deriv_eq,deriv_const,zero_smul,weight₂,hc.eq_of_nhds,
      sub_self,mul_zero,zero_smul,add_zero]
  have hp := h.after t ⟨by linarith [h.short],ht'.2⟩
  have hd : ⇑((v-u) t) =ᵐ[D.bulk] (Q.U t - P.U t) := by
    rw [Pi.sub_apply]
    filter_upwards [Lp.coeFn_sub (v t) (u t),hp.2,hq.2] with x hx hu hv
    rw [hx,Pi.sub_apply,hu,hv,Pi.sub_apply]
  have he := hy _ ((Q.slice t).sub (P.slice t)) hd
  apply Lp.ext
  filter_upwards [he,hd,ae_restrict_mem D.isOpen.measurableSet,hf _ ht',
    Lp.coeFn_neg (f t),Lp.coeFn_add (deriv (weight a s) t • (v-u) t) (weight₂ a s t • y),
    Lp.coeFn_smul (deriv (weight a s) t) ((v-u) t),Lp.coeFn_smul (weight₂ a s t) y]
    with x hy' hd' hx hf' hn ha hb hc
  rw [ha,Pi.add_apply,hb,hc,Pi.smul_apply,Pi.smul_apply,hy',hd',Pi.sub_apply,
    hn,Pi.neg_apply,hf',neg_neg,hnear.ns]
  exact (P.blend_ns Q (weight_smooth a s) hx (hp.1 x hx).2 (hq.1 x hx).2).symm

theorem residual_bound (D : Domain d) (hd : d = 2 ∨ d = 3) (K L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a s b r : ℝ} {u v f : D.Path} {P Q Z : Pair d},
      Link D a s b u v P Q → (∀ t ∈ Icc a b, Z.SameNear (splice P Q a s) t) →
      Cancels D Z a b f → Track D a s u K r → Track D a s v L r →
      ‖v a - u a‖ ≤ Real.sqrt (s-a)*r → TimeBound a b f (C*r) := by
  obtain ⟨A,hA,ha⟩ := derivative_bound (D := D)
  obtain ⟨B,hB,hb⟩ := quadratic_bound D hd (L+K)
  refine ⟨A+2*B,by positivity,?_⟩
  intro a s b r u v f P Q Z h hz hf hu hv hgap
  have hdiff := hv.sub hu
  have h₁ := ha h.short h.length hdiff hgap
  obtain ⟨q,hq,he⟩ := hb hdiff
  have hw := (weight_smooth a s).continuous
  have h₂ := hq.smul (χ := weight₂ a s) (hw.mul (hw.sub continuous_const)) (weight₂_bound a s)
  have h₃ : TimeBound a s (-f) ((A+2*B)*r) := by
    refine ((h₁.add h₂).mono (le_of_eq (by ring))).congr ?_
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with t ht hm
    exact error_eq h hz hf ht (Ioo_subset_Icc_self hm)
  refine TimeBound.extend_zero h.short.le h.last ?_ ?_
  · have hm := h₃.mem.aestronglyMeasurable.neg
    rw [neg_neg] at hm
    exact h₃.dominated hm (ae_of_all _ fun t => by rw [Pi.neg_apply,norm_neg])
  intro t ht
  have ht' : t ∈ Icc a b := ⟨h.short.le.trans ht.1.le,ht.2.le⟩
  exact hf.zero ht' ((hz t ht').exactAt (h.tail (Ioo_subset_Icc_self ht)).1)

end NavierStokes.Linear.Boundary.Entry
