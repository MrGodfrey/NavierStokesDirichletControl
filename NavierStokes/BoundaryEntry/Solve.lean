module

public import NavierStokes.BoundaryEntry.Residual
public import NavierStokes.Remainder.SlowExact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Corrections on a splice with a uniform tolerance -/

@[expose] public section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

namespace NavierStokes.Linear.Boundary.Entry

open Domain Pressure Remainder Strong

variable {d : ℕ} [NeZero d] {D : Domain d} {a b s t K L M R r η : ℝ}
    {u v f : D.Path} {P Q Z : Pair d}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}

omit [NeZero d] in
theorem load (D : Domain d) (Z : Pair d) (a b : ℝ) :
    ∃ F : NavierStokes.Force d, ∃ hF : ContDiff ℝ ∞ F,
      (∀ t ∈ Icc a b, ∀ x ∈ D.carrier, F (t,x) = -D.pointNS Z.U Z.p t x) ∧
        Cancels D Z a b (bodySlice D hF.continuous) := by
  have hh := D.closedNS_joint Z.smooth.contDiffOn (p := Z.p) Z.pressure.contDiffOn
  obtain ⟨F,hF,_,he⟩ := D.extend_cylinder (a := a) (b := b)
    (hh.neg.mono (prod_mono (subset_univ _) Subset.rfl))
  have h (t) (ht : t ∈ Icc a b) (x) (hx : x ∈ D.carrier) :
      F (t,x) = -D.pointNS Z.U Z.p t x := by
    rw [← D.closedNS_eq _ _ _ hx]
    exact (@he (t,x) ⟨ht,subset_closure hx⟩).symm
  exact ⟨F,hF,h,fun t ht => (bodySlice_ae D hF.continuous t).trans
    ((ae_restrict_mem D.isOpen.measurableSet).mono (h _ ht))⟩

theorem solve (hd : d = 2 ∨ d = 3)
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    (a b K M L : ℝ) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ {s : ℝ} {u v f : D.Path} {P Q Z : Pair d} {x : D.VGraph},
      Link D a s b u v P Q → (∀ t ∈ Icc a b, Z.SameNear (splice P Q a s) t) →
      Cancels D Z a b f → Track D a b u K M → Track D a s u K r → Track D a s v L r →
      ‖v a - u a‖ ≤ Real.sqrt (s-a)*r → ‖x‖ ≤ r →
      ∃ w e g, Evolution (V := D.VGraph) (H := D.Velocity)
        D.massInclusion N (Z.bg.forward D) a b x f w e g ∧ ∀ t ∈ Icc a b, ‖w t‖ < η := by
  obtain ⟨δ,hδ,hs⟩ := perturbation (V := D.VGraph) (H := D.Velocity) (i := D.massInclusion)
    D.massInclusion_compact D.massInclusion_injective hn (driftCost D hd a b M) hη
  obtain ⟨C,hC,hc⟩ := residual_bound D hd K L
  let r := min (min 1 δ) (δ/C)
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have hrδ : r ≤ δ := (min_le_left ..).trans (min_le_right ..)
  have hcr : C*r ≤ δ := by rw [mul_comm]; exact (le_div_iff₀ hC).mp (min_le_right ..)
  refine ⟨r,hr,?_⟩
  intro s u v f P Q Z x h hz hf hu hu' hv hgap hx
  exact hs (h.short.le.trans h.last) (Z.bg.forward_smooth D).continuous.continuousOn
    (h.drift hd hz hu hv hr₁) ((hc h hz hf hu' hv hgap).mono hcr) (hx.trans hrδ)

omit [NeZero d] in
theorem zero_on (hn : Relative (V := D.VGraph) (H := D.Velocity) D.massInclusion N)
    {w : ℝ → D.VGraph} {e g : D.Path}
    (h : Evolution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion N (Z.bg.forward D) a b 0 f w e g)
    (hf : Cancels D Z a b f) (hs : s ∈ Icc a b)
    (hp : ∀ t ∈ Icc a s, Z.ExactAt D t) : w s = 0 := by
  have hz : f =ᵐ[timeMeasure a s] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hf.zero ⟨ht.1.le,ht.2.le.trans hs.2⟩ (hp _ (Ioo_subset_Icc_self ht))
  have hh : Evolution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion N (Z.bg.forward D) a s 0 f 0 0 0 := by
    refine ⟨rfl,continuousOn_const,MemLp.zero,MemLp.zero,fun _ _ => by simp,
      ae_of_all _ fun _ => map_zero _,?_⟩
    filter_upwards [hz] with t ht
    simp [ht]
  have hw := h.restrict le_rfl hs.1 hs.2
  rw [h.initial] at hw
  exact hw.unique D.massInclusion_compact D.massInclusion_injective hh hn
    (Z.bg.forward_smooth D).continuous.continuousOn (MemLp.zero.ae_eq hz.symm)
    (right_mem_Icc.mpr hs.1)

end NavierStokes.Linear.Boundary.Entry
