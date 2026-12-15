module

public import NavierStokes.NormalOuter.Combine
import Mathlib.Tactic.Abel

/-! # Superposition of the projected interactions -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

namespace Corrects

variable {C r : ℝ} {ι : Type}

theorem mono (h : Corrects D J k B U A H q) (hb : B ≤ C) :
    Corrects D J k C U A H q :=
  ⟨h.toProfile.mono hb,h.pressure,h.anti,h.tangent,h.fast⟩

theorem lower (h : Corrects D J k B U A H q) {n : ℕ} (hn : n ≤ k) :
    Corrects D J n B U A H q :=
  ⟨h.toProfile.lower hn,h.pressure,h.anti,h.tangent,h.fast⟩

theorem smul (h : Corrects D J k B U A H q) (ha : ContDiff ℝ ∞ A.uncurry) (hr : ‖r‖ ≤ 1) :
    Corrects D J k B U (r • A) (r • H) (r • q) := by
  refine ⟨h.toProfile.smul hr,h.pressure.const_smul r,h.anti.smul r,?_,?_⟩
  · intro θ t x hx
    simp [real_inner_smul_right,h.tangent θ t x hx]
  intro θ t x hx
  change HasDerivAt (fun a => r • H a (t,x))
    (gradient (r • sectionAt (q θ) t) x - mix U (r • A θ) (t,x)) θ
  rw [grad_smul (section_smooth (slice_smooth h.pressure θ) t),
    mix_smul (slice_smooth ha θ),Pi.smul_apply,← smul_sub]
  exact (h.fast θ t x hx).const_smul r

theorem add (h : Corrects D J k B U A H q) (g : Corrects D J k C U L W πL)
    (ha : ContDiff ℝ ∞ A.uncurry) (hl : ContDiff ℝ ∞ L.uncurry) :
    Corrects D J k (B+C) U (A+L) (H+W) (q+πL) := by
  refine ⟨h.toProfile.add g.toProfile,h.pressure.add g.pressure,h.anti.add g.anti,?_,?_⟩
  · intro θ t x hx
    simp [inner_add_right,h.tangent θ t x hx,g.tangent θ t x hx]
  intro θ t x hx
  change HasDerivAt (fun a => H a (t,x)+W a (t,x))
    (gradient (sectionAt (q θ) t + sectionAt (πL θ) t) x - mix U (A θ + L θ) (t,x)) θ
  rw [grad_add (section_smooth (slice_smooth h.pressure θ) t)
    (section_smooth (slice_smooth g.pressure θ) t),
    mix_add (slice_smooth ha θ) (slice_smooth hl θ),Pi.add_apply,add_sub_add_comm]
  exact (h.fast θ t x hx).add (g.fast θ t x hx)

theorem zero : Corrects D J k 0 U 0 0 0 := by
  refine ⟨Profile.zero,contDiff_const,fun _ => by simp,fun _ _ _ _ => by simp,?_⟩
  intro θ t x _
  have h : mix U 0 (t,x) = 0 := by
    simp [mix,adv,show fderiv ℝ U (t,x) (0,0) = 0 from map_zero _]
  have he : gradient (sectionAt (0 : SpaceTime d → ℝ) t) x = 0 := by
    unfold sectionAt
    simp [gradient]
  simp only [Pi.zero_apply,he,h,sub_zero]
  exact hasDerivAt_const _ _

theorem sum [Fintype ι] {A H : ι → ℝ → SpaceTime d → Point d}
    {q : ι → ℝ → SpaceTime d → ℝ} {B : ι → ℝ}
    (h : ∀ i, Corrects D J k (B i) U (A i) (H i) (q i))
    (ha : ∀ i, ContDiff ℝ ∞ (A i).uncurry) :
    Corrects D J k (∑ i, B i) U (∑ i, A i) (∑ i, H i) (∑ i, q i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    apply (h i).add ih (ha i)
    unfold Function.uncurry
    simp only [Finset.sum_apply]
    exact ContDiff.sum fun j _ => ha j

end Corrects

end NavierStokes.NormalOuter
