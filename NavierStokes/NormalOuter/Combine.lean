module

public import NavierStokes.NormalOuter.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # Superposition and scalar multiplication of slow coefficients -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.NormalOuter

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k : ℕ} {B M δ : ℝ}
  {U V : SpaceTime d → Point d} {A L W H : ℝ → SpaceTime d → Point d}
  {πA πL πW q : ℝ → SpaceTime d → ℝ}

variable {C r : ℝ} {ι : Type} {J' : Finset ι}

theorem slice_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F}
    (h : ContDiff ℝ ∞ f.uncurry) (θ : ℝ) : ContDiff ℝ ∞ (f θ) :=
  h.comp (contDiff_const.prodMk contDiff_id)

theorem div_add {F G : Point d → Point d} (hf : ContDiff ℝ ∞ F)
    (hg : ContDiff ℝ ∞ G) (x : Point d) :
    Piola.div (F+G) x = Piola.div F x + Piola.div G x := by
  simp only [Piola.div,Piola.tr_eq_sum,fderiv_add (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x),add_apply,PiLp.add_apply,Finset.sum_add_distrib]

theorem grad_add {f g : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Point d) : gradient (f+g) x = gradient f x + gradient g x := by
  rw [gradient,fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),map_add]
  rfl

theorem mix_add {V W : SpaceTime d → Point d} (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (U : SpaceTime d → Point d) :
    mix U (V+W) = mix U V + mix U W := by
  funext z
  simp only [mix,adv,Pi.add_apply,fderiv_add (hV.differentiable (by simp) z)
    (hW.differentiable (by simp) z),add_apply]
  rw [show ((0:ℝ),V z + W z) = (0,V z) + (0,W z) by simp,map_add]
  abel

theorem Anti.add (ha : Anti A) (hl : Anti L) : Anti (A+L) := by
  intro θ
  rw [Pi.add_apply,ha θ,hl θ,Pi.add_apply]
  abel

theorem Anti.smul (ha : Anti A) (r : ℝ) : Anti (r • A) := by
  intro θ
  rw [Pi.smul_apply,ha θ,Pi.smul_apply,smul_neg]

theorem Anti.sum [Fintype ι] {A : ι → ℝ → SpaceTime d → Point d}
    (h : ∀ i, Anti (A i)) : Anti (∑ i, A i) := by
  intro θ
  simp only [Finset.sum_apply,fun i => h i θ,Finset.sum_neg_distrib]

namespace Profile

theorem mono (h : Profile D J k B A) (hb : B ≤ C) : Profile D J k C A :=
  ⟨h.smooth,h.off,fun θ z hz => (h.bound θ z hz).mono hb,h.div⟩

theorem lower (h : Profile D J k B A) {n : ℕ} (hn : n ≤ k) : Profile D J n B A :=
  ⟨h.smooth,h.off,fun θ z hz => (h.bound θ z hz).lower hn,h.div⟩

theorem smul (h : Profile D J k B A) (hr : ‖r‖ ≤ 1) : Profile D J k B (r • A) := by
  refine ⟨h.smooth.const_smul r,?_,?_,?_⟩
  · intro θ t ht x hx
    simp [h.off θ t ht x hx]
  · intro θ z hz
    exact (jet_scale (slice_smooth h.smooth θ).contDiffAt (h.bound θ _ hz) r).mono
      (mul_le_of_le_one_left (h.bound θ z hz).nonneg hr)
  intro θ t x hx
  change Piola.div (r • sectionAt (A θ) t) x = _
  rw [div_smul (section_smooth (slice_smooth h.smooth θ) t),h.div θ t x hx,mul_zero]

theorem add (h : Profile D J k B A) (g : Profile D J k C L) :
    Profile D J k (B+C) (A+L) := by
  refine ⟨h.smooth.add g.smooth,?_,?_,?_⟩
  · intro θ t ht x hx
    simp [h.off θ t ht x hx,g.off θ t ht x hx]
  · exact fun θ z hz => (h.bound θ z hz).add (g.bound θ z hz)
      (slice_smooth h.smooth θ).contDiffAt (slice_smooth g.smooth θ).contDiffAt
  intro θ t x hx
  change Piola.div (sectionAt (A θ) t + sectionAt (L θ) t) x = _
  rw [div_add (section_smooth (slice_smooth h.smooth θ) t)
    (section_smooth (slice_smooth g.smooth θ) t),h.div θ t x hx,g.div θ t x hx,add_zero]

theorem zero : Profile D J k 0 0 :=
  ⟨contDiff_const,fun _ _ _ _ _ => rfl,fun _ z _ => jet_zero k z,
    fun _ _ _ _ => by unfold sectionAt; simp [Piola.div,Piola.tr_eq_sum]⟩

theorem sum [Fintype ι] {A : ι → ℝ → SpaceTime d → Point d} {B : ι → ℝ}
    (h : ∀ i, Profile D J k (B i) (A i)) : Profile D J k (∑ i, B i) (∑ i, A i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

end Profile

namespace Harmonic

theorem mono (h : Harmonic D J k B A πA) (hb : B ≤ C) : Harmonic D J k C A πA :=
  ⟨h.toProfile.mono hb,h.pressure,h.grad⟩

theorem lower (h : Harmonic D J k B A πA) {n : ℕ} (hn : n ≤ k) : Harmonic D J n B A πA :=
  ⟨h.toProfile.lower hn,h.pressure,h.grad⟩

theorem smul (h : Harmonic D J k B A πA) (hr : ‖r‖ ≤ 1) :
    Harmonic D J k B (r • A) (r • πA) := by
  refine ⟨h.toProfile.smul hr,h.pressure.const_smul r,?_⟩
  intro θ t x hx
  change gradient (r • sectionAt (πA θ) t) x = r • A θ (t,x)
  rw [grad_smul (section_smooth (slice_smooth h.pressure θ) t),h.grad θ t x hx]

theorem add (h : Harmonic D J k B A πA) (g : Harmonic D J k C L πL) :
    Harmonic D J k (B+C) (A+L) (πA+πL) := by
  refine ⟨h.toProfile.add g.toProfile,h.pressure.add g.pressure,?_⟩
  intro θ t x hx
  change gradient (sectionAt (πA θ) t + sectionAt (πL θ) t) x = A θ (t,x)+L θ (t,x)
  rw [grad_add (section_smooth (slice_smooth h.pressure θ) t)
    (section_smooth (slice_smooth g.pressure θ) t),h.grad θ t x hx,g.grad θ t x hx]

theorem zero : Harmonic D J k 0 0 0 :=
  ⟨Profile.zero,contDiff_const,fun _ _ _ _ => by unfold sectionAt; simp [gradient]⟩

theorem sum [Fintype ι] {A : ι → ℝ → SpaceTime d → Point d}
    {p : ι → ℝ → SpaceTime d → ℝ} {B : ι → ℝ}
    (h : ∀ i, Harmonic D J k (B i) (A i) (p i)) :
    Harmonic D J k (∑ i, B i) (∑ i, A i) (∑ i, p i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

end Harmonic

end NavierStokes.NormalOuter
