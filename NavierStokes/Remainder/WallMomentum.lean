module

public import NavierStokes.Remainder.FullRate
public import NavierStokes.Remainder.WallEquation
public import NavierStokes.Strong.Work
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering pressure and a solution with scalar normal trace

The time derivative is tested only against the zero-trace form domain.
No boundary work or energy inequality is assumed for the prescribed lift. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Remainder

open Domain Strong Linear

variable {d : ℕ} {D : Domain d} {G : Background d} {a b s t δ C H M : ℝ}
    {v : D.VGraph} {W : Point d → Point d} {hd : d = 2 ∨ d = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}


open Pressure

variable {p : ℝ → Point d → ℝ} {f : D.Path}
    {w : ℝ → D.VGraph} {r q : D.Path} {x : D.VGraph} [NeZero d]

theorem Evolution.full_weak
    (hw : Evolution (V := D.VGraph) (H := D.Velocity) D.VEmbed N (G.forward D)
      a b x (-f) w r q)
    (h : SmoothBalance D G p f a b) (hc : Realizes D hd N) (hab : a ≤ b) :
    FullWeak hd (totalJet D G w) a b := by
  intro φ hφ _ hs
  let v := D.VEmbed ∘ φ
  have hv : ContDiff ℝ 1 v := D.VEmbed.contDiff.comp (hφ.of_le (by simp))
  have ha : φ a = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl a) (hs h).1
  have hb : φ b = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl b) (hs h).2
  have hh (t : ℝ) : HasDerivAt v (D.VEmbed (deriv φ t)) t :=
    D.VEmbed.hasFDerivAt.comp_hasDerivAt t ((hφ.differentiable (by simp) t).hasDerivAt)
  have hG := (bodySlice_smooth D G.smooth).of_le (by simp : 1 ≤ (∞ : ℕ∞ω))
  have hu : AbsolutelyContinuousOnInterval (totalVelocity D G w) a b :=
    hG.contDiffOn.absolutelyContinuousOnInterval.add (hw.stokes.ac hab)
  have hd' : ∀ᵐ t ∂timeMeasure a b, HasDerivAt (totalVelocity D G w)
      (bodySlice D (timePartial_smooth G.smooth).continuous t + r t) t := by
    filter_upwards [hw.stokes.derivative hab] with t ht
    exact (body_derivative D G t).add ht
  have he := work_test hab hu hv (by simp [v,ha]) (by simp [v,hb]) hd' hh
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [hw.full_rate h hc] with t ht
  rw [ht,neg_add_rev,add_comm]
  rw [totalJet_fst]
  rfl

theorem Evolution.wall_momentum
    (hw : Evolution (V := D.VGraph) (H := D.Velocity) D.VEmbed N (G.forward D)
      a b x (-f) w r q)
    (h : SmoothBalance D G p f a b) (hc : Realizes D hd N) (hab : a ≤ b) :
    ∃ P : D.Pressure a b, Momentum (totalVelocity D G w) 0 P := by
  have he : ∀ᵐ t ∂timeMeasure a b, (totalJet D G w t).val.fst = totalVelocity D G w t :=
    ae_of_all _ (totalJet_fst D G w)
  have hm := (graph_timeH1 (totalJet_time G hw.continuous)).1.ae_eq he
  refine (hw.full_weak h hc hab).momentum hm he ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact totalJet_divFree (h.solenoidal _ (Ioo_subset_Icc_self ht)) w

theorem Evolution.normal {Γ : Set (Point d)} {g : SpaceTime d → ℝ}
    (hw : Evolution (V := D.VGraph) (H := D.Velocity) D.VEmbed N (G.forward D)
      a b x (-f) w r q)
    (h : SmoothBalance D G p f a b) (hc : Realizes D hd N) (hab : a ≤ b)
    (hg : Continuous g) (hs : D.wallSupport g ⊆ Ioo a b ×ˢ Γ)
    (hb : ∀ t ∈ Icc a b, ∀ z ∈ frontier D.carrier, G.slice t z = g (t,z) • D.normal z) :
    ∃ c : ℝ → D.Wall ℝ, D.NormalControlled Γ
        (bodySlice D G.smooth.continuous a + D.VEmbed x) c (totalVelocity D G w) a b ∧
      ∀ t : ℝ, ⇑(c t) =ᵐ[D.surface] fun y => g (t,y) := by
  obtain ⟨c,he⟩ := wall_data D hg
  refine ⟨c,normal_of_momentum hab h.solenoidal hw.continuous hs hb he ?_
    (hw.wall_momentum h hc hab),he⟩
  rw [totalVelocity,Pi.add_apply,Function.comp_apply,hw.initial]

end NavierStokes.Remainder
