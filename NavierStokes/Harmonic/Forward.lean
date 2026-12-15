module

public import NavierStokes.Harmonic.Pulse
public import NavierStokes.Remainder.Classical
public import NavierStokes.Layers.SmallThermal
public import NavierStokes.Stress.OscPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A classical trial field for the linearized equation

The field only has to satisfy the forced equation in the open
interval. We recover its graph representative, including the
endpoints, from a pressure-free stationary elliptic load. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.Harmonic

open Domain Linear Linear.Smoothing Stress Stress.Line Stress.Osc Pressure Real
attribute [local instance] Linear.Smoothing.compactCarrier

variable {n : ℕ} {D : Domain n} {G : Background n} {a b t s h B δ K M : ℝ}
    {j : Fin n} {I : Set ℝ} {Q : Set (Point n)} {k : ℕ}

open Remainder Domain.TubeWidth

variable {U : Osc.Field n} {f : D.Path}

def linearForce (G : Background n) (U : Osc.Field n) :=
  ambientHeat U + mixed G.slice U

theorem linearForce_smooth (G : Background n) (h : Regular U) :
    ContDiff ℝ ∞ (linearForce G U).uncurry :=
  (ambientHeat_smooth h).add ((show Regular G.slice from G.smooth).mixed h)

theorem linearForce_eq (G : Background n) (U : Osc.Field n) (t : ℝ)
    {x : Point n} (hx : x ∈ D.carrier) :
    linearForce G U t x = Osc.heat D U t x + mixed G.slice U t x := by
  rw [Osc.heat,D.vectorLaplace_eq _ hx]
  rfl

def still (U : Osc.Field n) : Force n :=
  U.uncurry + (ambientHeat U).uncurry - timePartial U.uncurry

theorem still_smooth (h : ContDiff ℝ ∞ U.uncurry) :
    ContDiff ℝ ∞ (still U) :=
  (h.add (ambientHeat_smooth h)).sub (timePartial_smooth h)

variable [NeZero n]

theorem graph_rep (h : ContDiff ℝ ∞ U.uncurry)
    (hd : D.SmoothSolenoidal (U t)) (hz : EqOn (U t) 0 (frontier D.carrier)) :
    D.Represents (D.VAdjoint (bodySlice D (still_smooth h).continuous t)).val (U t) := by
  have hu := (show Regular U from h).slice t
  obtain ⟨w,hw⟩ := smooth_dirichlet_graph hu hd hz
  have he : ⇑(bodySlice D (still_smooth h).continuous t) =ᵐ[D.bulk]
      fun x => U t x - D.vectorLaplace (U t) x + gradient (fun _ : Point n => (0:ℝ)) x := by
    filter_upwards [bodySlice_ae D (still_smooth h).continuous t,
      ae_restrict_mem D.isOpen.measurableSet] with x hx hD
    have ht : timePartial U.uncurry (t,x) = deriv (fun r => U r x) t :=
      time_rate ⟨_,h⟩ t x
    rw [hx,still,Pi.sub_apply,Pi.add_apply,ht,D.vectorLaplace_eq _ hD]
    simp [ambientHeat,gradient]
    abel
  rw [elliptic_adjoint hw contDiff_const he]
  exact hw

theorem linear_work {w : D.VGraph} (hg : D.SmoothSolenoidal (G.slice t))
    (hw : D.Represents w.val (U t)) {q r : D.Velocity}
    (hr : ⇑r =ᵐ[D.bulk] fun x => deriv (fun σ => U σ x) t)
    {p : Point n → ℝ} (hp : ContDiff ℝ ∞ p)
    (hq : ⇑q =ᵐ[D.bulk] fun x => linearForce G U t x + gradient p x) (z : D.VGraph) :
    ⟪z,w⟫ + ⟪D.massInclusion z,r⟫ = ⟪D.massInclusion z,q + G.forward D t w⟫ := by
  have he : ⇑(q + G.forward D t w - r) =ᵐ[D.bulk]
      fun x => U t x - D.vectorLaplace (U t) x + gradient p x := by
    filter_upwards [Lp.coeFn_sub (q + G.forward D t w) r,Lp.coeFn_add q (G.forward D t w),
      hq,hr,G.forward_smooth_ae hg hw,ae_restrict_mem D.isOpen.measurableSet]
      with x h₁ h₂ hx ht hb hD
    rw [h₁,Pi.sub_apply,h₂,Pi.add_apply,hx,hb,ht,linearForce_eq G U t hD,Osc.heat,Osc.mixed]
    abel
  have hm := elliptic_adjoint hw hp he
  have hi := congrArg (fun y => ⟪z,y⟫) hm
  simp only [VAdjoint,ContinuousLinearMap.adjoint_inner_right,inner_sub_right] at hi
  exact (eq_add_of_sub_eq hi).symm


theorem linear_solution (h : ContDiff ℝ ∞ U.uncurry)
    (hG : ∀ t ∈ Icc a b, D.SmoothSolenoidal (G.slice t))
    (hab : a ≤ b) (ha : U a = 0)
    (hd : ∀ t ∈ Icc a b, D.SmoothSolenoidal (U t))
    (hz : ∀ t ∈ Icc a b, EqOn (U t) 0 (frontier D.carrier))
    (he : ∀ t ∈ Ioo a b, ∃ p : Point n → ℝ, ContDiff ℝ ∞ p ∧
      ⇑(f t) =ᵐ[D.bulk] fun x => linearForce G U t x + gradient p x) :
    ∃ w d, Linear.Solution (V := D.VGraph) (H := D.Velocity) D.massInclusion (G.forward D)
      a b 0 f w d ∧ ∀ t ∈ Icc a b, D.massInclusion (w t) = bodySlice D h.continuous t := by
  let w := fun t => D.VAdjoint (bodySlice D (still_smooth h).continuous t)
  let d := bodySlice D (timePartial_smooth h).continuous
  have hw (t) (ht : t ∈ Icc a b) : D.Represents (w t).val (U t) :=
    graph_rep h (hd t ht) (hz t ht)
  have hb (t) (ht : t ∈ Icc a b) : D.massInclusion (w t) = bodySlice D h.continuous t :=
    Lp.ext ((hw t ht).2.1.trans (bodySlice_ae D h.continuous t).symm)
  have h₀ : bodySlice D h.continuous a = 0 := by
    apply Lp.ext
    filter_upwards [bodySlice_ae D h.continuous a,Lp.coeFn_zero (Point n) 2 D.bulk] with x hx hz'
    exact hx.trans ((congrFun ha x).trans hz'.symm)
  refine ⟨w,d,⟨D.massInclusion_injective ((hb a (left_mem_Icc.mpr hab)).trans
    (h₀.trans (map_zero _).symm)),(D.VAdjoint.continuous.comp
    (bodySlice_continuous D (still_smooth h).continuous)).continuousOn,
    (bodySlice_memLp D (timePartial_smooth h).continuous a b).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl),?_,?_⟩,hb⟩
  · intro t ht
    rw [hb t ht,map_zero,← h₀]
    exact body_primitive D ⟨_,h⟩ ht.1
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  obtain ⟨p,hp,hq⟩ := he t ht
  have ht' := Ioo_subset_Icc_self ht
  apply linear_work (hG t ht') (hw t ht') _ hp hq
  filter_upwards [bodySlice_ae D (timePartial_smooth h).continuous t] with x hx
  exact hx.trans (time_rate ⟨_,h⟩ t x)


end NavierStokes.Harmonic
