module

public import NavierStokes.Stress.OscTrial
public import NavierStokes.Remainder.SmallDrive
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

open MeasureTheory Strong

variable [NeZero d] {a b η : ℝ} {U : Field d} {x y : D.VGraph}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}

def Reach (D : Domain d) (N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity)
    (Q : Set (Point d)) (j : Fin d) (a b : ℝ) (x y : D.VGraph) (η : ℝ) :=
  ∃ g : Smooth (SpaceTime d), Inside (Ioo a b ×ˢ Q) g ∧
    ∃ u e l, Strong.Solution (V := D.VGraph) (H := D.Velocity) D.VEmbed N a b x
      (Pressure.bodySlice D (singleForce_smooth j g).continuous) u e l ∧ ‖u b - y‖ < η

theorem reach_of_trials
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N) (ha : Advects D N)
    (hab : a < b) (hη : 0 < η)
    (hx : ⇑(D.VEmbed x) =ᵐ[D.bulk] U a) (hy : ⇑(D.VEmbed y) =ᵐ[D.bulk] U b)
    (h : ∃ M : ℝ, ∀ ε : ℝ, 0 < ε → Nonempty (Trial D a b Q j U M ε)) :
    Reach D N Q j a b x y η := by
  obtain ⟨M,hM⟩ := h
  obtain ⟨C,hC,hc⟩ := Remainder.small_drive hn ha M (b-a)
  obtain ⟨ε,hε,hε'⟩ := exists_between (div_pos (lt_min zero_lt_one hη) hC)
  have hlt := lt_min_iff.mp ((lt_div_iff₀' hC).mp hε')
  obtain ⟨A⟩ := hM ε hε
  have ae (t) (ht : t ∈ Icc a b) (ho : t ∉ Ioo a b) : U t =ᵐ[D.bulk] A.V t := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with z hz
    exact (A.ends t ht ho (subset_closure hz)).symm
  have bound (t) (ht : t ∈ Ioo a b) (z) (hz : z ∈ D.carrier) :
      ‖A.V t z‖ ≤ M ∧ D.wallDist z * ‖fderiv ℝ (A.V t) z‖ ≤ M := by
    have h := A.bound t ht z hz
    exact ⟨(le_add_of_nonneg_right (mul_nonneg (wallDist_pos hz).le (norm_nonneg _))).trans h,
      (le_add_of_nonneg_left (norm_nonneg _)).trans h⟩
  obtain ⟨u,e,l,hs,he⟩ := hc (U := A.V) (p := A.p)
    (singleForce_smooth j A.g).continuous A.error.continuous hab.le le_rfl hε.le hlt.1
    A.smooth (fun t _ => scalar_slice A.pressure t) A.div A.wall A.eqn
    (fun t ht z hz => (bound t ht z hz).1) (fun t ht z hz => (bound t ht z hz).2)
    A.small (hx.trans (ae a (left_mem_Icc.mpr hab.le) (by simp)))
    (hy.trans (ae b (right_mem_Icc.mpr hab.le) (by simp)))
  exact ⟨A.g,A.inside,u,e,l,hs,he.trans_lt hlt.2⟩


open Layers

/-- Input supplied by the linear boundary layer construction. -/
def LayerSolver (D : Domain d) (a b : ℝ) : Prop :=
  ∀ {ι J : Type} [Fintype ι] [Fintype J] (n : ι → ℕ) (A : ι → Field d),
    (∀ i, 0 < n i) →
    (∀ i, ContDiff ℝ ∞ (Function.uncurry (A i))) →
    (∀ i t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,A i t x⟫ = 0) →
    ∀ c : FourierSum d J, (∀ j t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,c.F j t x⟫ = 0) →
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Nonempty (SmallResponse D a b n A c δ C κ)

theorem reach_of_waves
    (hn : Relative (V := D.VGraph) (H := D.Velocity) D.VEmbed N) (ha : Advects D N)
    (hab : a < b) (hη : 0 < η) (hs : LayerSolver D a b) (hQ : Q ⊆ D.carrier)
    (hx : ⇑(D.VEmbed x) =ᵐ[D.bulk] U a) (hy : ⇑(D.VEmbed y) =ᵐ[D.bulk] U b)
    (hu : Regular U) {p : Scalar d} (hp : ContDiff ℝ ∞ (Function.uncurry p))
    (hd : ∀ t ∈ Icc a b, ∀ x ∈ D.carrier, Piola.div (U t) x = 0)
    (hw : ∀ t ∈ Icc a b, EqOn (U t) 0 (frontier D.carrier))
    {f : Fin d → Smooth (SpaceTime d)} (hf : ∀ i, Inside (Ioo a b ×ˢ Q) (f i))
    (he : ∀ t ∈ Ioo a b, ∀ x ∈ D.carrier, D.pointNS U p t x = assemble f t x)
    {ι : Type} [Fintype ι] (W : ι → Wave D (Ioo a b) Q j)
    {pc : Smooth (SpaceTime d)} (hc : Inside (Ioo a b ×ˢ Q) pc)
    (hz : ∀ i, i ≠ j → corrected f W pc i = 0) :
    Reach D N Q j a b x y η := by
  classical
  obtain ⟨P⟩ := projections hQ hu (fun t ht => hw t (Ioo_subset_Icc_self ht)) W
  let n := fun i => (Fintype.equivFin ι i).val + 1
  have hn' : ∀ i, 0 < n i := fun i => Nat.succ_pos _
  have hi : Function.Injective n :=
    fun _ _ h => (Fintype.equivFin ι).injective (Fin.ext (Nat.succ.inj h))
  obtain ⟨C,κ,hC,hκ,hS⟩ := hs n (fun i => (W i).A) hn' (fun i => (W i).smooth)
    (fun i => (W i).tangent) (corrector n P) (fun l => (P l).tangent)
  exact reach_of_trials hn ha hab hη hx hy (trials (P := P) hn' hi hu hp hd hw hf he hc hz hC hκ hS)

end
end NavierStokes.Stress.Osc
