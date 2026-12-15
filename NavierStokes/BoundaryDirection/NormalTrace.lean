module

public import NavierStokes.BoundaryDirection.SlowSolution
public import NavierStokes.Observability.PressureFlux
import Mathlib.Tactic.Module

/-! # Exact scalar trace, compact support and zero normal flux of the oscillation -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Linear.Boundary.Entry NormalWave

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {a b t δ : ℝ}
  {z x : Point d} {Γ : Set (Point d)} [Fintype (Index D z)] {S : Patch T z Γ}
  {W : Window a b} {k : ℕ} {B ε : ℝ} {G : SpaceTime d → Point d}

namespace Family

variable (H : Family S W G k B ε)

def drift (p : SpaceTime d) :=
  average bandTone (fun i => (H.driver i).layer p.1 p.2) (fun i => (H.driver i).F p)

def beta (δ : ℝ) (p : SpaceTime d) :=
  ∑ i, (bandTone i).signal (p.1/δ^2) * (H.driver i).F p

theorem beta_smooth (δ : ℝ) : ContDiff ℝ ∞ (H.beta δ) := by
  apply ContDiff.sum
  intro i _
  exact ((bandTone i).trig.smooth.comp (contDiff_fst.div_const _)).mul (H.driver i).regular

theorem beta_support (δ : ℝ) :
    tsupport (H.beta δ) ⊆ W.span ×ˢ tsupport S.χ := by
  apply closure_minimal _ (isClosed_Icc.prod (isClosed_tsupport _))
  intro p hp
  by_contra h
  apply hp
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _
    (image_eq_zero_of_notMem_tsupport (fun hi => h ((H.driver i).support hi)))

theorem beta_flux [NeZero d] (δ t : ℝ) : (∫ x, H.beta δ (t,x) ∂D.surface) = 0 := by
  unfold beta
  rw [integral_finsetSum]
  · simp only [integral_const_mul,fun i => (H.driver i).flux t,mul_zero,Finset.sum_const_zero]
  intro i _
  exact (Observability.Heat.integrable_wall D (section_smooth (H.driver i).regular t).continuous).const_mul ((bandTone i).signal (t/δ^2))

def normal (δ : ℝ) (p : SpaceTime d) :=
  S.cutoff W p * ⟪D.normalExtension p.2,G p⟫ - (Real.sqrt δ)⁻¹ * H.beta δ p

theorem normal_smooth (hG : ContDiff ℝ ∞ G) (δ : ℝ) :
    ContDiff ℝ ∞ (H.normal δ) :=
  ((S.cutoff_smooth W).mul ((D.normalExtension_smooth.comp contDiff_snd).inner ℝ hG)).sub
    (contDiff_const.mul (H.beta_smooth δ))

theorem normal_support (δ : ℝ) :
    tsupport (H.normal δ) ⊆ W.span ×ˢ tsupport S.χ := by
  apply closure_minimal _ (isClosed_Icc.prod (isClosed_tsupport _))
  intro p hp
  by_contra h
  apply hp
  have he := image_eq_zero_of_notMem_tsupport (f := S.cutoff W)
    (x := p) (fun hm => h (S.cutoff_support W hm))
  have he' := image_eq_zero_of_notMem_tsupport (f := H.beta δ)
    (x := p) (fun hm => h (H.beta_support δ hm))
  rw [normal,he,he',zero_mul,mul_zero,sub_zero]

theorem normal_compact (δ : ℝ) : HasCompactSupport (H.normal δ) :=
  (isCompact_Icc.prod S.bounded).of_isClosed_subset (isClosed_tsupport _) (H.normal_support δ)

theorem normal_wall (δ : ℝ) : D.wallSupport (H.normal δ) ⊆ Ioo a b ×ˢ Γ := by
  intro p hp
  have ht := H.normal_support δ ((closure_mono
    (show {z | z.2 ∈ frontier D.carrier ∧ H.normal δ z ≠ 0} ⊆ Function.support (H.normal δ)
      from fun _ h => h.2)) hp)
  have hx : p.2 ∈ frontier D.carrier :=
    closure_minimal (s := {z : SpaceTime d | z.2 ∈ frontier D.carrier ∧ H.normal δ z ≠ 0}) (t := Prod.snd ⁻¹' frontier D.carrier) (fun _ h => h.1)
      (isClosed_frontier.preimage continuous_snd) hp
  exact ⟨W.outer ht.1,S.subset ⟨ht.2,hx⟩⟩

theorem trace (hG : S.Localized W G) (ht : t ∈ Icc a b) (hx : x ∈ frontier D.carrier)
    {U E : Point d} (hu : U = G (t,x) + H.error (t,x))
    (he : E = ((Real.sqrt δ)⁻¹ * H.beta δ (t,x)) • (-D.normal x) - H.drift (t,x)) :
    U + E = H.normal δ (t,x) • D.normal x := by
  have h : S.cutoff W (t,x) * ⟪D.normal x,G (t,x)⟫ = ⟪D.normal x,G (t,x)⟫ := by
    by_cases hg : G (t,x) = 0
    · simp [hg]
    rw [S.cutoff_one W (hG _ ht hx hg),one_mul]
  have hd : H.drift (t,x) = project (D.normal x) (G (t,x)) + H.error (t,x) := H.wall t ht x hx
  simp only [hu,he,hd,project_apply,normal,D.normalExtension_eq hx,h]
  module

end Family
end NavierStokes.BoundaryDirection
