module

public import NavierStokes.BoundaryDirection.SurfaceJet
public import NavierStokes.Potential.MotionLift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Solenoidal lifting with quantitative mixed derivative bounds -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {G : SpaceTime d → Point d}

def lift (G : SpaceTime d → Point d) (p : SpaceTime d) :=
  T.traceLift (sectionAt G p.1) p.2

theorem lift_eq (hg : ContDiff ℝ ∞ G) :
    lift T G = fun p => T.piolaWeight.val p.2 (G (footTime T p)) +
      surface D G (footTime T p) • T.normalWeight.val p.2 := by
  funext p
  by_cases hx : p.2 ∈ T.core
  · rw [lift,T.traceLift_eval,← D.surfaceDiv_wallDiff (T.foot_closure (T.core_subset hx))
      ((section_smooth hg p.1).differentiable (by simp) _),footTime,
      (T.base_eq hx).self_of_nhds]
    rfl
  rw [lift,T.traceLift_zero _ hx,T.piolaWeight.zero _ hx,T.normalWeight.zero _ hx,
    zero_apply,smul_zero,add_zero]

theorem lift_smooth (hg : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (lift T G) := by
  rw [lift_eq T hg]
  exact ((T.piolaWeight.global.comp contDiff_snd).clm_apply
    (hg.comp (footTime_smooth T))).add (((surface_smooth D hg).comp
      (footTime_smooth T)).smul (T.normalWeight.global.comp contDiff_snd))

theorem lift_bound {J : Set ℝ} (hJ : IsCompact J) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B : ℝ} {G : SpaceTime d → Point d},
      0 ≤ B → ContDiff ℝ ∞ G → OnClosure D (k+1) G B →
      ∀ p : SpaceTime d, p.1 ∈ J → JetBound k (lift T G) p (C*B) := by
  obtain ⟨A,hA,h⟩ := compact_jets (hJ.prod T.core_compact) (footTime_smooth T) k
  obtain ⟨P,hP,hp⟩ := static_jets T.core_compact T.piolaWeight.global k
  obtain ⟨N,hN,hn⟩ := static_jets T.core_compact T.normalWeight.global k
  obtain ⟨Q,hQ,hq⟩ := surface_bound D k
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := Point d)
  have hAn := zero_le_one.trans hA
  let C := 2^k*P*(k.factorial*A^k) + ‖L‖*(2^k*(k.factorial*A^k)*Q*N)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro B G hB hg hb p ht
  by_cases hx : p.2 ∈ T.core
  · have he : (footTime T p).2 ∈ closure D.carrier := by
      rw [footTime,(T.base_eq hx).self_of_nhds]
      exact T.foot_closure (T.core_subset hx)
    have h' := h p ⟨ht,hx⟩
    have hf := footTime_smooth T
    have hs := surface_smooth D hg
    have hu := composition_jets hf hg hA h' ((hb _ he).lower (Nat.le_succ k))
    have hv := composition_jets hf hs hA h' (hq hg hb _ he)
    have h₁ := T.piolaWeight.global.comp (contDiff_snd (E := ℝ))
    have h₂ := T.normalWeight.global.comp (contDiff_snd (E := ℝ))
    have hu' := (hp p hx).clm_apply hu h₁.contDiffOn
      (hg.comp hf).contDiffOn isOpen_univ (mem_univ _)
    have hv' := hv.bilinear (hn p hx) (hs.comp hf).contDiffOn
      h₂.contDiffOn isOpen_univ (mem_univ _) L
    rw [lift_eq T hg]
    refine (hu'.add hv' (h₁.clm_apply (hg.comp hf)).contDiffAt
      ((hs.comp hf).smul h₂).contDiffAt).mono ?_
    unfold C
    exact le_of_eq (by ring)
  refine ((jet_zero (F := Point d) k p).mono (mul_nonneg hC hB)).congr ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    (T.core_compact.isClosed.isOpen_compl.mem_nhds hx)] with q hq'
  exact (T.traceLift_zero _ hq').symm

variable {T} {z : Point d} {Γ : Set (Point d)} [Fintype (Index D z)] {S : Patch T z Γ}
  {a b : ℝ} {W : Window a b} {k : ℕ} {B ε : ℝ}

namespace Family

variable (H : Family S W G k B ε)

def correction := lift T H.error

theorem correction_smooth : ContDiff ℝ ∞ H.correction := lift_smooth T H.smooth

theorem correction_wall (t : ℝ) {x : Point d} (hx : x ∈ frontier D.carrier) :
    H.correction (t,x) = H.error (t,x) := T.traceLift_wall _ hx

theorem correction_div (t : ℝ) (x : Point d) :
    Piola.div (sectionAt H.correction t) x = 0 := by
  apply T.traceLift_div (section_smooth H.smooth t).contDiffOn _ x
  intro y hy
  by_cases ht : t ∈ W.span
  · exact H.tangent (Ioo_subset_Icc_self (W.outer ht)) hy
  rw [sectionAt,H.off t ht y (frontier_subset_closure hy),inner_zero_right]

theorem correction_off {t : ℝ} (ht : t ∉ W.span) (x : Point d) :
    H.correction (t,x) = 0 := by
  have he : EqOn (sectionAt H.error t) 0 (frontier D.carrier) :=
    fun _ hx => H.off t ht _ (frontier_subset_closure hx)
  exact congrFun ((T.traceLift_congr (section_smooth H.smooth t).contDiffOn
    contDiffOn_const he).trans T.traceLift_zero_field) x

end Family
end NavierStokes.BoundaryDirection
