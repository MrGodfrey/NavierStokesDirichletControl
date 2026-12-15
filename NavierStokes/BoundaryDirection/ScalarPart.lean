module

public import NavierStokes.BoundaryDirection.ScalarSignal
public import NavierStokes.BoundaryDirection.TraceJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar control supported in the selected patch

Pull back the smooth wall data to the collar before localization. This uses only estimates on the physical closure.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear NormalWave Layers

variable {D : Domain d} {T : D.TubeWidth} {a b t h σ δ B ε : ℝ}
  {z : Point d} {Γ : Set (Point d)} [Fintype (Index D z)] {S : Patch T z Γ}
  {W : Window a b} {n m : ℕ} {G : SpaceTime d → Point d}

namespace Patch

variable (S : Patch T z Γ)

def normalPart (G : SpaceTime d → Point d) (p : SpaceTime d) :=
  S.χ p.2 * ⟪D.normalExtension p.2,G (footTime T p)⟫

theorem normalPart_smooth (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (S.normalPart G) :=
  (S.regular.comp contDiff_snd).mul
    ((D.normalExtension_smooth.comp contDiff_snd).inner ℝ (hG.comp (footTime_smooth T)))

theorem normalPart_wall (hs : ∀ t x, x ∈ frontier D.carrier → G (t,x) ≠ 0 → x ∈ S.inner)
    (t : ℝ) {x : Point d} (hx : x ∈ frontier D.carrier) :
    S.normalPart G (t,x) = ⟪D.normal x,G (t,x)⟫ := by
  simp only [normalPart,footTime,(T.base_eq (T.core_wall hx)).self_of_nhds,T.foot_wall hx,
    D.normalExtension_eq hx]
  by_cases hg : G (t,x) = 0
  · simp [hg]
  rw [S.active (hs t x hx hg),one_mul]

theorem normalPart_support {J : Set ℝ} (hJ : IsClosed J)
    (hs : tsupport G ⊆ J ×ˢ univ) :
    tsupport (S.normalPart G) ⊆ J ×ˢ tsupport S.χ := by
  apply closure_minimal _ (hJ.prod (isClosed_tsupport _))
  intro p hp
  constructor
  · by_contra hn
    have hg : G (footTime T p) = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hn (hs h).1)
    exact hp (by rw [normalPart,hg,inner_zero_right,mul_zero])
  · apply subset_tsupport
    intro h
    exact hp (by rw [normalPart,h,zero_mul])

theorem normalPart_bound (p q : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : SpaceTime d → Point d} {B : ℝ}, 0 ≤ B →
      ContDiff ℝ ∞ G → tsupport G ⊆ Icc p q ×ˢ univ → OnClosure D m G B →
      ∀ y, JetBound m (S.normalPart G) y (C*B) := by
  let N := fun x => innerSL ℝ (D.normalExtension x)
  have hN : ContDiff ℝ ∞ N :=
    (InnerProductSpace.toDual ℝ (Point d)).toContinuousLinearEquiv.contDiff.comp
      D.normalExtension_smooth
  obtain ⟨A,hA,ha⟩ := compact_jets ((isCompact_Icc (a:=p) (b:=q)).prod T.core_compact)
    (footTime_smooth T) m
  obtain ⟨L,hL,hl⟩ := static_jets T.core_compact hN m
  obtain ⟨M,hM,hm⟩ := static_jets T.core_compact S.regular m
  let C : ℝ := 2^m*M*(2^m*L*(m.factorial*A^m))
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro G B hB hg hs hc y
  by_cases hy : y ∈ tsupport (S.normalPart G)
  · obtain ⟨ht,hx⟩ := S.normalPart_support isClosed_Icc hs hy
    have he := (S.inside hx).2
    have hf : (footTime T y).2 ∈ closure D.carrier := by
      rw [footTime,(T.base_eq he).self_of_nhds]
      exact T.foot_closure (T.core_subset he)
    have hv := composition_jets (footTime_smooth T) hg hA (ha y ⟨ht,he⟩) (hc _ hf)
    have hw := (hl y he).clm_apply hv (hN.comp contDiff_snd).contDiffOn
      (hg.comp (footTime_smooth T)).contDiffOn isOpen_univ (mem_univ y)
    exact (jet_real_mul (S.regular.comp contDiff_snd)
      ((hN.comp contDiff_snd).clm_apply (hg.comp (footTime_smooth T))) (hm y he) hw).mono
        (le_of_eq (by unfold C; ring))
  exact ((jet_zero (F:=ℝ) m y).mono (mul_nonneg hC hB)).congr
    (notMem_tsupport_iff_eventuallyEq.mp hy).symm

end Patch

end NavierStokes.BoundaryDirection
