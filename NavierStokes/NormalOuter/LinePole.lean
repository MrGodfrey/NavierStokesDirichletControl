module

public import NavierStokes.NormalOuter.LineCoefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficient of the first singular power vanishes at the wall -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.BoundaryDirection.NormalLine

open Domain Domain.TubeWidth Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {k l : ℕ}
    {A B M δ : ℝ} {U F G : SpaceTime d → Point d} {f : Profile}
    {x : Point d} {t : ℝ} {p : ℝ × ℝ}


theorem first_bounds (T : D.TubeWidth) (k : ℕ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Set ℝ} {U F : SpaceTime d → Point d} {B : ℝ}, IsCompact J →
      ContDiff ℝ ∞ U → NormalOuter.BoundOn D J k U M → 0 ≤ B → Wall T J (k+1) B F →
      Wall T J k (C*B) (first T U F) := by
  obtain ⟨L,hL,hl⟩ := T.normalOp_bound k
  obtain ⟨P,hP,hp⟩ := T.curvature_core_bound k
  refine ⟨2^k*L*M+P,by positivity,?_⟩
  intro J U F B hj hu hb hB h
  have hs := T.normalOp_smooth (A := sectionAt F) h.smooth
  have hg := T.curvature_smooth (A := sectionAt F) h.smooth h.away
  have ha : ContDiff ℝ ∞ (first T U F) := (hs.clm_apply hu).sub hg
  have ho : Quiet D J (first T U F) := by
    apply NormalOuter.quiet_closure ha.continuous
    intro t ht x hx
    have he : sectionAt F t =ᶠ[𝓝 x] fun _ => 0 :=
      (D.isOpen.eventually_mem hx).mono fun _ hy => h.off t ht _ (subset_closure hy)
    simp [first,normalOp,TubeWidth.curvature,he.self_of_nhds,he.fderiv_eq]
  have hw (t x) (hx : x ∉ T.core) : first T U F (t,x) = 0 := by
    have he : sectionAt F t =ᶠ[𝓝 x] fun _ => 0 :=
      (T.core_compact.isClosed.isOpen_compl.eventually_mem hx).mono fun _ hy => h.away t _ hy
    simp [first,normalOp,TubeWidth.curvature,he.self_of_nhds,he.fderiv_eq]
  refine ⟨⟨⟨ha,?_⟩,ho⟩,hw⟩
  intro z hz
  by_cases ht : z.1 ∈ J
  · by_cases hx : z.2 ∈ T.core
    · have hi := hl (A := sectionAt F) h.smooth (h.lower (Nat.le_succ _)).bound z hz
      exact ((hi.clm_apply (hb _ ht _ hz) hs.contDiffOn hu.contDiffOn isOpen_univ
        (mem_univ _)).sub (hp (A := sectionAt F) h.smooth h.bound z hz hx)
        (hs.clm_apply hu).contDiffAt hg.contDiffAt).mono (le_of_eq (by ring))
    exact T.off_core_jet (A := sectionAt (first T U F)) (by positivity) hw hx
  exact (NormalOuter.jet_outside ha hj ho ht hz).mono (by positivity)

theorem cancel_wall (T : D.TubeWidth) (U F : SpaceTime d → Point d)
    (t : ℝ) (hx : x ∈ frontier D.carrier) :
    (first T U (front T F) + front T (BoundaryDirection.curvature T U F)) (t,x) = 0 := by
  have he : T.director x = -D.normalExtension x := by
    rw [director,(T.base_eq (T.core_wall hx)).self_of_nhds,T.foot_wall hx]
  rw [Pi.add_apply,first]
  simp only [normalOp,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,he,
    front,T.mainWeight_wall _ hx,BoundaryDirection.curvature,inward,sectionAt,bend]
  rw [show sectionAt (front T F) t = T.mainWeight (sectionAt F t) from rfl]
  abel

end NavierStokes.BoundaryDirection.NormalLine
