module

public import NavierStokes.NormalOuter.Blocks
public import NavierStokes.NormalOuter.Foot
public import NavierStokes.Layers.QuantSmooth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Space-time coefficients cut off in the normal collar -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.BoundaryDirection.NormalLine

open Domain Domain.TubeWidth Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {k l : ℕ}
    {A B M δ : ℝ} {U F G : SpaceTime d → Point d} {f : Profile}
    {x : Point d} {t : ℝ} {p : ℝ × ℝ}


structure Wall (T : D.TubeWidth) (J : Set ℝ) (k : ℕ) (B : ℝ) (F : SpaceTime d → Point d) : Prop
    extends Active D J k F B where
  away : ∀ t x, x ∉ T.core → F (t,x) = 0

theorem Wall.lower (h : Wall T J k B F) (hl : l ≤ k) : Wall T J l B F :=
  ⟨h.toActive.lower hl,h.away⟩

theorem Wall.mono (h : Wall T J k A F) (ha : A ≤ B) : Wall T J k B F :=
  ⟨h.toActive.mono ha,h.away⟩

theorem Wall.add (h : Wall T J k A F) (g : Wall T J k B G) : Wall T J k (A+B) (F+G) :=
  ⟨h.toActive.add g.toActive,fun t x hx => by simp [h.away t x hx,g.away t x hx]⟩

theorem Wall.vanish (h : Wall T J k A F) (hx : x ∉ T.core) :
    F =ᶠ[𝓝 (t,x)] fun _ => 0 := by
  filter_upwards [continuousAt_snd.eventually
    (T.core_compact.isClosed.isOpen_compl.eventually_mem hx)] with y hy
  exact h.away _ _ hy

variable (T)

def front (F : SpaceTime d → Point d) (z : SpaceTime d) :=
  T.mainWeight (sectionAt F z.1) z.2

def back (F : SpaceTime d → Point d) (z : SpaceTime d) :=
  T.tailWeight (sectionAt F z.1) z.2

def first (U F : SpaceTime d → Point d) (z : SpaceTime d) :=
  T.normalOp (sectionAt F) z.1 z.2 (U z) - T.curvature (sectionAt F z.1) z.2

def zeroth (U F : SpaceTime d → Point d) :=
  NormalOuter.slow F + NormalOuter.mix U F

theorem weights (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Set ℝ} {F : SpaceTime d → Point d} {B : ℝ}, 0 ≤ B →
      Active D J (k+1) F B →
      Wall T J k (C*B) (front T F) ∧ Wall T J k (C*B) (back T F) := by
  obtain ⟨C,hC,h⟩ := T.weight_bounds k
  refine ⟨C,hC,?_⟩
  intro J F B hB hf
  obtain ⟨hm,ht,_⟩ := h (A := sectionAt F) hf.smooth hB hf.bound
  have hz (t) (ht : t ∉ J) := weight_vanish (T := T) (section_smooth hf.smooth t)
    (fun y hy => hf.off t ht y hy)
  exact ⟨⟨⟨⟨T.mainWeight_family (A := sectionAt F) hf.smooth,hm⟩,
    fun t ht x _ => congrFun (hz t ht).1 x⟩,fun _ _ hx => T.extend_zero (T.mainJet_capped _) hx⟩,
    ⟨⟨⟨T.tailWeight_family (A := sectionAt F) hf.smooth,ht⟩,
    fun t ht x _ => congrFun (hz t ht).2 x⟩,fun _ _ hx => T.extend_zero (T.tailJet_capped _) hx⟩⟩

variable {T}

theorem Wall.zeroth (h : Wall T J (k+2) B F)
    (hj : IsCompact J) (hu : ContDiff ℝ ∞ U) (hb : NormalOuter.BoundOn D J (k+1) U M)
    (hm : 0 ≤ M) (hB : 0 ≤ B) :
    Wall T J k ((1+d+NormalOuter.mixCost k M)*B) (zeroth U F) := by
  have hw : Wall T J k (B+d*B) (NormalOuter.slow F) := by
    refine ⟨⟨⟨NormalOuter.slow_smooth h.smooth,fun z hz =>
      NormalOuter.slow_jet h.smooth (h.bound z hz)⟩,
      NormalOuter.slow_off hj h.smooth h.off⟩,?_⟩
    intro t x hx
    have he := h.vanish (t := t) hx
    have hi (i : Fin d) : NormalOuter.part (0,axis i) F =ᶠ[𝓝 (t,x)] fun _ => 0 := by
      filter_upwards [he.eventuallyEq_nhds] with y hy
      simp [NormalOuter.part,hy.fderiv_eq]
    simp [NormalOuter.slow,NormalOuter.part,NormalOuter.lap,he.fderiv_eq]
    exact Finset.sum_eq_zero fun i _ => by simp [(hi i).fderiv_eq]
  have hg : Wall T J k (NormalOuter.mixCost k M * B) (NormalOuter.mix U F) := by
    refine ⟨⟨⟨NormalOuter.mix_smooth hu h.smooth,NormalOuter.mix_bound hj hu h.smooth
      h.off hb (h.lower (Nat.le_succ _)).bound hm hB⟩,
      NormalOuter.mix_off hj hu h.smooth h.off⟩,?_⟩
    intro t x hx
    simp [NormalOuter.mix,NormalOuter.adv,h.away t x hx,(h.vanish (t := t) hx).fderiv_eq]
    exact map_zero _
  exact (hw.add hg).mono (le_of_eq (by ring))

end NavierStokes.BoundaryDirection.NormalLine
