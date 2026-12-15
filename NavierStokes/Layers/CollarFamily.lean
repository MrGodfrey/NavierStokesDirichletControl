module

public import NavierStokes.Layers.CollarMixed

/-! # Smooth time-dependent wall fields and their solenoidal extension -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {F : ℝ → Point d → ℝ} {x : Point d}
  {b : ℝ → Point d → Point d}

theorem ScalarFamily.word_hasDerivAt (h : D.ScalarFamily F) (hx : x ∈ closure D.carrier)
    (l : List (Fin d)) (t : ℝ) :
    HasDerivAt (fun s => D.wallWord l (F s) x) (D.wallWord l (D.familyTimeDiff F t) x) t := by
  induction l generalizing F with
  | nil => exact h.hasDerivAt hx t
  | cons i l ih =>
    have he : EqOn (D.familyTimeDiff (fun s => D.wallDiff i (F s)) t)
        (D.wallDiff i (D.familyTimeDiff F t)) (closure D.carrier) := by
      intro y hy
      exact ((h.diff i).hasDerivAt hy t).unique (h.diff_hasDerivAt hy i t)
    simp only [wallWord]
    rw [← wallWord_congr he l hx]
    exact ih (h.diff i)

def WallFamily (D : Domain d) (b : ℝ → Point d → Point d) :=
  ∀ i, D.ScalarFamily (fun t x => b t x i)

def wallDt (D : Domain d) (b : ℝ → Point d → Point d) (t : ℝ) (x : Point d) : Point d :=
  WithLp.toLp 2 (fun i => D.familyTimeDiff (fun s y => b s y i) t x)

theorem WallFamily.dt (hb : D.WallFamily b) : D.WallFamily (D.wallDt b) :=
  fun i => (hb i).dt

theorem WallFamily.spatial (hb : D.WallFamily b) (t : ℝ) :
    ContDiffOn ℝ ∞ (b t) (closure D.carrier) :=
  contDiffOn_euclidean.mpr fun i => (hb i).spatial t

namespace TubeWidth

variable (T : D.TubeWidth) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Weight.pull_family {T : D.TubeWidth} (A : T.Weight E) (h : D.ScalarFamily F) :
    ContDiff ℝ ∞ (fun z : ℝ × Point d => A.pull (F z.1) z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,x⟩
  by_cases hx : x ∈ T.tube
  · have hn : univ ×ˢ T.tube ∈ 𝓝 (t,x) :=
      (isOpen_univ.prod T.isOpen_tube).mem_nhds ⟨mem_univ _,hx⟩
    have hs : ContDiffOn ℝ ∞ (fun z : ℝ × Point d => F z.1 (T.foot z.2)) (univ ×ˢ T.tube) :=
      h.smooth.comp (s := (univ : Set ℝ) ×ˢ T.tube) (contDiffOn_fst.prodMk
        (T.foot_smoothOn.comp contDiffOn_snd fun _ hz => hz.2)) fun _ hz =>
        ⟨mem_univ _,T.foot_closure hz.2⟩
    exact (hs.contDiffAt hn).smul (A.global.comp contDiff_snd).contDiffAt
  · have hn : x ∉ T.core := fun h => hx (T.core_subset h)
    apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (T.core_compact.isClosed.isOpen_compl.eventually_mem hn)]
      with z hz
    exact A.pull_zero _ hz

theorem traceLift_family (hb : D.WallFamily b) :
    ContDiff ℝ ∞ (fun z : ℝ × Point d => T.traceLift (b z.1) z.2) := by
  apply ContDiff.sum
  intro i _
  exact ((T.tangentWeight i).pull_family (hb i)).add
    (T.normalWeight.pull_family ((hb i).diff i))

theorem traceLift_dt (hb : D.WallFamily b) (t : ℝ) (x : Point d) :
    HasDerivAt (fun s => T.traceLift (b s) x) (T.traceLift (D.wallDt b t) x) t := by
  by_cases hx : x ∈ T.tube
  · have hy := T.foot_closure hx
    apply HasDerivAt.fun_sum
    intro i _
    exact (((hb i).hasDerivAt hy t).smul_const ((T.tangentWeight i).val x)).add
      (((hb i).diff_hasDerivAt hy i t).smul_const (T.normalWeight.val x))
  have hn : x ∉ T.core := fun h => hx (T.core_subset h)
  simp_rw [T.traceLift_zero _ hn]
  exact hasDerivAt_const t _

end TubeWidth
end NavierStokes.Domain
