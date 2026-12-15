module

public import NavierStokes.Layers.QuantFrame
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.TubeWidth

open Linear Layers NormalWave

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {k : ℕ} {B : ℝ} {A : Flow d}


def fixedMul (T : D.TubeWidth) (g : Point d → Point d) (u : SpaceTime d → ℝ)
    (z : SpaceTime d) := u (T.retract z) • g z.2

theorem fixedMul_smooth {g : Point d → Point d} {u : SpaceTime d → ℝ}
    (hg : ContDiff ℝ ∞ g) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (T.fixedMul g u) :=
  (hu.comp T.retract_smooth).smul (hg.comp contDiff_snd)

theorem fixedMul_bound {g : Point d → Point d} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : SpaceTime d → ℝ} {B : ℝ}, ContDiff ℝ ∞ u →
      OnClosure D k u B → ∀ z : SpaceTime d, z.2 ∈ closure D.carrier → z.2 ∈ T.core →
        JetBound k (T.fixedMul g u) z (C*B) := by
  obtain ⟨L,hL,hl⟩ := T.retract_bound (E := ℝ) k
  obtain ⟨H,hH,hh⟩ := fixed_bound D hg k
  let R := ContinuousLinearMap.lsmul ℝ ℝ (E := Point d)
  refine ⟨‖R‖*(2^k*L*H),mul_nonneg (norm_nonneg R) (by positivity),?_⟩
  intro u B hu hb z hz hc
  exact ((hl hu hb z hc).bilinear (hh z hz) (hu.comp T.retract_smooth).contDiffOn
    (hg.comp contDiff_snd).contDiffOn isOpen_univ (mem_univ _) R).mono (le_of_eq (by ring))

def frameSum (g : Fin d → Point d → Point d) (A : Flow d) (z : SpaceTime d) :=
  ∑ i, T.fixedMul (g i) (fun y => A y.1 y.2 i) z

theorem frameSum_smooth {g : Fin d → Point d → Point d} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (ha : ContDiff ℝ ∞ A.uncurry) : ContDiff ℝ ∞ (T.frameSum g A) :=
  ContDiff.sum fun i _ => T.fixedMul_smooth (hg i) (contDiff_euclidean.mp ha i)

theorem frameSum_bound {g : Fin d → Point d → Point d} (hg : ∀ i, ContDiff ℝ ∞ (g i)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Flow d} {B : ℝ}, ContDiff ℝ ∞ A.uncurry →
      OnClosure D k A.uncurry B → ∀ z : SpaceTime d, z.2 ∈ closure D.carrier → z.2 ∈ T.core →
        JetBound k (T.frameSum g A) z (C*B) := by
  choose K hK hk using fun i => T.fixedMul_bound (hg i) k
  let P (i : Fin d) := EuclideanSpace.proj (𝕜 := ℝ) i
  refine ⟨∑ i, K i * ‖P i‖,Finset.sum_nonneg fun i _ => mul_nonneg (hK i) (norm_nonneg _),?_⟩
  intro A B ha hb z hz hc
  rw [Finset.sum_mul]
  apply sum_jet (f := fun i => T.fixedMul (g i) (P i ∘ A.uncurry))
    (fun i => T.fixedMul_smooth (hg i) ((P i).contDiff.comp ha))
  intro i
  rw [mul_assoc]
  exact hk i ((P i).contDiff.comp ha) (fun y hy => (hb y hy).map ha.contDiffAt (P i)) z hz hc

theorem off_core_jet (hB : 0 ≤ B) (hoff : ∀ t x, x ∉ T.core → A t x = 0)
    {z : SpaceTime d} (hz : z.2 ∉ T.core) : JetBound k A.uncurry z B := by
  apply ((jet_zero k z).mono hB).congr
  filter_upwards [continuousAt_snd.eventually (T.core_compact.isClosed.isOpen_compl.eventually_mem hz)]
    with y hy
  exact (hoff _ _ hy).symm

theorem main_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Flow d} {B : ℝ}, ContDiff ℝ ∞ A.uncurry → 0 ≤ B →
      OnClosure D k A.uncurry B →
      OnClosure D k (fun z => T.mainWeight (A z.1) z.2) (C*B) := by
  let g (i : Fin d) := T.mainWeight (fun _ => axis i)
  have hg (i) : ContDiff ℝ ∞ (g i) :=
    (T.mainWeight_family (A := fun _ _ => axis i) contDiff_const).comp
      ((contDiff_const (c := (0:ℝ))).prodMk contDiff_id)
  obtain ⟨C,hC,h⟩ := T.frameSum_bound hg k
  refine ⟨C,hC,?_⟩
  intro A B ha hB hb z hz
  by_cases hx : z.2 ∈ T.core
  · exact (h ha hb z hz hx).congr (Eventually.of_forall fun y => (T.main_frame _ _).symm)
  exact T.off_core_jet (A := fun t => T.mainWeight (A t)) (mul_nonneg hC hB)
    (fun _ _ hy => T.extend_zero (T.mainJet_capped _) hy) hx

theorem tail_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Flow d} {B : ℝ}, ContDiff ℝ ∞ A.uncurry → 0 ≤ B →
      OnClosure D (k+1) A.uncurry B →
      OnClosure D k (fun z => T.tailWeight (A z.1) z.2) (C*B) := by
  let g (i : Fin d) := T.tailWeight (fun _ => axis i)
  have hg (i) : ContDiff ℝ ∞ (g i) :=
    (T.tailWeight_family (A := fun _ _ => axis i) contDiff_const).comp
      ((contDiff_const (c := (0:ℝ))).prodMk contDiff_id)
  have hw : ContDiff ℝ ∞ (T.mainWeight T.director) :=
    (T.mainWeight_family (A := fun _ => T.director) (T.director_smooth.comp contDiff_snd)).comp
      ((contDiff_const (c := (0:ℝ))).prodMk contDiff_id)
  obtain ⟨H,hH,hh⟩ := T.frameSum_bound hg k
  obtain ⟨L,hL,hl⟩ := T.fixedMul_bound hw k
  obtain ⟨K,hK,hk⟩ := surface_jet D k
  refine ⟨L*K+H,by positivity,?_⟩
  intro A B ha hB hb z hz
  by_cases hx : z.2 ∈ T.core
  · have hs := surfaceDiv_family (D := D) ha
    rw [add_mul,mul_assoc]
    exact ((hl hs (hk ha hb) z hz hx).add (hh ha (fun w hy => (hb w hy).lower (Nat.le_succ _)) z hz hx)
      (T.fixedMul_smooth hw hs).contDiffAt (T.frameSum_smooth hg ha).contDiffAt).congr
        (Eventually.of_forall fun y => (T.tail_frame _ _).symm)
  exact T.off_core_jet (A := fun t => T.tailWeight (A t)) (by positivity)
    (fun _ _ hy => T.extend_zero (T.tailJet_capped _) hy) hx

end NavierStokes.Domain.TubeWidth
