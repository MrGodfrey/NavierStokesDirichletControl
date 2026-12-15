module

public import NavierStokes.Layers.CollarCoefficients

/-! # Solenoidal extension from the closed domain

The jet formula gives the smooth extension directly. Applying the
ambient construction to that extension reproduces it by trace invariance.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {x y : Point d}
    {b c : Point d → Point d}

theorem traceLift_zero (b : Point d → Point d) (hx : x ∉ T.core) : T.traceLift b x = 0 := by
  rw [T.traceLift_eval,T.piolaWeight.zero x hx,T.normalWeight.zero x hx,
    zero_apply,smul_zero,add_zero]

theorem traceLift_compact (b : Point d → Point d) : HasCompactSupport (T.traceLift b) :=
  HasCompactSupport.intro T.core_compact fun _ hx => T.traceLift_zero b hx

theorem traceLift_wall (b : Point d → Point d) (hy : y ∈ frontier D.carrier) :
    T.traceLift b y = b y := by
  rw [T.traceLift_eval]
  simp [piolaWeight,normalWeight,indicator_of_mem (T.wall_subset hy),T.depth_wall hy,
    T.foot_wall hy,T.primitive_near.self_of_nhds,T.primitive_near.deriv_eq]

theorem traceLift_smooth (hb : ContDiffOn ℝ ∞ b (closure D.carrier)) :
    ContDiff ℝ ∞ (T.traceLift b) := by
  apply ContDiff.sum
  intro i _
  have hi := contDiffOn_euclidean.mp hb i
  exact ((T.tangentWeight i).pull_smooth hi).add (T.normalWeight.pull_smooth
    (wallDiff_smooth hi i))

theorem traceLift_congr (hb : ContDiffOn ℝ ∞ b (closure D.carrier))
    (hc : ContDiffOn ℝ ∞ c (closure D.carrier)) (he : EqOn b c (frontier D.carrier)) :
    T.traceLift b = T.traceLift c := by
  funext z
  by_cases hz : z ∈ T.core
  · have hy := T.foot_mem (T.core_subset hz)
    rw [T.traceLift_eval,T.traceLift_eval,he hy]
    have hd (i : Fin d) : D.wallDiff i (fun u => b u i) (T.foot z) =
        D.wallDiff i (fun u => c u i) (T.foot z) :=
      wallDiff_congr (contDiffOn_euclidean.mp hb i) (contDiffOn_euclidean.mp hc i)
        (fun _ h => congrArg (fun v : Point d => v i) (he h)) i hy
    simp_rw [hd]
  rw [T.traceLift_zero b hz,T.traceLift_zero c hz]

theorem traceLift_div (hb : ContDiffOn ℝ ∞ b (closure D.carrier))
    (ht : ∀ y ∈ frontier D.carrier, ⟪D.normal y,b y⟫ = 0) (x : Point d) :
    Piola.div (T.traceLift b) x = 0 := by
  have hs := T.traceLift_smooth hb
  have he : EqOn (T.traceLift b) b (frontier D.carrier) := fun _ hy => T.traceLift_wall b hy
  rw [← T.traceLift_congr hs.contDiffOn hb he,T.traceLift_eq hs]
  exact T.lift_div hs (fun y hy => by rw [he hy,ht y hy]) x

theorem traceLift_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Point d → Point d, ContDiffOn ℝ ∞ b (closure D.carrier) →
      ∀ M : ℝ, 0 ≤ M → (∀ i, D.WallBound (n+1) (fun z => b z i) M) →
      ∀ x, ‖iteratedFDeriv ℝ n (T.traceLift b) x‖ ≤ C * M := by
  choose A hA ha using fun i => (T.tangentWeight i).pull_bound n
  obtain ⟨B,hB,hb⟩ := T.normalWeight.pull_bound n
  refine ⟨∑ i, (A i + B),Finset.sum_nonneg (fun i _ => add_nonneg (hA i) hB),?_⟩
  intro b hs M hM h x
  let F := fun i => (T.tangentWeight i).pull (fun z => b z i)
  let G := fun i => T.normalWeight.pull (D.wallDiff i (fun z => b z i))
  have hi := contDiffOn_euclidean.mp hs
  have hf (i) : ContDiff ℝ ∞ (F i) := (T.tangentWeight i).pull_smooth (hi i)
  have hg (i) : ContDiff ℝ ∞ (G i) := T.normalWeight.pull_smooth (wallDiff_smooth (hi i) i)
  change ‖iteratedFDeriv ℝ n (fun z => ∑ i, (F i + G i) z) x‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (f := fun i => F i + G i)
    (fun i _ => ((hf i).add (hg i)).contDiffAt.of_le (by simp)),Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [iteratedFDeriv_add_apply ((hf i).contDiffAt.of_le (by simp))
    ((hg i).contDiffAt.of_le (by simp)),add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (ha i _ (hi i) M hM ((h i).mono (Nat.le_succ n)) x)
    (hb _ (wallDiff_smooth (hi i) i) M hM ((h i).diff i) x))

end NavierStokes.Domain.TubeWidth
