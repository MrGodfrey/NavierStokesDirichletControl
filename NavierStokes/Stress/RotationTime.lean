module

public import NavierStokes.Stress.ScalarCone
public import NavierStokes.Stress.LineMoments
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

def moment (D : Domain 3) (f : Fin 3 → Smooth (SpaceTime 3)) (t : ℝ) :
    StrongDual ℝ (Point 3) :=
  physicalMoment D (assemble f t) (assemble_slice f t).continuous.continuousOn

theorem moment_apply (D : Domain 3) (f : Fin 3 → Smooth (SpaceTime 3)) (t : ℝ) (p : Point 3) :
    moment D f t p = ∫ x, ⟪assemble f t x,field p x⟫ ∂D.bulk := rfl

theorem moment_smooth (D : Domain 3) (f : Fin 3 → Smooth (SpaceTime 3)) (p : Point 3) :
    ContDiff ℝ ∞ (fun t => moment D f t p) := by
  have hs : ContDiff ℝ ∞ (field p) :=
    contDiff_const.add (turn.contDiff.const_smul (p 2))
  exact ContDiff.parametric_integral (μ := volume)
    (f := fun t x => ⟪assemble f t x,field p x⟫) D.compact_closure subset_closure
    (ne_of_lt (lt_of_le_of_lt (measure_mono subset_closure) D.compact_closure.measure_lt_top))
    ((assemble_smooth f).inner ℝ (hs.comp contDiff_snd))

def Balanced (D : Domain 3) (f : Fin 3 → Smooth (SpaceTime 3)) :=
  ∀ t, moment D f t ∈ momentSpace D field

def source (h : Balanced D f) (t : ℝ) : momentSpace D field := ⟨moment D f t,h t⟩

theorem smooth_of_coordinates {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →ₗ[ℝ] (Fin 3 → ℝ)) (hi : Function.Injective T) {m : ℝ → V}
    (hs : ∀ i, ContDiff ℝ ∞ (fun t => T (m t) i)) : ContDiff ℝ ∞ m := by
  obtain ⟨R,hR⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have he : m = fun t => R (T (m t)) := by
    funext t
    exact (congrArg (fun F => F (m t)) hR).symm
  rw [he]
  exact R.toContinuousLinearMap.contDiff.comp (contDiff_pi.mpr hs)

theorem source_smooth (h : Balanced D f) : ContDiff ℝ ∞ (source h) := by
  let T : momentSpace D field →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun m i => m.val (axis i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective T := by
    intro u v e
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro p
    rw [← sum_axis p,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul]
    exact congrArg (p i • ·) (congrFun e i)
  exact smooth_of_coordinates T hi fun i => moment_smooth D f (axis i)

theorem source_time (h : Balanced D f) (hf : ∀ i, Inside (I ×ˢ Q) (f i)) :
    ∃ L : Set ℝ, IsCompact L ∧ L ⊆ I ∧ ∀ t ∉ L, source h t = 0 := by
  obtain ⟨B,hB,hs,hb⟩ := common_support (fun i => (hf i).1) (fun i => (hf i).2)
  refine ⟨Prod.fst '' B,hB.image continuous_fst,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hs hz).1
  intro t ht
  have hz (x : Point 3) : assemble f t x = 0 := by
    ext i
    exact (hb i).off (t,x) (fun hx => ht ⟨(t,x),hx,rfl⟩)
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro p
  change moment D f t p = 0
  simp [moment_apply,hz]

variable {L : Type} [Fintype L]

theorem amplitudes {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℝ → V} (hm : ContDiff ℝ ∞ m)
    (hs : ∃ B : Set ℝ, IsCompact B ∧ B ⊆ I ∧ ∀ t ∉ B, m t = 0) (ho : IsOpen I)
    (F : (L → ℝ) →L[ℝ] V)
    (R : V →L[ℝ] (L → ℝ)) (hR : ∀ m, F (R m) = m)
    (c : L → ℝ) (hc : F c = 0) (hc₁ : ∀ i, 1 ≤ c i) :
    ∃ (K : Set ℝ) (u : L → Smooth ℝ), IsCompact K ∧ K ⊆ I ∧ (∀ i, Supported K (u i)) ∧
      ∀ t, F (fun i => (ev t (u i))^2) = -m t := by
  obtain ⟨B,hB,hi,hz⟩ := hs
  obtain ⟨K,hK,hb,hki,χ,hχ,he⟩ := Smooth.cutoff hB ho hi
  let v := fun t => R (m t)
  have hv : ContDiff ℝ ∞ v := R.contDiff.comp hm
  obtain ⟨M,hM⟩ := hB.exists_bound_of_continuousOn hv.continuous.continuousOn
  let C := |M| + 1
  have hC : 0 < C := by unfold C; positivity
  have hpos (i : L) (t : ℝ) : 0 < C * c i - v t i := by
    apply sub_pos.mpr
    apply lt_of_lt_of_le _ (le_mul_of_one_le_right hC.le (hc₁ i))
    by_cases ht : t ∈ B
    · have hle := (norm_le_pi_norm (v t) i).trans (hM t ht)
      exact ((le_abs_self _).trans hle).trans_lt ((le_abs_self M).trans_lt
        (lt_add_one _))
    simpa [v,hz t ht] using hC
  let u : L → Smooth ℝ := fun i =>
    ⟨fun t => ev t χ * Real.sqrt (C * c i - v t i),
      (regular χ).mul ((contDiff_const.sub (contDiff_pi.mp hv i)).sqrt
        (fun t => (hpos i t).ne'))⟩
  refine ⟨K,u,hK,hki,?_,?_⟩
  · intro i
    apply supported_of_off hK.isClosed
    intro t ht
    change ev t χ * _ = 0
    rw [hχ.off t ht,zero_mul]
  intro t
  have eq : (fun i => (ev t (u i))^2) = (ev t χ)^2 • (C • c - R (m t)) := by
    funext i
    change (ev t χ * Real.sqrt (C * c i - v t i))^2 = (ev t χ)^2 * (C * c i - v t i)
    rw [mul_pow,Real.sq_sqrt (hpos i t).le]
  rw [eq,map_smul,map_sub,map_smul,hc,hR]
  by_cases ht : t ∈ B
  · simp [he t ht]
  simp [hz t ht]

end
end NavierStokes.Stress.Rotation
