module

public import NavierStokes.Potential.HarmonicTranslation

/-!
# Smooth local translates tested against a distribution

Work on a fixed compact set K inside the open set. The translated test
function is set to zero when its support leaves K. All differentiation
takes place in the open region where the translated supports fit inside K.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Metric
open scoped Distributions ContDiff

noncomputable section

namespace NavierStokes.Potential

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Opens E}

def partialTest (v : E) (φ : 𝓓(U, ℝ)) : 𝓓(U, ℝ) :=
  TestFunction.lineDerivCLM ℝ v φ

theorem partialTest_coe (v : E) (φ : 𝓓(U, ℝ)) :
    ⇑(partialTest v φ) = fun y => fderiv ℝ φ y v := by
  funext y
  rw [partialTest, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) (k := ⊤) φ (by simp)]

theorem partialTest_support (v : E) (φ : 𝓓(U, ℝ)) :
    tsupport (partialTest v φ) ⊆ tsupport φ := by
  rw [partialTest_coe]
  exact tsupport_fderiv_apply_subset ℝ v

variable (K : Compacts E)

open scoped Classical in
def shift (φ : 𝓓(U, ℝ)) (x : E) : 𝓓_{K}(E, ℝ) :=
  if h : Function.support (fun y => φ (y + x)) ⊆ K then
    ContDiffMapSupportedIn.of_support_subset
      (φ.contDiff.comp (contDiff_id.add contDiff_const)) h
  else 0

def Fits (φ : 𝓓(U, ℝ)) (x : E) : Prop :=
  ∀ y, y + x ∈ tsupport φ → y ∈ K

variable {K} {φ : 𝓓(U, ℝ)} {x : E}

theorem Fits.partialTest (h : Fits K φ x) (v : E) : Fits K (partialTest v φ) x :=
  fun y hy => h y (partialTest_support v φ hy)

theorem shift_coe (h : Fits K φ x) : ⇑(shift K φ x) = fun y => φ (y + x) := by
  have hs : Function.support (fun y => φ (y + x)) ⊆ K :=
    fun y hy => h y (subset_tsupport φ hy)
  rw [shift, dite_eq_left hs]
  rfl

open ContDiffMapSupportedIn

private theorem test_tendsto_zero {ι : Type*} {l : Filter ι} {f : ι → 𝓓_{K}(E, ℝ)}
    (h : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ y, ‖iteratedFDeriv ℝ n (f i) y‖ ≤ ε) :
    Tendsto f l (𝓝 0) := by
  rw [(isUniformEmbedding_pi_structureMapCLM ℝ (n := ⊤) (K := K)
    (F := ℝ)).isEmbedding.isInducing.tendsto_nhds_iff, map_zero, tendsto_pi_nhds]
  intro n
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h n (ε / 2) (half_pos hε)] with i hi
  change dist (structureMapCLM ℝ ⊤ n (f i)) 0 < ε
  refine (dist_zero_right (structureMapCLM ℝ ⊤ n (f i))).trans_lt ?_
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr ?_)
    (half_lt_self hε)
  rwa [structureMapCLM_top_apply]

private theorem test_tendsto {ι : Type*} {l : Filter ι} {f : ι → 𝓓_{K}(E, ℝ)}
    {g : 𝓓_{K}(E, ℝ)} (h : Tendsto (fun i => f i - g) l (𝓝 0)) :
    Tendsto f l (𝓝 g) := by
  simpa only [sub_add_cancel, zero_add] using h.add (tendsto_const_nhds (x := g))

theorem shift_continuousAt (h : ∀ᶠ z in 𝓝 x, Fits K φ z) :
    ContinuousAt (shift K φ) x := by
  apply test_tendsto
  refine test_tendsto_zero fun n ε hε => ?_
  have hu := (φ.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) n).uniformContinuous_of_continuous
    (φ.contDiff.continuous_iteratedFDeriv (by simp))
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  filter_upwards [h, ball_mem_nhds x hδ] with z hz hz' y
  change ‖iteratedFDeriv ℝ n (⇑(shift K φ z) - ⇑(shift K φ x)) y‖ ≤ ε
  rw [iteratedFDeriv_sub_apply ((shift K φ z).contDiff.contDiffAt.of_le (by simp))
    ((shift K φ x).contDiff.contDiffAt.of_le (by simp)), shift_coe hz, shift_coe h.self_of_nhds,
    iteratedFDeriv_comp_add_right, iteratedFDeriv_comp_add_right, ← dist_eq_norm]
  exact (hd (by rwa [dist_add_left])).le

theorem shift_slope (h : ∀ᶠ z in 𝓝 x, Fits K φ z) (v : E) :
    Tendsto (fun t : ℝ => t⁻¹ • (shift K φ (x + t • v) - shift K φ x))
      (𝓝[≠] 0) (𝓝 (shift K (partialTest v φ) x)) := by
  apply test_tendsto
  refine test_tendsto_zero fun n ε hε => ?_
  have hs : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)
        (a := 0))).smul (tendsto_const_nhds (x := v)))
  filter_upwards [hs.eventually h, transError_iterated φ.contDiff φ.hasCompactSupport v hε n]
    with t ht hle y
  have he : ⇑(t⁻¹ • (shift K φ (x + t • v) - shift K φ x) - shift K (partialTest v φ) x) =
      fun z => transError φ v t (z + x) := by
    funext z
    simp only [sub_apply, smul_apply, shift_coe ht, shift_coe h.self_of_nhds,
      shift_coe (h.self_of_nhds.partialTest v), partialTest_coe, transError, add_assoc]
  rw [he, iteratedFDeriv_comp_add_right]
  exact hle _

end NavierStokes.Potential
