module

public import NavierStokes.Spaces.Partition
public import Mathlib.Analysis.Distribution.TestFunction

/-!
# Multiplication with a change of compact support

The output is placed on the support of the cutoff, regardless of the
input compact set. Both spaces use the same global derivative maps.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open TopologicalSpace Set
open scoped ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L : Compacts E} {χ : E → ℝ}

/-- Shrink the declared support of the outputs of a continuous map.
The underlying functions and all their derivatives are unchanged. -/
def repack {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (A : X →L[ℝ] 𝓓_{K}(E, ℝ)) (hs : ∀ u, Function.support (A u) ⊆ L) :
    X →L[ℝ] 𝓓_{L}(E, ℝ) where
  toFun u := ContDiffMapSupportedIn.of_support_subset (A u).contDiff (hs u)
  map_add' u v := by
    apply ContDiffMapSupportedIn.ext
    intro x
    exact congrArg (fun φ : 𝓓_{K}(E, ℝ) => φ x) (A.map_add u v)
  map_smul' c u := by
    apply ContDiffMapSupportedIn.ext
    intro x
    exact congrArg (fun φ : 𝓓_{K}(E, ℝ) => φ x) (A.map_smul c u)
  cont := by
    apply (ContDiffMapSupportedIn.continuous_iff_comp _).mpr
    intro i
    exact (ContDiffMapSupportedIn.continuous_iff_comp _).mp A.continuous i

def localize (K : Compacts E) (hd : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ L) : 𝓓_{K}(E, ℝ) →L[ℝ] 𝓓_{L}(E, ℝ) :=
  repack (ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ) hd)
    fun φ => by
      intro x hx
      apply hs
      apply subset_closure
      exact fun h => hx (by change φ x * χ x = 0; rw [h,mul_zero])

@[simp] theorem localize_apply (hd : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ L)
    (φ : 𝓓_{K}(E, ℝ)) (x : E) : localize K hd hs φ x = φ x * χ x := rfl

end
end NavierStokes.Pressure
