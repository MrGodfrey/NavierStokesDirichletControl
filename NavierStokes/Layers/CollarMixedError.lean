module

public import NavierStokes.Layers.CollarExponential

/-! # Truncation estimates after parameter and normal differentiation

The base variable can contain any finite collection of slow times,
phases and ambient spatial coordinates. Constants do not depend on
the parameter point or on the scale.
-/

@[expose] public section
noncomputable section

open Set Filter ContinuousMultilinearMap
open scoped ContDiff Topology

namespace NavierStokes.Layers

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {F : ℝ → E → G}

def paramJet (m : ℕ) (F : ℝ → E → G) (x : E) (s : ℝ) :=
  iteratedFDeriv ℝ m (F s) x

theorem paramJet_eq (hf : ContDiff ℝ ∞ F.uncurry) (m : ℕ) (x : E) (s : ℝ) :
    paramJet m F x s = (iteratedFDeriv ℝ m F.uncurry (s,x)).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  let a : E →ᴬ[ℝ] ℝ × E :=
    { toFun x := (s,x)
      linear := LinearMap.inr ℝ ℝ E
      map_vadd' x v := by simp
      cont := by fun_prop }
  have h := ((hf.ftaylorSeries.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap a).mono
    (show (univ : Set E) ⊆ a ⁻¹' univ from fun _ _ => mem_univ _)
  have he := h.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := m) (by simp)
    uniqueDiffOn_univ (mem_univ x)
  rw [iteratedFDerivWithin_univ] at he
  exact he.symm

theorem paramJet_smooth (hf : ContDiff ℝ ∞ F.uncurry) (m : ℕ) (x : E) :
    ContDiff ℝ ∞ (paramJet m F x) := by
  rw [show paramJet m F x = _ from funext (paramJet_eq hf m x)]
  let L : (ℝ × E [×m]→L[ℝ] G) →L[ℝ] (E [×m]→L[ℝ] G) :=
    compContinuousLinearMapL (fun _ : Fin m => ContinuousLinearMap.inr ℝ ℝ E)
  exact L.contDiff.comp
    ((hf.iteratedFDeriv_right (m := ∞) (by simp : ∞ + m ≤ ∞)).comp
      (contDiff_id.prodMk (contDiff_const (c := x))))

theorem paramJet_smul (hf : ContDiff ℝ ∞ F.uncurry) (m : ℕ) (x : E) (a : ℝ → ℝ) :
    paramJet m (fun s y => a s • F s y) x = fun s => a s • paramJet m F x s := by
  funext s
  have hs : ContDiff ℝ ∞ (F s) := hf.comp ((contDiff_const (c := s)).prodMk contDiff_id)
  exact iteratedFDeriv_const_smul_apply (a := a s) (hs.contDiffAt.of_le (by simp))

theorem paramJet_sub {H : ℝ → E → G}
    (hf : ContDiff ℝ ∞ F.uncurry) (hg : ContDiff ℝ ∞ H.uncurry) (m : ℕ) (x : E) :
    paramJet m (fun s y => F s y - H s y) x = fun s => paramJet m F x s - paramJet m H x s := by
  funext s
  have hs : ContDiff ℝ ∞ (F s) := hf.comp ((contDiff_const (c := s)).prodMk contDiff_id)
  have ht : ContDiff ℝ ∞ (H s) := hg.comp ((contDiff_const (c := s)).prodMk contDiff_id)
  exact iteratedFDeriv_sub_apply (hs.contDiffAt.of_le (by simp)) (ht.contDiffAt.of_le (by simp))

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {c : ℝ}

theorem mixed_error (hc : 0 < c) (m k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ z M : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ z → 0 ≤ M →
      ∀ (F A : ℝ → E → G) (x : E), ContDiff ℝ ∞ F.uncurry → ContDiff ℝ ∞ A.uncurry →
        DecayAt k (paramJet m F x) c M z → DecayAt k (paramJet m A x) c M z →
        ‖iteratedDeriv k (paramJet m (fun s y => T.cutoff (δ*s) • F s y -
          (δ * deriv T.cutoff (δ*s)) • A s y - F s y) x) z‖ ≤
          C * M * δ^N * Real.exp (-(c/2)*z) := by
  obtain ⟨C,hC,h⟩ := T.cutoff_error_field (E := E [×m]→L[ℝ] G) hc k N
  refine ⟨C,hC,?_⟩
  intro δ z M hδ hd hz hm F A x hf ha hF hA
  let U s y := T.cutoff (δ*s) • F s y
  let V s y := (δ * deriv T.cutoff (δ*s)) • A s y
  have hs : ContDiff ℝ ∞ (fun w : ℝ × E => δ*w.1) := contDiff_const.mul contDiff_fst
  have hu : ContDiff ℝ ∞ U.uncurry := (T.cutoff.contDiff.comp hs).smul hf
  have hv : ContDiff ℝ ∞ V.uncurry :=
    (contDiff_const.mul (T.cutoff_deriv_smooth.comp hs)).smul ha
  have hw : ContDiff ℝ ∞ (Function.uncurry (fun s y => U s y - V s y)) := hu.sub hv
  rw [paramJet_sub hw hf,paramJet_sub hu hv]
  unfold U V
  rw [paramJet_smul hf m x (fun s => T.cutoff (δ*s)),
    paramJet_smul ha m x (fun s => δ * deriv T.cutoff (δ*s))]
  exact h δ z M hδ hd hz hm _ _ (paramJet_smooth hf m x) (paramJet_smooth ha m x) hF hA

theorem mixed_error_scalar (hc : 0 < c) (m k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ z M : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ z → 0 ≤ M →
      ∀ (F : ℝ → E → G) (x : E), ContDiff ℝ ∞ F.uncurry →
        DecayAt k (paramJet m F x) c M z →
        ‖iteratedDeriv k (paramJet m (fun s y => T.cutoff (δ*s) • F s y - F s y) x) z‖ ≤
          C * M * δ^N * Real.exp (-(c/2)*z) := by
  obtain ⟨C,hC,h⟩ := T.cutoff_error_main (E := E [×m]→L[ℝ] G) hc k N
  refine ⟨C,hC,?_⟩
  intro δ z M hδ hd hz hm F x hf hF
  have he (s : ℝ) (y : E) : T.cutoff (δ*s) • F s y - F s y = (T.cutoff (δ*s)-1) • F s y := by
    rw [sub_smul,one_smul]
  simp_rw [he]
  rw [paramJet_smul hf m x (fun s => T.cutoff (δ*s)-1)]
  exact h δ z M hδ hd hz hm _ (paramJet_smooth hf m x) hF

end NavierStokes.Layers
