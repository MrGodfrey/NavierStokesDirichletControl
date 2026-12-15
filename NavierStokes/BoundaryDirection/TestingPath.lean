module

public import NavierStokes.BoundaryDirection.TestingOdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Testing the angular residual against a smooth path of Dirichlet states -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear Linear.Smoothing Real

variable {d : ℕ} {D : Domain d} {G : Background d} {a b p q s t h δ B M σ : ℝ}
  {R : ℝ → ℝ → Point d → Point d} {k : ℕ}


private theorem map_deriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → E}
    (L : E →L[ℝ] F) (hg : ContDiff ℝ ∞ g) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (L ∘ g) t = L (iteratedDeriv n g t) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have he : deriv (L ∘ g) = L ∘ deriv g := funext fun s =>
      (L.hasFDerivAt.comp_hasDerivAt s (hg.differentiable (by simp) s).hasDerivAt).deriv
    rw [iteratedDeriv_succ',he,iteratedDeriv_succ' (f := g)]
    exact ih (ContDiff.deriv' (hg.of_le (by simp)))

namespace LinearOscillation

attribute [local instance] Linear.Smoothing.compactCarrier

variable (r : LinearOscillation D a h σ k B R)

include r

theorem joint : ContDiff ℝ ∞
    (Function.uncurry (fun z : ℝ × ℝ => R z.1 z.2)) :=
  r.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))

def path (r : LinearOscillation D a h σ k B R) (t θ : ℝ) : D.Velocity :=
  spaceMap D 2 (Potential.slice (closure D.carrier) r.joint (t,θ))

theorem path_smooth : ContDiff ℝ ∞ r.path.uncurry :=
  (spaceMap D 2).contDiff.comp (Potential.slice_smooth r.joint)

theorem path_ae (t θ : ℝ) : ⇑(r.path t θ) =ᵐ[D.bulk] R t θ := by
  refine (spaceExt_mem D 2 _).coeFn_toLp.trans ?_
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  exact spaceExt_eq D _ hx

theorem path_odd (t θ : ℝ) : r.path t (θ+π) = -r.path t θ := by
  apply Lp.ext
  filter_upwards [r.path_ae t (θ+π),Lp.coeFn_neg (r.path t θ),r.path_ae t θ,
    ae_restrict_mem D.isOpen.measurableSet] with x hx he hy hz
  rw [hx,he,Pi.neg_apply,hy,r.odd t θ x (subset_closure hz)]

theorem path_off (ht : t ∉ Icc (a+σ/2) (a+29*h/32)) (θ : ℝ) : r.path t θ = 0 := by
  apply Lp.ext
  filter_upwards [r.path_ae t θ,Lp.coeFn_zero (Point d) 2 D.bulk,
    ae_restrict_mem D.isOpen.measurableSet] with x hx he hz
  rw [hx,he,Pi.zero_apply,r.off t ht θ x (subset_closure hz)]

theorem path_bound (ht : t ∈ Icc a (a+h)) (θ : ℝ) :
    JetBound k (fun u => r.path u θ) t B := by
  let g := fun u => Potential.slice (closure D.carrier) r.joint (u,θ)
  have hg : ContDiff ℝ ∞ g :=
    (Potential.slice_smooth r.joint).comp (contDiff_id.prodMk contDiff_const)
  intro j hj
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedDeriv j (spaceMap D 2 ∘ g) t‖ ≤ _
  rw [map_deriv _ hg,Lp.norm_def]
  let y := iteratedDeriv j g t
  have he : ⇑(spaceMap D 2 y) =ᵐ[D.bulk] fun x => iteratedDeriv j (fun u => R u θ x) t := by
    refine (spaceExt_mem D 2 y).coeFn_toLp.trans ?_
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [spaceExt_eq D y hx]
    exact (map_deriv (ContinuousMap.evalCLM ℝ (α := closure D.carrier)
      (M := Point d) ⟨x,subset_closure hx⟩) hg j t).symm
  rw [eLpNorm_congr_ae he]
  exact r.bound t ht θ j hj

variable {v : ℝ → D.VGraph}

theorem pair (hσ : 0 < σ) (hh : h ∈ Ioc 0 1)
    (hc : a+29*h/32 < b) (hb : b ≤ a+h) (hd : 0 < δ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hv : ContDiffOn ℝ ∞ v (Ioo a b)) (hj : ∀ t ∈ Ioo a b, JetBound k v t M) :
    |∫ t, ⟪r.path t (t/δ^2),D.massInclusion (v t)⟫ ∂timeMeasure a b| ≤
      (π/2)^k * δ^(2*k) * (2^k*B*M) := by
  let F := fun t θ => ⟪r.path t θ,D.massInclusion (v t)⟫
  have hF (t θ) (ht : t ∉ Icc (a+σ/2) (a+29*h/32)) : F t θ = 0 := by
    unfold F
    rw [r.path_off ht,inner_zero_left]
  have hi : Icc (a+σ/2) (a+29*h/32) ⊆ Ioo a b :=
    Icc_subset_Ioo (by linarith) hc
  have hm : Ioo a b ⊆ Icc a (a+h) :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hb)
  have hs (θ) : tsupport (fun t => F t θ) ⊆ Ioo a b := by
    refine (closure_minimal ?_ isClosed_Icc).trans hi
    intro t ht
    exact Classical.byContradiction fun h => ht (hF t θ h)
  have hf : ContDiff ℝ ∞ F.uncurry := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z.1 ∈ Ioo a b
    · exact r.path_smooth.contDiffAt.inner ℝ
        (D.massInclusion.contDiff.contDiffAt.comp _ ((hv.contDiffAt
          (isOpen_Ioo.mem_nhds hz)).comp _ contDiffAt_fst))
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt
      (isClosed_Icc.isOpen_compl.mem_nhds (show z.1 ∈ (Icc (a+σ/2) (a+29*h/32))ᶜ
        from fun h => hz (hi h)))] with y hy
    exact hF y.1 y.2 hy
  have ho (t θ) : F t (θ+π) = - F t θ := by
    unfold F
    rw [r.path_odd,inner_neg_left]
  have htest (t) (ht : t ∈ Ioo a b) (θ) :
      |iteratedDeriv k (fun u => F u θ) t| ≤ 2^k*B*M := by
    have hjet : CompactJet a b k B (fun u => r.path u θ) := by
      refine ⟨r.path_smooth.comp (contDiff_id.prodMk contDiff_const),?_,
        fun u hu => r.path_bound (hm hu) θ⟩
      refine (closure_minimal ?_ isClosed_Icc).trans hi
      intro u hu
      exact Classical.byContradiction fun h => hu (r.path_off h θ)
    exact (hjet.bulk (D := D) hv hj).bound t ht
  have ht := Odd.test_bound hf hs ho (by linarith [hh.1]) (by linarith [hh.2]) hd
    (by positivity) k htest 0
  unfold Odd.test Odd.shift at ht
  simp only [add_zero,integral_Icc_eq_integral_Ioo] at ht
  exact ht

end LinearOscillation
end NavierStokes.BoundaryDirection
