module

public import NavierStokes.Potential.WallSide

/-!
# Realizing the first variation of a field supported inside one chart
-/

@[expose] public section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain.WallChart

variable {d : ℕ} {D : Domain d} {x n : Point d} (c : D.WallChart x n)
  {X : Point d → Point d} {K : Set (Point d)}

theorem pushed_inside (hs : ContDiff ℝ ∞ X) (hk : IsCompact K) (hsub : K ⊆ c.e.source) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ K, c.e y + t • c.pushed X y ∈ c.e.target := by
  apply hk.eventually_forall_of_forall_eventually
  intro y hy
  have hc : ContinuousAt (fun z : ℝ × Point d => c.e z.2 + z.1 • c.pushed X z.2) (0,y) :=
    ((c.e.continuousAt (hsub hy)).comp continuousAt_snd).add
      (continuousAt_fst.smul ((c.pushed_smooth hs (hsub hy)).continuousAt.comp (f := Prod.snd) (x := ((0:ℝ),y)) continuousAt_snd))
  exact hc.preimage_mem_nhds (c.e.open_target.mem_nhds (by simpa using c.e.map_source (hsub hy)))

theorem local_jet {v : Point d} {L : Point d →L[ℝ] ℝ} (hv : L v = 1)
    (hs : ContDiff ℝ ∞ X) (hk : IsCompact K) (hsub : K ⊆ c.e.source)
    (hoff : ∀ y ∉ K, X y = 0)
    (hside : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ K, ∀ z ∈ c.e.source,
      c.e z = c.e y + t • c.pushed X y → (z ∈ D.carrier ↔ y ∈ D.carrier)) :
    D.WallJet v X := by
  classical
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  obtain ⟨σ,hσ,hσ₀,hb⟩ := wall_parameter_cut
    (hL.eventually ((c.pushed_inside hs hk hsub).and hside))
  let τ := L ∘ σ
  have hτ : ContDiff ℝ ∞ τ := L.contDiff.comp hσ
  have hτ₀ : τ =ᶠ[𝓝 0] L := hσ₀.mono fun p hp => congrArg L hp
  have hzero : τ 0 = 0 := hτ₀.self_of_nhds.trans (map_zero L)
  let F := fun p y => c.e y + τ p • c.pushed X y
  let φ := fun p y => if y ∈ c.e.source then c.e.symm (F p y) else y
  have htar (p y : Point d) (hy : y ∈ c.e.source) : F p y ∈ c.e.target := by
    by_cases h : y ∈ K
    · exact (hb p).1 y h
    · simp only [F, pushed, hoff y h, map_zero, smul_zero, add_zero]
      exact c.e.map_source hy
  have hfix (p y : Point d) (hy : y ∉ K) : φ p y = y := by
    by_cases h : y ∈ c.e.source
    · simp only [φ, ite_eq_left h, F, pushed, hoff y hy, map_zero, smul_zero, add_zero,
        c.e.left_inv h]
    · exact ite_eq_right h
  refine ⟨φ, K, hk, ?_, ?_, hfix, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    rintro ⟨p,y⟩
    by_cases h : y ∈ c.e.source
    · have hd : ContDiffAt ℝ ∞ F.uncurry (p,y) :=
        ((c.smooth.contDiffAt (c.e.open_source.mem_nhds h)).comp _ contDiffAt_snd).add
          ((hτ.contDiffAt.comp _ contDiffAt_fst).smul
            ((c.pushed_smooth hs h).comp (f := Prod.snd) (p,y) contDiffAt_snd))
      refine ((c.smooth_inv.contDiffAt (c.e.open_target.mem_nhds (htar p y h))).comp
        (f := F.uncurry) (p,y) hd).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (p,y)).eventually
        (eventually_mem_set.mpr (c.e.open_source.mem_nhds h))] with z hz
      exact ite_eq_left hz
    · have hy : y ∈ Kᶜ := fun hy => h (hsub hy)
      refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (p,y)).eventually
        (eventually_mem_set.mpr (hk.isClosed.isOpen_compl.mem_nhds hy))] with z hz
      exact hfix z.1 z.2 hz
  · intro y
    by_cases h : y ∈ c.e.source
    · simp only [φ, ite_eq_left h, F, hzero, zero_smul, add_zero, c.e.left_inv h]
    · exact ite_eq_right h
  · intro p y
    by_cases h : y ∈ K
    · have hy := hsub h
      have ht := htar p y hy
      simp only [φ, ite_eq_left hy]
      exact (hb p).2 y h _ (c.e.map_target ht) (c.e.right_inv ht)
    · rw [hfix p y h]
  · intro y
    by_cases h : y ∈ c.e.source
    · let f := fun p => F p y
      have hf : HasFDerivAt f (L.smulRight (c.pushed X y)) 0 :=
        ((L.hasFDerivAt.congr_of_eventuallyEq hτ₀).smul_const (c.pushed X y)).const_add _
      have he : f 0 = c.e y := by simp [f, F, hzero]
      have hd : HasFDerivAt c.e.symm (fderiv ℝ c.e.symm (c.e y)) (f 0) := by
        rw [he]
        exact ((c.smooth_inv.contDiffAt (c.e.open_target.mem_nhds
          (c.e.map_source h))).differentiableAt (by simp)).hasFDerivAt
      have heq : (fun p => φ p y) = c.e.symm ∘ f := funext fun _ => ite_eq_left h
      rw [heq, (hd.comp 0 hf).fderiv]
      change fderiv ℝ c.e.symm (c.e y) (L v • c.pushed X y) = _
      rw [hv, one_smul]
      exact c.inverse_differential h (X y)
    · have hy : y ∉ K := fun hy => h (hsub hy)
      rw [show (fun p => φ p y) = fun _ => y from funext fun p => hfix p y hy, hoff y hy]
      simp

end NavierStokes.Domain.WallChart
