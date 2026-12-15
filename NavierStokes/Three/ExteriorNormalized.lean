module

public import NavierStokes.Three.ExteriorBound
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress Stress.External Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}


open Linear Linear.Smoothing Stress.Smooth Stress.Line

theorem normalized_exterior (hQ : D.IsInteriorControl Q) (T : D.TubeWidth)
    {K : Set (Point 3)} (hk : IsCompact K) (hq : K ⊆ Q) :
    ∃ (ι : Type) (_ : Fintype ι) (M : Exterior D Q ι) (I : Set ℝ) (J : Set (Point 3)) (d : ℝ),
      IsCompact I ∧ I ⊆ Ioo 0 (2/3) ∧ IsCompact J ∧ J ⊆ Q ∧ 0 < d ∧ d ≤ 1 ∧
      ∀ k : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ δ ∈ Ioc 0 d, ∀ f : Body,
        (∀ i, Supported (Icc (1/4) (3/5) ×ˢ K) (f i)) → (∀ i, Full k (f i).val 1) →
        ∃ (α : ι → Smooth ℝ) (g : Body), (∀ i, Supported I (α i)) ∧
          (∀ i t, JetBound k (α i).val t B) ∧ (∀ i, Supported (I ×ˢ J) (g i)) ∧
          (∀ i, Full k (g i).val (B^2)) ∧ (∀ t p, Rotation.moment D g t p = 0) ∧
          M.Balance T α δ (δ • f) g := by
  obtain ⟨P⟩ := AxisData.exists_data D
  obtain ⟨ι,hι,M,hM⟩ := Exterior.choose_cone P hQ
  obtain ⟨d,R,hd,hd',hR,hS⟩ := M.solver_exists T P hM
  have hsub : Icc (1/4:ℝ) (3/5) ⊆ Ioo 0 (2/3) := by
    intro t ht
    exact ⟨lt_of_lt_of_le (by norm_num) ht.1,lt_of_le_of_lt ht.2 (by norm_num)⟩
  obtain ⟨I,hI,h₀,hI',χ,hχ,he⟩ := Smooth.cutoff isCompact_Icc isOpen_Ioo hsub
  have hJ := hk.union (isCompact_iUnion (fun i => (M.footprint_spec T i).1))
  have hJ' := union_subset hq (iUnion_subset fun i => (M.footprint_spec T i).2.1)
  obtain ⟨Z,hZ,hz⟩ := moment_jet D
  refine ⟨ι,hι,M,I,_,d,hI,hI',hJ,hJ',hd,hd',?_⟩
  intro k
  obtain ⟨A,hA,ha⟩ := M.amplitudes T hI hχ hR hZ k
  obtain ⟨H,hH,hh⟩ := M.patch_jet T k hA
  let B := 1+A+H
  have hb : 1 ≤ B := by unfold B;linarith
  refine ⟨B,hb,?_⟩
  intro δ hδ f hf hu
  obtain ⟨S⟩ := hS δ hδ
  have hcut (t : ℝ) (ht : Rotation.moment D f t ≠ 0) : χ.val t = 1 := by
    apply he
    by_contra hn
    have hzero (x : Point 3) : assemble f t x = 0 := by
      ext i
      exact (hf i).off (t,x) (fun h => hn h.1)
    apply ht
    apply ContinuousLinearMap.ext
    intro p
    simp [Rotation.moment_apply,hzero]
  obtain ⟨α,hα,hα',hc⟩ := ha S (Rotation.moment D f) (moment_regular D f) (hz hu) hcut
  have hf' (i) : Supported (I ×ˢ K) (f i) := Subset.trans (hf i) (prod_mono h₀ Subset.rfl)
  have hδ' : δ ∈ Ioc (0:ℝ) 1 := ⟨hδ.1,hδ.2.trans hd'⟩
  exact ⟨α,M.patch T δ α f,hα,fun i t => (hα' i t).mono (by unfold B;linarith),
    M.patch_support T hI hk δ hα hf',fun i => (hh δ hδ' hα' hu i).mono
      ((show H ≤ B by unfold B;linarith).trans (le_self_pow₀ hb (by decide))),
    fun t => M.patch_moment T δ α f t (hc t),M.patch_balance T δ α f⟩

end NavierStokes.Three
