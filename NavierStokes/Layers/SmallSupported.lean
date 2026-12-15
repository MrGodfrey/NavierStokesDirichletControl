module

public import NavierStokes.Layers.SmallPatch
public import NavierStokes.Layers.OuterData
public import NavierStokes.Spaces.Partition

/-! # Harmonic modes supported during the oscillations -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {a b : ℝ}

theorem TubeWidth.supported_repair [NeZero d] (T : D.TubeWidth)
    {A : Flow d} (hA : ContDiff ℝ ∞ A.uncurry)
    (ht : ∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A t y⟫ = 0)
    (hI : tsupport A ⊆ Ioo a b) :
    ∃ H : Repair D (Icc a b) A, tsupport H.R ⊆ Ioo a b ∧ tsupport H.P ⊆ Ioo a b := by
  obtain ⟨H⟩ := T.repair_exists hA ht a b
  have hk := isCompact_Icc.of_isClosed_subset (isClosed_tsupport A) (hI.trans Ioo_subset_Icc_self)
  obtain ⟨w,V,hw,_,hs,_,_,hv,he⟩ := smooth_plateau hk isOpen_Ioo hI
  have hw' : ContDiff ℝ ∞ (fun p : ℝ × Point d => w p.1) := hw.comp contDiff_fst
  have hm (t : ℝ) (ht : t ∈ Icc a b) (x : Point d) (hx : x ∈ closure D.carrier) :
      w t • H.R t x = H.R t x := by
    by_cases hi : t ∈ tsupport A
    · rw [he _ (hv hi),one_smul]
    rw [H.zero t ht (image_eq_zero_of_notMem_tsupport hi) _ hx,smul_zero]
  refine ⟨⟨⟨w • H.R,w • H.P,hw'.smul H.field,hw'.smul H.pressure,?_,?_⟩,?_,?_⟩,
    (tsupport_smul_subset_left _ _).trans hs,(tsupport_smul_subset_left _ _).trans hs⟩
  · intro t ht x hx
    change gradient (w t • H.P t) x = w t • H.R t x
    rw [← H.grad t ht hx,
      gradient,fderiv_const_smul ((flow_slice H.pressure t).differentiable (by simp) _),map_smul]
    rfl
  · intro t ht x hx
    change Piola.div (w t • H.R t) x = 0
    rw [Piola.div,fderiv_const_smul ((flow_slice H.field t).differentiable (by simp) _),
      map_smul,← Piola.div,H.sol t ht x hx,smul_zero]
  · intro t ht x hx
    change ⟪D.normal x,w t • H.R t x⟫ = _
    rw [hm _ ht _ (frontier_subset_closure hx),H.normal _ ht _ hx]
  · intro t ht hz x hx
    change w t • H.R t x = 0
    rw [hm _ ht _ hx,H.zero _ ht hz _ hx]

theorem TubeWidth.leading_repair [NeZero d] (T : D.TubeWidth)
    {ι : Type} (n : ι → ℕ) (hn : ∀ i, 0 < n i) (A : ι → Flow d)
    (hs : ∀ i, ContDiff ℝ ∞ (A i).uncurry)
    (ht : ∀ i t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A i t y⟫ = 0)
    (hz : ∀ i, tsupport (A i) ⊆ Ioo 0 b) :
    ∃ F : FourierSum d ι, D.OuterHarmonic b F ∧
      (∀ i, F.g i = wave (n i) (-1 / root (n i))) ∧
      (∀ i, avg (F.g i) = 0) ∧
      (∀ i t, t ∈ Icc 0 b → ∀ x ∈ frontier D.carrier,
        ⟪D.normal x,F.F i t x⟫ = D.surfaceDiv (A i t) x) := by
  choose H hR hP using fun i => T.supported_repair (hs i) (ht i) (hz i)
  refine ⟨⟨fun i => (H i).R,fun i => wave (n i) (-1 / root (n i)),
    fun i => (H i).field,fun i => .basic _ _⟩,?_,fun _ => rfl,
    fun i => avg_wave_ne (by exact_mod_cast (hn i).ne' : (n i:ℤ) ≠ 0) _,
    fun i => (H i).normal⟩
  intro i
  refine ⟨hR i,fun t ht => ⟨(flow_slice (H i).field t).contDiffOn,fun x hx => ?_⟩,
    (H i).P,(H i).pressure,hP i,(H i).grad⟩
  have h := (H i).sol t ht x hx
  rw [Piola.div_coords ((flow_slice (H i).field t).differentiable (by simp) x)] at h
  exact h

namespace SlipFamily

variable {B : Set (Point d)} {ε κ : ℝ} (S : D.SlipFamily B (Ioo 0 ε) κ) (T : D.TubeWidth)

def amplitudeLift (i : Fin S.count) (t : ℝ) := T.traceLift ((S.mode i).U t)

theorem amplitudeLift_smooth (i : Fin S.count) :
    ContDiff ℝ ∞ (S.amplitudeLift T i).uncurry :=
  T.traceLift_family (b := (S.mode i).U) (fun j => (S.mode i).smooth j)

theorem amplitudeLift_tangent (i : Fin S.count) (t : ℝ) (x : Point d)
    (hx : x ∈ frontier D.carrier) : ⟪D.normal x,S.amplitudeLift T i t x⟫ = 0 := by
  rw [amplitudeLift,T.traceLift_wall _ hx]
  exact ((S.mode i).generated.spatial t).tangent x hx

theorem amplitudeLift_support (i : Fin S.count) :
    tsupport (S.amplitudeLift T i) ⊆ Ioo 0 ε := by
  apply Subset.trans _ (S.mode i).support
  apply closure_mono
  intro t ht
  by_contra h
  have hz : (S.mode i).U t = 0 := not_not.mp h
  apply ht
  funext x
  simp [amplitudeLift,hz,T.traceLift_eval,wallDiff]

theorem leading_repair [NeZero d] :
    ∃ F : FourierSum d (Fin S.count), D.OuterHarmonic ε F ∧
      (∀ i, F.g i = wave (S.n i) (-1 / root (S.n i))) ∧
      (∀ i, avg (F.g i) = 0) ∧
      (∀ i t, t ∈ Icc 0 ε → ∀ x ∈ frontier D.carrier,
        ⟪D.normal x,F.F i t x⟫ = D.surfaceDiv (S.amplitudeLift T i t) x) :=
  T.leading_repair S.n S.positive _ (S.amplitudeLift_smooth T)
    (S.amplitudeLift_tangent T) (S.amplitudeLift_support T)

end SlipFamily
end NavierStokes.Domain
