module

public import NavierStokes.Strong.Bootstrap
public import NavierStokes.Stokes.FiniteWords
public import NavierStokes.Pressure.TestPathMomentum

/-! # Smooth ambient forces in finite-order spatial Sobolev spaces -/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Strong

open Domain Domain.High NavierStokes.Stress NavierStokes.Pressure

variable {d : ℕ} (D : Domain d) {F : SpaceTime d → Point d} (hF : ContDiff ℝ ∞ F)

/-- Pass smoothness of a finite table of weak derivatives to the closed subspace
encoding compatible tables. We first equip the finite product with its Hilbert norm. -/
theorem contDiff_sobolev {k : ℕ} {g : ℝ → D.sobolev k}
    (h : ContDiff ℝ ∞ (fun t => (g t).val)) : ContDiff ℝ ∞ g := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Words d k => D.Bulk ℝ)
  let K := (D.sobolev k).comap e.toContinuousLinearMap.toLinearMap
  have : CompleteSpace K :=
    completeSpace_coe_iff_isComplete.mpr ((D.sobolev_isClosed k).preimage e.continuous).isComplete
  let B : K →L[ℝ] D.sobolev k :=
    (e.toContinuousLinearMap ∘L K.subtypeL).codRestrict _ (fun w => w.property)
  let L := B ∘L K.orthogonalProjectionOnto ∘L e.symm.toContinuousLinearMap
  have he (u : D.sobolev k) : L u.val = u := by
    have hmem : e.symm u.val ∈ K := by
      change e (e.symm u.val) ∈ D.sobolev k
      rw [e.apply_symm_apply]
      exact u.property
    apply Subtype.ext
    change e (K.orthogonalProjectionOnto (e.symm u.val)).val = u.val
    rw [K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_,hmem⟩,e.apply_symm_apply]
  have ha : L ∘ (fun t => (g t).val) = g := funext fun t => he (g t)
  exact ha ▸ L.contDiff.comp h

def bodyCoeff (i : Fin d) (t : ℝ) : Coeff d :=
  ⟨fun x => F (t,x) i,(contDiff_euclidean.mp hF i).comp (contDiff_const.prodMk contDiff_id)⟩

theorem bodyWord_smooth (i : Fin d) (l : List (Fin d)) :
    ContDiff ℝ ∞ (fun p : SpaceTime d => (smoothWord (bodyCoeff hF i p.1) l).val p.2) := by
  induction l with
  | nil => exact contDiff_euclidean.mp hF i
  | cons j l ih =>
    let G := fun p : SpaceTime d => (smoothWord (bodyCoeff hF i p.1) l).val
    have hg : ContDiff ℝ ∞ G.uncurry :=
      ih.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact (hg.fderiv contDiff_snd (by simp)).clm_apply contDiff_const

theorem bodySlice_component_ae (i : Fin d) (t : ℝ) :
    ⇑(D.componentBulk i (bodySlice D hF.continuous t)) =ᵐ[D.bulk] (bodyCoeff hF i t).val :=
  (D.componentBulk_ae i _).trans
    ((bodySlice_ae D hF.continuous t).fun_comp (EuclideanSpace.proj (𝕜 := ℝ) i))

theorem bodySlice_range (k : ℕ) (t : ℝ) :
    ∃ z, D.vectorSobolevEmbed k z = bodySlice D hF.continuous t :=
  (D.vectorSobolev_range k _).mpr fun i => reg_of_all
    (hasAllGrad_of_smooth (Smooth.regular (bodyCoeff hF i t)) (bodySlice_component_ae D hF i t)) k

def bodySobolev (k : ℕ) (t : ℝ) : D.vectorSobolev k :=
  (bodySlice_range D hF k t).choose

theorem bodySobolev_apply (k : ℕ) (t : ℝ) :
    D.vectorSobolevEmbed k (bodySobolev D hF k t) = bodySlice D hF.continuous t :=
  (bodySlice_range D hF k t).choose_spec

theorem bodySobolev_word_ae (k : ℕ) (t : ℝ) (i : Fin d) (l : Words d k) :
    ⇑((bodySobolev D hF k t i).val l) =ᵐ[D.bulk] (smoothWord (bodyCoeff hF i t) l.val).val := by
  apply D.smoothWord_ae _ _ _ (D.sobolev_word k _ l)
  rw [← D.component_vectorSobolevEmbed,bodySobolev_apply]
  exact bodySlice_component_ae D hF i t

theorem bodySobolev_smooth (k : ℕ) : ContDiff ℝ ∞ (bodySobolev D hF k) := by
  refine contDiff_pi.mpr fun i => contDiff_sobolev D (contDiff_pi.mpr fun l => ?_)
  let g := fun t => (smoothWord (bodyCoeff hF i t) l.val).val
  have hg : ContDiff ℝ ∞ g.uncurry := bodyWord_smooth hF i l.val
  have he : D.family hg = fun t => (bodySobolev D hF k t i).val l := funext fun t =>
    Lp.ext ((D.family_ae hg t).trans (bodySobolev_word_ae D hF k t i l).symm)
  exact he ▸ D.family_smooth hg

theorem bodySlice_order (k : ℕ) : SmoothOrder D k (bodySlice D hF.continuous) univ :=
  ⟨bodySobolev D hF k,(bodySobolev_smooth D hF k).contDiffOn,
    fun t _ => bodySobolev_apply D hF k t⟩


theorem smoothWord_bound (a : Coeff d) (l : List (Fin d)) (n : ℕ) (x : Point d) :
    ‖iteratedFDeriv ℝ n (smoothWord a l).val x‖ ≤
      ‖iteratedFDeriv ℝ (n+l.length) a.val x‖ := by
  induction l generalizing n with
  | nil => exact le_rfl
  | cons i l ih =>
    refine (norm_iteratedFDeriv_clm_apply_const (f := fderiv ℝ (smoothWord a l).val)
      (c := axis i) ((Smooth.regular _).fderiv_right (by simp : ∞+1 ≤ ∞)).contDiffAt
      (n := n) (by simp)).trans ?_
    rw [show ‖axis i‖ = 1 by simp [axis],one_mul,norm_iteratedFDeriv_fderiv,
      show n + (i::l).length = n+1+l.length by simp; omega]
    exact ih (n+1)

/-- A bound uniform over individual spatial derivative orders, with no dependence
on the time variable or the number of components in the product norm. -/
theorem bodySlice_bound (k : ℕ) (t : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ j ≤ k, ∀ x ∈ D.carrier, ‖iteratedFDeriv ℝ j (fun y => F (t,y)) x‖ ≤ M) :
    ‖bodySobolev D hF k t‖ ≤ M * ‖D.scalarOne‖ := by
  have hr := mul_nonneg hM (norm_nonneg D.scalarOne)
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
  change ‖(bodySobolev D hF k t i).val‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun l => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet, bodySobolev_word_ae D hF k t i l,
    D.scalarOne_ae] with x hx he ho
  rw [he,ho,norm_one,_root_.mul_one]
  have h := smoothWord_bound (bodyCoeff hF i t) l.val 0 x
  rw [norm_iteratedFDeriv_zero,zero_add] at h
  let p := EuclideanSpace.proj (𝕜 := ℝ) i
  have hp : ‖p‖ ≤ 1 := p.opNorm_le_bound zero_le_one fun y => by
    rw [one_mul]
    exact PiLp.norm_apply_le y i
  have hf : ContDiff ℝ ∞ (fun y => F (t,y)) := hF.comp (contDiff_const.prodMk contDiff_id)
  exact h.trans ((p.norm_iteratedFDeriv_comp_left hf.contDiffAt (n := l.val.length)
    (by simp)).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans
      (hb _ l.property x hx)))

end NavierStokes.Strong
