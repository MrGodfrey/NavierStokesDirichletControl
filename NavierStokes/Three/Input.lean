module

public import NavierStokes.Three.Jets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical realization of the amplitudes, the exact mean identity, and the small error. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Stress Stress.Line Stress.Osc

namespace Data

variable [Fintype ι] [Fintype J] {M : Exterior D Q ι} {T : D.TubeWidth} {α : ι → Smooth ℝ}
    {I : Set ℝ} {W : J → Wave D I Q 2} {C : ℝ} {n : ℕ}
    {f g E : Fin 3 → Smooth (SpaceTime 3)} {p F : Smooth (SpaceTime 3)}

open Pressure
attribute [local instance] Smoothing.compactCarrier

variable (h : Data M T n B δ α W f g p F E)

include h in
theorem vector_eq (t : ℝ) (x : Point 3) :
    assemble (corrected g W p) t x = atTime F t x • axis 2 + assemble E t x := by
  ext i
  simp only [assemble,WithLp.ofLp_toLp,PiLp.add_apply,PiLp.smul_apply,h.inner.identity,
    atTime,map_add]
  by_cases hi : i = 2
  · subst i; simp [axis,EuclideanSpace.single]
  · simp [axis,EuclideanSpace.single,hi]

include h in
theorem error_jet (hi : I ⊆ Ioo a b) :
    CompactJet a b 0 (‖spaceMap D 2‖*(3*(B^2*δ^2)))
      (spatialPath D 2 (assemble_smooth E)) := by
  refine spatialPath_jet D 2 _ (by positivity) ?_ ?_
  · let K := ⋃ i, Prod.fst '' tsupport (E i).val
    refine ⟨K,isCompact_iUnion (fun i => (h.inner.error i).1.image continuous_fst),?_,?_⟩
    · apply iUnion_subset
      intro i
      rintro _ ⟨z,hz,rfl⟩
      exact hi ((h.inner.error i).2 hz).1
    intro t ht
    funext x
    ext i
    exact image_eq_zero_of_notMem_tsupport (f := (E i).val) (x := (t,x))
      (fun hx => ht (mem_iUnion.mpr ⟨i,(t,x),hx,rfl⟩))
  · intro t _ x _
    apply JetBound.zero
    conv_lhs => rw [← sum_axis (assemble E t x)]
    refine (norm_sum_le _ _).trans ?_
    have hx (i : Fin 3) : ‖assemble E t x i • axis i‖ ≤ B^2*δ^2 := by
      rw [norm_smul,show ‖axis i‖ = 1 by simp [axis],mul_one]
      exact (h.inner.small i (t,x)).base
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)

private theorem residual_map {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {r : ℝ → V} (hr : CompactJet a b 0 B r)
    (L : V →L[ℝ] G →L[ℝ] ℝ) (hL : ∀ x y, ‖L x y‖ ≤ ‖x‖*‖y‖) :
    CompactJet a b 0 B (fun t => -L (r t)) := by
  refine ⟨(L.contDiff.comp hr.smooth).neg,?_,fun t ht => ?_⟩
  · refine Set.Subset.trans (closure_mono ?_) hr.support
    intro t ht hz
    change r t = 0 at hz
    exact ht (by simp [hz])
  · apply JetBound.zero
    rw [norm_neg]
    exact ((L (r t)).opNorm_le_bound (norm_nonneg _) (hL _)).trans (hr.bound t ht).base

include h in
theorem residual (hi : I ⊆ Ioo a b) :
    CompactJet a b 0 (‖spaceMap D 2‖*(3*(B^2*δ^2)))
      (fun t => -bulkPair D (spatialPath D 2 (assemble_smooth E) t)) := by
  refine residual_map (h.error_jet hi) (bulkPair D) ?_
  intro x y
  exact (norm_inner_le_norm x (D.massInclusion y)).trans
    (mul_le_mul_of_nonneg_left (D.VEmbed_norm_le y) (norm_nonneg _))

include h in
theorem input (hc : Fixed M T n C) (hb : 0 ≤ B) (hd : δ ∈ Ioc 0 1) (hk : k+2 ≤ n)
    (hi : I ⊆ Ioo a b) (l : J → ℕ)
    {y : D.Path} (hy : ∀ t, ⇑(y t) =ᵐ[D.bulk] assemble f t) :
    ∃ z P H R, Input D a b (rate M.n l δ) offset k
      (‖spaceMap D 2‖*(4*C*B*δ⁻¹^2)) (‖spaceMap D 4‖*(C*B))
      (‖spaceMap D 2‖*(3*(B^2*δ^2)))
      (bodySlice D (singleForce_smooth 2 (M.control α δ l W F)).continuous) y z P H
      (fun i => spatialPath D 2 (M.profile_smooth T α δ W i)) R := by
  have hC := hc.large
  let P := fun i => spatialPath D 2 (pulse_smooth 2 (scalarHeat (M.part α W i)))
  let H := fun i => spatialPath D 2 (pulse_smooth 2 (M.part α W i))
  let X := bodySlice D (singleForce_smooth 2 (M.control α δ l W F)).continuous
  let L := loads (rate M.n l δ) offset P H
  let z := fun t => X t - y t - L t
  let e := spatialPath D 2 (assemble_smooth E)
  have hs (i) : Inside (Ioo a b ×ˢ Q) (M.part α W i) :=
    ⟨(h.part_inside i).1,Set.Subset.trans (h.part_inside i).2 (prod_mono hi (Subset.refl _))⟩
  refine ⟨z,P,H,_,fun i => pulse_jet D 2 (heat_inside (hs i)) (by positivity)
    (fun t _ x _ => h.load_jet hc hb hd hk i t x),
    fun i => pulse_jet D 2 (hs i) (by positivity)
      (fun t _ x _ => h.fast_jet hc hb hd (by omega) i t x),
    ?_,h.residual hi,fun t _ => (sub_add_cancel _ _).symm,?_⟩
  · intro i
    obtain ⟨K,hK,hI,ht⟩ := h.profile_compact i
    refine ⟨_,spatialPath_jet D 4 (M.profile_smooth T α δ W i) (by positivity)
      ⟨K,hK,hI.trans hi,ht⟩ (fun t _ x hx => h.profile_jet hc hb hd (by omega) i t x hx),?_⟩
    exact fun t => (spatialPath_ae D 4 _ t).trans (spatialPath_ae D 2 _ t).symm
  intro t _ v
  have hl : ⇑(L t) =ᵐ[D.bulk] fun x =>
      atTime (M.control α δ l W F) t x • axis 2 - atTime F t x • axis 2 :=
    M.load_image α δ l W F t (P := P) (H := H)
      (fun i => spatialPath_ae D 2 _ t) (fun i => spatialPath_ae D 2 _ t)
  have hz : ⇑(z t + e t) =ᵐ[D.bulk] fun x =>
      assemble (corrected g W p) t x - assemble f t x := by
    filter_upwards [Lp.coeFn_add (z t) (e t),Lp.coeFn_sub (X t - y t) (L t),
      Lp.coeFn_sub (X t) (y t),bodySlice_ae D (singleForce_smooth 2 (M.control α δ l W F)).continuous t,
      hy t,hl,spatialPath_ae D 2 (assemble_smooth E) t] with x hs h₁ h₂ h₃ h₄ h₅ h₆
    change X t x = atTime (M.control α δ l W F) t x • axis 2 at h₃
    change e t x = assemble E t x at h₆
    rw [hs,Pi.add_apply]
    change (X t - y t - L t) x + _ = _
    rw [h₁,Pi.sub_apply,h₂,Pi.sub_apply,h₃,h₄,h₅,h₆,h.vector_eq]
    abel
  have he := M.total_pair T α δ W h.balance t p
    (fun i => spatialPath_ae D 2 (M.profile_smooth T α δ W i) t) hz v
  rw [inner_add_left] at he
  rw [← he]
  change _ = _ + -⟪e t,D.massInclusion v⟫
  abel

end Data

end NavierStokes.Three
