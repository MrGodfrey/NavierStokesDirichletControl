module

public import NavierStokes.Energy.GalerkinFrame
public import NavierStokes.Energy.GraphTestStage

/-!
# Mass and gradient identities for spectral graph projections

The same projection is orthogonal for the mass and graph forms.
Subtracting these identities gives the gradient pairing.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Energy.Galerkin

variable {X H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (M : X →L[ℝ] H) (r : Frame M)

def massTest (n : ℕ) : X →L[ℝ] r.space n :=
  let _ := r.finite n
  (r.space n).orthogonalProjectionOnto.comp M

theorem massTest_pair (n : ℕ) (z : X) (y : r.space n) :
    ⟪massTest M r n z,y⟫ = ⟪M z,(y : H)⟫ := by
  let _ := r.finite n
  exact (r.space n).inner_orthogonalProjectionOnto_eq_of_mem_right y (M z)

theorem massTest_data (n : ℕ) (z : X) : massTest M r n z = r.data n (M z) := by
  apply ext_inner_right ℝ
  intro y
  rw [massTest_pair]
  have h := r.orth n (M z) y
  rw [inner_sub_left,sub_eq_zero] at h
  exact h

def graphTest (n : ℕ) : X →L[ℝ] X := (r.J n).comp (massTest M r n)

theorem graphTest_eq (n : ℕ) (z : X) : graphTest M r n z = r.J n (r.data n (M z)) := by
  rw [graphTest,ContinuousLinearMap.comp_apply,massTest_data]

theorem graphTest_le (n : ℕ) (z : X) : ‖graphTest M r n z‖ ≤ ‖z‖ := by
  rw [graphTest_eq]
  exact r.norm n z

theorem graphTest_tendsto (z : X) :
    Tendsto (fun n => graphTest M r n z) atTop (𝓝 z) := by
  simp only [graphTest_eq]
  exact r.dense z

variable [CompleteSpace X] [CompleteSpace H]

theorem graphTest_pair (hc : IsCompactOperator M) (hi : Function.Injective M)
    (hr : r = makeFrame hc hi) (n : ℕ) (z : X) (y : r.space n) :
    ⟪graphTest M r n z,r.J n y⟫ = ⟪z,r.J n y⟫ := by
  rw [graphTest_eq]
  subst r
  have he := projectV_orthogonal hc n z (lift_mem hc hi n y)
  rw [inner_sub_left,sub_eq_zero] at he
  exact (congrArg (fun q : X => ⟪q,lift hc hi n y⟫) (lift_datum hc hi n z)).trans he.symm

theorem graphTest_gradient {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (K : X →L[ℝ] G) (hg : ∀ x y, ⟪x,y⟫ = ⟪M x,M y⟫ + ⟪K x,K y⟫)
    (hc : IsCompactOperator M) (hi : Function.Injective M) (hr : r = makeFrame hc hi)
    (n : ℕ) (z : X) (y : r.space n) :
    ⟪K (graphTest M r n z),K (r.J n y)⟫ = ⟪K z,K (r.J n y)⟫ := by
  have hm : ⟪M (graphTest M r n z),M (r.J n y)⟫ = ⟪M z,M (r.J n y)⟫ := by
    rw [graphTest,ContinuousLinearMap.comp_apply,r.image,r.image]
    exact massTest_pair M r n z y
  have he := graphTest_pair M r hc hi hr n z y
  rw [hg,hg z,hm] at he
  exact add_left_cancel he

theorem graphTest_integral {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (K : X →L[ℝ] G) (hg : ∀ x y, ⟪x,y⟫ = ⟪M x,M y⟫ + ⟪K x,K y⟫)
    (hc : IsCompactOperator M) (hi : Function.Injective M) (hr : r = makeFrame hc hi)
    (T : X →L[ℝ] X →L[ℝ] StrongDual ℝ X) {a b : ℝ} (hab : a ≤ b)
    {n : ℕ} {u : ℝ → r.space n} (hu : AbsolutelyContinuousOnInterval u a b)
    (hdu : ∀ᵐ t, t ∈ Icc a b → HasDerivAt u (deriv u t) t)
    (ht : ∀ᵐ t, t ∈ Icc a b → ∀ z : r.space n,
      HasDerivAt (fun s => ⟪z, u s⟫)
        (-1 * ⟪K (r.J n z), K (r.J n (u t))⟫ -
          T (r.J n (u t)) (r.J n (u t)) (r.J n z)) t)
    {φ : ℝ → X} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ioo a b) :
    (∫ t, ⟪M (deriv φ t), M (r.J n (u t))⟫ +
      (-1 * ⟪K (φ t), K (r.J n (u t))⟫ -
        T (r.J n (u t)) (r.J n (u t)) (graphTest M r n (φ t))) ∂timeMeasure a b) = 0 := by
  let P := massTest M r n
  have hp : ContDiff ℝ 1 (fun t => P (φ t)) := P.contDiff.comp (hφ.of_le (by simp))
  have hd (t) : HasDerivAt (fun s => P (φ s)) (P (deriv φ t)) t :=
    P.hasFDerivAt.comp_hasDerivAt t (hφ.differentiable (by simp) t).hasDerivAt
  have ha : φ a = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl a) (hs h).1
  have hb : φ b = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl b) (hs h).2
  let R := fun t => -1 * ⟪K (φ t), K (r.J n (u t))⟫ -
    T (r.J n (u t)) (r.J n (u t)) (graphTest M r n (φ t))
  have hR : ∀ᵐ t, t ∈ Icc a b →
      HasDerivAt (fun s => ⟪P (φ t), u s⟫) (R t) t := by
    filter_upwards [ht] with t ht' hm
    unfold R
    rw [← graphTest_gradient M r K hg hc hi hr n (φ t) (u t)]
    exact ht' hm (P (φ t))
  have he := test_by_parts hab hu hdu hp (by rw [ha,map_zero])
    (by rw [hb,map_zero]) hd hR
  simp only [P,massTest_pair] at he
  simp only [r.image]
  exact he

theorem graphTest_embedded {Y G : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (K : X →L[ℝ] G) (L : Y →L[ℝ] X)
    (hg : ∀ x y, ⟪x,y⟫ = ⟪M x,M y⟫ + ⟪K x,K y⟫)
    (hc : IsCompactOperator M) (hi : Function.Injective M) (hr : r = makeFrame hc hi)
    (T : X →L[ℝ] X →L[ℝ] StrongDual ℝ X) {a b : ℝ} (hab : a ≤ b)
    {n : ℕ} {u : ℝ → r.space n} (hu : AbsolutelyContinuousOnInterval u a b)
    (hdu : ∀ᵐ t, t ∈ Icc a b → HasDerivAt u (deriv u t) t)
    (ht : ∀ᵐ t, t ∈ Icc a b → ∀ z : r.space n,
      HasDerivAt (fun s => ⟪z, u s⟫)
        (-1 * ⟪K (r.J n z), K (r.J n (u t))⟫ -
          T (r.J n (u t)) (r.J n (u t)) (r.J n z)) t)
    {φ : ℝ → Y} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ioo a b) :
    (∫ t, ⟪M (L (deriv φ t)), M (r.J n (u t))⟫ +
      (-1 * ⟪K (L (φ t)), K (r.J n (u t))⟫ -
        T (r.J n (u t)) (r.J n (u t)) (graphTest M r n (L (φ t)))) ∂timeMeasure a b) = 0 := by
  have hd : ContDiff ℝ ∞ (L ∘ φ) := L.contDiff.comp hφ
  have hs' : tsupport (L ∘ φ) ⊆ Ioo a b := by
    refine Subset.trans (closure_mono ?_) hs
    intro t ht'
    exact fun he => ht' (by rw [Function.comp_apply,he,map_zero])
  have he (t) : deriv (L ∘ φ) t = L (deriv φ t) :=
    (L.hasFDerivAt.comp_hasDerivAt t (hφ.differentiable (by simp) t).hasDerivAt).deriv
  have h := graphTest_integral M r K hg hc hi hr T hab hu hdu ht hd hs'
  simp only [he,Function.comp_apply] at h
  exact h

end NavierStokes.Energy.Galerkin
