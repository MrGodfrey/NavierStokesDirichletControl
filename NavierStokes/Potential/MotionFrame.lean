module

public import NavierStokes.Potential.MotionField

/-!
# Tracking curves by a local frame of potential fields

Near each point the fields taking the values of the coordinate vectors
give a basis. Inverting this basis along a curve determines smooth
time-dependent coefficients with exactly the prescribed velocity.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {B : Set (Point d)}

def potentialFrame (A : Fin d → Point d → Point d) (x : Point d) :
    Point d →L[ℝ] Point d :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ (Point d) (Point d) (EuclideanSpace.proj i) (A i x)

theorem potentialFrame_apply (A : Fin d → Point d → Point d) (x v : Point d) :
    potentialFrame A x v = ∑ i, v i • A i x := by
  rw [potentialFrame,sum_apply]
  rfl

theorem potentialFrame_invertible {A : Fin d → Point d → Point d} {x : Point d}
    (h : ∀ i, A i x = axis i) : (potentialFrame A x).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.refl ℝ (Point d),?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [potentialFrame_apply]
  apply PiLp.ext
  intro j
  change v j = EuclideanSpace.proj j (∑ i, v i • A i x)
  rw [map_sum]
  simp [h,axis,PiLp.single_apply]

theorem potentialFrame_smooth {A : Fin d → Point d → Point d} (h : ∀ i, D.IsPotential B (A i)) :
    ContDiffOn ℝ ∞ (potentialFrame A) D.carrier := by
  apply ContDiffOn.sum
  intro i _
  exact (ContinuousLinearMap.smulRightL ℝ (Point d) (Point d)
    (EuclideanSpace.proj i)).contDiff.comp_contDiffOn ((h i).smooth.mono subset_closure)

theorem potentialFrame_track {A : Fin d → Point d → Point d} (h : ∀ i, D.IsPotential B (A i))
    {γ : ℝ → Point d} (hγ : ContDiff ℝ ∞ γ) (hm : ∀ t, γ t ∈ D.carrier)
    (hi : ∀ t, (potentialFrame A (γ t)).IsInvertible) :
    ∃ U : ℝ → Point d → Point d, D.Generated B U ∧
      (∀ t, HasDerivAt γ (U t (γ t)) t) ∧ (∀ t, deriv γ t = 0 → U t = 0) := by
  let v := fun t => (potentialFrame A (γ t)).inverse (deriv γ t)
  have hd : ContDiff ℝ ∞ (deriv γ) :=
    (hγ.fderiv_right (by simp)).clm_apply (contDiff_const (c := (1 : ℝ)))
  have hv : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hf := (potentialFrame_smooth h).contDiffAt (D.isOpen.mem_nhds (hm t))
    exact ((hi t).contDiffAt_map_inverse.comp t (hf.comp t hγ.contDiffAt)).clm_apply
      hd.contDiffAt
  let W := fun (i : Fin d) (t : ℝ) => (v t i) • A i
  refine ⟨∑ i, W i,Generated.sum _ _ (fun i => ?_),?_,?_⟩
  · exact Generated.pulse ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv) (h i)
  · intro t
    have he := (hi t).self_apply_inverse (deriv γ t)
    rw [potentialFrame_apply] at he
    rw [Finset.sum_apply,Finset.sum_apply]
    change HasDerivAt γ (∑ i, v t i • A i (γ t)) t
    rw [show ∑ i, v t i • A i (γ t) = deriv γ t from he]
    exact (hγ.differentiable (by simp) t).hasDerivAt
  · intro t ht
    rw [Finset.sum_apply]
    have h0 : v t = 0 := by simp [v,ht]
    exact Finset.sum_eq_zero fun i _ => by simp [W,h0]

variable [NeZero d]

theorem exists_tracking_ball (hd : 1 < d) (hB : D.IsInteriorControl B)
    {x : Point d} (hx : x ∈ D.carrier) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ D.carrier ∧
      ∀ γ : ℝ → Point d, ContDiff ℝ ∞ γ → (∀ t, γ t ∈ ball x r) →
      ∃ U : ℝ → Point d → Point d, D.Generated B U ∧
        (∀ t, HasDerivAt γ (U t (γ t)) t) ∧ (∀ t, deriv γ t = 0 → U t = 0) := by
  choose A hA he using fun i => D.potential_field_at hd hB hx (axis i)
  have hc := (potentialFrame_smooth hA).continuousOn.continuousAt (D.isOpen.mem_nhds hx)
  have hi := hc.tendsto.eventually (potentialFrame_invertible he).eventually_nhds
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (D.isOpen.mem_nhds hx) hi)
  refine ⟨r,hr,hs.trans inter_subset_left,?_⟩
  intro γ hγ hm
  exact potentialFrame_track hA hγ (fun t => (hs (hm t)).1) (fun t => (hs (hm t)).2)

end NavierStokes.Domain
