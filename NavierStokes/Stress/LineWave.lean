module

public import NavierStokes.Stress.LinePhysical
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Line

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Domain BoxVolume

variable {d : ℕ} {I : Set ℝ} {Q : Set (Point d)} {D : Domain d} {j : Fin d}

def Inside (U : Set (SpaceTime d)) (f : Smooth (SpaceTime d)) :=
  HasCompactSupport f.val ∧ Supported U f

/-- The amplitude and scalar potential extend smoothly to ambient space.
The mean pressure-corrected force is recorded as a smooth zero extension.
The differential identities are imposed on the physical fluid domain. -/
structure Wave (D : Domain d) (I : Set ℝ) (Q : Set (Point d)) (j : Fin d) where
  A : ℝ → Point d → Point d
  φ : Smooth (SpaceTime d)
  H : Smooth (SpaceTime d)
  F : Fin d → Smooth (SpaceTime d)
  potential : Inside (I ×ˢ univ) φ
  input : Inside (I ×ˢ Q) H
  force : ∀ i, Inside (I ×ˢ Q) (F i)
  smooth : ContDiff ℝ ∞ (Function.uncurry A)
  field : ∀ t x, A t x = gradient (atTime φ t) x + atTime H t x • axis j
  div : ∀ t, ∀ x ∈ D.carrier, ∑ i, fderiv ℝ (fun y => A t y i) x (axis i) = 0
  tangent : ∀ t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,A t x⟫ = 0
  normalized : ∀ t, (∫ x, atTime φ t x ∂D.bulk) = 0
  mean : ∀ t, ∀ x ∈ D.carrier, ∀ i, ev (t,x) (F i) = Domain.meanForce (A t) x i

theorem Wave.compact_time (w : Wave D I Q j) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ I ∧ ∀ t ∉ K, w.A t = 0 := by
  let K := tsupport w.φ.val ∪ tsupport w.H.val
  refine ⟨Prod.fst '' K,(w.potential.1.union w.input.1).image continuous_fst,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact hz.elim (fun h => (w.potential.2 h).1) (fun h => (w.input.2 h).1)
  intro t ht
  have hφ : atTime w.φ t = 0 := funext fun x => image_eq_zero_of_notMem_tsupport
    (f := w.φ.val) (x := (t,x)) (fun h => ht ⟨(t,x),Or.inl h,rfl⟩)
  funext x
  have hH : atTime w.H t x = 0 := image_eq_zero_of_notMem_tsupport
    (f := w.H.val) (x := (t,x)) (fun h => ht ⟨(t,x),Or.inr h,rfl⟩)
  rw [w.field,hφ,hH];simp [gradient]

theorem Wave.spatial (w : Wave D I Q j) (t : ℝ) : D.IsPotential Q (w.A t) := by
  have h := w.smooth.comp ((contDiff_const (c := t)).prodMk (contDiff_id (E := Point d)))
  refine ⟨h.contDiffOn,w.div t,w.tangent t,atTime w.φ t,
    (atTime_smooth _ _).contDiffOn,?_⟩
  intro x hx
  have hz : atTime w.H t x = 0 := w.input.2.off (t,x) (fun he => hx.2 he.2)
  rw [w.field,hz,zero_smul,add_zero,gradientWithin,
    fderivWithin_eq_fderiv (D.uniqueDiffOn_closure _ hx.1)
      ((atTime_smooth _ _).differentiable (by simp) x)]
  rfl

theorem force_supported {K : Set (SpaceTime d)} {A : Fin d → Smooth (SpaceTime d)}
    (ha : ∀ i, Supported K (A i)) (i : Fin d) :
    Supported K (meanForce (spatialAxes d).d A i) := by
  have hh (j : Fin d) (b : Smooth (SpaceTime d)) : A j * b ∈ supportedFields K :=
    (tsupport_mul_subset_left (f := (A j).val) (g := b.val)).trans (ha j)
  have hn : Supported K (∑ j, A j ^ 2) := (supportedFields K).sum_mem fun j _ =>
    by rw [sq];exact hh j _
  exact (supportedFields K).sub_mem
    ((supportedFields K).smul_mem _ ((supportedFields K).sum_mem fun j _ => hh j _))
    ((supportedFields K).smul_mem _ (hn.d _ _))

def ofVertical {K : Set (SpaceTime d)} (hk : IsCompact K) (hs : K ⊆ I ×ˢ Q)
    (hq : Q ⊆ D.carrier) {u φ H : Smooth (SpaceTime d)} (hu : Supported K u)
    (h : Vertical D.carrier K j (potential (spatialAxes d).d j u) φ H) :
    Wave D I Q j where
  A := assemble (potential (spatialAxes d).d j u)
  φ := φ
  H := H
  F := meanForce (spatialAxes d).d (potential (spatialAxes d).d j u)
  potential := ⟨h.suppφ.compact hk,Set.Subset.trans h.suppφ
    (hs.trans (prod_mono (Subset.refl _) (subset_univ _)))⟩
  input := ⟨h.suppH.compact hk,Set.Subset.trans h.suppH hs⟩
  force i := by
    have he := force_supported ((spatialAxes d).supported_potential j hk.isClosed hu) i
    exact ⟨he.compact hk,Set.Subset.trans he hs⟩
  smooth := assemble_smooth _
  field t x := by
    ext i
    change ev (t,x) (potential (spatialAxes d).d j u i) = _
    rw [h.field i,map_add,PiLp.add_apply,atTime_grad,PiLp.smul_apply]
    by_cases he : i = j
    · subst i;simp [axis,atTime,EuclideanSpace.single]
    · simp [axis,he,EuclideanSpace.single]
  div t x _ := by
    have hd (i : Fin d) := atTime_deriv (potential (spatialAxes d).d j u i) t x i
    change ∑ i, fderiv ℝ (atTime (potential (spatialAxes d).d j u i) t) x (axis i) = 0
    simp_rw [hd]
    rw [← map_sum,potential_solenoidal _ _ (spatialAxes d).d_comm,map_zero]
  tangent t x hx := by
    have hz : assemble (potential (spatialAxes d).d j u) t x = 0 := by
      ext i
      exact ((spatialAxes d).supported_potential j hk.isClosed hu i).off (t,x)
        (fun he => hx.2 (D.isOpen.interior_eq.symm ▸ hq (hs he).2))
    rw [hz,inner_zero_right]
  normalized := h.mean
  mean t x _ i := (assemble_mean _ t x i).symm

end
end NavierStokes.Stress.Line
