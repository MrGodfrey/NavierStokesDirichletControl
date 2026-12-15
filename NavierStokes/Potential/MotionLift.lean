module

public import NavierStokes.Potential.MotionWallBound

/-! # Solenoidal trace correction of the reference motion -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {B C K : Set (Point d)} {M : D.ReturnMotion B C K}
  {w₀ w : Point d → Point d} {x : Point d}

theorem TubeWidth.traceLift_zero_field (T : D.TubeWidth) :
    T.traceLift 0 = 0 := by
  funext y
  rw [T.traceLift_eval]
  simp [wallDiff]

theorem SmoothSolenoidal.of_piola (h : ContDiffOn ℝ ∞ w (closure D.carrier))
    (hd : ∀ x ∈ D.carrier, Piola.div w x = 0) : D.SmoothSolenoidal w := by
  refine ⟨h,fun x hx => ?_⟩
  have he := hd x hx
  rw [Piola.div,Piola.tr_eq_sum] at he
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  rw [axis_component_deriv (closure_diff_at h hx)]
  simp [axis,EuclideanSpace.inner_single_right]

namespace ReturnMotion.Material

variable [NeZero d] (P : M.Material w₀ w) {φ : ℝ → Point d → ℝ}
  {ε κ : ℝ} (T : D.TubeWidth) (A : D.SlipFamily B (Ioo 0 ε) κ)

def correction (t : ℝ) := T.traceLift ((A.signal - P.reference ε) t)

def corrected (t : ℝ) := P.reference ε t + P.correction T A t

theorem reference_tangent (hK : K ⊆ D.carrier) (hz : EqOn w₀ 0 (frontier D.carrier))
    (ε t : ℝ) (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,P.reference ε t x⟫ = 0 := by
  rw [reference,Pi.add_apply,Pi.smul_apply,inner_add_right,real_inner_smul_right,
    (M.generated.spatial _).tangent x hx,mul_zero,zero_add,P.v_eq _ (frontier_subset_closure hx),
    inner_sub_right,P.field_wall hK hz _ hx,Pi.zero_apply,inner_zero_right,real_inner_comm,
    inner_gradientWithin_left,P.q_normal _ hx,sub_zero]

theorem correction_input : D.WallFamily (A.signal - P.reference ε) :=
  A.wallFamily.sub (P.components_smooth ε)

theorem correction_smooth : ContDiff ℝ ∞ (Function.uncurry (P.correction T A)) :=
  T.traceLift_family (P.correction_input A)

theorem corrected_smooth :
    ContDiffOn ℝ ∞ (Function.uncurry (P.corrected T A)) (univ ×ˢ closure D.carrier) :=
  (P.reference_smooth ε).add (P.correction_smooth T A).contDiffOn

theorem corrected_solenoidal (hK : K ⊆ D.carrier) (hz : EqOn w₀ 0 (frontier D.carrier))
    (t : ℝ) : D.SmoothSolenoidal (P.corrected T A t) := by
  apply (P.reference_solenoidal hK hz ε t).add
  have hi := (P.correction_input A).spatial t
  refine SmoothSolenoidal.of_piola (T.traceLift_smooth hi).contDiffOn
    (fun y _ => T.traceLift_div hi ?_ y)
  intro z h
  rw [Pi.sub_apply,Pi.sub_apply,inner_sub_right,A.signal_tangent t h,
    P.reference_tangent hK hz ε t h,sub_zero]

theorem corrected_wall (t : ℝ) (hx : x ∈ frontier D.carrier) :
    P.corrected T A t x = A.signal t x := by
  rw [corrected,Pi.add_apply,correction,T.traceLift_wall _ hx,Pi.sub_apply,Pi.sub_apply,
    add_sub_cancel]

theorem correction_support (hφ : D.TimePotential B M.U φ) (hp : tsupport φ ⊆ Ioo 0 1)
    (hb : D.IsInteriorControl B) (hK : K ⊆ D.carrier) (hz : EqOn w₀ 0 (frontier D.carrier))
    (h₀ : D.SmoothSolenoidal w₀) (h : D.SmoothSolenoidal w) (hε : 0 < ε) :
    tsupport (P.correction T A) ⊆ Ioo 0 ε := by
  have hq := P.surfacePotential_support hp h₀ h hε
  refine Subset.trans ?_ (union_subset A.signal_support hq)
  refine closure_minimal ?_ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro t ht
  by_contra hn
  have ha : A.signal t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h' => hn (.inl h'))
  have hf : P.surfacePotential φ ε t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h' => hn (.inr h'))
  apply ht
  refine (T.traceLift_congr ((P.correction_input A).spatial t) contDiffOn_const ?_).trans
    T.traceLift_zero_field
  intro x hx
  have hr : P.reference ε t x = 0 := by
    apply PiLp.ext
    intro i
    change P.components ε i t x = _
    rw [P.reference_wall hφ hp hb hK hz _ _ hx]
    simp [surfaceGrad,tangential,hf,wallDiff]
  simp [ha,hr]

theorem correction_bound (k : ℕ) (T : D.TubeWidth) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (ε κ : ℝ) (A : D.SlipFamily B (Ioo 0 ε) κ),
      D.WallClose (Icc 0 ε) (k+1) (k+1) (ε^2) A.mean (P.components ε) →
      ∀ t ∈ Icc 0 ε, SpaceTimeBound k (P.correction T A) t (L * ε^2) := by
  obtain ⟨L,hL,H⟩ := T.traceLift_estimate k
  refine ⟨L,hL,fun ε _ A hc t ht => H _ (P.correction_input A) t _ (sq_nonneg _) ?_⟩
  exact WallClose.timeBound A.wallFamily (P.components_smooth ε) hc ht

end ReturnMotion.Material

end NavierStokes.Domain
