module

public import NavierStokes.Layers.InnerRepair

/-! # Solenoidal extension of the mean correction and the zero-flux last layer -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {D : Domain d} {ε : ℝ} {I J : Type} [Fintype I] [Fintype J]

structure TangentField (D : Domain d) (ε : ℝ) (a : Flow d) : Prop where
  smooth : ContDiff ℝ ∞ a.uncurry
  support : tsupport a ⊆ Ioo 0 ε
  tangent : ∀ t, ∀ x ∈ frontier D.carrier, ⟪D.normal x,a t x⟫ = 0

theorem TangentField.project_sum (D : Domain d) (a : I → Flow d) (r : I → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i).uncurry) (hs : ∀ i, tsupport (a i) ⊆ Ioo 0 ε) :
    TangentField D ε (∑ i, r i • projected D (a i)) := by
  constructor
  · have h := ContDiff.sum (s := Finset.univ) (f := fun i => (r i • projected D (a i)).uncurry)
      (fun i _ => (contDiff_const (c := r i)).smul (projected_smooth D (ha i)))
    rw [show Function.uncurry (∑ i, r i • projected D (a i)) =
      fun x => ∑ i, (r i • projected D (a i)).uncurry x by
        funext ⟨t,x⟩; simp only [Function.uncurry_apply_pair,Finset.sum_apply]]
    exact h
  · have h := finite_support (a := fun i => r i • projected D (a i))
      (ε := ε) fun i => (show tsupport (r i • projected D (a i)) ⊆ tsupport (projected D (a i))
        from closure_mono (fun t ht hz => ht (by rw [Pi.smul_apply,
          show projected D (a i) t = 0 from hz,smul_zero]))).trans
        ((projected_support D (a i)).trans (hs i))
    rw [show (∑ i, r i • projected D (a i)) = fun t => ∑ i, (r i • projected D (a i)) t by
      funext t; rw [Finset.sum_apply]]
    exact h
  · intro t x hx
    simp only [Finset.sum_apply,Pi.smul_apply,inner_sum,real_inner_smul_right,
      fun i => projected_tangent D (a i) t x hx,mul_zero,Finset.sum_const_zero]

theorem TangentField.neg_add {a b : Flow d} (ha : TangentField D ε a) (hb : TangentField D ε b) :
    TangentField D ε (-(a+b)) := by
  refine ⟨(ha.smooth.add hb.smooth).neg,?_,fun t x hx => ?_⟩
  · rw [tsupport_neg]
    exact (tsupport_add _ _).trans (union_subset ha.support hb.support)
  · simp only [Pi.neg_apply,Pi.add_apply,inner_neg_right,inner_add_right,ha.tangent _ _ hx,
      hb.tangent _ _ hx,add_zero,neg_zero]

theorem TangentField.lift (T : D.TubeWidth) {a : Flow d} (h : TangentField D ε a) :
    ∃ Z, TangentField D ε Z ∧ (∀ t x, Piola.div (Z t) x = 0) ∧
      ∀ t, EqOn (Z t) (a t) (frontier D.carrier) := by
  let Z := fun t => T.traceLift (a t)
  refine ⟨Z,⟨?_,?_,fun t x hx => ?_⟩,fun t => T.traceLift_div
    (flow_slice h.smooth t).contDiffOn (h.tangent t),fun t _ hx => T.traceLift_wall _ hx⟩
  · exact T.traceLift_family (b := a) (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      |>.comp_contDiffOn h.smooth.contDiffOn)
  · apply Subset.trans _ h.support
    apply closure_mono
    intro t ht hz
    apply ht
    rw [show Z t = T.traceLift (a t) from rfl,show a t = 0 from hz,T.traceLift_zero_field]
  · rw [show Z t = T.traceLift (a t) from rfl,T.traceLift_wall _ hx,h.tangent _ _ hx]

theorem Roster.free_mean (T : D.TubeWidth) (R : Roster d ε I) (b : FourierSum d J)
    (hb : b.Active ε) :
    ∃ Z, TangentField D ε Z ∧ (∀ t x, Piola.div (Z t) x = 0) ∧
      ∀ t θ, ∀ x ∈ frontier D.carrier,
        (R.driven D b hb).trace t θ x + wallProjection (D.normalExtension x) (b.eval t θ x) +
          Z t x = 0 := by
  have h : TangentField D ε (-(R.defect D b)) :=
    TangentField.neg_add (TangentField.project_sum D R.a _ R.smooth R.support)
      (TangentField.project_sum D b.F _ b.smooth hb)
  obtain ⟨Z,hZ,hz,he⟩ := h.lift T
  refine ⟨Z,hZ,hz,fun t θ x hx => ?_⟩
  rw [he t hx,R.driven_trace,Pi.neg_apply,Pi.neg_apply,sub_add_cancel,add_neg_cancel]

def lastLayer (D : Domain d) (b : FourierSum d I) (hb : b.Active ε) : Roster d ε I where
  a i := projected D (b.F i)
  f i := vent (b.g i)
  smooth i := projected_smooth D (b.smooth i)
  support i := (projected_support D _).trans (hb i)
  cell i := (b.trig i).vent_mem

omit [Fintype I] in
theorem lastLayer_tangent (D : Domain d) (b : FourierSum d I) (hb : b.Active ε) :
    (lastLayer D b hb).Tangent D := fun i => projected_tangent D (b.F i)

theorem lastLayer_wall (T : D.TubeWidth) (b : FourierSum d I) (hb : b.Active ε)
    (δ t : ℝ) {x : Point d} (hx : x ∈ frontier D.carrier) :
    (lastLayer D b hb).physical T δ t x =
      -wallProjection (D.normalExtension x) (b.run δ t x) := by
  rw [Roster.physical_wall _ T δ t hx]
  simp only [lastLayer,fun i => (b.trig i).vent_flux,zero_mul,zero_smul,Finset.sum_const_zero,
    smul_zero,add_zero,Roster.trace,Roster.sheet,fun i => (b.trig i).vent_wall,neg_smul,
    Finset.sum_neg_distrib,FourierSum.run,FourierSum.eval,map_sum,map_smul,wallProjection_apply,
    projected]

end NavierStokes.Layers
