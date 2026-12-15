module

public import NavierStokes.Observability.Defining
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Moving finitely many critical points into an observation region

The reachable set starts from the entire observation region. Every previously
placed point is already inside this open set, where no displacement is needed.
This lets connectedness of the original domain suffice for each induction step.
-/

@[expose] public section

open Set MeasureTheory Filter Metric
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

/-- A smooth injective change of variables with nonsingular derivative. Only
the direction of composition needed to pull back a scalar weight is retained. -/
structure Displacement (U : Set (Point d)) where
  φ : Point d → Point d
  smooth : ContDiff ℝ ∞ φ
  inj : Function.Injective φ
  deriv : ∀ x, Function.Surjective (fderiv ℝ φ x)
  fixes : ∀ x ∉ U, φ =ᶠ[𝓝 x] id

namespace Displacement

variable {U V : Set (Point d)}

def refl (U : Set (Point d)) : Displacement U where
  φ := id
  smooth := contDiff_id
  inj := Function.injective_id
  deriv _ := by rw [fderiv_id]; exact Function.surjective_id
  fixes _ _ := .rfl

def comp (F G : Displacement U) : Displacement U where
  φ := F.φ ∘ G.φ
  smooth := F.smooth.comp G.smooth
  inj := F.inj.comp G.inj
  deriv x := by
    rw [fderiv_comp x (F.smooth.differentiable (by simp) _)
      (G.smooth.differentiable (by simp) _)]
    exact (F.deriv _).comp (G.deriv _)
  fixes x hx := by
    filter_upwards [F.fixes x hx,G.fixes x hx] with y hy hy'
    rw [Function.comp_apply,hy']
    exact hy

def enlarge (F : Displacement U) (h : U ⊆ V) : Displacement V :=
  { F with fixes := fun x hx => F.fixes x fun hy => hx (h hy) }

theorem in_domain (F : Displacement U) : MapsTo F.φ U U := by
  intro x hx
  by_contra hn
  have he : F.φ (F.φ x) = F.φ x := (F.fixes _ hn).self_of_nhds
  exact hn ((F.inj he).symm ▸ hx)

private theorem shift_inj {f : Point d → Point d} {c : ℝ} (hc : c < 1)
    (h : ∀ x y, ‖f x - f y‖ ≤ c * ‖x-y‖) : Function.Injective (id + f) := by
  intro x y he
  change x + f x = y + f y at he
  have hr : f x - f y = y - x := by
    rw [sub_eq_sub_iff_add_eq_add,add_comm (f x)]
    exact he
  by_contra hn
  have hxy := h x y
  rw [hr,norm_sub_rev y x] at hxy
  exact (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr hn) hc).not_ge hxy

private theorem shift (f : Point d → Point d) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∉ U, f =ᶠ[𝓝 x] 0) {c : ℝ} (hc : c < 1)
    (h : ∀ x, ‖fderiv ℝ f x‖ ≤ c) :
    ∃ F : Displacement U, F.φ = id + f := by
  have hd := hf.differentiable (by simp)
  refine ⟨⟨id + f,contDiff_id.add hf,shift_inj hc ?_,?_,?_⟩,rfl⟩
  · exact fun x y => (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) (fun z _ => h z) (mem_univ y) (mem_univ x)
  · intro x
    apply LinearMap.surjective_of_injective (f := (fderiv ℝ (id + f) x).toLinearMap)
    rw [fderiv_add differentiableAt_id (hd x),fderiv_id]
    refine shift_inj (f := fderiv ℝ f x) hc (fun a b => ?_)
    rw [← map_sub]
    exact ((fderiv ℝ f x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))
  · intro x hx
    filter_upwards [hs x hx] with y hy
    rw [Pi.add_apply,hy,Pi.zero_apply,add_zero]

/-- Any two sufficiently close points near x may be matched in either order.
The size restriction on the shift comes only from the chosen plateau. -/
private theorem near (hU : IsOpen U) {x : Point d} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, (∃ F : Displacement U, F.φ x = y) ∧
      (∃ F : Displacement U, F.φ y = x) := by
  obtain ⟨χ,A,hs,hc,ht,_,ho,ha,hχ⟩ :=
    smooth_plateau isCompact_singleton hU (singleton_subset_iff.mpr hx)
  have hxA := ha (mem_singleton x)
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hs.continuous_fderiv (by simp))
  have hp : 0 < max 1 C := lt_max_of_lt_left one_pos
  have H (a b : Point d) (ha : a ∈ A) (hb : dist b a < 1 / max 1 C) :
      ∃ F : Displacement U, F.φ a = b := by
    let f := fun z => χ z • (b-a)
    have h0 (z) (hz : z ∉ U) : f =ᶠ[𝓝 z] 0 := by
      have hn : z ∉ tsupport χ := fun e => hz (ht e)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with w hw
      simp [f,image_eq_zero_of_notMem_tsupport hw]
    rw [dist_eq_norm,lt_div_iff₀ hp,mul_comm] at hb
    have hd (z) : ‖fderiv ℝ f z‖ ≤ max 1 C * ‖b-a‖ := by
      unfold f
      rw [fderiv_smul_const (hs.differentiable (by simp) z),
        ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right ((hC z).trans (le_max_right _ _)) (norm_nonneg _)
    obtain ⟨F,hF⟩ := shift f (hs.smul contDiff_const) h0 hb hd
    exact ⟨F,by rw [hF,Pi.add_apply,id_eq,show f a = b-a by simp [f,hχ a ha],add_sub_cancel]⟩
  filter_upwards [ho.mem_nhds hxA,ball_mem_nhds x (div_pos one_pos hp)] with y hy h
  exact ⟨H x y hxA h,H y x hy (by rw [dist_comm]; exact h)⟩

variable {ω₀ : Set (Point d)}

/-- Move a new preimage from somewhere in ω₀, keeping a prescribed finite
subset of ω₀ fixed. Reachability is locally constant off the fixed set and
holds on the whole observation region. -/
private theorem reach (hω₀ : D.IsInteriorControl ω₀) {A : Set (Point d)}
    (hA : A.Finite) (ha : A ⊆ ω₀) :
    ∀ y ∈ D.carrier, ∃ F : Displacement (D.carrier \ A), ∃ x ∈ ω₀, F.φ x = y := by
  let W := D.carrier \ A
  have hW : IsOpen W := D.isOpen.sdiff hA.isClosed
  let U := {y | ∃ F : Displacement W, ∃ x ∈ ω₀, F.φ x = y}
  have hw : ω₀ ⊆ U := fun y hy => ⟨refl W,y,hy,rfl⟩
  have hu : U ⊆ D.carrier := by
    rintro y ⟨F,x,hx,rfl⟩
    exact (F.enlarge sdiff_subset).in_domain (hω₀.2.2 hx)
  have ho : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    by_cases h : y ∈ A
    · exact mem_of_superset (hω₀.2.1.mem_nhds (ha h)) hw
    have hn := near hW (x := y) ⟨hu hy,h⟩
    obtain ⟨F,x,hx,he⟩ := hy
    filter_upwards [hn] with z hz
    obtain ⟨G,hG⟩ := hz.1
    exact ⟨G.comp F,x,hx,show G.φ (F.φ x) = z by rw [he,hG]⟩
  have hne : (D.carrier ∩ U).Nonempty :=
    hω₀.1.mono (subset_inter hω₀.2.2 hw)
  suffices D.carrier ⊆ U from fun _ hy => this hy
  apply D.connected.isPreconnected.subset_of_closure_inter_subset ho hne
  intro y hy
  by_cases h : y ∈ A
  · exact hw (ha h)
  have hn := near hW (x := y) ⟨hy.2,h⟩
  obtain ⟨z,hz,F,x,hx,he⟩ := mem_closure_iff_nhds.mp hy.1 _ hn
  obtain ⟨G,hG⟩ := hz.2
  exact ⟨G.comp F,x,hx,show G.φ (F.φ x) = y by rw [he,hG]⟩

/-- A single pullback sends all the unwanted points into the observation
region, in the sense that their preimage lies there. -/
theorem exists_preimage_subset (hω : D.IsInteriorControl ω₀) {S : Set (Point d)}
    (hS : S.Finite) : ∃ F : Displacement D.carrier, F.φ ⁻¹' S ∩ D.carrier ⊆ ω₀ := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨refl D.carrier,fun _ h => h.1.elim⟩
  | @insert a S _ hs ih =>
    obtain ⟨F,hF⟩ := ih
    let A := F.φ ⁻¹' S ∩ D.carrier
    have hA : A.Finite := (hs.preimage F.inj.injOn).inter_of_left _
    by_cases h : ∃ y ∈ D.carrier, F.φ y = a
    · obtain ⟨y,hy,he⟩ := h
      obtain ⟨G,x,hx,hG⟩ := reach hω hA hF y hy
      let H := G.enlarge (show D.carrier \ A ⊆ D.carrier from sdiff_subset)
      refine ⟨F.comp H,?_⟩
      intro z hz
      rcases (show F.φ (G.φ z) ∈ insert a S from hz.1) with ha|ha
      · have heq : z = x := G.inj ((F.inj (ha.trans he.symm)).trans hG.symm)
        exact heq.symm ▸ hx
      · have hm : G.φ z ∈ A := ⟨ha,H.in_domain hz.2⟩
        have heq : G.φ (G.φ z) = G.φ z :=
          (G.fixes _ (fun h => h.2 hm)).self_of_nhds
        exact G.inj heq ▸ hF hm
    refine ⟨F,fun z hz => ?_⟩
    rcases (show F.φ z ∈ insert a S from hz.1) with ha|ha
    · exact (h ⟨z,hz.2,ha⟩).elim
    exact hF ⟨ha,hz.2⟩

end Displacement

end NavierStokes.Domain
