module

public import NavierStokes.Potential.MotionShift
public import NavierStokes.Spaces.HighRunge
public import NavierStokes.Strong.Joint
public import NavierStokes.Spaces.Whitney
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # Smooth dependence of the Neumann solution on time up to the wall

A time slice of an ambient smooth extension is a trace at zero of a
translated test. On a bounded time interval the translations fit into a
common compact set. The continuous spatial derivative operators on this
test space therefore yield smooth L² paths at every order. -/

@[expose] public section

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Distributions BoundedContinuousFunction

noncomputable section

namespace NavierStokes.Domain

open Potential

variable {d : ℕ} (D : Domain d)

namespace High

local instance time_volume_finite : IsFiniteMeasure D.bulk := by
  constructor
  rw [bulk,Measure.restrict_apply_univ]
  exact (measure_mono subset_closure).trans_lt D.compact_closure.measure_lt_top

def timeTrace (K : Compacts (SpaceTime d)) : 𝓓_{K}(SpaceTime d, ℝ) →L[ℝ] D.Bulk ℝ :=
  BoundedContinuousFunction.toLp 2 D.bulk ℝ ∘L
    BoundedContinuousFunction.compContinuousCLM ℝ ℝ
      (⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩ : C(Point d,SpaceTime d)) ∘L
        ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ

theorem timeTrace_ae {K : Compacts (SpaceTime d)} (φ : 𝓓_{K}(SpaceTime d, ℝ)) :
    ⇑(timeTrace D K φ) =ᵐ[D.bulk] fun x => φ (0,x) :=
  BoundedContinuousFunction.coeFn_toLp 2 D.bulk ℝ
    (BoundedContinuousFunction.compContinuousCLM ℝ ℝ
      (⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩ : C(Point d,SpaceTime d))
        (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ φ))

variable [NeZero d]

def timeSolution (K : Compacts (SpaceTime d)) : 𝓓_{K}(SpaceTime d, ℝ) →L[ℝ] D.Bulk ℝ :=
  D.scalarEmbed ∘L D.neumann ∘L timeTrace D K

theorem timeSolution_all {K : Compacts (SpaceTime d)} (φ : 𝓓_{K}(SpaceTime d, ℝ)) :
    D.HasAllGrad (timeSolution D K φ) :=
  D.neumann_all (φ.contDiff.comp (contDiff_const.prodMk contDiff_id)) (timeTrace_ae D φ)

end High

variable [NeZero d] {f : ℝ → D.Bulk ℝ} {g : ℝ → Point d → ℝ} {a b : ℝ}

theorem neumann_time_tower
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (Icc a b ×ˢ closure D.carrier))
    (he : ∀ t ∈ Ioo a b, ⇑(f t) =ᵐ[D.bulk] g t) :
    ∃ G, Strong.Tower D (Ioo a b) G ∧ ∀ t ∈ Ioo a b, G t [] = (D.neumann (f t)).val.fst := by
  obtain ⟨u,hu,hc,heu⟩ := D.extend_cylinder hg
  let φ : 𝓓((⊤ : Opens (SpaceTime d)), ℝ) := ⟨u,hu,hc,subset_univ _⟩
  let v : SpaceTime d := (1,0)
  obtain ⟨K,hK⟩ := shift_line_compact (a := a) (b := b) φ v
  have := High.test_baire K
  obtain ⟨A,hA,hG⟩ := exists_towerCLM (High.timeSolution D K) (High.timeSolution_all D)
  refine ⟨fun t l => A l (Potential.shift K φ (t • v)),
    ⟨fun t _ => hG _,fun l => shift_line_smooth (A l) isOpen_Ioo hK⟩,?_⟩
  intro t ht
  have hi : High.timeTrace D K (Potential.shift K φ (t • v)) = f t := by
    apply Lp.ext
    refine (High.timeTrace_ae D _).trans (EventuallyEq.trans ?_ (he t ht).symm)
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [shift_coe (hK t ht).self_of_nhds]
    have hz : ((0,x) : SpaceTime d) + t • v = (t,x) := by simp [v]
    dsimp only
    rw [hz]
    exact (heu (show (t,x) ∈ Icc a b ×ˢ closure D.carrier from
      ⟨Ioo_subset_Icc_self ht,subset_closure hx⟩)).symm
  dsimp only
  rw [hA,High.timeSolution,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hi]
  rfl

theorem neumann_joint_interval
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (Icc a b ×ˢ closure D.carrier))
    (he : ∀ t ∈ Ioo a b, ⇑(f t) =ᵐ[D.bulk] g t) :
    ContDiffOn ℝ ∞ (fun p : SpaceTime d => D.highRep (D.neumann (f p.1)).val.fst p.2)
      (Ioo a b ×ˢ closure D.carrier) := by
  obtain ⟨G,hG,h0⟩ := D.neumann_time_tower hg he
  refine (hG.joint_smooth isOpen_Ioo []).congr fun p hp => ?_
  rw [Strong.joint,h0 p.1 hp.1]

theorem neumann_joint
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (univ ×ˢ closure D.carrier))
    (he : ∀ t, ⇑(f t) =ᵐ[D.bulk] g t) :
    ContDiffOn ℝ ∞ (fun p : SpaceTime d => D.highRep (D.neumann (f p.1)).val.fst p.2)
      (univ ×ˢ closure D.carrier) := by
  rintro ⟨t,x⟩ hx
  have ht : t ∈ Ioo (t-1) (t+1) := ⟨sub_lt_self _ one_pos,lt_add_one _⟩
  apply (D.neumann_joint_interval (a := t-1) (b := t+1)
    (hg.mono (prod_mono (subset_univ _) Subset.rfl)) (fun s _ => he s) (t,x)
      ⟨ht,hx.2⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht))] with p hp hs
  exact ⟨hs,hp.2⟩

end NavierStokes.Domain
