module

public import NavierStokes.Stokes.PressureTrace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith

/-! # One-sided kernels translating a closed patch into the open domain -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology Pointwise

namespace NavierStokes.Domain.ZeroBoundary

variable {d : ℕ} {D : Domain d} {x : Point d}

def Patch (D : Domain d) (U : Set (Point d)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : Kernel d, tsupport k.weight ⊆ ball 0 δ ∧
    U ∩ (closure D.carrier + tsupport k.weight) ⊆ D.carrier

theorem exists_patch [NeZero d] (hx : x ∈ closure D.carrier) :
    ∃ U : Set (Point d), IsOpen U ∧ x ∈ U ∧ Patch D U := by
  obtain ⟨r,hr,H⟩ := inward_translation hx
  refine ⟨ball x (r/2), isOpen_ball,mem_ball_self (half_pos hr),?_⟩
  intro δ hδ
  let δ' := min δ (r/2)
  obtain ⟨c,hc,h⟩ := H δ' (lt_min hδ (half_pos hr))
  let K := closure D.carrier ∩ closedBall x r
  have hK : IsCompact K := D.compact_closure.inter_right isClosed_closedBall
  have hK' : IsCompact ((fun y => y-c) '' K) := hK.image (continuous_id.sub continuous_const)
  obtain ⟨ε,hε,hb⟩ := hK'.exists_cthickening_subset_open D.isOpen (image_subset_iff.mpr h)
  let a := min ε ((δ' - ‖c‖)/2)
  have ha : 0 < a := lt_min hε (half_pos (sub_pos.mpr hc))
  let b : ContDiffBump (-c) := ⟨a/2,a,half_pos ha,half_lt_self ha⟩
  have hn : tsupport (b.normed volume) ⊆ ball 0 δ' := by
    intro z hz
    rw [b.tsupport_normed_eq,mem_closedBall] at hz
    change dist z (-c) ≤ a at hz
    rw [mem_ball,dist_zero_right]
    linarith only [norm_le_norm_sub_add z (-c), norm_neg c, dist_eq_norm z (-c), hz, hc,
      min_le_right ε ((δ'-‖c‖)/2)]
  refine ⟨⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,
    b.nonneg_normed,b.integral_normed⟩,hn.trans (ball_subset_ball (min_le_left _ _)),?_⟩
  rintro _ ⟨hyz,y,hy,z,hz,rfl⟩
  have hz' := mem_ball.mp (hn hz)
  have hyK : y ∈ K := by
    refine ⟨hy,mem_closedBall.mpr ?_⟩
    have HH := dist_triangle y (y+z) x
    rw [dist_comm y (y+z),dist_self_add_left] at HH
    change y + z ∈ ball x (r/2) at hyz
    rw [dist_zero_right] at hz'
    linarith only [HH, mem_ball.mp hyz, hz', min_le_right δ (r/2)]
  change z ∈ tsupport (b.normed volume) at hz
  rw [b.tsupport_normed_eq,mem_closedBall] at hz
  apply hb
  have hm : y-c ∈ (fun w => w-c) '' K := ⟨y,hyK,rfl⟩
  refine mem_cthickening_of_dist_le (y+z) (y-c) ε _ hm ?_
  rw [sub_eq_add_neg,dist_add_left]
  exact hz.trans (min_le_left _ _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mollify_support (k : Kernel d) (u : D.Bulk E) :
    tsupport (k.mollify (D.zeroExtend u)) ⊆ closure D.carrier + tsupport k.weight := by
  apply closure_minimal _ (D.compact_closure.add k.compact).isClosed
  intro x hx
  by_contra h
  apply hx
  change (∫ y, k.weight (x-y) • D.zeroExtend u y) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [D.zeroExtend_ae u] with y hy
  rw [hy]
  by_cases hyD : y ∈ D.carrier
  · have hn : x-y ∉ tsupport k.weight :=
      fun ht => h ⟨y,subset_closure hyD,x-y,ht,add_sub_cancel _ _⟩
    rw [image_eq_zero_of_notMem_tsupport hn,zero_smul]
    rfl
  · rw [indicator_of_notMem hyD,smul_zero]
    rfl

end NavierStokes.Domain.ZeroBoundary
