module

public import NavierStokes.Three.ExteriorProjection
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress Stress.External Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}


theorem scalar_zero (D : Domain 3) : scalarMoment D 0 = 0 := by
  have he : D.carrier.indicator (Domain.meanForce (D.waveVelocity (axis 2) 0)) = 0 := by
    funext x
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => by simpa using (D.waveForce_compact (axis 2) 0).2.2 h
  apply ContinuousLinearMap.ext
  intro p
  change (∫ x, ⟪D.carrier.indicator (Domain.meanForce (D.waveVelocity (axis 2) 0)) x,
    field p x⟫ ∂D.bulk) = 0
  simp [he]

theorem pure_mode (P : AxisData D) (H : D.waveControls Q) :
    ∃ Z : Mode D Q, ∀ T : D.TubeWidth, ∀ n : ℕ,
      Z.leading.val + P.proj (Z.moment T n) = (leadingMoment D H.val).val := by
  obtain ⟨f,hf⟩ := waveRep_exists H.val
  have hz : WaveRep D 0 0 := by simpa using hf.scale 0
  let Z : Mode D Q := ⟨H.val,0,f,0,H.property,by simp,hf,hz⟩
  refine ⟨Z,fun T n => ?_⟩
  have hm : Z.moment T n P.p = 0 := firstForce_real T n hf P.tangent
  have hp : P.proj (Z.moment T n) = 0 := by
    ext q
    rw [P.proj_apply,hm,zero_mul]
    rfl
  change (leadingMoment D H.val).val + scalarMoment D 0 + P.proj (Z.moment T n) = _
  rw [hp,scalar_zero,add_zero,add_zero]

namespace AxisData

variable (P : AxisData D)

def column (T : D.TubeWidth) (n : ℕ) (Z : Mode D Q) : Moment :=
  Z.leading.val + P.proj (Z.moment T n)

theorem read_column (T : D.TubeWidth) (n : ℕ) (Z : Mode D Q) :
    P.column T n Z P.p = Z.moment T n P.p := by
  rw [column,add_apply,Z.leading.property _ P.tangent,P.proj_id,zero_add]

theorem signed_pair (hQ : D.IsInteriorControl Q) (n : Bool → ℕ) (hn : ∀ j, 0 < n j) :
    ∃ Z : Bool → Mode D Q, ∀ (T : D.TubeWidth) (w : Moment),
      ∃ a : Bool → ℝ, (∀ i, 0 ≤ a i) ∧
        w - (∑ i, a i • P.column T (n i) (Z i)) ∈ momentSpace D field := by
  rcases P.rate with h|h
  · obtain ⟨Z,_⟩ := pure_mode P (0 : D.waveControls Q)
    exact ⟨fun _ => Z,fun T w => ⟨0,fun _ => le_rfl,P.mem _ (by rw [h,map_zero])⟩⟩
  obtain ⟨A,B,hAB⟩ := torquewave hQ P.tangent h (hn false) (hn true)
  let Z := fun i : Bool => if i then B else A
  refine ⟨Z,fun T w => ?_⟩
  let a := fun i : Bool => if i then max (-w P.p) 0 else max (w P.p) 0
  refine ⟨a,fun i => by cases i <;> exact le_max_right _ _,P.mem _ ?_⟩
  simp only [Fintype.sum_bool,sub_apply,add_apply,smul_apply,P.read_column,smul_eq_mul,Z,a,
    Bool.false_eq_true,↓reduceIte,(hAB T).1,(hAB T).2]
  rcases le_total (w P.p) 0 with h'|h'
  · rw [max_eq_right h',max_eq_left (neg_nonneg.mpr h')];ring
  · rw [max_eq_left h',max_eq_right (neg_nonpos.mpr h')];ring

end AxisData

namespace Exterior

variable (M : Exterior D Q ι) (P : AxisData D)

def FullCone [Fintype ι] : Prop :=
  ∀ T : D.TubeWidth, ∀ w : Moment, ∃ a : ι → ℝ,
    (∀ i, 0 ≤ a i) ∧ synthesis (M.leftColumn T P) a = w

theorem choose_cone (P : AxisData D) (hQ : D.IsInteriorControl Q) :
    ∃ (ι : Type) (_ : Fintype ι) (M : Exterior D Q ι), M.FullCone P := by
  obtain ⟨s,hs⟩ := scalarcone D hQ
  let L := Bool ⊕ ↥s
  let n := fun i : L => (Fintype.equivFin L i).val + 1
  have hn : ∀ i, 0 < n i := fun _ => Nat.succ_pos _
  have hi : Function.Injective n := fun _ _ he =>
    (Fintype.equivFin L).injective (Fin.ext (Nat.succ.inj he))
  obtain ⟨A,hA⟩ := P.signed_pair hQ (fun i => n (.inl i)) (fun _ => hn _)
  choose Z hZ using fun i : ↥s => pure_mode P i.val
  let M : Exterior D Q L := ⟨n,hn,hi,Sum.elim A Z⟩
  refine ⟨L,inferInstance,M,?_⟩
  intro T w
  obtain ⟨a,ha,hw⟩ := hA T w
  obtain ⟨b,hb,he⟩ := hs.1 ⟨_,hw⟩
  refine ⟨Sum.elim a b,fun i => by cases i with
    | inl j => exact ha j
    | inr j => exact hb j,?_⟩
  rw [synthesis_apply,Fintype.sum_sum_type]
  have hz (i : ↥s) : M.leftColumn T P (.inr i) = (leadingMoment D i.val.val).val := hZ i T _
  simp only [Sum.elim_inl,Sum.elim_inr,hz]
  rw [synthesis_apply] at he
  have hh := congrArg Subtype.val he
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower] at hh
  change (∑ i : ↥s, b i • (leadingMoment D i.val.val).val) =
    w - (∑ i : Bool, a i • M.leftColumn T P (.inl i)) at hh
  rw [hh,add_sub_cancel]

end Exterior

end NavierStokes.Three
