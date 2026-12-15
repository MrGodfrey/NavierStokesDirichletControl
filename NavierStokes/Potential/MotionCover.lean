module

public import NavierStokes.Potential.MotionFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite covering by disjoint return motions -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {B C K : Set (Point d)}

/-- The data of the return-flow lemma. The rest and transfer properties hold
on the closed time windows, hence also on their open interiors. -/
structure ReturnMotion (D : Domain d) (B C K : Set (Point d)) where
  U : ℝ → Point d → Point d
  X : ℝ → Point d → Point d
  generated : D.Generated B U
  support : tsupport U ⊆ Ioo 0 1
  flow : D.IsWallFlow U 0 X
  returns : EqOn (X 1) id (closure D.carrier)
  n : ℕ
  O : Fin n → Set (Point d)
  cover : K ⊆ ⋃ i, O i
  openSet : ∀ i, IsOpen (O i)
  inside : ∀ i, closure (O i) ⊆ D.carrier
  l : Fin n → ℝ
  r : Fin n → ℝ
  nonempty : ∀ i, l i < r i
  times : ∀ i, Icc (l i) (r i) ⊆ Ioo 0 1
  disjoint : Pairwise fun i j => Disjoint (Icc (l i) (r i)) (Icc (l j) (r j))
  rest : ∀ i, ∀ t ∈ Icc (l i) (r i), U t = 0 ∧ MapsTo (X t) (closure (O i)) C

theorem ReturnMotion.compact (M : D.ReturnMotion B C K) (i : Fin M.n) :
    IsCompact (closure (M.O i)) :=
  D.compact_closure.of_isClosed_subset isClosed_closure ((M.inside i).trans subset_closure)

theorem ReturnMotion.compact_time (M : D.ReturnMotion B C K) : HasCompactSupport M.U :=
  (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset (isClosed_tsupport _)
    (M.support.trans Ioo_subset_Icc_self)

theorem motion_slots (n : ℕ) :
    ∃ a b : Fin n → ℝ, (∀ i, 0 < a i) ∧ (∀ i, a i < b i) ∧ (∀ i, b i < 1) ∧
      Pairwise fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)) := by
  let a := fun i : Fin n => (i.val + 1 : ℝ) / (n + 2)
  let b := fun i : Fin n => (i.val + 2 : ℝ) / (n + 2)
  have hp : (0 : ℝ) < n + 2 := by positivity
  have hs (i j : Fin n) (h : i < j) : Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)) := by
    have he : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
    have hu : b i ≤ a j := div_le_div_of_nonneg_right (by linarith) hp.le
    exact disjoint_left.mpr fun _ hi hj => hj.1.not_ge (hi.2.le.trans hu)
  refine ⟨a,b,fun i => div_pos (by positivity) hp,
    fun i => (div_lt_div_iff_of_pos_right hp).mpr (by linarith),?_,?_⟩
  · intro i
    have he : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    exact (div_lt_one hp).mpr (by linarith)
  · intro i j hij
    exact (lt_or_gt_of_ne hij).elim (hs i j) (fun h => (hs j i h).symm)

theorem WallEvolution.returnMotion [NeZero d] (h : D.WallEvolution)
    (hd : 1 < d) (hB : D.IsInteriorControl B) (hC : D.IsInteriorControl C)
    (hK : IsCompact K) (hs : K ⊆ D.carrier) : Nonempty (D.ReturnMotion B C K) := by
  classical
  obtain ⟨y,hy⟩ := hC.1
  choose O ho hx hO hp using fun x : K => h.point_transfer (hs x.property) hy hC.2.1
    (reaches_all hd hB (hs x.property) (hC.2.2 hy))
  obtain ⟨s,hcov⟩ := hK.elim_finite_subcover O ho
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hx _⟩)
  let e := s.equivFin.symm
  let W := fun i => O (e i).val
  have hc : K ⊆ ⋃ i, W i := by
    intro z hz
    obtain ⟨x,hxs,hxO⟩ := mem_iUnion₂.mp (hcov hz)
    exact mem_iUnion.mpr ⟨e.symm ⟨x,hxs⟩,by simpa only [W,e.apply_symm_apply]⟩
  obtain ⟨a,b,ha,hab,hb,hsep⟩ := motion_slots s.card
  let P : ∀ i, D.Pulse B C (W i) (a i) (b i) := fun i =>
    Classical.choice (hp (e i).val (a i) (b i) (ha i).le (hab i))
  have ht (i) : Icc (P i).l (P i).r ⊆ Ioo 0 1 :=
    (P i).inside.trans (Ioo_subset_Ioo (ha i).le (hb i).le)
  exact ⟨⟨Pulse.sumU P,Pulse.sumX P,Pulse.sumU_generated P,Pulse.sumU_support P ha hb,
    Pulse.sum_flow P hsep,Pulse.sumX_off P (fun i h₁ => (hb i).not_gt h₁.2),
    s.card,W,hc,fun i => ho _,fun i => hO _,fun i => (P i).l,fun i => (P i).r,
    fun i => (P i).nonempty,ht,
    fun i j hij => (hsep hij).mono (P i).inside (P j).inside,
    Pulse.sum_rest P hsep (fun i => hO _)⟩⟩

end NavierStokes.Domain
