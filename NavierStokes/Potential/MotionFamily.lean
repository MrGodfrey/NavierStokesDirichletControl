module

public import NavierStokes.Potential.MotionPulse

/-! # Superposition of finitely many disjoint return pulses -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain.Pulse

variable {d : ℕ} {D : Domain d} {B C : Set (Point d)} {ι : Type*} [Fintype ι]
  {O : ι → Set (Point d)} {a b : ι → ℝ}
  (P : ∀ i, D.Pulse B C (O i) (a i) (b i))

def sumU := ∑ i, (P i).U

def sumX (t : ℝ) (x : Point d) := x + ∑ i, ((P i).X t x - x)

theorem sumU_generated : D.Generated B (sumU P) :=
  Generated.sum _ _ fun i => (P i).generated

theorem sumU_off {t : ℝ} (ht : ∀ i, t ∉ Ioo (a i) (b i)) : sumU P t = 0 := by
  rw [sumU,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => ((P i).outside t (ht i)).1

theorem sumU_support (ha : ∀ i, 0 < a i) (hb : ∀ i, b i < 1) :
    tsupport (sumU P) ⊆ Ioo 0 1 := by
  have hs : tsupport (sumU P) ⊆ ⋃ i, Icc (a i) (b i) := by
    apply closure_minimal _ (isClosed_iUnion_of_finite (fun _ => isClosed_Icc))
    intro t ht
    by_contra hn
    exact ht (sumU_off P (fun i h => hn (mem_iUnion.mpr ⟨i,Ioo_subset_Icc_self h⟩)))
  exact hs.trans (iUnion_subset fun i _ ht => ⟨(ha i).trans_le ht.1,ht.2.trans_lt (hb i)⟩)

theorem sumX_off {t : ℝ} (ht : ∀ i, t ∉ Ioo (a i) (b i)) :
    EqOn (sumX P t) id (closure D.carrier) := by
  intro x hx
  rw [sumX,Finset.sum_eq_zero (fun i _ => sub_eq_zero.mpr (show (P i).X t x = x from ((P i).outside t (ht i)).2 hx))]
  exact add_zero _

variable (hsep : Pairwise fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))

include hsep

theorem sumU_active {t : ℝ} {i : ι} (ht : t ∈ Ioo (a i) (b i)) :
    sumU P t = (P i).U t := by
  rw [sumU,Finset.sum_apply,Finset.sum_eq_single i]
  · intro j _ hji
    exact ((P j).outside t (fun h => disjoint_left.mp (hsep hji) h ht)).1
  · simp

theorem sumX_active {t : ℝ} {i : ι} (ht : t ∈ Ioo (a i) (b i)) :
    EqOn (sumX P t) ((P i).X t) (closure D.carrier) := by
  intro x hx
  rw [sumX,Finset.sum_eq_single i,add_sub_cancel]
  · intro j _ hji
    exact sub_eq_zero.mpr (((P j).outside t
      (fun h => disjoint_left.mp (hsep hji) h ht)).2 hx)
  · simp

theorem sum_flow : D.IsWallFlow (sumU P) 0 (sumX P) := by
  constructor
  · intro t
    exact continuousOn_id.add (continuousOn_finsetSum _ fun i _ =>
      ((P i).flow.continuous t).sub continuousOn_id)
  · intro x hx
    simp [sumX,fun i => (P i).flow.initial x hx]
  · intro x hx t
    by_cases h : ∃ i, t ∈ Ioo (a i) (b i)
    · obtain ⟨i,hi⟩ := h
      rw [sumX_active P hsep hi hx]
      exact (P i).flow.stays x hx t
    · rwa [sumX_off P (not_exists.mp h) hx,id_eq]
  · intro x hx t
    have hd (i : ι) : HasDerivAt (fun s => (P i).X s x - x)
        ((P i).U t (sumX P t x)) t := by
      have he := ((P i).flow.deriv x hx t).sub_const x
      by_cases ht : t ∈ Ioo (a i) (b i)
      · rw [sumX_active P hsep ht hx]
        exact he
      · rw [((P i).outside t ht).1,Pi.zero_apply] at he ⊢
        exact he
    rw [sumU,Finset.sum_apply,Finset.sum_apply]
    exact (HasDerivAt.fun_sum (fun i _ => hd i)).const_add x

theorem sum_rest (hO : ∀ i, closure (O i) ⊆ D.carrier)
    (i : ι) (t : ℝ) (ht : t ∈ Icc (P i).l (P i).r) :
    sumU P t = 0 ∧ MapsTo (sumX P t) (closure (O i)) C := by
  have hi := (P i).inside ht
  rw [sumU_active P hsep hi]
  refine ⟨((P i).rest t ht).1,?_⟩
  intro x hx
  rw [sumX_active P hsep hi (subset_closure (hO i hx))]
  exact ((P i).rest t ht).2 hx

end NavierStokes.Domain.Pulse
