module

public import NavierStokes.Stress.OscExpansion
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

open Layers

variable {ι : Type} [Fintype ι] {a b δ C κ : ℝ} {W : ι → Wave D (Ioo a b) Q j}
    {U : Field d} {n : ι → ℕ} {P : Projections W U}

variable (S : Response n P δ C κ)

theorem div_add {A B : Field d} (ha : Regular A) (hb : Regular B) (t : ℝ) (x : Point d) :
    Piola.div ((A+B) t) x = Piola.div (A t) x + Piola.div (B t) x := by
  rw [Piola.div,Pi.add_apply,fderiv_add ((ha.slice t).differentiable (by simp) x)
    ((hb.slice t).differentiable (by simp) x),map_add]
  rfl

theorem approx_div (hu : Regular U) {t : ℝ} (ht : t ∈ Icc a b)
    {x : Point d} (hx : x ∈ D.carrier) (hz : Piola.div (U t) x = 0) :
    Piola.div (approx S t) x = 0 := by
  rw [approx,div_add (outer_regular S hu) S.layer,outer,
    div_add (regular_add hu (signal_regular _ _ _)) (offset_regular S),
    div_add hu (signal_regular _ _ _),offset,div_add S.repair (fast_smooth _ _),
    hz,signal_div _ _ _ _ hx,S.divL t ht _ hx,S.divR t ht _ hx,fast_div _ _ _ _ hx]
  simp

theorem approx_wall {t : ℝ} (ht : t ∈ Icc a b) {x : Point d} (hx : x ∈ frontier D.carrier)
    (hz : U t x = 0) : approx S t x = 0 := by
  simp only [approx,outer,offset,Pi.add_apply,hz,zero_add,fast_eq,← add_assoc]
  exact S.wall t ht x hx

theorem approx_vanishes {t : ℝ} (ht : t ∈ Icc a b) (hw : ∀ i, (W i).A t = 0)
    (hc : ∀ l, (P l).V t = 0) {x : Point d} (hx : x ∈ closure D.carrier) :
    approx S t x = U t x := by
  obtain ⟨hl,hr⟩ := S.vanishes t ht hw hc x hx
  simp [approx,outer,offset,signal,mainWave,cosineSum,hw,fast_eq,FourierSum.eval,
    show ∀ l, (corrector n P).F l t = 0 from hc,hl,hr]

theorem approx_ends {t : ℝ} (ht : t ∈ Icc a b) (ho : t ∉ Ioo a b) :
    EqOn (approx S t) (U t) (closure D.carrier) := by
  intro x hx
  apply approx_vanishes S ht _ _ hx
  · intro i
    obtain ⟨K,_,hs,hz⟩ := (W i).compact_time
    exact hz t (fun hk => ho (hs hk))
  intro l
  obtain ⟨K,_,hs,hz⟩ := (P l).time
  exact hz t (fun hk => ho (hs hk))

theorem approx_time :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a b ∧
      ∀ t ∈ Icc a b, t ∉ K → EqOn (approx S t) (U t) (closure D.carrier) := by
  choose K hK hki hw using fun i => (W i).compact_time
  choose L hL hli hc using fun l => (P l).time
  refine ⟨(⋃ i, K i) ∪ (⋃ l, L l),(isCompact_iUnion hK).union (isCompact_iUnion hL),
    union_subset (iUnion_subset hki) (iUnion_subset hli),?_⟩
  intro t ht hz x hx
  exact approx_vanishes S ht
    (fun i => hw i t (fun h => hz (Or.inl (mem_iUnion.mpr ⟨i,h⟩))))
    (fun l => hc l t (fun h => hz (Or.inr (mem_iUnion.mpr ⟨l,h⟩)))) hx

def scalarBody (n : ι → ℕ) (W : ι → Wave D I Q j) (δ : ℝ)
    (f : Fin d → Smooth (SpaceTime d)) (pc : Smooth (SpaceTime d)) :=
  corrected f W pc j + injected n W δ

theorem scalarBody_inside {f : Fin d → Smooth (SpaceTime d)}
    (hf : ∀ i, Inside (I ×ˢ Q) (f i)) {pc : Smooth (SpaceTime d)}
    (hp : Inside (I ×ˢ Q) pc) (n : ι → ℕ) (W : ι → Wave D I Q j) (δ : ℝ) :
    Inside (I ×ˢ Q) (scalarBody n W δ f pc) :=
  (corrected_inside hf W hp j).add (injected_inside n W δ)

theorem body_eq (n : ι → ℕ) (W : ι → Wave D I Q j) (δ : ℝ)
    (f : Fin d → Smooth (SpaceTime d)) (pc : Smooth (SpaceTime d))
    (he : ∀ i, i ≠ j → corrected f W pc i = 0) (t : ℝ) (x : Point d) :
    body n W δ f pc t x = ev (t,x) (scalarBody n W δ f pc) • axis j := by
  rw [body,scalarBody,map_add,add_smul]
  congr 1
  ext i
  change ev (t,x) (corrected f W pc i) = _
  by_cases h : i = j
  · subst i; simp [axis,EuclideanSpace.single]
  simp [he i h,axis,EuclideanSpace.single,h]

end
end NavierStokes.Stress.Osc
