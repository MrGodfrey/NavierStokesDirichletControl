module

public import NavierStokes.Potential.WallGlobal

/-! Transport identities for the flow on the closed domain, wall and interior. -/

@[expose] public section

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {U X : ℝ → Point d → Point d} {a : ℝ}
    {x : Point d}

namespace IsWallField

variable (h : D.IsWallField U)

def evolve (h : D.IsWallField U) (a : ℝ) := (h.exists_flow a).choose

theorem flow (a : ℝ) : D.IsWallFlow U a (h.evolve a) := (h.exists_flow a).choose_spec

theorem trajectory_eq (h : D.IsWallField U) {γ δ : ℝ → Point d}
    (hγ : ∀ t, HasDerivAt γ (U t (γ t)) t ∧ γ t ∈ closure D.carrier)
    (hδ : ∀ t, HasDerivAt δ (U t (δ t)) t ∧ δ t ∈ closure D.carrier)
    (ha : γ a = δ a) (t : ℝ) : γ t = δ t := by
  obtain ⟨_,he⟩ := h.trajectory_bound a t
  simpa [ha] using he γ δ hγ hδ

theorem compose (a b t : ℝ) (hx : x ∈ closure D.carrier) :
    h.evolve b t (h.evolve a b x) = h.evolve a t x := by
  have hy := (h.flow a).stays x hx b
  exact h.trajectory_eq (γ := fun s => h.evolve b s (h.evolve a b x))
    (δ := fun s => h.evolve a s x) (a := b)
    (fun s => ⟨(h.flow b).deriv _ hy s,(h.flow b).stays _ hy s⟩)
    (fun s => ⟨(h.flow a).deriv _ hx s,(h.flow a).stays _ hx s⟩) ((h.flow b).initial _ hy) t

theorem undo (a t : ℝ) (hx : x ∈ closure D.carrier) :
    h.evolve t a (h.evolve a t x) = x :=
  (h.compose a t a hx).trans ((h.flow a).initial x hx)

theorem wall (a t : ℝ) (hx : x ∈ frontier D.carrier) :
    h.evolve a t x ∈ frontier D.carrier := by
  obtain ⟨γ,h0,hγ⟩ := h.global a (Or.inr rfl) hx
  have hy := frontier_subset_closure hx
  have he := h.trajectory_eq (γ := fun s => h.evolve a s x) (δ := γ)
    (fun s => ⟨(h.flow a).deriv _ hy s,(h.flow a).stays _ hy s⟩)
    (fun s => ⟨(hγ s).1,frontier_subset_closure (hγ s).2⟩)
    (((h.flow a).initial x hy).trans h0.symm) t
  exact he.symm ▸ (hγ t).2

theorem interior (a t : ℝ) (hx : x ∈ D.carrier) : h.evolve a t x ∈ D.carrier := by
  by_contra hn
  have hw : h.evolve a t x ∈ frontier D.carrier :=
    ⟨(h.flow a).stays x (subset_closure hx) t,fun h => hn (interior_subset h)⟩
  have hz := h.wall t a hw
  rw [h.undo a t (subset_closure hx)] at hz
  exact hz.2 (D.isOpen.interior_eq.symm ▸ hx)

theorem bijection (a t : ℝ) {S : Set (Point d)} (hs : D.WallSet S ∨ S = D.carrier) :
    BijOn (h.evolve a t) S S := by
  have hc : S ⊆ closure D.carrier := hs.elim WallSet.subset (fun he => he.symm ▸ subset_closure)
  have hm (b s) : MapsTo (h.evolve b s) S S := by
    rcases hs with (rfl|rfl)|rfl
    · exact fun y hy => (h.flow b).stays y hy s
    · exact fun _ hy => h.wall b s hy
    · exact fun _ hy => h.interior b s hy
  refine ⟨hm a t,?_,fun y hy => ⟨_,hm t a hy,h.undo t a (hc hy)⟩⟩
  intro y hy z hz he
  rw [← h.undo a t (hc hy),he,h.undo a t (hc hz)]

end IsWallField

theorem IsWallFlow.eq_evolve (H : D.IsWallFlow U a X) (h : D.IsWallField U) (t : ℝ)
    (hx : x ∈ closure D.carrier) : X t x = h.evolve a t x :=
  h.trajectory_eq (γ := fun s => X s x) (δ := fun s => h.evolve a s x)
    (fun s => ⟨H.deriv _ hx s,H.stays _ hx s⟩)
    (fun s => ⟨(h.flow a).deriv _ hx s,(h.flow a).stays _ hx s⟩)
    ((H.initial _ hx).trans ((h.flow a).initial _ hx).symm) t

theorem IsWallFlow.wall (H : D.IsWallFlow U a X) (h : D.IsWallField U) (t : ℝ)
    (hx : x ∈ frontier D.carrier) : X t x ∈ frontier D.carrier := by
  rw [H.eq_evolve h t (frontier_subset_closure hx)]
  exact h.wall a t hx

theorem IsWallFlow.interior (H : D.IsWallFlow U a X) (h : D.IsWallField U) (t : ℝ)
    (hx : x ∈ D.carrier) : X t x ∈ D.carrier := by
  rw [H.eq_evolve h t (subset_closure hx)]
  exact h.interior a t hx

end NavierStokes.Domain
