module

public import NavierStokes.Spaces.Domain
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Removing one point from a connected open set in dimension at least two
-/

@[expose] public section

open Set Metric TopologicalSpace

noncomputable section

namespace NavierStokes.Potential

variable {d : ℕ}

theorem connected_punctured_ball (hd : 1 < d) (x : Point d) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball x r \ {x}) := by
  have h : 1 < Module.rank ℝ (Point d) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa [Point] using hd)
  let e := OpenPartialHomeomorph.univBall x r
  have h₀ : e 0 = x := OpenPartialHomeomorph.univBall_apply_zero x r
  have he : e '' ({(0 : Point d)}ᶜ) = ball x r \ {x} := by
    have hs : ∀ y, y ∈ e.source := by simp [e]
    have ht : e.target = ball x r := OpenPartialHomeomorph.univBall_target x hr
    rw [← ht]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨e.map_source (hs z), fun h' => hz (e.injOn (hs z) (hs 0) (h'.trans h₀.symm))⟩
    · rintro ⟨hy,hy'⟩
      refine ⟨e.symm y,fun h' => hy' ?_, e.right_inv hy⟩
      exact (e.right_inv hy).symm.trans ((congrArg e h').trans h₀)
  rw [← he]
  exact (isConnected_compl_singleton_of_one_lt_rank h 0).image e
    (OpenPartialHomeomorph.continuous_univBall x r).continuousOn

private theorem fill_puncture {X : Type*} [TopologicalSpace X] [T1Space X]
    {G B S T : Set X} {x : X} (hc : IsPreconnected G)
    (ho : IsOpen B) (hx : x ∈ B) (hs : IsOpen S) (ht : IsOpen T)
    (h : G \ {x} ⊆ S ∪ T) (hS : ((G \ {x}) ∩ S).Nonempty)
    (hT : ((G \ {x}) ∩ T).Nonempty) (hB : B \ {x} ⊆ S) :
    ((G \ {x}) ∩ (S ∩ T)).Nonempty := by
  have sub : G ⊆ (S ∪ B) ∪ (T \ {x}) := by
    intro y hy
    by_cases he : y = x
    · exact Or.inl (Or.inr (he.symm ▸ hx))
    exact (h ⟨hy,he⟩).elim (fun hh => Or.inl (Or.inl hh)) (fun hh => Or.inr ⟨hh,he⟩)
  obtain ⟨z,⟨hz,_⟩,hz'⟩ := hS
  obtain ⟨w,⟨hw,hw₀⟩,hw'⟩ := hT
  obtain ⟨a,ha,ha',haT,han⟩ := hc _ _ (hs.union ho) (ht.sdiff isClosed_singleton) sub
    ⟨z,hz,Or.inl hz'⟩ ⟨w,hw,hw',hw₀⟩
  exact ⟨a,⟨ha,han⟩,ha'.elim id (fun h' => hB ⟨h',han⟩),haT⟩

theorem connected_puncture (hd : 1 < d) {G : Set (Point d)} (ho : IsOpen G)
    (hc : IsConnected G) {x : Point d} (hx : x ∈ G) : IsConnected (G \ {x}) := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho x hx
  have hB := connected_punctured_ball hd x hr
  have hsub : ball x r \ {x} ⊆ G \ {x} := sdiff_subset_sdiff_left hb
  refine ⟨hB.nonempty.mono hsub, ?_⟩
  intro S T hs ht h hS hT
  by_cases hbs : ball x r \ {x} ⊆ S
  · exact fill_puncture hc.isPreconnected isOpen_ball (mem_ball_self hr) hs ht h hS hT hbs
  by_cases hbt : ball x r \ {x} ⊆ T
  · rw [inter_comm S T]
    exact fill_puncture hc.isPreconnected isOpen_ball (mem_ball_self hr) ht hs
      (by rw [union_comm]; exact h) hT hS hbt
  obtain ⟨s,hsb,hsn⟩ := not_subset.mp hbs
  obtain ⟨t,htb,htn⟩ := not_subset.mp hbt
  obtain ⟨z,hz,hz'⟩ := hB.isPreconnected _ _ hs ht (hsub.trans h)
    ⟨t,htb,(h (hsub htb)).resolve_right htn⟩ ⟨s,hsb,(h (hsub hsb)).resolve_left hsn⟩
  exact ⟨z,hsub hz,hz'⟩

end NavierStokes.Potential
