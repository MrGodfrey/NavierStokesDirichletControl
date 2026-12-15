module

public import NavierStokes.Potential.WallExtension

/-! Consistency of finite-interval trajectories and global Lipschitz dependence. -/

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {U : ℝ → Point d → Point d}

theorem WallSet.subset {S : Set (Point d)} (h : D.WallSet S) : S ⊆ closure D.carrier := by
  rcases h with rfl|rfl
  · exact Subset.rfl
  · exact frontier_subset_closure

theorem IsWallField.global (h : D.IsWallField U) (a : ℝ)
    {S : Set (Point d)} (hs : D.WallSet S) {x : Point d} (hx : x ∈ S) :
    ∃ γ : ℝ → Point d, γ a = x ∧ ∀ t, HasDerivAt γ (U t (γ t)) t ∧ γ t ∈ S := by
  let l (t : ℝ) := min a t - 1
  let r (t : ℝ) := max a t + 1
  have ha t : a ∈ Ioo (l t) (r t) := by
    unfold l r
    constructor <;> linarith [min_le_left a t,le_max_left a t]
  have ht t : t ∈ Ioo (l t) (r t) := by
    unfold l r
    constructor <;> linarith [min_le_right a t,le_max_right a t]
  choose g hg hd using fun t => h.interval (ha t) hs hx
  let γ := fun t => g t t
  refine ⟨γ,hg a,fun t => ⟨?_,(hd t t (ht t)).2⟩⟩
  have he : γ =ᶠ[𝓝 t] g t := by
    filter_upwards [isOpen_Ioo.mem_nhds (ht t)] with s hst
    let A := max (l s) (l t)
    let B := min (r s) (r t)
    have hi : Ioo A B = Ioo (l s) (r s) ∩ Ioo (l t) (r t) := by
      ext u
      simp only [A,B,mem_Ioo,max_lt_iff,lt_min_iff,mem_inter_iff]
      tauto
    obtain ⟨K,hK⟩ := h.bounds A B
    have h₁ : a ∈ Ioo A B := hi.symm ▸ (show a ∈ Ioo (l s) (r s) ∩ Ioo (l t) (r t) from ⟨ha s,ha t⟩)
    have h₂ : s ∈ Ioo A B := hi.symm ▸ (show s ∈ Ioo (l s) (r s) ∩ Ioo (l t) (r t) from ⟨ht s,hst⟩)
    refine ODE_solution_unique_of_mem_Ioo (v := U) (s := fun _ => closure D.carrier)
      (f := g s) (g := g t) (K := K) (fun u hu => (hK u (Ioo_subset_Icc_self hu)).1)
      h₁ ?_ ?_ ((hg s).trans (hg t).symm) h₂
    · intro u hu
      obtain ⟨hdu,hsu⟩ := hd s u (show u ∈ Ioo (l s) (r s) ∩ Ioo (l t) (r t) from hi ▸ hu).1
      exact ⟨hdu,hs.subset hsu⟩
    · intro u hu
      obtain ⟨hdu,hsu⟩ := hd t u (show u ∈ Ioo (l s) (r s) ∩ Ioo (l t) (r t) from hi ▸ hu).2
      exact ⟨hdu,hs.subset hsu⟩
  exact (hd t t (ht t)).1.congr_of_eventuallyEq he

variable {a b : ℝ} {γ δ : ℝ → Point d} {K : ℝ≥0}

theorem trajectory_dist (hab : a ≤ b)
    (hk : ∀ t ∈ Icc a b, LipschitzOnWith K (U t) (closure D.carrier))
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (U t (γ t)) t ∧ γ t ∈ closure D.carrier)
    (hδ : ∀ t ∈ Icc a b, HasDerivAt δ (U t (δ t)) t ∧ δ t ∈ closure D.carrier) :
    dist (γ b) (δ b) ≤ Real.exp (K * (b - a)) * dist (γ a) (δ a) := by
  rw [mul_comm]
  exact dist_le_of_trajectories_ODE_of_mem (v := U) (s := fun _ => closure D.carrier)
    (fun t ht => hk t (Ico_subset_Icc_self ht))
    (fun t ht => (hγ t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hγ t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => (hγ t (Ico_subset_Icc_self ht)).2)
    (fun t ht => (hδ t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hδ t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => (hδ t (Ico_subset_Icc_self ht)).2) le_rfl b ⟨hab,le_rfl⟩

theorem IsWallField.unique (h : D.IsWallField U)
    (hγ : ∀ t ∈ Icc a b, γ t ∈ closure D.carrier)
    (hδ : ∀ t ∈ Icc a b, δ t ∈ closure D.carrier)
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (U t (γ t)) t)
    (he : ∀ t ∈ Icc a b, HasDerivAt δ (U t (δ t)) t)
    (h0 : γ a = δ a) : EqOn γ δ (Icc a b) := by
  obtain ⟨K,hK⟩ := h.bounds a b
  intro t ht
  have hi : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have H := trajectory_dist ht.1 (D := D) (U := U) (γ := γ) (δ := δ) (K := K)
    (fun s hs => (hK s (hi hs)).1)
    (fun s hs => ⟨hd _ (hi hs),hγ _ (hi hs)⟩) (fun s hs => ⟨he _ (hi hs),hδ _ (hi hs)⟩)
  simpa [h0] using H

theorem IsWallField.trajectory_bound (h : D.IsWallField U) (a b : ℝ) :
    ∃ C : ℝ≥0, ∀ γ δ : ℝ → Point d,
      (∀ t, HasDerivAt γ (U t (γ t)) t ∧ γ t ∈ closure D.carrier) →
      (∀ t, HasDerivAt δ (U t (δ t)) t ∧ δ t ∈ closure D.carrier) →
      dist (γ b) (δ b) ≤ C * dist (γ a) (δ a) := by
  rcases le_total a b with hab|hab
  · obtain ⟨K,hK⟩ := h.bounds a b
    refine ⟨⟨Real.exp (K * (b-a)),by positivity⟩,fun γ δ hγ hδ =>
      trajectory_dist (D := D) (γ := γ) (δ := δ) (U := U) hab (fun t ht => (hK t ht).1)
        (fun t _ => hγ t) (fun t _ => hδ t)⟩
  obtain ⟨K,hK⟩ := h.bounds b a
  let V := fun t x => -U (-t) x
  have hl t (ht : t ∈ Icc (-a) (-b)) : LipschitzOnWith K (V t) (closure D.carrier) := by
    have hm : -t ∈ Icc b a := by
      obtain ⟨h₁,h₂⟩ := ht
      constructor <;> linarith
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa [V] using (hK _ hm).1.dist_le_mul x hx y hy
  have hr (γ : ℝ → Point d) (hγ : ∀ t, HasDerivAt γ (U t (γ t)) t ∧ γ t ∈ closure D.carrier)
      (t : ℝ) : HasDerivAt (fun s => γ (-s)) (V t (γ (-t))) t ∧ γ (-t) ∈ closure D.carrier :=
    ⟨by simpa [V,Function.comp_def] using (hγ (-t)).1.scomp t (hasDerivAt_id' t).neg,
      (hγ (-t)).2⟩
  refine ⟨⟨Real.exp (K * (-b - -a)),by positivity⟩,fun γ δ hγ hδ => ?_⟩
  have hh := trajectory_dist (γ := fun t => γ (-t)) (δ := fun t => δ (-t))
    (neg_le_neg hab) hl (fun t _ => hr γ hγ t) (fun t _ => hr δ hδ t)
  rw [neg_neg,neg_neg] at hh
  exact hh

theorem IsWallField.exists_flow (h : D.IsWallField U) (a : ℝ) :
    ∃ X : ℝ → Point d → Point d, D.IsWallFlow U a X := by
  classical
  choose γ hγ hd using fun x : closure D.carrier => h.global a (Or.inl rfl) x.property
  let X := fun t x => if hx : x ∈ closure D.carrier then γ ⟨x,hx⟩ t else 0
  have he (x) (hx : x ∈ closure D.carrier) : (fun t => X t x) = γ ⟨x,hx⟩ := by
    funext t
    exact dite_eq_left hx
  have hs x (hx : x ∈ closure D.carrier) t :
      HasDerivAt (fun s => X s x) (U t (X t x)) t ∧ X t x ∈ closure D.carrier := by
    rw [he x hx,congrFun (he x hx) t]
    exact hd _ t
  have h0 (x) (hx : x ∈ closure D.carrier) : X a x = x :=
    (congrFun (he x hx) a).trans (hγ _)
  refine ⟨X,fun t => ?_,h0,fun x hx t => (hs x hx t).2,fun x hx t => (hs x hx t).1⟩
  obtain ⟨C,hC⟩ := h.trajectory_bound a t
  apply LipschitzOnWith.continuousOn (K := C)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [h0 x hx,h0 y hy] using hC (fun t => X t x) (fun t => X t y) (hs x hx) (hs y hy)

theorem wallEvolution (D : Domain d) : D.WallEvolution where
  exists_flow h := h.exists_flow
  unique h := h.unique

end NavierStokes.Domain
