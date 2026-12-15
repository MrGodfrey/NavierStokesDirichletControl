module

public import NavierStokes.Potential.MotionPath
public import NavierStokes.Potential.WallFlow

/-!
# Return pulses

Compose an autonomous or nonautonomous flow with a smooth clock
that rises from zero to one, rests, and falls back to zero. This
retraces the entire trajectory without any endpoint gluing.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {B C : Set (Point d)}

theorem Generated.wall {U : ℝ → Point d → Point d} (h : D.Generated B U) :
    D.IsWallField U := ⟨h.smooth,fun t => (h.spatial t).tangent⟩

/-- A single motion and its reversal in a prescribed open time interval. -/
structure Pulse (D : Domain d) (B C O : Set (Point d)) (a b : ℝ) where
  U : ℝ → Point d → Point d
  X : ℝ → Point d → Point d
  generated : D.Generated B U
  flow : D.IsWallFlow U 0 X
  outside : ∀ t ∉ Ioo a b, U t = 0 ∧ EqOn (X t) id (closure D.carrier)
  l : ℝ
  r : ℝ
  nonempty : l < r
  inside : Icc l r ⊆ Ioo a b
  rest : ∀ t ∈ Icc l r, U t = 0 ∧ MapsTo (X t) (closure O) C

theorem pulse_of_flow {O : Set (Point d)} {U X : ℝ → Point d → Point d}
    (hU : D.Generated B U) (hX : D.IsWallFlow U 0 X) (hm : MapsTo (X 1) (closure O) C)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : Nonempty (D.Pulse B C O a b) := by
  obtain ⟨l,hl,hl'⟩ := exists_between hab
  obtain ⟨r,hr,hr'⟩ := exists_between hl'
  have hs : Icc l r ⊆ Ioo a b := fun _ ht => ⟨hl.trans_le ht.1,ht.2.trans_lt hr'⟩
  obtain ⟨θ,W,hθ,_,hsθ,_,hW,hsub,h₁⟩ := smooth_plateau isCompact_Icc isOpen_Ioo hs
  have h₀ (t) (ht : t ∉ Ioo a b) : θ t = 0 ∧ deriv θ t = 0 := by
    have hn : t ∉ tsupport θ := fun h => ht (hsθ h)
    exact ⟨image_eq_zero_of_notMem_tsupport hn,deriv_of_notMem_tsupport hn⟩
  have hd : ContDiff ℝ ∞ (deriv θ) :=
    (hθ.fderiv_right (by simp)).clm_apply (contDiff_const (c := (1 : ℝ)))
  refine ⟨⟨fun t => deriv θ t • U (θ t),fun t => X (θ t),hU.changeTime hd hθ,
    ⟨fun _ => hX.continuous _,?_,fun x hx _ => hX.stays x hx _,?_⟩,?_,l,r,hr,hs,?_⟩⟩
  · intro x hx
    rw [(h₀ 0 (fun h => ha.not_gt h.1)).1]
    exact hX.initial x hx
  · intro x hx t
    exact (hX.deriv x hx (θ t)).scomp t (hθ.differentiable (by simp) t).hasDerivAt
  · intro t ht
    rw [(h₀ t ht).1,(h₀ t ht).2,zero_smul]
    exact ⟨rfl,fun x hx => hX.initial x hx⟩
  · intro t ht
    have he : θ =ᶠ[𝓝 t] fun _ => 1 :=
      (eventually_mem_set.mpr (hW.mem_nhds (hsub ht))).mono h₁
    rw [he.deriv_eq,deriv_const,zero_smul,he.eq_of_nhds]
    exact ⟨rfl,hm⟩

theorem WallEvolution.point_transfer (h : D.WallEvolution)
    {x y : Point d} (hx : x ∈ D.carrier) (hy : y ∈ C) (ho : IsOpen C)
    (hxy : D.Reaches B x y) :
    ∃ O : Set (Point d), IsOpen O ∧ x ∈ O ∧ closure O ⊆ D.carrier ∧
      ∀ a b : ℝ, 0 ≤ a → a < b → Nonempty (D.Pulse B C O a b) := by
  obtain ⟨U,γ,hU,_,hg,hg',h₀,h₁⟩ := hxy 0 1 zero_lt_one
  obtain ⟨X,hX⟩ := h.exists_flow hU.wall 0
  have he : EqOn (fun t => X t x) γ (Icc 0 1) :=
    h.unique hU.wall (fun t _ => hX.stays x (subset_closure hx) t)
      (fun t _ => subset_closure (hg t)) (fun t _ => hX.deriv x (subset_closure hx) t)
      (fun t _ => hg' t) ((hX.initial x (subset_closure hx)).trans (h₀ 0 le_rfl).1.symm)
  have h1 : X 1 x ∈ C := by
    rwa [show X 1 x = y from (he (right_mem_Icc.mpr zero_le_one)).trans (h₁ 1 le_rfl).1]
  have hc : ContinuousAt (X 1) x := (hX.continuous 1).continuousAt
    (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (D.isOpen.mem_nhds hx) (hc.preimage_mem_nhds (ho.mem_nhds h1)))
  exact ⟨ball x r,isOpen_ball,mem_ball_self hr,
    closure_ball_subset_closedBall.trans (hs.trans inter_subset_left),
    fun _ _ ha hab => pulse_of_flow hU hX
      (fun _ hw => (hs (closure_ball_subset_closedBall hw)).2) ha hab⟩

end NavierStokes.Domain
