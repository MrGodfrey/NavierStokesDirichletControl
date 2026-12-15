module

public import NavierStokes.Stress.OscVector
public import NavierStokes.Iteration.Regular
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Osc

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {Q : Set (Point d)} {j : Fin d}

open Strong BoxVolume Iteration

variable {a b η : ℝ} {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}

theorem inner_box (h : D.IsInteriorControl Q) :
    ∃ l r : Fin d → ℝ, (∀ i, l i < r i) ∧ D.IsInteriorControl (region l r) ∧ region l r ⊆ Q := by
  obtain ⟨⟨x,hx⟩,ho,hD⟩ := h
  have hc := PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ho.preimage hc).mem_nhds (show x.ofLp ∈ WithLp.toLp 2 ⁻¹' Q from hx))
  let l := fun i => x i - ε
  let r := fun i => x i + ε
  have hi : x ∈ region l r := fun i => ⟨sub_lt_self _ hε,lt_add_of_pos_right _ hε⟩
  have hs : region l r ⊆ Q := by
    intro z hz
    apply @he z.ofLp
    apply (dist_pi_le_iff hε.le).mpr
    intro i
    rw [Real.dist_eq, abs_le]
    change -ε ≤ z i - x i ∧ z i - x i ≤ ε
    obtain ⟨h₁,h₂⟩ : x i - ε < z i ∧ z i < x i + ε := hz i
    constructor <;> linarith
  exact ⟨l,r,fun i => (hi i).1.trans (hi i).2,⟨⟨x,hi⟩,open_region _ _,hs.trans hD⟩,hs⟩

theorem Reach.enlarge {Ω : Set (Point d)} {x y : D.VGraph} (h : Reach D N Q j a b x y η)
    (hs : Q ⊆ Ω) : Reach D N Ω j a b x y η := by
  obtain ⟨g,hg,hu⟩ := h
  exact ⟨g,⟨hg.1,Subset.trans hg.2 (prod_mono Subset.rfl hs)⟩,hu⟩

theorem entry_of_reach {hd : d = 2 ∨ d = 3} (hr : Realizes D hd N) (hab : a < b)
    (h : ∀ x y : D.VGraph, ∀ η : ℝ, 0 < η → Reach D N Q j a b x y η)
    {v : D.Path} {x : D.Velocity} (hx : x ∈ D.V) (hv : v b ∈ D.V) :
    InteriorEntry Q (axis j) x v a b := by
  obtain ⟨X,rfl⟩ := (D.range_VEmbed.symm ▸ hx : x ∈ range D.VEmbed)
  obtain ⟨Y,hY⟩ := (D.range_VEmbed.symm ▸ hv : v b ∈ range D.VEmbed)
  intro ε hε
  obtain ⟨g,hg,u,e,l,hu,he⟩ := h X Y ε hε
  refine ⟨g.val,D.VEmbed ∘ u,⟨regular g,hg⟩,hu.leray hr hab,?_⟩
  rw [Function.comp_apply,← hY,← map_sub,D.smallH1_iff_VNorm (D.VEmbed_mem _),D.VNorm_embed]
  exact ⟨D.VEmbed_mem _,he⟩


theorem planar_entry {P : Domain 2} {Ω : Set (Point 2)}
    {K : P.VGraph →L[ℝ] P.Velocity →L[ℝ] P.Velocity}
    (hn : Relative (V := P.VGraph) (H := P.Velocity) P.VEmbed K)
    (hr : Realizes P (Or.inl rfl) K) (ha : Advects P K)
    (hΩ : P.IsInteriorControl Ω) (h : ∀ Q, P.IsInteriorControl Q → P.ShortDrive K Q)
    (hs : ∀ t, t < b → LayerSolver P t b) (hab : a < b)
    {v : P.Path} {x : P.Velocity} (hx : x ∈ P.V) (hv : v b ∈ P.V) :
    InteriorEntry Ω (axis 0) x v a b := by
  obtain ⟨l,r,hl,hQ,hsub⟩ := inner_box hΩ
  exact entry_of_reach hr hab (fun X Y _ hη =>
    (planar_reach hn ha hl hQ (h _ hQ) hs hab X Y hη).enlarge hsub) hx hv

theorem planar_from_gain {P : Domain 2} {Ω : Set (Point 2)}
    {K : P.VGraph →L[ℝ] P.Velocity →L[ℝ] P.Velocity}
    (hn : Relative (V := P.VGraph) (H := P.Velocity) P.VEmbed K)
    (hr : Realizes P (Or.inl rfl) K) (ha : Advects P K)
    (hΩ : P.IsInteriorControl Ω) (h : ∀ Q, P.IsInteriorControl Q → P.ShortDrive K Q)
    (hs : ∀ s t, s < t → LayerSolver P s t) (gain : P.ScalarGain Ω (axis 0)) :
    P.InteriorFromV Ω (axis 0) := by
  apply gain.prepared (Or.inl rfl)
  intro a b c T _ hab hbc _ x hx v _ _ hw
  exact planar_entry hn hr ha hΩ h (fun s => hs s b) hab hx (hw.values b (left_mem_Icc.mpr hbc.le))

end
end NavierStokes.Stress.Osc
