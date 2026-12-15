module

public import NavierStokes.Potential.BoundaryAnnihilator
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Boundary Runge approximation

We use the completion of the smooth ambient traces in the joint supremum
norm on all tangential words of length at most k. The empty word records
the value. A single source and a single additive constant achieve the
specified tolerance simultaneously at every point and in every word.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff Distributions

noncomputable section

namespace NavierStokes.Domain

open Potential

variable {d : ℕ} (D : Domain d)

def smoothWall (k : ℕ) : Submodule ℝ (D.WallJetSpace k) where
  carrier := {u | ∃ f : Point d → ℝ, ContDiff ℝ ∞ f ∧ D.wallJets k f = u}
  zero_mem' := ⟨0,contDiff_const,D.wallJets_zero k⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,hf.add hg,wallJets_add hf.contDiffOn hg.contDiffOn k⟩
  smul_mem' := by
    rintro a _ ⟨f,hf,rfl⟩
    exact ⟨a • f,hf.const_smul a,wallJets_smul hf.contDiffOn a k⟩

def wallCk (k : ℕ) : Submodule ℝ (D.WallJetSpace k) := (D.smoothWall k).topologicalClosure

variable [NeZero d]

def controlledWall (B : Set (Point d)) (k : ℕ) : Submodule ℝ (D.WallJetSpace k) where
  carrier := {u | ∃ φ ∈ sourceSpace D.region B, ∃ c : ℝ,
    D.wallTest k φ + D.wallJets k (fun _ => c) = u}
  zero_mem' := ⟨0,Submodule.zero_mem _,0,by rw [map_zero,zero_add];exact D.wallJets_zero k⟩
  add_mem' := by
    rintro _ _ ⟨φ,hφ,c,rfl⟩ ⟨ψ,hψ,b,rfl⟩
    refine ⟨φ+ψ,Submodule.add_mem _ hφ hψ,c+b,?_⟩
    rw [map_add,show D.wallJets k (fun _ => c+b) =
      D.wallJets k (fun _ => c) + D.wallJets k (fun _ => b) from
        wallJets_add contDiffOn_const contDiffOn_const k]
    abel
  smul_mem' := by
    rintro a _ ⟨φ,hφ,c,rfl⟩
    refine ⟨a • φ,Submodule.smul_mem _ a hφ,a*c,?_⟩
    rw [map_smul,smul_add,show D.wallJets k (fun _ => a*c) =
      a • D.wallJets k (fun _ => c) from wallJets_smul contDiffOn_const a k]

variable {B : Set (Point d)}

theorem wallCk_le_controlled (hB : D.IsInteriorControl B) (k : ℕ) :
    D.wallCk k ≤ (D.controlledWall B k).topologicalClosure := by
  let S := D.controlledWall B k
  suffices he : D.smoothWall k ≤ S.topologicalClosure from
    closure_minimal he S.isClosed_topologicalClosure
  rintro _ ⟨g,hg,rfl⟩
  by_contra hn
  obtain ⟨ℓ,r,hl,hr⟩ := geometric_hahn_banach_point_closed S.convex.closure isClosed_closure hn
  have hz (u : D.WallJetSpace k) (hu : u ∈ S) : ℓ u = 0 := by
    by_contra h
    have ht := hr ((r / ℓ u) • u) (subset_closure (S.smul_mem _ hu))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h] at ht
    exact lt_irrefl _ ht
  have hc (c : ℝ) : ℓ (D.wallJets k (fun _ => c)) = 0 :=
    hz _ ⟨0,Submodule.zero_mem _,c,by rw [map_zero,zero_add]⟩
  have hs (φ : 𝓓(D.region, ℝ)) (hp : tsupport φ ⊆ B) (hm : (∫ x, φ x) = 0) :
      ℓ (D.wallTest k φ) = 0 :=
    hz _ ⟨φ,(mem_sourceSpace _).mpr ⟨hp,hm⟩,0,by
      rw [show D.wallJets k (fun _ => 0) = 0 from D.wallJets_zero k,add_zero]⟩
  rw [D.wall_annihilator ℓ hc hB hs hg] at hl
  exact lt_irrefl _ (hl.trans (by simpa using hr 0 (subset_closure S.zero_mem)))

theorem runge_wall (hB : D.IsInteriorControl B) {k : ℕ} {u : D.WallJetSpace k}
    (hu : u ∈ D.wallCk k) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓(D.region, ℝ), tsupport φ ⊆ B ∧ (∫ x, φ x) = 0 ∧ ∃ c : ℝ,
      ‖u - D.wallJets k (fun x => D.testPotential φ x + c)‖ < ε := by
  obtain ⟨_,⟨φ,hφ,c,rfl⟩,he⟩ := Metric.mem_closure_iff.mp
    (show u ∈ closure (D.controlledWall B k : Set _) from D.wallCk_le_controlled hB k hu) ε hε
  obtain ⟨hs,hm⟩ := (mem_sourceSpace φ).mp hφ
  refine ⟨φ,hs,hm,c,?_⟩
  rw [dist_eq_norm,D.wallTest_apply,← wallJets_add (D.testPotential_smooth φ).1
    (contDiffOn_const (c := c))] at he
  exact he

theorem runge_wall_smooth (hB : D.IsInteriorControl B) (k : ℕ) {g : Point d → ℝ}
    (hg : ContDiff ℝ ∞ g) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓(D.region, ℝ), tsupport φ ⊆ B ∧ (∫ x, φ x) = 0 ∧ ∃ c : ℝ,
      ∀ l : List (Fin d), l.length ≤ k → ∀ x ∈ frontier D.carrier,
        |D.wallWord l g x - D.wallWord l (fun y => D.testPotential φ y + c) x| < ε := by
  obtain ⟨φ,hφ,hm,c,he⟩ := D.runge_wall hB (k := k) (u := D.wallJets k g)
    (subset_closure (show D.wallJets k g ∈ D.smoothWall k from ⟨g,hg,rfl⟩)) hε
  refine ⟨φ,hφ,hm,c,fun l hl x hx => ?_⟩
  let i : High.Words d k := ⟨l,hl⟩
  let z : frontier D.carrier := ⟨x,hx⟩
  have hd := (BoundedContinuousFunction.norm_coe_le_norm _ z).trans_lt
    ((norm_le_pi_norm _ i).trans_lt he)
  simp only [Pi.sub_apply,sub_apply,wallJets_apply hg.contDiffOn,
    wallJets_apply ((D.testPotential_smooth φ).1.add (contDiffOn_const (c := c))),
    Real.norm_eq_abs] at hd
  exact hd

end NavierStokes.Domain
