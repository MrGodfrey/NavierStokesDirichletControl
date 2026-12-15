module

public import NavierStokes.Stress.WallConstraint
public import NavierStokes.Potential.BoundaryCompletion
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp

/-!
# Planar Runge theorem with one actuator

The closure of the horizontal-source traces and constants in the wall jet
norm is exactly the hyperplane cut out by the vertical normal integral.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Distributions BoundedContinuousFunction

noncomputable section

namespace NavierStokes.Domain

open Potential

variable {d : ℕ} (D : Domain d) (B : Set (Point d))

def waveControls : Submodule ℝ 𝓓(D.region, ℝ) where
  carrier := {H | tsupport H ⊆ B}
  zero_mem' := by simp
  add_mem' := fun {H G} h g => (tsupport_add H G).trans (union_subset h g)
  smul_mem' := fun c H h => (tsupport_smul_subset_right (fun _ => c) H).trans h

variable [NeZero d]

def waveWall (v : Point d) (k : ℕ) : Submodule ℝ (D.WallJetSpace k) where
  carrier := {u | ∃ H : 𝓓(D.region, ℝ), tsupport H ⊆ B ∧ ∃ c : ℝ,
    D.wallTest k (D.waveSource v H) + D.wallJets k (fun _ => c) = u}
  zero_mem' := ⟨0,by simp,0,by rw [map_zero,map_zero,zero_add];exact D.wallJets_zero k⟩
  add_mem' := by
    rintro _ _ ⟨φ,hφ,c,rfl⟩ ⟨ψ,hψ,b,rfl⟩
    refine ⟨φ+ψ,(tsupport_add φ ψ).trans (union_subset hφ hψ),c+b,?_⟩
    rw [map_add,map_add,show D.wallJets k (fun _ => c+b) =
      D.wallJets k (fun _ => c) + D.wallJets k (fun _ => b) from
        wallJets_add contDiffOn_const contDiffOn_const k]
    abel
  smul_mem' := by
    rintro a _ ⟨φ,hφ,c,rfl⟩
    refine ⟨a • φ,(tsupport_smul_subset_right (fun _ => a) φ).trans hφ,a*c,?_⟩
    rw [map_smul,map_smul,smul_add,show D.wallJets k (fun _ => a*c) =
      a • D.wallJets k (fun _ => c) from wallJets_smul contDiffOn_const a k]

theorem normalConstraint_partial (k : ℕ) (v w : Point d) (φ : 𝓓(D.region, ℝ)) :
    D.normalConstraint k v (D.wallTest k (partialTest w φ)) =
      (Area.surfaceScale d : ℝ) * ⟪w,v⟫ * ∫ x, φ x := by
  have h := D.normalConstraint_wave k v w φ
  change D.normalConstraint k v (D.wallTest k (-(partialTest w φ))) = _ at h
  rwa [map_neg,map_neg,neg_mul,neg_mul,neg_inj] at h

theorem waveWall_le (v : Point d) (k : ℕ) :
    D.waveWall B v k ≤ D.wallCk k := by
  rintro _ ⟨H,_,c,rfl⟩
  rw [D.wallTest_apply]
  exact Submodule.add_mem _ (D.wallJets_mem (D.testPotential_smooth _).1 _)
    (D.wallJets_mem contDiffOn_const _)

variable (P : Domain 2) {Q : Set (Point 2)} {k : ℕ}

theorem planar_annihilator (hQ : P.IsInteriorControl Q)
    (ℓ : StrongDual ℝ (P.WallJetSpace k)) (hl : ∀ u ∈ P.waveWall Q (axis 0) k, ℓ u = 0) :
    ∃ b : ℝ, ∀ u ∈ P.wallCk k, ℓ u = b * P.normalConstraint k (axis 1) u := by
  have hc (c : ℝ) : ℓ (P.wallJets k (fun _ => c)) = 0 :=
    hl _ ⟨0,by simp,c,by rw [map_zero,map_zero,zero_add]⟩
  have hs (H : 𝓓(P.region, ℝ)) (hH : tsupport H ⊆ Q) :
      ℓ (P.wallTest k (P.waveSource (axis 0) H)) = 0 :=
    hl _ ⟨H,hH,0,by rw [show P.wallJets k (fun _ => 0) = 0 from P.wallJets_zero k,add_zero]⟩
  have h₀ := wave_orthogonal hQ ℓ hc (axis 0) hs
  let T : 𝓓'(P.region, ℝ) := ℓ.comp (P.wallTest k)
  obtain ⟨c,h₁⟩ := plane_transverse_constant T (P.wallTest_harmonic ℓ hc) h₀
  let b := c / (Area.surfaceScale 2 : ℝ)
  let L := ℓ - b • P.normalConstraint k (axis 1)
  have hz (a : ℝ) : L (P.wallJets k (fun _ => a)) = 0 := by
    simp [L,hc,P.normalConstraint_const]
  have hp (i : Fin 2) (H : 𝓓(P.region, ℝ)) :
      L (P.wallTest k (partialTest (axis i) H)) = 0 := by
    change ℓ _ - b * P.normalConstraint k (axis 1) _ = 0
    rw [P.normalConstraint_partial]
    fin_cases i
    · change ℓ (P.wallTest k (partialTest (axis 0) H)) - _ = 0
      rw [h₀]
      simp [axis,EuclideanSpace.inner_single_left,EuclideanSpace.single]
    · change T (partialTest (axis 1) H) - b * ((Area.surfaceScale 2 : ℝ) *
        ⟪axis 1,(axis 1 : Point 2)⟫ * ∫ x, H x) = 0
      have hσ := (NNReal.coe_pos.mpr (Area.surfaceScale_pos 2)).ne'
      rw [h₁]
      simp [axis,b]
      field_simp
      ring
  have hm (φ : 𝓓(P.region, ℝ)) (_ : tsupport φ ⊆ Q) (he : (∫ x, φ x) = 0) :
      L (P.wallTest k φ) = 0 :=
    distribution_zero_mean (L.comp (P.wallTest k)) hp φ he
  have hle : P.smoothWall k ≤ LinearMap.ker L.toLinearMap := by
    rintro _ ⟨g,hg,rfl⟩
    exact P.wall_annihilator L hz hQ hm hg
  have he : P.wallCk k ≤ LinearMap.ker L.toLinearMap :=
    closure_minimal hle L.isClosed_ker
  exact ⟨b,fun u hu => sub_eq_zero.mp (show L u = 0 from he hu)⟩

theorem planar_wall_closure (hQ : P.IsInteriorControl Q) (k : ℕ) :
    (P.waveWall Q (axis 0) k).topologicalClosure =
      P.wallCk k ⊓ (P.normalConstraint k (axis 1)).ker := by
  let S := P.waveWall Q (axis 0) k
  let L := P.normalConstraint k (axis 1)
  apply le_antisymm
  · refine le_inf (closure_minimal (P.waveWall_le Q _ _) (P.smoothWall k).isClosed_topologicalClosure)
      (closure_minimal ?_ L.isClosed_ker)
    rintro _ ⟨H,_,c,rfl⟩
    change P.normalConstraint k (axis 1) _ = 0
    rw [map_add,P.normalConstraint_const,P.normalConstraint_wave]
    simp [axis,EuclideanSpace.inner_single_left,EuclideanSpace.single]
  rintro u ⟨hu,hz⟩
  by_contra hn
  obtain ⟨ℓ,r,hl,hr⟩ := geometric_hahn_banach_point_closed S.convex.closure isClosed_closure hn
  have h (z : P.WallJetSpace k) (hz : z ∈ S) : ℓ z = 0 := by
    by_contra he
    have ht := hr ((r / ℓ z) • z) (subset_closure (S.smul_mem _ hz))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ he] at ht
    exact lt_irrefl _ ht
  obtain ⟨b,hb⟩ := P.planar_annihilator hQ ℓ h
  change P.normalConstraint k (axis 1) u = 0 at hz
  rw [hb u hu,hz,mul_zero] at hl
  exact lt_irrefl _ (hl.trans (by simpa using hr 0 (subset_closure S.zero_mem)))

theorem planar_wall_approx (hQ : P.IsInteriorControl Q) (k : ℕ)
    {g : Point 2 → ℝ} (hg : ContDiffOn ℝ ∞ g (closure P.carrier))
    (hz : (∫ x, g x * ⟪P.normal x,axis 1⟫ ∂P.surface) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : 𝓓(P.region, ℝ), tsupport H ⊆ Q ∧ ∃ c : ℝ,
      ‖P.wallJets k g - (P.wallTest k (P.waveSource (axis 0) H) +
        P.wallJets k (fun _ => c))‖ < ε := by
  have hu : P.wallJets k g ∈ (P.waveWall Q (axis 0) k).topologicalClosure := by
    rw [P.planar_wall_closure hQ]
    exact ⟨P.wallJets_mem hg _,(P.normalConstraint_apply _ _ hg).trans hz⟩
  obtain ⟨_,⟨H,hH,c,rfl⟩,he⟩ := Metric.mem_closure_iff.mp hu ε hε
  exact ⟨H,hH,c,by rwa [dist_eq_norm] at he⟩

end NavierStokes.Domain
