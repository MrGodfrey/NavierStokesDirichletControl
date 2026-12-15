module

public import NavierStokes.Three.ExteriorBody
import Mathlib.Tactic.Ring

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress Stress.External Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}


open Linear Linear.Smoothing Stress.Smooth Stress.Line

namespace Exterior

variable [Fintype ι] (M : Exterior D Q ι) (T : D.TubeWidth)


omit [Fintype ι] in
theorem mean_jet (i : ι) (j : Fin 3) (k : ℕ) : ∃ H : ℝ, 0 ≤ H ∧
    ∀ δ ∈ Ioc (0:ℝ) 1, ∀ x, JetBound k (fun y => M.mean T δ i y j) x H := by
  let A := M.primary (i,false) + M.primary (i,true)
  let B := (M.mode i).force T (M.n i)
  have ha : ContDiff ℝ ∞ A := (M.primary_spec (i,false)).1.add (M.primary_spec (i,true)).1
  have hb : ContDiff ℝ ∞ B := ((M.mode i).force_spec T (M.n i)).1
  have hc : HasCompactSupport A := (M.primary_spec (i,false)).2.1.add (M.primary_spec (i,true)).2.1
  have hd : HasCompactSupport B := ((M.mode i).force_spec T (M.n i)).2.1
  obtain ⟨L,hL,hl⟩ := hc.exists_bound_iteratedFDeriv ha k
  obtain ⟨R,hR,hr⟩ := hd.exists_bound_iteratedFDeriv hb k
  let P : Point 3 →L[ℝ] ℝ := EuclideanSpace.proj j
  refine ⟨‖P‖ * (L+R),by positivity,?_⟩
  intro δ hδ x
  have he : JetBound k A x L := fun l h => hl l h x
  have hf : JetBound k B x R := fun l h => hr l h x
  have hg := (jet_scale hf hb hδ.1.le).mono (mul_le_of_le_one_left hR hδ.2)
  exact (he.add hg ha.contDiffAt (hb.const_smul δ).contDiffAt).map
    (ha.add (hb.const_smul δ)).contDiffAt P

theorem common_jet (k : ℕ) : ∃ H : ℝ, 0 ≤ H ∧
    ∀ δ ∈ Ioc (0:ℝ) 1, ∀ i j x, JetBound k (fun y => M.mean T δ i y j) x H := by
  choose L hL hl using fun ij : ι × Fin 3 => M.mean_jet T ij.1 ij.2 k
  refine ⟨∑ ij, L ij,Finset.sum_nonneg fun ij _ => hL ij,?_⟩
  intro δ hδ i j x
  exact (hl (i,j) δ hδ x).mono (Finset.single_le_sum (fun ij _ => hL ij) (Finset.mem_univ _))

theorem patch_jet (k : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ δ ∈ Ioc (0:ℝ) 1, ∀ {α : ι → Smooth ℝ},
      (∀ i t, JetBound k (α i).val t A) → ∀ {f : Body}, (∀ j, Full k (f j).val 1) →
      ∀ j, Full k (M.patch T δ α f j).val H := by
  obtain ⟨B,hB,hb⟩ := M.common_jet T k
  refine ⟨1 + Fintype.card ι * (2^k*(2^k*A*A)*B),by positivity,?_⟩
  intro δ hδ α hu f hf j
  apply Full.plus
  · exact (full_scale (hf j) (regular _) hδ.1.le).mono (by rw [mul_one];exact hδ.2)
  apply Full.total
  intro i
  let L := ContinuousLinearMap.fst ℝ ℝ (Point 3)
  let P := ContinuousLinearMap.snd ℝ ℝ (Point 3)
  let a : Proto := ⟨(α i).val ∘ L,(regular _).comp L.contDiff⟩
  let v := fun y => M.mean T δ i y j
  have hv : ContDiff ℝ ∞ v := contDiff_euclidean.mp (M.mean_spec T δ i).1 j
  let b : Proto := ⟨v ∘ P,hv.comp P.contDiff⟩
  have ha : Full k a.val A := pull_one (regular _) L
    (L.opNorm_le_bound zero_le_one fun x => by rw [one_mul];exact norm_fst_le _) (hu i)
  have hc : Full k b.val B := pull_one hv P
    (P.opNorm_le_bound zero_le_one fun x => by rw [one_mul];exact norm_snd_le _) (hb δ hδ i j)
  have he : Line.amplitude (α i) hv = (a*a)*b := by
    apply Smooth.ext
    intro z
    change (α i).val z.1 ^ 2 * v z.2 = (α i).val z.1 * (α i).val z.1 * v z.2
    rw [sq]
  rw [he]
  exact (ha.mul ha).mul hc

end Exterior

end NavierStokes.Three
