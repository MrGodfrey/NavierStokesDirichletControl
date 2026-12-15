module

public import NavierStokes.Stress.RotationCurl
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Rotation

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff RealInnerProductSpace Distributions

open Domain Line

open External External.Rigid MeasureTheory BoxVolume

variable {D : Domain 3} {I K : Set ℝ} {Q : Set (Point 3)} {f : Fin 3 → Smooth (SpaceTime 3)}

open Osc

variable {p : Point 3} (P : UnitTorque D Q p)

def UnitTorque.correct (P : UnitTorque D Q p) (f : Fin 3 → Smooth (SpaceTime 3))
    (i : Fin 3) : Smooth (SpaceTime 3) :=
  ⟨fun z => ev z (f i) - moment D f z.1 p * P.P z.2 i,
    (regular (f i)).sub (((moment_smooth D f p).comp contDiff_fst).mul
      ((contDiff_euclidean.mp P.smooth i).comp contDiff_snd))⟩

theorem UnitTorque.correct_eq (f : Fin 3 → Smooth (SpaceTime 3)) (t : ℝ) (x : Point 3) :
    assemble (P.correct f) t x = assemble f t x - moment D f t p • P.P x := by
  ext i
  rfl

theorem UnitTorque.correct_zero (f : Fin 3 → Smooth (SpaceTime 3)) (t : ℝ) :
    moment D (P.correct f) t p = 0 := by
  have hp := moment_integrable D _ P.smooth.continuous.continuousOn p
  have hf := moment_integrable D _ (assemble_slice f t).continuous.continuousOn p
  rw [moment_apply]
  simp only [P.correct_eq,inner_sub_left,real_inner_smul_left]
  rw [integral_sub hf (hp.const_mul _),integral_const_mul,P.unit,mul_one]
  exact sub_self _

theorem UnitTorque.balanced (f : Fin 3 → Smooth (SpaceTime 3))
    (hg : ∀ q ∈ tangent D, ∃ a : ℝ, q = a • p) : Balanced D (P.correct f) := by
  intro t q hq
  obtain ⟨a,rfl⟩ := hg q hq
  rw [map_smul,P.correct_zero,smul_zero]

theorem UnitTorque.inside_correct (hf : ∀ i, Inside (I ×ˢ Q) (f i)) (i : Fin 3) :
    Inside (I ×ˢ Q) (P.correct f i) := by
  obtain ⟨B,hB,hs,hb⟩ := common_support (fun j => (hf j).1) (fun j => (hf j).2)
  let T := Prod.fst '' B
  let K := B ∪ (T ×ˢ tsupport P.P)
  have hc : IsCompact K := hB.union ((hB.image continuous_fst).prod P.compact)
  have ht : T ⊆ I := by rintro _ ⟨z,hz,rfl⟩;exact (hs hz).1
  have hK : K ⊆ I ×ˢ Q := union_subset hs (prod_mono ht P.inside)
  suffices he : Supported K (P.correct f i) from ⟨he.compact hc,Subset.trans he hK⟩
  apply supported_of_off hc.isClosed
  rintro ⟨t,x⟩ hn
  change ev (t,x) (f i) - moment D f t p * P.P x i = 0
  rw [(hb i).off (t,x) (fun hx => hn (Or.inl hx))]
  by_cases h : t ∈ T
  · have hz := image_eq_zero_of_notMem_tsupport (f := P.P) (x := x)
      (fun hx => hn (Or.inr ⟨h,hx⟩))
    simp [hz]
  have hz (y : Point 3) : assemble f t y = 0 := by
    ext j
    exact (hb j).off (t,y) (fun hy => h ⟨(t,y),hy,rfl⟩)
  simp [moment_apply,hz]

theorem moment_off (hf : ∀ i, Inside (I ×ˢ Q) (f i)) :
    ∃ B : Set ℝ, IsCompact B ∧ B ⊆ I ∧ ∀ t ∉ B, moment D f t p = 0 := by
  obtain ⟨K,hK,hs,hb⟩ := common_support (fun i => (hf i).1) (fun i => (hf i).2)
  refine ⟨Prod.fst '' K,hK.image continuous_fst,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hs hz).1
  intro t ht
  have hz (x : Point 3) : assemble f t x = 0 := by
    ext i
    exact (hb i).off (t,x) (fun hx => ht ⟨(t,x),hx,rfl⟩)
  simp [moment_apply,hz]

theorem opposite (ho : IsOpen I) (hf : ∀ i, Inside (I ×ˢ Q) (f i)) :
    ∃ (K : Set ℝ) (u v : Smooth ℝ), IsCompact K ∧ K ⊆ I ∧ Supported K u ∧ Supported K v ∧
      ∀ t, moment D f t p + ev t u ^ 2 - ev t v ^ 2 = 0 := by
  obtain ⟨B,hB,hs,hb⟩ := moment_off (D := D) (p := p) hf
  obtain ⟨K,hK,hl,hki,χ,hχ,he⟩ := Smooth.cutoff hB ho hs
  let m : Smooth ℝ := ⟨fun t => moment D f t p,moment_smooth D f p⟩
  have hm : Supported K m := supported_of_off hK.isClosed (fun t ht => hb t (mt (@hl t) ht))
  refine ⟨K,χ-(1/4 : ℝ) • m,χ+(1/4 : ℝ) • m,hK,hki,
    (supportedFields K).sub_mem hχ ((supportedFields K).smul_mem _ hm),
    (supportedFields K).add_mem hχ ((supportedFields K).smul_mem _ hm),?_⟩
  intro t
  change ev t m + _ - _ = 0
  simp only [map_sub,map_add,map_smul,smul_eq_mul]
  by_cases ht : t ∈ B
  · rw [he t ht];ring
  rw [show ev t m = 0 from hb t ht];ring

end
end NavierStokes.Stress.Rotation
