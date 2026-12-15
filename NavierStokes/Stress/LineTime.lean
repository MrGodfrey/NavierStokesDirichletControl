module

public import NavierStokes.Stress.LineBox
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Line

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open MeasureTheory BoxVolume

variable {d : ℕ} {I : Set ℝ} {Q G : Set (Space d)}

def massTime (f : Smooth (SpaceTime d)) (t : ℝ) := ∫ y, ev (t,y) f

theorem mass_smooth {f : Smooth (SpaceTime d)} (hc : HasCompactSupport f.val) :
    ContDiff ℝ ∞ (massTime f) := by
  let K := Prod.snd '' tsupport f.val
  have hK : IsCompact K := hc.image continuous_snd
  have h : massTime f = fun t => ∫ y in K, f.val (t,y) := by
    funext t
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (f := fun y => f.val (t,y)) fun y hy =>
      image_eq_zero_of_notMem_tsupport fun he => hy ⟨(t,y),he,rfl⟩).symm
  rw [h]
  exact ContDiff.parametric_integral (f := fun (t : ℝ) y => f.val (t,y)) hK (Subset.refl _)
    hK.measure_lt_top.ne (regular f)

theorem weights (ho : IsOpen I) {f : Smooth (SpaceTime d)}
    (hc : HasCompactSupport f.val) (hf : Supported (I ×ˢ Q) f) :
    ∃ (K : Set ℝ) (u v : Smooth ℝ), IsCompact K ∧ K ⊆ I ∧ Supported K u ∧ Supported K v ∧
      ∀ t, massTime f t + ev t u ^ 2 - ev t v ^ 2 = 0 := by
  let L := Prod.fst '' tsupport f.val
  have hL : IsCompact L := hc.image continuous_fst
  have hLI : L ⊆ I := by rintro _ ⟨x,hx,rfl⟩;exact (hf hx).1
  obtain ⟨K,hK,hl,hki,χ,hχ,he⟩ := Smooth.cutoff hL ho hLI
  let m : Smooth ℝ := ⟨massTime f,mass_smooth hc⟩
  have hz (t : ℝ) (ht : t ∉ L) : ev t m = 0 := by
    change (∫ y, f.val (t,y)) = 0
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun y => image_eq_zero_of_notMem_tsupport fun hy => ht ⟨(t,y),hy,rfl⟩
  have hm : Supported K m := supported_of_off hK.isClosed (fun t ht => hz t (mt (@hl t) ht))
  refine ⟨K,χ-(1/4 : ℝ) • m,χ+(1/4 : ℝ) • m,hK,hki,
    (supportedFields K).sub_mem hχ ((supportedFields K).smul_mem _ hm),
    (supportedFields K).add_mem hχ ((supportedFields K).smul_mem _ hm),?_⟩
  intro t
  change ev t m + _ - _ = 0
  simp only [map_sub,map_add,map_smul,smul_eq_mul]
  by_cases ht : t ∈ L
  · rw [he t ht];ring
  rw [hz t ht];ring

def amplitude (u : Smooth ℝ) {F : Space d → ℝ} (h : ContDiff ℝ ∞ F) :
    Smooth (SpaceTime d) :=
  ⟨fun z => ev z.1 u ^ 2 * F z.2,((regular u).comp contDiff_fst |>.pow 2).mul
    (h.comp contDiff_snd)⟩

theorem amplitude_support {K : Set ℝ} {u : Smooth ℝ} {F : Space d → ℝ} (h : ContDiff ℝ ∞ F)
    (hu : Supported K u) (hk : IsClosed K) :
    Supported (K ×ˢ tsupport F) (amplitude u h) := by
  apply supported_of_off (hk.prod (isClosed_tsupport _))
  intro x hx
  change ev x.1 u ^ 2 * F x.2 = 0
  by_cases ht : x.1 ∈ K
  · rw [image_eq_zero_of_notMem_tsupport (f := F) (x := x.2) fun hm => hx ⟨ht,hm⟩,mul_zero]
  rw [hu.off _ ht];simp

theorem total_zero (ho : IsOpen I) (hq : Q ⊆ G) {f : Smooth (SpaceTime d)}
    (hc : HasCompactSupport f.val) (hf : Supported (I ×ˢ Q) f)
    {P M : Space d → ℝ} (hp : ContDiff ℝ ∞ P) (hm : ContDiff ℝ ∞ M)
    (cp : HasCompactSupport P) (cm : HasCompactSupport M)
    (sp : tsupport P ⊆ Q) (sm : tsupport M ⊆ Q)
    (ep : (∫ y in G, P y) = 1) (em : (∫ y in G, M y) = -1) :
    ∃ (K : Set ℝ) (u v : Smooth ℝ), IsCompact K ∧ K ⊆ I ∧ Supported K u ∧ Supported K v ∧
      let g := f + amplitude u hp + amplitude v hm
      HasCompactSupport g.val ∧ Supported (I ×ˢ Q) g ∧ ∀ t, (∫ y in G, ev (t,y) g) = 0 := by
  obtain ⟨K,u,v,hK,hki,hu,hv,he⟩ := weights ho hc hf
  have h₁ := amplitude_support hp hu hK.isClosed
  have h₂ := amplitude_support hm hv hK.isClosed
  refine ⟨K,u,v,hK,hki,hu,hv,(hc.add (h₁.compact (hK.prod cp))).add (h₂.compact (hK.prod cm)),
    (supportedFields _).add_mem ((supportedFields _).add_mem hf
      (Set.Subset.trans h₁ (prod_mono hki sp))) (Set.Subset.trans h₂ (prod_mono hki sm)),?_⟩
  intro t
  have hi := (integrable_slice hc (f := f) (Set.Subset.refl _) t).integrableOn (s := G)
  have hj : IntegrableOn P G := (hp.continuous.integrable_of_hasCompactSupport cp).integrableOn (s := G)
  have hk : IntegrableOn M G := (hm.continuous.integrable_of_hasCompactSupport cm).integrableOn (s := G)
  change (∫ y in G, ev (t,y) f + ev t u ^ 2 * P y + ev t v ^ 2 * M y) = 0
  erw [integral_add (hi.add (hj.const_mul _)) (hk.const_mul _),
    integral_add hi (hj.const_mul _),integral_const_mul,integral_const_mul,
    ep,em,integral_region hq hf,mul_one,mul_neg_one,← sub_eq_add_neg]
  exact he t

end
end NavierStokes.Stress.Line
