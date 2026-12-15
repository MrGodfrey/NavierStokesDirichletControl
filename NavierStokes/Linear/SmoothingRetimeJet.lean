module

public import NavierStokes.Linear.SmoothingRetime
import Mathlib.Tactic.Positivity

/-! # Bounds on a normalized family of four waves -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain

open scoped ContDiff
namespace Smoothing

open Stress Stress.Line Stress.Smooth
variable {n : ℕ} {D : Domain n} {Q : Set (Point n)} {j : Fin n}
    {I J : Set ℝ} {a h : ℝ} {χ : Smooth ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {B M R : ℝ}

def Full (k : ℕ) (f : SpaceTime n → E) (B : ℝ) : Prop := ∀ z, JetBound k f z B

theorem Full.mono {f : SpaceTime n → E} (hb : Full k f B) (hle : B ≤ M) :
    Full k f M := fun z => (hb z).mono hle

theorem Full.of_compact {f : SpaceTime n → E} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ Full k f B := by
  obtain ⟨C,hC,H⟩ := hc.exists_bound_iteratedFDeriv hf k
  exact ⟨C,hC,fun z l hl => H l hl z⟩

theorem time_full (n k : ℕ) (hc : HasCompactSupport χ.val) :
    ∃ C : ℝ, 0 ≤ C ∧ Full (n := n) k (fun z => χ.val z.1) C := by
  obtain ⟨C,hC,H⟩ := hc.exists_bound_iteratedFDeriv (regular χ) k
  let L := ContinuousLinearMap.fst ℝ ℝ (Point n)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z => by simpa [L] using norm_fst_le z
  refine ⟨C,hC,fun z l hl => ?_⟩
  change ‖iteratedFDeriv ℝ l (χ.val ∘ L) z‖ ≤ C
  rw [L.iteratedFDeriv_comp_right (regular χ) _ (by simp : (l : ℕ∞ω) ≤ ∞)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun i _ => norm_nonneg _) fun i _ => hL)).trans (H l hl _)

theorem Full.pull {f : SpaceTime n → E} (hb : Full k f B) (hf : ContDiff ℝ ∞ f)
    (hχ : Full (n := n) k (fun z => χ.val z.1) M) (h₁ : 1 ≤ R) (h₂ : |h| ≤ R) (a : ℝ) :
    Full k (fun z => χ.val z.1 • f (slot a h z)) (2^k*M*(B*R^k)) := by
  intro z
  have hg : ContDiff ℝ ∞ (fun x : SpaceTime n => χ.val x.1) := (regular χ).comp contDiff_fst
  have ht := slot_jet hf h₁ h₂ z (hb (slot a h z))
  have he := (hχ z).bilinear ht hg.contDiffOn (hf.comp (slot_smooth a h)).contDiffOn
    isOpen_univ (mem_univ _) (ContinuousLinearMap.lsmul ℝ ℝ (E := E))
  exact he.mono (mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (by positivity) (hχ z).nonneg) ht.nonneg)
    ContinuousLinearMap.opNorm_lsmul_le)

theorem wave_compact (W : Wave D I Q j) : HasCompactSupport W.A.uncurry := by
  refine HasCompactSupport.of_support_subset_isCompact (W.potential.1.union W.input.1) ?_
  intro z hz
  by_contra ho
  apply hz
  obtain ⟨t,x⟩ := z
  have h₁ : (t,x) ∉ tsupport W.φ.val := fun h => ho (Or.inl h)
  have h₂ : (t,x) ∉ tsupport W.H.val := fun h => ho (Or.inr h)
  change W.A t x = 0
  have hg : gradient (atTime W.φ t) x = 0 := by
    ext i
    rw [atTime_grad]
    exact image_eq_zero_of_notMem_tsupport (f := ((spatialAxes n).d i W.φ).val)
      (fun he => h₁ (tsupport_D _ _ he))
  have hm : atTime W.H t x = 0 := image_eq_zero_of_notMem_tsupport (f := W.H.val) h₂
  rw [W.field,hg,hm,zero_smul,zero_add]

structure WaveBounds (k : ℕ) (W : Wave D I Q j) (B R : ℝ) : Prop where
  velocity : Full k W.A.uncurry B
  potential : Full k W.φ.val B
  input : Full k W.H.val B
  force : ∀ i, Full k (W.F i).val R

variable {W : Wave D I Q j}

theorem WaveBounds.mono {B' R' : ℝ} (hb : WaveBounds k W B R) (h : B ≤ B') (g : R ≤ R') :
    WaveBounds k W B' R' :=
  ⟨hb.velocity.mono h,hb.potential.mono h,hb.input.mono h,fun i => (hb.force i).mono g⟩

theorem WaveBounds.exists (W : Wave D I Q j) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ WaveBounds k W C C := by
  obtain ⟨A,ha,hA⟩ := Full.of_compact W.smooth (wave_compact W) k
  obtain ⟨B,hb,hB⟩ := Full.of_compact (regular W.φ) W.potential.1 k
  obtain ⟨C,hc,hC⟩ := Full.of_compact (regular W.H) W.input.1 k
  choose R hr hR using fun i => Full.of_compact (regular (W.F i)) (W.force i).1 k
  have hsr : 0 ≤ ∑ i, R i := Finset.sum_nonneg fun i _ => hr i
  refine ⟨A+B+C+∑ i,R i,by positivity,hA.mono ?_,hB.mono ?_,hC.mono ?_,fun i => (hR i).mono ?_⟩
  · exact le_trans (le_trans (le_add_of_nonneg_right hb) (le_add_of_nonneg_right hc))
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hr i))
  · exact le_trans (le_trans (le_add_of_nonneg_left ha) (le_add_of_nonneg_right hc))
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hr i))
  · exact le_trans (le_add_of_nonneg_left (add_nonneg ha hb))
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hr i))
  exact (Finset.single_le_sum (f := R) (fun j _ => hr j) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left (by positivity))

theorem WaveBounds.pull {M' S : ℝ}
    (hb : WaveBounds k W B R) (hr : Retimes I J a h χ)
    (hχ : Full (n := n) k (fun z => χ.val z.1) M)
    (hψ : Full (n := n) k (fun z => (χ^2).val z.1) M')
    (h₁ : 1 ≤ S) (h₂ : |h| ≤ S) :
    WaveBounds k (hr.wave W) (2^k*M*(B*S^k)) (2^k*M'*(R*S^k)) :=
  ⟨hb.velocity.pull W.smooth hχ h₁ h₂ a,
    hb.potential.pull (regular W.φ) hχ h₁ h₂ a,
    hb.input.pull (regular W.H) hχ h₁ h₂ a,
    fun i => (hb.force i).pull (regular (W.F i)) hψ h₁ h₂ a⟩

theorem family_bounds {ι : Type} [Fintype ι] (w : ι → Wave D I Q j)
    {p : Smooth (SpaceTime n)} (hp : Inside (I ×ˢ Q) p) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ i, WaveBounds k (w i) C C) ∧ Full k p.val C := by
  choose A hA hb using fun i => WaveBounds.exists (w i) k
  obtain ⟨B,hB,hp'⟩ := Full.of_compact (regular p) hp.1 k
  have hs : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => hA i
  let C := 1+B+∑ i,A i
  have hl (i) : A i ≤ C := (Finset.single_le_sum (f := A) (fun j _ => hA j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left (by positivity))
  exact ⟨C,(le_add_of_nonneg_right hB).trans (le_add_of_nonneg_right hs),
    fun i => (hb i).mono (hl i) (hl i),
    hp'.mono ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hs))⟩

end Smoothing
end NavierStokes.Linear
