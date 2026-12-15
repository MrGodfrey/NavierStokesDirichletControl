module

public import NavierStokes.BoundaryDirection.Amplitude
public import NavierStokes.NormalWave.Jets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform mixed derivative estimates for the signed amplitudes -/

@[expose] public section

open Set Filter
open scoped ContDiff Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain NormalWave Linear

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {z : Point d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem static_jets {K : Set (Point d)} (hK : IsCompact K)
    {f : Point d → E} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : SpaceTime d, p.2 ∈ K →
      JetBound k (fun y : SpaceTime d => f y.2) p C := by
  let F : SpaceTime d → E := fun p => f p.2
  have hs : ContDiff ℝ ∞ F := hf.comp contDiff_snd
  obtain ⟨C,hC,he⟩ := jet_near ((isCompact_singleton (x := (0:ℝ))).prod hK)
    (f := F) (Eventually.of_forall fun _ => hs.contDiffAt) k
  refine ⟨C,hC,?_⟩
  rintro ⟨t,x⟩ hx j hj
  have hb := (he.filter_mono (nhds_le_nhdsSet
    (show (0,x) ∈ ({(0:ℝ)} ×ˢ K) from ⟨rfl,hx⟩))).self_of_nhds j hj
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) j (t,0) (0,x)
  simp only [Prod.mk_add_mk,zero_add,add_zero] at h
  have eq : (fun p => F (p+(t,0))) = F := by funext p; simp [F]
  rw [eq] at h
  change ‖iteratedFDeriv ℝ j F (t,x)‖ ≤ C
  rwa [← h]

theorem constant_jets (k : ℕ) (x : E) (a : ℝ) :
    JetBound k (fun _ => a) x ‖a‖ := by
  rintro (_|j) _
  · simp
  simp [iteratedFDeriv_succ_const]

theorem scalar_product_jets {k : ℕ} {x : E} {A B : ℝ}
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : JetBound k f x A) (h' : JetBound k g x B) :
    JetBound k (fun t => f t * g t) x (‖ContinuousLinearMap.mul ℝ ℝ‖ * (2^k * A * B)) :=
  h.bilinear h' hf.contDiffOn hg.contDiffOn isOpen_univ (mem_univ _) (ContinuousLinearMap.mul ℝ ℝ)

variable [Fintype (Index D z)]

def signedCoeff (S : Frame T z) (m : Mode D z) (x : Point d) : Point d →L[ℝ] ℝ :=
  if m.2 then S.coeff m.1 x else -S.coeff m.1 x

theorem signedCoeff_smooth (S : Frame T z) (m : Mode D z) :
    ContDiff ℝ ∞ (signedCoeff S m) := by
  unfold signedCoeff
  by_cases h : m.2 = true
  · simpa [h] using S.smooth m.1
  simpa [h] using (S.smooth m.1).neg

theorem amplitude_bound (S : Frame T z) (m : Mode D z) {K : Set (Point d)}
    (hK : IsCompact K) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {χ : SpaceTime d → ℝ} {g : SpaceTime d → Point d}
      {A B : ℝ}, ContDiff ℝ ∞ χ → ContDiff ℝ ∞ g →
      (∀ p ∈ tsupport χ, p.2 ∈ K) → 0 ≤ A → 0 ≤ B →
      (∀ p ∈ tsupport χ, JetBound k χ p A) →
      (∀ p ∈ tsupport χ, JetBound k g p B) →
      ∀ p, JetBound k (amplitude S m χ g) p (C*A*(1+B)) := by
  obtain ⟨L,hL,hl⟩ := static_jets hK (signedCoeff_smooth S m) k
  let c := Real.sqrt (denom (frequency m))/2
  let r := ‖ContinuousLinearMap.mul ℝ ℝ‖ * 2^k
  have hr : 0 ≤ r := by unfold r; positivity
  refine ⟨r^2 * ‖c‖ * (1+2^k*L),by positivity,?_⟩
  intro χ g A B hχ hg hs hA hB h h' p
  by_cases hp : p ∈ tsupport χ
  · let F := fun y : SpaceTime d => signedCoeff S m y.2
    have hf : ContDiff ℝ ∞ F := (signedCoeff_smooth S m).comp contDiff_snd
    have ha := (hl p (hs p hp)).clm_apply (h' p hp) hf.contDiffOn hg.contDiffOn
      isOpen_univ (mem_univ _)
    have hb := ha.add (constant_jets k p 1) (hf.clm_apply hg).contDiffAt contDiffAt_const
    have hd := scalar_product_jets hχ contDiff_const (h p hp) (constant_jets k p c)
    have he := scalar_product_jets (hχ.mul contDiff_const)
      ((hf.clm_apply hg).add contDiff_const) hd hb
    have eq : amplitude S m χ g = fun t =>
        χ t * c * (F t (g t) + 1) := by
      funext y
      simp only [amplitude,signed,F,signedCoeff,c]
      split <;> rfl
    rw [eq]
    apply he.mono
    rw [norm_one]
    calc
      _ = r^2*‖c‖*A*(2^k*L*B+1) := by unfold r; ring
      _ ≤ r^2*‖c‖*A*((1+2^k*L)*(1+B)) := by
        gcongr
        rw [show (1+2^k*L)*(1+B) = 2^k*L*B+1 + (2^k*L+B) by ring]
        exact le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  intro j _
  rw [image_eq_zero_of_notMem_tsupport (fun hn => hp (amplitude_support S m χ g
    (tsupport_iteratedFDeriv_subset _ hn))),norm_zero]
  positivity

end NavierStokes.BoundaryDirection
