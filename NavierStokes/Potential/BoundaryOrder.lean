module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A defining function kills boundary-supported functionals to finite order

The cutoff is one-dimensional. Testing with ψ(tρ)h for ψ equal to the
(q+1)-st power near zero gives growth at most t^q in every controlled
seminorm and exactly t^(q+1) under the functional.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace NavierStokes.Potential

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ρ h : E → ℝ} {ψ : ℝ → ℝ}

theorem cutoff_growth (hr : ContDiff ℝ ∞ ρ) (hcr : HasCompactSupport ρ)
    (hh : ContDiff ℝ ∞ h) (hch : HasCompactSupport h)
    (hp : ContDiff ℝ ∞ ψ) (hcp : HasCompactSupport ψ) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ i ≤ q, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y => ψ (t * ρ y) * h y) x‖ ≤ C * t ^ q := by
  obtain ⟨A,hA,ha⟩ := hcp.exists_bound_iteratedFDeriv hp q
  obtain ⟨B,hB,hb⟩ := hcr.exists_bound_iteratedFDeriv hr q
  obtain ⟨H,hH,hh'⟩ := hch.exists_bound_iteratedFDeriv hh q
  let R := max B 1
  have hR : 1 ≤ R := le_max_right _ _
  let F (i : ℕ) := ∑ j ∈ Finset.range (i + 1),
    (i.choose j : ℝ) * (j.factorial * A * R ^ j) * H
  let S := Finset.range (q + 1)
  refine ⟨max 0 (S.sup' ⟨0,by simp [S]⟩ F),le_max_left _ _,?_⟩
  intro t ht i hi x
  have ht' : 0 < t := by linarith
  have hr' : ContDiff ℝ ∞ (t • ρ) := hr.const_smul t
  have hD (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ q) :
      ‖iteratedFDeriv ℝ j (t • ρ) x‖ ≤ (R * t) ^ j := by
    rw [iteratedFDeriv_const_smul_apply (hr.of_le (by simp : (j : ℕ∞ω) ≤ ∞)).contDiffAt,
      norm_smul,Real.norm_eq_abs,abs_of_pos ht']
    have hB' : B ≤ R := le_max_left _ _
    calc
      _ ≤ t * R := by gcongr; exact (hb j hj' x).trans hB'
      _ = R * t := mul_comm _ _
      _ ≤ _ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hR ht) (by omega)
  have hi' : i ∈ S := Finset.mem_range.mpr (by omega)
  refine (norm_iteratedFDeriv_mul_le (hp.comp hr') hh x (by simp : (i : ℕ∞ω) ≤ ∞)).trans ?_
  refine le_trans (b := F i * t ^ q) ?_
    (mul_le_mul_of_nonneg_right ((Finset.le_sup' F hi').trans (le_max_right _ _)) (by positivity))
  unfold F
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ q := by have := Finset.mem_range.mp hj; omega
  have hc := norm_iteratedFDeriv_comp_le hp hr' (by simp : (j : ℕ∞ω) ≤ ∞) x
    (fun k hk => ha k (hk.trans hj') _) (fun k hk hk' => hD k hk (hk'.trans hj'))
  rw [mul_pow] at hc
  have hq := hh' (i - j) (by omega) x
  have htq := pow_le_pow_right₀ ht hj'
  calc
    _ ≤ (i.choose j : ℝ) * (j.factorial * A * (R ^ j * t ^ q)) * H := by
      have hR' : 0 ≤ R := by linarith
      gcongr
      exact hc.trans (by gcongr)
    _ = _ := by ring

/-- A functional of order at most q, supported on the zeros of ρ. -/
theorem boundary_order (T : (E → ℝ) → ℝ) {S : Set E}
    (hr : ContDiff ℝ ∞ ρ) (hcr : HasCompactSupport ρ) (hz : ∀ x ∈ S, ρ x = 0)
    (hlocal : ∀ f g : E → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ∀ a : ℝ, (∀ x ∈ S, f =ᶠ[𝓝 x] a • g) → T f = a * T g)
    {q : ℕ} {L : ℝ} (hb : ∀ f : E → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ tsupport ρ →
      ∀ R : ℝ, 0 ≤ R → (∀ i ≤ q, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ R) → |T f| ≤ L * R)
    (hh : ContDiff ℝ ∞ h) (hch : HasCompactSupport h) :
    T (fun x => ρ x ^ (q+1) * h x) = 0 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let ψ := fun s : ℝ => χ s * s ^ (q+1)
  have hp : ContDiff ℝ ∞ ψ := χ.contDiff.mul (contDiff_id.pow _)
  have hcp : HasCompactSupport ψ := χ.hasCompactSupport.mul_right
  obtain ⟨C,hC,hc⟩ := cutoff_growth hr hcr hh hch hp hcp q
  let g := fun x => ρ x ^ (q+1) * h x
  have hg : ContDiff ℝ ∞ g := (hr.pow _).mul hh
  have hle (t : ℝ) (ht : 1 ≤ t) : t * |T g| ≤ L * C := by
    have ht' : 0 < t := by linarith
    let f := fun x => ψ (t * ρ x) * h x
    have hf : ContDiff ℝ ∞ f := (hp.comp (contDiff_const.mul hr)).mul hh
    have hs : tsupport f ⊆ tsupport ρ := by
      apply closure_mono
      intro x
      contrapose
      simp only [Function.mem_support,not_not]
      intro hx
      simp [f,ψ,hx]
    have he : T f = t ^ (q+1) * T g := by
      apply hlocal f g hf hg
      intro x hx
      have htend : Tendsto (fun y => t * ρ y) (𝓝 x) (𝓝 0) := by
        simpa [hz x hx] using (continuous_const.mul hr.continuous).tendsto (f := fun y => t * ρ y) x
      filter_upwards [htend.eventually χ.eventuallyEq_one] with y hy
      simp only [f,ψ,g,Pi.smul_apply,smul_eq_mul,show χ (t * ρ y) = 1 from hy,one_mul,mul_pow]
      ring
    have H := hb f hf hs _ (by positivity : 0 ≤ C * t ^ q) (hc t ht)
    rw [he,abs_mul,abs_of_pos (by positivity : 0 < t ^ (q+1)),pow_succ] at H
    apply le_of_mul_le_mul_left _ (by positivity : 0 < t ^ q)
    linarith
  change T g = 0
  by_contra hn
  have hpos := abs_pos.mpr hn
  let t := max 1 (L * C / |T g| + 1)
  have ht := hle t (le_max_left _ _)
  have hlt : L * C / |T g| < t := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  exact (not_lt.mpr ht) ((div_lt_iff₀ hpos).mp hlt)

end NavierStokes.Potential
