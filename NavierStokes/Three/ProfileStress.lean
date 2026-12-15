module

public import NavierStokes.Three.ProfileWave
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform control costs on subintervals of one stress solution -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Linear Linear.Smoothing Stress Stress.Smooth Stress.Line

variable {D : Domain 3} {Q : Set (Point 3)} {I J : Set ℝ}
  {a h N B M : ℝ} {k m : ℕ} {χ : Smooth ℝ}


open BoxVolume

abbrev Mode := WaveIndex (Fin 9)
abbrev Body := Fin 3 → Proto

def Response (D : Domain 3) (I : Set ℝ) (Q : Set (Point 3)) (k : ℕ) (B : ℝ) (f : Body) : Prop :=
  ∀ δ ∈ Ioc (0:ℝ) 1, ∃ (W : Mode → Wave D I Q 2) (p F : Proto) (E : Body),
    CompactData k B δ f W p F E

variable {g f : Body} {S : Set (SpaceTime 3)}
  {w : StressFamily (SpaceTime 3) (Fin 3) Mode}

theorem Response.increase (h : Response D I Q k B f) (hB : 0 ≤ B) (hBM : B ≤ M) :
    Response D I Q k M f := by
  intro δ hδ
  obtain ⟨W,p,F,E,r⟩ := h δ hδ
  have hm := pow_le_pow_left₀ hB hBM 2
  exact ⟨W,p,F,E,fun i => (r.wave i).increase hBM hδ.1,r.pressure,r.control,r.error,
    r.identity,r.full.mono hm,fun i => (r.small i).mono
      (mul_le_mul_of_nonneg_right hm (sq_nonneg _))⟩

/-- The compact stress error has the same small factor for every requested derivative. -/
def JetResponse (D : Domain 3) (I : Set ℝ) (Q : Set (Point 3)) (k : ℕ) (B : ℝ) (f : Body) : Prop :=
  ∀ δ ∈ Ioc (0:ℝ) 1, ∃ (W : Mode → Wave D I Q 2) (p F : Proto) (E : Body),
    CompactData k B δ f W p F E ∧ ∀ i, Full k (E i).val (B^2*δ^2)

theorem JetResponse.response (h : JetResponse D I Q k B f) : Response D I Q k B f := by
  intro δ hδ
  obtain ⟨W,p,F,E,h,_⟩ := h δ hδ
  exact ⟨W,p,F,E,h⟩

theorem JetResponse.increase (h : JetResponse D I Q k B f) (hB : 0 ≤ B) (hBM : B ≤ M) :
    JetResponse D I Q k M f := by
  intro δ hδ
  obtain ⟨W,p,F,E,r,hr⟩ := h δ hδ
  have hm := pow_le_pow_left₀ hB hBM 2
  have he (i) := (hr i).mono (mul_le_mul_of_nonneg_right hm (sq_nonneg δ))
  exact ⟨W,p,F,E,⟨fun i => (r.wave i).increase hBM hδ.1,r.pressure,r.control,r.error,
    r.identity,r.full.mono hm,fun i => (he i).lower (Nat.zero_le _)⟩,he⟩

private theorem realize (hk : IsCompact S) (hs : S ⊆ I ×ˢ Q) (hQ : Q ⊆ D.carrier)
    (hw : NormalizedFamily D.carrier S 2 g w) :
    ∃ W : Mode → ℝ → Wave D I Q 2, (∀ l N, (W l N).A = assemble (w.P N l)) ∧
      (∀ l N, (W l N).F = Stress.meanForce (spatialAxes 3).d (w.P N l)) ∧
      ∀ l, Profile 0 (fun N => (W l N).H) := by
  have hv (N) (l : Mode) := hw.vertical N l
  simp_rw [hw.eqP] at hv
  refine ⟨fun l N => ofVertical hk hs hQ (hw.hψ N l) (hv N l),?_,?_,?_⟩
  · intro l N
    rw [hw.eqP]
    rfl
  · intro l N
    rw [hw.eqP]
    rfl
  · intro l js
    rw [zero_add]
    exact (hw.mode_growth hk (1,0) (spatialAxes_time 3) l 0 js).2

private theorem profile_waves (hk : IsCompact S) (hs : S ⊆ I ×ˢ Q) (hQ : Q ⊆ D.carrier)
    (hw : NormalizedFamily D.carrier S 2 g w) (hχ : HasCompactSupport χ.val) (k : ℕ) (J : Set ℝ) :
    ∃ (W : Mode → ℝ → Wave D I Q 2) (C : ℝ), 0 ≤ C ∧
      (∀ l N, (W l N).F = Stress.meanForce (spatialAxes 3).d (w.P N l)) ∧
      ∀ N : ℝ, 1 ≤ N → ∀ a h : ℝ, h ∈ Ioc 0 1 →
        ∀ hr : Retimes I J a h χ, ∀ l, CompactBounds k C N⁻¹ (hr.wave (W l N)) := by
  obtain ⟨W,ha,hf,hh⟩ := realize hk hs hQ hw
  have hp (l i) : Profile 0 (fun N => w.P N l i) := by
    intro js
    rw [zero_add]
    exact (hw.mode_growth hk (1,0) (spatialAxes_time 3) l i js).1
  have hb (l) := wave_cost (J := J) (hp l) (ha l) (hh l)
    (fun N i => ⟨(hw.hP N l i).compact hk,Set.Subset.trans (hw.hP N l i) hs⟩) hχ k
  let P := fun (l : Mode) (C : ℝ) => ∀ N : ℝ, 1 ≤ N → ∀ a h : ℝ, h ∈ Ioc 0 1 →
    ∀ hr : Retimes I J a h χ, CompactBounds k C N⁻¹ (hr.wave (W l N))
  have hm : ∀ i {B C}, P i B → B ≤ C → P i C := by
    intro l B C hB hBC N hn a h hh hr
    exact (hB N hn a h hh hr).increase hBC (inv_pos.mpr (zero_lt_one.trans_le hn))
  obtain ⟨C,hC,hc⟩ := family_constant P hb hm
  exact ⟨W,C,hC,hf,fun N hn a h hh hr l => hc l N hn a h hh hr⟩

private theorem pull_balance (hw : NormalizedFamily D.carrier S 2 g w)
    (hn : 1 ≤ N) (hr : Retimes I J a h χ)
    {W : Mode → Wave D I Q 2}
    (hwf : ∀ l, (W l).F = Stress.meanForce (spatialAxes 3).d (w.P N l))
    (he : ∀ i, f i = pull a h (χ^2) (g i)) (i : Fin 3) :
    corrected f (hr.wave ∘ W) (pull a h (χ^2) (w.p N)) i =
      (if i = 2 then pull a h (χ^2) w.F else 0) + pull a h (χ^2) (w.err N i) := by
  apply Smooth.ext
  rintro ⟨t,x⟩
  have hz := congrArg (ev (a+h*t,x)) (hw.balance N hn i)
  split_ifs at hz ⊢ <;>
    simp only [corrected,he,map_add,map_sum,map_zero,pull_spatial,Function.comp_apply,
      Retimes.wave,pull_ev,hwf,← Finset.mul_sum,← mul_add] at hz ⊢ <;>
    rw [hz]
  ring

theorem profile_response_jets (hk : IsCompact S) (hs : S ⊆ I ×ˢ Q) (hQ : Q ⊆ D.carrier)
    (hw : NormalizedFamily D.carrier S 2 g w) (hχ : HasCompactSupport χ.val)
    (hψ : HasCompactSupport (χ^2).val) (k : ℕ) (J : Set ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a h : ℝ, h ∈ Ioc 0 1 → Retimes I J a h χ →
      ∀ f : Body, (∀ i, f i = pull a h (χ^2) (g i)) → JetResponse D J Q k C f := by
  obtain ⟨W,A,hA,hf,ha⟩ := profile_waves hk hs hQ hw hχ k J
  obtain ⟨B,hB,hb⟩ := Full.of_compact (regular w.F) (hw.hF.compact hk) k
  obtain ⟨R,hR,hr⟩ := hw.estimate k
  obtain ⟨X,hX,hx⟩ := time_full 3 k hψ
  let C := 1+A+2^k*X*B+(2^k*X)*R
  have hC : 1 ≤ C := by unfold C; exact ((le_add_of_nonneg_right hA).trans
    (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  have he : C ≤ C^2 := by nlinarith only [hC]
  refine ⟨C,hC,?_⟩
  intro a h hh H f hfg δ hδ
  have hn := (one_le_inv₀ hδ.1).mpr hδ.2
  have hh' : |h| ≤ 1 := by rw [abs_of_pos hh.1]; exact hh.2
  have hi {u : Proto} (hu : Supported S u) : Inside (J ×ˢ Q) (pull a h (χ^2) u) :=
    H.sq.inside ⟨hu.compact hk,Set.Subset.trans hu hs⟩
  have hE (i) : Full k (pull a h (χ^2) (w.err δ⁻¹ i)).val (C^2*δ^2) := by
    have hi' : Full k (w.err δ⁻¹ i).val (δ^2*R) := by
      intro z j hj
      simpa only [inv_inv] using hr _ hn i j hj z
    refine (hi'.pull (regular _) hx le_rfl hh' a).mono ?_
    rw [one_pow,mul_one]
    have hl : (2^k*X)*R ≤ C := le_add_of_nonneg_left (by positivity)
    exact le_trans (le_of_eq (by ring : (2^k*X)*(δ^2*R) = (2^k*X)*R*δ^2))
      (mul_le_mul_of_nonneg_right (hl.trans he) (sq_nonneg _))

  refine ⟨H.wave ∘ (fun l => W l δ⁻¹),_,_,_,⟨?_,hi (hw.hp δ⁻¹),hi hw.hF,
    fun i => hi (hw.herr δ⁻¹ i),pull_balance hw hn H (fun l => hf l _) hfg,?_,fun i => (hE i).lower (Nat.zero_le _)⟩,hE⟩
  · intro l
    have hl := ha δ⁻¹ hn a h hh H l
    rw [inv_inv] at hl
    have hle : A ≤ C := by unfold C; linarith only [show 0 ≤ 2^k*X*B by positivity,mul_nonneg (show 0 ≤ 2^k*X by positivity) hR]
    exact hl.increase hle hδ.1
  · refine (hb.pull (regular _) hx le_rfl hh' a).mono (le_trans ?_ he)
    rw [one_pow,mul_one]
    unfold C
    linarith only [hA,mul_nonneg (show 0 ≤ 2^k*X by positivity) hR]

theorem profile_response (hk : IsCompact S) (hs : S ⊆ I ×ˢ Q) (hQ : Q ⊆ D.carrier)
    (hw : NormalizedFamily D.carrier S 2 g w) (hχ : HasCompactSupport χ.val)
    (hψ : HasCompactSupport (χ^2).val) (k : ℕ) (J : Set ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a h : ℝ, h ∈ Ioc 0 1 → Retimes I J a h χ →
      ∀ f : Body, (∀ i, f i = pull a h (χ^2) (g i)) → Response D J Q k C f := by
  obtain ⟨C,hC,h⟩ := profile_response_jets hk hs hQ hw hχ hψ k J
  exact ⟨C,hC,fun a h' hh hr f he => (h a h' hh hr f he).response⟩

end NavierStokes.Three
