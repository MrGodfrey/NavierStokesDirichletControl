module

public import NavierStokes.BoundaryDirection.LinearTail
public import NavierStokes.BoundaryDirection.LinearRegular
public import NavierStokes.BoundaryDirection.Synthesis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inserting the synthesized trace error into the linear trajectory

Only the small error enters the correction. The cost of the oscillatory family plays no role in these linear bounds.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear Linear.Boundary NormalWave Pressure Strong
open Remainder (bodyJet bodyJet_rep bodyJet_fst totalJet totalJet_fst)

variable {D : Domain d} {a b t R : ℝ}

variable {σ r : ℝ}

theorem increase_linear {K L u : ℝ} (hK : 0 ≤ K) (hL : 1 + K ≤ L)
    (hr : 0 ≤ r) (hR : 1 ≤ R) (hσ : 0 ≤ σ) (hs : σ ≤ u) :
    R*r*u + K*(r*σ) ≤ L*(R*r)*u := by
  have hu : 0 ≤ u := hσ.trans hs
  have h₁ : r*σ ≤ R*r*u :=
    mul_le_mul (le_mul_of_one_le_left hr hR) hs hσ (by positivity)
  calc
    _ ≤ R*r*u + K*(R*r*u) := add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ hK)
    _ = (1+K)*(R*r)*u := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (by positivity)) hu

variable [NeZero d] {T : D.TubeWidth} {z : Point d} {Γ : Set (Point d)}
  [Fintype (Index D z)] {S : Patch T z Γ}

def wallField {a b : ℝ} {W : Window a b} {k : ℕ} {M ε : ℝ}
    {G : SpaceTime d → Point d} (hg : ContDiff ℝ ∞ G)
    (H : Family S W G k M ε) : Background d :=
  combined ⟨G,hg⟩ ⟨H.correction,H.correction_smooth⟩

set_option maxHeartbeats 900000 in
theorem Patch.prepare_linear (S : Patch T z Γ) (B : Background d) (p q : ℝ)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {a h σ r R M : ℝ} {K : Set (Point d)} {N : ℕ → ℕ} {x : D.VGraph}
      {u : ℝ → D.gradientGraph (Point d)} {e : D.Path} {G : SpaceTime d → Point d}
      (H₀ : Step D B K a h σ x u e G (R*r) N) (hσ : 0 < σ) (hs : σ ≤ h/12)
      (H : Family S (Window.shrinking a hσ hs) G (k+1) M (r*σ)),
      (∃ w, u = totalJet D ⟨G,H₀.smooth⟩ w) → p ≤ a → a+h ≤ q → h ≤ 1 →
      0 ≤ r → 1 ≤ R →
      ∃ v s, WallEvolution D B (wallField H₀.smooth H) a (a+h) x v s (L*(R*r)*σ⁻¹) ∧
        (∀ t ∈ Icc (a+29*h/32) (a+h), D.H1Embed (totalJet D (wallField H₀.smooth H) v t) ∈ D.V ∧
          ‖D.H1Embed (totalJet D (wallField H₀.smooth H) v t)‖ ≤ L*(R*r)*Real.sqrt σ) ∧
        (∀ t ∈ Icc a (a+h), ∀ y ∈ closure D.carrier,
          JetBound k (wallField H₀.smooth H).field (t,y) (L*(R*r)*σ⁻¹^(order N k))) := by
  obtain ⟨K,hK,hk'⟩ := lift_bound T (isCompact_Icc (a:=p) (b:=q)) k
  obtain ⟨C,hC,hc⟩ := linear_correction D B p q
  let L := 1 + K + C*K
  have hd : 0 ≤ C*K := mul_nonneg hC hK
  refine ⟨L,by unfold L; linarith,?_⟩
  intro a h σ r R M K₀ N x u e G H₀ hσ hs H hw hp hq hh hr hR
  obtain ⟨w,huw⟩ := hw
  let A : Background d := ⟨G,H₀.smooth⟩
  let F : Background d := ⟨H.correction,H.correction_smooth⟩
  change u = totalJet D A w at huw
  have ht : σ ≤ 1 := by linarith
  have hi := (one_le_inv₀ hσ).mpr ht
  have hF (t) (ht : t ∈ Icc a (a+h)) (y) : JetBound k F.field (t,y) (K*(r*σ)) :=
    hk' (mul_nonneg hr hσ.le) H.smooth H.small (t,y) (Icc_subset_Icc hp hq ht)
  have hz (y) : F.field (a,y) = 0 :=
    H.correction_off (by rw [Window.shrinking_span]; exact fun h => by linarith [h.1]) y
  obtain ⟨v,s,hv⟩ := hc (A:=F) hp hq (by linarith) (by linarith)
    (by positivity : 0 ≤ K*(r*σ)) (fun t ht y _ => (hF t ht y).lower hk) hz H.correction_div
  have hw : WallEvolution D B A a (a+h) x w e (R*r*σ⁻¹) := by
    constructor <;> rw [← huw]
    · exact H₀.initial
    · exact H₀.state
    · exact H₀.div
    exact H₀.pressure
  have hv' := hw.add hv
  rw [add_zero,← mul_assoc C] at hv'
  have hL : 1 + C*K ≤ L := by unfold L; linarith
  refine ⟨w+v,e+s,hv'.mono (increase_linear hd hL hr hR hσ.le (ht.trans hi)),?_,?_⟩
  · intro t ht'
    have ht₀ : t ∈ Icc (a+7*h/8) (a+h) := ⟨by linarith [ht'.1],ht'.2⟩
    have ht₁ : t ∈ Icc a (a+h) := ⟨by linarith [ht'.1],ht'.2⟩
    have h₀ := H₀.terminal t ht₀
    rw [huw] at h₀
    have he := closed_off (A:=F) (s:=a+29*h/32) (t:=t) (fun s hs' =>
      H.correction_off (by rw [Window.shrinking_span]; exact fun h => hs'.not_ge h.2)) ht'.1
    have hn := (D.H1Embed_norm_le _).trans (hv.state.h1 t ht₁)
    rw [← mul_assoc C] at hn
    change D.H1Embed (totalJet D (combined A F) (w+v) t) ∈ D.V ∧
      ‖D.H1Embed (totalJet D (combined A F) (w+v) t)‖ ≤ _
    rw [total_combined,Pi.add_apply,map_add]
    refine ⟨?_,(norm_add_le _ _).trans ((add_le_add h₀.2 hn).trans
      (increase_linear hd hL hr hR hσ.le ?_))⟩
    · have hg (y : Point d) : A.field (t,y) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hn => by
          have hc' := (H₀.support hn).1.2
          change t ≤ a+7*h/8 at hc'
          linarith [ht'.1])
      rw [total_off D v he,total_off D w hg]
      have hh' := D.VEmbed_mem (w t + v t)
      rw [map_add] at hh'
      exact hh'
    exact (Real.le_sqrt hσ.le (by positivity)).mpr (by nlinarith)
  intro t ht' y hy
  have hG : JetBound k G (t,y) (R*r*σ⁻¹^(order N k)) := by
    intro j hj
    refine (H₀.derivatives _ _ _ hy).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi
      (Finset.single_le_sum (f := N) (fun i _ => Nat.zero_le _) (Finset.mem_range_succ_iff.mpr hj)))
      (by positivity)
  exact (hG.add (hF t ht' y) H₀.smooth.contDiffAt F.smooth.contDiffAt).mono
    (increase_linear hK (by unfold L; linarith) hr hR hσ.le (ht.trans (one_le_pow₀ hi)))

end NavierStokes.BoundaryDirection
