module

public import NavierStokes.NormalWave.Port
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint estimates for the spatial mass and fixed corrector

The mass at a single time is used, so shrinking time windows cause
no loss in the constants.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain MeasureTheory

variable {D : Domain d} {f : SpaceTime d → ℝ} {k : ℕ} {B : ℝ}

theorem mass_smooth (D : Domain d) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (mass D h) := D.scalarMass.contDiff.comp (bulk_smooth D h)

theorem mass_deriv (D : Domain d) (h : ContDiff ℝ ∞ f) :
    deriv (mass D h) = mass D (rate_smooth h) :=
  funext fun t => (D.scalarMass.hasFDerivAt.comp_hasDerivAt t (bulk_deriv D h t)).deriv

theorem mass_bound (D : Domain d) (h : ContDiff ℝ ∞ f) (hb : Bounded k f B) (t : ℝ) :
    ‖mass D h t‖ ≤ volume.real D.carrier * B := by
  rw [mass_eq,mul_comm]
  exact norm_setIntegral_le_of_norm_le_const
    ((measure_mono subset_closure).trans_lt D.compact_closure.measure_lt_top)
    (fun _ _ => (hb _).base)

theorem mass_jet (D : Domain d) (h : ContDiff ℝ ∞ f) (hb : Bounded k f B) (t : ℝ) :
    JetBound k (mass D h) t (volume.real D.carrier * B) := by
  induction k generalizing f with
  | zero => exact JetBound.zero (mass_bound D h hb t)
  | succ k ih =>
    refine JetBound.succ (mass_bound D h hb t) ?_
    rw [mass_deriv]
    exact ih _ (rate_bound h hb)

theorem jet_fst {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → ℝ}
    (h : ContDiff ℝ ∞ f) (z : ℝ × E) (hb : JetBound k f z.1 B) :
    JetBound k (fun y : ℝ × E => f y.1) z B := by
  let L := ContinuousLinearMap.fst ℝ ℝ E
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun p => by simp [L,Prod.norm_def]
  exact jet_linear (x := z) L hL h hb

theorem mass_st (D : Domain d) (h : ContDiff ℝ ∞ f) (hb : Bounded k f B) :
    Bounded k (fun z : SpaceTime d => mass D h z.1) (volume.real D.carrier * B) := by
  intro z
  exact jet_fst (mass_smooth D h) z (mass_jet D h hb _)

theorem jet_real_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} {x : E} {C : ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (ha : JetBound k u x B) (hb : JetBound k v x C) :
    JetBound k (fun z => u z * v z) x (2^k * B * C) := by
  have h := ha.bilinear hb hu.contDiffOn hv.contDiffOn isOpen_univ (mem_univ x)
    (ContinuousLinearMap.mul ℝ ℝ)
  exact h.mono (mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by positivity) ha.nonneg) hb.nonneg)
    (ContinuousLinearMap.opNorm_mul_le ..))

theorem jet_fixed {u : Point d → ℝ} (hu : ContDiff ℝ ∞ u) {S : Set (Point d)}
    (hs : IsCompact S) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : SpaceTime d, z.2 ∈ S →
      JetBound k (fun p : SpaceTime d => u p.2) z C := by
  obtain ⟨C,hC,h⟩ := jet_near hs (f := u) (Eventually.of_forall fun _ => hu.contDiffAt) k
  let L := ContinuousLinearMap.snd ℝ ℝ (Point d)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun p => by simp [L,Prod.norm_def]
  exact ⟨C,hC,fun z hz => jet_linear L hL hu
    (h.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds⟩

theorem mass_product (D : Domain d) {u : Point d → ℝ} (hu : ContDiff ℝ ∞ u)
    {S : Set (Point d)} (hs : IsCompact S) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : SpaceTime d → ℝ} (h : ContDiff ℝ ∞ f)
      {B : ℝ}, Bounded k f B → ∀ z : SpaceTime d, z.2 ∈ S →
        JetBound k (fun p : SpaceTime d => mass D h p.1 * u p.2) z (C*B) := by
  obtain ⟨A,hA,ha⟩ := jet_fixed hu hs k
  refine ⟨2^k * volume.real D.carrier * A,by positivity,?_⟩
  intro f h B hb z hz
  exact (jet_real_mul ((mass_smooth D h).comp contDiff_fst) (hu.comp contDiff_snd)
    (mass_st D h hb z) (ha z hz)).mono (by ring_nf; exact le_rfl)

end NavierStokes.NormalWave
