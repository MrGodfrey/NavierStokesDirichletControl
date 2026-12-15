module

public import NavierStokes.NormalWave.Localize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common compact localization before choosing frequency or amplitude

The localized input is normalized by the normal root of the phase.
The final estimates depend only on finitely many derivatives of the
input, at the same space-time point.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Complex

variable {D : Domain d} {T : D.TubeWidth} {S U : Set (Point d)} {e x : Point d} {m k : ℕ}

def seed (T : D.TubeWidth) (e : Point d) (χ : Point d → ℝ)
    (a : SpaceTime d → ℝ) (z : SpaceTime d) : ℂ :=
  ofRealCLM (χ z.2) * (-(speed T e z.2 : ℂ)⁻¹) * a z

theorem seed_vanish {χ : Point d → ℝ} {a : SpaceTime d → ℝ} {z : SpaceTime d}
    (h : χ z.2 = 0 ∨ a z = 0) : seed T e χ a z = 0 := by
  rcases h with h|h <;> simp [seed,h]

theorem seed_support (χ : Point d → ℝ) (a : SpaceTime d → ℝ) :
    tsupport (seed T e χ a) ⊆ (univ ×ˢ tsupport χ) ∩ tsupport a := by
  refine closure_minimal ?_ ((isClosed_univ.prod (isClosed_tsupport _)).inter (isClosed_tsupport _))
  intro z hz
  exact ⟨⟨mem_univ _,subset_tsupport χ (show χ z.2 ≠ 0 from
    fun h => hz (seed_vanish (Or.inl h)))⟩,
    subset_tsupport a (show a z ≠ 0 from fun h => hz (seed_vanish (Or.inr h)))⟩

theorem seed_cutoff (hc : IsCompact S) (hs : S ⊆ patch T e) (hu : U ∈ 𝓝ˢ S) (k : ℕ) :
    ∃ (χ : Point d → ℝ) (B : ℝ), 0 ≤ B ∧ tsupport χ ⊆ U ∧ (∀ x ∈ S, χ x = 1) ∧
      ∀ a : SpaceTime d → ℝ, ContDiff ℝ ∞ a → ContDiff ℝ ∞ (seed T e χ a) ∧
        ∀ R, 0 ≤ R → Bounded k a R → Bounded k (seed T e χ a) (B*R) := by
  let c : Scalar d := fun x => -(speed T e x : ℂ)⁻¹
  have h : Smooth S c := by
    filter_upwards [patch_near hs] with x hx
    have hn : speed T e x ≠ 0 := ne_of_gt (lt_trans (by norm_num : (0:ℝ) < 1/2) hx.2)
    exact ((ofRealCLM.contDiff.contDiffAt.comp x (speed_smooth T e hx)).inv
      (ofReal_ne_zero.mpr hn)).neg
  obtain ⟨V,hV,hv⟩ := eventually_iff_exists_mem.mp h
  have hp : S ⊆ interior (V ∩ U) := subset_interior_iff_mem_nhdsSet.mpr (inter_mem hV hu)
  obtain ⟨χ,W,hχ,hK,hT,_,_,hW,h₁⟩ := smooth_plateau hc isOpen_interior hp
  have hh := hT.trans interior_subset
  let q : Scalar d := fun x => ofRealCLM (χ x) * c x
  have hq : ContDiff ℝ ∞ q := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport χ
    · exact (ofRealCLM.contDiff.comp hχ).contDiffAt.mul (hv _ (hh hx).1)
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [q,hy]
  obtain ⟨C,hC,hc'⟩ := jet_static (S := tsupport χ) (f := q) hK
    (Eventually.of_forall fun _ => hq.contDiffAt) k
  refine ⟨χ,2^k*C*‖ofRealCLM‖,by positivity,fun x hx => (hh hx).2,
    fun x hx => h₁ x (hW hx),fun a ha => ?_⟩
  have hq' : ContDiff ℝ ∞ (static q) := hq.comp contDiff_snd
  refine ⟨hq'.mul (ofRealCLM.contDiff.comp ha),?_⟩
  intro R hR hb z
  by_cases hz : z.2 ∈ tsupport χ
  · have H := (hc'.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds z.1
    rw [mul_assoc (2^k*C)]
    exact jet_mul hq'.contDiffAt (ofRealCLM.contDiff.comp ha).contDiffAt H
      ((hb z).map ha.contDiffAt ofRealCLM)
  apply ((jet_zero k z).mono (by positivity)).congr
  exact (notMem_tsupport_iff_eventuallyEq.mp
    (show z ∉ tsupport (seed T e χ a) from fun hz' => hz (seed_support χ a hz').1.2)).symm

namespace Packet

variable (W : Packet T e S m)

def items : Option (Option (Fin d)) → Family d
  | none => W.potential
  | some none => W.remainder
  | some (some i) => fun K u => part i (W.principal K u)

def orders (k m : ℕ) : Option (Option (Fin d)) → ℝ → ℝ
  | none => fun K => K⁻¹ * K^k
  | some none => fun K => K⁻¹^m * K^k
  | some (some _) => fun _ => 1

theorem item_local (i) : Local (W.items i) := by
  rcases i with _|(_|i)
  · exact W.potential_local
  · exact W.remainder_local
  exact Local.diff (A := W.principal) W.principal_local i

theorem item_bound (hc : IsCompact S) (k : ℕ) :
    ∃ (U : Set (Point d)) (n : ℕ) (C : ℝ), U ∈ 𝓝ˢ S ∧ 0 ≤ C ∧
      ∀ i, Estimate (W.items i) U (orders k m i) k n C := by
  refine estimate_finite (S := S) ?_ W.item_local ?_
  · rintro (_|(_|i))
    · exact W.potential_controlled hc k
    · exact W.remainder_controlled hc k
    exact (W.principal_uniform hc).diff i k
  rintro (_|(_|i)) K hK
  all_goals
    have : 0 < K := zero_lt_one.trans_le hK
    simp only [orders]
    positivity

end Packet

end NavierStokes.NormalWave
