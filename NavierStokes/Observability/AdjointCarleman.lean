module

public import NavierStokes.Observability.AdjointAbsorb
public import NavierStokes.Spaces.Partition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weighted observability for smooth adjoint slabs

The only remaining term besides the local velocity is the global
weighted finite Sobolev energy. Its coefficient is fixed before κ and
the time slab are chosen.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {M L R κ l : ℝ} {O : Domain d} {F : D.SpatialWeight O.carrier}
    {W : Set (Point d)}

namespace SpatialBounds

variable {A₀ : SpatialBounds F}

theorem WallJet.slab [NeZero d] (H : A₀.WallJet L R) (M : ℝ) (hc : closure O.carrier ⊆ W)
    (hW : D.IsInteriorControl W) (hL : A₀.threshold ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l κ : ℝ} (S : Slab D M l), 0 < l →
      A₀.slabThreshold M R ≤ κ → S.Bounded →
      IntegrableOn (S.weightedK L (Observability.scale κ l)) (Ioc 0 l) →
      IntegrableOn (S.obs W) (Ioc 0 l) →
      let s := Observability.scale κ l
      IntegrableOn (S.mass L s) (Ioc 0 l) ∧
      (∫ t in Ioc 0 l, S.mass L s t) ≤
        C * ((∫ t in Ioc 0 l, S.weightedK L s t) + (∫ t in Ioc 0 l, S.obs W t)) := by
  obtain ⟨χ,_,hχ,_,hs,hn,_,hO,h₁⟩ := smooth_plateau O.compact_closure hW.2.1 hc
  have ho := subset_closure.trans hc
  obtain ⟨C,hC,h⟩ := H.absorb_point M ho hW.2.2 hL
  obtain ⟨b,hb,he⟩ := Slab.error_estimate M L (ho.trans hW.2.2) hW.2.2 hχ
    (fun x => (hn x).1) (fun x hx => h₁ x (hO (subset_closure hx))) hs (A₀.threshold_large hL)
  refine ⟨C*b,by positivity,?_⟩
  intro l κ S hl hκ hS hi hv
  have hk : 1 ≤ κ := by
    have h₀ : 272 ≤ κ := (le_max_left _ _).trans hκ
    linarith
  have hq := scale_lower hk l
  obtain ⟨hI,hE⟩ := he S hl hq hi hv
  obtain ⟨ha,hb'⟩ := S.endpoints A₀ hL hl hq hS
  have ha' := A₀.comparison_pos
  obtain ⟨hm,hd⟩ := balance_transfer hl (show 0 ≤ 2*A₀.comparison by positivity) hC
    ha hb' (S.mass_nonneg L hq) (fun _ ht => S.error_nonneg O W L _ ht) hI
    (h S hκ) (fun a b hab ht => ⟨S.mass_compact L _ ht,
      S.source_integrable A₀ L _ ht,S.gain_integrable A₀ L _ ht,S.heat_interval A₀ hL hq hab ht⟩)
  exact ⟨hm,hd.trans ((mul_le_mul_of_nonneg_left hE hC).trans_eq (mul_assoc _ _ _).symm)⟩

end SpatialBounds

/-- Uniform global weighted estimate on an arbitrary nonempty open
observation region. The exponent L, the threshold κ₀ and all constants
are fixed independently of the duration and the particular solution. -/
theorem slab_estimate [NeZero d] (M : ℝ) (hW : D.IsInteriorControl W) :
    ∃ L : ℝ, 8 ≤ L ∧ ∃ κ₀ : ℝ, 272 ≤ κ₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {l κ : ℝ} (S : Slab D M l), 0 < l → κ₀ ≤ κ → S.Bounded →
      IntegrableOn (S.weightedK L (scale κ l)) (Ioc 0 l) →
      IntegrableOn (S.obs W) (Ioc 0 l) →
      let s := scale κ l
      IntegrableOn (S.mass L s) (Ioc 0 l) ∧
      (∫ t in Ioc 0 l, S.mass L s t) ≤
        C * ((∫ t in Ioc 0 l, S.weightedK L s t) + (∫ t in Ioc 0 l, S.obs W t)) := by
  obtain ⟨O,hc,ho⟩ := observation_domain hW
  obtain ⟨F⟩ := ho.spatialWeight
  obtain ⟨A₀⟩ := spatialBounds_exists F
  obtain ⟨R,H⟩ := A₀.wallJet_exists ho.2.2 A₀.threshold
  exact ⟨A₀.threshold,A₀.threshold_large le_rfl,A₀.slabThreshold M R,
    le_max_left _ _,H.slab M hc hW le_rfl⟩

end NavierStokes.Observability.Heat
