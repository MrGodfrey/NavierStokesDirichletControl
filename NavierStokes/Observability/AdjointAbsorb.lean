module

public import NavierStokes.Observability.AdjointTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Absorption of all first-order terms on the slab

Choose λ first and then the lower threshold on κ. No constant in the
remaining terms depends on κ or the length of the slab.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {M L R κ l s t : ℝ} {O : Domain d} {F : D.SpatialWeight O.carrier}
    {W : Set (Point d)} {χ : Point d → ℝ}

theorem q_ge_scale (hκ : 0 ≤ κ) (ht : t ∈ Ioo 0 l) :
    κ ≤ q (Observability.scale κ l) l t := by
  have he := one_le_q (s := l^4+l^8) le_rfl ht
  change κ ≤ κ*(l^4+l^8) / (t*(l-t))^4
  rw [mul_div_assoc]
  exact le_mul_of_one_le_right hκ he

namespace Slab

theorem error_estimate [NeZero d] (M L : ℝ) (ho : O.carrier ⊆ D.carrier)
    (hW : W ⊆ D.carrier) (hχ : ContDiff ℝ ∞ χ) (hn : ∀ x, 0 ≤ χ x)
    (hc : ∀ x ∈ O.carrier, χ x = 1) (hs : tsupport χ ⊆ W) (hL : 8 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l s : ℝ} (S : Slab D M l), 0 < l →
      l^4+l^8 ≤ s → IntegrableOn (S.weightedK L s) (Ioc 0 l) →
      IntegrableOn (S.obs W) (Ioc 0 l) →
      IntegrableOn (S.error O W L s) (Ioc 0 l) ∧
      (∫ t in Ioc 0 l, S.error O W L s t) ≤
        C * ((∫ t in Ioc 0 l, S.weightedK L s t) + (∫ t in Ioc 0 l, S.obs W t)) := by
  obtain ⟨C,hC,h⟩ := local_control M ho hW hχ hn hc hs
  have hcc := clipCost_nonneg L hC
  refine ⟨3+2*clipCost L C,by positivity,?_⟩
  intro l s S hl hq hi hv
  obtain ⟨hg,he⟩ := h S hL hl hq hi hv
  have hk : 0 ≤ ∫ t in Ioc 0 l, S.weightedK L s t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using S.weightedK_nonneg L s ht
  have hz : 0 ≤ ∫ t in Ioc 0 l, S.obs W t := integral_nonneg fun t => S.obs_nonneg W t
  refine ⟨(hg.add hi).add hv,?_⟩
  unfold error
  erw [integral_add (hg.add hi) hv,integral_add' hg hi]
  linarith only [he,hz,mul_nonneg hcc hk]

end Slab

namespace SpatialBounds

variable {A₀ : SpatialBounds F}

/-- Uniform absorption threshold following the choice of λ. -/
def slabThreshold (A₀ : SpatialBounds F) (M R : ℝ) :=
  max 272 (max (2*R^3) (2*A₀.comparison*A₀.lowerOrder M))

theorem WallJet.absorb_point [NeZero d] (H : A₀.WallJet L R) (M : ℝ)
    (ho : O.carrier ⊆ W) (hW : W ⊆ D.carrier) (hL : A₀.threshold ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l κ : ℝ} (S : Slab D M l), A₀.slabThreshold M R ≤ κ →
      ∀ t ∈ Ioo 0 l, let s := Observability.scale κ l
      S.mass L s t + 2*A₀.comparison*S.totalSource A₀ L s t ≤
        2*A₀.comparison*S.totalGain A₀ L s t + C*S.error O W L s t := by
  obtain ⟨C,hC,h⟩ := H.source M ho hW hL
  have ha := A₀.comparison_pos
  refine ⟨2*A₀.comparison*C,by positivity,?_⟩
  intro l κ S hκ t ht
  have h₀ : 272 ≤ κ := (le_max_left _ _).trans hκ
  have hk : 1 ≤ κ := by linarith
  have hr := q_ge_scale (zero_le_one.trans hk) ht
  have hr' : 2*R^3 ≤ q (Observability.scale κ l) l t :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hκ.trans hr))
  have hr'' : 2*A₀.comparison*A₀.lowerOrder M ≤ q (Observability.scale κ l) l t :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hκ.trans hr))
  have h₁ := h _ (by linarith only [h₀,hr]) hr' (S.sliceAt ht)
  rw [← S.source_eq A₀ L (Observability.scale κ l) ht] at h₁
  have h₂ := S.total_lower A₀ hL (scale_lower hk l) ht
  have h₃ := mul_le_mul_of_nonneg_right hr''
    ((S.sliceAt ht).jetMass_nonneg F.f L (q (Observability.scale κ l) l t))
  change _ + 2*A₀.comparison*S.totalSource A₀ L (Observability.scale κ l) t ≤
    2*A₀.comparison*S.totalGain A₀ L (Observability.scale κ l) t +
      2*A₀.comparison*C*(S.sliceAt ht).error O W L (q (Observability.scale κ l) l t)
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₁ ha.le]

end SpatialBounds

end NavierStokes.Observability.Heat
