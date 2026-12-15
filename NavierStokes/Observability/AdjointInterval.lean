module

public import NavierStokes.Observability.AdjointGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summed heat inequality on interior time intervals

No global-in-time bound on the unweighted residual is required.
Only compact-interval integrals are used before the drift and pressure
estimates are substituted.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

variable {M L l s t a b : ℝ} {O : Domain d} {F : D.SpatialWeight O.carrier}

namespace Slab

variable (S : Slab D M l) (A₀ : SpatialBounds F)

/-- Uniform H¹ bounds in the open time interval, one per component. -/
def Bounded : Prop :=
  ∀ i, ∃ K : ℝ, ∀ t ∈ Ioo 0 l,
    (∫ x, ‖gradient (S.u t i) x‖^2 + (S.u t i x)^2 ∂D.bulk) ≤ K

def totalEndpoint (η : Point d → ℝ) (L s t : ℝ) :=
  ∑ i, SpatialBounds.endpoint D η L s l (S.component i) t

def sourceAt (L s : ℝ) (i : Fin d) (t : ℝ) :=
  source D F.f L s l (S.component i) t +
    2 * (A₀.m^2 * L^4) * localMass D O.carrier F.f L s l (S.component i) t

def totalSource (L s t : ℝ) := ∑ i, S.sourceAt A₀ L s i t

theorem source_eq (L s : ℝ) (ht : t ∈ Ioo 0 l) :
    S.totalSource A₀ L s t =
      (S.sliceAt ht).heatMass F.f L (q s l t) +
      2 * (A₀.m^2 * L^4) * (S.sliceAt ht).localMassSum O F.f L (q s l t) := by
  simp only [totalSource,sourceAt,Finset.sum_add_distrib,← Finset.mul_sum]
  rfl

theorem endpoints (hL : A₀.threshold ≤ L) (hl : 0 < l) (hs : l^4+l^8 ≤ s)
    (hb : S.Bounded) :
    Tendsto (S.totalEndpoint F.f L s) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (S.totalEndpoint F.f L s) (𝓝[<] l) (𝓝 0) := by
  unfold totalEndpoint component
  choose K hK using hb
  have he (i) := A₀.endpoint_zero hL hs (S.velocity i) hl (hK i)
  constructor
  · simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun i _ => (he i).1)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
    (fun i _ => (he i).2)

theorem source_local_integrable (L s : ℝ) (hi : Icc a b ⊆ Ioo 0 l) (i : Fin d) :
    IntegrableOn (source D F.f L s l (S.component i)) (Ioc a b) ∧
    IntegrableOn (localMass D O.carrier F.f L s l (S.component i)) (Ioc a b) := by
  have he := ((Regular.const isOpen_Ioo (-2)).mul (phase_regular F.smooth L s l)).exp
  have hy := S.velocity i
  exact ⟨(he.mul ((hy.time_smooth.sub hy.laplacian).pow 2)).integrable_mass D hi,
    ((he.mul ((weight_regular F.smooth L s l).pow 3)).mul
      (hy.pow 2)).restricted_mass D O.carrier hi⟩

theorem gain_integrable (L s : ℝ) (hi : Icc a b ⊆ Ioo 0 l) :
    IntegrableOn (S.totalGain A₀ L s) (Ioc a b) :=
  integrable_finsetSum _ fun i _ => (S.gain_regular A₀ L s i).integrable_mass D hi

theorem source_integrable (L s : ℝ) (hi : Icc a b ⊆ Ioo 0 l) :
    IntegrableOn (S.totalSource A₀ L s) (Ioc a b) :=
  integrable_finsetSum _ fun i _ => (S.source_local_integrable L s hi i).1.add
    ((S.source_local_integrable L s hi i).2.const_mul _)

theorem heat_interval [NeZero d] (hL : A₀.threshold ≤ L) (hs : l^4+l^8 ≤ s)
    (hab : a ≤ b) (hi : Icc a b ⊆ Ioo 0 l) :
    (∫ t in Ioc a b, S.totalGain A₀ L s t) +
      (S.totalEndpoint F.f L s b - S.totalEndpoint F.f L s a) ≤
    ∫ t in Ioc a b, S.totalSource A₀ L s t := by
  have hg (i) := (S.gain_regular A₀ L s i).integrable_mass D hi
  have hh (i) : IntegrableOn (S.sourceAt A₀ L s i) (Ioc a b) :=
    (S.source_local_integrable L s hi i).1.add ((S.source_local_integrable L s hi i).2.const_mul _)
  unfold totalGain totalEndpoint totalSource
  rw [integral_finsetSum _ (fun i _ => hg i),integral_finsetSum _ (fun i _ => hh i),
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨h₁,h₂⟩ := S.source_local_integrable L s hi i
  unfold sourceAt
  rw [integral_add h₁ (h₂.const_mul _),integral_const_mul]
  exact A₀.carleman_interval O.isOpen.measurableSet hL hs (S.velocity i)
    (fun t ht => S.wall t ht i) hab hi

end Slab

end NavierStokes.Observability.Heat
