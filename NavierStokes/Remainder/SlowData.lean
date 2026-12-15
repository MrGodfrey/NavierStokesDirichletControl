module

public import NavierStokes.Remainder.SlowDrift
public import NavierStokes.Pressure.TestPathLoad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Extended coefficients for the slow remainder equation -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.ApproxSlow

open Linear Pressure Remainder

variable {d : ℕ} {D : Domain d} {B ω₀ : Set (Point d)} {ε κ L t : ℝ}
    {w₀ w : Point d → Point d} {S : D.ApproxSlow B ω₀ ε κ L w₀ w}

/-- An extension across both endpoints. The source is minus the residual. -/
structure Data (S : D.ApproxSlow B ω₀ ε κ L w₀ w) where
  G : Background d
  F : SpaceTime d → Point d
  smooth : ContDiff ℝ ∞ F
  background : ∀ t ∈ Icc (-1) (ε+1), EqOn (S.U t) (G.slice t) (closure D.carrier)
  source : ∀ t ∈ Icc (-1) (ε+1), ∀ x ∈ closure D.carrier,
    F (t,x) = S.f (t,x) - D.closedNS S.U S.p t x

theorem data (S : D.ApproxSlow B ω₀ ε κ L w₀ w) : Nonempty S.Data := by
  have hsub : Icc (-1:ℝ) (ε+1) ×ˢ closure D.carrier ⊆ univ ×ˢ closure D.carrier :=
    fun _ h => ⟨mem_univ _,h.2⟩
  obtain ⟨g,hg,_,he⟩ := D.extend_cylinder (S.smooth.mono hsub)
  obtain ⟨F,hF,_,hf⟩ := D.extend_cylinder
    ((S.force.contDiffOn.sub (D.closedNS_joint S.smooth S.pressure)).mono hsub)
  exact ⟨⟨⟨g,hg⟩,F,hF,fun t ht x hx => @he (t,x) ⟨ht,hx⟩,
    fun t ht x hx => (@hf (t,x) ⟨ht,hx⟩).symm⟩⟩

def constant (d : ℕ) (L : ℝ) : ℝ := 1 + (4 + d*(d+2):ℝ) * L

namespace Data

variable (P : S.Data)

def forcing := bodySlice D P.smooth.continuous

theorem forcing_mem (a b : ℝ) : MemLp P.forcing 2 (timeMeasure a b) :=
  (bodySlice_memLp D P.smooth.continuous a b).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)

theorem solenoidal (ht : t ∈ Icc (-1) (ε+1)) : D.SmoothSolenoidal (P.G.slice t) := by
  refine ⟨(P.G.slice_smooth t).contDiffOn,fun x hx => ?_⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((S.solenoidal t).div x hx)
  have he : (fun y => P.G.slice t y i) =ᶠ[𝓝 x] fun y => S.U t y i :=
    mem_of_superset (D.isOpen.mem_nhds hx) fun y hy =>
      congrArg (fun z : Point d => z i) (P.background t ht (subset_closure hy)).symm
  rw [he.fderiv_eq]

theorem tangent (ht : t ∈ Icc (-1) (ε+1)) (x : Point d) (hx : x ∈ frontier D.carrier) :
    ⟪D.normal x,P.G.slice t x⟫ = 0 := by
  rw [← P.background t ht (frontier_subset_closure hx),S.tangent t x hx]

private theorem enlarge (ht : t ∈ Icc 0 ε) : t ∈ Icc (-1) (ε+1) :=
  ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1,ht.2.trans (le_add_of_nonneg_right zero_le_one)⟩

theorem forcing_bound (ht : t ∈ Icc 0 ε) : ‖P.forcing t‖ ≤ L := by
  obtain ⟨hm,hb⟩ := S.residual t ht
  have he : P.forcing t = -(hm.toLp _) := by
    apply Lp.ext
    filter_upwards [bodySlice_ae D P.smooth.continuous t,Lp.coeFn_neg (hm.toLp _),
      hm.coeFn_toLp,ae_restrict_mem D.isOpen.measurableSet] with x hx hn he hy
    rw [forcing,hx,hn,Pi.neg_apply,he,P.source t (enlarge ht) x (subset_closure hy),neg_sub]
  rw [he,norm_neg,Lp.norm_toLp]
  exact hb

theorem spatial (ht : t ∈ Icc 0 ε) : D.spatialBound 2 (P.G.slice t) (L/ε) := by
  intro j hj x hx
  rw [← iteratedFDerivWithin_congr (P.background t (enlarge ht)) hx]
  exact S.bound t ht j hj x hx

private theorem scaled (d : ℕ) (hL : 0 ≤ L) (he : 0 < ε) (he' : ε ≤ 1) :
    1+3*(L/ε) ≤ constant d L * ε⁻¹ ∧
    1+(1+d*(d+2):ℝ)*(L/ε) ≤ constant d L * ε⁻¹ ∧ 2*(L/ε) ≤ constant d L * ε⁻¹ := by
  have hi := one_le_inv₀ he |>.mpr he'
  have h₁ : 0 ≤ L * ε⁻¹ := by positivity
  have h₂ : 0 ≤ (d:ℝ)*((d:ℝ)+2)*L*ε⁻¹ := by positivity
  unfold constant
  rw [div_eq_mul_inv]
  constructor
  · linarith only [hi,h₁,h₂]
  constructor <;> linarith only [hi,h₁,h₂]

theorem bounds [NeZero d] (hL : 0 ≤ L) (he : 0 < ε) (he' : ε ≤ 1) :
    SlowBounds (V := D.VGraph) (H := D.Velocity) D.VEmbed (P.G.forward D) P.forcing ε
      (constant d L) := by
  have hl : L ≤ constant d L := by
    unfold constant
    linarith only [hL,show 0 ≤ (d:ℝ)*((d:ℝ)+2)*L by positivity]
  obtain ⟨hs,hg,hm⟩ := scaled d hL he he'
  refine ⟨hL.trans hl,fun _ ht => (P.forcing_bound ht).trans hl,?_,?_⟩
  · intro t ht v q hq
    have hh := P.G.drift_pair (P.solenoidal (enlarge ht)) (P.tangent (enlarge ht))
      (P.spatial ht) (div_nonneg hL he.le) (q := q) (v := v) hq
    exact hh.1.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  · intro t ht v q hq
    have hh := P.G.drift_pair (P.solenoidal (enlarge ht)) (P.tangent (enlarge ht))
      (P.spatial ht) (div_nonneg hL he.le) (q := q) (v := v) hq
    exact hh.2.trans (add_le_add (mul_le_mul_of_nonneg_right hg (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (norm_nonneg _)) (norm_nonneg _)))

end Data

end NavierStokes.Domain.ApproxSlow
