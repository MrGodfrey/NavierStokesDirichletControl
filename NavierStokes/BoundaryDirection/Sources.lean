module

public import NavierStokes.BoundaryDirection.Input
public import NavierStokes.BoundaryEntry.Entry
public import NavierStokes.BoundaryLocal.Step
public import NavierStokes.NormalWave.Damping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Vector traces furnishing the input to normal synthesis -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection.Patch

open Domain Linear NormalWave Linear.Boundary Linear.Boundary.Entry

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {z : Point d} {Γ K : Set (Point d)}
  [Fintype (Index D z)] (S : Patch T z Γ)
  {a b h σ r R : ℝ} {G : SpaceTime d → Point d} {Y : Pair d}

def Localized (W : Window a b) (G : SpaceTime d → Point d) :=
  ∀ p : SpaceTime d, p.1 ∈ Icc a b → p.2 ∈ frontier D.carrier → G p ≠ 0 →
    p ∈ W.active ×ˢ S.inner

theorem localize_arc (hY : SmoothArc D S.inner a b Y) :
    ∃ W : Window a b, S.Localized W Y.U.uncurry := by
  obtain ⟨s,l,hs,hl,K,_,hK,h⟩ := hY.support
  let s' := min s ((a+b)/2)
  let l' := max l ((a+b)/2)
  have hs' : a < s' := lt_min hs (by linarith [hY.ordered])
  have hl' : l' < b := max_lt hl (by linarith [hY.ordered])
  let W : Window a b := ⟨s',l',(s'-a)/2,(b-l')/2,by linarith,by linarith,
    (min_le_right ..).trans (le_max_right ..),by linarith,by linarith⟩
  refine ⟨W,fun p hp hx hn => ?_⟩
  have he := h _ hp _ hx hn
  exact ⟨Icc_subset_Icc (min_le_left ..) (le_max_left ..) he.1,hK he.2⟩

theorem fixed_bound (W : Window a b) (hG : ContDiff ℝ ∞ G) (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ m, Bounded k (S.input W G m) B := by
  have hK := (isCompact_Icc (a := W.s-W.left) (b := W.l+W.right)).prod S.bounded
  choose C hC hc using fun m => compact_jets hK (S.input_smooth W hG m) k
  have hs : ∀ i ∈ (Finset.univ : Finset (Mode D z)), 0 ≤ C i :=
    fun i _ => zero_le_one.trans (hC i)
  have hb := le_add_of_nonneg_right (a := (1:ℝ)) (Finset.sum_nonneg hs)
  refine ⟨_,hb,fun m p => ?_⟩
  by_cases hp : p ∈ tsupport (S.input W G m)
  · exact (hc m p (S.input_support W G m hp)).mono
      ((Finset.single_le_sum hs (Finset.mem_univ m)).trans (le_add_of_nonneg_left zero_le_one))
  intro j _
  rw [image_eq_zero_of_notMem_tsupport (fun hn => hp (tsupport_iteratedFDeriv_subset _ hn)),
    norm_zero]
  exact zero_le_one.trans hb

variable {B : Background d} {x : D.VGraph} {u : ℝ → D.gradientGraph (Point d)}
    {e : D.Path} {N : ℕ → ℕ}

theorem localize_step (hu : Step D B K a h σ x u e G R N)
    (hK : K ⊆ S.inner) (hσ : 0 < σ) (hs : σ ≤ h/12) (r : ℝ) :
    S.Localized (Window.shrinking a hσ hs) (r⁻¹ • G) := by
  intro p _ hx hn
  have he : G p ≠ 0 := fun he => hn (by rw [Pi.smul_apply,he,smul_zero])
  have hi : ∃ i, G p i ≠ 0 := by
    by_contra! h
    exact he (by ext i; exact h i)
  obtain ⟨i,hi⟩ := hi
  have hw := hu.wall i (subset_closure (show p ∈ {p | p.2 ∈ frontier D.carrier ∧
    G p i ≠ 0} from ⟨hx,hi⟩))
  exact ⟨hw.1,hK hw.2⟩

def order (N : ℕ → ℕ) (k : ℕ) := ∑ j ∈ Finset.range (k+1), N j

omit [Fintype (Index D z)] in
theorem step_jets (hu : Step D B K a h σ x u e G (R*r) N)
    (hr : 0 < r) (hR : 0 ≤ R) (hσ : 0 < σ) (hs : σ ≤ 1) (k : ℕ) (t : ℝ)
    {y : Point d} (hy : y ∈ frontier D.carrier) :
    JetBound k (r⁻¹ • G) (t,y) (R*σ⁻¹^(order N k)) := by
  have ht : JetBound k G (t,y) (R*r*σ⁻¹^(order N k)) := by
    intro j hj
    refine (hu.derivatives _ _ _ (frontier_subset_closure hy)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_inv₀ hσ).mpr hs)
      (Finset.single_le_sum (f := N) (fun i _ => Nat.zero_le _) (Finset.mem_range_succ_iff.mpr hj)))
      (by positivity)
  have hd := jet_scale hu.smooth.contDiffAt ht r⁻¹
  rwa [Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹),
    show r⁻¹*(R*r*σ⁻¹^(order N k)) = R*σ⁻¹^(order N k) by
      rw [← mul_assoc,mul_comm R,← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]] at hd

end NavierStokes.BoundaryDirection.Patch
