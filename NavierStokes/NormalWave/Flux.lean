module

public import NavierStokes.NormalWave.Mode
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A compactly supported ambient inward derivative

Use the given smooth normal extension to keep every spatial amplitude
inside its original closed support.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear

variable {D : Domain d} {k : ℕ} {B : ℝ} {v : SpaceTime d → ℝ} {t : ℝ}

theorem jet_sum {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → E → F} {x : E}
    (s : Finset ι) (h : ∀ i, ContDiff ℝ ∞ (f i)) (hb : ∀ i, JetBound k (f i) x B) :
    JetBound k (fun z => ∑ i ∈ s, f i z) x (s.card * B) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact jet_zero _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul]
    rw [add_comm]
    exact (hb i).add ih (h i).contDiffAt (ContDiff.sum fun j _ => h j).contDiffAt

theorem jet_dsum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Fin d → SpaceTime d → F} {z : SpaceTime d}
    (h : ∀ i, ContDiff ℝ ∞ (f i)) (hb : ∀ i, JetBound k (f i) z B) :
    JetBound k (fun y => ∑ i, f i y) z (d * B) := by
  simpa only [Finset.card_univ,Fintype.card_fin] using jet_sum Finset.univ h hb

theorem fixed_bound {u : Point d → ℝ} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ Bounded k (fun z : SpaceTime d => u z.2) C := by
  obtain ⟨C,hC,h⟩ := jet_fixed hu (show IsCompact (tsupport u) from hs) k
  refine ⟨C,hC,fun z => ?_⟩
  by_cases hz : z.2 ∈ tsupport u
  · exact h z hz
  exact ((jet_zero k z).mono hC).congr
    ((notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto
      (continuous_snd.tendsto z)).symm

def coordN (D : Domain d) (i : Fin d) (z : SpaceTime d) := D.normalExtension z.2 i

theorem coordN_smooth (D : Domain d) (i : Fin d) : ContDiff ℝ ∞ (coordN D i) :=
  (contDiff_euclidean.mp D.normalExtension_smooth i).comp contDiff_snd

theorem fixed_finite {ι : Type*} [Fintype ι] {f : ι → Point d → ℝ}
    (h : ∀ i, ContDiff ℝ ∞ (f i)) (hs : ∀ i, HasCompactSupport (f i)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Bounded k (fun z : SpaceTime d => f i z.2) C := by
  choose A hA ha using fun i => fixed_bound (h i) (hs i) k
  exact ⟨∑ i, A i,Finset.sum_nonneg (fun i _ => hA i),fun i =>
    (ha i).mono (Finset.single_le_sum (f := A) (fun j _ => hA j) (Finset.mem_univ i))⟩

theorem coordN_bound (D : Domain d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Bounded k (coordN D i) C := by
  refine fixed_finite (f := fun i x => D.normalExtension x i)
    (fun i => contDiff_euclidean.mp D.normalExtension_smooth i) (fun i => ?_) k
  exact D.normalExtension_compact.comp_left (g := fun y => y i) (by simp)

def flux (D : Domain d) (v : SpaceTime d → ℝ) (z : SpaceTime d) :=
  ∑ i, coordN D i z * spatial i v z

theorem flux_smooth (D : Domain d) (h : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (flux D v) :=
  ContDiff.sum fun i _ => (coordN_smooth D i).mul (spatial_smooth h i)

theorem flux_wall (h : ContDiff ℝ ∞ v) (t : ℝ) {x : Point d} (hx : x ∈ frontier D.carrier) :
    flux D v (t,x) = ⟪D.normal x,gradient (sectionAt v t) x⟫ := by
  simp only [flux,coordN,D.normalExtension_eq hx,spatial_eq h,PiLp.inner_apply,Real.inner_apply]

theorem flux_support (D : Domain d) (v : SpaceTime d → ℝ) : tsupport (flux D v) ⊆ tsupport v := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro z hz
  by_contra he
  exact hz (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _
    (image_eq_zero_of_notMem_tsupport fun h => he (spatial_support v i h)))

theorem flux_zero (D : Domain d) (h : ContDiff ℝ ∞ v) (hz : ∀ y, v (t,y) = 0) (x : Point d) :
    flux D v (t,x) = 0 := by simp [flux,spatial_zero h hz]

theorem flux_bound (D : Domain d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v : SpaceTime d → ℝ}, ContDiff ℝ ∞ v →
      ∀ {B}, Bounded (k+1) v B → Bounded k (flux D v) (C*B) := by
  obtain ⟨C,hC,h⟩ := coordN_bound D k
  refine ⟨d * (2^k*C),by positivity,?_⟩
  intro v hv B hb z
  rw [mul_assoc]
  exact jet_dsum (f := fun i y => coordN D i y * spatial i v y)
    (fun i => (coordN_smooth D i).mul (spatial_smooth hv i))
    (fun i => jet_real_mul (coordN_smooth D i) (spatial_smooth hv i)
      (h i z) (spatial_jet hv (hb z) i))

end NavierStokes.NormalWave
