module

public import NavierStokes.NormalWave.Incident
public import NavierStokes.Spaces.Partition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localization of the spatial amplitudes

A single spatial cutoff localizes the input. Every differentiated
amplitude depends only on its spatial germ at the same time.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Complex

variable {D : Domain d} {T : D.TubeWidth} {S U : Set (Point d)} {e x : Point d} {m k : ℕ}
    {u : Scalar d} {A : Family d} {K : ℝ} {f : Pulse d} {z : SpaceTime d}

def Local (A : Family d) :=
  ∀ {x : Point d} {u : Scalar d}, u =ᶠ[𝓝 x] 0 → ∀ K, A K u x = 0

theorem Local.diff (h : Local A) (i : Fin d) : Local (fun K u => part i (A K u)) := by
  intro x u hu K
  have he : A K u =ᶠ[𝓝 x] 0 := hu.eventually_nhds.mono fun _ hy => h hy K
  simp [part,he.fderiv_eq]

theorem Local.vanish (h : Local A) (hz : z ∉ tsupport f) (K : ℝ) : run (A K) f z = 0 :=
  h (x := z.2) (u := fun y => f (z.1,y))
    ((notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto
      (show Tendsto (fun y => (z.1,y)) (𝓝 z.2) (𝓝 z) from
        (continuous_const.prodMk continuous_id).continuousAt)) K

theorem Local.vanish_near (h : Local A) (hz : z ∉ tsupport f) (K : ℝ) :
    run (A K) f =ᶠ[𝓝 z] 0 :=
  ((isClosed_tsupport f).isOpen_compl.eventually_mem hz).mono fun _ hy => h.vanish hy K

theorem Local.support (h : Local A) (K : ℝ) (f : Pulse d) :
    tsupport (run (A K) f) ⊆ tsupport f :=
  closure_minimal (fun _ hz => Classical.byContradiction fun he => hz (h.vanish he K)) (isClosed_tsupport _)

theorem Packet.principal_local (W : Packet T e S m) : Local W.principal := by
  intro x u hu K
  simp [principal,expansion,series,fun j => (W.E.coeff_local j).zero_at hu]

theorem Packet.potential_local (W : Packet T e S m) : Local W.potential :=
  fun h K => (W.vanish h K).1

theorem Packet.remainder_local (W : Packet T e S m) : Local W.remainder :=
  fun h K => (W.vanish h K).2

def Bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : SpaceTime d → E) (R : ℝ) := ∀ z, JetBound k f z R

def Estimate (A : Family d) (U : Set (Point d)) (F : ℝ → ℝ) (k n : ℕ) (C : ℝ) :=
  ∀ f : Pulse d, ContDiff ℝ ∞ f → tsupport f ⊆ univ ×ˢ U →
    ∀ K : ℝ, 1 ≤ K → ContDiff ℝ ∞ (run (A K) f) ∧
      ∀ R, 0 ≤ R → Bounded n f R → Bounded k (run (A K) f) (C * F K * R)

theorem Controlled.estimate {F : ℝ → ℝ} (ha : Controlled S A k F)
    (hl : Local A) (hf : ∀ K, 1 ≤ K → 0 ≤ F K) :
    ∃ (U : Set (Point d)) (n : ℕ) (C : ℝ), U ∈ 𝓝ˢ S ∧ 0 ≤ C ∧ Estimate A U F k n C := by
  obtain ⟨n,C,hC,hh⟩ := ha
  obtain ⟨U,hU,hm⟩ := eventually_iff_exists_mem.mp hh
  refine ⟨U,n,C,hU,hC,?_⟩
  intro f hs ht K hK
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_,?_⟩
  · by_cases hz : z ∈ tsupport f
    · exact (hm z.2 (ht hz).2 K hK z.1 f hs).1
    exact contDiffAt_const.congr_of_eventuallyEq (hl.vanish_near hz K)
  intro R hR h z
  by_cases hz : z ∈ tsupport f
  · exact (hm z.2 (ht hz).2 K hK z.1 f hs).2 R (h z)
  exact ((jet_zero _ _).mono (mul_nonneg (mul_nonneg hC (hf K hK)) hR)).congr
    (hl.vanish_near hz K).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : SpaceTime d → E} {R C : ℝ}

theorem Bounded.lower (h : Bounded k g R) (hm : m ≤ k) : Bounded m g R :=
  fun x => (h x).lower hm

theorem Bounded.mono (h : Bounded k g R) (hC : R ≤ C) : Bounded k g C :=
  fun x => (h x).mono hC

theorem estimate_finite {ι : Type*} [Fintype ι] {a : ι → Family d}
    {F : ι → ℝ → ℝ} (ha : ∀ i, Controlled S (a i) k (F i))
    (hl : ∀ i, Local (a i)) (hf : ∀ i K, 1 ≤ K → 0 ≤ F i K) :
    ∃ (U : Set (Point d)) (n : ℕ) (C : ℝ), U ∈ 𝓝ˢ S ∧ 0 ≤ C ∧
      ∀ i, Estimate (a i) U (F i) k n C := by
  classical
  choose V n C hV hC hv using fun i => (ha i).estimate (hl i) (hf i)
  refine ⟨⋂ i, V i,Finset.univ.sup n,∑ i, C i,iInter_mem.mpr hV,
    Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro i f hs ht K hK
  obtain ⟨hx,hy⟩ := hv i f hs (ht.trans (prod_mono Subset.rfl (iInter_subset V i))) K hK
  refine ⟨hx,fun R hR h => ?_⟩
  exact (hy R hR (h.lower (Finset.le_sup (f := n) (Finset.mem_univ i)))).mono
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ i))
        (hf i K hK)) hR)

end NavierStokes.NormalWave
