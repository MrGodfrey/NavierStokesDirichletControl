module

public import NavierStokes.NormalWave.Mass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A smooth quantitative Poisson lift on any time slab

The spatial mean of the load is returned through one fixed port.
The smooth ambient extension need only realize the solution on the
closed domain, where all derivatives retain the same estimates.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain MeasureTheory TopologicalSpace

variable {D : Domain d} {f : SpaceTime d → ℝ} {k : ℕ} {B a b t : ℝ}
    {x : Point d} {K : Compacts (Point d)} {U : Set (Point d)}

def OnClosure (D : Domain d) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : SpaceTime d → E) (B : ℝ) :=
  ∀ z : SpaceTime d, z.2 ∈ closure D.carrier → JetBound k f z B

variable [NeZero d]

theorem solution_extension (D : Domain d) (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ N : SpaceTime d → ℝ, ContDiff ℝ ∞ N ∧
      EqOn (solution D h) N (univ ×ˢ closure D.carrier) := by
  let J := Prod.fst '' tsupport f
  have hJ : IsCompact J := hc.image continuous_fst
  obtain ⟨χ,_,hχ,hc',_,_,_,hs,he⟩ := smooth_plateau hJ isOpen_univ (subset_univ _)
  have hK : IsCompact (tsupport χ) := hc'
  obtain ⟨a,ha⟩ := hK.bddBelow
  obtain ⟨b,hb⟩ := hK.bddAbove
  have hab : tsupport χ ⊆ Icc a b := fun _ hx => ⟨ha hx,hb hx⟩
  obtain ⟨N,hN,_,hEq⟩ := D.extend_cylinder ((solution_smooth D h).mono
    (prod_mono (subset_univ (Icc a b)) Subset.rfl))
  refine ⟨fun z => χ z.1 * N z,(hχ.comp contDiff_fst).mul hN,?_⟩
  rintro ⟨t,x⟩ ⟨_,hx⟩
  change solution D h (t,x) = χ t * N (t,x)
  have hn (ht : χ t ≠ 0) : solution D h (t,x) = N (t,x) :=
    hEq ⟨hab (subset_tsupport χ ht),hx⟩
  by_cases ht : t ∈ J
  · rw [he _ (hs ht),one_mul,hn (by rw [he _ (hs ht)]; exact one_ne_zero)]
  have hz : solution D h (t,x) = 0 := solution_zero D h
    (fun y => image_eq_zero_of_notMem_tsupport fun hy => ht ⟨(t,y),hy,rfl⟩) hx
  rw [hz]
  by_cases ht' : χ t = 0
  · rw [ht',zero_mul]
  rw [← hn ht',hz,mul_zero]

theorem solution_jet (D : Domain d) (K : Compacts (Point d)) (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ {f : SpaceTime d → ℝ} (h : ContDiff ℝ ∞ f), tsupport f ⊆ univ ×ˢ K →
      ∀ {B : ℝ}, 0 ≤ B → Bounded n f B →
      ∀ {N : SpaceTime d → ℝ}, ContDiff ℝ ∞ N →
        EqOn (solution D h) N (univ ×ˢ closure D.carrier) → OnClosure D k N (C*B) := by
  obtain ⟨n,C,hC,he⟩ := solution_bound D K k
  refine ⟨n,C,hC,?_⟩
  intro f h hs B hB hb N hN hn z hz j hj
  let J := Ioo (z.1-1) (z.1+1)
  have hm : z ∈ J ×ˢ closure D.carrier :=
    ⟨⟨sub_lt_self _ one_pos,lt_add_one _⟩,hz⟩
  have hh := he h hs hB hb z hm j hj
  have hu : UniqueDiffOn ℝ (J ×ˢ closure D.carrier) :=
    isOpen_Ioo.uniqueDiffOn.prod D.uniqueDiffOn_closure
  rw [iteratedFDerivWithin_congr (hn.mono (prod_mono (subset_univ _) Subset.rfl)) hm,
    iteratedFDerivWithin_eq_iteratedFDeriv hu (hN.contDiffAt.of_le (by simp)) hm] at hh
  exact hh

structure Poisson (H : Port D U) (f : SpaceTime d → ℝ) (k : ℕ) (C : ℝ) where
  v : SpaceTime d → ℝ
  smooth : ContDiff ℝ ∞ v
  bound : OnClosure D k v C
  equation : ∀ t x, x ∈ D.carrier → scalarLap (fun y => v (t,y)) x = f (t,x)
  normal : ∀ t x, x ∈ frontier D.carrier →
    ⟪D.normal x,gradient (fun y => v (t,y)) x⟫ = (∫ y, f (t,y) ∂D.bulk) * H.density x
  zero : ∀ t, (∀ y, f (t,y) = 0) → ∀ x ∈ closure D.carrier, v (t,x) = 0

theorem Port.solve (H : Port D U) (K : Compacts (Point d)) (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), k ≤ n ∧ 0 ≤ C ∧ ∀ {f : SpaceTime d → ℝ}, ContDiff ℝ ∞ f →
      HasCompactSupport f → tsupport f ⊆ univ ×ˢ K →
      ∀ B, 0 ≤ B → Bounded n f B → Nonempty (Poisson H f k (C*B)) := by
  obtain ⟨n,C,hC,hc⟩ := solution_jet D K k
  obtain ⟨A,hA,ha⟩ := mass_product D H.smooth D.compact_closure k
  refine ⟨max k n,C+A,le_max_left ..,add_nonneg hC hA,?_⟩
  intro f h hs ht B hB hb
  obtain ⟨N,hN,hn⟩ := solution_extension D h hs
  have hN' (t : ℝ) : ContDiff ℝ ∞ (fun y => N (t,y)) :=
    hN.comp (contDiff_const.prodMk contDiff_id)
  have he (t : ℝ) : EqOn (fun y => solution D h (t,y)) (fun y => N (t,y)) (closure D.carrier) :=
    fun _ hx => hn ⟨mem_univ _,hx⟩
  have hV : ContDiff ℝ ∞ (fun z : SpaceTime d => mass D h z.1 * H.potential z.2) :=
    ((mass_smooth D h).comp contDiff_fst).mul (H.smooth.comp contDiff_snd)
  refine ⟨⟨fun z => N z + mass D h z.1 * H.potential z.2,hN.add hV,?_,?_,?_,?_⟩⟩
  · intro z hz
    rw [add_mul]
    exact (hc h ht hB (hb.lower (le_max_right ..)) hN hn z hz).add
      (ha h (hb.lower (le_max_left ..)) z hz) hN.contDiffAt hV.contDiffAt
  · intro t x hx
    dsimp only
    rw [scalarLap_add (hN' t) (contDiff_const.mul H.smooth),
      solution_centered h (hN' t) (he t) hx,scalarLap_scale H.smooth,H.laplace x hx]
    ring
  · intro t x hx
    dsimp only
    rw [grad_add (hN' t) (contDiff_const.mul H.smooth),inner_add_right,
      solution_wall h (hN' t) (he t) hx,grad_scale H.smooth,real_inner_smul_right,
      H.normal x hx,zero_add,mass_eq]
  intro t hz x hx
  have hz' : N (t,x) = 0 := (he t hx).symm.trans (solution_zero D h hz hx)
  simp [hz',mass_eq,hz]

end NavierStokes.NormalWave
