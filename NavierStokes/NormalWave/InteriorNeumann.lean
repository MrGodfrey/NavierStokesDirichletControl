module

public import NavierStokes.NormalWave.InteriorTime
import Mathlib.Tactic.Positivity

/-!
# A quantitative Neumann inverse for a compact time set

The source is only required to vanish off the time set on the closed fluid domain.
The solution is smoothly extended after solving the equation.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Linear Domain MeasureTheory

variable {D : Domain d} {f : SpaceTime d → ℝ} {t : ℝ} {x : Point d} {J : Set ℝ}

def Quiet {E : Type*} [Zero E] (D : Domain d) (J : Set ℝ) (v : SpaceTime d → E) : Prop :=
  ∀ t ∉ J, ∀ x ∈ closure D.carrier, v (t,x) = 0

variable [NeZero d]

theorem solution_quiet (D : Domain d) (h : ContDiff ℝ ∞ f) (hz : ∀ y ∈ closure D.carrier, f (t,y) = 0)
    (hx : x ∈ closure D.carrier) : solution D h (t,x) = 0 := by
  have he : bulk D h t = 0 := by
    refine Lp.ext ((bulk_ae D h t).trans ?_)
    filter_upwards [Lp.coeFn_zero ℝ 2 D.bulk,ae_restrict_mem D.isOpen.measurableSet] with y hy hm
    rw [hz y (subset_closure hm),hy,Pi.zero_apply]
  have h₀ := highRep_eq (D := D) isOpen_univ (continuousOn_const (c := (0:ℝ)))
    ((Lp.coeFn_zero ℝ 2 D.bulk).symm.mono fun _ hy _ => hy)
  rw [solution,neumannPotential,he,map_zero]
  exact h₀ ⟨hx,mem_univ _⟩


theorem interior_extension (D : Domain d) (h : ContDiff ℝ ∞ f) (hJ : IsCompact J)
    (hq : Quiet D J f) :
    ∃ N : SpaceTime d → ℝ, ContDiff ℝ ∞ N ∧
      EqOn (solution D h) N (univ ×ˢ closure D.carrier) := by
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
  have hz : solution D h (t,x) = 0 := solution_quiet D h (hq t ht) hx
  rw [hz]
  by_cases ht' : χ t = 0
  · rw [ht',zero_mul]
  rw [← hn ht',hz,mul_zero]

theorem neumann_inverse (D : Domain d) (k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {J : Set ℝ}, IsCompact J →
      ∀ {f : SpaceTime d → ℝ} {B : ℝ}, 0 ≤ B → Envelope D n f B → Quiet D J f →
      (∀ t : ℝ, (∫ x, f (t,x) ∂D.bulk) = 0) →
      ∃ p : SpaceTime d → ℝ, Envelope D k p (C*B) ∧ Quiet D J p ∧
        (∀ t x, x ∈ D.carrier → scalarLap (sectionAt p t) x = f (t,x)) ∧
        ∀ t x, x ∈ frontier D.carrier → ⟪D.normal x,gradient (sectionAt p t) x⟫ = 0 := by
  obtain ⟨n,C,hC,h⟩ := interior_solution_jet D k
  refine ⟨n,C,hC,?_⟩
  intro J hJ f B hB hf hq h₀
  obtain ⟨p,hp,he⟩ := interior_extension D hf.smooth hJ hq
  have he' (t : ℝ) : EqOn (fun y => solution D hf.smooth (t,y)) (sectionAt p t)
      (closure D.carrier) := fun _ hx => he ⟨mem_univ _,hx⟩
  refine ⟨p,⟨hp,h hf.smooth hB hf.bound hp he⟩,
    fun t ht _ hx => (he' t hx).symm.trans (solution_quiet D hf.smooth (hq t ht) hx),
    fun t x hx => ?_, fun t _ hx => solution_wall hf.smooth (section_smooth hp t) (he' t) hx⟩
  rw [solution_centered hf.smooth (section_smooth hp t) (he' t) hx,mass_eq,h₀ t,zero_div,sub_zero]

end NavierStokes.NormalWave
