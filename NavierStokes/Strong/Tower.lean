module

public import NavierStokes.Strong.Bootstrap
public import NavierStokes.Spaces.HighOperators

/-! # Time differentiation of compatible scalar spatial derivative towers -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

open scoped ContDiff Distributions
open Domain

variable {n : ℕ} {D : Domain n}

variable {I : Set ℝ} {g : ℝ → List (Fin n) → D.Bulk ℝ}

structure Tower (D : Domain n) (I : Set ℝ) (g : ℝ → List (Fin n) → D.Bulk ℝ) : Prop where
  grad : ∀ t ∈ I, D.GradTower (g t)
  smooth : ∀ l, ContDiffOn ℝ ∞ (fun t => g t l) I

def dt (g : ℝ → List (Fin n) → D.Bulk ℝ) (t : ℝ) (l : List (Fin n)) : D.Bulk ℝ :=
  deriv (fun s => g s l) t

theorem Tower.hasDeriv (h : Tower D I g) (ho : IsOpen I) {t : ℝ} (ht : t ∈ I)
    (l : List (Fin n)) : HasDerivAt (fun s => g s l) (dt g t l) t :=
  (((h.smooth l).contDiffAt (ho.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt

theorem Tower.derivative (h : Tower D I g) (ho : IsOpen I) : Tower D I (dt g) := by
  refine ⟨fun t ht l j => ?_,fun l => (h.smooth l).deriv_of_isOpen ho (by simp)⟩
  apply (High.deriv_ofL2_iff j (dt g t l) (dt g t (j::l))).mp
  ext φ
  let A := D.testPairing (E := ℝ) (D.testPartial j φ)
  let B := D.testPairing (E := ℝ) φ
  have he : (fun s => -(A (g s l))) =ᶠ[𝓝 t] (fun s => B (g s (j::l))) := by
    filter_upwards [ho.mem_nhds ht] with s hs
    simp only [A,B,D.testPairing_apply]
    exact DFunLike.congr_fun ((High.deriv_ofL2_iff _ _ _).mpr (h.grad s hs l j)) φ
  have ha := (A.hasFDerivAt.comp_hasDerivAt t (h.hasDeriv ho ht l)).neg
  have hb := B.hasFDerivAt.comp_hasDerivAt t (h.hasDeriv ho ht (j::l))
  have hh := (ha.congr_of_eventuallyEq he.symm).unique hb
  simp only [A,B,D.testPairing_apply] at hh
  exact hh

theorem grad_smul {f : List (Fin n) → D.Bulk ℝ} (h : D.GradTower f) (c : ℝ) :
    D.GradTower (c • f) := by
  intro l j
  apply (High.deriv_ofL2_iff j (c • f l) (c • f (j::l))).mp
  rw [map_smul,map_smul,map_smul,(High.deriv_ofL2_iff _ _ _).mpr (h l j)]

theorem highRep_smul [NeZero n] {f : List (Fin n) → D.Bulk ℝ}
    (h : D.GradTower f) (c : ℝ) (l : List (Fin n)) {x : Point n} (hx : x ∈ closure D.carrier) :
    D.highRep ((c • f) l) x = c * D.highRep (f l) x := by
  have ha : (c • D.highRep (f l)) =ᵐ[D.bulk] ⇑(c • f l : D.Bulk ℝ) :=
    ((h.highRep_ae l).fun_comp (c • ·)).trans (Lp.coeFn_smul c (f l)).symm
  have hc : ContinuousOn (c • D.highRep (f l)) (closure D.carrier) :=
    continuousOn_const.smul (h.highRep_continuousOn l)
  exact highRep_eq isOpen_univ (hc.mono inter_subset_left)
    (ha.mono fun x hx _ => hx) ⟨hx,mem_univ x⟩

theorem component_tower {u : D.Path} (hu : ∀ k, SmoothOrder D k u I) (i : Fin n) :
    ∃ g : ℝ → List (Fin n) → D.Bulk ℝ, Tower D I g ∧
      ∀ t ∈ I, g t [] = D.componentBulk i (u t) := by
  choose U hU he using hu
  let g := fun t (l : List (Fin n)) => (U l.length t i).val ⟨l,show l.length ≤ l.length from le_rfl⟩
  have hg (t) (ht : t ∈ I) (l : List (Fin n)) :
      High.ofL2 D (g t l) = High.word (High.ofL2 D (D.componentBulk i (u t))) l := by
    rw [← he l.length t ht,D.component_vectorSobolevEmbed]
    exact D.sobolev_word l.length _ ⟨l,show l.length ≤ l.length from le_rfl⟩
  refine ⟨g,⟨fun t ht l j => ?_,fun l => ?_⟩,fun t ht => ?_⟩
  · apply (High.deriv_ofL2_iff j (g t l) (g t (j::l))).mp
    rw [hg t ht,hg t ht,High.word]
  · let k := l.length
    let A := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ↥(D.sobolev k)) i)
    let B := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : High.Words n k => D.Bulk ℝ) (⟨l,show l.length ≤ l.length from le_rfl⟩ : High.Words n k))
    exact (B.comp ((D.sobolev k).subtypeL.comp A)).contDiff.comp_contDiffOn (hU k)
  · exact High.ofL2_injective D (hg t ht [])

end NavierStokes.Strong
