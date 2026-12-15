module

public import NavierStokes.Stress.HarmonicJet

/-!
# A common differential operator annihilating the planar harmonic traces

There are 15 mixed partials through order four. Each row of their common
matrix is produced by applying the product rule to the two components of
the reduced harmonic jet. Its 11 columns are the value and two derivatives
at each order from one to five. The value column can be zero, since the
original trace already differentiates the harmonic function.
-/

@[expose] public section

namespace NavierStokes.Stress.HarmonicJet

noncomputable section

open Set
open scoped ContDiff

variable {U : Set Plane} {f g a b : Scalar}

/-- Directions are listed from innermost to outermost. -/
def iter : List Bool → Scalar → Scalar
  | [], f => f
  | i :: l, f => iter l (D i f)

theorem iter_congr (ho : IsOpen U) {f g : Scalar} (h : EqOn f g U) (l : List Bool) :
    EqOn (iter l f) (iter l g) U := by
  induction l generalizing f g with
  | nil => exact h
  | cons i l ih => exact ih (D_congr ho h i)

theorem iter_smooth (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (l : List Bool) :
    ContDiffOn ℝ ∞ (iter l f) U := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (D_smooth ho hf i)

theorem iter_add (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (l : List Bool) : EqOn (iter l (f + g)) (iter l f + iter l g) U := by
  induction l generalizing f g with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    exact (iter_congr ho (D_add ho hf hg i) l).trans
      (ih (D_smooth ho hf i) (D_smooth ho hg i))

def jet (d : Scalar) : Col → Scalar
  | none => d
  | some (k, i) => Q d i k.val

/-- Each operator formed with up to 4 derivatives of a weighted jet has a
row of coefficients independent of the harmonic input. -/
theorem expand (ho : IsOpen U) (l : List Bool) (k : ℕ) (hk : k + l.length ≤ 4)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ∃ C : Col → Scalar, (∀ j, ContDiffOn ℝ ∞ (C j) U) ∧
      ∀ d, HarmonicOnPatch d U → ∀ x ∈ U,
        iter l (weighted a b d k) x = ∑ j, C j x * jet d j x := by
  induction l generalizing k a b with
  | nil =>
    let t : Fin 5 := ⟨k, by omega⟩
    let C : Col → Scalar := fun j =>
      (if j = some (t, false) then a else 0) + (if j = some (t, true) then b else 0)
    refine ⟨C, ?_, ?_⟩
    · intro j
      unfold C
      apply ContDiffOn.add
      · split
        · exact ha
        · exact contDiffOn_const
      · split
        · exact hb
        · exact contDiffOn_const
    · intro d hd x hx
      simp [iter, weighted, C, apply_ite (fun f : Scalar => f x), add_mul, ite_mul,
        Finset.sum_add_distrib, jet, t]
  | cons i l ih =>
    simp only [List.length_cons] at hk
    let a' := if i then -b else a
    let b' := if i then a else b
    have ha' : ContDiffOn ℝ ∞ a' U := by
      unfold a'
      split
      · exact hb.neg
      · exact ha
    have hb' : ContDiffOn ℝ ∞ b' U := by
      unfold b'
      split
      · exact ha
      · exact hb
    obtain ⟨C, hc, hC⟩ := ih k (by omega) (D_smooth ho ha i) (D_smooth ho hb i)
    obtain ⟨B, hb₂, hB⟩ := ih (k + 1) (by omega) ha' hb'
    refine ⟨fun j => C j + B j, fun j => (hc j).add (hb₂ j), ?_⟩
    intro d hd x hx
    have step := iter_congr ho (weighted_step ho ha hb hd k i) l
    have hs := iter_add ho
      (weighted_smooth ho (D_smooth ho ha i) (D_smooth ho hb i) hd.1 k)
      (weighted_smooth ho ha' hb' hd.1 (k + 1)) l
    rw [iter, (step.trans hs) hx, Pi.add_apply, hC d hd x hx, hB d hd x hx]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- A row index (p,q) represents ∂₁ᵖ∂₂ᑫ. -/
def directions (r : Row) : List Bool :=
  List.replicate r.val.2.val true ++ List.replicate r.val.1.val false

theorem order_le (r : Row) : (directions r).length ≤ 4 := by
  simpa [directions, add_comm] using r.property

def row (r : Row) (f : Scalar) : Scalar := iter (directions r) f

/-- Horizontal part of the normal paired with the planar gradient. -/
def normalTrace (a b d : Scalar) : Scalar := a * D false d + b * D true d

theorem normalTrace_eq_inner (a b d : Scalar) (x : Plane) :
    normalTrace a b d x =
      inner ℝ (gradient d x) (a x • axis 0 + b x • axis 1) := by
  rw [inner_gradient_left, map_add, map_smul, map_smul]
  rfl

theorem factorization (ho : IsOpen U) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) :
    ∃ A : Row → Col → Scalar, (∀ i j, ContDiffOn ℝ ∞ (A i j) U) ∧
      ∀ d, HarmonicOnPatch d U → ∀ x ∈ U, ∀ i,
        row i (normalTrace a b d) x = ∑ j, A i j x * jet d j x := by
  have h (i : Row) := expand ho (directions i) 0 (by simpa using order_le i) ha hb
  choose A hA he using h
  exact ⟨A, hA, fun d hd x hx i => he i d hd x hx⟩

/-- A single nontrivial compactly supported differential expression of
order ≤4 vanishes on every normal trace of a smooth planar harmonic d. -/
theorem annihilator (ho : IsOpen U) (hne : U.Nonempty) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) :
    ∃ (K : Set Plane) (u : Row → Scalar), IsCompact K ∧ K ⊆ U ∧
      (∀ i, ContDiff ℝ ∞ (u i) ∧ tsupport (u i) ⊆ K) ∧
      (∃ i, ∃ x ∈ U, u i x ≠ 0) ∧
      ∀ d, HarmonicOnPatch d U → ∀ x, ∑ i, u i x * row i (normalTrace a b d) x = 0 := by
  obtain ⟨A, hA, he⟩ := factorization ho ha hb
  have dim : Fintype.card Col < Fintype.card Row := by rw [col_count, row_count]; decide
  obtain ⟨K, u, hc, hK, hu, hn, h⟩ := SmoothKernel.compact_annihilator A dim U ho hne hA
    (fun (d : {d // HarmonicOnPatch d U}) i => row i (normalTrace a b d.val))
    (fun d x hx => ⟨fun j => jet d.val j x, he d.val d.property x hx⟩)
  exact ⟨K, u, hc, hK, hu, hn, fun d hd => h ⟨d, hd⟩⟩

end
end NavierStokes.Stress.HarmonicJet
