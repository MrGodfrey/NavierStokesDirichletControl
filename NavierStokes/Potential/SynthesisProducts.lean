module

public import NavierStokes.Potential.SynthesisWallLimit

/-! # Passage to quadratic tangential stresses in all mixed orders -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff BoundedContinuousFunction

noncomputable section

namespace NavierStokes.Domain

open Synthesis

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {k j : ℕ}
  {f g : ℝ → Point d → ℝ} {F G : ℕ → ℝ → Point d → ℝ}

theorem wallDiff_mul {u v : Point d → ℝ} (hu : ContDiffOn ℝ ∞ u (closure D.carrier))
    (hv : ContDiffOn ℝ ∞ v (closure D.carrier)) {x : Point d}
    (hx : x ∈ closure D.carrier) (i : Fin d) :
    D.wallDiff i (u*v) x = u x * D.wallDiff i v x + v x * D.wallDiff i u x := by
  rw [wallDiff,fderivWithin_mul (D.uniqueDiffOn_closure _ hx)
    (hu.differentiableOn (by simp) _ hx) (hv.differentiableOn (by simp) _ hx),add_apply,
    smul_apply,smul_apply]
  rfl

theorem traceWord_cons (hf : D.ScalarFamily f) (i : Fin d) (l : List (Fin d)) :
    D.traceWord (i::l) f = D.traceWord l (D.tangential i f) := by
  funext t
  ext x
  rw [traceWord_apply hf,traceWord_apply (f := D.tangential i f) (hf.diff i)]
  rfl

namespace WallLimit

theorem mul (h : D.WallLimit I k j F f) (h' : D.WallLimit I k j G g) (hc : IsCompact I) :
    D.WallLimit I k j (F*G) (f*g) := by
  have base {F G : ℕ → ℝ → Point d → ℝ} {f g : ℝ → Point d → ℝ} {k : ℕ}
      (h : D.WallLimit I k j F f) (h' : D.WallLimit I k j G g) :
      TimeLimit I j (fun n => D.traceWord [] ((F*G) n)) (D.traceWord [] (f*g)) := by
    have he {u v : ℝ → Point d → ℝ} (hu : D.ScalarFamily u) (hv : D.ScalarFamily v) :
        D.traceWord [] (u*v) = D.traceWord [] u * D.traceWord [] v := by
      funext t
      ext x
      rw [Pi.mul_apply,mul_apply,traceWord_apply (hu.mul hv),
        traceWord_apply hu,traceWord_apply hv]
      rfl
    simp_rw [Pi.mul_apply,he h.smooth h'.smooth,fun n => he (h.seq n) (h'.seq n)]
    exact (h.conv [] (Nat.zero_le _)).mul (h'.conv [] (Nat.zero_le _)) hc
  induction k generalizing F G f g with
  | zero =>
    refine ⟨h.smooth.mul h'.smooth,fun n => (h.seq n).mul (h'.seq n),?_⟩
    intro l hl
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    exact base h h'
  | succ k ih =>
    refine ⟨h.smooth.mul h'.smooth,fun n => (h.seq n).mul (h'.seq n),?_⟩
    rintro (_|⟨i,l⟩) hl
    · exact base h h'
    · have h₁ := ih h.lower (h'.diff i)
      have h₂ := ih h'.lower (h.diff i)
      have he {u v : ℝ → Point d → ℝ} (hu : D.ScalarFamily u) (hv : D.ScalarFamily v)
          (t : ℝ) : EqOn ((u * D.tangential i v + v * D.tangential i u) t)
          (D.tangential i (u*v) t) (frontier D.carrier) :=
        fun _ hx => (wallDiff_mul (hu.spatial t) (hv.spatial t) (frontier_subset_closure hx) i).symm
      have hm : D.WallLimit I k j (fun n => D.tangential i ((F*G) n)) (D.tangential i (f*g)) :=
        (h₁.add h₂).trace_congr ((h.smooth.mul h'.smooth).diff i)
          (fun n => ((h.seq n).mul (h'.seq n)).diff i)
          (he h.smooth h'.smooth) (fun n => he (h.seq n) (h'.seq n))
      simp_rw [Pi.mul_apply,traceWord_cons (h.smooth.mul h'.smooth),
        fun n => traceWord_cons ((h.seq n).mul (h'.seq n))]
      exact hm.conv l (Nat.le_of_succ_le_succ hl)

theorem smul (h : D.WallLimit I k j F f) (c : ℝ) (hc : IsCompact I) :
    D.WallLimit I k j (c • F) (c • f) :=
  (const (ScalarFamily.const D c)).mul h hc

theorem sub (h : D.WallLimit I k j F f) (h' : D.WallLimit I k j G g) (hc : IsCompact I) :
    D.WallLimit I k j (F-G) (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (h'.smul (-1) hc)

end WallLimit

theorem time_runge_trace [NeZero d] {B : Set (Point d)} (hB : D.IsInteriorControl B)
    {a b : ℝ} (hab : a < b) (hf : D.ScalarFamily f) (hs : tsupport f ⊆ Ioo a b) (k j : ℕ) :
    ∃ P : ℕ → D.WallMode B (Ioo a b),
      ∀ i, D.WallLimit (Icc a b) k j (fun n t x => (P n).U t x i) (D.tangential i f) := by
  obtain ⟨P,hP⟩ := time_runge_wall hB hab hf hs (k+1) j
  have h : D.WallLimit (Icc a b) (k+1) j (fun n => (P n).F) f :=
    WallLimit.of_jets hf (fun n => (P n).potential.smooth) hP
  refine ⟨P,fun i => (h.diff i).trace_congr (hf.diff i) ?_ (fun _ _ _ => rfl) ?_⟩
  · intro n
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (P n).generated.smooth
  · exact fun n t _ hx => ((P n).trace hB t hx i).symm

end NavierStokes.Domain
