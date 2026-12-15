module

public import NavierStokes.Layers.CollarFamily

/-! # Mixed space-time estimates for the lifting in §3.1

On the wall the derivatives are all ordered words of the projected
coordinate fields. In the ambient space we use Fréchet operator norms.
The bound is uniform in time and hence on every time interval.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {b : ℝ → Point d → Point d} {t M : ℝ} {k : ℕ}

def WallTimeBound (D : Domain d) (k : ℕ) (b : ℝ → Point d → Point d) (t M : ℝ) :=
  ∀ (i : Fin d) (j : ℕ) (l : List (Fin d)), j + l.length ≤ k →
    ∀ y ∈ frontier D.carrier,
      ‖iteratedDeriv j (fun s => D.wallWord l (fun z => b s z i) y) t‖ ≤ M

def SpaceTimeBound (k : ℕ) (u : ℝ → Point d → Point d) (t M : ℝ) :=
  ∀ j n : ℕ, j + n ≤ k → ∀ x : Point d,
    ‖iteratedFDeriv ℝ n (fun z => iteratedDeriv j (fun s => u s z) t) x‖ ≤ M

theorem WallTimeBound.dt (h : D.WallTimeBound (k+1) b t M) (hb : D.WallFamily b) :
    D.WallTimeBound k (D.wallDt b) t M := by
  intro i j l hj y hy
  have he : deriv (fun s => D.wallWord l (fun z => b s z i) y) =
      fun s => D.wallWord l (fun z => D.wallDt b s z i) y :=
    funext fun s => ((hb i).word_hasDerivAt (frontier_subset_closure hy) l s).deriv
  have ht := h i (j+1) l (by omega) y hy
  rwa [iteratedDeriv_succ',he] at ht

namespace TubeWidth

variable (T : D.TubeWidth)

theorem traceLift_mixed (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (b : ℝ → Point d → Point d), D.WallFamily b →
      ∀ (t M : ℝ), 0 ≤ M → D.WallTimeBound (j+n+1) b t M →
        ∀ x, ‖iteratedFDeriv ℝ n (fun z =>
          iteratedDeriv j (fun s => T.traceLift (b s) z) t) x‖ ≤ C * M := by
  obtain ⟨C,hC,h⟩ := T.traceLift_bound n
  refine ⟨C,hC,?_⟩
  intro j
  induction j with
  | zero =>
    intro b hb t M hM ht x
    simp only [iteratedDeriv_zero]
    apply h _ (hb.spatial t) M hM _ x
    intro i l hl y hy
    simpa using ht i 0 l (by omega) y hy
  | succ j ih =>
    intro b hb t M hM ht x
    have he (z : Point d) : deriv (fun s => T.traceLift (b s) z) =
        fun s => T.traceLift (D.wallDt b s) z :=
      funext fun s => (T.traceLift_dt hb s z).deriv
    simp_rw [iteratedDeriv_succ',he]
    rw [show j+1+n+1 = j+n+1+1 by omega] at ht
    exact ih _ hb.dt t M hM (ht.dt hb) x

theorem traceLift_estimate (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ → Point d → Point d, D.WallFamily b →
      ∀ t M : ℝ, 0 ≤ M → D.WallTimeBound (k+1) b t M →
        SpaceTimeBound k (fun s => T.traceLift (b s)) t (C * M) := by
  choose C hC hc using T.traceLift_mixed
  refine ⟨∑ n ∈ Finset.range (k+1), C n,Finset.sum_nonneg (fun n _ => hC n),?_⟩
  intro b hb t M hM ht j n h x
  have hw : D.WallTimeBound (j+n+1) b t M :=
    fun i m l hl => ht i m l (by omega)
  exact (hc n j b hb t M hM hw x).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun m _ => hC m) (Finset.mem_range.mpr (by omega))) hM)

/-- One choice of lifting works simultaneously at every order, for every
smooth tangential signal, uniformly in the length of its time interval. -/
theorem traceLift_spec :
    (∀ b : ℝ → Point d → Point d, D.WallFamily b →
      (∀ t y, y ∈ frontier D.carrier → ⟪D.normal y,b t y⟫ = 0) →
      ContDiff ℝ ∞ (fun z : ℝ × Point d => T.traceLift (b z.1) z.2) ∧
      ∀ t, HasCompactSupport (T.traceLift (b t)) ∧
        EqOn (T.traceLift (b t)) (b t) (frontier D.carrier) ∧
        ∀ x, Piola.div (T.traceLift (b t)) x = 0) ∧
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ → Point d → Point d, D.WallFamily b →
      ∀ t M : ℝ, 0 ≤ M → D.WallTimeBound (k+1) b t M →
        SpaceTimeBound k (fun s => T.traceLift (b s)) t (C * M) := by
  refine ⟨?_,T.traceLift_estimate⟩
  intro b hb ht
  exact ⟨T.traceLift_family hb,fun t => ⟨T.traceLift_compact _,fun _ hy =>
    T.traceLift_wall _ hy,T.traceLift_div (hb.spatial t) (ht t)⟩⟩

end TubeWidth
end NavierStokes.Domain
