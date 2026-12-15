module

public import NavierStokes.Potential.SynthesisModes
public import NavierStokes.Potential.SynthesisLimit

/-! # Mixed time and tangential derivative convergence -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff BoundedContinuousFunction

noncomputable section

namespace NavierStokes.Domain

open Synthesis

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {k j : ℕ}
  {f g : ℝ → Point d → ℝ} {F G : ℕ → ℝ → Point d → ℝ}

def traceWord (D : Domain d) (l : List (Fin d)) (f : ℝ → Point d → ℝ)
    (t : ℝ) : ↥(frontier D.carrier) →ᵇ ℝ :=
  D.wallJets l.length (f t) ⟨l,Nat.le_refl l.length⟩

theorem traceWord_apply (hf : D.ScalarFamily f) (l : List (Fin d)) (t : ℝ)
    (x : frontier D.carrier) : D.traceWord l f t x = D.wallWord l (f t) x :=
  wallJets_apply (hf.spatial t) l.length ⟨l,Nat.le_refl l.length⟩ x

def tangential (D : Domain d) (i : Fin d) (f : ℝ → Point d → ℝ) :
    ℝ → Point d → ℝ := fun t => D.wallDiff i (f t)

theorem ScalarFamily.add (h : D.ScalarFamily f) (h' : D.ScalarFamily g) :
    D.ScalarFamily (f+g) := h.smooth.add h'.smooth

theorem ScalarFamily.mul (h : D.ScalarFamily f) (h' : D.ScalarFamily g) :
    D.ScalarFamily (f*g) := h.smooth.mul h'.smooth

theorem ScalarFamily.const (D : Domain d) (c : ℝ) : D.ScalarFamily (fun _ _ => c) :=
  contDiffOn_const

structure WallLimit (D : Domain d) (I : Set ℝ) (k j : ℕ)
    (F : ℕ → ℝ → Point d → ℝ) (f : ℝ → Point d → ℝ) : Prop where
  smooth : D.ScalarFamily f
  seq : ∀ n, D.ScalarFamily (F n)
  conv : ∀ l : List (Fin d), l.length ≤ k →
    TimeLimit I j (fun n => D.traceWord l (F n)) (D.traceWord l f)

namespace WallLimit

theorem of_jets (hf : D.ScalarFamily f) (hF : ∀ n, D.ScalarFamily (F n))
    (h : TimeLimit I j (fun n t => D.wallJets k (F n t)) (fun t => D.wallJets k (f t))) :
    D.WallLimit I k j F f := by
  refine ⟨hf,hF,?_⟩
  intro l hl
  let L : D.WallJetSpace k →L[ℝ] (↥(frontier D.carrier) →ᵇ ℝ) :=
    ContinuousLinearMap.proj (⟨l,hl⟩ : High.Words d k)
  have he {u : ℝ → Point d → ℝ} (hu : D.ScalarFamily u) :
      D.traceWord l u = L ∘ (fun t => D.wallJets k (u t)) := by
    funext t
    ext x
    rw [traceWord_apply hu]
    exact (wallJets_apply (hu.spatial t) k ⟨l,hl⟩ x).symm
  simp_rw [he hf,fun n => he (hF n)]
  exact h.map L

theorem const (hf : D.ScalarFamily f) : D.WallLimit I k j (fun _ => f) f :=
  of_jets hf (fun _ => hf) (TimeLimit.const (hf.jets_smooth k))

theorem lower (h : D.WallLimit I (k+1) j F f) : D.WallLimit I k j F f :=
  ⟨h.smooth,h.seq,fun l hl => h.conv l (Nat.le_succ_of_le hl)⟩

theorem trace_congr (h : D.WallLimit I k j F f)
    (hg : D.ScalarFamily g) (hG : ∀ n, D.ScalarFamily (G n))
    (he : ∀ t, EqOn (f t) (g t) (frontier D.carrier))
    (hE : ∀ n t, EqOn (F n t) (G n t) (frontier D.carrier)) :
    D.WallLimit I k j G g := by
  refine ⟨hg,hG,?_⟩
  intro l hl
  have eq {u v : ℝ → Point d → ℝ} (hu : D.ScalarFamily u) (hv : D.ScalarFamily v)
      (h : ∀ t, EqOn (u t) (v t) (frontier D.carrier)) :
      D.traceWord l u = D.traceWord l v := by
    funext t
    rw [traceWord,wallJets_congr (hu.spatial t) (hv.spatial t) (h t)]
    rfl
  simp_rw [← eq h.smooth hg he,fun n => (eq (h.seq n) (hG n) (hE n)).symm]
  exact h.conv l hl

theorem diff (h : D.WallLimit I (k+1) j F f) (i : Fin d) :
    D.WallLimit I k j (fun n => D.tangential i (F n)) (D.tangential i f) := by
  refine ⟨h.smooth.diff i,fun n => (h.seq n).diff i,?_⟩
  intro l hl
  have e {u : ℝ → Point d → ℝ} (hu : D.ScalarFamily u) :
      D.traceWord l (D.tangential i u) = D.traceWord (i::l) u := by
    funext t
    ext x
    rw [traceWord_apply (f := D.tangential i u) (hu.diff i),traceWord_apply hu]
    rfl
  simp_rw [e h.smooth,fun n => e (h.seq n)]
  exact h.conv (i::l) (Nat.succ_le_succ hl)

theorem add (h : D.WallLimit I k j F f) (h' : D.WallLimit I k j G g) :
    D.WallLimit I k j (F+G) (f+g) := by
  refine ⟨h.smooth.add h'.smooth,fun n => (h.seq n).add (h'.seq n),?_⟩
  intro l hl
  have e {u v : ℝ → Point d → ℝ} (hu : D.ScalarFamily u) (hv : D.ScalarFamily v) :
      D.traceWord l (u+v) = D.traceWord l u + D.traceWord l v := by
    funext t
    rw [traceWord,Pi.add_apply,wallJets_add (hu.spatial t) (hv.spatial t)]
    rfl
  simp_rw [Pi.add_apply,e h.smooth h'.smooth,fun n => e (h.seq n) (h'.seq n)]
  exact (h.conv l hl).add (h'.conv l hl)

theorem sum {ι : Type*} {u : ι → ℝ → Point d → ℝ} {U : ι → ℕ → ℝ → Point d → ℝ}
    (s : Finset ι) (h : ∀ i, D.WallLimit I k j (U i) (u i)) :
    D.WallLimit I k j (fun n => ∑ i ∈ s, U i n) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const (ScalarFamily.const D 0)
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

end WallLimit
end NavierStokes.Domain
