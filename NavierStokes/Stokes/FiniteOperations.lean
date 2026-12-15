module

public import NavierStokes.Stokes.FiniteJet

/-! # Linear substitution, finite sums and the parameter-dependent product rule -/

@[expose] public section
noncomputable section

open Filter
open scoped ContDiff Topology

namespace NavierStokes.Domain.JetConverges

variable {P Q X Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} {w : ℕ → P → X}

theorem precomp (h : JetConverges n w) (L : Q →L[ℝ] P) :
    JetConverges n (fun m q => w m (L q)) := by
  induction n generalizing w with
  | zero =>
    obtain ⟨x,hx⟩ := h.base
    exact zero (fun m => ((show ContDiffAt ℝ ∞ (w m) (L 0) by rw [map_zero];exact h.smooth m).comp
      0 L.contDiff.contDiffAt)) (z := x) (by simpa)
  | succ n ih =>
    refine succ (fun m => (show ContDiffAt ℝ ∞ (w m) (L 0) by rw [map_zero];exact h.smooth m).comp
      0 L.contDiff.contDiffAt) (by simpa using h.base) ?_
    intro v
    apply (ih (h.step (L v))).congr
    intro m
    have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [ht.eventually (((h.smooth m).of_le (show 1 ≤ ∞ by simp)).eventually
      (by simp))] with q hq
    rw [fderiv_fun_comp q (hq.differentiableAt (by simp)) L.differentiableAt,L.fderiv]
    rfl

theorem applyFamily (h : JetConverges n w) {A : P → X →L[ℝ] Y}
    (ha : ContDiffAt ℝ ∞ A 0) :
    JetConverges n (fun m p => A p (w m p)) := by
  induction n generalizing A w with
  | zero =>
    obtain ⟨x,hx⟩ := h.base
    exact zero (fun m => ha.clm_apply (h.smooth m)) (((A 0).continuous.tendsto _).comp hx)
  | succ n ih =>
    obtain ⟨x,hx⟩ := h.base
    refine succ (fun m => ha.clm_apply (h.smooth m)) ⟨_,((A 0).continuous.tendsto _).comp hx⟩ ?_
    intro v
    have hd : ContDiffAt ℝ ∞ (fun p => fderiv ℝ A p v) 0 :=
      (ha.fderiv_right (by simp)).clm_apply contDiffAt_const
    apply ((ih (h.step v) ha).add (ih h.lower hd)).congr
    intro m
    filter_upwards [(ha.of_le (show 1 ≤ ∞ by simp)).eventually (by simp),
      ((h.smooth m).of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with p hp hw
    rw [fderiv_clm_apply (hp.differentiableAt (by simp)) (hw.differentiableAt (by simp))]
    rfl

theorem postcomp (h : JetConverges n w) (L : X →L[ℝ] Y) :
    JetConverges n (fun m p => L (w m p)) :=
  h.applyFamily (A := fun _ => L) contDiffAt_const

theorem constant (n : ℕ) (x : X) : JetConverges n (fun _ (_ : P) => x) := by
  induction n generalizing x with
  | zero => exact zero (fun _ => contDiffAt_const) tendsto_const_nhds
  | succ n ih =>
    refine succ (fun _ => contDiffAt_const) ⟨_,tendsto_const_nhds⟩ (fun v => ?_)
    simp only [fderiv_fun_const]
    exact ih 0

theorem sum {ι : Type*} {W : ι → ℕ → P → X} {s : Finset ι}
    (h : ∀ i ∈ s, JetConverges n (W i)) :
    JetConverges n (fun m p => ∑ i ∈ s, W i m p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constant (P := P) n (0 : X))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end NavierStokes.Domain.JetConverges
