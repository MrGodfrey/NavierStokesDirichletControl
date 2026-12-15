module

public import NavierStokes.Stokes.TransportRegularity

/-! # Limits of finite directional jets at the identity

Only the values of each derivative at the base point need to converge.
The maps themselves are smooth germs but the limit need not be smooth.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain

variable {P Q X Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def JetLimit : ℕ → (ℕ → P → X) → Prop
  | 0, w => ∃ z, Tendsto (fun m => w m 0) atTop (𝓝 z)
  | n+1, w => (∃ z, Tendsto (fun m => w m 0) atTop (𝓝 z)) ∧
      ∀ v : P, JetLimit n (fun m p => fderiv ℝ (w m) p v)

structure JetConverges (n : ℕ) (w : ℕ → P → X) : Prop where
  smooth : ∀ m, ContDiffAt ℝ ∞ (w m) 0
  jets : JetLimit n w

namespace JetConverges

variable {n : ℕ} {w u : ℕ → P → X}

theorem base (h : JetConverges n w) : ∃ z, Tendsto (fun m => w m 0) atTop (𝓝 z) := by
  cases n with
  | zero => exact h.jets
  | succ n =>
    have hj := h.jets
    rw [JetLimit] at hj
    exact hj.1

theorem step (h : JetConverges (n+1) w) (v : P) :
    JetConverges n (fun m p => fderiv ℝ (w m) p v) := by
  have hj := h.jets
  rw [JetLimit] at hj
  exact ⟨fun m => ((h.smooth m).fderiv_right (by simp)).clm_apply contDiffAt_const,hj.2 v⟩

theorem succ (hs : ∀ m, ContDiffAt ℝ ∞ (w m) 0)
    (hb : ∃ z, Tendsto (fun m => w m 0) atTop (𝓝 z))
    (hd : ∀ v : P, JetConverges n (fun m p => fderiv ℝ (w m) p v)) :
    JetConverges (n+1) w :=
  ⟨hs,by rw [JetLimit]; exact ⟨hb,fun v => (hd v).jets⟩⟩

theorem zero (hs : ∀ m, ContDiffAt ℝ ∞ (w m) 0)
    {z} (hb : Tendsto (fun m => w m 0) atTop (𝓝 z)) : JetConverges 0 w :=
  ⟨hs,by rw [JetLimit]; exact ⟨z,hb⟩⟩

theorem lower (h : JetConverges (n+1) w) : JetConverges n w := by
  induction n generalizing w with
  | zero => exact ⟨h.smooth,h.base⟩
  | succ n ih => exact succ h.smooth h.base fun v => ih (h.step v)

theorem congr (h : JetConverges n w) (he : ∀ m, w m =ᶠ[𝓝 0] u m) : JetConverges n u := by
  induction n generalizing w u with
  | zero =>
    obtain ⟨z,hz⟩ := h.base
    exact zero (fun m => (h.smooth m).congr_of_eventuallyEq (he m).symm)
      (hz.congr' (Eventually.of_forall fun m => (he m).self_of_nhds))
  | succ n ih =>
    refine succ (fun m => (h.smooth m).congr_of_eventuallyEq (he m).symm) ?_ (fun v => ?_)
    · obtain ⟨z,hz⟩ := h.base
      exact ⟨z,hz.congr' (Eventually.of_forall fun m => (he m).self_of_nhds)⟩
    · exact ih (h.step v) fun m =>
        ((he m).fderiv (𝕜 := ℝ)).fun_comp (fun A => A v)

theorem add (h : JetConverges n w) (k : JetConverges n u) :
    JetConverges n (fun m p => w m p + u m p) := by
  induction n generalizing w u with
  | zero =>
    obtain ⟨z,hz⟩ := h.base
    obtain ⟨y,hy⟩ := k.base
    exact zero (fun m => (h.smooth m).add (k.smooth m)) (hz.add hy)
  | succ n ih =>
    obtain ⟨z,hz⟩ := h.base
    obtain ⟨y,hy⟩ := k.base
    refine succ (fun m => (h.smooth m).add (k.smooth m)) ⟨_,hz.add hy⟩ ?_
    intro v
    apply (ih (h.step v) (k.step v)).congr
    intro m
    filter_upwards [((h.smooth m).of_le (show 1 ≤ ∞ by simp)).eventually (by simp),
      ((k.smooth m).of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with p hw hu
    rw [fderiv_fun_add (hw.differentiableAt (by simp)) (hu.differentiableAt (by simp))]
    rfl

end JetConverges
end NavierStokes.Domain
