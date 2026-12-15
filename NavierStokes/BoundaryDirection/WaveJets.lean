module

public import NavierStokes.BoundaryDirection.SurfaceJet
public import NavierStokes.NormalWave.ProjectionCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dimension-independent operations on the active amplitudes -/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Domain Linear NormalWave

variable {d : ℕ} {D : Domain d} {J : Set ℝ} {k n : ℕ} {A B : ℝ}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : SpaceTime d → E} {u : SpaceTime d → ℝ}

structure Active (D : Domain d) (J : Set ℝ) (k : ℕ)
    (f : SpaceTime d → E) (B : ℝ) : Prop extends Envelope D k f B where
  off : Quiet D J f

namespace Active

theorem lower (h : Active D J k f B) (hn : n ≤ k) : Active D J n f B :=
  ⟨h.toEnvelope.lower hn,h.off⟩

theorem mono (h : Active D J k f A) (hle : A ≤ B) : Active D J k f B :=
  ⟨h.toEnvelope.mono hle,h.off⟩

theorem add (h : Active D J k f A) (w : Active D J k g B) :
    Active D J k (fun z => f z + g z) (A+B) :=
  ⟨h.toEnvelope.add w.toEnvelope,fun t ht x hx => by rw [h.off t ht x hx,w.off t ht x hx,add_zero]⟩

theorem scale (h : Active D J k f A) (c : ℝ) :
    Active D J k (fun z => c • f z) (‖c‖*A) :=
  ⟨⟨contDiff_const.smul h.smooth,fun z hz => jet_scale h.smooth.contDiffAt (h.bound z hz) c⟩,
    fun t ht x hx => by rw [h.off t ht x hx,smul_zero]⟩

theorem neg (h : Active D J k f A) : Active D J k (fun z => -f z) A := by
  simpa only [neg_smul,one_smul,norm_neg,norm_one,one_mul] using h.scale (-1)

theorem weight (h : Active D J k u A) (w : Envelope D k f B) :
    Active D J k (fun z => u z • f z)
      (‖ContinuousLinearMap.lsmul ℝ ℝ (E := E)‖ * (2^k*A*B)) :=
  ⟨⟨h.smooth.smul w.smooth,fun z hz => (h.bound z hz).bilinear (w.bound z hz)
    h.smooth.contDiffOn w.smooth.contDiffOn isOpen_univ (mem_univ _)
    (ContinuousLinearMap.lsmul ℝ ℝ)⟩,fun t ht x hx => by rw [h.off t ht x hx,zero_smul]⟩

theorem apply {L : SpaceTime d → E →L[ℝ] F} (h : Active D J k f A)
    (w : Envelope D k L B) : Active D J k (fun z => L z (f z)) (2^k*B*A) :=
  ⟨⟨w.smooth.clm_apply h.smooth,fun z hz => (w.bound z hz).clm_apply (h.bound z hz)
    w.smooth.contDiffOn h.smooth.contDiffOn isOpen_univ (mem_univ _)⟩,
      fun t ht x hx => by rw [h.off t ht x hx,map_zero]⟩

theorem gradient (h : Active D J (k+1) u A) : Active D J k (gradField u) (d*A) :=
  ⟨h.toEnvelope.gradient,h.off.gradient h.smooth⟩

end Active

namespace Driver

variable {K : Set (Point d)} {v : Driver D J K}

theorem Bound.scalar (h : v.Bound k B) : Active D J k v.F B :=
  ⟨⟨v.regular,fun z _ => h.1 z⟩,fun t ht x _ => v.vanish t ht x⟩

theorem Bound.potential (h : v.Bound k B) : Active D J k v.p B := ⟨⟨v.smooth,h.2⟩,v.off⟩

theorem Bound.velocity (h : v.Bound (k+1) B) :
    Active D J k v.velocity.uncurry (d*B) := h.potential.gradient

theorem layer_bound (D : Domain d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Set ℝ} {K : Set (Point d)} {v : Driver D J K}
      {B : ℝ}, v.Bound (k+1) B → Active D J k v.layer.uncurry (C*B) := by
  obtain ⟨L,hL,hl⟩ := static_jets D.compact_closure D.normalExtension_smooth k
  have hs : Envelope D k (fun z : SpaceTime d => D.normalExtension z.2) L :=
    ⟨D.normalExtension_smooth.comp contDiff_snd,hl⟩
  refine ⟨d+‖ContinuousLinearMap.lsmul ℝ ℝ (E := Point d)‖*2^k*L,by positivity,?_⟩
  intro J K v B h
  refine (h.velocity.add ((h.scalar.lower (Nat.le_succ k)).weight hs)).neg.mono ?_
  exact le_of_eq (by ring)

end Driver
end NavierStokes.BoundaryDirection
