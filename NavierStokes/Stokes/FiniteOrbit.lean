module

public import NavierStokes.Stokes.FiniteLoad
public import NavierStokes.Stokes.FiniteVelocity
public import NavierStokes.Stokes.NormalJet

/-! # Convergence of the mixed Stokes solution jets under Sobolev approximation -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter NavierStokes.Stress
open scoped ContDiff Topology

namespace NavierStokes.Domain

open High

variable {d : ℕ} {D : Domain d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace Motion

variable (M : D.Motion P)

def jacobianWeight : Weight P d := ⟨M.J,M.smooth_J⟩

theorem weighted_density (g : Coeff d) (p : P) :
    M.weighted M.jacobianWeight g p = M.density (Smooth.regular g) p := by
  apply Lp.ext
  refine (M.weighted_ae _ _ _).trans ?_
  unfold density weight
  filter_upwards [D.mulFamily_ae M.smooth_J p (D.family (M.smooth_value (Smooth.regular g)) p),
    D.family_ae (M.smooth_value (Smooth.regular g)) p] with x hx hy
  rw [hx,hy]
  rfl

variable [NeZero d] {k : ℕ} {g : ℕ → Fin d → Coeff d}

theorem smoothLoad_jets (h : ∀ i, D.WordLimit k (fun m => g m i)) :
    JetConverges (k+1) (fun m => M.smoothLoad (fun i => Smooth.regular (g m i))) := by
  have hj := JetConverges.sum (s := Finset.univ)
    (W := fun i m => M.weightedColumn i M.jacobianWeight (g m i))
    (fun i _ => M.weightedColumn_jets i _ (h i))
  apply hj.congr
  intro m
  refine Eventually.of_forall fun p => ?_
  simp only [weightedColumn,M.weighted_density,smoothLoad]

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 500000 in
theorem solution_jets {f : ℕ → D.Velocity}
    (h : ∀ i, D.WordLimit k (fun m => g m i))
    (he : ∀ m i, ⇑(D.componentBulk i (f m)) =ᵐ[D.bulk] (g m i).val) :
    ∃ w : ℕ → P → D.StokesX, JetConverges (k+1) w ∧
      ∀ m, M.PairTransport (D.stokesSolve (f m)) (w m) := by
  refine ⟨_,(M.smoothLoad_jets h).applyFamily M.inverse_saddle_smooth,fun m => ?_⟩
  filter_upwards [M.eventually_reparam,M.eventually_chain,M.eventually_saddle] with p hp hi ht
  obtain ⟨A,ha,hj⟩ := hp
  refine ⟨A,ha,hj,?_⟩
  rw [← M.smooth_solution_pull (fun i => Smooth.regular (g m i)) (he m) ha hj hi,
    ht.inverse_apply_self]

end Motion

end NavierStokes.Domain
