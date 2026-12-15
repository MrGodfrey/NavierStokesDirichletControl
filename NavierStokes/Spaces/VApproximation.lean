module

public import NavierStokes.Spaces.VSequence

/-!
# Approximation of velocities and all first derivatives on one sequence

A smooth compactly supported solenoidal jet contains the velocity and
all spatial derivatives of a single pointwise divergence-free field.
-/

@[expose] public section

open Set MeasureTheory Filter Metric
open scoped ContDiff RealInnerProductSpace Pointwise Topology

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d}

def smoothSolenoidalJets (D : Domain d) : Submodule ℝ (D.Jet (Point d)) :=
  D.VGraph ⊓ D.smoothSolenoidal.comap (WithLp.fstₗ 2 ℝ D.Velocity (D.Derivs (Point d)))

theorem mem_smoothSolenoidalJets_iff (D : Domain d) (z : D.Jet (Point d)) :
    z ∈ D.smoothSolenoidalJets ↔ ∃ f : Point d → Point d, D.Represents z f ∧
      HasCompactSupport f ∧ tsupport f ⊆ D.carrier ∧
      ∀ x, (∑ i, fderiv ℝ (fun y => f y i) x (axis i)) = 0 := by
  change z ∈ D.VGraph ∧ z.fst ∈ D.smoothSolenoidal ↔ _
  rw [D.mem_VGraph_iff]
  constructor
  · rintro ⟨⟨_,hz⟩,f,hf,hc,hs,hu,hd⟩
    have hm (i : Fin d) : MemLp (fun x => fderiv ℝ f x (axis i)) 2 D.bulk :=
      D.continuous_mem_bulk ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
    let g : D.Derivs (Point d) := WithLp.toLp 2 (fun i => (hm i).toLp _)
    have hr : D.Represents (WithLp.toLp 2 (z.fst,g)) f := ⟨hf,hu,fun i => (hm i).coeFn_toLp⟩
    have he : z.snd = g := hz.unique hr.hasGrad
    refine ⟨f,⟨hf,hu,fun i => ?_⟩,hc,hs,hd⟩
    rw [he]
    exact (hm i).coeFn_toLp
  · rintro ⟨f,hr,hc,hs,hd⟩
    have hu : z.fst ∈ D.smoothSolenoidal := ⟨f,hr.1,hc,hs,hr.2.1,hd⟩
    exact ⟨⟨D.smoothSolenoidal_subset_V hu,hr.hasGrad⟩,hu⟩

namespace InwardFlow.Approx

variable [NeZero d] {F : D.InwardFlow} (S : F.Approx)

def jet (z : D.Jet (Point d)) (n : ℕ) : D.Jet (Point d) :=
  WithLp.toLp 2 (S.op n (D.pushVelocity z.fst (F.phi_smooth (S.δ n))),
    WithLp.toLp 2 fun j => S.op n (F.derivativeInput z j (S.regular n)))

theorem jet_represents {z : D.Jet (Point d)}
    (hz : z ∈ closure (D.compactJets (Point d))) (n : ℕ) :
    D.Represents (S.jet z n)
      (D.smoothPush z.fst (F.phi (S.δ n)) (standardKernel d (S.hε n)).weight) := by
  let k := standardKernel d (S.hε n)
  let hΦ := F.phi_smooth (S.δ n)
  refine ⟨D.smoothPush_contDiff z.fst hΦ k.smooth,?_,fun j => ?_⟩
  · exact (D.schurOperator_ae _ hΦ.continuous (S.anti n) (S.hε n)).trans
      (ae_of_all _ fun y =>
        (D.smoothPush_eq z.fst (D.pushVelocity_ae z.fst hΦ) k.weight y).symm)
  · exact (D.schurOperator_ae _ hΦ.continuous (S.anti n) (S.hε n)).trans
      (ae_of_all _ fun y => (F.derivative_formula hz (S.regular n) k.smooth j y).symm)

theorem jet_mem {z : D.Jet (Point d)} (hz : z ∈ D.VGraph) (n : ℕ) :
    S.jet z n ∈ D.smoothSolenoidalJets := by
  let k := standardKernel d (S.hε n)
  let hΦ := F.phi_smooth (S.δ n)
  apply (D.mem_smoothSolenoidalJets_iff _).mpr
  exact ⟨_, S.jet_represents hz.1.2 n, D.smoothPush_compact z.fst hΦ k.compact,
    (D.smoothPush_support z.fst hΦ k.compact).trans (S.inside n),
    D.smoothPush_div z.fst hΦ k.smooth hz.2⟩

theorem jet_weak (z v : D.Jet (Point d)) :
    Tendsto (fun n => ⟪v,S.jet z n⟫) atTop (𝓝 ⟪v,z⟫) := by
  have hi (w : D.Jet (Point d)) : ⟪v,w⟫ = ⟪v.fst,w.fst⟫ + ∑ i, ⟪v.snd i,w.snd i⟫ := by
    rw [← PiLp.inner_apply]
    rfl
  simp only [hi]
  refine (S.op_weak v.fst (F.pushVelocity_tendsto S.small z.fst)).add ?_
  exact tendsto_finsetSum _ fun i _ =>
    S.op_weak (v.snd i) (F.derivativeInput_tendsto z i S.small S.regular)

end InwardFlow.Approx

end NavierStokes.Domain
