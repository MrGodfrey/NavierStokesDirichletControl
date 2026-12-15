module

public import NavierStokes.Stokes.TransportComponent

/-! # Assemble scalar jets into an ambient vector jet -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d)

def packJet (z : Fin d → D.Jet ℝ) : D.Jet (Point d) :=
  WithLp.toLp 2 (D.vectorize (WithLp.toLp 2 fun i => (z i).fst),
    WithLp.toLp 2 fun j => D.vectorize (WithLp.toLp 2 fun i => (z i).snd j))

theorem packJet_continuous : Continuous D.packJet := by
  apply (WithLp.prod_continuous_toLp 2 (D.Bulk (Point d)) (D.Derivs (Point d))).comp
  apply Continuous.prodMk
  · apply D.vectorize.continuous.comp
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d => D.Bulk ℝ)).comp
    exact continuous_pi fun i => (WithLp.continuous_fst 2 _ _).comp (continuous_apply i)
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin d => D.Velocity)).comp
    apply continuous_pi
    intro j
    apply D.vectorize.continuous.comp
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d => D.Bulk ℝ)).comp
    exact continuous_pi fun i => (PiLp.continuous_apply 2 _ j).comp
      ((WithLp.continuous_snd 2 _ _).comp (continuous_apply i))

theorem packJet_component (z : Fin d → D.Jet ℝ) (i : Fin d) :
    D.componentJet i (D.packJet z) = z i := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (D.component_vectorize (WithLp.toLp 2 fun k => (z k).fst) i)
    (PiLp.ext fun j => D.component_vectorize (WithLp.toLp 2 fun k => (z k).snd j) i)

theorem represents_components {z : D.Jet (Point d)} {f : Point d → Point d}
    (hf : ContDiff ℝ ∞ f)
    (h : ∀ i, D.Represents (D.componentJet i z) (fun x => f x i)) :
    D.Represents z f := by
  refine ⟨hf,?_,fun j => ?_⟩
  · filter_upwards [eventually_all.mpr (fun i => (h i).2.1),
      eventually_all.mpr (fun i => D.componentBulk_ae i z.fst)] with x hx hy
    apply PiLp.ext
    intro i
    exact (hy i).symm.trans (hx i)
  · filter_upwards [eventually_all.mpr (fun i => (h i).2.2 j),
      eventually_all.mpr (fun i => D.componentBulk_ae i (z.snd j))] with x hx hy
    apply PiLp.ext
    intro i
    let e := EuclideanSpace.proj (𝕜 := ℝ) i
    have he : D.componentBulk i (z.snd j) x = fderiv ℝ (e ∘ f) x (axis j) := hx i
    rw [fderiv_comp x e.differentiableAt (hf.differentiable (by simp) x),e.fderiv] at he
    exact (hy i).symm.trans he

theorem vector_jet_exists {f : Point d → Point d} (hf : ContDiff ℝ ∞ f) :
    ∃ z, D.Represents z f := by
  have h (i : Fin d) : ContDiff ℝ ∞ (fun x => f x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf
  choose z hz using fun i => TangentOperator.jet_exists D (h i)
  exact ⟨D.packJet z,D.represents_components hf (fun i => by rw [D.packJet_component]; exact hz i)⟩

theorem dirichlet_ext {u v : D.H10Graph} (h : u.val.fst = v.val.fst) : u = v := by
  have hu := D.h10Graph_hasGrad u
  rw [h] at hu
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h (hu.unique (D.h10Graph_hasGrad v))))

theorem dirichlet_density (u : D.H10Graph) :
    ∃ w : ℕ → D.H10Graph, Tendsto w atTop (𝓝 u) ∧ ∀ n, ∃ f, D.Represents (w n).val f ∧
      HasCompactSupport f ∧ tsupport f ⊆ D.carrier := by
  have h : u.val ∈ closure (D.compactJets (Point d)) := u.property
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp h
  exact ⟨fun n => ⟨z n,subset_closure (hz n)⟩,tendsto_subtype_rng.mpr ht,hz⟩

end NavierStokes.Domain
