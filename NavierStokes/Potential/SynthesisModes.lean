module

public import NavierStokes.Potential.SynthesisJets
public import NavierStokes.Potential.MotionPotential

/-! # Realizing approximating time curves by controlled harmonic potentials -/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff Distributions RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

open Potential Synthesis

variable {d : ℕ} {D : Domain d} {I : Set ℝ} {B : Set (Point d)}

/-- A time-compact field satisfying (pot), with an associated time-compact
choice of its exterior potential. -/
structure WallMode (D : Domain d) (B : Set (Point d)) (I : Set ℝ) where
  U : ℝ → Point d → Point d
  F : ℝ → Point d → ℝ
  generated : D.Generated B U
  potential : D.TimePotential B U F
  support : tsupport U ⊆ I
  scalar_support : tsupport F ⊆ I

namespace WallMode

def zero : D.WallMode B I where
  U := 0
  F := 0
  generated := .zero
  potential := ⟨contDiffOn_const,fun t x _ => by simp [gradientWithin]⟩
  support := by simp
  scalar_support := by simp

def add (P Q : D.WallMode B I) : D.WallMode B I where
  U := P.U + Q.U
  F := P.F + Q.F
  generated := P.generated.add Q.generated
  potential := P.potential.add Q.potential
  support := (tsupport_add _ _).trans (union_subset P.support Q.support)
  scalar_support := (tsupport_add _ _).trans (union_subset P.scalar_support Q.scalar_support)

def scale (P : D.WallMode B I) (c : ℝ) : D.WallMode B I where
  U := fun t => c • P.U t
  F := fun t => c • P.F t
  generated := P.generated.changeTime contDiff_const contDiff_id
  potential := P.potential.changeTime contDiff_const contDiff_id
  support := (tsupport_smul_subset_right (fun _ => c) P.U).trans P.support
  scalar_support := (tsupport_smul_subset_right (fun _ => c) P.F).trans P.scalar_support

theorem trace (P : D.WallMode B I) (hB : D.IsInteriorControl B)
    (t : ℝ) {x : Point d} (hx : x ∈ frontier D.carrier) (i : Fin d) :
    P.U t x i = D.wallDiff i (P.F t) x := by
  have hxb : x ∉ B := fun h => hx.2 (D.isOpen.interior_eq.symm ▸ hB.2.2 h)
  have he := P.potential.gradient t ⟨frontier_subset_closure hx,hxb⟩
  have hz := (P.generated.spatial t).tangent x hx
  rw [wallDiff,← inner_gradientWithin_left,← he,wallAxis,D.normalExtension_eq hx,inner_sub_right,
    real_inner_smul_right,real_inner_comm (D.normal x) _,hz,mul_zero,sub_zero]
  simp [axis,EuclideanSpace.inner_single_right]

end WallMode

variable [NeZero d] {k : ℕ}

theorem controlled_mode {c : Point d} {r : ℝ} (hr : 0 < r)
    (hb : ball c r ⊆ B) (hB : D.IsInteriorControl B)
    {u : D.WallJetSpace k} (hu : u ∈ D.controlledWall (ball c r) k)
    {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hs : tsupport α ⊆ I) :
    ∃ P : D.WallMode B I, ∀ t, D.wallJets k (P.F t) = α t • u := by
  obtain ⟨ψ,hψ,w,rfl⟩ := hu
  obtain ⟨hψs,hψm⟩ := (mem_sourceSpace _).mp hψ
  obtain ⟨A,hA,he⟩ := D.corrected_potential hr (hb.trans hB.2.2) ψ hψs hψm
  let φ := D.testPotential ψ + (fun _ => w)
  have hf : ContDiffOn ℝ ∞ φ (closure D.carrier) :=
    (D.testPotential_smooth ψ).1.add contDiffOn_const
  have hgrad : EqOn A (gradientWithin φ (closure D.carrier)) (closure D.carrier \ B) := by
    intro x hx
    rw [he (fun h => hx.2 (hb h)),testVelocity,gradientWithin,gradientWithin]
    unfold φ
    rw [fderivWithin_add (D.uniqueDiffOn_closure x hx.1)
      ((D.testPotential_smooth ψ).1.differentiableOn (by simp) x hx.1)
      (differentiableWithinAt_const _)]
    simp
  have hp : D.TimePotential B (fun _ => A) (fun _ => φ) :=
    ⟨hf.comp contDiffOn_snd (fun _ hx => hx.2),fun _ => hgrad⟩
  have hg : D.IsPotential B A := ⟨hA.smooth,hA.div,hA.tangent,φ,hf,hgrad⟩
  let P : D.WallMode B I := ⟨fun t => α t • A,fun t => α t • φ,
    .pulse hα hg,hp.changeTime hα contDiff_id,(tsupport_smul_subset_left α (fun _ => A)).trans hs,
    (tsupport_smul_subset_left α (fun _ => φ)).trans hs⟩
  refine ⟨P,?_⟩
  intro t
  change D.wallJets k (α t • φ) = _
  rw [wallJets_smul hf,D.wallTest_apply,← wallJets_add (D.testPotential_smooth ψ).1
    (contDiffOn_const (c := w))]

theorem separated_mode {c : Point d} {r : ℝ} (hr : 0 < r)
    (hb : ball c r ⊆ B) (hB : D.IsInteriorControl B)
    {f : ℝ → D.WallJetSpace k} (h : Separated (D.controlledWall (ball c r) k) I f) :
    ∃ P : D.WallMode B I, ∀ t, D.wallJets k (P.F t) = f t := by
  induction h with
  | zero => exact ⟨.zero,fun _ => D.wallJets_zero k⟩
  | term hα hs hu => exact controlled_mode hr hb hB hu hα hs
  | add _ _ h₁ h₂ =>
    obtain ⟨P,hP⟩ := h₁
    obtain ⟨Q,hQ⟩ := h₂
    refine ⟨P.add Q,?_⟩
    intro t
    exact (wallJets_add (P.potential.spatial t) (Q.potential.spatial t) k).trans
      (congrArg₂ (· + ·) (hP t) (hQ t))

theorem time_runge_wall (hB : D.IsInteriorControl B) {a b : ℝ} (hab : a < b)
    {F : ℝ → Point d → ℝ} (hf : D.ScalarFamily F) (hs : tsupport F ⊆ Ioo a b)
    (k j : ℕ) :
    ∃ P : ℕ → D.WallMode B (Ioo a b), TimeLimit (Icc a b) j
      (fun n t => D.wallJets k ((P n).F t)) (fun t => D.wallJets k (F t)) := by
  obtain ⟨c,hc⟩ := hB.1
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hB.2.1 c hc
  have hC : D.IsInteriorControl (ball c r) :=
    ⟨⟨c,mem_ball_self hr⟩,isOpen_ball,hb.trans hB.2.2⟩
  have hm (t) := D.wallCk_le_controlled hC k (wallJets_mem (hf.spatial t) k)
  have ht : tsupport (fun t => D.wallJets k (F t)) ⊆ tsupport F := by
    apply closure_mono
    intro t ht h0
    exact ht ((congrArg (D.wallJets k) h0).trans (D.wallJets_zero k))
  obtain ⟨G,hG,hl⟩ := time_approx_compact (hf.jets_smooth k) hm hab (ht.trans hs) j
  choose P hP using fun n => separated_mode hr hb hB (hG n)
  exact ⟨P,by simpa only [hP] using hl⟩

end NavierStokes.Domain
