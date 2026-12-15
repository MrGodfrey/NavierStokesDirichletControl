module

public import NavierStokes.Layers.OuterIdentity
import Mathlib.Tactic.Positivity

/-! # Uniform estimates for arbitrary modal sums on the physical clock -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {J K : Type} {ε κ t θ : ℝ}


variable {D : Domain d} {δ : ℝ} {x : Point d} {E G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniform in space, slow time, and in the interval of small scales. -/
def OuterBound (D : Domain d) (ε : ℝ) (A : ℝ → ℝ → Point d → E) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ t ∈ Icc 0 ε, ∀ x ∈ D.carrier, ‖A δ t x‖ ≤ M

namespace OuterBound

variable {A B : ℝ → ℝ → Point d → E}

omit [NormedSpace ℝ E] in
theorem add (hA : OuterBound D ε A) (hB : OuterBound D ε B) :
    OuterBound D ε (fun δ t x => A δ t x + B δ t x) := by
  obtain ⟨M,hM,h⟩ := hA
  obtain ⟨N,hN,k⟩ := hB
  exact ⟨M+N,add_nonneg hM hN,fun δ hδ hδ' t ht x hx =>
    (norm_add_le _ _).trans (add_le_add (h δ hδ hδ' t ht x hx) (k δ hδ hδ' t ht x hx))⟩

omit [NormedSpace ℝ E] in
theorem sub (hA : OuterBound D ε A) (hB : OuterBound D ε B) :
    OuterBound D ε (fun δ t x => A δ t x - B δ t x) := by
  obtain ⟨M,hM,h⟩ := hA
  obtain ⟨N,hN,k⟩ := hB
  exact ⟨M+N,add_nonneg hM hN,fun δ hδ hδ' t ht x hx =>
    (norm_sub_le _ _).trans (add_le_add (h δ hδ hδ' t ht x hx) (k δ hδ hδ' t ht x hx))⟩

theorem scale (hA : OuterBound D ε A) :
    OuterBound D ε (fun δ t x => δ • A δ t x) := by
  obtain ⟨M,hM,h⟩ := hA
  refine ⟨M,hM,fun δ hδ hδ' t ht x hx => ?_⟩
  rw [norm_smul,Real.norm_of_nonneg hδ.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hδ').trans (h δ hδ hδ' t ht x hx)

theorem apply {L : ℝ → ℝ → Point d → E →L[ℝ] G} (hL : OuterBound D ε L)
    (hA : OuterBound D ε A) : OuterBound D ε (fun δ t x => L δ t x (A δ t x)) := by
  obtain ⟨M,hM,h⟩ := hL
  obtain ⟨N,hN,k⟩ := hA
  refine ⟨M*N,mul_nonneg hM hN,fun δ hδ hδ' t ht x hx => ?_⟩
  exact ((L δ t x).le_opNorm _).trans (mul_le_mul
    (h δ hδ hδ' t ht x hx) (k δ hδ hδ' t ht x hx) (norm_nonneg _) hM)

omit [NormedSpace ℝ E] in
theorem congr (hA : OuterBound D ε A)
    (he : ∀ δ t, ∀ x ∈ D.carrier, B δ t x = A δ t x) : OuterBound D ε B := by
  obtain ⟨M,hM,h⟩ := hA
  refine ⟨M,hM,fun δ hδ hδ' t ht x hx => ?_⟩
  rw [he δ t x hx]
  exact h δ hδ hδ' t ht x hx

omit [NormedSpace ℝ E] in
theorem constant {F : ℝ → Point d → E}
    (hF : ContinuousOn F.uncurry (univ ×ˢ closure D.carrier)) :
    OuterBound D ε (fun _ => F) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod D.compact_closure).exists_bound_of_continuousOn
    (hF.mono (prod_mono (subset_univ (Icc 0 ε)) (Subset.refl _)))
  exact ⟨max 0 M,le_max_left ..,fun _ _ _ t ht x hx =>
    (hM (t,x) ⟨ht,subset_closure hx⟩).trans (le_max_right ..)⟩

theorem modes [Fintype J] {g : J → ℝ → ℝ} {F : J → ℝ → Point d → E}
    (hg : ∀ i, Trig (g i))
    (hF : ∀ i, ContinuousOn (F i).uncurry (univ ×ˢ closure D.carrier)) :
    OuterBound D ε (runModes g F) := by
  choose M hM h using fun i => (hg i).bounded
  choose N hN k using fun i => constant (ε := ε) (F := F i) (hF i)
  refine ⟨∑ i, M i * N i,Finset.sum_nonneg fun i _ => mul_nonneg (hM i) (hN i),
    fun δ hδ hδ' t ht x hx => (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)⟩
  intro i _
  rw [norm_smul]
  exact mul_le_mul (h i _) (k i δ hδ hδ' t ht x hx) (norm_nonneg _) (hM i)

theorem slow [Fintype J] {g : J → ℝ → ℝ} {F : J → ℝ → Point d → E}
    (hg : ∀ i, Trig (g i)) (hF : ∀ i, ContDiff ℝ ∞ (F i).uncurry) :
    OuterBound D ε (slowRate g F) :=
  modes (F := fun i t x => deriv (fun s => F i s x) t) hg
    (fun i => (time_smooth (hF i)).continuous.continuousOn)

end OuterBound

theorem laplace_modes {A : J → Point d → Point d} (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (g : J → ℝ) (s : Finset J) (hx : x ∈ D.carrier) :
    D.vectorLaplace (fun y => ∑ i ∈ s, g i • A i y) x = ∑ i ∈ s, g i • D.vectorLaplace (A i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.vectorLaplace_eq _ hx]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : ContDiff ℝ ∞ (fun y => ∑ j ∈ s, g j • A j y) :=
      ContDiff.sum (fun j _ => (hA j).const_smul (g j))
    rw [← ih]
    exact D.vectorLaplace_smul_add (hA i).contDiffOn hs.contDiffOn (subset_closure hx) (g i)

structure OuterBounds (D : Domain d) (ε : ℝ) (A : Family d) : Prop where
  smooth : ∀ δ, ContDiff ℝ ∞ (A δ).uncurry
  value : OuterBound D ε A
  grad : OuterBound D ε (fun δ t x => fderiv ℝ (A δ t) x)
  lap : OuterBound D ε (fun δ t x => D.vectorLaplace (A δ t) x)

namespace OuterBounds

variable {A B : Family d} {U : Flow d}

theorem const (hU : ContDiff ℝ ∞ U.uncurry) : OuterBounds D ε (fun _ => U) :=
  ⟨fun _ => hU,OuterBound.constant hU.continuous.continuousOn,
   OuterBound.constant (F := fun t x => fderiv ℝ (U t) x)
     (spatial_smooth hU).continuous.continuousOn,
   OuterBound.constant (F := fun t x => D.vectorLaplace (U t) x)
     (D.vectorLaplace_joint hU.contDiffOn).continuousOn⟩

theorem modes [Fintype J] (a : FourierSum d J) : OuterBounds D ε a.run := by
  refine ⟨a.run_smooth,OuterBound.modes a.trig (fun i => (a.smooth i).continuous.continuousOn),?_,?_⟩
  · apply (OuterBound.modes (F := fun i t x => fderiv ℝ (a.F i t) x)
      a.trig (fun i => (spatial_smooth (a.smooth i)).continuous.continuousOn)).congr
    exact fun δ t x _ => a.eval_grad t (t/δ^2) x
  · apply (OuterBound.modes (F := fun i t x => D.vectorLaplace (a.F i t) x)
      a.trig (fun i => (D.vectorLaplace_joint (a.smooth i).contDiffOn).continuousOn)).congr
    exact fun δ t x hx => laplace_modes (A := fun i => a.F i t)
      (fun i => flow_slice (a.smooth i) t) (fun i => a.g i (t/δ^2)) _ hx

theorem add (h : OuterBounds D ε A) (k : OuterBounds D ε B) : OuterBounds D ε (A+B) := by
  refine ⟨fun δ => (h.smooth δ).add (k.smooth δ),h.value.add k.value,
    (h.grad.add k.grad).congr ?_,(h.lap.add k.lap).congr ?_⟩
  · exact fun δ t x _ => fderiv_add ((flow_slice (h.smooth δ) t).differentiable (by simp) x)
      ((flow_slice (k.smooth δ) t).differentiable (by simp) x)
  · intro δ t x hx
    simpa only [Pi.add_apply,one_smul] using D.vectorLaplace_smul_add (flow_slice (h.smooth δ) t).contDiffOn
      (flow_slice (k.smooth δ) t).contDiffOn (subset_closure hx) 1

theorem scale (h : OuterBounds D ε A) : OuterBounds D ε (fun δ => δ • A δ) := by
  refine ⟨fun δ => (h.smooth δ).const_smul δ,h.value.scale,
    h.grad.scale.congr ?_,h.lap.scale.congr ?_⟩
  · exact fun δ t x _ => fderiv_const_smul
      ((flow_slice (h.smooth δ) t).differentiable (by simp) x) δ
  · intro δ t x hx
    have he := D.vectorLaplace_smul_add (flow_slice (h.smooth δ) t).contDiffOn
      (V := 0) contDiffOn_const (subset_closure hx) δ
    have hz : D.vectorLaplace 0 x = 0 := by rw [D.vectorLaplace_eq _ hx]; simp
    simpa only [Pi.smul_apply,hz,add_zero] using he

theorem mix (h : OuterBounds D ε A) (k : OuterBounds D ε B) :
    OuterBound D ε (fun δ t => mixed (A δ t) (B δ t)) :=
  (k.grad.apply h.value).add (h.grad.apply k.value)

end OuterBounds

end NavierStokes.Layers
