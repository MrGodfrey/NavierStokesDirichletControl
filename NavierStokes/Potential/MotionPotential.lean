module

public import NavierStokes.Potential.MotionCover

/-! # Jointly smooth potentials and time changes for return flows -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {B C K : Set (Point d)}
  {U V X : ℝ → Point d → Point d} {F G : ℝ → Point d → ℝ}

/-- A smooth choice of potential over the entire time axis. -/
structure TimePotential (D : Domain d) (B : Set (Point d)) (U : ℝ → Point d → Point d)
    (F : ℝ → Point d → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ closure D.carrier)
  gradient : ∀ t, EqOn (U t) (gradientWithin (F t) (closure D.carrier)) (closure D.carrier \ B)

theorem TimePotential.spatial (h : D.TimePotential B U F) (t : ℝ) :
    ContDiffOn ℝ ∞ (F t) (closure D.carrier) :=
  h.smooth.comp (contDiffOn_const (c := t) |>.prodMk contDiffOn_id) (fun _ hx => ⟨mem_univ _,hx⟩)

theorem TimePotential.add (h : D.TimePotential B U F) (k : D.TimePotential B V G) :
    D.TimePotential B (U+V) (F+G) := by
  refine ⟨h.smooth.add k.smooth,?_⟩
  intro t x hx
  rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,h.gradient t hx,k.gradient t hx,
    gradientWithin,gradientWithin,gradientWithin,fderivWithin_add (D.uniqueDiffOn_closure x hx.1)
      ((h.spatial t).differentiableOn (by simp) _ hx.1)
      ((k.spatial t).differentiableOn (by simp) _ hx.1),map_add]

theorem TimePotential.changeTime (h : D.TimePotential B U F)
    {α β : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) :
    D.TimePotential B (fun t => α t • U (β t)) (fun t => α t • F (β t)) := by
  refine ⟨(hα.comp contDiff_fst).contDiffOn.smul
    (h.smooth.comp ((hβ.comp contDiff_fst).contDiffOn.prodMk contDiffOn_snd)
      (fun _ hx => ⟨mem_univ _,hx.2⟩)),?_⟩
  intro t x hx
  rw [Pi.smul_apply,h.gradient (β t) hx,gradientWithin,gradientWithin,
    fderivWithin_const_smul (D.uniqueDiffOn_closure x hx.1)
      ((h.spatial (β t)).differentiableOn (by simp) _ hx.1) (α t),map_smul]

theorem Generated.timePotential (h : D.Generated B U) : ∃ F, D.TimePotential B U F := by
  induction h with
  | zero =>
    refine ⟨0,contDiffOn_const,?_⟩
    intro t x _
    simp [gradientWithin]
  | @pulse f A hf hA =>
    obtain ⟨φ,hφ,he⟩ := hA.potential
    have hp : D.TimePotential B (fun _ => A) (fun _ => φ) :=
      ⟨hφ.comp contDiffOn_snd (fun _ hx => hx.2),fun _ => he⟩
    exact ⟨_,hp.changeTime hf contDiff_id⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨_,h₁⟩ := ih₁
    obtain ⟨_,h₂⟩ := ih₂
    exact ⟨_,h₁.add h₂⟩

theorem Generated.compact_potential (h : D.Generated B U)
    {I : Set ℝ} (ho : IsOpen I) (hc : HasCompactSupport U) (hs : tsupport U ⊆ I) :
    ∃ F, D.TimePotential B U F ∧ HasCompactSupport F ∧ tsupport F ⊆ I := by
  obtain ⟨φ,hφ⟩ := h.timePotential
  obtain ⟨χ,_,hχ,hcχ,hsχ,_,_,hw,h1⟩ := smooth_plateau hc ho hs
  have he : (fun t => χ t • U (id t)) = U := by
    funext t
    by_cases ht : t ∈ tsupport U
    · simp [h1 t (hw ht)]
    · simp [image_eq_zero_of_notMem_tsupport ht]
  have hp := hφ.changeTime hχ contDiff_id
  rw [he] at hp
  exact ⟨_,hp,hcχ.smul_right,(tsupport_smul_subset_left _ _).trans hsχ⟩

theorem ReturnMotion.timePotential (M : D.ReturnMotion B C K) :
    ∃ F, D.TimePotential B M.U F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ioo 0 1 :=
  M.generated.compact_potential isOpen_Ioo M.compact_time M.support

theorem IsWallFlow.changeTime {a b : ℝ} (h : D.IsWallFlow U a X)
    {θ : ℝ → ℝ} (hd : Differentiable ℝ θ) (he : θ b = a) :
    D.IsWallFlow (fun t => _root_.deriv θ t • U (θ t)) b (fun t => X (θ t)) := by
  refine ⟨fun _ => h.continuous _,?_,fun x hx _ => h.stays x hx _,?_⟩
  · intro x hx
    rw [he]
    exact h.initial x hx
  · intro x hx t
    exact (h.deriv x hx (θ t)).scomp t (hd t).hasDerivAt

theorem ReturnMotion.scaled (M : D.ReturnMotion B C K) {ε : ℝ} (hε : 0 < ε) :
    D.Generated B (fun t => ε⁻¹ • M.U (t/ε)) ∧
    D.IsWallFlow (fun t => ε⁻¹ • M.U (t/ε)) 0 (fun t => M.X (t/ε)) ∧
    EqOn (M.X (ε/ε)) id (closure D.carrier) ∧
    tsupport (fun t => ε⁻¹ • M.U (t/ε)) ⊆ Ioo 0 ε := by
  let θ := fun t : ℝ => t/ε
  have hs : ContDiff ℝ ∞ θ := contDiff_id.div_const _
  have hd : deriv θ = fun _ => ε⁻¹ := by
    funext t
    simpa only [one_div] using ((hasDerivAt_id' t).div_const ε).deriv
  have hflow := M.flow.changeTime (b := 0) (hs.differentiable (by simp)) (zero_div ε)
  rw [hd] at hflow
  refine ⟨M.generated.changeTime contDiff_const hs,hflow,by rw [div_self hε.ne']; exact M.returns,?_⟩
  have hsub : tsupport (fun t => ε⁻¹ • M.U (t/ε)) ⊆ θ ⁻¹' tsupport M.U := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage hs.continuous)
    intro t ht
    exact subset_tsupport _ fun h => ht (by dsimp only; rw [show M.U (t/ε) = 0 from h,smul_zero])
  intro t ht
  have ht' : t/ε ∈ Ioo (0:ℝ) 1 := M.support (hsub ht)
  exact ⟨(div_pos_iff_of_pos_right hε).mp ht'.1,(div_lt_one hε).mp ht'.2⟩

end NavierStokes.Domain
