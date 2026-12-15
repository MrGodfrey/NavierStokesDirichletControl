module

public import NavierStokes.Layers.SmallControl
import Mathlib.Tactic.Module

/-! # Smooth physical fields with one large normal derivative -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

abbrev Flow (d : ℕ) := ℝ → Point d → Point d
abbrev Family (d : ℕ) := ℝ → Flow d

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {I : Set ℝ}
  {A : Flow d} {f : Profile}

theorem spatial_smooth (hA : ContDiff ℝ ∞ A.uncurry) :
    ContDiff ℝ ∞ (fun p : ℝ × Point d => fderiv ℝ (A p.1) p.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ × Point d => A p.1)) :=
    hA.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact h.fderiv contDiff_snd (by simp)

theorem running_smooth (hA : ContDiff ℝ ∞ A.uncurry)
    (hz : ∀ t, ∀ x ∉ T.core, A t x = 0) (hf : Cell f) (δ : ℝ) :
    ContDiff ℝ ∞ (T.running δ A f).uncurry := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,x⟩
  by_cases hx : x ∈ T.tube
  · have hd := ((T.depth_smooth hx).comp (f := Prod.snd) (t,x) contDiffAt_snd).div_const δ
    exact (hf.smooth.contDiffAt.comp (t,x) (hd.prodMk (contDiffAt_fst.div_const (δ^2)))).smul
      hA.contDiffAt
  · have hn : x ∉ T.core := fun h => hx (T.core_subset h)
    apply (contDiffAt_const (c := (0:Point d))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (T.core_compact.isClosed.isOpen_compl.eventually_mem hn)]
      with q hq
    simp [Function.uncurry,running,pulse,hz _ _ hq]

structure Regular (L : Family d) : Prop where
  smooth : ∀ δ, ContDiff ℝ ∞ (L δ).uncurry
  off : ∀ δ t, ∀ x ∉ T.core, L δ t x = 0

structure Ordered (I : Set ℝ) (L : Family d) : Prop extends T.Regular L where
  value : Decays (fun s : T.Sample I => L s.δ s.t s.x)
  normal : Decays (fun s : T.Sample I => s.δ⁻¹ * ⟪T.inward s.x,L s.δ s.t s.x⟫)
  deriv : ∃ (U : T.Sample I → Piola.End d) (V : T.Sample I → Point d),
    Decays U ∧ Decays V ∧ ∀ s v,
      fderiv ℝ (L s.δ s.t) s.x v = U s v + (s.δ⁻¹ * ⟪T.inward s.x,v⟫) • V s

variable {T} {L K : Family d}

theorem Regular.spatial (h : T.Regular L) (δ t : ℝ) : ContDiff ℝ ∞ (L δ t) :=
  (h.smooth δ).comp (contDiff_const.prodMk contDiff_id)

theorem Regular.time (h : T.Regular L) (δ : ℝ) (x : Point d) :
    ContDiff ℝ ∞ (fun t => L δ t x) :=
  (h.smooth δ).comp (contDiff_id.prodMk contDiff_const)

theorem Regular.add (h : T.Regular L) (k : T.Regular K) : T.Regular (L + K) :=
  ⟨fun δ => (h.smooth δ).add (k.smooth δ),fun δ t x hx => by
    simp [h.off _ _ _ hx,k.off _ _ _ hx]⟩

theorem Regular.delta (h : T.Regular L) : T.Regular (fun δ => δ • L δ) :=
  ⟨fun δ => (contDiff_const (c := δ)).smul (h.smooth δ),
    fun δ t x hx => by simp [h.off _ _ _ hx]⟩

theorem Ordered.add (h : T.Ordered I L) (k : T.Ordered I K) : T.Ordered I (L+K) := by
  refine ⟨h.toRegular.add k.toRegular,h.value.add k.value,?_,?_⟩
  · exact (h.normal.add k.normal).congr fun s => by simp [inner_add_right,mul_add]
  · obtain ⟨u,v,hu,hv,he⟩ := h.deriv
    obtain ⟨w,q,hw,hq,hd⟩ := k.deriv
    refine ⟨_,_,hu.add hw,hv.add hq,fun s z => ?_⟩
    rw [Pi.add_apply,Pi.add_apply,fderiv_add
      ((h.spatial _ _).differentiable (by simp) _) ((k.spatial _ _).differentiable (by simp) _),
      add_apply,he,hd,add_apply,smul_add]
    abel

theorem Ordered.delta (h : T.Ordered I L) : T.Ordered I (fun δ => δ • L δ) := by
  refine ⟨h.toRegular.delta,h.value.delta,?_,?_⟩
  · exact h.normal.delta.congr fun s => by
      simp only [Pi.smul_apply,real_inner_smul_right,smul_eq_mul,mul_left_comm]
  · obtain ⟨u,v,hu,hv,he⟩ := h.deriv
    refine ⟨_,_,hu.delta,hv.delta,fun s z => ?_⟩
    rw [Pi.smul_apply,fderiv_const_smul ((h.spatial _ _).differentiable (by simp) _),
      smul_apply,he,smul_add,smul_apply,smul_comm s.δ]

theorem Ordered.zero : T.Ordered I 0 := by
  refine ⟨⟨fun _ => contDiff_const,fun _ _ _ _ => rfl⟩,Decays.zero,?_,
    fun _ => 0,fun _ => 0,Decays.zero,Decays.zero,?_⟩
  · simp only [Pi.zero_apply,inner_zero_right,mul_zero]
    exact Decays.zero
  · intro s v
    simp

theorem Ordered.sum {ι : Type} [Fintype ι] {L : ι → Family d}
    (h : ∀ j, T.Ordered I (L j)) : T.Ordered I (∑ j, L j) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i a hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

variable (T)

theorem running_ordered (hI : IsCompact I) (hA : ContDiff ℝ ∞ A.uncurry)
    (hz : ∀ t, ∀ x ∉ T.core, A t x = 0)
    (hf : Cell f) (m : ℝ → ℝ)
    (hm : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ‖m δ‖ ≤ 1)
    (hn : Decays (fun s : T.Sample I =>
      s.δ⁻¹ * ⟪T.inward s.x,m s.δ • T.running s.δ A f s.t s.x⟫)) :
    T.Ordered I (fun δ => m δ • T.running δ A f) := by
  have h (g : Profile) (hg : Cell g) : Decays (fun s : T.Sample I =>
      m s.δ * g s.z s.angle) := by
    apply (Decays.profile hg).of_le
    intro s
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm _ s.pos s.small)
  refine ⟨⟨fun δ => (contDiff_const (c := m δ)).smul (T.running_smooth hA hz hf δ),
    fun δ t x hx => by simp [running,pulse,hz _ _ hx]⟩,?_,hn,?_⟩
  · exact ((h f hf).times (A := A) hI hA.continuous.continuousOn).congr
      fun s => by rw [Pi.smul_apply,Pi.smul_apply,mul_smul]; rfl
  · refine ⟨_,_,(h f hf).times (A := fun t => fderiv ℝ (A t)) hI
      (spatial_smooth hA).continuous.continuousOn,
      (h _ hf.dz_mem).times (A := A) hI hA.continuous.continuousOn,fun s v => ?_⟩
    have ha : ContDiff ℝ ∞ (A s.t) := hA.comp (contDiff_const.prodMk contDiff_id)
    rw [Pi.smul_apply,running,fderiv_const_smul
      ((T.pulse_smooth s.tube ha.contDiffAt hf _ _).differentiableAt (by simp)),
      smul_apply,T.pulse_deriv s.tube (ha.differentiable (by simp) _) hf,smul_apply]
    unfold Sample.z Sample.angle
    module


def moving (A : Flow d) (f : Profile) (δ t : ℝ) :=
  T.packet δ (A t) f (t/δ^2)

theorem moving_ordered (hI : IsCompact I) (hA : ContDiff ℝ ∞ A.uncurry)
    (ht : ∀ t, ∀ y ∈ frontier D.carrier, ⟪D.normal y,A t y⟫ = 0)
    (hf : Cell f) : T.Ordered I (T.moving A f) := by
  have hm := T.mainWeight_family hA
  have hn := T.tailWeight_family hA
  have h₁ : T.Ordered I (fun δ => T.running δ (fun t => T.mainWeight (A t)) f) := by
    simpa only [one_smul] using T.running_ordered (A := fun t => T.mainWeight (A t))
      hI hm (fun t _ hx => T.extend_zero (T.mainJet_capped _) hx)
      hf (fun _ => 1) (by simp) (by
        apply (Decays.zero (E := ℝ)).congr
        intro s
        simp [running,pulse,real_inner_smul_right,T.mainWeight_tangent (ht _) s.tube])
  have h₂ := T.running_ordered (A := fun t => T.tailWeight (A t))
    hI hn (fun t _ hx => T.extend_zero (T.tailJet_capped _) hx)
    hf.radialTail_spec.1 id (fun δ hδ h1 => by simpa [Real.norm_of_nonneg hδ.le]) (I := I)
  apply h₁.add
  apply h₂
  apply ((Decays.profile hf.radialTail_spec.1).times (T := T)
    (A := fun t => T.tailWeight (A t)) hI hn.continuous.continuousOn).of_le
  intro s
  rw [id_eq,real_inner_smul_right,← mul_assoc,inv_mul_cancel₀ s.pos.ne',one_mul]
  exact (norm_inner_le_norm _ _).trans (by rw [T.inward_norm s.tube,one_mul]; exact le_rfl)

end NavierStokes.Domain.TubeWidth
