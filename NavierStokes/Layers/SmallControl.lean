module

public import NavierStokes.Layers.SmallHeat
public import NavierStokes.Layers.FourierDecay
public import NavierStokes.Potential.MotionScale
import Mathlib.Tactic.Linarith

/-! # Uniformly decaying remainders in the physical collar -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) (I : Set ℝ)

structure Sample where
  δ : ℝ
  t : ℝ
  x : Point d
  pos : 0 < δ
  small : δ ≤ 1
  time : t ∈ I
  inside : x ∈ D.carrier
  core : x ∈ T.core

variable {T I}

namespace Sample

variable (s : T.Sample I)

theorem tube : s.x ∈ T.tube := T.core_subset s.core

def z := T.depth s.x / s.δ

def angle := s.t / s.δ^2

theorem depth_pos : 0 < T.depth s.x := T.depth_pos s.tube s.inside

theorem zpos : 0 < s.z := div_pos s.depth_pos s.pos

theorem depth_le : T.depth s.x ≤ T.radius := le_trans (le_abs_self _) (T.depth_lt s.tube).le

theorem depth_eq : T.depth s.x = s.δ * s.z := (mul_div_cancel₀ _ s.pos.ne').symm

theorem time_space : (s.t,s.x) ∈ I ×ˢ T.core := ⟨s.time,s.core⟩

theorem envelope_le {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hk : 0 < p.2) :
    major p s.z ≤ p.1 * envelope D p.2 s.δ s.x := by
  unfold major z envelope
  rw [← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left (T.infDist_le_depth s.tube s.inside)
      (neg_nonpos.mpr hk.le)) s.pos.le)) hp

end Sample

variable {E : Type*} [NormedAddCommGroup E]

def Decays (F : T.Sample I → E) : Prop :=
  ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 < p.2 ∧ ∀ s, ‖F s‖ ≤ major p s.z

namespace Decays

variable {F G : T.Sample I → E}

theorem zero : Decays (T := T) (I := I) (fun _ => (0:E)) :=
  ⟨(0,1),le_rfl,one_pos,by simp [major]⟩

theorem eventually (h : Decays F) : ∀ᶠ p in rates, ∀ s, ‖F s‖ ≤ major p s.z := by
  obtain ⟨a,ha,hk,he⟩ := h
  filter_upwards [rates_large a.1,rates_small hk] with b hb hq s
  exact (he s).trans (major_mono s.zpos.le ha hb hq)

theorem of_le {V : Type*} [NormedAddCommGroup V] {U : T.Sample I → V}
    (h : Decays F) (he : ∀ s, ‖U s‖ ≤ ‖F s‖) : Decays U := by
  obtain ⟨p,hp,hk,hh⟩ := h
  exact ⟨p,hp,hk,fun s => (he s).trans (hh s)⟩

theorem congr (h : Decays F) (he : ∀ s, F s = G s) : Decays G :=
  (funext he : F = G) ▸ h

theorem add (h : Decays F) (k : Decays G) : Decays (fun s => F s + G s) := by
  obtain ⟨a,ha,ha',he⟩ := h
  obtain ⟨b,hb,hb',hd⟩ := k
  exact ⟨_,add_nonneg ha hb,lt_min ha' hb',fun s =>
    (norm_add_le _ _).trans ((add_le_add (he s) (hd s)).trans (major_add s.zpos.le ha hb))⟩

theorem neg (h : Decays F) : Decays (fun s => -F s) :=
  h.of_le fun _ => (norm_neg _).le

theorem sub (h : Decays F) (k : Decays G) : Decays (fun s => F s - G s) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type} [Fintype ι] {F : ι → T.Sample I → E} (h : ∀ i, Decays (F i)) :
    Decays (fun s => ∑ i, F i s) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using (zero (T := T) (I := I) (E := E))
  | @insert i a hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem factor {V : Type*} [NormedAddCommGroup V] {U : T.Sample I → V}
    (h : Decays F) {C : ℝ} (hc : 0 ≤ C) (he : ∀ s, ‖U s‖ ≤ ‖F s‖ * C) : Decays U := by
  obtain ⟨p,hp,hk,hh⟩ := h
  refine ⟨(p.1*C,p.2),mul_nonneg hp hc,hk,fun s => (he s).trans ?_⟩
  unfold major
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hh s) hc

theorem delta [NormedSpace ℝ E] (h : Decays F) : Decays (fun s => s.δ • F s) := by
  apply h.of_le
  intro s
  rw [norm_smul,Real.norm_of_nonneg s.pos.le]
  exact mul_le_of_le_one_left (norm_nonneg _) s.small

theorem weight [NormedSpace ℝ E] (h : Decays F) : Decays (fun s => s.z • F s) := by
  obtain ⟨p,hp,hk,hh⟩ := h
  refine ⟨(p.1 / (p.2/2),p.2/2),div_nonneg hp (half_pos hk).le,half_pos hk,fun s => ?_⟩
  rw [norm_smul,Real.norm_of_nonneg s.zpos.le]
  apply (mul_le_mul_of_nonneg_left (hh s) s.zpos.le).trans
  have h' := atom_exp_bound (μ := (p.2 : ℂ)) (by simpa using hk) 1 s.zpos.le
  rw [atom_norm _ _ s.zpos.le] at h'
  simp only [Complex.ofReal_re,pow_one,Nat.factorial_one,Nat.cast_one] at h'
  unfold major
  dsimp
  rw [mul_left_comm,div_eq_mul_one_div,mul_assoc]
  exact mul_le_mul_of_nonneg_left h' hp

theorem profile {f : Profile} (hf : Cell f) :
    Decays (fun s : T.Sample I => f s.z s.angle) := by
  obtain ⟨p,hp,hk,hm⟩ := hf.majorant
  exact ⟨p,hp,hk,fun s => hm _ s.zpos.le _⟩

theorem times [NormedSpace ℝ E] {u : T.Sample I → ℝ} (hu : Decays u)
    {A : ℝ → Point d → E} (hi : IsCompact I)
    (ha : ContinuousOn A.uncurry (I ×ˢ T.core)) :
    Decays (fun s => u s • A s.t s.x) := by
  obtain ⟨C,hC⟩ := (hi.prod T.core_compact).exists_bound_of_continuousOn ha
  apply hu.factor (le_max_left 0 C)
  intro s
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hC _ s.time_space).trans (le_max_right _ _)) (norm_nonneg _)

end Decays
end NavierStokes.Domain.TubeWidth
