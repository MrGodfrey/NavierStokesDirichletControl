module

public import NavierStokes.Linear.SmoothingSpatial
public import NavierStokes.Stress.OscTrial
import Mathlib.Tactic.Positivity

/-! # Smooth wave bounds imply the oscillatory duality estimate -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain Strong Stokes

open scoped ContDiff
namespace Smoothing

open Stress Stress.Line Stress.Osc Pressure
attribute [local instance] compactCarrier

variable {n : ℕ} {D : Domain n} {a b h A B δ : ℝ} {k : ℕ}
    {Q : Set (Point n)} {j : Fin n} {ι : Type} [Fintype ι]

def pulse (j : Fin n) (g : Smooth (SpaceTime n)) (t : ℝ) (x : Point n) :=
  atTime g t x • axis j

theorem pulse_smooth (j : Fin n) (g : Smooth (SpaceTime n)) :
    ContDiff ℝ ∞ (pulse j g).uncurry := singleForce_smooth j g

theorem pulse_jet (D : Domain n) (j : Fin n) {g : Smooth (SpaceTime n)}
    (hg : Inside (Ioo a b ×ˢ Q) g) (hA : 0 ≤ A)
    (hb : ∀ t ∈ Ioo a b, ∀ x ∈ closure D.carrier, JetBound k (fun s => pulse j g s x) t A) :
    CompactJet a b k (‖spaceMap D 2‖*A) (spatialPath D 2 (pulse_smooth j g)) := by
  refine spatialPath_jet D 2 _ hA ⟨Prod.fst '' tsupport g.val,hg.1.image continuous_fst,?_,?_⟩ hb
  · rintro _ ⟨z,hz,rfl⟩
    exact (hg.2 hz).1
  intro t ht
  funext x
  have he : atTime g t x = 0 := image_eq_zero_of_notMem_tsupport (f := g.val) (x := (t,x))
    (fun h => ht ⟨(t,x),h,rfl⟩)
  rw [pulse,he,zero_smul]
  rfl

structure WaveJets (W : ι → Wave D (Ioo a b) Q j) (k : ℕ) (A B : ℝ) : Prop where
  load : ∀ i, ∀ t ∈ Ioo a b, ∀ x ∈ closure D.carrier,
    JetBound k (fun s => pulse j (scalarHeat (W i).H) s x) t A
  fast : ∀ i, ∀ t ∈ Ioo a b, ∀ x ∈ closure D.carrier,
    JetBound (k+1) (fun s => pulse j (W i).H s x) t A
  velocity : ∀ i, ∀ t ∈ Ioo a b, ∀ x ∈ closure D.carrier,
    JetBound 1 (fun s => (W i).A s x) t B

variable {W : ι → Wave D (Ioo a b) Q j}
def wavePath (W : ι → Wave D (Ioo a b) Q j) (i : ι) :=
  spatialPath D 2 (W i).smooth

theorem WaveJets.modes_bound (hw : WaveJets W k A B) (hB : 0 ≤ B)
    (ν : ι → ℝ) (t : ℝ) (ht : t ∈ Ioo a b) :
    ‖modes ν (wavePath W) t‖ ≤ Fintype.card ι * (‖spaceMap D 2‖*B) := by
  unfold modes
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  have hv := spatialPath_jet D 2 (W i).smooth hB (W i).compact_time (hw.velocity i)
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
    (hv.bound t ht).base

theorem modes_ae (m : ι → ℕ) (δ : ℝ) (W : ι → Wave D (Ioo a b) Q j) (t : ℝ) :
    ⇑(modes (freq m δ) (wavePath W) t) =ᵐ[D.bulk] signal m W δ t := by
  let c := fun i => Real.cos (freq m δ i*t)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • wavePath W i t),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (wavePath W i t)),
    ae_all_iff.mpr (fun i => spatialPath_ae D 2 (W i).smooth t)] with x hx hs hu
  rw [Finset.sum_apply] at hx
  refine hx.trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (hs i).trans ?_
  change c i • spatialPath D 2 (W i).smooth t x =
    Real.cos ((m i : ℝ)*(t/δ^2)) • (W i).A t x
  rw [hu i]
  unfold c freq
  ring_nf

variable [NeZero n]

theorem WaveJets.input (hw : WaveJets W k A B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : n=2 ∨ n=3) (m : ι → ℕ) (δ : ℝ)
    (f : Fin n → Smooth (SpaceTime n)) (p : Smooth (SpaceTime n))
    (he : ∀ i, i ≠ j → corrected f W p i = 0)
    {g : D.Path} (hg : ∀ t, ⇑(g t) =ᵐ[D.bulk] assemble f t) :
    ∃ z P H, WaveInput D a b (freq m δ) k (‖spaceMap D 2‖*A) (‖spaceMap D 4‖*B)
      (bodySlice D (singleForce_smooth j (scalarBody m W δ f p)).continuous) g z P H
      (wavePath W) := by
  let P := fun i => spatialPath D 2 (pulse_smooth j (scalarHeat (W i).H))
  let H := fun i => spatialPath D 2 (pulse_smooth j (W i).H)
  have hs (i) := pulse_jet D j (heat_inside (W i).input) hA (hw.load i)
  have hq (i) := pulse_jet D j (W i).input hA (hw.fast i)
  obtain ⟨z,hz⟩ := physical_input m δ hd W f p he
    (P := P) (H := H) (U := wavePath W) (B := ‖spaceMap D 4‖*B)
    (bodySlice_ae D (singleForce_smooth j (scalarBody m W δ f p)).continuous)
    hg (fun i => spatialPath_ae D 2 (pulse_smooth j (scalarHeat (W i).H)))
    (fun i => spatialPath_ae D 2 (pulse_smooth j (W i).H))
    (fun i => spatialPath_ae D 2 (W i).smooth) hs hq
    (fun i => ⟨_,spatialPath_jet D 4 (W i).smooth hB (W i).compact_time (hw.velocity i),
      fun t => (spatialPath_ae D 4 (W i).smooth t).trans (spatialPath_ae D 2 (W i).smooth t).symm⟩)
  exact ⟨z,P,H,hz⟩

end Smoothing
end NavierStokes.Linear
