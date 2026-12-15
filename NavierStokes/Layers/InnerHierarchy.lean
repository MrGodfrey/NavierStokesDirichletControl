module

public import NavierStokes.Layers.InnerMean
public import NavierStokes.Layers.InnerTransport

/-! # Selecting the next source before choosing the free mean -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.SlipFamily

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B : Set (Point d)} {ε κ : ℝ}
    (S : D.SlipFamily B (Ioo 0 ε) κ) (T : D.TubeWidth)
    {I J : Type} [Fintype I] [Fintype J]
    {a H : VectorSheet d} {w n : Sheet d ℝ} {Y : Family d}
    {R : Roster d ε I} {b : FourierSum d J} {hb : b.Active ε}

def firstResidual (K : Family d) (P : ScalarRun d) (Y M : Family d) :=
  singular (T.heatTerm ε (S.lead T)) +
    T.transportTerm ε Y (superpose (S.lead T) K M) +
      singular (T.gradientTerm ε P) + T.heatTerm ε K

theorem firstResidual_expansion (hy : T.ScaledOuter ε Y a H w (T.along H) n)
    (hr : R.sheet = S.firstSource T a H w) (b : FourierSum d J) (hb : b.Active ε) :
    ∃ P V Q, T.ScalarPatch ε P V ∧ Inner ε Q ∧
      ∀ (Y' M : Family d), T.ScaledOuter ε Y' a H w (T.along H) n →
        T.Ordered (Icc 0 ε) M →
        Expansion (S.firstResidual T ((R.driven D b hb).physical T) P Y' M) Q := by
  let K := R.driven D b hb
  have hk := R.driven_tangent D b hb
  have hs := (S.thetaSpatial T).scaled (K.physical_spatial T hk) Ordered.zero
  have h := (S.lead_pole T).add (transport_pole hs hy)
  have h' : Inner ε (S.firstSource T a H w) := h.series
  obtain ⟨P,V,hp,he⟩ := T.normal_patch h'
  have hq := (h.add hp.pole).add (K.physical_heat T hk)
  obtain ⟨Q,hQ⟩ := hq.cancel (by
    intro t ht x hx z θ
    rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply]
    change (S.firstSource T a H w + V) t x z θ + (R.driven D b hb).wallHeat T t x z θ = 0
    rw [he _ ht _ hx,R.driven_heat _ _ _ t hx,hr,add_neg_cancel])
  refine ⟨P,V,Q,hp,hQ.series,fun Y' M hy' hm => ?_⟩
  have hc := transport_change hs hy ((S.thetaSpatial T).scaled (K.physical_spatial T hk) hm) hy'
  refine ⟨hQ.series,(hQ.lower.add hc).congr ?_⟩
  intro s
  simp only [firstResidual,Pi.add_apply,Pi.sub_apply,K]
  abel

end NavierStokes.Domain.SlipFamily

namespace NavierStokes.Domain.TubeWidth

open Layers

variable {d : ℕ} {D : Domain d} {ε : ℝ} (T : D.TubeWidth)
    {I J : Type} [Fintype I] [Fintype J]
    {R : Roster d ε I} {Q : VectorSheet d}

theorem second_cancel (hQ : Inner ε Q) (hr : R.sheet = Q)
    (b : FourierSum d J) (hb : b.Active ε) :
    ∃ P V, T.ScalarPatch ε P V ∧
      ∀ u : T.Stage ε (Point d), Expansion u Q →
        Decays (fun s => u s + T.gradientTerm ε P s +
          s.δ • T.heatTerm ε ((R.driven D b hb).physical T) s) := by
  obtain ⟨P,V,hp,he⟩ := T.normal_patch hQ
  refine ⟨P,V,hp,fun u hu => ?_⟩
  let K := R.driven D b hb
  have hk := R.driven_tangent D b hb
  have hl : Expansion (fun s : T.Sample (Icc 0 ε) => s.δ • T.heatTerm ε (K.physical T) s)
      (K.wallHeat T) := by
    apply Pole.shift
    apply (K.physical_heat T hk).cong
    intro s
    simp only [singular,inv_smul_smul₀ s.pos.ne']
  apply ((hu.add hp.pole.shift).add hl).cancel
  intro t ht x hx z θ
  change (Q+V) t x z θ + (R.driven D b hb).wallHeat T t x z θ = 0
  rw [he _ ht _ hx,R.driven_heat _ _ _ t hx,hr,add_neg_cancel]

theorem last_heat {W : Roster d ε I} (hw : W.Tangent D) :
    Decays (fun s : T.Sample (Icc 0 ε) => s.δ • s.δ • T.heatTerm ε (W.physical T) s) := by
  have hk : Expansion (fun s : T.Sample (Icc 0 ε) => s.δ • T.heatTerm ε (W.physical T) s)
      (W.wallHeat T) := by
    apply Pole.shift
    apply (W.physical_heat T hw).cong
    intro s
    simp only [singular,inv_smul_smul₀ s.pos.ne']
  apply (hk.lower.delta.add (hk.series.decay (T := T))).congr
  intro s
  simp only [smul_sub,smul_inv_smul₀ s.pos.ne',sub_add_cancel]

end NavierStokes.Domain.TubeWidth
