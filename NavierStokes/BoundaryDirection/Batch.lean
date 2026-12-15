module

public import NavierStokes.BoundaryDirection.Driver
public import NavierStokes.NormalWave.Flux
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining the harmonic plane waves on a common patch -/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.BoundaryDirection

open Linear NormalWave

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {z : Point d} {Γ : Set (Point d)}
  [Fintype (Index D z)] {S : Patch T z Γ} {a b : ℝ} {W : Window a b}
  {G : SpaceTime d → Point d} {k : ℕ} {B C : Mode D z → ℝ}

structure Batch (S : Patch T z Γ) (W : Window a b) (G : SpaceTime d → Point d)
    (k : ℕ) (B C : Mode D z → ℝ) where
  wave : ∀ m, NormalWave.Mode D (orient m) (S.input W G m) k
    (W.span ×ˢ tsupport S.χ) (B m) (C m)

namespace Batch

variable (H : Batch S W G k B C)

theorem off (m : Mode D z) (t : ℝ) (ht : t ∉ W.span) (y : Point d) :
    S.input W G m (t,y) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => ht (S.input_support W G m h).1

def driver (i : Band D z) : Driver D W.span (tsupport S.χ) :=
  let P := H.wave i.1
  if i.2 then
    ⟨P.G,P.q,P.smoothG,P.smoothQ,P.supportG,P.fluxG,P.harmonicQ,P.normalG,
      fun t ht => P.zeroQ t (off i.1 t ht)⟩
  else
    ⟨P.F,P.p,P.smoothF,P.smoothP,P.supportF,P.fluxF,P.harmonicP,P.normalF,
      fun t ht => P.zeroP t (off i.1 t ht)⟩

theorem driver_bound (i : Band D z) : (H.driver i).Bound k (B i.1) := by
  rcases i with ⟨i,_|_⟩
  · exact ⟨(H.wave i).boundF,(H.wave i).boundP⟩
  exact ⟨(H.wave i).boundG,(H.wave i).boundQ⟩

def error (p : SpaceTime d) : Point d :=
  ∑ m, (-(denom (frequency m))⁻¹) • (H.wave m).E p

theorem smooth : ContDiff ℝ ∞ H.error :=
  ContDiff.sum fun m _ => (contDiff_const (c := -(denom (frequency m))⁻¹)).smul (H.wave m).smoothE

theorem error_off (t : ℝ) (ht : t ∉ W.span) (x : Point d) (hx : x ∈ closure D.carrier) :
    H.error (t,x) = 0 := by
  exact Finset.sum_eq_zero fun m _ => by
    rw [(H.wave m).zeroE t (off m t ht) x hx,smul_zero]

theorem error_bound {R : ℝ} (hr : ∀ m, C m ≤ R) :
    OnClosure D k H.error (Fintype.card (Mode D z) * R) := by
  intro p hp
  rw [← Finset.card_univ]
  apply jet_sum (f := fun m q => (-(denom (frequency m))⁻¹) • (H.wave m).E q)
    _ (fun m => (contDiff_const (c := -(denom (frequency m))⁻¹)).smul (H.wave m).smoothE)
  intro m
  have he := (H.wave m).boundE p hp
  refine (jet_scale (H.wave m).smoothE.contDiffAt he _).mono
    ((mul_le_of_le_one_left he.nonneg ?_).trans (hr m))
  have hd : 1 ≤ denom (frequency m) := by
    have h : (1:ℝ) ≤ frequency m := by exact_mod_cast frequency_pos m
    have h' := Real.one_le_sqrt.mpr (by linarith : (1:ℝ) ≤ 2 * frequency m)
    unfold denom
    linarith
  rw [norm_neg,Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ hd

theorem interaction (m : Mode D z) (t : ℝ) {x : Point d} (hx : x ∈ frontier D.carrier) :
    ((H.driver (m,false)).F (t,x) - (H.driver (m,true)).F (t,x)) •
      (H.driver (m,false)).layer t x +
    ((H.driver (m,false)).F (t,x) + (H.driver (m,true)).F (t,x)) •
      (H.driver (m,true)).layer t x =
      S.input W G m (t,x) ^ 2 • direction D (orient m) x + (-(H.wave m).E (t,x)) := by
  rw [Driver.layer_wall _ _ hx,Driver.layer_wall _ _ hx,smul_neg,smul_neg,← neg_add]
  have h := (H.wave m).interaction t x hx
  rw [show -(S.input W G m (t,x))^2 • direction D (orient m) x =
    -(S.input W G m (t,x)^2 • direction D (orient m) x) from neg_smul _ _] at h
  exact (congrArg Neg.neg h).trans (by rw [neg_add,neg_neg])

theorem wall (hG : S.Localized W G) {t : ℝ} (ht : t ∈ Icc a b)
    {x : Point d} (hx : x ∈ frontier D.carrier) :
    average bandTone (fun i => (H.driver i).layer t x) (fun i => (H.driver i).F (t,x)) =
      project (D.normal x) (G (t,x)) + H.error (t,x) := by
  refine (S.input_exact W (p := (t,x)) hx (hG _ ht hx) _ _ _ (fun m => H.interaction m t hx)).trans ?_
  simp only [error,smul_neg,neg_smul]

end Batch
end NavierStokes.BoundaryDirection
