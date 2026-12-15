module

public import NavierStokes.BoundaryDirection.LinearBody
public import NavierStokes.BoundaryDirection.LinearGoal
public import NavierStokes.NormalWave.ProjectionCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forcing of the linear zero-trace remainder

Differentiate both factors of the symmetric flux. In particular the formula does not impose a divergence restriction on the background away from the wall.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear Linear.Boundary NormalWave Pressure Strong
open Remainder (bodyJet bodyJet_rep bodyJet_fst totalJet totalJet_fst)

variable {D : Domain d} {a b t R : ℝ}

variable {A B : Background d} {x : Point d} {z : SpaceTime d} {k : ℕ} {C : ℝ}
  {U V : SpaceTime d → Point d}

def partialV (j : Fin d) (V : SpaceTime d → Point d) (z : SpaceTime d) :=
  fderiv ℝ V z (0,axis j)

theorem partialV_smooth (h : ContDiff ℝ ∞ V) (i : Fin d) :
    ContDiff ℝ ∞ (partialV i V) := (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem partialV_jet (h : ContDiff ℝ ∞ V) (hb : JetBound (k+1) V z R) (i : Fin d) :
    JetBound k (partialV i V) z R :=
  jet_part h.contDiffAt (v := (0,axis i)) (by simp [Prod.norm_def,axis]) hb

theorem partialV_eq (h : ContDiff ℝ ∞ V) (t : ℝ) (x : Point d) (i : Fin d) :
    partialV i V (t,x) = fderiv ℝ (sectionAt V t) x (axis i) := by
  have he : HasFDerivAt (fun y => (t,y)) (ContinuousLinearMap.inr ℝ ℝ (Point d)) x :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact (DFunLike.congr_fun ((h.differentiable (by simp) (t,x)).hasFDerivAt.comp x
    he).fderiv (axis i)).symm

def fluxV (U V : SpaceTime d → Point d) (j : Fin d) (z : SpaceTime d) :=
  U z j • V z

theorem fluxV_smooth (hu : ContDiff ℝ ∞ U) (hv : ContDiff ℝ ∞ V) (j : Fin d) :
    ContDiff ℝ ∞ (fluxV U V j) := (coord_smooth hu j).smul hv

def fluxCost (d k : ℕ) := ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Point d)‖ * 2^k

theorem fluxV_jet (hu : ContDiff ℝ ∞ U) (hv : ContDiff ℝ ∞ V) (j : Fin d)
    (ha : JetBound k U z C) (hb : JetBound k V z R) :
    JetBound k (fluxV U V j) z (fluxCost d k * C * R) := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j
  have hl : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x => by rw [one_mul]; exact PiLp.norm_apply_le x j
  have h : JetBound k (coord U j) z C := (ha.map hu.contDiffAt L).mono
    (mul_le_of_le_one_left ha.nonneg hl)
  exact (h.bilinear hb (coord_smooth hu j).contDiffOn hv.contDiffOn
    isOpen_univ (mem_univ _) (ContinuousLinearMap.lsmul ℝ ℝ (E := Point d))).mono
      (le_of_eq (by unfold fluxCost; ring))

def lapV (U : SpaceTime d → Point d) (z : SpaceTime d) :=
  ∑ j, partialV j (partialV j U) z

def convV (U V : SpaceTime d → Point d) (z : SpaceTime d) :=
  ∑ j, partialV j (fluxV U V j) z

theorem lapV_smooth (hu : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (lapV U) :=
  ContDiff.sum (fun j _ => partialV_smooth (partialV_smooth hu j) j)

theorem convV_smooth (hu : ContDiff ℝ ∞ U) (hv : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (convV U V) :=
  ContDiff.sum (fun j _ => partialV_smooth (fluxV_smooth hu hv j) j)

theorem convV_jet (hu : ContDiff ℝ ∞ U) (hv : ContDiff ℝ ∞ V)
    (ha : JetBound (k+1) U z C) (hb : JetBound (k+1) V z R) :
    JetBound k (convV U V) z (d * (fluxCost d (k+1) * C * R)) :=
  jet_dsum (f := fun j => partialV j (fluxV U V j))
    (fun j => partialV_smooth (fluxV_smooth hu hv j) j) fun j =>
      partialV_jet (fluxV_smooth hu hv j) (fluxV_jet hu hv j ha hb) j

def counter (B A : Background d) :=
  lapV A.field - (convV B.field A.field + convV A.field B.field) - timePartial A.field

theorem counter_smooth (B A : Background d) : ContDiff ℝ ∞ (counter B A) :=
  ((lapV_smooth A.smooth).sub ((convV_smooth B.smooth A.smooth).add
    (convV_smooth A.smooth B.smooth))).sub (timePartial_smooth A.smooth)

theorem counter_bound (D : Domain d) (B : Background d) (p q : ℝ) (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {A : Background d} {R t : ℝ} {x : Point d}, t ∈ Icc p q →
      x ∈ D.carrier → JetBound (k+2) A.field (t,x) R → JetBound k (counter B A) (t,x) (L*R) := by
  obtain ⟨M,hM,hm⟩ := compact_jets ((isCompact_Icc (a:=p) (b:=q)).prod D.compact_closure)
    B.smooth (k+1)
  refine ⟨d + 2*d*(fluxCost d (k+1)*M) + 1,by unfold fluxCost; positivity,?_⟩
  intro A R t x ht hx h
  have hB := hm (t,x) ⟨ht,subset_closure hx⟩
  have hA := h.lower (Nat.le_succ (k+1))
  have hconv := (convV_jet B.smooth A.smooth hB hA).add
    (convV_jet A.smooth B.smooth hA hB) (convV_smooth B.smooth A.smooth).contDiffAt
    (convV_smooth A.smooth B.smooth).contDiffAt
  have hl : JetBound k (lapV A.field) (t,x) (d*R) :=
    jet_dsum (f := fun j => partialV j (partialV j A.field))
      (fun j => partialV_smooth (partialV_smooth A.smooth j) j)
      fun j => partialV_jet (partialV_smooth A.smooth j) (partialV_jet A.smooth h j) j
  have hc := (convV_smooth B.smooth A.smooth).add (convV_smooth A.smooth B.smooth)
  exact ((hl.sub hconv (lapV_smooth A.smooth).contDiffAt hc.contDiffAt).sub
    (hA.timePartial A.smooth) ((lapV_smooth A.smooth).sub hc).contDiffAt
    (timePartial_smooth A.smooth).contDiffAt).mono (le_of_eq (by ring))

def counterLoad (D : Domain d) (B A : Background d) : D.Path :=
  bodySlice D (counter_smooth B A).continuous

end NavierStokes.BoundaryDirection
