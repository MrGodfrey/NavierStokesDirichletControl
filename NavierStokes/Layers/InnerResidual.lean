module

public import NavierStokes.Layers.InnerHierarchy
public import NavierStokes.Layers.OuterClose

/-! # Physical residual and divergence after the two eliminations -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

def supplement {d : ℕ} (K M : Family d) : Family d := fun δ => K δ + δ • M δ
def layerPressure {d : ℕ} (P Q : ScalarRun d) : ScalarRun d := fun δ => δ⁻¹ • P δ + Q δ

variable {d : ℕ} {D : Domain d} {ε : ℝ} {T : D.TubeWidth}
    {K M : Family d} {A B : VectorSheet d} {P Q : ScalarRun d}

theorem Ordered.supplement (h : T.Ordered (Icc 0 ε) K) (k : T.Ordered (Icc 0 ε) M) :
    T.Ordered (Icc 0 ε) (TubeWidth.supplement K M) := h.add k.delta

theorem heat_supplement (h : T.Ordered (Icc 0 ε) K) (k : T.Ordered (Icc 0 ε) M)
    (s : T.Sample (Icc 0 ε)) :
    T.heatTerm ε (supplement K M) s = T.heatTerm ε K s + s.δ • T.heatTerm ε M s := by
  rw [heatTerm,supplement,T.thermal_sum (B := s.δ • M s.δ) (h.smooth _)
    ((contDiff_const (c := s.δ)).smul (k.smooth _)) _ s.inside,
    T.thermal_smul (k.smooth _) _ s.inside]
  rfl

theorem pressure_split (hp : T.ScalarPatch ε P A) (hq : T.ScalarPatch ε Q B)
    (s : T.Sample (Icc 0 ε)) :
    T.gradientTerm ε (layerPressure P Q) s =
      s.δ⁻¹ • T.gradientTerm ε P s + T.gradientTerm ε Q s := by
  have h := (flow_slice (hp.smooth s.δ) s.t).differentiable (by simp) s.x
  simp only [gradientTerm,layerPressure,Pi.add_apply,Pi.smul_apply,gradient,
    fderiv_add (h.const_smul _) ((flow_slice (hq.smooth s.δ) s.t).differentiable (by simp) s.x),
    fderiv_const_smul h,map_add,map_smul]

def Sol (D : Domain d) (F : Family d) :=
  ∀ δ, 0 < δ → ∀ t, ∀ x ∈ D.carrier, Piola.div (F δ t) x = 0

theorem Sol.add_scale (h : Sol D K) (k : Sol D M)
    (hu : T.Regular K) (hv : T.Regular M) (a : ℝ → ℝ) :
    Sol D (fun δ => K δ + a δ • M δ) := by
  intro δ hδ t x hx
  have h₁ := (hu.spatial δ t).differentiable (by simp) x
  have h₂ := (hv.spatial δ t).differentiable (by simp) x
  change Piola.div ((K δ + a δ • M δ) t) x = 0
  rw [Pi.add_apply,Pi.smul_apply,Piola.div,fderiv_add h₁ (h₂.const_smul _),
    fderiv_const_smul h₂,map_add,map_smul,← Piola.div,← Piola.div,h δ hδ t x hx,
    k δ hδ t x hx,smul_zero,add_zero]

end NavierStokes.Domain.TubeWidth

namespace NavierStokes.Domain.SlipFamily

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B : Set (Point d)} {ε κ : ℝ}
    (S : D.SlipFamily B (Ioo 0 ε) κ) (T : D.TubeWidth)
    {K M W Y : Family d} {A C : VectorSheet d} {P Q : ScalarRun d}

theorem fast_heat (h : T.Ordered (Icc 0 ε) K) (s : T.Sample (Icc 0 ε)) :
    T.heatTerm ε (S.fastLayer T K) s =
      singular (T.heatTerm ε (S.lead T)) s + T.heatTerm ε K s :=
  T.thermal_add ((S.lead_ordered T (J := Icc 0 ε) isCompact_Icc).smooth _) (h.smooth _) _ s.inside _

theorem physical_residual (hk : T.Ordered (Icc 0 ε) K)
    (hm : T.Ordered (Icc 0 ε) M) (hw : T.Ordered (Icc 0 ε) W)
    (hp : T.ScalarPatch ε P A) (hq : T.ScalarPatch ε Q C)
    (hr : Decays (fun s => S.firstResidual T K P Y (supplement M W) s +
      T.gradientTerm ε Q s + s.δ • T.heatTerm ε M s))
    (hl : Decays (fun s : T.Sample (Icc 0 ε) => s.δ • s.δ • T.heatTerm ε W s)) :
    Decays (T.heatTerm ε (S.fastLayer T (supplement K (supplement M W))) +
      T.gradientTerm ε (layerPressure P Q) +
      T.transportTerm ε Y (S.fastLayer T (supplement K (supplement M W)))) := by
  apply (hr.add hl).congr
  intro s
  simp only [firstResidual,Pi.add_apply]
  rw [S.fast_heat T (hk.supplement (hm.supplement hw)),
    heat_supplement hk (hm.supplement hw),heat_supplement hm hw,
    pressure_split hp hq,smul_add]
  change _ = _ + T.transportTerm ε Y (superpose (S.lead T) K (supplement M W)) s
  simp only [singular]
  abel

def principal : Roster d ε (Fin S.count) where
  a := S.amplitudeLift T
  f i := peel (S.n i) (-1)
  smooth := S.amplitudeLift_smooth T
  support := S.amplitudeLift_support T
  cell i := peel_mem (S.positive i) _

theorem principal_tangent : (S.principal T).Tangent D := S.amplitudeLift_tangent T

theorem lead_sol : Sol D (S.lead T) :=
  fun _ hδ t _ hx => (S.principal T).physical_div T (S.principal_tangent T) hδ t hx

theorem fast_sol (hk : T.Ordered (Icc 0 ε) K) (h : Sol D K) : Sol D (S.fastLayer T K) := by
  have h' := h.add_scale (S.lead_sol T) hk.toRegular
    (S.lead_ordered T (isCompact_Icc (a := (0:ℝ)) (b := ε))).toRegular (fun δ => δ⁻¹)
  rw [show S.fastLayer T K = fun δ => K δ + δ⁻¹ • S.lead T δ by funext δ;rw [fastLayer,add_comm]]
  exact h'

end NavierStokes.Domain.SlipFamily
