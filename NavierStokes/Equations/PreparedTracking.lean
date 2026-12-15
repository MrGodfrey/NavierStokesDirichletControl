module

public import NavierStokes.Control.Prepare
public import NavierStokes.Equations.Existence
public import NavierStokes.Equations.BoundaryImplication

/-!
# Reduction of both tracking problems to V data

For the free motion before steering and for the prescribed reference,
we choose a single regular starting time. In the case of arbitrary
boundary data there is first a short normal preparation. Compact
support after the new initial time permits the control to be retained
unchanged when a homogeneous segment is prepended.
-/

@[expose] public section

open Set Filter MeasureTheory

namespace NavierStokes
namespace Domain

variable {d : ℕ} (D : Domain d)

/-- Smooth steering between homogeneous data at a common regular time. -/
def BoundaryFromV (Γ Γ₀ : Set (Point d)) : Prop :=
  ∀ a τ T : ℝ, 0 < a → a < τ → τ < T → ∀ x ∈ D.V, ∀ v : D.Path,
    D.Free v 0 T → D.Free v a T → v a ∈ D.V →
      ∃ (g : ℝ → D.Wall ℝ) (u : D.Path), D.NormalControlled Γ x g u a T ∧
        D.SmoothBoundaryControl Γ₀ a τ g ∧ ∀ t ∈ Icc τ T, u t = v t

def InteriorFromV (ω : Set (Point d)) (e : Point d) : Prop :=
  ∀ a τ T : ℝ, 0 < a → a < τ → τ < T → ∀ x ∈ D.V, ∀ v : D.Path,
    D.Free v 0 T → D.Free v a T → v a ∈ D.V →
      ∃ (ζ : SpaceTime d → ℝ) (u : D.Path), InteriorControl ω a τ ζ ∧
        D.LerayHopf x (scalarForce e ζ) u a T ∧ ∀ t ∈ Icc τ T, u t = v t

variable {D} {Γ Γ₀ ω : Set (Point d)} {e : Point d} {a b τ T : ℝ} {x : D.Velocity}
  {v : D.Path} {g : ℝ → D.Wall ℝ}

theorem SmoothBoundaryControl.prepend_zero (h : D.SmoothBoundaryControl Γ₀ a τ g) (hb : b ≤ a) :
    D.SmoothBoundaryControl Γ₀ b τ (joinPath a 0 g) := by
  have he : joinPath a 0 g = g := by
    funext t
    rcases le_or_gt t a with ht | ht
    · rw [joinPath_left ht, h.zero_outside (fun hh => ht.not_gt hh.1)]
      rfl
    exact joinPath_right ht
  rw [he]
  obtain ⟨w,hw,hc,hs,he⟩ := h
  exact ⟨w,hw,hc,hs.trans (prod_mono (Ioo_subset_Ioo hb le_rfl) Subset.rfl),he⟩

theorem Free.common_start (hv : D.Free v 0 T) (hd : d = 2 ∨ d = 3)
    (hb : 0 ≤ b) (hbτ : b < τ) (hτ : τ < T) (hx : x ∈ D.H) :
    ∃ a ∈ Ioo b τ, ∃ w : D.Path, D.LerayHopf x 0 w b a ∧ w a ∈ D.V ∧
      D.Free v a T ∧ v a ∈ D.V := by
  obtain ⟨w,hw⟩ := D.exists_lerayHopf hd (hbτ.trans hτ) hx continuous_zero
  have hm := ae_mono (timeMeasure_mono hb le_rfl) (LerayHopf.restart_ae hv)
  obtain ⟨a,ha,hwv,hvv,_,hr⟩ := exists_time (hw.dirichlet.and hm) le_rfl hbτ hτ.le
  have haT := (ha.2.trans hτ).le
  exact ⟨a,ha,w,hw.shorten haT,hwv,hr T (right_mem_Icc.mpr haT),hvv⟩

theorem BoundaryFromV.after (S : D.BoundaryFromV Γ Γ₀) (hd : d = 2 ∨ d = 3)
    (hb : 0 ≤ b) (hbτ : b < τ) (hτ : τ < T) (hx : x ∈ D.H) (hv : D.Free v 0 T) :
    ∃ (g : ℝ → D.Wall ℝ) (u : D.Path), D.NormalControlled Γ x g u b T ∧
      D.SmoothBoundaryControl Γ₀ b τ g ∧ ∀ t ∈ Icc τ T, u t = v t := by
  obtain ⟨a,ha,w,hw,hwv,hv',hvv⟩ := hv.common_start hd hb hbτ hτ hx
  obtain ⟨g,u,hu,hg,ht⟩ := S a τ T (hb.trans_lt ha.1) ha.2 hτ (w a) hwv v hv hv' hvv
  refine ⟨_,_,(hw.asNormal Γ ha.1).join hu ha.1.le (ha.2.trans hτ).le hu.initial.symm,
    hg.prepend_zero ha.1.le,fun t h => ?_⟩
  rw [joinPath_right (ha.2.trans_le h.1),ht t h]

theorem BoundaryFromV.rough (S : D.BoundaryFromV Γ Γ₀) (hd : d = 2 ∨ d = 3)
    (hτ : 0 < τ) (hT : τ < T) (hx : x ∈ D.L2Gamma Γ) (hv : D.Free v 0 T) :
    ∃ (g : ℝ → D.Wall ℝ) (u : D.Path), D.NormalControlled Γ x g u 0 T ∧
      ∀ t ∈ Icc τ T, u t = v t := by
  obtain ⟨b,hb,y,hy,c,w,hw,_,he⟩ := D.prepare_normal hd hτ hx
  obtain ⟨g,u,hu,_,ht⟩ := S.after hd hb.1.le hb.2 hT hy.1 hv
  refine ⟨_,_,hw.join hu hb.1.le (hb.2.trans hT).le (he.trans hu.initial.symm),fun t h => ?_⟩
  rw [joinPath_right (hb.2.trans_le h.1),ht t h]

theorem InteriorFromV.track (S : D.InteriorFromV ω e) (hd : d = 2 ∨ d = 3)
    (hτ : 0 < τ) (hT : τ < T) (hx : x ∈ D.H) (hv : D.Free v 0 T) :
    ∃ (ζ : SpaceTime d → ℝ) (u : D.Path), InteriorControl ω 0 τ ζ ∧
      D.LerayHopf x (scalarForce e ζ) u 0 T ∧ ∀ t ∈ Icc τ T, u t = v t := by
  obtain ⟨a,ha,w,hw,hwv,hv',hvv⟩ := hv.common_start hd le_rfl hτ hT hx
  obtain ⟨ζ,u,hζ,hu,ht⟩ := S a τ T ha.1 ha.2 hT (w a) hwv v hv hv' hvv
  have hw' : D.LerayHopf x (scalarForce e ζ) w 0 a := by
    apply hw.congr_force
    intro r hr y
    change (0 : Point d) = ζ (r,y) • e
    rw [hζ.zero_outside (fun h => hr.2.not_ge h.1.le),zero_smul]
  refine ⟨ζ,_,hζ.enlarge ha.1.le le_rfl,hw'.join hu ha.1.le (ha.2.trans hT).le
    hu.initial.symm (hζ.1.continuous.smul continuous_const),fun t h => ?_⟩
  rw [joinPath_right (ha.2.trans_le h.1),ht t h]

end Domain

namespace Targets

theorem boundaryTracking_of_prepared
    (S : ∀ d, d = 2 ∨ d = 3 → ∀ (D : Domain d) Γ, D.IsPatch Γ →
      ∀ Γ₀, D.IsPatch Γ₀ → Γ₀ ⊆ Γ → D.BoundaryFromV Γ Γ₀) : BoundaryTracking := by
  intro d hd D Γ hΓ τ T hτ hT x v hv
  exact ⟨fun hx => (S d hd D Γ hΓ Γ hΓ Subset.rfl).rough hd hτ hT hx hv,
    fun hx Γ₀ hΓ₀ hs => (S d hd D Γ hΓ Γ₀ hΓ₀ hs).after hd le_rfl hτ hT hx hv⟩

theorem interiorTracking_of_prepared
    (S : ∀ d, d = 2 ∨ d = 3 → ∀ (D : Domain d) (e : Point d), ‖e‖ = 1 →
      ∀ ω, D.IsInteriorControl ω → D.InteriorFromV ω e) : InteriorTracking := by
  intro d hd D e he ω hω τ T hτ hT x hx v hv
  exact (S d hd D e he ω hω).track hd hτ hT hx hv

end Targets
end NavierStokes
