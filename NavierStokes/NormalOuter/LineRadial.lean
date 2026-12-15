module

public import NavierStokes.NormalOuter.LineSheet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radial modes and removal of one power of the thickness -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.BoundaryDirection.NormalLine

open Domain Domain.TubeWidth Linear NormalWave Layers

variable {d : ℕ} {D : Domain d} {T : D.TubeWidth} {J : Set ℝ} {k l : ℕ}
    {A B M δ : ℝ} {U F G : SpaceTime d → Point d} {f : Profile}
    {x : Point d} {t : ℝ} {p : ℝ × ℝ}


theorem time_at (hs : ContDiff ℝ ∞ F) (hb : JetBound l F (t,x) B) :
    JetBound l (fun u => F (u,x)) t B := by
  let P := ContinuousLinearMap.inl ℝ ℝ (Point d)
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun y => by simp [P,Prod.norm_def]
  let G := fun z : SpaceTime d => F ((0,x) + z)
  have hg : ContDiff ℝ ∞ G := hs.comp (contDiff_const.add contDiff_id)
  have he : (fun s => F (s,x)) = G ∘ P := by funext s; simp [P,G]
  intro j hj
  rw [he,P.iteratedFDeriv_comp_right hg _ (by simp : (j : ℕ∞ω) ≤ ∞)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hP)) ?_
  unfold G
  rw [iteratedFDeriv_comp_add_left]
  simpa [P] using hb j hj

def radial (T : D.TubeWidth) (δ : ℝ) (f : Profile) (F : SpaceTime d → Point d) :
    Family d := fun θ z => f (T.depth z.2/δ) θ • F z

theorem Wall.radial_smooth (h : Wall T J k B F) (hf : Cell f) (δ : ℝ) :
    ContDiff ℝ ∞ (radial T δ f F).uncurry := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨θ,t,x⟩
  by_cases hx : x ∈ T.tube
  · let p := (θ,t,x)
    have hd := ((T.depth_smooth hx).comp (f := fun q : ℝ × ℝ × Point d => q.2.2) p
      (contDiffAt_snd.comp p contDiffAt_snd)).div_const δ
    exact (hf.smooth.contDiffAt.comp p (hd.prodMk contDiffAt_fst)).smul
      (h.smooth.comp contDiff_snd).contDiffAt
  · have hn : x ∉ T.core := fun hc => hx (T.core_subset hc)
    apply (contDiffAt_const (c := (0:Point d))).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually
      (T.core_compact.isClosed.isOpen_compl.eventually_mem hn)] with p hp
    exact (congrArg (fun y => f (T.depth p.2.2/δ) p.1 • y) (h.away p.2.1 p.2.2 hp)).trans
      (smul_zero _)

def Small (p : ℝ × ℝ) (f : Profile) := ∀ z, 0 ≤ z → ∀ θ, ‖f z θ‖ ≤ major p z

theorem Wall.mode (h : Wall T J l B F) (hf : Cell f) (ho : OddPhase f)
    (hd : 0 < δ) (hB : 0 ≤ B) (hp : Small p f) : Sheet T J l δ p B (radial T δ f F) := by
  refine ⟨h.radial_smooth hf δ,fun θ => ?_,fun θ t ht x hx => ?_,fun θ t x hx => ?_,
    fun θ t x hx hc => ?_⟩
  · funext z
    simp [radial,ho _ θ]
  · simp [radial,h.off t ht x hx]
  · simp [radial,h.away t x hx]
  have hs : ContDiff ℝ ∞ (fun u => F (u,x)) := h.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hh := jet_scale hs.contDiffAt (time_at h.smooth (h.bound (t,x) (subset_closure hx)))
    (f (T.depth x / δ) θ)
  exact hh.mono (mul_le_mul_of_nonneg_right
    (hp _ (div_nonneg (T.depth_pos (T.core_subset hc) hx).le hd.le) θ) hB)

theorem Wall.gap (h : Wall T J (l+1) B F) (hf : Cell f) (ho : OddPhase f)
    (he : ∀ u, ∀ y ∈ frontier D.carrier, F (u,y) = 0)
    (hd : 0 < δ) (hB : 0 ≤ B) (hp : Small p (fun z θ => z*f z θ)) :
    Sheet T J l δ p B (δ⁻¹ • radial T δ f F) := by
  refine ⟨(h.radial_smooth hf δ).const_smul δ⁻¹,fun θ => ?_,fun θ t ht x hx => ?_,
    fun θ t x hx => ?_,fun θ t x hx hc => ?_⟩
  · funext z
    simp [radial,ho _ θ]
  · simp [radial,h.off t ht x hx]
  · simp [radial,h.away t x hx]
  have hq := NormalOuter.foot_gap T h.smooth (fun y hy => h.bound (t,y) hy) hx hc
  simp only [he _ _ (T.foot_mem (T.core_subset hc)),sub_zero] at hq
  have hz := (T.depth_pos (T.core_subset hc) hx).le
  have hs : ContDiff ℝ ∞ (fun u => F (u,x)) := h.smooth.comp (contDiff_id.prodMk contDiff_const)
  apply (jet_scale (hs.const_smul (f (T.depth x/δ) θ)).contDiffAt
    (jet_scale hs.contDiffAt hq (f (T.depth x/δ) θ)) δ⁻¹).mono
  have hm := mul_le_mul_of_nonneg_right (hp _ (div_nonneg hz hd.le) θ) hB
  rw [norm_mul,Real.norm_of_nonneg (div_nonneg hz hd.le)] at hm
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
  apply le_trans _ hm
  rw [div_eq_mul_inv]
  exact le_of_eq (by ring)

end NavierStokes.BoundaryDirection.NormalLine
