module

public import NavierStokes.Layers.InnerHeat
import Mathlib.Tactic.Module

/-! # Normal-pressure primitive with prescribed singular gradient -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

open Layers

abbrev ScalarRun (d : ℕ) := ℝ → ℝ → Point d → ℝ

variable {d : ℕ} {ε : ℝ} {D : Domain d} {T : D.TubeWidth}
  {a : Flow d} {q : ℝ → Point d → ℝ} {f : Profile}

def Quiet {E : Type} [Zero E] (ε : ℝ) (L : ℝ → ℝ → E) :=
  ∀ t ∉ Ioo 0 ε, ∀ᶠ r in 𝓝 t, ∀ δ, L δ r = 0

theorem Quiet.add {E : Type} [AddZeroClass E] {L K : ℝ → ℝ → E}
    (h : Quiet ε L) (k : Quiet ε K) : Quiet ε (L+K) := by
  intro t ht
  filter_upwards [h t ht,k t ht] with r hr hk δ
  simp [hr,hk]

theorem Quiet.scale {E : Type} [AddCommGroup E] [Module ℝ E] {L : ℝ → ℝ → E}
    (h : Quiet ε L) (m : ℝ → ℝ) : Quiet ε (fun δ => m δ • L δ) := by
  intro t ht
  filter_upwards [h t ht] with r hr δ
  simp [hr]

theorem Quiet.sum {E : Type} [AddCommMonoid E] {ι : Type} [Fintype ι] {L : ι → ℝ → ℝ → E}
    (h : ∀ i, Quiet ε (L i)) : Quiet ε (∑ i,L i) := by
  intro t ht
  filter_upwards [eventually_all.mpr fun i => h i t ht] with r hr δ
  simp [Finset.sum_apply,hr]

theorem moving_quiet (T : D.TubeWidth) (ha : ContDiff ℝ ∞ a.uncurry)
    (hs : tsupport a ⊆ Ioo 0 ε) (f : Profile) : Quiet ε (T.moving a f) := by
  intro t ht
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show t ∉ tsupport a from fun h => ht (hs h))]
    with r hr δ
  exact T.moving_vanish ha (by rw [show a r = 0 from hr]; exact fun _ _ => rfl) f δ

def gradientTerm (T : D.TubeWidth) (ε : ℝ) (P : ScalarRun d) : T.Stage ε (Point d) :=
  fun s => gradient (P s.δ s.t) s.x

structure ScalarPatch (T : D.TubeWidth) (ε : ℝ) (P : ScalarRun d) (B : VectorSheet d) : Prop where
  smooth : ∀ δ, ContDiff ℝ ∞ (P δ).uncurry
  off : ∀ δ t, ∀ x ∉ T.core, P δ t x = 0
  quiet : Quiet ε P
  pole : Pole (singular (T.gradientTerm ε P)) B

variable {P Q : ScalarRun d} {A B : VectorSheet d}

theorem ScalarPatch.add (h : T.ScalarPatch ε P A) (k : T.ScalarPatch ε Q B) :
    T.ScalarPatch ε (P+Q) (A+B) := by
  refine ⟨fun δ => (h.smooth δ).add (k.smooth δ),fun δ t x hx => by
    simp [h.off δ t x hx,k.off δ t x hx],h.quiet.add k.quiet,(h.pole.add k.pole).cong ?_⟩
  intro s
  simp only [Pi.add_apply,singular,gradientTerm,gradient]
  rw [fderiv_add ((flow_slice (h.smooth _) _).differentiable (by simp) _)
      ((flow_slice (k.smooth _) _).differentiable (by simp) _),map_add,smul_add]

theorem ScalarPatch.zero : T.ScalarPatch ε 0 0 := by
  refine ⟨fun _ => contDiff_const,by simp,by simp [Quiet],Pole.bounded ?_⟩
  apply Decays.zero.congr
  intro s
  simp [gradientTerm,gradient,singular]

theorem Pole.shift {u : T.Stage ε (Point d)} (h : Pole (singular u) A) : Expansion u A := by
  obtain ⟨B,hb⟩ := h.lower
  refine ⟨h.series,(hb.lower.delta.add (hb.series.decay (T := T))).congr ?_⟩
  intro s
  simp only [Pi.sub_apply,singular,evaluate,smul_sub,smul_inv_smul₀ s.pos.ne',sub_add_cancel]

variable (T)

def scalarWave (q : ℝ → Point d → ℝ) (f : Profile) : ScalarRun d :=
  fun δ t x => f (T.depth x/δ) (t/δ^2) * q t x

theorem scalarWave_smooth (h : ContDiff ℝ ∞ q.uncurry)
    (hz : ∀ t, ∀ x ∉ T.core, q t x = 0) (hf : Cell f) (δ : ℝ) :
    ContDiff ℝ ∞ (T.scalarWave q f δ).uncurry := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,x⟩
  by_cases hx : x ∈ T.tube
  · have hd := ((T.depth_smooth hx).comp (f := Prod.snd) (t,x) contDiffAt_snd).div_const δ
    exact (hf.smooth.contDiffAt.comp (t,x) (hd.prodMk (contDiffAt_fst.div_const (δ^2)))).mul
      h.contDiffAt
  · have hn : x ∉ T.core := fun h => hx (T.core_subset h)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually
      (T.core_compact.isClosed.isOpen_compl.eventually_mem hn)] with p hp
    change T.scalarWave q f δ p.1 p.2 = 0
    rw [scalarWave,hz _ _ hp,mul_zero]

theorem scalarWave_gradient (h : ContDiff ℝ ∞ q.uncurry) (hf : Cell f)
    (s : T.Sample (Icc 0 ε)) :
    T.gradientTerm ε (T.scalarWave q f) s =
      f s.z s.angle • gradient (q s.t) s.x +
      s.δ⁻¹ • dz f s.z s.angle • (q s.t s.x • T.director s.x) := by
  have hd : HasFDerivAt (fun x => T.depth x / s.δ) (s.δ⁻¹ • fderiv ℝ T.depth s.x) s.x := by
    simpa only [Pi.smul_def,smul_eq_mul,div_eq_inv_mul] using
      ((T.depth_smooth s.tube).differentiableAt (by simp)).hasFDerivAt.const_smul s.δ⁻¹
  have hh : HasDerivAt (fun z => f z s.angle) (dz f s.z s.angle) s.z :=
    ((hf.radial s.angle).differentiable (by simp) _).hasDerivAt
  have he := (hh.comp_hasFDerivAt s.x hd).mul
    ((flow_slice h s.t).differentiable (by simp) s.x).hasFDerivAt
  rw [gradientTerm,(T.director_eq s.core).self_of_nhds,← T.depth_gradient s.tube]
  unfold gradient
  rw [show fderiv ℝ (T.scalarWave q f s.δ s.t) s.x = _ from he.fderiv]
  simp only [map_add,map_smul,Function.comp_apply,Sample.z]
  module

theorem scalarWave_patch (h : ContDiff ℝ ∞ q.uncurry) (hs : tsupport q ⊆ Ioo 0 ε)
    (hz : ∀ t, ∀ x ∉ T.core, q t x = 0) (hf : Cell f) :
    T.ScalarPatch ε (T.scalarWave q f)
      (fun t x z θ => dz f z θ • (q t x • T.director x)) := by
  refine ⟨T.scalarWave_smooth h hz hf,by intros; simp [scalarWave,hz _ _ (by assumption)],?_,?_⟩
  · intro t ht
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
      (show t ∉ tsupport q from fun h => ht (hs h))] with r hr δ
    funext x
    simp [scalarWave,show q r = 0 from hr]
  · have hm : ContDiff ℝ ∞ (Function.uncurry (fun t x => q t x • T.director x)) :=
      h.smul (T.director_smooth.comp contDiff_snd)
    have hk : tsupport (fun t x => q t x • T.director x) ⊆ tsupport q := by
      apply closure_mono
      intro t ht h
      exact ht (by funext x; simp [show q t = 0 from h])
    let G := fun t => gradient (q t)
    have hg : ContDiff ℝ ∞ G.uncurry :=
      (InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp (space_smooth h)
    have hu : tsupport G ⊆ tsupport q := by
      apply closure_mono
      intro t ht h
      exact ht (by funext x; simp [G,gradient,show q t = 0 from h])
    refine ⟨.basic hm (hk.trans hs) hf.dz_mem,_,
      (Expansion.basic T (Series.basic hg (hu.trans hs) hf)).cong ?_⟩
    intro s
    simp only [singular,Pi.sub_apply,evaluate,T.scalarWave_gradient h hf,smul_add,G]
    abel

end NavierStokes.Domain.TubeWidth
