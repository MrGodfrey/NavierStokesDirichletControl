module

public import NavierStokes.Spaces.Trace

/-!
# Linear operations on smooth jets and their closures

The trace is used as a relation throughout. The proofs transport the chosen
boundary values along with the fields, without assuming trace uniqueness.
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y : D.Jet E} {f g : Point d → E}

theorem Represents.add (hx : D.Represents x f) (hy : D.Represents y g) :
    D.Represents (x + y) (f + g) := by
  refine ⟨hx.1.add hy.1, (Lp.coeFn_add x.fst y.fst).trans (hx.2.1.add hy.2.1), fun i => ?_⟩
  refine (Lp.coeFn_add (x.snd i) (y.snd i)).trans ?_
  filter_upwards [hx.2.2 i, hy.2.2 i] with z hz hw
  rw [Pi.add_apply, hz, hw, fderiv_add (hx.1.differentiable (by simp) z)
    (hy.1.differentiable (by simp) z)]
  rfl

theorem Represents.smul (hx : D.Represents x f) (c : ℝ) :
    D.Represents (c • x) (c • f) := by
  refine ⟨hx.1.const_smul c, (Lp.coeFn_smul c x.fst).trans (hx.2.1.fun_comp (c • ·)),
    fun i => ?_⟩
  refine (Lp.coeFn_smul c (x.snd i)).trans ?_
  filter_upwards [hx.2.2 i] with z hz
  rw [Pi.smul_apply, hz, fderiv_const_smul (hx.1.differentiable (by simp) z) c]
  rfl

variable (D E)

/-- Smooth jets with compact support inside the fluid domain. -/
def compactJetSpace : Submodule ℝ (D.Jet E) where
  carrier := D.compactJets E
  zero_mem' := D.zero_mem_compactJets
  add_mem' := by
    rintro x y ⟨f, hf, cf, sf⟩ ⟨g, hg, cg, sg⟩
    exact ⟨f + g, hf.add hg, cf.add cg, (tsupport_add f g).trans (union_subset sf sg)⟩
  smul_mem' := by
    rintro c x ⟨f, hf, cf, sf⟩
    exact ⟨c • f, hf.smul c, cf.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) f).trans sf⟩

/-- Joint smooth bulk and wall data. -/
def traceJetSpace : Submodule ℝ (D.Jet E × D.Wall E) where
  carrier := D.traceJets E
  zero_mem' := D.compactJets_zero_trace D.zero_mem_compactJets
  add_mem' := by
    rintro x y ⟨f, hf, hxf⟩ ⟨g, hg, hyg⟩
    exact ⟨f + g, hf.add hg, (Lp.coeFn_add x.2 y.2).trans (hxf.add hyg)⟩
  smul_mem' := by
    rintro c x ⟨f, hf, hxf⟩
    exact ⟨c • f, hf.smul c, (Lp.coeFn_smul c x.2).trans (hxf.fun_comp (c • ·))⟩

variable {D E} {u v : D.Bulk E} {a b : D.Wall E}

theorem H10.add (hu : D.H10 u) (hv : D.H10 v) : D.H10 (u + v) := by
  obtain ⟨p, hp, cp⟩ := hu
  obtain ⟨q, hq, cq⟩ := hv
  exact ⟨p + q, hp.add hq, (D.compactJetSpace E).topologicalClosure.add_mem cp cq⟩

theorem H10.smul (hu : D.H10 u) (c : ℝ) : D.H10 (c • u) := by
  obtain ⟨p, hp, cp⟩ := hu
  exact ⟨c • p, hp.smul c, (D.compactJetSpace E).topologicalClosure.smul_mem c cp⟩

theorem H10.sub (hu : D.H10 u) (hv : D.H10 v) : D.H10 (u - v) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hu.add (hv.smul (-1))

theorem HasTrace.add (hu : D.HasTrace u a) (hv : D.HasTrace v b) :
    D.HasTrace (u + v) (a + b) := by
  obtain ⟨p, hp, cp⟩ := hu
  obtain ⟨q, hq, cq⟩ := hv
  exact ⟨p + q, hp.add hq, (D.traceJetSpace E).topologicalClosure.add_mem cp cq⟩

theorem HasTrace.smul (hu : D.HasTrace u a) (c : ℝ) : D.HasTrace (c • u) (c • a) := by
  obtain ⟨p, hp, cp⟩ := hu
  exact ⟨c • p, hp.smul c, (D.traceJetSpace E).topologicalClosure.smul_mem c cp⟩

theorem HasTrace.sub (hu : D.HasTrace u a) (hv : D.HasTrace v b) :
    D.HasTrace (u - v) (a - b) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hu.add (hv.smul (-1))

variable (D)

/-- The paper's zero-trace solenoidal space as an algebraic subspace of L². -/
def VSpace : Submodule ℝ D.Velocity where
  carrier := D.V
  zero_mem' := D.zero_mem_V
  add_mem' := fun hu hv => ⟨(D.solenoidal univ).add_mem hu.1 hv.1, hu.2.add hv.2⟩
  smul_mem' := fun c _ hu => ⟨(D.solenoidal univ).smul_mem c hu.1, hu.2.smul c⟩

@[simp] theorem coe_VSpace : (D.VSpace : Set D.Velocity) = D.V := rfl

end NavierStokes.Domain
