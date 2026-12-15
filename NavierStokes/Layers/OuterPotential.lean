module

public import NavierStokes.Layers.OuterRun

/-! # Potential and solenoidality of the singular exterior sum -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Layers

open Domain Domain.TubeWidth

variable {d : ℕ} {J K : Type} {ε κ t θ : ℝ}

variable {D : Domain d} {B : Set (Point d)} {δ : ℝ} {A U : Family d}
    {I M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype M]

def Quiet {E : Type*} [Zero E] (ε : ℝ) (A : ℝ → ℝ → E) :=
  ∀ t ∉ Ioo 0 ε, ∀ᶠ s in 𝓝 t, ∀ δ, A δ s = 0

theorem Quiet.add {E : Type*} [AddZeroClass E] {X Y : ℝ → ℝ → E}
    (hX : Quiet ε X) (hY : Quiet ε Y) : Quiet ε (X+Y) := by
  intro t ht
  filter_upwards [hX t ht,hY t ht] with s hx hy δ
  rw [Pi.add_apply,Pi.add_apply,hx,hy,add_zero]

theorem Quiet.scale {E : Type*} [Zero E] [SMulZeroClass ℝ E] {X : ℝ → ℝ → E}
    (hX : Quiet ε X) (r : ℝ → ℝ) : Quiet ε (fun δ => r δ • X δ) := by
  intro t ht
  filter_upwards [hX t ht] with s hx δ
  rw [Pi.smul_apply,hx,smul_zero]

theorem quiet_const {E : Type*} [Zero E] {Z : ℝ → E} (hZ : tsupport Z ⊆ Ioo 0 ε) :
    Quiet ε (fun _ => Z) := by
  intro t ht
  have hz := notMem_tsupport_iff_eventuallyEq.mp
    (show t ∉ tsupport Z from fun h => ht (hZ h))
  exact hz.mono fun _ h _ => h

/-- The velocity is a gradient only outside the control region. -/
structure Exterior (D : Domain d) (B : Set (Point d)) (ε : ℝ) (A : Family d) where
  φ : ℝ → ℝ → Point d → ℝ
  field : ∀ δ, ContDiff ℝ ∞ (A δ).uncurry
  scalar : ∀ δ, ContDiff ℝ ∞ (φ δ).uncurry
  quiet : Quiet ε A
  potential_quiet : Quiet ε φ
  grad : ∀ δ t, t ∈ Icc 0 ε → EqOn (gradient (φ δ t)) (A δ t) (D.carrier \ B)
  sol : ∀ δ t, t ∈ Icc 0 ε → ∀ x ∈ D.carrier, Piola.div (A δ t) x = 0

namespace Exterior

def add (h : Exterior D B ε A) (k : Exterior D B ε U) : Exterior D B ε (A+U) where
  φ := h.φ+k.φ
  field δ := (h.field δ).add (k.field δ)
  scalar δ := (h.scalar δ).add (k.scalar δ)
  quiet := h.quiet.add k.quiet
  potential_quiet := h.potential_quiet.add k.potential_quiet
  grad := by
    intro δ t ht x hx
    change gradient (h.φ δ t + k.φ δ t) x = A δ t x + U δ t x
    rw [gradient,fderiv_add ((flow_slice (h.scalar δ) t).differentiable (by simp) x)
      ((flow_slice (k.scalar δ) t).differentiable (by simp) x),map_add]
    exact congrArg₂ (· + ·) (h.grad δ t ht hx) (k.grad δ t ht hx)
  sol := by
    intro δ t ht x hx
    change Piola.div (A δ t + U δ t) x = _
    rw [Piola.div,fderiv_add ((flow_slice (h.field δ) t).differentiable (by simp) x)
      ((flow_slice (k.field δ) t).differentiable (by simp) x),map_add,← Piola.div,
      ← Piola.div,h.sol δ t ht x hx,k.sol δ t ht x hx,add_zero]

def scale (h : Exterior D B ε A) (r : ℝ → ℝ) : Exterior D B ε (fun δ => r δ • A δ) where
  φ δ := r δ • h.φ δ
  field δ := (h.field δ).const_smul (r δ)
  scalar δ := (h.scalar δ).const_smul (r δ)
  quiet := h.quiet.scale r
  potential_quiet := h.potential_quiet.scale r
  grad := by
    intro δ t ht x hx
    change gradient (r δ • h.φ δ t) x = r δ • A δ t x
    rw [gradient,fderiv_const_smul ((flow_slice (h.scalar δ) t).differentiable (by simp) x),
      map_smul,← h.grad δ t ht hx]
    rfl
  sol := by
    intro δ t ht x hx
    change Piola.div (r δ • A δ t) x = _
    rw [Piola.div,fderiv_const_smul ((flow_slice (h.field δ) t).differentiable (by simp) x),
      map_smul,← Piola.div,h.sol δ t ht x hx,smul_zero]

def modes {a : FourierSum d J} (p : J → ℝ → Point d → ℝ)
    (hp : ∀ i, ContDiff ℝ ∞ (p i).uncurry) (hs : ∀ i, tsupport (p i) ⊆ Ioo 0 ε)
    (ha : a.Active ε)
    (he : ∀ i t, t ∈ Icc 0 ε → EqOn (gradient (p i t)) (a.F i t) (D.carrier \ B))
    (hd : ∀ i t, t ∈ Icc 0 ε → ∀ x ∈ D.carrier, Piola.div (a.F i t) x = 0) :
    Exterior D B ε a.run where
  φ := runModes a.g p
  field := a.run_smooth
  scalar := runModes_smooth a.trig hp
  quiet _ := a.run_quiet ha
  potential_quiet _ := runModes_quiet hs
  grad := by
    intro δ t ht x hx
    rw [runModes_gradient hp]
    exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (he i t ht hx)
  sol δ t ht x hx := a.run_div t (fun i => hd i t ht x hx) δ

theorem harmonic {b : FourierSum d J} (hb : D.OuterHarmonic ε b) :
    Nonempty (Exterior D B ε b.run) := by
  choose p hp hs he using fun i => (hb i).2.2
  refine ⟨modes p hp hs (fun i => (hb i).1) (fun i t ht x hx => he i t ht hx.1) ?_⟩
  intro i t ht x hx
  have h := (hb i).2.1 t ht
  rw [Piola.div_coords (closure_diff_at h.smooth hx)]
  exact h.div x hx

def leading (S : D.SlipFamily B (Ioo 0 ε) κ) (A : ∀ i, (S.mode i).Ambient) :
    Exterior D B ε (cosineModes S.n (fun i => (A i).U) (fun i => (A i).field)).run :=
  modes (fun i => (A i).p) (fun i => (A i).pressure) (fun i => (A i).scalar_support)
    (fun i => (A i).support) (fun i t _ => (A i).grad t) (fun i t _ => (A i).sol t)

theorem combine {a : FourierSum d I} {b : FourierSum d J} {b₁ : FourierSum d K}
    {b₂ : FourierSum d M} (h : Exterior D B ε a.run)
    (hb : D.OuterHarmonic ε b) (h₁ : D.OuterHarmonic ε b₁) (h₂ : D.OuterHarmonic ε b₂) :
    Nonempty (Exterior D B ε (outerZ a b b₁ b₂)) := by
  obtain ⟨P⟩ := harmonic (B := B) hb
  obtain ⟨P₁⟩ := harmonic (B := B) h₁
  obtain ⟨P₂⟩ := harmonic (B := B) h₂
  exact ⟨(((h.scale (·⁻¹)).add P).add (P₁.scale id)).add (P₂.scale (·^2))⟩

end Exterior

end NavierStokes.Layers
