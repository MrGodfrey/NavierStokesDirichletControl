module

public import NavierStokes.Stress.Assembly
public import NavierStokes.Stress.Smooth
import Mathlib.Tactic.FinCases

/-!
# Lifting the two real polynomial frames to smooth functions

Both the cutoff and tensor may depend on time. Dimensions two and three
use exactly the pointwise formulas already verified in Assembly.
-/

@[expose] public section

namespace NavierStokes.Stress

noncomputable section

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

namespace Smooth

def Supported (K : Set E) (f : Smooth E) : Prop := tsupport f.val ⊆ K

variable {K : Set E} {f g : Smooth E}

theorem supported_of_off (hK : IsClosed K) (hf : ∀ x, x ∉ K → ev x f = 0) :
    Supported K f := by
  apply closure_minimal _ hK
  exact fun x hx => Classical.byContradiction fun hn => hx (hf x hn)

theorem Supported.off (hf : Supported K f) (x : E) (hx : x ∉ K) : ev x f = 0 :=
  image_eq_zero_of_notMem_tsupport (f := f.val) (x := x) (fun h => hx (hf h))

theorem Supported.compact (hf : Supported K f) (hK : IsCompact K) :
    HasCompactSupport f.val := hK.of_isClosed_subset (isClosed_tsupport _) hf

theorem ev_principal (x : E) (v : I) (ξ : I → ℝ) (i : I) :
    ev x (principal v (fun j => const (ξ j)) i) = principal v ξ i := by
  simp only [principal, map_sub, map_mul, ev_const, apply_ite (ev x), map_zero, map_sum, map_pow]

end Smooth

open Smooth

/-- The three identities needed of a finite frame. The two explicit values
below discharge them using the paper's horizontal symbol. -/
structure SmoothFrame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I L : Type*) [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    (v : I) (κ : ℝ) where
  freq : L → I → ℝ
  coeff : (I → I → ℝ) → L → ℝ
  vanishes : ∀ k, coeff (fun _ _ => 0) k = 0
  smooth : ∀ (M : I → I → Smooth E) (l : L),
    ContDiff ℝ ∞ fun x => coeff (fun i j => (M i j).val x) l
  leading : ∀ (M : I → I → ℝ), (∀ i j, M i j = M j i) → ∀ χ : ℝ,
    (∀ i j, M i j ≠ 0 → χ = 1) → ∀ i j,
      ∑ p : L × L,
        (amplitude (coeff M) χ p.1 p.2 * principal v (freq p.2) i) *
        (amplitude (coeff M) χ p.1 p.2 * principal v (freq p.2) j) =
      M i j + if i = j then κ * shift (coeff M) χ else 0

def spatialFrame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SmoothFrame E (Fin 3) (Fin 9) 2 36 where
  freq := frequency
  coeff := coefficient
  vanishes := by intro k; fin_cases k <;> simp [coefficient]
  smooth := by
    intro M k
    have hs (i j) := regular (M i j)
    fin_cases k <;> simp [coefficient] <;> fun_prop
  leading := spatial_leading

def planarFrame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SmoothFrame E (Fin 2) (Fin 3) 1 18 where
  freq := Planar.frequency
  coeff := Planar.coefficient
  vanishes := by intro k; fin_cases k <;> simp [Planar.coefficient]
  smooth := by
    intro M k
    have hs (i j) := regular (M i j)
    fin_cases k <;> simp [Planar.coefficient] <;> fun_prop
  leading := Planar.planar_leading

namespace SmoothFrame

variable {v : I} {κ : ℝ} (b : SmoothFrame E I L v κ)
variable (M : I → I → Smooth E) (χ : Smooth E)

def ξ (p : L × L) (i : I) : Smooth E := const (b.freq p.2 i)

def m (k : L) : Smooth E :=
  ⟨fun x => b.coeff (fun i j => (M i j).val x) k, b.smooth M k⟩

def α (p : L × L) : Smooth E :=
  (2 : ℝ)⁻¹ • b.m M p.1 + if p.1 = p.2 then χ else 0

def ρ : Smooth E := χ ^ 2 + ∑ k, ((2 : ℝ)⁻¹ • b.m M k) ^ 2

theorem ev_m (x : E) (k : L) :
    ev x (b.m M k) = b.coeff (fun i j => ev x (M i j)) k := rfl

theorem ev_α (x : E) (p : L × L) :
    ev x (b.α M χ p) =
      amplitude (b.coeff (fun i j => ev x (M i j))) (ev x χ) p.1 p.2 := by
  simp only [α, amplitude, map_add, map_smul, apply_ite (ev x), map_zero, smul_eq_mul, ev_m,
    div_eq_inv_mul]

theorem ev_ρ (x : E) :
    ev x (b.ρ M χ) = shift (b.coeff (fun i j => ev x (M i j))) (ev x χ) := by
  simp only [ρ, shift, map_add, map_sum, map_pow, map_smul, smul_eq_mul, ev_m, div_eq_inv_mul]

theorem ev_ξ (x : E) (p : L × L) (i : I) :
    ev x (principal v (b.ξ p) i) = principal v (b.freq p.2) i :=
  ev_principal x v (b.freq p.2) i

theorem smooth_leading (hs : ∀ i j, M i j = M j i)
    (hc : ∀ i j, χ * M i j = M i j) (i j : I) :
    ∑ p, (b.α M χ p * principal v (b.ξ p) i) * (b.α M χ p * principal v (b.ξ p) j) =
      M i j + if i = j then κ • b.ρ M χ else 0 := by
  apply Smooth.ext
  intro x
  simp only [map_sum, map_mul, map_add, apply_ite (ev x), map_smul, map_zero, smul_eq_mul,
    ev_α, ev_ρ, ev_ξ]
  apply b.leading _ (fun i j => congrArg (ev x) (hs i j))
  intro i j hij
  apply mul_right_cancel₀ hij
  rw [one_mul, ← map_mul, hc]

variable {K : Set E}

theorem supported_m (hK : IsClosed K) (hM : ∀ i j, Supported K (M i j)) (k : L) :
    Supported K (b.m M k) := by
  apply supported_of_off hK
  intro x hx
  rw [ev_m]
  simpa only [fun i j => (hM i j).off x hx] using b.vanishes k

theorem supported_α (hK : IsClosed K) (hM : ∀ i j, Supported K (M i j))
    (hχ : Supported K χ) (p : L × L) : Supported K (b.α M χ p) := by
  apply supported_of_off hK
  intro x hx
  simp [α, apply_ite (ev x), hχ.off x hx, (b.supported_m M hK hM p.1).off x hx]

theorem supported_ρ (hK : IsClosed K) (hM : ∀ i j, Supported K (M i j))
    (hχ : Supported K χ) : Supported K (b.ρ M χ) := by
  apply supported_of_off hK
  intro x hx
  simp [ρ, hχ.off x hx, fun k => (b.supported_m M hK hM k).off x hx]

end SmoothFrame

end
end NavierStokes.Stress
