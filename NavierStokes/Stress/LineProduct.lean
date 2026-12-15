module

public import NavierStokes.Stress.BoxLemma
import Mathlib.Tactic.Ring

@[expose] public section

namespace NavierStokes.Stress.Line

noncomputable section

open Set Smooth Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! # Exact stream-function pairing for horizontal control in two dimensions -/

variable (A : Axes E (Fin 2)) {K : Set E}

def stream (u : Smooth E) : Fin 2 → Smooth E := ![A.d 1 u,-A.d 0 u]

theorem stream_solenoidal (u : Smooth E) : ∑ i, A.d i (stream A u i) = 0 := by
  simp [Fin.sum_univ_two,stream,A.d_comm 0 1]

theorem stream_input (u : Smooth E) :
    stream A (A.d 1 u) 1 = A.d 1 (-A.d 0 u) := by
  simp [stream,A.d_comm 0 1]

def bracket (a b : Smooth E) := a * A.d 0 b - b * A.d 0 a

def selfTerm (u : Smooth E) := -(1/2 : ℝ) • (u * A.d 0 u)

def primitive (u v : Smooth E) := selfTerm A u + selfTerm A v - u * A.d 0 v

theorem primitive_support {u v : Smooth E} (hu : Supported K u) (hv : Supported K v) :
    Supported K (primitive A u v) := by
  have h (a b : Smooth E) (ha : Supported K a) : a * b ∈ supportedFields K :=
    (tsupport_mul_subset_left (f := a.val) (g := b.val)).trans ha
  exact (supportedFields K).sub_mem ((supportedFields K).add_mem
    ((supportedFields K).smul_mem _ (h u _ hu))
    ((supportedFields K).smul_mem _ (h v _ hv))) (h u _ hu)

theorem stream_product {a b Z Y : Smooth E} (ha : A.d 1 a = 0) (hb : A.d 1 b = 0)
    (hz : A.d 0 Z = 0) (hy : A.d 0 Y = 0) :
    stream A (a*Z+b*Y) 0 * stream A (a*Z+b*Y) 1 =
      bracket A a b * (Z * A.d 1 Y) + A.d 1 (primitive A (a*Z) (b*Y)) := by
  have hc (w : Smooth E) (hw : A.d 1 w = 0) : A.d 1 (A.d 0 w) = 0 := by
    rw [A.d_comm,hw,map_zero]
  simp only [stream,Matrix.cons_val_zero,Matrix.cons_val_one,primitive,selfTerm,bracket,
    map_add,map_sub,map_smul,A.d_mul,ha,hb,hz,hy,hc a ha,hc b hb,map_zero]
  apply Smooth.ext
  intro x
  simp only [map_neg,map_add,map_sub,map_mul,map_zero,map_smul,smul_eq_mul]
  ring

theorem bracket_sum {X l k : Smooth E} (hx : A.d 0 X = 1) (hk : l * k = l) :
    bracket A l (X*k) + bracket A k (X*l) = 2*l := by
  simp only [bracket,A.d_mul,hx]
  calc
    _ = 2 * (l*k) := by ring
    _ = _ := by rw [hk]

def stress (u : Smooth E) := stream A (A.d 1 u) 0 * stream A (A.d 1 u) 1

theorem combine {X l k U V W : Smooth E}
    (hx : A.d 0 X = 1) (hy : A.d 1 X = 0) (hl : A.d 1 l = 0)
    (hk : A.d 1 k = 0) (he : l*k = l) (hu : A.d 0 U = 0) (hv : A.d 0 V = 0)
    (hw : A.d 1 U * A.d 1 (A.d 1 V) = U - A.d 1 W)
    (hlu : Supported K (l*U)) (hku : Supported K (k*U))
    (hlv : Supported K (l*V)) (hkv : Supported K (k*V)) (hlw : Supported K (l*W)) :
    ∃ u v r : Smooth E, Supported K u ∧ Supported K v ∧ Supported K r ∧
      stress A u + stress A v = 2 * (l * U) + A.d 1 r := by
  let Z := A.d 1 U
  let Y := A.d 1 V
  have hz : A.d 0 Z = 0 := by unfold Z; rw [A.d_comm,hu,map_zero]
  have hj : A.d 0 Y = 0 := by unfold Y; rw [A.d_comm,hv,map_zero]
  have hs {a : Smooth E} (h : Supported K a) : Supported K (X*a) :=
    (tsupport_mul_subset_right (f := X.val) (g := a.val)).trans h
  have hs' {a b : Smooth E} (ha : A.d 1 a = 0) (h : Supported K (a*b)) :
      Supported K (a*A.d 1 b) := by simpa [A.d_mul,ha] using h.d A 1
  have hXk : A.d 1 (X*k) = 0 := by simp [A.d_mul,hk,hy]
  have hXl : A.d 1 (X*l) = 0 := by simp [A.d_mul,hl,hy]
  have hXkv : Supported K (X*k*V) := by rw [mul_assoc];exact hs hkv
  have hXlv : Supported K (X*l*V) := by rw [mul_assoc];exact hs hlv
  let R := primitive A (l*Z) (X*k*Y) + primitive A (k*Z) (X*l*Y)
  have hr : R ∈ supportedFields K :=
    (supportedFields K).add_mem (primitive_support A (hs' hl hlu) (hs' hXk hXkv))
      (primitive_support A (hs' hk hku) (hs' hXl hXlv))
  refine ⟨l*U+X*k*V,k*U+X*l*V,R-(l*W+l*W),(supportedFields K).add_mem hlu hXkv,
    (supportedFields K).add_mem hku hXlv,
    (supportedFields K).sub_mem hr ((supportedFields K).add_mem hlw hlw),?_⟩
  have hd (a b : Smooth E) (ha : A.d 1 a = 0) (hb : A.d 1 b = 0) :
      stress A (a*U+b*V) = bracket A a b * (U - A.d 1 W) +
        A.d 1 (primitive A (a*Z) (b*Y)) := by
    have h : A.d 1 (a*U+b*V) = a*Z+b*Y := by simp [A.d_mul,ha,hb,Z,Y]
    rw [stress,h,stream_product A ha hb hz hj,show Z * A.d 1 Y = _ from hw]
  rw [hd _ _ hl hXk,hd _ _ hk hXl]
  unfold R
  simp only [map_sub,map_add,A.d_mul,hl]
  linear_combination (U - A.d 1 W) * bracket_sum A hx he

end
end NavierStokes.Stress.Line
