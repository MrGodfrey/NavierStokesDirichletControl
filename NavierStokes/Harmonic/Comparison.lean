module

public import NavierStokes.Harmonic.Profile
public import NavierStokes.Linear.Trajectories
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Superposition of approximations at distinct frequencies

Each component can choose its own scale and its own scaled primitive.
The conclusions are estimates for the actual linearized evolution. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

namespace NavierStokes.Harmonic

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {i : V →L[ℝ] H} {a b s t δ C T : ℝ} {x : V} {B : ℝ → V →L[ℝ] H}
    {N : V →L[ℝ] H →L[ℝ] H} {w : ℝ → V} {d g f : ℝ → H}
    {ω M : ℝ} {P : ℝ → H →L[ℝ] H}


variable {K L : ℝ} {A F : ℝ → H} {y : V}

structure Setting (i : V →L[ℝ] H) (B : ℝ → V →L[ℝ] H) (a b M : ℝ) : Prop where
  ordered : a ≤ b
  length : b-a ≤ 1
  compact : IsCompactOperator i
  injective : Function.Injective i
  mass : ∀ v, ‖i v‖ ≤ ‖v‖
  drift : Drift a b M B

def Close (i : V →L[ℝ] H) (B : ℝ → V →L[ℝ] H) (a b : ℝ)
    (x : V) (f A : ℝ → H) (K : ℝ) : Prop :=
  ∃ w d, Linear.Solution i B a b x f w d ∧ ∀ t ∈ Icc a b, ‖i (w t)-A t‖ ≤ K

namespace Close

omit [CompleteSpace V] [CompleteSpace H]

theorem mono (h : Close i B a b x f A K) (hK : K ≤ L) : Close i B a b x f A L := by
  obtain ⟨w,d,hs,he⟩ := h
  exact ⟨w,d,hs,fun t ht => (he t ht).trans hK⟩

theorem zero : Close i B a b 0 0 0 0 :=
  ⟨0,0,Linear.Solution.zero i B a b,by simp⟩

theorem add (h : Close i B a b x f A K) (k : Close i B a b y g F L) :
    Close i B a b (x+y) (f+g) (A+F) (K+L) := by
  obtain ⟨w,d,hs,he⟩ := h
  obtain ⟨u,r,ht,hf⟩ := k
  refine ⟨w+u,d+r,hs.add ht,fun t hy => ?_⟩
  rw [Pi.add_apply,Pi.add_apply,map_add,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (he t hy) (hf t hy))

theorem sum {ι : Type*} {f A : ι → ℝ → H} (h : ∀ j, Close i B a b 0 (f j) (A j) K)
    (U : Finset ι) : Close i B a b 0 (∑ j ∈ U, f j) (∑ j ∈ U, A j) (U.card * K) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using (zero (i := i) (B := B) (a := a) (b := b))
  | @insert j U hj ih =>
    simp only [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      Finset.sum_insert hj]
    rw [add_comm (U.card * K)]
    simpa only [zero_add] using (h j).add ih

end Close

namespace Setting

theorem close (s : Setting i B a b M) (hd : δ ∈ Ioc 0 1) (hs : δ*M ≤ 1/4)
    (hp : Primitive i δ K a b f) (hx : ‖x‖ ≤ K) :
    Close i B a b x f 0 (factor M*K) := by
  have hc := s.drift.smooth.continuous.continuousOn (s := Icc a b)
  obtain ⟨w,d,hw⟩ := Linear.solve s.compact s.injective hc hp.mem s.ordered x
  refine ⟨w,d,hw,fun t ht => ?_⟩
  rw [Pi.zero_apply,sub_zero]
  exact hp.estimate s.compact s.injective s.mass s.drift.one hd hs s.length hc
    s.drift.value hw hx ht

theorem trial (s : Setting i B a b M) (hd : δ ∈ Ioc 0 1) (hs : δ*M ≤ 1/4)
    (hp : Primitive i δ K a b g) (hK : 0 ≤ K)
    (hw : Linear.Solution i B a b 0 (f-g) w d)
    (he : ∀ t ∈ Icc a b, ‖i (w t)-A t‖ ≤ L) :
    Close i B a b 0 f A (L + factor M*K) := by
  have hm : Close i B a b 0 (f-g) A L := ⟨w,d,hw,he⟩
  simpa only [zero_add,add_zero,sub_add_cancel] using
    hm.add (s.close hd hs hp (x := 0) (by simpa))

end Setting

end NavierStokes.Harmonic
