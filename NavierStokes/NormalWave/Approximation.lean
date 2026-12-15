module

public import NavierStokes.NormalWave.Seed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A global approximate harmonic packet with simultaneous estimates

The approximate potential has a small volume Laplacian, with a
compactly supported extension having the same estimate. The trace
expansion concerns the full gradient on the entire wall.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Complex

variable {D : Domain d} {T : D.TubeWidth} {S U : Set (Point d)} {e x : Point d} {m k : ℕ}
  {a : SpaceTime d → ℝ} {v : Pulse d} {z : SpaceTime d} {K C : ℝ}

def slice (v : Pulse d) (t : ℝ) (x : Point d) := v (t,x)

structure Output (a : SpaceTime d → ℝ) (k : ℕ) (C : ℝ) (v : Pulse d) : Prop where
  smooth : ContDiff ℝ ∞ v
  support : tsupport v ⊆ tsupport a
  bound : Bounded k v C
  zero : ∀ t, (∀ x, a (t,x) = 0) → ∀ x, v (t,x) = 0

theorem Output.off (h : Output a k C v) {t : ℝ} (hz : (t,x) ∉ tsupport a) :
    slice v t =ᶠ[𝓝 x] 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp (show (t,x) ∉ tsupport v from
    fun hx => hz (h.support hx))).comp_tendsto
      (show Tendsto (fun y => (t,y)) (𝓝 x) (𝓝 (t,x)) from
        (continuous_const.prodMk continuous_id).continuousAt)

structure Approximation (D : Domain d) (e : Point d) (m k : ℕ) (K C : ℝ)
    (a : SpaceTime d → ℝ) where
  P : Pulse d
  R : Pulse d
  Q : Fin d → Pulse d
  potential : Output a k (C * (K⁻¹ * K^k)) P
  residual : Output a k (C * (K⁻¹^m * K^k)) R
  correction : ∀ i, Output a k C (Q i)
  laplace : ∀ t x, x ∈ D.carrier → lap (slice P t) x = R (t,x)
  wall : ∀ t x, x ∈ frontier D.carrier → ∀ i, part i (slice P t) x =
    exp ((K:ℂ)*plane e x) * ((a (t,x):ℂ) * incident D e i x + (K:ℂ)⁻¹ * Q i (t,x))

theorem Packet.outputs (W : Packet T e S m) (hc : IsCompact S) (hu : U ∈ 𝓝ˢ S) (k : ℕ) :
    ∃ (χ : Point d → ℝ) (n : ℕ) (C : ℝ), tsupport χ ⊆ U ∧ (∀ x ∈ S, χ x = 1) ∧
      0 ≤ C ∧ ∀ (K : ℝ), 1 ≤ K → ∀ (a : SpaceTime d → ℝ), ContDiff ℝ ∞ a →
      ContDiff ℝ ∞ (seed T e χ a) ∧
      ∀ B, 0 ≤ B → Bounded n a B → ∀ i,
        Output a k (C*B*Packet.orders k m i K) (run (W.items i K) (seed T e χ a)) := by
  obtain ⟨V,n,C,hV,hC,h⟩ := W.item_bound hc k
  obtain ⟨χ,L,hL,hχ,h₁,h₂⟩ := seed_cutoff hc W.P.patch_mem (inter_mem hV hu) n
  refine ⟨χ,n,C*L,fun _ hx => (hχ hx).2,h₁,mul_nonneg hC hL,?_⟩
  intro K hK a ha
  obtain ⟨hs,hb⟩ := h₂ a ha
  have ht : tsupport (seed T e χ a) ⊆ univ ×ˢ V :=
    fun _ hx => ⟨mem_univ _,(hχ (seed_support χ a hx).1.2).1⟩
  refine ⟨hs,?_⟩
  intro B hB hR i
  obtain ⟨hv,hd⟩ := h i _ hs ht K hK
  refine ⟨hv,(Local.support (A := W.items i) (W.item_local i) K _).trans
    ((seed_support _ _).trans inter_subset_right),?_,?_⟩
  · exact (hd _ (mul_nonneg hL hB) (hb B hB hR)).mono (by ring_nf; exact le_rfl)
  intro t h₀ x
  have he : slice (seed T e χ a) t = 0 := by
    funext y
    exact seed_vanish (Or.inr (h₀ y))
  exact W.item_local i (x := x) (u := slice (seed T e χ a) t) (EventuallyEq.of_eq he) K

theorem approximation (hc : IsCompact S) (hw : S ⊆ frontier D.carrier)
    (hs : S ⊆ patch T e) (he : ‖e‖ = 1) (m k : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → ∀ a : SpaceTime d → ℝ,
      ContDiff ℝ ∞ a → (∀ t x, (t,x) ∈ tsupport a → x ∈ frontier D.carrier → x ∈ S) →
      ∀ B, 0 ≤ B → Bounded n a B → Nonempty (Approximation D e m k K (C*B) a) := by
  obtain ⟨W⟩ := packet_exists hw hs he m
  obtain ⟨U,hU,h⟩ := eventually_iff_exists_mem.mp W.laplace
  obtain ⟨χ,n,C,hχ,h₁,hC,ho⟩ := W.outputs hc hU k
  refine ⟨n,C,hC,?_⟩
  intro K hK a ha ht B hB hb
  let v := seed T e χ a
  obtain ⟨hv,hout⟩ := ho K hK a ha
  have hi := hout B hB hb
  have hp : Output a k (C*B*(K⁻¹*K^k)) (run (W.potential K) v) := hi none
  have hr : Output a k (C*B*(K⁻¹^m*K^k)) (run (W.remainder K) v) := hi (some none)
  have hq (i : Fin d) : Output a k (C*B)
      (run (fun u => part i (W.principal K u)) v) := by
    have hh := hi (some (some i))
    rw [Packet.orders,mul_one] at hh
    exact hh
  refine ⟨⟨_,_,_,hp,hr,hq,?_,?_⟩⟩
  · intro t x hx
    by_cases hy : x ∈ U
    · exact h x hy hx (slice v t) (hv.comp (contDiff_const.prodMk contDiff_id)) K hK
    have hz : (t,x) ∉ tsupport v := fun h' => hy (hχ (seed_support _ _ h').1.2)
    have hl : slice (run (W.potential K) v) t =ᶠ[𝓝 x] 0 :=
      (Local.vanish_near (A := W.potential) W.potential_local hz K).comp_tendsto
        (show Tendsto (fun y => (t,y)) (𝓝 x) (𝓝 (t,x)) from
          (continuous_const.prodMk continuous_id).continuousAt)
    rw [lap_congr hl,Local.vanish (A := W.remainder) W.remainder_local hz K]
    have h₀ (i : Fin d) : part i 0 = (0 : Scalar d) := by
      funext z
      simp [part]
    simp [lap,h₀]
  intro t x hx i
  by_cases hy : (t,x) ∈ tsupport a
  · have hz := ht t x hy hx
    exact W.gradient_trace he hz hK
      (u := slice v t) (hv.comp (contDiff_const.prodMk contDiff_id))
      (A := a (t,x)) (by simp [v,slice,seed,h₁ x hz]) i
  rw [part_congr (hp.off hy),image_eq_zero_of_notMem_tsupport hy,
    image_eq_zero_of_notMem_tsupport (show (t,x) ∉ tsupport
      (run (fun u => part i (W.principal K u)) v) from fun h' => hy ((hq i).support h'))]
  simp [part]

end NavierStokes.NormalWave
