module

public import NavierStokes.Potential.WallFamily
public import NavierStokes.Spaces.Partition

/-!
# First variations of finite compositions of local motions
-/

@[expose] public section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {v : Point d} {X Y : Point d → Point d}

/-- A compactly supported smooth variation realizing X in parameter
direction v. The domain condition is imposed for all parameters. -/
def WallJet (D : Domain d) (v : Point d) (X : Point d → Point d) : Prop :=
  ∃ (φ : Point d → Point d → Point d) (K : Set (Point d)), IsCompact K ∧
    ContDiff ℝ ∞ φ.uncurry ∧ (∀ y, φ 0 y = y) ∧ (∀ p, ∀ y ∉ K, φ p y = y) ∧
    (∀ p y, φ p y ∈ D.carrier ↔ y ∈ D.carrier) ∧
    ∀ y, fderiv ℝ (fun p => φ p y) 0 v = X y

namespace WallJet

private theorem differential {φ ψ : Point d → Point d → Point d}
    (hφ : ContDiff ℝ ∞ φ.uncurry) (hψ : ContDiff ℝ ∞ ψ.uncurry)
    (hφ₀ : ∀ y, φ 0 y = y) (hψ₀ : ∀ y, ψ 0 y = y) (y v : Point d) :
    fderiv ℝ (fun p => φ p (ψ p y)) 0 v =
      fderiv ℝ (fun p => φ p y) 0 v + fderiv ℝ (fun p => ψ p y) 0 v := by
  let L := fderiv ℝ φ.uncurry (0,y)
  have hL : HasFDerivAt φ.uncurry L (0,y) :=
    (hφ.differentiable (by simp) _).hasFDerivAt
  have hy : HasFDerivAt (fun p => ψ p y) (fderiv ℝ (fun p => ψ p y) 0) 0 :=
    ((hψ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0).hasFDerivAt
  have hL' : HasFDerivAt φ.uncurry L ((fun p => (p, ψ p y)) 0) := by
    simpa only [hψ₀] using hL
  have hc := hL'.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) 0).prodMk hy)
  have hp := hL.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0 : Point d)).prodMk
    (hasFDerivAt_const y (0 : Point d)))
  have hq := hL.comp y ((hasFDerivAt_const (0 : Point d) y).prodMk (hasFDerivAt_id y))
  have hi : (fun z => φ 0 z) = id := funext hφ₀
  have hq' : ∀ w, L (0,w) = w := by
    intro w
    have hder : HasFDerivAt (fun z => φ 0 z) (ContinuousLinearMap.id ℝ _) y := by
      rw [hi]
      exact hasFDerivAt_id _
    exact congrArg (fun A : Point d →L[ℝ] Point d => A w) (hq.unique hder)
  have he : fderiv ℝ (fun p => φ p (ψ p y)) 0 v =
      L (v, fderiv ℝ (fun p => ψ p y) 0 v) :=
    congrArg (fun A : Point d →L[ℝ] Point d => A v) hc.fderiv
  have he' : fderiv ℝ (fun p => φ p y) 0 v = L (v,0) :=
    congrArg (fun A : Point d →L[ℝ] Point d => A v) hp.fderiv
  rw [he, he']
  have ha (w : Point d) : L (v,w) = L (v,0) + L (0,w) := by
    rw [← map_add]
    simp
  rw [ha, hq']

theorem add (hX : D.WallJet v X) (hY : D.WallJet v Y) : D.WallJet v (X + Y) := by
  obtain ⟨φ,K,hK,hφ,hφ₀,hφK,hφD,hx⟩ := hX
  obtain ⟨ψ,N,hN,hψ,hψ₀,hψN,hψD,hy⟩ := hY
  refine ⟨fun p y => φ p (ψ p y), K ∪ N, hK.union hN,
    hφ.comp (contDiff_fst.prodMk hψ), ?_, ?_, ?_, ?_⟩
  · intro y
    exact (hφ₀ _).trans (hψ₀ y)
  · intro p y h
    change φ p (ψ p y) = y
    rw [hψN p y (fun hn => h (Or.inr hn)), hφK p y (fun hk => h (Or.inl hk))]
  · exact fun p y => (hφD p _).trans (hψD p y)
  · intro y
    exact (differential hφ hψ hφ₀ hψ₀ y v).trans (congrArg₂ (· + ·) (hx y) (hy y))

theorem sum {ι : Type*} (s : Finset ι) {X : ι → Point d → Point d}
    (h : ∀ i, D.WallJet v (X i)) : D.WallJet v (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨fun _ y => y, ∅, isCompact_empty, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
      fun _ _ => Iff.rfl, ?_⟩
    intro y
    simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem motion (h : D.WallJet v X) :
    ∃ M : D.WallMotion, ∀ x, fderiv ℝ (fun p => M.phi p x) 0 v = X x := by
  obtain ⟨φ,K,hK,hφ,hφ₀,hφK,hφD,hx⟩ := h
  obtain ⟨M,hM⟩ := WallMotion.of_compact_support hφ hφ₀ hK hφK hφD
  exact ⟨M, by rw [hM]; exact hx⟩

end WallJet

end NavierStokes.Domain
