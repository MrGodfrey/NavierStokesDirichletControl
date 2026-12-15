module

public import NavierStokes.Stokes.FiniteOperations
public import NavierStokes.Stokes.NormalDensity

/-! # Sobolev convergence of the classical derivatives of smooth approximants -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter NavierStokes.Stress
open scoped ContDiff Topology

namespace NavierStokes.Domain

open High

variable {d : ℕ} (D : Domain d)

def WordLimit (k : ℕ) (g : ℕ → Coeff d) : Prop :=
  ∀ l : List (Fin d), l.length ≤ k → ∃ (b : ℕ → D.Bulk ℝ) (u : D.Bulk ℝ),
    Tendsto b atTop (𝓝 u) ∧ ∀ m, ⇑(b m) =ᵐ[D.bulk] (smoothWord (g m) l).val

variable {D} {g : ℕ → Coeff d} {k : ℕ}

theorem WordLimit.base (h : D.WordLimit k g) :
    ∃ (b : ℕ → D.Bulk ℝ) (u : D.Bulk ℝ), Tendsto b atTop (𝓝 u) ∧
      ∀ m, ⇑(b m) =ᵐ[D.bulk] (g m).val := h [] (Nat.zero_le _)

theorem WordLimit.lower (h : D.WordLimit (k+1) g) : D.WordLimit k g :=
  fun l hl => h l (Nat.le_succ_of_le hl)

theorem WordLimit.diff (h : D.WordLimit (k+1) g) (i : Fin d) :
    D.WordLimit k (fun m => Smooth.D (axis i) (g m)) := by
  have hs (a : Coeff d) (l : List (Fin d)) :
      smoothWord a (l ++ [i]) = smoothWord (Smooth.D (axis i) a) l := by
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.cons_append,smoothWord,ih]
  intro l hl
  simpa only [hs] using h (l ++ [i]) (by simpa using Nat.succ_le_succ hl)

variable (D)

theorem smoothWord_ae (a : Coeff d) (l : List (Fin d)) {u v : D.Bulk ℝ}
    (hu : ⇑u =ᵐ[D.bulk] a.val) (hv : ofL2 D v = word (ofL2 D u) l) :
    ⇑v =ᵐ[D.bulk] (smoothWord a l).val := by
  induction l generalizing v with
  | nil =>
    have he : v = u := ofL2_injective D hv
    exact he.symm ▸ hu
  | cons i l ih =>
    obtain ⟨z,hz⟩ := D.exists_smooth_scalar (Smooth.regular (smoothWord a l))
    obtain ⟨b,hb⟩ := (reg_of_all (hasAllGrad_of_smooth (Smooth.regular a) hu)
      (l.length + 0)).of_word l (n := 0) (le_refl _)
    have he : z.val.fst = b := Lp.ext (hz.2.1.trans (ih hb.symm).symm)
    have hx : v = z.val.snd i := by
      apply ofL2_injective D
      rw [hv,word,← deriv_ofH1,he,hb]
    rw [hx]
    exact hz.2.2 i

theorem wordLimit_of_sobolev {A : ℕ → D.sobolev k} {u : D.sobolev k}
    (ha : Tendsto A atTop (𝓝 u))
    (he : ∀ m, ⇑(D.sobolevEmbed k (A m)) =ᵐ[D.bulk] (g m).val) :
    D.WordLimit k g := by
  intro l hl
  let L : D.sobolev k →L[ℝ] D.Bulk ℝ :=
    ContinuousLinearMap.proj (⟨l,hl⟩ : Words d k) ∘L (D.sobolev k).subtypeL
  exact ⟨L ∘ A,L u,(L.continuous.tendsto _).comp ha,
    fun m => D.smoothWord_ae (g m) l (he m) (D.sobolev_word k (A m) ⟨l,hl⟩)⟩

end NavierStokes.Domain
