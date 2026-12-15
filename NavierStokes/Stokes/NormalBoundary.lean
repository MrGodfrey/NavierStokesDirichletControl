module

public import NavierStokes.Stokes.NormalDensity
public import NavierStokes.Stokes.NormalEstimate
public import NavierStokes.Spaces.Ball

/-!
# Pointwise boundary values of high-order Sobolev representatives

Convergence in Hᵈ of smooth restrictions gives convergence of their
pointwise values on the closure and of their traces in surface L².
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

namespace NavierStokes.Domain

open High

variable {d : ℕ} {D : Domain d}

theorem GradTower.word {g : List (Fin d) → D.Bulk ℝ}
    (hg : D.GradTower g) (l : List (Fin d)) :
    High.word (ofL2 D (g [])) l = ofL2 D (g l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [High.word,ih]
    exact (deriv_ofL2_iff _ _ _).mpr (hg l i)

theorem sobolevEmbed_hasGrad (D : Domain d) (k : ℕ) (hk : 1 ≤ k) :
    ∃ L : D.sobolev k →L[ℝ] D.ScalarH1, ∀ u, (L u).val.fst = D.sobolevEmbed k u :=
  closed_lift D.scalarEmbed (fun _ _ h => scalarH1_ext h) (D.sobolevEmbed k)
    (fun u => ((D.sobolev_reg k u).mono hk).exists_H1)

variable [NeZero d]

theorem sobolev_highRep_bound (D : Domain d) :
    ∃ C : ℝ, ∀ u : D.sobolev d, D.HasAllGrad (D.sobolevEmbed d u) →
      ∀ x ∈ closure D.carrier, ‖D.highRep (D.sobolevEmbed d u) x‖ ≤ C * ‖u‖ := by
  obtain ⟨C,_,hC⟩ := D.highRep_value_bound
  refine ⟨C,?_⟩
  intro u hu x hx
  obtain ⟨g,h0,hg⟩ := hu
  rw [← h0]
  refine hC g hg [] ‖u‖ ?_ x hx
  intro m hm
  let l : Words d d := ⟨m,by simpa using hm⟩
  have he : g m = u.val l := by
    apply ofL2_injective D
    rw [D.sobolev_word,← h0,hg.word]
  rw [he]
  exact norm_le_pi_norm u.val l

theorem highRep_tendsto {u : D.sobolev d} {A : ℕ → D.sobolev d}
    (hA : Tendsto A atTop (𝓝 u)) (hu : D.HasAllGrad (D.sobolevEmbed d u))
    (hs : ∀ n, D.HasAllGrad (D.sobolevEmbed d (A n))) {x : Point d}
    (hx : x ∈ closure D.carrier) :
    Tendsto (fun n => D.highRep (D.sobolevEmbed d (A n)) x) atTop
      (𝓝 (D.highRep (D.sobolevEmbed d u) x)) := by
  obtain ⟨C,hC⟩ := D.sobolev_highRep_bound
  rw [← tendsto_sub_nhds_zero_iff]
  have ht : Tendsto (fun n => C * ‖A n - u‖) atTop (𝓝 0) := by
    simpa using (hA.sub (tendsto_const_nhds (x := u))).norm.const_mul C
  apply squeeze_zero_norm' _ ht
  obtain ⟨g,h0,hg⟩ := hu
  filter_upwards with n
  obtain ⟨f,h1,hf⟩ := hs n
  have he : (f-g) [] = D.sobolevEmbed d (A n - u) := by rw [Pi.sub_apply,h1,h0,map_sub]
  have hb := hC (A n - u) ⟨_,he,hf.sub hg⟩ x hx
  rw [← he,hf.highRep_sub hg [] hx,Pi.sub_apply,h1,h0] at hb
  exact hb

theorem HasAllGrad.trace {u : D.Bulk ℝ} {h : D.Wall ℝ}
    (hu : D.HasAllGrad u) (hh : D.HasTrace u h) :
    ⇑h =ᵐ[D.surface] D.highRep u := by
  obtain ⟨z,hz⟩ := (D.sobolev_range d u).mpr (reg_of_all hu d)
  obtain ⟨A,hA,hs⟩ := D.sobolev_density d z
  obtain ⟨L,hL⟩ := D.sobolevEmbed_hasGrad d (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  choose g hg he using hs
  have ht : Tendsto (fun n => D.traceMap ℝ (L (A n))) atTop (𝓝 h) := by
    have h0 : D.traceMap ℝ (L z) = h := (hasTrace_iff_traceMap (L z)).mp (by rwa [hL,hz])
    rw [← h0]
    exact (((D.traceMap ℝ).continuous.comp L.continuous).tendsto z).comp hA
  have ha (n) : ⇑(D.traceMap ℝ (L (A n))) =ᵐ[D.surface] g n := by
    obtain ⟨v,hv⟩ := D.exists_smooth_scalar (hg n)
    have hv' : L (A n) = v := scalarH1_ext (by
      rw [hL]
      exact Lp.ext ((he n).trans hv.2.1.symm))
    rw [hv']
    exact traceMap_of_represents hv
  obtain ⟨s,hsm,hae⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [hae,ae_all_iff.mpr ha,D.ae_boundary] with x hx he' hxb
  have hxc := frontier_subset_closure hxb
  have hv := highRep_tendsto hA (by rwa [hz]) (fun n => hasAllGrad_of_smooth (hg n) (he n)) hxc
  rw [hz] at hv
  refine tendsto_nhds_unique hx ((hv.comp hsm.tendsto_atTop).congr fun n => ?_)
  exact (highRep_eq isOpen_univ (hg (s n)).continuous.continuousOn
    ((he (s n)).symm.mono fun x hx _ => hx) ⟨hxc,mem_univ _⟩).trans (he' (s n)).symm

theorem HasAllGrad.boundary_zero {u : D.Bulk ℝ} (hu : D.HasAllGrad u)
    (hh : D.HasTrace u 0) {x : Point d} (hx : x ∈ frontier D.carrier) :
    D.highRep u x = 0 := by
  by_contra hn
  have hc := (hu.highRep_smoothOn.1.continuousOn x (frontier_subset_closure hx)).mono
    frontier_subset_closure
  have hn' : ∀ᶠ y in 𝓝[frontier D.carrier] x, D.highRep u y ≠ 0 :=
    hc.eventually (isOpen_ne.mem_nhds hn)
  obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn'
  obtain ⟨U,hUV,hU,hxU⟩ := mem_nhds_iff.mp hV
  have hp : D.IsPatch (frontier D.carrier ∩ U) := ⟨⟨x,hx,hxU⟩,U,hU,rfl⟩
  obtain ⟨y,hy,hy'⟩ := ((frequently_ae_mem_iff.mpr hp.surface_pos.ne').and_eventually
    ((hu.trace hh).symm.trans (Lp.coeFn_zero ℝ 2 D.surface))).exists
  exact hsub ⟨hUV hy.2,hy.1⟩ hy'

theorem highRep_component_zero (D : Domain d) (u : D.H10Graph) (i : Fin d)
    (hu : D.HasAllGrad (D.componentBulk i u.val.fst))
    {x : Point d} (hx : x ∈ frontier D.carrier) :
    D.highRep (D.componentBulk i u.val.fst) x = 0 := by
  obtain ⟨A,hA⟩ := TangentOperator.constant_multiplier D (EuclideanSpace.proj (𝕜 := ℝ) i)
  have ht := A.hasTrace (D.h10Graph_h10 u).zero_trace
  have he : A.act D.bulk u.val.fst = D.componentBulk i u.val.fst := by
    apply Lp.ext
    refine (A.act_ae _).trans (EventuallyEq.trans ?_ (D.componentBulk_ae i _).symm)
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
    rw [hA y (subset_closure hy)]
    rfl
  rw [he,map_zero] at ht
  exact hu.boundary_zero ht hx

end NavierStokes.Domain
