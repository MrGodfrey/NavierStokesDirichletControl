module

public import NavierStokes.Stokes.NormalStationary

/-! # Classical free Navier–Stokes equations throughout a regular interval -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace NavierStokes.Strong

open Domain

variable {n : ℕ} {D : Domain n} {u f : D.Path}
  {I : Set ℝ} {k : ℕ} {a b t : ℝ} {x : Point n}

theorem SmoothOrder.derivative (h : SmoothOrder D k u I) (ho : IsOpen I) :
    SmoothOrder D k (deriv u) I := by
  obtain ⟨U,hU,he⟩ := h
  refine ⟨deriv U,hU.deriv_of_isOpen ho (by simp),fun t ht => ?_⟩
  have hd := ((hU.contDiffAt (ho.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  exact (((D.vectorSobolevEmbed k).hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq
    (show u =ᶠ[𝓝 t] D.vectorSobolevEmbed k ∘ U from
      eventually_of_mem (ho.mem_nhds ht) fun _ hs => (he _ hs).symm)).deriv.symm

variable [NeZero n]

omit [NeZero n] in
theorem field_space_rep (hu : ∀ k, SmoothOrder D k u I) (ht : t ∈ I)
    {w : D.H10Graph} (hw : w.val.fst = u t) (i j : Fin n) :
    D.HasAllGrad (D.componentBulk i (w.val.snd j)) := by
  obtain ⟨g,hg,he⟩ := component_tower hu i
  have h0 := he t ht
  rw [← hw] at h0
  have hd : g t [j] = D.componentBulk i (w.val.snd j) := by
    apply High.ofL2_injective D
    rw [← (hg.grad t ht).word,h0]
    exact High.deriv_ofH1 j (D.componentH1 i w)
  rw [← hd]
  exact (hg.grad t ht).hasAllGrad _

theorem SmoothLoad.balance (h : SmoothLoad D u a b f)
    (hu : ∀ k, SmoothOrder D k u (Ioo a b)) (hf : ∀ k, SmoothOrder D k f (Ioo a b))
    (ht : t ∈ Ioo a b) (i : Fin n) (hx : x ∈ closure D.carrier) :
    deriv (fun s => field u (s,x) i) t + field f (t,x) i +
      (∑ j, field u (t,x) j * partialOn D j (fun y => field u (t,y) i) x) = 0 := by
  let w := (D.stokesSolve (f t)).1
  have hw : w.val.fst = u t := h.velocity t ht
  let G (j : Fin n) := D.highRep (D.componentBulk i (w.val.snd j))
  have hg (j : Fin n) := (field_space_rep hu ht hw i j).highRep_smoothOn
  have hd := fun k => (hu k).derivative isOpen_Ioo
  let F := fun y => field (deriv u) (t,y) i + field f (t,y) i +
    ∑ j, field u (t,y) j * G j y
  have hc : ContinuousOn F (closure D.carrier) :=
    (((component_all hd ht i).highRep_smoothOn.1.continuousOn).add
      (component_all hf ht i).highRep_smoothOn.1.continuousOn).add
      (continuousOn_finsetSum _ (fun j _ =>
        (component_all hu ht j).highRep_smoothOn.1.continuousOn.mul (hg j).1.continuousOn))
  have ha : F =ᵐ[D.bulk] 0 := by
    have hh (j) : G j =ᵐ[D.bulk] fun y => w.val.snd j y i :=
      (hg j).2.trans (D.componentBulk_ae i _)
    filter_upwards [field_ae hu ht,field_ae hd ht,field_ae hf ht,ae_all_iff.mpr hh,
      h.equation t ht,Lp.coeFn_sub (-deriv u t) (f t),Lp.coeFn_neg (deriv u t)]
      with y hy hy' hy'' hG hE h1 h2
    change field (deriv u) (t,y) i + field f (t,y) i +
      (∑ j, field u (t,y) j * G j y) = 0
    rw [hy,hy',hy'']
    simp only [hG]
    have he := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) hE.symm
    rw [h1,Pi.sub_apply,h2,Pi.neg_apply] at he
    simp only [map_sum,map_smul,map_sub,map_neg,smul_eq_mul] at he
    change (∑ j, u t y j * (D.stokesSolve (f t)).1.val.snd j y i) =
      -(deriv u t y i) - f t y i at he
    change _ + (∑ j, u t y j * (D.stokesSolve (f t)).1.val.snd j y i) = _
    rw [he]
    abel
  rw [(field_time isOpen_Ioo hu ht hx i).deriv]
  simp only [field_space hu ht hw i _ hx]
  exact highRep_zero hc ha hx

theorem SmoothLoad.classical (h : SmoothLoad D u a b f)
    (hu : ∀ k, SmoothOrder D k u (Ioo a b)) (hf : ∀ k, SmoothOrder D k f (Ioo a b))
    (ht : t ∈ Ioo a b) (i : Fin n) (hx : x ∈ closure D.carrier) :
    deriv (fun s => field u (s,x) i) t +
      (partialOn D i (fun y => pressureField D f (t,y)) x -
        ∑ j, partialOn D j (partialOn D j (fun y => field u (t,y) i)) x) +
      (∑ j, field u (t,x) j * partialOn D j (fun y => field u (t,y) i) x) = 0 := by
  rw [field_stokes hu hf ht (h.velocity t ht) i hx]
  exact h.balance hu hf ht i hx

end NavierStokes.Strong
