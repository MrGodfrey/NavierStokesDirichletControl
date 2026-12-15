module

public import NavierStokes.Equations.JoinClasses
public import NavierStokes.Equations.Normal
public import NavierStokes.Equations.Forcing

/-!
# Smooth controls on adjacent intervals

The wall trace is supported relative to the wall. Two ambient witnesses
can overlap away from the wall, so we add the witnesses and use the wall
supports to check their values on the boundary. For the interior control,
both ambient smooth functions vanish outside their own intervals.
-/

@[expose] public section

namespace NavierStokes

noncomputable section

open Set MeasureTheory

variable {d : ℕ} {a b c : ℝ} {Γ ω : Set (Point d)} {D : Domain d}
  {g h : ℝ → D.Wall ℝ} {ζ η : SpaceTime d → ℝ}

theorem InteriorControl.join (hζ : InteriorControl ω a c ζ) (hη : InteriorControl ω c b η)
    (hac : a ≤ c) (hcb : c ≤ b) : InteriorControl ω a b (ζ + η) :=
  ⟨hζ.1.add hη.1, hζ.2.1.add hη.2.1, (tsupport_add ζ η).trans
    (union_subset (hζ.2.2.trans (prod_mono (Ioo_subset_Ioo le_rfl hcb) Subset.rfl))
      (hη.2.2.trans (prod_mono (Ioo_subset_Ioo hac le_rfl) Subset.rfl)))⟩

theorem InteriorControl.sum_left (hη : InteriorControl ω c b η) {t : ℝ} (ht : t ≤ c)
    (y : Point d) : (ζ + η) (t,y) = ζ (t,y) := by
  rw [Pi.add_apply, hη.zero_outside (fun h => not_lt.mpr ht h.1), add_zero]

theorem InteriorControl.sum_right (hζ : InteriorControl ω a c ζ) {t : ℝ} (ht : c ≤ t)
    (y : Point d) : (ζ + η) (t,y) = η (t,y) := by
  rw [Pi.add_apply, hζ.zero_outside (fun h => not_lt.mpr ht h.2), zero_add]

namespace Domain

theorem wallSupport_add (D : Domain d) (w z : SpaceTime d → ℝ) :
    D.wallSupport (w+z) ⊆ D.wallSupport w ∪ D.wallSupport z := by
  unfold wallSupport
  rw [← closure_union]
  apply closure_mono
  intro p hp
  by_cases hw : w p = 0
  · exact Or.inr ⟨hp.1, fun hz => hp.2 (by rw [Pi.add_apply, hw, hz, add_zero])⟩
  · exact Or.inl ⟨hp.1, hw⟩

theorem SmoothBoundaryControl.join_eq_add (hg : D.SmoothBoundaryControl Γ a c g)
    (hh : D.SmoothBoundaryControl Γ c b h) : joinPath c g h = g + h := by
  funext t
  rw [Pi.add_apply]
  by_cases ht : t ≤ c
  · rw [joinPath_left ht, hh.zero_outside (fun h => not_lt.mpr ht h.1), add_zero]
  · rw [joinPath_right (lt_of_not_ge ht), hg.zero_outside (fun h => ht h.2.le), zero_add]

theorem SmoothBoundaryControl.join (hg : D.SmoothBoundaryControl Γ a c g)
    (hh : D.SmoothBoundaryControl Γ c b h) (hac : a ≤ c) (hcb : c ≤ b) :
    D.SmoothBoundaryControl Γ a b (joinPath c g h) := by
  rw [hg.join_eq_add hh]
  obtain ⟨w, hw, cw, sw, ew⟩ := hg
  obtain ⟨z, hz, cz, sz, ez⟩ := hh
  refine ⟨w+z, hw.add hz, cw.add cz, (D.wallSupport_add w z).trans ?_, ?_⟩
  · exact union_subset (sw.trans (prod_mono (Ioo_subset_Ioo le_rfl hcb) Subset.rfl))
      (sz.trans (prod_mono (Ioo_subset_Ioo hac le_rfl) Subset.rfl))
  · intro t
    filter_upwards [Lp.coeFn_add (g t) (h t), ew t, ez t] with y hy hyw hyz
    rw [Pi.add_apply, hy, Pi.add_apply, hyw, hyz, Pi.add_apply]

variable {e : Point d} {x : D.Velocity} {u : D.Path}

theorem LerayHopf.add_later_control (hu : D.LerayHopf x (scalarForce e ζ) u a c)
    (hη : InteriorControl ω c b η) : D.LerayHopf x (scalarForce e (ζ+η)) u a c := by
  apply hu.congr_force
  intro t ht y
  simp only [scalarForce, hη.sum_left ht.2.le]

theorem LerayHopf.add_earlier_control (hu : D.LerayHopf x (scalarForce e η) u c b)
    (hζ : InteriorControl ω a c ζ) : D.LerayHopf x (scalarForce e (ζ+η)) u c b := by
  apply hu.congr_force
  intro t ht y
  simp only [scalarForce, hζ.sum_right ht.1.le]

end Domain
end
end NavierStokes
