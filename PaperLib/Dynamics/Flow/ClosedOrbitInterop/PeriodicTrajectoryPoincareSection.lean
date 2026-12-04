module

public import TauCeti.Dynamics.Flow.ClosedOrbit
public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Dynamics.Flow.TimeDependent
public import TauCeti.Topology.Instances.AddCircle.Flow
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.ZMultiples
import TauCeti.Dynamics.Flow.Conjugacy
import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.Dynamics.Flow.Periodic.Basic
import TauCeti.Dynamics.Flow.Stable

/-!
# Interoperability of closed orbits, Poincaré sections, and time-dependent suspensions

This module bridges `TauCeti` and `Mathlib` primitives for continuous real flows, closed orbits,
stable and unstable sets, level crossings, Poincaré first-return maps, and time-dependent ODE
suspensions.

## Main results

* `Dynamics.ClosedOrbitInterop.periods_dichotomy_discreteOrFullReal`: trichotomy for the period
  subgroup `ϕ.periods x` in a `T₁` space (`⊥`, `zmultiples (ϕ.minimalPeriod x)` with positive
  minimal period, or `⊤`), with mutual exclusivity and multiplicity characterizations.
* `Dynamics.ClosedOrbitInterop.periodicOrbit_homeomorph_addCircle`: canonical homeomorphism
  `AddCircle (ϕ.minimalPeriod x) ≃ₜ ϕ.orbit x` on any Hausdorff space, intertwining circle
  translation with `ϕ.restrict (ϕ.isInvariant_orbit x)` and rescaling to `UnitAddCircle`.
* `Dynamics.ClosedOrbitInterop.stableUnstableSet_flowInvariance_conjugacy`: flow invariance and
  homeomorphic conjugacy transport for `ϕ.stableSet`, `ϕ.unstableSet`, connecting sets,
  `Flow.PeriodicTrajectory`, and `Flow.ClosedOrbit`, together with exclusion of nonstationary
  periodic points from stable and unstable sets.
* `Dynamics.ClosedOrbitInterop.levelCrossing_poincareFirstReturn_fixedPoint`: first-return time and
  Poincaré first-return map `poincareFirstReturn ϕ S x`, bridging `Flow.levelCrossingTime` across
  semiconjugate lifts to periodic trajectories and primitive closed orbits.
* `Dynamics.ClosedOrbitInterop.timeDependentSuspension_autonomousEquiv`: autonomous suspension
  flow `suspensionFlow` on `ℝ × E`, global trajectory equivalences, and periodic circle suspension
  `periodicSuspensionFlow` on `AddCircle T × E` whose Poincaré return map on `{0} × E` recovers
  the stroboscopic map `TauCeti.timeDependentFlow v hv 0 T`.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped NNReal

universe u v

namespace Dynamics.ClosedOrbitInterop

/-! ### 1. Period Subgroup Trichotomy and Multiplicity -/

section PeriodDichotomy

variable {α : Type u} [TopologicalSpace α]

/-- A point `x` has period subgroup `ϕ.periods x = ⊤` if and only if every time `t : ℝ` fixes `x`
(that is, `x` is a stationary point of `ϕ`). -/
theorem periods_eq_top_iff (ϕ : Flow ℝ α) (x : α) :
    ϕ.periods x = ⊤ ↔ ∀ t : ℝ, ϕ t x = x := by
  rw [AddSubgroup.eq_top_iff']
  simp only [Flow.mem_periods]

/-- A point `x` has trivial period subgroup `ϕ.periods x = ⊥` if and only if its orbit map
`t ↦ ϕ t x` is injective. -/
theorem periods_eq_bot_iff (ϕ : Flow ℝ α) (x : α) :
    ϕ.periods x = ⊥ ↔ Function.Injective (fun t : ℝ ↦ ϕ t x) := by
  rw [AddSubgroup.eq_bot_iff_forall]
  constructor
  · intro h s t hst
    have hst' : ϕ s x = ϕ t x := hst
    have hsub : ϕ (s - t) x = x := by
      rw [sub_eq_add_neg, ϕ.map_add, ϕ.apply_comm, hst', ϕ.map_neg_apply_map]
    exact sub_eq_zero.mp (h (s - t) (ϕ.mem_periods.mpr hsub))
  · intro hinj t ht
    exact hinj (by simpa only [ϕ.map_zero_apply] using ϕ.mem_periods.mp ht)

/-- For a continuous `ℝ`-flow on a `T₁` space, `ϕ.minimalPeriod x` is strictly positive if and
only if there exists a periodic trajectory of `ϕ` based at `x`. -/
theorem minimalPeriod_pos_iff_exists_periodicTrajectory [T1Space α] (ϕ : Flow ℝ α) (x : α) :
    0 < ϕ.minimalPeriod x ↔ ∃ γ : Flow.PeriodicTrajectory ϕ, γ.point = x := by
  rw [ϕ.minimalPeriod_pos_iff]
  constructor
  · rintro ⟨hx, T, hTne, hTx⟩
    rcases lt_or_gt_of_ne hTne with hneg | hpos
    · refine ⟨⟨x, -T, neg_pos.mpr hneg, ?_, hx⟩, rfl⟩
      have hmem : -T ∈ ϕ.periods x := neg_mem (ϕ.mem_periods.mpr hTx)
      exact ϕ.mem_periods.mp hmem
    · exact ⟨⟨x, T, hpos, hTx, hx⟩, rfl⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨γ.exists_apply_ne, γ.period, γ.period_pos.ne', γ.apply_period⟩

/-- If `γ : Flow.PeriodicTrajectory ϕ` passes through `x` in a `T₁` space, then `ϕ.periods x`
equals `AddSubgroup.zmultiples (ϕ.minimalPeriod x)` with `0 < ϕ.minimalPeriod x`. -/
theorem periods_eq_zmultiples_of_periodicTrajectory [T1Space α] (ϕ : Flow ℝ α)
    (γ : Flow.PeriodicTrajectory ϕ) :
    0 < ϕ.minimalPeriod γ.point ∧
      ϕ.periods γ.point = AddSubgroup.zmultiples (ϕ.minimalPeriod γ.point) :=
  ⟨γ.minimalPeriod_pos, ϕ.periods_eq_zmultiples_minimalPeriod γ.exists_apply_ne⟩

/-- **Trichotomy for the period subgroup of a real flow.** On a `T₁` topological space, the period
subgroup `ϕ.periods x` of any point `x` is either trivial (`⊥`, aperiodic injective orbit), a
discrete infinite cyclic subgroup `AddSubgroup.zmultiples (ϕ.minimalPeriod x)` with
`0 < ϕ.minimalPeriod x` (periodic nonstationary orbit), or all of `ℝ` (`⊤`, stationary point). -/
theorem periods_dichotomy_discreteOrFullReal [T1Space α] (ϕ : Flow ℝ α) (x : α) :
    ϕ.periods x = ⊥ ∨
      (0 < ϕ.minimalPeriod x ∧ ϕ.periods x = AddSubgroup.zmultiples (ϕ.minimalPeriod x)) ∨
      ϕ.periods x = ⊤ := by
  by_cases hstat : ∀ t : ℝ, ϕ t x = x
  · exact Or.inr (Or.inr ((periods_eq_top_iff ϕ x).mpr hstat))
  · push Not at hstat
    have hz := ϕ.periods_eq_zmultiples_minimalPeriod hstat
    rcases (ϕ.minimalPeriod_nonneg x).eq_or_lt with hzero | hpos
    · rw [← hzero, AddSubgroup.zmultiples_zero_eq_bot] at hz
      exact Or.inl hz
    · exact Or.inr (Or.inl ⟨hpos, hz⟩)

/-- The three branches of `periods_dichotomy_discreteOrFullReal` are mutually exclusive: if
`0 < ϕ.minimalPeriod x`, then `ϕ.periods x ≠ ⊥` and `ϕ.periods x ≠ ⊤`. -/
theorem periods_ne_bot_and_ne_top_of_minimalPeriod_pos [T1Space α] (ϕ : Flow ℝ α) (x : α)
    (hT : 0 < ϕ.minimalPeriod x) : ϕ.periods x ≠ ⊥ ∧ ϕ.periods x ≠ ⊤ := by
  obtain ⟨γ, rfl⟩ := (minimalPeriod_pos_iff_exists_periodicTrajectory ϕ x).mp hT
  refine ⟨?_, ?_⟩
  · intro hbot
    have hmem : γ.period ∈ ϕ.periods γ.point := ϕ.mem_periods.mpr γ.apply_period
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact γ.period_pos.ne' hmem
  · intro htop
    obtain ⟨t, ht⟩ := γ.exists_apply_ne
    exact ht ((periods_eq_top_iff ϕ γ.point).mp htop t)

/-- Also `⊥ ≠ ⊤` for period subgroups in `ℝ`, so the three branches are pairwise disjoint. -/
theorem periods_ne_top_of_eq_bot (ϕ : Flow ℝ α) (x : α) (hbot : ϕ.periods x = ⊥) :
    ϕ.periods x ≠ ⊤ := by
  intro htop
  have h1 : (1 : ℝ) ∈ (⊥ : AddSubgroup ℝ) := by
    rw [← hbot, htop]
    exact AddSubgroup.mem_top 1
  rw [AddSubgroup.mem_bot] at h1
  exact one_ne_zero h1

/-- Whenever `ϕ.periods x ≠ ⊤` in a `T₁` space, the subspace topology on `ϕ.periods x` is
discrete. -/
theorem discreteTopology_periods_of_ne_top [T1Space α] (ϕ : Flow ℝ α) (x : α)
    (hne : ϕ.periods x ≠ ⊤) : DiscreteTopology (ϕ.periods x) := by
  have hnot : ∃ t : ℝ, ϕ t x ≠ x := by
    by_contra h
    push Not at h
    exact hne ((periods_eq_top_iff ϕ x).mpr h)
  rw [ϕ.periods_eq_zmultiples_minimalPeriod hnot]
  infer_instance

/-- For any closed orbit `γ : Flow.ClosedOrbit ϕ` in a `T₁` space, its multiplicity as a real
number equals the ratio `γ.period / γ.minimalPeriod`. -/
theorem closedOrbit_multiplicity_eq_div [T1Space α] (ϕ : Flow ℝ α) (γ : Flow.ClosedOrbit ϕ) :
    (γ.multiplicity : ℝ) = γ.period / γ.minimalPeriod := by
  have hpos : γ.minimalPeriod ≠ 0 := γ.minimalPeriod_pos.ne'
  rw [eq_div_iff hpos]
  exact γ.multiplicity_mul_minimalPeriod

end PeriodDichotomy

/-! ### 2. Circle Homeomorphism and Conjugacy for Periodic Orbits -/

section PeriodicOrbitCircle

variable {α : Type u} [TopologicalSpace α]

private def periodicOrbitCircleMap [T1Space α] (ϕ : Flow ℝ α) (x : α)
    (hT : 0 < ϕ.minimalPeriod x) : AddCircle (ϕ.minimalPeriod x) → ϕ.orbit x :=
  Quotient.lift (fun t : ℝ ↦ ⟨ϕ t x, ϕ.mem_orbit x t⟩) fun a b hab ↦ by
    have hrel : -a + b ∈ AddSubgroup.zmultiples (ϕ.minimalPeriod x) :=
      (QuotientAddGroup.leftRel_apply).mp hab
    have hsub : b - a ∈ AddSubgroup.zmultiples (ϕ.minimalPeriod x) := by
      simpa only [sub_eq_neg_add] using hrel
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
    have hx : ∃ u, ϕ u x ≠ x := by
      by_contra h
      push Not at h
      exact hT.ne' (ϕ.minimalPeriod_eq_zero_of_forall_apply_eq h)
    have hper : ϕ (b - a) x = x := (ϕ.apply_eq_self_iff_exists_zsmul hx).mpr ⟨k, hk⟩
    ext
    calc
      ϕ a x = ϕ a (ϕ (b - a) x) := by rw [hper]
      _ = ϕ (a + (b - a)) x := (ϕ.map_add a (b - a) x).symm
      _ = ϕ b x := by ring_nf

private theorem periodicOrbitCircleMap_coe [T1Space α] (ϕ : Flow ℝ α) (x : α)
    (hT : 0 < ϕ.minimalPeriod x) (t : ℝ) :
    (periodicOrbitCircleMap ϕ x hT (t : AddCircle (ϕ.minimalPeriod x)) : α) = ϕ t x :=
  rfl

private def periodicOrbitCircleEquiv [T1Space α] (ϕ : Flow ℝ α) (x : α)
    (hT : 0 < ϕ.minimalPeriod x) : AddCircle (ϕ.minimalPeriod x) ≃ ϕ.orbit x where
  toFun := periodicOrbitCircleMap ϕ x hT
  invFun y :=
    ((Classical.choose ((ϕ.mem_orbit_iff).mp y.2) : ℝ) : AddCircle (ϕ.minimalPeriod x))
  left_inv θ := by
    induction θ using QuotientAddGroup.induction_on with | _ t =>
    have hex : ∃ s : ℝ, ϕ s x = (⟨ϕ t x, ϕ.mem_orbit x t⟩ : ϕ.orbit x).1 :=
      (ϕ.mem_orbit_iff).mp (ϕ.mem_orbit x t)
    change ((Classical.choose hex : ℝ) : AddCircle (ϕ.minimalPeriod x)) =
      (t : AddCircle (ϕ.minimalPeriod x))
    have hspec : ϕ (Classical.choose hex) x = ϕ t x := Classical.choose_spec hex
    have hx : ∃ u, ϕ u x ≠ x := by
      by_contra h
      push Not at h
      exact hT.ne' (ϕ.minimalPeriod_eq_zero_of_forall_apply_eq h)
    have hdiff : ϕ (Classical.choose hex - t) x = x := by
      calc
        ϕ (Classical.choose hex - t) x
            = ϕ (-t + Classical.choose hex) x := by ring_nf
        _ = ϕ (-t) (ϕ (Classical.choose hex) x) := ϕ.map_add (-t) (Classical.choose hex) x
        _ = ϕ (-t) (ϕ t x) := by rw [hspec]
        _ = x := ϕ.map_neg_apply_map t x
    obtain ⟨k, hk⟩ := (ϕ.apply_eq_self_iff_exists_zsmul hx).mp hdiff
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-k, ?_⟩
    rw [neg_smul, hk]
    ring
  right_inv y := by
    ext
    exact Classical.choose_spec ((ϕ.mem_orbit_iff).mp y.2)

private theorem continuous_periodicOrbitCircleEquiv [T1Space α] (ϕ : Flow ℝ α) (x : α)
    (hT : 0 < ϕ.minimalPeriod x) : Continuous (periodicOrbitCircleEquiv ϕ x hT) := by
  change Continuous (periodicOrbitCircleMap ϕ x hT)
  rw [continuous_coinduced_dom]
  exact (ϕ.continuous continuous_id continuous_const).subtype_mk fun t ↦ ϕ.mem_orbit x t

/-- **Canonical circle homeomorphism for a periodic orbit.** In any Hausdorff (`T₂`) space `α`,
if `0 < ϕ.minimalPeriod x`, then `AddCircle (ϕ.minimalPeriod x)` is homeomorphic to the orbit
subspace `ϕ.orbit x`, mapping `[t]` to `ϕ t x`. -/
@[nolint defsWithUnderscore]
def periodicOrbit_homeomorph_addCircle [T2Space α] (ϕ : Flow ℝ α) (x : α)
    (hT : 0 < ϕ.minimalPeriod x) : AddCircle (ϕ.minimalPeriod x) ≃ₜ ϕ.orbit x :=
  have : Fact (0 < ϕ.minimalPeriod x) := ⟨hT⟩
  (continuous_periodicOrbitCircleEquiv ϕ x hT).homeoOfEquivCompactToT2
    (f := periodicOrbitCircleEquiv ϕ x hT)

@[simp]
theorem periodicOrbit_homeomorph_addCircle_coe [T2Space α] (ϕ : Flow ℝ α) (x : α)
    (hT : 0 < ϕ.minimalPeriod x) (t : ℝ) :
    (periodicOrbit_homeomorph_addCircle ϕ x hT (t : AddCircle (ϕ.minimalPeriod x)) : α) =
      ϕ t x := by
  change (periodicOrbitCircleMap ϕ x hT (t : AddCircle (ϕ.minimalPeriod x)) : α) = ϕ t x
  exact periodicOrbitCircleMap_coe ϕ x hT t

@[simp]
theorem periodicOrbit_homeomorph_addCircle_zero [T2Space α] (ϕ : Flow ℝ α) (x : α)
    (hT : 0 < ϕ.minimalPeriod x) :
    (periodicOrbit_homeomorph_addCircle ϕ x hT 0 : α) = x := by
  rw [← AddCircle.coe_zero, periodicOrbit_homeomorph_addCircle_coe, ϕ.map_zero_apply]

@[simp]
theorem periodicOrbit_homeomorph_addCircle_symm_apply [T2Space α] (ϕ : Flow ℝ α) (x : α)
    (hT : 0 < ϕ.minimalPeriod x) (t : ℝ) :
    (periodicOrbit_homeomorph_addCircle ϕ x hT).symm ⟨ϕ t x, ϕ.mem_orbit x t⟩ =
      (t : AddCircle (ϕ.minimalPeriod x)) := by
  rw [Homeomorph.symm_apply_eq]
  ext
  simp

/-- Translation equivariance of `periodicOrbit_homeomorph_addCircle`. -/
theorem periodicOrbit_homeomorph_addCircle_add [T2Space α] (ϕ : Flow ℝ α) (x : α)
    (hT : 0 < ϕ.minimalPeriod x) (t : ℝ) (θ : AddCircle (ϕ.minimalPeriod x)) :
    (periodicOrbit_homeomorph_addCircle ϕ x hT ((t : AddCircle (ϕ.minimalPeriod x)) + θ) : α) =
      ϕ t (periodicOrbit_homeomorph_addCircle ϕ x hT θ : α) := by
  induction θ using QuotientAddGroup.induction_on with | _ s =>
  rw [← AddCircle.coe_add, periodicOrbit_homeomorph_addCircle_coe,
    periodicOrbit_homeomorph_addCircle_coe, ϕ.map_add]

/-- `periodicOrbit_homeomorph_addCircle` is a topological conjugacy (and semiconjugacy) between
`AddCircle.translationFlow (ϕ.minimalPeriod x)` and the restricted flow
`ϕ.restrict (ϕ.isInvariant_orbit x)`. -/
theorem periodicOrbit_homeomorph_addCircle_isSemiconjugacy [T2Space α] (ϕ : Flow ℝ α) (x : α)
    (hT : 0 < ϕ.minimalPeriod x) :
    Flow.IsSemiconjugacy (periodicOrbit_homeomorph_addCircle ϕ x hT)
      (AddCircle.translationFlow (ϕ.minimalPeriod x))
      (ϕ.restrict (ϕ.isInvariant_orbit x)) where
  cont := (periodicOrbit_homeomorph_addCircle ϕ x hT).continuous
  surj := (periodicOrbit_homeomorph_addCircle ϕ x hT).surjective
  semiconj t θ := by
    ext
    rw [AddCircle.translationFlow_apply, add_comm, Flow.coe_restrict_apply]
    exact periodicOrbit_homeomorph_addCircle_add ϕ x hT t θ

/-- Rescaled circle homeomorphism `UnitAddCircle ≃ₜ ϕ.orbit x` for a periodic orbit in a `T₂`
space. -/
def periodicOrbitHomeomorphUnitAddCircle [T2Space α] (ϕ : Flow ℝ α) (x : α)
    (hT : 0 < ϕ.minimalPeriod x) : UnitAddCircle ≃ₜ ϕ.orbit x :=
  (AddCircle.homeomorphAddCircle (1 : ℝ) (ϕ.minimalPeriod x) one_ne_zero hT.ne').trans
    (periodicOrbit_homeomorph_addCircle ϕ x hT)

@[simp]
theorem periodicOrbitHomeomorphUnitAddCircle_coe [T2Space α] (ϕ : Flow ℝ α) (x : α)
    (hT : 0 < ϕ.minimalPeriod x) (s : ℝ) :
    (periodicOrbitHomeomorphUnitAddCircle ϕ x hT (s : UnitAddCircle) : α) =
      ϕ (s * ϕ.minimalPeriod x) x := by
  rw [periodicOrbitHomeomorphUnitAddCircle, Homeomorph.trans_apply,
    AddCircle.homeomorphAddCircle_apply_mk, inv_one, one_mul,
    periodicOrbit_homeomorph_addCircle_coe]

/-- Every periodic trajectory in a `T₂` space has orbit homeomorphic to
`AddCircle (ϕ.minimalPeriod γ.point)` and to `UnitAddCircle`. -/
theorem periodicTrajectory_exists_homeomorph_addCircle [T2Space α] (ϕ : Flow ℝ α)
    (γ : Flow.PeriodicTrajectory ϕ) :
    Nonempty (AddCircle (ϕ.minimalPeriod γ.point) ≃ₜ ϕ.orbit γ.point) ∧
      Nonempty (UnitAddCircle ≃ₜ ϕ.orbit γ.point) :=
  ⟨⟨periodicOrbit_homeomorph_addCircle ϕ γ.point γ.minimalPeriod_pos⟩,
    ⟨periodicOrbitHomeomorphUnitAddCircle ϕ γ.point γ.minimalPeriod_pos⟩⟩

/-- Every closed orbit `γ : Flow.ClosedOrbit ϕ` in a `T₂` space has support homeomorphic to
`AddCircle γ.minimalPeriod` and to `UnitAddCircle`. -/
theorem closedOrbit_exists_homeomorph_addCircle [T2Space α] (ϕ : Flow ℝ α)
    (γ : Flow.ClosedOrbit ϕ) :
    Nonempty (AddCircle γ.minimalPeriod ≃ₜ γ.support) ∧
      Nonempty (UnitAddCircle ≃ₜ γ.support) := by
  induction γ using Flow.ClosedOrbit.ind with | h γ =>
  rw [Flow.ClosedOrbit.minimalPeriod_mk, Flow.ClosedOrbit.support_mk]
  exact periodicTrajectory_exists_homeomorph_addCircle ϕ γ

end PeriodicOrbitCircle

/-! ### 3. Conjugacy Transport and Stable/Unstable Set Exclusion -/

section StableUnstableConjugacy

variable {α : Type u} {β : Type v} [TopologicalSpace α] [TopologicalSpace β]

/-- A homeomorphic semiconjugacy `e : α ≃ₜ β` between flows `ϕ` and `ψ` preserves period
subgroups: `ψ.periods (e x) = ϕ.periods x`. -/
theorem periods_map_of_conjugacy {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (x : α) :
    ψ.periods (e x) = ϕ.periods x := by
  ext t
  rw [Flow.mem_periods, Flow.mem_periods, ← hconj.semiconj t x]
  exact e.injective.eq_iff

private theorem minimalPeriod_eq_of_periods_eq [T1Space α] [T1Space β]
    (ϕ : Flow ℝ α) (ψ : Flow ℝ β) (x : α) (y : β)
    (h : ψ.periods y = ϕ.periods x) : ψ.minimalPeriod y = ϕ.minimalPeriod x := by
  have h1 : ∀ t : ℝ, ψ t y = y ↔ ϕ t x = x := fun t ↦ by
    rw [← Flow.mem_periods, ← Flow.mem_periods, h]
  by_cases hx : ∃ t : ℝ, ϕ t x ≠ x
  · have hy : ∃ t : ℝ, ψ t y ≠ y := by
      obtain ⟨t, ht⟩ := hx
      exact ⟨t, fun hty ↦ ht ((h1 t).mp hty)⟩
    have hzx := ϕ.periods_eq_zmultiples_minimalPeriod hx
    have hzy := ψ.periods_eq_zmultiples_minimalPeriod hy
    have hz : AddSubgroup.zmultiples (ψ.minimalPeriod y) =
        AddSubgroup.zmultiples (ϕ.minimalPeriod x) := by
      rw [← hzy, ← hzx, h]
    rcases (ϕ.minimalPeriod_nonneg x).eq_or_lt with h0 | hpos
    · have hbot : AddSubgroup.zmultiples (ψ.minimalPeriod y) = ⊥ := by
        rw [hz, ← h0, AddSubgroup.zmultiples_zero_eq_bot]
      have hy0 : ψ.minimalPeriod y = 0 := by
        by_contra hne
        have hmem : ψ.minimalPeriod y ∈ AddSubgroup.zmultiples (ψ.minimalPeriod y) :=
          AddSubgroup.mem_zmultiples _
        rw [hbot, AddSubgroup.mem_bot] at hmem
        exact hne hmem
      rw [hy0, h0]
    · have hypos : 0 < ψ.minimalPeriod y := by
        refine (ψ.minimalPeriod_nonneg y).lt_of_ne fun hy0 ↦ ?_
        have hbot : AddSubgroup.zmultiples (ϕ.minimalPeriod x) = ⊥ := by
          rw [← hz, ← hy0, AddSubgroup.zmultiples_zero_eq_bot]
        have hmem : ϕ.minimalPeriod x ∈ AddSubgroup.zmultiples (ϕ.minimalPeriod x) :=
          AddSubgroup.mem_zmultiples _
        rw [hbot, AddSubgroup.mem_bot] at hmem
        exact hpos.ne' hmem
      have hmem1 : ψ.minimalPeriod y ∈ AddSubgroup.zmultiples (ϕ.minimalPeriod x) := by
        rw [← hz]
        exact AddSubgroup.mem_zmultiples _
      have hmem2 : ϕ.minimalPeriod x ∈ AddSubgroup.zmultiples (ψ.minimalPeriod y) := by
        rw [hz]
        exact AddSubgroup.mem_zmultiples _
      obtain ⟨k₁, hk₁⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem1
      obtain ⟨k₂, hk₂⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem2
      rw [zsmul_eq_mul] at hk₁ hk₂
      have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := pos_of_mul_pos_left (hk₁ ▸ hypos) hpos.le
      have hk2_pos : (0 : ℝ) < (k₂ : ℝ) := pos_of_mul_pos_left (hk₂ ▸ hpos) hypos.le
      have hk1_ge : (1 : ℝ) ≤ (k₁ : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_pos.mp hk1_pos)
      have hk2_ge : (1 : ℝ) ≤ (k₂ : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_pos.mp hk2_pos)
      have hle1 : ϕ.minimalPeriod x ≤ ψ.minimalPeriod y := by
        rw [← hk₁]
        exact le_mul_of_one_le_left hpos.le hk1_ge
      have hle2 : ψ.minimalPeriod y ≤ ϕ.minimalPeriod x := by
        rw [← hk₂]
        exact le_mul_of_one_le_left hypos.le hk2_ge
      exact le_antisymm hle2 hle1
  · push Not at hx
    have hy : ∀ t : ℝ, ψ t y = y := fun t ↦ (h1 t).mpr (hx t)
    rw [ψ.minimalPeriod_eq_zero_of_forall_apply_eq hy,
      ϕ.minimalPeriod_eq_zero_of_forall_apply_eq hx]

/-- A homeomorphic semiconjugacy `e : α ≃ₜ β` between flows `ϕ` and `ψ` on a `T₁` space `α`
preserves minimal periods: `ψ.minimalPeriod (e x) = ϕ.minimalPeriod x`. -/
theorem minimalPeriod_map_of_conjugacy [T1Space α]
    {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (x : α) :
    ψ.minimalPeriod (e x) = ϕ.minimalPeriod x :=
  have : T1Space β := e.symm.isEmbedding.t1Space
  minimalPeriod_eq_of_periods_eq ϕ ψ x (e x) (periods_map_of_conjugacy e hconj x)

private theorem isSemiconjugacy_symm {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) : Flow.IsSemiconjugacy e.symm ψ ϕ where
  cont := e.symm.continuous
  surj := e.symm.surjective
  semiconj t y := e.map_flow_symm hconj t y

/-- Transport of periodic trajectories along a homeomorphic conjugacy `e : α ≃ₜ β`. -/
def periodicTrajectoryEquivOfConjugacy {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) :
    Flow.PeriodicTrajectory ϕ ≃ Flow.PeriodicTrajectory ψ where
  toFun γ :=
    { point := e γ.point
      period := γ.period
      period_pos := γ.period_pos
      apply_period := by rw [← hconj.semiconj γ.period γ.point, γ.apply_period]
      exists_apply_ne :=
        let ⟨t, ht⟩ := γ.exists_apply_ne
        ⟨t, by rw [← hconj.semiconj t γ.point]; exact e.injective.ne ht⟩ }
  invFun η :=
    { point := e.symm η.point
      period := η.period
      period_pos := η.period_pos
      apply_period := by
        rw [← (isSemiconjugacy_symm e hconj).semiconj η.period η.point, η.apply_period]
      exists_apply_ne :=
        let ⟨t, ht⟩ := η.exists_apply_ne
        ⟨t, by
          rw [← (isSemiconjugacy_symm e hconj).semiconj t η.point]
          exact e.symm.injective.ne ht⟩ }
  left_inv γ := by ext <;> simp
  right_inv η := by ext <;> simp

@[simp]
theorem periodicTrajectoryEquivOfConjugacy_point {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (γ : Flow.PeriodicTrajectory ϕ) :
    (periodicTrajectoryEquivOfConjugacy e hconj γ).point = e γ.point := by
  rfl

@[simp]
theorem periodicTrajectoryEquivOfConjugacy_period {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (γ : Flow.PeriodicTrajectory ϕ) :
    (periodicTrajectoryEquivOfConjugacy e hconj γ).period = γ.period := by
  rfl

@[simp]
theorem periodicTrajectoryEquivOfConjugacy_symm_point {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (η : Flow.PeriodicTrajectory ψ) :
    ((periodicTrajectoryEquivOfConjugacy e hconj).symm η).point = e.symm η.point := by
  rfl

@[simp]
theorem periodicTrajectoryEquivOfConjugacy_symm_period {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (η : Flow.PeriodicTrajectory ψ) :
    ((periodicTrajectoryEquivOfConjugacy e hconj).symm η).period = η.period := by
  rfl

/-- Conjugacy transport of periodic trajectories commutes with time-shift `vadd`. -/
theorem periodicTrajectoryEquivOfConjugacy_vadd {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (s : ℝ) (γ : Flow.PeriodicTrajectory ϕ) :
    periodicTrajectoryEquivOfConjugacy e hconj (s +ᵥ γ) =
      s +ᵥ periodicTrajectoryEquivOfConjugacy e hconj γ := by
  ext <;> simp [hconj.semiconj s γ.point]

/-- Conjugacy transport of periodic trajectories commutes with `k`-fold iteration. -/
theorem periodicTrajectoryEquivOfConjugacy_iterate {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (γ : Flow.PeriodicTrajectory ϕ) (k : ℕ+) :
    periodicTrajectoryEquivOfConjugacy e hconj (γ.iterate k) =
      (periodicTrajectoryEquivOfConjugacy e hconj γ).iterate k := by
  ext <;> simp

private noncomputable def closedOrbitToFun {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (c : Flow.ClosedOrbit ϕ) : Flow.ClosedOrbit ψ :=
  Flow.ClosedOrbit.mk
    (periodicTrajectoryEquivOfConjugacy e hconj
      (Classical.choose (Flow.ClosedOrbit.mk_surjective c)))

private theorem closedOrbitToFun_mk {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (γ : Flow.PeriodicTrajectory ϕ) :
    closedOrbitToFun e hconj (Flow.ClosedOrbit.mk γ) =
      Flow.ClosedOrbit.mk (periodicTrajectoryEquivOfConjugacy e hconj γ) := by
  have hmk : Flow.ClosedOrbit.mk
      (Classical.choose (Flow.ClosedOrbit.mk_surjective (Flow.ClosedOrbit.mk γ))) =
      Flow.ClosedOrbit.mk γ :=
    Classical.choose_spec (Flow.ClosedOrbit.mk_surjective (Flow.ClosedOrbit.mk γ))
  obtain ⟨s, hs⟩ := Flow.ClosedOrbit.mk_eq_mk_iff.mp hmk
  unfold closedOrbitToFun
  rw [← hs, periodicTrajectoryEquivOfConjugacy_vadd, Flow.ClosedOrbit.mk_vadd]

/-- Transport of closed orbits along a homeomorphic conjugacy `e : α ≃ₜ β`. -/
noncomputable def closedOrbitEquivOfConjugacy {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) : Flow.ClosedOrbit ϕ ≃ Flow.ClosedOrbit ψ where
  toFun := closedOrbitToFun e hconj
  invFun := closedOrbitToFun e.symm (isSemiconjugacy_symm e hconj)
  left_inv γ := by
    induction γ using Flow.ClosedOrbit.ind with | h γ =>
    rw [closedOrbitToFun_mk, closedOrbitToFun_mk]
    congr 1; ext <;> simp
  right_inv η := by
    induction η using Flow.ClosedOrbit.ind with | h η =>
    rw [closedOrbitToFun_mk, closedOrbitToFun_mk]
    congr 1; ext <;> simp

@[simp]
theorem closedOrbitEquivOfConjugacy_mk {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (γ : Flow.PeriodicTrajectory ϕ) :
    closedOrbitEquivOfConjugacy e hconj (Flow.ClosedOrbit.mk γ) =
      Flow.ClosedOrbit.mk (periodicTrajectoryEquivOfConjugacy e hconj γ) :=
  closedOrbitToFun_mk e hconj γ

@[simp]
theorem closedOrbitEquivOfConjugacy_period {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (γ : Flow.ClosedOrbit ϕ) :
    (closedOrbitEquivOfConjugacy e hconj γ).period = γ.period := by
  induction γ using Flow.ClosedOrbit.ind with | h γ => simp

@[simp]
theorem closedOrbitEquivOfConjugacy_minimalPeriod [T1Space α]
    {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (γ : Flow.ClosedOrbit ϕ) :
    (closedOrbitEquivOfConjugacy e hconj γ).minimalPeriod = γ.minimalPeriod := by
  induction γ using Flow.ClosedOrbit.ind with | h γ =>
  simp [minimalPeriod_map_of_conjugacy e hconj γ.point]

@[simp]
theorem closedOrbitEquivOfConjugacy_support {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (γ : Flow.ClosedOrbit ϕ) :
    (closedOrbitEquivOfConjugacy e hconj γ).support = e '' γ.support := by
  induction γ using Flow.ClosedOrbit.ind with | h γ =>
  rw [closedOrbitEquivOfConjugacy_mk, Flow.ClosedOrbit.support_mk, Flow.ClosedOrbit.support_mk,
    periodicTrajectoryEquivOfConjugacy_point]
  ext y
  rw [Flow.mem_orbit_iff, Set.mem_image]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨ϕ t γ.point, ⟨t, rfl⟩, by rw [hconj.semiconj t γ.point]; exact ht⟩
  · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, (hconj.semiconj t γ.point).symm⟩

/-- Homeomorphic conjugacy between flows on a `T₁` space preserves closed-orbit primitivity. -/
theorem closedOrbitEquivOfConjugacy_isPrimitive_iff [T1Space α]
    {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (γ : Flow.ClosedOrbit ϕ) :
    (closedOrbitEquivOfConjugacy e hconj γ).IsPrimitive ↔ γ.IsPrimitive := by
  simp only [Flow.ClosedOrbit.isPrimitive_iff, closedOrbitEquivOfConjugacy_period,
    closedOrbitEquivOfConjugacy_minimalPeriod]

@[simp]
theorem closedOrbitEquivOfConjugacy_multiplicity [T1Space α] [T1Space β]
    {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β) (hconj : Flow.IsSemiconjugacy e ϕ ψ)
    (γ : Flow.ClosedOrbit ϕ) :
    (closedOrbitEquivOfConjugacy e hconj γ).multiplicity = γ.multiplicity := by
  rw [Flow.ClosedOrbit.multiplicity_eq_iff, closedOrbitEquivOfConjugacy_minimalPeriod,
    closedOrbitEquivOfConjugacy_period, γ.multiplicity_mul_minimalPeriod]

@[simp]
theorem closedOrbitEquivOfConjugacy_iterate {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (γ : Flow.ClosedOrbit ϕ) (k : ℕ+) :
    closedOrbitEquivOfConjugacy e hconj (γ.iterate k) =
      (closedOrbitEquivOfConjugacy e hconj γ).iterate k := by
  induction γ using Flow.ClosedOrbit.ind with | h γ =>
  rw [Flow.ClosedOrbit.iterate_mk, closedOrbitEquivOfConjugacy_mk,
    periodicTrajectoryEquivOfConjugacy_iterate, closedOrbitEquivOfConjugacy_mk,
    Flow.ClosedOrbit.iterate_mk]

/-- Flow invariance and homeomorphic conjugacy transport of stable and unstable sets `ϕ.stableSet`
and `ϕ.unstableSet`. -/
theorem stableUnstableSet_flowInvariance_conjugacy {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (x : α) :
    IsInvariant ϕ (ϕ.stableSet x) ∧
      IsInvariant ϕ (ϕ.unstableSet x) ∧
      e '' ϕ.stableSet x = ψ.stableSet (e x) ∧
      e '' ϕ.unstableSet x = ψ.unstableSet (e x) :=
  ⟨ϕ.isInvariant_stableSet x, ϕ.isInvariant_unstableSet x,
    e.image_stableSet_eq hconj x, e.image_unstableSet_eq hconj x⟩

/-- Transport of connecting sets `ϕ.unstableSet p ∩ ϕ.stableSet q` under a homeomorphic
conjugacy `e : α ≃ₜ β`. -/
theorem image_connectingSet_of_conjugacy {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (p q : α) :
    e '' (ϕ.unstableSet p ∩ ϕ.stableSet q) = ψ.unstableSet (e p) ∩ ψ.stableSet (e q) := by
  rw [Set.image_inter e.injective, e.image_unstableSet_eq hconj p, e.image_stableSet_eq hconj q]

private theorem periodic_orbit_shift (ϕ : Flow ℝ α) {x : α} {T : ℝ}
    (hT : ϕ T x = x) (s u : ℝ) : ϕ (u + T) (ϕ s x) = ϕ u (ϕ s x) := by
  rw [add_comm u T, ϕ.map_add, ϕ.apply_comm T u, ϕ.apply_comm T s, hT]

/-- If `0 < ϕ.minimalPeriod x` in a `T₁` space, `x` cannot belong to the stable set `ϕ.stableSet q`
of any point `q`. -/
theorem not_mem_stableSet_of_minimalPeriod_pos [T1Space α] (ϕ : Flow ℝ α) {x q : α}
    (hT : 0 < ϕ.minimalPeriod x) : x ∉ ϕ.stableSet q := by
  intro hx
  obtain ⟨γ, rfl⟩ := (minimalPeriod_pos_iff_exists_periodicTrajectory ϕ x).mp hT
  have hper0 : Function.Periodic (fun t ↦ ϕ t γ.point) γ.period := fun u ↦ by
    simpa only [ϕ.map_zero_apply] using periodic_orbit_shift ϕ γ.apply_period 0 u
  have heq : γ.point = q :=
    Flow.eq_of_mem_stableSet_of_periodic hx γ.period_pos.ne' hper0
  obtain ⟨t, ht⟩ := γ.exists_apply_ne
  exact ht ((Flow.eq_of_mem_stableSet_of_periodic ((ϕ.isInvariant_stableSet q) t hx)
    γ.period_pos.ne' (periodic_orbit_shift ϕ γ.apply_period t)).trans heq.symm)

/-- If `0 < ϕ.minimalPeriod x` in a `T₁` space, `x` cannot belong to the unstable set
`ϕ.unstableSet q` of any point `q`. -/
theorem not_mem_unstableSet_of_minimalPeriod_pos [T1Space α] (ϕ : Flow ℝ α) {x q : α}
    (hT : 0 < ϕ.minimalPeriod x) : x ∉ ϕ.unstableSet q := by
  intro hx
  obtain ⟨γ, rfl⟩ := (minimalPeriod_pos_iff_exists_periodicTrajectory ϕ x).mp hT
  have hper0 : Function.Periodic (fun t ↦ ϕ t γ.point) γ.period := fun u ↦ by
    simpa only [ϕ.map_zero_apply] using periodic_orbit_shift ϕ γ.apply_period 0 u
  have heq : γ.point = q :=
    Flow.eq_of_mem_unstableSet_of_periodic hx γ.period_pos.ne' hper0
  obtain ⟨t, ht⟩ := γ.exists_apply_ne
  exact ht ((Flow.eq_of_mem_unstableSet_of_periodic ((ϕ.isInvariant_unstableSet q) t hx)
    γ.period_pos.ne' (periodic_orbit_shift ϕ γ.apply_period t)).trans heq.symm)

/-- Any point in `ϕ.stableSet q` (in a `T₁` space) has `ϕ.minimalPeriod x = 0`. -/
theorem minimalPeriod_eq_zero_of_mem_stableSet [T1Space α] (ϕ : Flow ℝ α) {x q : α}
    (hx : x ∈ ϕ.stableSet q) : ϕ.minimalPeriod x = 0 := by
  by_contra hne
  exact not_mem_stableSet_of_minimalPeriod_pos ϕ
    ((ϕ.minimalPeriod_nonneg x).lt_of_ne (Ne.symm hne)) hx

/-- Any point in `ϕ.unstableSet q` (in a `T₁` space) has `ϕ.minimalPeriod x = 0`. -/
theorem minimalPeriod_eq_zero_of_mem_unstableSet [T1Space α] (ϕ : Flow ℝ α) {x q : α}
    (hx : x ∈ ϕ.unstableSet q) : ϕ.minimalPeriod x = 0 := by
  by_contra hne
  exact not_mem_unstableSet_of_minimalPeriod_pos ϕ
    ((ϕ.minimalPeriod_nonneg x).lt_of_ne (Ne.symm hne)) hx

/-- A point `x ∈ ϕ.stableSet q` with `x ≠ q` in a `T₁` space has `ϕ.periods x = ⊥`. -/
theorem periods_eq_bot_of_mem_stableSet_ne [T1Space α] (ϕ : Flow ℝ α) {x q : α}
    (hx : x ∈ ϕ.stableSet q) (hxq : x ≠ q) : ϕ.periods x = ⊥ :=
  (periods_eq_bot_iff ϕ x).mpr (Flow.orbit_injective_of_mem_stableSet_of_ne hx hxq)

/-- A point `x ∈ ϕ.unstableSet q` with `x ≠ q` in a `T₁` space has `ϕ.periods x = ⊥`. -/
theorem periods_eq_bot_of_mem_unstableSet_ne [T1Space α] (ϕ : Flow ℝ α) {x q : α}
    (hx : x ∈ ϕ.unstableSet q) (hxq : x ≠ q) : ϕ.periods x = ⊥ :=
  (periods_eq_bot_iff ϕ x).mpr (Flow.orbit_injective_of_mem_unstableSet_of_ne hx hxq)

end StableUnstableConjugacy

/-! ### 4. Poincaré First-Return Time, First-Return Map, and Level-Crossing Bridge -/

section PoincareFirstReturn

variable {α : Type u} {β : Type v} [TopologicalSpace α] [TopologicalSpace β]

/-- The first-return time of a point `x` under a real flow `ϕ` to a section `S`: the infimum of
strictly positive hitting times `t > 0` with `ϕ t x ∈ S`. -/
def firstReturnTime (ϕ : Flow ℝ α) (S : Set α) (x : α) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ϕ t x ∈ S}

/-- The Poincaré first-return map of a flow `ϕ` on a section `S`: `ϕ (firstReturnTime ϕ S x) x`. -/
def poincareFirstReturn (ϕ : Flow ℝ α) (S : Set α) (x : α) : α :=
  ϕ (firstReturnTime ϕ S x) x

/-- Definitional unfolding of `firstReturnTime`. -/
theorem firstReturnTime_def (ϕ : Flow ℝ α) (S : Set α) (x : α) :
    firstReturnTime ϕ S x = sInf {t : ℝ | 0 < t ∧ ϕ t x ∈ S} := by
  rfl

/-- Definitional unfolding of `poincareFirstReturn`. -/
theorem poincareFirstReturn_def (ϕ : Flow ℝ α) (S : Set α) (x : α) :
    poincareFirstReturn ϕ S x = ϕ (firstReturnTime ϕ S x) x := by
  rfl

@[simp]
theorem firstReturnTime_empty (ϕ : Flow ℝ α) (x : α) :
    firstReturnTime ϕ ∅ x = 0 := by simp [firstReturnTime_def]

@[simp]
theorem poincareFirstReturn_empty (ϕ : Flow ℝ α) (x : α) :
    poincareFirstReturn ϕ ∅ x = x := by simp [poincareFirstReturn_def]

@[simp]
theorem firstReturnTime_univ (ϕ : Flow ℝ α) (x : α) :
    firstReturnTime ϕ Set.univ x = 0 := by
  simp only [firstReturnTime_def, mem_univ, and_true]
  exact csInf_Ioi

@[simp]
theorem poincareFirstReturn_univ (ϕ : Flow ℝ α) (x : α) :
    poincareFirstReturn ϕ Set.univ x = x := by simp [poincareFirstReturn_def]

/-- The first-return time `firstReturnTime ϕ S x` is always nonnegative. -/
theorem firstReturnTime_nonneg (ϕ : Flow ℝ α) (S : Set α) (x : α) :
    0 ≤ firstReturnTime ϕ S x :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le

/-- If `T` is the least positive hitting time of `S`, then `firstReturnTime ϕ S x = T`. -/
theorem firstReturnTime_eq_of_isLeast {ϕ : Flow ℝ α} {S : Set α} {x : α} {T : ℝ}
    (hT : IsLeast {t : ℝ | 0 < t ∧ ϕ t x ∈ S} T) : firstReturnTime ϕ S x = T :=
  hT.csInf_eq

/-- If `T` is the least positive hitting time of `S`, then `poincareFirstReturn ϕ S x = ϕ T x`. -/
theorem poincareFirstReturn_eq_of_isLeast {ϕ : Flow ℝ α} {S : Set α} {x : α} {T : ℝ}
    (hT : IsLeast {t : ℝ | 0 < t ∧ ϕ t x ∈ S} T) : poincareFirstReturn ϕ S x = ϕ T x := by
  rw [poincareFirstReturn_def, firstReturnTime_eq_of_isLeast hT]

/-- First-return time is antitone in the section `S` whenever positive hits exist for the smaller
section. -/
theorem firstReturnTime_anti {ϕ : Flow ℝ α} {S₁ S₂ : Set α} {x : α} (hsub : S₁ ⊆ S₂)
    (hne : {t : ℝ | 0 < t ∧ ϕ t x ∈ S₁}.Nonempty) :
    firstReturnTime ϕ S₂ x ≤ firstReturnTime ϕ S₁ x :=
  csInf_le_csInf ⟨0, fun _ ht ↦ ht.1.le⟩ hne fun _ ht ↦ ⟨ht.1, hsub ht.2⟩

/-- If `S` is closed, `x` returns to `S` at some positive time, and there is a uniform positive
delay `δ > 0` before any positive hit (`∀ s ∈ Ioo 0 δ, ϕ s x ∉ S`), then `{t > 0 | ϕ t x ∈ S}`
attains a least element `T > 0`. -/
theorem exists_isLeast_returnTime_of_closed_section (ϕ : Flow ℝ α) {S : Set α} (hS : IsClosed S)
    {x : α} (hret : ∃ t > 0, ϕ t x ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ s ∈ Set.Ioo 0 δ, ϕ s x ∉ S) :
    ∃ T, IsLeast {t : ℝ | 0 < t ∧ ϕ t x ∈ S} T := by
  let A : Set ℝ := {t : ℝ | δ ≤ t ∧ ϕ t x ∈ S}
  have hA_eq : {t : ℝ | 0 < t ∧ ϕ t x ∈ S} = A := by
    ext t
    simp only [A, mem_ofPred_eq, and_congr_left_iff]
    exact fun htS ↦ ⟨fun hp ↦ not_lt.mp fun hl ↦ hgap t ⟨hp, hl⟩ htS, fun hl ↦ hδ.trans_le hl⟩
  rw [hA_eq]
  have hA_closed : IsClosed A :=
    isClosed_Ici.inter (hS.preimage (ϕ.continuous continuous_id continuous_const))
  obtain ⟨t₀, ht₀pos, ht₀S⟩ := hret
  have ht₀A : t₀ ∈ A := ⟨not_lt.mp fun hlt ↦ hgap t₀ ⟨ht₀pos, hlt⟩ ht₀S, ht₀S⟩
  have hbdd : BddBelow A := ⟨δ, fun _ ht ↦ ht.1⟩
  exact ⟨sInf A, hA_closed.csInf_mem ⟨t₀, ht₀A⟩ hbdd, fun _ ht ↦ csInf_le hbdd ht⟩

/-- If `x ∈ S` has `0 < ϕ.minimalPeriod x` in a `T₁` space and its orbit meets `S` only at `x`,
then `firstReturnTime ϕ S x = ϕ.minimalPeriod x`. -/
theorem firstReturnTime_eq_minimalPeriod_of_singleton_inter [T1Space α] (ϕ : Flow ℝ α)
    {S : Set α} {x : α} (hx : x ∈ S) (hT : 0 < ϕ.minimalPeriod x)
    (hinter : ϕ.orbit x ∩ S = {x}) :
    firstReturnTime ϕ S x = ϕ.minimalPeriod x := by
  refine firstReturnTime_eq_of_isLeast ⟨⟨hT, ?_⟩, fun t ⟨htpos, htS⟩ ↦ ?_⟩
  · simpa only [ϕ.apply_minimalPeriod x] using hx
  · have hmem : ϕ t x ∈ ϕ.orbit x ∩ S := ⟨ϕ.mem_orbit x t, htS⟩
    rw [hinter, mem_singleton_iff] at hmem
    exact ϕ.minimalPeriod_le hmem htpos

/-- A fixed point `poincareFirstReturn ϕ S x = x` of the Poincaré first-return map, with positive
return time `T = firstReturnTime ϕ S x` and nonstationary orbit, defines a periodic trajectory
through `x` with period `T` (which is primitive when `ϕ.orbit x ∩ S = {x}`). -/
theorem periodicTrajectory_of_poincareFirstReturn_fixed [T1Space α] (ϕ : Flow ℝ α) {S : Set α}
    {x : α} (hfix : poincareFirstReturn ϕ S x = x)
    (hpos : 0 < firstReturnTime ϕ S x) (hnonstat : ∃ t : ℝ, ϕ t x ≠ x) :
    ∃ γ : Flow.PeriodicTrajectory ϕ,
      γ.point = x ∧ γ.period = firstReturnTime ϕ S x ∧
        (x ∈ S → ϕ.orbit x ∩ S = {x} → (Flow.ClosedOrbit.mk γ).IsPrimitive) := by
  refine ⟨⟨x, firstReturnTime ϕ S x, hpos, hfix, hnonstat⟩, rfl, rfl, fun hx hinter ↦ ?_⟩
  rw [Flow.ClosedOrbit.isPrimitive_iff, Flow.ClosedOrbit.period_mk,
    Flow.ClosedOrbit.minimalPeriod_mk]
  exact firstReturnTime_eq_minimalPeriod_of_singleton_inter ϕ hx
    (ϕ.minimalPeriod_pos_iff.2 ⟨hnonstat, firstReturnTime ϕ S x, hpos.ne', hfix⟩) hinter

/-- Homeomorphic conjugacy `e : α ≃ₜ β` commutes with `firstReturnTime` and
`poincareFirstReturn`. -/
theorem poincareFirstReturn_conj_of_conjugacy {ϕ : Flow ℝ α} {ψ : Flow ℝ β} (e : α ≃ₜ β)
    (hconj : Flow.IsSemiconjugacy e ϕ ψ) (S : Set α) (x : α) :
    firstReturnTime ψ (e '' S) (e x) = firstReturnTime ϕ S x ∧
      poincareFirstReturn ψ (e '' S) (e x) = e (poincareFirstReturn ϕ S x) := by
  have hset : {t : ℝ | 0 < t ∧ ψ t (e x) ∈ e '' S} = {t : ℝ | 0 < t ∧ ϕ t x ∈ S} := by
    ext t
    simp only [mem_ofPred_eq, ← hconj.semiconj t x, e.injective.mem_set_image]
  have htime : firstReturnTime ψ (e '' S) (e x) = firstReturnTime ϕ S x := by
    rw [firstReturnTime_def, firstReturnTime_def, hset]
  refine ⟨htime, ?_⟩
  rw [poincareFirstReturn_def, poincareFirstReturn_def, htime, hconj.semiconj]

/-- **Level-crossing and Poincaré first-return bridge.**
Let `Φ : Flow ℝ Y` be a flow semiconjugate via `π : Y → X` to `ϕ : Flow ℝ X`, with a strictly
decreasing observable `f : Y → ℝ` along the orbit of `y`, two levels `c₂ < c₁` with `f y = c₁` and
`∃ t, f (Φ t y) = c₂`, and a section `S ⊆ X` entered at `π y`, re-entered at crossing time
`τ = Flow.levelCrossingTime Φ f c₂ y`, and avoided on `(0, τ)`. Then:
1. `0 < τ`,
2. `firstReturnTime ϕ S (π y) = τ`,
3. `poincareFirstReturn ϕ S (π y) = ϕ τ (π y)` and `poincareFirstReturn ϕ S (π y) = π (Φ τ y)`,
4. `poincareFirstReturn ϕ S (π y) = π y` if and only if there is a periodic trajectory `γ` of `ϕ`
   with `γ.point = π y` and `γ.period = τ`,
5. if `ϕ.orbit (π y) ∩ S = {π y}` and `poincareFirstReturn ϕ S (π y) = π y`, then the closed
   orbit of `γ` is primitive (`τ = ϕ.minimalPeriod (π y)`). -/
theorem levelCrossing_poincareFirstReturn_fixedPoint {Y : Type u} {X : Type v}
    [TopologicalSpace Y] [TopologicalSpace X] [T1Space X]
    {Φ : Flow ℝ Y} {ϕ : Flow ℝ X} {π : Y → X} (hconj : Flow.IsSemiconjugacy π Φ ϕ)
    {f : Y → ℝ} {y : Y} (hanti : StrictAnti fun t ↦ f (Φ t y))
    {c₁ c₂ : ℝ} (hc : c₂ < c₁) (hy₁ : f y = c₁) (hy₂ : ∃ t, f (Φ t y) = c₂)
    {S : Set X} (hπy : π y ∈ S)
    (hcross : ϕ (Flow.levelCrossingTime Φ f c₂ y) (π y) ∈ S)
    (hgap : ∀ s ∈ Set.Ioo 0 (Flow.levelCrossingTime Φ f c₂ y), ϕ s (π y) ∉ S) :
    let τ := Flow.levelCrossingTime Φ f c₂ y
    0 < τ ∧
      firstReturnTime ϕ S (π y) = τ ∧
      poincareFirstReturn ϕ S (π y) = ϕ τ (π y) ∧
      poincareFirstReturn ϕ S (π y) = π (Φ τ y) ∧
      (poincareFirstReturn ϕ S (π y) = π y ↔
        ∃ γ : Flow.PeriodicTrajectory ϕ, γ.point = π y ∧ γ.period = τ) ∧
      (ϕ.orbit (π y) ∩ S = {π y} → poincareFirstReturn ϕ S (π y) = π y →
        ∃ γ : Flow.PeriodicTrajectory ϕ,
          γ.point = π y ∧ γ.period = τ ∧ (Flow.ClosedOrbit.mk γ).IsPrimitive) := by
  intro τ
  have hτpos : 0 < τ := by
    by_contra hle; push Not at hle
    have hge : f (Φ 0 y) ≤ f (Φ τ y) := hanti.antitone hle
    rw [Φ.map_zero_apply, hy₁, Flow.apply_flow_levelCrossingTime hy₂] at hge
    linarith
  have hleast : IsLeast {t : ℝ | 0 < t ∧ ϕ t (π y) ∈ S} τ :=
    ⟨⟨hτpos, hcross⟩, fun s ⟨hspos, hsS⟩ ↦ not_lt.mp fun hslt ↦ hgap s ⟨hspos, hslt⟩ hsS⟩
  have hret : firstReturnTime ϕ S (π y) = τ := firstReturnTime_eq_of_isLeast hleast
  have hmap : poincareFirstReturn ϕ S (π y) = ϕ τ (π y) := poincareFirstReturn_eq_of_isLeast hleast
  have hmap_lift : poincareFirstReturn ϕ S (π y) = π (Φ τ y) :=
    hmap.trans (hconj.semiconj τ y).symm
  have hnonstat : ∃ t : ℝ, ϕ t (π y) ≠ π y := by
    by_contra hstat; push Not at hstat
    obtain ⟨s, hs⟩ := nonempty_Ioo.mpr hτpos
    exact hgap s hs (by simpa only [hstat s] using hπy)
  have hiff : poincareFirstReturn ϕ S (π y) = π y ↔
      ∃ γ : Flow.PeriodicTrajectory ϕ, γ.point = π y ∧ γ.period = τ := by
    rw [hmap]
    exact ⟨fun hfix ↦ ⟨⟨π y, τ, hτpos, hfix, hnonstat⟩, rfl, rfl⟩,
      fun ⟨γ, hpt, hper⟩ ↦ by rw [← hpt, ← hper]; exact γ.apply_period⟩
  refine ⟨hτpos, hret, hmap, hmap_lift, hiff, fun hinter hfix ↦ ?_⟩
  obtain ⟨γ, hpt, hper⟩ := hiff.mp hfix
  refine ⟨γ, hpt, hper, ?_⟩
  rw [Flow.ClosedOrbit.isPrimitive_iff, Flow.ClosedOrbit.period_mk,
    Flow.ClosedOrbit.minimalPeriod_mk]
  have hmin : 0 < ϕ.minimalPeriod γ.point := γ.minimalPeriod_pos
  rw [hpt] at hmin ⊢
  rw [hper, ← firstReturnTime_eq_minimalPeriod_of_singleton_inter ϕ hπy hmin hinter, hret]

end PoincareFirstReturn

/-! ### 5. Time-Dependent Suspension Flow, Trajectory Equivalence, and Stroboscopic Return -/

section TimeDependentSuspension

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The autonomous suspension flow `Flow ℝ (ℝ × E)` of a time-dependent vector field `v` whose
suspension `TauCeti.timeDependentSuspension v` is globally Lipschitz. -/
def suspensionFlow (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) : Flow ℝ (ℝ × E) :=
  TauCeti.flowOfLipschitz (TauCeti.timeDependentSuspension v) hv

@[simp]
theorem suspensionFlow_apply (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) (r s : ℝ) (x : E) :
    suspensionFlow v hv r (s, x) = (s + r, TauCeti.timeDependentFlow v hv s (s + r) x) := by
  rw [suspensionFlow, TauCeti.flowOfLipschitz_apply]
  simpa only [add_sub_cancel_left] using TauCeti.globalSolution_timeDependentSuspension v hv s (s +
    r) x

@[simp]
theorem suspensionFlow_fst (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) (r : ℝ) (p : ℝ × E) :
    (suspensionFlow v hv r p).1 = p.1 + r := by rcases p with ⟨s, x⟩; simp

@[simp]
theorem suspensionFlow_snd (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) (r : ℝ) (p : ℝ × E) :
    (suspensionFlow v hv r p).2 = TauCeti.timeDependentFlow v hv p.1 (p.1 + r) p.2 := by
  rcases p with ⟨s, x⟩; simp

/-- Every point of `ℝ × E` has trivial period subgroup under `suspensionFlow v hv`. -/
@[simp]
theorem suspensionFlow_periods_eq_bot (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) (p : ℝ × E) :
    (suspensionFlow v hv).periods p = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro r hr
  have hfst : (suspensionFlow v hv r p).1 = p.1 := congrArg Prod.fst ((Flow.mem_periods _).mp hr)
  rw [suspensionFlow_fst] at hfst
  linarith

/-- **Autonomous suspension trajectory equivalence.** Global solutions `y : ℝ → E` of the
nonautonomous ODE `y'(t) = v(t, y(t))` correspond bijectively to clock-synchronized autonomous
trajectories `z : ℝ → ℝ × E` of `suspensionFlow v hv` satisfying `(z s).1 = s`. -/
@[nolint defsWithUnderscore]
def timeDependentSuspension_autonomousEquiv (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) (s : ℝ) :
    {y : ℝ → E // ∀ t : ℝ, HasDerivAt y (v t (y t)) t} ≃
      {z : ℝ → ℝ × E // (z s).1 = s ∧ ∀ t : ℝ, z t = suspensionFlow v hv (t - s) (z s)} where
  toFun y :=
    ⟨fun t ↦ (t, y.1 t), rfl, fun t ↦ by
      have hsol := TauCeti.eq_timeDependentFlow v hv y.2 s t
      have harg : s + (t - s) = t := by ring
      rw [suspensionFlow_apply, harg, ← hsol]⟩
  invFun z :=
    ⟨fun t ↦ (z.1 t).2, fun t ↦ by
      have hz : (fun u ↦ (z.1 u).2) = fun u ↦ TauCeti.timeDependentFlow v hv s u (z.1 s).2 := by
        funext u
        have harg : s + (u - s) = u := by ring
        rw [z.2.2 u, ← Prod.mk.eta (p := z.1 s), z.2.1, suspensionFlow_apply, harg]
      rw [hz]
      exact TauCeti.hasDerivAt_timeDependentFlow v hv s t (z.1 s).2⟩
  left_inv y := by ext t; rfl
  right_inv z := by
    ext t
    · have hzt := congrArg Prod.fst (z.2.2 t)
      rw [suspensionFlow_fst, z.2.1] at hzt; linarith
    · rfl

@[simp]
theorem timeDependentSuspension_autonomousEquiv_apply (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) (s : ℝ)
    (y : {y : ℝ → E // ∀ t : ℝ, HasDerivAt y (v t (y t)) t}) (t : ℝ) :
    (timeDependentSuspension_autonomousEquiv v hv s y).1 t = (t, y.1 t) := by
  rfl

@[simp]
theorem timeDependentSuspension_autonomousEquiv_symm_apply (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) (s : ℝ)
    (z : {z : ℝ → ℝ × E // (z s).1 = s ∧ ∀ t : ℝ, z t = suspensionFlow v hv (t - s) (z s)})
    (t : ℝ) :
    ((timeDependentSuspension_autonomousEquiv v hv s).symm z).1 t = (z.1 t).2 := by
  rfl

omit [CompleteSpace E] in
private theorem fst_eq_of_hasDerivAt_suspension {v : ℝ → E → E} {z : ℝ → ℝ × E}
    (hz : ∀ t : ℝ, HasDerivAt z (TauCeti.timeDependentSuspension v (z t)) t)
    {s : ℝ} (hs : (z s).1 = s) (u : ℝ) : (z u).1 = u := by
  have hderiv : ∀ q : ℝ, HasDerivAt (fun r ↦ (z r).1 - r) 0 q := fun q ↦ by
    have hq := (hz q).hasFDerivAt.fst.hasDerivAt
    have hq1 : HasDerivAt (fun r ↦ (z r).1) 1 q := by
      have hfst :
          ((ContinuousLinearMap.fst ℝ ℝ E).comp
            (ContinuousLinearMap.toSpanSingleton ℝ (TauCeti.timeDependentSuspension v (z q)))) 1 =
            1 := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          one_smul, ContinuousLinearMap.coe_fst']
        rw [← Prod.mk.eta (p := z q), TauCeti.timeDependentSuspension_apply]
      rwa [hfst] at hq
    have hsub : HasDerivAt (fun r ↦ (z r).1 - r) (1 - 1) q := hq1.sub (hasDerivAt_id q)
    simpa only [sub_self] using hsub
  have hconst := is_const_of_deriv_eq_zero (fun q ↦ (hderiv q).differentiableAt)
    (fun q ↦ (hderiv q).deriv) u s
  linarith

omit [CompleteSpace E] in
/-- Equivalence between global solutions of `y'(t) = v(t, y(t))` and global integral curves of the
autonomous suspended vector field `TauCeti.timeDependentSuspension v` anchored at `(z s).1 = s`. -/
def timeDependentSuspensionOdeSolutionEquiv (v : ℝ → E → E) (s : ℝ) :
    {y : ℝ → E // ∀ t : ℝ, HasDerivAt y (v t (y t)) t} ≃
      {z : ℝ → ℝ × E //
        (z s).1 = s ∧ ∀ t : ℝ, HasDerivAt z (TauCeti.timeDependentSuspension v (z t)) t} where
  toFun y :=
    ⟨fun t ↦ (t, y.1 t), rfl, fun t ↦ by
      rw [TauCeti.timeDependentSuspension_apply]
      exact (hasDerivAt_id t).prodMk (y.2 t)⟩
  invFun z :=
    ⟨fun t ↦ (z.1 t).2, fun t ↦ by
      have hfst := fst_eq_of_hasDerivAt_suspension z.2.2 z.2.1 t
      have hsnd := (z.2.2 t).hasFDerivAt.snd.hasDerivAt
      have hval :
          ((ContinuousLinearMap.snd ℝ ℝ E).comp
            (ContinuousLinearMap.toSpanSingleton ℝ
              (TauCeti.timeDependentSuspension v (z.1 t)))) 1 = v t (z.1 t).2 := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          one_smul, ContinuousLinearMap.coe_snd']
        rw [← Prod.mk.eta (p := z.1 t), TauCeti.timeDependentSuspension_apply, hfst]
      rwa [hval] at hsnd⟩
  left_inv y := by ext t; rfl
  right_inv z := by
    ext t
    · exact (fst_eq_of_hasDerivAt_suspension z.2.2 z.2.1 t).symm
    · rfl

omit [CompleteSpace E] in
@[simp]
theorem timeDependentSuspensionOdeSolutionEquiv_apply (v : ℝ → E → E) (s : ℝ)
    (y : {y : ℝ → E // ∀ t : ℝ, HasDerivAt y (v t (y t)) t}) (t : ℝ) :
    (timeDependentSuspensionOdeSolutionEquiv v s y).1 t = (t, y.1 t) := by
  rfl

omit [CompleteSpace E] in
@[simp]
theorem timeDependentSuspensionOdeSolutionEquiv_symm_apply (v : ℝ → E → E) (s : ℝ)
    (z : {z : ℝ → ℝ × E //
      (z s).1 = s ∧ ∀ t : ℝ, HasDerivAt z (TauCeti.timeDependentSuspension v (z t)) t})
    (t : ℝ) :
    ((timeDependentSuspensionOdeSolutionEquiv v s).symm z).1 t = (z.1 t).2 := by
  rfl

/-- Evaluation at time `s` identifies global solutions of `y'(t) = v(t, y(t))` with `E`. -/
def timeDependentSolutionEquivInitialValue (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) (s : ℝ) :
    {y : ℝ → E // ∀ t : ℝ, HasDerivAt y (v t (y t)) t} ≃ E where
  toFun y := y.1 s
  invFun x := ⟨fun t ↦ TauCeti.timeDependentFlow v hv s t x,
    fun t ↦ TauCeti.hasDerivAt_timeDependentFlow v hv s t x⟩
  left_inv y := Subtype.ext (funext (TauCeti.eq_timeDependentFlow v hv y.2 s)).symm
  right_inv x := TauCeti.timeDependentFlow_self v hv s x

@[simp]
theorem timeDependentSolutionEquivInitialValue_apply (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) (s : ℝ)
    (y : {y : ℝ → E // ∀ t : ℝ, HasDerivAt y (v t (y t)) t}) :
    timeDependentSolutionEquivInitialValue v hv s y = y.1 s := by
  rfl

@[simp]
theorem timeDependentSolutionEquivInitialValue_symm_apply (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) (s : ℝ) (x : E) (t : ℝ) :
    ((timeDependentSolutionEquivInitialValue v hv s).symm x).1 t =
      TauCeti.timeDependentFlow v hv s t x := by
  rfl

private theorem timeDependentFlow_add_zsmul {v : ℝ → E → E} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) {T : ℝ}
    (hT : Function.Periodic v T) (k : ℤ) (s t : ℝ) (x : E) :
    TauCeti.timeDependentFlow v hv (s + k • T) (t + k • T) x =
      TauCeti.timeDependentFlow v hv s t x :=
  TauCeti.timeDependentFlow_add_period hv (hT.zsmul k) s t x

private def periodicSuspensionFun {v : ℝ → E → E} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) {T : ℝ}
    (hT : Function.Periodic v T) (r : ℝ) (p : AddCircle T × E) : AddCircle T × E :=
  Quotient.liftOn' p.1
    (fun s ↦ (((s + r : ℝ) : AddCircle T), TauCeti.timeDependentFlow v hv s (s + r) p.2))
    (fun s₁ s₂ h ↦ by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.leftRel_apply).mp h)
      have hs₂ : s₂ = s₁ + k • T := by linarith
      ext
      · change ((s₁ + r : ℝ) : AddCircle T) = ((s₂ + r : ℝ) : AddCircle T)
        rw [hs₂, add_right_comm]
        have hcoe : (((s₁ + r) + k • T : ℝ) : AddCircle T) = ((s₁ + r : ℝ) : AddCircle T) := by
          rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
        exact hcoe.symm
      · simp only [hs₂, add_right_comm]
        exact (timeDependentFlow_add_zsmul hv hT k s₁ (s₁ + r) p.2).symm)

private theorem periodicSuspensionFun_coe {v : ℝ → E → E} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) {T : ℝ}
    (hT : Function.Periodic v T) (r s : ℝ) (x : E) :
    periodicSuspensionFun hv hT r ((s : AddCircle T), x) =
      (((s + r : ℝ) : AddCircle T), TauCeti.timeDependentFlow v hv s (s + r) x) :=
  rfl

private theorem continuous_periodicSuspensionFun {v : ℝ → E → E} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) {T : ℝ}
    (hT : Function.Periodic v T) :
    Continuous fun q : ℝ × (AddCircle T × E) ↦ periodicSuspensionFun hv hT q.1 q.2 := by
  let q₁ : ℝ → AddCircle T := QuotientAddGroup.mk' (AddSubgroup.zmultiples T)
  let q₂ : ℝ × E → AddCircle T × E := Prod.map q₁ id
  let qmap : ℝ × (ℝ × E) → ℝ × (AddCircle T × E) := Prod.map id q₂
  have hq₁ : IsOpenQuotientMap q₁ :=
    QuotientGroup.isOpenQuotientMap_mk (N := (AddSubgroup.zmultiples T).toSubgroup)
  have hq : IsQuotientMap qmap :=
    (IsOpenQuotientMap.id.prodMap (hq₁.prodMap IsOpenQuotientMap.id)).isQuotientMap
  rw [hq.continuous_iff]
  have hcomp : (fun q : ℝ × (AddCircle T × E) ↦ periodicSuspensionFun hv hT q.1 q.2) ∘ qmap =
      fun q : ℝ × (ℝ × E) ↦
        (((q.2.1 + q.1 : ℝ) : AddCircle T),
          TauCeti.timeDependentFlow v hv q.2.1 (q.2.1 + q.1) q.2.2) := by
    ext q <;> rfl
  rw [hcomp]
  exact ((AddCircle.continuous_mk' (p := T)).comp (continuous_snd.fst.add continuous_fst)).prodMk
    ((TauCeti.continuous_timeDependentFlow v hv).comp
      ((continuous_snd.fst.prodMk (continuous_snd.fst.add continuous_fst)).prodMk
        continuous_snd.snd))

/-- For a `T`-periodic time-dependent vector field `v`, the suspended flow descends to an
autonomous flow `periodicSuspensionFlow v hv hT : Flow ℝ (AddCircle T × E)` on the phase
cylinder. -/
def periodicSuspensionFlow (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) {T : ℝ}
    (hT : Function.Periodic v T) : Flow ℝ (AddCircle T × E) where
  toFun := periodicSuspensionFun hv hT
  cont' := continuous_periodicSuspensionFun hv hT
  map_add' r₁ r₂ p := by
    rcases p with ⟨θ, x⟩
    induction θ using QuotientAddGroup.induction_on with | _ s =>
    simp only [periodicSuspensionFun_coe]
    ext
    · change ((s + (r₁ + r₂) : ℝ) : AddCircle T) = ((s + r₂ + r₁ : ℝ) : AddCircle T)
      congr 1; ring
    · dsimp only
      have harg : s + (r₁ + r₂) = s + r₂ + r₁ := by ring
      rw [harg]
      exact (TauCeti.timeDependentFlow_trans v hv s (s + r₂) (s + r₂ + r₁) x).symm
  map_zero' p := by
    rcases p with ⟨θ, x⟩
    induction θ using QuotientAddGroup.induction_on with | _ s =>
    simp [periodicSuspensionFun_coe]

@[simp]
theorem periodicSuspensionFlow_apply_coe (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) {T : ℝ}
    (hT : Function.Periodic v T) (r s : ℝ) (x : E) :
    periodicSuspensionFlow v hv hT r ((s : AddCircle T), x) =
      (((s + r : ℝ) : AddCircle T), TauCeti.timeDependentFlow v hv s (s + r) x) := by
  rfl

/-- The quotient projection `(s, x) ↦ ((s : AddCircle T), x)` is a topological semiconjugacy
from `suspensionFlow v hv` on `ℝ × E` to `periodicSuspensionFlow v hv hT` on `AddCircle T × E`. -/
theorem periodicSuspensionFlow_isSemiconjugacy (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) {T : ℝ}
    (hT : Function.Periodic v T) :
    Flow.IsSemiconjugacy (fun p : ℝ × E ↦ ((p.1 : AddCircle T), p.2))
      (suspensionFlow v hv) (periodicSuspensionFlow v hv hT) where
  cont := ((AddCircle.continuous_mk' (p := T)).comp continuous_fst).prodMk continuous_snd
  surj p := by
    rcases p with ⟨θ, x⟩
    induction θ using QuotientAddGroup.induction_on with | _ s =>
    exact ⟨(s, x), rfl⟩
  semiconj r p := by rcases p with ⟨s, x⟩; simp

private theorem coe_addCircle_ne_zero_of_Ioo {T t : ℝ} (hTpos : 0 < T) (htpos : 0 < t)
    (htlt : t < T) : (t : AddCircle T) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨k, hk⟩
  rw [zsmul_eq_mul] at hk
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Int.add_one_le_iff.mpr
      (Int.cast_pos.mp (pos_of_mul_pos_left (hk ▸ htpos) hTpos.le))
  linarith [le_mul_of_one_le_left hTpos.le hk_ge]

/-- On the transverse section `{p : AddCircle T × E | p.1 = 0}` of `periodicSuspensionFlow`,
the first-return time of `(0, x)` is `T` (for `0 < T`) and the Poincaré first-return map
evaluates to `(0, TauCeti.timeDependentFlow v hv 0 T x)`. -/
theorem periodicSuspensionFlow_poincareFirstReturn (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) {T : ℝ}
    (hT : Function.Periodic v T) (hTpos : 0 < T) (x : E) :
    let S₀ : Set (AddCircle T × E) := {p | p.1 = 0}
    firstReturnTime (periodicSuspensionFlow v hv hT) S₀ (0, x) = T ∧
      poincareFirstReturn (periodicSuspensionFlow v hv hT) S₀ (0, x) =
        (0, TauCeti.timeDependentFlow v hv 0 T x) := by
  intro S₀
  have hzero : (0 : AddCircle T) = ((0 : ℝ) : AddCircle T) := rfl
  have hret_mem : periodicSuspensionFlow v hv hT T (0, x) ∈ S₀ := by
    rw [hzero, periodicSuspensionFlow_apply_coe]
    simp [S₀, AddCircle.coe_period]
  have hleast : IsLeast {t : ℝ | 0 < t ∧ periodicSuspensionFlow v hv hT t (0, x) ∈ S₀} T := by
    refine ⟨⟨hTpos, hret_mem⟩, fun t ⟨htpos, htS⟩ ↦ not_lt.mp fun hlt ↦ ?_⟩
    rw [hzero, periodicSuspensionFlow_apply_coe, zero_add] at htS
    exact coe_addCircle_ne_zero_of_Ioo hTpos htpos hlt htS
  refine ⟨firstReturnTime_eq_of_isLeast hleast, ?_⟩
  rw [poincareFirstReturn_eq_of_isLeast hleast, hzero, periodicSuspensionFlow_apply_coe]
  simp [AddCircle.coe_period]

/-- For `0 < T`, `T`-periodic global solutions of `y'(t) = v(t, y(t))` correspond bijectively to
fixed points of the stroboscopic Poincaré map `x ↦ (poincareFirstReturn ... (0, x)).2`. -/
def periodicSuspensionPeriodicSolutionEquivFixedPoints (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) {T : ℝ}
    (hT : Function.Periodic v T) (hTpos : 0 < T) :
    {y : ℝ → E // (∀ t, HasDerivAt y (v t (y t)) t) ∧ ∀ t, y (t + T) = y t} ≃
      fixedPoints (fun x : E ↦
        (poincareFirstReturn (periodicSuspensionFlow v hv hT) {p | p.1 = 0} (0, x)).2) :=
  (TauCeti.periodicSolutionEquivFixedPoints hv hT 0).trans
    (Equiv.subtypeEquivRight fun x ↦ by
      simp only [mem_fixedPoints, IsFixedPt,
        (periodicSuspensionFlow_poincareFirstReturn v hv hT hTpos x).2, zero_add])

@[simp]
theorem periodicSuspensionPeriodicSolutionEquivFixedPoints_apply (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) {T : ℝ}
    (hT : Function.Periodic v T) (hTpos : 0 < T)
    (y : {y : ℝ → E // (∀ t, HasDerivAt y (v t (y t)) t) ∧ ∀ t, y (t + T) = y t}) :
    ((periodicSuspensionPeriodicSolutionEquivFixedPoints v hv hT hTpos y : E)) = y.1 0 := by
  simp [periodicSuspensionPeriodicSolutionEquivFixedPoints]

@[simp]
theorem periodicSuspensionPeriodicSolutionEquivFixedPoints_symm_apply (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) {T : ℝ}
    (hT : Function.Periodic v T) (hTpos : 0 < T)
    (x : fixedPoints (fun x : E ↦
      (poincareFirstReturn (periodicSuspensionFlow v hv hT) {p | p.1 = 0} (0, x)).2))
    (t : ℝ) :
    ((periodicSuspensionPeriodicSolutionEquivFixedPoints v hv hT hTpos).symm x).1 t =
      TauCeti.timeDependentFlow v hv 0 t x.1 := by
  simp [periodicSuspensionPeriodicSolutionEquivFixedPoints]

/-- For `0 < T`, a point `(0, x) ∈ AddCircle T × E` is fixed by the stroboscopic Poincaré map of
`periodicSuspensionFlow v hv hT` if and only if `(0, x)` is the base point of a `T`-periodic
trajectory of `periodicSuspensionFlow v hv hT`. -/
theorem periodicSuspensionFlow_poincareFirstReturn_fixed_iff (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) {T : ℝ}
    (hT : Function.Periodic v T) (hTpos : 0 < T) (x : E) :
    poincareFirstReturn (periodicSuspensionFlow v hv hT) {p | p.1 = 0} (0, x) = (0, x) ↔
      ∃ γ : Flow.PeriodicTrajectory (periodicSuspensionFlow v hv hT),
        γ.point = (0, x) ∧ γ.period = T := by
  have hret := periodicSuspensionFlow_poincareFirstReturn v hv hT hTpos x
  have hzero : (0 : AddCircle T) = ((0 : ℝ) : AddCircle T) := rfl
  have hnonstat : ∃ t : ℝ, periodicSuspensionFlow v hv hT t (0, x) ≠ (0, x) := by
    refine ⟨T / 2, fun heq ↦ ?_⟩
    rw [hzero, periodicSuspensionFlow_apply_coe, zero_add] at heq
    exact coe_addCircle_ne_zero_of_Ioo hTpos (half_pos hTpos) (half_lt_self hTpos)
      (congrArg Prod.fst heq)
  constructor
  · intro hfix
    refine ⟨⟨(0, x), T, hTpos, ?_, hnonstat⟩, rfl, rfl⟩
    have happ : periodicSuspensionFlow v hv hT
        (firstReturnTime (periodicSuspensionFlow v hv hT) {p | p.1 = 0} (0, x)) (0, x) = (0, x) :=
      hfix
    rwa [hret.1] at happ
  · rintro ⟨γ, hpt, hper⟩
    rw [hret.2]
    have happ : periodicSuspensionFlow v hv hT γ.period (0, x) = (0, x) := by
      rw [← hpt]; exact γ.apply_period
    have happT : periodicSuspensionFlow v hv hT T (0, x) = (0, x) := by
      convert happ using 2; exact hper.symm
    rw [hzero, periodicSuspensionFlow_apply_coe, zero_add] at happT
    have hsnd : TauCeti.timeDependentFlow v hv 0 T x = x := congrArg Prod.snd happT
    rw [hsnd]

end TimeDependentSuspension

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete witness for the periodic branch (`0 < minimalPeriod`), the circle homeomorphism
`AddCircle 1 ≃ₜ orbit`, and the level-crossing / Poincaré first-return bridge using the translation
flow on `UnitAddCircle` with lifted flow `(t, x) ↦ x + t` on `ℝ`, observable `f(x) = -x`, levels
`c₂ = -1 < 0 = c₁`, and transverse section `S = {0}`. -/
theorem addCircle_levelCrossing_poincareFirstReturn_witness :
    let Φ : Flow ℝ ℝ :=
      { toFun := fun t x ↦ x + t
        cont' := continuous_snd.add continuous_fst
        map_add' := fun t₁ t₂ x ↦ by ring
        map_zero' := fun x ↦ by ring }
    let ϕ : Flow ℝ UnitAddCircle := AddCircle.translationFlow 1
    let π : ℝ → UnitAddCircle := fun x ↦ (x : UnitAddCircle)
    let f : ℝ → ℝ := fun x ↦ -x
    let S : Set UnitAddCircle := {0}
    Flow.IsSemiconjugacy π Φ ϕ ∧
      (StrictAnti fun t ↦ f (Φ t 0)) ∧
      (0 : ℝ) < ϕ.minimalPeriod (0 : UnitAddCircle) ∧
      ϕ.periods (0 : UnitAddCircle) = AddSubgroup.zmultiples (ϕ.minimalPeriod (0 : UnitAddCircle)) ∧
      Nonempty (AddCircle (ϕ.minimalPeriod (0 : UnitAddCircle)) ≃ₜ ϕ.orbit (0 : UnitAddCircle)) ∧
      Flow.levelCrossingTime Φ f (-1) 0 = 1 ∧
      firstReturnTime ϕ S (0 : UnitAddCircle) = 1 ∧
      poincareFirstReturn ϕ S (0 : UnitAddCircle) = (0 : UnitAddCircle) ∧
      ∃ γ : Flow.PeriodicTrajectory ϕ,
        γ.point = (0 : UnitAddCircle) ∧ γ.period = 1 ∧ (Flow.ClosedOrbit.mk γ).IsPrimitive := by
  intro Φ ϕ π f S
  have hconj : Flow.IsSemiconjugacy π Φ ϕ :=
    { cont := AddCircle.continuous_mk' (p := (1 : ℝ))
      surj := fun θ ↦ by
        induction θ using QuotientAddGroup.induction_on with | _ x => exact ⟨x, rfl⟩
      semiconj := fun t x ↦ by
        change ((x + t : ℝ) : UnitAddCircle) = AddCircle.translationFlow 1 t (x : UnitAddCircle)
        rw [AddCircle.translationFlow_apply, AddCircle.coe_add, add_comm] }
  have hanti : StrictAnti fun t ↦ f (Φ t 0) := fun a b hab ↦ by
    change -(0 + b) < -(0 + a); linarith
  have h1 : ϕ 1 (0 : UnitAddCircle) = 0 := by simp [ϕ, AddCircle.coe_period]
  have hnonstat : ∃ t : ℝ, ϕ t (0 : UnitAddCircle) ≠ 0 := by
    refine ⟨(1 / 2 : ℝ), ?_⟩
    rw [AddCircle.translationFlow_apply, zero_add]
    exact coe_addCircle_ne_zero_of_Ioo one_pos (by norm_num) (by norm_num)
  have hTpos : (0 : ℝ) < ϕ.minimalPeriod (0 : UnitAddCircle) :=
    ϕ.minimalPeriod_pos_iff.mpr ⟨hnonstat, 1, one_ne_zero, h1⟩
  have hmin1 : ϕ.minimalPeriod (0 : UnitAddCircle) = 1 := by
    have hle : ϕ.minimalPeriod (0 : UnitAddCircle) ≤ 1 := ϕ.minimalPeriod_le h1 one_pos
    have happly := ϕ.apply_minimalPeriod 0
    rw [AddCircle.translationFlow_apply, zero_add, AddCircle.coe_eq_zero_iff] at happly
    obtain ⟨k, hk⟩ := happly
    rw [zsmul_eq_mul, mul_one] at hk
    have hge : (1 : ℝ) ≤ ϕ.minimalPeriod (0 : UnitAddCircle) := by
      rw [← hk]
      exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_pos.mp (hk ▸ hTpos))
    exact le_antisymm hle hge
  have hper_eq := ϕ.periods_eq_zmultiples_minimalPeriod hnonstat
  have horb : ϕ.orbit (0 : UnitAddCircle) ∩ S = {(0 : UnitAddCircle)} := by
    ext θ
    simp only [S, mem_inter_iff, mem_singleton_iff, and_iff_right_iff_imp]
    rintro rfl
    exact ϕ.mem_orbit_self 0
  have h1val : f (Φ 1 0) = -1 := by change -(0 + (1 : ℝ)) = -1; ring
  have hcross_eq : Flow.levelCrossingTime Φ f (-1) 0 = 1 :=
    ((Flow.eq_levelCrossingTime_iff hanti ⟨1, h1val⟩).mpr h1val).symm
  have hπ0 : π 0 ∈ S := AddCircle.coe_zero (p := (1 : ℝ))
  have hcrossS : ϕ (Flow.levelCrossingTime Φ f (-1) 0) (π 0) ∈ S := by
    rw [hcross_eq]
    change AddCircle.translationFlow 1 1 ((0 : ℝ) : UnitAddCircle) = 0
    simp [AddCircle.coe_period]
  have hgapS : ∀ s ∈ Set.Ioo 0 (Flow.levelCrossingTime Φ f (-1) 0), ϕ s (π 0) ∉ S := by
    intro s hs
    rw [hcross_eq] at hs
    rw [AddCircle.translationFlow_apply]
    change ((0 : ℝ) : UnitAddCircle) + (s : UnitAddCircle) ≠ 0
    rw [AddCircle.coe_zero (p := (1 : ℝ)), zero_add]
    exact coe_addCircle_ne_zero_of_Ioo one_pos hs.1 hs.2
  have hy1 : f 0 = 0 := by change -(0 : ℝ) = 0; ring
  obtain ⟨_, hret, _, _, _, hprim⟩ := levelCrossing_poincareFirstReturn_fixedPoint hconj hanti
    (c₁ := 0) (c₂ := -1) (by norm_num) hy1 ⟨1, h1val⟩ hπ0 hcrossS hgapS
  rw [hcross_eq] at hret hprim
  have hret0 : firstReturnTime ϕ S (0 : UnitAddCircle) = 1 := by
    simpa only [π, AddCircle.coe_zero] using hret
  have hfix : poincareFirstReturn ϕ S (0 : UnitAddCircle) = 0 := by
    rw [poincareFirstReturn_def, hret0]
    simp [ϕ, AddCircle.coe_period]
  have hfixπ : poincareFirstReturn ϕ S (π 0) = π 0 := by
    simpa only [π, AddCircle.coe_zero] using hfix
  obtain ⟨γ, hpt, hper, hγprim⟩ := hprim (by simpa only [π, AddCircle.coe_zero] using horb) hfixπ
  exact ⟨hconj, hanti, hTpos, hper_eq, ⟨periodicOrbit_homeomorph_addCircle ϕ 0 hTpos⟩,
    hcross_eq, hret0, hfix, γ, by simpa only [π, AddCircle.coe_zero] using hpt, hper, hγprim⟩

/-- Concrete witness for the aperiodic branch `ϕ.periods x = ⊥` and injective orbit map via real
translation `(t, x) ↦ x + t`. -/
theorem realTranslation_aperiodic_witness :
    let ϕ : Flow ℝ ℝ :=
      { toFun := fun t x ↦ x + t
        cont' := continuous_snd.add continuous_fst
        map_add' := fun t₁ t₂ x ↦ by ring
        map_zero' := fun x ↦ by ring }
    ϕ.periods 0 = ⊥ ∧ Function.Injective (fun t : ℝ ↦ ϕ t 0) := by
  intro ϕ
  have hinj : Function.Injective (fun t : ℝ ↦ ϕ t 0) := fun a b hab ↦ by
    change 0 + a = 0 + b at hab; linarith
  exact ⟨(periods_eq_bot_iff ϕ 0).mpr hinj, hinj⟩

/-- Concrete witness for the stationary branch `ϕ.periods x = ⊤` via the identity flow
`Flow.id ℝ ℝ`. -/
theorem identityFlow_stationary_witness :
    (Flow.id ℝ ℝ).periods (0 : ℝ) = ⊤ ∧
      (Flow.id ℝ ℝ).minimalPeriod (0 : ℝ) = 0 ∧
      (0 : ℝ) ∈ (Flow.id ℝ ℝ).stableSet 0 ∧
      (0 : ℝ) ∈ (Flow.id ℝ ℝ).unstableSet 0 :=
  ⟨(periods_eq_top_iff (Flow.id ℝ ℝ) 0).mpr fun _ ↦ rfl,
    (Flow.id ℝ ℝ).minimalPeriod_eq_zero_of_forall_apply_eq fun _ ↦ rfl,
    (Flow.mem_stableSet (φ := Flow.id ℝ ℝ) (x := 0) (y := 0)).mpr (by simp [Flow.id_apply]),
    (Flow.mem_unstableSet (φ := Flow.id ℝ ℝ) (x := 0) (y := 0)).mpr (by simp [Flow.id_apply])⟩

/-- Concrete witness for `timeDependentSuspension_autonomousEquiv`, `periodicSuspensionFlow`, and
`periodicSuspensionFlow_poincareFirstReturn_fixed_iff` using the zero vector field `v = 0` on `ℝ`
with period `1`. -/
theorem zeroField_suspension_poincare_witness :
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    have hv : LipschitzWith 0 (TauCeti.timeDependentSuspension v) :=
      LipschitzWith.of_dist_le_mul fun ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ ↦ by
        rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply]
        simp [v]
    have hT : Function.Periodic v 1 := fun _ ↦ rfl
    (suspensionFlow v hv).periods (0, (0 : ℝ)) = ⊥ ∧
      (timeDependentSuspension_autonomousEquiv v hv 0
        ⟨fun _ ↦ (0 : ℝ), fun t ↦ hasDerivAt_const t (0 : ℝ)⟩).1 1 = (1, (0 : ℝ)) ∧
      poincareFirstReturn (periodicSuspensionFlow v hv hT) {p | p.1 = 0} (0, (0 : ℝ)) =
        (0, (0 : ℝ)) ∧
      ∃ γ : Flow.PeriodicTrajectory (periodicSuspensionFlow v hv hT),
        γ.point = (0, (0 : ℝ)) ∧ γ.period = 1 := by
  intro v hv hT
  have hsol : TauCeti.timeDependentFlow v hv 0 1 (0 : ℝ) = 0 :=
    (TauCeti.eq_timeDependentFlow v hv (fun t ↦ hasDerivAt_const t (0 : ℝ)) 0 1).symm
  have hret := periodicSuspensionFlow_poincareFirstReturn v hv hT one_pos (0 : ℝ)
  have hfix :
      poincareFirstReturn (periodicSuspensionFlow v hv hT) {p | p.1 = 0} (0, (0 : ℝ)) =
        (0, (0 : ℝ)) := by rw [hret.2, hsol]
  exact ⟨suspensionFlow_periods_eq_bot v hv (0, 0), rfl, hfix,
    (periodicSuspensionFlow_poincareFirstReturn_fixed_iff v hv hT one_pos (0 : ℝ)).mp hfix⟩

end NonVacuityWitnesses

end Dynamics.ClosedOrbitInterop

end
