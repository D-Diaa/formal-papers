module

public import PaperLib.Analysis.LectureErgodicTransformations.FirstReturn
public import PaperLib.Geometry.Metric.PiLpProduct
public import PaperLib.Topology.MetricSpace.IsometryGroup
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Topology.MetricSpace.Isometry.Group

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.NumberTheory.Real.Irrational

/-!
# Compact Self-Isometries, Focusing Sets, Weakly Periodic Semigroups, and Kac Return Bounds

This module develops four domain-agnostic pillars for piecewise isometric and piecewise
endomorphic discrete dynamical systems:
1. **Compact self-isometry functoriality** (`PaperLib.Isometry.isometryEquivOfCompactSpace_*`
   extending `Isometry.bijective_of_compactSpace` from
   `PaperLib.Topology.MetricSpace.IsometryGroup`, alongside `PiLp.instCompactSpace` from
   `PaperLib.Geometry.Metric.PiLpProduct` and
   `PaperLib.Isometry.isometry_add_one_nat_not_surjective` on `ℕ`).
2. **Focusing sets of discrete dynamical systems** (`PaperLib.Dynamics.focusingSet`, antitone
   collapse `PaperLib.Dynamics.focusingSet_eq_iInter`, forward invariance
   `PaperLib.Dynamics.image_focusingSet_subset`, and full-measure focusing
   `PaperLib.MeasureTheory.MeasurePreserving.measure_compl_focusingSet_eq_zero` /
   `PaperLib.MeasureTheory.MeasurePreserving.measure_focusingSet_eq_univ` with compact Hausdorff
   Borel specializations and `[Nontrivial]` witnesses on `Bool` and `ℕ`).
3. **Weakly periodic transformation semigroups and setwise-commuting subgroups**
   (`PaperLib.Dynamics.IsWeaklyPeriodicFamily`, commuting closure
   `PaperLib.Dynamics.IsWeaklyPeriodicFamily.of_finite_pairwise_commute`, non-commuting and
   commuting involution witnesses on `UnitAddCircle`, piecewise orbit periodicity
   `PaperLib.Dynamics.IsWeaklyPeriodicFamily.eventuallyPeriodic_of_piecewise`, quantitative global
   iterate bounds `PaperLib.Dynamics.exists_iterate_add_eq_le_of_finite_of_natCard_le`, and
   subgroup product bounds `PaperLib.Subgroup.finite_closure_iUnion_of_mul_comm` /
   `PaperLib.Subgroup.natCard_closure_iUnion_le_prod_of_mul_comm`).
4. **Quantitative Kac sublevel return-time positivity**
   (`PaperLib.MeasureTheory.MeasurePreserving.measure_firstReturnTime_le_div_pos`,
   `PaperLib.MeasureTheory.MeasurePreserving.measure_firstReturnTime_le_inv_pos`,
   `PaperLib.MeasureTheory.MeasurePreserving.measureReal_firstReturnTime_le_inv_pos`, and the
   sharp `ZMod 3` witness
   `PaperLib.MeasureTheory.exists_nontrivial_firstReturnTime_le_inv_sharp_zmod3`).

## Main declarations

- `PaperLib.Isometry.isometryEquivOfCompactSpace_apply`,
  `PaperLib.Isometry.isometryEquivOfCompactSpace_symm_apply_apply`,
  `PaperLib.Isometry.apply_isometryEquivOfCompactSpace_symm_apply`,
  `PaperLib.Isometry.isometryEquivOfCompactSpace_id`,
  `PaperLib.Isometry.isometryEquivOfCompactSpace_comp`,
  `PaperLib.Isometry.isometry_add_one_nat`,
  `PaperLib.Isometry.isometry_add_one_nat_not_surjective`,
  `PaperLib.Isometry.exists_isometry_not_surjective`
- `PaperLib.Dynamics.focusingSet`, `PaperLib.Dynamics.focusingSet_eq_iInter`,
  `PaperLib.Dynamics.image_focusingSet_subset`, `PaperLib.Dynamics.mapsTo_focusingSet`,
  `PaperLib.Dynamics.focusingSet_eq_univ_of_surjective`,
  `PaperLib.MeasureTheory.MeasurePreserving.measure_compl_focusingSet_eq_zero`,
  `PaperLib.MeasureTheory.MeasurePreserving.measure_focusingSet_eq_univ`,
  `PaperLib.MeasureTheory.MeasurePreserving.measure_compl_focusingSet_eq_zero_of_continuous`,
  `PaperLib.MeasureTheory.MeasurePreserving.measure_focusingSet_eq_univ_of_continuous`
- `PaperLib.Dynamics.IsWeaklyPeriodicFamily`,
  `PaperLib.Dynamics.isWeaklyPeriodicFamily_singleton_of_pow_eq`,
  `PaperLib.Dynamics.isWeaklyPeriodicFamily_singleton_iff`,
  `PaperLib.Dynamics.IsWeaklyPeriodicFamily.of_finite_pairwise_commute`,
  `PaperLib.Dynamics.IsWeaklyPeriodicFamily.finite_orbit_of_piecewise`,
  `PaperLib.Dynamics.IsWeaklyPeriodicFamily.eventuallyPeriodic_of_piecewise`,
  `PaperLib.Dynamics.exists_iterate_add_eq_of_finite`,
  `PaperLib.Dynamics.exists_iterate_add_eq_le_of_finite_of_natCard_le`
- `PaperLib.Dynamics.circleNegEnd`, `PaperLib.Dynamics.circleSqrtTwoSubEnd`,
  `PaperLib.Dynamics.not_isWeaklyPeriodicFamily_circleNegEnd_circleSqrtTwoSubEnd`,
  `PaperLib.Dynamics.exists_not_isWeaklyPeriodicFamily_pair_unitAddCircle`,
  `PaperLib.Dynamics.exists_commuting_isWeaklyPeriodicFamily_pair_unitAddCircle`
- `PaperLib.Subgroup.finite_closure_iUnion_of_mul_comm`,
  `PaperLib.Subgroup.natCard_closure_iUnion_le_prod_of_mul_comm`
- `PaperLib.MeasureTheory.MeasurePreserving.measure_firstReturnTime_le_div_pos`,
  `PaperLib.MeasureTheory.MeasurePreserving.measure_firstReturnTime_le_inv_pos`,
  `PaperLib.MeasureTheory.MeasurePreserving.measureReal_firstReturnTime_le_inv_pos`,
  `PaperLib.MeasureTheory.exists_nontrivial_firstReturnTime_le_inv_sharp_zmod3`
-/

public section

open Filter Function Set
open scoped ENNReal Pointwise

/-! ### 1. Compact Self-Isometry Functoriality -/

namespace PaperLib.Isometry

section CompactEMetric

variable {X : Type*} [EMetricSpace X] [CompactSpace X] {f g : X → X}

/-- Pointwise evaluation of `Isometry.isometryEquivOfCompactSpace`. -/
lemma isometryEquivOfCompactSpace_apply (hf : Isometry f) (x : X) :
    hf.isometryEquivOfCompactSpace x = f x :=
  congr_fun hf.coe_isometryEquivOfCompactSpace x

/-- Left-inverse simplification for `Isometry.isometryEquivOfCompactSpace`. -/
lemma isometryEquivOfCompactSpace_symm_apply_apply (hf : Isometry f) (x : X) :
    hf.isometryEquivOfCompactSpace.symm (f x) = x := by
  rw [← isometryEquivOfCompactSpace_apply hf x]
  exact hf.isometryEquivOfCompactSpace.symm_apply_apply x

/-- Right-inverse simplification for `Isometry.isometryEquivOfCompactSpace`. -/
lemma apply_isometryEquivOfCompactSpace_symm_apply (hf : Isometry f) (x : X) :
    f (hf.isometryEquivOfCompactSpace.symm x) = x := by
  rw [← isometryEquivOfCompactSpace_apply hf]
  exact hf.isometryEquivOfCompactSpace.apply_symm_apply x

/-- Upgrading the identity self-isometry via `Isometry.isometryEquivOfCompactSpace` yields
`IsometryEquiv.refl`. -/
theorem isometryEquivOfCompactSpace_id :
    (isometry_id : Isometry (id : X → X)).isometryEquivOfCompactSpace = IsometryEquiv.refl X := by
  ext x; rw [isometryEquivOfCompactSpace_apply]; rfl

/-- Functoriality of `Isometry.isometryEquivOfCompactSpace` under composition of isometric
self-maps. -/
theorem isometryEquivOfCompactSpace_comp (hg : Isometry g) (hf : Isometry f) :
    (hg.comp hf).isometryEquivOfCompactSpace =
      hf.isometryEquivOfCompactSpace.trans hg.isometryEquivOfCompactSpace := by
  ext x
  rw [isometryEquivOfCompactSpace_apply, IsometryEquiv.trans_apply,
    isometryEquivOfCompactSpace_apply, isometryEquivOfCompactSpace_apply]
  rfl

end CompactEMetric

/-- The successor shift `(· + 1 : ℕ → ℕ)` is an isometry for the standard metric on `ℕ`. -/
theorem isometry_add_one_nat : Isometry (· + 1 : ℕ → ℕ) := by
  refine _root_.Isometry.of_dist_eq fun m n ↦ ?_
  simp only [Nat.dist_eq, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]

/-- Non-compact sharpness witness for `Isometry.surjective_of_compactSpace`: `(· + 1 : ℕ → ℕ)` on
`ℕ` is an isometry that is not surjective. -/
theorem isometry_add_one_nat_not_surjective :
    Isometry (· + 1 : ℕ → ℕ) ∧ ¬ Function.Surjective (· + 1 : ℕ → ℕ) :=
  ⟨isometry_add_one_nat, fun hsurj ↦ by obtain ⟨n, hn⟩ := hsurj 0; exact Nat.succ_ne_zero n hn⟩

/-- Existential non-compact sharpness witness: there exists a self-isometry of `ℕ` that fails to
be surjective. -/
theorem exists_isometry_not_surjective :
    ∃ f : ℕ → ℕ, Isometry f ∧ ¬ Function.Surjective f :=
  ⟨(· + 1), isometry_add_one_nat_not_surjective⟩

end PaperLib.Isometry

/-! ### 2. Focusing Sets of Discrete Dynamical Systems -/

namespace PaperLib.Dynamics

section FocusingSet

variable {X : Type*}

/-- The focusing set `⋃ n : ℕ, ⋂ k ≥ n, Set.range (T^[k])` of a discrete dynamical system
`T : X → X`, consisting of points belonging to `Set.range (T^[k])` for all sufficiently large `k`.
-/
def focusingSet (T : X → X) : Set X :=
  ⋃ n : ℕ, ⋂ k ≥ n, Set.range (T^[k])

/-- Definitional unfolding of `PaperLib.Dynamics.focusingSet`. -/
lemma focusingSet_def (T : X → X) :
    focusingSet T = ⋃ n : ℕ, ⋂ k ≥ n, Set.range (T^[k]) := by
  rfl

/-- Pointwise characterization of `PaperLib.Dynamics.focusingSet` by eventual membership in iterate
ranges. -/
@[grind =]
lemma mem_focusingSet_iff {T : X → X} {x : X} :
    x ∈ focusingSet T ↔ ∃ n : ℕ, ∀ k ≥ n, x ∈ Set.range (T^[k]) := by
  simp [focusingSet]

/-- The sequence of iterate ranges `k ↦ Set.range (T^[k])` is antitone. -/
lemma antitone_range_iterate (T : X → X) : Antitone (fun k : ℕ ↦ Set.range (T^[k])) := by
  rintro k m hkm _ ⟨z, rfl⟩
  exact ⟨T^[m - k] z, by rw [← iterate_add_apply, Nat.add_sub_of_le hkm]⟩

/-- Because `k ↦ Set.range (T^[k])` is antitone, `PaperLib.Dynamics.focusingSet T` equals the full
intersection `⋂ k : ℕ, Set.range (T^[k])`. -/
lemma focusingSet_eq_iInter (T : X → X) :
    focusingSet T = ⋂ k : ℕ, Set.range (T^[k]) := by
  ext x
  simp only [mem_focusingSet_iff, Set.mem_iInter]
  exact ⟨fun ⟨n, hn⟩ k ↦ antitone_range_iterate T (Nat.le_max_left k n)
    (hn (max k n) (Nat.le_max_right k n)), fun h ↦ ⟨0, fun k _ ↦ h k⟩⟩

/-- Pointwise characterization of `PaperLib.Dynamics.focusingSet` via all nonnegative iterates. -/
lemma mem_focusingSet_iff_forall {T : X → X} {x : X} :
    x ∈ focusingSet T ↔ ∀ k : ℕ, x ∈ Set.range (T^[k]) := by
  rw [focusingSet_eq_iInter, Set.mem_iInter]

/-- Forward invariance of the focusing set: `T '' focusingSet T ⊆ focusingSet T`. -/
lemma image_focusingSet_subset (T : X → X) :
    T '' focusingSet T ⊆ focusingSet T := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_focusingSet_iff_forall] at hx ⊢
  rintro (_ | k)
  · exact ⟨T x, rfl⟩
  · obtain ⟨z, rfl⟩ := hx k
    exact ⟨z, iterate_succ_apply' T k z⟩

/-- `T` maps `PaperLib.Dynamics.focusingSet T` into itself. -/
lemma mapsTo_focusingSet (T : X → X) :
    Set.MapsTo T (focusingSet T) (focusingSet T) :=
  Set.mapsTo_iff_image_subset.mpr (image_focusingSet_subset T)

/-- Every surjective self-map has focusing set equal to `Set.univ`. -/
lemma focusingSet_eq_univ_of_surjective {T : X → X} (hT : Function.Surjective T) :
    focusingSet T = Set.univ := by
  rw [focusingSet_eq_iInter]
  exact Set.eq_univ_of_forall fun x ↦ Set.mem_iInter.mpr fun k ↦ (hT.iterate k) x

/-- The focusing set of the identity map is `Set.univ`. -/
@[simp]
lemma focusingSet_id (X : Type*) : focusingSet (id : X → X) = Set.univ :=
  focusingSet_eq_univ_of_surjective Function.surjective_id

/-- On `Bool`, the constant map `fun _ ↦ true` has focusing set `{true}`. -/
lemma focusingSet_const_true_bool : focusingSet (fun _ : Bool ↦ true) = {true} := by
  ext b
  rw [mem_focusingSet_iff_forall]
  refine ⟨fun h ↦ ?_, fun hb k ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h 1
    exact Set.mem_singleton_iff.mpr hz.symm
  · rw [Set.mem_singleton_iff.mp hb]
    cases k with
    | zero => exact ⟨true, rfl⟩
    | succ k => exact ⟨true, iterate_succ_apply' _ k true⟩

/-- On `ℕ`, the shift `(· + 1)` has empty focusing set. -/
lemma focusingSet_add_one_nat : focusingSet (· + 1 : ℕ → ℕ) = ∅ := by
  have hiter : ∀ k z : ℕ, ((· + 1 : ℕ → ℕ)^[k]) z = z + k := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro z; rw [iterate_succ_apply', ih]; omega
  ext m
  simp only [mem_focusingSet_iff_forall, Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨z, hz⟩ := h (m + 1)
  rw [hiter] at hz
  omega

/-- Positive and negative `[Nontrivial]` witnesses on `Bool` distinguishing full focusing set from
a proper nonempty focusing set. -/
theorem exists_focusingSet_eq_univ_and_ne_univ_bool :
    (∃ T : Bool → Bool, focusingSet T = Set.univ) ∧
      (∃ T : Bool → Bool, (focusingSet T).Nonempty ∧ focusingSet T ≠ Set.univ) := by
  refine ⟨⟨id, focusingSet_id Bool⟩, ⟨fun _ ↦ true, ?_, ?_⟩⟩
  · rw [focusingSet_const_true_bool]
    exact Set.singleton_nonempty true
  · rw [focusingSet_const_true_bool]
    intro h
    have hfalse : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false
    simp at hfalse

end FocusingSet

end PaperLib.Dynamics

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section FocusingMeasure

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- Under a `μ`-preserving self-map `T` whose iterate ranges are `μ`-null-measurable, the
complement of `PaperLib.Dynamics.focusingSet T` has measure zero. -/
theorem MeasurePreserving.measure_compl_focusingSet_eq_zero
    (hT : MeasurePreserving T μ μ)
    (hrange : ∀ k : ℕ, NullMeasurableSet (Set.range (T^[k])) μ) :
    μ (PaperLib.Dynamics.focusingSet T)ᶜ = 0 := by
  rw [PaperLib.Dynamics.focusingSet_eq_iInter, Set.compl_iInter]
  refine measure_iUnion_null fun k ↦ ?_
  have hpre : T^[k] ⁻¹' (Set.range (T^[k]))ᶜ = ∅ := by ext x; simp
  rw [← (hT.iterate k).measure_preimage (hrange k).compl, hpre, measure_empty]

/-- Under a `μ`-preserving self-map `T` whose iterate ranges are `μ`-null-measurable,
`PaperLib.Dynamics.focusingSet T` has full measure `μ Set.univ`. -/
theorem MeasurePreserving.measure_focusingSet_eq_univ
    (hT : MeasurePreserving T μ μ)
    (hrange : ∀ k : ℕ, NullMeasurableSet (Set.range (T^[k])) μ) :
    μ (PaperLib.Dynamics.focusingSet T) = μ Set.univ :=
  measure_congr (ae_eq_univ.mpr (MeasurePreserving.measure_compl_focusingSet_eq_zero hT hrange))

/-- Measurable-range specialization of
`PaperLib.MeasureTheory.MeasurePreserving.measure_compl_focusingSet_eq_zero`. -/
theorem MeasurePreserving.measure_compl_focusingSet_eq_zero_of_measurableSet_range
    (hT : MeasurePreserving T μ μ)
    (hrange : ∀ k : ℕ, MeasurableSet (Set.range (T^[k]))) :
    μ (PaperLib.Dynamics.focusingSet T)ᶜ = 0 :=
  MeasurePreserving.measure_compl_focusingSet_eq_zero hT fun k ↦ (hrange k).nullMeasurableSet

/-- Measurable-range specialization of
`PaperLib.MeasureTheory.MeasurePreserving.measure_focusingSet_eq_univ`. -/
theorem MeasurePreserving.measure_focusingSet_eq_univ_of_measurableSet_range
    (hT : MeasurePreserving T μ μ)
    (hrange : ∀ k : ℕ, MeasurableSet (Set.range (T^[k]))) :
    μ (PaperLib.Dynamics.focusingSet T) = μ Set.univ :=
  MeasurePreserving.measure_focusingSet_eq_univ hT fun k ↦ (hrange k).nullMeasurableSet

end FocusingMeasure

section FocusingCompactTopological

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {T : X → X}

/-- On a compact Hausdorff space with `OpensMeasurableSpace`, every continuous `μ`-preserving
self-map `T` has null focusing-set complement `μ (PaperLib.Dynamics.focusingSet T)ᶜ = 0`. -/
theorem MeasurePreserving.measure_compl_focusingSet_eq_zero_of_continuous
    (hT : MeasurePreserving T μ μ) (hc : Continuous T) :
    μ (PaperLib.Dynamics.focusingSet T)ᶜ = 0 :=
  MeasurePreserving.measure_compl_focusingSet_eq_zero_of_measurableSet_range hT fun k ↦
    (isCompact_range (hc.iterate k)).isClosed.measurableSet

/-- On a compact Hausdorff space with `OpensMeasurableSpace`, every continuous `μ`-preserving
self-map `T` has full-measure focusing set `μ (PaperLib.Dynamics.focusingSet T) = μ Set.univ`. -/
theorem MeasurePreserving.measure_focusingSet_eq_univ_of_continuous
    (hT : MeasurePreserving T μ μ) (hc : Continuous T) :
    μ (PaperLib.Dynamics.focusingSet T) = μ Set.univ :=
  MeasurePreserving.measure_focusingSet_eq_univ_of_measurableSet_range hT fun k ↦
    (isCompact_range (hc.iterate k)).isClosed.measurableSet

end FocusingCompactTopological

end PaperLib.MeasureTheory

/-! ### 3. Weakly Periodic Transformation Semigroups and Setwise-Commuting Subgroups -/

namespace PaperLib.Dynamics

section WeaklyPeriodic

private lemma end_mul_apply {X : Type*} (f g : Function.End X) (x : X) : (f * g) x = f (g x) := rfl

private lemma end_one_apply {X : Type*} (x : X) : (1 : Function.End X) x = x := rfl

private lemma pow_eq_below_of_pow_add_eq {M : Type*} [Monoid M] {g : M} {m p : ℕ}
    (hp : 1 ≤ p) (hpow : g ^ (m + p) = g ^ m) (k : ℕ) :
    ∃ r < m + p, g ^ k = g ^ r := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hlt : k < m + p
    · exact ⟨k, hlt, rfl⟩
    · have hge : m + p ≤ k := Nat.le_of_not_lt hlt
      have hstep : g ^ k = g ^ (k - p) := by
        rw [← Nat.add_sub_of_le hge, pow_add, hpow, ← pow_add]
        congr 1; omega
      obtain ⟨r, hr, hgr⟩ := ih (k - p) (by omega)
      exact ⟨r, hr, hstep.trans hgr⟩

private lemma subsemigroup_closure_singleton_subset_powers {M : Type*} [Monoid M] (g : M) :
    (Subsemigroup.closure ({g} : Set M) : Set M) ⊆ {x : M | ∃ k : ℕ, 1 ≤ k ∧ g ^ k = x} := by
  let P : Subsemigroup M :=
    { carrier := {x : M | ∃ k : ℕ, 1 ≤ k ∧ g ^ k = x}
      mul_mem' := by rintro _ _ ⟨a, _, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, by omega, pow_add g a b⟩ }
  exact Subsemigroup.closure_le (s := {g}) (S := P) |>.mpr
    (Set.singleton_subset_iff.mpr ⟨1, le_rfl, pow_one g⟩)

private lemma submonoid_closure_subset_insert_subsemigroup {M : Type*} [Monoid M] (S : Set M) :
    (Submonoid.closure S : Set M) ⊆ insert 1 (Subsemigroup.closure S : Set M) := by
  let P : Submonoid M :=
    { carrier := insert 1 (Subsemigroup.closure S : Set M)
      one_mem' := Set.mem_insert 1 _
      mul_mem' := by
        rintro a b (rfl | ha) (rfl | hb)
        · simp
        · exact Set.mem_insert_of_mem _ (by simpa using hb)
        · exact Set.mem_insert_of_mem _ (by simpa using ha)
        · exact Set.mem_insert_of_mem _ ((Subsemigroup.closure S).mul_mem ha hb) }
  exact (Submonoid.closure_le.mpr fun x hx ↦
    Set.mem_insert_of_mem 1 (Subsemigroup.subset_closure hx) : Submonoid.closure S ≤ P)

private lemma subsemigroup_closure_subset_submonoid {M : Type*} [Monoid M] (S : Set M) :
    (Subsemigroup.closure S : Set M) ⊆ (Submonoid.closure S : Set M) :=
  (Subsemigroup.closure_le.mpr Submonoid.subset_closure :
    Subsemigroup.closure S ≤ (Submonoid.closure S).toSubsemigroup)

private lemma commute_submonoid_closure_of_commute {M : Type*} [Monoid M] {A B : Set M}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) :
    ∀ x ∈ Submonoid.closure A, ∀ y ∈ Submonoid.closure B, Commute x y := by
  have hright : ∀ a ∈ A, ∀ y ∈ Submonoid.closure B, Commute a y := fun a ha y hy ↦ by
    let CB : Submonoid M := ⟨⟨{z | Commute a z}, fun h1 h2 ↦ h1.mul_right h2⟩, Commute.one_right a⟩
    exact (Submonoid.closure_le.mpr (fun b hb ↦ hcomm a ha b hb) : Submonoid.closure B ≤ CB) hy
  intro x hx y hy
  let CA : Submonoid M := ⟨⟨{z | Commute z y}, fun h1 h2 ↦ h1.mul_left h2⟩, Commute.one_left y⟩
  exact (Submonoid.closure_le.mpr (fun a ha ↦ hright a ha y hy) : Submonoid.closure A ≤ CA) hx

private lemma finite_submonoid_closure_of_finite_pairwise_commute {M : Type*} [Monoid M]
    {S : Set M} (hS : S.Finite) (hcomm : S.Pairwise Commute)
    (hper : ∀ g ∈ S, (Submonoid.closure ({g} : Set M) : Set M).Finite) :
    (Submonoid.closure S : Set M).Finite := by
  classical
  obtain ⟨s, rfl⟩ := hS.exists_finset_coe; clear hS
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, Submonoid.closure_empty]; exact Set.finite_singleton 1
  | insert a s₀ haS₀ ih =>
    rw [Finset.coe_insert] at hcomm hper ⊢
    have hfin₀ := ih (hcomm.mono (Set.subset_insert a _))
      (fun g hg ↦ hper g (Set.mem_insert_of_mem a hg))
    have hfina := hper a (Set.mem_insert a _)
    have ha_comm : ∀ x ∈ ({a} : Set M), ∀ b ∈ (s₀ : Set M), Commute x b := fun x hx b hb ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      exact hcomm (Set.mem_insert a _) (Set.mem_insert_of_mem a hb) fun hab ↦ haS₀ (hab ▸ hb)
    have hcl_comm := commute_submonoid_closure_of_commute ha_comm
    let P : Submonoid M :=
      { carrier := (Submonoid.closure ({a} : Set M) : Set M) *
          (Submonoid.closure (s₀ : Set M) : Set M)
        one_mem' := ⟨1, one_mem _, 1, one_mem _, mul_one 1⟩
        mul_mem' := by
          rintro _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
          refine Set.mem_mul.mpr ⟨u₁ * u₂, mul_mem hu₁ hu₂, v₁ * v₂, mul_mem hv₁ hv₂, ?_⟩
          dsimp only
          rw [mul_assoc u₁ u₂, ← mul_assoc u₂ v₁, (hcl_comm u₂ hu₂ v₁ hv₁).eq]
          simp only [mul_assoc] }
    have hle : Submonoid.closure (insert a (s₀ : Set M)) ≤ P := Submonoid.closure_le.mpr <| by
      rintro x (rfl | hx)
      · exact ⟨x, Submonoid.subset_closure (Set.mem_singleton x), 1, one_mem _, mul_one x⟩
      · exact ⟨1, one_mem _, x, Submonoid.subset_closure hx, one_mul x⟩
    exact (hfina.mul hfin₀).subset hle

/-- A family `S ⊆ Function.End X` of endomorphisms is weakly periodic when the subsemigroup
`Subsemigroup.closure S` it generates is finite. -/
def IsWeaklyPeriodicFamily {X : Type*} (S : Set (Function.End X)) : Prop :=
  (Subsemigroup.closure S : Set (Function.End X)).Finite

/-- Definitional unfolding of `PaperLib.Dynamics.IsWeaklyPeriodicFamily`. -/
lemma isWeaklyPeriodicFamily_def {X : Type*} (S : Set (Function.End X)) :
    IsWeaklyPeriodicFamily S = (Subsemigroup.closure S : Set (Function.End X)).Finite := by rfl

/-- Characterization of `PaperLib.Dynamics.IsWeaklyPeriodicFamily`. -/
@[simp, grind =]
lemma isWeaklyPeriodicFamily_iff {X : Type*} {S : Set (Function.End X)} :
    IsWeaklyPeriodicFamily S ↔ (Subsemigroup.closure S : Set (Function.End X)).Finite := Iff.rfl

/-- Subfamilies of weakly periodic endomorphism families are weakly periodic. -/
lemma IsWeaklyPeriodicFamily.mono {X : Type*} {S S' : Set (Function.End X)}
    (hS' : IsWeaklyPeriodicFamily S') (hSS' : S ⊆ S') :
    IsWeaklyPeriodicFamily S :=
  hS'.subset (Subsemigroup.closure_mono hSS')

/-- The empty family of endomorphisms is weakly periodic. -/
lemma isWeaklyPeriodicFamily_empty (X : Type*) :
    IsWeaklyPeriodicFamily (∅ : Set (Function.End X)) := by
  simp

/-- If an endomorphism `g` satisfies `g ^ (m + p) = g ^ m` with `1 ≤ p`, then `{g}` is weakly
periodic. -/
lemma isWeaklyPeriodicFamily_singleton_of_pow_eq {X : Type*} {g : Function.End X} {m p : ℕ}
    (hp : 1 ≤ p) (hpow : g ^ (m + p) = g ^ m) :
    IsWeaklyPeriodicFamily ({g} : Set (Function.End X)) := by
  rw [isWeaklyPeriodicFamily_iff]
  refine ((Set.finite_Iio (m + p)).image fun r : ℕ ↦ g ^ r).subset fun f hf ↦ ?_
  obtain ⟨k, _, rfl⟩ := subsemigroup_closure_singleton_subset_powers g hf
  obtain ⟨r, hr, hgr⟩ := pow_eq_below_of_pow_add_eq hp hpow k
  exact ⟨r, hr, hgr.symm⟩

/-- Exact characterization of weakly periodic singleton families: `{g}` is weakly periodic if and
only if `g ^ (m + p) = g ^ m` for some `m ≥ 1` and `p ≥ 1`. -/
lemma isWeaklyPeriodicFamily_singleton_iff {X : Type*} {g : Function.End X} :
    IsWeaklyPeriodicFamily ({g} : Set (Function.End X)) ↔
      ∃ m p : ℕ, 1 ≤ m ∧ 1 ≤ p ∧ g ^ (m + p) = g ^ m := by
  refine ⟨fun hfin ↦ ?_,
    fun ⟨_, _, _, hp, hpow⟩ ↦ isWeaklyPeriodicFamily_singleton_of_pow_eq hp hpow⟩
  have : Finite (Subsemigroup.closure ({g} : Set (Function.End X))) := hfin.to_subtype
  have hmem : ∀ i : ℕ, g ^ (i + 1) ∈ Subsemigroup.closure ({g} : Set (Function.End X)) := fun i ↦ by
    induction i with
    | zero => simpa using Subsemigroup.subset_closure (Set.mem_singleton g)
    | succ i ih =>
      rw [pow_succ]
      exact (Subsemigroup.closure {g}).mul_mem ih
        (Subsemigroup.subset_closure (Set.mem_singleton g))
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ ↦ (⟨g ^ (i + 1), hmem i⟩ : Subsemigroup.closure ({g} : Set (Function.End X))))
  have hval : g ^ (i + 1) = g ^ (j + 1) := Subtype.ext_iff.mp heq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i + 1, j - i, Nat.succ_pos i, by omega, by
      rw [show i + 1 + (j - i) = j + 1 by omega]; exact hval.symm⟩
  · exact ⟨j + 1, i - j, Nat.succ_pos j, by omega, by
      rw [show j + 1 + (i - j) = i + 1 by omega]; exact hval⟩

/-- **Commuting closure theorem**: every finite family of pairwise commuting endomorphisms whose
singletons are weakly periodic is itself weakly periodic. -/
theorem IsWeaklyPeriodicFamily.of_finite_pairwise_commute {X : Type*}
    {S : Set (Function.End X)} (hS : S.Finite) (hcomm : S.Pairwise Commute)
    (hper : ∀ g ∈ S, IsWeaklyPeriodicFamily ({g} : Set (Function.End X))) :
    IsWeaklyPeriodicFamily S := by
  rw [isWeaklyPeriodicFamily_iff]
  refine (finite_submonoid_closure_of_finite_pairwise_commute hS hcomm fun g hg ↦ ?_).subset
    (subsemigroup_closure_subset_submonoid S)
  exact ((hper g hg).insert 1).subset (submonoid_closure_subset_insert_subsemigroup {g})

/-! #### Sharpness and Active Witnesses on `UnitAddCircle` -/

/-- The inversion reflection `x ↦ -x` on `UnitAddCircle`, viewed in `Function.End UnitAddCircle`. -/
def circleNegEnd : Function.End UnitAddCircle := fun x ↦ -x

/-- Definitional unfolding of `PaperLib.Dynamics.circleNegEnd`. -/
lemma circleNegEnd_def : circleNegEnd = (fun x : UnitAddCircle ↦ -x) := by rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.circleNegEnd`. -/
@[simp, grind =]
lemma circleNegEnd_apply (x : UnitAddCircle) : circleNegEnd x = -x := by rfl

/-- `PaperLib.Dynamics.circleNegEnd` is an involution. -/
@[simp]
lemma circleNegEnd_mul_self : circleNegEnd * circleNegEnd = 1 := by
  funext x; simp [end_mul_apply, end_one_apply]

/-- The singleton `{circleNegEnd}` is weakly periodic. -/
lemma isWeaklyPeriodicFamily_singleton_circleNegEnd :
    IsWeaklyPeriodicFamily ({circleNegEnd} : Set (Function.End UnitAddCircle)) := by
  refine isWeaklyPeriodicFamily_singleton_of_pow_eq (m := 0) (p := 2) (by omega) ?_
  simp [sq, circleNegEnd_mul_self]

/-- The shifted reflection `x ↦ (√2 : UnitAddCircle) - x` in `Function.End UnitAddCircle`. -/
noncomputable def circleSqrtTwoSubEnd : Function.End UnitAddCircle :=
  fun x ↦ ((Real.sqrt 2 : ℝ) : UnitAddCircle) - x

/-- Definitional unfolding of `PaperLib.Dynamics.circleSqrtTwoSubEnd`. -/
lemma circleSqrtTwoSubEnd_def :
    circleSqrtTwoSubEnd = fun x : UnitAddCircle ↦ ((Real.sqrt 2 : ℝ) : UnitAddCircle) - x := by rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.circleSqrtTwoSubEnd`. -/
@[simp, grind =]
lemma circleSqrtTwoSubEnd_apply (x : UnitAddCircle) :
    circleSqrtTwoSubEnd x = ((Real.sqrt 2 : ℝ) : UnitAddCircle) - x := by rfl

/-- `PaperLib.Dynamics.circleSqrtTwoSubEnd` is an involution. -/
@[simp]
lemma circleSqrtTwoSubEnd_mul_self : circleSqrtTwoSubEnd * circleSqrtTwoSubEnd = 1 := by
  funext x; simp [end_mul_apply, end_one_apply]

/-- The singleton `{circleSqrtTwoSubEnd}` is weakly periodic. -/
lemma isWeaklyPeriodicFamily_singleton_circleSqrtTwoSubEnd :
    IsWeaklyPeriodicFamily ({circleSqrtTwoSubEnd} : Set (Function.End UnitAddCircle)) := by
  refine isWeaklyPeriodicFamily_singleton_of_pow_eq (m := 0) (p := 2) (by omega) ?_
  simp [sq, circleSqrtTwoSubEnd_mul_self]

/-- Non-commuting sharpness counterexample: `circleNegEnd` and `circleSqrtTwoSubEnd` are both
order-`2` involutions on `UnitAddCircle`, yet `{circleNegEnd, circleSqrtTwoSubEnd}` is not weakly
periodic because their composition acts as an irrational rotation by `√2`. -/
theorem not_isWeaklyPeriodicFamily_circleNegEnd_circleSqrtTwoSubEnd :
    ¬ IsWeaklyPeriodicFamily
      ({circleNegEnd, circleSqrtTwoSubEnd} : Set (Function.End UnitAddCircle)) := by
  intro hfin
  let S : Set (Function.End UnitAddCircle) := {circleNegEnd, circleSqrtTwoSubEnd}
  let rot : Function.End UnitAddCircle := circleSqrtTwoSubEnd * circleNegEnd
  have hrot_mem : ∀ k : ℕ, rot ^ (k + 1) ∈ Subsemigroup.closure S := by
    have hbase : rot ∈ Subsemigroup.closure S := (Subsemigroup.closure S).mul_mem
      (Subsemigroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Subsemigroup.subset_closure (Set.mem_insert _ _))
    intro k; induction k with
    | zero => simpa using hbase
    | succ k ih => rw [pow_succ]; exact (Subsemigroup.closure S).mul_mem ih hbase
  have hrot_eval : ∀ k : ℕ, (rot ^ k) 0 = (((k : ℝ) * Real.sqrt 2 : ℝ) : UnitAddCircle) := by
    intro k; induction k with
    | zero => simp [end_one_apply]
    | succ k ih =>
      rw [pow_succ', end_mul_apply, ih]
      simp only [rot, end_mul_apply, circleNegEnd_apply, circleSqrtTwoSubEnd_apply,
        sub_neg_eq_add, ← QuotientAddGroup.mk_add]
      congr 1; push_cast; ring
  have : Finite (Subsemigroup.closure S) := (isWeaklyPeriodicFamily_iff.mp hfin).to_subtype
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ ↦ (⟨rot ^ (k + 1), hrot_mem k⟩ : Subsemigroup.closure S))
  have h0 : (rot ^ (i + 1)) 0 = (rot ^ (j + 1)) 0 :=
    congrArg (fun f : Function.End UnitAddCircle ↦ f 0) (Subtype.ext_iff.mp heq)
  rw [hrot_eval, hrot_eval] at h0
  have hsub : (((((i : ℝ) - (j : ℝ)) * Real.sqrt 2 : ℝ)) : UnitAddCircle) = 0 := by
    have hlin : (((i : ℝ) - (j : ℝ)) * Real.sqrt 2 : ℝ) =
        ((i + 1 : ℕ) : ℝ) * Real.sqrt 2 - ((j + 1 : ℕ) : ℝ) * Real.sqrt 2 := by push_cast; ring
    rwa [hlin, QuotientAddGroup.mk_sub, sub_eq_zero]
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hsub
  rw [zsmul_one] at hz
  have hdiff_ne : (i : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hij)
  have hrat : (((z : ℚ) / ((i : ℚ) - (j : ℚ)) : ℚ) : ℝ) = Real.sqrt 2 := by
    push_cast; rw [div_eq_iff hdiff_ne, mul_comm]; exact hz
  exact irrational_sqrt_two ⟨_, hrat⟩

/-- Existential formulation of the non-commuting sharpness counterexample on `UnitAddCircle`. -/
theorem exists_not_isWeaklyPeriodicFamily_pair_unitAddCircle :
    ∃ g₁ g₂ : Function.End UnitAddCircle,
      g₁ * g₁ = 1 ∧ g₂ * g₂ = 1 ∧
        IsWeaklyPeriodicFamily ({g₁} : Set (Function.End UnitAddCircle)) ∧
        IsWeaklyPeriodicFamily ({g₂} : Set (Function.End UnitAddCircle)) ∧
        ¬ IsWeaklyPeriodicFamily ({g₁, g₂} : Set (Function.End UnitAddCircle)) :=
  ⟨circleNegEnd, circleSqrtTwoSubEnd, circleNegEnd_mul_self, circleSqrtTwoSubEnd_mul_self,
    isWeaklyPeriodicFamily_singleton_circleNegEnd,
    isWeaklyPeriodicFamily_singleton_circleSqrtTwoSubEnd,
    not_isWeaklyPeriodicFamily_circleNegEnd_circleSqrtTwoSubEnd⟩

/-- Active `[Nontrivial]` positive witness on `UnitAddCircle`: `x ↦ -x` and `x ↦ (1 / 2 : ℝ) + x`
are distinct commuting involutions whose pair `{g₁, g₃}` is weakly periodic. -/
theorem exists_commuting_isWeaklyPeriodicFamily_pair_unitAddCircle :
    ∃ g₁ g₃ : Function.End UnitAddCircle,
      g₁ ≠ g₃ ∧ Commute g₁ g₃ ∧ g₁ * g₁ = 1 ∧ g₃ * g₃ = 1 ∧
        IsWeaklyPeriodicFamily ({g₁, g₃} : Set (Function.End UnitAddCircle)) := by
  let g₃ : Function.End UnitAddCircle := fun x ↦ ((2⁻¹ : ℝ) : UnitAddCircle) + x
  have hhalf_add : (((2⁻¹ : ℝ) : UnitAddCircle) + ((2⁻¹ : ℝ) : UnitAddCircle)) = 0 := by
    rw [← QuotientAddGroup.mk_add]; norm_num
  have hg₃_sq : g₃ * g₃ = 1 := by
    funext x; rw [end_mul_apply, end_one_apply]; dsimp only [g₃]
    rw [← add_assoc, hhalf_add, zero_add]
  have hcomm : Commute circleNegEnd g₃ := by
    rw [Commute, SemiconjBy]; funext x
    rw [end_mul_apply, end_mul_apply, circleNegEnd_apply, circleNegEnd_apply]; dsimp only [g₃]
    rw [neg_add_rev, neg_eq_iff_add_eq_zero.mpr hhalf_add, add_comm]
  have hne : circleNegEnd ≠ g₃ := fun h ↦ by
    have h0 := congrArg (fun f : Function.End UnitAddCircle ↦ f 0) h
    simp only [g₃, circleNegEnd_apply, neg_zero, add_zero] at h0
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0.symm
    rw [zsmul_one] at hz
    have h2z : (2 * z : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * z = 1 by linarith)
    omega
  refine ⟨circleNegEnd, g₃, hne, hcomm, circleNegEnd_mul_self, hg₃_sq,
    IsWeaklyPeriodicFamily.of_finite_pairwise_commute
      ((Set.finite_singleton g₃).insert circleNegEnd) ?_ ?_⟩
  · rintro u (rfl | rfl) v (rfl | rfl) huv
    · exact (huv rfl).elim
    · exact hcomm
    · exact hcomm.symm
    · exact (huv rfl).elim
  · rintro u (rfl | rfl)
    · exact isWeaklyPeriodicFamily_singleton_circleNegEnd
    · refine isWeaklyPeriodicFamily_singleton_of_pow_eq (m := 0) (p := 2) (by omega) ?_
      simp [sq, hg₃_sq]

/-! #### Eventual Periodicity of Piecewise-Selected Orbits and Quantitative Iterate Bounds -/

private lemma exists_mem_closure_iterate_apply {X : Type*} {S : Set (Function.End X)} {T : X → X}
    (hT : ∀ x : X, ∃ g ∈ S, T x = g x) (x : X) (k : ℕ) :
    ∃ h ∈ Subsemigroup.closure S, T^[k + 1] x = h x := by
  induction k with
  | zero =>
    obtain ⟨g, hg, hgx⟩ := hT x
    exact ⟨g, Subsemigroup.subset_closure hg, hgx⟩
  | succ k ih =>
    obtain ⟨h, hh, hhx⟩ := ih
    obtain ⟨g, hg, hgy⟩ := hT (T^[k + 1] x)
    refine ⟨g * h, (Subsemigroup.closure S).mul_mem (Subsemigroup.subset_closure hg) hh, ?_⟩
    rw [iterate_succ_apply', hgy, hhx, end_mul_apply]

/-- If `S` is a weakly periodic family of endomorphisms and `T` agrees at every point `x` with some
branch `g ∈ S`, then every forward orbit `{y | ∃ k : ℕ, T^[k] x = y}` is finite. -/
theorem IsWeaklyPeriodicFamily.finite_orbit_of_piecewise {X : Type*}
    {S : Set (Function.End X)} {T : X → X}
    (hS : IsWeaklyPeriodicFamily S) (hT : ∀ x : X, ∃ g ∈ S, T x = g x) (x : X) :
    {y : X | ∃ k : ℕ, T^[k] x = y}.Finite := by
  refine ((hS.image fun h : Function.End X ↦ h x).insert x).subset ?_
  rintro _ ⟨_ | k, rfl⟩
  · exact Set.mem_insert x _
  · obtain ⟨h, hh, hhx⟩ := exists_mem_closure_iterate_apply hT x k
    exact Set.mem_insert_of_mem x ⟨h, hh, hhx.symm⟩

/-- If `S` is a weakly periodic family of endomorphisms and `T` agrees at every point `x` with some
branch `g ∈ S`, then every point `x : X` is eventually periodic under `T`. -/
theorem IsWeaklyPeriodicFamily.eventuallyPeriodic_of_piecewise {X : Type*}
    {S : Set (Function.End X)} {T : X → X}
    (hS : IsWeaklyPeriodicFamily S) (hT : ∀ x : X, ∃ g ∈ S, T x = g x) (x : X) :
    ∃ m p : ℕ, 1 ≤ p ∧ T^[m + p] x = T^[m] x := by
  let orb : Set X := {y : X | ∃ k : ℕ, T^[k] x = y}
  have : Finite orb := (hS.finite_orbit_of_piecewise hT x).to_subtype
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ ↦ (⟨T^[k] x, ⟨k, rfl⟩⟩ : orb))
  have hval : T^[i] x = T^[j] x := Subtype.ext_iff.mp heq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, j - i, by omega, by rw [Nat.add_sub_of_le hlt.le]; exact hval.symm⟩
  · exact ⟨j, i - j, by omega, by rw [Nat.add_sub_of_le hgt.le]; exact hval⟩

/-- Quantitative global eventual periodicity: if `{f : X → X | ∃ k ≥ 1, f = T^[k]}` is finite of
cardinality `Nat.card ≤ M`, then there exist `m ≥ 1` and `p ≥ 1` with `m + p ≤ M + 1` and
`T^[m + p] = T^[m]`. -/
theorem exists_iterate_add_eq_le_of_finite_of_natCard_le {X : Type*} {T : X → X} {M : ℕ}
    (hfin : {f : X → X | ∃ k ≥ 1, f = T^[k]}.Finite)
    (hcard : Nat.card {f : X → X | ∃ k ≥ 1, f = T^[k]} ≤ M) :
    ∃ m p : ℕ, 1 ≤ m ∧ 1 ≤ p ∧ m + p ≤ M + 1 ∧ T^[m + p] = T^[m] := by
  let I : Set (X → X) := {f : X → X | ∃ k ≥ 1, f = T^[k]}
  change Nat.card I ≤ M at hcard
  let : Fintype I := hfin.fintype
  have hlt : Fintype.card I < Fintype.card (Fin (M + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun r : Fin (M + 1) ↦ (⟨T^[r.val + 1], r.val + 1, Nat.succ_pos r.val, rfl⟩ : I)) hlt
  have hval : T^[a.val + 1] = T^[b.val + 1] := Subtype.ext_iff.mp heq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt' | hgt'
  · exact ⟨a.val + 1, b.val - a.val, Nat.succ_pos _, by omega, by omega,
      by rw [show a.val + 1 + (b.val - a.val) = b.val + 1 by omega]; exact hval.symm⟩
  · exact ⟨b.val + 1, a.val - b.val, Nat.succ_pos _, by omega, by omega,
      by rw [show b.val + 1 + (a.val - b.val) = a.val + 1 by omega]; exact hval⟩

/-- If `{f : X → X | ∃ k ≥ 1, f = T^[k]}` is finite, then `T^[m + p] = T^[m]` for some `m ≥ 1` and
`p ≥ 1`. -/
theorem exists_iterate_add_eq_of_finite {X : Type*} {T : X → X}
    (hfin : {f : X → X | ∃ k ≥ 1, f = T^[k]}.Finite) :
    ∃ m p : ℕ, 1 ≤ m ∧ 1 ≤ p ∧ T^[m + p] = T^[m] := by
  obtain ⟨m, p, hm, hp, -, heq⟩ :=
    exists_iterate_add_eq_le_of_finite_of_natCard_le hfin le_rfl
  exact ⟨m, p, hm, hp, heq⟩

end WeaklyPeriodic

end PaperLib.Dynamics

namespace PaperLib.Subgroup

section SetwiseCommuting

variable {G : Type*} [Group G]

private lemma coe_sup_eq_mul_of_mul_comm {K L : _root_.Subgroup G}
    (hcomm : (K : Set G) * (L : Set G) = (L : Set G) * (K : Set G)) :
    ((K ⊔ L : _root_.Subgroup G) : Set G) = (K : Set G) * (L : Set G) := by
  let P : _root_.Subgroup G :=
    { carrier := (K : Set G) * (L : Set G)
      one_mem' := ⟨1, K.one_mem, 1, L.one_mem, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, hk₁, l₁, hl₁, rfl⟩ ⟨k₂, hk₂, l₂, hl₂, rfl⟩
        obtain ⟨k₃, hk₃, l₃, hl₃, heq⟩ := Set.mem_mul.mp (hcomm ▸ Set.mem_mul.mpr
          ⟨l₁, hl₁, k₂, hk₂, rfl⟩)
        refine Set.mem_mul.mpr ⟨k₁ * k₃, K.mul_mem hk₁ hk₃, l₃ * l₂, L.mul_mem hl₃ hl₂, ?_⟩
        dsimp only; rw [mul_assoc k₁ k₃, ← mul_assoc k₃ l₃, heq]; simp only [mul_assoc]
      inv_mem' := by
        rintro _ ⟨k, hk, l, hl, rfl⟩
        rw [mul_inv_rev, hcomm]; exact ⟨l⁻¹, L.inv_mem hl, k⁻¹, K.inv_mem hk, rfl⟩ }
  refine Set.Subset.antisymm ?_ (by
    rintro _ ⟨k, hk, l, hl, rfl⟩
    exact (K ⊔ L).mul_mem (_root_.Subgroup.mem_sup_left hk) (_root_.Subgroup.mem_sup_right hl))
  have hK : K ≤ P := fun k hk ↦ ⟨k, hk, 1, L.one_mem, mul_one k⟩
  have hL : L ≤ P := fun l hl ↦ ⟨1, K.one_mem, l, hl, one_mul l⟩
  exact (sup_le hK hL : K ⊔ L ≤ P)

private lemma natCard_sup_le_mul_of_mul_comm {K L : _root_.Subgroup G}
    (hK : (K : Set G).Finite) (hL : (L : Set G).Finite)
    (hcomm : (K : Set G) * (L : Set G) = (L : Set G) * (K : Set G)) :
    Nat.card (K ⊔ L : _root_.Subgroup G) ≤ Nat.card K * Nat.card L := by
  have : Finite K := hK.to_subtype
  have : Finite L := hL.to_subtype
  let φ : K × L → (K ⊔ L : _root_.Subgroup G) := fun p ↦
    ⟨(p.1 : G) * (p.2 : G),
      (K ⊔ L).mul_mem (_root_.Subgroup.mem_sup_left p.1.2) (_root_.Subgroup.mem_sup_right p.2.2)⟩
  have hsurj : Function.Surjective φ := fun ⟨g, hg⟩ ↦ by
    have hg' : g ∈ (K : Set G) * (L : Set G) := by rwa [← coe_sup_eq_mul_of_mul_comm hcomm]
    obtain ⟨k, hk, l, hl, rfl⟩ := Set.mem_mul.mp hg'
    exact ⟨(⟨k, hk⟩, ⟨l, hl⟩), rfl⟩
  exact (Nat.card_le_card_of_surjective φ hsurj).trans_eq (Nat.card_prod K L)

private lemma closure_iUnion_mul_comm {ι : Type*} (H : ι → _root_.Subgroup G)
    (L : _root_.Subgroup G)
    (hcomm : ∀ i, (H i : Set G) * (L : Set G) = (L : Set G) * (H i : Set G)) :
    (_root_.Subgroup.closure (⋃ i, (H i : Set G)) : Set G) * (L : Set G) =
      (L : Set G) * (_root_.Subgroup.closure (⋃ i, (H i : Set G)) : Set G) := by
  let K : _root_.Subgroup G := _root_.Subgroup.closure (⋃ i, (H i : Set G))
  have hboth : ∀ k ∈ K,
      (∀ l ∈ (L : Set G), k * l ∈ (L : Set G) * (K : Set G)) ∧
        (∀ l ∈ (L : Set G), l * k ∈ (K : Set G) * (L : Set G)) := fun k hk ↦ by
    induction hk using _root_.Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
      · obtain ⟨l', hl', h', hh', heq⟩ :=
          Set.mem_mul.mp (hcomm i ▸ Set.mem_mul.mpr ⟨x, hxi, l, hl, rfl⟩)
        exact Set.mem_mul.mpr
          ⟨l', hl', h', _root_.Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, hh'⟩), heq⟩
      · obtain ⟨h', hh', l', hl', heq⟩ :=
          Set.mem_mul.mp ((hcomm i).symm ▸ Set.mem_mul.mpr ⟨l, hl, x, hxi, rfl⟩)
        exact Set.mem_mul.mpr
          ⟨h', _root_.Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, hh'⟩), l', hl', heq⟩
    | one =>
      exact ⟨fun l hl ↦ Set.mem_mul.mpr ⟨l, hl, 1, K.one_mem, by simp⟩,
        fun l hl ↦ Set.mem_mul.mpr ⟨1, K.one_mem, l, hl, by simp⟩⟩
    | mul x y _ _ ihx ihy =>
      refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
      · obtain ⟨l₁, hl₁, k₂, hk₂, hyl⟩ := Set.mem_mul.mp (ihy.1 l hl)
        obtain ⟨l₂, hl₂, k₁, hk₁, hxl₁⟩ := Set.mem_mul.mp (ihx.1 l₁ hl₁)
        refine Set.mem_mul.mpr ⟨l₂, hl₂, k₁ * k₂, K.mul_mem hk₁ hk₂, ?_⟩
        rw [← mul_assoc, hxl₁, mul_assoc, hyl, mul_assoc]
      · obtain ⟨k₁, hk₁, l₁, hl₁, hlx⟩ := Set.mem_mul.mp (ihx.2 l hl)
        obtain ⟨k₂, hk₂, l₂, hl₂, hl₁y⟩ := Set.mem_mul.mp (ihy.2 l₁ hl₁)
        refine Set.mem_mul.mpr ⟨k₁ * k₂, K.mul_mem hk₁ hk₂, l₂, hl₂, ?_⟩
        rw [mul_assoc, hl₁y, ← mul_assoc, hlx, mul_assoc]
    | inv x _ ih =>
      refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
      · obtain ⟨k', hk', l', hl', heq⟩ := Set.mem_mul.mp (ih.2 l⁻¹ (L.inv_mem hl))
        refine Set.mem_mul.mpr ⟨l'⁻¹, L.inv_mem hl', k'⁻¹, K.inv_mem hk', ?_⟩
        rw [← mul_inv_rev, heq, mul_inv_rev, inv_inv]
      · obtain ⟨l', hl', k', hk', heq⟩ := Set.mem_mul.mp (ih.1 l⁻¹ (L.inv_mem hl))
        refine Set.mem_mul.mpr ⟨k'⁻¹, K.inv_mem hk', l'⁻¹, L.inv_mem hl', ?_⟩
        rw [← mul_inv_rev, heq, mul_inv_rev, inv_inv]
  exact Set.Subset.antisymm
    (by rintro _ ⟨k, hk, l, hl, rfl⟩; exact (hboth k hk).1 l hl)
    (by rintro _ ⟨l, hl, k, hk, rfl⟩; exact (hboth k hk).2 l hl)

private lemma iUnion_fin_succ_eq {α : Type*} {n : ℕ} (s : Fin (n + 1) → Set α) :
    (⋃ i : Fin (n + 1), s i) = (⋃ i : Fin n, s i.castSucc) ∪ s (Fin.last n) := by
  ext x; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ']

/-- If `H : Fin n → Subgroup G` is a finite family of finite subgroups that commute setwise in
every ordered pair `i < j`, then the subgroup generated by `⋃ i, H i` is finite. -/
theorem finite_closure_iUnion_of_mul_comm {n : ℕ} (H : Fin n → _root_.Subgroup G)
    (hfin : ∀ i, (H i : Set G).Finite)
    (hcomm : ∀ i j, i < j → (H i : Set G) * (H j : Set G) = (H j : Set G) * (H i : Set G)) :
    (_root_.Subgroup.closure (⋃ i, (H i : Set G)) : Set G).Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iUnion_fin_succ_eq, _root_.Subgroup.closure_union, _root_.Subgroup.closure_eq]
    have hK_fin := ih (fun i ↦ H i.castSucc) (fun i ↦ hfin i.castSucc)
      (fun i j hij ↦ hcomm i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
    have hKL_comm := closure_iUnion_mul_comm (fun i : Fin n ↦ H i.castSucc) (H (Fin.last n))
      (fun i ↦ hcomm i.castSucc (Fin.last n) (Fin.castSucc_lt_last i))
    rw [coe_sup_eq_mul_of_mul_comm hKL_comm]
    exact hK_fin.mul (hfin (Fin.last n))

/-- Product cardinality bound for pairwise setwise-commuting finite subgroups: if each `H i` is
finite and `(H i : Set G) * (H j : Set G) = (H j : Set G) * (H i : Set G)` whenever `i < j`, then
`Nat.card (Subgroup.closure (⋃ i, (H i : Set G))) ≤ ∏ i, Nat.card (H i)`. -/
theorem natCard_closure_iUnion_le_prod_of_mul_comm {n : ℕ} (H : Fin n → _root_.Subgroup G)
    (hfin : ∀ i, (H i : Set G).Finite)
    (hcomm : ∀ i j, i < j → (H i : Set G) * (H j : Set G) = (H j : Set G) * (H i : Set G)) :
    Nat.card (_root_.Subgroup.closure (⋃ i, (H i : Set G))) ≤ ∏ i, Nat.card (H i) := by
  induction n with
  | zero =>
    have hbot : _root_.Subgroup.closure (⋃ i : Fin 0, (H i : Set G)) = ⊥ := by simp
    rw [hbot, Finset.univ_eq_empty, Finset.prod_empty]; simp
  | succ n ih =>
    rw [iUnion_fin_succ_eq, _root_.Subgroup.closure_union, _root_.Subgroup.closure_eq,
      Fin.prod_univ_castSucc]
    have hK_fin := finite_closure_iUnion_of_mul_comm (fun i ↦ H i.castSucc)
      (fun i ↦ hfin i.castSucc)
      (fun i j hij ↦ hcomm i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
    have hKL_comm := closure_iUnion_mul_comm (fun i : Fin n ↦ H i.castSucc) (H (Fin.last n))
      (fun i ↦ hcomm i.castSucc (Fin.last n) (Fin.castSucc_lt_last i))
    have hstep := natCard_sup_le_mul_of_mul_comm hK_fin (hfin (Fin.last n)) hKL_comm
    have hih := ih (fun i ↦ H i.castSucc) (fun i ↦ hfin i.castSucc)
      (fun i j hij ↦ hcomm i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
    exact hstep.trans (Nat.mul_le_mul_right _ hih)

end SetwiseCommuting

end PaperLib.Subgroup

/-! ### 4. Quantitative Kac Sublevel Return-Time Positivity -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section KacSublevel

private lemma enat_ennreal_le_iff_le_floor {z : ℕ∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    (z : ℝ≥0∞) ≤ c ↔ z ≤ (⌊c.toReal⌋₊ : ℕ∞) := by
  cases z using ENat.recTopCoe with
  | top => simp [hc]
  | coe k =>
    have hcast : (((k : ℕ∞) : ℝ≥0∞)) = (k : ℝ≥0∞) := rfl
    rw [hcast, Nat.cast_le]
    refine ⟨fun h ↦ (Nat.le_floor_iff ENNReal.toReal_nonneg).mpr ?_, fun h ↦ ?_⟩
    · simpa using ENNReal.toReal_mono hc h
    · rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal ((Nat.le_floor_iff ENNReal.toReal_nonneg).mp h)

/-- **Quantitative Kac sublevel return-time positivity**: for any map `T` preserving a finite
measure `μ` and any measurable set `A` with `μ A ≠ 0`, the sublevel set of points in `A` whose
first return time is at most `μ (orbitSweep T A) / μ A` has strictly positive measure. -/
theorem MeasurePreserving.measure_firstReturnTime_le_div_pos
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    0 < μ {x ∈ A | (firstReturnTime T A x : ℝ≥0∞) ≤
      μ (orbitSweep T A) / μ A} := by
  set c : ℝ≥0∞ := μ (orbitSweep T A) / μ A
  have hc_top : c ≠ ⊤ := ENNReal.div_ne_top (measure_ne_top μ _) hμA
  let m : ℕ := ⌊c.toReal⌋₊
  have hc_lt : c < ((m + 1 : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hc_top, ← ENNReal.ofReal_natCast]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    exact_mod_cast Nat.lt_floor_add_one c.toReal
  set S : Set X := {x ∈ A | (firstReturnTime T A x : ℝ≥0∞) ≤ c}
  set E : Set X := {x ∈ A | (m : ℕ∞) < firstReturnTime T A x}
  have hE_meas : MeasurableSet E := by
    change MeasurableSet {x ∈ A | (m : ℕ∞) < firstReturnTime T A x}
    rw [← inter_preimage_avoidingUpTo_eq]
    exact hA.inter (hT.measurable (measurableSet_avoidingUpTo hT.measurable hA m))
  have hpart : A ⊆ S ∪ E := fun x hxA ↦ by
    by_cases hx : (firstReturnTime T A x : ℝ≥0∞) ≤ c
    · exact Or.inl ⟨hxA, hx⟩
    · exact Or.inr ⟨hxA, lt_of_not_ge (mt (enat_ennreal_le_iff_le_floor hc_top).mpr hx)⟩
  by_contra hnotpos
  have hS0 : μ S = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hnotpos)
  have hμE_eq : μ E = μ A := le_antisymm (measure_mono fun _ hx ↦ hx.1) <| by
    calc
      μ A ≤ μ (S ∪ E) := measure_mono hpart
      _ ≤ μ S + μ E := measure_union_le S E
      _ = μ E := by rw [hS0, zero_add]
  have hlow : ∀ x ∈ E, ((m + 1 : ℕ) : ℝ≥0∞) ≤ (firstReturnTime T A x : ℝ≥0∞) := fun x hx ↦ by
    cases hfr : firstReturnTime T A x using ENat.recTopCoe with
    | top => simp
    | coe k =>
      have hmk : m < k := Nat.cast_lt.mp (hfr ▸ hx.2)
      exact_mod_cast Nat.succ_le_of_lt hmk
  have hint : ((m + 1 : ℕ) : ℝ≥0∞) * μ A ≤ c * μ A := by
    calc
      ((m + 1 : ℕ) : ℝ≥0∞) * μ A = ((m + 1 : ℕ) : ℝ≥0∞) * μ E := by rw [hμE_eq]
      _ = ∫⁻ _ in E, ((m + 1 : ℕ) : ℝ≥0∞) ∂μ := by simp
      _ ≤ ∫⁻ x in E, (firstReturnTime T A x : ℝ≥0∞) ∂μ := setLIntegral_mono' hE_meas hlow
      _ ≤ ∫⁻ x in A, (firstReturnTime T A x : ℝ≥0∞) ∂μ := lintegral_mono_set fun _ hx ↦ hx.1
      _ = μ (orbitSweep T A) := hT.setLIntegral_firstReturnTime_eq_measure_orbitSweep hA
      _ = c * μ A := (ENNReal.div_mul_cancel hμA (measure_ne_top μ A)).symm
  exact hc_lt.not_ge ((ENNReal.mul_le_mul_iff_left hμA (measure_ne_top μ A)).mp hint)

/-- On a probability space, every measurable set `A` with `μ A ≠ 0` contains a positive-measure
subset of points whose first return time under a `μ`-preserving map `T` is at most `(μ A)⁻¹`. -/
theorem MeasurePreserving.measure_firstReturnTime_le_inv_pos
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    0 < μ {x ∈ A | (firstReturnTime T A x : ℝ≥0∞) ≤ (μ A)⁻¹} := by
  refine (MeasurePreserving.measure_firstReturnTime_le_div_pos hT hA hμA).trans_le
    (measure_mono fun x hx ↦ ⟨hx.1, ?_⟩)
  calc
    (firstReturnTime T A x : ℝ≥0∞) ≤ μ (orbitSweep T A) / μ A := hx.2
    _ ≤ μ Set.univ / μ A := ENNReal.div_le_div_right (measure_mono (Set.subset_univ _)) (μ A)
    _ = (μ A)⁻¹ := by rw [measure_univ, one_div]

/-- Real-valued probability formulation of
`PaperLib.MeasureTheory.MeasurePreserving.measure_firstReturnTime_le_inv_pos`: for a
probability-preserving map `T` and measurable `A` with `μ A ≠ 0`, the set of points in `A` with
finite first return time `≤ (μ.real A)⁻¹` has strictly positive `μ.real` measure. -/
theorem MeasurePreserving.measureReal_firstReturnTime_le_inv_pos
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    0 < μ.real {x ∈ A | firstReturnTime T A x ≠ ⊤ ∧
      ((firstReturnTime T A x).toNat : ℝ) ≤ (μ.real A)⁻¹} := by
  let S₁ : Set X := {x ∈ A | (firstReturnTime T A x : ℝ≥0∞) ≤ (μ A)⁻¹}
  let S₂ : Set X := {x ∈ A | firstReturnTime T A x ≠ ⊤ ∧
    ((firstReturnTime T A x).toNat : ℝ) ≤ (μ.real A)⁻¹}
  have hinv_top : (μ A)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hμA
  have hsub : S₁ ⊆ S₂ := fun x hx ↦ by
    cases hfr : firstReturnTime T A x using ENat.recTopCoe with
    | top => exact (hinv_top (top_unique (by simpa [hfr] using hx.2))).elim
    | coe k =>
      refine ⟨hx.1, by simp [hfr], ?_⟩
      have hreal := ENNReal.toReal_mono hinv_top (by simpa [hfr] using hx.2)
      simpa [hfr, Measure.real, ENNReal.toReal_inv] using hreal
  have hpos : 0 < μ S₂ :=
    (MeasurePreserving.measure_firstReturnTime_le_inv_pos hT hA hμA).trans_le (measure_mono hsub)
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top μ S₂)

/-- Active and threshold-sharpness witness on `ZMod 3`: under the uniform probability measure
`(3 : ℝ≥0∞)⁻¹ • Measure.count` and unit shift `x ↦ x + 1`, the singleton `A = {0}` has
`(μ A)⁻¹ = 3`, positive sublevel return measure at threshold `(μ.real A)⁻¹`, and empty sublevel
return set at threshold `2 < 3`. -/
theorem exists_nontrivial_firstReturnTime_le_inv_sharp_zmod3 :
    ∃ (μ : Measure (ZMod 3)) (T : ZMod 3 → ZMod 3) (A : Set (ZMod 3)),
      IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧ MeasurableSet A ∧ μ A ≠ 0 ∧
        (μ A)⁻¹ = 3 ∧
        0 < μ.real {x ∈ A | firstReturnTime T A x ≠ ⊤ ∧
          ((firstReturnTime T A x).toNat : ℝ) ≤ (μ.real A)⁻¹} ∧
        {x ∈ A | (firstReturnTime T A x : ℝ≥0∞) ≤ 2} = ∅ := by
  let μ : Measure (ZMod 3) := (3 : ℝ≥0∞)⁻¹ • Measure.count
  let e : ZMod 3 ≃ ZMod 3 := Equiv.addRight (1 : ZMod 3)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_natCard,
      Nat.card_zmod]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  have hmp_count : MeasurePreserving e Measure.count Measure.count := by
    refine ⟨measurable_of_finite e, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply (measurable_of_finite e) hs, Measure.count_apply hs,
      Measure.count_apply (measurable_of_finite e hs)]
    have hs_eq : s = e '' (e ⁻¹' s) := (Set.image_preimage_eq s e.surjective).symm
    conv_rhs => rw [hs_eq]
    exact congrArg ((↑) : ℕ∞ → ℝ≥0∞) (e.injective.encard_image (e ⁻¹' s)).symm
  have hmp : MeasurePreserving (· + (1 : ZMod 3)) μ μ := hmp_count.smul_measure (3 : ℝ≥0∞)⁻¹
  have hA : MeasurableSet ({0} : Set (ZMod 3)) := trivial
  have hμA_eq : μ ({0} : Set (ZMod 3)) = (3 : ℝ≥0∞)⁻¹ := by simp [μ]
  have hμA_ne : μ ({0} : Set (ZMod 3)) ≠ 0 := by
    rw [hμA_eq]; exact ENNReal.inv_ne_zero.mpr (by simp)
  have hinv : (μ ({0} : Set (ZMod 3)))⁻¹ = 3 := by rw [hμA_eq, inv_inv]
  have hfr0 : firstReturnTime (· + (1 : ZMod 3)) ({0} : Set (ZMod 3)) 0 = ((3 : ℕ) : ℕ∞) := by
    rw [firstReturnTime_eq_nat_iff]
    refine ⟨by omega, by decide, fun m hm1 hm3 ↦ ?_⟩
    interval_cases m <;> decide
  refine ⟨μ, (· + 1), {0}, hprob, hmp, hA, hμA_ne, hinv,
    MeasurePreserving.measureReal_firstReturnTime_le_inv_pos hmp hA hμA_ne, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl
  rw [hfr0]
  norm_num

end KacSublevel

end PaperLib.MeasureTheory
