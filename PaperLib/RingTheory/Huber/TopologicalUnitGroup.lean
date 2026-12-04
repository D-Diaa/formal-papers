module

public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RingTheory.Huber.Padic.Basic
public import TauCeti.RingTheory.Huber.UnitGroup

import Mathlib.Topology.Algebra.Group.Units

/-!
# Topological Unit Groups, Principal Units, Jacobson Radicals, and Invertible Matrices

Over an arbitrary topological ring `R`, the unit group `Rˣ` is topologized via the two-sided
embedding `u ↦ (u, u⁻¹) ∈ R × Rᵐᵒᵖ`, and the subspace topology inherited from `Rˣ ⊆ R` need not
make multiplicative inversion continuous. Over a complete Hausdorff Huber ring `A`, however, the
Neumann series expansion around each unit forces `Ring.inverse` to be continuous on the open unit
locus `{a : A | IsUnit a}` (bounding higher powers in the Neumann remainder by absorbing them
against the boundedness of a ring of definition `A₀ ⊆ A`). Consequently, the coercion
`Units.val : Aˣ → A` and the general linear group inclusion `GL n A → Matrix n n A` are open
topological embeddings (`IsOpenUnits`), the principal units
`U₁(A) := {u : Aˣ | IsTopologicallyNilpotent (u - 1)}` form a clopen subgroup of `Aˣ` homeomorphic
to `{a : A | IsTopologicallyNilpotent a}`, the unit group `Aˣ` is a nonarchimedean topological
group, every topologically nilpotent ideal lies in the closed Jacobson radical `Ring.jacobson A`,
and every proper ideal has proper topological closure.

## Main declarations

* `Huber.ringInverse_one_sub`, `Huber.ringInverse_one_add`: geometric series
  formulas for `Ring.inverse (1 - z)` and `Ring.inverse (1 + a)` in complete Hausdorff
  nonarchimedean topological rings.
* `Huber.continuousAt_ringInverse_of_isUnit`: `Ring.inverse` is continuous at every unit
  of a complete Hausdorff Huber ring `A`.
* `Huber.exists_nhds_subset_isUnit_ringInverse_mem`,
  `Huber.continuousOn_ringInverse_isUnit`: explicit unit-neighbourhood inversion
  continuity and continuity of `Ring.inverse` on the open unit subset `{a : A | IsUnit a}`.
* `Huber.isEmbedding_units_val`, `Huber.isInducing_units_val`,
  `Huber.isOpenEmbedding_units_val`, `Huber.instIsOpenUnits`,
  `Huber.instTopologicalSpaceUnits_eq_induced`: the coercion `Units.val : Aˣ → A` is an
  open topological embedding identifying the group topology on `Aˣ` with the subspace topology.
* `Huber.nhds_units_eq_comap`, `Huber.continuous_into_units_iff`: neighbourhood
  and continuity characterizations for `Aˣ` via the ambient topology of `A`.
* `Huber.topologicallyNilpotentOpenAddSubgroup`: the clopen additive subgroup
  `{a : A | IsTopologicallyNilpotent a}` of any Huber ring `A`, with
  `Huber.isClosed_setOf_isTopologicallyNilpotent`,
  `Huber.isClopen_setOf_isTopologicallyNilpotent`, and upstream carrier bridges
  `Huber.coe_topologicallyNilpotentOpenAddSubgroup_eq_coe_topologicallyNilpotentIdeal` and
  `Huber.topologicallyNilpotentAddEquiv` identifying it with
  `TauCeti.Huber.topologicallyNilpotentIdeal A`.
* `Huber.isTopologicallyNilpotent_inv_sub_one`: if `(u : A) - 1` is topologically
  nilpotent in a complete Hausdorff Huber ring, then so is `(↑u⁻¹ : A) - 1`.
* `Huber.principalUnits`, `Huber.PairOfDefinition.principalUnitsSubgroup`: the
  clopen subgroup `U₁(A) ≤ Aˣ` of principal units and the filtration of open congruence subgroups
  associated to a pair of definition, with `Huber.isClosed_principalUnits`,
  `Huber.isClopen_principalUnits`,
  `Huber.PairOfDefinition.principalUnitsSubgroup_le_principalUnits`,
  `Huber.coe_mem_powerBoundedSubring_of_mem_principalUnits`, and
  `Huber.coe_inv_mem_powerBoundedSubring_of_mem_principalUnits`.
* `Huber.instNonarchimedeanGroupUnits`: the unit group `Aˣ` of a complete Hausdorff Huber
  ring is a `NonarchimedeanGroup` (scoped to `Huber`).
* `Huber.unitOneAddOfIsTopologicallyNilpotent`,
  `Huber.topologicallyNilpotentHomeomorphPrincipalUnits`: the homeomorphism
  `{a : A | IsTopologicallyNilpotent a} ≃ₜ principalUnits A` given by `a ↦ 1 + a` and `u ↦ u - 1`.
* `Huber.le_jacobson_of_forall_isTopologicallyNilpotent`,
  `Huber.radical_le_jacobson_of_isAdic`, `Huber.closure_ne_top_of_ne_top`,
  `Huber.closure_eq_top_iff`, `Huber.isClosed_jacobson`,
  `Huber.jacobson_closure_eq`: Jacobson radical and proper ideal closure properties over
  complete Hausdorff Huber rings.
* `Huber.isOpen_setOf_isUnit_matrix`,
  `Huber.continuousAt_ringInverse_matrix_of_isUnit`,
  `Huber.continuousOn_ringInverse_matrix_isUnit`,
  `Huber.continuousAt_inv_matrix_of_isUnit`,
  `Huber.continuousOn_inv_matrix_isUnit`,
  `Huber.isEmbedding_generalLinearGroup_val`,
  `Huber.isInducing_generalLinearGroup_val`,
  `Huber.isOpenEmbedding_generalLinearGroup_val`,
  `Huber.instIsOpenUnitsMatrix`: openness of invertible matrices, continuity of matrix
  inversion, and open topological embedding of `Matrix.GeneralLinearGroup n A`.
* `Huber.PadicInt.mem_principalUnits_iff`,
  `Huber.exists_mem_ne_one_and_notMem_principalUnits_padicInt_three`,
  `Huber.exists_mem_and_exists_notMem_principalUnits_int`,
  `Huber.exists_isUnit_and_not_isUnit_matrix_fin_two_int`: `p`-adic and discrete witnesses
  for principal units and invertible matrices.
-/

public section

open Filter Pointwise Topology

namespace Huber

open TauCeti.Huber

/-! ### Clopen additive subgroup of topologically nilpotent elements -/

section TopologicallyNilpotentSubgroup

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]

variable (A) in
/-- In any Huber ring `A`, the topologically nilpotent elements
`{a : A | IsTopologicallyNilpotent a}` form an open additive subgroup of `A`. -/
def topologicallyNilpotentOpenAddSubgroup : OpenAddSubgroup A where
  carrier := {a : A | IsTopologicallyNilpotent a}
  add_mem' ha hb := isTopologicallyNilpotent_add ha hb
  zero_mem' := IsTopologicallyNilpotent.zero
  neg_mem' ha := ha.neg
  isOpen' := isOpen_setOf_isTopologicallyNilpotent

variable (A) in
/-- Unfolding lemma for `Huber.topologicallyNilpotentOpenAddSubgroup`. -/
theorem topologicallyNilpotentOpenAddSubgroup_def :
    topologicallyNilpotentOpenAddSubgroup A =
      { carrier := {a : A | IsTopologicallyNilpotent a}
        add_mem' := fun ha hb ↦ isTopologicallyNilpotent_add ha hb
        zero_mem' := IsTopologicallyNilpotent.zero
        neg_mem' := fun ha ↦ ha.neg
        isOpen' := isOpen_setOf_isTopologicallyNilpotent } := by
  rfl

/-- Membership in `topologicallyNilpotentOpenAddSubgroup A` is equivalent to topological
nilpotence. -/
@[simp, grind =]
theorem mem_topologicallyNilpotentOpenAddSubgroup {a : A} :
    a ∈ topologicallyNilpotentOpenAddSubgroup A ↔ IsTopologicallyNilpotent a :=
  Iff.rfl

/-- The underlying set of `topologicallyNilpotentOpenAddSubgroup A` is the set of topologically
nilpotent elements of `A`. -/
@[simp, norm_cast]
theorem coe_topologicallyNilpotentOpenAddSubgroup :
    (topologicallyNilpotentOpenAddSubgroup A : Set A) = {a : A | IsTopologicallyNilpotent a} := by
  rfl

/-- The set of topologically nilpotent elements of a Huber ring is closed in `A`, being an open
additive subgroup of a topological additive group. -/
theorem isClosed_setOf_isTopologicallyNilpotent :
    IsClosed {a : A | IsTopologicallyNilpotent a} :=
  (topologicallyNilpotentOpenAddSubgroup A).isClosed

/-- The set of topologically nilpotent elements of a Huber ring is both closed and open in `A`. -/
theorem isClopen_setOf_isTopologicallyNilpotent :
    IsClopen {a : A | IsTopologicallyNilpotent a} :=
  (topologicallyNilpotentOpenAddSubgroup A).isClopen

/-- The underlying set of `topologicallyNilpotentOpenAddSubgroup A` coincides with the image in
`A` of the upstream ideal `TauCeti.Huber.topologicallyNilpotentIdeal A` of
`TauCeti.Huber.powerBoundedSubring A`. -/
theorem coe_topologicallyNilpotentOpenAddSubgroup_eq_coe_topologicallyNilpotentIdeal :
    (topologicallyNilpotentOpenAddSubgroup A : Set A) =
      Subtype.val '' (TauCeti.Huber.topologicallyNilpotentIdeal A :
        Set (TauCeti.Huber.powerBoundedSubring A)) :=
  (TauCeti.Huber.coe_topologicallyNilpotentIdeal (A := A)).symm

variable (A) in
/-- Canonical additive group isomorphism identifying `topologicallyNilpotentOpenAddSubgroup A`
with the underlying additive subgroup of `TauCeti.Huber.topologicallyNilpotentIdeal A`. -/
def topologicallyNilpotentAddEquiv :
    topologicallyNilpotentOpenAddSubgroup A ≃+
      (TauCeti.Huber.topologicallyNilpotentIdeal A).toAddSubgroup where
  toFun a := ⟨⟨a.1, TauCeti.Huber.mem_powerBoundedSubring.mpr
    (IsPowerBounded.of_isTopologicallyNilpotent a.2)⟩,
    TauCeti.Huber.mem_topologicallyNilpotentIdeal.mpr a.2⟩
  invFun a := ⟨(a.1 : A), TauCeti.Huber.mem_topologicallyNilpotentIdeal.mp a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable (A) in
/-- Unfolding lemma for `Huber.topologicallyNilpotentAddEquiv`. -/
theorem topologicallyNilpotentAddEquiv_def :
    (topologicallyNilpotentAddEquiv A).toEquiv =
      { toFun := fun a ↦
          ⟨⟨a.1, TauCeti.Huber.mem_powerBoundedSubring.mpr
            (IsPowerBounded.of_isTopologicallyNilpotent
              (mem_topologicallyNilpotentOpenAddSubgroup.mp a.2))⟩,
            TauCeti.Huber.mem_topologicallyNilpotentIdeal.mpr
              (mem_topologicallyNilpotentOpenAddSubgroup.mp a.2)⟩
        invFun := fun a ↦
          ⟨(a.1 : A), mem_topologicallyNilpotentOpenAddSubgroup.mpr
            (TauCeti.Huber.mem_topologicallyNilpotentIdeal.mp a.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := by
  rfl

/-- The forward map of `topologicallyNilpotentAddEquiv A` preserves underlying elements of `A`. -/
@[simp]
theorem topologicallyNilpotentAddEquiv_apply (a : topologicallyNilpotentOpenAddSubgroup A) :
    (((topologicallyNilpotentAddEquiv A a :
      (TauCeti.Huber.topologicallyNilpotentIdeal A).toAddSubgroup) :
        TauCeti.Huber.powerBoundedSubring A) : A) = (a : A) := by
  rfl

/-- The inverse map of `topologicallyNilpotentAddEquiv A` preserves underlying elements of `A`. -/
@[simp]
theorem topologicallyNilpotentAddEquiv_symm_apply
    (a : (TauCeti.Huber.topologicallyNilpotentIdeal A).toAddSubgroup) :
    ((topologicallyNilpotentAddEquiv A).symm a : A) =
      ((a : TauCeti.Huber.powerBoundedSubring A) : A) := by
  rfl

end TopologicallyNilpotentSubgroup

/-! ### Geometric series inverse in complete Hausdorff nonarchimedean rings -/

section GeometricSeriesInverse

variable {A : Type*} [Ring A] [UniformSpace A] [T0Space A] [CompleteSpace A]
  [IsUniformAddGroup A] [NonarchimedeanAddGroup A]

private theorem tsum_pow_eq_one_add_tsum_pow_succ {z : A} (hz : IsTopologicallyNilpotent z) :
    (∑' n : ℕ, z ^ n) = 1 + ∑' k : ℕ, z ^ (k + 1) := by
  simpa only [pow_zero] using hz.summable_pow.tsum_eq_zero_add

variable [IsTopologicalRing A]

/-- For a topologically nilpotent element `z` in a complete Hausdorff nonarchimedean topological
ring `A`, the inverse of `1 - z` equals the geometric series `∑' n : ℕ, z ^ n`. -/
theorem ringInverse_one_sub {z : A} (hz : IsTopologicallyNilpotent z) :
    Ring.inverse (1 - z) = ∑' n : ℕ, z ^ n := by
  let v : Aˣ := ⟨1 - z, ∑' n : ℕ, z ^ n,
    hz.summable_pow.one_sub_mul_tsum_pow, hz.summable_pow.tsum_pow_mul_one_sub⟩
  change Ring.inverse (v : A) = (↑v⁻¹ : A)
  exact Ring.inverse_unit v

/-- For a topologically nilpotent element `a` in a complete Hausdorff nonarchimedean topological
ring `A`, the inverse of `1 + a` equals the alternating geometric series `∑' n : ℕ, (-a) ^ n`. -/
theorem ringInverse_one_add {a : A} (ha : IsTopologicallyNilpotent a) :
    Ring.inverse (1 + a) = ∑' n : ℕ, (-a) ^ n := by
  rw [← sub_neg_eq_add]
  exact ringInverse_one_sub ha.neg

end GeometricSeriesInverse

/-! ### Continuity of inversion and open topological embedding of the unit group -/

section ContinuousInversion

variable {A : Type*} [CommRing A] [UniformSpace A] [T0Space A] [CompleteSpace A]
  [IsTopologicalRing A] [IsUniformAddGroup A] [IsHuberRing A]

/-- **Continuity of multiplicative inversion at a unit of a complete Hausdorff Huber ring**: for
every unit `u : A`, `Ring.inverse` is continuous at `u` for the ambient topology of `A`. -/
theorem continuousAt_ringInverse_of_isUnit {u : A} (hu : IsUnit u) :
    ContinuousAt Ring.inverse u := by
  obtain ⟨u, rfl⟩ := hu
  rw [ContinuousAt, tendsto_def]
  intro W' hW'
  rw [Ring.inverse_unit u] at hW'
  have hW₀ : (fun y : A ↦ (↑u⁻¹ : A) + y) ⁻¹' W' ∈ 𝓝 (0 : A) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hW')
  obtain ⟨W, hWW'⟩ := NonarchimedeanAddGroup.is_nonarchimedean _ hW₀
  have hW_mul : (fun y : A ↦ y * (↑u⁻¹ : A)) ⁻¹' (W : Set A) ∈ 𝓝 (0 : A) :=
    (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using W.mem_nhds_zero)
  obtain ⟨W₁, hW₁W⟩ := NonarchimedeanAddGroup.is_nonarchimedean _ hW_mul
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  obtain ⟨V₀, hV₀, hV₀A₀⟩ :=
    isBounded_iff.mp P.isBounded_ringOfDefinition (W₁ : Set A) W₁.mem_nhds_zero
  have hU₀ : V₀ ∩ (P.ringOfDefinition : Set A) ∩ {z : A | IsTopologicallyNilpotent z} ∈
      𝓝 (0 : A) :=
    Filter.inter_mem
      (Filter.inter_mem hV₀ (P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem))
      (isOpen_setOf_isTopologicallyNilpotent.mem_nhds IsTopologicallyNilpotent.zero)
  have hcont : Continuous (fun x : A ↦ 1 - (↑u⁻¹ : A) * x) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hV : (fun x : A ↦ 1 - (↑u⁻¹ : A) * x) ⁻¹'
      (V₀ ∩ (P.ringOfDefinition : Set A) ∩ {z : A | IsTopologicallyNilpotent z}) ∈ 𝓝 (u : A) := by
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa [u.inv_mul] using hU₀
  refine Filter.mem_of_superset hV ?_
  rintro x ⟨⟨hxV₀, hxA₀⟩, hxNil⟩
  set z : A := 1 - (↑u⁻¹ : A) * x
  have hzNil : IsTopologicallyNilpotent z := hxNil
  let v : Aˣ := ⟨1 - z, ∑' n : ℕ, z ^ n,
    hzNil.summable_pow.one_sub_mul_tsum_pow, hzNil.summable_pow.tsum_pow_mul_one_sub⟩
  have hxv : x = (u * v : Aˣ) := by
    change x = (u : A) * (1 - z)
    have h1z : 1 - z = (↑u⁻¹ : A) * x := sub_sub_cancel 1 _
    rw [h1z, ← mul_assoc, u.mul_inv, one_mul]
  have hxinv : Ring.inverse x = (∑' n : ℕ, z ^ n) * (↑u⁻¹ : A) := by
    rw [hxv, Ring.inverse_unit (u * v), mul_inv_rev, Units.val_mul]
    rfl
  set s : A := ∑' k : ℕ, z ^ (k + 1)
  have hsum : (∑' n : ℕ, z ^ n) = 1 + s := tsum_pow_eq_one_add_tsum_pow_succ hzNil
  have hterm : ∀ k : ℕ, z ^ (k + 1) ∈ (W₁ : Set A) := fun k ↦ by
    rw [pow_succ']
    exact hV₀A₀ (Set.mul_mem_mul hxV₀ (P.ringOfDefinition.pow_mem hxA₀ k))
  have hs_mem : s ∈ (W₁ : Set A) :=
    tsum_mem (s := (W₁ : AddSubgroup A)) W₁.isClosed hterm
  have hsu_mem : s * (↑u⁻¹ : A) ∈ (W : Set A) := hW₁W hs_mem
  have hxinv_eq : Ring.inverse x = (↑u⁻¹ : A) + s * (↑u⁻¹ : A) := by
    rw [hxinv, hsum, add_mul, one_mul]
  rw [Set.mem_preimage, hxinv_eq]
  exact hWW' hsu_mem

/-- For every unit `u : Aˣ` of a complete Hausdorff Huber ring `A` and every neighbourhood
`W ∈ 𝓝 (↑u⁻¹ : A)`, there exists `V ∈ 𝓝 (u : A)` contained in `{a : A | IsUnit a}` such that
`Ring.inverse x ∈ W` for all `x ∈ V`. -/
theorem exists_nhds_subset_isUnit_ringInverse_mem (u : Aˣ) {W : Set A} (hW : W ∈ 𝓝 (↑u⁻¹ : A)) :
    ∃ V ∈ 𝓝 (u : A), V ⊆ {a : A | IsUnit a} ∧ ∀ x ∈ V, Ring.inverse x ∈ W := by
  have hinv : Ring.inverse ⁻¹' W ∈ 𝓝 (u : A) :=
    (continuousAt_ringInverse_of_isUnit u.isUnit).preimage_mem_nhds
      (by rwa [Ring.inverse_unit u])
  exact ⟨{a : A | IsUnit a} ∩ Ring.inverse ⁻¹' W,
    Filter.inter_mem (isOpen_setOf_isUnit.mem_nhds u.isUnit) hinv,
    Set.inter_subset_left, fun _ hx ↦ hx.2⟩

/-- **Continuity of multiplicative inversion on the unit group of a complete Hausdorff Huber ring**:
`Ring.inverse` is continuous on the open subset `{a : A | IsUnit a}`. -/
theorem continuousOn_ringInverse_isUnit :
    ContinuousOn Ring.inverse {a : A | IsUnit a} :=
  fun _ hu ↦ (continuousAt_ringInverse_of_isUnit hu).continuousWithinAt

/-- Over a complete Hausdorff Huber ring `A`, the coercion `Units.val : Aˣ → A` is a topological
embedding. -/
theorem isEmbedding_units_val : Topology.IsEmbedding (Units.val : Aˣ → A) :=
  Units.isEmbedding_val_mk' continuousOn_ringInverse_isUnit Ring.inverse_unit

/-- Over a complete Hausdorff Huber ring `A`, the coercion `Units.val : Aˣ → A` is a topologically
inducing map: the group topology on `Aˣ` coincides with the subspace topology inherited from `A`. -/
theorem isInducing_units_val : Topology.IsInducing (Units.val : Aˣ → A) :=
  isEmbedding_units_val.isInducing

/-- **Open topological embedding of the unit group of a complete Hausdorff Huber ring**: the
coercion `Units.val : Aˣ → A` is an open topological embedding. -/
theorem isOpenEmbedding_units_val : Topology.IsOpenEmbedding (Units.val : Aˣ → A) :=
  ⟨isEmbedding_units_val, isOpen_setOf_isUnit⟩

/-- Every complete Hausdorff Huber ring `A` has open topological units (`IsOpenUnits A`). -/
scoped instance (priority := 900) instIsOpenUnits : IsOpenUnits A :=
  ⟨isOpenEmbedding_units_val⟩

/-- On a complete Hausdorff Huber ring `A`, the standard topological group topology on `Aˣ`
coincides with the subspace topology induced from `A` along `Units.val`. -/
theorem instTopologicalSpaceUnits_eq_induced :
    (Units.instTopologicalSpaceUnits : TopologicalSpace Aˣ) =
      TopologicalSpace.induced (Units.val : Aˣ → A) inferInstance :=
  isInducing_units_val.eq_induced

/-- The neighbourhood filter of a unit `u : Aˣ` in a complete Hausdorff Huber ring is the pullback
of `𝓝 (u : A)` along `Units.val`. -/
theorem nhds_units_eq_comap (u : Aˣ) :
    𝓝 u = Filter.comap (Units.val : Aˣ → A) (𝓝 (u : A)) :=
  isInducing_units_val.nhds_eq_comap u

/-- A map into the unit group `Aˣ` of a complete Hausdorff Huber ring is continuous if and only if
its composition with `Units.val : Aˣ → A` is continuous. -/
theorem continuous_into_units_iff {X : Type*} [TopologicalSpace X] {f : X → Aˣ} :
    Continuous f ↔ Continuous (fun x ↦ (f x : A)) :=
  isInducing_units_val.continuous_iff

end ContinuousInversion

/-! ### Principal units and nonarchimedean structure on `Aˣ` -/

section PrincipalUnits

variable {A : Type*} [CommRing A] [UniformSpace A] [T0Space A] [CompleteSpace A]
  [IsTopologicalRing A] [IsUniformAddGroup A] [IsHuberRing A]

/-- If `u : Aˣ` satisfies `IsTopologicallyNilpotent ((u : A) - 1)`, then `(↑u⁻¹ : A) - 1` is also
topologically nilpotent. -/
theorem isTopologicallyNilpotent_inv_sub_one {u : Aˣ}
    (hu : IsTopologicallyNilpotent ((u : A) - 1)) :
    IsTopologicallyNilpotent ((↑u⁻¹ : A) - 1) := by
  set a : A := (u : A) - 1
  have hu_eq : (u : A) = 1 - (-a) := by simp [a]
  have hinv_u : (↑u⁻¹ : A) = Ring.inverse (u : A) := (Ring.inverse_unit u).symm
  have hinv_a : (↑u⁻¹ : A) = ∑' n : ℕ, (-a) ^ n := by
    rw [hinv_u, hu_eq, ringInverse_one_sub hu.neg]
  have hsum : (∑' n : ℕ, (-a) ^ n) = 1 + ∑' k : ℕ, (-a) ^ (k + 1) :=
    tsum_pow_eq_one_add_tsum_pow_succ hu.neg
  have hsub : (↑u⁻¹ : A) - 1 = ∑' k : ℕ, (-a) ^ (k + 1) := by
    rw [hinv_a, hsum, add_sub_cancel_left]
  rw [hsub]
  have hterm : ∀ k : ℕ, (-a) ^ (k + 1) ∈ topologicallyNilpotentOpenAddSubgroup A := fun k ↦ by
    rw [mem_topologicallyNilpotentOpenAddSubgroup, pow_succ]
    exact ((IsPowerBounded.of_isTopologicallyNilpotent hu.neg).pow k).isTopologicallyNilpotent_mul
      hu.neg
  exact tsum_mem (s := (topologicallyNilpotentOpenAddSubgroup A : AddSubgroup A))
    isClosed_setOf_isTopologicallyNilpotent hterm

variable (A) in
/-- **The open subgroup of principal units `U₁(A) ≤ Aˣ`** of a complete Hausdorff Huber ring `A`,
consisting of units `u ∈ Aˣ` such that `u - 1` is topologically nilpotent in `A`. -/
@[expose]
def principalUnits : OpenSubgroup Aˣ where
  carrier := {u : Aˣ | IsTopologicallyNilpotent ((u : A) - 1)}
  mul_mem' {u v} hu hv := by
    change IsTopologicallyNilpotent (((u : A) * (v : A)) - 1)
    have h : (u : A) * (v : A) - 1 =
        ((u : A) - 1) + ((v : A) - 1) + ((u : A) - 1) * ((v : A) - 1) := by ring
    rw [h]
    exact isTopologicallyNilpotent_add (isTopologicallyNilpotent_add hu hv)
      ((IsPowerBounded.of_isTopologicallyNilpotent hu).isTopologicallyNilpotent_mul hv)
  one_mem' := by
    change IsTopologicallyNilpotent ((1 : A) - 1)
    rw [sub_self]
    exact IsTopologicallyNilpotent.zero
  inv_mem' {u} hu := isTopologicallyNilpotent_inv_sub_one hu
  isOpen' := isOpen_setOf_isTopologicallyNilpotent.preimage
    (Units.continuous_val.sub continuous_const)

/-- A unit `u : Aˣ` belongs to `principalUnits A` if and only if `(u : A) - 1` is topologically
nilpotent. -/
@[simp, grind =]
theorem mem_principalUnits {u : Aˣ} :
    u ∈ principalUnits A ↔ IsTopologicallyNilpotent ((u : A) - 1) :=
  Iff.rfl

variable (A) in
/-- Unfolding lemma for `Huber.principalUnits`. -/
theorem principalUnits_def :
    (principalUnits A : Subgroup Aˣ) =
      { carrier := {u : Aˣ | IsTopologicallyNilpotent ((u : A) - 1)}
        mul_mem' := fun hu hv ↦
          mem_principalUnits.mp ((principalUnits A).mul_mem
            (mem_principalUnits.mpr hu) (mem_principalUnits.mpr hv))
        one_mem' := mem_principalUnits.mp (principalUnits A).one_mem
        inv_mem' := fun hu ↦
          mem_principalUnits.mp ((principalUnits A).inv_mem (mem_principalUnits.mpr hu)) } := by
  rfl

/-- The underlying set of `principalUnits A` consists of all units `u` with `(u : A) - 1`
topologically nilpotent. -/
@[simp, norm_cast]
theorem coe_principalUnits :
    (principalUnits A : Set Aˣ) = {u : Aˣ | IsTopologicallyNilpotent ((u : A) - 1)} := by
  rfl

/-- The subgroup of principal units `principalUnits A` is closed in `Aˣ`. -/
theorem isClosed_principalUnits : IsClosed (principalUnits A : Set Aˣ) :=
  (principalUnits A).isClosed

/-- The subgroup of principal units `principalUnits A` is both closed and open in `Aˣ`. -/
theorem isClopen_principalUnits : IsClopen (principalUnits A : Set Aˣ) :=
  (principalUnits A).isClopen

/-- Every principal unit `u ∈ principalUnits A` has underlying element `(u : A)` in
`TauCeti.Huber.powerBoundedSubring A`. -/
theorem coe_mem_powerBoundedSubring_of_mem_principalUnits {u : Aˣ}
    (hu : u ∈ principalUnits A) :
    (u : A) ∈ TauCeti.Huber.powerBoundedSubring A := by
  have hsub : (u : A) - 1 ∈ TauCeti.Huber.powerBoundedSubring A :=
    TauCeti.Huber.mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent hu)
  have heq : (u : A) = ((u : A) - 1) + 1 := (sub_add_cancel (u : A) 1).symm
  rw [heq]
  exact (TauCeti.Huber.powerBoundedSubring A).add_mem hsub
    (TauCeti.Huber.powerBoundedSubring A).one_mem

/-- Every principal unit `u ∈ principalUnits A` has inverse `(↑u⁻¹ : A)` in
`TauCeti.Huber.powerBoundedSubring A`. -/
theorem coe_inv_mem_powerBoundedSubring_of_mem_principalUnits {u : Aˣ}
    (hu : u ∈ principalUnits A) :
    (↑u⁻¹ : A) ∈ TauCeti.Huber.powerBoundedSubring A :=
  coe_mem_powerBoundedSubring_of_mem_principalUnits ((principalUnits A).inv_mem hu)

/-- For a pair of definition `P` of a complete Hausdorff Huber ring `A` and `n ≥ 1`, the units
congruent to `1` modulo `P.idealImage n` form an open subgroup of `Aˣ`. -/
def PairOfDefinition.principalUnitsSubgroup (P : PairOfDefinition A) (n : ℕ) (hn : n ≠ 0) :
    OpenSubgroup Aˣ where
  carrier := {u : Aˣ | (u : A) - 1 ∈ P.idealImage n}
  mul_mem' {u v} hu hv := by
    change (u : A) * (v : A) - 1 ∈ P.idealImage n
    have h : (u : A) * (v : A) - 1 =
        ((u : A) - 1) + ((v : A) - 1) + ((u : A) - 1) * ((v : A) - 1) := by ring
    rw [h]
    refine (P.idealImage n).add_mem ((P.idealImage n).add_mem hu hv) ?_
    exact P.idealImage_anti (Nat.le_add_right n n) (P.mul_mem_idealImage_add hu hv)
  one_mem' := by
    change (1 : A) - 1 ∈ P.idealImage n
    rw [sub_self]
    exact (P.idealImage n).zero_mem
  inv_mem' {u} hu := by
    change (↑u⁻¹ : A) - 1 ∈ P.idealImage n
    set a : A := (u : A) - 1
    have haNil : IsTopologicallyNilpotent a := P.isTopologicallyNilpotent_of_mem_idealImage hn hu
    have hu_eq : (u : A) = 1 - (-a) := by simp [a]
    have hinv_a : (↑u⁻¹ : A) = ∑' m : ℕ, (-a) ^ m := by
      rw [← Ring.inverse_unit u, hu_eq, ringInverse_one_sub haNil.neg]
    have hsum : (∑' m : ℕ, (-a) ^ m) = 1 + ∑' k : ℕ, (-a) ^ (k + 1) :=
      tsum_pow_eq_one_add_tsum_pow_succ haNil.neg
    have hsub : (↑u⁻¹ : A) - 1 = ∑' k : ℕ, (-a) ^ (k + 1) := by
      rw [hinv_a, hsum, add_sub_cancel_left]
    rw [hsub]
    have hneg_mem : -a ∈ P.idealImage n := (P.idealImage n).neg_mem hu
    have hneg_A₀ : -a ∈ P.ringOfDefinition := P.idealImage_le_ringOfDefinition n hneg_mem
    have hterm : ∀ k : ℕ, (-a) ^ (k + 1) ∈ P.idealImage n := fun k ↦ by
      rw [pow_succ]
      exact P.mul_mem_idealImage (P.ringOfDefinition.pow_mem hneg_A₀ k) hneg_mem
    exact tsum_mem (s := P.idealImage n)
      (AddSubgroup.isClosed_of_isOpen _ (P.isOpen_idealImage n)) hterm
  isOpen' := (P.isOpen_idealImage n).preimage (Units.continuous_val.sub continuous_const)

/-- A unit `u : Aˣ` belongs to `PairOfDefinition.principalUnitsSubgroup P n hn` if and only if
`(u : A) - 1 ∈ P.idealImage n`. -/
@[simp, grind =]
theorem PairOfDefinition.mem_principalUnitsSubgroup (P : PairOfDefinition A) (n : ℕ) (hn : n ≠ 0)
    {u : Aˣ} :
    u ∈ PairOfDefinition.principalUnitsSubgroup P n hn ↔ (u : A) - 1 ∈ P.idealImage n :=
  Iff.rfl

/-- Unfolding lemma for `Huber.PairOfDefinition.principalUnitsSubgroup`. -/
theorem PairOfDefinition.principalUnitsSubgroup_def (P : PairOfDefinition A) (n : ℕ)
    (hn : n ≠ 0) :
    (PairOfDefinition.principalUnitsSubgroup P n hn : Subgroup Aˣ) =
      { carrier := {u : Aˣ | (u : A) - 1 ∈ P.idealImage n}
        mul_mem' := fun hu hv ↦
          (PairOfDefinition.mem_principalUnitsSubgroup P n hn).mp
            ((PairOfDefinition.principalUnitsSubgroup P n hn).mul_mem
              ((PairOfDefinition.mem_principalUnitsSubgroup P n hn).mpr hu)
              ((PairOfDefinition.mem_principalUnitsSubgroup P n hn).mpr hv))
        one_mem' :=
          (PairOfDefinition.mem_principalUnitsSubgroup P n hn).mp
            (PairOfDefinition.principalUnitsSubgroup P n hn).one_mem
        inv_mem' := fun hu ↦
          (PairOfDefinition.mem_principalUnitsSubgroup P n hn).mp
            ((PairOfDefinition.principalUnitsSubgroup P n hn).inv_mem
              ((PairOfDefinition.mem_principalUnitsSubgroup P n hn).mpr hu)) } := by
  rfl

/-- The underlying set of `PairOfDefinition.principalUnitsSubgroup P n hn` consists of all units
congruent to `1` modulo `P.idealImage n`. -/
@[simp, norm_cast]
theorem PairOfDefinition.coe_principalUnitsSubgroup (P : PairOfDefinition A) (n : ℕ)
    (hn : n ≠ 0) :
    (PairOfDefinition.principalUnitsSubgroup P n hn : Set Aˣ) =
      {u : Aˣ | (u : A) - 1 ∈ P.idealImage n} := by
  rfl

/-- Every open congruence subgroup `PairOfDefinition.principalUnitsSubgroup P n hn` (`n ≠ 0`) is
contained in the subgroup of principal units `principalUnits A`. -/
theorem PairOfDefinition.principalUnitsSubgroup_le_principalUnits (P : PairOfDefinition A)
    {n : ℕ} (hn : n ≠ 0) :
    PairOfDefinition.principalUnitsSubgroup P n hn ≤ principalUnits A :=
  fun _ hu ↦ P.isTopologicallyNilpotent_of_mem_idealImage hn hu

/-- **The unit group `Aˣ` of a complete Hausdorff Huber ring is a nonarchimedean topological
group**: the open subgroups `{u : Aˣ | (u : A) - 1 ∈ P.idealImage (n + 1)}` form a neighbourhood
basis of `1 ∈ Aˣ`. -/
scoped instance instNonarchimedeanGroupUnits : NonarchimedeanGroup Aˣ where
  is_nonarchimedean U hU := by
    rw [nhds_units_eq_comap, Filter.mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    have hV₀ : (fun a : A ↦ 1 + a) ⁻¹' V ∈ 𝓝 (0 : A) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hV)
    obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
    obtain ⟨n, -, hn⟩ := P.hasBasis_nhds_zero.mem_iff.mp hV₀
    refine ⟨PairOfDefinition.principalUnitsSubgroup P (n + 1) (Nat.succ_ne_zero n),
      fun u hu ↦ hVU ?_⟩
    have hu' : (u : A) - 1 ∈ P.idealImage n :=
      P.idealImage_anti (Nat.le_succ n) hu
    have h1 : 1 + ((u : A) - 1) ∈ V := hn hu'
    simpa using h1

/-- The unit `1 + a : Aˣ` associated to a topologically nilpotent element `a` of a complete
Hausdorff Huber ring `A`. -/
noncomputable def unitOneAddOfIsTopologicallyNilpotent {a : A}
    (ha : IsTopologicallyNilpotent a) : Aˣ where
  val := 1 + a
  inv := ∑' n : ℕ, (-a) ^ n
  val_inv := by
    rw [← sub_neg_eq_add]
    exact ha.neg.summable_pow.one_sub_mul_tsum_pow
  inv_val := by
    rw [← sub_neg_eq_add]
    exact ha.neg.summable_pow.tsum_pow_mul_one_sub

/-- Unfolding lemma for `Huber.unitOneAddOfIsTopologicallyNilpotent`. -/
theorem unitOneAddOfIsTopologicallyNilpotent_def {a : A} (ha : IsTopologicallyNilpotent a) :
    unitOneAddOfIsTopologicallyNilpotent ha =
      ⟨1 + a, ∑' n : ℕ, (-a) ^ n,
        by rw [← sub_neg_eq_add]; exact ha.neg.summable_pow.one_sub_mul_tsum_pow,
        by rw [← sub_neg_eq_add]; exact ha.neg.summable_pow.tsum_pow_mul_one_sub⟩ := by
  rfl

/-- The underlying ring element of `unitOneAddOfIsTopologicallyNilpotent ha` is `1 + a`. -/
@[simp, grind =]
theorem coe_unitOneAddOfIsTopologicallyNilpotent {a : A} (ha : IsTopologicallyNilpotent a) :
    (unitOneAddOfIsTopologicallyNilpotent ha : A) = 1 + a := by
  rfl

/-- The inverse of `unitOneAddOfIsTopologicallyNilpotent ha` in `A` is the alternating geometric
series `∑' n : ℕ, (-a) ^ n`. -/
@[simp, grind =]
theorem coe_inv_unitOneAddOfIsTopologicallyNilpotent {a : A} (ha : IsTopologicallyNilpotent a) :
    (↑(unitOneAddOfIsTopologicallyNilpotent ha)⁻¹ : A) = ∑' n : ℕ, (-a) ^ n := by
  rfl

/-- The unit `unitOneAddOfIsTopologicallyNilpotent ha` belongs to `principalUnits A`. -/
theorem unitOneAddOfIsTopologicallyNilpotent_mem_principalUnits {a : A}
    (ha : IsTopologicallyNilpotent a) :
    unitOneAddOfIsTopologicallyNilpotent ha ∈ principalUnits A := by
  simpa [mem_principalUnits] using ha

variable (A) in
/-- **Homeomorphism `{a : A | IsTopologicallyNilpotent a} ≃ₜ principalUnits A`** sending a
topologically nilpotent element `a` to the principal unit `1 + a`, with inverse `u ↦ u - 1`. -/
noncomputable def topologicallyNilpotentHomeomorphPrincipalUnits :
    {a : A | IsTopologicallyNilpotent a} ≃ₜ principalUnits A where
  toFun a := ⟨unitOneAddOfIsTopologicallyNilpotent a.2,
    unitOneAddOfIsTopologicallyNilpotent_mem_principalUnits a.2⟩
  invFun u := ⟨((u : Aˣ) : A) - 1, u.2⟩
  left_inv a := by
    ext
    simp
  right_inv u := by
    ext
    simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_into_units_iff]
    exact continuous_const.add continuous_subtype_val
  continuous_invFun :=
    ((Units.continuous_val.comp continuous_subtype_val).sub continuous_const).subtype_mk _

variable (A) in
/-- Unfolding lemma for `Huber.topologicallyNilpotentHomeomorphPrincipalUnits`. -/
theorem topologicallyNilpotentHomeomorphPrincipalUnits_def :
    (topologicallyNilpotentHomeomorphPrincipalUnits A).toEquiv =
      { toFun := fun a ↦ ⟨unitOneAddOfIsTopologicallyNilpotent a.2,
          unitOneAddOfIsTopologicallyNilpotent_mem_principalUnits a.2⟩
        invFun := fun u ↦ ⟨((u : Aˣ) : A) - 1, mem_principalUnits.mp u.2⟩
        left_inv := fun a ↦ by ext; simp
        right_inv := fun u ↦ by ext; simp } := by
  rfl

/-- As an element of `Aˣ`, `topologicallyNilpotentHomeomorphPrincipalUnits A a` equals
`unitOneAddOfIsTopologicallyNilpotent a.2`. -/
@[simp, grind =]
theorem topologicallyNilpotentHomeomorphPrincipalUnits_apply
    (a : {a : A | IsTopologicallyNilpotent a}) :
    (topologicallyNilpotentHomeomorphPrincipalUnits A a : Aˣ) =
      unitOneAddOfIsTopologicallyNilpotent a.2 := by
  rfl

/-- As an element of `A`, `topologicallyNilpotentHomeomorphPrincipalUnits A a` equals `1 + a`. -/
theorem coe_topologicallyNilpotentHomeomorphPrincipalUnits_apply
    (a : {a : A | IsTopologicallyNilpotent a}) :
    (((topologicallyNilpotentHomeomorphPrincipalUnits A a : principalUnits A) : Aˣ) : A) =
      1 + (a : A) := by
  rfl

/-- The inverse of `topologicallyNilpotentHomeomorphPrincipalUnits A` sends a principal unit `u`
to `(u : A) - 1`. -/
@[simp, grind =]
theorem topologicallyNilpotentHomeomorphPrincipalUnits_symm_apply
    (u : principalUnits A) :
    (topologicallyNilpotentHomeomorphPrincipalUnits A).symm u =
      (⟨((u : Aˣ) : A) - 1, mem_principalUnits.mp u.2⟩ :
        {a : A | IsTopologicallyNilpotent a}) := by
  rfl

/-- As an element of `A`, `(topologicallyNilpotentHomeomorphPrincipalUnits A).symm u` equals
`(u : A) - 1`. -/
theorem coe_topologicallyNilpotentHomeomorphPrincipalUnits_symm_apply
    (u : principalUnits A) :
    (((topologicallyNilpotentHomeomorphPrincipalUnits A).symm u :
      {a : A | IsTopologicallyNilpotent a}) : A) = ((u : Aˣ) : A) - 1 := by
  rfl

end PrincipalUnits

/-! ### Jacobson radical and closures of proper ideals -/

section JacobsonAndProperIdeals

variable {A : Type*} [CommRing A] [UniformSpace A] [T0Space A] [CompleteSpace A]
  [IsTopologicalRing A] [IsUniformAddGroup A]

/-- In a complete Hausdorff nonarchimedean topological ring `A`, every ideal whose elements are all
topologically nilpotent is contained in the Jacobson radical `Ring.jacobson A`. -/
theorem le_jacobson_of_forall_isTopologicallyNilpotent [NonarchimedeanAddGroup A] {I : Ideal A}
    (hI : ∀ x ∈ I, IsTopologicallyNilpotent x) : I ≤ Ring.jacobson A := by
  intro x hx
  rw [Ring.mem_jacobson_iff]
  intro y
  rw [add_comm]
  exact (hI (x * y) (I.mul_mem_right y hx)).isUnit_one_add

/-- If the topology of a complete Hausdorff ring `A` is `I`-adic for an ideal `I : Ideal A`, then
`I.radical ≤ Ring.jacobson A`. -/
theorem radical_le_jacobson_of_isAdic {I : Ideal A} (hI : IsAdic I) :
    I.radical ≤ Ring.jacobson A := by
  have : NonarchimedeanRing A := hI ▸ I.nonarchimedean
  exact le_jacobson_of_forall_isTopologicallyNilpotent fun x hx ↦
    hI.isTopologicallyNilpotent_iff_mem_radical.mpr hx

variable [IsHuberRing A]

/-- Over a complete Hausdorff Huber ring `A`, the topological closure of any proper ideal `J ≠ ⊤`
remains a proper ideal `J.closure ≠ ⊤`. -/
theorem closure_ne_top_of_ne_top {J : Ideal A} (hJ : J ≠ ⊤) : J.closure ≠ ⊤ :=
  Ideal.closure_ne_top_of_isOpen_isUnit isOpen_setOf_isUnit hJ

/-- Over a complete Hausdorff Huber ring `A`, the closure of an ideal `J` is the unit ideal if and
only if `J` is already the unit ideal. -/
@[scoped simp, scoped grind =]
theorem closure_eq_top_iff {J : Ideal A} : J.closure = ⊤ ↔ J = ⊤ := by
  refine ⟨fun h ↦ by_contra fun hJ ↦ closure_ne_top_of_ne_top hJ h, ?_⟩
  rintro rfl
  exact top_unique fun _ hx ↦ subset_closure hx

/-- **The Jacobson radical of a complete Hausdorff Huber ring is closed**: `Ring.jacobson A` is the
intersection of all maximal ideals of `A`, each of which is closed by
`TauCeti.Huber.isClosed_of_isMaximal`. -/
theorem isClosed_jacobson : IsClosed (Ring.jacobson A : Set A) := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.coe_sInf]
  refine isClosed_biInter fun (𝔪 : Ideal A) h𝔪 ↦ ?_
  have : Ideal.IsMaximal 𝔪 := h𝔪
  exact isClosed_of_isMaximal 𝔪

/-- Over a complete Hausdorff Huber ring `A`, the ideal closure `(Ring.jacobson A).closure` equals
`Ring.jacobson A`. -/
theorem jacobson_closure_eq : (Ring.jacobson A).closure = Ring.jacobson A :=
  Ideal.closure_eq_of_isClosed _ isClosed_jacobson

end JacobsonAndProperIdeals

/-! ### Openness and topological embedding of general linear groups -/

section GeneralLinearGroup

variable {A : Type*} [CommRing A] [UniformSpace A] [T0Space A] [CompleteSpace A]
  [IsTopologicalRing A] [IsUniformAddGroup A] [IsHuberRing A]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **The set of invertible `n × n` matrices over a complete Hausdorff Huber ring `A` is open** in
`Matrix n n A` for the entrywise product topology. -/
theorem isOpen_setOf_isUnit_matrix : IsOpen {M : Matrix n n A | IsUnit M} := by
  have heq : {M : Matrix n n A | IsUnit M} =
      Matrix.det ⁻¹' {a : A | IsUnit a} := by
    ext M
    exact Matrix.isUnit_iff_isUnit_det M
  rw [heq]
  exact isOpen_setOf_isUnit.preimage continuous_id.matrix_det

/-- Matrix inversion `Inv.inv` (`M ↦ (det M)⁻¹ • adjugate M`) is continuous at every invertible
matrix `M : Matrix n n A` over a complete Hausdorff Huber ring `A`. -/
theorem continuousAt_inv_matrix_of_isUnit {M : Matrix n n A} (hM : IsUnit M) :
    ContinuousAt Inv.inv M :=
  continuousAt_matrix_inv M (continuousAt_ringInverse_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det M).mp hM))

/-- **Matrix inversion `Inv.inv` is continuous on the open set of invertible `n × n` matrices**
over a complete Hausdorff Huber ring `A`. -/
theorem continuousOn_inv_matrix_isUnit :
    ContinuousOn Inv.inv {M : Matrix n n A | IsUnit M} :=
  fun _ hM ↦ (continuousAt_inv_matrix_of_isUnit hM).continuousWithinAt

/-- Matrix inversion `Ring.inverse` is continuous at every invertible matrix `M : Matrix n n A`
over a complete Hausdorff Huber ring `A`. -/
theorem continuousAt_ringInverse_matrix_of_isUnit {M : Matrix n n A} (hM : IsUnit M) :
    ContinuousAt Ring.inverse M := by
  have heq : (Ring.inverse : Matrix n n A → Matrix n n A) = Inv.inv :=
    funext fun N ↦ (Matrix.nonsing_inv_eq_ringInverse N).symm
  rw [heq]
  exact continuousAt_inv_matrix_of_isUnit hM

/-- **Matrix inversion `Ring.inverse` is continuous on the open set of invertible `n × n` matrices**
over a complete Hausdorff Huber ring `A`. -/
theorem continuousOn_ringInverse_matrix_isUnit :
    ContinuousOn Ring.inverse {M : Matrix n n A | IsUnit M} :=
  fun _ hM ↦ (continuousAt_ringInverse_matrix_of_isUnit hM).continuousWithinAt

/-- Over a complete Hausdorff Huber ring `A`, the inclusion
`Units.val : Matrix.GeneralLinearGroup n A → Matrix n n A` is a topological embedding. -/
theorem isEmbedding_generalLinearGroup_val :
    Topology.IsEmbedding (Units.val : Matrix.GeneralLinearGroup n A → Matrix n n A) :=
  Units.isEmbedding_val_mk' continuousOn_ringInverse_matrix_isUnit Ring.inverse_unit

/-- Over a complete Hausdorff Huber ring `A`, the inclusion
`Units.val : Matrix.GeneralLinearGroup n A → Matrix n n A` is topologically inducing. -/
theorem isInducing_generalLinearGroup_val :
    Topology.IsInducing (Units.val : Matrix.GeneralLinearGroup n A → Matrix n n A) :=
  isEmbedding_generalLinearGroup_val.isInducing

/-- **Open topological embedding of the general linear group over a complete Hausdorff Huber ring**:
the inclusion `Units.val : Matrix.GeneralLinearGroup n A → Matrix n n A` is an open topological
embedding. -/
theorem isOpenEmbedding_generalLinearGroup_val :
    Topology.IsOpenEmbedding (Units.val : Matrix.GeneralLinearGroup n A → Matrix n n A) :=
  ⟨isEmbedding_generalLinearGroup_val, isOpen_setOf_isUnit_matrix⟩

/-- The `n × n` matrix ring over a complete Hausdorff Huber ring `A` has open topological units
(`IsOpenUnits (Matrix n n A)`). -/
scoped instance (priority := 900) instIsOpenUnitsMatrix : IsOpenUnits (Matrix n n A) :=
  ⟨isOpenEmbedding_generalLinearGroup_val⟩

end GeneralLinearGroup

/-! ### `p`-adic specialization and non-vacuity witnesses -/

section Witnesses

/-- Over the `p`-adic integers `ℤ_[p]`, a unit `u : ℤ_[p]ˣ` belongs to `principalUnits ℤ_[p]` if
and only if `p` divides `(u : ℤ_[p]) - 1`. -/
theorem PadicInt.mem_principalUnits_iff {p : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ} :
    u ∈ principalUnits ℤ_[p] ↔ (p : ℤ_[p]) ∣ ((u : ℤ_[p]) - 1) := by
  rw [mem_principalUnits, TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd]

/-- Non-discrete `p`-adic witness for `principalUnits ℤ_[3]` over the non-Tate complete Hausdorff
Huber ring `ℤ_[3]`: there exists a nontrivial principal unit `u ∈ principalUnits ℤ_[3]` with
`(u : ℤ_[3]) = 1 + 3` and `u ≠ 1`, whereas `(-1 : ℤ_[3]ˣ) ∉ principalUnits ℤ_[3]`. -/
theorem exists_mem_ne_one_and_notMem_principalUnits_padicInt_three :
    (∃ u : ℤ_[3]ˣ, (u : ℤ_[3]) = 1 + 3 ∧ u ∈ principalUnits ℤ_[3] ∧ u ≠ 1) ∧
      (-1 : ℤ_[3]ˣ) ∉ principalUnits ℤ_[3] := by
  have h3 : IsTopologicallyNilpotent (3 : ℤ_[3]) :=
    TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr (dvd_refl _)
  refine ⟨⟨unitOneAddOfIsTopologicallyNilpotent h3, rfl,
    unitOneAddOfIsTopologicallyNilpotent_mem_principalUnits h3, ?_⟩, ?_⟩
  · intro hu
    have hval : ((unitOneAddOfIsTopologicallyNilpotent h3 : ℤ_[3]ˣ) : ℤ_[3]) = 1 :=
      congrArg Units.val hu
    rw [coe_unitOneAddOfIsTopologicallyNilpotent] at hval
    have hzero : (3 : ℤ_[3]) = 0 := add_left_cancel (hval.trans (add_zero 1).symm)
    exact (Nat.cast_ne_zero.mpr (by decide : 3 ≠ 0)) hzero
  · rw [PadicInt.mem_principalUnits_iff, Units.val_neg, Units.val_one]
    intro hdvd
    have hdvd1 : (3 : ℤ_[3]) ∣ 1 := by
      have heq : (1 : ℤ_[3]) = 3 + (-1 - 1) := by ring
      rw [heq]
      exact dvd_add (dvd_refl _) hdvd
    have hmem : (1 : ℤ_[3]) ∈ IsLocalRing.maximalIdeal ℤ_[3] := by
      rw [_root_.PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.mem_span_singleton.mpr hdvd1
    exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[3]).ne_top
      ((Ideal.eq_top_iff_one _).mpr hmem)

/-- Positive and negative witnesses for `principalUnits ℤ`: over the discrete complete Hausdorff
Huber ring `ℤ`, `1 ∈ principalUnits ℤ` whereas `-1 ∉ principalUnits ℤ` because `(-1 : ℤ) - 1 = -2`
has powers `(-2) ^ n ≠ 0` that do not converge to `0` in the discrete topology. -/
theorem exists_mem_and_exists_notMem_principalUnits_int :
    (∃ u : ℤˣ, u ∈ principalUnits ℤ) ∧ (∃ v : ℤˣ, v ∉ principalUnits ℤ) := by
  refine ⟨⟨1, (principalUnits ℤ).one_mem⟩, ⟨-1, ?_⟩⟩
  rw [mem_principalUnits]
  intro hnil
  have h0 : ({(0 : ℤ)} : Set ℤ) ∈ 𝓝 (0 : ℤ) := (isOpen_discrete _).mem_nhds rfl
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hnil.eventually_mem h0)
  have hpow : (((-1 : ℤˣ) : ℤ) - 1) ^ (N + 1) = 0 := hN (N + 1) (Nat.le_succ N)
  have hne : (((-1 : ℤˣ) : ℤ) - 1) ≠ 0 := by decide
  exact pow_ne_zero (N + 1) hne hpow

/-- Non-vacuity witness for invertible `2 × 2` integer matrices in
`Matrix.GeneralLinearGroup (Fin 2) ℤ`: there exists an invertible shear matrix `M ≠ 1` in the open
unit locus of `Matrix (Fin 2) (Fin 2) ℤ` together with a non-invertible matrix outside it. -/
theorem exists_isUnit_and_not_isUnit_matrix_fin_two_int :
    (∃ M : Matrix (Fin 2) (Fin 2) ℤ, IsUnit M ∧ M ≠ 1) ∧
      (∃ N : Matrix (Fin 2) (Fin 2) ℤ, ¬ IsUnit N) := by
  refine ⟨⟨Matrix.of (fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 then 1 else 0), ?_, ?_⟩,
    ⟨0, ?_⟩⟩
  · rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (Matrix.of (fun i j : Fin 2 ↦
        if i = j then (1 : ℤ) else if i = 0 then 1 else 0)).det = 1 := by
      decide
    rw [hdet]
    exact isUnit_one
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    revert h01
    decide
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_zero]
    exact not_isUnit_zero

end Witnesses

end Huber

section CompatShims

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Huber.principalUnits`. -/
nonrec abbrev TauCeti.Huber.principalUnits (A : Type*) [CommRing A] [UniformSpace A] [T0Space A]
    [CompleteSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [TauCeti.Huber.IsHuberRing A] : OpenSubgroup Aˣ :=
  Huber.principalUnits A

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Huber.mem_principalUnits`. -/
nonrec theorem TauCeti.Huber.mem_principalUnits {A : Type*} [CommRing A] [UniformSpace A]
    [T0Space A] [CompleteSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [TauCeti.Huber.IsHuberRing A] {u : Aˣ} :
    u ∈ TauCeti.Huber.principalUnits A ↔ IsTopologicallyNilpotent ((u : A) - 1) :=
  Huber.mem_principalUnits

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Huber.coe_principalUnits`. -/
nonrec theorem TauCeti.Huber.coe_principalUnits {A : Type*} [CommRing A] [UniformSpace A]
    [T0Space A] [CompleteSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [TauCeti.Huber.IsHuberRing A] :
    (TauCeti.Huber.principalUnits A : Set Aˣ) =
      {u : Aˣ | IsTopologicallyNilpotent ((u : A) - 1)} :=
  Huber.coe_principalUnits

end CompatShims

end
