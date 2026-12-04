module

public import PaperLib.Combinatorics.Enumerative.Homomesy
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Order.Basic
import TauCeti.GroupTheory.Perm.Basic

/-!
# Finite Permutation Orbits and Homomesy Bridge

This module develops the finite orbit decomposition of a permutation `φ : Equiv.Perm X` on a
finite type `X` (`Equiv.Perm.orbitFinset`, `Equiv.Perm.orbits`), minimal-period evaluation
formulas, conjugation equivariance, and bridge lemmas connecting `Equiv.Perm.orbitFinset` /
`Equiv.Perm.orbits` to the canonical Propp--Roby homomesy predicates
`Combinatorics.IsGroupHomomesicWith` and `Combinatorics.IsPermHomomesic` from
`PaperLib.Combinatorics.Enumerative.Homomesy`.

## Main declarations

- **Permutation orbits (`Equiv.Perm`)**: `Equiv.Perm.orbitFinset`, `Equiv.Perm.orbits`,
  `Equiv.Perm.mem_orbitFinset`, `Equiv.Perm.orbitFinset_eq_iff`,
  `Equiv.Perm.orbits_pairwiseDisjoint`, `Equiv.Perm.biUnion_orbits`,
  `Equiv.Perm.sum_card_orbits`, `Equiv.Perm.sum_orbits_sum`,
  `Equiv.Perm.orbitFinset_eq_combinatorics_orbitFinset`.
- **Minimal-period orbit formulas (`Equiv.Perm`)**: `Equiv.Perm.iterate_eq_pow_apply`,
  `Equiv.Perm.orbitFinset_eq_image_range`, `Equiv.Perm.card_orbitFinset_eq_of_minimal_period`,
  `Equiv.Perm.sum_orbitFinset_eq_sum_range`.
- **Conjugation equivariance (`Equiv.Perm`)**: `Equiv.Perm.orbitFinset_conj`,
  `Equiv.Perm.card_orbitFinset_conj`, `Equiv.Perm.orbits_conj`,
  `Equiv.Perm.card_orbits_filter_card_conj`.
- **Finite-permutation homomesy bridge (`Combinatorics`)**:
  `Combinatorics.orbitAvg_zpowers_eq`,
  `Combinatorics.isGroupHomomesicWith_zpowers_iff_orbitFinset`,
  `Combinatorics.isGroupHomomesicWith_zpowers_iff_sum_eq`,
  `Combinatorics.isGroupHomomesicWith_zpowers_zero_iff`,
  `Combinatorics.isGroupHomomesicWith_zpowers_zero_iff_orbits`,
  `Combinatorics.isGroupHomomesicWith_zpowers_sum_univ_eq`,
  `Combinatorics.not_isPermHomomesic_of_orbit_sum_zero_and_sum_ne_zero`,
  `Combinatorics.isGroupHomomesicWith_zpowers_coboundary`,
  `Combinatorics.isPermHomomesic_coboundary`,
  `Combinatorics.isGroupHomomesicWith_zpowers_inv_iff`,
  `Combinatorics.isPermHomomesic_inv_iff`.

## References

- J. Propp and T. Roby, *Homomesy in products of two chains*, Electronic Journal of Combinatorics
  22(3) (2015), Paper #P3.4.
-/

@[expose] public section

/-! ### Part 1: Finite Permutation Orbits -/

namespace Equiv.Perm

section IterateBridge

variable {X : Type*}

/-- Iterated application of a permutation equals the action of its natural power. -/
theorem iterate_eq_pow_apply (φ : Equiv.Perm X) (k : ℕ) (x : X) :
    φ^[k] x = (φ ^ k) x :=
  congrFun (Equiv.Perm.iterate_eq_pow φ k) x

end IterateBridge

section Orbits

variable {X : Type*} [Fintype X]

/-- The orbit of `x` under a permutation `φ` on a finite type `X`, represented as the finset of
all elements lying in the same cycle of `φ` as `x`. -/
noncomputable def orbitFinset (φ : Equiv.Perm X) (x : X) : Finset X := by
  classical exact Finset.univ.filter (φ.SameCycle x)

/-- Definitional characterization of `Equiv.Perm.orbitFinset`. -/
theorem orbitFinset_def (φ : Equiv.Perm X) (x : X) [DecidablePred (φ.SameCycle x)] :
    φ.orbitFinset x = Finset.univ.filter (φ.SameCycle x) := by
  ext y
  classical
  simp [orbitFinset]

/-- The finset of all orbits of a permutation `φ` on a finite type `X`. -/
noncomputable def orbits (φ : Equiv.Perm X) : Finset (Finset X) := by
  classical exact Finset.univ.image φ.orbitFinset

/-- Definitional characterization of `Equiv.Perm.orbits`. -/
theorem orbits_def (φ : Equiv.Perm X) [DecidableEq (Finset X)] :
    φ.orbits = Finset.univ.image φ.orbitFinset := by
  ext O
  classical
  simp [orbits]

/-- An element `y` belongs to `φ.orbitFinset x` if and only if `φ.SameCycle x y`. -/
@[simp, grind =]
theorem mem_orbitFinset {φ : Equiv.Perm X} {x y : X} :
    y ∈ φ.orbitFinset x ↔ φ.SameCycle x y := by
  classical
  simp [orbitFinset]

/-- Every element belongs to its own orbit under `φ`. -/
theorem self_mem_orbitFinset (φ : Equiv.Perm X) (x : X) :
    x ∈ φ.orbitFinset x :=
  mem_orbitFinset.mpr (SameCycle.refl φ x)

/-- Every permutation orbit is nonempty. -/
@[simp]
theorem orbitFinset_nonempty (φ : Equiv.Perm X) (x : X) :
    (φ.orbitFinset x).Nonempty :=
  ⟨x, φ.self_mem_orbitFinset x⟩

/-- Every permutation orbit has strictly positive cardinality. -/
theorem orbitFinset_card_pos (φ : Equiv.Perm X) (x : X) :
    0 < (φ.orbitFinset x).card :=
  Finset.card_pos.mpr (φ.orbitFinset_nonempty x)

/-- Two points generate the same orbit under `φ` if and only if they lie in the same cycle. -/
theorem orbitFinset_eq_iff {φ : Equiv.Perm X} {x y : X} :
    φ.orbitFinset x = φ.orbitFinset y ↔ φ.SameCycle x y := by
  refine ⟨fun h ↦ mem_orbitFinset.mp (h ▸ φ.self_mem_orbitFinset y), fun h ↦ ?_⟩
  ext z
  simp only [mem_orbitFinset]
  exact ⟨h.symm.trans, h.trans⟩

/-- Applying `φ` does not change the orbit of `x`. -/
@[simp]
theorem orbitFinset_apply (φ : Equiv.Perm X) (x : X) :
    φ.orbitFinset (φ x) = φ.orbitFinset x :=
  orbitFinset_eq_iff.mpr (SameCycle.apply_left (SameCycle.refl φ x))

/-- Applying any natural power `φ ^ n` does not change the orbit of `x`. -/
@[simp]
theorem orbitFinset_pow (φ : Equiv.Perm X) (n : ℕ) (x : X) :
    φ.orbitFinset ((φ ^ n) x) = φ.orbitFinset x :=
  orbitFinset_eq_iff.mpr (SameCycle.pow_left (SameCycle.refl φ x))

/-- Applying any integer power `φ ^ n` does not change the orbit of `x`. -/
@[simp]
theorem orbitFinset_zpow (φ : Equiv.Perm X) (n : ℤ) (x : X) :
    φ.orbitFinset ((φ ^ n) x) = φ.orbitFinset x :=
  orbitFinset_eq_iff.mpr (SameCycle.zpow_left (SameCycle.refl φ x))

/-- Every orbit of the identity permutation is a singleton. -/
@[simp]
theorem orbitFinset_one (x : X) :
    (1 : Equiv.Perm X).orbitFinset x = {x} := by
  ext y
  simp [eq_comm]

/-- A permutation and its inverse have the same point orbits. -/
@[simp]
theorem orbitFinset_inv (φ : Equiv.Perm X) (x : X) :
    φ⁻¹.orbitFinset x = φ.orbitFinset x := by
  ext y
  simp

/-- Points in distinct cycles have disjoint orbits. -/
theorem disjoint_orbitFinset_of_not_sameCycle {φ : Equiv.Perm X} {x y : X}
    (h : ¬ φ.SameCycle x y) :
    _root_.Disjoint (φ.orbitFinset x) (φ.orbitFinset y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  exact h ((mem_orbitFinset.mp hzx).trans (mem_orbitFinset.mp hzy).symm)

/-- Membership in `φ.orbits` is equivalent to being `φ.orbitFinset x` for some `x`. -/
@[simp, grind =]
theorem mem_orbits {φ : Equiv.Perm X} {O : Finset X} :
    O ∈ φ.orbits ↔ ∃ x : X, φ.orbitFinset x = O := by
  classical
  simp [orbits]

/-- The orbit of any element `x` belongs to `φ.orbits`. -/
theorem orbitFinset_mem_orbits (φ : Equiv.Perm X) (x : X) :
    φ.orbitFinset x ∈ φ.orbits :=
  mem_orbits.mpr ⟨x, rfl⟩

/-- A permutation and its inverse have the same set of orbits. -/
@[simp]
theorem orbits_inv (φ : Equiv.Perm X) :
    φ⁻¹.orbits = φ.orbits := by
  ext O
  simp

/-- Distinct orbits in `φ.orbits` are pairwise disjoint. -/
theorem orbits_pairwiseDisjoint (φ : Equiv.Perm X) :
    (φ.orbits : Set (Finset X)).PairwiseDisjoint id := by
  intro O₁ hO₁ O₂ hO₂ hne
  obtain ⟨x, rfl⟩ := mem_orbits.mp hO₁
  obtain ⟨y, rfl⟩ := mem_orbits.mp hO₂
  exact disjoint_orbitFinset_of_not_sameCycle (mt orbitFinset_eq_iff.mpr hne)

/-- The orbits of `φ` partition `Finset.univ`. -/
@[simp]
theorem biUnion_orbits [DecidableEq X] (φ : Equiv.Perm X) :
    φ.orbits.biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨φ.orbitFinset x, φ.orbitFinset_mem_orbits x, φ.self_mem_orbitFinset x⟩

/-- The orbit cardinalities of `φ` sum to `Fintype.card X`. -/
@[simp]
theorem sum_card_orbits (φ : Equiv.Perm X) :
    ∑ O ∈ φ.orbits, O.card = Fintype.card X := by
  classical
  have h := Finset.card_biUnion (s := φ.orbits) (t := id) φ.orbits_pairwiseDisjoint
  rw [φ.biUnion_orbits, Finset.card_univ] at h
  exact h.symm

/-- Summing a function over `X` equals summing its orbit sums over `φ.orbits`. -/
theorem sum_orbits_sum {M : Type*} [AddCommMonoid M] (φ : Equiv.Perm X) (f : X → M) :
    ∑ O ∈ φ.orbits, ∑ x ∈ O, f x = ∑ x : X, f x := by
  classical
  have h := Finset.sum_biUnion (f := f) (t := id) φ.orbits_pairwiseDisjoint
  rw [φ.biUnion_orbits] at h
  exact h.symm

end Orbits

section MinimalPeriodHelpers

variable {X : Type*}

private lemma pow_mul_apply_eq_self {φ : Equiv.Perm X} {x : X} {m : ℕ}
    (hper : (φ ^ m) x = x) (q : ℕ) :
    (φ ^ (m * q)) x = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]

private lemma pow_mod_apply_eq {φ : Equiv.Perm X} {x : X} {m : ℕ}
    (hper : (φ ^ m) x = x) (n : ℕ) :
    (φ ^ (n % m)) x = (φ ^ n) x := by
  conv_rhs => rw [← Nat.div_add_mod n m, add_comm, pow_add, Equiv.Perm.mul_apply]
  rw [pow_mul_apply_eq_self hper]

private lemma injOn_pow_range_of_minimal_period {φ : Equiv.Perm X} {x : X} {m : ℕ}
    (hmin : ∀ k, 0 < k → k < m → (φ ^ k) x ≠ x) :
    Set.InjOn (fun k : ℕ ↦ (φ ^ k) x) (Finset.range m : Set ℕ) := by
  intro j hj k hk hEq
  dsimp only at hEq
  rw [Finset.mem_coe, Finset.mem_range] at hj hk
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · exfalso
    have hfix : (φ ^ (k - j)) x = x := by
      apply (φ ^ j).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hjk.le, ← hEq]
    exact hmin (k - j) (Nat.sub_pos_of_lt hjk) (lt_of_le_of_lt (Nat.sub_le k j) hk) hfix
  · rfl
  · exfalso
    have hfix : (φ ^ (j - k)) x = x := by
      apply (φ ^ k).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hkj.le, hEq]
    exact hmin (j - k) (Nat.sub_pos_of_lt hkj) (lt_of_le_of_lt (Nat.sub_le j k) hj) hfix

end MinimalPeriodHelpers

section MinimalPeriod

variable {X : Type*} [Fintype X]

/-- If `m > 0` is a period of `x` under `φ`, then `φ.orbitFinset x` is the image of
`Finset.range m` under `k ↦ (φ ^ k) x`. -/
theorem orbitFinset_eq_image_range [DecidableEq X] {φ : Equiv.Perm X} {x : X} {m : ℕ}
    (hm : 0 < m) (hper : (φ ^ m) x = x) :
    φ.orbitFinset x = (Finset.range m).image (fun k ↦ (φ ^ k) x) := by
  ext y
  rw [mem_orbitFinset, Finset.mem_image]
  constructor
  · intro hy
    obtain ⟨n, rfl⟩ := hy.exists_nat_pow_eq
    exact ⟨n % m, Finset.mem_range.mpr (Nat.mod_lt n hm), pow_mod_apply_eq hper n⟩
  · rintro ⟨k, _, rfl⟩
    exact (SameCycle.refl φ x).pow_right

/-- If `m > 0` is the minimal positive period of `x` under `φ`, then the orbit of `x` has
cardinality `m`. -/
theorem card_orbitFinset_eq_of_minimal_period {φ : Equiv.Perm X} {x : X} {m : ℕ}
    (hm : 0 < m) (hper : (φ ^ m) x = x) (hmin : ∀ k, 0 < k → k < m → (φ ^ k) x ≠ x) :
    (φ.orbitFinset x).card = m := by
  classical
  rw [orbitFinset_eq_image_range hm hper,
    Finset.card_image_of_injOn (injOn_pow_range_of_minimal_period hmin), Finset.card_range]

/-- If `m > 0` is the minimal positive period of `x` under `φ`, then summing any function `f` over
`φ.orbitFinset x` equals summing `f ((φ ^ k) x)` over `k ∈ Finset.range m`. -/
theorem sum_orbitFinset_eq_sum_range {M : Type*} [AddCommMonoid M] {φ : Equiv.Perm X}
    (f : X → M) {x : X} {m : ℕ} (hm : 0 < m) (hper : (φ ^ m) x = x)
    (hmin : ∀ k, 0 < k → k < m → (φ ^ k) x ≠ x) :
    ∑ y ∈ φ.orbitFinset x, f y = ∑ k ∈ Finset.range m, f ((φ ^ k) x) := by
  classical
  rw [orbitFinset_eq_image_range hm hper,
    Finset.sum_image (injOn_pow_range_of_minimal_period hmin)]

end MinimalPeriod

section Conjugation

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Conjugation by an equivalence `e : X ≃ Y` maps each point orbit to its image under `e`. -/
theorem orbitFinset_conj (e : X ≃ Y) (φ : Equiv.Perm X) (x : X) :
    (e.permCongr φ).orbitFinset (e x) = (φ.orbitFinset x).map e.toEmbedding := by
  ext y
  rw [mem_orbitFinset, Finset.mem_map, sameCycle_permCongr_iff, Equiv.symm_apply_apply]
  constructor
  · intro hy
    exact ⟨e.symm y, mem_orbitFinset.mpr hy, e.apply_symm_apply y⟩
  · rintro ⟨z, hz, rfl⟩
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using mem_orbitFinset.mp hz

/-- Conjugation preserves orbit cardinalities. -/
@[simp]
theorem card_orbitFinset_conj (e : X ≃ Y) (φ : Equiv.Perm X) (x : X) :
    ((e.permCongr φ).orbitFinset (e x)).card = (φ.orbitFinset x).card := by
  rw [orbitFinset_conj, Finset.card_map]

/-- Conjugation maps the orbit finset `φ.orbits` to its image under `O ↦ O.map e.toEmbedding`. -/
theorem orbits_conj [DecidableEq (Finset Y)] (e : X ≃ Y) (φ : Equiv.Perm X) :
    (e.permCongr φ).orbits = φ.orbits.image (fun O ↦ O.map e.toEmbedding) := by
  ext O
  simp only [mem_orbits, Finset.mem_image]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨φ.orbitFinset (e.symm y), ⟨e.symm y, rfl⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply] using (orbitFinset_conj e φ (e.symm y)).symm
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, orbitFinset_conj e φ x⟩

/-- Conjugation preserves the number of orbits of any given cardinality `k`. -/
theorem card_orbits_filter_card_conj (e : X ≃ Y) (φ : Equiv.Perm X) (k : ℕ) :
    ((e.permCongr φ).orbits.filter (fun O ↦ O.card = k)).card =
      (φ.orbits.filter (fun O ↦ O.card = k)).card := by
  classical
  rw [orbits_conj e φ, Finset.filter_image,
    Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
  congr 1
  ext O
  simp

/-- On a finite type `X`, `φ.orbitFinset x` coincides with
`Combinatorics.orbitFinset (Subgroup.zpowers φ) x hfin`. -/
theorem orbitFinset_eq_combinatorics_orbitFinset (φ : Equiv.Perm X) (x : X)
    (hfin : (MulAction.orbit (Subgroup.zpowers φ) x).Finite) :
    φ.orbitFinset x = Combinatorics.orbitFinset (Subgroup.zpowers φ) x hfin := by
  ext y
  rw [mem_orbitFinset, Combinatorics.mem_orbitFinset_iff, Combinatorics.mem_orbit_zpowers_iff]
  rfl

end Conjugation

end Equiv.Perm

/-! ### Part 2: Finite-Permutation Homomesy Bridge (`Combinatorics.Homomesy`) -/

namespace Combinatorics

section Bridge

/-- `Combinatorics.orbitAvg` for the cyclic subgroup `Subgroup.zpowers φ` on a finite type `X`
evaluates via `φ.orbitFinset x`. -/
theorem orbitAvg_zpowers_eq (𝕜 : Type*) [Field 𝕜] {X V : Type*} [Fintype X]
    [AddCommMonoid V] [Module 𝕜 V] (φ : Equiv.Perm X) (f : X → V) (x : X)
    (hfin : (MulAction.orbit (Subgroup.zpowers φ) x).Finite) :
    orbitAvg 𝕜 f x hfin =
      (((φ.orbitFinset x).card : 𝕜)⁻¹) • ∑ y ∈ φ.orbitFinset x, f y := by
  have h := Equiv.Perm.orbitFinset_eq_combinatorics_orbitFinset φ x hfin
  rw [orbitFinset_def] at h
  rw [orbitAvg_def, ← h]

/-- Pointwise `Equiv.Perm.orbitFinset` characterization of `IsGroupHomomesicWith` for
`Subgroup.zpowers φ`. -/
theorem isGroupHomomesicWith_zpowers_iff_orbitFinset (𝕜 : Type*) [Field 𝕜]
    {X V : Type*} [Fintype X] [AddCommMonoid V] [Module 𝕜 V]
    {φ : Equiv.Perm X} {f : X → V} {c : V} :
    IsGroupHomomesicWith 𝕜 (Subgroup.zpowers φ) f c ↔
      ∀ x : X, (((φ.orbitFinset x).card : 𝕜)⁻¹) • ∑ y ∈ φ.orbitFinset x, f y = c := by
  rw [isGroupHomomesicWith_iff]
  refine ⟨fun ⟨_, hc⟩ x ↦ ?_, fun hc ↦ ⟨fun x ↦ Set.toFinite _, fun x hfin ↦ ?_⟩⟩
  · rw [← orbitAvg_zpowers_eq 𝕜 φ f x (Set.toFinite _)]
    exact hc x (Set.toFinite _)
  · rw [orbitAvg_zpowers_eq 𝕜 φ f x hfin]
    exact hc x

/-- Over a characteristic-zero field, `IsGroupHomomesicWith 𝕜 (Subgroup.zpowers φ) f c` holds
iff every `φ.orbitFinset x` sum equals `(φ.orbitFinset x).card • c`. -/
theorem isGroupHomomesicWith_zpowers_iff_sum_eq (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    {X V : Type*} [Fintype X] [AddCommMonoid V] [Module 𝕜 V]
    {φ : Equiv.Perm X} {f : X → V} {c : V} :
    IsGroupHomomesicWith 𝕜 (Subgroup.zpowers φ) f c ↔
      ∀ x : X, ∑ y ∈ φ.orbitFinset x, f y = ((φ.orbitFinset x).card : 𝕜) • c := by
  rw [isGroupHomomesicWith_iff]
  refine ⟨fun ⟨_, hc⟩ x ↦ ?_, fun hc ↦ ⟨fun x ↦ Set.toFinite _, fun x hfin ↦ ?_⟩⟩
  · have hfin : (MulAction.orbit (Subgroup.zpowers φ) x).Finite := Set.toFinite _
    have heq := Equiv.Perm.orbitFinset_eq_combinatorics_orbitFinset φ x hfin
    rw [orbitFinset_def] at heq
    rw [heq]
    exact (orbitAvg_eq_iff 𝕜 f x hfin c).mp (hc x hfin)
  · have heq := Equiv.Perm.orbitFinset_eq_combinatorics_orbitFinset φ x hfin
    rw [orbitFinset_def] at heq
    rw [orbitAvg_eq_iff, ← heq]
    exact hc x

/-- Over a characteristic-zero field, `0`-homomesy under `Subgroup.zpowers φ` holds iff every
`φ.orbitFinset x` sum vanishes. -/
theorem isGroupHomomesicWith_zpowers_zero_iff (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    {X V : Type*} [Fintype X] [AddCommMonoid V] [Module 𝕜 V]
    {φ : Equiv.Perm X} {f : X → V} :
    IsGroupHomomesicWith 𝕜 (Subgroup.zpowers φ) f 0 ↔
      ∀ x : X, ∑ y ∈ φ.orbitFinset x, f y = 0 := by
  simp only [isGroupHomomesicWith_zpowers_iff_sum_eq, smul_zero]

/-- Over a characteristic-zero field, `0`-homomesy under `Subgroup.zpowers φ` holds iff every
orbit sum over `O ∈ φ.orbits` vanishes. -/
theorem isGroupHomomesicWith_zpowers_zero_iff_orbits (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    {X V : Type*} [Fintype X] [AddCommMonoid V] [Module 𝕜 V]
    {φ : Equiv.Perm X} {f : X → V} :
    IsGroupHomomesicWith 𝕜 (Subgroup.zpowers φ) f 0 ↔
      ∀ O ∈ φ.orbits, ∑ x ∈ O, f x = 0 := by
  rw [isGroupHomomesicWith_zpowers_zero_iff]
  constructor
  · intro h O hO
    obtain ⟨x, rfl⟩ := φ.mem_orbits.mp hO
    exact h x
  · intro h x
    exact h (φ.orbitFinset x) (φ.orbitFinset_mem_orbits x)

/-- If `IsGroupHomomesicWith 𝕜 (Subgroup.zpowers φ) f c` holds over a characteristic-zero field,
then the global sum over `X` equals `(Fintype.card X : 𝕜) • c`. -/
theorem isGroupHomomesicWith_zpowers_sum_univ_eq (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    {X V : Type*} [Fintype X] [AddCommMonoid V] [Module 𝕜 V]
    {φ : Equiv.Perm X} {f : X → V} {c : V}
    (h : IsGroupHomomesicWith 𝕜 (Subgroup.zpowers φ) f c) :
    ∑ x : X, f x = (Fintype.card X : 𝕜) • c := by
  rw [← φ.sum_orbits_sum f]
  have hsum : ∑ O ∈ φ.orbits, ∑ x ∈ O, f x = ∑ O ∈ φ.orbits, (O.card : 𝕜) • c := by
    refine Finset.sum_congr rfl fun O hO ↦ ?_
    obtain ⟨x, rfl⟩ := φ.mem_orbits.mp hO
    exact (isGroupHomomesicWith_zpowers_iff_sum_eq 𝕜).mp h x
  rw [hsum, ← Finset.sum_smul, ← Nat.cast_sum, φ.sum_card_orbits]

/-- Obstruction criterion: if an observable sums to `0` on some `φ.orbitFinset x₀` while its
global sum over `X` is nonzero, then `¬ IsPermHomomesic 𝕜 φ f`. -/
theorem not_isPermHomomesic_of_orbit_sum_zero_and_sum_ne_zero (𝕜 : Type*) [Field 𝕜]
    [CharZero 𝕜] {X V : Type*} [Fintype X] [AddCommMonoid V] [Module 𝕜 V]
    {φ : Equiv.Perm X} {f : X → V} (x₀ : X)
    (h0 : ∑ y ∈ φ.orbitFinset x₀, f y = 0) (hne : ∑ x : X, f x ≠ 0) :
    ¬ IsPermHomomesic 𝕜 φ f := by
  rw [isPermHomomesic_def, isGroupHomomesic_iff_exists]
  rintro ⟨c, hc⟩
  have hmul : ((φ.orbitFinset x₀).card : 𝕜) • c = 0 := by
    rw [← (isGroupHomomesicWith_zpowers_iff_sum_eq 𝕜).mp hc x₀, h0]
  have hcard : ((φ.orbitFinset x₀).card : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (φ.orbitFinset_card_pos x₀).ne'
  have hc0 : c = 0 := by
    rw [← one_smul 𝕜 c, ← inv_mul_cancel₀ hcard, mul_smul, hmul, smul_zero]
  have htot : ∑ x : X, f x = 0 := by
    rw [isGroupHomomesicWith_zpowers_sum_univ_eq 𝕜 hc, hc0, smul_zero]
  exact hne htot

/-- Every coboundary `x ↦ g (φ x) - g x` is `0`-homomesic with respect to `Subgroup.zpowers φ`. -/
theorem isGroupHomomesicWith_zpowers_coboundary (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    {X V : Type*} [Finite X] [AddCommGroup V] [Module 𝕜 V]
    (φ : Equiv.Perm X) (g : X → V) :
    IsGroupHomomesicWith 𝕜 (Subgroup.zpowers φ) (fun x ↦ g (φ x) - g x) 0 := by
  have : Fintype X := Fintype.ofFinite X
  rw [isGroupHomomesicWith_zpowers_zero_iff]
  intro x
  have hsum : ∑ y ∈ φ.orbitFinset x, g (φ y) = ∑ y ∈ φ.orbitFinset x, g y := by
    refine Finset.sum_bij (fun y _ ↦ φ y) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro y hy
      exact Equiv.Perm.mem_orbitFinset.mpr (Equiv.Perm.mem_orbitFinset.mp hy).apply_right
    · intro y₁ _ y₂ _ h
      exact φ.injective h
    · intro y hy
      exact ⟨φ.symm y,
        Equiv.Perm.mem_orbitFinset.mpr (Equiv.Perm.mem_orbitFinset.mp hy).symm_apply_right,
        φ.apply_symm_apply y⟩
  rw [Finset.sum_sub_distrib, hsum, sub_self]

/-- Every coboundary `x ↦ g (φ x) - g x` is permutation-homomesic under `φ`. -/
theorem isPermHomomesic_coboundary (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    {X V : Type*} [Finite X] [AddCommGroup V] [Module 𝕜 V]
    (φ : Equiv.Perm X) (g : X → V) :
    IsPermHomomesic 𝕜 φ (fun x ↦ g (φ x) - g x) :=
  (isGroupHomomesicWith_zpowers_coboundary 𝕜 φ g).isGroupHomomesic

/-- `IsGroupHomomesicWith` under `Subgroup.zpowers φ⁻¹` coincides with `Subgroup.zpowers φ`. -/
theorem isGroupHomomesicWith_zpowers_inv_iff (𝕜 : Type*) [Field 𝕜]
    {X V : Type*} [Finite X] [AddCommMonoid V] [Module 𝕜 V]
    {φ : Equiv.Perm X} {f : X → V} {c : V} :
    IsGroupHomomesicWith 𝕜 (Subgroup.zpowers φ⁻¹) f c ↔
      IsGroupHomomesicWith 𝕜 (Subgroup.zpowers φ) f c := by
  have : Fintype X := Fintype.ofFinite X
  simp only [isGroupHomomesicWith_zpowers_iff_orbitFinset, Equiv.Perm.orbitFinset_inv]

/-- `IsPermHomomesic` is invariant under replacing `φ` by `φ⁻¹`. -/
theorem isPermHomomesic_inv_iff (𝕜 : Type*) [Field 𝕜]
    {X V : Type*} [Finite X] [AddCommMonoid V] [Module 𝕜 V]
    {φ : Equiv.Perm X} {f : X → V} :
    IsPermHomomesic 𝕜 φ⁻¹ f ↔ IsPermHomomesic 𝕜 φ f := by
  simp only [isPermHomomesic_def, isGroupHomomesic_iff_exists,
    isGroupHomomesicWith_zpowers_inv_iff]

end Bridge

end Combinatorics
