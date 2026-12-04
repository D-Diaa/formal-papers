/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Ring

/-!
# Order-Topological Closure of Well-Founded Sets and Shokurov Hyperstandard Sets

This file proves that well-foundedness (`Set.IsWF`, the descending chain condition with respect to
`<`) is preserved under topological closure in any preordered space equipped with the order
topology, and develops the theory of Shokurov hyperstandard sets
`Φ(R) = {1 - r / m | r ∈ R, m > 0}` and standard multiplicity sets `Φ({0, 1})` over fields and
linearly ordered fields, establishing their well-foundedness (`Set.IsWF`) and Shokurov's arithmetic
round-down inequality `0 ≤ ⌊(n + 1) t⌋ - n t`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Order.hyperstandardSet`: the Shokurov hyperstandard set
  `Φ(R) = {1 - r / m | r ∈ R, m ∈ ℕ, 0 < m, (m : 𝕜) ≠ 0}` associated to `R : Set 𝕜`.
- `PaperLib.Order.standardMultiplicitySet`: the standard multiplicity set `Φ({0, 1})`.

## Main results

- `PaperLib.Set.IsWF.closure`, `PaperLib.Set.isWF_closure`: in any preordered space with
  `OrderTopology`, the topological closure `closure s` is well-founded under `<` if and only if
  `s` is.
- `PaperLib.Order.mem_hyperstandardSet_iff`, `PaperLib.Order.hyperstandardSet_mono`,
  `PaperLib.Order.one_mem_hyperstandardSet_of_zero_mem`,
  `PaperLib.Order.zero_mem_hyperstandardSet_of_one_mem`,
  `PaperLib.Order.mem_standardMultiplicitySet_iff`: membership and inclusion API for `Φ(R)` and
  `Φ({0, 1})`.
- `PaperLib.Order.isWF_hyperstandardSet`, `PaperLib.Order.isWF_closure_hyperstandardSet`,
  `PaperLib.Order.isWF_standardMultiplicitySet`,
  `PaperLib.Order.isWF_closure_standardMultiplicitySet`,
  `PaperLib.Order.not_isWF_hyperstandardSet_singleton_neg_one`,
  `PaperLib.Order.not_isWF_hyperstandardSet_Icc`, `PaperLib.Order.not_isWF_hyperstandardSet_univ`:
  well-foundedness of `Φ(R)` and its closure for finite non-negative `R`, together with sharpness
  witnesses refuting `Set.IsWF` when finiteness or non-negativity is omitted.
- `PaperLib.Order.floor_add_one_mul_one_sub_div_sub_eq`,
  `PaperLib.Order.ceil_div_add_div_le_one_add_div`,
  `PaperLib.Order.sub_nsmul_floor_add_one_mul_one_sub_div_nonneg`,
  `PaperLib.Order.sub_nsmul_floor_add_one_mul_nonneg`,
  `PaperLib.Order.exists_sub_nsmul_floor_add_one_mul_neg_of_one_lt`,
  `PaperLib.Order.exists_sub_nsmul_floor_add_one_mul_neg_of_mul_not_natCast`: Shokurov's round-down
  identity and non-negativity `0 ≤ ⌊(n + 1) t⌋ - n t` for hyperstandard coefficients, with
  sharpness witnesses for both hypotheses.

## References

- V. V. Shokurov, *3-fold log flips*, Izvestiya Mathematics **40** (1993), 95–202,
  doi:10.1070/im1993v040n01abeh001862.
- C. D. Hacon, J. McKernan, and C. Xu, *ACC for log canonical thresholds*, Annals of Mathematics
  **180** (2014), 523–571, doi:10.4007/annals.2014.180.2.3.
- J. Kollár and S. Mori, *Birational Geometry of Algebraic Varieties*, Cambridge University Press
  (1998), doi:10.1017/cbo9780511662560.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, Cambridge University Press
  (2002), doi:10.1017/cbo9780511809088.

## Tags

well-founded set, descending chain condition, order topology, hyperstandard set, Shokurov,
round-down inequality
-/

public section

section ClosureWellFounded

namespace PaperLib.Set

variable {α : Type*} [Preorder α] [TopologicalSpace α] [OrderTopology α]

/-- In any preordered space equipped with the order topology, if a subset `s` is well-founded with
respect to `<` (`s.IsWF`), then its topological closure `closure s` is also well-founded. -/
theorem IsWF.closure {s : Set α} (hs : s.IsWF) : (closure s).IsWF := by
  rw [_root_.Set.isWF_iff_no_descending_seq]
  intro x hx hmem
  have hex : ∀ n : ℕ, ∃ y ∈ s, x (2 * n + 2) < y ∧ y < x (2 * n) := fun n ↦ by
    have hlt₁ : x (2 * n + 2) < x (2 * n + 1) := hx (by omega)
    have hlt₂ : x (2 * n + 1) < x (2 * n) := hx (by omega)
    obtain ⟨y, ⟨hy₁, hy₂⟩, hys⟩ :=
      (mem_closure_iff.mp (hmem (2 * n + 1))) (_root_.Set.Ioo (x (2 * n + 2)) (x (2 * n)))
        (_root_.isOpen_Ioo' _ _) ⟨hlt₁, hlt₂⟩
    exact ⟨y, hys, hy₁, hy₂⟩
  choose y hys hy_gt hy_lt using hex
  have hanti : StrictAnti y := strictAnti_nat_of_succ_lt fun n ↦ by
    have hidx : 2 * (n + 1) = 2 * n + 2 := by omega
    exact (hy_lt (n + 1)).trans (hidx ▸ hy_gt n)
  exact _root_.Set.isWF_iff_no_descending_seq.mp hs y hanti hys

/-- In a preordered space with the order topology, `closure s` is well-founded under `<` if and
only if `s` is. -/
@[scoped simp]
theorem isWF_closure {s : Set α} : (closure s).IsWF ↔ s.IsWF :=
  ⟨fun h ↦ h.mono subset_closure, IsWF.closure⟩

end PaperLib.Set

end ClosureWellFounded

namespace PaperLib.Order

section HyperstandardSetField

variable {𝕜 : Type*} [Field 𝕜]

/-- The Shokurov **hyperstandard set**
`Φ(R) = {1 - r / m | r ∈ R, m ∈ ℕ, 0 < m, (m : 𝕜) ≠ 0}` associated to a subset `R` of a field
`𝕜`. -/
@[expose]
def hyperstandardSet (R : Set 𝕜) : Set 𝕜 :=
  {t : 𝕜 | ∃ r ∈ R, ∃ m : ℕ, 0 < m ∧ (m : 𝕜) ≠ 0 ∧ t = 1 - r / (m : 𝕜)}

/-- Definitional formula for `PaperLib.Order.hyperstandardSet`. -/
theorem hyperstandardSet_def (R : Set 𝕜) :
    hyperstandardSet R =
      {t : 𝕜 | ∃ r ∈ R, ∃ m : ℕ, 0 < m ∧ (m : 𝕜) ≠ 0 ∧ t = 1 - r / (m : 𝕜)} :=
  rfl

/-- Membership characterization of `PaperLib.Order.hyperstandardSet R`. -/
@[grind =]
theorem mem_hyperstandardSet_iff {R : Set 𝕜} {t : 𝕜} :
    t ∈ hyperstandardSet R ↔
      ∃ r ∈ R, ∃ m : ℕ, 0 < m ∧ (m : 𝕜) ≠ 0 ∧ t = 1 - r / (m : 𝕜) :=
  Iff.rfl

/-- Over a characteristic-zero field `𝕜`, `(m : 𝕜) ≠ 0` is automatic for `0 < m`. -/
theorem mem_hyperstandardSet_iff_of_charZero [CharZero 𝕜] {R : Set 𝕜} {t : 𝕜} :
    t ∈ hyperstandardSet R ↔ ∃ r ∈ R, ∃ m : ℕ, 0 < m ∧ t = 1 - r / (m : 𝕜) :=
  ⟨fun ⟨r, hr, m, hm, _, ht⟩ ↦ ⟨r, hr, m, hm, ht⟩,
    fun ⟨r, hr, m, hm, ht⟩ ↦ ⟨r, hr, m, hm, Nat.cast_ne_zero.mpr hm.ne', ht⟩⟩

/-- The hyperstandard set of the empty set is empty. -/
@[simp, grind =]
theorem hyperstandardSet_empty : hyperstandardSet (∅ : Set 𝕜) = ∅ := by
  ext
  simp [mem_hyperstandardSet_iff]

/-- For `r ∈ R`, `0 < m`, and `(m : 𝕜) ≠ 0`, `1 - r / m` belongs to
`PaperLib.Order.hyperstandardSet R`. -/
theorem one_sub_div_mem_hyperstandardSet {R : Set 𝕜} {r : 𝕜} (hr : r ∈ R) {m : ℕ} (hm : 0 < m)
    (hm0 : (m : 𝕜) ≠ 0) :
    1 - r / (m : 𝕜) ∈ hyperstandardSet R :=
  mem_hyperstandardSet_iff.mpr ⟨r, hr, m, hm, hm0, rfl⟩

/-- Specializing `m = 1`, for every `r ∈ R` the element `1 - r` belongs to
`PaperLib.Order.hyperstandardSet R`. -/
theorem one_sub_mem_hyperstandardSet {R : Set 𝕜} {r : 𝕜} (hr : r ∈ R) :
    1 - r ∈ hyperstandardSet R := by
  simpa using one_sub_div_mem_hyperstandardSet hr Nat.one_pos (by simp)

/-- Monotonicity of `PaperLib.Order.hyperstandardSet` with respect to set inclusion. -/
@[gcongr]
theorem hyperstandardSet_mono {R₁ R₂ : Set 𝕜} (h : R₁ ⊆ R₂) :
    hyperstandardSet R₁ ⊆ hyperstandardSet R₂ := by
  intro t ht
  rcases mem_hyperstandardSet_iff.mp ht with ⟨r, hr, m, hm, hm0, rfl⟩
  exact one_sub_div_mem_hyperstandardSet (h hr) hm hm0

/-- If `0 ∈ R`, then `1 ∈ PaperLib.Order.hyperstandardSet R`. -/
theorem one_mem_hyperstandardSet_of_zero_mem {R : Set 𝕜} (h0 : (0 : 𝕜) ∈ R) :
    (1 : 𝕜) ∈ hyperstandardSet R := by
  simpa using one_sub_mem_hyperstandardSet h0

/-- If `1 ∈ R`, then `0 ∈ PaperLib.Order.hyperstandardSet R`. -/
theorem zero_mem_hyperstandardSet_of_one_mem {R : Set 𝕜} (h1 : (1 : 𝕜) ∈ R) :
    (0 : 𝕜) ∈ hyperstandardSet R := by
  simpa using one_sub_mem_hyperstandardSet h1

/-- If `R` is closed under `r ↦ 1 - r`, then `R ⊆ PaperLib.Order.hyperstandardSet R`. -/
theorem self_subset_hyperstandardSet_of_one_sub_mem {R : Set 𝕜} (h : ∀ r ∈ R, 1 - r ∈ R) :
    R ⊆ hyperstandardSet R :=
  fun r hr ↦ by simpa using one_sub_mem_hyperstandardSet (h r hr)

variable (𝕜) in
/-- The **standard multiplicity set**
`Φ({0, 1}) = {1} ∪ {1 - 1 / m | m ∈ ℕ, 0 < m, (m : 𝕜) ≠ 0}` in a field `𝕜`. -/
@[expose]
def standardMultiplicitySet : Set 𝕜 :=
  hyperstandardSet ({0, 1} : Set 𝕜)

variable (𝕜) in
/-- Definitional formula for `PaperLib.Order.standardMultiplicitySet`. -/
theorem standardMultiplicitySet_def :
    standardMultiplicitySet 𝕜 = hyperstandardSet ({0, 1} : Set 𝕜) :=
  rfl

/-- Membership characterization of `PaperLib.Order.standardMultiplicitySet 𝕜`. -/
@[grind =]
theorem mem_standardMultiplicitySet_iff {t : 𝕜} :
    t ∈ standardMultiplicitySet 𝕜 ↔
      t = 1 ∨ ∃ m : ℕ, 0 < m ∧ (m : 𝕜) ≠ 0 ∧ t = 1 - 1 / (m : 𝕜) := by
  rw [standardMultiplicitySet_def, mem_hyperstandardSet_iff]
  constructor
  · rintro ⟨r, rfl | rfl, m, hm, hm0, rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨m, hm, hm0, rfl⟩
  · rintro (rfl | ⟨m, hm, hm0, rfl⟩)
    · exact ⟨0, Or.inl rfl, 1, Nat.one_pos, by simp, by simp⟩
    · exact ⟨1, Or.inr rfl, m, hm, hm0, rfl⟩

/-- Over a characteristic-zero field `𝕜`, membership in
`PaperLib.Order.standardMultiplicitySet 𝕜` is
`t = 1 ∨ ∃ m : ℕ, 0 < m ∧ t = 1 - 1 / (m : 𝕜)`. -/
theorem mem_standardMultiplicitySet_iff_of_charZero [CharZero 𝕜] {t : 𝕜} :
    t ∈ standardMultiplicitySet 𝕜 ↔ t = 1 ∨ ∃ m : ℕ, 0 < m ∧ t = 1 - 1 / (m : 𝕜) := by
  rw [mem_standardMultiplicitySet_iff]
  exact or_congr_right ⟨fun ⟨m, hm, _, ht⟩ ↦ ⟨m, hm, ht⟩,
    fun ⟨m, hm, ht⟩ ↦ ⟨m, hm, Nat.cast_ne_zero.mpr hm.ne', ht⟩⟩

/-- The element `1` belongs to `PaperLib.Order.standardMultiplicitySet 𝕜`. -/
theorem one_mem_standardMultiplicitySet : (1 : 𝕜) ∈ standardMultiplicitySet 𝕜 :=
  one_mem_hyperstandardSet_of_zero_mem (Or.inl rfl)

/-- The element `0` belongs to `PaperLib.Order.standardMultiplicitySet 𝕜`. -/
theorem zero_mem_standardMultiplicitySet : (0 : 𝕜) ∈ standardMultiplicitySet 𝕜 :=
  zero_mem_hyperstandardSet_of_one_mem (Or.inr rfl)

/-- For `0 < m` and `(m : 𝕜) ≠ 0`, `1 - 1 / m` belongs to
`PaperLib.Order.standardMultiplicitySet 𝕜`. -/
theorem one_sub_inv_mem_standardMultiplicitySet {m : ℕ} (hm : 0 < m) (hm0 : (m : 𝕜) ≠ 0) :
    1 - 1 / (m : 𝕜) ∈ standardMultiplicitySet 𝕜 :=
  one_sub_div_mem_hyperstandardSet (R := ({0, 1} : Set 𝕜)) (Or.inr rfl) hm hm0

/-- Whenever `0 ∈ R` and `1 ∈ R`,
`PaperLib.Order.standardMultiplicitySet 𝕜 ⊆ PaperLib.Order.hyperstandardSet R`. -/
theorem standardMultiplicitySet_subset_hyperstandardSet {R : Set 𝕜}
    (h0 : (0 : 𝕜) ∈ R) (h1 : (1 : 𝕜) ∈ R) :
    standardMultiplicitySet 𝕜 ⊆ hyperstandardSet R :=
  hyperstandardSet_mono (Set.insert_subset h0 (Set.singleton_subset_iff.mpr h1))

end HyperstandardSetField

section HyperstandardSetOrderedField

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- In a linearly ordered field `𝕜`, if `R ⊆ [0, 1]`, then
`PaperLib.Order.hyperstandardSet R ⊆ [0, 1]`. -/
theorem hyperstandardSet_subset_Icc {R : Set 𝕜} (hR : R ⊆ Set.Icc 0 1) :
    hyperstandardSet R ⊆ Set.Icc 0 1 := by
  intro t ht
  rcases mem_hyperstandardSet_iff_of_charZero.mp ht with ⟨r, hr, m, hm, rfl⟩
  rcases hR hr with ⟨hr0, hr1⟩
  have hm1 : (1 : 𝕜) ≤ m := Nat.one_le_cast.mpr hm
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr (hr1.trans hm1)),
    sub_le_self 1 (div_nonneg hr0 (Nat.cast_nonneg m))⟩

/-- In any linearly ordered field `𝕜`, `2 ∉ PaperLib.Order.hyperstandardSet [0, 1]`. -/
theorem two_notMem_hyperstandardSet_Icc :
    (2 : 𝕜) ∉ hyperstandardSet (Set.Icc (0 : 𝕜) 1) := by
  intro h
  have hle : (2 : 𝕜) ≤ 1 := (hyperstandardSet_subset_Icc Set.Subset.rfl h).2
  linarith

/-- In a linearly ordered field `𝕜`, `PaperLib.Order.standardMultiplicitySet 𝕜` is contained in
`[0, 1]`. -/
theorem standardMultiplicitySet_subset_Icc : standardMultiplicitySet 𝕜 ⊆ Set.Icc 0 1 :=
  hyperstandardSet_subset_Icc <|
    Set.insert_subset ⟨le_rfl, zero_le_one⟩ (Set.singleton_subset_iff.mpr ⟨zero_le_one, le_rfl⟩)

/-- For a single non-negative element `0 ≤ r` in a linearly ordered field `𝕜`, the singleton
hyperstandard set `PaperLib.Order.hyperstandardSet {r}` is well-founded under `<`. -/
theorem isWF_hyperstandardSet_singleton {r : 𝕜} (hr : 0 ≤ r) :
    (hyperstandardSet ({r} : Set 𝕜)).IsWF := by
  rw [Set.isWF_iff_no_descending_seq]
  intro f hf hmem
  have hex : ∀ n : ℕ, ∃ m : ℕ, 0 < m ∧ f n = 1 - r / (m : 𝕜) := fun n ↦ by
    rcases mem_hyperstandardSet_iff_of_charZero.mp (hmem n) with ⟨x, hx, m, hm, hfn⟩
    rw [Set.mem_singleton_iff.mp hx] at hfn
    exact ⟨m, hm, hfn⟩
  choose m hm_pos hfm using hex
  have hanti : StrictAnti m := strictAnti_nat_of_succ_lt fun n ↦ by
    have hlt : f (n + 1) < f n := hf (Nat.lt_succ_self n)
    rw [hfm n, hfm (n + 1)] at hlt
    have hdiv : r / (m n : 𝕜) < r / (m (n + 1) : 𝕜) := by linarith
    have hma : (0 : 𝕜) < m n := Nat.cast_pos.mpr (hm_pos n)
    have hmb : (0 : 𝕜) < m (n + 1) := Nat.cast_pos.mpr (hm_pos (n + 1))
    rw [div_lt_div_iff₀ hma hmb] at hdiv
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_left hdiv hr)
  exact Set.isWF_iff_no_descending_seq.mp (Set.IsWF.of_wellFoundedLT Set.univ)
    m hanti (fun _ ↦ trivial)

/-- For any finite subset `R` of non-negative elements of a linearly ordered field `𝕜`, the
hyperstandard set `PaperLib.Order.hyperstandardSet R` is well-founded under `<` (`Set.IsWF`). -/
theorem isWF_hyperstandardSet {R : Set 𝕜} (hR : R.Finite) (hR_nonneg : ∀ r ∈ R, 0 ≤ r) :
    (hyperstandardSet R).IsWF := by
  have heq : hyperstandardSet R = ⋃ r ∈ hR.toFinset, hyperstandardSet {r} := by
    ext t
    simp [mem_hyperstandardSet_iff]
  rw [heq, Set.IsWF, Finset.wellFoundedOn_bUnion]
  intro r hr
  exact isWF_hyperstandardSet_singleton (hR_nonneg r (hR.mem_toFinset.mp hr))

/-- In a linearly ordered field `𝕜` equipped with the order topology, the closure of
`PaperLib.Order.hyperstandardSet R` is well-founded under `<` for every finite non-negative
subset `R`. -/
theorem isWF_closure_hyperstandardSet [TopologicalSpace 𝕜] [OrderTopology 𝕜] {R : Set 𝕜}
    (hR : R.Finite) (hR_nonneg : ∀ r ∈ R, 0 ≤ r) :
    (closure (hyperstandardSet R)).IsWF :=
  PaperLib.Set.IsWF.closure (isWF_hyperstandardSet hR hR_nonneg)

/-- The standard multiplicity set `PaperLib.Order.standardMultiplicitySet 𝕜` is well-founded under
`<`. -/
theorem isWF_standardMultiplicitySet : (standardMultiplicitySet 𝕜).IsWF := by
  refine isWF_hyperstandardSet (by simp) ?_
  rintro r (rfl | rfl)
  · exact le_rfl
  · exact zero_le_one

/-- In a linearly ordered field `𝕜` with the order topology, `closure (standardMultiplicitySet 𝕜)`
is well-founded under `<`. -/
theorem isWF_closure_standardMultiplicitySet [TopologicalSpace 𝕜] [OrderTopology 𝕜] :
    (closure (standardMultiplicitySet 𝕜)).IsWF :=
  PaperLib.Set.IsWF.closure isWF_standardMultiplicitySet

/-- Sharpness of `hR_nonneg` in `PaperLib.Order.isWF_hyperstandardSet`: even for the finite
singleton `{-1}`, `PaperLib.Order.hyperstandardSet {-1}` contains `1 + 1 / (n + 1)` and is not
well-founded. -/
theorem not_isWF_hyperstandardSet_singleton_neg_one :
    ¬ (hyperstandardSet ({-1} : Set 𝕜)).IsWF := by
  rw [Set.isWF_iff_no_descending_seq]
  push Not
  refine ⟨fun n : ℕ ↦ 1 + 1 / ((n + 1 : ℕ) : 𝕜), ?_, fun n ↦ ?_⟩
  · refine strictAnti_nat_of_succ_lt fun n ↦ (add_lt_add_iff_left (1 : 𝕜)).mpr ?_
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.lt_succ_self (n + 1))
  · refine mem_hyperstandardSet_iff_of_charZero.mpr
      ⟨-1, Set.mem_singleton (-1), n + 1, Nat.succ_pos n, ?_⟩
    ring

/-- Sharpness of `R.Finite` in `PaperLib.Order.isWF_hyperstandardSet`: even for
`R = [0, 1] ⊆ 𝕜_{\ge 0}`, `PaperLib.Order.hyperstandardSet [0, 1]` contains `1 / (n + 1)` and is
not well-founded. -/
theorem not_isWF_hyperstandardSet_Icc :
    ¬ (hyperstandardSet (Set.Icc (0 : 𝕜) 1)).IsWF := by
  rw [Set.isWF_iff_no_descending_seq]
  push Not
  refine ⟨fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : 𝕜), ?_, fun n ↦ ?_⟩
  · exact strictAnti_nat_of_succ_lt fun n ↦
      one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.lt_succ_self (n + 1))
  · have hm1 : (1 : 𝕜) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    refine mem_hyperstandardSet_iff_of_charZero.mpr
      ⟨1 - 1 / ((n + 1 : ℕ) : 𝕜), ?_, 1, Nat.one_pos, by ring⟩
    exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr hm1), sub_le_self 1 (by positivity)⟩

/-- Negative witness for `Set.IsWF` on `PaperLib.Order.hyperstandardSet`: the hyperstandard set
of `Set.univ : Set 𝕜` is not well-founded under `<`. -/
theorem not_isWF_hyperstandardSet_univ :
    ¬ (hyperstandardSet (Set.univ : Set 𝕜)).IsWF :=
  fun h ↦ not_isWF_hyperstandardSet_Icc (h.mono (hyperstandardSet_mono (Set.subset_univ _)))

end HyperstandardSetOrderedField

section ShokurovRoundDown

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- Exact round-down identity for hyperstandard elements: for any `n : ℕ`, `r : 𝕜`, and `0 < m`,
`(⌊(n + 1) * (1 - r / m)⌋ : 𝕜) - n * (1 - r / m) = 1 + r * n / m - ⌈r * n / m + r / m⌉`. -/
theorem floor_add_one_mul_one_sub_div_sub_eq (n : ℕ) (r : 𝕜) {m : ℕ} (hm : 0 < m) :
    (⌊((n + 1 : ℕ) : 𝕜) * (1 - r / (m : 𝕜))⌋ : 𝕜) - (n : 𝕜) * (1 - r / (m : 𝕜)) =
      1 + r * (n : 𝕜) / (m : 𝕜) - (⌈r * (n : 𝕜) / (m : 𝕜) + r / (m : 𝕜)⌉ : 𝕜) := by
  have hm_ne : (m : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : ((n + 1 : ℕ) : 𝕜) * (1 - r / (m : 𝕜)) =
      -(r * (n : 𝕜) / (m : 𝕜) + r / (m : 𝕜)) + ((n + 1 : ℤ) : 𝕜) := by
    field_simp [hm_ne]
    push_cast
    ring
  rw [h1, Int.floor_add_intCast, Int.floor_neg, Int.cast_add, Int.cast_neg, Int.cast_add,
    Int.cast_natCast, Int.cast_one]
  ring

/-- For any `k : ℤ`, `0 < m`, and `r ≤ 1` in a linearly ordered field `𝕜` with `FloorRing 𝕜`,
`(⌈k / m + r / m⌉ : 𝕜) ≤ 1 + k / m`. -/
theorem ceil_div_add_div_le_one_add_div {k : ℤ} {m : ℕ} (hm : 0 < m) {r : 𝕜} (hr : r ≤ 1) :
    (⌈(k : 𝕜) / (m : 𝕜) + r / (m : 𝕜)⌉ : 𝕜) ≤ 1 + (k : 𝕜) / (m : 𝕜) := by
  have hm_pos : (0 : 𝕜) < m := Nat.cast_pos.mpr hm
  set c := ⌈(k : 𝕜) / (m : 𝕜) + r / (m : 𝕜)⌉
  have hlt : ((c - 1 : ℤ) : 𝕜) * (m : 𝕜) < (k : 𝕜) + 1 := by
    rw [← lt_div_iff₀ hm_pos, add_div, Int.cast_sub, Int.cast_one]
    linarith [Int.ceil_lt_add_one ((k : 𝕜) / (m : 𝕜) + r / (m : 𝕜)),
      div_le_div_of_nonneg_right hr hm_pos.le]
  have hlt_int : (c - 1) * (m : ℤ) < k + 1 := by
    refine Int.cast_lt (R := 𝕜).mp ?_
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_one] using hlt
  have hle : ((c - 1 : ℤ) : 𝕜) ≤ (k : 𝕜) / (m : 𝕜) := by
    rw [le_div_iff₀ hm_pos]
    have hle_int : (c - 1) * (m : ℤ) ≤ k := Int.le_of_lt_add_one hlt_int
    exact_mod_cast hle_int
  push_cast at hle
  linarith

/-- Pointwise Shokurov round-down inequality: if `r ≤ 1`, `0 < m`, and `(n : 𝕜) * r = (k : 𝕜)` for
some `k : ℕ`, then `0 ≤ (⌊(n + 1) * (1 - r / m)⌋ : 𝕜) - n * (1 - r / m)`. -/
theorem sub_nsmul_floor_add_one_mul_one_sub_div_nonneg {n : ℕ} {r : 𝕜} (hr : r ≤ 1) {m : ℕ}
    (hm : 0 < m) {k : ℕ} (hk : (n : 𝕜) * r = (k : 𝕜)) :
    0 ≤ (⌊((n + 1 : ℕ) : 𝕜) * (1 - r / (m : 𝕜))⌋ : 𝕜) - (n : 𝕜) * (1 - r / (m : 𝕜)) := by
  rw [floor_add_one_mul_one_sub_div_sub_eq n r hm]
  have hrn : r * (n : 𝕜) = ((k : ℤ) : 𝕜) := by
    rw [mul_comm, hk, Int.cast_natCast]
  rw [hrn]
  linarith [ceil_div_add_div_le_one_add_div (k := (k : ℤ)) hm hr]

/-- **Shokurov's Round-Down Inequality.** Over a linearly ordered field `𝕜` with `FloorRing 𝕜`, if
every `r ∈ R` satisfies `r ≤ 1` and `(n : 𝕜) * r` is a natural number in `𝕜`, then every
hyperstandard coefficient `t ∈ PaperLib.Order.hyperstandardSet R` satisfies
`0 ≤ (⌊((n + 1 : ℕ) : 𝕜) * t⌋ : 𝕜) - (n : 𝕜) * t`. -/
theorem sub_nsmul_floor_add_one_mul_nonneg {R : Set 𝕜} {n : ℕ}
    (hR : ∀ r ∈ R, r ≤ 1) (hn : ∀ r ∈ R, ∃ k : ℕ, (n : 𝕜) * r = (k : 𝕜))
    {t : 𝕜} (ht : t ∈ hyperstandardSet R) :
    0 ≤ (⌊((n + 1 : ℕ) : 𝕜) * t⌋ : 𝕜) - (n : 𝕜) * t := by
  rcases mem_hyperstandardSet_iff_of_charZero.mp ht with ⟨r, hr, m, hm, rfl⟩
  rcases hn r hr with ⟨k, hk⟩
  exact sub_nsmul_floor_add_one_mul_one_sub_div_nonneg (hR r hr) hm hk

/-- Sharpness of `r ≤ 1` in `PaperLib.Order.sub_nsmul_floor_add_one_mul_nonneg`: for
`R = {3 / 2}` and `n = 2`, `(n : 𝕜) * r = 3` is a natural number and
`t = 1 - (3 / 2) / 2 = 1 / 4 ∈ [0, 1]`, yet `⌊(n + 1) * t⌋ - n * t = -1 / 2 < 0`. -/
theorem exists_sub_nsmul_floor_add_one_mul_neg_of_one_lt :
    ∃ (R : Set 𝕜) (n : ℕ) (t : 𝕜),
      (∀ r ∈ R, 0 ≤ r ∧ ∃ k : ℕ, (n : 𝕜) * r = (k : 𝕜)) ∧
      t ∈ hyperstandardSet R ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (⌊((n + 1 : ℕ) : 𝕜) * t⌋ : 𝕜) - (n : 𝕜) * t < 0 := by
  refine ⟨{3 / 2}, 2, 1 / 4, ?_, ?_, by norm_num, by norm_num, ?_⟩
  · intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    exact ⟨by norm_num, 3, by norm_num⟩
  · exact mem_hyperstandardSet_iff_of_charZero.mpr
      ⟨3 / 2, Set.mem_singleton _, 2, by decide, by norm_num⟩
  · have hfl : ⌊((2 + 1 : ℕ) : 𝕜) * (1 / 4 : 𝕜)⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hfl]
    norm_num

/-- Sharpness of `∃ k : ℕ, (n : 𝕜) * r = k` in
`PaperLib.Order.sub_nsmul_floor_add_one_mul_nonneg`: for `R = {2 / 3} ⊆ [0, 1]`, `n = 1`, and
`t = 1 / 3 ∈ PaperLib.Order.hyperstandardSet R`, `⌊(n + 1) * t⌋ - n * t = -1 / 3 < 0`. -/
theorem exists_sub_nsmul_floor_add_one_mul_neg_of_mul_not_natCast :
    ∃ (R : Set 𝕜) (n : ℕ) (t : 𝕜),
      R ⊆ Set.Icc 0 1 ∧ 0 < n ∧ t ∈ hyperstandardSet R ∧
      (⌊((n + 1 : ℕ) : 𝕜) * t⌋ : 𝕜) - (n : 𝕜) * t < 0 := by
  refine ⟨{2 / 3}, 1, 1 / 3, ?_, Nat.one_pos, ?_, ?_⟩
  · intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    exact ⟨by norm_num, by norm_num⟩
  · exact mem_hyperstandardSet_iff_of_charZero.mpr
      ⟨2 / 3, Set.mem_singleton _, 1, Nat.one_pos, by norm_num⟩
  · have hfl : ⌊((1 + 1 : ℕ) : 𝕜) * (1 / 3 : 𝕜)⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hfl]
    norm_num

end ShokurovRoundDown

end PaperLib.Order
