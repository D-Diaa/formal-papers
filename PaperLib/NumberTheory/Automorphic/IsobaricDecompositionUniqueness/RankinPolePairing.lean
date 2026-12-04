/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilinear Rankin–Selberg Pole-Order Pairing and Isobaric Decomposition Uniqueness

Algebraic and bilinear foundations for Jacquet–Shalika isobaric decomposition uniqueness via
analytic pole orders at `s = 1` of twisted partial Rankin–Selberg `L`-functions (H. Jacquet and
J. A. Shalika, *On Euler products and the classification of automorphic representations II*, Amer.
J. Math. **103**, 1981, 777–815, §4, and S. Gelbart and F. Shahidi, *Analytic Properties of
Automorphic L-Functions*, Academic Press, 1988, Chapter I). Every declaration in this module is
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Virtual and effective cuspidal sums (`CuspidalVirtualSum`, `ofIsobaricList`,
  `IsEffectiveIsobaric`, `isobaricWeight`)**: the free `ℤ`-module `C →₀ ℤ` over an arbitrary type
  `C` of cuspidal equivalence classes, the effective cone `∀ π, 0 ≤ X π`, the `ℤ`-linear
  constituent-count functional `isobaricWeight`, and the list-to-multiplicity map `ofIsobaricList`
  with its functoriality, support, and multiplicity evaluations.
* **Symmetric bilinear Rankin–Selberg pole-order pairing (`rankinPolePairing`)**: the `ℤ`-bilinear
  pairing `(C →₀ ℤ) →ₗ[ℤ] (C →₀ ℤ) →ₗ[ℤ] ℤ` constructed via `Finsupp.llift` from coordinate
  evaluations, satisfying orthonormal `Finsupp.single` rules, symmetry, `ℓ²` norm-square
  positivity, separating cuspidal probe injectivity, the Lagrange sum-of-squares identity, and the
  unconditional Cauchy–Schwarz inequality together with its proportionality equality criterion.
* **Analytic cuspidality and multiplicity-free criteria**: quadratic excess positivity
  `isobaricWeight X ≤ rankinPolePairing X X`, the Jacquet–Shalika cuspidality criterion
  `rankinPolePairing X X = 1 ↔ ∃ π, X = Finsupp.single π 1` on effective elements (and singleton
  characterization on `ofIsobaricList`), and the multiplicity-free criterion
  `rankinPolePairing X X = isobaricWeight X ↔ ∀ π, X π = 0 ∨ X π = 1` (and `List.Nodup`
  characterization on `ofIsobaricList`).
* **Abstract analytic pole-order homomorphisms (`AnalyticRankinPoleHom`,
  `canonicalRankinPoleHom`)**: uniqueness of the pole-order functional, identification with
  `rankinPolePairing`, global isobaric decomposition uniqueness up to `List.Perm`, strong
  multiplicity one (`r = t = 1`), left and right common-summand cancellation, and finite-support
  twisting sufficiency, accompanied by concrete multi-summand witnesses over `ℕ` and `Fin 4` and
  three hypothesis-sharpness counterexamples.

## Main declarations

- `AutomorphicForm.CuspidalVirtualSum`, `AutomorphicForm.IsEffectiveIsobaric`,
  `AutomorphicForm.isobaricWeight`, `AutomorphicForm.isobaricWeightLinear`,
  `AutomorphicForm.ofIsobaricList`
- `AutomorphicForm.ofIsobaricList_nil`, `AutomorphicForm.ofIsobaricList_cons`,
  `AutomorphicForm.ofIsobaricList_singleton`, `AutomorphicForm.ofIsobaricList_append`,
  `AutomorphicForm.ofIsobaricList_apply`, `AutomorphicForm.isEffectiveIsobaric_ofIsobaricList`,
  `AutomorphicForm.isobaricWeight_ofIsobaricList`, `AutomorphicForm.support_ofIsobaricList`
- `AutomorphicForm.rankinPolePairing`, `AutomorphicForm.rankinPolePairing_single_single`,
  `AutomorphicForm.rankinPolePairing_single_right`, `AutomorphicForm.rankinPolePairing_comm`,
  `AutomorphicForm.rankinPolePairing_self_eq_sum_sq`,
  `AutomorphicForm.rankinPolePairing_self_nonneg`,
  `AutomorphicForm.rankinPolePairing_self_eq_zero_iff`,
  `AutomorphicForm.forall_rankinPolePairing_single_eq_iff`,
  `AutomorphicForm.rankinPolePairing_sq_le`, `AutomorphicForm.rankinPolePairing_sq_eq_iff`
- `AutomorphicForm.isobaricWeight_le_rankinPolePairing_self`,
  `AutomorphicForm.isobaricWeight_le_rankinPolePairing_self_of_isEffectiveIsobaric`,
  `AutomorphicForm.rankinPolePairing_self_eq_one_iff`,
  `AutomorphicForm.rankinPolePairing_ofIsobaricList_self_eq_one_iff`,
  `AutomorphicForm.rankinPolePairing_self_eq_isobaricWeight_iff`,
  `AutomorphicForm.rankinPolePairing_self_eq_isobaricWeight_iff_of_isEffectiveIsobaric`,
  `AutomorphicForm.rankinPolePairing_ofIsobaricList_self_eq_length_iff_nodup`
- `AutomorphicForm.forall_rankinPolePairing_ofIsobaricList_single_eq_iff_perm`,
  `AutomorphicForm.AnalyticRankinPoleHom`,
  `AutomorphicForm.canonicalRankinPoleHom`, `AutomorphicForm.poleOrder_eq_rankinPolePairing`,
  `AutomorphicForm.isobaric_decomposition_uniqueness`,
  `AutomorphicForm.strong_multiplicity_one_poleOrder`,
  `AutomorphicForm.poleOrder_append_cancel_left_iff_perm`,
  `AutomorphicForm.poleOrder_eq_on_finset_iff_perm`
- `AutomorphicForm.natIsobaricWitness`, `AutomorphicForm.fin4IsobaricWitness`,
  `AutomorphicForm.sharpnessListOne`, `AutomorphicForm.sharpnessListTwo`,
  `AutomorphicForm.not_perm_sharpnessList`, `AutomorphicForm.virtualNegSingleWitness`,
  `AutomorphicForm.virtualWeightOneWitness`, `AutomorphicForm.not_perm_incompleteProbe`
-/

@[expose] public section

open Finset

namespace AutomorphicForm

/-! ### 1. Virtual and Effective Cuspidal Sums -/

section VirtualCuspidalSums

variable {C : Type*}

/-- Free `ℤ`-module `C →₀ ℤ` of virtual cuspidal automorphic sums over a type `C` of cuspidal
equivalence classes. -/
abbrev CuspidalVirtualSum (C : Type*) : Type _ := C →₀ ℤ

/-- A virtual cuspidal sum `X : C →₀ ℤ` is effective if every cuspidal constituent appears with
non-negative multiplicity. -/
def IsEffectiveIsobaric (X : C →₀ ℤ) : Prop := ∀ π : C, 0 ≤ X π

/-- Unfolding formula for `AutomorphicForm.IsEffectiveIsobaric`. -/
lemma isEffectiveIsobaric_def (X : C →₀ ℤ) : IsEffectiveIsobaric X = ∀ π : C, 0 ≤ X π := rfl

/-- Pointwise characterization of `AutomorphicForm.IsEffectiveIsobaric`. -/
theorem isEffectiveIsobaric_iff {X : C →₀ ℤ} : IsEffectiveIsobaric X ↔ ∀ π : C, 0 ≤ X π :=
  Iff.rfl

/-- The zero virtual cuspidal sum is effective. -/
@[simp]
theorem isEffectiveIsobaric_zero : IsEffectiveIsobaric (0 : C →₀ ℤ) := fun _ ↦ le_rfl

/-- A single cuspidal basis multiple `Finsupp.single π a` is effective when `0 ≤ a`. -/
theorem isEffectiveIsobaric_single {π : C} {a : ℤ} (ha : 0 ≤ a) :
    IsEffectiveIsobaric (Finsupp.single π a) := by
  intro τ
  classical
  rw [Finsupp.single_apply]
  split_ifs
  · exact ha
  · exact le_rfl

/-- Every standard cuspidal basis generator `Finsupp.single π 1` is effective. -/
@[simp]
theorem isEffectiveIsobaric_single_one (π : C) : IsEffectiveIsobaric (Finsupp.single π 1) :=
  isEffectiveIsobaric_single zero_le_one

/-- Effectiveness is closed under addition in `C →₀ ℤ`. -/
theorem IsEffectiveIsobaric.add {X Y : C →₀ ℤ}
    (hX : IsEffectiveIsobaric X) (hY : IsEffectiveIsobaric Y) :
    IsEffectiveIsobaric (X + Y) :=
  fun π ↦ add_nonneg (hX π) (hY π)

/-- Effectiveness is closed under non-negative integer scalar multiplication. -/
theorem IsEffectiveIsobaric.nsmul {X : C →₀ ℤ} (n : ℕ) (hX : IsEffectiveIsobaric X) :
    IsEffectiveIsobaric (n • X) := by
  intro π
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg n) (hX π)

/-- Effectiveness is closed under finite sums. -/
theorem isEffectiveIsobaric_sum {ι : Type*} (s : Finset ι) (f : ι → C →₀ ℤ)
    (hf : ∀ i ∈ s, IsEffectiveIsobaric (f i)) :
    IsEffectiveIsobaric (∑ i ∈ s, f i) := by
  intro π
  change 0 ≤ Finsupp.lapply (R := ℤ) (M := ℤ) π (∑ i ∈ s, f i)
  rw [map_sum]
  exact Finset.sum_nonneg fun i hi ↦ hf i hi π

/-- The effective cone `IsEffectiveIsobaric` is pointed (`X` and `-X` effective force `X = 0`). -/
theorem eq_zero_of_isEffectiveIsobaric_of_neg {X : C →₀ ℤ}
    (hX : IsEffectiveIsobaric X) (hneg : IsEffectiveIsobaric (-X)) : X = 0 := by
  ext π
  have h1 : 0 ≤ X π := hX π
  have h2 : X π ≤ 0 := by
    have hn : 0 ≤ (-X) π := hneg π
    simpa only [Finsupp.coe_neg, Pi.neg_apply, Left.nonneg_neg_iff] using hn
  exact le_antisymm h2 h1

/-- Total constituent weight `∑ π, X π` of a virtual cuspidal sum `X : C →₀ ℤ` (counting
constituents with multiplicity, as distinct from the `GL_n` matrix degree). -/
def isobaricWeight (X : C →₀ ℤ) : ℤ := X.sum fun _ m ↦ m

/-- Unfolding formula for `AutomorphicForm.isobaricWeight`. -/
lemma isobaricWeight_def (X : C →₀ ℤ) : isobaricWeight X = X.sum fun _ m ↦ m := rfl

/-- Weight of the zero virtual cuspidal sum. -/
@[simp]
theorem isobaricWeight_zero : isobaricWeight (0 : C →₀ ℤ) = 0 := Finsupp.sum_zero_index

/-- Weight of a single cuspidal basis multiple `Finsupp.single π a`. -/
@[simp]
theorem isobaricWeight_single (π : C) (a : ℤ) : isobaricWeight (Finsupp.single π a) = a :=
  Finsupp.sum_single_index rfl

/-- Additivity of `AutomorphicForm.isobaricWeight`. -/
@[simp]
theorem isobaricWeight_add (X Y : C →₀ ℤ) :
    isobaricWeight (X + Y) = isobaricWeight X + isobaricWeight Y :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- `ℤ`-scalar homogeneity of `AutomorphicForm.isobaricWeight`. -/
@[simp]
theorem isobaricWeight_smul (c : ℤ) (X : C →₀ ℤ) :
    isobaricWeight (c • X) = c * isobaricWeight X := by
  rw [isobaricWeight_def, isobaricWeight_def, Finsupp.sum_smul_index' (fun _ ↦ rfl)]
  simp only [smul_eq_mul, Finsupp.sum, Finset.mul_sum]

/-- `AutomorphicForm.isobaricWeight` packaged as a `ℤ`-linear functional `(C →₀ ℤ) →ₗ[ℤ] ℤ`. -/
def isobaricWeightLinear : (C →₀ ℤ) →ₗ[ℤ] ℤ where
  toFun := isobaricWeight
  map_add' := isobaricWeight_add
  map_smul' c X := by simp only [isobaricWeight_smul, RingHom.id_apply, smul_eq_mul]

/-- Evaluation of `AutomorphicForm.isobaricWeightLinear`. -/
@[simp]
theorem isobaricWeightLinear_apply (X : C →₀ ℤ) : isobaricWeightLinear X = isobaricWeight X := rfl

/-- Negation law for `AutomorphicForm.isobaricWeight`. -/
@[simp]
theorem isobaricWeight_neg (X : C →₀ ℤ) : isobaricWeight (-X) = -isobaricWeight X :=
  isobaricWeightLinear.map_neg X

/-- Subtraction law for `AutomorphicForm.isobaricWeight`. -/
@[simp]
theorem isobaricWeight_sub (X Y : C →₀ ℤ) :
    isobaricWeight (X - Y) = isobaricWeight X - isobaricWeight Y :=
  isobaricWeightLinear.map_sub X Y

/-- Finite-sum linearity of `AutomorphicForm.isobaricWeight`. -/
theorem isobaricWeight_sum {ι : Type*} (s : Finset ι) (f : ι → C →₀ ℤ) :
    isobaricWeight (∑ i ∈ s, f i) = ∑ i ∈ s, isobaricWeight (f i) :=
  map_sum isobaricWeightLinear f s

/-- An effective virtual cuspidal sum has non-negative constituent weight. -/
theorem isobaricWeight_nonneg_of_isEffectiveIsobaric {X : C →₀ ℤ} (hX : IsEffectiveIsobaric X) :
    0 ≤ isobaricWeight X := by
  rw [isobaricWeight_def, Finsupp.sum]
  exact Finset.sum_nonneg fun π _ ↦ hX π

/-- On the effective cone, `isobaricWeight X = 0` holds if and only if `X = 0`. -/
theorem isobaricWeight_eq_zero_iff_of_isEffectiveIsobaric {X : C →₀ ℤ}
    (hX : IsEffectiveIsobaric X) : isobaricWeight X = 0 ↔ X = 0 := by
  constructor
  · intro h
    rw [isobaricWeight_def, Finsupp.sum] at h
    have hzero : ∀ π ∈ X.support, X π = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun π _ ↦ hX π).mp h
    ext π
    by_cases hπ : π ∈ X.support
    · exact hzero π hπ
    · exact Finsupp.notMem_support_iff.mp hπ
  · rintro rfl
    exact isobaricWeight_zero

/-- Effective multiplicity vector `ofIsobaricList L : C →₀ ℤ` associated to a finite list `L` of
cuspidal constituents `π₁ ⊞ ⋯ ⊞ π_r`. -/
noncomputable def ofIsobaricList : List C → C →₀ ℤ
  | [] => 0
  | π :: L => Finsupp.single π 1 + ofIsobaricList L

/-- The empty isobaric list maps to `0 : C →₀ ℤ`. -/
@[simp]
theorem ofIsobaricList_nil : ofIsobaricList ([] : List C) = 0 := rfl

/-- Cons-recursion for `AutomorphicForm.ofIsobaricList`. -/
@[simp]
theorem ofIsobaricList_cons (π : C) (L : List C) :
    ofIsobaricList (π :: L) = Finsupp.single π 1 + ofIsobaricList L := rfl

/-- Singleton evaluation for `AutomorphicForm.ofIsobaricList`. -/
theorem ofIsobaricList_singleton (π : C) : ofIsobaricList [π] = Finsupp.single π 1 := by
  rw [ofIsobaricList_cons, ofIsobaricList_nil, add_zero]

/-- Concatenation of isobaric lists maps to addition in `C →₀ ℤ`. -/
@[simp]
theorem ofIsobaricList_append (L₁ L₂ : List C) :
    ofIsobaricList (L₁ ++ L₂) = ofIsobaricList L₁ + ofIsobaricList L₂ := by
  induction L₁ with
  | nil => rw [List.nil_append, ofIsobaricList_nil, zero_add]
  | cons π L₁ ih => rw [List.cons_append, ofIsobaricList_cons, ofIsobaricList_cons, ih, add_assoc]

/-- Permuting an isobaric list preserves its multiplicity vector in `C →₀ ℤ`. -/
theorem ofIsobaricList_perm {L₁ L₂ : List C} (h : L₁.Perm L₂) :
    ofIsobaricList L₁ = ofIsobaricList L₂ := by
  induction h with
  | nil => rfl
  | cons π _ ih => rw [ofIsobaricList_cons, ofIsobaricList_cons, ih]
  | swap π τ L =>
    rw [ofIsobaricList_cons, ofIsobaricList_cons, ofIsobaricList_cons, ofIsobaricList_cons]
    rw [← add_assoc, ← add_assoc, add_comm (Finsupp.single π 1)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Reversing an isobaric list preserves its multiplicity vector in `C →₀ ℤ`. -/
@[simp]
theorem ofIsobaricList_reverse (L : List C) : ofIsobaricList L.reverse = ofIsobaricList L :=
  ofIsobaricList_perm (List.reverse_perm L)

/-- Pointwise multiplicity evaluation `(ofIsobaricList L) π = (L.count π : ℤ)`. -/
@[simp]
theorem ofIsobaricList_apply [DecidableEq C] (L : List C) (π : C) :
    ofIsobaricList L π = (L.count π : ℤ) := by
  induction L with
  | nil =>
    simp only [ofIsobaricList_nil, Finsupp.coe_zero, Pi.zero_apply, List.count_nil, Nat.cast_zero]
  | cons τ L ih =>
    rw [ofIsobaricList_cons, Finsupp.add_apply, ih, Finsupp.single_apply, List.count_cons]
    by_cases h : τ = π
    · subst h
      simp only [↓reduceIte, beq_self_eq_true, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [h, ↓reduceIte, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, add_zero, zero_add]

/-- Every list of cuspidal constituents defines an effective virtual sum. -/
theorem isEffectiveIsobaric_ofIsobaricList (L : List C) :
    IsEffectiveIsobaric (ofIsobaricList L) := by
  induction L with
  | nil => exact isEffectiveIsobaric_zero
  | cons π L ih => exact (isEffectiveIsobaric_single_one π).add ih

/-- The constituent weight of `ofIsobaricList L` equals `(L.length : ℤ)`. -/
@[simp]
theorem isobaricWeight_ofIsobaricList (L : List C) :
    isobaricWeight (ofIsobaricList L) = (L.length : ℤ) := by
  induction L with
  | nil => simp only [ofIsobaricList_nil, isobaricWeight_zero, List.length_nil, Nat.cast_zero]
  | cons π L ih =>
    rw [ofIsobaricList_cons, isobaricWeight_add, isobaricWeight_single, ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- Every member `π ∈ L` occurs with strictly positive multiplicity in `ofIsobaricList L`. -/
theorem ofIsobaricList_pos_of_mem {L : List C} {π : C} (h : π ∈ L) :
    0 < ofIsobaricList L π := by
  classical
  rw [ofIsobaricList_apply]
  exact Int.natCast_pos.mpr (List.count_pos_iff.mpr h)

/-- An element `π ∉ L` has multiplicity `0` in `ofIsobaricList L`. -/
theorem ofIsobaricList_eq_zero_of_not_mem {L : List C} {π : C} (h : π ∉ L) :
    ofIsobaricList L π = 0 := by
  classical
  rw [ofIsobaricList_apply]
  exact Int.natCast_eq_zero.mpr (List.count_eq_zero.mpr h)

/-- Membership in `(ofIsobaricList L).support` coincides with list membership in `L`. -/
theorem mem_support_ofIsobaricList_iff {L : List C} {π : C} :
    π ∈ (ofIsobaricList L).support ↔ π ∈ L := by
  rw [Finsupp.mem_support_iff]
  constructor
  · intro hne
    by_contra hnot
    exact hne (ofIsobaricList_eq_zero_of_not_mem hnot)
  · exact fun hmem ↦ ne_of_gt (ofIsobaricList_pos_of_mem hmem)

/-- The finite support of `ofIsobaricList L` equals `L.toFinset`. -/
theorem support_ofIsobaricList [DecidableEq C] (L : List C) :
    (ofIsobaricList L).support = L.toFinset := by
  ext π
  rw [mem_support_ofIsobaricList_iff, List.mem_toFinset]

/-- `ofIsobaricList L` vanishes if and only if `L` is the empty list. -/
@[simp]
theorem ofIsobaricList_eq_zero_iff {L : List C} :
    ofIsobaricList L = 0 ↔ L = [] := by
  constructor
  · intro h
    have hlen : (L.length : ℤ) = 0 := by
      rw [← isobaricWeight_ofIsobaricList, h, isobaricWeight_zero]
    exact List.eq_nil_of_length_eq_zero (Int.natCast_eq_zero.mp hlen)
  · rintro rfl
    exact ofIsobaricList_nil

end VirtualCuspidalSums

/-! ### 2. Symmetric Bilinear Rankin–Selberg Pole-Order Pairing -/

section RankinPolePairing

variable {C : Type*}

/-- Symmetric `ℤ`-bilinear Rankin–Selberg pole-order pairing on `C →₀ ℤ`, constructed via the
universal free-module lift `Finsupp.llift` from coordinate evaluations `Finsupp.lapply`. -/
noncomputable def rankinPolePairing : (C →₀ ℤ) →ₗ[ℤ] (C →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.llift ((C →₀ ℤ) →ₗ[ℤ] ℤ) ℤ ℤ C fun π ↦ Finsupp.lapply (R := ℤ) (M := ℤ) π

/-- Pointwise unfolding of `AutomorphicForm.rankinPolePairing` as a `Finsupp.sum`. -/
theorem rankinPolePairing_apply (X Y : C →₀ ℤ) :
    rankinPolePairing X Y = X.sum fun π m ↦ m * Y π := by
  rw [rankinPolePairing, Finsupp.llift_apply, Finsupp.lift_apply, Finsupp.sum, Finsupp.sum]
  induction X.support using Finset.cons_induction with
  | empty => rfl
  | cons π s hπ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, LinearMap.add_apply, ih]
    rw [LinearMap.smul_apply, Finsupp.lapply_apply, smul_eq_mul]

/-- Left-support sum representation of `AutomorphicForm.rankinPolePairing`. -/
theorem rankinPolePairing_eq_sum_support_left (X Y : C →₀ ℤ) :
    rankinPolePairing X Y = ∑ π ∈ X.support, X π * Y π := rankinPolePairing_apply X Y

/-- Over any ambient `Finset` `S` containing `X.support`, `rankinPolePairing X Y` equals
`∑ π ∈ S, X π * Y π`. -/
theorem rankinPolePairing_eq_sum_finset {S : Finset C} (X Y : C →₀ ℤ) (hS : X.support ⊆ S) :
    rankinPolePairing X Y = ∑ π ∈ S, X π * Y π := by
  rw [rankinPolePairing_eq_sum_support_left]
  refine Finset.sum_subset hS fun π _ hnot ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]

/-- Union-of-supports symmetric sum formula for `AutomorphicForm.rankinPolePairing`. -/
theorem rankinPolePairing_eq_sum_union [DecidableEq C] (X Y : C →₀ ℤ) :
    rankinPolePairing X Y = ∑ π ∈ X.support ∪ Y.support, X π * Y π :=
  rankinPolePairing_eq_sum_finset X Y Finset.subset_union_left

/-- Pairing with a left basis multiple `Finsupp.single π a`. -/
theorem rankinPolePairing_single_left_mul (π : C) (a : ℤ) (Y : C →₀ ℤ) :
    rankinPolePairing (Finsupp.single π a) Y = a * Y π := by
  rw [rankinPolePairing_apply]
  exact Finsupp.sum_single_index (zero_mul (Y π))

/-- Pairing with a left unit cuspidal basis element `Finsupp.single π 1`. -/
theorem rankinPolePairing_single_left (π : C) (Y : C →₀ ℤ) :
    rankinPolePairing (Finsupp.single π 1) Y = Y π := by
  rw [rankinPolePairing_single_left_mul, one_mul]

/-- Orthonormal Kronecker-delta evaluation of `rankinPolePairing` on `Finsupp.single` pairs. -/
@[simp]
theorem rankinPolePairing_single_single [DecidableEq C] (π τ : C) (a b : ℤ) :
    rankinPolePairing (Finsupp.single π a) (Finsupp.single τ b) =
      if π = τ then a * b else 0 := by
  rw [rankinPolePairing_single_left_mul, Finsupp.single_apply]
  by_cases h : π = τ
  · subst h
    simp only [↓reduceIte]
  · have hne : τ ≠ π := Ne.symm h
    simp only [h, hne, ↓reduceIte, mul_zero]

/-- Diagonal evaluation of `rankinPolePairing` on `Finsupp.single π a` and `Finsupp.single π b`. -/
theorem rankinPolePairing_single_same (π : C) (a b : ℤ) :
    rankinPolePairing (Finsupp.single π a) (Finsupp.single π b) = a * b := by
  classical
  simp only [rankinPolePairing_single_single, ↓reduceIte]

/-- Orthogonality of distinct cuspidal basis multiples under `rankinPolePairing`. -/
theorem rankinPolePairing_single_of_ne {π τ : C} (h : π ≠ τ) (a b : ℤ) :
    rankinPolePairing (Finsupp.single π a) (Finsupp.single τ b) = 0 := by
  classical
  simp only [rankinPolePairing_single_single, h, ↓reduceIte]

/-- Symmetry of the Rankin–Selberg pole-order pairing: `⟨X, Y⟩ = ⟨Y, X⟩`. -/
theorem rankinPolePairing_comm (X Y : C →₀ ℤ) :
    rankinPolePairing X Y = rankinPolePairing Y X := by
  classical
  rw [rankinPolePairing_eq_sum_union, rankinPolePairing_eq_sum_union, Finset.union_comm]
  exact Finset.sum_congr rfl fun π _ ↦ mul_comm (X π) (Y π)

/-- Right-support sum representation of `AutomorphicForm.rankinPolePairing`. -/
theorem rankinPolePairing_eq_sum_support_right (X Y : C →₀ ℤ) :
    rankinPolePairing X Y = ∑ π ∈ Y.support, X π * Y π := by
  rw [rankinPolePairing_comm, rankinPolePairing_eq_sum_support_left]
  exact Finset.sum_congr rfl fun π _ ↦ mul_comm (Y π) (X π)

/-- Pairing with a right basis multiple `Finsupp.single τ b`. -/
theorem rankinPolePairing_single_right_mul (X : C →₀ ℤ) (τ : C) (b : ℤ) :
    rankinPolePairing X (Finsupp.single τ b) = X τ * b := by
  rw [rankinPolePairing_comm, rankinPolePairing_single_left_mul, mul_comm]

/-- Probing `X` against a unit cuspidal basis element `Finsupp.single τ 1` extracts `X τ`. -/
@[simp]
theorem rankinPolePairing_single_right (X : C →₀ ℤ) (τ : C) :
    rankinPolePairing X (Finsupp.single τ 1) = X τ := by
  rw [rankinPolePairing_single_right_mul, mul_one]

/-- Left additivity of `AutomorphicForm.rankinPolePairing`. -/
theorem rankinPolePairing_add_left (X₁ X₂ Y : C →₀ ℤ) :
    rankinPolePairing (X₁ + X₂) Y = rankinPolePairing X₁ Y + rankinPolePairing X₂ Y := by
  rw [map_add, LinearMap.add_apply]

/-- Right additivity of `AutomorphicForm.rankinPolePairing`. -/
theorem rankinPolePairing_add_right (X Y₁ Y₂ : C →₀ ℤ) :
    rankinPolePairing X (Y₁ + Y₂) = rankinPolePairing X Y₁ + rankinPolePairing X Y₂ :=
  map_add (rankinPolePairing X) Y₁ Y₂

/-- Left scalar linearity of `AutomorphicForm.rankinPolePairing`. -/
theorem rankinPolePairing_smul_left (c : ℤ) (X Y : C →₀ ℤ) :
    rankinPolePairing (c • X) Y = c * rankinPolePairing X Y := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Right scalar linearity of `AutomorphicForm.rankinPolePairing`. -/
theorem rankinPolePairing_smul_right (c : ℤ) (X Y : C →₀ ℤ) :
    rankinPolePairing X (c • Y) = c * rankinPolePairing X Y := by rw [map_smul, smul_eq_mul]

/-- Left subtraction linearity of `AutomorphicForm.rankinPolePairing`. -/
theorem rankinPolePairing_sub_left (X₁ X₂ Y : C →₀ ℤ) :
    rankinPolePairing (X₁ - X₂) Y = rankinPolePairing X₁ Y - rankinPolePairing X₂ Y := by
  rw [map_sub, LinearMap.sub_apply]

/-- Right subtraction linearity of `AutomorphicForm.rankinPolePairing`. -/
theorem rankinPolePairing_sub_right (X Y₁ Y₂ : C →₀ ℤ) :
    rankinPolePairing X (Y₁ - Y₂) = rankinPolePairing X Y₁ - rankinPolePairing X Y₂ :=
  map_sub (rankinPolePairing X) Y₁ Y₂

end RankinPolePairing

/-! ### 3. Positivity, Norm-Square, Non-Degeneracy, and Cauchy–Schwarz -/

section PositivityAndCauchySchwarz

variable {C : Type*}

/-- Self-pairing under `rankinPolePairing` equals the `ℓ²` norm-square `X.sum fun _ m ↦ m ^ 2`. -/
theorem rankinPolePairing_self_eq_sum_sq (X : C →₀ ℤ) :
    rankinPolePairing X X = X.sum fun _ m ↦ m ^ 2 := by
  rw [rankinPolePairing_apply, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  ring

/-- Explicit support sum-of-squares formula for `rankinPolePairing X X`. -/
theorem rankinPolePairing_self_eq_sum_support_sq (X : C →₀ ℤ) :
    rankinPolePairing X X = ∑ π ∈ X.support, (X π) ^ 2 :=
  rankinPolePairing_self_eq_sum_sq X

/-- Positive semi-definiteness of `rankinPolePairing X X` over `ℤ`. -/
theorem rankinPolePairing_self_nonneg (X : C →₀ ℤ) :
    0 ≤ rankinPolePairing X X := by
  rw [rankinPolePairing_self_eq_sum_support_sq]
  exact Finset.sum_nonneg fun π _ ↦ sq_nonneg (X π)

/-- Each individual multiplicity square `(X π) ^ 2` is bounded above by `rankinPolePairing X X`. -/
theorem sq_apply_le_rankinPolePairing_self (X : C →₀ ℤ) (π : C) :
    (X π) ^ 2 ≤ rankinPolePairing X X := by
  rw [rankinPolePairing_self_eq_sum_support_sq]
  by_cases hπ : π ∈ X.support
  · exact Finset.single_le_sum (fun τ _ ↦ sq_nonneg (X τ)) hπ
  · rw [Finsupp.notMem_support_iff.mp hπ]
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      Finset.sum_nonneg fun τ (_ : τ ∈ X.support) ↦ sq_nonneg (X τ)

/-- Strict definiteness of `rankinPolePairing`: `rankinPolePairing X X = 0 ↔ X = 0`. -/
@[simp]
theorem rankinPolePairing_self_eq_zero_iff {X : C →₀ ℤ} :
    rankinPolePairing X X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext π
    have hle : (X π) ^ 2 ≤ 0 := by
      rw [← h]
      exact sq_apply_le_rankinPolePairing_self X π
    have hsq : (X π) ^ 2 = 0 := le_antisymm hle (sq_nonneg (X π))
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl
    simp only [map_zero]

/-- Strict positivity characterization: `0 < rankinPolePairing X X ↔ X ≠ 0`. -/
theorem rankinPolePairing_self_pos_iff {X : C →₀ ℤ} :
    0 < rankinPolePairing X X ↔ X ≠ 0 := by
  rw [lt_iff_le_and_ne]
  simp only [rankinPolePairing_self_nonneg, true_and, ne_eq, eq_comm (a := (0 : ℤ)),
    rankinPolePairing_self_eq_zero_iff]

/-- Two effective virtual cuspidal sums have non-negative Rankin–Selberg pairing. -/
theorem rankinPolePairing_nonneg_of_isEffectiveIsobaric {X Y : C →₀ ℤ}
    (hX : IsEffectiveIsobaric X) (hY : IsEffectiveIsobaric Y) :
    0 ≤ rankinPolePairing X Y := by
  rw [rankinPolePairing_eq_sum_support_left]
  exact Finset.sum_nonneg fun π _ ↦ mul_nonneg (hX π) (hY π)

/-- Vanishing against every cuspidal basis probe `Finsupp.single τ 1` forces `X = 0`. -/
theorem rankinPolePairing_eq_zero_of_forall_single {X : C →₀ ℤ}
    (h : ∀ τ : C, rankinPolePairing X (Finsupp.single τ 1) = 0) :
    X = 0 := by
  ext τ
  simpa only [rankinPolePairing_single_right, Finsupp.coe_zero, Pi.zero_apply] using h τ

/-- Separating cuspidal basis probes: two virtual cuspidal sums agree if and only if they have the
same pairing against `Finsupp.single τ 1` for every `τ : C`. -/
theorem forall_rankinPolePairing_single_eq_iff {X Y : C →₀ ℤ} :
    (∀ τ : C, rankinPolePairing X (Finsupp.single τ 1) =
      rankinPolePairing Y (Finsupp.single τ 1)) ↔ X = Y := by
  constructor
  · intro h
    ext τ
    simpa only [rankinPolePairing_single_right] using h τ
  · rintro rfl _
    rfl

/-- Non-degeneracy across all test elements `Z : C →₀ ℤ`. -/
theorem forall_rankinPolePairing_eq_iff {X Y : C →₀ ℤ} :
    (∀ Z : C →₀ ℤ, rankinPolePairing X Z = rankinPolePairing Y Z) ↔ X = Y := by
  constructor
  · intro h
    exact forall_rankinPolePairing_single_eq_iff.mp fun τ ↦ h (Finsupp.single τ 1)
  · rintro rfl _
    rfl

/-- Injectivity of the linear embedding `rankinPolePairing : (C →₀ ℤ) →ₗ[ℤ] (C →₀ ℤ) →ₗ[ℤ] ℤ`. -/
theorem rankinPolePairing_injective :
    Function.Injective (rankinPolePairing (C := C)) := by
  intro X Y hXY
  exact forall_rankinPolePairing_single_eq_iff.mp fun τ ↦
    LinearMap.congr_fun hXY (Finsupp.single τ 1)

/-- Polarization identity for `rankinPolePairing (X + Y) (X + Y)`. -/
theorem rankinPolePairing_add_self (X Y : C →₀ ℤ) :
    rankinPolePairing (X + Y) (X + Y) =
      rankinPolePairing X X + 2 * rankinPolePairing X Y + rankinPolePairing Y Y := by
  rw [rankinPolePairing_add_left, rankinPolePairing_add_right, rankinPolePairing_add_right]
  rw [rankinPolePairing_comm Y X]
  ring

/-- Polarization identity for `rankinPolePairing (X - Y) (X - Y)`. -/
theorem rankinPolePairing_sub_self (X Y : C →₀ ℤ) :
    rankinPolePairing (X - Y) (X - Y) =
      rankinPolePairing X X - 2 * rankinPolePairing X Y + rankinPolePairing Y Y := by
  rw [rankinPolePairing_sub_left, rankinPolePairing_sub_right, rankinPolePairing_sub_right]
  rw [rankinPolePairing_comm Y X]
  ring

/-- Norm-square distance characterization of equality: `⟨X - Y, X - Y⟩ = 0 ↔ X = Y`. -/
theorem rankinPolePairing_sub_self_eq_zero_iff {X Y : C →₀ ℤ} :
    rankinPolePairing (X - Y) (X - Y) = 0 ↔ X = Y := by
  rw [rankinPolePairing_self_eq_zero_iff, sub_eq_zero]

/-- Exact Lagrange sum-of-squares identity for `rankinPolePairing` over any `Finset` `S` containing
both `X.support` and `Y.support`. -/
theorem two_mul_rankinPolePairing_self_mul_sub_sq {S : Finset C} (X Y : C →₀ ℤ)
    (hX : X.support ⊆ S) (hY : Y.support ⊆ S) :
    2 * (rankinPolePairing X X * rankinPolePairing Y Y - (rankinPolePairing X Y) ^ 2) =
      ∑ π ∈ S, ∑ τ ∈ S, (X π * Y τ - X τ * Y π) ^ 2 := by
  have hXX : rankinPolePairing X X = ∑ π ∈ S, (X π) ^ 2 := by
    rw [rankinPolePairing_eq_sum_finset X X hX]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    ring
  have hYY : rankinPolePairing Y Y = ∑ τ ∈ S, (Y τ) ^ 2 := by
    rw [rankinPolePairing_eq_sum_finset Y Y hY]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    ring
  have hXY : rankinPolePairing X Y = ∑ π ∈ S, X π * Y π :=
    rankinPolePairing_eq_sum_finset X Y hX
  have hexp :
      ∑ π ∈ S, ∑ τ ∈ S, (X π * Y τ - X τ * Y π) ^ 2 =
        ∑ π ∈ S, ∑ τ ∈ S,
          ((X π) ^ 2 * (Y τ) ^ 2 + (X τ) ^ 2 * (Y π) ^ 2 -
            2 * ((X π * Y π) * (X τ * Y τ))) := by
    refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    ring
  rw [hexp]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← hXX, ← hYY, ← hXY]
  ring

/-- Unconditional Cauchy–Schwarz inequality for `AutomorphicForm.rankinPolePairing`. -/
theorem rankinPolePairing_sq_le (X Y : C →₀ ℤ) :
    (rankinPolePairing X Y) ^ 2 ≤ rankinPolePairing X X * rankinPolePairing Y Y := by
  classical
  let S : Finset C := X.support ∪ Y.support
  have hnonneg : 0 ≤ ∑ π ∈ S, ∑ τ ∈ S, (X π * Y τ - X τ * Y π) ^ 2 :=
    Finset.sum_nonneg fun π _ ↦ Finset.sum_nonneg fun τ _ ↦ sq_nonneg _
  have hlag :=
    two_mul_rankinPolePairing_self_mul_sub_sq X Y
      (Finset.subset_union_left (s₁ := X.support) (s₂ := Y.support))
      (Finset.subset_union_right (s₁ := X.support) (s₂ := Y.support))
  linarith

/-- Equality holds in Cauchy–Schwarz for `rankinPolePairing` if and only if the multiplicity
vectors of `X` and `Y` are pointwise proportional (`∀ π τ, X π * Y τ = X τ * Y π`). -/
theorem rankinPolePairing_sq_eq_iff {X Y : C →₀ ℤ} :
    (rankinPolePairing X Y) ^ 2 = rankinPolePairing X X * rankinPolePairing Y Y ↔
      ∀ π τ : C, X π * Y τ = X τ * Y π := by
  classical
  let S : Finset C := X.support ∪ Y.support
  have hlag :=
    two_mul_rankinPolePairing_self_mul_sub_sq X Y
      (Finset.subset_union_left (s₁ := X.support) (s₂ := Y.support))
      (Finset.subset_union_right (s₁ := X.support) (s₂ := Y.support))
  constructor
  · intro hEq π τ
    by_cases hπ : π ∈ S
    · by_cases hτ : τ ∈ S
      · have hsum_zero : ∑ a ∈ S, ∑ b ∈ S, (X a * Y b - X b * Y a) ^ 2 = 0 := by
          linarith
        have houter :
            ∀ a ∈ S, ∑ b ∈ S, (X a * Y b - X b * Y a) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
            Finset.sum_nonneg fun b _ ↦ sq_nonneg _).mp hsum_zero
        have hinner :
            ∀ b ∈ S, (X π * Y b - X b * Y π) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).mp (houter π hπ)
        have hsq : (X π * Y τ - X τ * Y π) ^ 2 = 0 := hinner τ hτ
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      · have hXτ : X τ = 0 :=
          Finsupp.notMem_support_iff.mp fun hm ↦ hτ (Finset.mem_union_left _ hm)
        have hYτ : Y τ = 0 :=
          Finsupp.notMem_support_iff.mp fun hm ↦ hτ (Finset.mem_union_right _ hm)
        rw [hXτ, hYτ, mul_zero, zero_mul]
    · have hXπ : X π = 0 :=
        Finsupp.notMem_support_iff.mp fun hm ↦ hπ (Finset.mem_union_left _ hm)
      have hYπ : Y π = 0 :=
        Finsupp.notMem_support_iff.mp fun hm ↦ hπ (Finset.mem_union_right _ hm)
      rw [hXπ, hYπ, zero_mul, mul_zero]
  · intro hprop
    have hsum_zero : ∑ π ∈ S, ∑ τ ∈ S, (X π * Y τ - X τ * Y π) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun π _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
      rw [hprop π τ, sub_self, sq, zero_mul]
    linarith

end PositivityAndCauchySchwarz

/-! ### 4. Analytic Cuspidality and Multiplicity-Free Criteria -/

section CuspidalityAndMultiplicityFree

variable {C : Type*}

private lemma int_mul_sub_one_nonneg (m : ℤ) : 0 ≤ m * (m - 1) := by
  by_cases hm : m ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos hm (by omega)
  · exact mul_nonneg (by omega) (by omega)

private lemma int_mul_sub_one_eq_zero_iff (m : ℤ) :
    m * (m - 1) = 0 ↔ m = 0 ∨ m = 1 := by
  rw [mul_eq_zero, sub_eq_zero]

/-- Quadratic excess identity: `⟨X, X⟩ - wt(X) = ∑ π ∈ X.support, X π * (X π - 1)`. -/
theorem rankinPolePairing_self_sub_isobaricWeight (X : C →₀ ℤ) :
    rankinPolePairing X X - isobaricWeight X = X.sum fun _ m ↦ m * (m - 1) := by
  rw [rankinPolePairing_self_eq_sum_support_sq, isobaricWeight_def, Finsupp.sum, Finsupp.sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  ring

/-- Unconditional integer weight bound: `isobaricWeight X ≤ rankinPolePairing X X` for every
`X : C →₀ ℤ`. -/
theorem isobaricWeight_le_rankinPolePairing_self (X : C →₀ ℤ) :
    isobaricWeight X ≤ rankinPolePairing X X := by
  have hsub : 0 ≤ rankinPolePairing X X - isobaricWeight X := by
    rw [rankinPolePairing_self_sub_isobaricWeight, Finsupp.sum]
    exact Finset.sum_nonneg fun _ _ ↦ int_mul_sub_one_nonneg _
  linarith

/-- Weight bound for effective virtual cuspidal sums: `isobaricWeight X ≤ rankinPolePairing X X`. -/
theorem isobaricWeight_le_rankinPolePairing_self_of_isEffectiveIsobaric {X : C →₀ ℤ}
    (hX : IsEffectiveIsobaric X) :
    isobaricWeight X ≤ rankinPolePairing X X := by
  rw [isobaricWeight_def, rankinPolePairing_self_eq_sum_support_sq, Finsupp.sum]
  refine Finset.sum_le_sum fun π hπ ↦ ?_
  have hne : X π ≠ 0 := Finsupp.mem_support_iff.mp hπ
  have hpos : 0 < X π := lt_of_le_of_ne (hX π) hne.symm
  have hone : 1 ≤ X π := Int.add_one_le_iff.mpr hpos
  simpa only [sq] using le_mul_of_one_le_right (hX π) hone

/-- Over `ℤ`, self-pairing `1` characterizes signed cuspidal basis elements `± e_π`. -/
theorem rankinPolePairing_self_eq_one_iff_signed {X : C →₀ ℤ} :
    rankinPolePairing X X = 1 ↔
      ∃ π : C, X = Finsupp.single π 1 ∨ X = Finsupp.single π (-1) := by
  constructor
  · intro h1
    have hne : X ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h1
      omega
    obtain ⟨π, hπ⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hπ_ne : X π ≠ 0 := Finsupp.mem_support_iff.mp hπ
    have hsq_pos : 1 ≤ (X π) ^ 2 := by
      have hpos : 0 < (X π) ^ 2 := sq_pos_of_ne_zero hπ_ne
      omega
    have hsq_le : (X π) ^ 2 ≤ 1 := by
      rw [← h1]
      exact sq_apply_le_rankinPolePairing_self X π
    have hsq_eq : (X π) ^ 2 = 1 := le_antisymm hsq_le hsq_pos
    have hrest : ∀ τ : C, τ ≠ π → X τ = 0 := by
      intro τ hτ
      by_contra hτ_ne
      have hτ_mem : τ ∈ X.support := Finsupp.mem_support_iff.mpr hτ_ne
      classical
      have hpair_sub : ({π, τ} : Finset C) ⊆ X.support := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hπ
        · rw [Finset.mem_singleton.mp hz']
          exact hτ_mem
      have htwo : 2 ≤ rankinPolePairing X X := by
        rw [rankinPolePairing_self_eq_sum_support_sq]
        have hsum_pair :
            ∑ z ∈ ({π, τ} : Finset C), (X z) ^ 2 = (X π) ^ 2 + (X τ) ^ 2 :=
          Finset.sum_pair hτ.symm
        have hle_sum :
            ∑ z ∈ ({π, τ} : Finset C), (X z) ^ 2 ≤ ∑ z ∈ X.support, (X z) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun z _ _ ↦ sq_nonneg (X z)
        have hτ_sq : 1 ≤ (X τ) ^ 2 := by
          have hp : 0 < (X τ) ^ 2 := sq_pos_of_ne_zero hτ_ne
          omega
        linarith
      linarith
    have hval : X π = 1 ∨ X π = -1 := sq_eq_one_iff.mp hsq_eq
    refine ⟨π, ?_⟩
    rcases hval with hp1 | hm1
    · left
      ext τ
      by_cases hEq : τ = π
      · subst hEq
        rw [hp1, Finsupp.single_eq_same]
      · rw [hrest τ hEq, Finsupp.single_eq_of_ne hEq]
    · right
      ext τ
      by_cases hEq : τ = π
      · subst hEq
        rw [hm1, Finsupp.single_eq_same]
      · rw [hrest τ hEq, Finsupp.single_eq_of_ne hEq]
  · rintro ⟨π, rfl | rfl⟩
    · rw [rankinPolePairing_single_same]
      ring
    · rw [rankinPolePairing_single_same]
      ring

/-- **Jacquet–Shalika Analytic Cuspidality Criterion**: for an effective virtual cuspidal sum `X`,
the self-Rankin–Selberg pole order equals `1` if and only if `X = Finsupp.single π 1` is a single
cuspidal constituent of multiplicity `1`. -/
theorem rankinPolePairing_self_eq_one_iff {X : C →₀ ℤ} (hX : IsEffectiveIsobaric X) :
    rankinPolePairing X X = 1 ↔ ∃ π : C, X = Finsupp.single π 1 := by
  constructor
  · intro h1
    rcases rankinPolePairing_self_eq_one_iff_signed.mp h1 with ⟨π, hpos | hneg⟩
    · exact ⟨π, hpos⟩
    · exfalso
      have h0 : 0 ≤ X π := hX π
      rw [hneg, Finsupp.single_eq_same] at h0
      omega
  · rintro ⟨π, rfl⟩
    rw [rankinPolePairing_single_same]
    ring

/-- List form of the Jacquet–Shalika cuspidality criterion: an isobaric list `L` has self-pairing
`1` if and only if `L = [π]` is a singleton cuspidal constituent. -/
theorem rankinPolePairing_ofIsobaricList_self_eq_one_iff {L : List C} :
    rankinPolePairing (ofIsobaricList L) (ofIsobaricList L) = 1 ↔ ∃ π : C, L = [π] := by
  constructor
  · intro h1
    obtain ⟨π, hπ⟩ :=
      (rankinPolePairing_self_eq_one_iff (isEffectiveIsobaric_ofIsobaricList L)).mp h1
    have hlen : L.length = 1 := by
      have hw : isobaricWeight (ofIsobaricList L) = isobaricWeight (Finsupp.single π 1) :=
        congrArg isobaricWeight hπ
      rw [isobaricWeight_ofIsobaricList, isobaricWeight_single] at hw
      omega
    obtain ⟨τ, rfl⟩ := List.length_eq_one_iff.mp hlen
    rw [ofIsobaricList_singleton] at hπ
    have hτ : τ = π := by
      by_contra hne
      have hval : (Finsupp.single τ (1 : ℤ)) τ = (Finsupp.single π (1 : ℤ)) τ :=
        congrFun (congrArg DFunLike.coe hπ) τ
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hval
      omega
    exact ⟨π, by rw [hτ]⟩
  · rintro ⟨π, rfl⟩
    rw [ofIsobaricList_singleton, rankinPolePairing_single_same]
    ring

/-- **Multiplicity-Free Criterion (Virtual Form)**: `rankinPolePairing X X = isobaricWeight X` holds
if and only if every multiplicity `X π` lies in `{0, 1}`. -/
theorem rankinPolePairing_self_eq_isobaricWeight_iff {X : C →₀ ℤ} :
    rankinPolePairing X X = isobaricWeight X ↔ ∀ π : C, X π = 0 ∨ X π = 1 := by
  have hexcess := rankinPolePairing_self_sub_isobaricWeight X
  constructor
  · intro hEq π
    have hzero : X.sum (fun _ m ↦ m * (m - 1)) = 0 := by
      linarith
    rw [Finsupp.sum] at hzero
    have hall : ∀ τ ∈ X.support, X τ * (X τ - 1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦ int_mul_sub_one_nonneg (X τ)).mp hzero
    by_cases hπ : π ∈ X.support
    · exact (int_mul_sub_one_eq_zero_iff (X π)).mp (hall π hπ)
    · exact Or.inl (Finsupp.notMem_support_iff.mp hπ)
  · intro h01
    have hzero : X.sum (fun _ m ↦ m * (m - 1)) = 0 := by
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun π _ ↦ ?_
      exact (int_mul_sub_one_eq_zero_iff (X π)).mpr (h01 π)
    linarith

/-- **Multiplicity-Free Criterion (Effective Form)**: for an effective virtual cuspidal sum `X`,
`rankinPolePairing X X = isobaricWeight X` holds if and only if every multiplicity `X π` is `0` or
`1`. -/
theorem rankinPolePairing_self_eq_isobaricWeight_iff_of_isEffectiveIsobaric {X : C →₀ ℤ}
    (hX : IsEffectiveIsobaric X) :
    rankinPolePairing X X = isobaricWeight X ↔ ∀ π : C, X π = 0 ∨ X π = 1 := by
  constructor
  · intro hEq π
    rcases lt_or_eq_of_le (hX π) with hpos | hzero
    · right
      have hπ : π ∈ X.support := Finsupp.mem_support_iff.mpr (ne_of_gt hpos)
      have hone : 1 ≤ X π := Int.add_one_le_iff.mpr hpos
      have hsum :
          ∑ τ ∈ X.support, ((X τ) ^ 2 - X τ) = 0 := by
        have hw : ∑ τ ∈ X.support, X τ = isobaricWeight X := rfl
        rw [Finset.sum_sub_distrib, ← rankinPolePairing_self_eq_sum_support_sq, hw, hEq, sub_self]
      have hterm_nonneg : ∀ τ ∈ X.support, 0 ≤ (X τ) ^ 2 - X τ := by
        intro τ hτ
        have hτ_pos : 0 < X τ :=
          lt_of_le_of_ne (hX τ) (Finsupp.mem_support_iff.mp hτ).symm
        have hτ_one : 1 ≤ X τ := Int.add_one_le_iff.mpr hτ_pos
        have hle := le_mul_of_one_le_right (hX τ) hτ_one
        linarith
      have hπ_zero : (X π) ^ 2 - X π = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum π hπ
      have hmul : X π * (X π - 1) = 0 := by
        linarith
      rcases mul_eq_zero.mp hmul with hz | h1
      · omega
      · omega
    · exact Or.inl hzero.symm
  · exact rankinPolePairing_self_eq_isobaricWeight_iff.mpr

/-- **Multiplicity-Free Criterion (List Form)**: an isobaric list `L` satisfies
`rankinPolePairing (ofIsobaricList L) (ofIsobaricList L) = L.length` if and only if `L.Nodup`. -/
theorem rankinPolePairing_ofIsobaricList_self_eq_length_iff_nodup {L : List C} :
    rankinPolePairing (ofIsobaricList L) (ofIsobaricList L) = (L.length : ℤ) ↔ L.Nodup := by
  classical
  rw [← isobaricWeight_ofIsobaricList, rankinPolePairing_self_eq_isobaricWeight_iff]
  rw [List.nodup_iff_count_le_one]
  constructor
  · intro h π
    have hπ := h π
    rw [ofIsobaricList_apply] at hπ
    rcases hπ with h0 | h1
    · omega
    · omega
  · intro h π
    rw [ofIsobaricList_apply]
    have hπ : L.count π ≤ 1 := h π
    omega

end CuspidalityAndMultiplicityFree

/-! ### 5. List Permutation Uniqueness and Abstract `AnalyticRankinPoleHom` -/

section IsobaricUniquenessAndPoleHom

variable {C : Type*}

/-- Probing `ofIsobaricList L` against `Finsupp.single τ 1` recovers the integer occurrence count
`(L.count τ : ℤ)`. -/
theorem rankinPolePairing_ofIsobaricList_single [DecidableEq C] (L : List C) (τ : C) :
    rankinPolePairing (ofIsobaricList L) (Finsupp.single τ 1) = (L.count τ : ℤ) := by
  rw [rankinPolePairing_single_right, ofIsobaricList_apply]

/-- Explicit bilinear multiplicity formula for `rankinPolePairing` on two isobaric lists. -/
theorem rankinPolePairing_ofIsobaricList_ofIsobaricList [DecidableEq C] (L₁ L₂ : List C) :
    rankinPolePairing (ofIsobaricList L₁) (ofIsobaricList L₂) =
      ∑ π ∈ L₁.toFinset ∪ L₂.toFinset, (L₁.count π : ℤ) * (L₂.count π : ℤ) := by
  rw [rankinPolePairing_eq_sum_union, support_ofIsobaricList, support_ofIsobaricList]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [ofIsobaricList_apply, ofIsobaricList_apply]

/-- Two isobaric lists define the same element of `C →₀ ℤ` if and only if they are permutations of
each other. -/
theorem ofIsobaricList_eq_iff_perm {L₁ L₂ : List C} :
    ofIsobaricList L₁ = ofIsobaricList L₂ ↔ L₁.Perm L₂ := by
  constructor
  · intro h
    classical
    rw [List.perm_iff_count]
    intro π
    have hπ : ofIsobaricList L₁ π = ofIsobaricList L₂ π :=
      congrFun (congrArg DFunLike.coe h) π
    rw [ofIsobaricList_apply, ofIsobaricList_apply] at hπ
    exact Int.ofNat.inj hπ
  · exact ofIsobaricList_perm

/-- **List Permutation Uniqueness via `rankinPolePairing`**: two isobaric lists `L₁` and `L₂` are
permutations of one another if and only if they have identical Rankin–Selberg pairings against every
cuspidal basis probe `Finsupp.single τ 1`. -/
theorem forall_rankinPolePairing_ofIsobaricList_single_eq_iff_perm {L₁ L₂ : List C} :
    (∀ τ : C,
      rankinPolePairing (ofIsobaricList L₁) (Finsupp.single τ 1) =
        rankinPolePairing (ofIsobaricList L₂) (Finsupp.single τ 1)) ↔
      L₁.Perm L₂ := by
  rw [forall_rankinPolePairing_single_eq_iff, ofIsobaricList_eq_iff_perm]

/-- Abstract analytic Rankin–Selberg pole-order homomorphism on `C`, packaging the order of pole at
`s = 1` of twisted partial Rankin–Selberg `L`-functions `L^S(s, (⊞_{π ∈ L} π) × τ̃)` via empty
normalization, cuspidal simple-pole dichotomy at `s = 1`, and Euler-product append additivity. -/
structure AnalyticRankinPoleHom (C : Type*) [DecidableEq C] where
  /-- Analytic pole-order functional `(L, τ) ↦ -ord_{s=1} L^S(s, (⊞_{π ∈ L} π) × τ̃)`. -/
  poleOrder : List C → C → ℤ
  /-- Trivial empty isobaric sum has pole order `0` at `s = 1` against every cuspidal twist `τ`. -/
  poleOrder_nil : ∀ τ : C, poleOrder [] τ = 0
  /-- Cuspidal Rankin–Selberg simple-pole dichotomy at `s = 1`: `L^S(s, π × τ̃)` has a simple pole
  at `s = 1` when `π = τ` and is holomorphic non-vanishing at `s = 1` when `π ≠ τ`. -/
  poleOrder_singleton : ∀ π τ : C, poleOrder [π] τ = if π = τ then 1 else 0
  /-- Additivity of pole orders across the Euler-product factorization
  `L^S(s, (Π₁ ⊞ Π₂) × τ̃) = L^S(s, Π₁ × τ̃) · L^S(s, Π₂ × τ̃)`. -/
  poleOrder_append : ∀ (L₁ L₂ : List C) (τ : C),
    poleOrder (L₁ ++ L₂) τ = poleOrder L₁ τ + poleOrder L₂ τ

/-- Canonical analytic Rankin–Selberg pole-order homomorphism induced by `rankinPolePairing` on
`ofIsobaricList`. -/
noncomputable def canonicalRankinPoleHom (C : Type*) [DecidableEq C] :
    AnalyticRankinPoleHom C where
  poleOrder L τ := rankinPolePairing (ofIsobaricList L) (Finsupp.single τ 1)
  poleOrder_nil τ := by rw [ofIsobaricList_nil, map_zero, LinearMap.zero_apply]
  poleOrder_singleton π τ := by
    simp only [ofIsobaricList_singleton, rankinPolePairing_single_single, mul_one]
  poleOrder_append L₁ L₂ τ := by rw [ofIsobaricList_append, rankinPolePairing_add_left]

section DecidablePoleOrder

variable [DecidableEq C]

/-- Simp normalization on the empty list for `AnalyticRankinPoleHom.poleOrder`. -/
@[simp]
theorem poleOrder_nil_apply (D : AnalyticRankinPoleHom C) (τ : C) : D.poleOrder [] τ = 0 :=
  D.poleOrder_nil τ

/-- Simp normalization on a singleton cuspidal list for `AnalyticRankinPoleHom.poleOrder`. -/
@[simp]
theorem poleOrder_singleton_apply (D : AnalyticRankinPoleHom C) (π τ : C) :
    D.poleOrder [π] τ = if π = τ then 1 else 0 := D.poleOrder_singleton π τ

/-- Cons-step evaluation of `D.poleOrder (π :: L) τ`. -/
theorem poleOrder_cons (D : AnalyticRankinPoleHom C) (π : C) (L : List C) (τ : C) :
    D.poleOrder (π :: L) τ = (if π = τ then 1 else 0) + D.poleOrder L τ := by
  have hcons : π :: L = [π] ++ L := rfl
  rw [hcons, D.poleOrder_append, D.poleOrder_singleton]

/-- Every analytic Rankin–Selberg pole-order datum coincides on all lists and twists with
`rankinPolePairing (ofIsobaricList L) (Finsupp.single τ 1)`. -/
theorem poleOrder_eq_rankinPolePairing (D : AnalyticRankinPoleHom C) (L : List C) (τ : C) :
    D.poleOrder L τ = rankinPolePairing (ofIsobaricList L) (Finsupp.single τ 1) := by
  induction L with
  | nil => rw [poleOrder_nil_apply, ofIsobaricList_nil, map_zero, LinearMap.zero_apply]
  | cons π L ih =>
    rw [poleOrder_cons, ih, ofIsobaricList_cons, rankinPolePairing_add_left]
    rw [rankinPolePairing_single_single, mul_one]

/-- Every analytic Rankin–Selberg pole-order datum evaluates `D.poleOrder L τ` to
`(L.count τ : ℤ)`. -/
theorem poleOrder_eq_count (D : AnalyticRankinPoleHom C) (L : List C) (τ : C) :
    D.poleOrder L τ = (L.count τ : ℤ) := by
  rw [poleOrder_eq_rankinPolePairing, rankinPolePairing_ofIsobaricList_single]

/-- Extensional uniqueness of `AnalyticRankinPoleHom C`: the three Rankin–Selberg pole axioms
uniquely determine the functional `poleOrder`. -/
theorem analyticRankinPoleHom_ext (D₁ D₂ : AnalyticRankinPoleHom C) : D₁ = D₂ := by
  cases D₁ with
  | mk p₁ n₁ s₁ a₁ =>
    cases D₂ with
    | mk p₂ n₂ s₂ a₂ =>
      simp only [AnalyticRankinPoleHom.mk.injEq]
      funext L τ
      have h₁ := poleOrder_eq_count ⟨p₁, n₁, s₁, a₁⟩ L τ
      have h₂ := poleOrder_eq_count ⟨p₂, n₂, s₂, a₂⟩ L τ
      exact h₁.trans h₂.symm

/-- Non-negativity of analytic Rankin–Selberg pole orders at `s = 1` on isobaric sums of unitary
cuspidal representations (holomorphicity away from `s = 1` poles). -/
theorem poleOrder_nonneg (D : AnalyticRankinPoleHom C) (L : List C) (τ : C) :
    0 ≤ D.poleOrder L τ := by
  rw [poleOrder_eq_count]
  exact Nat.cast_nonneg (L.count τ)

/-- Strict pole detection: `0 < D.poleOrder L τ` holds if and only if `τ ∈ L`. -/
theorem poleOrder_pos_iff_mem (D : AnalyticRankinPoleHom C) {L : List C} {τ : C} :
    0 < D.poleOrder L τ ↔ τ ∈ L := by
  rw [poleOrder_eq_count, Int.natCast_pos, List.count_pos_iff]

/-- Holomorphy at `s = 1` (`D.poleOrder L τ = 0`) holds if and only if `τ ∉ L`. -/
theorem poleOrder_eq_zero_iff_not_mem (D : AnalyticRankinPoleHom C) {L : List C} {τ : C} :
    D.poleOrder L τ = 0 ↔ τ ∉ L := by
  rw [poleOrder_eq_count, Int.natCast_eq_zero, List.count_eq_zero]

/-- Permutation invariance of analytic pole orders across reordered isobaric sums. -/
theorem poleOrder_perm (D : AnalyticRankinPoleHom C) {L₁ L₂ : List C}
    (h : L₁.Perm L₂) (τ : C) :
    D.poleOrder L₁ τ = D.poleOrder L₂ τ := by
  rw [poleOrder_eq_rankinPolePairing, poleOrder_eq_rankinPolePairing, ofIsobaricList_perm h]

/-- **Isobaric Decomposition Uniqueness (Jacquet–Shalika Part II, §4, Theorem 4.4)**: two isobaric
sums `L₁` and `L₂` have identical twisted Rankin–Selberg pole orders at `s = 1` across all cuspidal
probes `τ : C` if and only if `L₁.Perm L₂`. -/
theorem isobaric_decomposition_uniqueness (D : AnalyticRankinPoleHom C) {L₁ L₂ : List C} :
    (∀ τ : C, D.poleOrder L₁ τ = D.poleOrder L₂ τ) ↔ L₁.Perm L₂ := by
  simp only [poleOrder_eq_rankinPolePairing]
  exact forall_rankinPolePairing_ofIsobaricList_single_eq_iff_perm

/-- Alias of `AutomorphicForm.isobaric_decomposition_uniqueness` following Mathlib's `forall_*_iff`
naming convention. -/
theorem forall_poleOrder_eq_iff_perm (D : AnalyticRankinPoleHom C) {L₁ L₂ : List C} :
    (∀ τ : C, D.poleOrder L₁ τ = D.poleOrder L₂ τ) ↔ L₁.Perm L₂ :=
  isobaric_decomposition_uniqueness D

/-- **Cuspidal Pole Separation (`r = t = 1` Strong Multiplicity One Step)**: two single cuspidal
representations `π₁` and `π₂` have identical twisted Rankin–Selberg pole orders at `s = 1` across
all cuspidal twists `τ : C` if and only if `π₁ = π₂`. -/
theorem strong_multiplicity_one_poleOrder (D : AnalyticRankinPoleHom C) {π₁ π₂ : C} :
    (∀ τ : C, D.poleOrder [π₁] τ = D.poleOrder [π₂] τ) ↔ π₁ = π₂ := by
  rw [isobaric_decomposition_uniqueness, List.perm_singleton]
  simp only [List.cons.injEq, and_true]

/-- **Left Common-Summand Cancellation**: `L ⊞ M₁` and `L ⊞ M₂` have identical twisted pole orders
at `s = 1` if and only if `M₁.Perm M₂`. -/
theorem poleOrder_append_cancel_left_iff_perm (D : AnalyticRankinPoleHom C)
    (L : List C) {M₁ M₂ : List C} :
    (∀ τ : C, D.poleOrder (L ++ M₁) τ = D.poleOrder (L ++ M₂) τ) ↔ M₁.Perm M₂ := by
  simp only [D.poleOrder_append, add_right_inj]
  exact isobaric_decomposition_uniqueness D

/-- **Right Common-Summand Cancellation**: `M₁ ⊞ L` and `M₂ ⊞ L` have identical twisted pole orders
at `s = 1` if and only if `M₁.Perm M₂`. -/
theorem poleOrder_append_cancel_right_iff_perm (D : AnalyticRankinPoleHom C)
    {M₁ M₂ : List C} (L : List C) :
    (∀ τ : C, D.poleOrder (M₁ ++ L) τ = D.poleOrder (M₂ ++ L) τ) ↔ M₁.Perm M₂ := by
  simp only [D.poleOrder_append, add_left_inj]
  exact isobaric_decomposition_uniqueness D

/-- **Finite-Support Probe Sufficiency**: when all constituents of `L₁` and `L₂` lie in a finite
probe set `S : Finset C` (such as `L₁.toFinset ∪ L₂.toFinset`), agreement of `D.poleOrder L₁ τ` and
`D.poleOrder L₂ τ` on `τ ∈ S` already forces `L₁.Perm L₂`. -/
theorem poleOrder_eq_on_finset_iff_perm (D : AnalyticRankinPoleHom C) {S : Finset C}
    {L₁ L₂ : List C} (h₁ : ∀ x ∈ L₁, x ∈ S) (h₂ : ∀ x ∈ L₂, x ∈ S) :
    (∀ τ ∈ S, D.poleOrder L₁ τ = D.poleOrder L₂ τ) ↔ L₁.Perm L₂ := by
  constructor
  · intro hS
    refine (isobaric_decomposition_uniqueness D).mp fun τ ↦ ?_
    by_cases hτ : τ ∈ S
    · exact hS τ hτ
    · have hnot₁ : τ ∉ L₁ := fun hm ↦ hτ (h₁ τ hm)
      have hnot₂ : τ ∉ L₂ := fun hm ↦ hτ (h₂ τ hm)
      rw [(poleOrder_eq_zero_iff_not_mem D).mpr hnot₁]
      rw [(poleOrder_eq_zero_iff_not_mem D).mpr hnot₂]
  · intro hperm τ _
    exact poleOrder_perm D hperm τ

/-- Recovering the bilinear pairing `rankinPolePairing (ofIsobaricList L₁) (ofIsobaricList L₂)` as a
finite sum of products of analytic pole orders over any ambient `S : Finset C` containing `L₁`. -/
theorem sum_poleOrder_mul_eq_rankinPolePairing (D : AnalyticRankinPoleHom C) {S : Finset C}
    (L₁ L₂ : List C) (h₁ : ∀ x ∈ L₁, x ∈ S) :
    ∑ τ ∈ S, D.poleOrder L₁ τ * D.poleOrder L₂ τ =
      rankinPolePairing (ofIsobaricList L₁) (ofIsobaricList L₂) := by
  have hsupp : (ofIsobaricList L₁).support ⊆ S := by
    intro τ hτ
    exact h₁ τ (mem_support_ofIsobaricList_iff.mp hτ)
  rw [rankinPolePairing_eq_sum_finset _ _ hsupp]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [poleOrder_eq_rankinPolePairing, poleOrder_eq_rankinPolePairing]
  rw [rankinPolePairing_single_right, rankinPolePairing_single_right]

end DecidablePoleOrder

end IsobaricUniquenessAndPoleHom

/-! ### 6. Concrete Non-Vacuity Witnesses and Hypothesis-Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- Concrete four-constituent effective isobaric sum over `ℕ` (`[2, 5, 2, 7]`, with repeated
cuspidal class `2`). -/
noncomputable def natIsobaricWitness : ℕ →₀ ℤ := ofIsobaricList [2, 5, 2, 7]

/-- Concrete six-constituent effective isobaric sum over `Fin 4` (`[0, 1, 0, 2, 3, 2]`, with two
repeated cuspidal classes `0` and `2`). -/
noncomputable def fin4IsobaricWitness : Fin 4 →₀ ℤ := ofIsobaricList [0, 1, 0, 2, 3, 2]

/-- Concrete `AnalyticRankinPoleHom` witness over `ℕ`. -/
noncomputable def natRankinPoleHom : AnalyticRankinPoleHom ℕ := canonicalRankinPoleHom ℕ

/-- Concrete `AnalyticRankinPoleHom` witness over `Fin 4`. -/
noncomputable def fin4RankinPoleHom : AnalyticRankinPoleHom (Fin 4) :=
  canonicalRankinPoleHom (Fin 4)

/-- `AutomorphicForm.natIsobaricWitness` is an effective virtual cuspidal sum over `ℕ`. -/
theorem isEffectiveIsobaric_natIsobaricWitness : IsEffectiveIsobaric natIsobaricWitness :=
  isEffectiveIsobaric_ofIsobaricList [2, 5, 2, 7]

/-- `AutomorphicForm.fin4IsobaricWitness` is an effective virtual cuspidal sum over `Fin 4`. -/
theorem isEffectiveIsobaric_fin4IsobaricWitness : IsEffectiveIsobaric fin4IsobaricWitness :=
  isEffectiveIsobaric_ofIsobaricList [0, 1, 0, 2, 3, 2]

/-- Exact constituent weight (`4`) and self-Rankin–Selberg pole order (`2² + 1² + 1² = 6`) of
`AutomorphicForm.natIsobaricWitness`, together with non-trivial `natRankinPoleHom` evaluation. -/
theorem rankinPolePairing_natIsobaricWitness_self :
    isobaricWeight natIsobaricWitness = 4 ∧
      rankinPolePairing natIsobaricWitness natIsobaricWitness = 6 ∧
      natRankinPoleHom.poleOrder [2, 5, 2, 7] 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [natIsobaricWitness, isobaricWeight_ofIsobaricList]
    rfl
  · rw [natIsobaricWitness, rankinPolePairing_ofIsobaricList_ofIsobaricList]
    decide
  · rw [natRankinPoleHom, poleOrder_eq_count]
    decide

/-- Exact constituent weight (`6`) and self-Rankin–Selberg pole order (`2² + 1² + 2² + 1² = 10`) of
`AutomorphicForm.fin4IsobaricWitness`, together with non-trivial `fin4RankinPoleHom`
evaluation. -/
theorem rankinPolePairing_fin4IsobaricWitness_self :
    isobaricWeight fin4IsobaricWitness = 6 ∧
      rankinPolePairing fin4IsobaricWitness fin4IsobaricWitness = 10 ∧
      fin4RankinPoleHom.poleOrder [0, 1, 0, 2, 3, 2] 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fin4IsobaricWitness, isobaricWeight_ofIsobaricList]
    rfl
  · rw [fin4IsobaricWitness, rankinPolePairing_ofIsobaricList_ofIsobaricList]
    decide
  · rw [fin4RankinPoleHom, poleOrder_eq_count]
    decide

/-- First six-constituent sharpness list `[0, 0, 0, 1, 2, 3]` on `Fin 4` with multiplicity profile
`(3, 1, 1, 1)` and self-pole order `3² + 1² + 1² + 1² = 12`. -/
def sharpnessListOne : List (Fin 4) := [0, 0, 0, 1, 2, 3]

/-- Second six-constituent sharpness list `[0, 0, 1, 1, 2, 2]` on `Fin 4` with multiplicity profile
`(2, 2, 2, 0)` and self-pole order `2² + 2² + 2² + 0² = 12`. -/
def sharpnessListTwo : List (Fin 4) := [0, 0, 1, 1, 2, 2]

/-- Both `sharpnessListOne` and `sharpnessListTwo` have length `6`. -/
theorem length_sharpnessList_eq :
    sharpnessListOne.length = 6 ∧ sharpnessListTwo.length = 6 ∧
      sharpnessListOne.length = sharpnessListTwo.length := by
  decide

/-- **Sharpness Counterexample 1a**: `sharpnessListOne` and `sharpnessListTwo` have identical
untwisted self-Rankin–Selberg pole order `12` at `s = 1`. -/
theorem selfPairing_sharpnessList_eq :
    rankinPolePairing (ofIsobaricList sharpnessListOne) (ofIsobaricList sharpnessListOne) = 12 ∧
      rankinPolePairing (ofIsobaricList sharpnessListTwo) (ofIsobaricList sharpnessListTwo) = 12 ∧
      rankinPolePairing (ofIsobaricList sharpnessListOne) (ofIsobaricList sharpnessListOne) =
        rankinPolePairing (ofIsobaricList sharpnessListTwo) (ofIsobaricList sharpnessListTwo) := by
  rw [rankinPolePairing_ofIsobaricList_ofIsobaricList sharpnessListOne sharpnessListOne]
  rw [rankinPolePairing_ofIsobaricList_ofIsobaricList sharpnessListTwo sharpnessListTwo]
  decide

/-- **Sharpness Counterexample 1b**: despite having equal constituent length `6` and equal
self-Rankin–Selberg pole order `12`, `sharpnessListOne` is NOT a permutation of `sharpnessListTwo`
(so external cuspidal twisting across `τ` cannot be omitted in
`isobaric_decomposition_uniqueness`). -/
theorem not_perm_sharpnessList : ¬ sharpnessListOne.Perm sharpnessListTwo := by
  intro hperm
  have hcnt : sharpnessListOne.count (0 : Fin 4) = sharpnessListTwo.count (0 : Fin 4) :=
    hperm.count_eq 0
  revert hcnt
  decide

/-- Virtual non-effective cuspidal element `-e_0 = Finsupp.single (0 : Fin 2) (-1)` demonstrating
that `IsEffectiveIsobaric` is indispensable in `rankinPolePairing_self_eq_one_iff`. -/
noncomputable def virtualNegSingleWitness : Fin 2 →₀ ℤ :=
  Finsupp.single 0 (-1)

/-- `virtualNegSingleWitness` violates `IsEffectiveIsobaric`. -/
theorem not_isEffectiveIsobaric_virtualNegSingleWitness :
    ¬ IsEffectiveIsobaric virtualNegSingleWitness := by
  intro h
  have h0 : 0 ≤ virtualNegSingleWitness 0 := h 0
  rw [virtualNegSingleWitness, Finsupp.single_eq_same] at h0
  omega

/-- `virtualNegSingleWitness` nevertheless has self-pairing `(-1)² = 1`. -/
theorem selfPairing_virtualNegSingleWitness_eq_one :
    rankinPolePairing virtualNegSingleWitness virtualNegSingleWitness = 1 := by
  rw [virtualNegSingleWitness, rankinPolePairing_single_same]
  ring

/-- **Sharpness Counterexample 2a**: without `IsEffectiveIsobaric`, `rankinPolePairing X X = 1`
does NOT force `X = Finsupp.single π 1` for any `π`. -/
theorem not_exists_single_one_virtualNegSingleWitness :
    ¬ ∃ π : Fin 2, virtualNegSingleWitness = Finsupp.single π 1 := by
  rintro ⟨π, hπ⟩
  have hval : virtualNegSingleWitness 0 = Finsupp.single π (1 : ℤ) 0 :=
    congrFun (congrArg DFunLike.coe hπ) 0
  rw [virtualNegSingleWitness, Finsupp.single_eq_same, Finsupp.single_apply] at hval
  by_cases h0 : π = 0
  · simp only [h0, ↓reduceIte] at hval
    omega
  · simp only [h0, ↓reduceIte] at hval
    omega

/-- Virtual signed combination `2 e_0 - e_1` on `Fin 2` demonstrating that `isobaricWeight Y = 1`
without `IsEffectiveIsobaric` fails cuspidal irreducibility and has self-pairing `5`. -/
noncomputable def virtualWeightOneWitness : Fin 2 →₀ ℤ :=
  Finsupp.single 0 2 - Finsupp.single 1 1

/-- `virtualWeightOneWitness` has `isobaricWeight = 1` and `rankinPolePairing` self-value `5`, yet
violates `IsEffectiveIsobaric`. -/
theorem isobaricWeight_virtualWeightOneWitness_eq_one :
    ¬ IsEffectiveIsobaric virtualWeightOneWitness ∧
      isobaricWeight virtualWeightOneWitness = 1 ∧
      rankinPolePairing virtualWeightOneWitness virtualWeightOneWitness = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 : 0 ≤ virtualWeightOneWitness 1 := h 1
    rw [virtualWeightOneWitness, Finsupp.sub_apply, Finsupp.single_eq_same] at h1
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rw [Finsupp.single_eq_of_ne' h01] at h1
    omega
  · rw [virtualWeightOneWitness, isobaricWeight_sub, isobaricWeight_single, isobaricWeight_single]
    ring
  · rw [virtualWeightOneWitness, rankinPolePairing_sub_self]
    rw [rankinPolePairing_single_same, rankinPolePairing_single_same]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rw [rankinPolePairing_single_of_ne h01]
    ring

/-- **Sharpness Counterexample 2b**: `virtualWeightOneWitness` has `isobaricWeight = 1` yet is not
equal to `Finsupp.single π 1` for any `π : Fin 2`. -/
theorem not_exists_single_one_virtualWeightOneWitness :
    ¬ ∃ π : Fin 2, virtualWeightOneWitness = Finsupp.single π 1 := by
  rintro ⟨π, hπ⟩
  have hval : virtualWeightOneWitness 0 = Finsupp.single π (1 : ℤ) 0 :=
    congrFun (congrArg DFunLike.coe hπ) 0
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [virtualWeightOneWitness, Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne' h10, Finsupp.single_apply] at hval
  by_cases h0 : π = 0
  · simp only [h0, ↓reduceIte] at hval
    omega
  · simp only [h0, ↓reduceIte] at hval
    omega

/-- **Sharpness Counterexample 3a**: restricting cuspidal twists `τ` to the incomplete set `{0}` on
`Fin 2` yields identical pole orders (`0`) on `[1]` and `[1, 1]`. -/
theorem incompleteProbe_poleOrder_eq_on_zero :
    ∀ τ ∈ ({0} : Finset (Fin 2)),
      (canonicalRankinPoleHom (Fin 2)).poleOrder [1] τ =
        (canonicalRankinPoleHom (Fin 2)).poleOrder [1, 1] τ := by
  intro τ hτ
  rw [Finset.mem_singleton] at hτ
  subst hτ
  rw [poleOrder_eq_count, poleOrder_eq_count]
  decide

/-- **Sharpness Counterexample 3b**: `[1]` and `[1, 1]` on `Fin 2` are not permutations of one
another, proving sharpness of the support-containment hypotheses in
`poleOrder_eq_on_finset_iff_perm`. -/
theorem not_perm_incompleteProbe :
    ¬ ([1] : List (Fin 2)).Perm [1, 1] := by
  intro hperm
  have hlen : ([1] : List (Fin 2)).length = ([1, 1] : List (Fin 2)).length := hperm.length_eq
  revert hlen
  decide

end WitnessesAndSharpness

end AutomorphicForm
