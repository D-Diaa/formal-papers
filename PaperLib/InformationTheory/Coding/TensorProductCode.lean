module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Hamming

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!
# Tensor Product Codes, Check-Product Codes, and Product Expansion

This module develops axis-parallel lines, axis and line codes, tensor-product and check-product
codes, local sheaf spaces, extendability, inner-generatedness, and product expansion over
arbitrary fields and finite coordinate index families, together with binary sharpness witnesses.

## Main declarations

* **Lines, codes, and duality**: `CodingTheory.linePoint`, `CodingTheory.restrictLine`,
  `CodingTheory.extendLine`, `CodingTheory.axisCode`, `CodingTheory.lineCode`,
  `CodingTheory.tensorCode`, `CodingTheory.checkProductCode`,
  `CodingTheory.euclideanDual_axisCode`, `CodingTheory.euclideanDual_checkProductCode`,
  `CodingTheory.euclideanDual_tensorCode`.
* **Sheaf spaces and extendability duality**: `CodingTheory.supportSubmodule`,
  `CodingTheory.sheafSpace`, `CodingTheory.tensorRestrict`, `CodingTheory.IsExtendable`,
  `CodingTheory.IsInnerGenerated`, `CodingTheory.isInnerGenerated_iff_eq`,
  `CodingTheory.isExtendable_iff_isInnerGenerated_euclideanDual`.
* **Product expansion**: `CodingTheory.IsEpsilonClosed`, `CodingTheory.IsEpsilonSparse`,
  `CodingTheory.isEpsilonSparse_iff`, `CodingTheory.axisWordCount`,
  `CodingTheory.IsProductExpanding`, `CodingTheory.IsTwoSidedProductExpanding`,
  `CodingTheory.isProductExpanding_of_forall_isEpsilonClosed_isInnerGenerated`.
* **Witnesses**: `CodingTheory.isInnerGenerated_of_isEpsilonClosed_fin_two`,
  `CodingTheory.isProductExpanding_const_repetitionCode_third`,
  `CodingTheory.isTwoSidedProductExpanding_const_repetitionCode_half`,
  `CodingTheory.not_isProductExpanding_const_repetitionCode_one`,
  `CodingTheory.isEpsilonClosed_diagonal_half`,
  `CodingTheory.not_isInnerGenerated_const_repetitionCode_diagonal`,
  `CodingTheory.not_isExtendable_const_repetitionCode_diagonal`.
-/

@[expose] public section

namespace CodingTheory

open Matrix

/-! ### Axis-parallel lines, restrictions, and extensions -/

section Lines

variable {δ : Type*} [DecidableEq δ] {ι : δ → Type*}

/-- The point on the `i`-th axis-parallel line determined by off-`i` coordinates `a` at
coordinate `t : ι i`. -/
def linePoint (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (t : ι i) : (k : δ) → ι k :=
  fun k ↦ if h : k = i then h.symm ▸ t else a ⟨k, h⟩

/-- Definitional expansion of `CodingTheory.linePoint`. -/
theorem linePoint_def (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (t : ι i) :
    linePoint i a t = fun k ↦ if h : k = i then h.symm ▸ t else a ⟨k, h⟩ := rfl

/-- Evaluating `linePoint i a t` at the line direction `i` returns `t`. -/
@[simp]
theorem linePoint_apply_self (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (t : ι i) :
    linePoint i a t i = t := by simp [linePoint]

/-- Evaluating `linePoint i a t` at a coordinate `k ≠ i` returns `a ⟨k, hk⟩`. -/
@[simp]
theorem linePoint_apply_ne (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (t : ι i) {k : δ}
    (hk : k ≠ i) : linePoint i a t k = a ⟨k, hk⟩ := by simp [linePoint, hk]

/-- Each axis-parallel line parameterization `linePoint i a` is injective. -/
theorem linePoint_injective (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) :
    Function.Injective (linePoint i a) := by
  intro t₁ t₂ h; simpa using congrFun h i

/-- A point `v` lies on `Set.range (linePoint i a)` iff its off-`i` coordinates equal `a`. -/
theorem mem_range_linePoint_iff (i : δ) (a : (j : {j // j ≠ i}) → ι j.1)
    (v : (k : δ) → ι k) :
    v ∈ Set.range (linePoint i a) ↔ ∀ j : {j // j ≠ i}, v j.1 = a j := by
  constructor
  · rintro ⟨t, rfl⟩ ⟨j, hj⟩; simp [hj]
  · intro h
    refine ⟨v i, funext fun k ↦ ?_⟩
    by_cases hk : k = i
    · subst hk; simp
    · simpa [hk] using (h ⟨k, hk⟩).symm

/-- Two lines in direction `i` (with `ι i` nonempty) have equal ranges iff their base
coordinates coincide. -/
theorem range_linePoint_eq_iff (i : δ) [Nonempty (ι i)]
    {a a' : (j : {j // j ≠ i}) → ι j.1} :
    Set.range (linePoint i a) = Set.range (linePoint i a') ↔ a = a' := by
  constructor
  · intro h
    obtain ⟨t₀⟩ := ‹Nonempty (ι i)›
    have hmem : linePoint i a t₀ ∈ Set.range (linePoint i a') := h ▸ ⟨t₀, rfl⟩
    rw [mem_range_linePoint_iff] at hmem
    ext ⟨j, hj⟩; simpa [hj] using hmem ⟨j, hj⟩
  · rintro rfl; rfl

/-- If `ι i` is nontrivial, a line in direction `i` uniquely determines its direction `i`. -/
theorem eq_of_range_linePoint_eq {i i' : δ} [Nontrivial (ι i)]
    {a : (j : {j // j ≠ i}) → ι j.1} {a' : (j : {j // j ≠ i'}) → ι j.1}
    (h : Set.range (linePoint i a) = Set.range (linePoint i' a')) : i = i' := by
  by_contra hne
  obtain ⟨t₁, t₂, ht⟩ := exists_pair_ne (ι i)
  have h1 : linePoint i a t₁ ∈ Set.range (linePoint i' a') := h ▸ ⟨t₁, rfl⟩
  have h2 : linePoint i a t₂ ∈ Set.range (linePoint i' a') := h ▸ ⟨t₂, rfl⟩
  rw [mem_range_linePoint_iff] at h1 h2
  have h1i : t₁ = a' ⟨i, hne⟩ := by simpa using h1 ⟨i, hne⟩
  have h2i : t₂ = a' ⟨i, hne⟩ := by simpa using h2 ⟨i, hne⟩
  exact ht (h1i.trans h2i.symm)

end Lines

/-! ### Restriction and zero-padded extension along lines -/

section LineMaps

variable {F : Type*} [Semiring F] {δ : Type*} [DecidableEq δ] {ι : δ → Type*}

/-- Linear map restricting a word on `(k : δ) → ι k` to the `i`-th line parameterized by `a`. -/
def restrictLine (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) :
    (((k : δ) → ι k) → F) →ₗ[F] (ι i → F) where
  toFun x t := x (linePoint i a t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `CodingTheory.restrictLine`. -/
theorem restrictLine_def (i : δ) (a : (j : {j // j ≠ i}) → ι j.1)
    (x : ((k : δ) → ι k) → F) :
    (restrictLine (F := F) i a x : ι i → F) = fun t ↦ x (linePoint i a t) := rfl

/-- Applying `restrictLine i a x` to `t` evaluates `x` at `linePoint i a t`. -/
@[simp]
theorem restrictLine_apply (i : δ) (a : (j : {j // j ≠ i}) → ι j.1)
    (x : ((k : δ) → ι k) → F) (t : ι i) :
    restrictLine (F := F) i a x t = x (linePoint i a t) := rfl

section Extend

variable [Fintype δ] [∀ k, DecidableEq (ι k)]

/-- Linear map extending a word on `ι i` along the `i`-th line parameterized by `a`, padded by
zero off `Set.range (linePoint i a)`. -/
def extendLine (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) :
    (ι i → F) →ₗ[F] (((k : δ) → ι k) → F) where
  toFun y v := if ∀ j : {j // j ≠ i}, v j.1 = a j then y (v i) else 0
  map_add' y₁ y₂ := by ext v; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c y := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- Definitional expansion of `CodingTheory.extendLine`. -/
theorem extendLine_def (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (y : ι i → F) :
    (extendLine (F := F) i a y : ((k : δ) → ι k) → F) =
      fun v ↦ if ∀ j : {j // j ≠ i}, v j.1 = a j then y (v i) else 0 := rfl

/-- Evaluating `extendLine i a y` at `linePoint i a t` recovers `y t`. -/
@[simp]
theorem extendLine_apply_linePoint (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (y : ι i → F)
    (t : ι i) : extendLine (F := F) i a y (linePoint i a t) = y t := by
  have h : ∀ j : {j // j ≠ i}, linePoint i a t j.1 = a j := fun ⟨j, hj⟩ ↦ by simp [hj]
  rw [extendLine_def]; dsimp only; split_ifs; simp

/-- `extendLine i a y` vanishes away from `Set.range (linePoint i a)`. -/
theorem extendLine_apply_of_notMem_range {i : δ} {a : (j : {j // j ≠ i}) → ι j.1}
    (y : ι i → F) {v : (k : δ) → ι k} (hv : v ∉ Set.range (linePoint i a)) :
    extendLine (F := F) i a y v = 0 := by
  rw [mem_range_linePoint_iff] at hv
  rw [extendLine_def]; dsimp only; split_ifs; rfl

/-- Restricting `extendLine i a y` back to the same line `(i, a)` recovers `y`. -/
@[simp]
theorem restrictLine_extendLine (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (y : ι i → F) :
    restrictLine (F := F) i a (extendLine (F := F) i a y) = y := by ext t; simp

/-- Restricting `extendLine i a y` to a distinct parallel line `(i, b)` gives zero. -/
theorem restrictLine_extendLine_of_ne {i : δ} {a b : (j : {j // j ≠ i}) → ι j.1}
    (hab : b ≠ a) (y : ι i → F) :
    restrictLine (F := F) i b (extendLine (F := F) i a y) = 0 := by
  ext t; refine extendLine_apply_of_notMem_range (F := F) y ?_
  rw [mem_range_linePoint_iff]
  exact fun h ↦ hab (funext fun ⟨j, hj⟩ ↦ by simpa [hj] using h ⟨j, hj⟩)

/-- The support of `extendLine i a y` is contained in `Set.range (linePoint i a)`. -/
theorem support_extendLine_subset (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (y : ι i → F) :
    Function.support (extendLine (F := F) i a y) ⊆ Set.range (linePoint i a) :=
  fun _ hv ↦ by by_contra hnot; exact hv (extendLine_apply_of_notMem_range (F := F) y hnot)

/-- `extendLine i a` is injective. -/
theorem extendLine_injective (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) :
    Function.Injective (extendLine (F := F) i a) := fun _ _ h ↦ by
  simpa using congrArg (restrictLine (F := F) i a) h

/-- Every ambient word decomposes as the sum of its line extensions along any direction `i`. -/
theorem sum_extendLine_restrictLine [∀ k, Fintype (ι k)] (i : δ)
    (x : ((k : δ) → ι k) → F) :
    ∑ a : (j : {j // j ≠ i}) → ι j.1, extendLine (F := F) i a (restrictLine (F := F) i a x) =
      x := by
  ext v; simp only [Finset.sum_apply]
  let av : (j : {j // j ≠ i}) → ι j.1 := fun j ↦ v j.1
  rw [Finset.sum_eq_single av]
  · have heq : linePoint i av (v i) = v := by
      ext k; by_cases hk : k = i
      · subst hk; simp
      · simp [hk, av]
    rw [extendLine_def]; dsimp only; split_ifs with h
    · simp [heq]
    · exact absurd (fun _ ↦ rfl) h
  · intro b _ hba; refine extendLine_apply_of_notMem_range (F := F) _ ?_
    rw [mem_range_linePoint_iff]; exact fun h ↦ hba (funext fun j ↦ (h j).symm)
  · exact fun h ↦ absurd (Finset.mem_univ av) h

/-- `extendLine i a` and `restrictLine i a` are adjoint for the standard dot product. -/
theorem extendLine_dotProduct [∀ k, Fintype (ι k)] (i : δ)
    (a : (j : {j // j ≠ i}) → ι j.1) (y : ι i → F) (x : ((k : δ) → ι k) → F) :
    extendLine (F := F) i a y ⬝ᵥ x = y ⬝ᵥ restrictLine (F := F) i a x := by
  simp only [dotProduct]
  let s : Finset ((k : δ) → ι k) := Finset.univ.image (linePoint i a)
  rw [← Finset.sum_subset (Finset.subset_univ s)]
  · rw [Finset.sum_image (fun t₁ _ t₂ _ ht ↦ linePoint_injective i a ht)]
    exact Finset.sum_congr rfl fun t _ ↦ by simp
  · intro v _ hv
    have hnot : v ∉ Set.range (linePoint i a) :=
      fun ⟨t, ht⟩ ↦ hv (ht ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t))
    rw [extendLine_apply_of_notMem_range (F := F) y hnot, zero_mul]

end Extend

end LineMaps

/-! ### Axis codes, line codes, tensor-product codes, and check-product codes -/

section TensorCodes

variable {F : Type*} [Semiring F] {δ : Type*} [DecidableEq δ] {ι : δ → Type*}

/-- The `i`-th axis code of a family `C`: ambient words whose restriction to every line in
direction `i` belongs to `C i`. -/
def axisCode (C : ∀ i, TauCeti.LinearCode F (ι i)) (i : δ) :
    TauCeti.LinearCode F ((k : δ) → ι k) :=
  ⨅ a, (C i).comap (restrictLine (F := F) i a)

/-- Definitional expansion of `CodingTheory.axisCode`. -/
theorem axisCode_def (C : ∀ i, TauCeti.LinearCode F (ι i)) (i : δ) :
    axisCode C i = ⨅ a, (C i).comap (restrictLine (F := F) i a) := rfl

/-- A word belongs to `axisCode C i` iff every `i`-axis line restriction lies in `C i`. -/
@[simp]
theorem mem_axisCode_iff (C : ∀ i, TauCeti.LinearCode F (ι i)) (i : δ)
    {x : ((k : δ) → ι k) → F} :
    x ∈ axisCode C i ↔ ∀ a, restrictLine (F := F) i a x ∈ C i := by simp [axisCode]

/-- The tensor-product code of a family `C`: ambient words whose restriction to every
axis-parallel line in every direction `i` lies in `C i`. -/
def tensorCode (C : ∀ i, TauCeti.LinearCode F (ι i)) :
    TauCeti.LinearCode F ((k : δ) → ι k) := ⨅ i : δ, axisCode C i

/-- Definitional expansion of `CodingTheory.tensorCode`. -/
theorem tensorCode_def (C : ∀ i, TauCeti.LinearCode F (ι i)) :
    tensorCode C = ⨅ i : δ, axisCode C i := rfl

/-- A word belongs to `tensorCode C` iff it belongs to `axisCode C i` for every direction `i`. -/
@[simp]
theorem mem_tensorCode_iff (C : ∀ i, TauCeti.LinearCode F (ι i))
    {x : ((k : δ) → ι k) → F} : x ∈ tensorCode C ↔ ∀ i, x ∈ axisCode C i := by simp [tensorCode]

/-- The check-product code of a family `C`: the sum of the axis codes across all directions. -/
def checkProductCode (C : ∀ i, TauCeti.LinearCode F (ι i)) :
    TauCeti.LinearCode F ((k : δ) → ι k) := ⨆ i : δ, axisCode C i

/-- Definitional expansion of `CodingTheory.checkProductCode`. -/
theorem checkProductCode_def (C : ∀ i, TauCeti.LinearCode F (ι i)) :
    checkProductCode C = ⨆ i : δ, axisCode C i := rfl

/-- A word belongs to `checkProductCode C` iff it is a sum of words in the axis codes. -/
theorem mem_checkProductCode_iff [Fintype δ] (C : ∀ i, TauCeti.LinearCode F (ι i))
    {x : ((k : δ) → ι k) → F} :
    x ∈ checkProductCode C ↔
      ∃ a : δ → (((k : δ) → ι k) → F), (∀ i, a i ∈ axisCode C i) ∧ ∑ i, a i = x := by
  rw [checkProductCode, Submodule.mem_iSup_iff_exists_finsupp]
  constructor
  · rintro ⟨f, hf, hsum⟩; refine ⟨fun i ↦ f i, fun i ↦ hf i, ?_⟩
    rw [Finsupp.sum_fintype f (fun _ xi ↦ xi) (fun _ ↦ rfl)] at hsum; exact hsum
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Finsupp.onFinset Finset.univ a (fun _ _ ↦ Finset.mem_univ _), fun i ↦ ha i, ?_⟩
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; rfl

section LineCode

variable [Fintype δ] [∀ k, DecidableEq (ι k)]

/-- The line code on `(i, a)`: codewords of `C i` extended by zero off
`Set.range (linePoint i a)`. -/
def lineCode (C : ∀ i, TauCeti.LinearCode F (ι i)) (i : δ)
    (a : (j : {j // j ≠ i}) → ι j.1) : TauCeti.LinearCode F ((k : δ) → ι k) :=
  (C i).map (extendLine (F := F) i a)

/-- Definitional expansion of `CodingTheory.lineCode`. -/
theorem lineCode_def (C : ∀ i, TauCeti.LinearCode F (ι i)) (i : δ)
    (a : (j : {j // j ≠ i}) → ι j.1) :
    lineCode C i a = (C i).map (extendLine (F := F) i a) := rfl

/-- A word belongs to `lineCode C i a` iff it is supported on `Set.range (linePoint i a)` and
its restriction to that line belongs to `C i`. -/
theorem mem_lineCode_iff (C : ∀ i, TauCeti.LinearCode F (ι i)) (i : δ)
    (a : (j : {j // j ≠ i}) → ι j.1) {x : ((k : δ) → ι k) → F} :
    x ∈ lineCode C i a ↔
      restrictLine (F := F) i a x ∈ C i ∧ Function.support x ⊆ Set.range (linePoint i a) := by
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨by simpa using hy, support_extendLine_subset (F := F) i a y⟩
  · rintro ⟨hres, hsupp⟩
    refine ⟨restrictLine (F := F) i a x, hres, funext fun v ↦ ?_⟩
    by_cases hv : v ∈ Set.range (linePoint i a)
    · obtain ⟨t, rfl⟩ := hv; simp
    · have hv0 : x v = 0 := by by_contra hne; exact hv (hsupp hne)
      rw [extendLine_apply_of_notMem_range (F := F) _ hv, hv0]

/-- Every line code `lineCode C i a` is contained in `axisCode C i`. -/
theorem lineCode_le_axisCode (C : ∀ i, TauCeti.LinearCode F (ι i)) (i : δ)
    (a : (j : {j // j ≠ i}) → ι j.1) : lineCode C i a ≤ axisCode C i := by
  rintro x hx; obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  rw [mem_axisCode_iff]; intro b; by_cases hba : b = a
  · subst hba; simpa using hy
  · rw [restrictLine_extendLine_of_ne (F := F) hba y]; exact (C i).zero_mem

/-- The `i`-th axis code is the span of all `i`-axis line codes. -/
theorem axisCode_eq_iSup_lineCode [∀ k, Finite (ι k)]
    (C : ∀ i, TauCeti.LinearCode F (ι i)) (i : δ) :
    axisCode C i = ⨆ a, lineCode C i a := by
  refine le_antisymm ?_ (iSup_le fun a ↦ lineCode_le_axisCode C i a)
  intro x hx; rw [mem_axisCode_iff] at hx
  let _ : ∀ k, Fintype (ι k) := fun k ↦ Fintype.ofFinite (ι k)
  rw [← sum_extendLine_restrictLine (F := F) i x]
  exact Submodule.sum_mem _ fun a _ ↦
    Submodule.mem_iSup_of_mem a (Submodule.mem_map.mpr ⟨restrictLine (F := F) i a x, hx a, rfl⟩)

end LineCode

end TensorCodes

/-! ### Euclidean duality of axis, tensor-product, and check-product codes -/

section Duality

variable {F : Type*} {δ : Type*} [Fintype δ] [DecidableEq δ]
  {ι : δ → Type*} [∀ k, Fintype (ι k)]

/-- The Euclidean dual of `axisCode C i` is `axisCode (fun j ↦ (C j).euclideanDual) i`. -/
theorem euclideanDual_axisCode [CommSemiring F]
    (C : ∀ i, TauCeti.LinearCode F (ι i)) (i : δ) :
    (axisCode C i).euclideanDual = axisCode (fun j ↦ (C j).euclideanDual) i := by
  classical
  ext y; rw [Submodule.mem_euclideanDual, mem_axisCode_iff]
  constructor
  · intro hy a; rw [Submodule.mem_euclideanDual]; intro z hz
    rw [← extendLine_dotProduct (F := F) i a z y]
    exact hy _ (lineCode_le_axisCode C i a (Submodule.mem_map.mpr ⟨z, hz, rfl⟩))
  · intro hy x hx; rw [mem_axisCode_iff] at hx; rw [← sum_extendLine_restrictLine (F := F) i x]
    simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    change extendLine (F := F) i a (restrictLine (F := F) i a x) ⬝ᵥ y = 0
    rw [extendLine_dotProduct]; exact (Submodule.mem_euclideanDual.mp (hy a)) _ (hx a)

private lemma euclideanDual_iSup_eq_iInf {K α : Type*} {κ : Sort*} [Field K] [Fintype α]
    (S : κ → Submodule K (α → K)) :
    (⨆ i, S i).euclideanDual = ⨅ i, (S i).euclideanDual := by
  ext y; rw [Submodule.mem_euclideanDual, Submodule.mem_iInf]
  constructor
  · intro hy i; rw [Submodule.mem_euclideanDual]
    exact fun x hx ↦ hy x (Submodule.mem_iSup_of_mem i hx)
  · intro hy x hx
    have hle : (⨆ i, S i) ≤ Submodule.euclideanDual (Submodule.span K {y}) := by
      refine iSup_le fun i z hz ↦ ?_; rw [Submodule.mem_euclideanDual_span]
      rintro w rfl; exact (Submodule.mem_euclideanDual'.mp (hy i)) z hz
    have hx' := hle hx; rw [Submodule.mem_euclideanDual_span] at hx'
    rw [dotProduct_comm]; exact hx' rfl

/-- Over a field, the Euclidean dual of `checkProductCode C` is the tensor-product code of the
Euclidean duals. -/
theorem euclideanDual_checkProductCode [Field F] (C : ∀ i, TauCeti.LinearCode F (ι i)) :
    (checkProductCode C).euclideanDual = tensorCode (fun i ↦ (C i).euclideanDual) := by
  rw [checkProductCode_def, euclideanDual_iSup_eq_iInf]
  exact iInf_congr fun i ↦ euclideanDual_axisCode C i

/-- Over a field, the Euclidean dual of `tensorCode C` is the check-product code of the Euclidean
duals. -/
theorem euclideanDual_tensorCode [Field F] (C : ∀ i, TauCeti.LinearCode F (ι i)) :
    (tensorCode C).euclideanDual = checkProductCode (fun i ↦ (C i).euclideanDual) := by
  have h := congrArg Submodule.euclideanDual
    (euclideanDual_checkProductCode (fun i ↦ (C i).euclideanDual))
  have hdd : (fun i ↦ (C i).euclideanDual.euclideanDual) = C := by
    ext i x; simp [Submodule.euclideanDual_euclideanDual]
  rw [Submodule.euclideanDual_euclideanDual, hdd] at h; exact h.symm

end Duality

/-! ### Sheaf spaces, extendability, and inner-generatedness -/

section SheafAndInner

variable {F : Type*} [Semiring F] {δ : Type*} {ι : δ → Type*}

/-- The submodule of ambient words supported inside `M`. -/
def supportSubmodule (M : Set ((k : δ) → ι k)) :
    Submodule F (((k : δ) → ι k) → F) where
  carrier := {c | Function.support c ⊆ M}
  add_mem' ha hb _ h := (Function.support_add _ _ h).elim (fun h1 ↦ ha h1) (fun h2 ↦ hb h2)
  zero_mem' := by simp
  smul_mem' _ _ hx _ h := hx fun h0 ↦ h (by simp [h0])

/-- Definitional expansion of `CodingTheory.supportSubmodule`. -/
theorem supportSubmodule_def (M : Set ((k : δ) → ι k)) :
    (supportSubmodule (F := F) M : Set (((k : δ) → ι k) → F)) =
      {c | Function.support c ⊆ M} := rfl

/-- A word belongs to `supportSubmodule M` iff its support is contained in `M`. -/
@[simp]
theorem mem_supportSubmodule_iff (M : Set ((k : δ) → ι k)) {c : ((k : δ) → ι k) → F} :
    c ∈ supportSubmodule (F := F) M ↔ Function.support c ⊆ M := Iff.rfl

section Sheaf

variable [DecidableEq δ]

/-- The local sheaf space on `M`: functions `x : M → F` whose restriction to every axis-parallel
line contained in `M` belongs to the corresponding base code. -/
def sheafSpace (C : ∀ i, TauCeti.LinearCode F (ι i)) (M : Set ((k : δ) → ι k)) :
    Submodule F (M → F) where
  carrier :=
    {x | ∀ (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (h : Set.range (linePoint i a) ⊆ M),
      (fun t ↦ x ⟨linePoint i a t, h ⟨t, rfl⟩⟩) ∈ C i}
  add_mem' hx hy i a h := (C i).add_mem (hx i a h) (hy i a h)
  zero_mem' i _ _ := (C i).zero_mem
  smul_mem' c _ hx i a h := (C i).smul_mem c (hx i a h)

/-- Definitional expansion of `CodingTheory.sheafSpace`. -/
theorem sheafSpace_def (C : ∀ i, TauCeti.LinearCode F (ι i)) (M : Set ((k : δ) → ι k)) :
    (sheafSpace C M : Set (M → F)) =
      {x | ∀ (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (h : Set.range (linePoint i a) ⊆ M),
        (fun t ↦ x ⟨linePoint i a t, h ⟨t, rfl⟩⟩) ∈ C i} := rfl

/-- Membership characterization for `sheafSpace C M`. -/
@[simp]
theorem mem_sheafSpace_iff (C : ∀ i, TauCeti.LinearCode F (ι i)) (M : Set ((k : δ) → ι k))
    {x : M → F} :
    x ∈ sheafSpace C M ↔
      ∀ (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (h : Set.range (linePoint i a) ⊆ M),
        (fun t ↦ x ⟨linePoint i a t, h ⟨t, rfl⟩⟩) ∈ C i := Iff.rfl

/-- Restriction of tensor-product codewords to a coordinate subset `M` into `sheafSpace C M`. -/
def tensorRestrict (C : ∀ i, TauCeti.LinearCode F (ι i)) (M : Set ((k : δ) → ι k)) :
    tensorCode C →ₗ[F] sheafSpace C M where
  toFun c :=
    ⟨fun v ↦ (c : ((k : δ) → ι k) → F) v.1, fun i a _ ↦
      (mem_axisCode_iff C i).mp ((mem_tensorCode_iff C).mp c.2 i) a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `CodingTheory.tensorRestrict`. -/
theorem tensorRestrict_def (C : ∀ i, TauCeti.LinearCode F (ι i)) (M : Set ((k : δ) → ι k))
    (c : tensorCode C) :
    ((tensorRestrict C M c : sheafSpace C M) : M → F) =
      fun v ↦ (c : ((k : δ) → ι k) → F) v.1 := rfl

/-- Evaluating `tensorRestrict C M c` at `v : M` yields `c.1 v.1`. -/
@[simp]
theorem tensorRestrict_apply (C : ∀ i, TauCeti.LinearCode F (ι i)) (M : Set ((k : δ) → ι k))
    (c : tensorCode C) (v : M) :
    (tensorRestrict C M c : M → F) v = (c : ((k : δ) → ι k) → F) v.1 := rfl

/-- A family of codes `C` is *extendable* on `M` if every local sheaf element on `M` is the
restriction of a global codeword in `tensorCode C`. -/
def IsExtendable (C : ∀ i, TauCeti.LinearCode F (ι i)) (M : Set ((k : δ) → ι k)) : Prop :=
  Function.Surjective (tensorRestrict C M)

/-- Definitional expansion of `CodingTheory.IsExtendable`. -/
theorem isExtendable_def (C : ∀ i, TauCeti.LinearCode F (ι i)) (M : Set ((k : δ) → ι k)) :
    IsExtendable C M ↔ Function.Surjective (tensorRestrict C M) := Iff.rfl

/-- Every code family is extendable on the empty set. -/
theorem isExtendable_empty (C : ∀ i, TauCeti.LinearCode F (ι i)) :
    IsExtendable C (∅ : Set ((k : δ) → ι k)) := by
  intro y; refine ⟨0, Subtype.ext ?_⟩; ext v; exact v.2.elim

/-- Every code family is extendable on `Set.univ`. -/
theorem isExtendable_univ (C : ∀ i, TauCeti.LinearCode F (ι i)) :
    IsExtendable C (Set.univ : Set ((k : δ) → ι k)) := by
  intro y
  have hy : (fun v : (k : δ) → ι k ↦ (y : Set.univ → F) ⟨v, trivial⟩) ∈ tensorCode C := by
    rw [mem_tensorCode_iff]; intro i; rw [mem_axisCode_iff]; intro a
    exact (mem_sheafSpace_iff C Set.univ).mp y.2 i a (Set.subset_univ _)
  refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩; ext ⟨v, _⟩; rfl

end Sheaf

section InnerGen

variable [Fintype δ] [DecidableEq δ] [∀ k, DecidableEq (ι k)]

/-- A family of codes `C` is *inner-generated* on `M` if every codeword of `checkProductCode C`
supported inside `M` lies in the span of line codes on lines contained in `M`. -/
def IsInnerGenerated (C : ∀ i, TauCeti.LinearCode F (ι i)) (M : Set ((k : δ) → ι k)) :
    Prop :=
  supportSubmodule (F := F) M ⊓ checkProductCode C ≤
    ⨆ (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (_ : Set.range (linePoint i a) ⊆ M),
      lineCode C i a

/-- Definitional expansion of `CodingTheory.IsInnerGenerated`. -/
theorem isInnerGenerated_def (C : ∀ i, TauCeti.LinearCode F (ι i))
    (M : Set ((k : δ) → ι k)) :
    IsInnerGenerated C M ↔
      supportSubmodule (F := F) M ⊓ checkProductCode C ≤
        ⨆ (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (_ : Set.range (linePoint i a) ⊆ M),
          lineCode C i a := Iff.rfl

/-- Inner-generatedness is equivalent to equality between `supportSubmodule M ⊓ checkProductCode C`
and the span of line codes on lines contained in `M`. -/
theorem isInnerGenerated_iff_eq (C : ∀ i, TauCeti.LinearCode F (ι i))
    (M : Set ((k : δ) → ι k)) :
    IsInnerGenerated C M ↔
      supportSubmodule (F := F) M ⊓ checkProductCode C =
        ⨆ (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (_ : Set.range (linePoint i a) ⊆ M),
          lineCode C i a := by
  have hrev :
      ⨆ (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (_ : Set.range (linePoint i a) ⊆ M),
          lineCode C i a ≤
        supportSubmodule (F := F) M ⊓ checkProductCode C := by
    refine iSup_le fun i ↦ iSup_le fun a ↦ iSup_le fun ha ↦ le_inf ?_ ?_
    · rintro _ ⟨y, _, rfl⟩
      rw [mem_supportSubmodule_iff]
      exact (support_extendLine_subset (F := F) i a y).trans ha
    · exact (lineCode_le_axisCode C i a).trans (le_iSup (fun j ↦ axisCode C j) i)
  exact ⟨fun h ↦ le_antisymm h hrev, fun h ↦ h.le⟩

/-- Every code family is inner-generated on the empty set. -/
theorem isInnerGenerated_empty (C : ∀ i, TauCeti.LinearCode F (ι i)) :
    IsInnerGenerated C (∅ : Set ((k : δ) → ι k)) := by
  intro x ⟨hx, _⟩
  change x ∈ supportSubmodule (F := F) ∅ at hx
  rw [mem_supportSubmodule_iff] at hx
  have hx0 : x = 0 := by ext v; by_contra hne; exact hx hne
  subst hx0; exact Submodule.zero_mem _

/-- Every code family is inner-generated on `Set.univ`. -/
theorem isInnerGenerated_univ [∀ k, Finite (ι k)]
    (C : ∀ i, TauCeti.LinearCode F (ι i)) :
    IsInnerGenerated C (Set.univ : Set ((k : δ) → ι k)) := by
  intro x ⟨_, hx⟩
  rw [checkProductCode_def] at hx
  have hle : ∀ i, axisCode C i ≤
      ⨆ (j : δ) (a : (k : {k // k ≠ j}) → ι k.1) (_ : Set.range (linePoint j a) ⊆ Set.univ),
        lineCode C j a := by
    intro i; rw [axisCode_eq_iSup_lineCode C i]
    exact iSup_le fun a ↦
      le_iSup_of_le i (le_iSup_of_le a (le_iSup_of_le (Set.subset_univ _) le_rfl))
  exact (iSup_le hle) hx

end InnerGen

end SheafAndInner

section ExtendableDuality

private lemma le_map_iff_comap_le_sup_ker {R V W : Type*} [Ring R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {f : V →ₗ[R] W} (hf : Function.Surjective f) (S : Submodule R W) (T : Submodule R V) :
    S ≤ T.map f ↔ S.comap f ≤ T ⊔ LinearMap.ker f := by
  constructor
  · intro h v hv
    obtain ⟨t, ht, htv⟩ := h hv
    have hker : v - t ∈ LinearMap.ker f := by rw [LinearMap.mem_ker, map_sub, htv, sub_self]
    rw [show v = t + (v - t) by abel]
    exact Submodule.add_mem_sup ht hker
  · intro h w hw
    obtain ⟨v, rfl⟩ := hf w
    obtain ⟨t, ht, k, hk, rfl⟩ := Submodule.mem_sup.mp (h hw)
    exact ⟨t, ht, by rw [map_add, LinearMap.mem_ker.mp hk, add_zero]⟩

/-- **Extendability--inner-generated duality**: over any field, a code family `C` is
extendable on `M` iff the family of Euclidean duals `(fun i ↦ (C i).euclideanDual)` is
inner-generated on `M`. -/
theorem isExtendable_iff_isInnerGenerated_euclideanDual {F : Type*} [Field F]
    {δ : Type*} [Fintype δ] [DecidableEq δ]
    {ι : δ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (C : ∀ i, TauCeti.LinearCode F (ι i)) (M : Set ((k : δ) → ι k)) :
    IsExtendable C M ↔ IsInnerGenerated (fun i ↦ (C i).euclideanDual) M := by
  classical
  let res : (((k : δ) → ι k) → F) →ₗ[F] (M → F) :=
    { toFun := fun c v ↦ c v.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective res := fun y ↦
    ⟨fun v ↦ if hv : v ∈ M then y ⟨v, hv⟩ else 0, by ext ⟨v, hv⟩; simp [res, hv]⟩
  have hext_iff : IsExtendable C M ↔ sheafSpace C M ≤ (tensorCode C).map res := by
    constructor
    · intro h y hy; obtain ⟨c, hc⟩ := h ⟨y, hy⟩; exact ⟨c.1, c.2, congrArg Subtype.val hc⟩
    · intro h ⟨y, hy⟩; obtain ⟨c, hc, hcy⟩ := h hy; exact ⟨⟨c, hc⟩, Subtype.ext hcy⟩
  let innerDual : TauCeti.LinearCode F ((k : δ) → ι k) :=
    ⨆ (i : δ) (a : (j : {j // j ≠ i}) → ι j.1) (_ : Set.range (linePoint i a) ⊆ M),
      lineCode (fun j ↦ (C j).euclideanDual) i a
  have hcomap : (sheafSpace C M).comap res = innerDual.euclideanDual := by
    ext y
    rw [Submodule.mem_comap, mem_sheafSpace_iff, Submodule.mem_euclideanDual]
    constructor
    · intro hy z hz
      have hle : innerDual ≤ Submodule.euclideanDual (Submodule.span F {y}) := by
        refine iSup_le fun i ↦ iSup_le fun a ↦ iSup_le fun ha ↦ ?_
        rintro _ ⟨w, hw, rfl⟩
        rw [Submodule.mem_euclideanDual_span]
        intro u hu
        rw [Set.mem_singleton_iff.mp hu, dotProduct_comm, extendLine_dotProduct]
        have hres : restrictLine (F := F) i a y ∈ C i := hy i a ha
        rw [← Submodule.euclideanDual_euclideanDual (C i), Submodule.mem_euclideanDual] at hres
        exact hres w hw
      have hz' := hle hz
      rw [Submodule.mem_euclideanDual_span] at hz'
      rw [dotProduct_comm]; exact hz' rfl
    · intro hy i a ha
      rw [← Submodule.euclideanDual_euclideanDual (C i), Submodule.mem_euclideanDual]
      intro w hw
      change (w ⬝ᵥ restrictLine (F := F) i a y) = 0
      rw [← extendLine_dotProduct (F := F) i a w y]
      exact hy _ (Submodule.mem_iSup_of_mem i
        (Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha ⟨w, hw, rfl⟩)))
  have hker : (LinearMap.ker res).euclideanDual = supportSubmodule (F := F) M := by
    ext c
    rw [Submodule.mem_euclideanDual, mem_supportSubmodule_iff]
    constructor
    · intro hc u hcu; by_contra hmem
      let v : ((k : δ) → ι k) → F := Pi.single u (1 : F)
      have hvker : v ∈ LinearMap.ker res := by
        rw [LinearMap.mem_ker]; ext ⟨m, hm⟩
        have hne : m ≠ u := fun h ↦ hmem (h ▸ hm)
        simp [res, v, hne]
      have heval : v ⬝ᵥ c = c u := by simp [v]
      exact hcu (heval.symm.trans (hc v hvker))
    · intro hc v hv
      rw [LinearMap.mem_ker] at hv
      simp only [dotProduct]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u ∈ M
      · have hvu : v u = 0 := congrFun hv ⟨u, hu⟩
        rw [hvu, zero_mul]
      · have hcu : c u = 0 := by by_contra hne; exact hu (hc hne)
        rw [hcu, mul_zero]
  rw [hext_iff, le_map_iff_comap_le_sup_ker hsurj, hcomap]
  have hdual_iff : innerDual.euclideanDual ≤ tensorCode C ⊔ LinearMap.ker res ↔
      (tensorCode C ⊔ LinearMap.ker res).euclideanDual ≤ innerDual := by
    rw [← Submodule.euclideanDual_le_euclideanDual_iff, Submodule.euclideanDual_euclideanDual]
  rw [hdual_iff, Submodule.euclideanDual_sup, euclideanDual_tensorCode, hker, inf_comm,
    isInnerGenerated_def]

end ExtendableDuality

/-! ### Uniform-length notions, epsilon-closed sets, and product expansion -/

section ProductExpansion

variable {F : Type*} {δ ι₀ : Type*}

/-- A subset `M ⊆ δ → ι₀` is *`ε`-closed* if every axis-parallel line either lies wholly inside
`M` or intersects `M` in at most `ε * |ι₀|` points. -/
def IsEpsilonClosed [Fintype ι₀] [DecidableEq δ] (M : Set (δ → ι₀)) (ε : ℝ) : Prop :=
  ∀ (i : δ) (a : {j // j ≠ i} → ι₀),
    Set.range (linePoint (ι := fun _ ↦ ι₀) i a) ⊆ M ∨
      ((Set.range (linePoint (ι := fun _ ↦ ι₀) i a) ∩ M).ncard : ℝ) ≤
        ε * (Fintype.card ι₀ : ℝ)

/-- Definitional expansion of `CodingTheory.IsEpsilonClosed`. -/
theorem isEpsilonClosed_def [Fintype ι₀] [DecidableEq δ] (M : Set (δ → ι₀)) (ε : ℝ) :
    IsEpsilonClosed M ε ↔
      ∀ (i : δ) (a : {j // j ≠ i} → ι₀),
        Set.range (linePoint (ι := fun _ ↦ ι₀) i a) ⊆ M ∨
          ((Set.range (linePoint (ι := fun _ ↦ ι₀) i a) ∩ M).ncard : ℝ) ≤
            ε * (Fintype.card ι₀ : ℝ) := Iff.rfl

/-- A subset `M ⊆ δ → ι₀` is *`ε`-sparse* if it is `ε`-closed and contains no full line. -/
def IsEpsilonSparse [Fintype ι₀] [DecidableEq δ] (M : Set (δ → ι₀)) (ε : ℝ) : Prop :=
  IsEpsilonClosed M ε ∧
    ∀ (i : δ) (a : {j // j ≠ i} → ι₀), ¬ Set.range (linePoint (ι := fun _ ↦ ι₀) i a) ⊆ M

/-- Definitional expansion of `CodingTheory.IsEpsilonSparse`. -/
theorem isEpsilonSparse_def [Fintype ι₀] [DecidableEq δ] (M : Set (δ → ι₀)) (ε : ℝ) :
    IsEpsilonSparse M ε ↔
      IsEpsilonClosed M ε ∧
        ∀ (i : δ) (a : {j // j ≠ i} → ι₀),
          ¬ Set.range (linePoint (ι := fun _ ↦ ι₀) i a) ⊆ M := Iff.rfl

/-- Every line meets an `ε`-sparse set in at most `ε * |ι₀|` points. -/
theorem IsEpsilonSparse.ncard_inter_le [Fintype ι₀] [DecidableEq δ]
    {M : Set (δ → ι₀)} {ε : ℝ} (hM : IsEpsilonSparse M ε)
    (i : δ) (a : {j // j ≠ i} → ι₀) :
    ((Set.range (linePoint (ι := fun _ ↦ ι₀) i a) ∩ M).ncard : ℝ) ≤
      ε * (Fintype.card ι₀ : ℝ) :=
  (hM.1 i a).resolve_left (hM.2 i a)

/-- When `ι₀` is nonempty and `ε < 1`, `ε`-sparsity is equivalent to every line intersecting `M`
in at most `ε * |ι₀|` points. -/
theorem isEpsilonSparse_iff [Fintype ι₀] [DecidableEq δ] [Nonempty ι₀]
    {M : Set (δ → ι₀)} {ε : ℝ} (hε : ε < 1) :
    IsEpsilonSparse M ε ↔
      ∀ (i : δ) (a : {j // j ≠ i} → ι₀),
        ((Set.range (linePoint (ι := fun _ ↦ ι₀) i a) ∩ M).ncard : ℝ) ≤
          ε * (Fintype.card ι₀ : ℝ) := by
  constructor
  · exact fun h ↦ h.ncard_inter_le
  · intro h
    refine ⟨fun i a ↦ Or.inr (h i a), fun i a hsub ↦ ?_⟩
    have hinter : Set.range (linePoint (ι := fun _ ↦ ι₀) i a) ∩ M =
        Set.range (linePoint (ι := fun _ ↦ ι₀) i a) := Set.inter_eq_left.mpr hsub
    have hcard : (Set.range (linePoint (ι := fun _ ↦ ι₀) i a)).ncard = Fintype.card ι₀ := by
      rw [Set.ncard_range_of_injective (linePoint_injective (ι := fun _ ↦ ι₀) i a),
        Nat.card_eq_fintype_card]
    have hle := h i a
    rw [hinter, hcard] at hle
    have hpos : (0 : ℝ) < (Fintype.card ι₀ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith

/-- The number of `i`-axis lines on which a word `y` has nonzero restriction. -/
def axisWordCount [Semiring F] [DecidableEq F] [Fintype δ] [DecidableEq δ]
    [Fintype ι₀] (i : δ) (y : (δ → ι₀) → F) : ℕ :=
  (Finset.univ.filter fun a : {j // j ≠ i} → ι₀ ↦ restrictLine (F := F) i a y ≠ 0).card

/-- Definitional expansion of `CodingTheory.axisWordCount`. -/
theorem axisWordCount_def [Semiring F] [DecidableEq F] [Fintype δ] [DecidableEq δ]
    [Fintype ι₀] (i : δ) (y : (δ → ι₀) → F) :
    axisWordCount i y =
      (Finset.univ.filter fun a : {j // j ≠ i} → ι₀ ↦
        restrictLine (F := F) i a y ≠ 0).card := rfl

/-- A code family `C` is *`ν`-product expanding* if every codeword `x ∈ checkProductCode C`
decomposes as a sum `∑ i, a i` with `a i ∈ axisCode C i` and
`ν * |ι₀| * ∑ i, axisWordCount i (a i) ≤ hammingNorm x`. -/
def IsProductExpanding [Field F] [DecidableEq F] [Fintype δ] [DecidableEq δ]
    [Fintype ι₀] (C : δ → TauCeti.LinearCode F ι₀) (ν : ℝ) : Prop :=
  ∀ x ∈ checkProductCode C,
    ∃ a : δ → ((δ → ι₀) → F),
      (∀ i, a i ∈ axisCode C i) ∧
        ∑ i, a i = x ∧
          ν * (Fintype.card ι₀ : ℝ) * ∑ i, (axisWordCount i (a i) : ℝ) ≤ (hammingNorm x : ℝ)

/-- Definitional expansion of `CodingTheory.IsProductExpanding`. -/
theorem isProductExpanding_def [Field F] [DecidableEq F] [Fintype δ] [DecidableEq δ]
    [Fintype ι₀] (C : δ → TauCeti.LinearCode F ι₀) (ν : ℝ) :
    IsProductExpanding C ν ↔
      ∀ x ∈ checkProductCode C,
        ∃ a : δ → ((δ → ι₀) → F),
          (∀ i, a i ∈ axisCode C i) ∧
            ∑ i, a i = x ∧
              ν * (Fintype.card ι₀ : ℝ) * ∑ i, (axisWordCount i (a i) : ℝ) ≤
                (hammingNorm x : ℝ) := Iff.rfl

/-- A code family `C` is *two-sided `ν`-product expanding* if both `C` and its Euclidean dual
family are `ν`-product expanding. -/
def IsTwoSidedProductExpanding [Field F] [DecidableEq F] [Fintype δ] [DecidableEq δ]
    [Fintype ι₀] (C : δ → TauCeti.LinearCode F ι₀) (ν : ℝ) : Prop :=
  IsProductExpanding C ν ∧ IsProductExpanding (fun i ↦ (C i).euclideanDual) ν

/-- Definitional expansion of `CodingTheory.IsTwoSidedProductExpanding`. -/
theorem isTwoSidedProductExpanding_def [Field F] [DecidableEq F] [Fintype δ] [DecidableEq δ]
    [Fintype ι₀] (C : δ → TauCeti.LinearCode F ι₀) (ν : ℝ) :
    IsTwoSidedProductExpanding C ν ↔
      IsProductExpanding C ν ∧ IsProductExpanding (fun i ↦ (C i).euclideanDual) ν := Iff.rfl

private def planeSet {δ ι₀ : Type*} (P : Finset δ × (δ → ι₀)) : Set (δ → ι₀) :=
  {v | ∀ j ∉ P.1, v j = P.2 j}

private lemma mem_planeSet_of_line_inter {δ ι₀ : Type*} [DecidableEq δ]
    {P : Finset δ × (δ → ι₀)} {i : δ} {b : {j // j ≠ i} → ι₀}
    (hi : i ∈ P.1) (hne : (planeSet P ∩ Set.range (linePoint (ι := fun _ ↦ ι₀) i b)).Nonempty) :
    Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ⊆ planeSet P := by
  rintro _ ⟨t, rfl⟩ j hj
  obtain ⟨_, hvP, t₀, rfl⟩ := hne
  have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
  exact (linePoint_apply_ne (ι := fun _ ↦ ι₀) i b t hji).trans
    ((linePoint_apply_ne (ι := fun _ ↦ ι₀) i b t₀ hji).symm.trans (hvP j hj))

private lemma line_subset_planeSet_mem {δ ι₀ : Type*} [DecidableEq δ] [Fintype ι₀]
    {P : Finset δ × (δ → ι₀)} {i : δ} {b : {j // j ≠ i} → ι₀}
    (hcard : 2 ≤ Fintype.card ι₀)
    (hsub : Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ⊆ planeSet P) :
    i ∈ P.1 := by
  by_contra hi
  have hnt : Nontrivial ι₀ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t₁, t₂, ht⟩ := exists_pair_ne ι₀
  have h1 := hsub ⟨t₁, rfl⟩ i hi
  have h2 := hsub ⟨t₂, rfl⟩ i hi
  simp only [linePoint_apply_self] at h1 h2
  exact ht (h1.trans h2.symm)

private lemma card_lines_in_planeSet_le {δ ι₀ : Type*} [DecidableEq δ]
    [Fintype ι₀] [Nonempty ι₀]
    (P : Finset δ × (δ → ι₀)) (i : δ) (hi : i ∈ P.1)
    (s : Finset ({j // j ≠ i} → ι₀))
    (hs : ∀ b ∈ s, Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ⊆ planeSet P) :
    s.card ≤ (Fintype.card ι₀) ^ (P.1.card - 1) := by
  classical
  let φ : s → (P.1.erase i → ι₀) := fun b j ↦ b.1 ⟨j.1, Finset.ne_of_mem_erase j.2⟩
  have hinj : Function.Injective φ := by
    rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ hfeq
    refine Subtype.ext (funext fun ⟨j, hj⟩ ↦ ?_)
    by_cases hjP : j ∈ P.1
    · exact congrFun hfeq ⟨j, Finset.mem_erase.mpr ⟨hj, hjP⟩⟩
    · obtain ⟨t₀⟩ := ‹Nonempty ι₀›
      have h1 : linePoint (ι := fun _ ↦ ι₀) i b₁ t₀ j = P.2 j := hs b₁ hb₁ ⟨t₀, rfl⟩ j hjP
      have h2 : linePoint (ι := fun _ ↦ ι₀) i b₂ t₀ j = P.2 j := hs b₂ hb₂ ⟨t₀, rfl⟩ j hjP
      simp only [linePoint_apply_ne (ι := fun _ ↦ ι₀) i _ t₀ hj] at h1 h2
      exact h1.trans h2.symm
  have hle : Fintype.card s ≤ Fintype.card (P.1.erase i → ι₀) :=
    Fintype.card_le_of_injective φ hinj
  rwa [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe,
    Finset.card_erase_of_mem hi] at hle

/-- **Product expansion from inner-generatedness on `ε`-closed sets**: over any field `F`, if
`δ` is nonempty, `0 < ε ≤ 1`, and `C : δ → LinearCode F ι₀` is inner-generated on every
`ε`-closed subset `M ⊆ δ → ι₀`, then `C` is `ν`-product expanding with
`ν = ε ^ |δ| / (|δ| * (2 ^ |δ| + 1) ^ |δ|)`. -/
theorem isProductExpanding_of_forall_isEpsilonClosed_isInnerGenerated
    {F : Type*} [Field F] [DecidableEq F]
    {δ ι₀ : Type*} [Fintype δ] [DecidableEq δ] [Nonempty δ] [Fintype ι₀] [DecidableEq ι₀]
    (C : δ → TauCeti.LinearCode F ι₀) {ε : ℝ} (hεpos : 0 < ε) (hεle : ε ≤ 1)
    (hgen : ∀ M : Set (δ → ι₀), IsEpsilonClosed M ε → IsInnerGenerated C M) :
    IsProductExpanding C
      (ε ^ Fintype.card δ /
        ((Fintype.card δ : ℝ) * ((2 : ℝ) ^ Fintype.card δ + 1) ^ Fintype.card δ)) := by
  classical
  let D : ℕ := Fintype.card δ
  let n : ℕ := Fintype.card ι₀
  let ν : ℝ := ε ^ D / ((D : ℝ) * ((2 : ℝ) ^ D + 1) ^ D)
  have hDpos : 1 ≤ D := Fintype.card_pos
  have hν_nonneg : 0 ≤ ν := by positivity
  have hν_le_one : ν ≤ 1 := by
    have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    have hpow : (1 : ℝ) ≤ ((2 : ℝ) ^ D + 1) ^ D := one_le_pow₀ (by linarith)
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDpos
    exact div_le_one_of_le₀ ((pow_le_one₀ hεpos.le hεle).trans (by nlinarith)) (by positivity)
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨fun _ ↦ 0, fun i ↦ (axisCode C i).zero_mem, Finset.sum_const_zero,
      by simp [axisWordCount]⟩
  · obtain ⟨v₀⟩ : Nonempty (δ → ι₀) := by
      by_contra h; rw [not_nonempty_iff] at h; exact hx0 (funext fun v ↦ h.elim v)
    let t₀ : ι₀ := v₀ (Classical.arbitrary δ)
    have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨t₀⟩
    by_cases hn1 : n = 1
    · have huniq : ∀ v : δ → ι₀, v = v₀ := fun v ↦
        @Subsingleton.elim _ (Fintype.card_le_one_iff_subsingleton.mp (by
          rw [Fintype.card_fun]; change n ^ D ≤ 1; rw [hn1, one_pow])) v v₀
      obtain ⟨b, hbmem, hbsum⟩ := (mem_checkProductCode_iff C).mp hx
      obtain ⟨j₀, hj₀⟩ : ∃ j : δ, b j ≠ 0 := by
        by_contra hnone; push Not at hnone
        exact hx0 (hbsum ▸ Finset.sum_eq_zero fun j _ ↦ hnone j)
      have hj₀v : b j₀ v₀ ≠ 0 := fun h0 ↦ hj₀ (funext fun v ↦ by simp [huniq v, h0])
      have hxmem : x ∈ axisCode C j₀ := by
        rw [show x = (x v₀ * (b j₀ v₀)⁻¹) • b j₀ from by ext v; rw [huniq v]; simp [hj₀v]]
        exact (axisCode C j₀).smul_mem _ (hbmem j₀)
      let a : δ → ((δ → ι₀) → F) := fun j ↦ if j = j₀ then x else 0
      refine ⟨a, fun j ↦ by by_cases hj : j = j₀ <;> simp [a, hj, hxmem], by simp [a], ?_⟩
      have hwt_pos : 1 ≤ hammingNorm x := by
        rw [TauCeti.hammingNorm_eq_ncard_support]
        exact (Set.ncard_pos (Set.toFinite _)).mpr
          ⟨v₀, fun h0 ↦ hx0 (funext fun v ↦ by simp [huniq v, h0])⟩
      have hwc_j0 : axisWordCount j₀ x ≤ 1 := (Finset.card_le_univ _).trans_eq (by
        rw [Fintype.card_fun]; change n ^ Fintype.card {j // j ≠ j₀} = 1; rw [hn1, one_pow])
      have hsum_wc : ∑ j : δ, (axisWordCount j (a j) : ℝ) ≤ 1 := by
        have heq : ∑ j : δ, axisWordCount j (a j) = axisWordCount j₀ x := by
          rw [Finset.sum_eq_single j₀]
          · simp [a]
          · intro j _ hj; simp [a, hj, axisWordCount]
          · exact fun h ↦ absurd (Finset.mem_univ j₀) h
        exact_mod_cast (heq ▸ hwc_j0)
      calc ν * (n : ℝ) * ∑ j : δ, (axisWordCount j (a j) : ℝ)
            ≤ ν * (n : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hsum_wc (mul_nonneg hν_nonneg (Nat.cast_nonneg n))
        _ = ν := by simp [hn1]
        _ ≤ 1 := hν_le_one
        _ ≤ (hammingNorm x : ℝ) := by exact_mod_cast hwt_pos
    · have hn2 : 2 ≤ n := by omega
      have hne_i0 : Nonempty ι₀ := ⟨t₀⟩
      let α : ℝ := ε / ((2 : ℝ) ^ (D - 1) + 1)
      have hα_pos : 0 < α := by positivity
      have hα_le_one : α ≤ 1 := by
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (D - 1) := one_le_pow₀ (by norm_num)
        exact div_le_one_of_le₀ (hεle.trans (by linarith)) (by positivity)
      let planeWeight : Finset δ × (δ → ι₀) → ℝ := fun P ↦ α ^ P.1.card * (n : ℝ) ^ P.1.card
      have hw_nonneg : ∀ P, 0 ≤ planeWeight P := fun P ↦ by positivity
      let allPlanes : Finset (Finset δ × (δ → ι₀)) :=
        (Finset.univ ×ˢ (Finset.univ : Finset (δ → ι₀))).filter
          (fun P ↦ ∀ j ∈ P.1, P.2 j = t₀)
      let Sfin : Finset (δ → ι₀) := Finset.univ.filter (fun v ↦ x v ≠ 0)
      let S : Set (δ → ι₀) := Function.support x
      have hSfin_card : Sfin.card = hammingNorm x := by
        rw [TauCeti.hammingNorm_eq_ncard_support, ← Set.ncard_coe_finset Sfin]
        congr 1; ext v; simp [Sfin]
      let P0 : Finset (Finset δ × (δ → ι₀)) := Sfin.image (fun v ↦ (∅, v))
      have hP0_sub : P0 ⊆ allPlanes := fun P hP ↦ by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hP; simp [allPlanes]
      have hP0_cov : S ⊆ ⋃ P ∈ P0, planeSet P := fun v hv ↦ Set.mem_iUnion₂.mpr
        ⟨(∅, v), Finset.mem_image_of_mem _ (by simpa [Sfin, S] using hv), fun _ _ ↦ rfl⟩
      let fam : Finset (Finset (Finset δ × (δ → ι₀))) :=
        allPlanes.powerset.filter (fun cov ↦ S ⊆ ⋃ P ∈ cov, planeSet P)
      obtain ⟨cov, hcov_mem, hcov_min⟩ := Finset.exists_min_image fam
        (fun cov ↦ ∑ P ∈ cov, planeWeight P)
        ⟨P0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP0_sub, hP0_cov⟩⟩
      have hcov_sub : cov ⊆ allPlanes :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hcov_mem).1
      have hcov_cov : S ⊆ ⋃ P ∈ cov, planeSet P := (Finset.mem_filter.mp hcov_mem).2
      let M : Set (δ → ι₀) := ⋃ P ∈ cov, planeSet P
      have hcompress : ∀ (i : δ) (b : {j // j ≠ i} → ι₀) (I : Finset δ),
            I ⊆ Finset.univ.erase i → ((cov.filter fun P ↦ P.1 = I ∧
              (planeSet P ∩ Set.range (linePoint (ι := fun _ ↦ ι₀) i b)).Nonempty).card : ℝ) ≤
              α * (n : ℝ) := by
        intro i b I hI
        have hiI : i ∉ I := fun h ↦ (Finset.mem_erase.mp (hI h)).1 rfl
        let covI := cov.filter fun P ↦
          P.1 = I ∧ (planeSet P ∩ Set.range (linePoint (ι := fun _ ↦ ι₀) i b)).Nonempty
        let Q : Finset δ × (δ → ι₀) := (insert i I, fun j ↦
          if hj : j ∈ insert i I then t₀
          else b ⟨j, fun hji ↦ hj (hji ▸ Finset.mem_insert_self i I)⟩)
        have hQ_all : Q ∈ allPlanes := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            fun j hj ↦ by simp [Q, hj]⟩
        have hsub_Q : ∀ P ∈ covI, planeSet P ⊆ planeSet Q := by
          intro P hP v hv j hjQ
          have hP' := Finset.mem_filter.mp hP
          obtain ⟨_, huP, t, rfl⟩ := hP'.2.2
          have hjI : j ∉ P.1 := by rw [hP'.2.1]; exact fun h ↦ hjQ (Finset.mem_insert_of_mem h)
          have hji : j ≠ i := fun h ↦ hjQ (h ▸ Finset.mem_insert_self i I)
          rw [hv j hjI, ← huP j hjI, linePoint_apply_ne (ι := fun _ ↦ ι₀) i b t hji]
          simp [Q, hjQ]
        let cov' := insert Q (cov \ covI)
        have hcov'_fam : cov' ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun P hP ↦
          (Finset.mem_insert.mp hP).elim (fun h ↦ h ▸ hQ_all)
            (fun h ↦ hcov_sub (Finset.sdiff_subset h)), fun v hv ↦ by
          obtain ⟨P, hP, hvP⟩ := Set.mem_iUnion₂.mp (hcov_cov hv)
          by_cases hPI : P ∈ covI
          · exact Set.mem_iUnion₂.mpr ⟨Q, Finset.mem_insert_self _ _, hsub_Q P hPI hvP⟩
          · exact Set.mem_iUnion₂.mpr
              ⟨P, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hP, hPI⟩), hvP⟩⟩
        have hmin := hcov_min cov' hcov'_fam
        have hsum_split : ∑ P ∈ cov, planeWeight P =
            ∑ P ∈ cov \ covI, planeWeight P + ∑ P ∈ covI, planeWeight P :=
          (Finset.sum_sdiff (Finset.filter_subset _ cov)).symm
        have hsum_insert : ∑ P ∈ cov', planeWeight P ≤
            planeWeight Q + ∑ P ∈ cov \ covI, planeWeight P := by
          dsimp only [cov']; by_cases hQmem : Q ∈ cov \ covI
          · rw [Finset.insert_eq_of_mem hQmem]; linarith [hw_nonneg Q]
          · rw [Finset.sum_insert hQmem]
        have hpot : ∑ P ∈ covI, planeWeight P ≤ planeWeight Q := by linarith
        have hLHS : ∑ P ∈ covI, planeWeight P =
            (covI.card : ℝ) * (α ^ I.card * (n : ℝ) ^ I.card) := by
          rw [Finset.sum_congr rfl (g := fun _ ↦ α ^ I.card * (n : ℝ) ^ I.card)
            (fun P hP ↦ by simp [planeWeight, (Finset.mem_filter.mp hP).2.1]),
            Finset.sum_const, nsmul_eq_mul]
        have hRHS : planeWeight Q = (α * (n : ℝ)) * (α ^ I.card * (n : ℝ) ^ I.card) := by
          simp only [planeWeight, Q, Finset.card_insert_of_notMem hiI]; ring
        rw [hLHS, hRHS] at hpot
        have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        exact le_of_mul_le_mul_right hpot (by positivity)
      have hsparse_bound : ∀ (i : δ) (b : {j // j ≠ i} → ι₀),
            (∀ P ∈ cov, ¬ Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ⊆ planeSet P) →
            ((Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ∩ M).ncard : ℝ) < ε * (n : ℝ) := by
        intro i b hno
        let hitPt : Finset δ × (δ → ι₀) → δ → ι₀ :=
          fun P ↦ linePoint (ι := fun _ ↦ ι₀) i b (P.2 i)
        let hits := cov.filter fun P ↦
          i ∉ P.1 ∧ (planeSet P ∩ Set.range (linePoint (ι := fun _ ↦ ι₀) i b)).Nonempty
        let ℓfin := (Finset.univ : Finset ι₀).image (linePoint (ι := fun _ ↦ ι₀) i b)
        have hsub_hits : ℓfin.filter (· ∈ M) ⊆ hits.image hitPt := fun v hv ↦ by
          rw [Finset.mem_filter] at hv; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv.1
          obtain ⟨P, hP, hvP⟩ := Set.mem_iUnion₂.mp hv.2
          have hiP : i ∉ P.1 :=
            fun hi ↦ hno P hP (mem_planeSet_of_line_inter hi ⟨_, hvP, t, rfl⟩)
          have hti : t = P.2 i := by simpa using hvP i hiP
          exact Finset.mem_image.mpr ⟨P, Finset.mem_filter.mpr
            ⟨hP, hiP, ⟨linePoint (ι := fun _ ↦ ι₀) i b t, hvP, t, rfl⟩⟩, by simp [hitPt, hti]⟩
        have hncard_eq : (Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ∩ M).ncard =
            (ℓfin.filter (· ∈ M)).card := by
          rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [ℓfin, Set.mem_range]
        have hcard_le_sum : hits.card ≤ ∑ I ∈ (Finset.univ.erase i).powerset,
            (cov.filter fun P ↦ P.1 = I ∧
              (planeSet P ∩ Set.range (linePoint (ι := fun _ ↦ ι₀) i b)).Nonempty).card := by
          refine (Finset.card_le_card fun P hP ↦ ?_).trans Finset.card_biUnion_le
          obtain ⟨hPcov, hiP, hne⟩ := Finset.mem_filter.mp hP
          exact Finset.mem_biUnion.mpr ⟨P.1, Finset.mem_powerset.mpr fun j hjP ↦
            Finset.mem_erase.mpr ⟨fun hji ↦ hiP (hji ▸ hjP), Finset.mem_univ j⟩,
            Finset.mem_filter.mpr ⟨hPcov, rfl, hne⟩⟩
        have hcast_le : ((Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ∩ M).ncard : ℝ) ≤
            (2 : ℝ) ^ (D - 1) * (α * (n : ℝ)) := by
          calc ((Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ∩ M).ncard : ℝ)
                = ((ℓfin.filter (· ∈ M)).card : ℝ) := by rw [hncard_eq]
            _ ≤ ((hits.image hitPt).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_hits
            _ ≤ (hits.card : ℝ) := by exact_mod_cast Finset.card_image_le
            _ ≤ ∑ I ∈ (Finset.univ.erase i).powerset,
                  ((cov.filter fun P ↦ P.1 = I ∧ (planeSet P ∩
                    Set.range (linePoint (ι := fun _ ↦ ι₀) i b)).Nonempty).card : ℝ) := by
                  exact_mod_cast hcard_le_sum
            _ ≤ ∑ _ ∈ (Finset.univ.erase i).powerset, (α * (n : ℝ)) :=
                  Finset.sum_le_sum fun I hI ↦ hcompress i b I (Finset.mem_powerset.mp hI)
            _ = (2 : ℝ) ^ (D - 1) * (α * (n : ℝ)) := by
                  rw [Finset.sum_const, Finset.card_powerset,
                    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul]
                  norm_cast
        have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        have hmul_eq : ((2 : ℝ) ^ (D - 1) + 1) * (α * (n : ℝ)) = ε * (n : ℝ) := by
          have hden_ne : (2 : ℝ) ^ (D - 1) + 1 ≠ 0 := by positivity
          dsimp [α]; field_simp [hden_ne]
        exact hcast_le.trans_lt (hmul_eq ▸ mul_lt_mul_of_pos_right (by linarith)
          (mul_pos hα_pos hn_real))
      have hclosed : IsEpsilonClosed M ε := fun i b ↦ by
        by_cases hsub : Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ⊆ M
        · exact Or.inl hsub
        · exact Or.inr (le_of_lt (hsparse_bound i b fun P hP hPsub ↦ hsub
            (hPsub.trans (Set.subset_biUnion_of_mem (u := fun P ↦ planeSet P) hP))))
      have hline_cover : ∀ (i : δ) (b : {j // j ≠ i} → ι₀),
            Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ⊆ M →
            ∃ P ∈ cov, Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ⊆ planeSet P := by
        intro i b hsub; by_contra hnone; push Not at hnone
        have hlt := hsparse_bound i b hnone
        have hinter : Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ∩ M =
            Set.range (linePoint (ι := fun _ ↦ ι₀) i b) := Set.inter_eq_left.mpr hsub
        have hcard : (Set.range (linePoint (ι := fun _ ↦ ι₀) i b)).ncard = n := by
          rw [Set.ncard_range_of_injective (linePoint_injective (ι := fun _ ↦ ι₀) i b),
            Nat.card_eq_fintype_card]
        rw [hinter, hcard] at hlt
        have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        nlinarith
      let L : δ → TauCeti.LinearCode F (δ → ι₀) := fun i ↦ ⨆ (b : {j // j ≠ i} → ι₀)
        (_ : Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ⊆ M), lineCode C i b
      have hx_inner : x ∈ ⨆ i, L i :=
        hgen M hclosed ⟨(mem_supportSubmodule_iff (F := F) M).mpr fun _ h ↦ hcov_cov h, hx⟩
      obtain ⟨a, haL, hasum⟩ : ∃ a : δ → ((δ → ι₀) → F), (∀ i, a i ∈ L i) ∧ ∑ i, a i = x := by
        rw [Submodule.mem_iSup_iff_exists_finsupp] at hx_inner
        obtain ⟨f, hf, hsum⟩ := hx_inner; refine ⟨fun i ↦ f i, fun i ↦ hf i, ?_⟩
        rw [Finsupp.sum_fintype f (fun _ xi ↦ xi) (fun _ ↦ rfl)] at hsum; exact hsum
      refine ⟨a, fun i ↦ (iSup_le fun b ↦ iSup_le fun _ ↦ lineCode_le_axisCode C i b) (haL i),
        hasum, ?_⟩
      have hwc_sub : ∀ i b, restrictLine (F := F) i b (a i) ≠ 0 →
            Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ⊆ M := fun i b hne ↦ by
        by_contra hnot
        have hker : L i ≤ LinearMap.ker (restrictLine (F := F) i b) := by
          refine iSup_le fun b' ↦ iSup_le fun hb' ↦ ?_; rintro _ ⟨y, _, rfl⟩
          rw [LinearMap.mem_ker]
          exact restrictLine_extendLine_of_ne (F := F) (ι := fun _ ↦ ι₀)
            (fun h ↦ hnot (by subst h; exact hb')) y
        exact hne (LinearMap.mem_ker.mp (hker (haL i)))
      let cnt : (Finset δ × (δ → ι₀)) → δ → ℕ := fun P i ↦
        (Finset.univ.filter fun b : {j // j ≠ i} → ι₀ ↦
          Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ⊆ planeSet P).card
      have hwc_le : ∀ i : δ, axisWordCount i (a i) ≤ ∑ P ∈ cov, cnt P i := fun i ↦ by
        refine (Finset.card_le_card fun b hb ↦ ?_).trans Finset.card_biUnion_le
        obtain ⟨P, hP, hPsub⟩ := hline_cover i b (hwc_sub i b (Finset.mem_filter.mp hb).2)
        exact Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hPsub⟩⟩
      have hplane_bound : ∀ P ∈ cov,
          ν * (n : ℝ) * ∑ i : δ, (cnt P i : ℝ) ≤ planeWeight P := by
        intro P _
        have hcnt_zero : ∀ i ∉ P.1, cnt P i = 0 := fun i hi ↦ by
          have hemp : Finset.univ.filter (fun b : {j // j ≠ i} → ι₀ ↦
              Set.range (linePoint (ι := fun _ ↦ ι₀) i b) ⊆ planeSet P) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun b _ hsub ↦
              hi (line_subset_planeSet_mem hn2 hsub)
          simp [cnt, hemp]
        by_cases hP_empty : P.1 = ∅
        · have hzero : ∑ i : δ, (cnt P i : ℝ) = 0 := Finset.sum_eq_zero fun i _ ↦ by
            simp [hcnt_zero i (hP_empty ▸ Finset.notMem_empty i)]
          rw [hzero, mul_zero]; exact hw_nonneg P
        · have hk_pos : 1 ≤ P.1.card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP_empty)
          have hk_le : P.1.card ≤ D := Finset.card_le_univ P.1
          have hsum_lines : ∑ i : δ, cnt P i ≤ D * n ^ (P.1.card - 1) := by
            calc ∑ i : δ, cnt P i
                ≤ ∑ i : δ, if i ∈ P.1 then n ^ (P.1.card - 1) else 0 :=
                    Finset.sum_le_sum fun i _ ↦ by
                      split_ifs with hi
                      · exact card_lines_in_planeSet_le P i hi _
                          (fun b hb ↦ (Finset.mem_filter.mp hb).2)
                      · simp [hcnt_zero i hi]
              _ = P.1.card * n ^ (P.1.card - 1) := by
                    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]; simp
              _ ≤ D * n ^ (P.1.card - 1) := Nat.mul_le_mul_right _ hk_le
          have hstep1 := mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_lines :
            ∑ i : δ, (cnt P i : ℝ) ≤ (D : ℝ) * (n : ℝ) ^ (P.1.card - 1))
            (mul_nonneg hν_nonneg (Nat.cast_nonneg n))
          have hpow_n : (n : ℝ) * (n : ℝ) ^ (P.1.card - 1) = (n : ℝ) ^ P.1.card := by
            conv_rhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
          have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hstep2 : ν * (n : ℝ) * ((D : ℝ) * (n : ℝ) ^ (P.1.card - 1)) =
              (ε / ((2 : ℝ) ^ D + 1)) ^ D * (n : ℝ) ^ P.1.card := by
            calc ν * (n : ℝ) * ((D : ℝ) * (n : ℝ) ^ (P.1.card - 1))
                  = (ε ^ D / ((D : ℝ) * ((2 : ℝ) ^ D + 1) ^ D)) * (D : ℝ) *
                      ((n : ℝ) * (n : ℝ) ^ (P.1.card - 1)) := by ring
              _ = (ε / ((2 : ℝ) ^ D + 1)) ^ D * (n : ℝ) ^ P.1.card := by
                    rw [hpow_n, div_pow]; field_simp [hD_ne]
          have h2pow : (2 : ℝ) ^ (D - 1) ≤ (2 : ℝ) ^ D :=
            pow_le_pow_right₀ (by norm_num) (Nat.sub_le D 1)
          have hbase_le : ε / ((2 : ℝ) ^ D + 1) ≤ α :=
            div_le_div_of_nonneg_left hεpos.le (by positivity) (by linarith)
          have hpow_eps : (ε / ((2 : ℝ) ^ D + 1)) ^ D ≤ α ^ P.1.card :=
            (pow_le_pow_left₀ (by positivity) hbase_le D).trans
              (pow_le_pow_of_le_one hα_pos.le hα_le_one hk_le)
          have hstep3 := mul_le_mul_of_nonneg_right hpow_eps
            (by positivity : 0 ≤ (n : ℝ) ^ P.1.card)
          exact (hstep1.trans_eq hstep2).trans hstep3
      have htotal_wc : ν * (n : ℝ) * ∑ i : δ, (axisWordCount i (a i) : ℝ) ≤
          ∑ P ∈ cov, planeWeight P := by
        have h1 : ∑ i : δ, (axisWordCount i (a i) : ℝ) ≤ ∑ P ∈ cov, ∑ i : δ, (cnt P i : ℝ) := by
          rw [Finset.sum_comm]; exact_mod_cast Finset.sum_le_sum fun i _ ↦ hwc_le i
        calc ν * (n : ℝ) * ∑ i : δ, (axisWordCount i (a i) : ℝ)
            ≤ ν * (n : ℝ) * ∑ P ∈ cov, ∑ i : δ, (cnt P i : ℝ) :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg hν_nonneg (Nat.cast_nonneg n))
          _ = ∑ P ∈ cov, ν * (n : ℝ) * ∑ i : δ, (cnt P i : ℝ) := Finset.mul_sum ..
          _ ≤ ∑ P ∈ cov, planeWeight P := Finset.sum_le_sum hplane_bound
      have hP0_bound : ∑ P ∈ P0, planeWeight P ≤ (hammingNorm x : ℝ) := by
        have hcongr : ∑ P ∈ P0, planeWeight P = ∑ _ ∈ P0, (1 : ℝ) :=
          Finset.sum_congr rfl fun P hP ↦ by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hP; simp [planeWeight]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, ← hSfin_card]
        exact_mod_cast Finset.card_image_le
      exact htotal_wc.trans ((hcov_min P0 (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hP0_sub, hP0_cov⟩)).trans hP0_bound)

end ProductExpansion

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

private lemma fin_two_cases (t : Fin 2) : t = 0 ∨ t = 1 := by
  fin_cases t <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma linePoint_update_coord {δ ι₀ : Type*} [DecidableEq δ] (i : δ) (v : δ → ι₀)
    (t : ι₀) :
    linePoint (ι := fun _ ↦ ι₀) i (fun j ↦ v j.1) t = fun k ↦ if k = i then t else v k :=
  funext fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]

private lemma linePoint_self_coord {δ ι₀ : Type*} [DecidableEq δ] (i : δ) (v : δ → ι₀) :
    linePoint (ι := fun _ ↦ ι₀) i (fun j ↦ v j.1) (v i) = v :=
  (linePoint_update_coord i v (v i)).trans (funext fun k ↦ by
    split_ifs with hk
    · exact hk ▸ rfl
    · rfl)

private lemma mem_repetitionCode_fin_two_iff (y : Fin 2 → ZMod 2) :
    y ∈ TauCeti.repetitionCode (ZMod 2) (Fin 2) ↔ y 0 = y 1 := by
  rw [TauCeti.mem_repetitionCode]
  exact ⟨by rintro ⟨a, rfl⟩; rfl, fun h ↦ ⟨y 0, funext fun i ↦ by fin_cases i <;> simp [h]⟩⟩

private lemma linePoint_fin_two_zero (b : {j : Fin 2 // j ≠ 0} → Fin 2) (t : Fin 2) :
    linePoint (ι := fun _ : Fin 2 ↦ Fin 2) 0 b t = ![t, b ⟨1, by decide⟩] :=
  funext fun k ↦ by fin_cases k <;> simp

private lemma linePoint_fin_two_one (b : {j : Fin 2 // j ≠ 1} → Fin 2) (t : Fin 2) :
    linePoint (ι := fun _ : Fin 2 ↦ Fin 2) 1 b t = ![b ⟨0, by decide⟩, t] :=
  funext fun k ↦ by fin_cases k <;> simp

private lemma sum_fin_two_grid {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 2) → M) :
    ∑ v : Fin 2 → Fin 2, f v = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 := ⟨fun v ↦ (v 0, v 1), fun p ↦ ![p.1, p.2],
    fun v ↦ funext fun i ↦ by fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.sum_equiv e f (fun p ↦ f ![p.1, p.2]) (fun v ↦ congrArg f (e.left_inv v).symm),
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  abel

private lemma fin_two_grid_eq_cases (v : Fin 2 → Fin 2) :
    v = ![0, 0] ∨ v = ![0, 1] ∨ v = ![1, 0] ∨ v = ![1, 1] := by
  rcases fin_two_cases (v 0) with h0 | h0 <;> rcases fin_two_cases (v 1) with h1 | h1 <;>
    simp [funext_iff, Fin.forall_fin_two, h0, h1]

private lemma axisWordCount_fin_two_le_one {i : Fin 2} {y : (Fin 2 → Fin 2) → ZMod 2}
    (bz : {j : Fin 2 // j ≠ i} → Fin 2) (hbz : restrictLine i bz y = 0) :
    axisWordCount i y ≤ 1 := by
  have hle := Finset.card_le_card (s := Finset.univ.filter fun b : {j : Fin 2 // j ≠ i} →
      Fin 2 ↦ restrictLine i b y ≠ 0) (t := Finset.univ.erase bz) fun b hb ↦
    Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hb).2 (h ▸ hbz), Finset.mem_univ b⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ bz), Finset.card_univ, Fintype.card_fun] at hle
  simpa [axisWordCount] using hle

private lemma const_repetitionCode_selfDual :
    (fun _ : Fin 2 ↦ (TauCeti.repetitionCode (ZMod 2) (Fin 2)).euclideanDual) =
      (fun _ : Fin 2 ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2)) := by
  ext i y
  rw [TauCeti.euclideanDual_repetitionCode, TauCeti.mem_singleParityCheckCode,
    Fin.sum_univ_two, mem_repetitionCode_fin_two_iff]
  exact ⟨zmod2_eq_of_add_eq_zero, fun h ↦ h ▸ zmod2_add_self (y 0)⟩

private lemma mem_checkProductCode_repetitionCode_fin_two_iff
    (x : (Fin 2 → Fin 2) → ZMod 2) :
    x ∈ checkProductCode (fun _ : Fin 2 ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2)) ↔
      x ![0, 0] + x ![0, 1] + x ![1, 0] + x ![1, 1] = 0 := by
  let C : Fin 2 → TauCeti.LinearCode (ZMod 2) (Fin 2) :=
    fun _ ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2)
  rw [show checkProductCode C = (tensorCode C).euclideanDual by
    rw [euclideanDual_tensorCode C, const_repetitionCode_selfDual], Submodule.mem_euclideanDual]
  constructor
  · intro hx
    have h1 : (fun _ : Fin 2 → Fin 2 ↦ (1 : ZMod 2)) ∈ tensorCode C := by
      rw [mem_tensorCode_iff]; intro i; rw [mem_axisCode_iff]; intro a
      exact (mem_repetitionCode_fin_two_iff _).mpr rfl
    have hdot := hx _ h1
    simp only [dotProduct, one_mul] at hdot; rwa [sum_fin_two_grid] at hdot
  · intro hxsum y hy
    rw [mem_tensorCode_iff] at hy
    have h00 : y ![0, 0] = y ![0, 1] := by simpa [restrictLine, linePoint_fin_two_one] using
      (mem_repetitionCode_fin_two_iff _).mp ((mem_axisCode_iff C 1).mp (hy 1) (fun _ ↦ 0))
    have h01 : y ![0, 0] = y ![1, 0] := by simpa [restrictLine, linePoint_fin_two_zero] using
      (mem_repetitionCode_fin_two_iff _).mp ((mem_axisCode_iff C 0).mp (hy 0) (fun _ ↦ 0))
    have h11 : y ![1, 0] = y ![1, 1] := by simpa [restrictLine, linePoint_fin_two_one] using
      (mem_repetitionCode_fin_two_iff _).mp ((mem_axisCode_iff C 1).mp (hy 1) (fun _ ↦ 1))
    simp only [dotProduct]
    rw [sum_fin_two_grid (fun v ↦ y v * x v), ← h11, ← h01, h00]
    rcases zmod2_cases (y ![0, 1]) with hy0 | hy0 <;> simp [hy0, hxsum]

/-- Over any semiring, on `Fin 2 → Fin 2`, any `ε`-closed subset with `ε < 1 / 2` is either empty
or `Set.univ`, so every `2`-by-`2` code family is inner-generated on it. -/
theorem isInnerGenerated_of_isEpsilonClosed_fin_two {F : Type*} [Semiring F]
    (C : Fin 2 → TauCeti.LinearCode F (Fin 2))
    {M : Set (Fin 2 → Fin 2)} {ε : ℝ} (hε : ε < 1 / 2) (hM : IsEpsilonClosed M ε) :
    IsInnerGenerated C M := by
  by_cases hne : M.Nonempty
  · suffices M = Set.univ from this ▸ isInnerGenerated_univ C
    ext v; simp only [Set.mem_univ, iff_true]; obtain ⟨u, hu⟩ := hne
    have hline : ∀ (i : Fin 2) (w : Fin 2 → Fin 2), w ∈ M →
        ∀ t : Fin 2, (fun k ↦ if k = i then t else w k) ∈ M := fun i w hw t ↦ by
      let a : {j : Fin 2 // j ≠ i} → Fin 2 := fun j ↦ w j.1
      rcases hM i a with hsub | hsmall
      · exact hsub ⟨t, linePoint_update_coord i w t⟩
      · have hpos : 0 < (Set.range (linePoint (ι := fun _ ↦ Fin 2) i a) ∩ M).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, ⟨⟨w i, linePoint_self_coord i w⟩, hw⟩⟩
        have hpos_r : (1 : ℝ) ≤
            ((Set.range (linePoint (ι := fun _ ↦ Fin 2) i a) ∩ M).ncard : ℝ) := by
          exact_mod_cast hpos
        have hcard2 : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
        rw [hcard2] at hsmall; linarith
    have h2 := hline 1 _ (hline 0 u hu (v 0)) (v 1)
    rwa [show (fun k : Fin 2 ↦ if k = 1 then v 1 else if k = 0 then v 0 else u k) = v from
      funext fun k ↦ by fin_cases k <;> simp] at h2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isInnerGenerated_empty C

/-- Positive non-vacuity witness: the constant `TauCeti.repetitionCode (ZMod 2) (Fin 2)` family
is inner-generated on every `(1 / 3)`-closed subset of `Fin 2 → Fin 2`, and hence satisfies
`IsProductExpanding` with parameter `(1 / 3) ^ 2 / (2 * (2 ^ 2 + 1) ^ 2)`. -/
theorem isProductExpanding_const_repetitionCode_third :
    IsProductExpanding (fun _ : Fin 2 ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2))
      ((1 / 3 : ℝ) ^ Fintype.card (Fin 2) /
        ((Fintype.card (Fin 2) : ℝ) *
          ((2 : ℝ) ^ Fintype.card (Fin 2) + 1) ^ Fintype.card (Fin 2))) :=
  isProductExpanding_of_forall_isEpsilonClosed_isInnerGenerated
    (fun _ : Fin 2 ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2)) (by norm_num) (by norm_num)
    fun _ hM ↦ isInnerGenerated_of_isEpsilonClosed_fin_two _ (by norm_num) hM

/-- Positive two-sided expansion witness: `fun _ : Fin 2 ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2)`
is two-sided `(1 / 2)`-product expanding. -/
theorem isTwoSidedProductExpanding_const_repetitionCode_half :
    IsTwoSidedProductExpanding
      (fun _ : Fin 2 ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2)) (1 / 2) := by
  let C : Fin 2 → TauCeti.LinearCode (ZMod 2) (Fin 2) :=
    fun _ ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2)
  have hone : IsProductExpanding C (1 / 2) := by
    intro x hx; rw [mem_checkProductCode_repetitionCode_fin_two_iff] at hx
    have hcard2 : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    by_cases hrow0 : x ![0, 0] = x ![0, 1]
    · have hx1 : x ∈ axisCode C 1 := by
        rw [mem_axisCode_iff]; intro b; rw [mem_repetitionCode_fin_two_iff]
        simp only [restrictLine_apply, linePoint_fin_two_one]
        rcases fin_two_cases (b ⟨0, by decide⟩) with hb | hb <;> rw [hb]
        · exact hrow0
        · refine zmod2_eq_of_add_eq_zero ?_
          have hrs : x ![0, 0] + x ![0, 1] = 0 := hrow0 ▸ zmod2_add_self (x ![0, 0])
          calc x ![1, 0] + x ![1, 1]
              = (x ![0, 0] + x ![0, 1]) + (x ![1, 0] + x ![1, 1]) := by rw [hrs, zero_add]
            _ = 0 := by rw [← add_assoc]; exact hx
      refine ⟨fun i ↦ if i = 0 then 0 else x, fun i ↦ ?_, by simp, ?_⟩
      · fin_cases i
        · exact (axisCode C 0).zero_mem
        · exact hx1
      · have hwc1 : axisWordCount 1 x ≤ hammingNorm x := by
          let φ : (Finset.univ.filter fun b : {j : Fin 2 // j ≠ 1} → Fin 2 ↦
              restrictLine 1 b x ≠ 0) → Finset.univ.filter (fun v : Fin 2 → Fin 2 ↦ x v ≠ 0) :=
            fun b ↦ ⟨linePoint (ι := fun _ : Fin 2 ↦ Fin 2) 1 b.1 0, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun h0 ↦ (Finset.mem_filter.mp b.2).2 (funext fun t ↦ by
                have hr := (mem_repetitionCode_fin_two_iff _).mp
                  ((mem_axisCode_iff C 1).mp hx1 b.1)
                fin_cases t
                · exact h0
                · simpa [restrictLine] using hr.symm.trans h0)⟩⟩
          have hinj : Function.Injective φ := fun ⟨b₁, _⟩ ⟨b₂, _⟩ hfeq ↦ Subtype.ext
            (funext fun ⟨j, hj⟩ ↦ by simpa [φ, hj] using congrFun (congrArg Subtype.val hfeq) j)
          rw [axisWordCount_def, hammingNorm]
          simpa only [Fintype.card_coe] using Fintype.card_le_of_injective φ hinj
        have hsum : ∑ i : Fin 2, (axisWordCount i (if i = 0 then (0 : (Fin 2 → Fin 2) → ZMod 2)
            else x) : ℝ) = (axisWordCount 1 x : ℝ) := by
          rw [Fin.sum_univ_two]; simp [axisWordCount]
        rw [hsum, hcard2]; linarith [show (axisWordCount 1 x : ℝ) ≤ hammingNorm x from by
          exact_mod_cast hwc1]
    · let a0 : (Fin 2 → Fin 2) → ZMod 2 := fun v ↦ x ![0, v 1]
      let a1 : (Fin 2 → Fin 2) → ZMod 2 := fun v ↦ if v 0 = 0 then 0 else x ![0, 0] + x ![1, 0]
      refine ⟨fun i ↦ if i = 0 then a0 else a1, fun i ↦ ?_, ?_, ?_⟩
      · fin_cases i
        · rw [mem_axisCode_iff]; intro b; rw [mem_repetitionCode_fin_two_iff]
          simp [a0, restrictLine, linePoint_fin_two_zero]
        · rw [mem_axisCode_iff]; intro b; rw [mem_repetitionCode_fin_two_iff]
          simp [a1, restrictLine, linePoint_fin_two_one]; rfl
      · rw [Fin.sum_univ_two]; refine funext fun v ↦ ?_
        rcases fin_two_grid_eq_cases v with rfl | rfl | rfl | rfl
        · simp [a0, a1]
        · simp [a0, a1]
        · simp only [Pi.add_apply, a0, a1, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, one_ne_zero, ↓reduceIte]
          rw [← add_assoc, zmod2_add_self, zero_add]
        · simp only [Pi.add_apply, a0, a1, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, one_ne_zero, ↓reduceIte]
          refine zmod2_eq_of_add_eq_zero ?_
          calc x ![0, 1] + (x ![0, 0] + x ![1, 0]) + x ![1, 1]
              = x ![0, 0] + x ![0, 1] + x ![1, 0] + x ![1, 1] := by abel
            _ = 0 := hx
      · let bz : {j : Fin 2 // j ≠ 0} → Fin 2 := fun _ ↦ if x ![0, 0] = 0 then 0 else 1
        have hwc0 : axisWordCount 0 a0 ≤ 1 := axisWordCount_fin_two_le_one bz (funext fun t ↦ by
          simp only [restrictLine_apply, a0, linePoint_fin_two_zero, Pi.zero_apply]
          rw [show (![t, bz ⟨1, by decide⟩] : Fin 2 → Fin 2) 1 = bz ⟨1, by decide⟩ from rfl]
          dsimp only [bz]; by_cases h00 : x ![0, 0] = 0
          · simp [h00]
          · simp only [h00, ↓reduceIte]
            rcases zmod2_cases (x ![0, 1]) with h1 | h1
            · exact h1
            · rcases zmod2_cases (x ![0, 0]) with h0 | h0
              · exact absurd h0 h00
              · exact absurd (h0.trans h1.symm) hrow0)
        have hwc1 : axisWordCount 1 a1 ≤ 1 := axisWordCount_fin_two_le_one (fun _ ↦ 0)
          (funext fun t ↦ by simp [restrictLine, a1, linePoint_fin_two_one])
        have hwt2 : 2 ≤ hammingNorm x := by
          let u0 : Fin 2 → Fin 2 := if x ![0, 0] = 0 then ![0, 1] else ![0, 0]
          let u1 : Fin 2 → Fin 2 := if x ![1, 0] = 0 then ![1, 1] else ![1, 0]
          have hu0 : x u0 ≠ 0 := by
            by_cases h : x ![0, 0] = 0
            · simp only [u0, h, ↓reduceIte]; exact fun h1 ↦ hrow0 (h.trans h1.symm)
            · simp [u0, h]
          have hu1 : x u1 ≠ 0 := by
            have hrow1 : x ![1, 0] ≠ x ![1, 1] := fun heq ↦ hrow0 (zmod2_eq_of_add_eq_zero (by
              have hx' := hx
              rw [heq, add_assoc (x ![0, 0] + x ![0, 1]), zmod2_add_self, add_zero] at hx'
              exact hx'))
            by_cases h : x ![1, 0] = 0
            · simp only [u1, h, ↓reduceIte]; exact fun h1 ↦ hrow1 (h.trans h1.symm)
            · simp [u1, h]
          have hne : u0 ≠ u1 := fun h ↦ by
            have h0 := congrFun h 0
            by_cases ha : x ![0, 0] = 0 <;> by_cases hb : x ![1, 0] = 0 <;>
              simp [u0, u1, ha, hb] at h0
          have hsub : ({u0, u1} : Finset (Fin 2 → Fin 2)) ⊆
              Finset.univ.filter (fun v ↦ x v ≠ 0) := by
            simp [Finset.insert_subset_iff, hu0, hu1]
          have hle := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hle
        rw [Fin.sum_univ_two, hcard2]; simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
        linarith [show (axisWordCount 0 a0 : ℝ) + (axisWordCount 1 a1 : ℝ) ≤ hammingNorm x from by
          exact_mod_cast (by omega : axisWordCount 0 a0 + axisWordCount 1 a1 ≤ hammingNorm x)]
  exact ⟨hone, const_repetitionCode_selfDual.symm ▸ hone⟩

/-- Sharpness witness for product expansion: `fun _ : Fin 2 ↦ TauCeti.repetitionCode (ZMod 2)
(Fin 2)` fails `IsProductExpanding` at parameter `ν = 1`. -/
theorem not_isProductExpanding_const_repetitionCode_one :
    ¬ IsProductExpanding (fun _ : Fin 2 ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2)) 1 := by
  intro hexp
  let C : Fin 2 → TauCeti.LinearCode (ZMod 2) (Fin 2) :=
    fun _ ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2)
  let x : (Fin 2 → Fin 2) → ZMod 2 := fun v ↦ if v 0 = v 1 then 1 else 0
  have hx : x ∈ checkProductCode C := by
    rw [mem_checkProductCode_repetitionCode_fin_two_iff]; dsimp [x]; decide
  obtain ⟨a, ha_mem, ha_sum, ha_bd⟩ := hexp x hx
  have hwt : hammingNorm x = 2 := by
    rw [hammingNorm, Finset.card_filter, sum_fin_two_grid]; simp [x]
  have ha0_nz : a 0 ≠ 0 := fun h0 ↦ by
    have ha1_eq : a 1 = x := by simpa [h0] using ha_sum
    have h1 : x ![0, 0] = x ![0, 1] := by simpa [ha1_eq, restrictLine, linePoint_fin_two_one] using
      (mem_repetitionCode_fin_two_iff _).mp ((mem_axisCode_iff C 1).mp (ha_mem 1) (fun _ ↦ 0))
    simp [x] at h1
  have ha1_nz : a 1 ≠ 0 := fun h1 ↦ by
    have ha0_eq : a 0 = x := by simpa [h1] using ha_sum
    have h0 : x ![0, 0] = x ![1, 0] := by simpa [ha0_eq, restrictLine, linePoint_fin_two_zero] using
      (mem_repetitionCode_fin_two_iff _).mp ((mem_axisCode_iff C 0).mp (ha_mem 0) (fun _ ↦ 0))
    simp [x] at h0
  have hwc_pos : ∀ (i : Fin 2), a i ≠ 0 → 1 ≤ axisWordCount i (a i) := fun i hi ↦ by
    rw [axisWordCount_def, Finset.one_le_card]; by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    apply hi; ext v
    have hres := hemp (Finset.mem_univ (fun j : {j : Fin 2 // j ≠ i} ↦ v j.1))
    simp only [ne_eq, not_not] at hres
    simpa [restrictLine, linePoint_self_coord i v] using congrFun hres (v i)
  have hsum_ge : (2 : ℝ) ≤ (axisWordCount 0 (a 0) : ℝ) + (axisWordCount 1 (a 1) : ℝ) := by
    exact_mod_cast Nat.add_le_add (hwc_pos 0 ha0_nz) (hwc_pos 1 ha1_nz)
  rw [Fin.sum_univ_two, hwt, show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num] at ha_bd
  norm_num at ha_bd; linarith

/-- The diagonal `M = {v : Fin 2 → Fin 2 | v 0 = v 1}` is `(1 / 2)`-closed. -/
theorem isEpsilonClosed_diagonal_half :
    IsEpsilonClosed {v : Fin 2 → Fin 2 | v 0 = v 1} (1 / 2) := by
  intro i a; right
  have hinter : (Set.range (linePoint (ι := fun _ ↦ Fin 2) i a) ∩
      {v : Fin 2 → Fin 2 | v 0 = v 1}).ncard ≤ 1 := by
    refine (Set.ncard_le_one (Set.toFinite _)).mpr ?_
    rintro u ⟨⟨tu, rfl⟩, hu⟩ v ⟨⟨tv, rfl⟩, hv⟩
    fin_cases i
    · rw [show tu = a ⟨1, by decide⟩ by simpa using hu,
        show tv = a ⟨1, by decide⟩ by simpa using hv]
    · rw [show tu = a ⟨0, by decide⟩ by simpa using hu.symm,
        show tv = a ⟨0, by decide⟩ by simpa using hv.symm]
  have hcard : (1 / 2 : ℝ) * (Fintype.card (Fin 2) : ℝ) = 1 := by norm_num
  linarith [show ((Set.range (linePoint (ι := fun _ ↦ Fin 2) i a) ∩
    {v : Fin 2 → Fin 2 | v 0 = v 1}).ncard : ℝ) ≤ 1 from by exact_mod_cast hinter]

/-- Sharpness witness for inner-generatedness: on the `(1 / 2)`-closed diagonal
`{v : Fin 2 → Fin 2 | v 0 = v 1}`, `fun _ ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2)` fails
`IsInnerGenerated`. -/
theorem not_isInnerGenerated_const_repetitionCode_diagonal :
    ¬ IsInnerGenerated (fun _ : Fin 2 ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2))
      {v : Fin 2 → Fin 2 | v 0 = v 1} := by
  intro hgen
  let M : Set (Fin 2 → Fin 2) := {v | v 0 = v 1}
  let x : (Fin 2 → Fin 2) → ZMod 2 := fun v ↦ if v 0 = v 1 then 1 else 0
  have hx_supp : x ∈ supportSubmodule (F := ZMod 2) M := by
    rw [mem_supportSubmodule_iff]; intro v hv; by_contra hne
    have hneq : v 0 ≠ v 1 := hne; exact hv (by simp [x, hneq])
  have hx_chk : x ∈ checkProductCode (fun _ : Fin 2 ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2)) := by
    rw [mem_checkProductCode_repetitionCode_fin_two_iff]; dsimp [x]; decide
  have hbot : ⨆ (i : Fin 2) (a : {j : Fin 2 // j ≠ i} → Fin 2)
      (_ : Set.range (linePoint (ι := fun _ ↦ Fin 2) i a) ⊆ M),
      lineCode (fun _ : Fin 2 ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2)) i a = ⊥ := by
    rw [eq_bot_iff]; refine iSup_le fun i ↦ iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    exfalso; fin_cases i
    · have h0 : linePoint (ι := fun _ ↦ Fin 2) 0 a 0 ∈ M := ha ⟨0, rfl⟩
      have h1 : linePoint (ι := fun _ ↦ Fin 2) 0 a 1 ∈ M := ha ⟨1, rfl⟩
      simp only [M, Set.mem_ofPred_eq, linePoint_apply_self,
        linePoint_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)] at h0 h1
      exact absurd (h0.trans h1.symm) (by decide)
    · have h0 : linePoint (ι := fun _ ↦ Fin 2) 1 a 0 ∈ M := ha ⟨0, rfl⟩
      have h1 : linePoint (ι := fun _ ↦ Fin 2) 1 a 1 ∈ M := ha ⟨1, rfl⟩
      simp only [M, Set.mem_ofPred_eq, linePoint_apply_self,
        linePoint_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1)] at h0 h1
      exact absurd (h0.symm.trans h1) (by decide)
  have hxmem := hgen ⟨hx_supp, hx_chk⟩
  rw [hbot, Submodule.mem_bot] at hxmem
  exact absurd (congrFun hxmem (fun _ ↦ 0)) (by simp [x])

/-- Negative extendability witness: `fun _ ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2)` fails
`IsExtendable` on the diagonal `{v : Fin 2 → Fin 2 | v 0 = v 1}`. -/
theorem not_isExtendable_const_repetitionCode_diagonal :
    ¬ IsExtendable (fun _ : Fin 2 ↦ TauCeti.repetitionCode (ZMod 2) (Fin 2))
      {v : Fin 2 → Fin 2 | v 0 = v 1} := by
  rw [isExtendable_iff_isInnerGenerated_euclideanDual, const_repetitionCode_selfDual]
  exact not_isInnerGenerated_const_repetitionCode_diagonal

end Witnesses

end CodingTheory
