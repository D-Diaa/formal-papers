module

public import PaperLib.Combinatorics.Additive.DifferenceTriangleSet.Basic
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Coordinate Reflection and Scope Preservation for Difference Triangle Sets

This module develops `0`-based and `1`-based coordinate reflections for Difference Triangle Sets
(DTS):

1. **`1`-based coordinate reflection (`PaperLib.Combinatorics.oneBasedReflect`)**: the involution
   `t ↦ if 1 ≤ t ∧ t ≤ M + 1 then M + 2 - t else t` on `ℕ`, together with involutivity,
   injectivity, interval invariance on `Finset.Icc 1 (M + 1)`, and unit-shift compatibility
   `oneBasedReflect M (a + 1) = Polynomial.revAt M a + 1`.
2. **Finset reflections (`PaperLib.Combinatorics.reflectFinset`,
   `PaperLib.Combinatorics.reflectOneBasedFinset`)**: elementwise image under `Polynomial.revAt M`
   (for `0`-based sets in `Finset.Iic M`) and `oneBasedReflect M` (for `1`-based sets in
   `Finset.Icc 1 (M + 1)`), with membership, involutivity, cardinality, interval containment,
   unit-shift compatibility, and positive difference set invariance (`posDiffFinset_reflectFinset`,
   `posDiffFinset_reflectOneBasedFinset`).
3. **Family reflections and invariance (`PaperLib.Combinatorics.reflectFamily`,
   `PaperLib.Combinatorics.reflectOneBasedFamily`)**: simultaneous coordinate reflection and index
   permutation `π : Equiv.Perm ι`, preserving `IsWeakDTS`, `IsDTS`, `IsStrongDTS`, and
   `IsFullStrongDTS`, as well as `familyScope` and individual block spans.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Combinatorics.oneBasedReflect`: `1`-based coordinate reflection on
  `Finset.Icc 1 (M + 1)`.
- `PaperLib.Combinatorics.reflectFinset`: elementwise `0`-based reflection `Polynomial.revAt M`
  on `Finset ℕ`.
- `PaperLib.Combinatorics.reflectOneBasedFinset`: elementwise `1`-based reflection
  `oneBasedReflect M` on `Finset ℕ`.
- `PaperLib.Combinatorics.reflectFamily`: simultaneous `0`-based reflection and index permutation
  on `ι → Finset ℕ`.
- `PaperLib.Combinatorics.reflectOneBasedFamily`: simultaneous `1`-based reflection and index
  permutation on `ι → Finset ℕ`.

## Main results

- `PaperLib.Combinatorics.oneBasedReflect_invol`,
  `PaperLib.Combinatorics.oneBasedReflect_injective`,
  `PaperLib.Combinatorics.oneBasedReflect_mem_Icc`,
  `PaperLib.Combinatorics.oneBasedReflect_add_one`.
- `PaperLib.Combinatorics.mem_reflectFinset_iff`, `PaperLib.Combinatorics.reflectFinset_invol`,
  `PaperLib.Combinatorics.card_reflectFinset`, `PaperLib.Combinatorics.reflectFinset_subset_Iic`,
  `PaperLib.Combinatorics.posDiffFinset_reflectFinset`.
- `PaperLib.Combinatorics.mem_reflectOneBasedFinset_iff`,
  `PaperLib.Combinatorics.reflectOneBasedFinset_invol`,
  `PaperLib.Combinatorics.card_reflectOneBasedFinset`,
  `PaperLib.Combinatorics.reflectOneBasedFinset_subset_Icc`,
  `PaperLib.Combinatorics.posDiffFinset_reflectOneBasedFinset`,
  `PaperLib.Combinatorics.reflectOneBasedFinset_image_add_one`.
- `PaperLib.Combinatorics.reflectFamily_invol`,
  `PaperLib.Combinatorics.reflectOneBasedFamily_invol`,
  `PaperLib.Combinatorics.isWeakDTS_reflectFamily_iff`,
  `PaperLib.Combinatorics.isDTS_reflectFamily_iff`,
  `PaperLib.Combinatorics.isStrongDTS_reflectFamily_iff`,
  `PaperLib.Combinatorics.isFullStrongDTS_reflectFamily_iff`,
  `PaperLib.Combinatorics.isWeakDTS_reflectOneBasedFamily_iff`,
  `PaperLib.Combinatorics.isDTS_reflectOneBasedFamily_iff`,
  `PaperLib.Combinatorics.isStrongDTS_reflectOneBasedFamily_iff`,
  `PaperLib.Combinatorics.isFullStrongDTS_reflectOneBasedFamily_iff`, and corresponding
  dot-notation projection theorems.
- `PaperLib.Combinatorics.familyScope_reflectFamily_eq`,
  `PaperLib.Combinatorics.familyScope_reflectOneBasedFamily_eq`,
  `PaperLib.Combinatorics.IsFullStrongDTS.familyScope_reflectFamily_eq`,
  `PaperLib.Combinatorics.IsFullStrongDTS.familyScope_reflectOneBasedFamily_eq`,
  `PaperLib.Combinatorics.max'_sub_min'_reflectFinset`,
  `PaperLib.Combinatorics.max'_sub_min'_reflectOneBasedFinset`.

## References

* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511755149.
* M. Aigner, *Combinatorial Theory*, Springer, 1997, doi:10.1007/978-3-642-59101-3.
* T. Kløve, *Bounds and construction for difference triangle sets*, IEEE Trans. Inform. Theory
  35 (1989), no. 4, 879–886, doi:10.1109/18.32165.
* J. B. Shearer, *Some new optimum Golomb rulers*, IEEE Trans. Inform. Theory 36 (1990), no. 1,
  183–184, doi:10.1109/18.50388.
* Z. Chen, P. Fan, and F. Jin, *Disjoint difference sets, difference triangle sets, and related
  codes*, IEEE Trans. Inform. Theory 38 (1992), no. 2, 518–522, doi:10.1109/18.119715.

## Tags

difference triangle set, Sidon set, Golomb ruler, coordinate reflection, additive combinatorics
-/

public section

namespace PaperLib.Combinatorics

open scoped Finset

/-! ### 1. One-Based Coordinate Reflection -/

section OneBasedReflect

/-- Reflection of `1`-based coordinates on `Finset.Icc 1 (M + 1)`, mapping `t ↦ M + 2 - t` for
`1 ≤ t ≤ M + 1` and fixing elements outside `Finset.Icc 1 (M + 1)`. -/
@[expose]
def oneBasedReflect (M t : ℕ) : ℕ :=
  if 1 ≤ t ∧ t ≤ M + 1 then M + 2 - t else t

/-- Definitional equality for `PaperLib.Combinatorics.oneBasedReflect`. -/
theorem oneBasedReflect_def (M t : ℕ) :
    oneBasedReflect M t = if 1 ≤ t ∧ t ≤ M + 1 then M + 2 - t else t :=
  rfl

/-- Evaluation of `PaperLib.Combinatorics.oneBasedReflect M t` for
`t ∈ Finset.Icc 1 (M + 1)`. -/
@[simp]
theorem oneBasedReflect_of_mem_Icc {M t : ℕ} (ht : t ∈ Finset.Icc 1 (M + 1)) :
    oneBasedReflect M t = M + 2 - t :=
  ite_eq_left (Finset.mem_Icc.mp ht)

/-- `PaperLib.Combinatorics.oneBasedReflect M` is an involution on `ℕ`. -/
@[simp]
theorem oneBasedReflect_invol (M t : ℕ) :
    oneBasedReflect M (oneBasedReflect M t) = t := by
  by_cases h : 1 ≤ t ∧ t ≤ M + 1
  · have h1 : oneBasedReflect M t = M + 2 - t := by
      rw [oneBasedReflect_def, ite_eq_left h]
    rw [h1, oneBasedReflect_def, ite_eq_left (by omega)]
    omega
  · have h1 : oneBasedReflect M t = t := by
      rw [oneBasedReflect_def, ite_eq_right h]
    rw [h1, oneBasedReflect_def, ite_eq_right h]

/-- `PaperLib.Combinatorics.oneBasedReflect M` is injective on `ℕ`. -/
theorem oneBasedReflect_injective (M : ℕ) : Function.Injective (oneBasedReflect M) :=
  Function.Involutive.injective (oneBasedReflect_invol M)

/-- `PaperLib.Combinatorics.oneBasedReflect M` maps `Finset.Icc 1 (M + 1)` into itself. -/
theorem oneBasedReflect_mem_Icc {M t : ℕ} (ht : t ∈ Finset.Icc 1 (M + 1)) :
    oneBasedReflect M t ∈ Finset.Icc 1 (M + 1) := by
  rw [oneBasedReflect_of_mem_Icc ht, Finset.mem_Icc]
  have ht' := Finset.mem_Icc.mp ht
  omega

/-- Unit-shift compatibility between `PaperLib.Combinatorics.oneBasedReflect` and
`Polynomial.revAt` for `a ≤ M`. -/
theorem oneBasedReflect_add_one {M a : ℕ} (ha : a ≤ M) :
    oneBasedReflect M (a + 1) = Polynomial.revAt M a + 1 := by
  rw [oneBasedReflect_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
    Polynomial.revAt_le ha]
  omega

private lemma oneBasedReflect_add_one_eq (M a : ℕ) :
    oneBasedReflect M (a + 1) = Polynomial.revAt M a + 1 := by
  rcases le_or_gt a M with ha | ha
  · exact oneBasedReflect_add_one ha
  · rw [oneBasedReflect_def, ite_eq_right (by omega), Polynomial.revAt_eq_self_of_lt ha]

end OneBasedReflect

/-! ### 2. Finset Reflections -/

section FinsetReflections

/-- Elementwise `0`-based reflection `t ↦ Polynomial.revAt M t` (`M - t` on `Finset.Iic M`) of
`T : Finset ℕ`. -/
@[expose]
def reflectFinset (M : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.image (Polynomial.revAt M)

/-- Definitional equality for `PaperLib.Combinatorics.reflectFinset`. -/
theorem reflectFinset_def (M : ℕ) (T : Finset ℕ) :
    reflectFinset M T = T.image (Polynomial.revAt M) :=
  rfl

/-- Membership characterization for `PaperLib.Combinatorics.reflectFinset`. -/
@[simp, grind =]
theorem mem_reflectFinset_iff {M : ℕ} {T : Finset ℕ} {x : ℕ} :
    x ∈ reflectFinset M T ↔ Polynomial.revAt M x ∈ T := by
  rw [reflectFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨Polynomial.revAt M x, hx, Polynomial.revAt_invol⟩

/-- `PaperLib.Combinatorics.reflectFinset M` is an involution on `Finset ℕ`. -/
@[simp]
theorem reflectFinset_invol (M : ℕ) (T : Finset ℕ) :
    reflectFinset M (reflectFinset M T) = T := by
  ext x
  simp

/-- `PaperLib.Combinatorics.reflectFinset M` preserves cardinality. -/
@[simp]
theorem card_reflectFinset (M : ℕ) (T : Finset ℕ) :
    #(reflectFinset M T) = #T :=
  Finset.card_image_of_injective T (Polynomial.revAt M).injective

/-- `PaperLib.Combinatorics.reflectFinset M` preserves containment in `Finset.Iic M`. -/
theorem reflectFinset_subset_Iic {M : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.Iic M) :
    reflectFinset M T ⊆ Finset.Iic M := by
  intro x hx
  rw [mem_reflectFinset_iff] at hx
  have hle : Polynomial.revAt M x ≤ M := Finset.mem_Iic.mp (hT hx)
  rcases le_or_gt x M with hxM | hxM
  · exact Finset.mem_Iic.mpr hxM
  · rw [Polynomial.revAt_eq_self_of_lt hxM] at hle
    omega

private lemma posDiffFinset_reflectFinset_subset {M : ℕ} {T : Finset ℕ}
    (hT : T ⊆ Finset.Iic M) :
    posDiffFinset T ⊆ posDiffFinset (reflectFinset M T) := by
  intro d hd
  rcases mem_posDiffFinset_iff.mp hd with ⟨a, ha, b, hb, hab, rfl⟩
  have haM : a ≤ M := Finset.mem_Iic.mp (hT ha)
  have hbM : b ≤ M := Finset.mem_Iic.mp (hT hb)
  have hmem_a : Polynomial.revAt M a ∈ reflectFinset M T := by simpa using ha
  have hmem_b : Polynomial.revAt M b ∈ reflectFinset M T := by simpa using hb
  rw [Polynomial.revAt_le haM] at hmem_a
  rw [Polynomial.revAt_le hbM] at hmem_b
  have hlt : M - b < M - a := by omega
  have heq : (M - a) - (M - b) = b - a := by omega
  exact heq ▸ sub_mem_posDiffFinset hmem_b hmem_a hlt

/-- `PaperLib.Combinatorics.reflectFinset M` preserves `PaperLib.Combinatorics.posDiffFinset`
whenever `T ⊆ Finset.Iic M`. -/
@[simp, grind =]
theorem posDiffFinset_reflectFinset {M : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.Iic M) :
    posDiffFinset (reflectFinset M T) = posDiffFinset T := by
  refine le_antisymm ?_ (posDiffFinset_reflectFinset_subset hT)
  have hsub := posDiffFinset_reflectFinset_subset (reflectFinset_subset_Iic hT)
  rwa [reflectFinset_invol] at hsub

/-- Elementwise `1`-based reflection `t ↦ oneBasedReflect M t` (`M + 2 - t` on
`Finset.Icc 1 (M + 1)`) of `T : Finset ℕ`. -/
@[expose]
def reflectOneBasedFinset (M : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.image (oneBasedReflect M)

/-- Definitional equality for `PaperLib.Combinatorics.reflectOneBasedFinset`. -/
theorem reflectOneBasedFinset_def (M : ℕ) (T : Finset ℕ) :
    reflectOneBasedFinset M T = T.image (oneBasedReflect M) :=
  rfl

/-- Membership characterization for `PaperLib.Combinatorics.reflectOneBasedFinset`. -/
@[simp, grind =]
theorem mem_reflectOneBasedFinset_iff {M : ℕ} {T : Finset ℕ} {x : ℕ} :
    x ∈ reflectOneBasedFinset M T ↔ oneBasedReflect M x ∈ T := by
  rw [reflectOneBasedFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨oneBasedReflect M x, hx, oneBasedReflect_invol M x⟩

/-- `PaperLib.Combinatorics.reflectOneBasedFinset M` is an involution on `Finset ℕ`. -/
@[simp]
theorem reflectOneBasedFinset_invol (M : ℕ) (T : Finset ℕ) :
    reflectOneBasedFinset M (reflectOneBasedFinset M T) = T := by
  ext x
  simp

/-- `PaperLib.Combinatorics.reflectOneBasedFinset M` preserves cardinality. -/
@[simp]
theorem card_reflectOneBasedFinset (M : ℕ) (T : Finset ℕ) :
    #(reflectOneBasedFinset M T) = #T :=
  Finset.card_image_of_injective T (oneBasedReflect_injective M)

/-- `PaperLib.Combinatorics.reflectOneBasedFinset M` preserves containment in
`Finset.Icc 1 (M + 1)`. -/
theorem reflectOneBasedFinset_subset_Icc {M : ℕ} {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 (M + 1)) :
    reflectOneBasedFinset M T ⊆ Finset.Icc 1 (M + 1) := by
  intro x hx
  rw [mem_reflectOneBasedFinset_iff] at hx
  have hmem := oneBasedReflect_mem_Icc (hT hx)
  simpa using hmem

private lemma posDiffFinset_reflectOneBasedFinset_subset {M : ℕ} {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 (M + 1)) :
    posDiffFinset T ⊆ posDiffFinset (reflectOneBasedFinset M T) := by
  intro d hd
  rcases mem_posDiffFinset_iff.mp hd with ⟨a, ha, b, hb, hab, rfl⟩
  have haIcc := Finset.mem_Icc.mp (hT ha)
  have hbIcc := Finset.mem_Icc.mp (hT hb)
  have hmem_a : oneBasedReflect M a ∈ reflectOneBasedFinset M T := by simpa using ha
  have hmem_b : oneBasedReflect M b ∈ reflectOneBasedFinset M T := by simpa using hb
  rw [oneBasedReflect_of_mem_Icc (hT ha)] at hmem_a
  rw [oneBasedReflect_of_mem_Icc (hT hb)] at hmem_b
  have hlt : M + 2 - b < M + 2 - a := by omega
  have heq : (M + 2 - a) - (M + 2 - b) = b - a := by omega
  exact heq ▸ sub_mem_posDiffFinset hmem_b hmem_a hlt

/-- `PaperLib.Combinatorics.reflectOneBasedFinset M` preserves
`PaperLib.Combinatorics.posDiffFinset` whenever `T ⊆ Finset.Icc 1 (M + 1)`. -/
@[simp, grind =]
theorem posDiffFinset_reflectOneBasedFinset {M : ℕ} {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 (M + 1)) :
    posDiffFinset (reflectOneBasedFinset M T) = posDiffFinset T := by
  refine le_antisymm ?_ (posDiffFinset_reflectOneBasedFinset_subset hT)
  have hsub := posDiffFinset_reflectOneBasedFinset_subset (reflectOneBasedFinset_subset_Icc hT)
  rwa [reflectOneBasedFinset_invol] at hsub

/-- Unit-shift compatibility between `PaperLib.Combinatorics.reflectOneBasedFinset` and
`PaperLib.Combinatorics.reflectFinset`. -/
theorem reflectOneBasedFinset_image_add_one (M : ℕ) (T : Finset ℕ) :
    reflectOneBasedFinset M (T.image (· + 1)) = (reflectFinset M T).image (· + 1) := by
  rw [reflectOneBasedFinset_def, reflectFinset_def, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun a _ ↦ oneBasedReflect_add_one_eq M a

end FinsetReflections

/-! ### 3. Family Reflections and DTS Preservation -/

section FamilyReflections

/-- Simultaneous `0`-based coordinate reflection `reflectFinset M` and index permutation `π` on a
family `T : ι → Finset ℕ`. -/
@[expose]
def reflectFamily {ι : Type*} (M : ℕ) (T : ι → Finset ℕ) (π : Equiv.Perm ι) :
    ι → Finset ℕ :=
  fun j ↦ reflectFinset M (T (π j))

/-- Simultaneous `1`-based coordinate reflection `reflectOneBasedFinset M` and index permutation
`π` on a family `T : ι → Finset ℕ`. -/
@[expose]
def reflectOneBasedFamily {ι : Type*} (M : ℕ) (T : ι → Finset ℕ) (π : Equiv.Perm ι) :
    ι → Finset ℕ :=
  fun j ↦ reflectOneBasedFinset M (T (π j))

/-- Pointwise evaluation of `PaperLib.Combinatorics.reflectFamily`. -/
@[simp]
theorem reflectFamily_apply {ι : Type*} (M : ℕ) (T : ι → Finset ℕ) (π : Equiv.Perm ι) (j : ι) :
    reflectFamily M T π j = reflectFinset M (T (π j)) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Combinatorics.reflectOneBasedFamily`. -/
@[simp]
theorem reflectOneBasedFamily_apply {ι : Type*} (M : ℕ) (T : ι → Finset ℕ)
    (π : Equiv.Perm ι) (j : ι) :
    reflectOneBasedFamily M T π j = reflectOneBasedFinset M (T (π j)) :=
  rfl

/-- Applying `PaperLib.Combinatorics.reflectFamily` with `π` and then `π⁻¹` recovers the original
family. -/
theorem reflectFamily_invol {ι : Type*} (M : ℕ) (T : ι → Finset ℕ) (π : Equiv.Perm ι) :
    reflectFamily M (reflectFamily M T π) π⁻¹ = T := by
  ext j x
  simp

/-- Applying `PaperLib.Combinatorics.reflectOneBasedFamily` with `π` and then `π⁻¹` recovers the
original family. -/
theorem reflectOneBasedFamily_invol {ι : Type*} (M : ℕ) (T : ι → Finset ℕ) (π : Equiv.Perm ι) :
    reflectOneBasedFamily M (reflectOneBasedFamily M T π) π⁻¹ = T := by
  ext j x
  simp

private lemma posDiffFinset_reflectFamily_eq {ι : Type*} {M : ℕ} {T : ι → Finset ℕ}
    (hsub : ∀ i, T i ⊆ Finset.Iic M) (π : Equiv.Perm ι) :
    (fun j ↦ posDiffFinset (reflectFamily M T π j)) = fun j ↦ posDiffFinset (T (π j)) :=
  funext fun j ↦ posDiffFinset_reflectFinset (hsub (π j))

private lemma posDiffFinset_reflectOneBasedFamily_eq {ι : Type*} {M : ℕ} {T : ι → Finset ℕ}
    (hsub : ∀ i, T i ⊆ Finset.Icc 1 (M + 1)) (π : Equiv.Perm ι) :
    (fun j ↦ posDiffFinset (reflectOneBasedFamily M T π j)) =
      fun j ↦ posDiffFinset (T (π j)) :=
  funext fun j ↦ posDiffFinset_reflectOneBasedFinset (hsub (π j))

/-- `PaperLib.Combinatorics.reflectFamily` preserves and reflects
`PaperLib.Combinatorics.IsWeakDTS` when `∀ i, T i ⊆ Finset.Iic M`. -/
theorem isWeakDTS_reflectFamily_iff {ι : Type*} {M : ℕ} {T : ι → Finset ℕ} {w : ℕ}
    (hsub : ∀ i, T i ⊆ Finset.Iic M) (π : Equiv.Perm ι) :
    IsWeakDTS (reflectFamily M T π) w ↔ IsWeakDTS T w := by
  rw [← isWeakDTS_comp_equiv T w π]
  simp only [isWeakDTS_iff, reflectFamily_apply, card_reflectFinset]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rw [posDiffFinset_reflectFinset (hsub (π j))]

/-- `PaperLib.Combinatorics.reflectFamily` preserves `PaperLib.Combinatorics.IsWeakDTS` when
`∀ i, T i ⊆ Finset.Iic M`. -/
theorem IsWeakDTS.reflectFamily {ι : Type*} {M : ℕ} {T : ι → Finset ℕ} {w : ℕ}
    (h : IsWeakDTS T w) (hsub : ∀ i, T i ⊆ Finset.Iic M) (π : Equiv.Perm ι) :
    IsWeakDTS (reflectFamily M T π) w :=
  (isWeakDTS_reflectFamily_iff hsub π).mpr h

/-- `PaperLib.Combinatorics.reflectFamily` preserves and reflects `PaperLib.Combinatorics.IsDTS`
when `∀ i, T i ⊆ Finset.Iic M`. -/
theorem isDTS_reflectFamily_iff {ι : Type*} {M : ℕ} {T : ι → Finset ℕ} {w : ℕ}
    (hsub : ∀ i, T i ⊆ Finset.Iic M) (π : Equiv.Perm ι) :
    IsDTS (reflectFamily M T π) w ↔ IsDTS T w := by
  rw [← isDTS_comp_equiv T w π, isDTS_iff, isDTS_iff,
    isWeakDTS_reflectFamily_iff hsub π, isWeakDTS_comp_equiv T w π]
  refine and_congr_right fun _ ↦ forall₂_congr fun j₁ j₂ ↦ imp_congr_right fun _ ↦ ?_
  dsimp only
  rw [reflectFamily_apply, reflectFamily_apply,
    posDiffFinset_reflectFinset (hsub (π j₁)),
    posDiffFinset_reflectFinset (hsub (π j₂))]

/-- `PaperLib.Combinatorics.reflectFamily` preserves `PaperLib.Combinatorics.IsDTS` when
`∀ i, T i ⊆ Finset.Iic M`. -/
theorem IsDTS.reflectFamily {ι : Type*} {M : ℕ} {T : ι → Finset ℕ} {w : ℕ}
    (h : IsDTS T w) (hsub : ∀ i, T i ⊆ Finset.Iic M) (π : Equiv.Perm ι) :
    IsDTS (reflectFamily M T π) w :=
  (isDTS_reflectFamily_iff hsub π).mpr h

/-- `PaperLib.Combinatorics.reflectFamily` preserves and reflects
`PaperLib.Combinatorics.IsStrongDTS` when `∀ i, T i ⊆ Finset.Iic M`. -/
theorem isStrongDTS_reflectFamily_iff {ι : Type*} [Fintype ι] {M : ℕ} {T : ι → Finset ℕ}
    {w : ℕ} (hsub : ∀ i, T i ⊆ Finset.Iic M) (π : Equiv.Perm ι) :
    IsStrongDTS (reflectFamily M T π) w M ↔ IsStrongDTS T w M := by
  rw [← isStrongDTS_comp_equiv T w M π, isStrongDTS_iff, isStrongDTS_iff,
    isDTS_reflectFamily_iff hsub π, isDTS_comp_equiv T w π,
    posDiffFinset_reflectFamily_eq hsub π]

/-- `PaperLib.Combinatorics.reflectFamily` preserves `PaperLib.Combinatorics.IsStrongDTS` when
`∀ i, T i ⊆ Finset.Iic M`. -/
theorem IsStrongDTS.reflectFamily {ι : Type*} [Fintype ι] {M : ℕ} {T : ι → Finset ℕ} {w : ℕ}
    (h : IsStrongDTS T w M) (hsub : ∀ i, T i ⊆ Finset.Iic M) (π : Equiv.Perm ι) :
    IsStrongDTS (reflectFamily M T π) w M :=
  (isStrongDTS_reflectFamily_iff hsub π).mpr h

/-- `PaperLib.Combinatorics.reflectFamily` preserves and reflects
`PaperLib.Combinatorics.IsFullStrongDTS` when `∀ i, T i ⊆ Finset.Iic M`. -/
theorem isFullStrongDTS_reflectFamily_iff {ι : Type*} [Fintype ι] {M : ℕ} {T : ι → Finset ℕ}
    {w : ℕ} (hsub : ∀ i, T i ⊆ Finset.Iic M) (π : Equiv.Perm ι) :
    IsFullStrongDTS (reflectFamily M T π) w M ↔ IsFullStrongDTS T w M := by
  rw [← isFullStrongDTS_comp_equiv T w M π, isFullStrongDTS_iff, isFullStrongDTS_iff,
    isDTS_reflectFamily_iff hsub π, isDTS_comp_equiv T w π,
    posDiffFinset_reflectFamily_eq hsub π]

/-- `PaperLib.Combinatorics.reflectFamily` preserves `PaperLib.Combinatorics.IsFullStrongDTS` when
`∀ i, T i ⊆ Finset.Iic M`. -/
theorem IsFullStrongDTS.reflectFamily {ι : Type*} [Fintype ι] {M : ℕ} {T : ι → Finset ℕ}
    {w : ℕ} (h : IsFullStrongDTS T w M) (hsub : ∀ i, T i ⊆ Finset.Iic M) (π : Equiv.Perm ι) :
    IsFullStrongDTS (reflectFamily M T π) w M :=
  (isFullStrongDTS_reflectFamily_iff hsub π).mpr h

/-- `PaperLib.Combinatorics.reflectOneBasedFamily` preserves and reflects
`PaperLib.Combinatorics.IsWeakDTS` when `∀ i, T i ⊆ Finset.Icc 1 (M + 1)`. -/
theorem isWeakDTS_reflectOneBasedFamily_iff {ι : Type*} {M : ℕ} {T : ι → Finset ℕ} {w : ℕ}
    (hsub : ∀ i, T i ⊆ Finset.Icc 1 (M + 1)) (π : Equiv.Perm ι) :
    IsWeakDTS (reflectOneBasedFamily M T π) w ↔ IsWeakDTS T w := by
  rw [← isWeakDTS_comp_equiv T w π]
  simp only [isWeakDTS_iff, reflectOneBasedFamily_apply, card_reflectOneBasedFinset]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rw [posDiffFinset_reflectOneBasedFinset (hsub (π j))]

/-- `PaperLib.Combinatorics.reflectOneBasedFamily` preserves `PaperLib.Combinatorics.IsWeakDTS`
when `∀ i, T i ⊆ Finset.Icc 1 (M + 1)`. -/
theorem IsWeakDTS.reflectOneBasedFamily {ι : Type*} {M : ℕ} {T : ι → Finset ℕ} {w : ℕ}
    (h : IsWeakDTS T w) (hsub : ∀ i, T i ⊆ Finset.Icc 1 (M + 1)) (π : Equiv.Perm ι) :
    IsWeakDTS (reflectOneBasedFamily M T π) w :=
  (isWeakDTS_reflectOneBasedFamily_iff hsub π).mpr h

/-- `PaperLib.Combinatorics.reflectOneBasedFamily` preserves and reflects
`PaperLib.Combinatorics.IsDTS` when `∀ i, T i ⊆ Finset.Icc 1 (M + 1)`. -/
theorem isDTS_reflectOneBasedFamily_iff {ι : Type*} {M : ℕ} {T : ι → Finset ℕ} {w : ℕ}
    (hsub : ∀ i, T i ⊆ Finset.Icc 1 (M + 1)) (π : Equiv.Perm ι) :
    IsDTS (reflectOneBasedFamily M T π) w ↔ IsDTS T w := by
  rw [← isDTS_comp_equiv T w π, isDTS_iff, isDTS_iff,
    isWeakDTS_reflectOneBasedFamily_iff hsub π, isWeakDTS_comp_equiv T w π]
  refine and_congr_right fun _ ↦ forall₂_congr fun j₁ j₂ ↦ imp_congr_right fun _ ↦ ?_
  dsimp only
  rw [reflectOneBasedFamily_apply, reflectOneBasedFamily_apply,
    posDiffFinset_reflectOneBasedFinset (hsub (π j₁)),
    posDiffFinset_reflectOneBasedFinset (hsub (π j₂))]

/-- `PaperLib.Combinatorics.reflectOneBasedFamily` preserves `PaperLib.Combinatorics.IsDTS` when
`∀ i, T i ⊆ Finset.Icc 1 (M + 1)`. -/
theorem IsDTS.reflectOneBasedFamily {ι : Type*} {M : ℕ} {T : ι → Finset ℕ} {w : ℕ}
    (h : IsDTS T w) (hsub : ∀ i, T i ⊆ Finset.Icc 1 (M + 1)) (π : Equiv.Perm ι) :
    IsDTS (reflectOneBasedFamily M T π) w :=
  (isDTS_reflectOneBasedFamily_iff hsub π).mpr h

/-- `PaperLib.Combinatorics.reflectOneBasedFamily` preserves and reflects
`PaperLib.Combinatorics.IsStrongDTS` when `∀ i, T i ⊆ Finset.Icc 1 (M + 1)`. -/
theorem isStrongDTS_reflectOneBasedFamily_iff {ι : Type*} [Fintype ι] {M : ℕ}
    {T : ι → Finset ℕ} {w : ℕ} (hsub : ∀ i, T i ⊆ Finset.Icc 1 (M + 1)) (π : Equiv.Perm ι) :
    IsStrongDTS (reflectOneBasedFamily M T π) w M ↔ IsStrongDTS T w M := by
  rw [← isStrongDTS_comp_equiv T w M π, isStrongDTS_iff, isStrongDTS_iff,
    isDTS_reflectOneBasedFamily_iff hsub π, isDTS_comp_equiv T w π,
    posDiffFinset_reflectOneBasedFamily_eq hsub π]

/-- `PaperLib.Combinatorics.reflectOneBasedFamily` preserves `PaperLib.Combinatorics.IsStrongDTS`
when `∀ i, T i ⊆ Finset.Icc 1 (M + 1)`. -/
theorem IsStrongDTS.reflectOneBasedFamily {ι : Type*} [Fintype ι] {M : ℕ} {T : ι → Finset ℕ}
    {w : ℕ} (h : IsStrongDTS T w M) (hsub : ∀ i, T i ⊆ Finset.Icc 1 (M + 1))
    (π : Equiv.Perm ι) :
    IsStrongDTS (reflectOneBasedFamily M T π) w M :=
  (isStrongDTS_reflectOneBasedFamily_iff hsub π).mpr h

/-- `PaperLib.Combinatorics.reflectOneBasedFamily` preserves and reflects
`PaperLib.Combinatorics.IsFullStrongDTS` when `∀ i, T i ⊆ Finset.Icc 1 (M + 1)`. -/
theorem isFullStrongDTS_reflectOneBasedFamily_iff {ι : Type*} [Fintype ι] {M : ℕ}
    {T : ι → Finset ℕ} {w : ℕ} (hsub : ∀ i, T i ⊆ Finset.Icc 1 (M + 1)) (π : Equiv.Perm ι) :
    IsFullStrongDTS (reflectOneBasedFamily M T π) w M ↔ IsFullStrongDTS T w M := by
  rw [← isFullStrongDTS_comp_equiv T w M π, isFullStrongDTS_iff, isFullStrongDTS_iff,
    isDTS_reflectOneBasedFamily_iff hsub π, isDTS_comp_equiv T w π,
    posDiffFinset_reflectOneBasedFamily_eq hsub π]

/-- `PaperLib.Combinatorics.reflectOneBasedFamily` preserves
`PaperLib.Combinatorics.IsFullStrongDTS` when `∀ i, T i ⊆ Finset.Icc 1 (M + 1)`. -/
theorem IsFullStrongDTS.reflectOneBasedFamily {ι : Type*} [Fintype ι] {M : ℕ} {T : ι → Finset ℕ}
    {w : ℕ} (h : IsFullStrongDTS T w M) (hsub : ∀ i, T i ⊆ Finset.Icc 1 (M + 1))
    (π : Equiv.Perm ι) :
    IsFullStrongDTS (reflectOneBasedFamily M T π) w M :=
  (isFullStrongDTS_reflectOneBasedFamily_iff hsub π).mpr h

end FamilyReflections

/-! ### 4. Scope and Span Preservation -/

section ScopeAndSpanPreservation

private lemma familyScope_reflectFamily_le {ι : Type*} [Fintype ι] {M : ℕ} {T : ι → Finset ℕ}
    (hsub : ∀ i, T i ⊆ Finset.Iic M) (π : Equiv.Perm ι) :
    familyScope (reflectFamily M T π) ≤ M := by
  rw [familyScope_le_iff]
  intro j
  rw [setScope_le_iff]
  intro x hx
  exact Finset.mem_Iic.mp (reflectFinset_subset_Iic (hsub (π j)) hx)

/-- If every block of `T : ι → Finset ℕ` contains `0` and `familyScope T = M`, then
`PaperLib.Combinatorics.reflectFamily M T π` preserves `familyScope`, yielding
`familyScope (reflectFamily M T π) = M`. -/
theorem familyScope_reflectFamily_eq {ι : Type*} [Fintype ι] {M : ℕ} {T : ι → Finset ℕ}
    (h0 : ∀ i, 0 ∈ T i) (hscope : familyScope T = M) (π : Equiv.Perm ι) :
    familyScope (reflectFamily M T π) = M := by
  have hsub : ∀ i, T i ⊆ Finset.Iic M := by
    intro i x hx
    exact Finset.mem_Iic.mpr
      ((le_setScope hx).trans ((setScope_le_familyScope T i).trans_eq hscope))
  refine le_antisymm (familyScope_reflectFamily_le hsub π) ?_
  rcases isEmpty_or_nonempty ι with h_empty | ⟨⟨i₀⟩⟩
  · have hM0 : M = 0 := by
      have hbot : familyScope T = 0 := by
        rw [familyScope_def]
        exact Finset.sup_eq_bot_of_isEmpty _ _
      exact hscope.symm.trans hbot
    omega
  · set j₀ : ι := π⁻¹ i₀
    have hmem0 : 0 ∈ T (π j₀) := h0 (π j₀)
    have hmemM : M ∈ reflectFamily M T π j₀ := by
      rw [reflectFamily_apply, mem_reflectFinset_iff, Polynomial.revAt_le le_rfl, Nat.sub_self]
      exact hmem0
    exact (le_setScope hmemM).trans (setScope_le_familyScope _ j₀)

private lemma familyScope_reflectOneBasedFamily_le {ι : Type*} [Fintype ι] {M : ℕ}
    {T : ι → Finset ℕ} (hscope : familyScope T ≤ M + 1) (π : Equiv.Perm ι) :
    familyScope (reflectOneBasedFamily M T π) ≤ M + 1 := by
  rw [familyScope_le_iff]
  intro j
  rw [setScope_le_iff]
  intro x hx
  rw [reflectOneBasedFamily_apply, mem_reflectOneBasedFinset_iff] at hx
  have hx_le : oneBasedReflect M x ≤ M + 1 :=
    (le_setScope hx).trans ((setScope_le_familyScope T (π j)).trans hscope)
  rw [oneBasedReflect_def] at hx_le
  split_ifs at hx_le with h
  · omega
  · exact hx_le

/-- If every block of `T : ι → Finset ℕ` contains `1` and `familyScope T = M + 1`, then
`PaperLib.Combinatorics.reflectOneBasedFamily M T π` preserves `familyScope`, yielding
`familyScope (reflectOneBasedFamily M T π) = M + 1`. -/
theorem familyScope_reflectOneBasedFamily_eq {ι : Type*} [Fintype ι] {M : ℕ}
    {T : ι → Finset ℕ} (h1 : ∀ i, 1 ∈ T i) (hscope : familyScope T = M + 1)
    (π : Equiv.Perm ι) :
    familyScope (reflectOneBasedFamily M T π) = M + 1 := by
  refine le_antisymm (familyScope_reflectOneBasedFamily_le hscope.le π) ?_
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hbot : familyScope T = 0 := by
      rw [familyScope_def]
      exact Finset.sup_eq_bot_of_isEmpty _ _
    omega
  obtain ⟨i₀⟩ := hne
  set j₀ : ι := π⁻¹ i₀
  have hmem1 : 1 ∈ T (π j₀) := h1 (π j₀)
  have hmemM : M + 1 ∈ reflectOneBasedFamily M T π j₀ := by
    rw [reflectOneBasedFamily_apply, mem_reflectOneBasedFinset_iff,
      oneBasedReflect_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    have heq : M + 2 - (M + 1) = 1 := by omega
    rwa [heq]
  exact (le_setScope hmemM).trans (setScope_le_familyScope _ j₀)

/-- For a full strong `(w, M)`-DTS in the `0`-based convention `T i ⊆ Finset.Iic M` with `0 < M`,
`PaperLib.Combinatorics.reflectFamily M T π` preserves `familyScope T = M`. -/
theorem IsFullStrongDTS.familyScope_reflectFamily_eq {ι : Type*} [Fintype ι]
    {T : ι → Finset ℕ} {w M : ℕ} (h : IsFullStrongDTS T w M) (hM : 0 < M)
    (hsub : ∀ i, T i ⊆ Finset.Iic M) (π : Equiv.Perm ι) :
    familyScope (PaperLib.Combinatorics.reflectFamily M T π) = M := by
  refine le_antisymm (familyScope_reflectFamily_le hsub π) ?_
  rcases h.zero_mem_and_mem_of_subset_Iic hM hsub with ⟨i, h0i, _⟩
  set j : ι := π⁻¹ i
  have hmemM : M ∈ PaperLib.Combinatorics.reflectFamily M T π j := by
    rw [PaperLib.Combinatorics.reflectFamily_apply, mem_reflectFinset_iff,
      Polynomial.revAt_le le_rfl, Nat.sub_self]
    simpa [j] using h0i
  exact (le_setScope hmemM).trans (setScope_le_familyScope _ j)

/-- For a full strong `(w, M)`-DTS in the `1`-based convention `T i ⊆ Finset.Icc 1 (M + 1)` with
`0 < M`, `PaperLib.Combinatorics.reflectOneBasedFamily M T π` preserves
`familyScope T = M + 1`. -/
theorem IsFullStrongDTS.familyScope_reflectOneBasedFamily_eq {ι : Type*} [Fintype ι]
    {T : ι → Finset ℕ} {w M : ℕ} (h : IsFullStrongDTS T w M) (hM : 0 < M)
    (hsub : ∀ i, T i ⊆ Finset.Icc 1 (M + 1)) (π : Equiv.Perm ι) :
    familyScope (PaperLib.Combinatorics.reflectOneBasedFamily M T π) = M + 1 := by
  have hscope : familyScope T ≤ M + 1 :=
    (h.familyScope_eq_add_one_of_subset_Icc hM hsub).le
  refine le_antisymm (familyScope_reflectOneBasedFamily_le hscope π) ?_
  rcases h.one_mem_and_add_one_mem_of_subset_Icc hM hsub with ⟨i, h1i, _⟩
  set j : ι := π⁻¹ i
  have hmemM : M + 1 ∈ PaperLib.Combinatorics.reflectOneBasedFamily M T π j := by
    rw [PaperLib.Combinatorics.reflectOneBasedFamily_apply, mem_reflectOneBasedFinset_iff,
      oneBasedReflect_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    have heq : M + 2 - (M + 1) = 1 := by omega
    rw [heq]
    simpa [j] using h1i
  exact (le_setScope hmemM).trans (setScope_le_familyScope _ j)

private lemma max'_sub_min'_image_sub {K : ℕ} {T : Finset ℕ} (hT_ne : T.Nonempty)
    {f : ℕ → ℕ} (hf_eq : ∀ x ∈ T, f x = K - x) (hf_le : ∀ x ∈ T, x ≤ K) :
    (T.image f).max' (hT_ne.image f) - (T.image f).min' (hT_ne.image f) =
      T.max' hT_ne - T.min' hT_ne := by
  set a := T.min' hT_ne
  set b := T.max' hT_ne
  have ha_mem : a ∈ T := T.min'_mem hT_ne
  have hb_mem : b ∈ T := T.max'_mem hT_ne
  have hab : a ≤ b := T.min'_le_max' hT_ne
  have hbK : b ≤ K := hf_le b hb_mem
  have hmax : (T.image f).max' (hT_ne.image f) = K - a := by
    refine le_antisymm ?_ ?_
    · rw [Finset.max'_le_iff]
      rintro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [hf_eq x hx]
      have hax : a ≤ x := T.min'_le x hx
      omega
    · rw [← hf_eq a ha_mem]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem f ha_mem)
  have hmin : (T.image f).min' (hT_ne.image f) = K - b := by
    refine le_antisymm ?_ ?_
    · rw [← hf_eq b hb_mem]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem f hb_mem)
    · rw [Finset.le_min'_iff]
      rintro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [hf_eq x hx]
      have hxb : x ≤ b := T.le_max' x hx
      omega
  rw [hmax, hmin]
  omega

/-- `PaperLib.Combinatorics.reflectFinset M` preserves the span `max' - min'` of any nonempty
subset `T ⊆ Finset.Iic M`. -/
theorem max'_sub_min'_reflectFinset {M : ℕ} {T : Finset ℕ} (hT_ne : T.Nonempty)
    (hT : T ⊆ Finset.Iic M) :
    (reflectFinset M T).max' (hT_ne.image (Polynomial.revAt M)) -
        (reflectFinset M T).min' (hT_ne.image (Polynomial.revAt M)) =
      T.max' hT_ne - T.min' hT_ne :=
  max'_sub_min'_image_sub hT_ne
    (fun _ hx ↦ Polynomial.revAt_le (Finset.mem_Iic.mp (hT hx)))
    (fun _ hx ↦ Finset.mem_Iic.mp (hT hx))

/-- `PaperLib.Combinatorics.reflectOneBasedFinset M` preserves the span `max' - min'` of any
nonempty subset `T ⊆ Finset.Icc 1 (M + 1)`. -/
theorem max'_sub_min'_reflectOneBasedFinset {M : ℕ} {T : Finset ℕ} (hT_ne : T.Nonempty)
    (hT : T ⊆ Finset.Icc 1 (M + 1)) :
    (reflectOneBasedFinset M T).max' (hT_ne.image (oneBasedReflect M)) -
        (reflectOneBasedFinset M T).min' (hT_ne.image (oneBasedReflect M)) =
      T.max' hT_ne - T.min' hT_ne :=
  max'_sub_min'_image_sub hT_ne
    (fun _ hx ↦ oneBasedReflect_of_mem_Icc (hT hx))
    (fun _ hx ↦ (Finset.mem_Icc.mp (hT hx)).2.trans (Nat.le_succ (M + 1)))

end ScopeAndSpanPreservation

end PaperLib.Combinatorics
