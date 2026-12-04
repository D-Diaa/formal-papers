/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.NonlinearMDS.Basic

/-!
# Coordinate Operations and Additive Extensions for Nonlinear MDS Codes

This module develops coordinate deletions (`Coding.deleteCoord`, retaining a coordinate set `s`
and deleting its complement `sᶜ`), single-coordinate projections (`Coding.coordProj`), retracts
(`Coding.retractAt`, `Coding.embeddedRetractAt`), their `Fin (d + 1)` specializations
(`Coding.finCodeProj`, `Coding.finCodeRetract`, `Coding.finEmbeddedRetract`), and the
distance-`2` additive extension (`Coding.extendAdd`, `Coding.finExtendAdd`) over arbitrary
(possibly non-abelian or infinite) additive groups, together with concrete `ZMod 3` examples.

## Main definitions

* `Coding.deleteCoord`, `Coding.coordProj`, `Coding.retractAt`, `Coding.embeddedRetractAt`:
  coordinate deletion, single-coordinate projection, retract, and embedded retract.
* `Coding.finCodeProj`, `Coding.finCodeRetract`, `Coding.finEmbeddedRetract`: `Fin (d + 1)`
  specializations of projection, retract, and embedded retract.
* `Coding.extendAdd`, `Coding.finExtendAdd`: distance-`2` additive extensions over an arbitrary
  additive group on `Option ι` and `Fin (n + 2)`.

## Main results

* `Coding.IsMDSCode.deleteCoord`, `Coding.IsMDSCode.coordProj`, `Coding.IsMDSCode.retractAt`,
  `Coding.IsMDSCode.finCodeProj`, `Coding.IsMDSCode.finCodeRetract`: preservation of MDS
  parameters under coordinate deletion, projection, and retraction.
* `Coding.IsMDSCode.extendAdd`, `Coding.retractAt_extendAdd_none_zero`,
  `Coding.IsMDSCode.finExtendAdd`, `Coding.finCodeRetract_finExtendAdd_last_zero`: distance-`2`
  additive extension preserves `IsMDSCode 1` and retracts at the adjoined `0` symbol back to `M`.
* `Coding.isMDSCode_extendAdd_fin_two_zmod_three`,
  `Coding.isMDSCode_finExtendAdd_fin_two_zmod_three`: concrete nonlinear `ZMod 3` MDS extension
  examples.

## References

* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  Cambridge, 2003, ISBN `978-0-521-78280-7`.
* D. S. Krotov and V. N. Potapov, *On Multifold MDS and Perfect Codes That Are Not Splittable
  into Onefold Codes*, Probl. Inf. Transm. 40 (2004), no. 1, 5--12,
  DOI `10.1023/b:prit.0000024875.79605.fc`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, vol. 16, North-Holland, Amsterdam, 1977, ISBN `0-444-85193-3`.
* R. C. Singleton, *Maximum distance $q$-nary codes*, IEEE Trans. Inform. Theory 10 (1964),
  no. 2, 116--118, DOI `10.1109/tit.1964.1053661`.

## Tags

MDS code, nonlinear MDS code, coordinate projection, retract, puncturing, shortening,
additive extension
-/

public section

namespace Coding

/-! ### Generic coordinate deletion, projection, and retraction -/

section GenericOperations

/-- Projection of `M` onto `∀ i : s, α i`, retaining the coordinate set `s` and deleting its
complement `sᶜ`. -/
def deleteCoord {ι : Type*} {α : ι → Type*} (s : Set ι) (M : Set (∀ i, α i)) :
    Set (∀ i : s, α i) :=
  (fun x : ∀ i, α i ↦ fun i : s ↦ x i) '' M

/-- Definitional expansion of `Coding.deleteCoord`. -/
theorem deleteCoord_def {ι : Type*} {α : ι → Type*} (s : Set ι) (M : Set (∀ i, α i)) :
    deleteCoord s M = (fun x : ∀ i, α i ↦ fun i : s ↦ x i) '' M :=
  (rfl)

/-- Membership characterization of `Coding.deleteCoord`. -/
@[simp, grind =]
theorem mem_deleteCoord {ι : Type*} {α : ι → Type*} {s : Set ι} {M : Set (∀ i, α i)}
    {y : ∀ i : s, α i} :
    y ∈ deleteCoord s M ↔ ∃ x ∈ M, ∀ i : s, x i = y i := by
  simp [deleteCoord_def, funext_iff]

/-- Single-coordinate projection deleting `i₀` and retaining `{i₀}ᶜ`. -/
def coordProj {ι : Type*} {α : ι → Type*} (M : Set (∀ i, α i)) (i₀ : ι) :
    Set (∀ j : ({i₀}ᶜ : Set ι), α j) :=
  deleteCoord {i₀}ᶜ M

/-- Definitional expansion of `Coding.coordProj`. -/
theorem coordProj_def {ι : Type*} {α : ι → Type*} (M : Set (∀ i, α i)) (i₀ : ι) :
    coordProj M i₀ = deleteCoord {i₀}ᶜ M :=
  (rfl)

/-- Membership characterization of `Coding.coordProj`. -/
@[simp, grind =]
theorem mem_coordProj {ι : Type*} {α : ι → Type*} {M : Set (∀ i, α i)} {i₀ : ι}
    {y : ∀ j : ({i₀}ᶜ : Set ι), α j} :
    y ∈ coordProj M i₀ ↔ ∃ x ∈ M, ∀ j : ({i₀}ᶜ : Set ι), x j = y j :=
  mem_deleteCoord

/-- Retract of `M` at coordinate `i₀` and symbol `a : α i₀`, retaining `{i₀}ᶜ`. -/
def retractAt {ι : Type*} {α : ι → Type*} (M : Set (∀ i, α i)) (i₀ : ι) (a : α i₀) :
    Set (∀ j : ({i₀}ᶜ : Set ι), α j) :=
  {y | ∃ x ∈ M, x i₀ = a ∧ ∀ j : ({i₀}ᶜ : Set ι), x j = y j}

/-- Definitional expansion of `Coding.retractAt`. -/
theorem retractAt_def {ι : Type*} {α : ι → Type*} (M : Set (∀ i, α i)) (i₀ : ι) (a : α i₀) :
    retractAt M i₀ a = {y | ∃ x ∈ M, x i₀ = a ∧ ∀ j : ({i₀}ᶜ : Set ι), x j = y j} :=
  (rfl)

/-- Membership characterization of `Coding.retractAt`. -/
@[simp, grind =]
theorem mem_retractAt {ι : Type*} {α : ι → Type*} {M : Set (∀ i, α i)} {i₀ : ι} {a : α i₀}
    {y : ∀ j : ({i₀}ᶜ : Set ι), α j} :
    y ∈ retractAt M i₀ a ↔ ∃ x ∈ M, x i₀ = a ∧ ∀ j : ({i₀}ᶜ : Set ι), x j = y j :=
  Iff.rfl

/-- Embedded retract `{x ∈ M | x i₀ = a}` inside the ambient word space `∀ i, α i`. -/
def embeddedRetractAt {ι : Type*} {α : ι → Type*} (M : Set (∀ i, α i)) (i₀ : ι) (a : α i₀) :
    Set (∀ i, α i) :=
  {x ∈ M | x i₀ = a}

/-- Definitional expansion of `Coding.embeddedRetractAt`. -/
theorem embeddedRetractAt_def {ι : Type*} {α : ι → Type*} (M : Set (∀ i, α i)) (i₀ : ι)
    (a : α i₀) :
    embeddedRetractAt M i₀ a = {x ∈ M | x i₀ = a} :=
  (rfl)

/-- Membership characterization of `Coding.embeddedRetractAt`. -/
@[simp, grind =]
theorem mem_embeddedRetractAt {ι : Type*} {α : ι → Type*} {M : Set (∀ i, α i)} {i₀ : ι}
    {a : α i₀} {x : ∀ i, α i} :
    x ∈ embeddedRetractAt M i₀ a ↔ x ∈ M ∧ x i₀ = a :=
  Iff.rfl

/-- Deleting `sᶜ.ncard` coordinates from an `IsMDSCode t M` code (with `sᶜ.ncard ≤ t`) yields
an `IsMDSCode (t - sᶜ.ncard)` code on `s`, with no nonemptiness assumption on the alphabets. -/
theorem IsMDSCode.deleteCoord {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} (h : IsMDSCode t M) (s : Set ι) [Fintype s] (hk : sᶜ.ncard ≤ t) :
    IsMDSCode (t - sᶜ.ncard) (Coding.deleteCoord s M) := by
  classical
  have hsum_s := Set.ncard_add_ncard_compl s
  rw [Nat.card_eq_fintype_card, ← Set.fintypeCard_eq_ncard s] at hsum_s
  have hlen : t - sᶜ.ncard ≤ Fintype.card s := by have := h.le_card; omega
  refine (isMDSCode_iff _ _).mpr ⟨hlen, fun u hu y ↦ ?_⟩
  let u' : Set ι := Subtype.val '' u
  have huc : (u')ᶜ = sᶜ ∪ Subtype.val '' uᶜ := by
    ext i
    simp only [u', Set.mem_compl_iff, Set.mem_image, Set.mem_union, Subtype.exists,
      exists_and_right, exists_eq_right, not_exists]
    by_cases his : i ∈ s <;> simp [his]
  have hdisj : Disjoint sᶜ (Subtype.val '' uᶜ) := Set.disjoint_left.mpr fun i hi1 hi2 ↦ by
    rcases hi2 with ⟨j, _, rfl⟩
    exact hi1 j.2
  have hu'c : (u')ᶜ.ncard = t := by
    rw [huc, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Subtype.val_injective, hu]
    omega
  have hi_s (i : u') : i.1 ∈ s := (Classical.choose_spec i.2).2 ▸ (Classical.choose i.2).2
  have hi_u (i : u') : ⟨i.1, hi_s i⟩ ∈ u := by
    have hs_eq : (⟨i.1, hi_s i⟩ : s) = Classical.choose i.2 :=
      Subtype.ext (Classical.choose_spec i.2).2.symm
    exact hs_eq ▸ (Classical.choose_spec i.2).1
  let y' : ∀ i : u', α i := fun i ↦ y ⟨⟨i.1, hi_s i⟩, hi_u i⟩
  obtain ⟨x, ⟨hxM, hxy⟩, hx_uniq⟩ := ((isMDSCode_iff _ _).mp h).2 u' hu'c y'
  refine ⟨fun j : s ↦ x j.1, ⟨mem_deleteCoord.mpr ⟨x, hxM, fun _ ↦ rfl⟩, fun k ↦ ?_⟩, ?_⟩
  · exact hxy ⟨k.1.1, Set.mem_image_of_mem Subtype.val k.2⟩
  · rintro z ⟨hz, hzy⟩
    obtain ⟨x', hx'M, hxz⟩ := mem_deleteCoord.mp hz
    have hx' : x' = x := hx_uniq x'
      ⟨hx'M, fun i ↦ (hxz ⟨i.1, hi_s i⟩).trans (hzy ⟨⟨i.1, hi_s i⟩, hi_u i⟩)⟩
    subst hx'
    exact funext fun j ↦ (hxz j).symm

/-- Projecting out one coordinate of an `IsMDSCode t M` code (with `1 ≤ t`) yields an
`IsMDSCode (t - 1)` code, requiring no nonemptiness assumption on the alphabets. -/
theorem IsMDSCode.coordProj {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} (h : IsMDSCode t M) (ht : 1 ≤ t) (i₀ : ι)
    [Fintype ({i₀}ᶜ : Set ι)] :
    IsMDSCode (t - 1) (Coding.coordProj M i₀) := by
  have hc : ({i₀}ᶜ : Set ι)ᶜ.ncard = 1 := by simp
  simpa only [coordProj_def, hc] using h.deleteCoord {i₀}ᶜ (by omega)

/-- Every retract of an `IsMDSCode t M` code (with `t < Fintype.card ι`) is again an
`IsMDSCode t` code. -/
theorem IsMDSCode.retractAt {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} (h : IsMDSCode t M) (ht : t < Fintype.card ι) (i₀ : ι)
    [Fintype ({i₀}ᶜ : Set ι)] (a : α i₀) :
    IsMDSCode t (Coding.retractAt M i₀ a) := by
  classical
  have hcard_c : Fintype.card ({i₀}ᶜ : Set ι) = Fintype.card ι - 1 := by
    rw [Set.fintypeCard_eq_ncard]
    have hsum := Set.ncard_add_ncard_compl ({i₀} : Set ι)
    rw [Nat.card_eq_fintype_card, Set.ncard_singleton] at hsum
    omega
  refine (isMDSCode_iff _ _).mpr ⟨by omega, fun u hu y ↦ ?_⟩
  let u' : Set ι := insert i₀ (Subtype.val '' u)
  have hu'c : (u')ᶜ = Subtype.val '' uᶜ := by
    ext i
    simp only [u', Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_image, Subtype.exists,
      exists_and_right, exists_eq_right, not_or, not_exists]
    by_cases hi : i = i₀ <;> simp [hi]
  have huc : (u')ᶜ.ncard = t := by
    rw [hu'c, Set.ncard_image_of_injective _ Subtype.val_injective, hu]
  have hi_mem_u : ∀ i : u', ∀ hi : i.1 ≠ i₀, (⟨i.1, hi⟩ : ({i₀}ᶜ : Set ι)) ∈ u := fun i hi ↦ by
    rcases i.2 with h0 | ⟨j, hj, hji⟩
    · exact absurd h0 hi
    · exact (Subtype.ext hji : j = ⟨i.1, hi⟩) ▸ hj
  let y' : ∀ i : u', α i := fun i ↦
    if hi : i.1 = i₀ then hi ▸ a else y ⟨⟨i.1, hi⟩, hi_mem_u i hi⟩
  obtain ⟨x, ⟨hxM, hxy⟩, hx_uniq⟩ := ((isMDSCode_iff _ _).mp h).2 u' huc y'
  have hxi₀ : x i₀ = a := by
    have h1 := hxy ⟨i₀, Set.mem_insert i₀ _⟩
    simpa [y'] using h1
  refine ⟨fun j : ({i₀}ᶜ : Set ι) ↦ x j.1,
    ⟨mem_retractAt.mpr ⟨x, hxM, hxi₀, fun _ ↦ rfl⟩, fun j ↦ ?_⟩, ?_⟩
  · have hmem : j.1.1 ∈ u' := Set.mem_insert_of_mem _ (Set.mem_image_of_mem Subtype.val j.2)
    have h1 := hxy ⟨j.1.1, hmem⟩
    have hjne : j.1.1 ≠ i₀ := j.1.2
    simpa [y', hjne] using h1
  · rintro z ⟨hz, hzy⟩
    obtain ⟨x', hx'M, hx'i₀, hx'z⟩ := mem_retractAt.mp hz
    have hx' : x' = x := hx_uniq x' ⟨hx'M, fun i ↦ by
      by_cases hi : i.1 = i₀
      · simp only [y', hi, ↓reduceDIte]
        refine eq_of_heq ((congr_arg_heq x' hi).trans ?_)
        rw [hx'i₀]
        exact (eqRec_heq _ _).symm
      · simp only [y', hi, ↓reduceDIte]
        let j : u := ⟨⟨i.1, hi⟩, hi_mem_u i hi⟩
        exact (hx'z j.1).trans (hzy j)⟩
    subst hx'
    exact funext fun j ↦ (hx'z j).symm

end GenericOperations

/-! ### `Fin (d + 1)` specialized projections and retracts -/

section FinOperations

/-- Coordinate projection deleting position `i` of a code on `Fin (d + 1)`. -/
def finCodeProj {d : ℕ} {α : Fin (d + 1) → Type*} (M : Set (∀ i, α i)) (i : Fin (d + 1)) :
    Set (∀ j : Fin d, α (i.succAbove j)) :=
  (fun x j ↦ x (i.succAbove j)) '' M

/-- Definitional expansion of `Coding.finCodeProj`. -/
theorem finCodeProj_def {d : ℕ} {α : Fin (d + 1) → Type*} (M : Set (∀ i, α i))
    (i : Fin (d + 1)) :
    finCodeProj M i = (fun x j ↦ x (i.succAbove j)) '' M :=
  (rfl)

/-- Membership characterization of `Coding.finCodeProj`. -/
@[simp, grind =]
theorem mem_finCodeProj {d : ℕ} {α : Fin (d + 1) → Type*} {M : Set (∀ i, α i)}
    {i : Fin (d + 1)} {y : ∀ j : Fin d, α (i.succAbove j)} :
    y ∈ finCodeProj M i ↔ ∃ x ∈ M, ∀ j : Fin d, x (i.succAbove j) = y j := by
  simp [finCodeProj_def, funext_iff]

/-- Retract of a code on `Fin (d + 1)` at position `i` and symbol `a : α i`. -/
def finCodeRetract {d : ℕ} {α : Fin (d + 1) → Type*} (M : Set (∀ i, α i)) (i : Fin (d + 1))
    (a : α i) : Set (∀ j : Fin d, α (i.succAbove j)) :=
  {y | Fin.insertNth i a y ∈ M}

/-- Definitional expansion of `Coding.finCodeRetract`. -/
theorem finCodeRetract_def {d : ℕ} {α : Fin (d + 1) → Type*} (M : Set (∀ i, α i))
    (i : Fin (d + 1)) (a : α i) :
    finCodeRetract M i a = {y | Fin.insertNth i a y ∈ M} :=
  (rfl)

/-- Membership characterization of `Coding.finCodeRetract`. -/
@[simp, grind =]
theorem mem_finCodeRetract {d : ℕ} {α : Fin (d + 1) → Type*} {M : Set (∀ i, α i)}
    {i : Fin (d + 1)} {a : α i} {y : ∀ j : Fin d, α (i.succAbove j)} :
    y ∈ finCodeRetract M i a ↔ Fin.insertNth i a y ∈ M :=
  Iff.rfl

/-- Embedded retract `{x ∈ M | x i = a}` of a code on `Fin (d + 1)`, specializing
`Coding.embeddedRetractAt` for API symmetry with `Coding.finCodeProj` and
`Coding.finCodeRetract`. -/
def finEmbeddedRetract {d : ℕ} {α : Fin (d + 1) → Type*} (M : Set (∀ i, α i))
    (i : Fin (d + 1)) (a : α i) : Set (∀ k, α k) :=
  embeddedRetractAt M i a

/-- Definitional expansion of `Coding.finEmbeddedRetract`. -/
theorem finEmbeddedRetract_def {d : ℕ} {α : Fin (d + 1) → Type*} (M : Set (∀ i, α i))
    (i : Fin (d + 1)) (a : α i) :
    finEmbeddedRetract M i a = embeddedRetractAt M i a :=
  (rfl)

/-- Membership characterization of `Coding.finEmbeddedRetract`. -/
@[simp, grind =]
theorem mem_finEmbeddedRetract {d : ℕ} {α : Fin (d + 1) → Type*} {M : Set (∀ i, α i)}
    {i : Fin (d + 1)} {a : α i} {x : ∀ k, α k} :
    x ∈ finEmbeddedRetract M i a ↔ x ∈ M ∧ x i = a :=
  Iff.rfl

private noncomputable abbrev finSuccAboveEquiv {d : ℕ} (i : Fin (d + 1)) :
    Fin d ≃ ({i}ᶜ : Set (Fin (d + 1))) where
  toFun j := ⟨i.succAbove j, Fin.succAbove_ne i j⟩
  invFun k := Classical.choose ((Fin.eq_self_or_eq_succAbove i k.1).resolve_left k.2)
  left_inv j := Fin.succAbove_right_injective
    (Classical.choose_spec ((Fin.eq_self_or_eq_succAbove i (i.succAbove j)).resolve_left
      (Fin.succAbove_ne i j))).symm
  right_inv k := Subtype.ext
    (Classical.choose_spec ((Fin.eq_self_or_eq_succAbove i k.1).resolve_left k.2)).symm

/-- `finCodeProj` preserves MDS codes, dropping the MDS parameter from `t` to `t - 1` when
`1 ≤ t`. -/
theorem IsMDSCode.finCodeProj {d t : ℕ} {α : Fin (d + 1) → Type*} {M : Set (∀ i, α i)}
    (h : IsMDSCode t M) (ht : 1 ≤ t) (i : Fin (d + 1)) :
    IsMDSCode (t - 1) (Coding.finCodeProj M i) := by
  have heq : Coding.finCodeProj M i =
      (fun y j ↦ y (finSuccAboveEquiv i j)) '' Coding.coordProj M i := by
    ext y
    rw [mem_finCodeProj, Set.mem_image]
    constructor
    · rintro ⟨x, hxM, hxy⟩
      exact ⟨fun k ↦ x k.1, mem_coordProj.mpr ⟨x, hxM, fun _ ↦ rfl⟩, funext fun j ↦ hxy j⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hxM, hxz⟩ := mem_coordProj.mp hz
      exact ⟨x, hxM, fun j ↦ hxz (finSuccAboveEquiv i j)⟩
  rw [heq]
  exact (h.coordProj ht i).reindex (finSuccAboveEquiv i)

/-- `finCodeRetract` preserves MDS codes with the same parameter `t` whenever `t ≤ d`. -/
theorem IsMDSCode.finCodeRetract {d t : ℕ} {α : Fin (d + 1) → Type*} {M : Set (∀ i, α i)}
    (h : IsMDSCode t M) (ht : t ≤ d) (i : Fin (d + 1)) (a : α i) :
    IsMDSCode t (Coding.finCodeRetract M i a) := by
  have heq : Coding.finCodeRetract M i a =
      (fun y j ↦ y (finSuccAboveEquiv i j)) '' Coding.retractAt M i a := by
    ext y
    rw [mem_finCodeRetract, Set.mem_image]
    constructor
    · intro hyM
      refine ⟨fun k ↦ Fin.insertNth i a y k.1,
        mem_retractAt.mpr ⟨Fin.insertNth i a y, hyM, by simp, fun _ ↦ rfl⟩,
        funext fun j ↦ ?_⟩
      simp [finSuccAboveEquiv]
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hxM, hxi, hxz⟩ := mem_retractAt.mp hz
      convert hxM using 1
      ext k
      rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
      · simp [hxi]
      · simpa [finSuccAboveEquiv] using (hxz ⟨i.succAbove j, Fin.succAbove_ne i j⟩).symm
  rw [heq]
  exact (h.retractAt (by simpa [Fintype.card_fin] using Nat.lt_succ_of_le ht) i a).reindex
    (finSuccAboveEquiv i)

end FinOperations

/-! ### Distance-2 additive extension and concrete `ZMod 3` examples -/

section ExtendAdd

/-- Distance-`2` additive extension of `M ⊆ ι → A` at coordinate `i₀` over an arbitrary additive
group `A`: each word `(x, a) ∈ M × A` produces the extended word placing `a` at `none`,
`x i₀ + a` at `some i₀`, and `x i` at `some i` (`i ≠ i₀`). -/
def extendAdd {ι A : Type*} [AddGroup A] (i₀ : ι) (M : Set (ι → A)) :
    Set (Option ι → A) :=
  {y | ∃ x ∈ M, (∀ i, i ≠ i₀ → y (some i) = x i) ∧ y (some i₀) = x i₀ + y none}

/-- Definitional expansion of `Coding.extendAdd`. -/
theorem extendAdd_def {ι A : Type*} [AddGroup A] (i₀ : ι) (M : Set (ι → A)) :
    extendAdd i₀ M =
      {y | ∃ x ∈ M, (∀ i, i ≠ i₀ → y (some i) = x i) ∧ y (some i₀) = x i₀ + y none} :=
  (rfl)

/-- Membership characterization of `Coding.extendAdd`. -/
@[simp, grind =]
theorem mem_extendAdd {ι A : Type*} [AddGroup A] {i₀ : ι} {M : Set (ι → A)}
    {y : Option ι → A} :
    y ∈ extendAdd i₀ M ↔
      ∃ x ∈ M, (∀ i, i ≠ i₀ → y (some i) = x i) ∧ y (some i₀) = x i₀ + y none :=
  Iff.rfl

private lemma extendAdd_mem_of_parts {ι A : Type*} [DecidableEq ι] [AddGroup A] {i₀ : ι}
    {M : Set (ι → A)} {x : ι → A} (hxM : x ∈ M) (a : A) :
    let w : Option ι → A := Option.elim' a fun i ↦ if i = i₀ then x i₀ + a else x i
    w ∈ extendAdd i₀ M :=
  ⟨x, hxM, fun i hi ↦ by simp [hi], by simp⟩

private lemma extendAdd_ext_eq {ι A : Type*} [DecidableEq ι] [AddGroup A] {i₀ : ι} {x : ι → A}
    {a : A} {z : Option ι → A} (hzn : z none = a) (hxne : ∀ i, i ≠ i₀ → z (some i) = x i)
    (hxeq : z (some i₀) = x i₀ + z none) :
    z = Option.elim' a fun i ↦ if i = i₀ then x i₀ + a else x i := by
  ext j
  cases j with
  | none => exact hzn
  | some i =>
    by_cases hi : i = i₀
    · subst hi; simp [hxeq, hzn]
    · simp [hi, hxne i hi]

/-- Distance-`2` additive extension preserves `IsMDSCode 1` over any (possibly non-abelian or
infinite) additive group `A`. -/
theorem IsMDSCode.extendAdd {ι A : Type*} [Fintype ι] [AddGroup A] {i₀ : ι}
    {M : Set (ι → A)} (h : IsMDSCode 1 M) :
    IsMDSCode 1 (Coding.extendAdd i₀ M) := by
  classical
  refine (isMDSCode_iff _ _).mpr ⟨by simp, fun s hs y ↦ ?_⟩
  obtain ⟨k, hk_eq⟩ := Set.ncard_eq_one.mp hs
  have hsk : ∀ j : Option ι, j ≠ k → j ∈ s := fun j hj ↦ by
    by_contra hjs
    have hmem : j ∈ sᶜ := hjs
    rw [hk_eq, Set.mem_singleton_iff] at hmem
    exact hj hmem
  cases k with
  | none =>
    -- Step 1: Omitted `none` determines `x ∈ M` on `{i₀}ᶜ`, then `a = -x i₀ + y (some i₀)`.
    let y₀ : ({i₀}ᶜ : Set ι) → A := fun i ↦ y ⟨some i.1, hsk (some i.1) (by simp)⟩
    obtain ⟨x, ⟨hxM, hxy₀⟩, hx_uniq⟩ := ((isMDSCode_iff _ _).mp h).2 {i₀}ᶜ (by simp) y₀
    let a : A := -x i₀ + y ⟨some i₀, hsk (some i₀) (by simp)⟩
    let w : Option ι → A := Option.elim' a fun i ↦ if i = i₀ then x i₀ + a else x i
    refine ⟨w, ⟨extendAdd_mem_of_parts hxM a, fun j ↦ ?_⟩, ?_⟩
    · cases jv : j.1 with
      | none =>
        have hns : (none : Option ι) ∉ sᶜ := fun hn ↦ hn (jv ▸ j.2)
        rw [hk_eq] at hns
        exact absurd rfl hns
      | some i =>
        have hj_eq : j = ⟨some i, hsk (some i) (by simp)⟩ := Subtype.ext jv
        rw [hj_eq]
        by_cases hi : i = i₀
        · subst hi; simp [w, a]
        · simpa [w, hi, y₀] using hxy₀ ⟨i, hi⟩
    · rintro z ⟨⟨x', hx'M, hx'ne, hx'eq⟩, hzy⟩
      have hx' : x' = x := hx_uniq x' ⟨hx'M, fun i ↦ by
        have h1 := hzy ⟨some i.1, hsk (some i.1) (by simp)⟩
        exact (hx'ne i.1 i.2).symm.trans h1⟩
      subst hx'
      have hzn : z none = a := by
        have h1 := hzy ⟨some i₀, hsk (some i₀) (by simp)⟩
        dsimp [a]
        rw [← h1, hx'eq, neg_add_cancel_left]
      exact extendAdd_ext_eq hzn hx'ne hx'eq
  | some j₀ =>
    by_cases hj₀ : j₀ = i₀
    · -- Step 2: Omitted `some i₀` gives `a = y none` and determines `x ∈ M` on `{i₀}ᶜ`.
      let y₀ : ({i₀}ᶜ : Set ι) → A :=
        fun i ↦ y ⟨some i.1, hsk (some i.1) (by simp [hj₀, show i.1 ≠ i₀ from i.2])⟩
      obtain ⟨x, ⟨hxM, hxy₀⟩, hx_uniq⟩ := ((isMDSCode_iff _ _).mp h).2 {i₀}ᶜ (by simp) y₀
      let a : A := y ⟨none, hsk none (by simp)⟩
      let w : Option ι → A := Option.elim' a fun i ↦ if i = i₀ then x i₀ + a else x i
      refine ⟨w, ⟨extendAdd_mem_of_parts hxM a, fun j ↦ ?_⟩, ?_⟩
      · cases jv : j.1 with
        | none =>
          have hj_eq : j = ⟨none, hsk none (by simp)⟩ := Subtype.ext jv
          rw [hj_eq]; simp [w, a]
        | some i =>
          have hi : i ≠ i₀ := fun hEq ↦ by
            have hns : (some j₀ : Option ι) ∉ sᶜ := fun hn ↦ hn (hj₀ ▸ hEq ▸ jv ▸ j.2)
            rw [hk_eq] at hns
            exact hns rfl
          have hj_eq : j = ⟨some i, hsk (some i) (by simp [hj₀, hi])⟩ := Subtype.ext jv
          rw [hj_eq]
          simpa [w, hi, y₀] using hxy₀ ⟨i, hi⟩
      · rintro z ⟨⟨x', hx'M, hx'ne, hx'eq⟩, hzy⟩
        have hzn : z none = a := hzy ⟨none, hsk none (by simp)⟩
        have hx' : x' = x := hx_uniq x' ⟨hx'M, fun i ↦ by
          have h1 := hzy ⟨some i.1, hsk (some i.1) (by simp [hj₀, show i.1 ≠ i₀ from i.2])⟩
          exact (hx'ne i.1 i.2).symm.trans h1⟩
        subst hx'
        exact extendAdd_ext_eq hzn hx'ne hx'eq
    · -- Step 3: Omitted `some j₀` (`j₀ ≠ i₀`) sets `x i₀ = y (some i₀) - a` and fixes `x ∈ M`.
      let a : A := y ⟨none, hsk none (by simp)⟩
      let y₀ : ({j₀}ᶜ : Set ι) → A := fun i ↦
        if i.1 = i₀ then y ⟨some i₀, hsk (some i₀) (by simp [Ne.symm hj₀])⟩ - a
        else y ⟨some i.1, hsk (some i.1) (by simp [show i.1 ≠ j₀ from i.2])⟩
      obtain ⟨x, ⟨hxM, hxy₀⟩, hx_uniq⟩ := ((isMDSCode_iff _ _).mp h).2 {j₀}ᶜ (by simp) y₀
      let w : Option ι → A := Option.elim' a fun i ↦ if i = i₀ then x i₀ + a else x i
      refine ⟨w, ⟨extendAdd_mem_of_parts hxM a, fun j ↦ ?_⟩, ?_⟩
      · cases jv : j.1 with
        | none =>
          have hj_eq : j = ⟨none, hsk none (by simp)⟩ := Subtype.ext jv
          rw [hj_eq]; simp [w, a]
        | some i =>
          have hij : i ≠ j₀ := fun hEq ↦ by
            have hns : (some j₀ : Option ι) ∉ sᶜ := fun hn ↦ hn (hEq ▸ jv ▸ j.2)
            rw [hk_eq] at hns
            exact hns rfl
          have hj_eq : j = ⟨some i, hsk (some i) (by simp [hij])⟩ := Subtype.ext jv
          rw [hj_eq]
          by_cases hi : i = i₀
          · have h1 := hxy₀ ⟨i, hij⟩
            simp only [y₀, hi, ↓reduceIte] at h1
            have hi₀ : w (some i) = x i₀ + a := by simp [w, hi]
            rw [hi₀, h1, sub_add_cancel]
            exact congrArg y (Subtype.ext (by simp [hi]))
          · have h1 := hxy₀ ⟨i, hij⟩
            simp only [y₀, hi, ↓reduceIte] at h1
            simpa [w, hi] using h1
      · rintro z ⟨⟨x', hx'M, hx'ne, hx'eq⟩, hzy⟩
        have hzn : z none = a := hzy ⟨none, hsk none (by simp)⟩
        have hx' : x' = x := hx_uniq x' ⟨hx'M, fun i ↦ by
          by_cases hi : i.1 = i₀
          · have h1 := hzy ⟨some i₀, hsk (some i₀) (by simp [Ne.symm hj₀])⟩
            simp only [y₀, hi, ↓reduceIte]
            rw [← h1, hx'eq, hzn, add_sub_cancel_right]
          · have h1 := hzy ⟨some i.1, hsk (some i.1) (by simp [show i.1 ≠ j₀ from i.2])⟩
            simp only [y₀, hi, ↓reduceIte]
            exact (hx'ne i.1 hi).symm.trans h1⟩
        subst hx'
        exact extendAdd_ext_eq hzn hx'ne hx'eq

/-- Retracting `extendAdd i₀ M` at `none` with value `0` recovers `M` (under the canonical
identification `some : ι → {none}ᶜ`). -/
theorem retractAt_extendAdd_none_zero {ι A : Type*} [AddGroup A] (i₀ : ι) (M : Set (ι → A)) :
    retractAt (extendAdd i₀ M) none 0 = (fun y i ↦ y ⟨some i, by simp⟩) ⁻¹' M := by
  ext y
  simp only [mem_retractAt, mem_extendAdd, Set.mem_preimage]
  constructor
  · rintro ⟨z, ⟨x, hxM, hzne, hzeq⟩, hz0, hzy⟩
    convert hxM using 1
    ext i
    rw [← hzy ⟨some i, by simp⟩]
    by_cases hi : i = i₀
    · subst hi; simp [hzeq, hz0]
    · exact hzne i hi
  · intro hyM
    refine ⟨Option.elim' 0 (fun i ↦ y ⟨some i, by simp⟩), ⟨_, hyM, fun _ _ ↦ rfl, by simp⟩,
      rfl, fun j ↦ ?_⟩
    cases jv : j.1 with
    | none => exact absurd jv j.2
    | some i =>
      have hj_eq : j = ⟨some i, by simp⟩ := Subtype.ext jv
      rw [hj_eq]; simp

/-- Distance-`2` additive extension on `Fin (n + 1) → A` producing a code in `Fin (n + 2) → A`
with `a` appended at `Fin.last (n + 1)` and `x (Fin.last n)` shifted by `+ a`. -/
def finExtendAdd {n : ℕ} {A : Type*} [AddGroup A] (M : Set (Fin (n + 1) → A)) :
    Set (Fin (n + 2) → A) :=
  {y | ∃ x ∈ M, ∃ a : A,
    y = Fin.insertNth (Fin.last (n + 1)) a
      (Function.update x (Fin.last n) (x (Fin.last n) + a))}

/-- Definitional expansion of `Coding.finExtendAdd`. -/
theorem finExtendAdd_def {n : ℕ} {A : Type*} [AddGroup A] (M : Set (Fin (n + 1) → A)) :
    finExtendAdd M =
      {y | ∃ x ∈ M, ∃ a : A,
        y = Fin.insertNth (Fin.last (n + 1)) a
          (Function.update x (Fin.last n) (x (Fin.last n) + a))} :=
  (rfl)

/-- Membership characterization of `Coding.finExtendAdd`. -/
@[simp, grind =]
theorem mem_finExtendAdd {n : ℕ} {A : Type*} [AddGroup A] {M : Set (Fin (n + 1) → A)}
    {y : Fin (n + 2) → A} :
    y ∈ finExtendAdd M ↔ ∃ x ∈ M, ∃ a : A,
      y = Fin.insertNth (Fin.last (n + 1)) a
        (Function.update x (Fin.last n) (x (Fin.last n) + a)) :=
  Iff.rfl

/-- `finExtendAdd` preserves `IsMDSCode 1` over any additive group `A`. -/
theorem IsMDSCode.finExtendAdd {n : ℕ} {A : Type*} [AddGroup A] {M : Set (Fin (n + 1) → A)}
    (h : IsMDSCode 1 M) :
    IsMDSCode 1 (Coding.finExtendAdd M) := by
  have heq : Coding.finExtendAdd M =
      (fun y k ↦ y (finSuccEquivLast (n := n + 1) k)) ''
        Coding.extendAdd (Fin.last n) M := by
    ext y
    simp only [mem_finExtendAdd, Set.mem_image, mem_extendAdd]
    constructor
    · rintro ⟨x, hxM, a, rfl⟩
      refine ⟨Option.elim' a (Function.update x (Fin.last n) (x (Fin.last n) + a)),
        ⟨x, hxM, fun i hi ↦ by simp [hi], by simp⟩, funext fun k ↦ ?_⟩
      by_cases hk : k = Fin.last (n + 1)
      · subst hk; simp
      · have h1 : (Fin.last (n + 1)).succAbove (k.castPred hk) = k := by simp
        have hcast : (k.castPred hk).castSucc = k := Fin.castSucc_castPred k hk
        conv_lhs => rw [← hcast]
        rw [finSuccEquivLast_castSucc, Option.elim'_some]
        conv_rhs => rw [← h1]
        rw [Fin.insertNth_apply_succAbove]
    · rintro ⟨z, ⟨x, hxM, hzne, hzeq⟩, rfl⟩
      refine ⟨x, hxM, z none, funext fun k ↦ ?_⟩
      by_cases hk : k = Fin.last (n + 1)
      · subst hk; simp
      · have h1 : (Fin.last (n + 1)).succAbove (k.castPred hk) = k := by simp
        have hcast : (k.castPred hk).castSucc = k := Fin.castSucc_castPred k hk
        conv_rhs => rw [← h1]
        rw [Fin.insertNth_apply_succAbove]
        conv_lhs => rw [← hcast]
        rw [finSuccEquivLast_castSucc]
        by_cases hj : k.castPred hk = Fin.last n
        · rw [hj, hzeq]
          simp
        · rw [Function.update_of_ne hj, hzne _ hj]
  rw [heq]
  exact h.extendAdd.reindex (finSuccEquivLast (n := n + 1))

/-- Retracting `finExtendAdd M` at the last coordinate `Fin.last (n + 1)` with value `0`
recovers `M` identically. -/
theorem finCodeRetract_finExtendAdd_last_zero {n : ℕ} {A : Type*} [AddGroup A]
    (M : Set (Fin (n + 1) → A)) :
    finCodeRetract (finExtendAdd M) (Fin.last (n + 1)) 0 = M := by
  ext y
  simp only [mem_finCodeRetract, mem_finExtendAdd, Fin.insertNth_inj]
  constructor
  · rintro ⟨x, hxM, a, ha, hy⟩
    obtain rfl := ha.symm
    simp only [add_zero, Function.update_eq_self] at hy
    exact hy ▸ hxM
  · intro hyM
    exact ⟨y, hyM, 0, rfl, by simp⟩

/-- Concrete example for `extendAdd`: extending the nonlinear `MDS(1, 2, 3)` code over `ZMod 3`
yields an `IsMDSCode 1` code on `Option (Fin 2) → ZMod 3` of cardinality `9`. -/
theorem isMDSCode_extendAdd_fin_two_zmod_three :
    let M : Set (Fin 2 → ZMod 3) := {![0, 1], ![1, 0], ![2, 2]}
    IsMDSCode 1 (extendAdd (1 : Fin 2) M) ∧ (extendAdd (1 : Fin 2) M).ncard = 9 := by
  intro M
  have hmds : IsMDSCode 1 (extendAdd (1 : Fin 2) M) := isMDSCode_fin_two_zmod_three.1.extendAdd
  have hpow := hmds.ncard_eq_pow
  rw [Fintype.card_option, Fintype.card_fin, ZMod.card] at hpow
  norm_num at hpow
  exact ⟨hmds, hpow⟩

/-- Concrete example for `finExtendAdd`: extending the nonlinear `MDS(1, 2, 3)` code over `ZMod 3`
yields an `IsMDSCode 1` code on `Fin 3 → ZMod 3` of cardinality `9` whose last-coordinate zero
retract equals `M`. -/
theorem isMDSCode_finExtendAdd_fin_two_zmod_three :
    let M : Set (Fin 2 → ZMod 3) := {![0, 1], ![1, 0], ![2, 2]}
    IsMDSCode 1 (finExtendAdd M) ∧ (finExtendAdd M).ncard = 9 ∧
      finCodeRetract (finExtendAdd M) (Fin.last 2) 0 = M := by
  intro M
  have hmds : IsMDSCode 1 (finExtendAdd M) := isMDSCode_fin_two_zmod_three.1.finExtendAdd
  have hpow := hmds.ncard_eq_pow
  rw [Fintype.card_fin, ZMod.card] at hpow
  norm_num at hpow
  exact ⟨hmds, hpow, finCodeRetract_finExtendAdd_last_zero M⟩

end ExtendAdd

end Coding
