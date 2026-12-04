/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.NonlinearMDS.Basic

/-!
# MDS Subcode Switching, McNeish Products, and Matrix-Checked Module MDS Codes

This module develops MDS subcodes (`Coding.subcodeRestrict`, `Coding.IsMDSSubcode`),
independent switching of single MDS subcodes (`Coding.switch`, `Coding.IsMDSCode.switch`,
`Coding.exists_switch_mem`, `Coding.IsMDSSubcode.disjoint_pi`, `Coding.IsMDSSubcode.switch`)
and arbitrary `κ`-indexed families (`Coding.multiSwitch`, `Coding.IsMDSCode.multiSwitch`,
`Coding.exists_multiSwitch`), generalized Cartesian products (`Coding.genProdCode`,
`Coding.prodCode`, `Coding.isMDSCode_genProdCode`, `Coding.isMDSCode_prodCode`), and
matrix-checked module MDS codes over arbitrary (possibly infinite-dimensional) vector spaces
(`Coding.checkedModuleCode`, `Coding.isMDSCode_checkedModuleCode`,
`Coding.isMDSSubcode_affine_checkedModuleCode`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Coding.subcodeRestrict`, `Coding.IsMDSSubcode`: restriction of a code to a product subcube
  and the MDS subcode predicate.
* `Coding.switch`, `Coding.multiSwitch`: single-subcode and arbitrary `κ`-family switching.
* `Coding.genProdCode`, `Coding.prodCode`: generalized and direct Cartesian product codes.
* `Coding.checkedModuleCode`: `F`-submodule of `ι → V` cut out by parity-check matrix `H`.

## Main results

* `Coding.IsMDSCode.switch`, `Coding.exists_switch_mem`, `Coding.IsMDSSubcode.disjoint_pi`,
  `Coding.IsMDSSubcode.switch`, `Coding.IsMDSCode.multiSwitch`, `Coding.exists_multiSwitch`:
  subcube disjointness, stability, and independent / simultaneous switching theorems.
* `Coding.isMDSCode_genProdCode`, `Coding.isMDSCode_prodCode`: generalized and classical McNeish
  product theorems.
* `Coding.isMDSCode_checkedModuleCode`, `Coding.isMDSSubcode_affine_checkedModuleCode`: MDS
  property of matrix-checked module codes and their affine subspace subcodes.

## References

* D. S. Krotov and V. N. Potapov, *On Multifold MDS and Perfect Codes That Are Not Splittable
  into Onefold Codes*, Probl. Inf. Transm. 40 (2004), no. 1, 5--12,
  DOI `10.1023/b:prit.0000024875.79605.fc`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, vol. 16, North-Holland, Amsterdam, 1977, ISBN `0-444-85193-3`.
* R. M. Roth and G. Seroussi, *On generator matrices of MDS codes*, IEEE Trans. Inform. Theory
  31 (1985), no. 6, 826--830, DOI `10.1109/tit.1985.1057113`.
* R. C. Singleton, *Maximum distance $q$-nary codes*, IEEE Trans. Inform. Theory 10 (1964),
  no. 2, 116--118, DOI `10.1109/tit.1964.1053661`.

## Tags

MDS code, nonlinear MDS code, subcode switching, McNeish product, parity-check matrix
-/

public section

namespace Coding

open TauCeti

private lemma exists_compl_ncard_eq_sw {ι : Type*} [Fintype ι] {t : ℕ}
    (ht : t ≤ Fintype.card ι) :
    ∃ s : Set ι, sᶜ.ncard = t := by
  have hk : Fintype.card ι - t ≤ (Set.univ : Set ι).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  obtain ⟨s, -, hs⟩ := Set.exists_subset_card_eq hk
  have hsum := Set.ncard_add_ncard_compl s
  rw [Nat.card_eq_fintype_card, hs] at hsum
  exact ⟨s, by omega⟩

/-! ### MDS subcodes and independent switching -/

section Switching

/-- Restricts a subset `T ⊆ ∀ i, α i` to the product subcube `∀ i, A i`. -/
def subcodeRestrict {ι : Type*} {α : ι → Type*} (A : ∀ i, Set (α i)) (T : Set (∀ i, α i)) :
    Set (∀ i, A i) :=
  {y | (fun i ↦ (y i : α i)) ∈ T}

/-- Definitional expansion of `Coding.subcodeRestrict`. -/
theorem subcodeRestrict_def {ι : Type*} {α : ι → Type*} (A : ∀ i, Set (α i))
    (T : Set (∀ i, α i)) :
    subcodeRestrict A T = {y | (fun i ↦ (y i : α i)) ∈ T} :=
  (rfl)

@[simp, grind =]
theorem mem_subcodeRestrict {ι : Type*} {α : ι → Type*} {A : ∀ i, Set (α i)}
    {T : Set (∀ i, α i)} {y : ∀ i, A i} :
    y ∈ subcodeRestrict A T ↔ (fun i ↦ (y i : α i)) ∈ T :=
  Iff.rfl

/-- A subset `T` is an **MDS subcode** of `M` in the subcube `∏ i, A i` if `T = M ∩ ∏ i, A i`
and `T`, viewed inside `∀ i, A i`, is an `IsMDSCode t` code. -/
def IsMDSSubcode (t : ℕ) {ι : Type*} {α : ι → Type*} [Fintype ι]
    (M : Set (∀ i, α i)) (A : ∀ i, Set (α i)) (T : Set (∀ i, α i)) : Prop :=
  T = M ∩ Set.pi Set.univ A ∧ IsMDSCode t (subcodeRestrict A T)

/-- Definitional expansion of `Coding.IsMDSSubcode`. -/
theorem isMDSSubcode_def (t : ℕ) {ι : Type*} {α : ι → Type*} [Fintype ι]
    (M : Set (∀ i, α i)) (A : ∀ i, Set (α i)) (T : Set (∀ i, α i)) :
    IsMDSSubcode t M A T = (T = M ∩ Set.pi Set.univ A ∧ IsMDSCode t (subcodeRestrict A T)) :=
  (rfl)

@[simp, grind =]
theorem isMDSSubcode_iff (t : ℕ) {ι : Type*} {α : ι → Type*} [Fintype ι]
    (M : Set (∀ i, α i)) (A : ∀ i, Set (α i)) (T : Set (∀ i, α i)) :
    IsMDSSubcode t M A T ↔ T = M ∩ Set.pi Set.univ A ∧ IsMDSCode t (subcodeRestrict A T) :=
  Iff.rfl

/-- Switching replaces a subcode `T₁` inside `M` by `T₂`: `(M \ T₁) ∪ T₂`. -/
def switch {ι : Type*} {α : ι → Type*} (M T₁ T₂ : Set (∀ i, α i)) : Set (∀ i, α i) :=
  (M \ T₁) ∪ T₂

/-- Definitional expansion of `Coding.switch`. -/
theorem switch_def {ι : Type*} {α : ι → Type*} (M T₁ T₂ : Set (∀ i, α i)) :
    switch M T₁ T₂ = (M \ T₁) ∪ T₂ :=
  (rfl)

@[simp, grind =]
theorem mem_switch {ι : Type*} {α : ι → Type*} {M T₁ T₂ : Set (∀ i, α i)} {x : ∀ i, α i} :
    x ∈ switch M T₁ T₂ ↔ (x ∈ M ∧ x ∉ T₁) ∨ x ∈ T₂ := by
  simp [switch_def]

private lemma mem_of_isMDSSubcode_of_agree {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} {A : ∀ i, Set (α i)} {T : Set (∀ i, α i)}
    (hM : IsMDSCode t M) (hT : IsMDSSubcode t M A T)
    {s : Set ι} (hs : sᶜ.ncard = t) {y : ∀ i : s, α i} (hy : ∀ i : s, y i ∈ A i)
    {x' : ∀ i, α i} (hx'M : x' ∈ M) (hx'y : ∀ i : s, x' i = y i) :
    x' ∈ T := by
  obtain ⟨z, ⟨hzT, hzy⟩, _⟩ := ((isMDSCode_iff _ _).mp hT.2).2 s hs fun i ↦ ⟨y i, hy i⟩
  let w : ∀ i, α i := fun i ↦ (z i : α i)
  have hwT : w ∈ T := hzT
  have hwM : w ∈ M := (hT.1 ▸ hwT).1
  obtain ⟨_, -, hM_u⟩ := ((isMDSCode_iff _ _).mp hM).2 s hs y
  have heq : x' = w :=
    (hM_u x' ⟨hx'M, hx'y⟩).trans (hM_u w ⟨hwM, fun i ↦ congrArg Subtype.val (hzy i)⟩).symm
  exact heq ▸ hwT

private lemma exists_subcode_mem_of_isMDSCode {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {A : ∀ i, Set (α i)} {T : Set (∀ i, α i)}
    (ht : t ≤ Fintype.card ι) (hT : IsMDSCode t (subcodeRestrict A T))
    {u : ∀ i, α i} (hu : u ∈ Set.pi Set.univ A) :
    ∃ T' : Set (∀ i, α i),
      T' ⊆ Set.pi Set.univ A ∧ IsMDSCode t (subcodeRestrict A T') ∧ u ∈ T' := by
  classical
  obtain ⟨s, hs⟩ := exists_compl_ncard_eq_sw ht
  let uA : ∀ i, A i := fun i ↦ ⟨u i, hu i (Set.mem_univ i)⟩
  obtain ⟨vA, ⟨hvA, _⟩, _⟩ := ((isMDSCode_iff _ _).mp hT).2 s hs fun i ↦ uA i.1
  let σ : ∀ i, A i ≃ A i := fun i ↦ Equiv.swap (vA i) (uA i)
  let T'A : Set (∀ i, A i) := (fun z i ↦ σ i (z i)) '' subcodeRestrict A T
  let T' : Set (∀ i, α i) := (fun z : ∀ i, A i ↦ fun i ↦ (z i : α i)) '' T'A
  have hT'sub : T' ⊆ Set.pi Set.univ A := by
    rintro x ⟨z, _, rfl⟩ i _
    exact (z i).2
  have hT'res : subcodeRestrict A T' = T'A := by
    ext z
    simp only [mem_subcodeRestrict, T', Set.mem_image]
    exact ⟨fun ⟨z', hz', hzz'⟩ ↦ (funext fun i ↦ Subtype.ext (congrFun hzz' i)) ▸ hz',
      fun hz ↦ ⟨z, hz, rfl⟩⟩
  have hT'mds : IsMDSCode t (subcodeRestrict A T') := by
    rw [hT'res]
    exact hT.image_symbolEquiv σ
  have huT' : u ∈ T' := ⟨uA, ⟨vA, hvA, funext fun i ↦ by simp [σ]⟩, rfl⟩
  exact ⟨T', hT'sub, hT'mds, huT'⟩

/-- Switching an MDS subcode `T₁` of `M` in subcube `A` for any MDS code `T₂` in the same
subcube `A` produces an `IsMDSCode t` code. -/
theorem IsMDSCode.switch {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} {A : ∀ i, Set (α i)} {T₁ T₂ : Set (∀ i, α i)}
    (hM : IsMDSCode t M) (hT₁ : IsMDSSubcode t M A T₁) (hT₂sub : T₂ ⊆ Set.pi Set.univ A)
    (hT₂ : IsMDSCode t (subcodeRestrict A T₂)) :
    IsMDSCode t (Coding.switch M T₁ T₂) := by
  refine (isMDSCode_iff _ _).mpr ⟨hM.le_card, fun s hs y ↦ ?_⟩
  by_cases hyA : ∀ i : s, y i ∈ A i
  · let yA : ∀ i : s, A i := fun i ↦ ⟨y i, hyA i⟩
    obtain ⟨z₂, ⟨hz₂, hz₂y⟩, hz₂_u⟩ := ((isMDSCode_iff _ _).mp hT₂).2 s hs yA
    let x : ∀ i, α i := fun i ↦ (z₂ i : α i)
    have hx_mem : x ∈ Coding.switch M T₁ T₂ := mem_switch.mpr (Or.inr hz₂)
    refine ⟨x, ⟨hx_mem, fun i ↦ congrArg Subtype.val (hz₂y i)⟩, fun x' ⟨hx', hx'y⟩ ↦ ?_⟩
    rcases mem_switch.mp hx' with ⟨hx'M, hx'nT₁⟩ | hx'T₂
    · exact absurd (mem_of_isMDSSubcode_of_agree hM hT₁ hs hyA hx'M hx'y) hx'nT₁
    · have hx'A : x' ∈ Set.pi Set.univ A := hT₂sub hx'T₂
      let z₂' : ∀ i, A i := fun i ↦ ⟨x' i, hx'A i (Set.mem_univ i)⟩
      have hz₂' : z₂' = z₂ := hz₂_u z₂' ⟨hx'T₂, fun i ↦ Subtype.ext (hx'y i)⟩
      exact funext fun i ↦ congrArg Subtype.val (congrFun hz₂' i)
  · push Not at hyA
    obtain ⟨i₀, hi₀⟩ := hyA
    have not_mem_pi : ∀ x, (∀ i : s, x i = y i) → x ∉ Set.pi Set.univ A := fun x hx hpi ↦
      hi₀ (hx i₀ ▸ hpi i₀.1 (Set.mem_univ i₀.1))
    obtain ⟨x, ⟨hxM, hxy⟩, hx_u⟩ := ((isMDSCode_iff _ _).mp hM).2 s hs y
    have hxnT₁ : x ∉ T₁ := fun hT ↦
      not_mem_pi x hxy (by rw [hT₁.1] at hT; exact hT.2)
    refine ⟨x, ⟨mem_switch.mpr (Or.inl ⟨hxM, hxnT₁⟩), hxy⟩, fun x' ⟨hx', hx'y⟩ ↦ ?_⟩
    rcases mem_switch.mp hx' with ⟨hx'M, _⟩ | hx'T₂
    · exact hx_u x' ⟨hx'M, hx'y⟩
    · exact absurd (hT₂sub hx'T₂) (not_mem_pi x' hx'y)

/-- Given an MDS subcode `T₁` of `M` in `A` and any target word `u ∈ Set.pi Set.univ A`, there
exists an MDS code `T₂ ⊆ Set.pi Set.univ A` such that `switch M T₁ T₂` is MDS and contains `u`. -/
theorem exists_switch_mem {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} {A : ∀ i, Set (α i)} {T₁ : Set (∀ i, α i)}
    (hM : IsMDSCode t M) (hT₁ : IsMDSSubcode t M A T₁) {u : ∀ i, α i}
    (hu : u ∈ Set.pi Set.univ A) :
    ∃ T₂ : Set (∀ i, α i),
      T₂ ⊆ Set.pi Set.univ A ∧ IsMDSCode t (subcodeRestrict A T₂) ∧
        IsMDSCode t (switch M T₁ T₂) ∧ u ∈ switch M T₁ T₂ := by
  obtain ⟨T₂, hT₂sub, hT₂mds, huT₂⟩ :=
    exists_subcode_mem_of_isMDSCode hM.le_card hT₁.2 hu
  exact ⟨T₂, hT₂sub, hT₂mds, hM.switch hT₁ hT₂sub hT₂mds, mem_switch.mpr (Or.inr huT₂)⟩

/-- **Subcube disjointness**: if `T₁` and `T₂` are disjoint MDS subcodes of `M` in subcubes
`A₁` and `A₂`, then the ambient subcubes `Set.pi Set.univ A₁` and `Set.pi Set.univ A₂` are
themselves disjoint. -/
theorem IsMDSSubcode.disjoint_pi {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} {A₁ A₂ : ∀ i, Set (α i)} {T₁ T₂ : Set (∀ i, α i)}
    (hM : IsMDSCode t M) (hT₁ : IsMDSSubcode t M A₁ T₁) (hT₂ : IsMDSSubcode t M A₂ T₂)
    (hdisj : Disjoint T₁ T₂) :
    Disjoint (Set.pi Set.univ A₁) (Set.pi Set.univ A₂) := by
  refine Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
  obtain ⟨s, hs⟩ := exists_compl_ncard_eq_sw hM.le_card
  obtain ⟨x₁A, ⟨hx₁A, hx₁y⟩, _⟩ :=
    ((isMDSCode_iff _ _).mp hT₁.2).2 s hs fun i ↦ ⟨u i.1, hu₁ i.1 (Set.mem_univ _)⟩
  let x₁ : ∀ i, α i := fun i ↦ (x₁A i : α i)
  have hx₁T₁ : x₁ ∈ T₁ := hx₁A
  have hx₁M : x₁ ∈ M := (hT₁.1 ▸ hx₁T₁).1
  have hx₁T₂ : x₁ ∈ T₂ := mem_of_isMDSSubcode_of_agree hM hT₂ hs
    (fun i ↦ hu₂ i.1 (Set.mem_univ _)) hx₁M (fun i ↦ congrArg Subtype.val (hx₁y i))
  exact Set.disjoint_left.mp hdisj hx₁T₁ hx₁T₂

/-- Switching an MDS subcode `T₁` for any subset `T₂` of its subcube `A₁` preserves every
disjoint MDS subcode `B₁` of `M`. -/
theorem IsMDSSubcode.switch {t : ℕ} {ι : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} {A₁ A₂ : ∀ i, Set (α i)} {T₁ T₂ B₁ : Set (∀ i, α i)}
    (hM : IsMDSCode t M) (hT₁ : IsMDSSubcode t M A₁ T₁) (hB₁ : IsMDSSubcode t M A₂ B₁)
    (hdisj : Disjoint T₁ B₁) (hT₂sub : T₂ ⊆ Set.pi Set.univ A₁) :
    IsMDSSubcode t (Coding.switch M T₁ T₂) A₂ B₁ := by
  have hpi : Disjoint (Set.pi Set.univ A₁) (Set.pi Set.univ A₂) :=
    IsMDSSubcode.disjoint_pi hM hT₁ hB₁ hdisj
  refine ⟨?_, hB₁.2⟩
  ext x
  simp only [Set.mem_inter_iff, mem_switch]
  constructor
  · intro hxB
    have hxM : x ∈ M := (hB₁.1 ▸ hxB).1
    have hxA₂ : x ∈ Set.pi Set.univ A₂ := (hB₁.1 ▸ hxB).2
    exact ⟨Or.inl ⟨hxM, Set.disjoint_right.mp hdisj hxB⟩, hxA₂⟩
  · rintro ⟨⟨hxM, _⟩ | hxT₂, hxA₂⟩
    · exact hB₁.1.symm ▸ ⟨hxM, hxA₂⟩
    · exact absurd hxA₂ (Set.disjoint_left.mp hpi (hT₂sub hxT₂))

/-- Simultaneous switching of a `κ`-indexed family of subcodes `T k` by `T' k`:
`(M \ ⋃ k, T k) ∪ ⋃ k, T' k`. -/
def multiSwitch {ι κ : Type*} {α : ι → Type*} (M : Set (∀ i, α i))
    (T T' : κ → Set (∀ i, α i)) : Set (∀ i, α i) :=
  (M \ ⋃ k, T k) ∪ ⋃ k, T' k

/-- Definitional expansion of `Coding.multiSwitch`. -/
theorem multiSwitch_def {ι κ : Type*} {α : ι → Type*} (M : Set (∀ i, α i))
    (T T' : κ → Set (∀ i, α i)) :
    multiSwitch M T T' = (M \ ⋃ k, T k) ∪ ⋃ k, T' k :=
  (rfl)

@[simp, grind =]
theorem mem_multiSwitch {ι κ : Type*} {α : ι → Type*} {M : Set (∀ i, α i)}
    {T T' : κ → Set (∀ i, α i)} {x : ∀ i, α i} :
    x ∈ multiSwitch M T T' ↔ (x ∈ M ∧ ∀ k, x ∉ T k) ∨ ∃ k, x ∈ T' k := by
  simp [multiSwitch_def]

/-- Simultaneous switching of an arbitrary `κ`-indexed family of pairwise disjoint MDS subcodes
`T k` in subcubes `A k` by MDS codes `T' k` in `A k` produces an `IsMDSCode t` code. -/
theorem IsMDSCode.multiSwitch {t : ℕ} {ι κ : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} {A : κ → ∀ i, Set (α i)} {T T' : κ → Set (∀ i, α i)}
    (hM : IsMDSCode t M) (hT : ∀ k, IsMDSSubcode t M (A k) (T k))
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (T k₁) (T k₂))
    (hT'sub : ∀ k, T' k ⊆ Set.pi Set.univ (A k))
    (hT' : ∀ k, IsMDSCode t (subcodeRestrict (A k) (T' k))) :
    IsMDSCode t (Coding.multiSwitch M T T') := by
  refine (isMDSCode_iff _ _).mpr ⟨hM.le_card, fun s hs y ↦ ?_⟩
  have huniq_k : ∀ k₁ k₂, (∀ i : s, y i ∈ A k₁ i) → (∀ i : s, y i ∈ A k₂ i) → k₁ = k₂ := by
    intro k₁ k₂ hy₁ hy₂
    by_contra hne
    obtain ⟨z₁, ⟨hz₁, hz₁y⟩, _⟩ := ((isMDSCode_iff _ _).mp (hT k₁).2).2 s hs fun i ↦ ⟨y i, hy₁ i⟩
    let w₁ : ∀ i, α i := fun i ↦ (z₁ i : α i)
    have hw₁T : w₁ ∈ T k₁ := hz₁
    have hw₁M : w₁ ∈ M := ((hT k₁).1 ▸ hw₁T).1
    have hw₁T₂ : w₁ ∈ T k₂ := mem_of_isMDSSubcode_of_agree hM (hT k₂) hs hy₂
      hw₁M (fun i ↦ congrArg Subtype.val (hz₁y i))
    exact Set.disjoint_left.mp (hdisj hne) hw₁T hw₁T₂
  by_cases hyA : ∃ k, ∀ i : s, y i ∈ A k i
  · obtain ⟨k, hyk⟩ := hyA
    let yA : ∀ i : s, A k i := fun i ↦ ⟨y i, hyk i⟩
    obtain ⟨z₂, ⟨hz₂, hz₂y⟩, hz₂_u⟩ := ((isMDSCode_iff _ _).mp (hT' k)).2 s hs yA
    let x : ∀ i, α i := fun i ↦ (z₂ i : α i)
    refine ⟨x, ⟨mem_multiSwitch.mpr (Or.inr ⟨k, hz₂⟩), fun i ↦ congrArg Subtype.val (hz₂y i)⟩,
      fun x' ⟨hx', hx'y⟩ ↦ ?_⟩
    rcases mem_multiSwitch.mp hx' with ⟨hx'M, hx'nT⟩ | ⟨k', hx'T'⟩
    · exact absurd (mem_of_isMDSSubcode_of_agree hM (hT k) hs hyk hx'M hx'y) (hx'nT k)
    · have hyk' : ∀ i : s, y i ∈ A k' i := fun i ↦
        hx'y i ▸ hT'sub k' hx'T' i.1 (Set.mem_univ _)
      have hkk' : k' = k := huniq_k k' k hyk' hyk
      rw [hkk'] at hx'T'
      have hx'A : x' ∈ Set.pi Set.univ (A k) := hT'sub k hx'T'
      let z₂' : ∀ i, A k i := fun i ↦ ⟨x' i, hx'A i (Set.mem_univ _)⟩
      have hz₂' : z₂' = z₂ := hz₂_u z₂' ⟨hx'T', fun i ↦ Subtype.ext (hx'y i)⟩
      exact funext fun i ↦ congrArg Subtype.val (congrFun hz₂' i)
  · push Not at hyA
    have not_in_sub : ∀ k x, (∀ i : s, x i = y i) → x ∉ Set.pi Set.univ (A k) := fun k x hx hpi ↦
      let ⟨i₀, hi₀⟩ := hyA k
      hi₀ (hx i₀ ▸ hpi i₀.1 (Set.mem_univ _))
    obtain ⟨x, ⟨hxM, hxy⟩, hx_u⟩ := ((isMDSCode_iff _ _).mp hM).2 s hs y
    have hxnT : ∀ k, x ∉ T k := fun k hT' ↦
      not_in_sub k x hxy (by rw [(hT k).1] at hT'; exact hT'.2)
    refine ⟨x, ⟨mem_multiSwitch.mpr (Or.inl ⟨hxM, hxnT⟩), hxy⟩, fun x' ⟨hx', hx'y⟩ ↦ ?_⟩
    rcases mem_multiSwitch.mp hx' with ⟨hx'M, _⟩ | ⟨k, hx'T'⟩
    · exact hx_u x' ⟨hx'M, hx'y⟩
    · exact absurd (hT'sub k hx'T') (not_in_sub k x' hx'y)

/-- Simultaneous switching theorem: given an arbitrary `κ`-indexed family of pairwise disjoint
MDS subcodes `T k` of `M` in subcubes `A k` and prescribed words `u k ∈ Set.pi Set.univ (A k)`,
there exists a family `T' k ⊆ Set.pi Set.univ (A k)` of MDS subcodes such that `multiSwitch M T T'`
is an `IsMDSCode t` code containing every `u k`. -/
theorem exists_multiSwitch {t : ℕ} {ι κ : Type*} {α : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} {A : κ → ∀ i, Set (α i)} {T : κ → Set (∀ i, α i)}
    (hM : IsMDSCode t M) (hT : ∀ k, IsMDSSubcode t M (A k) (T k))
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (T k₁) (T k₂)) {u : κ → ∀ i, α i}
    (hu : ∀ k, u k ∈ Set.pi Set.univ (A k)) :
    ∃ T' : κ → Set (∀ i, α i),
      (∀ k, T' k ⊆ Set.pi Set.univ (A k)) ∧
        (∀ k, IsMDSCode t (subcodeRestrict (A k) (T' k))) ∧
        IsMDSCode t (multiSwitch M T T') ∧
        ∀ k, u k ∈ multiSwitch M T T' := by
  classical
  have hper : ∀ k : κ, ∃ T'k : Set (∀ i, α i),
      T'k ⊆ Set.pi Set.univ (A k) ∧ IsMDSCode t (subcodeRestrict (A k) T'k) ∧ u k ∈ T'k :=
    fun k ↦ exists_subcode_mem_of_isMDSCode hM.le_card (hT k).2 (hu k)
  choose T' hT'sub hT'mds huT' using hper
  exact ⟨T', hT'sub, hT'mds, hM.multiSwitch hT hdisj hT'sub hT'mds,
    fun k ↦ mem_multiSwitch.mpr (Or.inr ⟨k, huT' k⟩)⟩

end Switching

/-! ### Generalized Cartesian products and McNeish's theorem -/

section ProductCodes

/-- Generalized Cartesian product `⋃_{x ∈ M} x × U(x)` of an outer code `M` and a family of inner
codes `U x`, viewed in `∀ i, α i × β i`. -/
def genProdCode {ι : Type*} {α β : ι → Type*} (M : Set (∀ i, α i))
    (U : (∀ i, α i) → Set (∀ i, β i)) : Set (∀ i, α i × β i) :=
  {z | (fun i ↦ (z i).1) ∈ M ∧ (fun i ↦ (z i).2) ∈ U (fun i ↦ (z i).1)}

/-- Definitional expansion of `Coding.genProdCode`. -/
theorem genProdCode_def {ι : Type*} {α β : ι → Type*} (M : Set (∀ i, α i))
    (U : (∀ i, α i) → Set (∀ i, β i)) :
    genProdCode M U =
      {z | (fun i ↦ (z i).1) ∈ M ∧ (fun i ↦ (z i).2) ∈ U (fun i ↦ (z i).1)} :=
  (rfl)

@[simp, grind =]
theorem mem_genProdCode {ι : Type*} {α β : ι → Type*} {M : Set (∀ i, α i)}
    {U : (∀ i, α i) → Set (∀ i, β i)} {z : ∀ i, α i × β i} :
    z ∈ genProdCode M U ↔
      (fun i ↦ (z i).1) ∈ M ∧ (fun i ↦ (z i).2) ∈ U (fun i ↦ (z i).1) :=
  Iff.rfl

/-- Cartesian product `M₁ × M₂` of two codes on the same index type `ι`, viewed in
`∀ i, α i × β i`. -/
def prodCode {ι : Type*} {α β : ι → Type*} (M₁ : Set (∀ i, α i)) (M₂ : Set (∀ i, β i)) :
    Set (∀ i, α i × β i) :=
  genProdCode M₁ fun _ ↦ M₂

/-- Definitional expansion of `Coding.prodCode`. -/
theorem prodCode_def {ι : Type*} {α β : ι → Type*} (M₁ : Set (∀ i, α i))
    (M₂ : Set (∀ i, β i)) :
    prodCode M₁ M₂ = {z | (fun i ↦ (z i).1) ∈ M₁ ∧ (fun i ↦ (z i).2) ∈ M₂} :=
  (rfl)

@[simp, grind =]
theorem mem_prodCode {ι : Type*} {α β : ι → Type*} {M₁ : Set (∀ i, α i)}
    {M₂ : Set (∀ i, β i)} {z : ∀ i, α i × β i} :
    z ∈ prodCode M₁ M₂ ↔ (fun i ↦ (z i).1) ∈ M₁ ∧ (fun i ↦ (z i).2) ∈ M₂ :=
  Iff.rfl

/-- **Generalized McNeish product theorem**: if `M` is `IsMDSCode t` and `U x` is `IsMDSCode t`
for every `x ∈ M`, then `genProdCode M U` is `IsMDSCode t`. -/
theorem isMDSCode_genProdCode {t : ℕ} {ι : Type*} {α β : ι → Type*} [Fintype ι]
    {M : Set (∀ i, α i)} {U : (∀ i, α i) → Set (∀ i, β i)}
    (hM : IsMDSCode t M) (hU : ∀ x ∈ M, IsMDSCode t (U x)) :
    IsMDSCode t (genProdCode M U) := by
  refine (isMDSCode_iff _ _).mpr ⟨hM.le_card, fun s hs y ↦ ?_⟩
  obtain ⟨x, ⟨hxM, hxy⟩, hx_u⟩ := ((isMDSCode_iff _ _).mp hM).2 s hs fun i ↦ (y i).1
  obtain ⟨w, ⟨hwU, hwy⟩, hw_u⟩ := ((isMDSCode_iff _ _).mp (hU x hxM)).2 s hs fun i ↦ (y i).2
  refine ⟨fun i ↦ (x i, w i), ⟨⟨hxM, hwU⟩, fun i ↦ Prod.ext (hxy i) (hwy i)⟩, ?_⟩
  rintro z ⟨⟨hzM, hzU⟩, hzy⟩
  have hzx : (fun i ↦ (z i).1) = x :=
    hx_u (fun i ↦ (z i).1) ⟨hzM, fun i ↦ congrArg Prod.fst (hzy i)⟩
  have hzw : (fun i ↦ (z i).2) = w :=
    hw_u (fun i ↦ (z i).2) ⟨hzx ▸ hzU, fun i ↦ congrArg Prod.snd (hzy i)⟩
  exact funext fun i ↦ Prod.ext (congrFun hzx i) (congrFun hzw i)

/-- **McNeish's theorem**: the coordinatewise Cartesian product `prodCode M₁ M₂` of two
`IsMDSCode t` codes is an `IsMDSCode t` code. -/
theorem isMDSCode_prodCode {t : ℕ} {ι : Type*} {α β : ι → Type*} [Fintype ι]
    {M₁ : Set (∀ i, α i)} {M₂ : Set (∀ i, β i)}
    (hM₁ : IsMDSCode t M₁) (hM₂ : IsMDSCode t M₂) :
    IsMDSCode t (prodCode M₁ M₂) :=
  isMDSCode_genProdCode hM₁ fun _ _ ↦ hM₂

end ProductCodes

/-! ### Matrix-checked module MDS codes and affine MDS subcodes -/

section CheckedModule

/-- The `F`-submodule of `ι → V` consisting of all tuples `Y` whose matrix syndrome vanishes:
`∀ r, ∑ i, H r i • Y i = 0`. -/
def checkedModuleCode {F ι ρ : Type*} [CommSemiring F] [Fintype ι] (H : Matrix ρ ι F)
    (V : Type*) [AddCommMonoid V] [Module F V] : Submodule F (ι → V) where
  carrier := {Y | ∀ r : ρ, ∑ i : ι, H r i • Y i = 0}
  zero_mem' r := by simp
  add_mem' {Y Z} hY hZ r := by simp [smul_add, Finset.sum_add_distrib, hY r, hZ r]
  smul_mem' c {Y} hY r := by
    calc ∑ i : ι, H r i • (c • Y i)
        = ∑ i : ι, c • (H r i • Y i) := Finset.sum_congr rfl fun i _ ↦ by
          rw [smul_smul, mul_comm, ← smul_smul]
      _ = c • ∑ i : ι, H r i • Y i := (Finset.smul_sum).symm
      _ = 0 := by rw [hY r, smul_zero]

/-- Definitional expansion of `Coding.checkedModuleCode`. -/
theorem checkedModuleCode_def {F ι ρ : Type*} [CommSemiring F] [Fintype ι] (H : Matrix ρ ι F)
    (V : Type*) [AddCommMonoid V] [Module F V] :
    (checkedModuleCode H V : Set (ι → V)) = {Y | ∀ r : ρ, ∑ i : ι, H r i • Y i = 0} :=
  (rfl)

@[simp, grind =]
theorem mem_checkedModuleCode {F ι ρ : Type*} [CommSemiring F] [Fintype ι]
    {H : Matrix ρ ι F} {V : Type*} [AddCommMonoid V] [Module F V] {Y : ι → V} :
    Y ∈ checkedModuleCode H V ↔ ∀ r : ρ, ∑ i : ι, H r i • Y i = 0 :=
  Iff.rfl

private lemma checkedModuleCode_leftInverse_and_coeffs {F ι ρ : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype ρ] {C : LinearCode F ι} (hC : IsMDS C) {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) {s : Set ι} [Fintype ↥sᶜ] [DecidableEq ↥sᶜ]
    (hs : sᶜ.ncard = Fintype.card ι - Module.finrank F C) :
    (∃ A : ι → (↥sᶜ → F), ∀ (i : ι) (r : ρ), (∑ j : ↥sᶜ, H r j.1 * A i j) = H r i) ∧
      ∃ c : ↥sᶜ → ρ → F, ∀ (j₀ j : ↥sᶜ),
        (∑ r : ρ, c j₀ r * H r j.1) = if j = j₀ then 1 else 0 := by
  classical
  have hli : LinearIndepOn F H.col sᶜ :=
    (LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hC.ne_bot hH).mp hC sᶜ hs
  let L : (↥sᶜ → F) →ₗ[F] (ρ → F) :=
    { toFun c r := ∑ j : ↥sᶜ, H r j.1 * c j
      map_add' c₁ c₂ := funext fun r ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' a c := funext fun r ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hL_apply (c : ↥sᶜ → F) : L c = ∑ j : ↥sᶜ, c j • H.col j.1 := by
    ext r
    simp [L, Finset.sum_apply, mul_comm]
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hli' : LinearIndependent F (fun j : ↥sᶜ ↦ H.col j.1) := hli
    exact funext fun j ↦ linearIndependent_iff'.mp hli' Finset.univ c
      (by simpa [hL_apply] using hc) j (Finset.mem_univ j)
  have hrange_le : LinearMap.range L ≤ LinearMap.range H.mulVecLin := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun i ↦ if hi : i ∈ sᶜ then c ⟨i, hi⟩ else 0, funext fun r ↦ ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, L]
    change (∑ i : ι, H r i * if hi : i ∈ sᶜ then c ⟨i, hi⟩ else 0) =
      ∑ j : ↥sᶜ, H r j.1 * c j
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ sᶜ)
      fun i ↦ H r i * if hi : i ∈ sᶜ then c ⟨i, hi⟩ else 0]
    have h0 : (∑ i : {i // i ∉ sᶜ}, H r i.1 *
        if hi : i.1 ∈ sᶜ then c ⟨i.1, hi⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [i.2]
    rw [h0, add_zero]
    refine Finset.sum_congr (by convert rfl) fun j _ ↦ by simp [j.2]
  have hrank : H.rank = Fintype.card ι - Module.finrank F C := by
    have hdim := Matrix.finrank_checkedBy H
    rw [LinearCode.isParityCheckMatrix_def] at hH
    rw [hH] at hdim
    have hrl := Matrix.rank_le_card_width H
    omega
  have hfin_range : Module.finrank F (LinearMap.range L) =
      Module.finrank F (LinearMap.range H.mulVecLin) := by
    rw [LinearMap.finrank_range_of_inj hL_inj, Module.finrank_fintype_fun_eq_card,
      Set.fintypeCard_eq_ncard, hs, ← hrank, Matrix.rank]
  have hrange_eq : LinearMap.range L = LinearMap.range H.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hrange_le hfin_range
  have hcol_mem : ∀ i : ι, H.col i ∈ LinearMap.range L := fun i ↦ by
    rw [hrange_eq]
    refine ⟨Pi.single i 1, funext fun r ↦ ?_⟩
    simp [Matrix.mulVec_apply, dotProduct, Pi.single_apply]
  choose A hA using hcol_mem
  obtain ⟨P, hPL⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL_inj)
  have hP_col (j : ↥sᶜ) : P (H.col j.1) = Pi.single j 1 := by
    have h1 : L (Pi.single j 1) = H.col j.1 := by
      ext r
      simp [L, Pi.single_apply]
    rw [← h1, ← LinearMap.comp_apply, hPL, LinearMap.id_apply]
  refine ⟨⟨A, fun i r ↦ congrFun (hA i) r⟩, fun j₀ r ↦ P (Pi.single r 1) j₀, fun j₀ j ↦ ?_⟩
  have hcol : H.col j.1 = ∑ r : ρ, H r j.1 • Pi.single r (1 : F) := by
    ext r'
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : (P (H.col j.1)) j₀ = ∑ r : ρ, H r j.1 * P (Pi.single r 1) j₀ := by
    conv_lhs => rw [hcol]
    rw [map_sum]
    simp_rw [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hP_col] at h2
  simp only [Pi.single_apply] at h2
  have h2' : (if j₀ = j then (1 : F) else 0) = ∑ r : ρ, P (Pi.single r 1) j₀ * H r j.1 := by
    simpa [mul_comm] using h2
  rw [← h2']
  by_cases heq : j = j₀
  · subst heq; simp
  · simp [heq, Ne.symm heq]

/-- If `H` is a parity-check matrix of an MDS linear code `C : LinearCode F ι`, then for **every**
`F`-module `V` (possibly infinite-dimensional), `(checkedModuleCode H V : Set (ι → V))` is an
`IsMDSCode (Fintype.card ι - Module.finrank F C)` code. -/
theorem isMDSCode_checkedModuleCode {F ι ρ : Type*} [Field F] [DecidableEq F] [Fintype ι]
    [Finite ρ] {C : LinearCode F ι} (hC : IsMDS C) {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) (V : Type*) [AddCommGroup V] [Module F V] :
    IsMDSCode (Fintype.card ι - Module.finrank F C) (checkedModuleCode H V : Set (ι → V)) := by
  cases nonempty_fintype ρ
  classical
  refine (isMDSCode_iff _ _).mpr ⟨Nat.sub_le _ _, fun s hs y ↦ ?_⟩
  -- Step 1: Extract column-expansion coefficients `A` and dual coefficients `c` over `F`.
  obtain ⟨⟨A, hA⟩, c, hc⟩ := checkedModuleCode_leftInverse_and_coeffs hC hH hs
  -- Step 2: Construct the extending codeword `Y : ι → V` and verify its syndrome vanishes.
  let Y : ι → V := fun i ↦
    if his : i ∈ s then y ⟨i, his⟩ else - ∑ k : s, A k.1 ⟨i, his⟩ • y k
  have hY_mem : Y ∈ checkedModuleCode H V := by
    intro r
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ s) fun i ↦ H r i • Y i]
    have h1 : (∑ i : s, H r i.1 • Y i.1) = ∑ k : s, H r k.1 • y k :=
      Finset.sum_congr rfl fun k _ ↦ by simp [Y, k.2]
    have h2 : (∑ j : ↥sᶜ, H r j.1 • Y j.1) = - ∑ k : s, H r k.1 • y k := by
      have hs' : (∑ j : ↥sᶜ, H r j.1 • Y j.1) =
          - ∑ k : s, (∑ j : ↥sᶜ, H r j.1 * A k.1 j) • y k := by
        simp only [Y]
        have hstep : ∀ j : ↥sᶜ,
            H r j.1 • (if his : j.1 ∈ s then y ⟨j.1, his⟩
              else - ∑ k : s, A k.1 ⟨j.1, his⟩ • y k) =
            - ∑ k : s, (H r j.1 * A k.1 j) • y k := fun j ↦ by
          have hjns : j.1 ∉ s := j.2
          simp [hjns, smul_neg, Finset.smul_sum, smul_smul]
        rw [Finset.sum_congr rfl fun j _ ↦ hstep j, Finset.sum_neg_distrib, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_smul]
      rw [hs']
      exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ by rw [hA k.1 r])
    change (∑ i : s, H r i.1 • Y i.1) + (∑ j : ↥sᶜ, H r j.1 • Y j.1) = 0
    rw [h1, h2, add_neg_cancel]
  -- Step 3: Deduce uniqueness from `Y' - Y ∈ checkedModuleCode H V` and `hc`.
  refine ⟨Y, ⟨hY_mem, fun k ↦ by simp [Y, k.2]⟩, fun Y' ⟨hY'M, hY'y⟩ ↦ ?_⟩
  let Z := Y' - Y
  have hZM : Z ∈ checkedModuleCode H V := (checkedModuleCode H V).sub_mem hY'M hY_mem
  have hZs : ∀ i : s, Z i.1 = 0 := fun i ↦ by
    simp [Z, hY'y i, Y, i.2]
  ext i
  by_cases his : i ∈ s
  · simpa [Z, sub_eq_zero] using hZs ⟨i, his⟩
  · have hZ0 : Z i = 0 := by
      let j₀ : ↥sᶜ := ⟨i, his⟩
      have hsumZ : ∀ r : ρ, ∑ j : ↥sᶜ, H r j.1 • Z j.1 = 0 := fun r ↦ by
        have h0 := hZM r
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ s) fun l ↦ H r l • Z l] at h0
        change (∑ l : s, H r l.1 • Z l.1) + (∑ j : ↥sᶜ, H r j.1 • Z j.1) = 0 at h0
        have hs0 : (∑ l : s, H r l.1 • Z l.1) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by simp [hZs l]
        simpa [hs0] using h0
      have hcalc : (0 : V) = Z i := calc
        (0 : V) = ∑ r : ρ, c j₀ r • ∑ j : ↥sᶜ, H r j.1 • Z j.1 := by simp [hsumZ]
        _ = ∑ j : ↥sᶜ, (∑ r : ρ, c j₀ r * H r j.1) • Z j.1 := by
            simp_rw [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_smul).symm
        _ = ∑ j : ↥sᶜ, (if j = j₀ then (1 : F) else 0) • Z j.1 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hc j₀ j]
        _ = Z i := by simp [j₀]
      exact hcalc.symm
    exact sub_eq_zero.mp hZ0

/-- For any submodule `W : Submodule F V` and codeword `u ∈ checkedModuleCode H V`, the affine
translate `u + (checkedModuleCode H V ∩ W^ι)` is an MDS subcode of `checkedModuleCode H V` in
the affine subcube `fun i ↦ {v : V | v - u i ∈ W}`. -/
theorem isMDSSubcode_affine_checkedModuleCode {F ι ρ : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Finite ρ] {C : LinearCode F ι} (hC : IsMDS C) {H : Matrix ρ ι F}
    (hH : C.IsParityCheckMatrix H) {V : Type*} [AddCommGroup V] [Module F V]
    (W : Submodule F V) {u : ι → V} (hu : u ∈ checkedModuleCode H V) :
    IsMDSSubcode (Fintype.card ι - Module.finrank F C)
      (checkedModuleCode H V : Set (ι → V))
      (fun i ↦ {v : V | v - u i ∈ W})
      ((fun y ↦ u + y) ''
        ((checkedModuleCode H V : Set (ι → V)) ∩ Set.pi Set.univ (fun _ ↦ (W : Set V)))) := by
  let A : ∀ _ : ι, Set V := fun i ↦ {v : V | v - u i ∈ W}
  let T : Set (ι → V) := (fun y ↦ u + y) ''
    ((checkedModuleCode H V : Set (ι → V)) ∩ Set.pi Set.univ (fun _ ↦ (W : Set V)))
  have hT_eq : T = (checkedModuleCode H V : Set (ι → V)) ∩ Set.pi Set.univ A := by
    ext x
    simp only [T, Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_pi, Set.mem_univ,
      forall_true_left, A, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨hyM, hyW⟩, rfl⟩
      exact ⟨(checkedModuleCode H V).add_mem hu hyM, fun i ↦ by
        simpa [Pi.add_apply, add_sub_cancel_left] using hyW i⟩
    · rintro ⟨hxM, hxA⟩
      refine ⟨x - u, ⟨(checkedModuleCode H V).sub_mem hxM hu, fun i ↦ hxA i⟩,
        add_sub_cancel u x⟩
  let σ : ∀ i : ι, (W : Type _) ≃ (A i : Type _) := fun i ↦
    { toFun w := ⟨u i + w.1, by simp [A]⟩
      invFun v := ⟨v.1 - u i, v.2⟩
      left_inv w := Subtype.ext (by simp)
      right_inv v := Subtype.ext (by simp) }
  have hres : subcodeRestrict A T =
      (fun w : ι → W ↦ fun i ↦ σ i (w i)) '' (checkedModuleCode H W : Set (ι → W)) := by
    ext z
    simp only [mem_subcodeRestrict, Set.mem_image, SetLike.mem_coe, mem_checkedModuleCode]
    constructor
    · intro hz
      refine ⟨fun i ↦ ⟨(z i).1 - u i, (z i).2⟩, fun r ↦ Subtype.ext ?_, funext fun i ↦ ?_⟩
      · rcases hz with ⟨y, ⟨hyM, _⟩, hyz⟩
        have hy_eq : ∀ i, y i = (z i).1 - u i := fun i ↦
          eq_sub_of_add_eq' (congrFun hyz i)
        simpa [hy_eq, Submodule.coe_sum, SetLike.val_smul] using hyM r
      · exact Subtype.ext (add_sub_cancel (u i) (z i).1)
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun i ↦ (w i : V), ⟨fun r ↦ ?_, fun i _ ↦ (w i).2⟩, rfl⟩
      simpa [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (hw r)
  refine ⟨hT_eq, ?_⟩
  rw [hres]
  exact (isMDSCode_checkedModuleCode hC hH W).image_symbolEquiv σ

end CheckedModule

end Coding
