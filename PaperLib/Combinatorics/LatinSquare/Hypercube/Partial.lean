module

public import PaperLib.Combinatorics.LatinSquare.Hypercube.EthierMullen

import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Defs

/-!
# Partial Mutually Orthogonal Latin Hypercubes and Embedding-Distance Bridges

This module introduces partially mutually orthogonal families of $s$-dimensional hypercubes
(`LatinSquare.IsPartialMutuallyOrthogonalHypercubes`), family-extension along alphabet maps
(`LatinSquare.PartialFamilyExtends`), uniform and auxiliary-symbol-augmented joint graph codes
(`LatinSquare.partialJointCodeUniform`, `LatinSquare.partialJointCode`), specializations to
`t = 1` and `s = 2`, minimum Hamming-distance bounds `t + 1 ≤ hammingDist z₁ z₂` with no
matching-domain assumption, MDS-code embedding transfer, and concrete witnesses over `ZMod 3` and
`ZMod 5`.

## Main declarations

* `LatinSquare.IsPartialMutuallyOrthogonalHypercubes`,
  `LatinSquare.isPartialMutuallyOrthogonalHypercubes_iff`,
  `LatinSquare.PartialFamilyExtends`, `LatinSquare.partialFamilyExtends_iff`.
* `LatinSquare.isPartialMutuallyOrthogonalHypercubes_finOne_iff`,
  `LatinSquare.isPartialMutuallyOrthogonalHypercubes_finTwo_iff`.
* `LatinSquare.partialJointCodeUniform`, `LatinSquare.mem_partialJointCodeUniform`,
  `LatinSquare.partialJointCode`, `LatinSquare.mem_partialJointCode`.
* `LatinSquare.IsPartialMutuallyOrthogonalHypercubes.dist_ge_partialJointCodeUniform`,
  `LatinSquare.IsPartialMutuallyOrthogonalHypercubes.dist_ge_partialJointCode`,
  `LatinSquare.partialFamilyExtends_of_subset_jointGraph`.
* `LatinSquare.exists_isPartialMutuallyOrthogonalHypercubes_and_not_zmodThree`,
  `LatinSquare.exists_partialJointCode_dist_ge_three_and_not_zmodFive`.
-/

public section

namespace LatinSquare

open TauCeti

/-! ### Partial mutually orthogonal families and embedding-distance bridges -/

section PartialOrthogonal

/-- A family `P : ι → (Fin s → α) → Option α` of partial $s$-ary hypercubes is **partially
mutually orthogonal** when no two distinct inputs `x ≠ x'` agreeing on `U ⊆ Fin s` can produce
matching defined symbols `(P j x = P j x' = some v_j)` across a finite subset `V ⊆ ι` of size
`Uᶜ.ncard`. -/
def IsPartialMutuallyOrthogonalHypercubes {ι : Type*} {s : ℕ} {α : Type*}
    (P : ι → (Fin s → α) → Option α) : Prop :=
  ∀ (U : Set (Fin s)) (V : Set ι), V.Finite → Uᶜ.ncard = V.ncard → ∀ x x' : Fin s → α,
    (∀ i ∈ U, x i = x' i) → (∀ j ∈ V, ∃ v : α, P j x = some v ∧ P j x' = some v) → x = x'

/-- Definitional expansion of `LatinSquare.IsPartialMutuallyOrthogonalHypercubes`. -/
theorem isPartialMutuallyOrthogonalHypercubes_def {ι : Type*} {s : ℕ} {α : Type*}
    (P : ι → (Fin s → α) → Option α) :
    IsPartialMutuallyOrthogonalHypercubes P =
      ∀ (U : Set (Fin s)) (V : Set ι), V.Finite → Uᶜ.ncard = V.ncard → ∀ x x' : Fin s → α,
        (∀ i ∈ U, x i = x' i) →
          (∀ j ∈ V, ∃ v : α, P j x = some v ∧ P j x' = some v) → x = x' :=
  (rfl)

/-- Characterization of `LatinSquare.IsPartialMutuallyOrthogonalHypercubes`. -/
theorem isPartialMutuallyOrthogonalHypercubes_iff {ι : Type*} {s : ℕ} {α : Type*}
    {P : ι → (Fin s → α) → Option α} :
    IsPartialMutuallyOrthogonalHypercubes P ↔
      ∀ (U : Set (Fin s)) (V : Set ι), V.Finite → Uᶜ.ncard = V.ncard → ∀ x x' : Fin s → α,
        (∀ i ∈ U, x i = x' i) →
          (∀ j ∈ V, ∃ v : α, P j x = some v ∧ P j x' = some v) → x = x' :=
  Iff.rfl

/-- Extension of a partial family `P` along a map `f : α → β` into a total family `L`
(injectivity of `f` is supplied separately when `f` is an alphabet embedding). -/
def PartialFamilyExtends {ι : Type*} {s : ℕ} {α β : Type*} (f : α → β)
    (P : ι → (Fin s → α) → Option α) (L : ι → (Fin s → β) → β) : Prop :=
  ∀ j x v, P j x = some v → L j (f ∘ x) = f v

/-- Definitional expansion of `LatinSquare.PartialFamilyExtends`. -/
theorem partialFamilyExtends_def {ι : Type*} {s : ℕ} {α β : Type*} (f : α → β)
    (P : ι → (Fin s → α) → Option α) (L : ι → (Fin s → β) → β) :
    PartialFamilyExtends f P L = ∀ j x v, P j x = some v → L j (f ∘ x) = f v :=
  (rfl)

/-- Characterization of `LatinSquare.PartialFamilyExtends`. -/
theorem partialFamilyExtends_iff {ι : Type*} {s : ℕ} {α β : Type*} {f : α → β}
    {P : ι → (Fin s → α) → Option α} {L : ι → (Fin s → β) → β} :
    PartialFamilyExtends f P L ↔ ∀ j x v, P j x = some v → L j (f ∘ x) = f v :=
  Iff.rfl

/-- For `t = 1`, partial mutual orthogonality of `{P}` reduces to `IsPartialLatinHypercube P`. -/
theorem isPartialMutuallyOrthogonalHypercubes_finOne_iff {s : ℕ} {α : Type*}
    (P : (Fin s → α) → Option α) :
    IsPartialMutuallyOrthogonalHypercubes (fun _ : Fin 1 ↦ P) ↔ IsPartialLatinHypercube P := by
  rw [isPartialLatinHypercube_iff]
  constructor
  · intro h k x a₁ a₂ z h₁ h₂
    let U : Set (Fin s) := {k}ᶜ
    let V : Set (Fin 1) := {0}
    have hUV : Uᶜ.ncard = V.ncard := by simp [U, V]
    have heq := h U V (Set.finite_singleton 0) hUV (Function.update x k a₁)
      (Function.update x k a₂) (fun i hi ↦ by have hik : i ≠ k := hi; simp [hik])
      (fun _ _ ↦ ⟨z, h₁, h₂⟩)
    have hk := congrFun heq k
    simpa using hk
  · rintro h U V - hUV x x' hxU hxV
    by_cases hV : V = ∅
    · subst hV
      have hUc : Uᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite Uᶜ)).mp (by simpa using hUV)
      ext i
      by_contra hne
      have hiU : i ∉ U := fun hi ↦ hne (hxU i hi)
      have : i ∈ Uᶜ := hiU
      rw [hUc] at this
      exact this
    · obtain ⟨j₀, hj₀⟩ := Set.nonempty_iff_ne_empty.mpr hV
      have hVu : V = Set.univ := by
        ext j
        simp only [Set.mem_univ, iff_true]
        rw [Fin.fin_one_eq_zero j, ← Fin.fin_one_eq_zero j₀]
        exact hj₀
      have hUc1 : Uᶜ.ncard = 1 := by simpa [hVu] using hUV
      obtain ⟨k, hk⟩ := Set.ncard_eq_one.mp hUc1
      obtain ⟨z, hz₁, hz₂⟩ := hxV 0 (hVu ▸ Set.mem_univ 0)
      have hUeq : U = {k}ᶜ := by rw [← compl_compl U, hk]
      have hx'eq : x' = Function.update x k (x' k) := by
        ext i
        by_cases hik : i = k
        · subst hik; simp
        · have hiU : i ∈ U := by rw [hUeq]; exact hik
          simp [hik, hxU i hiU]
      have ha : x k = x' k := h k x (x k) (x' k) z (by simpa using hz₁) (by rwa [← hx'eq])
      ext i
      by_cases hik : i = k
      · exact hik ▸ ha
      · exact hxU i (by rw [hUeq]; exact hik)

/-- For `s = 2`, partial mutual orthogonality of `(P_j)` reduces to each `P_j` being a partial
Latin square together with pairwise uniqueness of filled symbol pairs across distinct indices. -/
theorem isPartialMutuallyOrthogonalHypercubes_finTwo_iff {ι : Type*} {α : Type*}
    (P : ι → α → α → Option α) :
    IsPartialMutuallyOrthogonalHypercubes (fun j x ↦ P j (x (0 : Fin 2)) (x (1 : Fin 2))) ↔
      (∀ j, IsPartialLatinSquare (P j)) ∧
        ∀ ⦃j₁ j₂⦄, j₁ ≠ j₂ → ∀ r₁ c₁ r₂ c₂ v₁ v₂,
          P j₁ r₁ c₁ = some v₁ → P j₁ r₂ c₂ = some v₁ →
          P j₂ r₁ c₁ = some v₂ → P j₂ r₂ c₂ = some v₂ → r₁ = r₂ ∧ c₁ = c₂ := by
  classical
  constructor
  · intro h
    refine ⟨fun j ↦ ⟨fun r c₁ c₂ v h₁ h₂ ↦ ?_, fun c r₁ r₂ v h₁ h₂ ↦ ?_⟩,
      fun j₁ j₂ hj r₁ c₁ r₂ c₂ v₁ v₂ h11 h12 h21 h22 ↦ ?_⟩
    · have heq := h {0} {j} (Set.finite_singleton j) (by
        have h0 : ({(0 : Fin 2)}ᶜ : Set (Fin 2)) = {1} := by ext k; fin_cases k <;> simp
        rw [h0, Set.ncard_singleton, Set.ncard_singleton]) ![r, c₁] ![r, c₂]
        (fun i hi ↦ by have : i = 0 := hi; subst this; rfl)
        (fun k hk ↦ ⟨v, (hk ▸ h₁), (hk ▸ h₂)⟩)
      simpa using congrFun heq 1
    · have heq := h {1} {j} (Set.finite_singleton j) (by
        have h1' : ({(1 : Fin 2)}ᶜ : Set (Fin 2)) = {0} := by ext k; fin_cases k <;> simp
        rw [h1', Set.ncard_singleton, Set.ncard_singleton]) ![r₁, c] ![r₂, c]
        (fun i hi ↦ by have : i = 1 := hi; subst this; rfl)
        (fun k hk ↦ ⟨v, (hk ▸ h₁), (hk ▸ h₂)⟩)
      simpa using congrFun heq 0
    · have heq := h ∅ {j₁, j₂} (by simp) (by
        have he : (∅ᶜ : Set (Fin 2)).ncard = 2 := by simp
        rw [he, Set.ncard_pair hj]) ![r₁, c₁] ![r₂, c₂]
        (fun _ hi ↦ False.elim hi)
        (fun k hk ↦ by
          rcases hk with rfl | rfl
          · exact ⟨v₁, h11, h12⟩
          · exact ⟨v₂, h21, h22⟩)
      exact ⟨by simpa using congrFun heq 0, by simpa using congrFun heq 1⟩
  · rintro ⟨hPLS, hpair⟩ U V - hUV x x' hxU hxV
    have hUsum := Set.ncard_add_ncard_compl U
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hUsum
    rcases (show Uᶜ.ncard = 0 ∨ Uᶜ.ncard = 1 ∨ Uᶜ.ncard = 2 by omega) with h0 | h1 | h2
    · have hUc : Uᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite Uᶜ)).mp h0
      ext i
      by_contra hne
      have hi : i ∈ Uᶜ := fun hiU ↦ hne (hxU i hiU)
      rw [hUc] at hi
      exact hi
    · obtain ⟨k, hk⟩ := Set.ncard_eq_one.mp h1
      obtain ⟨j₀, hj₀⟩ := Set.ncard_eq_one.mp (hUV.symm.trans h1)
      have hUeq : U = {k}ᶜ := by rw [← compl_compl U, hk]
      obtain ⟨v, hv₁, hv₂⟩ := hxV j₀ (hj₀ ▸ Set.mem_singleton j₀)
      fin_cases k
      · have h1U : (1 : Fin 2) ∈ U := by rw [hUeq]; decide
        have hx1 : x 1 = x' 1 := hxU 1 h1U
        have hx0 : x 0 = x' 0 := (hPLS j₀).2 (x 1) (x 0) (x' 0) v hv₁ (hx1 ▸ hv₂)
        ext i; fin_cases i <;> assumption
      · have h0U : (0 : Fin 2) ∈ U := by rw [hUeq]; decide
        have hx0 : x 0 = x' 0 := hxU 0 h0U
        have hx1 : x 1 = x' 1 := (hPLS j₀).1 (x 0) (x 1) (x' 1) v hv₁ (hx0 ▸ hv₂)
        ext i; fin_cases i <;> assumption
    · obtain ⟨j₁, j₂, hj₁₂, hVeq⟩ := Set.ncard_eq_two.mp (hUV.symm.trans h2)
      obtain ⟨v₁, h11, h12⟩ := hxV j₁ (hVeq ▸ Set.mem_insert j₁ {j₂})
      obtain ⟨v₂, h21, h22⟩ := hxV j₂ (hVeq ▸ Set.mem_insert_of_mem j₁ (Set.mem_singleton j₂))
      obtain ⟨hr, hc⟩ := hpair hj₁₂ (x 0) (x 1) (x' 0) (x' 1) v₁ v₂ h11 h12 h21 h22
      ext i; fin_cases i <;> assumption

/-- Joint graph code over `α` directly for a partial family `P` (capturing all tuples `x` where
every `P j x` is filled). -/
def partialJointCodeUniform {ι : Type*} {s : ℕ} {α : Type*} (P : ι → (Fin s → α) → Option α) :
    Set (Fin s ⊕ ι → α) :=
  {z | ∀ j : ι, P j (fun i ↦ z (Sum.inl i)) = some (z (Sum.inr j))}

/-- Definitional expansion of `LatinSquare.partialJointCodeUniform`. -/
theorem partialJointCodeUniform_def {ι : Type*} {s : ℕ} {α : Type*}
    (P : ι → (Fin s → α) → Option α) :
    partialJointCodeUniform P =
      {z | ∀ j : ι, P j (fun i ↦ z (Sum.inl i)) = some (z (Sum.inr j))} :=
  (rfl)

@[simp, grind =]
theorem mem_partialJointCodeUniform {ι : Type*} {s : ℕ} {α : Type*}
    {P : ι → (Fin s → α) → Option α} {z : Fin s ⊕ ι → α} :
    z ∈ partialJointCodeUniform P ↔
      ∀ j : ι, P j (fun i ↦ z (Sum.inl i)) = some (z (Sum.inr j)) :=
  Iff.rfl

/-- Augmented joint graph code of an arbitrary partial family `P : ι → (Fin s → α) → Option α`
over `α ⊕ (ι × (Fin s → α))`, filling missing coordinates `(j, x)` with distinct auxiliary
symbols `Sum.inr (j, x)` whenever at least one `P j' x` is defined. -/
def partialJointCode {ι : Type*} {s : ℕ} {α : Type*} (P : ι → (Fin s → α) → Option α) :
    Set (Fin s ⊕ ι → α ⊕ (ι × (Fin s → α))) :=
  {z | ∃ x : Fin s → α, (∃ j : ι, (P j x).isSome) ∧
    (∀ i : Fin s, z (Sum.inl i) = Sum.inl (x i)) ∧
    ∀ j : ι, z (Sum.inr j) = match P j x with | some v => Sum.inl v | none => Sum.inr (j, x)}

/-- Definitional expansion of `LatinSquare.partialJointCode`. -/
theorem partialJointCode_def {ι : Type*} {s : ℕ} {α : Type*}
    (P : ι → (Fin s → α) → Option α) :
    partialJointCode P =
      {z | ∃ x : Fin s → α, (∃ j : ι, (P j x).isSome) ∧
        (∀ i : Fin s, z (Sum.inl i) = Sum.inl (x i)) ∧
        ∀ j : ι, z (Sum.inr j) =
          match P j x with | some v => Sum.inl v | none => Sum.inr (j, x)} :=
  (rfl)

@[simp, grind =]
theorem mem_partialJointCode {ι : Type*} {s : ℕ} {α : Type*}
    {P : ι → (Fin s → α) → Option α} {z : Fin s ⊕ ι → α ⊕ (ι × (Fin s → α))} :
    z ∈ partialJointCode P ↔
      ∃ x : Fin s → α, (∃ j : ι, (P j x).isSome) ∧
        (∀ i : Fin s, z (Sum.inl i) = Sum.inl (x i)) ∧
        ∀ j : ι, z (Sum.inr j) =
          match P j x with | some v => Sum.inl v | none => Sum.inr (j, x) :=
  Iff.rfl

/-- Distinct codewords in `partialJointCodeUniform P` have Hamming distance at least
`Fintype.card ι + 1` whenever `P` is partially mutually orthogonal. -/
theorem IsPartialMutuallyOrthogonalHypercubes.dist_ge_partialJointCodeUniform
    {ι : Type*} [Fintype ι] {s : ℕ} {α : Type*} [DecidableEq α]
    {P : ι → (Fin s → α) → Option α} (hP : IsPartialMutuallyOrthogonalHypercubes P) :
    ∀ z₁ ∈ partialJointCodeUniform P, ∀ z₂ ∈ partialJointCodeUniform P, z₁ ≠ z₂ →
      Fintype.card ι + 1 ≤ hammingDist z₁ z₂ := by
  classical
  intro z₁ hz₁ z₂ hz₂ hne
  by_contra hlt
  let U : Set (Fin s) := {i | z₁ (Sum.inl i) = z₂ (Sum.inl i)}
  let V : Set ι := {j | z₁ (Sum.inr j) = z₂ (Sum.inr j)}
  have hd : hammingDist z₁ z₂ = Uᶜ.ncard + Vᶜ.ncard := by
    rw [hammingDist_eq_ncard_setOf_ne]
    have heq : {p : Fin s ⊕ ι | z₁ p ≠ z₂ p} = Sum.inl '' Uᶜ ∪ Sum.inr '' Vᶜ := by
      ext p; cases p <;> simp [U, V]
    have hdisj : Disjoint (Sum.inl '' Uᶜ : Set (Fin s ⊕ ι)) (Sum.inr '' Vᶜ) :=
      Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        rcases hp₁ with ⟨i, _, rfl⟩
        rcases hp₂ with ⟨j, _, hj⟩
        cases hj
    rw [heq, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
  have hVsum := Set.ncard_add_ncard_compl V
  rw [Nat.card_eq_fintype_card] at hVsum
  have hle : Uᶜ.ncard ≤ V.ncard := by omega
  obtain ⟨V', hV'V, hV'card⟩ := Set.exists_subset_card_eq hle
  have heq_in : (fun i ↦ z₁ (Sum.inl i)) = (fun i ↦ z₂ (Sum.inl i)) :=
    hP U V' (Set.toFinite V') hV'card.symm (fun i ↦ z₁ (Sum.inl i)) (fun i ↦ z₂ (Sum.inl i))
      (fun _ hi ↦ hi) fun j hj ↦ ⟨z₁ (Sum.inr j), hz₁ j, (hV'V hj) ▸ hz₂ j⟩
  apply hne
  ext p
  cases p with
  | inl i => exact congrFun heq_in i
  | inr j =>
    have h1 := hz₁ j
    have h2 := hz₂ j
    rw [heq_in] at h1
    exact Option.some.inj (h1.symm.trans h2)

/-- Distinct codewords in the augmented code `partialJointCode P` have Hamming distance at least
`Fintype.card ι + 1` whenever `P` is partially mutually orthogonal (with no matching-domain
assumption). -/
theorem IsPartialMutuallyOrthogonalHypercubes.dist_ge_partialJointCode
    {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ} {α : Type*} [DecidableEq α]
    {P : ι → (Fin s → α) → Option α} (hP : IsPartialMutuallyOrthogonalHypercubes P) :
    ∀ z₁ ∈ partialJointCode P, ∀ z₂ ∈ partialJointCode P, z₁ ≠ z₂ →
      Fintype.card ι + 1 ≤ hammingDist z₁ z₂ := by
  classical
  intro z₁ hz₁ z₂ hz₂ hne
  rcases hz₁ with ⟨x₁, -, h1in, h1out⟩
  rcases hz₂ with ⟨x₂, -, h2in, h2out⟩
  have hx12 : x₁ ≠ x₂ := by
    intro heq
    apply hne
    ext p
    cases p with
    | inl i => rw [h1in i, h2in i, heq]
    | inr j => rw [h1out j, h2out j, heq]
  by_contra hlt
  let U : Set (Fin s) := {i | x₁ i = x₂ i}
  let V : Set ι := {j | z₁ (Sum.inr j) = z₂ (Sum.inr j)}
  have hd : hammingDist z₁ z₂ = Uᶜ.ncard + Vᶜ.ncard := by
    rw [hammingDist_eq_ncard_setOf_ne]
    have heq : {p : Fin s ⊕ ι | z₁ p ≠ z₂ p} = Sum.inl '' Uᶜ ∪ Sum.inr '' Vᶜ := by
      ext p
      cases p with
      | inl i => simp [U, h1in i, h2in i]
      | inr j => simp [V]
    have hdisj : Disjoint (Sum.inl '' Uᶜ : Set (Fin s ⊕ ι)) (Sum.inr '' Vᶜ) :=
      Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        rcases hp₁ with ⟨i, _, rfl⟩
        rcases hp₂ with ⟨j, _, hj⟩
        cases hj
    rw [heq, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
  have hVsum := Set.ncard_add_ncard_compl V
  rw [Nat.card_eq_fintype_card] at hVsum
  have hle : Uᶜ.ncard ≤ V.ncard := by omega
  obtain ⟨V', hV'V, hV'card⟩ := Set.exists_subset_card_eq hle
  have hmatch : ∀ j ∈ V', ∃ v : α, P j x₁ = some v ∧ P j x₂ = some v := by
    intro j hj
    have heq_out : z₁ (Sum.inr j) = z₂ (Sum.inr j) := hV'V hj
    rw [h1out j, h2out j] at heq_out
    cases hP1 : P j x₁ with
    | none =>
      rw [hP1] at heq_out
      cases hP2 : P j x₂ with
      | none =>
        rw [hP2] at heq_out
        exact absurd (Prod.mk.inj (Sum.inr.inj heq_out)).2 hx12
      | some v₂ =>
        rw [hP2] at heq_out
        cases heq_out
    | some v₁ =>
      rw [hP1] at heq_out
      cases hP2 : P j x₂ with
      | none =>
        rw [hP2] at heq_out
        cases heq_out
      | some v₂ =>
        rw [hP2] at heq_out
        exact ⟨v₁, rfl, (Sum.inl.inj heq_out).symm ▸ rfl⟩
  exact hx12 (hP U V' (Set.toFinite V') hV'card.symm x₁ x₂ (fun _ hi ↦ hi) hmatch)

/-- If the image of `partialJointCode P` under an alphabet embedding `emb` is contained in
`jointGraph L`, then `L` extends `P` along `emb ∘ Sum.inl`. -/
theorem partialFamilyExtends_of_subset_jointGraph {ι : Type*} {s : ℕ}
    {α β : Type*} {P : ι → (Fin s → α) → Option α}
    (emb : α ⊕ (ι × (Fin s → α)) ↪ β) {L : ι → (Fin s → β) → β}
    (hsub : (fun z p ↦ emb (z p)) '' partialJointCode P ⊆ jointGraph L) :
    PartialFamilyExtends (emb ∘ Sum.inl) P L := by
  intro j₀ x v hP
  let z : Fin s ⊕ ι → α ⊕ (ι × (Fin s → α)) :=
    Sum.elim (Sum.inl ∘ x)
      (fun j ↦ match P j x with | some w => Sum.inl w | none => Sum.inr (j, x))
  have hz : z ∈ partialJointCode P :=
    ⟨x, ⟨j₀, by simp [hP]⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmem := hsub ⟨z, hz, rfl⟩
  have h1 := mem_jointGraph.mp hmem j₀
  simpa [z, hP, Function.comp_def] using h1.symm

end PartialOrthogonal

/-! ### Concrete witnesses over `ZMod 3` and `ZMod 5` -/

section Witnesses

/-- Positive (staggered-domain, non-total) and negative witnesses for
`IsPartialMutuallyOrthogonalHypercubes` on `Fin 2 → (Fin 3 → ZMod 3) → Option (ZMod 3)`. -/
theorem exists_isPartialMutuallyOrthogonalHypercubes_and_not_zmodThree :
    (∃ P : Fin 2 → (Fin 3 → ZMod 3) → Option (ZMod 3),
        P 0 0 = some 0 ∧ P 0 ![1, 1, 1] = some 1 ∧ P 1 ![1, 1, 1] = none ∧
          P 0 ![0, 0, 1] = none ∧ IsPartialMutuallyOrthogonalHypercubes P) ∧
      ∃ P : Fin 2 → (Fin 3 → ZMod 3) → Option (ZMod 3),
        ¬ IsPartialMutuallyOrthogonalHypercubes P := by
  let P₀ : (Fin 3 → ZMod 3) → Option (ZMod 3) :=
    fun x ↦ if x = 0 then some 0 else if x = ![1, 1, 1] then some 1 else none
  let P₁ : (Fin 3 → ZMod 3) → Option (ZMod 3) :=
    fun x ↦ if x = 0 then some 0 else none
  let P : Fin 2 → (Fin 3 → ZMod 3) → Option (ZMod 3) := ![P₀, P₁]
  have hpos : IsPartialMutuallyOrthogonalHypercubes P := by
    rintro U V - hUV x x' hxU hxV
    by_cases hV : V = ∅
    · subst hV
      have hUc : Uᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite Uᶜ)).mp (by simpa using hUV)
      ext i
      by_contra hne
      have hi : i ∈ Uᶜ := fun hiU ↦ hne (hxU i hiU)
      rw [hUc] at hi
      exact hi
    · obtain ⟨j, hj⟩ := Set.nonempty_iff_ne_empty.mpr hV
      obtain ⟨v, hv₁, hv₂⟩ := hxV j hj
      fin_cases j
      · change P₀ x = some v at hv₁
        change P₀ x' = some v at hv₂
        dsimp only [P₀] at hv₁ hv₂
        split_ifs at hv₁ with hx0 hx1 <;> split_ifs at hv₂ with hx'0 hx'1
        · exact hx0.trans hx'0.symm
        · exfalso
          have h01 : (0 : ZMod 3) = 1 :=
            (Option.some.inj hv₁).trans (Option.some.inj hv₂).symm
          revert h01; decide
        · exfalso
          have h10 : (1 : ZMod 3) = 0 :=
            (Option.some.inj hv₁).trans (Option.some.inj hv₂).symm
          revert h10; decide
        · exact hx1.trans hx'1.symm
      · change P₁ x = some v at hv₁
        change P₁ x' = some v at hv₂
        dsimp only [P₁] at hv₁ hv₂
        split_ifs at hv₁ with hx0; split_ifs at hv₂ with hx'0
        exact hx0.trans hx'0.symm
  refine ⟨⟨P, by decide, by decide, by decide, by decide, hpos⟩,
    ⟨fun _ _ ↦ some 0, fun hneg ↦ ?_⟩⟩
  let U : Set (Fin 3) := {0}
  let V : Set (Fin 2) := Set.univ
  have hUV : Uᶜ.ncard = V.ncard := by
    have hUc : Uᶜ = {1, 2} := by ext i; fin_cases i <;> simp [U]
    rw [hUc, Set.ncard_pair (by decide), Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have heq := hneg U V (Set.toFinite V) hUV 0 ![0, 1, 1]
    (fun i hi ↦ by have : i = 0 := hi; subst this; rfl)
    (fun _ _ ↦ ⟨0, rfl, rfl⟩)
  have h01 : (0 : ZMod 3) = 1 := congrFun heq 1
  revert h01
  decide

/-- Nontrivial staggered-domain witness on `ZMod 5` whose `partialJointCode` has minimum Hamming
distance at least `3`, paired with a sharpness witness showing that dropping
`IsPartialMutuallyOrthogonalHypercubes` permits distinct codewords at distance `< 3`. -/
theorem exists_partialJointCode_dist_ge_three_and_not_zmodFive :
    (∃ P : Fin 2 → (Fin 3 → ZMod 5) → Option (ZMod 5),
        (partialJointCode P).Nontrivial ∧ P 0 ![1, 1, 1] = some 3 ∧ P 1 ![1, 1, 1] = none ∧
          IsPartialMutuallyOrthogonalHypercubes P ∧
          ∀ z₁ ∈ partialJointCode P, ∀ z₂ ∈ partialJointCode P,
            z₁ ≠ z₂ → 3 ≤ hammingDist z₁ z₂) ∧
      ∃ P : Fin 2 → (Fin 3 → ZMod 5) → Option (ZMod 5),
        ¬ IsPartialMutuallyOrthogonalHypercubes P ∧
          ∃ z₁ ∈ partialJointCode P, ∃ z₂ ∈ partialJointCode P,
            z₁ ≠ z₂ ∧ hammingDist z₁ z₂ < 3 := by
  let x₁ : Fin 3 → ZMod 5 := ![1, 1, 1]
  let P₀ : (Fin 3 → ZMod 5) → Option (ZMod 5) :=
    fun x ↦ if x = 0 then some 0 else if x = x₁ then some 3 else none
  let P₁ : (Fin 3 → ZMod 5) → Option (ZMod 5) :=
    fun x ↦ if x = 0 then some 0 else none
  let P : Fin 2 → (Fin 3 → ZMod 5) → Option (ZMod 5) := ![P₀, P₁]
  have hpos : IsPartialMutuallyOrthogonalHypercubes P := by
    rintro U V - hUV x x' hxU hxV
    by_cases hV : V = ∅
    · subst hV
      have hUc : Uᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite Uᶜ)).mp (by simpa using hUV)
      ext i
      by_contra hne
      have hi : i ∈ Uᶜ := fun hiU ↦ hne (hxU i hiU)
      rw [hUc] at hi
      exact hi
    · obtain ⟨j, hj⟩ := Set.nonempty_iff_ne_empty.mpr hV
      obtain ⟨v, hv₁, hv₂⟩ := hxV j hj
      fin_cases j
      · change P₀ x = some v at hv₁
        change P₀ x' = some v at hv₂
        dsimp only [P₀] at hv₁ hv₂
        split_ifs at hv₁ with hx0 hx1 <;> split_ifs at hv₂ with hx'0 hx'1
        · exact hx0.trans hx'0.symm
        · exfalso
          have h03 : (0 : ZMod 5) = 3 :=
            (Option.some.inj hv₁).trans (Option.some.inj hv₂).symm
          revert h03; decide
        · exfalso
          have h30 : (3 : ZMod 5) = 0 :=
            (Option.some.inj hv₁).trans (Option.some.inj hv₂).symm
          revert h30; decide
        · exact hx1.trans hx'1.symm
      · change P₁ x = some v at hv₁
        change P₁ x' = some v at hv₂
        dsimp only [P₁] at hv₁ hv₂
        split_ifs at hv₁ with hx0; split_ifs at hv₂ with hx'0
        exact hx0.trans hx'0.symm
  have hnt : (partialJointCode P).Nontrivial := by
    let w₀ : Fin 3 ⊕ Fin 2 → ZMod 5 ⊕ (Fin 2 × (Fin 3 → ZMod 5)) :=
      Sum.elim (fun _ ↦ Sum.inl 0)
        (fun j ↦ match P j 0 with | some v => Sum.inl v | none => Sum.inr (j, 0))
    let w₁ : Fin 3 ⊕ Fin 2 → ZMod 5 ⊕ (Fin 2 × (Fin 3 → ZMod 5)) :=
      Sum.elim (fun i ↦ Sum.inl (x₁ i))
        (fun j ↦ match P j x₁ with | some v => Sum.inl v | none => Sum.inr (j, x₁))
    refine ⟨w₀, ⟨0, ⟨0, by decide⟩, fun _ ↦ rfl, fun j ↦ by dsimp [w₀]; cases P j 0 <;> rfl⟩,
      w₁, ⟨x₁, ⟨0, by decide⟩, fun _ ↦ rfl, fun j ↦ by dsimp [w₁]; cases P j x₁ <;> rfl⟩,
      fun heq ↦ ?_⟩
    have h0 := Sum.inl.inj (congrFun heq (Sum.inl 0))
    change (0 : ZMod 5) = 1 at h0
    revert h0; decide
  refine ⟨⟨P, hnt, by decide, by decide, hpos, hpos.dist_ge_partialJointCode⟩, ?_⟩
  let Q : Fin 2 → (Fin 3 → ZMod 5) → Option (ZMod 5) := fun _ _ ↦ some 0
  have hQneg : ¬ IsPartialMutuallyOrthogonalHypercubes Q := by
    intro hQ
    let U : Set (Fin 3) := {0}
    let V : Set (Fin 2) := Set.univ
    have hUV : Uᶜ.ncard = V.ncard := by
      have hUc : Uᶜ = {1, 2} := by ext i; fin_cases i <;> simp [U]
      rw [hUc, Set.ncard_pair (by decide), Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    have heq := hQ U V (Set.toFinite V) hUV 0 ![0, 1, 1]
      (fun i hi ↦ by have : i = 0 := hi; subst this; rfl)
      (fun _ _ ↦ ⟨0, rfl, rfl⟩)
    have h01 : (0 : ZMod 5) = 1 := congrFun heq 1
    revert h01
    decide
  let z₁ : Fin 3 ⊕ Fin 2 → ZMod 5 ⊕ (Fin 2 × (Fin 3 → ZMod 5)) :=
    Sum.elim (fun _ ↦ Sum.inl 0) (fun _ ↦ Sum.inl 0)
  let z₂ : Fin 3 ⊕ Fin 2 → ZMod 5 ⊕ (Fin 2 × (Fin 3 → ZMod 5)) :=
    Sum.elim (Sum.inl ∘ ![1, 0, 0]) (fun _ ↦ Sum.inl 0)
  have hz₁ : z₁ ∈ partialJointCode Q := ⟨0, ⟨0, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hz₂ : z₂ ∈ partialJointCode Q := ⟨![1, 0, 0], ⟨0, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hzne : z₁ ≠ z₂ := fun heq ↦ by
    have h0 := Sum.inl.inj (congrFun heq (Sum.inl 0))
    change (0 : ZMod 5) = 1 at h0
    revert h0; decide
  have hdist : hammingDist z₁ z₂ < 3 := by
    have hsub : (Finset.univ.filter fun p : Fin 3 ⊕ Fin 2 ↦ z₁ p ≠ z₂ p) ⊆ {Sum.inl 0} := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      cases p with
      | inl i =>
        fin_cases i
        · simp
        · exact False.elim (hp rfl)
        · exact False.elim (hp rfl)
      | inr _ => exact False.elim (hp rfl)
    have hle : hammingDist z₁ z₂ ≤ ({Sum.inl 0} : Finset (Fin 3 ⊕ Fin 2)).card :=
      Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  exact ⟨Q, hQneg, z₁, hz₁, z₂, hz₂, hzne, hdist⟩

end Witnesses

end LatinSquare
