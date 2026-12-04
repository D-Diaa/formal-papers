module

public import PaperLib.Combinatorics.SetFamily.Sunflower

import Mathlib.Data.Nat.Choose.Sum

/-!
# Pseudo-Sunflowers and Füredi's Bound

This module develops the theory of pseudo-sunflowers and Füredi's exponential upper bound on
uniform families avoiding pseudo-sunflowers, together with sharp lower bounds and concrete
separation witnesses:

1. **Pseudo-sunflowers and basic API**: for a center `C : Finset α`, a finite family
   `𝒮 : Finset (Finset α)` is a *pseudo-sunflower with center `C`*
   (`Finset.IsPseudoSunflowerWithCenter`) if some `P₁ ∈ 𝒮` strictly contains `C` (`C ⊂ P₁`) and
   the truncated sets `P \ C` for `P ∈ 𝒮` are pairwise disjoint; `Finset.IsPseudoSunflower`
   asserts the existence of such a center, and `Finset.HasPseudoSunflower s ℋ` asserts the
   existence of an `s`-element subfamily `𝒮 ⊆ ℋ` that is a pseudo-sunflower. We establish empty
   and singleton characterizations, strict nonemptiness witnesses, downward monotonicity in the
   family and in the cardinality `1 ≤ s' ≤ s`, disjoint union and fresh element insertion lifting,
   and bridges from ordinary sunflowers (`PaperLib.Sunflower.IsSunflowerWithCore` and
   `PaperLib.Sunflower.IsSunflower`).
2. **Füredi's pseudo-sunflower theorem**: for any `1 ≤ s` and any `ℓ`-uniform finite set family
   `ℋ : Finset (Finset α)` containing no `(s + 1)`-pseudo-sunflower, `#ℋ ≤ s ^ ℓ`
   (`Finset.card_le_pow_of_not_hasPseudoSunflower`).
3. **Sharpness and concrete witnesses**: for `1 ≤ ℓ`, the complete `ℓ`-partite transversal
   family `PaperLib.Finset.partiteTransversalFamily ℓ s` of cardinality `s ^ ℓ` contains no
   `(s + 1)`-pseudo-sunflower (`Finset.not_hasPseudoSunflower_partiteTransversalFamily`),
   witnessing exact equality in Füredi's bound for all `1 ≤ ℓ` and `1 ≤ s`
   (`Finset.exists_sized_card_eq_pow_not_hasPseudoSunflower`). We also provide concrete
   positive, negative, and sunflower-separation witnesses on `Fin 4`
   (`Finset.exists_pseudoSunflower_and_not_fin_four`,
   `Finset.exists_isPseudoSunflower_not_isSunflower_fin_four`).

## Main declarations

- `Finset.IsPseudoSunflowerWithCenter`, `Finset.isPseudoSunflowerWithCenter_def`,
  `Finset.isPseudoSunflowerWithCenter_iff`, `Finset.IsPseudoSunflower`,
  `Finset.isPseudoSunflower_def`, `Finset.isPseudoSunflower_iff`, `Finset.HasPseudoSunflower`,
  `Finset.hasPseudoSunflower_def`, `Finset.hasPseudoSunflower_iff`: pseudo-sunflower predicates and
  characterizations.
- `Finset.not_isPseudoSunflowerWithCenter_empty`, `Finset.not_isPseudoSunflower_empty`,
  `Finset.not_hasPseudoSunflower_empty`, `Finset.not_hasPseudoSunflower_zero`,
  `Finset.isPseudoSunflowerWithCenter_singleton`, `Finset.isPseudoSunflower_singleton`,
  `Finset.hasPseudoSunflower_singleton_iff`, `Finset.hasPseudoSunflower_one_iff`,
  `Finset.IsPseudoSunflowerWithCenter.exists_ne_sdiff_nonempty`,
  `Finset.IsPseudoSunflowerWithCenter.nonempty`, `Finset.IsPseudoSunflower.nonempty`:
  empty, singleton, and nonemptiness API.
- `Finset.HasPseudoSunflower.mono`, `Finset.HasPseudoSunflower.mono_le`,
  `Finset.IsPseudoSunflowerWithCenter.image_union_disjoint`,
  `Finset.IsPseudoSunflower.image_union_disjoint`,
  `Finset.HasPseudoSunflower.image_union_disjoint`,
  `Finset.IsPseudoSunflowerWithCenter.image_insert`, `Finset.IsPseudoSunflower.image_insert`,
  `Finset.HasPseudoSunflower.image_insert`,
  `PaperLib.Sunflower.IsSunflowerWithCore.isPseudoSunflowerWithCenter`,
  `PaperLib.Sunflower.IsSunflowerWithCore.isPseudoSunflowerWithCenter_of_one_lt_card`,
  `PaperLib.Sunflower.IsSunflower.isPseudoSunflower_of_one_lt_card`,
  `Set.IsSunflowerWithCore.isPseudoSunflowerWithCenter`,
  `Set.IsSunflowerWithCore.isPseudoSunflowerWithCenter_of_one_lt_card`,
  `Set.IsSunflower.isPseudoSunflower_of_one_lt_card`: monotonicity, union/insertion lifting, and
  sunflower bridges.
- `Finset.card_le_pow_of_not_hasPseudoSunflower`: Füredi's pseudo-sunflower upper bound.
- `Finset.not_hasPseudoSunflower_partiteTransversalFamily`,
  `Finset.exists_sized_card_eq_pow_not_hasPseudoSunflower`,
  `Finset.exists_pseudoSunflower_and_not_fin_four`,
  `Finset.exists_isPseudoSunflower_not_isSunflower_fin_four`: partite transversal sharpness and
  concrete witnesses on `Fin 4`.
-/

public section

namespace Finset

/-! ### 1. Pseudo-sunflowers and basic API -/

section PseudoSunflower

variable {α : Type*} [DecidableEq α]

/-- A finite set family `𝒮` is a *pseudo-sunflower with center `C`* if some member `P₁ ∈ 𝒮`
strictly contains `C` and the truncated sets `P \ C` for `P ∈ 𝒮` are pairwise disjoint. -/
@[expose]
def IsPseudoSunflowerWithCenter (𝒮 : Finset (Finset α)) (C : Finset α) : Prop :=
  ∃ P₁ ∈ 𝒮, C ⊂ P₁ ∧ (𝒮 : Set (Finset α)).PairwiseDisjoint (· \ C)

/-- Definitional unfolding of `Finset.IsPseudoSunflowerWithCenter`. -/
theorem isPseudoSunflowerWithCenter_def (𝒮 : Finset (Finset α)) (C : Finset α) :
    𝒮.IsPseudoSunflowerWithCenter C =
      (∃ P₁ ∈ 𝒮, C ⊂ P₁ ∧ (𝒮 : Set (Finset α)).PairwiseDisjoint (· \ C)) :=
  rfl

/-- Elementwise characterization of `Finset.IsPseudoSunflowerWithCenter`. -/
theorem isPseudoSunflowerWithCenter_iff {𝒮 : Finset (Finset α)} {C : Finset α} :
    𝒮.IsPseudoSunflowerWithCenter C ↔
      ∃ P₁ ∈ 𝒮, C ⊂ P₁ ∧ (𝒮 : Set (Finset α)).PairwiseDisjoint (· \ C) :=
  Iff.rfl

/-- A finite set family `𝒮` is a *pseudo-sunflower* if there exists `C : Finset α` such that
`𝒮` is a pseudo-sunflower with center `C`. -/
@[expose]
def IsPseudoSunflower (𝒮 : Finset (Finset α)) : Prop :=
  ∃ C : Finset α, 𝒮.IsPseudoSunflowerWithCenter C

/-- Definitional unfolding of `Finset.IsPseudoSunflower`. -/
theorem isPseudoSunflower_def (𝒮 : Finset (Finset α)) :
    𝒮.IsPseudoSunflower = (∃ C : Finset α, 𝒮.IsPseudoSunflowerWithCenter C) :=
  rfl

/-- Existence characterization of `Finset.IsPseudoSunflower`. -/
theorem isPseudoSunflower_iff {𝒮 : Finset (Finset α)} :
    𝒮.IsPseudoSunflower ↔ ∃ C : Finset α, 𝒮.IsPseudoSunflowerWithCenter C :=
  Iff.rfl

/-- A finite set family `ℋ` *has an `s`-pseudo-sunflower* if it admits a subfamily `𝒮 ⊆ ℋ` of
cardinality `s` that is a pseudo-sunflower. -/
@[expose]
def HasPseudoSunflower (s : ℕ) (ℋ : Finset (Finset α)) : Prop :=
  ∃ 𝒮 ⊆ ℋ, #𝒮 = s ∧ 𝒮.IsPseudoSunflower

/-- Definitional unfolding of `Finset.HasPseudoSunflower`. -/
theorem hasPseudoSunflower_def (s : ℕ) (ℋ : Finset (Finset α)) :
    ℋ.HasPseudoSunflower s = (∃ 𝒮 ⊆ ℋ, #𝒮 = s ∧ 𝒮.IsPseudoSunflower) :=
  rfl

/-- Subfamily characterization of `Finset.HasPseudoSunflower`. -/
theorem hasPseudoSunflower_iff {s : ℕ} {ℋ : Finset (Finset α)} :
    ℋ.HasPseudoSunflower s ↔ ∃ 𝒮 ⊆ ℋ, #𝒮 = s ∧ 𝒮.IsPseudoSunflower :=
  Iff.rfl

/-- The empty family is never a pseudo-sunflower with center `C`. -/
@[simp]
theorem not_isPseudoSunflowerWithCenter_empty (C : Finset α) :
    ¬ (∅ : Finset (Finset α)).IsPseudoSunflowerWithCenter C := by
  rintro ⟨P₁, hP₁, -⟩
  exact notMem_empty P₁ hP₁

/-- The empty family is not a pseudo-sunflower. -/
@[simp]
theorem not_isPseudoSunflower_empty : ¬ (∅ : Finset (Finset α)).IsPseudoSunflower := by
  rintro ⟨C, hC⟩
  exact not_isPseudoSunflowerWithCenter_empty C hC

/-- The empty family contains no `s`-pseudo-sunflower for any `s : ℕ`. -/
@[simp]
theorem not_hasPseudoSunflower_empty (s : ℕ) :
    ¬ (∅ : Finset (Finset α)).HasPseudoSunflower s := by
  rintro ⟨𝒮, h𝒮, -, hps⟩
  rw [subset_empty.mp h𝒮] at hps
  exact not_isPseudoSunflower_empty hps

/-- No family has a `0`-pseudo-sunflower, because a pseudo-sunflower contains a witness `P₁` with
`C ⊂ P₁` and is therefore nonempty. -/
@[simp]
theorem not_hasPseudoSunflower_zero (ℋ : Finset (Finset α)) : ¬ ℋ.HasPseudoSunflower 0 := by
  rintro ⟨𝒮, -, hcard, h𝒮⟩
  rw [card_eq_zero.mp hcard] at h𝒮
  exact not_isPseudoSunflower_empty h𝒮

/-- A singleton `{P}` is a pseudo-sunflower with center `C` if and only if `C ⊂ P`. -/
@[simp]
theorem isPseudoSunflowerWithCenter_singleton {P C : Finset α} :
    ({P} : Finset (Finset α)).IsPseudoSunflowerWithCenter C ↔ C ⊂ P := by
  rw [isPseudoSunflowerWithCenter_iff]
  simp

/-- A singleton `{P}` is a pseudo-sunflower if and only if `P` is nonempty. -/
@[simp]
theorem isPseudoSunflower_singleton {P : Finset α} :
    ({P} : Finset (Finset α)).IsPseudoSunflower ↔ P.Nonempty := by
  refine ⟨?_, fun hP ↦ ⟨∅, isPseudoSunflowerWithCenter_singleton.mpr (empty_ssubset.mpr hP)⟩⟩
  rintro ⟨C, hC⟩
  have hCP : C ⊂ P := isPseudoSunflowerWithCenter_singleton.mp hC
  exact nonempty_iff_ne_empty.mpr fun hP ↦ not_ssubset_empty C (hP ▸ hCP)

/-- A singleton family `{P}` has an `s`-pseudo-sunflower if and only if `s = 1` and `P` is
nonempty. -/
@[simp]
theorem hasPseudoSunflower_singleton_iff {s : ℕ} {P : Finset α} :
    ({P} : Finset (Finset α)).HasPseudoSunflower s ↔ s = 1 ∧ P.Nonempty := by
  refine ⟨?_, ?_⟩
  · rintro ⟨𝒮, h𝒮sub, rfl, h𝒮⟩
    rcases subset_singleton_iff.mp h𝒮sub with h0 | rfl
    · exact absurd (h0 ▸ h𝒮) not_isPseudoSunflower_empty
    · exact ⟨card_singleton P, isPseudoSunflower_singleton.mp h𝒮⟩
  · rintro ⟨rfl, hP⟩
    exact ⟨{P}, Subset.rfl, card_singleton P, isPseudoSunflower_singleton.mpr hP⟩

/-- A family `ℋ` has a `1`-pseudo-sunflower if and only if `ℋ` contains a nonempty member. -/
@[simp]
theorem hasPseudoSunflower_one_iff {ℋ : Finset (Finset α)} :
    ℋ.HasPseudoSunflower 1 ↔ ∃ P ∈ ℋ, P.Nonempty := by
  refine ⟨?_, ?_⟩
  · rintro ⟨𝒮, h𝒮ℋ, hcard, h𝒮⟩
    obtain ⟨P, rfl⟩ := card_eq_one.mp hcard
    exact ⟨P, h𝒮ℋ (mem_singleton_self P), isPseudoSunflower_singleton.mp h𝒮⟩
  · rintro ⟨P, hPℋ, hPne⟩
    exact ⟨{P}, singleton_subset_iff.mpr hPℋ, card_singleton P,
      isPseudoSunflower_singleton.mpr hPne⟩

/-- Any pseudo-sunflower with center `C` contains a member `P₁ ∈ 𝒮` distinct from `C` such that
`P₁ \ C` is nonempty. -/
theorem IsPseudoSunflowerWithCenter.exists_ne_sdiff_nonempty {𝒮 : Finset (Finset α)}
    {C : Finset α} (h : 𝒮.IsPseudoSunflowerWithCenter C) :
    ∃ P₁ ∈ 𝒮, P₁ ≠ C ∧ (P₁ \ C).Nonempty := by
  obtain ⟨P₁, hP₁, hCP₁, -⟩ := h
  exact ⟨P₁, hP₁, hCP₁.ne.symm, sdiff_nonempty.mpr hCP₁.not_subset⟩

/-- Every pseudo-sunflower with center `C` is nonempty. -/
theorem IsPseudoSunflowerWithCenter.nonempty {𝒮 : Finset (Finset α)} {C : Finset α}
    (h : 𝒮.IsPseudoSunflowerWithCenter C) : 𝒮.Nonempty := by
  obtain ⟨P₁, hP₁, -⟩ := h
  exact ⟨P₁, hP₁⟩

/-- Every pseudo-sunflower is nonempty. -/
theorem IsPseudoSunflower.nonempty {𝒮 : Finset (Finset α)} (h : 𝒮.IsPseudoSunflower) :
    𝒮.Nonempty := by
  obtain ⟨_, hC⟩ := h
  exact hC.nonempty

/-- Having an `s`-pseudo-sunflower is upward monotone under family inclusion. -/
@[gcongr]
theorem HasPseudoSunflower.mono {s : ℕ} {ℋ₁ ℋ₂ : Finset (Finset α)} (hsub : ℋ₁ ⊆ ℋ₂)
    (h : ℋ₁.HasPseudoSunflower s) : ℋ₂.HasPseudoSunflower s :=
  let ⟨𝒮, h𝒮ℋ₁, hcard, h𝒮⟩ := h
  ⟨𝒮, h𝒮ℋ₁.trans hsub, hcard, h𝒮⟩

/-- If `ℋ` has an `s`-pseudo-sunflower and `1 ≤ s' ≤ s`, then `ℋ` also has an
`s'`-pseudo-sunflower (obtained by retaining the strict-containment witness `P₁` in the chosen
`s'`-subset). -/
theorem HasPseudoSunflower.mono_le {s s' : ℕ} {ℋ : Finset (Finset α)} (hs' : 1 ≤ s')
    (hle : s' ≤ s) (h : ℋ.HasPseudoSunflower s) : ℋ.HasPseudoSunflower s' := by
  obtain ⟨𝒮, h𝒮ℋ, h𝒮card, C, P₁, hP₁, hCP₁, hdisj⟩ := h
  have her : s' - 1 ≤ #(𝒮.erase P₁) := by
    rw [card_erase_of_mem hP₁, h𝒮card]
    omega
  obtain ⟨𝒯, h𝒯sub, h𝒯card⟩ := exists_subset_card_eq her
  have hP₁𝒯 : P₁ ∉ 𝒯 := fun hmem ↦ notMem_erase P₁ 𝒮 (h𝒯sub hmem)
  have hsub𝒮 : insert P₁ 𝒯 ⊆ 𝒮 := insert_subset_iff.mpr ⟨hP₁, h𝒯sub.trans (erase_subset P₁ 𝒮)⟩
  refine ⟨insert P₁ 𝒯, hsub𝒮.trans h𝒮ℋ, ?_, C, P₁, mem_insert_self P₁ 𝒯, hCP₁, ?_⟩
  · rw [card_insert_of_notMem hP₁𝒯, h𝒯card]
    exact Nat.sub_add_cancel hs'
  · exact hdisj.subset (coe_subset.mpr hsub𝒮)

/-- Taking the union with a fixed set `W` disjoint from every member of `𝒮` maps a
pseudo-sunflower with center `C` to a pseudo-sunflower with center `C ∪ W`. -/
theorem IsPseudoSunflowerWithCenter.image_union_disjoint {𝒮 : Finset (Finset α)} {C W : Finset α}
    (h𝒮 : 𝒮.IsPseudoSunflowerWithCenter C) (hW : ∀ A ∈ 𝒮, Disjoint A W) :
    (𝒮.image (· ∪ W)).IsPseudoSunflowerWithCenter (C ∪ W) := by
  obtain ⟨P₁, hP₁, hCP₁, hdisj⟩ := h𝒮
  refine ⟨P₁ ∪ W, mem_image_of_mem _ hP₁, ?_, ?_⟩
  · refine ssubset_iff_subset_ne.mpr ⟨union_subset_union_left hCP₁.subset, fun hEq ↦ ?_⟩
    have hCW : Disjoint C W := (hW P₁ hP₁).mono_left hCP₁.subset
    have hP₁W : Disjoint P₁ W := hW P₁ hP₁
    have hsdiff : C = P₁ := by
      calc C = (C ∪ W) \ W := (union_sdiff_cancel_right hCW).symm
        _ = (P₁ ∪ W) \ W := by rw [hEq]
        _ = P₁ := union_sdiff_cancel_right hP₁W
    exact hCP₁.ne hsdiff
  · rw [coe_image]
    have hsub : ∀ X : Finset α, (X ∪ W) \ (C ∪ W) ⊆ X \ C := fun X x hx ↦ by
      simp only [mem_sdiff, mem_union, not_or] at hx ⊢
      exact ⟨hx.1.resolve_right hx.2.2, hx.2.1⟩
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    have hAB : A ≠ B := fun h ↦ hne (congrArg (· ∪ W) h)
    exact (hdisj hA hB hAB).mono (hsub A) (hsub B)

/-- Taking the union with a fixed set `W` disjoint from every member of `𝒮` preserves
`Finset.IsPseudoSunflower`. -/
theorem IsPseudoSunflower.image_union_disjoint {W : Finset α} {𝒮 : Finset (Finset α)}
    (h𝒮 : 𝒮.IsPseudoSunflower) (hW : ∀ A ∈ 𝒮, Disjoint A W) :
    (𝒮.image (· ∪ W)).IsPseudoSunflower :=
  let ⟨C, hC⟩ := h𝒮
  ⟨C ∪ W, hC.image_union_disjoint hW⟩

/-- Taking the union with a fixed set `W` disjoint from every member of `ℋ` preserves the existence
of an `s`-pseudo-sunflower. -/
theorem HasPseudoSunflower.image_union_disjoint {s : ℕ} {W : Finset α} {ℋ : Finset (Finset α)}
    (hℋ : ℋ.HasPseudoSunflower s) (hW : ∀ A ∈ ℋ, Disjoint A W) :
    (ℋ.image (· ∪ W)).HasPseudoSunflower s := by
  obtain ⟨𝒮, h𝒮ℋ, h𝒮card, h𝒮⟩ := hℋ
  refine ⟨𝒮.image (· ∪ W), image_subset_image h𝒮ℋ, ?_,
    h𝒮.image_union_disjoint fun A hA ↦ hW A (h𝒮ℋ hA)⟩
  rw [card_image_of_injOn ?_, h𝒮card]
  intro A hA B hB hAB
  dsimp only at hAB
  calc A = (A ∪ W) \ W := (union_sdiff_cancel_right (hW A (h𝒮ℋ hA))).symm
    _ = (B ∪ W) \ W := by rw [hAB]
    _ = B := union_sdiff_cancel_right (hW B (h𝒮ℋ hB))

/-- Inserting a fresh element `x` not lying in any member of `𝒮` maps a pseudo-sunflower with
center `C` to a pseudo-sunflower with center `insert x C`. -/
theorem IsPseudoSunflowerWithCenter.image_insert {𝒮 : Finset (Finset α)} {C : Finset α} {x : α}
    (h𝒮 : 𝒮.IsPseudoSunflowerWithCenter C) (hx : ∀ A ∈ 𝒮, x ∉ A) :
    (𝒮.image (insert x)).IsPseudoSunflowerWithCenter (insert x C) := by
  have hfun : (insert x : Finset α → Finset α) = (· ∪ {x}) :=
    funext fun A ↦ by rw [insert_eq, union_comm]
  rw [hfun]
  dsimp only
  exact h𝒮.image_union_disjoint fun A hA ↦ disjoint_singleton_right.mpr (hx A hA)

/-- Inserting a fresh element `x` not lying in any member of `𝒮` preserves
`Finset.IsPseudoSunflower`. -/
theorem IsPseudoSunflower.image_insert {x : α} {𝒮 : Finset (Finset α)}
    (h𝒮 : 𝒮.IsPseudoSunflower) (hx : ∀ A ∈ 𝒮, x ∉ A) :
    (𝒮.image (insert x)).IsPseudoSunflower :=
  let ⟨C, hC⟩ := h𝒮
  ⟨insert x C, hC.image_insert hx⟩

/-- Inserting a fresh element `x` not lying in any member of `ℋ` preserves the existence of an
`s`-pseudo-sunflower. -/
theorem HasPseudoSunflower.image_insert {s : ℕ} {x : α} {ℋ : Finset (Finset α)}
    (hℋ : ℋ.HasPseudoSunflower s) (hx : ∀ A ∈ ℋ, x ∉ A) :
    (ℋ.image (insert x)).HasPseudoSunflower s := by
  have hfun : (insert x : Finset α → Finset α) = (· ∪ {x}) :=
    funext fun A ↦ by rw [insert_eq, union_comm]
  rw [hfun]
  exact hℋ.image_union_disjoint fun A hA ↦ disjoint_singleton_right.mpr (hx A hA)

end PseudoSunflower

end Finset

section SunflowerBridge

variable {α : Type*} [DecidableEq α]

/-- Every sunflower `𝒮` with core `C` containing a member `P₁ ∈ 𝒮` strictly containing `C` is a
pseudo-sunflower with center `C`. -/
theorem Set.IsSunflowerWithCore.isPseudoSunflowerWithCenter {C : Finset α}
    {𝒮 : Finset (Finset α)} (h𝒮 : PaperLib.Sunflower.IsSunflowerWithCore C (𝒮 : Set (Finset α)))
    {P₁ : Finset α} (hP₁ : P₁ ∈ 𝒮) (hCP₁ : C ⊂ P₁) :
    𝒮.IsPseudoSunflowerWithCenter C := by
  refine ⟨P₁, hP₁, hCP₁, fun A hA B hB hAB ↦ ?_⟩
  change Disjoint (A \ C) (B \ C)
  rw [Finset.disjoint_left]
  intro x hxA hxB
  rw [Finset.mem_sdiff] at hxA hxB
  have hcap : A ∩ B = C := PaperLib.Sunflower.isSunflowerWithCore_iff.mp h𝒮 hA hB hAB
  exact hxA.2 (hcap ▸ Finset.mem_inter.mpr ⟨hxA.1, hxB.1⟩)

/-- Every sunflower `𝒮` with core `C` of cardinality at least `2` (`1 < #𝒮`) is a pseudo-sunflower
with center `C`. -/
theorem Set.IsSunflowerWithCore.isPseudoSunflowerWithCenter_of_one_lt_card {C : Finset α}
    {𝒮 : Finset (Finset α)} (h𝒮 : PaperLib.Sunflower.IsSunflowerWithCore C (𝒮 : Set (Finset α)))
    (hcard : 1 < 𝒮.card) : 𝒮.IsPseudoSunflowerWithCenter C := by
  obtain ⟨P₁, P₂, hP₁, hP₂, hP₁₂⟩ := Finset.one_lt_card_iff.mp hcard
  have hcap : P₁ ∩ P₂ = C := PaperLib.Sunflower.isSunflowerWithCore_iff.mp h𝒮 hP₁ hP₂ hP₁₂
  have hC₁ : C ⊆ P₁ := hcap ▸ Finset.inter_subset_left
  have hC₂ : C ⊆ P₂ := hcap ▸ Finset.inter_subset_right
  by_cases hEq : C = P₁
  · have hne : C ≠ P₂ := fun h ↦ hP₁₂ (hEq.symm.trans h)
    exact Set.IsSunflowerWithCore.isPseudoSunflowerWithCenter h𝒮 hP₂
      (Finset.ssubset_iff_subset_ne.mpr ⟨hC₂, hne⟩)
  · exact Set.IsSunflowerWithCore.isPseudoSunflowerWithCenter h𝒮 hP₁
      (Finset.ssubset_iff_subset_ne.mpr ⟨hC₁, hEq⟩)

/-- Every sunflower `𝒮` of cardinality at least `2` (`1 < #𝒮`) is a pseudo-sunflower. -/
theorem Set.IsSunflower.isPseudoSunflower_of_one_lt_card {𝒮 : Finset (Finset α)}
    (h𝒮 : PaperLib.Sunflower.IsSunflower (𝒮 : Set (Finset α))) (hcard : 1 < 𝒮.card) :
    𝒮.IsPseudoSunflower := by
  rw [PaperLib.Sunflower.isSunflower_def] at h𝒮
  obtain ⟨C, hC⟩ := h𝒮
  exact ⟨C, Set.IsSunflowerWithCore.isPseudoSunflowerWithCenter_of_one_lt_card hC hcard⟩

end SunflowerBridge

namespace Finset

/-! ### 2. Füredi's pseudo-sunflower theorem -/

section FurediBound

variable {α : Type*} [DecidableEq α]

/-- Base case `s = 1` of Füredi's pseudo-sunflower theorem: any `ℓ`-uniform family avoiding
`2`-pseudo-sunflowers has cardinality at most `1`. -/
private lemma card_le_one_of_sized_not_hasPseudoSunflower_two {ℓ : ℕ} {ℋ : Finset (Finset α)}
    (hsz : (ℋ : Set (Finset α)).Sized ℓ) (hno : ¬ ℋ.HasPseudoSunflower 2) : #ℋ ≤ 1 := by
  by_contra! hlt
  obtain ⟨P₁, P₂, hP₁, hP₂, hne⟩ := one_lt_card_iff.mp hlt
  have hsub : {P₁, P₂} ⊆ ℋ := insert_subset_iff.mpr ⟨hP₁, singleton_subset_iff.mpr hP₂⟩
  have hcard : #({P₁, P₂} : Finset (Finset α)) = 2 := card_pair hne
  have hnot_sub : ¬ P₁ ⊆ P₂ := fun hsub₁₂ ↦
    hne (eq_of_subset_of_card_le hsub₁₂ (by rw [hsz hP₁, hsz hP₂]))
  have hssub : P₁ ∩ P₂ ⊂ P₁ :=
    ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun hEq ↦ hnot_sub (hEq ▸ inter_subset_right)⟩
  have hsun : ({P₁, P₂} : Finset (Finset α)).IsPseudoSunflowerWithCenter (P₁ ∩ P₂) := by
    refine ⟨P₁, mem_insert_self P₁ {P₂}, hssub, ?_⟩
    rw [coe_insert, coe_singleton, Set.pairwiseDisjoint_insert]
    refine ⟨Set.pairwiseDisjoint_singleton P₂ _, fun Q hQ hP₁Q ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hQ]
    rw [disjoint_left]
    intro x hx₁ hx₂
    rw [mem_sdiff] at hx₁ hx₂
    exact hx₁.2 (mem_inter.mpr ⟨hx₁.1, hx₂.1⟩)
  exact hno ⟨{P₁, P₂}, hsub, hcard, ⟨P₁ ∩ P₂, hsun⟩⟩

/-- Lifting an `(s + 1)`-pseudo-sunflower from the truncated `C`-fiber image `ℱ_C` together with
`F₀` to an `(s + 2)`-pseudo-sunflower in `ℋ`. -/
private lemma hasPseudoSunflower_of_fiber_image {s : ℕ} {ℋ : Finset (Finset α)}
    {F₀ C : Finset α} (hF₀ : F₀ ∈ ℋ) (hCF₀ : C ⊂ F₀)
    (hsub : (((ℋ.filter (· ∩ F₀ = C)).image (· \ C))).HasPseudoSunflower (s + 1)) :
    ℋ.HasPseudoSunflower (s + 2) := by
  let ℋC : Finset (Finset α) := {H ∈ ℋ | H ∩ F₀ = C}
  let ℱC : Finset (Finset α) := ℋC.image (· \ C)
  obtain ⟨𝒮', h𝒮'ℱ, h𝒮'card, C', P₁', hP₁', hC'P₁', hdisj'⟩ := hsub
  have hdisjC : ∀ Q ∈ 𝒮', Disjoint Q C := by
    intro Q hQ
    obtain ⟨H, -, rfl⟩ := mem_image.mp (h𝒮'ℱ hQ)
    exact disjoint_sdiff_self_left
  let 𝒮₀ : Finset (Finset α) := 𝒮'.image (· ∪ C)
  have h𝒮₀_ℋC : 𝒮₀ ⊆ ℋC := by
    intro A hA
    obtain ⟨Q, hQ𝒮', rfl⟩ := mem_image.mp hA
    obtain ⟨H, hHℋC, rfl⟩ := mem_image.mp (h𝒮'ℱ hQ𝒮')
    have hCH : C ⊆ H := (mem_filter.mp hHℋC).2 ▸ inter_subset_left
    rwa [sdiff_union_of_subset hCH]
  have hF₀_notMem : F₀ ∉ 𝒮₀ := fun hmem ↦ by
    have hF₀C : F₀ ∩ F₀ = C := (mem_filter.mp (h𝒮₀_ℋC hmem)).2
    rw [inter_self] at hF₀C
    exact hCF₀.ne hF₀C.symm
  have h𝒮₀_card : #𝒮₀ = s + 1 := by
    rw [card_image_of_injOn ?_, h𝒮'card]
    intro Q₁ hQ₁ Q₂ hQ₂ hEq
    dsimp only at hEq
    calc Q₁ = (Q₁ ∪ C) \ C := (union_sdiff_cancel_right (hdisjC Q₁ hQ₁)).symm
      _ = (Q₂ ∪ C) \ C := by rw [hEq]
      _ = Q₂ := union_sdiff_cancel_right (hdisjC Q₂ hQ₂)
  have h𝒮₀_ps : 𝒮₀.IsPseudoSunflowerWithCenter (C' ∪ C) :=
    IsPseudoSunflowerWithCenter.image_union_disjoint ⟨P₁', hP₁', hC'P₁', hdisj'⟩ hdisjC
  obtain ⟨P₁, hP₁𝒮₀, hP₁ssub, h𝒮₀_disj⟩ := h𝒮₀_ps
  refine ⟨insert F₀ 𝒮₀, insert_subset_iff.mpr ⟨hF₀, h𝒮₀_ℋC.trans (filter_subset _ ℋ)⟩, ?_,
    C' ∪ C, P₁, mem_insert_of_mem hP₁𝒮₀, hP₁ssub, ?_⟩
  · rw [card_insert_of_notMem hF₀_notMem, h𝒮₀_card]
  · rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (mem_coe.not.mpr hF₀_notMem)]
    refine ⟨h𝒮₀_disj, fun A hA ↦ ?_⟩
    have hAF₀ : A ∩ F₀ = C := (mem_filter.mp (h𝒮₀_ℋC hA)).2
    have hdisj_FC : Disjoint (F₀ \ C) (A \ C) := by
      rw [disjoint_left]
      intro x hxF hxA
      rw [mem_sdiff] at hxF hxA
      have hxC : x ∈ C := hAF₀ ▸ mem_inter.mpr ⟨hxA.1, hxF.1⟩
      exact hxF.2 hxC
    exact hdisj_FC.mono (sdiff_subset_sdiff Subset.rfl subset_union_right)
      (sdiff_subset_sdiff Subset.rfl subset_union_right)

/-- Fiber bound for the inductive step of Füredi's pseudo-sunflower theorem. -/
private lemma card_filter_inter_le_of_not_hasPseudoSunflower {s ℓ : ℕ}
    (ih : ∀ {ℓ' : ℕ} {ℋ' : Finset (Finset α)}, (ℋ' : Set (Finset α)).Sized ℓ' →
      ¬ ℋ'.HasPseudoSunflower (s + 1) → #ℋ' ≤ s ^ ℓ')
    {ℋ : Finset (Finset α)} (hsz : (ℋ : Set (Finset α)).Sized ℓ)
    (hno : ¬ ℋ.HasPseudoSunflower (s + 2)) {F₀ : Finset α} (hF₀ : F₀ ∈ ℋ)
    {C : Finset α} (hC : C ∈ F₀.powerset) :
    #{H ∈ ℋ | H ∩ F₀ = C} ≤ s ^ (ℓ - #C) := by
  by_cases hCF₀ : C = F₀
  · rw [hCF₀]
    have hsub : {H ∈ ℋ | H ∩ F₀ = F₀} ⊆ {F₀} := fun H hH ↦ by
      rw [mem_filter] at hH
      have hFH : F₀ ⊆ H := hH.2 ▸ inter_subset_left
      exact mem_singleton.mpr (eq_of_subset_of_card_le hFH (by rw [hsz hF₀, hsz hH.1])).symm
    calc #{H ∈ ℋ | H ∩ F₀ = F₀} ≤ #({F₀} : Finset (Finset α)) := card_le_card hsub
      _ = 1 := card_singleton F₀
      _ = s ^ (ℓ - #F₀) := by rw [hsz hF₀, Nat.sub_self, pow_zero]
  · have hssub : C ⊂ F₀ := ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hC, hCF₀⟩
    let ℋC : Finset (Finset α) := {H ∈ ℋ | H ∩ F₀ = C}
    let ℱC : Finset (Finset α) := ℋC.image (· \ C)
    have hinj : Set.InjOn (· \ C) (ℋC : Set (Finset α)) := fun H₁ hH₁ H₂ hH₂ hEq ↦ by
      dsimp only at hEq
      have hC₁ : C ⊆ H₁ := (mem_filter.mp hH₁).2 ▸ inter_subset_left
      have hC₂ : C ⊆ H₂ := (mem_filter.mp hH₂).2 ▸ inter_subset_left
      calc H₁ = (H₁ \ C) ∪ C := (sdiff_union_of_subset hC₁).symm
        _ = (H₂ \ C) ∪ C := by rw [hEq]
        _ = H₂ := sdiff_union_of_subset hC₂
    have hℱC_sz : (ℱC : Set (Finset α)).Sized (ℓ - #C) := by
      rintro Q hQ
      obtain ⟨H, hH, rfl⟩ := mem_image.mp (mem_coe.mp hQ)
      obtain ⟨hHℋ, hHF₀⟩ := mem_filter.mp hH
      have hCH : C ⊆ H := hHF₀ ▸ inter_subset_left
      rw [card_sdiff_of_subset hCH, hsz hHℋ]
    have hℱC_no : ¬ ℱC.HasPseudoSunflower (s + 1) := fun hps ↦
      hno (hasPseudoSunflower_of_fiber_image hF₀ hssub hps)
    calc #ℋC = #ℱC := (card_image_of_injOn hinj).symm
      _ ≤ s ^ (ℓ - #C) := ih hℱC_sz hℱC_no

/-- **Füredi's Pseudo-Sunflower Theorem**: for any `1 ≤ s`, every `ℓ`-uniform finite set family
`ℋ` containing no `(s + 1)`-pseudo-sunflower satisfies `#ℋ ≤ s ^ ℓ`. -/
theorem card_le_pow_of_not_hasPseudoSunflower {s ℓ : ℕ} (hs : 1 ≤ s)
    {ℋ : Finset (Finset α)} (hsz : (ℋ : Set (Finset α)).Sized ℓ)
    (hno : ¬ ℋ.HasPseudoSunflower (s + 1)) : #ℋ ≤ s ^ ℓ := by
  induction s, hs using Nat.le_induction generalizing ℓ ℋ with
  | base =>
    rw [one_pow]
    exact card_le_one_of_sized_not_hasPseudoSunflower_two hsz hno
  | succ s hs ih =>
    by_cases hℋ : ℋ = ∅
    · simp [hℋ]
    · obtain ⟨F₀, hF₀⟩ := nonempty_iff_ne_empty.mpr hℋ
      have hmaps : ∀ H ∈ ℋ, H ∩ F₀ ∈ F₀.powerset := fun _ _ ↦ mem_powerset.mpr inter_subset_right
      calc #ℋ
        _ = ∑ C ∈ F₀.powerset, #{H ∈ ℋ | H ∩ F₀ = C} :=
          card_eq_sum_card_fiberwise hmaps
        _ ≤ ∑ C ∈ F₀.powerset, s ^ (ℓ - #C) :=
          sum_le_sum fun C hC ↦ card_filter_inter_le_of_not_hasPseudoSunflower ih hsz hno hF₀ hC
        _ = ∑ k ∈ range (#F₀ + 1), (#F₀).choose k • s ^ (ℓ - k) :=
          sum_powerset_apply_card (fun k ↦ s ^ (ℓ - k))
        _ = ∑ k ∈ range (ℓ + 1), 1 ^ k * s ^ (ℓ - k) * ℓ.choose k := by
          rw [hsz hF₀]
          refine sum_congr rfl fun k _ ↦ ?_
          change ℓ.choose k * s ^ (ℓ - k) = 1 ^ k * s ^ (ℓ - k) * ℓ.choose k
          rw [one_pow, one_mul, mul_comm]
        _ = (1 + s) ^ ℓ := (add_pow 1 s ℓ).symm
        _ = (s + 1) ^ ℓ := by rw [add_comm]

end FurediBound

/-! ### 3. Sharpness and concrete witnesses -/

section Sharpness

open PaperLib.Finset

/-- For `1 ≤ ℓ`, the complete `ℓ`-partite transversal family `Finset.partiteTransversalFamily ℓ s`
of cardinality `s ^ ℓ` contains no `(s + 1)`-pseudo-sunflower. -/
theorem not_hasPseudoSunflower_partiteTransversalFamily {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) :
    ¬ (partiteTransversalFamily ℓ s).HasPseudoSunflower (s + 1) := by
  rintro ⟨𝒮, h𝒮_sub, h𝒮_card, C, P₁, hP₁, hCP₁, h𝒮_disj⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hle : #𝒮 ≤ 0 := by
      calc #𝒮 ≤ #(partiteTransversalFamily ℓ 0) := card_le_card h𝒮_sub
        _ = 0 ^ ℓ := card_partiteTransversalFamily ℓ 0
        _ = 0 := Nat.zero_pow (by omega)
    omega
  · obtain ⟨x₀, hx₀⟩ := sdiff_nonempty.mpr hCP₁.not_subset
    rw [mem_sdiff] at hx₀
    obtain ⟨f₁, hf₁⟩ := mem_partiteTransversalFamily.mp (h𝒮_sub hP₁)
    let i₀ : Fin ℓ := x₀.1
    let ℐ : Finset (Fin ℓ → Fin s) := {f ∈ univ | partiteTransversalGraph f ∈ 𝒮}
    have hℐ_img : ℐ.image partiteTransversalGraph = 𝒮 := by
      ext A
      simp only [mem_image, mem_filter, mem_univ, true_and, ℐ]
      refine ⟨?_, fun hA ↦ ?_⟩
      · rintro ⟨f, hf𝒮, rfl⟩
        exact hf𝒮
      · obtain ⟨f, rfl⟩ := mem_partiteTransversalFamily.mp (h𝒮_sub hA)
        exact ⟨f, hA, rfl⟩
    have hlt_ℐ : #(univ : Finset (Fin s)) < #ℐ := by
      calc #(univ : Finset (Fin s))
        _ = s := by simp
        _ < s + 1 := Nat.lt_succ_self s
        _ = #(ℐ.image partiteTransversalGraph) := by rw [hℐ_img, h𝒮_card]
        _ ≤ #ℐ := card_image_le
    obtain ⟨g, hgℐ, h, hhℐ, hgh, hgh_eval⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to hlt_ℐ
        (f := fun f : Fin ℓ → Fin s ↦ f i₀) (fun _ _ ↦ mem_univ _)
    have hg𝒮 : partiteTransversalGraph g ∈ 𝒮 := (mem_filter.mp hgℐ).2
    have hh𝒮 : partiteTransversalGraph h ∈ 𝒮 := (mem_filter.mp hhℐ).2
    have hgh_graph : partiteTransversalGraph g ≠ partiteTransversalGraph h :=
      partiteTransversalGraph_injective.ne hgh
    have hdisj_gh : Disjoint (partiteTransversalGraph g \ C) (partiteTransversalGraph h \ C) :=
      h𝒮_disj hg𝒮 hh𝒮 hgh_graph
    have hmemC : (i₀, g i₀) ∈ C := by
      by_contra hnotC
      have h1 : (i₀, g i₀) ∈ partiteTransversalGraph g \ C :=
        mem_sdiff.mpr ⟨mem_partiteTransversalGraph.mpr rfl, hnotC⟩
      have h2 : (i₀, g i₀) ∈ partiteTransversalGraph h \ C :=
        mem_sdiff.mpr ⟨mem_partiteTransversalGraph.mpr hgh_eval, hnotC⟩
      exact disjoint_left.mp hdisj_gh h1 h2
    have hmemP₁ : (i₀, g i₀) ∈ P₁ := hCP₁.subset hmemC
    have hg_eq : g i₀ = f₁ i₀ := mem_partiteTransversalGraph.mp (hf₁ ▸ hmemP₁)
    have hx₀_eq : x₀.2 = f₁ i₀ := mem_partiteTransversalGraph.mp (hf₁ ▸ hx₀.1)
    have hpt : (i₀, g i₀) = x₀ := Prod.ext rfl (hg_eq.trans hx₀_eq.symm)
    exact hx₀.2 (hpt ▸ hmemC)

/-- For every `1 ≤ ℓ` and `1 ≤ s`, there exists an `ℓ`-uniform family on `Fin ℓ × Fin s` of
cardinality `s ^ ℓ` containing no `(s + 1)`-pseudo-sunflower, proving sharpness of Füredi's
pseudo-sunflower bound. -/
theorem exists_sized_card_eq_pow_not_hasPseudoSunflower {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hs : 1 ≤ s) :
    ∃ ℋ : Finset (Finset (Fin ℓ × Fin s)),
      (ℋ : Set (Finset (Fin ℓ × Fin s))).Sized ℓ ∧
        #ℋ = s ^ ℓ ∧
        ¬ ℋ.HasPseudoSunflower (s + 1) := by
  have hsz := sized_partiteTransversalFamily ℓ s
  have hno : ¬ (partiteTransversalFamily ℓ s).HasPseudoSunflower (s + 1) :=
    not_hasPseudoSunflower_partiteTransversalFamily hℓ
  exact ⟨partiteTransversalFamily ℓ s, hsz,
    le_antisymm (card_le_pow_of_not_hasPseudoSunflower hs hsz hno)
      (card_partiteTransversalFamily ℓ s).ge,
    hno⟩

/-- Concrete `[Nontrivial]` positive and negative witnesses on `Fin 4`:
1. The `2`-uniform star `{{0, 1}, {0, 2}, {0, 3}}` is a `3`-pseudo-sunflower with center `{0}`.
2. The `4`-cycle `{{0, 1}, {0, 2}, {1, 3}, {2, 3}}` is `2`-uniform of cardinality `4 = 2 ^ 2` and
   contains no `3`-pseudo-sunflower, attaining Füredi's bound at `s = ℓ = 2`. -/
theorem exists_pseudoSunflower_and_not_fin_four :
    let 𝒮 : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
    let 𝒞 : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {1, 3}, {2, 3}}
    Nontrivial (Fin 4) ∧
      (𝒮 : Set (Finset (Fin 4))).Sized 2 ∧
      #𝒮 = 3 ∧
      𝒮.IsPseudoSunflowerWithCenter {0} ∧
      𝒮.IsPseudoSunflower ∧
      𝒮.HasPseudoSunflower 3 ∧
      (𝒞 : Set (Finset (Fin 4))).Sized 2 ∧
      #𝒞 = 2 ^ 2 ∧
      ¬ 𝒞.HasPseudoSunflower 3 := by
  dsimp only
  let 𝒮 : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
  let 𝒞 : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {1, 3}, {2, 3}}
  have h𝒮_sz : (𝒮 : Set (Finset (Fin 4))).Sized 2 := by
    change ∀ A ∈ 𝒮, #A = 2
    decide
  have h𝒮_ps : 𝒮.IsPseudoSunflowerWithCenter {0} := by
    refine ⟨{0, 1}, by decide, by decide, ?_⟩
    change Set.Pairwise (𝒮 : Set (Finset (Fin 4))) fun A B ↦ Disjoint (A \ {0}) (B \ {0})
    intro A hA B hB hAB
    simp only [𝒮, mem_coe, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact absurd rfl hAB
    · decide
    · decide
    · decide
    · exact absurd rfl hAB
    · decide
    · decide
    · decide
    · exact absurd rfl hAB
  have h𝒞_sz : (𝒞 : Set (Finset (Fin 4))).Sized 2 := by
    change ∀ A ∈ 𝒞, #A = 2
    decide
  have h𝒞_no : ¬ 𝒞.HasPseudoSunflower 3 := by
    rintro ⟨𝒯, h𝒯𝒞, h𝒯3, C, P₁, hP₁, hCP₁, hdisj⟩
    have hC_card : #C < 2 := by
      have hlt := card_lt_card hCP₁
      have hP₁_card : #P₁ = 2 := h𝒞_sz (h𝒯𝒞 hP₁)
      omega
    rcases Nat.eq_zero_or_pos #C with hC0 | hCpos
    · have hC_empty : C = ∅ := card_eq_zero.mp hC0
      have hle4 : #(𝒯.biUnion id) ≤ 4 :=
        (card_le_card (subset_univ _)).trans (by simp)
      have hdisj_id : (𝒯 : Set (Finset (Fin 4))).PairwiseDisjoint id := by
        intro A hA B hB hAB
        change Disjoint A B
        simpa [hC_empty] using hdisj hA hB hAB
      have hbiUnion_card : #(𝒯.biUnion id) = 6 := by
        rw [card_biUnion (fun A hA B hB hAB ↦ hdisj_id hA hB hAB)]
        calc ∑ A ∈ 𝒯, #A = ∑ _A ∈ 𝒯, 2 := sum_congr rfl fun A hA ↦ h𝒞_sz (h𝒯𝒞 hA)
          _ = #𝒯 * 2 := by simp
          _ = 6 := by rw [h𝒯3]
      omega
    · obtain ⟨a, rfl⟩ := card_eq_one.mp (show #C = 1 by omega)
      have hex_om : ∃ E ∈ 𝒞, E ∉ 𝒯 := by
        by_contra! hall
        have hcard_le : #𝒞 ≤ #𝒯 := card_le_card hall
        have h𝒞4 : #𝒞 = 4 := by decide
        omega
      obtain ⟨E, hE𝒞, hE𝒯⟩ := hex_om
      have hsub_erase : 𝒯 ⊆ 𝒞.erase E := fun A hA ↦ mem_erase.mpr ⟨fun hEq ↦ hE𝒯 (hEq ▸ hA), h𝒯𝒞 hA⟩
      have h𝒯_eq : 𝒯 = 𝒞.erase E :=
        eq_of_subset_of_card_le hsub_erase (by rw [card_erase_of_mem hE𝒞, h𝒯3]; decide)
      subst h𝒯_eq
      have hbad : ∀ E' ∈ 𝒞, ∀ a' : Fin 4,
          ∃ A ∈ 𝒞.erase E', ∃ B ∈ 𝒞.erase E', A ≠ B ∧ ¬ Disjoint (A \ {a'}) (B \ {a'}) := by
        decide
      obtain ⟨A, hA, B, hB, hAB, hnot⟩ := hbad E hE𝒞 a
      exact hnot (hdisj hA hB hAB)
  exact ⟨inferInstance, h𝒮_sz, by decide, h𝒮_ps, ⟨{0}, h𝒮_ps⟩,
    ⟨𝒮, Subset.rfl, by decide, ⟨{0}, h𝒮_ps⟩⟩, h𝒞_sz, by decide, h𝒞_no⟩

/-- Concrete `[Nontrivial]` separation witness on `Fin 4`: `{{0, 1}, {0, 2}, {3}}` is a
`3`-pseudo-sunflower with center `{0}` yet is not an ordinary sunflower
(`PaperLib.Sunflower.IsSunflower`). -/
theorem exists_isPseudoSunflower_not_isSunflower_fin_four :
    let 𝒯 : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {3}}
    Nontrivial (Fin 4) ∧
      𝒯.IsPseudoSunflowerWithCenter {0} ∧
      𝒯.HasPseudoSunflower 3 ∧
      ¬ PaperLib.Sunflower.IsSunflower (𝒯 : Set (Finset (Fin 4))) := by
  dsimp only
  let 𝒯 : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {3}}
  have h𝒯_ps : 𝒯.IsPseudoSunflowerWithCenter {0} := by
    refine ⟨{0, 1}, by decide, by decide, ?_⟩
    change Set.Pairwise (𝒯 : Set (Finset (Fin 4))) fun A B ↦ Disjoint (A \ {0}) (B \ {0})
    intro A hA B hB hAB
    simp only [𝒯, mem_coe, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact absurd rfl hAB
    · decide
    · decide
    · decide
    · exact absurd rfl hAB
    · decide
    · decide
    · decide
    · exact absurd rfl hAB
  have h𝒯_not_sun : ¬ PaperLib.Sunflower.IsSunflower (𝒯 : Set (Finset (Fin 4))) := by
    intro hsun
    obtain ⟨C, hC⟩ := PaperLib.Sunflower.isSunflower_iff.mp hsun
    have h₁ : ({0, 1} : Finset (Fin 4)) ∩ {0, 2} = C :=
      hC (by simp [𝒯]) (by simp [𝒯]) (by decide)
    have h₂ : ({0, 1} : Finset (Fin 4)) ∩ {3} = C :=
      hC (by simp [𝒯]) (by simp [𝒯]) (by decide)
    have hneq : (({0, 1} : Finset (Fin 4)) ∩ {0, 2}) ≠ ({0, 1} : Finset (Fin 4)) ∩ {3} := by
      decide
    exact hneq (h₁.trans h₂.symm)
  exact ⟨inferInstance, h𝒯_ps, ⟨𝒯, Subset.rfl, by decide, ⟨{0}, h𝒯_ps⟩⟩, h𝒯_not_sun⟩

end Sharpness

end Finset

end
