module

public import PaperLib.Combinatorics.SetFamily.Sunflower
public import Mathlib.Basic.Real.Basic

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# The Erdős–Rado Sunflower Conjecture and Basic Threshold Equivalences

This module states the canonical open **Erdős–Rado sunflower conjecture** (1960) and proves its
ground-set, strict-inequality, monotonicity, small-petal, lower-bound, and zero-width boundary
properties under standard Lean axioms:

1. **Canonical open conjecture predicates**:
   `Finset.ErdosRadoSunflowerConjectureAt k` asserts the existence of a constant `c > 0` such that
   every family `ℱ : Finset (Finset (Fin n))` of sets of cardinality at most `w` (`1 ≤ w`) with
   `c ^ w ≤ (#ℱ : ℝ)` contains a `k`-sunflower, and
   `Finset.ErdosRadoWidthBoundedSunflowerConjecture` asserts this property for all `3 ≤ k`.
2. **Threshold equivalences and unconditional regimes**:
   downward monotonicity in `k`, equivalence across arbitrary universe-polymorphic ground types
   (`Finset.erdosRadoSunflowerConjectureAt_iff_forall_type`), equivalence with the strict-inequality
   formulation `c ^ w < (#ℱ : ℝ)` across all `w : ℕ`
   (`Finset.erdosRadoSunflowerConjectureAt_iff_strict`), unconditional truth for `k ∈ {0, 1, 2}`,
   the exponential-base lower bound `(k - 1 : ℝ) < c` for `1 ≤ k` together with `w`-uniform
   `(k - 1) ^ w` lower-bound families on `Fin (w * (k - 1))`, and boundary sharpness at `w = 0` on
   `{∅}` for `2 ≤ k`.

## Main declarations

- `Finset.ErdosRadoSunflowerConjectureAt`, `Finset.erdosRadoSunflowerConjectureAt_def`,
  `Finset.erdosRadoSunflowerConjectureAt_iff`,
  `Finset.ErdosRadoWidthBoundedSunflowerConjecture`,
  `Finset.erdosRadoWidthBoundedSunflowerConjecture_def`,
  `Finset.erdosRadoWidthBoundedSunflowerConjecture_iff`:
  canonical open conjecture predicates and unfolding lemmas.
- `Finset.ErdosRadoSunflowerConjectureAt.anti`,
  `Finset.erdosRadoSunflowerConjectureAt_iff_forall_type`,
  `Finset.erdosRadoSunflowerConjectureAt_iff_strict`,
  `Finset.erdosRadoSunflowerConjectureAt_zero`, `Finset.erdosRadoSunflowerConjectureAt_one`,
  `Finset.erdosRadoSunflowerConjectureAt_two`,
  `Finset.erdosRadoWidthBoundedSunflowerConjecture_iff_forall`,
  `Finset.ErdosRadoWidthBoundedSunflowerConjecture.erdosRadoSunflowerConjectureAt`,
  `Finset.ErdosRadoWidthBoundedSunflowerConjecture.exists_const_forall_type`,
  `Finset.sub_one_lt_of_forall_exists_sunflower`,
  `Finset.exists_fin_sized_card_eq_pow_not_exists_sunflower`,
  `Finset.not_exists_sunflower_singleton_empty_of_two_le`,
  `Finset.not_exists_const_forall_w_zero_of_two_le`:
  structural equivalences, small-petal cases, conditional corollaries, `c > k - 1` lower bound,
  and `w = 0` boundary sharpness.
-/

public section

open PaperLib

namespace Finset

/-! ### 1. Embedding Transport Helpers for Sunflowers -/

section EmbeddingTransport

private lemma isSunflower_image_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (emb : α ↪ β) {𝒮 : Finset (Finset α)} :
    Sunflower.IsSunflower ((𝒮.image (·.map emb) : Finset (Finset β)) : Set (Finset β)) ↔
      Sunflower.IsSunflower (𝒮 : Set (Finset α)) := by
  rw [Sunflower.isSunflower_iff, Sunflower.isSunflower_iff]
  refine ⟨fun ⟨C', hC'⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ⟨C.map emb, ?_⟩⟩
  · rcases (𝒮 : Set (Finset α)).eq_empty_or_nonempty with hemp | hne
    · exact ⟨∅, fun x hx ↦ by rw [hemp] at hx; exact hx.elim⟩
    · rcases (𝒮 : Set (Finset α)).subsingleton_or_nontrivial with hsub | hnt
      · exact ⟨∅, fun x hx y hy hxy ↦ absurd (hsub hx hy) hxy⟩
      · obtain ⟨A₀, hA₀, B₀, hB₀, hAB₀⟩ := hnt
        refine ⟨A₀ ∩ B₀, fun A hA B hB hAB ↦ ?_⟩
        have hmap₀ : A₀.map emb ≠ B₀.map emb := (map_injective emb).ne hAB₀
        have hmap : A.map emb ≠ B.map emb := (map_injective emb).ne hAB
        have h1 : (A₀ ∩ B₀).map emb = C' := by
          rw [map_inter]
          exact hC' (mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hA₀)))
            (mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hB₀))) hmap₀
        have h2 : (A ∩ B).map emb = C' := by
          rw [map_inter]
          exact hC' (mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hA)))
            (mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hB))) hmap
        exact map_injective emb (h2.trans h1.symm)
  · intro A' hA' B' hB' hAB'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hB')
    have hAB : A ≠ B := fun h ↦ hAB' (congrArg (·.map emb) h)
    change A.map emb ∩ B.map emb = C.map emb
    rw [← map_inter]
    exact congrArg (·.map emb) (hC (mem_coe.mpr hA) (mem_coe.mpr hB) hAB)

private lemma exists_sunflower_image_map_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (emb : α ↪ β) {ℱ : Finset (Finset α)} {k : ℕ} :
    (∃ 𝒮' ⊆ ℱ.image (·.map emb), #𝒮' = k ∧ Sunflower.IsSunflower (𝒮' : Set (Finset β))) ↔
      ∃ 𝒮 ⊆ ℱ, #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)) := by
  refine ⟨fun ⟨𝒮', h𝒮'ℱ, h𝒮'k, h𝒮'sun⟩ ↦ ?_, fun ⟨𝒮, h𝒮ℱ, h𝒮k, h𝒮sun⟩ ↦ ?_⟩
  · let 𝒮 : Finset (Finset α) := ℱ.filter fun A ↦ A.map emb ∈ 𝒮'
    have himg : 𝒮.image (·.map emb) = 𝒮' := by
      ext B
      simp only [mem_image, mem_filter, 𝒮]
      refine ⟨fun ⟨A, ⟨_, hB⟩, hEq⟩ ↦ hEq ▸ hB, fun hB ↦ ?_⟩
      obtain ⟨A, hAℱ, rfl⟩ := mem_image.mp (h𝒮'ℱ hB)
      exact ⟨A, ⟨hAℱ, hB⟩, rfl⟩
    refine ⟨𝒮, filter_subset _ ℱ, ?_, (isSunflower_image_map emb).mp (himg ▸ h𝒮'sun)⟩
    rw [← card_image_of_injective 𝒮 (map_injective emb), himg, h𝒮'k]
  · refine ⟨𝒮.image (·.map emb), image_subset_image h𝒮ℱ,
      (card_image_of_injective 𝒮 (map_injective emb)).trans h𝒮k,
      (isSunflower_image_map emb).mpr h𝒮sun⟩

private lemma exists_fin_family_map_eq {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    ∃ (n : ℕ) (emb : Fin n ↪ α) (ℱ₀ : Finset (Finset (Fin n))),
      ℱ₀.image (·.map emb) = ℱ := by
  let U : Finset α := ℱ.biUnion id
  let e : {x // x ∈ U} ≃ Fin #U := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let emb : Fin #U ↪ α := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  let pull : Finset α → Finset (Fin #U) := fun A ↦ A.preimage emb emb.injective.injOn
  have hmap_pull : ∀ {A : Finset α}, A ∈ ℱ → (pull A).map emb = A := by
    intro A hA
    ext x
    simp only [pull, mem_map, mem_preimage]
    refine ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hx ↦ ?_⟩
    have hxU : x ∈ U := mem_biUnion.mpr ⟨A, hA, hx⟩
    refine ⟨e ⟨x, hxU⟩, ?_, ?_⟩
    · have heq : emb (e ⟨x, hxU⟩) = x := by
        simp [emb]
      exact heq.symm ▸ hx
    · simp [emb]
  refine ⟨#U, emb, ℱ.image pull, ?_⟩
  ext A
  simp only [mem_image]
  refine ⟨?_, fun hA ↦ ⟨pull A, ⟨A, hA, rfl⟩, hmap_pull hA⟩⟩
  rintro ⟨B, ⟨A', hA', rfl⟩, rfl⟩
  rwa [hmap_pull hA']

end EmbeddingTransport

/-! ### 2. The Erdős–Rado Sunflower Conjecture and Basic Regimes -/

section SunflowerConjecture

/-- **Erdős–Rado Sunflower Conjecture at petal count `k`** (Erdős and Rado, *J. London Math. Soc.*
35 (1960), 85–90): there exists a constant `c > 0` such that for every `n : ℕ`, every `w ≥ 1`, and
every family `ℱ : Finset (Finset (Fin n))` whose sets have cardinality at most `w` and satisfy
`c ^ w ≤ (#ℱ : ℝ)`, `ℱ` contains a sunflower `𝒮 ⊆ ℱ` of cardinality `k`. -/
def ErdosRadoSunflowerConjectureAt (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n w : ℕ) (ℱ : Finset (Finset (Fin n))),
    1 ≤ w → (∀ A ∈ ℱ, #A ≤ w) → c ^ w ≤ (#ℱ : ℝ) →
    ∃ 𝒮 ⊆ ℱ, #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set (Finset (Fin n)))

/-- Definitional equality unfolding `Finset.ErdosRadoSunflowerConjectureAt`. -/
theorem erdosRadoSunflowerConjectureAt_def (k : ℕ) :
    ErdosRadoSunflowerConjectureAt k =
      (∃ c : ℝ, 0 < c ∧ ∀ (n w : ℕ) (ℱ : Finset (Finset (Fin n))),
        1 ≤ w → (∀ A ∈ ℱ, #A ≤ w) → c ^ w ≤ (#ℱ : ℝ) →
        ∃ 𝒮 ⊆ ℱ, #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set (Finset (Fin n)))) := by
  rfl

/-- Logical characterization of `Finset.ErdosRadoSunflowerConjectureAt`. -/
theorem erdosRadoSunflowerConjectureAt_iff {k : ℕ} :
    ErdosRadoSunflowerConjectureAt k ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (n w : ℕ) (ℱ : Finset (Finset (Fin n))),
        1 ≤ w → (∀ A ∈ ℱ, #A ≤ w) → c ^ w ≤ (#ℱ : ℝ) →
        ∃ 𝒮 ⊆ ℱ, #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set (Finset (Fin n))) :=
  Iff.rfl

/-- **Erdős–Rado Width-Bounded Sunflower Conjecture** (Erdős and Rado, *J. London Math. Soc.*
35 (1960), 85–90): for every integer `k ≥ 3`, `Finset.ErdosRadoSunflowerConjectureAt k` holds. -/
def ErdosRadoWidthBoundedSunflowerConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → ErdosRadoSunflowerConjectureAt k

/-- Definitional equality unfolding `Finset.ErdosRadoWidthBoundedSunflowerConjecture`. -/
theorem erdosRadoWidthBoundedSunflowerConjecture_def :
    ErdosRadoWidthBoundedSunflowerConjecture =
      (∀ k : ℕ, 3 ≤ k → ErdosRadoSunflowerConjectureAt k) := by
  rfl

/-- Logical characterization of `Finset.ErdosRadoWidthBoundedSunflowerConjecture`. -/
theorem erdosRadoWidthBoundedSunflowerConjecture_iff :
    ErdosRadoWidthBoundedSunflowerConjecture ↔
      ∀ k : ℕ, 3 ≤ k → ErdosRadoSunflowerConjectureAt k :=
  Iff.rfl

/-- Downward monotonicity of `Finset.ErdosRadoSunflowerConjectureAt` in the petal count `k`. -/
theorem ErdosRadoSunflowerConjectureAt.anti {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : ErdosRadoSunflowerConjectureAt k₂) : ErdosRadoSunflowerConjectureAt k₁ := by
  rw [erdosRadoSunflowerConjectureAt_iff] at h ⊢
  obtain ⟨c, hc, hsun⟩ := h
  refine ⟨c, hc, fun n w ℱ hw hcard_le hcw ↦ ?_⟩
  obtain ⟨𝒮₂, h𝒮₂ℱ, h𝒮₂k, h𝒮₂sun⟩ := hsun n w ℱ hw hcard_le hcw
  obtain ⟨𝒮₁, h𝒮₁₂, h𝒮₁k⟩ := exists_subset_card_eq (h𝒮₂k ▸ hk)
  exact ⟨𝒮₁, h𝒮₁₂.trans h𝒮₂ℱ, h𝒮₁k, h𝒮₂sun.mono (coe_subset.mpr h𝒮₁₂)⟩

/-- Universe-polymorphic ground-type equivalence: `Finset.ErdosRadoSunflowerConjectureAt k` holds
over finite ordinals `Fin n` if and only if it holds over every ground type `α : Type u` with
decidable equality. -/
theorem erdosRadoSunflowerConjectureAt_iff_forall_type.{u} {k : ℕ} :
    ErdosRadoSunflowerConjectureAt k ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (α : Type u) [DecidableEq α] (w : ℕ) (ℱ : Finset (Finset α)),
        1 ≤ w → (∀ A ∈ ℱ, #A ≤ w) → c ^ w ≤ (#ℱ : ℝ) →
        ∃ 𝒮 ⊆ ℱ, #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)) := by
  rw [erdosRadoSunflowerConjectureAt_iff]
  refine ⟨fun ⟨c, hc, hfin⟩ ↦ ⟨c, hc, fun α _ w ℱ hw hA hcw ↦ ?_⟩,
    fun ⟨c, hc, hall⟩ ↦ ⟨c, hc, fun n w ℱ hw hA hcw ↦ ?_⟩⟩
  · obtain ⟨n, emb, ℱ₀, rfl⟩ := exists_fin_family_map_eq ℱ
    rw [card_image_of_injective ℱ₀ (map_injective emb)] at hcw
    have hA₀ : ∀ B ∈ ℱ₀, #B ≤ w := fun B hB ↦ by
      simpa using hA (B.map emb) (mem_image_of_mem _ hB)
    exact (exists_sunflower_image_map_iff emb).mpr (hfin n w ℱ₀ hw hA₀ hcw)
  · let emb : Fin n ↪ ULift.{u} (Fin n) := Equiv.ulift.symm.toEmbedding
    have hA' : ∀ B ∈ ℱ.image (·.map emb), #B ≤ w := fun B hB ↦ by
      obtain ⟨A, hAℱ, rfl⟩ := mem_image.mp hB
      simpa using hA A hAℱ
    have hcw' : c ^ w ≤ (#(ℱ.image (·.map emb)) : ℝ) := by
      rwa [card_image_of_injective ℱ (map_injective emb)]
    exact (exists_sunflower_image_map_iff emb).mp
      (hall (ULift.{u} (Fin n)) w (ℱ.image (·.map emb)) hw hA' hcw')

/-- Equivalence of `Finset.ErdosRadoSunflowerConjectureAt k` with the strict-inequality formulation
`c ^ w < (#ℱ : ℝ)` quantified over all widths `w : ℕ` (including `w = 0`). -/
theorem erdosRadoSunflowerConjectureAt_iff_strict {k : ℕ} :
    ErdosRadoSunflowerConjectureAt k ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (n w : ℕ) (ℱ : Finset (Finset (Fin n))),
        (∀ A ∈ ℱ, #A ≤ w) → c ^ w < (#ℱ : ℝ) →
        ∃ 𝒮 ⊆ ℱ, #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set (Finset (Fin n))) := by
  rw [erdosRadoSunflowerConjectureAt_iff]
  refine ⟨fun ⟨c, hc, hge⟩ ↦ ⟨c, hc, fun n w ℱ hA hlt ↦ ?_⟩,
    fun ⟨c, hc, hgt⟩ ↦ ⟨c + 1, add_pos hc one_pos, fun n w ℱ hw hA hle ↦ ?_⟩⟩
  · rcases Nat.eq_zero_or_pos w with rfl | hw
    · have hsub : ℱ ⊆ {∅} := fun A hAF ↦
        mem_singleton.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero (hA A hAF)))
      have hcard : (#ℱ : ℝ) ≤ 1 := by
        exact_mod_cast (card_le_card hsub).trans (by simp)
      rw [pow_zero] at hlt
      linarith
    · exact hge n w ℱ hw hA hlt.le
  · have hlt : c ^ w < (c + 1) ^ w :=
      pow_lt_pow_left₀ (by linarith) hc.le (Nat.one_le_iff_ne_zero.mp hw)
    exact hgt n w ℱ hA (hlt.trans_le hle)

/-- `Finset.ErdosRadoSunflowerConjectureAt 0` holds unconditionally (witnessed by `c = 1` and
`𝒮 = ∅`). -/
theorem erdosRadoSunflowerConjectureAt_zero : ErdosRadoSunflowerConjectureAt 0 := by
  rw [erdosRadoSunflowerConjectureAt_iff]
  exact ⟨1, one_pos, fun _ _ ℱ _ _ _ ↦ ⟨∅, empty_subset ℱ, card_empty, by simp⟩⟩

/-- `Finset.ErdosRadoSunflowerConjectureAt 1` holds unconditionally (witnessed by `c = 1` and
singleton subfamilies `{A}`). -/
theorem erdosRadoSunflowerConjectureAt_one : ErdosRadoSunflowerConjectureAt 1 := by
  rw [erdosRadoSunflowerConjectureAt_iff]
  refine ⟨1, one_pos, fun _ _ ℱ _ _ hcw ↦ ?_⟩
  rw [one_pow] at hcw
  have hpos : 0 < #ℱ := by
    have hge : 1 ≤ #ℱ := by exact_mod_cast hcw
    omega
  obtain ⟨A, hA⟩ := card_pos.mp hpos
  exact ⟨{A}, singleton_subset_iff.mpr hA, card_singleton A, by simp⟩

/-- `Finset.ErdosRadoSunflowerConjectureAt 2` holds unconditionally (witnessed by `c = 2` and
2-element subfamilies `{A₁, A₂}`). -/
theorem erdosRadoSunflowerConjectureAt_two : ErdosRadoSunflowerConjectureAt 2 := by
  rw [erdosRadoSunflowerConjectureAt_iff]
  refine ⟨2, two_pos, fun _ w ℱ hw _ hcw ↦ ?_⟩
  have h2le : (2 : ℝ) ≤ 2 ^ w := by
    simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hw
  have h1lt : 1 < #ℱ := by
    have hge : 2 ≤ #ℱ := by exact_mod_cast h2le.trans hcw
    omega
  obtain ⟨A₁, A₂, hA₁, hA₂, hne⟩ := one_lt_card_iff.mp h1lt
  refine ⟨{A₁, A₂}, insert_subset_iff.mpr ⟨hA₁, singleton_subset_iff.mpr hA₂⟩,
    card_pair hne, ?_⟩
  rw [coe_insert, coe_singleton]
  exact Sunflower.isSunflower_pair A₁ A₂

/-- Because `k = 0, 1, 2` hold unconditionally, `Finset.ErdosRadoWidthBoundedSunflowerConjecture` is
equivalent to `Finset.ErdosRadoSunflowerConjectureAt k` holding for all `k : ℕ`. -/
theorem erdosRadoWidthBoundedSunflowerConjecture_iff_forall :
    ErdosRadoWidthBoundedSunflowerConjecture ↔ ∀ k : ℕ, ErdosRadoSunflowerConjectureAt k := by
  rw [erdosRadoWidthBoundedSunflowerConjecture_iff]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ h k⟩
  rcases k with _ | _ | _ | k
  · exact erdosRadoSunflowerConjectureAt_zero
  · exact erdosRadoSunflowerConjectureAt_one
  · exact erdosRadoSunflowerConjectureAt_two
  · exact h (k + 3) (by omega)

/-- Assuming `Finset.ErdosRadoWidthBoundedSunflowerConjecture`,
`Finset.ErdosRadoSunflowerConjectureAt k` holds for every `k : ℕ`. -/
theorem ErdosRadoWidthBoundedSunflowerConjecture.erdosRadoSunflowerConjectureAt
    (h : ErdosRadoWidthBoundedSunflowerConjecture) (k : ℕ) : ErdosRadoSunflowerConjectureAt k :=
  erdosRadoWidthBoundedSunflowerConjecture_iff_forall.mp h k

/-- Conditional arbitrary-ground-type specialization of
`Finset.ErdosRadoWidthBoundedSunflowerConjecture` for any `k : ℕ` and any universe `u`. -/
theorem ErdosRadoWidthBoundedSunflowerConjecture.exists_const_forall_type.{u}
    (h : ErdosRadoWidthBoundedSunflowerConjecture) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (α : Type u) [DecidableEq α] (w : ℕ) (ℱ : Finset (Finset α)),
      1 ≤ w → (∀ A ∈ ℱ, #A ≤ w) → c ^ w ≤ (#ℱ : ℝ) →
      ∃ 𝒮 ⊆ ℱ, #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)) :=
  erdosRadoSunflowerConjectureAt_iff_forall_type.mp (h.erdosRadoSunflowerConjectureAt k)

/-- **Exponential base lower bound (`c > k - 1`)**: for any `k ≥ 1`, any real constant `c`
witnessing the `k`-sunflower threshold over all `n : ℕ` and `w ≥ 1` must satisfy `(k - 1 : ℝ) < c`
(tested on the `k - 1` singletons of `Fin (k - 1)` at `w = 1`). -/
theorem sub_one_lt_of_forall_exists_sunflower {k : ℕ} {c : ℝ} (hk : 1 ≤ k)
    (hc : ∀ (n w : ℕ) (ℱ : Finset (Finset (Fin n))),
      1 ≤ w → (∀ A ∈ ℱ, #A ≤ w) → c ^ w ≤ (#ℱ : ℝ) →
      ∃ 𝒮 ⊆ ℱ, #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set (Finset (Fin n)))) :
    (k - 1 : ℝ) < c := by
  by_contra! hle
  let ℱ : Finset (Finset (Fin (k - 1))) := univ.image singleton
  have hcard : #ℱ = k - 1 := by
    rw [card_image_of_injective univ singleton_injective, card_univ, Fintype.card_fin]
  have hA : ∀ A ∈ ℱ, #A ≤ 1 := by
    intro A hA
    obtain ⟨i, -, rfl⟩ := mem_image.mp hA
    exact (card_singleton i).le
  have hcw : c ^ 1 ≤ (#ℱ : ℝ) := by
    rw [pow_one, hcard, Nat.cast_sub hk, Nat.cast_one]
    exact hle
  obtain ⟨𝒮, h𝒮ℱ, h𝒮k, -⟩ := hc (k - 1) 1 ℱ le_rfl hA hcw
  have hle_card : #𝒮 ≤ #ℱ := card_le_card h𝒮ℱ
  omega

/-- For every `1 ≤ k` and `1 ≤ w`, transporting `Finset.partiteTransversalFamily` along
`finProdFinEquiv` produces a `w`-uniform family on `Fin (w * (k - 1))` of cardinality `(k - 1) ^ w`
containing no `k`-sunflower. -/
theorem exists_fin_sized_card_eq_pow_not_exists_sunflower {k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w) :
    ∃ ℱ : Finset (Finset (Fin (w * (k - 1)))),
      (ℱ : Set (Finset (Fin (w * (k - 1))))).Sized w ∧
        #ℱ = (k - 1) ^ w ∧
        ¬ ∃ 𝒮 ⊆ ℱ, #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set (Finset (Fin (w * (k - 1))))) := by
  obtain ⟨ℱ₀, hsz₀, hcard₀, hno₀⟩ :=
    PaperLib.Finset.exists_sized_card_eq_pow_not_exists_sunflower hw hk
  let emb : Fin w × Fin (k - 1) ↪ Fin (w * (k - 1)) := finProdFinEquiv.toEmbedding
  refine ⟨ℱ₀.image (·.map emb), ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    simpa using hsz₀ (mem_coe.mpr hA)
  · rw [card_image_of_injective ℱ₀ (map_injective emb), hcard₀]
  · exact fun h ↦ hno₀ ((exists_sunflower_image_map_iff emb).mp h)

/-- **Boundary sharpness at `w = 0`**: for `2 ≤ k`, any ground type `α` with decidable equality,
and any `c : ℝ`, the singleton family `{∅}` has set sizes `≤ 0` and `#({∅}) = 1 = c ^ 0`, yet
contains no `k`-sunflower. -/
theorem not_exists_sunflower_singleton_empty_of_two_le {α : Type*} [DecidableEq α] {k : ℕ}
    (hk : 2 ≤ k) (c : ℝ) :
    (∀ A ∈ ({∅} : Finset (Finset α)), #A ≤ 0) ∧
      c ^ 0 ≤ (#({∅} : Finset (Finset α)) : ℝ) ∧
      ¬ ∃ 𝒮 ⊆ ({∅} : Finset (Finset α)), #𝒮 = k ∧
        Sunflower.IsSunflower (𝒮 : Set (Finset α)) := by
  refine ⟨fun A hA ↦ by simp [mem_singleton.mp hA], by simp, ?_⟩
  rintro ⟨𝒮, h𝒮, hcard, -⟩
  have hle : #𝒮 ≤ 1 := (card_le_card h𝒮).trans (card_singleton ∅).le
  omega

/-- Dropping the `1 ≤ w` guard in `Finset.ErdosRadoSunflowerConjectureAt k` makes the non-strict
bound `c ^ w ≤ (#ℱ : ℝ)` false for every `2 ≤ k`. -/
theorem not_exists_const_forall_w_zero_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (n w : ℕ) (ℱ : Finset (Finset (Fin n))),
      (∀ A ∈ ℱ, #A ≤ w) → c ^ w ≤ (#ℱ : ℝ) →
      ∃ 𝒮 ⊆ ℱ, #𝒮 = k ∧ Sunflower.IsSunflower (𝒮 : Set (Finset (Fin n))) := by
  rintro ⟨c, -, hall⟩
  obtain ⟨hA, hcw, hno⟩ := not_exists_sunflower_singleton_empty_of_two_le (α := Fin 0) hk c
  exact hno (hall 0 0 {∅} hA hcw)

end SunflowerConjecture

end Finset

end
