/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Design.TDesignAdmissibility

/-!
# Steiner Divisibility Sets, Steiner Quadruple Systems, and Hanani's Doubling Construction

Foundations of Steiner divisibility sets (`PaperLib.BlockDesign.steinerDivisibilitySet`) and
Steiner quadruple systems (`PaperLib.BlockDesign.IsSteinerQuadruple`, i.e.,
`S(3, 4, v)` = `3`-`(v, 4, 1)`-designs), developed completely under standard Lean axioms:

1. **Steiner Divisibility Sets (`PaperLib.BlockDesign.steinerDivisibilitySet`)**: canonical
   admissible-order sets `𝒟(k, t) = {v : ℕ | IsTDesignAdmissible t v k 1}`, subset relation
   `steinerExceptionalSet k t ⊆ steinerDivisibilitySet k t`, infinitude for `t ≤ k`, exact
   congruence characterizations for `(k, t) ∈ {(2, 1), (3, 2), (4, 3)}`
   (`4 ≤ v ∧ (v % 6 = 2 ∨ v % 6 = 4)` for Steiner quadruple systems), and closure of `𝒟(4, 3)`
   under doubling `v ↦ 2 * v`.
2. **Steiner Quadruple Systems (`PaperLib.BlockDesign.IsSteinerQuadruple`)**: equivalence transport,
   block-count identity `24 * #B = v * (v - 1) * (v - 2)`, downward `2`-`(v, 4, (v - 2) / 2)` and
   `1`-`(v, 4, (v - 1) * (v - 2) / 6)` designs, the derived Steiner triple system
   `PaperLib.BlockDesign.sqsDerivedSubtypeBlocks` on `{x : V // x ≠ p}` (equivalently
   `IsBIBD (v - 1) 3 1`), necessary arithmetic congruences when `3 ≤ v` or `B.Nonempty`, and
   nonexistence at `v ∈ {3, 5, 6, 7, 9, 12}`.
3. **Explicit Base Cases, Affine Planes over `𝔽₂³`, and Hanani's Doubling Construction**:
   complete `SQS(4)` on `Fin 4`, the `14`-block affine-plane `SQS(8)` on `Fin 3 → ZMod 2` (as a
   special case of zero-sum `4`-subsets `PaperLib.BlockDesign.affineQuadrupleBlocks n` of `𝔽₂ⁿ`),
   Hanani's doubling construction `PaperLib.BlockDesign.sqsDoubleBlocks` combining vertical
   rectangles and even-parity block lifts on `V × ZMod 2`, and the infinite family `SQS(2 ^ k)`
   for all `k ≥ 2`.

## Main declarations

- `PaperLib.BlockDesign.steinerDivisibilitySet`,
  `PaperLib.BlockDesign.steinerDivisibilitySet_def`,
  `PaperLib.BlockDesign.mem_steinerDivisibilitySet_iff`,
  `PaperLib.BlockDesign.mem_steinerDivisibilitySet_two_one_iff`,
  `PaperLib.BlockDesign.mem_steinerDivisibilitySet_three_two_iff`,
  `PaperLib.BlockDesign.mem_steinerDivisibilitySet_four_three_iff`,
  `PaperLib.BlockDesign.infinite_steinerDivisibilitySet`:
  Steiner divisibility sets and exact arithmetic characterizations.
- `PaperLib.BlockDesign.IsSteinerQuadruple`, `PaperLib.BlockDesign.isSteinerQuadruple_def`,
  `PaperLib.BlockDesign.isSteinerQuadruple_iff`,
  `PaperLib.BlockDesign.isSteinerQuadruple_map_iff`,
  `PaperLib.BlockDesign.isSteinerQuadruple_image_iff`,
  `PaperLib.BlockDesign.IsSteinerQuadruple.isTDesign_two`,
  `PaperLib.BlockDesign.IsSteinerQuadruple.isTDesign_one`,
  `PaperLib.BlockDesign.IsSteinerQuadruple.twentyFour_mul_card_eq`:
  Steiner quadruple predicate, invariance, downward reductions, and counting laws.
- `PaperLib.BlockDesign.sqsDerivedBlocks`, `PaperLib.BlockDesign.sqsDerivedSubtypeBlocks`,
  `PaperLib.BlockDesign.IsSteinerQuadruple.isSteinerTriple_sqsDerivedSubtypeBlocks`,
  `PaperLib.BlockDesign.IsSteinerQuadruple.isBIBD_sqsDerivedSubtypeBlocks`,
  `PaperLib.BlockDesign.IsSteinerQuadruple.four_le_and_mod_six_of_three_le`,
  `PaperLib.BlockDesign.IsSteinerQuadruple.four_le_and_mod_six_of_nonempty`:
  derived Steiner triple systems at a point, necessary congruences, and small-order obstructions.
- `PaperLib.BlockDesign.isSteinerQuadruple_four_univ`,
  `PaperLib.BlockDesign.affineQuadrupleBlocks`,
  `PaperLib.BlockDesign.isSteinerQuadruple_affineQuadrupleBlocks`,
  `PaperLib.BlockDesign.sqsEightBlocks`, `PaperLib.BlockDesign.isSteinerQuadruple_sqsEightBlocks`,
  `PaperLib.BlockDesign.card_sqsEightBlocks`, `PaperLib.BlockDesign.sqsDoubleBlocks`,
  `PaperLib.BlockDesign.IsSteinerQuadruple.isSteinerQuadruple_sqsDoubleBlocks`,
  `PaperLib.BlockDesign.exists_isSteinerQuadruple_two_pow`:
  explicit `SQS(4)` and `SQS(8)` realizations, Hanani's `v ↦ 2 * v` doubling construction, and
  the `2 ^ k` infinite family.

## References

- H. Hanani, "On quadruple systems," *Canadian Journal of Mathematics* **12** (1960), 145–157,
  DOI: `10.4153/cjm-1960-013-3`.
- T. Beth, D. Jungnickel, and H. Lenz, *Design Theory*, 2nd ed., Cambridge University Press,
  Cambridge, 1999, DOI: `10.1017/cbo9780511549533`.
- C. J. Colbourn and J. H. Dinitz (eds.), *Handbook of Combinatorial Designs*, 2nd ed., Chapman
  & Hall/CRC, Boca Raton, FL, 2006, DOI: `10.1201/9781420010541`.
-/

public section

namespace PaperLib.BlockDesign

open Finset

/-! ### Section 1: Steiner Divisibility Set `𝒟(k, t)` -/

section SteinerDivisibility

/-- The Steiner divisibility set `𝒟(k, t)` of natural-number orders `v` satisfying the necessary
arithmetic conditions `IsTDesignAdmissible t v k 1` for a `t`-`(v, k, 1)`-design. -/
@[expose] def steinerDivisibilitySet (k t : ℕ) : Set ℕ :=
  {v : ℕ | IsTDesignAdmissible t v k 1}

/-- Definitional unfolding of `PaperLib.BlockDesign.steinerDivisibilitySet`. -/
lemma steinerDivisibilitySet_def (k t : ℕ) :
    steinerDivisibilitySet k t = {v : ℕ | IsTDesignAdmissible t v k 1} :=
  rfl

/-- Equivalence between membership in `PaperLib.BlockDesign.steinerDivisibilitySet k t` and
`PaperLib.BlockDesign.IsTDesignAdmissible t v k 1`. -/
lemma mem_steinerDivisibilitySet_iff_isTDesignAdmissible {k t v : ℕ} :
    v ∈ steinerDivisibilitySet k t ↔ IsTDesignAdmissible t v k 1 :=
  Iff.rfl

/-- Characterization of membership in `PaperLib.BlockDesign.steinerDivisibilitySet k t` in
terms of parameter bounds and binomial divisibilities. -/
@[grind =]
lemma mem_steinerDivisibilitySet_iff {k t v : ℕ} :
    v ∈ steinerDivisibilitySet k t ↔
      t ≤ k ∧ k ≤ v ∧ ∀ h < t, (k - h).choose (t - h) ∣ (v - h).choose (t - h) := by
  simp [mem_steinerDivisibilitySet_iff_isTDesignAdmissible, isTDesignAdmissible_iff]

/-- Decidability of membership in `PaperLib.BlockDesign.steinerDivisibilitySet k t`. -/
instance instDecidableMemSteinerDivisibilitySet (k t v : ℕ) :
    Decidable (v ∈ steinerDivisibilitySet k t) :=
  inferInstanceAs (Decidable (IsTDesignAdmissible t v k 1))

/-- Every order in `PaperLib.BlockDesign.steinerExceptionalSet k t` belongs to
`PaperLib.BlockDesign.steinerDivisibilitySet k t`. -/
theorem steinerExceptionalSet_subset_steinerDivisibilitySet (k t : ℕ) :
    steinerExceptionalSet k t ⊆ steinerDivisibilitySet k t :=
  steinerExceptionalSet_subset_admissible k t

/-- Every order of the form `m * k.factorial + k` belongs to
`PaperLib.BlockDesign.steinerDivisibilitySet k t` whenever `t ≤ k`. -/
theorem mul_factorial_add_mem_steinerDivisibilitySet {k t : ℕ} (htk : t ≤ k) (m : ℕ) :
    m * k.factorial + k ∈ steinerDivisibilitySet k t :=
  isTDesignAdmissible_mul_factorial_add htk le_rfl m

/-- Whenever `t ≤ k`, the Steiner divisibility set
`PaperLib.BlockDesign.steinerDivisibilitySet k t` is infinite. -/
theorem infinite_steinerDivisibilitySet {k t : ℕ} (htk : t ≤ k) :
    (steinerDivisibilitySet k t).Infinite :=
  infinite_setOf_isTDesignAdmissible htk le_rfl

/-- At `t = 0`, `PaperLib.BlockDesign.steinerDivisibilitySet k 0` consists of all `v ≥ k`. -/
@[simp]
theorem steinerDivisibilitySet_zero (k : ℕ) : steinerDivisibilitySet k 0 = Set.Ici k := by
  ext v
  rw [Set.mem_Ici, mem_steinerDivisibilitySet_iff_isTDesignAdmissible, isTDesignAdmissible_zero]
  simp

/-- At `t = 1`, `v ∈ steinerDivisibilitySet k 1` holds iff `1 ≤ k`, `k ≤ v`, and `k ∣ v`. -/
theorem mem_steinerDivisibilitySet_one_iff {k v : ℕ} :
    v ∈ steinerDivisibilitySet k 1 ↔ 1 ≤ k ∧ k ≤ v ∧ k ∣ v := by
  rw [mem_steinerDivisibilitySet_iff_isTDesignAdmissible, isTDesignAdmissible_one]
  simp

/-- At `t = k`, `v ∈ steinerDivisibilitySet k k` holds iff `k ≤ v`. -/
theorem mem_steinerDivisibilitySet_self_iff {k v : ℕ} :
    v ∈ steinerDivisibilitySet k k ↔ k ≤ v :=
  ⟨fun h ↦ h.block_le, fun h ↦ isTDesignAdmissible_self h le_rfl⟩

/-- Exact characterization of `𝒟(2, 1)`: positive even integers (`2 ≤ v ∧ Even v`). -/
theorem mem_steinerDivisibilitySet_two_one_iff {v : ℕ} :
    v ∈ steinerDivisibilitySet 2 1 ↔ 2 ≤ v ∧ Even v := by
  rw [mem_steinerDivisibilitySet_one_iff, even_iff_two_dvd]
  exact ⟨fun ⟨_, h2v, he⟩ ↦ ⟨h2v, he⟩, fun ⟨h2v, he⟩ ↦ ⟨by decide, h2v, he⟩⟩

/-- Exact characterization of `𝒟(3, 2)` (Steiner triple admissible orders):
`3 ≤ v ∧ (v % 6 = 1 ∨ v % 6 = 3)`. -/
theorem mem_steinerDivisibilitySet_three_two_iff {v : ℕ} :
    v ∈ steinerDivisibilitySet 3 2 ↔ 3 ≤ v ∧ (v % 6 = 1 ∨ v % 6 = 3) := by
  rw [mem_steinerDivisibilitySet_iff_isTDesignAdmissible, isTDesignAdmissible_two_three_one_iff,
    SteinerTriple.isAdmissibleOrder_iff]

/-- Exact characterization of `𝒟(4, 3)` (Steiner quadruple admissible orders):
`4 ≤ v ∧ (v % 6 = 2 ∨ v % 6 = 4)`. -/
theorem mem_steinerDivisibilitySet_four_three_iff {v : ℕ} :
    v ∈ steinerDivisibilitySet 4 3 ↔ 4 ≤ v ∧ (v % 6 = 2 ∨ v % 6 = 4) :=
  isTDesignAdmissible_three_four_one_iff

/-- Closure of `𝒟(4, 3)` under doubling `v ↦ 2 * v` (exchanging the residue classes `2` and `4`
modulo `6`). -/
theorem two_mul_mem_steinerDivisibilitySet_four_three {v : ℕ}
    (hv : v ∈ steinerDivisibilitySet 4 3) :
    2 * v ∈ steinerDivisibilitySet 4 3 := by
  rw [mem_steinerDivisibilitySet_four_three_iff] at hv ⊢
  omega

/-- Every power of two `2 ^ k` with `2 ≤ k` lies in `𝒟(4, 3)`. -/
theorem two_pow_mem_steinerDivisibilitySet_four_three {k : ℕ} (hk : 2 ≤ k) :
    2 ^ k ∈ steinerDivisibilitySet 4 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by ring
    rw [hpow]
    exact two_mul_mem_steinerDivisibilitySet_four_three (ih (by omega))

end SteinerDivisibility

/-! ### Section 2: Steiner Quadruple Systems, Counting, Derived STS, and Obstructions -/

section IsSteinerQuadruple

variable {V W : Type*}

/-- A finite block family `B : Finset (Finset V)` is a *Steiner quadruple system*
(`PaperLib.BlockDesign.IsSteinerQuadruple v`) if it is a `3`-`(v, 4, 1)`-design on `V`:
`Fintype.card V = v`, every block in `B` has cardinality `4`, and every `3`-element subset of `V`
lies in a unique block of `B`. -/
@[expose] def IsSteinerQuadruple [Fintype V] (v : ℕ) (B : Finset (Finset V)) : Prop :=
  B.IsTDesign 3 v 4 1

/-- Definitional unfolding of `PaperLib.BlockDesign.IsSteinerQuadruple` as a `3`-`(v, 4, 1)`-design
without requiring `[DecidableEq V]`. -/
lemma isSteinerQuadruple_def [Fintype V] (v : ℕ) (B : Finset (Finset V)) :
    IsSteinerQuadruple v B ↔ B.IsTDesign 3 v 4 1 :=
  Iff.rfl

/-- Explicit characterization of `PaperLib.BlockDesign.IsSteinerQuadruple` using
`[DecidableEq V]`. -/
@[grind =]
lemma isSteinerQuadruple_iff [Fintype V] [DecidableEq V] {v : ℕ} {B : Finset (Finset V)} :
    IsSteinerQuadruple v B ↔
      Fintype.card V = v ∧ (∀ β ∈ B, #β = 4) ∧
        ∀ T : Finset V, #T = 3 → #(B.filter (T ⊆ ·)) = 1 := by
  rw [isSteinerQuadruple_def, isTDesign_iff]
  exact ⟨fun ⟨hV, _, hk, hT⟩ ↦ ⟨hV, hk, hT⟩, fun ⟨hV, hk, hT⟩ ↦ ⟨hV, Nat.one_pos, hk, hT⟩⟩

/-- Every Steiner quadruple system `SQS(v)` is a `3`-`(v, 4, 1)`-design. -/
lemma IsSteinerQuadruple.isTDesign [Fintype V] {v : ℕ} {B : Finset (Finset V)}
    (hB : IsSteinerQuadruple v B) : B.IsTDesign 3 v 4 1 :=
  hB

/-- The point ground type of a Steiner quadruple system `SQS(v)` has cardinality `v`. -/
lemma IsSteinerQuadruple.card_ground [Fintype V] {v : ℕ} {B : Finset (Finset V)}
    (hB : IsSteinerQuadruple v B) : Fintype.card V = v :=
  hB.1

/-- Every block in a Steiner quadruple system has cardinality `4`. -/
lemma IsSteinerQuadruple.card_block [Fintype V] {v : ℕ} {B : Finset (Finset V)}
    (hB : IsSteinerQuadruple v B) {β : Finset V} (hβ : β ∈ B) : #β = 4 :=
  hB.2.2.1 β hβ

/-- Every `3`-element subset `T ⊆ V` lies in a unique block of a Steiner quadruple system. -/
lemma IsSteinerQuadruple.card_filter_subset_eq [Fintype V] [DecidableEq V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) {T : Finset V} (hT : #T = 3) :
    #(B.filter (T ⊆ ·)) = 1 :=
  IsTDesign.card_filter_subset_eq hB hT

/-- Any two blocks of a Steiner quadruple system sharing three distinct points are equal. -/
lemma IsSteinerQuadruple.eq_of_mem_of_mem [Fintype V] {v : ℕ} {B : Finset (Finset V)}
    (hB : IsSteinerQuadruple v B) {β₁ β₂ : Finset V} (hβ₁ : β₁ ∈ B) (hβ₂ : β₂ ∈ B)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx₁ : x ∈ β₁) (hy₁ : y ∈ β₁) (hz₁ : z ∈ β₁)
    (hx₂ : x ∈ β₂) (hy₂ : y ∈ β₂) (hz₂ : z ∈ β₂) :
    β₁ = β₂ := by
  classical
  have hT : #({x, y, z} : Finset V) = 3 := by
    rw [card_insert_of_notMem, card_pair hyz]
    simp [hxy, hxz]
  obtain ⟨β₀, hβ₀⟩ := card_eq_one.mp (hB.card_filter_subset_eq hT)
  have h1 : β₁ ∈ B.filter ({x, y, z} ⊆ ·) := by
    rw [mem_filter, insert_subset_iff, insert_subset_iff, singleton_subset_iff]
    exact ⟨hβ₁, hx₁, hy₁, hz₁⟩
  have h2 : β₂ ∈ B.filter ({x, y, z} ⊆ ·) := by
    rw [mem_filter, insert_subset_iff, insert_subset_iff, singleton_subset_iff]
    exact ⟨hβ₂, hx₂, hy₂, hz₂⟩
  rw [hβ₀, mem_singleton] at h1 h2
  exact h1.trans h2.symm

/-- Every triple of pairwise distinct points `x, y, z : V` lies in a unique block of a Steiner
quadruple system. -/
theorem IsSteinerQuadruple.existsUnique_block [Fintype V] {v : ℕ} {B : Finset (Finset V)}
    (hB : IsSteinerQuadruple v B) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃! β : Finset V, β ∈ B ∧ x ∈ β ∧ y ∈ β ∧ z ∈ β := by
  classical
  have hT : #({x, y, z} : Finset V) = 3 := by
    rw [card_insert_of_notMem, card_pair hyz]
    simp [hxy, hxz]
  obtain ⟨β₀, hβ₀⟩ := card_eq_one.mp (hB.card_filter_subset_eq hT)
  have hmem : β₀ ∈ B.filter ({x, y, z} ⊆ ·) := hβ₀ ▸ mem_singleton_self β₀
  rw [mem_filter, insert_subset_iff, insert_subset_iff, singleton_subset_iff] at hmem
  refine ⟨β₀, hmem, fun β ⟨hβ, hx, hy, hz⟩ ↦ ?_⟩
  exact hB.eq_of_mem_of_mem hβ hmem.1 hxy hxz hyz hx hy hz hmem.2.1 hmem.2.2.1 hmem.2.2.2

/-- Pointwise triple characterization of `PaperLib.BlockDesign.IsSteinerQuadruple`. -/
theorem isSteinerQuadruple_iff_existsUnique_block [Fintype V] {v : ℕ} {B : Finset (Finset V)} :
    IsSteinerQuadruple v B ↔
      Fintype.card V = v ∧ (∀ β ∈ B, #β = 4) ∧
        ∀ ⦃x y z : V⦄, x ≠ y → x ≠ z → y ≠ z →
          ∃! β : Finset V, β ∈ B ∧ x ∈ β ∧ y ∈ β ∧ z ∈ β := by
  classical
  refine ⟨fun hB ↦ ⟨hB.card_ground, fun _ hβ ↦ hB.card_block hβ,
    fun _ _ _ hxy hxz hyz ↦ hB.existsUnique_block hxy hxz hyz⟩, ?_⟩
  rintro ⟨hV, hk, huniq⟩
  rw [isSteinerQuadruple_iff]
  refine ⟨hV, hk, fun T hT ↦ ?_⟩
  rw [card_eq_three] at hT
  rcases hT with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  obtain ⟨β₀, ⟨hβ₀, hx₀, hy₀, hz₀⟩, hunique⟩ := huniq hxy hxz hyz
  refine card_eq_one.mpr ⟨β₀, eq_singleton_iff_unique_mem.mpr ⟨?_, fun β hβ ↦ ?_⟩⟩
  · rw [mem_filter, insert_subset_iff, insert_subset_iff, singleton_subset_iff]
    exact ⟨hβ₀, hx₀, hy₀, hz₀⟩
  · rw [mem_filter, insert_subset_iff, insert_subset_iff, singleton_subset_iff] at hβ
    exact hunique β hβ

/-- Any Steiner quadruple system of order `v ≥ 3` has a nonempty block family. -/
lemma IsSteinerQuadruple.nonempty_of_three_le [Fintype V] {v : ℕ} {B : Finset (Finset V)}
    (hB : IsSteinerQuadruple v B) (hv : 3 ≤ v) : B.Nonempty :=
  hB.nonempty hv

/-- Any Steiner quadruple system of order `v ≥ 3` satisfies `4 ≤ v`. -/
lemma IsSteinerQuadruple.four_le_of_three_le [Fintype V] {v : ℕ} {B : Finset (Finset V)}
    (hB : IsSteinerQuadruple v B) (hv : 3 ≤ v) : 4 ≤ v :=
  (hB.le_of_isTDesign hv).2

/-- Any nonempty Steiner quadruple system satisfies `4 ≤ v`. -/
lemma IsSteinerQuadruple.four_le_of_nonempty [Fintype V] {v : ℕ} {B : Finset (Finset V)}
    (hB : IsSteinerQuadruple v B) (hne : B.Nonempty) : 4 ≤ v := by
  obtain ⟨β, hβ⟩ := hne
  have hcard : #(univ : Finset V) = v := by simp [hB.card_ground]
  exact hB.card_block hβ ▸ hcard ▸ card_le_card (subset_univ β)

/-- The empty block family `∅` is a Steiner quadruple system of order `v` iff `v < 3` (given
`Fintype.card V = v`). -/
theorem isSteinerQuadruple_empty_iff [Fintype V] {v : ℕ} (hV : Fintype.card V = v) :
    IsSteinerQuadruple v (∅ : Finset (Finset V)) ↔ v < 3 := by
  classical
  refine ⟨fun h ↦ ?_, fun hv ↦ ?_⟩
  · by_contra hge
    exact not_nonempty_empty (h.nonempty_of_three_le (Nat.le_of_not_lt hge))
  · rw [isSteinerQuadruple_iff]
    refine ⟨hV, fun _ hβ ↦ False.elim (notMem_empty _ hβ), fun T hT ↦ ?_⟩
    have hle : #T ≤ Fintype.card V := card_le_univ T
    omega

/-- Transporting a Steiner quadruple system along an equivalence `e : V ≃ W` via
`Finset.mapEmbedding` yields a Steiner quadruple system on `W`. -/
lemma isSteinerQuadruple_map [Fintype V] [Fintype W] (e : V ≃ W) {v : ℕ}
    {B : Finset (Finset V)} (h : IsSteinerQuadruple v B) :
    IsSteinerQuadruple v (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) :=
  e.isTDesign_map h

/-- Transporting a block family along `e : V ≃ W` via `Finset.mapEmbedding` preserves and reflects
`PaperLib.BlockDesign.IsSteinerQuadruple`. -/
@[simp, grind =]
theorem isSteinerQuadruple_map_iff [Fintype V] [Fintype W] (e : V ≃ W) {v : ℕ}
    {B : Finset (Finset V)} :
    IsSteinerQuadruple v (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) ↔
      IsSteinerQuadruple v B :=
  e.isTDesign_map_iff

/-- Transporting a Steiner quadruple system along `e : V ≃ W` via `Finset.image` yields a Steiner
quadruple system on `W`. -/
lemma isSteinerQuadruple_image [Fintype V] [Fintype W] [DecidableEq W] (e : V ≃ W)
    {v : ℕ} {B : Finset (Finset V)} (h : IsSteinerQuadruple v B) :
    IsSteinerQuadruple v (B.image (fun β ↦ β.map e.toEmbedding)) :=
  e.isTDesign_image h

/-- Transporting a block family along `e : V ≃ W` via `Finset.image` preserves and reflects
`PaperLib.BlockDesign.IsSteinerQuadruple`. -/
theorem isSteinerQuadruple_image_iff [Fintype V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) {v : ℕ} {B : Finset (Finset V)} :
    IsSteinerQuadruple v (B.image (fun β ↦ β.map e.toEmbedding)) ↔ IsSteinerQuadruple v B :=
  e.isTDesign_image_iff

/-- Existence of a Steiner quadruple system transfers between any finite type `V` of cardinality `v`
and `Fin v`. -/
theorem exists_isSteinerQuadruple_iff_fin [Fintype V] {v : ℕ} (hV : Fintype.card V = v) :
    (∃ B : Finset (Finset V), IsSteinerQuadruple v B) ↔
      ∃ B : Finset (Finset (Fin v)), IsSteinerQuadruple v B :=
  exists_isTDesign_iff_fin hV

/-- Existence of a nonempty Steiner quadruple system transfers between any finite type `V` of
cardinality `v` and `Fin v`. -/
theorem exists_nonempty_isSteinerQuadruple_iff_fin [Fintype V] {v : ℕ}
    (hV : Fintype.card V = v) :
    (∃ B : Finset (Finset V), B.Nonempty ∧ IsSteinerQuadruple v B) ↔
      ∃ B : Finset (Finset (Fin v)), B.Nonempty ∧ IsSteinerQuadruple v B :=
  exists_nonempty_isTDesign_iff_fin hV

/-- In a Steiner quadruple system `SQS(v)`, every pair of distinct points `x ≠ y` lies in `r₂`
blocks with `r₂ * 2 = v - 2`. -/
theorem IsSteinerQuadruple.card_filter_pair_mul_two_eq [Fintype V] [DecidableEq V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) {x y : V} (hxy : x ≠ y) :
    #(B.filter ({x, y} ⊆ ·)) * 2 = v - 2 := by
  simpa using hB.card_filter_subset_mul_choose_eq (card_pair hxy) (by decide)

/-- In a Steiner quadruple system `SQS(v)`, every pair of distinct points `x ≠ y` lies in
`(v - 2) / 2` blocks. -/
theorem IsSteinerQuadruple.card_filter_pair_eq [Fintype V] [DecidableEq V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) {x y : V} (hxy : x ≠ y) :
    #(B.filter ({x, y} ⊆ ·)) = (v - 2) / 2 := by
  have h := hB.card_filter_pair_mul_two_eq hxy
  omega

/-- Point-degree identity in a Steiner quadruple system `SQS(v)`: for every point `p : V`,
`#(B.filter (p ∈ ·)) * 3 = (v - 1).choose 2`. -/
theorem IsSteinerQuadruple.card_filter_mem_mul_three_eq [Fintype V] [DecidableEq V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) (p : V) :
    #(B.filter (p ∈ ·)) * 3 = (v - 1).choose 2 := by
  simpa using hB.card_filter_mem_mul_eq (by decide) p

/-- Product form of the point-degree identity in `SQS(v)`:
`6 * #(B.filter (p ∈ ·)) = (v - 1) * (v - 2)`. -/
theorem IsSteinerQuadruple.six_mul_card_filter_mem_eq [Fintype V] [DecidableEq V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) (p : V) :
    6 * #(B.filter (p ∈ ·)) = (v - 1) * (v - 2) := by
  have h3 := hB.card_filter_mem_mul_three_eq p
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (v - 1) 2
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    mul_one] at hdesc
  have hsub : v - 1 - 1 = v - 2 := by omega
  rw [hsub] at hdesc
  calc 6 * #(B.filter (p ∈ ·))
      = 2 * (#(B.filter (p ∈ ·)) * 3) := by ring
    _ = 2 * (v - 1).choose 2 := by rw [h3]
    _ = (v - 1) * (v - 2) := by simpa [mul_comm] using hdesc.symm

/-- Exact point-degree formula in `SQS(v)`: `#(B.filter (p ∈ ·)) = (v - 1) * (v - 2) / 6`. -/
theorem IsSteinerQuadruple.card_filter_mem_eq [Fintype V] [DecidableEq V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) (p : V) :
    #(B.filter (p ∈ ·)) = (v - 1) * (v - 2) / 6 := by
  have h := hB.six_mul_card_filter_mem_eq p
  omega

/-- Downward `2`-design reduction: any Steiner quadruple system `SQS(v)` with `3 ≤ v` is a
`2`-`(v, 4, (v - 2) / 2)`-design. -/
theorem IsSteinerQuadruple.isTDesign_two [Fintype V] {v : ℕ} {B : Finset (Finset V)}
    (hB : IsSteinerQuadruple v B) (hv : 3 ≤ v) :
    B.IsTDesign 2 v 4 ((v - 2) / 2) := by
  simpa using hB.of_le (s := 2) (by decide) (by decide) (hB.four_le_of_three_le hv)

/-- Downward BIBD reduction: any Steiner quadruple system `SQS(v)` with `3 ≤ v` is a
`(v, 4, (v - 2) / 2)`-BIBD. -/
theorem IsSteinerQuadruple.isBIBD [Fintype V] {v : ℕ} {B : Finset (Finset V)}
    (hB : IsSteinerQuadruple v B) (hv : 3 ≤ v) :
    B.IsBIBD v 4 ((v - 2) / 2) :=
  hB.isTDesign_two hv

private lemma choose_two_sub_one_div_three (v : ℕ) :
    (v - 1).choose 2 / 3 = (v - 1) * (v - 2) / 6 := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (v - 1) 2
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    mul_one] at hdesc
  have h2fac : (2 : ℕ).factorial = 2 := by decide
  have hsub : v - 1 - 1 = v - 2 := by omega
  rw [h2fac, hsub, mul_comm (v - 2) (v - 1)] at hdesc
  omega

/-- Downward `1`-design reduction: any Steiner quadruple system `SQS(v)` with `3 ≤ v` is a
`1`-`(v, 4, (v - 1) * (v - 2) / 6)`-design. -/
theorem IsSteinerQuadruple.isTDesign_one [Fintype V] {v : ℕ} {B : Finset (Finset V)}
    (hB : IsSteinerQuadruple v B) (hv : 3 ≤ v) :
    B.IsTDesign 1 v 4 ((v - 1) * (v - 2) / 6) := by
  have h1 := hB.isTDesign.isTDesign_one (by decide) (by decide) (hB.four_le_of_three_le hv)
  have heq : 1 * (v - 1).choose 2 / (4 - 1).choose 2 = (v - 1) * (v - 2) / 6 := by
    have hc32 : (4 - 1 : ℕ).choose 2 = 3 := by decide
    rw [hc32, one_mul, choose_two_sub_one_div_three]
  rwa [heq] at h1

/-- Exact block-count equation for any Steiner quadruple system `SQS(v)`:
`24 * #B = v * (v - 1) * (v - 2)`. -/
theorem IsSteinerQuadruple.twentyFour_mul_card_eq [Fintype V] {v : ℕ} {B : Finset (Finset V)}
    (hB : IsSteinerQuadruple v B) :
    24 * #B = v * (v - 1) * (v - 2) := by
  have h4 := hB.isTDesign.card_mul_choose_eq
  have hc43 : (4 : ℕ).choose 3 = 4 := by decide
  rw [hc43, one_mul] at h4
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose v 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hdesc
  have h3fac : (3 : ℕ).factorial = 6 := by decide
  rw [h3fac] at hdesc
  calc 24 * #B = 6 * (#B * 4) := by ring
    _ = 6 * v.choose 3 := by rw [h4]
    _ = (v - 2) * ((v - 1) * v) := hdesc.symm
    _ = v * (v - 1) * (v - 2) := by ring

/-- Exact block-count formula for any Steiner quadruple system `SQS(v)`:
`#B = v * (v - 1) * (v - 2) / 24`. -/
theorem IsSteinerQuadruple.card_blocks_eq [Fintype V] {v : ℕ} {B : Finset (Finset V)}
    (hB : IsSteinerQuadruple v B) :
    #B = v * (v - 1) * (v - 2) / 24 := by
  have h := hB.twentyFour_mul_card_eq
  omega

/-- Derived block family at a point `p : V` inside `V`: blocks of `B` containing `p` with `p`
erased. -/
@[expose] def sqsDerivedBlocks [DecidableEq V] (B : Finset (Finset V)) (p : V) :
    Finset (Finset V) :=
  (B.filter (p ∈ ·)).image (·.erase p)

/-- Definitional unfolding of `PaperLib.BlockDesign.sqsDerivedBlocks`. -/
lemma sqsDerivedBlocks_def [DecidableEq V] (B : Finset (Finset V)) (p : V) :
    sqsDerivedBlocks B p = (B.filter (p ∈ ·)).image (·.erase p) :=
  rfl

/-- Membership characterization for `PaperLib.BlockDesign.sqsDerivedBlocks`. -/
@[grind =]
lemma mem_sqsDerivedBlocks_iff [DecidableEq V] {B : Finset (Finset V)} {p : V} {γ : Finset V} :
    γ ∈ sqsDerivedBlocks B p ↔ ∃ β ∈ B, p ∈ β ∧ β.erase p = γ := by
  simp only [sqsDerivedBlocks_def, mem_image, mem_filter]
  exact ⟨fun ⟨β, ⟨hβ, hp⟩, hγ⟩ ↦ ⟨β, hβ, hp, hγ⟩,
    fun ⟨β, hβ, hp, hγ⟩ ↦ ⟨β, ⟨hβ, hp⟩, hγ⟩⟩

/-- Derived block family at a point `p : V` restricted to the subtype `{x : V // x ≠ p}`. -/
@[expose] def sqsDerivedSubtypeBlocks [DecidableEq V] (B : Finset (Finset V)) (p : V) :
    Finset (Finset {x : V // x ≠ p}) :=
  (B.filter (p ∈ ·)).image (fun β ↦ β.subtype (· ≠ p))

/-- Definitional unfolding of `PaperLib.BlockDesign.sqsDerivedSubtypeBlocks`. -/
lemma sqsDerivedSubtypeBlocks_def [DecidableEq V] (B : Finset (Finset V)) (p : V) :
    sqsDerivedSubtypeBlocks B p = (B.filter (p ∈ ·)).image (fun β ↦ β.subtype (· ≠ p)) :=
  rfl

/-- Membership characterization for `PaperLib.BlockDesign.sqsDerivedSubtypeBlocks`. -/
@[grind =]
lemma mem_sqsDerivedSubtypeBlocks_iff [DecidableEq V] {B : Finset (Finset V)} {p : V}
    {γ : Finset {x : V // x ≠ p}} :
    γ ∈ sqsDerivedSubtypeBlocks B p ↔ ∃ β ∈ B, p ∈ β ∧ β.subtype (· ≠ p) = γ := by
  simp only [sqsDerivedSubtypeBlocks_def, mem_image, mem_filter]
  exact ⟨fun ⟨β, ⟨hβ, hp⟩, hγ⟩ ↦ ⟨β, hβ, hp, hγ⟩,
    fun ⟨β, hβ, hp, hγ⟩ ↦ ⟨β, ⟨hβ, hp⟩, hγ⟩⟩

/-- Pushing `PaperLib.BlockDesign.sqsDerivedSubtypeBlocks B p` into `V` along the subtype
embedding recovers `PaperLib.BlockDesign.sqsDerivedBlocks B p`. -/
theorem map_subtype_sqsDerivedSubtypeBlocks [DecidableEq V] (B : Finset (Finset V)) (p : V) :
    (sqsDerivedSubtypeBlocks B p).map
      (Finset.mapEmbedding (Function.Embedding.subtype (· ≠ p))).toEmbedding =
        sqsDerivedBlocks B p := by
  ext γ
  simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
    mem_sqsDerivedSubtypeBlocks_iff, mem_sqsDerivedBlocks_iff]
  constructor
  · rintro ⟨γ₀, ⟨β, hβ, hp, rfl⟩, rfl⟩
    refine ⟨β, hβ, hp, ?_⟩
    rw [subtype_map, filter_ne']
  · rintro ⟨β, hβ, hp, rfl⟩
    refine ⟨β.subtype (· ≠ p), ⟨β, hβ, hp, rfl⟩, ?_⟩
    rw [subtype_map, filter_ne']

/-- Every block of `PaperLib.BlockDesign.sqsDerivedBlocks B p` avoids `p`. -/
lemma notMem_of_mem_sqsDerivedBlocks [DecidableEq V] {B : Finset (Finset V)} {p : V}
    {γ : Finset V} (hγ : γ ∈ sqsDerivedBlocks B p) : p ∉ γ := by
  rcases mem_sqsDerivedBlocks_iff.mp hγ with ⟨_, _, _, rfl⟩
  exact notMem_erase p _

/-- Every block of `PaperLib.BlockDesign.sqsDerivedBlocks B p` in a Steiner quadruple system has
cardinality `3`. -/
lemma IsSteinerQuadruple.card_mem_sqsDerivedBlocks [Fintype V] [DecidableEq V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) {p : V} {γ : Finset V}
    (hγ : γ ∈ sqsDerivedBlocks B p) : #γ = 3 := by
  rcases mem_sqsDerivedBlocks_iff.mp hγ with ⟨β, hβ, hp, rfl⟩
  rw [card_erase_of_mem hp, hB.card_block hβ]

/-- Any two distinct points `x ≠ y` in `V \ {p}` belong to a unique block of
`PaperLib.BlockDesign.sqsDerivedBlocks B p`. -/
theorem IsSteinerQuadruple.existsUnique_mem_sqsDerivedBlocks [Fintype V] [DecidableEq V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) {p x y : V}
    (hx : x ≠ p) (hy : y ≠ p) (hxy : x ≠ y) :
    ∃! γ : Finset V, γ ∈ sqsDerivedBlocks B p ∧ x ∈ γ ∧ y ∈ γ := by
  obtain ⟨β, ⟨hβ, hpβ, hxβ, hyβ⟩, huniq⟩ := hB.existsUnique_block hx.symm hy.symm hxy
  refine ⟨β.erase p, ⟨mem_sqsDerivedBlocks_iff.mpr ⟨β, hβ, hpβ, rfl⟩,
    mem_erase.mpr ⟨hx, hxβ⟩, mem_erase.mpr ⟨hy, hyβ⟩⟩, ?_⟩
  rintro γ ⟨hγ, hxγ, hyγ⟩
  rcases mem_sqsDerivedBlocks_iff.mp hγ with ⟨β', hβ', hpβ', rfl⟩
  rw [mem_erase] at hxγ hyγ
  have hEq := huniq β' ⟨hβ', hpβ', hxγ.2, hyγ.2⟩
  rw [hEq]

private lemma card_subtype_ne [Fintype V] [DecidableEq V] (p : V) :
    Fintype.card {x : V // x ≠ p} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ p), card_univ]

/-- **Derived Steiner triple system at a point**: for any Steiner quadruple system `B` on `V` and
any point `p : V`, `PaperLib.BlockDesign.sqsDerivedSubtypeBlocks B p` is a Steiner triple design on
`{x : V // x ≠ p}`. -/
theorem IsSteinerQuadruple.isSteinerTriple_sqsDerivedSubtypeBlocks [Fintype V] [DecidableEq V]
    {v : ℕ} {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) (p : V) :
    IsSteinerTriple (sqsDerivedSubtypeBlocks B p) where
  card_eq_three γ hγ := by
    rcases mem_sqsDerivedSubtypeBlocks_iff.mp hγ with ⟨β, hβ, hp, rfl⟩
    rw [← card_map (Function.Embedding.subtype (· ≠ p)), subtype_map, filter_ne',
      card_erase_of_mem hp, hB.card_block hβ]
  existsUnique_block {x y} hxy := by
    have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    obtain ⟨β, ⟨hβ, hpβ, hxβ, hyβ⟩, huniq⟩ := hB.existsUnique_block x.2.symm y.2.symm hxy'
    refine ⟨β.subtype (· ≠ p), ⟨mem_sqsDerivedSubtypeBlocks_iff.mpr ⟨β, hβ, hpβ, rfl⟩,
      mem_subtype.mpr hxβ, mem_subtype.mpr hyβ⟩, ?_⟩
    rintro γ ⟨hγ, hxγ, hyγ⟩
    rcases mem_sqsDerivedSubtypeBlocks_iff.mp hγ with ⟨β', hβ', hpβ', rfl⟩
    rw [mem_subtype] at hxγ hyγ
    rw [huniq β' ⟨hβ', hpβ', hxγ, hyγ⟩]

/-- The derived Steiner triple system `PaperLib.BlockDesign.sqsDerivedSubtypeBlocks B p` is a
`(v - 1, 3, 1)`-BIBD on `{x : V // x ≠ p}`. -/
theorem IsSteinerQuadruple.isBIBD_sqsDerivedSubtypeBlocks [Fintype V] [DecidableEq V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) (p : V) :
    (sqsDerivedSubtypeBlocks B p).IsBIBD (v - 1) 3 1 := by
  have := hB.isSteinerTriple_sqsDerivedSubtypeBlocks p
  have hcard : Fintype.card {x : V // x ≠ p} = v - 1 := by
    rw [card_subtype_ne, hB.card_ground]
  exact SteinerTriple.isSteinerTriple_and_card_eq_iff_isBIBD.mp ⟨inferInstance, hcard⟩

/-- Block count of `PaperLib.BlockDesign.sqsDerivedSubtypeBlocks B p`. -/
theorem IsSteinerQuadruple.card_sqsDerivedSubtypeBlocks [Fintype V] [DecidableEq V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) (p : V) :
    #(sqsDerivedSubtypeBlocks B p) = (v - 1) * (v - 2) / 6 := by
  have := hB.isSteinerTriple_sqsDerivedSubtypeBlocks p
  rw [SteinerTriple.card_blocks (sqsDerivedSubtypeBlocks B p), card_subtype_ne, hB.card_ground,
    choose_two_sub_one_div_three]

/-- Block count of `PaperLib.BlockDesign.sqsDerivedBlocks B p`. -/
theorem IsSteinerQuadruple.card_sqsDerivedBlocks [Fintype V] [DecidableEq V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) (p : V) :
    #(sqsDerivedBlocks B p) = (v - 1) * (v - 2) / 6 := by
  rw [← map_subtype_sqsDerivedSubtypeBlocks B p, card_map, hB.card_sqsDerivedSubtypeBlocks p]

/-- Every Steiner quadruple system `SQS(v)` with `3 ≤ v` satisfies
`IsTDesignAdmissible 3 v 4 1`. -/
theorem IsSteinerQuadruple.isTDesignAdmissible [Fintype V] {v : ℕ} {B : Finset (Finset V)}
    (hB : IsSteinerQuadruple v B) (hv : 3 ≤ v) : IsTDesignAdmissible 3 v 4 1 :=
  PaperLib.BlockDesign.IsTDesign.isTDesignAdmissible hB hv

/-- Every nonempty Steiner quadruple system satisfies `IsTDesignAdmissible 3 v 4 1`. -/
theorem IsSteinerQuadruple.isTDesignAdmissible_of_nonempty [Fintype V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) (hne : B.Nonempty) :
    IsTDesignAdmissible 3 v 4 1 :=
  PaperLib.BlockDesign.IsTDesign.isTDesignAdmissible_of_nonempty hB hne (by decide)

/-- Every Steiner quadruple system `SQS(v)` with `3 ≤ v` has `v ∈ steinerDivisibilitySet 4 3`. -/
theorem IsSteinerQuadruple.mem_steinerDivisibilitySet_of_three_le [Fintype V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) (hv : 3 ≤ v) :
    v ∈ steinerDivisibilitySet 4 3 :=
  hB.isTDesignAdmissible hv

/-- Every nonempty Steiner quadruple system has `v ∈ steinerDivisibilitySet 4 3`. -/
theorem IsSteinerQuadruple.mem_steinerDivisibilitySet_of_nonempty [Fintype V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) (hne : B.Nonempty) :
    v ∈ steinerDivisibilitySet 4 3 :=
  hB.isTDesignAdmissible_of_nonempty hne

/-- Necessary condition (Hanani 1960): every Steiner quadruple system `SQS(v)` with `3 ≤ v`
satisfies `4 ≤ v` and `v % 6 = 2 ∨ v % 6 = 4`. -/
theorem IsSteinerQuadruple.four_le_and_mod_six_of_three_le [Fintype V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) (hv : 3 ≤ v) :
    4 ≤ v ∧ (v % 6 = 2 ∨ v % 6 = 4) :=
  mem_steinerDivisibilitySet_four_three_iff.mp (hB.mem_steinerDivisibilitySet_of_three_le hv)

/-- Necessary condition for nonempty Steiner quadruple systems: `4 ≤ v` and
`v % 6 = 2 ∨ v % 6 = 4`. -/
theorem IsSteinerQuadruple.four_le_and_mod_six_of_nonempty [Fintype V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) (hne : B.Nonempty) :
    4 ≤ v ∧ (v % 6 = 2 ∨ v % 6 = 4) :=
  mem_steinerDivisibilitySet_four_three_iff.mp (hB.mem_steinerDivisibilitySet_of_nonempty hne)

/-- General nonexistence obstruction: if `3 ≤ v` and `v ∉ steinerDivisibilitySet 4 3`, no Steiner
quadruple system of order `v` exists on `V`. -/
theorem not_exists_isSteinerQuadruple_of_notMem [Fintype V] {v : ℕ} (hv : 3 ≤ v)
    (hnot : v ∉ steinerDivisibilitySet 4 3) :
    ¬ ∃ B : Finset (Finset V), IsSteinerQuadruple v B :=
  fun ⟨_, hB⟩ ↦ hnot (hB.mem_steinerDivisibilitySet_of_three_le hv)

/-- Nonexistence of `SQS(3)` on any finite type `V`. -/
theorem not_exists_isSteinerQuadruple_three [Fintype V] :
    ¬ ∃ B : Finset (Finset V), IsSteinerQuadruple 3 B :=
  fun ⟨_, hB⟩ ↦ by have := (hB.four_le_and_mod_six_of_three_le (by decide)).1; omega

/-- Nonexistence of `SQS(3)` on `Fin 3`. -/
theorem not_exists_isSteinerQuadruple_fin_three :
    ¬ ∃ B : Finset (Finset (Fin 3)), IsSteinerQuadruple 3 B :=
  not_exists_isSteinerQuadruple_three

/-- Nonexistence of `SQS(5)` on any finite type `V`. -/
theorem not_exists_isSteinerQuadruple_five [Fintype V] :
    ¬ ∃ B : Finset (Finset V), IsSteinerQuadruple 5 B :=
  not_exists_isSteinerQuadruple_of_notMem (by decide) (by decide)

/-- Nonexistence of `SQS(5)` on `Fin 5`. -/
theorem not_exists_isSteinerQuadruple_fin_five :
    ¬ ∃ B : Finset (Finset (Fin 5)), IsSteinerQuadruple 5 B :=
  not_exists_isSteinerQuadruple_five

/-- Nonexistence of `SQS(6)` on any finite type `V`. -/
theorem not_exists_isSteinerQuadruple_six [Fintype V] :
    ¬ ∃ B : Finset (Finset V), IsSteinerQuadruple 6 B :=
  not_exists_isSteinerQuadruple_of_notMem (by decide) (by decide)

/-- Nonexistence of `SQS(6)` on `Fin 6`. -/
theorem not_exists_isSteinerQuadruple_fin_six :
    ¬ ∃ B : Finset (Finset (Fin 6)), IsSteinerQuadruple 6 B :=
  not_exists_isSteinerQuadruple_six

/-- Nonexistence of `SQS(7)` on any finite type `V`. -/
theorem not_exists_isSteinerQuadruple_seven [Fintype V] :
    ¬ ∃ B : Finset (Finset V), IsSteinerQuadruple 7 B :=
  not_exists_isSteinerQuadruple_of_notMem (by decide) (by decide)

/-- Nonexistence of `SQS(7)` on `Fin 7`. -/
theorem not_exists_isSteinerQuadruple_fin_seven :
    ¬ ∃ B : Finset (Finset (Fin 7)), IsSteinerQuadruple 7 B :=
  not_exists_isSteinerQuadruple_seven

/-- Nonexistence of `SQS(9)` on any finite type `V`. -/
theorem not_exists_isSteinerQuadruple_nine [Fintype V] :
    ¬ ∃ B : Finset (Finset V), IsSteinerQuadruple 9 B :=
  not_exists_isSteinerQuadruple_of_notMem (by decide) (by decide)

/-- Nonexistence of `SQS(9)` on `Fin 9`. -/
theorem not_exists_isSteinerQuadruple_fin_nine :
    ¬ ∃ B : Finset (Finset (Fin 9)), IsSteinerQuadruple 9 B :=
  not_exists_isSteinerQuadruple_nine

/-- Nonexistence of `SQS(12)` on any finite type `V`. -/
theorem not_exists_isSteinerQuadruple_twelve [Fintype V] :
    ¬ ∃ B : Finset (Finset V), IsSteinerQuadruple 12 B :=
  not_exists_isSteinerQuadruple_of_notMem (by decide) (by decide)

/-- Nonexistence of `SQS(12)` on `Fin 12`. -/
theorem not_exists_isSteinerQuadruple_fin_twelve :
    ¬ ∃ B : Finset (Finset (Fin 12)), IsSteinerQuadruple 12 B :=
  not_exists_isSteinerQuadruple_twelve

end IsSteinerQuadruple

/-! ### Section 3: Order `4`, Affine Planes over `𝔽₂³` (Order `8`), and Hanani's Doubling -/

section BaseCasesAndDoubling

/-- **Order `4` base case**: the complete `4`-uniform family on `Fin 4` is an `SQS(4)`. -/
theorem isSteinerQuadruple_four_univ :
    IsSteinerQuadruple 4 ((univ : Finset (Fin 4)).powersetCard 4) := by
  rw [isSteinerQuadruple_def]
  simpa using isTDesign_powersetCard_univ (V := Fin 4) (t := 3) (k := 4) (by decide) (by decide)

/-- On any finite type `V` with `Fintype.card V = 4`, `(univ : Finset V).powersetCard 4` is an
`SQS(4)`. -/
theorem exists_isSteinerQuadruple_of_card_eq_four {V : Type*} [Fintype V]
    (hV : Fintype.card V = 4) :
    ∃ B : Finset (Finset V), IsSteinerQuadruple 4 B :=
  ⟨(univ : Finset V).powersetCard 4, by
    rw [isSteinerQuadruple_def]
    simpa [hV] using
      isTDesign_powersetCard_univ (V := V) (t := 3) (k := 4) (by decide) (hV ▸ le_rfl)⟩

/-- `4` does not lie in the canonical Steiner exceptional set `steinerExceptionalSet 4 3`. -/
theorem notMem_steinerExceptionalSet_four_three_four : 4 ∉ steinerExceptionalSet 4 3 := by
  rw [mem_steinerExceptionalSet_iff]
  exact fun ⟨_, hnot⟩ ↦ hnot ⟨(univ : Finset (Fin 4)).powersetCard 4, isSteinerQuadruple_four_univ⟩

private lemma f2_add_self (n : ℕ) (x : Fin n → ZMod 2) : x + x = 0 := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  ext i
  exact h (x i)

private lemma f2_add_eq_zero_iff (n : ℕ) (x y : Fin n → ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = x + (y + y) := by rw [f2_add_self, add_zero]
      _ = (x + y) + y := by rw [← add_assoc]
      _ = y := by rw [h, zero_add]
  · rintro rfl
    exact f2_add_self n x

private lemma sum_three_notMem (n : ℕ) {T : Finset (Fin n → ZMod 2)} (hT : #T = 3) :
    (∑ x ∈ T, x) ∉ T := by
  intro hmem
  have hcard : #(T.erase (∑ x ∈ T, x)) = 2 := by rw [card_erase_of_mem hmem, hT]
  obtain ⟨u, v, huv, heq⟩ := card_eq_two.mp hcard
  have hsum := add_sum_erase T (fun x ↦ x) hmem
  rw [heq, sum_pair huv] at hsum
  have hzero : u + v = 0 := by simpa using hsum
  exact huv ((f2_add_eq_zero_iff n u v).mp hzero)

/-- The family of `4`-point zero-sum affine `2`-planes `{x, y, z, x + y + z}` in `Fin n → ZMod 2`,
defined as all `4`-element subsets `β` with `∑ x ∈ β, x = 0`. -/
@[expose] def affineQuadrupleBlocks (n : ℕ) : Finset (Finset (Fin n → ZMod 2)) :=
  ((univ : Finset (Fin n → ZMod 2)).powersetCard 4).filter (fun β ↦ (∑ x ∈ β, x) = 0)

/-- Definitional unfolding of `PaperLib.BlockDesign.affineQuadrupleBlocks`. -/
lemma affineQuadrupleBlocks_def (n : ℕ) :
    affineQuadrupleBlocks n =
      ((univ : Finset (Fin n → ZMod 2)).powersetCard 4).filter (fun β ↦ (∑ x ∈ β, x) = 0) :=
  rfl

/-- Membership characterization for `PaperLib.BlockDesign.affineQuadrupleBlocks`. -/
@[grind =]
lemma mem_affineQuadrupleBlocks_iff {n : ℕ} {β : Finset (Fin n → ZMod 2)} :
    β ∈ affineQuadrupleBlocks n ↔ #β = 4 ∧ (∑ x ∈ β, x) = 0 := by
  simp [affineQuadrupleBlocks_def]

/-- Characterization of `PaperLib.BlockDesign.affineQuadrupleBlocks n` as the image of all
`3`-subsets `T` under `T ↦ insert (∑ x ∈ T, x) T` (equivalently `{x, y, z, x + y + z}` for every
`3`-subset `{x, y, z}`). -/
theorem affineQuadrupleBlocks_eq_image_powersetCard_three (n : ℕ) :
    affineQuadrupleBlocks n =
      ((univ : Finset (Fin n → ZMod 2)).powersetCard 3).image
        (fun T ↦ insert (∑ x ∈ T, x) T) := by
  ext β
  rw [mem_affineQuadrupleBlocks_iff, mem_image]
  constructor
  · rintro ⟨hcard, hsum⟩
    have hne : β.Nonempty := card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := hne
    refine ⟨β.erase w,
      mem_powersetCard.mpr ⟨subset_univ _, by rw [card_erase_of_mem hw, hcard]⟩, ?_⟩
    have hwsum : (∑ x ∈ β.erase w, x) = w := by
      have hadd := add_sum_erase β (fun x ↦ x) hw
      rw [hsum] at hadd
      exact (f2_add_eq_zero_iff n (∑ x ∈ β.erase w, x) w).mp
        (by rw [add_comm, hadd])
    rw [hwsum, insert_erase hw]
  · rintro ⟨T, hT, rfl⟩
    rw [mem_powersetCard] at hT
    have hnot : (∑ x ∈ T, x) ∉ T := sum_three_notMem n hT.2
    refine ⟨by rw [card_insert_of_notMem hnot, hT.2], ?_⟩
    rw [sum_insert hnot, f2_add_self]

/-- For any pairwise distinct `x, y, z : Fin n → ZMod 2`, `{x, y, z, x + y + z}` belongs to
`PaperLib.BlockDesign.affineQuadrupleBlocks n`. -/
theorem triple_add_mem_affineQuadrupleBlocks {n : ℕ} {x y z : Fin n → ZMod 2}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z, x + y + z} : Finset (Fin n → ZMod 2)) ∈ affineQuadrupleBlocks n := by
  have hT : #({x, y, z} : Finset (Fin n → ZMod 2)) = 3 := by
    rw [card_insert_of_notMem, card_pair hyz]
    simp [hxy, hxz]
  have hsum : (∑ p ∈ ({x, y, z} : Finset (Fin n → ZMod 2)), p) = x + y + z := by
    rw [sum_insert (by simp [hxy, hxz]), sum_pair hyz, add_assoc]
  have heq : ({x, y, z, x + y + z} : Finset (Fin n → ZMod 2)) =
      insert (∑ p ∈ ({x, y, z} : Finset (Fin n → ZMod 2)), p) {x, y, z} := by
    rw [hsum]
    ext p
    simp only [mem_insert, mem_singleton]
    tauto
  rw [heq, affineQuadrupleBlocks_eq_image_powersetCard_three]
  exact mem_image_of_mem _ (mem_powersetCard.mpr ⟨subset_univ _, hT⟩)

/-- For every `n : ℕ`, `PaperLib.BlockDesign.affineQuadrupleBlocks n` is a Steiner quadruple system
`SQS(2 ^ n)` on `Fin n → ZMod 2`. -/
theorem isSteinerQuadruple_affineQuadrupleBlocks (n : ℕ) :
    IsSteinerQuadruple (2 ^ n) (affineQuadrupleBlocks n) := by
  rw [isSteinerQuadruple_iff]
  refine ⟨by simp, fun β hβ ↦ (mem_affineQuadrupleBlocks_iff.mp hβ).1, fun T hT ↦ ?_⟩
  let w : Fin n → ZMod 2 := ∑ x ∈ T, x
  have hnot : w ∉ T := sum_three_notMem n hT
  have hmem : insert w T ∈ affineQuadrupleBlocks n := by
    rw [mem_affineQuadrupleBlocks_iff, card_insert_of_notMem hnot, hT, sum_insert hnot]
    exact ⟨rfl, f2_add_self n w⟩
  refine card_eq_one.mpr ⟨insert w T, eq_singleton_iff_unique_mem.mpr ⟨?_, fun γ hγ ↦ ?_⟩⟩
  · exact mem_filter.mpr ⟨hmem, subset_insert w T⟩
  · rw [mem_filter, mem_affineQuadrupleBlocks_iff] at hγ
    have hdiff_card : #(γ \ T) = 1 := by rw [card_sdiff_of_subset hγ.2, hγ.1.1, hT]
    obtain ⟨q, hq⟩ := card_eq_one.mp hdiff_card
    have hq_mem : q ∈ γ \ T := hq ▸ mem_singleton_self q
    rw [mem_sdiff] at hq_mem
    have hγ_eq : γ = insert q T := by
      ext x
      rw [mem_insert]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (fun h ↦ h ▸ hq_mem.1) (fun h ↦ hγ.2 h)⟩
      by_cases hxT : x ∈ T
      · exact Or.inr hxT
      · have : x ∈ γ \ T := mem_sdiff.mpr ⟨hx, hxT⟩
        rw [hq, mem_singleton] at this
        exact Or.inl this
    have hsum_q : q + w = 0 := by
      have h0 := hγ.1.2
      rwa [hγ_eq, sum_insert hq_mem.2] at h0
    have hqw : q = w := (f2_add_eq_zero_iff n q w).mp hsum_q
    rw [hγ_eq, hqw]

/-- Exact block count of `PaperLib.BlockDesign.affineQuadrupleBlocks n`. -/
theorem card_affineQuadrupleBlocks (n : ℕ) :
    #(affineQuadrupleBlocks n) = 2 ^ n * (2 ^ n - 1) * (2 ^ n - 2) / 24 :=
  (isSteinerQuadruple_affineQuadrupleBlocks n).card_blocks_eq

/-- Explicit `14`-block affine-plane Steiner quadruple system `SQS(8)` on `Fin 3 → ZMod 2`,
whose blocks are the `4`-point affine `2`-planes `{x, y, z, x + y + z}`. -/
@[expose] def sqsEightBlocks : Finset (Finset (Fin 3 → ZMod 2)) :=
  affineQuadrupleBlocks 3

/-- Definitional unfolding of `PaperLib.BlockDesign.sqsEightBlocks`. -/
lemma sqsEightBlocks_def : sqsEightBlocks = affineQuadrupleBlocks 3 := rfl

/-- **Order `8` base case**: `PaperLib.BlockDesign.sqsEightBlocks` is a Steiner quadruple system
`SQS(8)` on `Fin 3 → ZMod 2`. -/
theorem isSteinerQuadruple_sqsEightBlocks : IsSteinerQuadruple 8 sqsEightBlocks := by
  simpa [sqsEightBlocks_def] using isSteinerQuadruple_affineQuadrupleBlocks 3

/-- `PaperLib.BlockDesign.sqsEightBlocks` consists of `14` blocks. -/
@[simp, grind =]
theorem card_sqsEightBlocks : #sqsEightBlocks = 14 := by
  rw [sqsEightBlocks_def, card_affineQuadrupleBlocks]
  decide

/-- On any finite type `V` with `Fintype.card V = 8`, there exists a Steiner quadruple system
`SQS(8)`. -/
theorem exists_isSteinerQuadruple_of_card_eq_eight {V : Type*} [Fintype V]
    (hV : Fintype.card V = 8) :
    ∃ B : Finset (Finset V), IsSteinerQuadruple 8 B := by
  have hcard : Fintype.card (Fin 3 → ZMod 2) = Fintype.card V := by
    simp [hV]
  let e : (Fin 3 → ZMod 2) ≃ V := Fintype.equivOfCardEq hcard
  exact ⟨sqsEightBlocks.map (Finset.mapEmbedding e.toEmbedding).toEmbedding,
    isSteinerQuadruple_map e isSteinerQuadruple_sqsEightBlocks⟩

/-- `8` does not lie in `PaperLib.BlockDesign.steinerExceptionalSet 4 3`. -/
theorem notMem_steinerExceptionalSet_four_three_eight : 8 ∉ steinerExceptionalSet 4 3 := by
  rw [mem_steinerExceptionalSet_iff]
  exact fun ⟨_, hnot⟩ ↦
    hnot ((exists_isSteinerQuadruple_iff_fin (by simp : Fintype.card (Fin 3 → ZMod 2) = 8)).mp
      ⟨sqsEightBlocks, isSteinerQuadruple_sqsEightBlocks⟩)

section Doubling

variable {V : Type*}

/-- Vertical rectangles `{(x, 0), (x, 1), (y, 0), (y, 1)} = {x, y} ×ˢ univ` in `V × ZMod 2` for
`2`-subsets `{x, y} ⊆ V`. -/
@[expose] def sqsVerticalBlocks [Fintype V] [DecidableEq V] : Finset (Finset (V × ZMod 2)) :=
  ((univ : Finset V).powersetCard 2).image (· ×ˢ (univ : Finset (ZMod 2)))

/-- Definitional unfolding of `PaperLib.BlockDesign.sqsVerticalBlocks`. -/
lemma sqsVerticalBlocks_def [Fintype V] [DecidableEq V] :
    (sqsVerticalBlocks (V := V)) =
      ((univ : Finset V).powersetCard 2).image (· ×ˢ (univ : Finset (ZMod 2))) :=
  rfl

/-- Membership characterization for `PaperLib.BlockDesign.sqsVerticalBlocks`. -/
@[grind =]
lemma mem_sqsVerticalBlocks_iff [Fintype V] [DecidableEq V] {γ : Finset (V × ZMod 2)} :
    γ ∈ sqsVerticalBlocks ↔ ∃ E : Finset V, #E = 2 ∧ γ = E ×ˢ (univ : Finset (ZMod 2)) := by
  simp only [sqsVerticalBlocks_def, mem_image, mem_powersetCard, subset_univ, true_and]
  exact ⟨fun ⟨E, hE, hγ⟩ ↦ ⟨E, hE, hγ.symm⟩, fun ⟨E, hE, hγ⟩ ↦ ⟨E, hE, hγ.symm⟩⟩

/-- Even-parity lifts of blocks `β ∈ B` to `V × ZMod 2`: `4`-element subsets `γ ⊆ β ×ˢ univ`
projecting onto `β` (`γ.image Prod.fst = β`) with `∑ p ∈ γ, p.snd = 0` in `ZMod 2`. -/
@[expose] def sqsLiftBlocks [DecidableEq V] (B : Finset (Finset V)) :
    Finset (Finset (V × ZMod 2)) :=
  B.biUnion fun β ↦
    ((β ×ˢ (univ : Finset (ZMod 2))).powersetCard 4).filter
      (fun γ ↦ γ.image Prod.fst = β ∧ (∑ p ∈ γ, p.snd) = 0)

/-- Definitional unfolding of `PaperLib.BlockDesign.sqsLiftBlocks`. -/
lemma sqsLiftBlocks_def [DecidableEq V] (B : Finset (Finset V)) :
    sqsLiftBlocks B = B.biUnion fun β ↦
      ((β ×ˢ (univ : Finset (ZMod 2))).powersetCard 4).filter
        (fun γ ↦ γ.image Prod.fst = β ∧ (∑ p ∈ γ, p.snd) = 0) :=
  rfl

/-- Membership characterization for `PaperLib.BlockDesign.sqsLiftBlocks`. -/
@[grind =]
lemma mem_sqsLiftBlocks_iff [DecidableEq V] {B : Finset (Finset V)} {γ : Finset (V × ZMod 2)} :
    γ ∈ sqsLiftBlocks B ↔ #γ = 4 ∧ γ.image Prod.fst ∈ B ∧ (∑ p ∈ γ, p.snd) = 0 := by
  simp only [sqsLiftBlocks_def, mem_biUnion, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨β, hβ, ⟨_, hcard⟩, rfl, hsum⟩
    exact ⟨hcard, hβ, hsum⟩
  · rintro ⟨hcard, himg, hsum⟩
    refine ⟨γ.image Prod.fst, himg, ⟨fun p hp ↦ mem_product.mpr
      ⟨mem_image_of_mem _ hp, mem_univ _⟩, hcard⟩, rfl, hsum⟩

/-- **Hanani's doubling block family (`v ↦ 2 * v`)** on `V × ZMod 2`, obtained as the union of
vertical rectangles `PaperLib.BlockDesign.sqsVerticalBlocks` and even-parity block lifts
`PaperLib.BlockDesign.sqsLiftBlocks B`. -/
@[expose] def sqsDoubleBlocks [Fintype V] [DecidableEq V] (B : Finset (Finset V)) :
    Finset (Finset (V × ZMod 2)) :=
  sqsVerticalBlocks ∪ sqsLiftBlocks B

/-- Definitional unfolding of `PaperLib.BlockDesign.sqsDoubleBlocks`. -/
lemma sqsDoubleBlocks_def [Fintype V] [DecidableEq V] (B : Finset (Finset V)) :
    sqsDoubleBlocks B = sqsVerticalBlocks ∪ sqsLiftBlocks B :=
  rfl

/-- Membership characterization for `PaperLib.BlockDesign.sqsDoubleBlocks`. -/
@[grind =]
lemma mem_sqsDoubleBlocks_iff [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    {γ : Finset (V × ZMod 2)} :
    γ ∈ sqsDoubleBlocks B ↔
      (∃ E : Finset V, #E = 2 ∧ γ = E ×ˢ (univ : Finset (ZMod 2))) ∨
        (#γ = 4 ∧ γ.image Prod.fst ∈ B ∧ (∑ p ∈ γ, p.snd) = 0) := by
  rw [sqsDoubleBlocks_def, mem_union, mem_sqsVerticalBlocks_iff, mem_sqsLiftBlocks_iff]

/-- In a Steiner quadruple system `B`, the vertical rectangles and even-parity lifts are disjoint
families. -/
theorem disjoint_sqsVerticalBlocks_sqsLiftBlocks [Fintype V] [DecidableEq V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) :
    Disjoint (sqsVerticalBlocks (V := V)) (sqsLiftBlocks B) := by
  rw [disjoint_left]
  intro γ hvert hlift
  rcases mem_sqsVerticalBlocks_iff.mp hvert with ⟨E, hE, rfl⟩
  rcases mem_sqsLiftBlocks_iff.mp hlift with ⟨_, himg, _⟩
  rw [product_image_fst (univ_nonempty (α := ZMod 2))] at himg
  have h4 := hB.card_block himg
  omega

private lemma neg_eq_self_zmod2 (a : ZMod 2) : -a = a := by
  have h : ∀ x : ZMod 2, -x = x := by decide
  exact h a

private lemma add_eq_zero_iff_zmod2 (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, neg_eq_self_zmod2]

/-- **Hanani's Doubling Theorem (`v ↦ 2 * v`)**: for any Steiner quadruple system `B` of order `v`
on `V`, `PaperLib.BlockDesign.sqsDoubleBlocks B` is a Steiner quadruple system of order `2 * v` on
`V × ZMod 2`. -/
theorem IsSteinerQuadruple.isSteinerQuadruple_sqsDoubleBlocks [Fintype V] [DecidableEq V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) :
    IsSteinerQuadruple (2 * v) (sqsDoubleBlocks B) := by
  rw [isSteinerQuadruple_iff]
  refine ⟨by rw [Fintype.card_prod, hB.card_ground, ZMod.card, mul_comm], ?_, ?_⟩
  · intro γ hγ
    rcases mem_sqsDoubleBlocks_iff.mp hγ with ⟨E, hE, rfl⟩ | ⟨hcard, _, _⟩
    · rw [card_product, hE, card_univ, ZMod.card]
    · exact hcard
  · intro T hT
    set S : Finset V := T.image Prod.fst
    have hS_le : #S ≤ 3 := hT ▸ card_image_le
    have hT_sub : T ⊆ S ×ˢ (univ : Finset (ZMod 2)) := fun p hp ↦
      mem_product.mpr ⟨mem_image_of_mem _ hp, mem_univ _⟩
    have hcard_prod : 3 ≤ #S * 2 := by
      calc 3 = #T := hT.symm
        _ ≤ #(S ×ˢ (univ : Finset (ZMod 2))) := card_le_card hT_sub
        _ = #S * 2 := by rw [card_product, card_univ, ZMod.card]
    have hS_dich : #S = 2 ∨ #S = 3 := by omega
    rcases hS_dich with hS2 | hS3
    · refine card_eq_one.mpr ⟨S ×ˢ (univ : Finset (ZMod 2)),
        eq_singleton_iff_unique_mem.mpr ⟨?_, fun γ hγ ↦ ?_⟩⟩
      · exact mem_filter.mpr ⟨mem_sqsDoubleBlocks_iff.mpr (Or.inl ⟨S, hS2, rfl⟩), hT_sub⟩
      · rw [mem_filter, mem_sqsDoubleBlocks_iff] at hγ
        rcases hγ.1 with ⟨E, hE, rfl⟩ | ⟨hcard, himg, _⟩
        · have hSE : S ⊆ E := by
            have himg' := image_subset_image (f := Prod.fst) hγ.2
            rwa [product_image_fst (univ_nonempty (α := ZMod 2))] at himg'
          rw [eq_of_subset_of_card_le hSE (by omega)]
        · exfalso
          have hinjγ : (γ : Set (V × ZMod 2)).InjOn Prod.fst :=
            card_image_iff.mp ((hB.card_block himg).trans hcard.symm)
          have hST_eq : #S = #T := card_image_of_injOn (hinjγ.mono (coe_subset.mpr hγ.2))
          omega
    · obtain ⟨β, hβ⟩ := card_eq_one.mp (hB.card_filter_subset_eq hS3)
      have hβ_mem : β ∈ B.filter (S ⊆ ·) := hβ ▸ mem_singleton_self β
      rw [mem_filter] at hβ_mem
      have hdiff : #(β \ S) = 1 := by
        rw [card_sdiff_of_subset hβ_mem.2, hB.card_block hβ_mem.1, hS3]
      obtain ⟨d, hd⟩ := card_eq_one.mp hdiff
      have hd_mem : d ∈ β \ S := hd ▸ mem_singleton_self d
      rw [mem_sdiff] at hd_mem
      have hβ_eq : β = insert d S := by
        ext x
        rw [mem_insert]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (fun h ↦ h ▸ hd_mem.1) (fun h ↦ hβ_mem.2 h)⟩
        by_cases hxS : x ∈ S
        · exact Or.inr hxS
        · have hx' : x ∈ β \ S := mem_sdiff.mpr ⟨hx, hxS⟩
          rw [hd, mem_singleton] at hx'
          exact Or.inl hx'
      set s₀ : ZMod 2 := ∑ p ∈ T, p.snd
      have hd_notMem : (d, s₀) ∉ T := fun hmem ↦ hd_mem.2 (mem_image_of_mem Prod.fst hmem)
      have hγ₀_mem : insert (d, s₀) T ∈ sqsDoubleBlocks B := by
        rw [mem_sqsDoubleBlocks_iff]
        refine Or.inr ⟨by rw [card_insert_of_notMem hd_notMem, hT], ?_, ?_⟩
        · rw [image_insert, ← hβ_eq]
          exact hβ_mem.1
        · rw [sum_insert hd_notMem]
          exact (add_eq_zero_iff_zmod2 s₀ s₀).mpr rfl
      refine card_eq_one.mpr ⟨insert (d, s₀) T, eq_singleton_iff_unique_mem.mpr ⟨?_, fun γ hγ ↦ ?_⟩⟩
      · exact mem_filter.mpr ⟨hγ₀_mem, subset_insert (d, s₀) T⟩
      · rw [mem_filter, mem_sqsDoubleBlocks_iff] at hγ
        rcases hγ.1 with ⟨E, hE, rfl⟩ | ⟨hcard, himg, hsum⟩
        · exfalso
          have hSE : S ⊆ E := by
            have himg' := image_subset_image (f := Prod.fst) hγ.2
            rwa [product_image_fst (univ_nonempty (α := ZMod 2))] at himg'
          have hle := card_le_card hSE
          omega
        · have hS_sub : S ⊆ γ.image Prod.fst := image_subset_image (f := Prod.fst) hγ.2
          have hβ'_eq : γ.image Prod.fst = β := by
            have hmem' : γ.image Prod.fst ∈ B.filter (S ⊆ ·) := mem_filter.mpr ⟨himg, hS_sub⟩
            rwa [hβ, mem_singleton] at hmem'
          have hγ_diff : #(γ \ T) = 1 := by rw [card_sdiff_of_subset hγ.2, hcard, hT]
          obtain ⟨q, hq⟩ := card_eq_one.mp hγ_diff
          have hq_mem : q ∈ γ \ T := hq ▸ mem_singleton_self q
          rw [mem_sdiff] at hq_mem
          have hγ_eq : γ = insert q T := by
            ext p
            rw [mem_insert]
            refine ⟨fun hp ↦ ?_, fun hp ↦ hp.elim (fun h ↦ h ▸ hq_mem.1) (fun h ↦ hγ.2 h)⟩
            by_cases hpT : p ∈ T
            · exact Or.inr hpT
            · have hp' : p ∈ γ \ T := mem_sdiff.mpr ⟨hp, hpT⟩
              rw [hq, mem_singleton] at hp'
              exact Or.inl hp'
          have hinjγ : (γ : Set (V × ZMod 2)).InjOn Prod.fst :=
            card_image_iff.mp (by rw [hβ'_eq, hB.card_block hβ_mem.1, hcard])
          have hq1_notMem : q.fst ∉ S := by
            rintro hmem
            rcases mem_image.mp hmem with ⟨p, hpT, hp1⟩
            have hqp : q = p := hinjγ hq_mem.1 (hγ.2 hpT) hp1.symm
            exact hq_mem.2 (hqp ▸ hpT)
          have hq1_mem_β : q.fst ∈ insert d S := by
            rw [← hβ_eq, ← hβ'_eq]
            exact mem_image_of_mem Prod.fst hq_mem.1
          have hq1_eq : q.fst = d := (mem_insert.mp hq1_mem_β).resolve_right hq1_notMem
          have hq2_eq : q.snd = s₀ := by
            rw [hγ_eq, sum_insert hq_mem.2] at hsum
            exact (add_eq_zero_iff_zmod2 q.snd s₀).mp hsum
          have hq_eq : q = (d, s₀) := Prod.ext hq1_eq hq2_eq
          rw [hγ_eq, hq_eq]

/-- Block count of `PaperLib.BlockDesign.sqsDoubleBlocks B` when `IsSteinerQuadruple v B`. -/
theorem IsSteinerQuadruple.card_sqsDoubleBlocks [Fintype V] [DecidableEq V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) :
    #(sqsDoubleBlocks B) = 2 * v * (2 * v - 1) * (2 * v - 2) / 24 :=
  hB.isSteinerQuadruple_sqsDoubleBlocks.card_blocks_eq

/-- Doubling existence transfer: if a Steiner quadruple system of order `v` exists on `V`, then
a Steiner quadruple system of order `2 * v` exists on `Fin (2 * v)` and on any finite type of
cardinality `2 * v`. -/
theorem IsSteinerQuadruple.exists_isSteinerQuadruple_two_mul [Fintype V] {v : ℕ}
    {B : Finset (Finset V)} (hB : IsSteinerQuadruple v B) {W : Type*} [Fintype W]
    (hW : Fintype.card W = 2 * v) :
    ∃ B' : Finset (Finset W), IsSteinerQuadruple (2 * v) B' := by
  classical
  have hcard : Fintype.card (V × ZMod 2) = Fintype.card W := by
    rw [Fintype.card_prod, hB.card_ground, ZMod.card, hW, mul_comm]
  let e : (V × ZMod 2) ≃ W := Fintype.equivOfCardEq hcard
  exact ⟨(sqsDoubleBlocks B).map (Finset.mapEmbedding e.toEmbedding).toEmbedding,
    isSteinerQuadruple_map e hB.isSteinerQuadruple_sqsDoubleBlocks⟩

/-- **Infinite family under standard Lean axioms**: for every `k ≥ 2`, there exists a Steiner
quadruple system `SQS(2 ^ k)` on `Fin (2 ^ k)`, constructed by iterating Hanani's doubling theorem
from `SQS(4)`. -/
theorem exists_isSteinerQuadruple_two_pow {k : ℕ} (hk : 2 ≤ k) :
    ∃ B : Finset (Finset (Fin (2 ^ k))), IsSteinerQuadruple (2 ^ k) B := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    exact ⟨(univ : Finset (Fin 4)).powersetCard 4, isSteinerQuadruple_four_univ⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih (by omega)
    have hpow : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by ring
    rw [hpow]
    exact hB.exists_isSteinerQuadruple_two_mul (Fintype.card_fin _)

/-- Polymorphic version of `PaperLib.BlockDesign.exists_isSteinerQuadruple_two_pow` for any finite
type `V` of cardinality `2 ^ k` (`2 ≤ k`). -/
theorem exists_isSteinerQuadruple_two_pow_of_card_eq {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    (hV : Fintype.card V = 2 ^ k) :
    ∃ B : Finset (Finset V), IsSteinerQuadruple (2 ^ k) B :=
  (exists_isSteinerQuadruple_iff_fin hV).mpr (exists_isSteinerQuadruple_two_pow hk)

/-- Every order `2 ^ k` with `2 ≤ k` avoids `PaperLib.BlockDesign.steinerExceptionalSet 4 3`. -/
theorem two_pow_notMem_steinerExceptionalSet_four_three {k : ℕ} (hk : 2 ≤ k) :
    2 ^ k ∉ steinerExceptionalSet 4 3 := by
  rw [mem_steinerExceptionalSet_iff]
  exact fun ⟨_, hnot⟩ ↦ hnot (exists_isSteinerQuadruple_two_pow hk)

end Doubling

end BaseCasesAndDoubling

end PaperLib.BlockDesign
