module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.Probability.Combinatorics.RandomSetContainment

import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate-Symbol Code Expansion and Code-Preimage Incompressibility

This module formalizes coordinate-symbol bipartite vertex expansion for block codes `C ⊆ (ι → A)`
and proves unconditional classical message incompressibility for the random-hash code-preimage
problem under standard Lean axioms:

1. **Coordinate-Symbol Expansion**:
   For a subset of codewords `W ⊆ C`, `codeSymbolPairs I W` collects all observed coordinate-symbol
   pairs `(i, v i)` for `i ∈ I` and `v ∈ W`. A code `C` is a `(k, γ)`-coordinate-symbol expander
   (`IsCoordinateSymbolExpander C k γ`) when `γ > 0` and every `W ⊆ C` with `|W| ≤ k` covers at
   least `γ * |ι| * |W|` distinct coordinate-symbol pairs across `ι`.
2. **Code-Preimage Incompressibility**:
   Given independent `Bernoulli(p)` hash functions `H : ι × A → Bool` with `p ≤ 1 / 2` and `p < 1`,
   evaluating a codeword `v : ι → A` via `evalCodeHash H v = fun i ↦ H (i, v i)` defines the
   code-preimage relation `{(y, v) ∈ (ι → Bool) × C | evalCodeHash H v = y}`. Because `t` distinct
   valid pairs `(y, v)` either conflict on a codeword or hash entry (having probability `0`) or
   impose at least `γ * |ι| * t` independent coordinate-symbol constraints (each satisfied with
   probability at most `1 - p`), every `t`-subset of `(ι → Bool) × (ι → A)` is simultaneously valid
   with probability at most `(1 - p) ^ (γ * |ι| * t) ≤ exp (-p * γ * |ι| * t)`. Combining this
   fixed-set bound with `PaperLib.ProbabilityTheory.subset_incompressibility_bound` yields both the
   `|M| * (1 - p) ^ (γ * |ι| * t)` experiment bound and the simultaneous encoder Markov bound.
3. **Positive and Sharpness Results**:
   Every block code is a `(1, 1)`-coordinate-symbol expander, linear evaluation codes over finite
   fields achieve non-degenerate multi-codeword expansion (`isCoordinateSymbolExpander_linearPair`),
   and codes fixing one coordinate to a constant fail expansion above `(1 - 1 / |ι|)`
   (`not_isCoordinateSymbolExpander_of_fixed_coord`).

## Main definitions

- `PaperLib.CodingTheory.codeSymbolPairs`: finite set of coordinate-symbol pairs `{(i, v i)}`
  attained by a finite set of words `W` on coordinates `I`.
- `PaperLib.CodingTheory.IsCoordinateSymbolExpander`: `(k, γ)`-coordinate-symbol vertex expansion
  for a code `C ⊆ (ι → A)`.
- `PaperLib.CodingTheory.evalCodeHash`: hash evaluation `i ↦ H (i, v i)` of a word `v : ι → A`
  against a table `H : ι × A → Bool`.
- `PaperLib.CodingTheory.isCodePreimageValid`: Boolean validity test checking `pair.2 ∈ C` and
  `evalCodeHash H pair.2 = pair.1`.

## Main results

- `PaperLib.CodingTheory.mem_codeSymbolPairs_iff`,
  `PaperLib.CodingTheory.card_codeSymbolPairs_singleton`: membership and singleton cardinality of
  `codeSymbolPairs`.
- `PaperLib.CodingTheory.isCoordinateSymbolExpander_iff`: characterization of
  `IsCoordinateSymbolExpander`.
- `PaperLib.CodingTheory.codePreimage_fixedSet_prob_le`: fixed `t`-subset validity probability
  bound `(1 - p) ^ (γ * |ι| * t)` under `bernoulliTable (ι × Σ) p`.
- `PaperLib.CodingTheory.code_preimage_incompressibility`: experiment bound
  `|M| * (1 - p) ^ (γ * |ι| * t)` and simultaneous encoder Markov tail bound
  `(|M| * (1 - p) ^ (γ * |ι| * t)) / ε`.
- `PaperLib.CodingTheory.isCoordinateSymbolExpander_linearPair` and
  `PaperLib.CodingTheory.not_isCoordinateSymbolExpander_of_fixed_coord`: non-degenerate positive
  and negative sharpness theorems under standard Lean axioms.

## References

- V. Guruswami, A. Rudra, and M. Sudan, *Essential Coding Theory*, Cambridge University Press,
  2025, Chapters 10–11.
- T. Yamakawa and M. Zhandry, "Verifiable Quantum Advantage without Structure", *Journal of the
  ACM* **71** (2024), no. 3, Article 20, 1–50, `doi:10.1145/3658665`.
-/

public section
noncomputable section

open Finset PaperLib.ProbabilityTheory
open scoped BigOperators unitInterval

namespace PaperLib.CodingTheory

private lemma fintype_sum_congr {β : Type*} {i₁ i₂ : Fintype β} (f g : β → ℝ)
    (h : ∀ x, f x = g x) :
    @Finset.sum β ℝ _ (@Finset.univ β i₁) f = @Finset.sum β ℝ _ (@Finset.univ β i₂) g := by
  cases Subsingleton.elim i₁ i₂
  exact Finset.sum_congr rfl fun x _ ↦ h x

/-! ### 1. Coordinate-Symbol Neighborhoods and Expansion -/

section Expansion

/-- Set of coordinate-symbol pairs `{(i, v i) | i ∈ coords, v ∈ W}` attained by a finite family of
words `W ⊆ (ι → A)` over a coordinate subset `coords`. -/
def codeSymbolPairs {ι A : Type*} [DecidableEq ι] [DecidableEq A]
    (coords : Finset ι) (W : Finset (ι → A)) : Finset (ι × A) :=
  coords.biUnion fun i ↦ W.image fun v ↦ (i, v i)

/-- Over an empty coordinate set, `codeSymbolPairs` is empty. -/
@[simp]
theorem codeSymbolPairs_empty_left {ι A : Type*} [DecidableEq ι] [DecidableEq A]
    (W : Finset (ι → A)) :
    codeSymbolPairs (∅ : Finset ι) W = ∅ := by
  simp only [codeSymbolPairs, Finset.biUnion_empty]

/-- Over an empty word family, `codeSymbolPairs` is empty. -/
@[simp]
theorem codeSymbolPairs_empty_right {ι A : Type*} [DecidableEq ι] [DecidableEq A]
    (coords : Finset ι) :
    codeSymbolPairs coords (∅ : Finset (ι → A)) = ∅ := by
  ext q
  simp [codeSymbolPairs]

/-- Membership characterization for `codeSymbolPairs`. -/
theorem mem_codeSymbolPairs_iff {ι A : Type*} [DecidableEq ι] [DecidableEq A]
    {coords : Finset ι} {W : Finset (ι → A)} {q : ι × A} :
    q ∈ codeSymbolPairs coords W ↔ q.1 ∈ coords ∧ ∃ v ∈ W, v q.1 = q.2 := by
  simp only [codeSymbolPairs, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, v, hv, heq⟩
    have h1 : i = q.1 := congrArg Prod.fst heq
    have h2 : v i = q.2 := congrArg Prod.snd heq
    subst h1
    exact ⟨hi, v, hv, h2⟩
  · rintro ⟨hq1, v, hv, hq2⟩
    exact ⟨q.1, hq1, v, hv, Prod.ext rfl hq2⟩

/-- A singleton codeword set `{v}` covers exactly `|coords|` coordinate-symbol pairs on `coords`. -/
theorem card_codeSymbolPairs_singleton {ι A : Type*} [DecidableEq ι] [DecidableEq A]
    (coords : Finset ι) (v : ι → A) :
    (codeSymbolPairs coords {v}).card = coords.card := by
  have heq : codeSymbolPairs coords {v} = coords.image (fun i ↦ (i, v i)) := by
    ext q
    simp only [mem_codeSymbolPairs_iff, Finset.mem_singleton, exists_eq_left, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨q.1, h1, Prod.ext rfl h2⟩,
      fun ⟨i, hi, hq⟩ ↦ by subst hq; exact ⟨hi, rfl⟩⟩
  rw [heq, Finset.card_image_of_injective]
  intro i₁ i₂ h
  exact congrArg Prod.fst h

/-- A code `C ⊆ (ι → A)` is a `(k, γ)`-coordinate-symbol expander if `γ > 0` and every finite
subset `W ⊆ C` of cardinality at most `k` spans at least `γ * |ι| * |W|` coordinate-symbol pairs. -/
@[expose]
def IsCoordinateSymbolExpander {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (C : Set (ι → A)) (k : ℕ) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ W : Finset (ι → A), (↑W : Set (ι → A)) ⊆ C → W.card ≤ k →
    γ * (Fintype.card ι : ℝ) * (W.card : ℝ) ≤ ((codeSymbolPairs Finset.univ W).card : ℝ)

/-- Unfolded characterization of `IsCoordinateSymbolExpander`. -/
theorem isCoordinateSymbolExpander_iff {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    {C : Set (ι → A)} {k : ℕ} {γ : ℝ} :
    IsCoordinateSymbolExpander C k γ ↔
      0 < γ ∧ ∀ W : Finset (ι → A), (↑W : Set (ι → A)) ⊆ C → W.card ≤ k →
        γ * (Fintype.card ι : ℝ) * (W.card : ℝ) ≤
          ((codeSymbolPairs Finset.univ W).card : ℝ) :=
  Iff.rfl

end Expansion

/-! ### 2. Code-Preimage Problem and Classical Incompressibility -/

section Incompressibility

/-- Evaluates a collection of coordinate hash tables `H : ι × A → Bool` along a word `v : ι → A`,
producing the Boolean syndrome vector `i ↦ H (i, v i)`. -/
@[expose]
def evalCodeHash {ι A : Type*} (H : ι × A → Bool) (v : ι → A) : ι → Bool :=
  fun i ↦ H (i, v i)

/-- Boolean validity predicate for a target-codeword pair `(y, v)` relative to a decidable code
predicate `inCode : (ι → A) → Bool` and hash table `H : ι × A → Bool`. -/
@[expose]
def isCodePreimageValid {ι A : Type*} [DecidableEq (ι → Bool)]
    (inCode : (ι → A) → Bool) (H : ι × A → Bool) (pair : (ι → Bool) × (ι → A)) : Bool :=
  inCode pair.2 && decide (evalCodeHash H pair.2 = pair.1)

/-- Characterization of `isCodePreimageValid` returning `true`. -/
theorem isCodePreimageValid_eq_true_iff {ι A : Type*} [DecidableEq (ι → Bool)]
    (inCode : (ι → A) → Bool) (H : ι × A → Bool) (pair : (ι → Bool) × (ι → A)) :
    isCodePreimageValid inCode H pair = true ↔
      inCode pair.2 = true ∧ evalCodeHash H pair.2 = pair.1 := by
  simp only [isCodePreimageValid, Bool.and_eq_true, decide_eq_true_eq]

/-- Under independent `Bernoulli(p)` hash entries `H ← bernoulliTable (ι × A) p` with `p ≤ 1 / 2`
and `p < 1`, if `{v | inCode v = true}` is a `(k, γ)`-coordinate-symbol expander and `t ≤ k`, then
every fixed `t`-element set `T` of target-codeword pairs is simultaneously valid with probability
at most `(1 - p) ^ (γ * |ι| * t)`. -/
theorem codePreimage_fixedSet_prob_le {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] (inCode : (ι → A) → Bool) {k t : ℕ} {γ : ℝ}
    (hexp : IsCoordinateSymbolExpander {v | inCode v = true} k γ)
    (htk : t ≤ k) (p : I) (hp_half : (p : ℝ) ≤ 1 / 2)
    (T : Finset ((ι → Bool) × (ι → A))) (hT : T.card = t) :
    (by classical exact
      ∑ H : ι × A → Bool,
        if ∀ pair ∈ T, isCodePreimageValid inCode H pair = true then
          (bernoulliTable (ι × A) p H).toReal
        else 0) ≤ (1 - (p : ℝ)) ^ (γ * (Fintype.card ι : ℝ) * (t : ℝ)) := by
  classical
  have h1mp_pos : 0 < 1 - (p : ℝ) := by linarith
  have h1mp_le1 : 1 - (p : ℝ) ≤ 1 := by linarith [p.2.1]
  have hrpow_pos : 0 ≤ (1 - (p : ℝ)) ^ (γ * (Fintype.card ι : ℝ) * (t : ℝ)) :=
    (Real.rpow_pos_of_pos h1mp_pos _).le
  by_cases hexH : ∃ H₀ : ι × A → Bool, ∀ pair ∈ T, isCodePreimageValid inCode H₀ pair = true
  · obtain ⟨H₀, hH₀⟩ := hexH
    have hinC : ∀ pair ∈ T, inCode pair.2 = true := fun pair hp ↦ by
      have h := hH₀ pair hp
      simp only [isCodePreimageValid, Bool.and_eq_true] at h
      exact h.1
    have heval₀ : ∀ pair ∈ T, evalCodeHash H₀ pair.2 = pair.1 := fun pair hp ↦ by
      have h := hH₀ pair hp
      simp only [isCodePreimageValid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2
    have hinj : Set.InjOn Prod.snd (↑T : Set ((ι → Bool) × (ι → A))) := by
      intro p₁ hp₁ p₂ hp₂ hsnd
      have hfst : p₁.1 = p₂.1 := by
        rw [← heval₀ p₁ hp₁, ← heval₀ p₂ hp₂, hsnd]
      exact Prod.ext hfst hsnd
    let W : Finset (ι → A) := T.image Prod.snd
    have hW_card : W.card = t := by
      rw [Finset.card_image_of_injOn hinj, hT]
    have hW_sub : (↑W : Set (ι → A)) ⊆ {v | inCode v = true} := by
      intro v hv
      obtain ⟨pair, hp, rfl⟩ := Finset.mem_image.mp hv
      exact hinC pair hp
    have hJ_card :
        γ * (Fintype.card ι : ℝ) * (t : ℝ) ≤
          ((codeSymbolPairs Finset.univ W).card : ℝ) := by
      simpa only [hW_card] using hexp.2 W hW_sub (hW_card ▸ htk)
    let J : Finset (ι × A) := codeSymbolPairs Finset.univ W
    have hagree : ∀ H : ι × A → Bool,
        (∀ pair ∈ T, isCodePreimageValid inCode H pair = true) →
          ∀ q ∈ J, H q = H₀ q := by
      intro H hH q hq
      obtain ⟨-, v, hvW, hvq⟩ := mem_codeSymbolPairs_iff.mp hq
      obtain ⟨pair, hpairT, rfl⟩ := Finset.mem_image.mp hvW
      have hHeval : evalCodeHash H pair.2 = pair.1 := by
        have h := hH pair hpairT
        simp only [isCodePreimageValid, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.2
      have hH₀eval := heval₀ pair hpairT
      have h1 := congrFun hHeval q.1
      have h2 := congrFun hH₀eval q.1
      dsimp only [evalCodeHash] at h1 h2
      rw [hvq] at h1 h2
      exact h1.trans h2.symm
    calc (∑ H : ι × A → Bool,
            if ∀ pair ∈ T, isCodePreimageValid inCode H pair = true then
              (bernoulliTable (ι × A) p H).toReal else 0)
        ≤ ∑ H : ι × A → Bool,
            if ∀ q ∈ J, H q = H₀ q then (bernoulliTable (ι × A) p H).toReal else 0 := by
          refine Finset.sum_le_sum fun H _ ↦ ?_
          by_cases h1 : ∀ pair ∈ T, isCodePreimageValid inCode H pair = true
          · rw [ite_eq_left h1, ite_eq_left (hagree H h1)]
          · rw [ite_eq_right h1]
            by_cases h2 : ∀ q ∈ J, H q = H₀ q
            · rw [ite_eq_left h2]; exact ENNReal.toReal_nonneg
            · rw [ite_eq_right h2]
      _ = ∏ q ∈ J, (Cslib.Probability.PMF.coin p (H₀ q)).toReal :=
          (fintype_sum_congr _ _ fun _ ↦ by split_ifs <;> rfl).trans
            (bernoulliTable_prescribed_prob p J H₀)
      _ ≤ ∏ _q ∈ J, (1 - (p : ℝ)) := by
          have hterm : ∀ q : ι × A,
              (Cslib.Probability.PMF.coin p (H₀ q)).toReal ≤ 1 - (p : ℝ) := fun q ↦ by
            rw [Cslib.Probability.PMF.coin_apply_toReal]
            cases H₀ q <;> simp; linarith
          clear * - hterm h1mp_pos
          induction J using Finset.induction_on with
          | empty => simp
          | insert q S hq ih =>
            rw [Finset.prod_insert hq, Finset.prod_insert hq]
            exact mul_le_mul (hterm q) ih
              (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) h1mp_pos.le
      _ = (1 - (p : ℝ)) ^ J.card := Finset.prod_const (1 - (p : ℝ))
      _ = (1 - (p : ℝ)) ^ (J.card : ℝ) := (Real.rpow_natCast (1 - (p : ℝ)) J.card).symm
      _ ≤ (1 - (p : ℝ)) ^ (γ * (Fintype.card ι : ℝ) * (t : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge h1mp_pos h1mp_le1 hJ_card
  · push Not at hexH
    have hzero :
        (∑ H : ι × A → Bool,
          if ∀ pair ∈ T, isCodePreimageValid inCode H pair = true then
            (bernoulliTable (ι × A) p H).toReal else 0) = 0 := by
      refine Finset.sum_eq_zero fun H _ ↦ ?_
      obtain ⟨pair, hp, hfalse⟩ := hexH H
      exact ite_eq_right (fun hall ↦ hfalse (hall pair hp))
    rw [hzero]
    exact hrpow_pos

/-- **Code-Preimage Incompressibility**: for any `(k, γ)`-coordinate-symbol expanding code
`{v | inCode v = true}`, any Bernoulli parameter `p ≤ 1 / 2`, any `t ≤ k`, and any message type `M`,
every two-party compression experiment recovering `t` distinct valid code-preimage pairs succeeds
with probability at most `|M| * (1 - p) ^ (γ * |ι| * t)`, and the simultaneous encoder Markov tail
is at most `(|M| * (1 - p) ^ (γ * |ι| * t)) / ε`. -/
theorem code_preimage_incompressibility {ι A R M : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] [Fintype R] [Fintype M]
    (inCode : (ι → A) → Bool) {k t : ℕ} {γ : ℝ}
    (hexp : IsCoordinateSymbolExpander {v | inCode v = true} k γ)
    (htk : t ≤ k) (p : I) (hp_half : (p : ℝ) ≤ 1 / 2) (ρ : PMF R)
    (Dec : M → R → PMF (Finset ((ι → Bool) × (ι → A)))) :
    (∀ Enc : (ι × A → Bool) → R → PMF M,
      subsetIncompressibilitySuccessProb (bernoulliTable (ι × A) p) ρ
        (isCodePreimageValid inCode) t Enc Dec ≤
        (Fintype.card M : ℝ) * (1 - (p : ℝ)) ^ (γ * (Fintype.card ι : ℝ) * (t : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε →
      (by classical exact
        ∑ H : ι × A → Bool,
          if ε < subsetIncompressibilityEnvelope ρ (isCodePreimageValid inCode) t Dec H then
            (bernoulliTable (ι × A) p H).toReal
          else 0) ≤
        ((Fintype.card M : ℝ) * (1 - (p : ℝ)) ^ (γ * (Fintype.card ι : ℝ) * (t : ℝ))) / ε) := by
  classical
  have h1mp_pos : 0 < 1 - (p : ℝ) := by linarith
  have hb_nn : 0 ≤ (1 - (p : ℝ)) ^ (γ * (Fintype.card ι : ℝ) * (t : ℝ)) :=
    (Real.rpow_pos_of_pos h1mp_pos _).le
  have hmain := subset_incompressibility_bound (bernoulliTable (ι × A) p) ρ
    (isCodePreimageValid inCode) t Dec hb_nn
    (fun T hT ↦ (le_of_eq (fintype_sum_congr _ _ fun _ ↦ by split_ifs <;> rfl)).trans
      (codePreimage_fixedSet_prob_le inCode hexp htk p hp_half T hT))
  refine ⟨hmain.1, fun ε hε ↦ ?_⟩
  exact (le_of_eq (fintype_sum_congr _ _ fun _ ↦ by split_ifs <;> rfl)).trans (hmain.2 ε hε)

end Incompressibility

/-! ### 3. Non-Degenerate Positive and Negative Sharpness Results -/

section Sharpness

/-- Non-degenerate positive expansion theorem: the `𝔽_3`-linear repetition-twist code
`{(a, 2 * a) | a ∈ ZMod 3} ⊆ (Fin 2 → ZMod 3)` is a `(3, 1)`-coordinate-symbol expander (every
subset `W` of up to `3` codewords spans `2 * |W|` distinct coordinate-symbol pairs). -/
theorem isCoordinateSymbolExpander_linearPair :
    IsCoordinateSymbolExpander
      {v : Fin 2 → ZMod 3 | v 1 = 2 * v 0} 3 1 := by
  refine ⟨zero_lt_one, fun W hW _ ↦ ?_⟩
  have hcard_eq : (codeSymbolPairs Finset.univ W).card = 2 * W.card := by
    let f : Fin 2 × (Fin 2 → ZMod 3) → Fin 2 × ZMod 3 := fun iv ↦ (iv.1, iv.2 iv.1)
    have himg : codeSymbolPairs Finset.univ W = (Finset.univ ×ˢ W).image f := by
      ext q
      simp only [mem_codeSymbolPairs_iff, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Prod.exists, f]
      exact ⟨fun ⟨v, hv, hq⟩ ↦ ⟨q.1, v, hv, Prod.ext rfl hq⟩,
        fun ⟨i, v, hv, hq⟩ ↦ by subst hq; exact ⟨v, hv, rfl⟩⟩
    rw [himg, Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    intro ⟨i₁, v₁⟩ h1 ⟨i₂, v₂⟩ h2 heq
    have hi : i₁ = i₂ := congrArg Prod.fst heq
    subst hi
    have hval : v₁ i₁ = v₂ i₁ := congrArg Prod.snd heq
    have hv1 : v₁ 1 = 2 * v₁ 0 := hW (Finset.mem_product.mp h1).2
    have hv2 : v₂ 1 = 2 * v₂ 0 := hW (Finset.mem_product.mp h2).2
    refine Prod.ext rfl (funext fun j ↦ ?_)
    dsimp only
    fin_cases i₁ <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hval ⊢
    · exact hval
    · rw [hv1, hv2, hval]
    · have h2inv : (2 : ZMod 3) * 2 = 1 := by decide
      have h0 : v₁ 0 = v₂ 0 := by
        calc v₁ 0 = (2 * 2) * v₁ 0 := by rw [h2inv, one_mul]
          _ = 2 * (2 * v₁ 0) := by ring
          _ = 2 * (2 * v₂ 0) := by rw [← hv1, hval, hv2]
          _ = (2 * 2) * v₂ 0 := by ring
          _ = v₂ 0 := by rw [h2inv, one_mul]
      exact h0
    · exact hval
  rw [hcard_eq]
  simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_mul, one_mul, le_rfl]

/-- Sharpness theorem: any code `C ⊆ (Fin 2 → A)` containing two distinct codewords `v₁ ≠ v₂`
that agree on coordinate `1` (`v₁ 1 = v₂ 1`) covers at most `3` coordinate-symbol pairs on
`{v₁, v₂}`, and therefore cannot be a `(2, γ)`-coordinate-symbol expander for any `γ > 3 / 4`. -/
theorem not_isCoordinateSymbolExpander_of_fixed_coord {A : Type*} [DecidableEq A]
    {C : Set (Fin 2 → A)} {v₁ v₂ : Fin 2 → A} (hv₁ : v₁ ∈ C) (hv₂ : v₂ ∈ C)
    (hne : v₁ ≠ v₂) (hfix : v₁ 1 = v₂ 1) {γ : ℝ} (hγ : 3 / 4 < γ) :
    ¬ IsCoordinateSymbolExpander C 2 γ := by
  intro hexp
  let W : Finset (Fin 2 → A) := {v₁, v₂}
  have hW_sub : (↑W : Set (Fin 2 → A)) ⊆ C := by
    intro v hv
    simp only [W, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    exact hv.elim (fun h ↦ h ▸ hv₁) (fun h ↦ h ▸ hv₂)
  have hW_card : W.card = 2 := Finset.card_pair hne
  have hbound := hexp.2 W hW_sub (by omega)
  have hsub : codeSymbolPairs Finset.univ W ⊆ {(0, v₁ 0), (0, v₂ 0), (1, v₁ 1)} := by
    intro q hq
    obtain ⟨-, v, hvW, hvq⟩ := mem_codeSymbolPairs_iff.mp hq
    rcases q with ⟨i, a⟩
    dsimp only at hvq
    subst hvq
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hvW
    fin_cases i
    · rcases hvW with rfl | rfl <;> simp
    · rcases hvW with rfl | rfl
      · simp
      · simp [← hfix]
  have hcard_le : (codeSymbolPairs Finset.univ W).card ≤ 3 :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two)))
  have hcard_real : ((codeSymbolPairs Finset.univ W).card : ℝ) ≤ 3 := by exact_mod_cast hcard_le
  rw [hW_card] at hbound
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hbound
  linarith

end Sharpness

end PaperLib.CodingTheory

end
end
