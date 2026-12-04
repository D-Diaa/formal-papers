/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexTransitiveClique
public import PaperLib.NumberTheory.LegendreSymbol.PaleyClique
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.Basic

/-!
# Clique Numbers of Square-Order Paley Graphs

This module determines the exact clique and independence numbers of Paley graphs over finite
fields of odd-square cardinality `|F| = m ^ 2` (`Odd m`), together with the induced square-unit
subconstituent graph on common neighbors of `0` and `1`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Arithmetic parity**: every finite field of odd-square cardinality `m ^ 2` satisfies
   `|F| ≡ 1 (mod 4)`.
2. **Symmetries and self-complementary upper bound**: `FiniteField.paleyGraph F hF` is
   vertex-transitive via translations `x ↦ x + (v - u)` and self-complementary via multiplication
   by any non-square `c : F`, yielding `cliqueNum = indepNum`, `cliqueNum ^ 2 ≤ |F|`, and
   `cliqueNum ≤ Nat.sqrt |F|`.
3. **Subfield cliques and exact square-order formula**: when `|F| = m ^ 2` with `Odd m`, the fixed
   subfield `{x : F | x ^ m = x}` of an iterated Frobenius endomorphism forms a clique of size `m`
   containing `0` and `1`, proving `cliqueNum = m` and `indepNum = m`.
4. **Induced square-unit subgraph**: `PaperLib.FiniteField.paleySquareUnitSet F` (elements
   `u ∉ {0, 1}` with both `u` and `u - 1` squares) equals the common neighborhood of `0` and `1`
   in `FiniteField.paleyGraph F hF`, and its induced subgraph
   `PaperLib.FiniteField.paleySquareUnitSubgraph F hF` has clique number at most `cliqueNum - 2`
   and exactly `m - 2` when `|F| = m ^ 2` with `Odd m`.
5. **Concrete evaluations**: exact clique and independence numbers on `GaloisField 3 2` and
   `GaloisField 5 2`.

## Main definitions

- `PaperLib.FiniteField.paleyGraphIsoCompl`: self-complementary graph isomorphism
  `paleyGraph F hF ≃g (paleyGraph F hF)ᶜ` given by multiplication by a non-square.
- `PaperLib.FiniteField.paleySquareUnitSet`: the set `{u : F | u ≠ 0 ∧ u ≠ 1 ∧ IsSquare u ∧
  IsSquare (u - 1)}`.
- `PaperLib.FiniteField.paleySquareUnitSubgraph`: the subgraph of `FiniteField.paleyGraph F hF`
  induced on `PaperLib.FiniteField.paleySquareUnitSet F`.

## Main results

- `PaperLib.FiniteField.card_mod_four_eq_one_of_card_eq_sq`: parity of odd-square field
  cardinalities.
- `PaperLib.FiniteField.paleyGraph_isVertexTransitive`: vertex-transitivity of
  `FiniteField.paleyGraph`.
- `PaperLib.FiniteField.exists_not_isSquare_of_card_mod_four_eq_one`: existence of a non-square
  element.
- `PaperLib.FiniteField.paleyGraphIsoCompl_apply`,
  `PaperLib.FiniteField.paleyGraphIsoCompl_symm_apply`: evaluation laws for `paleyGraphIsoCompl`.
- `PaperLib.FiniteField.cliqueNum_paleyGraph_eq_indepNum`,
  `PaperLib.FiniteField.cliqueNum_paleyGraph_sq_le`,
  `PaperLib.FiniteField.cliqueNum_paleyGraph_le_sqrt`: clique-coclique square-root upper bound.
- `PaperLib.FiniteField.exists_paleyGraph_clique_card_eq_of_card_eq_sq`,
  `PaperLib.FiniteField.cliqueNum_paleyGraph_of_card_eq_sq`,
  `PaperLib.FiniteField.indepNum_paleyGraph_of_card_eq_sq`: exact clique and independence numbers
  for odd-square order.
- `PaperLib.FiniteField.mem_paleySquareUnitSet_iff`,
  `PaperLib.FiniteField.ne_zero_of_mem_paleySquareUnitSet`,
  `PaperLib.FiniteField.ne_one_of_mem_paleySquareUnitSet`,
  `PaperLib.FiniteField.isSquare_of_mem_paleySquareUnitSet`,
  `PaperLib.FiniteField.isSquare_sub_one_of_mem_paleySquareUnitSet`,
  `PaperLib.FiniteField.mem_paleySquareUnitSet_of_ne`,
  `PaperLib.FiniteField.paleySquareUnitSet_eq_inter_neighborSet`,
  `PaperLib.FiniteField.paleySquareUnitSubgraph_adj_iff`,
  `PaperLib.FiniteField.isClique_paleySquareUnitSubgraph_iff`,
  `PaperLib.FiniteField.card_le_cliqueNum_sub_two_of_square_one_clique`,
  `PaperLib.FiniteField.card_le_sub_two_of_square_one_clique`,
  `PaperLib.FiniteField.cliqueNum_paleySquareUnitSubgraph_le`,
  `PaperLib.FiniteField.cliqueNum_paleySquareUnitSubgraph_le_sqrt_sub_two`,
  `PaperLib.FiniteField.cliqueNum_paleySquareUnitSubgraph_eq`,
  `PaperLib.FiniteField.exists_square_one_sub_clique_card_eq`: induced square-unit subgraph API
  and exact sub-clique bounds.
- `PaperLib.FiniteField.cliqueNum_paleyGraph_gf9`,
  `PaperLib.FiniteField.indepNum_paleyGraph_gf9`,
  `PaperLib.FiniteField.cliqueNum_paleySquareUnitSubgraph_gf9`,
  `PaperLib.FiniteField.cliqueNum_paleyGraph_gf25`,
  `PaperLib.FiniteField.indepNum_paleyGraph_gf25`,
  `PaperLib.FiniteField.cliqueNum_paleySquareUnitSubgraph_gf25`: exact evaluations on
  `GaloisField 3 2` and `GaloisField 5 2`.

## References

- R. E. A. C. Paley (1933), *On Orthogonal Matrices*, J. Math. Phys. **12**, 311–320,
  `doi:10.1002/sapm1933121311`.
- A. Blokhuis (1984), *On subsets of $GF(q^2)$ with square differences*, Indag. Math. **87**,
  369–372, `doi:10.1016/1385-7258(84)90036-2`.
- A. E. Brouwer and W. H. Haemers (2011), *Spectra of Graphs*, Springer,
  `doi:10.1007/978-1-4614-1939-6`.
- R. Lidl and H. Niederreiter (1996), *Finite Fields*, 2nd ed., Cambridge University Press,
  `doi:10.1017/cbo9780511525926`.

## Tags

Paley graph, clique number, independence number, finite field, square differences, subconstituent
-/

public section

namespace PaperLib.FiniteField

open _root_.FiniteField

/-! ### 1. Arithmetic Parity for Odd-Square Cardinalities -/

section ArithmeticParity

/-- Every finite type whose cardinality is the square of an odd natural number has cardinality
congruent to `1` modulo `4`. -/
theorem card_mod_four_eq_one_of_card_eq_sq {F : Type*} [Fintype F] {m : ℕ}
    (hm : Odd m) (hcard : Fintype.card F = m ^ 2) :
    Fintype.card F % 4 = 1 := by
  obtain ⟨k, rfl⟩ := hm
  rw [hcard]
  have hsq : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
  omega

end ArithmeticParity

/-! ### 2. Symmetries and Self-Complementary Square-Root Upper Bound -/

section SymmetriesAndUpperBound

variable {F : Type*} [Field F] [Fintype F]

private lemma paleyGraph_isSquare_neg_one (hF : Fintype.card F % 4 = 1) :
    IsSquare (-1 : F) :=
  _root_.FiniteField.isSquare_neg_one_iff.mpr (by omega)

private lemma neg_one_ne_one_of_card_mod_four_eq_one (hF : Fintype.card F % 4 = 1) :
    (-1 : F) ≠ 1 :=
  Ring.neg_one_ne_one_of_char_ne_two (ringChar_ne_two_of_card_mod_four_eq_one hF)

private lemma not_isSquare_mul_iff_isSquare {c d : F} (hF : Fintype.card F % 4 = 1)
    (hc : ¬ IsSquare c) (hd : d ≠ 0) :
    ¬ IsSquare (c * d) ↔ IsSquare d := by
  have h2 : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF
  have hc0 : c ≠ 0 := fun h ↦ hc (h ▸ IsSquare.zero)
  have hc_pow : c ^ (Fintype.card F / 2) = -1 := by
    rcases _root_.FiniteField.pow_dichotomy h2 hc0 with h1 | hm1
    · exact False.elim (hc ((_root_.FiniteField.isSquare_iff h2 hc0).mpr h1))
    · exact hm1
  have hcd0 : c * d ≠ 0 := mul_ne_zero hc0 hd
  rw [_root_.FiniteField.isSquare_iff h2 hcd0, _root_.FiniteField.isSquare_iff h2 hd, mul_pow,
    hc_pow, neg_one_mul]
  have hneg : (-1 : F) ≠ 1 := neg_one_ne_one_of_card_mod_four_eq_one hF
  rcases _root_.FiniteField.pow_dichotomy h2 hd with h1 | hm1
  · rw [h1]
    exact ⟨fun _ ↦ rfl, fun _ ↦ hneg⟩
  · rw [hm1, neg_neg]
    exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ False.elim (hneg h)⟩

/-- `FiniteField.paleyGraph F hF` is vertex-transitive: additive translations `x ↦ x + (v - u)`
are graph automorphisms mapping `u` to `v`. -/
theorem paleyGraph_isVertexTransitive (hF : Fintype.card F % 4 = 1) :
    (paleyGraph F hF).IsVertexTransitive := by
  intro u v
  refine ⟨⟨Equiv.addRight (v - u), ?_⟩, add_sub_cancel u v⟩
  intro a b
  change (paleyGraph F hF).Adj (a + (v - u)) (b + (v - u)) ↔ (paleyGraph F hF).Adj a b
  rw [paleyGraph_adj_iff, paleyGraph_adj_iff, add_sub_add_right_eq_sub, ne_eq, ne_eq,
    add_left_inj]

/-- Every finite field `F` with `Fintype.card F % 4 = 1` contains a non-square element. -/
theorem exists_not_isSquare_of_card_mod_four_eq_one (hF : Fintype.card F % 4 = 1) :
    ∃ c : F, ¬ IsSquare c :=
  _root_.FiniteField.exists_nonsquare (ringChar_ne_two_of_card_mod_four_eq_one hF)

variable (F) in
/-- Multiplication by any non-square `c : F` defines a graph isomorphism from
`FiniteField.paleyGraph F hF` onto its complement `(paleyGraph F hF)ᶜ`. -/
@[expose] def paleyGraphIsoCompl (hF : Fintype.card F % 4 = 1) {c : F} (hc : ¬ IsSquare c) :
    paleyGraph F hF ≃g (paleyGraph F hF)ᶜ where
  toEquiv := Equiv.mulLeft₀ c (fun h ↦ hc (h ▸ IsSquare.zero))
  map_rel_iff' {a b} := by
    have hc0 : c ≠ 0 := fun h ↦ hc (h ▸ IsSquare.zero)
    change (paleyGraph F hF)ᶜ.Adj (c * a) (c * b) ↔ (paleyGraph F hF).Adj a b
    rw [paleyGraph_compl_adj_iff, paleyGraph_adj_iff, ne_eq, ne_eq, mul_right_inj' hc0,
      ← mul_sub]
    by_cases hab : a = b
    · subst hab
      simp
    · simp only [hab, not_false_eq_true, true_and]
      exact not_isSquare_mul_iff_isSquare hF hc (sub_ne_zero.mpr hab)

/-- Forward evaluation of `PaperLib.FiniteField.paleyGraphIsoCompl`. -/
@[simp, grind =]
theorem paleyGraphIsoCompl_apply (hF : Fintype.card F % 4 = 1) {c : F}
    (hc : ¬ IsSquare c) (x : F) :
    paleyGraphIsoCompl F hF hc x = c * x := rfl

/-- Inverse evaluation of `PaperLib.FiniteField.paleyGraphIsoCompl`. -/
@[simp, grind =]
theorem paleyGraphIsoCompl_symm_apply (hF : Fintype.card F % 4 = 1) {c : F}
    (hc : ¬ IsSquare c) (x : F) :
    (paleyGraphIsoCompl F hF hc).symm x = c⁻¹ * x := rfl

/-- Since `FiniteField.paleyGraph F hF` is self-complementary, its clique number equals its
independence number. -/
theorem cliqueNum_paleyGraph_eq_indepNum (hF : Fintype.card F % 4 = 1) :
    (paleyGraph F hF).cliqueNum = (paleyGraph F hF).indepNum := by
  obtain ⟨c, hc⟩ := exists_not_isSquare_of_card_mod_four_eq_one hF
  exact SimpleGraph.cliqueNum_eq_indepNum_of_iso_compl (paleyGraphIsoCompl F hF hc)

/-- Clique-coclique square bound for Paley graphs:
`(paleyGraph F hF).cliqueNum ^ 2 ≤ Fintype.card F`. -/
theorem cliqueNum_paleyGraph_sq_le (hF : Fintype.card F % 4 = 1) :
    (paleyGraph F hF).cliqueNum ^ 2 ≤ Fintype.card F := by
  obtain ⟨c, hc⟩ := exists_not_isSquare_of_card_mod_four_eq_one hF
  have h := (paleyGraph_isVertexTransitive hF).sq_cliqueNum_le_of_iso_compl
    (paleyGraphIsoCompl F hF hc)
  rwa [Nat.card_eq_fintype_card] at h

/-- Square-root upper bound for the clique number of `FiniteField.paleyGraph`:
`(paleyGraph F hF).cliqueNum ≤ Nat.sqrt (Fintype.card F)`. -/
theorem cliqueNum_paleyGraph_le_sqrt (hF : Fintype.card F % 4 = 1) :
    (paleyGraph F hF).cliqueNum ≤ Nat.sqrt (Fintype.card F) :=
  Nat.le_sqrt.mpr (by rw [← sq]; exact cliqueNum_paleyGraph_sq_le hF)

end SymmetriesAndUpperBound

/-! ### 3. Subfield Cliques and Exact Clique Number for Odd-Square Order -/

section SquareOrderClique

private lemma div_two_eq_mul_of_odd_sq {m : ℕ} (hm : Odd m) :
    m ^ 2 / 2 = (m - 1) * ((m + 1) / 2) := by
  obtain ⟨k, rfl⟩ := hm
  have hsq : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
  have h2k : 2 * k + 1 - 1 = 2 * k := by omega
  have hkp1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hsq, h2k, hkp1]
  have hdiv : (2 * (2 * k ^ 2 + 2 * k) + 1) / 2 = 2 * k ^ 2 + 2 * k := by omega
  rw [hdiv]
  ring

private lemma odd_sq_sub_one_eq_mul {m : ℕ} (hm : Odd m) :
    m ^ 2 - 1 = (m - 1) * (m + 1) := by
  obtain ⟨k, rfl⟩ := hm
  have h1 : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
  have h2 : (2 * k + 1 - 1) * (2 * k + 1 + 1) = 4 * k ^ 2 + 4 * k := by
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub]
    ring
  omega

variable {F : Type*} [Field F] [Fintype F]

private lemma three_le_of_odd_card_eq_sq {m : ℕ} (hm : Odd m)
    (hcard : Fintype.card F = m ^ 2) : 3 ≤ m := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  rw [hcard] at h1
  have hm1 : 1 < m := by
    by_contra! hle
    have : m ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  obtain ⟨k, rfl⟩ := hm
  omega

private lemma exists_ringChar_pow_eq_of_card_eq_sq {m : ℕ}
    (hcard : Fintype.card F = m ^ 2) :
    ∃ t : ℕ, m = (ringChar F) ^ t := by
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨n, hp, hpn⟩ := _root_.FiniteField.card F (ringChar F)
  have hdvd : m ∣ (ringChar F) ^ (n : ℕ) :=
    ⟨m, by rw [← sq, ← hcard, hpn]⟩
  obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨t, ht⟩

private lemma frobenius_fixed_isSquare {m : ℕ} (hm : Odd m)
    (hcard : Fintype.card F = m ^ 2) (hF : Fintype.card F % 4 = 1)
    {x : F} (hx : x ^ m = x) : IsSquare x := by
  by_cases hx0 : x = 0
  · subst hx0
    exact IsSquare.zero
  · have h2 : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF
    have hm_pos : 1 ≤ m := hm.pos
    have hxm1 : x ^ (m - 1) = 1 := by
      have hmul : x * x ^ (m - 1) = x * 1 := by
        calc x * x ^ (m - 1) = x ^ (1 + (m - 1)) := by rw [pow_add, pow_one]
          _ = x ^ m := by rw [Nat.add_sub_cancel' hm_pos]
          _ = x := hx
          _ = x * 1 := (mul_one x).symm
      exact mul_left_cancel₀ hx0 hmul
    refine (_root_.FiniteField.isSquare_iff h2 hx0).mpr ?_
    rw [hcard, div_two_eq_mul_of_odd_sq hm, pow_mul, hxm1, one_pow]

private lemma frobenius_fixed_sub {m : ℕ} (hcard : Fintype.card F = m ^ 2)
    {a b : F} (ha : a ^ m = a) (hb : b ^ m = b) : (a - b) ^ m = a - b := by
  obtain ⟨t, ht⟩ := exists_ringChar_pow_eq_of_card_eq_sq (F := F) hcard
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨_, hp, _⟩ := _root_.FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  calc (a - b) ^ m
      = (a - b) ^ ((ringChar F) ^ t) := by rw [ht]
    _ = iterateFrobenius F (ringChar F) t (a - b) :=
        (iterateFrobenius_def (ringChar F) t (a - b)).symm
    _ = iterateFrobenius F (ringChar F) t a - iterateFrobenius F (ringChar F) t b :=
        map_sub _ a b
    _ = a ^ ((ringChar F) ^ t) - b ^ ((ringChar F) ^ t) := rfl
    _ = a ^ m - b ^ m := by rw [ht]
    _ = a - b := by rw [ha, hb]

private lemma card_frobenius_fixed_ge {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m)
    (hcard : Fintype.card F = m ^ 2) [DecidableEq F] :
    m ≤ (Finset.univ.filter (fun x : F ↦ x ^ m = x)).card := by
  let S : Finset F := Finset.univ.filter (fun x : F ↦ x ^ m = x)
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hord_g : orderOf g = m ^ 2 - 1 := by
    rw [hg, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  let h : Fˣ := g ^ (m + 1)
  have hord_h : orderOf h = m - 1 := by
    rw [orderOf_pow, hord_g, odd_sq_sub_one_eq_mul hm,
      Nat.gcd_eq_right (dvd_mul_left (m + 1) (m - 1)), Nat.mul_div_cancel _ (by omega)]
  let f : Fin (m - 1) → F := fun i ↦ ((h ^ (i : ℕ) : Fˣ) : F)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hfin : IsOfFinOrder h := isOfFinOrder_of_finite h
    have hmod := hfin.pow_inj_mod.mp (Units.ext hij)
    rw [hord_h, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
    exact Fin.ext hmod
  let img : Finset F := Finset.univ.image f
  have h0_not : (0 : F) ∉ img := by
    rw [Finset.mem_image]
    rintro ⟨i, -, hi⟩
    exact Units.ne_zero _ hi
  have h0S : (0 : F) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact zero_pow (by omega)
  have himg_sub : img ⊆ S := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, f]
    have hord_pow : h ^ (m - 1) = 1 := hord_h ▸ pow_orderOf_eq_one h
    have hpow_m1 : (h ^ (i : ℕ)) ^ (m - 1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hord_pow, one_pow]
    have hpow_m : (h ^ (i : ℕ)) ^ m = h ^ (i : ℕ) := by
      calc (h ^ (i : ℕ)) ^ m
          = (h ^ (i : ℕ)) ^ (m - 1 + 1) := by rw [show m - 1 + 1 = m by omega]
        _ = (h ^ (i : ℕ)) ^ (m - 1) * h ^ (i : ℕ) := pow_succ _ _
        _ = 1 * h ^ (i : ℕ) := by rw [hpow_m1]
        _ = h ^ (i : ℕ) := one_mul _
    exact_mod_cast congrArg Units.val hpow_m
  have hT_card : (insert (0 : F) img).card = m := by
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ hf_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  exact hT_card.symm.trans_le (Finset.card_le_card (Finset.insert_subset h0S himg_sub))

/-- When `Fintype.card F = m ^ 2` with `Odd m`, the fixed subfield `{x : F | x ^ m = x}` is a
clique of size `m` in `FiniteField.paleyGraph F hF` containing `0` and `1`. -/
theorem exists_paleyGraph_clique_card_eq_of_card_eq_sq {m : ℕ} (hm : Odd m)
    (hcard : Fintype.card F = m ^ 2) (hF : Fintype.card F % 4 = 1) :
    ∃ S : Finset F, (paleyGraph F hF).IsClique (S : Set F) ∧
      (0 : F) ∈ S ∧ (1 : F) ∈ S ∧ S.card = m := by
  classical
  have hm3 : 3 ≤ m := three_le_of_odd_card_eq_sq hm hcard
  let S : Finset F := Finset.univ.filter (fun x : F ↦ x ^ m = x)
  have h0S : (0 : F) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact zero_pow (by omega)
  have h1S : (1 : F) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact one_pow m
  -- Step 1: Fixed elements are closed under subtraction and are squares, so `S` is a clique.
  have hS_clq : (paleyGraph F hF).IsClique (S : Set F) := by
    intro a ha b hb hab
    rw [paleyGraph_adj_iff]
    refine ⟨hab, frobenius_fixed_isSquare hm hcard hF ?_⟩
    exact frobenius_fixed_sub hcard (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  -- Step 2: The self-complementary bound gives `S.card ≤ cliqueNum ≤ m`.
  have hcard_le : S.card ≤ m := by
    have hsq : (paleyGraph F hF).cliqueNum ^ 2 ≤ m ^ 2 := hcard ▸ cliqueNum_paleyGraph_sq_le hF
    have hclq_le : (paleyGraph F hF).cliqueNum ≤ m := by nlinarith
    exact hS_clq.card_le_cliqueNum.trans hclq_le
  -- Step 3: Adjoining `0` to the `(m - 1)`-torsion subgroup of `Fˣ` yields `m ≤ S.card`.
  have hm_le : m ≤ S.card := card_frobenius_fixed_ge hm hm3 hcard
  exact ⟨S, hS_clq, h0S, h1S, le_antisymm hcard_le hm_le⟩

/-- **Broere–Döman–Ridley theorem** (exact clique number for odd-square order): if
`Fintype.card F = m ^ 2` with `Odd m`, then `(paleyGraph F hF).cliqueNum = m`. -/
theorem cliqueNum_paleyGraph_of_card_eq_sq {m : ℕ} (hm : Odd m)
    (hcard : Fintype.card F = m ^ 2) (hF : Fintype.card F % 4 = 1) :
    (paleyGraph F hF).cliqueNum = m := by
  refine le_antisymm ?_ ?_
  · have h := cliqueNum_paleyGraph_sq_le hF
    rw [hcard] at h
    nlinarith
  · obtain ⟨S, hS, _, _, hScard⟩ :=
      exists_paleyGraph_clique_card_eq_of_card_eq_sq (F := F) hm hcard hF
    exact hScard ▸ hS.card_le_cliqueNum

/-- Exact independence number for odd-square order: if `Fintype.card F = m ^ 2` with `Odd m`,
then `(paleyGraph F hF).indepNum = m`. -/
theorem indepNum_paleyGraph_of_card_eq_sq {m : ℕ} (hm : Odd m)
    (hcard : Fintype.card F = m ^ 2) (hF : Fintype.card F % 4 = 1) :
    (paleyGraph F hF).indepNum = m := by
  rw [← cliqueNum_paleyGraph_eq_indepNum hF]
  exact cliqueNum_paleyGraph_of_card_eq_sq hm hcard hF

end SquareOrderClique

/-! ### 4. Induced Square-Unit Subgraph and Sub-Clique Bounds -/

section SquareUnitSubgraph

variable {F : Type*} [Field F]

variable (F) in
/-- The set of field elements `u ∉ {0, 1}` such that both `u` and `u - 1` are squares in `F`. -/
@[expose] def paleySquareUnitSet : Set F :=
  {u : F | u ≠ 0 ∧ u ≠ 1 ∧ IsSquare u ∧ IsSquare (u - 1)}

/-- Membership characterization for `PaperLib.FiniteField.paleySquareUnitSet`. -/
@[grind =]
theorem mem_paleySquareUnitSet_iff {u : F} :
    u ∈ paleySquareUnitSet F ↔ u ≠ 0 ∧ u ≠ 1 ∧ IsSquare u ∧ IsSquare (u - 1) := Iff.rfl

/-- An element of `paleySquareUnitSet F` is nonzero. -/
theorem ne_zero_of_mem_paleySquareUnitSet {u : F} (hu : u ∈ paleySquareUnitSet F) : u ≠ 0 :=
  hu.1

/-- An element of `paleySquareUnitSet F` is not equal to `1`. -/
theorem ne_one_of_mem_paleySquareUnitSet {u : F} (hu : u ∈ paleySquareUnitSet F) : u ≠ 1 :=
  hu.2.1

/-- Every element of `paleySquareUnitSet F` is a square in `F`. -/
theorem isSquare_of_mem_paleySquareUnitSet {u : F} (hu : u ∈ paleySquareUnitSet F) : IsSquare u :=
  hu.2.2.1

/-- For every `u ∈ paleySquareUnitSet F`, `u - 1` is a square in `F`. -/
theorem isSquare_sub_one_of_mem_paleySquareUnitSet {u : F} (hu : u ∈ paleySquareUnitSet F) :
    IsSquare (u - 1) :=
  hu.2.2.2

/-- Introduction rule for membership in `PaperLib.FiniteField.paleySquareUnitSet`. -/
theorem mem_paleySquareUnitSet_of_ne {u : F} (h0 : u ≠ 0) (h1 : u ≠ 1)
    (hu : IsSquare u) (hu1 : IsSquare (u - 1)) : u ∈ paleySquareUnitSet F :=
  ⟨h0, h1, hu, hu1⟩

variable [Fintype F]

private lemma isSquare_neg_iff {x : F} (hF : Fintype.card F % 4 = 1) :
    IsSquare (-x) ↔ IsSquare x := by
  have hneg : IsSquare (-1 : F) := paleyGraph_isSquare_neg_one hF
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [neg_one_mul, neg_neg] using hneg.mul h
  · simpa only [neg_one_mul] using hneg.mul h

/-- When `Fintype.card F % 4 = 1`, `PaperLib.FiniteField.paleySquareUnitSet F` coincides with the
common neighborhood of `0` and `1` in `FiniteField.paleyGraph F hF`. -/
theorem paleySquareUnitSet_eq_inter_neighborSet (hF : Fintype.card F % 4 = 1) :
    paleySquareUnitSet F =
      (paleyGraph F hF).neighborSet 0 ∩ (paleyGraph F hF).neighborSet 1 := by
  ext u
  rw [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet,
    paleyGraph_adj_iff, paleyGraph_adj_iff, mem_paleySquareUnitSet_iff]
  simp only [zero_sub, ne_comm (a := (0 : F)), ne_comm (a := (1 : F)),
    isSquare_neg_iff hF, show (1 : F) - u = -(u - 1) by ring]
  tauto

variable (F) in
/-- The subgraph of `FiniteField.paleyGraph F hF` induced on
`PaperLib.FiniteField.paleySquareUnitSet F`, whose vertices are elements `u ∉ {0, 1}` with both `u`
and `u - 1` squares in `F`. -/
@[expose] def paleySquareUnitSubgraph (hF : Fintype.card F % 4 = 1) :
    SimpleGraph (paleySquareUnitSet F) :=
  (paleyGraph F hF).induce (paleySquareUnitSet F)

/-- Adjacency characterization for `PaperLib.FiniteField.paleySquareUnitSubgraph`. -/
@[grind =]
theorem paleySquareUnitSubgraph_adj_iff (hF : Fintype.card F % 4 = 1)
    {u v : paleySquareUnitSet F} :
    (paleySquareUnitSubgraph F hF).Adj u v ↔
      u ≠ v ∧ IsSquare ((u : F) - (v : F)) := by
  rw [paleySquareUnitSubgraph, SimpleGraph.induce_adj, paleyGraph_adj_iff,
    Subtype.coe_injective.ne_iff]

/-- Cliques in `PaperLib.FiniteField.paleySquareUnitSubgraph F hF` correspond to cliques of
`FiniteField.paleyGraph F hF` contained in `PaperLib.FiniteField.paleySquareUnitSet F`. -/
theorem isClique_paleySquareUnitSubgraph_iff (hF : Fintype.card F % 4 = 1)
    {T : Set (paleySquareUnitSet F)} :
    (paleySquareUnitSubgraph F hF).IsClique T ↔
      (paleyGraph F hF).IsClique (Subtype.val '' T) := by
  rw [paleySquareUnitSubgraph, SimpleGraph.isClique_induce_iff]

/-- Every finite clique in `paleySquareUnitSet F` extends by `{0, 1}` to a clique of
`paleyGraph F hF`, hence has cardinality at most `(paleyGraph F hF).cliqueNum - 2`. -/
theorem card_le_cliqueNum_sub_two_of_square_one_clique (hF : Fintype.card F % 4 = 1)
    {S : Finset F}
    (hmem : ∀ u ∈ S, u ≠ 0 ∧ u ≠ 1 ∧ IsSquare u ∧ IsSquare (u - 1))
    (hclq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → IsSquare (u - v)) :
    S.card ≤ (paleyGraph F hF).cliqueNum - 2 := by
  classical
  let T : Finset F := insert 0 (insert 1 S)
  have h1S : (1 : F) ∉ S := fun h ↦ (hmem 1 h).2.1 rfl
  have h0_ins : (0 : F) ∉ insert (1 : F) S := by
    rw [Finset.mem_insert]
    rintro (h01 | h0S)
    · exact zero_ne_one h01
    · exact (hmem 0 h0S).1 rfl
  have hS_clq : (paleyGraph F hF).IsClique (S : Set F) := fun a ha b hb hab ↦
    (paleyGraph_adj_iff hF).mpr ⟨hab, hclq a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hab⟩
  have h1S_clq : (paleyGraph F hF).IsClique ((insert (1 : F) S : Finset F) : Set F) := by
    rw [Finset.coe_insert, SimpleGraph.isClique_insert]
    refine ⟨hS_clq, fun u hu _ ↦ ?_⟩
    exact ((paleyGraph F hF).adj_comm _ _).mp ((paleyGraph_adj_iff hF).mpr
      ⟨(hmem u (Finset.mem_coe.mp hu)).2.1, (hmem u (Finset.mem_coe.mp hu)).2.2.2⟩)
  have hT_clq : (paleyGraph F hF).IsClique (T : Set F) := by
    change (paleyGraph F hF).IsClique ((insert (0 : F) (insert 1 S) : Finset F) : Set F)
    rw [Finset.coe_insert, SimpleGraph.isClique_insert]
    refine ⟨h1S_clq, fun v hv _ ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_insert] at hv
    rcases hv with rfl | hvS
    · exact ((paleyGraph F hF).adj_comm _ _).mp
        ((paleyGraph_adj_iff hF).mpr ⟨one_ne_zero, ⟨1, by simp⟩⟩)
    · refine ((paleyGraph F hF).adj_comm _ _).mp ((paleyGraph_adj_iff hF).mpr
        ⟨(hmem v hvS).1, ?_⟩)
      rw [sub_zero]
      exact (hmem v hvS).2.2.1
  have hT_card : T.card = S.card + 2 := by
    change (insert (0 : F) (insert 1 S)).card = S.card + 2
    rw [Finset.card_insert_of_notMem h0_ins, Finset.card_insert_of_notMem h1S]
  have hle : S.card + 2 ≤ (paleyGraph F hF).cliqueNum := hT_card ▸ hT_clq.card_le_cliqueNum
  omega

/-- Over a finite field of odd-square order `m ^ 2`, every clique inside `paleySquareUnitSet F`
has cardinality at most `m - 2`. -/
theorem card_le_sub_two_of_square_one_clique {m : ℕ} (hm : Odd m)
    (hcard : Fintype.card F = m ^ 2) (hF : Fintype.card F % 4 = 1) {S : Finset F}
    (hmem : ∀ u ∈ S, u ≠ 0 ∧ u ≠ 1 ∧ IsSquare u ∧ IsSquare (u - 1))
    (hclq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → IsSquare (u - v)) :
    S.card ≤ m - 2 := by
  have hle := card_le_cliqueNum_sub_two_of_square_one_clique hF hmem hclq
  rwa [cliqueNum_paleyGraph_of_card_eq_sq hm hcard hF] at hle

/-- The clique number of `PaperLib.FiniteField.paleySquareUnitSubgraph F hF` is at most
`(paleyGraph F hF).cliqueNum - 2`. -/
theorem cliqueNum_paleySquareUnitSubgraph_le (hF : Fintype.card F % 4 = 1) :
    (paleySquareUnitSubgraph F hF).cliqueNum ≤ (paleyGraph F hF).cliqueNum - 2 := by
  classical
  obtain ⟨K, hK⟩ := (paleySquareUnitSubgraph F hF).exists_isNClique_cliqueNum
  let S : Finset F := K.map ⟨Subtype.val, Subtype.val_injective⟩
  have hmem : ∀ u ∈ S, u ≠ 0 ∧ u ≠ 1 ∧ IsSquare u ∧ IsSquare (u - 1) := by
    intro u hu
    rw [Finset.mem_map] at hu
    obtain ⟨x, _, rfl⟩ := hu
    exact mem_paleySquareUnitSet_iff.mp x.2
  have hclq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → IsSquare (u - v) := by
    intro u hu v hv huv
    rw [Finset.mem_map] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    have hxy : x ≠ y := fun h ↦ huv (congrArg Subtype.val h)
    exact ((paleySquareUnitSubgraph_adj_iff hF).mp (hK.isClique hx hy hxy)).2
  have hS_card : S.card = (paleySquareUnitSubgraph F hF).cliqueNum := by
    rw [Finset.card_map, hK.card_eq]
  exact hS_card ▸ card_le_cliqueNum_sub_two_of_square_one_clique hF hmem hclq

/-- Square-root upper bound on the clique number of
`PaperLib.FiniteField.paleySquareUnitSubgraph`:
`(paleySquareUnitSubgraph F hF).cliqueNum ≤ Nat.sqrt (Fintype.card F) - 2`. -/
theorem cliqueNum_paleySquareUnitSubgraph_le_sqrt_sub_two (hF : Fintype.card F % 4 = 1) :
    (paleySquareUnitSubgraph F hF).cliqueNum ≤ Nat.sqrt (Fintype.card F) - 2 :=
  (cliqueNum_paleySquareUnitSubgraph_le hF).trans
    (Nat.sub_le_sub_right (cliqueNum_paleyGraph_le_sqrt hF) 2)

/-- For `Fintype.card F = m ^ 2` with `Odd m`, there exists a clique `S : Finset F` of size
`m - 2` inside `paleySquareUnitSet F`. -/
theorem exists_square_one_sub_clique_card_eq {m : ℕ} (hm : Odd m)
    (hcard : Fintype.card F = m ^ 2) (hF : Fintype.card F % 4 = 1) :
    ∃ S : Finset F, S.card = m - 2 ∧
      (∀ u ∈ S, u ≠ 0 ∧ u ≠ 1 ∧ IsSquare u ∧ IsSquare (u - 1)) ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → IsSquare (u - v)) := by
  classical
  obtain ⟨S₀, hS₀_clq, h0, h1, hS₀_card⟩ :=
    exists_paleyGraph_clique_card_eq_of_card_eq_sq (F := F) hm hcard hF
  let S : Finset F := (S₀.erase 1).erase 0
  have hS_card : S.card = m - 2 := by
    change ((S₀.erase 1).erase 0).card = m - 2
    have h0_mem : (0 : F) ∈ S₀.erase 1 := Finset.mem_erase.mpr ⟨zero_ne_one, h0⟩
    rw [Finset.card_erase_of_mem h0_mem, Finset.card_erase_of_mem h1, hS₀_card]
    omega
  have hmem : ∀ u ∈ S, u ≠ 0 ∧ u ≠ 1 ∧ IsSquare u ∧ IsSquare (u - 1) := by
    intro u hu
    rw [Finset.mem_erase, Finset.mem_erase] at hu
    obtain ⟨hu0, hu1, huS₀⟩ := hu
    have hsq0 : IsSquare u := by
      have h := ((paleyGraph_adj_iff hF).mp (hS₀_clq huS₀ h0 hu0)).2
      rwa [sub_zero] at h
    have hsq1 : IsSquare (u - 1) := ((paleyGraph_adj_iff hF).mp (hS₀_clq huS₀ h1 hu1)).2
    exact ⟨hu0, hu1, hsq0, hsq1⟩
  have hclq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → IsSquare (u - v) := by
    intro u hu v hv huv
    rw [Finset.mem_erase, Finset.mem_erase] at hu hv
    exact ((paleyGraph_adj_iff hF).mp (hS₀_clq hu.2.2 hv.2.2 huv)).2
  exact ⟨S, hS_card, hmem, hclq⟩

/-- Exact clique number of `PaperLib.FiniteField.paleySquareUnitSubgraph F hF` for finite fields of
odd-square order `Fintype.card F = m ^ 2`:
`(paleySquareUnitSubgraph F hF).cliqueNum = m - 2`. -/
theorem cliqueNum_paleySquareUnitSubgraph_eq {m : ℕ} (hm : Odd m)
    (hcard : Fintype.card F = m ^ 2) (hF : Fintype.card F % 4 = 1) :
    (paleySquareUnitSubgraph F hF).cliqueNum = m - 2 := by
  classical
  refine le_antisymm ?_ ?_
  · have hle := cliqueNum_paleySquareUnitSubgraph_le hF
    rwa [cliqueNum_paleyGraph_of_card_eq_sq hm hcard hF] at hle
  · obtain ⟨S, hS_card, hmem, hclq⟩ := exists_square_one_sub_clique_card_eq (F := F) hm hcard hF
    let T : Finset (paleySquareUnitSet F) := S.subtype (· ∈ paleySquareUnitSet F)
    have hT_clq : (paleySquareUnitSubgraph F hF).IsClique (T : Set (paleySquareUnitSet F)) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_subtype] at hx hy
      rw [paleySquareUnitSubgraph_adj_iff]
      exact ⟨hxy, hclq x.1 hx y.1 hy (Subtype.coe_injective.ne hxy)⟩
    have hT_card : T.card = m - 2 := by
      change (S.subtype (· ∈ paleySquareUnitSet F)).card = m - 2
      rw [Finset.card_subtype, Finset.filter_true_of_mem fun u hu ↦
        mem_paleySquareUnitSet_iff.mpr (hmem u hu), hS_card]
    exact hT_card ▸ hT_clq.card_le_cliqueNum

end SquareUnitSubgraph

/-! ### 5. Concrete Evaluations on `GaloisField 3 2` and `GaloisField 5 2` -/

section ConcreteEvaluations

private lemma galoisField_sq_card (p : ℕ) [Fact p.Prime] [Fintype (GaloisField p 2)] :
    Fintype.card (GaloisField p 2) = p ^ 2 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card p 2 (by decide)]

private lemma galoisField_sq_cliqueNum {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {instF : Fintype (GaloisField p 2)}
    (hF : @Fintype.card (GaloisField p 2) instF % 4 = 1) :
    (@paleyGraph (GaloisField p 2) _ instF hF).cliqueNum = p :=
  @cliqueNum_paleyGraph_of_card_eq_sq (GaloisField p 2) _ instF p hp
    (@galoisField_sq_card p _ instF) hF

private lemma galoisField_sq_indepNum {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {instF : Fintype (GaloisField p 2)}
    (hF : @Fintype.card (GaloisField p 2) instF % 4 = 1) :
    (@paleyGraph (GaloisField p 2) _ instF hF).indepNum = p :=
  @indepNum_paleyGraph_of_card_eq_sq (GaloisField p 2) _ instF p hp
    (@galoisField_sq_card p _ instF) hF

private lemma galoisField_sq_subCliqueNum {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {instF : Fintype (GaloisField p 2)}
    (hF : @Fintype.card (GaloisField p 2) instF % 4 = 1) :
    (@paleySquareUnitSubgraph (GaloisField p 2) _ instF hF).cliqueNum = p - 2 :=
  @cliqueNum_paleySquareUnitSubgraph_eq (GaloisField p 2) _ instF p hp
    (@galoisField_sq_card p _ instF) hF

/-- Concrete evaluation on `GaloisField 3 2` (`|GF(9)| = 3 ^ 2`):
the Paley graph over `GF(9)` has clique number `3`. -/
theorem cliqueNum_paleyGraph_gf9 :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fintype (GaloisField 3 2) := Fintype.ofFinite _
    (paleyGraph (GaloisField 3 2) (by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
      decide)).cliqueNum = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact galoisField_sq_cliqueNum (by decide) _

/-- Concrete evaluation on `GaloisField 3 2` (`|GF(9)| = 3 ^ 2`):
the Paley graph over `GF(9)` has independence number `3`. -/
theorem indepNum_paleyGraph_gf9 :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fintype (GaloisField 3 2) := Fintype.ofFinite _
    (paleyGraph (GaloisField 3 2) (by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
      decide)).indepNum = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact galoisField_sq_indepNum (by decide) _

/-- Concrete square-unit subconstituent evaluation on `GaloisField 3 2` (`|GF(9)| = 3 ^ 2`):
`paleySquareUnitSubgraph` has clique number `1`. -/
theorem cliqueNum_paleySquareUnitSubgraph_gf9 :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fintype (GaloisField 3 2) := Fintype.ofFinite _
    (paleySquareUnitSubgraph (GaloisField 3 2) (by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
      decide)).cliqueNum = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact galoisField_sq_subCliqueNum (by decide) _

/-- Concrete evaluation on `GaloisField 5 2` (`|GF(25)| = 5 ^ 2`):
the Paley graph over `GF(25)` has clique number `5`. -/
theorem cliqueNum_paleyGraph_gf25 :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have : Fintype (GaloisField 5 2) := Fintype.ofFinite _
    (paleyGraph (GaloisField 5 2) (by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 5 2 (by decide)]
      decide)).cliqueNum = 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact galoisField_sq_cliqueNum (by decide) _

/-- Concrete evaluation on `GaloisField 5 2` (`|GF(25)| = 5 ^ 2`):
the Paley graph over `GF(25)` has independence number `5`. -/
theorem indepNum_paleyGraph_gf25 :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have : Fintype (GaloisField 5 2) := Fintype.ofFinite _
    (paleyGraph (GaloisField 5 2) (by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 5 2 (by decide)]
      decide)).indepNum = 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact galoisField_sq_indepNum (by decide) _

/-- Concrete square-unit subconstituent evaluation on `GaloisField 5 2` (`|GF(25)| = 5 ^ 2`):
`paleySquareUnitSubgraph` has clique number `3`. -/
theorem cliqueNum_paleySquareUnitSubgraph_gf25 :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have : Fintype (GaloisField 5 2) := Fintype.ofFinite _
    (paleySquareUnitSubgraph (GaloisField 5 2) (by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 5 2 (by decide)]
      decide)).cliqueNum = 3 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact galoisField_sq_subCliqueNum (by decide) _

end ConcreteEvaluations

end PaperLib.FiniteField
