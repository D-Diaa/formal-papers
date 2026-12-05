/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ClassifyingSpace.FiniteCyclic
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring
public import TauCeti.AlgebraicTopology.Cohomology.Bockstein

import PaperLib.RepresentationTheory.Homological.CupProduct.Properties
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.Data.ZMod.QuotientRing

/-!
# Cohomology, Cup Squares, Quotient Inflation, and Mod-2 Bocksteins of $C_{2^n}$ and $BC_{2^n}$

This module specializes the two-periodic cohomology of finite cyclic groups, the group-cohomology
cup product, and the singular Bockstein long exact sequence to cyclic $2$-power groups
`C_{2^n} = Multiplicative (ZMod (2 ^ n))` and their Milnor classifying spaces `BC_{2^n}` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Canonical generators (`Section 1`)**: `cyclicTwoPowGen n = Multiplicative.ofAdd 1` generates
   `Multiplicative (ZMod (2 ^ n))`, giving explicit nonzero generators
   `PaperLib.AlgebraicTopology.cyclicTwoPowGenOne n hn` in `H^1(C_{2^n}, ZMod 2)` and
   `PaperLib.AlgebraicTopology.cyclicTwoPowGenTwo n hn` in `H^2(C_{2^n}, ZMod 2)` for `1 ≤ n`,
   together with their classifying-space counterparts
   `PaperLib.AlgebraicTopology.classifyingSpaceTwoPowGenOne n hn` and
   `PaperLib.AlgebraicTopology.classifyingSpaceTwoPowGenTwo n hn` in
   `H^1(BC_{2^n}; ZMod 2)` and `H^2(BC_{2^n}; ZMod 2)`.
2. **Mod-2 cup-square dichotomy (`Section 2`)**: Expressing `cyclicTwoPowGenOne` via the partial
   norm `1`-cocycle `x ↦ ((Multiplicative.toAdd x).val : ZMod 2)` and its cup square via
   `PaperLib.AlgebraicTopology.cyclicTwoPowCupSquareCocycle`, we show `u ⌣ u = 0` for `n ≥ 2`
   (cobounded by the halving `1`-cochain `x ↦ ((cyclicLog _ _ x / 2 : ℕ) : ZMod 2)`) while
   `u ⌣ u = cyclicTwoPowGenTwo 1` (and hence `u ⌣ u ≠ 0`) at `n = 1`, yielding the equivalence
   `PaperLib.AlgebraicTopology.trivialCup_cyclicTwoPowGenOne_self_eq_zero_iff`.
3. **Quotient inflation maps (`Section 3`)**: For `k ≤ n`, the quotient surjection
   `PaperLib.AlgebraicTopology.cyclicTwoPowQuotHom hkn : C_{2^n} ↠ C_{2^k}` preserves
   `cyclicTwoPowGenOne` in degree `1`, while for `k < n` the degree-`2` pullback map vanishes
   identically on `H^2(C_{2^k}, ZMod 2)` and on `H^2(BC_{2^k}; ZMod 2)`.
4. **Mod-2 Bockstein sequence (`Section 4`)**: Constructing the short exact sequence
   `PaperLib.AlgebraicTopology.zmodTwoFourShortComplex` (`0 → ZMod 2 → ZMod 4 → ZMod 2 → 0`) in
   `ModuleCat.{0} ℤ` (`PaperLib.AlgebraicTopology.shortExact_zmodTwoFourShortComplex`), we identify
   `H^2(C_{2^n}, ZMod 4) ≃ₗ[ℤ] ZMod 4` and `H^2(BC_{2^n}; ZMod 4) ≃ₗ[ℤ] ZMod 4` for `n ≥ 2`
   (contrasting with `≃ₗ[ℤ] ZMod 2` at `n = 1`), prove that
   `β : H^1(BC_{2^n}; ZMod 2) → H^2(BC_{2^n}; ZMod 2)` vanishes for `n ≥ 2` while being nonzero
   at `n = 1`, and prove surjectivity (`Epi`) of
   `g_* : H^2(BC_{2^n}; ZMod 4) → H^2(BC_{2^n}; ZMod 2)` and consequent vanishing of
   `β : H^2(BC_{2^n}; ZMod 2) → H^3(BC_{2^n}; ZMod 2)` for all `n ≥ 0`.

## Main definitions

* `PaperLib.AlgebraicTopology.cyclicTwoPowGen`,
  `PaperLib.AlgebraicTopology.cyclicTwoPowGenOne`,
  `PaperLib.AlgebraicTopology.cyclicTwoPowGenTwo`,
  `PaperLib.AlgebraicTopology.classifyingSpaceTwoPowGenOne`,
  `PaperLib.AlgebraicTopology.classifyingSpaceTwoPowGenTwo`.
* `PaperLib.AlgebraicTopology.cyclicTwoPowGenOneCocycle`,
  `PaperLib.AlgebraicTopology.cyclicTwoPowCupSquareCocycle`.
* `PaperLib.AlgebraicTopology.cyclicTwoPowQuotHom`.
* `PaperLib.AlgebraicTopology.zmodTwoFourShortComplex`,
  `PaperLib.AlgebraicTopology.groupCohomologyCyclicTwoPowZMod4Two`,
  `PaperLib.AlgebraicTopology.classifyingSpaceSingularCohomologyCyclicTwoPowZMod4Two`,
  `PaperLib.AlgebraicTopology.groupCohomologyCyclicTwoZMod4Two`.

## Main results

* `PaperLib.AlgebraicTopology.forall_mem_zpowers_cyclicTwoPowGen`,
  `PaperLib.AlgebraicTopology.cyclicTwoPowGenOne_ne_zero`,
  `PaperLib.AlgebraicTopology.cyclicTwoPowGenTwo_ne_zero`,
  `PaperLib.AlgebraicTopology.classifyingSpaceTwoPowGenOne_ne_zero`,
  `PaperLib.AlgebraicTopology.classifyingSpaceTwoPowGenTwo_ne_zero`.
* `PaperLib.AlgebraicTopology.trivialCup_cyclicTwoPowGenOne_self_eq_H2Pi`,
  `PaperLib.AlgebraicTopology.trivialCup_cyclicTwoPowGenOne_self_eq_zero_of_two_le`,
  `PaperLib.AlgebraicTopology.trivialCup_cyclicTwoPowGenOne_self_eq_genTwo_of_eq_one`,
  `PaperLib.AlgebraicTopology.trivialCup_cyclicTwoPowGenOne_self_eq_zero_iff`.
* `PaperLib.AlgebraicTopology.map_cyclicTwoPowQuotHom_genOne`,
  `PaperLib.AlgebraicTopology.map_cyclicTwoPowQuotHom_two_eq_zero`,
  `PaperLib.AlgebraicTopology.singularCohomologyMap_cyclicTwoPowQuotHom_genOne`,
  `PaperLib.AlgebraicTopology.singularCohomologyMap_cyclicTwoPowQuotHom_two_eq_zero`.
* `PaperLib.AlgebraicTopology.shortExact_zmodTwoFourShortComplex`,
  `PaperLib.AlgebraicTopology.epi_singularCohomology_zmodTwoFourShortComplex_g_two`,
  `PaperLib.AlgebraicTopology.singularCohomologyBockstein_cyclicTwoPow_one_two_eq_zero`,
  `PaperLib.AlgebraicTopology.singularCohomologyBockstein_cyclicTwo_one_two_ne_zero`,
  `PaperLib.AlgebraicTopology.singularCohomologyBockstein_cyclicTwoPow_two_three_eq_zero`.

## References

* [A. Adem and R. J. Milgram, *Cohomology of Finite Groups*][adem_milgram_1994]
  (DOI: `10.1007/978-3-662-06282-1`)
* [K. S. Brown, *Cohomology of Groups*][brown_1982]
  (DOI: `10.1007/978-1-4684-9327-6`)
* [A. Hatcher, *Algebraic Topology*][hatcher_2002]
  (ISBN `0-521-79540-0`)
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology

open TauCeti CategoryTheory Limits MonoidalCategory Rep Rep.FiniteCyclicGroup groupCohomology
open scoped Pointwise

/-! ### Section 1: Canonical Generator and Mod-2 Cohomology Generators -/

section Generators

/-- The canonical generator `Multiplicative.ofAdd 1` of the cyclic `2`-power group
`Multiplicative (ZMod (2 ^ n))`. -/
@[expose]
def cyclicTwoPowGen (n : ℕ) : Multiplicative (ZMod (2 ^ n)) :=
  Multiplicative.ofAdd 1

/-- Definitional unfolding of `cyclicTwoPowGen`. -/
theorem cyclicTwoPowGen_def (n : ℕ) : cyclicTwoPowGen n = Multiplicative.ofAdd 1 := by rfl

/-- Every element of `Multiplicative (ZMod (2 ^ n))` lies in the cyclic subgroup generated by
`cyclicTwoPowGen n`. -/
theorem forall_mem_zpowers_cyclicTwoPowGen (n : ℕ) (x : Multiplicative (ZMod (2 ^ n))) :
    x ∈ Subgroup.zpowers (cyclicTwoPowGen n) := by
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨((Multiplicative.toAdd x).val : ℤ), ?_⟩
  change (cyclicTwoPowGen n) ^ ((Multiplicative.toAdd x).val : ℤ) = x
  rw [cyclicTwoPowGen_def, ← ofAdd_zsmul, zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val,
    ofAdd_toAdd]

/-- The cardinality of `Multiplicative (ZMod (2 ^ n))` equals `2 ^ n`. -/
@[grind =]
theorem natCard_multiplicative_zmod_pow (n : ℕ) :
    Nat.card (Multiplicative (ZMod (2 ^ n))) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- The order of the canonical generator `cyclicTwoPowGen n` is `2 ^ n`. -/
@[simp, grind =]
theorem orderOf_cyclicTwoPowGen (n : ℕ) : orderOf (cyclicTwoPowGen n) = 2 ^ n := by
  rw [orderOf_eq_card_of_forall_mem_zpowers (forall_mem_zpowers_cyclicTwoPowGen n),
    natCard_multiplicative_zmod_pow]

/-- Raising `cyclicTwoPowGen n` to a natural power `r` yields
`Multiplicative.ofAdd (r : ZMod (2 ^ n))`. -/
@[simp, grind =]
theorem cyclicTwoPowGen_pow (n r : ℕ) :
    (cyclicTwoPowGen n) ^ r = Multiplicative.ofAdd (r : ZMod (2 ^ n)) := by
  rw [cyclicTwoPowGen_def, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

private theorem cyclicLog_cyclicTwoPowGen (n : ℕ) (x : Multiplicative (ZMod (2 ^ n))) :
    cyclicLog (cyclicTwoPowGen n) (forall_mem_zpowers_cyclicTwoPowGen n) x =
      (Multiplicative.toAdd x).val := by
  have hx : x = (cyclicTwoPowGen n) ^ (Multiplicative.toAdd x).val := by
    rw [cyclicTwoPowGen_pow, ZMod.natCast_zmod_val, ofAdd_toAdd]
  conv_lhs => rw [hx]
  rw [cyclicLog_pow, orderOf_cyclicTwoPowGen]
  exact Nat.mod_eq_of_lt (ZMod.val_lt _)

private theorem norm_trivial_apply_eq (k : Type) [CommRing k]
    (n : ℕ) (M : Type) [AddCommGroup M] [Module k M] (x : M) :
    (Rep.trivial k (Multiplicative (ZMod (2 ^ n))) M).norm.asHom.hom x =
      (Nat.card (Multiplicative (ZMod (2 ^ n))) : k) • x := by
  rw [Rep.norm_apply, Representation.norm, LinearMap.sum_apply]
  simpa [Nat.card_eq_fintype_card] using (Nat.cast_smul_eq_nsmul k (2 ^ n) x).symm

private theorem two_pow_cast_zmod_two_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.card (Multiplicative (ZMod (2 ^ n))) : ℕ) : ZMod 2) = 0 := by
  rw [natCard_multiplicative_zmod_pow, ZMod.natCast_eq_zero_iff]
  exact dvd_pow_self 2 (Nat.ne_of_gt hn)

private theorem one_mem_torsionBy_cyclicTwoPow {n : ℕ} (hn : 1 ≤ n) :
    (1 : ZMod 2) ∈ Submodule.torsionBy (ZMod 2) (ZMod 2)
      (Nat.card (Multiplicative (ZMod (2 ^ n))) : ZMod 2) := by
  rw [Submodule.mem_torsionBy_iff, two_pow_cast_zmod_two_eq_zero hn, zero_smul]

private theorem one_mem_ker_norm_cyclicTwoPow (k : Type) [CommRing k]
    (n : ℕ) [Module k (ZMod 2)]
    (hchar : (Nat.card (Multiplicative (ZMod (2 ^ n))) : k) • (1 : ZMod 2) = 0) :
    (1 : ZMod 2) ∈ LinearMap.ker
      (Rep.trivial k (Multiplicative (ZMod (2 ^ n))) (ZMod 2)).norm.asHom.hom.toLinearMap := by
  rw [LinearMap.mem_ker]
  exact (norm_trivial_apply_eq k n (ZMod 2) 1).trans hchar

/-- The canonical nonzero generator of `H^1(C_{2^n}, ZMod 2)` for `1 ≤ n`. -/
def cyclicTwoPowGenOne (n : ℕ) (hn : 1 ≤ n) :
    groupCohomology (Rep.trivial (ZMod 2) (Multiplicative (ZMod (2 ^ n))) (ZMod 2)) 1 :=
  (groupCohomologyTrivialLinearEquivOdd (ZMod 2) (ZMod 2) (cyclicTwoPowGen n)
    (forall_mem_zpowers_cyclicTwoPowGen n) 1 odd_one).symm
    ⟨1, one_mem_torsionBy_cyclicTwoPow hn⟩

/-- Definitional characterization of `cyclicTwoPowGenOne`. -/
theorem cyclicTwoPowGenOne_def (n : ℕ) (hn : 1 ≤ n) :
    cyclicTwoPowGenOne n hn =
      (groupCohomologyTrivialLinearEquivOdd (ZMod 2) (ZMod 2) (cyclicTwoPowGen n)
        (forall_mem_zpowers_cyclicTwoPowGen n) 1 odd_one).symm
        ⟨1, by exact one_mem_torsionBy_cyclicTwoPow hn⟩ := by rfl

/-- Expression of `cyclicTwoPowGenOne` as the image of `1` under `groupCohomologyπOdd`. -/
theorem cyclicTwoPowGenOne_eq_groupCohomologyPiOdd (n : ℕ) (hn : 1 ≤ n) :
    cyclicTwoPowGenOne n hn =
      groupCohomologyπOdd (Rep.trivial (ZMod 2) (Multiplicative (ZMod (2 ^ n))) (ZMod 2))
        (cyclicTwoPowGen n) (forall_mem_zpowers_cyclicTwoPowGen n) 1 odd_one
        ⟨1, by exact one_mem_ker_norm_cyclicTwoPow (ZMod 2) n (by
          rw [two_pow_cast_zmod_two_eq_zero hn, zero_smul])⟩ := by
  rw [cyclicTwoPowGenOne_def, groupCohomologyTrivialLinearEquivOdd_symm_apply]

/-- For `1 ≤ n`, the generator `cyclicTwoPowGenOne n hn` is nonzero in `H^1(C_{2^n}, ZMod 2)`. -/
theorem cyclicTwoPowGenOne_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    cyclicTwoPowGenOne n hn ≠ 0 := by
  rw [cyclicTwoPowGenOne_def, Ne, LinearEquiv.map_eq_zero_iff]
  intro h
  exact one_ne_zero (congrArg Subtype.val h)

/-- The canonical nonzero generator of `H^2(C_{2^n}, ZMod 2)` for `1 ≤ n`. -/
def cyclicTwoPowGenTwo (n : ℕ) (hn : 1 ≤ n) :
    groupCohomology (Rep.trivial (ZMod 2) (Multiplicative (ZMod (2 ^ n))) (ZMod 2)) 2 :=
  (groupCohomologyTrivialLinearEquivEven (ZMod 2) (ZMod 2) (cyclicTwoPowGen n)
    (forall_mem_zpowers_cyclicTwoPowGen n) 2 even_two).symm
    ((Submodule.quotEquivOfEq _ ⊥ (by
      rw [two_pow_cast_zmod_two_eq_zero hn, zero_smul, Submodule.zero_eq_bot])).symm
      (Submodule.Quotient.mk 1))

/-- Definitional characterization of `cyclicTwoPowGenTwo`. -/
theorem cyclicTwoPowGenTwo_def (n : ℕ) (hn : 1 ≤ n) :
    cyclicTwoPowGenTwo n hn =
      (groupCohomologyTrivialLinearEquivEven (ZMod 2) (ZMod 2) (cyclicTwoPowGen n)
        (forall_mem_zpowers_cyclicTwoPowGen n) 2 even_two).symm
        (Submodule.Quotient.mk 1) := by rfl

/-- Expression of `cyclicTwoPowGenTwo` as the image of `1` under `groupCohomologyπEven`. -/
theorem cyclicTwoPowGenTwo_eq_groupCohomologyPiEven (n : ℕ) (hn : 1 ≤ n) :
    cyclicTwoPowGenTwo n hn =
      groupCohomologyπEven (Rep.trivial (ZMod 2) (Multiplicative (ZMod (2 ^ n))) (ZMod 2))
        (cyclicTwoPowGen n) (forall_mem_zpowers_cyclicTwoPowGen n) 2 even_two
        ⟨1, by simp [Rep.applyAsHom, sub_hom]⟩ := by
  rw [cyclicTwoPowGenTwo_def, groupCohomologyTrivialLinearEquivEven_symm_mk]

/-- For `1 ≤ n`, the generator `cyclicTwoPowGenTwo n hn` is nonzero in `H^2(C_{2^n}, ZMod 2)`. -/
theorem cyclicTwoPowGenTwo_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    cyclicTwoPowGenTwo n hn ≠ 0 := by
  rw [cyclicTwoPowGenTwo_def, Ne, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_pointwise_iff_exists]
  rintro ⟨y, -, hy⟩
  rw [two_pow_cast_zmod_two_eq_zero hn, zero_smul] at hy
  exact zero_ne_one hy

/-- The canonical nonzero generator of `H^1(BC_{2^n}; ZMod 2)` for `1 ≤ n`. -/
def classifyingSpaceTwoPowGenOne (n : ℕ) (hn : 1 ≤ n) :
    (TopCat.of (classifyingSpace (Multiplicative (ZMod (2 ^ n))))).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 1 :=
  (classifyingSpaceSingularCohomologyIsoGroupCohomology (ZMod 2)
    (Multiplicative (ZMod (2 ^ n))) (ZMod 2) 1).inv (cyclicTwoPowGenOne n hn)

/-- Definitional characterization of `classifyingSpaceTwoPowGenOne`. -/
theorem classifyingSpaceTwoPowGenOne_def (n : ℕ) (hn : 1 ≤ n) :
    classifyingSpaceTwoPowGenOne n hn =
      (classifyingSpaceSingularCohomologyIsoGroupCohomology (ZMod 2)
        (Multiplicative (ZMod (2 ^ n))) (ZMod 2) 1).inv (cyclicTwoPowGenOne n hn) := by rfl

/-- Transporting `classifyingSpaceTwoPowGenOne` to group cohomology recovers
`cyclicTwoPowGenOne`. -/
@[simp, grind =]
theorem classifyingSpaceSingularCohomologyIso_classifyingSpaceTwoPowGenOne
    (n : ℕ) (hn : 1 ≤ n) :
    (classifyingSpaceSingularCohomologyIsoGroupCohomology (ZMod 2)
      (Multiplicative (ZMod (2 ^ n))) (ZMod 2) 1).hom
        (classifyingSpaceTwoPowGenOne n hn) = cyclicTwoPowGenOne n hn := by
  rw [classifyingSpaceTwoPowGenOne_def, Iso.inv_hom_id_apply]

/-- For `1 ≤ n`, `classifyingSpaceTwoPowGenOne n hn` is nonzero in `H^1(BC_{2^n}; ZMod 2)`. -/
theorem classifyingSpaceTwoPowGenOne_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    classifyingSpaceTwoPowGenOne n hn ≠ 0 := by
  intro h
  have h0 := congrArg (classifyingSpaceSingularCohomologyIsoGroupCohomology (ZMod 2)
    (Multiplicative (ZMod (2 ^ n))) (ZMod 2) 1).hom h
  rw [classifyingSpaceSingularCohomologyIso_classifyingSpaceTwoPowGenOne, map_zero] at h0
  exact cyclicTwoPowGenOne_ne_zero n hn h0

/-- The canonical nonzero generator of `H^2(BC_{2^n}; ZMod 2)` for `1 ≤ n`. -/
def classifyingSpaceTwoPowGenTwo (n : ℕ) (hn : 1 ≤ n) :
    (TopCat.of (classifyingSpace (Multiplicative (ZMod (2 ^ n))))).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 2 :=
  (classifyingSpaceSingularCohomologyIsoGroupCohomology (ZMod 2)
    (Multiplicative (ZMod (2 ^ n))) (ZMod 2) 2).inv (cyclicTwoPowGenTwo n hn)

/-- Definitional characterization of `classifyingSpaceTwoPowGenTwo`. -/
theorem classifyingSpaceTwoPowGenTwo_def (n : ℕ) (hn : 1 ≤ n) :
    classifyingSpaceTwoPowGenTwo n hn =
      (classifyingSpaceSingularCohomologyIsoGroupCohomology (ZMod 2)
        (Multiplicative (ZMod (2 ^ n))) (ZMod 2) 2).inv (cyclicTwoPowGenTwo n hn) := by rfl

/-- Transporting `classifyingSpaceTwoPowGenTwo` to group cohomology recovers
`cyclicTwoPowGenTwo`. -/
@[simp, grind =]
theorem classifyingSpaceSingularCohomologyIso_classifyingSpaceTwoPowGenTwo
    (n : ℕ) (hn : 1 ≤ n) :
    (classifyingSpaceSingularCohomologyIsoGroupCohomology (ZMod 2)
      (Multiplicative (ZMod (2 ^ n))) (ZMod 2) 2).hom
        (classifyingSpaceTwoPowGenTwo n hn) = cyclicTwoPowGenTwo n hn := by
  rw [classifyingSpaceTwoPowGenTwo_def, Iso.inv_hom_id_apply]

/-- For `1 ≤ n`, `classifyingSpaceTwoPowGenTwo n hn` is nonzero in `H^2(BC_{2^n}; ZMod 2)`. -/
theorem classifyingSpaceTwoPowGenTwo_ne_zero (n : ℕ) (hn : 1 ≤ n) :
    classifyingSpaceTwoPowGenTwo n hn ≠ 0 := by
  intro h
  have h0 := congrArg (classifyingSpaceSingularCohomologyIsoGroupCohomology (ZMod 2)
    (Multiplicative (ZMod (2 ^ n))) (ZMod 2) 2).hom h
  rw [classifyingSpaceSingularCohomologyIso_classifyingSpaceTwoPowGenTwo, map_zero] at h0
  exact cyclicTwoPowGenTwo_ne_zero n hn h0

end Generators

/-! ### Section 2: Mod-2 Cup-Square Dichotomy via `groupCohomology.trivialCup` -/

section CupSquare

private theorem cast_zmod_two_eq_val {n : ℕ} (hn : 1 ≤ n) (a : ZMod (2 ^ n)) :
    ZMod.castHom (dvd_pow_self 2 (Nat.ne_of_gt hn)) (ZMod 2) a = (a.val : ZMod 2) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

/-- The partial norm `1`-cocycle representing `cyclicTwoPowGenOne n hn`. -/
def cyclicTwoPowGenOneCocycle (n : ℕ) (hn : 1 ≤ n) :
    cocycles₁ (Rep.trivial (ZMod 2) (Multiplicative (ZMod (2 ^ n))) (ZMod 2)) :=
  partialNormCocycle (Rep.trivial (ZMod 2) (Multiplicative (ZMod (2 ^ n))) (ZMod 2))
    (cyclicTwoPowGen n) (forall_mem_zpowers_cyclicTwoPowGen n)
    ⟨1, one_mem_ker_norm_cyclicTwoPow (ZMod 2) n (by
      rw [two_pow_cast_zmod_two_eq_zero hn, zero_smul])⟩

/-- Evaluation of `cyclicTwoPowGenOneCocycle` on any group element. -/
@[simp, grind =]
theorem cyclicTwoPowGenOneCocycle_apply (n : ℕ) (hn : 1 ≤ n)
    (x : Multiplicative (ZMod (2 ^ n))) :
    cyclicTwoPowGenOneCocycle n hn x = ((Multiplicative.toAdd x).val : ZMod 2) := by
  rw [cyclicTwoPowGenOneCocycle, partialNormCocycle_apply, cyclicLog_cyclicTwoPowGen]
  simp

/-- Evaluation of `cyclicTwoPowGenOneCocycle` on `Multiplicative.ofAdd a`. -/
theorem cyclicTwoPowGenOneCocycle_apply_ofAdd (n : ℕ) (hn : 1 ≤ n) (a : ZMod (2 ^ n)) :
    cyclicTwoPowGenOneCocycle n hn (Multiplicative.ofAdd a) = (a.val : ZMod 2) := by
  rw [cyclicTwoPowGenOneCocycle_apply, toAdd_ofAdd]

/-- Evaluation of `cyclicTwoPowGenOneCocycle` on `(cyclicTwoPowGen n) ^ r`. -/
theorem cyclicTwoPowGenOneCocycle_apply_pow (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    cyclicTwoPowGenOneCocycle n hn ((cyclicTwoPowGen n) ^ r) = (r : ZMod 2) := by
  rw [cyclicTwoPowGen_pow, cyclicTwoPowGenOneCocycle_apply_ofAdd, ← cast_zmod_two_eq_val hn,
    map_natCast]

/-- `cyclicTwoPowGenOne n hn` is the cohomology class `H1π` of `cyclicTwoPowGenOneCocycle n hn`. -/
theorem cyclicTwoPowGenOne_eq_H1Pi (n : ℕ) (hn : 1 ≤ n) :
    cyclicTwoPowGenOne n hn = H1π _ (cyclicTwoPowGenOneCocycle n hn) := by
  rw [cyclicTwoPowGenOne_eq_groupCohomologyPiOdd, groupCohomologyπOdd_one_apply]
  rfl

/-- The explicit `2`-cocycle `(x, y) ↦ (x.toAdd.val : ZMod 2) * (y.toAdd.val : ZMod 2)` representing
the cup square of `cyclicTwoPowGenOne n hn`. -/
def cyclicTwoPowCupSquareCocycle (n : ℕ) (hn : 1 ≤ n) :
    cocycles₂ (Rep.trivial (ZMod 2) (Multiplicative (ZMod (2 ^ n))) (ZMod 2)) where
  val p := ((Multiplicative.toAdd p.1).val : ZMod 2) * ((Multiplicative.toAdd p.2).val : ZMod 2)
  property := by
    rw [mem_cocycles₂_iff]
    intro g h j
    simp only [Representation.trivial_apply, ← cast_zmod_two_eq_val hn, toAdd_mul, map_add]
    ring

/-- Evaluation of `cyclicTwoPowCupSquareCocycle` at `(x, y)`. -/
@[simp, grind =]
theorem cyclicTwoPowCupSquareCocycle_apply (n : ℕ) (hn : 1 ≤ n)
    (p : Multiplicative (ZMod (2 ^ n)) × Multiplicative (ZMod (2 ^ n))) :
    cyclicTwoPowCupSquareCocycle n hn p =
      ((Multiplicative.toAdd p.1).val : ZMod 2) * ((Multiplicative.toAdd p.2).val : ZMod 2) := by
  rfl

/-- Evaluation of `cyclicTwoPowCupSquareCocycle` on generator powers `(g ^ i, g ^ j)`. -/
theorem cyclicTwoPowCupSquareCocycle_apply_pow (n : ℕ) (hn : 1 ≤ n) (i j : ℕ) :
    cyclicTwoPowCupSquareCocycle n hn ((cyclicTwoPowGen n) ^ i, (cyclicTwoPowGen n) ^ j) =
      (i : ZMod 2) * (j : ZMod 2) := by
  rw [cyclicTwoPowCupSquareCocycle_apply, cyclicTwoPowGen_pow, cyclicTwoPowGen_pow,
    toAdd_ofAdd, toAdd_ofAdd, ← cast_zmod_two_eq_val hn, ← cast_zmod_two_eq_val hn,
    map_natCast, map_natCast]

/-- The cup square of `cyclicTwoPowGenOne n hn` equals `H2π` of `cyclicTwoPowCupSquareCocycle`. -/
theorem trivialCup_cyclicTwoPowGenOne_self_eq_H2Pi (n : ℕ) (hn : 1 ≤ n) :
    trivialCup (ZMod 2) (Multiplicative (ZMod (2 ^ n))) 1 1 2 rfl
        (cyclicTwoPowGenOne n hn) (cyclicTwoPowGenOne n hn) =
      H2π _ (cyclicTwoPowCupSquareCocycle n hn) := by
  let F2 := Rep.trivial (ZMod 2) (Multiplicative (ZMod (2 ^ n))) (ZMod 2)
  rw [cyclicTwoPowGenOne_eq_H1Pi, trivialCup_def]
  change cupWith (M := F2) (N := F2) (P := F2) (λ_ F2).hom 1 1 2 rfl
      (π F2 1 ((isoCocycles₁ F2).inv (cyclicTwoPowGenOneCocycle n hn)))
      (π F2 1 ((isoCocycles₁ F2).inv (cyclicTwoPowGenOneCocycle n hn))) =
    π F2 2 ((isoCocycles₂ F2).inv (cyclicTwoPowCupSquareCocycle n hn))
  rw [cupWith_π_π (M := F2) (N := F2) (P := F2), ← cocyclesMk₁_eq, ← cocyclesMk₂_eq]
  congr 1
  apply (inhomogeneousCochains F2).moduleCat_iCycles_injective 2
  rw [iCocycles_mk, iCocycles_mk, iCocycles_mk]
  funext g
  rw [cochainCupWith_apply (M := F2) (N := F2) (P := F2), cochainCup_apply]
  have hi1 : ∀ x : Multiplicative (ZMod (2 ^ n)),
      (cochainsIso₁ F2).inv (⇑(cyclicTwoPowGenOneCocycle n hn)) (fun _ : Fin 1 ↦ x) =
        ((Multiplicative.toAdd x).val : ZMod 2) := fun x ↦ by
    change cyclicTwoPowGenOneCocycle n hn x = _
    exact cyclicTwoPowGenOneCocycle_apply n hn x
  have hg0 : (fun i : Fin 1 ↦ g ⟨i.val, by omega⟩) = (fun _ : Fin 1 ↦ g 0) :=
    funext fun i ↦ by fin_cases i; rfl
  have hg1 : (fun j : Fin 1 ↦ g ⟨1 + j.val, by omega⟩) = (fun _ : Fin 1 ↦ g 1) :=
    funext fun j ↦ by fin_cases j; rfl
  have hp1 : prefixProd 1 g = g 0 := by simp
  rw [hg0, hg1, hi1 (g 0), hi1 (g 1), hp1]
  have htriv : F2.ρ (g 0) (((Multiplicative.toAdd (g 1)).val : ZMod 2)) =
      ((Multiplicative.toAdd (g 1)).val : ZMod 2) := by simp [F2]
  rw [htriv]
  have hlid : ((λ_ F2).hom : F2 ⊗ F2 ⟶ F2).hom
      (TensorProduct.tmul (ZMod 2) ((Multiplicative.toAdd (g 0)).val : ZMod 2)
        ((Multiplicative.toAdd (g 1)).val : ZMod 2)) =
      ((Multiplicative.toAdd (g 0)).val : ZMod 2) *
        ((Multiplicative.toAdd (g 1)).val : ZMod 2) := by
    simp [F2, Rep.hom_hom_leftUnitor, smul_eq_mul]
  refine hlid.trans ?_
  simp only [Fin.isValue]
  rfl

private theorem four_dvd_two_pow {n : ℕ} (hn : 2 ≤ n) : 4 ∣ 2 ^ n := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide]
  exact pow_dvd_pow 2 hn

private theorem natCast_mod_two_zmod2 (m : ℕ) : ((m % 2 : ℕ) : ZMod 2) = (m : ZMod 2) := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · rw [hm, Nat.cast_zero, eq_comm, ZMod.natCast_eq_zero_iff]; omega
  · rw [hm, Nat.cast_one, ← Nat.div_add_mod m 2, hm, Nat.cast_add, Nat.cast_mul,
      show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul, zero_add, Nat.cast_one]

private theorem div_two_mod_pow_zmod_two {n r : ℕ} (hn : 2 ≤ n) :
    (((r % 2 ^ n) / 2 : ℕ) : ZMod 2) = ((r / 2 : ℕ) : ZMod 2) := by
  obtain ⟨k, hk⟩ := four_dvd_two_pow hn
  have hdiv : r = r % 2 ^ n + 4 * (k * (r / 2 ^ n)) := by
    calc
      r = r % 2 ^ n + 2 ^ n * (r / 2 ^ n) := (Nat.mod_add_div r (2 ^ n)).symm
      _ = r % 2 ^ n + 4 * (k * (r / 2 ^ n)) := by rw [hk, mul_assoc]
  have hhalf : r / 2 = (r % 2 ^ n) / 2 + 2 * (k * (r / 2 ^ n)) := by omega
  rw [hhalf, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul, add_zero]

private theorem add_div_two_zmod_two (i j : ℕ) :
    ((j / 2 : ℕ) : ZMod 2) - (((i + j) / 2 : ℕ) : ZMod 2) + ((i / 2 : ℕ) : ZMod 2) =
      (i : ZMod 2) * (j : ZMod 2) := by
  have hij : (i + j) / 2 = i / 2 + j / 2 + (i % 2) * (j % 2) := by
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
      simp [hi, hj] <;> omega
  rw [hij, Nat.cast_add, Nat.cast_add, Nat.cast_mul, natCast_mod_two_zmod2,
    natCast_mod_two_zmod2]
  have hsub : ((j / 2 : ℕ) : ZMod 2) -
      (((i / 2 : ℕ) : ZMod 2) + ((j / 2 : ℕ) : ZMod 2) + (i : ZMod 2) * (j : ZMod 2)) +
      ((i / 2 : ℕ) : ZMod 2) = -((i : ZMod 2) * (j : ZMod 2)) := by ring
  rw [hsub, CharTwo.neg_eq]

/-- **Vanishing of the mod-2 cup square for `n ≥ 2`.** For `2 ≤ n`, the cup square of the
canonical generator `cyclicTwoPowGenOne n` in `H^2(C_{2^n}, ZMod 2)` vanishes, witnessed by the
explicit halving `1`-cochain `x ↦ (cyclicLog (cyclicTwoPowGen n) _ x / 2 : ZMod 2)`. -/
theorem trivialCup_cyclicTwoPowGenOne_self_eq_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    trivialCup (ZMod 2) (Multiplicative (ZMod (2 ^ n))) 1 1 2 rfl
        (cyclicTwoPowGenOne n (by omega)) (cyclicTwoPowGenOne n (by omega)) = 0 := by
  let F2 := Rep.trivial (ZMod 2) (Multiplicative (ZMod (2 ^ n))) (ZMod 2)
  rw [trivialCup_cyclicTwoPowGenOne_self_eq_H2Pi, H2π_eq_zero_iff]
  refine ⟨fun x ↦ (((cyclicLog (cyclicTwoPowGen n) (forall_mem_zpowers_cyclicTwoPowGen n) x) / 2 :
      ℕ) : ZMod 2), funext fun p ↦ ?_⟩
  change F2.ρ p.1 (((cyclicLog (cyclicTwoPowGen n) (forall_mem_zpowers_cyclicTwoPowGen n) p.2) / 2 :
      ℕ) : ZMod 2) -
    (((cyclicLog (cyclicTwoPowGen n) (forall_mem_zpowers_cyclicTwoPowGen n) (p.1 * p.2)) / 2 :
      ℕ) : ZMod 2) +
    (((cyclicLog (cyclicTwoPowGen n) (forall_mem_zpowers_cyclicTwoPowGen n) p.1) / 2 :
      ℕ) : ZMod 2) = cyclicTwoPowCupSquareCocycle n (by omega) p
  rw [Rep.trivial_ρ_apply, cyclicLog_mul, orderOf_cyclicTwoPowGen,
    div_two_mod_pow_zmod_two hn, cyclicLog_cyclicTwoPowGen, cyclicLog_cyclicTwoPowGen,
    cyclicTwoPowCupSquareCocycle_apply]
  exact add_div_two_zmod_two (Multiplicative.toAdd p.1).val (Multiplicative.toAdd p.2).val

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < 2 ∧ (i : ZMod 2) = x :=
    ⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
  interval_cases i <;> simp

private theorem zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < 4 ∧ (i : ZMod 4) = x :=
    ⟨x.val, ZMod.val_lt x, ZMod.natCast_zmod_val x⟩
  interval_cases i <;> simp

/-- **Non-vanishing of the mod-2 cup square at `n = 1`.** For `C₂`, the cup square of
`cyclicTwoPowGenOne 1` equals the degree-`2` generator `cyclicTwoPowGenTwo 1`. -/
theorem trivialCup_cyclicTwoPowGenOne_self_eq_genTwo_of_eq_one :
    trivialCup (ZMod 2) (Multiplicative (ZMod (2 ^ 1))) 1 1 2 rfl
        (cyclicTwoPowGenOne 1 le_rfl) (cyclicTwoPowGenOne 1 le_rfl) =
      cyclicTwoPowGenTwo 1 le_rfl := by
  rw [trivialCup_cyclicTwoPowGenOne_self_eq_H2Pi, cyclicTwoPowGenTwo_eq_groupCohomologyPiEven,
    groupCohomologyπEven_two_apply]
  congr 1
  apply Subtype.ext
  funext p
  change cyclicTwoPowCupSquareCocycle 1 le_rfl p =
    (carryCocycle (Rep.trivial (ZMod 2) (Multiplicative (ZMod (2 ^ 1))) (ZMod 2))
      (cyclicTwoPowGen 1) (forall_mem_zpowers_cyclicTwoPowGen 1) ⟨1, by
        simp [Rep.applyAsHom, sub_hom]⟩ : _ → _) p
  rw [cyclicTwoPowCupSquareCocycle_apply, carryCocycle_apply, orderOf_cyclicTwoPowGen,
    cyclicLog_cyclicTwoPowGen, cyclicLog_cyclicTwoPowGen]
  rcases zmod2_cases (Multiplicative.toAdd p.1) with ha | ha <;>
    rcases zmod2_cases (Multiplicative.toAdd p.2) with hb | hb <;>
    rw [ha, hb] <;> decide

/-- At `n = 1`, the cup square of `cyclicTwoPowGenOne 1` is nonzero. -/
theorem trivialCup_cyclicTwoPowGenOne_self_ne_zero_of_eq_one :
    trivialCup (ZMod 2) (Multiplicative (ZMod (2 ^ 1))) 1 1 2 rfl
        (cyclicTwoPowGenOne 1 le_rfl) (cyclicTwoPowGenOne 1 le_rfl) ≠ 0 := by
  rw [trivialCup_cyclicTwoPowGenOne_self_eq_genTwo_of_eq_one]
  exact cyclicTwoPowGenTwo_ne_zero 1 le_rfl

/-- **Mod-2 cup-square dichotomy for `C_{2^n}`.** For `1 ≤ n`, the cup square of
`cyclicTwoPowGenOne n hn` vanishes if and only if `2 ≤ n`. -/
theorem trivialCup_cyclicTwoPowGenOne_self_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    trivialCup (ZMod 2) (Multiplicative (ZMod (2 ^ n))) 1 1 2 rfl
        (cyclicTwoPowGenOne n hn) (cyclicTwoPowGenOne n hn) = 0 ↔ 2 ≤ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ trivialCup_cyclicTwoPowGenOne_self_eq_zero_of_two_le h⟩
  by_contra hlt
  have h1 : n = 1 := by omega
  subst h1
  exact trivialCup_cyclicTwoPowGenOne_self_ne_zero_of_eq_one h

end CupSquare

/-! ### Section 3: Quotient Inflation Maps $C_{2^n} \twoheadrightarrow C_{2^k}$ -/

section Inflation

/-- The canonical quotient homomorphism `C_{2^n} ↠ C_{2^k}` for `k ≤ n`. -/
@[expose]
def cyclicTwoPowQuotHom {k n : ℕ} (hkn : k ≤ n) :
    Multiplicative (ZMod (2 ^ n)) →* Multiplicative (ZMod (2 ^ k)) :=
  (ZMod.castHom (pow_dvd_pow 2 hkn) (ZMod (2 ^ k))).toAddMonoidHom.toMultiplicative

/-- Definitional unfolding of `cyclicTwoPowQuotHom`. -/
theorem cyclicTwoPowQuotHom_def {k n : ℕ} (hkn : k ≤ n) :
    cyclicTwoPowQuotHom hkn =
      (ZMod.castHom (pow_dvd_pow 2 hkn) (ZMod (2 ^ k))).toAddMonoidHom.toMultiplicative := by rfl

/-- Evaluation of `cyclicTwoPowQuotHom` on `Multiplicative.ofAdd x`. -/
@[simp, grind =]
theorem cyclicTwoPowQuotHom_apply {k n : ℕ} (hkn : k ≤ n) (x : ZMod (2 ^ n)) :
    cyclicTwoPowQuotHom hkn (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow 2 hkn) (ZMod (2 ^ k)) x) := by rfl

/-- The quotient homomorphism `cyclicTwoPowQuotHom hkn` sends the generator `cyclicTwoPowGen n`
to `cyclicTwoPowGen k`. -/
@[simp, grind =]
theorem cyclicTwoPowQuotHom_gen {k n : ℕ} (hkn : k ≤ n) :
    cyclicTwoPowQuotHom hkn (cyclicTwoPowGen n) = cyclicTwoPowGen k := by
  rw [cyclicTwoPowGen_def, cyclicTwoPowGen_def, cyclicTwoPowQuotHom_apply, map_one]

/-- The quotient homomorphism `cyclicTwoPowQuotHom hkn` is surjective. -/
theorem cyclicTwoPowQuotHom_surjective {k n : ℕ} (hkn : k ≤ n) :
    Function.Surjective (cyclicTwoPowQuotHom hkn) := by
  intro y
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective (pow_dvd_pow 2 hkn) (Multiplicative.toAdd y)
  exact ⟨Multiplicative.ofAdd x, by
    rw [cyclicTwoPowQuotHom_apply, hx, ofAdd_toAdd]⟩

/-- Inflation along `C_{2^n} ↠ C_{2^k}` preserves the canonical degree-`1` generator
`cyclicTwoPowGenOne`. -/
theorem map_cyclicTwoPowQuotHom_genOne {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    groupCohomology.map (cyclicTwoPowQuotHom hkn) (𝟙 _) 1 (cyclicTwoPowGenOne k hk) =
      cyclicTwoPowGenOne n (hk.trans hkn) := by
  rw [cyclicTwoPowGenOne_eq_groupCohomologyPiOdd, cyclicTwoPowGenOne_eq_groupCohomologyPiOdd]
  refine Rep.FiniteCyclicGroup.map_groupCohomologyπOdd_one
    (Rep.trivial (ZMod 2) (Multiplicative (ZMod (2 ^ n))) (ZMod 2))
    (cyclicTwoPowGen n) (forall_mem_zpowers_cyclicTwoPowGen n)
    (cyclicTwoPowQuotHom hkn)
    (B := Rep.trivial (ZMod 2) (Multiplicative (ZMod (2 ^ k))) (ZMod 2))
    (forall_mem_zpowers_cyclicTwoPowGen k) 1
    (by rw [pow_one, cyclicTwoPowQuotHom_gen])
    (𝟙 _) _ _ ?_
  simp only [res_obj_ρ, Finset.range_one, cyclicTwoPowGen_pow, Representation.trivial_apply,
    Finset.sum_const, Finset.card_singleton, one_smul]
  rfl

/-- For `1 ≤ k < n`, inflation along `C_{2^n} ↠ C_{2^k}` annihilates `cyclicTwoPowGenTwo k hk`. -/
theorem map_cyclicTwoPowQuotHom_genTwo_eq_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    groupCohomology.map (cyclicTwoPowQuotHom hkn.le) (𝟙 _) 2 (cyclicTwoPowGenTwo k hk) = 0 := by
  rw [cyclicTwoPowGenTwo_eq_groupCohomologyPiEven]
  have hcard : 1 * Nat.card (Multiplicative (ZMod (2 ^ n))) =
      2 ^ (n - k) * Nat.card (Multiplicative (ZMod (2 ^ k))) := by
    rw [one_mul, natCard_multiplicative_zmod_pow, natCard_multiplicative_zmod_pow, ← pow_add,
      Nat.sub_add_cancel hkn.le]
  let B := Rep.trivial (ZMod 2) (Multiplicative (ZMod (2 ^ k))) (ZMod 2)
  let A := Rep.res (cyclicTwoPowQuotHom hkn.le) B
  have hmap := Rep.FiniteCyclicGroup.map_groupCohomologyπEven_two
    A (cyclicTwoPowGen n) (forall_mem_zpowers_cyclicTwoPowGen n)
    (cyclicTwoPowQuotHom hkn.le) (B := B)
    (forall_mem_zpowers_cyclicTwoPowGen k) 1
    (by rw [pow_one, cyclicTwoPowQuotHom_gen]) (𝟙 A) (2 ^ (n - k)) hcard
    ⟨1, by
      rw [LinearMap.mem_ker]
      change (1 : ZMod 2) - 1 = 0
      exact sub_self 1⟩ 0 (by
      change (0 : ZMod 2) = (2 ^ (n - k) : ℕ) • (1 : ZMod 2)
      rw [nsmul_eq_mul, mul_one, eq_comm, ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self 2 (by omega))
  refine hmap.trans ?_
  change groupCohomologyπEven A (cyclicTwoPowGen n)
    (forall_mem_zpowers_cyclicTwoPowGen n) 2 even_two 0 = 0
  exact map_zero _

/-- **Vanishing of degree-2 mod-2 inflation along `C_{2^n} ↠ C_{2^k}` for `k < n`.** For
`1 ≤ k < n`, every class in `H^2(C_{2^k}, ZMod 2)` pulls back to `0` in `H^2(C_{2^n}, ZMod 2)`. -/
theorem map_cyclicTwoPowQuotHom_two_eq_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (y : groupCohomology (Rep.trivial (ZMod 2) (Multiplicative (ZMod (2 ^ k))) (ZMod 2)) 2) :
    groupCohomology.map (cyclicTwoPowQuotHom hkn.le) (𝟙 _) 2 y = 0 := by
  let e := groupCohomologyTrivialLinearEquivEven (ZMod 2) (ZMod 2) (cyclicTwoPowGen k)
    (forall_mem_zpowers_cyclicTwoPowGen k) 2 even_two
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (e y)
  have hy : y = e.symm (Submodule.Quotient.mk a) := by
    rw [ha, LinearEquiv.symm_apply_apply]
  rw [hy]
  rcases zmod2_cases a with rfl | rfl
  · rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
  · rw [← cyclicTwoPowGenTwo_def k hk]
    exact map_cyclicTwoPowQuotHom_genTwo_eq_zero hk hkn

/-- Pullback along `B(cyclicTwoPowQuotHom hkn) : BC_{2^n} → BC_{2^k}` preserves the canonical
degree-`1` generator `classifyingSpaceTwoPowGenOne`. -/
theorem singularCohomologyMap_cyclicTwoPowQuotHom_genOne {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    TopCat.singularCohomologyMap
        (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2)
        (M := ModuleCat.of (ZMod 2) (ZMod 2))
        (TopCat.ofHom (cyclicTwoPowQuotHom hkn).classifyingSpaceMap) 1
        (classifyingSpaceTwoPowGenOne k hk) =
      classifyingSpaceTwoPowGenOne n (hk.trans hkn) := by
  apply (classifyingSpaceSingularCohomologyIsoGroupCohomology (ZMod 2)
    (Multiplicative (ZMod (2 ^ n))) (ZMod 2) 1).toLinearEquiv.injective
  have hnat := ConcreteCategory.congr_hom
    ((cyclicTwoPowQuotHom hkn).classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality
      (ZMod 2) (ZMod 2) 1) (classifyingSpaceTwoPowGenOne k hk)
  change (classifyingSpaceSingularCohomologyIsoGroupCohomology (ZMod 2)
      (Multiplicative (ZMod (2 ^ n))) (ZMod 2) 1).hom _ = _
  rw [← ModuleCat.comp_apply, hnat, ModuleCat.comp_apply,
    classifyingSpaceSingularCohomologyIso_classifyingSpaceTwoPowGenOne]
  refine (map_cyclicTwoPowQuotHom_genOne hk hkn).trans ?_
  exact (classifyingSpaceSingularCohomologyIso_classifyingSpaceTwoPowGenOne n
    (hk.trans hkn)).symm

/-- Pullback along `B(cyclicTwoPowQuotHom hkn.le) : BC_{2^n} → BC_{2^k}` annihilates
`H^2(BC_{2^k}; ZMod 2)` identically whenever `1 ≤ k < n`. -/
theorem singularCohomologyMap_cyclicTwoPowQuotHom_two_eq_zero {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (y : (TopCat.of (classifyingSpace (Multiplicative (ZMod (2 ^ k))))).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 2) :
    TopCat.singularCohomologyMap
        (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2)
        (M := ModuleCat.of (ZMod 2) (ZMod 2))
        (TopCat.ofHom (cyclicTwoPowQuotHom hkn.le).classifyingSpaceMap) 2 y = 0 := by
  apply (classifyingSpaceSingularCohomologyIsoGroupCohomology (ZMod 2)
    (Multiplicative (ZMod (2 ^ n))) (ZMod 2) 2).toLinearEquiv.injective
  have hnat := ConcreteCategory.congr_hom
    ((cyclicTwoPowQuotHom
      hkn.le).classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality
      (ZMod 2) (ZMod 2) 2) y
  change (classifyingSpaceSingularCohomologyIsoGroupCohomology (ZMod 2)
      (Multiplicative (ZMod (2 ^ n))) (ZMod 2) 2).hom _ = _
  rw [← ModuleCat.comp_apply, hnat, ModuleCat.comp_apply]
  exact (map_cyclicTwoPowQuotHom_two_eq_zero hk hkn _).trans (map_zero _).symm

end Inflation

/-! ### Section 4: Mod-2 Bockstein Short Exact Sequence and Vanishing on $BC_{2^n}$ -/

section Bockstein

private lemma zmod_cast42_0 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 0 = 0 := map_zero _

private lemma zmod_cast42_1 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 1 = 1 := map_one _

private lemma zmod_cast42_2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0 := by
  rw [show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl, map_natCast]
  decide

private lemma zmod_cast42_3 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 3 = 1 := by
  rw [show (3 : ZMod 4) = ((3 : ℕ) : ZMod 4) from rfl, map_natCast]
  decide

private lemma two_mul_val_zmod4_0 : ((2 * (0 : ZMod 2).val : ℕ) : ZMod 4) = 0 := by
  rw [ZMod.val_zero, mul_zero, Nat.cast_zero]

private lemma two_mul_val_zmod4_1 : ((2 * (1 : ZMod 2).val : ℕ) : ZMod 4) = 2 := by
  rw [ZMod.val_one, mul_one]; rfl

/-- The short exact sequence `0 → ZMod 2 → ZMod 4 → ZMod 2 → 0` in `ModuleCat.{0} ℤ`. -/
@[expose]
def zmodTwoFourShortComplex : ShortComplex (ModuleCat.{0} ℤ) where
  X₁ := ModuleCat.of ℤ (ZMod 2)
  X₂ := ModuleCat.of ℤ (ZMod 4)
  X₃ := ModuleCat.of ℤ (ZMod 2)
  f := ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
    { toFun := fun x ↦ ((2 * x.val : ℕ) : ZMod 4)
      map_zero' := by rw [ZMod.val_zero, mul_zero, Nat.cast_zero]
      map_add' := fun x y ↦ by
        rcases zmod2_cases x with rfl | rfl <;>
          rcases zmod2_cases y with rfl | rfl <;>
          decide })
  g := ModuleCat.ofHom (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap
  zero := by
    ext x
    let x' : ZMod 2 := x
    change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) ((2 * x'.val : ℕ) : ZMod 4) = 0
    rcases zmod2_cases x' with rfl | rfl <;> decide

/-- Definitional unfolding of `zmodTwoFourShortComplex`. -/
theorem zmodTwoFourShortComplex_def :
    zmodTwoFourShortComplex =
      { X₁ := ModuleCat.of ℤ (ZMod 2)
        X₂ := ModuleCat.of ℤ (ZMod 4)
        X₃ := ModuleCat.of ℤ (ZMod 2)
        f := ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
          { toFun := fun x ↦ ((2 * x.val : ℕ) : ZMod 4)
            map_zero' := by rw [ZMod.val_zero, mul_zero, Nat.cast_zero]
            map_add' := fun x y ↦ by
              rcases zmod2_cases x with rfl | rfl <;>
                rcases zmod2_cases y with rfl | rfl <;>
                decide })
        g := ModuleCat.ofHom
          (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap
        zero := zmodTwoFourShortComplex.zero } := by rfl

/-- Evaluation of the inclusion `zmodTwoFourShortComplex.f : ZMod 2 ⟶ ZMod 4`. -/
@[simp, grind =]
theorem zmodTwoFourShortComplex_f_apply (x : ZMod 2) :
    zmodTwoFourShortComplex.f x = ((2 * x.val : ℕ) : ZMod 4) := by rfl

/-- Evaluation of the projection `zmodTwoFourShortComplex.g : ZMod 4 ⟶ ZMod 2`. -/
@[simp, grind =]
theorem zmodTwoFourShortComplex_g_apply (y : ZMod 4) :
    zmodTwoFourShortComplex.g y = ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) y := by rfl

/-- The sequence `0 → ZMod 2 → ZMod 4 → ZMod 2 → 0` is short exact in `ModuleCat.{0} ℤ`. -/
theorem shortExact_zmodTwoFourShortComplex : zmodTwoFourShortComplex.ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · -- Step 1: exactness at `X₂` (`ker g = range f`)
    intro (y : ↑zmodTwoFourShortComplex.X₂)
    let y' : ZMod 4 := y
    change (zmodTwoFourShortComplex.g y' : ZMod 2) = 0 ↔
      ∃ x : ZMod 2, (zmodTwoFourShortComplex.f x : ZMod 4) = y'
    simp only [zmodTwoFourShortComplex_f_apply, zmodTwoFourShortComplex_g_apply]
    constructor
    · intro hy
      rcases zmod4_cases y' with rfl | rfl | rfl | rfl
      · exact ⟨0, two_mul_val_zmod4_0⟩
      · exfalso; rw [zmod_cast42_1] at hy; exact one_ne_zero (α := ZMod 2) hy
      · exact ⟨1, two_mul_val_zmod4_1⟩
      · exfalso; rw [zmod_cast42_3] at hy; exact one_ne_zero (α := ZMod 2) hy
    · rintro ⟨x, hx⟩
      rw [← hx]
      rcases zmod2_cases x with rfl | rfl
      · exact zmod_cast42_0
      · exact zmod_cast42_2
  · -- Step 2: injectivity of `f`
    intro (x : ↑zmodTwoFourShortComplex.X₁) (y : ↑zmodTwoFourShortComplex.X₁) h
    let x' : ZMod 2 := x
    let y' : ZMod 2 := y
    change (zmodTwoFourShortComplex.f x' : ZMod 4) = zmodTwoFourShortComplex.f y' at h
    simp only [zmodTwoFourShortComplex_f_apply] at h
    rcases zmod2_cases x' with hx | hx <;> rcases zmod2_cases y' with hy | hy
    · exact hx.trans hy.symm
    · exfalso; rw [hx, hy] at h; exact absurd (congrArg ZMod.val h) (by decide)
    · exfalso; rw [hx, hy] at h; exact absurd (congrArg ZMod.val h) (by decide)
    · exact hx.trans hy.symm
  · -- Step 3: surjectivity of `g`
    intro (x : ↑zmodTwoFourShortComplex.X₃)
    let x' : ZMod 2 := x
    change ∃ y : ZMod 4, (zmodTwoFourShortComplex.g y : ZMod 2) = x'
    simp only [zmodTwoFourShortComplex_g_apply]
    rcases zmod2_cases x' with rfl | rfl
    · exact ⟨0, zmod_cast42_0⟩
    · exact ⟨1, zmod_cast42_1⟩

private theorem smul_top_zmod4_eq_bot {n : ℕ} (hn : 2 ≤ n) :
    (Nat.card (Multiplicative (ZMod (2 ^ n))) : ℤ) • (⊤ : Submodule ℤ (ZMod 4)) = ⊥ := by
  rw [natCard_multiplicative_zmod_pow, eq_bot_iff]
  rintro y ⟨x, -, rfl⟩
  change (((2 ^ n : ℕ) : ℤ) • x) = 0
  rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod 4) (2 ^ n) x,
    (ZMod.natCast_eq_zero_iff (2 ^ n) 4).2 (four_dvd_two_pow hn), zero_smul]

/-- For `n ≥ 2`, `H^2(C_{2^n}, ZMod 4)` is `ℤ`-linearly isomorphic to `ZMod 4`. -/
def groupCohomologyCyclicTwoPowZMod4Two {n : ℕ} (hn : 2 ≤ n) :
    groupCohomology (Rep.trivial ℤ (Multiplicative (ZMod (2 ^ n))) (ZMod 4)) 2 ≃ₗ[ℤ] ZMod 4 :=
  (groupCohomologyTrivialLinearEquivEven ℤ (ZMod 4) (cyclicTwoPowGen n)
    (forall_mem_zpowers_cyclicTwoPowGen n) 2 even_two).trans
    (Submodule.quotEquivOfEqBot _ (smul_top_zmod4_eq_bot hn))

/-- For `n ≥ 2`, `H^2(BC_{2^n}; ZMod 4)` is `ℤ`-linearly isomorphic to `ZMod 4`. -/
def classifyingSpaceSingularCohomologyCyclicTwoPowZMod4Two {n : ℕ} (hn : 2 ≤ n) :
    (TopCat.of (classifyingSpace (Multiplicative (ZMod (2 ^ n))))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod 4)) 2 ≃ₗ[ℤ] ZMod 4 :=
  (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ
    (Multiplicative (ZMod (2 ^ n))) (ZMod 4) 2).toLinearEquiv.trans
    (groupCohomologyCyclicTwoPowZMod4Two hn)

private def zmodFourToTwoLinearMap : ZMod 4 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap

private theorem smul_top_zmod4_two_eq_ker :
    (Nat.card (Multiplicative (ZMod 2)) : ℤ) • (⊤ : Submodule ℤ (ZMod 4)) =
      LinearMap.ker zmodFourToTwoLinearMap := by
  rw [show Nat.card (Multiplicative (ZMod 2)) = 2 from natCard_multiplicative_zmod_pow 1]
  ext y
  rw [Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_ker]
  change (∃ b ∈ ⊤, (2 : ℤ) • b = y) ↔ ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) y = 0
  constructor
  · rintro ⟨x, -, rfl⟩
    rcases zmod4_cases x with rfl | rfl | rfl | rfl <;> decide
  · intro hy
    rcases zmod4_cases y with rfl | rfl | rfl | rfl
    · exact ⟨0, Submodule.mem_top, by decide⟩
    · exfalso; rw [zmod_cast42_1] at hy; exact one_ne_zero (α := ZMod 2) hy
    · exact ⟨1, Submodule.mem_top, by decide⟩
    · exfalso; rw [zmod_cast42_3] at hy; exact one_ne_zero (α := ZMod 2) hy

/-- Contrast at `n = 1`: `H^2(C₂, ZMod 4)` is `ℤ`-linearly isomorphic to `ZMod 2`. -/
def groupCohomologyCyclicTwoZMod4Two :
    groupCohomology (Rep.trivial ℤ (Multiplicative (ZMod 2)) (ZMod 4)) 2 ≃ₗ[ℤ] ZMod 2 :=
  (groupCohomologyTrivialLinearEquivEven ℤ (ZMod 4) (cyclicTwoPowGen 1)
    (forall_mem_zpowers_cyclicTwoPowGen 1) 2 even_two).trans
    ((Submodule.quotEquivOfEq _ _ smul_top_zmod4_two_eq_ker).trans
      (zmodFourToTwoLinearMap.quotKerEquivOfSurjective
        (ZMod.castHom_surjective (by decide : 2 ∣ 4))))

private theorem linear_int_eq (L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ)) : L₁ = L₂ := by
  cases L₁
  cases L₂
  congr
  funext X Y
  exact Subsingleton.elim _ _

/-- **Surjectivity of reduction mod 2 on `H^2(BC_{2^n}; ZMod 4) → H^2(BC_{2^n}; ZMod 2)`.** -/
theorem surjective_singularCohomology_zmodTwoFourShortComplex_g_two (n : ℕ) :
    Function.Surjective
      (HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj
          (TopCat.of (classifyingSpace (Multiplicative (ZMod (2 ^ n)))))).chainComplex
          (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ zmodTwoFourShortComplex.g) 2) := by
  generalize hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = L
  clear hL
  obtain rfl : L = ModuleCat.instLinear := linear_int_eq L ModuleCat.instLinear
  let G := Multiplicative (ZMod (2 ^ n))
  let gMap : Rep.res (MonoidHom.id G) (Rep.trivial ℤ G (ZMod 4)) ⟶ Rep.trivial ℤ G (ZMod 2) :=
    (Rep.trivialFunctor ℤ G).map (ModuleCat.ofHom zmodFourToTwoLinearMap)
  have hsurj_gc : Function.Surjective (groupCohomology.map (MonoidHom.id G) gMap 2) := by
    intro y
    obtain ⟨y₀, rfl⟩ := groupCohomologyπEven_surjective (Rep.trivial ℤ G (ZMod 2))
      (cyclicTwoPowGen n) (forall_mem_zpowers_cyclicTwoPowGen n) 2 even_two y
    obtain ⟨x₀, hx₀⟩ := ZMod.castHom_surjective (by decide : 2 ∣ 4) y₀.1
    refine ⟨groupCohomologyπEven (Rep.trivial ℤ G (ZMod 4))
      (cyclicTwoPowGen n) (forall_mem_zpowers_cyclicTwoPowGen n) 2 even_two
      ⟨x₀, by simp [Rep.applyAsHom, sub_hom]⟩, ?_⟩
    exact Rep.FiniteCyclicGroup.map_groupCohomologyπEven_two
      (Rep.trivial ℤ G (ZMod 2)) (cyclicTwoPowGen n) (forall_mem_zpowers_cyclicTwoPowGen n)
      (MonoidHom.id G) (forall_mem_zpowers_cyclicTwoPowGen n) 1 (pow_one _).symm gMap 1
      (by simp) ⟨x₀, by simp [Rep.applyAsHom, sub_hom]⟩ y₀
      (by
        change y₀.1 = (1 : ℕ) • zmodFourToTwoLinearMap x₀
        rw [one_smul]
        exact hx₀.symm)
  have hnat := classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality
    ℤ G zmodFourToTwoLinearMap 2
  intro y
  let iso2 := classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G (ZMod 2) 2
  let iso4 := classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G (ZMod 4) 2
  obtain ⟨u, hu⟩ := hsurj_gc (iso2.hom y)
  refine ⟨iso4.inv u, ?_⟩
  have hcomm : iso2.hom (HomologicalComplex.homologyMap
      (@ChainComplex.linearYonedaObjMap _ _ _ _ _ ℤ _ _ ModuleCat.instLinear
        ((TopCat.toSSet.obj (TopCat.of (classifyingSpace G))).chainComplex
          (ModuleCat.of ℤ ℤ)) _ _ zmodTwoFourShortComplex.g) 2 (iso4.inv u)) =
      groupCohomology.map (MonoidHom.id G) gMap 2 (iso4.hom (iso4.inv u)) :=
    ConcreteCategory.congr_hom hnat (iso4.inv u)
  rw [Iso.inv_hom_id_apply, hu] at hcomm
  exact (Iso.hom_inv_id_apply iso2 _).symm.trans
    ((congrArg iso2.inv hcomm).trans (Iso.hom_inv_id_apply iso2 y))

/-- Categorical `Epi` form of `surjective_singularCohomology_zmodTwoFourShortComplex_g_two`. -/
theorem epi_singularCohomology_zmodTwoFourShortComplex_g_two (n : ℕ) :
    Epi (HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj
        (TopCat.of (classifyingSpace (Multiplicative (ZMod (2 ^ n)))))).chainComplex
        (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ zmodTwoFourShortComplex.g) 2) :=
  (ModuleCat.epi_iff_surjective _).2
    (surjective_singularCohomology_zmodTwoFourShortComplex_g_two n)

/-- **Vanishing of the mod-2 Bockstein `H^1(BC_{2^n}; ZMod 2) → H^2(BC_{2^n}; ZMod 2)` for
`n ≥ 2`.** Since `2 ^ n = 0` in `ZMod 4` when `n ≥ 2`, every norm of a lift in `ZMod 4` vanishes,
so the Bockstein connecting map `δ` is identically zero. -/
theorem singularCohomologyBockstein_cyclicTwoPow_one_two_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    (TopCat.of (classifyingSpace (Multiplicative (ZMod (2 ^ n))))).singularCohomologyBockstein
      (ModuleCat.of ℤ ℤ) ℤ shortExact_zmodTwoFourShortComplex 1 2 rfl = 0 := by
  generalize hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = L
  clear hL
  obtain rfl : L = ModuleCat.instLinear := linear_int_eq L ModuleCat.instLinear
  let G := Multiplicative (ZMod (2 ^ n))
  let X := zmodTwoFourShortComplex.map (Rep.trivialFunctor ℤ G)
  have hX : X.ShortExact := Rep.shortExact_map_trivialFunctor shortExact_zmodTwoFourShortComplex
  have hδ : groupCohomology.δ hX 1 2 rfl = 0 := by
    ext α
    obtain ⟨t, rfl⟩ := groupCohomologyπOdd_surjective X.X₃ (cyclicTwoPowGen n)
      (forall_mem_zpowers_cyclicTwoPowGen n) 1 odd_one α
    obtain ⟨s, hs⟩ := shortExact_zmodTwoFourShortComplex.moduleCat_surjective_g t.1
    have hv : X.f.hom (0 : X.X₁) = X.X₂.ρ.norm s := by
      rw [map_zero]
      let s' : ZMod 4 := s
      change (0 : ZMod 4) =
        (Rep.trivial ℤ (Multiplicative (ZMod (2 ^ n))) (ZMod 4)).norm.asHom.hom s'
      rw [norm_trivial_apply_eq, natCard_multiplicative_zmod_pow, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul (ZMod 4) (2 ^ n) s',
        (ZMod.natCast_eq_zero_iff (2 ^ n) 4).2 (four_dvd_two_pow hn), zero_smul]
    rw [ModuleCat.hom_zero, LinearMap.zero_apply,
      Rep.FiniteCyclicGroup.δ_groupCohomologyπOdd_one (cyclicTwoPowGen n)
        (forall_mem_zpowers_cyclicTwoPowGen n) hX t s hs 0 hv,
      map_zero]
  have hcomp :=
    singularCohomologyBockstein_comp_classifyingSpaceSingularCohomologyIsoGroupCohomology_hom
      ℤ G shortExact_zmodTwoFourShortComplex 1 2 rfl
  refine (cancel_mono (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ
    G zmodTwoFourShortComplex.X₁ 2).hom).1 ?_
  refine hcomp.trans ?_
  rw [hδ, comp_zero, zero_comp]

/-- **Non-vanishing of the mod-2 Bockstein `H^1(BC₂; ZMod 2) → H^2(BC₂; ZMod 2)` at `n = 1`.**
At `n = 1`, the lift `1 ∈ ZMod 4` of `1 ∈ ZMod 2` has norm `2 • 1 = 2 ≠ 0` in `ZMod 4`, witnessing
a nonzero Bockstein class in `H^2(BC₂; ZMod 2)`. -/
theorem singularCohomologyBockstein_cyclicTwo_one_two_ne_zero :
    (TopCat.of (classifyingSpace (Multiplicative (ZMod 2)))).singularCohomologyBockstein
      (ModuleCat.of ℤ ℤ) ℤ shortExact_zmodTwoFourShortComplex 1 2 rfl ≠ 0 := by
  generalize hL : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = L
  clear hL
  obtain rfl : L = ModuleCat.instLinear := linear_int_eq L ModuleCat.instLinear
  let G := Multiplicative (ZMod 2)
  let X := zmodTwoFourShortComplex.map (Rep.trivialFunctor ℤ G)
  have hX : X.ShortExact := Rep.shortExact_map_trivialFunctor shortExact_zmodTwoFourShortComplex
  have hδ : groupCohomology.δ hX 1 2 rfl ≠ 0 := by
    let t : LinearMap.ker X.X₃.norm.asHom.hom.toLinearMap :=
      ⟨(1 : ZMod 2), one_mem_ker_norm_cyclicTwoPow ℤ 1 (by
        rw [natCard_multiplicative_zmod_pow]; decide)⟩
    let v₁ : X.X₁ := (1 : ZMod 2)
    let v : LinearMap.ker (applyAsHom X.X₁ (cyclicTwoPowGen 1) - 𝟙 X.X₁).hom.toLinearMap :=
      ⟨v₁, by
        rw [LinearMap.mem_ker]
        change (1 : ZMod 2) - (1 : ZMod 2) = 0
        exact sub_self 1⟩
    have hv : X.f.hom v.1 = X.X₂.ρ.norm (1 : ZMod 4) := by
      change ((2 * (1 : ZMod 2).val : ℕ) : ZMod 4) =
        (Rep.trivial ℤ (Multiplicative (ZMod (2 ^ 1))) (ZMod 4)).norm.asHom.hom (1 : ZMod 4)
      rw [two_mul_val_zmod4_1, norm_trivial_apply_eq, natCard_multiplicative_zmod_pow,
        natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod 4) (2 ^ 1) (1 : ZMod 4)]
      decide
    have hval := Rep.FiniteCyclicGroup.δ_groupCohomologyπOdd_one (cyclicTwoPowGen 1)
      (forall_mem_zpowers_cyclicTwoPowGen 1) hX t (1 : ZMod 4) rfl v hv
    intro h0
    rw [h0, eq_comm] at hval
    have hzero : groupCohomologyπEven X.X₁ (cyclicTwoPowGen 1)
        (forall_mem_zpowers_cyclicTwoPowGen 1) 2 even_two v = 0 := by
      simpa using hval
    rw [groupCohomologyπEven_eq_zero_iff] at hzero
    obtain ⟨w, hw⟩ := hzero
    let w' : ZMod 2 := w
    have hw' : (Rep.trivial ℤ (Multiplicative (ZMod (2 ^ 1))) (ZMod 2)).norm.asHom.hom w' =
        (1 : ZMod 2) := hw
    rw [norm_trivial_apply_eq, natCard_multiplicative_zmod_pow, natCast_zsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod 2) (2 ^ 1) w',
      show ((2 ^ 1 : ℕ) : ZMod 2) = 0 by decide, zero_smul] at hw'
    exact zero_ne_one hw'
  intro h0
  have hcomp :=
    singularCohomologyBockstein_comp_classifyingSpaceSingularCohomologyIsoGroupCohomology_hom
      ℤ G shortExact_zmodTwoFourShortComplex 1 2 rfl
  have hleft :
      (@TopCat.singularCohomologyBockstein (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ ℤ) ℤ _
          ModuleCat.instLinear _ (TopCat.of (classifyingSpace (Multiplicative (ZMod 2))))
          zmodTwoFourShortComplex shortExact_zmodTwoFourShortComplex 1 2 rfl) ≫
        (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ
          (Multiplicative (ZMod 2)) zmodTwoFourShortComplex.X₁ 2).hom = 0 :=
    (congrArg (· ≫ (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ
      (Multiplicative (ZMod 2)) zmodTwoFourShortComplex.X₁ 2).hom) h0).trans zero_comp
  exact hδ ((cancel_epi (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ
    (Multiplicative (ZMod 2)) zmodTwoFourShortComplex.X₃ 1).hom).1
    ((hcomp.symm.trans hleft).trans comp_zero.symm))

/-- **Vanishing of the mod-2 Bockstein `H^2(BC_{2^n}; ZMod 2) → H^3(BC_{2^n}; ZMod 2)` for
all `n ≥ 0`.** Since `g_* : H^2(BC_{2^n}; ZMod 4) → H^2(BC_{2^n}; ZMod 2)` is an epimorphism and
`g_* ≫ β_2 = 0` by exactness of the singular Bockstein sequence, right-cancellation yields
`β_2 = 0`. -/
theorem singularCohomologyBockstein_cyclicTwoPow_two_three_eq_zero (n : ℕ) :
    (TopCat.of (classifyingSpace (Multiplicative (ZMod (2 ^ n))))).singularCohomologyBockstein
      (ModuleCat.of ℤ ℤ) ℤ shortExact_zmodTwoFourShortComplex 2 3 rfl = 0 := by
  let BC := TopCat.of (classifyingSpace (Multiplicative (ZMod (2 ^ n))))
  have : Epi (HomologicalComplex.homologyMap
    (((TopCat.toSSet.obj BC).chainComplex
      (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ zmodTwoFourShortComplex.g) 2) :=
    epi_singularCohomology_zmodTwoFourShortComplex_g_two n
  refine (cancel_epi (HomologicalComplex.homologyMap
    (((TopCat.toSSet.obj BC).chainComplex
      (ModuleCat.of ℤ ℤ)).linearYonedaObjMap ℤ zmodTwoFourShortComplex.g) 2)).1 ?_
  rw [comp_zero]
  exact BC.comp_singularCohomologyBockstein
    (ModuleCat.of ℤ ℤ) ℤ shortExact_zmodTwoFourShortComplex 2 3 rfl

end Bockstein

end PaperLib.AlgebraicTopology

end
