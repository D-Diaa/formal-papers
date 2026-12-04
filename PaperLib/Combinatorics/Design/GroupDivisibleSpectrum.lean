module

public import PaperLib.Combinatorics.BlockDesign.ResolvableTriple
public import PaperLib.Combinatorics.BlockDesign.SetGroupDivisible
public import PaperLib.Combinatorics.Design.ResolvableTwofoldTriple
import PaperLib.Combinatorics.BlockDesign.ResolvableSmallOrders
import PaperLib.Meta.Megatheorem

/-!
# Spectrum of Resolvable Twofold Triple Systems and $4$-GDDs of Type $2^u m^1$

Complete existence spectrum theorems for resolvable twofold triple systems $\mathrm{TS}(v, 2)$
(proved unconditionally under standard Lean axioms) and uniform $4$-GDDs of exponential types
$2^u m^1$ and $2^w$ (via the Ge--Ling existence megatheorem and its `@[megatheorem_corollary]`
consequences):

1. **Spectrum of Resolvable Twofold Triple Systems** (unconditional under standard Lean axioms):
   - `PaperLib.BlockDesign.exists_isTripleSystem_two_isResolvable_of_three_dvd` (publicly imported
     from `PaperLib.Combinatorics.Design.ResolvableTwofoldTriple`): a simple resolvable
     $\mathrm{TS}(v, 2)$ without repeated blocks exists on any `v`-element type `X` whenever
     `3 ∣ v`, `v ≠ 3`, and `v ≠ 6`.
   - `PaperLib.BlockDesign.exists_isTripleSystem_two_isResolvable_iff`,
     `PaperLib.BlockDesign.exists_isTripleSystem_two_isResolvable_fin_iff`: complete simple `iff`
     spectrum (`3 ∣ v ∧ v ≠ 3 ∧ v ≠ 6`).
   - `PaperLib.BlockDesign.exists_isMultisetTripleSystem_two_isMultisetResolvable_of_three_dvd`,
     `PaperLib.BlockDesign.exists_isMultisetTripleSystem_two_isMultisetResolvable_iff`,
     `PaperLib.BlockDesign.exists_isMultisetTripleSystem_two_isMultisetResolvable_fin_iff`
     (Hanani 1974): complete multiset `iff` spectrum (`3 ∣ v ∧ v ≠ 6`), combining simple existence
     for `v ≠ 3` with the standard Lean axioms order-`3` realization `2 • {Finset.univ}` and
     order-`6` obstruction.
2. **Ge–Ling $4$-GDD Spectrum of Type $2^u m^1$ and Brouwer–Schrijver–Hanani $2^w$ Spectrum**:
   - `PaperLib.BlockDesign.exists_isUniformSetGDD_four_of_isAdmissibleFourGDDParam` (`megatheorem`,
     Ge–Ling 2004): a uniform $4$-GDD of type $2^u m^1$ exists on any `(2 * u + m)`-element type
     `X` for every admissible parameter pair `(u, m)`.
   - `PaperLib.BlockDesign.exists_isUniformSetGDD_four_fin_of_isAdmissibleFourGDDParam`:
     `Fin (2 * u + m)` specialization.
   - `PaperLib.BlockDesign.exists_isUniformSetGDD_four_two_pow_of_mod_three_eq_one`,
     `PaperLib.BlockDesign.exists_isUniformSetGDD_four_two_pow_iff`,
     `PaperLib.BlockDesign.exists_isUniformSetGDD_four_two_pow_all_iff`
     (Brouwer–Schrijver–Hanani 1977): complete uniform $2^w$ `iff` spectrum (`w % 3 = 1 ∧ w ≠ 4`
     for `1 ≤ w`, plus `w = 0`).

Base cases under standard Lean axioms (`v ∈ {0, 3, 6, 9}`, `(u, m) = (6, 2)`, `u = 0`) and
hypothesis-sharpness obstructions (`v = 3` simple, `v = 6` multiset/simple, `w = 4`, and
`(u, m) = (6, 5)`) are proved without megatheorems in
`PaperLib.Combinatorics.BlockDesign.ResolvableSmallOrders`,
`PaperLib.Combinatorics.BlockDesign.SetGroupDivisible`, and
`PaperLib.Combinatorics.BlockDesign.SixFiveObstruction`.

## Main results

- `PaperLib.BlockDesign.exists_isTripleSystem_two_isResolvable_iff`,
  `PaperLib.BlockDesign.exists_isTripleSystem_two_isResolvable_fin_iff`: complete simple
  $\mathrm{RTS}(v, 2)$ characterization.
- `PaperLib.BlockDesign.exists_isMultisetTripleSystem_two_isMultisetResolvable_of_three_dvd`,
  `PaperLib.BlockDesign.exists_isMultisetTripleSystem_two_isMultisetResolvable_iff`,
  `PaperLib.BlockDesign.exists_isMultisetTripleSystem_two_isMultisetResolvable_fin_iff`: Hanani's
  complete multiset $\mathrm{RTS}(v, 2)$ characterization.
- `PaperLib.BlockDesign.exists_isUniformSetGDD_four_of_isAdmissibleFourGDDParam`,
  `PaperLib.BlockDesign.exists_isUniformSetGDD_four_fin_of_isAdmissibleFourGDDParam`: Ge–Ling
  existence of uniform $4$-GDDs of type $2^u m^1$.
- `PaperLib.BlockDesign.exists_isUniformSetGDD_four_two_pow_of_mod_three_eq_one`,
  `PaperLib.BlockDesign.exists_isUniformSetGDD_four_two_pow_iff`,
  `PaperLib.BlockDesign.exists_isUniformSetGDD_four_two_pow_all_iff`: Brouwer–Schrijver–Hanani
  spectrum for uniform $4$-GDDs of type $2^w$.

## References

- H. Hanani, "On resolvable balanced incomplete block designs," *Journal of Combinatorial Theory,
  Series A* **17** (1974), no. 3, 275–289.
- H. Hanani, "Balanced incomplete block designs and related designs," *Discrete Mathematics* **11**
  (1975), no. 3, 255–369, DOI: `10.1016/0012-365x(75)90040-0`.
- A. E. Brouwer, A. Schrijver, and H. Hanani, "Group divisible designs with block-size four,"
  *Discrete Mathematics* **20** (1977), 1–10.
- H. Shen, "Resolvable twofold triple systems without repeated blocks," *Kexue Tongbao* **32**
  (1987), 1441–1442.
- C. J. Colbourn and A. Rosa, *Triple Systems*, Oxford Mathematical Monographs, Oxford University
  Press, Oxford, 1999, DOI: `10.1093/oso/9780198535768.001.0001`.
- G. Ge and A. C. H. Ling, "Group divisible designs with block size four and group type
  $g^u m^1$ for small $g$," *Discrete Mathematics* **285** (2004), no. 1–3, 97–120,
  DOI: `10.1016/j.disc.2004.04.003`.
- R. J. R. Abel, G. Ge, and J. Yin, "Resolvable and Near-Resolvable Designs," and G. Ge, "Group
  Divisible Designs," in *Handbook of Combinatorial Designs*, 2nd ed., C. J. Colbourn and
  J. H. Dinitz (eds.), Chapman & Hall/CRC, Boca Raton, FL, 2007, pp. 124–132 and pp. 255–260,
  DOI: `10.1201/9781420010541`.
-/

public section

open Finset _root_.BlockDesign

namespace PaperLib.BlockDesign

/-! ### Section 1: Spectrum of Resolvable Twofold Triple Systems -/

/-- Complete simple spectrum for resolvable twofold triple systems (Colbourn–Rosa 1999;
Abel–Ge–Yin 2007): on a finite type `X` of cardinality `v`, a simple resolvable $\mathrm{TS}(v, 2)$
exists if and only if `3 ∣ v`, `v ≠ 3`, and `v ≠ 6`. -/
theorem exists_isTripleSystem_two_isResolvable_iff {X : Type*} [Fintype X] {v : ℕ}
    (hcard : Fintype.card X = v) :
    (∃ blocks : Finset (Finset X), IsTripleSystem v 2 blocks ∧ IsResolvable blocks) ↔
      3 ∣ v ∧ v ≠ 3 ∧ v ≠ 6 := by
  refine ⟨?_, fun ⟨h3, hne3, hne6⟩ ↦
    exists_isTripleSystem_two_isResolvable_of_three_dvd hcard h3 hne3 hne6⟩
  rintro ⟨blocks, hts, hres⟩
  refine ⟨hts.three_dvd_of_isResolvable hres, ?_, ?_⟩
  · rintro rfl
    exact not_isTripleSystem_three_two blocks hts
  · rintro rfl
    exact not_exists_isMultisetTripleSystem_six_two ⟨blocks.val, hts.toMultiset, hres.toMultiset⟩

/-- Complete simple spectrum for resolvable twofold triple systems on `Fin v`. -/
theorem exists_isTripleSystem_two_isResolvable_fin_iff (v : ℕ) :
    (∃ blocks : Finset (Finset (Fin v)), IsTripleSystem v 2 blocks ∧ IsResolvable blocks) ↔
      3 ∣ v ∧ v ≠ 3 ∧ v ≠ 6 :=
  exists_isTripleSystem_two_isResolvable_iff (Fintype.card_fin v)

/-- **Hanani's Theorem on Multiset-Resolvable Twofold Triple Systems** (H. Hanani, "On resolvable
balanced incomplete block designs," *J. Combin. Theory Ser. A* **17** (1974), no. 3, 275–289): on
any finite type `X` of cardinality `v` satisfying `3 ∣ v` and `v ≠ 6`, there exists a
multiset-resolvable twofold triple system $\mathrm{TS}(v, 2)$. -/
theorem exists_isMultisetTripleSystem_two_isMultisetResolvable_of_three_dvd
    {X : Type*} [Fintype X] {v : ℕ} (hcard : Fintype.card X = v) (h3 : 3 ∣ v) (hne6 : v ≠ 6) :
    ∃ blocks : Multiset (Finset X),
      IsMultisetTripleSystem v 2 blocks ∧ IsMultisetResolvable blocks := by
  rcases eq_or_ne v 3 with rfl | hne3
  · exact exists_isMultisetTripleSystem_three_two hcard
  · obtain ⟨blocks, hts, hres⟩ :=
      exists_isTripleSystem_two_isResolvable_of_three_dvd hcard h3 hne3 hne6
    exact ⟨blocks.val, hts.toMultiset, hres.toMultiset⟩

/-- Complete multiset spectrum for resolvable twofold triple systems (Hanani 1974): on a finite type
`X` of cardinality `v`, a multiset-resolvable $\mathrm{TS}(v, 2)$ exists if and only if `3 ∣ v` and
`v ≠ 6`. -/
theorem exists_isMultisetTripleSystem_two_isMultisetResolvable_iff {X : Type*} [Fintype X] {v : ℕ}
    (hcard : Fintype.card X = v) :
    (∃ blocks : Multiset (Finset X),
      IsMultisetTripleSystem v 2 blocks ∧ IsMultisetResolvable blocks) ↔
      3 ∣ v ∧ v ≠ 6 := by
  refine ⟨?_, fun ⟨h3, hne6⟩ ↦
    exists_isMultisetTripleSystem_two_isMultisetResolvable_of_three_dvd hcard h3 hne6⟩
  rintro ⟨blocks, hts, hres⟩
  refine ⟨hts.three_dvd_of_isMultisetResolvable hres, ?_⟩
  rintro rfl
  exact not_exists_isMultisetTripleSystem_six_two ⟨blocks, hts, hres⟩

/-- Complete multiset spectrum for resolvable twofold triple systems on `Fin v`. -/
theorem exists_isMultisetTripleSystem_two_isMultisetResolvable_fin_iff (v : ℕ) :
    (∃ blocks : Multiset (Finset (Fin v)),
      IsMultisetTripleSystem v 2 blocks ∧ IsMultisetResolvable blocks) ↔
      3 ∣ v ∧ v ≠ 6 :=
  exists_isMultisetTripleSystem_two_isMultisetResolvable_iff (Fintype.card_fin v)

/-! ### Section 2: Ge–Ling $4$-GDD Spectrum of Type $2^u m^1$ and Uniform $2^w$ Spectrum -/

/-- **Ge–Ling Existence Theorem for $4$-GDDs of Type $2^u m^1$**: for every admissible parameter
pair `(u, m)` satisfying `BlockDesign.IsAdmissibleFourGDDParam u m` and any finite type `X` of
cardinality `2 * u + m`, there exists a uniform $4$-GDD `(groups, blocks)` on `X` whose group
partition has exponential type $2^u m^1$.

**References**: G. Ge and A. C. H. Ling, "Group divisible designs with block size four and group
type $g^u m^1$ for small $g$," *Discrete Mathematics* **285** (2004), no. 1–3, 97–120,
DOI: `10.1016/j.disc.2004.04.003`; G. Ge, "Group Divisible Designs," in *Handbook of Combinatorial
Designs*, 2nd ed., C. J. Colbourn and J. H. Dinitz (eds.), Chapman & Hall/CRC, Boca Raton, FL,
2007, pp. 255–260, DOI: `10.1201/9781420010541`. -/
megatheorem exists_isUniformSetGDD_four_of_isAdmissibleFourGDDParam
    {X : Type*} [Fintype X] {u m : ℕ} (hcard : Fintype.card X = 2 * u + m)
    (hadm : IsAdmissibleFourGDDParam u m) :
    ∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPowOne u m groups

/-- Specialization of
`PaperLib.BlockDesign.exists_isUniformSetGDD_four_of_isAdmissibleFourGDDParam` to the canonical
finite ground type `Fin (2 * u + m)`. -/
@[megatheorem_corollary]
theorem exists_isUniformSetGDD_four_fin_of_isAdmissibleFourGDDParam {u m : ℕ}
    (hadm : IsAdmissibleFourGDDParam u m) :
    ∃ groups blocks : Finset (Finset (Fin (2 * u + m))),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPowOne u m groups :=
  exists_isUniformSetGDD_four_of_isAdmissibleFourGDDParam (Fintype.card_fin _) hadm

/-- Sufficiency direction of the Brouwer–Schrijver–Hanani uniform $2^w$ spectrum: whenever
`Fintype.card X = 2 * w`, `w % 3 = 1`, and `w ≠ 4`, there exists a uniform $4$-GDD on `X` of group
type $2^w$. -/
@[megatheorem_corollary]
theorem exists_isUniformSetGDD_four_two_pow_of_mod_three_eq_one {X : Type*} [Fintype X] {w : ℕ}
    (hcard : Fintype.card X = 2 * w) (hmod : w % 3 = 1) (hne4 : w ≠ 4) :
    ∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPow w groups := by
  rcases eq_or_ne w 1 with rfl | hne1
  · obtain ⟨groups, blocks, h, ht⟩ :=
      exists_isUniformSetGDD_four_zero_one (by decide : 1 ≤ 2) (by omega : Fintype.card X = 2)
    exact ⟨groups, blocks, h, hasGroupTypeTwoPowOne_two_iff.mp ht⟩
  · have hw7 : 7 ≤ w := by omega
    have hadm : IsAdmissibleFourGDDParam (w - 1) 2 := by
      rw [isAdmissibleFourGDDParam_iff]
      refine ⟨by omega, by omega, by decide, by decide, by omega,
        by simp, by simp, by simp, by simp, by simp, by simp⟩
    obtain ⟨groups, blocks, h, ht⟩ :=
      exists_isUniformSetGDD_four_of_isAdmissibleFourGDDParam
        (X := X) (u := w - 1) (m := 2) (by omega) hadm
    have hw_eq : w - 1 + 1 = w := by omega
    exact ⟨groups, blocks, h, hw_eq ▸ hasGroupTypeTwoPowOne_two_iff.mp ht⟩

/-- **Brouwer–Schrijver–Hanani Uniform $2^w$ Spectrum** (A. E. Brouwer, A. Schrijver, and
H. Hanani, "Group divisible designs with block-size four," *Discrete Mathematics* **20** (1977),
1–10): for `1 ≤ w` and `Fintype.card X = 2 * w`, a uniform $4$-GDD on `X` of group type $2^w$
exists if and only if `w % 3 = 1` and `w ≠ 4`. -/
@[megatheorem_corollary]
theorem exists_isUniformSetGDD_four_two_pow_iff {X : Type*} [Fintype X] {w : ℕ} (hw : 1 ≤ w)
    (hcard : Fintype.card X = 2 * w) :
    (∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPow w groups) ↔
      w % 3 = 1 ∧ w ≠ 4 := by
  refine ⟨?_, fun ⟨hmod, hne4⟩ ↦
    exists_isUniformSetGDD_four_two_pow_of_mod_three_eq_one hcard hmod hne4⟩
  rintro ⟨groups, blocks, h, ht⟩
  obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
  have ht1 : HasGroupTypeTwoPowOne u 2 groups := hasGroupTypeTwoPowOne_two_iff.mpr ht
  have hdvd : 3 ∣ u := h.three_dvd_of_hasGroupTypeTwoPowOne ht1
  refine ⟨by omega, ?_⟩
  rintro h4
  have hu3 : u = 3 := by omega
  subst hu3
  exact not_exists_isUniformSetGDD_four_two_pow_four ⟨groups, blocks, h, ht⟩

/-- All-orders uniform $2^w$ spectrum: for any `w : ℕ` and `Fintype.card X = 2 * w`, a uniform
$4$-GDD on `X` of group type $2^w$ exists if and only if `w = 0` or `w % 3 = 1 ∧ w ≠ 4`. -/
@[megatheorem_corollary]
theorem exists_isUniformSetGDD_four_two_pow_all_iff {X : Type*} [Fintype X] {w : ℕ}
    (hcard : Fintype.card X = 2 * w) :
    (∃ groups blocks : Finset (Finset X),
      IsUniformSetGDD 4 groups blocks ∧ HasGroupTypeTwoPow w groups) ↔
      w = 0 ∨ (w % 3 = 1 ∧ w ≠ 4) := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact iff_of_true (exists_isUniformSetGDD_four_two_pow_zero (by omega : Fintype.card X = 0))
      (Or.inl rfl)
  · simp only [hw, false_or]
    exact exists_isUniformSetGDD_four_two_pow_iff (by omega) hcard

end PaperLib.BlockDesign
