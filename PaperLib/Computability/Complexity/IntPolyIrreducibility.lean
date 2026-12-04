module

public import PaperLib.Computability.Complexity.BinaryArith.Basic
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.FieldTheory.Minpoly.Primitive

import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.IntPolyIrreducibility.Cert
import PaperLib.Computability.Complexity.IntPolyIrreducibility.Completeness
import PaperLib.Computability.Complexity.IntPolyIrreducibility.Soundness
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.Polynomial.XPow.SubC

/-!
# NP Certificates for Irreducibility of Integer Polynomials (Cantor 1981)

Formalizes the decision set of nonconstant irreducible integer polynomials encoded via dense
little-endian binary integer coefficient lists (`_root_.Computability.encodeBinaryIntList`),
a complete proof under standard Lean axioms of Cantor's polynomial-time-verifiable irreducibility
certificate theorem (`Journal of Algorithms`, 1981), equivalence with `TauCeti.primitiveMinpoly`
encodings of algebraic numbers over `ℚ`, and unconditional base-case and sharpness results.

## Main definitions

- `PaperLib.Computability.nonconstIrreducibleIntPolyCoeffs`: set of dense little-endian
  coefficient lists of nonconstant irreducible polynomials `P ∈ ℤ[X]`.
- `PaperLib.Computability.primitiveMinpolyCoeffListSet`: set of coefficient lists of
  positive-leading-coefficient nonconstant irreducible integer polynomials, equivalent to
  `TauCeti.primitiveMinpoly α` coefficient lists.
- `PaperLib.Computability.monicLinearIntPolyCoeffs`: tractable base family of monic linear
  integer polynomial coefficient lists `[c₀, 1]`.

## Main results

- `PaperLib.Computability.mem_nonconstIrreducibleIntPolyCoeffs_iff`,
  `PaperLib.Computability.two_le_length_of_mem_nonconstIrreducibleIntPolyCoeffs`,
  `PaperLib.Computability.getLastD_ne_zero_of_mem_nonconstIrreducibleIntPolyCoeffs`,
  `PaperLib.Computability.irreducible_ofCoeffList_of_mem_nonconstIrreducibleIntPolyCoeffs`,
  `PaperLib.Computability.mem_nonconstIrreducibleIntPolyCoeffs_of_ofCoeffList`,
  `PaperLib.Computability.isPrimitive_ofCoeffList_of_mem_nonconstIrreducibleIntPolyCoeffs`:
  syntactic, algebraic, and primitivity characterizations of `nonconstIrreducibleIntPolyCoeffs`.
- `PaperLib.Computability.cantor_irreducibleIntPoly_inNP`: Cantor (1981) $\mathrm{NP}$ membership
  of `nonconstIrreducibleIntPolyCoeffs` under `encodeBinaryIntList`, proved under standard Lean
  axioms via Rabin finite-field irreducibility certificates, Hensel lifting, and LLL-reduced
  orthogonal lattice lower-bound certificates.
- `PaperLib.Computability.mem_primitiveMinpolyCoeffListSet_iff` and
  `PaperLib.Computability.primitiveMinpolyCoeffListSet_inNP`: characterization via
  `TauCeti.primitiveMinpoly` and proof of `InNP encodeBinaryIntList primitiveMinpolyCoeffListSet`.
- `PaperLib.Computability.monicLinearIntPolyCoeffs_subset` and
  `PaperLib.Computability.monicLinearIntPolyCoeffs_inP`: unconditional base-case containment
  and decidability in $\mathrm{P}$ under standard Lean axioms.
- `PaperLib.Computability.not_mem_nonconstIrreducibleIntPolyCoeffs_of_length_lt_two`,
  `PaperLib.Computability.not_mem_nonconstIrreducibleIntPolyCoeffs_of_getLastD_eq_zero`,
  `PaperLib.Computability.not_mem_nonconstIrreducibleIntPolyCoeffs_of_not_isPrimitive`,
  `PaperLib.Computability.not_mem_primitiveMinpolyCoeffListSet_of_getLastD_nonpos`, and
  `PaperLib.Computability.exists_mem_and_not_mem_nonconstIrreducibleIntPolyCoeffs`:
  unconditional sharpness obstructions and non-vacuity under standard Lean axioms.

## References

- D. G. Cantor, *Irreducible polynomials with integral coefficients have succinct certificates*,
  Journal of Algorithms 2 (1981), no. 4, 385–392, `doi:10.1016/0196-6774(81)90036-5`.
- J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, `doi:10.1017/cbo9781139856065`.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, ISBN `978-0-521-42426-4`.

## Tags

computational complexity, NP, integer polynomials, irreducibility, Cantor certificate
-/

public section

namespace PaperLib.Computability

open Polynomial
open _root_.Computability

private lemma getLastD_eq_getD_length_sub_one {α : Type*} (l : List α) (d : α) :
    l.getLastD d = l.getD (l.length - 1) d := by
  cases l with
  | nil => rfl
  | cons a t =>
    induction t generalizing a with
    | nil => simp
    | cons b t ih => simpa using ih b

private lemma natDegree_ofCoeffList_eq {cs : List ℤ} (h2 : 2 ≤ cs.length)
    (hlast : cs.getLastD 0 ≠ 0) :
    (ofCoeffList cs).natDegree = cs.length - 1 ∧ ofCoeffList cs ≠ 0 := by
  have hc : (ofCoeffList cs).coeff (cs.length - 1) ≠ 0 := by
    rw [coeff_ofCoeffList, ← getLastD_eq_getD_length_sub_one]
    exact hlast
  have hne : ofCoeffList cs ≠ 0 := fun h0 ↦ by simp [h0] at hc
  have hle : (ofCoeffList cs).natDegree ≤ cs.length - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : cs.length ≤ n), Option.getD_none]
  have hge : cs.length - 1 ≤ (ofCoeffList cs).natDegree := le_natDegree_of_ne_zero hc
  exact ⟨le_antisymm hle hge, hne⟩

private lemma map_coeff_ofCoeffList_eq {cs : List ℤ} (h2 : 2 ≤ cs.length)
    (hlast : cs.getLastD 0 ≠ 0) :
    (List.range ((ofCoeffList cs).natDegree + 1)).map (ofCoeffList cs).coeff = cs := by
  have hdeg := (natDegree_ofCoeffList_eq h2 hlast).1
  refine List.ext_getElem (by simp [hdeg]; omega) fun i hi _ ↦ ?_
  have hi' : i < cs.length := by rw [hdeg] at hi; omega
  simp only [List.getElem_map, List.getElem_range, coeff_ofCoeffList]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]

/-- Set of little-endian dense coefficient lists encoding nonconstant irreducible integer
polynomials `P ∈ ℤ[X]` (`1 ≤ P.natDegree` and `Irreducible P`). -/
@[expose] def nonconstIrreducibleIntPolyCoeffs : Set (List ℤ) :=
  {cs | ∃ P : ℤ[X], 1 ≤ P.natDegree ∧ Irreducible P ∧
    cs = (List.range (P.natDegree + 1)).map P.coeff}

/-- Definitional unfolding of `PaperLib.Computability.nonconstIrreducibleIntPolyCoeffs`. -/
theorem nonconstIrreducibleIntPolyCoeffs_def :
    nonconstIrreducibleIntPolyCoeffs =
      {cs : List ℤ | ∃ P : ℤ[X], 1 ≤ P.natDegree ∧ Irreducible P ∧
        cs = (List.range (P.natDegree + 1)).map P.coeff} :=
  rfl

/-- Syntactic and algebraic characterization of membership in
`PaperLib.Computability.nonconstIrreducibleIntPolyCoeffs`. -/
theorem mem_nonconstIrreducibleIntPolyCoeffs_iff (cs : List ℤ) :
    cs ∈ nonconstIrreducibleIntPolyCoeffs ↔
      2 ≤ cs.length ∧ cs.getLastD 0 ≠ 0 ∧ Irreducible (ofCoeffList cs) := by
  constructor
  · rintro ⟨P, hdeg, hIrr, rfl⟩
    have hP0 : P ≠ 0 := hIrr.ne_zero
    have hof : ofCoeffList ((List.range (P.natDegree + 1)).map P.coeff) = P := by
      have hrev : ((List.range (P.natDegree + 1)).map P.coeff) = P.coeffList.reverse := by
        rw [coeffList_of_ne_zero hP0, List.map_reverse, List.reverse_reverse]
      rw [hrev, ofCoeffList_reverse_coeffList]
    have h2 : 2 ≤ ((List.range (P.natDegree + 1)).map P.coeff).length := by
      simp only [List.length_map, List.length_range]; omega
    have hlast : ((List.range (P.natDegree + 1)).map P.coeff).getLastD 0 ≠ 0 := by
      rw [getLastD_eq_getD_length_sub_one, List.length_map, List.length_range,
        List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : P.natDegree + 1 - 1 < P.natDegree + 1)]
      simpa using leadingCoeff_ne_zero.mpr hP0
    refine ⟨h2, hlast, ?_⟩
    rw [hof]
    exact hIrr
  · rintro ⟨h2, hlast, hIrr⟩
    obtain ⟨hdeg, _⟩ := natDegree_ofCoeffList_eq h2 hlast
    refine ⟨ofCoeffList cs, by omega, hIrr, (map_coeff_ofCoeffList_eq h2 hlast).symm⟩

/-- Every coefficient list in `nonconstIrreducibleIntPolyCoeffs` has length at least `2`. -/
theorem two_le_length_of_mem_nonconstIrreducibleIntPolyCoeffs {cs : List ℤ}
    (hcs : cs ∈ nonconstIrreducibleIntPolyCoeffs) : 2 ≤ cs.length :=
  ((mem_nonconstIrreducibleIntPolyCoeffs_iff cs).mp hcs).1

/-- Every coefficient list in `nonconstIrreducibleIntPolyCoeffs` has nonzero leading entry. -/
theorem getLastD_ne_zero_of_mem_nonconstIrreducibleIntPolyCoeffs {cs : List ℤ}
    (hcs : cs ∈ nonconstIrreducibleIntPolyCoeffs) : cs.getLastD 0 ≠ 0 :=
  ((mem_nonconstIrreducibleIntPolyCoeffs_iff cs).mp hcs).2.1

/-- For every `cs ∈ nonconstIrreducibleIntPolyCoeffs`, `Polynomial.ofCoeffList cs` is irreducible
in `ℤ[X]`. -/
theorem irreducible_ofCoeffList_of_mem_nonconstIrreducibleIntPolyCoeffs {cs : List ℤ}
    (hcs : cs ∈ nonconstIrreducibleIntPolyCoeffs) : Irreducible (ofCoeffList cs) :=
  ((mem_nonconstIrreducibleIntPolyCoeffs_iff cs).mp hcs).2.2

/-- Sufficient condition for membership in `nonconstIrreducibleIntPolyCoeffs`. -/
theorem mem_nonconstIrreducibleIntPolyCoeffs_of_ofCoeffList {cs : List ℤ}
    (h2 : 2 ≤ cs.length) (hlast : cs.getLastD 0 ≠ 0) (hIrr : Irreducible (ofCoeffList cs)) :
    cs ∈ nonconstIrreducibleIntPolyCoeffs :=
  (mem_nonconstIrreducibleIntPolyCoeffs_iff cs).mpr ⟨h2, hlast, hIrr⟩

/-- Every polynomial encoded by `cs ∈ nonconstIrreducibleIntPolyCoeffs` is primitive over `ℤ`. -/
theorem isPrimitive_ofCoeffList_of_mem_nonconstIrreducibleIntPolyCoeffs {cs : List ℤ}
    (hcs : cs ∈ nonconstIrreducibleIntPolyCoeffs) : (ofCoeffList cs).IsPrimitive := by
  obtain ⟨h2, hlast, hIrr⟩ := (mem_nonconstIrreducibleIntPolyCoeffs_iff cs).mp hcs
  obtain ⟨hdeg, _⟩ := natDegree_ofCoeffList_eq h2 hlast
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rcases hr with ⟨Q, hQ⟩
  rcases hIrr.isUnit_or_isUnit hQ with hu | hu
  · exact isUnit_C.mp hu
  · have hq0 : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hle : (ofCoeffList cs).natDegree ≤ (C r).natDegree + Q.natDegree := by
      rw [hQ]
      exact Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_C, hq0] at hle
    omega

/-- **Cantor's irreducibility certificate theorem (1981)**: deciding whether a nonconstant integer
polynomial given by its dense binary coefficient list is irreducible in `ℤ[X]` belongs to
`_root_.Computability.InNP _root_.Computability.encodeBinaryIntList`.

Reference: D. G. Cantor (1981), "Irreducible polynomials with integral coefficients have succinct
certificates", *Journal of Algorithms* 2 (1981), no. 4, 385–392, Theorem (p. 386),
`doi:10.1016/0196-6774(81)90036-5`. -/
theorem cantor_irreducibleIntPoly_inNP :
    InNP encodeBinaryIntList nonconstIrreducibleIntPolyCoeffs :=
  IntPolyIrred.inNP_of_checkIrredCert
    (fun cs cert h ↦ (mem_nonconstIrreducibleIntPolyCoeffs_iff cs).mpr
      (IntPolyIrred.checkIrredCert_sound cs cert h))
    (fun cs h ↦ IntPolyIrred.exists_checkIrredCert cs
      ((mem_nonconstIrreducibleIntPolyCoeffs_iff cs).mp h))

/-- Coefficient lists encoding primitive minimal polynomials `TauCeti.primitiveMinpoly α` of
algebraic elements `α : AlgebraicClosure ℚ`. -/
@[expose] def primitiveMinpolyCoeffListSet : Set (List ℤ) :=
  {cs | ∃ α : AlgebraicClosure ℚ,
    cs = (List.range ((TauCeti.primitiveMinpoly α).natDegree + 1)).map
      (TauCeti.primitiveMinpoly α).coeff}

/-- Definitional unfolding of `PaperLib.Computability.primitiveMinpolyCoeffListSet`. -/
theorem primitiveMinpolyCoeffListSet_def :
    primitiveMinpolyCoeffListSet =
      {cs : List ℤ | ∃ α : AlgebraicClosure ℚ,
        cs = (List.range ((TauCeti.primitiveMinpoly α).natDegree + 1)).map
          (TauCeti.primitiveMinpoly α).coeff} :=
  rfl

/-- A list `cs : List ℤ` encodes `TauCeti.primitiveMinpoly α` for some `α : AlgebraicClosure ℚ` if
and only if `cs` lies in `nonconstIrreducibleIntPolyCoeffs` and has positive leading coefficient
`0 < cs.getLastD 0`. -/
theorem mem_primitiveMinpolyCoeffListSet_iff (cs : List ℤ) :
    cs ∈ primitiveMinpolyCoeffListSet ↔
      cs ∈ nonconstIrreducibleIntPolyCoeffs ∧ 0 < cs.getLastD 0 := by
  constructor
  · rintro ⟨α, rfl⟩
    have hα_alg : IsAlgebraic ℚ α := Algebra.IsAlgebraic.isAlgebraic α
    have hdeg : 1 ≤ (TauCeti.primitiveMinpoly α).natDegree := by
      rw [TauCeti.natDegree_primitiveMinpoly]
      exact minpoly.natDegree_pos hα_alg.isIntegral
    have hmem : (List.range ((TauCeti.primitiveMinpoly α).natDegree + 1)).map
        (TauCeti.primitiveMinpoly α).coeff ∈ nonconstIrreducibleIntPolyCoeffs := by
      rw [nonconstIrreducibleIntPolyCoeffs_def]
      exact ⟨TauCeti.primitiveMinpoly α, hdeg, TauCeti.irreducible_primitiveMinpoly hα_alg, rfl⟩
    have hlast : 0 < ((List.range ((TauCeti.primitiveMinpoly α).natDegree + 1)).map
        (TauCeti.primitiveMinpoly α).coeff).getLastD 0 := by
      rw [getLastD_eq_getD_length_sub_one, List.length_map, List.length_range,
        List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega :
          (TauCeti.primitiveMinpoly α).natDegree + 1 - 1 <
            (TauCeti.primitiveMinpoly α).natDegree + 1)]
      have hpos := TauCeti.leadingCoeff_primitiveMinpoly_pos α
      rw [Polynomial.leadingCoeff] at hpos
      simpa using hpos
    exact ⟨hmem, hlast⟩
  · rintro ⟨hmem, hpos⟩
    rw [mem_nonconstIrreducibleIntPolyCoeffs_iff] at hmem
    obtain ⟨h2, hlast, hIrr⟩ := hmem
    obtain ⟨hdeg, hne⟩ := natDegree_ofCoeffList_eq h2 hlast
    set P : ℤ[X] := ofCoeffList cs
    have hlc : 0 < P.leadingCoeff := by
      rw [leadingCoeff, hdeg, coeff_ofCoeffList, ← getLastD_eq_getD_length_sub_one]
      exact hpos
    have hPQ_deg : 1 ≤ (P.map (Int.castRingHom (AlgebraicClosure ℚ))).natDegree := by
      rw [natDegree_map_eq_of_injective (RingHom.injective_int _)]
      omega
    have hPQ_deg' : (P.map (Int.castRingHom (AlgebraicClosure ℚ))).degree ≠ 0 := by
      rw [degree_eq_natDegree (Polynomial.map_ne_zero_iff (RingHom.injective_int _) |>.mpr hne)]
      intro h0
      have h0' : (P.map (Int.castRingHom (AlgebraicClosure ℚ))).natDegree = 0 := by
        exact_mod_cast h0
      omega
    obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root _ hPQ_deg'
    have haeval : aeval α P = 0 := by
      have hmap : Int.castRingHom (AlgebraicClosure ℚ) = algebraMap ℤ (AlgebraicClosure ℚ) :=
        Subsingleton.elim _ _
      rw [aeval_def, ← eval_map, ← hmap]
      exact hα_root
    have hprim : TauCeti.primitiveMinpoly α = P :=
      TauCeti.primitiveMinpoly_eq_of_irreducible hIrr hlc haeval
    refine ⟨α, ?_⟩
    rw [hprim]
    exact (map_coeff_ofCoeffList_eq h2 hlast).symm

private lemma inP_of_eq_set {α αΓ : Type} {ea : α → List αΓ} {S T : Set α}
    (hS : InP ea S) (h : S = T) : InP ea T := h ▸ hS

/-- `PaperLib.Computability.primitiveMinpolyCoeffListSet` belongs to
`_root_.Computability.InNP _root_.Computability.encodeBinaryIntList`, derived from Cantor's
theorem by checking positivity of the leading coefficient in polynomial time. -/
theorem primitiveMinpolyCoeffListSet_inNP :
    InNP encodeBinaryIntList primitiveMinpolyCoeffListSet := by
  have heq : primitiveMinpolyCoeffListSet =
      nonconstIrreducibleIntPolyCoeffs ∩ {cs : List ℤ | 0 < cs.getLastD 0} := by
    ext cs
    exact mem_primitiveMinpolyCoeffListSet_iff cs
  have hpos_inP : InP encodeBinaryIntList {cs : List ℤ | 0 < cs.getLastD 0} := by
    have hlen : ComputableInPolyTime encodeBinaryIntList unaryUnit List.length :=
      computableInPolyTime_binaryIntList_length
    have hsub1 : ComputableInPolyTime encodeBinaryIntList unaryUnit
        (fun cs : List ℤ ↦ cs.length - 1) :=
      (hlen.prodMk (computableInPolyTime_const encodeBinaryIntList unaryUnit 1)).comp
        computableInPolyTime_sub_unary
    have hlast : ComputableInPolyTime encodeBinaryIntList encodeBinaryInt
        (fun cs : List ℤ ↦ cs.getLastD 0) :=
      (((computableInPolyTime_id encodeBinaryIntList).prodMk hsub1).comp
        computableInPolyTime_binaryIntList_getD).of_eq fun cs ↦ by
          rw [getLastD_eq_getD_length_sub_one]; rfl
    have hisZero : ComputableInPolyTime encodeBinaryIntList encodeBool
        (fun cs : List ℤ ↦ decide (cs.getLastD 0 = 0)) :=
      (hlast.prodMk (computableInPolyTime_const encodeBinaryIntList encodeBinaryInt 0)).comp
        computableInPolyTime_binaryInt_eq
    have hisNeg : ComputableInPolyTime encodeBinaryIntList encodeBool
        (fun cs : List ℤ ↦ decide (cs.getLastD 0 < 0)) :=
      hlast.comp computableInPolyTime_int_isNeg
    have hpred := InP.of_bool_computableInPolyTime
      (fun cs : List ℤ ↦ !(decide (cs.getLastD 0 = 0)) && !(decide (cs.getLastD 0 < 0)))
      (hisZero.not.and hisNeg.not)
    refine inP_of_eq_set hpred ?_
    ext cs
    simp only [Set.mem_ofPred_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  rw [heq]
  exact cantor_irreducibleIntPoly_inNP.inter_inP hpos_inP

/-- Monic linear integer polynomials `[c₀, 1]` form a tractable base family inside
`nonconstIrreducibleIntPolyCoeffs`. -/
@[expose] def monicLinearIntPolyCoeffs : Set (List ℤ) :=
  {cs | cs.length = 2 ∧ cs.getD 1 0 = 1}

/-- Membership characterization for `PaperLib.Computability.monicLinearIntPolyCoeffs`. -/
theorem mem_monicLinearIntPolyCoeffs_iff (cs : List ℤ) :
    cs ∈ monicLinearIntPolyCoeffs ↔ cs.length = 2 ∧ cs.getD 1 0 = 1 :=
  Iff.rfl

/-- Every monic linear integer polynomial `[c₀, 1]` is nonconstant and irreducible in `ℤ[X]`
(proved under standard Lean axioms). -/
theorem monicLinearIntPolyCoeffs_subset :
    monicLinearIntPolyCoeffs ⊆ nonconstIrreducibleIntPolyCoeffs := by
  intro cs ⟨hlen, h1⟩
  have hget1 : cs.getLastD 0 = 1 := by rw [getLastD_eq_getD_length_sub_one, hlen]; exact h1
  rw [mem_nonconstIrreducibleIntPolyCoeffs_iff]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hget1]; decide
  · rcases List.length_eq_two.mp hlen with ⟨a, b, rfl⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some] at h1
    subst h1
    have hof : ofCoeffList [a, 1] = X - C (-a) := by
      rw [ofCoeffList_cons, ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero, map_one,
        mul_one, C_neg, sub_neg_eq_add, add_comm]
    rw [hof]
    exact Polynomial.irreducible_X_sub_C (-a)

/-- Recognizing monic linear integer polynomials belongs to `_root_.Computability.InP` under
standard Lean axioms. -/
theorem monicLinearIntPolyCoeffs_inP :
    InP encodeBinaryIntList monicLinearIntPolyCoeffs := by
  have hlen : ComputableInPolyTime encodeBinaryIntList unaryUnit List.length :=
    computableInPolyTime_binaryIntList_length
  have h1 : ComputableInPolyTime encodeBinaryIntList encodeBinaryInt
      (fun cs : List ℤ ↦ cs.getD 1 0) :=
    ((computableInPolyTime_id encodeBinaryIntList).prodMk
      (computableInPolyTime_const encodeBinaryIntList unaryUnit 1)).comp
      computableInPolyTime_binaryIntList_getD
  have hchk1 : ComputableInPolyTime encodeBinaryIntList encodeBool
      (fun cs : List ℤ ↦ decide (cs.length = 2)) :=
    (hlen.prodMk (computableInPolyTime_const encodeBinaryIntList unaryUnit 2)).comp
      computableInPolyTime_eq_unary
  have hchk2 : ComputableInPolyTime encodeBinaryIntList encodeBool
      (fun cs : List ℤ ↦ decide (cs.getD 1 0 = 1)) :=
    (h1.prodMk (computableInPolyTime_const encodeBinaryIntList encodeBinaryInt 1)).comp
      computableInPolyTime_binaryInt_eq
  have hpred := InP.of_bool_computableInPolyTime
    (fun cs : List ℤ ↦ decide (cs.length = 2) && decide (cs.getD 1 0 = 1))
    (hchk1.and hchk2)
  refine inP_of_eq_set hpred ?_
  ext cs
  simp [monicLinearIntPolyCoeffs]

/-- Coefficient lists of length strictly below `2` represent constants or the zero polynomial and
are therefore excluded from `nonconstIrreducibleIntPolyCoeffs`. -/
theorem not_mem_nonconstIrreducibleIntPolyCoeffs_of_length_lt_two {cs : List ℤ}
    (h : cs.length < 2) : cs ∉ nonconstIrreducibleIntPolyCoeffs := by
  intro hmem
  have h2 := two_le_length_of_mem_nonconstIrreducibleIntPolyCoeffs hmem
  omega

/-- The empty coefficient list `[]` does not lie in `nonconstIrreducibleIntPolyCoeffs`. -/
@[simp]
theorem nil_not_mem_nonconstIrreducibleIntPolyCoeffs :
    ([] : List ℤ) ∉ nonconstIrreducibleIntPolyCoeffs :=
  not_mem_nonconstIrreducibleIntPolyCoeffs_of_length_lt_two (by decide)

/-- A singleton coefficient list `[c]` (degree `≤ 0`) does not lie in
`nonconstIrreducibleIntPolyCoeffs`. -/
@[simp]
theorem singleton_not_mem_nonconstIrreducibleIntPolyCoeffs (c : ℤ) :
    [c] ∉ nonconstIrreducibleIntPolyCoeffs :=
  not_mem_nonconstIrreducibleIntPolyCoeffs_of_length_lt_two (by simp)

/-- Coefficient lists with a trailing zero (`cs.getLastD 0 = 0`) are excluded from
`nonconstIrreducibleIntPolyCoeffs`. -/
theorem not_mem_nonconstIrreducibleIntPolyCoeffs_of_getLastD_eq_zero {cs : List ℤ}
    (h : cs.getLastD 0 = 0) : cs ∉ nonconstIrreducibleIntPolyCoeffs := by
  intro hmem
  exact getLastD_ne_zero_of_mem_nonconstIrreducibleIntPolyCoeffs hmem h

/-- Non-primitive integer polynomials are excluded from `nonconstIrreducibleIntPolyCoeffs`
(even when irreducible over `ℚ`, such as `2 * X`). -/
theorem not_mem_nonconstIrreducibleIntPolyCoeffs_of_not_isPrimitive {cs : List ℤ}
    (h : ¬ (ofCoeffList cs).IsPrimitive) : cs ∉ nonconstIrreducibleIntPolyCoeffs := by
  intro hmem
  exact h (isPrimitive_ofCoeffList_of_mem_nonconstIrreducibleIntPolyCoeffs hmem)

/-- Coefficient lists with nonpositive last entry are excluded from
`primitiveMinpolyCoeffListSet`. -/
theorem not_mem_primitiveMinpolyCoeffListSet_of_getLastD_nonpos {cs : List ℤ}
    (h : cs.getLastD 0 ≤ 0) : cs ∉ primitiveMinpolyCoeffListSet := by
  intro hmem
  have hpos := ((mem_primitiveMinpolyCoeffListSet_iff cs).mp hmem).2
  omega

/-- The empty coefficient list `[]` does not lie in `primitiveMinpolyCoeffListSet`. -/
@[simp]
theorem nil_not_mem_primitiveMinpolyCoeffListSet :
    ([] : List ℤ) ∉ primitiveMinpolyCoeffListSet := by
  intro hmem
  exact nil_not_mem_nonconstIrreducibleIntPolyCoeffs
    ((mem_primitiveMinpolyCoeffListSet_iff _).mp hmem).1

/-- A singleton coefficient list `[c]` does not lie in `primitiveMinpolyCoeffListSet`. -/
@[simp]
theorem singleton_not_mem_primitiveMinpolyCoeffListSet (c : ℤ) :
    [c] ∉ primitiveMinpolyCoeffListSet := by
  intro hmem
  exact singleton_not_mem_nonconstIrreducibleIntPolyCoeffs c
    ((mem_primitiveMinpolyCoeffListSet_iff _).mp hmem).1

/-- The empty coefficient list `[]` does not lie in `monicLinearIntPolyCoeffs`. -/
@[simp]
theorem nil_not_mem_monicLinearIntPolyCoeffs :
    ([] : List ℤ) ∉ monicLinearIntPolyCoeffs := by
  rintro ⟨hlen, _⟩
  simp at hlen

/-- A singleton coefficient list `[c]` does not lie in `monicLinearIntPolyCoeffs`. -/
@[simp]
theorem singleton_not_mem_monicLinearIntPolyCoeffs (c : ℤ) :
    [c] ∉ monicLinearIntPolyCoeffs := by
  rintro ⟨hlen, _⟩
  simp at hlen

/-- A two-element list `[a, b]` lies in `monicLinearIntPolyCoeffs` iff `b = 1`. -/
@[simp]
theorem pair_mem_monicLinearIntPolyCoeffs_iff (a b : ℤ) :
    [a, b] ∈ monicLinearIntPolyCoeffs ↔ b = 1 := by
  simp [monicLinearIntPolyCoeffs]

/-- Every monic linear coefficient list `[c₀, 1]` lies in `nonconstIrreducibleIntPolyCoeffs`. -/
@[simp]
theorem pair_one_mem_nonconstIrreducibleIntPolyCoeffs (c₀ : ℤ) :
    [c₀, 1] ∈ nonconstIrreducibleIntPolyCoeffs :=
  monicLinearIntPolyCoeffs_subset (by simp)

/-- Every monic linear coefficient list `[c₀, 1]` lies in `primitiveMinpolyCoeffListSet`. -/
@[simp]
theorem pair_one_mem_primitiveMinpolyCoeffListSet (c₀ : ℤ) :
    [c₀, 1] ∈ primitiveMinpolyCoeffListSet :=
  (mem_primitiveMinpolyCoeffListSet_iff _).mpr ⟨pair_one_mem_nonconstIrreducibleIntPolyCoeffs c₀,
    by simp⟩

private lemma mem_101_nonconstIrreducibleIntPolyCoeffs :
    ([1, 0, 1] : List ℤ) ∈ nonconstIrreducibleIntPolyCoeffs := by
  have hof101 : ofCoeffList ([1, 0, 1] : List ℤ) = X ^ 2 + 1 := by
    simp [ofCoeffList_cons, ofCoeffList_nil]; ring
  have hirr_rat : Irreducible (X ^ 2 + 1 : ℚ[X]) := Polynomial.irreducible_X_sq_add_one ℚ
  have hirr_int : Irreducible (X ^ 2 + 1 : ℤ[X]) := by
    have hmon : (X ^ 2 + 1 : ℤ[X]).Monic := by monicity!
    rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive]
    simpa [Polynomial.map_add, Polynomial.map_pow] using hirr_rat
  exact mem_nonconstIrreducibleIntPolyCoeffs_of_ofCoeffList
    (by decide) (by decide) (hof101 ▸ hirr_int)

/-- Non-vacuity under standard Lean axioms: both `primitiveMinpolyCoeffListSet` (hence
`nonconstIrreducibleIntPolyCoeffs`) and its complement in `List ℤ` are inhabited. -/
theorem exists_mem_and_not_mem_nonconstIrreducibleIntPolyCoeffs :
    ∃ cs₁ cs₂ : List ℤ,
      cs₁ ∈ primitiveMinpolyCoeffListSet ∧
      cs₁ ∈ nonconstIrreducibleIntPolyCoeffs ∧
      cs₂ ∉ nonconstIrreducibleIntPolyCoeffs := by
  have hmem101 : ([1, 0, 1] : List ℤ) ∈ nonconstIrreducibleIntPolyCoeffs :=
    mem_101_nonconstIrreducibleIntPolyCoeffs
  have hprim101 : ([1, 0, 1] : List ℤ) ∈ primitiveMinpolyCoeffListSet :=
    (mem_primitiveMinpolyCoeffListSet_iff _).mpr ⟨hmem101, by decide⟩
  have hnot_deg0 : ([2] : List ℤ) ∉ nonconstIrreducibleIntPolyCoeffs :=
    singleton_not_mem_nonconstIrreducibleIntPolyCoeffs 2
  exact ⟨[1, 0, 1], [2], hprim101, hmem101, hnot_deg0⟩

-- Concrete non-vacuity and sharpness sanity checks (`X^2 + 1`, `X^2 - 1`, `2*X`, `[1, 0]`,
-- `[2]`, and `-X^2 - 1`).
example :
    ([1, 0, 1] : List ℤ) ∈ nonconstIrreducibleIntPolyCoeffs ∧
      ([1, 0, 1] : List ℤ) ∈ primitiveMinpolyCoeffListSet ∧
      ([-1, 0, 1] : List ℤ) ∉ nonconstIrreducibleIntPolyCoeffs ∧
      ([0, 2] : List ℤ) ∉ nonconstIrreducibleIntPolyCoeffs ∧
      ([1, 0] : List ℤ) ∉ nonconstIrreducibleIntPolyCoeffs ∧
      ([2] : List ℤ) ∉ nonconstIrreducibleIntPolyCoeffs ∧
      ([-1, 0, -1] : List ℤ) ∉ primitiveMinpolyCoeffListSet := by
  have hmem101 : ([1, 0, 1] : List ℤ) ∈ nonconstIrreducibleIntPolyCoeffs :=
    mem_101_nonconstIrreducibleIntPolyCoeffs
  have hprim101 : ([1, 0, 1] : List ℤ) ∈ primitiveMinpolyCoeffListSet :=
    (mem_primitiveMinpolyCoeffListSet_iff _).mpr ⟨hmem101, by decide⟩
  have hnot_sub1 : ([-1, 0, 1] : List ℤ) ∉ nonconstIrreducibleIntPolyCoeffs := by
    intro hmem
    have hirr := irreducible_ofCoeffList_of_mem_nonconstIrreducibleIntPolyCoeffs hmem
    have hfac : ofCoeffList ([-1, 0, 1] : List ℤ) = (X - 1) * (X + 1) := by
      simp [ofCoeffList_cons, ofCoeffList_nil]; ring
    rw [hfac] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · have h1 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [← C_1, Polynomial.natDegree_X_sub_C] at h1
      omega
    · have h1 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [← C_1, Polynomial.natDegree_X_add_C] at h1
      omega
  have hnot_2X : ([0, 2] : List ℤ) ∉ nonconstIrreducibleIntPolyCoeffs := by
    apply not_mem_nonconstIrreducibleIntPolyCoeffs_of_not_isPrimitive
    intro hprim
    have hof2X : ofCoeffList ([0, 2] : List ℤ) = C 2 * X := by
      simp [ofCoeffList_cons, ofCoeffList_nil]; ring
    have hc : IsUnit (2 : ℤ) :=
      (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim) 2 ⟨X, hof2X⟩
    rcases Int.isUnit_iff.mp hc with h | h <;> omega
  have hnot_trail : ([1, 0] : List ℤ) ∉ nonconstIrreducibleIntPolyCoeffs :=
    not_mem_nonconstIrreducibleIntPolyCoeffs_of_getLastD_eq_zero (by decide)
  have hnot_deg0 : ([2] : List ℤ) ∉ nonconstIrreducibleIntPolyCoeffs :=
    singleton_not_mem_nonconstIrreducibleIntPolyCoeffs 2
  have hnot_negLC : ([-1, 0, -1] : List ℤ) ∉ primitiveMinpolyCoeffListSet :=
    not_mem_primitiveMinpolyCoeffListSet_of_getLastD_nonpos (by decide)
  exact ⟨hmem101, hprim101, hnot_sub1, hnot_2X, hnot_trail, hnot_deg0, hnot_negLC⟩

end PaperLib.Computability
