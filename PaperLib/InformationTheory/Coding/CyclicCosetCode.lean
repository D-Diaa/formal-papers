/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.CyclicDefiningSet
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.NumberTheory.Cyclotomic.Coset

import PaperLib.InformationTheory.LocallyRepairableCode.CyclicBCH
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Cyclotomic-Coset Cyclic Codes, BCH Codes, and Cyclic Reed–Solomon Codes

Construction and dimension/minimum-distance theory for cyclic linear codes specified by
cyclotomic-coset defining sets over arbitrary and finite fields, specializing to
Bose–Chaudhuri–Hocquenghem (BCH) codes (with the BCH minimum-distance bound) and cyclic
Reed–Solomon codes (with MDS optimality and Euclidean-duality results), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CyclicCode.genPolyOfIndices`, `PaperLib.CyclicCode.cyclicCodeOfIndices`:
  minimal-polynomial LCM generator polynomial and index-generated cyclic code over `F`.
* `PaperLib.CyclicCode.bchGenPoly`, `PaperLib.CyclicCode.bchCode`: BCH generator polynomial and BCH
  code of length `n`, starting exponent `b : ZMod n`, and designed distance `δ`.
* `PaperLib.CyclicCode.cyclicRSGenPoly`, `PaperLib.CyclicCode.cyclicRSCode`: cyclic Reed–Solomon
  generator polynomial and code `RS_k(n, b)` over `F`.

## Main results

* `PaperLib.CyclicCode.genPolyOfIndices_dvd_X_pow_sub_one`,
  `PaperLib.CyclicCode.polyRootSet_genPolyOfIndices`,
  `PaperLib.CyclicCode.polyRootSet_minpoly_eq_cyclotomicCoset`,
  `PaperLib.CyclicCode.definingSet_cyclicCodeOfIndices`,
  `PaperLib.CyclicCode.finrank_cyclicCodeOfIndices`,
  `PaperLib.CyclicCode.definingSet_cyclicCodeOfIndices_of_closed`: root-set and cyclotomic-coset
  defining-set characterizations and dimension formulas for `cyclicCodeOfIndices`.
* `PaperLib.CyclicCode.bchGenPoly_dvd_X_pow_sub_one`,
  `PaperLib.CyclicCode.add_natCast_mem_definingSet_bchCode`,
  `PaperLib.CyclicCode.definingSet_bchCode`,
  `PaperLib.CyclicCode.le_hammingMinDist_of_consecutive_roots_definingSet`,
  `PaperLib.CyclicCode.le_hammingMinDist_bchCode`: BCH defining sets and consecutive-root minimum
  Hamming distance lower bounds.
* `PaperLib.CyclicCode.cyclicRSGenPoly_dvd_X_pow_sub_one`,
  `PaperLib.CyclicCode.definingSet_cyclicRSCode`,
  `PaperLib.CyclicCode.card_definingSet_cyclicRSCode`,
  `PaperLib.CyclicCode.finrank_cyclicRSCode`, `PaperLib.CyclicCode.cyclicRSCode_ne_bot`,
  `PaperLib.CyclicCode.hammingMinDist_cyclicRSCode`, `PaperLib.CyclicCode.isMDS_cyclicRSCode`,
  `PaperLib.CyclicCode.definingSet_euclideanDual_cyclicRSCode`,
  `PaperLib.CyclicCode.euclideanDual_cyclicRSCode`: exact dimension, minimum distance, MDS
  property, and Euclidean duality for cyclic Reed–Solomon codes.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, Vol. 16, North-Holland, 1977, ISBN 0-444-85193-3,
  `doi:10.1016/s0924-6509(08)x7030-8`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, ISBN 978-0-521-78280-7.
* A. Hocquenghem, "Codes correcteurs d'erreurs", *Chiffres* **2** (1959), 147–156,
  `Zbl 0090.34608`.
* R. C. Bose and D. K. Ray-Chaudhuri, "On a class of error correcting binary group codes",
  *Information and Control* **3** (1960), 68–79, `doi:10.1016/s0019-9958(60)90287-4`; and
  "Further results on error correcting binary group codes", *Information and Control* **3** (1960),
  no. 3, 279–290, `doi:10.1016/s0019-9958(60)90870-6`.
* I. S. Reed and G. Solomon, "Polynomial codes over certain finite fields", *J. Soc. Indust. Appl.
  Math.* **8** (1960), no. 2, 300–304, `doi:10.1137/0108018`.
-/

public section

noncomputable section

open Finset Polynomial
open _root_.CyclicCode

namespace PaperLib.CyclicCode

section CyclotomicCosetsAndBCHDefs

private lemma minpoly_pow_val_dvd_X_pow_sub_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} {β : E} (hβ : IsPrimitiveRoot β n) (i : ZMod n) :
    minpoly F (β ^ i.val) ∣ (X ^ n - 1 : F[X]) := by
  apply minpoly.dvd F (β ^ i.val)
  have heval : (X ^ n - 1 : E[X]).eval (β ^ i.val) = 0 := by
    rw [eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm, pow_mul, hβ.pow_eq_one,
      one_pow, sub_self]
  simpa only [aeval_def, ← eval_map, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one] using heval

/-- The generator polynomial in `F[X]` defined as the LCM of `minpoly F (β ^ i.val)` over
`i ∈ S`. -/
def genPolyOfIndices (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {n : ℕ} (β : E) (S : Finset (ZMod n)) : F[X] :=
  let _ := Classical.decEq F
  S.lcm fun i ↦ minpoly F (β ^ i.val)

/-- Defining equation for `genPolyOfIndices`. -/
theorem genPolyOfIndices_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {n : ℕ} (β : E) (S : Finset (ZMod n)) :
    genPolyOfIndices F β S =
      let _ := Classical.decEq F
      S.lcm fun i ↦ minpoly F (β ^ i.val) := by rfl

@[simp]
theorem genPolyOfIndices_empty (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {n : ℕ} (β : E) :
    genPolyOfIndices F β (∅ : Finset (ZMod n)) = 1 := by
  simp [genPolyOfIndices_def]

/-- The cyclic code over `F` generated by `genPolyOfIndices F β S`. -/
def cyclicCodeOfIndices (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (n : ℕ) (β : E) (S : Finset (ZMod n)) : TauCeti.LinearCode F (Fin n) :=
  TauCeti.cyclicCodeOfGenPoly n (genPolyOfIndices F β S)

/-- Defining equation for `cyclicCodeOfIndices`. -/
theorem cyclicCodeOfIndices_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (n : ℕ) (β : E) (S : Finset (ZMod n)) :
    cyclicCodeOfIndices F n β S = TauCeti.cyclicCodeOfGenPoly n (genPolyOfIndices F β S) := by rfl

/-- Membership in `cyclicCodeOfIndices F n β S` via polynomial divisibility. -/
theorem mem_cyclicCodeOfIndices_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} {β : E} {S : Finset (ZMod n)} {v : Fin n → F} :
    v ∈ cyclicCodeOfIndices F n β S ↔ genPolyOfIndices F β S ∣ TauCeti.codewordToPoly v :=
  TauCeti.mem_cyclicCodeOfGenPoly

@[simp]
theorem cyclicCodeOfIndices_empty (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (n : ℕ) (β : E) :
    cyclicCodeOfIndices F n β (∅ : Finset (ZMod n)) = ⊤ := by
  simp [cyclicCodeOfIndices_def, TauCeti.cyclicCodeOfGenPoly_one]

/-- Generator polynomial of a **BCH code** of length `n` over `F` with starting exponent `b` and
designed distance `δ`. -/
def bchGenPoly (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {n : ℕ} (β : E) (b : ZMod n) (δ : ℕ) : F[X] :=
  genPolyOfIndices F β ((Finset.range (δ - 1)).image (fun j : ℕ ↦ b + (j : ZMod n)))

/-- Defining equation for `bchGenPoly`. -/
theorem bchGenPoly_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {n : ℕ} (β : E) (b : ZMod n) (δ : ℕ) :
    bchGenPoly F β b δ =
      genPolyOfIndices F β ((Finset.range (δ - 1)).image (fun j : ℕ ↦ b + (j : ZMod n))) := by
  rfl

@[simp]
theorem bchGenPoly_zero (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {n : ℕ} (β : E) (b : ZMod n) :
    bchGenPoly F β b 0 = 1 := by
  simp [bchGenPoly_def]

@[simp]
theorem bchGenPoly_one (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {n : ℕ} (β : E) (b : ZMod n) :
    bchGenPoly F β b 1 = 1 := by
  simp [bchGenPoly_def]

/-- A **BCH code** of length `n` over `F` with root `β : E`, starting exponent `b : ZMod n`, and
designed distance `δ`. -/
def bchCode (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (n : ℕ) (β : E) (b : ZMod n) (δ : ℕ) : TauCeti.LinearCode F (Fin n) :=
  TauCeti.cyclicCodeOfGenPoly n (bchGenPoly F β b δ)

/-- Defining equation for `bchCode`. -/
theorem bchCode_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (n : ℕ) (β : E) (b : ZMod n) (δ : ℕ) :
    bchCode F n β b δ = TauCeti.cyclicCodeOfGenPoly n (bchGenPoly F β b δ) := by rfl

/-- Membership in `bchCode F n β b δ` via polynomial divisibility. -/
theorem mem_bchCode_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} {β : E} {b : ZMod n} {δ : ℕ} {v : Fin n → F} :
    v ∈ bchCode F n β b δ ↔ bchGenPoly F β b δ ∣ TauCeti.codewordToPoly v :=
  TauCeti.mem_cyclicCodeOfGenPoly

@[simp]
theorem bchCode_zero (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (n : ℕ) (β : E) (b : ZMod n) :
    bchCode F n β b 0 = ⊤ := by
  simp [bchCode_def, TauCeti.cyclicCodeOfGenPoly_one]

@[simp]
theorem bchCode_one (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (n : ℕ) (β : E) (b : ZMod n) :
    bchCode F n β b 1 = ⊤ := by
  simp [bchCode_def, TauCeti.cyclicCodeOfGenPoly_one]

end CyclotomicCosetsAndBCHDefs

section CyclotomicCosetsAndBCH

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}

/-- `genPolyOfIndices F β S` divides `X ^ n - 1` when `hβ : IsPrimitiveRoot β n`. -/
theorem genPolyOfIndices_dvd_X_pow_sub_one {β : E} (hβ : IsPrimitiveRoot β n)
    (S : Finset (ZMod n)) :
    genPolyOfIndices F β S ∣ (X ^ n - 1 : F[X]) := by
  classical
  change (S.lcm fun i ↦ minpoly F (β ^ i.val)) ∣ (X ^ n - 1 : F[X])
  exact Finset.lcm_dvd fun i _ ↦ minpoly_pow_val_dvd_X_pow_sub_one hβ i

/-- Every `cyclicCodeOfIndices F n β S` is a cyclic linear code when `hβ : IsPrimitiveRoot β n`. -/
theorem isCyclicCode_cyclicCodeOfIndices [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    (S : Finset (ZMod n)) :
    TauCeti.IsCyclicCode (cyclicCodeOfIndices F n β S) := by
  rw [cyclicCodeOfIndices_def]
  exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly (genPolyOfIndices_dvd_X_pow_sub_one hβ S)

/-- The root set `polyRootSet β n (genPolyOfIndices F β S)` is the biUnion of
`polyRootSet β n (minpoly F (β ^ i.val))` over `i ∈ S`. -/
theorem polyRootSet_genPolyOfIndices [NeZero n] (β : E) (S : Finset (ZMod n)) :
    polyRootSet β n (genPolyOfIndices F β S) =
      S.biUnion fun i ↦ polyRootSet β n (minpoly F (β ^ i.val)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [genPolyOfIndices_empty, Finset.biUnion_empty]
    ext j
    simp [mem_polyRootSet]
  | insert a s _ ih =>
    change polyRootSet β n ((insert a s).lcm fun i ↦ minpoly F (β ^ i.val)) = _
    rw [Finset.lcm_insert, polyRootSet_lcm, Finset.biUnion_insert]
    congr 1

/-- Over a finite field `F` with primitive `n`-th root of unity `β : E`, the roots of
`minpoly F (β ^ i.val)` among `{β ^ j.val | j : ZMod n}` are precisely the cyclotomic coset
`ZMod.cyclotomicCoset n (Fintype.card F) i`. -/
theorem polyRootSet_minpoly_eq_cyclotomicCoset [Fintype F] [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) (i : ZMod n) :
    polyRootSet β n (minpoly F (β ^ i.val)) = ZMod.cyclotomicCoset n (Fintype.card F) i := by
  have hint : IsIntegral F β :=
    ⟨X ^ n - 1, by simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n),
      by simp [hβ.pow_eq_one]⟩
  let K := IntermediateField.adjoin F ({β} : Set E)
  have : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional hint
  let β₀ : K := ⟨β, IntermediateField.subset_adjoin F {β} (Set.mem_singleton β)⟩
  have hβ₀ : IsPrimitiveRoot β₀ n :=
    IsPrimitiveRoot.of_map_of_injective (f := K.val) (show IsPrimitiveRoot (K.val β₀) n from hβ)
      Subtype.val_injective
  have hmin : minpoly F (β ^ i.val) = minpoly F (β₀ ^ i.val) :=
    minpoly.algHom_eq K.val Subtype.val_injective (β₀ ^ i.val)
  have hmap := ZMod.map_minpoly_pow_val_eq_prod_cyclotomicCoset F hβ₀ i
  ext j
  rw [mem_polyRootSet, hmin, show β ^ j.val = K.val (β₀ ^ j.val) from rfl,
    Polynomial.aeval_algHom_apply K.val (β₀ ^ j.val), map_eq_zero_iff K.val Subtype.val_injective,
    aeval_def, ← Polynomial.eval_map, hmap, eval_prod]
  simp only [eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨k, hk, heq⟩ ↦ ?_, fun hj ↦ ⟨j, hj, sub_self _⟩⟩
  exact (ZMod.pow_val_injective hβ₀ (sub_eq_zero.mp heq)).symm ▸ hk

/-- Over a finite field `F` with primitive `n`-th root of unity `β : E`, the defining set of
`cyclicCodeOfIndices F n β S` is `S.biUnion (ZMod.cyclotomicCoset n (Fintype.card F))`. -/
theorem definingSet_cyclicCodeOfIndices [Fintype F] [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    (S : Finset (ZMod n)) :
    definingSet β (cyclicCodeOfIndices F n β S) =
      S.biUnion (ZMod.cyclotomicCoset n (Fintype.card F)) := by
  rw [cyclicCodeOfIndices_def,
    definingSet_cyclicCodeOfGenPoly hβ (genPolyOfIndices_dvd_X_pow_sub_one hβ S),
    polyRootSet_genPolyOfIndices]
  exact Finset.biUnion_congr rfl fun i _ ↦ polyRootSet_minpoly_eq_cyclotomicCoset hβ i

/-- Over a finite field `F` with primitive `n`-th root of unity `β : E`, the dimension of
`cyclicCodeOfIndices F n β S` is
`n - (S.biUnion (ZMod.cyclotomicCoset n (Fintype.card F))).card`. -/
theorem finrank_cyclicCodeOfIndices [Fintype F] [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    (S : Finset (ZMod n)) :
    Module.finrank F (cyclicCodeOfIndices F n β S) =
      n - (S.biUnion (ZMod.cyclotomicCoset n (Fintype.card F))).card := by
  rw [cyclicCodeOfIndices_def,
    finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet hβ
      (genPolyOfIndices_dvd_X_pow_sub_one hβ S),
    ← cyclicCodeOfIndices_def, definingSet_cyclicCodeOfIndices hβ S]

/-- Over a finite field `F` with primitive `n`-th root of unity `β : E`, any subset
`Z : Finset (ZMod n)` closed under multiplication by `(Fintype.card F : ZMod n)` is the defining
set of `cyclicCodeOfIndices F n β Z`, which has dimension `n - Z.card`. -/
theorem definingSet_cyclicCodeOfIndices_of_closed [Fintype F] [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) {Z : Finset (ZMod n)}
    (hZ : ∀ i ∈ Z, (Fintype.card F : ZMod n) * i ∈ Z) :
    definingSet β (cyclicCodeOfIndices F n β Z) = Z ∧
      Module.finrank F (cyclicCodeOfIndices F n β Z) = n - Z.card := by
  have hstep : ∀ i ∈ Z, ∀ m : ℕ, i * (Fintype.card F : ZMod n) ^ m ∈ Z := by
    intro i hi m
    induction m with
    | zero => simpa using hi
    | succ m ihm =>
      rw [pow_succ, ← mul_assoc, mul_comm _ (Fintype.card F : ZMod n)]
      exact hZ _ ihm
  have hbi : Z.biUnion (ZMod.cyclotomicCoset n (Fintype.card F)) = Z := by
    ext j
    rw [Finset.mem_biUnion]
    refine ⟨fun ⟨i, hi, hj⟩ ↦ ?_, fun hj ↦ ⟨j, hj, ZMod.self_mem_cyclotomicCoset n _ j⟩⟩
    obtain ⟨k, rfl⟩ := ZMod.mem_cyclotomicCoset.mp hj
    exact hstep i hi k
  have hdef : definingSet β (cyclicCodeOfIndices F n β Z) = Z := by
    rw [definingSet_cyclicCodeOfIndices hβ Z, hbi]
  refine ⟨hdef, ?_⟩
  rw [cyclicCodeOfIndices_def,
    finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet hβ
      (genPolyOfIndices_dvd_X_pow_sub_one hβ Z),
    ← cyclicCodeOfIndices_def, hdef]

/-- `bchGenPoly F β b δ` divides `X ^ n - 1` when `hβ : IsPrimitiveRoot β n`. -/
theorem bchGenPoly_dvd_X_pow_sub_one {β : E} (hβ : IsPrimitiveRoot β n) (b : ZMod n) (δ : ℕ) :
    bchGenPoly F β b δ ∣ (X ^ n - 1 : F[X]) :=
  genPolyOfIndices_dvd_X_pow_sub_one hβ _

/-- Every `bchCode F n β b δ` is a cyclic linear code when `hβ : IsPrimitiveRoot β n`. -/
theorem isCyclicCode_bchCode [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (b : ZMod n)
    (δ : ℕ) :
    TauCeti.IsCyclicCode (bchCode F n β b δ) := by
  rw [bchCode_def, bchGenPoly_def, ← cyclicCodeOfIndices_def]
  exact isCyclicCode_cyclicCodeOfIndices hβ _

/-- Every consecutive exponent `b + (j : ZMod n)` for `j < δ - 1` belongs to the defining set of
`bchCode F n β b δ`. -/
theorem add_natCast_mem_definingSet_bchCode [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    (b : ZMod n) (δ : ℕ) {j : ℕ} (hj : j < δ - 1) :
    b + (j : ZMod n) ∈ definingSet β (bchCode F n β b δ) := by
  rw [bchCode_def, definingSet_cyclicCodeOfGenPoly hβ (bchGenPoly_dvd_X_pow_sub_one hβ b δ),
    bchGenPoly_def, polyRootSet_genPolyOfIndices, Finset.mem_biUnion]
  refine ⟨b + (j : ZMod n), Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj), ?_⟩
  rw [mem_polyRootSet, minpoly.aeval]

/-- Over a finite field `F` with primitive `n`-th root of unity `β : E`, the defining set of
`bchCode F n β b δ` is the union of the cyclotomic cosets of `b + (j : ZMod n)` for `j < δ - 1`.
-/
theorem definingSet_bchCode [Fintype F] [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) (b : ZMod n)
    (δ : ℕ) :
    definingSet β (bchCode F n β b δ) =
      ((Finset.range (δ - 1)).image (fun j : ℕ ↦ b + (j : ZMod n))).biUnion
        (ZMod.cyclotomicCoset n (Fintype.card F)) :=
  definingSet_cyclicCodeOfIndices hβ _

private lemma pow_natCast_val' {E' : Type*} [CommMonoid E'] {m : ℕ} {β : E'}
    (hβ : β ^ m = 1) (k : ℕ) : β ^ ((k : ZMod m).val) = β ^ k := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, hβ, one_pow, one_mul]

/-- **BCH bound via defining sets**: if `hβ : IsPrimitiveRoot β n`, `C ≠ ⊥` is a cyclic code, and
`definingSet β C` contains `b + (j : ZMod n)` for all `j < δ - 1`, then
`δ ≤ (C : Set (Fin n → F)).hammingMinDist`. -/
theorem le_hammingMinDist_of_consecutive_roots_definingSet [NeZero n] [DecidableEq F] {β : E}
    (hβ : IsPrimitiveRoot β n) {C : TauCeti.LinearCode F (Fin n)}
    (hC : TauCeti.IsCyclicCode C) (hne : C ≠ ⊥) (b : ZMod n) {δ : ℕ}
    (hdef : ∀ j < δ - 1, b + (j : ZMod n) ∈ definingSet β C) :
    δ ≤ (C : Set (Fin n → F)).hammingMinDist := by
  rcases Nat.eq_zero_or_pos δ with rfl | hδ
  · exact Nat.zero_le _
  · obtain ⟨g, _, hg, rfl⟩ := exists_genPoly_dvd_of_isCyclicCode hC
    refine TauCeti.bch_le_hammingMinDist_cyclicCodeOfGenPoly hne hβ (b.val : ℤ) hδ fun j hj ↦ ?_
    have hcast : ((b.val + j : ℕ) : ZMod n) = b + (j : ZMod n) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    have hpow : β ^ ((b.val : ℤ) + (j : ℤ)) = β ^ (b + (j : ZMod n)).val := by
      calc β ^ ((b.val : ℤ) + (j : ℤ))
          = β ^ (((b.val + j : ℕ) : ℤ)) := by push_cast; rfl
        _ = β ^ (b.val + j) := zpow_natCast β (b.val + j)
        _ = β ^ (((b.val + j : ℕ) : ZMod n).val) := (pow_natCast_val' hβ.pow_eq_one _).symm
        _ = β ^ (b + (j : ZMod n)).val := by rw [hcast]
    rw [hpow, ← mem_polyRootSet, ← definingSet_cyclicCodeOfGenPoly hβ hg]
    exact hdef j hj

/-- The minimum Hamming distance of a nonzero BCH code `bchCode F n β b δ` is at least its
designed distance `δ`. -/
theorem le_hammingMinDist_bchCode [NeZero n] [DecidableEq F] {β : E} (hβ : IsPrimitiveRoot β n)
    (b : ZMod n) {δ : ℕ} (hC : bchCode F n β b δ ≠ ⊥) :
    δ ≤ (bchCode F n β b δ : Set (Fin n → F)).hammingMinDist :=
  le_hammingMinDist_of_consecutive_roots_definingSet hβ (isCyclicCode_bchCode hβ b δ) hC b
    fun _ hj ↦ add_natCast_mem_definingSet_bchCode hβ b δ hj

end CyclotomicCosetsAndBCH

section CyclicReedSolomon

variable {F : Type*} [Field F] {n : ℕ}

/-- Generator polynomial of a **cyclic Reed–Solomon code** `RS_k(n, b)` over `F`:
`∏ j ∈ Finset.range (n - k), (X - C (α ^ ((b + (j : ZMod n)).val)))`. -/
def cyclicRSGenPoly (α : F) (n k : ℕ) (b : ZMod n) : F[X] :=
  ∏ j ∈ Finset.range (n - k), (X - C (α ^ ((b + (j : ZMod n)).val)))

/-- Defining equation for `cyclicRSGenPoly`. -/
theorem cyclicRSGenPoly_def (α : F) (n k : ℕ) (b : ZMod n) :
    cyclicRSGenPoly α n k b =
      ∏ j ∈ Finset.range (n - k), (X - C (α ^ ((b + (j : ZMod n)).val))) := by rfl

@[simp]
theorem cyclicRSGenPoly_self (α : F) (n : ℕ) (b : ZMod n) :
    cyclicRSGenPoly α n n b = 1 := by
  simp [cyclicRSGenPoly_def]

/-- The **cyclic Reed–Solomon code** of length `n` and dimension `k` over `F`, generated by
`cyclicRSGenPoly α n k b`. -/
def cyclicRSCode (n : ℕ) (α : F) (k : ℕ) (b : ZMod n) :
    TauCeti.LinearCode F (Fin n) :=
  TauCeti.cyclicCodeOfGenPoly n (cyclicRSGenPoly α n k b)

/-- Defining equation for `cyclicRSCode`. -/
theorem cyclicRSCode_def (n : ℕ) (α : F) (k : ℕ) (b : ZMod n) :
    cyclicRSCode n α k b = TauCeti.cyclicCodeOfGenPoly n (cyclicRSGenPoly α n k b) := by rfl

/-- Membership in `cyclicRSCode n α k b` via polynomial divisibility. -/
theorem mem_cyclicRSCode_iff (n : ℕ) (α : F) (k : ℕ) (b : ZMod n) {v : Fin n → F} :
    v ∈ cyclicRSCode n α k b ↔ cyclicRSGenPoly α n k b ∣ TauCeti.codewordToPoly v :=
  TauCeti.mem_cyclicCodeOfGenPoly

@[simp]
theorem cyclicRSCode_self (n : ℕ) (α : F) (b : ZMod n) :
    cyclicRSCode n α n b = ⊤ := by
  simp [cyclicRSCode_def, TauCeti.cyclicCodeOfGenPoly_one]

private lemma injOn_add_natCast_range (b : ZMod n) {m : ℕ} (hm : m ≤ n) :
    Set.InjOn (fun j : ℕ ↦ b + (j : ZMod n)) (Finset.range m : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ h
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  have hval := congrArg ZMod.val (add_left_cancel h)
  rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le hj₁ hm),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le hj₂ hm)] at hval

private lemma cyclicRSGenPoly_eq_prod_image (α : F) (k : ℕ) (b : ZMod n) :
    cyclicRSGenPoly α n k b =
      ∏ i ∈ (Finset.range (n - k)).image (fun j : ℕ ↦ b + (j : ZMod n)),
        (X - C (α ^ i.val)) := by
  rw [cyclicRSGenPoly_def, Finset.prod_image (injOn_add_natCast_range b (Nat.sub_le n k))]

/-- When `hα : IsPrimitiveRoot α n`, `cyclicRSGenPoly α n k b` divides `X ^ n - 1`. -/
theorem cyclicRSGenPoly_dvd_X_pow_sub_one [NeZero n] {α : F} (hα : IsPrimitiveRoot α n)
    (k : ℕ) (b : ZMod n) :
    cyclicRSGenPoly α n k b ∣ (X ^ n - 1 : F[X]) := by
  classical
  rw [cyclicRSGenPoly_eq_prod_image α k b, X_pow_sub_one_eq_prod_roots hα]
  exact Finset.prod_dvd_prod_of_subset _ Finset.univ
    (fun i : ZMod n ↦ (X - C (α ^ i.val) : F[X])) (Finset.subset_univ _)

/-- Every `cyclicRSCode n α k b` is a cyclic linear code when `hα : IsPrimitiveRoot α n`. -/
theorem isCyclicCode_cyclicRSCode [NeZero n] {α : F} (hα : IsPrimitiveRoot α n)
    (k : ℕ) (b : ZMod n) :
    TauCeti.IsCyclicCode (cyclicRSCode n α k b) := by
  rw [cyclicRSCode_def]
  exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly (cyclicRSGenPoly_dvd_X_pow_sub_one hα k b)

private lemma polyRootSet_prod_X_sub_C [NeZero n] {α : F} (hα : IsPrimitiveRoot α n)
    (S : Finset (ZMod n)) :
    polyRootSet α n (∏ i ∈ S, (X - C (α ^ i.val) : F[X])) = S := by
  ext j
  rw [mem_polyRootSet, aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, eval_prod]
  simp only [eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨i, hi, heq⟩ ↦ (ZMod.pow_val_injective hα (sub_eq_zero.mp heq)).symm ▸ hi,
    fun hj ↦ ⟨j, hj, sub_self _⟩⟩

/-- The defining set of `cyclicRSCode n α k b` is
`(Finset.range (n - k)).image (fun j ↦ b + (j : ZMod n))`. -/
theorem definingSet_cyclicRSCode [NeZero n] {α : F} (hα : IsPrimitiveRoot α n)
    (k : ℕ) (b : ZMod n) :
    definingSet α (cyclicRSCode n α k b) =
      (Finset.range (n - k)).image (fun j : ℕ ↦ b + (j : ZMod n)) := by
  rw [cyclicRSCode_def,
    definingSet_cyclicCodeOfGenPoly hα (cyclicRSGenPoly_dvd_X_pow_sub_one hα k b),
    cyclicRSGenPoly_eq_prod_image α k b, polyRootSet_prod_X_sub_C hα]

/-- The defining set of `cyclicRSCode n α k b` has cardinality `n - k`. -/
theorem card_definingSet_cyclicRSCode [NeZero n] {α : F} (hα : IsPrimitiveRoot α n)
    (k : ℕ) (b : ZMod n) :
    (definingSet α (cyclicRSCode n α k b)).card = n - k := by
  rw [definingSet_cyclicRSCode hα k b,
    Finset.card_image_of_injOn (injOn_add_natCast_range b (Nat.sub_le n k)),
    Finset.card_range]

/-- The dimension (`Module.finrank`) of `cyclicRSCode n α k b` (`k ≤ n`) is `k`. -/
theorem finrank_cyclicRSCode [NeZero n] {α : F} (hα : IsPrimitiveRoot α n)
    {k : ℕ} (hk : k ≤ n) (b : ZMod n) :
    Module.finrank F (cyclicRSCode n α k b) = k := by
  rw [cyclicRSCode_def,
    finrank_cyclicCodeOfGenPoly_eq_sub_card_definingSet hα
      (cyclicRSGenPoly_dvd_X_pow_sub_one hα k b),
    ← cyclicRSCode_def, card_definingSet_cyclicRSCode hα k b]
  omega

/-- For `hα : IsPrimitiveRoot α n`, the dimension-`0` cyclic Reed–Solomon code
`cyclicRSCode n α 0 b` is the zero code `⊥`. -/
theorem cyclicRSCode_zero [NeZero n] {α : F} (hα : IsPrimitiveRoot α n) (b : ZMod n) :
    cyclicRSCode n α 0 b = ⊥ :=
  Submodule.finrank_eq_zero.mp (finrank_cyclicRSCode hα (Nat.zero_le n) b)

/-- For `1 ≤ k` and `k ≤ n`, `cyclicRSCode n α k b` is nonzero (`≠ ⊥`). -/
theorem cyclicRSCode_ne_bot [NeZero n] {α : F} (hα : IsPrimitiveRoot α n)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (b : ZMod n) :
    cyclicRSCode n α k b ≠ ⊥ := by
  intro hbot
  have hdim := finrank_cyclicRSCode hα hk b
  rw [hbot, finrank_bot] at hdim
  omega

/-- For `1 ≤ k ≤ n`, `cyclicRSCode n α k b` has minimum Hamming distance `n - k + 1`. -/
theorem hammingMinDist_cyclicRSCode [NeZero n] [DecidableEq F] {α : F} (hα : IsPrimitiveRoot α n)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (b : ZMod n) :
    (cyclicRSCode n α k b : Set (Fin n → F)).hammingMinDist = n - k + 1 := by
  have hne : cyclicRSCode n α k b ≠ ⊥ := cyclicRSCode_ne_bot hα hk1 hk b
  have hupper := TauCeti.finrank_add_hammingMinDist_le_card_add_one hne
  rw [finrank_cyclicRSCode hα hk b, Fintype.card_fin] at hupper
  have hlower : n - k + 1 ≤ (cyclicRSCode n α k b : Set (Fin n → F)).hammingMinDist := by
    refine le_hammingMinDist_of_consecutive_roots_definingSet hα
      (isCyclicCode_cyclicRSCode hα k b) hne b fun j hj ↦ ?_
    rw [definingSet_cyclicRSCode hα k b]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  omega

/-- For `1 ≤ k ≤ n`, `cyclicRSCode n α k b` is Maximum Distance Separable (`TauCeti.IsMDS`). -/
theorem isMDS_cyclicRSCode [NeZero n] [DecidableEq F] {α : F} (hα : IsPrimitiveRoot α n)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (b : ZMod n) :
    TauCeti.IsMDS (cyclicRSCode n α k b) := by
  rw [TauCeti.isMDS_def]
  refine ⟨cyclicRSCode_ne_bot hα hk1 hk b, ?_⟩
  rw [finrank_cyclicRSCode hα hk b, hammingMinDist_cyclicRSCode hα hk1 hk b, Fintype.card_fin]
  omega

/-- For `hα : IsPrimitiveRoot α n` and `k ≤ n`, the defining set of the Euclidean dual of
`cyclicRSCode n α k b` is `(Finset.range k).image (fun j ↦ (1 - b) + (j : ZMod n))`. -/
theorem definingSet_euclideanDual_cyclicRSCode [NeZero n] {α : F} (hα : IsPrimitiveRoot α n)
    {k : ℕ} (hk : k ≤ n) (b : ZMod n) :
    definingSet α (Submodule.euclideanDual (cyclicRSCode n α k b)) =
      (Finset.range k).image (fun j : ℕ ↦ (1 - b) + (j : ZMod n)) := by
  classical
  rw [cyclicRSCode_def,
    definingSet_euclideanDual_cyclicCodeOfGenPoly hα (cyclicRSGenPoly_dvd_X_pow_sub_one hα k b),
    ← cyclicRSCode_def, definingSet_cyclicRSCode hα k b]
  set A := ((Finset.range (n - k)).image (fun j : ℕ ↦ b + (j : ZMod n))).image (-·)
  set B := (Finset.range k).image (fun j : ℕ ↦ (1 - b) + (j : ZMod n))
  have hA_card : A.card = n - k := by
    rw [Finset.card_image_of_injective _ neg_injective,
      Finset.card_image_of_injOn (injOn_add_natCast_range b (Nat.sub_le n k)),
      Finset.card_range]
  have hB_card : B.card = k := by
    rw [Finset.card_image_of_injOn (injOn_add_natCast_range (1 - b) hk), Finset.card_range]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hyA
    obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hxB
    rw [Finset.mem_range] at hi hj
    have hsum0 : ((i + j + 1 : ℕ) : ZMod n) = 0 := by
      push_cast; linear_combination hjeq
    have hval0 : ((i + j + 1 : ℕ) : ZMod n).val = 0 := by rw [hsum0, ZMod.val_zero]
    rw [ZMod.val_natCast_of_lt (by omega)] at hval0
    omega
  have hB_sub : B ⊆ Finset.univ \ A :=
    Finset.subset_sdiff.mpr ⟨Finset.subset_univ B, hdisj.symm⟩
  have hcard_sdiff : (Finset.univ \ A).card = k := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [Finset.card_univ, ZMod.card n, hA_card] at hsum
    omega
  exact (Finset.eq_of_subset_of_card_le hB_sub (hcard_sdiff.trans hB_card.symm).le).symm

/-- For `hα : IsPrimitiveRoot α n` and `k ≤ n`, the Euclidean dual of `cyclicRSCode n α k b` is
`cyclicRSCode n α (n - k) (1 - b)`. -/
theorem euclideanDual_cyclicRSCode [NeZero n] {α : F} (hα : IsPrimitiveRoot α n)
    {k : ℕ} (hk : k ≤ n) (b : ZMod n) :
    Submodule.euclideanDual (cyclicRSCode n α k b) =
      cyclicRSCode n α (n - k) (1 - b) := by
  have hg_dvd : cyclicRSGenPoly α n k b ∣ X ^ n - 1 :=
    cyclicRSGenPoly_dvd_X_pow_sub_one hα k b
  set f := (X ^ n - 1) / cyclicRSGenPoly α n k b
  have hfg : f * cyclicRSGenPoly α n k b = X ^ n - 1 := by
    rw [mul_comm]
    exact EuclideanDomain.mul_div_cancel' (TauCeti.ne_zero_of_dvd_X_pow_sub_one hg_dvd) hg_dvd
  have hfrev_dvd : f.reverse ∣ X ^ n - 1 := TauCeti.reverse_dvd_X_pow_sub_one hfg
  have hdual_eq : Submodule.euclideanDual (cyclicRSCode n α k b) =
      TauCeti.cyclicCodeOfGenPoly n f.reverse :=
    TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_dvd hg_dvd
  rw [hdual_eq, cyclicRSCode_def]
  apply (cyclicCodeOfGenPoly_eq_iff_definingSet_eq hα hfrev_dvd
    (cyclicRSGenPoly_dvd_X_pow_sub_one hα (n - k) (1 - b))).mpr
  rw [← hdual_eq, definingSet_euclideanDual_cyclicRSCode hα hk b,
    ← cyclicRSCode_def, definingSet_cyclicRSCode hα (n - k) (1 - b), Nat.sub_sub_self hk]

end CyclicReedSolomon

section ConcreteWitnesses

private lemma isPrimitiveRoot_two_zmod_five : IsPrimitiveRoot (2 : ZMod 5) 4 := by
  have h24 : (2 : ZMod 5) ^ 4 = 1 := by decide
  have h21 : (2 : ZMod 5) ^ 1 ≠ 1 := by decide
  have h22 : (2 : ZMod 5) ^ 2 ≠ 1 := by decide
  have h23 : (2 : ZMod 5) ^ 3 ≠ 1 := by decide
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨h24, fun l hl ↦ ?_⟩
  have hmod : (2 : ZMod 5) ^ (l % 4) = 1 := by
    conv_lhs at hl => rw [← Nat.div_add_mod l 4]
    rw [pow_add, pow_mul, h24, one_pow, one_mul] at hl
    exact hl
  have hlt : l % 4 < 4 := Nat.mod_lt l (by decide)
  have h0 : l % 4 = 0 := by
    interval_cases l % 4
    · rfl
    · exact absurd hmod h21
    · exact absurd hmod h22
    · exact absurd hmod h23
  exact Nat.dvd_of_mod_eq_zero h0

private theorem cyclicRSCode_zmod_five_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    TauCeti.IsMDS (cyclicRSCode 4 (2 : ZMod 5) 2 1) ∧
    Module.finrank (ZMod 5) (cyclicRSCode 4 (2 : ZMod 5) 2 1) = 2 ∧
    (cyclicRSCode 4 (2 : ZMod 5) 2 1 : Set (Fin 4 → ZMod 5)).hammingMinDist = 3 ∧
    definingSet (2 : ZMod 5) (cyclicRSCode 4 (2 : ZMod 5) 2 1) = {1, 2} ∧
    definingSet (2 : ZMod 5) (Submodule.euclideanDual (cyclicRSCode 4 (2 : ZMod 5) 2 1)) =
      {0, 1} ∧
    Submodule.euclideanDual (cyclicRSCode 4 (2 : ZMod 5) 2 1) =
      cyclicRSCode 4 (2 : ZMod 5) 2 0 ∧
    ¬ (cyclicRSCode 4 (2 : ZMod 5) 2 1).IsLCD ∧
    (cyclicRSCode 4 (2 : ZMod 5) 1 1).IsLCD := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hα := isPrimitiveRoot_two_zmod_five
  have hdef₂ : definingSet (2 : ZMod 5) (cyclicRSCode 4 (2 : ZMod 5) 2 1) = {1, 2} := by
    rw [definingSet_cyclicRSCode hα 2 1]; decide
  have hdual₂ : definingSet (2 : ZMod 5)
      (Submodule.euclideanDual (cyclicRSCode 4 (2 : ZMod 5) 2 1)) = {0, 1} := by
    rw [definingSet_euclideanDual_cyclicRSCode hα (k := 2) (by decide) 1]; decide
  refine ⟨isMDS_cyclicRSCode hα (k := 2) (by decide) (by decide) 1,
    finrank_cyclicRSCode hα (k := 2) (by decide) 1,
    hammingMinDist_cyclicRSCode hα (k := 2) (by decide) (by decide) 1,
    hdef₂, hdual₂, ?_, ?_, ?_⟩
  · simpa using euclideanDual_cyclicRSCode hα (k := 2) (by decide) 1
  · rw [isEuclideanLCD_iff_disjoint_definingSet hα (isCyclicCode_cyclicRSCode hα 2 1),
      hdef₂, hdual₂]; decide
  · rw [isEuclideanLCD_iff_disjoint_definingSet hα (isCyclicCode_cyclicRSCode hα 1 1),
      definingSet_cyclicRSCode hα 1 1,
      definingSet_euclideanDual_cyclicRSCode hα (k := 1) (by decide) 1]; decide

private theorem binary_cyclicCode_zmod_two_witness :
    ∃ β : GaloisField 2 2, IsPrimitiveRoot β 3 ∧
      definingSet β (TauCeti.cyclicCodeOfGenPoly 3 (X - 1 : (ZMod 2)[X])) = {0} ∧
      definingSet β (Submodule.euclideanDual
        (TauCeti.cyclicCodeOfGenPoly 3 (X - 1 : (ZMod 2)[X]))) = {1, 2} ∧
      (TauCeti.cyclicCodeOfGenPoly 3 (X - 1 : (ZMod 2)[X])).IsLCD := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd3 : 3 ∣ Nat.card (GaloisField 2 2) - 1 := by
    rw [GaloisField.card 2 2 (by decide)]; decide
  obtain ⟨β, hβ⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one hdvd3
  have hβ' : IsPrimitiveRoot β 3 := by simpa using hβ
  have hg : (X - 1 : (ZMod 2)[X]) ∣ X ^ 3 - 1 := ⟨X ^ 2 + X + 1, by ring⟩
  have hdef : definingSet β (TauCeti.cyclicCodeOfGenPoly 3 (X - 1 : (ZMod 2)[X])) = {0} := by
    rw [definingSet_cyclicCodeOfGenPoly hβ' hg]
    ext i
    rw [mem_polyRootSet, map_sub, aeval_X, map_one, sub_eq_zero, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have h0 : β ^ (0 : ZMod 3).val = 1 := by simp
    exact ZMod.pow_val_injective hβ' (h.trans h0.symm)
  have hdual : definingSet β
      (Submodule.euclideanDual (TauCeti.cyclicCodeOfGenPoly 3 (X - 1 : (ZMod 2)[X]))) =
      {1, 2} := by
    rw [definingSet_euclideanDual_cyclicCodeOfGenPoly hβ' hg, hdef]; decide
  refine ⟨β, hβ', hdef, hdual, ?_⟩
  rw [isEuclideanLCD_iff_disjoint_definingSet hβ' (TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg),
    hdef, hdual]; decide

private theorem hermitianLCD_not_euclideanLCD_gf4_witness :
    ∃ (β : GaloisField 2 2), IsPrimitiveRoot β 3 ∧
      let C := TauCeti.cyclicCodeOfGenPoly 3 (X - C β)
      definingSet β C = {1} ∧
      definingSet β (hermitianDual 2 C) = {0, 2} ∧
      IsHermitianLCD 2 C ∧
      ¬ C.IsLCD := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  have hdvd3 : 3 ∣ Nat.card (GaloisField 2 2) - 1 := by
    rw [GaloisField.card 2 2 (by decide)]; decide
  obtain ⟨β, hβ⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one hdvd3
  have hβ' : IsPrimitiveRoot β 3 := by simpa using hβ
  have hg : (X - C β : (GaloisField 2 2)[X]) ∣ X ^ 3 - 1 := by
    rw [← Polynomial.C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp [hβ'.pow_eq_one]
  set C := TauCeti.cyclicCodeOfGenPoly 3 (X - C β)
  have hcyc : TauCeti.IsCyclicCode C := TauCeti.isCyclicCode_cyclicCodeOfGenPoly hg
  have hdef : definingSet β C = {1} := by
    rw [definingSet_cyclicCodeOfGenPoly hβ' hg]
    ext i
    rw [mem_polyRootSet, aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
      eval_sub, eval_X, eval_C, sub_eq_zero, Finset.mem_singleton]
    have h1 : β ^ (1 : ZMod 3).val = β := by rw [ZMod.val_one, pow_one]
    refine ⟨fun h ↦ ZMod.pow_val_injective hβ' (h.trans h1.symm), fun h ↦ h.symm ▸ h1⟩
  have hherm : definingSet β (hermitianDual 2 C) = {0, 2} := by
    rw [definingSet_hermitianDual_of_card_eq_sq hcard hβ' hcyc, hdef]; decide
  refine ⟨β, hβ', hdef, hherm, ?_, ?_⟩
  · rw [isHermitianLCD_iff_disjoint_definingSet_of_card_eq_sq hcard hβ' hcyc, hdef, hherm]; decide
  · rw [isEuclideanLCD_iff_disjoint_definingSet hβ' hcyc,
      definingSet_euclideanDual hβ' hcyc, hdef]; decide

end ConcreteWitnesses

end PaperLib.CyclicCode
