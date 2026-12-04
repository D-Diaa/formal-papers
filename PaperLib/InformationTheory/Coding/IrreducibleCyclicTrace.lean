module

public import PaperLib.InformationTheory.Coding.CyclicEvaluation
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Irreducible Cyclic Trace Codes

Algebraic theory of irreducible cyclic codes over finite fields defined via Delsarte's field-trace
evaluation map (`TauCeti.cyclicEvalMap` and `TauCeti.cyclicEvalCode`), proved under standard Lean
axioms:

1. **Trace codeword map and code**: `CodingTheory.irreducibleCyclicCodeword`,
   `CodingTheory.irreducibleCyclicCode`, defining equations, membership characterization,
   `CodingTheory.decidableMemIrreducibleCyclicCode`, and
   `CodingTheory.isCyclicCode_irreducibleCyclicCode`.
2. **Delsarte parity-check polynomial and recursive code characterizations**:
   `CodingTheory.euclideanDual_irreducibleCyclicCode` and
   `CodingTheory.irreducibleCyclicCode_eq_recursiveCode_reverse`.
3. **Minimal polynomial degree, dimension, and extension-degree divisibility**:
   `CodingTheory.natDegree_minpoly_irreducibleCyclicCode`,
   `CodingTheory.finrank_irreducibleCyclicCode`, and
   `CodingTheory.finrank_irreducibleCyclicCode_dvd_finrank`.
4. **Concrete `[Nontrivial]` witness**: `CodingTheory.exists_irreducibleCyclicCode_adjoinRoot` over
   `ZMod 2` and `AdjoinRoot (X ^ 2 + X + 1 : (ZMod 2)[X])`.

## Main declarations

* `CodingTheory.irreducibleCyclicCodeword`, `CodingTheory.irreducibleCyclicCodeword_def`,
  `CodingTheory.irreducibleCyclicCodeword_apply`, `CodingTheory.irreducibleCyclicCode`,
  `CodingTheory.irreducibleCyclicCode_def`, `CodingTheory.mem_irreducibleCyclicCode_iff`,
  `CodingTheory.irreducibleCyclicCodeword_mem_irreducibleCyclicCode`,
  `CodingTheory.decidableMemIrreducibleCyclicCode`,
  `CodingTheory.isCyclicCode_irreducibleCyclicCode`.
* `CodingTheory.euclideanDual_irreducibleCyclicCode`,
  `CodingTheory.irreducibleCyclicCode_eq_recursiveCode_reverse`,
  `CodingTheory.natDegree_minpoly_irreducibleCyclicCode`,
  `CodingTheory.finrank_irreducibleCyclicCode`,
  `CodingTheory.finrank_irreducibleCyclicCode_dvd_finrank`,
  `CodingTheory.exists_irreducibleCyclicCode_adjoinRoot`.
-/

public section

namespace CodingTheory

open Finset Polynomial

/-! ### Irreducible cyclic codeword map and linear code -/

section IrreducibleCyclicCode

variable {E : Type*} [CommRing E] [Fintype E]

/-- Given an `F`-algebra `E`, block length `n`, and element `γ : E`, the **irreducible cyclic
codeword map** `E →ₗ[F] (Fin n → F)` sends `β : E` to
`fun i : Fin n ↦ Algebra.trace F E (β * (γ ^ ((Fintype.card E - 1) / n)) ^ (i : ℕ))`. -/
noncomputable def irreducibleCyclicCodeword (F : Type*) [CommRing F] [Algebra F E]
    (n : ℕ) (γ : E) : E →ₗ[F] (Fin n → F) :=
  TauCeti.cyclicEvalMap n (γ ^ ((Fintype.card E - 1) / n)) (Algebra.trace F E)

/-- Defining equation for `irreducibleCyclicCodeword`. -/
theorem irreducibleCyclicCodeword_def (F : Type*) [CommRing F] [Algebra F E] (n : ℕ) (γ : E) :
    irreducibleCyclicCodeword F n γ =
      TauCeti.cyclicEvalMap n (γ ^ ((Fintype.card E - 1) / n)) (Algebra.trace F E) := (rfl)

/-- Coordinate evaluation of `irreducibleCyclicCodeword`. -/
@[simp, grind =]
theorem irreducibleCyclicCodeword_apply (F : Type*) [CommRing F] [Algebra F E]
    (n : ℕ) (γ : E) (β : E) (i : Fin n) :
    irreducibleCyclicCodeword F n γ β i =
      Algebra.trace F E (β * (γ ^ ((Fintype.card E - 1) / n)) ^ (i : ℕ)) := (rfl)

/-- The **irreducible cyclic trace code** `irreducibleCyclicCode F n γ` of block length `n` over
`F` is the range of `irreducibleCyclicCodeword F n γ`. -/
noncomputable def irreducibleCyclicCode (F : Type*) [CommRing F] [Algebra F E]
    (n : ℕ) (γ : E) : TauCeti.LinearCode F (Fin n) :=
  TauCeti.cyclicEvalCode n (γ ^ ((Fintype.card E - 1) / n)) (Algebra.trace F E)

/-- Defining equation for `irreducibleCyclicCode`. -/
theorem irreducibleCyclicCode_def (F : Type*) [CommRing F] [Algebra F E] (n : ℕ) (γ : E) :
    irreducibleCyclicCode F n γ =
      TauCeti.cyclicEvalCode n (γ ^ ((Fintype.card E - 1) / n)) (Algebra.trace F E) := (rfl)

/-- Membership in `irreducibleCyclicCode F n γ`. -/
@[simp, grind =]
theorem mem_irreducibleCyclicCode_iff {F : Type*} [CommRing F] [Algebra F E]
    {n : ℕ} {γ : E} {v : Fin n → F} :
    v ∈ irreducibleCyclicCode F n γ ↔ ∃ β : E, irreducibleCyclicCodeword F n γ β = v := Iff.rfl

/-- Every codeword `irreducibleCyclicCodeword F n γ β` belongs to `irreducibleCyclicCode F n γ`. -/
theorem irreducibleCyclicCodeword_mem_irreducibleCyclicCode (F : Type*) [CommRing F] [Algebra F E]
    (n : ℕ) (γ : E) (β : E) :
    irreducibleCyclicCodeword F n γ β ∈ irreducibleCyclicCode F n γ := ⟨β, rfl⟩

/-- Membership in `irreducibleCyclicCode F n γ` is decidable when `E` is finite and `F` has
decidable equality. -/
noncomputable instance decidableMemIrreducibleCyclicCode {F : Type*} [CommRing F]
    [DecidableEq F] [Algebra F E] (n : ℕ) (γ : E) (v : Fin n → F) :
    Decidable (v ∈ irreducibleCyclicCode F n γ) :=
  decidable_of_iff (∃ β : E, irreducibleCyclicCodeword F n γ β = v)
    mem_irreducibleCyclicCode_iff.symm

/-- When `n ≠ 0`, `n ∣ Fintype.card E - 1`, and `γ ^ (Fintype.card E - 1) = 1`,
`irreducibleCyclicCode F n γ` is a cyclic code (`TauCeti.IsCyclicCode`). -/
theorem isCyclicCode_irreducibleCyclicCode {F : Type*} [CommRing F] [Algebra F E]
    {n : ℕ} [NeZero n] {γ : E}
    (hn : n ∣ Fintype.card E - 1) (hγ : γ ^ (Fintype.card E - 1) = 1) :
    TauCeti.IsCyclicCode (irreducibleCyclicCode F n γ) := by
  rw [irreducibleCyclicCode_def]
  refine TauCeti.isCyclicCode_cyclicEvalCode ?_ _
  rw [← pow_mul, Nat.div_mul_cancel hn, hγ]

end IrreducibleCyclicCode

/-! ### Duality, minimal polynomial degree, and dimension -/

section IrreducibleCyclicStructure

private lemma trace_ne_zero_finite (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] : Algebra.trace F E ≠ 0 := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  exact Algebra.trace_ne_zero F E

private lemma isPrimitiveRoot_pow_div {E : Type*} [Field E] [Fintype E] {n : ℕ} {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1)) (hn_pos : 0 < n)
    (hn : n ∣ Fintype.card E - 1) : IsPrimitiveRoot (γ ^ ((Fintype.card E - 1) / n)) n := by
  have hE : 1 < Fintype.card E := Fintype.one_lt_card
  have hpos : 0 < (Fintype.card E - 1) / n := Nat.div_pos (Nat.le_of_dvd (by omega) hn) hn_pos
  have hprim := hγ.pow_of_dvd (by omega) (Nat.div_dvd_of_dvd hn)
  rwa [Nat.div_div_self hn (by omega)] at hprim

private lemma add_pow_card_pow {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (r : ℕ) (x y : E) :
    (x + y) ^ (Fintype.card F ^ r) = x ^ (Fintype.card F ^ r) + y ^ (Fintype.card F ^ r) := by
  obtain ⟨m, hp, hpm⟩ := FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP E (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F E).injective (ringChar F)
  rw [hpm, ← pow_mul, add_pow_char_pow]

private def fixedPowSubfield (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    (r : ℕ) : IntermediateField F E where
  carrier := {x : E | x ^ (Fintype.card F ^ r) = x}
  mul_mem' {x y} hx hy := by change (x * y) ^ _ = _; rw [mul_pow, hx, hy]
  one_mem' := one_pow _
  add_mem' {x y} hx hy := by change (x + y) ^ _ = _; rw [add_pow_card_pow, hx, hy]
  zero_mem' := zero_pow (pow_ne_zero r Fintype.card_ne_zero)
  inv_mem' {x} hx := by change x⁻¹ ^ _ = _; rw [inv_pow, hx]
  algebraMap_mem' a := by
    change (algebraMap F E a) ^ _ = _
    rw [← map_pow]
    congr 1
    induction r with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]

/-- The Euclidean dual of `irreducibleCyclicCode F n γ` is the cyclic code generated by the
minimal polynomial `minpoly F (γ ^ ((Fintype.card E - 1) / n))` over `F`. -/
theorem euclideanDual_irreducibleCyclicCode {F E : Type*} [Field F] [Finite F]
    [Field E] [Fintype E] [Algebra F E] (n : ℕ) (γ : E) :
    Submodule.euclideanDual (irreducibleCyclicCode F n γ) =
      TauCeti.cyclicCodeOfGenPoly n (minpoly F (γ ^ ((Fintype.card E - 1) / n))) := by
  rw [irreducibleCyclicCode_def]
  exact TauCeti.euclideanDual_cyclicEvalCode (trace_ne_zero_finite F E)

/-- When `n ≠ 0`, `n ∣ Fintype.card E - 1`, and `γ ^ (Fintype.card E - 1) = 1`,
`irreducibleCyclicCode F n γ` equals the recursive code defined by the reciprocal polynomial
`(minpoly F (γ ^ ((Fintype.card E - 1) / n))).reverse`. -/
theorem irreducibleCyclicCode_eq_recursiveCode_reverse {F E : Type*} [Field F] [Finite F]
    [Field E] [Fintype E] [Algebra F E] {n : ℕ} [NeZero n] {γ : E}
    (hn : n ∣ Fintype.card E - 1) (hγ : γ ^ (Fintype.card E - 1) = 1) :
    irreducibleCyclicCode F n γ =
      TauCeti.recursiveCode n (minpoly F (γ ^ ((Fintype.card E - 1) / n))).reverse := by
  rw [irreducibleCyclicCode_def]
  refine TauCeti.cyclicEvalCode_eq_recursiveCode_reverse ?_ (trace_ne_zero_finite F E)
  rw [← pow_mul, Nat.div_mul_cancel hn, hγ]

/-- For a finite field extension `E / F`, a primitive `(Fintype.card E - 1)`-th root of unity
`γ : E`, and a positive divisor `n ∣ Fintype.card E - 1`, the minimal polynomial of
`γ ^ ((Fintype.card E - 1) / n)` over `F` has degree equal to the multiplicative order of
`Fintype.card F` modulo `n`. -/
theorem natDegree_minpoly_irreducibleCyclicCode {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n : ℕ} [NeZero n] {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1)) (hn : n ∣ Fintype.card E - 1) :
    (minpoly F (γ ^ ((Fintype.card E - 1) / n))).natDegree =
      orderOf (Fintype.card F : ZMod n) := by
  classical
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hE : 1 < Fintype.card E := Fintype.one_lt_card
  set z : E := γ ^ ((Fintype.card E - 1) / n)
  have hz_prim : IsPrimitiveRoot z n := isPrimitiveRoot_pow_div hγ hn_pos hn
  set K : IntermediateField F E := IntermediateField.adjoin F ({z} : Set E)
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z)]
  set d := Module.finrank F K
  have hd_pos : 0 < d := Module.finrank_pos
  have hcardK : Fintype.card K = q ^ d := by
    simpa [Nat.card_eq_fintype_card, q, d] using Module.natCard_eq_pow_finrank (K := F) (V := K)
  have hzK : z ∈ K := IntermediateField.subset_adjoin F ({z} : Set E) (Set.mem_singleton z)
  have hz_ne : z ≠ 0 := pow_ne_zero _ (hγ.isUnit (by omega)).ne_zero
  have hz_pow_qd : z ^ (q ^ d - 1) = 1 := by
    let zK : K := ⟨z, hzK⟩
    have h1 := FiniteField.pow_card_sub_one_eq_one zK (fun h ↦ hz_ne (congrArg Subtype.val h))
    simpa [zK, hcardK] using congrArg Subtype.val h1
  have hq_pow_d : ((q : ZMod n)) ^ d = 1 := by
    have h1 : ((q ^ d - 1 : ℕ) : ZMod n) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr ((hz_prim.pow_eq_one_iff_dvd _).mp hz_pow_qd)
    rwa [Nat.cast_sub (Nat.one_le_pow d q (by omega)), Nat.cast_pow, Nat.cast_one,
      sub_eq_zero] at h1
  set r := orderOf (q : ZMod n)
  have hr_dvd_d : r ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hq_pow_d
  have hn_dvd_qr : n ∣ q ^ r - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow r q (by omega)),
      Nat.cast_pow, Nat.cast_one, pow_orderOf_eq_one, sub_self]
  have hz_fixed : z ^ (q ^ r) = z := by
    have h1 : z ^ (q ^ r - 1) = 1 := (hz_prim.pow_eq_one_iff_dvd _).mpr hn_dvd_qr
    rw [← Nat.sub_add_cancel (Nat.one_le_pow r q (by omega)), pow_succ, h1, one_mul]
  have hKL : K ≤ fixedPowSubfield F E r :=
    IntermediateField.adjoin_le_iff.mpr fun x hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hz_fixed
  let P : E[X] := X ^ (q ^ r) - X
  have hqr_gt : 1 < q ^ r := one_lt_pow₀ hq (Nat.pos_of_dvd_of_pos hr_dvd_d hd_pos).ne'
  have hP_deg : P.natDegree = q ^ r := by
    dsimp [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X, natDegree_X_pow]; exact hqr_gt
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hP_deg; omega
  have hcardK_le : Fintype.card K ≤ q ^ r := by
    let S : Finset E := Finset.univ.image (fun x : K ↦ (x : E))
    have hSR : S ⊆ P.roots.toFinset := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def, eval_sub, eval_pow, eval_X,
        hKL y.2, sub_self]
    calc Fintype.card K = S.card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hSR
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = q ^ r := hP_deg
  rw [hcardK] at hcardK_le
  exact le_antisymm ((Nat.pow_le_pow_iff_right hq).mp hcardK_le) (Nat.le_of_dvd hd_pos hr_dvd_d)

/-- For any finite field extension `E / F`, a primitive `(Fintype.card E - 1)`-th root of unity
`γ : E`, and a positive divisor `n ∣ Fintype.card E - 1`,
`Module.finrank F (irreducibleCyclicCode F n γ) = orderOf (Fintype.card F : ZMod n)`. -/
theorem finrank_irreducibleCyclicCode {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n : ℕ} [NeZero n] {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1)) (hn : n ∣ Fintype.card E - 1) :
    Module.finrank F (irreducibleCyclicCode F n γ) = orderOf (Fintype.card F : ZMod n) := by
  have hz_pow : (γ ^ ((Fintype.card E - 1) / n)) ^ n = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hn, hγ.pow_eq_one]
  rw [irreducibleCyclicCode_def,
    TauCeti.finrank_cyclicEvalCode hz_pow (trace_ne_zero_finite F E),
    natDegree_minpoly_irreducibleCyclicCode hγ hn]

/-- For any finite field extension `E / F`, a primitive `(Fintype.card E - 1)`-th root of unity
`γ : E`, and a positive divisor `n ∣ Fintype.card E - 1`,
`Module.finrank F (irreducibleCyclicCode F n γ)` divides `Module.finrank F E`. -/
theorem finrank_irreducibleCyclicCode_dvd_finrank {F E : Type*} [Field F] [Finite F]
    [Field E] [Fintype E] [Algebra F E] {n : ℕ} [NeZero n] {γ : E}
    (hγ : IsPrimitiveRoot γ (Fintype.card E - 1)) (hn : n ∣ Fintype.card E - 1) :
    Module.finrank F (irreducibleCyclicCode F n γ) ∣ Module.finrank F E := by
  set z : E := γ ^ ((Fintype.card E - 1) / n)
  have hz_pow : z ^ n = 1 := by
    dsimp [z]; rw [← pow_mul, Nat.div_mul_cancel hn, hγ.pow_eq_one]
  rw [irreducibleCyclicCode_def,
    TauCeti.finrank_cyclicEvalCode hz_pow (trace_ne_zero_finite F E)]
  set K : IntermediateField F E := IntermediateField.adjoin F ({z} : Set E)
  have : FiniteDimensional F E := Module.Finite.of_finite
  have : FiniteDimensional K E := FiniteDimensional.right F K E
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z)]
  exact ⟨Module.finrank K E, (Module.finrank_mul_finrank F K E).symm⟩

end IrreducibleCyclicStructure

/-! ### Concrete `[Nontrivial]` witness -/

section ConcreteWitness

private lemma irreducible_X_sq_add_X_add_one : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  set h : (ZMod 2)[X] := X ^ 2 + X + 1
  have hh_deg : h.natDegree = 2 := by dsimp [h]; compute_degree!
  have hh_monic : h.Monic := by dsimp [h]; monicity!
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h0 ↦ hh_monic.ne_zero (by rw [hab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 ↦ hh_monic.ne_zero (by rw [hab, h0, mul_zero])
  have hdeg : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hh_deg]
  by_cases ha : a.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
    exact Or.inl (Polynomial.isUnit_C.mpr
      (Ne.isUnit fun h0 ↦ ha0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h0, map_zero])))
  · by_cases hb : b.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
      exact Or.inr (Polynomial.isUnit_C.mpr
        (Ne.isUnit fun h0 ↦ hb0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h0, map_zero])))
    · exfalso
      have hlc1 : a.coeff 1 = 1 := by
        have hl := Polynomial.leadingCoeff_ne_zero.mpr ha0
        rw [Polynomial.leadingCoeff, show a.natDegree = 1 by omega] at hl
        exact (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ hl
      have hlin : ∀ x : ZMod 2, (C (1 : ZMod 2) * X + C x).eval x = 0 := fun x ↦ by
        simp only [eval_add, eval_mul, eval_C, eval_X, one_mul]; fin_cases x <;> rfl
      have hne1 : ∀ x : ZMod 2, h.eval x = 1 := fun x ↦ by
        simp only [h, eval_add, eval_pow, eval_X, eval_one]; fin_cases x <;> rfl
      have ha_eq := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : a.natDegree ≤ 1)
      set c₀ := a.coeff 0
      have hroot_a : a.eval c₀ = 0 := by rw [ha_eq, hlc1]; exact hlin c₀
      have hev := congrArg (Polynomial.eval c₀) hab
      rw [Polynomial.eval_mul, hroot_a, zero_mul] at hev
      exact one_ne_zero ((hne1 c₀).symm.trans hev)

/-- Concrete `[Nontrivial]` witness on `AdjoinRoot (X ^ 2 + X + 1 : (ZMod 2)[X])` over
`ZMod 2`: the adjoined root `γ` is a primitive cube root of unity, `irreducibleCyclicCode
(ZMod 2) 3 γ` is cyclic of dimension `2` dividing `[E : ZMod 2] = 2`, and its Euclidean dual
is generated by `minpoly (ZMod 2) γ`. -/
theorem exists_irreducibleCyclicCode_adjoinRoot :
    ∃ (h : (ZMod 2)[X]) (_ : Fact (Irreducible h)) (_ : Fintype (AdjoinRoot h))
      (γ : AdjoinRoot h),
      IsPrimitiveRoot γ (Fintype.card (AdjoinRoot h) - 1) ∧
      TauCeti.IsCyclicCode (irreducibleCyclicCode (ZMod 2) 3 γ) ∧
      (minpoly (ZMod 2) (γ ^ ((Fintype.card (AdjoinRoot h) - 1) / 3))).natDegree = 2 ∧
      Module.finrank (ZMod 2) (irreducibleCyclicCode (ZMod 2) 3 γ) = 2 ∧
      Module.finrank (ZMod 2) (irreducibleCyclicCode (ZMod 2) 3 γ) ∣
        Module.finrank (ZMod 2) (AdjoinRoot h) ∧
      Submodule.euclideanDual (irreducibleCyclicCode (ZMod 2) 3 γ) =
        TauCeti.cyclicCodeOfGenPoly 3 (minpoly (ZMod 2) γ) := by
  let h : (ZMod 2)[X] := X ^ 2 + X + 1
  have hh_deg : h.natDegree = 2 := by dsimp [h]; compute_degree!
  have hh_monic : h.Monic := by dsimp [h]; monicity!
  have hfact : Fact (Irreducible h) := ⟨irreducible_X_sq_add_X_add_one⟩
  let E := AdjoinRoot h
  have : FiniteDimensional (ZMod 2) E := hh_monic.finite_adjoinRoot
  have : Finite E := Module.finite_of_finite (ZMod 2)
  let instFin : Fintype E := Fintype.ofFinite E
  have hfin : Module.finrank (ZMod 2) E = 2 :=
    ((AdjoinRoot.powerBasis hh_monic.ne_zero).finrank.trans
      (AdjoinRoot.powerBasis_dim hh_monic.ne_zero)).trans hh_deg
  have hcard : Fintype.card E = 4 := by
    simpa [Nat.card_eq_fintype_card, hfin] using Module.natCard_eq_pow_finrank (K := ZMod 2) (V :=
      E)
  let γ : E := AdjoinRoot.root h
  have hroot : γ ^ 2 + γ + 1 = 0 := by simpa [h, γ] using AdjoinRoot.eval₂_root h
  have hpow3 : γ ^ 3 = 1 := by
    have hmul : (γ - 1) * (γ ^ 2 + γ + 1) = γ ^ 3 - 1 := by
      simp only [sub_mul, mul_add, one_mul, mul_one, ← sq, ← pow_succ']; abel
    rw [hroot, mul_zero, eq_comm, sub_eq_zero] at hmul; exact hmul
  have hne1 : γ ≠ 1 := by
    intro h1; rw [h1] at hroot
    have h0 : algebraMap (ZMod 2) E (1 + 1 + 1) = 0 := by simpa using hroot
    rw [show (1 + 1 + 1 : ZMod 2) = 1 from rfl, map_one] at h0; exact one_ne_zero h0
  have hγ : IsPrimitiveRoot γ (Fintype.card E - 1) := by
    rw [hcard]
    refine IsPrimitiveRoot.mk_of_lt γ (by decide) hpow3 fun l hl0 hl3 ↦ ?_
    rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl
    · simpa using hne1
    · intro h2
      have h13 : γ = γ ^ 3 :=
        calc γ = 1 * γ := (one_mul γ).symm
        _ = γ ^ 2 * γ := by rw [h2]
        _ = γ ^ 3 := (pow_succ γ 2).symm
      exact hne1 (h13.trans hpow3)
  have hn : 3 ∣ Fintype.card E - 1 := by rw [hcard]
  have hord2 : orderOf (Fintype.card (ZMod 2) : ZMod 3) = 2 := by
    rw [ZMod.card 2]
    have hdvd : orderOf (2 : ZMod 3) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by decide)
    have hne : orderOf (2 : ZMod 3) ≠ 1 := fun h1 ↦ absurd (orderOf_eq_one_iff.mp h1) (by decide)
    exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hne
  refine ⟨h, hfact, instFin, γ, hγ, isCyclicCode_irreducibleCyclicCode hn hγ.pow_eq_one,
    ?_, ?_, finrank_irreducibleCyclicCode_dvd_finrank hγ hn, ?_⟩
  · rw [natDegree_minpoly_irreducibleCyclicCode hγ hn, hord2]
  · rw [finrank_irreducibleCyclicCode hγ hn, hord2]
  · rw [euclideanDual_irreducibleCyclicCode, show (Fintype.card E - 1) / 3 = 1 by rw [hcard],
      pow_one]

end ConcreteWitness

end CodingTheory
