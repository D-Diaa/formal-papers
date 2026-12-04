/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.InformationTheory.Coding.Additive.WeightEnumerator
public import TauCeti.InformationTheory.Coding.Krawtchouk
public import TauCeti.LinearAlgebra.FiniteBilinearModule.CoordinatePower
public import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Standard

/-!
# The MacWilliams Identity for Additive Codes

For an additive code `C ≤ ι → A` over a nondegenerate finite bilinear module `(A, b)` of
cardinality `q`, with dual code `Cᗮ = (A.coordinatePower ι).orthogonalComplement C` under the
summed coordinate pairing, the MacWilliams identity expresses the homogeneous Hamming weight
enumerator of `Cᗮ` in terms of that of `C`:

  `#C · W_{Cᗮ}(X, Y) = W_C(X + (q - 1) Y, X - Y)`

in `MvPolynomial (Fin 2) ℤ`, without division or any ring/field structure on the alphabet `A`.

Using the standard faithful character `expCircle : AddCircle (1 : ℚ) → ℂ`, subgroup character
orthogonality holds for every finite bilinear module, while nondegeneracy yields point-separation
on `A` and factors the finite Fourier transform of the weight monomial `X^(n - wt y) Y^(wt y)` over
the coordinates. Poisson summation over `C` then gives the bivariate identity, whose specialization
at `(1, Z)` yields the Krawtchouk coefficient formula, and whose cardinality counterpart is
`#C · #Cᗮ = #A ^ n`. Homogeneous scaling lemmas for `(u * sinv, v * sinv)` and `(u / s, v / s)`
support normalized forms over rings and fields. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `TauCeti.FiniteBilinearModule.sum_expCircle_coordinatePower_pairing`: character orthogonality
  sum over an additive code on a finite coordinate power.
* `TauCeti.FiniteBilinearModule.sum_expCircle_pairing`: character orthogonality sum over a
  nondegenerate finite bilinear module.
* `TauCeti.FiniteBilinearModule.sum_expCircle_coordinatePower_smul_weightMonomial`: finite Fourier
  transform of the bivariate weight monomial over a nondegenerate coordinate power.
* `TauCeti.FiniteBilinearModule.natCard_mul_weightEnumerator_orthogonalComplement`: division-free
  bivariate MacWilliams identity `#C · W_{Cᗮ}(X, Y) = W_C(X + (q - 1) Y, X - Y)` in
  `MvPolynomial (Fin 2) ℤ`.
* `TauCeti.FiniteBilinearModule.natCard_mul_weightDistribution_orthogonalComplement`: Krawtchouk
  coefficient form of the MacWilliams identity for additive codes.
* `TauCeti.FiniteBilinearModule.natCard_mul_natCard_orthogonalComplement`: dual cardinality
  product `#C · #Cᗮ = #A ^ n`.
* `MvPolynomial.aeval_isHomogeneous_div`, `MvPolynomial.aeval_isHomogeneous_div'`: homogeneous
  degree-`n` variable scaling identities under multiplication by a right inverse and field division.
* `InformationTheory.witness_zmodStandard_four`,
  `InformationTheory.witness_zmodStandard_four_neg`,
  `InformationTheory.witness_degenerate_zmod_four_neg`: concrete positive, negative, and
  degeneracy-sharpness witnesses on `FiniteBilinearModule.zmodStandard 4`.

## References

* F. J. MacWilliams, *A theorem on the distribution of weights in a systematic code*,
  *Bell System Technical Journal* **42** (1963), no. 1, 79–94,
  doi:10.1002/j.1538-7305.1963.tb04003.x.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN 0-444-85193-3.
* J. A. Wood, *Duality for modules over finite rings and applications to coding theory*,
  *Amer. J. Math.* **121** (1999), no. 3, 555–575, doi:10.1353/ajm.1999.0024.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, doi:10.1017/cbo9780511807077.

## Tags

coding theory, additive code, MacWilliams identity, finite bilinear module, Krawtchouk polynomial,
weight enumerator
-/

public section

open TauCeti

namespace TauCeti.FiniteBilinearModule

/-! ### Character orthogonality and weight-monomial Fourier transform -/

section CharacterSums

/-- **Subgroup character orthogonality on a coordinate power**: summing
`expCircle ((A.coordinatePower ι).pairing c x)` over `c : C` gives `(Nat.card C : ℂ)` when `x`
lies in `(A.coordinatePower ι).orthogonalComplement C` and `0` otherwise. -/
theorem sum_expCircle_coordinatePower_pairing (A : FiniteBilinearModule) {ι : Type*} [Fintype ι]
    (C : AddSubgroup (ι → A)) [Fintype C]
    [DecidablePred (· ∈ (A.coordinatePower ι).orthogonalComplement C)] (x : ι → A) :
    ∑ c : C, expCircle ((A.coordinatePower ι).pairing c x) =
      if x ∈ (A.coordinatePower ι).orthogonalComplement C then (Nat.card C : ℂ) else 0 := by
  classical
  let χ : CharacterModule C :=
    { toFun := fun c ↦ (A.coordinatePower ι).pairing c x
      map_zero' := (A.coordinatePower ι).pairing_zero_left x
      map_add' := fun c₁ c₂ ↦ (A.coordinatePower ι).pairing_add_left c₁ c₂ x }
  have hχ : χ = 0 ↔ x ∈ (A.coordinatePower ι).orthogonalComplement C := by
    rw [CharacterModule.ext_iff, (A.coordinatePower ι).mem_orthogonalComplement_iff]
    refine ⟨fun h c hc ↦ ?_, fun h c ↦ ?_⟩
    · rw [(A.coordinatePower ι).pairing_comm]
      exact h ⟨c, hc⟩
    · change (A.coordinatePower ι).pairing c x = 0
      rw [(A.coordinatePower ι).pairing_comm]
      exact h c c.2
  rw [show (∑ c : C, expCircle ((A.coordinatePower ι).pairing c x)) = ∑ c : C, expCircle (χ c)
    from rfl, CharacterModule.sum_expCircle χ, Nat.card_eq_fintype_card]
  exact if_congr hχ rfl rfl

/-- **Alphabet character orthogonality**: for a nondegenerate finite bilinear module `A`, summing
`expCircle (A.pairing b a)` over `a : A` gives `(Nat.card A : ℂ)` when `b = 0` and `0`
otherwise. -/
theorem sum_expCircle_pairing (A : FiniteBilinearModule) (hA : A.IsNondegenerate)
    [Fintype A] [DecidableEq A] (b : A) :
    ∑ a : A, expCircle (A.pairing b a) = if b = 0 then (Nat.card A : ℂ) else 0 := by
  classical
  rw [CharacterModule.sum_expCircle (A.pairing b), Nat.card_eq_fintype_card]
  exact if_congr (map_eq_zero_iff A.pairing hA.injective) rfl rfl

/-- **Finite Fourier transform of the weight monomial**: over a nondegenerate finite bilinear module
`A` of cardinality `q`, transforming `X^(n - wt y) Y^(wt y)` against `expCircle ∘ pairing` gives
`(X + (q - 1) Y)^(n - wt x) (X - Y)^(wt x)`. -/
theorem sum_expCircle_coordinatePower_smul_weightMonomial
    (A : FiniteBilinearModule) (hA : A.IsNondegenerate)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] (x : ι → A) :
    ∑ y : ι → A, expCircle ((A.coordinatePower ι).pairing x y) •
        (MvPolynomial.X 0 ^ (Fintype.card ι - hammingNorm y) *
          MvPolynomial.X 1 ^ hammingNorm y : MvPolynomial (Fin 2) ℂ) =
      (MvPolynomial.X 0 + (Nat.card A - 1 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1) ^
          (Fintype.card ι - hammingNorm x) *
        (MvPolynomial.X 0 - MvPolynomial.X 1) ^ hammingNorm x := by
  have hcoord (b : A) :
      ∑ a : A, MvPolynomial.C (expCircle (A.pairing b a)) *
          (if a = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) else MvPolynomial.X 1) =
        if b = 0 then
          MvPolynomial.X 0 + (Nat.card A - 1 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1
        else MvPolynomial.X 0 - MvPolynomial.X 1 := by
    have hsplit (a : A) :
        MvPolynomial.C (expCircle (A.pairing b a)) *
            (if a = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) else MvPolynomial.X 1) =
          MvPolynomial.C (expCircle (A.pairing b a)) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) +
            if a = 0 then MvPolynomial.X 0 - MvPolynomial.X 1 else 0 := by
      split_ifs with ha <;> simp [ha]
    rw [Finset.sum_congr rfl fun a _ ↦ hsplit a, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← map_sum, A.sum_expCircle_pairing hA b]
    split_ifs
    · simp [map_natCast]
      ring
    · simp
  have hpair (y : ι → A) :
      expCircle ((A.coordinatePower ι).pairing x y) =
        ∏ i : ι, expCircle (A.pairing (x i) (y i)) := by
    rw [A.coordinatePower_pairing]
    exact map_prod expCircle.toMonoidHom
      (fun i ↦ Multiplicative.ofAdd (A.pairing (x i) (y i))) Finset.univ
  simp_rw [MvPolynomial.smul_eq_C_mul, ← prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm, hpair,
    map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a ↦
    MvPolynomial.C (expCircle (A.pairing (x i) a)) *
      if a = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) else MvPolynomial.X 1)]
  simp_rw [hcoord]

end CharacterSums

/-! ### Bivariate, Krawtchouk, and cardinality MacWilliams identities -/

section MacWilliams

/-- **The MacWilliams identity for additive codes**: for an additive subgroup `C ≤ ι → A` over a
nondegenerate finite bilinear module `A` of cardinality `q`,
`#C · W_{Cᗮ}(X, Y) = W_C(X + (q - 1) Y, X - Y)` in `MvPolynomial (Fin 2) ℤ`. -/
theorem natCard_mul_weightEnumerator_orthogonalComplement
    (A : FiniteBilinearModule) (hA : A.IsNondegenerate)
    {ι : Type*} [Fintype ι] [DecidableEq A] (C : AddSubgroup (ι → A)) :
    (Nat.card C : MvPolynomial (Fin 2) ℤ) *
        ((A.coordinatePower ι).orthogonalComplement C : Set (ι → A)).weightEnumerator =
      MvPolynomial.aeval
        ![MvPolynomial.X 0 + (Nat.card A - 1 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1,
          MvPolynomial.X 0 - MvPolynomial.X 1]
        (C : Set (ι → A)).weightEnumerator := by
  classical
  let _ : Fintype A := .ofFinite A
  let _ : Fintype C := .ofFinite C
  let _ : Fintype ((A.coordinatePower ι).orthogonalComplement C) := .ofFinite _
  apply MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [Set.weightEnumerator_eq_sum
      ((A.coordinatePower ι).orthogonalComplement C : Set (ι → A)).toFinite,
    Set.weightEnumerator_eq_sum (C : Set (ι → A)).toFinite,
    Finset.sum_subtype (F := ‹Fintype ((A.coordinatePower ι).orthogonalComplement C)›)
      _ (fun _ ↦ Set.Finite.mem_toFinset _),
    Finset.sum_subtype (F := ‹Fintype C›) _ (fun _ ↦ Set.Finite.mem_toFinset _)]
  simp only [map_mul, map_natCast, map_sum, map_pow, map_add, map_sub,
    MvPolynomial.aeval_X, MvPolynomial.map_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_one]
  simp_rw [← A.sum_expCircle_coordinatePower_smul_weightMonomial hA]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, A.sum_expCircle_coordinatePower_pairing C, ite_smul, zero_smul,
    Nat.cast_smul_eq_nsmul]
  rw [← Finset.sum_filter,
    Finset.sum_subtype (F := ‹Fintype ((A.coordinatePower ι).orthogonalComplement C)›)
      _ (fun y ↦ by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ y)]),
    ← Finset.smul_sum, nsmul_eq_mul]

/-- **Krawtchouk coefficient form of the MacWilliams identity for additive codes**:
`#C · A_w(Cᗮ) = ∑ j ≤ n, A_j(C) · krawtchouk (#A) n w j` for every `w : ℕ`. -/
theorem natCard_mul_weightDistribution_orthogonalComplement
    (A : FiniteBilinearModule) (hA : A.IsNondegenerate)
    {ι : Type*} [Fintype ι] [DecidableEq A] (C : AddSubgroup (ι → A)) (w : ℕ) :
    (Nat.card C : ℤ) *
        ((A.coordinatePower ι).orthogonalComplement C : Set (ι → A)).weightDistribution w =
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        ((C : Set (ι → A)).weightDistribution j : ℤ) *
          krawtchouk (Nat.card A) (Fintype.card ι) w j := by
  have h := congrArg (MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℤ)])
    (A.natCard_mul_weightEnumerator_orthogonalComplement hA C)
  rw [map_mul, map_natCast, Set.aeval_weightEnumerator] at h
  have hvars : (fun i ↦ MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℤ)]
      (![MvPolynomial.X 0 + (Nat.card A - 1 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1,
        MvPolynomial.X 0 - MvPolynomial.X 1] i)) =
      ![1 + (Nat.card A - 1 : Polynomial ℤ) * Polynomial.X, 1 - Polynomial.X] := by
    funext i
    fin_cases i <;> simp
  rw [MvPolynomial.comp_aeval_apply, hvars, Set.weightEnumerator_def] at h
  simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff w) h
  simpa only [Polynomial.coeff_natCast_mul, Set.coeff_weightPolynomial,
    Polynomial.finsetSum_coeff, Polynomial.algebraMap_eq, mul_assoc,
    Polynomial.coeff_C_mul, coeff_krawtchouk_generating] using hc

/-- **Dual cardinality product for additive codes**: for an additive subgroup `C ≤ ι → A` over a
nondegenerate finite bilinear module `A`, `#C * #Cᗮ = #A ^ #ι`. -/
theorem natCard_mul_natCard_orthogonalComplement
    (A : FiniteBilinearModule) (hA : A.IsNondegenerate)
    {ι : Type*} [Fintype ι] (C : AddSubgroup (ι → A)) :
    Nat.card C * Nat.card ((A.coordinatePower ι).orthogonalComplement C) =
      Nat.card A ^ Fintype.card ι := by
  rw [FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
      (A.coordinatePower ι) (hA.coordinatePower ι) C,
    Nat.card_fun, Nat.card_eq_fintype_card (α := ι)]

end MacWilliams

end TauCeti.FiniteBilinearModule

/-! ### Homogeneous variable scaling -/

namespace MvPolynomial

/-- Scaling both arguments of a degree-`n` homogeneous bivariate polynomial by `sinv` pulls out
`sinv ^ n` (stated with a right inverse witness `s * sinv = 1`). -/
theorem aeval_isHomogeneous_div {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (u v : A) {s sinv : A} (hs : s * sinv = 1) :
    MvPolynomial.aeval ![u * sinv, v * sinv] p =
      sinv ^ n * MvPolynomial.aeval ![u, v] p := by
  have hvec : (![u, v] : Fin 2 → A) = s • ![u * sinv, v * sinv] := by
    ext i
    fin_cases i <;> simp [mul_left_comm s, hs]
  have hsmul : MvPolynomial.aeval (s • ![u * sinv, v * sinv]) p =
      s ^ n * MvPolynomial.aeval ![u * sinv, v * sinv] p := by
    simpa only [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] using
      (hp.map (algebraMap R A)).eval_smul s ![u * sinv, v * sinv]
  have hmul := congrArg (sinv ^ n * ·) hsmul
  rw [← hvec, ← mul_assoc, ← mul_pow, mul_comm sinv s, hs, one_pow, one_mul] at hmul
  exact hmul.symm

/-- Dividing both arguments of a degree-`n` homogeneous bivariate polynomial by a nonzero field
element `s` pulls out `s⁻¹ ^ n`. -/
theorem aeval_isHomogeneous_div' {R K : Type*} [CommSemiring R] [Field K] [Algebra R K]
    {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    (u v : K) {s : K} (hs : s ≠ 0) :
    MvPolynomial.aeval ![u / s, v / s] p =
      s⁻¹ ^ n * MvPolynomial.aeval ![u, v] p := by
  simpa only [div_eq_mul_inv] using aeval_isHomogeneous_div hp u v (mul_inv_cancel₀ hs)

end MvPolynomial

/-! ### Concrete witnesses on `zmodStandard 4` -/

namespace InformationTheory

private lemma zmodFour_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  revert a
  decide

private lemma mem_zmultiples_two_two_iff (x : Fin 2 → ZMod 4) :
    x ∈ AddSubgroup.zmultiples (![2, 2] : Fin 2 → ZMod 4) ↔ x = ![0, 0] ∨ x = ![2, 2] := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hsmul : k • (![2, 2] : Fin 2 → ZMod 4) = fun i ↦ (k : ZMod 4) * ![2, 2] i := by
      ext i
      simp [zsmul_eq_mul]
    rw [hsmul]
    rcases zmodFour_cases (k : ZMod 4) with h | h | h | h <;> rw [h] <;> decide
  · rintro (rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

private lemma mem_zmultiples_one_zero_iff (x : Fin 2 → ZMod 4) :
    x ∈ AddSubgroup.zmultiples (![1, 0] : Fin 2 → ZMod 4) ↔ x 1 = 0 := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    simp
  · intro hx1
    refine ⟨(x 0).val, ?_⟩
    ext i
    fin_cases i
    · simp [zsmul_eq_mul]
    · simp [hx1]

private lemma mem_zmultiples_two_zmodFour_iff (x : ZMod 4) :
    x ∈ AddSubgroup.zmultiples (2 : ZMod 4) ↔ x = 0 ∨ x = 2 := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rw [zsmul_eq_mul]
    rcases zmodFour_cases (k : ZMod 4) with h | h | h | h <;> rw [h] <;> decide
  · rintro (rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

private lemma natCard_zmultiples_two_two :
    Nat.card (AddSubgroup.zmultiples (![2, 2] : Fin 2 → ZMod 4)) = 2 := by
  change Nat.card (AddSubgroup.zmultiples (![2, 2] : Fin 2 → ZMod 4) : Set (Fin 2 → ZMod 4)) = 2
  rw [Nat.card_eq_card_finite_toFinset (Set.toFinite _)]
  have hset : (Set.toFinite (AddSubgroup.zmultiples (![2, 2] : Fin 2 → ZMod 4) :
      Set (Fin 2 → ZMod 4))).toFinset =
      Finset.univ.filter (fun x : Fin 2 → ZMod 4 ↦ x = ![0, 0] ∨ x = ![2, 2]) := by
    ext x
    simp [mem_zmultiples_two_two_iff]
  rw [hset]
  decide

/-- Positive witness on `FiniteBilinearModule.zmodStandard 4`: the order-`2` additive subgroup
`C = ⟨(2, 2)⟩ ≤ Fin 2 → zmodStandard 4` has weight distribution `(1, 0, 1)`, dual weight
distribution `(1, 2, 5)` via MacWilliams, and cardinality product `#C * #Cᗮ = 16`. -/
theorem witness_zmodStandard_four :
    let A := FiniteBilinearModule.zmodStandard 4
    let C : AddSubgroup (Fin 2 → A) := AddSubgroup.zmultiples (![2, 2] : Fin 2 → ZMod 4)
    let Cperp := (A.coordinatePower (Fin 2)).orthogonalComplement C
    A.IsNondegenerate ∧
      Nat.card C = 2 ∧
      ((C : Set (Fin 2 → A)).weightDistribution 0 = 1 ∧
        (C : Set (Fin 2 → A)).weightDistribution 1 = 0 ∧
        (C : Set (Fin 2 → A)).weightDistribution 2 = 1) ∧
      ((Cperp : Set (Fin 2 → A)).weightDistribution 0 = 1 ∧
        (Cperp : Set (Fin 2 → A)).weightDistribution 1 = 2 ∧
        (Cperp : Set (Fin 2 → A)).weightDistribution 2 = 5) ∧
      Nat.card C * Nat.card Cperp = 16 := by
  intro A C Cperp
  have hA : A.IsNondegenerate := FiniteBilinearModule.isNondegenerate_zmodStandard 4
  have hcardC : Nat.card C = 2 := natCard_zmultiples_two_two
  have hw0 : (C : Set (Fin 2 → A)).weightDistribution 0 = 1 :=
    Set.weightDistribution_zero C.zero_mem
  have hw1 : (C : Set (Fin 2 → A)).weightDistribution 1 = 0 := by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
    have hset : ((Set.toFinite (C : Set (Fin 2 → A))).toFinset.filter
        fun x ↦ hammingNorm x = 1) = ∅ := by
      ext x
      simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, Finset.mem_filter,
        Finset.notMem_empty, iff_false, not_and]
      intro hx
      rcases (mem_zmultiples_two_two_iff x).mp hx with rfl | rfl <;> decide
    rw [hset, Finset.card_empty]
  have hw2 : (C : Set (Fin 2 → A)).weightDistribution 2 = 1 := by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
    have hset : ((Set.toFinite (C : Set (Fin 2 → A))).toFinset.filter
        fun x ↦ hammingNorm x = 2) = {![2, 2]} := by
      ext x
      simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, Finset.mem_filter,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hwt⟩
        rcases (mem_zmultiples_two_two_iff x).mp hx with rfl | rfl
        · exact absurd hwt (by decide)
        · rfl
      · rintro rfl
        exact ⟨(mem_zmultiples_two_two_iff _).mpr (.inr rfl), by decide⟩
    rw [hset, Finset.card_singleton]
  have hmw (w : ℕ) :
      (2 : ℤ) * ((Cperp : Set (Fin 2 → A)).weightDistribution w : ℤ) =
        krawtchouk 4 2 w 0 + krawtchouk 4 2 w 2 := by
    have h := A.natCard_mul_weightDistribution_orthogonalComplement hA C w
    rw [hcardC, Fintype.card_fin, Nat.card_zmod] at h
    simpa [Cperp, Finset.sum_range_succ, hw0, hw1, hw2] using h
  have hd0 : (Cperp : Set (Fin 2 → A)).weightDistribution 0 = 1 :=
    Set.weightDistribution_zero Cperp.zero_mem
  have hd1 : (Cperp : Set (Fin 2 → A)).weightDistribution 1 = 2 := by
    have h1 := hmw 1
    simp only [krawtchouk_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add] at h1
    norm_num at h1
    omega
  have hd2 : (Cperp : Set (Fin 2 → A)).weightDistribution 2 = 5 := by
    have h2 := hmw 2
    simp only [krawtchouk_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add] at h2
    norm_num at h2
    omega
  have hprod : Nat.card C * Nat.card Cperp = 16 := by
    have hp := A.natCard_mul_natCard_orthogonalComplement hA C
    rw [Nat.card_zmod, Fintype.card_fin] at hp
    exact hp.trans (by norm_num)
  exact ⟨hA, hcardC, ⟨hw0, hw1, hw2⟩, ⟨hd0, hd1, hd2⟩, hprod⟩

/-- Negative self-duality and isotropy witness on `FiniteBilinearModule.zmodStandard 4`:
`C = ⟨(2, 2)⟩` is not Lagrangian (`#C = 2 ≠ 8 = #Cᗮ`), and `C₁ = ⟨(1, 0)⟩` is not isotropic, yet
the MacWilliams identity still yields `A₁(C₁ᗮ) = 3` and `#C₁ * #C₁ᗮ = 16`. -/
theorem witness_zmodStandard_four_neg :
    let A := FiniteBilinearModule.zmodStandard 4
    let C : AddSubgroup (Fin 2 → A) := AddSubgroup.zmultiples (![2, 2] : Fin 2 → ZMod 4)
    let C₁ : AddSubgroup (Fin 2 → A) := AddSubgroup.zmultiples (![1, 0] : Fin 2 → ZMod 4)
    ¬ (A.coordinatePower (Fin 2)).IsLagrangian C ∧
      ¬ (A.coordinatePower (Fin 2)).IsIsotropic C₁ ∧
      ((A.coordinatePower (Fin 2)).orthogonalComplement C₁ : Set (Fin 2 → A)).weightDistribution 1 =
        3 ∧
      Nat.card C₁ * Nat.card ((A.coordinatePower (Fin 2)).orthogonalComplement C₁) = 16 := by
  intro A C C₁
  have hA : A.IsNondegenerate := FiniteBilinearModule.isNondegenerate_zmodStandard 4
  have hnotLag : ¬ (A.coordinatePower (Fin 2)).IsLagrangian C := by
    intro hLag
    have hsq := FiniteBilinearModule.IsLagrangian.card_sq (A.coordinatePower (Fin 2)) hLag
      (hA.coordinatePower (Fin 2))
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod, natCard_zmultiples_two_two] at hsq
    omega
  have hnotIso : ¬ (A.coordinatePower (Fin 2)).IsIsotropic C₁ := by
    intro hIso
    rw [FiniteBilinearModule.isIsotropic_def] at hIso
    have hpair := hIso (![1, 0] : Fin 2 → ZMod 4) (AddSubgroup.mem_zmultiples _)
      (![1, 0] : Fin 2 → ZMod 4) (AddSubgroup.mem_zmultiples _)
    rw [FiniteBilinearModule.coordinatePower_pairing, Fin.sum_univ_two] at hpair
    change (FiniteBilinearModule.zmodStandard 4).pairing 1 1 +
      (FiniteBilinearModule.zmodStandard 4).pairing 0 0 = 0 at hpair
    rw [FiniteBilinearModule.pairing_zero_right, add_zero,
      FiniteBilinearModule.zmodStandard_pairing_eq_zero_iff, mul_one] at hpair
    exact (by decide : (1 : ZMod 4) ≠ 0) hpair
  have hsetC1 : (Set.toFinite (C₁ : Set (Fin 2 → ZMod 4))).toFinset =
      Finset.univ.filter (fun x : Fin 2 → ZMod 4 ↦ x 1 = 0) := by
    ext x
    simp [C₁, mem_zmultiples_one_zero_iff]
  have hcardC1 : Nat.card C₁ = 4 := by
    change Nat.card (C₁ : Set (Fin 2 → ZMod 4)) = 4
    rw [Nat.card_eq_card_finite_toFinset (Set.toFinite _), hsetC1]
    decide
  have hwC1 : ∀ w, (C₁ : Set (Fin 2 → A)).weightDistribution w =
      if w = 0 then 1 else if w = 1 then 3 else 0 := by
    intro w
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite _), hsetC1, Finset.filter_filter]
    rcases eq_or_ne w 0 with rfl | hw0
    · decide
    · rcases eq_or_ne w 1 with rfl | hw1
      · decide
      · rcases le_or_gt w 2 with hle2 | hgt2
        · have hw2 : w = 2 := by omega
          subst hw2
          decide
        · rw [Finset.card_eq_zero.mpr]
          · simp [hw0, hw1]
          · rw [Finset.filter_eq_empty_iff]
            intro x _
            have hle_x : hammingNorm x ≤ 2 := by
              simpa using (hammingNorm_le_card_fintype (x := x))
            omega
  have hd1 :
      ((A.coordinatePower (Fin 2)).orthogonalComplement C₁ : Set (Fin 2 → A)).weightDistribution 1 =
        3 := by
    have h := A.natCard_mul_weightDistribution_orthogonalComplement hA C₁ 1
    rw [hcardC1, Fintype.card_fin, Nat.card_zmod] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hwC1, krawtchouk_def] at h
    norm_num at h
    omega
  have hprod :
      Nat.card C₁ * Nat.card ((A.coordinatePower (Fin 2)).orthogonalComplement C₁) = 16 := by
    have hp := A.natCard_mul_natCard_orthogonalComplement hA C₁
    rw [Nat.card_zmod, Fintype.card_fin] at hp
    exact hp.trans (by norm_num)
  exact ⟨hnotLag, hnotIso, hd1, hprod⟩

/-- Sharpness witness for nondegeneracy: restricting `FiniteBilinearModule.zmodStandard 4` to
`2ℤ/4ℤ` produces a degenerate `2`-element finite bilinear module on which both alphabet character
orthogonality and the dual cardinality product fail. -/
theorem witness_degenerate_zmod_four_neg :
    let H : AddSubgroup (FiniteBilinearModule.zmodStandard 4) := AddSubgroup.zmultiples (2 : ZMod 4)
    let Adeg := (FiniteBilinearModule.zmodStandard 4).restrict H
    let b : Adeg := ⟨2, AddSubgroup.mem_zmultiples 2⟩
    let C : AddSubgroup (Fin 2 → Adeg) := ⊤
    ¬ Adeg.IsNondegenerate ∧
      b ≠ 0 ∧
      (∑ a : Adeg, expCircle (Adeg.pairing b a) ≠
        if b = 0 then (Nat.card Adeg : ℂ) else 0) ∧
      Nat.card C * Nat.card ((Adeg.coordinatePower (Fin 2)).orthogonalComplement C) ≠
        Nat.card Adeg ^ Fintype.card (Fin 2) := by
  intro H Adeg b C
  have hpair_zero : ∀ x y : Adeg, Adeg.pairing x y = 0 := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    change (FiniteBilinearModule.zmodStandard 4).pairing (m • (2 : ZMod 4)) (n • (2 : ZMod 4)) = 0
    rw [FiniteBilinearModule.zmodStandard_pairing_eq_zero_iff]
    have hmul : (m • (2 : ZMod 4)) * (n • (2 : ZMod 4)) =
        ((m * n : ℤ) • ((2 : ZMod 4) * 2)) := by
      simp only [zsmul_eq_mul, Int.cast_mul]
      ring
    rw [hmul, show (2 : ZMod 4) * 2 = 0 by decide, smul_zero]
  have hb0 : b ≠ 0 := by
    intro h
    exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg Subtype.val h)
  have hnotND : ¬ Adeg.IsNondegenerate := by
    intro hND
    exact hb0 (FiniteBilinearModule.IsNondegenerate.eq_zero_of_forall_pairing_eq_zero
      Adeg hND (hpair_zero b))
  have hcardAdeg : Nat.card Adeg = 2 := by
    change Nat.card (H : Set (ZMod 4)) = 2
    rw [Nat.card_eq_card_finite_toFinset (Set.toFinite _)]
    have hset : (Set.toFinite (H : Set (ZMod 4))).toFinset =
        Finset.univ.filter (fun x : ZMod 4 ↦ x = 0 ∨ x = 2) := by
      ext x
      simp [H, mem_zmultiples_two_zmodFour_iff]
    rw [hset]
    decide
  have hsum_ne :
      (∑ a : Adeg, expCircle (Adeg.pairing b a)) ≠
        if b = 0 then (Nat.card Adeg : ℂ) else 0 := by
    rw [ite_eq_right hb0, Finset.sum_congr rfl fun a _ ↦ by
      rw [hpair_zero b a, expCircle.map_zero_eq_one]]
    simp
  have hperp_top : (Adeg.coordinatePower (Fin 2)).orthogonalComplement C = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [(Adeg.coordinatePower (Fin 2)).mem_orthogonalComplement_iff]
    intro y _
    rw [FiniteBilinearModule.coordinatePower_pairing]
    simp [hpair_zero]
  have hcard_top : Nat.card (⊤ : AddSubgroup (Fin 2 → Adeg)) = 4 := by
    rw [Nat.card_congr (AddSubgroup.topEquiv.toEquiv), Nat.card_fun, Nat.card_fin, hcardAdeg]
    norm_num
  have hprod_ne :
      Nat.card C * Nat.card ((Adeg.coordinatePower (Fin 2)).orthogonalComplement C) ≠
        Nat.card Adeg ^ Fintype.card (Fin 2) := by
    rw [hperp_top]
    change Nat.card (⊤ : AddSubgroup (Fin 2 → Adeg)) *
      Nat.card (⊤ : AddSubgroup (Fin 2 → Adeg)) ≠ Nat.card Adeg ^ Fintype.card (Fin 2)
    rw [hcard_top, hcardAdeg, Fintype.card_fin]
    norm_num
  exact ⟨hnotND, hb0, hsum_ne, hprod_ne⟩

end InformationTheory
