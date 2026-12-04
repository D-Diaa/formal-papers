module

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Hamming

import Mathlib.Algebra.Field.ZMod

/-!
# Constacyclic Weight Preservation, Reciprocal Polynomials, and Euclidean Duality

Weight preservation, Euclidean dot-product adjointness, and generator-polynomial Euclidean duality
for constacyclic linear codes on `Fin n`, extending
`PaperLib.InformationTheory.Coding.ConstacyclicCode` and
`TauCeti.InformationTheory.Coding.EuclideanDual`:

1. **Hamming norm & dot-product adjointness**: Hamming-weight invariance of
   `TauCeti.constacyclicShift` and iterates `(TauCeti.constacyclicShiftEquiv R n c) ^ k` over any
   semiring `R`, coordinate-shift non-vanishing for nonzero words, dot-product duality
   `constacyclicShift R n c u ⬝ᵥ constacyclicShift R n c⁻¹ v = u ⬝ᵥ v` over any commutative
   semiring `R`, and invariance `IsConstacyclicCode c C ↔ IsConstacyclicCode c⁻¹ C⊥` under
   `Submodule.euclideanDual` over any field `F`.
2. **Reciprocal polynomials & generator-polynomial Euclidean duals**: explicit reciprocal formula
   `(X ^ n - C c).reverse = -C c * (X ^ n - C c⁻¹)`, nonzero constant evaluation and degree
   preservation for divisors of `X ^ n - C c`, reciprocal divisibility in `R[X]`, and exact
   Euclidean dual formulas for `TauCeti.cyclicCodeOfGenPoly n g` when `f * g = X ^ n - C c` or
   `g ∣ X ^ n - C c`, together with the repeated-root binomial specialization
   `(X ^ η - C a) ^ i ↦ (X ^ η - C a⁻¹) ^ (m - i)`.
3. **Concrete `[Nontrivial]` witnesses over `ZMod 5`**: self-dual negacyclic code of length `2`,
   non-self-dual `2`-constacyclic code of length `3` whose Euclidean dual is `3`-constacyclic and
   not `2`-constacyclic, and repeated-root length-`5` binomial-power duality.

All theorems are proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `hammingNorm_constacyclicShift`, `hammingNorm_constacyclicShiftEquiv_pow`,
  `exists_constacyclicShiftEquiv_pow_ne_zero`, `exists_mem_ne_zero_of_isConstacyclicCode`,
  `dotProduct_constacyclicShift_inv`, `isConstacyclicCode_iff_map_eq`,
  `isConstacyclicCode_euclideanDual`, `isConstacyclicCode_iff_euclideanDual`.
* `reverse_X_pow_sub_C`, `eval_zero_ne_zero_of_dvd_X_pow_sub_C`,
  `natDegree_reverse_of_dvd_X_pow_sub_C`, `reverse_reverse_of_dvd_X_pow_sub_C`,
  `reverse_dvd_X_pow_sub_C_inv`, `euclideanDual_cyclicCodeOfGenPoly_of_mul_eq_X_pow_sub_C`,
  `euclideanDual_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C`, `reverse_X_pow_sub_C_pow`,
  `euclideanDual_cyclicCodeOfGenPoly_binomial_pow`.
* `euclideanDual_X_sub_two_zmod_five`, `isSelfDual_X_sub_two_zmod_five`,
  `isConstacyclicCode_dual_X_sub_two_zmod_five`, `euclideanDual_X_sub_three_zmod_five`,
  `isConstacyclicCode_dual_X_sub_three_zmod_five`,
  `not_isConstacyclicCode_two_dual_X_sub_three_zmod_five`,
  `euclideanDual_X_sub_two_pow_two_zmod_five`.
-/

public section

open Finset Polynomial

namespace InformationTheory.Coding

open TauCeti

/-! ### Hamming norm invariance, dot-product adjointness, and Euclidean duality -/

section WeightAndAdjointness

/-- The right `c`-constacyclic shift preserves the Hamming norm on `Fin n → R` over any semiring
`R`. -/
theorem hammingNorm_constacyclicShift {R : Type*} [Semiring R] [DecidableEq R] (n : ℕ) (c : Rˣ)
    (v : Fin n → R) :
    hammingNorm (constacyclicShift R n c v) = hammingNorm v := by
  let f : Fin n → R → R := fun i r ↦ if (i : ℕ) = 0 then r * (c : R) else r
  have hf_inj : ∀ i : Fin n, Function.Injective (f i) := fun i r₁ r₂ hr ↦ by
    dsimp only [f] at hr
    split_ifs at hr with hi
    · simpa only [mul_assoc, Units.mul_inv, mul_one] using congrArg (· * ((c⁻¹ : Rˣ) : R)) hr
    · exact hr
  have hf_zero : ∀ i : Fin n, f i 0 = 0 := fun i ↦ by dsimp only [f]; split_ifs <;> simp
  have hfun : constacyclicShift R n c v = fun i ↦ f i ((v ∘ (cyclicShiftPerm n).symm) i) := by
    ext i; simp [f]
  rw [hfun, hammingNorm_comp f hf_inj hf_zero, Equiv.hammingNorm_comp]

/-- Every iterate `(constacyclicShiftEquiv R n c) ^ k` preserves the Hamming norm on
`Fin n → R`. -/
@[scoped simp]
theorem hammingNorm_constacyclicShiftEquiv_pow {R : Type*} [Semiring R] [DecidableEq R] (n : ℕ)
    (c : Rˣ) (k : ℕ) (v : Fin n → R) :
    hammingNorm (((constacyclicShiftEquiv R n c) ^ k) v) = hammingNorm v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change hammingNorm (constacyclicShift R n c (((constacyclicShiftEquiv R n c) ^ k) v)) = _
    rw [hammingNorm_constacyclicShift, ih]

private lemma cyclicShiftPerm_pow_val' {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    (((cyclicShiftPerm n) ^ k) j : ℕ) = ((j : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt j.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

/-- Every nonzero word `v : Fin n → R` can be `c`-constacyclic-shifted to be nonzero at any
prescribed coordinate `i : Fin n`. -/
theorem exists_constacyclicShiftEquiv_pow_ne_zero {R : Type*} [Semiring R] {n : ℕ}
    (v : Fin n → R) (hv : v ≠ 0) (c : Rˣ) (i : Fin n) :
    ∃ k : ℕ, (((constacyclicShiftEquiv R n c) ^ k) v) i ≠ 0 := by
  have : NeZero n := ⟨(Fin.pos i).ne'⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  let k : ℕ := (n - (j : ℕ)) + (i : ℕ)
  have hshift : ((cyclicShiftPerm n) ^ k) j = i := Fin.ext <| by
    rw [cyclicShiftPerm_pow_val']
    have hj_add : (j : ℕ) + k = n + (i : ℕ) := by
      have hj_lt : (j : ℕ) < n := j.2
      omega
    rw [hj_add, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
  refine ⟨k, fun h0 ↦ hj ?_⟩
  have hpow : (((constacyclicShiftEquiv R n c) ^ k) v) (((cyclicShiftPerm n) ^ k) j) = 0 := by
    rwa [hshift]
  rw [constacyclicShiftEquiv_pow_apply_shift] at hpow
  calc
    v j = (v j * ((c ^ (((j : ℕ) + k) / n) : Rˣ) : R)) *
        (((c ^ (((j : ℕ) + k) / n))⁻¹ : Rˣ) : R) := by
      rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = 0 := by rw [hpow, zero_mul]

/-- Every nonzero `c`-constacyclic code over any semiring `R` contains a codeword that is nonzero
at any prescribed coordinate `i : Fin n`. -/
theorem exists_mem_ne_zero_of_isConstacyclicCode {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ}
    {C : LinearCode R (Fin n)} (hC : IsConstacyclicCode c C) (hCne : C ≠ ⊥) (i : Fin n) :
    ∃ v ∈ C, v i ≠ 0 := by
  have hne : ∃ w ∈ C, w ≠ 0 := by
    by_contra h
    push Not at h
    exact hCne (eq_bot_iff.mpr fun w hw ↦ by rw [Submodule.mem_bot]; exact h w hw)
  obtain ⟨w, hw, hw0⟩ := hne
  obtain ⟨k, hk⟩ := exists_constacyclicShiftEquiv_pow_ne_zero w hw0 c i
  exact ⟨((constacyclicShiftEquiv R n c) ^ k) w, hC.isQuasiTwistedCode k w hw, hk⟩

/-- Over any commutative semiring `R`, `constacyclicShift R n c` and `constacyclicShift R n c⁻¹`
preserve the Euclidean dot product on `Fin n → R`. -/
@[scoped simp]
theorem dotProduct_constacyclicShift_inv {R : Type*} [CommSemiring R] (n : ℕ) (c : Rˣ)
    (u v : Fin n → R) :
    constacyclicShift R n c u ⬝ᵥ constacyclicShift R n c⁻¹ v = u ⬝ᵥ v := by
  simp only [dotProduct, constacyclicShift_apply]
  rw [← Equiv.sum_comp (cyclicShiftPerm n).symm (fun j ↦ u j * v j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [mul_assoc, ← mul_assoc (c : R), mul_comm (c : R), mul_assoc _ (c : R),
      Units.mul_inv, mul_one]
  · rfl

/-- Over a field `F`, a linear code `C : LinearCode F (Fin n)` is `c`-constacyclic if and only
if `C.map (constacyclicShift F n c) = C`. -/
theorem isConstacyclicCode_iff_map_eq {F : Type*} [Field F] {n : ℕ} {c : Fˣ}
    {C : LinearCode F (Fin n)} :
    IsConstacyclicCode c C ↔ C.map (constacyclicShift F n c) = C := by
  refine ⟨fun hC ↦ Submodule.eq_of_le_of_finrank_eq (isConstacyclicCode_iff_map_le.mp hC) ?_,
    fun h ↦ isConstacyclicCode_iff_map_le.mpr h.le⟩
  have hinj : Function.Injective (constacyclicShift F n c) :=
    (constacyclicShiftEquiv F n c).injective
  exact (Submodule.equivMapOfInjective (constacyclicShift F n c) hinj C).symm.finrank_eq

/-- Over a field `F`, the Euclidean dual of a `c`-constacyclic code is `c⁻¹`-constacyclic. -/
theorem isConstacyclicCode_euclideanDual {F : Type*} [Field F] {n : ℕ} {c : Fˣ}
    {C : LinearCode F (Fin n)} (hC : IsConstacyclicCode c C) :
    IsConstacyclicCode c⁻¹ (Submodule.euclideanDual C) := by
  have hmap : C.map (constacyclicShift F n c) = C := isConstacyclicCode_iff_map_eq.mp hC
  intro y hy
  rw [Submodule.mem_euclideanDual] at hy ⊢
  intro x hx
  rw [← hmap, Submodule.mem_map] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  rw [dotProduct_constacyclicShift_inv]
  exact hy u hu

/-- Over a field `F`, a linear code `C` is `c`-constacyclic if and only if
`Submodule.euclideanDual C` is `c⁻¹`-constacyclic. -/
theorem isConstacyclicCode_iff_euclideanDual {F : Type*} [Field F] {n : ℕ} {c : Fˣ}
    {C : LinearCode F (Fin n)} :
    IsConstacyclicCode c C ↔ IsConstacyclicCode c⁻¹ (Submodule.euclideanDual C) := by
  refine ⟨isConstacyclicCode_euclideanDual, fun h ↦ ?_⟩
  have h' := isConstacyclicCode_euclideanDual h
  rwa [inv_inv, Submodule.euclideanDual_euclideanDual] at h'

end WeightAndAdjointness

/-! ### Reciprocal polynomials and generator-polynomial Euclidean duals -/

section ReciprocalAndDuality

/-- Over any commutative ring `R`, `(X ^ n - C (c : R)).reverse = -C (c : R) * (X ^ n - C c⁻¹)`.
-/
theorem reverse_X_pow_sub_C {R : Type*} [CommRing R] (n : ℕ) (c : Rˣ) :
    (X ^ n - C (c : R)).reverse = -C (c : R) * (X ^ n - C ((c⁻¹ : Rˣ) : R)) := by
  nontriviality R
  have hsub : (X ^ n - C (c : R)) = X ^ n + C (-(c : R)) := by rw [map_neg, sub_eq_add_neg]
  have hrev_pow : (X ^ n : R[X]).reverse = 1 := by
    rw [← one_mul (X ^ n : R[X]), reverse_mul_X_pow, ← C_1, reverse_C, C_1]
  rw [hsub, reverse_add_C, hrev_pow, natDegree_X_pow, map_neg, mul_sub, neg_mul, neg_mul,
    sub_neg_eq_add, ← map_mul, Units.mul_inv, C_1, add_comm]

/-- Every divisor `f ∣ X ^ n - C (c : R)` over a nontrivial commutative ring (`n ≠ 0`) has
`f.eval 0 ≠ 0`. -/
theorem eval_zero_ne_zero_of_dvd_X_pow_sub_C {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [NeZero n] {c : Rˣ} {f : R[X]} (hf : f ∣ X ^ n - C (c : R)) :
    f.eval 0 ≠ 0 := by
  obtain ⟨g, hg⟩ := hf
  intro h0
  have hev := congrArg (eval 0) hg
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_mul, h0, zero_mul,
    zero_pow (NeZero.ne n), zero_sub] at hev
  exact Units.ne_zero c (neg_eq_zero.mp hev)

/-- Every divisor `f ∣ X ^ n - C (c : R)` over a nontrivial commutative ring (`n ≠ 0`) satisfies
`f.reverse.natDegree = f.natDegree`. -/
theorem natDegree_reverse_of_dvd_X_pow_sub_C {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [NeZero n] {c : Rˣ} {f : R[X]} (hf : f ∣ X ^ n - C (c : R)) :
    f.reverse.natDegree = f.natDegree := by
  have hc0 : f.coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using eval_zero_ne_zero_of_dvd_X_pow_sub_C hf
  rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0),
    Nat.sub_zero]

/-- Double reversal recovers any divisor `f ∣ X ^ n - C (c : R)` over a nontrivial commutative
ring (`n ≠ 0`). -/
theorem reverse_reverse_of_dvd_X_pow_sub_C {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [NeZero n] {c : Rˣ} {f : R[X]} (hf : f ∣ X ^ n - C (c : R)) :
    f.reverse.reverse = f := by
  ext k
  rw [coeff_reverse, coeff_reverse, natDegree_reverse_of_dvd_X_pow_sub_C hf, revAt_invol]

/-- Over an integral domain `R`, if `f * g = X ^ n - C (c : R)`, then
`f.reverse ∣ X ^ n - C ((c⁻¹ : Rˣ) : R)`. -/
theorem reverse_dvd_X_pow_sub_C_inv {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {c : Rˣ}
    {f g : R[X]} (hfg : f * g = X ^ n - C (c : R)) :
    f.reverse ∣ X ^ n - C ((c⁻¹ : Rˣ) : R) := by
  refine ⟨-C ((c⁻¹ : Rˣ) : R) * g.reverse, Eq.symm ?_⟩
  calc
    f.reverse * (-C ((c⁻¹ : Rˣ) : R) * g.reverse) =
        -C ((c⁻¹ : Rˣ) : R) * (f * g).reverse := by
      rw [reverse_mul_of_domain]; ring
    _ = -C ((c⁻¹ : Rˣ) : R) * (-C (c : R) * (X ^ n - C ((c⁻¹ : Rˣ) : R))) := by
      rw [hfg, reverse_X_pow_sub_C]
    _ = C (((c⁻¹ : Rˣ) : R) * (c : R)) * (X ^ n - C ((c⁻¹ : Rˣ) : R)) := by
      rw [← mul_assoc, neg_mul_neg, ← map_mul]
    _ = X ^ n - C ((c⁻¹ : Rˣ) : R) := by rw [Units.inv_mul, C_1, one_mul]

private lemma reflect_eq_reverse_mul_X_pow {R : Type*} [Semiring R] {N : ℕ} {p : R[X]}
    (hp : p.natDegree ≤ N) :
    Polynomial.reflect N p = p.reverse * X ^ (N - p.natDegree) := by
  ext m
  rw [coeff_reflect, coeff_mul_X_pow']
  split_ifs with hm
  · rw [coeff_reverse]
    by_cases hmN : m ≤ N
    · rw [revAt_le hmN, revAt_le (by omega)]; congr 1; omega
    · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hmN), revAt_eq_self_of_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · have hmN : m ≤ N := by omega
    rw [revAt_le hmN, coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma coeff_mul_reflect_eq_dotProduct {R : Type*} [CommSemiring R] {n : ℕ} [NeZero n]
    (x y : Fin n → R) :
    (codewordToPoly x * Polynomial.reflect (n - 1) (codewordToPoly y)).coeff (n - 1) =
      x ⬝ᵥ y := by
  have hsucc : (n - 1).succ = n := Nat.succ_pred_eq_of_pos (NeZero.pos n)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (codewordToPoly x).coeff i *
      (Polynomial.reflect (n - 1) (codewordToPoly y)).coeff j),
    hsucc, dotProduct, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrev : revAt (n - 1) (n - 1 - (i : ℕ)) = (i : ℕ) := by
    rw [revAt_le (Nat.sub_le _ _)]; omega
  rw [coeff_codewordToPoly, coeff_reflect, hrev, coeff_codewordToPoly]

/-- **Euclidean dual of a generator-polynomial constacyclic code**: over a field `F` (`n ≠ 0`),
if `f * g = X ^ n - C (c : F)`, then
`Submodule.euclideanDual (cyclicCodeOfGenPoly n g) = cyclicCodeOfGenPoly n f.reverse`. -/
theorem euclideanDual_cyclicCodeOfGenPoly_of_mul_eq_X_pow_sub_C {F : Type*} [Field F] {n : ℕ}
    [NeZero n] {c : Fˣ} {f g : F[X]} (hfg : f * g = X ^ n - C (c : F)) :
    Submodule.euclideanDual (cyclicCodeOfGenPoly n g) = cyclicCodeOfGenPoly n f.reverse := by
  have hpos : 0 < n := NeZero.pos n
  have hf_dvd : f ∣ X ^ n - C (c : F) := ⟨g, hfg.symm⟩
  have hg_dvd : g ∣ X ^ n - C (c : F) := ⟨f, by rw [← hfg, mul_comm]⟩
  have hf0 : f ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hf_dvd
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hg_dvd
  have hfrev_dvd : f.reverse ∣ X ^ n - C ((c⁻¹ : Fˣ) : F) := reverse_dvd_X_pow_sub_C_inv hfg
  have hle : cyclicCodeOfGenPoly n f.reverse ≤
      Submodule.euclideanDual (cyclicCodeOfGenPoly n g) := by
    intro y hy
    rw [Submodule.mem_euclideanDual]
    intro x hx
    rw [← coeff_mul_reflect_eq_dotProduct x y]
    obtain ⟨q₁, hq₁⟩ := mem_cyclicCodeOfGenPoly.mp hx
    obtain ⟨q₂, hq₂⟩ := mem_cyclicCodeOfGenPoly.mp hy
    set a := codewordToPoly x
    set b := codewordToPoly y
    have ha_deg : a.natDegree ≤ n - 1 := Nat.le_sub_one_of_lt (natDegree_codewordToPoly_lt x)
    have hb_deg : b.natDegree ≤ n - 1 := Nat.le_sub_one_of_lt (natDegree_codewordToPoly_lt y)
    have href := reflect_eq_reverse_mul_X_pow hb_deg
    have hbrev : b.reverse = f * q₂.reverse := by
      rw [hq₂, reverse_mul_of_domain, reverse_reverse_of_dvd_X_pow_sub_C hf_dvd]
    obtain ⟨r, hr⟩ : (X ^ n - C (c : F) : F[X]) ∣ a * Polynomial.reflect (n - 1) b :=
      ⟨q₁ * q₂.reverse * X ^ (n - 1 - b.natDegree), by rw [hq₁, href, hbrev, ← hfg]; ring⟩
    rw [hr]
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hXn0 : (X ^ n - C (c : F) : F[X]) ≠ 0 :=
        (monic_X_pow_sub_C (c : F) (NeZero.ne n)).ne_zero
      have hXn_deg : (X ^ n - C (c : F) : F[X]).natDegree = n :=
        natDegree_X_pow_sub_C (n := n) (a := (c : F))
      have hab_ne : a * Polynomial.reflect (n - 1) b ≠ 0 := hr ▸ mul_ne_zero hXn0 hr0
      have hbref_deg : (Polynomial.reflect (n - 1) b).natDegree ≤ n - 1 := by
        rw [href]
        calc
          (b.reverse * X ^ (n - 1 - b.natDegree)).natDegree
              ≤ b.reverse.natDegree + (X ^ (n - 1 - b.natDegree) : F[X]).natDegree :=
            natDegree_mul_le
          _ ≤ b.natDegree + (n - 1 - b.natDegree) :=
            Nat.add_le_add (reverse_natDegree_le b) (natDegree_X_pow_le _)
          _ = n - 1 := Nat.add_sub_cancel' hb_deg
      have hr_bound : n + r.natDegree ≤ (n - 1) + (n - 1) := by
        calc
          n + r.natDegree = ((X ^ n - C (c : F)) * r).natDegree := by
            rw [natDegree_mul hXn0 hr0, hXn_deg]
          _ = a.natDegree + (Polynomial.reflect (n - 1) b).natDegree := by
            rw [← hr, natDegree_mul (left_ne_zero_of_mul hab_ne) (right_ne_zero_of_mul hab_ne)]
          _ ≤ (n - 1) + (n - 1) := Nat.add_le_add ha_deg hbref_deg
      have hr_lt : r.natDegree < n - 1 := by omega
      have hnot_le : ¬ n ≤ n - 1 := by omega
      rw [sub_mul, coeff_sub, coeff_X_pow_mul', coeff_C_mul]
      simp [hnot_le, coeff_eq_zero_of_natDegree_lt hr_lt]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hsum_deg : f.natDegree + g.natDegree = n := by
    rw [← natDegree_mul hf0 hg0, hfg, natDegree_X_pow_sub_C (n := n) (a := (c : F))]
  have hdual_dim := Submodule.finrank_add_finrank_euclideanDual (cyclicCodeOfGenPoly n g)
  rw [finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg_dvd, Fintype.card_fin] at hdual_dim
  rw [finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hfrev_dvd,
    natDegree_reverse_of_dvd_X_pow_sub_C hf_dvd]
  omega

/-- Over a field `F` (`n ≠ 0`), for `g ∣ X ^ n - C (c : F)`, the Euclidean dual of
`cyclicCodeOfGenPoly n g` equals `cyclicCodeOfGenPoly n ((X ^ n - C (c : F)) / g).reverse`. -/
theorem euclideanDual_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C {F : Type*} [Field F] {n : ℕ}
    [NeZero n] {c : Fˣ} {g : F[X]} (hg : g ∣ X ^ n - C (c : F)) :
    Submodule.euclideanDual (cyclicCodeOfGenPoly n g) =
      cyclicCodeOfGenPoly n ((X ^ n - C (c : F)) / g).reverse :=
  euclideanDual_cyclicCodeOfGenPoly_of_mul_eq_X_pow_sub_C
    (by rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_C hg) hg)

/-- Reciprocal formula for binomial powers over a field `F`: for `a ≠ 0`,
`((X ^ η - C a) ^ k).reverse = C ((-a) ^ k) * (X ^ η - C a⁻¹) ^ k`. -/
theorem reverse_X_pow_sub_C_pow {F : Type*} [Field F] (η k : ℕ) {a : F} (ha : a ≠ 0) :
    ((X ^ η - C a) ^ k).reverse = C ((-a) ^ k) * (X ^ η - C a⁻¹) ^ k := by
  let u : Fˣ := Units.mk0 a ha
  have hbase : (X ^ η - C a).reverse = C (-a) * (X ^ η - C a⁻¹) := by
    have hrev := reverse_X_pow_sub_C η u
    simpa only [u, Units.val_mk0, Units.val_inv_eq_inv_val, map_neg] using hrev
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one, ← C_1, reverse_C, C_1]
  | succ k ih =>
    rw [pow_succ, reverse_mul_of_domain, ih, hbase, pow_succ (-a), pow_succ (X ^ η - C a⁻¹),
      map_mul]
    ring

/-- **Repeated-root binomial constacyclic duality**: over a field `F` (`n ≠ 0`), if
`(X ^ η - C a) ^ m = X ^ n - C (c : F)` and `i ≤ m`, then
`Submodule.euclideanDual (cyclicCodeOfGenPoly n ((X ^ η - C a) ^ i)) =`
`cyclicCodeOfGenPoly n ((X ^ η - C a⁻¹) ^ (m - i))`. -/
theorem euclideanDual_cyclicCodeOfGenPoly_binomial_pow {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {c : Fˣ} {η m i : ℕ} {a : F} (hm : (X ^ η - C a) ^ m = X ^ n - C (c : F)) (hi : i ≤ m) :
    Submodule.euclideanDual (cyclicCodeOfGenPoly n ((X ^ η - C a) ^ i)) =
      cyclicCodeOfGenPoly n ((X ^ η - C a⁻¹) ^ (m - i)) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    have hdeg := congrArg natDegree hm
    rw [pow_zero, natDegree_one, natDegree_X_pow_sub_C (n := n) (a := (c : F))] at hdeg
    exact NeZero.ne n hdeg.symm
  have hη0 : η ≠ 0 := by
    rintro rfl
    have hdeg := congrArg natDegree hm
    rw [pow_zero, ← C_1, ← map_sub, ← map_pow, natDegree_C,
      natDegree_X_pow_sub_C (n := n) (a := (c : F))] at hdeg
    exact NeZero.ne n hdeg.symm
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hev := congrArg (eval 0) hm
    simp only [eval_pow, eval_sub, eval_X, eval_C, zero_pow hη0, zero_sub, neg_zero,
      zero_pow hm0, zero_pow (NeZero.ne n)] at hev
    exact Units.ne_zero c (neg_eq_zero.mp hev.symm)
  have hmul : (X ^ η - C a) ^ (m - i) * (X ^ η - C a) ^ i = X ^ n - C (c : F) := by
    rw [← pow_add, Nat.sub_add_cancel hi, hm]
  rw [euclideanDual_cyclicCodeOfGenPoly_of_mul_eq_X_pow_sub_C hmul,
    reverse_X_pow_sub_C_pow η (m - i) ha0]
  let u : Fˣ := Units.mk0 ((-a) ^ (m - i)) (pow_ne_zero _ (neg_ne_zero.mpr ha0))
  exact cyclicCodeOfGenPoly_C_mul_unit n u ((X ^ η - C a⁻¹) ^ (m - i))

end ReciprocalAndDuality

/-! ### Concrete `[Nontrivial]` witnesses over `ZMod 5` -/

section ConcreteWitnesses

local instance instFactPrimeFiveDual : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma reverse_X_eq_one {R : Type*} [Ring R] : (X : R[X]).reverse = 1 := by
  rw [← one_mul (X : R[X]), reverse_mul_X, ← C_1, reverse_C, C_1]

private lemma five_eq_zero_zmod5 : (5 : (ZMod 5)[X]) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg C (by decide : (5 : ZMod 5) = 0)

private lemma natDegree_monic_quad {R : Type*} [Semiring R] [Nontrivial R] (b c : R) :
    (X ^ 2 + C b * X + C c).natDegree = 2 := by
  have h1 : (C b * X + C c : R[X]).natDegree ≤ 1 :=
    le_trans (natDegree_add_le _ _)
      (max_le (le_trans (natDegree_C_mul_le b X) (by simp)) (by simp))
  have hdeg : (C b * X + C c : R[X]).natDegree < (X ^ 2 : R[X]).natDegree := by
    rw [natDegree_X_pow]; omega
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hdeg, natDegree_X_pow]

private lemma codewordToPoly_fin3 {F : Type*} [Semiring F] (c₀ c₁ c₂ : F) :
    codewordToPoly (![c₀, c₁, c₂] : Fin 3 → F) = C c₀ + C c₁ * X + C c₂ * X ^ 2 := by
  rw [codewordToPoly_def]
  change ∑ i : Fin 3, monomial (i : ℕ) ((![c₀, c₁, c₂] : Fin 3 → F) i) = _
  rw [Fin.sum_univ_three]; simp [← C_mul_X_pow_eq_monomial, add_assoc]

private lemma mul_zmod_five_deg3 :
    (X ^ 2 + C (3 : ZMod 5) * X + C (4 : ZMod 5)) * (X - C (3 : ZMod 5)) =
      X ^ 3 - C (twoUnitZModFive : ZMod 5) := by
  rw [coe_twoUnitZModFive]; simp only [C_ofNat]
  calc
    (X ^ 2 + (3 : (ZMod 5)[X]) * X + 4) * (X - 3)
        = X ^ 3 - (2 : (ZMod 5)[X]) - (5 : (ZMod 5)[X]) * X - (5 : (ZMod 5)[X]) * 2 := by ring
    _ = X ^ 3 - (2 : (ZMod 5)[X]) := by rw [five_eq_zero_zmod5, zero_mul, zero_mul, sub_zero,
        sub_zero]

/-- Euclidean dual of the length-`2` `4`-constacyclic code `cyclicCodeOfGenPoly 2 (X - C 2)` over
`ZMod 5` equals `cyclicCodeOfGenPoly 2 (X + C 3)`. -/
theorem euclideanDual_X_sub_two_zmod_five :
    Submodule.euclideanDual (cyclicCodeOfGenPoly 2 (X - C (2 : ZMod 5))) =
      cyclicCodeOfGenPoly 2 (X + C (3 : ZMod 5)) := by
  have hmul : (X + C (2 : ZMod 5)) * (X - C (2 : ZMod 5)) =
      X ^ 2 - C (fourUnitZModFive : ZMod 5) := by
    rw [coe_fourUnitZModFive]
    have h24 : C (2 : ZMod 5) * C (2 : ZMod 5) = C (4 : ZMod 5) := by
      rw [← map_mul]; exact congrArg C (by decide : (2 : ZMod 5) * 2 = 4)
    calc
      (X + C (2 : ZMod 5)) * (X - C (2 : ZMod 5)) = X ^ 2 - C (2 : ZMod 5) * C (2 : ZMod 5) := by
        ring
      _ = X ^ 2 - C (4 : ZMod 5) := by rw [h24]
  have hrev :
      (X + C (2 : ZMod 5)).reverse = C (twoUnitZModFive : ZMod 5) * (X + C (3 : ZMod 5)) := by
    have h23 : C (2 : ZMod 5) * C (3 : ZMod 5) = C (1 : ZMod 5) := by
      rw [← map_mul]; exact congrArg C (by decide : (2 : ZMod 5) * 3 = 1)
    rw [add_comm X (C (2 : ZMod 5)), reverse_C_add, natDegree_X, pow_one, reverse_X_eq_one,
      coe_twoUnitZModFive, mul_add, h23, C_1, add_comm]
  rw [euclideanDual_cyclicCodeOfGenPoly_of_mul_eq_X_pow_sub_C hmul, hrev,
    cyclicCodeOfGenPoly_C_mul_unit]

/-- Self-duality witness: `cyclicCodeOfGenPoly 2 (X - C 2)` over `ZMod 5` is Euclidean self-dual.
-/
theorem isSelfDual_X_sub_two_zmod_five :
    Submodule.IsSelfDual (cyclicCodeOfGenPoly 2 (X - C (2 : ZMod 5))) := by
  rw [Submodule.isSelfDual_iff, euclideanDual_X_sub_two_zmod_five]
  have hneg : (3 : ZMod 5) = -(2 : ZMod 5) := by decide
  rw [hneg, map_neg, ← sub_eq_add_neg]

/-- Positive duality witness: the Euclidean dual of `cyclicCodeOfGenPoly 2 (X - C 2)` over
`ZMod 5` is `fourUnitZModFive⁻¹`-constacyclic (and `fourUnitZModFive⁻¹ = fourUnitZModFive`). -/
theorem isConstacyclicCode_dual_X_sub_two_zmod_five :
    IsConstacyclicCode fourUnitZModFive⁻¹
      (Submodule.euclideanDual (cyclicCodeOfGenPoly 2 (X - C (2 : ZMod 5)))) :=
  isConstacyclicCode_euclideanDual isConstacyclicCode_genPoly_X_sub_two_zmod_five

/-- Asymmetric (`c ≠ c⁻¹`) duality witness over `ZMod 5`: at length `3`, the Euclidean dual of the
`2`-constacyclic code `cyclicCodeOfGenPoly 3 (X - C 3)` equals
`cyclicCodeOfGenPoly 3 (X ^ 2 + C 2 * X + C 4)`. -/
theorem euclideanDual_X_sub_three_zmod_five :
    Submodule.euclideanDual (cyclicCodeOfGenPoly 3 (X - C (3 : ZMod 5))) =
      cyclicCodeOfGenPoly 3 (X ^ 2 + C (2 : ZMod 5) * X + C (4 : ZMod 5)) := by
  have hlin : (X ^ 2 + C (3 : ZMod 5) * X : (ZMod 5)[X]).natDegree = 2 := by
    simpa only [map_zero, add_zero] using natDegree_monic_quad (3 : ZMod 5) 0
  have hrev_lin : (X ^ 2 + C (3 : ZMod 5) * X).reverse = C (3 : ZMod 5) * X + 1 := by
    rw [show X ^ 2 + C (3 : ZMod 5) * X = X * (X + C (3 : ZMod 5)) by ring, reverse_X_mul,
      add_comm X (C (3 : ZMod 5)), reverse_C_add, natDegree_X, pow_one, reverse_X_eq_one]
  have h41 : C (4 : ZMod 5) * X ^ 2 + (C (3 : ZMod 5) * X + C (1 : ZMod 5)) =
      C (4 : ZMod 5) * (X ^ 2 + C (2 : ZMod 5) * X + C (4 : ZMod 5)) := by
    simp only [C_ofNat, C_1]
    calc
      (4 : (ZMod 5)[X]) * X ^ 2 + (3 * X + 1)
          = 4 * (X ^ 2 + 2 * X + 4) - (5 : (ZMod 5)[X]) * X - (5 : (ZMod 5)[X]) * 3 := by ring
      _ = (4 : (ZMod 5)[X]) * (X ^ 2 + 2 * X + 4) := by
        rw [five_eq_zero_zmod5, zero_mul, zero_mul, sub_zero, sub_zero]
  have hrev : (X ^ 2 + C (3 : ZMod 5) * X + C (4 : ZMod 5)).reverse =
      C (fourUnitZModFive : ZMod 5) * (X ^ 2 + C (2 : ZMod 5) * X + C (4 : ZMod 5)) := by
    rw [reverse_add_C, hlin, hrev_lin, coe_fourUnitZModFive, add_comm, ← C_1, h41]
  rw [euclideanDual_cyclicCodeOfGenPoly_of_mul_eq_X_pow_sub_C mul_zmod_five_deg3, hrev,
    cyclicCodeOfGenPoly_C_mul_unit]

/-- Positive witness: the Euclidean dual of `cyclicCodeOfGenPoly 3 (X - C 3)` over `ZMod 5` is
`twoUnitZModFive⁻¹`-constacyclic. -/
theorem isConstacyclicCode_dual_X_sub_three_zmod_five :
    IsConstacyclicCode twoUnitZModFive⁻¹
      (Submodule.euclideanDual (cyclicCodeOfGenPoly 3 (X - C (3 : ZMod 5)))) :=
  isConstacyclicCode_euclideanDual
    (isConstacyclicCode_cyclicCodeOfGenPoly ⟨_, mul_zmod_five_deg3.symm.trans (mul_comm _ _)⟩)

/-- Separation witness: the Euclidean dual of `cyclicCodeOfGenPoly 3 (X - C 3)` over `ZMod 5` is
not `twoUnitZModFive`-constacyclic (`2 ≠ 2⁻¹ = 3`). -/
theorem not_isConstacyclicCode_two_dual_X_sub_three_zmod_five :
    ¬ IsConstacyclicCode twoUnitZModFive
      (Submodule.euclideanDual (cyclicCodeOfGenPoly 3 (X - C (3 : ZMod 5)))) := by
  rw [euclideanDual_X_sub_three_zmod_five]
  intro hconst
  let v : Fin 3 → ZMod 5 := ![4, 2, 1]
  have hv : v ∈ cyclicCodeOfGenPoly 3 (X ^ 2 + C (2 : ZMod 5) * X + C (4 : ZMod 5)) := by
    rw [mem_cyclicCodeOfGenPoly, codewordToPoly_fin3]; simp [add_comm, add_left_comm]
  have hshift := hconst v hv
  have hshift_eq : constacyclicShift (ZMod 5) 3 twoUnitZModFive v = ![2, 4, 2] := by
    ext i
    refine Fin.cases (by rw [constacyclicShift_apply_zero, coe_twoUnitZModFive]; decide)
      (fun j ↦ Fin.cases
        (by simpa [v] using constacyclicShift_apply_succ twoUnitZModFive v (0 : Fin 2))
        (fun k ↦ by
          rw [Fin.eq_zero k]
          simpa [v] using constacyclicShift_apply_succ twoUnitZModFive v (1 : Fin 2))
        j) i
  rw [mem_cyclicCodeOfGenPoly, hshift_eq, codewordToPoly_fin3] at hshift
  have hrem : C (2 : ZMod 5) * (X ^ 2 + C (2 : ZMod 5) * X + C (4 : ZMod 5)) -
      (C (2 : ZMod 5) + C (4 : ZMod 5) * X + C (2 : ZMod 5) * X ^ 2) = C (1 : ZMod 5) := by
    simp only [C_ofNat, C_1]
    have h61 : (6 : (ZMod 5)[X]) = 1 := by
      simpa only [map_ofNat, map_one] using congrArg C (by decide : (6 : ZMod 5) = 1)
    calc
      (2 : (ZMod 5)[X]) * (X ^ 2 + 2 * X + 4) - (2 + 4 * X + 2 * X ^ 2) = 6 := by ring
      _ = 1 := h61
  have hdvd : X ^ 2 + C (2 : ZMod 5) * X + C (4 : ZMod 5) ∣ C (1 : ZMod 5) :=
    hrem ▸ dvd_sub (dvd_mul_left _ _) hshift
  have hdeg := natDegree_le_of_dvd (by simpa only [C_1] using hdvd) one_ne_zero
  rw [natDegree_monic_quad (2 : ZMod 5) 4, natDegree_one] at hdeg
  omega

/-- Repeated-root binomial duality witness over `ZMod 5`: at length `5`, the Euclidean dual of
`cyclicCodeOfGenPoly 5 ((X - C 2) ^ 2)` equals `cyclicCodeOfGenPoly 5 ((X - C 3) ^ 3)`. -/
theorem euclideanDual_X_sub_two_pow_two_zmod_five :
    Submodule.euclideanDual (cyclicCodeOfGenPoly 5 ((X - C (2 : ZMod 5)) ^ 2)) =
      cyclicCodeOfGenPoly 5 ((X - C (3 : ZMod 5)) ^ 3) := by
  have hm : (X ^ 1 - C (2 : ZMod 5)) ^ 5 = X ^ 5 - C (twoUnitZModFive : ZMod 5) := by
    rw [pow_one, coe_twoUnitZModFive]; simp only [C_ofNat]
    calc
      (X - (2 : (ZMod 5)[X])) ^ 5
          = X ^ 5 - 2 + (5 : (ZMod 5)[X]) *
              (-2 * X ^ 4 + 8 * X ^ 3 - 16 * X ^ 2 + 16 * X - 6) := by ring
      _ = X ^ 5 - (2 : (ZMod 5)[X]) := by rw [five_eq_zero_zmod5, zero_mul, add_zero]
  have hinv : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
  simpa only [pow_one, hinv] using
    euclideanDual_cyclicCodeOfGenPoly_binomial_pow hm (i := 2) (by decide : 2 ≤ 5)

end ConcreteWitnesses

end InformationTheory.Coding
