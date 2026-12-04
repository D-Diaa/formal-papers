/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Homfly.Parity
public import PaperLib.KnotTheory.JonesPolynomial.DegreeBounds

import PaperLib.KnotTheory.Homfly.DegreeBounds
import PaperLib.KnotTheory.Homfly.TorusLinks

/-!
# Extremal Monomial, Sharp Bennequin Bound, and Chirality of Positive Closed Braids

Characteristic-free Morton $a$-support bounds over `ℤ` and arbitrary commutative rings, together
with the bi-extremal monomial, exact maximum HOMFLY-PT $a$-exponent, sharpness of Morton's
Bennequin self-linking inequality, attainment of Morton's upper $z$-degree bound, chirality, and
unlink non-equivalence for closures of positive braid words and their mirror duals, all proved
unconditionally under standard Lean axioms.

## Main results

- `PaperLib.MarkovBraid.coeff_intReducedHomfly_eq_zero_of_lt`,
  `PaperLib.MarkovBraid.coeff_intReducedHomfly_eq_zero_of_gt`,
  `PaperLib.MarkovBraid.coeff_ringReducedHomfly_eq_zero_of_lt`,
  `PaperLib.MarkovBraid.coeff_ringReducedHomfly_eq_zero_of_gt`: characteristic-free Morton
  $a$-support bounds over `ℤ` and commutative rings `R`.
- `PaperLib.BraidWord.IsPositive.writhe_toBraid`,
  `PaperLib.BraidWord.IsPositive.selfLinking_toBraid`,
  `PaperLib.BraidWord.IsPositive.coeff_intReducedHomfly_toBraid_eq_zero_of_gt_a`,
  `PaperLib.BraidWord.IsPositive.coeff_ringReducedHomfly_toBraid_eq_zero_of_gt_a`,
  `PaperLib.BraidWord.IsPositive.coeff_reducedHomfly_toBraid_eq_zero_of_gt_a`,
  `PaperLib.BraidWord.IsPositive.coeff_intReducedHomfly_toBraid_eq_zero_of_lt_a`,
  `PaperLib.BraidWord.IsPositive.coeff_ringReducedHomfly_toBraid_eq_zero_of_lt_a`,
  `PaperLib.BraidWord.IsPositive.coeff_reducedHomfly_toBraid_eq_zero_of_lt_a`: writhe,
  self-linking number, and $a$-support bounds for positive braid words.
- `PaperLib.BraidWord.IsPositive.coeff_intReducedHomfly_toBraid_max`,
  `PaperLib.BraidWord.IsPositive.coeff_ringReducedHomfly_toBraid_max`,
  `PaperLib.BraidWord.IsPositive.coeff_reducedHomfly_toBraid_max`,
  `PaperLib.BraidWord.IsPositive.coeff_ringReducedHomfly_toBraid_max_a_ne_zero`,
  `PaperLib.BraidWord.IsPositive.coeff_intReducedHomfly_toBraid_max_a_ne_zero`: unit bi-extremal
  coefficient $[a^{n - \ell(w)} z^{\ell(w) - n}] P_R(n, \beta(w)) = 1$ over `ℤ`, commutative
  rings, and fields.
- `PaperLib.BraidWord.IsPositive.homflyMaxExp_toBraid`,
  `PaperLib.BraidWord.IsPositive.selfLinking_toBraid_eq_neg_homflyMaxExp_sub_one`,
  `PaperLib.BraidWord.IsPositive.selfLinking_le_of_markovEquiv`: exact maximum HOMFLY-PT
  $a$-exponent $n - \ell(w)$ in every characteristic and sharpness of Morton's Bennequin bound.
- `PaperLib.BraidWord.IsPositive.homflyZSlice_ringReducedHomfly_toBraid_ne_zero`,
  `PaperLib.BraidWord.IsPositive.homflyZSlice_intReducedHomfly_toBraid_ne_zero`,
  `PaperLib.BraidWord.IsPositive.homflyZSlice_reducedHomfly_toBraid_ne_zero`,
  `PaperLib.BraidWord.IsPositive.mem_homflyZSupport_ringReducedHomfly_toBraid`,
  `PaperLib.BraidWord.IsPositive.mem_homflyZSupport_intReducedHomfly_toBraid`,
  `PaperLib.BraidWord.IsPositive.homflyZSupport_ringReducedHomfly_toBraid_nonempty`,
  `PaperLib.BraidWord.IsPositive.max'_homflyZSupport_ringReducedHomfly_toBraid`: attainment of
  Morton's upper $z$-degree bound $\ell(w) - n$ over every nontrivial commutative ring.
- `PaperLib.BraidWord.IsPositive.not_isAmphicheiral_toBraid`,
  `PaperLib.BraidWord.IsPositive.not_markovEquiv_toBraid_mirror`,
  `PaperLib.BraidWord.IsPositive.not_markovEquiv_toBraid_unlink`,
  `PaperLib.BraidWord.IsPositive.homflyMinExp_toBraid_mirror`,
  `PaperLib.BraidWord.IsPositive.not_isAmphicheiral_toBraid_mirror`,
  `PaperLib.BraidWord.IsPositive.not_markovEquiv_toBraid_mirror_unlink`,
  `PaperLib.MarkovBraid.isAmphicheiral_one`, `PaperLib.BraidWord.isAmphicheiral_toBraid_nil`,
  `PaperLib.BraidWord.isAmphicheiral_toBraid_single_pos`,
  `PaperLib.BraidWord.exists_isPositive_lt_length_not_isAmphicheiral`: chirality and unlink
  non-equivalence of positive closed braids with $n < \ell(w)$, mirror-dual corollaries, and
  boundary sharpness witnesses at $\ell(w) \le n$.

## References

* H. R. Morton, *Seifert circles and knot polynomials*, Math. Proc. Cambridge Philos. Soc. 99
  (1986), no. 1, 107–109.
* D. Bennequin, *Entrelacements et équations de Pfaff*, Astérisque 107–108 (1983), 87–161.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics 175,
  Springer-Verlag, New York (1997), Chapters 1, 3, and 15.
* P. Freyd, D. Yetter, J. Hoste, W. B. R. Lickorish, K. Millett, and A. Ocneanu, *A new polynomial
  invariant of knots and links*, Bull. Amer. Math. Soc. 12 (1985), 239–246.
* V. F. R. Jones, *Hecke algebra representations of braid groups and link polynomials*, Ann. of
  Math. 126 (1987), 335–388, Sections 4–6.
* [C. Kassel, *Quantum groups*][Kassel1995] (1995), Graduate Texts in Mathematics 155,
  Springer-Verlag, New York, Ch. X, doi:10.1007/978-1-4612-0783-2, ISBN 0-387-94370-6, MR1321145.
-/

public noncomputable section

open scoped LaurentPolynomial

namespace PaperLib

/-! ### 1. Characteristic-free Morton $a$-support bounds over `ℤ` and commutative rings -/

namespace MarkovBraid

open TauCeti TauCeti.MarkovBraid KnotTheory _root_.LaurentPolynomial

/-- **Morton's lower $a$-support bound over `ℤ`**: every $a$-exponent $j < -w(\beta) - n$ (where
$\beta = (n, b)$ has $s(\beta) = n + 1$) has coefficient zero in `β.intReducedHomfly`. -/
theorem coeff_intReducedHomfly_eq_zero_of_lt (β : MarkovBraid) {j : ℤ}
    (hj : j < -PaperLib.MarkovBraid.writhe β - β.predStrands) :
    β.intReducedHomfly.coeff j = 0 := by
  ext k; apply Int.cast_injective (α := ℚ)
  have h0 := congrArg (fun p : ℚ[T;T⁻¹] ↦ p.coeff k)
    (PaperLib.MarkovBraid.coeff_reducedHomfly_eq_zero_of_lt ℚ β hj)
  rwa [← homflyMapRingHom_intReducedHomfly_rat, coeff_homflyMapRingHom,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0

/-- **Morton's upper $a$-support bound over `ℤ`**: every $a$-exponent $j > -w(\beta) + n$ (where
$\beta = (n, b)$ has $s(\beta) = n + 1$) has coefficient zero in `β.intReducedHomfly`. -/
theorem coeff_intReducedHomfly_eq_zero_of_gt (β : MarkovBraid) {j : ℤ}
    (hj : -PaperLib.MarkovBraid.writhe β + β.predStrands < j) :
    β.intReducedHomfly.coeff j = 0 := by
  ext k; apply Int.cast_injective (α := ℚ)
  have h0 := congrArg (fun p : ℚ[T;T⁻¹] ↦ p.coeff k)
    (PaperLib.MarkovBraid.coeff_reducedHomfly_eq_zero_of_gt ℚ β hj)
  rwa [← homflyMapRingHom_intReducedHomfly_rat, coeff_homflyMapRingHom,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0

/-- **Morton's lower $a$-support bound over any commutative ring `R`**. -/
theorem coeff_ringReducedHomfly_eq_zero_of_lt (R : Type*) [CommRing R] (β : MarkovBraid) {j : ℤ}
    (hj : j < -PaperLib.MarkovBraid.writhe β - β.predStrands) :
    (β.ringReducedHomfly R).coeff j = 0 := by
  ext k
  rw [ringReducedHomfly_def, coeff_homflyMapRingHom, coeff_intReducedHomfly_eq_zero_of_lt β hj,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]

/-- **Morton's upper $a$-support bound over any commutative ring `R`**. -/
theorem coeff_ringReducedHomfly_eq_zero_of_gt (R : Type*) [CommRing R] (β : MarkovBraid) {j : ℤ}
    (hj : -PaperLib.MarkovBraid.writhe β + β.predStrands < j) :
    (β.ringReducedHomfly R).coeff j = 0 := by
  ext k
  rw [ringReducedHomfly_def, coeff_homflyMapRingHom, coeff_intReducedHomfly_eq_zero_of_gt β hj,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply]

end MarkovBraid

/-! ### 2. Crossing writhe, self-linking number, and $a$-support bounds of positive braids -/

namespace BraidWord

open PaperLib.MarkovBraid
open TauCeti TauCeti.BraidWord BraidGroup KnotTheory _root_.LaurentPolynomial

/-- The Artin crossing writhe of the braid represented by a positive braid word equals its word
length. -/
theorem IsPositive.writhe_toBraid {n : ℕ} {w : BraidWord n} (hw : w.IsPositive) :
    PaperLib.BraidGroup.writhe w.toBraid = w.length := by
  rw [PaperLib.BraidGroup.writhe_def, ← w.writhe_closure, hw.writhe_closure]

/-- Bennequin's algebraic self-linking number of a positive braid word `w : BraidWord (n + 1)` on
`n + 1` strands equals `w.length - (n + 1)`. -/
theorem IsPositive.selfLinking_toBraid {n : ℕ} {w : BraidWord (n + 1)} (hw : w.IsPositive) :
    PaperLib.MarkovBraid.selfLinking ⟨n, w.toBraid⟩ = (w.length : ℤ) - (n + 1) := by
  rw [PaperLib.MarkovBraid.selfLinking_mk, IsPositive.writhe_toBraid hw]

/-- For a positive braid word `w : BraidWord (n + 1)` and any integer $j > n - \ell(w)$, the
$a^j$-coefficient of `TauCeti.MarkovBraid.intReducedHomfly ⟨n, w.toBraid⟩` vanishes. -/
theorem IsPositive.coeff_intReducedHomfly_toBraid_eq_zero_of_gt_a {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsPositive) {j : ℤ} (hj : (n : ℤ) - w.length < j) :
    (TauCeti.MarkovBraid.intReducedHomfly ⟨n, w.toBraid⟩).coeff j = 0 := by
  refine coeff_intReducedHomfly_eq_zero_of_gt ⟨n, w.toBraid⟩ ?_
  rw [PaperLib.MarkovBraid.writhe_mk, IsPositive.writhe_toBraid hw]
  change -(w.length : ℤ) + (n : ℤ) < j; omega

/-- For a positive braid word `w : BraidWord (n + 1)` and any commutative ring `R`, every
$a$-exponent $j > n - \ell(w)$ has coefficient zero in
`TauCeti.MarkovBraid.ringReducedHomfly R`. -/
theorem IsPositive.coeff_ringReducedHomfly_toBraid_eq_zero_of_gt_a (R : Type*) [CommRing R]
    {n : ℕ} {w : BraidWord (n + 1)} (hw : w.IsPositive) {j : ℤ} (hj : (n : ℤ) - w.length < j) :
    (TauCeti.MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩).coeff j = 0 := by
  refine coeff_ringReducedHomfly_eq_zero_of_gt R ⟨n, w.toBraid⟩ ?_
  rw [PaperLib.MarkovBraid.writhe_mk, IsPositive.writhe_toBraid hw]
  change -(w.length : ℤ) + (n : ℤ) < j; omega

/-- For a positive braid word `w : BraidWord (n + 1)` and any field `K`, every $a$-exponent
$j > n - \ell(w)$ has coefficient zero in `TauCeti.MarkovBraid.reducedHomfly K`. -/
theorem IsPositive.coeff_reducedHomfly_toBraid_eq_zero_of_gt_a (K : Type*) [Field K] {n : ℕ}
    {w : BraidWord (n + 1)} (hw : w.IsPositive) {j : ℤ} (hj : (n : ℤ) - w.length < j) :
    (TauCeti.MarkovBraid.reducedHomfly K ⟨n, w.toBraid⟩).coeff j = 0 := by
  rw [← TauCeti.MarkovBraid.ringReducedHomfly_eq_reducedHomfly]
  exact IsPositive.coeff_ringReducedHomfly_toBraid_eq_zero_of_gt_a K hw hj

/-- For a positive braid word `w : BraidWord (n + 1)` and any integer $j < -\ell(w) - n$, the
$a^j$-coefficient of `TauCeti.MarkovBraid.intReducedHomfly ⟨n, w.toBraid⟩` vanishes. -/
theorem IsPositive.coeff_intReducedHomfly_toBraid_eq_zero_of_lt_a {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsPositive) {j : ℤ} (hj : j < -(w.length : ℤ) - n) :
    (TauCeti.MarkovBraid.intReducedHomfly ⟨n, w.toBraid⟩).coeff j = 0 := by
  refine coeff_intReducedHomfly_eq_zero_of_lt ⟨n, w.toBraid⟩ ?_
  rwa [PaperLib.MarkovBraid.writhe_mk, IsPositive.writhe_toBraid hw]

/-- For a positive braid word `w : BraidWord (n + 1)` and any commutative ring `R`, every
$a$-exponent $j < -\ell(w) - n$ has coefficient zero in
`TauCeti.MarkovBraid.ringReducedHomfly R`. -/
theorem IsPositive.coeff_ringReducedHomfly_toBraid_eq_zero_of_lt_a (R : Type*) [CommRing R]
    {n : ℕ} {w : BraidWord (n + 1)} (hw : w.IsPositive) {j : ℤ} (hj : j < -(w.length : ℤ) - n) :
    (TauCeti.MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩).coeff j = 0 := by
  refine coeff_ringReducedHomfly_eq_zero_of_lt R ⟨n, w.toBraid⟩ ?_
  rwa [PaperLib.MarkovBraid.writhe_mk, IsPositive.writhe_toBraid hw]

/-- For a positive braid word `w : BraidWord (n + 1)` and any field `K`, every $a$-exponent
$j < -\ell(w) - n$ has coefficient zero in `TauCeti.MarkovBraid.reducedHomfly K`. -/
theorem IsPositive.coeff_reducedHomfly_toBraid_eq_zero_of_lt_a (K : Type*) [Field K] {n : ℕ}
    {w : BraidWord (n + 1)} (hw : w.IsPositive) {j : ℤ} (hj : j < -(w.length : ℤ) - n) :
    (TauCeti.MarkovBraid.reducedHomfly K ⟨n, w.toBraid⟩).coeff j = 0 := by
  rw [← TauCeti.MarkovBraid.ringReducedHomfly_eq_reducedHomfly]
  exact IsPositive.coeff_ringReducedHomfly_toBraid_eq_zero_of_lt_a K hw hj

/-! ### 3. Unit bi-extremal coefficient via universal Jones specialization -/

section BiExtremalHelpers

private theorem neg_one_pow_sub_natAbs {R : Type*} [Ring R] (a b : ℕ) :
    (-1 : R) ^ ((a : ℤ) - b).natAbs = (-1 : R) ^ (a + b) := by
  rw [← Int.coe_negOnePow R ((a : ℤ) - b), Int.negOnePow_sub, Units.val_mul, Int.cast_mul,
    Int.cast_negOnePow_natCast, Int.cast_negOnePow_natCast, ← pow_add]

private theorem coeff_eval₂_C_comp_genericUnit_zpow {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (e : ℤ) (p : R[T;T⁻¹]) (r : ℤ) :
    (eval₂ (C.comp φ) (genericUnit S ^ e) p).coeff r =
      ∑ m ∈ p.coeff.support, if e * m = r then φ (p.coeff m) else 0 := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p, Finsupp.sum]
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [single_eq_C_mul_T, map_mul, eval₂_C, RingHom.comp_apply, eval₂_T, ← zpow_mul,
    genericUnit_zpow_val, coeff_C_mul, T_apply, mul_ite, mul_one, mul_zero]

private theorem coeff_mul_one_sub_T_four_pow {R : Type*} [CommRing R] :
    ∀ (m : ℕ) {q : R[T;T⁻¹]} {d : ℤ}, (∀ r : ℤ, r < d → q.coeff r = 0) →
      (∀ r : ℤ, r < d → (q * (1 - T 4) ^ m).coeff r = 0) ∧
        (q * (1 - T 4) ^ m).coeff d = q.coeff d
  | 0, _, _, hq => ⟨fun r hr ↦ by simpa only [pow_zero, mul_one] using hq r hr,
      by simp only [pow_zero, mul_one]⟩
  | m + 1, q, d, hq => by
    obtain ⟨hlow, hdiag⟩ := coeff_mul_one_sub_T_four_pow m hq
    have hstep (r : ℤ) : (q * (1 - T 4) ^ (m + 1)).coeff r =
        (q * (1 - T 4) ^ m).coeff r - (q * (1 - T 4) ^ m).coeff (r - 4) := by
      rw [pow_succ, ← mul_assoc, mul_sub, mul_one, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        mul_comm _ (T 4), coeff_T_mul]
    refine ⟨fun r hr ↦ by rw [hstep, hlow r hr, hlow (r - 4) (by omega), sub_zero],
      by rw [hstep, hdiag, hlow (d - 4) (by omega), sub_zero]⟩

private theorem specialized_sum_eq_mul_jonesPolynomial {n : ℕ} (w : BraidWord (n + 1)) :
    let P := TauCeti.MarkovBraid.reducedHomfly ℚ ⟨n, w.toBraid⟩
    let M := (⟨n, w.toBraid⟩ : MarkovBraid).componentCount
    let s : ℚ[T;T⁻¹] := 1 - T 4
    ∑ k ∈ homflyZSupport P,
        (eval₂ C (genericUnit ℚ ^ (-4 : ℤ)) (homflyZSlice ℚ k P) *
          ((-1 : ℚ[T;T⁻¹]) ^ k.natAbs * T (-2 * k))) * s ^ (k + (M : ℤ)).toNat =
      eval₂ (C.comp (Int.castRingHom ℚ)) (genericUnit ℚ ^ (2 : ℤ)) w.closure.jonesPolynomial *
        s ^ M := by
  intro P M s
  -- Step 1: Work in `ℚ[T;T⁻¹][s⁻¹]` where `s = 1 - T 4` is inverted and `u = A⁻² - A²` is a unit.
  let S := Localization.Away s
  have hs : s ≠ 0 := by
    simpa only [s, T_zero] using T_sub_T_ne_zero (R := ℚ) (by decide : (0 : ℤ) ≠ 4)
  have hinj : Function.Injective (algebraMap (ℚ[T;T⁻¹]) S) :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  let ι : ℚ[T;T⁻¹] →+* S := algebraMap (ℚ[T;T⁻¹]) S
  let x : (ℚ[T;T⁻¹])ˣ := (genericUnit ℚ)⁻¹
  let A : Sˣ := Units.map (ι : ℚ[T;T⁻¹] →* S) x
  let v : Sˣ := (IsLocalization.Away.algebraMap_isUnit s).unit
  let w₀ : (ℚ[T;T⁻¹])ˣ := -1 * genericUnit ℚ ^ (-2 : ℤ)
  let u : Sˣ := Units.map (ι : ℚ[T;T⁻¹] →* S) w₀ * v
  have hv : (v : S) = ι s := IsUnit.unit_spec _
  have hT2 (m : ℤ) : (T m : ℚ[T;T⁻¹]) ^ 2 = T (2 * m) := by rw [T_pow]; norm_cast
  have hu : (u : S) = ((A⁻¹ : Sˣ) : S) ^ 2 - (A : S) ^ 2 := by
    have hA : (A : S) = ι (T (-1)) := by simp [A, x]
    have hAi : ((A⁻¹ : Sˣ) : S) = ι (T 1) := by simp [A, x]
    have hw₀ : (w₀ : ℚ[T;T⁻¹]) = -T (-2) := by simp [w₀]
    rw [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, hv, hw₀, hA, hAi, ← map_mul,
      ← map_pow, ← map_pow, ← map_sub, hT2, hT2]
    refine congrArg ι ?_
    change -T (-2) * (1 - T 4) = T (2 * 1) - T (2 * -1)
    rw [mul_sub, mul_one, neg_mul, ← T_add, show (-2 : ℤ) + 4 = 2 * 1 from rfl,
      show (2 : ℤ) * -1 = -2 from rfl]
    ring
  -- Step 2: Apply the universal Jones specialization and clear denominators by `v ^ M`.
  have hspec := congrArg (· * (v : S) ^ M)
    (BraidWord.eval₂_reducedHomfly_toBraid (ι.comp C) A u hu w)
  have hx4 : A ^ 4 = Units.map (ι : ℚ[T;T⁻¹] →* S) (genericUnit ℚ ^ (-4 : ℤ)) := by
    rw [← map_pow]; refine congrArg (Units.map (ι : ℚ[T;T⁻¹] →* S)) ?_
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow]
  have hAi2 : A⁻¹ ^ 2 = Units.map (ι : ℚ[T;T⁻¹] →* S) (genericUnit ℚ ^ (2 : ℤ)) := by
    rw [← map_inv, ← map_pow]
    exact congrArg (Units.map (ι : ℚ[T;T⁻¹] →* S)) (by simp [x])
  have hrhs : eval₂ (Int.castRingHom S) (A⁻¹ ^ 2) w.closure.jonesPolynomial * (v : S) ^ M =
      ι (eval₂ (C.comp (Int.castRingHom ℚ)) (genericUnit ℚ ^ (2 : ℤ)) w.closure.jonesPolynomial *
        s ^ M) := by
    rw [hAi2, show Int.castRingHom S = ι.comp (C.comp (Int.castRingHom ℚ)) from
      RingHom.ext_int _ _, ← hom_eval₂, hv, ← map_pow, ← map_mul]
  -- Step 3: Expand `P` into `z`-slices and pull the specialization back along `ι`.
  have hlhs : eval₂ (eval₂ (ι.comp C) u) (A ^ 4) P * (v : S) ^ M =
      ι (∑ k ∈ homflyZSupport P,
        (eval₂ C (genericUnit ℚ ^ (-4 : ℤ)) (homflyZSlice ℚ k P) *
          ((-1 : ℚ[T;T⁻¹]) ^ k.natAbs * T (-2 * k))) * s ^ (k + (M : ℤ)).toNat) := by
    conv_lhs => rw [← sum_homflyZSupport_mul_C_T P]
    rw [map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : 1 - (M : ℤ) ≤ k := by
      refine TauCeti.MarkovBraid.one_sub_componentCount_le_of_mem_homflyZSupport_ringReducedHomfly
        (R := ℚ) (β := ⟨n, w.toBraid⟩) ?_
      rwa [TauCeti.MarkovBraid.ringReducedHomfly_eq_reducedHomfly]
    have hkM : k + (M : ℤ) = ((k + (M : ℤ)).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have hslice : eval₂ (eval₂ (ι.comp C) u) (A ^ 4) (homflyIncludeA ℚ (homflyZSlice ℚ k P)) =
        ι (eval₂ C (genericUnit ℚ ^ (-4 : ℤ)) (homflyZSlice ℚ k P)) := by
      rw [eval₂_homflyIncludeA, hx4, ← hom_eval₂]
    have hpow : eval₂ (eval₂ (ι.comp C) u) (A ^ 4) (C (T k)) * (v : S) ^ M =
        ι (((-1 : ℚ[T;T⁻¹]) ^ k.natAbs * T (-2 * k)) * s ^ (k + (M : ℤ)).toNat) := by
      rw [eval₂_C, eval₂_T, ← Units.val_pow_eq_pow_val, ← zpow_natCast v M, ← Units.val_mul,
        show u ^ k = (Units.map (ι : ℚ[T;T⁻¹] →* S) w₀) ^ k * v ^ k from mul_zpow _ _ k,
        mul_assoc, ← zpow_add, hkM, zpow_natCast, ← map_zpow, Units.val_mul, Units.coe_map,
        MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val, hv, ← map_pow, ← map_mul]
      refine congrArg (fun z : ℚ[T;T⁻¹] ↦ ι (z * s ^ (k + (M : ℤ)).toNat)) ?_
      rw [show w₀ ^ k = (-1 : (ℚ[T;T⁻¹])ˣ) ^ k * (genericUnit ℚ ^ (-2 : ℤ)) ^ k from mul_zpow _ _ k,
        Units.val_mul, ← zpow_mul, genericUnit_zpow_val]
      congr 1
      cases k with
      | ofNat _ => simp
      | negSucc _ => simp [zpow_negSucc]
    rw [map_mul, mul_assoc, hslice, hpow, ← map_mul, ← mul_assoc]
  exact hinj (hlhs.symm.trans (hspec.trans hrhs))

private theorem le_sub_of_mem_support_homflyZSlice {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsPositive) {k j : ℤ}
    (hj :
      j ∈ (homflyZSlice ℚ k (TauCeti.MarkovBraid.reducedHomfly ℚ ⟨n, w.toBraid⟩)).coeff.support) :
    j ≤ (n : ℤ) - w.length := by
  by_contra hgt
  have h0 := congrArg (fun p : ℚ[T;T⁻¹] ↦ p.coeff k)
    (IsPositive.coeff_reducedHomfly_toBraid_eq_zero_of_gt_a ℚ hw (not_le.mp hgt))
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← coeff_homflyZSlice] at h0
  exact (Finsupp.mem_support_iff.mp hj) h0

private theorem coeff_lhs_term_eq_sum {n : ℕ} (w : BraidWord (n + 1)) (k r : ℤ) :
    let P := TauCeti.MarkovBraid.reducedHomfly ℚ ⟨n, w.toBraid⟩
    ((eval₂ C (genericUnit ℚ ^ (-4 : ℤ)) (homflyZSlice ℚ k P) *
        ((-1 : ℚ[T;T⁻¹]) ^ k.natAbs * T (-2 * k))).coeff r) =
      (-1 : ℚ) ^ k.natAbs *
        ∑ j ∈ (homflyZSlice ℚ k P).coeff.support,
          if -4 * j = r - -2 * k then (homflyZSlice ℚ k P).coeff j else 0 := by
  intro P
  have hcast : (-1 : ℚ[T;T⁻¹]) ^ k.natAbs = C ((-1 : ℚ) ^ k.natAbs) := by simp
  have hcid : (C : ℚ →+* ℚ[T;T⁻¹]).comp (RingHom.id ℚ) = C := rfl
  rw [← mul_assoc, mul_comm _ ((-1 : ℚ[T;T⁻¹]) ^ k.natAbs), hcast, mul_assoc, coeff_C_mul,
    mul_comm _ (T (-2 * k)), coeff_T_mul, ← hcid,
    coeff_eval₂_C_comp_genericUnit_zpow (RingHom.id ℚ) (-4) (homflyZSlice ℚ k P)]
  rfl

private theorem coeff_lhs_term_eq_zero_of_lt {n : ℕ} {w : BraidWord (n + 1)} (hw : w.IsPositive)
    {k : ℤ} (hk : k ≤ (w.length : ℤ) - n) {r : ℤ} (hr : r < 2 * ((w.length : ℤ) - n)) :
    let P := TauCeti.MarkovBraid.reducedHomfly ℚ ⟨n, w.toBraid⟩
    ((eval₂ C (genericUnit ℚ ^ (-4 : ℤ)) (homflyZSlice ℚ k P) *
      ((-1 : ℚ[T;T⁻¹]) ^ k.natAbs * T (-2 * k))).coeff r) = 0 := by
  intro P
  rw [coeff_lhs_term_eq_sum, Finset.sum_eq_zero (fun j hj ↦ ?_), mul_zero]
  have hj_le := le_sub_of_mem_support_homflyZSlice hw hj
  exact ite_eq_right_iff.mpr fun heq ↦ absurd heq (by omega)

private theorem coeff_lhs_term_diag {n : ℕ} {w : BraidWord (n + 1)} (hw : w.IsPositive)
    {k : ℤ} (hk : k ≤ (w.length : ℤ) - n) :
    let P := TauCeti.MarkovBraid.reducedHomfly ℚ ⟨n, w.toBraid⟩
    let k₀ : ℤ := (w.length : ℤ) - n
    ((eval₂ C (genericUnit ℚ ^ (-4 : ℤ)) (homflyZSlice ℚ k P) *
      ((-1 : ℚ[T;T⁻¹]) ^ k.natAbs * T (-2 * k))).coeff (2 * k₀)) =
      if k = k₀ then (-1 : ℚ) ^ k₀.natAbs * (P.coeff (-k₀)).coeff k₀ else 0 := by
  intro P k₀
  rw [coeff_lhs_term_eq_sum]
  by_cases hkk : k = k₀
  · subst hkk; rw [ite_eq_left rfl]; congr 1
    have hite : ∀ j ∈ (homflyZSlice ℚ k₀ P).coeff.support,
        (if -4 * j = 2 * k₀ - -2 * k₀ then (homflyZSlice ℚ k₀ P).coeff j else 0) =
          if j = -k₀ then (P.coeff (-k₀)).coeff k₀ else 0 := fun j _ ↦ by
      rw [coeff_homflyZSlice]
      split_ifs with h1 h2 <;> [subst h2; omega; omega; skip] <;> rfl
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · symm; simpa only [Finsupp.mem_support_iff, coeff_homflyZSlice, not_not] using hmem
  · rw [ite_eq_right hkk, Finset.sum_eq_zero (fun j hj ↦ ?_), mul_zero]
    have hj_le := le_sub_of_mem_support_homflyZSlice hw hj
    exact ite_eq_right_iff.mpr fun heq ↦ absurd heq (by omega)

private theorem coeff_reducedHomfly_rat_toBraid_max {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsPositive) :
    (((TauCeti.MarkovBraid.reducedHomfly ℚ ⟨n, w.toBraid⟩).coeff ((n : ℤ) - w.length)).coeff
      ((w.length : ℤ) - n)) = 1 := by
  set P := TauCeti.MarkovBraid.reducedHomfly ℚ ⟨n, w.toBraid⟩
  set M := (⟨n, w.toBraid⟩ : MarkovBraid).componentCount
  set k₀ : ℤ := (w.length : ℤ) - n
  -- Step 1: Extract the `T ^ (2 * k₀)` coefficient from the cleared-denominator Jones identity.
  have hspec := congrArg (fun q : ℚ[T;T⁻¹] ↦ q.coeff (2 * k₀))
    (specialized_sum_eq_mul_jonesPolynomial w)
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at hspec
  -- Step 2: Collapse the HOMFLY `z`-slice sum to the sole diagonal term `k = k₀`, `j = -k₀`.
  have hlhs_sum :
      ∑ k ∈ homflyZSupport P,
          ((eval₂ C (genericUnit ℚ ^ (-4 : ℤ)) (homflyZSlice ℚ k P) *
            ((-1 : ℚ[T;T⁻¹]) ^ k.natAbs * T (-2 * k))) *
            (1 - T 4 : ℚ[T;T⁻¹]) ^ (k + (M : ℤ)).toNat).coeff (2 * k₀) =
        (-1 : ℚ) ^ k₀.natAbs * (P.coeff (-k₀)).coeff k₀ := by
    have hcongr : ∀ k ∈ homflyZSupport P,
        ((eval₂ C (genericUnit ℚ ^ (-4 : ℤ)) (homflyZSlice ℚ k P) *
          ((-1 : ℚ[T;T⁻¹]) ^ k.natAbs * T (-2 * k))) *
          (1 - T 4 : ℚ[T;T⁻¹]) ^ (k + (M : ℤ)).toNat).coeff (2 * k₀) =
          if k = k₀ then (-1 : ℚ) ^ k₀.natAbs * (P.coeff (-k₀)).coeff k₀ else 0 := by
      intro k hk
      have hk_le : k ≤ k₀ := by
        refine TauCeti.MarkovBraid.le_length_sub_of_mem_homflyZSupport_ringReducedHomfly_toBraid
          (R := ℚ) (w := w) ?_
        rwa [TauCeti.MarkovBraid.ringReducedHomfly_eq_reducedHomfly]
      rw [(coeff_mul_one_sub_T_four_pow (k + (M : ℤ)).toNat
        (fun r hr ↦ coeff_lhs_term_eq_zero_of_lt hw hk_le hr)).2]
      exact coeff_lhs_term_diag hw hk_le
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    split_ifs with hk₀
    · rfl
    · rw [mem_homflyZSupport_iff, not_not] at hk₀
      have hc0 := congrArg (fun p : ℚ[T;T⁻¹] ↦ p.coeff (-k₀)) hk₀
      rw [coeff_homflyZSlice, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
      rw [hc0, mul_zero]
  -- Step 3: Evaluate the lowest Jones monomial at `2 * k₀` and cancel `(-1) ^ (w.length + n)`.
  have hjones_low : ∀ r : ℤ, r < 2 * k₀ →
      (eval₂ (C.comp (Int.castRingHom ℚ)) (genericUnit ℚ ^ (2 : ℤ))
        w.closure.jonesPolynomial).coeff r = 0 := by
    intro r hr; rw [coeff_eval₂_C_comp_genericUnit_zpow]
    refine Finset.sum_eq_zero fun m hm ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
    have hm_ge : k₀ ≤ m := by
      by_contra hlt
      exact (Finsupp.mem_support_iff.mp hm)
        (hw.coeff_jonesPolynomial_closure_eq_zero_of_lt (not_le.mp hlt))
    omega
  have hrhs_val :
      (eval₂ (C.comp (Int.castRingHom ℚ)) (genericUnit ℚ ^ (2 : ℤ)) w.closure.jonesPolynomial *
        (1 - T 4 : ℚ[T;T⁻¹]) ^ M).coeff (2 * k₀) = (-1 : ℚ) ^ (w.length + n) := by
    rw [(coeff_mul_one_sub_T_four_pow M hjones_low).2, coeff_eval₂_C_comp_genericUnit_zpow]
    have hite : ∀ m ∈ w.closure.jonesPolynomial.coeff.support,
        (if 2 * m = 2 * k₀ then Int.castRingHom ℚ (w.closure.jonesPolynomial.coeff m) else 0) =
          if m = k₀ then (-1 : ℚ) ^ (w.length + n) else 0 := fun m _ ↦ by
      split_ifs with h1 h2
      · subst h2; rw [hw.coeff_jonesPolynomial_closure_min, map_pow, map_neg, map_one]
      · omega
      · omega
      · rfl
    have hk₀_mem : k₀ ∈ w.closure.jonesPolynomial.coeff.support := by
      rw [Finsupp.mem_support_iff, hw.coeff_jonesPolynomial_closure_min]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq', ite_eq_left hk₀_mem]
  rw [hlhs_sum, hrhs_val, neg_one_pow_sub_natAbs w.length n] at hspec
  have hsq : (-1 : ℚ) ^ (w.length + n) * (-1 : ℚ) ^ (w.length + n) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hmul := congrArg ((-1 : ℚ) ^ (w.length + n) * ·) hspec
  rw [← mul_assoc, hsq, one_mul] at hmul
  simpa only [show (n : ℤ) - (w.length : ℤ) = -k₀ by omega] using hmul

end BiExtremalHelpers

/-- **Unit bi-extremal coefficient of a positive closed braid over `ℤ`**: for every positive braid
word `w : BraidWord (n + 1)` on `n + 1` strands, the coefficient of
$a^{n - \ell(w)} z^{\ell(w) - n}$ in `TauCeti.MarkovBraid.intReducedHomfly ⟨n, w.toBraid⟩` equals
`1`. -/
theorem IsPositive.coeff_intReducedHomfly_toBraid_max {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsPositive) :
    (((TauCeti.MarkovBraid.intReducedHomfly ⟨n, w.toBraid⟩).coeff ((n : ℤ) - w.length)).coeff
      ((w.length : ℤ) - n)) = 1 := by
  apply Int.cast_injective (α := ℚ)
  have hrat := coeff_reducedHomfly_rat_toBraid_max hw
  rwa [← TauCeti.MarkovBraid.homflyMapRingHom_intReducedHomfly_rat, coeff_homflyMapRingHom,
    Int.coe_castRingHom, ← Int.cast_one] at hrat

/-- **Unit bi-extremal coefficient of a positive closed braid over any commutative ring `R`**. -/
theorem IsPositive.coeff_ringReducedHomfly_toBraid_max (R : Type*) [CommRing R] {n : ℕ}
    {w : BraidWord (n + 1)} (hw : w.IsPositive) :
    (((TauCeti.MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩).coeff ((n : ℤ) - w.length)).coeff
      ((w.length : ℤ) - n)) = 1 := by
  rw [TauCeti.MarkovBraid.ringReducedHomfly_def, coeff_homflyMapRingHom,
    IsPositive.coeff_intReducedHomfly_toBraid_max hw, map_one]

/-- **Unit bi-extremal coefficient of a positive closed braid over any field `K`**. -/
theorem IsPositive.coeff_reducedHomfly_toBraid_max (K : Type*) [Field K] {n : ℕ}
    {w : BraidWord (n + 1)} (hw : w.IsPositive) :
    (((TauCeti.MarkovBraid.reducedHomfly K ⟨n, w.toBraid⟩).coeff ((n : ℤ) - w.length)).coeff
      ((w.length : ℤ) - n)) = 1 := by
  rw [← TauCeti.MarkovBraid.ringReducedHomfly_eq_reducedHomfly,
    IsPositive.coeff_ringReducedHomfly_toBraid_max K hw]

/-- Over any nontrivial commutative ring `R`, the top $a^{n - \ell(w)}$-coefficient of
`TauCeti.MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩` for a positive word `w` is nonzero. -/
theorem IsPositive.coeff_ringReducedHomfly_toBraid_max_a_ne_zero (R : Type*) [CommRing R]
    [Nontrivial R] {n : ℕ} {w : BraidWord (n + 1)} (hw : w.IsPositive) :
    (TauCeti.MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩).coeff ((n : ℤ) - w.length) ≠ 0 :=
  fun h0 ↦ by
    have hc := congrArg (fun p : R[T;T⁻¹] ↦ p.coeff ((w.length : ℤ) - n)) h0
    rw [IsPositive.coeff_ringReducedHomfly_toBraid_max R hw, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hc
    exact one_ne_zero hc

/-- The top $a^{n - \ell(w)}$-coefficient of
`TauCeti.MarkovBraid.intReducedHomfly ⟨n, w.toBraid⟩` for a positive word `w` is nonzero in
$\mathbb{Z}[z, z^{-1}]$. -/
theorem IsPositive.coeff_intReducedHomfly_toBraid_max_a_ne_zero {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsPositive) :
    (TauCeti.MarkovBraid.intReducedHomfly ⟨n, w.toBraid⟩).coeff ((n : ℤ) - w.length) ≠ 0 := by
  simpa only [TauCeti.MarkovBraid.ringReducedHomfly_int] using
    IsPositive.coeff_ringReducedHomfly_toBraid_max_a_ne_zero ℤ hw

/-! ### 4. Exact maximum $a$-exponent, sharp Bennequin bound, and top $z$-slice attainment -/

/-- **Exact maximum HOMFLY-PT $a$-exponent of a positive closed braid**: over every field `K` (of
arbitrary characteristic), $E_{\max}^K(n, \beta(w)) = n - \ell(w)$ for any positive braid word
`w : BraidWord (n + 1)`. -/
theorem IsPositive.homflyMaxExp_toBraid (K : Type*) [Field K] {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsPositive) :
    PaperLib.MarkovBraid.homflyMaxExp K ⟨n, w.toBraid⟩ = (n : ℤ) - w.length := by
  refine (_root_.MarkovBraid.homflyMaxExp_eq_iff K).mpr ⟨?_, fun j hj ↦
    IsPositive.coeff_reducedHomfly_toBraid_eq_zero_of_gt_a K hw hj⟩
  rw [← TauCeti.MarkovBraid.ringReducedHomfly_eq_reducedHomfly]
  exact IsPositive.coeff_ringReducedHomfly_toBraid_max_a_ne_zero K hw

/-- **Sharpness of Morton's Bennequin bound on positive closed braids**: over every field `K`,
Bennequin's self-linking number of `(n, w.toBraid)` equals `-homflyMaxExp K ⟨n, w.toBraid⟩ - 1`. -/
theorem IsPositive.selfLinking_toBraid_eq_neg_homflyMaxExp_sub_one (K : Type*) [Field K] {n : ℕ}
    {w : BraidWord (n + 1)} (hw : w.IsPositive) :
    PaperLib.MarkovBraid.selfLinking ⟨n, w.toBraid⟩ =
      -PaperLib.MarkovBraid.homflyMaxExp K ⟨n, w.toBraid⟩ - 1 := by
  rw [IsPositive.selfLinking_toBraid hw, IsPositive.homflyMaxExp_toBraid K hw]; omega

/-- **Maximum self-linking characterization across the Markov class**: a positive closed braid
`(n, w.toBraid)` maximizes Bennequin's algebraic self-linking number among all Markov-equivalent
braid representatives `γ`. -/
theorem IsPositive.selfLinking_le_of_markovEquiv {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsPositive) {γ : MarkovBraid} (hγ : MarkovEquiv ⟨n, w.toBraid⟩ γ) :
    PaperLib.MarkovBraid.selfLinking γ ≤ PaperLib.MarkovBraid.selfLinking ⟨n, w.toBraid⟩ := by
  rw [IsPositive.selfLinking_toBraid_eq_neg_homflyMaxExp_sub_one ℚ hw]
  exact PaperLib.MarkovEquiv.selfLinking_le_neg_homflyMaxExp_sub_one ℚ hγ

/-- **Attainment of Morton's upper $z$-degree bound over nontrivial commutative rings**: for any
positive braid word `w : BraidWord (n + 1)` and nontrivial commutative ring `R`, the top
$z^{\ell(w) - n}$-slice of `TauCeti.MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩` is nonzero. -/
theorem IsPositive.homflyZSlice_ringReducedHomfly_toBraid_ne_zero (R : Type*) [CommRing R]
    [Nontrivial R] {n : ℕ} {w : BraidWord (n + 1)} (hw : w.IsPositive) :
    homflyZSlice R ((w.length : ℤ) - n)
      (TauCeti.MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩) ≠ 0 :=
  fun h0 ↦ by
    have hc := congrArg (fun p : R[T;T⁻¹] ↦ p.coeff ((n : ℤ) - w.length)) h0
    rw [coeff_homflyZSlice, IsPositive.coeff_ringReducedHomfly_toBraid_max R hw,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact one_ne_zero hc

/-- **Attainment of Morton's upper $z$-degree bound over `ℤ`**. -/
theorem IsPositive.homflyZSlice_intReducedHomfly_toBraid_ne_zero {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsPositive) :
    homflyZSlice ℤ ((w.length : ℤ) - n)
      (TauCeti.MarkovBraid.intReducedHomfly ⟨n, w.toBraid⟩) ≠ 0 := by
  simpa only [TauCeti.MarkovBraid.ringReducedHomfly_int] using
    IsPositive.homflyZSlice_ringReducedHomfly_toBraid_ne_zero ℤ hw

/-- **Attainment of Morton's upper $z$-degree bound over any field `K`**. -/
theorem IsPositive.homflyZSlice_reducedHomfly_toBraid_ne_zero (K : Type*) [Field K] {n : ℕ}
    {w : BraidWord (n + 1)} (hw : w.IsPositive) :
    homflyZSlice K ((w.length : ℤ) - n)
      (TauCeti.MarkovBraid.reducedHomfly K ⟨n, w.toBraid⟩) ≠ 0 := by
  rw [← TauCeti.MarkovBraid.ringReducedHomfly_eq_reducedHomfly]
  exact IsPositive.homflyZSlice_ringReducedHomfly_toBraid_ne_zero K hw

/-- Over any nontrivial commutative ring `R` and positive braid word `w : BraidWord (n + 1)`, the
exponent `w.length - n` lies in
`homflyZSupport (TauCeti.MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩)`. -/
theorem IsPositive.mem_homflyZSupport_ringReducedHomfly_toBraid (R : Type*) [CommRing R]
    [Nontrivial R] {n : ℕ} {w : BraidWord (n + 1)} (hw : w.IsPositive) :
    (w.length : ℤ) - n ∈
      homflyZSupport (TauCeti.MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩) :=
  mem_homflyZSupport_iff.mpr (IsPositive.homflyZSlice_ringReducedHomfly_toBraid_ne_zero R hw)

/-- For any positive braid word `w : BraidWord (n + 1)`, `(w.length : ℤ) - n` belongs to
`homflyZSupport (TauCeti.MarkovBraid.intReducedHomfly ⟨n, w.toBraid⟩)`. -/
theorem IsPositive.mem_homflyZSupport_intReducedHomfly_toBraid {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsPositive) :
    (w.length : ℤ) - n ∈ homflyZSupport (TauCeti.MarkovBraid.intReducedHomfly ⟨n, w.toBraid⟩) :=
  mem_homflyZSupport_iff.mpr (IsPositive.homflyZSlice_intReducedHomfly_toBraid_ne_zero hw)

/-- Over any nontrivial commutative ring `R`, the $z$-support of a positive closed braid is
nonempty. -/
theorem IsPositive.homflyZSupport_ringReducedHomfly_toBraid_nonempty (R : Type*) [CommRing R]
    [Nontrivial R] {n : ℕ} {w : BraidWord (n + 1)} (hw : w.IsPositive) :
    (homflyZSupport (TauCeti.MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩)).Nonempty :=
  ⟨(w.length : ℤ) - n, IsPositive.mem_homflyZSupport_ringReducedHomfly_toBraid R hw⟩

/-- Over any nontrivial commutative ring `R`, the exact maximum $z$-exponent of a positive closed
braid `(n, w.toBraid)` equals `w.length - n`. -/
theorem IsPositive.max'_homflyZSupport_ringReducedHomfly_toBraid (R : Type*) [CommRing R]
    [Nontrivial R] {n : ℕ} {w : BraidWord (n + 1)} (hw : w.IsPositive) :
    (homflyZSupport (TauCeti.MarkovBraid.ringReducedHomfly R ⟨n, w.toBraid⟩)).max'
      (IsPositive.homflyZSupport_ringReducedHomfly_toBraid_nonempty R hw) =
        (w.length : ℤ) - n :=
  le_antisymm
    (Finset.max'_le _ _ _ fun _ hk ↦
      TauCeti.MarkovBraid.le_length_sub_of_mem_homflyZSupport_ringReducedHomfly_toBraid hk)
    (Finset.le_max' _ _ (IsPositive.mem_homflyZSupport_ringReducedHomfly_toBraid R hw))

/-! ### 5. Chirality, unlink non-equivalence, mirror duals, and boundary sharpness witnesses -/

/-- **Strict chirality of positive closed braids**: if `w : BraidWord (n + 1)` is positive and
`n < w.length`, then `(n, w.toBraid)` is not amphicheiral. -/
theorem IsPositive.not_isAmphicheiral_toBraid {n : ℕ} {w : BraidWord (n + 1)} (hw : w.IsPositive)
    (hlen : n < w.length) : ¬ (⟨n, w.toBraid⟩ : MarkovBraid).IsAmphicheiral :=
  _root_.MarkovBraid.not_isAmphicheiral_of_homflyMaxExp_neg (K := ℚ)
    (by rw [IsPositive.homflyMaxExp_toBraid ℚ hw]; omega)

/-- **Mirror non-equivalence of positive closed braids**: if `w : BraidWord (n + 1)` is positive
and `n < w.length`, then `(n, w.toBraid)` is not Markov equivalent to its mirror image. -/
theorem IsPositive.not_markovEquiv_toBraid_mirror {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsPositive) (hlen : n < w.length) :
    ¬ MarkovEquiv ⟨n, w.toBraid⟩ (⟨n, w.toBraid⟩ : MarkovBraid).mirror :=
  fun h ↦ IsPositive.not_isAmphicheiral_toBraid hw hlen
    ((TauCeti.MarkovBraid.isAmphicheiral_iff _).mpr h)

/-- **Unlink non-equivalence of positive closed braids**: if `w : BraidWord (n + 1)` is positive
and `n < w.length`, then `(n, w.toBraid)` is not Markov equivalent to any $(m + 1)$-component
unlink `(m, 1)` ($m \in \mathbb{N}$). -/
theorem IsPositive.not_markovEquiv_toBraid_unlink {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsPositive) (hlen : n < w.length) (m : ℕ) :
    ¬ MarkovEquiv ⟨n, w.toBraid⟩ ⟨m, 1⟩ := fun h ↦ by
  have hexp := PaperLib.MarkovEquiv.homflyMaxExp_eq ℚ h
  rw [IsPositive.homflyMaxExp_toBraid ℚ hw, _root_.MarkovBraid.homflyMaxExp_one ℚ m] at hexp
  omega

/-- Mirror-dual exact minimum HOMFLY-PT $a$-exponent: for any positive braid word
`w : BraidWord (n + 1)` and field `K`, $E_{\min}^K(n, \beta(w^{\mathrm{mir}})) = \ell(w) - n$. -/
theorem IsPositive.homflyMinExp_toBraid_mirror (K : Type*) [Field K] {n : ℕ}
    {w : BraidWord (n + 1)} (hw : w.IsPositive) :
    PaperLib.MarkovBraid.homflyMinExp K ⟨n, w.mirror.toBraid⟩ = (w.length : ℤ) - n := by
  rw [toBraid_mirror, ← TauCeti.MarkovBraid.mirror_mk, PaperLib.MarkovBraid.homflyMinExp_mirror,
    IsPositive.homflyMaxExp_toBraid K hw]; omega

/-- Mirror-dual chirality: if `w : BraidWord (n + 1)` is positive and `n < w.length`, then the
mirrored negative closed braid `(n, w.mirror.toBraid)` is not amphicheiral. -/
theorem IsPositive.not_isAmphicheiral_toBraid_mirror {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsPositive) (hlen : n < w.length) :
    ¬ (⟨n, w.mirror.toBraid⟩ : MarkovBraid).IsAmphicheiral :=
  _root_.MarkovBraid.not_isAmphicheiral_of_homflyMinExp_pos (K := ℚ)
    (by rw [IsPositive.homflyMinExp_toBraid_mirror ℚ hw]; omega)

/-- Mirror-dual unlink non-equivalence: if `w : BraidWord (n + 1)` is positive and `n < w.length`,
then `(n, w.mirror.toBraid)` is not Markov equivalent to any unlink `(m, 1)`. -/
theorem IsPositive.not_markovEquiv_toBraid_mirror_unlink {n : ℕ} {w : BraidWord (n + 1)}
    (hw : w.IsPositive) (hlen : n < w.length) (m : ℕ) :
    ¬ MarkovEquiv ⟨n, w.mirror.toBraid⟩ ⟨m, 1⟩ := fun h ↦ by
  have hexp := PaperLib.MarkovEquiv.homflyMinExp_eq ℚ h
  rw [IsPositive.homflyMinExp_toBraid_mirror ℚ hw, _root_.MarkovBraid.homflyMinExp_one ℚ m] at hexp
  omega

end BraidWord

namespace MarkovBraid

open TauCeti TauCeti.MarkovBraid KnotTheory

/-- Every $(n + 1)$-component trivial braid `(n, 1)` is amphicheiral. -/
theorem isAmphicheiral_one (n : ℕ) : (⟨n, 1⟩ : MarkovBraid).IsAmphicheiral := by
  rw [isAmphicheiral_iff, mirror_mk, map_one]

end MarkovBraid

namespace BraidWord

open PaperLib.MarkovBraid
open TauCeti TauCeti.BraidWord BraidGroup KnotTheory

/-- **Boundary sharpness witness at length `0`**: for every `n : ℕ`, the empty positive braid word
`[] : BraidWord (n + 1)` satisfies `w.length = 0 ≤ n`, and its closure
`(n, toBraid []) = (n, 1)` is amphicheiral, showing `n < w.length` cannot be omitted in
`PaperLib.BraidWord.IsPositive.not_isAmphicheiral_toBraid`. -/
theorem isAmphicheiral_toBraid_nil (n : ℕ) :
    (⟨n, toBraid (n := n + 1) []⟩ : MarkovBraid).IsAmphicheiral := by
  rw [toBraid_nil]; exact isAmphicheiral_one n

/-- **Non-empty boundary sharpness witness on `BraidWord 2`**: the single-crossing positive braid
word `[(0, 1)] : BraidWord 2` has `n = 1 = w.length`, yet `(1, toBraid [(0, 1)])` is amphicheiral
and Markov equivalent to `(0, 1)`, showing `n < w.length` is sharp at equality `w.length = n`. -/
theorem isAmphicheiral_toBraid_single_pos :
    (⟨1, toBraid (n := 2) [(0, 1)]⟩ : MarkovBraid).IsAmphicheiral := by
  have heq : (⟨1, toBraid (n := 2) [(0, 1)]⟩ : MarkovBraid) =
      TauCeti.MarkovBraid.twoStrand 1 := by
    rw [TauCeti.MarkovBraid.twoStrand_def, toBraid_cons, toBraid_nil, mul_one, Units.val_one]
  rw [heq]
  exact _root_.MarkovBraid.markovEquiv_twoStrand_one.isAmphicheiral_iff.mpr (isAmphicheiral_one 0)

/-- **Active non-vacuity witness on `BraidWord 2`**: there exists a positive two-strand braid word
`w : BraidWord 2` with `1 < w.length` whose closed braid is strictly chiral. -/
theorem exists_isPositive_lt_length_not_isAmphicheiral :
    ∃ w : BraidWord 2, w.IsPositive ∧ 1 < w.length ∧
      ¬ (⟨1, w.toBraid⟩ : MarkovBraid).IsAmphicheiral :=
  ⟨[(0, 1), (0, 1)], by simp [isPositive_iff], by decide,
    IsPositive.not_isAmphicheiral_toBraid (by simp [isPositive_iff]) (by decide)⟩

end BraidWord

end PaperLib

end
