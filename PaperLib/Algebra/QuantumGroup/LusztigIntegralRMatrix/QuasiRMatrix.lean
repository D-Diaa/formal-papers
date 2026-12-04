/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.LusztigIntegralRMatrix.IntegralLadder

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PaperLib.Algebra.OreExtension.QuantumBorelTowerInterop.UqSl2OreBorelDrinfeldJimboBridge

/-!
# Rank-One Integral Quasi-$R$-Matrix

This module constructs Lusztig's rank-one integral quasi-$R$-matrix components
$\Theta_r = c_r (F^{(r)} \otimes_{\mathcal{A}} E^{(r)})$ and formal inverse components
$\overline{\Theta}_r = \bar{c}_r (F^{(r)} \otimes_{\mathcal{A}} E^{(r)})$ in
$U_{\mathcal{A}}(\mathfrak{sl}_2) \otimes_{\mathcal{A}} U_{\mathcal{A}}(\mathfrak{sl}_2)$,
proving the coefficient recurrence, formal inversion identities, degree-by-degree intertwining
identities for $E, F, K, K^{-1}$, and coefficient uniqueness.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `quasiRIntegralCoeff`, `quasiRInvIntegralCoeff`, `quasiRIntegralCoeff_def`,
  `quasiRInvIntegralCoeff_def`, `quasiRIntegralCoeff_succ`, `quasiRInvIntegralCoeff_succ`,
  `quasiRComponent`, `quasiRInvComponent`, `sum_quasiRComponent_mul_inv`,
  `sum_quasiRInvComponent_mul`, `quasiRComponent_intertwine_e`,
  `quasiRComponent_intertwine_f`, `quasiRComponent_intertwine_k`,
  `quasiRComponent_intertwine_kInv`, `quasiRIntegralCoeff_unique`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89–113,
  doi:10.1007/BF00147341.
* G. Lusztig, *Introduction to Quantum Groups*, Modern Birkhäuser Classics, Birkhäuser Boston,
  2010, doi:10.1007/978-0-8176-4717-9.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1995,
  doi:10.1090/gsm/006.

## Tags

quantum group, Lusztig integral form, quasi-R-matrix
-/

public noncomputable section

open scoped BigOperators TensorProduct

namespace PaperLib.DrinfeldJimbo.Lusztig

open PaperLib.DrinfeldJimbo RestrictScalars

universe u v

private abbrev lT (m : ℤ) : LaurentRing := LaurentPolynomial.T m

private abbrev toGen {I : Type u} (D : TauCeti.SymmetrizableDatum I) :
    QuantizedEnveloping D genericV ≃+* GenericEnveloping D :=
  (ringEquiv LaurentRing GenericField (QuantizedEnveloping D genericV)).symm

private lemma sl2_qRoot {K : Type v} [Field K] (q : K) : qRoot sl2Datum q () = q :=
  Algebra.UqSl2CarrierInterop.qRoot_sl2Datum q ()

private lemma sl2_symm_one : sl2Datum.symmetrizer () = 1 := by
  have h := sl2_qRoot (2 : ℚ); rw [qRoot_def] at h
  rcases hn : sl2Datum.symmetrizer () with _ | _ | n
  · rw [hn] at h; norm_num at h
  · rfl
  · rw [hn, pow_succ, pow_succ] at h
    have : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num); linarith

private lemma sl2_symm_eq : sl2Datum.symmetrizedMatrix () () = 2 := by
  rw [sl2Datum.symmetrizedMatrix_apply, sl2_symm_one, sl2Datum.diag ()]; norm_num

private lemma laurentPowerEnd_one (p : LaurentRing) : laurentPowerEnd 1 p = p := by
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T n a =>
    change laurentPowerEnd 1 (LaurentPolynomial.C a * LaurentPolynomial.T n) = _
    rw [map_mul, laurentPowerEnd_T]; simp
  | add p q hp hq => rw [map_add, hp, hq]

private lemma algebraMap_laurentQuantumInteger (n : ℤ) :
    algebraMap LaurentRing GenericField (TauCeti.laurentQuantumInteger n) =
      TauCeti.quantumInteger genericV n := by
  simpa only [sl2_symm_one, laurentPowerEnd_one, sl2_qRoot] using
    algebraMap_laurentPowerEnd_quantumInteger sl2Datum () n

private lemma algebraMap_laurentQuantumFactorial (n : ℕ) :
    algebraMap LaurentRing GenericField (TauCeti.laurentQuantumFactorial n) =
      TauCeti.quantumFactorial genericV n := by
  simpa only [sl2_symm_one, laurentPowerEnd_one, sl2_qRoot] using
    algebraMap_laurentPowerEnd_quantumFactorial sl2Datum () n

private lemma algebraMap_laurentQuantumBinomial (n k : ℕ) :
    algebraMap LaurentRing GenericField (TauCeti.laurentQuantumBinomial n k) =
      TauCeti.quantumBinomial genericV n k := by
  simpa only [sl2_symm_one, laurentPowerEnd_one, sl2_qRoot] using
    algebraMap_laurentPowerEnd_quantumBinomial sl2Datum () n k

private lemma genericV_qFac_ne_zero (n : ℕ) : TauCeti.quantumFactorial genericV n ≠ 0 := by
  simpa [sl2_qRoot] using quantumFactorial_qRoot_genericV_ne_zero sl2Datum () n

private lemma toGen_algebraMap_smul {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (a : LaurentRing) (x : QuantizedEnveloping D genericV) :
    toGen D (algebraMap LaurentRing GenericField a • x) = a • toGen D x := rfl

private lemma toGen_v_zpow_smul {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (m : ℤ) (x : QuantizedEnveloping D genericV) :
    toGen D (genericV ^ m • x) = lT m • toGen D x := by
  rw [← algebraMap_T m, toGen_algebraMap_smul]

section RankOneQuasiR

/-- Integral Laurent coefficient $c_r = v^{r(r-1)/2} (v - v^{-1})^r [r]_{\mathrm{Laur}}!$
of the rank-one quasi-$R$-matrix $\Theta = \sum_{r \ge 0} c_r (F^{(r)} \otimes E^{(r)})$. -/
def quasiRIntegralCoeff (r : ℕ) : LaurentRing :=
  lT ((r * (r - 1) / 2 : ℕ) : ℤ) * (lT 1 - lT (-1)) ^ r * TauCeti.laurentQuantumFactorial r

/-- Integral Laurent coefficient $\bar{c}_r = (-1)^r v^{-r(r-1)/2} (v - v^{-1})^r
[r]_{\mathrm{Laur}}!$ of the formal inverse $\overline{\Theta}$. -/
def quasiRInvIntegralCoeff (r : ℕ) : LaurentRing :=
  (-1 : LaurentRing) ^ r * lT (-((r * (r - 1) / 2 : ℕ) : ℤ)) *
    (lT 1 - lT (-1)) ^ r * TauCeti.laurentQuantumFactorial r

/-- Definitional formula for `quasiRIntegralCoeff`. -/
theorem quasiRIntegralCoeff_def (r : ℕ) :
    quasiRIntegralCoeff r =
      LaurentPolynomial.T ((r * (r - 1) / 2 : ℕ) : ℤ) *
        (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ r *
        TauCeti.laurentQuantumFactorial r := by
  rfl

/-- Definitional formula for `quasiRInvIntegralCoeff`. -/
theorem quasiRInvIntegralCoeff_def (r : ℕ) :
    quasiRInvIntegralCoeff r =
      (-1 : LaurentRing) ^ r * LaurentPolynomial.T (-((r * (r - 1) / 2 : ℕ) : ℤ)) *
        (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ r *
        TauCeti.laurentQuantumFactorial r := by
  rfl

@[simp] theorem quasiRIntegralCoeff_zero : quasiRIntegralCoeff 0 = 1 := by
  simp [quasiRIntegralCoeff, lT]

@[simp] theorem quasiRInvIntegralCoeff_zero : quasiRInvIntegralCoeff 0 = 1 := by
  simp [quasiRInvIntegralCoeff, lT]

private lemma mul_pred_div_two_succ (r : ℕ) : (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
  have h1 := Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
  have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self (r + 1)).two_dvd
  have h3 : (r + 1) * r = r * (r - 1) + 2 * r := by
    cases r <;> [rfl; (rw [Nat.add_sub_cancel]; ring)]
  omega

/-- Recurrence $c_{r + 1} = (v^{2r + 1} - v^{-1}) c_r$ in $\mathcal{A} = \mathbb{Z}[v, v^{-1}]$. -/
theorem quasiRIntegralCoeff_succ (r : ℕ) :
    quasiRIntegralCoeff (r + 1) = (LaurentPolynomial.T (2 * (r : ℤ) + 1) -
      LaurentPolynomial.T (-1)) * quasiRIntegralCoeff r := by
  apply IsFractionRing.injective LaurentRing GenericField
  have h1 : genericV ^ (r : ℤ) * ((genericV - genericV⁻¹) *
      TauCeti.quantumInteger genericV ((r : ℤ) + 1)) =
      genericV ^ (2 * (r : ℤ) + 1) - genericV⁻¹ := by
    rw [TauCeti.quantumInteger_def, mul_div_cancel₀ _ genericV_sub_inv_ne_zero, mul_sub,
      ← zpow_add₀ genericV_ne_zero, ← zpow_add₀ genericV_ne_zero,
      show (r : ℤ) + -((r : ℤ) + 1) = -1 by ring, zpow_neg_one]
    congr 2; ring
  simp only [quasiRIntegralCoeff, lT, map_mul, map_sub, map_pow, algebraMap_T,
    algebraMap_laurentQuantumFactorial, Nat.add_sub_cancel, mul_pred_div_two_succ, Nat.cast_add,
    TauCeti.quantumFactorial_succ, pow_succ]
  rw [zpow_add₀ genericV_ne_zero, zpow_one, zpow_neg_one]
  linear_combination (genericV ^ ((r * (r - 1) / 2 : ℕ) : ℤ) * (genericV - genericV⁻¹) ^ r *
    TauCeti.quantumFactorial genericV r) * h1

/-- Recurrence $\bar{c}_{r + 1} = (v^{-(2r + 1)} - v) \bar{c}_r$ in
$\mathcal{A} = \mathbb{Z}[v, v^{-1}]$. -/
theorem quasiRInvIntegralCoeff_succ (r : ℕ) :
    quasiRInvIntegralCoeff (r + 1) = (LaurentPolynomial.T (-(2 * (r : ℤ) + 1)) -
      LaurentPolynomial.T 1) * quasiRInvIntegralCoeff r := by
  apply IsFractionRing.injective LaurentRing GenericField
  have h1 : -(genericV ^ (-(r : ℤ))) * ((genericV - genericV⁻¹) *
      TauCeti.quantumInteger genericV ((r : ℤ) + 1)) =
      genericV ^ (-(2 * (r : ℤ) + 1)) - genericV := by
    rw [TauCeti.quantumInteger_def, mul_div_cancel₀ _ genericV_sub_inv_ne_zero, neg_mul,
      mul_sub, ← zpow_add₀ genericV_ne_zero, ← zpow_add₀ genericV_ne_zero,
      show -(r : ℤ) + ((r : ℤ) + 1) = 1 by ring, zpow_one,
      show -(r : ℤ) + -((r : ℤ) + 1) = -(2 * (r : ℤ) + 1) by ring, neg_sub]
  simp only [quasiRInvIntegralCoeff, lT, map_mul, map_sub, map_neg, map_one, map_pow, algebraMap_T,
    algebraMap_laurentQuantumFactorial, Nat.add_sub_cancel, mul_pred_div_two_succ, Nat.cast_add,
    TauCeti.quantumFactorial_succ, pow_succ]
  rw [show -(((r * (r - 1) / 2 : ℕ) : ℤ) + (r : ℤ)) =
      -((r * (r - 1) / 2 : ℕ) : ℤ) + -(r : ℤ) by ring,
    zpow_add₀ genericV_ne_zero, zpow_one, zpow_neg_one]
  linear_combination ((-1 : GenericField) ^ r * genericV ^ (-((r * (r - 1) / 2 : ℕ) : ℤ)) *
    (genericV - genericV⁻¹) ^ r * TauCeti.quantumFactorial genericV r) * h1

/-- Homogeneous degree-$r$ component $\Theta_r = c_r (F^{(r)} \otimes_{\mathcal{A}} E^{(r)})$. -/
def quasiRComponent (r : ℕ) : lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum :=
  quasiRIntegralCoeff r • (sl2IntegralFDiv r ⊗ₜ[LaurentRing] sl2IntegralEDiv r)

/-- Definitional formula for `quasiRComponent`. -/
theorem quasiRComponent_def (r : ℕ) :
    quasiRComponent r =
      quasiRIntegralCoeff r • (sl2IntegralFDiv r ⊗ₜ[LaurentRing] sl2IntegralEDiv r) := by
  rfl

/-- Degree-$0$ quasi-$R$-matrix component equals $1 \otimes 1$. -/
@[simp] theorem quasiRComponent_zero :
    quasiRComponent 0 = (1 : lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum) := by
  rw [quasiRComponent_def, quasiRIntegralCoeff_zero, one_smul, Algebra.TensorProduct.one_def]
  congr 1 <;> (apply Subtype.ext; simp; rfl)

/-- Homogeneous degree-$r$ component $\overline{\Theta}_r = \bar{c}_r (F^{(r)}
\otimes_{\mathcal{A}} E^{(r)})$. -/
def quasiRInvComponent (r : ℕ) : lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum :=
  quasiRInvIntegralCoeff r • (sl2IntegralFDiv r ⊗ₜ[LaurentRing] sl2IntegralEDiv r)

/-- Definitional formula for `quasiRInvComponent`. -/
theorem quasiRInvComponent_def (r : ℕ) :
    quasiRInvComponent r =
      quasiRInvIntegralCoeff r • (sl2IntegralFDiv r ⊗ₜ[LaurentRing] sl2IntegralEDiv r) := by
  rfl

private lemma sl2IntegralEDiv_mul (a b : ℕ) :
    sl2IntegralEDiv a * sl2IntegralEDiv b =
      TauCeti.laurentQuantumBinomial (a + b) a • sl2IntegralEDiv (a + b) := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_smul, sl2IntegralEDiv_val]
  change toGen sl2Datum (eDiv sl2Datum genericV () a) *
    toGen sl2Datum (eDiv sl2Datum genericV () b) = _
  rw [← map_mul, eDiv_mul_eDiv sl2Datum genericV (quantumFactorial_qRoot_genericV_ne_zero _ _ _),
    sl2_qRoot, ← algebraMap_laurentQuantumBinomial, toGen_algebraMap_smul]; rfl

private lemma sl2IntegralFDiv_mul (a b : ℕ) :
    sl2IntegralFDiv a * sl2IntegralFDiv b =
      TauCeti.laurentQuantumBinomial (a + b) a • sl2IntegralFDiv (a + b) := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_smul, sl2IntegralFDiv_val]
  change toGen sl2Datum (fDiv sl2Datum genericV () a) *
    toGen sl2Datum (fDiv sl2Datum genericV () b) = _
  rw [← map_mul, fDiv_mul_fDiv sl2Datum genericV (quantumFactorial_qRoot_genericV_ne_zero _ _ _),
    sl2_qRoot, ← algebraMap_laurentQuantumBinomial, toGen_algebraMap_smul]; rfl

private lemma laurentQuantumFactorial_mul_binomial {N r : ℕ} (hr : r ≤ N) :
    TauCeti.laurentQuantumFactorial r * TauCeti.laurentQuantumFactorial (N - r) *
      TauCeti.laurentQuantumBinomial N r = TauCeti.laurentQuantumFactorial N := by
  apply IsFractionRing.injective LaurentRing GenericField
  simp only [map_mul, algebraMap_laurentQuantumFactorial, algebraMap_laurentQuantumBinomial]
  rw [TauCeti.quantumBinomial_eq_div (genericV_qFac_ne_zero N) hr]
  field_simp [genericV_qFac_ne_zero r, genericV_qFac_ne_zero (N - r)]

private lemma sum_alt_laurentQuantumBinomial (N : ℕ) :
    ∑ r ∈ Finset.range (N + 1), (-1 : LaurentRing) ^ r * lT ((r : ℤ) * ((N : ℤ) - 1)) *
        TauCeti.laurentQuantumBinomial N r = if N = 0 then 1 else 0 := by
  induction N with
  | zero => simp [lT]
  | succ N ih =>
    rcases N with _ | N
    · simp [Finset.sum_range_succ, lT]
    · simp only [Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.cast_zero, zero_mul, lT, LaurentPolynomial.T_zero, mul_one,
        TauCeti.laurentQuantumBinomial_zero_right]
      have hterm : ∀ r ∈ Finset.range (N + 2),
          (-1 : LaurentRing) ^ (r + 1) * lT (((r + 1 : ℕ) : ℤ) * (((N + 2 : ℕ) : ℤ) - 1)) *
            TauCeti.laurentQuantumBinomial (N + 2) (r + 1) =
          -(lT (2 * ((N + 1 : ℕ) : ℤ)) * ((-1 : LaurentRing) ^ r *
            lT ((r : ℤ) * (((N + 1 : ℕ) : ℤ) - 1)) * TauCeti.laurentQuantumBinomial (N + 1) r)) +
          (-1 : LaurentRing) ^ (r + 1) * lT (((r + 1 : ℕ) : ℤ) * (((N + 1 : ℕ) : ℤ) - 1)) *
            TauCeti.laurentQuantumBinomial (N + 1) (r + 1) := fun r _ ↦ by
        rw [TauCeti.laurentQuantumBinomial_succ_succ, mul_add]
        have h1 : lT (((r + 1 : ℕ) : ℤ) * (((N + 2 : ℕ) : ℤ) - 1)) *
            lT (((N + 1 : ℕ) : ℤ) - (r : ℤ)) =
            lT (2 * ((N + 1 : ℕ) : ℤ)) * lT ((r : ℤ) * (((N + 1 : ℕ) : ℤ) - 1)) := by
          simp only [lT, ← LaurentPolynomial.T_add]
          exact congrArg (LaurentPolynomial.T : ℤ → LaurentRing) (by push_cast; ring)
        have h2 : lT (((r + 1 : ℕ) : ℤ) * (((N + 2 : ℕ) : ℤ) - 1)) * lT (-((r : ℤ) + 1)) =
            lT (((r + 1 : ℕ) : ℤ) * (((N + 1 : ℕ) : ℤ) - 1)) := by
          simp only [lT, ← LaurentPolynomial.T_add]
          exact congrArg (LaurentPolynomial.T : ℤ → LaurentRing) (by push_cast; ring)
        congr 1
        · calc (-1 : LaurentRing) ^ (r + 1) * lT (((r + 1 : ℕ) : ℤ) * (((N + 2 : ℕ) : ℤ) - 1)) *
                (LaurentPolynomial.T (((N + 1 : ℕ) : ℤ) - (r : ℤ)) *
                  TauCeti.laurentQuantumBinomial (N + 1) r)
              = -((-1 : LaurentRing) ^ r * (lT (((r + 1 : ℕ) : ℤ) * (((N + 2 : ℕ) : ℤ) - 1)) *
                  lT (((N + 1 : ℕ) : ℤ) - (r : ℤ))) *
                  TauCeti.laurentQuantumBinomial (N + 1) r) := by rw [pow_succ]; ring
            _ = _ := by rw [h1]; ring
        · calc (-1 : LaurentRing) ^ (r + 1) * lT (((r + 1 : ℕ) : ℤ) * (((N + 2 : ℕ) : ℤ) - 1)) *
                (LaurentPolynomial.T (-((r : ℤ) + 1)) *
                  TauCeti.laurentQuantumBinomial (N + 1) (r + 1))
              = (-1 : LaurentRing) ^ (r + 1) *
                  (lT (((r + 1 : ℕ) : ℤ) * (((N + 2 : ℕ) : ℤ) - 1)) * lT (-((r : ℤ) + 1))) *
                  TauCeti.laurentQuantumBinomial (N + 1) (r + 1) := by ring
            _ = _ := by rw [h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, ih, mul_zero, neg_zero, zero_add]
      have hshift :
          (∑ x ∈ Finset.range (N + 2), (-1 : LaurentRing) ^ (x + 1) *
            lT (((x + 1 : ℕ) : ℤ) * (((N + 1 : ℕ) : ℤ) - 1)) *
            TauCeti.laurentQuantumBinomial (N + 1) (x + 1)) + 1 =
          ∑ x ∈ Finset.range (N + 2), (-1 : LaurentRing) ^ x *
            lT ((x : ℤ) * (((N + 1 : ℕ) : ℤ) - 1)) * TauCeti.laurentQuantumBinomial (N + 1) x := by
        have hz : (-1 : LaurentRing) ^ (N + 2) * lT (((N + 2 : ℕ) : ℤ) * (((N + 1 : ℕ) : ℤ) - 1)) *
            TauCeti.laurentQuantumBinomial (N + 1) (N + 2) = 0 := by
          rw [TauCeti.laurentQuantumBinomial_eq_zero_of_lt (Nat.lt_succ_self _), mul_zero]
        rw [Finset.sum_range_succ (n := N + 1), hz, add_zero]; symm; rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.cast_zero, zero_mul, lT, LaurentPolynomial.T_zero, mul_one,
          TauCeti.laurentQuantumBinomial_zero_right]
      rw [hshift, ih]

private lemma quasiR_coeff_mul_inv_sum (N : ℕ) :
    ∑ r ∈ Finset.range (N + 1), quasiRIntegralCoeff r * quasiRInvIntegralCoeff (N - r) *
        (TauCeti.laurentQuantumBinomial N r * TauCeti.laurentQuantumBinomial N r) =
      if N = 0 then 1 else 0 := by
  have hterm : ∀ r ∈ Finset.range (N + 1),
      quasiRIntegralCoeff r * quasiRInvIntegralCoeff (N - r) *
        (TauCeti.laurentQuantumBinomial N r * TauCeti.laurentQuantumBinomial N r) =
      ((-1 : LaurentRing) ^ N * lT (-((N * (N - 1) / 2 : ℕ) : ℤ)) *
          (lT 1 - lT (-1)) ^ N * TauCeti.laurentQuantumFactorial N) *
        ((-1 : LaurentRing) ^ r * lT ((r : ℤ) * ((N : ℤ) - 1)) *
          TauCeti.laurentQuantumBinomial N r) := fun r hr ↦ by
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hexp : ((r * (r - 1) / 2 : ℕ) : ℤ) + -(((N - r) * (N - r - 1) / 2 : ℕ) : ℤ) =
        -((N * (N - 1) / 2 : ℕ) : ℤ) + (r : ℤ) * ((N : ℤ) - 1) := by
      have ha : (2 : ℤ) * ((r * (r - 1) / 2 : ℕ) : ℤ) = ((r * (r - 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
      have hb : (2 : ℤ) * (((N - r) * (N - r - 1) / 2 : ℕ) : ℤ) =
          (((N - r) * (N - r - 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self (N - r)).two_dvd
      have hc : (2 : ℤ) * ((N * (N - 1) / 2 : ℕ) : ℤ) = ((N * (N - 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
      have hr1 : ((r * (r - 1) : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
        cases r <;> [simp; (push_cast; ring)]
      have hnr1 : (((N - r) * (N - r - 1) : ℕ) : ℤ) = ((N : ℤ) - r) * ((N : ℤ) - r - 1) := by
        rcases eq_or_lt_of_le hrN with rfl | _
        · simp
        · rw [Nat.cast_mul, Nat.cast_sub hrN, Nat.cast_sub (by omega : 1 ≤ N - r),
            Nat.cast_sub hrN, Nat.cast_one]
      have hN1 : ((N * (N - 1) : ℕ) : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
        cases N <;> [simp; (push_cast; ring)]
      linarith
    have hsign : (-1 : LaurentRing) ^ (N - r) =
        (-1 : LaurentRing) ^ N * (-1 : LaurentRing) ^ r := by
      have h1 : (-1 : LaurentRing) ^ (N - r) * (-1 : LaurentRing) ^ r = (-1 : LaurentRing) ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hrN]
      calc (-1 : LaurentRing) ^ (N - r)
          = (-1 : LaurentRing) ^ (N - r) * ((-1 : LaurentRing) ^ r * (-1 : LaurentRing) ^ r) := by
            rw [← mul_pow]; simp
        _ = _ := by rw [← mul_assoc, h1]
    have hpow : (lT 1 - lT (-1)) ^ r * (lT 1 - lT (-1)) ^ (N - r) = (lT 1 - lT (-1)) ^ N := by
      rw [← pow_add, Nat.add_sub_of_le hrN]
    have hT : lT ((r * (r - 1) / 2 : ℕ) : ℤ) * lT (-(((N - r) * (N - r - 1) / 2 : ℕ) : ℤ)) =
        lT (-((N * (N - 1) / 2 : ℕ) : ℤ)) * lT ((r : ℤ) * ((N : ℤ) - 1)) := by
      simp only [lT, ← LaurentPolynomial.T_add, hexp]
    simp only [quasiRIntegralCoeff, quasiRInvIntegralCoeff]
    calc _ = (-1) ^ (N - r) * (lT ↑(r * (r - 1) / 2) * lT (-↑((N - r) * (N - r - 1) / 2))) *
            ((lT 1 - lT (-1)) ^ r * (lT 1 - lT (-1)) ^ (N - r)) *
            (TauCeti.laurentQuantumFactorial r * TauCeti.laurentQuantumFactorial (N - r) *
              TauCeti.laurentQuantumBinomial N r) * TauCeti.laurentQuantumBinomial N r := by ring
      _ = _ := by rw [hsign, hT, hpow, laurentQuantumFactorial_mul_binomial hrN]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_alt_laurentQuantumBinomial]
  split_ifs with hN
  · subst hN; simp [lT]
  · simp

/-- Formal right inversion:
$\sum_{r = 0}^N \Theta_r \overline{\Theta}_{N - r} = \delta_{N, 0} (1 \otimes 1)$. -/
theorem sum_quasiRComponent_mul_inv (N : ℕ) :
    ∑ r ∈ Finset.range (N + 1), quasiRComponent r * quasiRInvComponent (N - r) =
      if N = 0 then (1 : lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum) else 0 := by
  have hterm : ∀ r ∈ Finset.range (N + 1),
      quasiRComponent r * quasiRInvComponent (N - r) =
        (quasiRIntegralCoeff r * quasiRInvIntegralCoeff (N - r) *
          (TauCeti.laurentQuantumBinomial N r * TauCeti.laurentQuantumBinomial N r)) •
          (sl2IntegralFDiv N ⊗ₜ[LaurentRing] sl2IntegralEDiv N) := fun r hr ↦ by
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [quasiRComponent, quasiRInvComponent, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, sl2IntegralFDiv_mul, sl2IntegralEDiv_mul,
      Nat.add_sub_of_le hrN, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    congr 1; ring_nf
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, quasiR_coeff_mul_inv_sum]
  split_ifs with hN
  · subst hN; simp only [one_smul, Algebra.TensorProduct.one_def]
    congr 1 <;> (apply Subtype.ext; simp; rfl)
  · simp

/-- Formal left inversion:
$\sum_{r = 0}^N \overline{\Theta}_r \Theta_{N - r} = \delta_{N, 0} (1 \otimes 1)$. -/
theorem sum_quasiRInvComponent_mul (N : ℕ) :
    ∑ r ∈ Finset.range (N + 1), quasiRInvComponent r * quasiRComponent (N - r) =
      if N = 0 then (1 : lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum) else 0 := by
  rw [← sum_quasiRComponent_mul_inv N, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hrN, quasiRComponent, quasiRInvComponent,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
    sl2IntegralFDiv_mul, sl2IntegralEDiv_mul, Nat.sub_add_cancel hrN, Nat.add_sub_of_le hrN,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  have hsym : TauCeti.laurentQuantumBinomial N (N - r) = TauCeti.laurentQuantumBinomial N r := by
    apply IsFractionRing.injective LaurentRing GenericField
    simp only [algebraMap_laurentQuantumBinomial]
    rw [TauCeti.quantumBinomial_eq_div (genericV_qFac_ne_zero N) (Nat.sub_le N r),
      TauCeti.quantumBinomial_eq_div (genericV_qFac_ne_zero N) hrN, Nat.sub_sub_self hrN,
      mul_comm (TauCeti.quantumFactorial genericV (N - r))]
  rw [hsym]; congr 1; ring_nf

private lemma sl2_cartan_pow_comm {u x : QuantizedEnveloping sl2Datum genericV} {s : ℤ}
    (h1 : u * x = genericV ^ s • (x * u)) (m : ℕ) :
    u * x ^ m = genericV ^ (s * (m : ℤ)) • (x ^ m * u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mul_assoc, h1, smul_mul_assoc, mul_assoc x, ih, mul_smul_comm, smul_smul,
      ← zpow_add₀ genericV_ne_zero, ← mul_assoc, ← pow_succ']
    congr 2; push_cast; ring

private lemma sl2_e_mul_fDiv_sub (r : ℕ) :
    (lT (r : ℤ) * (lT 1 - lT (-1))) • (sl2IntegralE * sl2IntegralFDiv (r + 1) -
        sl2IntegralFDiv (r + 1) * sl2IntegralE) =
      sl2IntegralFDiv r * sl2IntegralK - sl2IntegralKInv * sl2IntegralFDiv r := by
  apply Subtype.ext
  have hsub : qRoot sl2Datum genericV () - (qRoot sl2Datum genericV ())⁻¹ ≠ 0 := by
    simpa [sl2_qRoot] using genericV_sub_inv_ne_zero
  have hcomm : e sl2Datum genericV () * fDiv sl2Datum genericV () (r + 1) -
      fDiv sl2Datum genericV () (r + 1) * e sl2Datum genericV () =
      fDiv sl2Datum genericV () r * cartanBrace sl2Datum genericV () (-(r : ℤ)) := by
    have h := eDiv_mul_fDiv_same sl2Datum genericV (i := ()) hsub
      (quantumFactorial_qRoot_genericV_ne_zero sl2Datum () 1)
      (quantumFactorial_qRoot_genericV_ne_zero sl2Datum () (r + 1))
    rw [eDiv_one sl2Datum genericV hsub, show min 1 (r + 1) = 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_zero, Nat.sub_self, eDiv_zero, cartanBinomial_zero, mul_one,
      eDiv_one sl2Datum genericV hsub, Nat.add_sub_cancel, Nat.cast_zero, Nat.cast_one,
      Nat.cast_add, mul_zero, mul_one] at h
    rw [cartanBinomial_one sl2Datum genericV hsub,
      show (2 : ℤ) - 1 - ((r : ℤ) + 1) = -(r : ℤ) by ring] at h; rw [h]; abel
  have hkIf : kInv sl2Datum genericV () * fDiv sl2Datum genericV () r =
      genericV ^ (2 * (r : ℤ)) • (fDiv sl2Datum genericV () r * kInv sl2Datum genericV ()) := by
    have h1 := kInv_mul_f sl2Datum genericV () (); rw [sl2_symm_eq] at h1
    rw [fDiv_def, mul_smul_comm, smul_mul_assoc, sl2_cartan_pow_comm h1 r, smul_comm]
  have hid : (genericV ^ (r : ℤ) * (genericV - genericV⁻¹)) •
      (e sl2Datum genericV () * fDiv sl2Datum genericV () (r + 1) -
        fDiv sl2Datum genericV () (r + 1) * e sl2Datum genericV ()) =
      fDiv sl2Datum genericV () r * k sl2Datum genericV () -
        kInv sl2Datum genericV () * fDiv sl2Datum genericV () r := by
    rw [hcomm, cartanBrace_def, sl2_qRoot, mul_smul_comm, smul_smul,
      mul_assoc (genericV ^ (r : ℤ)), mul_inv_cancel₀ genericV_sub_inv_ne_zero, mul_one,
      mul_sub, mul_smul_comm, mul_smul_comm, smul_sub, smul_smul, smul_smul,
      ← zpow_add₀ genericV_ne_zero, ← zpow_add₀ genericV_ne_zero, add_neg_cancel, zpow_zero,
      one_smul, neg_neg, show (r : ℤ) + (r : ℤ) = 2 * (r : ℤ) by ring, ← hkIf]
  simp only [Subalgebra.coe_smul, Subalgebra.coe_sub, Subalgebra.coe_mul, sl2IntegralE_val,
    sl2IntegralFDiv_val, sl2IntegralK_val, sl2IntegralKInv_val]
  change (lT (r : ℤ) * (lT 1 - lT (-1))) • (toGen sl2Datum (e sl2Datum genericV ()) *
    toGen sl2Datum (fDiv sl2Datum genericV () (r + 1)) -
    toGen sl2Datum (fDiv sl2Datum genericV () (r + 1)) *
      toGen sl2Datum (e sl2Datum genericV ())) = _
  rw [← map_mul, ← map_mul, ← map_sub, ← toGen_algebraMap_smul, map_mul, map_sub, algebraMap_T,
    algebraMap_T, algebraMap_T, zpow_one, zpow_neg_one, hid, map_sub, map_mul, map_mul]; rfl

private lemma sl2_f_mul_eDiv_sub (r : ℕ) :
    (lT (r : ℤ) * (lT 1 - lT (-1))) • (sl2IntegralF * sl2IntegralEDiv (r + 1) -
        sl2IntegralEDiv (r + 1) * sl2IntegralF) =
      sl2IntegralEDiv r * sl2IntegralKInv - sl2IntegralK * sl2IntegralEDiv r := by
  apply Subtype.ext
  have hsub : qRoot sl2Datum genericV () - (qRoot sl2Datum genericV ())⁻¹ ≠ 0 := by
    simpa [sl2_qRoot] using genericV_sub_inv_ne_zero
  have hcomm : f sl2Datum genericV () * eDiv sl2Datum genericV () (r + 1) -
      eDiv sl2Datum genericV () (r + 1) * f sl2Datum genericV () =
      -(cartanBrace sl2Datum genericV () (-(r : ℤ)) * eDiv sl2Datum genericV () r) := by
    have h := eDiv_mul_fDiv_same sl2Datum genericV (i := ()) hsub
      (quantumFactorial_qRoot_genericV_ne_zero sl2Datum () (r + 1))
      (quantumFactorial_qRoot_genericV_ne_zero sl2Datum () 1)
    rw [fDiv_one sl2Datum genericV hsub, show min (r + 1) 1 = 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_zero, Nat.sub_self, fDiv_zero, cartanBinomial_zero, one_mul, mul_one,
      fDiv_one sl2Datum genericV hsub, Nat.add_sub_cancel, Nat.cast_zero, Nat.cast_one,
      Nat.cast_add, mul_zero, mul_one] at h
    rw [cartanBinomial_one sl2Datum genericV hsub,
      show (2 : ℤ) - ((r : ℤ) + 1) - 1 = -(r : ℤ) by ring] at h; rw [h]; abel
  have hkIe : kInv sl2Datum genericV () * eDiv sl2Datum genericV () r =
      genericV ^ (-2 * (r : ℤ)) • (eDiv sl2Datum genericV () r * kInv sl2Datum genericV ()) := by
    have h1 := kInv_mul_e sl2Datum genericV () (); rw [sl2_symm_eq] at h1
    rw [eDiv_def, mul_smul_comm, smul_mul_assoc, sl2_cartan_pow_comm h1 r, smul_comm]
  have hid : (genericV ^ (r : ℤ) * (genericV - genericV⁻¹)) •
      (f sl2Datum genericV () * eDiv sl2Datum genericV () (r + 1) -
        eDiv sl2Datum genericV () (r + 1) * f sl2Datum genericV ()) =
      eDiv sl2Datum genericV () r * kInv sl2Datum genericV () -
        k sl2Datum genericV () * eDiv sl2Datum genericV () r := by
    rw [hcomm, cartanBrace_def, sl2_qRoot, smul_neg, smul_mul_assoc, smul_smul,
      mul_assoc (genericV ^ (r : ℤ)), mul_inv_cancel₀ genericV_sub_inv_ne_zero, mul_one,
      sub_mul, smul_mul_assoc, smul_mul_assoc, smul_sub, smul_smul, smul_smul,
      ← zpow_add₀ genericV_ne_zero, ← zpow_add₀ genericV_ne_zero, add_neg_cancel, zpow_zero,
      one_smul, neg_neg, hkIe, smul_smul, ← zpow_add₀ genericV_ne_zero,
      show (r : ℤ) + (r : ℤ) + -2 * (r : ℤ) = 0 by ring, zpow_zero, one_smul, neg_sub]
  simp only [Subalgebra.coe_smul, Subalgebra.coe_sub, Subalgebra.coe_mul, sl2IntegralF_val,
    sl2IntegralEDiv_val, sl2IntegralKInv_val, sl2IntegralK_val]
  change (lT (r : ℤ) * (lT 1 - lT (-1))) • (toGen sl2Datum (f sl2Datum genericV ()) *
    toGen sl2Datum (eDiv sl2Datum genericV () (r + 1)) -
    toGen sl2Datum (eDiv sl2Datum genericV () (r + 1)) *
      toGen sl2Datum (f sl2Datum genericV ())) = _
  rw [← map_mul, ← map_mul, ← map_sub, ← toGen_algebraMap_smul, map_mul, map_sub, algebraMap_T,
    algebraMap_T, algebraMap_T, zpow_one, zpow_neg_one, hid, map_sub, map_mul, map_mul]; rfl

private lemma sl2_eDiv_mul_e (r : ℕ) :
    sl2IntegralEDiv r * sl2IntegralE =
      TauCeti.laurentQuantumInteger ((r : ℤ) + 1) • sl2IntegralEDiv (r + 1) ∧
    sl2IntegralE * sl2IntegralEDiv r =
      TauCeti.laurentQuantumInteger ((r : ℤ) + 1) • sl2IntegralEDiv (r + 1) := by
  have hsub : qRoot sl2Datum genericV () - (qRoot sl2Datum genericV ())⁻¹ ≠ 0 := by
    simpa [sl2_qRoot] using genericV_sub_inv_ne_zero
  have h1 : sl2IntegralEDiv r * sl2IntegralE =
      TauCeti.laurentQuantumInteger ((r : ℤ) + 1) • sl2IntegralEDiv (r + 1) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_smul, sl2IntegralEDiv_val, sl2IntegralE_val]
    change toGen sl2Datum (eDiv sl2Datum genericV () r) *
      toGen sl2Datum (e sl2Datum genericV ()) = _
    rw [← map_mul, ← eDiv_one sl2Datum genericV hsub,
      eDiv_mul_eDiv sl2Datum genericV (quantumFactorial_qRoot_genericV_ne_zero _ _ _), sl2_qRoot,
      TauCeti.quantumBinomial_eq_div (genericV_qFac_ne_zero (r + 1)) (Nat.le_succ r),
      Nat.add_sub_cancel_left, TauCeti.quantumFactorial_succ,
      show TauCeti.quantumFactorial genericV 1 = 1 by
        simp [TauCeti.quantumFactorial_succ, TauCeti.quantumInteger_one genericV_sub_inv_ne_zero],
      mul_one, mul_div_cancel_left₀ _ (genericV_qFac_ne_zero r),
      ← algebraMap_laurentQuantumInteger, toGen_algebraMap_smul]; rfl
  refine ⟨h1, ?_⟩; rw [← h1]; apply Subtype.ext
  simp only [Subalgebra.coe_mul, sl2IntegralE_val, sl2IntegralEDiv_val]
  change toGen sl2Datum (e sl2Datum genericV ()) * toGen sl2Datum (eDiv sl2Datum genericV () r) =
    toGen sl2Datum (eDiv sl2Datum genericV () r) * toGen sl2Datum (e sl2Datum genericV ())
  rw [← map_mul, ← map_mul, eDiv_def, mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ]

private lemma sl2_fDiv_mul_f (r : ℕ) :
    sl2IntegralFDiv r * sl2IntegralF =
      TauCeti.laurentQuantumInteger ((r : ℤ) + 1) • sl2IntegralFDiv (r + 1) ∧
    sl2IntegralF * sl2IntegralFDiv r =
      TauCeti.laurentQuantumInteger ((r : ℤ) + 1) • sl2IntegralFDiv (r + 1) := by
  have hsub : qRoot sl2Datum genericV () - (qRoot sl2Datum genericV ())⁻¹ ≠ 0 := by
    simpa [sl2_qRoot] using genericV_sub_inv_ne_zero
  have h1 : sl2IntegralFDiv r * sl2IntegralF =
      TauCeti.laurentQuantumInteger ((r : ℤ) + 1) • sl2IntegralFDiv (r + 1) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_smul, sl2IntegralFDiv_val, sl2IntegralF_val]
    change toGen sl2Datum (fDiv sl2Datum genericV () r) *
      toGen sl2Datum (f sl2Datum genericV ()) = _
    rw [← map_mul, ← fDiv_one sl2Datum genericV hsub,
      fDiv_mul_fDiv sl2Datum genericV (quantumFactorial_qRoot_genericV_ne_zero _ _ _), sl2_qRoot,
      TauCeti.quantumBinomial_eq_div (genericV_qFac_ne_zero (r + 1)) (Nat.le_succ r),
      Nat.add_sub_cancel_left, TauCeti.quantumFactorial_succ,
      show TauCeti.quantumFactorial genericV 1 = 1 by
        simp [TauCeti.quantumFactorial_succ, TauCeti.quantumInteger_one genericV_sub_inv_ne_zero],
      mul_one, mul_div_cancel_left₀ _ (genericV_qFac_ne_zero r),
      ← algebraMap_laurentQuantumInteger, toGen_algebraMap_smul]; rfl
  refine ⟨h1, ?_⟩; rw [← h1]; apply Subtype.ext
  simp only [Subalgebra.coe_mul, sl2IntegralF_val, sl2IntegralFDiv_val]
  change toGen sl2Datum (f sl2Datum genericV ()) * toGen sl2Datum (fDiv sl2Datum genericV () r) =
    toGen sl2Datum (fDiv sl2Datum genericV () r) * toGen sl2Datum (f sl2Datum genericV ())
  rw [← map_mul, ← map_mul, fDiv_def, mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ]

private lemma quasiRIntegralCoeff_succ_factor (r : ℕ) :
    quasiRIntegralCoeff (r + 1) =
      quasiRIntegralCoeff r * TauCeti.laurentQuantumInteger ((r : ℤ) + 1) *
        (lT (r : ℤ) * (lT 1 - lT (-1))) := by
  apply IsFractionRing.injective LaurentRing GenericField
  simp only [quasiRIntegralCoeff, lT, map_mul, map_sub, map_pow, algebraMap_T,
    algebraMap_laurentQuantumFactorial, algebraMap_laurentQuantumInteger, Nat.add_sub_cancel,
    mul_pred_div_two_succ, Nat.cast_add, zpow_add₀ genericV_ne_zero,
    TauCeti.quantumFactorial_succ, pow_succ]; ring

/-- Degree-by-degree $E$-intertwining identity for $\Theta_r$. -/
theorem quasiRComponent_intertwine_e (r : ℕ) :
    (sl2IntegralE ⊗ₜ[LaurentRing] (1 : lusztigForm sl2Datum)) * quasiRComponent (r + 1) -
      quasiRComponent (r + 1) * (sl2IntegralE ⊗ₜ[LaurentRing] (1 : lusztigForm sl2Datum)) =
    quasiRComponent r * (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralE) -
      (sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralE) * quasiRComponent r := by
  simp only [quasiRComponent, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← smul_sub, ← TensorProduct.sub_tmul]
  rw [quasiRIntegralCoeff_succ_factor, mul_smul, TensorProduct.smul_tmul', sl2_e_mul_fDiv_sub,
    (sl2_eDiv_mul_e r).1, (sl2_eDiv_mul_e r).2]
  simp only [TensorProduct.tmul_smul, TensorProduct.sub_tmul, smul_sub, smul_smul]

/-- Degree-by-degree $F$-intertwining identity for $\Theta_r$. -/
theorem quasiRComponent_intertwine_f (r : ℕ) :
    ((1 : lusztigForm sl2Datum) ⊗ₜ[LaurentRing] sl2IntegralF) * quasiRComponent (r + 1) -
      quasiRComponent (r + 1) * ((1 : lusztigForm sl2Datum) ⊗ₜ[LaurentRing] sl2IntegralF) =
    quasiRComponent r * (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralKInv) -
      (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralK) * quasiRComponent r := by
  simp only [quasiRComponent, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← smul_sub, ← TensorProduct.tmul_sub]
  rw [quasiRIntegralCoeff_succ_factor, mul_smul, ← TensorProduct.tmul_smul, sl2_f_mul_eDiv_sub,
    (sl2_fDiv_mul_f r).1, (sl2_fDiv_mul_f r).2]
  simp only [TensorProduct.smul_tmul', TensorProduct.tmul_sub, smul_sub, smul_smul]

/-- Cartan $K$-intertwining identity: $(K \otimes K)\Theta_r = \Theta_r (K \otimes K)$. -/
theorem quasiRComponent_intertwine_k (r : ℕ) :
    (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralK) * quasiRComponent r =
      quasiRComponent r * (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralK) := by
  have hkF : sl2IntegralK * sl2IntegralFDiv r =
      lT (-2 * (r : ℤ)) • (sl2IntegralFDiv r * sl2IntegralK) := by
    apply Subtype.ext; have h1 := k_mul_f sl2Datum genericV () (); rw [sl2_symm_eq] at h1
    simp only [Subalgebra.coe_mul, Subalgebra.coe_smul, sl2IntegralK_val, sl2IntegralFDiv_val]
    change toGen sl2Datum (k sl2Datum genericV ()) *
      toGen sl2Datum (fDiv sl2Datum genericV () r) = _
    rw [← map_mul, fDiv_def, mul_smul_comm, sl2_cartan_pow_comm h1 r, smul_comm,
      ← smul_mul_assoc, ← fDiv_def, toGen_v_zpow_smul, map_mul]; rfl
  have hkE : sl2IntegralK * sl2IntegralEDiv r =
      lT (2 * (r : ℤ)) • (sl2IntegralEDiv r * sl2IntegralK) := by
    apply Subtype.ext; have h1 := k_mul_e sl2Datum genericV () (); rw [sl2_symm_eq] at h1
    simp only [Subalgebra.coe_mul, Subalgebra.coe_smul, sl2IntegralK_val, sl2IntegralEDiv_val]
    change toGen sl2Datum (k sl2Datum genericV ()) *
      toGen sl2Datum (eDiv sl2Datum genericV () r) = _
    rw [← map_mul, eDiv_def, mul_smul_comm, sl2_cartan_pow_comm h1 r, smul_comm,
      ← smul_mul_assoc, ← eDiv_def, toGen_v_zpow_smul, map_mul]; rfl
  simp only [quasiRComponent, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, hkF, hkE, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul, lT]
  rw [mul_left_comm (LaurentPolynomial.T (2 * (r : ℤ))), ← LaurentPolynomial.T_add,
    show 2 * (r : ℤ) + -2 * (r : ℤ) = 0 by ring, LaurentPolynomial.T_zero, mul_one]

/-- Inverse Cartan $K^{-1}$-intertwining identity. -/
theorem quasiRComponent_intertwine_kInv (r : ℕ) :
    (sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralKInv) * quasiRComponent r =
      quasiRComponent r * (sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralKInv) := by
  have hkI_mul : (sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralKInv) *
      (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralK) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
    congr 1 <;> (apply Subtype.ext
                 simp only [Subalgebra.coe_mul, OneMemClass.coe_one, sl2IntegralKInv_val,
                   sl2IntegralK_val]
                 change toGen sl2Datum _ * toGen sl2Datum _ = 1
                 rw [← map_mul, kInv_mul_k, map_one])
  have hmul_kI : (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralK) *
      (sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralKInv) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
    congr 1 <;> (apply Subtype.ext
                 simp only [Subalgebra.coe_mul, OneMemClass.coe_one, sl2IntegralK_val,
                   sl2IntegralKInv_val]
                 change toGen sl2Datum _ * toGen sl2Datum _ = 1
                 rw [← map_mul, k_mul_kInv, map_one])
  have h := congrArg (fun z ↦ (sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralKInv) * z *
    (sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralKInv)) (quasiRComponent_intertwine_k r)
  simp only [← mul_assoc, hkI_mul, one_mul] at h
  rw [mul_assoc _ (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralK), hmul_kI, mul_one] at h; exact h.symm

/-- Uniqueness of the rank-one integral quasi-$R$-matrix coefficients. -/
theorem quasiRIntegralCoeff_unique (d : ℕ → LaurentRing) (hd0 : d 0 = 1)
    (hdE : ∀ r : ℕ,
      (sl2IntegralE ⊗ₜ[LaurentRing] (1 : lusztigForm sl2Datum)) *
          (d (r + 1) • (sl2IntegralFDiv (r + 1) ⊗ₜ[LaurentRing] sl2IntegralEDiv (r + 1))) -
        (d (r + 1) • (sl2IntegralFDiv (r + 1) ⊗ₜ[LaurentRing] sl2IntegralEDiv (r + 1))) *
          (sl2IntegralE ⊗ₜ[LaurentRing] (1 : lusztigForm sl2Datum)) =
      (d r • (sl2IntegralFDiv r ⊗ₜ[LaurentRing] sl2IntegralEDiv r)) *
          (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralE) -
        (sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralE) *
          (d r • (sl2IntegralFDiv r ⊗ₜ[LaurentRing] sl2IntegralEDiv r))) :
    ∀ r : ℕ, d r = quasiRIntegralCoeff r := by
  intro r; induction r with
  | zero => rw [hd0, quasiRIntegralCoeff_zero]
  | succ r ih =>
    have hdiff : (d (r + 1) - quasiRIntegralCoeff (r + 1)) •
        ((sl2IntegralE ⊗ₜ[LaurentRing] (1 : lusztigForm sl2Datum)) *
            (sl2IntegralFDiv (r + 1) ⊗ₜ[LaurentRing] sl2IntegralEDiv (r + 1)) -
          (sl2IntegralFDiv (r + 1) ⊗ₜ[LaurentRing] sl2IntegralEDiv (r + 1)) *
            (sl2IntegralE ⊗ₜ[LaurentRing] (1 : lusztigForm sl2Datum))) = 0 := by
      have h1 := hdE r; rw [ih] at h1
      have heq := h1.trans (quasiRComponent_intertwine_e r).symm
      simp only [quasiRComponent, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub] at heq
      rw [sub_smul, sub_eq_zero]; exact heq
    have hact := congrArg (fun z ↦ ladderTensorAction (r + 1) (r + 1) z
      (integralLadderBasis (r + 1) 0 ⊗ₜ[LaurentRing]
        integralLadderBasis (r + 1) (Fin.last (r + 1)))) hdiff
    simp only [map_smul, map_sub, map_mul, map_zero, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.zero_apply, mul_apply_eq_comp, ladderTensorAction_tmul, map_one,
      one_apply_eq_self] at hact
    have hE0 : integralLadderAction (r + 1) sl2IntegralE (integralLadderBasis (r + 1) 0) = 0 := by
      ext j; rw [integralLadderAction_e]; split_ifs with h
      · simp
      · rfl
    have hF1 : integralLadderAction (r + 1) (sl2IntegralFDiv (r + 1))
        (integralLadderBasis (r + 1) 0) = integralLadderBasis (r + 1) (Fin.last (r + 1)) := by
      ext j; rw [integralLadderAction_fDiv]
      by_cases hj : j = Fin.last (r + 1)
      · subst hj; split_ifs with h1
        · simp
        · exfalso; simp at h1
      · simp only [integralLadderBasis_apply, Pi.single_eq_of_ne hj]
        split_ifs with h1
        · exfalso; exact hj (Fin.ext (by have := Fin.isLt j; simp; omega))
        · rfl
    have hE1 : integralLadderAction (r + 1) sl2IntegralE
        (integralLadderBasis (r + 1) (Fin.last (r + 1))) ⟨r, by omega⟩ = 1 := by
      rw [integralLadderAction_e]
      simp only [Nat.le_refl, ↓reduceDIte, integralLadderBasis_apply,
        show (⟨r + 1, by omega⟩ : Fin (r + 2)) = Fin.last (r + 1) by ext; rfl,
        Pi.single_eq_same, mul_one]
      rw [show ((r + 1 : ℕ) : ℤ) - (r : ℤ) = 1 by push_cast; ring,
        TauCeti.laurentQuantumInteger_one]
    have hEr : integralLadderAction (r + 1) (sl2IntegralEDiv (r + 1))
        (integralLadderBasis (r + 1) (Fin.last (r + 1))) 0 = 1 := by
      rw [integralLadderAction_eDiv]; split_ifs
      · simp [Fin.last]
      · exfalso; simp at *
    rw [hF1, hE0, map_zero, TensorProduct.zero_tmul, sub_zero] at hact
    let ev : (IntegralLadder (r + 1) ⊗[LaurentRing] IntegralLadder (r + 1)) →ₗ[LaurentRing]
        LaurentRing :=
      TensorProduct.lift (LinearMap.mk₂ LaurentRing (fun f g ↦ f ⟨r, by omega⟩ * g 0)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
    have hev := congrArg ev hact
    simp only [ev, map_smul, map_zero, TensorProduct.lift.tmul, LinearMap.mk₂_apply, hE1, hEr,
      mul_one, smul_eq_mul] at hev
    exact sub_eq_zero.mp hev

-- Non-vacuity and non-degeneracy witnesses
example : quasiRIntegralCoeff 1 ≠ 0 := by
  rw [quasiRIntegralCoeff_succ 0, quasiRIntegralCoeff_zero, mul_one]
  intro h
  have hc := congrArg (fun p : LaurentRing ↦ p.coeff 1) h
  simp at hc

end RankOneQuasiR

end PaperLib.DrinfeldJimbo.Lusztig
