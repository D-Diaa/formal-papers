/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.LusztigBraidAutomorphisms

import Mathlib.Tactic.Ring
import PaperLib.Algebra.OreExtension.QuantumBorelTowerInterop.UqSl2OreBorelDrinfeldJimboBridge

/-!
# Integral Weyl/Ladder Modules and Braid Operators for $U_{\mathcal{A}}(\mathfrak{sl}_2)$

This module defines the divided-power generators $E^{(r)}, F^{(r)}, E, F, K, K^{-1}$ in
$U_{\mathcal{A}}(\mathfrak{sl}_2)$, the free rank-$(m + 1)$ integral Weyl/ladder modules
$L_{\mathcal{A}}(m) = \mathrm{Fin}(m + 1) \to \mathcal{A}$ with their canonical
$U_{\mathcal{A}}(\mathfrak{sl}_2)$-module action, and the integral Lusztig braid operators
$T_m : L_{\mathcal{A}}(m) \to L_{\mathcal{A}}(m)$ intertwining `sl2BraidIntegral`.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `sl2IntegralEDiv`, `sl2IntegralFDiv`, `sl2IntegralE`, `sl2IntegralF`, `sl2IntegralK`,
  `sl2IntegralKInv`.
* `IntegralLadder`, `integralLadderBasis`, `integralLadderAction`, `integralLadderAction_eDiv`,
  `integralLadderAction_fDiv`, `integralLadderAction_k`, `integralLadderAction_kInv`,
  `integralLadderAction_eDiv_zero_of_lt`, `integralLadderAction_fDiv_zero_of_lt`.
* `ladderBraidIntegral`, `ladderBraidIntegral_apply`, `ladderBraidIntegral_basis`,
  `ladderBraidIntegral_smul`, `ladderTensorAction`, `ladderTensorAction_tmul`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89–113,
  doi:10.1007/BF00147341.
* G. Lusztig, *Introduction to Quantum Groups*, Modern Birkhäuser Classics, Birkhäuser Boston,
  2010, doi:10.1007/978-0-8176-4717-9.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1995,
  doi:10.1090/gsm/006.

## Tags

quantum group, Lusztig integral form, Weyl module, braid operator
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

/-- The divided power $E^{(r)}$ in $U_{\mathcal{A}}(\mathfrak{sl}_2)$. -/
def sl2IntegralEDiv (r : ℕ) : lusztigForm sl2Datum :=
  ⟨(eDiv sl2Datum genericV () r : GenericEnveloping sl2Datum), eDiv_mem_lusztigForm sl2Datum () r⟩

/-- The divided power $F^{(r)}$ in $U_{\mathcal{A}}(\mathfrak{sl}_2)$. -/
def sl2IntegralFDiv (r : ℕ) : lusztigForm sl2Datum :=
  ⟨(fDiv sl2Datum genericV () r : GenericEnveloping sl2Datum), fDiv_mem_lusztigForm sl2Datum () r⟩

/-- The generator $E$ in $U_{\mathcal{A}}(\mathfrak{sl}_2)$. -/
def sl2IntegralE : lusztigForm sl2Datum :=
  ⟨(e sl2Datum genericV () : GenericEnveloping sl2Datum), by
    have h := eDiv_mem_lusztigForm sl2Datum () 1
    rwa [eDiv_one sl2Datum genericV (by simpa [sl2_qRoot] using genericV_sub_inv_ne_zero)] at h⟩

/-- The generator $F$ in $U_{\mathcal{A}}(\mathfrak{sl}_2)$. -/
def sl2IntegralF : lusztigForm sl2Datum :=
  ⟨(f sl2Datum genericV () : GenericEnveloping sl2Datum), by
    have h := fDiv_mem_lusztigForm sl2Datum () 1
    rwa [fDiv_one sl2Datum genericV (by simpa [sl2_qRoot] using genericV_sub_inv_ne_zero)] at h⟩

/-- The generator $K$ in $U_{\mathcal{A}}(\mathfrak{sl}_2)$. -/
def sl2IntegralK : lusztigForm sl2Datum :=
  ⟨(k sl2Datum genericV () : GenericEnveloping sl2Datum), k_mem_lusztigForm sl2Datum ()⟩

/-- The generator $K^{-1}$ in $U_{\mathcal{A}}(\mathfrak{sl}_2)$. -/
def sl2IntegralKInv : lusztigForm sl2Datum :=
  ⟨(kInv sl2Datum genericV () : GenericEnveloping sl2Datum), kInv_mem_lusztigForm sl2Datum ()⟩

@[simp] theorem sl2IntegralEDiv_one : sl2IntegralEDiv 1 = sl2IntegralE := by
  apply Subtype.ext; change (eDiv sl2Datum genericV () 1 : GenericEnveloping sl2Datum) = _
  rw [eDiv_one sl2Datum genericV (by simpa [sl2_qRoot] using genericV_sub_inv_ne_zero)]; rfl

@[simp] theorem sl2IntegralFDiv_one : sl2IntegralFDiv 1 = sl2IntegralF := by
  apply Subtype.ext; change (fDiv sl2Datum genericV () 1 : GenericEnveloping sl2Datum) = _
  rw [fDiv_one sl2Datum genericV (by simpa [sl2_qRoot] using genericV_sub_inv_ne_zero)]; rfl

/-- Underlying value of `sl2IntegralEDiv r` in `GenericEnveloping sl2Datum`. -/
@[simp] theorem sl2IntegralEDiv_val (r : ℕ) :
    ((sl2IntegralEDiv r : lusztigForm sl2Datum) : GenericEnveloping sl2Datum) =
      (eDiv sl2Datum genericV () r : GenericEnveloping sl2Datum) := by rfl

/-- Underlying value of `sl2IntegralFDiv r` in `GenericEnveloping sl2Datum`. -/
@[simp] theorem sl2IntegralFDiv_val (r : ℕ) :
    ((sl2IntegralFDiv r : lusztigForm sl2Datum) : GenericEnveloping sl2Datum) =
      (fDiv sl2Datum genericV () r : GenericEnveloping sl2Datum) := by rfl

/-- Underlying value of `sl2IntegralE` in `GenericEnveloping sl2Datum`. -/
@[simp] theorem sl2IntegralE_val :
    ((sl2IntegralE : lusztigForm sl2Datum) : GenericEnveloping sl2Datum) =
      (e sl2Datum genericV () : GenericEnveloping sl2Datum) := by rfl

/-- Underlying value of `sl2IntegralF` in `GenericEnveloping sl2Datum`. -/
@[simp] theorem sl2IntegralF_val :
    ((sl2IntegralF : lusztigForm sl2Datum) : GenericEnveloping sl2Datum) =
      (f sl2Datum genericV () : GenericEnveloping sl2Datum) := by rfl

/-- Underlying value of `sl2IntegralK` in `GenericEnveloping sl2Datum`. -/
@[simp] theorem sl2IntegralK_val :
    ((sl2IntegralK : lusztigForm sl2Datum) : GenericEnveloping sl2Datum) =
      (k sl2Datum genericV () : GenericEnveloping sl2Datum) := by rfl

/-- Underlying value of `sl2IntegralKInv` in `GenericEnveloping sl2Datum`. -/
@[simp] theorem sl2IntegralKInv_val :
    ((sl2IntegralKInv : lusztigForm sl2Datum) : GenericEnveloping sl2Datum) =
      (kInv sl2Datum genericV () : GenericEnveloping sl2Datum) := by rfl

private def genK (m : ℕ) : Module.End GenericField (Fin (m + 1) → GenericField) where
  toFun f j := genericV ^ ((m : ℤ) - 2 * (j : ℤ)) * f j
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def genKInv (m : ℕ) : Module.End GenericField (Fin (m + 1) → GenericField) where
  toFun f j := genericV ^ (2 * (j : ℤ) - (m : ℤ)) * f j
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def genF (m : ℕ) : Module.End GenericField (Fin (m + 1) → GenericField) where
  toFun f j := if h : 1 ≤ (j : ℕ) then
    TauCeti.quantumInteger genericV (j : ℤ) * f ⟨j - 1, by omega⟩ else 0
  map_add' _ _ := funext fun j ↦ by simp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' _ _ := funext fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> [ring; simp]

private def genE (m : ℕ) : Module.End GenericField (Fin (m + 1) → GenericField) where
  toFun f j := if h : (j : ℕ) + 1 ≤ m then
    TauCeti.quantumInteger genericV ((m : ℤ) - (j : ℤ)) * f ⟨j + 1, by omega⟩ else 0
  map_add' _ _ := funext fun j ↦ by simp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' _ _ := funext fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> [ring; simp]

private lemma qInt_ladder_comm (a b : ℤ) :
    TauCeti.quantumInteger genericV a * TauCeti.quantumInteger genericV (b + 1) -
      TauCeti.quantumInteger genericV b * TauCeti.quantumInteger genericV (a + 1) =
    (genericV - genericV⁻¹)⁻¹ * (genericV ^ (a - b) - genericV ^ (b - a)) := by
  have hnum : (genericV ^ a - genericV ^ (-a)) * (genericV ^ (b + 1) - genericV ^ (-(b + 1))) -
      (genericV ^ b - genericV ^ (-b)) * (genericV ^ (a + 1) - genericV ^ (-(a + 1))) =
      (genericV - genericV⁻¹) * (genericV ^ (a - b) - genericV ^ (b - a)) := by
    simp only [mul_sub, sub_mul, ← zpow_add₀ genericV_ne_zero]
    rw [show a + (b + 1) = b + (a + 1) by ring, show -a + -(b + 1) = -b + -(a + 1) by ring,
      show a + -(b + 1) = -1 + (a - b) by ring, show -a + (b + 1) = 1 + (b - a) by ring,
      show b + -(a + 1) = -1 + (b - a) by ring, show -b + (a + 1) = 1 + (a - b) by ring]
    simp only [zpow_add₀ genericV_ne_zero, zpow_neg_one, zpow_one]; ring
  simp only [TauCeti.quantumInteger_def]
  rw [div_mul_div_comm, div_mul_div_comm, div_sub_div_same, hnum, div_eq_mul_inv, mul_inv,
    ← mul_assoc, mul_comm ((genericV - genericV⁻¹) * _), ← mul_assoc (genericV - genericV⁻¹)⁻¹,
    inv_mul_cancel₀ genericV_sub_inv_ne_zero, one_mul, mul_comm]

private def genLadderHom (m : ℕ) :
    QuantizedEnveloping sl2Datum genericV →ₐ[GenericField]
      Module.End GenericField (Fin (m + 1) → GenericField) :=
  lift sl2Datum genericV (fun _ ↦ genE m) (fun _ ↦ genF m) (fun _ ↦ genK m) (fun _ ↦ genKInv m)
    ⟨fun _ ↦ LinearMap.ext fun f ↦ funext fun j ↦ by
       simp only [mul_apply_eq_comp, one_apply_eq_self, genK, genKInv, LinearMap.coe_mk,
         AddHom.coe_mk, ← mul_assoc, ← zpow_add₀ genericV_ne_zero]
       rw [show (m : ℤ) - 2 * (j : ℤ) + (2 * (j : ℤ) - (m : ℤ)) = 0 by ring, zpow_zero, one_mul],
     fun _ ↦ LinearMap.ext fun f ↦ funext fun j ↦ by
       simp only [mul_apply_eq_comp, one_apply_eq_self, genK, genKInv, LinearMap.coe_mk,
         AddHom.coe_mk, ← mul_assoc, ← zpow_add₀ genericV_ne_zero]
       rw [show 2 * (j : ℤ) - (m : ℤ) + ((m : ℤ) - 2 * (j : ℤ)) = 0 by ring, zpow_zero, one_mul],
     fun _ _ ↦ rfl,
     fun _ _ ↦ LinearMap.ext fun f ↦ funext fun j ↦ by
       simp only [mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, genK, genE,
         LinearMap.coe_mk, AddHom.coe_mk]; rw [sl2_symm_eq]
       split_ifs with h
       · rw [show (m : ℤ) - 2 * (j : ℤ) =
             2 + ((m : ℤ) - 2 * (((j : ℕ) + 1 : ℕ) : ℤ)) by push_cast; ring,
           zpow_add₀ genericV_ne_zero]; ring
       · rw [mul_zero, mul_zero],
     fun _ _ ↦ LinearMap.ext fun f ↦ funext fun j ↦ by
       simp only [mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, genK, genF,
         LinearMap.coe_mk, AddHom.coe_mk]; rw [sl2_symm_eq]
       split_ifs with h
       · rw [show (m : ℤ) - 2 * (j : ℤ) =
             -2 + ((m : ℤ) - 2 * (((j : ℕ) - 1 : ℕ) : ℤ)) by omega,
           zpow_add₀ genericV_ne_zero]; ring
       · rw [mul_zero, mul_zero],
     fun _ ↦ LinearMap.ext fun f ↦ funext fun j ↦ by
       simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply,
         smul_eq_mul]
       rw [sl2_qRoot]
       change genE m (genF m f) j - genF m (genE m f) j =
         (genericV - genericV⁻¹)⁻¹ * (genK m f j - genKInv m f j)
       have hEF : genE m (genF m f) j = TauCeti.quantumInteger genericV ((m : ℤ) - (j : ℤ)) *
           TauCeti.quantumInteger genericV ((j : ℤ) + 1) * f j := by
         simp only [genE, genF, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs
         · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; ring
         · exfalso; omega
         · rw [show (j : ℕ) = m by omega, sub_self, TauCeti.quantumInteger_zero, zero_mul, zero_mul]
       have hFE : genF m (genE m f) j = TauCeti.quantumInteger genericV (j : ℤ) *
           TauCeti.quantumInteger genericV ((m : ℤ) - (j : ℤ) + 1) * f j := by
         simp only [genE, genF, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs with h1
         · rw [show (⟨(j : ℕ) - 1 + 1, by omega⟩ : Fin (m + 1)) = j by ext; simp; omega,
             Nat.cast_sub h1, Nat.cast_one,
             show (m : ℤ) - ((j : ℤ) - 1) = (m : ℤ) - (j : ℤ) + 1 by ring]; ring
         · exfalso; omega
         · rw [show (j : ℕ) = 0 by omega, Nat.cast_zero, TauCeti.quantumInteger_zero, zero_mul,
             zero_mul]
       rw [hEF, hFE, ← sub_mul, qInt_ladder_comm]
       dsimp only [genK, genKInv, LinearMap.coe_mk, AddHom.coe_mk]
       rw [show (m : ℤ) - (j : ℤ) - (j : ℤ) = (m : ℤ) - 2 * (j : ℤ) by ring,
         show (j : ℤ) - ((m : ℤ) - (j : ℤ)) = 2 * (j : ℤ) - (m : ℤ) by ring]; ring,
     fun hij ↦ (hij rfl).elim, fun hij ↦ (hij rfl).elim, fun hij ↦ (hij rfl).elim⟩

private lemma qBinomial_mul_step {n r : ℕ} (hn : n ≥ r + 1) :
    (TauCeti.quantumInteger genericV ((r : ℤ) + 1))⁻¹ *
      TauCeti.quantumInteger genericV (n : ℤ) * TauCeti.quantumBinomial genericV (n - 1) r =
      TauCeti.quantumBinomial genericV n (r + 1) := by
  rw [TauCeti.quantumBinomial_eq_div (genericV_qFac_ne_zero (n - 1)) (by omega),
    TauCeti.quantumBinomial_eq_div (genericV_qFac_ne_zero n) hn]
  have hfac : TauCeti.quantumFactorial genericV n =
      TauCeti.quantumFactorial genericV (n - 1) * TauCeti.quantumInteger genericV (n : ℤ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, TauCeti.quantumFactorial_succ]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring_nf
  have hint : TauCeti.quantumInteger genericV ((r : ℤ) + 1) ≠ 0 := by
    simpa [sl2_qRoot] using
      quantumInteger_qRoot_genericV_ne_zero sl2Datum () (by omega : (r : ℤ) + 1 ≠ 0)
  rw [hfac, show n - (r + 1) = n - 1 - r by omega, TauCeti.quantumFactorial_succ]
  field_simp [hint, genericV_qFac_ne_zero (n - 1), genericV_qFac_ne_zero r,
    genericV_qFac_ne_zero (n - 1 - r)]

private lemma genLadderHom_fDiv (m r : ℕ) (g : Fin (m + 1) → GenericField) (j : Fin (m + 1)) :
    genLadderHom m (fDiv sl2Datum genericV () r) g j =
      if h : r ≤ (j : ℕ) then
        TauCeti.quantumBinomial genericV j r * g ⟨j - r, by omega⟩ else 0 := by
  induction r generalizing j with
  | zero => simp [Fin.eta]
  | succ r ih =>
    have hpow : fDiv sl2Datum genericV () (r + 1) =
        (TauCeti.quantumInteger genericV ((r : ℤ) + 1))⁻¹ •
          (f sl2Datum genericV () * fDiv sl2Datum genericV () r) := by
      rw [fDiv_def, fDiv_def, sl2_qRoot, TauCeti.quantumFactorial_succ, mul_inv, mul_comm,
        ← smul_smul, pow_succ', mul_smul_comm]
    rw [hpow, map_smul, map_mul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      mul_apply_eq_comp, show genLadderHom m (f sl2Datum genericV ()) = genF m from
        lift_f sl2Datum genericV _ _ _ _ _ _]
    simp only [genF, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h1 h2
    · rw [ih]; split_ifs with h3
      · dsimp only [Fin.val_mk]
        rw [show (⟨(j : ℕ) - 1 - r, by omega⟩ : Fin (m + 1)) = ⟨(j : ℕ) - (r + 1), by omega⟩ by
            ext; dsimp only [Fin.val_mk]; omega,
          ← mul_assoc, ← mul_assoc, qBinomial_mul_step h2]
      · exfalso; dsimp only [Fin.val_mk] at h3; omega
    · rw [ih]; split_ifs with h3
      · exfalso; dsimp only [Fin.val_mk] at h3; omega
      · rw [mul_zero, mul_zero]
    · exfalso; omega
    · rw [mul_zero]

private lemma genLadderHom_eDiv (m r : ℕ) (g : Fin (m + 1) → GenericField) (j : Fin (m + 1)) :
    genLadderHom m (eDiv sl2Datum genericV () r) g j =
      if h : (j : ℕ) + r ≤ m then
        TauCeti.quantumBinomial genericV (m - j) r * g ⟨j + r, by omega⟩ else 0 := by
  induction r generalizing j with
  | zero =>
    rw [eDiv_zero, map_one, one_apply_eq_self]
    simp only [Nat.add_zero]; split_ifs with h
    · simp [Fin.eta]
    · exact absurd (Fin.is_le j) h
  | succ r ih =>
    have hpow : eDiv sl2Datum genericV () (r + 1) =
        (TauCeti.quantumInteger genericV ((r : ℤ) + 1))⁻¹ •
          (e sl2Datum genericV () * eDiv sl2Datum genericV () r) := by
      rw [eDiv_def, eDiv_def, sl2_qRoot, TauCeti.quantumFactorial_succ, mul_inv, mul_comm,
        ← smul_smul, pow_succ', mul_smul_comm]
    rw [hpow, map_smul, map_mul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      mul_apply_eq_comp, show genLadderHom m (e sl2Datum genericV ()) = genE m from
        lift_e sl2Datum genericV _ _ _ _ _ _]
    simp only [genE, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h1 h2
    · rw [ih]; split_ifs with h3
      · simp only [← Nat.add_assoc, ← mul_assoc]
        rw [show m - ((j : ℕ) + 1) = (m - j) - 1 by omega, ← Nat.cast_sub (by omega : (j : ℕ) ≤ m),
          qBinomial_mul_step (by omega)]
        congr 2; ext; dsimp only [Fin.val_mk]; omega
      · exfalso; dsimp only [Fin.val_mk] at h3; omega
    · rw [ih]; split_ifs with h3
      · exfalso; dsimp only [Fin.val_mk] at h3; omega
      · rw [mul_zero, mul_zero]
    · exfalso; omega
    · rw [mul_zero]

section IntegralLadderModules

/-- Free rank-$(m + 1)$ integral Weyl/ladder module $L_{\mathcal{A}}(m) =
\mathrm{Fin}(m + 1) \to \mathcal{A}$. -/
abbrev IntegralLadder (m : ℕ) : Type := Fin (m + 1) → LaurentRing

/-- Standard $\mathcal{A}$-basis $v_0, \dots, v_m$ of $L_{\mathcal{A}}(m)$. -/
def integralLadderBasis (m : ℕ) : Module.Basis (Fin (m + 1)) LaurentRing (IntegralLadder m) :=
  Pi.basisFun LaurentRing (Fin (m + 1))

/-- Basis vector evaluation `integralLadderBasis m i = Pi.single i 1`. -/
@[simp] theorem integralLadderBasis_apply (m : ℕ) (i : Fin (m + 1)) :
    integralLadderBasis m i = Pi.single i 1 := by
  simp [integralLadderBasis]

private lemma genLadderHom_mem_integral (m : ℕ) (u : lusztigForm sl2Datum)
    (f : IntegralLadder m) :
    ∃ g : IntegralLadder m,
      genLadderHom m ((toGen sl2Datum).symm u.1) (algebraMap LaurentRing GenericField ∘ f) =
        algebraMap LaurentRing GenericField ∘ g := by
  refine lusztigForm_induction sl2Datum
    (p := fun y ↦ ∀ f : IntegralLadder m, ∃ g : IntegralLadder m,
      genLadderHom m ((toGen sl2Datum).symm y) (algebraMap LaurentRing GenericField ∘ f) =
        algebraMap LaurentRing GenericField ∘ g)
    (fun ⟨⟩ r f ↦ ⟨fun j ↦ if h : (j : ℕ) + r ≤ m then
        TauCeti.laurentQuantumBinomial (m - j) r * f ⟨j + r, by omega⟩ else 0, by
      ext j; rw [show (toGen sl2Datum).symm (eDiv sl2Datum genericV () r :
          GenericEnveloping sl2Datum) = eDiv sl2Datum genericV () r from
        (toGen sl2Datum).symm_apply_apply _, genLadderHom_eDiv]
      split_ifs with h <;> [simp [h, algebraMap_laurentQuantumBinomial]; simp [h]]⟩)
    (fun ⟨⟩ r f ↦ ⟨fun j ↦ if h : r ≤ (j : ℕ) then
        TauCeti.laurentQuantumBinomial j r * f ⟨j - r, by omega⟩ else 0, by
      ext j; rw [show (toGen sl2Datum).symm (fDiv sl2Datum genericV () r :
          GenericEnveloping sl2Datum) = fDiv sl2Datum genericV () r from
        (toGen sl2Datum).symm_apply_apply _, genLadderHom_fDiv]
      split_ifs with h <;> [simp [h, algebraMap_laurentQuantumBinomial]; simp [h]]⟩)
    (fun ⟨⟩ f ↦ ⟨fun j ↦ lT ((m : ℤ) - 2 * (j : ℤ)) * f j, by
      ext j; rw [show (toGen sl2Datum).symm (k sl2Datum genericV () :
          GenericEnveloping sl2Datum) = k sl2Datum genericV () from
        (toGen sl2Datum).symm_apply_apply _, show genLadderHom m (k sl2Datum genericV ()) =
        genK m from lift_k sl2Datum genericV _ _ _ _ _ _]
      simp [genK, lT, algebraMap_T, mul_comm]⟩)
    (fun ⟨⟩ f ↦ ⟨fun j ↦ lT (2 * (j : ℤ) - (m : ℤ)) * f j, by
      ext j; rw [show (toGen sl2Datum).symm (kInv sl2Datum genericV () :
          GenericEnveloping sl2Datum) = kInv sl2Datum genericV () from
        (toGen sl2Datum).symm_apply_apply _, show genLadderHom m (kInv sl2Datum genericV ()) =
        genKInv m from lift_kInv sl2Datum genericV _ _ _ _ _ _]
      simp [genKInv, lT, algebraMap_T, mul_comm]⟩)
    (fun a f ↦ ⟨fun j ↦ a * f j, by
      ext j
      rw [show (toGen sl2Datum).symm (algebraMap LaurentRing (GenericEnveloping sl2Datum) a) =
          algebraMap LaurentRing GenericField a • 1 from (toGen sl2Datum).symm_apply_eq.mpr
        (by rw [toGen_algebraMap_smul, map_one, Algebra.algebraMap_eq_smul_one]),
        map_smul, map_one, LinearMap.smul_apply, one_apply_eq_self]
      simp⟩)
    (fun _ _ _ _ ha hb f ↦ by
      rcases ha f with ⟨g1, hg1⟩; rcases hb f with ⟨g2, hg2⟩
      exact ⟨g1 + g2, by rw [map_add, map_add, LinearMap.add_apply, hg1, hg2]
                         exact funext fun _ ↦ (map_add _ _ _).symm⟩)
    (fun _ _ _ _ ha hb f ↦ by
      rcases hb f with ⟨g1, hg1⟩; rcases ha g1 with ⟨g2, hg2⟩
      exact ⟨g2, by rw [map_mul, map_mul, mul_apply_eq_comp, hg1, hg2]⟩)
    u.2 f

private lemma integralLadderAction_emb_aux (m : ℕ) (u : lusztigForm sl2Datum)
    (f : IntegralLadder m) :
    algebraMap LaurentRing GenericField ∘
        Classical.choose (genLadderHom_mem_integral m u f) =
      genLadderHom m ((toGen sl2Datum).symm u.1) (algebraMap LaurentRing GenericField ∘ f) :=
  (Classical.choose_spec (genLadderHom_mem_integral m u f)).symm

private def integralLadderActionMap (m : ℕ) (u : lusztigForm sl2Datum) :
    Module.End LaurentRing (IntegralLadder m) where
  toFun f := Classical.choose (genLadderHom_mem_integral m u f)
  map_add' f g := funext fun j ↦ IsFractionRing.injective LaurentRing GenericField <| by
    have h1 := congrFun (integralLadderAction_emb_aux m u (f + g)) j
    have h2 := congrFun (integralLadderAction_emb_aux m u f) j
    have h3 := congrFun (integralLadderAction_emb_aux m u g) j
    simp only [Function.comp_apply, Pi.add_apply, map_add] at h1 h2 h3 ⊢
    rw [h1, show algebraMap LaurentRing GenericField ∘ (f + g) =
      (algebraMap LaurentRing GenericField ∘ f) + (algebraMap LaurentRing GenericField ∘ g) from
        funext fun _ ↦ map_add _ _ _, map_add, Pi.add_apply, h2, h3]
  map_smul' a f := funext fun j ↦ IsFractionRing.injective LaurentRing GenericField <| by
    have h1 := congrFun (integralLadderAction_emb_aux m u (a • f)) j
    have h2 := congrFun (integralLadderAction_emb_aux m u f) j
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul,
      RingHom.id_apply] at h1 h2 ⊢
    rw [h1, show algebraMap LaurentRing GenericField ∘ (a • f) =
        algebraMap LaurentRing GenericField a • (algebraMap LaurentRing GenericField ∘ f) from
          funext fun _ ↦ map_mul _ _ _,
      map_smul, Pi.smul_apply, smul_eq_mul, h2]

private lemma integralLadderActionMap_emb (m : ℕ) (u : lusztigForm sl2Datum)
    (f : IntegralLadder m) :
    algebraMap LaurentRing GenericField ∘ integralLadderActionMap m u f =
      genLadderHom m ((toGen sl2Datum).symm u.1) (algebraMap LaurentRing GenericField ∘ f) :=
  integralLadderAction_emb_aux m u f

/-- Canonical $U_{\mathcal{A}}(\mathfrak{sl}_2)$-module action on $L_{\mathcal{A}}(m)$. -/
def integralLadderAction (m : ℕ) :
    lusztigForm sl2Datum →ₐ[LaurentRing] Module.End LaurentRing (IntegralLadder m) where
  toFun := integralLadderActionMap m
  map_one' := LinearMap.ext fun f ↦ funext fun j ↦
    IsFractionRing.injective LaurentRing GenericField <| by
      have h1 := congrFun (integralLadderActionMap_emb m 1 f) j
      simp only [OneMemClass.coe_one, map_one, one_apply_eq_self, Function.comp_apply] at h1 ⊢
      exact h1
  map_mul' u v := LinearMap.ext fun f ↦ funext fun j ↦
    IsFractionRing.injective LaurentRing GenericField <| by
      have h1 := congrFun (integralLadderActionMap_emb m (u * v) f) j
      have h2 := congrFun (integralLadderActionMap_emb m u (integralLadderActionMap m v f)) j
      have h3 := integralLadderActionMap_emb m v f
      simp only [Subalgebra.coe_mul, map_mul, mul_apply_eq_comp, Function.comp_apply] at h1 h2 ⊢
      rw [h1, h2, h3]
  map_zero' := LinearMap.ext fun f ↦ funext fun j ↦
    IsFractionRing.injective LaurentRing GenericField <| by
      have h1 := congrFun (integralLadderActionMap_emb m 0 f) j
      simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, Pi.zero_apply,
        Function.comp_apply] at h1 ⊢
      exact h1
  map_add' u v := LinearMap.ext fun f ↦ funext fun j ↦
    IsFractionRing.injective LaurentRing GenericField <| by
      have h1 := congrFun (integralLadderActionMap_emb m (u + v) f) j
      have h2 := congrFun (integralLadderActionMap_emb m u f) j
      have h3 := congrFun (integralLadderActionMap_emb m v f) j
      simp only [Subalgebra.coe_add, map_add, LinearMap.add_apply, Pi.add_apply,
        Function.comp_apply] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
  commutes' a := LinearMap.ext fun f ↦ funext fun j ↦
    IsFractionRing.injective LaurentRing GenericField <| by
      have h1 := congrFun (integralLadderActionMap_emb m (algebraMap LaurentRing _ a) f) j
      have ha : (toGen sl2Datum).symm (algebraMap LaurentRing (lusztigForm sl2Datum) a :
          GenericEnveloping sl2Datum) = algebraMap LaurentRing GenericField a • 1 :=
        (toGen sl2Datum).symm_apply_eq.mpr
          (by rw [toGen_algebraMap_smul, map_one, Algebra.algebraMap_eq_smul_one]; rfl)
      have ha' : genLadderHom m ((toGen sl2Datum).symm
            (algebraMap LaurentRing (lusztigForm sl2Datum) a : GenericEnveloping sl2Datum)) =
          algebraMap LaurentRing GenericField a • LinearMap.id := by
        rw [ha, map_smul, map_one]; rfl
      rw [ha', LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply, Function.comp_apply] at h1
      have hrhs : (algebraMap LaurentRing (Module.End LaurentRing (IntegralLadder m)) a) f j =
          a * f j := rfl
      rw [h1, hrhs, map_mul]

private lemma integralLadderAction_emb (m : ℕ) (u : lusztigForm sl2Datum) (f : IntegralLadder m) :
    algebraMap LaurentRing GenericField ∘ integralLadderAction m u f =
      genLadderHom m ((toGen sl2Datum).symm u.1) (algebraMap LaurentRing GenericField ∘ f) :=
  integralLadderActionMap_emb m u f

@[simp] theorem integralLadderAction_eDiv (m r : ℕ) (f : IntegralLadder m) (j : Fin (m + 1)) :
    integralLadderAction m (sl2IntegralEDiv r) f j =
      if h : (j : ℕ) + r ≤ m then
        TauCeti.laurentQuantumBinomial (m - j) r * f ⟨j + r, by omega⟩ else 0 := by
  apply IsFractionRing.injective LaurentRing GenericField
  have h1 := congrFun (integralLadderAction_emb m (sl2IntegralEDiv r) f) j
  rw [show (toGen sl2Datum).symm (sl2IntegralEDiv r).1 = eDiv sl2Datum genericV () r from
    (toGen sl2Datum).symm_apply_apply _, genLadderHom_eDiv] at h1
  rw [Function.comp_apply] at h1; rw [h1]
  split_ifs with h <;> [simp [algebraMap_laurentQuantumBinomial]; simp]

@[simp] theorem integralLadderAction_fDiv (m r : ℕ) (f : IntegralLadder m) (j : Fin (m + 1)) :
    integralLadderAction m (sl2IntegralFDiv r) f j =
      if h : r ≤ (j : ℕ) then
        TauCeti.laurentQuantumBinomial j r * f ⟨j - r, by omega⟩ else 0 := by
  apply IsFractionRing.injective LaurentRing GenericField
  have h1 := congrFun (integralLadderAction_emb m (sl2IntegralFDiv r) f) j
  rw [show (toGen sl2Datum).symm (sl2IntegralFDiv r).1 = fDiv sl2Datum genericV () r from
    (toGen sl2Datum).symm_apply_apply _, genLadderHom_fDiv] at h1
  rw [Function.comp_apply] at h1; rw [h1]
  split_ifs with h <;> [simp [algebraMap_laurentQuantumBinomial]; simp]

@[simp] theorem integralLadderAction_e (m : ℕ) (f : IntegralLadder m) (j : Fin (m + 1)) :
    integralLadderAction m sl2IntegralE f j =
      if h : (j : ℕ) + 1 ≤ m then
        TauCeti.laurentQuantumInteger ((m : ℤ) - (j : ℤ)) * f ⟨j + 1, by omega⟩ else 0 := by
  apply IsFractionRing.injective LaurentRing GenericField
  have h1 := congrFun (integralLadderAction_emb m sl2IntegralE f) j
  rw [show (toGen sl2Datum).symm sl2IntegralE.1 = e sl2Datum genericV () from
    (toGen sl2Datum).symm_apply_apply _, show genLadderHom m (e sl2Datum genericV ()) = genE m
    from lift_e sl2Datum genericV _ _ _ _ _ _] at h1
  rw [Function.comp_apply] at h1; rw [h1]
  dsimp only [genE, LinearMap.coe_mk, AddHom.coe_mk]
  have hq : algebraMap LaurentRing GenericField (TauCeti.laurentQuantumInteger ((m : ℤ) - j)) =
      TauCeti.quantumInteger genericV ((m : ℤ) - j) := by
    simpa only [sl2_symm_one, laurentPowerEnd_one, sl2_qRoot] using
      algebraMap_laurentPowerEnd_quantumInteger sl2Datum () ((m : ℤ) - j)
  split_ifs with h <;> [simp [hq]; simp]

@[simp] theorem integralLadderAction_f (m : ℕ) (g : IntegralLadder m) (j : Fin (m + 1)) :
    integralLadderAction m sl2IntegralF g j =
      if h : 1 ≤ (j : ℕ) then
        TauCeti.laurentQuantumInteger (j : ℤ) * g ⟨j - 1, by omega⟩ else 0 := by
  apply IsFractionRing.injective LaurentRing GenericField
  have h1 := congrFun (integralLadderAction_emb m sl2IntegralF g) j
  rw [show (toGen sl2Datum).symm sl2IntegralF.1 = f sl2Datum genericV () from
    (toGen sl2Datum).symm_apply_apply _, show genLadderHom m (f sl2Datum genericV ()) = genF m
    from lift_f sl2Datum genericV _ _ _ _ _ _] at h1
  rw [Function.comp_apply] at h1; rw [h1]
  dsimp only [genF, LinearMap.coe_mk, AddHom.coe_mk]
  have hq : algebraMap LaurentRing GenericField (TauCeti.laurentQuantumInteger (j : ℤ)) =
      TauCeti.quantumInteger genericV (j : ℤ) := by
    simpa only [sl2_symm_one, laurentPowerEnd_one, sl2_qRoot] using
      algebraMap_laurentPowerEnd_quantumInteger sl2Datum () (j : ℤ)
  split_ifs with h <;> [simp [hq]; simp]

@[simp] theorem integralLadderAction_k (m : ℕ) (f : IntegralLadder m) (j : Fin (m + 1)) :
    integralLadderAction m sl2IntegralK f j =
      LaurentPolynomial.T ((m : ℤ) - 2 * (j : ℤ)) * f j := by
  apply IsFractionRing.injective LaurentRing GenericField
  have h1 := congrFun (integralLadderAction_emb m sl2IntegralK f) j
  rw [show (toGen sl2Datum).symm sl2IntegralK.1 = k sl2Datum genericV () from
    (toGen sl2Datum).symm_apply_apply _, show genLadderHom m (k sl2Datum genericV ()) = genK m
    from lift_k sl2Datum genericV _ _ _ _ _ _] at h1
  simpa [genK, algebraMap_T, mul_comm] using h1

@[simp] theorem integralLadderAction_kInv (m : ℕ) (f : IntegralLadder m) (j : Fin (m + 1)) :
    integralLadderAction m sl2IntegralKInv f j =
      LaurentPolynomial.T (2 * (j : ℤ) - (m : ℤ)) * f j := by
  apply IsFractionRing.injective LaurentRing GenericField
  have h1 := congrFun (integralLadderAction_emb m sl2IntegralKInv f) j
  rw [show (toGen sl2Datum).symm sl2IntegralKInv.1 = kInv sl2Datum genericV () from
    (toGen sl2Datum).symm_apply_apply _, show genLadderHom m (kInv sl2Datum genericV ()) =
    genKInv m from lift_kInv sl2Datum genericV _ _ _ _ _ _] at h1
  simpa [genKInv, algebraMap_T, mul_comm] using h1

/-- Truncation: $E^{(r)}$ acts as zero on $L_{\mathcal{A}}(m)$ whenever $m < r$. -/
theorem integralLadderAction_eDiv_zero_of_lt {m r : ℕ} (hmr : m < r) :
    integralLadderAction m (sl2IntegralEDiv r) = 0 := by
  apply LinearMap.ext; intro f; funext j
  rw [integralLadderAction_eDiv, LinearMap.zero_apply, Pi.zero_apply,
    dite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

/-- Truncation: $F^{(r)}$ acts as zero on $L_{\mathcal{A}}(m)$ whenever $m < r$. -/
theorem integralLadderAction_fDiv_zero_of_lt {m r : ℕ} (hmr : m < r) :
    integralLadderAction m (sl2IntegralFDiv r) = 0 := by
  apply LinearMap.ext; intro f; funext j
  rw [integralLadderAction_fDiv, LinearMap.zero_apply, Pi.zero_apply,
    dite_eq_right_iff.mpr (fun h ↦ absurd h (by have := Fin.is_le j; omega))]

/-- Integral Lusztig braid operator $T_m : L_{\mathcal{A}}(m) \to L_{\mathcal{A}}(m)$ sending
$v_j \mapsto (-1)^{m - j} v^{(m - j)(j + 1)} v_{m - j}$. -/
def ladderBraidIntegral (m : ℕ) : Module.End LaurentRing (IntegralLadder m) where
  toFun f j := (-1 : LaurentRing) ^ (j : ℕ) *
    lT ((j : ℤ) * ((m : ℤ) - (j : ℤ) + 1)) * f ⟨m - j, by omega⟩
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; ring
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Coordinate formula for `ladderBraidIntegral m`. -/
@[simp] theorem ladderBraidIntegral_apply (m : ℕ) (f : IntegralLadder m) (j : Fin (m + 1)) :
    ladderBraidIntegral m f j =
      (-1 : LaurentRing) ^ (j : ℕ) *
        LaurentPolynomial.T ((j : ℤ) * ((m : ℤ) - (j : ℤ) + 1)) * f ⟨m - j, by omega⟩ := by
  rfl

/-- Basis action of `ladderBraidIntegral m`. -/
theorem ladderBraidIntegral_basis (m : ℕ) (j : Fin (m + 1)) :
    ladderBraidIntegral m (integralLadderBasis m j) =
      ((-1 : LaurentRing) ^ (m - (j : ℕ)) *
        LaurentPolynomial.T (((m : ℤ) - (j : ℤ)) * ((j : ℤ) + 1))) •
        integralLadderBasis m ⟨m - j, by omega⟩ := by
  ext i; simp only [ladderBraidIntegral, integralLadderBasis, Pi.basisFun_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, lT]
  by_cases hi : i = ⟨m - (j : ℕ), by omega⟩
  · subst hi; simp only [Pi.single_eq_same, show (⟨m - (m - (j : ℕ)), by omega⟩ :
        Fin (m + 1)) = j by ext; simp; omega, mul_one]
    congr 2; congr 1; rw [Fin.val_mk, Nat.cast_sub (Fin.is_le j)]; ring_nf
  · have hne : (i : ℕ) ≠ m - (j : ℕ) := fun h' ↦ hi (Fin.ext h')
    rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne (fun h ↦ hne (by
      have hv := congrArg Fin.val h; dsimp only [Fin.val_mk] at hv
      have := Fin.is_le i; have := Fin.is_le j; omega)), mul_zero, mul_zero]

private def genBraid (m : ℕ) : Module.End GenericField (Fin (m + 1) → GenericField) where
  toFun f j := (-1 : GenericField) ^ (j : ℕ) *
    genericV ^ ((j : ℤ) * ((m : ℤ) - (j : ℤ) + 1)) * f ⟨m - j, by omega⟩
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; ring
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def genBraidInv (m : ℕ) : Module.End GenericField (Fin (m + 1) → GenericField) where
  toFun f j := (-1 : GenericField) ^ (m - (j : ℕ)) *
    genericV ^ (-(((m : ℤ) - (j : ℤ)) * ((j : ℤ) + 1))) * f ⟨m - j, by omega⟩
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; ring
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma genBraid_comp_inv (m : ℕ) : genBraid m ∘ₗ genBraidInv m = LinearMap.id := by
  apply LinearMap.ext; intro f; funext j
  simp only [LinearMap.comp_apply, genBraid, genBraidInv, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.id_apply, show (⟨m - (m - (j : ℕ)), by omega⟩ : Fin (m + 1)) = j by
      ext; simp; omega]
  rw [← mul_assoc]
  have h1 : (-1 : GenericField) ^ (j : ℕ) * genericV ^ ((j : ℤ) * ((m : ℤ) - (j : ℤ) + 1)) *
      ((-1 : GenericField) ^ (m - (m - (j : ℕ))) *
        genericV ^ (-(((m : ℤ) - ↑(m - (j : ℕ))) * (↑(m - (j : ℕ)) + 1)))) = 1 := by
    have hpow : (-1 : GenericField) ^ (j : ℕ) * (-1 : GenericField) ^ (m - (m - (j : ℕ))) = 1 := by
      rw [← pow_add, show (j : ℕ) + (m - (m - (j : ℕ))) = 2 * (j : ℕ) by omega,
        pow_mul, neg_one_sq, one_pow]
    have hz : genericV ^ ((j : ℤ) * ((m : ℤ) - (j : ℤ) + 1)) *
        genericV ^ (-(((m : ℤ) - ↑(m - (j : ℕ))) * (↑(m - (j : ℕ)) + 1))) = 1 := by
      rw [← zpow_add₀ genericV_ne_zero, Nat.cast_sub (Fin.is_le j)]
      rw [show (j : ℤ) * ((m : ℤ) - (j : ℤ) + 1) +
          -(((m : ℤ) - ((m : ℤ) - (j : ℤ))) * ((m : ℤ) - (j : ℤ) + 1)) = 0 by ring, zpow_zero]
    calc _ = ((-1 : GenericField) ^ (j : ℕ) * (-1 : GenericField) ^ (m - (m - (j : ℕ)))) *
          (genericV ^ ((j : ℤ) * ((m : ℤ) - (j : ℤ) + 1)) *
            genericV ^ (-(((m : ℤ) - ↑(m - (j : ℕ))) * (↑(m - (j : ℕ)) + 1)))) := by ring
      _ = 1 * 1 := by rw [hpow, hz]
      _ = 1 := one_mul 1
  rw [h1, one_mul]

private lemma genBraidInv_comp (m : ℕ) : genBraidInv m ∘ₗ genBraid m = LinearMap.id := by
  apply LinearMap.ext; intro f; funext j
  simp only [LinearMap.comp_apply, genBraid, genBraidInv, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.id_apply, show (⟨m - (m - (j : ℕ)), by omega⟩ : Fin (m + 1)) = j by
      ext; simp; omega]
  rw [← mul_assoc]
  have h1 : (-1 : GenericField) ^ (m - (j : ℕ)) *
        genericV ^ (-(((m : ℤ) - (j : ℤ)) * ((j : ℤ) + 1))) *
      ((-1 : GenericField) ^ (m - (j : ℕ)) *
        genericV ^ (↑(m - (j : ℕ)) * ((m : ℤ) - ↑(m - (j : ℕ)) + 1))) = 1 := by
    have hpow : (-1 : GenericField) ^ (m - (j : ℕ)) * (-1 : GenericField) ^ (m - (j : ℕ)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hz : genericV ^ (-(((m : ℤ) - (j : ℤ)) * ((j : ℤ) + 1))) *
        genericV ^ (↑(m - (j : ℕ)) * ((m : ℤ) - ↑(m - (j : ℕ)) + 1)) = 1 := by
      rw [← zpow_add₀ genericV_ne_zero, Nat.cast_sub (Fin.is_le j)]
      rw [show -(((m : ℤ) - (j : ℤ)) * ((j : ℤ) + 1)) +
          ((m : ℤ) - (j : ℤ)) * ((m : ℤ) - ((m : ℤ) - (j : ℤ)) + 1) = 0 by ring, zpow_zero]
    calc _ = ((-1 : GenericField) ^ (m - (j : ℕ)) * (-1 : GenericField) ^ (m - (j : ℕ))) *
          (genericV ^ (-(((m : ℤ) - (j : ℤ)) * ((j : ℤ) + 1))) *
            genericV ^ (↑(m - (j : ℕ)) * ((m : ℤ) - ↑(m - (j : ℕ)) + 1))) := by ring
      _ = 1 * 1 := by rw [hpow, hz]
      _ = 1 := one_mul 1
  rw [h1, one_mul]

private lemma genBraid_intertwine (m : ℕ) (x : QuantizedEnveloping sl2Datum genericV) :
    genBraid m ∘ₗ genLadderHom m x =
      genLadderHom m (sl2Braid genericV_ne_zero x) ∘ₗ genBraid m := by
  let lhs : QuantizedEnveloping sl2Datum genericV →ₐ[GenericField]
      Module.End GenericField (Fin (m + 1) → GenericField) :=
    { toFun := fun u ↦ genBraid m ∘ₗ genLadderHom m u ∘ₗ genBraidInv m
      map_one' := by
        rw [map_one]; change genBraid m ∘ₗ (LinearMap.id ∘ₗ genBraidInv m) = LinearMap.id
        rw [LinearMap.id_comp]; exact genBraid_comp_inv m
      map_mul' := fun u v ↦ by
        rw [map_mul]; apply LinearMap.ext; intro f
        simp only [LinearMap.comp_apply, mul_apply_eq_comp]
        rw [← LinearMap.comp_apply (genBraidInv m) (genBraid m), genBraidInv_comp,
          LinearMap.id_apply]
      map_zero' := by simp
      map_add' := fun u v ↦ by simp [LinearMap.comp_add, LinearMap.add_comp]
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
        change genBraid m ∘ₗ ((c • LinearMap.id) ∘ₗ genBraidInv m) = c • LinearMap.id
        rw [LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul, genBraid_comp_inv] }
  let rhs : QuantizedEnveloping sl2Datum genericV →ₐ[GenericField]
      Module.End GenericField (Fin (m + 1) → GenericField) :=
    (genLadderHom m).comp (sl2Braid genericV_ne_zero).toAlgHom
  have he : genBraid m ∘ₗ genE m = -(genF m ∘ₗ genK m) ∘ₗ genBraid m := by
    apply LinearMap.ext; intro f; funext j
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, Pi.neg_apply, genBraid, genE,
      genF, genK, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h1 h2 h3
    · simp only [Nat.cast_sub (Fin.is_le j), Nat.cast_sub h2, Nat.cast_one,
        show (m : ℤ) - ((m : ℤ) - (j : ℤ)) = (j : ℤ) by ring,
        show (⟨m - (j : ℕ) + 1, by omega⟩ : Fin (m + 1)) = ⟨m - ((j : ℕ) - 1), by omega⟩ by
          ext; simp; omega]
      have hj_pow : (-1 : GenericField) ^ (j : ℕ) = -((-1 : GenericField) ^ ((j : ℕ) - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel h2, pow_succ']
        ring
      have hz : genericV ^ ((j : ℤ) * ((m : ℤ) - (j : ℤ) + 1)) =
          genericV ^ ((m : ℤ) - 2 * ((j : ℤ) - 1)) *
            genericV ^ (((j : ℤ) - 1) * ((m : ℤ) - ((j : ℤ) - 1) + 1)) := by
        rw [← zpow_add₀ genericV_ne_zero]; congr 1; ring
      rw [hj_pow, hz]; ring
    · exfalso; have := Fin.is_le j; omega
    · exfalso; omega
    · simp
  have hf : genBraid m ∘ₗ genF m = -(genKInv m ∘ₗ genE m) ∘ₗ genBraid m := by
    apply LinearMap.ext; intro f; funext j
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, Pi.neg_apply, genBraid, genF,
      genKInv, genE, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h1 h2 h3
    · simp only [Nat.cast_sub (Fin.is_le j), Nat.cast_add, Nat.cast_one,
        show (m : ℤ) - ((j : ℤ) + 1) + 1 = (m : ℤ) - (j : ℤ) by ring,
        show (⟨m - (j : ℕ) - 1, by omega⟩ : Fin (m + 1)) = ⟨m - ((j : ℕ) + 1), by omega⟩ by
          ext; simp; omega]
      rw [pow_succ]
      have hz : genericV ^ ((j : ℤ) * ((m : ℤ) - (j : ℤ) + 1)) =
          genericV ^ (2 * (j : ℤ) - (m : ℤ)) *
            genericV ^ (((j : ℤ) + 1) * ((m : ℤ) - (j : ℤ))) := by
        rw [← zpow_add₀ genericV_ne_zero]; congr 1; ring
      rw [hz]; ring
    · exfalso; omega
    · exfalso; omega
    · simp
  have hk : genBraid m ∘ₗ genK m = genKInv m ∘ₗ genBraid m := by
    apply LinearMap.ext; intro f; funext j
    simp only [LinearMap.comp_apply, genBraid, genK, genKInv, LinearMap.coe_mk,
      AddHom.coe_mk, Nat.cast_sub (Fin.is_le j)]
    rw [show (m : ℤ) - 2 * ((m : ℤ) - (j : ℤ)) = 2 * (j : ℤ) - (m : ℤ) by ring]; ring
  have h : lhs = rhs := hom_ext_of_k sl2Datum genericV
    (fun ⟨⟩ ↦ by
      change (genBraid m ∘ₗ genLadderHom m (e sl2Datum genericV ())) ∘ₗ genBraidInv m =
        genLadderHom m (sl2Braid genericV_ne_zero (e sl2Datum genericV ()))
      rw [show genLadderHom m (e sl2Datum genericV ()) = genE m from
          lift_e sl2Datum genericV _ _ _ _ _ _, he, sl2Braid_e, map_neg, map_mul]
      change -(genF m ∘ₗ genK m) ∘ₗ genBraid m ∘ₗ genBraidInv m =
        -(genLadderHom m (f sl2Datum genericV ()) ∘ₗ genLadderHom m (k sl2Datum genericV ()))
      rw [show genLadderHom m (f sl2Datum genericV ()) = genF m from
          lift_f sl2Datum genericV _ _ _ _ _ _, show genLadderHom m (k sl2Datum genericV ()) =
          genK m from lift_k sl2Datum genericV _ _ _ _ _ _,
        LinearMap.comp_assoc, genBraid_comp_inv, LinearMap.comp_id])
    (fun ⟨⟩ ↦ by
      change (genBraid m ∘ₗ genLadderHom m (f sl2Datum genericV ())) ∘ₗ genBraidInv m =
        genLadderHom m (sl2Braid genericV_ne_zero (f sl2Datum genericV ()))
      rw [show genLadderHom m (f sl2Datum genericV ()) = genF m from
          lift_f sl2Datum genericV _ _ _ _ _ _, hf, sl2Braid_f, map_neg, map_mul]
      change -(genKInv m ∘ₗ genE m) ∘ₗ genBraid m ∘ₗ genBraidInv m =
        -(genLadderHom m (kInv sl2Datum genericV ()) ∘ₗ genLadderHom m (e sl2Datum genericV ()))
      rw [show genLadderHom m (kInv sl2Datum genericV ()) = genKInv m from
          lift_kInv sl2Datum genericV _ _ _ _ _ _, show genLadderHom m (e sl2Datum genericV ()) =
          genE m from lift_e sl2Datum genericV _ _ _ _ _ _,
        LinearMap.comp_assoc, genBraid_comp_inv, LinearMap.comp_id])
    (fun ⟨⟩ ↦ by
      change (genBraid m ∘ₗ genLadderHom m (k sl2Datum genericV ())) ∘ₗ genBraidInv m =
        genLadderHom m (sl2Braid genericV_ne_zero (k sl2Datum genericV ()))
      rw [show genLadderHom m (k sl2Datum genericV ()) = genK m from
          lift_k sl2Datum genericV _ _ _ _ _ _, hk, sl2Braid_k,
        show genLadderHom m (kInv sl2Datum genericV ()) = genKInv m from
          lift_kInv sl2Datum genericV _ _ _ _ _ _,
        LinearMap.comp_assoc, genBraid_comp_inv, LinearMap.comp_id])
  have h1 := congrArg (· ∘ₗ genBraid m) (AlgHom.congr_fun h x)
  simpa only [lhs, rhs, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.comp_assoc, genBraidInv_comp, LinearMap.comp_id, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom] using h1

/-- Intertwining property $T_m(u \cdot x) = T_{\mathcal{A}}(u) \cdot T_m(x)$ on
$L_{\mathcal{A}}(m)$. -/
theorem ladderBraidIntegral_smul (m : ℕ) (u : lusztigForm sl2Datum) (f : IntegralLadder m) :
    ladderBraidIntegral m (integralLadderAction m u f) =
      integralLadderAction m (sl2BraidIntegral u) (ladderBraidIntegral m f) := by
  funext j; apply IsFractionRing.injective LaurentRing GenericField
  have hemb : ∀ g : IntegralLadder m,
      algebraMap LaurentRing GenericField ∘ ladderBraidIntegral m g =
        genBraid m (algebraMap LaurentRing GenericField ∘ g) := fun g ↦ funext fun i ↦ by
    simp [ladderBraidIntegral, genBraid, lT, algebraMap_T]
  have h1 := congrFun (hemb (integralLadderAction m u f)) j
  have h2 := congrFun (integralLadderAction_emb m (sl2BraidIntegral u) (ladderBraidIntegral m f)) j
  rw [integralLadderAction_emb] at h1
  rw [hemb] at h2
  rw [Function.comp_apply] at h1 h2
  rw [h1, h2]
  have h3 := LinearMap.congr_fun (genBraid_intertwine m ((toGen sl2Datum).symm u.1))
    (algebraMap LaurentRing GenericField ∘ f)
  have hcoe : (toGen sl2Datum).symm (sl2BraidIntegral u).1 =
      sl2Braid genericV_ne_zero ((toGen sl2Datum).symm u.1) := by
    rw [sl2BraidIntegral_coe]; exact (toGen sl2Datum).symm_apply_apply _
  rw [hcoe]; simpa only [LinearMap.comp_apply] using congrFun h3 j

/-- Tensor-product action of $U_{\mathcal{A}}(\mathfrak{sl}_2) \otimes_{\mathcal{A}}
U_{\mathcal{A}}(\mathfrak{sl}_2)$ on $L_{\mathcal{A}}(m) \otimes_{\mathcal{A}}
L_{\mathcal{A}}(n)$. -/
def ladderTensorAction (m n : ℕ) :
    (lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum) →ₐ[LaurentRing]
      Module.End LaurentRing (IntegralLadder m ⊗[LaurentRing] IntegralLadder n) :=
  Algebra.TensorProduct.lift
    { toFun := fun u ↦ TensorProduct.AlgebraTensorModule.map
        (integralLadderAction m u) (LinearMap.id : Module.End LaurentRing (IntegralLadder n))
      map_one' := by
        rw [map_one]
        apply TensorProduct.ext'; intro f g
        simp [TensorProduct.AlgebraTensorModule.map_tmul]
      map_mul' := fun u1 u2 ↦ by
        rw [map_mul]
        apply TensorProduct.ext'; intro f g
        simp [TensorProduct.AlgebraTensorModule.map_tmul]
      map_zero' := by
        rw [map_zero]
        apply TensorProduct.ext'; intro f g
        simp [TensorProduct.AlgebraTensorModule.map_tmul]
      map_add' := fun u1 u2 ↦ by
        rw [map_add]
        apply TensorProduct.ext'; intro f g
        simp [TensorProduct.AlgebraTensorModule.map_tmul, TensorProduct.add_tmul]
      commutes' := fun a ↦ by
        rw [AlgHom.commutes]
        apply TensorProduct.ext'; intro f g
        simp [TensorProduct.AlgebraTensorModule.map_tmul, TensorProduct.smul_tmul'] }
    { toFun := fun v ↦ TensorProduct.AlgebraTensorModule.map
        (LinearMap.id : Module.End LaurentRing (IntegralLadder m)) (integralLadderAction n v)
      map_one' := by
        rw [map_one]
        apply TensorProduct.ext'; intro f g
        simp [TensorProduct.AlgebraTensorModule.map_tmul]
      map_mul' := fun v1 v2 ↦ by
        rw [map_mul]
        apply TensorProduct.ext'; intro f g
        simp [TensorProduct.AlgebraTensorModule.map_tmul]
      map_zero' := by
        rw [map_zero]
        apply TensorProduct.ext'; intro f g
        simp [TensorProduct.AlgebraTensorModule.map_tmul]
      map_add' := fun v1 v2 ↦ by
        rw [map_add]
        apply TensorProduct.ext'; intro f g
        simp [TensorProduct.AlgebraTensorModule.map_tmul, TensorProduct.tmul_add]
      commutes' := fun a ↦ by
        rw [AlgHom.commutes]
        apply TensorProduct.ext'; intro f g
        simp [TensorProduct.AlgebraTensorModule.map_tmul, TensorProduct.tmul_smul] }
    (fun u v ↦ by
      change _ * _ = _ * _
      apply TensorProduct.ext'; intro f g
      simp [mul_apply_eq_comp, TensorProduct.AlgebraTensorModule.map_tmul])

@[simp] theorem ladderTensorAction_tmul (m n : ℕ) (u v : lusztigForm sl2Datum)
    (f : IntegralLadder m) (g : IntegralLadder n) :
    ladderTensorAction m n (u ⊗ₜ[LaurentRing] v) (f ⊗ₜ[LaurentRing] g) =
      integralLadderAction m u f ⊗ₜ[LaurentRing] integralLadderAction n v g := by
  rw [ladderTensorAction, Algebra.TensorProduct.lift_tmul]; rfl

-- Non-vacuity and non-degeneracy witnesses
example : integralLadderAction 1 sl2IntegralK (integralLadderBasis 1 0) 0 =
    LaurentPolynomial.T 1 := by
  simp

end IntegralLadderModules

end PaperLib.DrinfeldJimbo.Lusztig
