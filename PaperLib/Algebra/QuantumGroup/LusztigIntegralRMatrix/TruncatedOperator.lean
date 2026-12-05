/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.LusztigIntegralRMatrix.IntegralLadder
public import PaperLib.Algebra.QuantumGroup.LusztigIntegralRMatrix.QuasiRMatrix

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import PaperLib.Algebra.OreExtension.QuantumBorelTowerInterop.UqSl2OreBorelDrinfeldJimboBridge
import PaperLib.Algebra.QuantumGroup.LusztigIntegralRMatrix.BarInvolution

/-!
# Integral Coproducts and Truncated Rank-One Quasi-$R$-Matrix Operators

This module restricts the coproduct and bar-twisted coproduct of
$U_{\mathbb{Q}(v)}(\mathfrak{sl}_2)$ to Lusztig's integral form $U_{\mathcal{A}}(\mathfrak{sl}_2)$,
defines the truncated integral quasi-$R$-matrix operators $\Theta_{m, n}$ and
$\overline{\Theta}_{m, n}$ on $L_{\mathcal{A}}(m) \otimes_{\mathcal{A}} L_{\mathcal{A}}(n)$,
proves their mutual invertibility, establishes the integral coproduct intertwining theorem
$\overline{\Delta}_{\mathcal{A}}(u) \circ \Theta_{m, n} = \Theta_{m, n} \circ
\Delta_{\mathcal{A}}(u)$, and exhibits nontriviality at $m = n = 1$.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `sl2IntegralComul`, `sl2IntegralBarComul`: integral coproduct and bar-twisted coproduct on
  $U_{\mathcal{A}}(\mathfrak{sl}_2)$ with full generator formulas (`_eDiv`, `_fDiv`, `_e`, `_f`,
  `_k`, `_kInv`).
* `ladderQuasiR`, `ladderQuasiRInv`, `ladderQuasiREquiv`: truncated integral quasi-$R$-matrix and
  its inverse equivalence on $L_{\mathcal{A}}(m) \otimes_{\mathcal{A}} L_{\mathcal{A}}(n)$,
  with defining formulas `ladderQuasiR_def`, `ladderQuasiRInv_def`.
* `ladderQuasiR_comp_inv`, `ladderQuasiRInv_comp`: mutual inverse identities.
* `ladderQuasiR_intertwine`, `ladderQuasiR_one_one_ne_id`: coproduct intertwining and
  nontriviality at $m = n = 1$.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89–113,
  doi:10.1007/BF00147341.
* G. Lusztig, *Introduction to Quantum Groups*, Modern Birkhäuser Classics, Birkhäuser Boston,
  2010, doi:10.1007/978-0-8176-4717-9.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1995,
  doi:10.1090/gsm/006.

## Tags

quantum group, Lusztig integral form, quasi-R-matrix, ladder module, coproduct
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
  rcases Nat.lt_trichotomy (sl2Datum.symmetrizer ()) 1 with h0 | h1 | h2
  · have := sl2Datum.symmetrizer_pos (); omega
  · exact h1
  · exfalso
    have : (2 : ℚ) ^ sl2Datum.symmetrizer () ≥ 4 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
      rw [hk, add_comm, pow_add]
      nlinarith [one_le_pow₀ (show (1 : ℚ) ≤ 2 by norm_num) (n := k)]
    linarith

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
  simpa [sl2_symm_one, sl2_qRoot, laurentPowerEnd_one] using
    algebraMap_laurentPowerEnd_quantumInteger sl2Datum () n

private lemma genericV_qFac_ne_zero (n : ℕ) : TauCeti.quantumFactorial genericV n ≠ 0 := by
  simpa [sl2_qRoot] using quantumFactorial_qRoot_genericV_ne_zero sl2Datum () n

private lemma toGen_algebraMap_smul {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (a : LaurentRing) (x : QuantizedEnveloping D genericV) :
    toGen D (algebraMap LaurentRing GenericField a • x) = a • toGen D x := rfl

section TruncatedQuasiR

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

private def genTensorLeftHom (m n : ℕ) :
    QuantizedEnveloping sl2Datum genericV →ₐ[GenericField] Module.End GenericField
      ((Fin (m + 1) → GenericField) ⊗[GenericField] (Fin (n + 1) → GenericField)) where
  toFun x := (genLadderHom m x).rTensor (Fin (n + 1) → GenericField)
  map_one' := by ext f g; simp
  map_mul' _ _ := by ext f g; simp [mul_apply_eq_comp]
  map_zero' := by simp
  map_add' _ _ := by simp [LinearMap.rTensor_add]
  commutes' c := by ext f g; simp [Algebra.algebraMap_eq_smul_one]

private def genTensorRightHom (m n : ℕ) :
    QuantizedEnveloping sl2Datum genericV →ₐ[GenericField] Module.End GenericField
      ((Fin (m + 1) → GenericField) ⊗[GenericField] (Fin (n + 1) → GenericField)) where
  toFun y := (genLadderHom n y).lTensor (Fin (m + 1) → GenericField)
  map_one' := by ext f g; simp
  map_mul' _ _ := by ext f g; simp [mul_apply_eq_comp]
  map_zero' := by simp
  map_add' _ _ := by simp [LinearMap.lTensor_add]
  commutes' c := by ext f g; simp [Algebra.algebraMap_eq_smul_one]

private def genTensorHom (m n : ℕ) :
    (QuantizedEnveloping sl2Datum genericV ⊗[GenericField] QuantizedEnveloping sl2Datum genericV)
      →ₐ[GenericField] Module.End GenericField
        ((Fin (m + 1) → GenericField) ⊗[GenericField] (Fin (n + 1) → GenericField)) :=
  Algebra.TensorProduct.lift (genTensorLeftHom m n) (genTensorRightHom m n)
    (fun _ _ ↦ show Commute _ _ from TensorProduct.ext' fun _ _ ↦ rfl)

private lemma genTensorHom_tmul (m n : ℕ)
    (x y : QuantizedEnveloping sl2Datum genericV)
    (f : Fin (m + 1) → GenericField) (g : Fin (n + 1) → GenericField) :
    genTensorHom m n (x ⊗ₜ[GenericField] y) (f ⊗ₜ[GenericField] g) =
      genLadderHom m x f ⊗ₜ[GenericField] genLadderHom n y g := by
  rw [genTensorHom, Algebra.TensorProduct.lift_tmul]; rfl

private def toGenTensorAlgHom :
    (lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum) →ₐ[LaurentRing]
      RestrictScalars LaurentRing GenericField
        (QuantizedEnveloping sl2Datum genericV ⊗[GenericField]
          QuantizedEnveloping sl2Datum genericV) :=
  let toR := (RestrictScalars.ringEquiv LaurentRing GenericField
    (QuantizedEnveloping sl2Datum genericV ⊗[GenericField]
      QuantizedEnveloping sl2Datum genericV)).symm
  Algebra.TensorProduct.lift
    { toFun := fun u ↦ toR (((toGen sl2Datum).symm u.1) ⊗ₜ[GenericField] 1)
      map_one' := by simp [Algebra.TensorProduct.one_def]
      map_mul' := fun x y ↦ by
        simp only [Subalgebra.coe_mul, map_mul]
        rw [← map_mul toR, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [TensorProduct.add_tmul]
      commutes' := fun a ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        change toR ((algebraMap LaurentRing GenericField a •
          (1 : QuantizedEnveloping sl2Datum genericV)) ⊗ₜ[GenericField] 1) = _
        rw [← TensorProduct.smul_tmul', ← Algebra.TensorProduct.one_def,
          ← Algebra.algebraMap_eq_smul_one]; rfl }
    { toFun := fun v ↦ toR (1 ⊗ₜ[GenericField] ((toGen sl2Datum).symm v.1))
      map_one' := by simp [Algebra.TensorProduct.one_def]
      map_mul' := fun x y ↦ by
        simp only [Subalgebra.coe_mul, map_mul]
        rw [← map_mul toR, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [TensorProduct.tmul_add]
      commutes' := fun a ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        change toR (1 ⊗ₜ[GenericField] (algebraMap LaurentRing GenericField a •
          (1 : QuantizedEnveloping sl2Datum genericV))) = _
        rw [TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def,
          ← Algebra.algebraMap_eq_smul_one]; rfl }
    (fun u v ↦ show Commute _ _ from by
      change toR _ * toR _ = toR _ * toR _
      rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one, one_mul])

private lemma toGenTensorAlgHom_tmul (u v : lusztigForm sl2Datum) :
    RestrictScalars.ringEquiv LaurentRing GenericField _ (toGenTensorAlgHom (u ⊗ₜ[LaurentRing] v)) =
      ((toGen sl2Datum).symm u.1) ⊗ₜ[GenericField] ((toGen sl2Datum).symm v.1) := by
  rw [toGenTensorAlgHom, Algebra.TensorProduct.lift_tmul, map_mul]
  change ((toGen sl2Datum).symm u.1 ⊗ₜ[GenericField]
      (1 : QuantizedEnveloping sl2Datum genericV)) *
    ((1 : QuantizedEnveloping sl2Datum genericV) ⊗ₜ[GenericField]
      (toGen sl2Datum).symm v.1) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private lemma toGenTensorAlgHom_injective : Function.Injective toGenTensorAlgHom := by
  let v : ℕ × Bool × ℕ × ℕ → QuantizedEnveloping sl2Datum genericV :=
    fun idx ↦ (toGen sl2Datum).symm (sl2IntegralBasis idx : GenericEnveloping sl2Datum)
  have hv : LinearIndependent GenericField v := by
    rw [linearIndependent_iff']
    intro s c hc idx hidx
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset
      (nonZeroDivisors LaurentRing) (s.image c)
    have hd_ne : algebraMap LaurentRing GenericField (d : LaurentRing) ≠ 0 :=
      (map_ne_zero_iff (algebraMap LaurentRing GenericField)
        (IsFractionRing.injective LaurentRing GenericField)).mpr
        (nonZeroDivisors.ne_zero d.2)
    choose g hg using fun i (hi : i ∈ s) ↦ hd (c i) (Finset.mem_image_of_mem c hi)
    have hsum : ∑ i ∈ s.attach, g i.1 i.2 • (sl2IntegralBasis i.1 : GenericEnveloping sl2Datum) =
        0 := by
      have h0 : ∑ i ∈ s.attach,
          (algebraMap LaurentRing GenericField (d : LaurentRing) * c i.1) • v i.1 = 0 := by
        simp only [← smul_smul, ← Finset.smul_sum]
        rw [Finset.sum_attach s (fun i ↦ c i • v i), hc, smul_zero]
      have h1 : ∑ i ∈ s.attach,
          algebraMap LaurentRing GenericField (g i.1 i.2) • v i.1 = 0 := by
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h0
        have hgi := hg i.1 i.2
        rw [Algebra.smul_def] at hgi
        rw [hgi]
      have h2 := congrArg (toGen sl2Datum) h1
      rw [map_sum, map_zero] at h2
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h2
      rw [toGen_algebraMap_smul]; dsimp only [v]; rw [(toGen sl2Datum).apply_symm_apply]
    have hsum' : ∑ i ∈ s.attach, g i.1 i.2 • sl2IntegralBasis i.1 = 0 := by
      apply Subtype.ext; simpa using hsum
    have hmem : (⟨idx, hidx⟩ : {i // i ∈ s}) ∈ s.attach := Finset.mem_attach s ⟨idx, hidx⟩
    have hz : g idx hidx = 0 := by
      have hinj : Function.Injective (Subtype.val : {i // i ∈ s} → ℕ × Bool × ℕ × ℕ) :=
        Subtype.val_injective
      exact (linearIndependent_iff'.mp (sl2IntegralBasis.linearIndependent.comp _ hinj))
        s.attach (fun i ↦ g i.1 i.2) hsum' ⟨idx, hidx⟩ hmem
    have hmul : algebraMap LaurentRing GenericField (d : LaurentRing) * c idx = 0 := by
      have h' := hg idx hidx; rw [hz, map_zero, Algebra.smul_def] at h'; exact h'.symm
    exact (mul_eq_zero.mp hmul).resolve_left hd_ne
  let B := Module.Basis.extend hv.linearIndepOn_id
  have hv2 : LinearIndependent GenericField
      (fun p : (ℕ × Bool × ℕ × ℕ) × (ℕ × Bool × ℕ × ℕ) ↦ v p.1 ⊗ₜ[GenericField] v p.2) := by
    let emb : (ℕ × Bool × ℕ × ℕ) → ↥(hv.linearIndepOn_id.extend (Set.subset_univ _)) :=
      fun idx ↦ ⟨v idx, hv.linearIndepOn_id.subset_extend (Set.subset_univ _) ⟨idx, rfl⟩⟩
    have hemb : Function.Injective emb := fun a b h ↦ by
      have hv_eq : v a = v b := congrArg (fun x ↦ x.1) h
      exact hv.injective hv_eq
    have hcomp := (B.tensorProduct B).linearIndependent.comp (fun p ↦ (emb p.1, emb p.2))
      (fun a b h ↦ Prod.ext (hemb (Prod.ext_iff.mp h).1) (hemb (Prod.ext_iff.mp h).2))
    have hB : (⇑(B.tensorProduct B) ∘ fun p ↦ (emb p.1, emb p.2)) =
        (fun p : (ℕ × Bool × ℕ × ℕ) × (ℕ × Bool × ℕ × ℕ) ↦
          v p.1 ⊗ₜ[GenericField] v p.2) := by
      funext p
      rw [Function.comp_apply, Module.Basis.tensorProduct_apply,
        Module.Basis.extend_apply_self, Module.Basis.extend_apply_self]
    rwa [hB] at hcomp
  intro x y hxy
  rw [← sub_eq_zero]
  set z := x - y
  have hz : toGenTensorAlgHom z = 0 := by rw [map_sub, hxy, sub_self]
  let b2 := sl2IntegralBasis.tensorProduct sl2IntegralBasis
  have hrep : (b2.repr z).sum (fun p c ↦ algebraMap LaurentRing GenericField c •
      (v p.1 ⊗ₜ[GenericField] v p.2)) = 0 := by
    have h0 := congrArg (RestrictScalars.ringEquiv LaurentRing GenericField _) hz
    conv_lhs at h0 => rw [← b2.linearCombination_repr z, Finsupp.linearCombination_apply]
    dsimp only [Finsupp.sum] at h0 ⊢
    rw [map_sum, map_zero] at h0
    have h1 : ∀ p, algebraMap LaurentRing GenericField (b2.repr z p) •
        (v p.1 ⊗ₜ[GenericField] v p.2) =
        RestrictScalars.ringEquiv LaurentRing GenericField _
          (toGenTensorAlgHom (b2.repr z p • b2 p)) := fun p ↦ by
      rw [map_smul, show ∀ (a : LaurentRing) w,
          RestrictScalars.ringEquiv LaurentRing GenericField _ (a • w) =
            algebraMap LaurentRing GenericField a •
              RestrictScalars.ringEquiv LaurentRing GenericField _ w from fun _ _ ↦ rfl]
      dsimp only [b2]
      rw [Module.Basis.tensorProduct_apply, toGenTensorAlgHom_tmul]
    exact (Finset.sum_congr rfl fun p _ ↦ h1 p).trans h0
  have hcoeff := (linearIndependent_iff'.mp hv2) (b2.repr z).support
    (fun p ↦ algebraMap LaurentRing GenericField (b2.repr z p)) hrep
  have hzero : b2.repr z = 0 := Finsupp.ext fun p ↦ by
    by_cases hp : p ∈ (b2.repr z).support
    · exact IsFractionRing.injective LaurentRing GenericField (by simpa using hcoeff p hp)
    · exact Finsupp.notMem_support_iff.mp hp
  exact b2.repr.injective (by simpa using hzero)

private lemma toGenTensorAlgHom_smul (a : LaurentRing)
    (w : lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum) :
    RestrictScalars.ringEquiv LaurentRing GenericField _ (toGenTensorAlgHom (a • w)) =
      algebraMap LaurentRing GenericField a •
        RestrictScalars.ringEquiv LaurentRing GenericField _ (toGenTensorAlgHom w) := by
  rw [map_smul]; rfl

private lemma barAlgebraTensor_smul (c : GenericField)
    (z : QuantizedEnveloping sl2Datum genericV ⊗[GenericField]
      QuantizedEnveloping sl2Datum genericV) :
    barAlgebraTensor sl2Datum (c • z) = barGenericField c • barAlgebraTensor sl2Datum z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [show c • (x ⊗ₜ[GenericField] y) = (c • x) ⊗ₜ[GenericField] y from
        (TensorProduct.smul_tmul' c x y).symm,
      barAlgebraTensor_tmul, barAlgebraTensor_tmul, barAlgebra_smul, TensorProduct.smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

private lemma comul_eDiv_integral_eq (r : ℕ) :
    RestrictScalars.ringEquiv LaurentRing GenericField _
        (toGenTensorAlgHom (∑ s ∈ Finset.range (r + 1), lT ((s * (r - s) : ℕ) : ℤ) •
          ((sl2IntegralEDiv s * sl2IntegralK ^ (r - s)) ⊗ₜ[LaurentRing]
            sl2IntegralEDiv (r - s)))) =
      comul sl2Datum genericV (eDiv sl2Datum genericV () r) := by
  rw [comul_apply, comul_eDiv sl2Datum genericV_ne_zero
    (quantumFactorial_qRoot_genericV_ne_zero sl2Datum () r), sl2_qRoot]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [toGenTensorAlgHom_smul, toGenTensorAlgHom_tmul, Subalgebra.coe_mul, Subalgebra.coe_pow,
    map_mul, map_pow, algebraMap_T]
  simp only [sl2IntegralEDiv_val, sl2IntegralK_val]; rfl

private lemma comul_fDiv_integral_eq (r : ℕ) :
    RestrictScalars.ringEquiv LaurentRing GenericField _
        (toGenTensorAlgHom (∑ s ∈ Finset.range (r + 1), lT ((s * (r - s) : ℕ) : ℤ) •
          (sl2IntegralFDiv (r - s) ⊗ₜ[LaurentRing]
            (sl2IntegralFDiv s * sl2IntegralKInv ^ (r - s))))) =
      comul sl2Datum genericV (fDiv sl2Datum genericV () r) := by
  rw [comul_apply, comul_fDiv sl2Datum genericV_ne_zero
    (quantumFactorial_qRoot_genericV_ne_zero sl2Datum () r), sl2_qRoot]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [toGenTensorAlgHom_smul, toGenTensorAlgHom_tmul, Subalgebra.coe_mul, Subalgebra.coe_pow,
    map_mul, map_pow, algebraMap_T]
  simp only [sl2IntegralFDiv_val, sl2IntegralKInv_val]; rfl

private lemma barComul_eDiv_integral_eq (r : ℕ) :
    RestrictScalars.ringEquiv LaurentRing GenericField _
        (toGenTensorAlgHom (∑ s ∈ Finset.range (r + 1), lT (-((s * (r - s) : ℕ) : ℤ)) •
          ((sl2IntegralEDiv s * sl2IntegralKInv ^ (r - s)) ⊗ₜ[LaurentRing]
            sl2IntegralEDiv (r - s)))) =
      barComul sl2Datum genericV (eDiv sl2Datum genericV () r) := by
  rw [← barAlgebra_eDiv sl2Datum () r, barComul_comp_barAlgebra]
  change _ = barAlgebraTensor sl2Datum (Coalgebra.comul (R := GenericField)
    (eDiv sl2Datum genericV () r))
  rw [comul_eDiv sl2Datum genericV_ne_zero
    (quantumFactorial_qRoot_genericV_ne_zero sl2Datum () r), sl2_qRoot]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [toGenTensorAlgHom_smul, toGenTensorAlgHom_tmul, Subalgebra.coe_mul, Subalgebra.coe_pow,
    map_mul, map_pow, algebraMap_T, barAlgebraTensor_smul, barAlgebraTensor_tmul, map_mul,
    map_pow, map_pow, barAlgebra_eDiv, barAlgebra_eDiv, barAlgebra_k, barGenericField_genericV,
    inv_pow, ← zpow_natCast, ← zpow_neg]
  simp only [sl2IntegralEDiv_val, sl2IntegralKInv_val]; rfl

private lemma barComul_fDiv_integral_eq (r : ℕ) :
    RestrictScalars.ringEquiv LaurentRing GenericField _
        (toGenTensorAlgHom (∑ s ∈ Finset.range (r + 1), lT (-((s * (r - s) : ℕ) : ℤ)) •
          (sl2IntegralFDiv (r - s) ⊗ₜ[LaurentRing]
            (sl2IntegralFDiv s * sl2IntegralK ^ (r - s))))) =
      barComul sl2Datum genericV (fDiv sl2Datum genericV () r) := by
  rw [← barAlgebra_fDiv sl2Datum () r, barComul_comp_barAlgebra]
  change _ = barAlgebraTensor sl2Datum (Coalgebra.comul (R := GenericField)
    (fDiv sl2Datum genericV () r))
  rw [comul_fDiv sl2Datum genericV_ne_zero
    (quantumFactorial_qRoot_genericV_ne_zero sl2Datum () r), sl2_qRoot]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [toGenTensorAlgHom_smul, toGenTensorAlgHom_tmul, Subalgebra.coe_mul, Subalgebra.coe_pow,
    map_mul, map_pow, algebraMap_T, barAlgebraTensor_smul, barAlgebraTensor_tmul, map_mul,
    map_pow, map_pow, barAlgebra_fDiv, barAlgebra_fDiv, barAlgebra_kInv, barGenericField_genericV,
    inv_pow, ← zpow_natCast, ← zpow_neg]
  simp only [sl2IntegralFDiv_val, sl2IntegralK_val]; rfl

private lemma comul_mem_integral (u : lusztigForm sl2Datum) :
    ∃ w : lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum,
      RestrictScalars.ringEquiv LaurentRing GenericField _ (toGenTensorAlgHom w) =
        comul sl2Datum genericV ((toGen sl2Datum).symm u.1) := by
  refine lusztigForm_induction sl2Datum
    (p := fun y ↦ ∃ w, RestrictScalars.ringEquiv LaurentRing GenericField _
      (toGenTensorAlgHom w) = comul sl2Datum genericV ((toGen sl2Datum).symm y))
    (fun ⟨⟩ r ↦ ⟨_, by
      rw [show (toGen sl2Datum).symm (eDiv sl2Datum genericV () r : GenericEnveloping sl2Datum) =
        eDiv sl2Datum genericV () r from (toGen sl2Datum).symm_apply_apply _,
        comul_eDiv_integral_eq]⟩)
    (fun ⟨⟩ r ↦ ⟨_, by
      rw [show (toGen sl2Datum).symm (fDiv sl2Datum genericV () r : GenericEnveloping sl2Datum) =
        fDiv sl2Datum genericV () r from (toGen sl2Datum).symm_apply_apply _,
        comul_fDiv_integral_eq]⟩)
    (fun ⟨⟩ ↦ ⟨sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralK, by
      rw [toGenTensorAlgHom_tmul, sl2IntegralK_val]
      change k sl2Datum genericV () ⊗ₜ[GenericField] k sl2Datum genericV () =
        comul sl2Datum genericV (k sl2Datum genericV ())
      rw [comul_apply, comul_k]⟩)
    (fun ⟨⟩ ↦ ⟨sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralKInv, by
      rw [toGenTensorAlgHom_tmul, sl2IntegralKInv_val]
      change kInv sl2Datum genericV () ⊗ₜ[GenericField] kInv sl2Datum genericV () =
        comul sl2Datum genericV (kInv sl2Datum genericV ())
      rw [comul_apply, comul_kInv]⟩)
    (fun a ↦ ⟨a • 1, by
      rw [toGenTensorAlgHom_smul, map_one, map_one,
        show (toGen sl2Datum).symm (algebraMap LaurentRing _ a) =
          algebraMap LaurentRing GenericField a • 1 from (toGen sl2Datum).symm_apply_eq.mpr
            (by rw [toGen_algebraMap_smul, map_one, Algebra.algebraMap_eq_smul_one]),
        map_smul, map_one]⟩)
    (fun _ _ _ _ ha hb ↦ by
      rcases ha with ⟨w1, hw1⟩; rcases hb with ⟨w2, hw2⟩
      exact ⟨w1 + w2, by rw [map_add, map_add, map_add, map_add, hw1, hw2]⟩)
    (fun _ _ _ _ ha hb ↦ by
      rcases ha with ⟨w1, hw1⟩; rcases hb with ⟨w2, hw2⟩
      exact ⟨w1 * w2, by rw [map_mul, map_mul, map_mul, map_mul, hw1, hw2]⟩)
    u.2

private lemma barComul_mem_integral (u : lusztigForm sl2Datum) :
    ∃ w : lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum,
      RestrictScalars.ringEquiv LaurentRing GenericField _ (toGenTensorAlgHom w) =
        barComul sl2Datum genericV ((toGen sl2Datum).symm u.1) := by
  refine lusztigForm_induction sl2Datum
    (p := fun y ↦ ∃ w, RestrictScalars.ringEquiv LaurentRing GenericField _
      (toGenTensorAlgHom w) = barComul sl2Datum genericV ((toGen sl2Datum).symm y))
    (fun ⟨⟩ r ↦ ⟨_, by
      rw [show (toGen sl2Datum).symm (eDiv sl2Datum genericV () r : GenericEnveloping sl2Datum) =
        eDiv sl2Datum genericV () r from (toGen sl2Datum).symm_apply_apply _,
        barComul_eDiv_integral_eq]⟩)
    (fun ⟨⟩ r ↦ ⟨_, by
      rw [show (toGen sl2Datum).symm (fDiv sl2Datum genericV () r : GenericEnveloping sl2Datum) =
        fDiv sl2Datum genericV () r from (toGen sl2Datum).symm_apply_apply _,
        barComul_fDiv_integral_eq]⟩)
    (fun ⟨⟩ ↦ ⟨sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralK, by
      rw [toGenTensorAlgHom_tmul, sl2IntegralK_val]
      change k sl2Datum genericV () ⊗ₜ[GenericField] k sl2Datum genericV () =
        barComul sl2Datum genericV (k sl2Datum genericV ())
      rw [barComul_k]⟩)
    (fun ⟨⟩ ↦ ⟨sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralKInv, by
      rw [toGenTensorAlgHom_tmul, sl2IntegralKInv_val]
      change kInv sl2Datum genericV () ⊗ₜ[GenericField] kInv sl2Datum genericV () =
        barComul sl2Datum genericV (kInv sl2Datum genericV ())
      rw [barComul_kInv]⟩)
    (fun a ↦ ⟨a • 1, by
      rw [toGenTensorAlgHom_smul, map_one, map_one,
        show (toGen sl2Datum).symm (algebraMap LaurentRing _ a) =
          algebraMap LaurentRing GenericField a • 1 from (toGen sl2Datum).symm_apply_eq.mpr
            (by rw [toGen_algebraMap_smul, map_one, Algebra.algebraMap_eq_smul_one]),
        map_smul, map_one]⟩)
    (fun _ _ _ _ ha hb ↦ by
      rcases ha with ⟨w1, hw1⟩; rcases hb with ⟨w2, hw2⟩
      exact ⟨w1 + w2, by rw [map_add, map_add, map_add, map_add, hw1, hw2]⟩)
    (fun _ _ _ _ ha hb ↦ by
      rcases ha with ⟨w1, hw1⟩; rcases hb with ⟨w2, hw2⟩
      exact ⟨w1 * w2, by rw [map_mul, map_mul, map_mul, map_mul, hw1, hw2]⟩)
    u.2

private def liftIntegralComul
    (f : QuantizedEnveloping sl2Datum genericV →ₐ[GenericField]
      (QuantizedEnveloping sl2Datum genericV ⊗[GenericField] QuantizedEnveloping sl2Datum genericV))
    (hf : ∀ u : lusztigForm sl2Datum,
      ∃ w : lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum,
        RestrictScalars.ringEquiv LaurentRing GenericField _ (toGenTensorAlgHom w) =
          f ((toGen sl2Datum).symm u.1)) :
    lusztigForm sl2Datum →ₐ[LaurentRing]
      (lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum) where
  toFun u := Classical.choose (hf u)
  map_one' := toGenTensorAlgHom_injective <|
      (RestrictScalars.ringEquiv LaurentRing GenericField _).injective <| by
    rw [Classical.choose_spec (hf 1), OneMemClass.coe_one, map_one, map_one, map_one]; rfl
  map_mul' u v := toGenTensorAlgHom_injective <|
      (RestrictScalars.ringEquiv LaurentRing GenericField _).injective <| by
    have hu := Classical.choose_spec (hf u)
    have hv := Classical.choose_spec (hf v)
    rw [Classical.choose_spec (hf (u * v)), Subalgebra.coe_mul, map_mul, map_mul, map_mul,
      map_mul]; conv_rhs => rw [hu, hv]
  map_zero' := toGenTensorAlgHom_injective <|
      (RestrictScalars.ringEquiv LaurentRing GenericField _).injective <| by
    rw [Classical.choose_spec (hf 0), ZeroMemClass.coe_zero, map_zero, map_zero, map_zero,
      map_zero]
  map_add' u v := toGenTensorAlgHom_injective <|
      (RestrictScalars.ringEquiv LaurentRing GenericField _).injective <| by
    have hu := Classical.choose_spec (hf u)
    have hv := Classical.choose_spec (hf v)
    rw [Classical.choose_spec (hf (u + v)), Subalgebra.coe_add, map_add, map_add, map_add,
      map_add]; conv_rhs => rw [hu, hv]
  commutes' a := toGenTensorAlgHom_injective <|
      (RestrictScalars.ringEquiv LaurentRing GenericField _).injective <| by
    have ha : (toGen sl2Datum).symm (algebraMap LaurentRing (lusztigForm sl2Datum) a :
        GenericEnveloping sl2Datum) =
        algebraMap GenericField (QuantizedEnveloping sl2Datum genericV)
          (algebraMap LaurentRing GenericField a) :=
      (toGen sl2Datum).symm_apply_eq.mpr
        (by rw [Algebra.algebraMap_eq_smul_one (R := GenericField), toGen_algebraMap_smul, map_one,
              ← Algebra.algebraMap_eq_smul_one]; rfl)
    rw [Classical.choose_spec (hf (algebraMap LaurentRing _ a)), ha, AlgHom.commutes f,
      AlgHom.commutes toGenTensorAlgHom]; rfl

/-- Integral coproduct $\Delta_{\mathcal{A}} : U_{\mathcal{A}}(\mathfrak{sl}_2) \to
U_{\mathcal{A}}(\mathfrak{sl}_2) \otimes_{\mathcal{A}} U_{\mathcal{A}}(\mathfrak{sl}_2)$. -/
def sl2IntegralComul :
    lusztigForm sl2Datum →ₐ[LaurentRing]
      (lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum) :=
  liftIntegralComul (comul sl2Datum genericV) comul_mem_integral

/-- Integral bar-twisted coproduct $\overline{\Delta}_{\mathcal{A}} :
U_{\mathcal{A}}(\mathfrak{sl}_2) \to
U_{\mathcal{A}}(\mathfrak{sl}_2) \otimes_{\mathcal{A}} U_{\mathcal{A}}(\mathfrak{sl}_2)$. -/
def sl2IntegralBarComul :
    lusztigForm sl2Datum →ₐ[LaurentRing]
      (lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum) :=
  liftIntegralComul (barComul sl2Datum genericV) barComul_mem_integral

private lemma sl2IntegralComul_spec (u : lusztigForm sl2Datum) :
    RestrictScalars.ringEquiv LaurentRing GenericField _
        (toGenTensorAlgHom (sl2IntegralComul u)) =
      comul sl2Datum genericV ((toGen sl2Datum).symm u.1) :=
  Classical.choose_spec (comul_mem_integral u)

private lemma sl2IntegralBarComul_spec (u : lusztigForm sl2Datum) :
    RestrictScalars.ringEquiv LaurentRing GenericField _
        (toGenTensorAlgHom (sl2IntegralBarComul u)) =
      barComul sl2Datum genericV ((toGen sl2Datum).symm u.1) :=
  Classical.choose_spec (barComul_mem_integral u)

@[simp] theorem sl2IntegralComul_k :
    sl2IntegralComul sl2IntegralK = sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralK :=
  toGenTensorAlgHom_injective <|
    (RestrictScalars.ringEquiv LaurentRing GenericField _).injective <| by
      rw [sl2IntegralComul_spec, toGenTensorAlgHom_tmul, sl2IntegralK_val]
      change comul sl2Datum genericV (k sl2Datum genericV ()) =
        k sl2Datum genericV () ⊗ₜ[GenericField] k sl2Datum genericV ()
      rw [comul_apply, comul_k]

@[simp] theorem sl2IntegralComul_kInv :
    sl2IntegralComul sl2IntegralKInv = sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralKInv :=
  toGenTensorAlgHom_injective <|
    (RestrictScalars.ringEquiv LaurentRing GenericField _).injective <| by
      rw [sl2IntegralComul_spec, toGenTensorAlgHom_tmul, sl2IntegralKInv_val]
      change comul sl2Datum genericV (kInv sl2Datum genericV ()) =
        kInv sl2Datum genericV () ⊗ₜ[GenericField] kInv sl2Datum genericV ()
      rw [comul_apply, comul_kInv]

@[simp] theorem sl2IntegralBarComul_k :
    sl2IntegralBarComul sl2IntegralK = sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralK :=
  toGenTensorAlgHom_injective <|
    (RestrictScalars.ringEquiv LaurentRing GenericField _).injective <| by
      rw [sl2IntegralBarComul_spec, toGenTensorAlgHom_tmul, sl2IntegralK_val]
      change barComul sl2Datum genericV (k sl2Datum genericV ()) =
        k sl2Datum genericV () ⊗ₜ[GenericField] k sl2Datum genericV ()
      rw [barComul_k]

@[simp] theorem sl2IntegralBarComul_kInv :
    sl2IntegralBarComul sl2IntegralKInv = sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralKInv :=
  toGenTensorAlgHom_injective <|
    (RestrictScalars.ringEquiv LaurentRing GenericField _).injective <| by
      rw [sl2IntegralBarComul_spec, toGenTensorAlgHom_tmul, sl2IntegralKInv_val]
      change barComul sl2Datum genericV (kInv sl2Datum genericV ()) =
        kInv sl2Datum genericV () ⊗ₜ[GenericField] kInv sl2Datum genericV ()
      rw [barComul_kInv]

/-- Divided-power formula for `sl2IntegralComul (sl2IntegralEDiv r)`. -/
theorem sl2IntegralComul_eDiv (r : ℕ) :
    sl2IntegralComul (sl2IntegralEDiv r) =
      ∑ s ∈ Finset.range (r + 1), LaurentPolynomial.T (R := ℤ) ((s * (r - s) : ℕ) : ℤ) •
        ((sl2IntegralEDiv s * sl2IntegralK ^ (r - s)) ⊗ₜ[LaurentRing] sl2IntegralEDiv (r - s)) :=
  toGenTensorAlgHom_injective <|
    (RestrictScalars.ringEquiv LaurentRing GenericField _).injective <| by
      rw [sl2IntegralComul_spec, sl2IntegralEDiv_val,
        show (toGen sl2Datum).symm (eDiv sl2Datum genericV () r : GenericEnveloping sl2Datum) =
          eDiv sl2Datum genericV () r from (toGen sl2Datum).symm_apply_apply _,
        ← comul_eDiv_integral_eq r]

/-- Divided-power formula for `sl2IntegralComul (sl2IntegralFDiv r)`. -/
theorem sl2IntegralComul_fDiv (r : ℕ) :
    sl2IntegralComul (sl2IntegralFDiv r) =
      ∑ s ∈ Finset.range (r + 1), LaurentPolynomial.T (R := ℤ) ((s * (r - s) : ℕ) : ℤ) •
        (sl2IntegralFDiv (r - s) ⊗ₜ[LaurentRing]
          (sl2IntegralFDiv s * sl2IntegralKInv ^ (r - s))) :=
  toGenTensorAlgHom_injective <|
    (RestrictScalars.ringEquiv LaurentRing GenericField _).injective <| by
      rw [sl2IntegralComul_spec, sl2IntegralFDiv_val,
        show (toGen sl2Datum).symm (fDiv sl2Datum genericV () r : GenericEnveloping sl2Datum) =
          fDiv sl2Datum genericV () r from (toGen sl2Datum).symm_apply_apply _,
        ← comul_fDiv_integral_eq r]

@[simp] theorem sl2IntegralComul_e :
    sl2IntegralComul sl2IntegralE =
      sl2IntegralE ⊗ₜ[LaurentRing] 1 + sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralE := by
  have h1 : sl2IntegralEDiv 0 = 1 := by apply Subtype.ext; simp; rfl
  rw [← sl2IntegralEDiv_one, sl2IntegralComul_eDiv 1, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [h1, add_comm]

@[simp] theorem sl2IntegralComul_f :
    sl2IntegralComul sl2IntegralF =
      1 ⊗ₜ[LaurentRing] sl2IntegralF + sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralKInv := by
  have h1 : sl2IntegralFDiv 0 = 1 := by apply Subtype.ext; simp; rfl
  rw [← sl2IntegralFDiv_one, sl2IntegralComul_fDiv 1, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [h1, add_comm]

/-- Divided-power formula for `sl2IntegralBarComul (sl2IntegralEDiv r)`. -/
theorem sl2IntegralBarComul_eDiv (r : ℕ) :
    sl2IntegralBarComul (sl2IntegralEDiv r) =
      ∑ s ∈ Finset.range (r + 1), LaurentPolynomial.T (R := ℤ) (-((s * (r - s) : ℕ) : ℤ)) •
        ((sl2IntegralEDiv s * sl2IntegralKInv ^ (r - s)) ⊗ₜ[LaurentRing]
          sl2IntegralEDiv (r - s)) :=
  toGenTensorAlgHom_injective <|
    (RestrictScalars.ringEquiv LaurentRing GenericField _).injective <| by
      rw [sl2IntegralBarComul_spec, sl2IntegralEDiv_val,
        show (toGen sl2Datum).symm (eDiv sl2Datum genericV () r : GenericEnveloping sl2Datum) =
          eDiv sl2Datum genericV () r from (toGen sl2Datum).symm_apply_apply _,
        ← barComul_eDiv_integral_eq r]

/-- Divided-power formula for `sl2IntegralBarComul (sl2IntegralFDiv r)`. -/
theorem sl2IntegralBarComul_fDiv (r : ℕ) :
    sl2IntegralBarComul (sl2IntegralFDiv r) =
      ∑ s ∈ Finset.range (r + 1), LaurentPolynomial.T (R := ℤ) (-((s * (r - s) : ℕ) : ℤ)) •
        (sl2IntegralFDiv (r - s) ⊗ₜ[LaurentRing]
          (sl2IntegralFDiv s * sl2IntegralK ^ (r - s))) :=
  toGenTensorAlgHom_injective <|
    (RestrictScalars.ringEquiv LaurentRing GenericField _).injective <| by
      rw [sl2IntegralBarComul_spec, sl2IntegralFDiv_val,
        show (toGen sl2Datum).symm (fDiv sl2Datum genericV () r : GenericEnveloping sl2Datum) =
          fDiv sl2Datum genericV () r from (toGen sl2Datum).symm_apply_apply _,
        ← barComul_fDiv_integral_eq r]

@[simp] theorem sl2IntegralBarComul_e :
    sl2IntegralBarComul sl2IntegralE =
      sl2IntegralE ⊗ₜ[LaurentRing] 1 + sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralE := by
  have h1 : sl2IntegralEDiv 0 = 1 := by apply Subtype.ext; simp; rfl
  rw [← sl2IntegralEDiv_one, sl2IntegralBarComul_eDiv 1, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [h1, add_comm]

@[simp] theorem sl2IntegralBarComul_f :
    sl2IntegralBarComul sl2IntegralF =
      1 ⊗ₜ[LaurentRing] sl2IntegralF + sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralK := by
  have h1 : sl2IntegralFDiv 0 = 1 := by apply Subtype.ext; simp; rfl
  rw [← sl2IntegralFDiv_one, sl2IntegralBarComul_fDiv 1, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [h1, add_comm]

/-- Truncated integral quasi-$R$-matrix $\Theta_{m, n}$ on $L_{\mathcal{A}}(m) \otimes_{\mathcal{A}}
L_{\mathcal{A}}(n)$. -/
def ladderQuasiR (m n : ℕ) :
    Module.End LaurentRing (IntegralLadder m ⊗[LaurentRing] IntegralLadder n) :=
  ∑ r ∈ Finset.range (min m n + 1), ladderTensorAction m n (quasiRComponent r)

/-- Truncated inverse integral quasi-$R$-matrix $\overline{\Theta}_{m, n}$ on
$L_{\mathcal{A}}(m) \otimes_{\mathcal{A}} L_{\mathcal{A}}(n)$. -/
def ladderQuasiRInv (m n : ℕ) :
    Module.End LaurentRing (IntegralLadder m ⊗[LaurentRing] IntegralLadder n) :=
  ∑ r ∈ Finset.range (min m n + 1), ladderTensorAction m n (quasiRInvComponent r)

/-- Defining sum formula for `ladderQuasiR`. -/
theorem ladderQuasiR_def (m n : ℕ) :
    ladderQuasiR m n =
      ∑ r ∈ Finset.range (min m n + 1), ladderTensorAction m n (quasiRComponent r) := by
  rfl

/-- Defining sum formula for `ladderQuasiRInv`. -/
theorem ladderQuasiRInv_def (m n : ℕ) :
    ladderQuasiRInv m n =
      ∑ r ∈ Finset.range (min m n + 1), ladderTensorAction m n (quasiRInvComponent r) := by
  rfl

private lemma ladderTensorAction_quasiR_zero_of_lt {m n r : ℕ} (hr : min m n < r) :
    ladderTensorAction m n (quasiRComponent r) = 0 := by
  rcases min_lt_iff.mp hr with hm | hn
  · apply TensorProduct.ext'; intro f g
    rw [quasiRComponent_def, map_smul, LinearMap.smul_apply, ladderTensorAction_tmul,
      integralLadderAction_fDiv_zero_of_lt hm, LinearMap.zero_apply, TensorProduct.zero_tmul,
      smul_zero, LinearMap.zero_apply]
  · apply TensorProduct.ext'; intro f g
    rw [quasiRComponent_def, map_smul, LinearMap.smul_apply, ladderTensorAction_tmul,
      integralLadderAction_eDiv_zero_of_lt hn, LinearMap.zero_apply, TensorProduct.tmul_zero,
      smul_zero, LinearMap.zero_apply]

private lemma ladderTensorAction_quasiRInv_zero_of_lt {m n r : ℕ} (hr : min m n < r) :
    ladderTensorAction m n (quasiRInvComponent r) = 0 := by
  rcases min_lt_iff.mp hr with hm | hn
  · apply TensorProduct.ext'; intro f g
    rw [quasiRInvComponent_def, map_smul, LinearMap.smul_apply, ladderTensorAction_tmul,
      integralLadderAction_fDiv_zero_of_lt hm, LinearMap.zero_apply, TensorProduct.zero_tmul,
      smul_zero, LinearMap.zero_apply]
  · apply TensorProduct.ext'; intro f g
    rw [quasiRInvComponent_def, map_smul, LinearMap.smul_apply, ladderTensorAction_tmul,
      integralLadderAction_eDiv_zero_of_lt hn, LinearMap.zero_apply, TensorProduct.tmul_zero,
      smul_zero, LinearMap.zero_apply]

private lemma ladderQuasiR_mul_aux (m n : ℕ)
    (A B : ℕ → lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum)
    (hA0 : ∀ r, min m n < r → ladderTensorAction m n (A r) = 0)
    (hB0 : ∀ r, min m n < r → ladderTensorAction m n (B r) = 0)
    (hsum : ∀ N : ℕ, ∑ r ∈ Finset.range (N + 1), A r * B (N - r) =
      if N = 0 then 1 else 0) :
    (∑ r ∈ Finset.range (min m n + 1), ladderTensorAction m n (A r)) ∘ₗ
      (∑ s ∈ Finset.range (min m n + 1), ladderTensorAction m n (B s)) = LinearMap.id := by
  classical
  set K := min m n
  change (∑ r ∈ Finset.range (K + 1), ladderTensorAction m n (A r)) *
    (∑ s ∈ Finset.range (K + 1), ladderTensorAction m n (B s)) = 1
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let S := (Finset.range (2 * K + 1)).sigma (fun N ↦ Finset.range (N + 1))
  have hsub : ∑ p ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
      ladderTensorAction m n (A p.1) * ladderTensorAction m n (B p.2) =
      ∑ q ∈ S.filter (fun q ↦ q.2 ≤ K ∧ q.1 - q.2 ≤ K),
        ladderTensorAction m n (A q.2) * ladderTensorAction m n (B (q.1 - q.2)) := by
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.1⟩) (fun q ↦ (q.2, q.1 - q.2))
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ Prod.ext rfl (Nat.add_sub_cancel_left _ _))
      (fun q hq ↦ ?_) (fun p _ ↦ by dsimp; rw [Nat.add_sub_cancel_left])
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]; omega
    · simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
    · simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq
      refine Sigma.ext (Nat.add_sub_of_le (by omega)) (by simp)
  have hext : ∑ q ∈ S.filter (fun q ↦ q.2 ≤ K ∧ q.1 - q.2 ≤ K),
      ladderTensorAction m n (A q.2) * ladderTensorAction m n (B (q.1 - q.2)) =
      ∑ q ∈ S, ladderTensorAction m n (A q.2) * ladderTensorAction m n (B (q.1 - q.2)) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hqf ↦ ?_
    simp only [Finset.mem_filter, not_and, not_le] at hqf
    by_cases h1 : q.2 ≤ K
    · rw [hB0 _ (hqf ‹_› h1), mul_zero]
    · rw [hA0 _ (Nat.lt_of_not_ge h1), zero_mul]
  rw [hsub, hext]; dsimp only [S]; rw [Finset.sum_sigma]
  have hN : ∀ N ∈ Finset.range (2 * K + 1),
      (∑ r ∈ Finset.range (N + 1), ladderTensorAction m n (A r) *
        ladderTensorAction m n (B (N - r))) = if N = 0 then 1 else 0 := fun N _ ↦ by
    simp_rw [← map_mul, ← map_sum, hsum N]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hN, Finset.sum_ite_eq']; simp

/-- Right inverse identity $\Theta_{m, n} \circ \overline{\Theta}_{m, n} = \mathrm{id}$. -/
theorem ladderQuasiR_comp_inv (m n : ℕ) :
    ladderQuasiR m n ∘ₗ ladderQuasiRInv m n = LinearMap.id :=
  ladderQuasiR_mul_aux m n quasiRComponent quasiRInvComponent
    (fun _ hr ↦ ladderTensorAction_quasiR_zero_of_lt hr)
    (fun _ hr ↦ ladderTensorAction_quasiRInv_zero_of_lt hr)
    sum_quasiRComponent_mul_inv

/-- Left inverse identity $\overline{\Theta}_{m, n} \circ \Theta_{m, n} = \mathrm{id}$. -/
theorem ladderQuasiRInv_comp (m n : ℕ) :
    ladderQuasiRInv m n ∘ₗ ladderQuasiR m n = LinearMap.id :=
  ladderQuasiR_mul_aux m n quasiRInvComponent quasiRComponent
    (fun _ hr ↦ ladderTensorAction_quasiRInv_zero_of_lt hr)
    (fun _ hr ↦ ladderTensorAction_quasiR_zero_of_lt hr)
    sum_quasiRInvComponent_mul

/-- Equivalence $\Theta_{m, n} : L_{\mathcal{A}}(m) \otimes_{\mathcal{A}} L_{\mathcal{A}}(n)
\xrightarrow{\sim} L_{\mathcal{A}}(m) \otimes_{\mathcal{A}} L_{\mathcal{A}}(n)$. -/
def ladderQuasiREquiv (m n : ℕ) :
    (IntegralLadder m ⊗[LaurentRing] IntegralLadder n) ≃ₗ[LaurentRing]
      (IntegralLadder m ⊗[LaurentRing] IntegralLadder n) :=
  LinearEquiv.ofLinearMap (ladderQuasiR m n) (ladderQuasiRInv m n)
    (ladderQuasiR_comp_inv m n) (ladderQuasiRInv_comp m n)

@[simp] theorem ladderQuasiREquiv_apply (m n : ℕ)
    (z : IntegralLadder m ⊗[LaurentRing] IntegralLadder n) :
    ladderQuasiREquiv m n z = ladderQuasiR m n z := by simp [ladderQuasiREquiv]

@[simp] theorem ladderQuasiREquiv_symm_apply (m n : ℕ)
    (z : IntegralLadder m ⊗[LaurentRing] IntegralLadder n) :
    (ladderQuasiREquiv m n).symm z = ladderQuasiRInv m n z := by simp [ladderQuasiREquiv]

private lemma integralLadderAction_emb (m : ℕ) (u : lusztigForm sl2Datum) (f₀ : IntegralLadder m) :
    algebraMap LaurentRing GenericField ∘ integralLadderAction m u f₀ =
      genLadderHom m ((toGen sl2Datum).symm u.1) (algebraMap LaurentRing GenericField ∘ f₀) := by
  have hfac1 : TauCeti.quantumFactorial genericV 1 = 1 := by
    simp [TauCeti.quantumFactorial_succ, TauCeti.quantumInteger_one genericV_sub_inv_ne_zero]
  have he : ∀ r (f₀ : IntegralLadder m),
      algebraMap LaurentRing GenericField ∘ integralLadderAction m (sl2IntegralEDiv r) f₀ =
        genLadderHom m (eDiv sl2Datum genericV () r)
          (algebraMap LaurentRing GenericField ∘ f₀) := by
    intro r; induction r with
    | zero =>
      intro f₀; ext j
      have h1 : sl2IntegralEDiv 0 = 1 := by apply Subtype.ext; simp; rfl
      simp [h1]
    | succ r ih =>
      intro f₀
      have hmul : sl2IntegralE * sl2IntegralEDiv r =
          TauCeti.laurentQuantumInteger ((r : ℤ) + 1) • sl2IntegralEDiv (r + 1) := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Subalgebra.coe_smul, sl2IntegralE_val, sl2IntegralEDiv_val]
        change toGen sl2Datum (e sl2Datum genericV ()) *
          toGen sl2Datum (eDiv sl2Datum genericV () r) = _
        have hsub : qRoot sl2Datum genericV () - (qRoot sl2Datum genericV ())⁻¹ ≠ 0 := by
          simpa [sl2_qRoot] using genericV_sub_inv_ne_zero
        rw [← map_mul, ← eDiv_one sl2Datum genericV hsub,
          eDiv_mul_eDiv sl2Datum genericV (quantumFactorial_qRoot_genericV_ne_zero _ _ _),
          sl2_qRoot, TauCeti.quantumBinomial_eq_div (genericV_qFac_ne_zero (1 + r))
            (Nat.le_add_right 1 r),
          Nat.add_sub_cancel_left, hfac1, one_mul, Nat.add_comm 1 r,
          TauCeti.quantumFactorial_succ, mul_div_cancel_left₀ _ (genericV_qFac_ne_zero r),
          ← algebraMap_laurentQuantumInteger, toGen_algebraMap_smul]
        rfl
      have he_gen : ∀ g : IntegralLadder m,
          algebraMap LaurentRing GenericField ∘ integralLadderAction m sl2IntegralE g =
            genLadderHom m (e sl2Datum genericV ()) (algebraMap LaurentRing GenericField ∘ g) := by
        intro g; ext j; simp only [Function.comp_apply]
        rw [integralLadderAction_e, show genLadderHom m (e sl2Datum genericV ()) = genE m from
          lift_e sl2Datum genericV _ _ _ _ _ ()]
        simp only [genE, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with h
        · rw [map_mul, algebraMap_laurentQuantumInteger]; rfl
        · rw [map_zero]
      have hq_ne : TauCeti.quantumInteger genericV ((r : ℤ) + 1) ≠ 0 := by
        simpa [sl2_qRoot] using quantumInteger_qRoot_genericV_ne_zero sl2Datum () (by omega)
      have hcomb : TauCeti.quantumInteger genericV ((r : ℤ) + 1) •
          (algebraMap LaurentRing GenericField ∘
            integralLadderAction m (sl2IntegralEDiv (r + 1)) f₀) =
          TauCeti.quantumInteger genericV ((r : ℤ) + 1) •
            genLadderHom m (eDiv sl2Datum genericV () (r + 1))
              (algebraMap LaurentRing GenericField ∘ f₀) := by
        have hL : TauCeti.quantumInteger genericV ((r : ℤ) + 1) •
            (algebraMap LaurentRing GenericField ∘
              integralLadderAction m (sl2IntegralEDiv (r + 1)) f₀) =
            algebraMap LaurentRing GenericField ∘ integralLadderAction m
              (TauCeti.laurentQuantumInteger ((r : ℤ) + 1) • sl2IntegralEDiv (r + 1)) f₀ := by
          ext j
          simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul,
            integralLadderAction_eDiv, Algebra.smul_def]
          by_cases h : (j : ℕ) + (r + 1) ≤ m
          · simp [h, algebraMap_laurentQuantumInteger]
          · simp [h]
        rw [hL, ← hmul, map_mul, mul_apply_eq_comp, he_gen, ih, ← mul_apply_eq_comp, ← map_mul]
        have hmulE : e sl2Datum genericV () * eDiv sl2Datum genericV () r =
            TauCeti.quantumInteger genericV ((r : ℤ) + 1) • eDiv sl2Datum genericV () (r + 1) := by
          have hsub : qRoot sl2Datum genericV () - (qRoot sl2Datum genericV ())⁻¹ ≠ 0 := by
            simpa [sl2_qRoot] using genericV_sub_inv_ne_zero
          rw [← eDiv_one sl2Datum genericV hsub,
            eDiv_mul_eDiv sl2Datum genericV (quantumFactorial_qRoot_genericV_ne_zero _ _ _),
            sl2_qRoot, TauCeti.quantumBinomial_eq_div (genericV_qFac_ne_zero (1 + r))
              (Nat.le_add_right 1 r),
            Nat.add_sub_cancel_left, hfac1, one_mul, Nat.add_comm 1 r,
            TauCeti.quantumFactorial_succ, mul_div_cancel_left₀ _ (genericV_qFac_ne_zero r)]
        rw [hmulE, map_smul]; rfl
      ext j; exact mul_left_cancel₀ hq_ne (congrFun hcomb j)
  have hf : ∀ r (f₀ : IntegralLadder m),
      algebraMap LaurentRing GenericField ∘ integralLadderAction m (sl2IntegralFDiv r) f₀ =
        genLadderHom m (fDiv sl2Datum genericV () r)
          (algebraMap LaurentRing GenericField ∘ f₀) := by
    intro r; induction r with
    | zero =>
      intro f₀; ext j
      have h1 : sl2IntegralFDiv 0 = 1 := by apply Subtype.ext; simp; rfl
      simp [h1]
    | succ r ih =>
      intro f₀
      have hmul : sl2IntegralF * sl2IntegralFDiv r =
          TauCeti.laurentQuantumInteger ((r : ℤ) + 1) • sl2IntegralFDiv (r + 1) := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Subalgebra.coe_smul, sl2IntegralF_val, sl2IntegralFDiv_val]
        change toGen sl2Datum (f sl2Datum genericV ()) *
          toGen sl2Datum (fDiv sl2Datum genericV () r) = _
        have hsub : qRoot sl2Datum genericV () - (qRoot sl2Datum genericV ())⁻¹ ≠ 0 := by
          simpa [sl2_qRoot] using genericV_sub_inv_ne_zero
        rw [← map_mul, ← fDiv_one sl2Datum genericV hsub,
          fDiv_mul_fDiv sl2Datum genericV (quantumFactorial_qRoot_genericV_ne_zero _ _ _),
          sl2_qRoot, TauCeti.quantumBinomial_eq_div (genericV_qFac_ne_zero (1 + r))
            (Nat.le_add_right 1 r),
          Nat.add_sub_cancel_left, hfac1, one_mul, Nat.add_comm 1 r,
          TauCeti.quantumFactorial_succ, mul_div_cancel_left₀ _ (genericV_qFac_ne_zero r),
          ← algebraMap_laurentQuantumInteger, toGen_algebraMap_smul]
        rfl
      have hf_gen : ∀ g : IntegralLadder m,
          algebraMap LaurentRing GenericField ∘ integralLadderAction m sl2IntegralF g =
            genLadderHom m (f sl2Datum genericV ()) (algebraMap LaurentRing GenericField ∘ g) := by
        intro g; ext j; simp only [Function.comp_apply]
        rw [integralLadderAction_f, show genLadderHom m (f sl2Datum genericV ()) = genF m from
          lift_f sl2Datum genericV _ _ _ _ _ ()]
        simp only [genF, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with h
        · rw [map_mul, algebraMap_laurentQuantumInteger]; rfl
        · rw [map_zero]
      have hq_ne : TauCeti.quantumInteger genericV ((r : ℤ) + 1) ≠ 0 := by
        simpa [sl2_qRoot] using quantumInteger_qRoot_genericV_ne_zero sl2Datum () (by omega)
      have hcomb : TauCeti.quantumInteger genericV ((r : ℤ) + 1) •
          (algebraMap LaurentRing GenericField ∘
            integralLadderAction m (sl2IntegralFDiv (r + 1)) f₀) =
          TauCeti.quantumInteger genericV ((r : ℤ) + 1) •
            genLadderHom m (fDiv sl2Datum genericV () (r + 1))
              (algebraMap LaurentRing GenericField ∘ f₀) := by
        have hL : TauCeti.quantumInteger genericV ((r : ℤ) + 1) •
            (algebraMap LaurentRing GenericField ∘
              integralLadderAction m (sl2IntegralFDiv (r + 1)) f₀) =
            algebraMap LaurentRing GenericField ∘ integralLadderAction m
              (TauCeti.laurentQuantumInteger ((r : ℤ) + 1) • sl2IntegralFDiv (r + 1)) f₀ := by
          ext j
          simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul,
            integralLadderAction_fDiv, Algebra.smul_def]
          by_cases h : r + 1 ≤ (j : ℕ)
          · simp [h, algebraMap_laurentQuantumInteger]
          · simp [h]
        rw [hL, ← hmul, map_mul, mul_apply_eq_comp, hf_gen, ih, ← mul_apply_eq_comp, ← map_mul]
        have hmulF : f sl2Datum genericV () * fDiv sl2Datum genericV () r =
            TauCeti.quantumInteger genericV ((r : ℤ) + 1) • fDiv sl2Datum genericV () (r + 1) := by
          have hsub : qRoot sl2Datum genericV () - (qRoot sl2Datum genericV ())⁻¹ ≠ 0 := by
            simpa [sl2_qRoot] using genericV_sub_inv_ne_zero
          rw [← fDiv_one sl2Datum genericV hsub,
            fDiv_mul_fDiv sl2Datum genericV (quantumFactorial_qRoot_genericV_ne_zero _ _ _),
            sl2_qRoot, TauCeti.quantumBinomial_eq_div (genericV_qFac_ne_zero (1 + r))
              (Nat.le_add_right 1 r),
            Nat.add_sub_cancel_left, hfac1, one_mul, Nat.add_comm 1 r,
            TauCeti.quantumFactorial_succ, mul_div_cancel_left₀ _ (genericV_qFac_ne_zero r)]
        rw [hmulF, map_smul]; rfl
      ext j; exact mul_left_cancel₀ hq_ne (congrFun hcomb j)
  refine lusztigForm_induction sl2Datum
    (p := fun y ↦ ∀ (hy : y ∈ lusztigForm sl2Datum) (f₀ : IntegralLadder m),
      algebraMap LaurentRing GenericField ∘ integralLadderAction m ⟨y, hy⟩ f₀ =
        genLadderHom m ((toGen sl2Datum).symm y) (algebraMap LaurentRing GenericField ∘ f₀))
    (fun ⟨⟩ r _ f₀ ↦ by
      rw [show (⟨(eDiv sl2Datum genericV () r : GenericEnveloping sl2Datum), _⟩ :
          lusztigForm sl2Datum) = sl2IntegralEDiv r from Subtype.ext (by simp; rfl),
        show (toGen sl2Datum).symm (eDiv sl2Datum genericV () r : GenericEnveloping sl2Datum) =
          eDiv sl2Datum genericV () r from (toGen sl2Datum).symm_apply_apply _]
      exact he r f₀)
    (fun ⟨⟩ r _ f₀ ↦ by
      rw [show (⟨(fDiv sl2Datum genericV () r : GenericEnveloping sl2Datum), _⟩ :
          lusztigForm sl2Datum) = sl2IntegralFDiv r from Subtype.ext (by simp; rfl),
        show (toGen sl2Datum).symm (fDiv sl2Datum genericV () r : GenericEnveloping sl2Datum) =
          fDiv sl2Datum genericV () r from (toGen sl2Datum).symm_apply_apply _]
      exact hf r f₀)
    (fun ⟨⟩ _ f₀ ↦ by
      rw [show (⟨(k sl2Datum genericV () : GenericEnveloping sl2Datum), _⟩ :
          lusztigForm sl2Datum) = sl2IntegralK from Subtype.ext (by simp; rfl),
        show (toGen sl2Datum).symm (k sl2Datum genericV () : GenericEnveloping sl2Datum) =
          k sl2Datum genericV () from (toGen sl2Datum).symm_apply_apply _,
        show genLadderHom m (k sl2Datum genericV ()) = genK m from
          lift_k sl2Datum genericV _ _ _ _ _ ()]
      ext j; simp [integralLadderAction_k, genK, algebraMap_T, mul_comm])
    (fun ⟨⟩ _ f₀ ↦ by
      rw [show (⟨(kInv sl2Datum genericV () : GenericEnveloping sl2Datum), _⟩ :
          lusztigForm sl2Datum) = sl2IntegralKInv from Subtype.ext (by simp; rfl),
        show (toGen sl2Datum).symm (kInv sl2Datum genericV () : GenericEnveloping sl2Datum) =
          kInv sl2Datum genericV () from (toGen sl2Datum).symm_apply_apply _,
        show genLadderHom m (kInv sl2Datum genericV ()) = genKInv m from
          lift_kInv sl2Datum genericV _ _ _ _ _ ()]
      ext j; simp [integralLadderAction_kInv, genKInv, algebraMap_T, mul_comm])
    (fun a hy f₀ ↦ by
      rw [show (⟨algebraMap LaurentRing (GenericEnveloping sl2Datum) a, hy⟩ :
          lusztigForm sl2Datum) = algebraMap LaurentRing (lusztigForm sl2Datum) a from rfl,
        AlgHom.commutes,
        show (toGen sl2Datum).symm (algebraMap LaurentRing (GenericEnveloping sl2Datum) a) =
          algebraMap LaurentRing GenericField a • 1 from (toGen sl2Datum).symm_apply_eq.mpr
            (by rw [toGen_algebraMap_smul, map_one, Algebra.algebraMap_eq_smul_one]),
        map_smul, map_one]
      ext j; simp [Algebra.smul_def])
    (fun x y hx hy ihx ihy hxy f₀ ↦ by
      rw [show (⟨x + y, hxy⟩ : lusztigForm sl2Datum) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl,
        map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, ← ihx hx f₀,
        ← ihy hy f₀]
      ext j; simp)
    (fun x y hx hy ihx ihy hxy f₀ ↦ by
      rw [show (⟨x * y, hxy⟩ : lusztigForm sl2Datum) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl,
        map_mul, mul_apply_eq_comp, map_mul, map_mul, mul_apply_eq_comp, ihx hx _, ihy hy f₀])
    u.2 u.2 f₀

private def embLadderTensor (m n : ℕ) :
    (IntegralLadder m ⊗[LaurentRing] IntegralLadder n) →ₗ[LaurentRing]
      RestrictScalars LaurentRing GenericField
        ((Fin (m + 1) → GenericField) ⊗[GenericField] (Fin (n + 1) → GenericField)) :=
  TensorProduct.lift (LinearMap.mk₂ LaurentRing
    (fun f g ↦ (RestrictScalars.ringEquiv LaurentRing GenericField _).symm
      ((algebraMap LaurentRing GenericField ∘ f) ⊗ₜ[GenericField]
        (algebraMap LaurentRing GenericField ∘ g)))
    (fun f1 f2 g ↦ by
      simp only [Function.comp_def, Pi.add_apply, map_add]
      rw [← map_add, ← TensorProduct.add_tmul]; rfl)
    (fun a f g ↦ by
      have hf : algebraMap LaurentRing GenericField ∘ (a • f) =
          algebraMap LaurentRing GenericField a • (algebraMap LaurentRing GenericField ∘ f) :=
        funext fun _ ↦ map_mul _ _ _
      rw [hf, ← TensorProduct.smul_tmul']; rfl)
    (fun f g1 g2 ↦ by
      simp only [Function.comp_def, Pi.add_apply, map_add]
      rw [← map_add, ← TensorProduct.tmul_add]; rfl)
    (fun a f g ↦ by
      have hg : algebraMap LaurentRing GenericField ∘ (a • g) =
          algebraMap LaurentRing GenericField a • (algebraMap LaurentRing GenericField ∘ g) :=
        funext fun _ ↦ map_mul _ _ _
      rw [hg, TensorProduct.tmul_smul]; rfl))

private lemma embLadderTensor_basis (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    RestrictScalars.ringEquiv LaurentRing GenericField _ (embLadderTensor m n
      (integralLadderBasis m i ⊗ₜ[LaurentRing] integralLadderBasis n j)) =
      ((Pi.basisFun GenericField (Fin (m + 1))).tensorProduct
        (Pi.basisFun GenericField (Fin (n + 1)))) (i, j) := by
  simp only [Module.Basis.tensorProduct_apply, embLadderTensor, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply, integralLadderBasis_apply, Pi.basisFun_apply]
  change ((algebraMap LaurentRing GenericField ∘ Pi.single i (1 : LaurentRing)) ⊗ₜ[GenericField]
      (algebraMap LaurentRing GenericField ∘ Pi.single j (1 : LaurentRing))) =
    Pi.single i (1 : GenericField) ⊗ₜ[GenericField] Pi.single j (1 : GenericField)
  congr 1
  · ext t; by_cases ht : t = i <;> simp [ht]
  · ext t; by_cases ht : t = j <;> simp [ht]

private lemma embLadderTensor_injective (m n : ℕ) :
    Function.Injective (embLadderTensor m n) := by
  let b := (integralLadderBasis m).tensorProduct (integralLadderBasis n)
  let bg := (Pi.basisFun GenericField (Fin (m + 1))).tensorProduct
    (Pi.basisFun GenericField (Fin (n + 1)))
  intro x y hxy; rw [← sub_eq_zero]; set z := x - y
  have hz : embLadderTensor m n z = 0 := by rw [map_sub, hxy, sub_self]
  have hrep : (b.repr z).sum (fun p c ↦ algebraMap LaurentRing GenericField c • bg p) = 0 := by
    have h0 := congrArg (RestrictScalars.ringEquiv LaurentRing GenericField _) hz
    conv_lhs at h0 => rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply]
    dsimp only [Finsupp.sum] at h0 ⊢
    rw [map_sum, map_zero] at h0
    have h1 : ∀ p, algebraMap LaurentRing GenericField (b.repr z p) • bg p =
        RestrictScalars.ringEquiv LaurentRing GenericField _
          (embLadderTensor m n (b.repr z p • b p)) := fun p ↦ by
      rw [map_smul]
      change algebraMap LaurentRing GenericField (b.repr z p) • bg p =
        algebraMap LaurentRing GenericField (b.repr z p) •
          RestrictScalars.ringEquiv LaurentRing GenericField _ (embLadderTensor m n (b p))
      rw [show b p = integralLadderBasis m p.1 ⊗ₜ[LaurentRing] integralLadderBasis n p.2 from
          Module.Basis.tensorProduct_apply _ _ _ _,
        embLadderTensor_basis m n p.1 p.2]
    exact (Finset.sum_congr rfl fun p _ ↦ h1 p).trans h0
  have hcoeff := (linearIndependent_iff'.mp bg.linearIndependent) (b.repr z).support
    (fun p ↦ algebraMap LaurentRing GenericField (b.repr z p)) hrep
  have hzero : b.repr z = 0 := Finsupp.ext fun p ↦ by
    by_cases hp : p ∈ (b.repr z).support
    · exact IsFractionRing.injective LaurentRing GenericField (by simpa using hcoeff p hp)
    · exact Finsupp.notMem_support_iff.mp hp
  exact b.repr.injective (by simpa using hzero)

private lemma embLadderTensor_action (m n : ℕ)
    (w : lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum)
    (z : IntegralLadder m ⊗[LaurentRing] IntegralLadder n) :
    RestrictScalars.ringEquiv LaurentRing GenericField _
        (embLadderTensor m n (ladderTensorAction m n w z)) =
      genTensorHom m n (RestrictScalars.ringEquiv LaurentRing GenericField _
        (toGenTensorAlgHom w))
        (RestrictScalars.ringEquiv LaurentRing GenericField _ (embLadderTensor m n z)) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    induction z using TensorProduct.inductionOn with
    | tmul f g =>
      simp only [ladderTensorAction_tmul, toGenTensorAlgHom_tmul]
      change ((algebraMap LaurentRing GenericField ∘ integralLadderAction m u f) ⊗ₜ[GenericField]
          (algebraMap LaurentRing GenericField ∘ integralLadderAction n v g)) =
        genLadderHom m ((toGen sl2Datum).symm u.1) (algebraMap LaurentRing GenericField ∘ f)
          ⊗ₜ[GenericField]
          genLadderHom n ((toGen sl2Datum).symm v.1) (algebraMap LaurentRing GenericField ∘ g)
      rw [integralLadderAction_emb, integralLadderAction_emb]
    | add a b ha hb => simp only [map_add, ha, hb]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

private def genTensorRingHom (m n : ℕ) :
    (lusztigForm sl2Datum ⊗[LaurentRing] lusztigForm sl2Datum) →+* Module.End GenericField
      ((Fin (m + 1) → GenericField) ⊗[GenericField] (Fin (n + 1) → GenericField)) where
  toFun w := genTensorHom m n
    (RestrictScalars.ringEquiv LaurentRing GenericField _ (toGenTensorAlgHom w))
  map_one' := by simp
  map_mul' a b := by simp only [map_mul]
  map_zero' := by simp
  map_add' a b := by simp only [map_add]

private lemma genQuasiR_zero (m n : ℕ) :
    genTensorRingHom m n (quasiRComponent (min m n + 1)) = 0 := by
  apply ((Pi.basisFun GenericField (Fin (m + 1))).tensorProduct
    (Pi.basisFun GenericField (Fin (n + 1)))).ext; intro ⟨i, j⟩
  have h1 := congrArg (fun φ : Module.End LaurentRing _ ↦ RestrictScalars.ringEquiv LaurentRing
    GenericField _ (embLadderTensor m n (φ (integralLadderBasis m i ⊗ₜ[LaurentRing]
      integralLadderBasis n j)))) (ladderTensorAction_quasiR_zero_of_lt (m := m) (n := n)
        (Nat.lt_succ_self (min m n)))
  simp only [embLadderTensor_action, LinearMap.zero_apply, map_zero] at h1
  rw [embLadderTensor_basis] at h1; exact h1

private lemma genQuasiR_e (m n : ℕ) :
    let Q := ∑ r ∈ Finset.range (min m n + 1), genTensorRingHom m n (quasiRComponent r)
    genTensorRingHom m n (sl2IntegralE ⊗ₜ[LaurentRing] 1) * Q -
        Q * genTensorRingHom m n (sl2IntegralE ⊗ₜ[LaurentRing] 1) =
      Q * genTensorRingHom m n (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralE) -
        genTensorRingHom m n (sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralE) * Q := by
  intro Q
  set K := min m n
  have hL : genTensorRingHom m n (sl2IntegralE ⊗ₜ[LaurentRing] 1) * Q -
      Q * genTensorRingHom m n (sl2IntegralE ⊗ₜ[LaurentRing] 1) =
      ∑ r ∈ Finset.range K, (genTensorRingHom m n (quasiRComponent r) *
        genTensorRingHom m n (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralE) -
        genTensorRingHom m n (sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralE) *
          genTensorRingHom m n (quasiRComponent r)) := by
    dsimp only [Q]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
    have hz0 : genTensorRingHom m n (sl2IntegralE ⊗ₜ[LaurentRing] 1) *
          genTensorRingHom m n (quasiRComponent 0) -
        genTensorRingHom m n (quasiRComponent 0) *
          genTensorRingHom m n (sl2IntegralE ⊗ₜ[LaurentRing] 1) = 0 := by
      rw [quasiRComponent_zero, map_one, mul_one, one_mul, sub_self]
    rw [hz0, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← map_mul, ← map_mul, ← map_sub, quasiRComponent_intertwine_e r, map_sub, map_mul, map_mul]
  have hR : Q * genTensorRingHom m n (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralE) -
      genTensorRingHom m n (sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralE) * Q =
      ∑ r ∈ Finset.range K, (genTensorRingHom m n (quasiRComponent r) *
        genTensorRingHom m n (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralE) -
        genTensorRingHom m n (sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralE) *
          genTensorRingHom m n (quasiRComponent r)) := by
    dsimp only [Q]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
    have hzK : genTensorRingHom m n (quasiRComponent K) *
          genTensorRingHom m n (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralE) -
        genTensorRingHom m n (sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralE) *
          genTensorRingHom m n (quasiRComponent K) = 0 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← quasiRComponent_intertwine_e K, map_sub, map_mul,
        map_mul, genQuasiR_zero m n, mul_zero, zero_mul, sub_self]
    rw [hzK, add_zero]
  rw [hL, hR]

private lemma genQuasiR_f (m n : ℕ) :
    let Q := ∑ r ∈ Finset.range (min m n + 1), genTensorRingHom m n (quasiRComponent r)
    genTensorRingHom m n (1 ⊗ₜ[LaurentRing] sl2IntegralF) * Q -
        Q * genTensorRingHom m n (1 ⊗ₜ[LaurentRing] sl2IntegralF) =
      Q * genTensorRingHom m n (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralKInv) -
        genTensorRingHom m n (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralK) * Q := by
  intro Q
  set K := min m n
  have hL : genTensorRingHom m n (1 ⊗ₜ[LaurentRing] sl2IntegralF) * Q -
      Q * genTensorRingHom m n (1 ⊗ₜ[LaurentRing] sl2IntegralF) =
      ∑ r ∈ Finset.range K, (genTensorRingHom m n (quasiRComponent r) *
        genTensorRingHom m n (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralKInv) -
        genTensorRingHom m n (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralK) *
          genTensorRingHom m n (quasiRComponent r)) := by
    dsimp only [Q]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
    have hz0 : genTensorRingHom m n (1 ⊗ₜ[LaurentRing] sl2IntegralF) *
          genTensorRingHom m n (quasiRComponent 0) -
        genTensorRingHom m n (quasiRComponent 0) *
          genTensorRingHom m n (1 ⊗ₜ[LaurentRing] sl2IntegralF) = 0 := by
      rw [quasiRComponent_zero, map_one, mul_one, one_mul, sub_self]
    rw [hz0, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← map_mul, ← map_mul, ← map_sub, quasiRComponent_intertwine_f r, map_sub, map_mul, map_mul]
  have hR : Q * genTensorRingHom m n (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralKInv) -
      genTensorRingHom m n (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralK) * Q =
      ∑ r ∈ Finset.range K, (genTensorRingHom m n (quasiRComponent r) *
        genTensorRingHom m n (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralKInv) -
        genTensorRingHom m n (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralK) *
          genTensorRingHom m n (quasiRComponent r)) := by
    dsimp only [Q]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
    have hzK : genTensorRingHom m n (quasiRComponent K) *
          genTensorRingHom m n (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralKInv) -
        genTensorRingHom m n (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralK) *
          genTensorRingHom m n (quasiRComponent K) = 0 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← quasiRComponent_intertwine_f K, map_sub, map_mul,
        map_mul, genQuasiR_zero m n, mul_zero, zero_mul, sub_self]
    rw [hzK, add_zero]
  rw [hL, hR]

private lemma genQuasiR_comp_inv (m n : ℕ) :
    (∑ r ∈ Finset.range (min m n + 1), genTensorRingHom m n (quasiRComponent r)) ∘ₗ
      (∑ r ∈ Finset.range (min m n + 1), genTensorRingHom m n (quasiRInvComponent r)) =
      LinearMap.id := by
  apply ((Pi.basisFun GenericField (Fin (m + 1))).tensorProduct
    (Pi.basisFun GenericField (Fin (n + 1)))).ext; intro ⟨i, j⟩
  have hb := congrArg (fun z ↦ RestrictScalars.ringEquiv LaurentRing GenericField _
      (embLadderTensor m n z))
    (LinearMap.congr_fun (ladderQuasiR_comp_inv m n)
      (integralLadderBasis m i ⊗ₜ[LaurentRing] integralLadderBasis n j))
  simp only [LinearMap.comp_apply, ladderQuasiR, ladderQuasiRInv, LinearMap.sum_apply, map_sum,
    embLadderTensor_action, embLadderTensor_basis, LinearMap.id_apply] at hb
  simp only [genTensorRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.id_apply]
  exact hb

private lemma genQuasiRInv_comp (m n : ℕ) :
    (∑ r ∈ Finset.range (min m n + 1), genTensorRingHom m n (quasiRInvComponent r)) ∘ₗ
      (∑ r ∈ Finset.range (min m n + 1), genTensorRingHom m n (quasiRComponent r)) =
      LinearMap.id := by
  apply ((Pi.basisFun GenericField (Fin (m + 1))).tensorProduct
    (Pi.basisFun GenericField (Fin (n + 1)))).ext; intro ⟨i, j⟩
  have hb := congrArg (fun z ↦ RestrictScalars.ringEquiv LaurentRing GenericField _
      (embLadderTensor m n z))
    (LinearMap.congr_fun (ladderQuasiRInv_comp m n)
      (integralLadderBasis m i ⊗ₜ[LaurentRing] integralLadderBasis n j))
  simp only [LinearMap.comp_apply, ladderQuasiR, ladderQuasiRInv, LinearMap.sum_apply, map_sum,
    embLadderTensor_action, embLadderTensor_basis, LinearMap.id_apply] at hb
  simp only [genTensorRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.id_apply]
  exact hb

private lemma genQuasiR_intertwine (m n : ℕ) (x : QuantizedEnveloping sl2Datum genericV) :
    genTensorHom m n (barComul sl2Datum genericV x) ∘ₗ
        (∑ r ∈ Finset.range (min m n + 1), genTensorRingHom m n (quasiRComponent r)) =
      (∑ r ∈ Finset.range (min m n + 1), genTensorRingHom m n (quasiRComponent r)) ∘ₗ
        genTensorHom m n (comul sl2Datum genericV x) := by
  let Q : Module.End GenericField
      ((Fin (m + 1) → GenericField) ⊗[GenericField] (Fin (n + 1) → GenericField)) :=
    ∑ r ∈ Finset.range (min m n + 1), genTensorRingHom m n (quasiRComponent r)
  let QInv : Module.End GenericField
      ((Fin (m + 1) → GenericField) ⊗[GenericField] (Fin (n + 1) → GenericField)) :=
    ∑ r ∈ Finset.range (min m n + 1), genTensorRingHom m n (quasiRInvComponent r)
  have hQ_comp : Q ∘ₗ QInv = LinearMap.id := genQuasiR_comp_inv m n
  have hQInv_comp : QInv ∘ₗ Q = LinearMap.id := genQuasiRInv_comp m n
  let lhs : QuantizedEnveloping sl2Datum genericV →ₐ[GenericField] Module.End GenericField
      ((Fin (m + 1) → GenericField) ⊗[GenericField] (Fin (n + 1) → GenericField)) :=
    { toFun := fun z ↦ QInv ∘ₗ genTensorHom m n (barComul sl2Datum genericV z) ∘ₗ Q
      map_one' := by
        rw [map_one, map_one]
        change QInv ∘ₗ (LinearMap.id ∘ₗ Q) = LinearMap.id
        rw [LinearMap.id_comp]; exact hQInv_comp
      map_mul' := fun a b ↦ by
        rw [map_mul, map_mul]; apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply, mul_apply_eq_comp]
        rw [← LinearMap.comp_apply Q QInv, hQ_comp, LinearMap.id_apply]
      map_zero' := by simp
      map_add' := fun a b ↦ by
        rw [map_add, map_add, LinearMap.add_comp, LinearMap.comp_add]
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul, map_one]
        change QInv ∘ₗ ((c • LinearMap.id) ∘ₗ Q) = c • LinearMap.id
        rw [LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul, hQInv_comp] }
  let rhs : QuantizedEnveloping sl2Datum genericV →ₐ[GenericField] Module.End GenericField
      ((Fin (m + 1) → GenericField) ⊗[GenericField] (Fin (n + 1) → GenericField)) :=
    (genTensorHom m n).comp (comul sl2Datum genericV)
  have h : lhs = rhs := hom_ext_of_k sl2Datum genericV
    (fun ⟨⟩ ↦ by
      have he1 : genTensorHom m n (barComul sl2Datum genericV (e sl2Datum genericV ())) * Q =
          Q * genTensorHom m n (comul sl2Datum genericV (e sl2Datum genericV ())) := by
        rw [barComul_e, comul_apply, comul_e, map_add, map_add, add_mul, mul_add]
        have he_lhs : genTensorHom m n (e sl2Datum genericV () ⊗ₜ[GenericField] 1) =
            genTensorRingHom m n (sl2IntegralE ⊗ₜ[LaurentRing] 1) := by
          dsimp only [genTensorRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [toGenTensorAlgHom_tmul, OneMemClass.coe_one, map_one, sl2IntegralE_val]; rfl
        have hke_lhs : genTensorHom m n (kInv sl2Datum genericV () ⊗ₜ[GenericField]
              e sl2Datum genericV ()) =
            genTensorRingHom m n (sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralE) := by
          dsimp only [genTensorRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [toGenTensorAlgHom_tmul, sl2IntegralKInv_val, sl2IntegralE_val]; rfl
        have hke_rhs : genTensorHom m n (k sl2Datum genericV () ⊗ₜ[GenericField]
              e sl2Datum genericV ()) =
            genTensorRingHom m n (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralE) := by
          dsimp only [genTensorRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [toGenTensorAlgHom_tmul, sl2IntegralK_val, sl2IntegralE_val]; rfl
        rw [he_lhs, hke_lhs, hke_rhs]
        have h_e := genQuasiR_e m n
        calc _ = (genTensorRingHom m n (sl2IntegralE ⊗ₜ[LaurentRing] 1) * Q -
              Q * genTensorRingHom m n (sl2IntegralE ⊗ₜ[LaurentRing] 1)) +
              (Q * genTensorRingHom m n (sl2IntegralE ⊗ₜ[LaurentRing] 1) +
              genTensorRingHom m n (sl2IntegralKInv ⊗ₜ[LaurentRing] sl2IntegralE) * Q) := by abel
          _ = Q * genTensorRingHom m n (sl2IntegralE ⊗ₜ[LaurentRing] 1) +
              Q * genTensorRingHom m n (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralE) := by
            rw [h_e]; abel
      change QInv ∘ₗ (genTensorHom m n (barComul sl2Datum genericV (e sl2Datum genericV ())) * Q) =
        genTensorHom m n (comul sl2Datum genericV (e sl2Datum genericV ()))
      rw [he1]; change (QInv ∘ₗ Q) ∘ₗ _ = _; rw [hQInv_comp, LinearMap.id_comp])
    (fun ⟨⟩ ↦ by
      have hf1 : genTensorHom m n (barComul sl2Datum genericV (f sl2Datum genericV ())) * Q =
          Q * genTensorHom m n (comul sl2Datum genericV (f sl2Datum genericV ())) := by
        rw [barComul_f, comul_apply, comul_f, map_add, map_add, add_mul, mul_add]
        have hf_rhs : genTensorHom m n (1 ⊗ₜ[GenericField] f sl2Datum genericV ()) =
            genTensorRingHom m n (1 ⊗ₜ[LaurentRing] sl2IntegralF) := by
          dsimp only [genTensorRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [toGenTensorAlgHom_tmul, OneMemClass.coe_one, map_one, sl2IntegralF_val]; rfl
        have hfk_lhs : genTensorHom m n (f sl2Datum genericV () ⊗ₜ[GenericField]
              k sl2Datum genericV ()) =
            genTensorRingHom m n (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralK) := by
          dsimp only [genTensorRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [toGenTensorAlgHom_tmul, sl2IntegralF_val, sl2IntegralK_val]; rfl
        have hfk_rhs : genTensorHom m n (f sl2Datum genericV () ⊗ₜ[GenericField]
              kInv sl2Datum genericV ()) =
            genTensorRingHom m n (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralKInv) := by
          dsimp only [genTensorRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [toGenTensorAlgHom_tmul, sl2IntegralF_val, sl2IntegralKInv_val]; rfl
        rw [hf_rhs, hfk_lhs, hfk_rhs]
        have h_f := genQuasiR_f m n
        calc _ = (genTensorRingHom m n (1 ⊗ₜ[LaurentRing] sl2IntegralF) * Q -
              Q * genTensorRingHom m n (1 ⊗ₜ[LaurentRing] sl2IntegralF)) +
              (Q * genTensorRingHom m n (1 ⊗ₜ[LaurentRing] sl2IntegralF) +
              genTensorRingHom m n (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralK) * Q) := by abel
          _ = Q * genTensorRingHom m n (sl2IntegralF ⊗ₜ[LaurentRing] sl2IntegralKInv) +
              Q * genTensorRingHom m n (1 ⊗ₜ[LaurentRing] sl2IntegralF) := by
            rw [h_f]; abel
      change QInv ∘ₗ (genTensorHom m n (barComul sl2Datum genericV (f sl2Datum genericV ())) * Q) =
        genTensorHom m n (comul sl2Datum genericV (f sl2Datum genericV ()))
      rw [hf1]; change (QInv ∘ₗ Q) ∘ₗ _ = _; rw [hQInv_comp, LinearMap.id_comp])
    (fun ⟨⟩ ↦ by
      have h_k : genTensorRingHom m n (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralK) * Q =
          Q * genTensorRingHom m n (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralK) := by
        dsimp only [Q]; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← map_mul, ← map_mul, quasiRComponent_intertwine_k r]
      have hk1 : genTensorHom m n (barComul sl2Datum genericV (k sl2Datum genericV ())) * Q =
          Q * genTensorHom m n (comul sl2Datum genericV (k sl2Datum genericV ())) := by
        rw [barComul_k, comul_apply, comul_k]
        have hk_lhs : genTensorHom m n (k sl2Datum genericV () ⊗ₜ[GenericField]
              k sl2Datum genericV ()) =
            genTensorRingHom m n (sl2IntegralK ⊗ₜ[LaurentRing] sl2IntegralK) := by
          dsimp only [genTensorRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [toGenTensorAlgHom_tmul, sl2IntegralK_val]; rfl
        rw [hk_lhs, h_k]
      change QInv ∘ₗ (genTensorHom m n (barComul sl2Datum genericV (k sl2Datum genericV ())) * Q) =
        genTensorHom m n (comul sl2Datum genericV (k sl2Datum genericV ()))
      rw [hk1]; change (QInv ∘ₗ Q) ∘ₗ _ = _; rw [hQInv_comp, LinearMap.id_comp])
  have hx := congrArg (Q ∘ₗ ·) (AlgHom.congr_fun h x)
  simpa only [lhs, rhs, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    ← LinearMap.comp_assoc, hQ_comp, LinearMap.id_comp, AlgHom.comp_apply] using hx

/-- Coproduct intertwining theorem:
$\overline{\Delta}_{\mathcal{A}}(u) \circ \Theta_{m, n} = \Theta_{m, n} \circ
\Delta_{\mathcal{A}}(u)$ on $L_{\mathcal{A}}(m) \otimes_{\mathcal{A}} L_{\mathcal{A}}(n)$. -/
theorem ladderQuasiR_intertwine (m n : ℕ) (u : lusztigForm sl2Datum) :
    ladderTensorAction m n (sl2IntegralBarComul u) ∘ₗ ladderQuasiR m n =
      ladderQuasiR m n ∘ₗ ladderTensorAction m n (sl2IntegralComul u) := by
  apply LinearMap.ext; intro z; apply embLadderTensor_injective m n
  apply (RestrictScalars.ringEquiv LaurentRing GenericField _).injective
  have hQ : ∀ v : IntegralLadder m ⊗[LaurentRing] IntegralLadder n,
      RestrictScalars.ringEquiv LaurentRing GenericField _
          (embLadderTensor m n (ladderQuasiR m n v)) =
        (∑ r ∈ Finset.range (min m n + 1), genTensorRingHom m n (quasiRComponent r))
          (RestrictScalars.ringEquiv LaurentRing GenericField _ (embLadderTensor m n v)) := by
    intro v
    simp only [ladderQuasiR, LinearMap.sum_apply, map_sum, embLadderTensor_action,
      genTensorRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  simp only [LinearMap.comp_apply, embLadderTensor_action, hQ]
  rw [sl2IntegralBarComul_spec u, sl2IntegralComul_spec u]
  exact LinearMap.congr_fun (genQuasiR_intertwine m n ((toGen sl2Datum).symm u.1))
    (RestrictScalars.ringEquiv LaurentRing GenericField _ (embLadderTensor m n z))

/-- Non-triviality at $m = n = 1$: $\Theta_{1, 1} \neq \mathrm{id}$. -/
theorem ladderQuasiR_one_one_ne_id : ladderQuasiR 1 1 ≠ LinearMap.id := by
  intro hid
  have hv := congrArg (fun φ : Module.End LaurentRing (IntegralLadder 1 ⊗[LaurentRing]
      IntegralLadder 1) ↦ φ (integralLadderBasis 1 0 ⊗ₜ[LaurentRing] integralLadderBasis 1 1))
    hid
  rw [ladderQuasiR, show min 1 1 = 1 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
    LinearMap.add_apply, LinearMap.id_apply] at hv
  have h0 : ladderTensorAction 1 1 (quasiRComponent 0)
      (integralLadderBasis 1 0 ⊗ₜ[LaurentRing] integralLadderBasis 1 1) =
      integralLadderBasis 1 0 ⊗ₜ[LaurentRing] integralLadderBasis 1 1 := by
    rw [quasiRComponent_def, quasiRIntegralCoeff_zero, one_smul, ladderTensorAction_tmul]
    congr 1
    · ext i; rw [integralLadderAction_fDiv]; split_ifs with h
      · simp
      · omega
    · ext i; rw [integralLadderAction_eDiv]; split_ifs with h
      · simp
      · omega
  have h1 : ladderTensorAction 1 1 (quasiRComponent 1)
      (integralLadderBasis 1 0 ⊗ₜ[LaurentRing] integralLadderBasis 1 1) =
      (lT 1 - lT (-1)) • (integralLadderBasis 1 1 ⊗ₜ[LaurentRing] integralLadderBasis 1 0) := by
    rw [quasiRComponent_def, show quasiRIntegralCoeff 1 = lT 1 - lT (-1) by
        rw [quasiRIntegralCoeff_succ 0, quasiRIntegralCoeff_zero, mul_one]; simp [lT],
      map_smul, LinearMap.smul_apply, ladderTensorAction_tmul]
    congr 1; congr 1
    · ext i; rw [integralLadderAction_fDiv]; fin_cases i <;> simp
    · ext i; rw [integralLadderAction_eDiv]; fin_cases i <;> simp
  rw [h0, h1] at hv
  have hv' := add_eq_left.mp hv
  let ev : (IntegralLadder 1 ⊗[LaurentRing] IntegralLadder 1) →ₗ[LaurentRing] LaurentRing :=
    TensorProduct.lift (LinearMap.mk₂ LaurentRing (fun f g ↦ f 1 * g 0)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring))
  have hev := congrArg ev hv'
  simp only [ev, map_smul, map_zero, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    integralLadderBasis_apply, Pi.single_eq_same, mul_one, smul_eq_mul] at hev
  have hc := congrArg (fun p : LaurentRing ↦ p.coeff 1) hev
  simp [lT] at hc

-- Non-vacuity and non-degeneracy witnesses
example : ladderQuasiR 1 1 ∘ₗ ladderQuasiRInv 1 1 = LinearMap.id := ladderQuasiR_comp_inv 1 1

example : ladderQuasiREquiv 0 0 (integralLadderBasis 0 0 ⊗ₜ[LaurentRing] integralLadderBasis 0 0) =
    integralLadderBasis 0 0 ⊗ₜ[LaurentRing] integralLadderBasis 0 0 := by
  rw [ladderQuasiREquiv_apply, ladderQuasiR_def]; simp

end TruncatedQuasiR

end PaperLib.DrinfeldJimbo.Lusztig
