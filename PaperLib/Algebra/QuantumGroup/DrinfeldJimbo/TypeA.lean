/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.DrinfeldJimbo
public import PaperLib.Algebra.QuantumGroup.UqGl.Basic
public import Mathlib.RingTheory.Bialgebra.Hom

/-!
# Type-$A_{n-1}$ Drinfeld--Jimbo Quantized Enveloping Algebra $U_q(\mathfrak{sl}_n)$

Specializes `PaperLib.DrinfeldJimbo.QuantizedEnveloping D q` to the type-$A_{n-1}$ Cartan datum
`PaperLib.DrinfeldJimbo.TypeA.typeADatum n` indexed by `Fin (n - 1)` unconditionally for any
field `F` and parameter `q : F`. We derive the explicit degree-1 and degree-2 quantum Serre
polynomials, specialize the defining Drinfeld--Jimbo, commuting, and cubic Serre relations,
prove the type-$A_{n-1}$ universal property, construct canonical Hopf-algebra morphisms into
`QuantumGroup.UqGl F q n` and from root `QuantumGroup.UqSl2 F q` subalgebras, and deduce
nontriviality and non-commutativity when `q - q⁻¹ ≠ 0`.

## Main definitions

* `PaperLib.DrinfeldJimbo.TypeA.cartanEntry`, `PaperLib.DrinfeldJimbo.TypeA.typeADatum`:
  type-$A_{n-1}$ Cartan matrix and `TauCeti.SymmetrizableDatum (Fin (n - 1))`.
* `PaperLib.DrinfeldJimbo.TypeA.UqSl`: specialization of `QuantizedEnveloping` to `typeADatum n`.
* `PaperLib.DrinfeldJimbo.TypeA.liftTypeA`: universal property from type-$A_{n-1}$ commutation and
  cubic Serre relations.
* `PaperLib.DrinfeldJimbo.TypeA.toUqGl`, `PaperLib.DrinfeldJimbo.TypeA.toUqGlBialgHom`,
  `PaperLib.DrinfeldJimbo.TypeA.toUqGlOpp`: canonical embeddings into `QuantumGroup.UqGl F q n`.
* `PaperLib.DrinfeldJimbo.TypeA.ofUqSl2`: canonical root `QuantumGroup.UqSl2 F q` embeddings.

## Main results

* `PaperLib.DrinfeldJimbo.TypeA.quantumSerreTerm_one_eq`,
  `PaperLib.DrinfeldJimbo.TypeA.quantumSerreTerm_two_eq`: explicit degree-1 and degree-2 quantum
  Serre polynomials unconditionally for all `q : F`.
* `PaperLib.DrinfeldJimbo.TypeA.commute_e`, `PaperLib.DrinfeldJimbo.TypeA.commute_f`,
  `PaperLib.DrinfeldJimbo.TypeA.e_serre`, `PaperLib.DrinfeldJimbo.TypeA.f_serre`:
  commuting and cubic Serre relations in `UqSl F q n`.
* `PaperLib.DrinfeldJimbo.TypeA.comul_toUqGl`, `PaperLib.DrinfeldJimbo.TypeA.counit_toUqGl`,
  `PaperLib.DrinfeldJimbo.TypeA.antipode_toUqGl`, `PaperLib.DrinfeldJimbo.TypeA.comul_ofUqSl2`,
  `PaperLib.DrinfeldJimbo.TypeA.counit_ofUqSl2`, `PaperLib.DrinfeldJimbo.TypeA.antipode_ofUqSl2`,
  `PaperLib.DrinfeldJimbo.TypeA.toUqGl_comp_ofUqSl2`: Hopf compatibility of canonical morphisms.
* `PaperLib.DrinfeldJimbo.TypeA.e_ne_zero`, `PaperLib.DrinfeldJimbo.TypeA.f_ne_zero`,
  `PaperLib.DrinfeldJimbo.TypeA.k_ne_kInv`, `PaperLib.DrinfeldJimbo.TypeA.not_commute_e_f`,
  `PaperLib.DrinfeldJimbo.TypeA.not_commute_e_adj`: nontriviality and non-commutativity when
  `q - q⁻¹ ≠ 0`.

## References

* V. G. Drinfeld, *Quantum groups*, J. Soviet Math. 41 (1988), 898–915.
* M. Jimbo, *A q-difference analogue of U(g) and the Yang–Baxter equation*, Lett. Math. Phys. 10
  (1985), 63–69.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1995.
* G. Lusztig, *Introduction to Quantum Groups*, Modern Birkhäuser Classics, Birkhäuser, 2010.
* V. Chari and A. Pressley, *A Guide to Quantum Groups*, Cambridge University Press, 1994.
-/

public noncomputable section

open scoped TensorProduct

namespace PaperLib.DrinfeldJimbo.TypeA

open PaperLib DrinfeldJimbo QuantumGroup

universe u v

/-! ### 1. Type-A Cartan datum and algebra specialization -/

section CartanDatum

/-- Type-$A_{n-1}$ Cartan matrix entry `a_{ij}` on `Fin (n - 1)`. -/
def cartanEntry {n : ℕ} (i j : Fin (n - 1)) : ℤ :=
  if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0

/-- Diagonal entries of the type-$A_{n-1}$ Cartan matrix equal `2`. -/
@[simp]
theorem cartanEntry_self {n : ℕ} (i : Fin (n - 1)) : cartanEntry i i = 2 := by
  simp [cartanEntry]

/-- Adjacent off-diagonal entries of the type-$A_{n-1}$ Cartan matrix equal `-1`. -/
@[simp]
theorem cartanEntry_of_adj {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) : cartanEntry i j = -1 := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  simp [cartanEntry, hij, h]

/-- Non-adjacent off-diagonal entries of the type-$A_{n-1}$ Cartan matrix equal `0`. -/
@[simp]
theorem cartanEntry_of_dist {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : cartanEntry i j = 0 := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  have hadj : ¬((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) := by omega
  simp [cartanEntry, hij, hadj]

/-- Symmetry of the type-$A_{n-1}$ Cartan matrix: `cartanEntry i j = cartanEntry j i`. -/
theorem cartanEntry_symm {n : ℕ} (i j : Fin (n - 1)) : cartanEntry i j = cartanEntry j i := by
  simp only [cartanEntry, eq_comm (a := i) (b := j), or_comm]

/-- The symmetrizable Cartan datum of type $A_{n-1}$ indexed by `Fin (n - 1)`. -/
def typeADatum (n : ℕ) : TauCeti.SymmetrizableDatum (Fin (n - 1)) where
  cartan := cartanEntry
  diag := cartanEntry_self
  offDiag_nonpos := fun i j hij ↦ by simp only [cartanEntry, hij, ↓reduceIte]; split_ifs <;> omega
  zero_comm := fun i j ↦ by rw [cartanEntry_symm i j]
  symmetrizer := fun _ ↦ 1
  symmetrizer_pos := fun _ ↦ Nat.one_pos
  symmetrizes := fun i j ↦ by simp only [Nat.cast_one, one_mul, cartanEntry_symm i j]

/-- Underlying Cartan entry of `typeADatum n`. -/
@[simp]
theorem typeADatum_cartan (n : ℕ) (i j : Fin (n - 1)) :
    (typeADatum n).cartan i j = cartanEntry i j := (rfl)

/-- Symmetrizer of `typeADatum n` is identically `1`. -/
@[simp]
theorem typeADatum_symmetrizer (n : ℕ) (i : Fin (n - 1)) :
    (typeADatum n).symmetrizer i = 1 := (rfl)

/-- Type-$A_{n-1}$ Drinfeld--Jimbo quantized enveloping algebra $U_q(\mathfrak{sl}_n)$ over `F`,
specialized from `PaperLib.DrinfeldJimbo.QuantizedEnveloping`. -/
abbrev UqSl (F : Type u) [Field F] (q : F) (n : ℕ) : Type u :=
  QuantizedEnveloping (typeADatum n) q

end CartanDatum

/-! ### 2. Type-A Serre specializations and generator relations -/

section Relations

variable {F : Type u} [Field F]

/-- Every root-scaled parameter of `typeADatum n` equals `q`. -/
@[simp]
theorem qRoot_typeADatum (q : F) (n : ℕ) (i : Fin (n - 1)) :
    qRoot (typeADatum n) q i = q := by
  rw [qRoot_def, typeADatum_symmetrizer, pow_one]

/-- The symmetrized Cartan matrix of `typeADatum n` coincides with `cartanEntry`. -/
theorem symmetrizedMatrix_typeADatum (n : ℕ) (i j : Fin (n - 1)) :
    (typeADatum n).symmetrizedMatrix i j = cartanEntry i j := by
  simp

/-- The Serre exponent of `typeADatum n` for adjacent indices `|i - j| = 1` equals `2`. -/
@[simp]
theorem serreExponent_typeADatum_of_adj {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    serreExponent (typeADatum n) i j = 2 := by
  rw [serreExponent_def, typeADatum_cartan, cartanEntry_of_adj h]
  decide

/-- The Serre exponent of `typeADatum n` for non-adjacent indices `|i - j| ≥ 2` equals `1`. -/
@[simp]
theorem serreExponent_typeADatum_of_dist {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    serreExponent (typeADatum n) i j = 1 := by
  rw [serreExponent_def, typeADatum_cartan, cartanEntry_of_dist h]
  decide

/-- Degree-1 quantum Serre polynomial equals the commutator `x * y - y * x` for all `q : F`. -/
theorem quantumSerreTerm_one_eq {A : Type v} [Ring A] [Algebra F A] (q : F) (x y : A) :
    quantumSerreTerm q 1 x y = x * y - y * x := by
  rw [quantumSerreTerm_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, pow_one, pow_zero, TauCeti.quantumBinomial_zero_right, mul_one,
    one_mul, one_smul, Nat.sub_self, TauCeti.quantumBinomial_self, neg_smul]
  rw [sub_eq_add_neg]

/-- Degree-2 quantum Serre polynomial equals the cubic Serre expression unconditionally for all
`q : F`, including `q = 0`. -/
theorem quantumSerreTerm_two_eq {A : Type v} [Ring A] [Algebra F A] (q : F) (x y : A) :
    quantumSerreTerm q 2 x y = x * x * y - (q + q⁻¹) • (x * y * x) + y * (x * x) := by
  have hbin : TauCeti.quantumBinomial q 2 1 = q + q⁻¹ := by
    simp [TauCeti.quantumBinomial_succ_succ]
  rw [quantumSerreTerm_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, pow_zero, TauCeti.quantumBinomial_zero_right, mul_one, one_mul,
    one_smul, pow_one, Nat.reduceSub, hbin, Nat.sub_self, TauCeti.quantumBinomial_self, pow_two,
    neg_mul, neg_smul]
  abel

variable (q : F) {n : ℕ}

/-- Weight relation `K_i E_i = q^2 E_i K_i` in `UqSl F q n`. -/
theorem k_mul_e_self (i : Fin (n - 1)) :
    k (typeADatum n) q i * e (typeADatum n) q i =
      q ^ 2 • (e (typeADatum n) q i * k (typeADatum n) q i) := by
  simpa only [symmetrizedMatrix_typeADatum, cartanEntry_self, zpow_two, ← sq] using
    k_mul_e (typeADatum n) q i i

/-- Weight relation `K_i E_j = q⁻¹ E_j K_i` for adjacent indices `|i - j| = 1`. -/
theorem k_mul_e_of_adj {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    k (typeADatum n) q i * e (typeADatum n) q j =
      q⁻¹ • (e (typeADatum n) q j * k (typeADatum n) q i) := by
  simpa only [symmetrizedMatrix_typeADatum, cartanEntry_of_adj h, zpow_neg_one] using
    k_mul_e (typeADatum n) q i j

/-- Weight relation `K_i E_j = E_j K_i` for non-adjacent indices `|i - j| ≥ 2`. -/
theorem k_mul_e_of_dist {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    k (typeADatum n) q i * e (typeADatum n) q j =
      e (typeADatum n) q j * k (typeADatum n) q i := by
  simpa only [symmetrizedMatrix_typeADatum, cartanEntry_of_dist h, zpow_zero, one_smul] using
    k_mul_e (typeADatum n) q i j

/-- Weight relation `K_i F_i = q⁻¹ ^ 2 F_i K_i` in `UqSl F q n`. -/
theorem k_mul_f_self (i : Fin (n - 1)) :
    k (typeADatum n) q i * f (typeADatum n) q i =
      q⁻¹ ^ 2 • (f (typeADatum n) q i * k (typeADatum n) q i) := by
  simpa only [symmetrizedMatrix_typeADatum, cartanEntry_self,
    show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, ← inv_pow] using
    k_mul_f (typeADatum n) q i i

/-- Weight relation `K_i F_j = q F_j K_i` for adjacent indices `|i - j| = 1`. -/
theorem k_mul_f_of_adj {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    k (typeADatum n) q i * f (typeADatum n) q j =
      q • (f (typeADatum n) q j * k (typeADatum n) q i) := by
  simpa only [symmetrizedMatrix_typeADatum, cartanEntry_of_adj h, neg_neg, zpow_one] using
    k_mul_f (typeADatum n) q i j

/-- Weight relation `K_i F_j = F_j K_i` for non-adjacent indices `|i - j| ≥ 2`. -/
theorem k_mul_f_of_dist {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    k (typeADatum n) q i * f (typeADatum n) q j =
      f (typeADatum n) q j * k (typeADatum n) q i := by
  simpa only [symmetrizedMatrix_typeADatum, cartanEntry_of_dist h, neg_zero, zpow_zero,
    one_smul] using k_mul_f (typeADatum n) q i j

/-- Inverse Cartan relation `E_i K_i⁻¹ = q^2 K_i⁻¹ E_i` in `UqSl F q n`. -/
theorem e_mul_kInv_self (i : Fin (n - 1)) :
    e (typeADatum n) q i * kInv (typeADatum n) q i =
      q ^ 2 • (kInv (typeADatum n) q i * e (typeADatum n) q i) := by
  simpa only [symmetrizedMatrix_typeADatum, cartanEntry_self, zpow_two, ← sq] using
    e_mul_kInv (typeADatum n) q i i

/-- Inverse Cartan relation `E_j K_i⁻¹ = q⁻¹ K_i⁻¹ E_j` for adjacent indices `|i - j| = 1`. -/
theorem e_mul_kInv_of_adj {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    e (typeADatum n) q j * kInv (typeADatum n) q i =
      q⁻¹ • (kInv (typeADatum n) q i * e (typeADatum n) q j) := by
  simpa only [symmetrizedMatrix_typeADatum, cartanEntry_of_adj h, zpow_neg_one] using
    e_mul_kInv (typeADatum n) q i j

/-- Inverse Cartan relation `F_i K_i⁻¹ = q⁻¹ ^ 2 K_i⁻¹ F_i` in `UqSl F q n`. -/
theorem f_mul_kInv_self (i : Fin (n - 1)) :
    f (typeADatum n) q i * kInv (typeADatum n) q i =
      q⁻¹ ^ 2 • (kInv (typeADatum n) q i * f (typeADatum n) q i) := by
  simpa only [symmetrizedMatrix_typeADatum, cartanEntry_self,
    show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, ← inv_pow] using
    f_mul_kInv (typeADatum n) q i i

/-- Unconditional inverse Cartan relation `K_i⁻¹ E_i = q⁻¹ ^ 2 E_i K_i⁻¹` in `UqSl F q n`. -/
theorem kInv_mul_e_self (i : Fin (n - 1)) :
    kInv (typeADatum n) q i * e (typeADatum n) q i =
      q⁻¹ ^ 2 • (e (typeADatum n) q i * kInv (typeADatum n) q i) := by
  simpa only [symmetrizedMatrix_typeADatum, cartanEntry_self,
    show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, ← inv_pow] using
    kInv_mul_e (typeADatum n) q i i

/-- Inverse Cartan relation `K_i⁻¹ E_j = E_j K_i⁻¹` for non-adjacent indices `|i - j| ≥ 2`. -/
theorem kInv_mul_e_of_dist {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    kInv (typeADatum n) q i * e (typeADatum n) q j =
      e (typeADatum n) q j * kInv (typeADatum n) q i := by
  simpa only [symmetrizedMatrix_typeADatum, cartanEntry_of_dist h, neg_zero, zpow_zero,
    one_smul] using kInv_mul_e (typeADatum n) q i j

/-- Unconditional inverse Cartan relation `K_i⁻¹ F_i = q^2 F_i K_i⁻¹` in `UqSl F q n`. -/
theorem kInv_mul_f_self (i : Fin (n - 1)) :
    kInv (typeADatum n) q i * f (typeADatum n) q i =
      q ^ 2 • (f (typeADatum n) q i * kInv (typeADatum n) q i) := by
  simpa only [symmetrizedMatrix_typeADatum, cartanEntry_self, zpow_two, ← sq] using
    kInv_mul_f (typeADatum n) q i i

/-- Unconditional inverse Cartan relation `K_i⁻¹ F_j = q⁻¹ F_j K_i⁻¹` for adjacent indices
`|i - j| = 1`. -/
theorem kInv_mul_f_of_adj {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    kInv (typeADatum n) q i * f (typeADatum n) q j =
      q⁻¹ • (f (typeADatum n) q j * kInv (typeADatum n) q i) := by
  simpa only [symmetrizedMatrix_typeADatum, cartanEntry_of_adj h, zpow_neg_one] using
    kInv_mul_f (typeADatum n) q i j

/-- Inverse Cartan relation `K_i⁻¹ F_j = F_j K_i⁻¹` for non-adjacent indices `|i - j| ≥ 2`. -/
theorem kInv_mul_f_of_dist {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    kInv (typeADatum n) q i * f (typeADatum n) q j =
      f (typeADatum n) q j * kInv (typeADatum n) q i := by
  simpa only [symmetrizedMatrix_typeADatum, cartanEntry_of_dist h, zpow_zero, one_smul] using
    kInv_mul_f (typeADatum n) q i j

/-- Diagonal commutator relation `E_i F_i - F_i E_i = (q - q⁻¹)⁻¹ • (K_i - K_i⁻¹)` in
`UqSl F q n`. -/
theorem e_mul_f_sub_f_mul_e (i : Fin (n - 1)) :
    e (typeADatum n) q i * f (typeADatum n) q i - f (typeADatum n) q i * e (typeADatum n) q i =
      (q - q⁻¹)⁻¹ • (k (typeADatum n) q i - kInv (typeADatum n) q i) := by
  simpa only [qRoot_typeADatum] using e_mul_f_same (typeADatum n) q i

/-- Non-adjacent simple raising generators commute: `E_i E_j = E_j E_i` for `|i - j| ≥ 2`. -/
theorem commute_e {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    e (typeADatum n) q i * e (typeADatum n) q j =
      e (typeADatum n) q j * e (typeADatum n) q i := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  have hs := serre_e (typeADatum n) q hij
  rw [qRoot_typeADatum, serreExponent_typeADatum_of_dist h, quantumSerreTerm_one_eq] at hs
  exact sub_eq_zero.mp hs

/-- Non-adjacent simple lowering generators commute: `F_i F_j = F_j F_i` for `|i - j| ≥ 2`. -/
theorem commute_f {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    f (typeADatum n) q i * f (typeADatum n) q j =
      f (typeADatum n) q j * f (typeADatum n) q i := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  have hs := serre_f (typeADatum n) q hij
  rw [qRoot_typeADatum, serreExponent_typeADatum_of_dist h, quantumSerreTerm_one_eq] at hs
  exact sub_eq_zero.mp hs

/-- Cubic quantum Serre relation for adjacent simple raising generators (`|i - j| = 1`). -/
theorem e_serre {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    e (typeADatum n) q i * e (typeADatum n) q i * e (typeADatum n) q j -
        (q + q⁻¹) • (e (typeADatum n) q i * e (typeADatum n) q j * e (typeADatum n) q i) +
        e (typeADatum n) q j * (e (typeADatum n) q i * e (typeADatum n) q i) = 0 := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  have hs := serre_e (typeADatum n) q hij
  rwa [qRoot_typeADatum, serreExponent_typeADatum_of_adj h, quantumSerreTerm_two_eq] at hs

/-- Cubic quantum Serre relation for adjacent simple lowering generators (`|i - j| = 1`). -/
theorem f_serre {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    f (typeADatum n) q i * f (typeADatum n) q i * f (typeADatum n) q j -
        (q + q⁻¹) • (f (typeADatum n) q i * f (typeADatum n) q j * f (typeADatum n) q i) +
        f (typeADatum n) q j * (f (typeADatum n) q i * f (typeADatum n) q i) = 0 := by
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  have hs := serre_f (typeADatum n) q hij
  rwa [qRoot_typeADatum, serreExponent_typeADatum_of_adj h, quantumSerreTerm_two_eq] at hs

end Relations

/-! ### 3. Type-A universal property -/

section Universal

variable {F : Type u} [Field F] {q : F} {n : ℕ} {A : Type v} [Ring A] [Algebra F A]

private theorem fin_ne_adj_or_dist {i j : Fin (n - 1)} (hij : i ≠ j) :
    ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∨ ((i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) := by
  have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
  omega

/-- Universal property of `UqSl F q n` in terms of the type-$A_{n-1}$ commuting and cubic Serre
relations. -/
def liftTypeA (fE fF fK fKInv : Fin (n - 1) → A)
    (hk1 : ∀ i, fK i * fKInv i = 1) (hk2 : ∀ i, fKInv i * fK i = 1)
    (hkComm : ∀ i j, fK i * fK j = fK j * fK i)
    (hke : ∀ i j, fK i * fE j = (q ^ cartanEntry i j) • (fE j * fK i))
    (hkf : ∀ i j, fK i * fF j = (q ^ (-cartanEntry i j)) • (fF j * fK i))
    (hefSame : ∀ i, fE i * fF i - fF i * fE i = (q - q⁻¹)⁻¹ • (fK i - fKInv i))
    (hefNe : ∀ i j : Fin (n - 1), i ≠ j → fE i * fF j = fF j * fE i)
    (heComm : ∀ i j : Fin (n - 1),
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fE i * fE j = fE j * fE i)
    (hfComm : ∀ i j : Fin (n - 1),
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fF i * fF j = fF j * fF i)
    (heSerre : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      fE i * fE i * fE j - (q + q⁻¹) • (fE i * fE j * fE i) + fE j * (fE i * fE i) = 0)
    (hfSerre : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      fF i * fF i * fF j - (q + q⁻¹) • (fF i * fF j * fF i) + fF j * (fF i * fF i) = 0) :
    UqSl F q n →ₐ[F] A :=
  DrinfeldJimbo.lift (typeADatum n) q fE fF fK fKInv
    ⟨hk1, hk2, hkComm,
      fun i j ↦ by simpa only [symmetrizedMatrix_typeADatum] using hke i j,
      fun i j ↦ by simpa only [symmetrizedMatrix_typeADatum] using hkf i j,
      fun i ↦ by simpa only [qRoot_typeADatum] using hefSame i,
      fun {i j} hij ↦ sub_eq_zero.mpr (hefNe i j hij),
      fun {i j} hij ↦ by
        rcases fin_ne_adj_or_dist hij with h | h
        · rw [qRoot_typeADatum, serreExponent_typeADatum_of_adj h, quantumSerreTerm_two_eq]
          exact heSerre i j h
        · rw [qRoot_typeADatum, serreExponent_typeADatum_of_dist h, quantumSerreTerm_one_eq]
          exact sub_eq_zero.mpr (heComm i j h),
      fun {i j} hij ↦ by
        rcases fin_ne_adj_or_dist hij with h | h
        · rw [qRoot_typeADatum, serreExponent_typeADatum_of_adj h, quantumSerreTerm_two_eq]
          exact hfSerre i j h
        · rw [qRoot_typeADatum, serreExponent_typeADatum_of_dist h, quantumSerreTerm_one_eq]
          exact sub_eq_zero.mpr (hfComm i j h)⟩

section LiftTypeAAPI

variable {fE fF fK fKInv : Fin (n - 1) → A}
  {hk1 : ∀ i, fK i * fKInv i = 1} {hk2 : ∀ i, fKInv i * fK i = 1}
  {hkComm : ∀ i j, fK i * fK j = fK j * fK i}
  {hke : ∀ i j, fK i * fE j = (q ^ cartanEntry i j) • (fE j * fK i)}
  {hkf : ∀ i j, fK i * fF j = (q ^ (-cartanEntry i j)) • (fF j * fK i)}
  {hefSame : ∀ i, fE i * fF i - fF i * fE i = (q - q⁻¹)⁻¹ • (fK i - fKInv i)}
  {hefNe : ∀ i j : Fin (n - 1), i ≠ j → fE i * fF j = fF j * fE i}
  {heComm : ∀ i j : Fin (n - 1),
    (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fE i * fE j = fE j * fE i}
  {hfComm : ∀ i j : Fin (n - 1),
    (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → fF i * fF j = fF j * fF i}
  {heSerre : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
    fE i * fE i * fE j - (q + q⁻¹) • (fE i * fE j * fE i) + fE j * (fE i * fE i) = 0}
  {hfSerre : ∀ i j : Fin (n - 1), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
    fF i * fF i * fF j - (q + q⁻¹) • (fF i * fF j * fF i) + fF j * (fF i * fF i) = 0}

/-- `liftTypeA` sends `e (typeADatum n) q i` to `fE i`. -/
@[simp]
theorem liftTypeA_e (i : Fin (n - 1)) :
    liftTypeA fE fF fK fKInv hk1 hk2 hkComm hke hkf hefSame hefNe heComm hfComm heSerre hfSerre
      (e (typeADatum n) q i) = fE i :=
  lift_e (typeADatum n) q fE fF fK fKInv _ i

/-- `liftTypeA` sends `f (typeADatum n) q i` to `fF i`. -/
@[simp]
theorem liftTypeA_f (i : Fin (n - 1)) :
    liftTypeA fE fF fK fKInv hk1 hk2 hkComm hke hkf hefSame hefNe heComm hfComm heSerre hfSerre
      (f (typeADatum n) q i) = fF i :=
  lift_f (typeADatum n) q fE fF fK fKInv _ i

/-- `liftTypeA` sends `k (typeADatum n) q i` to `fK i`. -/
@[simp]
theorem liftTypeA_k (i : Fin (n - 1)) :
    liftTypeA fE fF fK fKInv hk1 hk2 hkComm hke hkf hefSame hefNe heComm hfComm heSerre hfSerre
      (k (typeADatum n) q i) = fK i :=
  lift_k (typeADatum n) q fE fF fK fKInv _ i

/-- `liftTypeA` sends `kInv (typeADatum n) q i` to `fKInv i`. -/
@[simp]
theorem liftTypeA_kInv (i : Fin (n - 1)) :
    liftTypeA fE fF fK fKInv hk1 hk2 hkComm hke hkf hefSame hefNe heComm hfComm heSerre hfSerre
      (kInv (typeADatum n) q i) = fKInv i :=
  lift_kInv (typeADatum n) q fE fF fK fKInv _ i

end LiftTypeAAPI

end Universal

/-! ### 4. Canonical embeddings into `UqGl` and from `UqSl2` -/

section Embeddings

variable {F : Type u} [Field F]

private theorem fin_trichotomy {n : ℕ} (i j : Fin (n - 1)) :
    ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∨ i = j ∨ ((i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) := by
  rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
  · obtain h | h : (i : ℕ) + 1 = j ∨ (i : ℕ) + 2 ≤ j := by omega
    exacts [Or.inl (Or.inl h), Or.inr (Or.inr (Or.inl h))]
  · exact Or.inr (Or.inl (Fin.ext hij))
  · obtain h | h : (j : ℕ) + 1 = i ∨ (j : ℕ) + 2 ≤ i := by omega
    exacts [Or.inl (Or.inr h), Or.inr (Or.inr (Or.inr h))]

private theorem uqGl_k_mul_e (q : F) {n : ℕ} (i j : Fin (n - 1)) :
    UqGl.k q i * UqGl.e q j = (q ^ cartanEntry i j) • (UqGl.e q j * UqGl.k q i) := by
  rcases fin_trichotomy i j with h | rfl | h
  · simp [cartanEntry_of_adj h, UqGl.k_mul_e_of_adj h]
  · simp [cartanEntry_self, UqGl.k_mul_e]
  · simp [cartanEntry_of_dist h, UqGl.k_mul_e_of_dist h]

private theorem uqGl_k_mul_f (q : F) {n : ℕ} (i j : Fin (n - 1)) :
    UqGl.k q i * UqGl.f q j = (q ^ (-cartanEntry i j)) • (UqGl.f q j * UqGl.k q i) := by
  rcases fin_trichotomy i j with h | rfl | h
  · simp [cartanEntry_of_adj h, UqGl.k_mul_f_of_adj h]
  · rw [cartanEntry_self, show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, ← inv_pow,
      UqGl.k_mul_f]
  · simp [cartanEntry_of_dist h, UqGl.k_mul_f_of_dist h]

/-- Canonical `F`-algebra homomorphism `UqSl F q n →ₐ[F] UqGl F q n` mapping
`E_i ↦ E_i`, `F_i ↦ F_i`, `K_i ↦ D_{i+1} D_i⁻¹`, and `K_i⁻¹ ↦ D_i D_{i+1}⁻¹`. -/
def toUqGl (q : F) (n : ℕ) : UqSl F q n →ₐ[F] UqGl F q n :=
  liftTypeA (UqGl.e q) (UqGl.f q) (UqGl.k q) (UqGl.kInv q)
    UqGl.k_mul_kInv UqGl.kInv_mul_k (fun i j ↦ (UqGl.k_comm i j).eq)
    (uqGl_k_mul_e q) (uqGl_k_mul_f q) UqGl.e_mul_f_sub_f_mul_e
    (fun _ _ hij ↦ UqGl.e_mul_f_of_ne hij) (fun _ _ h ↦ UqGl.commute_e h)
    (fun _ _ h ↦ UqGl.commute_f h) (fun _ _ h ↦ UqGl.e_serre h) (fun _ _ h ↦ UqGl.f_serre h)

/-- `toUqGl q n` sends `e (typeADatum n) q i` to `UqGl.e q i`. -/
@[simp]
theorem toUqGl_e {q : F} {n : ℕ} (i : Fin (n - 1)) :
    toUqGl q n (e (typeADatum n) q i) = UqGl.e q i :=
  liftTypeA_e i

/-- `toUqGl q n` sends `f (typeADatum n) q i` to `UqGl.f q i`. -/
@[simp]
theorem toUqGl_f {q : F} {n : ℕ} (i : Fin (n - 1)) :
    toUqGl q n (f (typeADatum n) q i) = UqGl.f q i :=
  liftTypeA_f i

/-- `toUqGl q n` sends `k (typeADatum n) q i` to `UqGl.k q i`. -/
@[simp]
theorem toUqGl_k {q : F} {n : ℕ} (i : Fin (n - 1)) :
    toUqGl q n (k (typeADatum n) q i) = UqGl.k q i :=
  liftTypeA_k i

/-- `toUqGl q n` sends `kInv (typeADatum n) q i` to `UqGl.kInv q i`. -/
@[simp]
theorem toUqGl_kInv {q : F} {n : ℕ} (i : Fin (n - 1)) :
    toUqGl q n (kInv (typeADatum n) q i) = UqGl.kInv q i :=
  liftTypeA_kInv i

/-- `toUqGl q n` intertwines comultiplication unconditionally for every `q : F`. -/
theorem comul_toUqGl (q : F) (n : ℕ) (x : UqSl F q n) :
    Coalgebra.comul (R := F) (toUqGl q n x) =
      Algebra.TensorProduct.map (toUqGl q n) (toUqGl q n) (Coalgebra.comul (R := F) x) :=
  DFunLike.congr_fun (by
    apply DrinfeldJimbo.hom_ext (typeADatum n) q <;> intro <;> simp :
    (Bialgebra.comulAlgHom F (UqGl F q n)).comp (toUqGl q n) =
      (Algebra.TensorProduct.map (toUqGl q n) (toUqGl q n)).comp
        (Bialgebra.comulAlgHom F (UqSl F q n))) x

/-- `toUqGl q n` intertwines the counit unconditionally for every `q : F`. -/
theorem counit_toUqGl (q : F) (n : ℕ) (x : UqSl F q n) :
    Coalgebra.counit (R := F) (toUqGl q n x) = Coalgebra.counit (R := F) x :=
  DFunLike.congr_fun (by
    apply DrinfeldJimbo.hom_ext (typeADatum n) q <;> intro <;>
      simp [Bialgebra.counitAlgHom_apply] :
    (Bialgebra.counitAlgHom F (UqGl F q n)).comp (toUqGl q n) =
      Bialgebra.counitAlgHom F (UqSl F q n)) x

/-- `toUqGl q n` intertwines the Hopf algebra antipode unconditionally for every `q : F`. -/
theorem antipode_toUqGl (q : F) (n : ℕ) (x : UqSl F q n) :
    HopfAlgebra.antipode F (toUqGl q n x) = toUqGl q n (HopfAlgebra.antipode F x) :=
  MulOpposite.op_injective <| DFunLike.congr_fun (by
    apply DrinfeldJimbo.hom_ext (typeADatum n) q <;> intro <;> simp :
    (UqGl.antipodeOp q n).comp (toUqGl q n) =
      ((toUqGl q n).op).comp (DrinfeldJimbo.antipodeOp (typeADatum n) q)) x

/-- Canonical `F`-bialgebra (hence Hopf algebra) embedding `UqSl F q n →ₐc[F] UqGl F q n`. -/
def toUqGlBialgHom (q : F) (n : ℕ) : UqSl F q n →ₐc[F] UqGl F q n :=
  BialgHom.ofAlgHom (toUqGl q n) (AlgHom.ext fun x ↦ counit_toUqGl q n x)
    (AlgHom.ext fun x ↦ (comul_toUqGl q n x).symm)

/-- Evaluating `toUqGlBialgHom q n` agrees with `toUqGl q n`. -/
@[simp]
theorem toUqGlBialgHom_apply (q : F) (n : ℕ) (x : UqSl F q n) :
    toUqGlBialgHom q n x = toUqGl q n x := (rfl)

/-- Algebra homomorphism underlying `toUqGlBialgHom q n` is `toUqGl q n`. -/
@[simp]
theorem toUqGlBialgHom_toAlgHom (q : F) (n : ℕ) :
    (toUqGlBialgHom q n : UqSl F q n →ₐ[F] UqGl F q n) = toUqGl q n := (rfl)

/-- Opposite-Cartan embedding `UqSl F q n →ₐ[F] UqGl F q n` obtained by composing `toUqGl q n`
with `cartanInvolution (typeADatum n) q`, sending `E_i ↦ F_i`, `F_i ↦ E_i`, `K_i ↦ K_i⁻¹`, and
`K_i⁻¹ ↦ K_i`. -/
def toUqGlOpp (q : F) (n : ℕ) : UqSl F q n →ₐ[F] UqGl F q n :=
  (toUqGl q n).comp (cartanInvolution (typeADatum n) q).toAlgHom

/-- `toUqGlOpp q n` sends `e (typeADatum n) q i` to `UqGl.f q i`. -/
@[simp]
theorem toUqGlOpp_e {q : F} {n : ℕ} (i : Fin (n - 1)) :
    toUqGlOpp q n (e (typeADatum n) q i) = UqGl.f q i := by
  simp [toUqGlOpp]

/-- `toUqGlOpp q n` sends `f (typeADatum n) q i` to `UqGl.e q i`. -/
@[simp]
theorem toUqGlOpp_f {q : F} {n : ℕ} (i : Fin (n - 1)) :
    toUqGlOpp q n (f (typeADatum n) q i) = UqGl.e q i := by
  simp [toUqGlOpp]

/-- `toUqGlOpp q n` sends `k (typeADatum n) q i` to `UqGl.kInv q i`. -/
@[simp]
theorem toUqGlOpp_k {q : F} {n : ℕ} (i : Fin (n - 1)) :
    toUqGlOpp q n (k (typeADatum n) q i) = UqGl.kInv q i := by
  simp [toUqGlOpp]

/-- `toUqGlOpp q n` sends `kInv (typeADatum n) q i` to `UqGl.k q i`. -/
@[simp]
theorem toUqGlOpp_kInv {q : F} {n : ℕ} (i : Fin (n - 1)) :
    toUqGlOpp q n (kInv (typeADatum n) q i) = UqGl.k q i := by
  simp [toUqGlOpp]

/-- Composing `toUqGl q n` with `cartanInvolution (typeADatum n) q` equals `toUqGlOpp q n`. -/
theorem toUqGl_comp_cartanInvolution (q : F) (n : ℕ) :
    (toUqGl q n).comp (cartanInvolution (typeADatum n) q).toAlgHom = toUqGlOpp q n := (rfl)

/-- Composing `toUqGlOpp q n` with `cartanInvolution (typeADatum n) q` recovers `toUqGl q n`. -/
theorem toUqGlOpp_comp_cartanInvolution (q : F) (n : ℕ) :
    (toUqGlOpp q n).comp (cartanInvolution (typeADatum n) q).toAlgHom = toUqGl q n := by
  apply DrinfeldJimbo.hom_ext (typeADatum n) q <;> intro <;> simp

/-- `toUqGlOpp q n` preserves the counit unconditionally for every `q : F`. -/
theorem counit_toUqGlOpp (q : F) (n : ℕ) (x : UqSl F q n) :
    Coalgebra.counit (R := F) (toUqGlOpp q n x) = Coalgebra.counit (R := F) x := by
  rw [toUqGlOpp, AlgHom.comp_apply, counit_toUqGl, AlgEquiv.coe_toAlgHom, counit_cartanInvolution]

/-- `toUqGlOpp q n` reverses the tensor factors of comultiplication unconditionally for all
`q : F`. -/
theorem comul_toUqGlOpp (q : F) (n : ℕ) (x : UqSl F q n) :
    Coalgebra.comul (R := F) (toUqGlOpp q n x) =
      (Algebra.TensorProduct.comm F (UqGl F q n) (UqGl F q n)).toAlgHom
        ((Algebra.TensorProduct.map (toUqGlOpp q n) (toUqGlOpp q n))
          (Coalgebra.comul (R := F) x)) :=
  DFunLike.congr_fun (by
    apply DrinfeldJimbo.hom_ext (typeADatum n) q <;> intro <;> simp [add_comm] :
    (Bialgebra.comulAlgHom F (UqGl F q n)).comp (toUqGlOpp q n) =
      (Algebra.TensorProduct.comm F (UqGl F q n) (UqGl F q n)).toAlgHom.comp
        ((Algebra.TensorProduct.map (toUqGlOpp q n) (toUqGlOpp q n)).comp
          (Bialgebra.comulAlgHom F (UqSl F q n)))) x

/-- `toUqGlOpp q n` intertwines the antipode via `cartanInvolution (typeADatum n) q`. -/
theorem antipode_toUqGlOpp (q : F) (n : ℕ) (x : UqSl F q n) :
    HopfAlgebra.antipode F (toUqGlOpp q n x) =
      toUqGlOpp q n (cartanInvolution (typeADatum n) q
        (HopfAlgebra.antipode F (cartanInvolution (typeADatum n) q x))) := by
  rw [toUqGlOpp, AlgHom.comp_apply, antipode_toUqGl, AlgEquiv.coe_toAlgHom,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, cartanInvolution_cartanInvolution]

/-- Canonical embedding of the `i`-th root `UqSl2 F q` subalgebra into `UqSl F q n`. -/
def ofUqSl2 {q : F} {n : ℕ} (i : Fin (n - 1)) : UqSl2 F q →ₐ[F] UqSl F q n :=
  UqSl2.lift (e (typeADatum n) q i) (f (typeADatum n) q i) (k (typeADatum n) q i)
    (kInv (typeADatum n) q i) (k_mul_kInv (typeADatum n) q i) (kInv_mul_k (typeADatum n) q i)
    (k_mul_e_self q i) (k_mul_f_self q i) (e_mul_f_sub_f_mul_e q i)

/-- `ofUqSl2 i` sends `UqSl2.e q` to `e (typeADatum n) q i`. -/
@[simp]
theorem ofUqSl2_e {q : F} {n : ℕ} (i : Fin (n - 1)) :
    ofUqSl2 i (UqSl2.e q) = e (typeADatum n) q i :=
  UqSl2.lift_e

/-- `ofUqSl2 i` sends `UqSl2.f q` to `f (typeADatum n) q i`. -/
@[simp]
theorem ofUqSl2_f {q : F} {n : ℕ} (i : Fin (n - 1)) :
    ofUqSl2 i (UqSl2.f q) = f (typeADatum n) q i :=
  UqSl2.lift_f

/-- `ofUqSl2 i` sends `UqSl2.k q` to `k (typeADatum n) q i`. -/
@[simp]
theorem ofUqSl2_k {q : F} {n : ℕ} (i : Fin (n - 1)) :
    ofUqSl2 i (UqSl2.k q) = k (typeADatum n) q i :=
  UqSl2.lift_k

/-- `ofUqSl2 i` sends `UqSl2.kInv q` to `kInv (typeADatum n) q i`. -/
@[simp]
theorem ofUqSl2_kInv {q : F} {n : ℕ} (i : Fin (n - 1)) :
    ofUqSl2 i (UqSl2.kInv q) = kInv (typeADatum n) q i :=
  UqSl2.lift_kInv

/-- `ofUqSl2 i` intertwines comultiplication unconditionally for all `q : F`. -/
theorem comul_ofUqSl2 {q : F} {n : ℕ} (i : Fin (n - 1)) (x : UqSl2 F q) :
    Coalgebra.comul (R := F) (ofUqSl2 i x) =
      Algebra.TensorProduct.map (ofUqSl2 i) (ofUqSl2 i) (Coalgebra.comul (R := F) x) :=
  DFunLike.congr_fun (by
    apply UqSl2.hom_ext <;> simp :
    (Bialgebra.comulAlgHom F (UqSl F q n)).comp (ofUqSl2 i) =
      (Algebra.TensorProduct.map (ofUqSl2 i) (ofUqSl2 i)).comp
        (Bialgebra.comulAlgHom F (UqSl2 F q))) x

/-- `ofUqSl2 i` intertwines the counit unconditionally for all `q : F`. -/
theorem counit_ofUqSl2 {q : F} {n : ℕ} (i : Fin (n - 1)) (x : UqSl2 F q) :
    Coalgebra.counit (R := F) (ofUqSl2 i x) = Coalgebra.counit (R := F) x :=
  DFunLike.congr_fun (by
    apply UqSl2.hom_ext <;> simp [Bialgebra.counitAlgHom_apply] :
    (Bialgebra.counitAlgHom F (UqSl F q n)).comp (ofUqSl2 i) =
      Bialgebra.counitAlgHom F (UqSl2 F q)) x

/-- `ofUqSl2 i` intertwines the Hopf algebra antipode unconditionally for all `q : F`. -/
theorem antipode_ofUqSl2 {q : F} {n : ℕ} (i : Fin (n - 1)) (x : UqSl2 F q) :
    HopfAlgebra.antipode F (ofUqSl2 i x) = ofUqSl2 i (HopfAlgebra.antipode F x) :=
  MulOpposite.op_injective <| DFunLike.congr_fun (by
    apply UqSl2.hom_ext <;> simp :
    (DrinfeldJimbo.antipodeOp (typeADatum n) q).comp (ofUqSl2 i) =
      ((ofUqSl2 i).op).comp (UqSl2.antipodeOp q)) x

/-- Embedding `ofUqSl2 i` into `UqSl F q n` followed by `toUqGl q n` equals `UqGl.ofUqSl2 i`. -/
theorem toUqGl_comp_ofUqSl2 (q : F) {n : ℕ} (i : Fin (n - 1)) :
    (toUqGl q n).comp (ofUqSl2 i) = UqGl.ofUqSl2 i := by
  apply UqSl2.hom_ext <;> simp

end Embeddings

/-! ### 5. Nontriviality and non-commutativity -/

section Witnesses

variable {F : Type u} [Field F]

private theorem single_ne_zero {n : ℕ} (r : Fin n) : (Pi.single r (1 : F) : Fin n → F) ≠ 0 := by
  intro h; have h' := congrFun h r; simp at h'

/-- Whenever `q - q⁻¹ ≠ 0`, every raising generator `e (typeADatum n) q i` is nonzero. -/
theorem e_ne_zero {q : F} {n : ℕ} (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) :
    e (typeADatum n) q i ≠ 0 := fun h ↦
  UqGl.e_ne_zero hq i (by simpa only [toUqGl_e, map_zero] using congrArg (toUqGl q n) h)

/-- Whenever `q - q⁻¹ ≠ 0`, every lowering generator `f (typeADatum n) q i` is nonzero. -/
theorem f_ne_zero {q : F} {n : ℕ} (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) :
    f (typeADatum n) q i ≠ 0 := fun h ↦
  UqGl.f_ne_zero hq i (by simpa only [toUqGl_f, map_zero] using congrArg (toUqGl q n) h)

/-- Whenever `q - q⁻¹ ≠ 0`, `k (typeADatum n) q i` and `kInv (typeADatum n) q i` are distinct. -/
theorem k_ne_kInv {q : F} {n : ℕ} (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) :
    k (typeADatum n) q i ≠ kInv (typeADatum n) q i := by
  intro h
  have h1 := congrArg (fun a ↦ ((UqGl.stdRep hq).comp (toUqGl q n)) a
    (Pi.single ⟨i.val, by omega⟩ 1)) h
  simp only [AlgHom.comp_apply, toUqGl_k, toUqGl_kInv, UqGl.stdRep_k_single,
    UqGl.stdRep_kInv_single] at h1
  have h2 := congrFun h1 ⟨i.val, by omega⟩
  simp only [show (i : ℕ) ≠ i + 1 by omega, ↓reduceIte, Pi.smul_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one] at h2
  exact hq (sub_eq_zero.mpr h2.symm)

/-- Whenever `q - q⁻¹ ≠ 0`, `e (typeADatum n) q i` and `f (typeADatum n) q i` do not commute. -/
theorem not_commute_e_f {q : F} {n : ℕ} (hq : q - q⁻¹ ≠ 0) (i : Fin (n - 1)) :
    ¬ Commute (e (typeADatum n) q i) (f (typeADatum n) q i) := fun h ↦
  UqGl.not_commute_e_f hq i (by simpa only [toUqGl_e, toUqGl_f] using h.map (toUqGl q n))

/-- Whenever `q - q⁻¹ ≠ 0`, adjacent raising generators `E_i` and `E_j` (`|i - j| = 1`) do not
commute. -/
theorem not_commute_e_adj {q : F} {n : ℕ} (hq : q - q⁻¹ ≠ 0) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    ¬ Commute (e (typeADatum n) q i) (e (typeADatum n) q j) := by
  wlog hij : (i : ℕ) + 1 = j
  · exact fun hc ↦ this hq h.symm (h.resolve_left hij) hc.symm
  intro hc
  have hev := congrArg (fun a ↦ ((UqGl.stdRep hq).comp (toUqGl q n)) a
    (Pi.single ⟨i.val, by omega⟩ 1)) hc.eq
  simp only [AlgHom.comp_apply, map_mul, mul_apply_eq_comp, toUqGl_e, UqGl.stdRep_e_single,
    ↓reduceIte, hij] at hev
  rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' (by omega)), map_zero] at hev
  exact single_ne_zero (n := n) ⟨j.val + 1, by omega⟩ hev.symm

example :
    e (typeADatum 3) (2 : ℚ) 0 ≠ 0 ∧
      f (typeADatum 3) (2 : ℚ) 0 ≠ 0 ∧
      k (typeADatum 3) (2 : ℚ) 0 ≠ kInv (typeADatum 3) (2 : ℚ) 0 ∧
      ¬ Commute (e (typeADatum 3) (2 : ℚ) 0) (f (typeADatum 3) (2 : ℚ) 0) ∧
      ¬ Commute (e (typeADatum 3) (2 : ℚ) 0) (e (typeADatum 3) (2 : ℚ) 1) ∧
      Nontrivial (UqSl ℚ 2 3) := by
  have hq : (2 : ℚ) - (2 : ℚ)⁻¹ ≠ 0 := by norm_num
  exact ⟨e_ne_zero hq 0, f_ne_zero hq 0, k_ne_kInv hq 0, not_commute_e_f hq 0,
    not_commute_e_adj hq (Or.inl rfl), inferInstance⟩

end Witnesses

end PaperLib.DrinfeldJimbo.TypeA
