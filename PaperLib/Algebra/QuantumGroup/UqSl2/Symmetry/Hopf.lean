/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.UqSl2.Symmetry.Algebra
public import TauCeti.QuantumGroups.UqSl2.Antipode
public import TauCeti.QuantumGroups.UqSl2.InverseParameter.Coproduct

/-!
# Coalgebraic Symmetries and Antipode Power Formulas for $U_q(\mathfrak{sl}_2)$

This module establishes the coalgebraic and antipode compatibilities of the discrete symmetries
`TauCeti.UqSl2.chevalley` ($\omega$) and `TauCeti.UqSl2.transpose` ($\tau$) and of the quantum
Casimir element `TauCeti.UqSl2.casimir` ($\Omega$) on `TauCeti.UqSl2 q` at nonzero complex
parameters `q : ℂ`, together with closed-form antipode and inverse-antipode power formulas on
integer powers of `K` and natural powers of `E` and `F`.

## Main declarations

* `TauCeti.UqSl2.counit_chevalley`, `TauCeti.UqSl2.comul_chevalley`,
  `TauCeti.UqSl2.chevalley_antipode`, `TauCeti.UqSl2.antipode_chevalley`: counit invariance,
  coalgebra anti-automorphism law, and antipode–inverse-antipode intertwining for the Chevalley
  involution $\omega$.
* `TauCeti.UqSl2.counit_transpose`, `TauCeti.UqSl2.map_transpose_comul_transpose`: counit
  invariance and transport to the inverse-parameter coproduct $\Delta^{\mathrm{inv}}$ under the
  transpose anti-involution $\tau$.
* `TauCeti.UqSl2.counit_casimir`, `TauCeti.UqSl2.antipode_casimir`: counit evaluation and
  antipode invariance of the quantum Casimir element $\Omega$.
* `TauCeti.UqSl2.antipode_kUnit_zpow`, `TauCeti.UqSl2.antipodeEquiv_symm_op_kUnit_zpow`:
  antipode and inverse-antipode inversion of integer powers of the Cartan unit `K`.
* `TauCeti.UqSl2.antipode_e_pow`, `TauCeti.UqSl2.antipode_e_pow_eq_kUnit_zpow`,
  `TauCeti.UqSl2.antipode_f_pow`, `TauCeti.UqSl2.antipode_f_pow_eq_kUnit_zpow`,
  `TauCeti.UqSl2.antipodeEquiv_symm_op_e_pow`,
  `TauCeti.UqSl2.antipodeEquiv_symm_op_e_pow_eq_kUnit_zpow`,
  `TauCeti.UqSl2.antipodeEquiv_symm_op_f_pow`,
  `TauCeti.UqSl2.antipodeEquiv_symm_op_f_pow_eq_kUnit_zpow`: closed-form antipode and
  inverse-antipode power formulas on `E^r` and `F^r`.
-/

public section

open scoped TensorProduct

namespace TauCeti.UqSl2

/-! ### 1. Auxiliary commutation and tensor anti-multiplicativity helpers -/

section Helpers

variable {q : ℂ}

/-- Commuting a natural power of `E` past `K⁻¹` unconditionally for every `q : ℂ`. -/
private lemma e_pow_mul_kInv (r : ℕ) :
    e q ^ r * kInv q = (q ^ 2) ^ r • (kInv q * e q ^ r) := by
  have h : SemiconjBy (kInv q) (q ^ 2 • e q) (e q) := by
    rw [SemiconjBy, mul_smul_comm, e_mul_kInv]
  simpa only [smul_pow, mul_smul_comm] using (h.pow_right r).eq.symm

private lemma map_transpose_mul (u v : UqSl2 q ⊗[ℂ] UqSl2 q) :
    TensorProduct.map (transpose q).toLinearMap (transpose q).toLinearMap (u * v) =
      TensorProduct.map (transpose q).toLinearMap (transpose q).toLinearMap v *
        TensorProduct.map (transpose q).toLinearMap (transpose q).toLinearMap u := by
  induction u using TensorProduct.inductionOn with
  | tmul x₁ y₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul x₂ y₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        LinearEquiv.coe_coe, transpose_mul]
    | add s t hs ht => simp only [mul_add, add_mul, map_add, hs, ht]
  | add s t hs ht => simp only [add_mul, mul_add, map_add, hs, ht]

end Helpers

/-! ### 2. Coalgebra compatibility and antipode power formulas -/

section HopfAndAntipode

variable {q : ℂ} [Fact (q ≠ 0)]

/-- The counit is invariant under the Chevalley involution. -/
@[simp, grind =] theorem counit_chevalley (x : UqSl2 q) :
    Coalgebra.counit (R := ℂ) (chevalley q x) = Coalgebra.counit (R := ℂ) x := by
  have h : (Bialgebra.counitAlgHom ℂ (UqSl2 q)).comp (chevalley q).toAlgHom =
      Bialgebra.counitAlgHom ℂ (UqSl2 q) := by
    apply hom_ext <;> simp
  exact DFunLike.congr_fun h x

/-- The Chevalley involution is a coalgebra anti-automorphism:
$\Delta(\omega(x)) = \sigma((\omega \otimes \omega)(\Delta(x)))$. -/
theorem comul_chevalley (x : UqSl2 q) :
    Coalgebra.comul (R := ℂ) (chevalley q x) =
      (TensorProduct.comm ℂ (UqSl2 q) (UqSl2 q))
        (TensorProduct.map (chevalley q).toLinearMap (chevalley q).toLinearMap
          (Coalgebra.comul (R := ℂ) x)) := by
  have h : (Bialgebra.comulAlgHom ℂ (UqSl2 q)).comp (chevalley q).toAlgHom =
      (Algebra.TensorProduct.comm ℂ (UqSl2 q) (UqSl2 q)).toAlgHom.comp
        ((Algebra.TensorProduct.map (chevalley q).toAlgHom (chevalley q).toAlgHom).comp
          (Bialgebra.comulAlgHom ℂ (UqSl2 q))) := by
    apply hom_ext <;> simp [add_comm]
  exact DFunLike.congr_fun h x

/-- The Chevalley involution intertwines the antipode with the inverse antipode:
$\omega(S(x)) = S^{-1}(\omega(x))$. -/
theorem chevalley_antipode (x : UqSl2 q) :
    chevalley q (HopfAlgebra.antipode ℂ x) =
      (antipodeEquiv q).symm (MulOpposite.op (chevalley q x)) := by
  rw [eq_comm, AlgEquiv.symm_apply_eq, antipodeEquiv_apply, MulOpposite.op_inj]
  induction x using UqSl2.induction with
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
  | generator g =>
    cases g <;>
      simp [HopfAlgebra.antipode_mul_antidistrib, mul_assoc, ← mul_assoc (k q)]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb =>
    simp only [HopfAlgebra.antipode_mul_antidistrib, map_mul, ha, hb]

/-- Applying the antipode after the Chevalley involution equals $\omega(S^{-1}(x))$. -/
theorem antipode_chevalley (x : UqSl2 q) :
    HopfAlgebra.antipode ℂ (chevalley q x) =
      chevalley q ((antipodeEquiv q).symm (MulOpposite.op x)) := by
  have h := chevalley_antipode (q := q) (chevalley q x)
  rw [chevalley_chevalley] at h
  rw [← h, chevalley_chevalley]

/-- The counit is invariant under the transpose anti-involution. -/
@[simp, grind =] theorem counit_transpose (x : UqSl2 q) :
    Coalgebra.counit (R := ℂ) (transpose q x) = Coalgebra.counit (R := ℂ) x := by
  induction x using UqSl2.induction with
  | algebraMap c => simp
  | generator g => cases g <;> simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb =>
    rw [transpose_mul, Bialgebra.counit_mul, Bialgebra.counit_mul, ha, hb, mul_comm]

/-- Conjugating the coproduct by the transpose anti-involution yields the inverse-parameter
coproduct: $(\tau \otimes \tau)(\Delta(\tau(x))) = \Delta^{\mathrm{inv}}(x)$. -/
theorem map_transpose_comul_transpose (x : UqSl2 q) :
    TensorProduct.map (transpose q).toLinearMap (transpose q).toLinearMap
        (Coalgebra.comul (R := ℂ) (transpose q x)) =
      inverseParameterComul q x := by
  induction x using UqSl2.induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_smul, transpose_one,
      Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
      LinearEquiv.coe_coe, transpose_one, map_one, Algebra.TensorProduct.one_def]
  | generator g =>
    cases g <;> simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb =>
    rw [transpose_mul, Bialgebra.comul_mul, map_transpose_mul, ha, hb, map_mul]

/-- The counit of the quantum Casimir element $\Omega$ is $(q + q^{-1}) / (q - q^{-1})^2$. -/
@[simp, grind =] theorem counit_casimir :
    Coalgebra.counit (R := ℂ) (casimir q) = (q + q⁻¹) / (q - q⁻¹) ^ 2 := by
  rw [casimir_def]
  simp only [map_add, Bialgebra.counit_mul, counit_f, counit_e, mul_zero, zero_add, map_smul,
    counit_k, counit_kInv, smul_eq_mul, mul_one, div_eq_inv_mul]

/-- The antipode fixes the quantum Casimir element $\Omega$. -/
@[simp, grind =] theorem antipode_casimir : HopfAlgebra.antipode ℂ (casimir q) = casimir q := by
  nth_rw 1 [casimir_def]
  simp only [map_add, HopfAlgebra.antipode_mul_antidistrib, antipode_e, antipode_f, neg_mul_neg,
    map_smul, antipode_k, antipode_kInv]
  have hfe : kInv q * e q * (f q * k q) = e q * f q := by
    rw [kInv_mul_e, smul_mul_assoc, mul_assoc, ← mul_assoc (kInv q), kInv_mul_f, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    simp [mul_assoc, (Fact.out : q ≠ 0)]
  rw [hfe, add_comm (q • kInv q), ← casimir_eq_e_mul_f]

/-- The antipode inverts every integer power of the Cartan unit `K`: $S(K^b) = K^{-b}$. -/
@[simp, grind =] theorem antipode_kUnit_zpow (b : ℤ) :
    HopfAlgebra.antipode ℂ ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) =
      ((kUnit q ^ (-b) : (UqSl2 q)ˣ) : UqSl2 q) := by
  induction b using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, val_kUnit, HopfAlgebra.antipode_mul_antidistrib, antipode_k,
      ih, kInv_mul_kUnit_zpow, neg_add_rev, add_comm (-1 : ℤ), sub_eq_add_neg]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, val_inv_kUnit, HopfAlgebra.antipode_mul_antidistrib,
      antipode_kInv, ih, k_mul_kUnit_zpow, neg_sub, sub_neg_eq_add, neg_neg, add_comm (1 : ℤ)]

/-- The inverse antipode inverts every integer power of the Cartan unit `K`:
$S^{-1}(K^b) = K^{-b}$. -/
@[simp, grind =] theorem antipodeEquiv_symm_op_kUnit_zpow (b : ℤ) :
    (antipodeEquiv q).symm (MulOpposite.op ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q)) =
      ((kUnit q ^ (-b) : (UqSl2 q)ˣ) : UqSl2 q) := by
  have h := chevalley_antipode (q := q) ((kUnit q ^ (-b) : (UqSl2 q)ˣ) : UqSl2 q)
  rw [chevalley_kUnit_zpow, neg_neg, antipode_kUnit_zpow, neg_neg, chevalley_kUnit_zpow] at h
  exact h.symm

/-- Closed-form antipode formula on powers of the raising generator:
$S(E^r) = (-1)^r q^{r(r - 1)} K^{-r} E^r$. -/
theorem antipode_e_pow (r : ℕ) :
    HopfAlgebra.antipode ℂ (e q ^ r) =
      ((-1 : ℂ) ^ r * q ^ (r * (r - 1))) • (kInv q ^ r * e q ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hexp : r * (r - 1) + 2 * r = (r + 1) * r := by
      cases r with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel]
        ring
    nth_rw 1 [pow_succ' (e q) r]
    rw [HopfAlgebra.antipode_mul_antidistrib, ih, antipode_e, smul_mul_assoc, mul_neg, smul_neg,
      ← neg_smul, mul_assoc (kInv q ^ r), ← mul_assoc (e q ^ r), e_pow_mul_kInv, smul_mul_assoc,
      mul_smul_comm, mul_assoc (kInv q), ← mul_assoc (kInv q ^ r) (kInv q), ← pow_succ (kInv q) r,
      ← pow_succ (e q) r, smul_smul, Nat.add_sub_cancel]
    congr 1
    rw [← pow_mul, ← neg_one_mul ((-1 : ℂ) ^ r * _), ← mul_assoc (-1 : ℂ),
      ← pow_succ' (-1 : ℂ) r, mul_assoc, ← pow_add, hexp]

/-- Closed-form antipode formula on powers of `E`, expressed with `kUnit q ^ (-(r : ℤ))`. -/
theorem antipode_e_pow_eq_kUnit_zpow (r : ℕ) :
    HopfAlgebra.antipode ℂ (e q ^ r) =
      ((-1 : ℂ) ^ r * q ^ (r * (r - 1))) •
        (((kUnit q ^ (-(r : ℤ)) : (UqSl2 q)ˣ) : UqSl2 q) * e q ^ r) := by
  rw [kUnit_zpow_neg_natCast, antipode_e_pow]

/-- Closed-form antipode formula on powers of the lowering generator:
$S(F^r) = (-1)^r (q^{-1})^{r(r - 1)} F^r K^r$. -/
theorem antipode_f_pow (r : ℕ) :
    HopfAlgebra.antipode ℂ (f q ^ r) =
      ((-1 : ℂ) ^ r * (q⁻¹) ^ (r * (r - 1))) • (f q ^ r * k q ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hexp : r * (r - 1) + 2 * r = (r + 1) * r := by
      cases r with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel]
        ring
    nth_rw 1 [pow_succ' (f q) r]
    rw [HopfAlgebra.antipode_mul_antidistrib, ih, antipode_f, smul_mul_assoc, mul_neg, smul_neg,
      ← neg_smul, mul_assoc (f q ^ r), ← mul_assoc (k q ^ r), k_pow_mul_f, smul_mul_assoc,
      mul_smul_comm, mul_assoc (f q), ← mul_assoc (f q ^ r) (f q), ← pow_succ (f q) r,
      ← pow_succ (k q) r, smul_smul, Nat.add_sub_cancel]
    congr 1
    rw [← pow_mul, ← neg_one_mul ((-1 : ℂ) ^ r * _), ← mul_assoc (-1 : ℂ),
      ← pow_succ' (-1 : ℂ) r, mul_assoc, ← pow_add, hexp]

/-- Closed-form antipode formula on powers of `F`, expressed with `kUnit q ^ (r : ℤ)`. -/
theorem antipode_f_pow_eq_kUnit_zpow (r : ℕ) :
    HopfAlgebra.antipode ℂ (f q ^ r) =
      ((-1 : ℂ) ^ r * (q⁻¹) ^ (r * (r - 1))) •
        (f q ^ r * ((kUnit q ^ (r : ℤ) : (UqSl2 q)ˣ) : UqSl2 q)) := by
  rw [kUnit_zpow_natCast, antipode_f_pow]

/-- Closed-form inverse-antipode formula on powers of the raising generator:
$S^{-1}(E^r) = (-1)^r (q^{-1})^{r(r - 1)} E^r K^{-r}$. -/
theorem antipodeEquiv_symm_op_e_pow (r : ℕ) :
    (antipodeEquiv q).symm (MulOpposite.op (e q ^ r)) =
      ((-1 : ℂ) ^ r * (q⁻¹) ^ (r * (r - 1))) • (e q ^ r * kInv q ^ r) := by
  have h := chevalley_antipode (q := q) (f q ^ r)
  rw [map_pow (chevalley q), chevalley_f] at h
  rw [← h, antipode_f_pow, map_smul, map_mul, map_pow, map_pow, chevalley_f, chevalley_k]

/-- Closed-form inverse-antipode formula on powers of `E`, expressed with
`kUnit q ^ (-(r : ℤ))`. -/
theorem antipodeEquiv_symm_op_e_pow_eq_kUnit_zpow (r : ℕ) :
    (antipodeEquiv q).symm (MulOpposite.op (e q ^ r)) =
      ((-1 : ℂ) ^ r * (q⁻¹) ^ (r * (r - 1))) •
        (e q ^ r * ((kUnit q ^ (-(r : ℤ)) : (UqSl2 q)ˣ) : UqSl2 q)) := by
  rw [kUnit_zpow_neg_natCast, antipodeEquiv_symm_op_e_pow]

/-- Closed-form inverse-antipode formula on powers of the lowering generator:
$S^{-1}(F^r) = (-1)^r q^{r(r - 1)} K^r F^r$. -/
theorem antipodeEquiv_symm_op_f_pow (r : ℕ) :
    (antipodeEquiv q).symm (MulOpposite.op (f q ^ r)) =
      ((-1 : ℂ) ^ r * q ^ (r * (r - 1))) • (k q ^ r * f q ^ r) := by
  have h := chevalley_antipode (q := q) (e q ^ r)
  rw [map_pow (chevalley q), chevalley_e] at h
  rw [← h, antipode_e_pow, map_smul, map_mul, map_pow, map_pow, chevalley_kInv, chevalley_e]

/-- Closed-form inverse-antipode formula on powers of `F`, expressed with `kUnit q ^ (r : ℤ)`. -/
theorem antipodeEquiv_symm_op_f_pow_eq_kUnit_zpow (r : ℕ) :
    (antipodeEquiv q).symm (MulOpposite.op (f q ^ r)) =
      ((-1 : ℂ) ^ r * q ^ (r * (r - 1))) •
        (((kUnit q ^ (r : ℤ) : (UqSl2 q)ˣ) : UqSl2 q) * f q ^ r) := by
  rw [kUnit_zpow_natCast, antipodeEquiv_symm_op_f_pow]

end HopfAndAntipode

end TauCeti.UqSl2
