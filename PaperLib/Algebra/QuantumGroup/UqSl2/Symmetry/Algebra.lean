/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Casimir.Basic
public import TauCeti.QuantumGroups.UqSl2.InverseParameter.Basic
public import TauCeti.QuantumGroups.UqSl2.PBW
public import TauCeti.QuantumGroups.UqSl2.Rescale

import TauCeti.Algebra.Ring.Int.Units
import TauCeti.QuantumGroups.UqSl2.Center

/-!
# Algebraic Discrete Symmetries of $U_q(\mathfrak{sl}_2)$

This module constructs the canonical involutive automorphisms, anti-involutions, and Klein
four-group spin-parity automorphisms of the quantized enveloping algebra `TauCeti.UqSl2 q` for an
arbitrary complex parameter `q : ℂ`, proves their intertwining relations with rescaling, parameter
inversion, PBW monomials, the quantum Casimir element, and the generic center, establishes
unconditional Cartan-unit and generator-power commutation formulas, and provides concrete
non-vacuity and non-triviality witnesses on `UqSl2 (2 : ℂ)`.

## Main declarations

* `TauCeti.UqSl2.chevalley`: the involutive `ℂ`-algebra automorphism $\omega$ exchanging
  `e q ↔ f q` and `k q ↔ kInv q`, together with `TauCeti.UqSl2.chevalley_rescale`,
  `TauCeti.UqSl2.chevalley_inverseParameterEquiv`, `TauCeti.UqSl2.chevalley_casimir`, and
  `TauCeti.UqSl2.chevalley_eq_self_of_mem_center`.
* `TauCeti.UqSl2.transposeOp`, `TauCeti.UqSl2.transpose`: the involutive anti-automorphism $\tau$
  fixing `e q` and `f q` while exchanging `k q ↔ kInv q`, together with
  `TauCeti.UqSl2.transpose_mul`, `TauCeti.UqSl2.transpose_casimir`, and
  `TauCeti.UqSl2.transpose_eq_self_of_mem_center`.
* `TauCeti.UqSl2.cartanTransposeOp`, `TauCeti.UqSl2.cartanTranspose`: the Cartan transpose
  anti-involution $\vartheta = \tau \circ \omega = \omega \circ \tau$ exchanging `e q ↔ f q` and
  fixing `k q` and `kInv q`, together with `TauCeti.UqSl2.cartanTranspose_orderedMonomial`,
  `TauCeti.UqSl2.cartanTranspose_pbwBasis`, `TauCeti.UqSl2.cartanTranspose_casimir`, and
  `TauCeti.UqSl2.cartanTranspose_eq_self_of_mem_center`.
* `TauCeti.UqSl2.spinParity`: the Klein four-group homomorphism
  `ℤˣ × ℤˣ →* (UqSl2 q ≃ₐ[ℂ] UqSl2 q)` of spin-parity automorphisms
  $\varsigma_{\varepsilon_1, \varepsilon_2}$, together with
  `TauCeti.UqSl2.spinParity_orderedMonomial`, `TauCeti.UqSl2.spinParity_pbwBasis`, and
  `TauCeti.UqSl2.spinParity_casimir`.
* `TauCeti.UqSl2.kUnit_zpow_natCast`, `TauCeti.UqSl2.kUnit_zpow_neg_natCast`,
  `TauCeti.UqSl2.k_pow_mul_e`, `TauCeti.UqSl2.k_pow_mul_f`: unconditional Cartan-unit and
  generator-power commutation identities.
* `TauCeti.UqSl2.instFactTwoNeZero`, `TauCeti.UqSl2.isGenericQuantumParameter_two`,
  `TauCeti.UqSl2.casimir_ne_zero`, `TauCeti.UqSl2.casimir_two_ne_zero`,
  `TauCeti.UqSl2.chevalley_two_e_ne_e`, `TauCeti.UqSl2.cartanTranspose_two_pbwBasis_ne`,
  `TauCeti.UqSl2.spinParity_two_casimir_ne`: concrete non-triviality and non-vacuity witnesses on
  `UqSl2 (2 : ℂ)`.
-/

public section

namespace TauCeti.UqSl2

/-! ### 1. The Chevalley involution -/

section Chevalley

private def chevalleyTuple (q : ℂ) : GeneratorTuple q (UqSl2 q) where
  e := f q
  f := e q
  k := kInv q
  kInv := k q
  k_mul_kInv := kInv_mul_k
  kInv_mul_k := k_mul_kInv
  k_mul_e := kInv_mul_f
  k_mul_f := kInv_mul_e
  e_mul_f_sub_f_mul_e := by
    rw [← neg_sub (e q * f q), e_mul_f_sub_f_mul_e, ← smul_neg, neg_sub]

private noncomputable def chevalleyHom (q : ℂ) : UqSl2 q →ₐ[ℂ] UqSl2 q :=
  liftEquiv.symm (chevalleyTuple q)

@[local simp] private theorem chevalleyHom_e (q : ℂ) : chevalleyHom q (e q) = f q := by
  rw [← liftEquiv_apply_e, chevalleyHom, Equiv.apply_symm_apply]; rfl

@[local simp] private theorem chevalleyHom_f (q : ℂ) : chevalleyHom q (f q) = e q := by
  rw [← liftEquiv_apply_f, chevalleyHom, Equiv.apply_symm_apply]; rfl

@[local simp] private theorem chevalleyHom_k (q : ℂ) : chevalleyHom q (k q) = kInv q := by
  rw [← liftEquiv_apply_k, chevalleyHom, Equiv.apply_symm_apply]; rfl

@[local simp] private theorem chevalleyHom_kInv (q : ℂ) : chevalleyHom q (kInv q) = k q := by
  rw [← liftEquiv_apply_kInv, chevalleyHom, Equiv.apply_symm_apply]; rfl

private theorem chevalleyHom_comp_self (q : ℂ) :
    (chevalleyHom q).comp (chevalleyHom q) = AlgHom.id ℂ (UqSl2 q) := by
  apply hom_ext <;> simp

/-- The Chevalley involution $\omega$ of `UqSl2 q`, the `ℂ`-algebra automorphism valid for every
complex parameter `q` that swaps `E ↔ F` and `K ↔ K⁻¹`. -/
noncomputable def chevalley (q : ℂ) : UqSl2 q ≃ₐ[ℂ] UqSl2 q :=
  AlgEquiv.ofAlgHom (chevalleyHom q) (chevalleyHom q)
    (chevalleyHom_comp_self q) (chevalleyHom_comp_self q)

variable {q : ℂ}

/-- The Chevalley involution sends `E` to `F`. -/
@[simp, grind =] theorem chevalley_e : chevalley q (e q) = f q := chevalleyHom_e q

/-- The Chevalley involution sends `F` to `E`. -/
@[simp, grind =] theorem chevalley_f : chevalley q (f q) = e q := chevalleyHom_f q

/-- The Chevalley involution sends `K` to `K⁻¹`. -/
@[simp, grind =] theorem chevalley_k : chevalley q (k q) = kInv q := chevalleyHom_k q

/-- The Chevalley involution sends `K⁻¹` to `K`. -/
@[simp, grind =] theorem chevalley_kInv : chevalley q (kInv q) = k q := chevalleyHom_kInv q

/-- The Chevalley involution inverts every integer power of the distinguished Cartan unit `K`. -/
@[simp, grind =] theorem chevalley_kUnit_zpow (b : ℤ) :
    chevalley q ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) =
      ((kUnit q ^ (-b) : (UqSl2 q)ˣ) : UqSl2 q) := by
  let φ : UqSl2 q →* UqSl2 q := (chevalley q : UqSl2 q →ₐ[ℂ] UqSl2 q)
  have h : Units.map φ (kUnit q) = (kUnit q)⁻¹ := by
    ext
    simp [φ]
  simpa only [h, inv_zpow', Units.coe_map, φ, AlgHom.coe_toMonoidHom, AlgEquiv.coe_toAlgHom] using
    congrArg (fun u : (UqSl2 q)ˣ ↦ (u : UqSl2 q)) ((Units.map φ).map_zpow (kUnit q) b)

/-- The Chevalley involution is involutive: $\omega(\omega(x)) = x$. -/
@[simp, grind =] theorem chevalley_chevalley (x : UqSl2 q) : chevalley q (chevalley q x) = x :=
  (chevalley q).left_inv x

/-- The inverse of the Chevalley algebra equivalence is `chevalley q` itself. -/
@[simp, grind =] theorem chevalley_symm : (chevalley q).symm = chevalley q := (rfl)

/-- Composing the Chevalley equivalence with itself gives the identity algebra equivalence. -/
@[simp, grind =] theorem chevalley_trans_chevalley :
    (chevalley q).trans (chevalley q) = AlgEquiv.refl := by
  ext x
  exact chevalley_chevalley x

/-- The Chevalley involution intertwines rescaling by `t` with rescaling by `t⁻¹`. -/
theorem chevalley_rescale (t : ℂˣ) (x : UqSl2 q) :
    chevalley q (rescale q t x) = rescale q t⁻¹ (chevalley q x) := by
  have h : (chevalley q).toAlgHom.comp (rescale q t).toAlgHom =
      (rescale q t⁻¹).toAlgHom.comp (chevalley q).toAlgHom := by
    apply hom_ext <;>
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, chevalley_e, chevalley_f, chevalley_k,
        rescale_e, rescale_f, rescale_k, rescale_kInv, map_smul, inv_inv]
  exact DFunLike.congr_fun h x

/-- The Chevalley involutions at `q` and `q⁻¹` commute with `inverseParameterEquiv q`. -/
theorem chevalley_inverseParameterEquiv (q : ℂ) (x : UqSl2 q⁻¹) :
    chevalley q (inverseParameterEquiv q x) = inverseParameterEquiv q (chevalley q⁻¹ x) := by
  have h : (chevalley q).toAlgHom.comp (inverseParameterEquiv q).toAlgHom =
      (inverseParameterEquiv q).toAlgHom.comp (chevalley q⁻¹).toAlgHom := by
    apply hom_ext <;> simp
  exact DFunLike.congr_fun h x

/-- The Chevalley involution fixes the quantum Casimir element $\Omega$ for every `q : ℂ`. -/
@[simp, grind =] theorem chevalley_casimir : chevalley q (casimir q) = casimir q := by
  nth_rw 1 [casimir_def]
  simp only [map_add, map_mul, map_smul, chevalley_f, chevalley_e, chevalley_k, chevalley_kInv]
  rw [add_comm (q • kInv q), ← casimir_eq_e_mul_f]

/-- At a generic parameter `q`, the Chevalley involution fixes every central element of
`UqSl2 q`. -/
theorem chevalley_eq_self_of_mem_center (hq : IsGenericQuantumParameter q) {z : UqSl2 q}
    (hz : z ∈ Subalgebra.center ℂ (UqSl2 q)) : chevalley q z = z := by
  rw [center_eq_adjoin_casimir hq] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact chevalley_casimir
  | algebraMap c => exact (chevalley q).commutes c
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

end Chevalley

/-! ### 2. The transpose anti-involution -/

section Transpose

private def transposeTuple (q : ℂ) : GeneratorTuple q (UqSl2 q)ᵐᵒᵖ where
  e := MulOpposite.op (e q)
  f := MulOpposite.op (f q)
  k := MulOpposite.op (kInv q)
  kInv := MulOpposite.op (k q)
  k_mul_kInv := MulOpposite.unop_injective k_mul_kInv
  kInv_mul_k := MulOpposite.unop_injective kInv_mul_k
  k_mul_e := MulOpposite.unop_injective e_mul_kInv
  k_mul_f := MulOpposite.unop_injective f_mul_kInv
  e_mul_f_sub_f_mul_e := MulOpposite.unop_injective <| by
    simp only [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_smul,
      MulOpposite.unop_op]
    rw [← neg_sub (e q * f q), e_mul_f_sub_f_mul_e, ← smul_neg, neg_sub]

private noncomputable def transposeHom (q : ℂ) : UqSl2 q →ₐ[ℂ] (UqSl2 q)ᵐᵒᵖ :=
  liftEquiv.symm (transposeTuple q)

@[local simp]
private theorem transposeHom_e (q : ℂ) : transposeHom q (e q) = MulOpposite.op (e q) := by
  rw [← liftEquiv_apply_e, transposeHom, Equiv.apply_symm_apply]; rfl

@[local simp]
private theorem transposeHom_f (q : ℂ) : transposeHom q (f q) = MulOpposite.op (f q) := by
  rw [← liftEquiv_apply_f, transposeHom, Equiv.apply_symm_apply]; rfl

@[local simp]
private theorem transposeHom_k (q : ℂ) : transposeHom q (k q) = MulOpposite.op (kInv q) := by
  rw [← liftEquiv_apply_k, transposeHom, Equiv.apply_symm_apply]; rfl

@[local simp]
private theorem transposeHom_kInv (q : ℂ) : transposeHom q (kInv q) = MulOpposite.op (k q) := by
  rw [← liftEquiv_apply_kInv, transposeHom, Equiv.apply_symm_apply]; rfl

private theorem opComm_comp_transposeHom (q : ℂ) :
    (AlgHom.opComm (transposeHom q)).comp (transposeHom q) = AlgHom.id ℂ (UqSl2 q) := by
  apply hom_ext <;> simp

private theorem transposeHom_comp_opComm (q : ℂ) :
    (transposeHom q).comp (AlgHom.opComm (transposeHom q)) = AlgHom.id ℂ (UqSl2 q)ᵐᵒᵖ := by
  ext x
  induction x using MulOpposite.rec' with | h x =>
  exact congrArg MulOpposite.op (DFunLike.congr_fun (opComm_comp_transposeHom q) x)

/-- The transpose anti-involution of `UqSl2 q`, packaged as a `ℂ`-algebra isomorphism onto the
opposite algebra `(UqSl2 q)ᵐᵒᵖ` fixing `E` and `F` while exchanging `K ↔ K⁻¹`. -/
noncomputable def transposeOp (q : ℂ) : UqSl2 q ≃ₐ[ℂ] (UqSl2 q)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (transposeHom q) (AlgHom.opComm (transposeHom q))
    (transposeHom_comp_opComm q) (opComm_comp_transposeHom q)

/-- The transpose anti-involution $\tau$ of `UqSl2 q` as a `ℂ`-linear equivalence, satisfying
$\tau(x y) = \tau(y) \tau(x)$, fixing `E` and `F`, and exchanging `K ↔ K⁻¹`. -/
noncomputable def transpose (q : ℂ) : UqSl2 q ≃ₗ[ℂ] UqSl2 q :=
  (transposeOp q).toLinearEquiv.trans (MulOpposite.opLinearEquiv ℂ).symm

/-- Defining expression of `transpose q` as `transposeOp q` followed by `unop`. -/
theorem transpose_def (q : ℂ) :
    transpose q = (transposeOp q).toLinearEquiv.trans (MulOpposite.opLinearEquiv ℂ).symm := (rfl)

variable {q : ℂ}

/-- Applying `transposeOp q` wraps `transpose q` in `MulOpposite.op`. -/
@[simp, grind =]
theorem transposeOp_apply (x : UqSl2 q) : transposeOp q x = MulOpposite.op (transpose q x) := (rfl)

/-- Applying `(transposeOp q).symm` to `MulOpposite.op x` yields `transpose q x`. -/
@[simp, grind =] theorem transposeOp_symm_op (x : UqSl2 q) :
    (transposeOp q).symm (MulOpposite.op x) = transpose q x := (rfl)

/-- Applying `(transposeOp q).symm` unwraps `MulOpposite.unop` and applies `transpose q`. -/
theorem transposeOp_symm_apply (x : (UqSl2 q)ᵐᵒᵖ) :
    (transposeOp q).symm x = transpose q x.unop := (rfl)

/-- The transpose anti-involution preserves `1`. -/
@[simp, grind =] theorem transpose_one : transpose q 1 = 1 :=
  congrArg MulOpposite.unop (map_one (transposeOp q))

/-- The transpose anti-involution fixes scalar multiples of `1`. -/
@[simp, grind =] theorem transpose_algebraMap (c : ℂ) :
    transpose q (algebraMap ℂ (UqSl2 q) c) = algebraMap ℂ (UqSl2 q) c :=
  congrArg MulOpposite.unop ((transposeOp q).commutes c)

/-- The transpose anti-involution fixes `E`. -/
@[simp, grind =] theorem transpose_e : transpose q (e q) = e q :=
  congrArg MulOpposite.unop (transposeHom_e q)

/-- The transpose anti-involution fixes `F`. -/
@[simp, grind =] theorem transpose_f : transpose q (f q) = f q :=
  congrArg MulOpposite.unop (transposeHom_f q)

/-- The transpose anti-involution sends `K` to `K⁻¹`. -/
@[simp, grind =] theorem transpose_k : transpose q (k q) = kInv q :=
  congrArg MulOpposite.unop (transposeHom_k q)

/-- The transpose anti-involution sends `K⁻¹` to `K`. -/
@[simp, grind =] theorem transpose_kInv : transpose q (kInv q) = k q :=
  congrArg MulOpposite.unop (transposeHom_kInv q)

/-- The transpose anti-involution reverses multiplication: $\tau(x y) = \tau(y) \tau(x)$. -/
theorem transpose_mul (x y : UqSl2 q) : transpose q (x * y) = transpose q y * transpose q x :=
  congrArg MulOpposite.unop (map_mul (transposeOp q) x y)

/-- The transpose anti-involution commutes with natural-number powers. -/
@[simp, grind =]
theorem transpose_pow (x : UqSl2 q) (n : ℕ) : transpose q (x ^ n) = transpose q x ^ n :=
  congrArg MulOpposite.unop (map_pow (transposeOp q) x n)

/-- The transpose anti-involution inverts every integer power of the Cartan unit `K`. -/
@[simp, grind =] theorem transpose_kUnit_zpow (b : ℤ) :
    transpose q ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) =
      ((kUnit q ^ (-b) : (UqSl2 q)ˣ) : UqSl2 q) := by
  induction b using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, val_kUnit, transpose_mul, transpose_k, ih,
      kInv_mul_kUnit_zpow, neg_add_rev, add_comm (-1 : ℤ), sub_eq_add_neg]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, val_inv_kUnit, transpose_mul, transpose_kInv, ih,
      k_mul_kUnit_zpow, neg_sub, sub_neg_eq_add, neg_neg, add_comm (1 : ℤ)]

/-- The transpose anti-involution is involutive: $\tau(\tau(x)) = x$. -/
@[simp, grind =] theorem transpose_transpose (x : UqSl2 q) : transpose q (transpose q x) = x :=
  (transposeOp q).left_inv x

/-- The inverse of `transpose q` as a linear equivalence is `transpose q` itself. -/
@[simp, grind =] theorem transpose_symm : (transpose q).symm = transpose q := by
  ext x
  rfl

/-- Composing `transpose q` with itself gives the identity linear equivalence. -/
@[simp, grind =] theorem transpose_trans_transpose :
    (transpose q).trans (transpose q) = LinearEquiv.refl ℂ (UqSl2 q) := by
  ext x
  exact transpose_transpose x

/-- The transpose anti-involution fixes the quantum Casimir element $\Omega$ for every `q : ℂ`. -/
@[simp, grind =] theorem transpose_casimir : transpose q (casimir q) = casimir q := by
  nth_rw 1 [casimir_def]
  simp only [map_add, transpose_mul, map_smul, transpose_f, transpose_e, transpose_k,
    transpose_kInv]
  rw [add_comm (q • kInv q), ← casimir_eq_e_mul_f]

/-- At a generic parameter `q`, the transpose anti-involution fixes every central element of
`UqSl2 q`. -/
theorem transpose_eq_self_of_mem_center (hq : IsGenericQuantumParameter q) {z : UqSl2 q}
    (hz : z ∈ Subalgebra.center ℂ (UqSl2 q)) : transpose q z = z := by
  have hle : Algebra.adjoin ℂ {casimir q} ≤ Subalgebra.center ℂ (UqSl2 q) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr casimir_mem_center)
  rw [center_eq_adjoin_casimir hq] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact transpose_casimir
  | algebraMap c => exact transpose_algebraMap c
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | mul a b ha_mem _ ha hb =>
    rw [transpose_mul, ha, hb, (Subalgebra.mem_center_iff.mp (hle ha_mem) b).symm]

end Transpose

/-! ### 3. The Cartan transpose anti-involution -/

section CartanTranspose

/-- The Cartan transpose anti-involution of `UqSl2 q`, packaged as a `ℂ`-algebra isomorphism onto
the opposite algebra `(UqSl2 q)ᵐᵒᵖ` swapping `E ↔ F` and fixing `K` and `K⁻¹`. -/
noncomputable def cartanTransposeOp (q : ℂ) : UqSl2 q ≃ₐ[ℂ] (UqSl2 q)ᵐᵒᵖ :=
  (chevalley q).trans (transposeOp q)

/-- The Cartan transpose anti-involution $\vartheta$ of `UqSl2 q` as a `ℂ`-linear equivalence,
satisfying $\vartheta(x y) = \vartheta(y) \vartheta(x)$, swapping `E ↔ F`, and fixing `K` and
`K⁻¹`. -/
noncomputable def cartanTranspose (q : ℂ) : UqSl2 q ≃ₗ[ℂ] UqSl2 q :=
  (cartanTransposeOp q).toLinearEquiv.trans (MulOpposite.opLinearEquiv ℂ).symm

/-- Defining expression of `cartanTransposeOp q` as `chevalley q` followed by `transposeOp q`. -/
theorem cartanTransposeOp_def (q : ℂ) :
    cartanTransposeOp q = (chevalley q).trans (transposeOp q) := (rfl)

/-- Defining expression of `cartanTranspose q` as `cartanTransposeOp q` followed by `unop`. -/
theorem cartanTranspose_def (q : ℂ) :
    cartanTranspose q =
      (cartanTransposeOp q).toLinearEquiv.trans (MulOpposite.opLinearEquiv ℂ).symm := (rfl)

variable {q : ℂ}

/-- Applying `cartanTransposeOp q` wraps `cartanTranspose q` in `MulOpposite.op`. -/
@[simp, grind =] theorem cartanTransposeOp_apply (x : UqSl2 q) :
    cartanTransposeOp q x = MulOpposite.op (cartanTranspose q x) := (rfl)

/-- The Cartan transpose equals the composition $\tau \circ \omega$. -/
theorem cartanTranspose_eq_transpose_chevalley (x : UqSl2 q) :
    cartanTranspose q x = transpose q (chevalley q x) := (rfl)

/-- The Cartan transpose preserves `1`. -/
@[simp, grind =] theorem cartanTranspose_one : cartanTranspose q 1 = 1 :=
  congrArg MulOpposite.unop (map_one (cartanTransposeOp q))

/-- The Cartan transpose fixes scalar multiples of `1`. -/
@[simp, grind =] theorem cartanTranspose_algebraMap (c : ℂ) :
    cartanTranspose q (algebraMap ℂ (UqSl2 q) c) = algebraMap ℂ (UqSl2 q) c :=
  congrArg MulOpposite.unop ((cartanTransposeOp q).commutes c)

/-- The Cartan transpose sends `E` to `F`. -/
@[simp, grind =] theorem cartanTranspose_e : cartanTranspose q (e q) = f q := by
  rw [cartanTranspose_eq_transpose_chevalley, chevalley_e, transpose_f]

/-- The Cartan transpose sends `F` to `E`. -/
@[simp, grind =] theorem cartanTranspose_f : cartanTranspose q (f q) = e q := by
  rw [cartanTranspose_eq_transpose_chevalley, chevalley_f, transpose_e]

/-- The Cartan transpose fixes `K`. -/
@[simp, grind =] theorem cartanTranspose_k : cartanTranspose q (k q) = k q := by
  rw [cartanTranspose_eq_transpose_chevalley, chevalley_k, transpose_kInv]

/-- The Cartan transpose fixes `K⁻¹`. -/
@[simp, grind =] theorem cartanTranspose_kInv : cartanTranspose q (kInv q) = kInv q := by
  rw [cartanTranspose_eq_transpose_chevalley, chevalley_kInv, transpose_k]

/-- The Cartan transpose reverses multiplication: $\vartheta(x y) = \vartheta(y) \vartheta(x)$. -/
theorem cartanTranspose_mul (x y : UqSl2 q) :
    cartanTranspose q (x * y) = cartanTranspose q y * cartanTranspose q x :=
  congrArg MulOpposite.unop (map_mul (cartanTransposeOp q) x y)

/-- The Cartan transpose commutes with natural-number powers. -/
@[simp, grind =] theorem cartanTranspose_pow (x : UqSl2 q) (n : ℕ) :
    cartanTranspose q (x ^ n) = cartanTranspose q x ^ n :=
  congrArg MulOpposite.unop (map_pow (cartanTransposeOp q) x n)

/-- The Cartan transpose fixes every integer power of the Cartan unit `K`. -/
@[simp, grind =] theorem cartanTranspose_kUnit_zpow (b : ℤ) :
    cartanTranspose q ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) =
      ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) := by
  rw [cartanTranspose_eq_transpose_chevalley, chevalley_kUnit_zpow, transpose_kUnit_zpow, neg_neg]

/-- The Cartan transpose also equals the reversed composition $\omega \circ \tau$. -/
theorem cartanTranspose_eq_chevalley_transpose (x : UqSl2 q) :
    cartanTranspose q x = chevalley q (transpose q x) := by
  induction x using UqSl2.induction with
  | algebraMap c => simp
  | generator g => cases g <;> simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul a b ha hb => rw [cartanTranspose_mul, transpose_mul, map_mul, ha, hb]

/-- Applying `(cartanTransposeOp q).symm` to `MulOpposite.op x` yields `cartanTranspose q x`. -/
@[simp, grind =] theorem cartanTransposeOp_symm_op (x : UqSl2 q) :
    (cartanTransposeOp q).symm (MulOpposite.op x) = cartanTranspose q x :=
  (cartanTranspose_eq_chevalley_transpose x).symm

/-- Applying `(cartanTransposeOp q).symm` unwraps `MulOpposite.unop` and applies
`cartanTranspose q`. -/
theorem cartanTransposeOp_symm_apply (x : (UqSl2 q)ᵐᵒᵖ) :
    (cartanTransposeOp q).symm x = cartanTranspose q x.unop :=
  cartanTransposeOp_symm_op x.unop

/-- The Cartan transpose is involutive: $\vartheta(\vartheta(x)) = x$. -/
@[simp, grind =] theorem cartanTranspose_cartanTranspose (x : UqSl2 q) :
    cartanTranspose q (cartanTranspose q x) = x := by
  rw [cartanTranspose_eq_transpose_chevalley (cartanTranspose q x),
    cartanTranspose_eq_chevalley_transpose x, chevalley_chevalley, transpose_transpose]

/-- The inverse of `cartanTranspose q` as a linear equivalence is `cartanTranspose q` itself. -/
@[simp, grind =] theorem cartanTranspose_symm : (cartanTranspose q).symm = cartanTranspose q := by
  ext x
  exact (cartanTranspose_eq_chevalley_transpose x).symm

/-- Composing `cartanTranspose q` with itself gives the identity linear equivalence. -/
@[simp, grind =] theorem cartanTranspose_trans_cartanTranspose :
    (cartanTranspose q).trans (cartanTranspose q) = LinearEquiv.refl ℂ (UqSl2 q) := by
  ext x
  exact cartanTranspose_cartanTranspose x

/-- On an ordered PBW-form monomial $F^a K^b E^c$, the Cartan transpose swaps the outer exponents
$(a, b, c) \mapsto (c, b, a)$ unconditionally for every `q : ℂ`. -/
theorem cartanTranspose_orderedMonomial (a : ℕ) (b : ℤ) (c : ℕ) :
    cartanTranspose q (f q ^ a * ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) * e q ^ c) =
      f q ^ c * ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) * e q ^ a := by
  rw [cartanTranspose_mul, cartanTranspose_mul, cartanTranspose_pow, cartanTranspose_pow,
    cartanTranspose_e, cartanTranspose_f, cartanTranspose_kUnit_zpow, ← mul_assoc]

/-- For nonzero `q`, the Cartan transpose permutes the PBW basis by swapping the outer exponents
$(a, b, c) \mapsto (c, b, a)$. -/
@[grind =] theorem cartanTranspose_pbwBasis [Fact (q ≠ 0)] (a : ℕ) (b : ℤ) (c : ℕ) :
    cartanTranspose q (pbwBasis q (a, b, c)) = pbwBasis q (c, b, a) := by
  rw [pbwBasis_apply, cartanTranspose_orderedMonomial, pbwBasis_apply]

/-- The Cartan transpose fixes the quantum Casimir element $\Omega$ for every `q : ℂ`. -/
@[simp, grind =] theorem cartanTranspose_casimir : cartanTranspose q (casimir q) = casimir q := by
  rw [cartanTranspose_eq_transpose_chevalley, chevalley_casimir, transpose_casimir]

/-- At a generic parameter `q`, the Cartan transpose fixes every central element of `UqSl2 q`. -/
theorem cartanTranspose_eq_self_of_mem_center (hq : IsGenericQuantumParameter q) {z : UqSl2 q}
    (hz : z ∈ Subalgebra.center ℂ (UqSl2 q)) : cartanTranspose q z = z := by
  rw [cartanTranspose_eq_transpose_chevalley, chevalley_eq_self_of_mem_center hq hz,
    transpose_eq_self_of_mem_center hq hz]

end CartanTranspose

/-! ### 4. The Klein four-group of spin-parity automorphisms -/

section SpinParity

private def spinParityTuple (q : ℂ) (p : ℤˣ × ℤˣ) : GeneratorTuple q (UqSl2 q) where
  e := ((p.1 * p.2 : ℤˣ) : ℂ) • e q
  f := ((p.2 : ℤˣ) : ℂ) • f q
  k := ((p.1 : ℤˣ) : ℂ) • k q
  kInv := ((p.1 : ℤˣ) : ℂ) • kInv q
  k_mul_kInv := by
    rw [smul_mul_smul_comm, k_mul_kInv, ← sq, Int.cast_units_sq, one_smul]
  kInv_mul_k := by
    rw [smul_mul_smul_comm, kInv_mul_k, ← sq, Int.cast_units_sq, one_smul]
  k_mul_e := by
    rw [smul_mul_smul_comm, k_mul_e, smul_mul_smul_comm, smul_comm, mul_comm ((p.1 : ℤˣ) : ℂ)]
  k_mul_f := by
    rw [smul_mul_smul_comm, k_mul_f, smul_mul_smul_comm, smul_comm, mul_comm ((p.1 : ℤˣ) : ℂ)]
  e_mul_f_sub_f_mul_e := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, Units.val_mul, Int.cast_mul,
      mul_assoc ((p.1 : ℤˣ) : ℂ), ← sq ((p.2 : ℤˣ) : ℂ), Int.cast_units_sq, mul_one,
      mul_comm ((p.2 : ℤˣ) : ℂ), mul_assoc ((p.1 : ℤˣ) : ℂ), ← sq ((p.2 : ℤˣ) : ℂ),
      Int.cast_units_sq, mul_one, ← smul_sub, e_mul_f_sub_f_mul_e, smul_comm, smul_sub]

private noncomputable def spinParityHom (q : ℂ) (p : ℤˣ × ℤˣ) : UqSl2 q →ₐ[ℂ] UqSl2 q :=
  liftEquiv.symm (spinParityTuple q p)

@[local simp] private theorem spinParityHom_e (q : ℂ) (p : ℤˣ × ℤˣ) :
    spinParityHom q p (e q) = ((p.1 * p.2 : ℤˣ) : ℂ) • e q := by
  rw [← liftEquiv_apply_e, spinParityHom, Equiv.apply_symm_apply]; rfl

@[local simp] private theorem spinParityHom_f (q : ℂ) (p : ℤˣ × ℤˣ) :
    spinParityHom q p (f q) = ((p.2 : ℤˣ) : ℂ) • f q := by
  rw [← liftEquiv_apply_f, spinParityHom, Equiv.apply_symm_apply]; rfl

@[local simp] private theorem spinParityHom_k (q : ℂ) (p : ℤˣ × ℤˣ) :
    spinParityHom q p (k q) = ((p.1 : ℤˣ) : ℂ) • k q := by
  rw [← liftEquiv_apply_k, spinParityHom, Equiv.apply_symm_apply]; rfl

@[local simp] private theorem spinParityHom_kInv (q : ℂ) (p : ℤˣ × ℤˣ) :
    spinParityHom q p (kInv q) = ((p.1 : ℤˣ) : ℂ) • kInv q := by
  rw [← liftEquiv_apply_kInv, spinParityHom, Equiv.apply_symm_apply]; rfl

private theorem spinParityHom_one (q : ℂ) : spinParityHom q 1 = AlgHom.id ℂ (UqSl2 q) := by
  apply hom_ext <;> simp

private theorem spinParityHom_mul (q : ℂ) (p r : ℤˣ × ℤˣ) :
    spinParityHom q (p * r) = (spinParityHom q p).comp (spinParityHom q r) := by
  apply hom_ext <;>
    simp only [AlgHom.comp_apply, spinParityHom_e, spinParityHom_f, spinParityHom_k, map_smul,
      smul_smul, Prod.fst_mul, Prod.snd_mul, Units.val_mul, Int.cast_mul] <;>
    (congr 1; ring)

private theorem spinParityHom_comp_self (q : ℂ) (p : ℤˣ × ℤˣ) :
    (spinParityHom q p).comp (spinParityHom q p) = AlgHom.id ℂ (UqSl2 q) := by
  rw [← spinParityHom_mul, ← spinParityHom_one q]
  congr 1
  ext <;> simp [Int.units_mul_self]

/-- The Klein four-group homomorphism `ℤˣ × ℤˣ →* (UqSl2 q ≃ₐ[ℂ] UqSl2 q)` sending
$(\varepsilon_1, \varepsilon_2)$ to the spin-parity automorphism $\varsigma_{\varepsilon_1,
\varepsilon_2}$ acting by $E \mapsto \varepsilon_1 \varepsilon_2 E$, $F \mapsto \varepsilon_2 F$,
$K \mapsto \varepsilon_1 K$, and $K^{-1} \mapsto \varepsilon_1 K^{-1}$. -/
noncomputable def spinParity (q : ℂ) : ℤˣ × ℤˣ →* (UqSl2 q ≃ₐ[ℂ] UqSl2 q) where
  toFun p := AlgEquiv.ofAlgHom (spinParityHom q p) (spinParityHom q p)
    (spinParityHom_comp_self q p) (spinParityHom_comp_self q p)
  map_one' := AlgEquiv.coe_toAlgHom_injective (spinParityHom_one q)
  map_mul' p r := AlgEquiv.coe_toAlgHom_injective (spinParityHom_mul q p r)

variable {q : ℂ}

/-- The spin-parity automorphism for `p` scales `E` by `p.1 * p.2`. -/
@[simp, grind =] theorem spinParity_e (p : ℤˣ × ℤˣ) :
    spinParity q p (e q) = ((p.1 * p.2 : ℤˣ) : ℂ) • e q := spinParityHom_e q p

/-- The spin-parity automorphism for `p` scales `F` by `p.2`. -/
@[simp, grind =] theorem spinParity_f (p : ℤˣ × ℤˣ) :
    spinParity q p (f q) = ((p.2 : ℤˣ) : ℂ) • f q := spinParityHom_f q p

/-- The spin-parity automorphism for `p` scales `K` by `p.1`. -/
@[simp, grind =] theorem spinParity_k (p : ℤˣ × ℤˣ) :
    spinParity q p (k q) = ((p.1 : ℤˣ) : ℂ) • k q := spinParityHom_k q p

/-- The spin-parity automorphism for `p` scales `K⁻¹` by `p.1`. -/
@[simp, grind =] theorem spinParity_kInv (p : ℤˣ × ℤˣ) :
    spinParity q p (kInv q) = ((p.1 : ℤˣ) : ℂ) • kInv q := spinParityHom_kInv q p

/-- The spin-parity automorphism for `p` scales $K^b$ by $\varepsilon_1^b$ for every `b : ℤ`. -/
@[simp, grind =] theorem spinParity_kUnit_zpow (p : ℤˣ × ℤˣ) (b : ℤ) :
    spinParity q p ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) =
      ((p.1 : ℤˣ) : ℂ) ^ b • ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) := by
  induction b using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, val_kUnit, map_mul, ih, spinParity_k, smul_mul_smul_comm,
      zpow_add_one₀ (Int.cast_ne_zero.mpr p.1.ne_zero)]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, val_inv_kUnit, map_mul, ih, spinParity_kInv,
      smul_mul_smul_comm, zpow_sub_one₀ (Int.cast_ne_zero.mpr p.1.ne_zero),
      inv_eq_of_mul_eq_one_right (by rw [← sq, Int.cast_units_sq])]

/-- Evaluating the trivial spin-parity `(1, 1)` gives the identity elementwise. -/
@[grind =] theorem spinParity_one_apply (x : UqSl2 q) : spinParity q 1 x = x := by
  rw [map_one, AlgEquiv.one_apply]

/-- Multiplying spin-parity parameters composes the corresponding automorphisms elementwise. -/
theorem spinParity_mul_apply (p r : ℤˣ × ℤˣ) (x : UqSl2 q) :
    spinParity q (p * r) x = spinParity q p (spinParity q r x) := by
  rw [map_mul, AlgEquiv.mul_apply]

/-- Every spin-parity automorphism is involutive. -/
@[simp, grind =] theorem spinParity_spinParity (p : ℤˣ × ℤˣ) (x : UqSl2 q) :
    spinParity q p (spinParity q p x) = x := (spinParity q p).left_inv x

/-- The inverse of `spinParity q p` is `spinParity q p` itself. -/
@[simp, grind =] theorem spinParity_symm (p : ℤˣ × ℤˣ) : (spinParity q p).symm = spinParity q p :=
  (rfl)

/-- Composing `spinParity q p` with itself gives the identity algebra equivalence. -/
@[simp, grind =] theorem spinParity_trans_spinParity (p : ℤˣ × ℤˣ) :
    (spinParity q p).trans (spinParity q p) = AlgEquiv.refl := by
  ext x
  exact spinParity_spinParity p x

/-- On an ordered monomial $F^a K^b E^c$, the spin-parity automorphism for `p = (ε₁, ε₂)` acts by
the scalar $\varepsilon_1^{b + c} \varepsilon_2^{a + c}$ unconditionally for every `q : ℂ`. -/
theorem spinParity_orderedMonomial (p : ℤˣ × ℤˣ) (a : ℕ) (b : ℤ) (c : ℕ) :
    spinParity q p (f q ^ a * ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) * e q ^ c) =
      (((p.1 : ℤˣ) : ℂ) ^ (b + c) * ((p.2 : ℤˣ) : ℂ) ^ (a + c)) •
        (f q ^ a * ((kUnit q ^ b : (UqSl2 q)ˣ) : UqSl2 q) * e q ^ c) := by
  rw [map_mul, map_mul, map_pow, map_pow, spinParity_f, spinParity_kUnit_zpow, spinParity_e,
    smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm]
  congr 1
  rw [Units.val_mul, Int.cast_mul, mul_pow, zpow_add₀ (Int.cast_ne_zero.mpr p.1.ne_zero),
    zpow_natCast, pow_add]
  ring

/-- For nonzero `q`, the spin-parity automorphism for `p = (ε₁, ε₂)` scales the PBW basis vector
`pbwBasis q (a, b, c)` by $\varepsilon_1^{b + c} \varepsilon_2^{a + c}$. -/
@[grind =] theorem spinParity_pbwBasis [Fact (q ≠ 0)] (p : ℤˣ × ℤˣ) (a : ℕ) (b : ℤ) (c : ℕ) :
    spinParity q p (pbwBasis q (a, b, c)) =
      (((p.1 : ℤˣ) : ℂ) ^ (b + c) * ((p.2 : ℤˣ) : ℂ) ^ (a + c)) • pbwBasis q (a, b, c) := by
  rw [pbwBasis_apply, spinParity_orderedMonomial]

/-- The spin-parity automorphism for `p = (ε₁, ε₂)` scales the quantum Casimir element $\Omega$ by
$\varepsilon_1$ for every `q : ℂ`. -/
@[simp, grind =] theorem spinParity_casimir (p : ℤˣ × ℤˣ) :
    spinParity q p (casimir q) = ((p.1 : ℤˣ) : ℂ) • casimir q := by
  have hp : ((p.2 : ℤˣ) : ℂ) * ((p.1 * p.2 : ℤˣ) : ℂ) = ((p.1 : ℤˣ) : ℂ) := by
    rw [Units.val_mul, Int.cast_mul, mul_left_comm, ← sq, Int.cast_units_sq, mul_one]
  rw [casimir_def, map_add, map_mul, spinParity_f, spinParity_e, smul_mul_smul_comm, hp, map_smul,
    map_add, map_smul, map_smul, spinParity_k, spinParity_kInv, smul_comm q, smul_comm q⁻¹,
    ← smul_add, smul_comm ((q - q⁻¹) ^ 2)⁻¹, ← smul_add]

end SpinParity

/-! ### 5. Cartan-unit and generator-power identities -/

section UnitPowers

variable {q : ℂ}

/-- Coercing a natural-cast integer power of `kUnit q` yields the natural power `k q ^ r`. -/
theorem kUnit_zpow_natCast (r : ℕ) :
    ((kUnit q ^ (r : ℤ) : (UqSl2 q)ˣ) : UqSl2 q) = k q ^ r := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, val_kUnit]

/-- Coercing a negated natural-cast integer power of `kUnit q` yields `kInv q ^ r`. -/
theorem kUnit_zpow_neg_natCast (r : ℕ) :
    ((kUnit q ^ (-(r : ℤ)) : (UqSl2 q)ˣ) : UqSl2 q) = kInv q ^ r := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, val_inv_kUnit]

/-- Commuting a natural power of `K` past `E` unconditionally for every `q : ℂ`. -/
theorem k_pow_mul_e (r : ℕ) :
    k q ^ r * e q = (q ^ 2) ^ r • (e q * k q ^ r) := by
  have h : SemiconjBy (e q) (q ^ 2 • k q) (k q) := by
    rw [SemiconjBy, mul_smul_comm, k_mul_e]
  simpa only [smul_pow, mul_smul_comm] using (h.pow_right r).eq.symm

/-- Commuting a natural power of `K` past `F` unconditionally for every `q : ℂ`. -/
theorem k_pow_mul_f (r : ℕ) :
    k q ^ r * f q = (q⁻¹ ^ 2) ^ r • (f q * k q ^ r) := by
  have h : SemiconjBy (f q) (q⁻¹ ^ 2 • k q) (k q) := by
    rw [SemiconjBy, mul_smul_comm, k_mul_f]
  simpa only [smul_pow, mul_smul_comm] using (h.pow_right r).eq.symm

end UnitPowers

/-! ### 6. Concrete non-vacuity and non-triviality witnesses -/

section Witnesses

/-- Scoped to `TauCeti.UqSl2`, the parameter `2 : ℂ` is nonzero, making the Hopf and PBW
structures on `UqSl2 (2 : ℂ)` available directly by typeclass inference within `TauCeti.UqSl2`. -/
scoped instance instFactTwoNeZero : Fact ((2 : ℂ) ≠ 0) := ⟨two_ne_zero⟩

/-- The complex parameter `2 : ℂ` is a generic quantum parameter ($2 \ne 0$ and $2^n \ne 1$ for
every positive natural number $n$). -/
theorem isGenericQuantumParameter_two : IsGenericQuantumParameter (2 : ℂ) := by
  rw [isGenericQuantumParameter_iff]
  refine ⟨two_ne_zero, fun n hn h ↦ ?_⟩
  have hnat : 2 ^ n = 1 := by exact_mod_cast h
  have hlt : 1 < 2 ^ n := Nat.one_lt_pow hn.ne' (by decide)
  omega

/-- For every nonzero parameter `q : ℂ`, the quantum Casimir element `casimir q` is nonzero. -/
theorem casimir_ne_zero {q : ℂ} [Fact (q ≠ 0)] : casimir q ≠ 0 := transcendental_casimir.ne_zero

/-- Concrete nonvanishing witness: the Casimir element of `UqSl2 (2 : ℂ)` is nonzero. -/
theorem casimir_two_ne_zero : casimir (2 : ℂ) ≠ 0 := casimir_ne_zero

/-- Concrete non-triviality witness: on the nontrivial algebra `UqSl2 (2 : ℂ)`, the Chevalley
involution moves the raising generator `e 2`. -/
theorem chevalley_two_e_ne_e : chevalley (2 : ℂ) (e 2) ≠ e 2 := by
  rw [chevalley_e]
  have hf : pbwBasis (2 : ℂ) (1, 0, 0) = f 2 := by simp
  have he : pbwBasis (2 : ℂ) (0, 0, 1) = e 2 := by simp
  rw [← hf, ← he]
  intro h
  have hinj := (pbwBasis (2 : ℂ)).injective h
  simp at hinj

/-- Concrete non-triviality witness: on `UqSl2 (2 : ℂ)`, the Cartan transpose moves the PBW basis
element `pbwBasis 2 (1, 0, 0)`. -/
theorem cartanTranspose_two_pbwBasis_ne :
    cartanTranspose (2 : ℂ) (pbwBasis 2 (1, 0, 0)) ≠ pbwBasis 2 (1, 0, 0) := by
  rw [cartanTranspose_pbwBasis]
  intro h
  have hinj := (pbwBasis (2 : ℂ)).injective h
  simp at hinj

/-- Concrete non-triviality witness: the spin-parity automorphism `(-1, 1)` negates (and hence
moves) the Casimir element on `UqSl2 (2 : ℂ)`. -/
theorem spinParity_two_casimir_ne :
    spinParity (2 : ℂ) (-1, 1) (casimir 2) ≠ casimir 2 := by
  rw [spinParity_casimir]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul]
  intro h
  have h2 : (2 : ℂ) • casimir (2 : ℂ) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h.symm
  exact casimir_two_ne_zero ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

end Witnesses

end TauCeti.UqSl2
