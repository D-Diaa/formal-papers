/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Basic
public import TauCeti.QuantumGroups.UqSl2.Basic

import PaperLib.Algebra.QuantumGroup.UqSl2.Symmetry.Algebra
import Mathlib.Algebra.Polynomial.Basis
import TauCeti.QuantumGroups.UqSl2.Commutator

/-!
# Root-of-Unity Centrality and the De Concini--Kac Frobenius Subalgebra of $U_q(\mathfrak{sl}_2)$

This module establishes the five-way root-of-unity centrality equivalence for `ℓ`-th powers of the
generators of `TauCeti.UqSl2 q`, constructs the De Concini--Kac Frobenius central subalgebra
`frobeniusCenter q ℓ`, identifies it as a `ℂ`-algebra with the polynomial-Laurent tensor algebra
`ℂ[X] ⊗[ℂ] (ℂ[T;T⁻¹] ⊗[ℂ] ℂ[X])`, and proves that `UqSl2 q` is a free module of finite rank
`ℓ ^ 3` over `frobeniusCenter q ℓ`.

## Main declarations

* `TauCeti.UqSl2.pow_mem_center_tfae`, `TauCeti.UqSl2.k_pow_mem_center_iff`,
  `TauCeti.UqSl2.e_pow_mem_center_iff`, `TauCeti.UqSl2.f_pow_mem_center_iff`,
  `TauCeti.UqSl2.kInv_pow_mem_center_iff`,
  `TauCeti.UqSl2.kInv_pow_mem_center_of_pow_two_mul_eq_one`,
  `TauCeti.UqSl2.kUnit_zpow_mul_mem_center`: five-way root-of-unity centrality equivalence and
  corollaries.
* `TauCeti.UqSl2.frobeniusCenter`, `TauCeti.UqSl2.frobeniusCenter_le_center`,
  `TauCeti.UqSl2.commRingFrobeniusCenter`, `TauCeti.UqSl2.frobeniusCenterAlgEquiv`,
  `TauCeti.UqSl2.frobeniusCenterBasis`, `TauCeti.UqSl2.frobeniusModuleBasis`,
  `TauCeti.UqSl2.free_uqSl2_over_frobeniusCenter`,
  `TauCeti.UqSl2.finite_uqSl2_over_frobeniusCenter`,
  `TauCeti.UqSl2.rank_uqSl2_over_frobeniusCenter`,
  `TauCeti.UqSl2.finrank_uqSl2_over_frobeniusCenter`: Frobenius central subalgebra $Z_0(q, \ell)$,
  polynomial-Laurent algebra isomorphism, and rank-`ℓ^3` freeness of `UqSl2 q`.
-/

public noncomputable section

open scoped TensorProduct
open Polynomial LaurentPolynomial Module

namespace TauCeti.UqSl2

/-! ### 1. Root-of-unity centrality equivalence -/

section Centrality

variable {q : ℂ}

private lemma chevalley_mem_center_iff {x : UqSl2 q} :
    chevalley q x ∈ Subalgebra.center ℂ (UqSl2 q) ↔ x ∈ Subalgebra.center ℂ (UqSl2 q) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩ <;>
  · rw [Subalgebra.mem_center_iff] at hx ⊢
    intro a
    simpa only [map_mul, chevalley_chevalley] using
      congrArg (chevalley q) (hx (chevalley q a))

/-- Whenever `q ^ (2 * ℓ) = 1`, the power `K ^ ℓ` lies in the center of `UqSl2 q`. -/
theorem k_pow_mem_center_of_pow_two_mul_eq_one {ℓ : ℕ} (hqℓ : q ^ (2 * ℓ) = 1) :
    k q ^ ℓ ∈ Subalgebra.center ℂ (UqSl2 q) := by
  have hsq : (q ^ 2) ^ ℓ = 1 := by rw [← pow_mul, hqℓ]
  have hinv : (q⁻¹ ^ 2) ^ ℓ = 1 := by rw [inv_pow, inv_pow, ← pow_mul, hqℓ, inv_one]
  rw [Subalgebra.mem_center_iff]
  refine commute_of_commute_generators ?_ ?_ ((Commute.refl (k q)).pow_right ℓ)
  · exact (by rw [Commute, SemiconjBy, k_pow_mul_e, hsq, one_smul] : Commute (k q ^ ℓ) (e q)).symm
  · exact (by
      rw [Commute, SemiconjBy, k_pow_mul_f, hinv, one_smul] : Commute (k q ^ ℓ) (f q)).symm

/-- Whenever `q ^ (2 * ℓ) = 1`, the inverse power `K⁻¹ ^ ℓ` lies in the center of `UqSl2 q`. -/
theorem kInv_pow_mem_center_of_pow_two_mul_eq_one {ℓ : ℕ} (hqℓ : q ^ (2 * ℓ) = 1) :
    kInv q ^ ℓ ∈ Subalgebra.center ℂ (UqSl2 q) := by
  have h : chevalley q (k q ^ ℓ) = kInv q ^ ℓ := by rw [map_pow, chevalley_k]
  exact h ▸ chevalley_mem_center_iff.mpr (k_pow_mem_center_of_pow_two_mul_eq_one hqℓ)

/-- Whenever `q ^ (2 * ℓ) = 1`, every integer multiple power `K ^ (ℓ * b)` of the Cartan unit
lies in the center of `UqSl2 q`. -/
theorem kUnit_zpow_mul_mem_center {ℓ : ℕ} (hqℓ : q ^ (2 * ℓ) = 1) (b : ℤ) :
    ((kUnit q ^ ((ℓ : ℤ) * b) : (UqSl2 q)ˣ) : UqSl2 q) ∈ Subalgebra.center ℂ (UqSl2 q) := by
  have hk : ((kUnit q ^ ℓ : (UqSl2 q)ˣ) : UqSl2 q) ∈ Subalgebra.center ℂ (UqSl2 q) := by
    simpa only [Units.val_pow_eq_pow_val, val_kUnit] using
      k_pow_mem_center_of_pow_two_mul_eq_one hqℓ
  rw [Subalgebra.mem_center_iff] at hk ⊢
  exact fun a ↦ by rw [zpow_mul, zpow_natCast]; exact Commute.units_zpow_right (hk a) b

/-- **Five-way root-of-unity centrality equivalence.** For `q : ℂ` with `q - q⁻¹ ≠ 0` and any
`ℓ : ℕ`, the conditions `q ^ (2 * ℓ) = 1`, `[ℓ]_q = 0`, `K ^ ℓ ∈ Z(UqSl2 q)`,
`E ^ ℓ ∈ Z(UqSl2 q)`, and `F ^ ℓ ∈ Z(UqSl2 q)` are pairwise equivalent. -/
theorem pow_mem_center_tfae (hq : q - q⁻¹ ≠ 0) (ℓ : ℕ) :
    List.TFAE [
      q ^ (2 * ℓ) = 1,
      quantumInteger q ℓ = 0,
      k q ^ ℓ ∈ Subalgebra.center ℂ (UqSl2 q),
      e q ^ ℓ ∈ Subalgebra.center ℂ (UqSl2 q),
      f q ^ ℓ ∈ Subalgebra.center ℂ (UqSl2 q) ] := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  let : Fact (q ≠ 0) := ⟨hq0⟩
  tfae_have 1 ↔ 2 := by rw [quantumInteger_eq_zero_iff hq0 (ℓ : ℤ)]; exact_mod_cast Iff.rfl
  tfae_have 1 → 3 := k_pow_mem_center_of_pow_two_mul_eq_one
  tfae_have 3 → 1 := fun hk ↦ by
    have hcomm : e q * k q ^ ℓ = k q ^ ℓ * e q := Subalgebra.mem_center_iff.mp hk (e q)
    have hpbw : pbwBasis q (0, (ℓ : ℤ), 1) = k q ^ ℓ * e q := by
      rw [pbwBasis_apply, pow_zero, one_mul, pow_one, kUnit_zpow_natCast]
    have hrel : (q ^ (2 * ℓ) - 1) • pbwBasis q (0, (ℓ : ℤ), 1) = 0 := by
      rw [sub_smul, one_smul, hpbw, pow_mul, ← hcomm, ← k_pow_mul_e, hcomm, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hrel).resolve_right ((pbwBasis q).ne_zero _))
  tfae_have 2 → 5 := fun hqInt ↦ by
    have hqℓ : q ^ (2 * ℓ) = 1 := by
      exact_mod_cast (quantumInteger_eq_zero_iff hq0 (ℓ : ℤ)).mp hqInt
    have hinv : (q⁻¹ ^ 2) ^ ℓ = 1 := by rw [inv_pow, inv_pow, ← pow_mul, hqℓ, inv_one]
    rw [Subalgebra.mem_center_iff]
    refine commute_of_commute_generators ?_ ((Commute.refl (f q)).pow_right ℓ) ?_
    · rw [Commute, SemiconjBy, e_mul_f_pow ℓ, hqInt, zero_mul, zero_smul, add_zero]
    · rw [Commute, SemiconjBy, k_mul_f_pow, hinv, one_smul]
  tfae_have 5 → 1 := fun hf ↦ by
    have hcomm : k q * f q ^ ℓ = f q ^ ℓ * k q := Subalgebra.mem_center_iff.mp hf (k q)
    have hpbw : pbwBasis q (ℓ, 1, 0) = f q ^ ℓ * k q := by
      rw [pbwBasis_apply, pow_zero, mul_one, zpow_one, val_kUnit]
    have hrel : ((q⁻¹ ^ 2) ^ ℓ - 1) • pbwBasis q (ℓ, 1, 0) = 0 := by
      rw [sub_smul, one_smul, hpbw, ← k_mul_f_pow, hcomm, sub_self]
    have hinv1 : (q⁻¹ ^ 2) ^ ℓ = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hrel).resolve_right ((pbwBasis q).ne_zero _))
    rwa [inv_pow, inv_pow, ← pow_mul, inv_eq_one] at hinv1
  tfae_have 4 ↔ 5 := by
    have hchev : chevalley q (f q ^ ℓ) = e q ^ ℓ := by rw [map_pow, chevalley_f]
    rw [← hchev, chevalley_mem_center_iff]
  tfae_finish

/-- For `q - q⁻¹ ≠ 0`, the natural-index quantum integer `[ℓ]_q` vanishes iff `q ^ (2 * ℓ) = 1`. -/
theorem quantumInteger_natCast_eq_zero_iff (hq : q - q⁻¹ ≠ 0) (ℓ : ℕ) :
    quantumInteger q ℓ = 0 ↔ q ^ (2 * ℓ) = 1 := (pow_mem_center_tfae hq ℓ).out 2 1

/-- For `q - q⁻¹ ≠ 0`, `K ^ ℓ` lies in the center of `UqSl2 q` iff `q ^ (2 * ℓ) = 1`. -/
theorem k_pow_mem_center_iff (hq : q - q⁻¹ ≠ 0) (ℓ : ℕ) :
    k q ^ ℓ ∈ Subalgebra.center ℂ (UqSl2 q) ↔ q ^ (2 * ℓ) = 1 := (pow_mem_center_tfae hq ℓ).out 3 1

/-- For `q - q⁻¹ ≠ 0`, `E ^ ℓ` lies in the center of `UqSl2 q` iff `q ^ (2 * ℓ) = 1`. -/
theorem e_pow_mem_center_iff (hq : q - q⁻¹ ≠ 0) (ℓ : ℕ) :
    e q ^ ℓ ∈ Subalgebra.center ℂ (UqSl2 q) ↔ q ^ (2 * ℓ) = 1 := (pow_mem_center_tfae hq ℓ).out 4 1

/-- For `q - q⁻¹ ≠ 0`, `F ^ ℓ` lies in the center of `UqSl2 q` iff `q ^ (2 * ℓ) = 1`. -/
theorem f_pow_mem_center_iff (hq : q - q⁻¹ ≠ 0) (ℓ : ℕ) :
    f q ^ ℓ ∈ Subalgebra.center ℂ (UqSl2 q) ↔ q ^ (2 * ℓ) = 1 := (pow_mem_center_tfae hq ℓ).out 5 1

/-- For `q - q⁻¹ ≠ 0`, `K⁻¹ ^ ℓ` lies in the center of `UqSl2 q` iff `q ^ (2 * ℓ) = 1`. -/
theorem kInv_pow_mem_center_iff (hq : q - q⁻¹ ≠ 0) (ℓ : ℕ) :
    kInv q ^ ℓ ∈ Subalgebra.center ℂ (UqSl2 q) ↔ q ^ (2 * ℓ) = 1 := by
  have h : chevalley q (k q ^ ℓ) = kInv q ^ ℓ := by rw [map_pow, chevalley_k]
  rw [← h, chevalley_mem_center_iff, k_pow_mem_center_iff hq ℓ]

end Centrality

/-! ### 2. Frobenius subalgebra $Z_0(q, \ell)$ and free module of rank $\ell^3$ -/

section FrobeniusCenter

/-- The De Concini--Kac Frobenius subalgebra $Z_0(q, \ell) \subseteq U_q(\mathfrak{sl}_2)$,
generated as a `ℂ`-subalgebra by `{E^ℓ, F^ℓ, K^ℓ, K⁻ℓ}`. -/
def frobeniusCenter (q : ℂ) (ℓ : ℕ) : Subalgebra ℂ (UqSl2 q) :=
  Algebra.adjoin ℂ {e q ^ ℓ, f q ^ ℓ, k q ^ ℓ, kInv q ^ ℓ}

/-- Explicit unfolding of `frobeniusCenter` as the `ℂ`-subalgebra generated by
`{E^ℓ, F^ℓ, K^ℓ, K⁻ℓ}`. -/
theorem frobeniusCenter_def (q : ℂ) (ℓ : ℕ) :
    frobeniusCenter q ℓ = Algebra.adjoin ℂ {e q ^ ℓ, f q ^ ℓ, k q ^ ℓ, kInv q ^ ℓ} := (rfl)

variable {q : ℂ} {ℓ : ℕ}

/-- The generator power `E ^ ℓ` belongs to `frobeniusCenter q ℓ`. -/
@[simp] theorem e_pow_mem_frobeniusCenter : e q ^ ℓ ∈ frobeniusCenter q ℓ :=
  Algebra.subset_adjoin (by simp)

/-- The generator power `F ^ ℓ` belongs to `frobeniusCenter q ℓ`. -/
@[simp] theorem f_pow_mem_frobeniusCenter : f q ^ ℓ ∈ frobeniusCenter q ℓ :=
  Algebra.subset_adjoin (by simp)

/-- The Cartan generator power `K ^ ℓ` belongs to `frobeniusCenter q ℓ`. -/
@[simp] theorem k_pow_mem_frobeniusCenter : k q ^ ℓ ∈ frobeniusCenter q ℓ :=
  Algebra.subset_adjoin (by simp)

/-- The inverse Cartan generator power `K⁻¹ ^ ℓ` belongs to `frobeniusCenter q ℓ`. -/
@[simp] theorem kInv_pow_mem_frobeniusCenter : kInv q ^ ℓ ∈ frobeniusCenter q ℓ :=
  Algebra.subset_adjoin (by simp)

/-- `frobeniusCenter q ℓ` is contained in a subalgebra `S` whenever the four `ℓ`-th power
generators belong to `S`. -/
theorem frobeniusCenter_le {S : Subalgebra ℂ (UqSl2 q)}
    (he : e q ^ ℓ ∈ S) (hf : f q ^ ℓ ∈ S) (hk : k q ^ ℓ ∈ S) (hkInv : kInv q ^ ℓ ∈ S) :
    frobeniusCenter q ℓ ≤ S := by
  rw [frobeniusCenter_def]
  refine Algebra.adjoin_le ?_
  rintro x (rfl | rfl | rfl | rfl)
  exacts [he, hf, hk, hkInv]

/-- Induction principle for membership in `frobeniusCenter q ℓ`. -/
@[elab_as_elim]
theorem frobeniusCenter_induction {motive : (x : UqSl2 q) → x ∈ frobeniusCenter q ℓ → Prop}
    (he : motive (e q ^ ℓ) e_pow_mem_frobeniusCenter)
    (hf : motive (f q ^ ℓ) f_pow_mem_frobeniusCenter)
    (hk : motive (k q ^ ℓ) k_pow_mem_frobeniusCenter)
    (hkInv : motive (kInv q ^ ℓ) kInv_pow_mem_frobeniusCenter)
    (algebraMap : ∀ c : ℂ, motive (algebraMap ℂ (UqSl2 q) c) (Subalgebra.algebraMap_mem _ c))
    (add : ∀ x y hx hy, motive x hx → motive y hy → motive (x + y) (add_mem hx hy))
    (mul : ∀ x y hx hy, motive x hx → motive y hy → motive (x * y) (mul_mem hx hy))
    {x : UqSl2 q} (hx : x ∈ frobeniusCenter q ℓ) : motive x hx := by
  refine Algebra.adjoin_induction ?_ algebraMap add mul hx
  rintro s (rfl | rfl | rfl | rfl)
  exacts [he, hf, hk, hkInv]

/-- Two `ℂ`-algebra homomorphisms out of `frobeniusCenter q ℓ` are equal when they agree on the
four `ℓ`-th power generators. -/
@[ext]
theorem frobeniusCenter_algHom_ext {A : Type*} [Semiring A] [Algebra ℂ A]
    {φ ψ : frobeniusCenter q ℓ →ₐ[ℂ] A}
    (he : φ ⟨e q ^ ℓ, e_pow_mem_frobeniusCenter⟩ = ψ ⟨e q ^ ℓ, e_pow_mem_frobeniusCenter⟩)
    (hf : φ ⟨f q ^ ℓ, f_pow_mem_frobeniusCenter⟩ = ψ ⟨f q ^ ℓ, f_pow_mem_frobeniusCenter⟩)
    (hk : φ ⟨k q ^ ℓ, k_pow_mem_frobeniusCenter⟩ = ψ ⟨k q ^ ℓ, k_pow_mem_frobeniusCenter⟩)
    (hkInv : φ ⟨kInv q ^ ℓ, kInv_pow_mem_frobeniusCenter⟩ =
      ψ ⟨kInv q ^ ℓ, kInv_pow_mem_frobeniusCenter⟩) : φ = ψ := by
  apply AlgHom.ext
  rintro ⟨x, hx⟩
  induction hx using frobeniusCenter_induction with
  | he => exact he
  | hf => exact hf
  | hk => exact hk
  | hkInv => exact hkInv
  | algebraMap c => exact (φ.commutes c).trans (ψ.commutes c).symm
  | add a b ha_m hb_m ha hb =>
    exact (map_add φ ⟨a, ha_m⟩ ⟨b, hb_m⟩).trans
      ((congrArg₂ (· + ·) ha hb).trans (map_add ψ ⟨a, ha_m⟩ ⟨b, hb_m⟩).symm)
  | mul a b ha_m hb_m ha hb =>
    exact (map_mul φ ⟨a, ha_m⟩ ⟨b, hb_m⟩).trans
      ((congrArg₂ (· * ·) ha hb).trans (map_mul ψ ⟨a, ha_m⟩ ⟨b, hb_m⟩).symm)

/-- The Cartan power `K ^ ℓ` packaged as a unit of `frobeniusCenter q ℓ`. -/
def frobeniusCartanUnit (q : ℂ) (ℓ : ℕ) : (frobeniusCenter q ℓ)ˣ where
  val := ⟨k q ^ ℓ, k_pow_mem_frobeniusCenter⟩
  inv := ⟨kInv q ^ ℓ, kInv_pow_mem_frobeniusCenter⟩
  val_inv := Subtype.ext <| by
    have hc : Commute (k q) (kInv q) := by simpa using (kUnit q).commute_coe_inv
    rw [Subalgebra.coe_mul, ← hc.mul_pow, k_mul_kInv, one_pow, OneMemClass.coe_one]
  inv_val := Subtype.ext <| by
    have hc : Commute (kInv q) (k q) := by simpa using (kUnit q).commute_inv_coe
    rw [Subalgebra.coe_mul, ← hc.mul_pow, kInv_mul_k, one_pow, OneMemClass.coe_one]

/-- Coercing `frobeniusCartanUnit q ℓ` to `UqSl2 q` gives `K ^ ℓ`. -/
@[simp] theorem coe_frobeniusCartanUnit :
    ((frobeniusCartanUnit q ℓ : frobeniusCenter q ℓ) : UqSl2 q) = k q ^ ℓ := (rfl)

/-- Coercing `(frobeniusCartanUnit q ℓ)⁻¹` to `UqSl2 q` gives `K⁻¹ ^ ℓ`. -/
@[simp] theorem coe_frobeniusCartanUnit_inv :
    ((((frobeniusCartanUnit q ℓ)⁻¹ : (frobeniusCenter q ℓ)ˣ) : frobeniusCenter q ℓ) : UqSl2 q) =
      kInv q ^ ℓ := (rfl)

/-- Mapping `frobeniusCartanUnit q ℓ` along the subalgebra inclusion into `UqSl2 q` yields
`kUnit q ^ ℓ`. -/
@[simp] theorem map_val_frobeniusCartanUnit :
    Units.map ((frobeniusCenter q ℓ).val : frobeniusCenter q ℓ →* UqSl2 q)
      (frobeniusCartanUnit q ℓ) = kUnit q ^ ℓ := by ext; simp [frobeniusCartanUnit]

/-- Every integer multiple power `K ^ (ℓ * b)` belongs to `frobeniusCenter q ℓ`. -/
theorem kUnit_zpow_mul_mem_frobeniusCenter (b : ℤ) :
    ((kUnit q ^ ((ℓ : ℤ) * b) : (UqSl2 q)ˣ) : UqSl2 q) ∈ frobeniusCenter q ℓ := by
  have h : ((Units.map ((frobeniusCenter q ℓ).val : frobeniusCenter q ℓ →* UqSl2 q)
      (frobeniusCartanUnit q ℓ ^ b) : (UqSl2 q)ˣ) : UqSl2 q) =
      ((kUnit q ^ ((ℓ : ℤ) * b) : (UqSl2 q)ˣ) : UqSl2 q) := by
    rw [map_zpow, map_val_frobeniusCartanUnit, ← zpow_natCast, ← zpow_mul]
  exact h ▸ ((frobeniusCartanUnit q ℓ ^ b : (frobeniusCenter q ℓ)ˣ) : frobeniusCenter q ℓ).2

/-- Every `ℓ`-dilated ordered monomial `F ^ (ℓ * a) * K ^ (ℓ * b) * E ^ (ℓ * c)` belongs to
`frobeniusCenter q ℓ`. -/
theorem orderedMonomial_mul_mem_frobeniusCenter (a : ℕ) (b : ℤ) (c : ℕ) :
    f q ^ (ℓ * a) * ((kUnit q ^ ((ℓ : ℤ) * b) : (UqSl2 q)ˣ) : UqSl2 q) * e q ^ (ℓ * c) ∈
      frobeniusCenter q ℓ := by
  rw [pow_mul, pow_mul]
  exact mul_mem (mul_mem (pow_mem f_pow_mem_frobeniusCenter a)
    (kUnit_zpow_mul_mem_frobeniusCenter b)) (pow_mem e_pow_mem_frobeniusCenter c)

/-- When `q - q⁻¹ ≠ 0` and `q ^ (2 * ℓ) = 1`, the Frobenius subalgebra `frobeniusCenter q ℓ` is
contained in `Subalgebra.center ℂ (UqSl2 q)`. -/
theorem frobeniusCenter_le_center (hq : q - q⁻¹ ≠ 0) (hqℓ : q ^ (2 * ℓ) = 1) :
    frobeniusCenter q ℓ ≤ Subalgebra.center ℂ (UqSl2 q) := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | rfl | rfl | rfl)
  exacts [(e_pow_mem_center_iff hq ℓ).mpr hqℓ, (f_pow_mem_center_iff hq ℓ).mpr hqℓ,
    k_pow_mem_center_of_pow_two_mul_eq_one hqℓ, kInv_pow_mem_center_of_pow_two_mul_eq_one hqℓ]

/-- Elements of `frobeniusCenter q ℓ` commute when `q - q⁻¹ ≠ 0` and `q ^ (2 * ℓ) = 1`. -/
theorem frobeniusCenter_mul_comm (hq : q - q⁻¹ ≠ 0) (hqℓ : q ^ (2 * ℓ) = 1)
    (x y : frobeniusCenter q ℓ) : x * y = y * x :=
  Subtype.ext (Subalgebra.mem_center_iff.mp (frobeniusCenter_le_center hq hqℓ y.2) x.1)

/-- Commutative ring structure on `frobeniusCenter q ℓ` at a root of unity, extending its
subalgebra `Ring` structure with definitionally identical operations. -/
@[instance_reducible]
def commRingFrobeniusCenter (hq : q - q⁻¹ ≠ 0) (hqℓ : q ^ (2 * ℓ) = 1) :
    CommRing (frobeniusCenter q ℓ) :=
  { (frobeniusCenter q ℓ).toRing with mul_comm := frobeniusCenter_mul_comm hq hqℓ }

/-- Typeclass instance endowing `frobeniusCenter q ℓ` with `CommRing` from `Fact`s. -/
instance instCommRingFrobeniusCenter [Fact (q - q⁻¹ ≠ 0)] [Fact (q ^ (2 * ℓ) = 1)] :
    CommRing (frobeniusCenter q ℓ) := commRingFrobeniusCenter Fact.out Fact.out

private def tensorMonomialBasis :
    Basis (ℕ × ℤ × ℕ) ℂ (ℂ[X] ⊗[ℂ] (ℂ[T;T⁻¹] ⊗[ℂ] ℂ[X])) :=
  (basisMonomials ℂ).tensorProduct ((AddMonoidAlgebra.basis ℤ ℂ).tensorProduct (basisMonomials ℂ))

private def frobeniusCenterAlgHom (hq : q - q⁻¹ ≠ 0) (hqℓ : q ^ (2 * ℓ) = 1) :
    ℂ[X] ⊗[ℂ] (ℂ[T;T⁻¹] ⊗[ℂ] ℂ[X]) →ₐ[ℂ] frobeniusCenter q ℓ :=
  let : CommRing (frobeniusCenter q ℓ) := commRingFrobeniusCenter hq hqℓ
  Algebra.TensorProduct.productMap
    (Polynomial.aeval (⟨f q ^ ℓ, f_pow_mem_frobeniusCenter⟩ : frobeniusCenter q ℓ))
    (Algebra.TensorProduct.productMap
      (laurentEval (R := ℂ) (frobeniusCartanUnit q ℓ))
      (Polynomial.aeval (⟨e q ^ ℓ, e_pow_mem_frobeniusCenter⟩ : frobeniusCenter q ℓ)))

private theorem coe_frobeniusCenterAlgHom_tmul (hq : q - q⁻¹ ≠ 0) (hqℓ : q ^ (2 * ℓ) = 1)
    (p : ℂ[X]) (r : ℂ[T;T⁻¹]) (s : ℂ[X]) :
    (frobeniusCenterAlgHom hq hqℓ (p ⊗ₜ (r ⊗ₜ s)) : UqSl2 q) =
      Polynomial.aeval (f q ^ ℓ) p * laurentEval (kUnit q ^ ℓ) r *
        Polynomial.aeval (e q ^ ℓ) s := by
  let : CommRing (frobeniusCenter q ℓ) := commRingFrobeniusCenter hq hqℓ
  change (frobeniusCenter q ℓ).val (Algebra.TensorProduct.productMap _ _ (p ⊗ₜ (r ⊗ₜ s))) = _
  rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.productMap_apply_tmul,
    map_mul, map_mul, ← mul_assoc]
  congr 1
  · congr 1
    · exact (Polynomial.aeval_algHom_apply (frobeniusCenter q ℓ).val _ p).symm
    · simpa only [AlgHom.comp_apply, map_val_frobeniusCartanUnit] using
        DFunLike.congr_fun (comp_laurentEval (frobeniusCenter q ℓ).val (frobeniusCartanUnit q ℓ)) r
  · exact (Polynomial.aeval_algHom_apply (frobeniusCenter q ℓ).val _ s).symm

private theorem coe_frobeniusCenterAlgHom_basis (hq : q - q⁻¹ ≠ 0) (hqℓ : q ^ (2 * ℓ) = 1)
    (a : ℕ) (b : ℤ) (c : ℕ) :
    (frobeniusCenterAlgHom hq hqℓ (tensorMonomialBasis (a, b, c)) : UqSl2 q) =
      f q ^ (ℓ * a) * ((kUnit q ^ ((ℓ : ℤ) * b) : (UqSl2 q)ˣ) : UqSl2 q) * e q ^ (ℓ * c) := by
  simp [tensorMonomialBasis, single_eq_C_mul_T, coe_frobeniusCenterAlgHom_tmul, pow_mul, zpow_mul]

private theorem bijective_frobeniusCenterAlgHom (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ)
    (hqℓ : q ^ (2 * ℓ) = 1) : Function.Bijective (frobeniusCenterAlgHom hq hqℓ) := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  let Φ := frobeniusCenterAlgHom hq hqℓ
  refine ⟨?_, ?_⟩
  · have hg : Function.Injective
        (fun idx : ℕ × ℤ × ℕ ↦ (ℓ * idx.1, (ℓ : ℤ) * idx.2.1, ℓ * idx.2.2)) := by
      rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (mul_right_injective₀ (by omega) h.1)
        (Prod.ext (mul_right_injective₀ (by omega) h.2.1) (mul_right_injective₀ (by omega) h.2.2))
    have hinj : Function.Injective ((frobeniusCenter q ℓ).val.toLinearMap ∘ₗ Φ.toLinearMap) := by
      refine LinearMap.injective_of_linearIndependent tensorMonomialBasis.span_eq ?_
      have heq : ((frobeniusCenter q ℓ).val.toLinearMap ∘ₗ Φ.toLinearMap) ∘ tensorMonomialBasis =
          pbwBasis q ∘ (fun idx : ℕ × ℤ × ℕ ↦ (ℓ * idx.1, (ℓ : ℤ) * idx.2.1, ℓ * idx.2.2)) := by
        funext ⟨a, b, c⟩; simp [Φ, coe_frobeniusCenterAlgHom_basis]
      exact heq ▸ (pbwBasis q).linearIndependent.comp _ hg
    exact fun x y hxy ↦ hinj (congrArg (fun z : frobeniusCenter q ℓ ↦ (z : UqSl2 q)) hxy)
  · have hle : frobeniusCenter q ℓ ≤ ((frobeniusCenter q ℓ).val.comp Φ).range := by
      refine Algebra.adjoin_le ?_
      rintro x (rfl | rfl | rfl | rfl)
      · exact ⟨1 ⊗ₜ (1 ⊗ₜ X), by simp [Φ, coe_frobeniusCenterAlgHom_tmul]⟩
      · exact ⟨X ⊗ₜ (1 ⊗ₜ 1), by simp [Φ, coe_frobeniusCenterAlgHom_tmul]⟩
      · exact ⟨1 ⊗ₜ (T 1 ⊗ₜ 1), by simp [Φ, coe_frobeniusCenterAlgHom_tmul]⟩
      · exact ⟨1 ⊗ₜ (T (-1) ⊗ₜ 1), by simp [Φ, coe_frobeniusCenterAlgHom_tmul, ← inv_pow]⟩
    exact fun z ↦ let ⟨t, ht⟩ := hle z.2; ⟨t, Subtype.ext ht⟩

/-- **Polynomial-Laurent algebra isomorphism for the Frobenius subalgebra.** When `q - q⁻¹ ≠ 0`,
`1 ≤ ℓ`, and `q ^ (2 * ℓ) = 1`, the multiplication map `p ⊗ r ⊗ s ↦ p(F^ℓ) * r(K^ℓ) * s(E^ℓ)` is a
`ℂ`-algebra isomorphism `ℂ[X] ⊗[ℂ] (ℂ[T;T⁻¹] ⊗[ℂ] ℂ[X]) ≃ₐ[ℂ] frobeniusCenter q ℓ`. -/
def frobeniusCenterAlgEquiv (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ) (hqℓ : q ^ (2 * ℓ) = 1) :
    ℂ[X] ⊗[ℂ] (ℂ[T;T⁻¹] ⊗[ℂ] ℂ[X]) ≃ₐ[ℂ] frobeniusCenter q ℓ :=
  AlgEquiv.ofBijective (frobeniusCenterAlgHom hq hqℓ) (bijective_frobeniusCenterAlgHom hq hℓ hqℓ)

/-- Evaluating `frobeniusCenterAlgEquiv` on a pure tensor `p ⊗ₜ (r ⊗ₜ s)` and coercing to
`UqSl2 q` gives `p(F ^ ℓ) * r(K ^ ℓ) * s(E ^ ℓ)`. -/
@[simp, grind =] theorem coe_frobeniusCenterAlgEquiv_tmul (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ)
    (hqℓ : q ^ (2 * ℓ) = 1) (p : ℂ[X]) (r : ℂ[T;T⁻¹]) (s : ℂ[X]) :
    (frobeniusCenterAlgEquiv hq hℓ hqℓ (p ⊗ₜ (r ⊗ₜ s)) : UqSl2 q) =
      Polynomial.aeval (f q ^ ℓ) p * laurentEval (kUnit q ^ ℓ) r *
        Polynomial.aeval (e q ^ ℓ) s :=
  coe_frobeniusCenterAlgHom_tmul hq hqℓ p r s

/-- **Monomial `ℂ`-basis of the Frobenius subalgebra.** For `q - q⁻¹ ≠ 0`, `1 ≤ ℓ`, and
`q ^ (2 * ℓ) = 1`, the `ℓ`-dilated PBW monomials `F ^ (ℓ * a) * K ^ (ℓ * b) * E ^ (ℓ * c)` form a
`ℂ`-basis of `frobeniusCenter q ℓ` indexed by `ℕ × ℤ × ℕ`. -/
def frobeniusCenterBasis (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ) (hqℓ : q ^ (2 * ℓ) = 1) :
    Basis (ℕ × ℤ × ℕ) ℂ (frobeniusCenter q ℓ) :=
  tensorMonomialBasis.map (frobeniusCenterAlgEquiv hq hℓ hqℓ).toLinearEquiv

/-- The `(a, b, c)`-th basis vector of `frobeniusCenterBasis`, coerced to `UqSl2 q`, is the
`ℓ`-dilated PBW monomial `F ^ (ℓ * a) * K ^ (ℓ * b) * E ^ (ℓ * c)`. -/
@[simp, grind =] theorem coe_frobeniusCenterBasis_apply (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ)
    (hqℓ : q ^ (2 * ℓ) = 1) (a : ℕ) (b : ℤ) (c : ℕ) :
    (frobeniusCenterBasis hq hℓ hqℓ (a, b, c) : UqSl2 q) =
      f q ^ (ℓ * a) * ((kUnit q ^ ((ℓ : ℤ) * b) : (UqSl2 q)ˣ) : UqSl2 q) * e q ^ (ℓ * c) :=
  coe_frobeniusCenterAlgHom_basis hq hqℓ a b c

/-- Explicit subtype formula for the `(a, b, c)`-th basis vector of `frobeniusCenterBasis`. -/
theorem frobeniusCenterBasis_apply (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ) (hqℓ : q ^ (2 * ℓ) = 1)
    (a : ℕ) (b : ℤ) (c : ℕ) :
    frobeniusCenterBasis hq hℓ hqℓ (a, b, c) =
      ⟨f q ^ (ℓ * a) * ((kUnit q ^ ((ℓ : ℤ) * b) : (UqSl2 q)ˣ) : UqSl2 q) * e q ^ (ℓ * c),
        orderedMonomial_mul_mem_frobeniusCenter a b c⟩ :=
  Subtype.ext (coe_frobeniusCenterBasis_apply hq hℓ hqℓ a b c)

/-- The inverse of `frobeniusCenterAlgEquiv` maps the `(a, b, c)`-th basis vector of
`frobeniusCenterBasis` to `X ^ a ⊗ₜ (T b ⊗ₜ X ^ c)`. -/
@[simp, grind =] theorem frobeniusCenterAlgEquiv_symm_frobeniusCenterBasis
    (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ) (hqℓ : q ^ (2 * ℓ) = 1) (a : ℕ) (b : ℤ) (c : ℕ) :
    (frobeniusCenterAlgEquiv hq hℓ hqℓ).symm (frobeniusCenterBasis hq hℓ hqℓ (a, b, c)) =
      (X ^ a) ⊗ₜ (T b ⊗ₜ (X ^ c)) := by
  rw [AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [coe_frobeniusCenterBasis_apply, coe_frobeniusCenterAlgEquiv_tmul]
  simp [pow_mul, zpow_mul, zpow_natCast]

private def intModFin (hℓ : 1 ≤ ℓ) (b : ℤ) : Fin ℓ :=
  ⟨(b % (ℓ : ℤ)).toNat, by
    have h0 : 0 ≤ b % (ℓ : ℤ) := Int.emod_nonneg b (by omega)
    have hlt : b % (ℓ : ℤ) < (ℓ : ℤ) := Int.emod_lt_of_pos b (by omega)
    omega⟩

private lemma coe_intModFin (hℓ : 1 ≤ ℓ) (b : ℤ) :
    ((intModFin hℓ b : ℕ) : ℤ) = b % (ℓ : ℤ) := by
  have hne : (ℓ : ℤ) ≠ 0 := by omega
  simp [intModFin, Int.toNat_of_nonneg (Int.emod_nonneg b hne)]

private def pbwDivModEquiv (hℓ : 1 ≤ ℓ) :
    (ℕ × ℤ × ℕ) × (Fin ℓ × Fin ℓ × Fin ℓ) ≃ ℕ × ℤ × ℕ where
  toFun p := (ℓ * p.1.1 + p.2.1, (ℓ : ℤ) * p.1.2.1 + p.2.2.1, ℓ * p.1.2.2 + p.2.2.2)
  invFun x :=
    ((x.1 / ℓ, x.2.1 / (ℓ : ℤ), x.2.2 / ℓ),
      (⟨x.1 % ℓ, Nat.mod_lt x.1 hℓ⟩, intModFin hℓ x.2.1, ⟨x.2.2 % ℓ, Nat.mod_lt x.2.2 hℓ⟩))
  left_inv := by
    rintro ⟨⟨qa, qb, qc⟩, ⟨i, j, r⟩⟩
    have hqb_div : ((ℓ : ℤ) * qb + (j : ℤ)) / (ℓ : ℤ) = qb := by
      rw [add_comm, Int.add_mul_ediv_left _ _ (by omega),
        Int.ediv_eq_zero_of_lt (by omega) (by have hj := j.2; omega), zero_add]
    have hqb_mod : ((ℓ : ℤ) * qb + (j : ℤ)) % (ℓ : ℤ) = (j : ℤ) := by
      rw [add_comm, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by have hj := j.2; omega)]
    ext
    · simp [Nat.mul_add_div hℓ, Nat.div_eq_of_lt i.2]
    · exact hqb_div
    · simp [Nat.mul_add_div hℓ, Nat.div_eq_of_lt r.2]
    · simp [Nat.mod_eq_of_lt i.2]
    · have hc := coe_intModFin hℓ ((ℓ : ℤ) * qb + (j : ℤ))
      rw [hqb_mod] at hc
      exact_mod_cast hc
    · simp [Nat.mod_eq_of_lt r.2]
  right_inv := by
    rintro ⟨a, b, c⟩
    ext
    exacts [Nat.div_add_mod a ℓ, by simpa [coe_intModFin hℓ b] using Int.mul_ediv_add_emod b ℓ,
      Nat.div_add_mod c ℓ]

private lemma frobeniusCenterBasis_smul_monomial [Fact (q ≠ 0)] (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ)
    (hqℓ : q ^ (2 * ℓ) = 1) (qa : ℕ) (qb : ℤ) (qc : ℕ) (i j r : Fin ℓ) :
    frobeniusCenterBasis hq hℓ hqℓ (qa, qb, qc) •
        (f q ^ (i : ℕ) * k q ^ (j : ℕ) * e q ^ (r : ℕ)) =
      pbwBasis q (ℓ * qa + i, (ℓ : ℤ) * qb + j, ℓ * qc + r) := by
  have he_cent : e q ^ (ℓ * qc) ∈ Subalgebra.center ℂ (UqSl2 q) :=
    pow_mul (e q) ℓ qc ▸ pow_mem ((e_pow_mem_center_iff hq ℓ).mpr hqℓ) qc
  have hk_cent := kUnit_zpow_mul_mem_center hqℓ qb
  have he_comm := Subalgebra.mem_center_iff.mp he_cent (f q ^ (i : ℕ) * k q ^ (j : ℕ))
  have hk_comm := Subalgebra.mem_center_iff.mp hk_cent (f q ^ (i : ℕ))
  change (frobeniusCenterBasis hq hℓ hqℓ (qa, qb, qc) : UqSl2 q) *
      (f q ^ (i : ℕ) * k q ^ (j : ℕ) * e q ^ (r : ℕ)) = _
  rw [coe_frobeniusCenterBasis_apply, pbwBasis_apply, ← kUnit_zpow_natCast (j : ℕ),
    zpow_add, Units.val_mul, pow_add, pow_add]
  calc
    f q ^ (ℓ * qa) * ↑(kUnit q ^ ((ℓ : ℤ) * qb)) * e q ^ (ℓ * qc) *
        (f q ^ (i : ℕ) * ↑(kUnit q ^ ((j : ℕ) : ℤ)) * e q ^ (r : ℕ))
      = f q ^ (ℓ * qa) * ↑(kUnit q ^ ((ℓ : ℤ) * qb)) *
          (e q ^ (ℓ * qc) * (f q ^ (i : ℕ) * k q ^ (j : ℕ))) * e q ^ (r : ℕ) := by
        rw [kUnit_zpow_natCast]; simp only [mul_assoc]
    _ = f q ^ (ℓ * qa) * (↑(kUnit q ^ ((ℓ : ℤ) * qb)) * f q ^ (i : ℕ)) * k q ^ (j : ℕ) *
          (e q ^ (ℓ * qc) * e q ^ (r : ℕ)) := by rw [← he_comm]; simp only [mul_assoc]
    _ = f q ^ (ℓ * qa) * f q ^ (i : ℕ) *
          (↑(kUnit q ^ ((ℓ : ℤ) * qb)) * ↑(kUnit q ^ ((j : ℕ) : ℤ))) *
          (e q ^ (ℓ * qc) * e q ^ (r : ℕ)) := by
        rw [← hk_comm, kUnit_zpow_natCast]; simp only [mul_assoc]

/-- **Rank-`ℓ^3` free basis of `UqSl2 q` over `frobeniusCenter q ℓ`.** For `q - q⁻¹ ≠ 0`, `1 ≤ ℓ`,
and `q ^ (2 * ℓ) = 1`, the restricted PBW monomials `F ^ i * K ^ j * E ^ r` (`0 ≤ i, j, r < ℓ`)
form a basis of `UqSl2 q` as a left `frobeniusCenter q ℓ`-module. -/
def frobeniusModuleBasis (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ) (hqℓ : q ^ (2 * ℓ) = 1) :
    Basis (Fin ℓ × Fin ℓ × Fin ℓ) (frobeniusCenter q ℓ) (UqSl2 q) := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  let v : Fin ℓ × Fin ℓ × Fin ℓ → UqSl2 q :=
    fun p ↦ f q ^ (p.1 : ℕ) * k q ^ (p.2.1 : ℕ) * e q ^ (p.2.2 : ℕ)
  let bZ := frobeniusCenterBasis hq hℓ hqℓ
  refine Basis.mk (v := v) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro g hg rem₀
    refine bZ.repr.injective (Finsupp.ext fun q₀ ↦ ?_)
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    have hexpand : ∑ rem : Fin ℓ × Fin ℓ × Fin ℓ, g rem • v rem =
        ∑ rem : Fin ℓ × Fin ℓ × Fin ℓ,
          ∑ q_idx ∈ (bZ.repr (g rem)).support,
            (bZ.repr (g rem) q_idx) • pbwBasis q (pbwDivModEquiv hℓ (q_idx, rem)) := by
      refine Finset.sum_congr rfl fun rem _ ↦ ?_
      conv_lhs => rw [← bZ.linearCombination_repr (g rem), Finsupp.linearCombination_apply,
        Finsupp.sum]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun ⟨qa, qb, qc⟩ _ ↦ ?_
      rw [smul_assoc, frobeniusCenterBasis_smul_monomial hq hℓ hqℓ qa qb qc rem.1 rem.2.1 rem.2.2]
      rfl
    have hcoord := congrArg ((pbwBasis q).coord (pbwDivModEquiv hℓ (q₀, rem₀)))
      (hexpand.symm.trans hg)
    simp only [map_zero, map_sum, map_smul, smul_eq_mul, Basis.coord_apply,
      Basis.repr_self] at hcoord
    rw [Finset.sum_eq_single rem₀] at hcoord
    · by_cases hmem : q₀ ∈ (bZ.repr (g rem₀)).support
      · rw [Finset.sum_eq_single q₀] at hcoord
        · simpa using hcoord
        · intro q' _ hne
          have hne' : pbwDivModEquiv hℓ (q', rem₀) ≠ pbwDivModEquiv hℓ (q₀, rem₀) :=
            fun h ↦ hne (Prod.mk.inj ((pbwDivModEquiv hℓ).injective h)).1
          simp [hne']
        · exact fun hnot ↦ absurd hmem hnot
      · exact Finsupp.notMem_support_iff.mp hmem
    · intro rem _ hne
      refine Finset.sum_eq_zero fun q' _ ↦ ?_
      have hne' : pbwDivModEquiv hℓ (q', rem) ≠ pbwDivModEquiv hℓ (q₀, rem₀) :=
        fun h ↦ hne (Prod.mk.inj ((pbwDivModEquiv hℓ).injective h)).2
      simp [hne']
    · simp
  · refine fun x _ ↦ ?_
    have htop : x ∈ Submodule.span ℂ (Set.range (pbwBasis q)) :=
      (pbwBasis q).span_eq ▸ Submodule.mem_top
    have hsub : Submodule.span ℂ (Set.range (pbwBasis q)) ≤
        (Submodule.span (frobeniusCenter q ℓ) (Set.range v)).restrictScalars ℂ := by
      rw [Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      let p := (pbwDivModEquiv hℓ).symm idx
      have hidx : idx = pbwDivModEquiv hℓ p := ((pbwDivModEquiv hℓ).apply_symm_apply idx).symm
      rcases p with ⟨⟨qa, qb, qc⟩, ⟨i, j, r⟩⟩
      rw [hidx]
      change pbwBasis q (ℓ * qa + i, (ℓ : ℤ) * qb + j, ℓ * qc + r) ∈
        Submodule.span (frobeniusCenter q ℓ) (Set.range v)
      rw [← frobeniusCenterBasis_smul_monomial hq hℓ hqℓ qa qb qc i j r]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j, r), rfl⟩)
    exact show x ∈ Submodule.span (frobeniusCenter q ℓ) (Set.range v) from hsub htop

/-- The `(i, j, r)`-th basis vector of `frobeniusModuleBasis` is the restricted PBW monomial
`F ^ i * K ^ j * E ^ r`. -/
@[simp, grind =] theorem frobeniusModuleBasis_apply (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ)
    (hqℓ : q ^ (2 * ℓ) = 1) (i j r : Fin ℓ) :
    frobeniusModuleBasis hq hℓ hqℓ (i, j, r) =
      f q ^ (i : ℕ) * k q ^ (j : ℕ) * e q ^ (r : ℕ) := by
  rw [frobeniusModuleBasis, Basis.mk_apply]

/-- `UqSl2 q` is a free left module over `frobeniusCenter q ℓ` when `q - q⁻¹ ≠ 0`, `1 ≤ ℓ`, and
`q ^ (2 * ℓ) = 1`. -/
theorem free_uqSl2_over_frobeniusCenter (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ)
    (hqℓ : q ^ (2 * ℓ) = 1) : Module.Free (frobeniusCenter q ℓ) (UqSl2 q) :=
  Module.Free.of_basis (frobeniusModuleBasis hq hℓ hqℓ)

/-- `UqSl2 q` is a finite left module over `frobeniusCenter q ℓ` when `q - q⁻¹ ≠ 0`, `1 ≤ ℓ`, and
`q ^ (2 * ℓ) = 1`. -/
theorem finite_uqSl2_over_frobeniusCenter (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ)
    (hqℓ : q ^ (2 * ℓ) = 1) : Module.Finite (frobeniusCenter q ℓ) (UqSl2 q) :=
  Module.Finite.of_basis (frobeniusModuleBasis hq hℓ hqℓ)

/-- Typeclass instance providing `Module.Free (frobeniusCenter q ℓ) (UqSl2 q)` from `Fact`s. -/
instance instFreeFrobeniusCenterUqSl2 [Fact (q - q⁻¹ ≠ 0)] [Fact (1 ≤ ℓ)]
    [Fact (q ^ (2 * ℓ) = 1)] : Module.Free (frobeniusCenter q ℓ) (UqSl2 q) :=
  free_uqSl2_over_frobeniusCenter Fact.out Fact.out Fact.out

/-- Typeclass instance providing `Module.Finite (frobeniusCenter q ℓ) (UqSl2 q)` from `Fact`s. -/
instance instFiniteFrobeniusCenterUqSl2 [Fact (q - q⁻¹ ≠ 0)] [Fact (1 ≤ ℓ)]
    [Fact (q ^ (2 * ℓ) = 1)] : Module.Finite (frobeniusCenter q ℓ) (UqSl2 q) :=
  finite_uqSl2_over_frobeniusCenter Fact.out Fact.out Fact.out

/-- The cardinal rank of `UqSl2 q` over `frobeniusCenter q ℓ` is `ℓ ^ 3`. -/
theorem rank_uqSl2_over_frobeniusCenter (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ)
    (hqℓ : q ^ (2 * ℓ) = 1) :
    Module.rank (frobeniusCenter q ℓ) (UqSl2 q) = (ℓ ^ 3 : Cardinal) := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  let : CommRing (frobeniusCenter q ℓ) := commRingFrobeniusCenter hq hqℓ
  have : StrongRankCondition (frobeniusCenter q ℓ) :=
    commRing_strongRankCondition (frobeniusCenter q ℓ)
  rw [rank_eq_card_basis (frobeniusModuleBasis hq hℓ hqℓ)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast; ring

/-- The finite rank of `UqSl2 q` as a free left module over `frobeniusCenter q ℓ` is `ℓ ^ 3`. -/
theorem finrank_uqSl2_over_frobeniusCenter (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ)
    (hqℓ : q ^ (2 * ℓ) = 1) :
    finrank (frobeniusCenter q ℓ) (UqSl2 q) = ℓ ^ 3 := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  let : CommRing (frobeniusCenter q ℓ) := commRingFrobeniusCenter hq hqℓ
  have : StrongRankCondition (frobeniusCenter q ℓ) :=
    commRing_strongRankCondition (frobeniusCenter q ℓ)
  rw [finrank_eq_card_basis (frobeniusModuleBasis hq hℓ hqℓ)]
  simp only [Fintype.card_prod, Fintype.card_fin]; ring

end FrobeniusCenter

/-! ### 3. Concrete centrality witnesses at $q = i$, $\ell = 2$ -/

section CentralityWitnesses

/-- Concrete positive centrality witness at $q = i$: `e Complex.I ^ 2` lies in the center of
`UqSl2 Complex.I`. -/
theorem e_sq_mem_center_I : e Complex.I ^ 2 ∈ Subalgebra.center ℂ (UqSl2 Complex.I) := by
  have hI : Complex.I - Complex.I⁻¹ ≠ 0 := by
    rw [Complex.inv_I]
    norm_num [Complex.ext_iff]
  refine (e_pow_mem_center_iff hI 2).mpr ?_
  calc
    Complex.I ^ (2 * 2) = (Complex.I ^ 2) ^ 2 := by ring
    _ = 1 := by norm_num [Complex.I_sq]

/-- Concrete negative centrality witness at $q = i$: `e Complex.I` does not lie in the center of
`UqSl2 Complex.I`. -/
theorem e_notMem_center_I : e Complex.I ∉ Subalgebra.center ℂ (UqSl2 Complex.I) := by
  have hI : Complex.I - Complex.I⁻¹ ≠ 0 := by
    rw [Complex.inv_I]
    norm_num [Complex.ext_iff]
  rw [← pow_one (e Complex.I), e_pow_mem_center_iff hI 1]
  norm_num [Complex.I_sq]

end CentralityWitnesses

end TauCeti.UqSl2
