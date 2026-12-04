/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveSheafTrace
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.VanishingMonodromyGraph

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd-Fiber Picard–Lefschetz Transvections, Absolute Irreducibility, and Zariski-Density

Algebraic and representation-theoretic core for odd-dimensional Lefschetz pencils (*SGA 7 II*
Exp. XV & XVIII; Deligne *Weil I*, §§5–6), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. Odd-fiber sign `oddFiberPLSign m = (-1)^(m+1)`, Picard–Lefschetz transvection
   `T_s(x) = x + (-1)^{m+1} ⟨x, δ_s⟩ δ_s`, unipotency, integer powers, kernel/range, `det = 1`,
   symplectic and similitude conjugation, orthogonal commutation, and symplectic braid relations.
2. Endomorphism scalar rigidity `End_G(U) = K · id` and absolute irreducibility of discrete
   transvection monodromy groups `G = ⟨T_{δ, c}⟩` under base change to any field extension `L / K`.
3. Polynomial Zariski closure `sympZariskiClosure` inside `Sp(U, ω)`, subgroup property via
   `g⁻¹ = J⁻¹ gᵀ J`, one-parameter Zariski closure of cyclic transvection powers, and the
   Kazhdan–Margulis Zariski-density theorem `sympZariskiClosure G = ⊤` in characteristic zero.
4. Polynomial transfer of Zariski density to exact equality of discrete `G`-invariants and
   `G`-coinvariants with full `Sp(U, ω)` invariants/coinvariants on every `TensorPower K n U`,
   odd-power vanishing (`-I ∈ Sp`), even-power symplectic contractions and Casimir invariant
   tensors `Ω^{⊗ k}` with exact similitude scaling `μ^k`.
-/

public section
noncomputable section

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

open LinearMap (BilinForm)
open NumberTheory.GaloisRepresentations.PicardLefschetz
open NumberTheory.GaloisRepresentations.SymplecticTransvection
open PaperLib.AlgebraicGeometry.PicardLefschetz
open scoped BigOperators TensorProduct

universe u v w

/-! ### Section 1: Odd-Fiber Picard–Lefschetz Sign, Transvections, and Braid Relations -/

section OddFiberTransvections

/-- Odd-fiber Picard–Lefschetz sign `(-1)^(m + 1)` for smooth fiber dimension `2 * m + 1`
(*SGA 7 II*, Exp. XV, Thm. 3.4). -/
@[expose] def oddFiberPLSign (m : ℕ) : ℤ := (-1 : ℤ) ^ (m + 1)
/-- Definitional expansion of `oddFiberPLSign`. -/
theorem oddFiberPLSign_def (m : ℕ) : oddFiberPLSign m = (-1 : ℤ) ^ (m + 1) := rfl
/-- `oddFiberPLSign 0 = -1` (elliptic curve fibers, dim `1`). -/
@[simp] theorem oddFiberPLSign_zero : oddFiberPLSign 0 = -1 := rfl
/-- `oddFiberPLSign 1 = 1` (threefold fibers, dim `3`). -/
@[simp] theorem oddFiberPLSign_one : oddFiberPLSign 1 = 1 := rfl
/-- The square of `oddFiberPLSign m` is always `1`. -/
@[simp] theorem oddFiberPLSign_sq (m : ℕ) : oddFiberPLSign m ^ 2 = 1 := by
  rw [oddFiberPLSign_def, ← pow_mul, mul_comm, pow_mul]; norm_num
/-- Comparison with `plSign (2 * m + 1)`: `oddFiberPLSign m = -plSign (2 * m + 1)`. -/
theorem oddFiberPLSign_eq_neg_plSign (m : ℕ) : oddFiberPLSign m = -plSign (2 * m + 1) := by
  rw [oddFiberPLSign_def, plSign_def,
    show (2 * m + 1) * (2 * m + 1 - 1) / 2 = m * (2 * m + 1) by
      rw [show 2 * m + 1 - 1 = 2 * m by omega, mul_comm, mul_assoc,
        Nat.mul_div_right _ (by decide)], pow_mul]
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [(show Even (r + r) from ⟨r, rfl⟩).neg_one_pow, one_pow, pow_succ,
      (show Even (r + r) from ⟨r, rfl⟩).neg_one_pow]; norm_num
  · rw [(show Odd (2 * r + 1) from ⟨r, rfl⟩).neg_one_pow,
      (show Odd (2 * (2 * r + 1) + 1) from ⟨2 * r + 1, by omega⟩).neg_one_pow, pow_succ,
      (show Odd (2 * r + 1) from ⟨r, rfl⟩).neg_one_pow]; norm_num
/-- Over any field `K` (of any characteristic), `(oddFiberPLSign m : K) ≠ 0`. -/
theorem oddFiberPLSign_cast_ne_zero (K : Type*) [Field K] (m : ℕ) :
    (oddFiberPLSign m : K) ≠ 0 := fun h0 ↦ one_ne_zero (α := K) <| by
  have hsq : ((oddFiberPLSign m : K)) ^ 2 = 1 := by
    rw [← Int.cast_pow, oddFiberPLSign_sq, Int.cast_one]
  rw [h0, zero_pow (by decide)] at hsq; exact hsq.symm

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Odd-fiber Picard–Lefschetz transvection `T_s(x) = x + (-1)^{m+1} ⟨x, δ⟩ δ` in
`SymplecticAut ω` (*SGA 7 II*, Exp. XV, Thm. 3.4). -/
@[expose] def plPencilTransvection (ω : BilinForm K V) (hAlt : ω.IsAlt) (m : ℕ) (δ : V) :
    SymplecticAut ω :=
  spTransvection ω hAlt δ (oddFiberPLSign m : K)
/-- Pointwise Picard–Lefschetz formula `T_s(x) = x + (-1)^{m+1} ⟨x, δ⟩ δ`. -/
theorem plPencilTransvection_apply (ω : BilinForm K V) (hAlt : ω.IsAlt) (m : ℕ) (δ x : V) :
    ((plPencilTransvection ω hAlt m δ : SymplecticAut ω) : V ≃ₗ[K] V) x =
      x + ((-1 : K) ^ (m + 1)) • (ω x δ • δ) := by
  change x + (oddFiberPLSign m : K) • (ω x δ • δ) = _
  rw [oddFiberPLSign_def]; push_cast; rfl
/-- Integer powers of `plPencilTransvection`: `T_s^n = T_{δ, n · (-1)^{m+1}}`. -/
theorem plPencilTransvection_zpow (ω : BilinForm K V) (hAlt : ω.IsAlt) (m : ℕ) (δ : V) (n : ℤ) :
    plPencilTransvection ω hAlt m δ ^ n =
      spTransvection ω hAlt δ ((n : K) * (oddFiberPLSign m : K)) := by
  change spTransvection ω hAlt δ (oddFiberPLSign m : K) ^ n = _
  have hpow : ∀ k : ℕ, spTransvection ω hAlt δ (oddFiberPLSign m : K) ^ k =
      spTransvection ω hAlt δ ((k : K) * (oddFiberPLSign m : K)) := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, Nat.cast_zero, zero_mul, spTransvection_zero_right]
    | succ k ih => rw [pow_succ, ih, ← spTransvection_add]; congr 1; push_cast; ring
  cases n with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using hpow k
  | negSucc k =>
    rw [zpow_negSucc, hpow (k + 1), spTransvection_inv]
    congr 1; push_cast; ring
/-- Natural powers of `plPencilTransvection`: `T_s^n = T_{δ, n · (-1)^{m+1}}`. -/
theorem plPencilTransvection_pow (ω : BilinForm K V) (hAlt : ω.IsAlt) (m : ℕ) (δ : V) (n : ℕ) :
    plPencilTransvection ω hAlt m δ ^ n =
      spTransvection ω hAlt δ ((n : K) * (oddFiberPLSign m : K)) := by
  simpa only [zpow_natCast, Int.cast_natCast] using plPencilTransvection_zpow ω hAlt m δ (n : ℤ)
/-- **SGA 7 II Exp. XV Thm. 3.4 Algebraic Package**: `T_s = plPencilTransvection ω hAlt m δ`
preserves `ω`, satisfies `(T_s - I)^2 = 0`, has fixed hyperplane `δ^⊥`, image `⊆ K ∙ δ`
(equal to `K ∙ δ` when `ω` is nondegenerate and `δ ≠ 0`), unit determinant, and symplectic
conjugation equivariance `γ T_δ γ⁻¹ = T_{γ δ}`. -/
theorem plPencilTransvection_sga7_properties (ω : BilinForm K V) (hAlt : ω.IsAlt) (m : ℕ) (δ : V) :
    let T := plPencilTransvection ω hAlt m δ
    (∀ u v : V, ω ((T : V ≃ₗ[K] V) u) ((T : V ≃ₗ[K] V) v) = ω u v) ∧
    (((T : V ≃ₗ[K] V).toLinearMap - LinearMap.id) ^ 2 = 0) ∧
    (LinearMap.ker ((T : V ≃ₗ[K] V).toLinearMap - LinearMap.id) = ω.orthogonal (K ∙ δ)) ∧
    (LinearMap.range ((T : V ≃ₗ[K] V).toLinearMap - LinearMap.id) ≤ K ∙ δ) ∧
    (ω.Nondegenerate → δ ≠ 0 →
      LinearMap.range ((T : V ≃ₗ[K] V).toLinearMap - LinearMap.id) = K ∙ δ) ∧
    (∀ [Module.Finite K V], LinearMap.det (T : V ≃ₗ[K] V).toLinearMap = 1) ∧
    (∀ γ : SymplecticAut ω,
      γ * T * γ⁻¹ = plPencilTransvection ω hAlt m ((γ : V ≃ₗ[K] V) δ)) := by
  have hc : (oddFiberPLSign m : K) ≠ 0 := oddFiberPLSign_cast_ne_zero K m
  have hkr := ker_and_range_spTransvection_sub_id ω hAlt δ hc
  refine ⟨symplecticAut_preserve _, spTransvection_sub_id_sq_eq_zero ω hAlt δ _, hkr.1, ?_,
    hkr.2, fun {_} ↦ det_spTransvection_eq_one hAlt δ _,
    fun γ ↦ conj_spTransvection ω hAlt γ δ _⟩
  rintro _ ⟨v, rfl⟩
  simp only [LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, plPencilTransvection,
    spTransvection_apply, LinearMap.id_apply, add_sub_cancel_left, ← mul_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self δ)
/-- Similitude conjugation equivariance: if `φ : V ≃ₗ[K] V` scales `ω` by `μ ≠ 0`, then
`φ ∘ T_δ ∘ φ⁻¹ = T_{φ δ, μ⁻¹ (-1)^{m+1}}`. -/
theorem plPencilTransvection_similitude_conj (ω : BilinForm K V) (hAlt : ω.IsAlt) (m : ℕ)
    (φ : V ≃ₗ[K] V) {μ : K} (hμ : μ ≠ 0) (hsim : ∀ u v : V, ω (φ u) (φ v) = μ * ω u v) (δ : V) :
    φ.toLinearMap ∘ₗ ((plPencilTransvection ω hAlt m δ : SymplecticAut ω) :
        V ≃ₗ[K] V).toLinearMap ∘ₗ φ.symm.toLinearMap =
      ((spTransvection ω hAlt (φ δ) (μ⁻¹ * (oddFiberPLSign m : K)) : SymplecticAut ω) :
        V ≃ₗ[K] V).toLinearMap :=
  conj_spTransvection_of_similitude ω hAlt φ hμ hsim δ (oddFiberPLSign m : K)
/-- Orthogonal vanishing cycles (`ω δ₁ δ₂ = 0`) have commuting Picard–Lefschetz transvections. -/
theorem plPencilTransvection_comm_of_ortho (ω : BilinForm K V) (hAlt : ω.IsAlt) (m : ℕ)
    {δ₁ δ₂ : V} (h : ω δ₁ δ₂ = 0) :
    plPencilTransvection ω hAlt m δ₁ * plPencilTransvection ω hAlt m δ₂ =
      plPencilTransvection ω hAlt m δ₂ * plPencilTransvection ω hAlt m δ₁ := by
  refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
  have h21 : ω δ₂ δ₁ = 0 := hAlt.isRefl δ₁ δ₂ h
  change ((plPencilTransvection ω hAlt m δ₁ : SymplecticAut ω) : V ≃ₗ[K] V)
      (((plPencilTransvection ω hAlt m δ₂ : SymplecticAut ω) : V ≃ₗ[K] V) x) =
    ((plPencilTransvection ω hAlt m δ₂ : SymplecticAut ω) : V ≃ₗ[K] V)
      (((plPencilTransvection ω hAlt m δ₁ : SymplecticAut ω) : V ≃ₗ[K] V) x)
  simp only [plPencilTransvection, spTransvection_apply, ω.add_left, ω.smul_left, h, h21,
    mul_zero, add_zero]
  abel
/-- Symplectic braid relation: whenever `ω δ₁ δ₂ ^ 2 = 1`, the Picard–Lefschetz transvections
satisfy `T_{δ₁} T_{δ₂} T_{δ₁} = T_{δ₂} T_{δ₁} T_{δ₂}`. -/
theorem plPencilTransvection_braid (ω : BilinForm K V) (hAlt : ω.IsAlt) (m : ℕ)
    {δ₁ δ₂ : V} (hsq : ω δ₁ δ₂ ^ 2 = 1) :
    plPencilTransvection ω hAlt m δ₁ * plPencilTransvection ω hAlt m δ₂ *
        plPencilTransvection ω hAlt m δ₁ =
      plPencilTransvection ω hAlt m δ₂ * plPencilTransvection ω hAlt m δ₁ *
        plPencilTransvection ω hAlt m δ₂ := by
  refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
  set c : K := (oddFiberPLSign m : K)
  have hc2 : c ^ 2 = 1 := by
    rw [show c = (oddFiberPLSign m : K) from rfl, ← Int.cast_pow, oddFiberPLSign_sq, Int.cast_one]
  have hca : (c * ω δ₁ δ₂) ^ 2 = 1 := by rw [mul_pow, hc2, hsq, one_mul]
  have h21 : ω δ₂ δ₁ = -ω δ₁ δ₂ := (hAlt.neg_eq δ₁ δ₂).symm
  change ((spTransvection ω hAlt δ₁ c : SymplecticAut ω) : V ≃ₗ[K] V)
      (((spTransvection ω hAlt δ₂ c : SymplecticAut ω) : V ≃ₗ[K] V)
        (((spTransvection ω hAlt δ₁ c : SymplecticAut ω) : V ≃ₗ[K] V) x)) =
    ((spTransvection ω hAlt δ₂ c : SymplecticAut ω) : V ≃ₗ[K] V)
      (((spTransvection ω hAlt δ₁ c : SymplecticAut ω) : V ≃ₗ[K] V)
        (((spTransvection ω hAlt δ₂ c : SymplecticAut ω) : V ≃ₗ[K] V) x))
  simp only [spTransvection_apply, ω.add_left, ω.smul_left, hAlt.self_eq_zero, h21, mul_zero,
    add_zero]
  have h1 : (2 * c * ω x δ₁ - c ^ 2 * ω δ₁ δ₂ * ω x δ₂ - c ^ 3 * ω δ₁ δ₂ ^ 2 * ω x δ₁) =
      c * ω x δ₁ - c ^ 2 * ω δ₁ δ₂ * ω x δ₂ := by linear_combination -(c * ω x δ₁) * hca
  have h2 : c * ω x δ₂ + c ^ 2 * ω δ₁ δ₂ * ω x δ₁ =
      2 * c * ω x δ₂ + c ^ 2 * ω δ₁ δ₂ * ω x δ₁ - c ^ 3 * ω δ₁ δ₂ ^ 2 * ω x δ₂ := by
    linear_combination (c * ω x δ₂) * hca
  calc _ = x + (2 * c * ω x δ₁ - c ^ 2 * ω δ₁ δ₂ * ω x δ₂ - c ^ 3 * ω δ₁ δ₂ ^ 2 * ω x δ₁) • δ₁ +
        (c * ω x δ₂ + c ^ 2 * ω δ₁ δ₂ * ω x δ₁) • δ₂ := by module
    _ = x + (c * ω x δ₁ - c ^ 2 * ω δ₁ δ₂ * ω x δ₂) • δ₁ +
        (2 * c * ω x δ₂ + c ^ 2 * ω δ₁ δ₂ * ω x δ₁ - c ^ 3 * ω δ₁ δ₂ ^ 2 * ω x δ₂) • δ₂ := by
          rw [h1, h2]
    _ = _ := by module
/-- In rank-2 span of a unimodular pair `ω δ₁ δ₂ ^ 2 = 1`, `(T_{δ₁} T_{δ₂} T_{δ₁})^2 = -I`. -/
theorem plPencilTransvection_braid_sq_eq_neg_id (ω : BilinForm K V) (hAlt : ω.IsAlt) (m : ℕ)
    {δ₁ δ₂ : V} (hsq : ω δ₁ δ₂ ^ 2 = 1) (hspan : Submodule.span K ({δ₁, δ₂} : Set V) = ⊤) :
    ((plPencilTransvection ω hAlt m δ₁ * plPencilTransvection ω hAlt m δ₂ *
        plPencilTransvection ω hAlt m δ₁ : SymplecticAut ω) ^ 2 : V ≃ₗ[K] V).toLinearMap =
      -LinearMap.id := by
  set c : K := (oddFiberPLSign m : K)
  set B : SymplecticAut ω :=
    plPencilTransvection ω hAlt m δ₁ * plPencilTransvection ω hAlt m δ₂ *
      plPencilTransvection ω hAlt m δ₁
  have hc2 : c ^ 2 = 1 := by
    rw [show c = (oddFiberPLSign m : K) from rfl, ← Int.cast_pow, oddFiberPLSign_sq, Int.cast_one]
  have hca : (c * ω δ₁ δ₂) ^ 2 = 1 := by rw [mul_pow, hc2, hsq, one_mul]
  have h21 : ω δ₂ δ₁ = -ω δ₁ δ₂ := (hAlt.neg_eq δ₁ δ₂).symm
  have hB1 : ((B : SymplecticAut ω) : V ≃ₗ[K] V) δ₁ = (c * ω δ₁ δ₂) • δ₂ := by
    have hcoeff : (1 : K) - c ^ 2 * ω δ₁ δ₂ ^ 2 = 0 := by linear_combination -hca
    change ((spTransvection ω hAlt δ₁ c : SymplecticAut ω) : V ≃ₗ[K] V)
      (((spTransvection ω hAlt δ₂ c : SymplecticAut ω) : V ≃ₗ[K] V)
        (((spTransvection ω hAlt δ₁ c : SymplecticAut ω) : V ≃ₗ[K] V) δ₁)) = _
    simp only [spTransvection_apply, ω.add_left, ω.smul_left, hAlt.self_eq_zero, h21, zero_smul,
      smul_zero, add_zero, zero_add]
    calc _ = ((1 : K) - c ^ 2 * ω δ₁ δ₂ ^ 2) • δ₁ + (c * ω δ₁ δ₂) • δ₂ := by module
      _ = (c * ω δ₁ δ₂) • δ₂ := by rw [hcoeff, zero_smul, zero_add]
  have hB2 : ((B : SymplecticAut ω) : V ≃ₗ[K] V) δ₂ = (-(c * ω δ₁ δ₂)) • δ₁ := by
    have hcoeff1 : (-2 : K) * c * ω δ₁ δ₂ + c ^ 3 * ω δ₁ δ₂ ^ 3 = -(c * ω δ₁ δ₂) := by
      linear_combination (c * ω δ₁ δ₂) * hca
    have hcoeff2 : (1 : K) - c ^ 2 * ω δ₁ δ₂ ^ 2 = 0 := by linear_combination -hca
    change ((spTransvection ω hAlt δ₁ c : SymplecticAut ω) : V ≃ₗ[K] V)
      (((spTransvection ω hAlt δ₂ c : SymplecticAut ω) : V ≃ₗ[K] V)
        (((spTransvection ω hAlt δ₁ c : SymplecticAut ω) : V ≃ₗ[K] V) δ₂)) = _
    simp only [spTransvection_apply, ω.add_left, ω.smul_left, hAlt.self_eq_zero, h21, mul_zero,
      add_zero]
    calc _ = ((1 : K) - c ^ 2 * ω δ₁ δ₂ ^ 2) • δ₂ +
          ((-2 : K) * c * ω δ₁ δ₂ + c ^ 3 * ω δ₁ δ₂ ^ 3) • δ₁ := by module
      _ = (-(c * ω δ₁ δ₂)) • δ₁ := by rw [hcoeff2, hcoeff1, zero_smul, zero_add]
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp (hspan ▸ Submodule.mem_top : v ∈ _)
  change ((B : SymplecticAut ω) : V ≃ₗ[K] V)
    (((B : SymplecticAut ω) : V ≃ₗ[K] V) (a • δ₁ + b • δ₂)) = -(a • δ₁ + b • δ₂)
  rw [map_add, map_smul, map_smul, hB1, hB2, map_add, map_smul, map_smul, map_smul, map_smul,
    hB1, hB2]
  have ha : -(a * (c * ω δ₁ δ₂) ^ 2) = -a := by linear_combination -a * hca
  have hb : -(b * (c * ω δ₁ δ₂) ^ 2) = -b := by linear_combination -b * hca
  calc _ = (-(a * (c * ω δ₁ δ₂) ^ 2)) • δ₁ + (-(b * (c * ω δ₁ δ₂) ^ 2)) • δ₂ := by module
    _ = -(a • δ₁ + b • δ₂) := by rw [ha, hb]; module

end OddFiberTransvections

/-! ### Section 2: Scalar Endomorphism Rigidity & Absolute Irreducibility -/

section AbsoluteIrreducibility

variable {K : Type u} {U : Type v} [Field K] [AddCommGroup U] [Module K U]

private lemma mem_connected_span_ne_zero [Nontrivial U] {ω : BilinForm K U} (hAlt : ω.IsAlt)
    {S : Finset U} (hSpan : Submodule.span K (S : Set U) = ⊤)
    (hConn : (nonOrthoGraph ω hAlt S).Connected) {δ : U} (hδ : δ ∈ S) : δ ≠ 0 := by
  intro h0
  obtain ⟨v, hv0⟩ := exists_ne (0 : U)
  obtain ⟨s, hsS, hs0⟩ : ∃ s ∈ S, s ≠ 0 := by
    by_contra! hall
    have hbot : Submodule.span K (S : Set U) = ⊥ :=
      Submodule.span_eq_bot.mpr fun x hx ↦ hall x hx
    exact hv0 ((Submodule.mem_bot K).mp (hbot ▸ hSpan ▸ Submodule.mem_top))
  obtain ⟨p⟩ := hConn ⟨δ, hδ⟩ ⟨s, hsS⟩
  match p with
  | .nil => exact hs0 h0
  | .cons hadj _ =>
      rw [nonOrthoGraph_adj_iff] at hadj
      change ω δ _ ≠ 0 at hadj
      rw [h0, ω.zero_left] at hadj; exact hadj rfl
/-- **Endomorphism Scalar Rigidity (`End_G(U) = K · id`)**: for a connected spanning vanishing
cycle finset `S` on a nontrivial nondegenerate alternating space `(U, ω)`, every `K`-linear
endomorphism commuting with all transvections `T_{δ, c}` (`δ ∈ S`, `c ≠ 0`) is a scalar multiple
of `LinearMap.id`. -/
theorem end_eq_smul_id_of_connected_nonOrthoGraph [Nontrivial U] {ω : BilinForm K U}
    (hAlt : ω.IsAlt) (hN : ω.Nondegenerate) {S : Finset U}
    (hSpan : Submodule.span K (S : Set U) = ⊤) (hConn : (nonOrthoGraph ω hAlt S).Connected)
    {c : K} (hc : c ≠ 0) (A : Module.End K U)
    (hcomm : ∀ δ ∈ S,
      A ∘ₗ ((spTransvection ω hAlt δ c : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap =
        ((spTransvection ω hAlt δ c : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap ∘ₗ A) :
    ∃ lam : K, A = lam • LinearMap.id := by
  have hne : ∀ δ ∈ S, δ ≠ 0 := fun δ hδ ↦ mem_connected_span_ne_zero hAlt hSpan hConn hδ
  have hN_comm : ∀ δ ∈ S, ∀ x : U,
      A (c • (ω x δ • δ)) = c • (ω (A x) δ • δ) := fun δ hδ x ↦ by
    have h1 := LinearMap.congr_fun (hcomm δ hδ) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, spTransvection_apply,
      map_add] at h1
    exact add_left_cancel h1
  have heig : ∀ δ ∈ S, ∃ lam : K, A δ = lam • δ := fun δ hδ ↦ by
    have hmem : δ ∈ LinearMap.range
        (((spTransvection ω hAlt δ c : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap - LinearMap.id) :=
      (ker_and_range_spTransvection_sub_id ω hAlt δ hc).2 hN (hne δ hδ) ▸
        Submodule.mem_span_singleton_self δ
    obtain ⟨v, hv⟩ := hmem
    have hv' : c • (ω v δ • δ) = δ := by
      simpa only [LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, spTransvection_apply,
        LinearMap.id_apply, add_sub_cancel_left] using hv
    refine ⟨c * ω (A v) δ, ?_⟩
    conv_lhs => rw [← hv']
    rw [hN_comm δ hδ v, smul_smul]
  obtain ⟨⟨δ₀, hδ₀S⟩⟩ := hConn.nonempty
  obtain ⟨lam₀, hlam₀⟩ := heig δ₀ hδ₀S
  have hwalk : ∀ {a b : S}, (nonOrthoGraph ω hAlt S).Walk a b →
      A a.1 = lam₀ • a.1 → A b.1 = lam₀ • b.1 := fun pw ↦ by
    induction pw with
    | nil => exact id
    | @cons a m b hadj _ ih =>
        intro ha
        obtain ⟨lam_m, hm⟩ := heig m.1 m.2
        have hstep := hN_comm m.1 m.2 a.1
        rw [ha, map_smul, map_smul, hm, ω.smul_left, ← mul_smul, ← mul_smul, ← mul_smul] at hstep
        have hEq : c * ω a.1 m.1 * lam_m = c * (lam₀ * ω a.1 m.1) :=
          smul_left_injective K (hne m.1 m.2) hstep
        have hlm : lam_m = lam₀ :=
          mul_left_cancel₀ (mul_ne_zero hc hadj) (by linear_combination hEq)
        exact ih (hlm ▸ hm)
  refine ⟨lam₀, LinearMap.ext fun v ↦ ?_⟩
  refine Submodule.span_induction (p := fun w _ ↦ A w = (lam₀ • LinearMap.id) w)
    (fun s hs ↦ by obtain ⟨p⟩ := hConn ⟨δ₀, hδ₀S⟩ ⟨s, hs⟩; exact hwalk p hlam₀)
    (by simp) (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
    (fun r x _ hx ↦ by rw [map_smul, map_smul, hx]) (hSpan ▸ Submodule.mem_top)
/-- Base-changed bilinear form `ω_L` on `L ⊗[K] U` for any field extension `L / K`. -/
@[expose] def plBaseChangeBilinForm (L : Type w) [Field L] [Algebra K L] (ω : BilinForm K U) :
    BilinForm L (L ⊗[K] U) :=
  let rightMap : U →ₗ[K] Module.Dual L (L ⊗[K] U) :=
    { toFun := fun u ↦ ((Algebra.linearMap K L).comp (ω u)).liftBaseChange L
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c v => simp [map_add, mul_add]
        | add a₁ a₂ hx hy =>
            rw [map_add, hx, hy, ← map_add]
      map_smul' := fun r x ↦ LinearMap.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul c v =>
            simp only [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
              Algebra.linearMap_apply, RingHom.id_apply, LinearMap.smul_apply, map_smul,
              smul_eq_mul, Algebra.smul_def, map_mul]; ring
        | add a₁ a₂ hx hy =>
            rw [map_add, hx, hy, ← map_add] }
  rightMap.liftBaseChange L
/-- Evaluation of `plBaseChangeBilinForm L ω` on pure tensors. -/
@[simp] theorem plBaseChangeBilinForm_tmul (L : Type w) [Field L] [Algebra K L]
    (ω : BilinForm K U) (a b : L) (u v : U) :
    plBaseChangeBilinForm L ω (a ⊗ₜ[K] u) (b ⊗ₜ[K] v) = a * b * algebraMap K L (ω u v) := by
  simp only [plBaseChangeBilinForm, LinearMap.liftBaseChange_tmul, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, LinearMap.comp_apply, Algebra.linearMap_apply, smul_eq_mul]
  ring
/-- `plBaseChangeBilinForm L ω` is alternating whenever `ω` is alternating. -/
theorem plBaseChangeBilinForm_isAlt (L : Type w) [Field L] [Algebra K L]
    {ω : BilinForm K U} (hAlt : ω.IsAlt) : (plBaseChangeBilinForm L ω).IsAlt := by
  have hskew : ∀ x y : L ⊗[K] U,
      plBaseChangeBilinForm L ω x y + plBaseChangeBilinForm L ω y x = 0 := fun x y ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a u =>
        induction y using TensorProduct.inductionOn with
        | tmul b v =>
            rw [plBaseChangeBilinForm_tmul, plBaseChangeBilinForm_tmul, ← hAlt.neg_eq u v, map_neg]
            ring
        | add y₁ y₂ h1 h2 =>
            rw [(plBaseChangeBilinForm L ω).add_right, (plBaseChangeBilinForm L ω).add_left]
            linear_combination h1 + h2
    | add x₁ x₂ h1 h2 =>
        rw [(plBaseChangeBilinForm L ω).add_left, (plBaseChangeBilinForm L ω).add_right]
        linear_combination h1 + h2
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a u => rw [plBaseChangeBilinForm_tmul, hAlt.self_eq_zero u, map_zero, mul_zero]
  | add x y hx hy =>
      rw [(plBaseChangeBilinForm L ω).add_left, (plBaseChangeBilinForm L ω).add_right,
        (plBaseChangeBilinForm L ω).add_right, hx, hy, zero_add, add_zero, hskew x y]
/-- `plBaseChangeBilinForm L ω` is nondegenerate when `U` is finite-dimensional and `ω` is
alternating and nondegenerate. -/
theorem plBaseChangeBilinForm_nondegenerate (L : Type w) [Field L] [Algebra K L]
    [FiniteDimensional K U] {ω : BilinForm K U} (hAlt : ω.IsAlt) (hN : ω.Nondegenerate) :
    (plBaseChangeBilinForm L ω).Nondegenerate := by
  let b := Module.Free.chooseBasis K U
  let bL := b.baseChange L
  have hBflip_bij : Function.Bijective ω.flip := by
    have hinj : Function.Injective ω.flip := fun x y hxy ↦
      sub_eq_zero.mp (hN.2 _ fun u ↦ by simpa [sub_eq_zero] using LinearMap.congr_fun hxy u)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩
  have hl : LinearMap.SeparatingLeft (plBaseChangeBilinForm L ω) := fun z hz ↦ by
    apply bL.repr.injective; ext i₀
    obtain ⟨v₀, hv₀⟩ := hBflip_bij.2 (b.coord i₀)
    have h1 : plBaseChangeBilinForm L ω z (1 ⊗ₜ[K] v₀) = 0 := hz (1 ⊗ₜ[K] v₀)
    have hz_sum : z = ∑ i, bL.repr z i • (1 ⊗ₜ[K] b i) := by
      simpa only [bL, Module.Basis.baseChange_apply] using (bL.sum_repr z).symm
    conv_lhs at h1 => rw [hz_sum, map_sum]
    simp only [LinearMap.sum_apply,
      show ∀ i, plBaseChangeBilinForm L ω (bL.repr z i • (1 ⊗ₜ[K] b i)) (1 ⊗ₜ[K] v₀) =
          bL.repr z i * algebraMap K L (ω (b i) v₀) from fun i ↦ by
        rw [map_smul, LinearMap.smul_apply, plBaseChangeBilinForm_tmul, mul_one, one_mul,
          smul_eq_mul]] at h1
    have hcoord : ∀ i, ω (b i) v₀ = if i = i₀ then 1 else 0 := fun i ↦ by
      simpa [LinearMap.flip_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, eq_comm] using LinearMap.congr_fun hv₀ (b i)
    simpa [hcoord] using h1
  exact ⟨hl, fun z hz ↦ hl z fun w ↦ (plBaseChangeBilinForm_isAlt L hAlt).isRefl _ _ (hz w)⟩
/-- Base-change group hom `Sp(U, ω) →* Sp(L ⊗_K U, ω_L)` for any field extension `L / K`. -/
@[expose] def baseChangeSymplecticAut (L : Type w) [Field L] [Algebra K L]
    (ω : BilinForm K U) : SymplecticAut ω →* SymplecticAut (plBaseChangeBilinForm L ω) where
  toFun g := ⟨(g : U ≃ₗ[K] U).baseChange K L U U, fun x y ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a u =>
        induction y using TensorProduct.inductionOn with
        | tmul b v =>
            change plBaseChangeBilinForm L ω (a ⊗ₜ[K] (g : U ≃ₗ[K] U) u)
              (b ⊗ₜ[K] (g : U ≃ₗ[K] U) v) = plBaseChangeBilinForm L ω (a ⊗ₜ[K] u) (b ⊗ₜ[K] v)
            rw [plBaseChangeBilinForm_tmul, plBaseChangeBilinForm_tmul,
              symplecticAut_preserve g u v]
        | add y₁ y₂ h1 h2 =>
            rw [map_add, (plBaseChangeBilinForm L ω).add_right,
              (plBaseChangeBilinForm L ω).add_right,
              h1, h2]
    | add x₁ x₂ h1 h2 =>
        rw [map_add, (plBaseChangeBilinForm L ω).add_left, (plBaseChangeBilinForm L ω).add_left,
          h1, h2]⟩
  map_one' := Subtype.ext <| LinearEquiv.ext fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a u => rfl
    | add x₁ x₂ h1 h2 => rw [map_add, h1, h2]; rfl
  map_mul' g₁ g₂ := Subtype.ext <| LinearEquiv.ext fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a u => rfl
    | add x₁ x₂ h1 h2 => rw [map_add, map_add, h1, h2]
/-- Base change sends `spTransvection ω hAlt δ c` to the transvection along `1 ⊗ₜ δ` at `c`. -/
theorem baseChangeSymplecticAut_spTransvection (L : Type w) [Field L] [Algebra K L]
    (ω : BilinForm K U) (hAlt : ω.IsAlt) (δ : U) (c : K) :
    baseChangeSymplecticAut L ω (spTransvection ω hAlt δ c) =
      spTransvection (plBaseChangeBilinForm L ω) (plBaseChangeBilinForm_isAlt L hAlt)
        ((1 : L) ⊗ₜ[K] δ) (algebraMap K L c) := by
  refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
      change a ⊗ₜ[K] (u + c • (ω u δ • δ)) =
        a ⊗ₜ[K] u + algebraMap K L c •
          (plBaseChangeBilinForm L ω (a ⊗ₜ[K] u) ((1 : L) ⊗ₜ[K] δ) • ((1 : L) ⊗ₜ[K] δ))
      rw [plBaseChangeBilinForm_tmul, mul_one, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul, ← algebraMap_smul L c, ← algebraMap_smul L (ω u δ),
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        TensorProduct.smul_tmul']
      congr 1; congr 1; ring
  | add x₁ x₂ h1 h2 => rw [map_add, map_add, h1, h2]
/-- **Absolute Irreducibility of Connected Symplectic Transvection Monodromy**:
over any field `K` and finite-dimensional nontrivial nondegenerate `(U, ω)`, if `S` spans `U`
with connected `nonOrthoGraph`, then for EVERY field extension `L / K` the discrete monodromy
group `G = vanishingMonodromyGroup ω hAlt S c` (`c ≠ 0`) acts irreducibly on `L ⊗[K] U` and has
trivial scalar centralizer `End_{L[G]}(L ⊗[K] U) = L · id`. -/
theorem actsIrreducibly_baseChange_of_connected_nonOrthoGraph (L : Type w) [Field L] [Algebra K L]
    [FiniteDimensional K U] [Nontrivial U] {ω : BilinForm K U} (hAlt : ω.IsAlt)
    (hN : ω.Nondegenerate) {S : Finset U} (hSpan : Submodule.span K (S : Set U) = ⊤)
    (hConn : (nonOrthoGraph ω hAlt S).Connected) {c : K} (hc : c ≠ 0) :
    ActsIrreducibly (Subgroup.map (baseChangeSymplecticAut L ω)
      (vanishingMonodromyGroup ω hAlt (S : Set U) c)) ∧
    (∀ A : Module.End L (L ⊗[K] U),
      (∀ g ∈ Subgroup.map (baseChangeSymplecticAut L ω)
          (vanishingMonodromyGroup ω hAlt (S : Set U) c),
        A ∘ₗ (g : (L ⊗[K] U) ≃ₗ[L] (L ⊗[K] U)).toLinearMap =
          (g : (L ⊗[K] U) ≃ₗ[L] (L ⊗[K] U)).toLinearMap ∘ₗ A) →
      ∃ lam : L, A = lam • LinearMap.id) := by
  classical
  let ωL := plBaseChangeBilinForm L ω
  let hAltL := plBaseChangeBilinForm_isAlt L hAlt
  let hNL := plBaseChangeBilinForm_nondegenerate L hAlt hN
  let ι : U → L ⊗[K] U := fun u ↦ (1 : L) ⊗ₜ[K] u
  let SL : Finset (L ⊗[K] U) := S.image ι
  have hntL : Nontrivial (L ⊗[K] U) := by
    have hne : Nonempty (Fin (Module.finrank K U)) :=
      Fin.pos_iff_nonempty.mp (Module.finrank_pos_iff.mpr inferInstance)
    let b' := Module.finBasis K U
    exact ⟨⟨0, (b'.baseChange L) hne.some,
      fun h0 ↦ (b'.baseChange L).ne_zero hne.some h0.symm⟩⟩
  have hSpanL : Submodule.span L (SL : Set (L ⊗[K] U)) = ⊤ := Submodule.eq_top_iff'.mpr fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a u =>
        have h1u : (1 : L) ⊗ₜ[K] u ∈ Submodule.span L (SL : Set (L ⊗[K] U)) :=
          Submodule.span_induction (p := fun w _ ↦ (1 : L) ⊗ₜ[K] w ∈ _)
            (fun s hs ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem ι hs)))
            (by rw [TensorProduct.tmul_zero]; exact zero_mem _)
            (fun x y _ _ hx hy ↦ by rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy)
            (fun r x _ hx ↦ by
              rw [TensorProduct.tmul_smul, ← algebraMap_smul L r]
              exact Submodule.smul_mem _ _ hx) (hSpan ▸ Submodule.mem_top)
        simpa [TensorProduct.smul_tmul'] using Submodule.smul_mem _ a h1u
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  have hConnL : (nonOrthoGraph ωL hAltL SL).Connected := by
    let φ : nonOrthoGraph ω hAlt S →g nonOrthoGraph ωL hAltL SL :=
      ⟨fun x ↦ ⟨ι x.1, Finset.mem_image_of_mem ι x.2⟩, fun h ↦ by
        rw [nonOrthoGraph_adj_iff]
        change plBaseChangeBilinForm L ω ((1 : L) ⊗ₜ[K] _) ((1 : L) ⊗ₜ[K] _) ≠ 0
        rw [plBaseChangeBilinForm_tmul, one_mul, one_mul]
        exact (map_ne_zero (algebraMap K L)).mpr h⟩
    obtain ⟨x₀⟩ := hConn.nonempty
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨φ x₀⟩ }
    obtain ⟨a, haS, haeq⟩ := Finset.mem_image.mp u.2
    obtain ⟨b, hbS, hbeq⟩ := Finset.mem_image.mp v.2
    obtain ⟨p⟩ := hConn ⟨a, haS⟩ ⟨b, hbS⟩
    exact (Subtype.ext haeq : φ ⟨a, haS⟩ = u) ▸ (Subtype.ext hbeq : φ ⟨b, hbS⟩ = v) ▸ ⟨p.map φ⟩
  have hcL : algebraMap K L c ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hc
  have hTr : ∀ δL ∈ SL, spTransvection ωL hAltL δL (algebraMap K L c) ∈
      Subgroup.map (baseChangeSymplecticAut L ω)
        (vanishingMonodromyGroup ω hAlt (S : Set U) c) := fun δL hδL ↦ by
    obtain ⟨δ, hδS, rfl⟩ := Finset.mem_image.mp hδL
    exact ⟨spTransvection ω hAlt δ c, Subgroup.subset_closure ⟨δ, hδS, rfl⟩,
      baseChangeSymplecticAut_spTransvection L ω hAlt δ c⟩
  exact ⟨actsIrreducibly_of_connected_nonOrthoGraph_param hAltL hNL hSpanL hConnL hcL hTr,
    fun A hA ↦ end_eq_smul_id_of_connected_nonOrthoGraph hAltL hNL hSpanL hConnL hcL A
      fun δL hδL ↦ hA _ (hTr δL hδL)⟩

end AbsoluteIrreducibility

/-! ### Section 3: Polynomial Zariski Closure & Kazhdan–Margulis Zariski-Density -/

section ZariskiClosureKazhdanMargulis

variable {K : Type u} {U : Type v} [Field K] [AddCommGroup U] [Module K U]

/-- Evaluation of a matrix-entry polynomial `P : MvPolynomial (ι × ι) K` at `g : Module.End K U`
in basis `b`. -/
@[expose] def sympMatrixEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K U) (P : MvPolynomial (ι × ι) K) (g : Module.End K U) : K :=
  MvPolynomial.aeval (fun ij : ι × ι ↦ LinearMap.toMatrix b b g ij.1 ij.2) P
private def mulLeftPolyHom {ι : Type*} [Fintype ι] (A : Matrix ι ι K) :
    MvPolynomial (ι × ι) K →ₐ[K] MvPolynomial (ι × ι) K :=
  MvPolynomial.aeval fun ij ↦ ∑ k : ι, MvPolynomial.C (A ij.1 k) * MvPolynomial.X (k, ij.2)
private def mulRightPolyHom {ι : Type*} [Fintype ι] (A : Matrix ι ι K) :
    MvPolynomial (ι × ι) K →ₐ[K] MvPolynomial (ι × ι) K :=
  MvPolynomial.aeval fun ij ↦ ∑ k : ι, MvPolynomial.X (ij.1, k) * MvPolynomial.C (A k ij.2)
private def sympInvPolyHom {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι K) :
    MvPolynomial (ι × ι) K →ₐ[K] MvPolynomial (ι × ι) K :=
  MvPolynomial.aeval fun ij ↦ ∑ k : ι, ∑ l : ι,
    MvPolynomial.C (J⁻¹ ij.1 k) * MvPolynomial.X (l, k) * MvPolynomial.C (J l ij.2)
private lemma aeval_mulLeftPolyHom {ι : Type*} [Fintype ι] (A M : Matrix ι ι K)
    (P : MvPolynomial (ι × ι) K) :
    MvPolynomial.aeval (fun ij : ι × ι ↦ M ij.1 ij.2) (mulLeftPolyHom A P) =
      MvPolynomial.aeval (fun ij : ι × ι ↦ (A * M) ij.1 ij.2) P :=
  AlgHom.congr_fun (show (MvPolynomial.aeval (fun ij : ι × ι ↦ M ij.1 ij.2)).comp
      (mulLeftPolyHom A) = MvPolynomial.aeval (fun ij : ι × ι ↦ (A * M) ij.1 ij.2) from
    MvPolynomial.algHom_ext fun ij ↦ by
      simp only [mulLeftPolyHom, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul,
        MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, Matrix.mul_apply]) P
private lemma aeval_mulRightPolyHom {ι : Type*} [Fintype ι] (A M : Matrix ι ι K)
    (P : MvPolynomial (ι × ι) K) :
    MvPolynomial.aeval (fun ij : ι × ι ↦ M ij.1 ij.2) (mulRightPolyHom A P) =
      MvPolynomial.aeval (fun ij : ι × ι ↦ (M * A) ij.1 ij.2) P :=
  AlgHom.congr_fun (show (MvPolynomial.aeval (fun ij : ι × ι ↦ M ij.1 ij.2)).comp
      (mulRightPolyHom A) = MvPolynomial.aeval (fun ij : ι × ι ↦ (M * A) ij.1 ij.2) from
    MvPolynomial.algHom_ext fun ij ↦ by
      simp only [mulRightPolyHom, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul,
        MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, Matrix.mul_apply]) P
private lemma aeval_sympInvPolyHom {ι : Type*} [Fintype ι] [DecidableEq ι] (J M : Matrix ι ι K)
    (P : MvPolynomial (ι × ι) K) :
    MvPolynomial.aeval (fun ij : ι × ι ↦ M ij.1 ij.2) (sympInvPolyHom J P) =
      MvPolynomial.aeval (fun ij : ι × ι ↦ (J⁻¹ * M.transpose * J) ij.1 ij.2) P :=
  AlgHom.congr_fun (show (MvPolynomial.aeval (fun ij : ι × ι ↦ M ij.1 ij.2)).comp
      (sympInvPolyHom J) =
        MvPolynomial.aeval (fun ij : ι × ι ↦ (J⁻¹ * M.transpose * J) ij.1 ij.2) from
    MvPolynomial.algHom_ext fun ij ↦ by
      simp only [sympInvPolyHom, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul,
        MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]) P
private lemma gramMatrix_det_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K U) {ω : BilinForm K U} (hN : ω.Nondegenerate) :
    IsUnit (Matrix.of fun i j : ι ↦ ω (b i) (b j)).det := by
  set J : Matrix ι ι K := Matrix.of fun i j ↦ ω (b i) (b j)
  refine isUnit_iff_ne_zero.mpr fun hdet ↦ ?_
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let y : U := ∑ j : ι, v j • b j
  have hy_ne : y ≠ 0 := fun hy0 ↦
    hv_ne (funext fun j ↦ Fintype.linearIndependent_iff.mp b.linearIndependent v hy0 j)
  refine hy_ne (hN.2 y fun x ↦ ?_)
  change ω.flip y x = 0
  rw [← b.sum_repr x, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  have hi := congrFun hv_eq i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, J, Matrix.of_apply] at hi
  change ω (b i) y = 0
  simpa only [y, map_sum, map_smul, smul_eq_mul, mul_comm] using hi
private lemma toMatrix_symplecticAut_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K U) {ω : BilinForm K U} (hN : ω.Nondegenerate) (g : SymplecticAut ω) :
    let J : Matrix ι ι K := Matrix.of fun i j ↦ ω (b i) (b j)
    LinearMap.toMatrix b b (((g⁻¹ : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap) =
      J⁻¹ * (LinearMap.toMatrix b b ((g : U ≃ₗ[K] U).toLinearMap)).transpose * J := by
  intro J
  let M := LinearMap.toMatrix b b ((g : U ≃ₗ[K] U).toLinearMap)
  let Minv := LinearMap.toMatrix b b (((g⁻¹ : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap)
  have hMJM : M.transpose * J * M = J := by
    ext i j
    have hgi : (g : U ≃ₗ[K] U) (b i) = ∑ k : ι, M k i • b k := by
      conv_lhs => rw [← b.sum_repr ((g : U ≃ₗ[K] U) (b i))]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [M, LinearMap.toMatrix_apply]; rfl
    have hgj : (g : U ≃ₗ[K] U) (b j) = ∑ l : ι, M l j • b l := by
      conv_lhs => rw [← b.sum_repr ((g : U ≃ₗ[K] U) (b j))]
      exact Finset.sum_congr rfl fun l _ ↦ by simp only [M, LinearMap.toMatrix_apply]; rfl
    have hpres := symplecticAut_preserve g (b i) (b j)
    rw [hgi, hgj, map_sum] at hpres
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul] at hpres
    change (M.transpose * J * M) i j = ω (b i) (b j)
    rw [← hpres]; simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hJunit : IsUnit J.det := gramMatrix_det_isUnit b hN
  have hmul : M * Minv = 1 := by
    rw [← LinearMap.toMatrix_mul, show ((g : U ≃ₗ[K] U).toLinearMap *
        ((g⁻¹ : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap) = LinearMap.id from
      LinearMap.ext fun x ↦ (g : U ≃ₗ[K] U).apply_symm_apply x, LinearMap.toMatrix_id]
  have hleft : (J⁻¹ * M.transpose * J) * M = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc M.transpose J M, hMJM,
      Matrix.nonsing_inv_mul _ hJunit]
  calc Minv = 1 * Minv := (Matrix.one_mul Minv).symm
    _ = ((J⁻¹ * M.transpose * J) * M) * Minv := by rw [hleft]
    _ = (J⁻¹ * M.transpose * J) * (M * Minv) := Matrix.mul_assoc _ _ _
    _ = J⁻¹ * M.transpose * J := by rw [hmul, Matrix.mul_one]
/-- **Polynomial Zariski Closure inside `Sp(U, ω)`**: the subgroup of `SymplecticAut ω` cut out
by all matrix-entry polynomials vanishing on `H` (subgroup closure uses `g⁻¹ = J⁻¹ gᵀ J`). -/
@[expose] def sympZariskiClosure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K U) {ω : BilinForm K U} (hN : ω.Nondegenerate)
    (H : Subgroup (SymplecticAut ω)) : Subgroup (SymplecticAut ω) where
  carrier := {h | ∀ P : MvPolynomial (ι × ι) K,
    (∀ g ∈ H, sympMatrixEval b P (g : U ≃ₗ[K] U).toLinearMap = 0) →
    sympMatrixEval b P (h : U ≃ₗ[K] U).toLinearMap = 0}
  one_mem' P hP := hP 1 H.one_mem
  mul_mem' {h₁ h₂} hh₁ hh₂ P hP := by
    have hstep1 : ∀ g ∈ H,
        sympMatrixEval b (mulLeftPolyHom (LinearMap.toMatrix b b (h₁ : U ≃ₗ[K] U).toLinearMap) P)
          (g : U ≃ₗ[K] U).toLinearMap = 0 := fun g hg ↦ by
      rw [sympMatrixEval, aeval_mulLeftPolyHom, ← LinearMap.toMatrix_mul]
      have hR : ∀ x ∈ H, sympMatrixEval b
          (mulRightPolyHom (LinearMap.toMatrix b b (g : U ≃ₗ[K] U).toLinearMap) P)
          (x : U ≃ₗ[K] U).toLinearMap = 0 := fun x hx ↦ by
        rw [sympMatrixEval, aeval_mulRightPolyHom, ← LinearMap.toMatrix_mul]
        exact hP (x * g) (H.mul_mem hx hg)
      have hh1 := hh₁ _ hR
      rwa [sympMatrixEval, aeval_mulRightPolyHom, ← LinearMap.toMatrix_mul] at hh1
    have h2 := hh₂ _ hstep1
    rwa [sympMatrixEval, aeval_mulLeftPolyHom, ← LinearMap.toMatrix_mul] at h2
  inv_mem' {h} hh P hP := by
    set J : Matrix ι ι K := Matrix.of fun i j ↦ ω (b i) (b j)
    have hinv : ∀ g ∈ H,
        sympMatrixEval b (sympInvPolyHom J P) (g : U ≃ₗ[K] U).toLinearMap = 0 := fun g hg ↦ by
      rw [sympMatrixEval, aeval_sympInvPolyHom, ← toMatrix_symplecticAut_inv b hN g]
      exact hP g⁻¹ (H.inv_mem hg)
    have hh_eval := hh _ hinv
    rwa [sympMatrixEval, aeval_sympInvPolyHom, ← toMatrix_symplecticAut_inv b hN h] at hh_eval
/-- Membership characterization for `sympZariskiClosure`. -/
theorem mem_sympZariskiClosure_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K U) {ω : BilinForm K U} (hN : ω.Nondegenerate)
    {H : Subgroup (SymplecticAut ω)} {h : SymplecticAut ω} :
    h ∈ sympZariskiClosure b hN H ↔
      ∀ P : MvPolynomial (ι × ι) K,
        (∀ g ∈ H, sympMatrixEval b P (g : U ≃ₗ[K] U).toLinearMap = 0) →
        sympMatrixEval b P (h : U ≃ₗ[K] U).toLinearMap = 0 :=
  Iff.rfl
/-- Every subgroup is contained in its Zariski closure: `H ≤ sympZariskiClosure b hN H`. -/
theorem le_sympZariskiClosure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K U) {ω : BilinForm K U} (hN : ω.Nondegenerate)
    (H : Subgroup (SymplecticAut ω)) : H ≤ sympZariskiClosure b hN H :=
  fun _ hg _ hP ↦ hP _ hg
private lemma sympZariskiClosure_le_of_basis {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e₁ : Module.Basis ι₁ K U) (e₂ : Module.Basis ι₂ K U)
    {ω : BilinForm K U} (hN : ω.Nondegenerate) (H : Subgroup (SymplecticAut ω)) :
    sympZariskiClosure e₁ hN H ≤ sympZariskiClosure e₂ hN H := fun h hh P hP ↦ by
  let C₁₂ : Matrix ι₂ ι₁ K := LinearMap.toMatrix e₁ e₂ LinearMap.id
  let C₂₁ : Matrix ι₁ ι₂ K := LinearMap.toMatrix e₂ e₁ LinearMap.id
  let pull : MvPolynomial (ι₂ × ι₂) K →ₐ[K] MvPolynomial (ι₁ × ι₁) K :=
    MvPolynomial.aeval fun ij : ι₂ × ι₂ ↦
      ∑ r : ι₁, ∑ s : ι₁, MvPolynomial.C (C₁₂ ij.1 r) * MvPolynomial.X (r, s) *
        MvPolynomial.C (C₂₁ s ij.2)
  have heval : ∀ g : Module.End K U,
      sympMatrixEval e₁ (pull P) g = sympMatrixEval e₂ P g := fun g ↦ by
    have hmat : LinearMap.toMatrix e₂ e₂ g = C₁₂ * LinearMap.toMatrix e₁ e₁ g * C₂₁ := by
      rw [← LinearMap.toMatrix_comp e₁ e₁ e₂ LinearMap.id g,
        ← LinearMap.toMatrix_comp e₂ e₁ e₂ (LinearMap.id.comp g) LinearMap.id]
      simp
    exact AlgHom.congr_fun (show (MvPolynomial.aeval fun rs : ι₁ × ι₁ ↦
        LinearMap.toMatrix e₁ e₁ g rs.1 rs.2).comp pull =
          MvPolynomial.aeval fun ij : ι₂ × ι₂ ↦ LinearMap.toMatrix e₂ e₂ g ij.1 ij.2 from
      MvPolynomial.algHom_ext fun ij ↦ by
        simp only [pull, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul,
          MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hmat, Matrix.mul_apply,
          Finset.sum_mul]
        rw [Finset.sum_comm]) P
  rw [← heval]
  exact hh (pull P) fun g hg ↦ (heval _).trans (hP g hg)
/-- Basis independence of `sympZariskiClosure`: changing basis conjugates matrix entries by a
linear polynomial, preserving the Zariski closure subgroup identically. -/
theorem sympZariskiClosure_basis_indep {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (b₁ : Module.Basis ι₁ K U) (b₂ : Module.Basis ι₂ K U)
    {ω : BilinForm K U} (hN : ω.Nondegenerate) (H : Subgroup (SymplecticAut ω)) :
    sympZariskiClosure b₁ hN H = sympZariskiClosure b₂ hN H :=
  le_antisymm (sympZariskiClosure_le_of_basis b₁ b₂ hN H)
    (sympZariskiClosure_le_of_basis b₂ b₁ hN H)
/-- **One-Parameter Zariski Closure of Cyclic Transvection Powers**: in characteristic zero, if
`spTransvection ω hAlt δ c ∈ H` with `c ≠ 0`, then the entire one-parameter subgroup
`{spTransvection ω hAlt δ t | t ∈ K}` lies in `sympZariskiClosure b hN H`. -/
theorem spTransvection_mem_sympZariskiClosure_of_mem [CharZero K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι K U) {ω : BilinForm K U} (hAlt : ω.IsAlt)
    (hN : ω.Nondegenerate) {H : Subgroup (SymplecticAut ω)} {δ : U} {c : K} (hc : c ≠ 0)
    (hmem : spTransvection ω hAlt δ c ∈ H) (t : K) :
    spTransvection ω hAlt δ t ∈ sympZariskiClosure b hN H := by
  classical
  intro P hP
  let N : Matrix ι ι K := LinearMap.toMatrix b b (symplecticPLVariation ω δ 1)
  let lineP : Polynomial K := MvPolynomial.aeval (fun ij : ι × ι ↦
    Polynomial.C ((1 : Matrix ι ι K) ij.1 ij.2) + Polynomial.C (N ij.1 ij.2) * Polynomial.X) P
  have hline : ∀ s : K, Polynomial.eval s lineP =
      sympMatrixEval b P ((spTransvection ω hAlt δ s : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap :=
    fun s ↦ by
      have hmat : LinearMap.toMatrix b b
          ((spTransvection ω hAlt δ s : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap =
          (1 : Matrix ι ι K) + s • N := by
        have hlin : ((spTransvection ω hAlt δ s : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap =
            LinearMap.id + s • symplecticPLVariation ω δ 1 := by
          ext v; simp [spTransvection_apply]
        rw [hlin, map_add, LinearMap.toMatrix_id, map_smul]
      have h1 : Polynomial.aeval s lineP =
          sympMatrixEval b P ((spTransvection ω hAlt δ s : SymplecticAut ω) :
            U ≃ₗ[K] U).toLinearMap :=
        AlgHom.congr_fun (show (Polynomial.aeval s).comp (MvPolynomial.aeval fun ij : ι × ι ↦
            Polynomial.C ((1 : Matrix ι ι K) ij.1 ij.2) +
              Polynomial.C (N ij.1 ij.2) * Polynomial.X) =
            MvPolynomial.aeval fun ij : ι × ι ↦ LinearMap.toMatrix b b
              ((spTransvection ω hAlt δ s : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap ij.1 ij.2 from
          MvPolynomial.algHom_ext fun ij ↦ by
            simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
              Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
              hmat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]) P
      simpa only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self,
        Polynomial.map_id] using h1
  have hroots : ∀ n : ℕ, Polynomial.eval ((n : K) * c) lineP = 0 := fun n ↦ by
    rw [hline]
    have hpow : spTransvection ω hAlt δ ((n : K) * c) = spTransvection ω hAlt δ c ^ n := by
      induction n with
      | zero => rw [Nat.cast_zero, zero_mul, spTransvection_zero_right, pow_zero]
      | succ k ih => rw [pow_succ, ← ih, ← spTransvection_add]; congr 1; push_cast; ring
    rw [hpow]
    exact hP _ (H.pow_mem hmem n)
  have hzero : lineP = 0 := by
    by_contra hne
    let pts : Finset K := (Finset.range (lineP.natDegree + 1)).image fun n : ℕ ↦ (n : K) * c
    have hinj : Function.Injective (fun n : ℕ ↦ (n : K) * c) := fun m n hmn ↦
      Nat.cast_injective (mul_right_cancel₀ hc hmn)
    have hcard : pts.card = lineP.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hsub : pts ⊆ lineP.roots.toFinset := fun x hx ↦ by
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hroots n))
    have hle : pts.card ≤ lineP.natDegree :=
      ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
        (Polynomial.card_roots' lineP)
    omega
  rw [← hline t, hzero, Polynomial.eval_zero]
/-- **Kazhdan–Margulis Zariski-Density Theorem for Discrete Symplectic Transvection Groups**
(*SGA 7 II*, Exp. XVIII, §5 / Deligne *Weil I*, §5.10): over any characteristic-zero field `K`,
if `S` spans finite-dimensional `(U, ω)` with connected `nonOrthoGraph` and `c ≠ 0`, then the
discrete monodromy group `G = vanishingMonodromyGroup ω hAlt S c = ⟨T_{δ, c} | δ ∈ S⟩` is
Zariski-dense in the full symplectic group `Sp(U, ω)`: `sympZariskiClosure b hN G = ⊤`. -/
theorem kazhdanMargulis_zariskiClosure_eq_top [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K U) {ω : BilinForm K U} (hAlt : ω.IsAlt) (hN : ω.Nondegenerate)
    {S : Finset U} (hSpan : Submodule.span K (S : Set U) = ⊤)
    (hConn : (nonOrthoGraph ω hAlt S).Connected) {c : K} (hc : c ≠ 0) :
    sympZariskiClosure b hN (vanishingMonodromyGroup ω hAlt (S : Set U) c) = ⊤ := by
  have _ : Module.Finite K U := Module.Finite.of_basis b
  have hle : spTransvectionSubgroupOn ω hAlt (S : Set U) ≤
      sympZariskiClosure b hN (vanishingMonodromyGroup ω hAlt (S : Set U) c) := by
    change Subgroup.closure {t | ∃ δ ∈ (S : Set U), ∃ s : K, t = spTransvection ω hAlt δ s} ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨δ, hδ, t, rfl⟩
    exact spTransvection_mem_sympZariskiClosure_of_mem b hAlt hN hc
      (Subgroup.subset_closure
        (⟨δ, hδ, rfl⟩ : spTransvection ω hAlt δ c ∈
          {u | ∃ δ ∈ (S : Set U), u = spTransvection ω hAlt δ c})) t
  exact eq_top_iff.mpr ((spTransvectionSubgroupOn_eq_top_of_connected_span hAlt hN hSpan hConn).2
    ▸ hle)

end ZariskiClosureKazhdanMargulis

/-! ### Section 4: Tensor-Power Invariants, Coinvariants, Contractions, and Casimir Scaling -/

section TensorPowerInvariantsAndCasimir

variable {K : Type u} {U : Type v} [Field K] [AddCommGroup U] [Module K U]

/-- Canonical group isomorphism between `SymplecticAut ω` and `CurveSheafTrace.symplecticSubgroup`.
-/
@[expose] def sympAutEquivSymplecticSubgroup (ω : BilinForm K U) :
    SymplecticAut ω ≃* symplecticSubgroup K U ω where
  toFun g := ⟨⟨(g : U ≃ₗ[K] U).toLinearMap, (g : U ≃ₗ[K] U).symm.toLinearMap,
      (g : U ≃ₗ[K] U).comp_symm, (g : U ≃ₗ[K] U).symm_comp⟩, g.2⟩
  invFun g := ⟨LinearEquiv.ofLinearMap g.1.1 g.1.inv g.1.val_inv g.1.inv_val, g.2⟩
  left_inv _ := Subtype.ext (LinearEquiv.ext fun _ ↦ rfl)
  right_inv _ := Subtype.ext (Units.ext (LinearMap.ext fun _ ↦ rfl))
  map_mul' _ _ := Subtype.ext (Units.ext (LinearMap.ext fun _ ↦ rfl))
/-- Defining `K`-representation of a subgroup `H ≤ SymplecticAut ω` on `U`. -/
@[expose] def sympAutSubgroupRep (ω : BilinForm K U) (H : Subgroup (SymplecticAut ω)) :
    Representation K H U where
  toFun h := ((h.1 : SymplecticAut ω) : U ≃ₗ[K] U).toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
private lemma exists_dual_ne_zero_of_notMem {W : Type*} [AddCommGroup W] [Module K W]
    (S : Submodule K W) {v : W} (hv : v ∉ S) :
    ∃ φ : Module.Dual K W, S ≤ LinearMap.ker φ ∧ φ v ≠ 0 := by
  let q : W ⧸ S := S.mkQ v
  have hq : q ≠ 0 := fun h0 ↦ hv ((Submodule.Quotient.mk_eq_zero S).mp h0)
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (K ∙ q)
  let proj : (W ⧸ S) →ₗ[K] (K ∙ q) := Submodule.projectionOnto (K ∙ q) T hT
  let coord : (K ∙ q) →ₗ[K] K :=
    (LinearEquiv.toSpanNonzeroSingleton K (W ⧸ S) q hq).symm.toLinearMap
  refine ⟨(coord.comp proj).comp S.mkQ, fun x hx ↦ ?_, ?_⟩
  · rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
      show S.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hx, map_zero, map_zero]
  · change coord (proj q) ≠ 0
    have hpq : proj q = ⟨q, Submodule.mem_span_singleton_self q⟩ :=
      Submodule.projectionOnto_apply_left hT ⟨q, Submodule.mem_span_singleton_self q⟩
    rw [hpq]
    have h1 : coord ⟨q, Submodule.mem_span_singleton_self q⟩ = 1 :=
      (LinearEquiv.symm_apply_eq _).mpr (by simp)
    rw [h1]; exact one_ne_zero
private lemma sympPair_update_other {k : ℕ} (σ : Equiv.Perm (Fin (2 * k))) (i : Fin (2 * k))
    {j : Fin k} (hj : j ≠ ⟨(σ.symm i).1 / 2, by omega⟩) :
    σ ⟨2 * j.1, by omega⟩ ≠ i ∧ σ ⟨2 * j.1 + 1, by omega⟩ ≠ i := by
  have hjne : j.1 ≠ (σ.symm i).1 / 2 := fun h ↦ hj (Fin.ext h)
  refine ⟨fun h ↦ hjne ?_, fun h ↦ hjne ?_⟩
  · have := congrArg Fin.val (σ.symm_apply_eq.mpr h.symm); dsimp at this; omega
  · have := congrArg Fin.val (σ.symm_apply_eq.mpr h.symm); dsimp at this; omega
private lemma sympPair_update_eq {k : ℕ} [DecidableEq (Fin (2 * k))] (ω : BilinForm K U)
    (σ : Equiv.Perm (Fin (2 * k))) (v : Fin (2 * k) → U) (i : Fin (2 * k)) (w : U) :
    let p := σ.symm i; let j₀ : Fin k := ⟨p.1 / 2, by omega⟩
    (∏ j : Fin k, ω (Function.update v i w (σ ⟨2 * j.1, by omega⟩))
        (Function.update v i w (σ ⟨2 * j.1 + 1, by omega⟩))) =
      (if p.1 % 2 = 0 then ω w (v (σ ⟨2 * j₀.1 + 1, by omega⟩))
        else ω (v (σ ⟨2 * j₀.1, by omega⟩)) w) *
      ∏ j ∈ Finset.univ.erase j₀,
        ω (v (σ ⟨2 * j.1, by omega⟩)) (v (σ ⟨2 * j.1 + 1, by omega⟩)) := by
  intro p j₀
  rw [(Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)).symm]
  congr 1
  · by_cases hev : p.1 % 2 = 0
    · have h0 : σ ⟨2 * j₀.1, by omega⟩ = i :=
        (congrArg σ (Fin.ext (by dsimp [j₀]; omega) : _ = p)).trans (Equiv.apply_symm_apply σ i)
      have h1 : σ ⟨2 * j₀.1 + 1, by omega⟩ ≠ i := fun h ↦ by
        have := congrArg Fin.val (σ.symm_apply_eq.mpr h.symm); dsimp [j₀, p] at *; omega
      simp [hev, h0, h1]
    · have h0 : σ ⟨2 * j₀.1, by omega⟩ ≠ i := fun h ↦ by
        have := congrArg Fin.val (σ.symm_apply_eq.mpr h.symm); dsimp [j₀, p] at *; omega
      have h1 : σ ⟨2 * j₀.1 + 1, by omega⟩ = i :=
        (congrArg σ (Fin.ext (by dsimp [j₀]; omega) : _ = p)).trans (Equiv.apply_symm_apply σ i)
      simp [hev, h0, h1]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    obtain ⟨h1, h2⟩ := sympPair_update_other σ i (Finset.mem_erase.mp hj).1
    simp [h1, h2]
/-- Central involution `-I ∈ symplecticSubgroup K U ω`. -/
@[expose] def negIdSymplecticSubgroup (ω : BilinForm K U) : symplecticSubgroup K U ω :=
  ⟨⟨-LinearMap.id, -LinearMap.id, by ext x; simp, by ext x; simp⟩, fun u v ↦ by
    change ω (-u) (-v) = ω u v; rw [ω.neg_left, ω.neg_right, neg_neg]⟩

end TensorPowerInvariantsAndCasimir

end PaperLib.AlgebraicGeometry.Cohomology.Etale
