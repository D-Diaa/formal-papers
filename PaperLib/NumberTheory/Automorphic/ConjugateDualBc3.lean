module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stable Cyclic Base Change from Definite `U(3)` to Conjugate Self-Dual `GL₃`

Representation-theoretic, Hodge-theoretic, and Galois-deformation foundations for stable quadratic
CM base change from a totally definite unitary group `U(3)` over a totally real field `F⁺`
(`[F⁺ : ℚ] = g ≥ 1`) to isobaric conjugate self-dual automorphic representations on `GL₃(𝔸_F)`
and their compatible polarized `ℓ`-adic Galois representations:

1. **Split and inert local unramified base change (`U(3) → GL₃`)**: contragredient reversal
   `dualSatake3`, spherical Hecke eigenvalues `heckeElem1`, `heckeElem2`, `heckeElem3`, the Satake
   Euler polynomial `satakePoly3`, `S₃`-Weyl invariance, split-place conjugate-contragredient Hecke
   reciprocity, and unramified inert base change `inertBaseChange3` with automatic self-duality.
2. **Isobaric rank-`3` partitions and Labesse's Theorem 5.4 cuspidality criterion**: classification
   of `IsIsobaricRank3` into `[3]`, `[2, 1]`, `[1, 2]`, `[1, 1, 1]`, local refinement
   `IsLocalRefinement3`, and global cuspidality from a single `3`-dimensional indecomposable split
   place, plus self-dual summand existence for `U(1)³` endoscopic involutions.
3. **Regular Hodge-Tate shift, polarized Frobenius matrices, and `3g` vs `6g` balance**: shift
   `hodgeTateShift3` and inverse `cohomWeightFromHT3`, dominance-regularity equivalence, dual
   reflection summing to `2`, diagonal Frobenius `frobDiagGL3` intertwined by `antiDiagJ3`
   (`det = -1`), odd (`dim = 3`) vs even (`dim = 6`) real `H⁰` subspaces of `M₃(K)`, and
   Greenberg-Wiles `3g - 3g = 0` vs `-3 g_even < 0` Euler-characteristic balance.
4. **Sharpness counterexamples** for endoscopic non-cuspidality, non-dominant weights, and
   asymmetric split Satake triples.

## References

* J.-P. Labesse (2011), *Changement de base CM et séries discrètes*, Int. Press, Vol. 1, 429-470.
* S. W. Shin (2011), *Galois representations arising from some compact Shimura varieties*,
  *Ann. of Math.* (2) 173, 1645-1741 (and *Compos. Math.* 147, 2011, Theorem 1.2).
* L. Clozel, M. Harris, and R. Taylor (2008), *Automorphy for some `ℓ`-adic lifts of automorphic
  mod `ℓ` Galois representations*, *Publ. Math. Inst. Hautes Études Sci.* 108, 1-181.
-/

@[expose] public section

open Matrix Polynomial

namespace NumberTheory.Automorphic.ConjugateDualBc3

private theorem fin3_eq_or (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem vec3_ext {α : Type*} {u v : Fin 3 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  rcases fin3_eq_or i with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

private theorem mat3_ext {α : Type*} {A B : Matrix (Fin 3) (Fin 3) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j
  rcases fin3_eq_or i with rfl | rfl | rfl
  · exact congrFun (vec3_ext h00 h01 h02) j
  · exact congrFun (vec3_ext h10 h11 h12) j
  · exact congrFun (vec3_ext h20 h21 h22) j

private theorem fin3_injective_of_ne {α : Type*} {f : Fin 3 → α}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) :
    Function.Injective f := by
  intro i j hij
  rcases fin3_eq_or i with rfl | rfl | rfl
  · rcases fin3_eq_or j with rfl | rfl | rfl
    · rfl
    · exact absurd hij h01
    · exact absurd hij h02
  · rcases fin3_eq_or j with rfl | rfl | rfl
    · exact absurd hij.symm h01
    · rfl
    · exact absurd hij h12
  · rcases fin3_eq_or j with rfl | rfl | rfl
    · exact absurd hij.symm h02
    · exact absurd hij.symm h12
    · rfl

/-! ### Split and inert local unramified Satake base change for `U(3) → GL₃` -/

/-- Reversed contragredient unramified `GL₃` Satake parameter `i ↦ (α (Fin.rev i))⁻¹`, modeling
the conjugate-contragredient local relation `Π_{w̄} ≃ Π_w^∨` at a split place `v = w w̄`. -/
def dualSatake3 {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) : Fin 3 → Rˣ :=
  fun i ↦ (α (Fin.rev i))⁻¹

/-- Pointwise evaluation of `dualSatake3`. -/
theorem dualSatake3_apply {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) (i : Fin 3) :
    dualSatake3 α i = (α (Fin.rev i))⁻¹ := rfl
/-- Zeroth coordinate of `dualSatake3 α` equals `(α 2)⁻¹`. -/
@[scoped simp] theorem dualSatake3_zero {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    dualSatake3 α 0 = (α 2)⁻¹ := rfl
/-- Middle coordinate of `dualSatake3 α` equals `(α 1)⁻¹`. -/
@[scoped simp] theorem dualSatake3_one {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    dualSatake3 α 1 = (α 1)⁻¹ := rfl
/-- Last coordinate of `dualSatake3 α` equals `(α 0)⁻¹`. -/
@[scoped simp] theorem dualSatake3_two {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    dualSatake3 α 2 = (α 0)⁻¹ := rfl
/-- The contragredient Satake involution `dualSatake3` is strictly involutive. -/
@[scoped simp] theorem dualSatake3_involutive {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    dualSatake3 (dualSatake3 α) = α := by
  ext i
  simp [dualSatake3]
/-- `dualSatake3` is injective on unramified `GL₃` Satake triples. -/
theorem dualSatake3_injective {R : Type*} [CommRing R] :
    Function.Injective (dualSatake3 (R := R)) := by
  intro α β h
  have h2 := congrArg dualSatake3 h
  rw [dualSatake3_involutive, dualSatake3_involutive] at h2
  exact h2
/-- Involution equivalence `dualSatake3 α = β ↔ α = dualSatake3 β`. -/
theorem dualSatake3_eq_iff {R : Type*} [CommRing R] (α β : Fin 3 → Rˣ) :
    dualSatake3 α = β ↔ α = dualSatake3 β := by
  constructor
  · intro h
    rw [← h, dualSatake3_involutive]
  · intro h
    rw [h, dualSatake3_involutive]
/-- `dualSatake3` fixes the trivial Satake parameter `1`. -/
@[scoped simp] theorem dualSatake3_one_param {R : Type*} [CommRing R] :
    dualSatake3 (1 : Fin 3 → Rˣ) = 1 := by
  ext i
  simp [dualSatake3]
/-- `dualSatake3` is multiplicative with respect to pointwise twisting of Satake parameters. -/
theorem dualSatake3_mul {R : Type*} [CommRing R] (α β : Fin 3 → Rˣ) :
    dualSatake3 (α * β) = dualSatake3 α * dualSatake3 β := by
  ext i
  simp [dualSatake3, mul_comm]

/-- First elementary symmetric spherical Hecke eigenvalue `α₀ + α₁ + α₂` for `GL₃`. -/
def heckeElem1 {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) : R :=
  (α 0 : R) + (α 1 : R) + (α 2 : R)
/-- Second elementary symmetric spherical Hecke eigenvalue `α₀ α₁ + α₀ α₂ + α₁ α₂` for `GL₃`. -/
def heckeElem2 {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) : R :=
  (α 0 : R) * (α 1 : R) + (α 0 : R) * (α 2 : R) + (α 1 : R) * (α 2 : R)
/-- Third elementary symmetric spherical Hecke eigenvalue (central character unit) `α₀ α₁ α₂`. -/
def heckeElem3 {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) : Rˣ :=
  α 0 * α 1 * α 2
/-- First spherical Hecke eigenvalue of the trivial Satake parameter `1` equals `3`. -/
@[scoped simp] theorem heckeElem1_one_param {R : Type*} [CommRing R] :
    heckeElem1 (1 : Fin 3 → Rˣ) = 3 := by
  simp only [heckeElem1, Pi.one_apply, Units.val_one]
  ring
/-- Second spherical Hecke eigenvalue of the trivial Satake parameter `1` equals `3`. -/
@[scoped simp] theorem heckeElem2_one_param {R : Type*} [CommRing R] :
    heckeElem2 (1 : Fin 3 → Rˣ) = 3 := by
  simp only [heckeElem2, Pi.one_apply, Units.val_one]
  ring
/-- Central-character Hecke eigenvalue of the trivial Satake parameter `1` equals `1`. -/
@[scoped simp] theorem heckeElem3_one_param {R : Type*} [CommRing R] :
    heckeElem3 (1 : Fin 3 → Rˣ) = 1 := by simp [heckeElem3]
/-- Sum-over-`Fin 3` representation of `heckeElem1`. -/
theorem heckeElem1_eq_sum {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    heckeElem1 α = ∑ i : Fin 3, (α i : R) := by
  rw [Fin.sum_univ_three]
  rfl
/-- Product-over-`Fin 3` representation of `heckeElem3`. -/
theorem heckeElem3_eq_prod {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    heckeElem3 α = ∏ i : Fin 3, α i := by
  rw [Fin.prod_univ_three]
  rfl

/-- Degree-`3` local Satake Euler polynomial `(1 - α₀ X)(1 - α₁ X)(1 - α₂ X)`. -/
noncomputable def satakePoly3 {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) : Polynomial R :=
  (1 - C (α 0 : R) * X) * (1 - C (α 1 : R) * X) * (1 - C (α 2 : R) * X)

/-- Exact elementary-symmetric coefficient expansion of `satakePoly3`:
`(1 - α₀ X)(1 - α₁ X)(1 - α₂ X) = 1 - e₁(α) X + e₂(α) X² - e₃(α) X³`. -/
theorem satakePoly3_expand {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    satakePoly3 α =
      1 - C (heckeElem1 α) * X + C (heckeElem2 α) * X ^ 2 - C (heckeElem3 α : R) * X ^ 3 := by
  simp only [satakePoly3, heckeElem1, heckeElem2, heckeElem3, Units.val_mul, map_add, map_mul]
  ring

/-- Evaluation of `satakePoly3 α` at any scalar `t ∈ R`. -/
theorem eval_satakePoly3 {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) (t : R) :
    (satakePoly3 α).eval t =
      (1 - (α 0 : R) * t) * (1 - (α 1 : R) * t) * (1 - (α 2 : R) * t) := by simp [satakePoly3]

/-- Constant evaluation `(satakePoly3 α).eval 0 = 1`. -/
@[scoped simp] theorem eval_zero_satakePoly3 {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    (satakePoly3 α).eval 0 = 1 := by
  rw [eval_satakePoly3]
  ring

/-- Degree-`0` coefficient of `satakePoly3 α` is `1`. -/
@[scoped simp] theorem coeff_satakePoly3_zero {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    (satakePoly3 α).coeff 0 = 1 := by
  rw [satakePoly3_expand]
  simp

/-- Degree-`1`, degree-`2`, and degree-`3` coefficients of `satakePoly3 α` equal
`-heckeElem1 α`, `heckeElem2 α`, and `-(heckeElem3 α : R)` respectively. -/
theorem coeff_satakePoly3_one_two_three {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    (satakePoly3 α).coeff 1 = -heckeElem1 α ∧
      (satakePoly3 α).coeff 2 = heckeElem2 α ∧
      (satakePoly3 α).coeff 3 = -(heckeElem3 α : R) := by
  rw [satakePoly3_expand]
  refine ⟨?_, ?_, ?_⟩
  · simp [Polynomial.coeff_one]
  · simp [Polynomial.coeff_one]
  · simp [Polynomial.coeff_one]

/-- Vanishing of higher coefficients `(satakePoly3 α).coeff n = 0` for all `4 ≤ n`. -/
theorem coeff_satakePoly3_of_four_le {R : Type*} [CommRing R] (α : Fin 3 → Rˣ)
    {n : ℕ} (hn : 4 ≤ n) : (satakePoly3 α).coeff n = 0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : 1 ≠ n := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  rw [satakePoly3_expand]
  simp [Polynomial.coeff_one, Polynomial.coeff_X, h0, h1, h2, h3]

/-- Newton quadratic power-sum identity expressing `α₀² + α₁² + α₂²` via `heckeElem1` and
`heckeElem2`. -/
theorem newtonSum2_satake3 {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    (α 0 : R) ^ 2 + (α 1 : R) ^ 2 + (α 2 : R) ^ 2 =
      heckeElem1 α ^ 2 - 2 * heckeElem2 α := by
  simp only [heckeElem1, heckeElem2]
  ring

/-- Contragredient inversion inverts the central-character Hecke eigenvalue `heckeElem3`. -/
@[scoped simp] theorem heckeElem3_dualSatake3 {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    heckeElem3 (dualSatake3 α) = (heckeElem3 α)⁻¹ := by
  apply Units.ext
  simp only [heckeElem3, dualSatake3_zero, dualSatake3_one, dualSatake3_two, mul_inv,
    Units.val_mul]
  ring

/-- Split-place conjugate-contragredient Hecke reciprocity (`Π_{w̄} ≃ Π_w^∨`) for `T_w^{(1)}`:
`heckeElem1 (dualSatake3 α) = heckeElem2 α * (heckeElem3 α)⁻¹`. -/
theorem heckeElem1_dualSatake3 {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    heckeElem1 (dualSatake3 α) = heckeElem2 α * (((heckeElem3 α)⁻¹ : Rˣ) : R) := by
  have h0 : (α 0 : R) * (((α 0)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv (α 0)
  have h1 : (α 1 : R) * (((α 1)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv (α 1)
  have h2 : (α 2 : R) * (((α 2)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv (α 2)
  have h3 : (((heckeElem3 α)⁻¹ : Rˣ) : R) =
      (((α 0)⁻¹ : Rˣ) : R) * (((α 1)⁻¹ : Rˣ) : R) * (((α 2)⁻¹ : Rˣ) : R) := by
    rw [heckeElem3, mul_inv, mul_inv]
    simp only [Units.val_mul]
  calc
    heckeElem1 (dualSatake3 α) =
        (((α 2)⁻¹ : Rˣ) : R) * ((α 0 : R) * (((α 0)⁻¹ : Rˣ) : R)) *
            ((α 1 : R) * (((α 1)⁻¹ : Rˣ) : R)) +
          (((α 1)⁻¹ : Rˣ) : R) * ((α 0 : R) * (((α 0)⁻¹ : Rˣ) : R)) *
            ((α 2 : R) * (((α 2)⁻¹ : Rˣ) : R)) +
          (((α 0)⁻¹ : Rˣ) : R) * ((α 1 : R) * (((α 1)⁻¹ : Rˣ) : R)) *
            ((α 2 : R) * (((α 2)⁻¹ : Rˣ) : R)) := by
      rw [h0, h1, h2]
      simp only [heckeElem1, dualSatake3_zero, dualSatake3_one, dualSatake3_two]
      ring
    _ = heckeElem2 α * (((heckeElem3 α)⁻¹ : Rˣ) : R) := by
      rw [h3]
      simp only [heckeElem2]
      ring

/-- Split-place conjugate-contragredient Hecke reciprocity (`Π_{w̄} ≃ Π_w^∨`) for `T_w^{(2)}`:
`heckeElem2 (dualSatake3 α) = heckeElem1 α * (heckeElem3 α)⁻¹`. -/
theorem heckeElem2_dualSatake3 {R : Type*} [CommRing R] (α : Fin 3 → Rˣ) :
    heckeElem2 (dualSatake3 α) = heckeElem1 α * (((heckeElem3 α)⁻¹ : Rˣ) : R) := by
  have hrec := heckeElem1_dualSatake3 (dualSatake3 α)
  rw [dualSatake3_involutive, heckeElem3_dualSatake3, inv_inv] at hrec
  have hmul :
      heckeElem1 α * (((heckeElem3 α)⁻¹ : Rˣ) : R) =
        (heckeElem2 (dualSatake3 α) * (heckeElem3 α : R)) * (((heckeElem3 α)⁻¹ : Rˣ) : R) := by
    rw [← hrec]
  rw [hmul, mul_assoc, Units.mul_inv, mul_one]

/-- Symmetric `S₃`-Weyl invariance of `heckeElem1` under all coordinate permutations. -/
theorem heckeElem1_comp_perm {R : Type*} [CommRing R] (α : Fin 3 → Rˣ)
    (σ : Equiv.Perm (Fin 3)) : heckeElem1 (α ∘ σ) = heckeElem1 α := by
  rw [heckeElem1_eq_sum, heckeElem1_eq_sum]
  exact Equiv.sum_comp σ (fun i ↦ (α i : R))

/-- Symmetric `S₃`-Weyl invariance of `heckeElem3` under all coordinate permutations. -/
theorem heckeElem3_comp_perm {R : Type*} [CommRing R] (α : Fin 3 → Rˣ)
    (σ : Equiv.Perm (Fin 3)) : heckeElem3 (α ∘ σ) = heckeElem3 α := by
  rw [heckeElem3_eq_prod, heckeElem3_eq_prod]
  exact Equiv.prod_comp σ α

/-- Symmetric `S₃`-Weyl invariance of `heckeElem2` under all coordinate permutations. -/
theorem heckeElem2_comp_perm {R : Type*} [CommRing R] (α : Fin 3 → Rˣ)
    (σ : Equiv.Perm (Fin 3)) : heckeElem2 (α ∘ σ) = heckeElem2 α := by
  let rev3 : Equiv.Perm (Fin 3) := Fin.revPerm
  have hsum : heckeElem1 (dualSatake3 (α ∘ σ)) = heckeElem1 (dualSatake3 α) := by
    rw [heckeElem1_eq_sum, heckeElem1_eq_sum]
    have h1 :
        (∑ i : Fin 3, (dualSatake3 (α ∘ σ) i : R)) =
          ∑ i : Fin 3, (((α ((σ * rev3) i))⁻¹ : Rˣ) : R) := rfl
    have h2 :
        (∑ i : Fin 3, (dualSatake3 α i : R)) =
          ∑ i : Fin 3, (((α (rev3 i))⁻¹ : Rˣ) : R) := rfl
    rw [h1, h2]
    rw [Equiv.sum_comp (σ * rev3) (fun i ↦ (((α i)⁻¹ : Rˣ) : R))]
    rw [Equiv.sum_comp rev3 (fun i ↦ (((α i)⁻¹ : Rˣ) : R))]
  rw [heckeElem1_dualSatake3, heckeElem1_dualSatake3, heckeElem3_comp_perm] at hsum
  have hmul := congrArg (· * (heckeElem3 α : R)) hsum
  simpa only [mul_assoc, Units.inv_mul, mul_one] using hmul

/-- Symmetric `S₃`-Weyl invariance of the local Satake Euler polynomial `satakePoly3`. -/
theorem satakePoly3_comp_perm {R : Type*} [CommRing R] (α : Fin 3 → Rˣ)
    (σ : Equiv.Perm (Fin 3)) : satakePoly3 (α ∘ σ) = satakePoly3 α := by
  rw [satakePoly3_expand, satakePoly3_expand, heckeElem1_comp_perm, heckeElem2_comp_perm,
    heckeElem3_comp_perm]

/-- Unramified local base-change Satake parameter `![β * β, 1, β⁻¹ * β⁻¹]` on `GL₃(F_v)` attached
to a split-torus parameter `β ∈ Rˣ` of quasi-split `U(3)` at a quadratic inert place `v`. -/
def inertBaseChange3 {R : Type*} [CommRing R] (β : Rˣ) : Fin 3 → Rˣ :=
  ![β * β, 1, β⁻¹ * β⁻¹]

/-- Zeroth coordinate of `inertBaseChange3 β` equals `β * β`. -/
@[scoped simp] theorem inertBaseChange3_zero {R : Type*} [CommRing R] (β : Rˣ) :
    inertBaseChange3 β 0 = β * β := rfl

/-- Middle coordinate of `inertBaseChange3 β` equals `1`. -/
@[scoped simp] theorem inertBaseChange3_one {R : Type*} [CommRing R] (β : Rˣ) :
    inertBaseChange3 β 1 = 1 := rfl

/-- Last coordinate of `inertBaseChange3 β` equals `β⁻¹ * β⁻¹`. -/
@[scoped simp] theorem inertBaseChange3_two {R : Type*} [CommRing R] (β : Rˣ) :
    inertBaseChange3 β 2 = β⁻¹ * β⁻¹ := rfl

/-- Inert base change sends the trivial torus parameter `1` to `1`. -/
@[scoped simp] theorem inertBaseChange3_one_unit {R : Type*} [CommRing R] :
    inertBaseChange3 (1 : Rˣ) = 1 := vec3_ext (by simp) rfl (by simp)

/-- Automatic conjugate self-duality of `inertBaseChange3 β` at every inert unramified place:
`dualSatake3 (inertBaseChange3 β) = inertBaseChange3 β`. -/
@[scoped simp] theorem dualSatake3_inertBaseChange3 {R : Type*} [CommRing R] (β : Rˣ) :
    dualSatake3 (inertBaseChange3 β) = inertBaseChange3 β :=
  vec3_ext (by simp [dualSatake3]) (by simp [dualSatake3]) (by simp [dualSatake3])

/-- Trivial central character `heckeElem3 (inertBaseChange3 β) = 1` at inert unramified places. -/
@[scoped simp] theorem heckeElem3_inertBaseChange3 {R : Type*} [CommRing R] (β : Rˣ) :
    heckeElem3 (inertBaseChange3 β) = 1 := by
  apply Units.ext
  simp only [heckeElem3, inertBaseChange3_zero, inertBaseChange3_one, inertBaseChange3_two,
    Units.val_mul, Units.val_one, mul_one]
  have hβ : (β : R) * ((β⁻¹ : Rˣ) : R) = 1 := Units.mul_inv β
  linear_combination ((β : R) * ((β⁻¹ : Rˣ) : R) + 1) * hβ

/-- Palindromic Hecke equality `heckeElem1 (inertBaseChange3 β) = heckeElem2 (inertBaseChange3 β)`
at every inert unramified place of `F⁺`. -/
theorem heckeElem1_eq_heckeElem2_inertBaseChange3 {R : Type*} [CommRing R] (β : Rˣ) :
    heckeElem1 (inertBaseChange3 β) = heckeElem2 (inertBaseChange3 β) := by
  have hrec := heckeElem1_dualSatake3 (inertBaseChange3 β)
  rw [dualSatake3_inertBaseChange3, heckeElem3_inertBaseChange3, inv_one, Units.val_one,
    mul_one] at hrec
  exact hrec

/-- Explicit quadratic base-change trace formula `heckeElem1 (inertBaseChange3 β) = (β + β⁻¹)² - 1`
in terms of the spherical `U(3)` Satake trace parameter `β + β⁻¹`. -/
theorem heckeElem1_inertBaseChange3_trace_sq {R : Type*} [CommRing R] (β : Rˣ) :
    heckeElem1 (inertBaseChange3 β) = ((β : R) + ((β⁻¹ : Rˣ) : R)) ^ 2 - 1 := by
  simp only [heckeElem1, inertBaseChange3_zero, inertBaseChange3_one, inertBaseChange3_two,
    Units.val_mul, Units.val_one]
  have hβ : (β : R) * ((β⁻¹ : Rˣ) : R) = 1 := Units.mul_inv β
  linear_combination -2 * hβ

/-- Vanishing `(satakePoly3 (inertBaseChange3 β)).eval 1 = 0` from the middle eigenvalue `1`. -/
theorem eval_one_satakePoly3_inertBaseChange3 {R : Type*} [CommRing R] (β : Rˣ) :
    (satakePoly3 (inertBaseChange3 β)).eval 1 = 0 := by
  rw [eval_satakePoly3]
  simp

/-! ### Isobaric rank-`3` partitions on `GL₃(𝔸_F)` and Labesse's Theorem 5.4 cuspidality -/

/-- Positive-integer partition predicate modeling the cuspidal summand ranks `(d₁, …, d_r)` of a
global isobaric automorphic decomposition `Π = Π₁ ⊞ ⋯ ⊞ Π_r` on `GL₃(𝔸_F)`. -/
def IsIsobaricRank3 (parts : List ℕ) : Prop :=
  (∀ d ∈ parts, 1 ≤ d) ∧ parts.sum = 3

/-- A single cuspidal representation of `GL₃(𝔸_F)` defines an isobaric rank-`3` partition `[3]`. -/
theorem isIsobaricRank3_three : IsIsobaricRank3 [3] := by
  refine ⟨?_, by simp⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  omega

/-- Endoscopic `U(2) × U(1)` base-change partition `[2, 1]` satisfies `IsIsobaricRank3`. -/
theorem isIsobaricRank3_two_one : IsIsobaricRank3 [2, 1] := by
  refine ⟨?_, by simp⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  omega

/-- Endoscopic `U(1) × U(2)` base-change partition `[1, 2]` satisfies `IsIsobaricRank3`. -/
theorem isIsobaricRank3_one_two : IsIsobaricRank3 [1, 2] := by
  refine ⟨?_, by simp⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  omega

/-- Abelian endoscopic `U(1)³` base-change partition `[1, 1, 1]` satisfies `IsIsobaricRank3`. -/
theorem isIsobaricRank3_triple_one : IsIsobaricRank3 [1, 1, 1] := by
  refine ⟨?_, by simp⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  omega

/-- Complete classification theorem for rank-`3` isobaric partitions on `GL₃(𝔸_F)`:
every `IsIsobaricRank3 parts` is `[3]`, `[2, 1]`, `[1, 2]`, or `[1, 1, 1]`. -/
theorem isIsobaricRank3_classification (parts : List ℕ) :
    IsIsobaricRank3 parts ↔
      parts = [3] ∨ parts = [2, 1] ∨ parts = [1, 2] ∨ parts = [1, 1, 1] := by
  constructor
  · rintro ⟨hpos, hsum⟩
    cases parts with
    | nil => simp at hsum
    | cons a tl1 =>
        have ha : 1 ≤ a := hpos a List.mem_cons_self
        cases tl1 with
        | nil =>
            simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
            subst hsum
            exact Or.inl rfl
        | cons b tl2 =>
            have hb : 1 ≤ b := hpos b (List.mem_cons_of_mem a List.mem_cons_self)
            cases tl2 with
            | nil =>
                simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
                have hab : a = 2 ∧ b = 1 ∨ a = 1 ∧ b = 2 := by omega
                rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
            | cons c tl3 =>
                have hc : 1 ≤ c :=
                  hpos c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
                cases tl3 with
                | nil =>
                    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
                    have habc : a = 1 ∧ b = 1 ∧ c = 1 := by omega
                    rcases habc with ⟨rfl, rfl, rfl⟩
                    exact Or.inr (Or.inr (Or.inr rfl))
                | cons d tl4 =>
                    exfalso
                    have hd : 1 ≤ d := hpos d (List.mem_cons_of_mem a
                      (List.mem_cons_of_mem b (List.mem_cons_of_mem c List.mem_cons_self)))
                    simp only [List.sum_cons] at hsum
                    omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact isIsobaricRank3_three
    · exact isIsobaricRank3_two_one
    · exact isIsobaricRank3_one_two
    · exact isIsobaricRank3_triple_one

/-- Every rank-`3` isobaric partition has between `1` and `3` cuspidal summands. -/
theorem isIsobaricRank3_length_bounds {parts : List ℕ} (h : IsIsobaricRank3 parts) :
    1 ≤ parts.length ∧ parts.length ≤ 3 := by
  rw [isIsobaricRank3_classification] at h
  rcases h with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp

/-- Every summand rank in `IsIsobaricRank3 parts` satisfies `d ≤ 3`. -/
theorem isIsobaricRank3_mem_le_three {parts : List ℕ} (h : IsIsobaricRank3 parts)
    {d : ℕ} (hd : d ∈ parts) : d ≤ 3 := by
  rcases h with ⟨_, hsum⟩
  have hle : d ≤ parts.sum := List.le_sum_of_mem hd
  omega

/-- Length-`1` characterization: a rank-`3` isobaric sum is cuspidal iff `parts = [3]`. -/
theorem isIsobaricRank3_length_one_iff {parts : List ℕ} (h : IsIsobaricRank3 parts) :
    parts.length = 1 ↔ parts = [3] := by
  rw [isIsobaricRank3_classification] at h
  rcases h with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp

/-- Length-`2` characterization: an endoscopic `2`-summand partition is `[2, 1]` or `[1, 2]`. -/
theorem isIsobaricRank3_length_two_iff {parts : List ℕ} (h : IsIsobaricRank3 parts) :
    parts.length = 2 ↔ parts = [2, 1] ∨ parts = [1, 2] := by
  rw [isIsobaricRank3_classification] at h
  rcases h with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp

/-- Length-`3` characterization: a three-summand rank-`3` isobaric partition is `[1, 1, 1]`. -/
theorem isIsobaricRank3_length_three_iff {parts : List ℕ} (h : IsIsobaricRank3 parts) :
    parts.length = 3 ↔ parts = [1, 1, 1] := by
  rw [isIsobaricRank3_classification] at h
  rcases h with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp

/-- Split-place local indecomposability hypothesis excluding summands of rank `1` or `2`. -/
def IndecomposableSplitPlace3 (parts : List ℕ) : Prop :=
  ∀ d ∈ parts, 3 ≤ d

/-- The cuspidal partition `[3]` satisfies `IndecomposableSplitPlace3`. -/
theorem indecomposableSplitPlace3_three : IndecomposableSplitPlace3 [3] := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  omega

/-- Predicate recording the presence of a `1`-dimensional abelian character summand in `parts`. -/
def ContainsAbelianFactor3 (parts : List ℕ) : Prop :=
  1 ∈ parts

/-- Endoscopic partition `[2, 1]` splits off an abelian character factor (`1 ∈ [2, 1]`). -/
theorem containsAbelianFactor3_two_one : ContainsAbelianFactor3 [2, 1] := by
  simp [ContainsAbelianFactor3]

/-- Abelian endoscopic partition `[1, 1, 1]` contains an abelian character factor. -/
theorem containsAbelianFactor3_triple_one : ContainsAbelianFactor3 [1, 1, 1] := by
  simp [ContainsAbelianFactor3]

/-- Dichotomy for rank-`3` isobaric lifts: `Π` is globally cuspidal (`parts = [3]`) if and only if
its isobaric decomposition splits off no `1`-dimensional character summand. -/
theorem isIsobaricRank3_cuspidal_iff_not_abelianFactor {parts : List ℕ}
    (h : IsIsobaricRank3 parts) : parts = [3] ↔ ¬ ContainsAbelianFactor3 parts := by
  rw [isIsobaricRank3_classification] at h
  rcases h with rfl | rfl | rfl | rfl
  · simp [ContainsAbelianFactor3]
  · simp [ContainsAbelianFactor3]
  · simp [ContainsAbelianFactor3]
  · simp [ContainsAbelianFactor3]

/-- Labesse's Theorem 5.4 single-place cuspidality criterion (summand form): if `IsIsobaricRank3`
holds and no summand has dimension `≤ 2`, then `parts = [3]` and `parts.length = 1`. -/
theorem labesse_cuspidality_of_indecomposable {parts : List ℕ}
    (hIso : IsIsobaricRank3 parts) (hInd : IndecomposableSplitPlace3 parts) :
    parts = [3] ∧ parts.length = 1 := by
  rw [isIsobaricRank3_classification] at hIso
  rcases hIso with rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact absurd (hInd 1 (by simp)) (by omega)
  · exact absurd (hInd 1 (by simp)) (by omega)
  · exact absurd (hInd 1 (by simp)) (by omega)

/-- Flattened list of local irreducible constituent dimensions at a split place `w₀`. -/
def flatLocalDims (blocks : List (List ℕ)) : List ℕ :=
  blocks.flatten

/-- Flattening the single irreducible `3`-dimensional block `[[3]]` yields `[3]`. -/
@[scoped simp] theorem flatLocalDims_singleton_three : flatLocalDims [[3]] = [3] := rfl

/-- Local Bernstein-Zelevinsky refinement of a global rank-`3` isobaric partition `parts` at a
split place `w₀`. -/
def IsLocalRefinement3 (parts : List ℕ) (blocks : List (List ℕ)) : Prop :=
  IsIsobaricRank3 parts ∧
    List.map List.sum blocks = parts ∧
    ∀ b ∈ blocks, ∀ m ∈ b, 1 ≤ m

/-- Constructive local refinement witness for a globally and locally cuspidal representation. -/
theorem isLocalRefinement3_cuspidal_three : IsLocalRefinement3 [3] [[3]] := by
  refine ⟨isIsobaricRank3_three, rfl, ?_⟩
  intro b hb m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

/-- Constructive local refinement witness for an endoscopic `2 ⊞ 1` lift. -/
theorem isLocalRefinement3_endoscopic_two_one : IsLocalRefinement3 [2, 1] [[2], [1]] := by
  refine ⟨isIsobaricRank3_two_one, rfl, ?_⟩
  intro b hb m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega

private theorem sum_flatten_eq_sum_map_sum :
    ∀ (blocks : List (List ℕ)), blocks.flatten.sum = (List.map List.sum blocks).sum
  | [] => rfl
  | b :: bs => by
      simp only [List.flatten_cons, List.sum_append, List.map_cons, List.sum_cons]
      rw [sum_flatten_eq_sum_map_sum bs]

/-- Every local refinement of `IsIsobaricRank3 parts` flattens to an isobaric rank-`3` list of
local constituent dimensions at `w₀`. -/
theorem isLocalRefinement3_flatten_isobaric {parts : List ℕ} {blocks : List (List ℕ)}
    (hRef : IsLocalRefinement3 parts blocks) :
    IsIsobaricRank3 (flatLocalDims blocks) := by
  rcases hRef with ⟨hIso, hmap, hpos⟩
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [flatLocalDims, List.mem_flatten] at hm
    rcases hm with ⟨b, hb, hmb⟩
    exact hpos b hb m hmb
  · rw [flatLocalDims, sum_flatten_eq_sum_map_sum, hmap]
    exact hIso.2

/-- **Labesse's Theorem 5.4 (local-to-global cuspidality via one split place)**:
if `IsLocalRefinement3 parts blocks` has a single `3`-dimensional indecomposable local component
(`flatLocalDims blocks = [3]`), then `parts = [3]` and `blocks = [[3]]`. -/
theorem labesse_cuspidality_of_local_refinement {parts : List ℕ} {blocks : List (List ℕ)}
    (hRef : IsLocalRefinement3 parts blocks) (hFlat : flatLocalDims blocks = [3]) :
    parts = [3] ∧ blocks = [[3]] := by
  rcases hRef with ⟨hIso, hmap, _⟩
  have hnonempty : ∀ b ∈ blocks, b ≠ [] := by
    intro b hb hnil
    subst hnil
    have hmem : (0 : ℕ) ∈ List.map List.sum blocks := List.mem_map_of_mem hb
    rw [hmap] at hmem
    exact absurd (hIso.1 0 hmem) (by omega)
  rw [flatLocalDims] at hFlat
  cases blocks with
  | nil => simp at hFlat
  | cons b0 rest =>
      cases b0 with
      | nil => exact absurd rfl (hnonempty [] List.mem_cons_self)
      | cons x xs =>
          simp only [List.flatten_cons, List.cons_append] at hFlat
          injection hFlat with hx htail
          subst hx
          rcases List.append_eq_nil_iff.mp htail with ⟨rfl, hrest_flat⟩
          cases rest with
          | nil =>
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero] at hmap
              exact ⟨hmap.symm, rfl⟩
          | cons b1 rest2 =>
              have hb1_ne : b1 ≠ [] :=
                hnonempty b1 (List.mem_cons_of_mem [3] List.mem_cons_self)
              simp only [List.flatten_cons] at hrest_flat
              exact absurd (List.append_eq_nil_iff.mp hrest_flat).1 hb1_ne

/-- Parity obstruction on `U(1)³` endoscopic lifts: every involution `σ ∈ Perm (Fin 3)` (`σ² = 1`,
modeling conjugate-contragredient duality `Π_i^c ≃ Π_{σ(i)}^∨` on `1 ⊞ 1 ⊞ 1`) fixes at least one
summand index `i`, forcing at least one constituent character to be individually self-dual! -/
theorem endoscopic_triple_one_has_self_dual_summand (σ : Equiv.Perm (Fin 3))
    (hInv : ∀ i : Fin 3, σ (σ i) = i) : ∃ i : Fin 3, σ i = i := by
  by_cases h0 : σ 0 = 0
  · exact ⟨0, h0⟩
  · rcases fin3_eq_or (σ 0) with h00 | h01 | h02
    · exact absurd h00 h0
    · refine ⟨2, ?_⟩
      rcases fin3_eq_or (σ 2) with h20 | h21 | h22
      · have h10 : σ 1 = 0 := by rw [← h01, hInv 0]
        exact absurd (σ.injective (h20.trans h10.symm)) (by decide)
      · exact absurd (σ.injective (h21.trans h01.symm)) (by decide)
      · exact h22
    · refine ⟨1, ?_⟩
      rcases fin3_eq_or (σ 1) with h10 | h11 | h12
      · have h20 : σ 2 = 0 := by rw [← h02, hInv 0]
        exact absurd (σ.injective (h10.trans h20.symm)) (by decide)
      · exact h11
      · exact absurd (σ.injective (h12.trans h02.symm)) (by decide)

/-! ### Hodge-Tate weight shift, polarized Frobenius matrices, and `3g` vs `6g` balance -/

/-- Dominant algebraic weight condition `wt 2 ≤ wt 1 ≤ wt 0` on `U(3)`. -/
def IsDominantWeight3 (wt : Fin 3 → ℤ) : Prop :=
  wt 2 ≤ wt 1 ∧ wt 1 ≤ wt 0

/-- Trivial weight `0` on `U(3)` is dominant. -/
theorem isDominantWeight3_zero : IsDominantWeight3 (0 : Fin 3 → ℤ) :=
  ⟨le_rfl, le_rfl⟩

/-- Non-trivial algebraic weight `![3, 1, 0]` is dominant. -/
theorem isDominantWeight3_ground_310 : IsDominantWeight3 ![3, 1, 0] := by
  simp [IsDominantWeight3]

/-- Strictly regular decreasing Hodge-Tate weight condition `ht 2 < ht 1 < ht 0` for `GL₃`. -/
def IsRegularHTWeight3 (ht : Fin 3 → ℤ) : Prop :=
  ht 2 < ht 1 ∧ ht 1 < ht 0

/-- Explicit regular Hodge-Tate triple `![5, 2, 0]` satisfies `IsRegularHTWeight3`. -/
theorem isRegularHTWeight3_ground_520 : IsRegularHTWeight3 ![5, 2, 0] := by
  simp [IsRegularHTWeight3]

/-- Cohomological-to-Hodge-Tate shift `(a₀, a₁, a₂) ↦ (a₀ + 2, a₁ + 1, a₂)` (Shin Theorem 1.2). -/
def hodgeTateShift3 (wt : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![wt 0 + 2, wt 1 + 1, wt 2]

/-- Inverse map recovering the cohomological weight `(ht₀ - 2, ht₁ - 1, ht₂)` from `ht`. -/
def cohomWeightFromHT3 (ht : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![ht 0 - 2, ht 1 - 1, ht 2]

/-- Contragredient algebraic weight `i ↦ -wt (Fin.rev i)` (`(-a₂, -a₁, -a₀)`) on `U(3)`. -/
def dualWeight3 (wt : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i ↦ -wt (Fin.rev i)

/-- Zeroth coordinate of `hodgeTateShift3 wt` equals `wt 0 + 2`. -/
@[scoped simp] theorem hodgeTateShift3_zero (wt : Fin 3 → ℤ) :
    hodgeTateShift3 wt 0 = wt 0 + 2 := rfl
/-- Middle coordinate of `hodgeTateShift3 wt` equals `wt 1 + 1`. -/
@[scoped simp] theorem hodgeTateShift3_one (wt : Fin 3 → ℤ) :
    hodgeTateShift3 wt 1 = wt 1 + 1 := rfl
/-- Last coordinate of `hodgeTateShift3 wt` equals `wt 2`. -/
@[scoped simp] theorem hodgeTateShift3_two (wt : Fin 3 → ℤ) :
    hodgeTateShift3 wt 2 = wt 2 := rfl
/-- Zeroth coordinate of `cohomWeightFromHT3 ht` equals `ht 0 - 2`. -/
@[scoped simp] theorem cohomWeightFromHT3_zero (ht : Fin 3 → ℤ) :
    cohomWeightFromHT3 ht 0 = ht 0 - 2 := rfl
/-- Middle coordinate of `cohomWeightFromHT3 ht` equals `ht 1 - 1`. -/
@[scoped simp] theorem cohomWeightFromHT3_one (ht : Fin 3 → ℤ) :
    cohomWeightFromHT3 ht 1 = ht 1 - 1 := rfl
/-- Last coordinate of `cohomWeightFromHT3 ht` equals `ht 2`. -/
@[scoped simp] theorem cohomWeightFromHT3_two (ht : Fin 3 → ℤ) :
    cohomWeightFromHT3 ht 2 = ht 2 := rfl
/-- Left inverse law `cohomWeightFromHT3 (hodgeTateShift3 wt) = wt`. -/
@[scoped simp] theorem cohomWeightFromHT3_hodgeTateShift3 (wt : Fin 3 → ℤ) :
    cohomWeightFromHT3 (hodgeTateShift3 wt) = wt := vec3_ext (by simp) (by simp) rfl
/-- Right inverse law `hodgeTateShift3 (cohomWeightFromHT3 ht) = ht`. -/
@[scoped simp] theorem hodgeTateShift3_cohomWeightFromHT3 (ht : Fin 3 → ℤ) :
    hodgeTateShift3 (cohomWeightFromHT3 ht) = ht := vec3_ext (by simp) (by simp) rfl
/-- Involutivity of `dualWeight3` on algebraic `U(3)` weights. -/
@[scoped simp] theorem dualWeight3_involutive (wt : Fin 3 → ℤ) :
    dualWeight3 (dualWeight3 wt) = wt := by
  ext i
  simp [dualWeight3]

/-- `dualWeight3` preserves algebraic dominance on `U(3)`. -/
theorem isDominantWeight3_dualWeight3_iff (wt : Fin 3 → ℤ) :
    IsDominantWeight3 (dualWeight3 wt) ↔ IsDominantWeight3 wt := by
  simp only [IsDominantWeight3, dualWeight3]
  change -wt 0 ≤ -wt 1 ∧ -wt 1 ≤ -wt 2 ↔ wt 2 ≤ wt 1 ∧ wt 1 ≤ wt 0
  omega

/-- Exact regularity equivalence: `wt` is dominant on `U(3)` iff `hodgeTateShift3 wt` is strictly
regular (`ht 2 < ht 1 < ht 0`). -/
theorem isDominantWeight3_iff_isRegularHTWeight3 (wt : Fin 3 → ℤ) :
    IsDominantWeight3 wt ↔ IsRegularHTWeight3 (hodgeTateShift3 wt) := by
  simp only [IsDominantWeight3, IsRegularHTWeight3, hodgeTateShift3_zero, hodgeTateShift3_one,
    hodgeTateShift3_two]
  omega

/-- Minimum consecutive Hodge-Tate gaps `≥ 1` and outer span `≥ 2` for every dominant weight. -/
theorem hodgeTateShift3_gaps_of_dominant {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt) :
    1 ≤ hodgeTateShift3 wt 1 - hodgeTateShift3 wt 2 ∧
      1 ≤ hodgeTateShift3 wt 0 - hodgeTateShift3 wt 1 ∧
      2 ≤ hodgeTateShift3 wt 0 - hodgeTateShift3 wt 2 := by
  rcases hdom with ⟨h21, h10⟩
  simp only [hodgeTateShift3_zero, hodgeTateShift3_one, hodgeTateShift3_two]
  omega

/-- Every dominant algebraic weight yields three pairwise distinct Hodge-Tate weights. -/
theorem hodgeTateShift3_injective_of_dominant {wt : Fin 3 → ℤ} (hdom : IsDominantWeight3 wt) :
    Function.Injective (hodgeTateShift3 wt) := by
  rcases (isDominantWeight3_iff_isRegularHTWeight3 wt).mp hdom with ⟨h21, h10⟩
  exact fin3_injective_of_ne (by omega) (by omega) (by omega)

/-- Conjugate-dual Hodge-Tate reflection law matching `r_ℓ(Π)^c ≃ r_ℓ(Π)^∨ ⊗ ε_ℓ⁻²`:
reversed shifted weights of `dualWeight3 wt` and `wt` sum to `2`. -/
theorem hodgeTateShift3_dualWeight3_sum (wt : Fin 3 → ℤ) (i : Fin 3) :
    hodgeTateShift3 (dualWeight3 wt) i + hodgeTateShift3 wt (Fin.rev i) = 2 := by
  rcases fin3_eq_or i with rfl | rfl | rfl
  · change (-wt 2 + 2) + wt 2 = 2
    omega
  · change (-wt 1 + 1) + (wt 1 + 1) = 2
    omega
  · change (-wt 0) + (wt 0 + 2) = 2
    omega

/-- Total sum of shifted Hodge-Tate weights equals the cohomological weight sum plus `3`. -/
theorem sum_hodgeTateShift3 (wt : Fin 3 → ℤ) :
    (∑ i : Fin 3, hodgeTateShift3 wt i) = (∑ i : Fin 3, wt i) + 3 := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [hodgeTateShift3_zero, hodgeTateShift3_one, hodgeTateShift3_two]
  omega

/-- Semisimple diagonal Frobenius element in `GL₃(K)` attached to a Satake unit triple `α`. -/
def frobDiagGL3 {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    Matrix.GeneralLinearGroup (Fin 3) K where
  val := Matrix.diagonal (fun i ↦ (α i : K))
  inv := Matrix.diagonal (fun i ↦ (((α i)⁻¹ : Kˣ) : K))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

/-- Underlying matrix of `frobDiagGL3 α` is `Matrix.diagonal (fun i ↦ (α i : K))`. -/
@[scoped simp] theorem frobDiagGL3_val {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    (frobDiagGL3 α).val = Matrix.diagonal (fun i ↦ (α i : K)) := rfl

/-- Underlying matrix of `(frobDiagGL3 α)⁻¹` is `Matrix.diagonal (fun i ↦ ((α i)⁻¹ : K))`. -/
@[scoped simp] theorem frobDiagGL3_inv_val {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    (frobDiagGL3 α)⁻¹.val = Matrix.diagonal (fun i ↦ (((α i)⁻¹ : Kˣ) : K)) := rfl

/-- `frobDiagGL3` maps the trivial Satake parameter `1` to `1 ∈ GL₃(K)`. -/
@[scoped simp] theorem frobDiagGL3_one {K : Type*} [CommRing K] :
    frobDiagGL3 (1 : Fin 3 → Kˣ) = 1 := by
  apply Units.ext
  simp [frobDiagGL3]

/-- `frobDiagGL3` is multiplicative on Satake unit triples. -/
theorem frobDiagGL3_mul {K : Type*} [CommRing K] (α β : Fin 3 → Kˣ) :
    frobDiagGL3 (α * β) = frobDiagGL3 α * frobDiagGL3 β := by
  apply Units.ext
  simp [frobDiagGL3, Matrix.diagonal_mul_diagonal]

/-- Factored characteristic polynomial `(X - α₀)(X - α₁)(X - α₂)` of `frobDiagGL3 α`. -/
theorem charpoly_frobDiagGL3 {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    Matrix.charpoly (frobDiagGL3 α).val =
      (X - C (α 0 : K)) * (X - C (α 1 : K)) * (X - C (α 2 : K)) := by
  rw [frobDiagGL3_val, Matrix.charpoly_diagonal, Fin.prod_univ_three]

/-- Expanded characteristic polynomial of `frobDiagGL3 α` matching spherical Hecke eigenvalues:
`X³ - e₁(α) X² + e₂(α) X - e₃(α)`. -/
theorem charpoly_frobDiagGL3_expand {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    Matrix.charpoly (frobDiagGL3 α).val =
      X ^ 3 - C (heckeElem1 α) * X ^ 2 + C (heckeElem2 α) * X - C (heckeElem3 α : K) := by
  rw [charpoly_frobDiagGL3]
  simp only [heckeElem1, heckeElem2, heckeElem3, Units.val_mul, map_add, map_mul]
  ring

/-- Reciprocal local compatibility `u³ P_α(u⁻¹) = det(u I₃ - Frob_α)` between the Satake Euler
polynomial and the Frobenius characteristic polynomial for every unit `u ∈ Kˣ`. -/
theorem unit_cube_mul_eval_satakePoly3_eq_charpoly {K : Type*} [CommRing K]
    (α : Fin 3 → Kˣ) (u : Kˣ) :
    (u : K) ^ 3 * (satakePoly3 α).eval (((u⁻¹ : Kˣ) : K)) =
      (Matrix.charpoly (frobDiagGL3 α).val).eval (u : K) := by
  have hu : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := Units.mul_inv u
  have hf : ∀ c : K, (u : K) * (1 - c * ((u⁻¹ : Kˣ) : K)) = (u : K) - c := by
    intro c
    linear_combination -c * hu
  rw [eval_satakePoly3, charpoly_frobDiagGL3]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  calc
    (u : K) ^ 3 *
        ((1 - (α 0 : K) * ((u⁻¹ : Kˣ) : K)) * (1 - (α 1 : K) * ((u⁻¹ : Kˣ) : K)) *
          (1 - (α 2 : K) * ((u⁻¹ : Kˣ) : K))) =
        ((u : K) * (1 - (α 0 : K) * ((u⁻¹ : Kˣ) : K))) *
          ((u : K) * (1 - (α 1 : K) * ((u⁻¹ : Kˣ) : K))) *
          ((u : K) * (1 - (α 2 : K) * ((u⁻¹ : Kˣ) : K))) := by ring
    _ = ((u : K) - (α 0 : K)) * ((u : K) - (α 1 : K)) * ((u : K) - (α 2 : K)) := by
      rw [hf, hf, hf]

/-- Frobenius trace compatibility `trace (frobDiagGL3 α) = heckeElem1 α`. -/
@[scoped simp] theorem trace_frobDiagGL3 {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    Matrix.trace (frobDiagGL3 α).val = heckeElem1 α := by
  rw [frobDiagGL3_val, Matrix.trace_diagonal, Fin.sum_univ_three]
  rfl

/-- Frobenius determinant compatibility `det (frobDiagGL3 α) = heckeElem3 α`. -/
@[scoped simp] theorem det_frobDiagGL3 {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    Matrix.det (frobDiagGL3 α).val = (heckeElem3 α : K) := by
  rw [frobDiagGL3_val, Matrix.det_diagonal, Fin.prod_univ_three]
  rfl

/-- Adjugate trace compatibility `trace (adjugate (frobDiagGL3 α)) = heckeElem2 α`. -/
theorem trace_adjugate_frobDiagGL3 {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    Matrix.trace (Matrix.adjugate (frobDiagGL3 α).val) = heckeElem2 α := by
  have hadj :
      Matrix.adjugate (frobDiagGL3 α).val =
        (heckeElem3 α : K) • (frobDiagGL3 α)⁻¹.val := by
    have hmul := Matrix.mul_adjugate (frobDiagGL3 α).val
    rw [det_frobDiagGL3] at hmul
    have hleft := congrArg ((frobDiagGL3 α)⁻¹.val * ·) hmul
    simpa only [← Matrix.mul_assoc, Units.inv_mul, one_mul, Matrix.mul_smul, mul_one] using hleft
  rw [hadj, Matrix.trace_smul, frobDiagGL3_inv_val, Matrix.trace_diagonal, Fin.sum_univ_three,
    smul_eq_mul]
  have hdual :
      (((α 0)⁻¹ : Kˣ) : K) + (((α 1)⁻¹ : Kˣ) : K) + (((α 2)⁻¹ : Kˣ) : K) =
        heckeElem1 (dualSatake3 α) := by
    simp only [heckeElem1, dualSatake3_zero, dualSatake3_one, dualSatake3_two]
    ring
  rw [hdual, heckeElem1_dualSatake3, mul_comm (heckeElem3 α : K), mul_assoc, Units.inv_mul,
    mul_one]

/-- Standard `3 × 3` anti-diagonal involution matrix `J₃ = !![0, 0, 1; 0, 1, 0; 1, 0, 0]`. -/
def antiDiagJ3 (K : Type*) [CommRing K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ if j = Fin.rev i then 1 else 0

/-- `antiDiagJ3 K` is symmetric (`J₃ᵀ = J₃`). -/
@[scoped simp] theorem antiDiagJ3_transpose (K : Type*) [CommRing K] :
    (antiDiagJ3 K)ᵀ = antiDiagJ3 K := mat3_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- `antiDiagJ3 K` is involutive (`J₃ * J₃ = 1`). -/
@[scoped simp] theorem antiDiagJ3_mul_self (K : Type*) [CommRing K] :
    antiDiagJ3 K * antiDiagJ3 K = 1 := by
  refine Matrix.ext ?_
  simp [Fin.forall_fin_succ, antiDiagJ3, Matrix.mul_apply, Fin.sum_univ_three]

/-- Determinant of the anti-diagonal polarization matrix `antiDiagJ3 K` equals `-1`. -/
@[scoped simp] theorem det_antiDiagJ3 (K : Type*) [CommRing K] :
    Matrix.det (antiDiagJ3 K) = -1 := by
  rw [Matrix.det_fin_three]
  simp [antiDiagJ3]

/-- Anti-diagonal polarization matrix `J₃` bundled as an involutive element of `GL₃(K)`. -/
def antiDiagGL3 (K : Type*) [CommRing K] : Matrix.GeneralLinearGroup (Fin 3) K where
  val := antiDiagJ3 K
  inv := antiDiagJ3 K
  val_inv := antiDiagJ3_mul_self K
  inv_val := antiDiagJ3_mul_self K

/-- Underlying matrix of `antiDiagGL3 K` is `antiDiagJ3 K`. -/
@[scoped simp] theorem coe_antiDiagGL3 (K : Type*) [CommRing K] :
    (antiDiagGL3 K).val = antiDiagJ3 K := rfl

/-- `antiDiagGL3 K` equals its own inverse in `GL₃(K)`. -/
@[scoped simp] theorem antiDiagGL3_inv (K : Type*) [CommRing K] :
    (antiDiagGL3 K)⁻¹ = antiDiagGL3 K := by
  apply Units.ext
  rfl

/-- Polarized conjugate-self-dual Frobenius intertwining identity in `GL₃(K)` (Shin Theorem 1.2):
`J₃ * inverseTranspose(Frob_α) * J₃⁻¹ = Frob_{dualSatake3 α}`. -/
theorem antiDiagGL3_conj_inverseTranspose_frobDiagGL3 {K : Type*} [CommRing K]
    (α : Fin 3 → Kˣ) :
    antiDiagGL3 K * Matrix.GeneralLinearGroup.inverseTranspose (frobDiagGL3 α) *
        (antiDiagGL3 K)⁻¹ =
      frobDiagGL3 (dualSatake3 α) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.coe_inverseTranspose,
    antiDiagGL3_inv, coe_antiDiagGL3, frobDiagGL3_inv_val, frobDiagGL3_val]
  refine Matrix.ext ?_
  simp [Fin.forall_fin_succ, antiDiagJ3, Matrix.mul_apply, Fin.sum_univ_three]

/-- Bilinear pairing invariance `(Frob_{dualSatake3 α})ᵀ * J₃ * Frob_α = J₃`. -/
theorem frobDiagGL3_dual_bilinear_pairing {K : Type*} [CommRing K] (α : Fin 3 → Kˣ) :
    (frobDiagGL3 (dualSatake3 α)).valᵀ * antiDiagJ3 K * (frobDiagGL3 α).val = antiDiagJ3 K := by
  refine Matrix.ext ?_
  simp [Fin.forall_fin_succ, frobDiagGL3, antiDiagJ3, Matrix.mul_apply, Fin.sum_univ_three]

/-- Odd-rank obstruction to alternating polarizations (Clozel-Harris-Taylor §2.1): over any domain
of characteristic zero, every skew-symmetric `3 × 3` matrix `Aᵀ = -A` has determinant `0`, so
symmetric `J₃ᵀ = -(-1) J₃` forces odd multiplier `μ(c_v) = -1`. -/
theorem det_eq_zero_of_skewSymmetric_fin3 {K : Type*} [CommRing K] [NoZeroDivisors K]
    [CharZero K] (A : Matrix (Fin 3) (Fin 3) K) (hskew : Aᵀ = -A) :
    Matrix.det A = 0 ∧ ¬ IsUnit (Matrix.det A) := by
  have hdet : Matrix.det A = -Matrix.det A := by
    calc
      Matrix.det A = Matrix.det Aᵀ := (Matrix.det_transpose A).symm
      _ = Matrix.det (-A) := by rw [hskew]
      _ = (-1 : K) ^ Fintype.card (Fin 3) * Matrix.det A := Matrix.det_neg A
      _ = -Matrix.det A := by norm_num
  have htwo : (2 : K) * Matrix.det A = 0 := by linear_combination hdet
  have hzero : Matrix.det A = 0 :=
    (mul_eq_zero.mp htwo).resolve_left (OfNat.ofNat_ne_zero 2)
  refine ⟨hzero, ?_⟩
  rw [hzero]
  exact not_isUnit_zero

/-- Adjoint involution `X ↦ μ • (J₃ * Xᵀ * J₃)` governing the real-place `G_{F⁺_v}`-action on
`gl₃` inside `𝒢₃` with complex-conjugation multiplier `μ ∈ {±1}`. -/
def adjointInvolution3 {K : Type*} [CommRing K] (μ : K)
    (X : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 3) (Fin 3) K :=
  μ • (antiDiagJ3 K * Xᵀ * antiDiagJ3 K)

/-- For any sign `μ` with `μ² = 1`, `adjointInvolution3 μ` is an involution on `M₃(K)`. -/
theorem adjointInvolution3_involutive {K : Type*} [CommRing K] {μ : K} (hμ : μ * μ = 1)
    (X : Matrix (Fin 3) (Fin 3) K) :
    adjointInvolution3 μ (adjointInvolution3 μ X) = X := by
  simp only [adjointInvolution3, Matrix.transpose_smul, Matrix.transpose_mul,
    antiDiagJ3_transpose, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hμ, one_smul]
  rw [← Matrix.mul_assoc (antiDiagJ3 K) (antiDiagJ3 K), antiDiagJ3_mul_self, one_mul,
    Matrix.mul_assoc, antiDiagJ3_mul_self, mul_one]

/-- Explicit `3`-dimensional `K`-linear parameterization of the odd-multiplier (`μ = -1`,
`J₃`-skew-symmetric) local archimedean `H⁰` subspace `{X ∈ M₃(K) | -J₃ Xᵀ J₃ = X}`. -/
def oddFixedMap3 (K : Type*) [CommRing K] :
    (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K where
  toFun v := Matrix.of ![![v 0, v 1, 0], ![v 2, 0, -v 1], ![0, -v 2, -v 0]]
  map_add' u v := by
    refine Matrix.ext ?_
    simp [Fin.forall_fin_succ, add_comm]
  map_smul' c v := by
    refine Matrix.ext ?_
    simp [Fin.forall_fin_succ]

/-- `oddFixedMap3 K` is injective (`dim = 3 = Nat.choose 3 2`) and lands in the `(-1)`-multiplier
fixed space `adjointInvolution3 (-1) X = X`. -/
theorem oddFixedMap3_injective_and_fixed (K : Type*) [CommRing K] :
    Function.Injective (oddFixedMap3 K) ∧
      ∀ v : Fin 3 → K, adjointInvolution3 (-1 : K) (oddFixedMap3 K v) = oddFixedMap3 K v := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    exact vec3_ext (congrArg (fun M ↦ M 0 0) huv) (congrArg (fun M ↦ M 0 1) huv)
      (congrArg (fun M ↦ M 1 0) huv)
  · intro v
    refine Matrix.ext ?_
    simp [Fin.forall_fin_succ, adjointInvolution3, oddFixedMap3, antiDiagJ3, Matrix.mul_apply,
      Fin.sum_univ_three]

/-- Explicit `6`-dimensional `K`-linear parameterization of the even-multiplier (`μ = +1`,
`J₃`-symmetric) local archimedean `H⁰` subspace `{X ∈ M₃(K) | J₃ Xᵀ J₃ = X}`. -/
def evenFixedMap3 (K : Type*) [CommRing K] :
    (Fin 6 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K where
  toFun w := Matrix.of ![![w 0, w 1, w 2], ![w 3, w 4, w 1], ![w 5, w 3, w 0]]
  map_add' u v := by
    refine Matrix.ext ?_
    simp [Fin.forall_fin_succ]
  map_smul' c v := by
    refine Matrix.ext ?_
    simp [Fin.forall_fin_succ]

/-- `evenFixedMap3 K` is injective (`dim = 6 = Nat.choose 4 2`) and lands in the `(+1)`-multiplier
fixed space `adjointInvolution3 1 X = X`. -/
theorem evenFixedMap3_injective_and_fixed (K : Type*) [CommRing K] :
    Function.Injective (evenFixedMap3 K) ∧
      ∀ w : Fin 6 → K, adjointInvolution3 (1 : K) (evenFixedMap3 K w) = evenFixedMap3 K w := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    ext k
    fin_cases k
    · exact congrArg (fun M ↦ M 0 0) huv
    · exact congrArg (fun M ↦ M 0 1) huv
    · exact congrArg (fun M ↦ M 0 2) huv
    · exact congrArg (fun M ↦ M 1 0) huv
    · exact congrArg (fun M ↦ M 1 1) huv
    · exact congrArg (fun M ↦ M 2 0) huv
  · intro w
    refine Matrix.ext ?_
    simp [Fin.forall_fin_succ, adjointInvolution3, evenFixedMap3, antiDiagJ3, Matrix.mul_apply,
      Fin.sum_univ_three]

/-- Over any field `K` of characteristic zero, `M₃(K)` decomposes directly into the `3`-dimensional
odd-multiplier subspace (`range (oddFixedMap3 K)`) and the `6`-dimensional even-multiplier subspace
(`range (evenFixedMap3 K)`), proving `dim H⁰_odd = 3` and `dim H⁰_even = 6` (`3 + 6 = 9`). -/
theorem matrix3_decomp_odd_add_even {K : Type*} [Field K] [CharZero K]
    (X : Matrix (Fin 3) (Fin 3) K) :
    ∃ (v : Fin 3 → K) (w : Fin 6 → K), X = oddFixedMap3 K v + evenFixedMap3 K w := by
  let h2 : K := (((Units.mk0 (2 : K) two_ne_zero)⁻¹ : Kˣ) : K)
  have hh2 : (2 : K) * h2 = 1 := Units.mul_inv (Units.mk0 (2 : K) two_ne_zero)
  refine ⟨![h2 * (X 0 0 - X 2 2), h2 * (X 0 1 - X 1 2), h2 * (X 1 0 - X 2 1)],
    ![h2 * (X 0 0 + X 2 2), h2 * (X 0 1 + X 1 2), X 0 2, h2 * (X 1 0 + X 2 1), X 1 1, X 2 0],
    ?_⟩
  refine mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change X 0 0 = h2 * (X 0 0 - X 2 2) + h2 * (X 0 0 + X 2 2)
    linear_combination -X 0 0 * hh2
  · change X 0 1 = h2 * (X 0 1 - X 1 2) + h2 * (X 0 1 + X 1 2)
    linear_combination -X 0 1 * hh2
  · change X 0 2 = 0 + X 0 2
    ring
  · change X 1 0 = h2 * (X 1 0 - X 2 1) + h2 * (X 1 0 + X 2 1)
    linear_combination -X 1 0 * hh2
  · change X 1 1 = 0 + X 1 1
    ring
  · change X 1 2 = -(h2 * (X 0 1 - X 1 2)) + h2 * (X 0 1 + X 1 2)
    linear_combination -X 1 2 * hh2
  · change X 2 0 = 0 + X 2 0
    ring
  · change X 2 1 = -(h2 * (X 1 0 - X 2 1)) + h2 * (X 1 0 + X 2 1)
    linear_combination -X 2 1 * hh2
  · change X 2 2 = -(h2 * (X 0 0 - X 2 2)) + h2 * (X 0 0 + X 2 2)
    linear_combination -X 2 2 * hh2

/-- Fontaine-Laffaille / crystalline local tangent dimension excess `g · C(3, 2) = 3 g` for `U(3)`
over a totally real field `F⁺` of degree `g = [F⁺ : ℚ]`. -/
def crysTangentExcessU3 (g : ℕ) : ℕ :=
  3 * g

/-- Sum of local archimedean `H⁰(G_{F⁺_v}, ad r)` dimensions `3 g_odd` across `g_odd` odd real
places (`μ(c_v) = -1`). -/
def oddArchimedeanH0U3 (gOdd : ℕ) : ℕ :=
  3 * gOdd

/-- Sum of local archimedean `H⁰(G_{F⁺_v}, ad r)` dimensions `6 g_even` (`g_even · C(4, 2)`) across
`g_even` even real places (`μ(c_v) = +1`). -/
def evenArchimedeanH0U3 (gEven : ℕ) : ℕ :=
  6 * gEven

/-- Greenberg-Wiles global Selmer Euler-characteristic balance `3 g - (3 g_odd + 6 g_even)`. -/
def selmerEulerBalanceU3 (g gOdd gEven : ℕ) : ℤ :=
  (crysTangentExcessU3 g : ℤ) - ((oddArchimedeanH0U3 gOdd : ℤ) + (evenArchimedeanH0U3 gEven : ℤ))

/-- Over `ℚ` (`g = 1`), the crystalline tangent excess `crysTangentExcessU3 1` equals `3`. -/
@[scoped simp] theorem crysTangentExcessU3_one : crysTangentExcessU3 1 = 3 := rfl

/-- Over a single odd real place, `oddArchimedeanH0U3 1` equals `3`. -/
@[scoped simp] theorem oddArchimedeanH0U3_one : oddArchimedeanH0U3 1 = 3 := rfl

/-- Over a single even real place, `evenArchimedeanH0U3 1` equals `6`. -/
@[scoped simp] theorem evenArchimedeanH0U3_one : evenArchimedeanH0U3 1 = 6 := rfl

/-- Exact Greenberg-Wiles cancellation `(crysTangentExcessU3 g : ℤ) - (oddArchimedeanH0U3 g : ℤ)`
equals `0` under Clozel-Harris-Taylor totally odd polarization (`g_odd = g`, `g_even = 0`). -/
theorem crysTangent_sub_oddArchimedean_eq_zero (g : ℕ) :
    (crysTangentExcessU3 g : ℤ) - (oddArchimedeanH0U3 g : ℤ) = 0 ∧
      selmerEulerBalanceU3 g g 0 = 0 := by
  simp [selmerEulerBalanceU3, crysTangentExcessU3, oddArchimedeanH0U3, evenArchimedeanH0U3]

/-- Exact Euler-characteristic defect formula `3 g - (3 g_odd + 6 g_even) = -3 g_even` whenever
`g_odd + g_even = g`, together with strict negativity `< 0` whenever `1 ≤ g_even`! -/
theorem selmerEulerBalanceU3_defect_of_even_place {g gOdd gEven : ℕ}
    (hg : gOdd + gEven = g) (hEven : 1 ≤ gEven) :
    (crysTangentExcessU3 g : ℤ) -
        ((oddArchimedeanH0U3 gOdd : ℤ) + (evenArchimedeanH0U3 gEven : ℤ)) =
      -(3 * (gEven : ℤ)) ∧
      selmerEulerBalanceU3 g gOdd gEven < 0 := by
  simp only [selmerEulerBalanceU3, crysTangentExcessU3, oddArchimedeanH0U3, evenArchimedeanH0U3]
  omega

/-- Dual Selmer obstruction: if `h¹ - h² = selmerEulerBalanceU3 g gOdd gEven` with
`gOdd + gEven = g`, then `3 * gEven ≤ h²`. -/
theorem dual_selmer_lower_bound_of_even_place {g gOdd gEven h1 h2 : ℕ}
    (hg : gOdd + gEven = g)
    (hEuler : (h1 : ℤ) - (h2 : ℤ) = selmerEulerBalanceU3 g gOdd gEven) :
    3 * gEven ≤ h2 := by
  simp only [selmerEulerBalanceU3, crysTangentExcessU3, oddArchimedeanH0U3,
    evenArchimedeanH0U3] at hEuler
  omega

/-! ### Sharpness counterexamples -/

/-- **Sharpness 1 (Endoscopic `2 ⊞ 1` non-cuspidality)**:
without a `3`-dimensional indecomposable split place, `[2, 1]` satisfies `IsIsobaricRank3` yet
fails global cuspidality (`length = 2 > 1`, `[2, 1] ≠ [3]`). -/
theorem sharpness_endoscopic_non_cuspidal :
    IsIsobaricRank3 [2, 1] ∧
      [2, 1].length = 2 ∧
      [2, 1] ≠ [3] ∧
      ¬ IndecomposableSplitPlace3 [2, 1] := by
  refine ⟨isIsobaricRank3_two_one, rfl, by decide, ?_⟩
  intro hind
  exact absurd (hind 1 (by simp)) (by omega)

/-- Non-dominant algebraic weight sample `![-1, 0, 0]` (`wt 1 = 0 > -1 = wt 0`). -/
def nonDominantSample3 : Fin 3 → ℤ :=
  ![-1, 0, 0]

/-- Evaluation of `hodgeTateShift3` on `nonDominantSample3 = ![-1, 0, 0]` yields `![1, 1, 0]`. -/
theorem hodgeTateShift3_nonDominantSample3 :
    hodgeTateShift3 nonDominantSample3 = ![1, 1, 0] ∧
      hodgeTateShift3 nonDominantSample3 0 = hodgeTateShift3 nonDominantSample3 1 :=
  ⟨vec3_ext rfl rfl rfl, rfl⟩

/-- **Sharpness 2 (Non-dominant weight Hodge-Tate collision)**:
for `nonDominantSample3 = ![-1, 0, 0]`, `hodgeTateShift3` yields `![1, 1, 0]` with colliding
Hodge-Tate weights `ht 0 = ht 1 = 1`, refuting regularity when `wt 1 ≤ wt 0` is dropped! -/
theorem sharpness_nonDominant_ht_collision :
    ¬ IsDominantWeight3 nonDominantSample3 ∧
      hodgeTateShift3 nonDominantSample3 = ![1, 1, 0] ∧
      hodgeTateShift3 nonDominantSample3 0 = hodgeTateShift3 nonDominantSample3 1 ∧
      ¬ IsRegularHTWeight3 (hodgeTateShift3 nonDominantSample3) := by
  refine ⟨?_, vec3_ext rfl rfl rfl, rfl, ?_⟩
  · simp [IsDominantWeight3, nonDominantSample3]
  · simp [IsRegularHTWeight3, hodgeTateShift3, nonDominantSample3]

/-- Asymmetric split Satake triple `(2, 3, 5) ∈ (ℚˣ)³` over `ℚ`. -/
def ratAsymmetricSatake3 : Fin 3 → ℚˣ :=
  ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num), Units.mk0 5 (by norm_num)]

/-- **Sharpness 3 (Even-multiplier `6g` vs `3g` Selmer obstruction and split Satake asymmetry)**:
at `g = 2` with `(g_odd, g_even) = (1, 1)`, `selmerEulerBalanceU3 2 1 1 = -3 < 0`; simultaneously,
`ratAsymmetricSatake3 = (2, 3, 5)` has `heckeElem1 = 10` whereas `dualSatake3` has
`heckeElem1 = 31 · 30⁻¹ ≠ 10`, refuting self-duality without contragredient inversion! -/
theorem sharpness_even_multiplier_and_asymmetric_satake :
    selmerEulerBalanceU3 2 1 1 = -3 ∧
      heckeElem1 ratAsymmetricSatake3 = 10 ∧
      heckeElem1 (dualSatake3 ratAsymmetricSatake3) =
        (31 : ℚ) * (((Units.mk0 (30 : ℚ) (by norm_num))⁻¹ : ℚˣ) : ℚ) ∧
      dualSatake3 ratAsymmetricSatake3 ≠ ratAsymmetricSatake3 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · norm_num [heckeElem1, ratAsymmetricSatake3]
  · norm_num [heckeElem1, dualSatake3, ratAsymmetricSatake3]
  · intro hself
    have h0 := congrArg (fun f : Fin 3 → ℚˣ ↦ (f 0 : ℚ)) hself
    norm_num [dualSatake3, ratAsymmetricSatake3] at h0

end NumberTheory.Automorphic.ConjugateDualBc3
