/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import PaperLib.InformationTheory.Coding.AffineCartesian.Basic
public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import PaperLib.InformationTheory.Coding.AffineCartesian.MinimumDistance

/-!
# Affine Cartesian Codes: Euclidean Duality, RS/RM Bridges, and Concrete Witnesses

Beelen–Datta Euclidean duality for affine Cartesian codes $\mathrm{AC}_q(u, \mathcal{A})$,
canonical identifications with Reed–Solomon codes ($m = 1$) and generalized Reed–Muller codes
($A_i = F$), and concrete `[6, 3, 3]_5` witnesses over `ZMod 5`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.gridDualWeight`: the Beelen–Datta dual column multiplier at a grid
  point `x : ↥(cartesianGrid A)`.
* `PaperLib.InformationTheory.cartesianGridFinOneEquiv`: canonical coordinate equivalence
  `↥(cartesianGrid A) ≃ ↥(A 0)` when `m = 1`.
* `PaperLib.InformationTheory.cartesianGridUnivEquiv`: canonical coordinate equivalence
  `↥(cartesianGrid (fun _ : Fin m ↦ Finset.univ)) ≃ (Fin m → F)` for finite `F`.
* `PaperLib.InformationTheory.zmodFiveTestGrid`: concrete non-square Cartesian grid
  `{0, 1} × {0, 1, 2}` over `ZMod 5`.

## Main results

* `PaperLib.InformationTheory.gridDualWeight_def`,
  `PaperLib.InformationTheory.inv_coe_gridDualWeight_eq_prod_deriv`,
  `PaperLib.InformationTheory.euclideanDual_affineCartesianCode`: Beelen–Datta Euclidean duality
  identifying `Submodule.euclideanDual (affineCartesianCode F u A)` with the diagonally scaled
  affine Cartesian code of order `K - u - 1`.
* `PaperLib.InformationTheory.cartesianGridFinOneEquiv_apply`,
  `PaperLib.InformationTheory.affineCartesianCode_fin_one_eq_map_reedSolomonCode`,
  `PaperLib.InformationTheory.cartesianGridUnivEquiv_apply`,
  `PaperLib.InformationTheory.affineCartesianCode_univ_eq_map_reedMullerCode`: Reed–Solomon
  (`m = 1`) and generalized Reed–Muller (`A_i = Finset.univ`) specializations.
* `PaperLib.InformationTheory.finrank_affineCartesianCode_zmod_five`,
  `PaperLib.InformationTheory.nontrivial_affineCartesianCode_zmod_five`,
  `PaperLib.InformationTheory.hammingMinDist_affineCartesianCode_zmod_five`,
  `PaperLib.InformationTheory.euclideanDual_affineCartesianCode_zmod_five`: concrete `[6, 3, 3]_5`
  evaluations over `ZMod 5`.

## References

* P. Beelen and M. Datta, *Generalized Hamming weights of affine Cartesian codes*,
  Finite Fields and Their Applications **51** (2018), 130–145,
  doi:10.1016/j.ffa.2018.01.006.
* H. H. López, C. Rentería-Márquez, and R. H. Villarreal, *Affine cartesian codes*,
  Designs, Codes and Cryptography **70** (2014), no. 1–2, 5–19,
  doi:10.1007/s10623-012-9714-2.
* J. H. van Lint and G. van der Geer, *Introduction to Coding Theory and Algebraic Geometry*,
  DMV Seminar **12**, Birkhäuser, Basel, 1988, doi:10.1007/978-3-0348-9286-5.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*,
  Cambridge University Press, Cambridge, 2003, ISBN 978-0-521-78280-7.

## Tags

coding theory, affine Cartesian code, Euclidean duality, Reed-Solomon code, Reed-Muller code
-/

open Finset Submodule TauCeti InformationTheory
open scoped BigOperators

namespace PaperLib.InformationTheory

public section

noncomputable section

/-! ### 1. Beelen–Datta Euclidean duality -/

section Duality

/-- The Beelen–Datta dual column multiplier at `x : ↥(cartesianGrid A)`. -/
def gridDualWeight (F : Type*) [Field F] {m : ℕ} (A : Fin m → Finset F)
    (x : ↥(cartesianGrid A)) : Fˣ := ∏ i : Fin m,
  grsNodalUnit (Subtype.val_injective : Function.Injective (fun a : ↥(A i) ↦ (a : F)))
    ⟨x.1 i, (mem_cartesianGrid_iff.mp x.2) i⟩

/-- Definitional product formula for `PaperLib.InformationTheory.gridDualWeight`. -/
theorem gridDualWeight_def (F : Type*) [Field F] {m : ℕ} (A : Fin m → Finset F)
    (x : ↥(cartesianGrid A)) : gridDualWeight F A x = ∏ i : Fin m,
      grsNodalUnit (Subtype.val_injective : Function.Injective (fun a : ↥(A i) ↦ (a : F)))
        ⟨x.1 i, (mem_cartesianGrid_iff.mp x.2) i⟩ := (rfl)

/-- `((gridDualWeight F A x)⁻¹ : F)` equals the product over `i` of `(g_i)'.eval (x.1 i)`. -/
theorem inv_coe_gridDualWeight_eq_prod_deriv (F : Type*) [Field F] {m : ℕ}
    (A : Fin m → Finset F) (x : ↥(cartesianGrid A)) : ((gridDualWeight F A x)⁻¹ : F) =
      ∏ i : Fin m, (Polynomial.derivative (gridUnivariateVanishingPoly F (A i))).eval (x.1 i) := by
  classical
  rw [gridDualWeight_def, Units.coe_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [coe_grsNodalUnit, Finset.prod_inv_distrib]
  simp only [inv_inv]
  have hderiv := Polynomial.eval_multiset_prod_X_sub_C_derivative
    (S := (A i).val) (r := x.1 i) ((mem_cartesianGrid_iff.mp x.2) i)
  have hpoly : gridUnivariateVanishingPoly F (A i) =
      (Multiset.map (fun γ ↦ Polynomial.X - Polynomial.C γ) (A i).val).prod :=
    (gridUnivariateVanishingPoly_def F (A i)).trans (Finset.prod_eq_multiset_prod _ _)
  rw [hpoly, hderiv, show (Multiset.map (fun γ ↦ x.1 i - γ) ((A i).val.erase (x.1 i))).prod =
      ∏ γ ∈ (A i).erase (x.1 i), (x.1 i - γ) from by
        rw [Finset.prod_eq_multiset_prod, Finset.erase_val]]
  refine Finset.prod_bij (fun b _ ↦ b.1) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun γ hγ ↦ ?_) (fun _ _ ↦ rfl)
  · exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext h), b.2⟩
  · exact ⟨⟨γ, (Finset.mem_erase.mp hγ).2⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hγ).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩

private lemma sum_gridDualWeight_mul_gridMonomialFun_eq_zero {F : Type*} [Field F] {m : ℕ}
    {A : Fin m → Finset F} {k : Fin m → ℕ} (hk : ∑ i, k i < ∑ i, (#(A i) - 1)) :
    ∑ x : ↥(cartesianGrid A), (gridDualWeight F A x : F) * gridMonomialFun F A k x = 0 := by
  have hex : ∃ i₀ : Fin m, k i₀ < #(A i₀) - 1 := by
    by_contra hall
    push Not at hall
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ ↦ hall i
    omega
  rcases hex with ⟨i₀, hi₀⟩
  let e : ↥(cartesianGrid A) ≃ (∀ i : Fin m, ↥(A i)) :=
    { toFun := fun x i ↦ ⟨x.1 i, (mem_cartesianGrid_iff.mp x.2) i⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).1, mem_cartesianGrid_iff.mpr fun i ↦ (y i).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl }
  let g (i : Fin m) (a : ↥(A i)) : F :=
    (grsNodalUnit (Subtype.val_injective : Function.Injective (fun b : ↥(A i) ↦ (b : F))) a : F) *
      (a : F) ^ k i
  have hrewrite :
      (∑ x : ↥(cartesianGrid A), (gridDualWeight F A x : F) * gridMonomialFun F A k x) =
        ∑ y : (∀ i : Fin m, ↥(A i)), ∏ i : Fin m, g i (y i) := by
    rw [← e.sum_comp]
    exact Fintype.sum_congr _ _ fun x ↦ by
      simp only [e, Equiv.coe_fn_mk, gridDualWeight_def, Units.coe_prod, gridMonomialFun_apply,
        Finset.prod_mul_distrib, g]
  rw [hrewrite, ← Fintype.prod_sum]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  have hdeg : (Polynomial.X ^ k i₀ : Polynomial F).degree < ↑(Fintype.card ↥(A i₀) - 1) := by
    rw [Polynomial.degree_X_pow, Fintype.card_coe]
    exact Nat.cast_lt.mpr hi₀
  simpa [g] using sum_grsNodalUnit_mul_eval_eq_zero
    (Subtype.val_injective : Function.Injective (fun a : ↥(A i₀) ↦ (a : F))) hdeg

/-- **Beelen–Datta Euclidean duality theorem**. -/
theorem euclideanDual_affineCartesianCode (F : Type*) [Field F] {u : ℤ} {m : ℕ}
    {A : Fin m → Finset F} (hA : ∀ i, (A i).Nonempty) :
    Submodule.euclideanDual (affineCartesianCode F u A) =
      (affineCartesianCode F ((∑ i, (#(A i) - 1 : ℤ)) - u - 1) A).map
        (monomialEquiv (gridDualWeight F A) (Equiv.refl _) :
          (↥(cartesianGrid A) → F) →ₗ[F] (↥(cartesianGrid A) → F)) := by
  let u' : ℤ := (∑ i, (#(A i) - 1 : ℤ)) - u - 1
  have hA1 : ∀ i, 1 ≤ #(A i) := fun i ↦ Finset.card_pos.mpr (hA i)
  have hcast : ((∑ i : Fin m, (#(A i) - 1) : ℕ) : ℤ) = ∑ i : Fin m, (#(A i) - 1 : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by have := hA1 i; omega
  -- Step 1: Show the scaled dual-degree code is contained in the Euclidean dual.
  have hle :
      (affineCartesianCode F u' A).map (monomialEquiv (gridDualWeight F A) (Equiv.refl _) :
          (↥(cartesianGrid A) → F) →ₗ[F] (↥(cartesianGrid A) → F)) ≤
        Submodule.euclideanDual (affineCartesianCode F u A) := by
    rw [affineCartesianCode_eq_span_gridMonomialFun, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, affineCartesianCode_eq_span_gridMonomialFun,
      Submodule.mem_euclideanDual_span]
    rintro _ ⟨d, hd, rfl⟩
    have hds := (mem_gridReducedExponentsLE_iff.mp hd).2
    have hes := (mem_gridReducedExponentsLE_iff.mp he).2
    rw [← Nat.cast_sum] at hds hes
    have hlt_sum : ∑ i, (d + e) i < ∑ i, (#(A i) - 1) := by
      have hadd : ∑ i : Fin m, (d + e) i = (∑ i, d i) + ∑ i, e i := Finset.sum_add_distrib
      omega
    have hdot : gridMonomialFun F A d ⬝ᵥ (monomialEquiv (gridDualWeight F A) (Equiv.refl _) :
            (↥(cartesianGrid A) → F) →ₗ[F] (↥(cartesianGrid A) → F)) (gridMonomialFun F A e) =
        ∑ x : ↥(cartesianGrid A), (gridDualWeight F A x : F) * gridMonomialFun F A (d + e) x := by
      simp only [dotProduct, LinearEquiv.coe_coe, monomialEquiv_apply, Equiv.refl_symm,
        Equiv.refl_apply, gridMonomialFun_add, Pi.mul_apply]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hdot]
    exact sum_gridDualWeight_mul_gridMonomialFun_eq_zero hlt_sum
  -- Step 2: Deduce equality by comparing vector-space dimensions via the complement involution.
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hdual_dim := Submodule.finrank_add_finrank_euclideanDual (affineCartesianCode F u A)
  have hsum_dim := card_gridReducedExponentsLE_add_compl hA1 u
  have hu'_eq : u' = (∑ i, (#(A i) - 1 : ℤ)) - 1 - u := by dsimp only [u']; omega
  rw [finrank_affineCartesianCode, Fintype.card_coe, card_cartesianGrid,
    ← card_gridReducedExponents A] at hdual_dim
  rw [LinearEquiv.finrank_map_eq, finrank_affineCartesianCode, hu'_eq]
  omega

end Duality

/-! ### 2. Bridges to Reed–Solomon and Reed–Muller codes, and concrete `ZMod 5` witnesses -/

section BridgesAndWitnesses

/-- Canonical coordinate equivalence `↥(cartesianGrid A) ≃ ↥(A 0)` when `m = 1`. -/
@[expose] def cartesianGridFinOneEquiv {F : Type*} (A : Fin 1 → Finset F) :
    ↥(cartesianGrid A) ≃ ↥(A 0) where
  toFun x := ⟨x.1 0, (mem_cartesianGrid_iff.mp x.2) 0⟩
  invFun a := ⟨fun _ ↦ a.1, mem_cartesianGrid_iff.mpr fun i ↦ by fin_cases i; exact a.2⟩
  left_inv _ := Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
  right_inv _ := Subtype.ext rfl

/-- Evaluation of `cartesianGridFinOneEquiv A`. -/
@[simp, grind =] theorem cartesianGridFinOneEquiv_apply {F : Type*} (A : Fin 1 → Finset F)
    (x : ↥(cartesianGrid A)) : (cartesianGridFinOneEquiv A x : F) = x.1 0 := (rfl)

/-- **Reed–Solomon bridge**: for `m = 1`, `affineCartesianCode F u A` is the coordinate-relabeled
image of `reedSolomonCode (Subtype.val : ↥(A 0) → F) (u + 1).toNat`. -/
theorem affineCartesianCode_fin_one_eq_map_reedSolomonCode (F : Type*) [Field F] (u : ℤ)
    (A : Fin 1 → Finset F) : affineCartesianCode F u A =
      (reedSolomonCode (Subtype.val : ↥(A 0) → F) (u + 1).toNat).map
        (LinearEquiv.funCongrLeft F F (cartesianGridFinOneEquiv A) :
          (↥(A 0) → F) →ₗ[F] (↥(cartesianGrid A) → F)) := by
  by_cases hu_neg : u < 0
  · rw [affineCartesianCode_of_neg F hu_neg, show (u + 1).toNat = 0 by omega,
      reedSolomonCode_zero, Submodule.map_bot]
  · have hu_nonneg : 0 ≤ u := le_of_not_gt hu_neg
    lift u to ℕ using hu_nonneg
    rw [show ((u : ℤ) + 1).toNat = u + 1 by omega]
    by_cases htop : (#(A 0) - 1 : ℤ) ≤ u
    · have hcard : Fintype.card ↥(A 0) ≤ u + 1 := by rw [Fintype.card_coe]; omega
      rw [affineCartesianCode_eq_top_of_le F (by simpa using htop),
        reedSolomonCode_eq_top_of_card_le Subtype.val_injective hcard, Submodule.map_top,
        LinearEquiv.range]
    · -- Intermediate regime `0 ≤ u < #(A 0) - 1`: compare via span inclusion and dimension.
      have hu_lt : u + 1 ≤ #(A 0) := by omega
      have hle : affineCartesianCode F (u : ℤ) A ≤
          (reedSolomonCode (Subtype.val : ↥(A 0) → F) (u + 1)).map
            (LinearEquiv.funCongrLeft F F (cartesianGridFinOneEquiv A) :
              (↥(A 0) → F) →ₗ[F] (↥(cartesianGrid A) → F)) := by
        rw [affineCartesianCode_eq_span_gridMonomialFun, Submodule.span_le]
        rintro _ ⟨d, hd, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_map_equiv, mem_reedSolomonCode]
        have hd_le : d 0 ≤ u := by
          have := (mem_gridReducedExponentsLE_iff.mp hd).2
          rw [Fin.sum_univ_one] at this
          omega
        refine ⟨Polynomial.X ^ d 0, Polynomial.mem_degreeLT.mpr (by
          rw [Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr (by omega)), fun a ↦ ?_⟩
        simp only [Polynomial.eval_pow, Polynomial.eval_X, LinearEquiv.funCongrLeft_symm,
          LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, gridMonomialFun_apply,
          Fin.prod_univ_one]
        rfl
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      have hexp_eq : gridReducedExponentsLE A (u : ℤ) =
          (Finset.range (u + 1)).image (fun j _ ↦ j) := by
        ext d
        simp only [mem_gridReducedExponentsLE_iff, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨_, hsum⟩
          rw [Fin.sum_univ_one] at hsum
          exact ⟨d 0, by omega, funext fun i ↦ by fin_cases i; rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨fun i ↦ by fin_cases i; exact lt_of_lt_of_le hj hu_lt,
            by rw [Fin.sum_univ_one]; change (j : ℤ) ≤ u; omega⟩
      have hinj : Function.Injective (fun (j : ℕ) (_ : Fin 1) ↦ j) :=
        fun _ _ h ↦ congrFun h 0
      rw [finrank_affineCartesianCode, hexp_eq, Finset.card_image_of_injective _ hinj,
        Finset.card_range, LinearEquiv.finrank_map_eq,
        finrank_reedSolomonCode Subtype.val_injective (by simpa [Fintype.card_coe] using hu_lt)]

/-- Canonical coordinate equivalence `↥(cartesianGrid (fun _ : Fin m ↦ Finset.univ)) ≃
(Fin m → F)` when `F` is finite. -/
@[expose] def cartesianGridUnivEquiv (F : Type*) [Fintype F] (m : ℕ) :
    ↥(cartesianGrid (fun _ : Fin m ↦ (Finset.univ : Finset F))) ≃ (Fin m → F) where
  toFun x := x.1
  invFun x := ⟨x, mem_cartesianGrid_iff.mpr fun _ ↦ Finset.mem_univ _⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- Evaluation of `cartesianGridUnivEquiv F m`. -/
@[simp, grind =] theorem cartesianGridUnivEquiv_apply (F : Type*) [Fintype F] (m : ℕ)
    (x : ↥(cartesianGrid (fun _ : Fin m ↦ (Finset.univ : Finset F)))) :
    cartesianGridUnivEquiv F m x = x.1 := (rfl)

/-- **Reed–Muller bridge**: when `F` is finite and `A = fun _ ↦ Finset.univ`,
`affineCartesianCode F u A` is the coordinate-relabeled image of `reedMullerCode F u m`. -/
theorem affineCartesianCode_univ_eq_map_reedMullerCode (F : Type*) [Field F] [Fintype F]
    (u : ℤ) (m : ℕ) :
    affineCartesianCode F u (fun _ : Fin m ↦ (Finset.univ : Finset F)) =
      (reedMullerCode F u m).map
        (LinearEquiv.funCongrLeft F F (cartesianGridUnivEquiv F m) :
          ((Fin m → F) → F) →ₗ[F]
            (↥(cartesianGrid (fun _ : Fin m ↦ (Finset.univ : Finset F))) → F)) := by
  have hexp : gridReducedExponentsLE (fun _ : Fin m ↦ (Finset.univ : Finset F)) u =
      reducedExponentsLE (Fintype.card F) u m := by
    ext d
    rw [mem_gridReducedExponentsLE_iff, mem_reducedExponentsLE_iff, Finset.card_univ]
  rw [affineCartesianCode_eq_span_gridMonomialFun, reedMullerCode_def, Submodule.map_span,
    Set.image_image, hexp]
  congr 1
  ext y
  refine exists_congr fun x ↦ and_congr_right fun _ ↦
    eq_iff_eq_cancel_right.mpr (funext fun z ↦ ?_)
  simp [gridMonomialFun_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    monomialFun_apply]

/-- Local primality fact for `5`, used to synthesize `Field (ZMod 5)` in the witnesses below. -/
local instance instFactPrimeFiveAC : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete non-square Cartesian grid `{0, 1} × {0, 1, 2}` over `ZMod 5`. -/
@[expose] def zmodFiveTestGrid : Fin 2 → Finset (ZMod 5) :=
  ![({0, 1} : Finset (ZMod 5)), ({0, 1, 2} : Finset (ZMod 5))]

private lemma card_zmodFiveTestGrid : ∀ i : Fin 2, #(zmodFiveTestGrid i) = ![2, 3] i := fun i ↦ by
  fin_cases i <;> decide

private lemma hA_gt_zmodFiveTestGrid : ∀ i, 1 < #(zmodFiveTestGrid i) := fun i ↦ by
  rw [card_zmodFiveTestGrid i]
  fin_cases i <;> decide

private lemma hA_mono_zmodFiveTestGrid : Monotone fun i ↦ #(zmodFiveTestGrid i) := fun i j hij ↦ by
  dsimp only
  rw [card_zmodFiveTestGrid i, card_zmodFiveTestGrid j]
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · decide
  · exact absurd hij (by decide)
  · exact le_rfl

/-- Concrete non-vacuity witness: `affineCartesianCode (ZMod 5) 1 zmodFiveTestGrid` has dimension
`3`. -/
theorem finrank_affineCartesianCode_zmod_five :
    Module.finrank (ZMod 5) (affineCartesianCode (ZMod 5) 1 zmodFiveTestGrid) = 3 := by
  have hdim := intCast_finrank_affineCartesianCode_eq_affineCartesianDim (ZMod 5)
    zmodFiveTestGrid 1
  have hrhs : affineCartesianDim 2 (fun i ↦ #(zmodFiveTestGrid i)) 1 = 3 := by
    rw [show (fun i ↦ #(zmodFiveTestGrid i)) = ![2, 3] from funext card_zmodFiveTestGrid,
      affineCartesianDim_def]
    decide
  exact_mod_cast (by simpa [hrhs] using hdim :
    (Module.finrank (ZMod 5) (affineCartesianCode (ZMod 5) 1 zmodFiveTestGrid) : ℤ) = (3 : ℕ))

/-- Concrete non-vacuity witness: `affineCartesianCode (ZMod 5) 1 zmodFiveTestGrid` is
nontrivial. -/
theorem nontrivial_affineCartesianCode_zmod_five :
    Nontrivial (affineCartesianCode (ZMod 5) 1 zmodFiveTestGrid) :=
  (Module.finrank_pos_iff (R := ZMod 5)).mp
    (by rw [finrank_affineCartesianCode_zmod_five]; omega)

/-- Concrete minimum distance witness: `affineCartesianCode (ZMod 5) 1 zmodFiveTestGrid` has
minimum Hamming distance `3`. -/
theorem hammingMinDist_affineCartesianCode_zmod_five :
    (affineCartesianCode (ZMod 5) 1 zmodFiveTestGrid :
      Set (↥(cartesianGrid zmodFiveTestGrid) → ZMod 5)).hammingMinDist = 3 := by
  have huK : 1 ≤ ∑ i : Fin 2, (#(zmodFiveTestGrid i) - 1) := by simp [card_zmodFiveTestGrid]
  have hmd := hammingMinDist_affineCartesianCode (ZMod 5) hA_gt_zmodFiveTestGrid
    hA_mono_zmodFiveTestGrid huK
  have hrhs : affineCartesianMinDist (fun i ↦ #(zmodFiveTestGrid i)) 1 = 3 := by
    rw [affineCartesianMinDist_eq_of_decomp hA_gt_zmodFiveTestGrid (p := (0, 1))
      (by simp) (by simp [card_zmodFiveTestGrid]) (by simp)]
    simp only [Fin.isValue]
    decide
  simpa [hrhs] using hmd

/-- Concrete Euclidean duality witness: `affineCartesianCode (ZMod 5) 1 zmodFiveTestGrid` is
monomially equivalent to its own Euclidean dual via `gridDualWeight (ZMod 5) zmodFiveTestGrid`. -/
theorem euclideanDual_affineCartesianCode_zmod_five :
    Submodule.euclideanDual (affineCartesianCode (ZMod 5) 1 zmodFiveTestGrid) =
      (affineCartesianCode (ZMod 5) 1 zmodFiveTestGrid).map
        (monomialEquiv (gridDualWeight (ZMod 5) zmodFiveTestGrid) (Equiv.refl _) :
          (↥(cartesianGrid zmodFiveTestGrid) → ZMod 5) →ₗ[ZMod 5]
            (↥(cartesianGrid zmodFiveTestGrid) → ZMod 5)) := by
  have hA : ∀ i, (zmodFiveTestGrid i).Nonempty := fun i ↦
    Finset.card_pos.mp (lt_trans Nat.zero_lt_one (hA_gt_zmodFiveTestGrid i))
  have hsum : (∑ i : Fin 2, (#(zmodFiveTestGrid i) - 1 : ℤ)) = 3 := by
    simp [card_zmodFiveTestGrid]
  have hdual := euclideanDual_affineCartesianCode (ZMod 5) (u := 1) hA
  rwa [hsum, show (3 : ℤ) - 1 - 1 = 1 by norm_num] at hdual

end BridgesAndWitnesses

end

end

end PaperLib.InformationTheory
