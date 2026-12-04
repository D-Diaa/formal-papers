/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LSeries.Classical
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FilledCover.AnalyticBelyiPair
import TauCeti.Analysis.Complex.Fuchsian.Compactification.RamificationDegree
import TauCeti.Analysis.Complex.Fuchsian.Compactification.RiemannHurwitz
import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Cofinite
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Signature
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.Complex.FundamentalClass
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.Triangulation.Puncture
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.WithCenter
import TauCeti.Topology.Triangulable.Basic

/-!
# Congruence Subgroup Indices, Cusp Widths, Elliptic Points, and Riemann–Hurwitz Genus

This module develops the arithmetic and geometric invariants of the classical congruence subgroups
$\Gamma(N) \le \Gamma_1(N) \le \Gamma_0(N) \le \mathrm{SL}_2(\mathbb{Z})$ and the compactified
modular curve $X_0(N)$, proved under standard Lean axioms.

## Main declarations

* `AlgebraicGeometry.MilnorMumfordCongruence.congruenceSubgroup_chain`,
  `AlgebraicGeometry.MilnorMumfordCongruence.sl2ZModHom`,
  `AlgebraicGeometry.MilnorMumfordCongruence.ker_sl2ZModHom`,
  `AlgebraicGeometry.MilnorMumfordCongruence.sl2ZModHom_surjective`,
  `AlgebraicGeometry.MilnorMumfordCongruence.upperTransvection`,
  `AlgebraicGeometry.MilnorMumfordCongruence.lowerTransvection`,
  `AlgebraicGeometry.MilnorMumfordCongruence.sl2Z_transvection_closure_eq_top`,
  `AlgebraicGeometry.MilnorMumfordCongruence.sl2ZMod_transvection_closure_eq_top`:
  the congruence subgroup chain, the mod-$N$ reduction homomorphism
  $\mathrm{SL}_2(\mathbb{Z}) \to \mathrm{SL}_2(\mathbb{Z}/N\mathbb{Z})$ with kernel $\Gamma(N)$,
  Whitehead–Bruhat elementary transvection factorizations, and surjectivity onto
  $\mathrm{SL}_2(\mathbb{Z}/N\mathbb{Z})$.
* `AlgebraicGeometry.MilnorMumfordCongruence.congruenceGamma0_index_dedekindPsi`,
  `AlgebraicGeometry.MilnorMumfordCongruence.gamma_index_rat`,
  `AlgebraicGeometry.MilnorMumfordCongruence.gamma1_index_rat`,
  `AlgebraicGeometry.MilnorMumfordCongruence.gamma1_relIndex_gamma0`,
  `AlgebraicGeometry.MilnorMumfordCongruence.gamma_relIndex_gamma1`:
  exact index formulas in $\mathbb{N}$ and $\mathbb{Q}$ for $\Gamma_0(N)$, $\Gamma_1(N)$, and
  $\Gamma(N)$, together with the relative indices $[\Gamma_0(N):\Gamma_1(N)] = \varphi(N)$ and
  $[\Gamma_1(N):\Gamma(N)] = N$.
* `AlgebraicGeometry.MilnorMumfordCongruence.gamma0CuspCount`,
  `AlgebraicGeometry.MilnorMumfordCongruence.gamma0CuspWidth`,
  `AlgebraicGeometry.MilnorMumfordCongruence.cuspCount_gamma0_eq_sum_totient`,
  `AlgebraicGeometry.MilnorMumfordCongruence.sum_gamma0CuspWidth_eq_dedekindPsi`,
  `AlgebraicGeometry.MilnorMumfordCongruence.cuspCount_gamma0_prime`:
  cusp widths $N / \gcd(d^2, N)$ for $\Gamma_0(N)$, the cusp count formula
  $\nu_\infty(\Gamma_0(N)) = \sum_{d \mid N} \varphi(\gcd(d, N/d))$, and the sum-of-cusp-widths
  identity $\sum_{d \mid N} \varphi(\gcd(d, N/d)) \cdot (N / \gcd(d^2, N)) = \psi(N)$.
* `AlgebraicGeometry.MilnorMumfordCongruence.gamma0OrderTwoCount`,
  `AlgebraicGeometry.MilnorMumfordCongruence.gamma0OrderThreeCount`,
  `AlgebraicGeometry.MilnorMumfordCongruence.orderTwoEllipticCount_gamma0_prod_formula`,
  `AlgebraicGeometry.MilnorMumfordCongruence.orderThreeEllipticCount_gamma0_prod_formula`:
  coprime multiplicativity, prime-power Legendre-symbol formulas, and full Euler-product formulas
  for the elliptic point counts $\nu_2(\Gamma_0(N))$ and $\nu_3(\Gamma_0(N))$.
* `AlgebraicGeometry.MilnorMumfordCongruence.gamma0Genus`,
  `AlgebraicGeometry.MilnorMumfordCongruence.modularCurveX0_ellipticPoints_cuspCount_genus`,
  `AlgebraicGeometry.MilnorMumfordCongruence.gamma0Genus_smallPrimes`,
  `AlgebraicGeometry.MilnorMumfordCongruence.gamma0Genus_composite_witnesses`:
  the rational Riemann–Hurwitz genus formula for $X_0(N)$ and explicit prime and composite
  evaluations.
-/

open scoped MatrixGroups

namespace AlgebraicGeometry.MilnorMumfordCongruence

public section

/-! ### Section 1: Congruence Subgroups Chain, Transvections, and Mod-$N$ Surjectivity -/

/-- The classical nested chain of congruence subgroups
`Γ(N) ≤ Γ₁(N) ≤ Γ₀(N)` in `SL(2, ℤ)`. -/
theorem congruenceSubgroup_chain (N : ℕ) :
    CongruenceSubgroup.Gamma N ≤ CongruenceSubgroup.Gamma1 N ∧
      CongruenceSubgroup.Gamma1 N ≤ CongruenceSubgroup.Gamma0 N :=
  ⟨CongruenceSubgroup.Gamma_le_Gamma1 N, CongruenceSubgroup.Gamma1_in_Gamma0 N⟩

/-- The mod-`N` reduction group homomorphism `SL(2, ℤ) →* SL(2, ZMod N)`. -/
def sl2ZModHom (N : ℕ) : SL(2, ℤ) →* Matrix.SpecialLinearGroup (Fin 2) (ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))

/-- Unapplied definitional equation for `sl2ZModHom`. -/
theorem sl2ZModHom_def (N : ℕ) :
    sl2ZModHom N = Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) := by
  rfl

/-- Evaluation formula for `sl2ZModHom`. -/
@[simp]
theorem sl2ZModHom_apply (N : ℕ) (γ : SL(2, ℤ)) :
    sl2ZModHom N γ = Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ := by
  rfl

/-- The kernel of the mod-`N` reduction homomorphism `sl2ZModHom N` is the principal congruence
subgroup `Γ(N)`. -/
theorem ker_sl2ZModHom (N : ℕ) :
    (sl2ZModHom N).ker = CongruenceSubgroup.Gamma N := by
  ext γ
  simp only [MonoidHom.mem_ker, sl2ZModHom_apply]
  constructor
  · intro hγ
    rw [CongruenceSubgroup.Gamma_mem]
    have hmat :
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ :
          Matrix (Fin 2) (Fin 2) (ZMod N))) = (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) :=
      congrArg Subtype.val hγ
    have h00 := congrFun (congrFun hmat 0) 0
    have h01 := congrFun (congrFun hmat 0) 1
    have h10 := congrFun (congrFun hmat 1) 0
    have h11 := congrFun (congrFun hmat 1) 1
    simpa [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.one_apply] using
      And.intro h00 (And.intro h01 (And.intro h10 h11))
  · intro hγ
    apply Subtype.ext
    simpa [Matrix.SpecialLinearGroup.map_apply_coe] using
      CongruenceSubgroup.map_eq_one_of_mem_Gamma hγ

/-- The upper triangular elementary transvection `!![1, x; 0, 1]` in `SL(2, R)`. -/
def upperTransvection {R : Type*} [CommRing R] (x : R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The lower triangular elementary transvection `!![1, 0; x, 1]` in `SL(2, R)`. -/
def lowerTransvection {R : Type*} [CommRing R] (x : R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two]⟩

/-- Underlying matrix of `upperTransvection x`. -/
@[simp]
theorem upperTransvection_coe {R : Type*} [CommRing R] (x : R) :
    (upperTransvection x : Matrix (Fin 2) (Fin 2) R) = !![1, x; 0, 1] := by
  rfl

/-- Underlying matrix of `lowerTransvection x`. -/
@[simp]
theorem lowerTransvection_coe {R : Type*} [CommRing R] (x : R) :
    (lowerTransvection x : Matrix (Fin 2) (Fin 2) R) = !![1, 0; x, 1] := by
  rfl

/-- Upper transvections satisfy `U(0) = 1`. -/
@[simp]
theorem upperTransvection_zero {R : Type*} [CommRing R] :
    upperTransvection (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Lower transvections satisfy `L(0) = 1`. -/
@[simp]
theorem lowerTransvection_zero {R : Type*} [CommRing R] :
    lowerTransvection (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Upper transvections multiply additively: `U(x) * U(y) = U(x + y)`. -/
theorem upperTransvection_mul {R : Type*} [CommRing R] (x y : R) :
    upperTransvection x * upperTransvection y = upperTransvection (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Lower transvections multiply additively: `L(x) * L(y) = L(x + y)`. -/
theorem lowerTransvection_mul {R : Type*} [CommRing R] (x y : R) :
    lowerTransvection x * lowerTransvection y = lowerTransvection (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Inverse of an upper transvection: `U(x)⁻¹ = U(-x)`. -/
@[simp]
theorem upperTransvection_inv {R : Type*} [CommRing R] (x : R) :
    (upperTransvection x)⁻¹ = upperTransvection (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [upperTransvection_mul, add_neg_cancel, upperTransvection_zero]

/-- `upperTransvection (1 : ℤ)` equals the modular generator `ModularGroup.T`. -/
theorem upperTransvection_one_eq_T :
    upperTransvection (1 : ℤ) = ModularGroup.T := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]

/-- Reduction of `upperTransvection` under `sl2ZModHom`. -/
theorem sl2ZModHom_upperTransvection (N : ℕ) (k : ℤ) :
    sl2ZModHom N (upperTransvection k) = upperTransvection (k : ZMod N) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Reduction of `lowerTransvection` under `sl2ZModHom`. -/
theorem sl2ZModHom_lowerTransvection (N : ℕ) (k : ℤ) :
    sl2ZModHom N (lowerTransvection k) = lowerTransvection (k : ZMod N) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Whitehead's diagonal factorization into four elementary transvections over any commutative
ring: for any unit `u : Rˣ`, the diagonal matrix `diag(u, u⁻¹)` factors explicitly as
`U(u - 1) * L(1) * U(u⁻¹ - 1) * L(-u)`. -/
theorem whiteheadDiag_eq_transvection_prod {R : Type*} [CommRing R] (u : Rˣ) :
    (⟨!![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)], by
        simp [Matrix.det_fin_two]⟩ : Matrix.SpecialLinearGroup (Fin 2) R) =
      upperTransvection ((u : R) - 1) * lowerTransvection (1 : R) *
        upperTransvection (((u⁻¹ : Rˣ) : R) - 1) * lowerTransvection (-(u : R)) := by
  apply Subtype.ext
  change !![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)] =
    (((upperTransvection ((u : R) - 1) * lowerTransvection (1 : R) *
        upperTransvection (((u⁻¹ : Rˣ) : R) - 1) * lowerTransvection (-(u : R)) :
        Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R))
  simp only [Matrix.SpecialLinearGroup.coe_mul, upperTransvection_coe, lowerTransvection_coe]
  have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hu
  · linear_combination -hu

/-- Bruhat–Gauss transvection factorization in `SL(2, R)`: any matrix `A ∈ SL(2, R)` whose
`(0, 0)` entry is a unit lies in the subgroup generated by elementary transvections. -/
theorem mem_transvectionClosure_of_isUnit_zero_zero {R : Type*} [CommRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) (hu : IsUnit (A 0 0)) :
    A ∈ Subgroup.closure
      (Set.range (upperTransvection (R := R)) ∪ Set.range (lowerTransvection (R := R))) := by
  rcases hu with ⟨u, hu⟩
  set S := Subgroup.closure
    (Set.range (upperTransvection (R := R)) ∪ Set.range (lowerTransvection (R := R)))
  have hU : ∀ x : R, upperTransvection x ∈ S := fun x ↦
    Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
  have hL : ∀ x : R, lowerTransvection x ∈ S := fun x ↦
    Subgroup.subset_closure (Or.inr ⟨x, rfl⟩)
  let D : Matrix.SpecialLinearGroup (Fin 2) R :=
    ⟨!![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)], by simp [Matrix.det_fin_two]⟩
  have hD : D ∈ S := by
    have hDw := whiteheadDiag_eq_transvection_prod u
    change D = _ at hDw
    rw [hDw]
    exact mul_mem (mul_mem (mul_mem (hU _) (hL _)) (hU _)) (hL _)
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact A.prop
  have hu1 : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
  have hfact :
      A = lowerTransvection (A 1 0 * ((u⁻¹ : Rˣ) : R)) * D *
        upperTransvection (((u⁻¹ : Rˣ) : R) * A 0 1) := by
    apply Subtype.ext
    change (A : Matrix (Fin 2) (Fin 2) R) =
      (((lowerTransvection (A 1 0 * ((u⁻¹ : Rˣ) : R)) * D *
        upperTransvection (((u⁻¹ : Rˣ) : R) * A 0 1) :
        Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R))
    simp only [Matrix.SpecialLinearGroup.coe_mul, upperTransvection_coe, lowerTransvection_coe]
    have hDcoe : (D : Matrix (Fin 2) (Fin 2) R) = !![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)] := rfl
    rw [hDcoe]
    have h11 : A 1 1 = A 1 0 * ((u⁻¹ : Rˣ) : R) * A 0 1 + ((u⁻¹ : Rˣ) : R) := by
      linear_combination ((u⁻¹ : Rˣ) : R) * hdet + ((u⁻¹ : Rˣ) : R) * A 1 1 * hu - A 1 1 * hu1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hu.symm, h11, mul_assoc]
  rw [hfact]
  exact mul_mem (mul_mem (hL _) hD) (hU _)

/-- The modular group `SL(2, ℤ)` is generated by the two elementary transvections
`T = !![1, 1; 0, 1]` and `L = !![1, 0; 1, 1]`. -/
theorem sl2Z_transvection_closure_eq_top :
    Subgroup.closure
      ({upperTransvection (1 : ℤ), lowerTransvection (1 : ℤ)} : Set SL(2, ℤ)) = ⊤ := by
  set G := Subgroup.closure
    ({upperTransvection (1 : ℤ), lowerTransvection (1 : ℤ)} : Set SL(2, ℤ))
  have hT : ModularGroup.T ∈ G := by
    rw [← upperTransvection_one_eq_T]
    exact Subgroup.subset_closure (by simp)
  have hL : lowerTransvection (1 : ℤ) ∈ G :=
    Subgroup.subset_closure (by simp)
  have hTinv : ModularGroup.T⁻¹ = upperTransvection (-1 : ℤ) := by
    rw [← upperTransvection_one_eq_T, upperTransvection_inv]
  have hS_eq :
      ModularGroup.S =
        ModularGroup.T⁻¹ * lowerTransvection (1 : ℤ) * ModularGroup.T⁻¹ := by
    rw [hTinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.S, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hS : ModularGroup.S ∈ G := by
    rw [hS_eq]
    exact mul_mem (mul_mem (inv_mem hT) hL) (inv_mem hT)
  have hle : Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) ≤ G := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hS
    · exact hT
  rw [SpecialLinearGroup.SL2Z_generators] at hle
  exact top_unique hle

/-- Surjectivity of the mod-`N` reduction homomorphism `SL(2, ℤ) →* SL(2, ZMod N)` for every
`N : ℕ`. -/
theorem sl2ZModHom_surjective (N : ℕ) :
    Function.Surjective (sl2ZModHom N) := by
  intro A
  obtain ⟨γ, _, hγ⟩ :=
    CongruenceSubgroup.exists_mem_Gamma_map_intCast_zmod_eq (Nat.coprime_one_right N) A
  exact ⟨γ, hγ⟩

/-- The range of `sl2ZModHom N` is all of `SL(2, ZMod N)`. -/
theorem sl2ZModHom_range_eq_top (N : ℕ) :
    (sl2ZModHom N).range = ⊤ :=
  MonoidHom.range_eq_top.mpr (sl2ZModHom_surjective N)

/-- For every `N : ℕ`, the finite group `SL(2, ZMod N)` is generated by the two elementary
transvections `!![1, 1; 0, 1]` and `!![1, 0; 1, 1]`. -/
theorem sl2ZMod_transvection_closure_eq_top (N : ℕ) :
    Subgroup.closure
      ({upperTransvection (1 : ZMod N), lowerTransvection (1 : ZMod N)} :
        Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod N))) = ⊤ := by
  have hmap :
      (Subgroup.closure
        ({upperTransvection (1 : ℤ), lowerTransvection (1 : ℤ)} : Set SL(2, ℤ))).map
        (sl2ZModHom N) = ⊤ := by
    rw [sl2Z_transvection_closure_eq_top, ← MonoidHom.range_eq_map, sl2ZModHom_range_eq_top]
  rw [MonoidHom.map_closure, Set.image_pair, sl2ZModHom_upperTransvection,
    sl2ZModHom_lowerTransvection] at hmap
  simpa using hmap

/-! ### Section 2: Exact Index Formulas for `Γ₀(N)`, `Γ₁(N)`, and `Γ(N)` -/

/-- The index `[SL(2, ℤ) : Γ₀(N)]` equals Dedekind's `ψ(N)` (`ArithmeticFunction.dedekindPsi N`). -/
theorem gamma0_index_eq_dedekindPsi (N : ℕ) :
    (CongruenceSubgroup.Gamma0 N).index = ArithmeticFunction.dedekindPsi N := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [CongruenceSubgroup.Gamma0_zero_index, ArithmeticFunction.map_zero]
  · rw [CongruenceSubgroup.Gamma0_index_eq_prod_factorization hN,
      ArithmeticFunction.isMultiplicative_dedekindPsi.multiplicative_factorization
        ArithmeticFunction.dedekindPsi hN]
    refine Finsupp.prod_congr fun p hp ↦ ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hk : 1 ≤ N.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    rw [ArithmeticFunction.dedekindPsi_apply_prime_pow hpp hk]
    have hpow : p ^ N.factorization p = p ^ (N.factorization p - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow]
    ring

/-- Cleared-denominator Euler product for `[SL(2, ℤ) : Γ₀(N)]`. -/
theorem gamma0_index_mul_prod_primeFactors (N : ℕ) :
    (CongruenceSubgroup.Gamma0 N).index * ∏ p ∈ N.primeFactors, p =
      N * ∏ p ∈ N.primeFactors, (p + 1) :=
  CongruenceSubgroup.Gamma0_index_mul_prod_primeFactors

/-- Rational Euler product for `[SL(2, ℤ) : Γ₀(N)] = N ∏_{p ∣ N} (1 + 1/p)`. -/
theorem gamma0_index_rat (N : ℕ) :
    ((CongruenceSubgroup.Gamma0 N).index : ℚ) =
      (N : ℚ) * ∏ p ∈ N.primeFactors, (1 + (p : ℚ)⁻¹) := by
  have hprod_ne : (∏ p ∈ N.primeFactors, (p : ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hterm :
      ∏ p ∈ N.primeFactors, (1 + (p : ℚ)⁻¹) =
        (∏ p ∈ N.primeFactors, ((p + 1 : ℕ) : ℚ)) / (∏ p ∈ N.primeFactors, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp0 : (p : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    push_cast
    field_simp [hp0]
  rw [hterm, mul_div_assoc', eq_div_iff hprod_ne]
  have hnat := gamma0_index_mul_prod_primeFactors N
  have hq :
      (((CongruenceSubgroup.Gamma0 N).index * ∏ p ∈ N.primeFactors, p : ℕ) : ℚ) =
        ((N * ∏ p ∈ N.primeFactors, (p + 1) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_prod] using hq

/-- Combined Dedekind `ψ`-function index formula for `Γ₀(N)` in `ℕ` and `ℚ`. -/
theorem congruenceGamma0_index_dedekindPsi (N : ℕ) :
    (CongruenceSubgroup.Gamma0 N).index = ArithmeticFunction.dedekindPsi N ∧
      (CongruenceSubgroup.Gamma0 N).index * ∏ p ∈ N.primeFactors, p =
        N * ∏ p ∈ N.primeFactors, (p + 1) ∧
      ((CongruenceSubgroup.Gamma0 N).index : ℚ) =
        (N : ℚ) * ∏ p ∈ N.primeFactors, (1 + (p : ℚ)⁻¹) :=
  ⟨gamma0_index_eq_dedekindPsi N,
    gamma0_index_mul_prod_primeFactors N,
    gamma0_index_rat N⟩

private def gamma1UpperRightHom (N : ℕ) :
    ↥(CongruenceSubgroup.Gamma1 N) →* Multiplicative (ZMod N) where
  toFun γ := Multiplicative.ofAdd ((γ.1 0 1 : ℤ) : ZMod N)
  map_one' := by simp
  map_mul' γ δ := by
    obtain ⟨hγ00, -, -⟩ := (CongruenceSubgroup.Gamma1_mem N γ.1).mp γ.2
    obtain ⟨-, hδ11, -⟩ := (CongruenceSubgroup.Gamma1_mem N δ.1).mp δ.2
    rw [← ofAdd_add]
    congr 1
    simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hγ00, hδ11, one_mul, mul_one]
    exact add_comm _ _

private theorem gamma1UpperRightHom_surjective (N : ℕ) :
    Function.Surjective (gamma1UpperRightHom N) := by
  intro x
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  refine ⟨⟨ModularGroup.T ^ b, CongruenceSubgroup.T_zpow_mem_Gamma1 N b⟩, ?_⟩
  simp [gamma1UpperRightHom, ModularGroup.coe_T_zpow, hb]

private theorem ker_gamma1UpperRightHom (N : ℕ) :
    (gamma1UpperRightHom N).ker =
      (CongruenceSubgroup.Gamma N).subgroupOf (CongruenceSubgroup.Gamma1 N) := by
  ext ⟨γ, hγ⟩
  obtain ⟨h00, h11, h10⟩ := (CongruenceSubgroup.Gamma1_mem N γ).mp hγ
  simp [MonoidHom.mem_ker, gamma1UpperRightHom, Subgroup.mem_subgroupOf,
    CongruenceSubgroup.Gamma_mem, h00, h11, h10]

/-- The relative index `[Γ₀(N) : Γ₁(N)]` equals `φ(N)` for every `N ≥ 1`. -/
theorem gamma1_relIndex_gamma0 {N : ℕ} (hN : 1 ≤ N) :
    (CongruenceSubgroup.Gamma1 N).relIndex (CongruenceSubgroup.Gamma0 N) = Nat.totient N := by
  have : NeZero N := ⟨by omega⟩
  have hker :
      (CongruenceSubgroup.Gamma1 N).subgroupOf (CongruenceSubgroup.Gamma0 N) =
        (CongruenceSubgroup.Gamma0Map N).toHomUnits.ker := by
    ext g
    exact CongruenceSubgroup.mem_Gamma1_iff_toHomUnits_eq_one g
  rw [Subgroup.relIndex, hker, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ CongruenceSubgroup.Gamma0Map_toHomUnits_surjective,
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

/-- The relative index `[Γ₁(N) : Γ(N)]` equals `N`. -/
theorem gamma_relIndex_gamma1 (N : ℕ) :
    (CongruenceSubgroup.Gamma N).relIndex (CongruenceSubgroup.Gamma1 N) = N := by
  rw [Subgroup.relIndex, ← ker_gamma1UpperRightHom N, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ (gamma1UpperRightHom_surjective N),
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Combined relative index identities `[Γ₀(N) : Γ₁(N)] = φ(N)` and `[Γ₁(N) : Γ(N)] = N`
for `N ≥ 1`. -/
theorem congruenceTower_relativeIndices {N : ℕ} (hN : 1 ≤ N) :
    (CongruenceSubgroup.Gamma1 N).relIndex (CongruenceSubgroup.Gamma0 N) = Nat.totient N ∧
      (CongruenceSubgroup.Gamma N).relIndex (CongruenceSubgroup.Gamma1 N) = N :=
  ⟨gamma1_relIndex_gamma0 hN, gamma_relIndex_gamma1 N⟩

/-- Cleared-denominator Euler product for `[SL(2, ℤ) : Γ₁(N)]`. -/
theorem gamma1_index_mul_prod_primeFactors_sq (N : ℕ) :
    (CongruenceSubgroup.Gamma1 N).index * ∏ p ∈ N.primeFactors, p ^ 2 =
      N ^ 2 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [CongruenceSubgroup.Gamma1_index, CongruenceSubgroup.Gamma0_zero_index]
  · have : NeZero N := ⟨hN⟩
    rw [CongruenceSubgroup.Gamma1_index, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    have hsq : ∏ p ∈ N.primeFactors, p ^ 2 =
        (∏ p ∈ N.primeFactors, p) * ∏ p ∈ N.primeFactors, p := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ sq p
    have hprod_sub :
        (∏ p ∈ N.primeFactors, (p - 1)) * ∏ p ∈ N.primeFactors, (p + 1) =
          ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [mul_comm, ← Nat.sq_sub_sq, one_pow]
    calc
      N.totient * (CongruenceSubgroup.Gamma0 N).index * ∏ p ∈ N.primeFactors, p ^ 2
          = (N.totient * ∏ p ∈ N.primeFactors, p) *
              ((CongruenceSubgroup.Gamma0 N).index * ∏ p ∈ N.primeFactors, p) := by
            rw [hsq]; ring
      _ = (N * ∏ p ∈ N.primeFactors, (p - 1)) * (N * ∏ p ∈ N.primeFactors, (p + 1)) := by
            rw [Nat.totient_mul_prod_primeFactors, gamma0_index_mul_prod_primeFactors]
      _ = N ^ 2 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by
            rw [← hprod_sub]; ring

/-- Cleared-denominator Euler product for `[SL(2, ℤ) : Γ(N)]`. -/
theorem gamma_index_mul_prod_primeFactors_sq (N : ℕ) :
    (CongruenceSubgroup.Gamma N).index * ∏ p ∈ N.primeFactors, p ^ 2 =
      N ^ 3 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by
  rw [← Subgroup.relIndex_mul_index (CongruenceSubgroup.Gamma_le_Gamma1 N),
    gamma_relIndex_gamma1, mul_assoc, gamma1_index_mul_prod_primeFactors_sq]
  ring

private theorem prod_one_sub_inv_sq_eq_div (N : ℕ) :
    ∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹ ^ 2) =
      (∏ p ∈ N.primeFactors, ((p ^ 2 - 1 : ℕ) : ℚ)) /
        (∏ p ∈ N.primeFactors, ((p ^ 2 : ℕ) : ℚ)) := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  have h1le : 1 ≤ p ^ 2 := by
    have hp2 : 2 ≤ p := hprime.two_le
    nlinarith
  rw [Nat.cast_sub h1le]
  push_cast
  field_simp [hp0]

private theorem gamma_pow_index_rat {N k : ℕ} {idx : ℕ}
    (hmul : idx * ∏ p ∈ N.primeFactors, p ^ 2 = N ^ k * ∏ p ∈ N.primeFactors, (p ^ 2 - 1)) :
    (idx : ℚ) = (N : ℚ) ^ k * ∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹ ^ 2) := by
  have hprod_ne : (∏ p ∈ N.primeFactors, ((p ^ 2 : ℕ) : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      Nat.cast_ne_zero.mpr (pow_ne_zero 2 (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [prod_one_sub_inv_sq_eq_div, mul_div_assoc', eq_div_iff hprod_ne]
  have hq : ((idx * ∏ p ∈ N.primeFactors, p ^ 2 : ℕ) : ℚ) =
      ((N ^ k * ∏ p ∈ N.primeFactors, (p ^ 2 - 1) : ℕ) : ℚ) := by exact_mod_cast hmul
  simpa [Nat.cast_prod] using hq

/-- Rational Euler product for `[SL(2, ℤ) : Γ₁(N)] = N² ∏_{p ∣ N} (1 - p⁻²)`. -/
theorem gamma1_index_rat (N : ℕ) :
    ((CongruenceSubgroup.Gamma1 N).index : ℚ) =
      (N : ℚ) ^ 2 * ∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹ ^ 2) :=
  gamma_pow_index_rat (gamma1_index_mul_prod_primeFactors_sq N)

/-- Rational Euler product for `[SL(2, ℤ) : Γ(N)] = N³ ∏_{p ∣ N} (1 - p⁻²)`. -/
theorem gamma_index_rat (N : ℕ) :
    ((CongruenceSubgroup.Gamma N).index : ℚ) =
      (N : ℚ) ^ 3 * ∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹ ^ 2) :=
  gamma_pow_index_rat (gamma_index_mul_prod_primeFactors_sq N)

/-! ### Section 3: Cusp Widths and Cusp Counts for `Γ₀(N)` -/

/-- The cusp width `N / gcd(d², N)` of a cusp `a / d` (with `d ∣ N`) for `Γ₀(N)`. -/
def gamma0CuspWidth (N d : ℕ) : ℕ := N / Nat.gcd (d ^ 2) N

/-- Definitional formula for `gamma0CuspWidth`. -/
@[simp] theorem gamma0CuspWidth_def (N d : ℕ) :
    gamma0CuspWidth N d = N / Nat.gcd (d ^ 2) N := by rfl

/-- The cusp `0` (corresponding to `d = 1`) has width `N` for `Γ₀(N)`. -/
theorem gamma0CuspWidth_one (N : ℕ) : gamma0CuspWidth N 1 = N := by simp [gamma0CuspWidth_def]

/-- The cusp `∞` (corresponding to `d = N`) has width `1` for `Γ₀(N)` when `N ≠ 0`. -/
theorem gamma0CuspWidth_self {N : ℕ} (hN : N ≠ 0) : gamma0CuspWidth N N = 1 := by
  rw [gamma0CuspWidth_def, Nat.gcd_eq_right ⟨N, by ring⟩, Nat.div_self (Nat.pos_of_ne_zero hN)]

/-- Every cusp width `gamma0CuspWidth N d` divides `N`. -/
theorem gamma0CuspWidth_dvd (N d : ℕ) : gamma0CuspWidth N d ∣ N :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right (d ^ 2) N)

private theorem gcd_mul_mul_of_coprime {x y a b : ℕ}
    (hab : a.Coprime b) (hxb : x.Coprime b) (hya : y.Coprime a) :
    Nat.gcd (x * y) (a * b) = Nat.gcd x a * Nat.gcd y b := by
  rw [Nat.Coprime.gcd_mul (x * y) hab, hya.gcd_mul_right_cancel x, hxb.gcd_mul_left_cancel y]

/-- Cusp widths for `Γ₀(N)` are multiplicative on coprime levels and divisors. -/
theorem gamma0CuspWidth_mul_of_coprime {a b d₁ d₂ : ℕ}
    (hab : a.Coprime b) (hd₁ : d₁ ∣ a) (hd₂ : d₂ ∣ b) :
    gamma0CuspWidth (a * b) (d₁ * d₂) = gamma0CuspWidth a d₁ * gamma0CuspWidth b d₂ := by
  rw [gamma0CuspWidth_def, gamma0CuspWidth_def, gamma0CuspWidth_def, mul_pow]
  rw [gcd_mul_mul_of_coprime hab ((Nat.Coprime.coprime_dvd_left hd₁ hab).pow_left 2)
    ((Nat.Coprime.coprime_dvd_left hd₂ hab.symm).pow_left 2)]
  exact Nat.mul_div_mul_comm (Nat.gcd_dvd_right (d₁ ^ 2) a) (Nat.gcd_dvd_right (d₂ ^ 2) b)

/-- Number of cusp orbits `ν_∞(Γ₀(N))` of `Γ₀(N)`. -/
noncomputable def gamma0CuspCount (N : ℕ) : ℕ :=
  Nat.card ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit

/-- Definitional formula for `gamma0CuspCount`. -/
@[simp] theorem gamma0CuspCount_def (N : ℕ) :
    gamma0CuspCount N =
      Nat.card ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit := by rfl

/-- Exact cusp count formula for `Γ₀(N)`: `ν_∞(Γ₀(N)) = ∑_{d ∣ N} φ(gcd(d, N / d))`. -/
theorem cuspCount_gamma0_eq_sum_totient {N : ℕ} [NeZero N] :
    gamma0CuspCount N = ∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) :=
  TauCeti.card_cuspOrbit_Gamma0 N

/-- At a prime level `p`, `Γ₀(p)` has exactly `2` cusps (`0` and `∞`). -/
theorem cuspCount_gamma0_prime {p : ℕ} (hp : p.Prime) : gamma0CuspCount p = 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [cuspCount_gamma0_eq_sum_totient, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  simp [Nat.div_self hp.pos]

private theorem gcd_div_mul_of_coprime {a b d₁ d₂ : ℕ}
    (hab : a.Coprime b) (hd₁ : d₁ ∣ a) (hd₂ : d₂ ∣ b) :
    Nat.gcd (d₁ * d₂) ((a * b) / (d₁ * d₂)) =
      Nat.gcd d₁ (a / d₁) * Nat.gcd d₂ (b / d₂) := by
  rw [Nat.mul_div_mul_comm hd₁ hd₂]
  exact gcd_mul_mul_of_coprime
    ((hab.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁)).coprime_dvd_right (Nat.div_dvd_of_dvd hd₂))
    ((hab.coprime_dvd_left hd₁).coprime_dvd_right (Nat.div_dvd_of_dvd hd₂))
    ((hab.symm.coprime_dvd_left hd₂).coprime_dvd_right (Nat.div_dvd_of_dvd hd₁))

private theorem totient_gcd_div_mul_of_coprime {a b d₁ d₂ : ℕ}
    (hab : a.Coprime b) (hd₁ : d₁ ∣ a) (hd₂ : d₂ ∣ b) :
    Nat.totient (Nat.gcd (d₁ * d₂) ((a * b) / (d₁ * d₂))) =
      Nat.totient (Nat.gcd d₁ (a / d₁)) * Nat.totient (Nat.gcd d₂ (b / d₂)) := by
  rw [gcd_div_mul_of_coprime hab hd₁ hd₂]
  exact Nat.totient_mul ((hab.coprime_dvd_left (dvd_trans (Nat.gcd_dvd_left d₁ _) hd₁)
    ).coprime_dvd_right (dvd_trans (Nat.gcd_dvd_left d₂ _) hd₂))

private theorem sum_divisors_mul_of_coprime (f : ℕ → ℕ → ℕ)
    (hmul : ∀ {a b d₁ d₂ : ℕ}, a.Coprime b → d₁ ∣ a → d₂ ∣ b →
      f (a * b) (d₁ * d₂) = f a d₁ * f b d₂)
    {a b : ℕ} (hab : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, f (a * b) d =
      (∑ d₁ ∈ a.divisors, f a d₁) * (∑ d₂ ∈ b.divisors, f b d₂) := by
  rw [Nat.Coprime.divisors_mul hab, Finset.sum_map, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← Finset.sum_attach (a.divisors ×ˢ b.divisors) (fun p ↦ f a p.1 * f b p.2)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp := Finset.mem_product.mp p.2
  exact hmul hab (Nat.dvd_of_mem_divisors hp.1) (Nat.dvd_of_mem_divisors hp.2)

/-- The cusp count `ν_∞(Γ₀(N))` is multiplicative on coprime levels. -/
theorem cuspCount_gamma0_mul_of_coprime {a b : ℕ} [NeZero a] [NeZero b] (hab : a.Coprime b) :
    gamma0CuspCount (a * b) = gamma0CuspCount a * gamma0CuspCount b := by
  have : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  rw [cuspCount_gamma0_eq_sum_totient, cuspCount_gamma0_eq_sum_totient,
    cuspCount_gamma0_eq_sum_totient]
  exact sum_divisors_mul_of_coprime (fun N d ↦ Nat.totient (Nat.gcd d (N / d)))
    (fun h h1 h2 ↦ totient_gcd_div_mul_of_coprime h h1 h2) hab

private theorem gcd_pow_pow (p a b : ℕ) : Nat.gcd (p ^ a) (p ^ b) = p ^ min a b := by
  rcases le_total a b with h | h
  · rw [Nat.gcd_eq_left (pow_dvd_pow p h), min_eq_left h]
  · rw [Nat.gcd_eq_right (pow_dvd_pow p h), min_eq_right h]

private theorem cuspWidthTerm_prime_pow_middle {p k j : ℕ} (hp : p.Prime)
    (hj1 : 1 ≤ j) (hjk : j < k) :
    Nat.totient (Nat.gcd (p ^ j) (p ^ k / p ^ j)) * gamma0CuspWidth (p ^ k) (p ^ j) =
      p ^ (k - j) - p ^ (k - j - 1) := by
  rw [Nat.pow_div hjk.le hp.pos, gamma0CuspWidth_def, ← pow_mul, gcd_pow_pow, gcd_pow_pow,
    Nat.pow_div (min_le_right _ _) hp.pos, Nat.totient_prime_pow hp (lt_min (by omega) (by omega))]
  have hexp : min j (k - j) - 1 + (k - min (j * 2) k) = k - j - 1 := by omega
  calc
    p ^ (min j (k - j) - 1) * (p - 1) * p ^ (k - min (j * 2) k) =
        (p ^ (min j (k - j) - 1) * p ^ (k - min (j * 2) k)) * (p - 1) := by ring
    _ = p ^ (k - j - 1) * (p - 1) := by rw [← pow_add, hexp]
    _ = p ^ (k - j - 1) * p - p ^ (k - j - 1) := by rw [Nat.mul_sub_one]
    _ = p ^ (k - j - 1 + 1) - p ^ (k - j - 1) := by rw [pow_succ]
    _ = p ^ (k - j) - p ^ (k - j - 1) := by rw [show k - j - 1 + 1 = k - j by omega]

private theorem sum_sub_pow_telescope (p m : ℕ) (hp : 1 ≤ p) :
    ∑ j ∈ Finset.Ico 1 m, (p ^ (m - j) - p ^ (m - j - 1)) + 1 = p ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      have hcongr :
          ∑ j ∈ Finset.Ico 1 (m + 1), (p ^ (m + 1 + 1 - j) - p ^ (m + 1 + 1 - j - 1)) =
            p * ∑ j ∈ Finset.Ico 1 (m + 1), (p ^ (m + 1 - j) - p ^ (m + 1 - j - 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j < m + 1 := (Finset.mem_Ico.mp hj).2
        rw [show m + 1 + 1 - j - 1 = (m + 1 - j - 1) + 1 by omega,
          show m + 1 + 1 - j = (m + 1 - j) + 1 by omega, pow_succ', pow_succ', ← Nat.mul_sub]
      rw [hcongr, show p ^ (m + 1 + 1 - (m + 1)) - p ^ (m + 1 + 1 - (m + 1) - 1) = p - 1 by simp]
      have hih : ∑ j ∈ Finset.Ico 1 (m + 1), (p ^ (m + 1 - j) - p ^ (m + 1 - j - 1)) + 1 =
          p ^ m := by simpa using ih
      have hle : 1 ≤ p ^ m := Nat.one_le_pow m p hp
      have hsum_eq :
          ∑ j ∈ Finset.Ico 1 (m + 1), (p ^ (m + 1 - j) - p ^ (m + 1 - j - 1)) = p ^ m - 1 := by
        omega
      rw [hsum_eq, Nat.mul_sub, mul_one, ← pow_succ']
      have hple : p ≤ p ^ (m + 1) := by
        simpa using Nat.pow_le_pow_right hp (Nat.succ_le_succ (Nat.zero_le m))
      simp only [Nat.add_sub_cancel]; omega

/-- At a prime power `p^k` (`k ≥ 1`), the cusp widths weighted by cusp multiplicities sum
to `ψ(p^k) = p^(k - 1) * (p + 1)`. -/
theorem sum_gamma0CuspWidth_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ∑ d ∈ (p ^ k).divisors,
        Nat.totient (Nat.gcd d (p ^ k / d)) * gamma0CuspWidth (p ^ k) d =
      ArithmeticFunction.dedekindPsi (p ^ k) := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map,
    ArithmeticFunction.dedekindPsi_apply_prime_pow hp hk]
  simp only [Function.Embedding.coeFn_mk]
  have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hk_mem : k ∈ (Finset.range (k + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hk_mem]
  have hterm0 :
      Nat.totient (Nat.gcd (p ^ 0) (p ^ k / p ^ 0)) * gamma0CuspWidth (p ^ k) (p ^ 0) = p ^ k := by
    simp
  have htermk :
      Nat.totient (Nat.gcd (p ^ k) (p ^ k / p ^ k)) * gamma0CuspWidth (p ^ k) (p ^ k) = 1 := by
    have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    rw [Nat.div_self (Nat.pos_of_ne_zero hpk0), gamma0CuspWidth_self hpk0]; simp
  have hset : ((Finset.range (k + 1)).erase 0).erase k = Finset.Ico 1 k := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hterm0, htermk, hset]
  have hmid :
      ∑ j ∈ Finset.Ico 1 k,
          Nat.totient (Nat.gcd (p ^ j) (p ^ k / p ^ j)) * gamma0CuspWidth (p ^ k) (p ^ j) =
        ∑ j ∈ Finset.Ico 1 k, (p ^ (k - j) - p ^ (k - j - 1)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact cuspWidthTerm_prime_pow_middle hp (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  rw [hmid]
  have htel := sum_sub_pow_telescope p k hp.one_le
  have hpk : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
  omega

/-- **Sum-of-cusp-widths identity** for `Γ₀(N)`: for every `N ≠ 0`, each divisor `d ∣ N`
contributes `φ(gcd(d, N/d))` inequivalent cusps of width `N / gcd(d², N)`, and the sum of all
cusp widths equals the index `[SL(2, ℤ) : Γ₀(N)] = ψ(N)`. -/
theorem sum_gamma0CuspWidth_eq_dedekindPsi {N : ℕ} (hN : N ≠ 0) :
    ∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) * gamma0CuspWidth N d =
      ArithmeticFunction.dedekindPsi N := by
  let g : ℕ → ℕ := fun n ↦
    ∑ d ∈ n.divisors, Nat.totient (Nat.gcd d (n / d)) * gamma0CuspWidth n d
  change g N = ArithmeticFunction.dedekindPsi N
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hN
  | one => simp [g, ArithmeticFunction.isMultiplicative_dedekindPsi.map_one]
  | prime_pow p k hp hk => exact sum_gamma0CuspWidth_prime_pow hp hk
  | coprime a b ha hb hab iha ihb =>
    have hmul : g (a * b) = g a * g b := by
      apply sum_divisors_mul_of_coprime
        (fun n d ↦ Nat.totient (Nat.gcd d (n / d)) * gamma0CuspWidth n d)
      · intro x y d₁ d₂ hxy hd₁ hd₂
        rw [totient_gcd_div_mul_of_coprime hxy hd₁ hd₂,
          gamma0CuspWidth_mul_of_coprime hxy hd₁ hd₂]
        ring
      · exact hab
    rw [hmul, iha (by omega), ihb (by omega),
      ArithmeticFunction.isMultiplicative_dedekindPsi.map_mul_of_coprime hab]

/-! ### Section 4: Multiplicative and Legendre-Symbol Formulas for `ν₂(Γ₀(N))` and `ν₃(Γ₀(N))` -/

/-- Number of order-2 elliptic orbits `ν₂(Γ₀(N))` of `Γ₀(N)` on `ℍ`. -/
noncomputable def gamma0OrderTwoCount (N : ℕ) : ℕ :=
  Nat.card {q : MulAction.orbitRel.Quotient
    ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) UpperHalfPlane //
      TauCeti.cardStabilizerOnOrbit q = 2}

/-- Definitional formula for `gamma0OrderTwoCount`. -/
@[simp] theorem gamma0OrderTwoCount_def (N : ℕ) :
    gamma0OrderTwoCount N =
      Nat.card {q : MulAction.orbitRel.Quotient
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) UpperHalfPlane //
          TauCeti.cardStabilizerOnOrbit q = 2} := by rfl

/-- Number of order-3 elliptic orbits `ν₃(Γ₀(N))` of `Γ₀(N)` on `ℍ`. -/
noncomputable def gamma0OrderThreeCount (N : ℕ) : ℕ :=
  Nat.card {q : MulAction.orbitRel.Quotient
    ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) UpperHalfPlane //
      TauCeti.cardStabilizerOnOrbit q = 3}

/-- Definitional formula for `gamma0OrderThreeCount`. -/
@[simp] theorem gamma0OrderThreeCount_def (N : ℕ) :
    gamma0OrderThreeCount N =
      Nat.card {q : MulAction.orbitRel.Quotient
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R) UpperHalfPlane //
          TauCeti.cardStabilizerOnOrbit q = 3} := by rfl

private theorem natCard_quad_zmod_mul_of_coprime (c₁ c₀ : ℤ) {a b : ℕ} (hab : a.Coprime b) :
    Nat.card {x : ZMod (a * b) // x ^ 2 + (c₁ : ZMod (a * b)) * x + c₀ = 0} =
      Nat.card {x : ZMod a // x ^ 2 + (c₁ : ZMod a) * x + c₀ = 0} *
        Nat.card {x : ZMod b // x ^ 2 + (c₁ : ZMod b) * x + c₀ = 0} := by
  rw [← Nat.card_prod]
  let e := ZMod.chineseRemainder hab
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦
        (⟨(e x).1, by
            have := congrArg (fun p : ZMod a × ZMod b ↦ p.1) (congrArg e hx)
            simpa using this⟩,
         ⟨(e x).2, by
            have := congrArg (fun p : ZMod a × ZMod b ↦ p.2) (congrArg e hx)
            simpa using this⟩)
      invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦
        ⟨e.symm (x, y), e.injective (by simp [Prod.ext_iff, hx, hy])⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; simp
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> simp }

/-- If `4 ∣ N`, then `Γ₀(N)` has no elliptic points of order `2`. -/
theorem orderTwoEllipticCount_gamma0_eq_zero_of_four_dvd {N : ℕ} (h4 : 4 ∣ N) :
    gamma0OrderTwoCount N = 0 := by
  rw [gamma0OrderTwoCount_def, TauCeti.card_orderTwoElliptic_Gamma0]
  have : IsEmpty {x : ZMod N // x ^ 2 + 1 = 0} := ⟨fun ⟨x, hx⟩ ↦ by
    have hy : (ZMod.castHom h4 (ZMod 4) x) ^ 2 + 1 = 0 := by
      have hmap := congrArg (ZMod.castHom h4 (ZMod 4)) hx
      rwa [map_add, map_pow, map_one, map_zero] at hmap
    exact (by decide : ∀ z : ZMod 4, z ^ 2 + 1 ≠ 0) (ZMod.castHom h4 (ZMod 4) x) hy⟩
  simp

/-- Coprime multiplicativity of the order-2 elliptic point count `ν₂(Γ₀(N))`, proved via the
Chinese Remainder Theorem `ZMod.chineseRemainder`. -/
theorem orderTwoEllipticCount_gamma0_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    gamma0OrderTwoCount (a * b) = gamma0OrderTwoCount a * gamma0OrderTwoCount b := by
  simpa [gamma0OrderTwoCount_def, TauCeti.card_orderTwoElliptic_Gamma0] using
    natCard_quad_zmod_mul_of_coprime 0 1 hab

/-- At level `N = 2`, `Γ₀(2)` has a unique elliptic point of order `2`. -/
theorem orderTwoEllipticCount_gamma0_two : gamma0OrderTwoCount 2 = 1 := by
  rw [gamma0OrderTwoCount_def, TauCeti.card_orderTwoElliptic_Gamma0, Nat.card_eq_fintype_card]
  decide

/-- For an odd prime `p` and `k ≥ 1`, the order-2 elliptic point count at level `p^k` is
`(1 + (-1 / p)).toNat`. -/
theorem orderTwoEllipticCount_gamma0_prime_pow {p k : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hk : 1 ≤ k) :
    gamma0OrderTwoCount (p ^ k) = (1 + legendreSym p (-1)).toNat := by
  rw [gamma0OrderTwoCount_def, TauCeti.card_orderTwoElliptic_Gamma0]
  have hz : (Nat.card {x : ZMod (p ^ k) // x ^ 2 + 1 = 0} : ℤ) = 1 + ZMod.χ₄ p :=
    TauCeti.ZMod.natCard_sq_add_one_eq_zero_prime_pow hp (by omega)
  rw [← legendreSym.at_neg_one hp] at hz
  simpa using congrArg Int.toNat hz

/-- Full Euler-product formula for `ν₂(Γ₀(N))` using the quadratic character `χ₄`. -/
theorem orderTwoEllipticCount_gamma0_eq_prod_chi4 {N : ℕ} (hN : N ≠ 0) :
    gamma0OrderTwoCount N =
      if 4 ∣ N then 0 else ∏ p ∈ N.primeFactors, (1 + ZMod.χ₄ p).toNat := by
  have : NeZero N := ⟨hN⟩
  rw [gamma0OrderTwoCount_def]
  have hz := TauCeti.card_orderTwoElliptic_Gamma0_eq_prod N
  split_ifs with h4
  · simp only [h4, ↓reduceIte] at hz; exact Int.ofNat.inj hz
  · simp only [h4, ↓reduceIte] at hz
    have hnonneg : ∀ p ∈ N.primeFactors, 0 ≤ 1 + ZMod.χ₄ p := fun p _ ↦ by
      have hval := ZMod.χ₄_nat_eq_if_mod_four p; split_ifs at hval <;> omega
    have hcast : ((∏ p ∈ N.primeFactors, (1 + ZMod.χ₄ p).toNat : ℕ) : ℤ) =
        ∏ p ∈ N.primeFactors, (1 + ZMod.χ₄ p) := by
      rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun p hp ↦ Int.toNat_of_nonneg (hnonneg p hp)
    rw [← hcast] at hz; exact Int.ofNat.inj hz

/-- Full Euler-product formula for `ν₂(Γ₀(N))` expressed directly with the Legendre symbol
`(-1 / p)` for odd prime factors `p ∣ N`. -/
theorem orderTwoEllipticCount_gamma0_prod_formula {N : ℕ} (hN : N ≠ 0) :
    gamma0OrderTwoCount N =
      if 4 ∣ N then 0
      else ∏ p ∈ N.primeFactors.attach,
        if p.1 = 2 then 1
        else (1 + @legendreSym p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩ (-1)).toNat := by
  rw [orderTwoEllipticCount_gamma0_eq_prod_chi4 hN]
  split_ifs with h4
  · rfl
  · rw [← Finset.prod_attach N.primeFactors (fun p ↦ (1 + ZMod.χ₄ p).toNat)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    by_cases hp2 : p.1 = 2
    · simp only [hp2, ↓reduceIte]; decide
    · simp only [hp2, ↓reduceIte, legendreSym.at_neg_one hp2]

/-- If `9 ∣ N`, then `Γ₀(N)` has no elliptic points of order `3`. -/
theorem orderThreeEllipticCount_gamma0_eq_zero_of_nine_dvd {N : ℕ} (h9 : 9 ∣ N) :
    gamma0OrderThreeCount N = 0 := by
  rw [gamma0OrderThreeCount_def, TauCeti.card_orderThreeElliptic_Gamma0]
  have : IsEmpty {x : ZMod N // x ^ 2 - x + 1 = 0} := ⟨fun ⟨x, hx⟩ ↦ by
    have hy : (ZMod.castHom h9 (ZMod 9) x) ^ 2 - ZMod.castHom h9 (ZMod 9) x + 1 = 0 := by
      have hmap := congrArg (ZMod.castHom h9 (ZMod 9)) hx
      rwa [map_add, map_sub, map_pow, map_one, map_zero] at hmap
    exact (by decide : ∀ z : ZMod 9, z ^ 2 - z + 1 ≠ 0) (ZMod.castHom h9 (ZMod 9) x) hy⟩
  simp

/-- Coprime multiplicativity of the order-3 elliptic point count `ν₃(Γ₀(N))`, proved via the
Chinese Remainder Theorem `ZMod.chineseRemainder`. -/
theorem orderThreeEllipticCount_gamma0_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    gamma0OrderThreeCount (a * b) = gamma0OrderThreeCount a * gamma0OrderThreeCount b := by
  simpa [gamma0OrderThreeCount_def, TauCeti.card_orderThreeElliptic_Gamma0, sub_eq_add_neg] using
    natCard_quad_zmod_mul_of_coprime (-1) 1 hab

/-- At level `N = 3`, `Γ₀(3)` has a unique elliptic point of order `3`. -/
theorem orderThreeEllipticCount_gamma0_three : gamma0OrderThreeCount 3 = 1 := by
  rw [gamma0OrderThreeCount_def, TauCeti.card_orderThreeElliptic_Gamma0, Nat.card_eq_fintype_card]
  decide

/-- At any nontrivial power of `2`, `Γ₀(2^k)` has no elliptic points of order `3`, since
`x² - x + 1 = 1 ≠ 0` in `ZMod 2`. -/
theorem orderThreeEllipticCount_gamma0_two_pow {k : ℕ} (hk : 1 ≤ k) :
    gamma0OrderThreeCount (2 ^ k) = 0 := by
  rw [gamma0OrderThreeCount_def, TauCeti.card_orderThreeElliptic_Gamma0]
  have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have : IsEmpty {x : ZMod (2 ^ k) // x ^ 2 - x + 1 = 0} := ⟨fun ⟨x, hx⟩ ↦ by
    have hy : (ZMod.castHom h2 (ZMod 2) x) ^ 2 - ZMod.castHom h2 (ZMod 2) x + 1 = 0 := by
      have hmap := congrArg (ZMod.castHom h2 (ZMod 2)) hx
      rwa [map_add, map_sub, map_pow, map_one, map_zero] at hmap
    exact (by decide : ∀ z : ZMod 2, z ^ 2 - z + 1 ≠ 0) (ZMod.castHom h2 (ZMod 2) x) hy⟩
  simp

private theorem legendreSym_neg_three_eq_three {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-3) = legendreSym 3 p := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [legendreSym.at_neg hp2 3]
  have hqr := legendreSym.quadratic_reciprocity' hp2 (by decide : (3 : ℕ) ≠ 2)
  rw [show 3 / 2 = 1 by decide, mul_one] at hqr
  have hp_odd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp2
  rw [hqr, ZMod.χ₄_eq_neg_one_pow hp_odd]; rfl

/-- Unified prime-power formula for `ν₃(Γ₀(p^k))`: for any prime `p ≠ 3` (including `p = 2`)
and `k ≥ 1`, `ν₃(Γ₀(p^k)) = (1 + (p / 3)).toNat`. -/
theorem orderThreeEllipticCount_gamma0_prime_pow_eq_legendreSym_three {p k : ℕ} [Fact p.Prime]
    (hp3 : p ≠ 3) (hk : 1 ≤ k) :
    gamma0OrderThreeCount (p ^ k) = (1 + legendreSym 3 p).toNat := by
  rw [gamma0OrderThreeCount_def, TauCeti.card_orderThreeElliptic_Gamma0]
  have hz : (Nat.card {x : ZMod (p ^ k) // x ^ 2 - x + 1 = 0} : ℤ) = 1 + legendreSym 3 p :=
    TauCeti.ZMod.natCard_sq_sub_self_add_one_eq_zero_prime_pow hp3 (by omega)
  simpa using congrArg Int.toNat hz

/-- For any prime `p > 3` (`p ≠ 2, p ≠ 3`) and `k ≥ 1`, the order-3 elliptic point count at
level `p^k` is `(1 + (-3 / p)).toNat`. -/
theorem orderThreeEllipticCount_gamma0_prime_pow {p k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hk : 1 ≤ k) :
    gamma0OrderThreeCount (p ^ k) = (1 + legendreSym p (-3)).toNat := by
  rw [orderThreeEllipticCount_gamma0_prime_pow_eq_legendreSym_three hp3 hk,
    legendreSym_neg_three_eq_three hp2]

/-- Full Euler-product formula for `ν₃(Γ₀(N))` expressed via `legendreSym 3 p`. -/
theorem orderThreeEllipticCount_gamma0_eq_prod_legendreSym_three {N : ℕ} (hN : N ≠ 0) :
    gamma0OrderThreeCount N =
      if 9 ∣ N then 0 else ∏ p ∈ N.primeFactors, (1 + legendreSym 3 p).toNat := by
  have : NeZero N := ⟨hN⟩
  rw [gamma0OrderThreeCount_def]
  have hz := TauCeti.card_orderThreeElliptic_Gamma0_eq_prod N
  split_ifs with h9
  · simp only [h9, ↓reduceIte] at hz; exact Int.ofNat.inj hz
  · simp only [h9, ↓reduceIte] at hz
    have hnonneg : ∀ p ∈ N.primeFactors, 0 ≤ 1 + legendreSym 3 p := fun p _ ↦ by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      by_cases h0 : ((p : ℤ) : ZMod 3) = 0
      · rw [(legendreSym.eq_zero_iff 3 (p : ℤ)).mpr h0]; omega
      · rcases legendreSym.eq_one_or_neg_one 3 h0 with h1 | h1 <;> omega
    have hcast : ((∏ p ∈ N.primeFactors, (1 + legendreSym 3 p).toNat : ℕ) : ℤ) =
        ∏ p ∈ N.primeFactors, (1 + legendreSym 3 p) := by
      rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun p hp ↦ Int.toNat_of_nonneg (hnonneg p hp)
    rw [← hcast] at hz; exact Int.ofNat.inj hz

/-- Full Euler-product formula for `ν₃(Γ₀(N))` expressed directly with `(-3 / p)` on prime
factors `p > 3` (with `0` at `p = 2` and `1` at `p = 3`). -/
theorem orderThreeEllipticCount_gamma0_prod_formula {N : ℕ} (hN : N ≠ 0) :
    gamma0OrderThreeCount N =
      if 9 ∣ N then 0
      else ∏ p ∈ N.primeFactors.attach,
        if p.1 = 2 then 0
        else if p.1 = 3 then 1
        else (1 + @legendreSym p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩ (-3)).toNat := by
  rw [orderThreeEllipticCount_gamma0_eq_prod_legendreSym_three hN]
  split_ifs with h9
  · rfl
  · rw [← Finset.prod_attach N.primeFactors (fun p ↦ (1 + legendreSym 3 p).toNat)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    by_cases hp2 : p.1 = 2
    · simp only [hp2, ↓reduceIte]; decide
    · by_cases hp3 : p.1 = 3
      · simp only [hp3, ↓reduceIte]; decide
      · simp only [hp2, hp3, ↓reduceIte, legendreSym_neg_three_eq_three hp2]

/-! ### Section 5: Riemann–Hurwitz Genus Formula for `X₀(N)` and Low-Level Evaluations -/

/-- Topological genus `g(X₀(N))` of the compactified modular curve `X₀(N)`, via
`TauCeti.surfaceGenus`. -/
noncomputable def gamma0Genus (N : ℕ) : ℕ :=
  TauCeti.surfaceGenus ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).CompactifiedQuotient

/-- Definitional formula for `gamma0Genus`. -/
@[simp]
theorem gamma0Genus_def (N : ℕ) :
    gamma0Genus N =
      TauCeti.surfaceGenus
        ((CongruenceSubgroup.Gamma0 N).map _root_.sl2zToPSL2R).CompactifiedQuotient := by
  rfl

section FuchsianGenus
open AlgebraicTopology CategoryTheory Function Module MulAction Set Subgroup
  Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped ContDiff Manifold Pointwise TauCeti.ComplexManifold

private theorem ellipticOrbits_map_sl2zToPSL2R_eq_union (H : Subgroup SL(2, ℤ)) :
    (H.map sl2zToPSL2R).ellipticOrbits =
      {q | cardStabilizerOnOrbit q = 2} ∪ {q | cardStabilizerOnOrbit q = 3} := by
  ext q
  constructor
  · intro hq
    induction q using Quotient.inductionOn' with
    | h z =>
      rw [quotientMk_mem_ellipticOrbits_iff, mem_freeLocus, ← Subgroup.card_eq_one] at hq
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, cardStabilizerOnOrbit_mk]
      rcases H.exists_smul_eq_of_card_stabilizer_ne_one hq with ⟨_, -, h2⟩ | ⟨_, -, h3⟩
      · exact Or.inl h2
      · exact Or.inr h3
  · rintro (h2 | h3) <;>
    · induction q using Quotient.inductionOn with
      | h z =>
        rw [Set.mem_ofPred_eq, cardStabilizerOnOrbit_mk] at *
        exact (quotientMk_mem_ellipticOrbits_iff _ _).mpr
          (by rw [mem_freeLocus, ← Subgroup.card_eq_one]; omega)

private theorem finsum_mem_ellipticOrbits_gamma0 (N : ℕ) [NeZero N] :
    ∑ᶠ q ∈ ((CongruenceSubgroup.Gamma0 N).map sl2zToPSL2R).ellipticOrbits,
        (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
      (gamma0OrderTwoCount N : ℝ) / 2 + 2 * (gamma0OrderThreeCount N : ℝ) / 3 := by
  let H := CongruenceSubgroup.Gamma0 N
  have hfin := H.isCofinite_map_sl2zToPSL2R.finite_ellipticOrbits
  let S₂ : Set (orbitRel.Quotient (H.map sl2zToPSL2R) ℍ) := {q | cardStabilizerOnOrbit q = 2}
  let S₃ : Set (orbitRel.Quotient (H.map sl2zToPSL2R) ℍ) := {q | cardStabilizerOnOrbit q = 3}
  have hunion := ellipticOrbits_map_sl2zToPSL2R_eq_union H
  have hfin₂ : S₂.Finite := hfin.subset (hunion ▸ Set.subset_union_left)
  have hfin₃ : S₃.Finite := hfin.subset (hunion ▸ Set.subset_union_right)
  have hdisj : Disjoint S₂ S₃ := Set.disjoint_left.mpr fun q h2 h3 ↦ by
    change cardStabilizerOnOrbit q = 2 at h2; change cardStabilizerOnOrbit q = 3 at h3; omega
  rw [hunion, finsum_mem_union hdisj hfin₂ hfin₃]
  have hsum₂ : ∑ᶠ q ∈ S₂, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
      (gamma0OrderTwoCount N : ℝ) / 2 := by
    have hcongr : ∑ᶠ q ∈ S₂, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) = ∑ᶠ _ ∈ S₂, ((1 : ℝ) / 2) :=
      finsum_mem_congr rfl fun q hq ↦ by
        change cardStabilizerOnOrbit q = 2 at hq; rw [hq]; norm_num
    have hcard : gamma0OrderTwoCount N = hfin₂.toFinset.card := by
      rw [gamma0OrderTwoCount_def]
      exact (Nat.card_coe_set_eq S₂).trans (Set.ncard_eq_toFinset_card S₂ hfin₂)
    rw [hcongr, finsum_mem_eq_finite_toFinset_sum _ hfin₂, Finset.sum_const, nsmul_eq_mul, ← hcard]
    ring
  have hsum₃ : ∑ᶠ q ∈ S₃, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
      2 * (gamma0OrderThreeCount N : ℝ) / 3 := by
    have hcongr : ∑ᶠ q ∈ S₃, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) = ∑ᶠ _ ∈ S₃, ((2 : ℝ) / 3) :=
      finsum_mem_congr rfl fun q hq ↦ by
        change cardStabilizerOnOrbit q = 3 at hq; rw [hq]; norm_num
    have hcard : gamma0OrderThreeCount N = hfin₃.toFinset.card := by
      rw [gamma0OrderThreeCount_def]
      exact (Nat.card_coe_set_eq S₃).trans (Set.ncard_eq_toFinset_card S₃ hfin₃)
    rw [hcongr, finsum_mem_eq_finite_toFinset_sum _ hfin₃, Finset.sum_const, nsmul_eq_mul, ← hcard]
    ring
  rw [hsum₂, hsum₃]

private theorem isTriangulable_onePoint_complex : IsTriangulable.{0} (OnePoint ℂ) :=
  (((AbstractSimplicialComplex.realizationStandardSuccSimplexBoundaryHomeomorphSphere 2).trans
    (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ)
      (by rw [Complex.finrank_real_complex, Fintype.card_fin])).symm).isTriangulable_iff).mp
    (AbstractSimplicialComplex.isTriangulable_realization _)

private theorem finiteCWType_freeLocusQuotient_levelOne :
    FiniteCWType (orbitRel.Quotient psl2zToPSL2R.range (freeLocus psl2zToPSL2R.range ℍ)) := by
  have hdim : 1 < Module.rank ℝ ℂ := by
    rw [← finrank_eq_rank ℝ ℂ, Complex.finrank_real_complex]; norm_num
  have htri : IsTriangulable.{0} psl2zToPSL2R.range.CompactifiedQuotient :=
    TauCeti.ModularGroup.jBiholomorph.toHomeomorph.symm.isTriangulable_iff.mp
      isTriangulable_onePoint_complex
  have hfin : (ofQuotient '' psl2zToPSL2R.range.ellipticOrbits ∪ range ofCusp).Finite :=
    finite_ellipticOrbits_union_cusps (Γ := psl2zToPSL2R.range)
  have : FiniteCWType ↥(ofQuotient '' psl2zToPSL2R.range.ellipticOrbits ∪ range ofCusp)ᶜ :=
    hfin.finiteCWType_compl_of_isTriangulable (E := ℂ) hdim htri
  exact (freeLocusQuotientHomeomorph psl2zToPSL2R.range).finiteCWType

private theorem natDegree_scale1728_pos :
    0 < (Polynomial.C ((1728 : ℂ)⁻¹) * Polynomial.X).natDegree := by
  simp [Polynomial.natDegree_C_mul (by norm_num : (1728 : ℂ)⁻¹ ≠ 0)]

private noncomputable def modularBelyiPair (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    AnalyticBelyiPair.{0} := by
  have : CompactSpace (H.map sl2zToPSL2R).CompactifiedQuotient :=
    H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let jScaled : FiniteHolomorphicMap psl2zToPSL2R.range.CompactifiedQuotient (OnePoint ℂ) :=
    (FiniteHolomorphicMap.spherePolynomial natDegree_scale1728_pos).comp
      TauCeti.ModularGroup.jFiniteHolomorphicMap
  have hdeg1 : degree jScaled = 1 := by
    rw [degree_comp, FiniteHolomorphicMap.coe_spherePolynomial, degree_onePointMap_eval,
      Polynomial.natDegree_C_mul (by norm_num : (1728 : ℂ)⁻¹ ≠ 0), Polynomial.natDegree_X,
      TauCeti.ModularGroup.coe_jFiniteHolomorphicMap, TauCeti.ModularGroup.degree_jSphere, mul_one]
  have hbrj : jScaled.branchValues = ∅ := by
    ext w; simp only [Set.mem_empty_iff_false, iff_false]
    intro hw
    obtain ⟨x, rfl, hx⟩ := (FiniteHolomorphicMap.mem_branchValues_iff _ w).mp hw
    have hd := degree_eq_fiber_sum jScaled (jScaled x)
    have hle := Finset.single_le_sum (f := localMultiplicity jScaled) (fun _ _ ↦ Nat.zero_le _)
      (by simp : x ∈ (jScaled.finite_fiber (jScaled x)).toFinset)
    rw [hdeg1] at hd; omega
  have himg : jScaled '' (ofQuotient '' psl2zToPSL2R.range.ellipticOrbits ∪ range ofCusp) ⊆
      {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (OnePoint.infty : OnePoint ℂ)} := by
    have hcoe : ⇑jScaled =
        (OnePoint.map fun z : ℂ ↦ (1728 : ℂ)⁻¹ * z) ∘ TauCeti.ModularGroup.jBiholomorph := by
      funext x; simp [jScaled, FiniteHolomorphicMap.coe_spherePolynomial]
    rw [hcoe, TauCeti.ModularGroup.ellipticOrbits_psl2zToPSL2RRange]
    rintro w ⟨x, (⟨q, rfl | rfl, rfl⟩ | ⟨C, rfl⟩), rfl⟩
    · rw [Function.comp_apply, TauCeti.ModularGroup.jBiholomorph_ρ]; simp
    · rw [Function.comp_apply, TauCeti.ModularGroup.jBiholomorph_I]; simp
    · rw [Function.comp_apply, TauCeti.ModularGroup.jBiholomorph_ofCusp]; simp
  refine
    { X := (H.map sl2zToPSL2R).CompactifiedQuotient
      β := jScaled.comp (TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap
        H.map_sl2zToPSL2R_le_range_psl2zToPSL2R)
      branchValues_subset := by
        rw [FiniteHolomorphicMap.branchValues_comp, hbrj, Set.union_empty]
        exact (Set.image_mono (TauCeti.Fuchsian.branchValues_subset_ellipticOrbits_union_cusps
          H.map_sl2zToPSL2R_le_range_psl2zToPSL2R)).trans himg }

private theorem even_eulerChar_of_analyticBelyiPair (P : AnalyticBelyiPair.{0})
    [FiniteCWType P.X] : Even (eulerChar P.X) := by
  let S : Set (OnePoint ℂ) :=
    {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (OnePoint.infty : OnePoint ℂ)}
  have hSfin : S.Finite := by simp [S]
  have hdim : 1 < Module.rank ℝ ℂ := by
    rw [← finrank_eq_rank ℝ ℂ, Complex.finrank_real_complex]; norm_num
  have : FiniteCWType ↥Sᶜ :=
    hSfin.finiteCWType_compl_of_isTriangulable (E := ℂ) hdim isTriangulable_onePoint_complex
  have hrh := P.β.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree_of_subset
    hSfin P.branchValues_subset
  have hncard := P.β.ncard_preimage_add_ramificationDegree hSfin P.branchValues_subset
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv ThricePuncturedSphere.basePt
  let t := P.isCoveringMap_restrict.monodromyTriple ν
  have h01 : ((0 : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) := by simp
  have h0i : ((0 : ℂ) : OnePoint ℂ) ≠ (OnePoint.infty : OnePoint ℂ) := by simp
  have h1i : ((1 : ℂ) : OnePoint ℂ) ≠ (OnePoint.infty : OnePoint ℂ) := by simp
  have hScard : S.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h01, h0i]),
      Set.ncard_insert_of_notMem (by simp [h1i]), Set.ncard_singleton]
  have hpre : P.β ⁻¹' S =
      (P.β ⁻¹' {((0 : ℂ) : OnePoint ℂ)} ∪ P.β ⁻¹' {((1 : ℂ) : OnePoint ℂ)}) ∪
        P.β ⁻¹' {(OnePoint.infty : OnePoint ℂ)} := by ext x; simp [S, or_assoc]
  have hd01 : Disjoint (P.β ⁻¹' {((0 : ℂ) : OnePoint ℂ)}) (P.β ⁻¹' {((1 : ℂ) : OnePoint ℂ)}) :=
    Set.disjoint_left.mpr fun _ hx0 hx1 ↦ h01 (hx0.symm.trans hx1)
  have hdi : Disjoint (P.β ⁻¹' {((0 : ℂ) : OnePoint ℂ)} ∪ P.β ⁻¹' {((1 : ℂ) : OnePoint ℂ)})
      (P.β ⁻¹' {(OnePoint.infty : OnePoint ℂ)}) :=
    Set.disjoint_left.mpr fun _ hx hxi ↦ hx.elim (fun hx0 ↦ h0i (hx0.symm.trans hxi))
      (fun hx1 ↦ h1i (hx1.symm.trans hxi))
  have hpre_card : (P.β ⁻¹' S).ncard =
      (P.β ⁻¹' {((0 : ℂ) : OnePoint ℂ)}).ncard + (P.β ⁻¹' {((1 : ℂ) : OnePoint ℂ)}).ncard +
        (P.β ⁻¹' {(OnePoint.infty : OnePoint ℂ)}).ncard := by
    rw [hpre, Set.ncard_union_eq hdi ((P.β.finite_fiber _).union (P.β.finite_fiber _))
      (P.β.finite_fiber _), Set.ncard_union_eq hd01 (P.β.finite_fiber _) (P.β.finite_fiber _)]
  have hfib_card {y : OnePoint ℂ} {m : Multiset ℕ} {c : ℕ}
      (hm : (P.β.finite_fiber y).toFinset.val.map (localMultiplicity P.β) = m)
      (hc : m.card = c) : (P.β ⁻¹' {y}).ncard = c := by
    have hcard := congrArg Multiset.card hm
    rwa [Multiset.card_map, Finset.card_val,
      ← Set.ncard_eq_toFinset_card _ (P.β.finite_fiber y), hc] at hcard
  have hc0 : (P.β ⁻¹' {((0 : ℂ) : OnePoint ℂ)}).ncard = t.cycleData.1.card :=
    hfib_card (P.map_localMultiplicity_fiber_zero ν)
      (by rw [Equiv.Perm.fullCycleType_def, PermutationTriple.cycleData_σ0])
  have hc1 : (P.β ⁻¹' {((1 : ℂ) : OnePoint ℂ)}).ncard = t.cycleData.2.1.card :=
    hfib_card (P.map_localMultiplicity_fiber_one ν)
      (by rw [Equiv.Perm.fullCycleType_def, PermutationTriple.cycleData_σ1])
  have hci : (P.β ⁻¹' {(OnePoint.infty : OnePoint ℂ)}).ncard = t.cycleData.2.2.card :=
    hfib_card (P.map_localMultiplicity_fiber_inf ν)
      (by rw [Equiv.Perm.fullCycleType_def, PermutationTriple.cycleData_σinf])
  have hchiS : eulerChar (OnePoint ℂ) = 2 := by
    rw [eulerChar_onePoint, Complex.finrank_real_complex]; norm_num
  have ht := t.even_eulerChar
  rw [PermutationTriple.eulerChar_eq_cycleCounts,
    PermutationTriple.cycleCounts_eq_card_cycleData] at ht
  dsimp only at ht
  rw [hchiS] at hrh
  rw [hScard, hpre_card, hc0, hc1, hci] at hncard
  obtain ⟨k, hk⟩ := ht
  exact ⟨k, by omega⟩

private theorem even_eulerChar_compactifiedQuotient (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    [FiniteCWType (H.map sl2zToPSL2R).CompactifiedQuotient] :
    Even (eulerChar (H.map sl2zToPSL2R).CompactifiedQuotient) := by
  have : FiniteCWType (modularBelyiPair H).X :=
    inferInstanceAs (FiniteCWType (H.map sl2zToPSL2R).CompactifiedQuotient)
  exact even_eulerChar_of_analyticBelyiPair (modularBelyiPair H)

/-- Closed integral Riemann–Hurwitz identity for `X₀(N)` ($N \ge 1$):
`12 (g(X₀(N)) - 1) = ψ(N) - 3 ν₂(Γ₀(N)) - 4 ν₃(Γ₀(N)) - 6 ν_∞(Γ₀(N))`. -/
theorem twelve_mul_gamma0Genus_sub_one (N : ℕ) [NeZero N] :
    12 * ((gamma0Genus N : ℤ) - 1) =
      (ArithmeticFunction.dedekindPsi N : ℤ) - 3 * gamma0OrderTwoCount N -
        4 * gamma0OrderThreeCount N - 6 * gamma0CuspCount N := by
  let H := CongruenceSubgroup.Gamma0 N
  have : H.FiniteIndex := inferInstance
  have : CompactSpace (H.map sl2zToPSL2R).CompactifiedQuotient :=
    H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  have : FiniteCWType (H.map sl2zToPSL2R).CompactifiedQuotient :=
    FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ)) (M := (H.map sl2zToPSL2R).CompactifiedQuotient)
  have : FiniteCWType (orbitRel.Quotient psl2zToPSL2R.range (freeLocus psl2zToPSL2R.range ℍ)) :=
    finiteCWType_freeLocusQuotient_levelOne
  have hle := H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have hrh :=
    TauCeti.Fuchsian.eulerChar_compactifiedQuotient_eq_index_mul_sub_ramificationDegree hle
  have hram := TauCeti.Fuchsian.ramificationDegree_eq_index_mul_cusps_add_elliptic_sub hle
    TauCeti.ModularGroup.isCofinite_psl2zToPSL2RRange
  have hidx : (((H.map sl2zToPSL2R).subgroupOf psl2zToPSL2R.range).index) = H.withCenter.index := by
    rw [← Subgroup.relIndex, H.relIndex_map_sl2zToPSL2R]
  have hwc : H.withCenter.index = ArithmeticFunction.dedekindPsi N := by
    rw [le_antisymm (CongruenceSubgroup.withCenter_le_Gamma0 le_rfl) H.le_withCenter,
      gamma0_index_eq_dedekindPsi]
  rw [hidx, TauCeti.ModularGroup.eulerChar_compactifiedQuotient] at hrh
  rw [hidx, Nat.card_unique, TauCeti.ModularGroup.finsum_mem_ellipticOrbits_psl2zToPSL2RRange,
    ← gamma0CuspCount_def, finsum_mem_ellipticOrbits_gamma0] at hram
  have hrh_real : (eulerChar (H.map sl2zToPSL2R).CompactifiedQuotient : ℝ) =
      (H.withCenter.index : ℝ) * 2 - (ramificationDegree (compactifiedQuotientMap hle) : ℝ) := by
    exact_mod_cast hrh
  have h6 : (6 * eulerChar (H.map sl2zToPSL2R).CompactifiedQuotient : ℝ) =
      (-(ArithmeticFunction.dedekindPsi N : ℤ) + 6 * gamma0CuspCount N +
        3 * gamma0OrderTwoCount N + 4 * gamma0OrderThreeCount N : ℤ) := by
    rw [hwc] at hrh_real hram; push_cast; linarith
  have h6int : 6 * eulerChar (H.map sl2zToPSL2R).CompactifiedQuotient =
      -(ArithmeticFunction.dedekindPsi N : ℤ) + 6 * gamma0CuspCount N +
        3 * gamma0OrderTwoCount N + 4 * gamma0OrderThreeCount N := by exact_mod_cast h6
  let o : HomologicalOrientation (H.map sl2zToPSL2R).CompactifiedQuotient ℂ 2 :=
    complexHomologicalOrientation (H.map sl2zToPSL2R).CompactifiedQuotient
  have heu := o.eulerChar_eq_two_sub_finrank_singularHomology_one Complex.finrank_real_complex
  obtain ⟨k, hk⟩ := even_eulerChar_compactifiedQuotient H
  have hev : Even (finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of (H.map sl2zToPSL2R).CompactifiedQuotient))) := by
    rw [Nat.even_iff]; rw [heu] at hk; omega
  obtain ⟨m, hm⟩ := hev
  have hbetti : finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of (H.map sl2zToPSL2R).CompactifiedQuotient)) =
      2 * gamma0Genus N := by
    rw [gamma0Genus_def, surfaceGenus_def, hm]; omega
  rw [hbetti] at heu; push_cast at heu; rw [heu] at h6int; linarith

end FuchsianGenus

/-- The rational Riemann–Hurwitz genus formula for the modular curve `X₀(N)`:
`g(X₀(N)) = 1 + ψ(N)/12 - ν₂(Γ₀(N))/4 - ν₃(Γ₀(N))/3 - ν_∞(Γ₀(N))/2`. -/
theorem gamma0Genus_rat_eq (N : ℕ) [NeZero N] :
    (gamma0Genus N : ℚ) =
      1 + (ArithmeticFunction.dedekindPsi N : ℚ) / 12 -
        (gamma0OrderTwoCount N : ℚ) / 4 -
        (gamma0OrderThreeCount N : ℚ) / 3 -
        (gamma0CuspCount N : ℚ) / 2 := by
  have hq : (12 : ℚ) * ((gamma0Genus N : ℚ) - 1) =
      (ArithmeticFunction.dedekindPsi N : ℚ) - 3 * (gamma0OrderTwoCount N : ℚ) -
        4 * (gamma0OrderThreeCount N : ℚ) - 6 * (gamma0CuspCount N : ℚ) := by
    exact_mod_cast twelve_mul_gamma0Genus_sub_one N
  linarith

/-- **Complete Riemann–Hurwitz invariant package for `X₀(N)`**: gives the rational genus
formula for `g(X₀(N))` together with the closed formulas for `ψ(N)`, `ν_∞(Γ₀(N))`,
`ν₂(Γ₀(N))`, and `ν₃(Γ₀(N))`. -/
theorem modularCurveX0_ellipticPoints_cuspCount_genus (N : ℕ) [NeZero N] :
    (gamma0Genus N : ℚ) =
      1 + (ArithmeticFunction.dedekindPsi N : ℚ) / 12 -
        (gamma0OrderTwoCount N : ℚ) / 4 -
        (gamma0OrderThreeCount N : ℚ) / 3 -
        (gamma0CuspCount N : ℚ) / 2 ∧
      (ArithmeticFunction.dedekindPsi N : ℚ) =
        (N : ℚ) * ∏ p ∈ N.primeFactors, (1 + (p : ℚ)⁻¹) ∧
      gamma0CuspCount N =
        ∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) ∧
      gamma0OrderTwoCount N =
        (if 4 ∣ N then 0 else ∏ p ∈ N.primeFactors, (1 + ZMod.χ₄ p).toNat) ∧
      gamma0OrderThreeCount N =
        (if 9 ∣ N then 0 else ∏ p ∈ N.primeFactors, (1 + legendreSym 3 p).toNat) := by
  have hN : N ≠ 0 := NeZero.ne N
  refine ⟨gamma0Genus_rat_eq N, ?_, cuspCount_gamma0_eq_sum_totient,
    orderTwoEllipticCount_gamma0_eq_prod_chi4 hN,
    orderThreeEllipticCount_gamma0_eq_prod_legendreSym_three hN⟩
  rw [← gamma0_index_eq_dedekindPsi]; exact gamma0_index_rat N

private theorem gamma0OrderTwoCount_eq_card (N : ℕ) [NeZero N] :
    gamma0OrderTwoCount N = Fintype.card {x : ZMod N // x ^ 2 + 1 = 0} := by
  rw [gamma0OrderTwoCount_def, TauCeti.card_orderTwoElliptic_Gamma0, Nat.card_eq_fintype_card]

private theorem gamma0OrderThreeCount_eq_card (N : ℕ) [NeZero N] :
    gamma0OrderThreeCount N = Fintype.card {x : ZMod N // x ^ 2 - x + 1 = 0} := by
  rw [gamma0OrderThreeCount_def, TauCeti.card_orderThreeElliptic_Gamma0, Nat.card_eq_fintype_card]

private theorem gamma0Genus_eq_of_values (N g psi n2 n3 ninf : ℕ) [NeZero N]
    (hpsi : ArithmeticFunction.dedekindPsi N = psi)
    (hn2 : gamma0OrderTwoCount N = n2) (hn3 : gamma0OrderThreeCount N = n3)
    (hninf : gamma0CuspCount N = ninf)
    (heq : (12 : ℤ) * ((g : ℤ) - 1) = psi - 3 * n2 - 4 * n3 - 6 * ninf) :
    gamma0Genus N = g := by
  have h := twelve_mul_gamma0Genus_sub_one N; rw [hpsi, hn2, hn3, hninf] at h; omega

private theorem gamma0Genus_prime_eq (p g n2 n3 : ℕ) (hp : p.Prime)
    (hn2 : gamma0OrderTwoCount p = n2) (hn3 : gamma0OrderThreeCount p = n3)
    (heq : (12 : ℤ) * ((g : ℤ) - 1) = (p + 1 : ℤ) - 3 * n2 - 4 * n3 - 12) :
    gamma0Genus p = g :=
  have : NeZero p := ⟨hp.ne_zero⟩
  gamma0Genus_eq_of_values p g (p + 1) n2 n3 2
    (ArithmeticFunction.dedekindPsi_apply_prime hp) hn2 hn3 (cuspCount_gamma0_prime hp) heq

/-- `g(X₀(1)) = 0`. -/
theorem gamma0Genus_one_eq_zero : gamma0Genus 1 = 0 :=
  gamma0Genus_eq_of_values 1 0 1 1 1 1 ArithmeticFunction.isMultiplicative_dedekindPsi.map_one
    (by rw [gamma0OrderTwoCount_eq_card]; decide)
    (by rw [gamma0OrderThreeCount_eq_card]; decide)
    (by rw [cuspCount_gamma0_eq_sum_totient]; decide) (by norm_num)

/-- `g(X₀(2)) = 0`. -/
theorem gamma0Genus_two_eq_zero : gamma0Genus 2 = 0 :=
  gamma0Genus_prime_eq 2 0 1 0 (by decide) orderTwoEllipticCount_gamma0_two
    (by simpa using orderThreeEllipticCount_gamma0_two_pow (k := 1) le_rfl) (by norm_num)

/-- `g(X₀(3)) = 0`. -/
theorem gamma0Genus_three_eq_zero : gamma0Genus 3 = 0 :=
  gamma0Genus_prime_eq 3 0 0 1 (by decide)
    (by rw [gamma0OrderTwoCount_eq_card]; decide) orderThreeEllipticCount_gamma0_three (by norm_num)

/-- `g(X₀(4)) = 0`. -/
theorem gamma0Genus_four_eq_zero : gamma0Genus 4 = 0 :=
  gamma0Genus_eq_of_values 4 0 6 0 0 3
    (by
      simpa using ArithmeticFunction.dedekindPsi_apply_prime_pow
        (by decide : Nat.Prime 2) (e := 2) (by decide))
    (orderTwoEllipticCount_gamma0_eq_zero_of_four_dvd dvd_rfl)
    (by simpa using orderThreeEllipticCount_gamma0_two_pow (k := 2) (by decide))
    (by rw [cuspCount_gamma0_eq_sum_totient]; decide) (by norm_num)

/-- `g(X₀(5)) = 0`. -/
theorem gamma0Genus_five_eq_zero : gamma0Genus 5 = 0 :=
  gamma0Genus_prime_eq 5 0 2 0 (by decide) (by rw [gamma0OrderTwoCount_eq_card]; decide)
    (by rw [gamma0OrderThreeCount_eq_card]; decide) (by norm_num)

/-- `g(X₀(7)) = 0`. -/
theorem gamma0Genus_seven_eq_zero : gamma0Genus 7 = 0 :=
  gamma0Genus_prime_eq 7 0 0 2 (by decide) (by rw [gamma0OrderTwoCount_eq_card]; decide)
    (by rw [gamma0OrderThreeCount_eq_card]; decide) (by norm_num)

/-- `g(X₀(13)) = 0`. -/
theorem gamma0Genus_thirteen_eq_zero : gamma0Genus 13 = 0 :=
  gamma0Genus_prime_eq 13 0 2 2 (by decide) (by rw [gamma0OrderTwoCount_eq_card]; decide)
    (by rw [gamma0OrderThreeCount_eq_card]; decide) (by norm_num)

/-- `g(X₀(11)) = 1`. -/
theorem gamma0Genus_eleven_eq_one : gamma0Genus 11 = 1 :=
  gamma0Genus_prime_eq 11 1 0 0 (by decide) (by rw [gamma0OrderTwoCount_eq_card]; decide)
    (by rw [gamma0OrderThreeCount_eq_card]; decide) (by norm_num)

/-- `g(X₀(6)) = 0`. -/
theorem gamma0Genus_six_eq_zero : gamma0Genus 6 = 0 :=
  gamma0Genus_eq_of_values 6 0 12 0 0 4
    (by
      rw [show (6 : ℕ) = 2 * 3 from rfl,
        ArithmeticFunction.isMultiplicative_dedekindPsi.map_mul_of_coprime (by decide),
        ArithmeticFunction.dedekindPsi_apply_prime (by decide : Nat.Prime 2),
        ArithmeticFunction.dedekindPsi_apply_prime (by decide : Nat.Prime 3)]
      norm_num)
    (by rw [gamma0OrderTwoCount_eq_card]; decide)
    (by rw [gamma0OrderThreeCount_eq_card]; decide)
    (by rw [cuspCount_gamma0_eq_sum_totient]; decide) (by norm_num)

/-- `g(X₀(14)) = 1`. -/
theorem gamma0Genus_fourteen_eq_one : gamma0Genus 14 = 1 :=
  gamma0Genus_eq_of_values 14 1 24 0 0 4
    (by
      rw [show (14 : ℕ) = 2 * 7 from rfl,
        ArithmeticFunction.isMultiplicative_dedekindPsi.map_mul_of_coprime (by decide),
        ArithmeticFunction.dedekindPsi_apply_prime (by decide : Nat.Prime 2),
        ArithmeticFunction.dedekindPsi_apply_prime (by decide : Nat.Prime 7)]
      norm_num)
    (by rw [gamma0OrderTwoCount_eq_card]; decide)
    (by rw [gamma0OrderThreeCount_eq_card]; decide)
    (by rw [cuspCount_gamma0_eq_sum_totient]; decide) (by norm_num)

/-- Combined small-prime genus evaluations: `g(X₀(p)) = 0` for `p ∈ {2, 3, 5, 7, 13}` and
`g(X₀(11)) = 1`. -/
theorem gamma0Genus_smallPrimes :
    gamma0Genus 2 = 0 ∧ gamma0Genus 3 = 0 ∧ gamma0Genus 5 = 0 ∧
      gamma0Genus 7 = 0 ∧ gamma0Genus 13 = 0 ∧ gamma0Genus 11 = 1 :=
  ⟨gamma0Genus_two_eq_zero, gamma0Genus_three_eq_zero, gamma0Genus_five_eq_zero,
    gamma0Genus_seven_eq_zero, gamma0Genus_thirteen_eq_zero, gamma0Genus_eleven_eq_one⟩

/-- Concrete low-level genus evaluations across prime and composite levels
`N ∈ {1, 4, 6, 11, 14}`: `g(X₀(1)) = g(X₀(4)) = g(X₀(6)) = 0` and
`g(X₀(11)) = g(X₀(14)) = 1`. -/
theorem gamma0Genus_composite_witnesses :
    gamma0Genus 1 = 0 ∧ gamma0Genus 4 = 0 ∧ gamma0Genus 6 = 0 ∧
      gamma0Genus 11 = 1 ∧ gamma0Genus 14 = 1 :=
  ⟨gamma0Genus_one_eq_zero, gamma0Genus_four_eq_zero, gamma0Genus_six_eq_zero,
    gamma0Genus_eleven_eq_one, gamma0Genus_fourteen_eq_one⟩

end

end AlgebraicGeometry.MilnorMumfordCongruence
