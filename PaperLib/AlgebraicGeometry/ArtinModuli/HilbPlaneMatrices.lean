module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbAffineChart
public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbEtaleDecomp
public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbEtaleLocal
public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbPlaneTangent
public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbSmoothLocus
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Smooth.StandardSmooth

/-!
# Commuting-Matrix Hilbert Chart Maps and Smoothness at Distinct Points

This module constructs affine Hilbert chart morphisms from commuting matrices over `K`-algebras and
proves smoothness of `Hilb^m(𝔸²_K)` at points classifying `m` distinct points of the affine plane.

## Main declarations

- `evalMat`, `evalVec`, `evalBasisMatrix`: evaluation of bivariate polynomials at a pair of
  `m × m` matrices `TX, TY`, application to a vector `v₀`, and the resulting basis matrix, together
  with their linearity, multiplicativity, and base-change lemmas (`evalMat_monomial`,
  `evalMat_zero`, `evalMat_add`, `evalMat_smul`, `evalMat_one`, `evalMat_planeMonom`,
  `evalMat_mul`, `evalMat_map`, `evalVec_def`, `evalVec_zero`, `evalVec_add`, `evalVec_smul`,
  `evalVec_planeMonom`, `evalVec_mul`, `evalVec_map`, `evalBasisMatrix_apply`,
  `evalBasisMatrix_mulVec_single`, `evalBasisMatrix_map`).
- `hilbChartHomOfMatrices`, `hilbChartHomOfMatrices_apply_mk`, `comp_hilbChartHomOfMatrices`,
  `mem_hilbIdeal_hilbChartHomOfMatrices_iff`: the `K`-algebra homomorphism
  `HilbChartRing K K[X, Y] m c →ₐ[K] A` classified by a commuting matrix pair with invertible basis
  matrix, its base-change compatibility, and its classified ideal.
- `evalAtPt`, `evalAtPt_def`: evaluation of a bivariate polynomial at a point of `K × K`.
- `mem_smoothDimLocus_of_distinctPoints`: over a perfect field `K`, every `K`-point classifying the
  vanishing ideal of `m` distinct points lies in `smoothDimLocus` of relative dimension `2 * m`.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

/-! ### 1. Commuting-matrix Hilbert chart morphisms -/

section CommutingMatrices

variable {K : Type u} [Field K]

/-- Evaluate a bivariate polynomial `p ∈ K[X₀, X₁]` at two matrices
`TX, TY : Matrix (Fin m) (Fin m) A`. When `TX` and `TY` commute, this is multiplicative
(`evalMat_mul`). -/
noncomputable def evalMat {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (p : MvPolynomial (Fin 2) K) :
    Matrix (Fin m) (Fin m) A :=
  ∑ e ∈ p.support, (algebraMap K A (p.coeff e)) • (TX ^ e 0 * TY ^ e 1)

/-- Matrix evaluation of a bivariate monomial `MvPolynomial.monomial e c` at `(TX, TY)`. -/
@[simp]
theorem evalMat_monomial {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (e : Fin 2 →₀ ℕ) (c : K) :
    evalMat TX TY (MvPolynomial.monomial e c) = (algebraMap K A c) • (TX ^ e 0 * TY ^ e 1) := by
  by_cases hc : c = 0
  · subst hc
    simp [evalMat]
  · simp [evalMat, hc]

/-- Matrix evaluation sends the zero polynomial to the zero matrix. -/
@[simp]
theorem evalMat_zero {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) :
    evalMat TX TY (0 : MvPolynomial (Fin 2) K) = 0 := by
  simp [evalMat]

/-- Matrix evaluation is additive in the polynomial argument. -/
@[simp]
theorem evalMat_add {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (p q : MvPolynomial (Fin 2) K) :
    evalMat TX TY (p + q) = evalMat TX TY p + evalMat TX TY q := by
  let s := p.support ∪ q.support
  have hsub : (p + q).support ⊆ s := MvPolynomial.support_add
  have h1 : evalMat TX TY (p + q) =
      ∑ e ∈ s, (algebraMap K A ((p + q).coeff e)) • (TX ^ e 0 * TY ^ e 1) := by
    refine Finset.sum_subset hsub fun e _ he ↦ ?_
    rw [MvPolynomial.notMem_support_iff.1 he, map_zero, zero_smul]
  have h2 : evalMat TX TY p =
      ∑ e ∈ s, (algebraMap K A (p.coeff e)) • (TX ^ e 0 * TY ^ e 1) := by
    refine Finset.sum_subset Finset.subset_union_left fun e _ he ↦ ?_
    rw [MvPolynomial.notMem_support_iff.1 he, map_zero, zero_smul]
  have h3 : evalMat TX TY q =
      ∑ e ∈ s, (algebraMap K A (q.coeff e)) • (TX ^ e 0 * TY ^ e 1) := by
    refine Finset.sum_subset Finset.subset_union_right fun e _ he ↦ ?_
    rw [MvPolynomial.notMem_support_iff.1 he, map_zero, zero_smul]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hcoeff : (p + q).coeff e = p.coeff e + q.coeff e :=
    map_add (MvPolynomial.lcoeff K e) p q
  rw [hcoeff, map_add, add_smul]

/-- Matrix evaluation is `K`-linear with respect to scalar multiplication. -/
@[simp]
theorem evalMat_smul {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (r : K) (p : MvPolynomial (Fin 2) K) :
    evalMat TX TY (r • p) = (algebraMap K A r) • evalMat TX TY p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [MvPolynomial.smul_monomial, evalMat_monomial, evalMat_monomial, smul_eq_mul, map_mul,
      mul_smul]
  | add p q hp hq =>
    rw [smul_add, evalMat_add, evalMat_add, hp, hq, smul_add]

/-- Matrix evaluation sends `1` to the identity matrix. -/
@[simp]
theorem evalMat_one {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) :
    evalMat TX TY (1 : MvPolynomial (Fin 2) K) = 1 := by
  change evalMat TX TY (MvPolynomial.monomial 0 (1 : K)) = 1
  rw [evalMat_monomial]
  simp

/-- Matrix evaluation of `planeMonom K a b` at `(TX, TY)` equals `TX ^ a * TY ^ b`. -/
theorem evalMat_planeMonom {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (a b : ℕ) :
    evalMat TX TY (planeMonom K a b) = TX ^ a * TY ^ b := by
  rw [planeMonom_def, evalMat_monomial]
  simp

/-- Matrix evaluation is multiplicative in the polynomial argument when `TX` and `TY` commute. -/
theorem evalMat_mul {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    {TX TY : Matrix (Fin m) (Fin m) A} (hcomm : TX * TY = TY * TX)
    (p q : MvPolynomial (Fin 2) K) :
    evalMat TX TY (p * q) = evalMat TX TY p * evalMat TX TY q := by
  induction p using MvPolynomial.induction_on' with
  | monomial e₁ c₁ =>
    induction q using MvPolynomial.induction_on' with
    | monomial e₂ c₂ =>
      rw [MvPolynomial.monomial_mul_monomial, evalMat_monomial, evalMat_monomial, evalMat_monomial,
        map_mul, smul_mul_smul_comm, Finsupp.add_apply, Finsupp.add_apply, pow_add, pow_add]
      have hc : Commute (TY ^ e₁ 1) (TX ^ e₂ 0) := (Commute.symm hcomm).pow_pow _ _
      congr 1
      calc TX ^ e₁ 0 * TX ^ e₂ 0 * (TY ^ e₁ 1 * TY ^ e₂ 1)
          = TX ^ e₁ 0 * (TX ^ e₂ 0 * TY ^ e₁ 1) * TY ^ e₂ 1 := by simp only [Matrix.mul_assoc]
        _ = TX ^ e₁ 0 * (TY ^ e₁ 1 * TX ^ e₂ 0) * TY ^ e₂ 1 := by rw [hc.eq]
        _ = TX ^ e₁ 0 * TY ^ e₁ 1 * (TX ^ e₂ 0 * TY ^ e₂ 1) := by simp only [Matrix.mul_assoc]
    | add q₁ q₂ h₁ h₂ =>
      rw [mul_add, evalMat_add, evalMat_add, h₁, h₂, Matrix.mul_add]
  | add p₁ p₂ h₁ h₂ =>
    rw [add_mul, evalMat_add, evalMat_add, h₁, h₂, Matrix.add_mul]

/-- Entrywise application of a `K`-algebra homomorphism `ρ : A →ₐ[K] A'` commutes with
`evalMat`. -/
theorem evalMat_map {A A' : Type u} [CommRing A] [CommRing A'] [Algebra K A] [Algebra K A']
    {m : ℕ} (ρ : A →ₐ[K] A') (TX TY : Matrix (Fin m) (Fin m) A) (p : MvPolynomial (Fin 2) K) :
    (evalMat TX TY p).map ρ = evalMat (TX.map ρ) (TY.map ρ) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [evalMat_monomial, evalMat_monomial]
    have hpowX : (TX ^ e 0).map ρ = (TX.map ρ) ^ e 0 :=
      ρ.toRingHom.mapMatrix.map_pow TX (e 0)
    have hpowY : (TY ^ e 1).map ρ = (TY.map ρ) ^ e 1 :=
      ρ.toRingHom.mapMatrix.map_pow TY (e 1)
    have hmul : (TX ^ e 0 * TY ^ e 1).map ρ = (TX.map ρ) ^ e 0 * (TY.map ρ) ^ e 1 := by
      rw [← hpowX, ← hpowY]
      exact ρ.toRingHom.mapMatrix.map_mul (TX ^ e 0) (TY ^ e 1)
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, AlgHom.commutes]
    rw [← Matrix.map_apply (f := ρ), hmul]
  | add p₁ p₂ h₁ h₂ =>
    rw [evalMat_add, evalMat_add]
    have hadd : (evalMat TX TY p₁ + evalMat TX TY p₂).map ρ =
        (evalMat TX TY p₁).map ρ + (evalMat TX TY p₂).map ρ :=
      ρ.toRingHom.mapMatrix.map_add (evalMat TX TY p₁) (evalMat TX TY p₂)
    rw [hadd, h₁, h₂]

/-- Apply `evalMat TX TY p` to a vector `v₀ : Fin m → A`. -/
noncomputable def evalVec {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (v₀ : Fin m → A) (p : MvPolynomial (Fin 2) K) :
    Fin m → A :=
  (evalMat TX TY p).mulVec v₀

/-- Definitional unfolding of `evalVec TX TY v₀ p` as `(evalMat TX TY p).mulVec v₀`. -/
theorem evalVec_def {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (v₀ : Fin m → A) (p : MvPolynomial (Fin 2) K) :
    evalVec TX TY v₀ p = (evalMat TX TY p).mulVec v₀ := by rfl

/-- Vector evaluation sends the zero polynomial to the zero vector. -/
@[simp]
theorem evalVec_zero {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (v₀ : Fin m → A) :
    evalVec TX TY v₀ (0 : MvPolynomial (Fin 2) K) = 0 := by
  simp [evalVec]

/-- Vector evaluation is additive in the polynomial argument. -/
@[simp]
theorem evalVec_add {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (v₀ : Fin m → A) (p q : MvPolynomial (Fin 2) K) :
    evalVec TX TY v₀ (p + q) = evalVec TX TY v₀ p + evalVec TX TY v₀ q := by
  simp [evalVec, Matrix.add_mulVec]

/-- Vector evaluation is `K`-linear with respect to scalar multiplication. -/
@[simp]
theorem evalVec_smul {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (v₀ : Fin m → A) (r : K) (p : MvPolynomial (Fin 2) K) :
    evalVec TX TY v₀ (r • p) = (algebraMap K A r) • evalVec TX TY v₀ p := by
  simp [evalVec, Matrix.smul_mulVec]

/-- Vector evaluation of `planeMonom K a b` equals `(TX ^ a * TY ^ b).mulVec v₀`. -/
theorem evalVec_planeMonom {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (v₀ : Fin m → A) (a b : ℕ) :
    evalVec TX TY v₀ (planeMonom K a b) = (TX ^ a * TY ^ b).mulVec v₀ := by
  rw [evalVec, evalMat_planeMonom]

/-- When `TX` and `TY` commute, vector evaluation of `p * q` applies `evalMat TX TY p` to
`evalVec TX TY v₀ q`. -/
theorem evalVec_mul {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    {TX TY : Matrix (Fin m) (Fin m) A} (hcomm : TX * TY = TY * TX) (v₀ : Fin m → A)
    (p q : MvPolynomial (Fin 2) K) :
    evalVec TX TY v₀ (p * q) = (evalMat TX TY p).mulVec (evalVec TX TY v₀ q) := by
  rw [evalVec, evalMat_mul hcomm, ← Matrix.mulVec_mulVec, evalVec]

/-- Entrywise application of a `K`-algebra homomorphism `ρ : A →ₐ[K] A'` commutes with
`evalVec`. -/
theorem evalVec_map {A A' : Type u} [CommRing A] [CommRing A'] [Algebra K A] [Algebra K A']
    {m : ℕ} (ρ : A →ₐ[K] A') (TX TY : Matrix (Fin m) (Fin m) A) (v₀ : Fin m → A)
    (p : MvPolynomial (Fin 2) K) :
    ρ ∘ evalVec TX TY v₀ p = evalVec (TX.map ρ) (TY.map ρ) (ρ ∘ v₀) p := by
  funext j
  rw [Function.comp_apply, evalVec, evalVec, ← evalMat_map ρ TX TY p]
  exact RingHom.map_mulVec ρ.toRingHom (evalMat TX TY p) v₀ j

/-- The `m × m` matrix whose `i`-th column is `evalVec TX TY v₀ (c i)`. -/
noncomputable def evalBasisMatrix {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (v₀ : Fin m → A)
    (c : Fin m → MvPolynomial (Fin 2) K) : Matrix (Fin m) (Fin m) A :=
  Matrix.of fun j i ↦ evalVec TX TY v₀ (c i) j

/-- The `(j, i)`-entry of `evalBasisMatrix TX TY v₀ c` is `evalVec TX TY v₀ (c i) j`. -/
@[simp]
theorem evalBasisMatrix_apply {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (v₀ : Fin m → A)
    (c : Fin m → MvPolynomial (Fin 2) K) (j i : Fin m) :
    evalBasisMatrix TX TY v₀ c j i = evalVec TX TY v₀ (c i) j := by rfl

/-- Multiplying `evalBasisMatrix TX TY v₀ c` by the `i`-th standard basis vector yields
`evalVec TX TY v₀ (c i)`. -/
theorem evalBasisMatrix_mulVec_single {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (v₀ : Fin m → A)
    (c : Fin m → MvPolynomial (Fin 2) K) (i : Fin m) :
    (evalBasisMatrix TX TY v₀ c).mulVec (Pi.single i 1) = evalVec TX TY v₀ (c i) := by
  funext j
  simp [evalBasisMatrix, Matrix.mulVec_single]

/-- Entrywise application of a `K`-algebra homomorphism `ρ : A →ₐ[K] A'` commutes with
`evalBasisMatrix`. -/
theorem evalBasisMatrix_map {A A' : Type u} [CommRing A] [CommRing A'] [Algebra K A]
    [Algebra K A'] {m : ℕ} (ρ : A →ₐ[K] A') (TX TY : Matrix (Fin m) (Fin m) A) (v₀ : Fin m → A)
    (c : Fin m → MvPolynomial (Fin 2) K) :
    (evalBasisMatrix TX TY v₀ c).map ρ = evalBasisMatrix (TX.map ρ) (TY.map ρ) (ρ ∘ v₀) c := by
  ext j i
  simp only [Matrix.map_apply, evalBasisMatrix, Matrix.of_apply]
  exact congrFun (evalVec_map ρ TX TY v₀ (c i)) j

private noncomputable def matrixChartLinearMap {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (v₀ : Fin m → A)
    (c : Fin m → MvPolynomial (Fin 2) K) :
    A ⊗[K] MvPolynomial (Fin 2) K →ₗ[A] Fin m → A :=
  let U := evalBasisMatrix TX TY v₀ c
  let LK : A ⊗[K] MvPolynomial (Fin 2) K →ₗ[K] Fin m → A :=
    TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun p ↦ a • U⁻¹.mulVec (evalVec TX TY v₀ p)
            map_add' := fun p q ↦ by rw [evalVec_add, Matrix.mulVec_add, smul_add]
            map_smul' := fun r p ↦ by
              rw [evalVec_smul, Matrix.mulVec_smul, RingHom.id_apply, algebraMap_smul,
                smul_comm] }
        map_add' := fun a₁ a₂ ↦ LinearMap.ext fun p ↦ add_smul a₁ a₂ _
        map_smul' := fun r a ↦ LinearMap.ext fun p ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_assoc,
            RingHom.id_apply] }
  { toFun := LK
    map_add' := LK.map_add
    map_smul' := fun a z ↦ by
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
      | tmul b p =>
        change LK ((a * b) ⊗ₜ[K] p) = a • LK (b ⊗ₜ[K] p)
        simp [LK, mul_smul] }

private lemma matrixChartLinearMap_tmul {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (v₀ : Fin m → A)
    (c : Fin m → MvPolynomial (Fin 2) K) (a : A) (p : MvPolynomial (Fin 2) K) :
    matrixChartLinearMap TX TY v₀ c (a ⊗ₜ[K] p) =
      a • (evalBasisMatrix TX TY v₀ c)⁻¹.mulVec (evalVec TX TY v₀ p) :=
  rfl

private noncomputable def matrixChartPoint {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (hcomm : TX * TY = TY * TX) (v₀ : Fin m → A)
    (c : Fin m → MvPolynomial (Fin 2) K) (hU : IsUnit (evalBasisMatrix TX TY v₀ c).det) :
    {N : G(m, A ⊗[K] MvPolynomial (Fin 2) K; A) //
      N ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[K] c i) ∧ N.hilbIdealLocus = ⊥} :=
  let U := evalBasisMatrix TX TY v₀ c
  let L := matrixChartLinearMap TX TY v₀ c
  let N : chart A (fun i ↦ (1 : A) ⊗ₜ[K] c i) :=
    (chartEquiv A (fun i ↦ (1 : A) ⊗ₜ[K] c i)).symm
      ⟨L, fun i ↦ by
        rw [matrixChartLinearMap_tmul, one_smul, ← evalBasisMatrix_mulVec_single TX TY v₀ c i,
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]⟩
  ⟨N.1, N.2,
    (hilbIdealLocus_eq_bot_iff_forall_mul_mem N.1).2 fun p z hz ↦ by
      rw [toSubmodule_chartEquiv_symm_apply, LinearMap.mem_ker] at hz ⊢
      have hmul : ∀ w : A ⊗[K] MvPolynomial (Fin 2) K,
          L (((1 : A) ⊗ₜ[K] p) * w) = (U⁻¹ * evalMat TX TY p * U).mulVec (L w) := by
        intro w
        induction w using TensorProduct.inductionOn with
        | add w₁ w₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂, Matrix.mulVec_add]
        | tmul a q =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, matrixChartLinearMap_tmul,
            matrixChartLinearMap_tmul, evalVec_mul hcomm, Matrix.mulVec_smul]
          congr 1
          calc U⁻¹.mulVec ((evalMat TX TY p).mulVec (evalVec TX TY v₀ q))
              = (U⁻¹ * evalMat TX TY p * 1).mulVec (evalVec TX TY v₀ q) := by
                rw [Matrix.mul_one, Matrix.mulVec_mulVec]
            _ = (U⁻¹ * evalMat TX TY p * (U * U⁻¹)).mulVec (evalVec TX TY v₀ q) := by
                rw [Matrix.mul_nonsing_inv _ hU]
            _ = (U⁻¹ * evalMat TX TY p * U).mulVec (U⁻¹.mulVec (evalVec TX TY v₀ q)) := by
                rw [← Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rw [hmul z, hz, Matrix.mulVec_zero]⟩

/-- The `K`-algebra homomorphism `HilbChartRing K K[X, Y] m c →ₐ[K] A` classified by a commuting
pair of `m × m` matrices `TX, TY`, vector `v₀`, and basis tuple `c` with invertible basis matrix. -/
noncomputable def hilbChartHomOfMatrices {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (hcomm : TX * TY = TY * TX) (v₀ : Fin m → A)
    (c : Fin m → MvPolynomial (Fin 2) K) (hU : IsUnit (evalBasisMatrix TX TY v₀ c).det) :
    HilbChartRing K (MvPolynomial (Fin 2) K) m c →ₐ[K] A :=
  (hilbChartHomEquiv K (MvPolynomial (Fin 2) K) m c A).symm
    (matrixChartPoint TX TY hcomm v₀ c hU)

/-- Value of `hilbChartHomOfMatrices` on the universal coordinate generator `(p, i)` of
`HilbChartRing K (MvPolynomial (Fin 2) K) m c`. -/
theorem hilbChartHomOfMatrices_apply_mk {A : Type u} [CommRing A] [Algebra K A] {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) A) (hcomm : TX * TY = TY * TX) (v₀ : Fin m → A)
    (c : Fin m → MvPolynomial (Fin 2) K) (hU : IsUnit (evalBasisMatrix TX TY v₀ c).det)
    (p : MvPolynomial (Fin 2) K) (i : Fin m) :
    hilbChartHomOfMatrices TX TY hcomm v₀ c hU
        (hilbChartMk K (MvPolynomial (Fin 2) K) m c (ChartAlgebra.universalLinearMap K c p i)) =
      (evalBasisMatrix TX TY v₀ c)⁻¹.mulVec (evalVec TX TY v₀ p) i := by
  have h1 := chartEquiv_chartHomEquiv_apply_tmul c
    ((hilbChartHomOfMatrices TX TY hcomm v₀ c hU).comp
      (hilbChartMk K (MvPolynomial (Fin 2) K) m c)) p i
  have hpt : (hilbChartHomEquiv K (MvPolynomial (Fin 2) K) m c A
      (hilbChartHomOfMatrices TX TY hcomm v₀ c hU)).1 =
      (matrixChartPoint TX TY hcomm v₀ c hU).1 :=
    congrArg Subtype.val ((hilbChartHomEquiv K (MvPolynomial (Fin 2) K) m c A).apply_symm_apply
      (matrixChartPoint TX TY hcomm v₀ c hU))
  have h2 : chartHomEquiv K c A
      ((hilbChartHomOfMatrices TX TY hcomm v₀ c hU).comp
        (hilbChartMk K (MvPolynomial (Fin 2) K) m c)) =
      ⟨(matrixChartPoint TX TY hcomm v₀ c hU).1, (matrixChartPoint TX TY hcomm v₀ c hU).2.1⟩ := by
    rw [← chart_hilbChartHomEquiv_eq]
    exact Subtype.ext hpt
  rw [← AlgHom.comp_apply, ← h1, h2]
  dsimp only [matrixChartPoint]
  rw [Equiv.apply_symm_apply, matrixChartLinearMap_tmul, one_smul]

/-- Compatibility of `hilbChartHomOfMatrices` with base change along a `K`-algebra homomorphism
`ρ : A →ₐ[K] A'`. -/
theorem comp_hilbChartHomOfMatrices {A A' : Type u} [CommRing A] [CommRing A'] [Algebra K A]
    [Algebra K A'] {m : ℕ} (ρ : A →ₐ[K] A')
    (TX TY : Matrix (Fin m) (Fin m) A) (hcomm : TX * TY = TY * TX) (v₀ : Fin m → A)
    (c : Fin m → MvPolynomial (Fin 2) K) (hU : IsUnit (evalBasisMatrix TX TY v₀ c).det)
    (hcomm' : TX.map ρ * TY.map ρ = TY.map ρ * TX.map ρ)
    (hU' : IsUnit (evalBasisMatrix (TX.map ρ) (TY.map ρ) (ρ ∘ v₀) c).det) :
    ρ.comp (hilbChartHomOfMatrices TX TY hcomm v₀ c hU) =
      hilbChartHomOfMatrices (TX.map ρ) (TY.map ρ) hcomm' (ρ ∘ v₀) c hU' := by
  let U := evalBasisMatrix TX TY v₀ c
  have hUmap : U.map ρ = evalBasisMatrix (TX.map ρ) (TY.map ρ) (ρ ∘ v₀) c :=
    evalBasisMatrix_map ρ TX TY v₀ c
  have hinv : (evalBasisMatrix (TX.map ρ) (TY.map ρ) (ρ ∘ v₀) c)⁻¹ = U⁻¹.map ρ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← hUmap]
    change ρ.toRingHom.mapMatrix U * ρ.toRingHom.mapMatrix U⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv U hU, map_one]
  refine Ideal.Quotient.algHom_ext K <| ChartAlgebra.hom_ext K c fun p i ↦ ?_
  simp only [AlgHom.comp_apply, ← hilbChartMk_eq]
  rw [hilbChartHomOfMatrices_apply_mk, hilbChartHomOfMatrices_apply_mk, hinv,
    ← evalVec_map ρ TX TY v₀ p]
  exact RingHom.map_mulVec ρ.toRingHom U⁻¹ (evalVec TX TY v₀ p) i

/-- A polynomial `p ∈ K[X, Y]` lies in the ideal classified by
`hilbChartHomOfMatrices TX TY hcomm v₀ c hU` if and only if `evalVec TX TY v₀ p = 0`. -/
theorem mem_hilbIdeal_hilbChartHomOfMatrices_iff {m : ℕ}
    (TX TY : Matrix (Fin m) (Fin m) K) (hcomm : TX * TY = TY * TX) (v₀ : Fin m → K)
    (c : Fin m → MvPolynomial (Fin 2) K) (hU : IsUnit (evalBasisMatrix TX TY v₀ c).det)
    (p : MvPolynomial (Fin 2) K) :
    p ∈ ((hilbChartHomEquiv K (MvPolynomial (Fin 2) K) m c K
        (hilbChartHomOfMatrices TX TY hcomm v₀ c hU)).1.hilbIdeal
        (hilbChartHomEquiv K (MvPolynomial (Fin 2) K) m c K
          (hilbChartHomOfMatrices TX TY hcomm v₀ c hU)).2.2).map
        (Algebra.TensorProduct.lid K (MvPolynomial (Fin 2) K)).toRingHom ↔
      evalVec TX TY v₀ p = 0 := by
  let eLid := Algebra.TensorProduct.lid K (MvPolynomial (Fin 2) K)
  have hmem : ∀ I : Ideal (K ⊗[K] MvPolynomial (Fin 2) K),
      p ∈ I.map eLid.toRingHom ↔ (1 : K) ⊗ₜ[K] p ∈ I := fun I ↦ by
    rw [Ideal.mem_map_iff_of_surjective eLid.toRingEquiv.toRingHom eLid.surjective]
    constructor
    · rintro ⟨z, hz, hzp⟩
      have : z = (1 : K) ⊗ₜ[K] p := eLid.injective (hzp.trans (eLid.apply_symm_apply p).symm)
      exact this ▸ hz
    · intro h
      exact ⟨(1 : K) ⊗ₜ[K] p, h, by simp [eLid]⟩
  rw [hmem, mem_hilbIdeal]
  have hpt : (hilbChartHomEquiv K (MvPolynomial (Fin 2) K) m c K
      (hilbChartHomOfMatrices TX TY hcomm v₀ c hU)).1 =
      (matrixChartPoint TX TY hcomm v₀ c hU).1 :=
    congrArg Subtype.val ((hilbChartHomEquiv K (MvPolynomial (Fin 2) K) m c K).apply_symm_apply
      (matrixChartPoint TX TY hcomm v₀ c hU))
  change (1 : K) ⊗ₜ[K] p ∈
    (hilbChartHomEquiv K (MvPolynomial (Fin 2) K) m c K
      (hilbChartHomOfMatrices TX TY hcomm v₀ c hU)).1.toSubmodule ↔ _
  rw [hpt]
  dsimp only [matrixChartPoint]
  rw [toSubmodule_chartEquiv_symm_apply, LinearMap.mem_ker, matrixChartLinearMap_tmul, one_smul]
  constructor
  · intro h
    calc evalVec TX TY v₀ p
        = ((evalBasisMatrix TX TY v₀ c) * (evalBasisMatrix TX TY v₀ c)⁻¹).mulVec
            (evalVec TX TY v₀ p) := by
          rw [Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
      _ = (evalBasisMatrix TX TY v₀ c).mulVec
            ((evalBasisMatrix TX TY v₀ c)⁻¹.mulVec (evalVec TX TY v₀ p)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h, Matrix.mulVec_zero]
  · intro h
    rw [h, Matrix.mulVec_zero]

end CommutingMatrices

/-! ### 2. Smoothness at `m` distinct points of `𝔸²_K` -/

section DistinctPointsSmooth

variable {K : Type u} [Field K]

/-- Evaluation of a bivariate polynomial at a point `(x, y) ∈ K × K`. -/
noncomputable def evalAtPt (pt : K × K) : MvPolynomial (Fin 2) K →ₐ[K] K :=
  MvPolynomial.aeval (Fin.cases pt.1 fun _ ↦ pt.2)

/-- Definitional unfolding of `evalAtPt pt` as
`MvPolynomial.aeval (Fin.cases pt.1 fun _ ↦ pt.2)`. -/
theorem evalAtPt_def (pt : K × K) :
    evalAtPt pt = MvPolynomial.aeval (Fin.cases pt.1 fun _ ↦ pt.2) := by rfl

variable (K) in
private theorem smoothOfRelativeDimension_two_mvPolynomial_fin2 :
    SmoothOfRelativeDimension 2
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 2) K)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [CommRingCat.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  simpa only [Nat.card_fin] using
    Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial K (Fin 2)

variable (K) in
private theorem smoothOfRelativeDimension_pi_hilbChartRing_one (m : ℕ) :
    SmoothOfRelativeDimension (2 * m)
      (Spec.map (CommRingCat.ofHom
        (algebraMap K (HilbChartRing K (Fin m → MvPolynomial (Fin 2) K) m
          (fun i ↦ Pi.single i (1 : MvPolynomial (Fin 2) K)))))) := by
  let P := MvPolynomial (Fin 2) K
  let B : Fin m → Type u := fun _ ↦ P
  let ms : Fin m → ℕ := fun _ ↦ 1
  let cs : ∀ i : Fin m, Fin (ms i) → B i := fun _ _ ↦ (1 : P)
  let ds : Fin m → ℕ := fun _ ↦ 2
  have hsum : ∑ i : Fin m, ms i = m := by simp [ms]
  have hdsum : ∑ i : Fin m, ds i = 2 * m := by simp [ds, mul_comm]
  let eIdx : (Σ i : Fin m, Fin (ms i)) ≃ Fin (∑ i : Fin m, ms i) :=
    { toFun := fun ⟨i, _⟩ ↦ Fin.cast hsum.symm i
      invFun := fun k ↦ ⟨Fin.cast hsum k, 0⟩
      left_inv := fun ⟨i, j⟩ ↦ by fin_cases j; simp
      right_inv := fun k ↦ by simp }
  have hfac : ∀ i : Fin m, SmoothOfRelativeDimension (ds i)
      (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K (B i) (ms i) (cs i))))) := by
    intro i
    have : SmoothOfRelativeDimension 2
        (Spec.map (CommRingCat.ofHom (algebraMap K P))) :=
      smoothOfRelativeDimension_two_mvPolynomial_fin2 K
    exact smoothOfRelativeDimension_spec_of_algEquiv (hilbChartRingOneEquiv K (S := P))
  have hpi := smoothOfRelativeDimension_hilbChartRing_pi m B ms cs ds eIdx hfac
  rw [hdsum] at hpi
  let σ : Fin m ≃ Fin (∑ i : Fin m, ms i) := finCongr hsum.symm
  let eEq : HilbChartRing K (Fin m → P) m (fun i ↦ Pi.single i (1 : P)) ≃ₐ[K]
      HilbChartRing K (Fin m → P) (∑ i : Fin m, ms i)
        (fun k ↦ Pi.single (eIdx.symm k).1 (cs (eIdx.symm k).1 (eIdx.symm k).2)) :=
    (hilbChartRingCongrEquiv K (AlgEquiv.refl (R := K) (A₁ := Fin m → P)) σ
      (fun i ↦ Pi.single i (1 : P))).trans
      (hilbChartRingEqEquiv K (by
        funext k
        simp [σ, eIdx, cs]))
  exact smoothOfRelativeDimension_spec_of_algEquiv eEq

private lemma evalMatrix_isUnit_and_rel {m : ℕ} (c : Fin m → MvPolynomial (Fin 2) K)
    (pts : Fin m → K × K) (L : K ⊗[K] MvPolynomial (Fin 2) K →ₗ[K] Fin m → K)
    (hself : ∀ i : Fin m, L ((1 : K) ⊗ₜ[K] c i) = Pi.single i 1)
    (hker_L : ∀ p : MvPolynomial (Fin 2) K,
      L ((1 : K) ⊗ₜ[K] p) = 0 ↔ ∀ i : Fin m, evalAtPt (pts i) p = 0) :
    IsUnit (Matrix.of fun j i ↦ evalAtPt (pts j) (c i)).det ∧
      ∀ p, (Matrix.of fun j i ↦ evalAtPt (pts j) (c i)).mulVec (L ((1 : K) ⊗ₜ[K] p)) =
        fun j ↦ evalAtPt (pts j) p := by
  let P := MvPolynomial (Fin 2) K
  let M : Matrix (Fin m) (Fin m) K := Matrix.of fun j i ↦ evalAtPt (pts j) (c i)
  have hMinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let p : P := ∑ i, v i • c i
    have hp0 : ∀ j : Fin m, evalAtPt (pts j) p = 0 := fun j ↦ by
      have hj := congrFun hv j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply,
        Pi.zero_apply] at hj
      simpa only [p, map_sum, map_smul, smul_eq_mul, mul_comm] using hj
    have he0 : L ((1 : K) ⊗ₜ[K] p) = 0 := (hker_L p).2 hp0
    have hev : L ((1 : K) ⊗ₜ[K] p) = v := by
      funext k
      simp only [p, TensorProduct.tmul_sum, map_sum, TensorProduct.tmul_smul, map_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hself, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      simp [Finset.sum_ite_eq]
    rw [← hev, he0]
  have hMbij : Function.Bijective M.mulVecLin :=
    ⟨hMinj, LinearMap.injective_iff_surjective.1 hMinj⟩
  let eM := LinearEquiv.ofBijective M.mulVecLin hMbij
  let N : Matrix (Fin m) (Fin m) K := LinearMap.toMatrix' eM.symm.toLinearMap
  have hMN : M * N = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    refine LinearMap.ext fun v ↦ funext fun k ↦ ?_
    change M.mulVecLin (eM.symm v) k = v k
    exact congrFun (eM.apply_symm_apply v) k
  have hMunit : IsUnit M.det := by
    refine isUnit_iff_exists_inv.2 ⟨N.det, ?_⟩
    rw [← Matrix.det_mul, hMN, Matrix.det_one]
  refine ⟨hMunit, fun p ↦ ?_⟩
  let q : P := p - ∑ i, (L ((1 : K) ⊗ₜ[K] p) i) • c i
  have hq0 : L ((1 : K) ⊗ₜ[K] q) = 0 := by
    rw [TensorProduct.tmul_sub, map_sub, TensorProduct.tmul_sum, map_sum]
    funext k
    simp only [Pi.sub_apply, Finset.sum_apply, TensorProduct.tmul_smul, map_smul,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hself, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq]
  have hqp := (hker_L q).1 hq0
  funext j
  have hj := hqp j
  simp only [q, map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] at hj
  rw [hj]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm]

private lemma ker_chartEquiv_tmul_iff {S : Type u} [CommRing S] [Algebra K S] {m : ℕ}
    (c : Fin m → S) (ev : HilbChartRing K S m c →ₐ[K] K) (s : S) :
    (chartEquiv K (fun i ↦ (1 : K) ⊗ₜ[K] c i)
      ⟨(hilbChartHomEquiv K S m c K ev).1, (hilbChartHomEquiv K S m c K ev).2.1⟩).1
        ((1 : K) ⊗ₜ[K] s) = 0 ↔
      s ∈ ((hilbChartHomEquiv K S m c K ev).1.hilbIdeal
        (hilbChartHomEquiv K S m c K ev).2.2).map
        (Algebra.TensorProduct.lid K S).toRingHom := by
  let eLid := Algebra.TensorProduct.lid K S
  have hmem : s ∈ ((hilbChartHomEquiv K S m c K ev).1.hilbIdeal
        (hilbChartHomEquiv K S m c K ev).2.2).map eLid.toRingHom ↔
      (1 : K) ⊗ₜ[K] s ∈ (hilbChartHomEquiv K S m c K ev).1.toSubmodule := by
    rw [Ideal.mem_map_iff_of_surjective eLid.toRingEquiv.toRingHom eLid.surjective]
    constructor
    · rintro ⟨z, hz, hzs⟩
      have hz' : z = (1 : K) ⊗ₜ[K] s := eLid.injective (hzs.trans (eLid.apply_symm_apply s).symm)
      rw [← mem_hilbIdeal, ← hz']
      exact hz
    · intro h
      exact ⟨(1 : K) ⊗ₜ[K] s, (mem_hilbIdeal _ _).2 h, by simp [eLid]⟩
  rw [hmem, ← ker_chartEquiv_apply _ ⟨(hilbChartHomEquiv K S m c K ev).1,
    (hilbChartHomEquiv K S m c K ev).2.1⟩, LinearMap.mem_ker]

private lemma hilbChartHomEquiv_symm_apply_universal {S : Type u} [CommRing S] [Algebra K S]
    {m : ℕ} (c : Fin m → S)
    (N : {N : G(m, K ⊗[K] S; K) //
      N ∈ chart K (fun i ↦ (1 : K) ⊗ₜ[K] c i) ∧ N.hilbIdealLocus = ⊥})
    (L : K ⊗[K] S →ₗ[K] Fin m → K)
    (hL : ∀ i, L ((1 : K) ⊗ₜ[K] c i) = Pi.single i 1)
    (hN : (⟨N.1, N.2.1⟩ : chart K (fun i ↦ (1 : K) ⊗ₜ[K] c i)) =
      (chartEquiv K (fun i ↦ (1 : K) ⊗ₜ[K] c i)).symm ⟨L, hL⟩)
    (s : S) (i : Fin m) :
    (hilbChartHomEquiv K S m c K).symm N
      (hilbChartMk K S m c (ChartAlgebra.universalLinearMap K c s i)) = L ((1 : K) ⊗ₜ[K] s) i := by
  let ev := (hilbChartHomEquiv K S m c K).symm N
  have h1 := chartEquiv_chartHomEquiv_apply_tmul c (ev.comp (hilbChartMk K S m c)) s i
  have h2 : chartHomEquiv K c K (ev.comp (hilbChartMk K S m c)) =
      (chartEquiv K (fun i ↦ (1 : K) ⊗ₜ[K] c i)).symm ⟨L, hL⟩ := by
    rw [← chart_hilbChartHomEquiv_eq]
    have hpt : (hilbChartHomEquiv K S m c K ev).1 = N.1 :=
      congrArg Subtype.val ((hilbChartHomEquiv K S m c K).apply_symm_apply N)
    have hsub : (⟨(hilbChartHomEquiv K S m c K ev).1,
        (hilbChartHomEquiv K S m c K ev).2.1⟩ : chart K (fun i ↦ (1 : K) ⊗ₜ[K] c i)) =
        ⟨N.1, N.2.1⟩ := Subtype.ext hpt
    exact hsub.trans hN
  change (ev.comp (hilbChartMk K S m c)) (ChartAlgebra.universalLinearMap K c s i) = _
  rw [← h1, h2]
  simp

private lemma exists_product_lift_of_distinctPoints {m : ℕ} (c : Fin m → MvPolynomial (Fin 2) K)
    (ev : HilbChartRing K (MvPolynomial (Fin 2) K) m c →ₐ[K] K) (pts : Fin m → K × K)
    (hker : ∀ p : MvPolynomial (Fin 2) K,
      p ∈ ((hilbChartHomEquiv K (MvPolynomial (Fin 2) K) m c K ev).1.hilbIdeal
        (hilbChartHomEquiv K (MvPolynomial (Fin 2) K) m c K ev).2.2).map
        (Algebra.TensorProduct.lid K (MvPolynomial (Fin 2) K)).toRingHom ↔
        ∀ i : Fin m, evalAtPt (pts i) p = 0) :
    let P := MvPolynomial (Fin 2) K
    let B := Fin m → P
    let φ : P →ₐ[K] B := AlgHom.pi fun _ ↦ AlgHom.id K P
    let cPi : Fin m → B := fun i ↦ Pi.single i (1 : P)
    ∃ (evB : HilbChartRing K B m (φ ∘ c) →ₐ[K] K) (evPi : HilbChartRing K B m cPi →ₐ[K] K),
      evB.comp (hilbChartRingMap K φ c) = ev ∧
      hilbChartι K B m (φ ∘ c) (AlgHom.kernelPoint evB) =
        hilbChartι K B m cPi (AlgHom.kernelPoint evPi) := by
  let P := MvPolynomial (Fin 2) K
  let B := Fin m → P
  let φ : P →ₐ[K] B := AlgHom.pi fun _ ↦ AlgHom.id K P
  let cPi : Fin m → B := fun i ↦ Pi.single i (1 : P)
  let M : Matrix (Fin m) (Fin m) K := Matrix.of fun j i ↦ evalAtPt (pts j) (c i)
  let eP : K ⊗[K] P →ₗ[K] Fin m → K :=
    (chartEquiv K (fun i ↦ (1 : K) ⊗ₜ[K] c i)
      ⟨(hilbChartHomEquiv K P m c K ev).1, (hilbChartHomEquiv K P m c K ev).2.1⟩).1
  have heP_self : ∀ i, eP ((1 : K) ⊗ₜ[K] c i) = Pi.single i 1 := fun i ↦
    chartEquiv_apply_apply_self (fun j ↦ (1 : K) ⊗ₜ[K] c j)
      ⟨(hilbChartHomEquiv K P m c K ev).1, (hilbChartHomEquiv K P m c K ev).2.1⟩ i
  have heP_ker : ∀ p : P, eP ((1 : K) ⊗ₜ[K] p) = 0 ↔ ∀ i : Fin m, evalAtPt (pts i) p = 0 :=
    fun p ↦ (ker_chartEquiv_tmul_iff c ev p).trans (hker p)
  obtain ⟨hMunit, hMrel⟩ := evalMatrix_isUnit_and_rel c pts eP heP_self heP_ker
  let evalB : B →ₐ[K] (Fin m → K) :=
    AlgHom.pi fun i ↦ (evalAtPt (pts i)).comp (Pi.evalAlgHom K _ i)
  let evalB_ten : K ⊗[K] B →ₐ[K] (Fin m → K) :=
    Algebra.TensorProduct.lift (Algebra.ofId K (Fin m → K)) evalB fun _ _ ↦ Commute.all _ _
  have hevalB_tmul : ∀ b : B, ∀ j : Fin m, evalB_ten ((1 : K) ⊗ₜ[K] b) j = evalAtPt (pts j) (b j) :=
    fun b j ↦ by simp [evalB_ten, evalB]; rfl
  have hevalB_cPi : ∀ i : Fin m, evalB_ten.toLinearMap ((1 : K) ⊗ₜ[K] cPi i) = Pi.single i 1 := by
    intro i
    funext j
    change evalB_ten ((1 : K) ⊗ₜ[K] cPi i) j = Pi.single (M := fun _ ↦ K) i (1 : K) j
    rw [hevalB_tmul]
    by_cases h : j = i
    · subst h; simp [cPi]
    · simp [cPi, h]
  let NPi_chart : chart K (fun i ↦ (1 : K) ⊗ₜ[K] cPi i) :=
    (chartEquiv K (fun i ↦ (1 : K) ⊗ₜ[K] cPi i)).symm ⟨evalB_ten.toLinearMap, hevalB_cPi⟩
  let NPi : {N : G(m, K ⊗[K] B; K) //
      N ∈ chart K (fun i ↦ (1 : K) ⊗ₜ[K] cPi i) ∧ N.hilbIdealLocus = ⊥} :=
    ⟨NPi_chart.1, NPi_chart.2, (hilbIdealLocus_eq_bot_iff NPi_chart.1).2
      ⟨RingHom.ker evalB_ten.toRingHom, by
        ext z
        rw [toSubmodule_chartEquiv_symm_apply, LinearMap.mem_ker, Submodule.restrictScalars_mem,
          RingHom.mem_ker]
        rfl⟩⟩
  let evPi : HilbChartRing K B m cPi →ₐ[K] K := (hilbChartHomEquiv K B m cPi K).symm NPi
  let eB_c : K ⊗[K] B →ₗ[K] Fin m → K := M⁻¹.mulVecLin ∘ₗ evalB_ten.toLinearMap
  have heB_c : ∀ i : Fin m, eB_c ((1 : K) ⊗ₜ[K] (φ ∘ c) i) = Pi.single i 1 := fun i ↦ by
    change M⁻¹.mulVec (evalB_ten ((1 : K) ⊗ₜ[K] φ (c i))) = Pi.single i 1
    have harg : evalB_ten ((1 : K) ⊗ₜ[K] φ (c i)) = M.mulVec (Pi.single i 1) := by
      funext j
      rw [hevalB_tmul]
      have hφ : φ (c i) j = c i := rfl
      rw [hφ]
      simp [M, Matrix.mulVec_single]
    rw [harg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMunit, Matrix.one_mulVec]
  let NB_chart : chart K (fun i ↦ (1 : K) ⊗ₜ[K] (φ ∘ c) i) :=
    (chartEquiv K (fun i ↦ (1 : K) ⊗ₜ[K] (φ ∘ c) i)).symm ⟨eB_c, heB_c⟩
  have hker_eq : LinearMap.ker eB_c = LinearMap.ker evalB_ten.toLinearMap := by
    ext z
    simp only [LinearMap.mem_ker, eB_c, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      AlgHom.toLinearMap_apply]
    constructor
    · intro h
      calc evalB_ten z = (M * M⁻¹).mulVec (evalB_ten z) := by
            rw [Matrix.mul_nonsing_inv M hMunit, Matrix.one_mulVec]
        _ = M.mulVec (M⁻¹.mulVec (evalB_ten z)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h, Matrix.mulVec_zero]
    · intro h
      rw [h, Matrix.mulVec_zero]
  have hNB_eq_NPi : NB_chart.1 = NPi.1 := by
    ext z
    dsimp only [NB_chart, NPi, NPi_chart]
    rw [toSubmodule_chartEquiv_symm_apply, toSubmodule_chartEquiv_symm_apply, hker_eq]
  let NB : {N : G(m, K ⊗[K] B; K) //
      N ∈ chart K (fun i ↦ (1 : K) ⊗ₜ[K] (φ ∘ c) i) ∧ N.hilbIdealLocus = ⊥} :=
    ⟨NB_chart.1, NB_chart.2, hNB_eq_NPi ▸ NPi.2.2⟩
  let evB : HilbChartRing K B m (φ ∘ c) →ₐ[K] K := (hilbChartHomEquiv K B m (φ ∘ c) K).symm NB
  have hptB : (hilbChartHomEquiv K B m (φ ∘ c) K evB).1 = NB.1 :=
    congrArg Subtype.val ((hilbChartHomEquiv K B m (φ ∘ c) K).apply_symm_apply NB)
  have hptPi : (hilbChartHomEquiv K B m cPi K evPi).1 = NPi.1 :=
    congrArg Subtype.val ((hilbChartHomEquiv K B m cPi K).apply_symm_apply NPi)
  refine ⟨evB, evPi, ?_, ?_⟩
  · refine Ideal.Quotient.algHom_ext K <| ChartAlgebra.hom_ext K c fun p i ↦ ?_
    simp only [AlgHom.comp_apply, ← hilbChartMk_eq, hilbChartRingMap_apply_universalLinearMap]
    have hev_lhs : evB (hilbChartMk K B m (φ ∘ c)
        (ChartAlgebra.universalLinearMap K (φ ∘ c) (φ p) i)) =
        eB_c ((1 : K) ⊗ₜ[K] φ p) i :=
      hilbChartHomEquiv_symm_apply_universal (φ ∘ c) NB eB_c heB_c rfl (φ p) i
    have h3 := chartEquiv_chartHomEquiv_apply_tmul c (ev.comp (hilbChartMk K P m c)) p i
    have hev_rhs : ev (hilbChartMk K P m c (ChartAlgebra.universalLinearMap K c p i)) =
        eP ((1 : K) ⊗ₜ[K] p) i := by
      change (ev.comp (hilbChartMk K P m c)) (ChartAlgebra.universalLinearMap K c p i) = _
      rw [← h3, ← chart_hilbChartHomEquiv_eq]
    rw [hev_lhs, hev_rhs]
    change M⁻¹.mulVec (evalB_ten ((1 : K) ⊗ₜ[K] φ p)) i = eP ((1 : K) ⊗ₜ[K] p) i
    have harg : evalB_ten ((1 : K) ⊗ₜ[K] φ p) = M.mulVec (eP ((1 : K) ⊗ₜ[K] p)) := by
      rw [hMrel p]
      funext j
      rw [hevalB_tmul]
      rfl
    rw [harg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMunit, Matrix.one_mulVec]
  · have h1 := specMap_comp_hilbChartι (R := K) (S := B) (k := m) (φ ∘ c) evB
    have h2 := specMap_comp_hilbChartι (R := K) (S := B) (k := m) cPi evPi
    have hsame : (⟨(hilbChartHomEquiv K B m (φ ∘ c) K evB).1,
        (hilbChartHomEquiv K B m (φ ∘ c) K evB).2.2⟩ :
        {N : G(m, K ⊗[K] B; K) // N.hilbIdealLocus = ⊥}) =
        ⟨(hilbChartHomEquiv K B m cPi K evPi).1,
         (hilbChartHomEquiv K B m cPi K evPi).2.2⟩ :=
      Subtype.ext (hptB.trans (hNB_eq_NPi.trans hptPi.symm))
    have hmap_eq : Spec.map (CommRingCat.ofHom (evB : HilbChartRing K B m (φ ∘ c) →+* K)) ≫
        hilbChartι K B m (φ ∘ c) =
      Spec.map (CommRingCat.ofHom (evPi : HilbChartRing K B m cPi →+* K)) ≫
        hilbChartι K B m cPi := by
      rw [h1, h2, hsame]
    have hpt_eq := congrArg
      (fun f : Spec (.of K) ⟶ hilbScheme K B m ↦ f (IsLocalRing.closedPoint K)) hmap_eq
    have hevB_pt : Spec.map (CommRingCat.ofHom (evB : HilbChartRing K B m (φ ∘ c) →+* K))
        (IsLocalRing.closedPoint K) = AlgHom.kernelPoint evB := by
      apply PrimeSpectrum.ext
      rw [AlgHom.kernelPoint_asIdeal]
      ext x
      change evB x ∈ IsLocalRing.maximalIdeal K ↔ evB x = 0
      rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    have hevPi_pt : Spec.map (CommRingCat.ofHom (evPi : HilbChartRing K B m cPi →+* K))
        (IsLocalRing.closedPoint K) = AlgHom.kernelPoint evPi := by
      apply PrimeSpectrum.ext
      rw [AlgHom.kernelPoint_asIdeal]
      ext x
      change evPi x ∈ IsLocalRing.maximalIdeal K ↔ evPi x = 0
      rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    rw [← hevB_pt, ← hevPi_pt]
    exact hpt_eq

/-- Over a perfect field `K`, any `K`-point `ev` of `Spec (HilbChartRing K K[X, Y] m c)` whose
classified ideal in `K[X, Y]` is the vanishing ideal of `m` points `pts : Fin m → K × K` belongs to
`smoothDimLocus` of relative dimension `2 * m`. -/
theorem mem_smoothDimLocus_of_distinctPoints [PerfectField K]
    {m : ℕ} (c : Fin m → MvPolynomial (Fin 2) K)
    (ev : HilbChartRing K (MvPolynomial (Fin 2) K) m c →ₐ[K] K)
    (pts : Fin m → K × K)
    (hker : ∀ p : MvPolynomial (Fin 2) K,
      p ∈ ((hilbChartHomEquiv K (MvPolynomial (Fin 2) K) m c K ev).1.hilbIdeal
        (hilbChartHomEquiv K (MvPolynomial (Fin 2) K) m c K ev).2.2).map
        (Algebra.TensorProduct.lid K (MvPolynomial (Fin 2) K)).toRingHom ↔
        ∀ i : Fin m, evalAtPt (pts i) p = 0) :
    AlgHom.kernelPoint ev ∈
      smoothDimLocus (Spec.map (CommRingCat.ofHom
        (algebraMap K (HilbChartRing K (MvPolynomial (Fin 2) K) m c)))) (2 * m) := by
  let P := MvPolynomial (Fin 2) K
  let B := Fin m → P
  let φ : P →ₐ[K] B := AlgHom.pi fun _ ↦ AlgHom.id K P
  let cPi : Fin m → B := fun i ↦ Pi.single i (1 : P)
  have hφ_et : φ.toRingHom.Etale := by
    change (algebraMap P B).Etale
    rw [RingHom.etale_algebraMap]
    infer_instance
  have hmap_et : (hilbChartRingMap K φ c).toRingHom.Etale :=
    etale_hilbChartRingMap K φ hφ_et c
  let g : Spec (.of (HilbChartRing K B m (φ ∘ c))) ⟶ Spec (.of (HilbChartRing K P m c)) :=
    Spec.map (CommRingCat.ofHom (hilbChartRingMap K φ c).toRingHom)
  have hg_et : Etale g :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 hmap_et
  obtain ⟨evB, evPi, hevB_comp, hchart_eq⟩ :=
    exists_product_lift_of_distinctPoints c ev pts hker
  let Wpi : (Spec (.of (HilbChartRing K B m (φ ∘ c)))).Opens :=
    (hilbChartι K B m (φ ∘ c)) ⁻¹ᵁ (hilbChartι K B m cPi).opensRange
  have hevB_mem : AlgHom.kernelPoint evB ∈ Wpi := by
    change hilbChartι K B m (φ ∘ c) (AlgHom.kernelPoint evB) ∈ Set.range (hilbChartι K B m cPi)
    rw [hchart_eq]
    exact ⟨AlgHom.kernelPoint evPi, rfl⟩
  let jPi : (Wpi : Scheme.{u}) ⟶ Spec (.of (HilbChartRing K B m cPi)) :=
    IsOpenImmersion.lift (hilbChartι K B m cPi) (Wpi.ι ≫ hilbChartι K B m (φ ∘ c)) (by
      rintro _ ⟨w, rfl⟩
      exact w.2)
  have hjPi_fac : jPi ≫ hilbChartι K B m cPi = Wpi.ι ≫ hilbChartι K B m (φ ∘ c) :=
    IsOpenImmersion.lift_fac _ _ _
  have hjPi_open : IsOpenImmersion jPi := by
    have : IsOpenImmersion (jPi ≫ hilbChartι K B m cPi) := by
      rw [hjPi_fac]; infer_instance
    exact IsOpenImmersion.of_comp jPi (hilbChartι K B m cPi)
  have hpi_sm : SmoothOfRelativeDimension (2 * m)
      (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K B m cPi)))) :=
    smoothOfRelativeDimension_pi_hilbChartRing_one K m
  have hg_base : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m c))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K B m (φ ∘ c)))) := by
    dsimp only [g]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext r
    exact (hilbChartRingMap K φ c).commutes r
  have hWpi_base : (Wpi.ι ≫ g) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m c))) =
      jPi ≫ Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K B m cPi))) := by
    rw [Category.assoc, hg_base, ← hilbChartι_comp_hilbToSpec (φ ∘ c),
      ← hilbChartι_comp_hilbToSpec cPi, ← Category.assoc Wpi.ι, ← hjPi_fac, Category.assoc]
  have hWpi_sm : SmoothOfRelativeDimension (2 * m)
      ((Wpi.ι ≫ g) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m c)))) := by
    rw [hWpi_base]
    have h0 : SmoothOfRelativeDimension (0 + 2 * m)
        (jPi ≫ Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K B m cPi)))) :=
      inferInstance
    simpa only [zero_add] using h0
  have hftP : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m c)))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 inferInstance)
  have him_sm := smoothOfRelativeDimension_image_of_etale (d := 2 * m) (Wpi.ι ≫ g)
    (Spec.map (CommRingCat.ofHom (algebraMap K (HilbChartRing K P m c))))
  refine (mem_smoothDimLocus_iff _ (2 * m)).2
    ⟨⟨Set.range (Wpi.ι ≫ g), (Wpi.ι ≫ g).isOpenMap.isOpen_range⟩, ?_, him_sm⟩
  refine ⟨⟨AlgHom.kernelPoint evB, hevB_mem⟩, ?_⟩
  apply PrimeSpectrum.ext
  rw [AlgHom.kernelPoint_asIdeal]
  ext x
  change hilbChartRingMap K φ c x ∈ (AlgHom.kernelPoint evB).asIdeal ↔ ev x = 0
  rw [AlgHom.kernelPoint_asIdeal, RingHom.mem_ker]
  change evB (hilbChartRingMap K φ c x) = 0 ↔ ev x = 0
  rw [← AlgHom.comp_apply, hevB_comp]

end DistinctPointsSmooth

end TauCeti.AlgebraicGeometry
