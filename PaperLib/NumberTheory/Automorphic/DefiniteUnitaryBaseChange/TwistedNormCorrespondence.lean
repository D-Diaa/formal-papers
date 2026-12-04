/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.KottwitzSignProduct
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.StableConjugacyUnitary
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedOrbitalTransfer
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedTransferFactor

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twisted Norm Correspondence, Stable Conjugacy, Galois Cohomology, and Kottwitz Hasse Principle

Canonical theory of the unitary twisted norm correspondence, regular semisimple matching, cyclic
$\mathbb{Z}/2\mathbb{Z}$ Tate cohomology, adelic norm-fiber decomposition, and Kottwitz Hasse
principle for $(\mathrm{Res}_{E/F}\mathrm{GL}_n, \theta_J)$ and $\mathrm{U}(J)$ under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References
* R. E. Kottwitz, Duke Math. J. **49** (1982), 785–806; Math. Ann. **275** (1986), 365–399.
* R. E. Kottwitz and D. Shelstad, Astérisque **255** (1999), §3.
* J.-P. Labesse, Astérisque **257** (1999); `[L.IV.A]` §§2–3 (2011), 429–470.
* J. D. Rogawski, Ann. of Math. Stud. **123** (1990), Ch. 3.
-/

public noncomputable section
open PaperLib.AutomorphicForm Complex Matrix Polynomial
open scoped BigOperators MatrixGroups
namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Unitary Twisted Norm Map $N_J(g) = g \theta_J(g)^{-1}$ and $\theta$-Conjugacy Descent -/

section UnitaryTwistedNormAndDescent
variable {n : ℕ} {R : Type*} [CommRing R]
private lemma isSigmaHermitian_val_eq {σ : R ≃+* R} {M : Matrix (Fin n) (Fin n) R}
    (hM : IsSigmaHermitian σ M) : (M.map σ)ᵀ = M :=
  Matrix.ext fun i j ↦ isSigmaHermitian_iff_apply.mp hM i j
private lemma diag_isSigmaHermitian_val_eq {σ : R ≃+* R} {j : Fin n → Rˣ}
    (hj : ∀ i, σ (j i : R) = (j i : R)) : ((diagonalGL j).val.map σ)ᵀ = (diagonalGL j).val :=
  isSigmaHermitian_val_eq (by rw [coe_diagonalGL, isSigmaHermitian_diagonal_iff]; exact hj)
private lemma inv_diagonalGL_tnc (d : Fin n → Rˣ) :
    (diagonalGL d)⁻¹ = diagonalGL (fun i ↦ (d i)⁻¹) :=
  inv_eq_of_mul_eq_one_right <| Units.ext <| Matrix.ext fun i j ↦ by
    rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
    by_cases h : i = j <;> simp [h]
private lemma diagonalGL_mul_tnc (a b : Fin n → Rˣ) :
    diagonalGL a * diagonalGL b = diagonalGL (fun i ↦ a i * b i) :=
  Units.ext <| Matrix.ext fun i j ↦ by
    rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
    by_cases h : i = j <;> simp [h]
/-- **Unitary twisted cocycle norm** $N_J^-(g) = g \theta_J(g)^{-1} \in \mathrm{GL}_n(R)$. -/
@[expose] def unitaryCocycleNorm (σ : R ≃+* R) (J g : GL (Fin n) R) : GL (Fin n) R :=
  g * (twistedAut σ J g)⁻¹
theorem coe_unitaryCocycleNorm (σ : R ≃+* R) (J g : GL (Fin n) R) :
    (unitaryCocycleNorm σ J g : Matrix (Fin n) (Fin n) R) =
      g.val * J.val * (g.val.map σ)ᵀ * (J⁻¹ : GL (Fin n) R).val := by
  rw [unitaryCocycleNorm, Units.val_mul, coe_inv_twistedAut]; simp only [Matrix.mul_assoc]
/-- **Unitary kernel and coset-fiber laws**: $N_J^-(g) = 1 \iff g \in \mathrm{U}(J)$. -/
theorem unitaryCocycleNorm_eq_one_iff {σ : R ≃+* R} {J g : GL (Fin n) R} :
    unitaryCocycleNorm σ J g = 1 ↔ g ∈ hermitianUnitarySubgroup σ J := by
  rw [unitaryCocycleNorm, mul_inv_eq_one, eq_comm, mem_hermitianUnitarySubgroup_iff,
    ← twistedAut_eq_self_iff]
theorem unitaryCocycleNorm_eq_iff {σ : R ≃+* R} {J g₁ g₂ : GL (Fin n) R} :
    unitaryCocycleNorm σ J g₁ = unitaryCocycleNorm σ J g₂ ↔
      g₂⁻¹ * g₁ ∈ hermitianUnitarySubgroup σ J := by
  rw [unitaryCocycleNorm, unitaryCocycleNorm, ← unitaryCocycleNorm_eq_one_iff, unitaryCocycleNorm,
    map_mul, map_inv, _root_.mul_inv_rev, inv_inv]
  exact ⟨fun h ↦ by simpa [mul_assoc] using congrArg (fun x ↦ g₂⁻¹ * x * twistedAut σ J g₂) h,
    fun h ↦ by simpa [mul_assoc] using congrArg (fun x ↦ g₂ * x * (twistedAut σ J g₂)⁻¹) h⟩
/-- Unit, $\theta_J$-covariance, right $\mathrm{U}(J)$-invariance, and unitary conjugation laws. -/
theorem unitaryCocycleNorm_mul_laws (σ : R ≃+* R) (J h g : GL (Fin n) R) :
    unitaryCocycleNorm σ J 1 = 1 ∧
      unitaryCocycleNorm σ J (h * g) = twistedConj σ J h (unitaryCocycleNorm σ J g) ∧
      (∀ u ∈ hermitianUnitarySubgroup σ J,
        unitaryCocycleNorm σ J (g * u) = unitaryCocycleNorm σ J g ∧
          unitaryCocycleNorm σ J (u * g * u⁻¹) = u * unitaryCocycleNorm σ J g * u⁻¹ ∧
          (unitaryCocycleNorm σ J (u * g * u⁻¹)).val.charpoly =
            (unitaryCocycleNorm σ J g).val.charpoly) := by
  have hcov (a b : GL (Fin n) R) : unitaryCocycleNorm σ J (a * b) =
      twistedConj σ J a (unitaryCocycleNorm σ J b) := by
    rw [unitaryCocycleNorm, unitaryCocycleNorm, twistedConj_eq, map_mul, _root_.mul_inv_rev]
    simp only [mul_assoc]
  have hrinv (a : GL (Fin n) R) {u : GL (Fin n) R} (hu : u ∈ hermitianUnitarySubgroup σ J) :
      unitaryCocycleNorm σ J (a * u) = unitaryCocycleNorm σ J a :=
    unitaryCocycleNorm_eq_iff.mpr (by simpa [mul_assoc] using hu)
  refine ⟨by rw [unitaryCocycleNorm, map_one, inv_one, mul_one], hcov h g, fun u hu ↦ ?_⟩
  have hconj : unitaryCocycleNorm σ J (u * g * u⁻¹) = u * unitaryCocycleNorm σ J g * u⁻¹ := by
    rw [hrinv (u * g) (Subgroup.inv_mem _ hu), hcov u g, twistedConj_eq,
      twistedAut_eq_self_iff.mpr (mem_hermitianUnitarySubgroup_iff.mp hu)]
  exact ⟨hrinv g hu, hconj, by rw [hconj, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]⟩
/-- **1-cocycle annihilation** $\mathcal{N}_J(N_J^-(g)) = 1$ and **determinant norm laws**. -/
theorem kottwitzNorm_unitaryCocycleNorm {σ : R ≃+* R} (hσ : Function.Involutive σ)
    {J : GL (Fin n) R} (hJ : IsSigmaHermitian σ J.val) (g : GL (Fin n) R) :
    kottwitzNorm σ J (unitaryCocycleNorm σ J g) = 1 := by
  rw [kottwitzNorm_eq, unitaryCocycleNorm, map_mul, map_inv,
    twistedAut_involutive hσ (isSigmaHermitian_val_eq hJ) g]; group
theorem det_unitaryCocycleNorm_and_kottwitzNorm (σ : R ≃+* R) (J g : GL (Fin n) R) :
    (unitaryCocycleNorm σ J g).val.det = g.val.det * σ g.val.det ∧
      (kottwitzNorm σ J g).val.det * σ g.val.det = g.val.det := by
  have hmap (M : Matrix (Fin n) (Fin n) R) : (M.map σ).det = σ M.det :=
    (RingHom.map_det σ.toRingHom M).symm
  have hJJ : J.val.det * (J⁻¹ : GL (Fin n) R).val.det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have hgg : σ (g⁻¹ : GL (Fin n) R).val.det * σ g.val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, Units.inv_mul, Matrix.det_one, map_one]
  refine ⟨by rw [coe_unitaryCocycleNorm, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, hmap]; linear_combination (g.val.det * σ g.val.det) * hJJ,
    by rw [kottwitzNorm_eq, Units.val_mul, Matrix.det_mul, coe_twistedAut, Matrix.det_mul,
        Matrix.det_mul, Matrix.det_transpose, hmap]
       linear_combination g.val.det * (σ (g⁻¹ : GL (Fin n) R).val.det * σ g.val.det) * hJJ +
         g.val.det * hgg⟩
/-- Bridge between `hermitianUnitarySubgroup`/`unitaryCocycleNorm` and
`sigmaUnitaryGroup`/`transportCocycle`. -/
theorem hermitianUnitary_and_cocycle_bridge (σ : R ≃+* R) (J g : GL (Fin n) R) :
    hermitianUnitarySubgroup σ J = sigmaUnitaryGroup σ J⁻¹ ∧
      unitaryCocycleNorm σ J⁻¹ g⁻¹ = transportCocycle σ J g := by
  refine ⟨Subgroup.ext fun _ ↦ by
      rw [mem_hermitianUnitarySubgroup_iff, mem_sigmaUnitaryGroup_iff_leftForm, inv_inv],
    inv_injective <| mul_left_cancel <| (Units.ext <| by
      rw [Units.val_mul, unitaryCocycleNorm, _root_.mul_inv_rev, inv_inv, map_inv, inv_inv,
        Units.val_mul, coe_inv_twistedAut, inv_inv, coe_transportHermitianForm]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc J.val (J⁻¹ : GL (Fin n) R).val, Units.mul_inv, Matrix.one_mul]).trans
      (mul_inv_transportCocycle_eq_transportHermitianForm σ J g).symm⟩
/-- **$\theta_J$-conjugacy relation** on $\mathrm{GL}_n(R)$. -/
@[expose] def IsThetaConj (σ : R ≃+* R) (J g₁ g₂ : GL (Fin n) R) : Prop :=
  ∃ h : GL (Fin n) R, twistedConj σ J h g₁ = g₂
/-- **Ordinary $\mathrm{GL}_n(R)$-conjugacy relation**. -/
@[expose] def IsGLConj (g₁ g₂ : GL (Fin n) R) : Prop := ∃ h : GL (Fin n) R, h * g₁ * h⁻¹ = g₂
/-- Setoid of $\theta_J$-conjugacy classes on $\mathrm{GL}_n(R)$. -/
@[expose] def thetaConjSetoid (σ : R ≃+* R) (J : GL (Fin n) R) : Setoid (GL (Fin n) R) :=
  ⟨IsThetaConj σ J, ⟨fun g ↦ ⟨1, twistedConj_one_left σ J g⟩,
    fun ⟨h, hh⟩ ↦ ⟨h⁻¹, by rw [← hh, ← twistedConj_mul_left, inv_mul_cancel, twistedConj_one_left]⟩,
    fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₂ * h₁, by rw [twistedConj_mul_left, hh₁, hh₂]⟩⟩⟩
/-- Setoid of ordinary conjugacy classes on $\mathrm{GL}_n(R)$. -/
@[expose] def glConjSetoid : Setoid (GL (Fin n) R) :=
  ⟨IsGLConj, ⟨fun _ ↦ ⟨1, by simp⟩, fun ⟨h, hh⟩ ↦ ⟨h⁻¹, by rw [← hh]; simp [mul_assoc]⟩,
    fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦
      ⟨h₂ * h₁, by rw [← hh₂, ← hh₁]; simp [_root_.mul_inv_rev, mul_assoc]⟩⟩⟩
theorem IsThetaConj.kottwitzNorm_isGLConj {σ : R ≃+* R} (hσ : Function.Involutive σ)
    {J : GL (Fin n) R} (hJ : IsSigmaHermitian σ J.val) {g₁ g₂ : GL (Fin n) R}
    (h : IsThetaConj σ J g₁ g₂) : IsGLConj (kottwitzNorm σ J g₁) (kottwitzNorm σ J g₂) := by
  rcases h with ⟨u, rfl⟩
  exact ⟨u, (kottwitzNorm_twistedConj hσ (isSigmaHermitian_val_eq hJ) u g₁).symm⟩
/-- Quotient norm map descending $\theta_J$-conjugacy classes to $\mathrm{GL}_n$-conjugacy. -/
def thetaConjNormDescend {σ : R ≃+* R} (hσ : Function.Involutive σ)
    {J : GL (Fin n) R} (hJ : IsSigmaHermitian σ J.val) :
    Quotient (thetaConjSetoid σ J) → Quotient (glConjSetoid (n := n) (R := R)) :=
  Quotient.lift (fun g ↦ Quotient.mk (glConjSetoid (n := n) (R := R)) (kottwitzNorm σ J g))
    (fun _ _ h ↦ Quotient.sound (h.kottwitzNorm_isGLConj hσ hJ))
/-- Characteristic polynomial of $\mathcal{N}_J(g)$ descended to $\theta_J$-conjugacy classes. -/
def thetaConjNormCharpoly {σ : R ≃+* R} (hσ : Function.Involutive σ)
    {J : GL (Fin n) R} (hJ : IsSigmaHermitian σ J.val) :
    Quotient (thetaConjSetoid σ J) → R[X] :=
  Quotient.lift (fun g ↦ (kottwitzNorm σ J g).val.charpoly) fun _ _ ⟨h, hh⟩ ↦ by
    subst hh; rw [← normMatrix_eq, ← normMatrix_eq,
      charpoly_normMatrix_twistedConj hσ (isSigmaHermitian_val_eq hJ) h]
/-- **Twisted centralizer subgroup** $Z^\theta_{\mathrm{GL}_n(R)}(\delta)$. -/
@[expose] def thetaCentralizer (σ : R ≃+* R) (J δ : GL (Fin n) R) : Subgroup (GL (Fin n) R) where
  carrier := {h | twistedConj σ J h δ = δ}; one_mem' := twistedConj_one_left σ J δ
  mul_mem' ha hb := by change twistedConj σ J (_ * _) δ = δ; rw [twistedConj_mul_left, hb, ha]
  inv_mem' ha := by
    change twistedConj σ J _⁻¹ δ = δ
    rw [← congrArg (twistedConj σ J _) ha, ← twistedConj_mul_left, inv_mul_cancel,
      twistedConj_one_left]
theorem thetaCentralizer_one_and_le_glCentralizer {σ : R ≃+* R} (hσ : Function.Involutive σ)
    {J : GL (Fin n) R} (hJ : IsSigmaHermitian σ J.val) (δ : GL (Fin n) R) :
    thetaCentralizer σ J 1 = hermitianUnitarySubgroup σ J ∧
      thetaCentralizer σ J δ ≤ glCentralizer (kottwitzNorm σ J δ) :=
  ⟨Subgroup.ext fun _ ↦ twistedConj_one_right_eq_one_iff, fun h hh ↦ by
    rw [mem_glCentralizer_iff_conj, ← kottwitzNorm_twistedConj hσ (isSigmaHermitian_val_eq hJ) h δ,
      show twistedConj σ J h δ = δ from hh]⟩
/-- Transport isomorphism between twisted centralizers along $\theta_J$-conjugacy. -/
def thetaCentralizerConjEquiv (σ : R ≃+* R) (J g δ : GL (Fin n) R) :
    thetaCentralizer σ J δ ≃* thetaCentralizer σ J (twistedConj σ J g δ) :=
  ⟨⟨fun h ↦ ⟨g * h.1 * g⁻¹, by
      change twistedConj σ J (g * h.1 * g⁻¹) (twistedConj σ J g δ) = _
      rw [← twistedConj_mul_left, show g * h.1 * g⁻¹ * g = g * h.1 by group, twistedConj_mul_left,
        show twistedConj σ J h.1 δ = δ from h.2]⟩,
    fun k ↦ ⟨g⁻¹ * k.1 * g, by
      change twistedConj σ J (g⁻¹ * k.1 * g) δ = δ
      rw [mul_assoc, twistedConj_mul_left, twistedConj_mul_left,
        show twistedConj σ J k.1 (twistedConj σ J g δ) = twistedConj σ J g δ from k.2,
        ← twistedConj_mul_left, inv_mul_cancel, twistedConj_one_left]⟩,
    fun _ ↦ Subtype.ext (by group), fun _ ↦ Subtype.ext (by group)⟩,
   fun a b ↦ Subtype.ext (show g * (a.1 * b.1) * g⁻¹ = g * a.1 * g⁻¹ * (g * b.1 * g⁻¹) by group)⟩
end UnitaryTwistedNormAndDescent

/-! ### 2. Regular Semisimple Norm Matching and Self-Reciprocal Characteristic Polynomials -/

section RegularSemisimpleNormMatching
variable {n : ℕ} {R : Type*} [CommRing R]

private lemma reflect_prod_deg_le_one_aux {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (hdeg : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    Polynomial.reflect s.card (∏ i ∈ s, f i) = ∏ i ∈ s, Polynomial.reflect 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hpd : (∏ i ∈ s, f i).natDegree ≤ s.card := (Polynomial.natDegree_prod_le s f).trans <|
      (Finset.sum_le_sum fun i hi ↦ hdeg i (Finset.mem_insert_of_mem hi)).trans (by simp)
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha, add_comm _ 1,
      Polynomial.reflect_mul _ _ (hdeg a (Finset.mem_insert_self a s)) hpd,
      ih fun i hi ↦ hdeg i (Finset.mem_insert_of_mem hi)]
/-- Constant term $\mathrm{charpoly}(M)(0) = (-1)^n \det M$ and reciprocal charpoly law. -/
theorem charpoly_coeff_zero_eq_neg_one_pow_det (M : Matrix (Fin n) (Fin n) R) :
    M.charpoly.coeff 0 = (-1 : R) ^ n * M.det := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly, map_zero, zero_sub,
    Matrix.det_neg, Fintype.card_fin]
theorem reflect_charpoly_eq_mul_charpoly_inv (g : GL (Fin n) R) :
    Polynomial.reflect n g.val.charpoly =
      Polynomial.C ((-1 : R) ^ n * g.val.det) * (g⁻¹ : GL (Fin n) R).val.charpoly := by
  let refAdd : R[X] →+ R[X] :=
    ⟨⟨Polynomial.reflect n, Polynomial.reflect_zero⟩, fun a b ↦ Polynomial.reflect_add a b n⟩
  have hsum (f : Equiv.Perm (Fin n) → R[X]) :
      Polynomial.reflect n (∑ π, f π) = ∑ π, Polynomial.reflect n (f π) := map_sum refAdd f _
  have h1 : Polynomial.reflect n g.val.charpoly =
      (1 - Polynomial.C.mapMatrix g.val * Matrix.scalar (Fin n) Polynomial.X).det := by
    change Polynomial.reflect n (Matrix.charmatrix g.val).det = _
    rw [Matrix.det_apply, Matrix.det_apply, hsum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hz (u : ℤˣ) (p : R[X]) : Polynomial.reflect n (u • p) = u • Polynomial.reflect n p := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Polynomial.reflect_neg]
    have hlin (i : Fin n) : Matrix.charmatrix g.val (π i) i =
        Polynomial.C (if π i = i then (1 : R) else 0) * Polynomial.X -
          Polynomial.C (g.val (π i) i) := by
      rw [Matrix.charmatrix_apply]; by_cases h : π i = i <;> simp [h]
    have hprod := reflect_prod_deg_le_one_aux Finset.univ
      (fun i ↦ Matrix.charmatrix g.val (π i) i) fun i _ ↦ by
        rw [hlin i]; exact (Polynomial.natDegree_sub_le _ _).trans (max_le
          ((Polynomial.natDegree_mul_le).trans (by
            rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le))
          (by rw [Polynomial.natDegree_C]; omega))
    rw [hz]; congr 1; rw [Finset.card_univ, Fintype.card_fin] at hprod; rw [hprod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hlin i, Polynomial.reflect_sub, Polynomial.reflect_C_mul, Polynomial.reflect_one_X,
      Polynomial.reflect_C, mul_one, pow_one]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; by_cases h : π i = i <;> simp [h]
  have hmul : (-(Polynomial.C.mapMatrix g.val)) * Matrix.charmatrix (g⁻¹ : GL (Fin n) R).val =
      1 - Polynomial.C.mapMatrix g.val * Matrix.scalar (Fin n) Polynomial.X := by
    rw [Matrix.charmatrix, Matrix.mul_sub, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add,
      neg_add_eq_sub, ← map_mul, Units.mul_inv, map_one]
  rw [h1, ← hmul, Matrix.det_mul, Matrix.det_neg, Fintype.card_fin, ← RingHom.map_det,
    map_mul, map_pow, map_neg, map_one]; rfl
/-- **$\sigma$-self-reciprocal polynomial predicate**, palindromic coefficients, and duality. -/
def IsSigmaSelfReciprocal (σ : R ≃+* R) (n : ℕ) (p : R[X]) : Prop :=
  Polynomial.reflect n p = Polynomial.C (p.coeff 0) * p.map σ.toRingHom
theorem isSigmaSelfReciprocal_charpoly_iff {σ : R ≃+* R} (g : GL (Fin n) R) :
    IsSigmaSelfReciprocal σ n g.val.charpoly ↔
      ((g⁻¹ : GL (Fin n) R).val.charpoly).map σ.toRingHom = g.val.charpoly := by
  have href (u : GL (Fin n) R) : Polynomial.reflect n u.val.charpoly =
      Polynomial.C (u.val.charpoly.coeff 0) * (u⁻¹ : GL (Fin n) R).val.charpoly := by
    rw [reflect_charpoly_eq_mul_charpoly_inv, charpoly_coeff_zero_eq_neg_one_pow_det]
  have hrefMap (p : R[X]) : Polynomial.reflect n (p.map σ.toRingHom) =
      (Polynomial.reflect n p).map σ.toRingHom := by
    ext _; simp only [Polynomial.coeff_reflect, Polynomial.coeff_map]
  have hunit (u : GL (Fin n) R) : IsUnit (Polynomial.C (u.val.charpoly.coeff 0)) :=
    charpoly_coeff_zero_eq_neg_one_pow_det u.val ▸ ((isUnit_neg_one.pow n).mul
      ((Matrix.isUnit_iff_isUnit_det u.val).mp u.isUnit)).map Polynomial.C
  refine ⟨fun h ↦ ?_, fun h ↦ (congrArg (Polynomial.reflect n) h.symm).trans <| by
    rw [hrefMap, href g⁻¹, inv_inv, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.coeff_map σ.toRingHom, h]⟩
  have hq := (hunit g).mul_left_cancel ((href g).symm.trans h)
  have hr := congrArg (Polynomial.reflect n) hq
  rw [href g⁻¹, inv_inv, hrefMap, href g, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.coeff_map σ.toRingHom, ← hq] at hr
  exact ((hunit g⁻¹).mul_left_cancel hr).symm
theorem isSigmaSelfReciprocal_charpoly_unitary_and_norm {σ : R ≃+* R} (hσ : Function.Involutive σ)
    {J : GL (Fin n) R} (hJ : IsSigmaHermitian σ J.val) :
    (∀ γ ∈ hermitianUnitarySubgroup σ J, IsSigmaSelfReciprocal σ n γ.val.charpoly) ∧
      (∀ δ : GL (Fin n) R, IsSigmaSelfReciprocal σ n (kottwitzNorm σ J δ).val.charpoly) :=
  ⟨fun γ hγ ↦ (isSigmaSelfReciprocal_charpoly_iff γ).mpr
      (charpoly_inv_map_of_mem_hermitianUnitarySubgroup hγ),
   fun δ ↦ (isSigmaSelfReciprocal_charpoly_iff (kottwitzNorm σ J δ)).mpr (by
      rw [← normMatrix_eq]; exact charpoly_inv_kottwitzNorm_map hσ (isSigmaHermitian_val_eq hJ) δ)⟩
theorem isSigmaSelfReciprocal_coeff_palindromic {σ : R ≃+* R} {p : R[X]}
    (hp : IsSigmaSelfReciprocal σ n p) {k : ℕ} (hk : k ≤ n) :
    p.coeff (n - k) = p.coeff 0 * σ (p.coeff k) := by
  have hc := congrArg (fun q : R[X] ↦ q.coeff k) hp
  rwa [Polynomial.coeff_reflect, Polynomial.revAt_le hk, Polynomial.coeff_C_mul,
    Polynomial.coeff_map] at hc

/-- **Twisted norm matching** (Kottwitz 1982; Kottwitz–Shelstad 1999, §3.3). -/
def IsNormMatch (σ : R ≃+* R) (J δ : GL (Fin n) R) (γ : hermitianUnitarySubgroup σ J) : Prop :=
  IsGLConj (kottwitzNorm σ J δ) γ.1
/-- Characteristic-polynomial matching $\mathrm{charpoly}(\mathcal{N}_J(\delta)) =
\mathrm{charpoly}(\gamma)$. -/
def HasMatchingNormCharpoly (σ : R ≃+* R) (J δ : GL (Fin n) R)
    (γ : hermitianUnitarySubgroup σ J) : Prop :=
  (kottwitzNorm σ J δ).val.charpoly = γ.1.val.charpoly
theorem isNormMatch_congr {σ : R ≃+* R} (hσ : Function.Involutive σ) {J : GL (Fin n) R}
    (hJ : IsSigmaHermitian σ J.val) {δ₁ δ₂ : GL (Fin n) R}
    {γ₁ γ₂ : hermitianUnitarySubgroup σ J}
    (hδ : IsThetaConj σ J δ₁ δ₂) (hγ : IsGLConj γ₁.1 γ₂.1) :
    IsNormMatch σ J δ₁ γ₁ ↔ IsNormMatch σ J δ₂ γ₂ := by
  have heq := (glConjSetoid (n := n) (R := R)).iseqv; have hN := hδ.kottwitzNorm_isGLConj hσ hJ
  exact ⟨fun hm ↦ heq.trans (heq.trans (heq.symm hN) hm) hγ,
    fun hm ↦ heq.trans (heq.trans hN hm) (heq.symm hγ)⟩
theorem IsNormMatch.invariants {σ : R ≃+* R} {J δ : GL (Fin n) R}
    {γ : hermitianUnitarySubgroup σ J} (h : IsNormMatch σ J δ γ) :
    HasMatchingNormCharpoly σ J δ γ ∧ (kottwitzNorm σ J δ).val.trace = γ.1.val.trace ∧
      (kottwitzNorm σ J δ).val.det = γ.1.val.det ∧
      glWeylDisc (kottwitzNorm σ J δ) = glWeylDisc γ.1 := by
  rcases h with ⟨g, hg⟩
  refine ⟨by rw [HasMatchingNormCharpoly, ← hg, Units.val_mul, Units.val_mul,
      Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul],
    by rw [← hg, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul],
    by rw [← hg, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul], by rw [← hg, glWeylDisc_conj]⟩
/-- Diagonal evaluation of `twistedAut` and `kottwitzNorm`. -/
theorem twistedAut_and_kottwitzNorm_diagonalGL (σ : R ≃+* R) (j α : Fin n → Rˣ) :
    twistedAut σ (diagonalGL j) (diagonalGL α) =
        diagonalGL (fun i ↦ Units.map σ.toRingHom.toMonoidHom (α i)⁻¹) ∧
      kottwitzNorm σ (diagonalGL j) (diagonalGL α) =
        diagonalGL (fun i ↦ α i * Units.map σ.toRingHom.toMonoidHom (α i)⁻¹) := by
  have htw : twistedAut σ (diagonalGL j) (diagonalGL α) =
      diagonalGL (fun i ↦ Units.map σ.toRingHom.toMonoidHom (α i)⁻¹) := Units.ext <|
    Matrix.ext fun a b ↦ by
      rw [coe_twistedAut, inv_diagonalGL_tnc, inv_diagonalGL_tnc, coe_diagonalGL, coe_diagonalGL,
        coe_diagonalGL, coe_diagonalGL]
      by_cases hab : a = b
      · subst hab; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
          Matrix.map_apply, Matrix.diagonal_apply_eq, Units.coe_map, RingHom.toMonoidHom_eq_coe,
          MonoidHom.coe_ofClass]; rw [mul_right_comm, Units.mul_inv, one_mul]; rfl
      · simp [Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ hab]
  exact ⟨htw, by rw [kottwitzNorm_eq, htw, diagonalGL_mul_tnc]⟩
/-- Permutation matrix in $\mathrm{GL}_n(R)$ attached to $\pi \in S_n$. -/
def permGL (π : Equiv.Perm (Fin n)) : GL (Fin n) R :=
  ⟨Matrix.of fun i j ↦ if i = π j then 1 else 0, Matrix.of fun i j ↦ if j = π i then 1 else 0,
   Matrix.ext fun i j ↦ by
     simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, Matrix.one_apply]
     rw [Finset.sum_eq_single (π.symm i) (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦
       absurd (by rw [h]; simp) hk) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [eq_comm],
   Matrix.ext fun i j ↦ by
     simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, Matrix.one_apply]
     rw [Finset.sum_eq_single (π i) (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)
       (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [π.injective.eq_iff]⟩
theorem permGL_conj_diagonalGL (π : Equiv.Perm (Fin n)) (d : Fin n → Rˣ) :
    permGL π * diagonalGL d * (permGL π)⁻¹ = diagonalGL (fun i ↦ d (π.symm i)) :=
  Units.ext <| Matrix.ext fun i j ↦ by
    rw [Units.val_mul, Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.mul_apply]
    have h1 (k : Fin n) : ((permGL (R := R) π).val * Matrix.diagonal (fun m ↦ (d m : R))) i k =
        if i = π k then (d k : R) else 0 := by
      rw [Matrix.mul_diagonal]; simp only [permGL, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [show (∑ k, ((permGL (R := R) π).val * Matrix.diagonal (fun m ↦ (d m : R))) i k *
        (permGL (R := R) π)⁻¹.val k j) = ∑ k, (if i = π k then (d k : R) else 0) *
        (if j = π k then 1 else 0) from Finset.sum_congr rfl fun k _ ↦ by rw [h1 k]; rfl,
      Finset.sum_eq_single (π.symm i) (fun k _ hk ↦ by
        simp [show i ≠ π k from fun h ↦ hk (by rw [h]; simp)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Equiv.apply_symm_apply, ↓reduceIte, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
private lemma exists_perm_of_charpoly_diagonal_eq {E : Type*} [Field E] {μ lam : Fin n → Eˣ}
    (hcp : (diagonalGL μ).val.charpoly = (diagonalGL lam).val.charpoly) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, lam (π i) = μ i := by
  classical
  have hr (f : Fin n → Eˣ) : (∏ i, (Polynomial.X - Polynomial.C (f i : E))).roots =
      (Finset.univ : Finset (Fin n)).val.map (fun i ↦ (f i : E)) := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Polynomial.X_sub_C_ne_zero _)]; simp [Polynomial.roots_X_sub_C]
  have hroots := congrArg Polynomial.roots (show (∏ i, (Polynomial.X - Polynomial.C (μ i : E))) =
    ∏ i, (Polynomial.X - Polynomial.C (lam i : E)) by
      simpa [coe_diagonalGL, Matrix.charpoly_diagonal] using hcp)
  rw [hr μ, hr lam] at hroots
  have hcnt (a : Eˣ) (f : Fin n → Eˣ) :
      Multiset.count (a : E) ((Finset.univ : Finset (Fin n)).val.map (fun i ↦ (f i : E))) =
        Fintype.card {i : Fin n // f i = a} := by
    rw [Fintype.card_subtype, Finset.card_filter, Multiset.count_eq_card_filter_eq,
      Multiset.filter_map, Multiset.card_map, Finset.sum_boole, Nat.cast_id]
    congr 1; ext i; simp [Units.ext_iff, eq_comm]
  let eFib (a : Eˣ) : {i : Fin n // μ i = a} ≃ {i : Fin n // lam i = a} := Fintype.equivOfCardEq
    (by have h := congrArg (Multiset.count (a : E)) hroots; rwa [hcnt a μ, hcnt a lam] at h)
  exact ⟨(Equiv.sigmaFiberEquiv μ).symm.trans
    ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv lam)),
    fun i ↦ (eFib (μ i) ⟨i, rfl⟩).2⟩
theorem isNormMatch_diagonalGL_iff {E : Type*} [Field E] (σ : E ≃+* E)
    {j α lam : Fin n → Eˣ} (hγ : diagonalGL lam ∈ hermitianUnitarySubgroup σ (diagonalGL j)) :
    let γ : hermitianUnitarySubgroup σ (diagonalGL j) := ⟨diagonalGL lam, hγ⟩
    (IsNormMatch σ (diagonalGL j) (diagonalGL α) γ ↔
      HasMatchingNormCharpoly σ (diagonalGL j) (diagonalGL α) γ) ∧
    (IsNormMatch σ (diagonalGL j) (diagonalGL α) γ ↔
      ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
        lam (π i) = α i * Units.map σ.toRingHom.toMonoidHom (α i)⁻¹) := by
  intro γ
  have h2 : HasMatchingNormCharpoly σ (diagonalGL j) (diagonalGL α) γ →
      ∃ π : Equiv.Perm (Fin n), ∀ i, lam (π i) = α i * Units.map σ.toRingHom.toMonoidHom (α i)⁻¹ :=
    fun hcp ↦ exists_perm_of_charpoly_diagonal_eq (by
      rwa [HasMatchingNormCharpoly, (twistedAut_and_kottwitzNorm_diagonalGL σ j α).2] at hcp)
  have h3 : (∃ π : Equiv.Perm (Fin n), ∀ i, lam (π i) = α i * Units.map σ.toRingHom.toMonoidHom
      (α i)⁻¹) → IsNormMatch σ (diagonalGL j) (diagonalGL α) γ := fun ⟨π, hπ⟩ ↦ ⟨permGL π, by
    rw [(twistedAut_and_kottwitzNorm_diagonalGL σ j α).2, permGL_conj_diagonalGL]
    congr 1; funext i; simpa using (hπ (π.symm i)).symm⟩
  exact ⟨⟨fun h ↦ h.invariants.1, fun h ↦ h3 (h2 h)⟩, ⟨fun h ↦ h2 h.invariants.1, h3⟩⟩
/-- **Unitary centralizer subgroup** $Z_{\mathrm{U}(J)}(\gamma)$. -/
@[expose] def unitaryCentralizer (σ : R ≃+* R) (J : GL (Fin n) R)
    (γ : hermitianUnitarySubgroup σ J) : Subgroup (GL (Fin n) R) :=
  glCentralizer γ.1 ⊓ hermitianUnitarySubgroup σ J
theorem mem_glCentralizer_of_kottwitzNorm_eq {σ : R ≃+* R} (hσ : Function.Involutive σ)
    {J δ : GL (Fin n) R} (hJ : IsSigmaHermitian σ J.val)
    {γ : hermitianUnitarySubgroup σ J} (hN : kottwitzNorm σ J δ = γ.1) :
    δ ∈ glCentralizer γ.1 := by
  have htw := twistedAut_kottwitzNorm hσ (isSigmaHermitian_val_eq hJ) δ
  rw [hN, twistedAut_eq_self_iff.mpr (mem_hermitianUnitarySubgroup_iff.mp γ.2)] at htw
  rw [mem_glCentralizer_iff]; simpa [mul_assoc] using congrArg (δ * ·) htw
private lemma diagonalGL_entry_eq {a b : Fin n → Rˣ} (h : diagonalGL a = diagonalGL b)
    (i : Fin n) : a i = b i := Units.ext (by
  have hE := congrFun (congrFun (congrArg (fun M : GL (Fin n) R ↦ M.val) h) i) i
  rwa [coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hE)
section RegularDiagonalCentralizers
variable [IsDomain R] {σ : R ≃+* R} (hσ : Function.Involutive σ) {j lam : Fin n → Rˣ}
  (hj : ∀ i : Fin n, σ (j i : R) = (j i : R)) (hlam : Function.Injective lam)
  (hγ : diagonalGL lam ∈ hermitianUnitarySubgroup σ (diagonalGL j))
include hσ hj hlam hγ in
/-- **Automatic Diagonality of Regular Semisimple Norm Preimages**. -/
theorem exists_diagonalGL_of_kottwitzNorm_eq_diagonalGL {δ : GL (Fin n) R}
    (hN : kottwitzNorm σ (diagonalGL j) δ = diagonalGL lam) :
    ∃ α : Fin n → Rˣ, δ = diagonalGL α ∧
      ∀ i : Fin n, α i * Units.map σ.toRingHom.toMonoidHom (α i)⁻¹ = lam i := by
  have hJ : IsSigmaHermitian σ (diagonalGL j).val := by
    rw [coe_diagonalGL, isSigmaHermitian_diagonal_iff]; exact hj
  obtain ⟨α, rfl⟩ := (mem_glCentralizer_diagonalGL_iff hlam).mp
    (mem_glCentralizer_of_kottwitzNorm_eq hσ hJ (γ := ⟨diagonalGL lam, hγ⟩) hN)
  rw [(twistedAut_and_kottwitzNorm_diagonalGL σ j α).2] at hN
  exact ⟨α, rfl, diagonalGL_entry_eq hN⟩
include hσ hj hlam in
/-- **Regular Semisimple Centralizer Equality** $Z^\theta(\delta_0) = Z_{\mathrm{U}(J)}(\gamma)$. -/
theorem thetaCentralizer_eq_unitaryCentralizer_of_kottwitzNorm_eq_diagonalGL {δ₀ : GL (Fin n) R}
    (hN : kottwitzNorm σ (diagonalGL j) δ₀ = diagonalGL lam) :
    thetaCentralizer σ (diagonalGL j) δ₀ =
      unitaryCentralizer σ (diagonalGL j) ⟨diagonalGL lam, hγ⟩ := by
  have hJ : IsSigmaHermitian σ (diagonalGL j).val := by
    rw [coe_diagonalGL, isSigmaHermitian_diagonal_iff]; exact hj
  obtain ⟨α, rfl, _⟩ := exists_diagonalGL_of_kottwitzNorm_eq_diagonalGL hσ hj hlam hγ hN
  ext h; refine ⟨fun hh ↦ ?_, fun hmem ↦ ?_⟩
  · have hcent : h ∈ glCentralizer (diagonalGL lam) :=
      hN ▸ (thetaCentralizer_one_and_le_glCentralizer hσ hJ (diagonalGL α)).2 hh
    obtain ⟨t, rfl⟩ := (mem_glCentralizer_diagonalGL_iff hlam).mp hcent
    have htc : diagonalGL t * diagonalGL α * (twistedAut σ (diagonalGL j) (diagonalGL t))⁻¹ =
        diagonalGL α := by simpa [twistedConj_eq] using show twistedConj σ _ _ _ = _ from hh
    rw [(twistedAut_and_kottwitzNorm_diagonalGL σ j t).1, inv_diagonalGL_tnc, diagonalGL_mul_tnc,
      diagonalGL_mul_tnc] at htc
    refine Subgroup.mem_inf.mpr ⟨hcent, ?_⟩
    rw [mem_hermitianUnitarySubgroup_iff, ← twistedAut_eq_self_iff,
      (twistedAut_and_kottwitzNorm_diagonalGL σ j t).1]; congr 1; funext a
    have hmul : t a * (Units.map σ.toRingHom.toMonoidHom (t a)⁻¹)⁻¹ = 1 := mul_right_cancel
      (b := α a) (by rw [one_mul]; simpa [mul_assoc, mul_comm, mul_left_comm] using
        diagonalGL_entry_eq htc a)
    simpa [mul_assoc] using (congrArg (· * Units.map σ.toRingHom.toMonoidHom (t a)⁻¹) hmul).symm
  · obtain ⟨⟨t, rfl⟩, hu⟩ := (Subgroup.mem_inf.mp hmem).imp_left
      (mem_glCentralizer_diagonalGL_iff hlam).mp
    change twistedConj σ (diagonalGL j) (diagonalGL t) (diagonalGL α) = diagonalGL α
    rw [twistedConj_eq, twistedAut_eq_self_iff.mpr (mem_hermitianUnitarySubgroup_iff.mp hu),
      inv_diagonalGL_tnc, diagonalGL_mul_tnc, diagonalGL_mul_tnc]
    congr 1; funext i; rw [mul_comm (t i), mul_assoc, mul_inv_cancel, mul_one]
include hσ hj hlam in
/-- **Regular Semisimple Centralizer Isomorphism** $Z^\theta(\delta) \simeq_* Z_U(\gamma)$. -/
def thetaCentralizerEquivUnitaryCentralizer {δ g : GL (Fin n) R}
    (hg : g * kottwitzNorm σ (diagonalGL j) δ * g⁻¹ = diagonalGL lam) :
    thetaCentralizer σ (diagonalGL j) δ ≃*
      unitaryCentralizer σ (diagonalGL j) ⟨diagonalGL lam, hγ⟩ :=
  (thetaCentralizerConjEquiv σ (diagonalGL j) g δ).trans (MulEquiv.subgroupCongr
    (thetaCentralizer_eq_unitaryCentralizer_of_kottwitzNorm_eq_diagonalGL hσ hj hlam hγ (by
      rw [kottwitzNorm_twistedConj hσ (diag_isSigmaHermitian_val_eq hj) g δ, hg])))
end RegularDiagonalCentralizers
end RegularSemisimpleNormMatching

/-! ### 3. Cyclic $\mathbb{Z}/2\mathbb{Z}$ Tate Cohomology ($H^1$), Norm Fibers, and Local
Kottwitz Invariants -/

section CyclicTateCohomology
variable {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]

/-- Norm homomorphism $N_\tau(a) = a \tau(a)$. -/
@[expose] def involNormHom (τ : A ≃* A) : A →* A where
  toFun a := a * τ a; map_one' := by simp
  map_mul' _ _ := by rw [map_mul]; ac_rfl
/-- Coboundary homomorphism $(1 - \tau)(a) = a \tau(a)^{-1}$. -/
@[expose] def involCoboundaryHom (τ : A ≃* A) : A →* A where
  toFun a := a * (τ a)⁻¹; map_one' := by simp
  map_mul' _ _ := by rw [map_mul, mul_inv]; ac_rfl
/-- Norm kernel $\ker(N_\tau)$ of $1$-cocycles. -/
@[expose] def involNormKer (τ : A ≃* A) : Subgroup A := (involNormHom τ).ker
/-- Coboundary subgroup $\mathrm{im}(1 - \tau)$. -/
@[expose] def involCoboundarySubgroup (τ : A ≃* A) : Subgroup A := (involCoboundaryHom τ).range
/-- Fixed-point subgroup $A^\tau = \ker(1 - \tau)$. -/
@[expose] def involFixedSubgroup (τ : A ≃* A) : Subgroup A := (involCoboundaryHom τ).ker
/-- Norm image subgroup $N_\tau(A) = \mathrm{im}(N_\tau)$. -/
@[expose] def involNormSubgroup (τ : A ≃* A) : Subgroup A := (involNormHom τ).range
theorem mem_involFixedSubgroup_iff {τ : A ≃* A} {a : A} : a ∈ involFixedSubgroup τ ↔ τ a = a := by
  change a * (τ a)⁻¹ = 1 ↔ τ a = a; rw [mul_inv_eq_one, eq_comm]
theorem invol_half_exact {τ : A ≃* A} (hτ : Function.Involutive τ) :
    involCoboundarySubgroup τ ≤ involNormKer τ ∧ involNormSubgroup τ ≤ involFixedSubgroup τ :=
  ⟨by rintro _ ⟨b, rfl⟩; change b * (τ b)⁻¹ * τ (b * (τ b)⁻¹) = 1
      rw [map_mul, map_inv, hτ b]; group,
   by rintro _ ⟨b, rfl⟩; rw [mem_involFixedSubgroup_iff]
      change τ (b * τ b) = b * τ b; rw [map_mul, hτ b, mul_comm]⟩
/-- First Tate cohomology $H^1(\mathbb{Z}/2\mathbb{Z}, A) = \ker(N_\tau)/\mathrm{im}(1-\tau)$. -/
abbrev TateH1 (τ : A ≃* A) (_hτ : Function.Involutive τ) : Type _ :=
  involNormKer τ ⧸ (involCoboundarySubgroup τ).subgroupOf (involNormKer τ)
/-- Zeroth cyclic Tate cohomology $\hat{H}^0(\mathbb{Z}/2\mathbb{Z}, A) = A^\tau / N_\tau(A)$. -/
abbrev TateH0 (τ : A ≃* A) (_hτ : Function.Involutive τ) : Type _ :=
  involFixedSubgroup τ ⧸ (involNormSubgroup τ).subgroupOf (involFixedSubgroup τ)
/-- Quotient projection $\ker(N_\tau) \to_* H^1(\mathbb{Z}/2\mathbb{Z}, A)$. -/
def tateH1Mk (τ : A ≃* A) (hτ : Function.Involutive τ) : involNormKer τ →* TateH1 τ hτ :=
  QuotientGroup.mk' ((involCoboundarySubgroup τ).subgroupOf (involNormKer τ))
/-- Quotient projection $A^\tau \to_* \hat{H}^0(\mathbb{Z}/2\mathbb{Z}, A)$. -/
def tateH0Mk (τ : A ≃* A) (hτ : Function.Involutive τ) : involFixedSubgroup τ →* TateH0 τ hτ :=
  QuotientGroup.mk' ((involNormSubgroup τ).subgroupOf (involFixedSubgroup τ))
theorem tateH1Mk_eq_one_iff {τ : A ≃* A} {hτ : Function.Involutive τ} (a : involNormKer τ) :
    tateH1Mk τ hτ a = 1 ↔ a.1 ∈ involCoboundarySubgroup τ := by
  unfold tateH1Mk; rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
theorem tateH0Mk_eq_one_iff {τ : A ≃* A} {hτ : Function.Involutive τ} (a : involFixedSubgroup τ) :
    tateH0Mk τ hτ a = 1 ↔ a.1 ∈ involNormSubgroup τ := by
  unfold tateH0Mk; rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
private lemma tateH0Mk_eq_iff {τ : A ≃* A} (hτ : Function.Involutive τ)
    (x y : involFixedSubgroup τ) :
    tateH0Mk τ hτ x = tateH0Mk τ hτ y ↔ ∃ u, u * τ u = x.1 * y.1⁻¹ := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, tateH0Mk_eq_one_iff]; rfl
/-- **2-torsion laws**: every element of $H^1$ and $\hat{H}^0$ satisfies $x^2 = 1$. -/
theorem tateH1_and_H0_sq_eq_one {τ : A ≃* A} (hτ : Function.Involutive τ) :
    (∀ x : TateH1 τ hτ, x ^ 2 = 1) ∧ (∀ x : TateH0 τ hτ, x ^ 2 = 1) :=
  ⟨fun x ↦ QuotientGroup.induction_on x fun a ↦ by
      change tateH1Mk τ hτ a ^ 2 = 1; rw [← map_pow, tateH1Mk_eq_one_iff]
      exact ⟨a.1, by change a.1 * (τ a.1)⁻¹ = a.1 ^ 2
                     rw [eq_inv_of_mul_eq_one_right (show a.1 * τ a.1 = 1 from a.2), inv_inv, sq]⟩,
   fun x ↦ QuotientGroup.induction_on x fun a ↦ by
      change tateH0Mk τ hτ a ^ 2 = 1; rw [← map_pow, tateH0Mk_eq_one_iff]
      exact ⟨a.1, by change a.1 * τ a.1 = a.1 ^ 2; rw [mem_involFixedSubgroup_iff.mp a.2, sq]⟩⟩
/-- Inverse-twisted involution $\tau^{\vee}(a) = \tau(a)^{-1}$. -/
@[expose] def invInvol (τ : A ≃* A) : A ≃* A := τ.trans (MulEquiv.inv A)
theorem invInvol_involutive {τ : A ≃* A} (hτ : Function.Involutive τ) :
    Function.Involutive (invInvol τ) := fun a ↦ by
  change (τ (τ a)⁻¹)⁻¹ = a; rw [map_inv, hτ a, inv_inv]
private def mkSubgroupQuotEquiv {H₁ H₂ K₁ K₂ : Subgroup A}
    (hH : ∀ a, a ∈ H₁ ↔ a ∈ H₂) (hK : ∀ a, a ∈ K₁ ↔ a ∈ K₂) :
    H₁ ⧸ K₁.subgroupOf H₁ ≃* H₂ ⧸ K₂.subgroupOf H₂ :=
  let f := QuotientGroup.map _ _ ⟨⟨fun a ↦ ⟨a.1, (hH a.1).mp a.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
    (fun a ha ↦ (hK a.1).mp ha)
  let g := QuotientGroup.map _ _ ⟨⟨fun a ↦ ⟨a.1, (hH a.1).mpr a.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
    (fun a ha ↦ (hK a.1).mpr ha)
  ⟨⟨f, g, fun x ↦ QuotientGroup.induction_on x fun _ ↦ rfl,
    fun x ↦ QuotientGroup.induction_on x fun _ ↦ rfl⟩, map_mul f⟩
/-- Tate periodicity $H^1(\mathbb{Z}/2\mathbb{Z}, (A, \tau^{\vee})) \simeq_* \hat{H}^0(A, \tau)$. -/
def tateH1InvInvolEquivTateH0 (τ : A ≃* A) (hτ : Function.Involutive τ) :
    TateH1 (invInvol τ) (invInvol_involutive hτ) ≃* TateH0 τ hτ :=
  mkSubgroupQuotEquiv (fun a ↦ by
      change a * (τ a)⁻¹ = 1 ↔ _; rw [mem_involFixedSubgroup_iff, mul_inv_eq_one, eq_comm])
    (fun _ ↦ by change (∃ b, b * ((τ b)⁻¹)⁻¹ = _) ↔ ∃ b, b * τ b = _; simp only [inv_inv])
/-- Tate periodicity $\hat{H}^0(\mathbb{Z}/2\mathbb{Z}, (A, \tau^{\vee})) \simeq_* H^1(A, \tau)$. -/
def tateH0InvInvolEquivTateH1 (τ : A ≃* A) (hτ : Function.Involutive τ) :
    TateH0 (invInvol τ) (invInvol_involutive hτ) ≃* TateH1 τ hτ :=
  mkSubgroupQuotEquiv (fun a ↦ by
      rw [mem_involFixedSubgroup_iff]; change (τ a)⁻¹ = a ↔ a * τ a = 1
      exact ⟨fun h ↦ (congrArg (· * τ a) h.symm).trans (inv_mul_cancel _),
        fun h ↦ (eq_inv_of_mul_eq_one_right (a := τ a) (b := a) (mul_comm a (τ a) ▸ h)).symm⟩)
    (fun _ ↦ Iff.rfl)
section Functoriality
variable {τA : A ≃* A} {τB : B ≃* B} (hτA : Function.Involutive τA) (hτB : Function.Involutive τB)
  (f : A →* B) (hf : ∀ a : A, f (τA a) = τB (f a))
/-- Induced homomorphism $f_* : H^1(A) \to_* H^1(B)$ for equivariant $f : A \to_* B$. -/
def tateH1Map : TateH1 τA hτA →* TateH1 τB hτB :=
  QuotientGroup.map _ _
    ⟨⟨fun a ↦ ⟨f a.1, by change f a.1 * τB (f a.1) = 1
                         rw [← hf a.1, ← map_mul, show a.1 * τA a.1 = 1 from a.2, map_one]⟩,
      Subtype.ext (map_one f)⟩, fun a b ↦ Subtype.ext (map_mul f a.1 b.1)⟩
    (fun _ ⟨x, hx⟩ ↦ ⟨f x, by change f x * (τB (f x))⁻¹ = _
                              rw [← hf x, ← map_inv, ← map_mul]; exact congrArg f hx⟩)
/-- Induced homomorphism $f_* : \hat{H}^0(A) \to_* \hat{H}^0(B)$ for equivariant $f$. -/
def tateH0Map : TateH0 τA hτA →* TateH0 τB hτB :=
  QuotientGroup.map _ _
    ⟨⟨fun a ↦ ⟨f a.1, mem_involFixedSubgroup_iff.mpr (by
        rw [← hf a.1, mem_involFixedSubgroup_iff.mp a.2])⟩,
      Subtype.ext (map_one f)⟩, fun a b ↦ Subtype.ext (map_mul f a.1 b.1)⟩
    (fun _ ⟨x, hx⟩ ↦ ⟨f x, by
      change f x * τB (f x) = _; rw [← hf x, ← map_mul]; exact congrArg f hx⟩)
@[simp] theorem tateH1Map_mk (a : involNormKer τA) :
    tateH1Map hτA hτB f hf (tateH1Mk τA hτA a) = tateH1Mk τB hτB ⟨f a.1, by
      change f a.1 * τB (f a.1) = 1
      rw [← hf a.1, ← map_mul, show a.1 * τA a.1 = 1 from a.2, map_one]⟩ := by
  unfold tateH1Map tateH1Mk; rfl
@[simp] theorem tateH0Map_mk (a : involFixedSubgroup τA) :
    tateH0Map hτA hτB f hf (tateH0Mk τA hτA a) = tateH0Mk τB hτB ⟨f a.1,
      mem_involFixedSubgroup_iff.mpr (by rw [← hf a.1, mem_involFixedSubgroup_iff.mp a.2])⟩ := by
  unfold tateH0Map tateH0Mk; rfl
theorem tateH1Map_functorial {τC : C ≃* C} (hτC : Function.Involutive τC) (g : B →* C)
    (hg : ∀ b : B, g (τB b) = τC (g b)) :
    tateH1Map hτA hτA (MonoidHom.id A) (fun _ ↦ rfl) = MonoidHom.id (TateH1 τA hτA) ∧
      tateH1Map hτA hτC (g.comp f) (fun a ↦ by rw [MonoidHom.comp_apply, hf, hg]; rfl) =
        (tateH1Map hτB hτC g hg).comp (tateH1Map hτA hτB f hf) :=
  ⟨MonoidHom.ext fun x ↦ QuotientGroup.induction_on x fun _ ↦ rfl,
   MonoidHom.ext fun x ↦ QuotientGroup.induction_on x fun _ ↦ rfl⟩
end Functoriality
/-- Coordinatewise involution on a dependent product $\prod_i M_i$. -/
@[expose] def piInvol {ι : Type*} {M : ι → Type*} [∀ i, CommGroup (M i)] (τ : ∀ i, M i ≃* M i) :
    (∀ i, M i) ≃* (∀ i, M i) :=
  ⟨⟨fun x i ↦ τ i (x i), fun x i ↦ (τ i).symm (x i),
    fun x ↦ funext fun i ↦ (τ i).symm_apply_apply (x i),
    fun x ↦ funext fun i ↦ (τ i).apply_symm_apply (x i)⟩,
   fun x y ↦ funext fun i ↦ map_mul (τ i) (x i) (y i)⟩
theorem piInvol_involutive {ι : Type*} {M : ι → Type*} [∀ i, CommGroup (M i)]
    {τ : ∀ i, M i ≃* M i} (hτ : ∀ i, Function.Involutive (τ i)) :
    Function.Involutive (piInvol τ) := fun x ↦ funext fun i ↦ hτ i (x i)
/-- Product isomorphism $H^1(\prod_i M_i) \simeq_* \prod_i H^1(M_i)$. -/
def tateH1PiEquiv {ι : Type*} {M : ι → Type*} [∀ i, CommGroup (M i)]
    (τ : ∀ i, M i ≃* M i) (hτ : ∀ i, Function.Involutive (τ i)) :
    TateH1 (piInvol τ) (piInvol_involutive hτ) ≃* (∀ i, TateH1 (τ i) (hτ i)) :=
  MulEquiv.ofBijective (MonoidHom.pi fun i ↦
    tateH1Map (piInvol_involutive hτ) (hτ i) (Pi.evalMonoidHom M i) (fun _ ↦ rfl))
    ⟨(injective_iff_map_eq_one _).mpr fun x hx ↦ QuotientGroup.induction_on x (fun a ha ↦ by
        choose b hb using fun i ↦ (tateH1Mk_eq_one_iff _).mp (congrFun ha i)
        exact (tateH1Mk_eq_one_iff a).mpr ⟨b, funext hb⟩) hx,
     fun y ↦ by
      choose a ha using fun i ↦ QuotientGroup.mk_surjective (y i)
      exact ⟨tateH1Mk (piInvol τ) (piInvol_involutive hτ)
        ⟨fun i ↦ (a i).1, funext fun i ↦ (a i).2⟩, funext ha⟩⟩
section SixTermExactSequence
variable {τA : A ≃* A} {τB : B ≃* B} {τC : C ≃* C}
  (hτA : Function.Involutive τA) (hτB : Function.Involutive τB) (hτC : Function.Involutive τC)
  (i : A →* B) (p : B →* C) (hi_eq : ∀ a : A, i (τA a) = τB (i a))
  (hp_eq : ∀ b : B, p (τB b) = τC (p b)) (hi_inj : Function.Injective i)
  (hp_surj : Function.Surjective p) (hexact : ∀ b : B, p b = 1 ↔ ∃ a : A, i a = b)
include hτB hi_eq hp_eq hi_inj hp_surj hexact in
private lemma exists_conn_lift (c : involFixedSubgroup τC) :
    ∃ a : involNormKer τA, ∃ b : B, p b = c.1 ∧ i a.1 = b * (τB b)⁻¹ := by
  obtain ⟨b, hb⟩ := hp_surj c.1
  obtain ⟨a, ha⟩ := (hexact (b * (τB b)⁻¹)).mp (by
    rw [map_mul, map_inv, hp_eq, hb, mem_involFixedSubgroup_iff.mp c.2, mul_inv_cancel])
  refine ⟨⟨a, hi_inj ?_⟩, b, hb, ha⟩
  change i (a * τA a) = i 1; rw [map_mul, hi_eq, ha, map_mul, map_inv, hτB b, map_one]; group
include hi_eq hi_inj hexact in
private lemma tateH1Mk_eq_of_conn_lifts {c : involFixedSubgroup τC} {a₁ a₂ : involNormKer τA}
    (b₁ b₂ : B) (hb1 : p b₁ = c.1) (ha1 : i a₁.1 = b₁ * (τB b₁)⁻¹) (hb2 : p b₂ = c.1)
    (ha2 : i a₂.1 = b₂ * (τB b₂)⁻¹) : tateH1Mk τA hτA a₁ = tateH1Mk τA hτA a₂ := by
  obtain ⟨u, hu⟩ := (hexact (b₁ * b₂⁻¹)).mp (by rw [map_mul, map_inv, hb1, hb2, mul_inv_cancel])
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, tateH1Mk_eq_one_iff]
  refine ⟨u, hi_inj ?_⟩; change i (u * (τA u)⁻¹) = i (a₁.1 * a₂.1⁻¹)
  rw [map_mul, map_inv, hi_eq, hu, map_mul, map_inv, map_mul, map_inv, ha1, ha2]
  simp only [mul_inv, inv_inv]; ac_rfl
/-- **Connecting homomorphism** $\delta^0 : \hat{H}^0(C) \to_* H^1(A)$. -/
def tateConnectingH0ToH1 : TateH0 τC hτC →* TateH1 τA hτA :=
  let hlift := exists_conn_lift hτB i p hi_eq hp_eq hi_inj hp_surj hexact
  QuotientGroup.lift ((involNormSubgroup τC).subgroupOf (involFixedSubgroup τC))
    ⟨⟨fun c ↦ tateH1Mk τA hτA (Classical.choose (hlift c)),
      let ⟨b, hb, ha⟩ := Classical.choose_spec (hlift 1)
      tateH1Mk_eq_of_conn_lifts hτA i p hi_eq hi_inj hexact b 1 hb ha (map_one p) (by simp)⟩,
     fun c₁ c₂ ↦ by
      obtain ⟨b₁, hb₁, ha₁⟩ := Classical.choose_spec (hlift c₁)
      obtain ⟨b₂, hb₂, ha₂⟩ := Classical.choose_spec (hlift c₂)
      obtain ⟨b₁₂, hb₁₂, ha₁₂⟩ := Classical.choose_spec (hlift (c₁ * c₂)); rw [← map_mul]
      exact tateH1Mk_eq_of_conn_lifts hτA i p hi_eq hi_inj hexact b₁₂ (b₁ * b₂) hb₁₂ ha₁₂
        (by rw [map_mul, hb₁, hb₂]; rfl)
        (by rw [Subgroup.coe_mul, map_mul, ha₁, ha₂, map_mul, mul_inv]; ac_rfl)⟩ <| by
    rintro c ⟨y, hy⟩; obtain ⟨b, hb, ha⟩ := Classical.choose_spec (hlift c)
    obtain ⟨u, hu⟩ := hp_surj y
    exact tateH1Mk_eq_of_conn_lifts hτA i p hi_eq hi_inj hexact b (u * τB u) hb ha
      (by rw [map_mul, hp_eq, hu]; exact hy)
      (by change i 1 = _; rw [map_one, map_mul, hτB u, mul_inv]
          exact ((show u * τB u * ((τB u)⁻¹ * u⁻¹) = u * u⁻¹ * (τB u * (τB u)⁻¹) by ac_rfl).trans
            (by simp)).symm)
theorem tateConnectingH0ToH1_eq_mk {c : involFixedSubgroup τC} {a : involNormKer τA} {b : B}
    (hb : p b = c.1) (ha : i a.1 = b * (τB b)⁻¹) :
    tateConnectingH0ToH1 hτA hτB hτC i p hi_eq hp_eq hi_inj hp_surj hexact (tateH0Mk τC hτC c) =
      tateH1Mk τA hτA a := by
  unfold tateConnectingH0ToH1 tateH0Mk; dsimp only [QuotientGroup.mk'_apply, QuotientGroup.lift_mk]
  obtain ⟨b', hb', ha'⟩ := Classical.choose_spec
    (exists_conn_lift hτB i p hi_eq hp_eq hi_inj hp_surj hexact c)
  exact tateH1Mk_eq_of_conn_lifts hτA i p hi_eq hi_inj hexact b' b hb' ha' hb ha
include hi_inj hp_surj hexact in
/-- **Connecting Exact Sequence** $\hat{H}^0(A) \to \hat{H}^0(B) \to \hat{H}^0(C)
\xrightarrow{\delta^0} H^1(A) \to H^1(B)$ (which by 2-periodicity `tateH0InvInvolEquivTateH1` /
`tateH1InvInvolEquivTateH0` yields the full 6-term cyclic Tate exact sequence). -/
theorem tateExactSequence_H0_to_H1 :
    let δ₀ := tateConnectingH0ToH1 hτA hτB hτC i p hi_eq hp_eq hi_inj hp_surj hexact
    (∀ x, tateH0Map hτB hτC p hp_eq x = 1 ↔ ∃ y, tateH0Map hτA hτB i hi_eq y = x) ∧
    (∀ x, δ₀ x = 1 ↔ ∃ y, tateH0Map hτB hτC p hp_eq y = x) ∧
    (∀ x, tateH1Map hτA hτB i hi_eq x = 1 ↔ ∃ y, δ₀ y = x) := by
  intro δ₀
  have hconn := fun {c a b} hb ha ↦
    tateConnectingH0ToH1_eq_mk hτA hτB hτC i p hi_eq hp_eq hi_inj hp_surj hexact
      (c := c) (a := a) (b := b) hb ha
  refine ⟨fun x ↦ QuotientGroup.induction_on x fun b ↦ ?_,
    fun x ↦ QuotientGroup.induction_on x fun c ↦ ?_,
    fun x ↦ QuotientGroup.induction_on x fun a ↦ ?_⟩
  · change tateH0Map hτB hτC p hp_eq (tateH0Mk τB hτB b) = 1 ↔ _
    rw [tateH0Map_mk, tateH0Mk_eq_one_iff]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ QuotientGroup.induction_on y (fun a hy ↦ ?_) hy⟩
    · obtain ⟨u, hu⟩ := hp_surj c
      obtain ⟨a, ha⟩ := (hexact (b.1 * (u * τB u)⁻¹)).mp (by
        rw [map_mul, map_inv, map_mul, hp_eq, hu, show c * τC c = p b.1 from hc, mul_inv_cancel])
      refine ⟨tateH0Mk τA hτA ⟨a, mem_involFixedSubgroup_iff.mpr <| hi_inj (by
        rw [hi_eq, ha, map_mul, map_inv, map_mul, mem_involFixedSubgroup_iff.mp b.2, hτB u,
          mul_comm (τB u) u])⟩, by
        change tateH0Map hτA hτB i hi_eq (tateH0Mk τA hτA _) = tateH0Mk τB hτB b
        rw [tateH0Map_mk, tateH0Mk_eq_iff]; refine ⟨u⁻¹, ?_⟩
        change u⁻¹ * τB u⁻¹ = i a * b.1⁻¹; rw [ha, map_inv, mul_inv]
        exact (by simp : u⁻¹ * (τB u)⁻¹ = b.1 * b.1⁻¹ * (u⁻¹ * (τB u)⁻¹)).trans (by ac_rfl)⟩
    · change tateH0Map hτA hτB i hi_eq (tateH0Mk τA hτA a) = tateH0Mk τB hτB b at hy
      rw [tateH0Map_mk, tateH0Mk_eq_iff] at hy; obtain ⟨u, hu⟩ := hy; have hpu := congrArg p hu
      rw [map_mul, hp_eq, map_mul, map_inv, (hexact _).mpr ⟨a.1, rfl⟩, one_mul] at hpu
      exact ⟨(p u)⁻¹, by change (p u)⁻¹ * τC (p u)⁻¹ = p b.1; rw [map_inv, ← mul_inv, hpu, inv_inv]⟩
  · obtain ⟨a, b, hb, ha⟩ := exists_conn_lift hτB i p hi_eq hp_eq hi_inj hp_surj hexact c
    change δ₀ (tateH0Mk τC hτC c) = 1 ↔ _; rw [hconn hb ha, tateH1Mk_eq_one_iff]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨tateH0Mk τB hτB ⟨i u⁻¹ * b, by
        rw [mem_involFixedSubgroup_iff, map_mul, map_inv]
        have h1 : i u * (τB (i u))⁻¹ = b * (τB b)⁻¹ := by
          rw [← hi_eq, ← map_inv, ← map_mul, show u * (τA u)⁻¹ = a.1 from hu, ha]
        simpa [mul_assoc, mul_comm, mul_left_comm] using congrArg (fun z ↦ (i u)⁻¹ * z * τB b) h1⟩,
      by change tateH0Map hτB hτC p hp_eq (tateH0Mk τB hτB _) = tateH0Mk τC hτC c
         rw [tateH0Map_mk]; exact congrArg _ (Subtype.ext (by
           change p (i u⁻¹ * b) = c.1; rw [map_mul, (hexact _).mpr ⟨u⁻¹, rfl⟩, one_mul, hb]))⟩,
      fun ⟨y, hy⟩ ↦ QuotientGroup.induction_on y (fun b₀ hy ↦ ?_) hy⟩
    change tateH0Map hτB hτC p hp_eq (tateH0Mk τB hτB b₀) = tateH0Mk τC hτC c at hy
    rw [tateH0Map_mk, tateH0Mk_eq_iff] at hy; obtain ⟨z, hz⟩ := hy; obtain ⟨w, hw⟩ := hp_surj z
    obtain ⟨u, hu⟩ := (hexact (b * (b₀.1 * (w * τB w)⁻¹)⁻¹)).mp (by
      rw [map_mul, map_inv, map_mul, map_inv, map_mul, hp_eq, hw, hb, hz]; simp only [mul_inv,
        inv_inv]; exact (show c.1 * ((p b₀.1)⁻¹ * (p b₀.1 * c.1⁻¹)) =
        c.1 * c.1⁻¹ * ((p b₀.1)⁻¹ * p b₀.1) by ac_rfl).trans (by simp))
    refine ⟨u, hi_inj ?_⟩; change i (u * (τA u)⁻¹) = i a.1
    rw [map_mul, map_inv, hi_eq, hu, ha, map_mul, map_inv, map_mul, map_inv, map_mul,
      mem_involFixedSubgroup_iff.mp b₀.2, hτB w]; simp only [mul_inv, inv_inv]
    exact (show b * (b₀.1⁻¹ * (w * τB w)) * ((τB b)⁻¹ * (b₀.1 * ((τB w)⁻¹ * w⁻¹))) =
      b * (τB b)⁻¹ * (b₀.1⁻¹ * b₀.1) * (w * w⁻¹) * (τB w * (τB w)⁻¹) by ac_rfl).trans (by simp)
  · change tateH1Map hτA hτB i hi_eq (tateH1Mk τA hτA a) = 1 ↔ _
    rw [tateH1Map_mk, tateH1Mk_eq_one_iff]
    refine ⟨fun ⟨b, hb⟩ ↦ ⟨tateH0Mk τC hτC ⟨p b, by
        rw [mem_involFixedSubgroup_iff, ← hp_eq]
        have h1 : p (b * (τB b)⁻¹) = 1 := (congrArg p hb).trans ((hexact _).mpr ⟨a.1, rfl⟩)
        rw [map_mul, map_inv, mul_inv_eq_one] at h1; exact h1.symm⟩, hconn rfl hb.symm⟩,
      fun ⟨y, hy⟩ ↦ QuotientGroup.induction_on y (fun c hy ↦ ?_) hy⟩
    obtain ⟨a', b', hb', ha'⟩ := exists_conn_lift hτB i p hi_eq hp_eq hi_inj hp_surj hexact c
    change δ₀ (tateH0Mk τC hτC c) = tateH1Mk τA hτA a at hy
    rw [hconn hb' ha', ← mul_inv_eq_one, ← map_inv, ← map_mul, tateH1Mk_eq_one_iff] at hy
    obtain ⟨u, hu⟩ := hy; change u * (τA u)⁻¹ = a'.1 * a.1⁻¹ at hu; refine ⟨b' * (i u)⁻¹, ?_⟩
    have hu' : i u * (τB (i u))⁻¹ = i a'.1 * (i a.1)⁻¹ := by
      rw [← hi_eq, ← map_inv, ← map_mul, hu, map_mul, map_inv]
    change (b' * (i u)⁻¹) * (τB (b' * (i u)⁻¹))⁻¹ = i a.1; rw [map_mul, map_inv, mul_inv, inv_inv]
    exact (show b' * (i u)⁻¹ * ((τB b')⁻¹ * τB (i u)) =
      (b' * (τB b')⁻¹) * (i u * (τB (i u))⁻¹)⁻¹ by simp only [mul_inv, inv_inv]; ac_rfl).trans
      (by rw [← ha', hu', mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul])
end SixTermExactSequence
end CyclicTateCohomology

section HilbertNinetyAndNormFibers
variable {E : Type*} [Field E]

/-- **General Quadratic Hilbert's Theorem 90**: over any field $E$ with nontrivial involutive
$\sigma$, every $u \in E^\times$ with $u \sigma(u) = 1$ equals $e \sigma(e)^{-1}$. -/
theorem exists_mul_sigma_inv_eq {σ : E ≃+* E} (hσ : Function.Involutive σ)
    (hσ_ne : σ ≠ RingEquiv.refl E) {u : Eˣ} (hu : (u : E) * σ (u : E) = 1) :
    ∃ e : Eˣ, (e : E) * (σ (e : E))⁻¹ = (u : E) := by
  by_cases h1 : (1 : E) + (u : E) = 0
  · obtain ⟨x, hx⟩ : ∃ x : E, σ x ≠ x := by
      by_contra hall; push Not at hall; exact hσ_ne (RingEquiv.ext hall)
    have hdiff : x - σ x ≠ 0 := sub_ne_zero.mpr hx.symm
    refine ⟨Units.mk0 (x - σ x) hdiff, ?_⟩
    rw [Units.val_mk0, show σ (x - σ x) = -(x - σ x) by rw [map_sub, hσ x, neg_sub],
      inv_neg, mul_neg, mul_inv_cancel₀ hdiff, eq_neg_of_add_eq_zero_right h1]
  · refine ⟨Units.mk0 (1 + (u : E)) h1, ?_⟩
    have hmul : (u : E) * (1 + σ (u : E)) = 1 + (u : E) := by linear_combination hu
    have hne : 1 + σ (u : E) ≠ 0 := fun h0 ↦ h1 (by rw [h0, mul_zero] at hmul; exact hmul.symm)
    rw [Units.val_mk0, map_add, map_one, ← div_eq_mul_inv, div_eq_iff hne]; exact hmul.symm

/-- Multiplicative Galois involution $u \mapsto \sigma(u)$ on $E^\times$. -/
@[expose] def unitSigmaInvol (σ : E ≃+* E) : Eˣ ≃* Eˣ :=
  ⟨⟨Units.map σ.toRingHom.toMonoidHom, Units.map σ.symm.toRingHom.toMonoidHom,
    fun u ↦ Units.ext (σ.symm_apply_apply (u : E)),
    fun u ↦ Units.ext (σ.apply_symm_apply (u : E))⟩,
   fun a b ↦ map_mul (Units.map σ.toRingHom.toMonoidHom) a b⟩
theorem unitSigmaInvol_involutive {σ : E ≃+* E} (hσ : Function.Involutive σ) :
    Function.Involutive (unitSigmaInvol σ) := fun u ↦ Units.ext (hσ (u : E))
/-- Unitary involution $u \mapsto \sigma(u)^{-1}$ on $E^\times$. -/
@[expose] def unitUnitaryInvol (σ : E ≃+* E) : Eˣ ≃* Eˣ := invInvol (unitSigmaInvol σ)
theorem unitUnitaryInvol_involutive {σ : E ≃+* E} (hσ : Function.Involutive σ) :
    Function.Involutive (unitUnitaryInvol σ) := invInvol_involutive (unitSigmaInvol_involutive hσ)
/-- Unitary involution on the rank-$n$ diagonal torus $(E^\times)^n$. -/
@[expose] def torusUnitaryInvol (σ : E ≃+* E) (n : ℕ) : (Fin n → Eˣ) ≃* (Fin n → Eˣ) :=
  piInvol (fun _ : Fin n ↦ unitUnitaryInvol σ)
theorem torusUnitaryInvol_involutive {σ : E ≃+* E} (hσ : Function.Involutive σ) (n : ℕ) :
    Function.Involutive (torusUnitaryInvol σ n) :=
  piInvol_involutive (fun _ ↦ unitUnitaryInvol_involutive hσ)
theorem tateH1_unitSigmaInvol_subsingleton {σ : E ≃+* E} (hσ : Function.Involutive σ)
    (hσ_ne : σ ≠ RingEquiv.refl E) :
    Subsingleton (TateH1 (unitSigmaInvol σ) (unitSigmaInvol_involutive hσ)) :=
  have h1 (z : TateH1 (unitSigmaInvol σ) (unitSigmaInvol_involutive hσ)) : z = 1 :=
    QuotientGroup.induction_on z fun u ↦ (tateH1Mk_eq_one_iff u).mpr <| by
      obtain ⟨e, he⟩ := exists_mul_sigma_inv_eq hσ hσ_ne (by
        simpa [unitSigmaInvol, Units.val_mul] using
          congrArg Units.val (show u.1 * unitSigmaInvol σ u.1 = 1 from u.2))
      exact ⟨e, Units.ext (by
        simpa [involCoboundaryHom, unitSigmaInvol, Units.val_mul, Units.val_inv_eq_inv_val]
          using he)⟩
  ⟨fun x y ↦ by rw [h1 x, h1 y]⟩
private def mkFixedUnit (σ : E ≃+* E) (x : Eˣ) (hx : σ (x : E) = (x : E)) :
    (sigmaFixedSubfield σ)ˣ :=
  Units.mk0 ⟨(x : E), mem_sigmaFixedSubfield_iff.mpr hx⟩
    (fun h0 ↦ x.ne_zero (congrArg Subtype.val h0))
/-- Rank-$1$ unitary torus cohomology $H^1(T_u) \simeq_* F^\times / N(E^\times)$. -/
def tateH1UnitUnitaryEquivNormQuot (σ : E ≃+* E) (hσ : Function.Involutive σ) :
    TateH1 (unitUnitaryInvol σ) (unitUnitaryInvol_involutive hσ) ≃*
      (sigmaFixedSubfield σ)ˣ ⧸ sigmaNormSubgroup σ hσ := by
  let eF : involFixedSubgroup (unitSigmaInvol σ) ≃* (sigmaFixedSubfield σ)ˣ :=
    ⟨⟨fun u ↦ mkFixedUnit σ u.1 (congrArg Units.val (mem_involFixedSubgroup_iff.mp u.2)),
      fun d ↦ ⟨Units.mk0 ((d : sigmaFixedSubfield σ) : E) (fun h0 ↦ d.ne_zero (Subtype.ext h0)),
        mem_involFixedSubgroup_iff.mpr (Units.ext (mem_sigmaFixedSubfield_iff.mp d.val.2))⟩,
      fun _ ↦ Subtype.ext (Units.ext rfl), fun _ ↦ Units.ext (Subtype.ext rfl)⟩,
     fun _ _ ↦ Units.ext (Subtype.ext rfl)⟩
  let f := QuotientGroup.map ((involNormSubgroup (unitSigmaInvol σ)).subgroupOf _)
    (sigmaNormSubgroup σ hσ) eF.toMonoidHom (by
      rintro ⟨x, _⟩ ⟨u, hu⟩; rw [Subgroup.mem_comap, mem_sigmaNormSubgroup_iff]
      exact ⟨u, congrArg Units.val hu⟩)
  exact (tateH1InvInvolEquivTateH0 (unitSigmaInvol σ) (unitSigmaInvol_involutive hσ)).trans
    ⟨⟨f, QuotientGroup.map (sigmaNormSubgroup σ hσ)
        ((involNormSubgroup (unitSigmaInvol σ)).subgroupOf _) eF.symm.toMonoidHom (by
          intro d hd; rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
          obtain ⟨u, hu⟩ := mem_sigmaNormSubgroup_iff.mp hd; exact ⟨u, Units.ext hu⟩),
      fun x ↦ QuotientGroup.induction_on x fun u ↦ by
        change QuotientGroup.mk (eF.symm (eF u)) = _; rw [eF.symm_apply_apply],
      fun x ↦ QuotientGroup.induction_on x fun u ↦ by
        change QuotientGroup.mk (eF (eF.symm u)) = _; rw [eF.apply_symm_apply]⟩, map_mul f⟩
/-- Rank-$n$ diagonal unitary torus cohomology $H^1(T_u) \simeq_* (F^\times / N(E^\times))^n$. -/
def tateH1TorusUnitaryEquiv (σ : E ≃+* E) (hσ : Function.Involutive σ) (n : ℕ) :
    TateH1 (torusUnitaryInvol σ n) (torusUnitaryInvol_involutive hσ n) ≃*
      (Fin n → (sigmaFixedSubfield σ)ˣ ⧸ sigmaNormSubgroup σ hσ) :=
  (tateH1PiEquiv (fun _ : Fin n ↦ unitUnitaryInvol σ)
    (fun _ ↦ unitUnitaryInvol_involutive hσ)).trans
    (MulEquiv.piCongrRight fun _ ↦ tateH1UnitUnitaryEquivNormQuot σ hσ)
/-- **Diagonal norm surjectivity via Hilbert 90**. -/
theorem exists_diagonalGL_kottwitzNorm_eq {σ : E ≃+* E} (hσ : Function.Involutive σ)
    (hσ_ne : σ ≠ RingEquiv.refl E) {n : ℕ} {j lam : Fin n → Eˣ}
    (hγ : diagonalGL lam ∈ hermitianUnitarySubgroup σ (diagonalGL j)) :
    ∃ α : Fin n → Eˣ, kottwitzNorm σ (diagonalGL j) (diagonalGL α) = diagonalGL lam := by
  have hmem : diagonalGL lam ∈ sigmaUnitaryGroup σ (diagonalGL j)⁻¹ := by
    rwa [← (hermitianUnitary_and_cocycle_bridge σ (diagonalGL j) 1).1]
  rw [inv_diagonalGL_tnc, diagonalGL_mem_sigmaUnitaryGroup_diagonal_iff] at hmem
  choose α hα using fun i ↦ exists_mul_sigma_inv_eq hσ hσ_ne
    ((mul_comm (lam i : E) (σ (lam i : E))).trans (hmem i))
  refine ⟨α, ?_⟩; rw [(twistedAut_and_kottwitzNorm_diagonalGL σ j α).2]; congr 1; funext i
  exact Units.ext (by simpa [Units.val_mul, Units.coe_map, Units.val_inv_eq_inv_val] using hα i)
/-- Setoid of $\theta_J$-conjugacy on the norm fiber over $\gamma$. -/
@[expose] def normFiberSetoid {n : ℕ} (σ : E ≃+* E) (J : GL (Fin n) E)
    (γ : hermitianUnitarySubgroup σ J) : Setoid {δ : GL (Fin n) E // IsNormMatch σ J δ γ} :=
  ⟨fun x y ↦ IsThetaConj σ J x.1 y.1,
   ⟨fun x ↦ (thetaConjSetoid σ J).iseqv.refl x.1, fun h ↦ (thetaConjSetoid σ J).iseqv.symm h,
    fun h₁ h₂ ↦ (thetaConjSetoid σ J).iseqv.trans h₁ h₂⟩⟩
private lemma diag_twistedConj_eq_iff {n : ℕ} {σ : E ≃+* E} (hσ : Function.Involutive σ)
    {j α₁ α₂ lam : Fin n → Eˣ} (hj : ∀ i, σ (j i : E) = (j i : E)) (hlam : Function.Injective lam)
    (h1 : kottwitzNorm σ (diagonalGL j) (diagonalGL α₁) = diagonalGL lam)
    (h2 : kottwitzNorm σ (diagonalGL j) (diagonalGL α₂) = diagonalGL lam) :
    IsThetaConj σ (diagonalGL j) (diagonalGL α₁) (diagonalGL α₂) ↔
      ∀ i : Fin n, ∃ t : Eˣ, (t : E) * σ (t : E) * (α₁ i : E) = (α₂ i : E) := by
  have hinv (u : Eˣ) : (((Units.map σ.toRingHom.toMonoidHom u⁻¹)⁻¹ : Eˣ) : E) = σ (u : E) := by
    rw [← map_inv, inv_inv]; rfl
  have hdiag (t : Fin n → Eˣ) : twistedConj σ (diagonalGL j) (diagonalGL t) (diagonalGL α₁) =
      diagonalGL (fun i ↦ t i * α₁ i * (Units.map σ.toRingHom.toMonoidHom (t i)⁻¹)⁻¹) := by
    rw [twistedConj_eq, (twistedAut_and_kottwitzNorm_diagonalGL σ j t).1, inv_diagonalGL_tnc,
      diagonalGL_mul_tnc, diagonalGL_mul_tnc]
  refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun ht ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := (mem_glCentralizer_diagonalGL_iff hlam).mp (by
      rw [mem_glCentralizer_iff_conj, ← h1,
        ← kottwitzNorm_twistedConj hσ (diag_isSigmaHermitian_val_eq hj) h, hh, h2, h1])
    rw [hdiag] at hh; exact fun i ↦ ⟨t i, by
      simpa [Units.val_mul, hinv (t i), mul_assoc, mul_comm, mul_left_comm] using
        congrArg Units.val (diagonalGL_entry_eq hh i)⟩
  · choose t ht using ht; refine ⟨diagonalGL t, ?_⟩
    rw [hdiag]; congr 1; funext i; apply Units.ext
    simpa [Units.val_mul, hinv (t i), mul_assoc, mul_comm, mul_left_comm] using ht i
private lemma normQuot_ratio_eq_iff {σ : E ≃+* E} {hσ : Function.Involutive σ} {a b c : Eˣ}
    (ha : σ ((a * c⁻¹ : Eˣ) : E) = ((a * c⁻¹ : Eˣ) : E))
    (hb : σ ((b * c⁻¹ : Eˣ) : E) = ((b * c⁻¹ : Eˣ) : E)) :
    (QuotientGroup.mk (s := sigmaNormSubgroup σ hσ) (mkFixedUnit σ (a * c⁻¹) ha) =
      QuotientGroup.mk (mkFixedUnit σ (b * c⁻¹) hb)) ↔
      ∃ t : Eˣ, (t : E) * σ (t : E) * (a : E) = (b : E) := by
  rw [QuotientGroup.eq, mem_sigmaNormSubgroup_iff]
  have hval : ((((mkFixedUnit σ (a * c⁻¹) ha)⁻¹ * mkFixedUnit σ (b * c⁻¹) hb :
      (sigmaFixedSubfield σ)ˣ) : sigmaFixedSubfield σ) : E) = (a : E)⁻¹ * (b : E) := by
    rw [Units.val_mul, Subfield.coe_mul, Units.val_inv_eq_inv_val, Subfield.coe_inv]
    change ((a * c⁻¹ : Eˣ) : E)⁻¹ * ((b * c⁻¹ : Eˣ) : E) = _
    rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv]
    field_simp [a.ne_zero, c.ne_zero]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [hval] at ht; rw [ht]; field_simp [a.ne_zero]⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, by rw [hval]; field_simp [a.ne_zero]; linear_combination ht⟩⟩
section NormFiberAndLocalKottwitz
variable {n : ℕ} (σ : E ≃+* E) (hσ : Function.Involutive σ) {j lam : Fin n → Eˣ}
  (hj : ∀ i : Fin n, σ (j i : E) = (j i : E)) (hlam : Function.Injective lam)
include hj hlam in
/-- **Exact Torus $H^1$ Norm-Fiber Enumeration** (Labesse 1999; Kottwitz–Shelstad 1999, §3.3). -/
def normFiberEquivNormQuot {α₀ : Fin n → Eˣ}
    (hγ : diagonalGL lam ∈ hermitianUnitarySubgroup σ (diagonalGL j))
    (hα₀ : kottwitzNorm σ (diagonalGL j) (diagonalGL α₀) = diagonalGL lam) :
    Quotient (normFiberSetoid σ (diagonalGL j) ⟨diagonalGL lam, hγ⟩) ≃
      (Fin n → (sigmaFixedSubfield σ)ˣ ⧸ sigmaNormSubgroup σ hσ) := by
  let Fib := {δ : GL (Fin n) E // IsNormMatch σ (diagonalGL j) δ ⟨diagonalGL lam, hγ⟩}
  have hdiag (x : Fib) : ∃ α : Fin n → Eˣ, IsThetaConj σ (diagonalGL j) x.1 (diagonalGL α) ∧
      kottwitzNorm σ (diagonalGL j) (diagonalGL α) = diagonalGL lam := by
    obtain ⟨g, hg⟩ := x.2
    have hN : kottwitzNorm σ (diagonalGL j) (twistedConj σ (diagonalGL j) g x.1) =
        diagonalGL lam := by rw [kottwitzNorm_twistedConj hσ (diag_isSigmaHermitian_val_eq hj), hg]
    obtain ⟨α, hαeq, _⟩ := exists_diagonalGL_of_kottwitzNorm_eq_diagonalGL hσ hj hlam hγ hN
    exact ⟨α, ⟨g, hαeq⟩, hαeq ▸ hN⟩
  have hfix {α : Fin n → Eˣ} (hα : kottwitzNorm σ (diagonalGL j) (diagonalGL α) = diagonalGL lam)
      (i : Fin n) : σ ((α i * (α₀ i)⁻¹ : Eˣ) : E) = ((α i * (α₀ i)⁻¹ : Eˣ) : E) := by
    have h1 := congrArg Units.val (diagonalGL_entry_eq
      (((twistedAut_and_kottwitzNorm_diagonalGL σ j α).2.symm.trans (hα.trans hα₀.symm)).trans
        (twistedAut_and_kottwitzNorm_diagonalGL σ j α₀).2) i)
    have hσne (u : Eˣ) : σ (u : E) ≠ 0 :=
      fun h0 ↦ u.ne_zero (σ.injective (h0.trans (map_zero σ).symm))
    simp only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Units.val_inv_eq_inv_val, map_inv₀] at h1 ⊢
    change (α i : E) * (σ (α i : E))⁻¹ = (α₀ i : E) * (σ (α₀ i : E))⁻¹ at h1
    rw [map_mul, map_inv₀]; field_simp [hσne (α i), hσne (α₀ i), (α₀ i).ne_zero] at h1 ⊢
    linear_combination -h1
  let toQ (x : Fib) : Fin n → (sigmaFixedSubfield σ)ˣ ⧸ sigmaNormSubgroup σ hσ := fun i ↦
    QuotientGroup.mk (mkFixedUnit σ _ (hfix (Classical.choose_spec (hdiag x)).2 i))
  have hwd (x y : Fib) : IsThetaConj σ (diagonalGL j) x.1 y.1 ↔ toQ x = toQ y := by
    have he := (thetaConjSetoid σ (diagonalGL j)).iseqv
    rw [show IsThetaConj σ (diagonalGL j) x.1 y.1 ↔
        IsThetaConj σ (diagonalGL j) (diagonalGL (Classical.choose (hdiag x)))
          (diagonalGL (Classical.choose (hdiag y))) from
        ⟨fun h ↦ he.trans (he.symm (Classical.choose_spec (hdiag x)).1)
          (he.trans h (Classical.choose_spec (hdiag y)).1),
         fun h ↦ he.trans (Classical.choose_spec (hdiag x)).1
          (he.trans h (he.symm (Classical.choose_spec (hdiag y)).1))⟩,
      diag_twistedConj_eq_iff hσ hj hlam (Classical.choose_spec (hdiag x)).2
        (Classical.choose_spec (hdiag y)).2, funext_iff]
    exact forall_congr' fun i ↦ (normQuot_ratio_eq_iff _ _).symm
  refine Equiv.ofBijective (Quotient.lift toQ fun x y h ↦ (hwd x y).mp h)
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun x y h' ↦ Quotient.sound ((hwd x y).mpr h')) h,
     fun q ↦ ?_⟩
  choose r hr using fun i : Fin n ↦ QuotientGroup.mk_surjective (q i)
  let α : Fin n → Eˣ := fun i ↦
    Units.mk0 ((r i : sigmaFixedSubfield σ) : E) (fun h0 ↦ (r i).ne_zero (Subtype.ext h0)) * α₀ i
  have hαN : kottwitzNorm σ (diagonalGL j) (diagonalGL α) = diagonalGL lam := by
    rw [(twistedAut_and_kottwitzNorm_diagonalGL σ j α).2, ← hα₀,
      (twistedAut_and_kottwitzNorm_diagonalGL σ j α₀).2]; congr 1; funext i; apply Units.ext
    have hrne : ((r i : sigmaFixedSubfield σ) : E) ≠ 0 := fun h0 ↦ (r i).ne_zero (Subtype.ext h0)
    simp only [α, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Units.val_inv_eq_inv_val, map_inv₀, map_mul, Units.val_mk0, mul_inv]
    change ((r i : sigmaFixedSubfield σ) : E) * (α₀ i : E) *
        ((σ ((r i : sigmaFixedSubfield σ) : E))⁻¹ * (σ (α₀ i : E))⁻¹) =
      (α₀ i : E) * (σ (α₀ i : E))⁻¹
    rw [mem_sigmaFixedSubfield_iff.mp (r i).val.2]; field_simp [hrne]
  let x : Fib := ⟨diagonalGL α, ⟨1, by rw [hαN]; simp⟩⟩
  refine ⟨Quotient.mk _ x, funext fun i ↦ ?_⟩
  change toQ x i = q i; dsimp only [toQ]
  rw [← (normQuot_ratio_eq_iff (hfix hαN i) _).mpr ((diag_twistedConj_eq_iff hσ hj hlam hαN
    (Classical.choose_spec (hdiag x)).2).mp (Classical.choose_spec (hdiag x)).1 i), ← hr i]
  congr 1; apply Units.ext; apply Subtype.ext
  change ((α i * (α₀ i)⁻¹ : Eˣ) : E) = ((r i : sigmaFixedSubfield σ) : E); simp [α]
/-- **Cohomological Norm-Fiber Bijection**: `NormFiber(γ) / ~_θ ≃ H¹(ℤ/2ℤ, T_u)`. -/
def normFiberEquivTateH1 {α₀ : Fin n → Eˣ}
    (hγ : diagonalGL lam ∈ hermitianUnitarySubgroup σ (diagonalGL j))
    (hα₀ : kottwitzNorm σ (diagonalGL j) (diagonalGL α₀) = diagonalGL lam) :
    Quotient (normFiberSetoid σ (diagonalGL j) ⟨diagonalGL lam, hγ⟩) ≃
      TateH1 (torusUnitaryInvol σ n) (torusUnitaryInvol_involutive hσ n) :=
  (normFiberEquivNormQuot σ hσ hj hlam hγ hα₀).trans (tateH1TorusUnitaryEquiv σ hσ n).symm
/-- Local Kottwitz invariant in $H^1(\mathbb{Z}/2\mathbb{Z}, T_u)$ for a stable conjugate. -/
def localKottwitzTateInv (hγ : diagonalGL lam ∈ sigmaUnitaryGroup σ (diagonalGL j))
    (g : GL (Fin n) E) (hg : g * diagonalGL lam * g⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j)) :
    TateH1 (torusUnitaryInvol σ n) (torusUnitaryInvol_involutive hσ n) :=
  (tateH1TorusUnitaryEquiv σ hσ n).symm (diagKottwitzInv σ hσ hj hlam hγ g hg).1
/-- Pairwise local Kottwitz cocycle invariant $\mathrm{inv}_v(\gamma_1, \gamma_2) \in H^1(T_u)$. -/
def localKottwitzPairInv (hγ : diagonalGL lam ∈ sigmaUnitaryGroup σ (diagonalGL j))
    {g₁ g₂ : GL (Fin n) E}
    (hg₁ : g₁ * diagonalGL lam * g₁⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j))
    (hg₂ : g₂ * diagonalGL lam * g₂⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j)) :
    TateH1 (torusUnitaryInvol σ n) (torusUnitaryInvol_involutive hσ n) :=
  (localKottwitzTateInv σ hσ hj hlam hγ g₁ hg₁)⁻¹ * localKottwitzTateInv σ hσ hj hlam hγ g₂ hg₂
theorem localKottwitzPairInv_cocycle_laws (hγ : diagonalGL lam ∈ sigmaUnitaryGroup σ (diagonalGL j))
    {g₁ g₂ g₃ : GL (Fin n) E}
    (hg₁ : g₁ * diagonalGL lam * g₁⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j))
    (hg₂ : g₂ * diagonalGL lam * g₂⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j))
    (hg₃ : g₃ * diagonalGL lam * g₃⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j)) :
    let inv := fun {x y} hx hy ↦ localKottwitzPairInv σ hσ hj hlam hγ (g₁ := x) (g₂ := y) hx hy
    inv hg₁ hg₁ = 1 ∧ inv hg₂ hg₁ = (inv hg₁ hg₂)⁻¹ ∧ inv hg₂ hg₁ = inv hg₁ hg₂ ∧
      inv hg₁ hg₃ = inv hg₁ hg₂ * inv hg₂ hg₃ ∧
      (inv hg₁ hg₂ = 1 ↔ IsRationallyConj σ (diagonalGL j)
        ⟨g₁ * diagonalGL lam * g₁⁻¹, hg₁⟩ ⟨g₂ * diagonalGL lam * g₂⁻¹, hg₂⟩) := by
  intro inv
  have hsymm : inv hg₂ hg₁ = (inv hg₁ hg₂)⁻¹ := by dsimp only [inv, localKottwitzPairInv]; group
  refine ⟨inv_mul_cancel _, hsymm, hsymm.trans (inv_eq_of_mul_eq_one_right
      (by rw [← sq]; exact (tateH1_and_H0_sq_eq_one _).1 _)),
    by dsimp only [inv, localKottwitzPairInv]; group, by
    rw [show inv hg₁ hg₂ = (localKottwitzTateInv σ hσ hj hlam hγ g₁ hg₁)⁻¹ *
      localKottwitzTateInv σ hσ hj hlam hγ g₂ hg₂ from rfl, inv_mul_eq_one, localKottwitzTateInv,
      localKottwitzTateInv, (tateH1TorusUnitaryEquiv σ hσ n).symm.injective.eq_iff,
      ← Subtype.ext_iff, ← isRationallyConj_iff_diagKottwitzInv_eq σ hσ hj hlam hγ hg₁ hg₂]⟩
end NormFiberAndLocalKottwitz
end HilbertNinetyAndNormFibers

/-! ### 4. Global Kottwitz Product Obstruction, Hasse Principle, and Adelic Norm-Fiber
Decomposition -/

section GlobalKottwitzHasseAndAdelicFiber
/-- Adelic class fiber supported inside a finite place set $S$. -/
@[expose] def AdelicClassFiber (V A : Type*) [CommGroup A] (S : Finset V) : Subgroup (V → A) where
  carrier := {s | ∀ v, v ∉ S → s v = 1}; one_mem' _ _ := rfl
  mul_mem' ha hb v hv := by simp [ha v hv, hb v hv]
  inv_mem' ha v hv := by simp [ha v hv]
/-- Restricted adelic fiber of tuples with finite multiplicative support. -/
@[expose] def RestrictedAdelicFiber (V A : Type*) [CommGroup A] : Subgroup (V → A) where
  carrier := {s | (Function.mulSupport s).Finite}; one_mem' := by simp
  mul_mem' ha hb := (ha.union hb).subset (Function.mulSupport_mul _ _)
  inv_mem' ha := by simpa [Function.mulSupport_inv] using ha
theorem adelicClassFiber_le_restricted {V A : Type*} [CommGroup A] (S : Finset V) :
    AdelicClassFiber V A S ≤ RestrictedAdelicFiber V A := fun _ hs ↦
  S.finite_toSet.subset fun v hv ↦ by_contra fun hS ↦ hv (hs v hS)
/-- **Global Kottwitz obstruction homomorphism** $\mathrm{obs}((s_v)_v) = \prod'_v s_v$. -/
def adelicKottwitzObsHom (V A : Type*) [CommGroup A] : RestrictedAdelicFiber V A →* A where
  toFun s := ∏ᶠ v : V, s.1 v; map_one' := by simp
  map_mul' a b := finprod_mul_distrib a.2 b.2
/-- **Globally rational kernel** $\ker(\mathrm{obs}_S)$ inside `AdelicClassFiber V A S`. -/
@[expose] def adelicGlobalKer (V A : Type*) [CommGroup A] (S : Finset V) :
    Subgroup (AdelicClassFiber V A S) :=
  ((adelicKottwitzObsHom V A).comp (Subgroup.inclusion (adelicClassFiber_le_restricted S))).ker
/-- **Adelic character-orthogonality rationality projector** $\Pi_S(s)$. -/
def adelicRationalProjector (A : Type*) [CommGroup A] [Fintype A] {V : Type*} (S : Finset V)
    (s : V → A) : ℂ :=
  (Fintype.card A : ℂ)⁻¹ * ∑ κ ∈ kottwitzDualFinset A, ∏ v ∈ S, (κ (s v) : ℂ)

variable {V A : Type*} [CommGroup A]
/-- Canonical isomorphism between `AdelicClassFiber V A S` and finite tuples `S → A`. -/
def adelicClassFiberEquivFinFun [DecidableEq V] (S : Finset V) :
    AdelicClassFiber V A S ≃* (S → A) :=
  ⟨⟨fun s v ↦ s.1 v.1,
    fun f ↦ ⟨fun v ↦ if hv : v ∈ S then f ⟨v, hv⟩ else 1, fun _ hv ↦ by simp [hv]⟩,
    fun s ↦ Subtype.ext <| funext fun v ↦ by
      by_cases hv : v ∈ S <;> [simp [hv]; simp [hv, s.2 v hv]],
    fun _ ↦ funext fun ⟨_, hv⟩ ↦ by simp [hv]⟩, fun _ _ ↦ rfl⟩
theorem adelicKottwitzObsHom_eq_finsetProd {s : RestrictedAdelicFiber V A} {S : Finset V}
    (hS : ∀ v, v ∉ S → s.1 v = 1) : adelicKottwitzObsHom V A s = ∏ v ∈ S, s.1 v :=
  finprod_eq_prod_of_mulSupport_subset s.1 fun v hv ↦ by_contra fun h ↦ hv (hS v h)
theorem adelicKottwitzObsHom_enlarge_and_mulSingle [DecidableEq V] {S T : Finset V} (hST : S ⊆ T)
    (s : AdelicClassFiber V A S) (v₀ : V) (a : A) :
    AdelicClassFiber V A S ≤ AdelicClassFiber V A T ∧
      adelicKottwitzObsHom V A ⟨s.1, adelicClassFiber_le_restricted S s.2⟩ = ∏ v ∈ T, s.1 v ∧
      adelicKottwitzObsHom V A ⟨Pi.mulSingle v₀ a, (Set.finite_singleton v₀).subset fun v hv ↦ by
        by_contra h
        exact Function.mem_mulSupport.mp hv (by simp [show v ≠ v₀ from h])⟩ = a :=
  ⟨fun _ hs v hv ↦ hs v fun hS ↦ hv (hST hS),
   adelicKottwitzObsHom_eq_finsetProd (fun v hv ↦ s.2 v fun hS ↦ hv (hST hS)),
   by rw [adelicKottwitzObsHom_eq_finsetProd (S := {v₀}) (fun v hv ↦ by
        simp [Finset.notMem_singleton.mp hv])]; simp⟩
/-- **Kottwitz Hasse Principle for $|S| \le 1$**: single-place invariants must be trivial. -/
theorem adelicKottwitzObsHom_eq_one_iff_eq_one_of_card_le_one {S : Finset V} (hcard : S.card ≤ 1)
    (s : AdelicClassFiber V A S) :
    adelicKottwitzObsHom V A ⟨s.1, adelicClassFiber_le_restricted S s.2⟩ = 1 ↔ s = 1 := by
  refine ⟨fun h ↦ Subtype.ext <| funext fun v ↦ ?_, fun h ↦ by subst h; exact map_one _⟩
  rw [adelicKottwitzObsHom_eq_finsetProd (fun w hw ↦ s.2 w hw)] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · exact s.2 v (by rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty v)
  · obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp h1
    by_cases hv : v = v₀
    · subst hv; simpa using h
    · exact s.2 v (Finset.notMem_singleton.mpr hv)
theorem mem_adelicGlobalKer_iff {S : Finset V} {s : AdelicClassFiber V A S} :
    s ∈ adelicGlobalKer V A S ↔ ∏ v ∈ S, s.1 v = 1 := by
  change adelicKottwitzObsHom V A ⟨s.1, adelicClassFiber_le_restricted S s.2⟩ = 1 ↔ _
  rw [adelicKottwitzObsHom_eq_finsetProd (fun w hw ↦ s.2 w hw)]
/-- Reciprocity isomorphism $\ker(\mathrm{obs}_S) \simeq_* ((S \setminus \{v_0\}) \to A)$. -/
def adelicGlobalKerEquivErase [DecidableEq V] {S : Finset V} {v₀ : V} (hv₀ : v₀ ∈ S) :
    adelicGlobalKer V A S ≃* (↑(S.erase v₀) → A) where
  toFun s v := s.1.1 v.1
  invFun f := ⟨⟨fun v ↦ if hv : v ∈ S.erase v₀ then f ⟨v, hv⟩ else
      if v = v₀ then (∏ w : ↑(S.erase v₀), f w)⁻¹ else 1, fun v hv ↦ by
        simp [show v ∉ S.erase v₀ from fun h ↦ hv (Finset.mem_of_mem_erase h),
          show v ≠ v₀ from fun h ↦ hv (h ▸ hv₀)]⟩, by
    rw [mem_adelicGlobalKer_iff, ← Finset.mul_prod_erase S _ hv₀]
    simp only [Finset.notMem_erase v₀ S, ↓reduceDIte, ↓reduceIte]
    rw [show (∏ w ∈ S.erase v₀, if hw : w ∈ S.erase v₀ then f ⟨w, hw⟩ else
        if w = v₀ then (∏ u : ↑(S.erase v₀), f u)⁻¹ else 1) = ∏ u : ↑(S.erase v₀), f u by
      rw [← Finset.prod_attach (S.erase v₀)]; exact Finset.prod_congr rfl fun u _ ↦ by simp [u.2],
      inv_mul_cancel]⟩
  left_inv s := Subtype.ext <| Subtype.ext <| funext fun v ↦ by
    by_cases hv : v ∈ S.erase v₀
    · simp [hv]
    · by_cases hv0 : v = v₀
      · subst hv0; simp only [hv, ↓reduceDIte, ↓reduceIte]
        rw [show (∏ w : ↑(S.erase v), s.1.1 w.1) = ∏ w ∈ S.erase v, s.1.1 w from
          Finset.prod_attach (S.erase v) fun w ↦ s.1.1 w]
        exact (eq_inv_of_mul_eq_one_left ((Finset.mul_prod_erase S _ hv₀).trans
          (mem_adelicGlobalKer_iff.mp s.2))).symm
      · simp only [hv, hv0, ↓reduceDIte, ↓reduceIte]
        exact (s.1.2 v fun hS ↦ hv (Finset.mem_erase.mpr ⟨hv0, hS⟩)).symm
  right_inv _ := funext fun ⟨_, hv⟩ ↦ by simp [hv]
  map_mul' _ _ := rfl
theorem natCard_adelicGlobalKer {S : Finset V} (hS : S.Nonempty) :
    Nat.card (adelicGlobalKer V A S) = (Nat.card A) ^ (S.card - 1) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hS
  rw [Nat.card_congr (adelicGlobalKerEquivErase hv₀).toEquiv, Nat.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem hv₀]
theorem natCard_adelicGlobalKer_signNormKernel {S : Finset V} (hS : S.Nonempty) (n : ℕ) :
    Nat.card (adelicGlobalKer V (SignNormKernel (n + 1)) S) = 2 ^ (n * (S.card - 1)) := by
  rw [natCard_adelicGlobalKer hS, natCard_signNormKernel_succ, ← pow_mul]
theorem adelicGlobalKer_iff_globalKottwitzObs_eq_one [Finite A] (S : Finset V)
    (s : AdelicClassFiber V A S) :
    (s ∈ adelicGlobalKer V A S ↔ globalKottwitzObs S s.1 = 1) ∧
      (s ∈ adelicGlobalKer V A S ↔ ∀ κ : A →* ℂˣ, ∏ v ∈ S, (κ (s.1 v) : ℂ) = 1) := by
  have := Fintype.ofFinite A
  have hker : s ∈ adelicGlobalKer V A S ↔ ∀ κ : A →* ℂˣ, ∏ v ∈ S, κ (s.1 v) = 1 := by
    rw [mem_adelicGlobalKer_iff]
    refine ⟨fun h κ ↦ by rw [← map_prod, h, map_one], fun h ↦ by_contra fun hne ↦ ?_⟩
    obtain ⟨κ, hκ⟩ := exists_char_apply_ne_one hne; exact hκ (by rw [map_prod]; exact h κ)
  exact ⟨hker.trans (globalKottwitzObs_eq_one_iff_forall_char S s.1).symm,
    hker.trans <| forall_congr' fun κ ↦ by
      rw [← Units.val_eq_one]; exact iff_of_eq (congrArg (· = 1) (map_prod (Units.coeHom ℂ) _ S))⟩
theorem adelicRationalProjector_eq_indicator [Fintype A] [DecidableEq A] (S : Finset V)
    (s : V → A) : adelicRationalProjector A S s = if ∏ v ∈ S, s v = 1 then (1 : ℂ) else 0 := by
  have hprod (κ : A →* ℂˣ) : (∏ v ∈ S, (κ (s v) : ℂ)) = (κ (∏ v ∈ S, s v) : ℂ) := by
    change (∏ v ∈ S, Units.coeHom ℂ (κ (s v))) = Units.coeHom ℂ (κ (∏ v ∈ S, s v))
    rw [map_prod, map_prod]
  have hcard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold adelicRationalProjector
  rw [Finset.sum_congr rfl fun κ _ ↦ hprod κ, sum_dual_char_eq_ite]; split_ifs <;> simp [hcard]
theorem adelicRationalProjector_invariance [Fintype A] {S T : Finset V} (hST : S ⊆ T)
    (s : AdelicClassFiber V A S) {e : V → ℤˣ} (he : ∏ v ∈ S, e v = 1) :
    adelicRationalProjector A T s.1 = adelicRationalProjector A S s.1 ∧
      (Fintype.card A : ℂ)⁻¹ *
        ∑ κ ∈ kottwitzDualFinset A, ∏ v ∈ S, kottwitzRescale (e v) (κ (s.1 v) : ℂ) =
        adelicRationalProjector A S s.1 := by
  classical
  refine ⟨by rw [adelicRationalProjector_eq_indicator, adelicRationalProjector_eq_indicator,
      ← adelicKottwitzObsHom_eq_finsetProd (s := ⟨s.1, adelicClassFiber_le_restricted S s.2⟩)
        (fun v hv ↦ s.2 v fun hS ↦ hv (hST hS)),
      ← adelicKottwitzObsHom_eq_finsetProd (s := ⟨s.1, adelicClassFiber_le_restricted S s.2⟩)
        (fun w hw ↦ s.2 w hw)], ?_⟩
  unfold adelicRationalProjector; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ prod_kottwitzRescale_eq_of_prod_eq_one S he _
theorem adelicOrbitalRational_projection [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    [DecidableEq (A →* ℂˣ)] (O : V → A → ℂ) :
    (∑ s ∈ Finset.univ.filter (fun s : V → A ↦ globalKottwitzObs Finset.univ s = 1),
        ∏ v : V, O v (s v)) =
      (Fintype.card A : ℂ)⁻¹ * ((∏ v : V, stableOrbitSum (O v)) +
        ∑ κ ∈ (kottwitzDualFinset A).erase 1, ∏ v : V, kappaOrbitSum id (O v) κ) := by
  rw [global_stabilization_sum_ker_obs O,
    ← Finset.add_sum_erase _ _ (mem_kottwitzDualFinset (1 : A →* ℂˣ))]
  simp only [kappaOrbitSum_one]
end GlobalKottwitzHasseAndAdelicFiber

/-! ### 5. Explicit Low-Rank Realizations ($n = 1, 2, 3$) and Sharpness Counterexamples -/

section LowRankRealizationsAndSharpness

/-- Transparent complex conjugation automorphism on $\mathbb{C}$ and non-norm $-1$. -/
@[expose] def complexStarRingEquiv : ℂ ≃+* ℂ :=
  ⟨⟨starRingEnd ℂ, starRingEnd ℂ, Complex.conj_conj, Complex.conj_conj⟩,
   map_mul (starRingEnd ℂ), map_add (starRingEnd ℂ)⟩
theorem complexStarRingEquiv_laws :
    Function.Involutive complexStarRingEquiv ∧ complexStarRingEquiv ≠ RingEquiv.refl ℂ ∧
      (-1 : (sigmaFixedSubfield complexStarRingEquiv)ˣ) ∉
        sigmaNormSubgroup complexStarRingEquiv Complex.conj_conj :=
  ⟨Complex.conj_conj, fun h ↦ by
    have hI : starRingEnd ℂ Complex.I = Complex.I := congrArg (fun e : ℂ ≃+* ℂ ↦ e Complex.I) h
    rw [Complex.conj_I] at hI; have him := congrArg Complex.im hI; norm_num at him,
   fun h ↦ by
    obtain ⟨u, hu⟩ := mem_sigmaNormSubgroup_iff.mp h
    have hre := congrArg Complex.re ((Complex.mul_conj (u : ℂ)).symm.trans hu)
    simp at hre; linarith [Complex.normSq_nonneg (u : ℂ)]⟩
private lemma not_exists_complex_norm_eq_neg_one :
    ¬ ∃ t : ℂˣ, (t : ℂ) * starRingEnd ℂ (t : ℂ) = -1 := fun ⟨t, ht⟩ ↦
  complexStarRingEquiv_laws.2.2 (mem_sigmaNormSubgroup_iff.mpr ⟨t, ht⟩)
private lemma complex_I_div_conj :
    ((1 : ℂ) + Complex.I) * (1 + -Complex.I)⁻¹ = Complex.I ∧
      ((1 : ℂ) - Complex.I) * (1 + Complex.I)⁻¹ = -Complex.I :=
  ⟨by rw [← div_eq_mul_inv, div_eq_iff (fun h ↦ by have := congrArg Complex.re h; simp at this)]
      linear_combination Complex.I_sq,
   by rw [← div_eq_mul_inv, div_eq_iff (fun h ↦ by have := congrArg Complex.re h; simp at this)]
      linear_combination Complex.I_sq⟩

/-- **Rank-1 Realization (Hilbert 90 $\mathbb{C}^\times \to S^1$)**: explicit norm formulas,
surjectivity onto $S^1$, $H^1(\mathbb{Z}/2\mathbb{Z}, \mathbb{C}^\times) = 1$, and $[-1] \ne 1$. -/
theorem rankOne_kottwitzNorm_and_hilbert90 :
    let σ := complexStarRingEquiv; let hσ := complexStarRingEquiv_laws.1
    (∀ z : ℂˣ, kottwitzNorm σ (diagonalGL ![1]) (diagonalGL ![z]) =
        diagonalGL ![z * (unitSigmaInvol σ z)⁻¹] ∧
      ‖(z : ℂ) * (starRingEnd ℂ (z : ℂ))⁻¹‖ = 1 ∧
      (unitaryCocycleNorm σ (diagonalGL ![1]) (diagonalGL ![z])).val 0 0 =
        (Complex.normSq (z : ℂ) : ℂ)) ∧
    (∀ u : ℂˣ, ‖(u : ℂ)‖ = 1 →
      ∃ z : ℂˣ, kottwitzNorm σ (diagonalGL ![1]) (diagonalGL ![z]) = diagonalGL ![u]) ∧
    Subsingleton (TateH1 (unitSigmaInvol σ) (unitSigmaInvol_involutive hσ)) ∧
    tateH1Mk (unitUnitaryInvol σ) (unitUnitaryInvol_involutive hσ)
      ⟨(-1 : ℂˣ), by change (-1 : ℂˣ) * (unitSigmaInvol σ (-1))⁻¹ = 1
                     ext; simp [unitSigmaInvol, σ, complexStarRingEquiv]⟩ ≠ 1 := by
  intro σ hσ
  refine ⟨fun z ↦ ⟨by
      rw [(twistedAut_and_kottwitzNorm_diagonalGL σ ![1] ![z]).2]; congr 1; funext i; fin_cases i
      ext; simp [unitSigmaInvol, Units.val_mul, Units.coe_map, Units.val_inv_eq_inv_val],
    by rw [norm_mul, norm_inv, Complex.norm_conj, mul_inv_cancel₀ (norm_ne_zero_iff.mpr z.ne_zero)],
    by rw [coe_unitaryCocycleNorm, inv_diagonalGL_tnc, coe_diagonalGL, coe_diagonalGL]
       simp [σ, complexStarRingEquiv, Matrix.mul_apply, Complex.mul_conj]⟩,
    fun u hu ↦ by
      obtain ⟨z, hz⟩ := exists_mul_sigma_inv_eq hσ complexStarRingEquiv_laws.2.1 (by
        change (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one])
      refine ⟨z, ?_⟩; rw [(twistedAut_and_kottwitzNorm_diagonalGL σ ![1] ![z]).2]; congr 1
      funext i; fin_cases i; apply Units.ext
      simpa [σ, complexStarRingEquiv, Units.val_mul, Units.coe_map, Units.val_inv_eq_inv_val]
        using hz,
    tateH1_unitSigmaInvol_subsingleton hσ complexStarRingEquiv_laws.2.1,
    by rw [ne_eq, tateH1Mk_eq_one_iff]; rintro ⟨t, ht⟩
       exact not_exists_complex_norm_eq_neg_one ⟨t, by
         simpa [involCoboundaryHom, unitUnitaryInvol, invInvol, unitSigmaInvol, σ,
           complexStarRingEquiv, Units.val_mul] using congrArg Units.val ht⟩⟩
/-- **Rank-2 Realization ($\mathrm{U}(2)$ Norm Fibers)**: four non-$\theta$-conjugate lifts of
$\gamma_2 = \mathrm{diag}(i, -i) \in \mathrm{U}(I_2)$. -/
theorem rankTwo_U2_normFiber_four_classes :
    let σ := complexStarRingEquiv; let j : Fin 2 → ℂˣ := fun _ ↦ 1
    let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero; let lam : Fin 2 → ℂˣ := ![uI, -uI]
    let α₀ : Fin 2 → ℂˣ := ![Units.mk0 (1 + Complex.I) (by simp [Complex.ext_iff]),
      Units.mk0 (1 - Complex.I) (by simp [Complex.ext_iff])]
    let lift (ε : Fin 2 → ℤˣ) : GL (Fin 2) ℂ :=
      diagonalGL (fun k ↦ Units.map (Int.castRingHom ℂ).toMonoidHom (ε k) * α₀ k)
    Function.Injective lam ∧ diagonalGL lam ∈ hermitianUnitarySubgroup σ (diagonalGL j) ∧
      (∀ ε : Fin 2 → ℤˣ, kottwitzNorm σ (diagonalGL j) (lift ε) = diagonalGL lam) ∧
      (∀ ε₁ ε₂ : Fin 2 → ℤˣ, IsThetaConj σ (diagonalGL j) (lift ε₁) (lift ε₂) ↔ ε₁ = ε₂) := by
  intro σ j uI lam α₀ lift
  have hlam : Function.Injective lam := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl |
      (exfalso; have := congrArg (fun u : ℂˣ ↦ Complex.im (u : ℂ)) hab; norm_num [lam, uI] at this)
  have hγ : diagonalGL lam ∈ hermitianUnitarySubgroup σ (diagonalGL j) := by
    rw [(hermitianUnitary_and_cocycle_bridge σ (diagonalGL j) 1).1, inv_diagonalGL_tnc,
      diagonalGL_mem_sigmaUnitaryGroup_diagonal_iff]
    intro i; fin_cases i <;> simp [σ, complexStarRingEquiv, lam, uI, Complex.I_mul_I]
  have hnorm (ε : Fin 2 → ℤˣ) : kottwitzNorm σ (diagonalGL j) (lift ε) = diagonalGL lam := by
    rw [(twistedAut_and_kottwitzNorm_diagonalGL σ j _).2]; congr 1; funext k; apply Units.ext
    rcases Int.units_eq_one_or (ε k) with h1 | h1 <;> rw [h1] <;> fin_cases k <;>
      first | simpa [lam, α₀, uI, σ, complexStarRingEquiv] using complex_I_div_conj.1
            | simpa [lam, α₀, uI, σ, complexStarRingEquiv] using complex_I_div_conj.2
  refine ⟨hlam, hγ, hnorm, fun ε₁ ε₂ ↦ ⟨fun htc ↦ ?_, fun h ↦ by subst h; exact ⟨1, by simp⟩⟩⟩
  rw [diag_twistedConj_eq_iff complexStarRingEquiv_laws.1 (fun _ ↦ by simp [j]) hlam
    (hnorm ε₁) (hnorm ε₂)] at htc
  funext k; obtain ⟨t, ht⟩ := htc k; by_contra hne
  have hratio : ((ε₁ k : ℤ) : ℂ) = -((ε₂ k : ℤ) : ℂ) := by
    rcases Int.units_eq_one_or (ε₁ k) with h1 | h1 <;>
      rcases Int.units_eq_one_or (ε₂ k) with h2 | h2 <;> simp_all
  have ht' : (t : ℂ) * starRingEnd ℂ (t : ℂ) * (((ε₁ k : ℤ) : ℂ) * (α₀ k : ℂ)) =
      ((ε₂ k : ℤ) : ℂ) * (α₀ k : ℂ) := by
    simpa [Units.val_mul, Units.coe_map, σ, complexStarRingEquiv] using ht
  have hne2 : ((ε₂ k : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (ε₂ k) with h2 | h2 <;> simp [h2]
  exact not_exists_complex_norm_eq_neg_one ⟨t, mul_right_cancel₀
    (b := ((ε₂ k : ℤ) : ℂ) * (α₀ k : ℂ)) (mul_ne_zero hne2 (α₀ k).ne_zero)
    (by rw [hratio] at ht'; linear_combination -ht')⟩
/-- **Rank-3 Realization (Rogawski $\mathrm{U}(3)$ vs $\mathrm{U}(2, 1)$)**: $\gamma_3 =
\mathrm{diag}(1, i, -i)$ and $P_{1,2} \gamma_3 P_{1,2}^{-1}$ are rationally conjugate in
$\mathrm{U}(3)$ yet not in $\mathrm{U}(2, 1)$. -/
theorem rankThree_U3_vs_U21_norm_and_rationality :
    let σ := complexStarRingEquiv; let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    let lam : Fin 3 → ℂˣ := ![1, uI, -uI]
    let α : Fin 3 → ℂˣ := ![1, Units.mk0 (1 + Complex.I) (by simp [Complex.ext_iff]),
      Units.mk0 (1 - Complex.I) (by simp [Complex.ext_iff])]
    let j₃ : Fin 3 → ℂˣ := ![1, 1, 1]; let j₂₁ : Fin 3 → ℂˣ := ![1, 1, -1]
    let P : GL (Fin 3) ℂ := permGL (Equiv.swap (1 : Fin 3) 2)
    Function.Injective lam ∧ IsSigmaSelfReciprocal σ 3 (diagonalGL lam).val.charpoly ∧
      (∀ jj : Fin 3 → ℂˣ, kottwitzNorm σ (diagonalGL jj) (diagonalGL α) = diagonalGL lam) ∧
      Nat.card (SignNormKernel 3) = 4 ∧
      (∃ (h1 : diagonalGL lam ∈ sigmaUnitaryGroup σ (diagonalGL j₃))
         (h2 : P * diagonalGL lam * P⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j₃)),
        IsRationallyConj σ (diagonalGL j₃) ⟨diagonalGL lam, h1⟩ ⟨P * diagonalGL lam * P⁻¹, h2⟩) ∧
      (∃ (h1 : diagonalGL lam ∈ sigmaUnitaryGroup σ (diagonalGL j₂₁))
         (h2 : P * diagonalGL lam * P⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL j₂₁)),
        ¬ IsRationallyConj σ (diagonalGL j₂₁)
            ⟨diagonalGL lam, h1⟩ ⟨P * diagonalGL lam * P⁻¹, h2⟩) := by
  intro σ uI lam α j₃ j₂₁ P
  have hlam : Function.Injective lam := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl |
      (exfalso; have := congrArg (fun u : ℂˣ ↦ Complex.im (u : ℂ)) hab; norm_num [lam, uI] at this)
  have hmem (jj : Fin 3 → ℂˣ) : diagonalGL lam ∈ sigmaUnitaryGroup σ (diagonalGL jj) :=
    (diagonalGL_mem_sigmaUnitaryGroup_diagonal_iff jj lam).mpr fun k ↦ by
      fin_cases k <;> simp [σ, complexStarRingEquiv, lam, uI, Complex.I_mul_I]
  have hPmem (jj : Fin 3 → ℂˣ) :
      P * diagonalGL lam * P⁻¹ ∈ sigmaUnitaryGroup σ (diagonalGL jj) := by
    rw [show P * diagonalGL lam * P⁻¹ = diagonalGL ![1, -uI, uI] by
        rw [permGL_conj_diagonalGL]; congr 1; funext k; fin_cases k <;> rfl,
      diagonalGL_mem_sigmaUnitaryGroup_diagonal_iff]
    intro k; fin_cases k <;> simp [σ, complexStarRingEquiv, uI, Complex.I_mul_I]
  refine ⟨hlam, (isSigmaSelfReciprocal_charpoly_unitary_and_norm (J := diagonalGL j₃)
      complexStarRingEquiv_laws.1 (by rw [coe_diagonalGL, isSigmaHermitian_diagonal_iff]
                                      intro k; fin_cases k <;> simp [j₃])).1 _
      (by rw [(hermitianUnitary_and_cocycle_bridge σ (diagonalGL j₃) 1).1, inv_diagonalGL_tnc]
          exact hmem _),
    fun jj ↦ by
      rw [(twistedAut_and_kottwitzNorm_diagonalGL σ jj α).2]; congr 1; funext k; apply Units.ext
      fin_cases k
      · simp [lam, α, σ]
      · simpa [lam, α, uI, σ, complexStarRingEquiv] using complex_I_div_conj.1
      · simpa [lam, α, uI, σ, complexStarRingEquiv] using complex_I_div_conj.2,
    by rw [natCard_signNormKernel_succ]; norm_num,
    ⟨hmem j₃, hPmem j₃,
      ((isRationallyConj_iff_hermitianCongruence_and_coboundary (g := P) rfl).1).mpr
        ⟨1, Subgroup.one_mem _, Matrix.ext fun r c ↦ by
          rw [coe_transportHermitianForm, coe_diagonalGL]
          fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_three, P, permGL,
            Equiv.swap_apply_def, j₃, σ, complexStarRingEquiv]⟩⟩,
    ⟨hmem j₂₁, hPmem j₂₁, fun hrat ↦ ?_⟩⟩
  obtain ⟨z, hz_cent, hcong⟩ :=
    ((isRationallyConj_iff_hermitianCongruence_and_coboundary (g := P) rfl).1).mp hrat
  obtain ⟨t, rfl⟩ := (mem_glCentralizer_diagonalGL_iff hlam).mp hz_cent
  have h11 := congrFun (congrFun hcong 1) 1
  rw [coe_transportHermitianForm, coe_diagonalGL, coe_diagonalGL] at h11
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.diagonal_apply,
    Fin.sum_univ_three, P, permGL, Matrix.of_apply, Equiv.swap_apply_def, j₂₁, σ,
    complexStarRingEquiv] at h11
  norm_num [Complex.conj_mul'] at h11; have hre := congrArg Complex.re h11
  rw [Complex.neg_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
  nlinarith [sq_nonneg ‖(t 1 : ℂ)‖]
/-- **Sharpness 1**: non-self-reciprocal $\mathrm{diag}(2, 1)$ lies outside norm images. -/
theorem sharpness_nonSelfReciprocal_not_in_normImage :
    let γ : GL (Fin 2) ℂ := diagonalGL ![Units.mk0 (2 : ℂ) (by norm_num), 1]
    ¬ IsSigmaSelfReciprocal complexStarRingEquiv 2 γ.val.charpoly ∧
      ∀ (J : GL (Fin 2) ℂ), IsSigmaHermitian complexStarRingEquiv J.val →
        ∀ δ : GL (Fin 2) ℂ, ¬ IsGLConj (kottwitzNorm complexStarRingEquiv J δ) γ := by
  intro γ
  have hnot : ¬ IsSigmaSelfReciprocal complexStarRingEquiv 2 γ.val.charpoly := fun h ↦ by
    have hpal := isSigmaSelfReciprocal_coeff_palindromic h (k := 1) (by omega)
    have hcp : γ.val.charpoly = X ^ 2 - C (3 : ℂ) * X + C 2 := by
      rw [show γ.val.charpoly = (X - C (2 : ℂ)) * (X - 1) by
        simp [γ, coe_diagonalGL, Matrix.charpoly_diagonal, Fin.prod_univ_two],
        show (3 : ℂ) = 2 + 1 by norm_num, map_add, map_one]; ring
    rw [hcp] at hpal; simp [complexStarRingEquiv] at hpal; norm_num [map_ofNat] at hpal
  refine ⟨hnot, fun J hJ δ ⟨g, hg⟩ ↦ hnot ?_⟩
  have hsr := (isSigmaSelfReciprocal_charpoly_unitary_and_norm complexStarRingEquiv_laws.1 hJ).2 δ
  rwa [show (kottwitzNorm complexStarRingEquiv J δ).val.charpoly = γ.val.charpoly by
    rw [← hg, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul]] at hsr
/-- **Sharpness 2**: singular $\gamma_{\mathrm{sing}} = \mathrm{diag}(i, i)$ ($D = 0$) breaks
diagonal preimage and centralizer rigidity. -/
theorem sharpness_singular_eigenvalue_breaks_centralizer_bijection :
    let σ := complexStarRingEquiv; let J : GL (Fin 2) ℂ := diagonalGL (fun _ : Fin 2 ↦ (1 : ℂˣ))
    let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    let u1pI : ℂˣ := Units.mk0 (1 + Complex.I) (by simp [Complex.ext_iff])
    let γ : GL (Fin 2) ℂ := diagonalGL (fun _ : Fin 2 ↦ uI)
    let δ₀ : GL (Fin 2) ℂ := diagonalGL (fun _ : Fin 2 ↦ u1pI)
    glWeylDisc γ = 0 ∧ kottwitzNorm σ J δ₀ = γ ∧
      (∃ δ : GL (Fin 2) ℂ, kottwitzNorm σ J δ = γ ∧ ∀ α : Fin 2 → ℂˣ, δ ≠ diagonalGL α) ∧
      (permGL (Equiv.swap (0 : Fin 2) 1) ∈ thetaCentralizer σ J δ₀ ∧
        ∀ t : Fin 2 → ℂˣ, permGL (Equiv.swap (0 : Fin 2) 1) ≠ diagonalGL t) := by
  intro σ J uI u1pI γ δ₀
  have hN0 : kottwitzNorm σ J δ₀ = γ := by
    rw [(twistedAut_and_kottwitzNorm_diagonalGL σ _ _).2]; congr 1; funext _; apply Units.ext
    simpa [uI, u1pI, σ, complexStarRingEquiv] using complex_I_div_conj.1
  let u : GL (Fin 2) ℂ := ⟨!![(1 : ℂ), 1; 0, 1], !![(1 : ℂ), -1; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have hJ1 : J.val = 1 ∧ (J⁻¹ : GL (Fin 2) ℂ).val = 1 := by
    refine ⟨?_, ?_⟩ <;> [rw [coe_diagonalGL]; rw [inv_diagonalGL_tnc, coe_diagonalGL]] <;>
      exact Matrix.ext fun a b ↦ by fin_cases a <;> fin_cases b <;> simp
  refine ⟨(glWeylDisc_scalar_eq_zero (by omega : 2 ≤ 2) uI).1, hN0,
    ⟨twistedConj σ J u δ₀, by
      rw [kottwitzNorm_twistedConj complexStarRingEquiv_laws.1
        (diag_isSigmaHermitian_val_eq (fun _ ↦ by simp)) u δ₀, hN0]
      exact Units.ext <| Matrix.ext fun a b ↦ by
        rw [Units.val_mul, Units.val_mul, coe_diagonalGL]
        fin_cases a <;> fin_cases b <;> simp [u, uI, Matrix.mul_apply, Fin.sum_univ_two],
     fun α hα ↦ by
      have h01 := congrFun (congrFun (congrArg (fun M : GL (Fin 2) ℂ ↦ M.val) hα) 0) 1
      rw [twistedConj_eq, Units.val_mul, Units.val_mul, coe_inv_twistedAut, hJ1.1, hJ1.2,
        coe_diagonalGL, coe_diagonalGL] at h01
      have hre := congrArg Complex.re h01
      simp [u, u1pI, σ, complexStarRingEquiv, Matrix.mul_apply, Fin.sum_univ_two] at hre⟩,
    Units.ext <| Matrix.ext fun a b ↦ by
      rw [twistedConj_eq, Units.val_mul, Units.val_mul, coe_inv_twistedAut, hJ1.1, hJ1.2,
        coe_diagonalGL]
      fin_cases a <;> fin_cases b <;> simp [permGL, Equiv.swap_apply_def, u1pI, σ,
        complexStarRingEquiv, Matrix.mul_apply, Fin.sum_univ_two],
    fun t ht ↦ by
      have h01 := congrFun (congrFun (congrArg (fun M : GL (Fin 2) ℂ ↦ M.val) ht) 0) 1
      rw [coe_diagonalGL] at h01; simp [permGL, Equiv.swap_apply_def] at h01⟩
/-- **Sharpness 3**: nontrivial global obstruction on `{0, 1}` with sign product $-1$. -/
theorem sharpness_nontrivial_global_obstruction :
    let _ : Fintype (SignNormKernel 2) :=
      Fintype.ofEquiv (Fin 1 → ℤˣ) (signNormKernelSuccEquiv 1).symm
    let s₀ : SignNormKernel 2 := ⟨fun _ ↦ (-1 : ℤˣ), by change (∏ _ : Fin 2, (-1 : ℤˣ)) = 1; simp⟩
    let S : Finset ℕ := {0, 1}
    let s : AdelicClassFiber ℕ (SignNormKernel 2) S :=
      ⟨fun v ↦ if v = 0 then s₀ else 1, fun v hv ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hv; simp [hv.1]⟩
    let χ₀ : SignNormKernel 2 →* ℤˣ := ⟨⟨fun x ↦ x.1 0, rfl⟩, fun _ _ ↦ rfl⟩
    adelicKottwitzObsHom ℕ (SignNormKernel 2) ⟨s.1, adelicClassFiber_le_restricted S s.2⟩ = s₀ ∧
      s ∉ adelicGlobalKer ℕ (SignNormKernel 2) S ∧
      (∏ v ∈ S, χ₀ (s.1 v)) = -1 ∧ adelicRationalProjector (SignNormKernel 2) S s.1 = 0 := by
  intro _ s₀ S s χ₀
  have hs0_ne : s₀ ≠ 1 := fun h ↦ by have h0 := congrFun (congrArg Subtype.val h) 0; simp [s₀] at h0
  have hprod : (∏ v ∈ S, s.1 v) = s₀ := by
    rw [Finset.prod_pair (by norm_num : (0 : ℕ) ≠ 1)]; simp [s]
  refine ⟨(adelicKottwitzObsHom_eq_finsetProd (fun w hw ↦ s.2 w hw)).trans hprod,
    by rw [mem_adelicGlobalKer_iff, hprod]; exact hs0_ne,
    by rw [Finset.prod_pair (by norm_num : (0 : ℕ) ≠ 1)]; simp [s, s₀, χ₀],
    by rw [adelicRationalProjector_eq_indicator, hprod]
       exact ite_eq_right_iff.mpr fun h ↦ absurd h hs0_ne⟩
/-- **Sharpness 4**: order-$3$ non-involutive $\tau$ breaks both Tate half-exactness inclusions. -/
theorem sharpness_nonInvolutive_breaks_Tate_periodicity :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let τ : (Fin 3 → ℚˣ) ≃* (Fin 3 → ℚˣ) := ⟨⟨fun a i ↦ a (c i), fun a i ↦ a (c.symm i),
      fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩, fun _ _ ↦ rfl⟩
    ¬ Function.Involutive τ ∧ ¬ (involCoboundarySubgroup τ ≤ involNormKer τ) ∧
      ¬ (involNormSubgroup τ ≤ involFixedSubgroup τ) := by
  intro c τ
  let a : Fin 3 → ℚˣ := ![Units.mk0 (2 : ℚ) (by norm_num), 1, 1]
  have hc : c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [c, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  refine ⟨fun hinv ↦ by
      have h0 := congrArg Units.val (congrFun (hinv a) 0)
      change ((a (c (c 0)) : ℚˣ) : ℚ) = ((a 0 : ℚˣ) : ℚ) at h0
      rw [hc.1, hc.2.1] at h0; simp [a] at h0,
    fun hle ↦ by
      have h0 := congrArg Units.val (congrFun (hle ⟨a, rfl⟩) 0)
      simp only [involNormHom, involCoboundaryHom, τ, MonoidHom.coe_mk, OneHom.coe_mk,
        MulEquiv.coe_mk, Equiv.coe_fn_mk, Pi.mul_apply, Pi.inv_apply, Pi.one_apply, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.val_one] at h0
      rw [hc.1, hc.2.1] at h0; simp [a] at h0,
    fun hle ↦ by
      have h0 := congrArg Units.val (congrFun (mem_involFixedSubgroup_iff.mp (hle ⟨a, rfl⟩)) 0)
      simp only [involNormHom, τ, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk,
        Equiv.coe_fn_mk, Pi.mul_apply, Units.val_mul] at h0
      rw [hc.1, hc.2.1] at h0; simp [a] at h0⟩

end LowRankRealizationsAndSharpness
end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
