module

public import PaperLib.RepresentationTheory.QuasiSplitUnitaryEndoscopy.PinnedUnitaryTheta
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
public import TauCeti.RingTheory.Norm.Units

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Hilbert's Theorem 90 for $\mathrm{GL}_n(E)$ and Inner Forms of $U_{E/F}(n)$

This module establishes Hilbert's Theorem 90 for $\mathrm{GL}_n(E)$ and the Galois-cohomological
classification of inner forms of the quasi-split unitary group $U_{E/F}(n)$ for any separable
quadratic extension $E / F$ under standard Lean axioms:

1. **Hilbert's Theorem 90 for $\mathrm{GL}_n(E)$** (`gl_hilbert90`): in arbitrary characteristic,
   every matrix $A \in \mathrm{GL}_n(E)$ satisfying $A \cdot \sigma(A) = I_n$ is a coboundary
   $A = B \cdot \sigma(B)^{-1}$ with $B \in \mathrm{GL}_n(E)$.
2. **Nonabelian Galois cohomology classification** (`nonabelianH1EquivHermitianFormClass`):
   equipping $U_{E/F}(n)(E) \simeq \mathrm{GL}_n(E)$ (`TwistedUnitaryPoints`) with the twisted
   Galois action $\sigma \cdot g = \theta(g)$ and discrete topology, the pointed cohomology set
   $H^1(\mathrm{Gal}(E/F), U_{E/F}(n)(E))$ (`TauCeti.NonabelianH1`) is in canonical bijection with
   congruence classes of rank-$n$ nondegenerate $\sigma$-Hermitian forms (`HermitianFormClass`),
   sending $1$ to the congruence class of `scaledNondegHermitianMatrix` for any skew unit $\tau$.
3. **Hermitian discriminant and non-vacuity** (`hermitianDiscriminant`,
   `exists_distinct_hermitianFormClass`): the determinant induces a well-defined invariant into
   $F^\times / N_{E/F}(E^\times)$ (`TauCeti.normGroup F E`) separating the split form $U(1,1)$ from
   the compact form $U(2)$ over $\mathbb{C}/\mathbb{R}$.

## Main declarations

* `UnitaryEndoscopy.gl_hilbert90`: Hilbert's Theorem 90 for $\mathrm{GL}_n(E)$ over a separable
  quadratic extension.
* `UnitaryEndoscopy.TwistedUnitaryPoints`, `UnitaryEndoscopy.DiscreteGaloisGroup`: discrete
  Galois-module wrappers for continuous nonabelian cohomology.
* `UnitaryEndoscopy.NondegHermitianMatrix`, `UnitaryEndoscopy.AreHermitianCongruent`,
  `UnitaryEndoscopy.HermitianFormClass`, `UnitaryEndoscopy.scaledNondegHermitianMatrix`,
  `UnitaryEndoscopy.areHermitianCongruent_scaledNondegHermitianMatrix`: congruence classes of
  nondegenerate $\sigma$-Hermitian forms.
* `UnitaryEndoscopy.NondegHermitianMatrix.detUnit`, `UnitaryEndoscopy.hermitianDiscriminant`:
  determinant invariant into $F^\times / N_{E/F}(E^\times)$.
* `UnitaryEndoscopy.quasiSplitSkewUnit`, `UnitaryEndoscopy.nonabelianH1EquivHermitianFormClass`:
  canonical pointed bijection
  $H^1(\mathrm{Gal}(E/F), U_{E/F}(n)(E)) \simeq \mathrm{HermitianFormClass}\ \sigma\ n$.
* `UnitaryEndoscopy.exists_distinct_hermitianFormClass`: concrete separation of $U(1,1)$ and
  $U(2)$ over $\mathbb{C}/\mathbb{R}$ via `hermitianDiscriminant`.
-/

public section

open Matrix
open scoped BigOperators

namespace UnitaryEndoscopy

section Hilbert90AndInnerForms

/-- **Hilbert's Theorem 90 for $\mathrm{GL}_n(E)$**: for any separable quadratic extension $E/F$
with nontrivial automorphism $\sigma \ne 1$, every cocycle matrix $A \in \mathrm{GL}_n(E)$
satisfying $A \cdot \sigma(A) = I_n$ is a coboundary $A = B \cdot \sigma(B)^{-1}$ for some
$B \in \mathrm{GL}_n(E)$. -/
theorem gl_hilbert90 (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    {A : GL (Fin n) E} (hA : A * Matrix.GeneralLinearGroup.map σ.toRingHom A = 1) :
    ∃ B : GL (Fin n) E, A = B * (Matrix.GeneralLinearGroup.map σ.toRingHom B)⁻¹ := by
  classical
  have hσσ : ∀ x : E, σ (σ x) = x :=
    fun x ↦ DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) x
  obtain ⟨θ, hθ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E
  have hd : σ θ - θ ≠ 0 := Algebra.IsQuadraticExtension.apply_sub_self_ne_zero F E hσ hθ
  let W : Set (Fin n → E) := {w : Fin n → E | A.1 *ᵥ (σ ∘ w) = w}
  have hspan : Submodule.span E W = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let u : Fin n → E := A.1 *ᵥ (σ ∘ v)
    have hu : A.1 *ᵥ (σ ∘ u) = v := by
      have hmap : (σ ∘ u) = A.1.map σ *ᵥ (σ ∘ σ ∘ v) := by
        ext i; simp [u, Matrix.mulVec, dotProduct, map_sum, map_mul]
      have hvv : (σ ∘ σ ∘ v) = v := funext fun i ↦ hσσ (v i)
      rw [hmap, hvv, Matrix.mulVec_mulVec]
      have hA1 : A.1 * A.1.map σ = 1 := by
        simpa [Matrix.GeneralLinearGroup.map] using congrArg Units.val hA
      rw [hA1, Matrix.one_mulVec]
    let w₁ : Fin n → E := v + u
    let w₂ : Fin n → E := θ • v + σ θ • u
    have hw₁ : w₁ ∈ W := by
      change A.1 *ᵥ (σ ∘ (v + u)) = v + u
      have hcomp : (σ ∘ (v + u)) = (σ ∘ v) + (σ ∘ u) := funext fun i ↦ map_add σ (v i) (u i)
      rw [hcomp, Matrix.mulVec_add, hu, add_comm]
    have hw₂ : w₂ ∈ W := by
      change A.1 *ᵥ (σ ∘ (θ • v + σ θ • u)) = θ • v + σ θ • u
      have hcomp : (σ ∘ (θ • v + σ θ • u)) = σ θ • (σ ∘ v) + σ (σ θ) • (σ ∘ u) := by
        ext i; simp [map_add, map_mul]
      rw [hcomp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hσσ, add_comm]
    have hcomb : ((σ θ - θ)⁻¹ * σ θ) • w₁ - (σ θ - θ)⁻¹ • w₂ ∈ Submodule.span E W :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hw₁))
        (Submodule.smul_mem _ _ (Submodule.subset_span hw₂))
    have hv_eq : ((σ θ - θ)⁻¹ * σ θ) • w₁ - (σ θ - θ)⁻¹ • w₂ = v := by
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w₁, w₂, Pi.add_apply]
      field_simp [hd]
      ring
    rwa [hv_eq] at hcomb
  obtain ⟨t, htW, hts, hti⟩ := exists_linearIndependent E W
  have htop : Submodule.span E (Set.range (Subtype.val : t → Fin n → E)) = ⊤ := by
    rw [Subtype.range_coe, hts, hspan]
  let b : Module.Basis t E (Fin n → E) := (Module.Basis.span hti).map (LinearEquiv.ofTop _ htop)
  let : Finite t := Module.Finite.finite_basis b
  let : Fintype t := Fintype.ofFinite t
  have hcard : Fintype.card t = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let b' : Module.Basis (Fin n) E (Fin n → E) := b.reindex (Fintype.equivFinOfCardEq hcard)
  have hb'W : ∀ j : Fin n, b' j ∈ W := fun j ↦ by
    apply htW
    simp [b', b, Module.Basis.span_apply]
  let stdB := Pi.basisFun E (Fin n)
  let B : GL (Fin n) E :=
    { val := stdB.toMatrix b'
      inv := b'.toMatrix stdB
      val_inv := Module.Basis.toMatrix_mul_toMatrix_flip stdB b'
      inv_val := Module.Basis.toMatrix_mul_toMatrix_flip b' stdB }
  refine ⟨B, ?_⟩
  apply mul_right_cancel (b := Matrix.GeneralLinearGroup.map σ.toRingHom B)
  rw [mul_assoc, inv_mul_cancel, mul_one]
  apply Units.ext
  ext i j
  have hcol := congrFun (hb'W j) i
  have hBmat : ∀ r s : Fin n, stdB.toMatrix b' r s = b' s r := fun r s ↦ by
    simp [stdB, Module.Basis.toMatrix_apply]
  change (A.1 * (stdB.toMatrix b').map σ) i j = stdB.toMatrix b' i j
  rw [Matrix.mul_apply]
  simp only [Matrix.map_apply, hBmat]
  exact hcol

/-- Type wrapper for $\mathrm{GL}_n(E)$ with discrete topology and twisted Galois action. -/
structure TwistedUnitaryPoints (F E : Type*) [Field F] [Field E] [Algebra F E] (n : ℕ) where
  /-- Underlying matrix in $\mathrm{GL}_n(E)$. -/
  val : GL (Fin n) E

@[ext]
theorem TwistedUnitaryPoints.ext {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {x y : TwistedUnitaryPoints F E n} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instGroupTwistedUnitaryPoints (F E : Type*) [Field F] [Field E] [Algebra F E] (n : ℕ) :
    Group (TwistedUnitaryPoints F E n) where
  mul x y := ⟨x.val * y.val⟩
  one := ⟨1⟩
  inv x := ⟨x.val⁻¹⟩
  mul_assoc x y z := TwistedUnitaryPoints.ext (mul_assoc _ _ _)
  one_mul x := TwistedUnitaryPoints.ext (one_mul _)
  mul_one x := TwistedUnitaryPoints.ext (mul_one _)
  inv_mul_cancel x := TwistedUnitaryPoints.ext (inv_mul_cancel _)

@[simp, grind =]
theorem TwistedUnitaryPoints.val_one {F E : Type*} [Field F] [Field E] [Algebra F E] (n : ℕ) :
    (1 : TwistedUnitaryPoints F E n).val = 1 := rfl

@[simp, grind =]
theorem TwistedUnitaryPoints.val_mul {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (x y : TwistedUnitaryPoints F E n) : (x * y).val = x.val * y.val := rfl

@[simp, grind =]
theorem TwistedUnitaryPoints.val_inv {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (x : TwistedUnitaryPoints F E n) : (x⁻¹).val = x.val⁻¹ := rfl

instance instTopologicalSpaceTwistedUnitaryPoints (F E : Type*) [Field F] [Field E] [Algebra F E]
    (n : ℕ) : TopologicalSpace (TwistedUnitaryPoints F E n) := ⊥

instance instDiscreteTopologyTwistedUnitaryPoints (F E : Type*) [Field F] [Field E] [Algebra F E]
    (n : ℕ) : DiscreteTopology (TwistedUnitaryPoints F E n) := ⟨rfl⟩

/-- Wrapper for $\mathrm{Gal}(E/F)$ with discrete topology for continuous cohomology. -/
structure DiscreteGaloisGroup (F E : Type*) [Field F] [Field E] [Algebra F E] where
  /-- Underlying field automorphism. -/
  val : E ≃ₐ[F] E

@[ext]
theorem DiscreteGaloisGroup.ext {F E : Type*} [Field F] [Field E] [Algebra F E]
    {x y : DiscreteGaloisGroup F E} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instGroupDiscreteGaloisGroup (F E : Type*) [Field F] [Field E] [Algebra F E] :
    Group (DiscreteGaloisGroup F E) where
  mul x y := ⟨x.val * y.val⟩
  one := ⟨1⟩
  inv x := ⟨x.val⁻¹⟩
  mul_assoc x y z := DiscreteGaloisGroup.ext (mul_assoc _ _ _)
  one_mul x := DiscreteGaloisGroup.ext (one_mul _)
  mul_one x := DiscreteGaloisGroup.ext (mul_one _)
  inv_mul_cancel x := DiscreteGaloisGroup.ext (inv_mul_cancel _)

@[simp, grind =]
theorem DiscreteGaloisGroup.val_one {F E : Type*} [Field F] [Field E] [Algebra F E] :
    (1 : DiscreteGaloisGroup F E).val = 1 := rfl

@[simp, grind =]
theorem DiscreteGaloisGroup.val_mul {F E : Type*} [Field F] [Field E] [Algebra F E]
    (x y : DiscreteGaloisGroup F E) : (x * y).val = x.val * y.val := rfl

@[simp, grind =]
theorem DiscreteGaloisGroup.val_inv {F E : Type*} [Field F] [Field E] [Algebra F E]
    (x : DiscreteGaloisGroup F E) : (x⁻¹).val = x.val⁻¹ := rfl

instance instTopologicalSpaceDiscreteGaloisGroup (F E : Type*) [Field F] [Field E] [Algebra F E] :
    TopologicalSpace (DiscreteGaloisGroup F E) := ⊥

instance instDiscreteTopologyDiscreteGaloisGroup (F E : Type*) [Field F] [Field E] [Algebra F E] :
    DiscreteTopology (DiscreteGaloisGroup F E) := ⟨rfl⟩

noncomputable instance instMulDistribMulActionTwistedUnitaryPoints (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (n : ℕ) :
    MulDistribMulAction (DiscreteGaloisGroup F E) (TwistedUnitaryPoints F E n) where
  smul τ x := ⟨galoisPinnedThetaAction F E n τ.val x.val⟩
  one_smul x := TwistedUnitaryPoints.ext (by
    change galoisPinnedThetaAction F E n (1 : E ≃ₐ[F] E) x.val = x.val
    simp)
  mul_smul τ₁ τ₂ x := TwistedUnitaryPoints.ext (by
    change galoisPinnedThetaAction F E n (τ₁.val * τ₂.val) x.val = _
    rw [map_mul]; rfl)
  smul_one τ := TwistedUnitaryPoints.ext (map_one _)
  smul_mul τ x y := TwistedUnitaryPoints.ext (map_mul _ _ _)

/-- Underlying `GL (Fin n) E` value of the Galois action on `TwistedUnitaryPoints`. -/
@[simp, grind =]
theorem TwistedUnitaryPoints.val_smul (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {n : ℕ} (τ : DiscreteGaloisGroup F E)
    (x : TwistedUnitaryPoints F E n) :
    (τ • x).val = galoisPinnedThetaAction F E n τ.val x.val := rfl

/-- Nondegenerate $\sigma$-Hermitian matrix of size $n \times n$ over $E$. -/
structure NondegHermitianMatrix {E : Type*} [Field E] (σ : E →+* E) (n : ℕ) where
  /-- Underlying $n \times n$ matrix. -/
  mat : Matrix (Fin n) (Fin n) E
  /-- $\sigma$-Hermitian symmetry $(\sigma(H))^{\mathsf{T}} = H$. -/
  hermitian : (mat.map σ)ᵀ = mat
  /-- Nondegeneracy $\det(H) \ne 0$. -/
  det_ne_zero : mat.det ≠ 0

@[ext]
theorem NondegHermitianMatrix.ext {E : Type*} [Field E] {σ : E →+* E} {n : ℕ}
    {H₁ H₂ : NondegHermitianMatrix σ n} (h : H₁.mat = H₂.mat) : H₁ = H₂ := by
  cases H₁; cases H₂; congr

/-- Congruence equivalence relation on nondegenerate $\sigma$-Hermitian matrices:
$H_1 \sim H_2 \iff \exists P \in \mathrm{GL}_n(E), (\sigma(P))^{\mathsf{T}} H_1 P = H_2$. -/
@[expose] def AreHermitianCongruent {E : Type*} [Field E] (σ : E →+* E) {n : ℕ}
    (H₁ H₂ : NondegHermitianMatrix σ n) : Prop :=
  ∃ P : GL (Fin n) E, (P.1.map σ)ᵀ * H₁.mat * P.1 = H₂.mat

theorem areHermitianCongruent_def {E : Type*} [Field E] (σ : E →+* E) {n : ℕ}
    (H₁ H₂ : NondegHermitianMatrix σ n) :
    AreHermitianCongruent σ H₁ H₂ =
      (∃ P : GL (Fin n) E, (P.1.map σ)ᵀ * H₁.mat * P.1 = H₂.mat) := rfl

@[simp, grind =]
theorem areHermitianCongruent_iff {E : Type*} [Field E] (σ : E →+* E) {n : ℕ}
    (H₁ H₂ : NondegHermitianMatrix σ n) :
    AreHermitianCongruent σ H₁ H₂ ↔
      ∃ P : GL (Fin n) E, (P.1.map σ)ᵀ * H₁.mat * P.1 = H₂.mat := Iff.rfl

theorem equivalence_areHermitianCongruent {E : Type*} [Field E] (σ : E →+* E) (n : ℕ) :
    Equivalence (AreHermitianCongruent σ (n := n)) where
  refl H := ⟨1, by simp⟩
  symm := by
    rintro H₁ H₂ ⟨P, hP⟩
    refine ⟨P⁻¹, ?_⟩
    have h1P : P.1 * ((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hL : (((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ * (P.1.map σ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.map_mul, h1P,
        Matrix.map_one σ (map_zero σ) (map_one σ), Matrix.transpose_one]
    calc (((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ * H₂.mat *
          ((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)
        = (((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ *
            ((P.1.map σ)ᵀ * H₁.mat * P.1) *
            ((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) := by rw [← hP]
      _ = ((((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map σ)ᵀ * (P.1.map σ)ᵀ) *
            H₁.mat * (P.1 * ((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) := by
            simp only [Matrix.mul_assoc]
      _ = H₁.mat := by rw [hL, h1P, Matrix.one_mul, Matrix.mul_one]
  trans := by
    rintro H₁ H₂ H₃ ⟨P, hP⟩ ⟨Q, hQ⟩
    refine ⟨P * Q, ?_⟩
    rw [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul, ← hQ, ← hP]
    simp only [Matrix.mul_assoc]

/-- Setoid of congruence on nondegenerate $\sigma$-Hermitian matrices. -/
def hermitianCongruentSetoid {E : Type*} [Field E] (σ : E →+* E) (n : ℕ) :
    Setoid (NondegHermitianMatrix σ n) :=
  ⟨AreHermitianCongruent σ, equivalence_areHermitianCongruent σ n⟩

@[simp, grind =]
theorem hermitianCongruentSetoid_iff {E : Type*} [Field E] (σ : E →+* E) (n : ℕ)
    (H₁ H₂ : NondegHermitianMatrix σ n) :
    (hermitianCongruentSetoid σ n).r H₁ H₂ ↔ AreHermitianCongruent σ H₁ H₂ :=
  Iff.rfl

/-- Congruence classes of nondegenerate $\sigma$-Hermitian forms of rank $n$ over $E$. -/
abbrev HermitianFormClass {E : Type*} [Field E] (σ : E →+* E) (n : ℕ) : Type _ :=
  Quotient (hermitianCongruentSetoid σ n)

private lemma matrix_map_det {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : (M.map f).det = f M.det :=
  (RingHom.map_det f M).symm

/-- For a nondegenerate $\sigma$-Hermitian matrix $H$, $\det(H)$ lies in the base field $F$. -/
theorem NondegHermitianMatrix.det_mem_range_algebraMap (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (H : NondegHermitianMatrix (σ : E →+* E) n) :
    H.mat.det ∈ Set.range (algebraMap F E) := by
  refine (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self F E hσ).mpr ?_
  calc σ H.mat.det
      = (H.mat.map (σ : E →+* E)).det := (matrix_map_det (σ : E →+* E) H.mat).symm
    _ = ((H.mat.map (σ : E →+* E))ᵀ).det := (Matrix.det_transpose _).symm
    _ = H.mat.det := congrArg Matrix.det H.hermitian

/-- Determinant of a nondegenerate $\sigma$-Hermitian matrix lifted to $F^\times$. -/
noncomputable def NondegHermitianMatrix.detUnit (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (H : NondegHermitianMatrix (σ : E →+* E) n) : Fˣ :=
  let hmem := NondegHermitianMatrix.det_mem_range_algebraMap F E hσ H
  Units.mk0 hmem.choose (fun h0 ↦ H.det_ne_zero (by rw [← hmem.choose_spec, h0, map_zero]))

@[simp, grind =]
theorem NondegHermitianMatrix.algebraMap_detUnit (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (H : NondegHermitianMatrix (σ : E →+* E) n) :
    algebraMap F E (H.detUnit F E hσ : F) = H.mat.det :=
  (NondegHermitianMatrix.det_mem_range_algebraMap F E hσ H).choose_spec

theorem NondegHermitianMatrix.detUnit_eq_iff (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (H : NondegHermitianMatrix (σ : E →+* E) n) (d : Fˣ) :
    H.detUnit F E hσ = d ↔ algebraMap F E (d : F) = H.mat.det :=
  ⟨fun h ↦ by rw [← h, NondegHermitianMatrix.algebraMap_detUnit], fun h ↦
    Units.ext (FaithfulSMul.algebraMap_injective F E
      ((NondegHermitianMatrix.algebraMap_detUnit F E hσ H).trans h.symm))⟩

/-- Hermitian determinant map $\mathrm{disc} : \mathrm{HermitianFormClass}\ \sigma\ n \to
F^\times / N_{E/F}(E^\times)$ (`TauCeti.normGroup F E`) sending $[H] \mapsto [\det H]$. -/
noncomputable def hermitianDiscriminant (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (n : ℕ) :
    HermitianFormClass (σ : E →+* E) n → Fˣ ⧸ TauCeti.normGroup F E :=
  Quotient.lift (fun H ↦ QuotientGroup.mk (H.detUnit F E hσ))
    (fun H₁ H₂ ⟨P, hP⟩ ↦ by
      apply QuotientGroup.eq.mpr
      rw [TauCeti.mem_normGroup_iff]
      have hPdet : P.1.det ≠ 0 := by
        intro h0
        have h1 : P.1.det * ((P⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det = 1 := by
          rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
        rw [h0, zero_mul] at h1
        exact one_ne_zero h1.symm
      let u : Eˣ := Units.mk0 P.1.det hPdet
      refine ⟨u, ?_⟩
      apply FaithfulSMul.algebraMap_injective F E
      have hdet_eq : H₂.mat.det = H₁.mat.det * algebraMap F E (Algebra.norm F (u : E)) := by
        rw [← hP, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
          matrix_map_det (σ : E →+* E) P.1,
          Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ (u : E)]
        dsimp [u]; ring
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
        H₁.algebraMap_detUnit, H₂.algebraMap_detUnit, hdet_eq]
      field_simp [H₁.det_ne_zero])

@[simp, grind =]
theorem hermitianDiscriminant_mk (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (H : NondegHermitianMatrix (σ : E →+* E) n) :
    hermitianDiscriminant F E hσ n
        (Quotient.mk (hermitianCongruentSetoid (σ : E →+* E) n) H) =
      QuotientGroup.mk (H.detUnit F E hσ) := by
  unfold hermitianDiscriminant
  rfl

theorem hermitianDiscriminant_mk_of_eq (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (H : NondegHermitianMatrix (σ : E →+* E) n) {d : Fˣ}
    (hd : algebraMap F E (d : F) = H.mat.det) :
    hermitianDiscriminant F E hσ n
        (Quotient.mk (hermitianCongruentSetoid (σ : E →+* E) n) H) =
      QuotientGroup.mk d := by
  rw [hermitianDiscriminant_mk, (H.detUnit_eq_iff F E hσ d).mpr hd]

theorem hermitianDiscriminant_eq_iff (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (H₁ H₂ : NondegHermitianMatrix (σ : E →+* E) n) :
    hermitianDiscriminant F E hσ n
          (Quotient.mk (hermitianCongruentSetoid (σ : E →+* E) n) H₁) =
        hermitianDiscriminant F E hσ n
          (Quotient.mk (hermitianCongruentSetoid (σ : E →+* E) n) H₂) ↔
      (H₁.detUnit F E hσ)⁻¹ * H₂.detUnit F E hσ ∈ TauCeti.normGroup F E := by
  rw [hermitianDiscriminant_mk, hermitianDiscriminant_mk, QuotientGroup.eq]

private def nondegHermitianOfGL {E : Type*} [Field E] {σ : E →+* E} {n : ℕ}
    (H : Matrix (Fin n) (Fin n) E) (hherm : (H.map σ)ᵀ = H) (hgl : GL (Fin n) E)
    (hval : (hgl : Matrix (Fin n) (Fin n) E) = H) : NondegHermitianMatrix σ n where
  mat := H
  hermitian := hherm
  det_ne_zero := by
    intro h0
    have h1 : (hgl : Matrix (Fin n) (Fin n) E).det *
        ((hgl⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [hval, h0, zero_mul] at h1
    exact one_ne_zero h1.symm

private lemma pinnedTheta_eq_conj_hermitian {E : Type*} [Field E] (σ : E →+* E) (n : ℕ)
    (τ : Eˣ) (G₀ : GL (Fin n) E)
    (hG₀ : (G₀ : Matrix (Fin n) (Fin n) E) = scaledHermitianMatrix E n (τ : E))
    (u : GL (Fin n) E) :
    pinnedTheta σ n u = G₀ * (BruhatTits.sigmaTransposeGL σ u)⁻¹ * G₀⁻¹ := by
  apply Units.ext
  have h1 : (G₀ : Matrix (Fin n) (Fin n) E) = (τ : E) ^ (n - 1) • pinnedAntidiagMatrix E n := hG₀
  have h2 : ((G₀⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) =
      ((τ⁻¹ : Eˣ) : E) ^ (n - 1) •
        (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) := by
    have hmul : (((τ⁻¹ : Eˣ) : E) ^ (n - 1) •
        (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) * G₀.1 = 1 := by
      rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, Units.inv_mul, one_pow,
        one_smul, ← coe_pinnedAntidiagGL (R := E) (n := n), ← Units.val_mul, inv_mul_cancel,
        Units.val_one]
    calc ((G₀⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)
        = 1 * ((G₀⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) := (Matrix.one_mul _).symm
      _ = ((((τ⁻¹ : Eˣ) : E) ^ (n - 1) •
            (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) * G₀.1) *
            ((G₀⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) := by rw [hmul]
      _ = (((τ⁻¹ : Eˣ) : E) ^ (n - 1) •
            (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) *
            (G₀.1 * ((G₀⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) := Matrix.mul_assoc _ _ _
      _ = ((τ⁻¹ : Eˣ) : E) ^ (n - 1) •
            (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  simp only [Units.val_mul, pinnedTheta_def, h1, h2, coe_pinnedAntidiagGL]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm (((τ⁻¹ : Eˣ) : E) ^ (n - 1)), ← mul_pow, Units.mul_inv, one_pow, one_smul]

private noncomputable def hermitianToCocycle {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (n : ℕ)
    (τ : Eˣ) (G₀ : GL (Fin n) E)
    (hG₀ : (G₀ : Matrix (Fin n) (Fin n) E) = scaledHermitianMatrix E n (τ : E))
    (hG₀_herm : BruhatTits.sigmaTransposeGL (σ : E →+* E) G₀ = G₀)
    (H : NondegHermitianMatrix (σ : E →+* E) n) :
    TauCeti.NonabelianH1.Cocycle (DiscreteGaloisGroup F E) (TwistedUnitaryPoints F E n) :=
  let GH : GL (Fin n) E := Matrix.nonsingInvUnit H.mat (Ne.isUnit H.det_ne_zero)
  have hsGH : BruhatTits.sigmaTransposeGL (σ : E →+* E) GH = GH :=
    Units.ext (by rw [BruhatTits.coe_sigmaTransposeGL]; exact H.hermitian)
  let u : GL (Fin n) E := GH * G₀⁻¹
  have hu_coc : u * pinnedTheta σ.toRingHom n u = 1 := by
    have hsu : BruhatTits.sigmaTransposeGL (σ : E →+* E) u = G₀⁻¹ * GH := by
      dsimp [u]
      rw [BruhatTits.sigmaTransposeGL_mul, BruhatTits.sigmaTransposeGL_inv]
      erw [hsGH, hG₀_herm]
    rw [pinnedTheta_eq_conj_hermitian σ.toRingHom n τ G₀ hG₀ u]
    erw [hsu]
    rw [_root_.mul_inv_rev, inv_inv]
    dsimp [u]; group
  { toFun := fun γ ↦ by classical exact if γ.val = 1 then 1 else ⟨u⟩
    continuous_toFun := continuous_of_discreteTopology
    map_mul' := fun γ₁ γ₂ ↦ by
      classical
      by_cases h1 : γ₁.val = 1
      · have hγ₁ : γ₁ = 1 := DiscreteGaloisGroup.ext h1; subst hγ₁; simp
      · by_cases h2 : γ₂.val = 1
        · have hγ₂ : γ₂ = 1 := DiscreteGaloisGroup.ext h2; subst hγ₂; simp
        · have h12 : (γ₁ * γ₂).val = 1 := by
            rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq F E h1 γ₂.val with h | h
            · exact absurd h h2
            · rw [DiscreteGaloisGroup.val_mul, h]
              exact Algebra.IsQuadraticExtension.algEquiv_mul_self F E γ₁.val
          have hγ₁ : γ₁.val = σ :=
            (Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq F E hσ γ₁.val).resolve_left h1
          simp only [h12, ↓reduceIte, h1, h2]
          apply TwistedUnitaryPoints.ext
          change (1 : GL (Fin n) E) = u * galoisPinnedThetaAction F E n γ₁.val u
          rw [hγ₁, galoisPinnedThetaAction_apply_of_ne_one F E n hσ]
          exact hu_coc.symm }

private noncomputable def cocycleToHermitian {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (n : ℕ)
    (τ : Eˣ) (G₀ : GL (Fin n) E)
    (hG₀ : (G₀ : Matrix (Fin n) (Fin n) E) = scaledHermitianMatrix E n (τ : E))
    (H₀ : NondegHermitianMatrix (σ : E →+* E) n) (hH₀ : H₀.mat = G₀.1)
    (c : TauCeti.NonabelianH1.Cocycle (DiscreteGaloisGroup F E) (TwistedUnitaryPoints F E n)) :
    NondegHermitianMatrix (σ : E →+* E) n :=
  let u := (c ⟨σ⟩).val
  have hcoc : u * pinnedTheta σ.toRingHom n u = 1 := by
    have hm := TauCeti.NonabelianH1.Cocycle.apply_mul c ⟨σ⟩ ⟨σ⟩
    have h11 : (⟨σ⟩ : DiscreteGaloisGroup F E) * ⟨σ⟩ = 1 :=
      DiscreteGaloisGroup.ext (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ)
    rw [h11, c.apply_one] at hm
    have hm' := congrArg TwistedUnitaryPoints.val hm.symm
    change u * galoisPinnedThetaAction F E n σ u = 1 at hm'
    rw [galoisPinnedThetaAction_apply_of_ne_one F E n hσ] at hm'
    exact hm'
  have hconj : u * G₀ * (BruhatTits.sigmaTransposeGL σ.toRingHom u)⁻¹ * G₀⁻¹ = 1 := by
    rw [mul_assoc u G₀ _, mul_assoc u (G₀ * _) G₀⁻¹,
      ← pinnedTheta_eq_conj_hermitian σ.toRingHom n τ G₀ hG₀ u]
    exact hcoc
  have hG : u * G₀ = G₀ * BruhatTits.sigmaTransposeGL σ.toRingHom u := by
    calc u * G₀
        = (u * G₀ * (BruhatTits.sigmaTransposeGL σ.toRingHom u)⁻¹ * G₀⁻¹) * G₀ *
            BruhatTits.sigmaTransposeGL σ.toRingHom u := by group
      _ = 1 * G₀ * BruhatTits.sigmaTransposeGL σ.toRingHom u := by rw [hconj]
      _ = G₀ * BruhatTits.sigmaTransposeGL σ.toRingHom u := by group
  have hherm : ((u.1 * H₀.mat).map (σ : E →+* E))ᵀ = u.1 * H₀.mat := by
    have hrhs : ((G₀ * BruhatTits.sigmaTransposeGL σ.toRingHom u : GL (Fin n) E) :
        Matrix (Fin n) (Fin n) E) = ((u.1 * H₀.mat).map (σ : E →+* E))ᵀ := by
      rw [Units.val_mul, BruhatTits.coe_sigmaTransposeGL, Matrix.map_mul, Matrix.transpose_mul,
        H₀.hermitian, hH₀]
      rfl
    exact hrhs.symm.trans ((congrArg Units.val hG).symm.trans (by rw [Units.val_mul, hH₀]))
  nondegHermitianOfGL (u.1 * H₀.mat) hherm (u * G₀) (by rw [Units.val_mul, hH₀])

private lemma hermitianToCocycle_apply_of_ne_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (n : ℕ)
    (τ : Eˣ) (G₀ : GL (Fin n) E)
    (hG₀ : (G₀ : Matrix (Fin n) (Fin n) E) = scaledHermitianMatrix E n (τ : E))
    (hG₀_herm : BruhatTits.sigmaTransposeGL (σ : E →+* E) G₀ = G₀)
    (H : NondegHermitianMatrix (σ : E →+* E) n) {γ : E ≃ₐ[F] E} (hγ : γ ≠ 1) :
    (hermitianToCocycle hσ n τ G₀ hG₀ hG₀_herm H ⟨γ⟩).val =
      Matrix.nonsingInvUnit H.mat (Ne.isUnit H.det_ne_zero) * G₀⁻¹ := by
  classical
  change (if (⟨γ⟩ : DiscreteGaloisGroup F E).val = 1 then (1 : TwistedUnitaryPoints F E n)
    else ⟨Matrix.nonsingInvUnit H.mat (Ne.isUnit H.det_ne_zero) * G₀⁻¹⟩).val = _
  split_ifs with heq
  · exact absurd heq hγ
  · rfl

/-- Canonical $\sigma$-skew unit $\tau \in E^\times$ satisfying $\sigma(\tau) = -\tau$,
available in every characteristic. -/
noncomputable def quasiSplitSkewUnit (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) : Eˣ :=
  let θ := (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose
  have hθ : θ ∉ Set.range (algebraMap F E) :=
    (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose_spec
  have hτ_ne : θ - σ θ ≠ 0 := fun h0 ↦
    Algebra.IsQuadraticExtension.apply_sub_self_ne_zero F E hσ hθ
      (sub_eq_zero.mpr (sub_eq_zero.mp h0).symm)
  Units.mk0 (θ - σ θ) hτ_ne

@[simp, grind =]
theorem sigma_quasiSplitSkewUnit (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    σ (quasiSplitSkewUnit F E hσ : E) = -(quasiSplitSkewUnit F E hσ : E) := by
  let θ := (Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E).choose
  have hσσ : Function.Involutive σ :=
    fun x ↦ DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) x
  change σ (θ - σ θ) = -(θ - σ θ)
  rw [map_sub, hσσ θ, neg_sub]

/-- Nondegenerate $\sigma$-Hermitian matrix $J_n(\tau) = \tau^{n-1} \Phi_n$ attached to a
$\sigma$-skew unit $\tau \in E^\times$ (`σ τ = -τ`). -/
@[expose] def scaledNondegHermitianMatrix {E : Type*} [Field E] (σ : E →+* E) (n : ℕ)
    {τ : Eˣ} (hτ : σ (τ : E) = -(τ : E)) : NondegHermitianMatrix σ n where
  mat := scaledHermitianMatrix E n (τ : E)
  hermitian := isHermitian_scaledHermitianMatrix E n hτ
  det_ne_zero := by
    rw [scaledHermitianMatrix_def, Matrix.det_smul, Fintype.card_fin]
    refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Units.ne_zero τ))) ?_
    rw [← coe_pinnedAntidiagGL]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (pinnedAntidiagGL E n).isUnit).ne_zero

@[simp, grind =]
theorem scaledNondegHermitianMatrix_mat {E : Type*} [Field E] (σ : E →+* E) (n : ℕ)
    {τ : Eˣ} (hτ : σ (τ : E) = -(τ : E)) :
    (scaledNondegHermitianMatrix σ n hτ).mat = scaledHermitianMatrix E n (τ : E) :=
  rfl

/-- Congruence invariance of `scaledNondegHermitianMatrix σ n` in $\sigma$-skew units $\tau_1,
\tau_2$ valid in all ranks $n \ge 0$ and all characteristics (including characteristic $2$). -/
theorem areHermitianCongruent_scaledNondegHermitianMatrix {E : Type*} [Field E] (σ : E →+* E)
    (n : ℕ) {τ₁ τ₂ : Eˣ} (hτ₁ : σ (τ₁ : E) = -(τ₁ : E)) (hτ₂ : σ (τ₂ : E) = -(τ₂ : E)) :
    AreHermitianCongruent σ
      (scaledNondegHermitianMatrix σ n hτ₁) (scaledNondegHermitianMatrix σ n hτ₂) := by
  let c : Eˣ := τ₁⁻¹ * τ₂
  have hσc : σ (c : E) = (c : E) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hτ₁, hτ₂, inv_neg, neg_mul_neg]
  have hτ₂_eq : (τ₂ : E) = (c : E) * (τ₁ : E) := by
    simp only [c, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp [τ₁.ne_zero]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · let d : Fin (2 * k) → Eˣ := fun i ↦ if i.1 % 2 = 0 then c ^ (2 * k - 1) else 1
    refine ⟨TauCeti.diagGL d, ?_⟩
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single j
      (fun m _ hm ↦ by simp [TauCeti.diagGL_coe, hm])
      (fun hj ↦ absurd (Finset.mem_univ _) hj)]
    rw [Matrix.mul_apply, Finset.sum_eq_single i
      (fun m _ hm ↦ by simp [Matrix.transpose_apply, TauCeti.diagGL_coe, hm])
      (fun hi ↦ absurd (Finset.mem_univ _) hi)]
    simp only [Matrix.transpose_apply, Matrix.map_apply, TauCeti.diagGL_coe,
      Matrix.diagonal_apply_eq, scaledNondegHermitianMatrix_mat, scaledHermitianMatrix_apply]
    by_cases hij : j = Fin.rev i
    · rw [ite_eq_left hij, ite_eq_left hij]
      have hrev : (i : ℕ) + (j : ℕ) + 1 = 2 * k := by
        have hv := congrArg Fin.val hij
        simp only [Fin.val_rev] at hv
        omega
      have hsc_prod : σ (d i : E) * (d j : E) = (c : E) ^ (2 * k - 1) := by
        by_cases hi0 : (i : ℕ) % 2 = 0
        · have hj0 : (j : ℕ) % 2 ≠ 0 := by omega
          have hdi : (d i : E) = (c : E) ^ (2 * k - 1) := by simp [d, hi0]
          have hdj : (d j : E) = 1 := by simp [d, hj0]
          rw [hdi, hdj, map_pow, hσc, mul_one]
        · have hj0 : (j : ℕ) % 2 = 0 := by omega
          have hdi : (d i : E) = 1 := by simp [d, hi0]
          have hdj : (d j : E) = (c : E) ^ (2 * k - 1) := by simp [d, hj0]
          rw [hdi, hdj, map_one, one_mul]
      calc σ (d i : E) * ((τ₁ : E) ^ (2 * k - 1) * (-1 : E) ^ (i : ℕ)) * (d j : E)
          = (σ (d i : E) * (d j : E)) * (τ₁ : E) ^ (2 * k - 1) * (-1 : E) ^ (i : ℕ) := by ring
        _ = (c : E) ^ (2 * k - 1) * (τ₁ : E) ^ (2 * k - 1) * (-1 : E) ^ (i : ℕ) := by rw [hsc_prod]
        _ = (τ₂ : E) ^ (2 * k - 1) * (-1 : E) ^ (i : ℕ) := by rw [hτ₂_eq, mul_pow]
    · simp [hij]
  · refine ⟨c ^ k • (1 : GL (Fin (2 * k + 1)) E), ?_⟩
    ext i j
    simp only [Units.val_smul, Units.smul_def, Units.val_pow_eq_pow_val, Matrix.smul_apply,
      Units.val_one, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.one_apply, scaledNondegHermitianMatrix_mat, scaledHermitianMatrix_apply,
      Nat.add_sub_cancel]
    rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm])
      (fun hj ↦ absurd (Finset.mem_univ _) hj)]
    rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm])
      (fun hi ↦ absurd (Finset.mem_univ _) hi)]
    simp only [↓reduceIte, mul_one]
    rw [map_pow, hσc, hτ₂_eq, mul_pow, pow_mul]
    by_cases hij : j = Fin.rev i
    · simp only [hij, ↓reduceIte]
      ring
    · simp [hij]

private def scaledAntidiagGL {E : Type*} [Field E] (n : ℕ) (τ : Eˣ) : GL (Fin n) E where
  val := scaledHermitianMatrix E n (τ : E)
  inv := ((τ⁻¹ : Eˣ) : E) ^ (n - 1) •
    (((pinnedAntidiagGL E n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)
  val_inv := by
    rw [scaledHermitianMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow,
      Units.mul_inv, one_pow, one_smul, ← coe_pinnedAntidiagGL (R := E) (n := n),
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
  inv_val := by
    rw [scaledHermitianMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow,
      Units.inv_mul, one_pow, one_smul, ← coe_pinnedAntidiagGL (R := E) (n := n),
      ← Units.val_mul, inv_mul_cancel, Units.val_one]

private noncomputable def quasiSplitG₀ (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (n : ℕ) : GL (Fin n) E :=
  scaledAntidiagGL n (quasiSplitSkewUnit F E hσ)

private lemma quasiSplitG₀_herm (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (n : ℕ) :
    BruhatTits.sigmaTransposeGL (σ : E →+* E) (quasiSplitG₀ F E hσ n) = quasiSplitG₀ F E hσ n :=
  Units.ext (by
    rw [BruhatTits.coe_sigmaTransposeGL]
    exact (scaledNondegHermitianMatrix (σ : E →+* E) n (sigma_quasiSplitSkewUnit F E hσ)).hermitian)

private lemma hermitianToCocycle_cocycleToHermitian {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (n : ℕ)
    (c : TauCeti.NonabelianH1.Cocycle (DiscreteGaloisGroup F E) (TwistedUnitaryPoints F E n)) :
    TauCeti.NonabelianH1.mk (hermitianToCocycle hσ n (quasiSplitSkewUnit F E hσ)
        (quasiSplitG₀ F E hσ n) rfl (quasiSplitG₀_herm F E hσ n)
        (cocycleToHermitian hσ n (quasiSplitSkewUnit F E hσ) (quasiSplitG₀ F E hσ n) rfl
          (scaledNondegHermitianMatrix (σ : E →+* E) n (sigma_quasiSplitSkewUnit F E hσ)) rfl c)) =
      TauCeti.NonabelianH1.mk c := by
  apply TauCeti.NonabelianH1.mk_eq_mk_iff.mpr
  refine ⟨1, fun γ ↦ ?_⟩
  simp only [inv_one, one_mul, smul_one, mul_one]
  apply TwistedUnitaryPoints.ext
  by_cases hγ : γ.val = 1
  · have hγ1 : γ = 1 := DiscreteGaloisGroup.ext hγ
    subst hγ1
    simp
  · have hγσ : γ.val = σ :=
      (Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq F E hσ γ.val).resolve_left hγ
    have hγ_eq : γ = ⟨σ⟩ := DiscreteGaloisGroup.ext hγσ
    subst hγ_eq
    rw [hermitianToCocycle_apply_of_ne_one hσ n (quasiSplitSkewUnit F E hσ)
      (quasiSplitG₀ F E hσ n) rfl (quasiSplitG₀_herm F E hσ n) _ hσ]
    apply Units.ext
    rw [Units.val_mul]
    change (c ⟨σ⟩).val.1 =
      (c ⟨σ⟩).val.1 * (quasiSplitG₀ F E hσ n).1 *
        (((quasiSplitG₀ F E hσ n)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)
    rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

/-- **Galois cohomology classification of inner forms**: for any separable quadratic extension
$E/F$, the pointed set $H^1(\mathrm{Gal}(E/F), U_{E/F}(n)(E))$ (`TauCeti.NonabelianH1`) is
in canonical bijection with `HermitianFormClass σ n`, sending $1$ to the quasi-split form. -/
noncomputable def nonabelianH1EquivHermitianFormClass (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (n : ℕ) :
    TauCeti.NonabelianH1 (DiscreteGaloisGroup F E) (TwistedUnitaryPoints F E n) ≃
      HermitianFormClass (σ : E →+* E) n :=
  let τ := quasiSplitSkewUnit F E hσ
  let hσσ : Function.Involutive σ :=
    fun x ↦ DFunLike.congr_fun (Algebra.IsQuadraticExtension.algEquiv_mul_self F E σ) x
  let G₀ := quasiSplitG₀ F E hσ n
  let H₀ := scaledNondegHermitianMatrix (σ : E →+* E) n (sigma_quasiSplitSkewUnit F E hσ)
  let s := BruhatTits.sigmaTransposeGL (σ : E →+* E)
  have hs_invol : Function.Involutive s :=
    fun g ↦ BruhatTits.sigmaTransposeGL_sigmaTransposeGL hσσ g
  have hG₀_herm : s G₀ = G₀ := quasiSplitG₀_herm F E hσ n
  let fwd : HermitianFormClass (σ : E →+* E) n →
      TauCeti.NonabelianH1 (DiscreteGaloisGroup F E) (TwistedUnitaryPoints F E n) :=
    Quotient.lift
      (fun H ↦ TauCeti.NonabelianH1.mk (hermitianToCocycle hσ n τ G₀ rfl hG₀_herm H))
      (fun H₁ H₂ ⟨P, hP⟩ ↦ by
        apply TauCeti.NonabelianH1.mk_eq_mk_iff.mpr
        refine ⟨⟨(s P)⁻¹⟩, fun γ ↦ ?_⟩
        by_cases hγ : γ.val = 1
        · have hγ1 : γ = 1 := DiscreteGaloisGroup.ext hγ; subst hγ1; simp
        · have hγσ : γ.val = σ :=
            (Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq F E hσ γ.val).resolve_left hγ
          apply TwistedUnitaryPoints.ext
          change (hermitianToCocycle hσ n τ G₀ rfl hG₀_herm H₂ γ).val =
            ((s P)⁻¹)⁻¹ * (hermitianToCocycle hσ n τ G₀ rfl hG₀_herm H₁ γ).val *
              galoisPinnedThetaAction F E n γ.val ((s P)⁻¹)
          have hγ_eq : γ = ⟨σ⟩ := DiscreteGaloisGroup.ext hγσ; subst hγ_eq
          rw [hermitianToCocycle_apply_of_ne_one hσ n τ G₀ rfl hG₀_herm H₂ hσ,
            hermitianToCocycle_apply_of_ne_one hσ n τ G₀ rfl hG₀_herm H₁ hσ,
            galoisPinnedThetaAction_apply_of_ne_one F E n hσ]
          change Matrix.nonsingInvUnit H₂.mat (Ne.isUnit H₂.det_ne_zero) * G₀⁻¹ =
            ((s P)⁻¹)⁻¹ * (Matrix.nonsingInvUnit H₁.mat (Ne.isUnit H₁.det_ne_zero) * G₀⁻¹) *
              pinnedTheta σ.toRingHom n (s P)⁻¹
          rw [pinnedTheta_eq_conj_hermitian σ.toRingHom n τ G₀ rfl (s P)⁻¹]
          have hssP : BruhatTits.sigmaTransposeGL σ.toRingHom (s P)⁻¹ = P⁻¹ := by
            rw [BruhatTits.sigmaTransposeGL_inv]
            exact congrArg Inv.inv (hs_invol P)
          rw [hssP, inv_inv, inv_inv]
          have hG12 : Matrix.nonsingInvUnit H₂.mat (Ne.isUnit H₂.det_ne_zero) =
              s P * Matrix.nonsingInvUnit H₁.mat (Ne.isUnit H₁.det_ne_zero) * P := by
            apply Units.ext
            rw [Units.val_mul, Units.val_mul, BruhatTits.coe_sigmaTransposeGL]; exact hP.symm
          rw [hG12]; group)
  have hbij : Function.Bijective fwd := by
    refine ⟨?_, ?_⟩
    · refine Quotient.ind₂ fun H₁ H₂ h ↦ ?_
      obtain ⟨a, ha⟩ := TauCeti.NonabelianH1.mk_eq_mk_iff.mp h
      apply Quotient.sound
      refine ⟨(s a.val)⁻¹, ?_⟩
      have hσa := congrArg TwistedUnitaryPoints.val (ha ⟨σ⟩)
      change (hermitianToCocycle hσ n τ G₀ rfl hG₀_herm H₂ ⟨σ⟩).val =
        a.val⁻¹ * (hermitianToCocycle hσ n τ G₀ rfl hG₀_herm H₁ ⟨σ⟩).val *
          galoisPinnedThetaAction F E n σ a.val at hσa
      rw [hermitianToCocycle_apply_of_ne_one hσ n τ G₀ rfl hG₀_herm H₂ hσ,
        hermitianToCocycle_apply_of_ne_one hσ n τ G₀ rfl hG₀_herm H₁ hσ,
        galoisPinnedThetaAction_apply_of_ne_one F E n hσ,
        pinnedTheta_eq_conj_hermitian σ.toRingHom n τ G₀ rfl a.val] at hσa
      have hGL : Matrix.nonsingInvUnit H₂.mat (Ne.isUnit H₂.det_ne_zero) =
          a.val⁻¹ * Matrix.nonsingInvUnit H₁.mat (Ne.isUnit H₁.det_ne_zero) * (s a.val)⁻¹ := by
        calc Matrix.nonsingInvUnit H₂.mat (Ne.isUnit H₂.det_ne_zero)
            = (Matrix.nonsingInvUnit H₂.mat (Ne.isUnit H₂.det_ne_zero) * G₀⁻¹) * G₀ := by group
          _ = (a.val⁻¹ * (Matrix.nonsingInvUnit H₁.mat (Ne.isUnit H₁.det_ne_zero) * G₀⁻¹) *
                (G₀ * (s a.val)⁻¹ * G₀⁻¹)) * G₀ := by rw [hσa]; rfl
          _ = a.val⁻¹ * Matrix.nonsingInvUnit H₁.mat (Ne.isUnit H₁.det_ne_zero) * (s a.val)⁻¹ := by
                group
      have hmat := congrArg Units.val hGL
      rw [Units.val_mul, Units.val_mul] at hmat
      have hs_inv : (((s a.val)⁻¹ : GL (Fin n) E).1.map (σ : E →+* E))ᵀ =
          (a.val⁻¹ : GL (Fin n) E).1 := by
        rw [← BruhatTits.coe_sigmaTransposeGL (σ : E →+* E) (s a.val)⁻¹]
        congr 1
        dsimp [s]
        rw [BruhatTits.sigmaTransposeGL_inv]
        exact congrArg Inv.inv (hs_invol a.val)
      rw [hs_inv]
      exact hmat.symm
    · intro x
      induction x using TauCeti.NonabelianH1.induction_on with
      | mk c =>
        refine ⟨Quotient.mk _ (cocycleToHermitian hσ n τ G₀ rfl H₀ rfl c),
          hermitianToCocycle_cocycleToHermitian hσ n c⟩
  (Equiv.ofBijective fwd hbij).symm

/-- Inverse evaluation of `nonabelianH1EquivHermitianFormClass` on any `[H]`: it sends `[H]` to
the cohomology class of a cocycle `c` with `(c ⟨σ⟩).val.1 * H₀.mat = H.mat` (for the canonical
quasi-split matrix `H₀`) and `c γ = 1` for `γ ≠ ⟨σ⟩`. -/
theorem nonabelianH1EquivHermitianFormClass_symm_mk (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (H : NondegHermitianMatrix (σ : E →+* E) n) :
    ∃ c : TauCeti.NonabelianH1.Cocycle (DiscreteGaloisGroup F E) (TwistedUnitaryPoints F E n),
      (nonabelianH1EquivHermitianFormClass F E hσ n).symm
          (Quotient.mk (hermitianCongruentSetoid (σ : E →+* E) n) H) =
        TauCeti.NonabelianH1.mk c ∧
      (c ⟨σ⟩).val.1 *
          (scaledNondegHermitianMatrix (σ : E →+* E) n (sigma_quasiSplitSkewUnit F E hσ)).mat =
        H.mat ∧
      ∀ γ : DiscreteGaloisGroup F E, γ ≠ ⟨σ⟩ → c γ = 1 := by
  let c := hermitianToCocycle hσ n (quasiSplitSkewUnit F E hσ) (quasiSplitG₀ F E hσ n) rfl
    (quasiSplitG₀_herm F E hσ n) H
  refine ⟨c, rfl, ?_, ?_⟩
  · rw [hermitianToCocycle_apply_of_ne_one hσ n (quasiSplitSkewUnit F E hσ)
      (quasiSplitG₀ F E hσ n) rfl (quasiSplitG₀_herm F E hσ n) H hσ, Units.val_mul]
    change H.mat * ((quasiSplitG₀ F E hσ n)⁻¹ : GL (Fin n) E).1 * (quasiSplitG₀ F E hσ n).1 =
      H.mat
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  · intro γ hγ
    have hγ1 : γ.val = 1 := by
      by_contra hne
      exact hγ (DiscreteGaloisGroup.ext
        ((Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq F E hσ γ.val).resolve_left hne))
    have h1 : γ = 1 := DiscreteGaloisGroup.ext hγ1
    subst h1
    exact c.apply_one

/-- Inverse evaluation of `nonabelianH1EquivHermitianFormClass` on `[H]` matching a cocycle `c`
with `(c ⟨σ⟩).val.1 * H₀.mat = H.mat`. -/
theorem nonabelianH1EquivHermitianFormClass_symm_mk_eq (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (c : TauCeti.NonabelianH1.Cocycle (DiscreteGaloisGroup F E) (TwistedUnitaryPoints F E n))
    (H : NondegHermitianMatrix (σ : E →+* E) n)
    (hH : (c ⟨σ⟩).val.1 *
      (scaledNondegHermitianMatrix (σ : E →+* E) n (sigma_quasiSplitSkewUnit F E hσ)).mat =
        H.mat) :
    (nonabelianH1EquivHermitianFormClass F E hσ n).symm
        (Quotient.mk (hermitianCongruentSetoid (σ : E →+* E) n) H) =
      TauCeti.NonabelianH1.mk c := by
  have heq : H = cocycleToHermitian hσ n (quasiSplitSkewUnit F E hσ) (quasiSplitG₀ F E hσ n) rfl
      (scaledNondegHermitianMatrix (σ : E →+* E) n (sigma_quasiSplitSkewUnit F E hσ)) rfl c :=
    NondegHermitianMatrix.ext hH.symm
  rw [heq]
  exact hermitianToCocycle_cocycleToHermitian hσ n c

/-- Forward evaluation of `nonabelianH1EquivHermitianFormClass` on a cocycle `c` matching `H` via
`(c ⟨σ⟩).val.1 * H₀.mat = H.mat`. -/
theorem nonabelianH1EquivHermitianFormClass_apply_mk (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n : ℕ}
    (c : TauCeti.NonabelianH1.Cocycle (DiscreteGaloisGroup F E) (TwistedUnitaryPoints F E n))
    (H : NondegHermitianMatrix (σ : E →+* E) n)
    (hH : (c ⟨σ⟩).val.1 *
      (scaledNondegHermitianMatrix (σ : E →+* E) n (sigma_quasiSplitSkewUnit F E hσ)).mat =
        H.mat) :
    nonabelianH1EquivHermitianFormClass F E hσ n (TauCeti.NonabelianH1.mk c) =
      Quotient.mk (hermitianCongruentSetoid (σ : E →+* E) n) H :=
  (Equiv.eq_symm_apply _).mp
    (nonabelianH1EquivHermitianFormClass_symm_mk_eq F E hσ c H hH).symm

/-- Under the inverse cohomology bijection, the quasi-split form
`scaledNondegHermitianMatrix (σ : E →+* E) n hτ` for any $\sigma$-skew unit $\tau$ maps to the
distinguished point $1 \in H^1$. -/
@[simp, grind =]
theorem nonabelianH1EquivHermitianFormClass_symm_mk_scaled (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (n : ℕ)
    {τ : Eˣ} (hτ : σ (τ : E) = -(τ : E)) :
    (nonabelianH1EquivHermitianFormClass F E hσ n).symm
        (Quotient.mk (hermitianCongruentSetoid (σ : E →+* E) n)
          (scaledNondegHermitianMatrix (σ : E →+* E) n hτ)) =
      1 := by
  have hq : Quotient.mk (hermitianCongruentSetoid (σ : E →+* E) n)
        (scaledNondegHermitianMatrix (σ : E →+* E) n hτ) =
      Quotient.mk (hermitianCongruentSetoid (σ : E →+* E) n)
        (scaledNondegHermitianMatrix (σ : E →+* E) n (sigma_quasiSplitSkewUnit F E hσ)) :=
    Quotient.sound (areHermitianCongruent_scaledNondegHermitianMatrix (σ : E →+* E) n hτ _)
  rw [hq, TauCeti.NonabelianH1.one_def]
  exact nonabelianH1EquivHermitianFormClass_symm_mk_eq F E hσ 1
    (scaledNondegHermitianMatrix (σ : E →+* E) n (sigma_quasiSplitSkewUnit F E hσ)) (by simp)

/-- Pointedness of `nonabelianH1EquivHermitianFormClass`: $1 \in H^1$ maps to the congruence
class of `scaledNondegHermitianMatrix (σ : E →+* E) n hτ` for every $\sigma$-skew unit
$\tau \in E^\times$. -/
theorem nonabelianH1EquivHermitianFormClass_one (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (n : ℕ)
    {τ : Eˣ} (hτ : σ (τ : E) = -(τ : E)) :
    nonabelianH1EquivHermitianFormClass F E hσ n 1 =
      Quotient.mk (hermitianCongruentSetoid (σ : E →+* E) n)
        (scaledNondegHermitianMatrix (σ : E →+* E) n hτ) :=
  (Equiv.eq_symm_apply _).mp
    (nonabelianH1EquivHermitianFormClass_symm_mk_scaled F E hσ n hτ).symm

/-- Canonical `@[simp]` form of `nonabelianH1EquivHermitianFormClass_one` using
`quasiSplitSkewUnit`. -/
@[simp, grind =]
theorem nonabelianH1EquivHermitianFormClass_one_canon (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) (n : ℕ) :
    nonabelianH1EquivHermitianFormClass F E hσ n 1 =
      Quotient.mk (hermitianCongruentSetoid (σ : E →+* E) n)
        (scaledNondegHermitianMatrix (σ : E →+* E) n (sigma_quasiSplitSkewUnit F E hσ)) :=
  nonabelianH1EquivHermitianFormClass_one F E hσ n (sigma_quasiSplitSkewUnit F E hσ)

/-- Concrete inner-form separation over $\mathbb{C}/\mathbb{R}$: the split form $U(1,1)$
(discriminant $-1$) and the compact form $U(2)$ (discriminant $+1$) represent distinct classes in
`HermitianFormClass (starRingEnd ℂ) 2`, witnessed directly by `hermitianDiscriminant`. -/
theorem exists_distinct_hermitianFormClass :
    ∃ (hq : Algebra.IsQuadraticExtension ℝ ℂ) (hσ : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1)
      (C₁ C₂ : HermitianFormClass (starRingEnd ℂ) 2),
      let : Algebra.IsQuadraticExtension ℝ ℂ := hq
      C₁ ≠ C₂ ∧
      hermitianDiscriminant ℝ ℂ hσ 2 C₁ ≠ hermitianDiscriminant ℝ ℂ hσ 2 C₂ := by
  let hq : Algebra.IsQuadraticExtension ℝ ℂ :=
    ⟨by simpa using Module.finrank_eq_card_basis Complex.basisOneI⟩
  let : Algebra.IsQuadraticExtension ℝ ℂ := hq
  have hσ : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := fun h ↦ by
    have hI := congrArg (fun f : ℂ ≃ₐ[ℝ] ℂ ↦ f Complex.I) h
    simp only [Complex.conjAe_coe, Complex.conj_I, AlgEquiv.one_apply] at hI
    have him := congrArg Complex.im hI
    simp at him
    linarith
  let H₁ : NondegHermitianMatrix (starRingEnd ℂ) 2 :=
    { mat := 1
      hermitian := by simp
      det_ne_zero := by simp }
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  let H₂ : NondegHermitianMatrix (starRingEnd ℂ) 2 :=
    { mat := J
      hermitian := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [J]
      det_ne_zero := by simp [J] }
  let C₁ : HermitianFormClass (starRingEnd ℂ) 2 :=
    Quotient.mk (hermitianCongruentSetoid (starRingEnd ℂ) 2) H₁
  let C₂ : HermitianFormClass (starRingEnd ℂ) 2 :=
    Quotient.mk (hermitianCongruentSetoid (starRingEnd ℂ) 2) H₂
  have hd₁ : algebraMap ℝ ℂ ((1 : ℝˣ) : ℝ) = H₁.mat.det := by simp [H₁]
  have hd₂ : algebraMap ℝ ℂ ((-1 : ℝˣ) : ℝ) = H₂.mat.det := by
    simp [H₂, J, Matrix.det_diagonal, Fin.prod_univ_two]
  have hdisc : hermitianDiscriminant ℝ ℂ hσ 2 C₁ ≠ hermitianDiscriminant ℝ ℂ hσ 2 C₂ := by
    intro h
    change hermitianDiscriminant ℝ ℂ hσ 2
        (Quotient.mk (hermitianCongruentSetoid (Complex.conjAe : ℂ →+* ℂ) 2) H₁) =
      hermitianDiscriminant ℝ ℂ hσ 2
        (Quotient.mk (hermitianCongruentSetoid (Complex.conjAe : ℂ →+* ℂ) 2) H₂) at h
    rw [hermitianDiscriminant_mk_of_eq ℝ ℂ hσ H₁ hd₁,
      hermitianDiscriminant_mk_of_eq ℝ ℂ hσ H₂ hd₂, QuotientGroup.eq,
      TauCeti.mem_normGroup_iff] at h
    rcases h with ⟨y, hy⟩
    have hyc : algebraMap ℝ ℂ (Algebra.norm ℝ (y : ℂ)) = -1 := by
      rw [hy]
      simp
    rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul ℝ ℂ hσ (y : ℂ)] at hyc
    have hre := congrArg Complex.re hyc
    have hsq : ((y : ℂ) * Complex.conjAe (y : ℂ)).re = Complex.normSq (y : ℂ) := by
      rw [Complex.conjAe_coe, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    rw [hsq] at hre
    have hnonneg : 0 ≤ Complex.normSq (y : ℂ) := Complex.normSq_nonneg _
    simp only [Complex.neg_re, Complex.one_re] at hre
    linarith
  exact ⟨hq, hσ, C₁, C₂, fun h ↦ hdisc (congrArg _ h), hdisc⟩

end Hilbert90AndInnerForms

end UnitaryEndoscopy
