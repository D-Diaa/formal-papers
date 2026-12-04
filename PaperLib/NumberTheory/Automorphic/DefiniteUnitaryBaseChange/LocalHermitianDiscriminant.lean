/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.IsobaricContragredientDual
public import PaperLib.NumberTheory.Automorphic.SatakeMultiplicity
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CM Hermitian Discriminant Invariants, Principal Minor Positivity, and Local Hyperspecial Places

Over a CM number field $E$ with maximal totally real subfield $E^+$ (`maximalRealSubfield E`)
and complex conjugation $c = \mathrm{IsCMField.complexConj}\,E$, this module develops the global
and local arithmetic of Hermitian matrices $J \in M_n(E)$:

1. **CM Hermitian determinant reality and discriminant norm-class invariance**: proves that every CM
   Hermitian matrix $J$ ($J^{\bar{\cdot}} = J^{\mathsf{T}}$) has $E^+$-rational determinant, trace,
   and diagonal entries; establishes the congruence determinant law
   $\det(A J \bar{A}^{\mathsf{T}}) = (\det A)\,\overline{\det A}\,\det J$ and proves that CM
   congruence preserves both the unsigned Hermitian discriminant class
   $\det J \bmod N_{E/E^+}(E^\times)$ and the Landherr signed discriminant class
   $(-1)^{n(n-1)/2} \det J \bmod N_{E/E^+}(E^\times)$ in $(E^+)^\times / N_{E/E^+}(E^\times)$.
2. **Archimedean positivity of determinants, traces, and principal minors**: proves that whenever a
   complex embedding $\tau : E \to+* \mathbb{C}$ satisfies `(J.map τ).PosDef`, the embedded
   determinant $\tau(\det J)$, trace $\tau(\mathrm{tr}\,J)$ (for $n \ge 1$), diagonal entries, and
   every principal minor $\tau(\det(J_{f, f}))$ (for injective $f : \mathrm{Fin}\,k \to
   \mathrm{Fin}\,n$) are strictly positive real numbers, and $J$ and all its principal submatrices
   are invertible over $E$.
3. **Finite bad-place set $S_J$ and unramified hyperspecial self-duality**: characterizes the
   hyperspecial subgroup $K_w = \mathrm{GL}_n(\mathcal{O}_{E_w})$ by integral entries and unit
   determinant, constructs the canonical exact finite bad-place set
   `hermitianBadPlaces J : Finset (HeightOneSpectrum (𝓞 E))` outside which
   $\iota_w(J) \in K_w$, proves automatic CM prime-conjugation symmetry
   `conjPrime E w ∈ hermitianBadPlaces J ↔ w ∈ hermitianBadPlaces J` for CM Hermitian $J$, and
   proves that the unitary congruence automorphism $g \mapsto J_w^{-1} (g^{-1})^{\mathsf{T}} J_w$
   preserves $K_w$ for every $w \notin S_J$.
4. **Concrete realizations and sharpness counterexamples**: proves `hermitianBadPlaces I_n = ∅`,
   positive-definite diagonal realizations over arbitrary CM fields and $\mathbb{Q}(i)$,
   indefiniteness and non-congruence sharpness of $\mathrm{diag}(1, -1)$ (having $\det = -1 < 0$
   and nontrivial discriminant class despite empty bad-place set), non-hyperspecial sharpness of
   $\mathrm{diag}(\varpi_w, 1)$ (showing both failure of membership in $K_w$ and failure of
   $K_w$-stability under unitary congruence), and existence of totally positive-definite CM
   Hermitian matrices with nonempty bad-place set containing any prescribed prime $w$.

## Main definitions

* `IsCMHermitian`, `cmCongruence`, `cmNormUnitHom`, `cmNormSubgroup`
* `hermitianDiscriminantClass`, `hermitianSignedDiscriminantClass`
* `localMatrixGL`, `invTransposeEquiv`, `unitaryCongruenceAut`, `hermitianBadPlaces`

## Main results

* `complexConj_det_of_isCMHermitian`, `det_cmCongruence`,
  `hermitianDiscriminantClass_cmCongruence`
* `det_map_pos_of_posDef`, `det_submatrix_map_pos_of_posDef`, `trace_map_pos_of_posDef`
* `mem_localHyperspecialSubgroup_iff_entries_and_det`,
  `conjPrime_mem_hermitianBadPlaces_iff_of_isCMHermitian`,
  `unitaryCongruenceAut_localMatrixGL_mem_iff`
* `posDef_map_one_cm`, `indefinite_diag_one_neg_one_sharpness`,
  `local_uniformizer_diag_notMem_localHyperspecialSubgroup`

## References

* W. Landherr, *Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper*,
  *Abh. Math. Sem. Univ. Hamburg* 11 (1936), 245–248.
* R. Jacobowitz, *Hermitian forms over local fields*, *Amer. J. Math.* 84 (1962), 441–465.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, *J. Amer. Math. Soc.* 5
  (1992), 373–444, §2.
* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics 93, American Mathematical Society, Providence, RI, 1997, Ch. I.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013.
-/

public noncomputable section

open PaperLib.AutomorphicForm Complex IsDedekindDomain Matrix NumberField Polynomial
open scoped BigOperators ComplexConjugate ComplexOrder MatrixGroups NumberField

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

private lemma map_one_matrix {n : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) : (1 : Matrix (Fin n) (Fin n) R).map f = 1 :=
  Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

private lemma inv_diagonalGL {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ) :
    (diagonalGL d)⁻¹ = diagonalGL (fun i ↦ (d i)⁻¹) :=
  inv_eq_of_mul_eq_one_right <| Units.ext <| Matrix.ext fun i j ↦ by
    rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

/-! ### 1. CM Hermitian Forms, Determinant Reality, and Discriminant Norm-Class Invariance -/

section CMHermitianDiscriminant

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- A square matrix $J \in M_n(E)$ over a CM number field $E$ is CM-Hermitian if entrywise
application of `IsCMField.complexConj E` equals its transpose $J^{\mathsf{T}}$. -/
def IsCMHermitian {n : ℕ} (J : Matrix (Fin n) (Fin n) E) : Prop :=
  J.map (IsCMField.complexConj E) = Jᵀ

/-- Entrywise characterization of `IsCMHermitian`. -/
theorem isCMHermitian_iff_apply {n : ℕ} {J : Matrix (Fin n) (Fin n) E} :
    IsCMHermitian J ↔ ∀ i j : Fin n, IsCMField.complexConj E (J i j) = J j i :=
  ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ Matrix.ext fun i j ↦ h i j⟩

/-- Equivalence of `IsCMHermitian J` with `Jᴴ = J` under `IsCMField.starRing`. -/
theorem isCMHermitian_iff_conjTranspose {n : ℕ} {J : Matrix (Fin n) (Fin n) E} :
    IsCMHermitian J ↔ Jᴴ = J := by
  rw [isCMHermitian_iff_apply]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ h j i, fun h i j ↦ congrFun (congrFun h j) i⟩

/-- The identity matrix $I_n$ is CM-Hermitian. -/
theorem isCMHermitian_one (n : ℕ) : IsCMHermitian (1 : Matrix (Fin n) (Fin n) E) :=
  isCMHermitian_iff_apply.mpr fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]

/-- A diagonal matrix is CM-Hermitian iff every diagonal entry is fixed by CM conjugation. -/
theorem isCMHermitian_diagonal_iff {n : ℕ} {d : Fin n → E} :
    IsCMHermitian (Matrix.diagonal d) ↔ ∀ i : Fin n, IsCMField.complexConj E (d i) = d i := by
  rw [isCMHermitian_iff_apply]
  refine ⟨fun h i ↦ by simpa using h i i, fun h i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simpa using h i
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]

/-- Every principal submatrix $J_{f, f}$ of a CM-Hermitian matrix $J$ is CM-Hermitian. -/
theorem IsCMHermitian.submatrix {n k : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsCMHermitian J) (f : Fin k → Fin n) : IsCMHermitian (J.submatrix f f) :=
  isCMHermitian_iff_apply.mpr fun i j ↦ isCMHermitian_iff_apply.mp hJ (f i) (f j)

/-- The inverse of an invertible CM-Hermitian matrix is CM-Hermitian. -/
theorem IsCMHermitian.nonsing_inv {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsCMHermitian J) (hdet : IsUnit J.det) : IsCMHermitian J⁻¹ := by
  rw [isCMHermitian_iff_conjTranspose] at hJ ⊢
  have hmul : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hdet
  have hmulH : (J⁻¹)ᴴ * J = 1 := by
    have h := congrArg Matrix.conjTranspose hmul
    rwa [Matrix.conjTranspose_mul, hJ, Matrix.conjTranspose_one] at h
  calc (J⁻¹)ᴴ = (J⁻¹)ᴴ * (J * J⁻¹) := by rw [hmul, Matrix.mul_one]
    _ = ((J⁻¹)ᴴ * J) * J⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = J⁻¹ := by rw [hmulH, Matrix.one_mul]

/-- **CM Hermitian Congruence**: sends $(A, J) \in M_n(E)^2$ to $A J \bar{A}^{\mathsf{T}}$. -/
def cmCongruence {n : ℕ} (A J : Matrix (Fin n) (Fin n) E) : Matrix (Fin n) (Fin n) E :=
  A * J * (A.map (IsCMField.complexConj E))ᵀ

@[simp]
theorem cmCongruence_one {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    cmCongruence (1 : Matrix (Fin n) (Fin n) E) J = J := by
  unfold cmCongruence
  rw [show (1 : Matrix (Fin n) (Fin n) E).map (IsCMField.complexConj E) = 1 from
    map_one_matrix (IsCMField.complexConj E).toRingHom,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Left action law for `cmCongruence`: $(A B) \cdot J = A \cdot (B \cdot J)$. -/
theorem cmCongruence_mul {n : ℕ} (A B J : Matrix (Fin n) (Fin n) E) :
    cmCongruence (A * B) J = cmCongruence A (cmCongruence B J) := by
  unfold cmCongruence
  have hmap : ((A * B).map (IsCMField.complexConj E))ᵀ =
      (B.map (IsCMField.complexConj E))ᵀ * (A.map (IsCMField.complexConj E))ᵀ := by
    rw [← Matrix.transpose_mul]; congr 1
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hmap]; simp only [Matrix.mul_assoc]

/-- CM congruence preserves CM-Hermiticity. -/
theorem IsCMHermitian.cmCongruence {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsCMHermitian J) (A : Matrix (Fin n) (Fin n) E) :
    IsCMHermitian (cmCongruence A J) := by
  rw [isCMHermitian_iff_conjTranspose] at hJ ⊢
  have hct : (A.map (IsCMField.complexConj E))ᵀ = Aᴴ := Matrix.ext fun _ _ ↦ rfl
  change (A * J * (A.map (IsCMField.complexConj E))ᵀ)ᴴ = A * J * (A.map (IsCMField.complexConj E))ᵀ
  rw [hct, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hJ, Matrix.mul_assoc]

/-- **CM Hermitian Determinant Reality**: every CM-Hermitian matrix $J \in M_n(E)$ satisfies
$\overline{\det J} = \det J$. -/
theorem complexConj_det_of_isCMHermitian {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsCMHermitian J) : IsCMField.complexConj E J.det = J.det := by
  have hmap : IsCMField.complexConj E J.det = (J.map (IsCMField.complexConj E)).det :=
    RingHom.map_det (IsCMField.complexConj E).toRingHom J
  rw [hmap, hJ, Matrix.det_transpose]

/-- The determinant of a CM-Hermitian matrix lies in the maximal totally real subfield $E^+$. -/
theorem det_mem_maximalRealSubfield_of_isCMHermitian {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsCMHermitian J) : J.det ∈ maximalRealSubfield E :=
  (IsCMField.complexConj_eq_self_iff E J.det).mp (complexConj_det_of_isCMHermitian hJ)

/-- Every diagonal entry of a CM-Hermitian matrix is fixed by CM conjugation. -/
theorem complexConj_diag_of_isCMHermitian {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsCMHermitian J) (i : Fin n) : IsCMField.complexConj E (J i i) = J i i :=
  isCMHermitian_iff_apply.mp hJ i i

/-- **CM Hermitian Trace Reality**: $\overline{\mathrm{tr}\,J} = \mathrm{tr}\,J$ and hence
$\mathrm{tr}\,J \in E^+$. -/
theorem complexConj_trace_of_isCMHermitian {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsCMHermitian J) :
    IsCMField.complexConj E J.trace = J.trace ∧ J.trace ∈ maximalRealSubfield E := by
  have htr : IsCMField.complexConj E J.trace = J.trace := by
    rw [Matrix.trace, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ complexConj_diag_of_isCMHermitian hJ i
  exact ⟨htr, (IsCMField.complexConj_eq_self_iff E J.trace).mp htr⟩

/-- **Congruence Determinant Law**: for all $A, J \in M_n(E)$,
$\det(A J \bar{A}^{\mathsf{T}}) = (\det A)\,\overline{\det A}\,\det J$. -/
theorem det_cmCongruence {n : ℕ} (A J : Matrix (Fin n) (Fin n) E) :
    (cmCongruence A J).det = A.det * IsCMField.complexConj E A.det * J.det := by
  unfold cmCongruence
  have hmap : (A.map (IsCMField.complexConj E)).det = IsCMField.complexConj E A.det :=
    (RingHom.map_det (IsCMField.complexConj E).toRingHom A).symm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hmap]
  ring

/-- Congruence by an invertible matrix preserves invertibility. -/
theorem isUnit_det_cmCongruence_iff {n : ℕ} {A J : Matrix (Fin n) (Fin n) E}
    (hA : IsUnit A.det) : IsUnit (cmCongruence A J).det ↔ IsUnit J.det := by
  rw [det_cmCongruence, IsUnit.mul_iff]
  exact and_iff_right (hA.mul (hA.map (IsCMField.complexConj E).toRingHom))

/-- Relative CM norm $N_{E/E^+}(x) = x \bar{x} \in E^+$. -/
def cmNormReal (x : E) : maximalRealSubfield E :=
  ⟨x * IsCMField.complexConj E x,
    (IsCMField.complexConj_eq_self_iff E _).mp
      (by rw [map_mul, IsCMField.complexConj_apply_apply, mul_comm])⟩

@[simp]
theorem coe_cmNormReal (x : E) : (cmNormReal x : E) = x * IsCMField.complexConj E x := by
  unfold cmNormReal; rfl

/-- Under every complex embedding $\tau : E \to+* \mathbb{C}$, $\tau(N_{E/E^+}(x)) =
\|\tau(x)\|^2 \in \mathbb{R}_{\ge 0}$. -/
theorem embedding_cmNormReal_eq_norm_sq (τ : E →+* ℂ) (x : E) :
    τ (cmNormReal x : E) = ((‖τ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [coe_cmNormReal, map_mul, IsCMField.complexEmbedding_complexConj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- For every nonzero $x \in E$ and every complex embedding $\tau : E \to+* \mathbb{C}$,
$\tau(N_{E/E^+}(x))$ is a strictly positive real number. -/
theorem re_embedding_cmNormReal_pos (τ : E →+* ℂ) {x : E} (hx : x ≠ 0) :
    0 < (τ (cmNormReal x : E)).re ∧ (τ (cmNormReal x : E)).im = 0 := by
  rw [embedding_cmNormReal_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sq_pos_of_pos (norm_pos_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr hx)), rfl⟩

variable (E) in
/-- Relative CM norm homomorphism $N_{E/E^+} : E^\times \to* (E^+)^\times$. -/
def cmNormUnitHom : Eˣ →* (maximalRealSubfield E)ˣ where
  toFun u :=
    { val := cmNormReal (u : E)
      inv := cmNormReal ((u⁻¹ : Eˣ) : E)
      val_inv := Subtype.ext <| by
        change (u : E) * IsCMField.complexConj E (u : E) *
          (((u⁻¹ : Eˣ) : E) * IsCMField.complexConj E ((u⁻¹ : Eˣ) : E)) = 1
        calc (u : E) * IsCMField.complexConj E (u : E) *
              (((u⁻¹ : Eˣ) : E) * IsCMField.complexConj E ((u⁻¹ : Eˣ) : E))
            = ((u : E) * ((u⁻¹ : Eˣ) : E)) *
                IsCMField.complexConj E ((u : E) * ((u⁻¹ : Eˣ) : E)) := by rw [map_mul]; ring
          _ = 1 := by rw [Units.mul_inv, map_one, mul_one]
      inv_val := Subtype.ext <| by
        change (((u⁻¹ : Eˣ) : E) * IsCMField.complexConj E ((u⁻¹ : Eˣ) : E)) *
          ((u : E) * IsCMField.complexConj E (u : E)) = 1
        calc (((u⁻¹ : Eˣ) : E) * IsCMField.complexConj E ((u⁻¹ : Eˣ) : E)) *
              ((u : E) * IsCMField.complexConj E (u : E))
            = (((u⁻¹ : Eˣ) : E) * (u : E)) *
                IsCMField.complexConj E (((u⁻¹ : Eˣ) : E) * (u : E)) := by rw [map_mul]; ring
          _ = 1 := by rw [Units.inv_mul, map_one, mul_one] }
  map_one' := Units.ext (Subtype.ext (by change (1 : E) * IsCMField.complexConj E 1 = 1; simp))
  map_mul' u v := Units.ext <| Subtype.ext <| by
    change ((u * v : Eˣ) : E) * IsCMField.complexConj E ((u * v : Eˣ) : E) =
      ((u : E) * IsCMField.complexConj E (u : E)) * ((v : E) * IsCMField.complexConj E (v : E))
    rw [Units.val_mul, map_mul]; ring

@[simp]
theorem coe_cmNormUnitHom (u : Eˣ) :
    ((cmNormUnitHom E u : maximalRealSubfield E) : E) =
      (u : E) * IsCMField.complexConj E (u : E) := by
  unfold cmNormUnitHom cmNormReal; rfl

variable (E) in
/-- The subgroup $N_{E/E^+}(E^\times) \le (E^+)^\times$ of relative CM norms. -/
def cmNormSubgroup : Subgroup (maximalRealSubfield E)ˣ :=
  (cmNormUnitHom E).range

/-- Membership characterization of `cmNormSubgroup E`. -/
theorem mem_cmNormSubgroup_iff (r : (maximalRealSubfield E)ˣ) :
    r ∈ cmNormSubgroup E ↔ ∃ u : Eˣ, cmNormUnitHom E u = r :=
  Iff.rfl

/-- **Non-Triviality of the CM Norm Quotient**: $-1 \notin N_{E/E^+}(E^\times)$ over every CM
number field $E$ (since every CM norm is totally positive). -/
theorem neg_one_notMem_cmNormSubgroup :
    (-1 : (maximalRealSubfield E)ˣ) ∉ cmNormSubgroup E := by
  rintro ⟨u, hu⟩
  obtain ⟨τ⟩ := (inferInstance : Nonempty (E →+* ℂ))
  have hpos := (re_embedding_cmNormReal_pos τ u.ne_zero).1
  have hval : (cmNormReal (u : E) : E) = -1 := by
    have h1 := congrArg (fun z : (maximalRealSubfield E)ˣ ↦ ((z : maximalRealSubfield E) : E)) hu
    simpa [coe_cmNormUnitHom, coe_cmNormReal] using h1
  rw [hval, map_neg, map_one, Complex.neg_re, Complex.one_re] at hpos
  linarith

/-- Canonical lift of $\det J$ to $E^+$ for a CM-Hermitian matrix $J \in M_n(E)$. -/
def cmHermitianDetReal {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (hJ : IsCMHermitian J) :
    maximalRealSubfield E :=
  ⟨J.det, det_mem_maximalRealSubfield_of_isCMHermitian hJ⟩

@[simp]
theorem coe_cmHermitianDetReal {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (hJ : IsCMHermitian J) :
    (cmHermitianDetReal J hJ : E) = J.det := by
  unfold cmHermitianDetReal; rfl

/-- Canonical lift of $\det J$ to $(E^+)^\times$ for invertible CM-Hermitian $J \in M_n(E)$. -/
def cmHermitianDetRealUnit {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (hJ : IsCMHermitian J)
    (hdet : IsUnit J.det) : (maximalRealSubfield E)ˣ :=
  Units.mk0 (cmHermitianDetReal J hJ) fun h0 ↦ hdet.ne_zero (congrArg Subtype.val h0)

@[simp]
theorem coe_cmHermitianDetRealUnit {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (hJ : IsCMHermitian J)
    (hdet : IsUnit J.det) :
    ((cmHermitianDetRealUnit J hJ hdet : maximalRealSubfield E) : E) = J.det := by
  unfold cmHermitianDetRealUnit cmHermitianDetReal; rfl

/-- Exact unit identity in $(E^+)^\times$:
$\det(A J \bar{A}^{\mathsf{T}}) = N_{E/E^+}(\det A) \cdot \det J$. -/
theorem cmHermitianDetRealUnit_cmCongruence {n : ℕ} {A J : Matrix (Fin n) (Fin n) E}
    (hJ : IsCMHermitian J) (hA : IsUnit A.det) (hdet : IsUnit J.det) :
    cmHermitianDetRealUnit (cmCongruence A J) (hJ.cmCongruence A)
        ((isUnit_det_cmCongruence_iff hA).mpr hdet) =
      cmNormUnitHom E hA.unit * cmHermitianDetRealUnit J hJ hdet := by
  apply Units.ext; apply Subtype.ext
  rw [coe_cmHermitianDetRealUnit]
  change (cmCongruence A J).det =
    ((cmNormUnitHom E hA.unit : maximalRealSubfield E) : E) *
      ((cmHermitianDetRealUnit J hJ hdet : maximalRealSubfield E) : E)
  rw [coe_cmNormUnitHom, coe_cmHermitianDetRealUnit]
  exact det_cmCongruence A J

/-- **Hermitian Discriminant Norm-Class Invariant**: the coset
$[\det J] \in (E^+)^\times / N_{E/E^+}(E^\times)$. -/
def hermitianDiscriminantClass {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (hJ : IsCMHermitian J)
    (hdet : IsUnit J.det) : (maximalRealSubfield E)ˣ ⧸ cmNormSubgroup E :=
  QuotientGroup.mk (cmHermitianDetRealUnit J hJ hdet)

/-- **Congruence Invariance of the Hermitian Discriminant Class** (Landherr 1936; Shimura 1997,
Ch. I): CM congruence by any $A \in \mathrm{GL}_n(E)$ preserves `hermitianDiscriminantClass`. -/
theorem hermitianDiscriminantClass_cmCongruence {n : ℕ} {A J : Matrix (Fin n) (Fin n) E}
    (hJ : IsCMHermitian J) (hA : IsUnit A.det) (hdet : IsUnit J.det) :
    hermitianDiscriminantClass (cmCongruence A J) (hJ.cmCongruence A)
        ((isUnit_det_cmCongruence_iff hA).mpr hdet) =
      hermitianDiscriminantClass J hJ hdet := by
  unfold hermitianDiscriminantClass
  rw [cmHermitianDetRealUnit_cmCongruence hJ hA hdet]
  refine QuotientGroup.eq.mpr ⟨hA.unit⁻¹, ?_⟩
  rw [map_inv, _root_.mul_inv_rev, mul_comm (cmHermitianDetRealUnit J hJ hdet)⁻¹, mul_assoc,
    inv_mul_cancel, mul_one]

/-- The identity matrix $I_n$ has trivial Hermitian discriminant class $1$. -/
theorem hermitianDiscriminantClass_one (n : ℕ) :
    hermitianDiscriminantClass (1 : Matrix (Fin n) (Fin n) E) (isCMHermitian_one n)
      (by simp) = 1 := by
  unfold hermitianDiscriminantClass
  refine (QuotientGroup.eq_one_iff _).mpr ⟨1, Units.ext (Subtype.ext ?_)⟩
  simp

/-- **Landherr Signed Hermitian Discriminant Class**: the signed coset
$[(-1)^{n(n-1)/2} \det J] \in (E^+)^\times / N_{E/E^+}(E^\times)$ (Jacobowitz 1962; Kottwitz 1992
§2). -/
def hermitianSignedDiscriminantClass {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (hJ : IsCMHermitian J) (hdet : IsUnit J.det) :
    (maximalRealSubfield E)ˣ ⧸ cmNormSubgroup E :=
  QuotientGroup.mk ((-1 : (maximalRealSubfield E)ˣ) ^ (n * (n - 1) / 2)) *
    hermitianDiscriminantClass J hJ hdet

/-- CM congruence preserves the Landherr signed Hermitian discriminant class. -/
theorem hermitianSignedDiscriminantClass_cmCongruence {n : ℕ}
    {A J : Matrix (Fin n) (Fin n) E} (hJ : IsCMHermitian J) (hA : IsUnit A.det)
    (hdet : IsUnit J.det) :
    hermitianSignedDiscriminantClass (cmCongruence A J) (hJ.cmCongruence A)
        ((isUnit_det_cmCongruence_iff hA).mpr hdet) =
      hermitianSignedDiscriminantClass J hJ hdet := by
  unfold hermitianSignedDiscriminantClass
  rw [hermitianDiscriminantClass_cmCongruence hJ hA hdet]

end CMHermitianDiscriminant

/-! ### 2. Archimedean Positivity of Determinants, Traces, and Principal Minors -/

section ArchimedeanPositivity

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- Complex embedding of a CM-Hermitian matrix is complex Hermitian. -/
theorem isHermitian_map_of_isCMHermitian {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsCMHermitian J) (τ : E →+* ℂ) : (J.map τ).IsHermitian :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, RCLike.star_def,
      ← IsCMField.complexEmbedding_complexConj, isCMHermitian_iff_apply.mp hJ j i]

/-- If $J.\mathrm{map}\,\tau$ is complex Hermitian for one embedding $\tau : E \to+* \mathbb{C}$,
then $J$ is CM-Hermitian over $E$. -/
theorem isCMHermitian_of_isHermitian_map {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (τ : E →+* ℂ) (hH : (J.map τ).IsHermitian) : IsCMHermitian J :=
  isCMHermitian_iff_apply.mpr fun i j ↦ τ.injective <| by
    rw [IsCMField.complexEmbedding_complexConj]
    simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hH j) i

/-- Complex embedding intertwines `cmCongruence` with complex matrix congruence
$A_\tau J_\tau A_\tau^{\mathsf{H}}$. -/
theorem cmCongruence_map {n : ℕ} (A J : Matrix (Fin n) (Fin n) E) (τ : E →+* ℂ) :
    (cmCongruence A J).map τ = (A.map τ) * (J.map τ) * (A.map τ)ᴴ := by
  unfold cmCongruence
  rw [Matrix.map_mul, Matrix.map_mul]
  congr 1; ext i j
  rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, RCLike.star_def, IsCMField.complexEmbedding_complexConj]

/-- **Congruence Preservation of Archimedean Positive-Definiteness**: for $A \in \mathrm{GL}_n(E)$
and $\tau : E \to+* \mathbb{C}$, `((cmCongruence A J).map τ).PosDef ↔ (J.map τ).PosDef`. -/
theorem posDef_map_cmCongruence_iff {n : ℕ} {A J : Matrix (Fin n) (Fin n) E}
    (hA : IsUnit A.det) (τ : E →+* ℂ) :
    ((cmCongruence A J).map τ).PosDef ↔ (J.map τ).PosDef := by
  rw [cmCongruence_map]
  have hAτ : IsUnit (A.map τ) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (A.map τ).det = τ A.det := by
      simpa only [RingHom.mapMatrix_apply] using (RingHom.map_det τ A).symm
    rw [hdet]; exact hA.map τ
  simpa [Matrix.star_eq_conjTranspose] using
    hAτ.posDef_star_right_conjugate_iff (x := J.map τ)

omit [NumberField E] [IsCMField E] in
/-- **Strict Positivity of the Embedded Determinant**: whenever `(J.map τ).PosDef`, the complex
embedding $\tau(\det J)$ is a strictly positive real number. -/
theorem re_det_map_pos_and_im_eq_zero_of_posDef {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    {τ : E →+* ℂ} (hpos : (J.map τ).PosDef) :
    0 < (τ J.det).re ∧ (τ J.det).im = 0 := by
  have hdet_eq : τ J.det = (J.map τ).det := by
    simpa only [RingHom.mapMatrix_apply] using RingHom.map_det τ J
  have hprod : (∏ i : Fin n, (RCLike.ofReal (hpos.isHermitian.eigenvalues i) : ℂ)) =
      ((∏ i : Fin n, hpos.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]; rfl
  rw [hdet_eq, hpos.isHermitian.det_eq_prod_eigenvalues, hprod, Complex.ofReal_re,
    Complex.ofReal_im]
  exact ⟨Finset.prod_pos fun i _ ↦ hpos.eigenvalues_pos i, rfl⟩

omit [NumberField E] [IsCMField E] in
/-- `ComplexOrder` positivity `0 < τ J.det` whenever `(J.map τ).PosDef`. -/
theorem det_map_pos_of_posDef {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    {τ : E →+* ℂ} (hpos : (J.map τ).PosDef) : (0 : ℂ) < τ J.det := by
  obtain ⟨hre, him⟩ := re_det_map_pos_and_im_eq_zero_of_posDef hpos
  rw [Complex.lt_def]
  exact ⟨hre, him.symm⟩

/-- Positive-definiteness at one complex embedding forces $J$ to be CM-Hermitian and invertible. -/
theorem isCMHermitian_and_isUnit_det_of_posDef_map {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    {τ : E →+* ℂ} (hpos : (J.map τ).PosDef) : IsCMHermitian J ∧ IsUnit J.det := by
  refine ⟨isCMHermitian_of_isHermitian_map τ hpos.isHermitian, isUnit_iff_ne_zero.mpr fun h0 ↦ ?_⟩
  have hre := (re_det_map_pos_and_im_eq_zero_of_posDef hpos).1
  rw [h0, map_zero, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

omit [NumberField E] [IsCMField E] in
/-- **Principal Submatrix Positive-Definiteness**: for every injective
$f : \mathrm{Fin}\,k \to \mathrm{Fin}\,n$, `(J.map τ).PosDef` implies
`((J.submatrix f f).map τ).PosDef`. -/
theorem posDef_submatrix_map_of_posDef {n k : ℕ} {J : Matrix (Fin n) (Fin n) E}
    {τ : E →+* ℂ} (hpos : (J.map τ).PosDef) {f : Fin k → Fin n} (hf : Function.Injective f) :
    ((J.submatrix f f).map τ).PosDef := by
  have heq : (J.submatrix f f).map τ = (J.map τ).submatrix f f := Matrix.ext fun _ _ ↦ rfl
  rw [heq]; exact hpos.submatrix hf

/-- **Principal Minor Strict Positivity (Sylvester Criterion)**: for every injective
$f : \mathrm{Fin}\,k \to \mathrm{Fin}\,n$, $\tau(\det(J_{f, f}))$ is strictly positive real and
$J_{f, f}$ is invertible over $E$. -/
theorem det_submatrix_map_pos_of_posDef {n k : ℕ} {J : Matrix (Fin n) (Fin n) E}
    {τ : E →+* ℂ} (hpos : (J.map τ).PosDef) {f : Fin k → Fin n} (hf : Function.Injective f) :
    0 < (τ (J.submatrix f f).det).re ∧ (τ (J.submatrix f f).det).im = 0 ∧
      IsUnit (J.submatrix f f).det := by
  have hsub := posDef_submatrix_map_of_posDef hpos hf
  obtain ⟨hre, him⟩ := re_det_map_pos_and_im_eq_zero_of_posDef hsub
  exact ⟨hre, him, (isCMHermitian_and_isUnit_det_of_posDef_map hsub).2⟩

omit [NumberField E] [IsCMField E] in
/-- Every diagonal entry $\tau(J_{i,i})$ of a positive-definite embedded matrix is strictly
positive real. -/
theorem diag_map_pos_of_posDef {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    {τ : E →+* ℂ} (hpos : (J.map τ).PosDef) (i : Fin n) :
    0 < (τ (J i i)).re ∧ (τ (J i i)).im = 0 := by
  have hd : (0 : ℂ) < (J.map τ) i i := hpos.diag_pos
  rw [Matrix.map_apply, Complex.lt_def] at hd
  exact ⟨hd.1, hd.2.symm⟩

omit [NumberField E] [IsCMField E] in
/-- **Strict Positivity of the Embedded Trace**: for $n \ge 1$ and `(J.map τ).PosDef`,
$\tau(\mathrm{tr}\,J)$ is a strictly positive real number. -/
theorem trace_map_pos_of_posDef {n : ℕ} (hn : 0 < n) {J : Matrix (Fin n) (Fin n) E}
    {τ : E →+* ℂ} (hpos : (J.map τ).PosDef) :
    0 < (τ J.trace).re ∧ (τ J.trace).im = 0 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Matrix.trace, map_sum, Complex.re_sum, Complex.im_sum]
  exact ⟨Finset.sum_pos (fun i _ ↦ (diag_map_pos_of_posDef hpos i).1) Finset.univ_nonempty,
    Finset.sum_eq_zero fun i _ ↦ (diag_map_pos_of_posDef hpos i).2⟩

/-- **Total Positivity of the Hermitian Discriminant in $E^+$**: if `(J.map τ).PosDef` holds for
every complex embedding $\tau : E \to+* \mathbb{C}$, then `cmHermitianDetReal J hJ` embeds as a
strictly positive real number at every archimedean place $v$ of $E^+$. -/
theorem det_real_embedding_pos_of_forall_posDef {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsCMHermitian J) (hpos : ∀ τ : E →+* ℂ, (J.map τ).PosDef)
    (v : InfinitePlace (maximalRealSubfield E)) :
    0 < (v.embedding (cmHermitianDetReal J hJ)).re ∧
      (v.embedding (cmHermitianDetReal J hJ)).im = 0 := by
  let w : InfinitePlace E := (IsCMField.equivInfinitePlace E).symm v
  have hcomap : w.comap (algebraMap (maximalRealSubfield E) E) = v :=
    (IsCMField.equivInfinitePlace E).apply_symm_apply v
  have hv_real : ComplexEmbedding.conjugate v.embedding = v.embedding :=
    InfinitePlace.conjugate_embedding_eq_of_isReal (IsTotallyReal.isReal v)
  have hcomp : w.embedding.comp (algebraMap (maximalRealSubfield E) E) = v.embedding := by
    have hmk : InfinitePlace.mk (w.embedding.comp (algebraMap (maximalRealSubfield E) E)) =
        InfinitePlace.mk v.embedding := by
      rw [InfinitePlace.mk_embedding]
      ext r
      change ‖w.embedding (algebraMap (maximalRealSubfield E) E r)‖ = v r
      rw [← hcomap, InfinitePlace.comap_apply, InfinitePlace.norm_embedding_eq]
    rcases InfinitePlace.mk_eq_iff.mp hmk with heq | hconj
    · exact heq
    · ext r
      have hr : star (w.embedding (algebraMap (maximalRealSubfield E) E r)) = v.embedding r :=
        RingHom.congr_fun hconj r
      have hvr : star (v.embedding r) = v.embedding r := RingHom.congr_fun hv_real r
      have hsr := congrArg star hr
      rwa [star_star, hvr] at hsr
  have hval : v.embedding (cmHermitianDetReal J hJ) = w.embedding J.det := by
    rw [← RingHom.congr_fun hcomp (cmHermitianDetReal J hJ), RingHom.comp_apply]
    exact congrArg w.embedding (coe_cmHermitianDetReal J hJ)
  rw [hval]
  exact re_det_map_pos_and_im_eq_zero_of_posDef (hpos w.embedding)

end ArchimedeanPositivity

/-! ### 3. Finite Bad-Place Set $S_J$ and Unramified Hyperspecial Self-Duality -/

section BadPlacesAndHyperspecial

/-- Promote an invertible square matrix $M \in M_n(K)$ over a field $K$ to $\mathrm{GL}_n(K)$. -/
def matrixGLOfDetIsUnit {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : IsUnit M.det) : GL (Fin n) K :=
  let _ : Invertible M.det := invertibleOfNonzero hM.ne_zero
  Matrix.unitOfDetInvertible M

@[simp]
theorem val_matrixGLOfDetIsUnit {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : IsUnit M.det) :
    (matrixGLOfDetIsUnit M hM).val = M := by
  unfold matrixGLOfDetIsUnit; rfl

/-- Inverse-transpose group automorphism $g \mapsto (g^{-1})^{\mathsf{T}}$ on $\mathrm{GL}_n(R)$. -/
def invTransposeEquiv {n : ℕ} {R : Type*} [CommRing R] : GL (Fin n) R ≃* GL (Fin n) R where
  toFun g :=
    { val := (g⁻¹ : GL (Fin n) R).valᵀ
      inv := g.valᵀ
      val_inv := by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel]; simp
      inv_val := by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel]; simp }
  invFun g :=
    { val := (g⁻¹ : GL (Fin n) R).valᵀ
      inv := g.valᵀ
      val_inv := by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel]; simp
      inv_val := by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel]; simp }
  left_inv g := Units.ext (Matrix.transpose_transpose g.val)
  right_inv g := Units.ext (Matrix.transpose_transpose g.val)
  map_mul' a b := Units.ext <| by
    change ((a * b)⁻¹ : GL (Fin n) R).valᵀ = (a⁻¹ : GL (Fin n) R).valᵀ * (b⁻¹ : GL (Fin n) R).valᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

@[simp]
theorem val_invTransposeEquiv {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    (invTransposeEquiv g).val = (g⁻¹ : GL (Fin n) R).valᵀ := by
  unfold invTransposeEquiv; rfl

@[simp]
theorem invTransposeEquiv_involutive {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    invTransposeEquiv (invTransposeEquiv g) = g :=
  invTransposeEquiv.left_inv g

/-- **Unitary Congruence Automorphism**: for any $J \in \mathrm{GL}_n(R)$, the group automorphism
$\theta_J(g) = J^{-1} (g^{-1})^{\mathsf{T}} J$ of $\mathrm{GL}_n(R)$, with inverse
$\theta_{J^{\mathsf{T}}}(g) = (J^{\mathsf{T}})^{-1} (g^{-1})^{\mathsf{T}} J^{\mathsf{T}}$. -/
def unitaryCongruenceAut {n : ℕ} {R : Type*} [CommRing R] (J : GL (Fin n) R) :
    GL (Fin n) R ≃* GL (Fin n) R :=
  let Jt : GL (Fin n) R := invTransposeEquiv J⁻¹
  { toFun := fun g ↦ J⁻¹ * invTransposeEquiv g * J
    invFun := fun g ↦ Jt⁻¹ * invTransposeEquiv g * Jt
    left_inv := fun g ↦ by
      dsimp only
      have hJt : invTransposeEquiv J = Jt⁻¹ := by
        dsimp only [Jt]; rw [map_inv, inv_inv]
      have hJt_inv : invTransposeEquiv J⁻¹ = Jt := rfl
      rw [map_mul, map_mul, hJt_inv, hJt, invTransposeEquiv_involutive]
      group
    right_inv := fun g ↦ by
      dsimp only
      have hJt : invTransposeEquiv Jt = J⁻¹ := by
        dsimp only [Jt]; exact invTransposeEquiv_involutive J⁻¹
      have hJt_inv : invTransposeEquiv Jt⁻¹ = J := by
        rw [map_inv, hJt, inv_inv]
      rw [map_mul, map_mul, hJt_inv, hJt, invTransposeEquiv_involutive]
      group
    map_mul' := fun a b ↦ by
      rw [map_mul]; group }

@[simp]
theorem unitaryCongruenceAut_apply {n : ℕ} {R : Type*} [CommRing R] (J g : GL (Fin n) R) :
    unitaryCongruenceAut J g = J⁻¹ * invTransposeEquiv g * J := by
  unfold unitaryCongruenceAut; rfl

section GeneralNumberField

variable {E : Type*} [Field E] [NumberField E]

/-- Local $w$-adic image $\iota_w(J) \in \mathrm{GL}_n(E_w)$ of a global invertible matrix
$J \in \mathrm{GL}_n(E)$. -/
def localMatrixGL {n : ℕ} (J : GL (Fin n) E) (w : HeightOneSpectrum (𝓞 E)) :
    GL (Fin n) (w.adicCompletion E) :=
  Matrix.GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) J

@[simp]
theorem val_localMatrixGL {n : ℕ} (J : GL (Fin n) E) (w : HeightOneSpectrum (𝓞 E)) :
    (localMatrixGL J w).val = J.val.map (algebraMap E (w.adicCompletion E)) := by
  unfold localMatrixGL; rfl

@[simp]
theorem inv_localMatrixGL {n : ℕ} (J : GL (Fin n) E) (w : HeightOneSpectrum (𝓞 E)) :
    (localMatrixGL J w)⁻¹ = localMatrixGL J⁻¹ w :=
  (map_inv (Matrix.GeneralLinearGroup.map (algebraMap E (w.adicCompletion E))) J).symm

/-- **Entrywise Valuation Characterization of `AutomorphicForm.localHyperspecialSubgroup`**:
$g \in K_w = \mathrm{GL}_n(\mathcal{O}_{E_w})$ iff all entries of $g$ and $g^{-1}$ have
$w$-adic valuation $\le 1$. -/
theorem mem_localHyperspecialSubgroup_iff_valued {n : ℕ} {w : HeightOneSpectrum (𝓞 E)}
    (g : GL (Fin n) (w.adicCompletion E)) :
    g ∈ localHyperspecialSubgroup E n w ↔
      (∀ i j : Fin n, Valued.v (g.val i j) ≤ 1) ∧
      (∀ i j : Fin n, Valued.v ((g⁻¹ : GL (Fin n) (w.adicCompletion E)).val i j) ≤ 1) := by
  rw [localHyperspecialSubgroup_def]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨fun i j ↦ (k.val i j).2, fun i j ↦ ?_⟩
    rw [← map_inv (Matrix.GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype)]
    exact ((k⁻¹ : GL (Fin n) (w.adicCompletionIntegers E)).val i j).2
  · rintro ⟨hg, hgi⟩
    let M : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E) :=
      Matrix.of fun i j ↦ ⟨g.val i j, hg i j⟩
    let N : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E) :=
      Matrix.of fun i j ↦ ⟨(g⁻¹ : GL (Fin n) (w.adicCompletion E)).val i j, hgi i j⟩
    let k : GL (Fin n) (w.adicCompletionIntegers E) :=
      { val := M
        inv := N
        val_inv := Matrix.ext fun i j ↦ Subtype.ext <| by
          have h1 := congrFun (congrFun (Units.mul_inv g) i) j
          by_cases hij : i = j
          · subst hij; simpa [M, N, Matrix.mul_apply] using h1
          · simpa [M, N, Matrix.mul_apply, hij] using h1
        inv_val := Matrix.ext fun i j ↦ Subtype.ext <| by
          have h1 := congrFun (congrFun (Units.inv_mul g) i) j
          by_cases hij : i = j
          · subst hij; simpa [M, N, Matrix.mul_apply] using h1
          · simpa [M, N, Matrix.mul_apply, hij] using h1 }
    exact ⟨k, Units.ext (Matrix.ext fun _ _ ↦ rfl)⟩

/-- Every matrix in `localHyperspecialSubgroup E n w` has determinant of $w$-adic valuation $1$. -/
theorem valued_det_eq_one_of_mem_localHyperspecialSubgroup {n : ℕ}
    {w : HeightOneSpectrum (𝓞 E)} {g : GL (Fin n) (w.adicCompletion E)}
    (hg : g ∈ localHyperspecialSubgroup E n w) : Valued.v g.val.det = 1 := by
  rw [localHyperspecialSubgroup_def] at hg
  rcases hg with ⟨k, rfl⟩
  let d : (w.adicCompletionIntegers E)ˣ := Matrix.GeneralLinearGroup.det k
  have hdet_eq : (Matrix.GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype k).val.det =
      (d.val : w.adicCompletion E) := by
    change (k.val.map (w.adicCompletionIntegers E).subtype).det =
      (w.adicCompletionIntegers E).subtype k.val.det
    simpa only [RingHom.mapMatrix_apply] using
      (RingHom.map_det (w.adicCompletionIntegers E).subtype k.val).symm
  rw [hdet_eq]
  exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp d.isUnit

/-- **Integral-Entries-and-Unit-Determinant Characterization of `localHyperspecialSubgroup`**:
$g \in \mathrm{GL}_n(\mathcal{O}_{E_w})$ iff every entry of $g$ satisfies $|g_{i,j}|_w \le 1$ and
$|\det g|_w = 1$. -/
theorem mem_localHyperspecialSubgroup_iff_entries_and_det {n : ℕ}
    {w : HeightOneSpectrum (𝓞 E)} (g : GL (Fin n) (w.adicCompletion E)) :
    g ∈ localHyperspecialSubgroup E n w ↔
      (∀ i j : Fin n, Valued.v (g.val i j) ≤ 1) ∧ Valued.v g.val.det = 1 := by
  constructor
  · intro hg
    exact ⟨((mem_localHyperspecialSubgroup_iff_valued g).mp hg).1,
      valued_det_eq_one_of_mem_localHyperspecialSubgroup hg⟩
  · rintro ⟨hent, hdet⟩
    let M : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E) :=
      Matrix.of fun i j ↦ ⟨g.val i j, hent i j⟩
    have hMg : M.map (w.adicCompletionIntegers E).subtype = g.val := Matrix.ext fun _ _ ↦ rfl
    have hdetM : (M.det : w.adicCompletion E) = g.val.det := by
      rw [← hMg]
      exact RingHom.map_det (w.adicCompletionIntegers E).subtype M
    have hunit : IsUnit M.det :=
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr (hdetM.symm ▸ hdet)
    let _ : Invertible M.det := hunit.invertible
    rw [localHyperspecialSubgroup_def]
    exact ⟨Matrix.unitOfDetInvertible M, Units.ext (Matrix.ext fun _ _ ↦ rfl)⟩

/-- `localHyperspecialSubgroup E n w` is stable under `invTransposeEquiv`. -/
theorem invTransposeEquiv_mem_localHyperspecialSubgroup_iff {n : ℕ}
    {w : HeightOneSpectrum (𝓞 E)} (g : GL (Fin n) (w.adicCompletion E)) :
    invTransposeEquiv g ∈ localHyperspecialSubgroup E n w ↔
      g ∈ localHyperspecialSubgroup E n w := by
  rw [mem_localHyperspecialSubgroup_iff_valued, mem_localHyperspecialSubgroup_iff_valued]
  have hinv_val : ((invTransposeEquiv g)⁻¹ : GL (Fin n) (w.adicCompletion E)).val = g.valᵀ := by
    change (invTransposeEquiv.symm (invTransposeEquiv g)).valᵀ = _
    rw [invTransposeEquiv.symm_apply_apply]
  rw [val_invTransposeEquiv, hinv_val]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h2 j i, fun i j ↦ h1 j i⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h2 j i, fun i j ↦ h1 j i⟩⟩

/-- **Local Hyperspecial Self-Duality**: whenever $J_w \in \mathrm{GL}_n(\mathcal{O}_{E_w})$, the
unitary congruence automorphism $g \mapsto J_w^{-1} (g^{-1})^{\mathsf{T}} J_w$ preserves
$\mathrm{GL}_n(\mathcal{O}_{E_w})$. -/
theorem unitaryCongruenceAut_mem_localHyperspecialSubgroup_iff {n : ℕ}
    {w : HeightOneSpectrum (𝓞 E)} {J : GL (Fin n) (w.adicCompletion E)}
    (hJ : J ∈ localHyperspecialSubgroup E n w) (g : GL (Fin n) (w.adicCompletion E)) :
    unitaryCongruenceAut J g ∈ localHyperspecialSubgroup E n w ↔
      g ∈ localHyperspecialSubgroup E n w := by
  rw [unitaryCongruenceAut_apply]
  constructor
  · intro hmem
    have h1 : invTransposeEquiv g ∈ localHyperspecialSubgroup E n w := by
      have hprod := Subgroup.mul_mem _ (Subgroup.mul_mem _ hJ hmem) (Subgroup.inv_mem _ hJ)
      have heq : J * (J⁻¹ * invTransposeEquiv g * J) * J⁻¹ = invTransposeEquiv g := by group
      rwa [heq] at hprod
    exact (invTransposeEquiv_mem_localHyperspecialSubgroup_iff g).mp h1
  · intro hg
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ hJ)
        ((invTransposeEquiv_mem_localHyperspecialSubgroup_iff g).mpr hg)) hJ

/-- **Valuation Finiteness of Bad Places**: for every $J \in \mathrm{GL}_n(E)$, only finitely many
height-one primes $w$ of $\mathcal{O}_E$ fail to satisfy
$\iota_w(J) \in \mathrm{GL}_n(\mathcal{O}_{E_w})$. -/
theorem finite_notMem_localHyperspecialSubgroup {n : ℕ} (J : GL (Fin n) E) :
    {w : HeightOneSpectrum (𝓞 E) |
      localMatrixGL J w ∉ localHyperspecialSubgroup E n w}.Finite := by
  let S_pos : Set (HeightOneSpectrum (𝓞 E)) :=
    ⋃ p : Fin n × Fin n, HeightOneSpectrum.Support (𝓞 E) (J.val p.1 p.2)
  let S_inv : Set (HeightOneSpectrum (𝓞 E)) :=
    ⋃ p : Fin n × Fin n, HeightOneSpectrum.Support (𝓞 E) ((J⁻¹ : GL (Fin n) E).val p.1 p.2)
  have hfin : (S_pos ∪ S_inv).Finite :=
    (Set.finite_iUnion fun (p : Fin n × Fin n) ↦
        HeightOneSpectrum.Support.finite (𝓞 E) (J.val p.1 p.2)).union
      (Set.finite_iUnion fun (p : Fin n × Fin n) ↦
        HeightOneSpectrum.Support.finite (𝓞 E) ((J⁻¹ : GL (Fin n) E).val p.1 p.2))
  refine hfin.subset fun w hw ↦ ?_
  have hval : ∀ x : E, Valued.v (algebraMap E (w.adicCompletion E) x) = w.valuation E x :=
    fun x ↦ w.valuedAdicCompletion_eq_valuation' x
  rw [Set.mem_ofPred_eq, mem_localHyperspecialSubgroup_iff_valued] at hw
  push Not at hw
  by_cases h1 : ∀ i j : Fin n, Valued.v ((localMatrixGL J w).val i j) ≤ 1
  · obtain ⟨i, j, hij⟩ := hw h1
    refine Or.inr (Set.mem_iUnion.mpr ⟨(i, j), ?_⟩)
    rw [inv_localMatrixGL, val_localMatrixGL, Matrix.map_apply, hval] at hij
    exact hij
  · push Not at h1
    obtain ⟨i, j, hij⟩ := h1
    refine Or.inl (Set.mem_iUnion.mpr ⟨(i, j), ?_⟩)
    rw [val_localMatrixGL, Matrix.map_apply, hval] at hij
    exact hij

/-- **Canonical Exact Finite Bad-Place Set $S_J$**: the finite set of height-one primes $w$ of
$\mathcal{O}_E$ at which $\iota_w(J) \notin \mathrm{GL}_n(\mathcal{O}_{E_w})$. -/
def hermitianBadPlaces {n : ℕ} (J : GL (Fin n) E) : Finset (HeightOneSpectrum (𝓞 E)) :=
  (finite_notMem_localHyperspecialSubgroup J).toFinset

/-- Exact characterization of good places $w \notin S_J$: $\iota_w(J) \in K_w$. -/
theorem notMem_hermitianBadPlaces_iff {n : ℕ} (J : GL (Fin n) E)
    (w : HeightOneSpectrum (𝓞 E)) :
    w ∉ hermitianBadPlaces J ↔ localMatrixGL J w ∈ localHyperspecialSubgroup E n w := by
  rw [hermitianBadPlaces, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not]

/-- Outside `hermitianBadPlaces J`, $\iota_w(J)$ lies in
`AutomorphicForm.localHyperspecialSubgroup E n w`. -/
theorem localMatrixGL_mem_localHyperspecialSubgroup_of_notMem {n : ℕ} (J : GL (Fin n) E)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ hermitianBadPlaces J) :
    localMatrixGL J w ∈ localHyperspecialSubgroup E n w :=
  (notMem_hermitianBadPlaces_iff J w).mp hw

/-- Valuation characterization of `hermitianBadPlaces J`. -/
theorem mem_hermitianBadPlaces_iff_valuation {n : ℕ} (J : GL (Fin n) E)
    (w : HeightOneSpectrum (𝓞 E)) :
    w ∈ hermitianBadPlaces J ↔
      (∃ i j : Fin n, 1 < w.valuation E (J.val i j)) ∨
      (∃ i j : Fin n, 1 < w.valuation E ((J⁻¹ : GL (Fin n) E).val i j)) := by
  have hval : ∀ x : E, Valued.v (algebraMap E (w.adicCompletion E) x) = w.valuation E x :=
    fun x ↦ w.valuedAdicCompletion_eq_valuation' x
  rw [← not_iff_not, notMem_hermitianBadPlaces_iff, mem_localHyperspecialSubgroup_iff_valued]
  simp only [inv_localMatrixGL, val_localMatrixGL, Matrix.map_apply, hval, not_or, not_exists,
    not_lt]

/-- Integral-entries-and-unit-determinant characterization of good places $w \notin S_J$. -/
theorem notMem_hermitianBadPlaces_iff_valuation_det {n : ℕ} (J : GL (Fin n) E)
    (w : HeightOneSpectrum (𝓞 E)) :
    w ∉ hermitianBadPlaces J ↔
      (∀ i j : Fin n, w.valuation E (J.val i j) ≤ 1) ∧ w.valuation E J.val.det = 1 := by
  rw [notMem_hermitianBadPlaces_iff, mem_localHyperspecialSubgroup_iff_entries_and_det]
  have hval : ∀ x : E, Valued.v (algebraMap E (w.adicCompletion E) x) = w.valuation E x :=
    fun x ↦ w.valuedAdicCompletion_eq_valuation' x
  have hdet : (localMatrixGL J w).val.det = algebraMap E (w.adicCompletion E) J.val.det := by
    rw [val_localMatrixGL]
    simpa only [RingHom.mapMatrix_apply] using
      (RingHom.map_det (algebraMap E (w.adicCompletion E)) J.val).symm
  rw [hdet, hval]
  simp only [val_localMatrixGL, Matrix.map_apply, hval]

/-- For every $w \notin S_J$, $\det J$ is a $w$-adic unit. -/
theorem valuation_det_eq_one_of_notMem_hermitianBadPlaces {n : ℕ} (J : GL (Fin n) E)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ hermitianBadPlaces J) :
    w.valuation E J.val.det = 1 :=
  ((notMem_hermitianBadPlaces_iff_valuation_det J w).mp hw).2

/-- The identity matrix $I_n$ has empty bad-place set $S_{I_n} = \emptyset$. -/
@[simp]
theorem hermitianBadPlaces_one (n : ℕ) : hermitianBadPlaces (1 : GL (Fin n) E) = ∅ := by
  ext w
  simp only [Finset.notMem_empty, iff_false, notMem_hermitianBadPlaces_iff, localMatrixGL, map_one]
  exact Subgroup.one_mem _

/-- Inversion preserves `hermitianBadPlaces`. -/
@[simp]
theorem hermitianBadPlaces_inv {n : ℕ} (J : GL (Fin n) E) :
    hermitianBadPlaces J⁻¹ = hermitianBadPlaces J := by
  ext w
  rw [← not_iff_not, notMem_hermitianBadPlaces_iff, notMem_hermitianBadPlaces_iff,
    ← inv_localMatrixGL, Subgroup.inv_mem_iff]

/-- **Exact Diagonal Bad-Place Characterization**: for $\mathrm{diag}(d_0, \dots, d_{n-1}) \in
\mathrm{GL}_n(E)$, $w \in S_J$ iff $v_w(d_i) \neq 1$ for some $i$. -/
theorem mem_hermitianBadPlaces_diagonal_iff {n : ℕ} (d : Fin n → Eˣ)
    (w : HeightOneSpectrum (𝓞 E)) :
    w ∈ hermitianBadPlaces (diagonalGL d) ↔ ∃ i : Fin n, w.valuation E (d i : E) ≠ 1 := by
  rw [mem_hermitianBadPlaces_iff_valuation]
  have hinv_val : ∀ i : Fin n,
      1 < w.valuation E (((d i)⁻¹ : Eˣ) : E) ↔ w.valuation E (d i : E) < 1 := fun i ↦ by
    have hprod : w.valuation E (d i : E) * w.valuation E (((d i)⁻¹ : Eˣ) : E) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hpos' : 0 < w.valuation E (((d i)⁻¹ : Eˣ) : E) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (d i)⁻¹.ne_zero)
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra hge; push Not at hge
      have h1 : 1 < w.valuation E (d i : E) * w.valuation E (((d i)⁻¹ : Eˣ) : E) :=
        lt_of_lt_of_le hlt (le_mul_of_one_le_left hpos'.le hge)
      rw [hprod] at h1; exact lt_irrefl 1 h1
    · by_contra hle; push Not at hle
      have h1 : w.valuation E (d i : E) * w.valuation E (((d i)⁻¹ : Eˣ) : E) < 1 :=
        (mul_lt_mul_of_pos_right hlt hpos').trans_le (by simpa using hle)
      rw [hprod] at h1; exact lt_irrefl 1 h1
  constructor
  · rintro (⟨i, j, hij⟩ | ⟨i, j, hij⟩)
    · by_cases heq : i = j
      · subst heq; simp only [coe_diagonalGL, Matrix.diagonal_apply_eq] at hij
        exact ⟨i, hij.ne'⟩
      · simp [coe_diagonalGL, Matrix.diagonal_apply_ne _ heq] at hij
    · rw [inv_diagonalGL, coe_diagonalGL] at hij
      by_cases heq : i = j
      · subst heq; simp only [Matrix.diagonal_apply_eq] at hij
        exact ⟨i, ((hinv_val i).mp hij).ne⟩
      · simp [Matrix.diagonal_apply_ne _ heq] at hij
  · rintro ⟨i, hi⟩
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · refine Or.inr ⟨i, i, ?_⟩
      rw [inv_diagonalGL, coe_diagonalGL, Matrix.diagonal_apply_eq]
      exact (hinv_val i).mpr hlt
    · exact Or.inl ⟨i, i, by simpa [coe_diagonalGL] using hgt⟩

/-- **Global-to-Local Hyperspecial Self-Duality**: for every $w \notin S_J$,
$g \mapsto J_w^{-1} (g^{-1})^{\mathsf{T}} J_w$ preserves
`AutomorphicForm.localHyperspecialSubgroup E n w`. -/
theorem unitaryCongruenceAut_localMatrixGL_mem_iff {n : ℕ} (J : GL (Fin n) E)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ hermitianBadPlaces J)
    (g : GL (Fin n) (w.adicCompletion E)) :
    unitaryCongruenceAut (localMatrixGL J w) g ∈ localHyperspecialSubgroup E n w ↔
      g ∈ localHyperspecialSubgroup E n w :=
  unitaryCongruenceAut_mem_localHyperspecialSubgroup_iff
    (localMatrixGL_mem_localHyperspecialSubgroup_of_notMem J hw) g

end GeneralNumberField

section CMSymmetryOfBadPlaces

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- Integral valuation transport under CM prime conjugation: $v_{\bar{w}}(r) = v_w(\bar{r})$. -/
theorem intValuation_conjPrime (w : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) :
    (conjPrime E w).intValuation r =
      w.intValuation (IsCMField.ringOfIntegersComplexConj E r) := by
  let c := IsCMField.ringOfIntegersComplexConj E
  have hc_pow : ∀ k : ℕ, r ∈ (conjPrime E w).asIdeal ^ k ↔ c r ∈ w.asIdeal ^ k := fun k ↦ by
    have hmap : Ideal.map c.toRingHom ((conjPrime E w).asIdeal ^ k) = w.asIdeal ^ k := by
      rw [Ideal.map_pow]; congr 1; ext y
      rw [Ideal.mem_map_iff_of_surjective c.toRingHom c.surjective]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (mem_asIdeal_conjPrime_iff E w x).mp hx,
        fun hy ↦ ⟨c.symm y, (mem_asIdeal_conjPrime_iff E w (c.symm y)).mpr (by simpa [c] using hy),
          c.apply_symm_apply y⟩⟩
    rw [← hmap]
    refine ⟨fun hr ↦ Ideal.mem_map_of_mem c.toRingHom hr, fun hcr ↦ ?_⟩
    rw [Ideal.mem_map_iff_of_surjective c.toRingHom c.surjective] at hcr
    rcases hcr with ⟨x, hx, hxeq⟩
    exact (c.injective hxeq) ▸ hx
  by_cases hr : r = 0
  · subst hr; simp
  · have hcr : c r ≠ 0 := (map_ne_zero_iff c c.injective).mpr hr
    have hle_iff : ∀ k : ℕ,
        (conjPrime E w).intValuation r ≤ WithZero.exp (-(k : ℤ)) ↔
          w.intValuation (c r) ≤ WithZero.exp (-(k : ℤ)) := fun k ↦ by
      rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
        HeightOneSpectrum.intValuation_le_pow_iff_mem, hc_pow k]
    rw [HeightOneSpectrum.intValuation_if_neg _ hr, HeightOneSpectrum.intValuation_if_neg _ hcr]
    set a := (Associates.mk (conjPrime E w).asIdeal).count
      (Associates.mk (Ideal.span {r} : Ideal (𝓞 E))).factors
    set b := (Associates.mk w.asIdeal).count
      (Associates.mk (Ideal.span {c r} : Ideal (𝓞 E))).factors
    have hab : a = b := le_antisymm
      (by
        have h := (hle_iff a).mp (by rw [HeightOneSpectrum.intValuation_if_neg _ hr])
        rw [HeightOneSpectrum.intValuation_if_neg _ hcr, WithZero.exp_le_exp] at h; omega)
      (by
        have h := (hle_iff b).mpr (by rw [HeightOneSpectrum.intValuation_if_neg _ hcr])
        rw [HeightOneSpectrum.intValuation_if_neg _ hr, WithZero.exp_le_exp] at h; omega)
    rw [hab]

/-- **Field Valuation Transport under CM Prime Conjugation**: $v_{\bar{w}}(x) = v_w(\bar{x})$. -/
theorem valuation_conjPrime (w : HeightOneSpectrum (𝓞 E)) (x : E) :
    (conjPrime E w).valuation E x = w.valuation E (IsCMField.complexConj E x) := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E)) x
  have hcb0 : IsCMField.ringOfIntegersComplexConj E b ≠ 0 :=
    (map_ne_zero_iff (IsCMField.ringOfIntegersComplexConj E)
      (IsCMField.ringOfIntegersComplexConj E).injective).mpr (nonZeroDivisors.ne_zero hb)
  have h1 : (conjPrime E w).valuation E x *
      (conjPrime E w).valuation E (algebraMap (𝓞 E) E b) =
      (conjPrime E w).valuation E (algebraMap (𝓞 E) E a) := by rw [← map_mul, hx]
  have hx_c : IsCMField.complexConj E x *
      algebraMap (𝓞 E) E (IsCMField.ringOfIntegersComplexConj E b) =
      algebraMap (𝓞 E) E (IsCMField.ringOfIntegersComplexConj E a) := by
    simpa only [map_mul, IsCMField.coe_ringOfIntegersComplexConj] using
      congrArg (IsCMField.complexConj E) hx
  have h2 : w.valuation E (IsCMField.complexConj E x) *
      w.valuation E (algebraMap (𝓞 E) E (IsCMField.ringOfIntegersComplexConj E b)) =
      w.valuation E (algebraMap (𝓞 E) E (IsCMField.ringOfIntegersComplexConj E a)) := by
    rw [← map_mul, hx_c]
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    intValuation_conjPrime, intValuation_conjPrime] at h1
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap] at h2
  exact mul_right_cancel₀ (w.intValuation_ne_zero _ hcb0) (h1.trans h2.symm)

/-- **Automatic CM-Conjugation Symmetry of `hermitianBadPlaces`**: for invertible CM-Hermitian
$J \in \mathrm{GL}_n(E)$, $\bar{w} \in S_J \iff w \in S_J$. -/
theorem conjPrime_mem_hermitianBadPlaces_iff_of_isCMHermitian {n : ℕ} {J : GL (Fin n) E}
    (hJ : IsCMHermitian J.val) (w : HeightOneSpectrum (𝓞 E)) :
    conjPrime E w ∈ hermitianBadPlaces J ↔ w ∈ hermitianBadPlaces J := by
  have hJinv : IsCMHermitian (J⁻¹ : GL (Fin n) E).val := by
    have hdet : IsUnit J.val.det := (Matrix.GeneralLinearGroup.det J).isUnit
    have hinv_eq : (J⁻¹ : GL (Fin n) E).val = J.val⁻¹ := by
      calc (J⁻¹ : GL (Fin n) E).val
          = (J.val⁻¹ * J.val) * (J⁻¹ : GL (Fin n) E).val := by
              rw [Matrix.nonsing_inv_mul J.val hdet, Matrix.one_mul]
        _ = J.val⁻¹ * (J.val * (J⁻¹ : GL (Fin n) E).val) := Matrix.mul_assoc _ _ _
        _ = J.val⁻¹ := by rw [Units.mul_inv J, Matrix.mul_one]
    rw [hinv_eq]; exact hJ.nonsing_inv hdet
  rw [mem_hermitianBadPlaces_iff_valuation, mem_hermitianBadPlaces_iff_valuation]
  have h1 : ∀ i j : Fin n,
      (conjPrime E w).valuation E (J.val i j) = w.valuation E (J.val j i) := fun i j ↦ by
    rw [valuation_conjPrime, isCMHermitian_iff_apply.mp hJ i j]
  have h2 : ∀ i j : Fin n,
      (conjPrime E w).valuation E ((J⁻¹ : GL (Fin n) E).val i j) =
        w.valuation E ((J⁻¹ : GL (Fin n) E).val j i) := fun i j ↦ by
    rw [valuation_conjPrime, isCMHermitian_iff_apply.mp hJinv i j]
  simp only [h1, h2]
  exact ⟨fun h ↦ h.elim (fun ⟨i, j, hij⟩ ↦ Or.inl ⟨j, i, hij⟩)
      (fun ⟨i, j, hij⟩ ↦ Or.inr ⟨j, i, hij⟩),
    fun h ↦ h.elim (fun ⟨i, j, hij⟩ ↦ Or.inl ⟨j, i, hij⟩)
      (fun ⟨i, j, hij⟩ ↦ Or.inr ⟨j, i, hij⟩)⟩

/-- Good places outside $S_J$ are closed under `conjPrime E` whenever $J$ is CM-Hermitian. -/
theorem conjPrime_notMem_hermitianBadPlaces_of_isCMHermitian {n : ℕ} {J : GL (Fin n) E}
    (hJ : IsCMHermitian J.val) {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ hermitianBadPlaces J) :
    conjPrime E w ∉ hermitianBadPlaces J := by
  rwa [conjPrime_mem_hermitianBadPlaces_iff_of_isCMHermitian hJ]

omit [IsCMField E] in
/-- Embedding of `hermitianBadPlaces J` into `liftBadPlaces E` of its image in $E^+$. -/
theorem hermitianBadPlaces_subset_liftBadPlaces_image
    [DecidableEq (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))]
    {n : ℕ} (J : GL (Fin n) E) :
    hermitianBadPlaces J ⊆
      liftBadPlaces E
        ((hermitianBadPlaces J).image (HeightOneSpectrum.under (𝓞 (maximalRealSubfield E)))) := by
  intro w hw
  rw [mem_liftBadPlaces_iff]
  exact Finset.mem_image_of_mem _ hw

end CMSymmetryOfBadPlaces

end BadPlacesAndHyperspecial

/-! ### 4. Concrete Realizations and Sharpness Counterexamples -/

section RealizationsAndSharpness

section PositiveDefiniteDiagonal

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

omit [NumberField E] [IsCMField E] in
/-- Over any CM number field $E$, $I_n$ is totally positive-definite. -/
theorem posDef_map_one_cm (n : ℕ) (τ : E →+* ℂ) :
    ((1 : Matrix (Fin n) (Fin n) E).map τ).PosDef := by
  rw [map_one_matrix τ]; exact Matrix.PosDef.one

/-- Any diagonal matrix with strictly positive natural-number entries over a CM number field $E$ is
CM-Hermitian, invertible, and positive-definite under every complex embedding $\tau$, with bad
places precisely the height-one primes dividing some diagonal entry. -/
theorem diagonal_posNat_hermitian_posDef_and_badPlaces {n : ℕ} (d : Fin n → ℕ)
    (hd : ∀ i : Fin n, 0 < d i) :
    let J : Matrix (Fin n) (Fin n) E := Matrix.diagonal (fun i ↦ (d i : E))
    have hdet : IsUnit J.det := by
      dsimp only [J]; rw [Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Nat.cast_ne_zero.mpr (hd i).ne')
    IsCMHermitian J ∧
    (∀ τ : E →+* ℂ, (J.map τ).PosDef) ∧
    (∀ τ : E →+* ℂ, (τ J.det).re = ∏ i : Fin n, (d i : ℝ) ∧ 0 < (τ J.det).re) ∧
    ∀ w : HeightOneSpectrum (𝓞 E),
      w ∈ hermitianBadPlaces (matrixGLOfDetIsUnit J hdet) ↔
        ∃ i : Fin n, (d i : 𝓞 E) ∈ w.asIdeal := by
  intro J hdet
  have hH : IsCMHermitian J := isCMHermitian_diagonal_iff.mpr fun i ↦ map_natCast _ (d i)
  have hpos : ∀ τ : E →+* ℂ, (J.map τ).PosDef := fun τ ↦ by
    have hmap : J.map τ = Matrix.diagonal (fun i ↦ ((d i : ℝ) : ℂ)) :=
      Matrix.ext fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simp [J]
        · simp [J, hij]
    rw [hmap]
    exact Matrix.PosDef.diagonal fun i ↦ by
      rw [Complex.lt_def, Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im]
      exact ⟨Nat.cast_pos.mpr (hd i), rfl⟩
  have hdet_re : ∀ τ : E →+* ℂ,
      (τ J.det).re = ∏ i : Fin n, (d i : ℝ) ∧ 0 < (τ J.det).re := fun τ ↦ by
    have hval : τ J.det = ((∏ i : Fin n, (d i : ℝ) : ℝ) : ℂ) := by
      dsimp only [J]
      rw [Matrix.det_diagonal, map_prod, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp
    rw [hval, Complex.ofReal_re]
    exact ⟨rfl, Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hd i)⟩
  refine ⟨hH, hpos, hdet_re, fun w ↦ ?_⟩
  let u : Fin n → Eˣ := fun i ↦ Units.mk0 (d i : E) (Nat.cast_ne_zero.mpr (hd i).ne')
  have hgl : matrixGLOfDetIsUnit J hdet = diagonalGL u :=
    Units.ext (Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [J, u]
      · simp [J, u, hij])
  rw [hgl, mem_hermitianBadPlaces_diagonal_iff]
  refine exists_congr fun i ↦ ?_
  have hcast : (u i : E) = algebraMap (𝓞 E) E (d i : 𝓞 E) := by simp [u]
  rw [hcast, HeightOneSpectrum.valuation_of_algebraMap, ne_eq,
    HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]
  simp [Ideal.primeCompl]

/-- **Concrete Gaussian CM Realization**: over $\mathbb{Q}(i)$ (`CyclotomicField 4 ℚ`),
$J = \mathrm{diag}(1, 2)$ is CM-Hermitian, invertible, totally positive-definite with determinant
$2$, and unramified at every odd prime $w$. -/
theorem gaussianRat_diag_one_two_realization :
    let _ : IsCMField (CyclotomicField 4 ℚ) :=
      have _ : NeZero (4 : ℚ) := ⟨by norm_num⟩
      let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
        CyclotomicField.isCyclotomicExtension 4 ℚ
      IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) (S := {4})
        ⟨4, Set.mem_singleton 4, by omega⟩
    let J : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ) := Matrix.diagonal ![1, 2]
    have hdet : IsUnit J.det := by
      dsimp only [J]; rw [Matrix.det_diagonal, Fin.prod_univ_two]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    IsCMHermitian J ∧
    (∀ τ : CyclotomicField 4 ℚ →+* ℂ, (J.map τ).PosDef) ∧
    (∀ τ : CyclotomicField 4 ℚ →+* ℂ, τ J.det = 2) ∧
    ∀ w : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)),
      w ∈ hermitianBadPlaces (matrixGLOfDetIsUnit J hdet) ↔
        (2 : 𝓞 (CyclotomicField 4 ℚ)) ∈ w.asIdeal := by
  have _ : NeZero (4 : ℚ) := ⟨by norm_num⟩
  let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let _ : IsCMField (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) (S := {4})
      ⟨4, Set.mem_singleton 4, by omega⟩
  let d : Fin 2 → ℕ := ![1, 2]
  have hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by
    fin_cases i <;> [exact zero_lt_one; exact zero_lt_two]
  have hJeq : (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ)) =
      Matrix.diagonal (fun i ↦ (d i : CyclotomicField 4 ℚ)) :=
    Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij; fin_cases i <;> simp [d]
      · simp [hij]
  obtain ⟨hH, hpos, _, hbad⟩ :=
    diagonal_posNat_hermitian_posDef_and_badPlaces (E := CyclotomicField 4 ℚ) d hd
  dsimp only
  have hdet : IsUnit (Matrix.diagonal ![1, 2] :
      Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ)).det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨hJeq.symm ▸ hH, fun τ ↦ hJeq.symm ▸ hpos τ, fun τ ↦ ?_, fun w ↦ ?_⟩
  · rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp [map_ofNat]
  · have hgl_eq : matrixGLOfDetIsUnit
        (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ)) hdet =
        matrixGLOfDetIsUnit (Matrix.diagonal (fun i ↦ (d i : CyclotomicField 4 ℚ)))
          (hJeq ▸ hdet) := Units.ext hJeq
    rw [hgl_eq, hbad w]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h2 ↦ ⟨1, h2⟩⟩
    fin_cases i
    · exact False.elim (w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal hi isUnit_one))
    · exact hi

end PositiveDefiniteDiagonal

section SharpnessCounterexamples

/-- **Sharpness of Positive-Definiteness for Indefinite Forms**: over every CM number field $E$,
$J = \mathrm{diag}(1, -1)$ is CM-Hermitian and invertible with `hermitianBadPlaces = ∅`, yet
$\det J = -1 < 0$, `J.map τ` fails `PosDef` for every $\tau$, its discriminant class is nontrivial
($[-1] \neq 1$), and $J$ is not CM-congruent to $I_2$. -/
theorem indefinite_diag_one_neg_one_sharpness (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    let J : Matrix (Fin 2) (Fin 2) E := Matrix.diagonal ![1, -1]
    have hH : IsCMHermitian J :=
      isCMHermitian_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
    have hdet : IsUnit J.det := by
      dsimp only [J]; rw [Matrix.det_diagonal, Fin.prod_univ_two]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    J.det = -1 ∧
    hermitianBadPlaces (matrixGLOfDetIsUnit J hdet) = ∅ ∧
    (∀ τ : E →+* ℂ, τ J.det = -1 ∧ (τ J.det).re < 0 ∧ ¬ (J.map τ).PosDef) ∧
    hermitianDiscriminantClass J hH hdet ≠ 1 ∧
    ¬ ∃ A : GL (Fin 2) E, cmCongruence A.val 1 = J := by
  intro J hH hdet
  have hdet_val : J.det = -1 := by
    dsimp only [J]; rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp
  have hbad_empty : hermitianBadPlaces (matrixGLOfDetIsUnit J hdet) = ∅ := by
    let u : Fin 2 → Eˣ := ![1, -1]
    have hgl : matrixGLOfDetIsUnit J hdet = diagonalGL u :=
      Units.ext (Matrix.ext fun i j ↦ by
        by_cases hij : i = j
        · subst hij; fin_cases i <;> simp [J, u]
        · simp [J, u, hij])
    ext w
    rw [hgl, mem_hermitianBadPlaces_diagonal_iff]
    simp only [Finset.notMem_empty, iff_false, not_exists, not_ne_iff]
    intro i; fin_cases i <;> simp [u, Valuation.map_neg]
  have hdisc_ne : hermitianDiscriminantClass J hH hdet ≠ 1 := by
    intro h1
    rw [hermitianDiscriminantClass, QuotientGroup.eq_one_iff] at h1
    have hu_eq : cmHermitianDetRealUnit J hH hdet = (-1 : (maximalRealSubfield E)ˣ) := by
      apply Units.ext; apply Subtype.ext; simpa [coe_cmHermitianDetRealUnit] using hdet_val
    rw [hu_eq] at h1
    exact neg_one_notMem_cmNormSubgroup h1
  refine ⟨hdet_val, hbad_empty, fun τ ↦ ?_, hdisc_ne, ?_⟩
  · have hτdet : τ J.det = -1 := by rw [hdet_val, map_neg, map_one]
    refine ⟨hτdet, by rw [hτdet, Complex.neg_re, Complex.one_re]; norm_num, fun hpos ↦ ?_⟩
    have hre := (re_det_map_pos_and_im_eq_zero_of_posDef hpos).1
    rw [hτdet, Complex.neg_re, Complex.one_re] at hre; linarith
  · rintro ⟨A, hAeq⟩
    have hAunit : IsUnit A.val.det := (Matrix.GeneralLinearGroup.det A).isUnit
    have hdisc_eq := hermitianDiscriminantClass_cmCongruence (isCMHermitian_one 2) hAunit
      (by simp : IsUnit (1 : Matrix (Fin 2) (Fin 2) E).det)
    rw [hermitianDiscriminantClass_one] at hdisc_eq
    have hJ_same : hermitianDiscriminantClass J hH hdet =
        hermitianDiscriminantClass (cmCongruence A.val 1) ((isCMHermitian_one 2).cmCongruence A.val)
          ((isUnit_det_cmCongruence_iff hAunit).mpr (by simp)) := by
      unfold hermitianDiscriminantClass; congr 1; apply Units.ext; apply Subtype.ext
      rw [coe_cmHermitianDetRealUnit, coe_cmHermitianDetRealUnit, hAeq]
    exact hdisc_ne (hJ_same.trans hdisc_eq)

/-- **Local Non-Hyperspecial Uniformizer Sharpness**: at any height-one prime $w$ of any number
field $E$ and any uniformizer $\varpi_w \in E_w^\times$, $J_w = \mathrm{diag}(\varpi_w, 1) \in
\mathrm{GL}_2(E_w)$ has $\det J_w = \varpi_w \notin \mathcal{O}_{E_w}^\times$,
$J_w \notin \mathrm{GL}_2(\mathcal{O}_{E_w})$, and its unitary congruence automorphism fails to
preserve $\mathrm{GL}_2(\mathcal{O}_{E_w})$. -/
theorem local_uniformizer_diag_notMem_localHyperspecialSubgroup {E : Type*} [Field E]
    [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (ϖ : (w.adicCompletion E)ˣ)
    (hϖ : TauCeti.IsUniformizer (w.adicCompletion E) ϖ) :
    let J_w : GL (Fin 2) (w.adicCompletion E) := diagonalGL ![ϖ, 1]
    J_w.val.det = (ϖ : w.adicCompletion E) ∧
    Valued.v J_w.val.det = WithZero.exp (-1) ∧
    Valued.v J_w.val.det ≠ 1 ∧
    Matrix.GeneralLinearGroup.det J_w ∉ (w.adicCompletionIntegers E).units ∧
    J_w ∉ localHyperspecialSubgroup E 2 w ∧
    ∃ k ∈ localHyperspecialSubgroup E 2 w,
      unitaryCongruenceAut J_w k ∉ localHyperspecialSubgroup E 2 w := by
  intro J_w
  have hdet : J_w.val.det = (ϖ : w.adicCompletion E) := by
    dsimp only [J_w]; rw [coe_diagonalGL, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  have hval_ϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1) :=
    w.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
  have hval_det : Valued.v J_w.val.det = WithZero.exp (-1) := by rw [hdet, hval_ϖ]
  have hval_ne : Valued.v J_w.val.det ≠ 1 := by
    rw [hval_det, ← WithZero.exp_zero]
    intro h; have h0 : (-1 : ℤ) = 0 := WithZero.exp_inj.mp h; omega
  have hnot_unit : Matrix.GeneralLinearGroup.det J_w ∉ (w.adicCompletionIntegers E).units := by
    rw [HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]; exact hval_ne
  have hnot_K : J_w ∉ localHyperspecialSubgroup E 2 w := fun hmem ↦
    hval_ne (valued_det_eq_one_of_mem_localHyperspecialSubgroup hmem)
  refine ⟨hdet, hval_det, hval_ne, hnot_unit, hnot_K, ?_⟩
  let L_mat : Matrix (Fin 2) (Fin 2) (w.adicCompletion E) := !![1, 0; 1, 1]
  let Linv_mat : Matrix (Fin 2) (Fin 2) (w.adicCompletion E) := !![1, 0; -1, 1]
  have hLL : L_mat * Linv_mat = 1 :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [L_mat, Linv_mat, Matrix.mul_apply]
  have hLL' : Linv_mat * L_mat = 1 :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [L_mat, Linv_mat, Matrix.mul_apply]
  let k : GL (Fin 2) (w.adicCompletion E) := ⟨L_mat, Linv_mat, hLL, hLL'⟩
  have hk_mem : k ∈ localHyperspecialSubgroup E 2 w := by
    rw [mem_localHyperspecialSubgroup_iff_valued]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [k, L_mat],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [k, Linv_mat, Valuation.map_neg]⟩
  refine ⟨k, hk_mem, fun hconj_mem ↦ ?_⟩
  have hent01 : Valued.v ((unitaryCongruenceAut J_w k).val 0 1) ≤ 1 :=
    ((mem_localHyperspecialSubgroup_iff_valued _).mp hconj_mem).1 0 1
  have hcalc : (unitaryCongruenceAut J_w k).val 0 1 =
      -((ϖ⁻¹ : (w.adicCompletion E)ˣ) : w.adicCompletion E) := by
    rw [unitaryCongruenceAut_apply, Units.val_mul, Units.val_mul, val_invTransposeEquiv]
    change ((((J_w⁻¹ : GL (Fin 2) (w.adicCompletion E)).val * Linv_matᵀ) * J_w.val) 0 1) = _
    dsimp only [J_w]
    rw [inv_diagonalGL, coe_diagonalGL, coe_diagonalGL]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Linv_mat]
  rw [hcalc, Valuation.map_neg] at hent01
  have hprod : Valued.v (ϖ : w.adicCompletion E) *
      Valued.v ((ϖ⁻¹ : (w.adicCompletion E)ˣ) : w.adicCompletion E) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hval_inv : Valued.v ((ϖ⁻¹ : (w.adicCompletion E)ˣ) : w.adicCompletion E) =
      WithZero.exp (1 : ℤ) := by
    have h1 : WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ) =
        (1 : WithZero (Multiplicative ℤ)) := by
      rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    rw [hval_ϖ] at hprod
    exact mul_left_cancel₀ WithZero.exp_ne_zero (hprod.trans h1.symm)
  rw [hval_inv, ← WithZero.exp_zero, WithZero.exp_le_exp] at hent01
  omega

/-- **Global Nonempty Bad-Place Realization**: for every CM number field $E$ and every height-one
prime $w$ of $\mathcal{O}_E$, there exists an invertible totally positive-definite CM-Hermitian
matrix $J \in \mathrm{GL}_2(E)$ whose bad-place set contains both $w$ and $\bar{w}$. -/
theorem exists_totallyPosDef_with_mem_hermitianBadPlaces {E : Type*} [Field E] [NumberField E]
    [IsCMField E] (w : HeightOneSpectrum (𝓞 E)) :
    ∃ J : GL (Fin 2) E,
      IsCMHermitian J.val ∧
      (∀ τ : E →+* ℂ, (J.val.map τ).PosDef) ∧
      w ∈ hermitianBadPlaces J ∧
      conjPrime E w ∈ hermitianBadPlaces J := by
  obtain ⟨π, hπ_mem, hπ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  let nπ : 𝓞 E := π * IsCMField.ringOfIntegersComplexConj E π
  have hnπ_ne : (nπ : E) ≠ 0 := by
    have hc_ne : IsCMField.ringOfIntegersComplexConj E π ≠ 0 :=
      (map_ne_zero_iff _ (IsCMField.ringOfIntegersComplexConj E).injective).mpr hπ_ne
    exact (map_ne_zero_iff (algebraMap (𝓞 E) E) (IsFractionRing.injective (𝓞 E) E)).mpr
      (mul_ne_zero hπ_ne hc_ne)
  let u : Fin 2 → Eˣ := ![Units.mk0 (nπ : E) hnπ_ne, 1]
  let J : GL (Fin 2) E := diagonalGL u
  have hH : IsCMHermitian J.val := by
    dsimp only [J]; rw [coe_diagonalGL]
    refine isCMHermitian_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i
    · change IsCMField.complexConj E ((π : E) * IsCMField.complexConj E (π : E)) =
        (π : E) * IsCMField.complexConj E (π : E)
      rw [map_mul, IsCMField.complexConj_apply_apply, mul_comm]
    · simp [u]
  have hpos : ∀ τ : E →+* ℂ, (J.val.map τ).PosDef := fun τ ↦ by
    have hmap : J.val.map τ = Matrix.diagonal (fun i ↦ τ (u i : E)) :=
      Matrix.ext fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simp [J]
        · simp [J, hij]
    rw [hmap]
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i
    · have hπE_ne : (π : E) ≠ 0 :=
        (map_ne_zero_iff (algebraMap (𝓞 E) E) (IsFractionRing.injective (𝓞 E) E)).mpr hπ_ne
      obtain ⟨hre, him⟩ := re_embedding_cmNormReal_pos τ hπE_ne
      rw [Complex.lt_def]
      exact ⟨hre, him.symm⟩
    · simp [u]
  have hw_mem : w ∈ hermitianBadPlaces J := by
    rw [mem_hermitianBadPlaces_diagonal_iff]
    refine ⟨0, ?_⟩
    change w.valuation E (algebraMap (𝓞 E) E nπ) ≠ 1
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact ((HeightOneSpectrum.intValuation_lt_one_iff_mem w nπ).mpr
      (Ideal.mul_mem_right _ w.asIdeal hπ_mem)).ne
  exact ⟨J, hH, hpos, hw_mem,
    (conjPrime_mem_hermitianBadPlaces_iff_of_isCMHermitian hH w).mpr hw_mem⟩

end SharpnessCounterexamples

end RealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
