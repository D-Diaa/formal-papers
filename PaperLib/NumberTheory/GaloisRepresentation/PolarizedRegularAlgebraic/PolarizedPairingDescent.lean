/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.BiquadraticSimilitudeDescent
public import PaperLib.RepresentationTheory.Tensor.Semisimple
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conjugate-Self-Dual Poincaré Polarization and Finite-Extension Scalar-Extension Descent

Under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), this module proves
functorial scalar-extension descent from a finite-dimensional $\mathbb{Q}_\ell$-model
$\rho_L : G_E \to \mathrm{GL}_n(L)$ along $i_L : L \hookrightarrow \overline{\mathbb{Q}}_\ell$ to
$\rho = \mathrm{GL}_n(i_L) \circ \rho_L$, together with matrix, Poincaré--Weil bilinear,
representation-theoretic, and CM Satake criteria for $\rho^c \cong \rho^\vee \otimes
\varepsilon_\ell^{n - 1}$ (Kottwitz 1992; Harris--Taylor 2001; Clozel--Harris--Taylor 2008;
Shin 2011):
1. Entrywise/matrix continuity and automatic continuity over $\mathbb{Q}_\ell$;
2. Unramified inertia, Frobenius Satake polynomials, and base-change semisimplicity;
3. Matrix/Poincaré polarizations, $L$-model transport, and CM Satake conjugate-self-duality;
4. Rank-$2$ symplectic $\mathbb{Q}_\ell$-model descent and unpolarized rank-$1$ sharpness.

## Source correspondence (`source/.../PolarizedRegularAlgebraic/PolarizedPairingDescent.tex`)
- `\label{thm:ppd-finite-ext-continuity}`: `PaperLib.scalarExtendGLRep`,
  `PaperLib.scalarExtendGLRep_def`, `PaperLib.scalarExtendGLRep_apply`,
  `PaperLib.coe_scalarExtendGLRep_map`, `PaperLib.coe_scalarExtendGLRep_entry`,
  `PaperLib.continuous_matrix_iff_continuous_entrywise`,
  `PaperLib.continuous_scalarExtendGLRep_of_continuous`, `PaperLib.isometry_ringHom_of_norm_eq`,
  `PaperLib.isometry_intermediateField_val`,
  `PaperLib.continuous_ringHom_padicAlgCl_of_finiteDimensional`,
  `PaperLib.continuous_algHom_padicAlgCl_of_finiteDimensional`,
  `PaperLib.continuous_scalarExtendGLRep_of_finiteDimensional`,
  `PaperLib.exists_intermediateField_model_of_finiteDimensional`.
- `\label{thm:ppd-unramified-satake-semisimple}`: `PaperLib.ker_scalarExtendGLRep_eq_of_injective`,
  `PaperLib.inertia_le_ker_scalarExtendGLRep_iff`, `PaperLib.charpolyRev_scalarExtendGLRep`,
  `PaperLib.projectiveCharpolyRev_scalarExtendGLRep`,
  `PaperLib.charpoly_trace_det_scalarExtendGLRep`,
  `PaperLib.isUnramifiedSatakeCompat_scalarExtendGLRep_iff`,
  `PaperLib.isUnramifiedSatakeCompat_of_model_frob`, `PaperLib.baseChangeMatrixToLinEquiv`,
  `PaperLib.isSemisimpleRepresentation_scalarExtendGLRep_iff`.
- `\label{thm:ppd-polarized-descent-satake}`: `PaperLib.IsMatrixPolarized`,
  `PaperLib.isMatrixPolarized_def`, `PaperLib.isMatrixPolarized_iff_conj_dual`,
  `PaperLib.polarizedBilinFormOfMatrix`, `PaperLib.exists_isMatrixPolarized_of_polarizedBilinForm`,
  `PaperLib.polarized_matrix_bilin_equiv_iff`, `PaperLib.isMatrixPolarized_scalarExtend`,
  `PaperLib.polarized_tateTwist_scalarExtend_of_model`, `PaperLib.cmConjPrime`,
  `PaperLib.mem_asIdeal_cmConjPrime_iff`, `PaperLib.cmConjPrime_cmConjPrime`,
  `PaperLib.absNorm_cmConjPrime`, `PaperLib.dualEulerPoly`, `PaperLib.dualEulerPoly_def`,
  `PaperLib.polarized_pairing_iff_satake_conjSelfDual`,
  `PaperLib.scalarExtend_polarized_galois_descent`.
- `\label{thm:ppd-realizations-sharpness}`: `PaperLib.symplecticJ2GL`,
  `PaperLib.symplectic_rank_two_padic_polarization_descent`,
  `PaperLib.not_exists_isMatrixPolarized_scaleTwoRep`.
-/
public noncomputable section
open Complex IsDedekindDomain Matrix NumberField Polynomial PaperLib.AutomorphicForm
open PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
open CharacterPeeling PolarizedPairing SimilitudeShimura
open scoped BigOperators ComplexConjugate MatrixGroups NumberField Pointwise TensorProduct Topology
namespace PaperLib
section FiniteExtensionContinuity

/-- Scalar extension `(Matrix.GeneralLinearGroup.map i_L).comp ρ_L` of `ρ_L : G →* GL (Fin n) L`. -/
@[expose] def scalarExtendGLRep {G L K : Type*} [Group G] [CommRing L] [CommRing K] (i_L : L →+* K)
    {n : ℕ} (ρ_L : G →* GL (Fin n) L) : G →* GL (Fin n) K :=
  (Matrix.GeneralLinearGroup.map i_L).comp ρ_L

/-- Definitional expansion of `PaperLib.scalarExtendGLRep`. -/
theorem scalarExtendGLRep_def {G L K : Type*} [Group G] [CommRing L] [CommRing K] (i_L : L →+* K)
    {n : ℕ} (ρ_L : G →* GL (Fin n) L) :
    scalarExtendGLRep i_L ρ_L = (Matrix.GeneralLinearGroup.map i_L).comp ρ_L := rfl

/-- Evaluation of `PaperLib.scalarExtendGLRep` at `g : G`. -/
@[simp, grind =]
theorem scalarExtendGLRep_apply {G L K : Type*} [Group G] [CommRing L] [CommRing K] (i_L : L →+* K)
    {n : ℕ} (ρ_L : G →* GL (Fin n) L) (g : G) :
    scalarExtendGLRep i_L ρ_L g = Matrix.GeneralLinearGroup.map i_L (ρ_L g) := rfl

/-- Underlying `n × n` matrix of `scalarExtendGLRep i_L ρ_L g` as `(ρ_L g).val.map i_L`. -/
theorem coe_scalarExtendGLRep_map {G L K : Type*} [Group G] [CommRing L] [CommRing K]
    (i_L : L →+* K) {n : ℕ} (ρ_L : G →* GL (Fin n) L) (g : G) :
    ((scalarExtendGLRep i_L ρ_L g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((ρ_L g : GL (Fin n) L) : Matrix (Fin n) (Fin n) L).map i_L := by
  ext i j; simp [scalarExtendGLRep_apply]

/-- `(i, j)`-entry formula for `scalarExtendGLRep i_L ρ_L g`. -/
@[grind =]
theorem coe_scalarExtendGLRep_entry {G L K : Type*} [Group G] [CommRing L] [CommRing K]
    (i_L : L →+* K) {n : ℕ} (ρ_L : G →* GL (Fin n) L) (g : G) (i j : Fin n) :
    ((scalarExtendGLRep i_L ρ_L g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j =
      i_L (((ρ_L g : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j) := by
  rw [coe_scalarExtendGLRep_map, Matrix.map_apply]

/-- Equivalence between matrix-level and entrywise continuity for `f : X → Matrix m n R`. -/
theorem continuous_matrix_iff_continuous_entrywise {X m n R : Type*} [TopologicalSpace X]
    [TopologicalSpace R] (f : X → Matrix m n R) :
    Continuous f ↔ ∀ (i : m) (j : n), Continuous fun x ↦ f x i j :=
  ⟨fun hf i j ↦ (continuous_apply j).comp ((continuous_apply i).comp hf),
   fun hf ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ hf i j⟩

/-- Transport of matrix-level and entrywise continuity along a continuous `i_L : L →+* K`. -/
theorem continuous_scalarExtendGLRep_of_continuous {G L K : Type*} [Group G] [TopologicalSpace G]
    [CommRing L] [TopologicalSpace L] [CommRing K] [TopologicalSpace K]
    {i_L : L →+* K} (hi : Continuous i_L) {n : ℕ} {ρ_L : G →* GL (Fin n) L}
    (hρ : Continuous fun σ : G ↦ (ρ_L σ : Matrix (Fin n) (Fin n) L)) :
    Continuous (fun σ : G ↦ (scalarExtendGLRep i_L ρ_L σ : Matrix (Fin n) (Fin n) K)) ∧
      ∀ i j : Fin n,
        Continuous fun σ : G ↦ (scalarExtendGLRep i_L ρ_L σ : Matrix (Fin n) (Fin n) K) i j := by
  have hentry : ∀ i j : Fin n,
      Continuous fun σ : G ↦ (scalarExtendGLRep i_L ρ_L σ : Matrix (Fin n) (Fin n) K) i j :=
    fun i j ↦ by
      have heq : (fun σ : G ↦ (scalarExtendGLRep i_L ρ_L σ : Matrix (Fin n) (Fin n) K) i j) =
          fun σ : G ↦ i_L ((ρ_L σ : Matrix (Fin n) (Fin n) L) i j) :=
        funext fun σ ↦ coe_scalarExtendGLRep_entry i_L ρ_L σ i j
      rw [heq]; exact hi.comp ((continuous_matrix_iff_continuous_entrywise _).mp hρ i j)
  exact ⟨(continuous_matrix_iff_continuous_entrywise _).mpr hentry, hentry⟩

/-- Any norm-preserving ring homomorphism between seminormed rings is an `Isometry`. -/
theorem isometry_ringHom_of_norm_eq {L K : Type*} [SeminormedRing L] [SeminormedRing K]
    (i_L : L →+* K) (hnorm : ∀ x : L, ‖i_L x‖ = ‖x‖) : Isometry i_L :=
  AddMonoidHomClass.isometry_of_norm i_L hnorm

/-- Canonical inclusion `L.val.toRingHom : L →+* PadicAlgCl ℓ` is an `Isometry`. -/
theorem isometry_intermediateField_val (ℓ : ℕ) [Fact ℓ.Prime]
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) :
    Isometry (L.val.toRingHom : L →+* PadicAlgCl ℓ) :=
  isometry_ringHom_of_norm_eq L.val.toRingHom fun _ ↦ rfl

/-- **Automatic Continuity on Finite-Dimensional Hausdorff $\mathbb{Q}_\ell$-Algebras**. -/
theorem continuous_ringHom_padicAlgCl_of_finiteDimensional (ℓ : ℕ) [Fact ℓ.Prime]
    {L : Type*} [CommRing L] [Algebra ℚ_[ℓ] L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℚ_[ℓ] L] [T2Space L] [FiniteDimensional ℚ_[ℓ] L]
    (i_L : L →+* PadicAlgCl ℓ)
    (hi_alg : ∀ c : ℚ_[ℓ], i_L (algebraMap ℚ_[ℓ] L c) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c) :
    Continuous i_L := by
  let f : L →ₗ[ℚ_[ℓ]] PadicAlgCl ℓ :=
    { toFun := i_L, map_add' := i_L.map_add,
      map_smul' := fun c x ↦ by
        rw [Algebra.smul_def, map_mul, hi_alg c, ← Algebra.smul_def, RingHom.id_apply] }
  exact f.continuous_of_finiteDimensional

/-- Automatic continuity of every `φ : L →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ` on finite-dimensional `L`. -/
theorem continuous_algHom_padicAlgCl_of_finiteDimensional (ℓ : ℕ) [Fact ℓ.Prime]
    {L : Type*} [CommRing L] [Algebra ℚ_[ℓ] L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℚ_[ℓ] L] [T2Space L] [FiniteDimensional ℚ_[ℓ] L]
    (φ : L →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) : Continuous φ :=
  continuous_ringHom_padicAlgCl_of_finiteDimensional ℓ φ.toRingHom φ.commutes

/-- **Entrywise and Matrix Continuity Descent from Finite-Dimensional $\mathbb{Q}_\ell$-Models**. -/
theorem continuous_scalarExtendGLRep_of_finiteDimensional {G : Type*} [Group G] [TopologicalSpace G]
    (ℓ : ℕ) [Fact ℓ.Prime] {L : Type*} [CommRing L] [Algebra ℚ_[ℓ] L] [TopologicalSpace L]
    [IsTopologicalAddGroup L] [ContinuousSMul ℚ_[ℓ] L] [T2Space L] [FiniteDimensional ℚ_[ℓ] L]
    {i_L : L →+* PadicAlgCl ℓ}
    (hi_alg : ∀ c : ℚ_[ℓ], i_L (algebraMap ℚ_[ℓ] L c) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c)
    {n : ℕ} {ρ_L : G →* GL (Fin n) L}
    (hρ_L : ∀ i j : Fin n, Continuous fun σ : G ↦ (ρ_L σ : Matrix (Fin n) (Fin n) L) i j) :
    Continuous (fun σ : G ↦ (scalarExtendGLRep i_L ρ_L σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
      ∀ i j : Fin n, Continuous fun σ : G ↦
        (scalarExtendGLRep i_L ρ_L σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) i j :=
  continuous_scalarExtendGLRep_of_continuous
    (continuous_ringHom_padicAlgCl_of_finiteDimensional ℓ i_L hi_alg)
    ((continuous_matrix_iff_continuous_entrywise _).mpr hρ_L)

/-- **Canonical `IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)` Model Extraction**. -/
theorem exists_intermediateField_model_of_finiteDimensional {G : Type*} [Group G]
    (ℓ : ℕ) [Fact ℓ.Prime] {L : Type*} [Field L] [Algebra ℚ_[ℓ] L] [FiniteDimensional ℚ_[ℓ] L]
    (i_L : L →+* PadicAlgCl ℓ)
    (hi_alg : ∀ c : ℚ_[ℓ], i_L (algebraMap ℚ_[ℓ] L c) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c)
    {n : ℕ} (ρ_L : G →* GL (Fin n) L) :
    ∃ (L_sub : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (_ : FiniteDimensional ℚ_[ℓ] L_sub)
      (ρ_sub : G →* GL (Fin n) L_sub),
      ∀ σ : G, Matrix.GeneralLinearGroup.map L_sub.val.toRingHom (ρ_sub σ) =
        scalarExtendGLRep i_L ρ_L σ := by
  let φ : L →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := { i_L with commutes' := hi_alg }
  let L_sub : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := φ.fieldRange
  let toSub : L →ₐ[ℚ_[ℓ]] L_sub := φ.codRestrict L_sub.toSubalgebra fun x ↦ ⟨x, rfl⟩
  let e : L ≃ₐ[ℚ_[ℓ]] L_sub := AlgEquiv.ofBijective toSub
    ⟨fun x y hxy ↦ φ.injective (congrArg Subtype.val hxy), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  refine ⟨L_sub, e.toLinearEquiv.finiteDimensional,
    scalarExtendGLRep e.toRingEquiv.toRingHom ρ_L, fun σ ↦ ?_⟩
  apply Units.ext; ext i j; change L_sub.val ((e (ρ_L σ i j) : L_sub)) = i_L (ρ_L σ i j); rfl
end FiniteExtensionContinuity
section UnramifiedSatakeAndSemisimple

/-- Kernel invariance `(scalarExtendGLRep i_L ρ_L).ker = ρ_L.ker` when `i_L` is injective. -/
theorem ker_scalarExtendGLRep_eq_of_injective {G L K : Type*} [Group G] [CommRing L] [CommRing K]
    {i_L : L →+* K} (hi : Function.Injective i_L) {n : ℕ} (ρ_L : G →* GL (Fin n) L) :
    (scalarExtendGLRep i_L ρ_L).ker = ρ_L.ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  refine ⟨fun hg ↦ ?_, fun hg ↦ by rw [scalarExtendGLRep_apply, hg, map_one]⟩
  apply Units.ext; ext i j; apply hi
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M i j) (congrArg Units.val hg)
  rw [coe_scalarExtendGLRep_entry] at hij
  by_cases h : i = j
  · subst h; simpa using hij
  · simpa [Matrix.one_apply_ne h] using hij

/-- Inertia unramifiedness equivalence between `scalarExtendGLRep i_L ρ_L` and `ρ_L`. -/
theorem inertia_le_ker_scalarExtendGLRep_iff {E L K : Type*} [Field E] [Field L] [CommRing K]
    [Nontrivial K] (i_L : L →+* K) {n : ℕ} (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) :
    Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤
        (scalarExtendGLRep i_L ρ_L).ker ↔
      Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ_L.ker := by
  rw [ker_scalarExtendGLRep_eq_of_injective i_L.injective ρ_L]

/-- Reversed characteristic polynomial functoriality for `scalarExtendGLRep`. -/
@[grind =]
theorem charpolyRev_scalarExtendGLRep {G L K : Type*} [Group G] [CommRing L] [CommRing K]
    (i_L : L →+* K) {n : ℕ} (ρ_L : G →* GL (Fin n) L) (g : G) :
    (scalarExtendGLRep i_L ρ_L g : Matrix (Fin n) (Fin n) K).charpolyRev =
      ((ρ_L g : Matrix (Fin n) (Fin n) L).charpolyRev).map i_L := by
  rw [coe_scalarExtendGLRep_map, Matrix.charpolyRev_map]

/-- Projective reversed characteristic polynomial functoriality for `scalarExtendGLRep`. -/
@[simp, grind =]
theorem projectiveCharpolyRev_scalarExtendGLRep {G L K : Type*} [Group G] [CommRing L] [CommRing K]
    (i_L : L →+* K) {n : ℕ} (ρ_L : G →* GL (Fin n) L) (g : G) :
    (matrixToLinRep (scalarExtendGLRep i_L ρ_L) g).projectiveCharpolyRev =
      ((matrixToLinRep ρ_L g).projectiveCharpolyRev).map i_L := by
  rw [(projectiveCharpolyRev_matrixToLinRep_bridge (scalarExtendGLRep i_L ρ_L) g).1,
    (projectiveCharpolyRev_matrixToLinRep_bridge ρ_L g).1, charpolyRev_scalarExtendGLRep]

/-- Functorial transport of `charpoly`, `matrixTraceFun`, and `det` along `scalarExtendGLRep`. -/
theorem charpoly_trace_det_scalarExtendGLRep {G L K : Type*} [Group G] [CommRing L] [CommRing K]
    (i_L : L →+* K) {n : ℕ} (ρ_L : G →* GL (Fin n) L) (g : G) :
    (scalarExtendGLRep i_L ρ_L g : Matrix (Fin n) (Fin n) K).charpoly =
        ((ρ_L g : Matrix (Fin n) (Fin n) L).charpoly).map i_L ∧
      matrixTraceFun (scalarExtendGLRep i_L ρ_L) g = i_L (matrixTraceFun ρ_L g) ∧
      (scalarExtendGLRep i_L ρ_L g : Matrix (Fin n) (Fin n) K).det =
        i_L (ρ_L g : Matrix (Fin n) (Fin n) L).det := by
  have hrefl : ∀ p : L[X], (p.map i_L).reflect n = (p.reflect n).map i_L := fun p ↦ by
    ext k; simp [coeff_reflect]
  refine ⟨?_, ?_, ?_⟩
  · rw [← reflect_charpolyRev_matrix (scalarExtendGLRep i_L ρ_L g : Matrix (Fin n) (Fin n) K),
      charpolyRev_scalarExtendGLRep, hrefl, reflect_charpolyRev_matrix]
  · rw [← (projectiveCharpolyRev_matrixToLinRep_bridge (scalarExtendGLRep i_L ρ_L) g).2.2.1,
      ← (projectiveCharpolyRev_matrixToLinRep_bridge ρ_L g).2.2.1,
      projectiveCharpolyRev_scalarExtendGLRep, coeff_map, map_neg]
  · rw [coe_scalarExtendGLRep_map, ← i_L.mapMatrix_apply, ← RingHom.map_det]

/-- Exact characterization of `PaperLib.IsUnramifiedSatakeCompat` for `scalarExtendGLRep i_L ρ_L`
in terms of the field model `ρ_L`. -/
theorem isUnramifiedSatakeCompat_scalarExtendGLRep_iff {E L : Type*} [Field E] [NumberField E]
    [Field L] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_L : L →+* PadicAlgCl ℓ)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L) :
    IsUnramifiedSatakeCompat ℓ i_inf i_ℓ S α (scalarExtendGLRep i_L ρ_L) ↔
      ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
        ∃ Qw : (AlgebraicClosure ℚ)[X],
          Qw.map i_inf = unramifiedSatakeInvPoly (fun j : Fin n ↦
            ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w j : ℂ)) ∧
          ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
            Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ_L.ker ∧
            ∀ σ : Field.absoluteGaloisGroup E,
              IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
              ((matrixToLinRep ρ_L σ).projectiveCharpolyRev).map i_L = Qw.map i_ℓ := by
  simp_rw [isUnramifiedSatakeCompat_iff, inertia_le_ker_scalarExtendGLRep_iff i_L ρ_L,
    projectiveCharpolyRev_scalarExtendGLRep]

/-- **Single-Frobenius Model Descent to `IsUnramifiedSatakeCompat`**. -/
theorem isUnramifiedSatakeCompat_of_model_frob {E L : Type*} [Field E] [NumberField E] [Field L]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_L : L →+* PadicAlgCl ℓ)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L)
    (hmodel : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∃ Qw : (AlgebraicClosure ℚ)[X],
        Qw.map i_inf = unramifiedSatakeInvPoly (fun j : Fin n ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w j : ℂ)) ∧
        ∃ (Q₀ : Ideal (𝓞 (AlgebraicClosure E))) (σ₀ : Field.absoluteGaloisGroup E),
          Q₀.IsPrime ∧ Q₀.LiesOver w.asIdeal ∧
          Q₀.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ_L.ker ∧
          IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ₀ Q₀ ∧
          ((ρ_L σ₀ : Matrix (Fin n) (Fin n) L).charpolyRev).map i_L = Qw.map i_ℓ) :
    IsUnramifiedSatakeCompat ℓ i_inf i_ℓ S α (scalarExtendGLRep i_L ρ_L) := by
  intro w hw hℓw
  obtain ⟨Qw, hQw_inf, Q₀, σ₀, hQp, hQl, hunram₀, hfrob₀, hchar₀⟩ := hmodel w hw hℓw
  have hunramK := (inertia_le_ker_scalarExtendGLRep_iff i_L ρ_L Q₀).mpr hunram₀
  have hcharK :
      (matrixToLinRep (scalarExtendGLRep i_L ρ_L) σ₀).projectiveCharpolyRev = Qw.map i_ℓ := by
    rw [(projectiveCharpolyRev_matrixToLinRep_bridge (scalarExtendGLRep i_L ρ_L) σ₀).1,
      charpolyRev_scalarExtendGLRep, hchar₀]
  exact ⟨Qw, hQw_inf, fun Q _ _ ↦ unramified_and_charpolyRev_forall_above_of_exists w
    (scalarExtendGLRep i_L ρ_L) (Qw.map i_ℓ) hQp hQl hunramK hfrob₀ hcharK Q⟩

/-- Canonical `K`-linear `G`-representation equivalence between `Representation.baseChange K
(matrixToLinRep ρ_L)` and `matrixToLinRep (scalarExtendGLRep i_L ρ_L)`. -/
def baseChangeMatrixToLinEquiv {G L K : Type*} [Group G] [Field L] [Field K] (i_L : L →+* K)
    {n : ℕ} (ρ_L : G →* GL (Fin n) L) :
    let _ : Algebra L K := i_L.toAlgebra
    (Representation.baseChange K (matrixToLinRep ρ_L)).Equiv
      (matrixToLinRep (scalarExtendGLRep i_L ρ_L)) :=
  let _ : Algebra L K := i_L.toAlgebra
  let bL := Pi.basisFun L (Fin n)
  let bK := Pi.basisFun K (Fin n)
  let e : K ⊗[L] (Fin n → L) ≃ₗ[K] (Fin n → K) := (bL.baseChange K).equiv bK (Equiv.refl (Fin n))
  have hbasis : ∀ j : Fin n, e (1 ⊗ₜ[L] bL j) = bK j := fun j ↦ by
    simpa only [e, Module.Basis.baseChange_apply, Equiv.refl_apply]
      using (bL.baseChange K).equiv_apply j bK (Equiv.refl (Fin n))
  have hone_tmul : ∀ v : Fin n → L, e (1 ⊗ₜ[L] v) = fun i ↦ i_L (v i) := fun v ↦ by
    conv_lhs => rw [← bL.sum_repr v]
    simp only [TensorProduct.tmul_sum, map_sum]
    have hterm : ∀ j : Fin n, e (1 ⊗ₜ[L] ((bL.repr v j) • bL j)) = i_L (v j) • bK j := fun j ↦ by
      have halg : (bL.repr v j) • (1 : K) = i_L (v j) := by
        dsimp only [bL]; rw [Pi.basisFun_repr, Algebra.smul_def, mul_one]; rfl
      have htm : i_L (v j) ⊗ₜ[L] bL j = i_L (v j) • ((1 : K) ⊗ₜ[L] bL j) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [← TensorProduct.smul_tmul, halg, htm, map_smul, hbasis j]
    simp_rw [hterm]
    ext i; dsimp only [bK]; simp [Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply]
  Representation.Equiv.mk e fun g ↦ by
    apply (bL.baseChange K).ext; intro j; ext i
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.baseChange_apply,
      Representation.baseChange_apply, LinearMap.baseChange_tmul, hone_tmul,
      LinearMap.comp_apply, LinearEquiv.coe_coe, hbasis j]
    dsimp only [bL, bK]
    rw [Pi.basisFun_apply, Pi.basisFun_apply, matrixToLinRep_apply, matrixToLinRep_apply,
      Matrix.mulVec_single, Matrix.mulVec_single, MulOpposite.op_one, MulOpposite.op_one,
      one_smul, one_smul, Matrix.col_apply, Matrix.col_apply, coe_scalarExtendGLRep_entry]

/-- **Bidirectional Semisimplicity Transfer under Scalar Extension** over characteristic-zero
fields. -/
theorem isSemisimpleRepresentation_scalarExtendGLRep_iff {G L K : Type*} [Group G] [Field L]
    [CharZero L] [Field K] (i_L : L →+* K) {n : ℕ} (ρ_L : G →* GL (Fin n) L) :
    (matrixToLinRep (scalarExtendGLRep i_L ρ_L)).IsSemisimpleRepresentation ↔
      (matrixToLinRep ρ_L).IsSemisimpleRepresentation := by
  let _ : Algebra L K := i_L.toAlgebra
  rw [← (baseChangeMatrixToLinEquiv i_L ρ_L).isSemisimpleRepresentation_iff]
  exact ⟨Representation.isSemisimpleRepresentation_of_baseChange (matrixToLinRep ρ_L),
    fun h ↦ h.baseChange⟩

end UnramifiedSatakeAndSemisimple
section PolarizedPairingAndSatake
/-- Matrix polarization predicate $\rho(g)^T P \rho(\tau g) = \mu(g) P$ for `P : GL (Fin n) K`. -/
@[expose] def IsMatrixPolarized {G K : Type*} [Group G] [Field K] {n : ℕ}
    (τ : G →* G) (μ : G →* Kˣ) (ρ : G →* GL (Fin n) K) (P : GL (Fin n) K) : Prop :=
  ∀ g : G,
    (ρ g : Matrix (Fin n) (Fin n) K)ᵀ * (P : Matrix (Fin n) (Fin n) K) *
      (ρ (τ g) : Matrix (Fin n) (Fin n) K) =
    (μ g : K) • (P : Matrix (Fin n) (Fin n) K)
/-- Definitional expansion of `PaperLib.IsMatrixPolarized`. -/
theorem isMatrixPolarized_def {G K : Type*} [Group G] [Field K] {n : ℕ}
    (τ : G →* G) (μ : G →* Kˣ) (ρ : G →* GL (Fin n) K) (P : GL (Fin n) K) :
    IsMatrixPolarized τ μ ρ P ↔
      ∀ g : G,
        (ρ g : Matrix (Fin n) (Fin n) K)ᵀ * (P : Matrix (Fin n) (Fin n) K) *
          (ρ (τ g) : Matrix (Fin n) (Fin n) K) =
        (μ g : K) • (P : Matrix (Fin n) (Fin n) K) := Iff.rfl
/-- Equivalence between $\rho(g)^T P \rho(\tau g) = \mu(g) P$ and $P \rho(\tau g) P^{-1} =
\mu(g) (\rho(g)^{-1})^T$. -/
theorem isMatrixPolarized_iff_conj_dual {G K : Type*} [Group G] [Field K] {n : ℕ}
    (τ : G →* G) (μ : G →* Kˣ) (ρ : G →* GL (Fin n) K) (P : GL (Fin n) K) :
    IsMatrixPolarized τ μ ρ P ↔
      ∀ g : G,
        (P : Matrix (Fin n) (Fin n) K) * (ρ (τ g) : Matrix (Fin n) (Fin n) K) *
          ((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        (μ g : K) • (((ρ g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := by
  refine ⟨fun hP g ↦ ?_, fun hconj g ↦ ?_⟩
  · have hinvT : ((ρ g)⁻¹).valᵀ * (ρ g).valᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    have hmul := congrArg (fun M ↦ ((ρ g)⁻¹).valᵀ * M * (P⁻¹).val) (hP g)
    have hlhs : ((ρ g)⁻¹).valᵀ * ((ρ g).valᵀ * P.val * (ρ (τ g)).val) * (P⁻¹).val =
        P.val * (ρ (τ g)).val * (P⁻¹).val := by
      rw [← Matrix.mul_assoc (((ρ g)⁻¹).valᵀ), ← Matrix.mul_assoc (((ρ g)⁻¹).valᵀ), hinvT,
        Matrix.one_mul]
    have hrhs : ((ρ g)⁻¹).valᵀ * ((μ g : K) • P.val) * (P⁻¹).val =
        (μ g : K) • ((ρ g)⁻¹).valᵀ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    exact hlhs ▸ hrhs ▸ hmul
  · have hinvT : (ρ g).valᵀ * ((ρ g)⁻¹).valᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    have hmul := congrArg (fun M ↦ (ρ g).valᵀ * M * P.val) (hconj g)
    have hlhs : (ρ g).valᵀ * (P.val * (ρ (τ g)).val * (P⁻¹).val) * P.val =
        (ρ g).valᵀ * P.val * (ρ (τ g)).val := by
      simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    have hrhs : (ρ g).valᵀ * ((μ g : K) • ((ρ g)⁻¹).valᵀ) * P.val = (μ g : K) • P.val := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hinvT, Matrix.one_mul]
    exact hlhs ▸ hrhs ▸ hmul

/-- Construction of `PolarizedBilinForm τ μ (matrixToLinRep ρ)` from `IsMatrixPolarized τ μ ρ P`. -/
def polarizedBilinFormOfMatrix {G K : Type*} [Group G] [Field K] {n : ℕ}
    {τ : G →* G} {μ : G →* Kˣ} {ρ : G →* GL (Fin n) K}
    (P : GL (Fin n) K) (hP : IsMatrixPolarized τ μ ρ P) :
    PolarizedBilinForm τ μ (matrixToLinRep ρ) where
  form := Matrix.toBilin' (P : Matrix (Fin n) (Fin n) K)
  separatingLeft v hv := by
    ext i
    have hw := hv (((P⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single i (1 : K))
    rwa [Matrix.toBilin'_apply', Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec,
      dotProduct_single, mul_one] at hw
  conj_equivariant g v w := by
    have hcomp := Matrix.toBilin'_comp (P : Matrix (Fin n) (Fin n) K)
      (ρ g : Matrix (Fin n) (Fin n) K) (ρ (τ g) : Matrix (Fin n) (Fin n) K)
    have heval := LinearMap.congr_fun (LinearMap.congr_fun hcomp v) w
    change Matrix.toBilin' (P : Matrix (Fin n) (Fin n) K) (matrixToLinRep ρ g v)
      (matrixToLinRep ρ (τ g) w) =
      Matrix.toBilin' ((ρ g : Matrix (Fin n) (Fin n) K)ᵀ * (P : Matrix (Fin n) (Fin n) K) *
        (ρ (τ g) : Matrix (Fin n) (Fin n) K)) v w at heval
    rw [heval, hP g, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Extraction of `P : GL (Fin n) K` satisfying `IsMatrixPolarized τ μ ρ P` from a
`PolarizedBilinForm`. -/
theorem exists_isMatrixPolarized_of_polarizedBilinForm {G K : Type*} [Group G] [Field K] {n : ℕ}
    {τ : G →* G} {μ : G →* Kˣ} {ρ : G →* GL (Fin n) K}
    (B : PolarizedBilinForm τ μ (matrixToLinRep ρ)) :
    ∃ P : GL (Fin n) K,
      (P : Matrix (Fin n) (Fin n) K) = LinearMap.BilinForm.toMatrix' B.form ∧
        IsMatrixPolarized τ μ ρ P := by
  let M : Matrix (Fin n) (Fin n) K := LinearMap.BilinForm.toMatrix' B.form
  have hBM : Matrix.toBilin' M = B.form := Matrix.toBilin'_toMatrix' B.form
  let f : (Fin n → K) →ₗ[K] (Fin n → K) := Matrix.toLin' Mᵀ
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    refine B.separatingLeft v fun w ↦ ?_
    have hvm : M.vecMul v = 0 := by rw [← Matrix.mulVec_transpose]; exact hv
    rw [← hBM, Matrix.toBilin'_apply', Matrix.dotProduct_mulVec, hvm, zero_dotProduct]
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofBijective f ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let N : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' e.symm.toLinearMap
  have hMtN : Mᵀ * N = 1 := by
    have hcomp : f.comp e.symm.toLinearMap = LinearMap.id := LinearMap.ext e.apply_symm_apply
    rw [← LinearMap.toMatrix'_toLin' Mᵀ, ← LinearMap.toMatrix'_comp, hcomp, LinearMap.toMatrix'_id]
  have hNMt : N * Mᵀ = 1 := by
    have hcomp : e.symm.toLinearMap.comp f = LinearMap.id := LinearMap.ext e.symm_apply_apply
    rw [← LinearMap.toMatrix'_toLin' Mᵀ, ← LinearMap.toMatrix'_comp, hcomp, LinearMap.toMatrix'_id]
  let P : GL (Fin n) K :=
    ⟨M, Nᵀ,
      by rw [← Matrix.transpose_transpose M, ← Matrix.transpose_mul, hNMt, Matrix.transpose_one],
      by rw [← Matrix.transpose_transpose M, ← Matrix.transpose_mul, hMtN, Matrix.transpose_one]⟩
  refine ⟨P, rfl, fun g ↦ ?_⟩
  apply Matrix.toBilin'.injective
  rw [← Matrix.toBilin'_comp, hBM, map_smul, hBM]
  refine LinearMap.BilinForm.ext_iff.mpr fun v w ↦ ?_
  simpa using B.conj_equivariant g v w

/-- **Three-Way Matrix / Poincaré Bilinear / Contragredient Polarization Equivalence**. -/
theorem polarized_matrix_bilin_equiv_iff {G K : Type*} [Group G] [Field K] {n : ℕ}
    (τ : G →* G) (μ : G →* Kˣ) (ρ : G →* GL (Fin n) K) :
    ((∃ P : GL (Fin n) K, IsMatrixPolarized τ μ ρ P) ↔
        Nonempty (PolarizedBilinForm τ μ (matrixToLinRep ρ))) ∧
      (Nonempty (PolarizedBilinForm τ μ (matrixToLinRep ρ)) ↔
        Nonempty ((matrixToLinRep (ρ.comp τ)).Equiv
          (Representation.charTwist μ (matrixToLinRep ρ).dual))) ∧
      ((∃ P : GL (Fin n) K, IsMatrixPolarized τ μ ρ P) ↔
        Nonempty ((matrixToLinRep (ρ.comp τ)).Equiv
          (Representation.charTwist μ (matrixToLinRep ρ).dual))) := by
  have h12 : (∃ P : GL (Fin n) K, IsMatrixPolarized τ μ ρ P) ↔
      Nonempty (PolarizedBilinForm τ μ (matrixToLinRep ρ)) :=
    ⟨fun ⟨P, hP⟩ ↦ ⟨polarizedBilinFormOfMatrix P hP⟩,
     fun ⟨B⟩ ↦ let ⟨P, _, hP⟩ := exists_isMatrixPolarized_of_polarizedBilinForm B; ⟨P, hP⟩⟩
  have hlhs : matrixToLinRep (ρ.comp τ) = conjAction τ (matrixToLinRep ρ) := by ext; rfl
  have hrhs : Representation.charTwist μ (matrixToLinRep ρ).dual =
      charScaledDual μ (matrixToLinRep ρ) := by
    ext g f v; rw [Representation.charTwist_apply, charScaledDual_apply]
  have h23 : Nonempty (PolarizedBilinForm τ μ (matrixToLinRep ρ)) ↔
      Nonempty ((matrixToLinRep (ρ.comp τ)).Equiv
        (Representation.charTwist μ (matrixToLinRep ρ).dual)) := by
    rw [hlhs, hrhs]; exact ⟨fun ⟨B⟩ ↦ ⟨B.toPolarizedEquiv⟩, fun ⟨e⟩ ↦ ⟨ofPolarizedEquiv e⟩⟩
  exact ⟨h12, h23, h12.trans h23⟩
/-- **Functorial Scalar Extension of Matrix Polarizations** along `i_L : L →+* K`. -/
theorem isMatrixPolarized_scalarExtend {G L K : Type*} [Group G] [Field L] [Field K]
    (i_L : L →+* K) {n : ℕ} {τ : G →* G} {μ_L : G →* Lˣ} {ρ_L : G →* GL (Fin n) L}
    {P_L : GL (Fin n) L} (hP_L : IsMatrixPolarized τ μ_L ρ_L P_L) :
    IsMatrixPolarized τ ((Units.map i_L.toMonoidHom).comp μ_L) (scalarExtendGLRep i_L ρ_L)
      (Matrix.GeneralLinearGroup.map i_L P_L) := by
  intro g; ext i j
  have hmap := congrArg (fun M : Matrix (Fin n) (Fin n) L ↦ i_L (M i j)) (hP_L g)
  have hPmap : ((Matrix.GeneralLinearGroup.map i_L P_L : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = (P_L : Matrix (Fin n) (Fin n) L).map i_L := by ext r c; simp
  have hmul :
      ((scalarExtendGLRep i_L ρ_L g : Matrix (Fin n) (Fin n) K)ᵀ *
        (Matrix.GeneralLinearGroup.map i_L P_L : Matrix (Fin n) (Fin n) K) *
        (scalarExtendGLRep i_L ρ_L (τ g) : Matrix (Fin n) (Fin n) K)) =
      (((ρ_L g : Matrix (Fin n) (Fin n) L)ᵀ * (P_L : Matrix (Fin n) (Fin n) L) *
        (ρ_L (τ g) : Matrix (Fin n) (Fin n) L)).map i_L) := by
    rw [coe_scalarExtendGLRep_map, coe_scalarExtendGLRep_map, hPmap, ← Matrix.transpose_map,
      ← i_L.mapMatrix_apply, ← i_L.mapMatrix_apply, ← i_L.mapMatrix_apply, ← map_mul, ← map_mul,
      i_L.mapMatrix_apply]
  rw [hmul, Matrix.map_apply, hmap]; simp [Matrix.smul_apply]
/-- **Tate-Twisted Conjugate-Self-Dual Polarization Transport from `L / ℚ_[ℓ]` to
`PadicAlgCl ℓ`**. -/
theorem polarized_tateTwist_scalarExtend_of_model {E L : Type*} [Field E] [NumberField E]
    [IsCMField E] [Field L] (ℓ : ℕ) [Fact ℓ.Prime] [Algebra ℤ_[ℓ] L] [Algebra ℚ_[ℓ] L]
    [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] L] {n : ℕ} (m : ℤ)
    (i_L : L →+* PadicAlgCl ℓ)
    (hi_alg : ∀ c : ℚ_[ℓ], i_L (algebraMap ℚ_[ℓ] L c) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c)
    {ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L}
    (hpol_L : Nonempty ((matrixToLinRep (ρ_L.comp
        (TauCeti.absoluteGaloisGroupMapEquiv
          (IsCMField.complexConj E).toRingEquiv).toMonoidHom)).Equiv
      (Representation.tateTwist ℓ m (matrixToLinRep ρ_L).dual))) :
    let cmHom := (TauCeti.absoluteGaloisGroupMapEquiv
      (IsCMField.complexConj E).toRingEquiv).toMonoidHom
    (∃ P : GL (Fin n) (PadicAlgCl ℓ),
      IsMatrixPolarized cmHom (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m)
        (scalarExtendGLRep i_L ρ_L) P) ∧
    Nonempty ((matrixToLinRep ((scalarExtendGLRep i_L ρ_L).comp cmHom)).Equiv
      (Representation.tateTwist ℓ m (matrixToLinRep (scalarExtendGLRep i_L ρ_L)).dual)) := by
  intro cmHom
  rw [Representation.tateTwist_def] at hpol_L
  obtain ⟨P_L, hP_L⟩ := (polarized_matrix_bilin_equiv_iff cmHom
    (TauCeti.cyclotomicCharacterPow ℓ E L m) ρ_L).2.2.mpr hpol_L
  have hP := isMatrixPolarized_scalarExtend i_L hP_L
  have hcyc : (Units.map i_L.toMonoidHom).comp (TauCeti.cyclotomicCharacterPow ℓ E L m) =
      TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m := by
    ext σ
    change i_L (TauCeti.cyclotomicCharacterPow ℓ E L m σ : L) =
      (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m σ : PadicAlgCl ℓ)
    rw [TauCeti.coe_cyclotomicCharacterPow_apply, TauCeti.coe_cyclotomicCharacterPow_apply,
      IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] L, hi_alg,
      ← IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
  rw [hcyc] at hP
  have hex : ∃ P : GL (Fin n) (PadicAlgCl ℓ),
      IsMatrixPolarized cmHom (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m)
        (scalarExtendGLRep i_L ρ_L) P := ⟨Matrix.GeneralLinearGroup.map i_L P_L, hP⟩
  refine ⟨hex, ?_⟩; rw [Representation.tateTwist_def]
  exact (polarized_matrix_bilin_equiv_iff cmHom
    (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) m)
    (scalarExtendGLRep i_L ρ_L)).2.2.mp hex
section CMSatakePolarization
/-- Conjugate finite place $w^c$ of a CM number field `E`. -/
def cmConjPrime (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 E) where
  asIdeal := w.asIdeal.comap (IsCMField.ringOfIntegersComplexConj E).toRingEquiv.toRingHom
  isPrime := w.isPrime.comap _
  ne_bot h := w.ne_bot <| Ideal.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := (IsCMField.ringOfIntegersComplexConj E).surjective x
    have hy : y ∈ w.asIdeal.comap
        (IsCMField.ringOfIntegersComplexConj E).toRingEquiv.toRingHom ↔ y = 0 := by
      rw [h, Ideal.mem_bot]
    simpa [Ideal.mem_comap] using hy
/-- Membership in `(cmConjPrime E w).asIdeal` via `IsCMField.ringOfIntegersComplexConj E`. -/
@[simp, grind =]
theorem mem_asIdeal_cmConjPrime_iff {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (x : 𝓞 E) :
    x ∈ (cmConjPrime E w).asIdeal ↔ IsCMField.ringOfIntegersComplexConj E x ∈ w.asIdeal := Iff.rfl
/-- `PaperLib.cmConjPrime E` is an involution (`(w^c)^c = w`). -/
@[simp, grind =]
theorem cmConjPrime_cmConjPrime {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) : cmConjPrime E (cmConjPrime E w) = w := by
  have hconj_inv : ∀ z : E, IsCMField.complexConj E (IsCMField.complexConj E z) = z := fun z ↦ by
    let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty (E →+* ℂ))
    apply φ.injective
    rw [IsCMField.complexEmbedding_complexConj, IsCMField.complexEmbedding_complexConj, conj_conj]
  ext x
  have hx : IsCMField.ringOfIntegersComplexConj E (IsCMField.ringOfIntegersComplexConj E x) = x :=
    Subtype.ext (hconj_inv (x : E))
  rw [mem_asIdeal_cmConjPrime_iff, mem_asIdeal_cmConjPrime_iff, hx]
/-- Norm invariance `Ideal.absNorm (cmConjPrime E w).asIdeal = Ideal.absNorm w.asIdeal`. -/
@[simp, grind =]
theorem absNorm_cmConjPrime {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) :
    Ideal.absNorm (cmConjPrime E w).asIdeal = Ideal.absNorm w.asIdeal := by
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  let eO := (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
  have hcomap : (cmConjPrime E w).asIdeal = w.asIdeal.comap (eO : 𝓞 E →+* 𝓞 E) := rfl
  exact Nat.card_congr (Ideal.quotientEquiv (cmConjPrime E w).asIdeal w.asIdeal eO
    (hcomap ▸
      (Ideal.map_comap_of_surjective (eO : 𝓞 E →+* 𝓞 E) eO.surjective w.asIdeal).symm)).toEquiv

private lemma natCast_mem_cmConjPrime_iff {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (m : ℕ) :
    (m : 𝓞 E) ∈ (cmConjPrime E w).asIdeal ↔ (m : 𝓞 E) ∈ w.asIdeal := by
  rw [mem_asIdeal_cmConjPrime_iff, map_natCast]
private lemma eq_of_pow_prime_pow_eq_one_of_sub_mem {E : Type*} [Field E] {ℓ : ℕ} [Fact ℓ.Prime]
    {w : HeightOneSpectrum (𝓞 E)} (hℓw : (ℓ : 𝓞 E) ∉ w.asIdeal)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.LiesOver w.asIdeal] {k : ℕ}
    {x y : 𝓞 (AlgebraicClosure E)} (hx : x ^ ℓ ^ k = 1) (hy : y ^ ℓ ^ k = 1)
    (hxy : x - y ∈ Q) : x = y := by
  by_cases hk : k = 0
  · subst hk; rw [pow_zero, pow_one] at hx hy; exact hx.trans hy.symm
  have hℓ_pos : 0 < ℓ ^ k := pow_pos (Fact.out : ℓ.Prime).pos k
  let z : 𝓞 (AlgebraicClosure E) := x * y ^ (ℓ ^ k - 1)
  have hzy : z * y = x := by
    dsimp only [z]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hℓ_pos, hy, mul_one]
  have hz_pow : z ^ ℓ ^ k = 1 := by
    dsimp only [z]; rw [mul_pow, hx, one_mul, ← pow_mul, mul_comm, pow_mul, hy, one_pow]
  have hz_mod : z - 1 ∈ Q := by
    have h1 : z - 1 = (x - y) * y ^ (ℓ ^ k - 1) := by
      dsimp only [z]; rw [sub_mul, ← pow_succ', Nat.sub_add_cancel hℓ_pos, hy]
    exact h1 ▸ Q.mul_mem_right _ hxy
  rcases (by simpa [hz_pow] using geom_sum_mul z (ℓ ^ k) :
      (∑ i ∈ Finset.range (ℓ ^ k), z ^ i) = 0 ∨ z - 1 = 0) with hsum | hz1
  · exfalso
    have hq_z : Ideal.Quotient.mk Q z = 1 := Ideal.Quotient.eq.mpr (by simpa using hz_mod)
    have hq_sum : Ideal.Quotient.mk Q (∑ i ∈ Finset.range (ℓ ^ k), z ^ i) = (ℓ ^ k : _) := by
      simp [map_sum, map_pow, hq_z]
    rw [hsum, map_zero] at hq_sum
    have hmemE : ((ℓ ^ k : ℕ) : 𝓞 E) ∈ Q.under (𝓞 E) := by
      rw [Ideal.mem_under, map_natCast]; exact Ideal.Quotient.eq_zero_iff_mem.mp hq_sum.symm
    rw [← Ideal.LiesOver.over (P := Q) (p := w.asIdeal), Nat.cast_pow] at hmemE
    exact hℓw (w.isPrime.mem_of_pow_mem k hmemE)
  · rw [← hzy, sub_eq_zero.mp hz1, one_mul]
private lemma coe_cyclotomicCharacterPow_of_isArithFrobAt_aux {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (A : Type*) [Field A] [Algebra ℤ_[ℓ] A] (m : ℤ)
    {w : HeightOneSpectrum (𝓞 E)} (hℓw : (ℓ : 𝓞 E) ∉ w.asIdeal)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.LiesOver w.asIdeal] {σ : Field.absoluteGaloisGroup E}
    (hσ : IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q) :
    (TauCeti.cyclotomicCharacterPow ℓ E A m σ : A) = (Ideal.absNorm w.asIdeal : A) ^ m := by
  let σ' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ
  change IsArithFrobAt (𝓞 E) σ' Q at hσ
  have hcard : Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) = Ideal.absNorm w.asIdeal := by
    rw [← Ideal.LiesOver.over (P := Q) (p := w.asIdeal), Ideal.absNorm_eq_natCard]
  have hloc :
      (TauCeti.localCyclotomicCharacter ℓ E σ : ℤ_[ℓ]) = (Ideal.absNorm w.asIdeal : ℤ_[ℓ]) := by
    rw [TauCeti.localCyclotomicCharacter_apply]
    refine TauCeti.coe_cyclotomicCharacter_eq_natCast ℓ fun k t ht ↦ ?_
    have hm_ne : ℓ ^ k ≠ 0 := pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero
    let tO : 𝓞 (AlgebraicClosure E) :=
      ⟨t, ⟨Polynomial.X ^ (ℓ ^ k) - 1, Polynomial.monic_X_pow_sub_C 1 hm_ne, by simp [ht]⟩⟩
    have htO_one : tO ^ ℓ ^ k = 1 := Subtype.ext ht
    have htO_pow : (tO ^ Ideal.absNorm w.asIdeal) ^ ℓ ^ k = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, htO_one, one_pow]
    have hσtO_pow : (σ' • tO) ^ ℓ ^ k = 1 := by
      ext; rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
        NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow, map_one,
        NumberField.algebraMap_smul_eq_apply]
      change (σ' t) ^ ℓ ^ k = 1; rw [← map_pow, ht, map_one]
    have hmem : σ' • tO - tO ^ Ideal.absNorm w.asIdeal ∈ Q := by
      have h := hσ tO; rwa [MulSemiringAction.toAlgHom_apply, hcard] at h
    have heq := congrArg (algebraMap (𝓞 (AlgebraicClosure E)) (AlgebraicClosure E))
      (eq_of_pow_prime_pow_eq_one_of_sub_mem hℓw Q hσtO_pow htO_pow hmem)
    rwa [NumberField.algebraMap_smul_eq_apply, map_pow] at heq
  have hbase : algebraMap ℤ_[ℓ] A (TauCeti.localCyclotomicCharacter ℓ E σ : ℤ_[ℓ]) =
      (Ideal.absNorm w.asIdeal : A) := by rw [hloc, map_natCast]
  let u : Aˣ := Units.map (algebraMap ℤ_[ℓ] A).toMonoidHom (TauCeti.localCyclotomicCharacter ℓ E σ)
  have hpow : TauCeti.cyclotomicCharacterPow ℓ E A m σ = u ^ m := by
    rw [TauCeti.cyclotomicCharacterPow_apply, map_zpow]
  rw [hpow, Units.val_zpow_eq_zpow_val]; exact congrArg (· ^ m) hbase
private lemma exists_liesOver_comap_isArithFrobAt_map_aux {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (eO : 𝓞 K ≃+* 𝓞 L) (heO : ∀ x : 𝓞 K, (eO x : L) = e (x : K))
    (pL : Ideal (𝓞 L)) (Q : Ideal (𝓞 (AlgebraicClosure L))) [Q.IsPrime] [Q.LiesOver pL]
    {σ : Field.absoluteGaloisGroup L}
    (hσ : IsArithFrobAt (M := AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) (𝓞 L) σ Q) :
    ∃ Qc : Ideal (𝓞 (AlgebraicClosure K)), Qc.IsPrime ∧ Qc.LiesOver (pL.comap eO.toRingHom) ∧
      IsArithFrobAt (M := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (𝓞 K)
        (Field.absoluteGaloisGroup.map e.toRingHom σ) Qc := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  let liftAlg : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := liftAlg.toAlgebra
  let φO : 𝓞 (AlgebraicClosure K) →+* 𝓞 (AlgebraicClosure L) :=
    NumberField.RingOfIntegers.mapRingHom (algebraMap (AlgebraicClosure K) (AlgebraicClosure L))
  let Qc : Ideal (𝓞 (AlgebraicClosure K)) := Q.comap φO
  have hmap_base : ∀ x : 𝓞 K, φO (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) x) =
      algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) (eO x) := fun x ↦ by
    ext; change algebraMap (AlgebraicClosure K) (AlgebraicClosure L)
        (algebraMap K (AlgebraicClosure K) (x : K)) =
      algebraMap L (AlgebraicClosure L) (eO x : L)
    rw [heO x]; exact (IsScalarTower.algebraMap_apply K (AlgebraicClosure K)
      (AlgebraicClosure L) (x : K)).symm.trans
      (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) (x : K))
  have hQc_under_Q : Qc.under (𝓞 K) = (Q.under (𝓞 L)).comap (eO : 𝓞 K →+* 𝓞 L) := by
    ext x; rw [Ideal.mem_under, Ideal.mem_comap, hmap_base x, ← Ideal.mem_under, Ideal.mem_comap]
    rfl
  have hQc_under : Qc.under (𝓞 K) = pL.comap eO.toRingHom := by
    rw [hQc_under_Q, ← Ideal.LiesOver.over (P := Q) (p := pL)]; rfl
  have hcard : Nat.card (𝓞 K ⧸ Qc.under (𝓞 K)) = Nat.card (𝓞 L ⧸ Q.under (𝓞 L)) :=
    Nat.card_congr (Ideal.quotientEquiv (Qc.under (𝓞 K)) (Q.under (𝓞 L)) eO
      (hQc_under_Q ▸
        (Ideal.map_comap_of_surjective (eO : 𝓞 K →+* 𝓞 L) eO.surjective _).symm)).toEquiv
  let σL : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L := σ
  change IsArithFrobAt (𝓞 L) σL Q at hσ
  let σK : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
    Field.absoluteGaloisGroup.mapOfAlgebra K L σ
  have hfrobK : IsArithFrobAt (𝓞 K) σK Qc := fun y ↦ by
    rw [MulSemiringAction.toAlgHom_apply, Ideal.mem_comap, map_sub, map_pow, hcard]
    have hsmul : φO (σK • y) = σL • φO y :=
      Subtype.ext (TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes K L σ (y : AlgebraicClosure K))
    rw [hsmul]; exact hσ (φO y)
  exact ⟨Qc, Q.comap_isPrime φO, ⟨hQc_under.symm⟩, hfrobK⟩
private lemma exists_liesOver_cmConjPrime_isArithFrobAt_aux {E : Type*} [Field E] [NumberField E]
    [IsCMField E] (w : HeightOneSpectrum (𝓞 E))
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal]
    {σ : Field.absoluteGaloisGroup E}
    (hσ : IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q) :
    ∃ Qc : Ideal (𝓞 (AlgebraicClosure E)), Qc.IsPrime ∧ Qc.LiesOver (cmConjPrime E w).asIdeal ∧
      IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E)
        (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv σ) Qc := by
  rw [TauCeti.absoluteGaloisGroupMapEquiv_apply]
  exact exists_liesOver_comap_isArithFrobAt_map_aux
    (IsCMField.complexConj E).toRingEquiv (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
    (fun _ ↦ rfl) w.asIdeal Q hσ
/-- Contragredient-twist Euler polynomial operator $(P_n^{-1} \cdot \mathrm{reflect}_n(P))(c X)$. -/
@[expose] def dualEulerPoly {F : Type*} [Field F] (n : ℕ) (c : F) (P : F[X]) : F[X] :=
  (C (P.coeff n)⁻¹ * P.reflect n).comp (C c * X)
/-- Definitional expansion of `PaperLib.dualEulerPoly`. -/
theorem dualEulerPoly_def {F : Type*} [Field F] (n : ℕ) (c : F) (P : F[X]) :
    dualEulerPoly n c P = (C (P.coeff n)⁻¹ * P.reflect n).comp (C c * X) := rfl
private lemma map_dualEulerPoly_aux {F F' : Type*} [Field F] [Field F'] (φ : F →+* F') (n : ℕ)
    (c : F) (P : F[X]) : (dualEulerPoly n c P).map φ = dualEulerPoly n (φ c) (P.map φ) := by
  have hrefl : (P.reflect n).map φ = (P.map φ).reflect n := by ext k; simp [coeff_reflect]
  rw [dualEulerPoly_def, dualEulerPoly_def, Polynomial.map_comp, Polynomial.map_mul, map_C,
    map_inv₀, coeff_map, hrefl, Polynomial.map_mul, map_C, map_X]
private lemma inv_charpolyRev_eq_reflect_aux {F : Type*} [Field F] {n : ℕ} (g : GL (Fin n) F) :
    (g⁻¹).val.charpolyRev = C (g.val.charpolyRev.coeff n)⁻¹ * g.val.charpolyRev.reflect n := by
  let gX : GL (Fin n) F[X] := Matrix.GeneralLinearGroup.map C g
  have hprod : gX.val * (1 - (X : F[X]) • (gX⁻¹).val) = gX.val - (X : F[X]) • 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Units.mul_inv]
  have hdet := congrArg Matrix.det hprod; rw [Matrix.det_mul] at hdet
  have hdet_gX : gX.val.det = C g.val.det := (RingHom.map_det C g.val).symm
  have hrhs : (gX.val - (X : F[X]) • (1 : Matrix (Fin n) (Fin n) F[X])).det =
      (-1 : F[X]) ^ n * g.val.charpoly := by
    have hneg : gX.val - (X : F[X]) • (1 : Matrix (Fin n) (Fin n) F[X]) =
        -(Matrix.scalar (Fin n) X - g.val.map C) := by
      ext i j; by_cases hij : i = j <;> simp [gX, hij]
    rw [hneg, Matrix.det_neg, Fintype.card_fin]; rfl
  have hinv_rev : (1 - (X : F[X]) • (gX⁻¹).val).det = (g⁻¹).val.charpolyRev := rfl
  rw [hdet_gX, hinv_rev, hrhs] at hdet
  have hcard := Matrix.coeff_charpolyRev_card g.val; rw [Fintype.card_fin] at hcard
  have hcoeff_mul :
      C (g.val.charpolyRev.coeff n) * (g⁻¹).val.charpolyRev = g.val.charpolyRev.reflect n := by
    rw [hcard, map_mul, map_pow, map_neg, map_one, mul_assoc, hdet, ← mul_assoc, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_mul, reflect_charpolyRev_matrix]
  have hc_ne : g.val.charpolyRev.coeff n ≠ 0 := by
    rw [hcard]; exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
      ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
  have hmul := congrArg (fun Q : F[X] ↦ C (g.val.charpolyRev.coeff n)⁻¹ * Q) hcoeff_mul
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at hmul

private lemma projectiveCharpolyRev_charTwist_dual_aux {G F : Type*} [Group G] [Field F] {n : ℕ}
    (μ : G →* Fˣ) (ρ : G →* GL (Fin n) F) (g : G) :
    ((Representation.charTwist μ (matrixToLinRep ρ).dual) g).projectiveCharpolyRev =
      dualEulerPoly n (μ g : F) ((matrixToLinRep ρ g).projectiveCharpolyRev) := by
  let b := Pi.basisFun F (Fin n)
  have hbase_g := (projectiveCharpolyRev_matrixToLinRep_bridge ρ g).1
  have hmat : LinearMap.toMatrix b.dualBasis b.dualBasis
      ((Representation.charTwist μ (matrixToLinRep ρ).dual) g) = (μ g : F) • ((ρ g)⁻¹).valᵀ := by
    refine Matrix.ext fun i j ↦ ?_
    rw [LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr, Module.Basis.coe_dualBasis,
      Representation.charTwist_apply_apply, LinearMap.smul_apply, Representation.dual_apply,
      Module.Dual.transpose_apply, LinearMap.comp_apply, Module.Basis.coord_apply,
      Pi.basisFun_repr, Pi.basisFun_apply, matrixToLinRep_apply, map_inv, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.smul_apply, Matrix.transpose_apply]
  have hsmul : ((μ g : F) • ((ρ g)⁻¹).valᵀ).charpolyRev =
      (((ρ g)⁻¹).valᵀ).charpolyRev.comp (C (μ g : F) * X) := by
    let M := ((ρ g)⁻¹).valᵀ
    have hdet := (Polynomial.eval₂RingHom C (C (μ g : F) * X)).map_det (1 - (X : F[X]) • M.map C)
    change M.charpolyRev.comp (C (μ g : F) * X) =
      ((1 - (X : F[X]) • M.map C).map (Polynomial.eval₂RingHom C (C (μ g : F) * X))).det at hdet
    rw [hdet, Matrix.charpolyRev]; congr 1; refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul, coe_eval₂RingHom, eval₂_sub, eval₂_one, eval₂_mul, eval₂_X,
        eval₂_C, map_mul]; ring
    · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, zero_sub, coe_eval₂RingHom, eval₂_neg, eval₂_mul, eval₂_X, eval₂_C, map_mul]
      ring
  rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev b.dualBasis, hmat, hsmul,
    Matrix.charpolyRev_transpose, inv_charpolyRev_eq_reflect_aux, hbase_g, dualEulerPoly_def]
private lemma dualEulerPoly_unramifiedSatakeInvPoly_aux {E : Type*} [Field E] [NumberField E]
    {n : ℕ} (w : HeightOneSpectrum (𝓞 E)) (αw : Fin n → ℂˣ) :
    dualEulerPoly n ((Ideal.absNorm w.asIdeal : ℂ) ^ ((n : ℤ) - 1))
        (unramifiedSatakeInvPoly (fun j : Fin n ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (αw j : ℂ))) =
      unramifiedSatakeInvPoly (fun j : Fin n ↦
        ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) *
          (((αw j)⁻¹ : ℂˣ) : ℂ)) := by
  have hN_pos : (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot))
  let qHalfR : ℝ := (Ideal.absNorm w.asIdeal : ℝ) ^ (((n : ℝ) - 1) / 2)
  have hqHalf_eq : ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) =
      (qHalfR : ℂ) := by
    have hcast : (Ideal.absNorm w.asIdeal : ℂ) = ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) := by norm_cast
    exact (congrArg (fun z : ℂ ↦ z ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) hcast).trans
      (Complex.ofReal_cpow hN_pos.le (((n : ℝ) - 1) / 2)).symm
  let qHalfU : ℂˣ :=
    Units.mk0 (qHalfR : ℂ) (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne')
  let β : Fin n → ℂˣ := fun j ↦ qHalfU * αw j
  let D : GL (Fin n) ℂ := diagonalGL β
  have hDinv_rev : (D⁻¹).val.charpolyRev =
      unramifiedSatakeInvPoly (fun j : Fin n ↦ (((β j)⁻¹ : ℂˣ) : ℂ)) := by
    have h1 : D * diagonalGL (fun j ↦ (β j)⁻¹) = 1 := by
      apply Units.ext; ext i j; by_cases hij : i = j <;> simp [D, coe_diagonalGL, hij]
    rw [(congrArg Units.val (mul_eq_one_iff_inv_eq.mp h1)).trans (coe_diagonalGL _),
      Matrix.charpolyRev_diagonal, unramifiedSatakeInvPoly_def]
  have hlhs_poly : unramifiedSatakeInvPoly (fun j : Fin n ↦
      ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (αw j : ℂ)) =
      D.val.charpolyRev := by
    rw [coe_diagonalGL, Matrix.charpolyRev_diagonal, unramifiedSatakeInvPoly_def]
    congr 1; funext j; rw [hqHalf_eq]; simp [β, qHalfU]
  rw [hlhs_poly, dualEulerPoly_def, ← inv_charpolyRev_eq_reflect_aux D, hDinv_rev,
    unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp]
  have hsq : (Ideal.absNorm w.asIdeal : ℝ) ^ ((n : ℤ) - 1) * qHalfR⁻¹ = qHalfR := by
    dsimp only [qHalfR]; rw [← Real.rpow_intCast, ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
    congr 1; push_cast; ring
  have hsqC :
      ((Ideal.absNorm w.asIdeal : ℂ) ^ ((n : ℤ) - 1)) * ((qHalfR : ℂ)⁻¹) = (qHalfR : ℂ) := by
    have hcast : (Ideal.absNorm w.asIdeal : ℂ) = ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) := by norm_cast
    rw [hcast, ← Complex.ofReal_zpow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hsq]
  have hβ_inv : (((β j)⁻¹ : ℂˣ) : ℂ) = (qHalfR : ℂ)⁻¹ * (((αw j)⁻¹ : ℂˣ) : ℂ) := by
    simp [β, qHalfU, mul_comm]
  rw [hβ_inv, hqHalf_eq, ← mul_assoc, ← map_mul]
  refine congrArg (1 - ·) (congrArg (· * X) (congrArg C ?_))
  calc
    (qHalfR : ℂ)⁻¹ * (((αw j)⁻¹ : ℂˣ) : ℂ) * ((Ideal.absNorm w.asIdeal : ℂ) ^ ((n : ℤ) - 1))
      = (((Ideal.absNorm w.asIdeal : ℂ) ^ ((n : ℤ) - 1)) * (qHalfR : ℂ)⁻¹) *
          (((αw j)⁻¹ : ℂˣ) : ℂ) := by ring
    _ = (qHalfR : ℂ) * (((αw j)⁻¹ : ℂˣ) : ℂ) := by rw [hsqC]
private lemma unramifiedSatakeInvPoly_scale_inj_aux {n : ℕ} {q : ℂ} (hq : q ≠ 0)
    (α₁ α₂ : Fin n → ℂ) :
    unramifiedSatakeInvPoly (fun j ↦ q * α₁ j) = unramifiedSatakeInvPoly (fun j ↦ q * α₂ j) ↔
      unramifiedSatakeInvPoly α₁ = unramifiedSatakeInvPoly α₂ := by
  have hcomp : ∀ (c : ℂ) (γ : Fin n → ℂ), (unramifiedSatakeInvPoly γ).comp (C c * X) =
      unramifiedSatakeInvPoly (fun j ↦ c * γ j) := fun c γ ↦ by
    rw [unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp, map_mul]; ring
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← hcomp q α₁, ← hcomp q α₂, h]⟩
  have h1 := congrArg (fun P : ℂ[X] ↦ P.comp (C q⁻¹ * X)) h
  rwa [hcomp q⁻¹ _, hcomp q⁻¹ _,
    show (fun j ↦ q⁻¹ * (q * α₁ j)) = α₁ from funext fun j ↦ inv_mul_cancel_left₀ hq (α₁ j),
    show (fun j ↦ q⁻¹ * (q * α₂ j)) = α₂ from funext fun j ↦ inv_mul_cancel_left₀ hq (α₂ j)] at h1
private lemma isSemisimpleRepresentation_dual_aux {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (ρ : Representation F G V)
    [ρ.IsSemisimpleRepresentation] : ρ.dual.IsSemisimpleRepresentation := by
  let iso : (Subrepresentation ρ)ᵒᵈ ≃o Subrepresentation ρ.dual :=
    { toFun W := ⟨(OrderDual.ofDual W).toSubmodule.dualAnnihilator, fun g φ hφ ↦
        (Submodule.mem_dualAnnihilator _).mpr fun v hv ↦
          (Submodule.mem_dualAnnihilator φ).mp hφ (ρ g⁻¹ v)
            ((OrderDual.ofDual W).apply_mem_toSubmodule g⁻¹ hv)⟩
      invFun Φ := OrderDual.toDual ⟨Φ.toSubmodule.dualCoannihilator, fun g v hv ↦
        (Submodule.mem_dualCoannihilator _).mpr fun φ hφ ↦ by
          simpa [Representation.dual_apply, Module.Dual.transpose_apply] using
            (Submodule.mem_dualCoannihilator v).mp hv (ρ.dual g⁻¹ φ)
              (Φ.apply_mem_toSubmodule g⁻¹ hφ)⟩
      left_inv _ := Subrepresentation.ext Subspace.dualAnnihilator_dualCoannihilator_eq
      right_inv _ := Subrepresentation.ext Subspace.dualCoannihilator_dualAnnihilator_eq
      map_rel_iff' := Subspace.dualAnnihilator_le_dualAnnihilator_iff }
  exact (OrderIso.complementedLattice_iff iso).mp inferInstance
private lemma isSemisimpleRepresentation_charTwist_aux {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (μ : G →* Fˣ) (ρ : Representation F G V)
    [ρ.IsSemisimpleRepresentation] : (Representation.charTwist μ ρ).IsSemisimpleRepresentation := by
  let iso : Subrepresentation ρ ≃o Subrepresentation (Representation.charTwist μ ρ) :=
    { toFun W := ⟨W.toSubmodule, fun g v hv ↦ by
        rw [Representation.charTwist_apply_apply]
        exact W.toSubmodule.smul_mem (μ g : F) (W.apply_mem_toSubmodule g hv)⟩
      invFun W := ⟨W.toSubmodule, fun g v hv ↦ by
        have hmem := W.toSubmodule.smul_mem (((μ g)⁻¹ : Fˣ) : F) (W.apply_mem_toSubmodule g hv)
        rwa [Representation.charTwist_apply_apply, smul_smul, Units.inv_mul, one_smul] at hmem⟩
      left_inv _ := Subrepresentation.ext rfl, right_inv _ := Subrepresentation.ext rfl,
      map_rel_iff' := Iff.rfl }
  exact (OrderIso.complementedLattice_iff iso).mp inferInstance
private lemma continuous_character_matrixToLinRep_aux {G : Type*} [Group G] [TopologicalSpace G]
    {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ} {ρ : G →* GL (Fin n) (PadicAlgCl ℓ)}
    (hcont : Continuous fun g : G ↦ (ρ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) :
    Continuous (matrixToLinRep ρ).character := by
  have heq : (matrixToLinRep ρ).character =
      fun g : G ↦ ∑ i : Fin n, (ρ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) i i := by
    funext g; rw [Representation.character, trace_matrixToLinRep, matrixTraceFun_apply]; rfl
  rw [heq]; have hent := (continuous_matrix_iff_continuous_entrywise _).mp hcont
  have hsum : ∀ s : Finset (Fin n),
      Continuous fun g : G ↦ ∑ i ∈ s, (ρ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) i i := by
    intro s; induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons i s hi ih =>
      have hfn : (fun g : G ↦ ∑ x ∈ Finset.cons i s hi,
          (ρ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) x x) =
          fun g : G ↦ (ρ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) i i +
            ∑ x ∈ s, (ρ g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) x x :=
        funext fun _ ↦ Finset.sum_cons hi
      rw [hfn]; exact (hent i i).add ih
  exact hsum Finset.univ
private lemma continuous_algebraMap_padicInt_padicAlgCl_aux (ℓ : ℕ) [Fact ℓ.Prime] :
    Continuous (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := by
  refine (AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_).continuous
  let q : ℚ_[ℓ] := (x : ℚ_[ℓ])
  exact (congrArg norm (IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ) x)).trans
    (PadicAlgCl.norm_extends ℓ q)

/-- **Chebotarev--Brauer--Nesbitt Polarized Pairing vs Satake Conjugate-Self-Duality Equivalence**:
for continuous semisimple `ρ` over a CM field `E` satisfying `IsUnramifiedSatakeCompat`, global
polarization `ρ^c ≅ ρ^∨ ⊗ ε_ℓ^{n-1}` holds iff Satake conjugate-self-duality holds away from
`S ∪ {w | ℓ ∈ w}`. -/
theorem polarized_pairing_iff_satake_conjSelfDual {E : Type*} [Field E] [NumberField E]
    [IsCMField E] (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    {ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)}
    (hcont : Continuous fun σ : Field.absoluteGaloisGroup E ↦
      (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hss : (matrixToLinRep ρ).IsSemisimpleRepresentation)
    (hunram : IsUnramifiedSatakeCompat ℓ i_inf i_ℓ S α ρ) :
    Nonempty ((matrixToLinRep (ρ.comp
        (TauCeti.absoluteGaloisGroupMapEquiv
          (IsCMField.complexConj E).toRingEquiv).toMonoidHom)).Equiv
      (Representation.tateTwist ℓ ((n : ℤ) - 1) (matrixToLinRep ρ).dual)) ↔
      ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → cmConjPrime E w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
        unramifiedSatakeInvPoly (fun j ↦ (α (cmConjPrime E w) j : ℂ)) =
          unramifiedSatakeInvPoly (fun j ↦ (((α w j)⁻¹ : ℂˣ) : ℂ)) := by
  let cmEquiv := TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv
  let ρc := matrixToLinRep (ρ.comp cmEquiv.toMonoidHom)
  let ρd := Representation.tateTwist ℓ ((n : ℤ) - 1) (matrixToLinRep ρ).dual
  have hqHalf_ne : ∀ w : HeightOneSpectrum (𝓞 E),
      ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) ≠ 0 := fun w ↦ by
    have hN_pos : (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot))
    have hcast : (Ideal.absNorm w.asIdeal : ℂ) = ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) := by norm_cast
    rw [hcast, ← Complex.ofReal_cpow hN_pos.le]
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne'
  have hρd_poly_at : ∀ w : HeightOneSpectrum (𝓞 E), (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal]
        (σ : Field.absoluteGaloisGroup E),
        IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
        ∀ Qw : (AlgebraicClosure ℚ)[X],
          (matrixToLinRep ρ σ).projectiveCharpolyRev = Qw.map i_ℓ →
          (ρd σ).projectiveCharpolyRev =
            (dualEulerPoly n ((Ideal.absNorm w.asIdeal : AlgebraicClosure ℚ) ^ ((n : ℤ) - 1))
              Qw).map i_ℓ := fun w hℓw Q _ _ σ hσ Qw hchar ↦ by
    have hcyc_val : (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) ((n : ℤ) - 1) σ :
        PadicAlgCl ℓ) = i_ℓ ((Ideal.absNorm w.asIdeal : AlgebraicClosure ℚ) ^ ((n : ℤ) - 1)) := by
      rw [coe_cyclotomicCharacterPow_of_isArithFrobAt_aux ℓ (PadicAlgCl ℓ) ((n : ℤ) - 1) hℓw Q hσ,
        map_zpow₀, map_natCast]
    rw [show ρd σ = (Representation.charTwist
      (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) ((n : ℤ) - 1))
      (matrixToLinRep ρ).dual) σ from by
        ext f v; rw [Representation.tateTwist_apply, Representation.charTwist_apply]]
    rw [projectiveCharpolyRev_charTwist_dual_aux, hcyc_val, hchar, map_dualEulerPoly_aux]
  change Nonempty (ρc.Equiv ρd) ↔ _
  constructor
  · rintro ⟨e⟩ w hw hwc hℓw
    have hℓwc := mt (natCast_mem_cmConjPrime_iff w ℓ).mp hℓw
    obtain ⟨Q, σ, _, _, hσ⟩ := exists_prime_and_isArithFrobAt_heightOneSpectrum w
    obtain ⟨Qc, _, _, hσc⟩ := exists_liesOver_cmConjPrime_isArithFrobAt_aux w Q hσ
    obtain ⟨Qw, hQw_inf, hQw_all⟩ := hunram w hw hℓw
    obtain ⟨Qwc, hQwc_inf, hQwc_all⟩ := hunram (cmConjPrime E w) hwc hℓwc
    have hinter_poly : (ρc σ).projectiveCharpolyRev = (ρd σ).projectiveCharpolyRev := by
      have hcomp : ∀ v, (ρd σ) (e.toLinearEquiv v) = e.toLinearEquiv ((ρc σ) v) := fun v ↦ by
        simpa using (LinearMap.congr_fun (e.isIntertwining' σ) v).symm
      simpa using (LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq
        (θ := RingHom.id (PadicAlgCl ℓ)) (θ' := RingHom.id (PadicAlgCl ℓ))
        e.toLinearEquiv hcomp).symm
    have hQ_eq : Qwc =
        dualEulerPoly n ((Ideal.absNorm w.asIdeal : AlgebraicClosure ℚ) ^ ((n : ℤ) - 1)) Qw :=
      Polynomial.map_injective i_ℓ i_ℓ.injective
        (((hQwc_all Qc).2 (cmEquiv σ) hσc).symm.trans
          (hinter_poly.trans (hρd_poly_at w hℓw Q σ hσ Qw ((hQw_all Q).2 σ hσ))))
    have hinf_eq := congrArg (Polynomial.map i_inf) hQ_eq
    rw [hQwc_inf, map_dualEulerPoly_aux, map_zpow₀, map_natCast, hQw_inf,
      dualEulerPoly_unramifiedSatakeInvPoly_aux, absNorm_cmConjPrime] at hinf_eq
    exact (unramifiedSatakeInvPoly_scale_inj_aux (hqHalf_ne w) _ _).mp hinf_eq
  · intro hcsd
    have _ : (matrixToLinRep ρ).IsSemisimpleRepresentation := hss
    have _ : ρc.IsSemisimpleRepresentation := by
      let iso : Subrepresentation (matrixToLinRep ρ) ≃o Subrepresentation ρc :=
        { toFun W := ⟨W.toSubmodule, fun g v hv ↦ W.apply_mem_toSubmodule (cmEquiv g) hv⟩
          invFun W := ⟨W.toSubmodule, fun g v hv ↦ by
            have h := W.apply_mem_toSubmodule (cmEquiv.symm g) hv
            change (matrixToLinRep ρ) (cmEquiv (cmEquiv.symm g)) v ∈ W.toSubmodule at h
            rwa [cmEquiv.apply_symm_apply] at h⟩
          left_inv _ := Subrepresentation.ext rfl
          right_inv _ := Subrepresentation.ext rfl
          map_rel_iff' := Iff.rfl }
      exact (OrderIso.complementedLattice_iff iso).mp inferInstance
    have _ : (matrixToLinRep ρ).dual.IsSemisimpleRepresentation :=
      isSemisimpleRepresentation_dual_aux (matrixToLinRep ρ)
    have _ : ρd.IsSemisimpleRepresentation := by
      have htw : ρd = Representation.charTwist
          (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) ((n : ℤ) - 1))
          (matrixToLinRep ρ).dual := by
        ext g f v; rw [Representation.tateTwist_apply, Representation.charTwist_apply]
      rw [htw]; exact isSemisimpleRepresentation_charTwist_aux _ (matrixToLinRep ρ).dual
    let S_bad : Set (HeightOneSpectrum (𝓞 E)) :=
      (S : Set (HeightOneSpectrum (𝓞 E))) ∪
        ((cmConjPrime E) '' (S : Set (HeightOneSpectrum (𝓞 E)))) ∪ {w | (ℓ : 𝓞 E) ∈ w.asIdeal}
    have hS_bad : S_bad.Finite :=
      ((Finset.finite_toSet S).union ((Finset.finite_toSet S).image (cmConjPrime E))).union
        (finite_places_containing_nat (Fact.out : ℓ.Prime).ne_zero)
    have hchar_frob : ∀ σ ∈ frobLocus S_bad, ρc.character σ = ρd.character σ := by
      intro σ hσ_mem
      rcases mem_frobLocus_iff.mp hσ_mem with ⟨w, hw_not, Q, _, _, hσ⟩
      have hw : w ∉ S := fun h ↦ hw_not (Or.inl (Or.inl h))
      have hwc : cmConjPrime E w ∉ S := fun h ↦
        hw_not (Or.inl (Or.inr ⟨cmConjPrime E w, h, cmConjPrime_cmConjPrime w⟩))
      have hℓw : (ℓ : 𝓞 E) ∉ w.asIdeal := fun h ↦ hw_not (Or.inr h)
      obtain ⟨Qc, _, _, hσc⟩ := exists_liesOver_cmConjPrime_isArithFrobAt_aux w Q hσ
      obtain ⟨Qw, hQw_inf, hQw_all⟩ := hunram w hw hℓw
      obtain ⟨Qwc, hQwc_inf, hQwc_all⟩ := hunram (cmConjPrime E w) hwc
        (mt (natCast_mem_cmConjPrime_iff w ℓ).mp hℓw)
      have hscaled : unramifiedSatakeInvPoly (fun j : Fin n ↦
          ((Ideal.absNorm (cmConjPrime E w).asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) *
            (α (cmConjPrime E w) j : ℂ)) =
          (dualEulerPoly n ((Ideal.absNorm w.asIdeal : AlgebraicClosure ℚ) ^ ((n : ℤ) - 1))
            Qw).map i_inf := by
        rw [absNorm_cmConjPrime, map_dualEulerPoly_aux, map_zpow₀, map_natCast, hQw_inf,
          dualEulerPoly_unramifiedSatakeInvPoly_aux]
        exact (unramifiedSatakeInvPoly_scale_inj_aux (hqHalf_ne w) _ _).mpr (hcsd w hw hwc hℓw)
      have hQ_eq : Qwc =
          dualEulerPoly n ((Ideal.absNorm w.asIdeal : AlgebraicClosure ℚ) ^ ((n : ℤ) - 1)) Qw :=
        Polynomial.map_injective i_inf i_inf.injective (hQwc_inf.trans hscaled)
      have hpoly_eq : (ρc σ).projectiveCharpolyRev = (ρd σ).projectiveCharpolyRev := by
        have h1 : (ρc σ).projectiveCharpolyRev = Qwc.map i_ℓ := (hQwc_all Qc).2 (cmEquiv σ) hσc
        rw [h1, hρd_poly_at w hℓw Q σ hσ Qw ((hQw_all Q).2 σ hσ), hQ_eq]
      have hc1 := congrArg (fun P : (PadicAlgCl ℓ)[X] ↦ P.coeff 1) hpoly_eq
      rw [LinearMap.coeff_projectiveCharpolyRev_one, LinearMap.coeff_projectiveCharpolyRev_one,
        LinearMap.projectiveTrace_eq_trace, LinearMap.projectiveTrace_eq_trace] at hc1
      exact neg_inj.mp hc1
    have hcont_c : Continuous ρc.character :=
      (continuous_character_matrixToLinRep_aux hcont).comp cmEquiv.continuous
    have hcont_d : Continuous ρd.character := by
      have heq : ρd.character = fun σ : Field.absoluteGaloisGroup E ↦
          (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) ((n : ℤ) - 1) σ : PadicAlgCl ℓ) *
            (matrixToLinRep ρ).character σ⁻¹ := by
        funext σ
        rw [Representation.character, Representation.tateTwist_apply, map_smul, smul_eq_mul,
          Representation.dual_apply, LinearMap.trace_transpose']; rfl
      rw [heq]
      have hcyc : Continuous fun σ : Field.absoluteGaloisGroup E ↦
          (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) ((n : ℤ) - 1) σ : PadicAlgCl ℓ) :=
        Units.continuous_val.comp
          (TauCeti.continuous_cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ)
            (continuous_algebraMap_padicInt_padicAlgCl_aux ℓ) ((n : ℤ) - 1))
      exact hcyc.mul ((continuous_character_matrixToLinRep_aux hcont).comp continuous_inv)
    exact Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation ρc ρd
      (Continuous.ext_on (dense_frobLocus_of_finite hS_bad) hcont_c hcont_d hchar_frob)

/-- **Master Finite-Extension Polarized Galois Descent Synthesis**: combines entrywise continuity,
semisimplicity, `IsUnramifiedSatakeCompat`, global polarization `ρ^c ≅ ρ^∨ ⊗ ε_ℓ^{n-1}` and
matrix polarization `P ∈ GL_n(PadicAlgCl ℓ)`, and subfield descent for `scalarExtendGLRep i_L ρ_L`.
-/
theorem scalarExtend_polarized_galois_descent {E L : Type*} [Field E] [NumberField E] [IsCMField E]
    (ℓ : ℕ) [Fact ℓ.Prime] [Field L] [Algebra ℚ_[ℓ] L] [TopologicalSpace L]
    [IsTopologicalAddGroup L] [ContinuousSMul ℚ_[ℓ] L] [T2Space L] [FiniteDimensional ℚ_[ℓ] L]
    {n : ℕ} (i_L : L →+* PadicAlgCl ℓ)
    (hi_alg : ∀ c : ℚ_[ℓ], i_L (algebraMap ℚ_[ℓ] L c) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    {ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L}
    (hρ_L_cont : ∀ i j : Fin n,
      Continuous fun σ : Field.absoluteGaloisGroup E ↦ (ρ_L σ : Matrix (Fin n) (Fin n) L) i j)
    (hρ_L_ss : (matrixToLinRep ρ_L).IsSemisimpleRepresentation)
    (hmodel : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∃ Qw : (AlgebraicClosure ℚ)[X],
        Qw.map i_inf = unramifiedSatakeInvPoly (fun j : Fin n ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w j : ℂ)) ∧
        ∃ (Q₀ : Ideal (𝓞 (AlgebraicClosure E))) (σ₀ : Field.absoluteGaloisGroup E),
          Q₀.IsPrime ∧ Q₀.LiesOver w.asIdeal ∧
          Q₀.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ_L.ker ∧
          IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ₀ Q₀ ∧
          ((ρ_L σ₀ : Matrix (Fin n) (Fin n) L).charpolyRev).map i_L = Qw.map i_ℓ)
    (hcsd : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → cmConjPrime E w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      unramifiedSatakeInvPoly (fun j ↦ (α (cmConjPrime E w) j : ℂ)) =
        unramifiedSatakeInvPoly (fun j ↦ (((α w j)⁻¹ : ℂˣ) : ℂ))) :
    let ρ := scalarExtendGLRep i_L ρ_L
    let cmHom := (TauCeti.absoluteGaloisGroupMapEquiv
      (IsCMField.complexConj E).toRingEquiv).toMonoidHom
    (Continuous (fun σ ↦ (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
      ∀ i j : Fin n, Continuous fun σ ↦ (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) i j) ∧
    (matrixToLinRep ρ).IsSemisimpleRepresentation ∧
    IsUnramifiedSatakeCompat ℓ i_inf i_ℓ S α ρ ∧
    Nonempty ((matrixToLinRep (ρ.comp cmHom)).Equiv
      (Representation.tateTwist ℓ ((n : ℤ) - 1) (matrixToLinRep ρ).dual)) ∧
    (∃ P : GL (Fin n) (PadicAlgCl ℓ),
      IsMatrixPolarized cmHom (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) ((n : ℤ) - 1))
        ρ P) ∧
    (∃ (L_sub : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
      (_ : FiniteDimensional ℚ_[ℓ] L_sub)
      (ρ_sub : Field.absoluteGaloisGroup E →* GL (Fin n) L_sub),
      ∀ σ, Matrix.GeneralLinearGroup.map L_sub.val.toRingHom (ρ_sub σ) = ρ σ) := by
  intro ρ cmHom
  have _ : CharZero L := (RingHom.charZero_iff (algebraMap ℚ_[ℓ] L).injective).mp inferInstance
  have hcont := continuous_scalarExtendGLRep_of_finiteDimensional ℓ hi_alg hρ_L_cont
  have hss := (isSemisimpleRepresentation_scalarExtendGLRep_iff i_L ρ_L).mpr hρ_L_ss
  have hunram := isUnramifiedSatakeCompat_of_model_frob ℓ i_L i_inf i_ℓ S α ρ_L hmodel
  have hpol := (polarized_pairing_iff_satake_conjSelfDual ℓ i_inf i_ℓ S α hcont.1 hss hunram).mpr
    hcsd
  have hpol' := hpol; rw [Representation.tateTwist_def] at hpol'
  exact ⟨hcont, hss, hunram, hpol,
    (polarized_matrix_bilin_equiv_iff cmHom
      (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) ((n : ℤ) - 1)) ρ).2.2.mpr hpol',
    exists_intermediateField_model_of_finiteDimensional ℓ i_L hi_alg ρ_L⟩

end CMSatakePolarization
end PolarizedPairingAndSatake

section RealizationsAndSharpness

/-- Standard $2 \times 2$ symplectic matrix $J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$.
-/
def symplecticJ2GL (R : Type*) [CommRing R] : GL (Fin 2) R where
  val := Matrix.of ![![0, 1], ![-1, 0]]
  inv := Matrix.of ![![0, -1], ![1, 0]]
  val_inv := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

/-- **Rank-$2$ Symplectic $\mathbb{Q}_\ell$-Model Polarization Descent over CM Fields**. -/
theorem symplectic_rank_two_padic_polarization_descent {E : Type*} [Field E] [NumberField E]
    [IsCMField E] (ℓ : ℕ) [Fact ℓ.Prime] :
    let χ : Field.absoluteGaloisGroup E →* ℚ_[ℓ]ˣ := TauCeti.cyclotomicCharacterPow ℓ E ℚ_[ℓ] 1
    let ρ_Qℓ : Field.absoluteGaloisGroup E →* GL (Fin 2) ℚ_[ℓ] :=
      { toFun := fun σ ↦ diagonalGL ![1, χ σ]
        map_one' := by
          apply Units.ext; rw [coe_diagonalGL, Units.val_one]
          refine Matrix.ext fun i j ↦ ?_
          fin_cases i <;> fin_cases j <;> simp
        map_mul' := fun σ τ ↦ by
          apply Units.ext; rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, coe_diagonalGL,
            Matrix.diagonal_mul_diagonal]
          congr 1; funext i; fin_cases i <;> simp }
    let ρ := scalarExtendGLRep (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) ρ_Qℓ
    let cmHom := (TauCeti.absoluteGaloisGroupMapEquiv
      (IsCMField.complexConj E).toRingEquiv).toMonoidHom
    (∀ i j : Fin 2, Continuous fun σ ↦ (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) i j) ∧
      IsMatrixPolarized cmHom (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) 1) ρ
        (Matrix.GeneralLinearGroup.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) (symplecticJ2GL ℚ_[ℓ])) ∧
      Nonempty ((matrixToLinRep (ρ.comp cmHom)).Equiv
        (Representation.tateTwist ℓ 1 (matrixToLinRep ρ).dual)) := by
  intro χ ρ_Qℓ ρ cmHom
  have halgZ : Continuous (algebraMap ℤ_[ℓ] ℚ_[ℓ]) :=
    (AddMonoidHomClass.isometry_of_norm (algebraMap ℤ_[ℓ] ℚ_[ℓ]) fun _ ↦ rfl).continuous
  have hχ_cont : Continuous fun σ : Field.absoluteGaloisGroup E ↦ (χ σ : ℚ_[ℓ]) :=
    Units.continuous_val.comp (TauCeti.continuous_cyclotomicCharacterPow ℓ E ℚ_[ℓ] halgZ 1)
  have hρ_Qℓ_cont : ∀ i j : Fin 2, Continuous fun σ : Field.absoluteGaloisGroup E ↦
      (ρ_Qℓ σ : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j := by
    intro i j; fin_cases i <;> fin_cases j
    · simpa [ρ_Qℓ, coe_diagonalGL] using (continuous_const : Continuous fun _ ↦ (1 : ℚ_[ℓ]))
    · simpa [ρ_Qℓ, coe_diagonalGL] using (continuous_const : Continuous fun _ ↦ (0 : ℚ_[ℓ]))
    · simpa [ρ_Qℓ, coe_diagonalGL] using (continuous_const : Continuous fun _ ↦ (0 : ℚ_[ℓ]))
    · simpa [ρ_Qℓ, coe_diagonalGL] using hχ_cont
  have hpol_Qℓ : IsMatrixPolarized cmHom χ ρ_Qℓ (symplecticJ2GL ℚ_[ℓ]) := fun g ↦ by
    have hcm : χ (cmHom g) = χ g := by
      change χ (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv g) = χ g
      rw [TauCeti.absoluteGaloisGroupMapEquiv_apply]
      exact TauCeti.cyclotomicCharacterPow_map ℓ ℚ_[ℓ] (IsCMField.complexConj E).toRingHom 1 g
    have hρg : (ρ_Qℓ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) =
        Matrix.diagonal (fun i : Fin 2 ↦ ((![1, χ g] i : ℚ_[ℓ]ˣ) : ℚ_[ℓ])) :=
      coe_diagonalGL ![1, χ g]
    have hρcg : (ρ_Qℓ (cmHom g) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) =
        Matrix.diagonal (fun i : Fin 2 ↦ ((![1, χ g] i : ℚ_[ℓ]ˣ) : ℚ_[ℓ])) := by
      change (diagonalGL ![1, χ (cmHom g)] : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) = _
      rw [hcm, coe_diagonalGL]
    change (ρ_Qℓ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ])ᵀ * (symplecticJ2GL ℚ_[ℓ]).val *
        (ρ_Qℓ (cmHom g) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) =
      (χ g : ℚ_[ℓ]) • (symplecticJ2GL ℚ_[ℓ]).val
    rw [hρg, hρcg]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, symplecticJ2GL]
  have hpol_map := isMatrixPolarized_scalarExtend (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) hpol_Qℓ
  have hcyc : (Units.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).toMonoidHom).comp χ =
      TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) 1 := by
    ext σ
    change algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (χ σ : ℚ_[ℓ]) =
      (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) 1 σ : PadicAlgCl ℓ)
    rw [TauCeti.coe_cyclotomicCharacterPow_apply, TauCeti.coe_cyclotomicCharacterPow_apply,
      ← IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
  rw [hcyc] at hpol_map
  refine ⟨(continuous_scalarExtendGLRep_of_finiteDimensional ℓ (fun _ ↦ rfl) hρ_Qℓ_cont).2,
    hpol_map, ?_⟩
  rw [Representation.tateTwist_def]
  exact (polarized_matrix_bilin_equiv_iff cmHom
    (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) 1) ρ).2.2.mp ⟨_, hpol_map⟩
/-- **Sharpness of Conjugate-Self-Duality**: `m ↦ diag(2^m) : Multiplicative ℤ →* GL (Fin 1) ℚ`
admits no polarization matrix `P ∈ GL (Fin 1) ℚ` with `τ = id` and `μ = 1`. -/
theorem not_exists_isMatrixPolarized_scaleTwoRep :
    let u2 : ℚˣ := Units.mk0 2 (by norm_num)
    let ρ : Multiplicative ℤ →* GL (Fin 1) ℚ :=
      { toFun := fun g ↦ diagonalGL (fun _ : Fin 1 ↦ u2 ^ Multiplicative.toAdd g)
        map_one' := by
          apply Units.ext; rw [coe_diagonalGL, Units.val_one]
          refine Matrix.ext fun i j ↦ ?_
          fin_cases i; fin_cases j; simp
        map_mul' := fun g h ↦ by
          apply Units.ext; rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, coe_diagonalGL,
            Matrix.diagonal_mul_diagonal]
          congr 1; funext _; simp [_root_.zpow_add] }
    ¬ ∃ P : GL (Fin 1) ℚ, IsMatrixPolarized (MonoidHom.id (Multiplicative ℤ)) 1 ρ P := by
  intro u2 ρ ⟨P, hP⟩
  have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℚ ↦ M 0 0) (hP (Multiplicative.ofAdd 1))
  have hdet := ((Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit).ne_zero
  rw [Matrix.det_fin_one] at hdet
  dsimp only [ρ, u2] at h1
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one] at h1
  simp [coe_diagonalGL] at h1
  exact hdet (by linarith)

end RealizationsAndSharpness

end PaperLib
