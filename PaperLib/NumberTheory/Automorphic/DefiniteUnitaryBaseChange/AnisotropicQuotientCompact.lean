/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.CompactUnitaryTrace

import PaperLib.MeasureTheory.Group.BorelFundamentalDomain
import PaperLib.NumberTheory.Automorphic.SphericalSatake.QuotientHaar
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact Archimedean Unitary Groups, Borel Double-Coset Finiteness, and Anisotropic Quotient Haar

This module establishes unconditional compactness of complex unitary groups of positive-definite
Hermitian forms at arbitrary rank, the equivalence between Borel double-coset finiteness and
compactness of automorphic right-coset quotients, canonical normalized right-invariant Borel Haar
probability measures on compact discrete quotients, and concrete higher-rank realizations and
sharpness counterexamples for unitary groups $\mathrm{U}(J)$ over CM number fields $E / E^+$:

1. **Compactness of Positive-Definite Unitary Groups (`compactSpace_unitaryGroup_of_posDef`)**:
   for any positive-definite $M \in \mathrm{M}_n(\mathbb{C})$, every $g \in \mathrm{U}(M)$ satisfies
   $\|\det g\| = 1$ and $g^{-1} = M g^{\mathsf{H}} M^{-1}$, inducing a homeomorphism between the
   compact matrix locus $\{A \in \mathrm{M}_n(\mathbb{C}) \mid A M A^{\mathsf{H}} = M\}$ and
   $\mathrm{U}(M) \le \mathrm{GL}_n(\mathbb{C})$. Consequently $\mathrm{U}(\tau(J))$ is compact at
   every complex embedding $\tau \colon E \hookrightarrow \mathbb{C}$ for any totally definite $J$,
   and the archimedean unitary product $\prod_{\tau : E \to+* \mathbb{C}} \mathrm{U}(\tau(J))$ is a
   compact Hausdorff topological group.
2. **Borel Double-Coset Finiteness and Quotient Compactness (`DoubleCosetQuotient`)**:
   for any topological group $G$ and subgroups $\Gamma, K \le G$, the double-coset space
   $\Gamma \backslash G / K$ (`DoubleCosetQuotient Γ K`) carries a canonical continuous surjection
   from $\Gamma \backslash G$; compactness of $\Gamma \backslash G$ with $K$ open implies finiteness
   of $\Gamma \backslash G / K$, while compactness of $K$ with $\Gamma \backslash G / K$ finite
   implies compactness of $\Gamma \backslash G$ via a finite Siegel-type translate cover.
3. **Canonical Right-Invariant Quotient Haar Measure on Compact Anisotropic Quotients**:
   every discrete cocompact subgroup $\Gamma$ of a second-countable locally compact Hausdorff group
   $G$ forces unimodularity of Haar measure on $G$ and admits a unique normalized open-positive
   right-$G$-invariant Borel Haar probability measure on $\Gamma \backslash G$. Specializing to
   $\Gamma_J = \mathrm{U}(J)(E) \le \mathrm{U}(J)(\mathbb{A}_{E^+})$ yields compact Polish Hausdorff
   structure and a canonical right-invariant Haar probability measure when the automorphic quotient
   is compact (equivalently, whenever the adelic class set `anisotropicClassSet J K` is finite for a
   compact open level $K$), instantiated unconditionally in rank one.
4. **Higher-Rank Gaussian CM Realizations and Sharpness Counterexamples**:
   explicit instantiation on $J = \mathrm{diag}(1, 2)$ ($n = 2$) and $J = \mathrm{diag}(1, 2, 3)$
   ($n = 3$) over $\mathbb{Q}(\zeta_4)$, non-compactness of the indefinite complex unitary group
   $\mathrm{U}(\mathrm{diag}(1, -1))(\mathbb{C})$, and sharpness of openness and finiteness in the
   double-coset compactness equivalence.

## Main definitions

- `archUnitaryGroupMatrixHomeomorph`, `archUnitaryGroupProduct`, `archUnitaryGroupRatHom`:
  homeomorphism from the positive-definite unitary matrix locus onto $\mathrm{U}(M)$, the
  archimedean product $\prod_\tau \mathrm{U}(\tau(J))$, and the diagonal rational embedding.
- `doubleCosetRel`, `doubleCosetSetoid`, `DoubleCosetQuotient`, `DoubleCosetQuotient.mk`,
  `DoubleCosetQuotient.ofRightCoset`: double-coset equivalence relation, setoid, quotient space
  $\Gamma \backslash G / K$, and canonical factorization through $\Gamma \backslash G$.
- `compactSpaceRightCosetQuotientProbMeasure`, `anisotropicClassSet`,
  `anisotropicClassSetProbMeasure`: canonical normalized right-invariant Borel Haar probability
  measures on compact discrete quotients and adelic unitary double-coset class sets.

## Main results

- `archUnitaryGroup_norm_det_eq_one_of_posDef`, `archUnitaryGroup_coe_inv_eq_of_isUnit_det`,
  `compactSpace_unitaryGroup_of_posDef`, `archUnitaryGroup_compactSpace_map_of_isTotallyDefinite`,
  `archUnitaryGroupProduct_compactSpace_of_isTotallyDefinite`.
- `finite_doubleCosetQuotient_of_compact_isOpen`,
  `compactSpace_rightCosetQuotient_of_compact_cover`,
  `compactSpace_rightCosetQuotient_of_finite_doubleCoset`,
  `compactSpace_rightCosetQuotient_iff_finite_doubleCoset`.
- `compactSpace_rightCosetQuotient_isRightInvariantProb`,
  `compactSpace_rightCosetQuotient_probMeasure_unique`,
  `compactSpace_rightCosetQuotient_cmUnitary_polish`,
  `compactSpace_rightCosetQuotient_cmUnitary_of_finite_anisotropicClassSet`,
  `anisotropicClassSet_finite_iff_compactSpace_cmUnitary`,
  `anisotropicClassSet_isRightInvariantProb`, `anisotropicClassSet_finite_rankOne`,
  `anisotropicClassSet_probMeasure_eq_rankOne`.
- `archUnitaryGroup_compactSpace_gaussianRat_diag_one_two_three`,
  `archUnitaryGroup_not_compactSpace_diag_one_neg_one`,
  `DoubleCosetQuotient.not_finite_bot_of_not_isOpen_unitaryOne`,
  `compactSpace_rightCosetQuotient_not_of_infinite_doubleCoset_int`.

## References

- A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. Inst.
  Hautes Études Sci. **16** (1963), 5–30.
- A. Borel and Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. (2) **75**
  (1962), 485–535.
- J.-P. Labesse, *Changement de base CM et séries discrètes*, in *Stabilisation de la formule des
  traces tordue*, Vol. 1, Astérisque **336**, Société Mathématique de France (2011), §2.
- G. Shimura, *Arithmetic and Analytic Theories of Quadratic Forms and Clifford Groups*,
  Mathematical Surveys and Monographs **109**, American Mathematical Society (2004).

## Tags

unitary group, anisotropic quotient, double coset finiteness, Borel theorem, Haar probability
measure, CM field
-/

public noncomputable section

open Complex Filter Function IsDedekindDomain Matrix MeasureTheory NumberField Set
open TopologicalSpace Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal MatrixGroups NNReal NumberField
open scoped Pointwise TensorProduct

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Compactness of Positive-Definite Complex Unitary Groups and Archimedean Products -/

section ArchimedeanUnitaryCompactness

private lemma right_inv_imp_left_inv_matrix {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hAB : A * B = 1) : B * A = 1 := by
  have hprod : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hdet : IsUnit A.det := ⟨⟨A.det, B.det, hprod, mul_comm B.det A.det ▸ hprod⟩, rfl⟩
  have hinv_left : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hB_eq : B = A⁻¹ := by
    calc B = (A⁻¹ * A) * B := by rw [hinv_left, Matrix.one_mul]
      _ = A⁻¹ * (A * B) := by rw [Matrix.mul_assoc]
      _ = A⁻¹ := by rw [hAB, Matrix.mul_one]
  rw [hB_eq, hinv_left]

/-- Every element $g \in \mathrm{U}(M)$ of the complex unitary group of a positive-definite
Hermitian matrix $M \in \mathrm{M}_n(\mathbb{C})$ has determinant of complex norm $1$. -/
theorem archUnitaryGroup_norm_det_eq_one_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosDef) (g : UnitarySimilitude.U M) : ‖g.1.val.det‖ = 1 := by
  have hdet_ne : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit).ne_zero
  have heq := congrArg Matrix.det (UnitarySimilitude.mem_U_iff.mp g.2)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def] at heq
  have hmul : (g.1.val.det * conj g.1.val.det) * M.det = 1 * M.det := by linear_combination heq
  have hnorm1 : g.1.val.det * conj g.1.val.det = 1 := mul_right_cancel₀ hdet_ne hmul
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hnorm1
  have hsq : ‖g.1.val.det‖ ^ 2 = 1 := by exact_mod_cast hnorm1
  nlinarith [norm_nonneg g.1.val.det]

/-- Explicit matrix inverse formula $(g^{-1}) = M g^{\mathsf{H}} M^{-1}$ for every element
$g \in \mathrm{U}(M)$ when $\det M \in \mathbb{C}^\times$. -/
theorem archUnitaryGroup_coe_inv_eq_of_isUnit_det {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsUnit M.det) (g : UnitarySimilitude.U M) :
    (g.1⁻¹ : GL (Fin n) ℂ).val = M * (g.1.val)ᴴ * M⁻¹ := by
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hright : g.1.val * (M * (g.1.val)ᴴ * M⁻¹) = 1 := by
    calc g.1.val * (M * (g.1.val)ᴴ * M⁻¹)
        = (g.1.val * M * (g.1.val)ᴴ) * M⁻¹ := by simp [Matrix.mul_assoc]
      _ = M * M⁻¹ := by rw [UnitarySimilitude.mem_U_iff.mp g.2]
      _ = 1 := hMinv
  calc (g.1⁻¹ : GL (Fin n) ℂ).val
      = (g.1⁻¹ : GL (Fin n) ℂ).val * (g.1.val * (M * (g.1.val)ᴴ * M⁻¹)) := by
          rw [hright, Matrix.mul_one]
    _ = ((g.1⁻¹ : GL (Fin n) ℂ).val * g.1.val) * (M * (g.1.val)ᴴ * M⁻¹) := by
          rw [← Matrix.mul_assoc]
    _ = M * (g.1.val)ᴴ * M⁻¹ := by rw [Units.inv_mul, Matrix.one_mul]

/-- Canonical homeomorphism between the closed matrix locus
$\{A \in \mathrm{M}_n(\mathbb{C}) \mid A M A^{\mathsf{H}} = M\}$ and the subgroup
$\mathrm{U}(M) \le \mathrm{GL}_n(\mathbb{C})$ for any positive-definite $M$, using the polynomial
inverse formula $A^{-1} = M A^{\mathsf{H}} M^{-1}$. -/
def archUnitaryGroupMatrixHomeomorph {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) :
    {A : Matrix (Fin n) (Fin n) ℂ | A * M * Aᴴ = M} ≃ₜ UnitarySimilitude.U M := by
  have hMinv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
  have hcont_ct : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ ↦ Aᴴ) :=
    continuous_matrix fun i j ↦ Complex.continuous_conj.comp
      (((continuous_apply i).comp (continuous_apply (A := fun _ : Fin n ↦ Fin n → ℂ) j)))
  refine
    { toFun := fun x ↦
        have hright : x.1 * (M * (x.1)ᴴ * M⁻¹) = 1 := by
          calc x.1 * (M * (x.1)ᴴ * M⁻¹) = (x.1 * M * (x.1)ᴴ) * M⁻¹ := by simp [Matrix.mul_assoc]
            _ = M * M⁻¹ := by rw [x.2]
            _ = 1 := hMinv
        ⟨⟨x.1, M * (x.1)ᴴ * M⁻¹, hright, right_inv_imp_left_inv_matrix hright⟩,
          UnitarySimilitude.mem_U_iff.mpr x.2⟩
      invFun := fun g ↦ ⟨g.1.val, UnitarySimilitude.mem_U_iff.mp g.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Units.ext rfl)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        rw [Units.continuous_iff]
        exact ⟨continuous_subtype_val,
          (continuous_const.matrix_mul (hcont_ct.comp continuous_subtype_val)).matrix_mul
            continuous_const⟩
      continuous_invFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _ }

/-- Every complex unitary group $\mathrm{U}(M) \le \mathrm{GL}_n(\mathbb{C})$ is a Hausdorff
topological group. -/
theorem archUnitaryGroup_isTopologicalGroup_and_t2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    IsTopologicalGroup (UnitarySimilitude.U M) ∧ T2Space (UnitarySimilitude.U M) := by
  have _ : T2Space (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (T2Space (Fin n → Fin n → ℂ))
  have _ : T2Space (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.t2Space
  have _ : T2Space (GL (Fin n) ℂ) := Units.isEmbedding_embedProduct.t2Space
  exact ⟨inferInstance, IsEmbedding.subtypeVal.t2Space⟩

/-- **Compactness of Positive-Definite Complex Unitary Groups** (Borel–Harish-Chandra 1962;
Shimura 2004): for any $n \in \mathbb{N}$ and any positive-definite Hermitian matrix
$M \in \mathrm{M}_n(\mathbb{C})$, the unitary group $\mathrm{U}(M) \le \mathrm{GL}_n(\mathbb{C})$
equipped with the subspace topology of $\mathrm{GL}_n(\mathbb{C})$ is compact. -/
theorem compactSpace_unitaryGroup_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosDef) : CompactSpace (UnitarySimilitude.U M) := by
  have _ : CompactSpace {A : Matrix (Fin n) (Fin n) ℂ | A * M * Aᴴ = M} :=
    isCompact_iff_compactSpace.mp (isCompact_unitaryMatrixSet_of_posDef hM)
  exact (archUnitaryGroupMatrixHomeomorph hM).compactSpace

/-- For any totally definite Hermitian matrix $J \in \mathrm{M}_n(E)$ over a CM field $E$, the
archimedean unitary group $\mathrm{U}(\tau(J)) \le \mathrm{GL}_n(\mathbb{C})$ is compact at every
complex ring embedding $\tau \colon E \hookrightarrow \mathbb{C}$. -/
theorem archUnitaryGroup_compactSpace_map_of_isTotallyDefinite {E : Type*} [Field E]
    [NumberField E] [IsCMField E] {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsTotallyDefiniteHermitianMatrix J) (τ : E →+* ℂ) :
    CompactSpace (UnitarySimilitude.U (J.map τ)) :=
  compactSpace_unitaryGroup_of_posDef
    (((isTotallyDefiniteHermitianMatrix_iff J).mp hJ).2.2.2 τ)

/-- Archimedean unitary product group $\prod_{\tau : E \to+* \mathbb{C}} \mathrm{U}(\tau(J))$ across
all complex embeddings of a field $E$, carrying the product group and product topology. -/
abbrev archUnitaryGroupProduct (E : Type*) [Field E] {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    Type _ :=
  ∀ τ : E →+* ℂ, UnitarySimilitude.U (J.map τ)

/-- The archimedean unitary product $\prod_{\tau : E \to+* \mathbb{C}} \mathrm{U}(\tau(J))$ is a
Hausdorff topological group. -/
theorem archUnitaryGroupProduct_isTopologicalGroup_and_t2 (E : Type*) [Field E] {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) :
    IsTopologicalGroup (archUnitaryGroupProduct E J) ∧ T2Space (archUnitaryGroupProduct E J) := by
  have _ : ∀ τ : E →+* ℂ, T2Space (UnitarySimilitude.U (J.map τ)) :=
    fun τ ↦ (archUnitaryGroup_isTopologicalGroup_and_t2 (J.map τ)).2
  exact ⟨inferInstance, inferInstance⟩

/-- **Compactness of the Archimedean Unitary Product for Totally Definite Forms** (Labesse 2011,
§2): for any totally definite Hermitian matrix $J \in \mathrm{M}_n(E)$ over a CM number field $E$,
$\prod_{\tau : E \to+* \mathbb{C}} \mathrm{U}(\tau(J))$ is a compact Hausdorff topological group. -/
theorem archUnitaryGroupProduct_compactSpace_of_isTotallyDefinite {E : Type*} [Field E]
    [NumberField E] [IsCMField E] {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsTotallyDefiniteHermitianMatrix J) :
    CompactSpace (archUnitaryGroupProduct E J) := by
  have _ : ∀ τ : E →+* ℂ, CompactSpace (UnitarySimilitude.U (J.map τ)) :=
    archUnitaryGroup_compactSpace_map_of_isTotallyDefinite hJ
  exact Pi.compactSpace

/-- Diagonal rational-to-archimedean group homomorphism
$\mathrm{U}(J)(E) \to \prod_{\tau : E \to+* \mathbb{C}} \mathrm{U}(\tau(J))$ over a CM field $E$. -/
def archUnitaryGroupRatHom {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) :
    UnitarySimilitude.U J →* archUnitaryGroupProduct E J where
  toFun γ τ :=
    ⟨Matrix.GeneralLinearGroup.map τ γ.1, UnitarySimilitude.mem_U_iff.mpr <| by
      have hH : ((γ.1 : Matrix (Fin n) (Fin n) E).map τ)ᴴ =
          (γ.1 : Matrix (Fin n) (Fin n) E)ᴴ.map τ :=
        Matrix.ext fun i j ↦ (IsCMField.complexEmbedding_complexConj E τ (γ.1.val j i)).symm
      change (γ.1 : Matrix (Fin n) (Fin n) E).map τ * J.map τ *
        ((γ.1 : Matrix (Fin n) (Fin n) E).map τ)ᴴ = J.map τ
      rw [hH, ← Matrix.map_mul, ← Matrix.map_mul, UnitarySimilitude.mem_U_iff.mp γ.2]⟩
  map_one' := funext fun _ ↦ Subtype.ext (map_one _)
  map_mul' a b := funext fun _ ↦ Subtype.ext (map_mul _ a.1 b.1)

/-- Injectivity of `archUnitaryGroupRatHom J` and unit-circle determinant norm across all complex
embeddings for totally definite forms. -/
theorem archUnitaryGroupRatHom_injective {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsTotallyDefiniteHermitianMatrix J) :
    Function.Injective (archUnitaryGroupRatHom J) ∧
      ∀ (γ : UnitarySimilitude.U J) (τ : E →+* ℂ),
        ‖((archUnitaryGroupRatHom J γ τ).1.val).det‖ = 1 := by
  refine ⟨fun γ₁ γ₂ h ↦ ?_, fun γ τ ↦ archUnitaryGroup_norm_det_eq_one_of_posDef
    (((isTotallyDefiniteHermitianMatrix_iff J).mp hJ).2.2.2 τ)
    (archUnitaryGroupRatHom J γ τ)⟩
  obtain ⟨τ₀⟩ := (inferInstance : Nonempty (E →+* ℂ))
  apply Subtype.ext (Units.ext (Matrix.ext fun i j ↦ τ₀.injective ?_))
  exact congrArg (fun p : archUnitaryGroupProduct E J ↦ (p τ₀).1.val i j) h

end ArchimedeanUnitaryCompactness

/-! ### 2. Borel Double-Coset Finiteness and Automorphic Quotient Compactness -/

section DoubleCosetCompactness

/-- Two-sided subgroup equivalence relation $g_1 \sim g_2 \iff \exists \gamma \in \Gamma,\,
\exists k \in K,\, g_2 = \gamma g_1 k$ defining double cosets $\Gamma g K$ in a group $G$. -/
@[expose]
def doubleCosetRel {G : Type*} [Group G] (Γ K : Subgroup G) (g₁ g₂ : G) : Prop :=
  ∃ γ ∈ Γ, ∃ k ∈ K, g₂ = γ * g₁ * k

/-- Reflexivity of `doubleCosetRel Γ K`. -/
theorem doubleCosetRel_refl {G : Type*} [Group G] (Γ K : Subgroup G) (g : G) :
    doubleCosetRel Γ K g g :=
  ⟨1, Γ.one_mem, 1, K.one_mem, by simp⟩

/-- Symmetry of `doubleCosetRel Γ K`. -/
theorem doubleCosetRel_symm {G : Type*} [Group G] {Γ K : Subgroup G} {g₁ g₂ : G}
    (h : doubleCosetRel Γ K g₁ g₂) : doubleCosetRel Γ K g₂ g₁ := by
  obtain ⟨γ, hγ, k, hk, rfl⟩ := h
  exact ⟨γ⁻¹, Γ.inv_mem hγ, k⁻¹, K.inv_mem hk, by group⟩

/-- Transitivity of `doubleCosetRel Γ K`. -/
theorem doubleCosetRel_trans {G : Type*} [Group G] {Γ K : Subgroup G} {g₁ g₂ g₃ : G}
    (h₁₂ : doubleCosetRel Γ K g₁ g₂) (h₂₃ : doubleCosetRel Γ K g₂ g₃) :
    doubleCosetRel Γ K g₁ g₃ := by
  obtain ⟨γ₁, hγ₁, k₁, hk₁, rfl⟩ := h₁₂
  obtain ⟨γ₂, hγ₂, k₂, hk₂, rfl⟩ := h₂₃
  exact ⟨γ₂ * γ₁, Γ.mul_mem hγ₂ hγ₁, k₁ * k₂, K.mul_mem hk₁ hk₂, by group⟩

/-- Canonical `Setoid G` for double cosets $\Gamma \backslash G / K$ of subgroups $\Gamma, K \le
G$. -/
@[expose]
def doubleCosetSetoid {G : Type*} [Group G] (Γ K : Subgroup G) : Setoid G where
  r := doubleCosetRel Γ K
  iseqv := ⟨doubleCosetRel_refl Γ K, doubleCosetRel_symm, doubleCosetRel_trans⟩

/-- Unfolding characterization of `(doubleCosetSetoid Γ K).r`. -/
theorem doubleCosetRel_iff_setoid {G : Type*} [Group G] (Γ K : Subgroup G) (g₁ g₂ : G) :
    (doubleCosetSetoid Γ K).r g₁ g₂ ↔ ∃ γ ∈ Γ, ∃ k ∈ K, g₂ = γ * g₁ * k :=
  Iff.rfl

/-- Double-coset quotient space $\Gamma \backslash G / K$, equipped automatically with the quotient
topology whenever $G$ is a topological space. -/
abbrev DoubleCosetQuotient {G : Type*} [Group G] (Γ K : Subgroup G) : Type _ :=
  Quotient (doubleCosetSetoid Γ K)

/-- Canonical projection $G \to \Gamma \backslash G / K$. -/
@[expose]
def DoubleCosetQuotient.mk {G : Type*} [Group G] (Γ K : Subgroup G) (g : G) :
    DoubleCosetQuotient Γ K :=
  Quotient.mk (doubleCosetSetoid Γ K) g

/-- Canonical factorization $\Gamma \backslash G \to \Gamma \backslash G / K$ descending
`DoubleCosetQuotient.mk Γ K` through `AutomorphicForm.RightCosetQuotient Γ`. -/
def DoubleCosetQuotient.ofRightCoset {G : Type*} [Group G] (Γ K : Subgroup G) :
    AutomorphicForm.RightCosetQuotient Γ → DoubleCosetQuotient Γ K :=
  Quotient.lift (DoubleCosetQuotient.mk Γ K) fun a b hab ↦
    Quotient.sound (show doubleCosetRel Γ K a b from
      ⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp hab, 1, K.one_mem,
        by rw [mul_one, inv_mul_cancel_right]⟩)

/-- Evaluation of `DoubleCosetQuotient.ofRightCoset` on a right-coset representative. -/
@[simp]
theorem DoubleCosetQuotient.ofRightCoset_mk {G : Type*} [Group G] (Γ K : Subgroup G) (g : G) :
    DoubleCosetQuotient.ofRightCoset Γ K (Quotient.mk (QuotientGroup.rightRel Γ) g) =
      DoubleCosetQuotient.mk Γ K g := by
  unfold DoubleCosetQuotient.ofRightCoset
  rfl

/-- Surjectivity of `DoubleCosetQuotient.ofRightCoset Γ K`. -/
theorem DoubleCosetQuotient.ofRightCoset_surjective {G : Type*} [Group G] (Γ K : Subgroup G) :
    Function.Surjective (DoubleCosetQuotient.ofRightCoset Γ K) := fun d ↦ by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep d
  exact ⟨Quotient.mk (QuotientGroup.rightRel Γ) g, DoubleCosetQuotient.ofRightCoset_mk Γ K g⟩

/-- Right invariance of `DoubleCosetQuotient.ofRightCoset Γ K` under right translation by $k \in
K$. -/
theorem DoubleCosetQuotient.ofRightCoset_rightMul_of_mem {G : Type*} [Group G] (Γ K : Subgroup G)
    {k : G} (hk : k ∈ K) (z : AutomorphicForm.RightCosetQuotient Γ) :
    DoubleCosetQuotient.ofRightCoset Γ K (AutomorphicForm.rightMulCoset Γ k z) =
      DoubleCosetQuotient.ofRightCoset Γ K z :=
  Quotient.inductionOn z fun g ↦ by
    rw [AutomorphicForm.rightMulCoset_mk, DoubleCosetQuotient.ofRightCoset_mk,
      DoubleCosetQuotient.ofRightCoset_mk]
    exact (Quotient.sound (show doubleCosetRel Γ K g (g * k) from
      ⟨1, Γ.one_mem, k, hk, by rw [one_mul]⟩)).symm

/-- Two right cosets in $\Gamma \backslash G$ project to the same double coset in
$\Gamma \backslash G / K$ iff they lie in the same right-$K$-orbit. -/
theorem DoubleCosetQuotient.ofRightCoset_eq_iff {G : Type*} [Group G] (Γ K : Subgroup G)
    (z₁ z₂ : AutomorphicForm.RightCosetQuotient Γ) :
    DoubleCosetQuotient.ofRightCoset Γ K z₁ = DoubleCosetQuotient.ofRightCoset Γ K z₂ ↔
      ∃ k ∈ K, AutomorphicForm.rightMulCoset Γ k z₁ = z₂ := by
  obtain ⟨g₁, rfl⟩ := Quotient.exists_rep z₁
  obtain ⟨g₂, rfl⟩ := Quotient.exists_rep z₂
  simp only [DoubleCosetQuotient.ofRightCoset_mk]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk, heq⟩ ↦ ?_⟩
  · obtain ⟨γ, hγ, k, hk, rfl⟩ := (Quotient.exact h : doubleCosetRel Γ K g₁ g₂)
    refine ⟨k, hk, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    rw [show (γ * g₁ * k) * (g₁ * k)⁻¹ = γ by group]
    exact hγ
  · have hmem : g₂ * (g₁ * k)⁻¹ ∈ Γ := QuotientGroup.rightRel_apply.mp (Quotient.exact heq)
    exact Quotient.sound (show doubleCosetRel Γ K g₁ g₂ from
      ⟨g₂ * (g₁ * k)⁻¹, hmem, k, hk, by group⟩)

/-- Continuity of the canonical projection $\Gamma \backslash G \to \Gamma \backslash G / K$. -/
theorem DoubleCosetQuotient.continuous_ofRightCoset {G : Type*} [Group G] [TopologicalSpace G]
    (Γ K : Subgroup G) : Continuous (DoubleCosetQuotient.ofRightCoset Γ K) := by
  let _ : Setoid G := QuotientGroup.rightRel Γ
  exact isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quot_mk (r := (doubleCosetSetoid Γ K).r))

/-- When $K \le G$ is an open subgroup of a topological group $G$, the double-coset quotient
$\Gamma \backslash G / K$ is discrete. -/
theorem DoubleCosetQuotient.discreteTopology_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ K : Subgroup G) (hK : IsOpen (K : Set G)) :
    DiscreteTopology (DoubleCosetQuotient Γ K) := by
  refine discreteTopology_iff_forall_isOpen.mpr fun S ↦ isOpen_coinduced.mpr ?_
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(g * ·) '' (K : Set G), ?_, (Homeomorph.mulLeft g).isOpenMap _ hK,
    ⟨1, K.one_mem, mul_one g⟩⟩
  rintro _ ⟨k, hk, rfl⟩
  have heq : Quotient.mk (doubleCosetSetoid Γ K) (g * k) =
      Quotient.mk (doubleCosetSetoid Γ K) g :=
    (Quotient.sound (show doubleCosetRel Γ K g (g * k) from
      ⟨1, Γ.one_mem, k, hk, by rw [one_mul]⟩)).symm
  change Quotient.mk (doubleCosetSetoid Γ K) (g * k) ∈ S
  rwa [heq]

/-- **Compact Automorphic Quotient + Open Level $\implies$ Finite Double-Coset Class Set**
(Borel 1963, §5): if $\Gamma \backslash G$ is compact and $K \le G$ is open, then
$\Gamma \backslash G / K$ is finite. -/
theorem finite_doubleCosetQuotient_of_compact_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ K : Subgroup G)
    [CompactSpace (AutomorphicForm.RightCosetQuotient Γ)] (hK : IsOpen (K : Set G)) :
    Finite (DoubleCosetQuotient Γ K) := by
  have _ : CompactSpace (DoubleCosetQuotient Γ K) :=
    (DoubleCosetQuotient.ofRightCoset_surjective Γ K).compactSpace
      (DoubleCosetQuotient.continuous_ofRightCoset Γ K)
  have _ : DiscreteTopology (DoubleCosetQuotient Γ K) :=
    DoubleCosetQuotient.discreteTopology_of_isOpen Γ K hK
  exact finite_of_compact_of_discrete

/-- **Compact Siegel Cover $\implies$ Compact Right-Coset Quotient** (Borel–Harish-Chandra 1962):
if a compact subset $\Omega \subseteq G$ meets every right coset $\Gamma g$ ($\forall g \in G,\,
\exists \gamma \in \Gamma,\, \gamma g \in \Omega$), then $\Gamma \backslash G$ is compact. -/
theorem compactSpace_rightCosetQuotient_of_compact_cover {G : Type*} [Group G]
    [TopologicalSpace G] (Γ : Subgroup G) {Ω : Set G} (hΩ : IsCompact Ω)
    (hcov : ∀ g : G, ∃ γ ∈ Γ, γ * g ∈ Ω) :
    CompactSpace (AutomorphicForm.RightCosetQuotient Γ) := by
  let _ : Setoid G := QuotientGroup.rightRel Γ
  have huniv : Quotient.mk (QuotientGroup.rightRel Γ) '' Ω = Set.univ := by
    ext z
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨g, rfl⟩ := Quotient.exists_rep z
    obtain ⟨γ, hγ, hmem⟩ := hcov g
    refine ⟨γ * g, hmem, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    rw [show g * (γ * g)⁻¹ = γ⁻¹ by group]
    exact Γ.inv_mem hγ
  exact ⟨huniv ▸ hΩ.image continuous_quot_mk⟩

/-- **Finite Double-Coset Class Set + Compact Level $\implies$ Compact Automorphic Quotient**
(Borel 1963, §5): if $K \le G$ is compact and $\Gamma \backslash G / K$ is finite, then
$\Gamma \backslash G$ is compact. -/
theorem compactSpace_rightCosetQuotient_of_finite_doubleCoset {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (Γ K : Subgroup G)
    (hK : IsCompact (K : Set G)) (hfin : Finite (DoubleCosetQuotient Γ K)) :
    CompactSpace (AutomorphicForm.RightCosetQuotient Γ) := by
  have _ : Finite (DoubleCosetQuotient Γ K) := hfin
  let Ω : Set G := ⋃ d : DoubleCosetQuotient Γ K, (Quotient.out d * ·) '' (K : Set G)
  have hΩ : IsCompact Ω :=
    isCompact_iUnion fun d ↦ hK.image (continuous_const_mul (Quotient.out d))
  refine compactSpace_rightCosetQuotient_of_compact_cover Γ hΩ fun g ↦ ?_
  let d : DoubleCosetQuotient Γ K := DoubleCosetQuotient.mk Γ K g
  have hrel : doubleCosetRel Γ K (Quotient.out d) g :=
    Quotient.exact (Quotient.out_eq d)
  obtain ⟨γ, hγ, k, hk, hg_eq⟩ := hrel
  refine ⟨γ⁻¹, Γ.inv_mem hγ, Set.mem_iUnion.mpr ⟨d, k, hk, ?_⟩⟩
  rw [hg_eq]
  group

/-- **Borel Compactness–Finiteness Equivalence for Compact Open Subgroups** (Borel 1963, §5): for
any topological group $G$, subgroup $\Gamma \le G$, and compact open subgroup $K \le G$, the
right-coset quotient $\Gamma \backslash G$ is compact iff the double-coset space
$\Gamma \backslash G / K$ is finite. -/
theorem compactSpace_rightCosetQuotient_iff_finite_doubleCoset {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (Γ K : Subgroup G)
    (hK_comp : IsCompact (K : Set G)) (hK_open : IsOpen (K : Set G)) :
    CompactSpace (AutomorphicForm.RightCosetQuotient Γ) ↔ Finite (DoubleCosetQuotient Γ K) :=
  ⟨fun _ ↦ finite_doubleCosetQuotient_of_compact_isOpen Γ K hK_open,
    compactSpace_rightCosetQuotient_of_finite_doubleCoset Γ K hK_comp⟩

end DoubleCosetCompactness

/-! ### 3. Canonical Right-Invariant Quotient Haar Measure on Compact Anisotropic Quotients -/

section AnisotropicQuotientHaar

section GeneralCocompactHaar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

omit [T2Space G] [LocallyCompactSpace G] in
private lemma isFundamentalDomain_mul_right_borel [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) (g₀ : G) :
    IsFundamentalDomain Γ ((· * g₀) '' borelFundamentalDomain Γ) μ := by
  have hpre_eq : (· * g₀) '' borelFundamentalDomain Γ =
      (· * g₀⁻¹) ⁻¹' borelFundamentalDomain Γ :=
    Set.ext fun y ↦ ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx,
      fun hy ↦ ⟨y * g₀⁻¹, hy, by group⟩⟩
  have hmeas : MeasurableSet ((· * g₀) '' borelFundamentalDomain Γ) :=
    hpre_eq ▸ (measurableSet_borelFundamentalDomain Γ).preimage (measurable_mul_const g₀⁻¹)
  refine IsFundamentalDomain.mk' hmeas.nullMeasurableSet fun x ↦ ?_
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_mul_mem_borelFundamentalDomain Γ (x * g₀⁻¹)
  refine ⟨γ, ?_, fun δ hδ ↦ huniq δ ?_⟩
  · refine ⟨((γ : G) * x) * g₀⁻¹, by simpa [mul_assoc] using hγ, ?_⟩
    change (((γ : G) * x) * g₀⁻¹) * g₀ = (γ : G) * x
    group
  · rcases hδ with ⟨y, hy, hyx⟩
    have hyx' : y * g₀ = (δ : G) * x := hyx
    have hy_eq : y = (δ : G) * (x * g₀⁻¹) := by
      calc y = (y * g₀) * g₀⁻¹ := by group
        _ = ((δ : G) * x) * g₀⁻¹ := by rw [hyx']
        _ = (δ : G) * (x * g₀⁻¹) := by group
    exact hy_eq ▸ hy

private lemma borelFundamentalDomain_pos_and_lt_top [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (AutomorphicForm.RightCosetQuotient Γ)]
    (μ : Measure G) [Measure.IsHaarMeasure μ] :
    0 < μ (borelFundamentalDomain Γ) ∧ μ (borelFundamentalDomain Γ) < ∞ := by
  have _ : Countable Γ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have _ : SMulInvariantMeasure Γ G μ := ⟨fun γ s _ ↦ measure_preimage_mul μ (γ : G) s⟩
  let F := borelFundamentalDomain Γ
  have hF_meas : MeasurableSet F := measurableSet_borelFundamentalDomain Γ
  -- Step 1: Positivity of μ(F) from countable left Γ-covering of G
  have hpos : 0 < μ F := by
    by_contra h0
    have hF0 : μ F = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have huniv : μ Set.univ = 0 := by
      rw [← iUnion_smul_borelFundamentalDomain Γ]
      refine nonpos_iff_eq_zero.mp ((measure_iUnion_le _).trans ?_)
      have hterm : ∀ γ : Γ, μ (γ • borelFundamentalDomain Γ) = 0 := fun γ ↦ by
        have hpre : γ • borelFundamentalDomain Γ = (γ⁻¹ • ·) ⁻¹' borelFundamentalDomain Γ :=
          Set.ext fun x ↦ by simp [mem_smul_set_iff_inv_smul_mem]
        rw [hpre, measure_preimage_smul]
        exact hF0
      simp_rw [hterm, tsum_zero]
      exact le_rfl
    exact (isOpen_univ.measure_pos μ ⟨1, Set.mem_univ 1⟩).ne' huniv
  -- Step 2: Finiteness of μ(F) by folding disjoint Γ-translates into a compact cover of Γ \ G
  have hπ_open :=
    PaperLib.NumberTheory.Automorphic.SphericalSatake.isOpenMap_rightCosetMk Γ
  choose C hC_comp hC_nhds using fun x : G ↦ exists_compact_mem_nhds x
  have hcov_open :
      (⋃ x : G, Quotient.mk (QuotientGroup.rightRel Γ) '' interior (C x)) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    exact ⟨x, x, mem_interior_iff_mem_nhds.mpr (hC_nhds x), rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : G ↦ Quotient.mk (QuotientGroup.rightRel Γ) '' interior (C x))
    (fun x ↦ hπ_open _ isOpen_interior)
    (by rw [hcov_open])
  let K : Set G := ⋃ x ∈ s, C x
  have hK_comp : IsCompact K := s.isCompact_biUnion fun x _ ↦ hC_comp x
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hF_cover : F ⊆ ⋃ γ : Γ, F ∩ (γ • K) := fun y hy ↦ by
    have hy_mem : Quotient.mk (QuotientGroup.rightRel Γ) y ∈
        ⋃ x ∈ s, Quotient.mk (QuotientGroup.rightRel Γ) '' interior (C x) :=
      hs (Set.mem_univ _)
    simp only [Set.mem_iUnion, Set.mem_image] at hy_mem
    obtain ⟨x₀, hx₀, u, hu, hπu⟩ := hy_mem
    have hrel : y * u⁻¹ ∈ Γ := QuotientGroup.rightRel_apply.mp (Quotient.exact hπu)
    refine Set.mem_iUnion.mpr ⟨⟨y * u⁻¹, hrel⟩, hy, u, ?_, inv_mul_cancel_right y u⟩
    exact Set.mem_biUnion hx₀ (interior_subset hu)
  have hdisj : Pairwise (Disjoint on fun δ : Γ ↦ (δ • F) ∩ K) := fun _ _ hne ↦
    (pairwiseDisjoint_smul_borelFundamentalDomain Γ hne).mono
      Set.inter_subset_left Set.inter_subset_left
  have hmeas_piece : ∀ δ : Γ, MeasurableSet ((δ • F) ∩ K) := fun δ ↦ by
    have hpre : δ • F = (δ⁻¹ • ·) ⁻¹' F :=
      Set.ext fun x ↦ by simp [mem_smul_set_iff_inv_smul_mem]
    rw [hpre]
    exact (hF_meas.preimage (continuous_const_mul _).measurable).inter hK_meas
  have hlt : μ F < ∞ := by
    calc μ F ≤ μ (⋃ γ : Γ, F ∩ (γ • K)) := measure_mono hF_cover
      _ ≤ ∑' γ : Γ, μ (F ∩ (γ • K)) := measure_iUnion_le _
      _ = ∑' γ : Γ, μ ((γ⁻¹ • F) ∩ K) := by
          refine tsum_congr fun γ ↦ ?_
          have hpre : (γ⁻¹ • F) ∩ K = (γ • ·) ⁻¹' (F ∩ (γ • K)) := by
            ext z
            refine ⟨fun ⟨hzF, hzK⟩ ↦ ⟨?_, ⟨z, hzK, rfl⟩⟩, fun ⟨hzF, ⟨w, hwK, hwz⟩⟩ ↦ ?_⟩
            · simpa [mul_smul] using smul_mem_smul_set (a := γ) hzF
            · have hzw : z = w := smul_left_cancel γ hwz.symm
              refine ⟨?_, hzw ▸ hwK⟩
              simpa [mul_smul] using smul_mem_smul_set (a := γ⁻¹) hzF
          rw [hpre, measure_preimage_smul]
      _ = ∑' δ : Γ, μ ((δ • F) ∩ K) := (Equiv.inv Γ).tsum_eq (fun δ ↦ μ ((δ • F) ∩ K))
      _ = μ (⋃ δ : Γ, (δ • F) ∩ K) := (measure_iUnion hdisj hmeas_piece).symm
      _ ≤ μ K := measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
      _ < ∞ := hK_comp.measure_lt_top
  exact ⟨hpos, hlt⟩

private lemma isMulRightInvariant_of_cocompact_discrete [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (AutomorphicForm.RightCosetQuotient Γ)]
    (μ : Measure G) [Measure.IsHaarMeasure μ] :
    μ.IsMulRightInvariant := by
  have _ : Countable Γ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have _ : MeasurableConstSMul Γ G := ⟨fun γ ↦ (continuous_const_mul (γ : G)).measurable⟩
  have _ : SMulInvariantMeasure Γ G μ := ⟨fun γ s _ ↦ measure_preimage_mul μ (γ : G) s⟩
  refine ⟨fun g₀ ↦ ?_⟩
  let ν : Measure G := Measure.map (· * g₀) μ
  have _ : ν.IsMulLeftInvariant := ⟨fun h ↦ by
    have hcomm : (h * ·) ∘ (· * g₀) = (· * g₀) ∘ (h * ·) :=
      funext fun x ↦ (mul_assoc h x g₀).symm
    dsimp only [ν]
    rw [Measure.map_map (measurable_const_mul h) (measurable_mul_const g₀), hcomm,
      ← Measure.map_map (measurable_mul_const g₀) (measurable_const_mul h),
      MeasureTheory.map_mul_left_eq_self μ h]⟩
  have _ : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    rw [Measure.map_apply (measurable_mul_const g₀) hK.isClosed.measurableSet]
    have hpre : (· * g₀) ⁻¹' K = (· * g₀⁻¹) '' K :=
      Set.ext fun x ↦ ⟨fun hx ↦ ⟨x * g₀, hx, by group⟩,
        fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy⟩
    rw [hpre]
    exact (hK.image (continuous_mul_const g₀⁻¹)).measure_lt_top⟩
  have _ : Measure.Regular ν := Measure.Regular.map (Homeomorph.mulRight g₀)
  obtain ⟨K₀⟩ := PositiveCompacts.nonempty' (α := G)
  have _ : SMulInvariantMeasure Γ G (Measure.haarMeasure K₀) :=
    ⟨fun γ s _ ↦ measure_preimage_mul (Measure.haarMeasure K₀) (γ : G) s⟩
  obtain ⟨hK₀_pos, hK₀_lt⟩ :=
    borelFundamentalDomain_pos_and_lt_top Γ (Measure.haarMeasure K₀)
  have hμ_eq := Measure.haarMeasure_unique μ K₀
  have hν_eq := Measure.haarMeasure_unique ν K₀
  let Fg : Set G := (· * g₀) '' borelFundamentalDomain Γ
  have hFg_pre : Fg = (· * g₀⁻¹) ⁻¹' borelFundamentalDomain Γ :=
    Set.ext fun y ↦ ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx,
      fun hy ↦ ⟨y * g₀⁻¹, hy, by group⟩⟩
  have hFg_meas : MeasurableSet Fg :=
    hFg_pre ▸ (measurableSet_borelFundamentalDomain Γ).preimage (measurable_mul_const g₀⁻¹)
  have hν_Fg : ν Fg = μ (borelFundamentalDomain Γ) := by
    rw [Measure.map_apply (measurable_mul_const g₀) hFg_meas,
      Set.preimage_image_eq _ (mul_left_injective g₀)]
  have hμ_Fg : μ Fg = μ (borelFundamentalDomain Γ) :=
    (isFundamentalDomain_mul_right_borel Γ μ g₀).measure_eq
      (isFundamentalDomain_borelFundamentalDomain Γ μ)
  have hK₀_Fg : Measure.haarMeasure K₀ Fg = Measure.haarMeasure K₀ (borelFundamentalDomain Γ) :=
    (isFundamentalDomain_mul_right_borel Γ (Measure.haarMeasure K₀) g₀).measure_eq
      (isFundamentalDomain_borelFundamentalDomain Γ (Measure.haarMeasure K₀))
  have h1 : ν Fg = ν K₀ * Measure.haarMeasure K₀ Fg := by conv_lhs => rw [hν_eq]; simp
  have h2 : μ Fg = μ K₀ * Measure.haarMeasure K₀ Fg := by conv_lhs => rw [hμ_eq]; simp
  have heq_mul : ν K₀ * Measure.haarMeasure K₀ (borelFundamentalDomain Γ) =
      μ K₀ * Measure.haarMeasure K₀ (borelFundamentalDomain Γ) := by
    rw [← hK₀_Fg, ← h1, ← h2, hν_Fg, hμ_Fg]
  have hc_eq : ν K₀ = μ K₀ := (ENNReal.mul_left_inj hK₀_pos.ne' hK₀_lt.ne).mp heq_mul
  change ν = μ
  rw [hν_eq, hc_eq, ← hμ_eq]

/-- **Canonical Normalized Right-Invariant Borel Haar Probability Measure on a Compact Discrete
Right-Coset Quotient**: for any discrete cocompact subgroup $\Gamma$ of a second-countable locally
compact Hausdorff group $G$, normalizes the pushforward of Haar measure restricted to Mackey's
Borel fundamental domain `borelFundamentalDomain Γ`. -/
def compactSpaceRightCosetQuotientProbMeasure (Γ : Subgroup G) [DiscreteTopology Γ]
    [MeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)] :
    Measure (AutomorphicForm.RightCosetQuotient Γ) :=
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let K₀ : PositiveCompacts G := Classical.choice PositiveCompacts.nonempty'
  let μG : Measure G := Measure.haarMeasure K₀
  let F : Set G := borelFundamentalDomain Γ
  (μG F)⁻¹ • ((μG.restrict F).map (Quotient.mk (QuotientGroup.rightRel Γ)))

/-- **Probability, Open-Positivity, and Right-$G$-Invariance of
`compactSpaceRightCosetQuotientProbMeasure`**. -/
theorem compactSpace_rightCosetQuotient_isRightInvariantProb (Γ : Subgroup G) [DiscreteTopology Γ]
    [CompactSpace (AutomorphicForm.RightCosetQuotient Γ)]
    [MeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)]
    [BorelSpace (AutomorphicForm.RightCosetQuotient Γ)] :
    IsProbabilityMeasure (compactSpaceRightCosetQuotientProbMeasure Γ) ∧
      IsFiniteMeasure (compactSpaceRightCosetQuotientProbMeasure Γ) ∧
      Measure.IsOpenPosMeasure (compactSpaceRightCosetQuotientProbMeasure Γ) ∧
      AutomorphicForm.IsRightInvariantCosetMeasure Γ
        (compactSpaceRightCosetQuotientProbMeasure Γ) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : Setoid G := QuotientGroup.rightRel Γ
  have _ : Countable Γ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have _ : MeasurableConstSMul Γ G := ⟨fun γ ↦ (continuous_const_mul (γ : G)).measurable⟩
  let K₀ : PositiveCompacts G := Classical.choice PositiveCompacts.nonempty'
  let μG : Measure G := Measure.haarMeasure K₀
  have _ : SMulInvariantMeasure Γ G μG := ⟨fun γ s _ ↦ measure_preimage_mul μG (γ : G) s⟩
  have _ : μG.IsMulRightInvariant := isMulRightInvariant_of_cocompact_discrete Γ μG
  let F : Set G := borelFundamentalDomain Γ
  have hF_meas : MeasurableSet F := measurableSet_borelFundamentalDomain Γ
  obtain ⟨hF_pos, hF_lt⟩ := borelFundamentalDomain_pos_and_lt_top Γ μG
  let π : G → AutomorphicForm.RightCosetQuotient Γ := Quotient.mk (QuotientGroup.rightRel Γ)
  have hπ_cont : Continuous π := continuous_quot_mk
  have hπ_meas : Measurable π := hπ_cont.measurable
  -- Step 1: Probability and finite measure
  have hprob : IsProbabilityMeasure (compactSpaceRightCosetQuotientProbMeasure Γ) := ⟨by
    change ((μG F)⁻¹ • ((μG.restrict F).map π)) Set.univ = 1
    rw [smul_apply, smul_eq_mul, Measure.map_apply hπ_meas MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hF_pos.ne' hF_lt.ne]⟩
  have _ : IsProbabilityMeasure (compactSpaceRightCosetQuotientProbMeasure Γ) := hprob
  -- Step 2: Open-positivity via left Γ-translates covering π ⁻¹' U
  have hopen : Measure.IsOpenPosMeasure (compactSpaceRightCosetQuotientProbMeasure Γ) :=
    ⟨fun U hU hne ↦ by
      obtain ⟨z₀, hz₀⟩ := hne
      obtain ⟨x₀, rfl⟩ := Quotient.exists_rep z₀
      have hpre_open : IsOpen (π ⁻¹' U) := hU.preimage hπ_cont
      have hU_pos : 0 < μG (π ⁻¹' U) := hpre_open.measure_pos μG ⟨x₀, hz₀⟩
      have hcov_U : π ⁻¹' U ⊆ ⋃ γ : Γ, γ • (π ⁻¹' U ∩ F) := fun y hy ↦ by
        obtain ⟨γ, hγ, _⟩ := existsUnique_mul_mem_borelFundamentalDomain Γ y
        refine Set.mem_iUnion.mpr ⟨γ⁻¹, (γ : G) * y, ⟨?_, hγ⟩, by simp [Subgroup.smul_def]⟩
        have heq : π ((γ : G) * y) = π y := Quotient.sound (QuotientGroup.rightRel_apply.mpr <| by
          rw [show y * ((γ : G) * y)⁻¹ = ((γ⁻¹ : Γ) : G) by rw [Subgroup.coe_inv]; group]
          exact (γ⁻¹ : Γ).2)
        change π ((γ : G) * y) ∈ U
        rwa [heq]
      have hpos_inter : μG (π ⁻¹' U ∩ F) ≠ 0 := fun h0 ↦ by
        have hzero : μG (π ⁻¹' U) = 0 := by
          refine nonpos_iff_eq_zero.mp
            ((measure_mono hcov_U).trans ((measure_iUnion_le _).trans ?_))
          have hterm : ∀ γ : Γ, μG (γ • (π ⁻¹' U ∩ F)) = 0 := fun γ ↦ by
            have hp : γ • (π ⁻¹' U ∩ F) = (γ⁻¹ • ·) ⁻¹' (π ⁻¹' U ∩ F) :=
              Set.ext fun x ↦ by simp [mem_smul_set_iff_inv_smul_mem]
            rw [hp, measure_preimage_smul, h0]
          simp_rw [hterm, tsum_zero]
          exact le_rfl
        exact hU_pos.ne' hzero
      change ((μG F)⁻¹ * ((μG.restrict F).map π U)) ≠ 0
      rw [Measure.map_apply hπ_meas hU.measurableSet,
        Measure.restrict_apply (hU.measurableSet.preimage hπ_meas)]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hF_lt.ne) hpos_inter⟩
  -- Step 3: Right G-invariance from two-sided invariance of μG and fundamental-domain partition
  refine ⟨hprob, inferInstance, hopen, fun g₀ ↦ ?_⟩
  have hrm_meas : Measurable (AutomorphicForm.rightMulCoset Γ g₀) :=
    (isQuotientMap_quotient_mk'.continuous_iff.mpr
      (hπ_cont.comp (continuous_mul_const g₀))).measurable
  ext A hA
  change (((μG F)⁻¹ • ((μG.restrict F).map π)).map (AutomorphicForm.rightMulCoset Γ g₀)) A =
    ((μG F)⁻¹ • ((μG.restrict F).map π)) A
  rw [Measure.map_apply hrm_meas hA, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.map_apply hπ_meas (hA.preimage hrm_meas), Measure.map_apply hπ_meas hA,
    Measure.restrict_apply ((hA.preimage hrm_meas).preimage hπ_meas),
    Measure.restrict_apply (hA.preimage hπ_meas)]
  congr 1
  let B : Set G := π ⁻¹' A
  have hB_meas : MeasurableSet B := hA.preimage hπ_meas
  have hB_left : ∀ (γ : Γ) (x : G), (γ : G) * x ∈ B ↔ x ∈ B := fun γ x ↦ by
    have heq : π ((γ : G) * x) = π x := Quotient.sound (QuotientGroup.rightRel_apply.mpr <| by
      rw [show x * ((γ : G) * x)⁻¹ = ((γ⁻¹ : Γ) : G) by rw [Subgroup.coe_inv]; group]
      exact (γ⁻¹ : Γ).2)
    change π ((γ : G) * x) ∈ A ↔ π x ∈ A
    rw [heq]
  have hshift : μG (π ⁻¹' (AutomorphicForm.rightMulCoset Γ g₀ ⁻¹' A) ∩ F) =
      μG (B ∩ ((· * g₀) '' F)) := by
    have hpre_eq : π ⁻¹' (AutomorphicForm.rightMulCoset Γ g₀ ⁻¹' A) ∩ F =
        (· * g₀) ⁻¹' (B ∩ ((· * g₀) '' F)) := by
      ext x
      refine ⟨fun ⟨hxA, hxF⟩ ↦ ⟨hxA, x, hxF, rfl⟩,
        fun ⟨hxA, y, hyF, hyx⟩ ↦ ⟨hxA, (mul_left_injective g₀ hyx) ▸ hyF⟩⟩
    have hFg_pre : (· * g₀) '' F = (· * g₀⁻¹) ⁻¹' F :=
      Set.ext fun y ↦ ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx,
        fun hy ↦ ⟨y * g₀⁻¹, hy, by group⟩⟩
    have hmeas_rhs : MeasurableSet (B ∩ ((· * g₀) '' F)) :=
      hB_meas.inter (hFg_pre ▸ hF_meas.preimage (measurable_mul_const g₀⁻¹))
    rw [hpre_eq, ← Measure.map_apply (measurable_mul_const g₀) hmeas_rhs,
      MeasureTheory.map_mul_right_eq_self μG g₀]
  rw [hshift]
  let Fg : Set G := (· * g₀) '' F
  have hFg_meas : MeasurableSet Fg := by
    have hp : Fg = (· * g₀⁻¹) ⁻¹' F :=
      Set.ext fun y ↦ ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx,
        fun hy ↦ ⟨y * g₀⁻¹, hy, by group⟩⟩
    exact hp ▸ hF_meas.preimage (measurable_mul_const g₀⁻¹)
  have hFg_uniq : ∀ x : G, ∃! δ : Γ, δ • x ∈ Fg := fun x ↦ by
    obtain ⟨δ, hδ, huniq⟩ := existsUnique_mul_mem_borelFundamentalDomain Γ (x * g₀⁻¹)
    refine ⟨δ, ⟨((δ : G) * x) * g₀⁻¹, by simpa [mul_assoc] using hδ, by
      change (((δ : G) * x) * g₀⁻¹) * g₀ = (δ : G) * x; group⟩, fun γ hγ ↦ huniq γ ?_⟩
    rcases hγ with ⟨y, hy, hyx⟩
    have hyx' : y * g₀ = (γ : G) * x := hyx
    have hy_eq : y = (γ : G) * (x * g₀⁻¹) := by
      calc y = (y * g₀) * g₀⁻¹ := by group
        _ = ((γ : G) * x) * g₀⁻¹ := by rw [hyx']
        _ = (γ : G) * (x * g₀⁻¹) := by group
    exact hy_eq ▸ hy
  have hpart₁ : B ∩ Fg = ⋃ γ : Γ, (B ∩ Fg) ∩ (γ • F) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    have hx_mem : x ∈ ⋃ γ : Γ, γ • F := by
      rw [iUnion_smul_borelFundamentalDomain Γ]
      exact Set.mem_univ x
    obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp hx_mem
    exact ⟨γ, hx, hγ⟩
  have hpart₂ : B ∩ F = ⋃ δ : Γ, (B ∩ F) ∩ (δ • Fg) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨δ, hδ, _⟩ := hFg_uniq x
    exact ⟨δ⁻¹, hx, (mem_smul_set_iff_inv_smul_mem).mpr (by simpa using hδ)⟩
  have hdisj₁ : Pairwise (Disjoint on fun γ : Γ ↦ (B ∩ Fg) ∩ (γ • F)) := fun _ _ hne ↦
    (pairwiseDisjoint_smul_borelFundamentalDomain Γ hne).mono
      Set.inter_subset_right Set.inter_subset_right
  have hdisj₂ : Pairwise (Disjoint on fun δ : Γ ↦ (B ∩ F) ∩ (δ • Fg)) := fun δ₁ δ₂ hne ↦ by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨_, ⟨y₁, hy₁, rfl⟩⟩ ⟨_, ⟨y₂, hy₂, hxy⟩⟩
    apply hne
    have hxy' : δ₂ • y₂ = δ₁ • y₁ := hxy
    have h₁ : (1 : Γ) • y₁ ∈ Fg := by simpa using hy₁
    have h₂ : (δ₂⁻¹ * δ₁) • y₁ ∈ Fg := by
      rw [mul_smul, ← hxy', inv_smul_smul]
      exact hy₂
    exact (inv_mul_eq_one.mp ((hFg_uniq y₁).unique h₂ h₁)).symm
  have hmeas₁ : ∀ γ : Γ, MeasurableSet ((B ∩ Fg) ∩ (γ • F)) := fun γ ↦ by
    have hp : γ • F = (γ⁻¹ • ·) ⁻¹' F := Set.ext fun x ↦ by simp [mem_smul_set_iff_inv_smul_mem]
    exact (hB_meas.inter hFg_meas).inter (hp ▸ hF_meas.preimage (continuous_const_mul _).measurable)
  have hmeas₂ : ∀ δ : Γ, MeasurableSet ((B ∩ F) ∩ (δ • Fg)) := fun δ ↦ by
    have hp : δ • Fg = (δ⁻¹ • ·) ⁻¹' Fg := Set.ext fun x ↦ by simp [mem_smul_set_iff_inv_smul_mem]
    exact (hB_meas.inter hF_meas).inter (hp ▸ hFg_meas.preimage (continuous_const_mul _).measurable)
  rw [hpart₁, measure_iUnion hdisj₁ hmeas₁, hpart₂, measure_iUnion hdisj₂ hmeas₂,
    ← (Equiv.inv Γ).tsum_eq (fun δ ↦ μG ((B ∩ F) ∩ (δ • Fg)))]
  refine tsum_congr fun γ ↦ ?_
  have hpre_piece : (B ∩ F) ∩ (γ⁻¹ • Fg) = (γ • ·) ⁻¹' ((B ∩ Fg) ∩ (γ • F)) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Subgroup.smul_def, smul_eq_mul]
    rw [hB_left γ z]
    refine ⟨fun ⟨⟨hzB, hzF⟩, hzFg⟩ ↦ ⟨⟨hzB, ?_⟩, z, hzF, rfl⟩,
      fun ⟨⟨hzB, hzFg⟩, ⟨w, hwF, hwz⟩⟩ ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := hzFg
      simpa [Subgroup.smul_def, mul_assoc] using hu
    · have hzw : z = w := mul_left_cancel hwz.symm
      exact ⟨⟨hzB, hzw ▸ hwF⟩, (γ : G) * z, hzFg, by simp⟩
  change μG (B ∩ Fg ∩ γ • F) = μG (B ∩ F ∩ γ⁻¹ • Fg)
  rw [hpre_piece, measure_preimage_smul]

/-- **Uniqueness of Right-$G$-Invariant Borel Probability Measure on Compact Discrete Quotients**:
any right-$G$-invariant Borel probability measure on $\Gamma \backslash G$ coincides with
`compactSpaceRightCosetQuotientProbMeasure Γ`. -/
theorem compactSpace_rightCosetQuotient_probMeasure_unique (Γ : Subgroup G) [DiscreteTopology Γ]
    [CompactSpace (AutomorphicForm.RightCosetQuotient Γ)]
    [MeasurableSpace (AutomorphicForm.RightCosetQuotient Γ)]
    [BorelSpace (AutomorphicForm.RightCosetQuotient Γ)]
    (μ : Measure (AutomorphicForm.RightCosetQuotient Γ)) [IsProbabilityMeasure μ]
    (hinv : AutomorphicForm.IsRightInvariantCosetMeasure Γ μ) :
    μ = compactSpaceRightCosetQuotientProbMeasure Γ := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : Setoid G := QuotientGroup.rightRel Γ
  have hπ_cont : Continuous (Quotient.mk (QuotientGroup.rightRel Γ)) := continuous_quot_mk
  have hrm_cont : ∀ g : G, Continuous (AutomorphicForm.rightMulCoset Γ g) := fun g ↦
    isQuotientMap_quotient_mk'.continuous_iff.mpr (hπ_cont.comp (continuous_mul_const g))
  have hrm_img : ∀ (g : G) (U : Set (AutomorphicForm.RightCosetQuotient Γ)),
      AutomorphicForm.rightMulCoset Γ g '' U = AutomorphicForm.rightMulCoset Γ g⁻¹ ⁻¹' U :=
    fun g U ↦ Set.ext fun z ↦
      ⟨fun ⟨w, hw, hwz⟩ ↦ by
        subst hwz
        change AutomorphicForm.rightMulCoset Γ g⁻¹ (AutomorphicForm.rightMulCoset Γ g w) ∈ U
        rwa [← AutomorphicForm.rightMulCoset_mul, mul_inv_cancel,
          AutomorphicForm.rightMulCoset_one],
      fun hz ↦ ⟨AutomorphicForm.rightMulCoset Γ g⁻¹ z, hz, by
        rw [← AutomorphicForm.rightMulCoset_mul, inv_mul_cancel,
          AutomorphicForm.rightMulCoset_one]⟩⟩
  have hrm_open : ∀ g : G, IsOpenMap (AutomorphicForm.rightMulCoset Γ g) := fun g U hU ↦
    hrm_img g U ▸ hU.preimage (hrm_cont g⁻¹)
  have _ : Measure.IsOpenPosMeasure μ := ⟨fun U hU hne ↦ by
    obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep z₀
    have hcov : (⋃ g : G, AutomorphicForm.rightMulCoset Γ g '' U) = Set.univ := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
      obtain ⟨y, rfl⟩ := Quotient.exists_rep z
      exact ⟨x₀⁻¹ * y, Quotient.mk _ x₀, hz₀, by simp⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun g : G ↦ AutomorphicForm.rightMulCoset Γ g '' U)
      (fun g ↦ hrm_open g U hU)
      (by rw [hcov])
    intro h0
    have hle0 : (1 : ℝ≥0∞) ≤ 0 := by
      calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
        _ ≤ μ (⋃ g ∈ s, AutomorphicForm.rightMulCoset Γ g '' U) := measure_mono hs
        _ ≤ ∑ g ∈ s, μ (AutomorphicForm.rightMulCoset Γ g '' U) := measure_biUnion_finset_le s _
        _ = 0 := Finset.sum_eq_zero fun g _ ↦ by
            rw [hrm_img g U, ← Measure.map_apply (hrm_cont g⁻¹).measurable hU.measurableSet,
              hinv g⁻¹, h0]
    exact one_ne_zero (nonpos_iff_eq_zero.mp hle0)⟩
  obtain ⟨hprob₀, _, hopen₀, hinv₀⟩ := compactSpace_rightCosetQuotient_isRightInvariantProb Γ
  have _ : IsProbabilityMeasure (compactSpaceRightCosetQuotientProbMeasure Γ) := hprob₀
  have _ : Measure.IsOpenPosMeasure (compactSpaceRightCosetQuotientProbMeasure Γ) := hopen₀
  open PaperLib.NumberTheory.Automorphic.SphericalSatake in
  obtain ⟨c, _, hc_eq⟩ := exists_pos_smul_eq_of_discrete Γ
    (compactSpaceRightCosetQuotientProbMeasure Γ) μ hinv₀ hinv
  have hc1 : (c : ℝ≥0∞) = 1 := by
    have hev := congrArg (fun ν : Measure _ ↦ ν Set.univ) hc_eq
    simpa [smul_apply, smul_eq_mul, measure_univ] using hev.symm
  rw [hc_eq, ENNReal.smul_def, hc1, one_smul]

end GeneralCocompactHaar

/-- Adelic unitary double-coset class set
$\mathrm{U}(J)(E) \backslash \mathrm{U}(J)(\mathbb{A}_{E^+}) / K$ for a subgroup
$K \le \mathrm{U}(J)(\mathbb{A}_{E^+})$ over a CM number field $E$. -/
abbrev anisotropicClassSet {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E)
    (K : Subgroup (cmUnitaryGroup E J
      (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)))) : Type _ :=
  DoubleCosetQuotient (cmRatToAdelicU J).range K

/-- **Compact Polish Hausdorff Structure on Anisotropic Unitary Quotients**: for any CM number field
$E$ and any $J \in \mathrm{M}_n(E)$, equipped with `cmUnitaryQuotientTopology E J`, the automorphic
quotient $\mathrm{U}(J)(E) \backslash \mathrm{U}(J)(\mathbb{A}_{E^+})$ is unconditionally Hausdorff,
locally compact, second-countable, and Polish; hence whenever it is compact, it is a compact Polish
Hausdorff space. -/
theorem compactSpace_rightCosetQuotient_cmUnitary_polish (E : Type*) [Field E] [NumberField E]
    [IsCMField E] {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    let _ := cmUnitaryQuotientTopology E J
    T2Space (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) ∧
      LocallyCompactSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) ∧
      SecondCountableTopology (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) ∧
      PolishSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) := by
  let _ := cmAdelicTensorTopology E
  have _ : IsTopologicalGroup _ := isTopologicalGroup_cmAdelicUnitary E J
  have _ : T2Space _ := t2Space_cmAdelicUnitary E J
  have _ : LocallyCompactSpace _ := locallyCompactSpace_cmAdelicUnitary E J
  have _ : SecondCountableTopology _ := secondCountableTopology_cmAdelicUnitary E J
  have _ : DiscreteTopology (cmRatToAdelicU J).range := discreteTopology_range_cmRatToAdelicU E J
  open PaperLib.NumberTheory.Automorphic.SphericalSatake in
  have ht2 : T2Space (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) :=
    t2Space_rightCosetQuotient (cmRatToAdelicU J).range
  open PaperLib.NumberTheory.Automorphic.SphericalSatake in
  have hlc : LocallyCompactSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) :=
    locallyCompactSpace_rightCosetQuotient (cmRatToAdelicU J).range
  open PaperLib.NumberTheory.Automorphic.SphericalSatake in
  have hsc :
      SecondCountableTopology (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) :=
    secondCountableTopology_rightCosetQuotient (cmRatToAdelicU J).range
  exact ⟨ht2, hlc, hsc, TopologicalSpace.polishSpace_of_locallyCompact_secondCountable _⟩

/-- **Finite Unitary Class Set $\implies$ Compact Polish Hausdorff Unitary Quotient** (Borel 1963;
Labesse 2011, §2): for any Hermitian matrix $J \in \mathrm{M}_n(E)$ over a CM field $E$ (in
particular any totally definite form) and any compact subgroup
$K \le \mathrm{U}(J)(\mathbb{A}_{E^+})$ with `Finite (anisotropicClassSet J K)`,
$\mathrm{U}(J)(E) \backslash \mathrm{U}(J)(\mathbb{A}_{E^+})$ is compact, Hausdorff,
second-countable, and Polish. -/
theorem compactSpace_rightCosetQuotient_cmUnitary_of_finite_anisotropicClassSet (E : Type*)
    [Field E] [NumberField E] [IsCMField E] {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    let _ := cmAdelicTensorTopology E
    let _ := cmUnitaryQuotientTopology E J
    ∀ {K : Subgroup (cmUnitaryGroup E J
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)))},
      IsCompact (K : Set (cmUnitaryGroup E J
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)))) →
      Finite (anisotropicClassSet J K) →
      CompactSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) ∧
        T2Space (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) ∧
        SecondCountableTopology (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) ∧
        PolishSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) := by
  dsimp only
  let _ := cmAdelicTensorTopology E
  intro K hK hfin
  have _ : IsTopologicalGroup _ := isTopologicalGroup_cmAdelicUnitary E J
  have hcomp : CompactSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) :=
    compactSpace_rightCosetQuotient_of_finite_doubleCoset (cmRatToAdelicU J).range K hK hfin
  obtain ⟨ht2, _, hsc, hpol⟩ := compactSpace_rightCosetQuotient_cmUnitary_polish E J
  exact ⟨hcomp, ht2, hsc, hpol⟩

/-- **Equivalence between Unitary Class-Set Finiteness and Automorphic Quotient Compactness** for
any compact open level subgroup $K \le \mathrm{U}(J)(\mathbb{A}_{E^+})$. -/
theorem anisotropicClassSet_finite_iff_compactSpace_cmUnitary (E : Type*) [Field E]
    [NumberField E] [IsCMField E] {n : ℕ} (J : Matrix (Fin n) (Fin n) E) :
    let _ := cmAdelicTensorTopology E
    let _ := cmUnitaryQuotientTopology E J
    ∀ (K : Subgroup (cmUnitaryGroup E J
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)))),
      IsCompact (K : Set (cmUnitaryGroup E J
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)))) →
      IsOpen (K : Set (cmUnitaryGroup E J
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)))) →
      (Finite (anisotropicClassSet J K) ↔
        CompactSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range)) := by
  dsimp only
  let _ := cmAdelicTensorTopology E
  intro K hK_comp hK_open
  have _ : IsTopologicalGroup _ := isTopologicalGroup_cmAdelicUnitary E J
  exact (compactSpace_rightCosetQuotient_iff_finite_doubleCoset
    (cmRatToAdelicU J).range K hK_comp hK_open).symm

/-- Canonical normalized right-$\mathrm{U}(J)(\mathbb{A}_{E^+})$-invariant Borel Haar probability
measure on a compact automorphic unitary quotient
$\mathrm{U}(J)(E) \backslash \mathrm{U}(J)(\mathbb{A}_{E^+})$ at arbitrary rank $n \in
\mathbb{N}$. -/
def anisotropicClassSetProbMeasure (E : Type*) [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) :
    @Measure (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range)
      (cmUnitaryQuotientMeasurableSpace E J) :=
  let _ := cmAdelicTensorTopology E
  let _ := cmUnitaryQuotientMeasurableSpace E J
  have _ : IsTopologicalGroup _ := isTopologicalGroup_cmAdelicUnitary E J
  have _ : T2Space _ := t2Space_cmAdelicUnitary E J
  have _ : LocallyCompactSpace _ := locallyCompactSpace_cmAdelicUnitary E J
  have _ : SecondCountableTopology _ := secondCountableTopology_cmAdelicUnitary E J
  have _ : DiscreteTopology (cmRatToAdelicU J).range := discreteTopology_range_cmRatToAdelicU E J
  compactSpaceRightCosetQuotientProbMeasure (cmRatToAdelicU J).range

/-- **Probability, Open-Positivity, Right-Invariance, and Uniqueness of
`anisotropicClassSetProbMeasure`**. -/
theorem anisotropicClassSet_isRightInvariantProb (E : Type*) [Field E] [NumberField E]
    [IsCMField E] {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    [hcomp : @CompactSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range)
      (cmUnitaryQuotientTopology E J)] :
    let _ := cmAdelicTensorTopology E
    let _ := cmUnitaryQuotientMeasurableSpace E J
    IsProbabilityMeasure (anisotropicClassSetProbMeasure E J) ∧
      IsFiniteMeasure (anisotropicClassSetProbMeasure E J) ∧
      Measure.IsOpenPosMeasure (anisotropicClassSetProbMeasure E J) ∧
      AutomorphicForm.IsRightInvariantCosetMeasure (cmRatToAdelicU J).range
        (anisotropicClassSetProbMeasure E J) ∧
      ∀ (μ : Measure (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range)),
        IsProbabilityMeasure μ →
        AutomorphicForm.IsRightInvariantCosetMeasure (cmRatToAdelicU J).range μ →
        μ = anisotropicClassSetProbMeasure E J := by
  dsimp only
  let _ := cmAdelicTensorTopology E
  let _ := cmUnitaryQuotientMeasurableSpace E J
  have _ : BorelSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) := ⟨rfl⟩
  have _ : IsTopologicalGroup _ := isTopologicalGroup_cmAdelicUnitary E J
  have _ : T2Space _ := t2Space_cmAdelicUnitary E J
  have _ : LocallyCompactSpace _ := locallyCompactSpace_cmAdelicUnitary E J
  have _ : SecondCountableTopology _ := secondCountableTopology_cmAdelicUnitary E J
  have _ : DiscreteTopology (cmRatToAdelicU J).range := discreteTopology_range_cmRatToAdelicU E J
  have _ : CompactSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) := hcomp
  obtain ⟨hp, hf, ho, hi⟩ :=
    compactSpace_rightCosetQuotient_isRightInvariantProb (cmRatToAdelicU J).range
  exact ⟨hp, hf, ho, hi, fun μ _ hμ ↦
    compactSpace_rightCosetQuotient_probMeasure_unique (cmRatToAdelicU J).range μ hμ⟩

/-- **Unconditional Rank-One Class-Set Finiteness**: for any CM number field $E$, any
$J \in \mathrm{M}_1(E)$ with $\det J \in E^\times$, and every open subgroup
$K \le \mathrm{U}(J)(\mathbb{A}_{E^+})$, the double-coset class set `anisotropicClassSet J K` is
finite. -/
theorem anisotropicClassSet_finite_rankOne (E : Type*) [Field E] [NumberField E] [IsCMField E]
    {J : Matrix (Fin 1) (Fin 1) E} (hJ : IsUnit J.det) :
    let _ := cmAdelicTensorTopology E
    ∀ (K : Subgroup (cmUnitaryGroup E J
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)))),
      IsOpen (K : Set (cmUnitaryGroup E J
        (AdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)))) →
      Finite (anisotropicClassSet J K) := by
  dsimp only
  let _ := cmAdelicTensorTopology E
  intro K hK
  have _ : IsTopologicalGroup _ := isTopologicalGroup_cmAdelicUnitary E J
  have _ : CompactSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) :=
    compactSpace_rankOneUnitaryQuotient E hJ
  exact finite_doubleCosetQuotient_of_compact_isOpen (cmRatToAdelicU J).range K hK

/-- At rank $n = 1$, the general cocompact measure `anisotropicClassSetProbMeasure` agrees
identically with `rankOneUnitaryQuotientProbMeasure`. -/
theorem anisotropicClassSet_probMeasure_eq_rankOne (E : Type*) [Field E] [NumberField E]
    [IsCMField E] {J : Matrix (Fin 1) (Fin 1) E} (hJ : IsUnit J.det) :
    anisotropicClassSetProbMeasure E J = rankOneUnitaryQuotientProbMeasure E hJ := by
  let _ := cmAdelicTensorTopology E
  let _ := cmUnitaryQuotientMeasurableSpace E J
  have _ : CompactSpace (AutomorphicForm.RightCosetQuotient (cmRatToAdelicU J).range) :=
    compactSpace_rankOneUnitaryQuotient E hJ
  obtain ⟨hprob₁, _, _, hinv₁⟩ := isRightInvariant_rankOneUnitaryQuotientProbMeasure E hJ
  exact ((anisotropicClassSet_isRightInvariantProb E J).2.2.2.2
    (rankOneUnitaryQuotientProbMeasure E hJ) hprob₁ hinv₁).symm

end AnisotropicQuotientHaar

/-! ### 4. Concrete Higher-Rank Gaussian CM Realizations and Sharpness Counterexamples -/

section RealizationsAndSharpness

private lemma fin_two_cases_aqc (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma fin_three_cases_aqc (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

/-- Rank-$3$ diagonal matrix $\mathrm{diag}(1, 2, 3)$ over the Gaussian CM field
$\mathbb{Q}(\zeta_4)$ is a totally definite Hermitian matrix. -/
theorem archUnitaryGroup_isTotallyDefinite_gaussianRat_diag_one_two_three :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    IsTotallyDefiniteHermitianMatrix
      (Matrix.diagonal ![1, 2, 3] : Matrix (Fin 3) (Fin 3) (CyclotomicField 4 ℚ)) := by
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  refine (isTotallyDefiniteHermitianMatrix_iff _).mpr
    ⟨by omega, ?_, ?_, fun τ ↦ ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij
      rcases fin_three_cases_aqc i with rfl | rfl | rfl <;> simp [Matrix.diagonal]
    · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
  · rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  · rw [show (Matrix.diagonal ![1, 2, 3] : Matrix (Fin 3) (Fin 3) (CyclotomicField 4 ℚ)).map τ =
        Matrix.diagonal ![(1 : ℂ), (2 : ℂ), (3 : ℂ)] from Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        rcases fin_three_cases_aqc i with rfl | rfl | rfl
        · simp
        · simp [map_ofNat]
        · simp [map_ofNat]
      · simp [hij]]
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    rcases fin_three_cases_aqc i with rfl | rfl | rfl <;> norm_num

/-- **Rank-$2$ Gaussian CM Archimedean Unitary Compactness**: for $J = \mathrm{diag}(1, 2)$ over
$\mathbb{Q}(\zeta_4)$, $\mathrm{U}(\tau(J))$ is compact at every $\tau$ and the archimedean product
$\prod_\tau \mathrm{U}(\tau(J))$ is compact. -/
theorem archUnitaryGroup_compactSpace_gaussianRat_diag_one_two :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    let J : Matrix (Fin 2) (Fin 2) (CyclotomicField 4 ℚ) := Matrix.diagonal ![1, 2]
    (∀ τ : CyclotomicField 4 ℚ →+* ℂ, CompactSpace (UnitarySimilitude.U (J.map τ))) ∧
      CompactSpace (archUnitaryGroupProduct (CyclotomicField 4 ℚ) J) := by
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  have hJ := isTotallyDefinite_gaussianRat_diag_one_two
  exact ⟨archUnitaryGroup_compactSpace_map_of_isTotallyDefinite hJ,
    archUnitaryGroupProduct_compactSpace_of_isTotallyDefinite hJ⟩

/-- **Rank-$3$ Gaussian CM Archimedean Unitary Compactness and Non-Triviality**: for
$J = \mathrm{diag}(1, 2, 3)$ over $\mathbb{Q}(\zeta_4)$ ($n = 3$), $\mathrm{U}(\tau(J))$ is compact
at every complex embedding $\tau$, the archimedean product $\prod_\tau \mathrm{U}(\tau(J))$ is
compact, and $\mathrm{U}(J)(\mathbb{Q}(\zeta_4))$ contains explicit non-identity elements. -/
theorem archUnitaryGroup_compactSpace_gaussianRat_diag_one_two_three :
    let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
    let J : Matrix (Fin 3) (Fin 3) (CyclotomicField 4 ℚ) := Matrix.diagonal ![1, 2, 3]
    (∀ τ : CyclotomicField 4 ℚ →+* ℂ, CompactSpace (UnitarySimilitude.U (J.map τ))) ∧
      CompactSpace (archUnitaryGroupProduct (CyclotomicField 4 ℚ) J) ∧
      ∃ γ : UnitarySimilitude.U J, γ ≠ 1 := by
  let _ : IsCMField (CyclotomicField 4 ℚ) := isCMField_gaussianRat
  let J : Matrix (Fin 3) (Fin 3) (CyclotomicField 4 ℚ) := Matrix.diagonal ![1, 2, 3]
  have hJ := archUnitaryGroup_isTotallyDefinite_gaussianRat_diag_one_two_three
  refine ⟨archUnitaryGroup_compactSpace_map_of_isTotallyDefinite hJ,
    archUnitaryGroupProduct_compactSpace_of_isTotallyDefinite hJ, ?_⟩
  let d₃ : Matrix (Fin 3) (Fin 3) (CyclotomicField 4 ℚ) := Matrix.diagonal ![-1, 1, -1]
  have hsq : d₃ * d₃ = 1 := Matrix.ext fun i j ↦ by
    dsimp only [d₃]
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      rcases fin_three_cases_aqc i with rfl | rfl | rfl <;> simp
    · simp [hij]
  let g₃ : GL (Fin 3) (CyclotomicField 4 ℚ) := ⟨d₃, d₃, hsq, hsq⟩
  refine ⟨⟨g₃, UnitarySimilitude.mem_U_iff.mpr ?_⟩, fun h1 ↦ ?_⟩
  · have hct : g₃.valᴴ = d₃ := Matrix.ext fun r s ↦ by
      by_cases hrs : r = s
      · subst hrs
        rcases fin_three_cases_aqc r with rfl | rfl | rfl <;> simp [g₃, d₃]
      · simp [g₃, d₃, Matrix.conjTranspose_apply, hrs, Ne.symm hrs]
    rw [hct]
    refine Matrix.ext fun i j ↦ ?_
    change (d₃ * J * d₃) i j = J i j
    dsimp only [d₃, J]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      rcases fin_three_cases_aqc i with rfl | rfl | rfl <;> simp
    · simp [hij]
  · have h00 : (-1 : CyclotomicField 4 ℚ) = 1 := congrArg (fun u ↦ u.1.val 0 0) h1
    exact two_ne_zero (by linear_combination -h00 : (2 : CyclotomicField 4 ℚ) = 0)

private def indefComplexHorocycleMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let α : ℂ := (t : ℂ) * Complex.I
  !![1 + α, α; -α, 1 - α]

private lemma indefComplexHorocycleMat_zero : indefComplexHorocycleMat 0 = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  rcases fin_two_cases_aqc i with rfl | rfl <;>
    rcases fin_two_cases_aqc j with rfl | rfl <;> simp [indefComplexHorocycleMat]

private lemma indefComplexHorocycleMat_mul (t₁ t₂ : ℝ) :
    indefComplexHorocycleMat t₁ * indefComplexHorocycleMat t₂ =
      indefComplexHorocycleMat (t₁ + t₂) := by
  refine Matrix.ext fun i j ↦ ?_
  rcases fin_two_cases_aqc i with rfl | rfl <;>
    rcases fin_two_cases_aqc j with rfl | rfl <;> apply Complex.ext <;>
    simp [indefComplexHorocycleMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma indefComplexHorocycleMat_unitary (t : ℝ) :
    indefComplexHorocycleMat t * Matrix.diagonal ![(1 : ℂ), -1] *
        (indefComplexHorocycleMat t)ᴴ =
      Matrix.diagonal ![(1 : ℂ), -1] := by
  refine Matrix.ext fun i j ↦ ?_
  rcases fin_two_cases_aqc i with rfl | rfl <;>
    rcases fin_two_cases_aqc j with rfl | rfl <;> apply Complex.ext <;>
    simp [indefComplexHorocycleMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]

/-- **Sharpness of `M.PosDef` in `compactSpace_unitaryGroup_of_posDef`**: for the nondegenerate
indefinite Hermitian matrix $\mathrm{diag}(1, -1) \in \mathrm{M}_2(\mathbb{C})$, the complex unitary
group $\mathrm{U}(\mathrm{diag}(1, -1)) \cong \mathrm{U}(1, 1)$ is non-compact. -/
theorem archUnitaryGroup_not_compactSpace_diag_one_neg_one :
    ¬ CompactSpace (UnitarySimilitude.U (Matrix.diagonal ![(1 : ℂ), -1])) := by
  intro hcomp
  let f : UnitarySimilitude.U (Matrix.diagonal ![(1 : ℂ), -1]) → ℝ :=
    fun g ↦ ‖g.1.val 0 1‖
  have hf_cont : Continuous f :=
    continuous_norm.comp ((Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 1)
  obtain ⟨B, hB⟩ := (isCompact_univ.image hf_cont).bddAbove
  let t : ℝ := max B 0 + 1
  let g_t : UnitarySimilitude.U (Matrix.diagonal ![(1 : ℂ), -1]) :=
    ⟨{ val := indefComplexHorocycleMat t
       inv := indefComplexHorocycleMat (-t)
       val_inv := by
         rw [indefComplexHorocycleMat_mul, add_neg_cancel, indefComplexHorocycleMat_zero]
       inv_val := by
         rw [indefComplexHorocycleMat_mul, neg_add_cancel, indefComplexHorocycleMat_zero] },
      UnitarySimilitude.mem_U_iff.mpr (indefComplexHorocycleMat_unitary t)⟩
  have hle : f g_t ≤ B := hB ⟨g_t, Set.mem_univ g_t, rfl⟩
  have ht_pos : 0 < t := by dsimp only [t]; linarith [le_max_right B 0]
  have hf_eq : f g_t = t := by
    change ‖(t : ℂ) * Complex.I‖ = t
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  rw [hf_eq] at hle
  dsimp only [t] at hle
  linarith [le_max_left B 0]

/-- **Sharpness of `IsOpen K` in `finite_doubleCosetQuotient_of_compact_isOpen`**: on the compact
group $G = \mathrm{U}(I_1)(\mathbb{C}) \cong \mathrm{U}(1)$, the quotient $\Gamma \backslash G$ for
$\Gamma = \{1\}$ is compact, yet for the non-open trivial subgroup $K = \{1\}$ the double-coset
quotient $\Gamma \backslash G / K$ is infinite. -/
theorem DoubleCosetQuotient.not_finite_bot_of_not_isOpen_unitaryOne :
    CompactSpace (AutomorphicForm.RightCosetQuotient
      (⊥ : Subgroup (UnitarySimilitude.U (1 : Matrix (Fin 1) (Fin 1) ℂ)))) ∧
    ¬ Finite (DoubleCosetQuotient
      (⊥ : Subgroup (UnitarySimilitude.U (1 : Matrix (Fin 1) (Fin 1) ℂ))) ⊥) := by
  let G := UnitarySimilitude.U (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let _ : Setoid G := QuotientGroup.rightRel (⊥ : Subgroup G)
  have hpos : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef := by
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) from
      Matrix.ext fun i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]; simp]
    exact Matrix.PosDef.diagonal fun _ ↦ zero_lt_one
  have _ : CompactSpace G := compactSpace_unitaryGroup_of_posDef hpos
  have hcomp : CompactSpace (AutomorphicForm.RightCosetQuotient (⊥ : Subgroup G)) :=
    Quotient.mk_surjective.compactSpace continuous_quot_mk
  refine ⟨hcomp, fun hfin ↦ ?_⟩
  let cayley (m : ℕ) : ℂ := ((m : ℂ) + Complex.I) / ((m : ℂ) - Complex.I)
  have hden_ne (m : ℕ) : (m : ℂ) - Complex.I ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp at him
  have hnum_ne (m : ℕ) : (m : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp at him
  have hcayley_norm (m : ℕ) : cayley m * conj (cayley m) = 1 := by
    dsimp only [cayley]
    rw [map_div₀, map_add, map_sub, conj_natCast, conj_I, ← sub_eq_add_neg, sub_neg_eq_add,
      div_mul_div_comm, mul_comm ((m : ℂ) - Complex.I)]
    exact div_self (mul_ne_zero (hnum_ne m) (hden_ne m))
  let gOf (m : ℕ) : G :=
    ⟨{ val := Matrix.of fun _ _ ↦ cayley m
       inv := Matrix.of fun _ _ ↦ conj (cayley m)
       val_inv := Matrix.ext fun i j ↦ by
         rw [Fin.eq_zero i, Fin.eq_zero j]
         simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
         exact hcayley_norm m
       inv_val := Matrix.ext fun i j ↦ by
         rw [Fin.eq_zero i, Fin.eq_zero j]
         simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq,
           mul_comm (conj (cayley m))]
         exact hcayley_norm m },
      UnitarySimilitude.mem_U_iff.mpr <| Matrix.ext fun i j ↦ by
        rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
          Matrix.conjTranspose_apply, Matrix.one_apply_eq, mul_one, RCLike.star_def]
        exact hcayley_norm m⟩
  let ι (m : ℕ) : DoubleCosetQuotient (⊥ : Subgroup G) ⊥ := DoubleCosetQuotient.mk ⊥ ⊥ (gOf m)
  have hι_inj : Function.Injective ι := fun m₁ m₂ hm ↦ by
    obtain ⟨γ, hγ, k, hk, heq⟩ := (Quotient.exact hm : doubleCosetRel ⊥ ⊥ (gOf m₁) (gOf m₂))
    have hγ1 : γ = 1 := Subgroup.mem_bot.mp hγ
    have hk1 : k = 1 := Subgroup.mem_bot.mp hk
    rw [hγ1, hk1, one_mul, mul_one] at heq
    have hc_eq : cayley m₁ = cayley m₂ := congrArg (fun g : G ↦ g.1.val 0 0) heq.symm
    dsimp only [cayley] at hc_eq
    rw [div_eq_div_iff (hden_ne m₁) (hden_ne m₂)] at hc_eq
    have him := congrArg Complex.im hc_eq
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im] at him
    have hm_real : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
    exact_mod_cast hm_real
  have _ : Finite (DoubleCosetQuotient (⊥ : Subgroup G) ⊥) := hfin
  exact Infinite.not_finite (Finite.of_injective ι hι_inj)

/-- **Sharpness of `Finite (DoubleCosetQuotient Γ K)` in
`compactSpace_rightCosetQuotient_of_finite_doubleCoset`**: on the discrete group
$\mathrm{Multiplicative}\,\mathbb{Z}$, the trivial subgroup $K = \{1\}$ is compact, yet
$\{1\} \backslash \mathrm{Multiplicative}\,\mathbb{Z}$ is non-compact because the double-coset
quotient is infinite. -/
theorem compactSpace_rightCosetQuotient_not_of_infinite_doubleCoset_int :
    IsCompact ((⊥ : Subgroup (Multiplicative ℤ)) : Set (Multiplicative ℤ)) ∧
      ¬ CompactSpace (AutomorphicForm.RightCosetQuotient (⊥ : Subgroup (Multiplicative ℤ))) := by
  have hK : IsCompact ((⊥ : Subgroup (Multiplicative ℤ)) : Set (Multiplicative ℤ)) := by
    rw [show ((⊥ : Subgroup (Multiplicative ℤ)) : Set (Multiplicative ℤ)) = {1} from
      Set.ext fun _ ↦ Subgroup.mem_bot]
    exact isCompact_singleton
  refine ⟨hK, fun hcomp ↦ ?_⟩
  have _ : DiscreteTopology
      (AutomorphicForm.RightCosetQuotient (⊥ : Subgroup (Multiplicative ℤ))) :=
    discreteTopology_iff_forall_isOpen.mpr fun S ↦ isOpen_coinduced.mpr (isOpen_discrete _)
  have _ : Finite (AutomorphicForm.RightCosetQuotient (⊥ : Subgroup (Multiplicative ℤ))) :=
    finite_of_compact_of_discrete
  let j (n : ℕ) : AutomorphicForm.RightCosetQuotient (⊥ : Subgroup (Multiplicative ℤ)) :=
    Quotient.mk (QuotientGroup.rightRel (⊥ : Subgroup (Multiplicative ℤ)))
      (Multiplicative.ofAdd (n : ℤ))
  have hj_inj : Function.Injective j := fun a b hab ↦ by
    have hmem : Multiplicative.ofAdd (b : ℤ) * (Multiplicative.ofAdd (a : ℤ))⁻¹ ∈
        (⊥ : Subgroup (Multiplicative ℤ)) :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact hab)
    have heq := (mul_inv_eq_one.mp (Subgroup.mem_bot.mp hmem)).symm
    exact Int.ofNat.inj (Multiplicative.ofAdd.injective heq)
  exact Infinite.not_finite (Finite.of_injective j hj_inj)

end RealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
