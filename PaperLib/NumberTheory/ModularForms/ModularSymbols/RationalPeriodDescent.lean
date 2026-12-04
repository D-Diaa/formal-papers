/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.Modular.Relations
public import TauCeti.NumberTheory.ModularForms.LevelOne.DiscriminantEigenform
public import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
public import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.CuspForm
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Manin
public import TauCeti.NumberTheory.ModularForms.Newforms.Fields
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform
public import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
public import TauCeti.NumberTheory.MulChar.Basic
public import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Rationality Descent for Dual Hecke Eigenspaces, Twist Fields, and Level-One Periods

This module develops Shimura's field-of-definition descent for joint dual eigenspaces of
$\mathbb{Q}$-linear endomorphism families over an intermediate field $K / \mathbb{Q}$ in
$\mathbb{C}$, constructs the twist coefficient field $K_f(\chi)$ attached to a normalized Hecke
newform $f \in \mathrm{Newform}(N, k)$ and a Dirichlet character $\chi$, bundles the level-one
weight-$12$ modular discriminant $\Delta$ as the unique element of $\mathrm{Newform}(1, 12)$ with
rational coefficient field $K_\Delta = \mathbb{Q}$, and establishes the injective
$\mathbb{C}$-linear bridge from $\mathbb{Q}$-linear dual modular symbols at level one into complex
period polynomials.

## Main declarations

- `ModularSymbol.fieldDualEigenspace`, `ModularSymbol.fieldDualEigenspace_def`,
  `ModularSymbol.fieldDualEigenspace_mem_iff`,
  `ModularSymbol.fieldDualEigenspace_finiteDimensional`: the $K$-submodule of $K$-valued
  $\mathbb{Q}$-linear joint $\mu$-eigenfunctionals on a $\mathbb{Q}$-module $M$, and its finite
  dimensionality when $M$ is finite over $\mathbb{Q}$.
- `ModularSymbol.complexDualEigenspace`, `ModularSymbol.complexDualEigenspace_def`,
  `ModularSymbol.complexDualEigenspace_mem_iff`,
  `ModularSymbol.complexDualEigenspace_finiteDimensional`: the $\mathbb{C}$-submodule of
  $\mathbb{C}$-valued $\mathbb{Q}$-linear joint $\nu$-eigenfunctionals on $M$.
- `ModularSymbol.embedFieldDual`, `ModularSymbol.embedFieldDual_apply`,
  `ModularSymbol.embedFieldDual_injective`,
  `ModularSymbol.embedFieldDual_mem_complexDualEigenspace`,
  `ModularSymbol.embedFieldDual_linearIndependent`: scalar-extension embedding
  $(M \to_{\mathbb{Q}} K) \to_K (M \to_{\mathbb{Q}} \mathbb{C})$ preserving joint eigenspaces and
  mapping $K$-linearly independent families to $\mathbb{C}$-linearly independent families.
- `ModularSymbol.coordFieldDual`, `ModularSymbol.coordFieldDual_apply`,
  `ModularSymbol.coordFieldDual_mem_fieldDualEigenspace`,
  `ModularSymbol.coordFieldDual_exists_ne_zero`,
  `ModularSymbol.coordFieldDual_sum_embedFieldDual`: $K$-basis coordinate projections of complex
  functionals into $K$-valued functionals, preserving joint eigenspaces and reconstructing every
  functional on a finitely generated $\mathbb{Q}$-module as a finite $\mathbb{C}$-linear
  combination.
- `ModularSymbol.fieldDualEigenspace_exists_ne_zero_of_complex`,
  `ModularSymbol.fieldDualEigenspace_exists_generator_of_finrank_eq_one`,
  `ModularSymbol.fieldDualEigenspace_exists_period_of_finrank_le_one`,
  `ModularSymbol.complexDualEigenspace_span_embedFieldDual_eq`,
  `ModularSymbol.fieldDualEigenspace_finrank_eq_complex`: Shimura's nonvanishing descent,
  multiplicity-one period scalar factorization ($\Phi(x) = \Omega \varphi_0(x)$ and
  $\Phi(x) / \Omega \in K$), spanning over $\mathbb{C}$, and equality of $K$- and
  $\mathbb{C}$-dimensions.
- `ModularSymbol.complexDualEigenspaceCounterexample`,
  `ModularSymbol.complexDualEigenspaceCounterexample_apply`,
  `ModularSymbol.complexDualEigenspaceCounterexample_mem`,
  `ModularSymbol.complexDualEigenspaceCounterexample_ne_zero`,
  `ModularSymbol.complexDualEigenspace_finrank_zero_prod_rat`,
  `ModularSymbol.complexDualEigenspace_not_exists_period_counterexample`: explicit two-dimensional
  counterexample $\Phi(x, y) = x + i y$ on $\mathbb{Q} \times \mathbb{Q}$ proving sharpness of the
  multiplicity-one condition.
- `ModularSymbol.newformTwistField`, `ModularSymbol.newformTwistField_def`,
  `ModularSymbol.newformTwistField_ge_coefficientField`,
  `ModularSymbol.newformTwistField_coeff_mem`,
  `ModularSymbol.newformTwistField_newformChar_mem`,
  `ModularSymbol.newformTwistField_dirichlet_mem`,
  `ModularSymbol.newformTwistField_dirichlet_inv_mem`,
  `ModularSymbol.newformTwistField_le_iff`, `ModularSymbol.newformTwistField_one`,
  `ModularSymbol.newformTwistField_numberField`: the twist field $K_f(\chi)$ generated over
  $\mathbb{Q}$ by $K_f$ and the values of $\chi$, and proof that $K_f(\chi)$ is a number field for
  $k \ge 2$.
- `ModularSymbol.discriminantNewform`, `ModularSymbol.discriminantNewform_toCuspForm`,
  `ModularSymbol.discriminantNewform_coe`, `ModularSymbol.discriminantNewform_nebentypus`,
  `ModularSymbol.discriminantNewform_unique`, `ModularSymbol.discriminantNewform_coeff_two`,
  `ModularSymbol.discriminantNewform_coeff_three`,
  `ModularSymbol.discriminantNewform_coefficientField_eq_bot`,
  `ModularSymbol.discriminantNewform_newformTwistField_one`: the modular discriminant $\Delta$ as
  the unique bundled newform in $\mathrm{Newform}(1, 12)$, with $K_\Delta = \mathbb{Q}$ and
  $K_\Delta(1) = \mathbb{Q}$.
- `ModularSymbol.levelOneDualPeriodFunctional`,
  `ModularSymbol.levelOneDualPeriodFunctional_monomialBasis`,
  `ModularSymbol.levelOneDualPeriodFunctional_mapRat`,
  `ModularSymbol.levelOneDualPeriodFunctional_comp_adjugate_mapRat`,
  `ModularSymbol.levelOneDualPeriodFunctional_mem_periodPolynomials`,
  `ModularSymbol.levelOneDualPeriodMap`, `ModularSymbol.levelOneDualPeriodMap_coe`,
  `ModularSymbol.levelOneDualPeriodMap_eval_rat`,
  `ModularSymbol.levelOneDualPeriodMap_injective`,
  `ModularSymbol.levelOneDualPeriodMap_periodMap`: the injective $\mathbb{C}$-linear period
  polynomial realization of $\mathrm{Hom}_{\mathbb{Q}}(\mathbb{M}_w(\Gamma_1(1); \mathbb{Q}),
  \mathbb{C})$ and its compatibility with `TauCeti.ModularSymbols.periodMap` and
  `TauCeti.periodPolynomial`.

## References

- G. Shimura, *On the periods of modular forms*, Math. Ann. **229** (1977), 211--221, §1.
- Y. I. Manin, *Parabolic points and zeta functions of modular curves*, Math. USSR Izv. **6**
  (1972), 19--64, §1.
- W. Stein, *Modular Forms, a Computational Approach*, Graduate Studies in Mathematics **79**,
  American Mathematical Society, 2007, Chapter 8 (Lemma 8.15).
-/

public noncomputable section

open CongruenceSubgroup HeckeRing.GL2 Matrix Matrix.SpecialLinearGroup ModularGroup MulOpposite
  MvPolynomial OnePoint UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace PaperLib.ModularSymbol

/-! ### Field-of-Definition Descent for Dual Joint Eigenspaces -/

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- The $K$-submodule of $K$-valued $\mathbb{Q}$-linear functionals $\varphi : M \to_{\mathbb{Q}} K$
satisfying $\varphi(T_i x) = \mu_i \varphi(x)$ for every index $i$ and every $x \in M$. -/
@[expose] def fieldDualEigenspace (K : IntermediateField ℚ ℂ) {ι : Type*}
    (T : ι → (M →ₗ[ℚ] M)) (μ : ι → K) : Submodule K (M →ₗ[ℚ] K) where
  carrier := {φ | ∀ i x, φ (T i x) = μ i * φ x}
  add_mem' {φ ψ} hφ hψ i x := by
    simp only [LinearMap.add_apply, hφ i x, hψ i x, mul_add]
  zero_mem' _ _ := by
    simp
  smul_mem' c {φ} hφ i x := by
    simp only [LinearMap.smul_apply, hφ i x, smul_eq_mul]
    ring

/-- Explicit carrier characterization of `ModularSymbol.fieldDualEigenspace`. -/
theorem fieldDualEigenspace_def (K : IntermediateField ℚ ℂ) {ι : Type*}
    (T : ι → (M →ₗ[ℚ] M)) (μ : ι → K) :
    (fieldDualEigenspace K T μ : Set (M →ₗ[ℚ] K)) =
      {φ | ∀ i x, φ (T i x) = μ i * φ x} :=
  rfl

/-- Membership in `ModularSymbol.fieldDualEigenspace` is pointwise joint eigenlinearity. -/
theorem fieldDualEigenspace_mem_iff {K : IntermediateField ℚ ℂ} {ι : Type*}
    {T : ι → (M →ₗ[ℚ] M)} {μ : ι → K} {φ : M →ₗ[ℚ] K} :
    φ ∈ fieldDualEigenspace K T μ ↔ ∀ i x, φ (T i x) = μ i * φ x :=
  Iff.rfl

/-- The $\mathbb{C}$-submodule of $\mathbb{C}$-valued $\mathbb{Q}$-linear functionals
$\Phi : M \to_{\mathbb{Q}} \mathbb{C}$ satisfying $\Phi(T_i x) = \nu_i \Phi(x)$ for every index $i$
and every $x \in M$. -/
@[expose] def complexDualEigenspace {ι : Type*} (T : ι → (M →ₗ[ℚ] M)) (ν : ι → ℂ) :
    Submodule ℂ (M →ₗ[ℚ] ℂ) where
  carrier := {Φ | ∀ i x, Φ (T i x) = ν i * Φ x}
  add_mem' {Φ Ψ} hΦ hΨ i x := by
    simp only [LinearMap.add_apply, hΦ i x, hΨ i x, mul_add]
  zero_mem' _ _ := by
    simp
  smul_mem' c {Φ} hΦ i x := by
    simp only [LinearMap.smul_apply, hΦ i x, smul_eq_mul]
    ring

/-- Explicit carrier characterization of `ModularSymbol.complexDualEigenspace`. -/
theorem complexDualEigenspace_def {ι : Type*} (T : ι → (M →ₗ[ℚ] M)) (ν : ι → ℂ) :
    (complexDualEigenspace T ν : Set (M →ₗ[ℚ] ℂ)) =
      {Φ | ∀ i x, Φ (T i x) = ν i * Φ x} :=
  rfl

/-- Membership in `ModularSymbol.complexDualEigenspace` is pointwise joint eigenlinearity. -/
theorem complexDualEigenspace_mem_iff {ι : Type*} {T : ι → (M →ₗ[ℚ] M)} {ν : ι → ℂ}
    {Φ : M →ₗ[ℚ] ℂ} :
    Φ ∈ complexDualEigenspace T ν ↔ ∀ i x, Φ (T i x) = ν i * Φ x :=
  Iff.rfl

private theorem ratDual_finiteDimensional {F : Type*} [Field F] [Algebra ℚ F]
    [Module.Finite ℚ M] : FiniteDimensional F (M →ₗ[ℚ] F) := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℚ) (M := M)
  let ev : (M →ₗ[ℚ] F) →ₗ[F] (S → F) :=
    { toFun := fun φ s ↦ φ s.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev : Function.Injective ev := by
    intro φ ψ hφψ
    refine LinearMap.ext_on (by rw [hS]) fun x hx ↦ ?_
    exact congrFun hφψ ⟨x, hx⟩
  exact FiniteDimensional.of_injective ev hev

/-- When $M$ is finite over $\mathbb{Q}$, the $K$-valued joint dual eigenspace is
finite-dimensional over $K$. -/
scoped instance fieldDualEigenspace_finiteDimensional (K : IntermediateField ℚ ℂ) {ι : Type*}
    (T : ι → (M →ₗ[ℚ] M)) (μ : ι → K) [Module.Finite ℚ M] :
    FiniteDimensional K (fieldDualEigenspace K T μ) := by
  have : FiniteDimensional K (M →ₗ[ℚ] K) := ratDual_finiteDimensional
  infer_instance

/-- When $M$ is finite over $\mathbb{Q}$, the $\mathbb{C}$-valued joint dual eigenspace is
finite-dimensional over $\mathbb{C}$. -/
scoped instance complexDualEigenspace_finiteDimensional {ι : Type*} (T : ι → (M →ₗ[ℚ] M))
    (ν : ι → ℂ) [Module.Finite ℚ M] : FiniteDimensional ℂ (complexDualEigenspace T ν) := by
  have : FiniteDimensional ℂ (M →ₗ[ℚ] ℂ) := ratDual_finiteDimensional
  infer_instance

/-- Postcomposition with the subfield inclusion $K \hookrightarrow \mathbb{C}$, viewed as a
$K$-linear embedding $(M \to_{\mathbb{Q}} K) \to_K (M \to_{\mathbb{Q}} \mathbb{C})$. -/
@[expose] def embedFieldDual (K : IntermediateField ℚ ℂ) : (M →ₗ[ℚ] K) →ₗ[K] (M →ₗ[ℚ] ℂ) where
  toFun φ := (IsScalarTower.toAlgHom ℚ K ℂ).toLinearMap.comp φ
  map_add' _ _ := by
    ext x
    simp
  map_smul' _ _ := by
    ext x
    simp [Algebra.smul_def]

/-- Evaluating `ModularSymbol.embedFieldDual K φ` at `x` coerces `φ x` into `ℂ`. -/
@[simp]
theorem embedFieldDual_apply (K : IntermediateField ℚ ℂ) (φ : M →ₗ[ℚ] K) (x : M) :
    embedFieldDual K φ x = (φ x : ℂ) :=
  rfl

/-- `ModularSymbol.embedFieldDual K` is injective. -/
theorem embedFieldDual_injective (K : IntermediateField ℚ ℂ) :
    Function.Injective (embedFieldDual (M := M) K) := by
  intro φ ψ h
  ext x
  exact LinearMap.congr_fun h x

/-- `ModularSymbol.embedFieldDual K` carries $K$-valued $\mu$-eigenfunctionals into
$\mathbb{C}$-valued $\mu$-eigenfunctionals. -/
theorem embedFieldDual_mem_complexDualEigenspace {K : IntermediateField ℚ ℂ} {ι : Type*}
    {T : ι → (M →ₗ[ℚ] M)} {μ : ι → K} {φ : M →ₗ[ℚ] K}
    (hφ : φ ∈ fieldDualEigenspace K T μ) :
    embedFieldDual K φ ∈ complexDualEigenspace T (fun i ↦ (μ i : ℂ)) := by
  rw [complexDualEigenspace_mem_iff]
  intro i x
  rw [embedFieldDual_apply, embedFieldDual_apply, fieldDualEigenspace_mem_iff.mp hφ i x]
  rfl

/-- Coordinate projection of a complex $\mathbb{Q}$-linear functional $\Phi : M \to_{\mathbb{Q}}
\mathbb{C}$ along the $\alpha$-th vector of `Module.Basis.ofVectorSpace K ℂ`, producing a
$K$-valued $\mathbb{Q}$-linear functional on $M$. -/
@[expose] def coordFieldDual (K : IntermediateField ℚ ℂ) (Φ : M →ₗ[ℚ] ℂ)
    (α : Module.Basis.ofVectorSpaceIndex K ℂ) : M →ₗ[ℚ] K :=
  ((Module.Basis.ofVectorSpace K ℂ).coord α).restrictScalars ℚ ∘ₗ Φ

/-- `ModularSymbol.coordFieldDual K Φ α x` is the $\alpha$-th coordinate of $\Phi(x)$ in
`Module.Basis.ofVectorSpace K ℂ`. -/
@[simp]
theorem coordFieldDual_apply (K : IntermediateField ℚ ℂ) (Φ : M →ₗ[ℚ] ℂ)
    (α : Module.Basis.ofVectorSpaceIndex K ℂ) (x : M) :
    coordFieldDual K Φ α x = (Module.Basis.ofVectorSpace K ℂ).repr (Φ x) α :=
  rfl

/-- **Coordinate projection preserves joint eigenspaces** (Shimura 1977, §1; Stein, Lemma 8.15):
if $\Phi \in \mathrm{Hom}_{\mathbb{Q}}(M, \mathbb{C})[\mu]$ has eigenvalues in $K$, then every
$K$-basis coordinate functional `coordFieldDual K Φ α` lies in `fieldDualEigenspace K T μ`. -/
theorem coordFieldDual_mem_fieldDualEigenspace {K : IntermediateField ℚ ℂ} {ι : Type*}
    {T : ι → (M →ₗ[ℚ] M)} {μ : ι → K} {Φ : M →ₗ[ℚ] ℂ}
    (hΦ : Φ ∈ complexDualEigenspace T (fun i ↦ (μ i : ℂ)))
    (α : Module.Basis.ofVectorSpaceIndex K ℂ) :
    coordFieldDual K Φ α ∈ fieldDualEigenspace K T μ := by
  rw [fieldDualEigenspace_mem_iff]
  intro i x
  have hTi : Φ (T i x) = μ i • Φ x := by
    rw [Algebra.smul_def]
    exact complexDualEigenspace_mem_iff.mp hΦ i x
  rw [coordFieldDual_apply, hTi, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul,
    coordFieldDual_apply]

/-- Every nonzero $\mathbb{C}$-valued functional $\Phi : M \to_{\mathbb{Q}} \mathbb{C}$ has at
least one nonzero $K$-coordinate functional `coordFieldDual K Φ α`. -/
theorem coordFieldDual_exists_ne_zero (K : IntermediateField ℚ ℂ) {Φ : M →ₗ[ℚ] ℂ}
    (hΦ : Φ ≠ 0) :
    ∃ α : Module.Basis.ofVectorSpaceIndex K ℂ, coordFieldDual K Φ α ≠ 0 := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hΦ
  have hrepr : (Module.Basis.ofVectorSpace K ℂ).repr (Φ x) ≠ 0 := by
    intro h0
    exact hx ((Module.Basis.ofVectorSpace K ℂ).repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨α, hα⟩ := DFunLike.ne_iff.mp hrepr
  refine ⟨α, fun h0 ↦ hα ?_⟩
  simpa using LinearMap.congr_fun h0 x

/-- **Shimura nonvanishing descent**: if `complexDualEigenspace T (fun i ↦ (μ i : ℂ))` contains a
nonzero functional, then `fieldDualEigenspace K T μ` contains a nonzero $K$-valued functional. -/
theorem fieldDualEigenspace_exists_ne_zero_of_complex {K : IntermediateField ℚ ℂ} {ι : Type*}
    {T : ι → (M →ₗ[ℚ] M)} {μ : ι → K}
    (h : ∃ Φ ∈ complexDualEigenspace T (fun i ↦ (μ i : ℂ)), Φ ≠ 0) :
    ∃ φ ∈ fieldDualEigenspace K T μ, φ ≠ 0 := by
  obtain ⟨Φ, hΦ, hne⟩ := h
  obtain ⟨α, hα⟩ := coordFieldDual_exists_ne_zero K hne
  exact ⟨coordFieldDual K Φ α, coordFieldDual_mem_fieldDualEigenspace hΦ α, hα⟩

/-- `ModularSymbol.embedFieldDual K` maps $K$-linearly independent families of $K$-valued
functionals to $\mathbb{C}$-linearly independent families of $\mathbb{C}$-valued functionals. -/
theorem embedFieldDual_linearIndependent (K : IntermediateField ℚ ℂ) {κ : Type*}
    {v : κ → (M →ₗ[ℚ] K)} (hv : LinearIndependent K v) :
    LinearIndependent ℂ (fun j ↦ embedFieldDual K (v j)) := by
  rw [linearIndependent_iff'] at hv ⊢
  intro s c hc j₀ hj₀
  let b := Module.Basis.ofVectorSpace K ℂ
  apply b.repr.injective
  rw [map_zero]
  refine Finsupp.ext fun α ↦ ?_
  rw [Finsupp.zero_apply]
  refine hv s (fun j ↦ b.repr (c j) α) ?_ j₀ hj₀
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.zero_apply]
  have hsum_zero : ∑ j ∈ s, v j x • c j = (0 : ℂ) := by
    have hx := LinearMap.congr_fun hc x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, embedFieldDual_apply, smul_eq_mul,
      LinearMap.zero_apply] at hx
    simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_comm] using hx
  have hcoord := congrArg (b.coord α) hsum_zero
  simp only [map_sum, LinearMap.map_smul, Module.Basis.coord_apply, smul_eq_mul,
    map_zero] at hcoord
  calc
    (∑ j ∈ s, b.repr (c j) α • v j) x = ∑ j ∈ s, v j x * b.repr (c j) α := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    _ = 0 := hcoord

/-- On a finitely generated $\mathbb{Q}$-module $M$, every $\Phi : M \to_{\mathbb{Q}} \mathbb{C}$
is a finite $\mathbb{C}$-linear combination of its $K$-coordinate projections embedded via
`ModularSymbol.embedFieldDual K`. -/
theorem coordFieldDual_sum_embedFieldDual (K : IntermediateField ℚ ℂ) [Module.Finite ℚ M]
    (Φ : M →ₗ[ℚ] ℂ) :
    ∃ A : Finset (Module.Basis.ofVectorSpaceIndex K ℂ),
      Φ = ∑ α ∈ A,
        (Module.Basis.ofVectorSpace K ℂ α) • embedFieldDual K (coordFieldDual K Φ α) := by
  classical
  let b := Module.Basis.ofVectorSpace K ℂ
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℚ) (M := M)
  let A : Finset (Module.Basis.ofVectorSpaceIndex K ℂ) :=
    S.biUnion fun s ↦ (b.repr (Φ s)).support
  refine ⟨A, ?_⟩
  refine LinearMap.ext_on (by rw [hS]) fun s hs ↦ ?_
  have hsub : (b.repr (Φ s)).support ⊆ A :=
    Finset.subset_biUnion_of_mem (fun x ↦ (b.repr (Φ x)).support) hs
  have hrepr : Φ s = ∑ α ∈ A, b.repr (Φ s) α • b α := by
    have hsum := b.linearCombination_repr (Φ s)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
    have hsub_sum :
        ∑ α ∈ (b.repr (Φ s)).support, b.repr (Φ s) α • b α =
          ∑ α ∈ A, b.repr (Φ s) α • b α := by
      refine Finset.sum_subset hsub fun α _ hα ↦ ?_
      have hz : b.repr (Φ s) α = 0 := Finsupp.notMem_support_iff.mp hα
      rw [hz, zero_smul]
    exact hsum.symm.trans hsub_sum
  rw [hrepr, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [LinearMap.smul_apply, embedFieldDual_apply, coordFieldDual_apply, Algebra.smul_def,
    IntermediateField.algebraMap_apply, smul_eq_mul, mul_comm]

/-- **Span identity for dual eigenspaces**: on a finitely generated $\mathbb{Q}$-module $M$, the
complex joint eigenspace is the $\mathbb{C}$-span of the image of the $K$-valued joint eigenspace
under `ModularSymbol.embedFieldDual K`. -/
theorem complexDualEigenspace_span_embedFieldDual_eq (K : IntermediateField ℚ ℂ) {ι : Type*}
    (T : ι → (M →ₗ[ℚ] M)) (μ : ι → K) [Module.Finite ℚ M] :
    Submodule.span ℂ (embedFieldDual K '' (fieldDualEigenspace K T μ : Set (M →ₗ[ℚ] K))) =
      complexDualEigenspace T (fun i ↦ (μ i : ℂ)) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨φ, hφ, rfl⟩
    exact embedFieldDual_mem_complexDualEigenspace hφ
  · intro Φ hΦ
    obtain ⟨A, hA⟩ := coordFieldDual_sum_embedFieldDual K Φ
    rw [hA]
    refine Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨coordFieldDual K Φ α, coordFieldDual_mem_fieldDualEigenspace hΦ α, rfl⟩

/-- **Dimension equality for dual eigenspaces** (Shimura 1977, §1): when $M$ is finite over
$\mathbb{Q}$, the $K$-dimension of `fieldDualEigenspace K T μ` equals the $\mathbb{C}$-dimension of
`complexDualEigenspace T (fun i ↦ (μ i : ℂ))`. -/
theorem fieldDualEigenspace_finrank_eq_complex (K : IntermediateField ℚ ℂ) {ι : Type*}
    (T : ι → (M →ₗ[ℚ] M)) (μ : ι → K) [Module.Finite ℚ M] :
    Module.finrank K (fieldDualEigenspace K T μ) =
      Module.finrank ℂ (complexDualEigenspace T (fun i ↦ (μ i : ℂ))) := by
  let B := Module.Basis.ofVectorSpace K (fieldDualEigenspace K T μ)
  let v : Module.Basis.ofVectorSpaceIndex K (fieldDualEigenspace K T μ) →
      complexDualEigenspace T (fun i ↦ (μ i : ℂ)) :=
    fun j ↦ ⟨embedFieldDual K (B j).1, embedFieldDual_mem_complexDualEigenspace (B j).2⟩
  have hv_li : LinearIndependent ℂ v := by
    have hB_sub : LinearIndependent K (fun j ↦ ((B j : fieldDualEigenspace K T μ) : M →ₗ[ℚ] K)) :=
      B.linearIndependent.map' (fieldDualEigenspace K T μ).subtype
        (Submodule.ker_subtype (fieldDualEigenspace K T μ))
    have hC := embedFieldDual_linearIndependent K hB_sub
    exact LinearIndependent.of_comp (complexDualEigenspace T (fun i ↦ (μ i : ℂ))).subtype hC
  have hv_span : Submodule.span ℂ (Set.range v) = ⊤ := by
    apply Submodule.map_injective_of_injective
      (complexDualEigenspace T (fun i ↦ (μ i : ℂ))).injective_subtype
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
    change Submodule.span ℂ (Set.range fun j ↦ embedFieldDual K (B j).1) =
      complexDualEigenspace T (fun i ↦ (μ i : ℂ))
    rw [← complexDualEigenspace_span_embedFieldDual_eq K T μ]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      exact ⟨(B j).1, (B j).2, rfl⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      have hmem : (⟨φ, hφ⟩ : fieldDualEigenspace K T μ) ∈ Submodule.span K (Set.range B) := by
        rw [B.span_eq]
        trivial
      suffices ∀ u ∈ Submodule.span K (Set.range B),
          embedFieldDual K u.1 ∈
            Submodule.span ℂ (Set.range fun j ↦ embedFieldDual K (B j).1) from
        this ⟨φ, hφ⟩ hmem
      intro u hu
      induction hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, rfl⟩ := hw
        exact Submodule.subset_span ⟨j, rfl⟩
      | zero =>
        change embedFieldDual K 0 ∈ _
        rw [map_zero]
        exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        change embedFieldDual K (x.1 + y.1) ∈ _
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        change embedFieldDual K (c • x.1) ∈ _
        rw [LinearMap.map_smul]
        have hsmul : c • embedFieldDual K x.1 = (c : ℂ) • embedFieldDual K x.1 := by
          ext m
          simp [Algebra.smul_def]
        rw [hsmul]
        exact Submodule.smul_mem _ (c : ℂ) hx
  let BC : Module.Basis (Module.Basis.ofVectorSpaceIndex K (fieldDualEigenspace K T μ)) ℂ
      (complexDualEigenspace T (fun i ↦ (μ i : ℂ))) :=
    Module.Basis.mk hv_li hv_span.ge
  rw [Module.finrank_eq_card_basis B, Module.finrank_eq_card_basis BC]

/-- **Multiplicity-one uniform generator descent**: if the complex joint dual eigenspace has
$\mathbb{C}$-dimension $1$, there exists a single nonzero generator $\varphi_0 \in
\mathrm{fieldDualEigenspace}\ K\ T\ \mu$ such that every $\Phi$ in the complex eigenspace is a
complex multiple $\Omega \cdot \varphi_0$ (with $\Omega \neq 0$ whenever $\Phi \neq 0$). -/
theorem fieldDualEigenspace_exists_generator_of_finrank_eq_one {K : IntermediateField ℚ ℂ}
    {ι : Type*} {T : ι → (M →ₗ[ℚ] M)} {μ : ι → K}
    (hdim : Module.finrank ℂ (complexDualEigenspace T (fun i ↦ (μ i : ℂ))) = 1) :
    ∃ φ₀ ∈ fieldDualEigenspace K T μ, φ₀ ≠ 0 ∧
      ∀ Φ ∈ complexDualEigenspace T (fun i ↦ (μ i : ℂ)),
        ∃ Ω : ℂ, (Φ ≠ 0 → Ω ≠ 0) ∧ ∀ x : M, Φ x = Ω * (φ₀ x : ℂ) := by
  obtain ⟨⟨Ψ, hΨ⟩, hΨ0, _⟩ := finrank_eq_one_iff'.mp hdim
  have hΨ_ne : Ψ ≠ 0 := fun h ↦ hΨ0 (Subtype.ext h)
  obtain ⟨φ₀, hφ₀_mem, hφ₀_ne⟩ :=
    fieldDualEigenspace_exists_ne_zero_of_complex ⟨Ψ, hΨ, hΨ_ne⟩
  let Φ₀ : complexDualEigenspace T (fun i ↦ (μ i : ℂ)) :=
    ⟨embedFieldDual K φ₀, embedFieldDual_mem_complexDualEigenspace hφ₀_mem⟩
  have hΦ₀_ne : Φ₀ ≠ 0 := by
    intro h0
    apply hφ₀_ne
    apply embedFieldDual_injective K
    rw [map_zero]
    exact congrArg Subtype.val h0
  have hgen := (finrank_eq_one_iff_of_ne_zero' Φ₀ hΦ₀_ne).mp hdim
  refine ⟨φ₀, hφ₀_mem, hφ₀_ne, fun Φ hΦ ↦ ?_⟩
  obtain ⟨Ω, hΩ⟩ := hgen ⟨Φ, hΦ⟩
  have hΩ_val : ∀ x : M, Φ x = Ω * (φ₀ x : ℂ) := by
    intro x
    have hx := LinearMap.congr_fun (congrArg Subtype.val hΩ.symm) x
    simpa [Φ₀, smul_eq_mul] using hx
  refine ⟨Ω, fun hΦ_ne hΩ0 ↦ hΦ_ne ?_, hΩ_val⟩
  ext x
  rw [hΩ_val x, hΩ0, zero_mul, LinearMap.zero_apply]

/-- **Multiplicity-one period scalar factorization** (Shimura 1977, §1; Stein, Lemma 8.15): when
`complexDualEigenspace T (fun i ↦ (μ i : ℂ))` is finite-dimensional of dimension at most $1$,
every nonzero $\Phi$ in it factors as $\Phi(x) = \Omega \cdot \varphi_0(x)$ for some nonzero period
$\Omega \in \mathbb{C}^\times$ and nonzero $\varphi_0 \in \mathrm{fieldDualEigenspace}\ K\ T\ \mu$,
so $\Phi(x) / \Omega \in K$ for all $x \in M$. -/
theorem fieldDualEigenspace_exists_period_of_finrank_le_one {K : IntermediateField ℚ ℂ}
    {ι : Type*} {T : ι → (M →ₗ[ℚ] M)} {μ : ι → K}
    [FiniteDimensional ℂ (complexDualEigenspace T (fun i ↦ (μ i : ℂ)))]
    (hdim : Module.finrank ℂ (complexDualEigenspace T (fun i ↦ (μ i : ℂ))) ≤ 1)
    {Φ : M →ₗ[ℚ] ℂ} (hΦ : Φ ∈ complexDualEigenspace T (fun i ↦ (μ i : ℂ))) (hne : Φ ≠ 0) :
    ∃ Ω : ℂ, Ω ≠ 0 ∧ ∃ φ₀ ∈ fieldDualEigenspace K T μ, φ₀ ≠ 0 ∧
      (∀ x : M, Φ x = Ω * (φ₀ x : ℂ)) ∧ ∀ x : M, Φ x / Ω ∈ K := by
  have hpos : 0 < Module.finrank ℂ (complexDualEigenspace T (fun i ↦ (μ i : ℂ))) :=
    Module.finrank_pos_iff.mpr ⟨⟨⟨Φ, hΦ⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  have heq : Module.finrank ℂ (complexDualEigenspace T (fun i ↦ (μ i : ℂ))) = 1 :=
    Nat.le_antisymm hdim hpos
  obtain ⟨φ₀, hφ₀_mem, hφ₀_ne, hgen⟩ :=
    fieldDualEigenspace_exists_generator_of_finrank_eq_one heq
  obtain ⟨Ω, hΩ_ne_imp, hΩ_eq⟩ := hgen Φ hΦ
  have hΩ_ne : Ω ≠ 0 := hΩ_ne_imp hne
  refine ⟨Ω, hΩ_ne, φ₀, hφ₀_mem, hφ₀_ne, hΩ_eq, fun x ↦ ?_⟩
  rw [hΩ_eq x, mul_div_cancel_left₀ _ hΩ_ne]
  exact (φ₀ x).2

/-! ### Sharpness Counterexample Without Multiplicity One -/

/-- The $\mathbb{Q}$-linear functional $(x, y) \mapsto x + i y$ on $\mathbb{Q} \times \mathbb{Q}$,
exhibiting failure of single-period rationality descent when the complex eigenspace has dimension
$2$. -/
@[expose] def complexDualEigenspaceCounterexample : (ℚ × ℚ) →ₗ[ℚ] ℂ :=
  (Algebra.linearMap ℚ ℂ).comp (LinearMap.fst ℚ ℚ ℚ) +
    Complex.I • ((Algebra.linearMap ℚ ℂ).comp (LinearMap.snd ℚ ℚ ℚ))

/-- Pointwise formula $\Phi(v) = v_1 + i v_2$ for
`ModularSymbol.complexDualEigenspaceCounterexample`. -/
@[simp]
theorem complexDualEigenspaceCounterexample_apply (v : ℚ × ℚ) :
    complexDualEigenspaceCounterexample v = (v.1 : ℂ) + Complex.I * (v.2 : ℂ) := by
  simp [complexDualEigenspaceCounterexample]

/-- `ModularSymbol.complexDualEigenspaceCounterexample` lies in the zero-eigenvalue dual
eigenspace of the zero endomorphism on $\mathbb{Q} \times \mathbb{Q}$. -/
theorem complexDualEigenspaceCounterexample_mem :
    complexDualEigenspaceCounterexample ∈
      complexDualEigenspace (0 : Unit → ((ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)))
        (fun i ↦ ((0 : Unit → (⊥ : IntermediateField ℚ ℂ)) i : ℂ)) := by
  rw [complexDualEigenspace_mem_iff]
  intro _ _
  simp

/-- `ModularSymbol.complexDualEigenspaceCounterexample` is nonzero. -/
theorem complexDualEigenspaceCounterexample_ne_zero :
    complexDualEigenspaceCounterexample ≠ 0 := by
  intro h
  have h10 := LinearMap.congr_fun h (1, 0)
  simp at h10

/-- On $M = \mathbb{Q} \times \mathbb{Q}$ with trivial operator $T = 0$ and eigenvalue $\mu = 0$,
the complex dual eigenspace has $\mathbb{C}$-dimension $2$. -/
theorem complexDualEigenspace_finrank_zero_prod_rat :
    Module.finrank ℂ
      (complexDualEigenspace (0 : Unit → ((ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)))
        (fun i ↦ ((0 : Unit → (⊥ : IntermediateField ℚ ℂ)) i : ℂ))) = 2 := by
  have htop :
      complexDualEigenspace (0 : Unit → ((ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)))
        (fun i ↦ ((0 : Unit → (⊥ : IntermediateField ℚ ℂ)) i : ℂ)) = ⊤ := by
    ext Φ
    simp [complexDualEigenspace_mem_iff]
  rw [htop, finrank_top]
  let e : ((ℚ × ℚ) →ₗ[ℚ] ℂ) ≃ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun Φ ↦ (Φ (1, 0), Φ (0, 1))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦
        z.1 • ((Algebra.linearMap ℚ ℂ).comp (LinearMap.fst ℚ ℚ ℚ)) +
          z.2 • ((Algebra.linearMap ℚ ℂ).comp (LinearMap.snd ℚ ℚ ℚ))
      left_inv := fun Φ ↦ by
        ext
        · simp
        · simp
      right_inv := fun z ↦ by
        ext
        · simp
        · simp }
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_self]

/-- **Sharpness of multiplicity one**: although `complexDualEigenspaceCounterexample` is a nonzero
element of the complex dual eigenspace for $\mu = 0 \in \mathbb{Q}$, there exists no nonzero period
$\Omega \in \mathbb{C}$ placing all normalized values $\Phi(v) / \Omega$ in $\mathbb{Q} = \bot$. -/
theorem complexDualEigenspace_not_exists_period_counterexample :
    ¬ ∃ Ω : ℂ, Ω ≠ 0 ∧
      ∀ v : ℚ × ℚ,
        complexDualEigenspaceCounterexample v / Ω ∈ (⊥ : IntermediateField ℚ ℂ) := by
  rintro ⟨Ω, hΩ, hv⟩
  have h1 : (1 : ℂ) / Ω ∈ (⊥ : IntermediateField ℚ ℂ) := by
    simpa using hv (1, 0)
  have hI : Complex.I / Ω ∈ (⊥ : IntermediateField ℚ ℂ) := by
    simpa using hv (0, 1)
  have hquot : (Complex.I / Ω) / (1 / Ω) ∈ (⊥ : IntermediateField ℚ ℂ) :=
    (⊥ : IntermediateField ℚ ℂ).div_mem hI h1
  rw [div_div_div_cancel_right₀ hΩ, div_one, IntermediateField.mem_bot] at hquot
  obtain ⟨q, hq⟩ := hquot
  have him := congrArg Complex.im hq
  simp at him

/-! ### Newform Twist Coefficient Field $K_f(\chi)$ -/

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- The **twist coefficient field** $K_f(\chi) = \mathbb{Q}(\{a_n(f)\}_{n \ge 1} \cup
\mathrm{im}(\chi)) \subseteq \mathbb{C}$ generated over $\mathbb{Q}$ by the coefficient field of a
normalized newform $f \in \mathrm{Newform}(N, k)$ together with the values of a Dirichlet character
$\chi$ modulo $m$. -/
@[expose] def newformTwistField (f : Newform N k) {m : ℕ} (χ : DirichletCharacter ℂ m) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    ((TauCeti.CoefficientField f : Set ℂ) ∪ Set.range fun a : ZMod m ↦ χ a)

/-- Explicit `IntermediateField.adjoin` formula for `ModularSymbol.newformTwistField`. -/
theorem newformTwistField_def (f : Newform N k) {m : ℕ} (χ : DirichletCharacter ℂ m) :
    newformTwistField f χ =
      IntermediateField.adjoin ℚ
        ((TauCeti.CoefficientField f : Set ℂ) ∪ Set.range fun a : ZMod m ↦ χ a) :=
  rfl

/-- The untwisted coefficient field `TauCeti.CoefficientField f` is a subfield of
`ModularSymbol.newformTwistField f χ`. -/
theorem newformTwistField_ge_coefficientField (f : Newform N k) {m : ℕ}
    (χ : DirichletCharacter ℂ m) :
    TauCeti.CoefficientField f ≤ newformTwistField f χ := by
  rw [TauCeti.CoefficientField_le_iff]
  intro n
  exact IntermediateField.subset_adjoin ℚ _ (Or.inl (TauCeti.coeff_mem_CoefficientField f n))

/-- Every positive-index Fourier coefficient of $f$ belongs to `newformTwistField f χ`. -/
@[simp]
theorem newformTwistField_coeff_mem (f : Newform N k) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (n : ℕ+) :
    (qExpansion 1 f.toCuspForm).coeff (n : ℕ) ∈ newformTwistField f χ :=
  newformTwistField_ge_coefficientField f χ (TauCeti.coeff_mem_CoefficientField f n)

/-- Every value of the nebentypus character $f.\chi$ belongs to `newformTwistField f χ`. -/
@[simp]
theorem newformTwistField_newformChar_mem (f : Newform N k) {m : ℕ}
    (χ : DirichletCharacter ℂ m) (u : (ZMod N)ˣ) :
    (f.χ u : ℂ) ∈ newformTwistField f χ :=
  newformTwistField_ge_coefficientField f χ (TauCeti.char_mem_CoefficientField f u)

/-- Every value of the twisting Dirichlet character $\chi$ belongs to `newformTwistField f χ`. -/
@[simp]
theorem newformTwistField_dirichlet_mem (f : Newform N k) {m : ℕ}
    (χ : DirichletCharacter ℂ m) (a : ZMod m) :
    χ a ∈ newformTwistField f χ :=
  IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨a, rfl⟩)

/-- Every value of the inverse Dirichlet character $\chi^{-1}$ belongs to
`newformTwistField f χ`. -/
@[simp]
theorem newformTwistField_dirichlet_inv_mem (f : Newform N k) {m : ℕ}
    (χ : DirichletCharacter ℂ m) (a : ZMod m) :
    χ⁻¹ a ∈ newformTwistField f χ := by
  rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv']
  exact (newformTwistField f χ).inv_mem (newformTwistField_dirichlet_mem f χ a)

/-- Universal property of `ModularSymbol.newformTwistField`: an intermediate field $L$ contains
$K_f(\chi)$ if and only if it contains $K_f$ and every value of $\chi$. -/
theorem newformTwistField_le_iff (f : Newform N k) {m : ℕ} (χ : DirichletCharacter ℂ m)
    (L : IntermediateField ℚ ℂ) :
    newformTwistField f χ ≤ L ↔
      TauCeti.CoefficientField f ≤ L ∧ ∀ a : ZMod m, χ a ∈ L := by
  rw [newformTwistField_def, IntermediateField.adjoin_le_iff, Set.union_subset_iff,
    Set.range_subset_iff]
  rfl

/-- Twisting by the trivial character modulo $m$ leaves the coefficient field unchanged:
$K_f(1) = K_f$. -/
@[simp]
theorem newformTwistField_one (f : Newform N k) (m : ℕ) :
    newformTwistField f (1 : DirichletCharacter ℂ m) = TauCeti.CoefficientField f := by
  refine le_antisymm ?_ (newformTwistField_ge_coefficientField f 1)
  rw [newformTwistField_le_iff]
  refine ⟨le_rfl, fun a ↦ ?_⟩
  by_cases ha : IsUnit a
  · rw [MulChar.one_apply ha]
    exact (TauCeti.CoefficientField f).one_mem
  · rw [MulChar.map_nonunit _ ha]
    exact (TauCeti.CoefficientField f).zero_mem

private theorem zmodUnits_finite (m : ℕ) : Finite (ZMod m)ˣ := by
  rcases eq_or_ne m 0 with rfl | hm
  · change Finite ℤˣ
    infer_instance
  · have : NeZero m := ⟨hm⟩
    infer_instance

/-- **The twist field $K_f(\chi)$ of a newform of weight $k \ge 2$ is a number field**: $K_f$ is
finite over $\mathbb{Q}$ by `TauCeti.numberField_CoefficientField`, and $\chi$ takes only finitely
many nonzero values (roots of unity on `(ZMod m)ˣ`), each algebraic over $\mathbb{Q}$. -/
theorem newformTwistField_numberField (f : Newform N k) (hk : 2 ≤ k) {m : ℕ}
    (χ : DirichletCharacter ℂ m) :
    NumberField (newformTwistField f χ) := by
  have hNF : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f hk
  have : Finite (ZMod m)ˣ := zmodUnits_finite m
  obtain ⟨s₀, hs₀⟩ := Module.Finite.fg_top (R := ℚ) (M := TauCeti.CoefficientField f)
  let S : Set ℂ :=
    (Subtype.val '' (s₀ : Set (TauCeti.CoefficientField f))) ∪
      Set.range fun u : (ZMod m)ˣ ↦ ((χ.toUnitHom u : ℂˣ) : ℂ)
  have : Finite S := ((s₀.finite_toSet.image _).union (Set.finite_range _)).to_subtype
  have hS_int : ∀ x ∈ S, IsIntegral ℚ x := by
    rintro x (⟨y, -, rfl⟩ | ⟨u, rfl⟩)
    · exact (Algebra.IsIntegral.isIntegral (R := ℚ) y).map
        (IsScalarTower.toAlgHom ℚ (TauCeti.CoefficientField f) ℂ)
    · exact (χ.toUnitHom.isIntegral_coe_apply u).tower_top
  have hle : newformTwistField f χ ≤ IntermediateField.adjoin ℚ S := by
    rw [newformTwistField_le_iff]
    refine ⟨?_, ?_⟩
    · intro z hz
      have hspan : (⟨z, hz⟩ : TauCeti.CoefficientField f) ∈
          Submodule.span ℚ (s₀ : Set (TauCeti.CoefficientField f)) := by
        rw [hs₀]
        trivial
      suffices ∀ u ∈ Submodule.span ℚ (s₀ : Set (TauCeti.CoefficientField f)),
          (u : ℂ) ∈ IntermediateField.adjoin ℚ S from
        this ⟨z, hz⟩ hspan
      intro u hu
      induction hu using Submodule.span_induction with
      | mem y hy =>
        exact IntermediateField.subset_adjoin ℚ S (Or.inl ⟨y, hy, rfl⟩)
      | zero =>
        exact (IntermediateField.adjoin ℚ S).zero_mem
      | add x y _ _ hx hy =>
        exact (IntermediateField.adjoin ℚ S).add_mem hx hy
      | smul q x _ hx =>
        have hqx : ((q • x : TauCeti.CoefficientField f) : ℂ) = algebraMap ℚ ℂ q * (x : ℂ) := by
          simp [Algebra.smul_def]
        rw [hqx]
        exact (IntermediateField.adjoin ℚ S).mul_mem
          (IntermediateField.algebraMap_mem _ q) hx
    · refine MulChar.apply_mem_of_forall_unit χ (IntermediateField.adjoin ℚ S) fun u ↦ ?_
      have hu : χ (u : ZMod m) = ((χ.toUnitHom u : ℂˣ) : ℂ) := by
        simp
      rw [hu]
      exact IntermediateField.subset_adjoin ℚ S (Or.inr ⟨u, rfl⟩)
  have := IntermediateField.finiteDimensional_adjoin hS_int
  have := FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)
  exact {}

/-! ### The Modular Discriminant as the Unique Level-One Weight-12 Newform -/

/-- The modular discriminant $\Delta = q \prod_{n \ge 1} (1 - q^n)^{24}$, bundled as a normalized
level-one weight-$12$ newform in `HeckeRing.GL2.Newform 1 12`. -/
@[expose] def discriminantNewform : Newform 1 12 where
  toEigenformAwayFromLevel := TauCeti.discriminantEigenform.toEigenformAwayFromLevel
  isNew := by
    rw [TauCeti.cuspFormsNew_one 12]
    trivial
  isNorm := by
    simpa using ModularForm.discriminant_qExpansion_coeff_one

/-- The underlying cusp form of `ModularSymbol.discriminantNewform` is that of
`TauCeti.discriminantEigenform`. -/
@[simp]
theorem discriminantNewform_toCuspForm :
    discriminantNewform.toCuspForm = TauCeti.discriminantEigenform.toCuspForm := by
  simp [discriminantNewform]

/-- As a function on $\mathbb{H}$, `ModularSymbol.discriminantNewform` is
`ModularForm.discriminant`. -/
theorem discriminantNewform_coe :
    (discriminantNewform.toCuspForm : UpperHalfPlane → ℂ) = ModularForm.discriminant := by
  rw [discriminantNewform_toCuspForm, TauCeti.coe_discriminantEigenform]

/-- `ModularSymbol.discriminantNewform` has trivial nebentypus. -/
@[simp]
theorem discriminantNewform_nebentypus : discriminantNewform.χ = 1 := by
  simp [discriminantNewform]

/-- **Uniqueness at level one and weight $12$**: every element of `Newform 1 12` equals
`ModularSymbol.discriminantNewform`. -/
theorem discriminantNewform_unique (f : Newform 1 12) : f = discriminantNewform :=
  Newform.ext ((TauCeti.eq_discriminantEigenform_toCuspForm_of_coeff_one f.isNorm).trans
    discriminantNewform_toCuspForm.symm)

/-- The second Fourier coefficient of `ModularSymbol.discriminantNewform` is $\tau(2) = -24$. -/
theorem discriminantNewform_coeff_two :
    (qExpansion 1 discriminantNewform.toCuspForm).coeff 2 = -24 := by
  rw [discriminantNewform_coe]
  exact TauCeti.ModularForm.discriminant_qExpansion_coeff_two

/-- The third Fourier coefficient of `ModularSymbol.discriminantNewform` is $\tau(3) = 252$. -/
theorem discriminantNewform_coeff_three :
    (qExpansion 1 discriminantNewform.toCuspForm).coeff 3 = 252 := by
  rw [discriminantNewform_coe]
  exact TauCeti.ModularForm.discriminant_qExpansion_coeff_three

/-- **Rationality of the coefficient field of $\Delta$**: because all Fourier coefficients
$\tau(n)$ of $\Delta$ are integers, `TauCeti.CoefficientField discriminantNewform = ⊥`
($K_\Delta = \mathbb{Q}$). -/
theorem discriminantNewform_coefficientField_eq_bot :
    TauCeti.CoefficientField discriminantNewform = ⊥ := by
  rw [eq_bot_iff, TauCeti.CoefficientField_le_iff]
  intro n
  rw [discriminantNewform_coe]
  obtain ⟨m, hm⟩ := TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast (n : ℕ)
  rw [hm]
  exact intCast_mem _ m

/-- The twist field of $\Delta$ by the trivial Dirichlet character modulo $1$ is $\mathbb{Q}$. -/
theorem discriminantNewform_newformTwistField_one :
    newformTwistField discriminantNewform (1 : DirichletCharacter ℂ 1) = ⊥ := by
  rw [newformTwistField_one, discriminantNewform_coefficientField_eq_bot]

/-! ### Level-One Dual Modular Symbols Into Complex Period Polynomials -/

/-- The $\mathbb{C}$-linear extension to complex degree-$w$ binary forms of the evaluation of a
rational modular-symbol dual functional $\Phi : \mathbb{M}_w(\Gamma_1(1); \mathbb{Q})
\to_{\mathbb{Q}} \mathbb{C}$ on the principal edge $\{\infty, 0\} \otimes P$. -/
@[expose] def levelOneDualPeriodFunctional (w : ℕ) :
    (TauCeti.ModularSymbols ℚ (Gamma1 1) w →ₗ[ℚ] ℂ) →ₗ[ℂ]
      (homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ) where
  toFun Φ :=
    (TauCeti.binaryFormMonomialBasis ℂ w).constr ℂ fun j ↦
      Φ (TauCeti.ModularSymbols.symbol (Gamma1 1) ∞ ((0 : ℚ) : OnePoint ℚ)
        (TauCeti.binaryFormMonomialBasis ℚ w j))
  map_add' Φ Ψ := by
    refine (TauCeti.binaryFormMonomialBasis ℂ w).ext fun j ↦ ?_
    simp
  map_smul' c Φ := by
    refine (TauCeti.binaryFormMonomialBasis ℂ w).ext fun j ↦ ?_
    simp

/-- On the $j$-th monomial basis vector over $\mathbb{C}$, `levelOneDualPeriodFunctional w Φ`
evaluates $\Phi$ on $\{\infty, 0\}$ tensored with the $j$-th rational monomial basis vector. -/
@[simp]
theorem levelOneDualPeriodFunctional_monomialBasis (w : ℕ)
    (Φ : TauCeti.ModularSymbols ℚ (Gamma1 1) w →ₗ[ℚ] ℂ) (j : Fin (w + 1)) :
    levelOneDualPeriodFunctional w Φ (TauCeti.binaryFormMonomialBasis ℂ w j) =
      Φ (TauCeti.ModularSymbols.symbol (Gamma1 1) ∞ ((0 : ℚ) : OnePoint ℚ)
        (TauCeti.binaryFormMonomialBasis ℚ w j)) :=
  (TauCeti.binaryFormMonomialBasis ℂ w).constr_basis ℂ _ j

/-- On any rational homogeneous binary form $P$ of degree $w$ mapped to $\mathbb{C}$,
`levelOneDualPeriodFunctional w Φ` evaluates to $\Phi(\{\infty, 0\} \otimes P)$. -/
theorem levelOneDualPeriodFunctional_mapRat (w : ℕ)
    (Φ : TauCeti.ModularSymbols ℚ (Gamma1 1) w →ₗ[ℚ] ℂ)
    (P : homogeneousSubmodule (Fin 2) ℚ w) :
    levelOneDualPeriodFunctional w Φ
        (TauCeti.mapHomogeneousSubmodule (algebraMap ℚ ℂ) w P) =
      Φ (TauCeti.ModularSymbols.symbol (Gamma1 1) ∞ ((0 : ℚ) : OnePoint ℚ) P) := by
  conv_lhs => rw [← (TauCeti.binaryFormMonomialBasis ℚ w).sum_repr P]
  conv_rhs => rw [← (TauCeti.binaryFormMonomialBasis ℚ w).sum_repr P]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.map_smulₛₗ, LinearMap.map_smul,
    TauCeti.mapHomogeneousSubmodule_binaryFormMonomialBasis,
    levelOneDualPeriodFunctional_monomialBasis, LinearMap.map_smul, LinearMap.map_smul,
    algebraMap_smul]

private theorem mem_gamma1_one (g : SL(2, ℤ)) : g ∈ Gamma1 1 := by
  rw [mem_Gamma1_iff]
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

private theorem gamma1_one_eq_top : (Gamma1 1 : Subgroup SL(2, ℤ)) = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ mem_gamma1_one g

private theorem maninSymbol_one_eq_symbol (w : ℕ) (P : homogeneousSubmodule (Fin 2) ℚ w) :
    TauCeti.ModularSymbols.maninSymbol (Gamma1 1) 1 P =
      TauCeti.ModularSymbols.symbol (Gamma1 1) ∞ ((0 : ℚ) : OnePoint ℚ) P := by
  rw [TauCeti.ModularSymbols.maninSymbol_apply, map_one, one_smul, one_smul]

/-- Precomposing `levelOneDualPeriodFunctional w Φ` with the adjugate action of $g \in
\mathrm{SL}_2(\mathbb{Z})$ evaluates on rational binary forms $P$ to $\Phi$ on the Manin symbol of
$g^{-1}$. -/
theorem levelOneDualPeriodFunctional_comp_adjugate_mapRat (w : ℕ)
    (Φ : TauCeti.ModularSymbols ℚ (Gamma1 1) w →ₗ[ℚ] ℂ) (g : SL(2, ℤ))
    (P : homogeneousSubmodule (Fin 2) ℚ w) :
    levelOneDualPeriodFunctional w Φ
        (TauCeti.binaryFormAdjugateRep ℂ w (g : Matrix (Fin 2) (Fin 2) ℤ)
          (TauCeti.mapHomogeneousSubmodule (algebraMap ℚ ℂ) w P)) =
      Φ (TauCeti.ModularSymbols.maninSymbol (Gamma1 1) g⁻¹ P) := by
  have hg_mem : g⁻¹ ∈ Gamma1 1 := mem_gamma1_one g⁻¹
  have hmanin := TauCeti.ModularSymbols.maninSymbol_mul_of_mem (R := ℚ) (Gamma1 1) hg_mem 1 P
  rw [mul_one, maninSymbol_one_eq_symbol] at hmanin
  rw [TauCeti.binaryFormAdjugateRep_apply, ← TauCeti.mapHomogeneousSubmodule_binaryFormRep,
    levelOneDualPeriodFunctional_mapRat]
  have hinv :
      adjugate (g : Matrix (Fin 2) (Fin 2) ℤ) =
        ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) :=
    (Matrix.SpecialLinearGroup.coe_inv g).symm
  rw [hinv, ← hmanin]

private theorem sl2_S_inv_eq : (S⁻¹ : SL(2, ℤ)) = -1 * S := by
  have hS : S * S = (-1 : SL(2, ℤ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply]
  exact inv_eq_of_mul_eq_one_right (by rw [neg_one_mul, mul_neg, hS, neg_neg])

private theorem sl2_U_inv_eq : ((T * S)⁻¹ : SL(2, ℤ)) = -(1 * (T * S) ^ 2) :=
  inv_eq_of_mul_eq_one_right <| by
    rw [one_mul, mul_neg, ← pow_succ', TauCeti.ModularGroup.T_mul_S_pow_three, neg_neg]

private theorem sl2_U_inv_mul_eq : ((T * S)⁻¹ * (T * S)⁻¹ : SL(2, ℤ)) = -(1 * (T * S)) := by
  rw [sl2_U_inv_eq, neg_mul_neg, one_mul, one_mul, ← pow_add, pow_succ,
    TauCeti.ModularGroup.T_mul_S_pow_three, neg_one_mul]

/-- The binary form dual of `levelOneDualPeriodFunctional w Φ` satisfies the two-term and
three-term Manin period relations and therefore lies in `TauCeti.periodPolynomials ℂ w`. -/
theorem levelOneDualPeriodFunctional_mem_periodPolynomials (w : ℕ)
    (Φ : TauCeti.ModularSymbols ℚ (Gamma1 1) w →ₗ[ℚ] ℂ) :
    TauCeti.binaryFormDual ℂ w (levelOneDualPeriodFunctional w Φ) ∈
      TauCeti.periodPolynomials ℂ w := by
  have h1 : ∀ P : homogeneousSubmodule (Fin 2) ℚ w,
      TauCeti.ModularSymbols.symbol (Gamma1 1) ∞ ((0 : ℚ) : OnePoint ℚ) P =
        TauCeti.ModularSymbols.maninSymbol (Gamma1 1) 1 P := by
    intro P
    rw [TauCeti.ModularSymbols.maninSymbol_apply, map_one, one_smul, one_smul]
  have hrel2 :
      TauCeti.ModularSymbols.maninSymbol (Gamma1 1) 1 +
          TauCeti.ModularSymbols.maninSymbol (Gamma1 1) S⁻¹ =
        (0 : homogeneousSubmodule (Fin 2) ℚ w →ₗ[ℚ] TauCeti.ModularSymbols ℚ (Gamma1 1) w) := by
    rw [sl2_S_inv_eq, TauCeti.ModularSymbols.maninSymbol_mul_S,
      TauCeti.ModularSymbols.maninSymbol_neg, add_neg_cancel]
  have hrel3 :
      TauCeti.ModularSymbols.maninSymbol (Gamma1 1) 1 +
          TauCeti.ModularSymbols.maninSymbol (Gamma1 1) (T * S)⁻¹ +
          TauCeti.ModularSymbols.maninSymbol (Gamma1 1) ((T * S)⁻¹ * (T * S)⁻¹) =
        (0 : homogeneousSubmodule (Fin 2) ℚ w →ₗ[ℚ] TauCeti.ModularSymbols ℚ (Gamma1 1) w) := by
    rw [sl2_U_inv_mul_eq, sl2_U_inv_eq, TauCeti.ModularSymbols.maninSymbol_neg,
      TauCeti.ModularSymbols.maninSymbol_neg, add_right_comm,
      TauCeti.ModularSymbols.maninSymbol_add_mul_T_mul_S_add_mul_T_mul_S_sq]
  rw [TauCeti.mem_periodPolynomials_iff]
  simp only [TauCeti.binaryFormRep_binaryFormDual, ← map_add]
  constructor
  · suffices levelOneDualPeriodFunctional w Φ +
        levelOneDualPeriodFunctional w Φ ∘ₗ
          TauCeti.binaryFormAdjugateRep ℂ w (S : Matrix (Fin 2) (Fin 2) ℤ) = 0 by
      rw [this, map_zero]
    refine (TauCeti.binaryFormMonomialBasis ℂ w).ext fun j ↦ ?_
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      levelOneDualPeriodFunctional_monomialBasis,
      ← TauCeti.mapHomogeneousSubmodule_binaryFormMonomialBasis (algebraMap ℚ ℂ) j,
      levelOneDualPeriodFunctional_comp_adjugate_mapRat, h1, ← map_add, ← LinearMap.add_apply,
      hrel2, LinearMap.zero_apply, map_zero]
  · have hUU :
        TauCeti.binaryFormAdjugateRep ℂ w ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ∘ₗ
          TauCeti.binaryFormAdjugateRep ℂ w ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        TauCeti.binaryFormAdjugateRep ℂ w
          ((T * S * (T * S) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [← Module.End.mul_eq_comp, ← map_mul, ← Matrix.SpecialLinearGroup.coe_mul]
    rw [LinearMap.comp_assoc, hUU]
    suffices levelOneDualPeriodFunctional w Φ +
        levelOneDualPeriodFunctional w Φ ∘ₗ
          TauCeti.binaryFormAdjugateRep ℂ w ((T * S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) +
        levelOneDualPeriodFunctional w Φ ∘ₗ
          TauCeti.binaryFormAdjugateRep ℂ w
            ((T * S * (T * S) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 0 by
      rw [this, map_zero]
    refine (TauCeti.binaryFormMonomialBasis ℂ w).ext fun j ↦ ?_
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, levelOneDualPeriodFunctional_monomialBasis,
      ← TauCeti.mapHomogeneousSubmodule_binaryFormMonomialBasis (algebraMap ℚ ℂ) j,
      levelOneDualPeriodFunctional_comp_adjugate_mapRat,
      levelOneDualPeriodFunctional_comp_adjugate_mapRat, _root_.mul_inv_rev (T * S) (T * S), h1,
      ← map_add, ← map_add, ← LinearMap.add_apply, ← LinearMap.add_apply, hrel3,
      LinearMap.zero_apply, map_zero]

/-- **The level-one dual modular symbol period polynomial map**
$\mathrm{Hom}_{\mathbb{Q}}(\mathbb{M}_w(\Gamma_1(1); \mathbb{Q}), \mathbb{C}) \to_{\mathbb{C}} W_w$,
sending $\Phi$ to `TauCeti.binaryFormDual ℂ w (levelOneDualPeriodFunctional w Φ)`. -/
@[expose] def levelOneDualPeriodMap (w : ℕ) :
    (TauCeti.ModularSymbols ℚ (Gamma1 1) w →ₗ[ℚ] ℂ) →ₗ[ℂ] TauCeti.periodPolynomials ℂ w :=
  (TauCeti.binaryFormDual ℂ w ∘ₗ levelOneDualPeriodFunctional w).codRestrict
    (TauCeti.periodPolynomials ℂ w) (levelOneDualPeriodFunctional_mem_periodPolynomials w)

/-- Coercing `levelOneDualPeriodMap w Φ` to a complex binary form yields
`TauCeti.binaryFormDual ℂ w (levelOneDualPeriodFunctional w Φ)`. -/
@[simp]
theorem levelOneDualPeriodMap_coe (w : ℕ)
    (Φ : TauCeti.ModularSymbols ℚ (Gamma1 1) w →ₗ[ℚ] ℂ) :
    (levelOneDualPeriodMap w Φ : homogeneousSubmodule (Fin 2) ℂ w) =
      TauCeti.binaryFormDual ℂ w (levelOneDualPeriodFunctional w Φ) :=
  rfl

/-- Evaluating the polynomial `levelOneDualPeriodMap w Φ` at a rational point $(x, y) \in
\mathbb{Q}^2$ computes $\Phi(\{\infty, 0\} \otimes (x Y - y X)^w)$. -/
theorem levelOneDualPeriodMap_eval_rat (w : ℕ)
    (Φ : TauCeti.ModularSymbols ℚ (Gamma1 1) w →ₗ[ℚ] ℂ) (x y : ℚ) :
    eval ![(x : ℂ), (y : ℂ)]
        ((levelOneDualPeriodMap w Φ : homogeneousSubmodule (Fin 2) ℂ w) :
          MvPolynomial (Fin 2) ℂ) =
      Φ (TauCeti.ModularSymbols.symbol (Gamma1 1) ∞ ((0 : ℚ) : OnePoint ℚ)
        (TauCeti.linearFormPow ℚ w x y)) := by
  have hpow :
      TauCeti.linearFormPow ℂ w (x : ℂ) (y : ℂ) =
        TauCeti.mapHomogeneousSubmodule (algebraMap ℚ ℂ) w (TauCeti.linearFormPow ℚ w x y) := by
    apply Subtype.ext
    simp [TauCeti.coe_linearFormPow]
  rw [levelOneDualPeriodMap_coe, TauCeti.eval_binaryFormDual]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hpow, levelOneDualPeriodFunctional_mapRat]

/-- **Injectivity of `levelOneDualPeriodMap`** (Manin 1972, §1): a rational dual modular symbol
$\Phi \in \mathrm{Hom}_{\mathbb{Q}}(\mathbb{M}_w(\Gamma_1(1); \mathbb{Q}), \mathbb{C})$ at level one
is uniquely determined by its period polynomial in $W_w$. -/
theorem levelOneDualPeriodMap_injective (w : ℕ) :
    Function.Injective (levelOneDualPeriodMap w) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Φ hΦ
  have hdual : TauCeti.binaryFormDual ℂ w (levelOneDualPeriodFunctional w Φ) = 0 :=
    congrArg Subtype.val hΦ
  rw [← map_zero (TauCeti.binaryFormDual ℂ w)] at hdual
  have hfunc : levelOneDualPeriodFunctional w Φ = 0 :=
    TauCeti.binaryFormDual_injective
      (fun j hj ↦ .of_ne_zero (Nat.cast_ne_zero.2 (Nat.choose_pos hj).ne')) hdual
  refine LinearMap.ext_on
    (TauCeti.ModularSymbols.span_maninSymbol_eq_top (R := ℚ) (w := w) (Gamma1 1)) ?_
  rintro _ ⟨⟨g, P⟩, rfl⟩
  dsimp only
  have hg : g ∈ Gamma1 1 := mem_gamma1_one g
  have hmanin := TauCeti.ModularSymbols.maninSymbol_mul_of_mem (R := ℚ) (Gamma1 1) hg 1 P
  rw [mul_one, maninSymbol_one_eq_symbol] at hmanin
  rw [hmanin, ← levelOneDualPeriodFunctional_mapRat, hfunc, LinearMap.zero_apply,
    LinearMap.zero_apply]

/-- **Compatibility with the analytic period map**: composing `levelOneDualPeriodMap w` with
`TauCeti.ModularSymbols.periodMap ℚ (Gamma1 1) hk` recovers `TauCeti.periodPolynomial hk` across
`TauCeti.cuspFormGamma1OneEquiv`. -/
theorem levelOneDualPeriodMap_periodMap {w : ℕ} (hk : k = w + 2)
    (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    levelOneDualPeriodMap w (TauCeti.ModularSymbols.periodMap ℚ (Gamma1 1) hk f) =
      TauCeti.periodPolynomial hk (TauCeti.cuspFormGamma1OneEquiv k f) := by
  apply Subtype.ext
  let F : CuspForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) k :=
    f.copy f rfl (by rw [gamma1_one_eq_top])
  have hF : ⇑F = ⇑(TauCeti.cuspFormGamma1OneEquiv k f) :=
    (CuspForm.coe_cuspFormGamma1OneEquiv_apply f).symm
  rw [levelOneDualPeriodMap_coe,
    TauCeti.coe_periodPolynomial_eq_binaryFormDual hk (TauCeti.cuspFormGamma1OneEquiv k f) hF]
  congr 1
  refine (TauCeti.binaryFormMonomialBasis ℂ w).ext fun j ↦ ?_
  rw [levelOneDualPeriodFunctional_monomialBasis, LinearMap.comp_apply,
    TauCeti.ModularSymbols.periodMap_symbol, TauCeti.ModularSymbols.periodMap_symbol]
  congr 1
  ext τ
  have hFτ : F τ = f τ := rfl
  simp [TauCeti.ModularSymbols.periodIntegrand_apply, TauCeti.coe_binaryFormMonomialBasis, hFτ]

end PaperLib.ModularSymbol
