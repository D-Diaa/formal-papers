module

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.Analysis.SpecialFunctions.MaternKernel
public import PaperLib.Statistics.Bayesian.UniversalKriging
public import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Schoenberg's Variogram Characterization and Ordinary/Universal Kriging

This module develops conditionally negative definite (CND) kernels, bundled semivariograms,
intrinsic second-order spatial random fields, Hilbert-space isometric embeddings via Schoenberg's
theorem, canonical spatial variogram families (Gaussian, exponential, power, Matérn, and nugget),
and Best Linear Unbiased Prediction (BLUP/BLUE) for Simple, Ordinary, and Universal Kriging.

All results are proved under standard Lean axioms without additional axioms or placeholders.
-/

public section

namespace PaperLib.ProbStats.ConditionalSpatial

open MeasureTheory Matrix ProbabilityTheory
open scoped Matrix BigOperators

universe u

private lemma memLp_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ENNReal} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Section 1: Conditionally Negative Definite Kernels -/

/-- Conditionally negative definite real kernel: symmetric with nonpositive zero-sum quadratic
forms. -/
abbrev IsConditionallyNegDef {X : Type*} (γ : X → X → ℝ) : Prop := TauCeti.IsConditionallyNegDef γ

/-- Definitional expansion of `IsConditionallyNegDef`. -/
theorem isConditionallyNegDef_def {X : Type*} (γ : X → X → ℝ) :
    IsConditionallyNegDef γ = ((∀ x y, γ x y = γ y x) ∧ ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * γ (x i) (x j) ≤ 0) := TauCeti.isConditionallyNegDef_def γ

/-- Characterization of `IsConditionallyNegDef` by symmetry and zero-sum quadratic forms. -/
theorem isConditionallyNegDef_iff {X : Type*} {γ : X → X → ℝ} :
    IsConditionallyNegDef γ ↔ (∀ x y, γ x y = γ y x) ∧ ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * γ (x i) (x j) ≤ 0 := TauCeti.isConditionallyNegDef_iff

/-- A conditionally negative definite kernel is symmetric. -/
theorem IsConditionallyNegDef.symm {X : Type*} {γ : X → X → ℝ} (hγ : IsConditionallyNegDef γ)
    (x y : X) : γ x y = γ y x := TauCeti.IsConditionallyNegDef.symm hγ x y

/-- Zero-sum finite quadratic forms of a conditionally negative definite kernel are nonpositive. -/
theorem IsConditionallyNegDef.sum_nonpos {X ι : Type*} [Fintype ι] {γ : X → X → ℝ}
    (hγ : IsConditionallyNegDef γ) (x : ι → X) {c : ι → ℝ} (hc : ∑ i, c i = 0) :
    ∑ i, ∑ j, c i * c j * γ (x i) (x j) ≤ 0 := TauCeti.IsConditionallyNegDef.sum_nonpos hγ x hc

/-- The zero kernel is conditionally negative definite. -/
theorem isConditionallyNegDef_zero {X : Type*} : IsConditionallyNegDef (0 : X → X → ℝ) :=
  TauCeti.isConditionallyNegDef_zero

/-- Every constant kernel is conditionally negative definite. -/
theorem isConditionallyNegDef_const {X : Type*} (c : ℝ) :
    IsConditionallyNegDef (fun _ _ : X ↦ c) := TauCeti.isConditionallyNegDef_const c

/-- The sum of two conditionally negative definite kernels is conditionally negative definite. -/
theorem IsConditionallyNegDef.add {X : Type*} {γ₁ γ₂ : X → X → ℝ}
    (h₁ : IsConditionallyNegDef γ₁) (h₂ : IsConditionallyNegDef γ₂) :
    IsConditionallyNegDef (fun x y ↦ γ₁ x y + γ₂ x y) := TauCeti.IsConditionallyNegDef.add h₁ h₂

/-- A nonnegative scalar multiple of a conditionally negative definite kernel is CND. -/
theorem IsConditionallyNegDef.smul {X : Type*} {γ : X → X → ℝ} (hγ : IsConditionallyNegDef γ)
    {r : ℝ} (hr : 0 ≤ r) : IsConditionallyNegDef (fun x y ↦ r * γ x y) :=
  TauCeti.IsConditionallyNegDef.smul hγ hr

/-- Pulling back a conditionally negative definite kernel along any map preserves CND. -/
theorem IsConditionallyNegDef.comp {X Y : Type*} {γ : X → X → ℝ} (hγ : IsConditionallyNegDef γ)
    (f : Y → X) : IsConditionallyNegDef (fun x y : Y ↦ γ (f x) (f y)) :=
  TauCeti.IsConditionallyNegDef.comp hγ f

/-- The negation of a positive semidefinite real kernel is conditionally negative definite. -/
theorem isConditionallyNegDef_neg_of_posSemidef {X : Type*} {C : X → X → ℝ}
    (hC : Matrix.PosSemidef C) : IsConditionallyNegDef (fun x y : X ↦ -C x y) := by
  rw [isConditionallyNegDef_iff]
  have hC' := (TauCeti.posSemidef_iff_finite_sum (K := C)).mp hC
  refine ⟨fun x y ↦ by simpa [star_trivial] using congrArg Neg.neg (hC'.1 x y), fun n x c _ ↦ ?_⟩
  have hpsd := hC'.2 x c
  simp only [star_trivial] at hpsd
  have hrew : ∑ i, ∑ j, c i * c j * -C (x i) (x j) = -(∑ i, ∑ j, c i * C (x i) (x j) * c j) := by
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Any positive semidefinite covariance kernel `C` induces a conditionally negative definite
variogram kernel `(C x x + C y y) / 2 - C x y`. -/
theorem isConditionallyNegDef_of_posSemidef_cov {X : Type*} {C : X → X → ℝ}
    (hC : Matrix.PosSemidef C) :
    IsConditionallyNegDef (fun x y : X ↦ (C x x + C y y) / 2 - C x y) :=
  ((TauCeti.isConditionallyNegDef_add_sep (fun x ↦ C x x / 2)).add
    (isConditionallyNegDef_neg_of_posSemidef hC)).congr fun _ _ ↦ by ring

private theorem posSemidef_cov_variogram_nonneg {X : Type*} {C : X → X → ℝ}
    (hC : Matrix.PosSemidef C) (x y : X) : 0 ≤ (C x x + C y y) / 2 - C x y := by
  have hC' := (TauCeti.posSemidef_iff_finite_sum (K := C)).mp hC
  have hsym : C x y = C y x := by simpa [star_trivial] using hC'.1 x y
  have hq := hC'.2 (v := ![x, y]) (x := ![(1 : ℝ), -1])
  simp only [star_trivial, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hq
  linarith

private theorem isConditionallyNegDef_nugget_kernel {X : Type*} [DecidableEq X]
    {c : ℝ} (hc : 0 ≤ c) :
    IsConditionallyNegDef (fun x y : X ↦ if x = y then (0 : ℝ) else c) :=
  ((isConditionallyNegDef_of_posSemidef_cov (C := (1 : Matrix X X ℝ))
    Matrix.PosSemidef.one).smul hc).congr fun x y ↦ by
    simp only [Matrix.one_apply, ↓reduceIte]
    split_ifs <;> ring

/-! ### Section 2: Bundled Semivariograms -/

/-- A semivariogram on `X`: a nonnegative, conditionally negative definite real kernel vanishing
on the diagonal. -/
@[ext]
structure Semivariogram (X : Type*) where
  /-- Underlying kernel evaluation function. -/
  toFun : X → X → ℝ
  /-- Vanishing on the diagonal. -/
  diag_zero : ∀ x, toFun x x = 0
  /-- Nonnegativity. -/
  nonneg : ∀ x y, 0 ≤ toFun x y
  /-- Conditional negative definiteness. -/
  cnd : IsConditionallyNegDef toFun

/-- Function coercion for `Semivariogram`. -/
instance instCoeFunSemivariogram {X : Type*} :
    CoeFun (Semivariogram X) (fun _ ↦ X → X → ℝ) where
  coe γ := γ.toFun

namespace Semivariogram

/-- Every semivariogram vanishes on the diagonal. -/
@[simp] theorem apply_self {X : Type*} (γ : Semivariogram X) (x : X) : γ x x = 0 := γ.diag_zero x

/-- Every semivariogram is symmetric. -/
theorem symm {X : Type*} (γ : Semivariogram X) (x y : X) : γ x y = γ y x := γ.cnd.symm x y

/-- Every semivariogram is nonnegative. -/
@[simp] theorem nonneg' {X : Type*} (γ : Semivariogram X) (x y : X) : 0 ≤ γ x y := γ.nonneg x y

/-- The identically zero semivariogram. -/
def zero (X : Type*) : Semivariogram X :=
    ⟨fun _ _ ↦ 0, fun _ ↦ rfl, fun _ _ ↦ le_rfl, isConditionallyNegDef_zero⟩

/-- Zero instance on `Semivariogram`. -/
instance instZeroSemivariogram {X : Type*} : Zero (Semivariogram X) := ⟨Semivariogram.zero X⟩

/-- Evaluation of the zero semivariogram. -/
@[simp] theorem zero_apply {X : Type*} (x y : X) : (Semivariogram.zero X) x y = 0 := by rfl

/-- Pointwise sum of two semivariograms. -/
def add {X : Type*} (γ₁ γ₂ : Semivariogram X) : Semivariogram X :=
  ⟨fun x y ↦ γ₁ x y + γ₂ x y, fun x ↦ by simp, fun x y ↦ add_nonneg (γ₁.nonneg x y) (γ₂.nonneg x y),
    γ₁.cnd.add γ₂.cnd⟩

/-- Addition instance on `Semivariogram`. -/
instance instAddSemivariogram {X : Type*} : Add (Semivariogram X) := ⟨Semivariogram.add⟩

/-- Evaluation of the sum of two semivariograms. -/
@[simp] theorem add_apply {X : Type*} (γ₁ γ₂ : Semivariogram X) (x y : X) :
    (γ₁.add γ₂) x y = γ₁ x y + γ₂ x y := by rfl

/-- Nonnegative scalar multiple of a semivariogram. -/
def smul {X : Type*} (r : ℝ) (hr : 0 ≤ r) (γ : Semivariogram X) : Semivariogram X :=
  ⟨fun x y ↦ r * γ x y, fun x ↦ by simp, fun x y ↦ mul_nonneg hr (γ.nonneg x y), γ.cnd.smul hr⟩

/-- Evaluation of a nonnegative scalar multiple of a semivariogram. -/
@[simp] theorem smul_apply {X : Type*} (r : ℝ) (hr : 0 ≤ r) (γ : Semivariogram X) (x y : X) :
    (γ.smul r hr) x y = r * γ x y := by rfl

/-- Pullback of a semivariogram along a map `f : Y → X`. -/
def comp {X Y : Type*} (γ : Semivariogram X) (f : Y → X) : Semivariogram Y :=
  ⟨fun x y ↦ γ (f x) (f y), fun x ↦ γ.diag_zero (f x), fun x y ↦ γ.nonneg (f x) (f y), γ.cnd.comp f⟩

/-- Evaluation of a pulled-back semivariogram. -/
@[simp] theorem comp_apply {X Y : Type*} (γ : Semivariogram X) (f : Y → X) (x y : Y) :
    (γ.comp f) x y = γ (f x) (f y) := by rfl

/-- Pure nugget semivariogram taking value `0` on the diagonal and `c ≥ 0` off the diagonal. -/
def nugget (X : Type*) [DecidableEq X] (c : ℝ) (hc : 0 ≤ c) : Semivariogram X :=
  ⟨fun x y ↦ if x =
    y then 0 else c, fun x ↦ by simp, fun x y ↦ by split_ifs <;> [exact le_rfl; exact hc],
    isConditionallyNegDef_nugget_kernel hc⟩

/-- Evaluation of the pure nugget semivariogram. -/
@[simp] theorem nugget_apply {X : Type*} [DecidableEq X] (c : ℝ) (hc : 0 ≤ c) (x y : X) :
    Semivariogram.nugget X c hc x y = if x = y then 0 else c := by rfl

/-- Semivariogram induced by any positive semidefinite covariance kernel `C`:
`γ(x, y) = (C x x + C y y) / 2 - C x y`. -/
noncomputable def ofPosSemidefCov {X : Type*} (C : X → X → ℝ) (hC : Matrix.PosSemidef C) :
    Semivariogram X :=
  ⟨fun x y ↦ (C x x + C y y) / 2 - C x y, fun x ↦ by ring, posSemidef_cov_variogram_nonneg hC,
    isConditionallyNegDef_of_posSemidef_cov hC⟩

/-- Evaluation of the semivariogram induced by a positive semidefinite covariance kernel. -/
@[simp] theorem ofPosSemidefCov_apply {X : Type*} (C : X → X → ℝ) (hC : Matrix.PosSemidef C)
    (x y : X) : Semivariogram.ofPosSemidefCov C hC x y = (C x x + C y y) / 2 - C x y := by rfl

end Semivariogram

/-! ### Section 3: Intrinsic Second-Order Spatial Random Fields -/

/-- A spatial random field `Z : X → Ω → ℝ` is second-order under `P` if every marginal is in
`L²(P)`. -/
def IsSecondOrderField {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : X → Ω → ℝ) : Prop :=
  ∀ x, MemLp (Z x) 2 P

/-- Definitional expansion of `IsSecondOrderField`. -/
theorem isSecondOrderField_def {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : X → Ω → ℝ) :
    IsSecondOrderField P Z = ∀ x, MemLp (Z x) 2 P := by rfl

/-- Characterization of `IsSecondOrderField`. -/
theorem isSecondOrderField_iff {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : X → Ω → ℝ} : IsSecondOrderField P Z ↔ ∀ x, MemLp (Z x) 2 P := by rfl

/-- Population semivariogram `γ(x, y) = (1 / 2) * Var[Z(x) - Z(y)]` of a spatial random field. -/
noncomputable def fieldSemivariogram {Ω X : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : X → Ω → ℝ) (x y : X) : ℝ :=
  (1 / 2 : ℝ) * ProbabilityTheory.variance (fun ω ↦ Z x ω - Z y ω) P

/-- Definitional expansion of `fieldSemivariogram`. -/
theorem fieldSemivariogram_def {Ω X : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : X → Ω → ℝ) :
    fieldSemivariogram P Z =
      fun x y ↦ (1 / 2 : ℝ) * ProbabilityTheory.variance (fun ω ↦ Z x ω - Z y ω) P := by rfl

/-- Pointwise evaluation of `fieldSemivariogram`. -/
theorem fieldSemivariogram_apply {Ω X : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : X → Ω → ℝ) (x y : X) :
    fieldSemivariogram P Z x y =
      (1 / 2 : ℝ) * ProbabilityTheory.variance (fun ω ↦ Z x ω - Z y ω) P := by rfl

/-- A field semivariogram vanishes on the diagonal. -/
@[simp] theorem fieldSemivariogram_self {Ω X : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : X → Ω → ℝ) (x : X) : fieldSemivariogram P Z x x = 0 := by
  have h0 : (fun ω ↦ Z x ω - Z x ω) = (0 : Ω → ℝ) := by ext ω; simp
  rw [fieldSemivariogram_apply, h0, ProbabilityTheory.variance_zero, mul_zero]

/-- A field semivariogram is nonnegative. -/
theorem fieldSemivariogram_nonneg {Ω X : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : X → Ω → ℝ) (x y : X) : 0 ≤ fieldSemivariogram P Z x y :=
  mul_nonneg (by positivity) (ProbabilityTheory.variance_nonneg _ _)

/-- Relation between the semivariogram and covariance function of a second-order field:
`γ(x, y) = (Cov(Z x, Z x) + Cov(Z y, Z y)) / 2 - Cov(Z x, Z y)`. -/
theorem fieldSemivariogram_eq_covariance {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : X → Ω → ℝ} (hZ : IsSecondOrderField P Z) (x y : X) :
    fieldSemivariogram P Z x y =
      (cov[Z x, Z x; P] + cov[Z y, Z y; P]) / 2 - cov[Z x, Z y; P] := by
  rw [fieldSemivariogram_apply]
  have hsub : (fun ω ↦ Z x ω - Z y ω) = Z x - Z y := rfl
  rw [hsub, ProbabilityTheory.variance_sub (hZ x) (hZ y),
    ← ProbabilityTheory.covariance_self (hZ x).aestronglyMeasurable.aemeasurable,
    ← ProbabilityTheory.covariance_self (hZ y).aestronglyMeasurable.aemeasurable]; ring

/-- Symmetry of the field semivariogram for a second-order field. -/
theorem fieldSemivariogram_symm {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : X → Ω → ℝ} (hZ : IsSecondOrderField P Z) (x y : X) :
    fieldSemivariogram P Z x y = fieldSemivariogram P Z y x := by
  rw [fieldSemivariogram_eq_covariance hZ x y, fieldSemivariogram_eq_covariance hZ y x,
    ProbabilityTheory.covariance_comm (X := Z y) (Y := Z x)]; ring

/-- Variance of any zero-sum linear combination of a second-order field equals minus the
variogram quadratic form. -/
theorem variance_sum_eq_neg_quadForm_semivariogram {Ω X ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {Z : X → Ω → ℝ}
    (hZ : IsSecondOrderField P Z) (x : ι → X) {c : ι → ℝ} (hc : ∑ i, c i = 0) :
    Var[fun ω ↦ ∑ i, c i * Z (x i) ω; P] =
      - ∑ i, ∑ j, c i * c j * fieldSemivariogram P Z (x i) (x j) := by
  rw [ProbabilityTheory.variance_fun_sum fun i ↦ (hZ (x i)).const_mul (c i)]
  have hcov : ∀ i j : ι,
      cov[fun ω ↦ c i * Z (x i) ω, fun ω ↦ c j * Z (x j) ω; P] =
        c i * c j * cov[Z (x i), Z (x j); P] := fun i j ↦ by
    rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right]
    ring
  simp_rw [hcov, fieldSemivariogram_eq_covariance hZ]
  have hsplit :
      ∑ i : ι, ∑ j : ι, c i * c j * ((cov[Z (x i), Z (x i); P] + cov[Z (x j), Z (x j); P]) / 2 -
          cov[Z (x i), Z (x j); P]) =
      (1 / 2 : ℝ) * (∑ i : ι, c i * cov[Z (x i), Z (x i); P]) * (∑ j : ι, c j) +
      (1 / 2 : ℝ) * (∑ i : ι, c i) * (∑ j : ι, c j * cov[Z (x j), Z (x j); P]) -
      ∑ i : ι, ∑ j : ι, c i * c j * cov[Z (x i), Z (x j); P] := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hc]; ring

/-- The semivariogram of any second-order spatial random field is conditionally negative
definite. -/
theorem fieldSemivariogram_isConditionallyNegDef {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : X → Ω → ℝ} (hZ : IsSecondOrderField P Z) :
    IsConditionallyNegDef (fieldSemivariogram P Z) := by
  rw [isConditionallyNegDef_iff]
  refine ⟨fieldSemivariogram_symm hZ, fun n x c hc ↦ ?_⟩
  have hvar := variance_sum_eq_neg_quadForm_semivariogram hZ x hc
  have hnn := ProbabilityTheory.variance_nonneg (fun ω ↦ ∑ i, c i * Z (x i) ω) P
  linarith

/-- Package the semivariogram of a second-order spatial random field as a `Semivariogram X`. -/
noncomputable def fieldToSemivariogram {Ω X : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : X → Ω → ℝ) (hZ : IsSecondOrderField P Z) :
    Semivariogram X :=
  ⟨fieldSemivariogram P Z, fieldSemivariogram_self P Z, fieldSemivariogram_nonneg P Z,
    fieldSemivariogram_isConditionallyNegDef hZ⟩

/-- Pointwise evaluation of `fieldToSemivariogram`. -/
@[simp] theorem fieldToSemivariogram_apply {Ω X : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : X → Ω → ℝ) (hZ : IsSecondOrderField P Z)
    (x y : X) : fieldToSemivariogram P Z hZ x y = fieldSemivariogram P Z x y := by rfl

/-! ### Section 4: Schoenberg's Theorem and Hilbert-Space Embedding of `√γ` -/

/-- Schoenberg's theorem: `γ` is conditionally negative definite if and only if `exp (-t * γ)`
is positive semidefinite for all `t > 0`. -/
theorem schoenberg_cnd_iff_exp_posDef {X : Type*} {γ : X → X → ℝ} :
    IsConditionallyNegDef γ ↔
      ∀ t : ℝ, 0 < t → Matrix.PosSemidef (fun x y : X ↦ Real.exp (-(t * γ x y))) :=
  TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_pos

/-- Nonnegative-parameter form of Schoenberg's exponential characterization of CND kernels. -/
theorem schoenberg_cnd_iff_exp_posDef_nonneg {X : Type*} {γ : X → X → ℝ} :
    IsConditionallyNegDef γ ↔
      ∀ t : ℝ, 0 ≤ t → Matrix.PosSemidef (fun x y : X ↦ Real.exp (-(t * γ x y))) :=
  TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg

/-- Centered Gram kernel at basepoint `x₀`: `K(x, y) = γ(x, x₀) + γ(y, x₀) - γ(x, y)`. -/
def centeredGramKernel {X : Type*} (γ : X → X → ℝ) (x₀ : X) (x y : X) : ℝ :=
  γ x x₀ + γ y x₀ - γ x y

/-- Definitional expansion of `centeredGramKernel`. -/
theorem centeredGramKernel_def {X : Type*} (γ : X → X → ℝ) (x₀ : X) :
    centeredGramKernel γ x₀ = fun x y ↦ γ x x₀ + γ y x₀ - γ x y := by rfl

/-- Pointwise evaluation of `centeredGramKernel`. -/
@[simp] theorem centeredGramKernel_apply {X : Type*} (γ : X → X → ℝ) (x₀ x y : X) :
    centeredGramKernel γ x₀ x y = γ x x₀ + γ y x₀ - γ x y := by rfl

/-- Schoenberg's centered Gram characterization: when `γ x₀ x₀ = 0`, `γ` is conditionally
negative definite if and only if `centeredGramKernel γ x₀` is positive semidefinite. -/
theorem isConditionallyNegDef_iff_posSemidef_centeredGram {X : Type*} {γ : X → X → ℝ}
    (x₀ : X) (h0 : γ x₀ x₀ = 0) :
    IsConditionallyNegDef γ ↔ Matrix.PosSemidef (centeredGramKernel γ x₀) := by
  rw [TauCeti.posSemidef_iff_finite_sum.{0, _, 0}]
  constructor
  · intro hγ
    refine ⟨fun x y ↦ by simp only [star_trivial, centeredGramKernel_apply, hγ.symm x y]; ring, ?_⟩
    intro ι _ v c
    let v' : Option ι → X := Option.elim' x₀ v
    let c' : Option ι → ℝ := Option.elim' (- ∑ i : ι, c i) c
    have hc' : ∑ k : Option ι, c' k = 0 := by rw [Fintype.sum_option]; simp [c']
    have hnonpos := hγ.sum_nonpos v' hc'
    have hquad : ∑ k : Option ι, ∑ l : Option ι, c' k * c' l * γ (v' k) (v' l) =
        - ∑ i : ι, ∑ j : ι, star (c i) * centeredGramKernel γ x₀ (v i) (v j) * c j := by
      rw [Fintype.sum_option]; simp_rw [Fintype.sum_option]
      simp only [v', c', Option.elim'_none, Option.elim'_some, h0, mul_zero, zero_add,
        star_trivial, centeredGramKernel_apply]
      have hsym : ∀ j : ι, γ x₀ (v j) = γ (v j) x₀ := fun j ↦ hγ.symm x₀ (v j)
      simp_rw [hsym]
      have h1 : ∑ j : ι, (- ∑ i : ι, c i) * c j * γ (v j) x₀ =
          - ∑ i : ι, ∑ j : ι, c i * c j * γ (v j) x₀ := by
        calc ∑ j : ι, (- ∑ i : ι, c i) * c j * γ (v j) x₀
            = ∑ j : ι, - ∑ i : ι, c i * c j * γ (v j) x₀ := Finset.sum_congr rfl fun j _ ↦ by
                rw [neg_mul, neg_mul]; congr 1; rw [Finset.sum_mul, Finset.sum_mul]
          _ = - ∑ i : ι, ∑ j : ι, c i * c j * γ (v j) x₀ := by
                rw [Finset.sum_neg_distrib, Finset.sum_comm]
      have h2 : ∑ i : ι, c i * (- ∑ j : ι, c j) * γ (v i) x₀ =
          - ∑ i : ι, ∑ j : ι, c i * c j * γ (v i) x₀ := by
        calc ∑ i : ι, c i * (- ∑ j : ι, c j) * γ (v i) x₀
            = ∑ i : ι, - ∑ j : ι, c i * c j * γ (v i) x₀ := Finset.sum_congr rfl fun i _ ↦ by
                rw [mul_neg, neg_mul]; congr 1; rw [Finset.mul_sum, Finset.sum_mul]
          _ = - ∑ i : ι, ∑ j : ι, c i * c j * γ (v i) x₀ := by rw [Finset.sum_neg_distrib]
      rw [Finset.sum_add_distrib, h1, h2]
      simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  · rintro ⟨hsymK, hpsdK⟩
    rw [isConditionallyNegDef_iff]
    refine ⟨fun x y ↦ ?_, fun n x c hc ↦ ?_⟩
    · have h := hsymK x y; simp only [star_trivial, centeredGramKernel_apply] at h; linarith
    · have hnn := hpsdK x c; simp only [star_trivial, centeredGramKernel_apply] at hnn
      have hrew :
          ∑ i : Fin n, ∑ j : Fin n, c i * (γ (x i) x₀ + γ (x j) x₀ - γ (x i) (x j)) * c j =
            (∑ i : Fin n, c i * γ (x i) x₀) * (∑ j : Fin n, c j) +
            (∑ i : Fin n, c i) * (∑ j : Fin n, c j * γ (x j) x₀) -
            ∑ i : Fin n, ∑ j : Fin n, c i * c j * γ (x i) (x j) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrew, hc] at hnn; linarith

/-- Hilbert-space isometric embedding of a semivariogram: for nonempty `X` and
`γ : Semivariogram X`, there exist a real Hilbert space `H` and `φ : X → H` with
`‖φ x - φ y‖ ^ 2 = γ x y` and `‖φ x - φ y‖ = √(γ x y)`. -/
theorem exists_hilbert_embedding_sqrt_semivariogram {X : Type u} [Nonempty X]
    (γ : Semivariogram X) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (φ : X → H),
      ∀ x y : X, ‖φ x - φ y‖ ^ 2 = γ x y ∧ ‖φ x - φ y‖ = Real.sqrt (γ x y) := by
  let x₀ : X := Classical.arbitrary X
  have hK0 : Matrix.PosSemidef (centeredGramKernel γ x₀) :=
    (isConditionallyNegDef_iff_posSemidef_centeredGram x₀ (γ.diag_zero x₀)).mp γ.cnd
  have hK : Matrix.PosSemidef (fun x y : X ↦ (1 / 2 : ℝ) * centeredGramKernel γ x₀ x y) :=
    hK0.smul (by positivity : (0 : ℝ) ≤ 1 / 2)
  refine ⟨hK.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
    hK.kolmogorovFeature, fun x y ↦ ?_⟩
  have hsq : ‖hK.kolmogorovFeature x - hK.kolmogorovFeature y‖ ^ 2 = γ x y := by
    rw [hK.norm_kolmogorovFeature_sub_sq x y]
    simp only [RCLike.re_to_real, centeredGramKernel_apply, Semivariogram.apply_self,
      sub_zero]; ring
  exact ⟨hsq, by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]⟩

/-- Square-root triangle inequality for any semivariogram: `√γ` is a pseudometric. -/
theorem sqrt_semivariogram_triangle_ineq {X : Type*} (γ : Semivariogram X) (x y z : X) :
    Real.sqrt (γ x z) ≤ Real.sqrt (γ x y) + Real.sqrt (γ y z) := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨H, _, _, _, φ, hφ⟩ := exists_hilbert_embedding_sqrt_semivariogram γ
  rw [← (hφ x z).2, ← (hφ x y).2, ← (hφ y z).2]
  exact norm_sub_le_norm_sub_add_norm_sub (φ x) (φ y) (φ z)

/-! ### Section 5: Canonical Spatial Variogram Families -/

/-- The Gaussian semivariogram `σSq * (1 - exp (-‖x - y‖² / range²))`. -/
noncomputable def gaussianSemivariogram {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (σSq range : ℝ) (hσ : 0 ≤ σSq) (hr : 0 < range) :
    Semivariogram V where
  toFun x y := σSq * (1 - Real.exp (-(‖x - y‖ ^ 2 / range ^ 2)))
  diag_zero x := by simp
  nonneg x y :=
    mul_nonneg hσ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  cnd := by
    have hpsd : Matrix.PosSemidef (fun x y : V ↦ Real.exp (-((range ^ 2)⁻¹ * ‖x - y‖ ^ 2))) :=
      TauCeti.isConditionallyNegDef_norm_sub_sq.posSemidef_real_exp_of_nonneg (by positivity)
    exact ((isConditionallyNegDef_of_posSemidef_cov hpsd).smul hσ).congr fun x y ↦ by
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, neg_zero, Real.exp_zero]; rw [← div_eq_inv_mul]; ring

/-- Pointwise evaluation of the Gaussian semivariogram. -/
@[simp] theorem gaussianSemivariogram_apply {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (σSq range : ℝ) (hσ : 0 ≤ σSq) (hr : 0 < range) (x y : V) :
    gaussianSemivariogram σSq range hσ hr x y =
      σSq * (1 - Real.exp (-(‖x - y‖ ^ 2 / range ^ 2))) := by rfl

/-- The exponential semivariogram `σSq * (1 - exp (-‖x - y‖ / range))`. -/
noncomputable def exponentialSemivariogram {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (σSq range : ℝ) (hσ : 0 ≤ σSq) (hr : 0 < range) :
    Semivariogram V where
  toFun x y := σSq * (1 - Real.exp (-(‖x - y‖ / range)))
  diag_zero x := by simp
  nonneg x y :=
    mul_nonneg hσ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  cnd := by
    have hpsd : Matrix.PosSemidef (fun x y : V ↦ Real.exp (-(range⁻¹ * ‖x - y‖ ^ (1 : ℝ)))) :=
      TauCeti.posSemidef_real_exp_neg_mul_norm_sub_rpow (V := V) (by norm_num) (by norm_num)
        (by positivity)
    exact ((isConditionallyNegDef_of_posSemidef_cov hpsd).smul hσ).congr fun x y ↦ by
      simp only [sub_self, norm_zero, Real.rpow_one, mul_zero, neg_zero, Real.exp_zero]
      rw [← div_eq_inv_mul]; ring

/-- Pointwise evaluation of the exponential semivariogram. -/
@[simp] theorem exponentialSemivariogram_apply {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (σSq range : ℝ) (hσ : 0 ≤ σSq) (hr : 0 < range) (x y : V) :
    exponentialSemivariogram σSq range hσ hr x y =
      σSq * (1 - Real.exp (-(‖x - y‖ / range))) := by rfl

/-- The power semivariogram `c * ‖x - y‖ ^ β` for `0 ≤ c` and `0 < β ≤ 2`. -/
noncomputable def powerSemivariogram {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (c β : ℝ) (hc : 0 ≤ c) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    Semivariogram V :=
  ⟨fun x y ↦ c * ‖x - y‖ ^ β, fun x ↦ by simp [Real.zero_rpow hβ₀.ne'],
    fun x y ↦ mul_nonneg hc (Real.rpow_nonneg (norm_nonneg _) _),
    (TauCeti.isConditionallyNegDef_norm_sub_rpow (V := V) hβ₀ hβ₂).smul hc⟩

/-- Pointwise evaluation of the power semivariogram. -/
@[simp] theorem powerSemivariogram_apply {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (c β : ℝ) (hc : 0 ≤ c) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (x y : V) :
    powerSemivariogram c β hc hβ₀ hβ₂ x y = c * ‖x - y‖ ^ β := by rfl

/-- The isotropic Matérn correlation kernel `(x, y) ↦ Real.maternProfile ν (‖x - y‖ / range)`
is positive semidefinite on every real inner product space for `ν > 0` and `range > 0`, proved
via its inverse-gamma Gaussian scale-mixture representation. -/
theorem posSemidef_maternKernel {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ν range : ℝ} (hν : 0 < ν) (hr : 0 < range) :
    Matrix.PosSemidef (fun x y : V ↦ Real.maternProfile ν (‖x - y‖ / range)) := by
  rw [TauCeti.posSemidef_iff_finite_sum.{0, _, 0}]
  refine ⟨fun x y ↦ by simp only [star_trivial, norm_sub_rev], ?_⟩
  intro ι _ v c
  have hint : ∀ i j : ι, IntegrableOn
      (fun a : ℝ ↦ c i * Real.exp (-a * (‖v i - v j‖ / range) ^ 2) *
        Real.maternMixingDensity ν a * c j) (Set.Ioi (0 : ℝ)) := fun i j ↦
    (((Real.integrableOn_exp_neg_mul_maternMixingDensity_Ioi ν (‖v i - v j‖ / range)).const_mul
      (c i)).mul_const (c j)).congr (Filter.Eventually.of_forall fun a ↦ by ring)
  have hsum_eq :
      ∑ i : ι, ∑ j : ι, star (c i) * Real.maternProfile ν (‖v i - v j‖ / range) * c j =
        ∫ a in Set.Ioi (0 : ℝ), (∑ i : ι, ∑ j : ι,
          c i * Real.exp (-((a / range ^ 2) * ‖v i - v j‖ ^ 2)) * c j) *
          Real.maternMixingDensity ν a := by
    simp_rw [star_trivial, Real.maternProfile_eq_integral_exp_mul_maternMixingDensity hν]
    have hpull : ∀ i j : ι,
        c i * (∫ a in Set.Ioi (0 : ℝ), Real.exp (-a * (‖v i - v j‖ / range) ^ 2) *
          Real.maternMixingDensity ν a) * c j =
        ∫ a in Set.Ioi (0 : ℝ), c i * Real.exp (-a * (‖v i - v j‖ / range) ^ 2) *
          Real.maternMixingDensity ν a * c j := fun i j ↦ by
      rw [← integral_const_mul, ← integral_mul_const]
      exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by ring
    simp_rw [hpull, fun i ↦ (integral_finset_sum_fun Finset.univ fun j _ ↦ hint i j).symm]
    rw [← integral_finset_sum_fun Finset.univ fun i _ ↦
      integrable_finset_sum_fun Finset.univ fun j _ ↦ hint i j]
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have harg : -a * (‖v i - v j‖ / range) ^ 2 = -(a / range ^ 2 * ‖v i - v j‖ ^ 2) := by
      rw [div_pow]; ring
    rw [harg]; ring
  rw [hsum_eq]
  refine setIntegral_nonneg measurableSet_Ioi fun a ha ↦ ?_
  have hgauss : Matrix.PosSemidef (fun x y : V ↦ Real.exp (-((a / range ^ 2) * ‖x - y‖ ^ 2))) :=
    TauCeti.isConditionallyNegDef_norm_sub_sq.posSemidef_real_exp_of_nonneg
      (div_nonneg (le_of_lt ha) (sq_pos_of_pos hr).le)
  have hq := ((TauCeti.posSemidef_iff_finite_sum.{0, _, 0}.mp hgauss).2 v c)
  simp only [star_trivial] at hq
  exact mul_nonneg hq (Real.maternMixingDensity_nonneg ν a)

/-- The Matérn semivariogram `σSq * (1 - maternProfile ν (‖x - y‖ / range))`. -/
noncomputable def maternSemivariogram {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (σSq ν range : ℝ) (hσ : 0 ≤ σSq) (hν : 0 < ν) (hr : 0 < range) :
    Semivariogram V where
  toFun x y := σSq * (1 - Real.maternProfile ν (‖x - y‖ / range))
  diag_zero x := by simp [Real.maternProfile_zero]
  nonneg x y := mul_nonneg hσ (sub_nonneg.mpr (Real.maternProfile_le_one hν _))
  cnd :=
    ((isConditionallyNegDef_of_posSemidef_cov (posSemidef_maternKernel (V := V) hν hr)).smul
      hσ).congr fun x y ↦ by
      simp only [sub_self, norm_zero, zero_div, Real.maternProfile_zero]; ring

/-- Pointwise evaluation of the Matérn semivariogram. -/
@[simp] theorem maternSemivariogram_apply {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (σSq ν range : ℝ) (hσ : 0 ≤ σSq) (hν : 0 < ν) (hr : 0 < range)
    (x y : V) :
    maternSemivariogram σSq ν range hσ hν hr x y =
      σSq * (1 - Real.maternProfile ν (‖x - y‖ / range)) := by rfl

/-- The pure nugget semivariogram `if x = y then 0 else c` for `0 ≤ c`. -/
def nuggetSemivariogram {X : Type*} [DecidableEq X] (c : ℝ) (hc : 0 ≤ c) : Semivariogram X :=
  Semivariogram.nugget X c hc

/-- Pointwise evaluation of the pure nugget semivariogram. -/
@[simp] theorem nuggetSemivariogram_apply {X : Type*} [DecidableEq X] (c : ℝ) (hc : 0 ≤ c)
    (x y : X) : nuggetSemivariogram c hc x y = if x = y then 0 else c := by rfl

/-! ### Section 6: Simple, Ordinary, and Universal Kriging -/

private lemma posDef_isSymm {n : Type*} {C : Matrix n n ℝ} (hC : C.PosDef) : C.IsSymm := by
  ext i j
  simpa [Matrix.IsHermitian, Matrix.conjTranspose] using congr_fun (congr_fun hC.isHermitian i) j

section Kriging

variable {n p : Type*} [Fintype n]

private lemma posDef_mul_inv_self [DecidableEq n] {C : Matrix n n ℝ} (hC : C.PosDef) :
    C * C⁻¹ = 1 :=
  Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit)

private lemma ones_dot_inv_ones_pos [DecidableEq n] [Nonempty n] {C : Matrix n n ℝ}
    (hC : C.PosDef) : 0 < (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ fun _ ↦ 1) := by
  have hne : (fun _ : n ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    obtain ⟨i⟩ := ‹Nonempty n›; exact one_ne_zero (congr_fun h i)
  simpa [star_trivial] using hC.inv.dotProduct_mulVec_pos hne

private lemma posDef_quadForm_min_unique {C : Matrix n n ℝ} (hC : C.PosDef) (v : ℝ)
    (w w₀ : n → ℝ) :
    v ≤ v + (w - w₀) ⬝ᵥ (C *ᵥ (w - w₀)) ∧ (v + (w - w₀) ⬝ᵥ (C *ᵥ (w - w₀)) = v ↔ w = w₀) := by
  have hnn : 0 ≤ (w - w₀) ⬝ᵥ (C *ᵥ (w - w₀)) := by
    simpa [star_trivial] using hC.posSemidef.dotProduct_mulVec_nonneg (w - w₀)
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ by simp [h]⟩⟩
  by_contra hne
  have hpos : 0 < (w - w₀) ⬝ᵥ (C *ᵥ (w - w₀)) := by
    simpa [star_trivial] using hC.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Quadratic prediction error variance functional `c₀₀ - 2 wᵀ c₀ + wᵀ C w`. -/
def krigingErrorVariance (C : Matrix n n ℝ) (c₀ : n → ℝ) (c₀₀ : ℝ) (w : n → ℝ) : ℝ :=
  c₀₀ - 2 * (w ⬝ᵥ c₀) + w ⬝ᵥ (C *ᵥ w)

/-- Definitional expansion of `krigingErrorVariance`. -/
theorem krigingErrorVariance_def (C : Matrix n n ℝ) (c₀ : n → ℝ) (c₀₀ : ℝ) (w : n → ℝ) :
    krigingErrorVariance C c₀ c₀₀ w = c₀₀ - 2 * (w ⬝ᵥ c₀) + w ⬝ᵥ (C *ᵥ w) := by rfl

private lemma krigingErrorVariance_sub_expand {C : Matrix n n ℝ} (hC : C.IsSymm)
    (c₀ : n → ℝ) (c₀₀ : ℝ) (w w₀ : n → ℝ) :
    krigingErrorVariance C c₀ c₀₀ w = krigingErrorVariance C c₀ c₀₀ w₀ +
      2 * ((w - w₀) ⬝ᵥ (C *ᵥ w₀ - c₀)) + (w - w₀) ⬝ᵥ (C *ᵥ (w - w₀)) := by
  have hsym : (w - w₀) ⬝ᵥ (C *ᵥ w₀) = w₀ ⬝ᵥ (C *ᵥ (w - w₀)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC.eq, dotProduct_comm]
  conv_lhs => rw [krigingErrorVariance_def, (add_sub_cancel w₀ w).symm]
  rw [krigingErrorVariance_def, add_dotProduct, Matrix.mulVec_add, add_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_sub, hsym]; ring

/-! #### 6A. Simple Kriging -/

/-- Simple Kriging weight vector `w_SK = C⁻¹ c₀`. -/
noncomputable def simpleKrigingWeights [DecidableEq n] (C : Matrix n n ℝ) (c₀ : n → ℝ) : n → ℝ :=
  C⁻¹ *ᵥ c₀

/-- Definitional expansion of `simpleKrigingWeights`. -/
theorem simpleKrigingWeights_def [DecidableEq n] (C : Matrix n n ℝ) (c₀ : n → ℝ) :
    simpleKrigingWeights C c₀ = C⁻¹ *ᵥ c₀ := by rfl

/-- Simple Kriging predictor `μ + w_SK ⬝ᵥ (y - μ 1)` for known constant mean `μ`. -/
noncomputable def simpleKrigingPredictor [DecidableEq n] (C : Matrix n n ℝ) (c₀ : n → ℝ)
    (μ : ℝ) (y : n → ℝ) : ℝ :=
  μ + simpleKrigingWeights C c₀ ⬝ᵥ (y - fun _ ↦ μ)

/-- Definitional expansion of `simpleKrigingPredictor`. -/
theorem simpleKrigingPredictor_def [DecidableEq n] (C : Matrix n n ℝ) (c₀ : n → ℝ) (μ : ℝ)
    (y : n → ℝ) :
    simpleKrigingPredictor C c₀ μ y = μ + simpleKrigingWeights C c₀ ⬝ᵥ (y - fun _ ↦ μ) := by rfl

/-- Simple Kriging prediction variance `σ²_SK = c₀₀ - c₀ᵀ C⁻¹ c₀`. -/
noncomputable def simpleKrigingVariance [DecidableEq n] (C : Matrix n n ℝ) (c₀ : n → ℝ)
    (c₀₀ : ℝ) : ℝ :=
  c₀₀ - c₀ ⬝ᵥ (C⁻¹ *ᵥ c₀)

/-- Definitional expansion of `simpleKrigingVariance`. -/
theorem simpleKrigingVariance_def [DecidableEq n] (C : Matrix n n ℝ) (c₀ : n → ℝ) (c₀₀ : ℝ) :
    simpleKrigingVariance C c₀ c₀₀ = c₀₀ - c₀ ⬝ᵥ (C⁻¹ *ᵥ c₀) := by rfl

/-- Simple Kriging weights satisfy the normal equation `C *ᵥ w_SK = c₀`. -/
theorem simpleKriging_normal_eq [DecidableEq n] {C : Matrix n n ℝ} (hC : C.PosDef) (c₀ : n → ℝ) :
    C *ᵥ simpleKrigingWeights C c₀ = c₀ := by
  rw [simpleKrigingWeights_def, Matrix.mulVec_mulVec, posDef_mul_inv_self hC, Matrix.one_mulVec]

/-- Error variance at `simpleKrigingWeights` equals `simpleKrigingVariance`. -/
theorem krigingErrorVariance_simpleKrigingWeights [DecidableEq n] {C : Matrix n n ℝ}
    (hC : C.PosDef) (c₀ : n → ℝ) (c₀₀ : ℝ) :
    krigingErrorVariance C c₀ c₀₀ (simpleKrigingWeights C c₀) =
      simpleKrigingVariance C c₀ c₀₀ := by
  rw [krigingErrorVariance_def, simpleKriging_normal_eq hC, simpleKrigingWeights_def,
    simpleKrigingVariance_def, dotProduct_comm (C⁻¹ *ᵥ c₀) c₀]; ring

/-- Quadratic excess decomposition around the Simple Kriging weights. -/
theorem krigingErrorVariance_eq_simpleKriging_add [DecidableEq n] {C : Matrix n n ℝ}
    (hC : C.PosDef) (c₀ : n → ℝ) (c₀₀ : ℝ) (w : n → ℝ) :
    krigingErrorVariance C c₀ c₀₀ w = simpleKrigingVariance C c₀ c₀₀ +
      (w - simpleKrigingWeights C c₀) ⬝ᵥ (C *ᵥ (w - simpleKrigingWeights C c₀)) := by
  rw [krigingErrorVariance_sub_expand (posDef_isSymm hC) c₀ c₀₀ w (simpleKrigingWeights C c₀),
    krigingErrorVariance_simpleKrigingWeights hC, simpleKriging_normal_eq hC, sub_self,
    dotProduct_zero, mul_zero, add_zero]

/-- Best Linear Prediction (BLP) optimality of Simple Kriging over all unconstrained weights `w`. -/
theorem simpleKriging_isBLP [DecidableEq n] {C : Matrix n n ℝ} (hC : C.PosDef)
    (c₀ : n → ℝ) (c₀₀ : ℝ) (w : n → ℝ) :
    simpleKrigingVariance C c₀ c₀₀ ≤ krigingErrorVariance C c₀ c₀₀ w ∧
      (krigingErrorVariance C c₀ c₀₀ w = simpleKrigingVariance C c₀ c₀₀ ↔
        w = simpleKrigingWeights C c₀) := by
  rw [krigingErrorVariance_eq_simpleKriging_add hC]; exact posDef_quadForm_min_unique hC _ w _

/-- Exact interpolation property of the Simple Kriging predictor at any observed site. -/
theorem simpleKrigingPredictor_col_eq [DecidableEq n] {C : Matrix n n ℝ} (hC : C.PosDef)
    (μ : ℝ) (y : n → ℝ) (i : n) : simpleKrigingPredictor C (C.col i) μ y = y i := by
  rw [simpleKrigingPredictor_def, simpleKrigingWeights_def,
    ProbabilityTheory.inv_mulVec_col_eq_single hC i]; simp [dotProduct, Pi.single_apply]

/-- Zero prediction variance of Simple Kriging at any observed site. -/
theorem simpleKrigingVariance_col_eq_zero [DecidableEq n] {C : Matrix n n ℝ} (hC : C.PosDef)
    (i : n) : simpleKrigingVariance C (C.col i) (C i i) = 0 := by
  rw [simpleKrigingVariance_def, ProbabilityTheory.inv_mulVec_col_eq_single hC i]
  simp [dotProduct, Pi.single_apply]

/-- Nonnegativity of Simple Kriging variance from augmented-block `PosSemidef`. -/
theorem simpleKrigingVariance_nonneg_of_fromBlocks_posSemidef [DecidableEq n] {C : Matrix n n ℝ}
    (hC : C.PosDef) {c₀ : n → ℝ} {c₀₀ : ℝ}
    (hblock : (Matrix.fromBlocks C (Matrix.of fun i (_ : Fin 1) ↦ c₀ i)
      (Matrix.of fun (_ : Fin 1) j ↦ c₀ j) (Matrix.of fun (_ _ : Fin 1) ↦ c₀₀)).PosSemidef) :
    0 ≤ simpleKrigingVariance C c₀ c₀₀ :=
  ProbabilityTheory.schurComplement_nonneg_of_fromBlocks_posSemidef hC hblock

/-! #### 6B. Ordinary Kriging -/

/-- Ordinary Kriging Lagrange multiplier `λ = (1ᵀ C⁻¹ c₀ - 1) / (1ᵀ C⁻¹ 1)`. -/
noncomputable def ordinaryKrigingLagrange [DecidableEq n] (C : Matrix n n ℝ) (c₀ : n → ℝ) : ℝ :=
  ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ c₀) - 1) / ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ fun _ ↦ 1))

/-- Definitional expansion of `ordinaryKrigingLagrange`. -/
theorem ordinaryKrigingLagrange_def [DecidableEq n] (C : Matrix n n ℝ) (c₀ : n → ℝ) :
    ordinaryKrigingLagrange C c₀ =
      ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ c₀) - 1) /
        ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ fun _ ↦ 1)) := by rfl

/-- Ordinary Kriging weight vector `w_OK = C⁻¹ c₀ + ((1 - 1ᵀ C⁻¹ c₀) / (1ᵀ C⁻¹ 1)) • (C⁻¹ 1)`. -/
noncomputable def ordinaryKrigingWeights [DecidableEq n] (C : Matrix n n ℝ) (c₀ : n → ℝ) :
    n → ℝ :=
  C⁻¹ *ᵥ c₀ + ((1 - (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ c₀)) /
    ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ fun _ ↦ 1))) • (C⁻¹ *ᵥ fun _ ↦ 1)

/-- Definitional expansion of `ordinaryKrigingWeights`. -/
theorem ordinaryKrigingWeights_def [DecidableEq n] (C : Matrix n n ℝ) (c₀ : n → ℝ) :
    ordinaryKrigingWeights C c₀ = C⁻¹ *ᵥ c₀ + ((1 - (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ c₀)) /
      ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ fun _ ↦ 1))) • (C⁻¹ *ᵥ fun _ ↦ 1) := by rfl

/-- Ordinary Kriging predictor `w_OK ⬝ᵥ y`. -/
noncomputable def ordinaryKrigingPredictor [DecidableEq n] (C : Matrix n n ℝ)
    (c₀ : n → ℝ) (y : n → ℝ) : ℝ :=
  ordinaryKrigingWeights C c₀ ⬝ᵥ y

/-- Definitional expansion of `ordinaryKrigingPredictor`. -/
theorem ordinaryKrigingPredictor_def [DecidableEq n] (C : Matrix n n ℝ) (c₀ : n → ℝ) (y : n → ℝ) :
    ordinaryKrigingPredictor C c₀ y = ordinaryKrigingWeights C c₀ ⬝ᵥ y := by rfl

/-- Ordinary Kriging variance `σ²_OK = c₀₀ - c₀ᵀ C⁻¹ c₀ + (1 - 1ᵀ C⁻¹ c₀)² / (1ᵀ C⁻¹ 1)`. -/
noncomputable def ordinaryKrigingVariance [DecidableEq n] (C : Matrix n n ℝ)
    (c₀ : n → ℝ) (c₀₀ : ℝ) : ℝ :=
  simpleKrigingVariance C c₀ c₀₀ + (1 - (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ c₀)) ^ 2 /
    ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ fun _ ↦ 1))

/-- Definitional expansion of `ordinaryKrigingVariance`. -/
theorem ordinaryKrigingVariance_def [DecidableEq n] (C : Matrix n n ℝ) (c₀ : n → ℝ) (c₀₀ : ℝ) :
    ordinaryKrigingVariance C c₀ c₀₀ = simpleKrigingVariance C c₀ c₀₀ +
      (1 - (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ c₀)) ^ 2 /
        ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ fun _ ↦ 1)) := by rfl

/-- Ordinary Kriging weights sum to `1` (unbiasedness constraint). -/
theorem sum_ordinaryKrigingWeights [DecidableEq n] [Nonempty n] {C : Matrix n n ℝ}
    (hC : C.PosDef) (c₀ : n → ℝ) : ∑ i, ordinaryKrigingWeights C c₀ i = 1 := by
  have hs : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ fun _ ↦ 1) ≠ 0 := (ones_dot_inv_ones_pos hC).ne'
  have hsum : ∑ i, ordinaryKrigingWeights C c₀ i =
      (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ ordinaryKrigingWeights C c₀ := by simp [dotProduct]
  rw [hsum, ordinaryKrigingWeights_def, dotProduct_add, dotProduct_smul, smul_eq_mul]
  field_simp [hs]; ring

/-- Ordinary Kriging KKT stationarity equation: `C *ᵥ w_OK + λ • 1 = c₀`. -/
theorem ordinaryKriging_kkt_eq [DecidableEq n] {C : Matrix n n ℝ} (hC : C.PosDef) (c₀ : n → ℝ) :
    C *ᵥ ordinaryKrigingWeights C c₀ +
      ordinaryKrigingLagrange C c₀ • (fun _ : n ↦ (1 : ℝ)) = c₀ := by
  rw [ordinaryKrigingWeights_def, ordinaryKrigingLagrange_def, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, posDef_mul_inv_self hC,
    Matrix.one_mulVec, Matrix.one_mulVec]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]; ring

/-- Error variance at `ordinaryKrigingWeights` equals `ordinaryKrigingVariance`. -/
theorem krigingErrorVariance_ordinaryKrigingWeights [DecidableEq n] [Nonempty n]
    {C : Matrix n n ℝ} (hC : C.PosDef) (c₀ : n → ℝ) (c₀₀ : ℝ) :
    krigingErrorVariance C c₀ c₀₀ (ordinaryKrigingWeights C c₀) =
      ordinaryKrigingVariance C c₀ c₀₀ := by
  have hs : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ fun _ ↦ 1) ≠ 0 := (ones_dot_inv_ones_pos hC).ne'
  rw [krigingErrorVariance_eq_simpleKriging_add hC, ordinaryKrigingVariance_def]; congr 1
  have hdiff : ordinaryKrigingWeights C c₀ - simpleKrigingWeights C c₀ =
      ((1 - (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ c₀)) /
        ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ fun _ ↦ 1))) • (C⁻¹ *ᵥ fun _ ↦ 1) := by
    rw [ordinaryKrigingWeights_def, simpleKrigingWeights_def, add_sub_cancel_left]
  rw [hdiff, Matrix.mulVec_smul, Matrix.mulVec_mulVec, posDef_mul_inv_self hC, Matrix.one_mulVec,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (C⁻¹ *ᵥ fun _ ↦ 1) (fun _ ↦ 1)]
  field_simp [hs]

/-- Quadratic excess decomposition for any unbiased weights `∑ i, w i = 1` relative to
Ordinary Kriging weights. -/
theorem krigingErrorVariance_eq_ordinaryKriging_add [DecidableEq n] [Nonempty n]
    {C : Matrix n n ℝ} (hC : C.PosDef) (c₀ : n → ℝ) (c₀₀ : ℝ) {w : n → ℝ} (hw : ∑ i, w i = 1) :
    krigingErrorVariance C c₀ c₀₀ w = ordinaryKrigingVariance C c₀ c₀₀ +
      (w - ordinaryKrigingWeights C c₀) ⬝ᵥ (C *ᵥ (w - ordinaryKrigingWeights C c₀)) := by
  rw [krigingErrorVariance_sub_expand (posDef_isSymm hC) c₀ c₀₀ w (ordinaryKrigingWeights C c₀),
    krigingErrorVariance_ordinaryKrigingWeights hC]
  have hkkt : C *ᵥ ordinaryKrigingWeights C c₀ - c₀ =
      (-ordinaryKrigingLagrange C c₀) • (fun _ : n ↦ (1 : ℝ)) := by
    ext i; have hi := congr_fun (ordinaryKriging_kkt_eq hC c₀) i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one] at hi ⊢; linarith
  have hzero : (w - ordinaryKrigingWeights C c₀) ⬝ᵥ (fun _ : n ↦ (1 : ℝ)) = 0 := by
    simp only [dotProduct, Pi.sub_apply, mul_one, Finset.sum_sub_distrib, hw,
      sum_ordinaryKrigingWeights hC c₀, sub_self]
  rw [hkkt, dotProduct_smul, hzero, smul_zero, mul_zero, add_zero]

/-- Ordinary Kriging weights at an observed site `C.col i` equal the `i`-th basis vector. -/
theorem ordinaryKrigingWeights_col_eq [DecidableEq n] {C : Matrix n n ℝ} (hC : C.PosDef) (i : n) :
    ordinaryKrigingWeights C (C.col i) = Pi.single i 1 := by
  rw [ordinaryKrigingWeights_def, ProbabilityTheory.inv_mulVec_col_eq_single hC i]
  have h1 : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ Pi.single i (1 : ℝ) = 1 := by
    simp [dotProduct, Pi.single_apply]
  rw [h1]; simp

/-- Simple Kriging variance never exceeds Ordinary Kriging variance. -/
theorem simpleKrigingVariance_le_ordinaryKrigingVariance [DecidableEq n] [Nonempty n]
    {C : Matrix n n ℝ} (hC : C.PosDef) (c₀ : n → ℝ) (c₀₀ : ℝ) :
    simpleKrigingVariance C c₀ c₀₀ ≤ ordinaryKrigingVariance C c₀ c₀₀ := by
  rw [ordinaryKrigingVariance_def]
  have hnn : 0 ≤ (1 - (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ c₀)) ^ 2 /
      ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ fun _ ↦ 1)) :=
    div_nonneg (sq_nonneg _) (ones_dot_inv_ones_pos hC).le
  linarith

/-- Ordinary Kriging BLUE and exact-interpolation theorem: for nonempty `n` and positive definite
`C`, (1) Ordinary Kriging weights sum to `1`, (2) they uniquely minimize prediction error variance
over all unbiased weights `∑ i, w i = 1`, (3) the predictor exactly interpolates observed values
with zero variance at observed sites, (4) Ordinary Kriging variance is nonnegative under
augmented-block `PosSemidef`, and (5) `simpleKrigingVariance ≤ ordinaryKrigingVariance`. -/
theorem ordinaryKriging_isBLUE_exactInterpolant [DecidableEq n] [Nonempty n] {C : Matrix n n ℝ}
    (hC : C.PosDef) (c₀ : n → ℝ) (c₀₀ : ℝ) :
    (∑ i, ordinaryKrigingWeights C c₀ i = 1) ∧
    (∀ w : n → ℝ, ∑ i, w i = 1 →
      krigingErrorVariance C c₀ c₀₀ (ordinaryKrigingWeights C c₀) ≤
        krigingErrorVariance C c₀ c₀₀ w ∧
      (krigingErrorVariance C c₀ c₀₀ w =
        krigingErrorVariance C c₀ c₀₀ (ordinaryKrigingWeights C c₀) ↔
        w = ordinaryKrigingWeights C c₀)) ∧
    (∀ (i : n) (y : n → ℝ),
      ordinaryKrigingPredictor C (C.col i) y = y i ∧
      ordinaryKrigingVariance C (C.col i) (C i i) = 0) ∧
    ((Matrix.fromBlocks C (Matrix.of fun i (_ : Fin 1) ↦ c₀ i)
        (Matrix.of fun (_ : Fin 1) j ↦ c₀ j) (Matrix.of fun (_ _ : Fin 1) ↦ c₀₀)).PosSemidef →
      0 ≤ ordinaryKrigingVariance C c₀ c₀₀) ∧
    (simpleKrigingVariance C c₀ c₀₀ ≤ ordinaryKrigingVariance C c₀ c₀₀) := by
  refine ⟨sum_ordinaryKrigingWeights hC c₀, ?_, ?_, ?_,
    simpleKrigingVariance_le_ordinaryKrigingVariance hC c₀ c₀₀⟩
  · intro w hw
    rw [krigingErrorVariance_ordinaryKrigingWeights hC,
      krigingErrorVariance_eq_ordinaryKriging_add hC c₀ c₀₀ hw]
    exact posDef_quadForm_min_unique hC _ w _
  · intro i y
    refine ⟨by rw [ordinaryKrigingPredictor_def, ordinaryKrigingWeights_col_eq hC i]
               simp [dotProduct, Pi.single_apply], ?_⟩
    rw [ordinaryKrigingVariance_def, simpleKrigingVariance_col_eq_zero hC i,
      ProbabilityTheory.inv_mulVec_col_eq_single hC i]
    have h1 : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ Pi.single i (1 : ℝ) = 1 := by
      simp [dotProduct, Pi.single_apply]
    rw [h1]; simp
  · intro hblock
    exact (simpleKrigingVariance_nonneg_of_fromBlocks_posSemidef hC hblock).trans
      (simpleKrigingVariance_le_ordinaryKrigingVariance hC c₀ c₀₀)

/-- Probabilistic MSE formula for an unbiased linear predictor of a constant-mean second-order
spatial random field `Z`. -/
theorem integral_sq_linearPredictor_sub_eq_krigingErrorVariance
    {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : X → Ω → ℝ} (hZ : IsSecondOrderField P Z) {μ : ℝ} (hmean : ∀ x, ∫ ω, Z x ω ∂P = μ)
    (x : n → X) (x₀ : X) {w : n → ℝ} (hw : ∑ i, w i = 1) :
    ∫ ω, (∑ i, w i * Z (x i) ω - Z x₀ ω) ^ 2 ∂P =
      krigingErrorVariance (Matrix.of fun i j ↦ cov[Z (x i), Z (x j); P])
        (fun i ↦ cov[Z (x i), Z x₀; P]) (cov[Z x₀, Z x₀; P]) w := by
  have hmem_i : ∀ i : n, MemLp (fun ω ↦ w i * Z (x i) ω) 2 P := fun i ↦ (hZ (x i)).const_mul (w i)
  have hmem_sum := memLp_finset_sum_fun Finset.univ fun i _ ↦ hmem_i i
  have hmem_err : MemLp (fun ω ↦ ∑ i, w i * Z (x i) ω - Z x₀ ω) 2 P := hmem_sum.sub (hZ x₀)
  have hint_i : ∀ i : n, Integrable (fun ω ↦ w i * Z (x i) ω) P :=
    fun i ↦ (hmem_i i).integrable one_le_two
  have hmean_err : ∫ ω, (∑ i, w i * Z (x i) ω - Z x₀ ω) ∂P = 0 := by
    rw [integral_sub (integrable_finset_sum_fun Finset.univ fun i _ ↦ hint_i i)
        ((hZ x₀).integrable one_le_two), integral_finset_sum_fun Finset.univ fun i _ ↦ hint_i i]
    simp_rw [integral_const_mul, hmean]; rw [← Finset.sum_mul, hw, one_mul, sub_self]
  have hvar_eq : ∫ ω, (∑ i, w i * Z (x i) ω - Z x₀ ω) ^ 2 ∂P =
      Var[fun ω ↦ ∑ i, w i * Z (x i) ω - Z x₀ ω; P] := by
    rw [ProbabilityTheory.variance_eq_integral hmem_err.aestronglyMeasurable.aemeasurable,
      hmean_err]; simp
  rw [hvar_eq]
  have hsub : (fun ω ↦ ∑ i, w i * Z (x i) ω - Z x₀ ω) =
      (fun ω ↦ ∑ i, w i * Z (x i) ω) - Z x₀ := rfl
  rw [hsub, ProbabilityTheory.variance_sub hmem_sum (hZ x₀),
    ProbabilityTheory.variance_fun_sum hmem_i,
    ← ProbabilityTheory.covariance_self (hZ x₀).aestronglyMeasurable.aemeasurable]
  have hcov_sum :
      cov[fun ω ↦ ∑ i, w i * Z (x i) ω, Z x₀; P] = ∑ i, w i * cov[Z (x i), Z x₀; P] := by
    have hfun : (fun ω ↦ ∑ i, w i * Z (x i) ω) = ∑ i, (fun ω ↦ w i * Z (x i) ω) := by ext ω; simp
    rw [hfun, ProbabilityTheory.covariance_sum_left hmem_i (hZ x₀)]
    exact Finset.sum_congr rfl fun i _ ↦ ProbabilityTheory.covariance_const_mul_left (w i)
  have hcov_ij : ∀ i j : n,
      cov[fun ω ↦ w i * Z (x i) ω, fun ω ↦ w j * Z (x j) ω; P] =
        w i * (cov[Z (x i), Z (x j); P] * w j) := fun i j ↦ by
    rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right]
    ring
  rw [hcov_sum]; simp_rw [hcov_ij]; rw [krigingErrorVariance_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]; ring

/-- Probabilistic MSE BLUE optimality of Ordinary Kriging for a constant-mean second-order
spatial random field. -/
theorem ordinaryKriging_probabilistic_mse_BLUE
    {Ω X : Type*} [MeasurableSpace Ω] [DecidableEq n] [Nonempty n]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : X → Ω → ℝ} (hZ : IsSecondOrderField P Z)
    {μ : ℝ} (hmean : ∀ x, ∫ ω, Z x ω ∂P = μ) (x : n → X) (x₀ : X)
    (hC : (Matrix.of fun i j ↦ cov[Z (x i), Z (x j); P]).PosDef) :
    let C : Matrix n n ℝ := Matrix.of fun i j ↦ cov[Z (x i), Z (x j); P]
    let c₀ : n → ℝ := fun i ↦ cov[Z (x i), Z x₀; P]
    let c₀₀ : ℝ := cov[Z x₀, Z x₀; P]
    let wOK : n → ℝ := ordinaryKrigingWeights C c₀
    (∫ ω, (∑ i, wOK i * Z (x i) ω - Z x₀ ω) ^ 2 ∂P = ordinaryKrigingVariance C c₀ c₀₀) ∧
    ∀ w : n → ℝ, ∑ i, w i = 1 →
      ∫ ω, (∑ i, wOK i * Z (x i) ω - Z x₀ ω) ^ 2 ∂P ≤
        ∫ ω, (∑ i, w i * Z (x i) ω - Z x₀ ω) ^ 2 ∂P := by
  intro C c₀ c₀₀ wOK
  have hOK_sum : ∑ i, wOK i = 1 := sum_ordinaryKrigingWeights hC c₀
  refine ⟨by rw [integral_sq_linearPredictor_sub_eq_krigingErrorVariance hZ hmean x x₀ hOK_sum,
                 krigingErrorVariance_ordinaryKrigingWeights hC], fun w hw ↦ ?_⟩
  rw [integral_sq_linearPredictor_sub_eq_krigingErrorVariance hZ hmean x x₀ hOK_sum,
    integral_sq_linearPredictor_sub_eq_krigingErrorVariance hZ hmean x x₀ hw]
  exact ((ordinaryKriging_isBLUE_exactInterpolant hC c₀ c₀₀).2.1 w hw).1

/-- Matheron's variogram KKT equivalence for Ordinary Kriging: under `C i j = C₀ - Γ i j` and
`c₀ i = C₀ - γ₀ i`, the covariance KKT system is equivalent to `Γ *ᵥ w + (-λ) • 1 = γ₀`, and
the prediction error variance equals `2 * w ⬝ᵥ γ₀ - w ⬝ᵥ (Γ *ᵥ w)`. -/
theorem ordinaryKriging_variogram_system (Γ : Matrix n n ℝ) (γ₀ : n → ℝ) (C₀ : ℝ)
    {w : n → ℝ} (hw : ∑ i, w i = 1) (lam : ℝ) :
    let C : Matrix n n ℝ := Matrix.of fun i j ↦ C₀ - Γ i j
    let c₀ : n → ℝ := fun i ↦ C₀ - γ₀ i
    (C *ᵥ w + lam • (fun _ : n ↦ (1 : ℝ)) = c₀ ↔
      Γ *ᵥ w + (-lam) • (fun _ : n ↦ (1 : ℝ)) = γ₀) ∧
    krigingErrorVariance C c₀ C₀ w = 2 * (w ⬝ᵥ γ₀) - w ⬝ᵥ (Γ *ᵥ w) := by
  intro C c₀
  have hCw : ∀ i : n, (C *ᵥ w) i = C₀ - (Γ *ᵥ w) i := fun i ↦ by
    simp only [C, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hw, mul_one]
  constructor
  · constructor <;> intro h <;> ext i <;> have hi := congr_fun h i <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, hCw i, c₀] at hi ⊢ <;> linarith
  · rw [krigingErrorVariance_def]
    have hwc0 : w ⬝ᵥ c₀ = C₀ - w ⬝ᵥ γ₀ := by
      simp only [c₀, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    have hwCw : w ⬝ᵥ (C *ᵥ w) = C₀ - w ⬝ᵥ (Γ *ᵥ w) := by
      simp only [dotProduct, hCw, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    rw [hwc0, hwCw]; ring

/-! #### 6C. Universal Kriging -/

variable [DecidableEq n] [Fintype p] [DecidableEq p]

/-- Universal Kriging weight vector `w_UK = C⁻¹ (c₀ + F (Fᵀ C⁻¹ F)⁻¹ (f₀ - Fᵀ C⁻¹ c₀))`. -/
noncomputable def universalKrigingWeights (C : Matrix n n ℝ) (F : Matrix n p ℝ)
    (f₀ : p → ℝ) (c₀ : n → ℝ) : n → ℝ :=
  C⁻¹ *ᵥ (c₀ + F *ᵥ (ProbabilityTheory.glsDispersionMatrix C F *ᵥ
    ProbabilityTheory.krigingDiscrepancy C F f₀ c₀))

/-- Definitional expansion of `universalKrigingWeights`. -/
theorem universalKrigingWeights_def (C : Matrix n n ℝ) (F : Matrix n p ℝ)
    (f₀ : p → ℝ) (c₀ : n → ℝ) :
    universalKrigingWeights C F f₀ c₀ = C⁻¹ *ᵥ (c₀ + F *ᵥ
      (ProbabilityTheory.glsDispersionMatrix C F *ᵥ
        ProbabilityTheory.krigingDiscrepancy C F f₀ c₀)) := by rfl

/-- Universal Kriging predictor `w_UK ⬝ᵥ y`. -/
noncomputable def universalKrigingPredictor (C : Matrix n n ℝ) (F : Matrix n p ℝ)
    (f₀ : p → ℝ) (c₀ y : n → ℝ) : ℝ :=
  universalKrigingWeights C F f₀ c₀ ⬝ᵥ y

/-- Definitional expansion of `universalKrigingPredictor`. -/
theorem universalKrigingPredictor_def (C : Matrix n n ℝ) (F : Matrix n p ℝ)
    (f₀ : p → ℝ) (c₀ y : n → ℝ) :
    universalKrigingPredictor C F f₀ c₀ y = universalKrigingWeights C F f₀ c₀ ⬝ᵥ y := by rfl

/-- Universal Kriging variance (unit scale `σSq = 1`), coinciding with
`ProbabilityTheory.krigingVariance`. -/
noncomputable def universalKrigingVariance (C : Matrix n n ℝ) (F : Matrix n p ℝ)
    (f₀ : p → ℝ) (c₀ : n → ℝ) (c₀₀ : ℝ) : ℝ :=
  ProbabilityTheory.krigingVariance C F 1 c₀₀ f₀ c₀

/-- Definitional expansion of `universalKrigingVariance`. -/
theorem universalKrigingVariance_def (C : Matrix n n ℝ) (F : Matrix n p ℝ)
    (f₀ : p → ℝ) (c₀ : n → ℝ) (c₀₀ : ℝ) :
    universalKrigingVariance C F f₀ c₀ c₀₀ = ProbabilityTheory.krigingVariance C F 1 c₀₀ f₀ c₀ := by
  rfl

/-- Universal Kriging weights satisfy the linear unbiasedness constraint `Fᵀ *ᵥ w_UK = f₀`. -/
theorem transpose_mulVec_universalKrigingWeights {C : Matrix n n ℝ} (hC : C.PosDef)
    {F : Matrix n p ℝ} (hF : Function.Injective F.mulVec) (f₀ : p → ℝ) (c₀ : n → ℝ) :
    Fᵀ *ᵥ universalKrigingWeights C F f₀ c₀ = f₀ := by
  rw [universalKrigingWeights_def, Matrix.mulVec_add, Matrix.mulVec_add]
  have hgram : Fᵀ *ᵥ (C⁻¹ *ᵥ (F *ᵥ (ProbabilityTheory.glsDispersionMatrix C F *ᵥ
      ProbabilityTheory.krigingDiscrepancy C F f₀ c₀))) =
      ProbabilityTheory.krigingDiscrepancy C F f₀ c₀ := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← ProbabilityTheory.glsGramMatrix_def,
      Matrix.mulVec_mulVec, ProbabilityTheory.glsGramMatrix_mul_glsDispersionMatrix hC hF,
      Matrix.one_mulVec]
  rw [hgram, ProbabilityTheory.krigingDiscrepancy_def]; abel

/-- Equivalence between the primal Universal Kriging predictor `w_UK ⬝ᵥ y` and the dual
GLS-plus-residual form `ProbabilityTheory.krigingMean`. -/
theorem universalKrigingPredictor_eq_krigingMean {C : Matrix n n ℝ} (hC : C.PosDef)
    (F : Matrix n p ℝ) (f₀ : p → ℝ) (c₀ y : n → ℝ) :
    universalKrigingPredictor C F f₀ c₀ y = ProbabilityTheory.krigingMean C F y f₀ c₀ := by
  rw [universalKrigingPredictor_def, universalKrigingWeights_def,
    ProbabilityTheory.krigingMean_def, ProbabilityTheory.krigingDualWeights_def,
    ProbabilityTheory.krigingDiscrepancy_def]
  set D := ProbabilityTheory.glsDispersionMatrix C F
  set u := C⁻¹ *ᵥ y
  set β := ProbabilityTheory.glsEstimator C F y
  have hβ : β = D *ᵥ (Fᵀ *ᵥ u) := ProbabilityTheory.glsEstimator_def C F y
  have hCinv : C⁻¹.IsSymm := posDef_isSymm hC.inv
  have hD : D.IsSymm := ProbabilityTheory.isSymm_glsDispersionMatrix (posDef_isSymm hC) F
  have h1 : (C⁻¹ *ᵥ c₀) ⬝ᵥ y = u ⬝ᵥ c₀ := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hCinv.eq]
  have h2 : (C⁻¹ *ᵥ (F *ᵥ (D *ᵥ (f₀ - Fᵀ *ᵥ (C⁻¹ *ᵥ c₀))))) ⬝ᵥ y =
      (f₀ - Fᵀ *ᵥ (C⁻¹ *ᵥ c₀)) ⬝ᵥ β := by
    rw [hβ, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hCinv.eq,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hD.eq, dotProduct_comm]
  have h3 : (Fᵀ *ᵥ (C⁻¹ *ᵥ c₀)) ⬝ᵥ β = (C⁻¹ *ᵥ (F *ᵥ β)) ⬝ᵥ c₀ := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hCinv.eq]
  rw [Matrix.mulVec_add, add_dotProduct, h1, h2, sub_dotProduct, h3,
    Matrix.mulVec_sub, sub_dotProduct, dotProduct_comm β f₀]; ring

/-- Error variance at `universalKrigingWeights` equals `universalKrigingVariance`. -/
theorem krigingErrorVariance_universalKrigingWeights {C : Matrix n n ℝ} (hC : C.PosDef)
    {F : Matrix n p ℝ} (hF : Function.Injective F.mulVec)
    (f₀ : p → ℝ) (c₀ : n → ℝ) (c₀₀ : ℝ) :
    krigingErrorVariance C c₀ c₀₀ (universalKrigingWeights C F f₀ c₀) =
      universalKrigingVariance C F f₀ c₀ c₀₀ := by
  rw [krigingErrorVariance_eq_simpleKriging_add hC, universalKrigingVariance_def,
    ProbabilityTheory.krigingVariance_def, one_mul, simpleKrigingVariance_def]
  set D := ProbabilityTheory.glsDispersionMatrix C F
  set d := ProbabilityTheory.krigingDiscrepancy C F f₀ c₀
  have hdiff : universalKrigingWeights C F f₀ c₀ - simpleKrigingWeights C c₀ =
      C⁻¹ *ᵥ (F *ᵥ (D *ᵥ d)) := by
    rw [universalKrigingWeights_def, simpleKrigingWeights_def, Matrix.mulVec_add,
      add_sub_cancel_left]
  rw [hdiff]
  have hCw : C *ᵥ (C⁻¹ *ᵥ (F *ᵥ (D *ᵥ d))) = F *ᵥ (D *ᵥ d) := by
    rw [Matrix.mulVec_mulVec, posDef_mul_inv_self hC, Matrix.one_mulVec]
  rw [hCw]
  have hstep1 : (C⁻¹ *ᵥ (F *ᵥ (D *ᵥ d))) ⬝ᵥ (F *ᵥ (D *ᵥ d)) =
      (D *ᵥ d) ⬝ᵥ (Fᵀ *ᵥ (C⁻¹ *ᵥ (F *ᵥ (D *ᵥ d)))) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hstep2 : Fᵀ *ᵥ (C⁻¹ *ᵥ (F *ᵥ (D *ᵥ d))) = d := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← ProbabilityTheory.glsGramMatrix_def,
      Matrix.mulVec_mulVec, ProbabilityTheory.glsGramMatrix_mul_glsDispersionMatrix hC hF,
      Matrix.one_mulVec]
  rw [hstep1, hstep2, dotProduct_comm (D *ᵥ d) d]

/-- Quadratic excess decomposition for any unbiased weights `Fᵀ *ᵥ w = f₀` relative to
Universal Kriging weights. -/
theorem krigingErrorVariance_eq_universalKriging_add {C : Matrix n n ℝ} (hC : C.PosDef)
    {F : Matrix n p ℝ} (hF : Function.Injective F.mulVec)
    (f₀ : p → ℝ) (c₀ : n → ℝ) (c₀₀ : ℝ) {w : n → ℝ} (hw : Fᵀ *ᵥ w = f₀) :
    krigingErrorVariance C c₀ c₀₀ w = universalKrigingVariance C F f₀ c₀ c₀₀ +
      (w - universalKrigingWeights C F f₀ c₀) ⬝ᵥ (C *ᵥ (w -
        universalKrigingWeights C F f₀ c₀)) := by
  rw [krigingErrorVariance_sub_expand (posDef_isSymm hC) c₀ c₀₀ w
      (universalKrigingWeights C F f₀ c₀), krigingErrorVariance_universalKrigingWeights hC hF]
  have hkkt : C *ᵥ universalKrigingWeights C F f₀ c₀ - c₀ =
      F *ᵥ (ProbabilityTheory.glsDispersionMatrix C F *ᵥ
        ProbabilityTheory.krigingDiscrepancy C F f₀ c₀) := by
    rw [universalKrigingWeights_def, Matrix.mulVec_mulVec, posDef_mul_inv_self hC,
      Matrix.one_mulVec, add_sub_cancel_left]
  have hzero : (w - universalKrigingWeights C F f₀ c₀) ⬝ᵥ
      (F *ᵥ (ProbabilityTheory.glsDispersionMatrix C F *ᵥ
        ProbabilityTheory.krigingDiscrepancy C F f₀ c₀)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub,
      hw, transpose_mulVec_universalKrigingWeights hC hF, sub_self, zero_dotProduct]
  rw [hkkt, hzero, mul_zero, add_zero]

/-- Constrained BLUE optimality of Universal Kriging over all unbiased weights `Fᵀ *ᵥ w = f₀`. -/
theorem universalKriging_isBLUE {C : Matrix n n ℝ} (hC : C.PosDef)
    {F : Matrix n p ℝ} (hF : Function.Injective F.mulVec)
    (f₀ : p → ℝ) (c₀ : n → ℝ) (c₀₀ : ℝ) {w : n → ℝ} (hw : Fᵀ *ᵥ w = f₀) :
    universalKrigingVariance C F f₀ c₀ c₀₀ ≤ krigingErrorVariance C c₀ c₀₀ w ∧
      (krigingErrorVariance C c₀ c₀₀ w = universalKrigingVariance C F f₀ c₀ c₀₀ ↔
        w = universalKrigingWeights C F f₀ c₀) := by
  rw [krigingErrorVariance_eq_universalKriging_add hC hF f₀ c₀ c₀₀ hw]
  exact posDef_quadForm_min_unique hC _ w _

/-- Exact interpolation property of the Universal Kriging predictor at any observed site. -/
theorem universalKrigingPredictor_col_eq {C : Matrix n n ℝ} (hC : C.PosDef)
    (F : Matrix n p ℝ) (y : n → ℝ) (i : n) :
    universalKrigingPredictor C F (F.row i) (C.col i) y = y i := by
  rw [universalKrigingPredictor_eq_krigingMean hC, ProbabilityTheory.krigingMean_col_eq hC]

/-- Zero Universal Kriging prediction variance at any observed site. -/
theorem universalKrigingVariance_col_eq_zero {C : Matrix n n ℝ} (hC : C.PosDef)
    (F : Matrix n p ℝ) (i : n) :
    universalKrigingVariance C F (F.row i) (C.col i) (C i i) = 0 :=
  ProbabilityTheory.krigingVariance_col_eq_zero hC F 1 i

/-- Nonnegativity of Universal Kriging variance from augmented-block `PosSemidef`. -/
theorem universalKrigingVariance_nonneg_of_fromBlocks_posSemidef {C : Matrix n n ℝ}
    (hC : C.PosDef) {F : Matrix n p ℝ} (hF : Function.Injective F.mulVec)
    {c₀ : n → ℝ} {c₀₀ : ℝ}
    (hblock : (Matrix.fromBlocks C (Matrix.of fun i (_ : Fin 1) ↦ c₀ i)
      (Matrix.of fun (_ : Fin 1) j ↦ c₀ j) (Matrix.of fun (_ _ : Fin 1) ↦ c₀₀)).PosSemidef)
    (f₀ : p → ℝ) : 0 ≤ universalKrigingVariance C F f₀ c₀ c₀₀ :=
  ProbabilityTheory.krigingVariance_nonneg_of_fromBlocks_posSemidef hC hF zero_le_one hblock f₀

/-- Specialization of Universal Kriging with constant trend `F = 1` (`p = Fin 1`) recovers
Ordinary Kriging weights, predictor, and variance identically. -/
theorem universalKriging_const_eq_ordinaryKriging [Nonempty n] {C : Matrix n n ℝ}
    (hC : C.PosDef) (c₀ : n → ℝ) (c₀₀ : ℝ) (y : n → ℝ) :
    let F1 : Matrix n (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let f1 : Fin 1 → ℝ := fun _ ↦ 1
    universalKrigingWeights C F1 f1 c₀ = ordinaryKrigingWeights C c₀ ∧
    universalKrigingPredictor C F1 f1 c₀ y = ordinaryKrigingPredictor C c₀ y ∧
    universalKrigingVariance C F1 f1 c₀ c₀₀ = ordinaryKrigingVariance C c₀ c₀₀ := by
  intro F1 f1
  set s : ℝ := (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ fun _ ↦ 1)
  have hs_ne : s ≠ 0 := (ones_dot_inv_ones_pos hC).ne'
  have hgram : ProbabilityTheory.glsGramMatrix C F1 = Matrix.of fun (_ _ : Fin 1) ↦ s := by
    ext a b; fin_cases a; fin_cases b
    simp only [ProbabilityTheory.glsGramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, F1, one_mul, mul_one, s, dotProduct, Matrix.mulVec]; rw [Finset.sum_comm]
  have hdisp : ProbabilityTheory.glsDispersionMatrix C F1 = Matrix.of fun (_ _ : Fin 1) ↦ s⁻¹ := by
    rw [ProbabilityTheory.glsDispersionMatrix_def, hgram]
    refine Matrix.inv_eq_right_inv ?_
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply, mul_inv_cancel₀ hs_ne]
  have hdisc : ProbabilityTheory.krigingDiscrepancy C F1 f1 c₀ =
      fun _ ↦ 1 - (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ c₀) := by
    ext a; fin_cases a; simp [F1, f1, Matrix.mulVec, dotProduct]
  have hDw : ProbabilityTheory.glsDispersionMatrix C F1 *ᵥ
      ProbabilityTheory.krigingDiscrepancy C F1 f1 c₀ =
      fun _ ↦ (1 - (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ c₀)) / s := by
    ext a; fin_cases a; rw [hdisp, hdisc]; simp [Matrix.mulVec, dotProduct, div_eq_inv_mul]
  have hFDw : F1 *ᵥ (ProbabilityTheory.glsDispersionMatrix C F1 *ᵥ
      ProbabilityTheory.krigingDiscrepancy C F1 f1 c₀) =
      ((1 - (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (C⁻¹ *ᵥ c₀)) / s) • (fun _ : n ↦ (1 : ℝ)) := by
    ext i; rw [hDw]; simp [F1, Matrix.mulVec, dotProduct]
  have hw : universalKrigingWeights C F1 f1 c₀ = ordinaryKrigingWeights C c₀ := by
    rw [universalKrigingWeights_def, hFDw, Matrix.mulVec_add, Matrix.mulVec_smul,
      ordinaryKrigingWeights_def]
  refine ⟨hw, by rw [universalKrigingPredictor_def, hw, ordinaryKrigingPredictor_def], ?_⟩
  rw [universalKrigingVariance_def, ProbabilityTheory.krigingVariance_def, one_mul,
    ordinaryKrigingVariance_def, simpleKrigingVariance_def, hDw, hdisc]
  simp only [Fin.sum_univ_one, dotProduct, s, one_mul]; ring

end Kriging

/-! ### Section 7: Non-Vacuity and Sharpness Witnesses -/

/-- Negative CND witness: `-(x - y)²` is symmetric on `ℝ` but not conditionally negative
definite. -/
theorem not_isConditionallyNegDef_neg_sub_sq :
    ¬ IsConditionallyNegDef (fun x y : ℝ ↦ -(x - y) ^ 2) :=
  TauCeti.not_isConditionallyNegDef_neg_sub_sq

/-- Non-degenerate existence witnesses for exponential, Gaussian, power, and Matérn
semivariograms on `ℝ`, each strictly positive at `(0, 1)`. -/
theorem exists_nontrivial_canonical_semivariograms :
    0 < exponentialSemivariogram (V := ℝ) 1 1 zero_le_one zero_lt_one 0 1 ∧
    0 < gaussianSemivariogram (V := ℝ) 1 1 zero_le_one zero_lt_one 0 1 ∧
    0 < powerSemivariogram (V := ℝ) 1 1 zero_le_one zero_lt_one (by norm_num) 0 1 ∧
    0 < maternSemivariogram (V := ℝ) 1 1 1 zero_le_one zero_lt_one zero_lt_one 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [exponentialSemivariogram_apply, zero_sub, norm_neg, Real.norm_eq_abs, abs_one,
      div_one, one_mul, sub_pos]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  · simp only [gaussianSemivariogram_apply, zero_sub, norm_neg, Real.norm_eq_abs, abs_one,
      one_pow, div_one, one_mul, sub_pos]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  · simp only [powerSemivariogram_apply, zero_sub, norm_neg, Real.norm_eq_abs, abs_one,
      Real.one_rpow, mul_one, zero_lt_one]
  · simp only [maternSemivariogram_apply, zero_sub, norm_neg, Real.norm_eq_abs, abs_one,
      div_one, one_mul, sub_pos]
    have hprof := Real.maternProfile_eq_integral_exp_mul_maternMixingDensity zero_lt_one (1 : ℝ)
    have hmass := Real.integral_maternMixingDensity_Ioi zero_lt_one
    have h1 := Real.integrableOn_exp_neg_mul_maternMixingDensity_Ioi 1 1
    have h2 := Real.integrableOn_maternMixingDensity_Ioi 1
    have hpos_on : ∀ a ∈ Set.Ioi (0 : ℝ),
        0 < (1 - Real.exp (-a * (1 : ℝ) ^ 2)) * Real.maternMixingDensity 1 a := fun a ha ↦ by
      have ha' : (0 : ℝ) < a := ha
      exact mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
        (Real.maternMixingDensity_pos zero_lt_one ha)
    have hsub : 0 < ∫ a in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-a * (1 : ℝ) ^ 2)) * Real.maternMixingDensity 1 a := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha ↦ (hpos_on a ha).le)
        ((h2.sub h1).congr (Filter.Eventually.of_forall fun a ↦ by dsimp; ring))).mpr ?_
      rw [Set.inter_eq_right.mpr (fun a ha ↦ (hpos_on a ha).ne'), Real.volume_Ioi]
      exact WithTop.top_pos
    have heq : (∫ a in Set.Ioi (0 : ℝ), Real.maternMixingDensity 1 a) -
        (∫ a in Set.Ioi (0 : ℝ), Real.exp (-a * (1 : ℝ) ^ 2) * Real.maternMixingDensity 1 a) =
        ∫ a in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-a * (1 : ℝ) ^ 2)) * Real.maternMixingDensity 1 a := by
      rw [← integral_sub h2 h1]; exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by ring
    linarith

/-- Concrete 2-site Ordinary Kriging witness (`C = !![1, 1/2; 1/2, 1]`, `c₀ = ![1/2, 1/4]`,
`c₀₀ = 1`) demonstrating exact weights `![3/4, 1/4]`, exact interpolation at site `0`,
strictly positive Ordinary Kriging variance `15/16`, and strictly lower error variance than
naive equal weights `![1/2, 1/2]`. -/
private theorem ordinaryKriging_two_site_witness :
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1 / 2; 1 / 2, 1]
    let c₀ : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 4]
    let c₀₀ : ℝ := 1
    C.PosDef ∧ ordinaryKrigingWeights C c₀ = ![(3 / 4 : ℝ), 1 / 4] ∧
    ordinaryKrigingPredictor C (C.col 0) ![(2 : ℝ), 5] = 2 ∧
    ordinaryKrigingVariance C c₀ c₀₀ = 15 / 16 ∧ 0 < ordinaryKrigingVariance C c₀ c₀₀ ∧
    ordinaryKrigingVariance C c₀ c₀₀ < krigingErrorVariance C c₀ c₀₀ ![(1 / 2 : ℝ), 1 / 2] := by
  intro C c₀ c₀₀
  have hC : C.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [C], fun x hx ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, C,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : x 0 * (1 * x 0 + 1 / 2 * x 1) + x 1 * (1 / 2 * x 0 + 1 * x 1) =
        (x 0 + x 1 / 2) ^ 2 + 3 / 4 * x 1 ^ 2 := by ring
    rw [hsq]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> [exact h0; exact hx1])
      rw [hx1, zero_div, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]; positivity
    · positivity
  have hCinv : C⁻¹ = !![(4 / 3 : ℝ), -(2 / 3); -(2 / 3), 4 / 3] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hw : ordinaryKrigingWeights C c₀ = ![(3 / 4 : ℝ), 1 / 4] := by
    rw [ordinaryKrigingWeights_def, hCinv]
    ext i; fin_cases i <;> simp [c₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two] <;> norm_num
  have hvar : ordinaryKrigingVariance C c₀ c₀₀ = 15 / 16 := by
    rw [ordinaryKrigingVariance_def, simpleKrigingVariance_def, hCinv]
    simp [c₀, c₀₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  have heq_var : krigingErrorVariance C c₀ c₀₀ ![(1 / 2 : ℝ), 1 / 2] = 1 := by
    rw [krigingErrorVariance_def]
    simp [C, c₀, c₀₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  refine ⟨hC, hw, ((ordinaryKriging_isBLUE_exactInterpolant hC c₀ c₀₀).2.2.1 0 ![2, 5]).1,
    hvar, by linarith, by linarith⟩

end PaperLib.ProbStats.ConditionalSpatial

end
