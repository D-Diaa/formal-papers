module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.CompletelyMonotone.Schoenberg
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intrinsic Semivariograms, Schoenberg Equivalence, and Simple/Ordinary Kriging BLUP

This module formalizes the foundational theory of intrinsic spatial geostatistics and optimal
linear spatial prediction under standard Lean axioms:

1. **Conditionally negative-definite (CND) semivariograms and centered Gram kernels**:
   For an arbitrary index set `X`, `IsConditionallyNegDefVariogram γ` characterizes symmetric
   zero-diagonal kernels `γ : X → X → ℝ` satisfying `∑ i, ∑ j, c i * c j * γ (x i) (x j) ≤ 0`
   whenever `∑ i, c i = 0`. We establish nonnegativity, algebraic closure properties, and the
   centered Gram kernel `centeredGramKernel γ x₀ x y = (γ x x₀ + γ y x₀ - γ x y) / 2`.
2. **Schoenberg equivalences and finite Euclidean embeddings**:
   We prove the equivalence between `IsConditionallyNegDefVariogram γ`, positive semidefiniteness
   of the centered Gram kernel at any (or every) basepoint `x₀ : X`, positive semidefiniteness of
   the Gaussian-exponential kernels `fun x y ↦ Real.exp (-(t * γ x y))` for all `t > 0`
   (`schoenberg_cnd_iff_expNegGaussian_pd`), and realizability of every finite sample as squared
   Euclidean distances in `EuclideanSpace ℝ (Fin n)`.
3. **Simple Kriging BLUP and Schur complement variance**:
   For a positive-definite covariance matrix `K : Matrix n n ℝ`, we prove exact quadratic
   completion of the prediction mean squared error, establishing global optimality, strict
   uniqueness, normal equations, exact interpolation at sampled sites, and Schur-complement
   nonnegativity for positive-semidefinite bordered covariance matrices
   (`simpleKriging_uniqueBLUP_schurVariance`).
4. **Ordinary Kriging BLUP under an unknown constant mean**:
   For `[Nonempty n]` and `K.PosDef`, we solve the bordered Lagrange-multiplier KKT system
   `K *ᵥ w + λ • 1 = k₀`, `∑ i, w i = 1`, prove exact unbiased MSE decomposition, unique BLUP
   optimality, exact interpolation, strict quantification of the unknown-mean variance penalty,
   and equivalence with the intrinsic variogram KKT system
   (`ordinaryKriging_lagrangeUnbiased_blup`).
5. **Non-vacuity and sharpness witnesses**:
   We exhibit positive CND variogram witnesses (`(x - y) ^ 2` and `1 - Real.exp (-|x - y|)`),
   a negative witness (`-(x - y) ^ 2`), and a concrete two-site Kriging system with a strictly
   positive Lagrange variance penalty.
-/

public section

namespace PaperLib.Statistics.KrigingHorvitzResolution

open scoped BigOperators Matrix

/-! ### Section 1: Conditionally Negative-Definite Semivariograms & Centered Gram Kernels -/

section Variogram

variable {X Y : Type*}

/-- A real kernel `γ : X → X → ℝ` is a conditionally negative-definite (CND) semivariogram if it
vanishes on the diagonal, is symmetric, and satisfies
`∑ i, ∑ j, c i * c j * γ (x i) (x j) ≤ 0` for all finite point configurations `x : Fin n → X`
and zero-sum weights `c : Fin n → ℝ`. -/
def IsConditionallyNegDefVariogram (γ : X → X → ℝ) : Prop :=
  (∀ x, γ x x = 0) ∧ (∀ x y, γ x y = γ y x) ∧
    ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * γ (x i) (x j) ≤ 0

/-- Definitional expansion of `IsConditionallyNegDefVariogram`. -/
theorem isConditionallyNegDefVariogram_def (γ : X → X → ℝ) :
    IsConditionallyNegDefVariogram γ =
      ((∀ x, γ x x = 0) ∧ (∀ x y, γ x y = γ y x) ∧
        ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
          ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * γ (x i) (x j) ≤ 0) := by
  rfl

/-- Characterization of `IsConditionallyNegDefVariogram` via diagonal vanishing, symmetry, and
nonpositivity on zero-sum finite linear combinations. -/
theorem isConditionallyNegDefVariogram_iff {γ : X → X → ℝ} :
    IsConditionallyNegDefVariogram γ ↔
      (∀ x, γ x x = 0) ∧ (∀ x y, γ x y = γ y x) ∧
        ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
          ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * γ (x i) (x j) ≤ 0 := by
  rfl

private theorem isConditionallyNegDefVariogram_iff_diag_and_tauCeti {γ : X → X → ℝ} :
    IsConditionallyNegDefVariogram γ ↔
      (∀ x, γ x x = 0) ∧ TauCeti.IsConditionallyNegDef γ := by
  rw [isConditionallyNegDefVariogram_iff, TauCeti.isConditionallyNegDef_iff]

/-- A CND semivariogram vanishes on the diagonal. -/
theorem IsConditionallyNegDefVariogram.diag {γ : X → X → ℝ}
    (hγ : IsConditionallyNegDefVariogram γ) (x : X) : γ x x = 0 :=
  hγ.1 x

/-- A CND semivariogram is symmetric. -/
theorem IsConditionallyNegDefVariogram.symm {γ : X → X → ℝ}
    (hγ : IsConditionallyNegDefVariogram γ) (x y : X) : γ x y = γ y x :=
  hγ.2.1 x y

/-- Zero-sum finite quadratic forms of a CND semivariogram over `Fin n` are nonpositive. -/
theorem IsConditionallyNegDefVariogram.fin_sum_nonpos {γ : X → X → ℝ}
    (hγ : IsConditionallyNegDefVariogram γ) {n : ℕ} (x : Fin n → X) {c : Fin n → ℝ}
    (hc : ∑ i, c i = 0) :
    ∑ i, ∑ j, c i * c j * γ (x i) (x j) ≤ 0 :=
  hγ.2.2 n x c hc

/-- Zero-sum finite quadratic forms of a CND semivariogram over any `Fintype` are nonpositive. -/
theorem IsConditionallyNegDefVariogram.sum_nonpos {ι : Type*} [Fintype ι] {γ : X → X → ℝ}
    (hγ : IsConditionallyNegDefVariogram γ) (x : ι → X) {c : ι → ℝ} (hc : ∑ i, c i = 0) :
    ∑ i, ∑ j, c i * c j * γ (x i) (x j) ≤ 0 :=
  (isConditionallyNegDefVariogram_iff_diag_and_tauCeti.mp hγ).2.sum_nonpos x hc

/-- Every CND semivariogram is everywhere nonnegative, proved from the two-point zero-sum
contrast `(1, -1)`. -/
theorem IsConditionallyNegDefVariogram.nonneg {γ : X → X → ℝ}
    (hγ : IsConditionallyNegDefVariogram γ) (x y : X) : 0 ≤ γ x y := by
  have hc : ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i = 0 := by
    simp [Fin.sum_univ_two]
  have hle := hγ.fin_sum_nonpos (![x, y] : Fin 2 → X) hc
  simp [Fin.sum_univ_two, hγ.diag, hγ.symm y x] at hle
  linarith

/-- Extensional congruence for CND semivariograms. -/
theorem IsConditionallyNegDefVariogram.congr {γ₁ γ₂ : X → X → ℝ}
    (hγ : IsConditionallyNegDefVariogram γ₁) (h : ∀ x y, γ₁ x y = γ₂ x y) :
    IsConditionallyNegDefVariogram γ₂ := by
  rw [isConditionallyNegDefVariogram_iff_diag_and_tauCeti] at hγ ⊢
  exact ⟨fun x ↦ by rw [← h x x, hγ.1 x], hγ.2.congr h⟩

/-- Pullback of a CND semivariogram along any map `g : Y → X`. -/
theorem IsConditionallyNegDefVariogram.comp {γ : X → X → ℝ}
    (hγ : IsConditionallyNegDefVariogram γ) (g : Y → X) :
    IsConditionallyNegDefVariogram (fun x y : Y ↦ γ (g x) (g y)) := by
  rw [isConditionallyNegDefVariogram_iff_diag_and_tauCeti] at hγ ⊢
  exact ⟨fun x ↦ hγ.1 (g x), hγ.2.comp g⟩

/-- Equivalence invariance of CND semivariograms under reindexing. -/
theorem isConditionallyNegDefVariogram_comp_equiv_iff {γ : X → X → ℝ} (e : Y ≃ X) :
    IsConditionallyNegDefVariogram (fun x y : Y ↦ γ (e x) (e y)) ↔
      IsConditionallyNegDefVariogram γ := by
  constructor
  · intro h
    refine (h.comp e.symm).congr ?_
    intro x y
    simp
  · exact fun h ↦ h.comp e

/-- The sum of two CND semivariograms is a CND semivariogram. -/
theorem IsConditionallyNegDefVariogram.add {γ₁ γ₂ : X → X → ℝ}
    (h₁ : IsConditionallyNegDefVariogram γ₁) (h₂ : IsConditionallyNegDefVariogram γ₂) :
    IsConditionallyNegDefVariogram (fun x y ↦ γ₁ x y + γ₂ x y) := by
  rw [isConditionallyNegDefVariogram_iff_diag_and_tauCeti] at h₁ h₂ ⊢
  exact ⟨fun x ↦ by simp [h₁.1 x, h₂.1 x], h₁.2.add h₂.2⟩

/-- A nonnegative scalar multiple of a CND semivariogram is a CND semivariogram. -/
theorem IsConditionallyNegDefVariogram.smul {γ : X → X → ℝ}
    (hγ : IsConditionallyNegDefVariogram γ) {r : ℝ} (hr : 0 ≤ r) :
    IsConditionallyNegDefVariogram (fun x y ↦ r * γ x y) := by
  rw [isConditionallyNegDefVariogram_iff_diag_and_tauCeti] at hγ ⊢
  exact ⟨fun x ↦ by simp [hγ.1 x], hγ.2.smul hr⟩

/-- The identically zero kernel is a CND semivariogram. -/
theorem isConditionallyNegDefVariogram_zero :
    IsConditionallyNegDefVariogram (fun _ _ : X ↦ (0 : ℝ)) := by
  rw [isConditionallyNegDefVariogram_iff_diag_and_tauCeti]
  exact ⟨fun _ ↦ rfl, TauCeti.isConditionallyNegDef_zero⟩

/-- Finite sums of CND semivariograms are CND semivariograms. -/
theorem IsConditionallyNegDefVariogram.sum {ι : Type*} {s : Finset ι} {γ : ι → X → X → ℝ}
    (hγ : ∀ i ∈ s, IsConditionallyNegDefVariogram (γ i)) :
    IsConditionallyNegDefVariogram (fun x y ↦ ∑ i ∈ s, γ i x y) := by
  rw [isConditionallyNegDefVariogram_iff_diag_and_tauCeti]
  refine ⟨fun x ↦ Finset.sum_eq_zero fun i hi ↦ (hγ i hi).diag x, ?_⟩
  exact TauCeti.IsConditionallyNegDef.sum fun i hi ↦
    (isConditionallyNegDefVariogram_iff_diag_and_tauCeti.mp (hγ i hi)).2

private lemma posSemidef_fin_double_sum_nonneg {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    {n : ℕ} (x : Fin n → X) (c : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * K (x i) (x j) := by
  have hsub : (Matrix.submatrix K x x).PosSemidef := hK.submatrix x
  have hq : 0 ≤ c ⬝ᵥ (Matrix.submatrix K x x *ᵥ c) := by
    simpa [star_trivial] using hsub.dotProduct_mulVec_nonneg c
  have heq : c ⬝ᵥ (Matrix.submatrix K x x *ᵥ c) =
      ∑ i : Fin n, ∑ j : Fin n, c i * c j * K (x i) (x j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change c i * (K (x i) (x j) * c j) = c i * c j * K (x i) (x j)
    ring
  linarith

/-- Any positive-semidefinite covariance kernel `C : X → X → ℝ` with constant variance
`C x x = c₀` induces a CND semivariogram `γ x y = c₀ - C x y`. -/
theorem isConditionallyNegDefVariogram_const_sub_of_posSemidef {C : X → X → ℝ}
    (hC : Matrix.PosSemidef C) {c₀ : ℝ} (hdiag : ∀ x, C x x = c₀) :
    IsConditionallyNegDefVariogram (fun x y ↦ c₀ - C x y) := by
  rw [isConditionallyNegDefVariogram_iff]
  refine ⟨fun x ↦ by simp [hdiag x], fun x y ↦ ?_, fun n x c hc ↦ ?_⟩
  · have hsymm : C y x = C x y := congrFun (congrFun hC.isHermitian x) y
    rw [hsymm]
  · have hquad : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * C (x i) (x j) :=
      posSemidef_fin_double_sum_nonneg hC x c
    have hconst : ∑ i : Fin n, ∑ j : Fin n, c i * c j * c₀ = 0 := by
      calc
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * c₀
            = c₀ * ((∑ i : Fin n, c i) * (∑ j : Fin n, c j)) := by
                simp only [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                ring
        _ = 0 := by simp [hc]
    have hsplit :
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * (c₀ - C (x i) (x j)) =
          (∑ i : Fin n, ∑ j : Fin n, c i * c j * c₀) -
            ∑ i : Fin n, ∑ j : Fin n, c i * c j * C (x i) (x j) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    linarith

/-- The centered Gram kernel associated to a semivariogram `γ` at basepoint `x₀`:
`K_{x₀}(x, y) = (γ(x, x₀) + γ(y, x₀) - γ(x, y)) / 2`. -/
noncomputable def centeredGramKernel (γ : X → X → ℝ) (x₀ : X) (x y : X) : ℝ :=
  (γ x x₀ + γ y x₀ - γ x y) / 2

/-- Unapplied definitional equation for `centeredGramKernel`. -/
theorem centeredGramKernel_def (γ : X → X → ℝ) (x₀ : X) :
    centeredGramKernel γ x₀ = fun x y ↦ (γ x x₀ + γ y x₀ - γ x y) / 2 := by
  rfl

/-- Pointwise evaluation of `centeredGramKernel`. -/
@[simp]
theorem centeredGramKernel_apply (γ : X → X → ℝ) (x₀ x y : X) :
    centeredGramKernel γ x₀ x y = (γ x x₀ + γ y x₀ - γ x y) / 2 := by
  rfl

/-- Symmetry of the centered Gram kernel for any symmetric kernel `γ`. -/
theorem centeredGramKernel_symm {γ : X → X → ℝ} (hsymm : ∀ x y, γ x y = γ y x)
    (x₀ x y : X) :
    centeredGramKernel γ x₀ x y = centeredGramKernel γ x₀ y x := by
  simp [centeredGramKernel_apply, hsymm x y]
  ring

/-- The centered Gram kernel vanishes when the first argument is the basepoint `x₀`. -/
theorem centeredGramKernel_base_left {γ : X → X → ℝ} (hdiag : ∀ x, γ x x = 0)
    (hsymm : ∀ x y, γ x y = γ y x) (x₀ y : X) :
    centeredGramKernel γ x₀ x₀ y = 0 := by
  simp [centeredGramKernel_apply, hdiag x₀, hsymm x₀ y]

/-- The centered Gram kernel vanishes when the second argument is the basepoint `x₀`. -/
theorem centeredGramKernel_base_right {γ : X → X → ℝ} (hdiag : ∀ x, γ x x = 0) (x₀ x : X) :
    centeredGramKernel γ x₀ x x₀ = 0 := by
  simp [centeredGramKernel_apply, hdiag x₀]

/-- Diagonal values of the centered Gram kernel equal `γ x x₀` when `γ x x = 0`. -/
theorem centeredGramKernel_diag {γ : X → X → ℝ} (hdiag : ∀ x, γ x x = 0) (x₀ x : X) :
    centeredGramKernel γ x₀ x x = γ x x₀ := by
  simp [centeredGramKernel_apply, hdiag x]

/-- Unscaled centered Gram kernel `γ(x, x₀) + γ(y, x₀) - γ(x, y)`. -/
def unscaledCenteredGramKernel (γ : X → X → ℝ) (x₀ : X) (x y : X) : ℝ :=
  γ x x₀ + γ y x₀ - γ x y

/-- Unapplied definitional equation for `unscaledCenteredGramKernel`. -/
theorem unscaledCenteredGramKernel_def (γ : X → X → ℝ) (x₀ : X) :
    unscaledCenteredGramKernel γ x₀ = fun x y ↦ γ x x₀ + γ y x₀ - γ x y := by
  rfl

/-- Pointwise evaluation of `unscaledCenteredGramKernel`. -/
@[simp]
theorem unscaledCenteredGramKernel_apply (γ : X → X → ℝ) (x₀ x y : X) :
    unscaledCenteredGramKernel γ x₀ x y = γ x x₀ + γ y x₀ - γ x y := by
  rfl

/-- The unscaled centered Gram kernel is twice `centeredGramKernel`. -/
theorem unscaledCenteredGramKernel_eq_two_mul (γ : X → X → ℝ) (x₀ : X) :
    unscaledCenteredGramKernel γ x₀ = (2 : ℝ) • centeredGramKernel γ x₀ := by
  ext x y
  simp [unscaledCenteredGramKernel_apply, centeredGramKernel_apply]
  ring

end Variogram

/-! ### Section 2: Schoenberg Equivalences & Finite Euclidean Realizability -/

section Schoenberg

variable {X : Type*}

private lemma two_mul_sum_centeredGramKernel_of_sum_eq_zero {ι : Type*} [Fintype ι]
    (γ : X → X → ℝ) (x₀ : X) (x : ι → X) {w : ι → ℝ} (hw : ∑ i, w i = 0) :
    2 * ∑ i, ∑ j, w i * w j * centeredGramKernel γ x₀ (x i) (x j) =
      -(∑ i, ∑ j, w i * w j * γ (x i) (x j)) := by
  have h1 : ∑ i, ∑ j, w i * w j * γ (x i) x₀ = 0 := by
    calc
      ∑ i, ∑ j, w i * w j * γ (x i) x₀
          = ∑ i, (w i * γ (x i) x₀) * ∑ j, w j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by simp [hw]
  have h2 : ∑ i, ∑ j, w i * w j * γ (x j) x₀ = 0 := by
    rw [Finset.sum_comm]
    calc
      ∑ j, ∑ i, w i * w j * γ (x j) x₀
          = ∑ j, (w j * γ (x j) x₀) * ∑ i, w i := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by simp [hw]
  have hterm : ∀ i j,
      2 * (w i * w j * centeredGramKernel γ x₀ (x i) (x j)) =
        w i * w j * γ (x i) x₀ + w i * w j * γ (x j) x₀ - w i * w j * γ (x i) (x j) := by
    intro i j
    simp only [centeredGramKernel_apply]
    ring
  simp only [Finset.mul_sum, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2]
  ring

private lemma posSemidef_centeredGramKernel_of_cnd {γ : X → X → ℝ}
    (hγ : IsConditionallyNegDefVariogram γ) (x₀ : X) :
    Matrix.PosSemidef (centeredGramKernel γ x₀) := by
  classical
  refine ⟨?_, fun v ↦ ?_⟩
  · ext x y
    exact centeredGramKernel_symm hγ.symm x₀ y x
  · let s : Finset X := insert x₀ v.support
    let S : ℝ := ∑ x ∈ s, v x
    let w : s → ℝ := fun a ↦ v a.1 - if a.1 = x₀ then S else 0
    have hx₀ : x₀ ∈ s := Finset.mem_insert_self x₀ v.support
    have hw_sum : ∑ a : s, w a = 0 := by
      have h1 : ∑ a : s, v a.1 = S := by simpa [S] using Finset.sum_attach s (fun x ↦ v x)
      have h2 : ∑ a : s, (if a.1 = x₀ then S else 0) = S := by
        rw [Finset.sum_eq_single (⟨x₀, hx₀⟩ : s)]
        · simp
        · intro a _ ha
          simp [show a.1 ≠ x₀ from fun h ↦ ha (Subtype.ext h)]
        · intro h
          exact absurd (Finset.mem_univ _) h
      calc
        ∑ a : s, w a = (∑ a : s, v a.1) - ∑ a : s, (if a.1 = x₀ then S else 0) :=
          Finset.sum_sub_distrib _ _
        _ = S - S := by rw [h1, h2]
        _ = 0 := sub_self S
    have hnonpos := hγ.sum_nonpos (fun a : s ↦ a.1) hw_sum
    have htwo := two_mul_sum_centeredGramKernel_of_sum_eq_zero γ x₀ (fun a : s ↦ a.1) hw_sum
    have hvw :
        ∑ a : s, ∑ b : s, w a * w b * centeredGramKernel γ x₀ a.1 b.1 =
          ∑ a : s, ∑ b : s, v a.1 * v b.1 * centeredGramKernel γ x₀ a.1 b.1 := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases ha : a.1 = x₀
      · rw [ha, centeredGramKernel_base_left hγ.diag hγ.symm]
        simp
      · by_cases hb : b.1 = x₀
        · rw [hb, centeredGramKernel_base_right hγ.diag]
          simp
        · simp [w, ha, hb]
    have hsum_eq :
        (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * centeredGramKernel γ x₀ i j * vj) =
          ∑ a : s, ∑ b : s, v a.1 * v b.1 * centeredGramKernel γ x₀ a.1 b.1 := by
      have hsub : v.support ⊆ s := Finset.subset_insert x₀ v.support
      calc
        (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * centeredGramKernel γ x₀ i j * vj)
            = ∑ i ∈ v.support, ∑ j ∈ v.support, v i * v j * centeredGramKernel γ x₀ i j := by
                simp only [Finsupp.sum, star_trivial]
                exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i ∈ s, ∑ j ∈ s, v i * v j * centeredGramKernel γ x₀ i j := by
              rw [Finset.sum_subset hsub]
              · refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_subset hsub]
                intro j _ hj
                simp [Finsupp.notMem_support_iff.mp hj]
              · intro i _ hi
                simp [Finsupp.notMem_support_iff.mp hi]
        _ = ∑ a : s, ∑ b : s, v a.1 * v b.1 * centeredGramKernel γ x₀ a.1 b.1 := by
              rw [← Finset.sum_attach s (fun i ↦ ∑ j ∈ s, v i * v j * centeredGramKernel γ x₀ i j)]
              exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_attach s _).symm
    rw [hsum_eq, ← hvw]
    linarith

private lemma cnd_of_posSemidef_centeredGramKernel {γ : X → X → ℝ}
    (hdiag : ∀ x, γ x x = 0) (hsymm : ∀ x y, γ x y = γ y x) {x₀ : X}
    (hpsd : Matrix.PosSemidef (centeredGramKernel γ x₀)) :
    IsConditionallyNegDefVariogram γ := by
  rw [isConditionallyNegDefVariogram_iff]
  refine ⟨hdiag, hsymm, fun n x c hc ↦ ?_⟩
  have hq := posSemidef_fin_double_sum_nonneg hpsd x c
  have htwo := two_mul_sum_centeredGramKernel_of_sum_eq_zero γ x₀ x hc
  linarith

/-- Single-basepoint Schoenberg-Gram equivalence: for any basepoint `x₀ : X`, `γ` is a CND
semivariogram if and only if it is symmetric, zero-diagonal, and its centered Gram kernel at
`x₀` is positive semidefinite. -/
theorem isConditionallyNegDefVariogram_iff_posSemidef_centeredGram_at {γ : X → X → ℝ} (x₀ : X) :
    IsConditionallyNegDefVariogram γ ↔
      (∀ x, γ x x = 0) ∧ (∀ x y, γ x y = γ y x) ∧
        Matrix.PosSemidef (centeredGramKernel γ x₀) :=
  ⟨fun hγ ↦ ⟨hγ.diag, hγ.symm, posSemidef_centeredGramKernel_of_cnd hγ x₀⟩,
    fun ⟨hdiag, hsymm, hpsd⟩ ↦ cnd_of_posSemidef_centeredGramKernel hdiag hsymm hpsd⟩

/-- Universal-basepoint Schoenberg-Gram equivalence: `γ` is a CND semivariogram if and only if
it is symmetric, zero-diagonal, and `centeredGramKernel γ x₀` is positive semidefinite for every
basepoint `x₀ : X`. -/
theorem isConditionallyNegDefVariogram_iff_posSemidef_centeredGram {γ : X → X → ℝ} :
    IsConditionallyNegDefVariogram γ ↔
      (∀ x, γ x x = 0) ∧ (∀ x y, γ x y = γ y x) ∧
        ∀ x₀ : X, Matrix.PosSemidef (centeredGramKernel γ x₀) := by
  constructor
  · intro hγ
    exact ⟨hγ.diag, hγ.symm, fun x₀ ↦ posSemidef_centeredGramKernel_of_cnd hγ x₀⟩
  · rintro ⟨hdiag, hsymm, hpsd⟩
    rw [isConditionallyNegDefVariogram_iff]
    refine ⟨hdiag, hsymm, fun n x c hc ↦ ?_⟩
    cases n with
    | zero => simp
    | succ m =>
      exact (cnd_of_posSemidef_centeredGramKernel hdiag hsymm (hpsd (x 0))).fin_sum_nonpos x hc

/-- Unscaled centered Gram characterization: `γ` is a CND semivariogram iff it is zero-diagonal,
symmetric, and `fun x y ↦ γ x x₀ + γ y x₀ - γ x y` is positive semidefinite for all `x₀`. -/
theorem isConditionallyNegDefVariogram_iff_posSemidef_unscaledCenteredGram {γ : X → X → ℝ} :
    IsConditionallyNegDefVariogram γ ↔
      (∀ x, γ x x = 0) ∧ (∀ x y, γ x y = γ y x) ∧
        ∀ x₀ : X, Matrix.PosSemidef (unscaledCenteredGramKernel γ x₀) := by
  rw [isConditionallyNegDefVariogram_iff_posSemidef_centeredGram]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x₀ ↦ ?_
  constructor
  · intro h
    rw [unscaledCenteredGramKernel_eq_two_mul]
    exact h.smul (by norm_num)
  · intro h
    have hhalf : centeredGramKernel γ x₀ = (1 / 2 : ℝ) • unscaledCenteredGramKernel γ x₀ := by
      ext x y
      simp [centeredGramKernel_apply, unscaledCenteredGramKernel_apply]
      ring
    rw [hhalf]
    exact h.smul (by norm_num)

/-- **Schoenberg's Theorem for semivariograms**: `γ : X → X → ℝ` is a conditionally
negative-definite semivariogram if and only if it is zero-diagonal, symmetric, and the
exponential-Gaussian kernel `fun x y ↦ Real.exp (-(t * γ x y))` is positive semidefinite for
every scale parameter `t > 0`. -/
theorem schoenberg_cnd_iff_expNegGaussian_pd {γ : X → X → ℝ} :
    IsConditionallyNegDefVariogram γ ↔
      (∀ x, γ x x = 0) ∧ (∀ x y, γ x y = γ y x) ∧
        ∀ t : ℝ, 0 < t → Matrix.PosSemidef (fun x y : X ↦ Real.exp (-(t * γ x y))) := by
  rw [isConditionallyNegDefVariogram_iff_diag_and_tauCeti]
  constructor
  · rintro ⟨hdiag, htau⟩
    exact ⟨hdiag, htau.symm,
      TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_pos.mp htau⟩
  · rintro ⟨hdiag, _, hexp⟩
    exact ⟨hdiag, TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_pos.mpr hexp⟩

/-- Nonnegative-scale variant of Schoenberg's theorem (`0 ≤ t`). -/
theorem schoenberg_cnd_iff_expNegGaussian_pd_nonneg {γ : X → X → ℝ} :
    IsConditionallyNegDefVariogram γ ↔
      (∀ x, γ x x = 0) ∧ (∀ x y, γ x y = γ y x) ∧
        ∀ t : ℝ, 0 ≤ t → Matrix.PosSemidef (fun x y : X ↦ Real.exp (-(t * γ x y))) := by
  rw [isConditionallyNegDefVariogram_iff_diag_and_tauCeti]
  constructor
  · rintro ⟨hdiag, htau⟩
    exact ⟨hdiag, htau.symm,
      TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg.mp htau⟩
  · rintro ⟨hdiag, _, hexp⟩
    exact ⟨hdiag, TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg.mpr hexp⟩

/-- Squared Euclidean distance along any map into a real inner product space is a CND
semivariogram. -/
theorem isConditionallyNegDefVariogram_norm_sub_sq {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (φ : X → V) :
    IsConditionallyNegDefVariogram (fun x y : X ↦ ‖φ x - φ y‖ ^ 2) := by
  rw [isConditionallyNegDefVariogram_iff_diag_and_tauCeti]
  exact ⟨fun x ↦ by simp, (TauCeti.isConditionallyNegDef_norm_sub_sq (V := V)).comp φ⟩

/-- Every finite sample of a CND semivariogram admits an exact isometric realization as squared
distances in `EuclideanSpace ℝ (Fin n)`. -/
theorem IsConditionallyNegDefVariogram.exists_euclidean_sq_dist_eq {γ : X → X → ℝ}
    (hγ : IsConditionallyNegDefVariogram γ) (n : ℕ) (x : Fin n → X) :
    ∃ φ : Fin n → EuclideanSpace ℝ (Fin n), ∀ i j, ‖φ i - φ j‖ ^ 2 = γ (x i) (x j) := by
  cases n with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | succ m =>
    let G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.submatrix (centeredGramKernel γ (x 0)) x x
    have hG : G.PosSemidef := (posSemidef_centeredGramKernel_of_cnd hγ (x 0)).submatrix x
    let hH : G.IsHermitian := hG.1
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := hH.eigenvectorUnitary
    let φ : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun i ↦ WithLp.toLp 2 (fun k ↦ Real.sqrt (hH.eigenvalues k) * U i k)
    have hgram : ∀ i j, ∑ k : Fin (m + 1), (φ i).ofLp k * (φ j).ofLp k = G i j := by
      intro i j
      have hspec := congrFun (congrFun hH.spectral_theorem i) j
      simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] at hspec
      calc
        ∑ k : Fin (m + 1), (φ i).ofLp k * (φ j).ofLp k
            = ∑ k : Fin (m + 1), (U i k * hH.eigenvalues k) * (star U) k j := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hstar : (star U) k j = U j k := rfl
                have hsq : Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k) =
                    hH.eigenvalues k := Real.mul_self_sqrt (hG.eigenvalues_nonneg k)
                simp only [φ]
                calc
                  (Real.sqrt (hH.eigenvalues k) * U i k) *
                      (Real.sqrt (hH.eigenvalues k) * U j k)
                      = U i k * (Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k)) *
                          U j k := by ring
                  _ = (U i k * hH.eigenvalues k) * (star U) k j := by rw [hsq, hstar]
        _ = (U * Matrix.diagonal hH.eigenvalues * star U) i j := by
              rw [Matrix.mul_apply]
              simp only [Matrix.mul_diagonal]
        _ = G i j := hspec.symm
    refine ⟨φ, fun i j ↦ ?_⟩
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [PiLp.sub_apply]
    have hnorm :
        ∑ k : Fin (m + 1), ‖(φ i).ofLp k - (φ j).ofLp k‖ ^ 2 =
          (∑ k : Fin (m + 1), (φ i).ofLp k * (φ i).ofLp k) +
            (∑ k : Fin (m + 1), (φ j).ofLp k * (φ j).ofLp k) -
            2 * ∑ k : Fin (m + 1), (φ i).ofLp k * (φ j).ofLp k := by
      have hterm : ∀ k : Fin (m + 1),
          ‖(φ i).ofLp k - (φ j).ofLp k‖ ^ 2 =
            (φ i).ofLp k * (φ i).ofLp k + (φ j).ofLp k * (φ j).ofLp k -
              2 * ((φ i).ofLp k * (φ j).ofLp k) := by
        intro k
        rw [Real.norm_eq_abs, sq_abs]
        ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hGij : ∀ a b, G a b = centeredGramKernel γ (x 0) (x a) (x b) := fun _ _ ↦ rfl
    rw [hnorm, hgram i i, hgram j j, hgram i j, hGij, hGij, hGij]
    simp only [centeredGramKernel_apply, hγ.diag]
    ring

/-- Full finite Euclidean Hilbert-space realizability characterization of CND semivariograms. -/
theorem isConditionallyNegDefVariogram_iff_forall_exists_euclidean_sq_dist_eq {γ : X → X → ℝ} :
    IsConditionallyNegDefVariogram γ ↔
      ∀ (n : ℕ) (x : Fin n → X),
        ∃ φ : Fin n → EuclideanSpace ℝ (Fin n), ∀ i j, ‖φ i - φ j‖ ^ 2 = γ (x i) (x j) := by
  constructor
  · exact fun hγ n x ↦ hγ.exists_euclidean_sq_dist_eq n x
  · intro h
    rw [isConditionallyNegDefVariogram_iff]
    refine ⟨fun a ↦ ?_, fun a b ↦ ?_, fun n x c hc ↦ ?_⟩
    · obtain ⟨φ, hφ⟩ := h 1 (fun _ ↦ a)
      have h0 := hφ 0 0
      simpa using h0.symm
    · obtain ⟨φ, hφ⟩ := h 2 ![a, b]
      have h01 := hφ 0 1
      have h10 := hφ 1 0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01 h10
      rw [← h01, ← h10, norm_sub_rev]
    · obtain ⟨φ, hφ⟩ := h n x
      have hbase := (isConditionallyNegDefVariogram_norm_sub_sq φ).fin_sum_nonpos id hc
      simpa [hφ] using hbase

end Schoenberg

/-! ### Section 3: Simple Kriging BLUP & Schur Complement Variance -/

/-- Joint `(n ⊕ Unit) × (n ⊕ Unit)` bordered covariance matrix of `(Y₁, …, Yₙ, Y₀)`. -/
def borderedCovarianceMatrix {n : Type*} (K : Matrix n n ℝ) (k₀ : n → ℝ) (k₀₀ : ℝ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.fromBlocks K (Matrix.of fun i (_ : Unit) ↦ k₀ i)
    (Matrix.of fun (_ : Unit) j ↦ k₀ j) (Matrix.of fun _ _ ↦ k₀₀)

/-- Unapplied definitional equation for `borderedCovarianceMatrix`. -/
theorem borderedCovarianceMatrix_def {n : Type*} (K : Matrix n n ℝ) (k₀ : n → ℝ) (k₀₀ : ℝ) :
    borderedCovarianceMatrix K k₀ k₀₀ =
      Matrix.fromBlocks K (Matrix.of fun i (_ : Unit) ↦ k₀ i)
        (Matrix.of fun (_ : Unit) j ↦ k₀ j) (Matrix.of fun _ _ ↦ k₀₀) := by
  rfl

section SimpleKrigingDefs

variable {n : Type*} [Fintype n]

private lemma sum_elim_dotProduct_elim {α β : Type*} [Fintype α] [Fintype β]
    (u₁ u₂ : α → ℝ) (v₁ v₂ : β → ℝ) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Prediction mean squared error (MSE) for linear weights `w : n → ℝ` given sample covariance
matrix `K`, target-sample covariance vector `k₀`, and target variance `k₀₀`:
`k₀₀ - 2 (w ⬝ᵥ k₀) + w ⬝ᵥ (K *ᵥ w)`. -/
def krigingMSE (K : Matrix n n ℝ) (k₀ : n → ℝ) (k₀₀ : ℝ) (w : n → ℝ) : ℝ :=
  k₀₀ - 2 * (w ⬝ᵥ k₀) + w ⬝ᵥ (K *ᵥ w)

/-- Unapplied definitional equation for `krigingMSE`. -/
theorem krigingMSE_def (K : Matrix n n ℝ) (k₀ : n → ℝ) (k₀₀ : ℝ) :
    krigingMSE K k₀ k₀₀ = fun w ↦ k₀₀ - 2 * (w ⬝ᵥ k₀) + w ⬝ᵥ (K *ᵥ w) := by
  rfl

/-- Pointwise evaluation of `krigingMSE`. -/
@[simp]
theorem krigingMSE_apply (K : Matrix n n ℝ) (k₀ : n → ℝ) (k₀₀ : ℝ) (w : n → ℝ) :
    krigingMSE K k₀ k₀₀ w = k₀₀ - 2 * (w ⬝ᵥ k₀) + w ⬝ᵥ (K *ᵥ w) := by
  rfl

/-- The Kriging MSE of any weight vector `w` equals the quadratic form of the bordered
`(n ⊕ Unit)` joint covariance matrix evaluated on `Sum.elim (-w) (fun _ ↦ 1)`. -/
theorem krigingMSE_eq_bordered_quadForm (K : Matrix n n ℝ) (k₀ : n → ℝ) (k₀₀ : ℝ) (w : n → ℝ) :
    krigingMSE K k₀ k₀₀ w =
      Sum.elim (-w) (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
        (borderedCovarianceMatrix K k₀ k₀₀ *ᵥ Sum.elim (-w) (fun _ : Unit ↦ (1 : ℝ))) := by
  rw [krigingMSE_apply, borderedCovarianceMatrix_def, Matrix.fromBlocks_mulVec,
    sum_elim_dotProduct_elim]
  have hcol : (Matrix.of fun i (_ : Unit) ↦ k₀ i) *ᵥ (fun _ : Unit ↦ (1 : ℝ)) = k₀ := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  have hrow : (Matrix.of fun (_ : Unit) j ↦ k₀ j) *ᵥ (-w) = fun _ : Unit ↦ -(w ⬝ᵥ k₀) := by
    ext u
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hbot : (Matrix.of fun _ _ : Unit ↦ k₀₀) *ᵥ (fun _ : Unit ↦ (1 : ℝ)) =
      fun _ : Unit ↦ k₀₀ := by
    ext u
    simp [Matrix.mulVec, dotProduct]
  have hcomp_l : Sum.elim (-w) (fun _ : Unit ↦ (1 : ℝ)) ∘ Sum.inl = -w := rfl
  have hcomp_r : Sum.elim (-w) (fun _ : Unit ↦ (1 : ℝ)) ∘ Sum.inr = fun _ ↦ 1 := rfl
  rw [hcomp_l, hcomp_r, hcol, hrow, hbot]
  have hunit : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ ((fun _ : Unit ↦ -(w ⬝ᵥ k₀)) + fun _ ↦ k₀₀) =
      -(w ⬝ᵥ k₀) + k₀₀ := by
    simp [dotProduct]
  rw [hunit]
  simp only [Matrix.mulVec_neg, dotProduct_add, neg_dotProduct, dotProduct_neg, neg_neg]
  ring

private lemma dotProduct_mulVec_symm {K : Matrix n n ℝ} (hK : K.PosDef) (u v : n → ℝ) :
    u ⬝ᵥ (K *ᵥ v) = v ⬝ᵥ (K *ᵥ u) := by
  have hsymm : Kᵀ = K := hK.isHermitian
  calc
    u ⬝ᵥ (K *ᵥ v) = (u ᵥ* K) ⬝ᵥ v := Matrix.dotProduct_mulVec u K v
    _ = (Kᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = (K *ᵥ u) ⬝ᵥ v := by rw [hsymm]
    _ = v ⬝ᵥ (K *ᵥ u) := dotProduct_comm _ _

end SimpleKrigingDefs

section SimpleKriging

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Simple Kriging optimal weights `w_SK = K⁻¹ *ᵥ k₀`. -/
noncomputable def simpleKrigingWeights (K : Matrix n n ℝ) (k₀ : n → ℝ) : n → ℝ :=
  K⁻¹ *ᵥ k₀

/-- Unapplied definitional equation for `simpleKrigingWeights`. -/
theorem simpleKrigingWeights_def (K : Matrix n n ℝ) (k₀ : n → ℝ) :
    simpleKrigingWeights K k₀ = K⁻¹ *ᵥ k₀ := by
  rfl

/-- Simple Kriging linear predictor `w_SK ⬝ᵥ y` for observation vector `y : n → ℝ`. -/
noncomputable def simpleKrigingPredictor (K : Matrix n n ℝ) (k₀ y : n → ℝ) : ℝ :=
  simpleKrigingWeights K k₀ ⬝ᵥ y

/-- Unapplied definitional equation for `simpleKrigingPredictor`. -/
theorem simpleKrigingPredictor_def (K : Matrix n n ℝ) (k₀ y : n → ℝ) :
    simpleKrigingPredictor K k₀ y = simpleKrigingWeights K k₀ ⬝ᵥ y := by
  rfl

/-- Simple Kriging Schur-complement prediction variance `k₀₀ - k₀ ⬝ᵥ (K⁻¹ *ᵥ k₀)`. -/
noncomputable def simpleKrigingSchurVar (K : Matrix n n ℝ) (k₀ : n → ℝ) (k₀₀ : ℝ) : ℝ :=
  k₀₀ - k₀ ⬝ᵥ (K⁻¹ *ᵥ k₀)

/-- Unapplied definitional equation for `simpleKrigingSchurVar`. -/
theorem simpleKrigingSchurVar_def (K : Matrix n n ℝ) (k₀ : n → ℝ) (k₀₀ : ℝ) :
    simpleKrigingSchurVar K k₀ k₀₀ = k₀₀ - k₀ ⬝ᵥ (K⁻¹ *ᵥ k₀) := by
  rfl

private lemma mul_inv_eq_one_of_posDef {K : Matrix n n ℝ} (hK : K.PosDef) :
    K * K⁻¹ = 1 :=
  Matrix.mul_nonsing_inv K (Matrix.isUnit_iff_isUnit_det K |>.mp hK.isUnit)

private lemma inv_mul_eq_one_of_posDef {K : Matrix n n ℝ} (hK : K.PosDef) :
    K⁻¹ * K = 1 :=
  Matrix.nonsing_inv_mul K (Matrix.isUnit_iff_isUnit_det K |>.mp hK.isUnit)

/-- Normal equations for Simple Kriging: `K *ᵥ w_SK = k₀`. -/
theorem simpleKriging_mulVec_weights {K : Matrix n n ℝ} (hK : K.PosDef) (k₀ : n → ℝ) :
    K *ᵥ simpleKrigingWeights K k₀ = k₀ := by
  rw [simpleKrigingWeights_def, Matrix.mulVec_mulVec, mul_inv_eq_one_of_posDef hK,
    Matrix.one_mulVec]

/-- Exact quadratic completion of the Kriging MSE around the Simple Kriging weights. -/
theorem krigingMSE_eq_simpleKrigingSchurVar_add {K : Matrix n n ℝ} (hK : K.PosDef)
    (k₀ : n → ℝ) (k₀₀ : ℝ) (w : n → ℝ) :
    krigingMSE K k₀ k₀₀ w =
      simpleKrigingSchurVar K k₀ k₀₀ +
        (w - simpleKrigingWeights K k₀) ⬝ᵥ (K *ᵥ (w - simpleKrigingWeights K k₀)) := by
  set wstar := simpleKrigingWeights K k₀ with hwstar
  have hKw : K *ᵥ wstar = k₀ := simpleKriging_mulVec_weights hK k₀
  have hquad :
      (w - wstar) ⬝ᵥ (K *ᵥ (w - wstar)) =
        w ⬝ᵥ (K *ᵥ w) - 2 * (w ⬝ᵥ k₀) + k₀ ⬝ᵥ wstar := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hKw,
      dotProduct_mulVec_symm hK wstar w, hKw, dotProduct_comm wstar k₀]
    ring
  rw [krigingMSE_apply, simpleKrigingSchurVar_def, hquad, hwstar, simpleKrigingWeights_def]
  ring

/-- The MSE evaluated at the Simple Kriging weights equals the Schur-complement variance. -/
theorem krigingMSE_simpleKrigingWeights {K : Matrix n n ℝ} (hK : K.PosDef)
    (k₀ : n → ℝ) (k₀₀ : ℝ) :
    krigingMSE K k₀ k₀₀ (simpleKrigingWeights K k₀) = simpleKrigingSchurVar K k₀ k₀₀ := by
  rw [krigingMSE_eq_simpleKrigingSchurVar_add hK]
  simp

private lemma dotProduct_piSingle_one_left (i : n) (v : n → ℝ) :
    Pi.single i (1 : ℝ) ⬝ᵥ v = v i := by
  simp [dotProduct, Pi.single_apply]

private lemma dotProduct_piSingle_one_right (i : n) (v : n → ℝ) :
    v ⬝ᵥ Pi.single i (1 : ℝ) = v i := by
  rw [dotProduct_comm, dotProduct_piSingle_one_left]

/-- Simple Kriging is an exact interpolator at every sampled location. -/
theorem simpleKriging_interpolates {K : Matrix n n ℝ} (hK : K.PosDef) (i : n) (y : n → ℝ) :
    simpleKrigingWeights K (K.col i) = Pi.single i 1 ∧
      simpleKrigingPredictor K (K.col i) y = y i ∧
      simpleKrigingSchurVar K (K.col i) (K i i) = 0 := by
  have hcol : K *ᵥ Pi.single i (1 : ℝ) = K.col i := by
    ext j
    simp [Matrix.mulVec, Matrix.col_apply]
  have hw : simpleKrigingWeights K (K.col i) = Pi.single i 1 := by
    rw [simpleKrigingWeights_def, ← hcol, Matrix.mulVec_mulVec, inv_mul_eq_one_of_posDef hK,
      Matrix.one_mulVec]
  refine ⟨hw, ?_, ?_⟩
  · rw [simpleKrigingPredictor_def, hw, dotProduct_piSingle_one_left]
  · rw [simpleKrigingSchurVar_def, ← simpleKrigingWeights_def, hw, dotProduct_piSingle_one_right]
    simp [Matrix.col_apply]

/-- **Simple Kriging BLUP and Schur-Complement Theorem**: for any positive-definite covariance
matrix `K`, the Simple Kriging weights `K⁻¹ *ᵥ k₀` uniquely minimize the prediction MSE with
minimum value equal to the Schur-complement variance `k₀₀ - k₀ ⬝ᵥ (K⁻¹ *ᵥ k₀)`, solve the
normal equations `K *ᵥ w_SK = k₀`, and interpolate observations exactly at sampled locations. -/
theorem simpleKriging_uniqueBLUP_schurVariance {K : Matrix n n ℝ} (hK : K.PosDef)
    (k₀ : n → ℝ) (k₀₀ : ℝ) :
    (∀ w : n → ℝ, simpleKrigingSchurVar K k₀ k₀₀ ≤ krigingMSE K k₀ k₀₀ w) ∧
      (∀ w : n → ℝ,
        krigingMSE K k₀ k₀₀ w = simpleKrigingSchurVar K k₀ k₀₀ ↔
          w = simpleKrigingWeights K k₀) ∧
      K *ᵥ simpleKrigingWeights K k₀ = k₀ ∧
      (∀ (i : n) (y : n → ℝ), k₀ = K.col i →
        simpleKrigingWeights K k₀ = Pi.single i 1 ∧
          simpleKrigingPredictor K k₀ y = y i ∧
          simpleKrigingSchurVar K k₀ (K i i) = 0) := by
  refine ⟨fun w ↦ ?_, fun w ↦ ?_, simpleKriging_mulVec_weights hK k₀, fun i y hk₀ ↦ ?_⟩
  · rw [krigingMSE_eq_simpleKrigingSchurVar_add hK]
    have hnonneg :
        0 ≤ (w - simpleKrigingWeights K k₀) ⬝ᵥ (K *ᵥ (w - simpleKrigingWeights K k₀)) := by
      simpa using hK.posSemidef.dotProduct_mulVec_nonneg (w - simpleKrigingWeights K k₀)
    linarith
  · rw [krigingMSE_eq_simpleKrigingSchurVar_add hK]
    constructor
    · intro heq
      by_contra hne
      have hsub_ne : w - simpleKrigingWeights K k₀ ≠ 0 := sub_ne_zero.mpr hne
      have hpos :
          0 < (w - simpleKrigingWeights K k₀) ⬝ᵥ (K *ᵥ (w - simpleKrigingWeights K k₀)) := by
        simpa using hK.dotProduct_mulVec_pos hsub_ne
      linarith
    · intro heq
      subst heq
      simp
  · subst hk₀
    exact simpleKriging_interpolates hK i y

/-- If the joint `(n ⊕ Unit)` covariance matrix is positive semidefinite and `K` is positive
definite, then the Simple Kriging Schur-complement variance is nonnegative. -/
theorem simpleKrigingSchurVar_nonneg_of_posSemidef_bordered {K : Matrix n n ℝ} (hK : K.PosDef)
    {k₀ : n → ℝ} {k₀₀ : ℝ} (hB : (borderedCovarianceMatrix K k₀ k₀₀).PosSemidef) :
    0 ≤ simpleKrigingSchurVar K k₀ k₀₀ := by
  rw [← krigingMSE_simpleKrigingWeights hK, krigingMSE_eq_bordered_quadForm]
  simpa using hB.dotProduct_mulVec_nonneg (Sum.elim (-simpleKrigingWeights K k₀) (fun _ ↦ 1))

/-- Equivalence between positive semidefiniteness of the bordered `(n ⊕ Unit)` covariance matrix
and nonnegativity of the Simple Kriging Schur-complement variance when `K.PosDef`. -/
theorem posSemidef_borderedCovarianceMatrix_iff_simpleKrigingSchurVar_nonneg
    {K : Matrix n n ℝ} (hK : K.PosDef) (k₀ : n → ℝ) (k₀₀ : ℝ) :
    (borderedCovarianceMatrix K k₀ k₀₀).PosSemidef ↔ 0 ≤ simpleKrigingSchurVar K k₀ k₀₀ := by
  constructor
  · exact simpleKrigingSchurVar_nonneg_of_posSemidef_bordered hK
  · intro hvar
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [borderedCovarianceMatrix_def, Matrix.isHermitian_fromBlocks_iff]
      refine ⟨hK.isHermitian, ?_, ?_, ?_⟩
      · ext u i
        simp [Matrix.conjTranspose_apply]
      · ext i u
        simp [Matrix.conjTranspose_apply]
      · ext u v
        simp [Matrix.conjTranspose_apply]
    · let u : n → ℝ := fun i ↦ x (Sum.inl i)
      let t : ℝ := x (Sum.inr ())
      have hvec : x = Sum.elim u (fun _ ↦ t) := by
        ext a
        cases a with
        | inl i => rfl
        | inr p => cases p; rfl
      rw [star_trivial, hvec, borderedCovarianceMatrix_def, Matrix.fromBlocks_mulVec,
        sum_elim_dotProduct_elim]
      have hcol : (Matrix.of fun i (_ : Unit) ↦ k₀ i) *ᵥ (fun _ : Unit ↦ t) = t • k₀ := by
        ext i
        simp [Matrix.mulVec, dotProduct, mul_comm]
      have hrow : (Matrix.of fun (_ : Unit) j ↦ k₀ j) *ᵥ u = fun _ : Unit ↦ u ⬝ᵥ k₀ := by
        ext _
        simp [Matrix.mulVec, dotProduct, mul_comm]
      have hbot : (Matrix.of fun _ _ : Unit ↦ k₀₀) *ᵥ (fun _ : Unit ↦ t) =
          fun _ : Unit ↦ k₀₀ * t := by
        ext p
        simp [Matrix.mulVec, dotProduct]
      have hcomp_l : Sum.elim u (fun _ : Unit ↦ t) ∘ Sum.inl = u := rfl
      have hcomp_r : Sum.elim u (fun _ : Unit ↦ t) ∘ Sum.inr = fun _ ↦ t := rfl
      rw [hcomp_l, hcomp_r, hcol, hrow, hbot]
      have hunit : (fun _ : Unit ↦ t) ⬝ᵥ ((fun _ : Unit ↦ u ⬝ᵥ k₀) + fun _ ↦ k₀₀ * t) =
          t * (u ⬝ᵥ k₀) + t ^ 2 * k₀₀ := by
        simp [dotProduct]
        ring
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hunit]
      have hcomp :
          u ⬝ᵥ (K *ᵥ u) + t * (u ⬝ᵥ k₀) + (t * (u ⬝ᵥ k₀) + t ^ 2 * k₀₀) =
            (u + t • simpleKrigingWeights K k₀) ⬝ᵥ
              (K *ᵥ (u + t • simpleKrigingWeights K k₀)) +
              t ^ 2 * simpleKrigingSchurVar K k₀ k₀₀ := by
        set wstar := simpleKrigingWeights K k₀ with hwstar
        have hKw : K *ᵥ wstar = k₀ := simpleKriging_mulVec_weights hK k₀
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
          hKw, dotProduct_mulVec_symm hK wstar u, hKw, dotProduct_comm wstar k₀,
          simpleKrigingSchurVar_def, ← simpleKrigingWeights_def, ← hwstar]
        simp only [smul_eq_mul]
        ring
      rw [hcomp]
      have hq1 : 0 ≤ (u + t • simpleKrigingWeights K k₀) ⬝ᵥ
          (K *ᵥ (u + t • simpleKrigingWeights K k₀)) := by
        simpa using hK.posSemidef.dotProduct_mulVec_nonneg (u + t • simpleKrigingWeights K k₀)
      have hq2 : 0 ≤ t ^ 2 * simpleKrigingSchurVar K k₀ k₀₀ := by positivity
      linarith

end SimpleKriging

/-! ### Section 4: Ordinary Kriging BLUP under Unknown Constant Mean -/

section OrdinaryKriging

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Ordinary Kriging Lagrange multiplier
`λ = (1 ⬝ᵥ (K⁻¹ *ᵥ k₀) - 1) / (1 ⬝ᵥ (K⁻¹ *ᵥ 1))` for the constraint `∑ i, w i = 1`
in the KKT system `K *ᵥ w + λ • 1 = k₀`. -/
noncomputable def ordinaryKrigingLagrange (K : Matrix n n ℝ) (k₀ : n → ℝ) : ℝ :=
  ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ k₀) - 1) /
    ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ fun _ ↦ 1))

/-- Unapplied definitional equation for `ordinaryKrigingLagrange`. -/
theorem ordinaryKrigingLagrange_def (K : Matrix n n ℝ) (k₀ : n → ℝ) :
    ordinaryKrigingLagrange K k₀ =
      ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ k₀) - 1) /
        ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ fun _ ↦ 1)) := by
  rfl

/-- Ordinary Kriging optimal unbiased weights
`w_OK = K⁻¹ *ᵥ k₀ - λ • (K⁻¹ *ᵥ 1)`. -/
noncomputable def ordinaryKrigingWeights (K : Matrix n n ℝ) (k₀ : n → ℝ) : n → ℝ :=
  K⁻¹ *ᵥ k₀ - ordinaryKrigingLagrange K k₀ • (K⁻¹ *ᵥ fun _ ↦ 1)

/-- Unapplied definitional equation for `ordinaryKrigingWeights`. -/
theorem ordinaryKrigingWeights_def (K : Matrix n n ℝ) (k₀ : n → ℝ) :
    ordinaryKrigingWeights K k₀ =
      K⁻¹ *ᵥ k₀ - ordinaryKrigingLagrange K k₀ • (K⁻¹ *ᵥ fun _ ↦ 1) := by
  rfl

/-- Ordinary Kriging linear predictor `w_OK ⬝ᵥ y`. -/
noncomputable def ordinaryKrigingPredictor (K : Matrix n n ℝ) (k₀ y : n → ℝ) : ℝ :=
  ordinaryKrigingWeights K k₀ ⬝ᵥ y

/-- Unapplied definitional equation for `ordinaryKrigingPredictor`. -/
theorem ordinaryKrigingPredictor_def (K : Matrix n n ℝ) (k₀ y : n → ℝ) :
    ordinaryKrigingPredictor K k₀ y = ordinaryKrigingWeights K k₀ ⬝ᵥ y := by
  rfl

/-- Nonnegative variance penalty incurred by estimating an unknown constant mean in Ordinary
Kriging relative to Simple Kriging:
`(1 - 1 ⬝ᵥ (K⁻¹ *ᵥ k₀)) ^ 2 / (1 ⬝ᵥ (K⁻¹ *ᵥ 1))`. -/
noncomputable def ordinaryKrigingPenalty (K : Matrix n n ℝ) (k₀ : n → ℝ) : ℝ :=
  (1 - (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ k₀)) ^ 2 /
    ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ fun _ ↦ 1))

/-- Unapplied definitional equation for `ordinaryKrigingPenalty`. -/
theorem ordinaryKrigingPenalty_def (K : Matrix n n ℝ) (k₀ : n → ℝ) :
    ordinaryKrigingPenalty K k₀ =
      (1 - (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ k₀)) ^ 2 /
        ((fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ fun _ ↦ 1)) := by
  rfl

/-- Ordinary Kriging minimum unbiased prediction variance, equal to the Simple Kriging
Schur-complement variance plus the Lagrange penalty. -/
noncomputable def ordinaryKrigingVariance (K : Matrix n n ℝ) (k₀ : n → ℝ) (k₀₀ : ℝ) : ℝ :=
  simpleKrigingSchurVar K k₀ k₀₀ + ordinaryKrigingPenalty K k₀

/-- Unapplied definitional equation for `ordinaryKrigingVariance`. -/
theorem ordinaryKrigingVariance_def (K : Matrix n n ℝ) (k₀ : n → ℝ) (k₀₀ : ℝ) :
    ordinaryKrigingVariance K k₀ k₀₀ =
      simpleKrigingSchurVar K k₀ k₀₀ + ordinaryKrigingPenalty K k₀ := by
  rfl

/-- For a positive-definite covariance matrix `K` on a nonempty sample set `n`, the precision
quadratic form `1 ⬝ᵥ (K⁻¹ *ᵥ 1)` is strictly positive. -/
theorem ones_dotProduct_inv_mulVec_ones_pos [Nonempty n] {K : Matrix n n ℝ} (hK : K.PosDef) :
    0 < (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ fun _ ↦ 1) := by
  have hne : (fun _ : n ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty n›
    intro h
    have hi : (1 : ℝ) = 0 := congrFun h i
    norm_num at hi
  simpa using hK.inv.dotProduct_mulVec_pos hne

/-- The Ordinary Kriging Lagrange variance penalty is nonnegative. -/
theorem ordinaryKrigingPenalty_nonneg [Nonempty n] {K : Matrix n n ℝ} (hK : K.PosDef)
    (k₀ : n → ℝ) :
    0 ≤ ordinaryKrigingPenalty K k₀ := by
  rw [ordinaryKrigingPenalty_def]
  have hpos := ones_dotProduct_inv_mulVec_ones_pos hK
  exact div_nonneg (sq_nonneg _) hpos.le

/-- The Ordinary Kriging Lagrange variance penalty vanishes if and only if the Simple Kriging
weights already sum to `1`. -/
theorem ordinaryKrigingPenalty_eq_zero_iff [Nonempty n] {K : Matrix n n ℝ} (hK : K.PosDef)
    (k₀ : n → ℝ) :
    ordinaryKrigingPenalty K k₀ = 0 ↔ (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ k₀) = 1 := by
  rw [ordinaryKrigingPenalty_def]
  have hpos : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ fun _ ↦ 1) ≠ 0 :=
    (ones_dotProduct_inv_mulVec_ones_pos hK).ne'
  rw [div_eq_zero_iff, or_iff_left hpos, sq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- First KKT equation for Ordinary Kriging: `K *ᵥ w_OK + λ • 1 = k₀`. -/
theorem ordinaryKriging_kkt_mulVec {K : Matrix n n ℝ} (hK : K.PosDef) (k₀ : n → ℝ) :
    K *ᵥ ordinaryKrigingWeights K k₀ + ordinaryKrigingLagrange K k₀ • (fun _ : n ↦ (1 : ℝ)) =
      k₀ := by
  rw [ordinaryKrigingWeights_def, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_inv_eq_one_of_posDef hK,
    Matrix.one_mulVec, Matrix.one_mulVec, sub_add_cancel]

/-- Second KKT equation (unbiasedness constraint) for Ordinary Kriging: `∑ i, w_OK i = 1`. -/
theorem ordinaryKriging_sum_weights [Nonempty n] {K : Matrix n n ℝ} (hK : K.PosDef)
    (k₀ : n → ℝ) :
    ∑ i, ordinaryKrigingWeights K k₀ i = 1 := by
  have hpos : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ fun _ ↦ 1) ≠ 0 :=
    (ones_dotProduct_inv_mulVec_ones_pos hK).ne'
  have hdot : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ ordinaryKrigingWeights K k₀ = 1 := by
    rw [ordinaryKrigingWeights_def, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      ordinaryKrigingLagrange_def, div_mul_cancel₀ _ hpos]
    ring
  simpa [dotProduct] using hdot

/-- Uniqueness of the bordered Ordinary Kriging KKT solution `(w, λ)`. -/
theorem ordinaryKriging_kkt_unique [Nonempty n] {K : Matrix n n ℝ} (hK : K.PosDef) (k₀ : n → ℝ)
    {w : n → ℝ} {lam : ℝ} (hkkt : K *ᵥ w + lam • (fun _ : n ↦ (1 : ℝ)) = k₀)
    (hsum : ∑ i, w i = 1) :
    w = ordinaryKrigingWeights K k₀ ∧ lam = ordinaryKrigingLagrange K k₀ := by
  have hw_expr : w = K⁻¹ *ᵥ k₀ - lam • (K⁻¹ *ᵥ fun _ ↦ 1) := by
    have h1 : K *ᵥ w = k₀ - lam • (fun _ : n ↦ (1 : ℝ)) := eq_sub_of_add_eq hkkt
    have h2 : K⁻¹ *ᵥ (K *ᵥ w) = K⁻¹ *ᵥ (k₀ - lam • (fun _ : n ↦ (1 : ℝ))) :=
      congrArg (K⁻¹ *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec, inv_mul_eq_one_of_posDef hK, Matrix.one_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_smul] at h2
    exact h2
  have hdot : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ w = 1 := by
    simpa [dotProduct] using hsum
  have hpos : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ fun _ ↦ 1) ≠ 0 :=
    (ones_dotProduct_inv_mulVec_ones_pos hK).ne'
  have hlam : lam = ordinaryKrigingLagrange K k₀ := by
    rw [hw_expr, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdot
    rw [ordinaryKrigingLagrange_def]
    field_simp [hpos]
    linarith
  refine ⟨?_, hlam⟩
  rw [hw_expr, hlam, ordinaryKrigingWeights_def]

/-- The Kriging MSE at the Ordinary Kriging weights equals `ordinaryKrigingVariance`. -/
theorem krigingMSE_ordinaryKrigingWeights [Nonempty n] {K : Matrix n n ℝ} (hK : K.PosDef)
    (k₀ : n → ℝ) (k₀₀ : ℝ) :
    krigingMSE K k₀ k₀₀ (ordinaryKrigingWeights K k₀) =
      ordinaryKrigingVariance K k₀ k₀₀ := by
  rw [krigingMSE_eq_simpleKrigingSchurVar_add hK, ordinaryKrigingVariance_def]
  have hdiff : ordinaryKrigingWeights K k₀ - simpleKrigingWeights K k₀ =
      -(ordinaryKrigingLagrange K k₀) • (K⁻¹ *ᵥ fun _ ↦ 1) := by
    rw [ordinaryKrigingWeights_def, simpleKrigingWeights_def]
    ext i
    simp
  rw [hdiff, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, Matrix.mulVec_mulVec,
    mul_inv_eq_one_of_posDef hK, Matrix.one_mulVec, dotProduct_comm (K⁻¹ *ᵥ fun _ ↦ 1)]
  have hpos : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ fun _ ↦ 1) ≠ 0 :=
    (ones_dotProduct_inv_mulVec_ones_pos hK).ne'
  simp only [smul_eq_mul, ordinaryKrigingLagrange_def, ordinaryKrigingPenalty_def]
  field_simp [hpos]
  ring

/-- Classical KKT formula for the Ordinary Kriging variance: `k₀₀ - w_OK ⬝ᵥ k₀ - λ`. -/
theorem ordinaryKrigingVariance_eq_kkt_form [Nonempty n] {K : Matrix n n ℝ} (hK : K.PosDef)
    (k₀ : n → ℝ) (k₀₀ : ℝ) :
    ordinaryKrigingVariance K k₀ k₀₀ =
      k₀₀ - ordinaryKrigingWeights K k₀ ⬝ᵥ k₀ - ordinaryKrigingLagrange K k₀ := by
  rw [← krigingMSE_ordinaryKrigingWeights hK, krigingMSE_apply]
  have hkkt := ordinaryKriging_kkt_mulVec hK k₀
  have hKw : K *ᵥ ordinaryKrigingWeights K k₀ =
      k₀ - ordinaryKrigingLagrange K k₀ • (fun _ : n ↦ (1 : ℝ)) :=
    eq_sub_of_add_eq hkkt
  have hsum : ordinaryKrigingWeights K k₀ ⬝ᵥ (fun _ : n ↦ (1 : ℝ)) = 1 := by
    simpa [dotProduct] using ordinaryKriging_sum_weights hK k₀
  rw [hKw, dotProduct_sub, dotProduct_smul, smul_eq_mul, hsum]
  ring

/-- Exact quadratic MSE decomposition for every unbiased linear predictor (`∑ i, w i = 1`)
around the Ordinary Kriging weights. -/
theorem krigingMSE_eq_ordinaryKrigingVariance_add [Nonempty n] {K : Matrix n n ℝ} (hK : K.PosDef)
    (k₀ : n → ℝ) (k₀₀ : ℝ) {w : n → ℝ} (hw : ∑ i, w i = 1) :
    krigingMSE K k₀ k₀₀ w =
      ordinaryKrigingVariance K k₀ k₀₀ +
        (w - ordinaryKrigingWeights K k₀) ⬝ᵥ (K *ᵥ (w - ordinaryKrigingWeights K k₀)) := by
  set wOK := ordinaryKrigingWeights K k₀
  set u := w - wOK
  have hw_eq : w = wOK + u := by
    ext i
    simp [u]
  have hu_sum : u ⬝ᵥ (fun _ : n ↦ (1 : ℝ)) = 0 := by
    have hOK : ∑ i, wOK i = 1 := ordinaryKriging_sum_weights hK k₀
    have hsum : ∑ i, u i = 0 := by
      simp [u, Finset.sum_sub_distrib, hw, hOK]
    simpa [dotProduct] using hsum
  have hkkt : K *ᵥ wOK - k₀ = -(ordinaryKrigingLagrange K k₀) • (fun _ : n ↦ (1 : ℝ)) := by
    have h1 := ordinaryKriging_kkt_mulVec hK k₀
    ext i
    have hi := congrFun h1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    linarith
  have horth : u ⬝ᵥ (K *ᵥ wOK) - u ⬝ᵥ k₀ = 0 := by
    rw [← dotProduct_sub, hkkt, dotProduct_smul, smul_eq_mul, hu_sum, mul_zero]
  rw [← krigingMSE_ordinaryKrigingWeights hK, krigingMSE_apply, krigingMSE_apply, hw_eq,
    add_dotProduct, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_mulVec_symm hK wOK u]
  linarith

/-- Ordinary Kriging interpolates sampled observations exactly with zero Lagrange multiplier,
zero variance penalty, and zero prediction variance. -/
theorem ordinaryKriging_interpolates [Nonempty n] {K : Matrix n n ℝ} (hK : K.PosDef)
    (i : n) (y : n → ℝ) :
    ordinaryKrigingLagrange K (K.col i) = 0 ∧
      ordinaryKrigingPenalty K (K.col i) = 0 ∧
      ordinaryKrigingWeights K (K.col i) = Pi.single i 1 ∧
      ordinaryKrigingPredictor K (K.col i) y = y i ∧
      ordinaryKrigingVariance K (K.col i) (K i i) = 0 := by
  have hSK := simpleKriging_interpolates hK i y
  have hinv_col : K⁻¹ *ᵥ K.col i = Pi.single i 1 := by
    simpa [simpleKrigingWeights_def] using hSK.1
  have hsum_one : (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ K.col i) = 1 := by
    rw [hinv_col, dotProduct_piSingle_one_right]
  have hlam : ordinaryKrigingLagrange K (K.col i) = 0 := by
    rw [ordinaryKrigingLagrange_def, hsum_one]
    simp
  have hpen : ordinaryKrigingPenalty K (K.col i) = 0 :=
    (ordinaryKrigingPenalty_eq_zero_iff hK (K.col i)).mpr hsum_one
  have hw : ordinaryKrigingWeights K (K.col i) = Pi.single i 1 := by
    rw [ordinaryKrigingWeights_def, hinv_col, hlam, zero_smul, sub_zero]
  refine ⟨hlam, hpen, hw, ?_, ?_⟩
  · rw [ordinaryKrigingPredictor_def, hw, dotProduct_piSingle_one_left]
  · rw [ordinaryKrigingVariance_def, hSK.2.2, hpen, add_zero]

/-- **Ordinary Kriging BLUP Theorem**: for `[Nonempty n]` and `K.PosDef`, the Ordinary Kriging
weights `ordinaryKrigingWeights K k₀` and Lagrange multiplier `ordinaryKrigingLagrange K k₀`
uniquely solve the bordered KKT system (`K *ᵥ w + λ • 1 = k₀`, `∑ i, w i = 1`), uniquely
minimize prediction MSE among all unbiased linear predictors (`∑ i, w i = 1`) with minimum
variance `simpleKrigingSchurVar K k₀ k₀₀ + ordinaryKrigingPenalty K k₀`, incur a nonnegative
Lagrange penalty vanishing iff `1 ⬝ᵥ (K⁻¹ *ᵥ k₀) = 1`, and interpolate sampled values
exactly. -/
theorem ordinaryKriging_lagrangeUnbiased_blup [Nonempty n] {K : Matrix n n ℝ} (hK : K.PosDef)
    (k₀ : n → ℝ) (k₀₀ : ℝ) :
    (K *ᵥ ordinaryKrigingWeights K k₀ +
        ordinaryKrigingLagrange K k₀ • (fun _ : n ↦ (1 : ℝ)) = k₀ ∧
      ∑ i, ordinaryKrigingWeights K k₀ i = 1) ∧
      (∀ w : n → ℝ, ∑ i, w i = 1 →
        ordinaryKrigingVariance K k₀ k₀₀ ≤ krigingMSE K k₀ k₀₀ w) ∧
      (∀ w : n → ℝ, ∑ i, w i = 1 →
        (krigingMSE K k₀ k₀₀ w = ordinaryKrigingVariance K k₀ k₀₀ ↔
          w = ordinaryKrigingWeights K k₀)) ∧
      (0 ≤ ordinaryKrigingPenalty K k₀ ∧
        (ordinaryKrigingPenalty K k₀ = 0 ↔ (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ k₀) = 1)) ∧
      (∀ (i : n) (y : n → ℝ), k₀ = K.col i →
        ordinaryKrigingLagrange K k₀ = 0 ∧
          ordinaryKrigingWeights K k₀ = Pi.single i 1 ∧
          ordinaryKrigingPredictor K k₀ y = y i ∧
          ordinaryKrigingVariance K k₀ (K i i) = 0) := by
  refine ⟨⟨ordinaryKriging_kkt_mulVec hK k₀, ordinaryKriging_sum_weights hK k₀⟩,
    fun w hw ↦ ?_, fun w hw ↦ ?_,
    ⟨ordinaryKrigingPenalty_nonneg hK k₀, ordinaryKrigingPenalty_eq_zero_iff hK k₀⟩,
    fun i y hk₀ ↦ ?_⟩
  · rw [krigingMSE_eq_ordinaryKrigingVariance_add hK k₀ k₀₀ hw]
    have hnonneg :
        0 ≤ (w - ordinaryKrigingWeights K k₀) ⬝ᵥ (K *ᵥ (w - ordinaryKrigingWeights K k₀)) := by
      simpa using hK.posSemidef.dotProduct_mulVec_nonneg (w - ordinaryKrigingWeights K k₀)
    linarith
  · rw [krigingMSE_eq_ordinaryKrigingVariance_add hK k₀ k₀₀ hw]
    constructor
    · intro heq
      by_contra hne
      have hsub_ne : w - ordinaryKrigingWeights K k₀ ≠ 0 := sub_ne_zero.mpr hne
      have hpos :
          0 < (w - ordinaryKrigingWeights K k₀) ⬝ᵥ (K *ᵥ (w - ordinaryKrigingWeights K k₀)) := by
        simpa using hK.dotProduct_mulVec_pos hsub_ne
      linarith
    · intro heq
      subst heq
      simp
  · subst hk₀
    have hint := ordinaryKriging_interpolates hK i y
    exact ⟨hint.1, hint.2.2.1, hint.2.2.2.1, hint.2.2.2.2⟩

end OrdinaryKriging

section OrdinaryKrigingVariogram

variable {n : Type*} [Fintype n]

/-- Variogram-form KKT equivalence: when the covariance matrix has the stationary variogram form
`K i j = c₀ - γ (x i) (x j)` and `k₀ i = c₀ - γ (x i) x₀`, the covariance KKT system
`K *ᵥ w + λ • 1 = k₀` on unbiased weights `∑ j, w j = 1` is equivalent to the intrinsic
variogram KKT system `Γ *ᵥ w - λ • 1 = γ₀` (independent of the sill constant `c₀`). -/
theorem ordinaryKriging_variogram_kkt_iff {X : Type*} (γ : X → X → ℝ) (x : n → X) (x₀ : X)
    (c₀ : ℝ) {w : n → ℝ} (hw : ∑ j, w j = 1) (lam : ℝ) :
    (Matrix.of fun i j ↦ c₀ - γ (x i) (x j)) *ᵥ w + lam • (fun _ : n ↦ (1 : ℝ)) =
        (fun i ↦ c₀ - γ (x i) x₀) ↔
      (Matrix.of fun i j ↦ γ (x i) (x j)) *ᵥ w - lam • (fun _ : n ↦ (1 : ℝ)) =
        (fun i ↦ γ (x i) x₀) := by
  have hrow : ∀ i : n,
      ((Matrix.of fun a b ↦ c₀ - γ (x a) (x b)) *ᵥ w) i =
        c₀ - ((Matrix.of fun a b ↦ γ (x a) (x b)) *ᵥ w) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hw, mul_one]
  constructor <;> intro h <;> ext i
  · have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, hrow i] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    linarith
  · have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, hrow i]
    linarith

/-- Variogram-form MSE identity: for any unbiased weight vector `∑ i, w i = 1`, the sill
constant `c₀` cancels identically from the Kriging MSE, yielding
`2 * ∑ i, w i * γ (x i) x₀ - ∑ i, ∑ j, w i * w j * γ (x i) (x j)`. -/
theorem krigingMSE_variogram_form {X : Type*} (γ : X → X → ℝ) (x : n → X) (x₀ : X) (c₀ : ℝ)
    {w : n → ℝ} (hw : ∑ i, w i = 1) :
    krigingMSE (Matrix.of fun i j ↦ c₀ - γ (x i) (x j)) (fun i ↦ c₀ - γ (x i) x₀) c₀ w =
      2 * (∑ i, w i * γ (x i) x₀) - ∑ i, ∑ j, w i * w j * γ (x i) (x j) := by
  rw [krigingMSE_apply]
  have h1 : w ⬝ᵥ (fun i ↦ c₀ - γ (x i) x₀) = c₀ - ∑ i, w i * γ (x i) x₀ := by
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  have h2 : w ⬝ᵥ ((Matrix.of fun i j ↦ c₀ - γ (x i) (x j)) *ᵥ w) =
      c₀ - ∑ i, ∑ j, w i * w j * γ (x i) (x j) := by
    have hrow : ∀ i : n,
        w i * ∑ j, (c₀ - γ (x i) (x j)) * w j =
          w i * c₀ - ∑ j, w i * w j * γ (x i) (x j) := by
      intro i
      calc
        w i * ∑ j, (c₀ - γ (x i) (x j)) * w j
            = w i * (c₀ * (∑ j, w j) - ∑ j, γ (x i) (x j) * w j) := by
                simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = w i * c₀ - ∑ j, w i * w j * γ (x i) (x j) := by
                rw [hw, mul_one, mul_sub, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, hrow, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hw, one_mul]
  rw [h1, h2]
  ring

end OrdinaryKrigingVariogram

/-! ### Section 5: Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- Positive witness: squared Euclidean distance `(x - y) ^ 2` on `ℝ` is a CND semivariogram. -/
theorem isConditionallyNegDefVariogram_sub_sq :
    IsConditionallyNegDefVariogram (fun x y : ℝ ↦ (x - y) ^ 2) := by
  rw [isConditionallyNegDefVariogram_iff_diag_and_tauCeti]
  exact ⟨fun x ↦ by simp, TauCeti.isConditionallyNegDef_sub_sq⟩

/-- Positive witness: the classical exponential semivariogram `1 - Real.exp (-|x - y|)` on `ℝ`
is a CND semivariogram. -/
theorem isConditionallyNegDefVariogram_exp_abs :
    IsConditionallyNegDefVariogram (fun x y : ℝ ↦ 1 - Real.exp (-|x - y|)) := by
  have hpsd_raw : Matrix.PosSemidef
      (fun x y : ℝ ↦ Real.exp (-(1 * ‖x - y‖ ^ (1 : ℝ)))) :=
    TauCeti.posSemidef_real_exp_neg_mul_norm_sub_rpow (V := ℝ)
      (by norm_num) (by norm_num) (by norm_num)
  have hpsd : Matrix.PosSemidef (fun x y : ℝ ↦ Real.exp (-|x - y|)) := by
    convert hpsd_raw using 2 with x y
    simp [Real.norm_eq_abs]
  exact isConditionallyNegDefVariogram_const_sub_of_posSemidef hpsd (fun x ↦ by simp)

/-- Negative sharpness witness: `-(x - y) ^ 2` is symmetric and zero-diagonal but fails to be a
CND semivariogram. -/
theorem not_isConditionallyNegDefVariogram_neg_sub_sq :
    ¬ IsConditionallyNegDefVariogram (fun x y : ℝ ↦ -(x - y) ^ 2) := by
  intro h
  have h01 : 0 ≤ -((0 : ℝ) - 1) ^ 2 := h.nonneg 0 1
  norm_num at h01

/-- Concrete two-site positive-definite covariance matrix `[[1, 1/2], [1/2, 1]]`. -/
noncomputable def twoSiteCovarianceMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1 / 2; 1 / 2, 1]

/-- Definitional equation for `twoSiteCovarianceMatrix`. -/
theorem twoSiteCovarianceMatrix_def :
    twoSiteCovarianceMatrix = !![1, 1 / 2; 1 / 2, 1] := by
  rfl

/-- Concrete target-sample covariance vector `![1/4, 0]` for the two-site Kriging witness. -/
noncomputable def twoSiteTargetCov : Fin 2 → ℝ :=
  ![1 / 4, 0]

/-- Definitional equation for `twoSiteTargetCov`. -/
theorem twoSiteTargetCov_def :
    twoSiteTargetCov = ![1 / 4, 0] := by
  rfl

/-- The two-site covariance matrix `[[1, 1/2], [1/2, 1]]` is positive definite. -/
theorem twoSiteCovarianceMatrix_posDef : twoSiteCovarianceMatrix.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [twoSiteCovarianceMatrix_def]
  · have hquad :
        star v ⬝ᵥ (twoSiteCovarianceMatrix *ᵥ v) =
          (v 0 + v 1 / 2) ^ 2 + (3 / 4 : ℝ) * (v 1) ^ 2 := by
      simp [twoSiteCovarianceMatrix_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        ext i
        fin_cases i
        · exact h0
        · exact h1
      rw [h1]
      have hsq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero h0
      linarith
    · have hsq1 : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero h1
      have hsq0 : 0 ≤ (v 0 + v 1 / 2) ^ 2 := sq_nonneg _
      linarith

private lemma twoSiteCovarianceMatrix_inv :
    twoSiteCovarianceMatrix⁻¹ = !![4 / 3, -2 / 3; -2 / 3, 4 / 3] := by
  have hmul : twoSiteCovarianceMatrix * !![4 / 3, -2 / 3; -2 / 3, 4 / 3] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twoSiteCovarianceMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hleft := inv_mul_eq_one_of_posDef twoSiteCovarianceMatrix_posDef
  calc
    twoSiteCovarianceMatrix⁻¹
        = twoSiteCovarianceMatrix⁻¹ *
            (twoSiteCovarianceMatrix * !![4 / 3, -2 / 3; -2 / 3, 4 / 3]) := by
              rw [hmul, Matrix.mul_one]
    _ = (twoSiteCovarianceMatrix⁻¹ * twoSiteCovarianceMatrix) *
          !![4 / 3, -2 / 3; -2 / 3, 4 / 3] := by
            rw [Matrix.mul_assoc]
    _ = !![4 / 3, -2 / 3; -2 / 3, 4 / 3] := by
            rw [hleft, Matrix.one_mul]

/-- Exact Simple Kriging weights `![1/3, -1/6]` for the two-site witness. -/
theorem twoSite_simpleKriging_weights :
    simpleKrigingWeights twoSiteCovarianceMatrix twoSiteTargetCov = ![1 / 3, -1 / 6] := by
  rw [simpleKrigingWeights_def, twoSiteCovarianceMatrix_inv, twoSiteTargetCov_def]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- Exact Simple Kriging Schur-complement variance `11/12` for the two-site witness. -/
theorem twoSite_simpleKriging_schurVar :
    simpleKrigingSchurVar twoSiteCovarianceMatrix twoSiteTargetCov 1 = 11 / 12 := by
  rw [simpleKrigingSchurVar_def, ← simpleKrigingWeights_def, twoSite_simpleKriging_weights,
    twoSiteTargetCov_def]
  simp [dotProduct, Fin.sum_univ_two]
  norm_num

/-- Exact Ordinary Kriging Lagrange multiplier `-5/8` for the two-site witness. -/
theorem twoSite_ordinaryKriging_lagrange :
    ordinaryKrigingLagrange twoSiteCovarianceMatrix twoSiteTargetCov = -5 / 8 := by
  rw [ordinaryKrigingLagrange_def, ← simpleKrigingWeights_def, twoSite_simpleKriging_weights,
    twoSiteCovarianceMatrix_inv]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- Exact Ordinary Kriging weights `![3/4, 1/4]` for the two-site witness. -/
theorem twoSite_ordinaryKriging_weights :
    ordinaryKrigingWeights twoSiteCovarianceMatrix twoSiteTargetCov = ![3 / 4, 1 / 4] := by
  rw [ordinaryKrigingWeights_def, ← simpleKrigingWeights_def, twoSite_simpleKriging_weights,
    twoSite_ordinaryKriging_lagrange, twoSiteCovarianceMatrix_inv]
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_two] <;> norm_num

/-- Exact Ordinary Kriging Lagrange penalty `25/48` for the two-site witness. -/
theorem twoSite_ordinaryKriging_penalty :
    ordinaryKrigingPenalty twoSiteCovarianceMatrix twoSiteTargetCov = 25 / 48 := by
  rw [ordinaryKrigingPenalty_def, ← simpleKrigingWeights_def, twoSite_simpleKriging_weights,
    twoSiteCovarianceMatrix_inv]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- Exact Ordinary Kriging prediction variance `23/16` for the two-site witness. -/
theorem twoSite_ordinaryKriging_variance :
    ordinaryKrigingVariance twoSiteCovarianceMatrix twoSiteTargetCov 1 = 23 / 16 := by
  rw [ordinaryKrigingVariance_def, twoSite_simpleKriging_schurVar,
    twoSite_ordinaryKriging_penalty]
  norm_num

/-- Sharpness witness showing strict positivity of the Ordinary Kriging Lagrange variance penalty
and strict separation `simpleKrigingSchurVar < ordinaryKrigingVariance` on a valid positive-
definite two-site covariance system. -/
private theorem twoSite_ordinaryKriging_strict_penalty_witness :
    twoSiteCovarianceMatrix.PosDef ∧
      0 < ordinaryKrigingPenalty twoSiteCovarianceMatrix twoSiteTargetCov ∧
      simpleKrigingSchurVar twoSiteCovarianceMatrix twoSiteTargetCov 1 <
        ordinaryKrigingVariance twoSiteCovarianceMatrix twoSiteTargetCov 1 ∧
      (borderedCovarianceMatrix twoSiteCovarianceMatrix twoSiteTargetCov 1).PosSemidef := by
  refine ⟨twoSiteCovarianceMatrix_posDef, ?_, ?_, ?_⟩
  · rw [twoSite_ordinaryKriging_penalty]
    norm_num
  · rw [twoSite_simpleKriging_schurVar, twoSite_ordinaryKriging_variance]
    norm_num
  · rw [posSemidef_borderedCovarianceMatrix_iff_simpleKrigingSchurVar_nonneg
      twoSiteCovarianceMatrix_posDef, twoSite_simpleKriging_schurVar]
    norm_num

end Witnesses

end PaperLib.Statistics.KrigingHorvitzResolution
