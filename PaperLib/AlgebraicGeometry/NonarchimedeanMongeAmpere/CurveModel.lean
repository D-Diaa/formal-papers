module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.MixedPairing
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NumericalType.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Matrix

import TauCeti.Data.Fin.Basic

/-!
# Model Metrics, Discrete Chambert–Loir Measures, and Nonarchimedean Calabi–Yau on Curve Models

Discrete Chambert–Loir measures, curve-model Deligne pairings, Stokes conservation, arithmetic
Dirichlet energy, Calabi uniqueness, subharmonic comparison, and the discrete nonarchimedean
Calabi–Yau theorem on finite intersection configurations `(S₀, m, A)`, `TauCeti.NumericalType`, and
proper regular curve models `toBase : X ⟶ Spec (.of R)`.

## Main declarations

* `AlgebraicGeometry.curveConductanceMatrix`, `AlgebraicGeometry.chambertLoirDensity`,
  `AlgebraicGeometry.IsModelSemipositive`, `AlgebraicGeometry.chambertLoirMeasure`,
  `AlgebraicGeometry.curveDelignePairing`: discrete Chambert–Loir calculus and curve-model Deligne
  pairing on `ℝ × (S₀ → ℝ)`.
* `AlgebraicGeometry.chambertLoirDensity_eq_tfae`,
  `AlgebraicGeometry.le_of_chambertLoirDensity_le_off_boundary`,
  `AlgebraicGeometry.exists_chambertLoirDensity_eq_iff`,
  `AlgebraicGeometry.existsUnique_chambertLoirDensity_eq_and_apply_eq_zero`: Calabi uniqueness,
  subharmonic boundary comparison, and discrete nonarchimedean Calabi–Yau theorem.
* `AlgebraicGeometry.Scheme.Hom.specialFiberDegreeVector`,
  `AlgebraicGeometry.Scheme.Hom.exists_chambertLoirDensity_specialFiber_eq_iff`,
  `AlgebraicGeometry.Scheme.Hom.existsUnique_chambertLoirDensity_specialFiber_eq`: geometric degree
  vector `d_i = m_i * (L · C_i)_κ` and Calabi–Yau theorem on proper regular curve models.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal Matrix

namespace AlgebraicGeometry
/-! ### 1. Conductance Matrices, Chambert–Loir Measures, and Curve-Model Deligne Pairings -/

section ConductanceBasic
variable {S₀ : Type*}

/-- The **weighted conductance matrix** `W_{i j} = m_i m_j A_{i j}` of `(m, A)`. -/
def curveConductanceMatrix (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) : Matrix S₀ S₀ ℝ :=
  Matrix.of fun i j ↦ m i * m j * A i j

/-- Explicit definition of `AlgebraicGeometry.curveConductanceMatrix`. -/
theorem curveConductanceMatrix_def (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) :
    curveConductanceMatrix m A = Matrix.of fun i j ↦ m i * m j * A i j := rfl

/-- Entrywise evaluation of `curveConductanceMatrix m A`. -/
@[simp, grind =] theorem curveConductanceMatrix_apply (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) (i j : S₀) :
    curveConductanceMatrix m A i j = m i * m j * A i j := rfl

/-- When `A` is symmetric, `curveConductanceMatrix m A` is symmetric. -/
theorem isSymm_curveConductanceMatrix (m : S₀ → ℝ) {A : Matrix S₀ S₀ ℝ} (hA : A.IsSymm) :
    (curveConductanceMatrix m A).IsSymm := Matrix.IsSymm.ext fun i j ↦ by
  rw [curveConductanceMatrix_apply, curveConductanceMatrix_apply, hA.apply i j]; ring

/-- Off-diagonal nonnegativity of `curveConductanceMatrix m A` when `m ≥ 0` and `A_{i j} ≥ 0`. -/
theorem curveConductanceMatrix_nonneg_of_ne {m : S₀ → ℝ} (hm : ∀ i, 0 ≤ m i)
    {A : Matrix S₀ S₀ ℝ} (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j) {i j : S₀} (hij : i ≠ j) :
    0 ≤ curveConductanceMatrix m A i j := mul_nonneg (mul_nonneg (hm i) (hm j)) (hnonneg i j hij)

/-- Positive multiplicities preserve the positive-entry path relation on `A`. -/
theorem curveConductanceMatrix_reflTransGen {m : S₀ → ℝ} (hm : ∀ i, 0 < m i) {A : Matrix S₀ S₀ ℝ}
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < A i j) i j) (i j : S₀) :
    Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < curveConductanceMatrix m A i j) i j :=
  Relation.ReflTransGen.mono (fun a b h ↦ ⟨h.1, mul_pos (mul_pos (hm a) (hm b)) h.2⟩) _ _
    (hconn i j)
end ConductanceBasic

section FintypeDefs
variable {S₀ : Type*} [Fintype S₀]

/-- When `A *ᵥ m = 0`, `fun _ ↦ 1` lies in the kernel of `curveConductanceMatrix m A`. -/
theorem curveConductanceMatrix_mulVec_one {m : S₀ → ℝ} {A : Matrix S₀ S₀ ℝ} (hAm : A *ᵥ m = 0) :
    curveConductanceMatrix m A *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  funext i
  have hi : ∑ j, A i j * m j = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hAm i
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct, show (∑ j, curveConductanceMatrix m A i j * 1) =
      m i * ∑ j, A i j * m j by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by simp; ring,
    hi, mul_zero]

/-- The **Chambert–Loir curvature density** `c₁(d, φ) i = d i + ∑ j, m i * m j * A i j * φ j`. -/
def chambertLoirDensity (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) (d φ : S₀ → ℝ) : S₀ → ℝ :=
  fun i ↦ d i + ∑ j, m i * m j * A i j * φ j

/-- Explicit definition of `AlgebraicGeometry.chambertLoirDensity`. -/
theorem chambertLoirDensity_def (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) (d φ : S₀ → ℝ) :
    chambertLoirDensity m A d φ = fun i ↦ d i + ∑ j, m i * m j * A i j * φ j := rfl

/-- Pointwise evaluation of `chambertLoirDensity m A d φ` at a component `i : S₀`. -/
@[simp, grind =]
theorem chambertLoirDensity_apply (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) (d φ : S₀ → ℝ) (i : S₀) :
    chambertLoirDensity m A d φ i = d i + ∑ j, m i * m j * A i j * φ j := rfl

/-- Vector-matrix expression `c₁(d, φ) = d + W *ᵥ φ`. -/
theorem chambertLoirDensity_eq_add_mulVec (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) (d φ : S₀ → ℝ) :
    chambertLoirDensity m A d φ = d + curveConductanceMatrix m A *ᵥ φ := by
  funext i; simp [Matrix.mulVec, dotProduct, mul_assoc]

/-- At the zero potential `φ = 0`, `chambertLoirDensity m A d 0` equals the degree vector `d`. -/
@[simp, grind =] theorem chambertLoirDensity_zero (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) (d : S₀ → ℝ) :
    chambertLoirDensity m A d 0 = d := by funext i; simp

/-- Subtracting two curvature densities yields `curveConductanceMatrix m A *ᵥ (φ - ψ)`. -/
theorem chambertLoirDensity_sub_chambertLoirDensity (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ)
    (d φ ψ : S₀ → ℝ) :
    chambertLoirDensity m A d φ - chambertLoirDensity m A d ψ =
      curveConductanceMatrix m A *ᵥ (φ - ψ) := by
  rw [chambertLoirDensity_eq_add_mulVec, chambertLoirDensity_eq_add_mulVec,
    add_sub_add_left_eq_sub, ← Matrix.mulVec_sub]

/-- **Model-semipositivity**: `∀ i : S₀, 0 ≤ chambertLoirDensity m A d φ i`. -/
def IsModelSemipositive (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) (d φ : S₀ → ℝ) : Prop :=
  ∀ i : S₀, 0 ≤ chambertLoirDensity m A d φ i

/-- Explicit definition of `AlgebraicGeometry.IsModelSemipositive`. -/
theorem isModelSemipositive_def (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) (d φ : S₀ → ℝ) :
    IsModelSemipositive m A d φ = ∀ i : S₀, 0 ≤ chambertLoirDensity m A d φ i := rfl

/-- `IsModelSemipositive m A d φ` holds iff `0 ≤ chambertLoirDensity m A d φ i` for all `i`. -/
@[grind =] theorem isModelSemipositive_iff {m : S₀ → ℝ} {A : Matrix S₀ S₀ ℝ} {d φ : S₀ → ℝ} :
    IsModelSemipositive m A d φ ↔ ∀ i : S₀, 0 ≤ chambertLoirDensity m A d φ i := Iff.rfl

/-- At `φ = 0`, `IsModelSemipositive m A d 0` holds iff `∀ i, 0 ≤ d i`. -/
theorem isModelSemipositive_zero_iff {m : S₀ → ℝ} {A : Matrix S₀ S₀ ℝ} {d : S₀ → ℝ} :
    IsModelSemipositive m A d 0 ↔ ∀ i : S₀, 0 ≤ d i := by
  rw [isModelSemipositive_iff, chambertLoirDensity_zero]

/-- The **discrete Chambert–Loir measure**
`μ_{d, φ} = ∑ i, ENNReal.ofReal (max (c₁(d, φ) i) 0) • Measure.dirac i`. -/
noncomputable def chambertLoirMeasure [MeasurableSpace S₀]
    (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) (d φ : S₀ → ℝ) : Measure S₀ :=
  ∑ i : S₀, ENNReal.ofReal (max (chambertLoirDensity m A d φ i) 0) • Measure.dirac i

/-- Explicit definition of `AlgebraicGeometry.chambertLoirMeasure`. -/
theorem chambertLoirMeasure_def [MeasurableSpace S₀]
    (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) (d φ : S₀ → ℝ) :
    chambertLoirMeasure m A d φ =
      ∑ i : S₀, ENNReal.ofReal (max (chambertLoirDensity m A d φ i) 0) • Measure.dirac i := rfl

/-- Evaluation of `chambertLoirMeasure` on a measurable set `s ⊆ S₀`. -/
theorem chambertLoirMeasure_apply [MeasurableSpace S₀]
    (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) (d φ : S₀ → ℝ) {s : Set S₀} (hs : MeasurableSet s) :
    chambertLoirMeasure m A d φ s =
      ∑ i : S₀, ENNReal.ofReal (max (chambertLoirDensity m A d φ i) 0) * s.indicator 1 i := by
  rw [chambertLoirMeasure_def]; simp [Measure.dirac_apply' _ hs]

/-- Under `IsModelSemipositive`, `chambertLoirMeasure` equals
`∑ i, ENNReal.ofReal (c₁(d, φ) i) • Measure.dirac i`. -/
theorem chambertLoirMeasure_eq_sum_of_isModelSemipositive [MeasurableSpace S₀]
    {m : S₀ → ℝ} {A : Matrix S₀ S₀ ℝ} {d φ : S₀ → ℝ} (hφ : IsModelSemipositive m A d φ) :
    chambertLoirMeasure m A d φ =
      ∑ i : S₀, ENNReal.ofReal (chambertLoirDensity m A d φ i) • Measure.dirac i := by
  rw [chambertLoirMeasure_def]; exact sum_congr rfl fun i _ ↦ by rw [max_eq_left (hφ i)]

/-- The **curve-model Deligne pairing** `B_d : (ℝ × (S₀ → ℝ))² →ₘₗ[ℝ] ℝ`, sending
`((a₁, φ₁), (a₂, φ₂))` to
`a₁ * ∑ i, d i * φ₂ i + a₂ * ∑ i, d i * φ₁ i + ∑ i, ∑ j, m i * m j * A i j * φ₁ i * φ₂ j`. -/
def curveDelignePairing (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) (d : S₀ → ℝ) :
    (Fin 2 → ℝ × (S₀ → ℝ)) →ₘₗ[ℝ] ℝ :=
  let deg : (ℝ × (S₀ → ℝ)) →ₗ[ℝ] ℝ :=
    ∑ i : S₀, d i • (LinearMap.proj i).comp (LinearMap.snd ℝ ℝ (S₀ → ℝ))
  (MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compLinearMap ![LinearMap.fst ℝ ℝ (S₀ → ℝ), deg] +
    (MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compLinearMap ![deg, LinearMap.fst ℝ ℝ (S₀ → ℝ)] +
    ∑ i : S₀, ∑ j : S₀, (m i * m j * A i j) •
      (MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compLinearMap
        ![(LinearMap.proj i).comp (LinearMap.snd ℝ ℝ (S₀ → ℝ)),
          (LinearMap.proj j).comp (LinearMap.snd ℝ ℝ (S₀ → ℝ))]

/-- Explicit characterization of `AlgebraicGeometry.curveDelignePairing`. -/
theorem curveDelignePairing_def (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) (d : S₀ → ℝ) :
    ⇑(curveDelignePairing m A d) = fun v : Fin 2 → ℝ × (S₀ → ℝ) ↦
      (v 0).1 * (∑ i, d i * (v 1).2 i) + (v 1).1 * (∑ i, d i * (v 0).2 i) +
        ∑ i, ∑ j, m i * m j * A i j * (v 0).2 i * (v 1).2 j := by
  funext v; simp [curveDelignePairing, Fin.prod_univ_two, mul_assoc]; ring

/-- Explicit evaluation of `curveDelignePairing m A d` on a pair `v : Fin 2 → ℝ × (S₀ → ℝ)`. -/
@[simp, grind =] theorem curveDelignePairing_apply (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ) (d : S₀ → ℝ)
    (v : Fin 2 → ℝ × (S₀ → ℝ)) :
    curveDelignePairing m A d v =
      (v 0).1 * (∑ i, d i * (v 1).2 i) + (v 1).1 * (∑ i, d i * (v 0).2 i) +
        ∑ i, ∑ j, m i * m j * A i j * (v 0).2 i * (v 1).2 j :=
  congrFun (curveDelignePairing_def m A d) v

/-- Evaluating `curveDelignePairing` on two vertical classes `ι φ` and `ι ψ` gives `φ ⬝ᵥ W *ᵥ ψ`. -/
theorem curveDelignePairing_inr_eq_dotProduct (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ)
    (d φ ψ : S₀ → ℝ) :
    curveDelignePairing m A d ![LinearMap.inr ℝ ℝ _ φ, LinearMap.inr ℝ ℝ _ ψ] =
      φ ⬝ᵥ curveConductanceMatrix m A *ᵥ ψ := by
  rw [curveDelignePairing_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.inr_apply, zero_mul, zero_add,
    sum_const_zero, dotProduct, Matrix.mulVec, curveConductanceMatrix_apply, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
end FintypeDefs

/-! ### 2. Stokes Conservation, Difference Formula, and Arithmetic Dirichlet Energy -/

section StokesAndDirichlet
variable {S₀ : Type*} [Fintype S₀]

/-- **Symmetry of `curveDelignePairing`** whenever `A` is symmetric. -/
theorem isSymmetric_curveDelignePairing (m : S₀ → ℝ) {A : Matrix S₀ S₀ ℝ} (hA : A.IsSymm)
    (d : S₀ → ℝ) : (curveDelignePairing m A d).IsSymmetric := by
  rw [MultilinearMap.isSymmetric_iff]; intro σ v
  rcases σ.eq_one_or_swap_fin_two with rfl | rfl
  · simp
  · simp only [curveDelignePairing_apply, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    rw [show ∑ i, ∑ j, m i * m j * A i j * (v 1).2 i * (v 0).2 j =
        ∑ i, ∑ j, m i * m j * A i j * (v 0).2 i * (v 1).2 j by
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hA.apply j i]; ring]; ring

/-- **Pure Monge–Ampère representation**: `MA_{B_d, ι, (1, 0)}(φ)(f) = ∑ i, f i * c₁(d, φ) i`. -/
theorem pureMongeAmpere_curveDelignePairing_apply (m : S₀ → ℝ) (A : Matrix S₀ S₀ ℝ)
    (d φ f : S₀ → ℝ) :
    pureMongeAmpere (curveDelignePairing m A d) (LinearMap.inr ℝ ℝ (S₀ → ℝ)) (1, 0) φ f =
      ∑ i : S₀, f i * chambertLoirDensity m A d φ i := by
  rw [pureMongeAmpere_apply, curveDelignePairing_apply]
  simp only [Fin.cons_zero, Fin.cons_one, LinearMap.inr_apply, twistedClass_def, Prod.mk_add_mk,
    add_zero, zero_add, zero_mul, one_mul, chambertLoirDensity_apply]
  simp_rw [mul_add, sum_add_distrib, mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ ↦ by ring)
    (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)

section FiberKernel
variable {m : S₀ → ℝ} {A : Matrix S₀ S₀ ℝ} (hAm : A *ᵥ m = 0)
include hAm

/-- **Difference formula** (`Finset.erase` form): when `A *ᵥ m = 0`,
`c₁(d, φ) i = d i + ∑ j ∈ univ.erase i, m i * m j * A i j * (φ j - φ i)`. -/
theorem chambertLoirDensity_eq_add_sum_erase [DecidableEq S₀] (d φ : S₀ → ℝ) (i : S₀) :
    chambertLoirDensity m A d φ i =
      d i + ∑ j ∈ univ.erase i, m i * m j * A i j * (φ j - φ i) := by
  have hrow : ∑ j, m i * m j * A i j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun (curveConductanceMatrix_mulVec_one hAm) i
  rw [chambertLoirDensity_apply, show ∑ j ∈ univ.erase i, m i * m j * A i j * (φ j - φ i) =
      ∑ j, m i * m j * A i j * φ j by
    calc ∑ j ∈ univ.erase i, m i * m j * A i j * (φ j - φ i)
        = ∑ j, m i * m j * A i j * (φ j - φ i) := by
          rw [← add_sum_erase _ _ (mem_univ i), sub_self, mul_zero, zero_add]
      _ = (∑ j, m i * m j * A i j * φ j) - (∑ j, m i * m j * A i j) * φ i := by
          rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j, m i * m j * A i j * φ j := by rw [hrow, zero_mul, sub_zero]]

/-- **Difference formula** (decidability-free full-sum form): when `A *ᵥ m = 0`,
`c₁(d, φ) i = d i + ∑ j, m i * m j * A i j * (φ j - φ i)`. -/
theorem chambertLoirDensity_eq_add_sum_sub (d φ : S₀ → ℝ) (i : S₀) :
    chambertLoirDensity m A d φ i = d i + ∑ j : S₀, m i * m j * A i j * (φ j - φ i) := by
  classical rw [chambertLoirDensity_eq_add_sum_erase hAm d φ i,
    ← add_sum_erase _ _ (mem_univ i), sub_self, mul_zero, zero_add]

/-- **Constant-shift invariance**: `c₁(d, φ + fun _ ↦ c) = c₁(d, φ)` when `A *ᵥ m = 0`. -/
theorem chambertLoirDensity_add_const (d φ : S₀ → ℝ) (c : ℝ) :
    chambertLoirDensity m A d (φ + fun _ ↦ c) = chambertLoirDensity m A d φ := by
  funext i; rw [chambertLoirDensity_eq_add_sum_sub hAm, chambertLoirDensity_eq_add_sum_sub hAm]
  simp [add_sub_add_right_eq_sub]

/-- Constant-shift invariance of `IsModelSemipositive` when `A *ᵥ m = 0`. -/
theorem isModelSemipositive_add_const_iff (d φ : S₀ → ℝ) (c : ℝ) :
    IsModelSemipositive m A d (φ + fun _ ↦ c) ↔ IsModelSemipositive m A d φ := by
  rw [isModelSemipositive_iff, isModelSemipositive_iff, chambertLoirDensity_add_const hAm]

/-- Constant-shift invariance of `chambertLoirMeasure` when `A *ᵥ m = 0`. -/
theorem chambertLoirMeasure_add_const [MeasurableSpace S₀] (d φ : S₀ → ℝ) (c : ℝ) :
    chambertLoirMeasure m A d (φ + fun _ ↦ c) = chambertLoirMeasure m A d φ := by
  rw [chambertLoirMeasure_def, chambertLoirMeasure_def, chambertLoirDensity_add_const hAm]
end FiberKernel

section SymmFiberKernel
variable {m : S₀ → ℝ} {A : Matrix S₀ S₀ ℝ} (hA : A.IsSymm) (hAm : A *ᵥ m = 0)
include hA hAm

/-- **Stokes vertical flatness**: when `A` is symmetric and `A *ᵥ m = 0`, `fun _ ↦ 1` satisfies
`IsStokesFlat` for `curveDelignePairing m A d` and `LinearMap.inr ℝ ℝ (S₀ → ℝ)`. -/
theorem isStokesFlat_curveDelignePairing (d : S₀ → ℝ) :
    IsStokesFlat (curveDelignePairing m A d) (LinearMap.inr ℝ ℝ (S₀ → ℝ)) (fun _ ↦ (1 : ℝ)) := by
  rw [isStokesFlat_iff_slot_zero (isSymmetric_curveDelignePairing m hA d)]; intro ψ D
  have hcons : Fin.cons ((LinearMap.inr ℝ ℝ (S₀ → ℝ)) (fun _ ↦ (1 : ℝ)))
      (Fin.cons ((LinearMap.inr ℝ ℝ (S₀ → ℝ)) ψ) D) =
      ![LinearMap.inr ℝ ℝ _ (fun _ ↦ 1), LinearMap.inr ℝ ℝ _ ψ] := by funext k; fin_cases k <;> rfl
  rw [hcons, curveDelignePairing_inr_eq_dotProduct, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, (isSymm_curveConductanceMatrix m hA).eq,
    curveConductanceMatrix_mulVec_one hAm, zero_dotProduct]

/-- **Total-mass conservation**: `∑ i, c₁(d, φ) i = ∑ i, d i` when `A.IsSymm` and `A *ᵥ m = 0`. -/
theorem sum_chambertLoirDensity (d φ : S₀ → ℝ) :
    ∑ i : S₀, chambertLoirDensity m A d φ i = ∑ i : S₀, d i := by
  have hS := (isStokesFlat_curveDelignePairing hA hAm d).pureMongeAmpere_eq (1, 0) φ
  rw [pureMongeAmpere_curveDelignePairing_apply, pureMongeAmpere_curveDelignePairing_apply,
    chambertLoirDensity_zero] at hS; simpa using hS

/-- **Total measure of `S₀`**: `μ_{d, φ}(S₀) = ENNReal.ofReal (∑ i, d i)` under
`IsModelSemipositive`. -/
theorem chambertLoirMeasure_univ_of_isModelSemipositive [MeasurableSpace S₀]
    {d φ : S₀ → ℝ} (hφ : IsModelSemipositive m A d φ) :
    chambertLoirMeasure m A d φ Set.univ = ENNReal.ofReal (∑ i : S₀, d i) := by
  rw [chambertLoirMeasure_eq_sum_of_isModelSemipositive hφ]
  simp only [sum_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hφ i, sum_chambertLoirDensity hA hAm]

/-- **Arithmetic Dirichlet energy difference identity**: when `A` is symmetric and `A *ᵥ m = 0`,
`-B_d(ι φ, ι ψ) = (1 / 2) * ∑ i, ∑ j, m i * m j * A i j * (φ i - φ j) * (ψ i - ψ j)`. -/
theorem neg_curveDelignePairing_inr_eq_half_sum (d φ ψ : S₀ → ℝ) :
    -curveDelignePairing m A d ![LinearMap.inr ℝ ℝ _ φ, LinearMap.inr ℝ ℝ _ ψ] =
      (1 / 2 : ℝ) * ∑ i, ∑ j, m i * m j * A i j * (φ i - φ j) * (ψ i - ψ j) := by
  have hrow (i : S₀) : ∑ j, m i * m j * A i j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun (curveConductanceMatrix_mulVec_one hAm) i
  have hcol (j : S₀) : ∑ i, m i * m j * A i j = 0 := by
    rw [show ∑ i, m i * m j * A i j = ∑ i, m j * m i * A j i from
      sum_congr rfl fun i _ ↦ by rw [hA.apply i j]; ring]; exact hrow j
  have h1 : ∑ i, ∑ j, m i * m j * A i j * (φ i * ψ i) = 0 := by
    rw [show (∑ i, ∑ j, m i * m j * A i j * (φ i * ψ i)) =
        ∑ i, (∑ j, m i * m j * A i j) * (φ i * ψ i) from sum_congr rfl fun _ _ ↦ (sum_mul ..).symm]
    exact sum_eq_zero fun i _ ↦ by rw [hrow i, zero_mul]
  have h2 : ∑ i, ∑ j, m i * m j * A i j * (φ j * ψ j) = 0 := by
    rw [sum_comm, show (∑ j, ∑ i, m i * m j * A i j * (φ j * ψ j)) =
        ∑ j, (∑ i, m i * m j * A i j) * (φ j * ψ j) from sum_congr rfl fun _ _ ↦ (sum_mul ..).symm]
    exact sum_eq_zero fun j _ ↦ by rw [hcol j, zero_mul]
  have h3 : ∑ i, ∑ j, m i * m j * A i j * (φ j * ψ i) =
      ∑ i, ∑ j, m i * m j * A i j * φ i * ψ j := by
    rw [sum_comm]; exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hA.apply j i]; ring
  have hexp : ∑ i, ∑ j, m i * m j * A i j * (φ i - φ j) * (ψ i - ψ j) =
      ((∑ i, ∑ j, m i * m j * A i j * (φ i * ψ i)) + (∑ i, ∑ j, m i * m j * A i j * (φ j * ψ j))) -
        ((∑ i, ∑ j, m i * m j * A i j * φ i * ψ j) +
          (∑ i, ∑ j, m i * m j * A i j * (φ j * ψ i))) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]; refine sum_congr rfl fun _ _ ↦ ?_
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [curveDelignePairing_apply, hexp, h1, h2, h3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.inr_apply, zero_mul, zero_add]
  ring

/-- Expression of `verticalDirichletForm` for `curveDelignePairing` as half the edge-difference
sum. -/
theorem verticalDirichletForm_curveDelignePairing_eq_half_sum (d φ ψ : S₀ → ℝ) :
    verticalDirichletForm (curveDelignePairing m A d) (LinearMap.inr ℝ ℝ _) Fin.elim0 φ ψ =
      (1 / 2 : ℝ) * ∑ i, ∑ j, m i * m j * A i j * (φ i - φ j) * (ψ i - ψ j) := by
  rw [verticalDirichletForm_apply]
  have hcons : Fin.cons ((LinearMap.inr ℝ ℝ (S₀ → ℝ)) φ)
      (Fin.cons ((LinearMap.inr ℝ ℝ (S₀ → ℝ)) ψ) Fin.elim0) =
      ![LinearMap.inr ℝ ℝ _ φ, LinearMap.inr ℝ ℝ _ ψ] := by funext k; fin_cases k <;> rfl
  rw [hcons]; exact neg_curveDelignePairing_inr_eq_half_sum hA hAm d φ ψ

/-- **Semipositivity of the vertical Dirichlet energy**: `-B_d(ι φ, ι φ) ≥ 0`. -/
theorem neg_curveDelignePairing_inr_self_nonneg (hm : ∀ i, 0 ≤ m i)
    (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j) (d φ : S₀ → ℝ) :
    0 ≤ -curveDelignePairing m A d ![LinearMap.inr ℝ ℝ _ φ, LinearMap.inr ℝ ℝ _ φ] := by
  rw [neg_curveDelignePairing_inr_eq_half_sum hA hAm d φ φ]
  refine mul_nonneg (by norm_num) (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_)
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simpa [mul_assoc] using mul_nonneg (curveConductanceMatrix_nonneg_of_ne hm hnonneg hij)
      (mul_self_nonneg (φ i - φ j))

/-- Semipositivity of `verticalDirichletForm` for `curveDelignePairing`. -/
theorem verticalDirichletForm_curveDelignePairing_nonneg (hm : ∀ i, 0 ≤ m i)
    (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j) (d φ : S₀ → ℝ) :
    0 ≤ verticalDirichletForm (curveDelignePairing m A d) (LinearMap.inr ℝ ℝ _) Fin.elim0 φ φ := by
  rw [verticalDirichletForm_curveDelignePairing_eq_half_sum hA hAm,
    ← neg_curveDelignePairing_inr_eq_half_sum hA hAm d φ φ]
  exact neg_curveDelignePairing_inr_self_nonneg hA hAm hm hnonneg d φ
end SymmFiberKernel
end StokesAndDirichlet

/-! ### 3. Calabi Uniqueness, Subharmonic Comparison, and Discrete Calabi–Yau Theorem -/

section CalabiYau
variable {S₀ : Type*} [Fintype S₀]

private def sumCoordsLinearMap : (S₀ → ℝ) →ₗ[ℝ] ℝ where
  toFun b := ∑ i, b i
  map_add' _ _ := sum_add_distrib
  map_smul' _ _ := by simp [mul_sum]

section ConnectedConfig
variable {m : S₀ → ℝ} (hm : ∀ i, 0 < m i) {A : Matrix S₀ S₀ ℝ} (hA : A.IsSymm)
  (hnonneg : ∀ i j, i ≠ j → 0 ≤ A i j)
  (hconn : ∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < A i j) i j) (hAm : A *ᵥ m = 0)

include hm hA hnonneg hconn hAm in
private lemma range_curveConductanceMatrix_eq_ker_sum :
    LinearMap.range (curveConductanceMatrix m A).mulVecLin =
      LinearMap.ker (sumCoordsLinearMap (S₀ := S₀)) := by
  set W := curveConductanceMatrix m A
  have hW_symm : W.IsSymm := isSymm_curveConductanceMatrix m hA
  have hW_nonneg : ∀ i j, i ≠ j → 0 ≤ W i j :=
    fun _ _ hij ↦ curveConductanceMatrix_nonneg_of_ne (fun k ↦ (hm k).le) hnonneg hij
  have hW_conn := curveConductanceMatrix_reflTransGen hm hconn
  have hW_one : W *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := curveConductanceMatrix_mulVec_one hAm
  have hle : LinearMap.range W.mulVecLin ≤ LinearMap.ker (sumCoordsLinearMap (S₀ := S₀)) := by
    rintro _ ⟨φ, rfl⟩; rw [LinearMap.mem_ker]; change ∑ i, (W *ᵥ φ) i = 0
    calc
      ∑ i, (W *ᵥ φ) i = (fun _ : S₀ ↦ (1 : ℝ)) ⬝ᵥ (W *ᵥ φ) := by simp [dotProduct]
      _ = ((fun _ : S₀ ↦ (1 : ℝ)) ᵥ* W) ⬝ᵥ φ := Matrix.dotProduct_mulVec _ _ _
      _ = 0 := by rw [← Matrix.mulVec_transpose, hW_symm.eq, hW_one, zero_dotProduct]
  rcases isEmpty_or_nonempty S₀ with hS | ⟨⟨i₀⟩⟩
  · exact Submodule.eq_of_le_of_finrank_eq hle (by
      have : Subsingleton (S₀ → ℝ) := inferInstance; simp [Module.finrank_zero_of_subsingleton])
  have hker_eq : LinearMap.ker W.mulVecLin = Submodule.span ℝ {fun _ : S₀ ↦ (1 : ℝ)} := by
    ext x; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    change W *ᵥ x = 0 ↔ ∃ c : ℝ, c • (fun _ : S₀ ↦ (1 : ℝ)) = x
    refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ by rw [← hc, Matrix.mulVec_smul, hW_one, smul_zero]⟩
    obtain ⟨c, rfl⟩ := Matrix.eq_smul_of_mulVec_eq_zero W hW_nonneg hW_conn
      (fun _ ↦ 1) x (fun _ ↦ zero_lt_one) hW_one hx; exact ⟨c, rfl⟩
  have hfinrank_ker_W : Module.finrank ℝ (LinearMap.ker W.mulVecLin) = 1 := by
    rw [hker_eq, finrank_span_singleton fun h0 ↦ one_ne_zero (congrFun h0 i₀)]
  have hσ_surj : Function.Surjective (sumCoordsLinearMap (S₀ := S₀)) := fun r ↦ by
    classical exact ⟨Pi.single i₀ r, by change ∑ i, Pi.single i₀ r i = r; simp⟩
  have hfinrank_range_σ :
      Module.finrank ℝ (LinearMap.range (sumCoordsLinearMap (S₀ := S₀))) = 1 := by
    rw [LinearMap.range_eq_top.mpr hσ_surj, finrank_top, Module.finrank_self]
  have hrn_W := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
  have hrn_σ := LinearMap.finrank_range_add_finrank_ker (sumCoordsLinearMap (S₀ := S₀))
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

include hm hA hnonneg hconn hAm in
/-- **Vanishing of vertical self-intersection characterizes constant potentials** on a connected
positive-entry graph. -/
theorem curveDelignePairing_inr_self_eq_zero_iff_exists_eq_const (d u : S₀ → ℝ) :
    curveDelignePairing m A d ![LinearMap.inr ℝ ℝ _ u, LinearMap.inr ℝ ℝ _ u] = 0 ↔
      ∃ c : ℝ, u = fun _ ↦ c := by
  rw [curveDelignePairing_inr_eq_dotProduct]
  refine (Matrix.dotProduct_mulVec_eq_zero_iff_of_mulVec_eq_zero
    (isSymm_curveConductanceMatrix m hA)
    (fun _ _ hij ↦ curveConductanceMatrix_nonneg_of_ne (fun k ↦ (hm k).le) hnonneg hij)
    (curveConductanceMatrix_reflTransGen hm hconn) (fun _ ↦ zero_lt_one)
    (curveConductanceMatrix_mulVec_one hAm) u).trans ?_; simp [funext_iff]

include hm hA hnonneg hconn hAm in
/-- **Calabi uniqueness (`List.TFAE`)**: equivalence of `c₁(d, φ) = c₁(d, ψ)`,
`B_d(ι (φ - ψ), ι (φ - ψ)) = 0`, and `∃ c : ℝ, φ - ψ = fun _ ↦ c`. -/
theorem chambertLoirDensity_eq_tfae (d φ ψ : S₀ → ℝ) :
    List.TFAE [chambertLoirDensity m A d φ = chambertLoirDensity m A d ψ,
      curveDelignePairing m A d ![LinearMap.inr ℝ ℝ _ (φ - ψ), LinearMap.inr ℝ ℝ _ (φ - ψ)] = 0,
      ∃ c : ℝ, φ - ψ = fun _ ↦ c] := by
  tfae_have 1 → 2 := fun h ↦ by
    have hsub : curveConductanceMatrix m A *ᵥ (φ - ψ) = 0 := by
      rw [← chambertLoirDensity_sub_chambertLoirDensity m A d φ ψ, h, sub_self]
    rw [curveDelignePairing_inr_eq_dotProduct, hsub, dotProduct_zero]
  tfae_have 2 → 3 :=
    (curveDelignePairing_inr_self_eq_zero_iff_exists_eq_const hm hA hnonneg hconn hAm d (φ - ψ)).mp
  tfae_have 3 → 1 := by
    rintro ⟨c, hc⟩
    have hφ : φ = ψ + fun _ ↦ c := funext fun i ↦ by
      have hi := congrFun hc i; simp only [Pi.sub_apply] at hi; simp only [Pi.add_apply]; linarith
    rw [hφ, chambertLoirDensity_add_const hAm]
  tfae_finish

include hm hA hnonneg hconn hAm in
/-- Pairwise equivalence `(a) ↔ (b)` of Calabi uniqueness. -/
theorem chambertLoirDensity_eq_iff_curveDelignePairing_eq_zero (d φ ψ : S₀ → ℝ) :
    chambertLoirDensity m A d φ = chambertLoirDensity m A d ψ ↔
      curveDelignePairing m A d ![LinearMap.inr ℝ ℝ _ (φ - ψ), LinearMap.inr ℝ ℝ _ (φ - ψ)] = 0 :=
  (chambertLoirDensity_eq_tfae hm hA hnonneg hconn hAm d φ ψ).out 1 2

include hm hA hnonneg hconn hAm in
/-- Pairwise equivalence `(a) ↔ (c)` of Calabi uniqueness. -/
theorem chambertLoirDensity_eq_iff_exists_sub_eq_const (d φ ψ : S₀ → ℝ) :
    chambertLoirDensity m A d φ = chambertLoirDensity m A d ψ ↔ ∃ c : ℝ, φ - ψ = fun _ ↦ c :=
  (chambertLoirDensity_eq_tfae hm hA hnonneg hconn hAm d φ ψ).out 1 3

include hm hA hnonneg hconn hAm in
/-- Pairwise equivalence `(b) ↔ (c)` of Calabi uniqueness. -/
theorem curveDelignePairing_inr_sub_eq_zero_iff_exists_eq_const (d φ ψ : S₀ → ℝ) :
    curveDelignePairing m A d ![LinearMap.inr ℝ ℝ _ (φ - ψ), LinearMap.inr ℝ ℝ _ (φ - ψ)] = 0 ↔
      ∃ c : ℝ, φ - ψ = fun _ ↦ c :=
  (chambertLoirDensity_eq_tfae hm hA hnonneg hconn hAm d φ ψ).out 2 3

include hm hA hnonneg hconn hAm in
/-- **Subharmonic Liouville theorem**: if `0 ≤ ∑ j, m i * m j * A i j * φ j` for all `i ∈ S₀`, then
`φ` is constant on `S₀`. -/
theorem exists_eq_const_of_mulVec_nonneg {φ : S₀ → ℝ}
    (hsub : ∀ i : S₀, 0 ≤ ∑ j : S₀, m i * m j * A i j * φ j) : ∃ c : ℝ, φ = fun _ ↦ c := by
  have hsum : ∑ i : S₀, chambertLoirDensity m A 0 φ i = 0 := by
    simpa using sum_chambertLoirDensity hA hAm 0 φ
  have hall0 : chambertLoirDensity m A 0 φ = chambertLoirDensity m A 0 0 := funext fun i ↦ by
    rw [chambertLoirDensity_zero, Pi.zero_apply]
    exact (sum_eq_zero_iff_of_nonneg fun j _ ↦ by simpa [chambertLoirDensity_apply] using hsub j).mp
      hsum i (mem_univ i)
  obtain ⟨c, hc⟩ :=
    (chambertLoirDensity_eq_iff_exists_sub_eq_const hm hA hnonneg hconn hAm 0 φ 0).mp hall0
  exact ⟨c, by simpa using hc⟩

omit hA in
include hm hnonneg hconn hAm in
/-- **Subharmonic boundary comparison principle**: for any nonempty `K ⊆ S₀`, if
`c₁(d, ψ) i ≤ c₁(d, φ) i` for all `i ∉ K` and `φ i ≤ ψ i` for all `i ∈ K`, then `φ ≤ ψ` on `S₀`. -/
theorem le_of_chambertLoirDensity_le_off_boundary
    (d : S₀ → ℝ) {K : Set S₀} (hK : K.Nonempty) {φ ψ : S₀ → ℝ}
    (hcurv : ∀ i, i ∉ K → chambertLoirDensity m A d ψ i ≤ chambertLoirDensity m A d φ i)
    (hbdy : ∀ i, i ∈ K → φ i ≤ ψ i) : ∀ i : S₀, φ i ≤ ψ i := by
  classical
  obtain ⟨k₀, hk₀⟩ := hK
  let u : S₀ → ℝ := φ - ψ
  obtain ⟨iₘ, -, hiₘ⟩ := exists_max_image univ u ⟨k₀, mem_univ k₀⟩
  have hu_le (j : S₀) : u j ≤ u iₘ := hiₘ j (mem_univ j)
  by_cases hM : u iₘ ≤ 0
  · exact fun i ↦ sub_nonpos.mp ((hu_le i).trans hM)
  · push Not at hM
    have hdiff (i : S₀) : chambertLoirDensity m A d φ i - chambertLoirDensity m A d ψ i =
        ∑ j ∈ univ.erase i, m i * m j * A i j * (u j - u i) := by
      rw [chambertLoirDensity_eq_add_sum_erase hAm d φ i,
        chambertLoirDensity_eq_add_sum_erase hAm d ψ i]
      simp only [add_sub_add_left_eq_sub, ← sum_sub_distrib, u, Pi.sub_apply]
      exact sum_congr rfl fun _ _ ↦ by ring
    have hadj : ∀ {a b : S₀}, u a = u iₘ → (a ≠ b ∧ 0 < A a b) → u b = u iₘ := by
      intro a b hua hab
      have haK : a ∉ K := fun ha ↦ by have hle0 : u a ≤ 0 := sub_nonpos.mpr (hbdy a ha); linarith
      have hge0 : 0 ≤ ∑ j ∈ univ.erase a, m a * m j * A a j * (u j - u a) := by
        rw [← hdiff a]; exact sub_nonneg.mpr (hcurv a haK)
      have htnp : ∀ j ∈ univ.erase a, m a * m j * A a j * (u j - u a) ≤ 0 := fun j hj ↦
        mul_nonpos_of_nonneg_of_nonpos
          (curveConductanceMatrix_nonneg_of_ne (fun k ↦ (hm k).le) hnonneg
            (ne_of_mem_erase hj).symm) (sub_nonpos.mpr (hua ▸ hu_le j))
      have hterm_b := (sum_eq_zero_iff_of_nonpos htnp).mp (le_antisymm (sum_nonpos htnp) hge0) b
        (mem_erase.mpr ⟨hab.1.symm, mem_univ b⟩)
      have hsub0 := (mul_eq_zero.mp hterm_b).resolve_left
        (mul_pos (mul_pos (hm a) (hm b)) hab.2).ne'; linarith
    have hpath : ∀ z : S₀,
        Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < A i j) iₘ z → u z = u iₘ := by
      intro z hz; induction hz with | refl => rfl | tail _ hbc ih => exact hadj ih hbc
    have hk₀_eq : u k₀ = u iₘ := hpath k₀ (hconn iₘ k₀)
    have hk₀_le : u k₀ ≤ 0 := sub_nonpos.mpr (hbdy k₀ hk₀); linarith

include hm hA hnonneg hconn hAm in
/-- **Discrete Nonarchimedean Calabi–Yau Theorem (solvability criterion)**:
`(∃ φ : S₀ → ℝ, c₁(d, φ) = ν) ↔ ∑ i, ν i = ∑ i, d i`. -/
theorem exists_chambertLoirDensity_eq_iff (d ν : S₀ → ℝ) :
    (∃ φ : S₀ → ℝ, chambertLoirDensity m A d φ = ν) ↔ ∑ i : S₀, ν i = ∑ i : S₀, d i := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ sum_chambertLoirDensity hA hAm d φ, fun hmass ↦ ?_⟩
  have hmem : ν - d ∈ LinearMap.ker (sumCoordsLinearMap (S₀ := S₀)) := by
    rw [LinearMap.mem_ker]; change ∑ i, (ν i - d i) = 0; rw [sum_sub_distrib, hmass, sub_self]
  rw [← range_curveConductanceMatrix_eq_ker_sum hm hA hnonneg hconn hAm] at hmem
  obtain ⟨φ, hφ⟩ := hmem; refine ⟨φ, ?_⟩; rw [chambertLoirDensity_eq_add_mulVec]
  change d + (curveConductanceMatrix m A).mulVecLin φ = ν; rw [hφ, add_sub_cancel]

include hm hA hnonneg hconn hAm in
/-- **Discrete Nonarchimedean Calabi–Yau Theorem (basepoint-normalized unique existence)**: when
`∑ i, ν i = ∑ i, d i`, there exists a unique `φ : S₀ → ℝ` with `c₁(d, φ) = ν` and `φ i₀ = 0`. -/
theorem existsUnique_chambertLoirDensity_eq_and_apply_eq_zero (d : S₀ → ℝ) (i₀ : S₀) {ν : S₀ → ℝ}
    (hmass : ∑ i : S₀, ν i = ∑ i : S₀, d i) :
    ∃! φ : S₀ → ℝ, chambertLoirDensity m A d φ = ν ∧ φ i₀ = 0 := by
  obtain ⟨φ₀, hφ₀⟩ := (exists_chambertLoirDensity_eq_iff hm hA hnonneg hconn hAm d ν).mpr hmass
  refine ⟨φ₀ + fun _ ↦ -φ₀ i₀, ⟨by rw [chambertLoirDensity_add_const hAm, hφ₀], by simp⟩, ?_⟩
  rintro ψ ⟨hψ, hψ₀⟩
  obtain ⟨c, hc⟩ := (chambertLoirDensity_eq_iff_exists_sub_eq_const hm hA hnonneg hconn hAm d ψ
    (φ₀ + fun _ ↦ -φ₀ i₀)).mp (by rw [chambertLoirDensity_add_const hAm, hψ, hφ₀])
  have hc0 : c = 0 := by
    have hi₀ := congrFun hc i₀; simp only [Pi.sub_apply, Pi.add_apply, hψ₀] at hi₀; linarith
  funext i; have hi := congrFun hc i; simp only [Pi.sub_apply, hc0] at hi; linarith
end ConnectedConfig
end CalabiYau

/-! ### 4. Specialization to Abstract Numerical Types (`TauCeti.NumericalType`) -/

section NumericalTypeSpecialization
variable (T : TauCeti.NumericalType)

/-- Real multiplicity vector `i ↦ (T.multiplicity i : ℝ)` of `T`. -/
abbrev numericalTypeMultiplicityReal : T.Component → ℝ := fun i ↦ (T.multiplicity i : ℝ)

/-- Real intersection matrix `T.intersection.map Int.cast` of `T`. -/
abbrev numericalTypeIntersectionReal : Matrix T.Component T.Component ℝ :=
  T.intersection.map (Int.cast : ℤ → ℝ)

local notation3 "mT" => numericalTypeMultiplicityReal T
local notation3 "AT" => numericalTypeIntersectionReal T

private lemma numericalType_pos (i : T.Component) : (0 : ℝ) < mT i :=
  Nat.cast_pos.mpr (T.multiplicity i).pos

private lemma numericalType_offDiag {i j : T.Component} (hij : i ≠ j) : 0 ≤ AT i j :=
  Int.cast_nonneg_iff.mpr (T.offDiagonal_nonneg i j hij)

private lemma numericalType_mulVec : AT *ᵥ mT = 0 := by
  funext i; simpa [Matrix.mulVec, dotProduct] using
    congrArg (Int.cast : ℤ → ℝ) (congrFun T.intersection_mulVec_multiplicity i)

private lemma numericalType_conn (i j : T.Component) :
    Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < AT a b) i j := by
  simpa only [Matrix.map_apply, Int.cast_pos] using T.connected i j

/-- Stokes vertical flatness for a `TauCeti.NumericalType`. -/
theorem isStokesFlat_numericalType (d : T.Component → ℝ) :
    IsStokesFlat (curveDelignePairing mT AT d) (LinearMap.inr ℝ ℝ _) (fun _ ↦ (1 : ℝ)) :=
  isStokesFlat_curveDelignePairing (T.intersection_isSymm.map _) (numericalType_mulVec T) d

/-- Total-mass conservation of `chambertLoirDensity` on a `TauCeti.NumericalType`. -/
theorem sum_chambertLoirDensity_numericalType (d φ : T.Component → ℝ) :
    ∑ i, chambertLoirDensity mT AT d φ i = ∑ i, d i :=
  sum_chambertLoirDensity (T.intersection_isSymm.map _) (numericalType_mulVec T) d φ

/-- Semipositivity of the vertical Dirichlet energy on a `TauCeti.NumericalType`. -/
theorem neg_curveDelignePairing_numericalType_nonneg (d φ : T.Component → ℝ) :
    0 ≤ -curveDelignePairing mT AT d ![LinearMap.inr ℝ ℝ _ φ, LinearMap.inr ℝ ℝ _ φ] :=
  neg_curveDelignePairing_inr_self_nonneg (T.intersection_isSymm.map _) (numericalType_mulVec T)
    (fun i ↦ (numericalType_pos T i).le) (fun _ _ ↦ numericalType_offDiag T) d φ

/-- Calabi uniqueness (`List.TFAE`) on a `TauCeti.NumericalType`. -/
theorem chambertLoirDensity_numericalType_eq_tfae (d φ ψ : T.Component → ℝ) :
    List.TFAE [chambertLoirDensity mT AT d φ = chambertLoirDensity mT AT d ψ,
      curveDelignePairing mT AT d ![LinearMap.inr ℝ ℝ _ (φ - ψ), LinearMap.inr ℝ ℝ _ (φ - ψ)] = 0,
      ∃ c : ℝ, φ - ψ = fun _ ↦ c] :=
  chambertLoirDensity_eq_tfae (numericalType_pos T) (T.intersection_isSymm.map _)
    (fun _ _ ↦ numericalType_offDiag T) (numericalType_conn T) (numericalType_mulVec T) d φ ψ

/-- Subharmonic Liouville constancy on a `TauCeti.NumericalType`. -/
theorem exists_eq_const_of_numericalType_nonneg {φ : T.Component → ℝ}
    (hsub : ∀ i, 0 ≤ ∑ j, (T.multiplicity i : ℝ) * (T.multiplicity j : ℝ) *
      (T.intersection i j : ℝ) * φ j) : ∃ c : ℝ, φ = fun _ ↦ c :=
  exists_eq_const_of_mulVec_nonneg (numericalType_pos T) (T.intersection_isSymm.map _)
    (fun _ _ ↦ numericalType_offDiag T) (numericalType_conn T) (numericalType_mulVec T)
    (fun i ↦ by simpa using hsub i)

/-- Subharmonic boundary comparison principle on a `TauCeti.NumericalType`. -/
theorem le_of_chambertLoirDensity_numericalType_le_off_boundary
    (d : T.Component → ℝ) {K : Set T.Component} (hK : K.Nonempty) {φ ψ : T.Component → ℝ}
    (hcurv : ∀ i, i ∉ K → chambertLoirDensity mT AT d ψ i ≤ chambertLoirDensity mT AT d φ i)
    (hbdy : ∀ i, i ∈ K → φ i ≤ ψ i) : ∀ i, φ i ≤ ψ i :=
  le_of_chambertLoirDensity_le_off_boundary (numericalType_pos T)
    (fun _ _ ↦ numericalType_offDiag T) (numericalType_conn T) (numericalType_mulVec T) d hK
    hcurv hbdy

/-- Discrete Nonarchimedean Calabi–Yau solvability criterion on a `TauCeti.NumericalType`. -/
theorem exists_chambertLoirDensity_numericalType_eq_iff (d ν : T.Component → ℝ) :
    (∃ φ, chambertLoirDensity mT AT d φ = ν) ↔ ∑ i, ν i = ∑ i, d i :=
  exists_chambertLoirDensity_eq_iff (numericalType_pos T) (T.intersection_isSymm.map _)
    (fun _ _ ↦ numericalType_offDiag T) (numericalType_conn T) (numericalType_mulVec T) d ν

/-- Basepoint-normalized unique Calabi–Yau existence on a `TauCeti.NumericalType`. -/
theorem existsUnique_chambertLoirDensity_numericalType_eq
    (d : T.Component → ℝ) (i₀ : T.Component) {ν : T.Component → ℝ}
    (hmass : ∑ i : T.Component, ν i = ∑ i : T.Component, d i) :
    ∃! φ, chambertLoirDensity mT AT d φ = ν ∧ φ i₀ = 0 :=
  existsUnique_chambertLoirDensity_eq_and_apply_eq_zero (numericalType_pos T)
    (T.intersection_isSymm.map _) (fun _ _ ↦ numericalType_offDiag T) (numericalType_conn T)
    (numericalType_mulVec T) d i₀ hmass
end NumericalTypeSpecialization

/-! ### 5. Domain-Authentic `[Nontrivial]` Witnesses on `Fin 2` -/

section NontrivialWitnesses
/-- Standard two-component transverse intersection matrix `[[-1, 1], [1, -1]]` on `Fin 2`. -/
def twoComponentIntersectionMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), 1], ![1, -1]]

/-- Explicit definition of `AlgebraicGeometry.twoComponentIntersectionMatrix`. -/
theorem twoComponentIntersectionMatrix_def :
    twoComponentIntersectionMatrix = Matrix.of ![![(-1 : ℝ), 1], ![1, -1]] := rfl

/-- The `(0, 0)` self-intersection entry of `twoComponentIntersectionMatrix` is `-1`. -/
@[simp, grind =] theorem twoComponentIntersectionMatrix_zero_zero :
    twoComponentIntersectionMatrix 0 0 = -1 := rfl

/-- The `(0, 1)` transverse intersection entry of `twoComponentIntersectionMatrix` is `1`. -/
@[simp, grind =] theorem twoComponentIntersectionMatrix_zero_one :
    twoComponentIntersectionMatrix 0 1 = 1 := rfl

/-- The `(1, 0)` transverse intersection entry of `twoComponentIntersectionMatrix` is `1`. -/
@[simp, grind =] theorem twoComponentIntersectionMatrix_one_zero :
    twoComponentIntersectionMatrix 1 0 = 1 := rfl

/-- The `(1, 1)` self-intersection entry of `twoComponentIntersectionMatrix` is `-1`. -/
@[simp, grind =] theorem twoComponentIntersectionMatrix_one_one :
    twoComponentIntersectionMatrix 1 1 = -1 := rfl

private lemma isSymm_twoComponentIntersectionMatrix : twoComponentIntersectionMatrix.IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl

private lemma offDiag_nonneg_twoComponentIntersectionMatrix {i j : Fin 2} (hij : i ≠ j) :
    0 ≤ twoComponentIntersectionMatrix i j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num

private lemma connected_twoComponentIntersectionMatrix (i j : Fin 2) :
    Relation.ReflTransGen
      (fun a b : Fin 2 ↦ a ≠ b ∧ 0 < twoComponentIntersectionMatrix a b) i j := by
  rcases eq_or_ne i j with rfl | hij
  · exact .refl
  · refine .single ⟨hij, ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num

private lemma mulVec_one_twoComponentIntersectionMatrix :
    twoComponentIntersectionMatrix *ᵥ ![1, 1] = 0 := by
  funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Positive `[Nontrivial]` witness for `IsModelSemipositive` on `Fin 2`. -/
theorem isModelSemipositive_fin_two_witness :
    IsModelSemipositive ![1, 1] twoComponentIntersectionMatrix ![2, 0] ![1, 0] ∧
      chambertLoirDensity ![1, 1] twoComponentIntersectionMatrix ![2, 0] ![1, 0] = ![1, 1] := by
  refine ⟨fun i ↦ ?_, funext fun i ↦ ?_⟩
  · fin_cases i <;> simp [chambertLoirDensity_apply, Fin.sum_univ_two]
  · fin_cases i
    · simp [chambertLoirDensity_apply, Fin.sum_univ_two]; norm_num
    · simp [chambertLoirDensity_apply, Fin.sum_univ_two]

/-- Negative `[Nontrivial]` witness for `IsModelSemipositive` on `Fin 2`. -/
theorem not_isModelSemipositive_fin_two_witness :
    ¬ IsModelSemipositive ![1, 1] twoComponentIntersectionMatrix ![2, 0] ![3, 0] := by
  rw [isModelSemipositive_iff]; push Not
  exact ⟨0, by simp [chambertLoirDensity_apply, Fin.sum_univ_two]; norm_num⟩

/-- Explicit `[Nontrivial]` Calabi–Yau solution witness on `Fin 2`: `φ = ![0, -1]` uniquely solves
`c₁(![2, 0], φ) = ![1, 1]` with `φ 0 = 0`, and `-B_d(ι φ, ι φ) = 1`. -/
theorem calabiYau_fin_two_witness :
    (∃! φ : Fin 2 → ℝ,
      chambertLoirDensity ![1, 1] twoComponentIntersectionMatrix ![2, 0] φ = ![1, 1] ∧ φ 0 = 0) ∧
      chambertLoirDensity ![1, 1] twoComponentIntersectionMatrix ![2, 0] ![0, -1] = ![1, 1] ∧
      -curveDelignePairing ![1, 1] twoComponentIntersectionMatrix ![2, 0]
          ![LinearMap.inr ℝ ℝ _ ![0, -1], LinearMap.inr ℝ ℝ _ ![0, -1]] = 1 := by
  refine ⟨existsUnique_chambertLoirDensity_eq_and_apply_eq_zero
      (fun i ↦ by fin_cases i <;> norm_num) isSymm_twoComponentIntersectionMatrix
      (fun _ _ hij ↦ offDiag_nonneg_twoComponentIntersectionMatrix hij)
      connected_twoComponentIntersectionMatrix mulVec_one_twoComponentIntersectionMatrix ![2, 0] 0
      (by simp [Fin.sum_univ_two]; norm_num),
    funext fun i ↦ ?_, by simp [curveDelignePairing_apply, Fin.sum_univ_two]⟩
  fin_cases i
  · simp [chambertLoirDensity_apply, Fin.sum_univ_two]; norm_num
  · simp [chambertLoirDensity_apply, Fin.sum_univ_two]
end NontrivialWitnesses
end AlgebraicGeometry

/-! ### 6. Specialization to Proper Regular Curve Models (`X ⟶ Spec R`) -/

noncomputable section CurveModelScheme
open CategoryTheory AlgebraicGeometry IsLocalRing Order
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace AlgebraicGeometry.Scheme.Hom
section DegreeVector
variable {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsIntegral X] [IsNoetherian X]

/-- Finite subtype of codimension-one points of the special fiber of `toBase : X ⟶ Spec (.of R)`. -/
abbrev SpecialFiberComponent (hη : toBase (genericPoint X) ≠ closedPoint R) : Type u :=
  (toBase.finite_setOf_base_eq_closedPoint
    (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset

/-- Real multiplicity vector `j ↦ (toBase.specialFiberMultiplicity π j : ℝ)` on `X_s`. -/
abbrev specialFiberMultiplicityReal (hη : toBase (genericPoint X) ≠ closedPoint R) (π : R) :
    toBase.SpecialFiberComponent hη → ℝ := fun j ↦ (toBase.specialFiberMultiplicity π j : ℝ)

/-- The **multiplicity-weighted special-fiber degree vector** `d_i = m_i (L · C_i)_κ` of `L`. -/
def specialFiberDegreeVector (hη : toBase (genericPoint X) ≠ closedPoint R) (π : R)
    (L : LineBundleClass X) : toBase.SpecialFiberComponent hη → ℝ := fun i ↦
  let := subschemeOverResidueField (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
    ((Set.Finite.mem_toFinset _).mp i.2))
  (toBase.specialFiberMultiplicity π i : ℝ) * (LineBundleClass.intersectionNumber (ResidueField R)
    (vanishingIdeal ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subschemeι
    L : ℝ)

/-- Explicit definition of `AlgebraicGeometry.Scheme.Hom.specialFiberDegreeVector`. -/
theorem specialFiberDegreeVector_def (hη : toBase (genericPoint X) ≠ closedPoint R) (π : R)
    (L : LineBundleClass X) :
    toBase.specialFiberDegreeVector hη π L = fun i : toBase.SpecialFiberComponent hη ↦
      let := subschemeOverResidueField (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
        ((Set.Finite.mem_toFinset _).mp i.2))
      (toBase.specialFiberMultiplicity π i : ℝ) *
        (LineBundleClass.intersectionNumber (ResidueField R) (vanishingIdeal
          ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subschemeι L : ℝ) := rfl

/-- Pointwise evaluation of `specialFiberDegreeVector` at a special-fiber component `i`. -/
@[simp, grind =]
theorem specialFiberDegreeVector_apply (hη : toBase (genericPoint X) ≠ closedPoint R) (π : R)
    (L : LineBundleClass X) (i : toBase.SpecialFiberComponent hη) :
    toBase.specialFiberDegreeVector hη π L i =
      let := subschemeOverResidueField (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
        ((Set.Finite.mem_toFinset _).mp i.2))
      (toBase.specialFiberMultiplicity π i : ℝ) *
        (LineBundleClass.intersectionNumber (ResidueField R) (vanishingIdeal
          ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subschemeι L : ℝ) := rfl

/-- The trivial line bundle class `1` has vanishing `specialFiberDegreeVector`. -/
@[simp, grind =]
theorem specialFiberDegreeVector_one (hη : toBase (genericPoint X) ≠ closedPoint R) (π : R) :
    toBase.specialFiberDegreeVector hη π 1 = 0 := by
  funext i; rw [specialFiberDegreeVector_apply]
  let := subschemeOverResidueField (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
    ((Set.Finite.mem_toFinset _).mp i.2)); simp
end DegreeVector

section PureSpecialFiber
variable {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsIntegral X] [IsNoetherian X]
  [TauCeti.AlgebraicGeometry.IsRegular X]

/-- Real special-fiber intersection matrix `(toBase.specialFiberIntersectionMatrix hX hη)` over
`ℝ`. -/
abbrev specialFiberIntersectionReal (hX : ∀ x : X, coheight x ≤ 2)
    (hη : toBase (genericPoint X) ≠ closedPoint R) :
    Matrix (toBase.SpecialFiberComponent hη) (toBase.SpecialFiberComponent hη) ℝ :=
  (toBase.specialFiberIntersectionMatrix hX hη).map (Int.cast : ℤ → ℝ)

/-- **Pure Monge–Ampère representation on a regular curve model** for `L : LineBundleClass X`. -/
theorem pureMongeAmpere_specialFiber_apply (hX : ∀ x : X, coheight x ≤ 2)
    (hη : toBase (genericPoint X) ≠ closedPoint R) (π : R) (L : LineBundleClass X)
    (φ f : toBase.SpecialFiberComponent hη → ℝ) :
    pureMongeAmpere (curveDelignePairing (toBase.specialFiberMultiplicityReal hη π)
        (toBase.specialFiberIntersectionReal hX hη) (toBase.specialFiberDegreeVector hη π L))
        (LinearMap.inr ℝ ℝ _) (1, 0) φ f =
      ∑ i, f i * chambertLoirDensity (toBase.specialFiberMultiplicityReal hη π)
        (toBase.specialFiberIntersectionReal hX hη) (toBase.specialFiberDegreeVector hη π L) φ i :=
  pureMongeAmpere_curveDelignePairing_apply _ _ _ φ f
end PureSpecialFiber

section RegularCurveModel
variable {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsIntegral X] [IsNoetherian X]
  [TauCeti.AlgebraicGeometry.IsRegular X] [IsProper toBase] [Flat toBase]
  (hX : ∀ x : X, coheight x ≤ 2) (hη : toBase (genericPoint X) ≠ closedPoint R)
  (h₀ : ∀ (η : CodimensionOnePoint X) (hc : toBase η = closedPoint R),
    let := subschemeOverResidueField
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hc)
    FiniteDimensional (ResidueField R) (Cohomology (InvertibleSheaf.trivial
      (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme).obj 0))
  (h₁ : ∀ (η : CodimensionOnePoint X) (hc : toBase η = closedPoint R),
    let := subschemeOverResidueField
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hc)
    FiniteDimensional (ResidueField R) (Cohomology (InvertibleSheaf.trivial
      (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme).obj 1))
  {π : R} (hπ : maximalIdeal R = Ideal.span {π}) (hreg : IsSMulRegular R π)

local notation3 "S₀X" => toBase.SpecialFiberComponent hη
local notation3 "mX" => toBase.specialFiberMultiplicityReal hη π
local notation3 "AX" => toBase.specialFiberIntersectionReal hX hη
local notation3 "dX" => toBase.specialFiberDegreeVector hη π

omit [TauCeti.AlgebraicGeometry.IsRegular X] [IsProper toBase] [Flat toBase] in
include hπ in
private lemma specialFiber_pos (j : S₀X) : (0 : ℝ) < mX j :=
  Nat.cast_pos.mpr (toBase.specialFiberMultiplicity_pos hη (hπ ▸ Ideal.mem_span_singleton_self π)
    (toBase.ne_zero_of_base_ne_closedPoint hη hπ) j ((Set.Finite.mem_toFinset _).mp j.2))

section WithSpecialFiberHypotheses
include hX h₀ h₁ hπ hreg

private lemma specialFiber_mulVec : AX *ᵥ mX = 0 := by
  funext i; simpa [Matrix.mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℝ) (congrFun
    (toBase.specialFiberIntersectionMatrix_mulVec_specialFiberMultiplicity hX hη h₀ h₁ hπ hreg) i)

omit hπ hreg [Flat toBase] in
private lemma specialFiber_nonneg {i j : S₀X} (hij : i ≠ j) : 0 ≤ AX i j :=
  Int.cast_nonneg_iff.mpr (toBase.specialFiberIntersectionMatrix_nonneg_of_ne hX hη h₀ h₁ hij)

omit hπ hreg [Flat toBase] in
private lemma specialFiber_conn (hconn : _root_.IsPreconnected (toBase ⁻¹' {closedPoint R}))
    (i j : S₀X) : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < AX a b) i j := by
  simpa only [Matrix.map_apply, Int.cast_pos] using
    toBase.specialFiberIntersectionMatrix_reflTransGen hX hη h₀ h₁ hconn i j

/-- **Stokes vertical flatness on a proper regular curve model** for `L : LineBundleClass X`. -/
theorem isStokesFlat_specialFiber (L : LineBundleClass X) :
    IsStokesFlat (curveDelignePairing mX AX (dX L)) (LinearMap.inr ℝ ℝ _) (fun _ ↦ (1 : ℝ)) :=
  isStokesFlat_curveDelignePairing ((toBase.specialFiberIntersectionMatrix_isSymm hX hη h₀ h₁).map
    _) (toBase.specialFiber_mulVec hX hη h₀ h₁ hπ hreg) (dX L)

/-- **Off-diagonal difference formula on a proper regular curve model** for `L`. -/
theorem chambertLoirDensity_specialFiber_eq_add_sum_erase [DecidableEq S₀X] (L : LineBundleClass X)
    (φ : S₀X → ℝ) (i : S₀X) :
    chambertLoirDensity mX AX (dX L) φ i = dX L i + ∑ j ∈ univ.erase i,
      (toBase.specialFiberMultiplicity π i : ℝ) * (toBase.specialFiberMultiplicity π j : ℝ) *
        (toBase.specialFiberIntersectionMatrix hX hη i j : ℝ) * (φ j - φ i) :=
  chambertLoirDensity_eq_add_sum_erase (toBase.specialFiber_mulVec hX hη h₀ h₁ hπ hreg) (dX L) φ i

/-- **Constant-shift invariance on a proper regular curve model** for `L : LineBundleClass X`. -/
theorem chambertLoirDensity_specialFiber_add_const (L : LineBundleClass X) (φ : S₀X → ℝ) (c : ℝ) :
    chambertLoirDensity mX AX (dX L) (φ + fun _ ↦ c) = chambertLoirDensity mX AX (dX L) φ :=
  chambertLoirDensity_add_const (toBase.specialFiber_mulVec hX hη h₀ h₁ hπ hreg) (dX L) φ c

/-- **Total-mass conservation on a proper regular curve model** for `L : LineBundleClass X`. -/
theorem sum_chambertLoirDensity_specialFiber (L : LineBundleClass X) (φ : S₀X → ℝ) :
    ∑ i, chambertLoirDensity mX AX (dX L) φ i = ∑ i, dX L i :=
  sum_chambertLoirDensity ((toBase.specialFiberIntersectionMatrix_isSymm hX hη h₀ h₁).map _)
    (toBase.specialFiber_mulVec hX hη h₀ h₁ hπ hreg) (dX L) φ

/-- **Total Chambert–Loir measure of the special fiber** for a model-semipositive potential `φ`. -/
theorem chambertLoirMeasure_specialFiber_univ [MeasurableSpace S₀X] (L : LineBundleClass X)
    {φ : S₀X → ℝ} (hφ : IsModelSemipositive mX AX (dX L) φ) :
    chambertLoirMeasure mX AX (dX L) φ Set.univ = ENNReal.ofReal (∑ i, dX L i) :=
  chambertLoirMeasure_univ_of_isModelSemipositive
    ((toBase.specialFiberIntersectionMatrix_isSymm hX hη h₀ h₁).map _)
    (toBase.specialFiber_mulVec hX hη h₀ h₁ hπ hreg) hφ

/-- **Arithmetic Dirichlet energy formula on a proper regular curve model** for `L`. -/
theorem neg_curveDelignePairing_specialFiber_eq_half_sum (L : LineBundleClass X) (φ ψ : S₀X → ℝ) :
    -curveDelignePairing mX AX (dX L) ![LinearMap.inr ℝ ℝ _ φ, LinearMap.inr ℝ ℝ _ ψ] =
      (1 / 2 : ℝ) * ∑ i : S₀X, ∑ j : S₀X,
        (toBase.specialFiberMultiplicity π i : ℝ) * (toBase.specialFiberMultiplicity π j : ℝ) *
          (toBase.specialFiberIntersectionMatrix hX hη i j : ℝ) * (φ i - φ j) * (ψ i - ψ j) :=
  neg_curveDelignePairing_inr_eq_half_sum
    ((toBase.specialFiberIntersectionMatrix_isSymm hX hη h₀ h₁).map _)
    (toBase.specialFiber_mulVec hX hη h₀ h₁ hπ hreg) (dX L) φ ψ

/-- **Semipositivity of vertical Dirichlet energy on a proper regular curve model** for `L`. -/
theorem neg_curveDelignePairing_specialFiber_nonneg (L : LineBundleClass X) (φ : S₀X → ℝ) :
    0 ≤ -curveDelignePairing mX AX (dX L) ![LinearMap.inr ℝ ℝ _ φ, LinearMap.inr ℝ ℝ _ φ] :=
  neg_curveDelignePairing_inr_self_nonneg
    ((toBase.specialFiberIntersectionMatrix_isSymm hX hη h₀ h₁).map _)
    (toBase.specialFiber_mulVec hX hη h₀ h₁ hπ hreg)
    (fun j ↦ (toBase.specialFiber_pos hη hπ j).le)
    (fun _ _ ↦ toBase.specialFiber_nonneg hX hη h₀ h₁) (dX L) φ

section ConnectedSpecialFiber
variable (hconn : _root_.IsPreconnected (toBase ⁻¹' {closedPoint R}))
include hconn

/-- **Calabi uniqueness (`List.TFAE`) on a proper regular curve model with connected `X_s`**. -/
theorem chambertLoirDensity_specialFiber_eq_tfae (d φ ψ : S₀X → ℝ) :
    List.TFAE [chambertLoirDensity mX AX d φ = chambertLoirDensity mX AX d ψ,
      curveDelignePairing mX AX d ![LinearMap.inr ℝ ℝ _ (φ - ψ), LinearMap.inr ℝ ℝ _ (φ - ψ)] = 0,
      ∃ c : ℝ, φ - ψ = fun _ ↦ c] :=
  chambertLoirDensity_eq_tfae (toBase.specialFiber_pos hη hπ)
    ((toBase.specialFiberIntersectionMatrix_isSymm hX hη h₀ h₁).map _)
    (fun _ _ ↦ toBase.specialFiber_nonneg hX hη h₀ h₁) (toBase.specialFiber_conn hX hη h₀ h₁ hconn)
    (toBase.specialFiber_mulVec hX hη h₀ h₁ hπ hreg) d φ ψ

/-- **Subharmonic Liouville theorem on a proper regular curve model with connected `X_s`**. -/
theorem exists_eq_const_of_specialFiber_nonneg {φ : S₀X → ℝ}
    (hsub : ∀ i : S₀X, 0 ≤ ∑ j : S₀X,
      (toBase.specialFiberMultiplicity π i : ℝ) * (toBase.specialFiberMultiplicity π j : ℝ) *
        (toBase.specialFiberIntersectionMatrix hX hη i j : ℝ) * φ j) : ∃ c : ℝ, φ = fun _ ↦ c :=
  exists_eq_const_of_mulVec_nonneg (toBase.specialFiber_pos hη hπ)
    ((toBase.specialFiberIntersectionMatrix_isSymm hX hη h₀ h₁).map _)
    (fun _ _ ↦ toBase.specialFiber_nonneg hX hη h₀ h₁) (toBase.specialFiber_conn hX hη h₀ h₁ hconn)
    (toBase.specialFiber_mulVec hX hη h₀ h₁ hπ hreg) (fun i ↦ by simpa using hsub i)

/-- **Subharmonic boundary comparison principle on a proper regular curve model with connected
special fiber**. -/
theorem le_of_chambertLoirDensity_specialFiber_le_off_boundary (d : S₀X → ℝ)
    {K : Set S₀X} (hK : K.Nonempty) {φ ψ : S₀X → ℝ}
    (hcurv : ∀ i, i ∉ K → chambertLoirDensity mX AX d ψ i ≤ chambertLoirDensity mX AX d φ i)
    (hbdy : ∀ i, i ∈ K → φ i ≤ ψ i) : ∀ i, φ i ≤ ψ i :=
  le_of_chambertLoirDensity_le_off_boundary (toBase.specialFiber_pos hη hπ)
    (fun _ _ ↦ toBase.specialFiber_nonneg hX hη h₀ h₁) (toBase.specialFiber_conn hX hη h₀ h₁ hconn)
    (toBase.specialFiber_mulVec hX hη h₀ h₁ hπ hreg) d hK hcurv hbdy

/-- **Discrete Nonarchimedean Calabi–Yau solvability criterion on a proper regular curve model with
connected special fiber**. -/
theorem exists_chambertLoirDensity_specialFiber_eq_iff (d ν : S₀X → ℝ) :
    (∃ φ, chambertLoirDensity mX AX d φ = ν) ↔ ∑ i, ν i = ∑ i, d i :=
  exists_chambertLoirDensity_eq_iff (toBase.specialFiber_pos hη hπ)
    ((toBase.specialFiberIntersectionMatrix_isSymm hX hη h₀ h₁).map _)
    (fun _ _ ↦ toBase.specialFiber_nonneg hX hη h₀ h₁) (toBase.specialFiber_conn hX hη h₀ h₁ hconn)
    (toBase.specialFiber_mulVec hX hη h₀ h₁ hπ hreg) d ν

/-- **Basepoint-normalized unique Calabi–Yau existence on a proper regular curve model with
connected special fiber**. -/
theorem existsUnique_chambertLoirDensity_specialFiber_eq (d : S₀X → ℝ) (i₀ : S₀X) {ν : S₀X → ℝ}
    (hmass : ∑ i, ν i = ∑ i, d i) : ∃! φ, chambertLoirDensity mX AX d φ = ν ∧ φ i₀ = 0 :=
  existsUnique_chambertLoirDensity_eq_and_apply_eq_zero (toBase.specialFiber_pos hη hπ)
    ((toBase.specialFiberIntersectionMatrix_isSymm hX hη h₀ h₁).map _)
    (fun _ _ ↦ toBase.specialFiber_nonneg hX hη h₀ h₁) (toBase.specialFiber_conn hX hη h₀ h₁ hconn)
    (toBase.specialFiber_mulVec hX hη h₀ h₁ hπ hreg) d i₀ hmass
end ConnectedSpecialFiber
end WithSpecialFiberHypotheses
end RegularCurveModel
end AlgebraicGeometry.Scheme.Hom
end CurveModelScheme
