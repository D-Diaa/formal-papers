/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.BourgainSpace.PeriodicSobolev
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Euclidean Anisotropic Four-Wave Kinetic Theory: Brackets, Resonance, Pullback, and Collision

Foundational definitions, algebraic identities, measure-theoretic hyperplane pullback formulas,
and mild solution predicates for the $d$-dimensional Euclidean and anisotropic four-wave kinetic
equation with dispersion relation $\omega(k) = \sum_{j=1}^d \beta_j k_j^2$.

## Main declarations

* **Orthant and vector Japanese bracket**: `WaveKinetic.posOrthant`, `WaveKinetic.vecJapBracket`,
  `WaveKinetic.one_le_vecJapBracket`, `WaveKinetic.vecJapBracket_add_le`,
  `WaveKinetic.coord_abs_le_vecJapBracket`, `WaveKinetic.vecJapBracket_finOne`.
* **Anisotropic form and four-wave resonance**: `WaveKinetic.anisoInner`,
  `WaveKinetic.anisoNormSq`, `WaveKinetic.wkeResonance`,
  `WaveKinetic.wkeResonance_eq_two_mul_anisoInner`, `WaveKinetic.wkeResonance_shift`.
* **Wick support triples and coefficient**: `WaveKinetic.IsNonresonantTriple`,
  `WaveKinetic.wickNonlinearCoeff`, `WaveKinetic.wickNonlinearCoeff_ne_zero_iff`,
  `WaveKinetic.wkeResonance_eq_zero_of_not_isNonresonantTriple`.
* **Hyperplane pullback, Euclidean WKE collision, and mild solutions**:
  `WaveKinetic.hyperplaneInsert`, `WaveKinetic.hyperplaneSliceIntegral`,
  `WaveKinetic.hyperplaneSliceIntegral_eq`, `WaveKinetic.resHyperplaneIntegral`,
  `WaveKinetic.resHyperplaneIntegral_eq_slice`, `WaveKinetic.resHyperplaneIntegral_smul`,
  `WaveKinetic.resHyperplaneIntegral_linear`, `WaveKinetic.resDeltaIntegral`,
  `WaveKinetic.integral_comp_linear_eq`, `WaveKinetic.integral_comp_anisoInner_eq`,
  `WaveKinetic.wkeCollisionIntegrand`, `WaveKinetic.wkeCollisionEuclid`,
  `WaveKinetic.IsEuclidWKESolution`, `WaveKinetic.isEuclidWKESolution_zero`,
  `WaveKinetic.isEuclidWKESolution_const`, `WaveKinetic.resHyperplaneIntegral_finTwo_gaussian`.
-/

public section

noncomputable section

namespace WaveKinetic

open Filter MeasureTheory Set Topology

/-! ### 1. Positive Orthant and Vector Japanese Bracket -/

section Bracket

/-- The strictly positive orthant $\{\beta \in \mathbb{R}^d : \beta_j > 0 \text{ for all } j\}$. -/
def posOrthant (d : ℕ) : Set (Fin d → ℝ) := {β | ∀ j, 0 < β j}

theorem posOrthant_def (d : ℕ) : posOrthant d = {β | ∀ j, 0 < β j} := by rfl

@[simp]
theorem mem_posOrthant_iff {d : ℕ} {β : Fin d → ℝ} :
    β ∈ posOrthant d ↔ ∀ j, 0 < β j := by rfl

/-- The positive orthant `posOrthant d` is always nonempty. -/
theorem posOrthant_nonempty (d : ℕ) : (posOrthant d).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

/-- The vector Japanese bracket $\langle k \rangle = \sqrt{1 + \sum_{j=1}^d k_j^2}$ on
$\mathbb{R}^d$. -/
def vecJapBracket {d : ℕ} (k : Fin d → ℝ) : ℝ :=
  Real.sqrt (1 + ∑ j : Fin d, k j ^ 2)

theorem vecJapBracket_def {d : ℕ} :
    (vecJapBracket (d := d)) = fun k ↦ Real.sqrt (1 + ∑ j : Fin d, k j ^ 2) := by rfl

@[simp]
theorem vecJapBracket_apply {d : ℕ} (k : Fin d → ℝ) :
    vecJapBracket k = Real.sqrt (1 + ∑ j : Fin d, k j ^ 2) := by rfl

private lemma one_add_sum_sq_nonneg {d : ℕ} (k : Fin d → ℝ) :
    0 ≤ 1 + ∑ j : Fin d, k j ^ 2 :=
  add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Lower bound `1 ≤ vecJapBracket k`. -/
theorem one_le_vecJapBracket {d : ℕ} (k : Fin d → ℝ) : 1 ≤ vecJapBracket k := by
  rw [vecJapBracket_apply, Real.le_sqrt zero_le_one (one_add_sum_sq_nonneg k)]
  have hsum : 0 ≤ ∑ j : Fin d, k j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Strict positivity `0 < vecJapBracket k`. -/
theorem vecJapBracket_pos {d : ℕ} (k : Fin d → ℝ) : 0 < vecJapBracket k :=
  zero_lt_one.trans_le (one_le_vecJapBracket k)

/-- Nonnegativity `0 ≤ vecJapBracket k`. -/
theorem vecJapBracket_nonneg {d : ℕ} (k : Fin d → ℝ) : 0 ≤ vecJapBracket k :=
  (vecJapBracket_pos k).le

/-- Exact square `vecJapBracket k ^ 2 = 1 + ∑ j, k j ^ 2`. -/
theorem vecJapBracket_sq {d : ℕ} (k : Fin d → ℝ) :
    vecJapBracket k ^ 2 = 1 + ∑ j : Fin d, k j ^ 2 :=
  Real.sq_sqrt (one_add_sum_sq_nonneg k)

/-- Value at zero: `vecJapBracket 0 = 1`. -/
theorem vecJapBracket_zero (d : ℕ) : vecJapBracket (0 : Fin d → ℝ) = 1 := by
  simp [vecJapBracket_apply]

/-- Reflection invariance: `vecJapBracket (-k) = vecJapBracket k`. -/
theorem vecJapBracket_neg {d : ℕ} (k : Fin d → ℝ) : vecJapBracket (-k) = vecJapBracket k := by
  simp [vecJapBracket_apply]

/-- Coordinate bound `|k j| ≤ vecJapBracket k` for every `j : Fin d`. -/
theorem coord_abs_le_vecJapBracket {d : ℕ} (k : Fin d → ℝ) (j : Fin d) :
    |k j| ≤ vecJapBracket k := by
  rw [← Real.sqrt_sq_eq_abs, vecJapBracket_apply]
  refine Real.sqrt_le_sqrt ?_
  have hle : k j ^ 2 ≤ ∑ i : Fin d, k i ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (k i)) (Finset.mem_univ j)
  linarith

/-- Continuity of `vecJapBracket`. -/
theorem continuous_vecJapBracket (d : ℕ) :
    Continuous (vecJapBracket : (Fin d → ℝ) → ℝ) := by
  rw [vecJapBracket_def]
  fun_prop

/-- Borel measurability of `vecJapBracket`. -/
theorem measurable_vecJapBracket (d : ℕ) :
    Measurable (vecJapBracket : (Fin d → ℝ) → ℝ) :=
  (continuous_vecJapBracket d).measurable

/-- Submultiplicativity:
$\langle x + y \rangle \le \sqrt{2}\, \langle x \rangle \langle y \rangle$. -/
theorem vecJapBracket_add_le {d : ℕ} (x y : Fin d → ℝ) :
    vecJapBracket (x + y) ≤ Real.sqrt 2 * vecJapBracket x * vecJapBracket y := by
  refine (pow_le_pow_iff_left₀ (vecJapBracket_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (vecJapBracket_nonneg x))
      (vecJapBracket_nonneg y))
    two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), vecJapBracket_sq, vecJapBracket_sq,
    vecJapBracket_sq]
  have hsum : ∑ j : Fin d, (x + y) j ^ 2 ≤
      2 * ∑ j : Fin d, x j ^ 2 + 2 * ∑ j : Fin d, y j ^ 2 := by
    calc ∑ j : Fin d, (x + y) j ^ 2
        ≤ ∑ j : Fin d, (2 * x j ^ 2 + 2 * y j ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Pi.add_apply]
          nlinarith [sq_nonneg (x j - y j)]
      _ = 2 * ∑ j : Fin d, x j ^ 2 + 2 * ∑ j : Fin d, y j ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  set Sx : ℝ := ∑ j : Fin d, x j ^ 2
  set Sy : ℝ := ∑ j : Fin d, y j ^ 2
  have hx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hy : 0 ≤ Sy := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod : 0 ≤ 2 * Sx * Sy := mul_nonneg (mul_nonneg (by norm_num) hx) hy
  linarith

/-- In dimension $d = 1$, `vecJapBracket` agrees with `MeasureTheory.japBracket`. -/
theorem vecJapBracket_finOne (x : ℝ) :
    vecJapBracket (fun _ : Fin 1 ↦ x) = MeasureTheory.japBracket x := by
  simp [vecJapBracket_apply, MeasureTheory.japBracket_apply]

end Bracket

/-! ### 2. Anisotropic Quadratic Form and Four-Wave Resonance Factor -/

section AnisotropicForm

/-- The anisotropic weighted inner product
$\langle x, y \rangle_\beta = \sum_{j=1}^d \beta_j x_j y_j$. -/
def anisoInner {d : ℕ} (β x y : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, β j * x j * y j

theorem anisoInner_def {d : ℕ} (β : Fin d → ℝ) :
    anisoInner β = fun x y ↦ ∑ j : Fin d, β j * x j * y j := by rfl

@[simp]
theorem anisoInner_apply {d : ℕ} (β x y : Fin d → ℝ) :
    anisoInner β x y = ∑ j : Fin d, β j * x j * y j := by rfl

/-- The anisotropic quadratic form $\|x\|_\beta^2 = \langle x, x \rangle_\beta$. -/
def anisoNormSq {d : ℕ} (β x : Fin d → ℝ) : ℝ :=
  anisoInner β x x

theorem anisoNormSq_def {d : ℕ} (β : Fin d → ℝ) :
    anisoNormSq β = fun x ↦ anisoInner β x x := by rfl

@[simp]
theorem anisoNormSq_apply {d : ℕ} (β x : Fin d → ℝ) :
    anisoNormSq β x = anisoInner β x x := by rfl

/-- Symmetry of `anisoInner`. -/
theorem anisoInner_comm {d : ℕ} (β x y : Fin d → ℝ) :
    anisoInner β x y = anisoInner β y x := by
  simp only [anisoInner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Left additivity of `anisoInner`. -/
theorem anisoInner_add_left {d : ℕ} (β x₁ x₂ y : Fin d → ℝ) :
    anisoInner β (x₁ + x₂) y = anisoInner β x₁ y + anisoInner β x₂ y := by
  simp only [anisoInner_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Right additivity of `anisoInner`. -/
theorem anisoInner_add_right {d : ℕ} (β x y₁ y₂ : Fin d → ℝ) :
    anisoInner β x (y₁ + y₂) = anisoInner β x y₁ + anisoInner β x y₂ := by
  rw [anisoInner_comm, anisoInner_add_left, anisoInner_comm β y₁ x, anisoInner_comm β y₂ x]

/-- Left subtraction of `anisoInner`. -/
theorem anisoInner_sub_left {d : ℕ} (β x₁ x₂ y : Fin d → ℝ) :
    anisoInner β (x₁ - x₂) y = anisoInner β x₁ y - anisoInner β x₂ y := by
  simp only [anisoInner_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Right subtraction of `anisoInner`. -/
theorem anisoInner_sub_right {d : ℕ} (β x y₁ y₂ : Fin d → ℝ) :
    anisoInner β x (y₁ - y₂) = anisoInner β x y₁ - anisoInner β x y₂ := by
  rw [anisoInner_comm, anisoInner_sub_left, anisoInner_comm β y₁ x, anisoInner_comm β y₂ x]

/-- Left scalar homogeneity of `anisoInner`. -/
theorem anisoInner_smul_left {d : ℕ} (β : Fin d → ℝ) (c : ℝ) (x y : Fin d → ℝ) :
    anisoInner β (c • x) y = c * anisoInner β x y := by
  simp only [anisoInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Right scalar homogeneity of `anisoInner`. -/
theorem anisoInner_smul_right {d : ℕ} (β : Fin d → ℝ) (c : ℝ) (x y : Fin d → ℝ) :
    anisoInner β x (c • y) = c * anisoInner β x y := by
  rw [anisoInner_comm, anisoInner_smul_left, anisoInner_comm]

/-- Left zero identity for `anisoInner`. -/
theorem anisoInner_zero_left {d : ℕ} (β y : Fin d → ℝ) :
    anisoInner β 0 y = 0 := by
  simp

/-- Right zero identity for `anisoInner`. -/
theorem anisoInner_zero_right {d : ℕ} (β x : Fin d → ℝ) :
    anisoInner β x 0 = 0 := by
  simp

/-- Left negation identity for `anisoInner`. -/
theorem anisoInner_neg_left {d : ℕ} (β x y : Fin d → ℝ) :
    anisoInner β (-x) y = -anisoInner β x y := by
  simp [anisoInner_apply]

/-- Right negation identity for `anisoInner`. -/
theorem anisoInner_neg_right {d : ℕ} (β x y : Fin d → ℝ) :
    anisoInner β x (-y) = -anisoInner β x y := by
  simp [anisoInner_apply]

/-- Nonnegativity of `anisoNormSq` whenever `β` has nonnegative coordinates. -/
theorem anisoNormSq_nonneg {d : ℕ} {β : Fin d → ℝ} (hβ : ∀ j, 0 ≤ β j) (x : Fin d → ℝ) :
    0 ≤ anisoNormSq β x := by
  rw [anisoNormSq_apply, anisoInner_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [mul_assoc]
  exact mul_nonneg (hβ j) (mul_self_nonneg (x j))

/-- Positive-definiteness of `anisoNormSq` whenever `β ∈ posOrthant d`. -/
theorem anisoNormSq_eq_zero_iff {d : ℕ} {β : Fin d → ℝ} (hβ : ∀ j, 0 < β j) {x : Fin d → ℝ} :
    anisoNormSq β x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ by subst hx; simp⟩
  rw [anisoNormSq_apply, anisoInner_apply] at h
  have hterm : ∀ j ∈ Finset.univ, β j * x j * x j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
      rw [mul_assoc]; exact mul_nonneg (hβ j).le (mul_self_nonneg (x j))).mp h
  ext j
  have hj := hterm j (Finset.mem_univ j)
  rw [mul_assoc] at hj
  rcases mul_eq_zero.mp hj with hβj | hxj
  · exact absurd hβj (hβ j).ne'
  · exact mul_self_eq_zero.mp hxj

/-- Identity `anisoInner β x x = anisoNormSq β x`. -/
theorem anisoInner_self {d : ℕ} (β x : Fin d → ℝ) :
    anisoInner β x x = anisoNormSq β x := by rfl

/-- Joint continuity of `anisoInner β` in `(x, y)`. -/
theorem continuous_anisoInner {d : ℕ} (β : Fin d → ℝ) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ anisoInner β p.1 p.2) := by
  simp only [anisoInner_apply]
  fun_prop

/-- Joint continuity of `anisoInner` in `(β, x, y)`. -/
theorem continuous_anisoInner_triple (d : ℕ) :
    Continuous
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) ↦ anisoInner p.1 p.2.1 p.2.2) := by
  simp only [anisoInner_apply]
  fun_prop

/-- Borel measurability of `anisoInner β` in `(x, y)`. -/
theorem measurable_anisoInner {d : ℕ} (β : Fin d → ℝ) :
    Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ anisoInner β p.1 p.2) :=
  (continuous_anisoInner β).measurable

/-- The four-wave resonance factor
$\Omega_\beta(k_1, k_2, k_3, k) =
\|k_1\|_\beta^2 - \|k_2\|_\beta^2 + \|k_3\|_\beta^2 - \|k\|_\beta^2$. -/
def wkeResonance {d : ℕ} (β k₁ k₂ k₃ k : Fin d → ℝ) : ℝ :=
  anisoNormSq β k₁ - anisoNormSq β k₂ + anisoNormSq β k₃ - anisoNormSq β k

theorem wkeResonance_def {d : ℕ} (β : Fin d → ℝ) :
    wkeResonance β = fun k₁ k₂ k₃ k ↦
      anisoNormSq β k₁ - anisoNormSq β k₂ + anisoNormSq β k₃ - anisoNormSq β k := by rfl

@[simp]
theorem wkeResonance_apply {d : ℕ} (β k₁ k₂ k₃ k : Fin d → ℝ) :
    wkeResonance β k₁ k₂ k₃ k =
      anisoNormSq β k₁ - anisoNormSq β k₂ + anisoNormSq β k₃ - anisoNormSq β k := by rfl

/-- Shifted four-wave resonance factorization:
$\Omega_\beta(k + x, k + x - y, k - y, k) = 2 \langle x, y \rangle_\beta$. -/
theorem wkeResonance_shift {d : ℕ} (β k x y : Fin d → ℝ) :
    wkeResonance β (k + x) (k + x - y) (k - y) k = 2 * anisoInner β x y := by
  simp only [wkeResonance_apply, anisoNormSq_apply, anisoInner_apply, Pi.add_apply, Pi.sub_apply,
    Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Four-wave resonance factorization under the momentum relation $k_1 - k_2 + k_3 = k$:
$\Omega_\beta(k_1, k_2, k_3, k) = 2 \langle k_1 - k, k - k_3 \rangle_\beta$. -/
theorem wkeResonance_eq_two_mul_anisoInner {d : ℕ} (β : Fin d → ℝ)
    {k₁ k₂ k₃ k : Fin d → ℝ} (hk : k₁ - k₂ + k₃ = k) :
    wkeResonance β k₁ k₂ k₃ k = 2 * anisoInner β (k₁ - k) (k - k₃) := by
  have hk₁ : k + (k₁ - k) = k₁ := by ext j; simp
  have hk₃ : k - (k - k₃) = k₃ := by ext j; simp
  have hk₂ : k + (k₁ - k) - (k - k₃) = k₂ := by
    ext j
    have hkj := congr_fun hk j
    simp only [Pi.add_apply, Pi.sub_apply] at hkj ⊢
    linarith
  rw [← wkeResonance_shift β k (k₁ - k) (k - k₃), hk₂, hk₁, hk₃]

end AnisotropicForm

/-! ### 3. Non-Resonant Triples and Wick-Ordered Cubic Coefficient -/

section WickCoefficient

/-- A frequency triple `(k₁, k₂, k₃)` is non-degenerate in the Wick-ordered cubic nonlinearity if
either `k₂ ≠ k₁ ∧ k₂ ≠ k₃` or all three frequencies coincide `k₁ = k₂ ∧ k₂ = k₃`. -/
def IsNonresonantTriple {α : Type*} (k₁ k₂ k₃ : α) : Prop :=
  (k₂ ≠ k₁ ∧ k₂ ≠ k₃) ∨ (k₁ = k₂ ∧ k₂ = k₃)

theorem isNonresonantTriple_def {α : Type*} :
    (IsNonresonantTriple : α → α → α → Prop) =
      fun k₁ k₂ k₃ ↦ (k₂ ≠ k₁ ∧ k₂ ≠ k₃) ∨ (k₁ = k₂ ∧ k₂ = k₃) := by rfl

@[simp]
theorem isNonresonantTriple_iff {α : Type*} (k₁ k₂ k₃ : α) :
    IsNonresonantTriple k₁ k₂ k₃ ↔ (k₂ ≠ k₁ ∧ k₂ ≠ k₃) ∨ (k₁ = k₂ ∧ k₂ = k₃) := by rfl

/-- Sign weight of a frequency triple in the Wick-ordered cubic nonlinearity:
`1` when `k₂ ≠ k₁ ∧ k₂ ≠ k₃`, `-1` when `k₁ = k₂ ∧ k₂ = k₃`, and `0` otherwise. -/
def wickNonlinearCoeff {α : Type*} [DecidableEq α] (k₁ k₂ k₃ : α) : ℝ :=
  if k₂ ≠ k₁ ∧ k₂ ≠ k₃ then 1 else if k₁ = k₂ ∧ k₂ = k₃ then -1 else 0

theorem wickNonlinearCoeff_def {α : Type*} [DecidableEq α] :
    (wickNonlinearCoeff : α → α → α → ℝ) =
      fun k₁ k₂ k₃ ↦
        if k₂ ≠ k₁ ∧ k₂ ≠ k₃ then 1 else if k₁ = k₂ ∧ k₂ = k₃ then -1 else 0 := by rfl

@[simp]
theorem wickNonlinearCoeff_apply {α : Type*} [DecidableEq α] (k₁ k₂ k₃ : α) :
    wickNonlinearCoeff k₁ k₂ k₃ =
      if k₂ ≠ k₁ ∧ k₂ ≠ k₃ then 1 else if k₁ = k₂ ∧ k₂ = k₃ then -1 else 0 := by rfl

/-- Off-diagonal value `wickNonlinearCoeff k₁ k₂ k₃ = 1` when `k₂ ≠ k₁` and `k₂ ≠ k₃`. -/
theorem wickNonlinearCoeff_eq_one {α : Type*} [DecidableEq α] {k₁ k₂ k₃ : α}
    (h₁ : k₂ ≠ k₁) (h₃ : k₂ ≠ k₃) : wickNonlinearCoeff k₁ k₂ k₃ = 1 := by
  simp [wickNonlinearCoeff_apply, h₁, h₃]

/-- Diagonal value `wickNonlinearCoeff k₁ k₂ k₃ = -1` when `k₁ = k₂` and `k₂ = k₃`. -/
theorem wickNonlinearCoeff_eq_neg_one {α : Type*} [DecidableEq α] {k₁ k₂ k₃ : α}
    (h₁ : k₁ = k₂) (h₃ : k₂ = k₃) : wickNonlinearCoeff k₁ k₂ k₃ = -1 := by
  simp [wickNonlinearCoeff_apply, h₁, h₃]

/-- Paired-degenerate vanishing: `wickNonlinearCoeff k₁ k₂ k₃ = 0` when
`¬ IsNonresonantTriple k₁ k₂ k₃`. -/
theorem wickNonlinearCoeff_eq_zero {α : Type*} [DecidableEq α] {k₁ k₂ k₃ : α}
    (h : ¬ IsNonresonantTriple k₁ k₂ k₃) : wickNonlinearCoeff k₁ k₂ k₃ = 0 := by
  simp only [isNonresonantTriple_iff, not_or] at h
  simp [wickNonlinearCoeff_apply, h.1, h.2]

/-- Support characterization: `wickNonlinearCoeff k₁ k₂ k₃ ≠ 0 ↔ IsNonresonantTriple k₁ k₂ k₃`. -/
theorem wickNonlinearCoeff_ne_zero_iff {α : Type*} [DecidableEq α] (k₁ k₂ k₃ : α) :
    wickNonlinearCoeff k₁ k₂ k₃ ≠ 0 ↔ IsNonresonantTriple k₁ k₂ k₃ := by
  rw [wickNonlinearCoeff_apply, isNonresonantTriple_iff]
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp [h₂]
  · simp [h₁, h₂]

/-- Uniform bound `|wickNonlinearCoeff k₁ k₂ k₃| ≤ 1`. -/
theorem abs_wickNonlinearCoeff_le_one {α : Type*} [DecidableEq α] (k₁ k₂ k₃ : α) :
    |wickNonlinearCoeff k₁ k₂ k₃| ≤ 1 := by
  rw [wickNonlinearCoeff_apply]
  split_ifs <;> norm_num

/-- Whenever `k₁ - k₂ + k₃ = k` and `¬ IsNonresonantTriple k₁ k₂ k₃`, the four-wave resonance
factor vanishes identically: `wkeResonance β k₁ k₂ k₃ k = 0`. -/
theorem wkeResonance_eq_zero_of_not_isNonresonantTriple {d : ℕ} (β : Fin d → ℝ)
    {k₁ k₂ k₃ k : Fin d → ℝ} (hk : k₁ - k₂ + k₃ = k)
    (hnr : ¬ IsNonresonantTriple k₁ k₂ k₃) :
    wkeResonance β k₁ k₂ k₃ k = 0 := by
  simp only [isNonresonantTriple_iff, not_or, not_and_or, not_ne_iff] at hnr
  rw [wkeResonance_eq_two_mul_anisoInner β hk]
  rcases hnr.1 with rfl | rfl
  · have : k - k₃ = 0 := by
      have : k = k₃ := by rw [← hk]; abel
      rw [this, sub_self]
    rw [this, anisoInner_zero_right, mul_zero]
  · have : k₁ - k = 0 := by
      have : k = k₁ := by rw [← hk]; abel
      rw [this, sub_self]
    rw [this, anisoInner_zero_left, mul_zero]

end WickCoefficient

/-! ### 4. Resonant Hyperplane Pullback Integral and Euclidean WKE Collision Operator -/

section HyperplanePullback

/-- Given a normal vector `v : Fin d → ℝ`, coordinate index `j : Fin d`, level `u : ℝ`, and
tangential coordinates `y' : {i : Fin d // i ≠ j} → ℝ`, solve $\langle v, y \rangle = u$ for the
$j$-th coordinate: $y_j = (u - \sum_{l \ne j} v_l y'_l) / v_j$. -/
def hyperplaneInsert {d : ℕ} (v : Fin d → ℝ) (j : Fin d) (u : ℝ)
    (y' : {i : Fin d // i ≠ j} → ℝ) : Fin d → ℝ :=
  fun i ↦ if hi : i = j then
    (u - ∑ p : {l : Fin d // l ≠ j}, v p.1 * y' p) / v j
  else y' ⟨i, hi⟩

theorem hyperplaneInsert_def {d : ℕ} (v : Fin d → ℝ) (j : Fin d) (u : ℝ) :
    hyperplaneInsert v j u = fun y' i ↦
      if hi : i = j then (u - ∑ p : {l : Fin d // l ≠ j}, v p.1 * y' p) / v j
      else y' ⟨i, hi⟩ := by rfl

@[simp]
theorem hyperplaneInsert_apply {d : ℕ} (v : Fin d → ℝ) (j : Fin d) (u : ℝ)
    (y' : {i : Fin d // i ≠ j} → ℝ) (i : Fin d) :
    hyperplaneInsert v j u y' i =
      if hi : i = j then (u - ∑ p : {l : Fin d // l ≠ j}, v p.1 * y' p) / v j
      else y' ⟨i, hi⟩ := by rfl

/-- Evaluation of `hyperplaneInsert` at the solved coordinate `j`. -/
theorem hyperplaneInsert_self {d : ℕ} (v : Fin d → ℝ) (j : Fin d) (u : ℝ)
    (y' : {i : Fin d // i ≠ j} → ℝ) :
    hyperplaneInsert v j u y' j =
      (u - ∑ p : {l : Fin d // l ≠ j}, v p.1 * y' p) / v j := by
  simp

/-- Evaluation of `hyperplaneInsert` at any coordinate `i ≠ j`. -/
theorem hyperplaneInsert_of_ne {d : ℕ} (v : Fin d → ℝ) (j : Fin d) (u : ℝ)
    (y' : {i : Fin d // i ≠ j} → ℝ) {i : Fin d} (hi : i ≠ j) :
    hyperplaneInsert v j u y' i = y' ⟨i, hi⟩ := by
  simp [hi]

/-- Whenever `v j ≠ 0`, `hyperplaneInsert v j u y'` lies on the affine hyperplane
$\sum_i v_i y_i = u$. -/
theorem sum_mul_hyperplaneInsert {d : ℕ} {v : Fin d → ℝ} {j : Fin d} (hj : v j ≠ 0)
    (u : ℝ) (y' : {i : Fin d // i ≠ j} → ℝ) :
    ∑ i : Fin d, v i * hyperplaneInsert v j u y' i = u := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hsub : ∑ i ∈ Finset.univ.erase j, v i * hyperplaneInsert v j u y' i =
      ∑ p : {l : Fin d // l ≠ j}, v p.1 * y' p := by
    refine Finset.sum_bij (fun i hi ↦ (⟨i, (Finset.mem_erase.mp hi).1⟩ : {l : Fin d // l ≠ j}))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun p _ ↦ ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩, rfl⟩) (fun i hi ↦ ?_)
    rw [hyperplaneInsert_of_ne v j u y' (Finset.mem_erase.mp hi).1]
  rw [hsub, hyperplaneInsert_self, mul_div_cancel₀ _ hj, sub_add_cancel]

/-- Continuity of `hyperplaneInsert v j u`. -/
theorem continuous_hyperplaneInsert {d : ℕ} (v : Fin d → ℝ) (j : Fin d) (u : ℝ) :
    Continuous (hyperplaneInsert v j u) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = j
  · subst hi; simp only [hyperplaneInsert_self]; fun_prop
  · simp only [hyperplaneInsert_apply, hi, ↓reduceDIte]
    exact continuous_apply (⟨i, hi⟩ : {l : Fin d // l ≠ j})

/-- Measurability of `hyperplaneInsert v j u`. -/
theorem measurable_hyperplaneInsert {d : ℕ} (v : Fin d → ℝ) (j : Fin d) (u : ℝ) :
    Measurable (hyperplaneInsert v j u) :=
  (continuous_hyperplaneInsert v j u).measurable

/-- Scaling invariance of `hyperplaneInsert` when `c ≠ 0`. -/
theorem hyperplaneInsert_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (v : Fin d → ℝ) (j : Fin d)
    (u : ℝ) (y' : {i : Fin d // i ≠ j} → ℝ) :
    hyperplaneInsert (c • v) j u y' = hyperplaneInsert v j (u / c) y' := by
  ext i
  by_cases hi : i = j
  · subst hi
    simp only [hyperplaneInsert_self, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ p : {l : Fin d // l ≠ i}, c * v p.1 * y' p =
        c * ∑ p : {l : Fin d // l ≠ i}, v p.1 * y' p := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum]; field_simp [hc]
  · simp [hyperplaneInsert_apply, hi]

/-- The $j$-coordinate slice integral representing
$\int_{\mathbb{R}^d} \delta(\langle v, y \rangle) G(y)\, dy$ for $v_j \ne 0$:
$|v_j|^{-1} \int_{\mathbb{R}^{d-1}} G(\mathrm{hyperplaneInsert}(v, j, 0, y'))\, dy'$. -/
def hyperplaneSliceIntegral {d : ℕ} (v : Fin d → ℝ) (j : Fin d)
    (G : (Fin d → ℝ) → ℝ) : ℝ :=
  |v j|⁻¹ * ∫ y' : {i : Fin d // i ≠ j} → ℝ, G (hyperplaneInsert v j 0 y')

theorem hyperplaneSliceIntegral_def {d : ℕ} (v : Fin d → ℝ) (j : Fin d) :
    hyperplaneSliceIntegral v j = fun G ↦
      |v j|⁻¹ * ∫ y' : {i : Fin d // i ≠ j} → ℝ, G (hyperplaneInsert v j 0 y') := by rfl

@[simp]
theorem hyperplaneSliceIntegral_apply {d : ℕ} (v : Fin d → ℝ) (j : Fin d)
    (G : (Fin d → ℝ) → ℝ) :
    hyperplaneSliceIntegral v j G =
      |v j|⁻¹ * ∫ y' : {i : Fin d // i ≠ j} → ℝ, G (hyperplaneInsert v j 0 y') := by rfl

section CoordinateChangeHelpers

private def singleSubtypeEquiv {ι : Type*} (x₀ : ι) (hx₀ : ∀ x : ι, x = x₀) :
    (ι → ℝ) ≃ᵐ ℝ where
  toFun f := f x₀
  invFun t _ := t
  left_inv f := by ext x; rw [hx₀ x]
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply x₀
  measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_id

private lemma volume_preserving_singleSubtype {ι : Type*} [Fintype ι] (x₀ : ι)
    (hx₀ : ∀ x : ι, x = x₀) :
    MeasurePreserving (singleSubtypeEquiv x₀ hx₀) volume volume := by
  refine ⟨(singleSubtypeEquiv x₀ hx₀).measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (singleSubtypeEquiv x₀ hx₀).measurable hs]
  have hpre : singleSubtypeEquiv x₀ hx₀ ⁻¹' s = Set.univ.pi (fun _ ↦ s) := by
    ext f; simp only [Set.mem_preimage, Set.mem_univ_pi, singleSubtypeEquiv]
    exact ⟨fun hf x ↦ by rw [hx₀ x]; exact hf, fun hf ↦ hf x₀⟩
  have huniv : (Finset.univ : Finset ι) = {x₀} := by ext x; simp [hx₀ x]
  rw [hpre, volume_pi, Measure.pi_pi, huniv, Finset.prod_singleton]

private def coordSplitEquiv (d : ℕ) (j : Fin d) :
    (Fin d → ℝ) ≃ᵐ ({i : Fin d // i ≠ j} → ℝ) × ℝ :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) (fun i ↦ i ≠ j)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (singleSubtypeEquiv (⟨j, not_not.mpr rfl⟩ : {i : Fin d // ¬ (i ≠ j)})
        fun ⟨_, hi⟩ ↦ Subtype.ext (not_not.mp hi)))

private lemma volume_preserving_coordSplitEquiv (d : ℕ) (j : Fin d) :
    MeasurePreserving (coordSplitEquiv d j) volume volume := by
  have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) (fun i ↦ i ≠ j)
  have h2 := (MeasurePreserving.id (volume : Measure ({i : Fin d // i ≠ j} → ℝ))).prod
    (volume_preserving_singleSubtype
      (⟨j, not_not.mpr rfl⟩ : {i : Fin d // ¬ (i ≠ j)})
      fun ⟨_, hi⟩ ↦ Subtype.ext (not_not.mp hi))
  rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at h2
  exact h2.comp h1

private lemma coordSplitEquiv_symm_apply {d : ℕ} (j : Fin d)
    (y' : {i : Fin d // i ≠ j} → ℝ) (t : ℝ) (i : Fin d) :
    (coordSplitEquiv d j).symm (y', t) i = if hi : i ≠ j then y' ⟨i, hi⟩ else t := by
  change (Equiv.piEquivPiSubtypeProd (fun i ↦ i ≠ j) (fun _ : Fin d ↦ ℝ)).symm
      (y', fun _ ↦ t) i = _
  rw [Equiv.piEquivPiSubtypeProd_symm_apply]

private lemma coordSplitEquiv_symm_hyperplaneInsert {d : ℕ} (v : Fin d → ℝ) (j : Fin d)
    (u : ℝ) (y' : {i : Fin d // i ≠ j} → ℝ) :
    (coordSplitEquiv d j).symm
        (y', (u - ∑ p : {l : Fin d // l ≠ j}, v p.1 * y' p) / v j) =
      hyperplaneInsert v j u y' := by
  ext i
  by_cases hi : i = j <;> simp [coordSplitEquiv_symm_apply, hyperplaneInsert_apply, hi]

private lemma sum_mul_coordSplitEquiv_symm {d : ℕ} (v : Fin d → ℝ) (j : Fin d)
    (y' : {i : Fin d // i ≠ j} → ℝ) (t : ℝ) :
    ∑ i : Fin d, v i * (coordSplitEquiv d j).symm (y', t) i =
      v j * t + ∑ p : {l : Fin d // l ≠ j}, v p.1 * y' p := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have h0 : (coordSplitEquiv d j).symm (y', t) j = t := by
    simp [coordSplitEquiv_symm_apply]
  have hsub : ∑ i ∈ Finset.univ.erase j, v i * (coordSplitEquiv d j).symm (y', t) i =
      ∑ p : {l : Fin d // l ≠ j}, v p.1 * y' p := by
    refine Finset.sum_bij (fun i hi ↦ (⟨i, (Finset.mem_erase.mp hi).1⟩ : {l : Fin d // l ≠ j}))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun p _ ↦ ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩, rfl⟩) (fun i hi ↦ ?_)
    simp [coordSplitEquiv_symm_apply, (Finset.mem_erase.mp hi).1]
  rw [h0, hsub]

private def shearEquiv {W : Type*} [MeasurableSpace W] (b : W → ℝ) (hb : Measurable b) :
    W × ℝ ≃ᵐ W × ℝ where
  toFun p := (p.1, p.2 + b p.1)
  invFun p := (p.1, p.2 - b p.1)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (hb.comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hb.comp measurable_fst))

private lemma measurePreserving_shear {W : Type*} [MeasureSpace W]
    (b : W → ℝ) (hb : Measurable b) :
    MeasurePreserving (shearEquiv b hb) volume volume := by
  refine ⟨(shearEquiv b hb).measurable, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply (shearEquiv b hb).measurable hA, Measure.volume_eq_prod W ℝ,
    Measure.prod_apply ((shearEquiv b hb).measurable hA), Measure.prod_apply hA]
  refine lintegral_congr fun w ↦ ?_
  have hslice : Prod.mk w ⁻¹' ((shearEquiv b hb) ⁻¹' A) =
      (fun t : ℝ ↦ t + b w) ⁻¹' (Prod.mk w ⁻¹' A) := by ext t; simp [shearEquiv]
  rw [hslice, measure_preimage_add_right]

private lemma integrable_shear_iff {W : Type*} [MeasureSpace W]
    (b : W → ℝ) (hb : Measurable b) (f : W × ℝ → ℝ) :
    Integrable (fun p : W × ℝ ↦ f (p.1, p.2 + b p.1)) ↔ Integrable f :=
  (measurePreserving_shear b hb).integrable_comp_emb (shearEquiv b hb).measurableEmbedding

private lemma integral_shear_eq {W : Type*} [MeasureSpace W]
    (b : W → ℝ) (hb : Measurable b) (f : W × ℝ → ℝ) :
    ∫ p : W × ℝ, f (p.1, p.2 + b p.1) = ∫ p : W × ℝ, f p :=
  (measurePreserving_shear b hb).integral_comp' f

private lemma map_volume_prod_mul (W : Type*) [MeasureSpace W]
    {a : ℝ} (ha : a ≠ 0) :
    Measure.map (fun p : W × ℝ ↦ (p.1, a * p.2)) volume =
      ENNReal.ofReal |a⁻¹| • (volume : Measure (W × ℝ)) := by
  let e : W × ℝ ≃ᵐ W × ℝ :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl W) (Homeomorph.mulLeft₀ a ha).toMeasurableEquiv
  change Measure.map e volume = _
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply e.measurable hA, smul_apply, smul_eq_mul, Measure.volume_eq_prod W ℝ,
    Measure.prod_apply (e.measurable hA), Measure.prod_apply hA]
  have hpt : ∀ w : W, volume (Prod.mk w ⁻¹' (e ⁻¹' A)) =
      ENNReal.ofReal |a⁻¹| * volume (Prod.mk w ⁻¹' A) := fun w ↦ by
    have hs : Prod.mk w ⁻¹' (e ⁻¹' A) = (fun t : ℝ ↦ a * t) ⁻¹' (Prod.mk w ⁻¹' A) := by
      ext t; rfl
    rw [hs, Real.volume_preimage_mul_left ha]
  simp_rw [hpt]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma integrable_mul_snd_iff {W : Type*} [MeasureSpace W]
    {a : ℝ} (ha : a ≠ 0) (f : W × ℝ → ℝ) :
    Integrable (fun p : W × ℝ ↦ f (p.1, a * p.2)) ↔ Integrable f := by
  let e : W × ℝ ≃ᵐ W × ℝ :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl W) (Homeomorph.mulLeft₀ a ha).toMeasurableEquiv
  have he : Measure.map e volume = ENNReal.ofReal |a⁻¹| • (volume : Measure (W × ℝ)) :=
    map_volume_prod_mul W ha
  have h1 : Integrable (f ∘ e) volume ↔ Integrable f (Measure.map e volume) :=
    e.measurableEmbedding.integrable_map_iff.symm
  rw [he, integrable_smul_measure (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero ha))).ne'
    ENNReal.ofReal_ne_top] at h1
  exact h1

private lemma integral_mul_snd_eq {W : Type*} [MeasureSpace W]
    [SigmaFinite (volume : Measure W)] {a : ℝ} (ha : a ≠ 0) (f : W × ℝ → ℝ) :
    ∫ p : W × ℝ, f (p.1, a * p.2) = |a|⁻¹ * ∫ p : W × ℝ, f p := by
  by_cases hf : Integrable f
  · have hfa := (integrable_mul_snd_iff ha f).2 hf
    rw [Measure.volume_eq_prod W ℝ] at hf hfa ⊢
    rw [integral_prod _ hfa, integral_prod _ hf]
    have hinner : ∀ w : W, ∫ t : ℝ, f (w, a * t) = |a|⁻¹ * ∫ t : ℝ, f (w, t) := fun w ↦ by
      rw [Measure.integral_comp_mul_left (fun t ↦ f (w, t)) a, smul_eq_mul, abs_inv]
    simp_rw [hinner, integral_const_mul]
  · have hfa : ¬ Integrable (fun p : W × ℝ ↦ f (p.1, a * p.2)) := by
      rwa [integrable_mul_snd_iff ha f]
    rw [integral_undef hfa, integral_undef hf, mul_zero]

private lemma integrable_shear_mul_iff {W : Type*} [MeasureSpace W]
    {a : ℝ} (ha : a ≠ 0) (b : W → ℝ) (hb : Measurable b)
    (f : W × ℝ → ℝ) :
    Integrable (fun p : W × ℝ ↦ f (p.1, a * p.2 + b p.1)) ↔ Integrable f :=
  (integrable_mul_snd_iff ha (fun p : W × ℝ ↦ f (p.1, p.2 + b p.1))).trans
    (integrable_shear_iff b hb f)

private lemma integral_shear_mul {W : Type*} [MeasureSpace W]
    [SigmaFinite (volume : Measure W)] {a : ℝ} (ha : a ≠ 0) (b : W → ℝ) (hb : Measurable b)
    (f : W × ℝ → ℝ) :
    ∫ p : W × ℝ, f (p.1, a * p.2 + b p.1) = |a|⁻¹ * ∫ p : W × ℝ, f p := by
  rw [integral_mul_snd_eq ha (fun p : W × ℝ ↦ f (p.1, p.2 + b p.1)), integral_shear_eq b hb f]

private def subIndexEquiv {d : ℕ} (i j : Fin d) :
    {p : {l : Fin d // l ≠ i} // p.1 ≠ j} ≃ {l : Fin d // l ≠ i ∧ l ≠ j} where
  toFun p := ⟨p.1.1, p.1.2, p.2⟩
  invFun l := ⟨⟨l.1, l.2.1⟩, l.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def subAndCommEquiv {d : ℕ} (i j : Fin d) :
    {l : Fin d // l ≠ i ∧ l ≠ j} ≃ {l : Fin d // l ≠ j ∧ l ≠ i} where
  toFun l := ⟨l.1, l.2.2, l.2.1⟩
  invFun l := ⟨l.1, l.2.2, l.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def subSplitEquiv {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    ({l : Fin d // l ≠ i} → ℝ) ≃ᵐ ({l : Fin d // l ≠ i ∧ l ≠ j} → ℝ) × ℝ :=
  (MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : {l : Fin d // l ≠ i} ↦ ℝ) (fun p ↦ p.1 ≠ j)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (subIndexEquiv i j))
      (singleSubtypeEquiv
        (⟨⟨j, hij.symm⟩, not_not.mpr rfl⟩ : {p : {l : Fin d // l ≠ i} // ¬ (p.1 ≠ j)})
        fun ⟨⟨_, _⟩, hp⟩ ↦ Subtype.ext (Subtype.ext (not_not.mp hp))))

private lemma volume_preserving_subSplitEquiv {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    MeasurePreserving (subSplitEquiv i j hij) volume volume := by
  have h1 := volume_preserving_piEquivPiSubtypeProd
    (fun _ : {l : Fin d // l ≠ i} ↦ ℝ) (fun p ↦ p.1 ≠ j)
  have h2 := (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (subIndexEquiv i j)).prod
    (volume_preserving_singleSubtype
      (⟨⟨j, hij.symm⟩, not_not.mpr rfl⟩ : {p : {l : Fin d // l ≠ i} // ¬ (p.1 ≠ j)})
      fun ⟨⟨_, _⟩, hp⟩ ↦ Subtype.ext (Subtype.ext (not_not.mp hp)))
  rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at h2
  exact h2.comp h1

private lemma subSplitEquiv_symm_apply {d : ℕ} (i j : Fin d) (hij : i ≠ j)
    (w : {l : Fin d // l ≠ i ∧ l ≠ j} → ℝ) (t : ℝ) (p : {l : Fin d // l ≠ i}) :
    (subSplitEquiv i j hij).symm (w, t) p =
      if hp : p.1 ≠ j then w ⟨p.1, p.2, hp⟩ else t := by
  change (Equiv.piEquivPiSubtypeProd (fun q : {l : Fin d // l ≠ i} ↦ q.1 ≠ j)
      (fun _ ↦ ℝ)).symm
      ((Equiv.piCongrLeft (fun _ ↦ ℝ) (subIndexEquiv i j)).symm w, fun _ ↦ t) p = _
  rw [Equiv.piEquivPiSubtypeProd_symm_apply]
  split_ifs with hp
  · rfl
  · rfl

private lemma hyperplaneInsert_subSplit_exchange {d : ℕ} (v : Fin d → ℝ) {i j : Fin d}
    (hij : i ≠ j) (hi : v i ≠ 0) (hj : v j ≠ 0)
    (w : {l : Fin d // l ≠ i ∧ l ≠ j} → ℝ) (s : ℝ) :
    hyperplaneInsert v i 0 ((subSplitEquiv i j hij).symm (w, (-v i / v j) * s +
        (-(∑ p : {l : Fin d // l ≠ i ∧ l ≠ j}, v p.1 * w p) / v j))) =
      hyperplaneInsert v j 0 ((subSplitEquiv j i (Ne.symm hij)).symm
        ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (subAndCommEquiv i j)) w, s)) := by
  set S : ℝ := ∑ p : {l : Fin d // l ≠ i ∧ l ≠ j}, v p.1 * w p
  set t : ℝ := (-v i / v j) * s + (-S / v j)
  set y' : {l : Fin d // l ≠ i} → ℝ := (subSplitEquiv i j hij).symm (w, t)
  set w' : {l : Fin d // l ≠ j ∧ l ≠ i} → ℝ :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (subAndCommEquiv i j)) w
  set z' : {l : Fin d // l ≠ j} → ℝ := (subSplitEquiv j i (Ne.symm hij)).symm (w', s)
  have hw' : ∀ l (hlj : l ≠ j) (hli : l ≠ i), w' ⟨l, hlj, hli⟩ = w ⟨l, hli, hlj⟩ := fun _ _ _ ↦ rfl
  have hsum_y : ∑ p : {l : Fin d // l ≠ i}, v p.1 * y' p = v j * t + S := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hij.symm⟩ : {l : Fin d // l ≠ i}))]
    have hj_term : y' ⟨j, hij.symm⟩ = t := by simp [y', subSplitEquiv_symm_apply]
    have hrest : ∑ p ∈ Finset.univ.erase (⟨j, hij.symm⟩ : {l : Fin d // l ≠ i}),
        v p.1 * y' p = S := by
      refine Finset.sum_bij (fun p hp ↦ (⟨p.1, p.2,
          fun h ↦ (Finset.mem_erase.mp hp).1 (Subtype.ext h)⟩ : {l : Fin d // l ≠ i ∧ l ≠ j}))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun q : {l : Fin d // l ≠ i ∧ l ≠ j} ↦ q.1) h))
        (fun q _ ↦ ⟨⟨q.1, q.2.1⟩, Finset.mem_erase.mpr ⟨fun h ↦ q.2.2 (congrArg Subtype.val h),
          Finset.mem_univ _⟩, rfl⟩) (fun p hp ↦ ?_)
      have hpj : p.1 ≠ j := fun h ↦ (Finset.mem_erase.mp hp).1 (Subtype.ext h)
      simp [y', subSplitEquiv_symm_apply, hpj]
    rw [hj_term, hrest]
  have hsum_z : ∑ q : {l : Fin d // l ≠ j}, v q.1 * z' q = v i * s + S := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hij⟩ : {l : Fin d // l ≠ j}))]
    have hi_term : z' ⟨i, hij⟩ = s := by simp [z', subSplitEquiv_symm_apply]
    have hrest : ∑ q ∈ Finset.univ.erase (⟨i, hij⟩ : {l : Fin d // l ≠ j}),
        v q.1 * z' q = S := by
      refine Finset.sum_bij (fun q hq ↦ (⟨q.1, fun h ↦ (Finset.mem_erase.mp hq).1 (Subtype.ext h),
          q.2⟩ : {l : Fin d // l ≠ i ∧ l ≠ j}))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun q : {l : Fin d // l ≠ i ∧ l ≠ j} ↦ q.1) h))
        (fun p _ ↦ ⟨⟨p.1, p.2.2⟩, Finset.mem_erase.mpr ⟨fun h ↦ p.2.1 (congrArg Subtype.val h),
          Finset.mem_univ _⟩, rfl⟩) (fun q hq ↦ ?_)
      have hqi : q.1 ≠ i := fun h ↦ (Finset.mem_erase.mp hq).1 (Subtype.ext h)
      simp [z', subSplitEquiv_symm_apply, hqi, hw' q.1 q.2 hqi]
    rw [hi_term, hrest]
  ext l
  by_cases hli : l = i
  · subst hli
    rw [hyperplaneInsert_self, hyperplaneInsert_of_ne _ _ _ _ hij, hsum_y]
    have hzi : z' ⟨l, hij⟩ = s := by simp [z', subSplitEquiv_symm_apply]
    rw [hzi]; simp only [t]; field_simp [hi, hj]; ring
  · by_cases hlj : l = j
    · subst hlj
      rw [hyperplaneInsert_of_ne _ _ _ _ hli, hyperplaneInsert_self, hsum_z]
      have hyj : y' ⟨l, hli⟩ = t := by simp [y', subSplitEquiv_symm_apply]
      rw [hyj]; simp only [t]; field_simp [hj]; ring
    · rw [hyperplaneInsert_of_ne _ _ _ _ hli, hyperplaneInsert_of_ne _ _ _ _ hlj]
      simp [y', z', subSplitEquiv_symm_apply, hlj, hli, hw' l hlj hli]

private lemma hyperplaneInsert_exchange_rel {d : ℕ} {v : Fin d → ℝ} {i j : Fin d}
    (hij : i ≠ j) (hi : v i ≠ 0) (hj : v j ≠ 0) (G : (Fin d → ℝ) → ℝ) :
    (Integrable (fun y' : {l : Fin d // l ≠ i} → ℝ ↦ G (hyperplaneInsert v i 0 y')) ↔
        Integrable (fun z' : {l : Fin d // l ≠ j} → ℝ ↦ G (hyperplaneInsert v j 0 z'))) ∧
      ∫ z' : {l : Fin d // l ≠ j} → ℝ, G (hyperplaneInsert v j 0 z') =
        (|v j| / |v i|) *
          ∫ y' : {l : Fin d // l ≠ i} → ℝ, G (hyperplaneInsert v i 0 y') := by
  let eSwap : (({l : Fin d // l ≠ i ∧ l ≠ j} → ℝ) × ℝ) ≃ᵐ
      (({l : Fin d // l ≠ j ∧ l ≠ i} → ℝ) × ℝ) :=
    MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (subAndCommEquiv i j))
      (MeasurableEquiv.refl ℝ)
  have hmpSwap : MeasurePreserving eSwap volume volume := by
    have h := (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (subAndCommEquiv i j)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at h
    exact h
  let b : ({l : Fin d // l ≠ i ∧ l ≠ j} → ℝ) → ℝ :=
    fun w ↦ -(∑ p : {l : Fin d // l ≠ i ∧ l ≠ j}, v p.1 * w p) / v j
  have hb : Measurable b := by
    change Measurable (fun w : {l : Fin d // l ≠ i ∧ l ≠ j} → ℝ ↦
      -(∑ p : {l : Fin d // l ≠ i ∧ l ≠ j}, v p.1 * w p) / v j)
    fun_prop
  let f : ({l : Fin d // l ≠ i ∧ l ≠ j} → ℝ) × ℝ → ℝ :=
    fun p ↦ G (hyperplaneInsert v i 0 ((subSplitEquiv i j hij).symm p))
  have h3 : (fun p : ({l : Fin d // l ≠ i ∧ l ≠ j} → ℝ) × ℝ ↦
        f (p.1, (-v i / v j) * p.2 + b p.1)) =
      fun p ↦ G (hyperplaneInsert v j 0 ((subSplitEquiv j i (Ne.symm hij)).symm (eSwap p))) := by
    ext ⟨w, s⟩; exact congrArg G (hyperplaneInsert_subSplit_exchange v hij hi hj w s)
  have hmp_i := (volume_preserving_subSplitEquiv i j hij).symm
  have hmp_j := (volume_preserving_subSplitEquiv j i (Ne.symm hij)).symm
  constructor
  · have h1 : Integrable (fun y' : {l : Fin d // l ≠ i} → ℝ ↦ G (hyperplaneInsert v i 0 y')) ↔
        Integrable f :=
      (hmp_i.integrable_comp_emb (subSplitEquiv i j hij).symm.measurableEmbedding).symm
    have h2 : Integrable f ↔
        Integrable (fun p : ({l : Fin d // l ≠ i ∧ l ≠ j} → ℝ) × ℝ ↦
          f (p.1, (-v i / v j) * p.2 + b p.1)) :=
      (integrable_shear_mul_iff (div_ne_zero (neg_ne_zero.mpr hi) hj) b hb f).symm
    have h4 : Integrable (fun p ↦
          G (hyperplaneInsert v j 0 ((subSplitEquiv j i (Ne.symm hij)).symm (eSwap p)))) ↔
        Integrable (fun q ↦
          G (hyperplaneInsert v j 0 ((subSplitEquiv j i (Ne.symm hij)).symm q))) :=
      hmpSwap.integrable_comp_emb eSwap.measurableEmbedding (g := fun q ↦
        G (hyperplaneInsert v j 0 ((subSplitEquiv j i (Ne.symm hij)).symm q)))
    have h5 : Integrable (fun q ↦
          G (hyperplaneInsert v j 0 ((subSplitEquiv j i (Ne.symm hij)).symm q))) ↔
        Integrable (fun z' : {l : Fin d // l ≠ j} → ℝ ↦ G (hyperplaneInsert v j 0 z')) :=
      hmp_j.integrable_comp_emb (subSplitEquiv j i (Ne.symm hij)).symm.measurableEmbedding
        (g := fun z' : {l : Fin d // l ≠ j} → ℝ ↦ G (hyperplaneInsert v j 0 z'))
    rw [h1, h2, h3, h4, h5]
  · have hInt_i : ∫ y' : {l : Fin d // l ≠ i} → ℝ, G (hyperplaneInsert v i 0 y') =
        ∫ p, f p := (hmp_i.integral_comp' (fun y' ↦ G (hyperplaneInsert v i 0 y'))).symm
    have hInt_j : ∫ z' : {l : Fin d // l ≠ j} → ℝ, G (hyperplaneInsert v j 0 z') =
        ∫ p : ({l : Fin d // l ≠ i ∧ l ≠ j} → ℝ) × ℝ,
          f (p.1, (-v i / v j) * p.2 + b p.1) := by
      have hA := (hmp_j.integral_comp' (fun z' ↦ G (hyperplaneInsert v j 0 z'))).symm
      have hB := (hmpSwap.integral_comp' (fun q ↦
        G (hyperplaneInsert v j 0 ((subSplitEquiv j i (Ne.symm hij)).symm q)))).symm
      rw [hA, hB, ← h3]
    rw [hInt_i, hInt_j, integral_shear_mul (div_ne_zero (neg_ne_zero.mpr hi) hj) b hb f,
      abs_div, abs_neg, inv_div]

end CoordinateChangeHelpers

/-- Slice integrability is independent of the choice of nonzero coordinate of `v`. -/
theorem integrable_hyperplaneInsert_iff {d : ℕ} {v : Fin d → ℝ} {i j : Fin d}
    (hi : v i ≠ 0) (hj : v j ≠ 0) (G : (Fin d → ℝ) → ℝ) :
    Integrable (fun y' : {l : Fin d // l ≠ i} → ℝ ↦ G (hyperplaneInsert v i 0 y')) ↔
      Integrable (fun z' : {l : Fin d // l ≠ j} → ℝ ↦ G (hyperplaneInsert v j 0 z')) := by
  by_cases hij : i = j
  · subst hij; rfl
  · exact (hyperplaneInsert_exchange_rel hij hi hj G).1

/-- Coordinate independence of `hyperplaneSliceIntegral`: whenever `v i ≠ 0`, `v j ≠ 0`, and
the `i`-slice integrand is integrable, the `i`-slice and `j`-slice integrals coincide. -/
theorem hyperplaneSliceIntegral_eq {d : ℕ} {v : Fin d → ℝ} {i j : Fin d}
    (hi : v i ≠ 0) (hj : v j ≠ 0) {G : (Fin d → ℝ) → ℝ}
    (hG : Integrable (fun y' : {l : Fin d // l ≠ i} → ℝ ↦ G (hyperplaneInsert v i 0 y'))) :
    hyperplaneSliceIntegral v i G = hyperplaneSliceIntegral v j G := by
  by_cases hij : i = j
  · subst hij; rfl
  · have _ := (hyperplaneInsert_exchange_rel hij hi hj G).1.mp hG
    simp only [hyperplaneSliceIntegral_apply]
    rw [(hyperplaneInsert_exchange_rel hij hi hj G).2]
    have hvi : |v i| ≠ 0 := abs_ne_zero.mpr hi
    have hvj : |v j| ≠ 0 := abs_ne_zero.mpr hj
    field_simp [hvi, hvj]

/-- Canonical resonant hyperplane integral
$\int_{\mathbb{R}^d} \delta(\langle v, y \rangle)\, G(y)\, dy$,
evaluated on the first nonzero coordinate of `v` via `Fin.find` and defaulting to `0` when
`v = 0`. -/
def resHyperplaneIntegral {d : ℕ} (v : Fin d → ℝ) (G : (Fin d → ℝ) → ℝ) : ℝ :=
  @dite ℝ (∃ j, v j ≠ 0) (Classical.propDecidable _)
    (fun hv ↦ hyperplaneSliceIntegral v (@Fin.find d (fun j ↦ v j ≠ 0) (Classical.decPred _) hv) G)
    (fun _ ↦ 0)

theorem resHyperplaneIntegral_def {d : ℕ} (v : Fin d → ℝ) :
    resHyperplaneIntegral v = fun G ↦
      @dite ℝ (∃ j, v j ≠ 0) (Classical.propDecidable _)
        (fun hv ↦ hyperplaneSliceIntegral v
          (@Fin.find d (fun j ↦ v j ≠ 0) (Classical.decPred _) hv) G)
        (fun _ ↦ 0) := by rfl

@[simp]
theorem resHyperplaneIntegral_apply {d : ℕ} (v : Fin d → ℝ) (G : (Fin d → ℝ) → ℝ) :
    resHyperplaneIntegral v G =
      @dite ℝ (∃ j, v j ≠ 0) (Classical.propDecidable _)
        (fun hv ↦ hyperplaneSliceIntegral v
          (@Fin.find d (fun j ↦ v j ≠ 0) (Classical.decPred _) hv) G)
        (fun _ ↦ 0) := by rfl

/-- Vanishing at `v = 0`: `resHyperplaneIntegral 0 G = 0`. -/
theorem resHyperplaneIntegral_zero {d : ℕ} (G : (Fin d → ℝ) → ℝ) :
    resHyperplaneIntegral (0 : Fin d → ℝ) G = 0 := by
  rw [resHyperplaneIntegral_apply]; simp

/-- Vanishing whenever `v = 0`: `resHyperplaneIntegral v G = 0`. -/
theorem resHyperplaneIntegral_eq_zero {d : ℕ} {v : Fin d → ℝ} (hv : v = 0)
    (G : (Fin d → ℝ) → ℝ) :
    resHyperplaneIntegral v G = 0 := by
  subst hv; exact resHyperplaneIntegral_zero G

/-- Vanishing on the zero integrand: `resHyperplaneIntegral v 0 = 0`. -/
theorem resHyperplaneIntegral_zero_right {d : ℕ} (v : Fin d → ℝ) :
    resHyperplaneIntegral v 0 = 0 := by
  rw [resHyperplaneIntegral_apply]
  split_ifs <;> simp [hyperplaneSliceIntegral_apply]

/-- Slice evaluation of `resHyperplaneIntegral` at any nonzero coordinate `j` with integrable
slice. -/
theorem resHyperplaneIntegral_eq_slice {d : ℕ} {v : Fin d → ℝ} {j : Fin d} (hj : v j ≠ 0)
    {G : (Fin d → ℝ) → ℝ}
    (hG : Integrable (fun y' : {i : Fin d // i ≠ j} → ℝ ↦ G (hyperplaneInsert v j 0 y'))) :
    resHyperplaneIntegral v G = hyperplaneSliceIntegral v j G := by
  have hv : ∃ i, v i ≠ 0 := ⟨j, hj⟩
  rw [resHyperplaneIntegral_apply, dite_eq_left_of_eq_true (eq_true hv)]
  let j₀ := @Fin.find d (fun i ↦ v i ≠ 0) (Classical.decPred _) hv
  have hj₀ : v j₀ ≠ 0 := @Fin.find_spec d (fun i ↦ v i ≠ 0) (Classical.decPred _) hv
  exact (hyperplaneSliceIntegral_eq hj hj₀ hG).symm

/-- Scaling law for `resHyperplaneIntegral`: for `c ≠ 0`,
`resHyperplaneIntegral (c • v) G = |c|⁻¹ * resHyperplaneIntegral v G`. -/
theorem resHyperplaneIntegral_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (v : Fin d → ℝ)
    (G : (Fin d → ℝ) → ℝ) :
    resHyperplaneIntegral (c • v) G = |c|⁻¹ * resHyperplaneIntegral v G := by
  rw [resHyperplaneIntegral_apply, resHyperplaneIntegral_apply]
  rcases Classical.em (∃ j, v j ≠ 0) with hv | hv
  · have hcv : ∃ j, (c • v) j ≠ 0 := by
      rcases hv with ⟨j, hj⟩; exact ⟨j, mul_ne_zero hc hj⟩
    rw [dite_eq_left_of_eq_true (eq_true hcv), dite_eq_left_of_eq_true (eq_true hv)]
    have hfind : @Fin.find d (fun j ↦ (c • v) j ≠ 0) (Classical.decPred _) hcv =
        @Fin.find d (fun j ↦ v j ≠ 0) (Classical.decPred _) hv :=
      @Fin.find_congr' d (fun j ↦ (c • v) j ≠ 0) (fun j ↦ v j ≠ 0)
        (Classical.decPred _) (Classical.decPred _) hcv hv
        (fun {i} ↦ by simp [Pi.smul_apply, smul_eq_mul, hc])
    set j₀ := @Fin.find d (fun j ↦ v j ≠ 0) (Classical.decPred _) hv
    rw [hfind, hyperplaneSliceIntegral_apply, hyperplaneSliceIntegral_apply]
    have hins : (fun y' : {i : Fin d // i ≠ j₀} → ℝ ↦ G (hyperplaneInsert (c • v) j₀ 0 y')) =
        fun y' ↦ G (hyperplaneInsert v j₀ 0 y') := by
      ext y'; rw [hyperplaneInsert_smul hc, zero_div]
    rw [hins, Pi.smul_apply, smul_eq_mul, abs_mul, mul_inv, mul_assoc]
  · have hcv : ¬ ∃ j, (c • v) j ≠ 0 := fun ⟨j, hj⟩ ↦ hv ⟨j, right_ne_zero_of_mul hj⟩
    rw [dite_eq_right_of_eq_false (eq_false hcv), dite_eq_right_of_eq_false (eq_false hv),
      mul_zero]

/-- Factor-of-two specialization:
`resHyperplaneIntegral ((2 : ℝ) • v) G = (1 / 2) * resHyperplaneIntegral v G`. -/
theorem resHyperplaneIntegral_two_smul {d : ℕ} (v : Fin d → ℝ) (G : (Fin d → ℝ) → ℝ) :
    resHyperplaneIntegral ((2 : ℝ) • v) G = (1 / 2 : ℝ) * resHyperplaneIntegral v G := by
  have htwo : |(2 : ℝ)|⁻¹ = (1 / 2 : ℝ) := by norm_num
  rw [resHyperplaneIntegral_smul (by norm_num : (2 : ℝ) ≠ 0) v G, htwo]

/-- Sign invariance: `resHyperplaneIntegral (-v) G = resHyperplaneIntegral v G`. -/
theorem resHyperplaneIntegral_neg {d : ℕ} (v : Fin d → ℝ) (G : (Fin d → ℝ) → ℝ) :
    resHyperplaneIntegral (-v) G = resHyperplaneIntegral v G := by
  have h : -v = (-1 : ℝ) • v := by ext i; simp
  have hone : |(-1 : ℝ)|⁻¹ = (1 : ℝ) := by norm_num
  rw [h, resHyperplaneIntegral_smul (by norm_num : (-1 : ℝ) ≠ 0) v G, hone, one_mul]

/-- Scalar homogeneity in the integrand:
`resHyperplaneIntegral v (fun y ↦ c * G y) = c * resHyperplaneIntegral v G`. -/
theorem resHyperplaneIntegral_const_smul {d : ℕ} (v : Fin d → ℝ) (c : ℝ)
    (G : (Fin d → ℝ) → ℝ) :
    resHyperplaneIntegral v (fun y ↦ c * G y) = c * resHyperplaneIntegral v G := by
  rw [resHyperplaneIntegral_apply, resHyperplaneIntegral_apply]
  split_ifs with hv
  · simp only [hyperplaneSliceIntegral_apply, integral_const_mul]; ring
  · ring

/-- Additivity of `resHyperplaneIntegral` on integrable slices. -/
theorem resHyperplaneIntegral_add {d : ℕ} {v : Fin d → ℝ} {j : Fin d} (hj : v j ≠ 0)
    {G₁ G₂ : (Fin d → ℝ) → ℝ}
    (h₁ : Integrable (fun y' : {i : Fin d // i ≠ j} → ℝ ↦ G₁ (hyperplaneInsert v j 0 y')))
    (h₂ : Integrable (fun y' : {i : Fin d // i ≠ j} → ℝ ↦ G₂ (hyperplaneInsert v j 0 y'))) :
    resHyperplaneIntegral v (fun y ↦ G₁ y + G₂ y) =
      resHyperplaneIntegral v G₁ + resHyperplaneIntegral v G₂ := by
  rw [resHyperplaneIntegral_eq_slice hj (h₁.add h₂), resHyperplaneIntegral_eq_slice hj h₁,
    resHyperplaneIntegral_eq_slice hj h₂]
  simp only [hyperplaneSliceIntegral_apply]
  rw [integral_add h₁ h₂, mul_add]

/-- Linearity of `resHyperplaneIntegral` on integrable slices. -/
theorem resHyperplaneIntegral_linear {d : ℕ} {v : Fin d → ℝ} {j : Fin d} (hj : v j ≠ 0)
    (a b : ℝ) {G₁ G₂ : (Fin d → ℝ) → ℝ}
    (h₁ : Integrable (fun y' : {i : Fin d // i ≠ j} → ℝ ↦ G₁ (hyperplaneInsert v j 0 y')))
    (h₂ : Integrable (fun y' : {i : Fin d // i ≠ j} → ℝ ↦ G₂ (hyperplaneInsert v j 0 y'))) :
    resHyperplaneIntegral v (fun y ↦ a * G₁ y + b * G₂ y) =
      a * resHyperplaneIntegral v G₁ + b * resHyperplaneIntegral v G₂ := by
  rw [resHyperplaneIntegral_add hj (h₁.const_mul a) (h₂.const_mul b),
    resHyperplaneIntegral_const_smul, resHyperplaneIntegral_const_smul]

/-- Nonnegativity of `resHyperplaneIntegral` for pointwise nonnegative integrands. -/
theorem resHyperplaneIntegral_nonneg {d : ℕ} (v : Fin d → ℝ) {G : (Fin d → ℝ) → ℝ}
    (hG : ∀ y, 0 ≤ G y) :
    0 ≤ resHyperplaneIntegral v G := by
  rw [resHyperplaneIntegral_apply]
  split_ifs with hv
  · simp only [hyperplaneSliceIntegral_apply]
    exact mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (integral_nonneg fun y' ↦ hG _)
  · exact le_rfl

/-- Monotonicity of `resHyperplaneIntegral` on integrable slices. -/
theorem resHyperplaneIntegral_mono {d : ℕ} {v : Fin d → ℝ} {j : Fin d} (hj : v j ≠ 0)
    {G₁ G₂ : (Fin d → ℝ) → ℝ}
    (h₁ : Integrable (fun y' : {i : Fin d // i ≠ j} → ℝ ↦ G₁ (hyperplaneInsert v j 0 y')))
    (h₂ : Integrable (fun y' : {i : Fin d // i ≠ j} → ℝ ↦ G₂ (hyperplaneInsert v j 0 y')))
    (hle : ∀ y, G₁ y ≤ G₂ y) :
    resHyperplaneIntegral v G₁ ≤ resHyperplaneIntegral v G₂ := by
  rw [resHyperplaneIntegral_eq_slice hj h₁, resHyperplaneIntegral_eq_slice hj h₂]
  simp only [hyperplaneSliceIntegral_apply]
  exact mul_le_mul_of_nonneg_left (integral_mono h₁ h₂ fun y' ↦ hle _)
    (inv_nonneg.mpr (abs_nonneg _))

/-- Nested resonant delta integral $\int_{\mathbb{R}^d} \int_{\mathbb{R}^d}
\delta(\langle x, y \rangle_\beta) F(x, y)\, dy\, dx$. -/
def resDeltaIntegral {d : ℕ} (β : Fin d → ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x : Fin d → ℝ, resHyperplaneIntegral (fun j ↦ β j * x j) (F x)

theorem resDeltaIntegral_def {d : ℕ} (β : Fin d → ℝ) :
    resDeltaIntegral β = fun F ↦
      ∫ x : Fin d → ℝ, resHyperplaneIntegral (fun j ↦ β j * x j) (F x) := by rfl

@[simp]
theorem resDeltaIntegral_apply {d : ℕ} (β : Fin d → ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) :
    resDeltaIntegral β F =
      ∫ x : Fin d → ℝ, resHyperplaneIntegral (fun j ↦ β j * x j) (F x) := by rfl

/-- Vanishing of `resDeltaIntegral` on the zero integrand. -/
theorem resDeltaIntegral_zero (d : ℕ) (β : Fin d → ℝ) :
    resDeltaIntegral β 0 = 0 := by
  rw [resDeltaIntegral_apply]
  have h0 : (fun x : Fin d → ℝ ↦
      resHyperplaneIntegral (fun j ↦ β j * x j) ((0 : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) x)) =
      0 := by
    ext x
    change resHyperplaneIntegral (fun j ↦ β j * x j) 0 = 0
    exact resHyperplaneIntegral_zero_right _
  rw [h0, Pi.zero_def, integral_zero]

/-- Nonnegativity of `resDeltaIntegral` for pointwise nonnegative integrands. -/
theorem resDeltaIntegral_nonneg {d : ℕ} (β : Fin d → ℝ)
    {F : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} (hF : ∀ x y, 0 ≤ F x y) :
    0 ≤ resDeltaIntegral β F := by
  rw [resDeltaIntegral_apply]
  exact integral_nonneg fun x ↦ resHyperplaneIntegral_nonneg _ (hF x)

/-- Scalar homogeneity of `resDeltaIntegral`. -/
theorem resDeltaIntegral_const_smul {d : ℕ} (β : Fin d → ℝ) (c : ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) :
    resDeltaIntegral β (fun x y ↦ c * F x y) = c * resDeltaIntegral β F := by
  simp only [resDeltaIntegral_apply, resHyperplaneIntegral_const_smul, integral_const_mul]

/-- Fubini / Dirac-pullback test identity for a general joint integrand `F : ℝ → (Fin d → ℝ) → ℝ`:
for `v j ≠ 0` and `μ > 0`,
`μ * ∫ y, F (μ * ∑ i, v i * y i) y = ∫ u, |v j|⁻¹ * ∫ y', F u (hyperplaneInsert v j (u / μ) y')`.
-/
theorem integral_comp_linear_eq {d : ℕ} {v : Fin d → ℝ} {j : Fin d}
    (hj : v j ≠ 0) {μ : ℝ} (hμ : 0 < μ) (F : ℝ → (Fin d → ℝ) → ℝ)
    (hInt : Integrable (fun y : Fin d → ℝ ↦ F (μ * ∑ i, v i * y i) y)) :
    μ * ∫ y : Fin d → ℝ, F (μ * ∑ i, v i * y i) y =
      ∫ u : ℝ, |v j|⁻¹ * ∫ y' : {i : Fin d // i ≠ j} → ℝ,
        F u (hyperplaneInsert v j (u / μ) y') := by
  let S : ({i : Fin d // i ≠ j} → ℝ) → ℝ := fun y' ↦ ∑ p : {l : Fin d // l ≠ j}, v p.1 * y' p
  let g : ({i : Fin d // i ≠ j} → ℝ) × ℝ → ℝ := fun p ↦
    F (μ * (v j * p.2 + S p.1)) ((coordSplitEquiv d j).symm p)
  have hg_int : Integrable g := by
    have h2 : Integrable (fun p : ({i : Fin d // i ≠ j} → ℝ) × ℝ ↦
        F (μ * ∑ i, v i * (coordSplitEquiv d j).symm p i) ((coordSplitEquiv d j).symm p)) :=
      ((volume_preserving_coordSplitEquiv d j).symm.integrable_comp_emb
        (coordSplitEquiv d j).symm.measurableEmbedding).mpr hInt
    have h_eq : (fun p : ({i : Fin d // i ≠ j} → ℝ) × ℝ ↦
        F (μ * ∑ i, v i * (coordSplitEquiv d j).symm p i) ((coordSplitEquiv d j).symm p)) = g := by
      ext ⟨y', t⟩
      simp only [g, S, sum_mul_coordSplitEquiv_symm]
    rwa [h_eq] at h2
  have hLHS : ∫ y : Fin d → ℝ, F (μ * ∑ i, v i * y i) y =
      ∫ p : ({i : Fin d // i ≠ j} → ℝ) × ℝ, g p := by
    have h1 : ∫ y : Fin d → ℝ, F (μ * ∑ i, v i * y i) y =
        ∫ p : ({i : Fin d // i ≠ j} → ℝ) × ℝ,
          F (μ * ∑ i, v i * (coordSplitEquiv d j).symm p i) ((coordSplitEquiv d j).symm p) :=
      ((volume_preserving_coordSplitEquiv d j).symm.integral_comp'
        (fun y ↦ F (μ * ∑ i, v i * y i) y)).symm
    rw [h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨y', t⟩ ↦ ?_)
    simp only [g, S, sum_mul_coordSplitEquiv_symm]
  let a : ℝ := (μ * v j)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (mul_ne_zero hμ.ne' hj)
  let b : ({i : Fin d // i ≠ j} → ℝ) → ℝ := fun y' ↦ -S y' / v j
  have hb : Measurable b := by
    change Measurable (fun y' : {i : Fin d // i ≠ j} → ℝ ↦
      -(∑ p : {l : Fin d // l ≠ j}, v p.1 * y' p) / v j)
    fun_prop
  have hshear_eq : (fun p : ({i : Fin d // i ≠ j} → ℝ) × ℝ ↦ g (p.1, a * p.2 + b p.1)) =
      fun p : ({i : Fin d // i ≠ j} → ℝ) × ℝ ↦ F p.2 (hyperplaneInsert v j (p.2 / μ) p.1) := by
    ext ⟨y', u⟩
    have hlin : μ * (v j * (a * u + b y') + S y') = u := by
      simp only [a, b]
      field_simp [hμ.ne', hj]
      ring
    have hins : (coordSplitEquiv d j).symm (y', a * u + b y') =
        hyperplaneInsert v j (u / μ) y' := by
      rw [← coordSplitEquiv_symm_hyperplaneInsert v j (u / μ) y']
      congr 2
      simp only [a, b, S]
      field_simp [hμ.ne', hj]
      ring
    simp only [g, hlin, hins]
  have hInt_shear : Integrable (fun p : ({i : Fin d // i ≠ j} → ℝ) × ℝ ↦
      F p.2 (hyperplaneInsert v j (p.2 / μ) p.1)) := by
    rw [← hshear_eq]
    exact (integrable_shear_mul_iff ha b hb g).mpr hg_int
  have hFubini : ∫ p : ({i : Fin d // i ≠ j} → ℝ) × ℝ,
        F p.2 (hyperplaneInsert v j (p.2 / μ) p.1) =
      ∫ u : ℝ, ∫ y' : {i : Fin d // i ≠ j} → ℝ, F u (hyperplaneInsert v j (u / μ) y') := by
    rw [Measure.volume_eq_prod ({i : Fin d // i ≠ j} → ℝ) ℝ] at hInt_shear ⊢
    exact integral_prod_symm _ hInt_shear
  have hShear : ∫ p : ({i : Fin d // i ≠ j} → ℝ) × ℝ,
        F p.2 (hyperplaneInsert v j (p.2 / μ) p.1) =
      (μ * |v j|) * ∫ p : ({i : Fin d // i ≠ j} → ℝ) × ℝ, g p := by
    rw [← hshear_eq, integral_shear_mul ha b hb g]
    simp only [a, abs_inv, inv_inv, abs_mul, abs_of_pos hμ]
  rw [hLHS]
  calc μ * ∫ p : ({i : Fin d // i ≠ j} → ℝ) × ℝ, g p
      = |v j|⁻¹ * ((μ * |v j|) * ∫ p : ({i : Fin d // i ≠ j} → ℝ) × ℝ, g p) := by
        have hvj : |v j| ≠ 0 := abs_ne_zero.mpr hj
        field_simp [hvj]
    _ = |v j|⁻¹ * ∫ u : ℝ, ∫ y' : {i : Fin d // i ≠ j} → ℝ,
          F u (hyperplaneInsert v j (u / μ) y') := by
        rw [← hShear, hFubini]
    _ = ∫ u : ℝ, |v j|⁻¹ * ∫ y' : {i : Fin d // i ≠ j} → ℝ,
          F u (hyperplaneInsert v j (u / μ) y') := by
        rw [integral_const_mul]

/-- Fubini / Dirac-pullback test identity for `ψ (μ * ∑ i, v i * y i) * G y`:
for `v j ≠ 0` and `μ > 0`, `μ * ∫ y, ψ (μ * ∑ i, v i * y i) * G y` equals
`∫ u, ψ u * (|v j|⁻¹ * ∫ y', G (hyperplaneInsert v j (u / μ) y'))`.
-/
theorem integral_comp_anisoInner_eq {d : ℕ} {v : Fin d → ℝ} {j : Fin d}
    (hj : v j ≠ 0) {μ : ℝ} (hμ : 0 < μ) (ψ : ℝ → ℝ) (G : (Fin d → ℝ) → ℝ)
    (hInt : Integrable (fun y : Fin d → ℝ ↦ ψ (μ * ∑ i, v i * y i) * G y)) :
    μ * ∫ y : Fin d → ℝ, ψ (μ * (∑ i, v i * y i)) * G y =
      ∫ u : ℝ, ψ u * (|v j|⁻¹ * ∫ y' : {i : Fin d // i ≠ j} → ℝ,
        G (hyperplaneInsert v j (u / μ) y')) := by
  rw [integral_comp_linear_eq hj hμ (fun u y ↦ ψ u * G y) hInt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [integral_const_mul]
  ring

/-- Anisotropic inner-product pullback form of `integral_comp_anisoInner_eq`:
for `β j * x j ≠ 0` and `μ > 0`,
`μ * ∫ y, ψ (μ * anisoInner β x y) * G y` equals the `ψ`-weighted hyperplane pullback integral.
-/
theorem integral_mul_anisoInner_eq {d : ℕ} (β x : Fin d → ℝ) {j : Fin d}
    (hj : β j * x j ≠ 0) {μ : ℝ} (hμ : 0 < μ) (ψ : ℝ → ℝ) (G : (Fin d → ℝ) → ℝ)
    (hInt : Integrable (fun y : Fin d → ℝ ↦ ψ (μ * anisoInner β x y) * G y)) :
    μ * ∫ y : Fin d → ℝ, ψ (μ * anisoInner β x y) * G y =
      ∫ u : ℝ, ψ u * (|β j * x j|⁻¹ * ∫ y' : {i : Fin d // i ≠ j} → ℝ,
        G (hyperplaneInsert (fun i ↦ β i * x i) j (u / μ) y')) := by
  simpa only [anisoInner_apply] using
    integral_comp_anisoInner_eq (v := fun i ↦ β i * x i) hj hμ ψ G
      (by simpa only [anisoInner_apply] using hInt)

/-- The four-term cubic integrand of the Euclidean four-wave kinetic collision operator:
$n_1(k+x) n_2(k+x-y) n_3(k-y) - n_1(k) n_2(k+x-y) n_3(k-y)
+ n_1(k+x) n_2(k) n_3(k-y) - n_1(k+x) n_2(k+x-y) n_3(k)$. -/
def wkeCollisionIntegrand {d : ℕ} (ϕ₁ ϕ₂ ϕ₃ : (Fin d → ℝ) → ℝ)
    (k x y : Fin d → ℝ) : ℝ :=
  ϕ₁ (k + x) * ϕ₂ (k + x - y) * ϕ₃ (k - y) -
    ϕ₁ k * ϕ₂ (k + x - y) * ϕ₃ (k - y) +
    ϕ₁ (k + x) * ϕ₂ k * ϕ₃ (k - y) -
    ϕ₁ (k + x) * ϕ₂ (k + x - y) * ϕ₃ k

theorem wkeCollisionIntegrand_def {d : ℕ} (ϕ₁ ϕ₂ ϕ₃ : (Fin d → ℝ) → ℝ) :
    wkeCollisionIntegrand ϕ₁ ϕ₂ ϕ₃ = fun k x y ↦
      ϕ₁ (k + x) * ϕ₂ (k + x - y) * ϕ₃ (k - y) -
        ϕ₁ k * ϕ₂ (k + x - y) * ϕ₃ (k - y) +
        ϕ₁ (k + x) * ϕ₂ k * ϕ₃ (k - y) -
        ϕ₁ (k + x) * ϕ₂ (k + x - y) * ϕ₃ k := by rfl

@[simp]
theorem wkeCollisionIntegrand_apply {d : ℕ} (ϕ₁ ϕ₂ ϕ₃ : (Fin d → ℝ) → ℝ)
    (k x y : Fin d → ℝ) :
    wkeCollisionIntegrand ϕ₁ ϕ₂ ϕ₃ k x y =
      ϕ₁ (k + x) * ϕ₂ (k + x - y) * ϕ₃ (k - y) -
        ϕ₁ k * ϕ₂ (k + x - y) * ϕ₃ (k - y) +
        ϕ₁ (k + x) * ϕ₂ k * ϕ₃ (k - y) -
        ϕ₁ (k + x) * ϕ₂ (k + x - y) * ϕ₃ k := by rfl

/-- Vanishing of `wkeCollisionIntegrand` when the first factor is zero. -/
theorem wkeCollisionIntegrand_zero_left {d : ℕ} (ϕ₂ ϕ₃ : (Fin d → ℝ) → ℝ)
    (k x y : Fin d → ℝ) :
    wkeCollisionIntegrand 0 ϕ₂ ϕ₃ k x y = 0 := by
  simp

/-- Vanishing of `wkeCollisionIntegrand` when the second factor is zero. -/
theorem wkeCollisionIntegrand_zero_mid {d : ℕ} (ϕ₁ ϕ₃ : (Fin d → ℝ) → ℝ)
    (k x y : Fin d → ℝ) :
    wkeCollisionIntegrand ϕ₁ 0 ϕ₃ k x y = 0 := by
  simp

/-- Vanishing of `wkeCollisionIntegrand` when the third factor is zero. -/
theorem wkeCollisionIntegrand_zero_right {d : ℕ} (ϕ₁ ϕ₂ : (Fin d → ℝ) → ℝ)
    (k x y : Fin d → ℝ) :
    wkeCollisionIntegrand ϕ₁ ϕ₂ 0 k x y = 0 := by
  simp

/-- The $d$-dimensional Euclidean anisotropic four-wave kinetic collision operator
$\mathcal{K}_\beta(\phi_1, \phi_2, \phi_3)(k) =
\frac{1}{2} \int \delta(\langle x, y \rangle_\beta)\,
\mathrm{wkeCollisionIntegrand}(\phi_1, \phi_2, \phi_3, k, x, y)\, dy\, dx$. -/
def wkeCollisionEuclid {d : ℕ} (β : Fin d → ℝ)
    (ϕ₁ ϕ₂ ϕ₃ : (Fin d → ℝ) → ℝ) (k : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * resDeltaIntegral β (wkeCollisionIntegrand ϕ₁ ϕ₂ ϕ₃ k)

theorem wkeCollisionEuclid_def {d : ℕ} (β : Fin d → ℝ)
    (ϕ₁ ϕ₂ ϕ₃ : (Fin d → ℝ) → ℝ) :
    wkeCollisionEuclid β ϕ₁ ϕ₂ ϕ₃ = fun k ↦
      (1 / 2 : ℝ) * resDeltaIntegral β (wkeCollisionIntegrand ϕ₁ ϕ₂ ϕ₃ k) := by rfl

@[simp]
theorem wkeCollisionEuclid_apply {d : ℕ} (β : Fin d → ℝ)
    (ϕ₁ ϕ₂ ϕ₃ : (Fin d → ℝ) → ℝ) (k : Fin d → ℝ) :
    wkeCollisionEuclid β ϕ₁ ϕ₂ ϕ₃ k =
      (1 / 2 : ℝ) * resDeltaIntegral β (wkeCollisionIntegrand ϕ₁ ϕ₂ ϕ₃ k) := by rfl

/-- Equivalent representation of `wkeCollisionEuclid` directly reflecting
$\delta(2 \langle x, y \rangle_\beta) = \frac{1}{2} \delta(\langle x, y \rangle_\beta)$. -/
theorem wkeCollisionEuclid_eq_integral_two_smul {d : ℕ} (β : Fin d → ℝ)
    (ϕ₁ ϕ₂ ϕ₃ : (Fin d → ℝ) → ℝ) (k : Fin d → ℝ) :
    wkeCollisionEuclid β ϕ₁ ϕ₂ ϕ₃ k =
      ∫ x : Fin d → ℝ, resHyperplaneIntegral ((2 : ℝ) • fun j ↦ β j * x j)
        (wkeCollisionIntegrand ϕ₁ ϕ₂ ϕ₃ k x) := by
  rw [wkeCollisionEuclid_apply, resDeltaIntegral_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (resHyperplaneIntegral_two_smul (fun j ↦ β j * x j) _).symm

/-- Vanishing of `wkeCollisionEuclid` when the first factor is zero. -/
theorem wkeCollisionEuclid_zero_left {d : ℕ} (β : Fin d → ℝ)
    (ϕ₂ ϕ₃ : (Fin d → ℝ) → ℝ) (k : Fin d → ℝ) :
    wkeCollisionEuclid β 0 ϕ₂ ϕ₃ k = 0 := by
  have hz : wkeCollisionIntegrand (0 : (Fin d → ℝ) → ℝ) ϕ₂ ϕ₃ k = 0 := by
    ext x y; exact wkeCollisionIntegrand_zero_left ϕ₂ ϕ₃ k x y
  rw [wkeCollisionEuclid_apply, hz, resDeltaIntegral_zero, mul_zero]

/-- Vanishing of `wkeCollisionEuclid` when the second factor is zero. -/
theorem wkeCollisionEuclid_zero_mid {d : ℕ} (β : Fin d → ℝ)
    (ϕ₁ ϕ₃ : (Fin d → ℝ) → ℝ) (k : Fin d → ℝ) :
    wkeCollisionEuclid β ϕ₁ 0 ϕ₃ k = 0 := by
  have hz : wkeCollisionIntegrand ϕ₁ (0 : (Fin d → ℝ) → ℝ) ϕ₃ k = 0 := by
    ext x y; exact wkeCollisionIntegrand_zero_mid ϕ₁ ϕ₃ k x y
  rw [wkeCollisionEuclid_apply, hz, resDeltaIntegral_zero, mul_zero]

/-- Vanishing of `wkeCollisionEuclid` when the third factor is zero. -/
theorem wkeCollisionEuclid_zero_right {d : ℕ} (β : Fin d → ℝ)
    (ϕ₁ ϕ₂ : (Fin d → ℝ) → ℝ) (k : Fin d → ℝ) :
    wkeCollisionEuclid β ϕ₁ ϕ₂ 0 k = 0 := by
  have hz : wkeCollisionIntegrand ϕ₁ ϕ₂ (0 : (Fin d → ℝ) → ℝ) k = 0 := by
    ext x y; exact wkeCollisionIntegrand_zero_right ϕ₁ ϕ₂ k x y
  rw [wkeCollisionEuclid_apply, hz, resDeltaIntegral_zero, mul_zero]

/-- Duhamel / mild solution predicate for the $d$-dimensional Euclidean anisotropic four-wave
kinetic equation on `[0, T]` with initial datum `n₀`. -/
def IsEuclidWKESolution {d : ℕ} (β : Fin d → ℝ) (T : ℝ)
    (n₀ : (Fin d → ℝ) → ℝ) (n : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  (∀ k, n 0 k = n₀ k) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ k,
      n t k = n₀ k + ∫ s in (0 : ℝ)..t, wkeCollisionEuclid β (n s) (n s) (n s) k

theorem isEuclidWKESolution_def {d : ℕ} (β : Fin d → ℝ) (T : ℝ)
    (n₀ : (Fin d → ℝ) → ℝ) :
    IsEuclidWKESolution β T n₀ = fun n ↦
      (∀ k, n 0 k = n₀ k) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ k,
          n t k = n₀ k + ∫ s in (0 : ℝ)..t, wkeCollisionEuclid β (n s) (n s) (n s) k := by rfl

@[simp]
theorem isEuclidWKESolution_iff {d : ℕ} (β : Fin d → ℝ) (T : ℝ)
    (n₀ : (Fin d → ℝ) → ℝ) (n : ℝ → (Fin d → ℝ) → ℝ) :
    IsEuclidWKESolution β T n₀ n ↔
      (∀ k, n 0 k = n₀ k) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ k,
          n t k = n₀ k + ∫ s in (0 : ℝ)..t, wkeCollisionEuclid β (n s) (n s) (n s) k := by rfl

/-- The zero trajectory `n ≡ 0` is a mild Euclidean WKE solution for initial datum `n₀ = 0`. -/
theorem isEuclidWKESolution_zero {d : ℕ} (β : Fin d → ℝ) (T : ℝ) :
    IsEuclidWKESolution β T 0 (fun _ _ ↦ 0) := by
  rw [isEuclidWKESolution_iff]
  refine ⟨fun _ ↦ rfl, fun t _ k ↦ ?_⟩
  have hcol : wkeCollisionEuclid β (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) k = 0 :=
    wkeCollisionEuclid_zero_left β _ _ k
  rw [hcol, intervalIntegral.integral_zero, Pi.zero_apply, add_zero]

/-- Every frequency-constant profile `n t k = c` is a stationary mild Euclidean WKE solution. -/
theorem isEuclidWKESolution_const {d : ℕ} (β : Fin d → ℝ) (T c : ℝ) :
    IsEuclidWKESolution β T (fun _ ↦ c) (fun _ _ ↦ c) := by
  rw [isEuclidWKESolution_iff]
  refine ⟨fun _ ↦ rfl, fun t _ k ↦ ?_⟩
  have hint : wkeCollisionIntegrand (fun _ ↦ c) (fun _ ↦ c) (fun _ ↦ c) k = 0 := by
    ext x y
    simp only [wkeCollisionIntegrand_apply, Pi.zero_apply]
    ring
  have hcol : wkeCollisionEuclid β (fun _ ↦ c) (fun _ ↦ c) (fun _ ↦ c) k = 0 := by
    rw [wkeCollisionEuclid_apply, hint, resDeltaIntegral_zero, mul_zero]
  simp_rw [hcol]
  simp only [intervalIntegral.integral_zero, add_zero]

/-- Exact Gaussian non-vacuity computation in $d = 2$: for any nonzero normal vector $v = (a, b)$,
$\int_{\mathbb{R}^2} \delta(a y_0 + b y_1) e^{-(y_0^2 + y_1^2)}\, dy_0\, dy_1 =
\sqrt{\pi / (a^2 + b^2)}$. -/
theorem resHyperplaneIntegral_finTwo_gaussian {a b : ℝ} (ha : a ≠ 0) :
    resHyperplaneIntegral ![a, b] (fun y : Fin 2 → ℝ ↦ Real.exp (-(y 0 ^ 2 + y 1 ^ 2))) =
      Real.sqrt (Real.pi / (a ^ 2 + b ^ 2)) := by
  let v : Fin 2 → ℝ := ![a, b]
  have hv0 : v 0 ≠ 0 := ha
  let x₁ : {i : Fin 2 // i ≠ 0} := ⟨1, by decide⟩
  have hx₁ : ∀ x : {i : Fin 2 // i ≠ 0}, x = x₁ := by
    rintro ⟨k, hne⟩
    fin_cases k
    · exact absurd rfl hne
    · rfl
  let e := singleSubtypeEquiv x₁ hx₁
  have hmp : MeasurePreserving e volume volume := volume_preserving_singleSubtype x₁ hx₁
  have hc : 0 < (a ^ 2 + b ^ 2) / a ^ 2 := by positivity
  have hcomp : (fun y' : {i : Fin 2 // i ≠ 0} → ℝ ↦
        Real.exp (-(hyperplaneInsert v 0 0 y' 0 ^ 2 + hyperplaneInsert v 0 0 y' 1 ^ 2))) =
      fun y' ↦ Real.exp (-((a ^ 2 + b ^ 2) / a ^ 2) * (e y') ^ 2) := by
    ext y'
    have h0 : hyperplaneInsert v 0 0 y' 0 = -(b * e y') / a := by
      rw [hyperplaneInsert_self]
      have huniv : (Finset.univ : Finset {i : Fin 2 // i ≠ 0}) = {x₁} := by
        ext x
        simp [hx₁ x]
      simp [v, e, singleSubtypeEquiv, huniv, zero_sub, x₁]
    have h1 : hyperplaneInsert v 0 0 y' 1 = e y' := by
      rw [hyperplaneInsert_of_ne v 0 0 y' (by decide : (1 : Fin 2) ≠ 0)]
      rfl
    rw [h0, h1]
    congr 1
    field_simp [ha]
    ring
  have hInt : Integrable (fun y' : {i : Fin 2 // i ≠ 0} → ℝ ↦
      Real.exp (-(hyperplaneInsert v 0 0 y' 0 ^ 2 + hyperplaneInsert v 0 0 y' 1 ^ 2))) := by
    rw [hcomp]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr (integrable_exp_neg_mul_sq hc)
  rw [resHyperplaneIntegral_eq_slice hv0 hInt, hyperplaneSliceIntegral_apply, hcomp,
    hmp.integral_comp' (fun t : ℝ ↦ Real.exp (-((a ^ 2 + b ^ 2) / a ^ 2) * t ^ 2)),
    integral_gaussian]
  have hsq : Real.pi / ((a ^ 2 + b ^ 2) / a ^ 2) = a ^ 2 * (Real.pi / (a ^ 2 + b ^ 2)) := by
    field_simp [ha]
  rw [hsq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  simp only [v, Matrix.cons_val_zero]
  rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ha), one_mul]

end HyperplanePullback

end WaveKinetic

