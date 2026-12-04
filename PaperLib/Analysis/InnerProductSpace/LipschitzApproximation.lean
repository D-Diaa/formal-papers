module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PaperLib.Probability.StochasticPartialDifferentialEquation.SpectralGalerkin

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Int.Interval
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Multilinear Cube Interpolation, Lipschitz Approximation, and Right-Inverse Stability

This module establishes Alex Ravsky's approximation of continuous maps on real Hilbert spaces by
globally bounded, globally Lipschitz maps converging uniformly on compact subsets, together with
the associated preservation of uniform bounds and coarse-scale Hölder moduli, and Neumann-series
perturbation stability for bounded right inverses of continuous linear operators.

## Main declarations

- `HilbertBasis.clampCoord`: coordinatewise clamping of `Fin n → ℝ` onto `[-R, R]^n`, with
  `clampCoord_def`, `clampCoord_apply`, `clampCoord_eq_self`, and `lipschitzWith_clampCoord`.
- `HilbertBasis.cubeInterp`: multilinear grid-cube interpolation on `Fin n → ℝ` with mesh size
  `h > 0`, together with `cubeInterp_def`, `cubeInterp_const`, `norm_cubeInterp_le`,
  `norm_cubeInterp_sub_le`, global Lipschitzness of `cubeInterp h g ∘ clampCoord R`, and vertex
  approximation bounds.
- `HilbertBasis.coordProj` and `HilbertBasis.coordEmbed`: finite-mode coordinate projection
  `H →L[ℝ] (Fin n → ℝ)` and isometric coordinate embedding `(Fin n → ℝ) → H` relative to a
  countable Hilbert basis `b : HilbertBasis ℕ ℝ H`, with `coordEmbed_coordProj` relating them to
  `b.galerkinProj n`.
- `HilbertBasis.ravskyApprox`: explicit bounded Lipschitz approximating sequence
  `n ↦ cubeInterp (ravskyMesh n) (f ∘ b.coordEmbed n) ∘ clampCoord (n + 1) ∘ b.coordProj n`
  for a continuous map `f : H → E`, with `norm_ravskyApprox_le`,
  `exists_lipschitzWith_ravskyApprox`, `tendstoUniformlyOn_ravskyApprox`,
  `norm_ravskyApprox_sub_le_of_holder`, and the existential theorem
  `exists_bounded_lipschitz_tendstoUniformlyOn_compact` (and its basis-free separable Hilbert space
  form `exists_bounded_lipschitz_tendstoUniformlyOn_compact_of_separableSpace`).
- `ContinuousLinearMap.rightInversePerturb`: Neumann-series bounded right inverse for a
  perturbation `T'` of a bounded linear operator `T : E →L[ℝ] F` admitting a bounded right inverse
  `S : F →L[ℝ] E` under `‖(T' - T).comp S‖ < 1` (and under `‖T' - T‖ * ‖S‖ < 1`), with
  `comp_rightInversePerturb` and `norm_rightInversePerturb_le`.
- Witnesses: `HilbertBasis.witness_ravskyApprox_l2_sqrt_norm`,
  `ContinuousLinearMap.witness_rightInversePerturb_finTwo`, and
  `ContinuousLinearMap.witness_not_rightInverse_finTwo_boundary`.
-/

@[expose] public section

open Filter Topology Set
open scoped BigOperators InnerProductSpace NNReal ENNReal lp

namespace HilbertBasis

/-! ### Coordinate Clamping and Multilinear Cube Interpolation -/

section CubeInterp

/-- Coordinatewise clamping of `x : Fin n → ℝ` into the box `[-R, R]^n`. -/
def clampCoord {n : ℕ} (R : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ max (-R) (min R (x i))

theorem clampCoord_def {n : ℕ} (R : ℝ) (x : Fin n → ℝ) :
    clampCoord R x = fun i ↦ max (-R) (min R (x i)) := rfl

@[simp, grind =]
theorem clampCoord_apply {n : ℕ} (R : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    clampCoord R x i = max (-R) (min R (x i)) := rfl

/-- Clamping acts as the identity on points inside `[-R, R]^n`. -/
theorem clampCoord_eq_self {n : ℕ} {R : ℝ} {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ R) :
    clampCoord R x = x := by
  ext i
  have hle := abs_le.mp (hx i)
  rw [clampCoord_apply, min_eq_right hle.2, max_eq_right hle.1]

/-- Every clamped coordinate lies in `[-R, R]` when `0 ≤ R`. -/
theorem abs_clampCoord_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : Fin n → ℝ) (i : Fin n) :
    |clampCoord R x i| ≤ R := by
  rw [clampCoord_apply, abs_le]
  refine ⟨le_max_left (-R) _, max_le (by linarith) (min_le_left R _)⟩

/-- Coordinatewise clamping is `1`-Lipschitz on `Fin n → ℝ` (with the `ℓ∞` product metric). -/
theorem lipschitzWith_clampCoord {n : ℕ} (R : ℝ) : LipschitzWith 1 (clampCoord (n := n) R) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  calc dist (clampCoord R x i) (clampCoord R y i)
      = |max (-R) (min R (x i)) - max (-R) (min R (y i))| := by
          rw [clampCoord_apply, clampCoord_apply, Real.dist_eq]
    _ ≤ |min R (x i) - min R (y i)| := by
          rw [max_comm (-R), max_comm (-R)]
          exact abs_max_sub_max_le_abs _ _ _
    _ ≤ |x i - y i| := by
          have h1 := abs_min_sub_min_le_max R (x i) R (y i)
          simpa using h1
    _ = dist (x i) (y i) := (Real.dist_eq _ _).symm
    _ ≤ dist x y := dist_le_pi_dist x y i

/-- Multilinear interpolation weight for a corner `ε : Fin n → Bool` at fractional coordinates
`t : Fin n → ℝ`, given by `∏ i, if ε i then t i else 1 - t i`. -/
def cubeWeight {n : ℕ} (t : Fin n → ℝ) (ε : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if ε i then t i else 1 - t i

theorem cubeWeight_def {n : ℕ} (t : Fin n → ℝ) (ε : Fin n → Bool) :
    cubeWeight t ε = ∏ i : Fin n, if ε i then t i else 1 - t i := rfl

private lemma cubeWeight_nonneg {n : ℕ} {t : Fin n → ℝ} (ht0 : ∀ i, 0 ≤ t i)
    (ht1 : ∀ i, t i ≤ 1) (ε : Fin n → Bool) : 0 ≤ cubeWeight t ε := by
  rw [cubeWeight_def]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  cases ε i <;> simp [ht0 i, sub_nonneg.mpr (ht1 i)]

private lemma sum_cubeWeight {n : ℕ} (t : Fin n → ℝ) :
    ∑ ε : Fin n → Bool, cubeWeight t ε = 1 := by
  have h1 : (∏ i : Fin n, ∑ b : Bool, if b = true then t i else 1 - t i) =
      ∑ ε : Fin n → Bool, ∏ i : Fin n, if ε i = true then t i else 1 - t i :=
    Fintype.prod_sum (fun i b ↦ if b = true then t i else 1 - t i)
  calc ∑ ε : Fin n → Bool, cubeWeight t ε
      = ∏ i : Fin n, ∑ b : Bool, if b = true then t i else 1 - t i := h1.symm
    _ = ∏ _i : Fin n, (1 : ℝ) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp
    _ = 1 := Finset.prod_const_one

/-- Grid vertex corresponding to integer cell `k : Fin n → ℤ`, corner `ε : Fin n → Bool`, and
mesh spacing `h : ℝ`. -/
def cubeVertex {n : ℕ} (h : ℝ) (k : Fin n → ℤ) (ε : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ h * ((k i + if ε i then (1 : ℤ) else 0 : ℤ) : ℝ)

theorem cubeVertex_def {n : ℕ} (h : ℝ) (k : Fin n → ℤ) (ε : Fin n → Bool) :
    cubeVertex h k ε = fun i ↦ h * ((k i + if ε i then (1 : ℤ) else 0 : ℤ) : ℝ) := rfl

@[simp, grind =]
theorem cubeVertex_apply {n : ℕ} (h : ℝ) (k : Fin n → ℤ) (ε : Fin n → Bool) (i : Fin n) :
    cubeVertex h k ε i = h * ((k i + if ε i then (1 : ℤ) else 0 : ℤ) : ℝ) := rfl

/-- Multilinear cell interpolation of `g : (Fin n → ℝ) → E` over the integer cell `k : Fin n → ℤ`
at normalized coordinates `t : Fin n → ℝ` with mesh spacing `h : ℝ`. -/
def cellInterp {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (h : ℝ) (g : (Fin n → ℝ) → E) (k : Fin n → ℤ) (t : Fin n → ℝ) : E :=
  ∑ ε : Fin n → Bool, cubeWeight t ε • g (cubeVertex h k ε)

theorem cellInterp_def {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (h : ℝ) (g : (Fin n → ℝ) → E) (k : Fin n → ℤ) (t : Fin n → ℝ) :
    cellInterp h g k t = ∑ ε : Fin n → Bool, cubeWeight t ε • g (cubeVertex h k ε) := rfl

/-- Global multilinear cube interpolation of `g : (Fin n → ℝ) → E` on the grid `h ℤ^n`. For each
`x : Fin n → ℝ`, `x` is placed in the cell `k i = ⌊x i / h⌋` with fractional coordinate
`t i = x i / h - k i ∈ [0, 1)`. -/
noncomputable def cubeInterp {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (h : ℝ) (g : (Fin n → ℝ) → E) (x : Fin n → ℝ) : E :=
  cellInterp h g (fun i ↦ ⌊x i / h⌋) (fun i ↦ x i / h - (⌊x i / h⌋ : ℝ))

theorem cubeInterp_def {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (h : ℝ) (g : (Fin n → ℝ) → E) (x : Fin n → ℝ) :
    cubeInterp h g x =
      cellInterp h g (fun i ↦ ⌊x i / h⌋) (fun i ↦ x i / h - (⌊x i / h⌋ : ℝ)) := rfl

/-- `cubeInterp` reproduces constant maps identically. -/
@[simp]
theorem cubeInterp_const {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (c : E) (x : Fin n → ℝ) :
    cubeInterp h (fun _ ↦ c) x = c := by
  rw [cubeInterp_def, cellInterp_def, ← Finset.sum_smul, sum_cubeWeight, one_smul]

/-- Key cell-boundary compatibility: replacing `t j = 1` in cell `k` with `t j = 0` in the
adjacent cell `Function.update k j (k j + 1)` leaves `cellInterp` invariant. -/
private lemma cellInterp_update_one_eq_zero {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (g : (Fin n → ℝ) → E) (k : Fin n → ℤ) (t : Fin n → ℝ) (j : Fin n) :
    cellInterp h g k (Function.update t j 1) =
      cellInterp h g (Function.update k j (k j + 1)) (Function.update t j 0) := by
  classical
  rw [cellInterp_def, cellInterp_def]
  have hL : ∀ ε : Fin n → Bool, ε j = false →
      cubeWeight (Function.update t j 1) ε = 0 := fun ε hε ↦ by
    rw [cubeWeight_def]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hε])
  have hR : ∀ ε : Fin n → Bool, ε j = true →
      cubeWeight (Function.update t j 0) ε = 0 := fun ε hε ↦ by
    rw [cubeWeight_def]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hε])
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ε : Fin n → Bool ↦ ε j = true)]
  have hL0 : ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → Bool ↦ ¬ ε j = true),
      cubeWeight (Function.update t j 1) ε • g (cubeVertex h k ε) = 0 :=
    Finset.sum_eq_zero fun ε hε ↦ by
      have hfalse : ε j = false := by
        have := (Finset.mem_filter.mp hε).2
        cases hval : ε j <;> simp_all
      simp [hL ε hfalse]
  rw [hL0, add_zero]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ε : Fin n → Bool ↦ ε j = false)]
  have hR0 : ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → Bool ↦ ¬ ε j = false),
      cubeWeight (Function.update t j 0) ε •
        g (cubeVertex h (Function.update k j (k j + 1)) ε) = 0 :=
    Finset.sum_eq_zero fun ε hε ↦ by
      have htrue : ε j = true := by
        have := (Finset.mem_filter.mp hε).2
        cases hval : ε j <;> simp_all
      simp [hR ε htrue]
  rw [hR0, add_zero]
  refine Finset.sum_bij (fun ε _ ↦ Function.update ε j true) ?_ ?_ ?_ ?_
  · intro ε _
    simp
  · intro ε₁ h₁ ε₂ h₂ heq
    have h₁f := (Finset.mem_filter.mp h₁).2
    have h₂f := (Finset.mem_filter.mp h₂).2
    ext i
    by_cases hi : i = j
    · subst hi; rw [h₁f, h₂f]
    · have := congr_fun heq i
      simpa [Function.update, hi] using this
  · intro ε hε
    refine ⟨Function.update ε j false, by simp, ?_⟩
    ext i
    by_cases hi : i = j
    · subst hi; simp [(Finset.mem_filter.mp hε).2]
    · simp [Function.update, hi]
  · intro ε hε
    have hεf := (Finset.mem_filter.mp hε).2
    congr 1
    · rw [cubeWeight_def, cubeWeight_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = j
      · subst hi; simp [hεf]
      · simp [Function.update, hi]
    · congr 1; ext i
      rw [cubeVertex_apply, cubeVertex_apply]
      by_cases hi : i = j
      · subst hi; simp [hεf]
      · simp [Function.update, hi]

/-- Coordinatewise `cellInterp` difference bound along a single coordinate `j` within a cell `k`:
if `‖g (cubeVertex h k ε)‖ ≤ M` for every corner `ε`, and `t₁, t₂ ∈ [0, 1]^n` agree outside `j`,
then `‖cellInterp h g k t₁ - cellInterp h g k t₂‖ ≤ 2 * M * |t₁ j - t₂ j|`. -/
private lemma norm_cellInterp_sub_update_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : ℝ) (g : (Fin n → ℝ) → E) (k : Fin n → ℤ) {M : ℝ}
    (hM : ∀ ε : Fin n → Bool, ‖g (cubeVertex h k ε)‖ ≤ M)
    (t : Fin n → ℝ) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (j : Fin n) {a b : ℝ} :
    ‖cellInterp h g k (Function.update t j a) - cellInterp h g k (Function.update t j b)‖ ≤
      2 * M * |a - b| := by
  classical
  have hdiff : cellInterp h g k (Function.update t j a) -
      cellInterp h g k (Function.update t j b) =
      ∑ ε : Fin n → Bool,
        (cubeWeight (Function.update t j a) ε - cubeWeight (Function.update t j b) ε) •
          g (cubeVertex h k ε) := by
    rw [cellInterp_def, cellInterp_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ε _ ↦ (sub_smul _ _ _).symm
  rw [hdiff]
  have hfac : ∀ ε : Fin n → Bool,
      |cubeWeight (Function.update t j a) ε - cubeWeight (Function.update t j b) ε| =
        |a - b| * (∏ i ∈ Finset.univ.erase j, if ε i then t i else 1 - t i) := fun ε ↦ by
    rw [cubeWeight_def, cubeWeight_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hprod_eq :
        (∏ i ∈ Finset.univ.erase j, if ε i then Function.update t j a i else
            1 - Function.update t j a i) =
          ∏ i ∈ Finset.univ.erase j, if ε i then t i else 1 - t i :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp [Function.update, Finset.ne_of_mem_erase hi]
    have hprod_eq' :
        (∏ i ∈ Finset.univ.erase j, if ε i then Function.update t j b i else
            1 - Function.update t j b i) =
          ∏ i ∈ Finset.univ.erase j, if ε i then t i else 1 - t i :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp [Function.update, Finset.ne_of_mem_erase hi]
    rw [hprod_eq, hprod_eq', ← sub_mul, abs_mul]
    have hnn : 0 ≤ ∏ i ∈ Finset.univ.erase j, if ε i then t i else 1 - t i :=
      Finset.prod_nonneg fun i _ ↦ by cases ε i <;> simp [ht0 i, sub_nonneg.mpr (ht1 i)]
    rw [abs_of_nonneg hnn]
    congr 1
    cases hε : ε j
    · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self]
      rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]
    · simp
  have hsum_rest : ∑ ε : Fin n → Bool,
      (∏ i ∈ Finset.univ.erase j, if ε i then t i else 1 - t i) = 2 := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ε : Fin n → Bool ↦ ε j = true)
      (fun ε ↦ ∏ i ∈ Finset.univ.erase j, if ε i then t i else 1 - t i)).symm
    have htrue_sum : ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → Bool ↦ ε j = true),
        (∏ i ∈ Finset.univ.erase j, if ε i then t i else 1 - t i) = 1 := by
      have hconst := sum_cubeWeight (Function.update t j 1)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ε : Fin n → Bool ↦ ε j = true)] at hconst
      have hzero : ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → Bool ↦ ¬ ε j = true),
          cubeWeight (Function.update t j 1) ε = 0 :=
        Finset.sum_eq_zero fun ε hε ↦ by
          have hf : ε j = false := by
            have := (Finset.mem_filter.mp hε).2
            cases hval : ε j <;> simp_all
          rw [cubeWeight_def]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hf])
      rw [hzero, add_zero] at hconst
      calc ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → Bool ↦ ε j = true),
              (∏ i ∈ Finset.univ.erase j, if ε i then t i else 1 - t i)
          = ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → Bool ↦ ε j = true),
              cubeWeight (Function.update t j 1) ε := by
            refine Finset.sum_congr rfl fun ε hε ↦ ?_
            have ht : ε j = true := (Finset.mem_filter.mp hε).2
            rw [cubeWeight_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [ht, ↓reduceIte, Function.update_self, one_mul]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hij : i ≠ j := Finset.ne_of_mem_erase hi
            simp only [Function.update, hij, ↓reduceDIte]
        _ = 1 := hconst
    have hfalse_sum : ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → Bool ↦ ¬ ε j = true),
        (∏ i ∈ Finset.univ.erase j, if ε i then t i else 1 - t i) = 1 := by
      have hconst := sum_cubeWeight (Function.update t j 0)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ε : Fin n → Bool ↦ ε j = true)] at hconst
      have hzero : ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → Bool ↦ ε j = true),
          cubeWeight (Function.update t j 0) ε = 0 :=
        Finset.sum_eq_zero fun ε hε ↦ by
          have ht : ε j = true := (Finset.mem_filter.mp hε).2
          rw [cubeWeight_def]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ht])
      rw [hzero, zero_add] at hconst
      calc ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → Bool ↦ ¬ ε j = true),
              (∏ i ∈ Finset.univ.erase j, if ε i then t i else 1 - t i)
          = ∑ ε ∈ Finset.univ.filter (fun ε : Fin n → Bool ↦ ¬ ε j = true),
              cubeWeight (Function.update t j 0) ε := by
            refine Finset.sum_congr rfl fun ε hε ↦ ?_
            have hf : ε j = false := by
              have := (Finset.mem_filter.mp hε).2
              cases hval : ε j <;> simp_all
            rw [cubeWeight_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [hf, Bool.false_eq_true, ↓reduceIte, Function.update_self, sub_zero, one_mul]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hij : i ≠ j := Finset.ne_of_mem_erase hi
            simp only [Function.update, hij, ↓reduceDIte]
        _ = 1 := hconst
    linarith
  calc ‖∑ ε : Fin n → Bool,
          (cubeWeight (Function.update t j a) ε - cubeWeight (Function.update t j b) ε) •
            g (cubeVertex h k ε)‖
      ≤ ∑ ε : Fin n → Bool,
          ‖(cubeWeight (Function.update t j a) ε - cubeWeight (Function.update t j b) ε) •
            g (cubeVertex h k ε)‖ := norm_sum_le _ _
    _ ≤ ∑ ε : Fin n → Bool,
          (|a - b| * (∏ i ∈ Finset.univ.erase j, if ε i then t i else 1 - t i)) * M := by
          refine Finset.sum_le_sum fun ε _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, hfac ε]
          exact mul_le_mul_of_nonneg_left (hM ε) (by
            refine mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ ↦ ?_)
            cases ε i <;> simp [ht0 i, sub_nonneg.mpr (ht1 i)])
    _ = |a - b| * (∑ ε : Fin n → Bool,
          ∏ i ∈ Finset.univ.erase j, if ε i then t i else 1 - t i) * M := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = 2 * M * |a - b| := by rw [hsum_rest]; ring

/-- One-dimensional Lipschitz bound for `cubeInterp` when varying a single coordinate `j` between
`u ≤ v` inside a bounded box where all relevant grid vertices satisfy `‖g v‖ ≤ M`. -/
private lemma norm_cubeInterp_sub_update_le_of_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h M : ℝ} (hh : 0 < h) (g : (Fin n → ℝ) → E)
    (x : Fin n → ℝ) (j : Fin n) {u v : ℝ} (huv : u ≤ v)
    (hbound : ∀ m : ℤ, ⌊u / h⌋ ≤ m → m ≤ ⌊v / h⌋ →
      ∀ ε : Fin n → Bool,
        ‖g (cubeVertex h (Function.update (fun i ↦ ⌊x i / h⌋) j m) ε)‖ ≤ M) :
    ‖cubeInterp h g (Function.update x j v) - cubeInterp h g (Function.update x j u)‖ ≤
      (2 * M / h) * (v - u) := by
  classical
  set k0 : Fin n → ℤ := fun i ↦ ⌊x i / h⌋
  set t0 : Fin n → ℝ := fun i ↦ x i / h - (⌊x i / h⌋ : ℝ)
  have ht0_0 : ∀ i, 0 ≤ t0 i := fun i ↦ sub_nonneg.mpr (Int.floor_le _)
  have ht0_1 : ∀ i, t0 i ≤ 1 := fun i ↦ le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))
  have hku_le_kv : ⌊u / h⌋ ≤ ⌊v / h⌋ := Int.floor_mono (div_le_div_of_nonneg_right huv hh.le)
  have hrew : ∀ w : ℝ, cubeInterp h g (Function.update x j w) =
      cellInterp h g (Function.update k0 j ⌊w / h⌋)
        (Function.update t0 j (w / h - (⌊w / h⌋ : ℝ))) := fun w ↦ by
    rw [cubeInterp_def]
    congr 1 <;> ext i <;> by_cases hi : i = j <;> simp [k0, t0, Function.update, hi]
  rw [hrew v, hrew u]
  -- Induction on the integer cell gap `d = (⌊v / h⌋ - ⌊u / h⌋).toNat`.
  suffices hgen : ∀ (d : ℕ) (mu : ℤ) (a b : ℝ),
      0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      (d = 0 → a ≤ b) →
      (∀ m : ℤ, mu ≤ m → m ≤ mu + d →
        ∀ ε : Fin n → Bool, ‖g (cubeVertex h (Function.update k0 j m) ε)‖ ≤ M) →
      ‖cellInterp h g (Function.update k0 j (mu + d)) (Function.update t0 j b) -
        cellInterp h g (Function.update k0 j mu) (Function.update t0 j a)‖ ≤
        2 * M * ((d : ℝ) + b - a) by
    have hd_nonneg : 0 ≤ ⌊v / h⌋ - ⌊u / h⌋ := sub_nonneg.mpr hku_le_kv
    set d : ℕ := (⌊v / h⌋ - ⌊u / h⌋).toNat
    have hd_eq : (d : ℤ) = ⌊v / h⌋ - ⌊u / h⌋ := Int.toNat_of_nonneg hd_nonneg
    have hkv_eq : ⌊v / h⌋ = ⌊u / h⌋ + d := by omega
    have hmain := hgen d ⌊u / h⌋ (u / h - ⌊u / h⌋) (v / h - ⌊v / h⌋)
      (sub_nonneg.mpr (Int.floor_le _))
      (le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)))
      (sub_nonneg.mpr (Int.floor_le _))
      (le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)))
      (fun hd0 ↦ by
        have hfl : ⌊v / h⌋ = ⌊u / h⌋ := by omega
        rw [hfl]
        exact sub_le_sub_right (div_le_div_of_nonneg_right huv hh.le) _)
      (fun m hm1 hm2 ε ↦ hbound m hm1 (by omega) ε)
    rw [← hkv_eq] at hmain
    have hcast : ((d : ℝ) + (v / h - (⌊v / h⌋ : ℝ)) - (u / h - (⌊u / h⌋ : ℝ))) = (v - u) / h := by
      have hzd : (d : ℝ) = (⌊v / h⌋ : ℝ) - (⌊u / h⌋ : ℝ) := by exact_mod_cast hd_eq
      rw [hzd]; field_simp [hh.ne']; ring
    rw [hcast] at hmain
    calc ‖cellInterp h g (Function.update k0 j ⌊v / h⌋)
              (Function.update t0 j (v / h - ↑⌊v / h⌋)) -
            cellInterp h g (Function.update k0 j ⌊u / h⌋)
              (Function.update t0 j (u / h - ↑⌊u / h⌋))‖
        ≤ 2 * M * ((v - u) / h) := hmain
      _ = 2 * M / h * (v - u) := by ring
  intro d
  induction d with
  | zero =>
    intro mu a b _ _ _ _ hab hbd
    simp only [Nat.cast_zero, add_zero, zero_add]
    have hstep := norm_cellInterp_sub_update_le h g (Function.update k0 j mu)
      (hbd mu le_rfl (by omega)) t0 ht0_0 ht0_1 j (a := b) (b := a)
    rwa [abs_of_nonneg (sub_nonneg.mpr (hab rfl))] at hstep
  | succ d ih =>
    intro mu a b ha0 ha1 hb0 hb1 _ hbd
    have hbd_tail : ∀ m : ℤ, mu + 1 ≤ m → m ≤ (mu + 1) + d →
        ∀ ε : Fin n → Bool, ‖g (cubeVertex h (Function.update k0 j m) ε)‖ ≤ M :=
      fun m hm1 hm2 ε ↦ hbd m (by omega) (by omega) ε
    have hstep_ih := ih (mu + 1) 0 b le_rfl zero_le_one hb0 hb1 (fun _ ↦ hb0) hbd_tail
    have hstep_first := norm_cellInterp_sub_update_le h g (Function.update k0 j mu)
      (hbd mu le_rfl (by omega)) t0 ht0_0 ht0_1 j (a := 1) (b := a)
    rw [abs_of_nonneg (sub_nonneg.mpr ha1)] at hstep_first
    have hglue : cellInterp h g (Function.update k0 j mu) (Function.update t0 j 1) =
        cellInterp h g (Function.update k0 j (mu + 1)) (Function.update t0 j 0) := by
      have hg := cellInterp_update_one_eq_zero h g (Function.update k0 j mu) t0 j
      simpa only [Function.update_idem, Function.update_self] using hg
    have hidx : (mu + (d + 1 : ℕ) : ℤ) = (mu + 1) + (d : ℕ) := by push_cast; ring
    rw [hidx]
    calc ‖cellInterp h g (Function.update k0 j ((mu + 1) + d)) (Function.update t0 j b) -
            cellInterp h g (Function.update k0 j mu) (Function.update t0 j a)‖
        = ‖(cellInterp h g (Function.update k0 j ((mu + 1) + d)) (Function.update t0 j b) -
              cellInterp h g (Function.update k0 j (mu + 1)) (Function.update t0 j 0)) +
            (cellInterp h g (Function.update k0 j mu) (Function.update t0 j 1) -
              cellInterp h g (Function.update k0 j mu) (Function.update t0 j a))‖ := by
              rw [hglue, sub_add_sub_cancel]
      _ ≤ ‖cellInterp h g (Function.update k0 j ((mu + 1) + d)) (Function.update t0 j b) -
              cellInterp h g (Function.update k0 j (mu + 1)) (Function.update t0 j 0)‖ +
            ‖cellInterp h g (Function.update k0 j mu) (Function.update t0 j 1) -
              cellInterp h g (Function.update k0 j mu) (Function.update t0 j a)‖ := norm_add_le _ _
      _ ≤ 2 * M * ((d : ℝ) + b - 0) + 2 * M * (1 - a) := add_le_add hstep_ih hstep_first
      _ = 2 * M * (((d + 1 : ℕ) : ℝ) + b - a) := by push_cast; ring

/-- Symmetric single-coordinate Lipschitz bound for `cubeInterp` inside a bounded box. -/
private lemma norm_cubeInterp_sub_update_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h M : ℝ} (hh : 0 < h) (g : (Fin n → ℝ) → E)
    (x : Fin n → ℝ) (j : Fin n) {u v : ℝ}
    (hbound : ∀ m : ℤ, ⌊min u v / h⌋ ≤ m → m ≤ ⌊max u v / h⌋ →
      ∀ ε : Fin n → Bool,
        ‖g (cubeVertex h (Function.update (fun i ↦ ⌊x i / h⌋) j m) ε)‖ ≤ M) :
    ‖cubeInterp h g (Function.update x j u) - cubeInterp h g (Function.update x j v)‖ ≤
      (2 * M / h) * |u - v| := by
  rcases le_total u v with huv | hvu
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    refine norm_cubeInterp_sub_update_le_of_le hh g x j huv fun m hm1 hm2 ε ↦ ?_
    exact hbound m (by rwa [min_eq_left huv]) (by rwa [max_eq_right huv]) ε
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    refine norm_cubeInterp_sub_update_le_of_le hh g x j hvu fun m hm1 hm2 ε ↦ ?_
    exact hbound m (by rwa [min_eq_right hvu]) (by rwa [max_eq_left hvu]) ε

/-- Pointwise norm bound for `cubeInterp`: since the multilinear weights form a convex
combination, `‖cubeInterp h g x‖` is bounded by any upper bound `M` on the corner values
`‖g (cubeVertex h (fun i ↦ ⌊x i / h⌋) ε)‖`. -/
theorem norm_cubeInterp_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (g : (Fin n → ℝ) → E) (x : Fin n → ℝ) {M : ℝ}
    (hM : ∀ ε : Fin n → Bool, ‖g (cubeVertex h (fun i ↦ ⌊x i / h⌋) ε)‖ ≤ M) :
    ‖cubeInterp h g x‖ ≤ M := by
  set t : Fin n → ℝ := fun i ↦ x i / h - (⌊x i / h⌋ : ℝ)
  have ht0 : ∀ i, 0 ≤ t i := fun i ↦ sub_nonneg.mpr (Int.floor_le _)
  have ht1 : ∀ i, t i ≤ 1 := fun i ↦ le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))
  rw [cubeInterp_def, cellInterp_def]
  calc ‖∑ ε : Fin n → Bool, cubeWeight t ε • g (cubeVertex h (fun i ↦ ⌊x i / h⌋) ε)‖
      ≤ ∑ ε : Fin n → Bool, ‖cubeWeight t ε • g (cubeVertex h (fun i ↦ ⌊x i / h⌋) ε)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ ε : Fin n → Bool, cubeWeight t ε * M := by
          refine Finset.sum_le_sum fun ε _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cubeWeight_nonneg ht0 ht1 ε)]
          exact mul_le_mul_of_nonneg_left (hM ε) (cubeWeight_nonneg ht0 ht1 ε)
    _ = (∑ ε : Fin n → Bool, cubeWeight t ε) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [sum_cubeWeight, one_mul]

/-- Convex-combination error bound: `‖cubeInterp h g x - y‖` is bounded by any uniform bound `δ`
on the corner deviations `‖g (cubeVertex h (fun i ↦ ⌊x i / h⌋) ε) - y‖`. -/
theorem norm_cubeInterp_sub_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (g : (Fin n → ℝ) → E) (x : Fin n → ℝ) (y : E) {δ : ℝ}
    (hδ : ∀ ε : Fin n → Bool, ‖g (cubeVertex h (fun i ↦ ⌊x i / h⌋) ε) - y‖ ≤ δ) :
    ‖cubeInterp h g x - y‖ ≤ δ := by
  have heq : cubeInterp h g x - y = cubeInterp h (fun z ↦ g z - y) x := by
    rw [cubeInterp_def, cellInterp_def, cubeInterp_def, cellInterp_def]
    have hy : y = ∑ ε : Fin n → Bool, cubeWeight (fun i ↦ x i / h - (⌊x i / h⌋ : ℝ)) ε • y := by
      rw [← Finset.sum_smul, sum_cubeWeight, one_smul]
    conv_lhs => rw [hy]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ε _ ↦ (smul_sub _ _ _).symm
  rw [heq]
  exact norm_cubeInterp_le h (fun z ↦ g z - y) x hδ

/-- Every vertex of the grid cube containing `x` lies within coordinate distance `h` of `x`. -/
theorem abs_cubeVertex_sub_le {n : ℕ} {h : ℝ} (hh : 0 < h) (x : Fin n → ℝ)
    (ε : Fin n → Bool) (i : Fin n) :
    |cubeVertex h (fun j ↦ ⌊x j / h⌋) ε i - x i| ≤ h := by
  rw [cubeVertex_apply]
  have hfl : (⌊x i / h⌋ : ℝ) ≤ x i / h := Int.floor_le _
  have hlt : x i / h < (⌊x i / h⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hmul1 : h * (⌊x i / h⌋ : ℝ) ≤ x i := by
    have := mul_le_mul_of_nonneg_left hfl hh.le
    rwa [mul_div_cancel₀ _ hh.ne'] at this
  have hmul2 : x i < h * ((⌊x i / h⌋ : ℝ) + 1) := by
    have := mul_lt_mul_of_pos_left hlt hh
    rwa [mul_div_cancel₀ _ hh.ne'] at this
  cases hε : ε i
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, abs_le]
    constructor <;> linarith
  · simp only [↓reduceIte, Int.cast_add, Int.cast_one, abs_le]
    constructor <;> linarith

/-- Explicit Lipschitz bound for `cubeInterp h g` on the box `[-R, R]^n`: if all grid vertices
with integer coordinates in `[⌊-R/h⌋, ⌊R/h⌋ + 1]` satisfy `‖g v‖ ≤ M` (`M ≥ 0`), then for any
`x, y ∈ [-R, R]^n`, `‖cubeInterp h g x - cubeInterp h g y‖ ≤ (2 * n * M / h) * dist x y`. -/
theorem norm_cubeInterp_sub_le_of_box {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h R M : ℝ} (hh : 0 < h) (hM0 : 0 ≤ M) (g : (Fin n → ℝ) → E)
    (hbound : ∀ k : Fin n → ℤ, (∀ i, ⌊-R / h⌋ ≤ k i ∧ k i ≤ ⌊R / h⌋) →
      ∀ ε : Fin n → Bool, ‖g (cubeVertex h k ε)‖ ≤ M)
    {x y : Fin n → ℝ} (hx : ∀ i, |x i| ≤ R) (hy : ∀ i, |y i| ≤ R) :
    ‖cubeInterp h g x - cubeInterp h g y‖ ≤ (2 * (n : ℝ) * M / h) * dist x y := by
  -- Telescope one coordinate at a time from `y` to `x`.
  let z : ℕ → Fin n → ℝ := fun r i ↦ if i.val < r then x i else y i
  have hz0 : z 0 = y := by ext i; simp [z]
  have hzn : z n = x := by ext i; simp [z, i.isLt]
  have hz_box : ∀ r i, |z r i| ≤ R := fun r i ↦ by
    dsimp [z]; split_ifs
    · exact hx i
    · exact hy i
  have hstep : ∀ (j : Fin n),
      ‖cubeInterp h g (z (j.val + 1)) - cubeInterp h g (z j.val)‖ ≤
        (2 * M / h) * |x j - y j| := fun j ↦ by
    have hupd1 : z (j.val + 1) = Function.update (z j.val) j (x j) := by
      ext i; by_cases hij : i = j
      · subst hij; simp [z]
      · have hne : i.val ≠ j.val := fun hval ↦ hij (Fin.ext hval)
        simp only [z, Function.update, hij, ↓reduceDIte]
        have hiff : i.val < j.val + 1 ↔ i.val < j.val := by omega
        simp [hiff]
    have hupd2 : z j.val = Function.update (z j.val) j (y j) := by
      ext i; by_cases hij : i = j
      · subst hij; simp [z]
      · simp [Function.update, hij]
    have hstep' :
        ‖cubeInterp h g (Function.update (z j.val) j (x j)) -
          cubeInterp h g (Function.update (z j.val) j (y j))‖ ≤ (2 * M / h) * |x j - y j| := by
      refine norm_cubeInterp_sub_update_le hh g (z j.val) j fun m hm1 hm2 ε ↦ ?_
      refine hbound _ (fun i ↦ ?_) ε
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self]
        have hmin : -R ≤ min (x i) (y i) := le_min (abs_le.mp (hx i)).1 (abs_le.mp (hy i)).1
        have hmax : max (x i) (y i) ≤ R := max_le (abs_le.mp (hx i)).2 (abs_le.mp (hy i)).2
        exact ⟨(Int.floor_mono (div_le_div_of_nonneg_right hmin hh.le)).trans hm1,
          hm2.trans (Int.floor_mono (div_le_div_of_nonneg_right hmax hh.le))⟩
      · simp only [Function.update, hij, ↓reduceDIte]
        have hzi := abs_le.mp (hz_box j.val i)
        exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hzi.1 hh.le),
          Int.floor_mono (div_le_div_of_nonneg_right hzi.2 hh.le)⟩
    rwa [← hupd1, ← hupd2] at hstep'
  have htele : cubeInterp h g x - cubeInterp h g y =
      ∑ j : Fin n, (cubeInterp h g (z (j.val + 1)) - cubeInterp h g (z j.val)) := by
    rw [← hzn, ← hz0, Fin.sum_univ_eq_sum_range (fun r ↦ cubeInterp h g (z (r + 1)) -
      cubeInterp h g (z r)) n, Finset.sum_range_sub (fun r ↦ cubeInterp h g (z r))]
  rw [htele]
  calc ‖∑ j : Fin n, (cubeInterp h g (z (j.val + 1)) - cubeInterp h g (z j.val))‖
      ≤ ∑ j : Fin n, ‖cubeInterp h g (z (j.val + 1)) - cubeInterp h g (z j.val)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j : Fin n, (2 * M / h) * dist x y := by
          refine Finset.sum_le_sum fun j _ ↦ (hstep j).trans ?_
          exact mul_le_mul_of_nonneg_left
            (by rw [← Real.dist_eq]; exact dist_le_pi_dist x y j) (by positivity)
    _ = (2 * (n : ℝ) * M / h) * dist x y := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Every clamped multilinear cube interpolation `cubeInterp h g ∘ clampCoord R` is globally
bounded on `Fin n → ℝ` (for `h > 0`, `R ≥ 0`), with no regularity assumptions on `g`. -/
theorem exists_bound_cubeInterp_comp_clampCoord {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R) (g : (Fin n → ℝ) → E) :
    ∃ M ≥ 0, ∀ x : Fin n → ℝ, ‖cubeInterp h g (clampCoord R x)‖ ≤ M := by
  classical
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc ⌊-R / h⌋ ⌊R / h⌋
  let vals : Finset ℝ :=
    (S ×ˢ (Finset.univ : Finset (Fin n → Bool))).image fun p ↦ ‖g (cubeVertex h p.1 p.2)‖
  let M : ℝ := vals.fold max 0 id
  have hM0 : 0 ≤ M := (Finset.le_fold_max (s := vals) (b := 0) (f := id) 0).mpr (Or.inl le_rfl)
  have hM_le : ∀ k ∈ S, ∀ ε : Fin n → Bool, ‖g (cubeVertex h k ε)‖ ≤ M := fun k hk ε ↦ by
    have hmem : ‖g (cubeVertex h k ε)‖ ∈ vals :=
      Finset.mem_image.mpr ⟨(k, ε), Finset.mem_product.mpr ⟨hk, Finset.mem_univ ε⟩, rfl⟩
    exact (Finset.le_fold_max (s := vals) (b := 0) (f := id) _).mpr (Or.inr ⟨_, hmem, le_rfl⟩)
  refine ⟨M, hM0, fun x ↦ norm_cubeInterp_le h g (clampCoord R x) fun ε ↦ hM_le _ ?_ ε⟩
  rw [Fintype.mem_piFinset]
  intro i
  have hxi := abs_le.mp (abs_clampCoord_le hR x i)
  exact Finset.mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right hxi.1 hh.le),
    Int.floor_mono (div_le_div_of_nonneg_right hxi.2 hh.le)⟩

/-- Every clamped multilinear cube interpolation `cubeInterp h g ∘ clampCoord R` is globally
Lipschitz on `Fin n → ℝ` (for `h > 0`, `R ≥ 0`), with no regularity assumptions on `g`. -/
theorem exists_lipschitzWith_cubeInterp_comp_clampCoord {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R) (g : (Fin n → ℝ) → E) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ cubeInterp h g (clampCoord R x)) := by
  classical
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc ⌊-R / h⌋ ⌊R / h⌋
  let vals : Finset ℝ :=
    (S ×ˢ (Finset.univ : Finset (Fin n → Bool))).image fun p ↦ ‖g (cubeVertex h p.1 p.2)‖
  let M : ℝ := vals.fold max 0 id
  have hM0 : 0 ≤ M := (Finset.le_fold_max (s := vals) (b := 0) (f := id) 0).mpr (Or.inl le_rfl)
  have hM_le : ∀ k : Fin n → ℤ, (∀ i, ⌊-R / h⌋ ≤ k i ∧ k i ≤ ⌊R / h⌋) →
      ∀ ε : Fin n → Bool, ‖g (cubeVertex h k ε)‖ ≤ M := fun k hk ε ↦ by
    have hkS : k ∈ S := Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (hk i)
    have hmem : ‖g (cubeVertex h k ε)‖ ∈ vals :=
      Finset.mem_image.mpr ⟨(k, ε), Finset.mem_product.mpr ⟨hkS, Finset.mem_univ ε⟩, rfl⟩
    exact (Finset.le_fold_max (s := vals) (b := 0) (f := id) _).mpr (Or.inr ⟨_, hmem, le_rfl⟩)
  let K : ℝ≥0 := ⟨2 * (n : ℝ) * M / h, by positivity⟩
  refine ⟨K, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm]
  calc ‖cubeInterp h g (clampCoord R x) - cubeInterp h g (clampCoord R y)‖
      ≤ (2 * (n : ℝ) * M / h) * dist (clampCoord R x) (clampCoord R y) :=
          norm_cubeInterp_sub_le_of_box hh hM0 g hM_le
            (abs_clampCoord_le hR x) (abs_clampCoord_le hR y)
    _ ≤ (K : ℝ) * dist x y := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcl := lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_clampCoord (n := n) R) x y
          simpa using hcl

end CubeInterp

/-! ### Finite-Mode Coordinate Projection and Embedding -/

section CoordMaps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H)

/-- Continuous linear projection onto the first `n` basis coordinates `x ↦ (⟨b_i, x⟩)_{i < n}`
in `Fin n → ℝ` (with the `ℓ∞` norm). -/
noncomputable def coordProj (n : ℕ) : H →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin n ↦ innerSL ℝ (b i.val)

theorem coordProj_def (n : ℕ) :
    b.coordProj n = ContinuousLinearMap.pi fun i : Fin n ↦ innerSL ℝ (b i.val) := rfl

@[simp, grind =]
theorem coordProj_apply (n : ℕ) (x : H) (i : Fin n) :
    b.coordProj n x i = b.repr x i.val := by
  rw [coordProj_def, ContinuousLinearMap.pi_apply, innerSL_apply_apply, b.repr_apply_apply]

/-- Contraction bound `‖b.coordProj n‖ ≤ 1`: each coordinate `|⟨b_i, x⟩| ≤ ‖x‖`. -/
theorem norm_coordProj_le_one (n : ℕ) : ‖b.coordProj n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  rw [coordProj_apply, b.repr_apply_apply]
  calc ‖⟪b i.val, x⟫_ℝ‖ ≤ ‖b i.val‖ * ‖x‖ := norm_inner_le_norm _ _
    _ = ‖x‖ := by rw [b.orthonormal.1 i.val, one_mul]

/-- Coordinate embedding `(Fin n → ℝ) → H` sending `v ↦ ∑ i : Fin n, v i • b i.val`. -/
noncomputable def coordEmbed (n : ℕ) (v : Fin n → ℝ) : H :=
  ∑ i : Fin n, v i • b i.val

theorem coordEmbed_def (n : ℕ) (v : Fin n → ℝ) :
    b.coordEmbed n v = ∑ i : Fin n, v i • b i.val := rfl

/-- Compatibility `b.coordEmbed n (b.coordProj n x) = b.galerkinProj n x`. -/
@[simp, grind =]
theorem coordEmbed_coordProj (n : ℕ) (x : H) :
    b.coordEmbed n (b.coordProj n x) = b.galerkinProj n x := by
  rw [coordEmbed_def, b.galerkinProj_eq_sum n x]
  simp_rw [coordProj_apply]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ b.repr x k • b k) n

/-- Exact Euclidean norm formula
`‖b.coordEmbed n v - b.coordEmbed n w‖ ^ 2 = ∑ i, (v i - w i) ^ 2`. -/
theorem norm_coordEmbed_sub_sq (n : ℕ) (v w : Fin n → ℝ) :
    ‖b.coordEmbed n v - b.coordEmbed n w‖ ^ 2 = ∑ i : Fin n, (v i - w i) ^ 2 := by
  have hsub : b.coordEmbed n v - b.coordEmbed n w = ∑ i : Fin n, (v i - w i) • b i.val := by
    rw [coordEmbed_def, coordEmbed_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
  rw [hsub]
  have hortho : Orthonormal ℝ (fun i : Fin n ↦ b i.val) :=
    b.orthonormal.comp Fin.val Fin.val_injective
  rw [← real_inner_self_eq_norm_sq, hortho.inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [conj_trivial]; ring

/-- `ℓ∞`-to-`H` Lipschitz bound for `coordEmbed`:
`‖b.coordEmbed n v - b.coordEmbed n w‖ ≤ √n * dist v w`. -/
theorem norm_coordEmbed_sub_le (n : ℕ) (v w : Fin n → ℝ) :
    ‖b.coordEmbed n v - b.coordEmbed n w‖ ≤ Real.sqrt n * dist v w := by
  have hsq : ‖b.coordEmbed n v - b.coordEmbed n w‖ ^ 2 ≤ (Real.sqrt n * dist v w) ^ 2 := by
    rw [b.norm_coordEmbed_sub_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ i : Fin n, (v i - w i) ^ 2
        ≤ ∑ _i : Fin n, (dist v w) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle : |v i - w i| ≤ dist v w := by
              rw [← Real.dist_eq]; exact dist_le_pi_dist v w i
            have h2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
            rwa [sq_abs] at h2
      _ = (n : ℝ) * (dist v w) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg) hsq

/-- Uniform convergence of spectral Galerkin projections `b.galerkinProj n x → x` on every
compact subset `K ⊆ H`. -/
theorem tendstoUniformlyOn_galerkinProj {K : Set H} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ b.galerkinProj n x) id atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨t, _, ht_fin, ht⟩ := hK.finite_cover_balls (show 0 < ε / 3 by linarith)
  have hN : ∀ y ∈ t, ∃ N : ℕ, ∀ n ≥ N, dist (b.galerkinProj n y) y < ε / 3 := fun y _ ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (b.tendsto_galerkinProj y) (ε / 3) (by linarith)
    exact ⟨N, hN⟩
  classical
  let tf : Finset H := ht_fin.toFinset
  choose N hN using fun y : tf ↦ hN y.1 (ht_fin.mem_toFinset.mp y.2)
  let N₀ : ℕ := tf.attach.sup N
  filter_upwards [eventually_ge_atTop N₀] with n hn x hx
  obtain ⟨y, hy_t, hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
  rw [Metric.mem_ball] at hxy
  have hy_tf : y ∈ tf := ht_fin.mem_toFinset.mpr hy_t
  have hny : dist (b.galerkinProj n y) y < ε / 3 :=
    hN ⟨y, hy_tf⟩ n ((Finset.le_sup (f := N) (Finset.mem_attach tf ⟨y, hy_tf⟩)).trans hn)
  have hproj : dist (b.galerkinProj n x) (b.galerkinProj n y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    calc ‖b.galerkinProj n (x - y)‖ ≤ ‖b.galerkinProj n‖ * ‖x - y‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right (b.norm_galerkinProj_le_one n) (norm_nonneg _)
      _ = ‖x - y‖ := one_mul _
  rw [dist_comm]
  calc dist (b.galerkinProj n x) (id x)
      = dist (b.galerkinProj n x) x := rfl
    _ ≤ dist (b.galerkinProj n x) (b.galerkinProj n y) +
          dist (b.galerkinProj n y) y + dist y x := by
          have h1 := dist_triangle (b.galerkinProj n x) (b.galerkinProj n y) x
          have h2 := dist_triangle (b.galerkinProj n y) y x
          linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [dist_comm y x]; linarith [hproj, hny, hxy]
    _ = ε := by ring

end CoordMaps

/-! ### Alex Ravsky's Bounded Lipschitz Approximation on Hilbert Spaces -/

section RavskyApprox

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit mesh size `h_n = 1 / (n + 1)^2` used in `ravskyApprox`, chosen so the cube diagonal
`h_n * √n` tends to `0` as `n → ∞`. -/
noncomputable def ravskyMesh (n : ℕ) : ℝ :=
  1 / ((n + 1 : ℝ) ^ 2)

theorem ravskyMesh_def (n : ℕ) : ravskyMesh n = 1 / ((n + 1 : ℝ) ^ 2) := rfl

theorem ravskyMesh_pos (n : ℕ) : 0 < ravskyMesh n := by
  rw [ravskyMesh_def]; positivity

/-- Diagonal upper bound `ravskyMesh n * √n ≤ 1 / (n + 1)`. -/
theorem ravskyMesh_mul_sqrt_le (n : ℕ) :
    ravskyMesh n * Real.sqrt n ≤ 1 / (n + 1 : ℝ) := by
  rw [ravskyMesh_def]
  have h1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hsqrt : Real.sqrt n ≤ (n + 1 : ℝ) := by
    have hsq : (Real.sqrt n) ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero h1.le hsq
  calc 1 / (n + 1 : ℝ) ^ 2 * Real.sqrt n
      ≤ 1 / (n + 1 : ℝ) ^ 2 * (n + 1 : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = 1 / (n + 1 : ℝ) := by field_simp [h1.ne']

/-- Alex Ravsky's explicit `n`-th bounded Lipschitz approximant of `f : H → E` relative to a
countable Hilbert basis `b : HilbertBasis ℕ ℝ H`: project onto the first `n` modes, clamp each
coordinate to `[-(n + 1), n + 1]`, and apply multilinear cube interpolation of mesh
`ravskyMesh n = 1 / (n + 1)^2` to `f ∘ b.coordEmbed n`. -/
noncomputable def ravskyApprox (b : HilbertBasis ℕ ℝ H) (f : H → E) (n : ℕ) (x : H) : E :=
  cubeInterp (ravskyMesh n) (fun v ↦ f (b.coordEmbed n v))
    (clampCoord (n + 1 : ℝ) (b.coordProj n x))

theorem ravskyApprox_def (b : HilbertBasis ℕ ℝ H) (f : H → E) (n : ℕ) (x : H) :
    b.ravskyApprox f n x =
      cubeInterp (ravskyMesh n) (fun v ↦ f (b.coordEmbed n v))
        (clampCoord (n + 1 : ℝ) (b.coordProj n x)) := rfl

/-- Each Ravsky approximant `b.ravskyApprox f n` is globally bounded on `H`. -/
theorem exists_bound_ravskyApprox (b : HilbertBasis ℕ ℝ H) (f : H → E) (n : ℕ) :
    ∃ M ≥ 0, ∀ x : H, ‖b.ravskyApprox f n x‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_cubeInterp_comp_clampCoord (ravskyMesh_pos n)
    (show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity) (fun v ↦ f (b.coordEmbed n v))
  exact ⟨M, hM0, fun x ↦ hM (b.coordProj n x)⟩

/-- Preservation of a global uniform norm bound: if `‖f x‖ ≤ M` for all `x : H`, then
`‖b.ravskyApprox f n x‖ ≤ M` for all `n : ℕ` and `x : H`. -/
theorem norm_ravskyApprox_le (b : HilbertBasis ℕ ℝ H) {f : H → E} {M : ℝ}
    (hf : ∀ x : H, ‖f x‖ ≤ M) (n : ℕ) (x : H) :
    ‖b.ravskyApprox f n x‖ ≤ M :=
  norm_cubeInterp_le _ _ _ fun _ ↦ hf _

/-- Each Ravsky approximant `b.ravskyApprox f n` is globally Lipschitz on `H`. -/
theorem exists_lipschitzWith_ravskyApprox (b : HilbertBasis ℕ ℝ H) (f : H → E) (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (b.ravskyApprox f n) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_cubeInterp_comp_clampCoord (ravskyMesh_pos n)
    (show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity) (fun v ↦ f (b.coordEmbed n v))
  refine ⟨K, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have h1 := lipschitzWith_iff_dist_le_mul.mp hK (b.coordProj n x) (b.coordProj n y)
  have h2 : dist (b.coordProj n x) (b.coordProj n y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    calc ‖b.coordProj n (x - y)‖ ≤ ‖b.coordProj n‖ * ‖x - y‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right (b.norm_coordProj_le_one n) (norm_nonneg _)
      _ = ‖x - y‖ := one_mul _
  exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)

/-- Uniform continuity of a globally continuous map around a compact set `K`: for every `ε > 0`
there exists `δ > 0` such that `x ∈ K` and `dist y x < δ` imply `dist (f y) (f x) < ε`. -/
private lemma exists_delta_of_continuous_isCompact {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y : X, dist y x < δ → dist (f y) (f x) < ε := by
  have hloc : ∀ x ∈ K, ∃ r > 0, ∀ y : X, dist y x < r → dist (f y) (f x) < ε / 2 := fun x _ ↦
    Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
  classical
  choose r hr_pos hr using fun x : K ↦ hloc x.1 x.2
  have hcover : K ⊆ ⋃ x : K, Metric.ball x.1 (r x / 2) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (r x / 2))
    (fun _ ↦ Metric.isOpen_ball) hcover
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    exfalso
    simpa using hs hx
  · let δ : ℝ := (s.image (fun x : K ↦ r x / 2)).min' (hne.image _)
    have hδ_pos : 0 < δ := by
      have hmem := Finset.min'_mem (s.image (fun x : K ↦ r x / 2)) (hne.image _)
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hmem
      change 0 < (s.image (fun x : K ↦ r x / 2)).min' (hne.image _)
      rw [← hz]; exact half_pos (hr_pos z)
    refine ⟨δ, hδ_pos, fun x hx y hxy ↦ ?_⟩
    obtain ⟨z, hz_s, hxz⟩ := Set.mem_iUnion₂.mp (hs hx)
    rw [Metric.mem_ball] at hxz
    have hδ_le : δ ≤ r z / 2 :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨z, hz_s, rfl⟩)
    have hxz_r : dist x z.1 < r z := hxz.trans (half_lt_self (hr_pos z))
    have hyz_r : dist y z.1 < r z := by
      calc dist y z.1 ≤ dist y x + dist x z.1 := dist_triangle y x z.1
        _ < δ + r z / 2 := add_lt_add hxy hxz
        _ ≤ r z / 2 + r z / 2 := add_le_add_left hδ_le _
        _ = r z := add_halves _
    calc dist (f y) (f x) ≤ dist (f y) (f z.1) + dist (f z.1) (f x) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          rw [dist_comm (f z.1) (f x)]
          exact add_lt_add (hr z y hyz_r) (hr z x hxz_r)
      _ = ε := add_halves ε

/-- Uniform convergence of Alex Ravsky's approximating sequence `b.ravskyApprox f n` to `f` on
every compact subset `K ⊆ H` for any continuous map `f : H → E`. -/
theorem tendstoUniformlyOn_ravskyApprox (b : HilbertBasis ℕ ℝ H) {f : H → E} (hf : Continuous f)
    {K : Set H} (hK : IsCompact K) :
    TendstoUniformlyOn (b.ravskyApprox f) f atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := exists_delta_of_continuous_isCompact hf hK (half_pos hε)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : H)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max R (2 / δ))
  have hgal := Metric.tendstoUniformlyOn_iff.mp (b.tendstoUniformlyOn_galerkinProj hK)
    (δ / 2) (half_pos hδ)
  filter_upwards [hgal, eventually_ge_atTop N₁] with n hgal_n hn x hx
  have hxR : ‖x‖ ≤ R := by
    have := hR hx; rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hRn : R ≤ (n + 1 : ℝ) := by
    have : R < (N₁ : ℝ) := (le_max_left R _).trans_lt hN₁
    have hle : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hclamp : clampCoord (n + 1 : ℝ) (b.coordProj n x) = b.coordProj n x := by
    refine clampCoord_eq_self fun i ↦ ?_
    calc |b.coordProj n x i| = ‖b.coordProj n x i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖b.coordProj n x‖ := norm_le_pi_norm _ i
      _ ≤ ‖b.coordProj n‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (b.norm_coordProj_le_one n) (norm_nonneg x)
      _ = ‖x‖ := one_mul _
      _ ≤ (n + 1 : ℝ) := hxR.trans hRn
  have hmesh_lt : ravskyMesh n * Real.sqrt n < δ / 2 := by
    have h2δ : 2 / δ < (n + 1 : ℝ) := by
      have : 2 / δ < (N₁ : ℝ) := (le_max_right R _).trans_lt hN₁
      have hle : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hrecip : 1 / (n + 1 : ℝ) < δ / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      have := (div_lt_iff₀ hδ).mp h2δ
      linarith
    exact (ravskyMesh_mul_sqrt_le n).trans_lt hrecip
  have hvert : ∀ εc : Fin n → Bool,
      ‖f (b.coordEmbed n (cubeVertex (ravskyMesh n)
          (fun i ↦ ⌊b.coordProj n x i / ravskyMesh n⌋) εc)) - f x‖ ≤ ε / 2 := fun εc ↦ by
    have hv_dist : dist (b.coordEmbed n (cubeVertex (ravskyMesh n)
          (fun i ↦ ⌊b.coordProj n x i / ravskyMesh n⌋) εc)) (b.galerkinProj n x) ≤
        ravskyMesh n * Real.sqrt n := by
      rw [← b.coordEmbed_coordProj n x, dist_eq_norm]
      calc ‖b.coordEmbed n (cubeVertex (ravskyMesh n)
                (fun i ↦ ⌊b.coordProj n x i / ravskyMesh n⌋) εc) -
              b.coordEmbed n (b.coordProj n x)‖
          ≤ Real.sqrt n * dist (cubeVertex (ravskyMesh n)
              (fun i ↦ ⌊b.coordProj n x i / ravskyMesh n⌋) εc) (b.coordProj n x) :=
              b.norm_coordEmbed_sub_le n _ _
        _ ≤ Real.sqrt n * ravskyMesh n := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
              rw [dist_pi_le_iff (ravskyMesh_pos n).le]
              intro i
              rw [Real.dist_eq]
              exact abs_cubeVertex_sub_le (ravskyMesh_pos n) (b.coordProj n x) εc i
        _ = ravskyMesh n * Real.sqrt n := mul_comm _ _
    have htot : dist (b.coordEmbed n (cubeVertex (ravskyMesh n)
          (fun i ↦ ⌊b.coordProj n x i / ravskyMesh n⌋) εc)) x < δ := by
      have hg : dist (b.galerkinProj n x) x < δ / 2 := by
        simpa [dist_comm] using hgal_n x hx
      calc dist (b.coordEmbed n (cubeVertex (ravskyMesh n)
                (fun i ↦ ⌊b.coordProj n x i / ravskyMesh n⌋) εc)) x
          ≤ dist (b.coordEmbed n (cubeVertex (ravskyMesh n)
                (fun i ↦ ⌊b.coordProj n x i / ravskyMesh n⌋) εc)) (b.galerkinProj n x) +
              dist (b.galerkinProj n x) x := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add (hv_dist.trans_lt hmesh_lt) hg
        _ = δ := add_halves δ
    exact le_of_lt (by simpa [dist_eq_norm] using huc x hx _ htot)
  rw [dist_comm, dist_eq_norm, ravskyApprox_def, hclamp]
  exact (norm_cubeInterp_sub_le (ravskyMesh n) (fun v ↦ f (b.coordEmbed n v))
    (b.coordProj n x) (f x) hvert).trans_lt (half_lt_self hε)

/-- Coarse-scale Hölder modulus preservation for `b.ravskyApprox f n`: if `f` is globally
`β`-Hölder with constant `M ≥ 0` and `β ∈ (0, 1]`, and `x, y ∈ H` lie in the ball
`‖x‖ ≤ n + 1`, `‖y‖ ≤ n + 1` with `4 * ravskyMesh n * √n ≤ ‖x - y‖`, then
`‖b.ravskyApprox f n x - b.ravskyApprox f n y‖ ≤ 2 * M * ‖x - y‖ ^ β`. -/
theorem norm_ravskyApprox_sub_le_of_holder (b : HilbertBasis ℕ ℝ H) {f : H → E} {M β : ℝ}
    (hM : 0 ≤ M) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hhold : ∀ u v : H, ‖f u - f v‖ ≤ M * ‖u - v‖ ^ β)
    (n : ℕ) {x y : H} (hx : ‖x‖ ≤ (n + 1 : ℝ)) (hy : ‖y‖ ≤ (n + 1 : ℝ))
    (hsep : 4 * (ravskyMesh n * Real.sqrt n) ≤ ‖x - y‖) :
    ‖b.ravskyApprox f n x - b.ravskyApprox f n y‖ ≤ 2 * M * ‖x - y‖ ^ β := by
  have hclamp : ∀ z : H, ‖z‖ ≤ (n + 1 : ℝ) →
      clampCoord (n + 1 : ℝ) (b.coordProj n z) = b.coordProj n z := fun z hz ↦ by
    refine clampCoord_eq_self fun i ↦ ?_
    calc |b.coordProj n z i| = ‖b.coordProj n z i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖b.coordProj n z‖ := norm_le_pi_norm _ i
      _ ≤ ‖b.coordProj n‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (b.norm_coordProj_le_one n) (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ ≤ (n + 1 : ℝ) := hz
  rw [ravskyApprox_def, ravskyApprox_def, hclamp x hx, hclamp y hy]
  set vx : (Fin n → Bool) → H := fun ε ↦
    b.coordEmbed n (cubeVertex (ravskyMesh n) (fun i ↦ ⌊b.coordProj n x i / ravskyMesh n⌋) ε)
  set vy : (Fin n → Bool) → H := fun ε ↦
    b.coordEmbed n (cubeVertex (ravskyMesh n) (fun i ↦ ⌊b.coordProj n y i / ravskyMesh n⌋) ε)
  set wx : (Fin n → Bool) → ℝ :=
    cubeWeight (fun i ↦ b.coordProj n x i / ravskyMesh n -
      (⌊b.coordProj n x i / ravskyMesh n⌋ : ℝ))
  set wy : (Fin n → Bool) → ℝ :=
    cubeWeight (fun i ↦ b.coordProj n y i / ravskyMesh n -
      (⌊b.coordProj n y i / ravskyMesh n⌋ : ℝ))
  have hwx0 : ∀ ε, 0 ≤ wx ε := fun ε ↦ cubeWeight_nonneg
    (fun i ↦ sub_nonneg.mpr (Int.floor_le _))
    (fun i ↦ le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))) ε
  have hwy0 : ∀ ε, 0 ≤ wy ε := fun ε ↦ cubeWeight_nonneg
    (fun i ↦ sub_nonneg.mpr (Int.floor_le _))
    (fun i ↦ le_of_lt (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _))) ε
  have hwx1 : ∑ ε, wx ε = 1 := sum_cubeWeight _
  have hwy1 : ∑ ε, wy ε = 1 := sum_cubeWeight _
  -- Bound the distance between any vertex of x's cube and any vertex of y's cube.
  have hv_bound : ∀ z : H, ∀ ε : Fin n → Bool,
      ‖b.coordEmbed n (cubeVertex (ravskyMesh n) (fun i ↦ ⌊b.coordProj n z i / ravskyMesh n⌋) ε) -
        b.galerkinProj n z‖ ≤ ravskyMesh n * Real.sqrt n := fun z ε ↦ by
    rw [← b.coordEmbed_coordProj n z]
    calc ‖b.coordEmbed n (cubeVertex (ravskyMesh n)
              (fun i ↦ ⌊b.coordProj n z i / ravskyMesh n⌋) ε) -
            b.coordEmbed n (b.coordProj n z)‖
        ≤ Real.sqrt n * dist (cubeVertex (ravskyMesh n)
            (fun i ↦ ⌊b.coordProj n z i / ravskyMesh n⌋) ε) (b.coordProj n z) :=
            b.norm_coordEmbed_sub_le n _ _
      _ ≤ Real.sqrt n * ravskyMesh n := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            rw [dist_pi_le_iff (ravskyMesh_pos n).le]
            intro i
            rw [Real.dist_eq]
            exact abs_cubeVertex_sub_le (ravskyMesh_pos n) (b.coordProj n z) ε i
      _ = ravskyMesh n * Real.sqrt n := mul_comm _ _
  have hdiff_v : ∀ ε₁ ε₂ : Fin n → Bool, ‖vx ε₁ - vy ε₂‖ ≤ 2 * ‖x - y‖ := fun ε₁ ε₂ ↦ by
    have hpg : ‖b.galerkinProj n x - b.galerkinProj n y‖ ≤ ‖x - y‖ := by
      rw [← map_sub]
      calc ‖b.galerkinProj n (x - y)‖ ≤ ‖b.galerkinProj n‖ * ‖x - y‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right (b.norm_galerkinProj_le_one n) (norm_nonneg _)
        _ = ‖x - y‖ := one_mul _
    calc ‖vx ε₁ - vy ε₂‖
        = ‖(vx ε₁ - b.galerkinProj n x) + (b.galerkinProj n x - b.galerkinProj n y) +
            (b.galerkinProj n y - vy ε₂)‖ := by congr 1; abel
      _ ≤ ‖vx ε₁ - b.galerkinProj n x‖ + ‖b.galerkinProj n x - b.galerkinProj n y‖ +
            ‖b.galerkinProj n y - vy ε₂‖ :=
            (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ ravskyMesh n * Real.sqrt n + ‖x - y‖ + ravskyMesh n * Real.sqrt n := by
            rw [norm_sub_rev (b.galerkinProj n y)]
            exact add_le_add (add_le_add (hv_bound x ε₁) hpg) (hv_bound y ε₂)
      _ ≤ 2 * ‖x - y‖ := by
            have hmesh_nn : 0 ≤ ravskyMesh n * Real.sqrt n :=
              mul_nonneg (ravskyMesh_pos n).le (Real.sqrt_nonneg _)
            linarith
  have h2pow : (2 : ℝ) ^ β ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1
  have hf_bound : ∀ ε₁ ε₂ : Fin n → Bool, ‖f (vx ε₁) - f (vy ε₂)‖ ≤ 2 * M * ‖x - y‖ ^ β :=
    fun ε₁ ε₂ ↦ by
      calc ‖f (vx ε₁) - f (vy ε₂)‖
          ≤ M * ‖vx ε₁ - vy ε₂‖ ^ β := hhold _ _
        _ ≤ M * (2 * ‖x - y‖) ^ β :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (norm_nonneg _) (hdiff_v ε₁ ε₂) hβ0.le) hM
        _ = M * ((2 : ℝ) ^ β * ‖x - y‖ ^ β) := by rw [Real.mul_rpow zero_le_two (norm_nonneg _)]
        _ ≤ M * (2 * ‖x - y‖ ^ β) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (norm_nonneg _) _)) hM
        _ = 2 * M * ‖x - y‖ ^ β := by ring
  -- Express difference of convex combinations as a double convex combination.
  have hdouble : cubeInterp (ravskyMesh n) (fun v ↦ f (b.coordEmbed n v)) (b.coordProj n x) -
      cubeInterp (ravskyMesh n) (fun v ↦ f (b.coordEmbed n v)) (b.coordProj n y) =
      ∑ ε₁ : Fin n → Bool, ∑ ε₂ : Fin n → Bool,
        (wx ε₁ * wy ε₂) • (f (vx ε₁) - f (vy ε₂)) := by
    rw [cubeInterp_def, cellInterp_def, cubeInterp_def, cellInterp_def]
    have hL : ∑ ε₁ : Fin n → Bool, wx ε₁ • f (vx ε₁) =
        ∑ ε₁ : Fin n → Bool, ∑ ε₂ : Fin n → Bool, (wx ε₁ * wy ε₂) • f (vx ε₁) := by
      refine Finset.sum_congr rfl fun ε₁ _ ↦ ?_
      rw [← Finset.sum_smul, ← Finset.mul_sum, hwy1, mul_one]
    have hR : ∑ ε₂ : Fin n → Bool, wy ε₂ • f (vy ε₂) =
        ∑ ε₁ : Fin n → Bool, ∑ ε₂ : Fin n → Bool, (wx ε₁ * wy ε₂) • f (vy ε₂) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε₂ _ ↦ ?_
      rw [← Finset.sum_smul, ← Finset.sum_mul, hwx1, one_mul]
    change (∑ ε₁, wx ε₁ • f (vx ε₁)) - (∑ ε₂, wy ε₂ • f (vy ε₂)) = _
    rw [hL, hR, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ε₁ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ε₂ _ ↦ (smul_sub _ _ _).symm
  rw [hdouble]
  calc ‖∑ ε₁ : Fin n → Bool, ∑ ε₂ : Fin n → Bool, (wx ε₁ * wy ε₂) • (f (vx ε₁) - f (vy ε₂))‖
      ≤ ∑ ε₁ : Fin n → Bool, ∑ ε₂ : Fin n → Bool,
          ‖(wx ε₁ * wy ε₂) • (f (vx ε₁) - f (vy ε₂))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ ε₁ : Fin n → Bool, ∑ ε₂ : Fin n → Bool,
          (wx ε₁ * wy ε₂) * (2 * M * ‖x - y‖ ^ β) := by
          refine Finset.sum_le_sum fun ε₁ _ ↦ Finset.sum_le_sum fun ε₂ _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwx0 ε₁) (hwy0 ε₂))]
          exact mul_le_mul_of_nonneg_left (hf_bound ε₁ ε₂) (mul_nonneg (hwx0 ε₁) (hwy0 ε₂))
    _ = ((∑ ε₁ : Fin n → Bool, wx ε₁) * (∑ ε₂ : Fin n → Bool, wy ε₂)) *
          (2 * M * ‖x - y‖ ^ β) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [← Finset.sum_mul]
    _ = 2 * M * ‖x - y‖ ^ β := by rw [hwx1, hwy1, one_mul, one_mul]

/-- Alex Ravsky's Proposition (basis form): for any real Hilbert space `H` with a countable
Hilbert basis `b : HilbertBasis ℕ ℝ H`, any real normed space `E`, and any continuous map
`f : H → E`, there exists a sequence of globally bounded, globally Lipschitz maps `f_n : H → E`
converging uniformly to `f` on every compact subset of `H`. -/
theorem exists_bounded_lipschitz_tendstoUniformlyOn_compact (b : HilbertBasis ℕ ℝ H)
    {f : H → E} (hf : Continuous f) :
    ∃ g : ℕ → H → E,
      (∀ n, ∃ M ≥ 0, ∀ x, ‖g n x‖ ≤ M) ∧
      (∀ n, ∃ K : ℝ≥0, LipschitzWith K (g n)) ∧
      (∀ K : Set H, IsCompact K → TendstoUniformlyOn g f atTop K) :=
  ⟨b.ravskyApprox f, b.exists_bound_ravskyApprox f, b.exists_lipschitzWith_ravskyApprox f,
    fun _ hK ↦ b.tendstoUniformlyOn_ravskyApprox hf hK⟩

end RavskyApprox

/-! ### Basis-Free Separable Hilbert Space Form of Ravsky's Proposition -/

section SeparableRavsky

/-- Any orthonormal family in a separable real inner product space is countable. -/
private lemma countable_of_orthonormal {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H] {v : ι → H}
    (hv : Orthonormal ℝ v) : Countable ι := by
  have hsep : Pairwise fun i j : ι ↦ Disjoint (Metric.ball (v i) (1 / 2))
      (Metric.ball (v j) (1 / 2)) := fun i j hij ↦ by
    dsimp only
    rw [Set.disjoint_left]
    intro z hzi hzj
    rw [Metric.mem_ball] at hzi hzj
    have hdist_sq : dist (v i) (v j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]
      ring
    have htri : dist (v i) (v j) < 1 := by
      calc dist (v i) (v j) ≤ dist (v i) z + dist z (v j) := dist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := by rw [dist_comm (v i) z]; exact add_lt_add hzi hzj
        _ = 1 := by norm_num
    have hsq : dist (v i) (v j) ^ 2 < 1 := by
      simpa using pow_lt_pow_left₀ htri dist_nonneg two_ne_zero
    linarith
  exact hsep.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Alex Ravsky's Proposition on an arbitrary separable real Hilbert space `H` (finite- or
infinite-dimensional): every continuous map `f : H → E` into a real normed space `E` is the
uniform-on-compacts limit of a sequence of globally bounded, globally Lipschitz maps
`g_n : H → E`. -/
theorem exists_bounded_lipschitz_tendstoUniformlyOn_compact_of_separableSpace
    {f : H → E} (hf : Continuous f) :
    ∃ g : ℕ → H → E,
      (∀ n, ∃ M ≥ 0, ∀ x, ‖g n x‖ ≤ M) ∧
      (∀ n, ∃ K : ℝ≥0, LipschitzWith K (g n)) ∧
      (∀ K : Set H, IsCompact K → TendstoUniformlyOn g f atTop K) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := H)
  have : Countable w := countable_of_orthonormal b.orthonormal
  by_cases hfin : Finite w
  · -- Finite-dimensional case: `b` has a finite index set `w ≃ Fin d`.
    classical
    let _ : Fintype w := Fintype.ofFinite w
    let d : ℕ := Fintype.card w
    let e : w ≃ Fin d := Fintype.equivFin w
    let bfin : OrthonormalBasis (Fin d) ℝ H := (b.toOrthonormalBasis).reindex e
    let proj : H →L[ℝ] (Fin d → ℝ) :=
      ContinuousLinearMap.pi fun i : Fin d ↦ innerSL ℝ (bfin i)
    let emb : (Fin d → ℝ) → H := fun v ↦ ∑ i : Fin d, v i • bfin i
    let g : ℕ → H → E := fun n x ↦
      cubeInterp (ravskyMesh n) (fun v ↦ f (emb v)) (clampCoord (n + 1 : ℝ) (proj x))
    have hproj_norm : ‖proj‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro i
      rw [ContinuousLinearMap.pi_apply, innerSL_apply_apply]
      calc ‖⟪bfin i, x⟫_ℝ‖ ≤ ‖bfin i‖ * ‖x‖ := norm_inner_le_norm _ _
        _ = ‖x‖ := by rw [bfin.orthonormal.1 i, one_mul]
    have hemb_proj : ∀ x : H, emb (proj x) = x := fun x ↦ by
      dsimp [emb, proj]
      simpa [ContinuousLinearMap.pi_apply, innerSL_apply_apply] using bfin.sum_repr' x
    have hemb_sub : ∀ v w : Fin d → ℝ, ‖emb v - emb w‖ ≤ Real.sqrt d * dist v w := fun v w ↦ by
      have hsq : ‖emb v - emb w‖ ^ 2 ≤ (Real.sqrt d * dist v w) ^ 2 := by
        have hsub : emb v - emb w = ∑ i : Fin d, (v i - w i) • bfin i := by
          dsimp [emb]; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
        rw [hsub, ← real_inner_self_eq_norm_sq, bfin.orthonormal.inner_sum, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg d)]
        simp only [conj_trivial]
        calc ∑ i : Fin d, (v i - w i) * (v i - w i)
            ≤ ∑ _i : Fin d, (dist v w) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hle : |v i - w i| ≤ dist v w := by
                  rw [← Real.dist_eq]; exact dist_le_pi_dist v w i
                have h2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
                rw [sq_abs, sq] at h2
                exact h2
          _ = (d : ℝ) * (dist v w) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg) hsq
    refine ⟨g, ?_, ?_, ?_⟩
    · intro n
      obtain ⟨M, hM0, hM⟩ := exists_bound_cubeInterp_comp_clampCoord (ravskyMesh_pos n)
        (show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity) (fun v ↦ f (emb v))
      exact ⟨M, hM0, fun x ↦ hM (proj x)⟩
    · intro n
      obtain ⟨K, hK⟩ := exists_lipschitzWith_cubeInterp_comp_clampCoord (ravskyMesh_pos n)
        (show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity) (fun v ↦ f (emb v))
      refine ⟨K, ?_⟩
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      have h1 := lipschitzWith_iff_dist_le_mul.mp hK (proj x) (proj y)
      have h2 : dist (proj x) (proj y) ≤ dist x y := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        calc ‖proj (x - y)‖ ≤ ‖proj‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right hproj_norm (norm_nonneg _)
          _ = ‖x - y‖ := one_mul _
      exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
    · intro K hK
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ, huc⟩ := exists_delta_of_continuous_isCompact hf hK (half_pos hε)
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : H)
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max R (Real.sqrt d / δ))
      filter_upwards [eventually_ge_atTop N₁] with n hn x hx
      have hxR : ‖x‖ ≤ R := by
        have := hR hx; rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hRn : R ≤ (n + 1 : ℝ) := by
        have : R < (N₁ : ℝ) := (le_max_left R _).trans_lt hN₁
        have hle : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have hclamp : clampCoord (n + 1 : ℝ) (proj x) = proj x := by
        refine clampCoord_eq_self fun i ↦ ?_
        calc |proj x i| = ‖proj x i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖proj x‖ := norm_le_pi_norm _ i
          _ ≤ ‖proj‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hproj_norm (norm_nonneg x)
          _ = ‖x‖ := one_mul _
          _ ≤ (n + 1 : ℝ) := hxR.trans hRn
      have hmesh_lt : ravskyMesh n * Real.sqrt d < δ := by
        have h1 : Real.sqrt d / δ < (n + 1 : ℝ) := by
          have : Real.sqrt d / δ < (N₁ : ℝ) := (le_max_right R _).trans_lt hN₁
          have hle : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have h2 : Real.sqrt d / (n + 1 : ℝ) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hδ).mp h1
          linarith
        have hsq : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by
          nlinarith [show (1 : ℝ) ≤ (n + 1 : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n]]
        calc ravskyMesh n * Real.sqrt d = Real.sqrt d / (n + 1 : ℝ) ^ 2 := by
                rw [ravskyMesh_def]; ring
          _ ≤ Real.sqrt d / (n + 1 : ℝ) :=
                div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hsq
          _ < δ := h2
      have hvert : ∀ εc : Fin d → Bool,
          ‖f (emb (cubeVertex (ravskyMesh n) (fun i ↦ ⌊proj x i / ravskyMesh n⌋) εc)) - f x‖ ≤
            ε / 2 := fun εc ↦ by
        have hdist : dist (emb (cubeVertex (ravskyMesh n)
              (fun i ↦ ⌊proj x i / ravskyMesh n⌋) εc)) x < δ := by
          rw [dist_eq_norm]
          calc ‖emb (cubeVertex (ravskyMesh n) (fun i ↦ ⌊proj x i / ravskyMesh n⌋) εc) - x‖
              = ‖emb (cubeVertex (ravskyMesh n) (fun i ↦ ⌊proj x i / ravskyMesh n⌋) εc) -
                  emb (proj x)‖ := by rw [hemb_proj x]
            _ ≤ Real.sqrt d * dist (cubeVertex (ravskyMesh n)
                  (fun i ↦ ⌊proj x i / ravskyMesh n⌋) εc) (proj x) := hemb_sub _ _
            _ ≤ Real.sqrt d * ravskyMesh n := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
                  rw [dist_pi_le_iff (ravskyMesh_pos n).le]
                  intro i
                  rw [Real.dist_eq]
                  exact abs_cubeVertex_sub_le (ravskyMesh_pos n) (proj x) εc i
            _ = ravskyMesh n * Real.sqrt d := mul_comm _ _
            _ < δ := hmesh_lt
        exact le_of_lt (by simpa [dist_eq_norm] using huc x hx _ hdist)
      rw [dist_comm, dist_eq_norm]
      dsimp only [g]
      rw [hclamp]
      exact (norm_cubeInterp_sub_le (ravskyMesh n) (fun v ↦ f (emb v)) (proj x) (f x)
        hvert).trans_lt (half_lt_self hε)
  · -- Countably infinite case: `w ≃ ℕ`, so `b ∘ e.symm` generates a `HilbertBasis ℕ ℝ H`.
    have : Infinite w := not_finite_iff_infinite.mp hfin
    let e_ulift : w ≃ ULift ℕ := Nonempty.some (Cardinal.eq.mp
      (le_antisymm (Cardinal.mk_le_aleph0) (Cardinal.aleph0_le_mk w)))
    let e : w ≃ ℕ := e_ulift.trans Equiv.ulift
    have hortho : Orthonormal ℝ (fun k : ℕ ↦ b (e.symm k)) :=
      b.orthonormal.comp e.symm e.symm.injective
    have hsp : ⊤ ≤ (Submodule.span ℝ (Set.range fun k : ℕ ↦ b (e.symm k))).topologicalClosure := by
      have hrange : Set.range (fun k : ℕ ↦ b (e.symm k)) = Set.range b := by
        ext x; constructor
        · rintro ⟨k, rfl⟩; exact ⟨e.symm k, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨e i, by simp⟩
      rw [hrange]
      exact b.dense_span ▸ le_rfl
    let bℕ : HilbertBasis ℕ ℝ H := HilbertBasis.mk hortho hsp
    exact exists_bounded_lipschitz_tendstoUniformlyOn_compact bℕ hf

end SeparableRavsky

end HilbertBasis

/-! ### Neumann-Series Perturbation Stability of Bounded Right Inverses -/

namespace ContinuousLinearMap

section RightInverseStability

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Neumann-series bounded right inverse of a perturbed operator `T' : E →L[ℝ] F` built from a
bounded right inverse `S : F →L[ℝ] E` of `T` satisfying `T.comp S = id` and
`‖(T' - T).comp S‖ < 1`: namely `S' = S ∘ (id + (T' - T) ∘ S)⁻¹ = S ∘ (1 - (-(T' - T) ∘ S))⁻¹`. -/
noncomputable def rightInversePerturb {T T' : E →L[ℝ] F} {S : F →L[ℝ] E}
    (hnorm : ‖(T' - T).comp S‖ < 1) : F →L[ℝ] E :=
  S.comp ((Units.oneSub (-((T' - T).comp S)) (by rwa [norm_neg]))⁻¹).val

theorem rightInversePerturb_def {T T' : E →L[ℝ] F} {S : F →L[ℝ] E}
    (hnorm : ‖(T' - T).comp S‖ < 1) :
    rightInversePerturb hnorm =
      S.comp ((Units.oneSub (-((T' - T).comp S)) (by rwa [norm_neg]))⁻¹).val := rfl

/-- The perturbed operator `T'` satisfies `T' ∘ rightInversePerturb = id` whenever `T ∘ S = id`
and `‖(T' - T) ∘ S‖ < 1`. -/
@[simp]
theorem comp_rightInversePerturb {T T' : E →L[ℝ] F} {S : F →L[ℝ] E}
    (hTS : T.comp S = ContinuousLinearMap.id ℝ F) (hnorm : ‖(T' - T).comp S‖ < 1) :
    T'.comp (rightInversePerturb hnorm) = ContinuousLinearMap.id ℝ F := by
  set u : (F →L[ℝ] F)ˣ := Units.oneSub (-((T' - T).comp S)) (by rwa [norm_neg])
  have hu_val : u.val = T'.comp S := by
    change 1 - (-((T' - T).comp S)) = T'.comp S
    rw [sub_neg_eq_add, sub_comp, one_def, ← hTS, add_sub_cancel]
  rw [rightInversePerturb_def, ← comp_assoc, ← hu_val]
  exact u.mul_inv

/-- Explicit operator-norm bound for the perturbed right inverse:
`‖rightInversePerturb hnorm‖ ≤ ‖S‖ / (1 - ‖(T' - T).comp S‖)`. -/
theorem norm_rightInversePerturb_le {T T' : E →L[ℝ] F} {S : F →L[ℝ] E}
    (hnorm : ‖(T' - T).comp S‖ < 1) :
    ‖rightInversePerturb hnorm‖ ≤ ‖S‖ / (1 - ‖(T' - T).comp S‖) := by
  set R : F →L[ℝ] F := -((T' - T).comp S)
  have hR_norm : ‖R‖ = ‖(T' - T).comp S‖ := norm_neg _
  have hR : ‖R‖ < 1 := hR_norm.symm ▸ hnorm
  have hgeom : ‖∑' n : ℕ, R ^ n‖ ≤ (1 - ‖R‖)⁻¹ := by
    have h1 := tsum_geometric_le_of_norm_lt_one R hR
    have hnorm1 : ‖(1 : F →L[ℝ] F)‖ ≤ 1 := norm_id_le
    linarith
  have hinv_norm : ‖((Units.oneSub R hR)⁻¹).val‖ ≤ (1 - ‖(T' - T).comp S‖)⁻¹ := by
    change ‖∑' n : ℕ, R ^ n‖ ≤ _
    rwa [← hR_norm]
  rw [rightInversePerturb_def, div_eq_mul_inv]
  exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hinv_norm (norm_nonneg S))

/-- Operator-norm perturbation stability for bounded right inverses: if `T ∘ S = id` and
`‖T' - T‖ * ‖S‖ < 1`, then `T'` admits a bounded right inverse `S'` satisfying `T' ∘ S' = id`
and `‖S'‖ ≤ ‖S‖ / (1 - ‖T' - T‖ * ‖S‖)`. -/
theorem exists_rightInverse_of_norm_sub_mul_lt_one {T T' : E →L[ℝ] F} {S : F →L[ℝ] E}
    (hTS : T.comp S = ContinuousLinearMap.id ℝ F) (hpert : ‖T' - T‖ * ‖S‖ < 1) :
    ∃ S' : F →L[ℝ] E, T'.comp S' = ContinuousLinearMap.id ℝ F ∧
      ‖S'‖ ≤ ‖S‖ / (1 - ‖T' - T‖ * ‖S‖) := by
  have hcomp : ‖(T' - T).comp S‖ ≤ ‖T' - T‖ * ‖S‖ := opNorm_comp_le (T' - T) S
  have hnorm : ‖(T' - T).comp S‖ < 1 := hcomp.trans_lt hpert
  refine ⟨rightInversePerturb hnorm, comp_rightInversePerturb hTS hnorm, ?_⟩
  refine (norm_rightInversePerturb_le hnorm).trans ?_
  exact div_le_div_of_nonneg_left (norm_nonneg S) (sub_pos.mpr hpert) (sub_le_sub_left hcomp 1)

end RightInverseStability

end ContinuousLinearMap

/-! ### Positive and Negative Witnesses -/

namespace HilbertBasis

/-- Positive witness on `ℓ²(ℕ, ℝ)`: the non-Lipschitz continuous map `x ↦ ‖x‖ ^ (1 / 2)` is
approximated uniformly on every compact subset of `ℓ²(ℕ, ℝ)` by the globally bounded, globally
Lipschitz Ravsky approximants `b.ravskyApprox f`, while `x ↦ ‖x‖ ^ (1 / 2)` itself is not
globally Lipschitz. -/
theorem witness_ravskyApprox_l2_sqrt_norm :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let f : H → ℝ := fun x ↦ ‖x‖ ^ ((1 : ℝ) / 2)
    (¬ ∃ K : ℝ≥0, LipschitzWith K f) ∧
    (∃ g : ℕ → H → ℝ,
      (∀ n, ∃ M ≥ 0, ∀ x, ‖g n x‖ ≤ M) ∧
      (∀ n, ∃ K : ℝ≥0, LipschitzWith K (g n)) ∧
      (∀ K : Set H, IsCompact K → TendstoUniformlyOn g f atTop K)) := by
  intro H f
  have hcont : Continuous f := by
    dsimp [f]
    exact continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num)
  refine ⟨?_, ?_⟩
  · rintro ⟨K, hK⟩
    let b : HilbertBasis ℕ ℝ H := default
    let t : ℝ := 1 / (4 * ((K : ℝ) + 1) ^ 2)
    have ht_pos : 0 < t := by positivity
    have hlip := lipschitzWith_iff_dist_le_mul.mp hK (t • b 0) 0
    have hnorm_tb : ‖t • b 0‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, b.orthonormal.1 0, mul_one]
    have hval : dist (f (t • b 0)) (f 0) = t ^ ((1 : ℝ) / 2) := by
      dsimp [f]
      rw [hnorm_tb, norm_zero, Real.zero_rpow (by norm_num), dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    have hdist : dist (t • b 0) 0 = t := by rw [dist_zero_right, hnorm_tb]
    rw [hval, hdist] at hlip
    have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hsq : t ^ ((1 : ℝ) / 2) = 1 / (2 * ((K : ℝ) + 1)) := by
      have hsqrt : Real.sqrt t = 1 / (2 * ((K : ℝ) + 1)) := by
        rw [Real.sqrt_eq_iff_eq_sq ht_pos.le (by positivity)]
        dsimp [t]; field_simp [hKpos.ne']; ring
      rwa [← Real.sqrt_eq_rpow]
    rw [hsq] at hlip
    have hmul := mul_le_mul_of_nonneg_right hlip
      (show (0 : ℝ) ≤ 4 * ((K : ℝ) + 1) ^ 2 by positivity)
    have hL : 1 / (2 * ((K : ℝ) + 1)) * (4 * ((K : ℝ) + 1) ^ 2) = 2 * ((K : ℝ) + 1) := by
      field_simp [hKpos.ne']; ring
    have hR : (K : ℝ) * t * (4 * ((K : ℝ) + 1) ^ 2) = (K : ℝ) := by
      dsimp [t]; field_simp [hKpos.ne']
    rw [hL, hR] at hmul
    linarith [K.coe_nonneg]
  · let b : HilbertBasis ℕ ℝ H := default
    exact b.exists_bounded_lipschitz_tendstoUniformlyOn_compact hcont

end HilbertBasis

namespace ContinuousLinearMap

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: perturbing `id` by `(1 / 2) • id` (operator
norm `1 / 2 < 1`) preserves a bounded right inverse with operator norm `≤ 2`. -/
theorem witness_rightInversePerturb_finTwo :
    let E := EuclideanSpace ℝ (Fin 2)
    let T : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let T' : E →L[ℝ] E := ((3 : ℝ) / 2) • ContinuousLinearMap.id ℝ E
    ‖T' - T‖ * ‖T‖ < 1 ∧
      ∃ S' : E →L[ℝ] E, T'.comp S' = ContinuousLinearMap.id ℝ E ∧ ‖S'‖ ≤ 2 := by
  intro E T T'
  have hsub : T' - T = ((1 : ℝ) / 2) • ContinuousLinearMap.id ℝ E := by
    calc T' - T = ((3 : ℝ) / 2) • ContinuousLinearMap.id ℝ E -
            (1 : ℝ) • ContinuousLinearMap.id ℝ E := by simp [T, T']
      _ = ((3 : ℝ) / 2 - 1) • ContinuousLinearMap.id ℝ E := (sub_smul _ _ _).symm
      _ = ((1 : ℝ) / 2) • ContinuousLinearMap.id ℝ E := by norm_num
  have hnorm_id : ‖ContinuousLinearMap.id ℝ E‖ = 1 :=
    ContinuousLinearMap.norm_id
  have hpert : ‖T' - T‖ * ‖T‖ = 1 / 2 := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hnorm_id]
    simp
  have hlt : ‖T' - T‖ * ‖T‖ < 1 := by linarith
  refine ⟨hlt, ?_⟩
  obtain ⟨S', hcomp, hbound⟩ :=
    exists_rightInverse_of_norm_sub_mul_lt_one (T := T) (T' := T') (S := T) (by simp [T]) hlt
  refine ⟨S', hcomp, hbound.trans ?_⟩
  rw [hpert]
  have hT : ‖T‖ = 1 := hnorm_id
  rw [hT]
  norm_num

/-- Sharpness negative witness on `EuclideanSpace ℝ (Fin 2)`: at the threshold `‖T' - T‖ * ‖S‖ = 1`
(taking `T = S = id` and `T' = 0`), the perturbation destroys the existence of a bounded right
inverse. -/
theorem witness_not_rightInverse_finTwo_boundary :
    let E := EuclideanSpace ℝ (Fin 2)
    let T : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let T' : E →L[ℝ] E := 0
    T.comp T = ContinuousLinearMap.id ℝ E ∧
      ‖T' - T‖ * ‖T‖ = 1 ∧
      ¬ ∃ S' : E →L[ℝ] E, T'.comp S' = ContinuousLinearMap.id ℝ E := by
  intro E T T'
  have hnorm_id : ‖ContinuousLinearMap.id ℝ E‖ = 1 :=
    ContinuousLinearMap.norm_id
  refine ⟨by simp [T], ?_, ?_⟩
  · simp [T, T', hnorm_id]
  · rintro ⟨S', hS'⟩
    have h0 : (0 : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
      simpa [T'] using hS'
    have hv : (0 : E) = (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
      have := congrArg (fun L : E →L[ℝ] E ↦ L (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) h0
      simpa using this
    have hc := congrArg (fun x : E ↦ x 0) hv
    simp at hc

end ContinuousLinearMap
