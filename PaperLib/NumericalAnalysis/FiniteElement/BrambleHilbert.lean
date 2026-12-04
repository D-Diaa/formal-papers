module

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bramble–Hilbert Approximation, One-Dimensional `P_1` Interpolation, and Convergence Rates

This module develops the abstract Bramble–Hilbert approximation lemma for polynomial-reproducing
operators on seminormed spaces, constructs the one-dimensional local `P_1` endpoint interpolant and
the global uniform-mesh nodal hat basis and piecewise-linear interpolant, establishes quantitative
local and global `H^1` and `L^2` interpolation error bounds on intervals via Rolle's theorem and
Cauchy–Schwarz, and deduces the Céa `O(h)` energy convergence rate and Aubin–Nitsche `O(h^2)`
pivot-space superlinear convergence rate for coercive Galerkin discretizations.

## Main declarations

* `LinearMap.norm_sub_le_of_eq_on_submodule`,
  `LinearMap.norm_sub_le_mul_infDist_of_eq_on_submodule`, `LinearMap.norm_sub_le_of_infDist_le`,
  `ContinuousLinearMap.norm_sub_le_of_eq_on_submodule`,
  `ContinuousLinearMap.norm_sub_le_mul_infDist_of_eq_on_submodule`,
  `ContinuousLinearMap.norm_sub_le_of_infDist_le`,
  `ContinuousLinearMap.exists_brambleHilbert_witness_planar`: abstract Bramble–Hilbert lemma for
  linear and continuous linear `P`-reproducing operators on seminormed spaces, with a planar
  non-vacuity witness.
* `Real.endpointLinearInterp`, `Real.endpointLinearInterpLM`, `Real.uniformMeshStep`,
  `Real.uniformMeshNode`, `Real.hatBasisFun`, `Real.homogP1Submodule`, `Real.globalP1Interp`,
  `Real.globalP1InterpLM`: local `P_1` endpoint interpolant, uniform mesh step and nodes, nodal hat
  basis functions, homogeneous `P_1` subspace `V_{h, 0}`, and global nodal `P_1` interpolant `I_h`.
* `Real.intervalIntegral_deriv_sub_endpointLinearInterp_sq_le`,
  `Real.setIntegral_deriv_sub_endpointLinearInterp_sq_le`,
  `Real.intervalIntegral_sub_endpointLinearInterp_sq_le`,
  `Real.setIntegral_sub_endpointLinearInterp_sq_le`: local `O(h^2)` `H^1` and `O(h^4)` `L^2` `P_1`
  error bounds on `[a, b]`.
* `Real.sum_intervalIntegral_deriv_sub_globalP1Interp_sq_le`,
  `Real.intervalIntegral_sub_globalP1Interp_sq_le`, `Real.setIntegral_sub_globalP1Interp_sq_le`,
  `Real.exists_contDiff_two_pos_sub_globalP1Interp_sq`: global uniform-mesh broken `H^1` and `L^2`
  `P_1` error bounds and quadratic sharpness witness on `[0, 1]`.
* `IsCoercive.norm_sub_galerkinProjector_le_of_mesh_rate_of_bound`,
  `IsCoercive.norm_sub_galerkinProjector_le_of_mesh_rate`,
  `IsCoercive.norm_sub_galerkinProjector_le_sqrt_of_mesh_rate_of_bound`,
  `IsCoercive.norm_sub_galerkinProjector_le_sqrt_of_mesh_rate`,
  `IsCoercive.norm_map_sub_galerkinProjector_le_of_mesh_rate_of_bound`,
  `IsCoercive.norm_map_sub_galerkinProjector_le_of_mesh_rate`,
  `IsCoercive.norm_map_sub_galerkinProjector_le_of_symm_of_mesh_rate_of_bound`,
  `IsCoercive.norm_map_sub_galerkinProjector_le_of_symm_of_mesh_rate`,
  `IsCoercive.norm_sub_and_map_sub_galerkinProjector_le_of_mesh_family`: Céa `O(h)` energy rate and
  Aubin–Nitsche `O(h^2)` pivot-space superlinear convergence rate.
-/

public section

noncomputable section

open MeasureTheory Set

/-! ### Abstract Bramble–Hilbert Lemma for Polynomial-Reproducing Operators -/

namespace LinearMap

section BrambleHilbert

variable {V Y Z : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup Z]

private lemma le_mul_infDist_of_forall_mem {d C : ℝ} (hC : 0 ≤ C) (v : V) (P : Submodule ℝ V)
    (h : ∀ p ∈ P, d ≤ C * ‖v - p‖) :
    d ≤ C * Metric.infDist v (P : Set V) := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · simpa using h 0 P.zero_mem
  · rw [← div_le_iff₀' hCpos, Metric.le_infDist ⟨0, P.zero_mem⟩]
    intro p hp
    rw [div_le_iff₀' hCpos, dist_eq_norm]
    exact h p hp

/-- **Projector Bramble–Hilbert lemma** (pointwise form): if linear maps `ι T : V →ₗ[ℝ] Y` agree on
a subspace `P` of `V` and satisfy `‖ι w‖ ≤ C_ι * ‖w‖` and `‖T w‖ ≤ C_T * ‖w‖` for all `w : V`,
then `‖ι v - T v‖ ≤ (C_ι + C_T) * ‖v - p‖` for every `v : V` and `p ∈ P`. -/
theorem norm_sub_le_of_eq_on_submodule {P : Submodule ℝ V} {ι T : V →ₗ[ℝ] Y}
    {C_ι C_T : ℝ} (hrepro : ∀ p ∈ P, T p = ι p)
    (hι : ∀ w : V, ‖ι w‖ ≤ C_ι * ‖w‖) (hT : ∀ w : V, ‖T w‖ ≤ C_T * ‖w‖)
    (v : V) {p : V} (hp : p ∈ P) :
    ‖ι v - T v‖ ≤ (C_ι + C_T) * ‖v - p‖ := by
  have hdiff : ι v - T v = ι (v - p) - T (v - p) := by
    rw [map_sub, map_sub, hrepro p hp, sub_sub_sub_cancel_right]
  rw [hdiff, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hι (v - p)) (hT (v - p)))

/-- **Projector Bramble–Hilbert lemma** (quotient-distance form): if linear maps `ι T : V →ₗ[ℝ] Y`
agree on a subspace `P` of `V` and satisfy `‖ι w‖ ≤ C_ι * ‖w‖` and `‖T w‖ ≤ C_T * ‖w‖` with
`0 ≤ C_ι + C_T`, then `‖ι v - T v‖ ≤ (C_ι + C_T) * Metric.infDist v P` for all `v : V`. -/
theorem norm_sub_le_mul_infDist_of_eq_on_submodule {P : Submodule ℝ V} {ι T : V →ₗ[ℝ] Y}
    {C_ι C_T : ℝ} (hC : 0 ≤ C_ι + C_T) (hrepro : ∀ p ∈ P, T p = ι p)
    (hι : ∀ w : V, ‖ι w‖ ≤ C_ι * ‖w‖) (hT : ∀ w : V, ‖T w‖ ≤ C_T * ‖w‖) (v : V) :
    ‖ι v - T v‖ ≤ (C_ι + C_T) * Metric.infDist v (P : Set V) :=
  le_mul_infDist_of_forall_mem hC v P fun _ hp ↦
    norm_sub_le_of_eq_on_submodule hrepro hι hT v hp

/-- **Projector Bramble–Hilbert lemma** (Poincaré–Morrey derivative form): under a quotient bound
`Metric.infDist v P ≤ C_P * ‖D v‖` and bounded `P`-reproducing linear maps `ι T : V →ₗ[ℝ] Y` with
`0 ≤ C_ι + C_T`, `‖ι v - T v‖ ≤ (C_ι + C_T) * C_P * ‖D v‖` for all `v : V`. -/
theorem norm_sub_le_of_infDist_le {P : Submodule ℝ V} {ι T : V →ₗ[ℝ] Y} {D : V → Z}
    {C_P C_ι C_T : ℝ} (hC : 0 ≤ C_ι + C_T)
    (hpoinc : ∀ v : V, Metric.infDist v (P : Set V) ≤ C_P * ‖D v‖)
    (hrepro : ∀ p ∈ P, T p = ι p)
    (hι : ∀ w : V, ‖ι w‖ ≤ C_ι * ‖w‖) (hT : ∀ w : V, ‖T w‖ ≤ C_T * ‖w‖) (v : V) :
    ‖ι v - T v‖ ≤ (C_ι + C_T) * C_P * ‖D v‖ := by
  have h1 := norm_sub_le_mul_infDist_of_eq_on_submodule hC hrepro hι hT v
  have h2 := mul_le_mul_of_nonneg_left (hpoinc v) hC
  linarith [show (C_ι + C_T) * (C_P * ‖D v‖) = (C_ι + C_T) * C_P * ‖D v‖ by ring]

end BrambleHilbert

end LinearMap

namespace ContinuousLinearMap

section BrambleHilbert

variable {V Y Z : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup Z]

/-- **Projector Bramble–Hilbert lemma** for continuous linear maps (pointwise form): if
`ι T : V →L[ℝ] Y` agree on a subspace `P` of `V`, then
`‖ι v - T v‖ ≤ (‖ι‖ + ‖T‖) * ‖v - p‖` for every `v : V` and `p ∈ P`. -/
theorem norm_sub_le_of_eq_on_submodule {P : Submodule ℝ V} {ι T : V →L[ℝ] Y}
    (hrepro : ∀ p ∈ P, T p = ι p) (v : V) {p : V} (hp : p ∈ P) :
    ‖ι v - T v‖ ≤ (‖ι‖ + ‖T‖) * ‖v - p‖ :=
  LinearMap.norm_sub_le_of_eq_on_submodule (ι := ι.toLinearMap) (T := T.toLinearMap)
    hrepro ι.le_opNorm T.le_opNorm v hp

/-- **Projector Bramble–Hilbert lemma** for continuous linear maps (quotient-distance form): if
`ι T : V →L[ℝ] Y` agree on `P`, then `‖ι v - T v‖ ≤ (‖ι‖ + ‖T‖) * Metric.infDist v P`. -/
theorem norm_sub_le_mul_infDist_of_eq_on_submodule {P : Submodule ℝ V} {ι T : V →L[ℝ] Y}
    (hrepro : ∀ p ∈ P, T p = ι p) (v : V) :
    ‖ι v - T v‖ ≤ (‖ι‖ + ‖T‖) * Metric.infDist v (P : Set V) :=
  LinearMap.norm_sub_le_mul_infDist_of_eq_on_submodule (ι := ι.toLinearMap) (T := T.toLinearMap)
    (add_nonneg (norm_nonneg ι) (norm_nonneg T)) hrepro ι.le_opNorm T.le_opNorm v

/-- **Projector Bramble–Hilbert lemma** for continuous linear maps (Poincaré–Morrey form): if
`Metric.infDist v P ≤ C_P * ‖D v‖` for all `v : V` and `ι T : V →L[ℝ] Y` agree on `P`, then
`‖ι v - T v‖ ≤ (‖ι‖ + ‖T‖) * C_P * ‖D v‖` for all `v : V`. -/
theorem norm_sub_le_of_infDist_le {P : Submodule ℝ V} {ι T : V →L[ℝ] Y} {D : V → Z} {C_P : ℝ}
    (hpoinc : ∀ v : V, Metric.infDist v (P : Set V) ≤ C_P * ‖D v‖)
    (hrepro : ∀ p ∈ P, T p = ι p) (v : V) :
    ‖ι v - T v‖ ≤ (‖ι‖ + ‖T‖) * C_P * ‖D v‖ :=
  LinearMap.norm_sub_le_of_infDist_le (ι := ι.toLinearMap) (T := T.toLinearMap)
    (add_nonneg (norm_nonneg ι) (norm_nonneg T)) hpoinc hrepro ι.le_opNorm T.le_opNorm v

end BrambleHilbert

/-- Non-vacuity witness for the abstract projector Bramble–Hilbert lemma on
`EuclideanSpace ℝ (Fin 2)`: projection onto `ℝ ∙ e₀` reproduces `P = ℝ ∙ e₀`, satisfies the
Poincaré–Morrey quotient bound `Metric.infDist v P ≤ 1 * ‖v 1‖`, and achieves a strictly positive
error at `e₁` bounded by `(‖ι‖ + ‖T‖) * 1 * ‖D e₁‖`. -/
theorem exists_brambleHilbert_witness_planar :
    ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (ι T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (∀ w : EuclideanSpace ℝ (Fin 2), Metric.infDist w (P : Set _) ≤ 1 * ‖D w‖) ∧
      (∀ p ∈ P, T p = ι p) ∧
      0 < ‖ι v - T v‖ ∧
      ‖ι v - T v‖ ≤ (‖ι‖ + ‖T‖) * 1 * ‖D v‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let P : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  let ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.id ℝ _
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e₀
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hpoinc : ∀ w : EuclideanSpace ℝ (Fin 2), Metric.infDist w (P : Set _) ≤ 1 * ‖D w‖ := by
    intro w
    have hmem : w 0 • e₀ ∈ P := Submodule.mem_span_singleton.mpr ⟨w 0, rfl⟩
    refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
    rw [dist_eq_norm, one_mul]
    have hsq : ‖w - w 0 • e₀‖ ^ 2 = ‖D w‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [e₀, D]
    nlinarith [norm_nonneg (w - w 0 • e₀), norm_nonneg (D w),
      sq_nonneg (‖w - w 0 • e₀‖ - ‖D w‖)]
  have hrepro : ∀ p ∈ P, T p = ι p := by
    intro p hp
    rcases Submodule.mem_span_singleton.mp hp with ⟨c, rfl⟩
    ext i
    fin_cases i <;> simp [T, ι, e₀]
  refine ⟨P, ι, T, D, e₁, hpoinc, hrepro, ?_,
    norm_sub_le_of_infDist_le hpoinc hrepro e₁⟩
  have hdiff : ι e₁ - T e₁ = e₁ := by
    ext i
    fin_cases i <;> simp [ι, T, e₀, e₁]
  rw [hdiff, norm_pos_iff]
  intro h0
  have h1 : e₁ 1 = 0 := by simp [h0]
  simp [e₁] at h1

end ContinuousLinearMap

/-! ### One-Dimensional Local `P_1` Endpoint Interpolant and Uniform Nodal Hat Basis -/

namespace Real

section LocalEndpointInterp

/-- The **local `P_1` endpoint interpolant** `(I_{[a, b]} u)(x) = u(a) + ((u(b) - u(a)) / (b - a))`
`* (x - a)` of a function `u : ℝ → ℝ` across endpoints `a` and `b`. -/
def endpointLinearInterp (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u a + ((u b - u a) / (b - a)) * (x - a)

/-- Definitional unfolding of `Real.endpointLinearInterp`. -/
theorem endpointLinearInterp_def (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    endpointLinearInterp a b u x = u a + ((u b - u a) / (b - a)) * (x - a) := by rfl

/-- At the left endpoint `a`, `Real.endpointLinearInterp a b u a = u a`. -/
@[simp, grind =]
theorem endpointLinearInterp_left (a b : ℝ) (u : ℝ → ℝ) :
    endpointLinearInterp a b u a = u a := by simp [endpointLinearInterp_def]

/-- At the right endpoint `b`, `Real.endpointLinearInterp a b u b = u b` when `a ≠ b`. -/
@[simp, grind =]
theorem endpointLinearInterp_right {a b : ℝ} (hab : a ≠ b) (u : ℝ → ℝ) :
    endpointLinearInterp a b u b = u b := by
  rw [endpointLinearInterp_def, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm), add_sub_cancel]

/-- The local `P_1` endpoint interpolant of the zero function vanishes identically. -/
@[simp, grind =]
theorem endpointLinearInterp_zero (a b : ℝ) :
    endpointLinearInterp a b 0 = 0 := by ext x; simp [endpointLinearInterp_def]

/-- The bundled `ℝ`-linear local `P_1` endpoint interpolation operator `(ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)`. -/
def endpointLinearInterpLM (a b : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := endpointLinearInterp a b
  map_add' u v := by ext x; simp only [Pi.add_apply, endpointLinearInterp_def]; ring
  map_smul' c u := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, endpointLinearInterp_def]; ring

/-- Definitional unfolding of `Real.endpointLinearInterpLM` in terms of
`Real.endpointLinearInterp`. -/
theorem endpointLinearInterpLM_def (a b : ℝ) (u : ℝ → ℝ) :
    endpointLinearInterpLM a b u = endpointLinearInterp a b u := by rfl

/-- Pointwise evaluation formula for `Real.endpointLinearInterpLM`. -/
@[simp, grind =]
theorem endpointLinearInterpLM_apply (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    endpointLinearInterpLM a b u x = u a + ((u b - u a) / (b - a)) * (x - a) := by rfl

/-- Exact affine polynomial reproduction: when `a ≠ b`, `Real.endpointLinearInterp a b` reproduces
every affine function `x ↦ c₀ + c₁ * x`. -/
theorem endpointLinearInterp_affine {a b : ℝ} (hab : a ≠ b) (c₀ c₁ x : ℝ) :
    endpointLinearInterp a b (fun t ↦ c₀ + c₁ * t) x = c₀ + c₁ * x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [endpointLinearInterp_def,
    show c₀ + c₁ * b - (c₀ + c₁ * a) = c₁ * (b - a) by ring, mul_div_cancel_right₀ c₁ hba]
  ring

/-- `Real.endpointLinearInterp a b u` is smooth (`C^n` for any `n`). -/
theorem contDiff_endpointLinearInterp (a b : ℝ) (u : ℝ → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (endpointLinearInterp a b u) := by
  rw [show endpointLinearInterp a b u = fun x ↦ u a + ((u b - u a) / (b - a)) * (x - a) from rfl]
  fun_prop

/-- `Real.endpointLinearInterp a b u` is continuous on `ℝ`. -/
theorem continuous_endpointLinearInterp (a b : ℝ) (u : ℝ → ℝ) :
    Continuous (endpointLinearInterp a b u) := (contDiff_endpointLinearInterp a b u 0).continuous

/-- `Real.endpointLinearInterp a b u` has constant derivative `(u b - u a) / (b - a)`. -/
theorem hasDerivAt_endpointLinearInterp (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (endpointLinearInterp a b u) ((u b - u a) / (b - a)) x := by
  rw [show endpointLinearInterp a b u = fun t ↦ u a + ((u b - u a) / (b - a)) * (t - a) from rfl]
  simpa using (HasDerivAt.const_mul ((u b - u a) / (b - a))
    ((hasDerivAt_id x).sub_const a)).const_add (u a)

/-- The derivative of `Real.endpointLinearInterp a b u` equals the secant slope
`(u b - u a) / (b - a)` at every point `x : ℝ`. -/
@[simp, grind =]
theorem deriv_endpointLinearInterp (a b : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    deriv (endpointLinearInterp a b u) x = (u b - u a) / (b - a) :=
  (hasDerivAt_endpointLinearInterp a b u x).deriv

end LocalEndpointInterp

section UniformMeshP1

/-- The **uniform mesh step** `h_N = (b - a) / N` of an `N`-cell partition of `[a, b]`. -/
def uniformMeshStep (a b : ℝ) (N : ℕ) : ℝ := (b - a) / (N : ℝ)

/-- Definitional unfolding of `Real.uniformMeshStep`. -/
theorem uniformMeshStep_def (a b : ℝ) (N : ℕ) : uniformMeshStep a b N = (b - a) / (N : ℝ) := by rfl

/-- Strict positivity `0 < uniformMeshStep a b N` when `a < b` and `1 ≤ N`. -/
theorem uniformMeshStep_pos {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) :
    0 < uniformMeshStep a b N :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)))

/-- Nonnegativity `0 ≤ uniformMeshStep a b N` when `a ≤ b`. -/
theorem uniformMeshStep_nonneg {a b : ℝ} (hab : a ≤ b) (N : ℕ) : 0 ≤ uniformMeshStep a b N :=
  div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)

/-- The `j`-th **uniform grid node** `x_j = a + j * h_N` on `[a, b]`. -/
def uniformMeshNode (a b : ℝ) (N j : ℕ) : ℝ := a + (j : ℝ) * uniformMeshStep a b N

/-- Definitional unfolding of `Real.uniformMeshNode`. -/
theorem uniformMeshNode_def (a b : ℝ) (N j : ℕ) :
    uniformMeshNode a b N j = a + (j : ℝ) * uniformMeshStep a b N := by rfl

/-- At `j = 0`, the uniform grid node equals the left endpoint `a`. -/
@[simp, grind =]
theorem uniformMeshNode_zero (a b : ℝ) (N : ℕ) :
    uniformMeshNode a b N 0 = a := by simp [uniformMeshNode_def]

/-- At `j = N` with `N ≠ 0`, the uniform grid node equals the right endpoint `b`. -/
@[simp, grind =]
theorem uniformMeshNode_self (a b : ℝ) {N : ℕ} (hN : N ≠ 0) :
    uniformMeshNode a b N N = b := by
  rw [uniformMeshNode_def, uniformMeshStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN),
    add_sub_cancel]

/-- Consecutive uniform grid nodes are separated by `Real.uniformMeshStep a b N`. -/
@[simp, grind =]
theorem uniformMeshNode_succ_sub (a b : ℝ) (N j : ℕ) :
    uniformMeshNode a b N (j + 1) - uniformMeshNode a b N j = uniformMeshStep a b N := by
  simp only [uniformMeshNode_def, Nat.cast_add, Nat.cast_one]
  ring

/-- For `1 ≤ j`, `x_j - x_{j - 1} = h_N`. -/
theorem uniformMeshNode_sub_pred (a b : ℝ) (N : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    uniformMeshNode a b N j - uniformMeshNode a b N (j - 1) = uniformMeshStep a b N := by
  nth_rw 1 [(Nat.sub_add_cancel hj).symm]
  exact uniformMeshNode_succ_sub a b N (j - 1)

/-- Monotonicity of uniform grid nodes when `a ≤ b`. -/
theorem uniformMeshNode_mono {a b : ℝ} (hab : a ≤ b) (N : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    uniformMeshNode a b N j ≤ uniformMeshNode a b N k := by
  rw [uniformMeshNode_def, uniformMeshNode_def]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) (uniformMeshStep_nonneg hab N)) a

/-- Strict monotonicity of uniform grid nodes when `a < b` and `1 ≤ N`. -/
theorem uniformMeshNode_strictMono {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) {j k : ℕ}
    (hjk : j < k) :
    uniformMeshNode a b N j < uniformMeshNode a b N k := by
  rw [uniformMeshNode_def, uniformMeshNode_def]
  exact add_lt_add_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjk) (uniformMeshStep_pos hab hN)) a

/-- The `j`-th **nodal hat basis function** `φ_j(x) = max(0, 1 - |x - x_j| / h_N)` on `ℝ`. -/
def hatBasisFun (a b : ℝ) (N j : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - |x - uniformMeshNode a b N j| / uniformMeshStep a b N)

/-- Definitional unfolding of `Real.hatBasisFun`. -/
theorem hatBasisFun_def (a b : ℝ) (N j : ℕ) (x : ℝ) :
    hatBasisFun a b N j x =
      max 0 (1 - |x - uniformMeshNode a b N j| / uniformMeshStep a b N) := by rfl

/-- Every nodal hat function is continuous on `ℝ`. -/
theorem continuous_hatBasisFun (a b : ℝ) (N j : ℕ) :
    Continuous (hatBasisFun a b N j) := by
  rw [show hatBasisFun a b N j =
      fun x ↦ max 0 (1 - |x - uniformMeshNode a b N j| / uniformMeshStep a b N) from rfl]
  fun_prop

/-- Nonnegativity `0 ≤ φ_j(x)` of every nodal hat function. -/
theorem hatBasisFun_nonneg (a b : ℝ) (N j : ℕ) (x : ℝ) : 0 ≤ hatBasisFun a b N j x :=
  le_max_left _ _

/-- Upper bound `φ_j(x) ≤ 1` when `a ≤ b`. -/
theorem hatBasisFun_le_one {a b : ℝ} (hab : a ≤ b) (N j : ℕ) (x : ℝ) :
    hatBasisFun a b N j x ≤ 1 := by
  rw [hatBasisFun_def]
  refine max_le zero_le_one ?_
  linarith [div_nonneg (abs_nonneg (x - uniformMeshNode a b N j)) (uniformMeshStep_nonneg hab N)]

/-- Diagonal Kronecker-delta value `φ_j(x_j) = 1` of the `j`-th nodal hat function. -/
@[simp, grind =]
theorem hatBasisFun_node_self (a b : ℝ) (N j : ℕ) :
    hatBasisFun a b N j (uniformMeshNode a b N j) = 1 := by simp [hatBasisFun_def]

/-- Support vanishing of `φ_j` when `|x - x_j| ≥ h_N` and `a < b`, `1 ≤ N`. -/
theorem hatBasisFun_eq_zero_of_step_le_abs {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (j : ℕ) {x : ℝ} (hx : uniformMeshStep a b N ≤ |x - uniformMeshNode a b N j|) :
    hatBasisFun a b N j x = 0 := by
  rw [hatBasisFun_def, max_eq_left_iff, sub_nonpos, one_le_div (uniformMeshStep_pos hab hN)]
  exact hx

/-- Support vanishing to the left: for `1 ≤ j` and `x ≤ x_{j - 1}`, `φ_j(x) = 0`. -/
theorem hatBasisFun_eq_zero_of_le_pred {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : x ≤ uniformMeshNode a b N (j - 1)) :
    hatBasisFun a b N j x = 0 := by
  refine hatBasisFun_eq_zero_of_step_le_abs hab hN j ?_
  have hdiff := uniformMeshNode_sub_pred a b N hj
  rw [abs_sub_comm]
  exact (by linarith : uniformMeshStep a b N ≤ uniformMeshNode a b N j - x).trans (le_abs_self _)

/-- Support vanishing to the right: for `x_{j + 1} ≤ x`, `φ_j(x) = 0`. -/
theorem hatBasisFun_eq_zero_of_succ_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (j : ℕ) {x : ℝ} (hx : uniformMeshNode a b N (j + 1) ≤ x) :
    hatBasisFun a b N j x = 0 := by
  refine hatBasisFun_eq_zero_of_step_le_abs hab hN j ?_
  have hdiff := uniformMeshNode_succ_sub a b N j
  exact (by linarith : uniformMeshStep a b N ≤ x - uniformMeshNode a b N j).trans (le_abs_self _)

/-- Kronecker-delta vanishing at distinct grid nodes: if `a < b`, `1 ≤ N`, and `j ≠ k`, then
`φ_j(x_k) = 0`. -/
theorem hatBasisFun_node_of_ne {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {j k : ℕ} (hjk : j ≠ k) :
    hatBasisFun a b N j (uniformMeshNode a b N k) = 0 := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact hatBasisFun_eq_zero_of_succ_le hab hN j (uniformMeshNode_mono hab.le N hlt)
  · exact hatBasisFun_eq_zero_of_le_pred hab hN (by omega)
      (uniformMeshNode_mono hab.le N (by omega))

/-- Kronecker-delta identity `φ_j(x_k) = if j = k then 1 else 0` when `a < b` and `1 ≤ N`. -/
theorem hatBasisFun_node {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (j k : ℕ) :
    hatBasisFun a b N j (uniformMeshNode a b N k) = if j = k then 1 else 0 := by
  split_ifs with h
  · exact h ▸ hatBasisFun_node_self a b N j
  · exact hatBasisFun_node_of_ne hab hN h

/-- The **homogeneous `P_1` finite element subspace** `V_{h, 0}` of `ℝ → ℝ`, spanned by the
interior nodal hat functions `{φ_j | 0 < j < N}`. -/
def homogP1Submodule (a b : ℝ) (N : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ ((hatBasisFun a b N) '' (Finset.Ioo 0 N : Set ℕ))

/-- Definitional unfolding of `Real.homogP1Submodule`. -/
theorem homogP1Submodule_def (a b : ℝ) (N : ℕ) :
    homogP1Submodule a b N =
      Submodule.span ℝ ((hatBasisFun a b N) '' (Finset.Ioo 0 N : Set ℕ)) := by rfl

/-- Every interior hat basis function `φ_j` (`0 < j < N`) belongs to `Real.homogP1Submodule`. -/
theorem hatBasisFun_mem_homogP1Submodule (a b : ℝ) (N : ℕ) {j : ℕ} (hj0 : 0 < j) (hjN : j < N) :
    hatBasisFun a b N j ∈ homogP1Submodule a b N :=
  Submodule.subset_span ⟨j, Finset.mem_coe.mpr (Finset.mem_Ioo.mpr ⟨hj0, hjN⟩), rfl⟩

/-- The **global nodal `P_1` interpolant** `(I_h u)(x) = ∑_{j = 1}^{N - 1} u(x_j) φ_j(x)` associated
with an `N`-cell uniform mesh on `[a, b]` with homogeneous Dirichlet boundary values. -/
def globalP1Interp (a b : ℝ) (N : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ioo 0 N, u (uniformMeshNode a b N j) * hatBasisFun a b N j x

/-- Definitional unfolding of `Real.globalP1Interp`. -/
theorem globalP1Interp_def (a b : ℝ) (N : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    globalP1Interp a b N u x =
      ∑ j ∈ Finset.Ioo 0 N, u (uniformMeshNode a b N j) * hatBasisFun a b N j x := by rfl

/-- Pointwise sum identity writing `Real.globalP1Interp a b N u` as a linear combination of
interior hat basis functions in `ℝ → ℝ`. -/
theorem globalP1Interp_eq_sum_smul (a b : ℝ) (N : ℕ) (u : ℝ → ℝ) :
    globalP1Interp a b N u =
      ∑ j ∈ Finset.Ioo 0 N, u (uniformMeshNode a b N j) • hatBasisFun a b N j := by
  ext x
  simp [globalP1Interp_def, Finset.sum_apply, Pi.smul_apply]

/-- Every global nodal `P_1` interpolant lies in `Real.homogP1Submodule a b N`. -/
theorem globalP1Interp_mem_homogP1Submodule (a b : ℝ) (N : ℕ) (u : ℝ → ℝ) :
    globalP1Interp a b N u ∈ homogP1Submodule a b N := by
  rw [globalP1Interp_eq_sum_smul]
  refine sum_mem fun j hj ↦ Submodule.smul_mem _ _ ?_
  rw [Finset.mem_Ioo] at hj
  exact hatBasisFun_mem_homogP1Submodule a b N hj.1 hj.2

/-- Every global nodal `P_1` interpolant is continuous on `ℝ`. -/
theorem continuous_globalP1Interp (a b : ℝ) (N : ℕ) (u : ℝ → ℝ) :
    Continuous (globalP1Interp a b N u) := by
  rw [show globalP1Interp a b N u =
      fun x ↦ ∑ j ∈ Finset.Ioo 0 N, u (uniformMeshNode a b N j) * hatBasisFun a b N j x from rfl]
  have hcont : ∀ j ∈ Finset.Ioo 0 N,
      Continuous (fun x ↦ u (uniformMeshNode a b N j) * hatBasisFun a b N j x) :=
    fun j _ ↦ continuous_const.mul (continuous_hatBasisFun a b N j)
  fun_prop

/-- The global nodal `P_1` interpolant of the zero function vanishes identically. -/
@[simp, grind =]
theorem globalP1Interp_zero (a b : ℝ) (N : ℕ) :
    globalP1Interp a b N 0 = 0 := by ext x; simp [globalP1Interp_def]

/-- Bundled `ℝ`-linear global nodal `P_1` interpolation operator `(ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)`. -/
def globalP1InterpLM (a b : ℝ) (N : ℕ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := globalP1Interp a b N
  map_add' u v := by ext x; simp [globalP1Interp_def, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by ext x; simp [globalP1Interp_def, mul_assoc, Finset.mul_sum]

/-- Definitional unfolding of `Real.globalP1InterpLM` in terms of `Real.globalP1Interp`. -/
theorem globalP1InterpLM_def (a b : ℝ) (N : ℕ) (u : ℝ → ℝ) :
    globalP1InterpLM a b N u = globalP1Interp a b N u := by rfl

/-- Pointwise evaluation formula for `Real.globalP1InterpLM`. -/
@[simp, grind =]
theorem globalP1InterpLM_apply (a b : ℝ) (N : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    globalP1InterpLM a b N u x =
      ∑ j ∈ Finset.Ioo 0 N, u (uniformMeshNode a b N j) * hatBasisFun a b N j x := by rfl

/-- Homogeneous Dirichlet vanishing at the left endpoint `a` when `a < b`. -/
@[simp, grind =]
theorem globalP1Interp_left {a b : ℝ} (hab : a < b) (N : ℕ) (u : ℝ → ℝ) :
    globalP1Interp a b N u a = 0 := by
  rw [globalP1Interp_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_Ioo] at hj
  have hhat : hatBasisFun a b N j (uniformMeshNode a b N 0) = 0 :=
    hatBasisFun_node_of_ne hab (by omega) hj.1.ne'
  rw [uniformMeshNode_zero] at hhat
  rw [hhat, mul_zero]

/-- Homogeneous Dirichlet vanishing at the right endpoint `b` when `a < b`. -/
@[simp, grind =]
theorem globalP1Interp_right {a b : ℝ} (hab : a < b) (N : ℕ) (u : ℝ → ℝ) :
    globalP1Interp a b N u b = 0 := by
  rw [globalP1Interp_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_Ioo] at hj
  have hhat : hatBasisFun a b N j (uniformMeshNode a b N N) = 0 :=
    hatBasisFun_node_of_ne hab (by omega) hj.2.ne
  rw [uniformMeshNode_self a b (by omega)] at hhat
  rw [hhat, mul_zero]

/-- Interior nodal interpolation: `(I_h u)(x_k) = u(x_k)` for `0 < k < N` when `a < b`. -/
@[simp, grind =]
theorem globalP1Interp_node {a b : ℝ} (hab : a < b) {N k : ℕ} (hk0 : 0 < k) (hkN : k < N)
    (u : ℝ → ℝ) :
    globalP1Interp a b N u (uniformMeshNode a b N k) = u (uniformMeshNode a b N k) := by
  rw [globalP1Interp_def, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    rw [hatBasisFun_node_of_ne hab (by omega) hjk, mul_zero]
  · exact fun hnot ↦ absurd (Finset.mem_Ioo.mpr ⟨hk0, hkN⟩) hnot

/-- Exact reproduction on `Real.homogP1Submodule`: when `a < b`, `Real.globalP1Interp a b N` fixes
every function `v ∈ homogP1Submodule a b N`. -/
theorem globalP1Interp_eq_self_of_mem_homogP1Submodule {a b : ℝ} (hab : a < b) {N : ℕ}
    {v : ℝ → ℝ} (hv : v ∈ homogP1Submodule a b N) :
    globalP1Interp a b N v = v := by
  rw [homogP1Submodule_def] at hv
  change globalP1InterpLM a b N v = v
  refine Submodule.span_induction ?_ (by simp)
    (fun f g _ _ hf hg ↦ by rw [map_add, hf, hg])
    (fun c f _ hf ↦ by rw [map_smul, hf]) hv
  rintro _ ⟨j, hj, rfl⟩
  rw [Finset.mem_coe, Finset.mem_Ioo] at hj
  ext x
  simp only [globalP1InterpLM_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    rw [hatBasisFun_node_of_ne hab (by omega) hkj.symm, zero_mul]
  · exact fun hnot ↦ absurd (Finset.mem_Ioo.mpr hj) hnot

/-- **Cellwise localization of `Real.globalP1Interp`**: if `a < b`, `1 ≤ N`, and `u a = u b = 0`,
then on each mesh subinterval `[x_{j - 1}, x_j]` (`1 ≤ j ≤ N`), `globalP1Interp a b N u` agrees
pointwise with the local endpoint interpolant `endpointLinearInterp x_{j - 1} x_j u`. -/
theorem globalP1Interp_eq_endpointLinearInterp {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ → ℝ} (hua : u a = 0) (hub : u b = 0) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N)
    {x : ℝ} (hx : x ∈ Icc (uniformMeshNode a b N (j - 1)) (uniformMeshNode a b N j)) :
    globalP1Interp a b N u x =
      endpointLinearInterp (uniformMeshNode a b N (j - 1)) (uniformMeshNode a b N j) u x := by
  have hh_pos : 0 < uniformMeshStep a b N := uniformMeshStep_pos hab hN
  have hh_ne : uniformMeshStep a b N ≠ 0 := hh_pos.ne'
  set h := uniformMeshStep a b N
  have hnode_diff : uniformMeshNode a b N j - uniformMeshNode a b N (j - 1) = h :=
    uniformMeshNode_sub_pred a b N hj1
  have hhat_zero : ∀ k : ℕ, k ≠ j - 1 → k ≠ j → hatBasisFun a b N k x = 0 := by
    intro k hkj1 hkj
    rcases lt_or_gt_of_ne hkj1 with hlt | hgt
    · exact hatBasisFun_eq_zero_of_succ_le hab hN k
        ((uniformMeshNode_mono hab.le N (by omega)).trans hx.1)
    · exact hatBasisFun_eq_zero_of_le_pred hab hN (by omega)
        (hx.2.trans (uniformMeshNode_mono hab.le N (by omega)))
  have hhat_prev : hatBasisFun a b N (j - 1) x = (uniformMeshNode a b N j - x) / h := by
    rw [hatBasisFun_def, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    have hval : 1 - (x - uniformMeshNode a b N (j - 1)) / h =
        (uniformMeshNode a b N j - x) / h := by
      rw [eq_div_iff hh_ne]
      linarith [div_mul_cancel₀ (x - uniformMeshNode a b N (j - 1)) hh_ne]
    rw [hval, max_eq_right (div_nonneg (sub_nonneg.mpr hx.2) hh_pos.le)]
  have hhat_curr : hatBasisFun a b N j x = (x - uniformMeshNode a b N (j - 1)) / h := by
    rw [hatBasisFun_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)]
    have hval : 1 - (uniformMeshNode a b N j - x) / h =
        (x - uniformMeshNode a b N (j - 1)) / h := by
      rw [eq_div_iff hh_ne]
      linarith [div_mul_cancel₀ (uniformMeshNode a b N j - x) hh_ne]
    rw [hval, max_eq_right (div_nonneg (sub_nonneg.mpr hx.1) hh_pos.le)]
  have hrange : globalP1Interp a b N u x =
      ∑ k ∈ Finset.range (N + 1), u (uniformMeshNode a b N k) * hatBasisFun a b N k x := by
    rw [globalP1Interp_def]
    refine Finset.sum_subset (fun k hk ↦ ?_) fun k hk hnot ↦ ?_
    · rw [Finset.mem_Ioo] at hk
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_range] at hk
      rw [Finset.mem_Ioo] at hnot
      rcases (show k = 0 ∨ k = N by omega) with rfl | hkN
      · simp [hua]
      · rw [hkN, uniformMeshNode_self a b (by omega), hub, zero_mul]
  have hm1 : j - 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hm2 : j ∈ (Finset.range (N + 1)).erase (j - 1) :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [hrange, ← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
  have hrest : ∑ k ∈ ((Finset.range (N + 1)).erase (j - 1)).erase j,
      u (uniformMeshNode a b N k) * hatBasisFun a b N k x = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    rw [hhat_zero k hk.2.1 hk.1, mul_zero]
  rw [hrest, add_zero, hhat_prev, hhat_curr, endpointLinearInterp_def, hnode_diff,
    show uniformMeshNode a b N j = uniformMeshNode a b N (j - 1) + h by linarith]
  field_simp [hh_ne]
  ring

/-- On `(x_{j - 1}, x_j)` (`1 ≤ j ≤ N`), `deriv (globalP1Interp a b N u) x` equals the cell
difference quotient `(u(x_j) - u(x_{j - 1})) / h_N` whenever `u a = u b = 0`. -/
theorem deriv_globalP1Interp_of_mem_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ → ℝ} (hua : u a = 0) (hub : u b = 0) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N)
    {x : ℝ} (hx : x ∈ Ioo (uniformMeshNode a b N (j - 1)) (uniformMeshNode a b N j)) :
    deriv (globalP1Interp a b N u) x =
      (u (uniformMeshNode a b N j) - u (uniformMeshNode a b N (j - 1))) /
        uniformMeshStep a b N := by
  have heq : EqOn (globalP1Interp a b N u)
      (endpointLinearInterp (uniformMeshNode a b N (j - 1)) (uniformMeshNode a b N j) u)
      (Ioo (uniformMeshNode a b N (j - 1)) (uniformMeshNode a b N j)) :=
    fun t ht ↦ globalP1Interp_eq_endpointLinearInterp hab hN hua hub hj1 hjN ⟨ht.1.le, ht.2.le⟩
  rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) heq),
    deriv_endpointLinearInterp, uniformMeshNode_sub_pred a b N hj1]

end UniformMeshP1

/-! ### Local and Global `P_1` Interpolation Error Bounds on Intervals -/

section P1ErrorBounds

private lemma sq_sub_le_mul_intervalIntegral_deriv_sq {v : ℝ → ℝ} {a b : ℝ}
    (hv : ∀ x ∈ Icc a b, DifferentiableAt ℝ v x)
    (hv' : ContinuousOn (deriv v) (Icc a b))
    (hab : a ≤ b) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (v x - v y) ^ 2 ≤ (b - a) * ∫ t in a..b, (deriv v t) ^ 2 := by
  wlog hxy : y ≤ x generalizing x y
  · linarith [this hy hx (le_of_not_ge hxy), show (v x - v y) ^ 2 = (v y - v x) ^ 2 by ring]
  have hint_nonneg : 0 ≤ ∫ t in a..b, (deriv v t) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hxy with rfl | hyx
  · rw [sub_self, zero_pow two_ne_zero]
    exact mul_nonneg (sub_nonneg.mpr hab) hint_nonneg
  · have hyx_sub : Icc y x ⊆ Icc a b := Icc_subset_Icc hy.1 hx.2
    have huIcc : uIcc y x = Icc y x := uIcc_of_le hyx.le
    have hcont_yx : ContinuousOn (deriv v) (uIcc y x) := hv'.mono (huIcc ▸ hyx_sub)
    have hftc : ∫ t in y..x, deriv v t = v x - v y :=
      intervalIntegral.integral_deriv_eq_sub' v rfl
        (fun t ht ↦ hv t (hyx_sub (huIcc ▸ ht))) hcont_yx
    have hint1 : IntervalIntegrable (deriv v) volume y x := hcont_yx.intervalIntegrable
    have hint2 : IntervalIntegrable (fun t ↦ (deriv v t) ^ 2) volume y x :=
      (hcont_yx.pow 2).intervalIntegrable
    set d : ℝ := x - y
    set δ : ℝ := v x - v y
    have hquad_nonneg : 0 ≤ ∫ t in y..x, (d * deriv v t - δ) ^ 2 :=
      intervalIntegral.integral_nonneg hyx.le fun _ _ ↦ sq_nonneg _
    have hquad_eq :
        ∫ t in y..x, (d * deriv v t - δ) ^ 2 =
          d ^ 2 * (∫ t in y..x, (deriv v t) ^ 2) - d * δ ^ 2 := by
      have hexp : (fun t ↦ (d * deriv v t - δ) ^ 2) =
          fun t ↦ d ^ 2 * (deriv v t) ^ 2 - (2 * d * δ) * deriv v t + δ ^ 2 := by ext t; ring
      rw [hexp, intervalIntegral.integral_add
        ((hint2.const_mul (d ^ 2)).sub (hint1.const_mul (2 * d * δ))) intervalIntegrable_const,
        intervalIntegral.integral_sub (hint2.const_mul (d ^ 2)) (hint1.const_mul (2 * d * δ)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, hftc]
      change d ^ 2 * (∫ t in y..x, (deriv v t) ^ 2) - 2 * d * δ * δ + d * δ ^ 2 = _
      ring
    have hcs : δ ^ 2 ≤ d * ∫ t in y..x, (deriv v t) ^ 2 :=
      le_of_mul_le_mul_left (by linarith) (sub_pos.mpr hyx)
    have hay : IntervalIntegrable (fun t ↦ (deriv v t) ^ 2) volume a y :=
      ((hv'.pow 2).mono ((uIcc_of_le hy.1).symm ▸ Icc_subset_Icc_right hy.2)).intervalIntegrable
    have hxb : IntervalIntegrable (fun t ↦ (deriv v t) ^ 2) volume x b :=
      ((hv'.pow 2).mono ((uIcc_of_le hx.2).symm ▸ Icc_subset_Icc_left hx.1)).intervalIntegrable
    have hsplit : (∫ t in a..y, (deriv v t) ^ 2) + (∫ t in y..x, (deriv v t) ^ 2) +
        (∫ t in x..b, (deriv v t) ^ 2) = ∫ t in a..b, (deriv v t) ^ 2 := by
      rw [intervalIntegral.integral_add_adjacent_intervals hay hint2,
        intervalIntegral.integral_add_adjacent_intervals (hay.trans hint2) hxb]
    have hay0 : 0 ≤ ∫ t in a..y, (deriv v t) ^ 2 :=
      intervalIntegral.integral_nonneg hy.1 fun _ _ ↦ sq_nonneg _
    have hxb0 : 0 ≤ ∫ t in x..b, (deriv v t) ^ 2 :=
      intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _
    have hmono_int : ∫ t in y..x, (deriv v t) ^ 2 ≤ ∫ t in a..b, (deriv v t) ^ 2 := by linarith
    exact hcs.trans (mul_le_mul (by linarith [hy.1, hx.2]) hmono_int
      (intervalIntegral.integral_nonneg hyx.le fun _ _ ↦ sq_nonneg _) (sub_nonneg.mpr hab))

private lemma intervalIntegral_sub_sq_le_sq_mul_deriv_sq {v : ℝ → ℝ} {a b y : ℝ}
    (hv : ContDiff ℝ 1 v) (hab : a ≤ b) (hy : y ∈ Icc a b) :
    ∫ x in a..b, (v x - v y) ^ 2 ≤ (b - a) ^ 2 * ∫ x in a..b, (deriv v x) ^ 2 := by
  have hint_lhs : IntervalIntegrable (fun x ↦ (v x - v y) ^ 2) volume a b :=
    ((hv.continuous.sub continuous_const).pow 2).intervalIntegrable a b
  have hmono := intervalIntegral.integral_mono_on hab hint_lhs intervalIntegrable_const fun x hx ↦
    sq_sub_le_mul_intervalIntegral_deriv_sq (fun z _ ↦ hv.differentiable one_ne_zero z)
      hv.continuous_deriv_one.continuousOn hab hx hy
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith [show (b - a) * ((b - a) * ∫ t in a..b, (deriv v t) ^ 2) =
    (b - a) ^ 2 * ∫ t in a..b, (deriv v t) ^ 2 by ring]

private lemma intervalIntegral_eq_setIntegral_Icc {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Icc a b, f x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Derivative of the local `P_1` interpolation error `e = u - I_{[a, b]} u` for a differentiable
function `u : ℝ → ℝ`. -/
theorem deriv_sub_endpointLinearInterp (a b : ℝ) {u : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) :
    deriv (fun t ↦ u t - endpointLinearInterp a b u t) x =
      deriv u x - (u b - u a) / (b - a) :=
  (hu.hasDerivAt.sub (hasDerivAt_endpointLinearInterp a b u x)).deriv

/-- **Local `P_1` `H^1`-seminorm error bound** (`intervalIntegral` form): for `a < b` and
`u ∈ C^2(ℝ)`, the squared slope error integral on `a..b` is at most `(b - a) ^ 2 * ∫ (u'') ^ 2`. -/
theorem intervalIntegral_deriv_sub_endpointLinearInterp_sq_le {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ∫ x in a..b, (deriv u x - (u b - u a) / (b - a)) ^ 2 ≤
      (b - a) ^ 2 * ∫ x in a..b, (deriv (deriv u) x) ^ 2 := by
  let e : ℝ → ℝ := fun x ↦ u x - endpointLinearInterp a b u x
  have hea : e a = 0 := by simp [e]
  have heb : e b = 0 := by simp [e, endpointLinearInterp_right hab.ne]
  have he_cont : Continuous e := hu.continuous.sub (continuous_endpointLinearInterp a b u)
  obtain ⟨ξ, hξ, hξ0⟩ := exists_deriv_eq_zero hab he_cont.continuousOn (hea.trans heb.symm)
  have hderiv_ξ : deriv e ξ = deriv u ξ - (u b - u a) / (b - a) :=
    deriv_sub_endpointLinearInterp a b ((hu.of_le one_le_two).differentiable one_ne_zero ξ)
  have hslope : (u b - u a) / (b - a) = deriv u ξ := by linarith
  simp_rw [hslope]
  exact intervalIntegral_sub_sq_le_sq_mul_deriv_sq hu.deriv' hab.le ⟨hξ.1.le, hξ.2.le⟩

/-- **Local `P_1` `H^1`-seminorm error bound** (`Set.Icc` Bochner integral form): for `a < b` and
`u ∈ C^2(ℝ)`, the squared slope error integral on `Icc a b` is at most `(b - a) ^ 2` times the
squared second-derivative integral on `Icc a b`. -/
theorem setIntegral_deriv_sub_endpointLinearInterp_sq_le {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ∫ x in Icc a b, (deriv u x - (u b - u a) / (b - a)) ^ 2 ≤
      (b - a) ^ 2 * ∫ x in Icc a b, (deriv (deriv u) x) ^ 2 := by
  rw [← intervalIntegral_eq_setIntegral_Icc hab.le, ← intervalIntegral_eq_setIntegral_Icc hab.le]
  exact intervalIntegral_deriv_sub_endpointLinearInterp_sq_le hab hu

/-- **Local `P_1` `L^2` error bound** (`intervalIntegral` form): for `a < b` and `u ∈ C^2(ℝ)`,
the squared `L^2` error integral on `a..b` is at most `(b - a) ^ 4 * ∫ x in a..b, (u'' x) ^ 2`. -/
theorem intervalIntegral_sub_endpointLinearInterp_sq_le {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ∫ x in a..b, (u x - endpointLinearInterp a b u x) ^ 2 ≤
      (b - a) ^ 4 * ∫ x in a..b, (deriv (deriv u) x) ^ 2 := by
  let e : ℝ → ℝ := fun x ↦ u x - endpointLinearInterp a b u x
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have he1 : ContDiff ℝ 1 e := hu1.sub (contDiff_endpointLinearInterp a b u 1)
  have hea : e a = 0 := by simp [e]
  have hderiv_e : deriv e = fun x ↦ deriv u x - (u b - u a) / (b - a) :=
    funext fun x ↦ deriv_sub_endpointLinearInterp a b (hu1.differentiable one_ne_zero x)
  have hpoinc := intervalIntegral_sub_sq_le_sq_mul_deriv_sq he1 hab.le ⟨le_rfl, hab.le⟩
  simp only [hea, sub_zero, hderiv_e] at hpoinc
  have hH1 := mul_le_mul_of_nonneg_left
    (intervalIntegral_deriv_sub_endpointLinearInterp_sq_le hab hu) (sq_nonneg (b - a))
  linarith [show (b - a) ^ 2 * ((b - a) ^ 2 * ∫ x in a..b, (deriv (deriv u) x) ^ 2) =
    (b - a) ^ 4 * ∫ x in a..b, (deriv (deriv u) x) ^ 2 by ring]

/-- **Local `P_1` `L^2` error bound** (`Set.Icc` Bochner integral form): for `a < b` and
`u ∈ C^2(ℝ)`, the squared `L^2` interpolation error on `Icc a b` is bounded by `(b - a) ^ 4` times
the squared second-derivative integral on `Icc a b`. -/
theorem setIntegral_sub_endpointLinearInterp_sq_le {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ∫ x in Icc a b, (u x - endpointLinearInterp a b u x) ^ 2 ≤
      (b - a) ^ 4 * ∫ x in Icc a b, (deriv (deriv u) x) ^ 2 := by
  rw [← intervalIntegral_eq_setIntegral_Icc hab.le, ← intervalIntegral_eq_setIntegral_Icc hab.le]
  exact intervalIntegral_sub_endpointLinearInterp_sq_le hab hu

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc 1 N, f j = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma sum_intervalIntegral_uniformMeshNode (a b : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∑ j ∈ Finset.Icc 1 N,
        (∫ x in uniformMeshNode a b N (j - 1)..uniformMeshNode a b N j, f x) =
      ∫ x in a..b, f x := by
  rw [sum_Icc_one_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
    hf.intervalIntegrable (uniformMeshNode a b N k) (uniformMeshNode a b N (k + 1)),
    uniformMeshNode_zero, uniformMeshNode_self a b (by omega)]

/-- **Global uniform-mesh broken `H^1` `P_1` interpolation bound**: for `a < b`, `1 ≤ N`, and
`u ∈ C^2(ℝ)`, summing the cellwise squared `H^1` slope errors over the `N` uniform mesh subintervals
yields `≤ h_N ^ 2 * ∫ x in a..b, (deriv (deriv u) x) ^ 2`. -/
theorem sum_intervalIntegral_deriv_sub_globalP1Interp_sq_le {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 1 ≤ N) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ∑ j ∈ Finset.Icc 1 N,
        (∫ x in uniformMeshNode a b N (j - 1)..uniformMeshNode a b N j,
          (deriv u x -
            (u (uniformMeshNode a b N j) - u (uniformMeshNode a b N (j - 1))) /
              uniformMeshStep a b N) ^ 2) ≤
      (uniformMeshStep a b N) ^ 2 * ∫ x in a..b, (deriv (deriv u) x) ^ 2 := by
  have hu''_sq_cont : Continuous (fun x ↦ (deriv (deriv u) x) ^ 2) :=
    (hu.deriv'.continuous_deriv_one).pow 2
  have hsum : ∑ j ∈ Finset.Icc 1 N,
      (∫ x in uniformMeshNode a b N (j - 1)..uniformMeshNode a b N j,
        (deriv u x -
          (u (uniformMeshNode a b N j) - u (uniformMeshNode a b N (j - 1))) /
            uniformMeshStep a b N) ^ 2) ≤
      ∑ j ∈ Finset.Icc 1 N,
        (uniformMeshStep a b N) ^ 2 *
          ∫ x in uniformMeshNode a b N (j - 1)..uniformMeshNode a b N j,
            (deriv (deriv u) x) ^ 2 := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hloc := intervalIntegral_deriv_sub_endpointLinearInterp_sq_le
      (uniformMeshNode_strictMono hab hN (by omega : j - 1 < j)) hu
    rwa [uniformMeshNode_sub_pred a b N hj.1] at hloc
  rwa [← Finset.mul_sum, sum_intervalIntegral_uniformMeshNode a b hN hu''_sq_cont] at hsum

/-- **Global uniform-mesh `L^2` `P_1` interpolation bound** (`intervalIntegral` form): for `a < b`,
`1 ≤ N`, and `u ∈ C^2(ℝ)` with `u a = 0` and `u b = 0`,
`∫ x in a..b, (u x - globalP1Interp a b N u x) ^ 2 ≤ h_N ^ 4 * ∫ x in a..b, (u'' x) ^ 2`. -/
theorem intervalIntegral_sub_globalP1Interp_sq_le {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 1 ≤ N) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hua : u a = 0) (hub : u b = 0) :
    ∫ x in a..b, (u x - globalP1Interp a b N u x) ^ 2 ≤
      (uniformMeshStep a b N) ^ 4 * ∫ x in a..b, (deriv (deriv u) x) ^ 2 := by
  have herr_cont : Continuous (fun x ↦ (u x - globalP1Interp a b N u x) ^ 2) :=
    (hu.continuous.sub (continuous_globalP1Interp a b N u)).pow 2
  have hu''_sq_cont : Continuous (fun x ↦ (deriv (deriv u) x) ^ 2) :=
    (hu.deriv'.continuous_deriv_one).pow 2
  rw [← sum_intervalIntegral_uniformMeshNode a b hN herr_cont,
    ← sum_intervalIntegral_uniformMeshNode a b hN hu''_sq_cont, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hle : uniformMeshNode a b N (j - 1) ≤ uniformMeshNode a b N j :=
    uniformMeshNode_mono hab.le N (by omega)
  have hcongr : ∫ x in uniformMeshNode a b N (j - 1)..uniformMeshNode a b N j,
      (u x - globalP1Interp a b N u x) ^ 2 =
      ∫ x in uniformMeshNode a b N (j - 1)..uniformMeshNode a b N j,
        (u x - endpointLinearInterp (uniformMeshNode a b N (j - 1))
          (uniformMeshNode a b N j) u x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hle] at hx
    rw [globalP1Interp_eq_endpointLinearInterp hab hN hua hub hj.1 hj.2 hx]
  rw [hcongr]
  have hloc := intervalIntegral_sub_endpointLinearInterp_sq_le
    (uniformMeshNode_strictMono hab hN (by omega : j - 1 < j)) hu
  rwa [uniformMeshNode_sub_pred a b N hj.1] at hloc

/-- **Global uniform-mesh `L^2` `P_1` interpolation bound** (`Set.Icc` Bochner integral form): for
`a < b`, `1 ≤ N`, and `u ∈ C^2(ℝ)` with `u a = 0` and `u b = 0`,
`∫ x in Icc a b, (u x - globalP1Interp a b N u x) ^ 2 ≤ h_N ^ 4 * ∫ x in Icc a b, (u'' x) ^ 2`. -/
theorem setIntegral_sub_globalP1Interp_sq_le {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 1 ≤ N) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hua : u a = 0) (hub : u b = 0) :
    ∫ x in Icc a b, (u x - globalP1Interp a b N u x) ^ 2 ≤
      (uniformMeshStep a b N) ^ 4 * ∫ x in Icc a b, (deriv (deriv u) x) ^ 2 := by
  rw [← intervalIntegral_eq_setIntegral_Icc hab.le, ← intervalIntegral_eq_setIntegral_Icc hab.le]
  exact intervalIntegral_sub_globalP1Interp_sq_le hab hN hu hua hub

/-- Non-vacuity and sharpness witness on `[0, 1]`: the smooth bubble `u(x) = x * (1 - x)` satisfies
`ContDiff ℝ 2 u`, `u 0 = 0`, `u 1 = 0`, and strictly positive `L^2` interpolation error `1 / 30` at
`N = 1` bounded by `h_1 ^ 4 * ∫_0^1 |u''|^2`. -/
theorem exists_contDiff_two_pos_sub_globalP1Interp_sq :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ u 0 = 0 ∧ u 1 = 0 ∧
      0 < ∫ x in (0 : ℝ)..1, (u x - globalP1Interp 0 1 1 u x) ^ 2 ∧
      ∫ x in (0 : ℝ)..1, (u x - globalP1Interp 0 1 1 u x) ^ 2 ≤
        (uniformMeshStep 0 1 1) ^ 4 * ∫ x in (0 : ℝ)..1, (deriv (deriv u) x) ^ 2 := by
  let u : ℝ → ℝ := fun x ↦ x * (1 - x)
  have hu : ContDiff ℝ 2 u := by rw [show u = fun x : ℝ ↦ x * (1 - x) from rfl]; fun_prop
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u 1 = 0 := by simp [u]
  refine ⟨u, hu, hu0, hu1, ?_,
    intervalIntegral_sub_globalP1Interp_sq_le zero_lt_one le_rfl hu hu0 hu1⟩
  have hzero : ∀ x, globalP1Interp 0 1 1 u x = 0 := fun x ↦ by
    rw [globalP1Interp_def, show Finset.Ioo 0 1 = ∅ by decide, Finset.sum_empty]
  simp_rw [hzero, sub_zero]
  have hprim : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ ↦ t ^ 3 / 3 - t ^ 4 / 2 + t ^ 5 / 5) ((u x) ^ 2) x := fun x ↦ by
    have hp3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (3 * x ^ 2 / 3) x := by
      simpa using (hasDerivAt_pow 3 x).div_const 3
    have hp4 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 2) (4 * x ^ 3 / 2) x := by
      simpa using (hasDerivAt_pow 4 x).div_const 2
    have hp5 : HasDerivAt (fun t : ℝ ↦ t ^ 5 / 5) (5 * x ^ 4 / 5) x := by
      simpa using (hasDerivAt_pow 5 x).div_const 5
    convert (hp3.sub hp4).add hp5 using 1
    simp only [u]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hprim x)
    ((hu.continuous.pow 2).intervalIntegrable 0 1)]
  norm_num

end P1ErrorBounds

end Real

/-! ### Céa `O(h)` Energy Convergence Rate and Aubin–Nitsche `O(h^2)` `L^2` Rate -/

namespace IsCoercive

section CeaRates

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- **Céa `O(h)` energy convergence rate** (explicit continuity constant `M`): if `W` satisfies the
approximation bound `Metric.infDist u W ≤ C_int * h * u_reg`, then the Galerkin projection error
satisfies `‖u - P_W u‖ ≤ (M / α) * C_int * h * u_reg`. -/
theorem norm_sub_galerkinProjector_le_of_mesh_rate_of_bound (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] {α M C_int h u_reg : ℝ}
    (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v)
    (hM : 0 ≤ M) (hbdd : ∀ x y : V, |B x y| ≤ M * ‖x‖ * ‖y‖)
    {u : V} (hint : Metric.infDist u (W : Set V) ≤ C_int * h * u_reg) :
    ‖u - hB.galerkinProjector W u‖ ≤ (M / α) * C_int * h * u_reg := by
  have h1 := hB.norm_sub_galerkinProjector_le_mul_infDist_of_bound W hα hcoer hM hbdd u
  have h2 := mul_le_mul_of_nonneg_left hint (div_nonneg hM hα.le)
  linarith [show (M / α) * (C_int * h * u_reg) = (M / α) * C_int * h * u_reg by ring]

/-- **Céa `O(h)` energy convergence rate** in terms of `‖B‖`: if
`Metric.infDist u W ≤ C_int * h * u_reg`, then `‖u - P_W u‖ ≤ (‖B‖ / α) * C_int * h * u_reg`. -/
theorem norm_sub_galerkinProjector_le_of_mesh_rate (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] {α C_int h u_reg : ℝ}
    (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v)
    {u : V} (hint : Metric.infDist u (W : Set V) ≤ C_int * h * u_reg) :
    ‖u - hB.galerkinProjector W u‖ ≤ (‖B‖ / α) * C_int * h * u_reg := by
  have h1 := hB.norm_sub_galerkinProjector_le_mul_infDist W hα hcoer u
  have h2 := mul_le_mul_of_nonneg_left hint (div_nonneg (norm_nonneg B) hα.le)
  linarith [show (‖B‖ / α) * (C_int * h * u_reg) = (‖B‖ / α) * C_int * h * u_reg by ring]

/-- **Symmetric Céa `O(h)` energy convergence rate** (explicit `M`): when `B` is symmetric and
`Metric.infDist u W ≤ C_int * h * u_reg`, `‖u - P_W u‖ ≤ √(M / α) * C_int * h * u_reg`. -/
theorem norm_sub_galerkinProjector_le_sqrt_of_mesh_rate_of_bound (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (hSymm : ∀ x y : V, B x y = B y x)
    {α M C_int h u_reg : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v)
    (hM : 0 ≤ M) (hbdd : ∀ x y : V, |B x y| ≤ M * ‖x‖ * ‖y‖)
    {u : V} (hint : Metric.infDist u (W : Set V) ≤ C_int * h * u_reg) :
    ‖u - hB.galerkinProjector W u‖ ≤ Real.sqrt (M / α) * C_int * h * u_reg := by
  have h1 := hB.norm_sub_galerkinProjector_le_sqrt_mul_infDist_of_bound W hSymm hα hcoer hM hbdd u
  have h2 := mul_le_mul_of_nonneg_left hint (Real.sqrt_nonneg (M / α))
  linarith [show Real.sqrt (M / α) * (C_int * h * u_reg) =
    Real.sqrt (M / α) * C_int * h * u_reg by ring]

/-- **Symmetric Céa `O(h)` energy convergence rate** in terms of `‖B‖`: when `B` is symmetric and
`Metric.infDist u W ≤ C_int * h * u_reg`, `‖u - P_W u‖ ≤ √(‖B‖ / α) * C_int * h * u_reg`. -/
theorem norm_sub_galerkinProjector_le_sqrt_of_mesh_rate (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (hSymm : ∀ x y : V, B x y = B y x)
    {α C_int h u_reg : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v)
    {u : V} (hint : Metric.infDist u (W : Set V) ≤ C_int * h * u_reg) :
    ‖u - hB.galerkinProjector W u‖ ≤ Real.sqrt (‖B‖ / α) * C_int * h * u_reg := by
  have h1 := hB.norm_sub_galerkinProjector_le_sqrt_mul_infDist W hSymm hα hcoer u
  have h2 := mul_le_mul_of_nonneg_left hint (Real.sqrt_nonneg (‖B‖ / α))
  linarith [show Real.sqrt (‖B‖ / α) * (C_int * h * u_reg) =
    Real.sqrt (‖B‖ / α) * C_int * h * u_reg by ring]

end CeaRates

section AubinNitscheRates

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- **Aubin–Nitsche `O(h^2)` pivot-space superlinear convergence rate** (explicit `M`): if
`Metric.infDist u W ≤ C_int * h * u_reg` and the adjoint dual solution satisfies
`Metric.infDist (ψ_g) W ≤ C_adj * h * ‖g‖` for all `g : H` with `0 ≤ C_adj * h`, then
`‖ι (u - P_W u)‖ ≤ (M ^ 2 / α) * C_int * C_adj * h ^ 2 * u_reg`. -/
theorem norm_map_sub_galerkinProjector_le_of_mesh_rate_of_bound (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (ι : V →L[ℝ] H)
    {α M C_int C_adj h u_reg : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v)
    (hM : 0 ≤ M) (hbdd : ∀ x y : V, |B x y| ≤ M * ‖x‖ * ‖y‖)
    (hσ : 0 ≤ C_adj * h)
    (hadj : ∀ g : H, Metric.infDist (hB.adjointDualSolution ι g) (W : Set V) ≤ C_adj * h * ‖g‖)
    {u : V} (hint : Metric.infDist u (W : Set V) ≤ C_int * h * u_reg) :
    ‖ι (u - hB.galerkinProjector W u)‖ ≤
      (M ^ 2 / α) * C_int * C_adj * h ^ 2 * u_reg := by
  have h1 := hB.norm_map_sub_galerkinProjector_le_mul_infDist_of_bound W ι hα hcoer hM hbdd hσ
    hadj u
  have h2 := mul_le_mul_of_nonneg_left hint (mul_nonneg (div_nonneg (sq_nonneg M) hα.le) hσ)
  linarith [show (M ^ 2 / α) * (C_adj * h) * (C_int * h * u_reg) =
    (M ^ 2 / α) * C_int * C_adj * h ^ 2 * u_reg by ring]

/-- **Aubin–Nitsche `O(h^2)` pivot-space superlinear convergence rate** in terms of `‖B‖`: under
primal approximation `Metric.infDist u W ≤ C_int * h * u_reg` and adjoint approximation
`Metric.infDist (ψ_g) W ≤ C_adj * h * ‖g‖` with `0 ≤ C_adj * h`,
`‖ι (u - P_W u)‖ ≤ (‖B‖ ^ 2 / α) * C_int * C_adj * h ^ 2 * u_reg`. -/
theorem norm_map_sub_galerkinProjector_le_of_mesh_rate (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (ι : V →L[ℝ] H)
    {α C_int C_adj h u_reg : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v)
    (hσ : 0 ≤ C_adj * h)
    (hadj : ∀ g : H, Metric.infDist (hB.adjointDualSolution ι g) (W : Set V) ≤ C_adj * h * ‖g‖)
    {u : V} (hint : Metric.infDist u (W : Set V) ≤ C_int * h * u_reg) :
    ‖ι (u - hB.galerkinProjector W u)‖ ≤
      (‖B‖ ^ 2 / α) * C_int * C_adj * h ^ 2 * u_reg := by
  have h1 := hB.norm_map_sub_galerkinProjector_le_mul_infDist W ι hα hcoer hσ hadj u
  have h2 := mul_le_mul_of_nonneg_left hint (mul_nonneg (div_nonneg (sq_nonneg ‖B‖) hα.le) hσ)
  linarith [show (‖B‖ ^ 2 / α) * (C_adj * h) * (C_int * h * u_reg) =
    (‖B‖ ^ 2 / α) * C_int * C_adj * h ^ 2 * u_reg by ring]

/-- **Symmetric Aubin–Nitsche `O(h^2)` pivot-space convergence rate** (explicit `M`): when `B` is
symmetric, `‖ι (u - P_W u)‖ ≤ M * √(M / α) * C_int * C_adj * h ^ 2 * u_reg`. -/
theorem norm_map_sub_galerkinProjector_le_of_symm_of_mesh_rate_of_bound (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (ι : V →L[ℝ] H) (hSymm : ∀ x y : V, B x y = B y x)
    {α M C_int C_adj h u_reg : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v)
    (hM : 0 ≤ M) (hbdd : ∀ x y : V, |B x y| ≤ M * ‖x‖ * ‖y‖)
    (hσ : 0 ≤ C_adj * h)
    (hadj : ∀ g : H, Metric.infDist (hB.adjointDualSolution ι g) (W : Set V) ≤ C_adj * h * ‖g‖)
    {u : V} (hint : Metric.infDist u (W : Set V) ≤ C_int * h * u_reg) :
    ‖ι (u - hB.galerkinProjector W u)‖ ≤
      M * Real.sqrt (M / α) * C_int * C_adj * h ^ 2 * u_reg := by
  have h1 := hB.norm_map_sub_galerkinProjector_le_of_bound W ι hM hbdd hσ hadj u
  have h2 := mul_le_mul_of_nonneg_left
    (hB.norm_sub_galerkinProjector_le_sqrt_of_mesh_rate_of_bound W hSymm hα hcoer hM hbdd hint)
    (mul_nonneg hM hσ)
  linarith [show M * (C_adj * h) * (Real.sqrt (M / α) * C_int * h * u_reg) =
    M * Real.sqrt (M / α) * C_int * C_adj * h ^ 2 * u_reg by ring]

/-- **Symmetric Aubin–Nitsche `O(h^2)` pivot-space convergence rate** in terms of `‖B‖`: when `B`
is symmetric, `‖ι (u - P_W u)‖ ≤ ‖B‖ * √(‖B‖ / α) * C_int * C_adj * h ^ 2 * u_reg`. -/
theorem norm_map_sub_galerkinProjector_le_of_symm_of_mesh_rate (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (ι : V →L[ℝ] H) (hSymm : ∀ x y : V, B x y = B y x)
    {α C_int C_adj h u_reg : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v)
    (hσ : 0 ≤ C_adj * h)
    (hadj : ∀ g : H, Metric.infDist (hB.adjointDualSolution ι g) (W : Set V) ≤ C_adj * h * ‖g‖)
    {u : V} (hint : Metric.infDist u (W : Set V) ≤ C_int * h * u_reg) :
    ‖ι (u - hB.galerkinProjector W u)‖ ≤
      ‖B‖ * Real.sqrt (‖B‖ / α) * C_int * C_adj * h ^ 2 * u_reg := by
  have h1 := hB.norm_map_sub_galerkinProjector_le W ι hσ hadj u
  have h2 := mul_le_mul_of_nonneg_left
    (hB.norm_sub_galerkinProjector_le_sqrt_of_mesh_rate W hSymm hα hcoer hint)
    (mul_nonneg (norm_nonneg B) hσ)
  linarith [show ‖B‖ * (C_adj * h) * (Real.sqrt (‖B‖ / α) * C_int * h * u_reg) =
    ‖B‖ * Real.sqrt (‖B‖ / α) * C_int * C_adj * h ^ 2 * u_reg by ring]

/-- **Mesh-indexed `O(h_N)` energy and `O(h_N^2)` pivot-space convergence rates** for a sequence of
complete Galerkin subspaces `W : ℕ → Submodule ℝ V` with mesh sizes `h : ℕ → ℝ`. -/
theorem norm_sub_and_map_sub_galerkinProjector_le_of_mesh_family (hB : IsCoercive B)
    (W : ℕ → Submodule ℝ V) [∀ N, CompleteSpace (W N)] (ι : V →L[ℝ] H)
    {α M C_int C_adj u_reg : ℝ} {h : ℕ → ℝ} {N : ℕ}
    (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v)
    (hM : 0 ≤ M) (hbdd : ∀ x y : V, |B x y| ≤ M * ‖x‖ * ‖y‖)
    (hC_adj : 0 ≤ C_adj) (hh : 0 ≤ h N)
    (hadj : ∀ g : H,
      Metric.infDist (hB.adjointDualSolution ι g) (W N : Set V) ≤ C_adj * h N * ‖g‖)
    {u : V} (hint : Metric.infDist u (W N : Set V) ≤ C_int * h N * u_reg) :
    ‖u - hB.galerkinProjector (W N) u‖ ≤ (M / α) * C_int * h N * u_reg ∧
      ‖ι (u - hB.galerkinProjector (W N) u)‖ ≤
        (M ^ 2 / α) * C_int * C_adj * (h N) ^ 2 * u_reg :=
  ⟨hB.norm_sub_galerkinProjector_le_of_mesh_rate_of_bound (W N) hα hcoer hM hbdd hint,
   hB.norm_map_sub_galerkinProjector_le_of_mesh_rate_of_bound (W N) ι hα hcoer hM hbdd
     (mul_nonneg hC_adj hh) hadj hint⟩

end AubinNitscheRates

end IsCoercive

end
