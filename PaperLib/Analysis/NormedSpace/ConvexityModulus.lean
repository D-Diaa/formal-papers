module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Convex.Uniform.Modulus

import TauCeti.MeasureTheory.Function.Lp.ModulusOfConvexity

/-!
# Relative-Norm and Classical Moduli of Uniform Convexity

This module develops classical unit-ball moduli of uniform convexity
(`PaperLib.NormedSpace.IsClassicalConvexityModulus`), relative-norm Kohlenbach--Leuştean moduli of
uniform convexity (`PaperLib.NormedSpace.IsConvexityModulus`), canonical $p$-uniform convexity
(`PaperLib.NormedSpace.IsPUniformlyConvex`), bridges to `TauCeti.modulusOfConvexity` and
`UniformConvexSpace`, sharp radial rescaling for superlinear and power-type moduli, linear-isometry
transfer laws, and explicit Hanner--Clarkson moduli on $L^p$ and parallelogram spaces
(`PaperLib.NormedSpace.hannerClassicalModulus`, `PaperLib.NormedSpace.hannerConvexityModulus`).

## Main declarations

* `PaperLib.NormedSpace.IsClassicalConvexityModulus`: classical closed-unit-ball modulus of
  convexity, with `isClassicalConvexityModulus_def`, `isClassicalConvexityModulus_iff`,
  `IsClassicalConvexityModulus.norm_midpoint_le`, `IsClassicalConvexityModulus.mono_of_le_two`, and
  `IsClassicalConvexityModulus.mono`.
* `PaperLib.NormedSpace.IsConvexityModulus`: relative-norm modulus of uniform convexity requiring
  `‖x + y‖ / 2 ≤ ‖y‖ - u ε` for `‖x‖ ≤ ‖y‖ ≤ 1` and `ε ≤ ‖x - y‖`, with symmetric `max` forms
  `IsConvexityModulus.norm_add_div_two_le_max`, `IsConvexityModulus.norm_midpoint_le_max`,
  `IsConvexityModulus.mono_of_le_two`, and `IsConvexityModulus.mono`.
* `PaperLib.NormedSpace.IsPUniformlyConvex`: textbook $p$-uniform convexity
  (`∃ K > 0, IsClassicalConvexityModulus E (fun ε ↦ K * ε ^ p)`), with `IsPUniformlyConvex.nonneg`,
  exponent monotonicity `IsPUniformlyConvex.mono` for `p ≤ q`, equivalence with canonical modulus
  bounds `isPUniformlyConvex_iff_exists_le_modulusOfConvexity`, and equivalence with relative-norm
  power-type moduli `isPUniformlyConvex_iff_exists_isConvexityModulus` for `1 ≤ p`.
* `PaperLib.NormedSpace.IsClassicalConvexityModulus.norm_add_div_two_le_sub_mul_div`,
  `PaperLib.NormedSpace.IsClassicalConvexityModulus.isConvexityModulus_of_le_mul_div`,
  `PaperLib.NormedSpace.IsClassicalConvexityModulus.isConvexityModulus_of_monotoneOn_div`,
  `PaperLib.NormedSpace.isConvexityModulus_mul_rpow_iff`,
  `PaperLib.NormedSpace.IsClassicalConvexityModulus.isConvexityModulus_half_mul`,
  `PaperLib.NormedSpace.isClassicalConvexityModulus_modulusOfConvexity`,
  `PaperLib.NormedSpace.isConvexityModulus_canonical`,
  `PaperLib.NormedSpace.uniformConvexSpace_iff_exists_isClassicalConvexityModulus`,
  `PaperLib.NormedSpace.uniformConvexSpace_iff_exists_isConvexityModulus`: rescaling and bridges
  with `TauCeti.modulusOfConvexity` and `UniformConvexSpace`.
* `PaperLib.LinearIsometry.*`, `PaperLib.LinearIsometryEquiv.*`, `PaperLib.Submodule.*`: linear
  isometry and submodule transfer laws.
* `PaperLib.NormedSpace.hannerClassicalModulus`, `PaperLib.NormedSpace.hannerConvexityModulus`,
  `PaperLib.NormedSpace.hannerClassicalModulus_le_mul_div`,
  `PaperLib.NormedSpace.isConvexityModulus_hannerClassicalModulus_lp`,
  `PaperLib.NormedSpace.isClassicalConvexityModulus_hannerClassicalModulus_lp`,
  `PaperLib.NormedSpace.isConvexityModulus_hannerConvexityModulus_lp`,
  `PaperLib.NormedSpace.isPUniformlyConvex_lp`, `PaperLib.NormedSpace.exists_isConvexityModulus_lp`,
  `PaperLib.InnerProductSpaceable.isConvexityModulus_hannerClassicalModulus`,
  `PaperLib.InnerProductSpaceable.isPUniformlyConvex_two`: Hanner--Clarkson moduli for $L^p$ and
  parallelogram spaces.
* `PaperLib.NormedSpace.isConvexityModulus_real_half`,
  `PaperLib.NormedSpace.isClassicalConvexityModulus_real_half`,
  `PaperLib.NormedSpace.isPUniformlyConvex_real`,
  `PaperLib.NormedSpace.not_isPUniformlyConvex_real_of_lt_one`,
  `PaperLib.NormedSpace.isPUniformlyConvex_real_iff`,
  `PaperLib.NormedSpace.not_exists_isConvexityModulus_pi_fin_two`,
  `PaperLib.NormedSpace.not_isClassicalConvexityModulus_real_min_one`,
  `PaperLib.NormedSpace.isConvexityModulus_real_half_mul_min_one`: nontrivial positive, negative,
  sharpness, and separation witnesses.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace PaperLib

namespace NormedSpace

/-! ### Classical and relative-norm moduli of convexity -/

section ClassicalModulus

variable (E : Type*) [SeminormedAddCommGroup E]

/-- Predicate asserting that `δ : ℝ → ℝ` is a classical closed-unit-ball modulus of convexity on
the seminormed space `E`: `δ` is monotone and strictly positive on `(0, ∞)` and satisfies
`‖x + y‖ / 2 ≤ 1 - δ ε` whenever `‖x‖ ≤ 1`, `‖y‖ ≤ 1`, and `ε ≤ ‖x - y‖` (`ε > 0`). -/
def IsClassicalConvexityModulus (δ : ℝ → ℝ) : Prop :=
  MonotoneOn δ (Set.Ioi 0) ∧ (∀ ⦃ε : ℝ⦄, 0 < ε → 0 < δ ε) ∧
    ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x y : E⦄, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖x + y‖ / 2 ≤ 1 - δ ε

/-- Defining characterization of `PaperLib.NormedSpace.IsClassicalConvexityModulus`. -/
theorem isClassicalConvexityModulus_def (δ : ℝ → ℝ) :
    IsClassicalConvexityModulus E δ =
      (MonotoneOn δ (Set.Ioi 0) ∧ (∀ ⦃ε : ℝ⦄, 0 < ε → 0 < δ ε) ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x y : E⦄, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖x + y‖ / 2 ≤ 1 - δ ε) :=
  by rfl

variable {E}

/-- Unfolding characterization of `PaperLib.NormedSpace.IsClassicalConvexityModulus`. -/
theorem isClassicalConvexityModulus_iff {δ : ℝ → ℝ} :
    IsClassicalConvexityModulus E δ ↔
      MonotoneOn δ (Set.Ioi 0) ∧ (∀ ⦃ε : ℝ⦄, 0 < ε → 0 < δ ε) ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x y : E⦄,
          ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖x + y‖ / 2 ≤ 1 - δ ε := by rfl

variable {δ : ℝ → ℝ}

/-- Monotonicity on `(0, ∞)` of a classical convexity modulus. -/
theorem IsClassicalConvexityModulus.monotoneOn (hδ : IsClassicalConvexityModulus E δ) :
    MonotoneOn δ (Set.Ioi 0) :=
  hδ.1

/-- Strict positivity on `(0, ∞)` of a classical convexity modulus. -/
theorem IsClassicalConvexityModulus.pos (hδ : IsClassicalConvexityModulus E δ) {ε : ℝ}
    (hε : 0 < ε) : 0 < δ ε :=
  hδ.2.1 hε

/-- Classical unit-ball midpoint deficit bound `‖x + y‖ / 2 ≤ 1 - δ ε`. -/
theorem IsClassicalConvexityModulus.norm_add_div_two_le (hδ : IsClassicalConvexityModulus E δ)
    {ε : ℝ} (hε : 0 < ε) {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : ε ≤ ‖x - y‖) :
    ‖x + y‖ / 2 ≤ 1 - δ ε :=
  hδ.2.2 hε hx hy hxy

/-- Real midpoint bound `‖(2 : ℝ)⁻¹ • (x + y)‖ ≤ 1 - δ ε` for a classical convexity modulus. -/
theorem IsClassicalConvexityModulus.norm_midpoint_le [_root_.NormedSpace ℝ E]
    (hδ : IsClassicalConvexityModulus E δ) {ε : ℝ} (hε : 0 < ε) {x y : E}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : ε ≤ ‖x - y‖) :
    ‖(2 : ℝ)⁻¹ • (x + y)‖ ≤ 1 - δ ε := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  exact hδ.norm_add_div_two_le hε hx hy hxy

/-- Any positive monotone function bounded above by a classical convexity modulus on `(0, 2]` is
again a classical convexity modulus. -/
theorem IsClassicalConvexityModulus.mono_of_le_two (hδ : IsClassicalConvexityModulus E δ)
    {δ' : ℝ → ℝ} (hmono : MonotoneOn δ' (Set.Ioi 0)) (hpos : ∀ ⦃ε : ℝ⦄, 0 < ε → 0 < δ' ε)
    (hle : ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ 2 → δ' ε ≤ δ ε) : IsClassicalConvexityModulus E δ' := by
  refine ⟨hmono, hpos, fun ε hε x y hx hy hxy ↦ ?_⟩
  have hε2 : ε ≤ 2 := by
    calc ε ≤ ‖x - y‖ := hxy
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 := by linarith
  exact (hδ.norm_add_div_two_le hε hx hy hxy).trans (sub_le_sub_left (hle hε hε2) 1)

/-- Any positive monotone lower bound on `(0, ∞)` of a classical convexity modulus is again a
classical convexity modulus. -/
theorem IsClassicalConvexityModulus.mono (hδ : IsClassicalConvexityModulus E δ) {δ' : ℝ → ℝ}
    (hmono : MonotoneOn δ' (Set.Ioi 0)) (hpos : ∀ ⦃ε : ℝ⦄, 0 < ε → 0 < δ' ε)
    (hle : ∀ ⦃ε : ℝ⦄, 0 < ε → δ' ε ≤ δ ε) : IsClassicalConvexityModulus E δ' :=
  hδ.mono_of_le_two hmono hpos fun _ hε _ ↦ hle hε

end ClassicalModulus

section ConvexityModulus

variable (E : Type*) [SeminormedAddCommGroup E]

/-- Predicate asserting that `u : ℝ → ℝ` is a relative-norm (Kohlenbach--Leuştean) modulus of
uniform convexity on the seminormed space `E`: `u` is monotone and strictly positive on `(0, ∞)`
and satisfies `‖x + y‖ / 2 ≤ ‖y‖ - u ε` whenever `‖x‖ ≤ ‖y‖ ≤ 1` and `ε ≤ ‖x - y‖` (`ε > 0`). -/
def IsConvexityModulus (u : ℝ → ℝ) : Prop :=
  MonotoneOn u (Set.Ioi 0) ∧ (∀ ⦃ε : ℝ⦄, 0 < ε → 0 < u ε) ∧
    ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖x + y‖ / 2 ≤ ‖y‖ - u ε

/-- Defining characterization of `PaperLib.NormedSpace.IsConvexityModulus`. -/
theorem isConvexityModulus_def (u : ℝ → ℝ) :
    IsConvexityModulus E u =
      (MonotoneOn u (Set.Ioi 0) ∧ (∀ ⦃ε : ℝ⦄, 0 < ε → 0 < u ε) ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x y : E⦄,
          ‖x‖ ≤ ‖y‖ → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖x + y‖ / 2 ≤ ‖y‖ - u ε) := by rfl

variable {E}

/-- Unfolding characterization of `PaperLib.NormedSpace.IsConvexityModulus`. -/
theorem isConvexityModulus_iff {u : ℝ → ℝ} :
    IsConvexityModulus E u ↔
      MonotoneOn u (Set.Ioi 0) ∧ (∀ ⦃ε : ℝ⦄, 0 < ε → 0 < u ε) ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x y : E⦄,
          ‖x‖ ≤ ‖y‖ → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖x + y‖ / 2 ≤ ‖y‖ - u ε := by rfl

variable {u : ℝ → ℝ}

/-- Monotonicity on `(0, ∞)` of a relative-norm convexity modulus. -/
theorem IsConvexityModulus.monotoneOn (hu : IsConvexityModulus E u) : MonotoneOn u (Set.Ioi 0) :=
  hu.1

/-- Strict positivity on `(0, ∞)` of a relative-norm convexity modulus. -/
theorem IsConvexityModulus.pos (hu : IsConvexityModulus E u) {ε : ℝ} (hε : 0 < ε) : 0 < u ε :=
  hu.2.1 hε

/-- Asymmetric relative-norm midpoint bound `‖x + y‖ / 2 ≤ ‖y‖ - u ε` for `‖x‖ ≤ ‖y‖ ≤ 1`. -/
theorem IsConvexityModulus.norm_add_div_two_le (hu : IsConvexityModulus E u) {ε : ℝ}
    (hε : 0 < ε) {x y : E} (hxy : ‖x‖ ≤ ‖y‖) (hy : ‖y‖ ≤ 1) (hdist : ε ≤ ‖x - y‖) :
    ‖x + y‖ / 2 ≤ ‖y‖ - u ε :=
  hu.2.2 hε hxy hy hdist

/-- Real asymmetric midpoint bound `‖(2 : ℝ)⁻¹ • (x + y)‖ ≤ ‖y‖ - u ε`. -/
theorem IsConvexityModulus.norm_midpoint_le [_root_.NormedSpace ℝ E] (hu : IsConvexityModulus E u)
    {ε : ℝ} (hε : 0 < ε) {x y : E} (hxy : ‖x‖ ≤ ‖y‖) (hy : ‖y‖ ≤ 1) (hdist : ε ≤ ‖x - y‖) :
    ‖(2 : ℝ)⁻¹ • (x + y)‖ ≤ ‖y‖ - u ε := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  exact hu.norm_add_div_two_le hε hxy hy hdist

/-- Symmetric relative-norm bound `‖x + y‖ / 2 ≤ max ‖x‖ ‖y‖ - u ε` for all `x, y` in the
closed unit ball with `ε ≤ ‖x - y‖`. -/
theorem IsConvexityModulus.norm_add_div_two_le_max (hu : IsConvexityModulus E u) {ε : ℝ}
    (hε : 0 < ε) {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hdist : ε ≤ ‖x - y‖) :
    ‖x + y‖ / 2 ≤ max ‖x‖ ‖y‖ - u ε := by
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · rw [max_eq_right hxy]
    exact hu.norm_add_div_two_le hε hxy hy hdist
  · rw [max_eq_left hyx, add_comm]
    exact hu.norm_add_div_two_le hε hyx hx (by rwa [norm_sub_rev])

/-- Real symmetric midpoint bound `‖(2 : ℝ)⁻¹ • (x + y)‖ ≤ max ‖x‖ ‖y‖ - u ε`. -/
theorem IsConvexityModulus.norm_midpoint_le_max [_root_.NormedSpace ℝ E]
    (hu : IsConvexityModulus E u) {ε : ℝ} (hε : 0 < ε) {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hdist : ε ≤ ‖x - y‖) : ‖(2 : ℝ)⁻¹ • (x + y)‖ ≤ max ‖x‖ ‖y‖ - u ε := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  exact hu.norm_add_div_two_le_max hε hx hy hdist

/-- Any positive monotone function bounded above by a relative-norm convexity modulus on `(0, 2]`
is again a relative-norm convexity modulus. -/
theorem IsConvexityModulus.mono_of_le_two (hu : IsConvexityModulus E u) {v : ℝ → ℝ}
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_pos : ∀ ⦃ε : ℝ⦄, 0 < ε → 0 < v ε)
    (hvu : ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ 2 → v ε ≤ u ε) : IsConvexityModulus E v := by
  refine ⟨hv_mono, hv_pos, fun ε hε x y hxy hy hdist ↦ ?_⟩
  have hε2 : ε ≤ 2 := by
    calc ε ≤ ‖x - y‖ := hdist
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 := by linarith
  exact (hu.norm_add_div_two_le hε hxy hy hdist).trans (sub_le_sub_left (hvu hε hε2) ‖y‖)

/-- Any positive monotone lower bound `v ≤ u` on `(0, ∞)` of a relative-norm convexity modulus is
again a relative-norm convexity modulus. -/
theorem IsConvexityModulus.mono (hu : IsConvexityModulus E u) {v : ℝ → ℝ}
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_pos : ∀ ⦃ε : ℝ⦄, 0 < ε → 0 < v ε)
    (hvu : ∀ ⦃ε : ℝ⦄, 0 < ε → v ε ≤ u ε) : IsConvexityModulus E v :=
  hu.mono_of_le_two hv_mono hv_pos fun _ hε _ ↦ hvu hε

end ConvexityModulus

section PUniformlyConvex

variable (E : Type*) [SeminormedAddCommGroup E]

/-- A seminormed space `E` is **$p$-uniformly convex** (in the canonical Banach-space sense
`δ_E(ε) ≥ K * ε ^ p`) if there exists `K > 0` such that `fun ε ↦ K * ε ^ p` is a classical
convexity modulus for `E`. For a real seminormed space and `1 ≤ p`, this is equivalent to
`fun ε ↦ K * ε ^ p` being a relative-norm convexity modulus (`IsConvexityModulus`). -/
def IsPUniformlyConvex (p : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ IsClassicalConvexityModulus E (fun ε ↦ K * ε ^ p)

/-- Defining characterization of `PaperLib.NormedSpace.IsPUniformlyConvex`. -/
theorem isPUniformlyConvex_def (p : ℝ) :
    IsPUniformlyConvex E p =
      (∃ K : ℝ, 0 < K ∧ IsClassicalConvexityModulus E (fun ε ↦ K * ε ^ p)) := by rfl

variable {E}

/-- Unfolding characterization of `PaperLib.NormedSpace.IsPUniformlyConvex`. -/
theorem isPUniformlyConvex_iff {p : ℝ} :
    IsPUniformlyConvex E p ↔
      ∃ K : ℝ, 0 < K ∧
        MonotoneOn (fun ε ↦ K * ε ^ p) (Set.Ioi 0) ∧
          (∀ ⦃ε : ℝ⦄, 0 < ε → 0 < K * ε ^ p) ∧
          ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x y : E⦄,
            ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖x + y‖ / 2 ≤ 1 - K * ε ^ p := by
  rfl

private lemma monotoneOn_mul_rpow {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) :
    MonotoneOn (fun ε : ℝ ↦ K * ε ^ r) (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ h₁₂
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_of_lt hε₁) h₁₂ hr) hK

/-- Any exponent `p` witnessing `IsPUniformlyConvex E p` satisfies `0 ≤ p`. -/
theorem IsPUniformlyConvex.nonneg {p : ℝ} (hE : IsPUniformlyConvex E p) : 0 ≤ p := by
  rcases hE with ⟨K, hK, hδ⟩
  have h12 : K * (1 : ℝ) ^ p ≤ K * (2 : ℝ) ^ p :=
    hδ.monotoneOn (by positivity : (0 : ℝ) < 1) (by positivity : (0 : ℝ) < 2) one_le_two
  rw [Real.one_rpow, mul_one] at h12
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ p := (le_mul_iff_one_le_right hK).1 h12
  by_contra hp
  have hlt : (2 : ℝ) ^ p < (2 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (lt_of_not_ge hp)
  rw [Real.rpow_zero] at hlt
  linarith

/-- Monotonicity of `IsPUniformlyConvex` in the exponent `p ≤ q` (in particular for
`0 < p ≤ q`). -/
theorem IsPUniformlyConvex.mono {p q : ℝ} (hpq : p ≤ q) (hE : IsPUniformlyConvex E p) :
    IsPUniformlyConvex E q := by
  have hp : 0 ≤ p := hE.nonneg
  rcases hE with ⟨K, hK, hmod⟩
  refine ⟨K / 2 ^ (q - p), div_pos hK (Real.rpow_pos_of_pos two_pos _), ?_⟩
  refine hmod.mono_of_le_two (monotoneOn_mul_rpow (by positivity) (by linarith))
    (fun ε hε ↦ mul_pos (by positivity) (Real.rpow_pos_of_pos hε _)) fun ε hε hε2 ↦ ?_
  have h1 : (ε / 2) ^ (q - p) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by linarith) (by linarith)
  have h2 : ε ^ (q - p) ≤ 2 ^ (q - p) := by
    rw [Real.div_rpow hε.le zero_le_two, div_le_one (Real.rpow_pos_of_pos two_pos _)] at h1
    exact h1
  calc
    (K / 2 ^ (q - p)) * ε ^ q
        = (K / 2 ^ (q - p)) * (ε ^ (q - p) * ε ^ p) := by
          rw [← Real.rpow_add hε]
          congr 2
          ring
    _ = K * (ε ^ (q - p) / 2 ^ (q - p)) * ε ^ p := by ring
    _ ≤ K * 1 * ε ^ p := by
          gcongr
          rwa [div_le_one (Real.rpow_pos_of_pos two_pos _)]
    _ = K * ε ^ p := by ring

end PUniformlyConvex

/-! ### Bridges with `TauCeti.modulusOfConvexity`, rescaling, and `UniformConvexSpace` -/

section Bridges

variable {E : Type*} [SeminormedAddCommGroup E] {δ u : ℝ → ℝ}

/-- Unconditional comparison with `TauCeti.modulusOfConvexity`: for every `ε > 0`,
`min (δ ε) 1 ≤ TauCeti.modulusOfConvexity E ε`. -/
theorem IsClassicalConvexityModulus.min_le_modulusOfConvexity
    (hδ : IsClassicalConvexityModulus E δ) {ε : ℝ} (hε : 0 < ε) :
    min (δ ε) 1 ≤ TauCeti.modulusOfConvexity E ε := by
  refine (TauCeti.le_modulusOfConvexity_iff E).2 ⟨min_le_right _ _, fun x y hx hy hxy ↦ ?_⟩
  have h := hδ.norm_add_div_two_le hε hx hy hxy
  exact (min_le_left _ _).trans (by linarith)

/-- When `δ ε ≤ 1`, a classical convexity modulus satisfies
`δ ε ≤ TauCeti.modulusOfConvexity E ε`. -/
theorem IsClassicalConvexityModulus.le_modulusOfConvexity_of_le_one
    (hδ : IsClassicalConvexityModulus E δ) {ε : ℝ} (hε : 0 < ε) (h1 : δ ε ≤ 1) :
    δ ε ≤ TauCeti.modulusOfConvexity E ε :=
  (min_eq_left h1).symm ▸ hδ.min_le_modulusOfConvexity hε

/-- On a nontrivial real seminormed space, any classical convexity modulus satisfies `δ ε ≤ 1`
for `0 < ε ≤ 2`. -/
theorem IsClassicalConvexityModulus.le_one_of_le_two [_root_.NormedSpace ℝ E]
    [NontrivialTopology E] (hδ : IsClassicalConvexityModulus E δ) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 2) : δ ε ≤ 1 := by
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  have hdist : ε ≤ ‖x - -x‖ := by
    simpa only [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_of_nonneg zero_le_two,
      hx, mul_one] using hε2
  have h := hδ.norm_add_div_two_le hε hx.le (by simpa using hx.le) hdist
  rw [add_neg_cancel, norm_zero, zero_div] at h
  linarith

/-- On a nontrivial real seminormed space, any classical convexity modulus lies below
`TauCeti.modulusOfConvexity` on `(0, 2]`. -/
theorem IsClassicalConvexityModulus.le_modulusOfConvexity [_root_.NormedSpace ℝ E]
    [NontrivialTopology E] (hδ : IsClassicalConvexityModulus E δ) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 2) : δ ε ≤ TauCeti.modulusOfConvexity E ε :=
  hδ.le_modulusOfConvexity_of_le_one hε (hδ.le_one_of_le_two hε hε2)

/-- Every space admitting a classical convexity modulus is a `UniformConvexSpace`. -/
theorem IsClassicalConvexityModulus.uniformConvexSpace (hδ : IsClassicalConvexityModulus E δ) :
    UniformConvexSpace E := by
  refine ⟨fun ε hε ↦ ⟨2 * δ ε, mul_pos two_pos (hδ.pos hε), fun x hx y hy hxy ↦ ?_⟩⟩
  have h := hδ.norm_add_div_two_le hε hx.le hy.le hxy
  linarith

/-- Every relative-norm convexity modulus is already a classical convexity modulus. -/
theorem IsConvexityModulus.isClassicalConvexityModulus (hu : IsConvexityModulus E u) :
    IsClassicalConvexityModulus E u := by
  refine ⟨hu.monotoneOn, fun _ hε ↦ hu.pos hε, fun ε hε x y hx hy hxy ↦ ?_⟩
  exact (hu.norm_add_div_two_le_max hε hx hy hxy).trans (sub_le_sub_right (max_le hx hy) (u ε))

/-- Every space admitting a relative-norm convexity modulus is a `UniformConvexSpace`. -/
theorem IsConvexityModulus.uniformConvexSpace (hu : IsConvexityModulus E u) :
    UniformConvexSpace E :=
  hu.isClassicalConvexityModulus.uniformConvexSpace

/-- Every $p$-uniformly convex seminormed space is a `UniformConvexSpace`. -/
theorem IsPUniformlyConvex.uniformConvexSpace {p : ℝ} (hE : IsPUniformlyConvex E p) :
    UniformConvexSpace E := by
  rcases hE with ⟨_, _, hδ⟩
  exact hδ.uniformConvexSpace

/-- A power-type lower bound `K * ε ^ p ≤ TauCeti.modulusOfConvexity E ε` on `(0, 2]` with `0 ≤ p`
and `0 < K` implies `IsPUniformlyConvex E p`. -/
theorem isPUniformlyConvex_of_le_modulusOfConvexity {p K : ℝ} (hp : 0 ≤ p) (hK : 0 < K)
    (h : ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ 2 → K * ε ^ p ≤ TauCeti.modulusOfConvexity E ε) :
    IsPUniformlyConvex E p := by
  refine ⟨K, hK, monotoneOn_mul_rpow hK.le hp,
    fun ε hε ↦ mul_pos hK (Real.rpow_pos_of_pos hε p), fun ε hε x y hx hy hxy ↦ ?_⟩
  have hε2 : ε ≤ 2 := by
    calc ε ≤ ‖x - y‖ := hxy
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 := by linarith
  have h1 := h hε hε2
  have h2 := TauCeti.modulusOfConvexity_le E hx hy hxy
  linarith

/-- On a nontrivial real seminormed space with `0 ≤ p`, `IsPUniformlyConvex E p` is equivalent to
the canonical textbook bound `∃ K > 0, ∀ ε ∈ (0, 2], K * ε ^ p ≤ TauCeti.modulusOfConvexity E ε`. -/
theorem isPUniformlyConvex_iff_exists_le_modulusOfConvexity [_root_.NormedSpace ℝ E]
    [NontrivialTopology E] {p : ℝ} (hp : 0 ≤ p) :
    IsPUniformlyConvex E p ↔
      ∃ K : ℝ, 0 < K ∧ ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ 2 → K * ε ^ p ≤ TauCeti.modulusOfConvexity E ε :=
  ⟨fun ⟨K, hK, hδ⟩ ↦ ⟨K, hK, fun _ hε hε2 ↦ hδ.le_modulusOfConvexity hε hε2⟩,
    fun ⟨_, hK, h⟩ ↦ isPUniformlyConvex_of_le_modulusOfConvexity hp hK h⟩

variable (E) [_root_.NormedSpace ℝ E]

/-- In a uniformly convex real seminormed space, `TauCeti.modulusOfConvexity E` is a classical
convexity modulus. -/
theorem isClassicalConvexityModulus_modulusOfConvexity [UniformConvexSpace E] :
    IsClassicalConvexityModulus E (TauCeti.modulusOfConvexity E) := by
  refine ⟨(TauCeti.monotone_modulusOfConvexity E).monotoneOn _,
    fun _ hε ↦ TauCeti.modulusOfConvexity_pos E hε, fun ε _ x y hx hy hxy ↦ ?_⟩
  linarith [TauCeti.modulusOfConvexity_le E hx hy hxy]

/-- A real seminormed space is uniformly convex if and only if it admits a classical convexity
modulus. -/
theorem uniformConvexSpace_iff_exists_isClassicalConvexityModulus :
    UniformConvexSpace E ↔ ∃ δ : ℝ → ℝ, IsClassicalConvexityModulus E δ :=
  ⟨fun _ ↦ ⟨TauCeti.modulusOfConvexity E, isClassicalConvexityModulus_modulusOfConvexity E⟩,
    fun ⟨_, hδ⟩ ↦ hδ.uniformConvexSpace⟩

variable {E}

/-- Sharp radial rescaling bound for a classical convexity modulus on a real seminormed space:
whenever `‖x‖ ≤ ‖y‖` and `0 < ε ≤ ‖x - y‖`, rescaling by `‖y‖⁻¹` preserves `ε / ‖y‖ ≤ ‖x' - y'‖`
and gives `‖x + y‖ / 2 ≤ ‖y‖ - ‖y‖ * δ (ε / ‖y‖)`. -/
theorem IsClassicalConvexityModulus.norm_add_div_two_le_sub_mul_div
    (hδ : IsClassicalConvexityModulus E δ) {ε : ℝ} (hε : 0 < ε) {x y : E}
    (hxy : ‖x‖ ≤ ‖y‖) (hdist : ε ≤ ‖x - y‖) :
    ‖x + y‖ / 2 ≤ ‖y‖ - ‖y‖ * δ (ε / ‖y‖) := by
  have hεy : ε / 2 ≤ ‖y‖ := by
    have htri := norm_sub_le x y
    linarith
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (half_pos hε) hεy
  have hinv_nn : 0 ≤ ‖y‖⁻¹ := inv_nonneg.2 hy_pos.le
  set x' : E := ‖y‖⁻¹ • x
  set y' : E := ‖y‖⁻¹ • y
  have hx' : ‖x'‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hinv_nn]
    calc ‖y‖⁻¹ * ‖x‖ ≤ ‖y‖⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hxy hinv_nn
      _ = 1 := inv_mul_cancel₀ hy_pos.ne'
  have hy' : ‖y'‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hinv_nn, inv_mul_cancel₀ hy_pos.ne']
  have hdist' : ε / ‖y‖ ≤ ‖x' - y'‖ := by
    rw [show x' - y' = ‖y‖⁻¹ • (x - y) by rw [smul_sub], norm_smul,
      Real.norm_of_nonneg hinv_nn, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hdist hinv_nn
  have hcl := hδ.norm_add_div_two_le (div_pos hε hy_pos) hx' hy' hdist'
  have hsum : ‖x' + y'‖ = ‖y‖⁻¹ * ‖x + y‖ := by
    rw [show x' + y' = ‖y‖⁻¹ • (x + y) by rw [smul_add], norm_smul, Real.norm_of_nonneg hinv_nn]
  rw [hsum, mul_div_assoc, inv_mul_le_iff₀ hy_pos] at hcl
  linarith

/-- If a classical convexity modulus `δ` on a real seminormed space satisfies the superlinear
scaling bound `δ ε ≤ r * δ (ε / r)` for all `0 < r ≤ 1` and `0 < ε ≤ 2 * r`, then `δ` is itself a
relative-norm convexity modulus on `E` without any `ε / 2` loss. -/
theorem IsClassicalConvexityModulus.isConvexityModulus_of_le_mul_div
    (hδ : IsClassicalConvexityModulus E δ)
    (hscale : ∀ ⦃ε r : ℝ⦄, 0 < ε → 0 < r → r ≤ 1 → ε ≤ 2 * r → δ ε ≤ r * δ (ε / r)) :
    IsConvexityModulus E δ := by
  refine ⟨hδ.monotoneOn, fun _ hε ↦ hδ.pos hε, fun ε hε x y hxy hy hdist ↦ ?_⟩
  have hε2y : ε ≤ 2 * ‖y‖ := by
    have htri := norm_sub_le x y
    linarith
  have hy_pos : 0 < ‖y‖ := by linarith
  have h1 := hδ.norm_add_div_two_le_sub_mul_div hε hxy hdist
  have h2 := hscale hε hy_pos hy hε2y
  linarith

/-- If `δ` is a classical convexity modulus on a real seminormed space such that `ε ↦ δ ε / ε` is
monotone nondecreasing on `(0, ∞)`, then `δ` is itself a relative-norm convexity modulus on `E`. -/
theorem IsClassicalConvexityModulus.isConvexityModulus_of_monotoneOn_div
    (hδ : IsClassicalConvexityModulus E δ) (hdiv : MonotoneOn (fun ε ↦ δ ε / ε) (Set.Ioi 0)) :
    IsConvexityModulus E δ := by
  refine hδ.isConvexityModulus_of_le_mul_div fun ε r hε hr0 hr1 _ ↦ ?_
  have h := hdiv hε (div_pos hε hr0) (le_div_self hε.le hr0 hr1)
  dsimp only at h
  have hsimp : δ (ε / r) / (ε / r) = r * δ (ε / r) / ε := by
    field_simp [hε.ne', hr0.ne']
  rw [hsimp, div_le_div_iff_of_pos_right hε] at h
  exact h

/-- For `1 ≤ p` and `K > 0` on a real seminormed space `E`, any power-type classical convexity
modulus `fun ε ↦ K * ε ^ p` is already a relative-norm convexity modulus with the same constant
and exponent. -/
theorem IsClassicalConvexityModulus.isConvexityModulus_mul_rpow {K p : ℝ} (hK : 0 < K)
    (hp : 1 ≤ p) (hδ : IsClassicalConvexityModulus E (fun ε ↦ K * ε ^ p)) :
    IsConvexityModulus E (fun ε ↦ K * ε ^ p) := by
  refine hδ.isConvexityModulus_of_monotoneOn_div fun ε₁ hε₁ ε₂ hε₂ h₁₂ ↦ ?_
  have hε₁' : 0 < ε₁ := hε₁
  have hε₂' : 0 < ε₂ := hε₂
  have h1 : K * ε₁ ^ p / ε₁ = K * ε₁ ^ (p - 1) := by
    rw [mul_div_assoc, Real.rpow_sub hε₁', Real.rpow_one]
  have h2 : K * ε₂ ^ p / ε₂ = K * ε₂ ^ (p - 1) := by
    rw [mul_div_assoc, Real.rpow_sub hε₂', Real.rpow_one]
  dsimp only
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε₁'.le h₁₂ (by linarith)) hK.le

/-- For `1 ≤ p` and `K > 0` on a real seminormed space `E`, `fun ε ↦ K * ε ^ p` is a relative-norm
convexity modulus if and only if it is a classical convexity modulus. -/
theorem isConvexityModulus_mul_rpow_iff {K p : ℝ} (hK : 0 < K) (hp : 1 ≤ p) :
    IsConvexityModulus E (fun ε ↦ K * ε ^ p) ↔
      IsClassicalConvexityModulus E (fun ε ↦ K * ε ^ p) :=
  ⟨fun h ↦ h.isClassicalConvexityModulus, fun h ↦ h.isConvexityModulus_mul_rpow hK hp⟩

/-- For `1 ≤ p` on a real seminormed space `E`, $p$-uniform convexity yields a relative-norm
convexity modulus of the same power `fun ε ↦ K * ε ^ p` (with no `+1` exponent shift). -/
theorem IsPUniformlyConvex.exists_isConvexityModulus {p : ℝ} (hp : 1 ≤ p)
    (hE : IsPUniformlyConvex E p) :
    ∃ K : ℝ, 0 < K ∧ IsConvexityModulus E (fun ε ↦ K * ε ^ p) :=
  let ⟨K, hK, hδ⟩ := hE
  ⟨K, hK, hδ.isConvexityModulus_mul_rpow hK hp⟩

/-- For `1 ≤ p` on a real seminormed space `E`, `IsPUniformlyConvex E p` is equivalent to the
existence of a relative-norm convexity modulus `fun ε ↦ K * ε ^ p` with `K > 0`. -/
theorem isPUniformlyConvex_iff_exists_isConvexityModulus {p : ℝ} (hp : 1 ≤ p) :
    IsPUniformlyConvex E p ↔ ∃ K : ℝ, 0 < K ∧ IsConvexityModulus E (fun ε ↦ K * ε ^ p) :=
  ⟨fun h ↦ h.exists_isConvexityModulus hp,
    fun ⟨K, hK, hu⟩ ↦ ⟨K, hK, hu.isClassicalConvexityModulus⟩⟩

/-- **Kohlenbach--Leuştean lemma**: if `δ` is an arbitrary classical convexity modulus on a real
seminormed space `E`, then `fun ε ↦ (ε / 2) * δ ε` is a relative-norm convexity modulus on `E`. -/
theorem IsClassicalConvexityModulus.isConvexityModulus_half_mul
    (hδ : IsClassicalConvexityModulus E δ) :
    IsConvexityModulus E (fun ε ↦ (ε / 2) * δ ε) := by
  refine ⟨?_, fun _ hε ↦ mul_pos (half_pos hε) (hδ.pos hε), fun ε hε x y hxy hy hdist ↦ ?_⟩
  · intro ε₁ hε₁ ε₂ hε₂ h₁₂
    have h₁ := hδ.pos hε₁
    have h₂ := hδ.monotoneOn hε₁ hε₂ h₁₂
    have hε₂_pos : 0 < ε₂ := hε₂
    exact mul_le_mul (by linarith) h₂ h₁.le (by positivity)
  · have hεy : ε / 2 ≤ ‖y‖ := by
      have htri := norm_sub_le x y
      linarith
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (half_pos hε) hεy
    have h1 := hδ.norm_add_div_two_le_sub_mul_div hε hxy hdist
    have hmono : δ ε ≤ δ (ε / ‖y‖) :=
      hδ.monotoneOn hε (div_pos hε hy_pos) (le_div_self hε.le hy_pos hy)
    have hmul : (ε / 2) * δ ε ≤ ‖y‖ * δ (ε / ‖y‖) :=
      mul_le_mul hεy hmono (hδ.pos hε).le hy_pos.le
    linarith

variable (E)

/-- Canonical relative-norm convexity modulus `fun ε ↦ (ε / 2) * TauCeti.modulusOfConvexity E ε`
on a uniformly convex real seminormed space. -/
theorem isConvexityModulus_canonical [UniformConvexSpace E] :
    IsConvexityModulus E (fun ε ↦ (ε / 2) * TauCeti.modulusOfConvexity E ε) :=
  (isClassicalConvexityModulus_modulusOfConvexity E).isConvexityModulus_half_mul

/-- A real seminormed space is uniformly convex if and only if it admits a relative-norm
convexity modulus. -/
theorem uniformConvexSpace_iff_exists_isConvexityModulus :
    UniformConvexSpace E ↔ ∃ u : ℝ → ℝ, IsConvexityModulus E u :=
  ⟨fun _ ↦ ⟨_, isConvexityModulus_canonical E⟩, fun ⟨_, hu⟩ ↦ hu.uniformConvexSpace⟩

end Bridges

end NormedSpace

/-! ### Linear isometry and submodule transfer -/

section LinearIsometryTransfer

open PaperLib.NormedSpace

namespace LinearIsometry

variable {𝕜 E F : Type*} [Semiring 𝕜]
  [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F]

/-- Any classical convexity modulus of `F` restricts along a linear isometry `E →ₗᵢ[𝕜] F` to a
classical convexity modulus of `E`. -/
theorem isClassicalConvexityModulus (f : E →ₗᵢ[𝕜] F) {δ : ℝ → ℝ}
    (hδ : IsClassicalConvexityModulus F δ) : IsClassicalConvexityModulus E δ := by
  refine ⟨hδ.monotoneOn, fun _ hε ↦ hδ.pos hε, fun ε hε x y hx hy hxy ↦ ?_⟩
  have h := hδ.norm_add_div_two_le hε (x := f x) (y := f y)
    (by simpa [f.norm_map] using hx) (by simpa [f.norm_map] using hy)
    (by simpa only [← map_sub, f.norm_map] using hxy)
  simpa only [← map_add, f.norm_map] using h

/-- Any relative-norm convexity modulus of `F` restricts along a linear isometry `E →ₗᵢ[𝕜] F` to
a relative-norm convexity modulus of `E`. -/
theorem isConvexityModulus (f : E →ₗᵢ[𝕜] F) {u : ℝ → ℝ}
    (hu : IsConvexityModulus F u) : IsConvexityModulus E u := by
  refine ⟨hu.monotoneOn, fun _ hε ↦ hu.pos hε, fun ε hε x y hxy hy hdist ↦ ?_⟩
  have h := hu.norm_add_div_two_le hε (x := f x) (y := f y)
    (by simpa [f.norm_map] using hxy) (by simpa [f.norm_map] using hy)
    (by simpa only [← map_sub, f.norm_map] using hdist)
  simpa only [← map_add, f.norm_map] using h

/-- $p$-uniform convexity transfers backward along a linear isometry `E →ₗᵢ[𝕜] F`. -/
theorem isPUniformlyConvex (f : E →ₗᵢ[𝕜] F) {p : ℝ} (hF : IsPUniformlyConvex F p) :
    IsPUniformlyConvex E p :=
  let ⟨K, hK, hmod⟩ := hF
  ⟨K, hK, isClassicalConvexityModulus f hmod⟩

end LinearIsometry

namespace LinearIsometryEquiv

variable {𝕜 E F : Type*} [Semiring 𝕜]
  [SeminormedAddCommGroup E] [Module 𝕜 E] [SeminormedAddCommGroup F] [Module 𝕜 F]

/-- Linearly isometric spaces share the same classical convexity moduli. -/
theorem isClassicalConvexityModulus_iff (f : E ≃ₗᵢ[𝕜] F) {δ : ℝ → ℝ} :
    IsClassicalConvexityModulus E δ ↔ IsClassicalConvexityModulus F δ :=
  ⟨fun h ↦ PaperLib.LinearIsometry.isClassicalConvexityModulus f.symm.toLinearIsometry h,
    fun h ↦ PaperLib.LinearIsometry.isClassicalConvexityModulus f.toLinearIsometry h⟩

/-- Linearly isometric spaces share the same relative-norm convexity moduli. -/
theorem isConvexityModulus_iff (f : E ≃ₗᵢ[𝕜] F) {u : ℝ → ℝ} :
    IsConvexityModulus E u ↔ IsConvexityModulus F u :=
  ⟨fun h ↦ PaperLib.LinearIsometry.isConvexityModulus f.symm.toLinearIsometry h,
    fun h ↦ PaperLib.LinearIsometry.isConvexityModulus f.toLinearIsometry h⟩

/-- Linearly isometric spaces agree on $p$-uniform convexity. -/
theorem isPUniformlyConvex_iff (f : E ≃ₗᵢ[𝕜] F) {p : ℝ} :
    IsPUniformlyConvex E p ↔ IsPUniformlyConvex F p :=
  ⟨fun h ↦ PaperLib.LinearIsometry.isPUniformlyConvex f.symm.toLinearIsometry h,
    fun h ↦ PaperLib.LinearIsometry.isPUniformlyConvex f.toLinearIsometry h⟩

end LinearIsometryEquiv

namespace Submodule

variable {R E : Type*} [Ring R] [SeminormedAddCommGroup E] [Module R E]

/-- A submodule inherits any classical convexity modulus from the ambient space. -/
theorem isClassicalConvexityModulus (s : _root_.Submodule R E) {δ : ℝ → ℝ}
    (hδ : IsClassicalConvexityModulus E δ) : IsClassicalConvexityModulus s δ :=
  PaperLib.LinearIsometry.isClassicalConvexityModulus s.subtypeₗᵢ hδ

/-- A submodule inherits any relative-norm convexity modulus from the ambient space. -/
theorem isConvexityModulus (s : _root_.Submodule R E) {u : ℝ → ℝ}
    (hu : IsConvexityModulus E u) : IsConvexityModulus s u :=
  PaperLib.LinearIsometry.isConvexityModulus s.subtypeₗᵢ hu

/-- A submodule of a $p$-uniformly convex space is $p$-uniformly convex. -/
theorem isPUniformlyConvex (s : _root_.Submodule R E) {p : ℝ} (hE : IsPUniformlyConvex E p) :
    IsPUniformlyConvex s p :=
  PaperLib.LinearIsometry.isPUniformlyConvex s.subtypeₗᵢ hE

end Submodule

end LinearIsometryTransfer

namespace NormedSpace

/-! ### Hanner--Clarkson explicit moduli for `Lp E p μ` and parallelogram spaces -/

section HannerDef

/-- Hanner--Clarkson classical modulus function `1 - (1 - (ε / 2) ^ p) ^ p⁻¹` for `ε ≤ 2`
(capped at `1` for `2 < ε`). For `p ≥ 1`, this function also satisfies the superlinear scaling
property `hannerClassicalModulus_le_mul_div`, making it a relative-norm convexity modulus directly
on `Lp E p μ` (`2 ≤ p < ∞`) and parallelogram spaces (`p = 2`). -/
noncomputable def hannerClassicalModulus (p ε : ℝ) : ℝ :=
  if ε ≤ 2 then 1 - (1 - (ε / 2) ^ p) ^ p⁻¹ else 1

/-- Defining piecewise formula for `PaperLib.NormedSpace.hannerClassicalModulus`. -/
theorem hannerClassicalModulus_def (p ε : ℝ) :
    hannerClassicalModulus p ε = if ε ≤ 2 then 1 - (1 - (ε / 2) ^ p) ^ p⁻¹ else 1 := by rfl

/-- Evaluation of `PaperLib.NormedSpace.hannerClassicalModulus` for `ε ≤ 2`. -/
@[simp, grind =]
theorem hannerClassicalModulus_eq_of_le_two {p ε : ℝ} (hε : ε ≤ 2) :
    hannerClassicalModulus p ε = 1 - (1 - (ε / 2) ^ p) ^ p⁻¹ := by
  simp [hannerClassicalModulus_def, hε]

/-- Evaluation of `PaperLib.NormedSpace.hannerClassicalModulus` for `2 < ε`. -/
@[simp, grind =]
theorem hannerClassicalModulus_eq_one_of_two_lt {p ε : ℝ} (hε : 2 < ε) :
    hannerClassicalModulus p ε = 1 := by simp [hannerClassicalModulus_def, hε.not_ge]

/-- Kohlenbach--Leuştean `(ε / 2)`-scaled Hanner--Clarkson modulus
`(ε / 2) * hannerClassicalModulus p ε`. Note that for `2 ≤ p < ∞` on `Lp` and `p = 2` on
parallelogram spaces, `hannerClassicalModulus p` itself is already a sharper relative-norm
convexity modulus. -/
noncomputable def hannerConvexityModulus (p ε : ℝ) : ℝ :=
  (ε / 2) * hannerClassicalModulus p ε

/-- Defining formula for `PaperLib.NormedSpace.hannerConvexityModulus`. -/
theorem hannerConvexityModulus_def (p ε : ℝ) :
    hannerConvexityModulus p ε = (ε / 2) * hannerClassicalModulus p ε := by rfl

/-- Expanded evaluation of `PaperLib.NormedSpace.hannerConvexityModulus` for `ε ≤ 2`. -/
@[simp, grind =]
theorem hannerConvexityModulus_eq_of_le_two {p ε : ℝ} (hε : ε ≤ 2) :
    hannerConvexityModulus p ε = ε / 2 - (ε / 2) * (1 - (ε / 2) ^ p) ^ p⁻¹ := by
  rw [hannerConvexityModulus_def, hannerClassicalModulus_eq_of_le_two hε]
  ring

/-- Evaluation of `PaperLib.NormedSpace.hannerConvexityModulus` for `2 < ε`. -/
@[simp, grind =]
theorem hannerConvexityModulus_eq_of_two_lt {p ε : ℝ} (hε : 2 < ε) :
    hannerConvexityModulus p ε = ε / 2 := by
  rw [hannerConvexityModulus_def, hannerClassicalModulus_eq_one_of_two_lt hε, mul_one]

/-- Nonnegativity of `PaperLib.NormedSpace.hannerClassicalModulus p ε` for `0 < p` and `0 ≤ ε`. -/
theorem hannerClassicalModulus_nonneg {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) :
    0 ≤ hannerClassicalModulus p ε := by
  by_cases hε2 : ε ≤ 2
  · rw [hannerClassicalModulus_eq_of_le_two hε2]
    have hpow : (ε / 2) ^ p ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) hp.le
    have hsub : 1 - (ε / 2) ^ p ≤ 1 := sub_le_self _ (Real.rpow_nonneg (by positivity) p)
    have hroot : (1 - (ε / 2) ^ p) ^ p⁻¹ ≤ 1 :=
      Real.rpow_le_one (sub_nonneg.2 hpow) hsub (inv_nonneg.2 hp.le)
    linarith
  · rw [hannerClassicalModulus_eq_one_of_two_lt (lt_of_not_ge hε2)]
    exact zero_le_one

/-- Strict positivity of `PaperLib.NormedSpace.hannerClassicalModulus p ε` for `0 < p` and
`0 < ε`. -/
theorem hannerClassicalModulus_pos {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    0 < hannerClassicalModulus p ε := by
  by_cases hε2 : ε ≤ 2
  · rw [hannerClassicalModulus_eq_of_le_two hε2]
    have hpow_pos : 0 < (ε / 2) ^ p := Real.rpow_pos_of_pos (half_pos hε) p
    have hpow_le : (ε / 2) ^ p ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) hp.le
    have hroot : (1 - (ε / 2) ^ p) ^ p⁻¹ < 1 :=
      Real.rpow_lt_one (sub_nonneg.2 hpow_le) (by linarith) (inv_pos.2 hp)
    linarith
  · rw [hannerClassicalModulus_eq_one_of_two_lt (lt_of_not_ge hε2)]
    exact zero_lt_one

/-- Upper bound `PaperLib.NormedSpace.hannerClassicalModulus p ε ≤ 1` for `0 < p` and `0 ≤ ε`. -/
theorem hannerClassicalModulus_le_one {p ε : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) :
    hannerClassicalModulus p ε ≤ 1 := by
  by_cases hε2 : ε ≤ 2
  · rw [hannerClassicalModulus_eq_of_le_two hε2]
    have hpow : (ε / 2) ^ p ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) hp.le
    exact sub_le_self _ (Real.rpow_nonneg (sub_nonneg.2 hpow) _)
  · rw [hannerClassicalModulus_eq_one_of_two_lt (lt_of_not_ge hε2)]

/-- Monotonicity of `PaperLib.NormedSpace.hannerClassicalModulus p` on `(0, ∞)` for `0 < p`. -/
theorem monotoneOn_hannerClassicalModulus {p : ℝ} (hp : 0 < p) :
    MonotoneOn (hannerClassicalModulus p) (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ h₁₂
  have hε₁' : 0 < ε₁ := hε₁
  have hε₂' : 0 < ε₂ := hε₂
  by_cases h₂ : ε₂ ≤ 2
  · have h₁ : ε₁ ≤ 2 := h₁₂.trans h₂
    rw [hannerClassicalModulus_eq_of_le_two h₁, hannerClassicalModulus_eq_of_le_two h₂]
    have hpow : (ε₁ / 2) ^ p ≤ (ε₂ / 2) ^ p :=
      Real.rpow_le_rpow (by positivity) (by linarith) hp.le
    have hpow₂ : (ε₂ / 2) ^ p ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) hp.le
    have hroot : (1 - (ε₂ / 2) ^ p) ^ p⁻¹ ≤ (1 - (ε₁ / 2) ^ p) ^ p⁻¹ :=
      Real.rpow_le_rpow (sub_nonneg.2 hpow₂) (sub_le_sub_left hpow 1) (inv_nonneg.2 hp.le)
    linarith
  · rw [hannerClassicalModulus_eq_one_of_two_lt (lt_of_not_ge h₂)]
    exact hannerClassicalModulus_le_one hp hε₁'.le

/-- Superlinear radial-scaling inequality for `hannerClassicalModulus p` when `1 ≤ p`: for
`0 < r ≤ 1` and `0 < ε` with `ε / r ≤ 2`,
`hannerClassicalModulus p ε ≤ r * hannerClassicalModulus p (ε / r)`. -/
theorem hannerClassicalModulus_le_mul_div {p ε r : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hεr : ε / r ≤ 2) :
    hannerClassicalModulus p ε ≤ r * hannerClassicalModulus p (ε / r) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hε2 : ε ≤ 2 := by
    have : ε ≤ 2 * r := (div_le_iff₀ hr0).1 hεr
    linarith
  rw [hannerClassicalModulus_eq_of_le_two hε2, hannerClassicalModulus_eq_of_le_two hεr]
  set s : ℝ := ε / r / 2
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hrs : r * s = ε / 2 := by dsimp [s]; field_simp [hr0.ne']
  have hs_pow : s ^ p ≤ 1 := Real.rpow_le_one hs0.le hs1 hp0.le
  set b : ℝ := (1 - s ^ p) ^ p⁻¹
  have hb0 : 0 ≤ b := Real.rpow_nonneg (sub_nonneg.2 hs_pow) _
  have hconv := (convexOn_rpow hp).2 (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) from zero_le_one)
    (show b ∈ Set.Ici (0 : ℝ) from hb0) (sub_nonneg.2 hr1) hr0.le (sub_add_cancel 1 r)
  simp only [smul_eq_mul, mul_one, Real.one_rpow] at hconv
  have hbp : b ^ p = 1 - s ^ p := Real.rpow_inv_rpow (sub_nonneg.2 hs_pow) hp0.ne'
  rw [hbp] at hconv
  have hrp : r ^ p ≤ r := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hp
  have hrsp : (r * s) ^ p ≤ r * s ^ p := by
    rw [Real.mul_rpow hr0.le hs0.le]
    exact mul_le_mul_of_nonneg_right hrp (Real.rpow_nonneg hs0.le p)
  have hcomb : ((1 - r) + r * b) ^ p ≤ 1 - (r * s) ^ p := by linarith
  have hcomb_nn : 0 ≤ (1 - r) + r * b := by nlinarith
  have hroot : (1 - r) + r * b ≤ (1 - (r * s) ^ p) ^ p⁻¹ := by
    calc (1 - r) + r * b = (((1 - r) + r * b) ^ p) ^ p⁻¹ :=
          (Real.rpow_rpow_inv hcomb_nn hp0.ne').symm
      _ ≤ (1 - (r * s) ^ p) ^ p⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg hcomb_nn p) hcomb (inv_nonneg.2 hp0.le)
  rw [hrs] at hroot
  linarith

/-- Strict positivity of `PaperLib.NormedSpace.hannerConvexityModulus p ε` for `0 < p` and
`0 < ε`. -/
theorem hannerConvexityModulus_pos {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    0 < hannerConvexityModulus p ε :=
  mul_pos (half_pos hε) (hannerClassicalModulus_pos hp hε)

/-- Monotonicity of `PaperLib.NormedSpace.hannerConvexityModulus p` on `(0, ∞)` for `0 < p`. -/
theorem monotoneOn_hannerConvexityModulus {p : ℝ} (hp : 0 < p) :
    MonotoneOn (hannerConvexityModulus p) (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ h₁₂
  have hε₁' : 0 < ε₁ := hε₁
  have hε₂' : 0 < ε₂ := hε₂
  exact mul_le_mul (by linarith) (monotoneOn_hannerClassicalModulus hp hε₁ hε₂ h₁₂)
    (hannerClassicalModulus_nonneg hp hε₁'.le) (by positivity)

private lemma one_sub_div_le_rpow_one_sub {q t : ℝ} (hq : 1 ≤ q) (ht1 : t ≤ 1) :
    t / q ≤ 1 - (1 - t) ^ q⁻¹ := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have h1tq : 0 ≤ 1 - t / q := by
    have : t / q ≤ 1 := (div_le_one hq0).2 (ht1.trans hq)
    linarith
  have hbern : 1 - t ≤ (1 - t / q) ^ q := by
    have hs : -1 ≤ -(t / q) := by
      have : t / q ≤ 1 := (div_le_one hq0).2 (ht1.trans hq)
      linarith
    have h := one_add_mul_self_le_rpow_one_add hs hq
    have hmul : q * -(t / q) = -t := by field_simp [hq0.ne']
    rwa [hmul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  have hpow : (1 - t) ^ q⁻¹ ≤ ((1 - t / q) ^ q) ^ q⁻¹ :=
    Real.rpow_le_rpow (sub_nonneg.2 ht1) hbern (inv_nonneg.2 hq0.le)
  rw [Real.rpow_rpow_inv h1tq hq0.ne'] at hpow
  linarith

end HannerDef

section HannerLp

private lemma two_rpow_sub_rpow_div_two {q ε : ℝ} (hq : 0 < q) (hε : 0 ≤ ε) (hε2 : ε ≤ 2) :
    (2 ^ q - ε ^ q) ^ q⁻¹ / 2 = (1 - (ε / 2) ^ q) ^ q⁻¹ := by
  have h2q : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos two_pos q).ne'
  have hpow : (ε / 2) ^ q ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) hq.le
  have hsplit : 2 ^ q - ε ^ q = 2 ^ q * (1 - (ε / 2) ^ q) := by
    rw [mul_sub, mul_one, Real.div_rpow hε zero_le_two, mul_div_cancel₀ _ h2q]
  rw [hsplit, Real.mul_rpow (Real.rpow_nonneg zero_le_two q) (sub_nonneg.2 hpow),
    Real.rpow_rpow_inv zero_le_two hq.ne']
  ring

/-- Clarkson--Hanner lower bound on `TauCeti.modulusOfConvexity (Lp E p μ)` for `2 ≤ p < ∞` and
any normed group `E` satisfying the parallelogram identity. -/
theorem hannerClassicalModulus_le_modulusOfConvexity_lp {α E : Type*} {m : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E] [_root_.InnerProductSpaceable E] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞) {ε : ℝ} (hε : 0 ≤ ε) :
    hannerClassicalModulus p.toReal ε ≤ TauCeti.modulusOfConvexity (Lp E p μ) ε := by
  have hq : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < p.toReal := by linarith
  by_cases hε2 : ε ≤ 2
  · rw [hannerClassicalModulus_eq_of_le_two hε2, ← two_rpow_sub_rpow_div_two hq0 hε hε2]
    exact MeasureTheory.Lp.le_modulusOfConvexity hp hp_top hε hε2
  · have hlt : 2 < ε := lt_of_not_ge hε2
    rw [hannerClassicalModulus_eq_one_of_two_lt hlt,
      TauCeti.modulusOfConvexity_eq_one_of_two_lt _ hlt]

/-- For `2 ≤ p < ∞` and any normed group `E` satisfying the parallelogram identity,
`hannerClassicalModulus p.toReal` is itself a relative-norm convexity modulus on `Lp E p μ`
(without any `ε / 2` loss and without requiring `[NormedSpace ℝ E]`). -/
theorem isConvexityModulus_hannerClassicalModulus_lp {α E : Type*} {m : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E] [_root_.InnerProductSpaceable E] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞) :
    IsConvexityModulus (Lp E p μ) (hannerClassicalModulus p.toReal) := by
  have hq : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq1 : 1 ≤ p.toReal := by linarith
  have hq0 : 0 < p.toReal := by linarith
  refine ⟨monotoneOn_hannerClassicalModulus hq0, fun _ hε ↦ hannerClassicalModulus_pos hq0 hε,
    fun ε hε f g hfg hg hdist ↦ ?_⟩
  set q := p.toReal
  have hr : ε / 2 ≤ ‖g‖ := by
    have htri := norm_sub_le f g
    linarith
  have hg_pos : 0 < ‖g‖ := lt_of_lt_of_le (half_pos hε) hr
  have h2g_pos : 0 < 2 * ‖g‖ := mul_pos two_pos hg_pos
  have hε2g : ε / (2 * ‖g‖) ≤ 1 := (div_le_one h2g_pos).2 (by linarith)
  have hεg2 : ε / ‖g‖ ≤ 2 := (div_le_iff₀ hg_pos).2 (by linarith)
  have hclarkson : ‖f + g‖ ^ q + ‖f - g‖ ^ q ≤ 2 ^ (q - 1) * (‖f‖ ^ q + ‖g‖ ^ q) :=
    MeasureTheory.Lp.norm_add_rpow_add_norm_sub_rpow_le hp hp_top f g
  have hf_pow : ‖f‖ ^ q ≤ ‖g‖ ^ q := Real.rpow_le_rpow (norm_nonneg _) hfg hq0.le
  have hsub_pow : ε ^ q ≤ ‖f - g‖ ^ q := Real.rpow_le_rpow hε.le hdist hq0.le
  have htwo_pow : (2 : ℝ) ^ (q - 1) * (2 * ‖g‖ ^ q) = (2 * ‖g‖) ^ q := by
    rw [Real.mul_rpow zero_le_two hg_pos.le, Real.rpow_sub_one two_ne_zero]
    ring
  have hfg_sum : ‖f‖ ^ q + ‖g‖ ^ q ≤ 2 * ‖g‖ ^ q := by linarith
  have hmul_pow : 2 ^ (q - 1) * (‖f‖ ^ q + ‖g‖ ^ q) ≤ (2 * ‖g‖) ^ q :=
    (mul_le_mul_of_nonneg_left hfg_sum (Real.rpow_nonneg zero_le_two _)).trans_eq htwo_pow
  have hpow_le : ‖f + g‖ ^ q ≤ (2 * ‖g‖) ^ q * (1 - (ε / (2 * ‖g‖)) ^ q) := by
    have hsplit : (2 * ‖g‖) ^ q * (1 - (ε / (2 * ‖g‖)) ^ q) = (2 * ‖g‖) ^ q - ε ^ q := by
      rw [mul_sub, mul_one, Real.div_rpow hε.le h2g_pos.le,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos h2g_pos q).ne']
    rw [hsplit]
    linarith
  have hpow_sub : (ε / (2 * ‖g‖)) ^ q ≤ 1 :=
    Real.rpow_le_one (by positivity) hε2g hq0.le
  have hroot : ‖f + g‖ ≤ (2 * ‖g‖) * (1 - (ε / (2 * ‖g‖)) ^ q) ^ q⁻¹ := by
    calc
      ‖f + g‖ = (‖f + g‖ ^ q) ^ q⁻¹ := (Real.rpow_rpow_inv (norm_nonneg _) hq0.ne').symm
      _ ≤ ((2 * ‖g‖) ^ q * (1 - (ε / (2 * ‖g‖)) ^ q)) ^ q⁻¹ :=
          Real.rpow_le_rpow (by positivity) hpow_le (inv_nonneg.2 hq0.le)
      _ = (2 * ‖g‖) * (1 - (ε / (2 * ‖g‖)) ^ q) ^ q⁻¹ := by
          rw [Real.mul_rpow (Real.rpow_nonneg h2g_pos.le q) (sub_nonneg.2 hpow_sub),
            Real.rpow_rpow_inv h2g_pos.le hq0.ne']
  have hdiv2 : ‖f + g‖ / 2 ≤ ‖g‖ - ‖g‖ * hannerClassicalModulus q (ε / ‖g‖) := by
    have heq : (ε / ‖g‖) / 2 = ε / (2 * ‖g‖) := by ring
    rw [hannerClassicalModulus_eq_of_le_two hεg2, heq]
    linarith
  have hscale : hannerClassicalModulus q ε ≤ ‖g‖ * hannerClassicalModulus q (ε / ‖g‖) :=
    hannerClassicalModulus_le_mul_div hq1 hε hg_pos hg hεg2
  linarith

/-- For `2 ≤ p < ∞` and any normed group `E` satisfying the parallelogram identity,
`hannerClassicalModulus p.toReal` is a classical convexity modulus on `Lp E p μ`. -/
theorem isClassicalConvexityModulus_hannerClassicalModulus_lp {α E : Type*}
    {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E] [_root_.InnerProductSpaceable E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞) :
    IsClassicalConvexityModulus (Lp E p μ) (hannerClassicalModulus p.toReal) :=
  (isConvexityModulus_hannerClassicalModulus_lp hp hp_top).isClassicalConvexityModulus

/-- For `2 ≤ p < ∞` and any normed group `E` satisfying the parallelogram identity, the
`(ε / 2)`-scaled `hannerConvexityModulus p.toReal` is a relative-norm convexity modulus on
`Lp E p μ` (corollary of the sharper `isConvexityModulus_hannerClassicalModulus_lp`). -/
theorem isConvexityModulus_hannerConvexityModulus_lp {α E : Type*}
    {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E] [_root_.InnerProductSpaceable E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞) :
    IsConvexityModulus (Lp E p μ) (hannerConvexityModulus p.toReal) := by
  have hq : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < p.toReal := by linarith
  refine (isConvexityModulus_hannerClassicalModulus_lp hp hp_top).mono_of_le_two
    (monotoneOn_hannerConvexityModulus hq0) (fun _ hε ↦ hannerConvexityModulus_pos hq0 hε)
    fun ε hε hε2 ↦ ?_
  rw [hannerConvexityModulus_def]
  exact mul_le_of_le_one_left (hannerClassicalModulus_nonneg hq0 hε.le) (by linarith)

/-- For `2 ≤ p < ∞` and any normed group `E` satisfying the parallelogram identity, `Lp E p μ` is
`p.toReal`-uniformly convex (with constant `(p.toReal * 2 ^ p.toReal)⁻¹`). -/
theorem isPUniformlyConvex_lp {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [_root_.InnerProductSpaceable E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p) (hp_top : p ≠ ∞) :
    IsPUniformlyConvex (Lp E p μ) p.toReal := by
  have hq : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hq1 : 1 ≤ p.toReal := by linarith
  have hq0 : 0 < p.toReal := by linarith
  set q := p.toReal
  set K : ℝ := (q * 2 ^ q)⁻¹
  have hK : 0 < K := inv_pos.2 (mul_pos hq0 (Real.rpow_pos_of_pos two_pos _))
  refine ⟨K, hK, (isClassicalConvexityModulus_hannerClassicalModulus_lp hp hp_top).mono_of_le_two
    (monotoneOn_mul_rpow hK.le hq0.le)
    (fun ε hε ↦ mul_pos hK (Real.rpow_pos_of_pos hε _)) fun ε hε hε2 ↦ ?_⟩
  have ht1 : (ε / 2) ^ q ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) hq0.le
  have hbern := one_sub_div_le_rpow_one_sub hq1 ht1
  have hcl : (ε / 2) ^ q / q ≤ hannerClassicalModulus q ε := by
    rw [hannerClassicalModulus_eq_of_le_two hε2]
    exact hbern
  have heq : K * ε ^ q = (ε / 2) ^ q / q := by
    rw [Real.div_rpow hε.le zero_le_two]
    dsimp [K]
    ring
  rwa [heq]

/-- For `1 < p < ∞` and any uniformly convex real normed space `E`, `Lp E p μ` admits a
relative-norm convexity modulus. -/
theorem exists_isConvexityModulus_lp {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [UniformConvexSpace E] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ u : ℝ → ℝ, IsConvexityModulus (Lp E p μ) u := by
  have := MeasureTheory.Lp.uniformConvexSpace (E := E) (μ := μ) hp hp_top
  exact ⟨_, isConvexityModulus_canonical (Lp E p μ)⟩

end HannerLp

end NormedSpace

namespace InnerProductSpaceable

open PaperLib.NormedSpace

/-- On any normed group satisfying the parallelogram identity, `hannerClassicalModulus 2` is itself
a relative-norm convexity modulus (with no `ε / 2` loss). -/
theorem isConvexityModulus_hannerClassicalModulus {E : Type*} [NormedAddCommGroup E]
    [_root_.InnerProductSpaceable E] :
    IsConvexityModulus E (hannerClassicalModulus 2) := by
  refine ⟨monotoneOn_hannerClassicalModulus two_pos,
    fun _ hε ↦ hannerClassicalModulus_pos two_pos hε, fun ε hε x y hxy hy hdist ↦ ?_⟩
  have hr : ε / 2 ≤ ‖y‖ := by
    have htri := norm_sub_le x y
    linarith
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (half_pos hε) hr
  have hεy2 : ε / ‖y‖ ≤ 2 := (div_le_iff₀ hy_pos).2 (by linarith)
  have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    simpa only [sq] using _root_.InnerProductSpaceable.parallelogram_identity x y
  have hx2 : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hsub2 : ε ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith
  have hadd2 : (‖x + y‖ / 2) ^ 2 ≤ ‖y‖ ^ 2 * (1 - (ε / (2 * ‖y‖)) ^ 2) := by
    have h2 : ‖y‖ ^ 2 * (1 - (ε / (2 * ‖y‖)) ^ 2) = ‖y‖ ^ 2 - (ε / 2) ^ 2 := by
      field_simp [hy_pos.ne']
    rw [h2]
    linarith
  have hsqrt : ‖x + y‖ / 2 ≤ ‖y‖ * √(1 - (ε / (2 * ‖y‖)) ^ 2) := by
    calc ‖x + y‖ / 2 ≤ √(‖y‖ ^ 2 * (1 - (ε / (2 * ‖y‖)) ^ 2)) := Real.le_sqrt_of_sq_le hadd2
      _ = √(‖y‖ ^ 2) * √(1 - (ε / (2 * ‖y‖)) ^ 2) := Real.sqrt_mul (sq_nonneg _) _
      _ = ‖y‖ * √(1 - (ε / (2 * ‖y‖)) ^ 2) := by rw [Real.sqrt_sq hy_pos.le]
  have hdiv2 : ‖x + y‖ / 2 ≤ ‖y‖ - ‖y‖ * hannerClassicalModulus 2 (ε / ‖y‖) := by
    rw [hannerClassicalModulus_eq_of_le_two hεy2, Real.rpow_two]
    have hrpow : (1 - (ε / ‖y‖ / 2) ^ 2) ^ (2 : ℝ)⁻¹ = √(1 - (ε / (2 * ‖y‖)) ^ 2) := by
      rw [Real.sqrt_eq_rpow, one_div]
      congr 2
      ring
    rw [hrpow, mul_one_sub, sub_sub_cancel]
    exact hsqrt
  have hscale : hannerClassicalModulus 2 ε ≤ ‖y‖ * hannerClassicalModulus 2 (ε / ‖y‖) :=
    hannerClassicalModulus_le_mul_div one_le_two hε hy_pos hy hεy2
  linarith

/-- On any normed group satisfying the parallelogram identity, `hannerClassicalModulus 2` is a
classical convexity modulus. -/
theorem isClassicalConvexityModulus_hannerClassicalModulus {E : Type*} [NormedAddCommGroup E]
    [_root_.InnerProductSpaceable E] :
    IsClassicalConvexityModulus E (hannerClassicalModulus 2) :=
  isConvexityModulus_hannerClassicalModulus.isClassicalConvexityModulus

/-- On any normed group satisfying the parallelogram identity, the `(ε / 2)`-scaled
`hannerConvexityModulus 2` is a relative-norm convexity modulus (corollary of the sharper
`isConvexityModulus_hannerClassicalModulus`). -/
theorem isConvexityModulus_hannerConvexityModulus {E : Type*} [NormedAddCommGroup E]
    [_root_.InnerProductSpaceable E] :
    IsConvexityModulus E (hannerConvexityModulus 2) := by
  refine isConvexityModulus_hannerClassicalModulus.mono_of_le_two
    (monotoneOn_hannerConvexityModulus two_pos) (fun _ hε ↦ hannerConvexityModulus_pos two_pos hε)
    fun ε hε hε2 ↦ ?_
  rw [hannerConvexityModulus_def]
  exact mul_le_of_le_one_left (hannerClassicalModulus_nonneg two_pos hε.le) (by linarith)

/-- Every normed group satisfying the parallelogram identity (in particular every inner product
space) is `2`-uniformly convex (with constant `1 / 8`). -/
theorem isPUniformlyConvex_two {E : Type*} [NormedAddCommGroup E]
    [_root_.InnerProductSpaceable E] : IsPUniformlyConvex E 2 := by
  refine ⟨(8 : ℝ)⁻¹, by positivity,
    isClassicalConvexityModulus_hannerClassicalModulus.mono_of_le_two
      (fun ε₁ hε₁ ε₂ hε₂ h₁₂ ↦
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (le_of_lt hε₁) h₁₂ zero_le_two) (by positivity))
      (fun ε hε ↦ mul_pos (by positivity) (Real.rpow_pos_of_pos hε _)) fun ε hε hε2 ↦ ?_⟩
  rw [hannerClassicalModulus_eq_of_le_two hε2, Real.rpow_two, Real.rpow_two]
  have h1 : 0 ≤ 1 - (ε / 2) ^ 2 / 2 := by nlinarith
  have hsq : 1 - (ε / 2) ^ 2 ≤ (1 - (ε / 2) ^ 2 / 2) ^ 2 := by nlinarith
  have hroot : (1 - (ε / 2) ^ 2) ^ (2 : ℝ)⁻¹ ≤ 1 - (ε / 2) ^ 2 / 2 := by
    calc (1 - (ε / 2) ^ 2) ^ (2 : ℝ)⁻¹ = √(1 - (ε / 2) ^ 2) := by
          rw [Real.sqrt_eq_rpow, one_div]
      _ ≤ √((1 - (ε / 2) ^ 2 / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 - (ε / 2) ^ 2 / 2 := Real.sqrt_sq h1
  linarith

end InnerProductSpaceable

namespace NormedSpace

/-! ### Nontrivial positive, negative, sharpness, and separation witnesses -/

private lemma abs_add_add_abs_sub_eq_two_mul_abs {x y : ℝ} (hxy : |x| ≤ |y|) :
    |x + y| + |x - y| = 2 * |y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at hxy
    rw [abs_of_nonneg hy, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg hx, abs_of_nonpos hy] at hxy
    rw [abs_of_nonpos hy, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos hx, abs_of_nonneg hy] at hxy
    rw [abs_of_nonneg hy, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonpos hx, abs_of_nonpos hy] at hxy
    rw [abs_of_nonpos hy, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring

/-- On `ℝ`, `fun ε ↦ ε / 2` is a relative-norm convexity modulus. -/
theorem isConvexityModulus_real_half : IsConvexityModulus ℝ (fun ε ↦ ε / 2) := by
  refine ⟨fun _ _ _ _ h ↦ by linarith, fun _ hε ↦ half_pos hε, fun ε _ x y hxy _ hdist ↦ ?_⟩
  simp only [Real.norm_eq_abs] at hxy hdist ⊢
  linarith [abs_add_add_abs_sub_eq_two_mul_abs hxy]

/-- On `ℝ`, `fun ε ↦ ε / 2` is a classical convexity modulus. -/
theorem isClassicalConvexityModulus_real_half :
    IsClassicalConvexityModulus ℝ (fun ε ↦ ε / 2) :=
  isConvexityModulus_real_half.isClassicalConvexityModulus

/-- For every `p ≥ 1`, `ℝ` is $p$-uniformly convex. -/
theorem isPUniformlyConvex_real {p : ℝ} (hp : 1 ≤ p) : IsPUniformlyConvex ℝ p := by
  set K : ℝ := (2 ^ p)⁻¹
  have hK : 0 < K := inv_pos.2 (Real.rpow_pos_of_pos two_pos _)
  refine ⟨K, hK, isClassicalConvexityModulus_real_half.mono_of_le_two
    (monotoneOn_mul_rpow hK.le (by linarith))
    (fun ε hε ↦ mul_pos hK (Real.rpow_pos_of_pos hε _)) fun ε hε hε2 ↦ ?_⟩
  have hpow : (ε / 2) ^ (p - 1) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by linarith) (sub_nonneg.2 hp)
  have heq : K * ε ^ p = (ε / 2) * (ε / 2) ^ (p - 1) := by
    have hsplit : (ε / 2) ^ p = (ε / 2) * (ε / 2) ^ (p - 1) := by
      rw [← Real.rpow_one_add' (by positivity) (by linarith)]
      congr 1
      ring
    rw [← hsplit, Real.div_rpow hε.le zero_le_two]
    dsimp [K]
    ring
  rw [heq]
  exact mul_le_of_le_one_right (half_pos hε).le hpow

/-- Sharpness witness: for every `p < 1`, `ℝ` is not $p$-uniformly convex. -/
theorem not_isPUniformlyConvex_real_of_lt_one {p : ℝ} (hp : p < 1) :
    ¬ IsPUniformlyConvex ℝ p := by
  intro hE
  have hp0 : 0 ≤ p := hE.nonneg
  rcases hE with ⟨K, hK, hδ⟩
  have h1p : 0 < 1 - p := sub_pos.2 hp
  set t : ℝ := min (1 / 2) K
  have ht0 : 0 < t := lt_min (by norm_num) hK
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  set ε : ℝ := t ^ (1 - p)⁻¹
  have hε0 : 0 < ε := Real.rpow_pos_of_pos ht0 _
  have hε1 : ε ≤ 1 := Real.rpow_le_one ht0.le ht1 (inv_nonneg.2 h1p.le)
  have hbound := hδ.norm_add_div_two_le hε0 (x := (1 : ℝ)) (y := 1 - ε)
    (by simp) (by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith)
    (by rw [Real.norm_eq_abs]; ring_nf; rw [abs_of_pos hε0])
  have hsum : ‖(1 : ℝ) + (1 - ε)‖ = 2 - ε := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    ring
  rw [hsum] at hbound
  have hKε : 2 * K * ε ^ p ≤ ε := by linarith
  have hε_pow : ε ^ (1 - p) = t := Real.rpow_inv_rpow ht0.le h1p.ne'
  have hmul : ε ^ (1 - p) * ε ^ p = ε := by
    rw [← Real.rpow_add hε0, sub_add_cancel, Real.rpow_one]
  have h2K_le : 2 * K ≤ ε ^ (1 - p) := by
    nlinarith [Real.rpow_pos_of_pos hε0 p]
  have htK : t ≤ K := min_le_right _ _
  linarith

/-- Exact characterization on `ℝ`: `ℝ` is $p$-uniformly convex if and only if `1 ≤ p`. -/
theorem isPUniformlyConvex_real_iff {p : ℝ} : IsPUniformlyConvex ℝ p ↔ 1 ≤ p :=
  ⟨fun h ↦ by
      by_contra hlt
      exact not_isPUniformlyConvex_real_of_lt_one (lt_of_not_ge hlt) h,
    isPUniformlyConvex_real⟩

/-- The supremum plane `Fin 2 → ℝ` admits no classical convexity modulus. -/
theorem not_exists_isClassicalConvexityModulus_pi_fin_two :
    ¬ ∃ δ : ℝ → ℝ, IsClassicalConvexityModulus (Fin 2 → ℝ) δ := by
  rintro ⟨δ, hδ⟩
  let x : Fin 2 → ℝ := ![1, 1]
  let y : Fin 2 → ℝ := ![1, -1]
  have hx : ‖x‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> simp [x]
  have hy : ‖y‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> simp [y]
  have hsub : 2 ≤ ‖x - y‖ := by
    have h1 := norm_le_pi_norm (x - y) 1
    have hval : ‖(x - y) 1‖ = 2 := by simp [x, y]; norm_num
    rwa [hval] at h1
  have hadd : 2 ≤ ‖x + y‖ := by
    have h0 := norm_le_pi_norm (x + y) 0
    have hval : ‖(x + y) 0‖ = 2 := by simp [x, y]; norm_num
    rwa [hval] at h0
  have hle := hδ.norm_add_div_two_le two_pos hx hy hsub
  have hpos := hδ.pos two_pos
  linarith

/-- The supremum plane `Fin 2 → ℝ` admits no relative-norm convexity modulus. -/
theorem not_exists_isConvexityModulus_pi_fin_two :
    ¬ ∃ u : ℝ → ℝ, IsConvexityModulus (Fin 2 → ℝ) u :=
  fun ⟨u, hu⟩ ↦
    not_exists_isClassicalConvexityModulus_pi_fin_two ⟨u, hu.isClassicalConvexityModulus⟩

/-- For every `p : ℝ`, the supremum plane `Fin 2 → ℝ` is not $p$-uniformly convex. -/
theorem not_isPUniformlyConvex_pi_fin_two (p : ℝ) : ¬ IsPUniformlyConvex (Fin 2 → ℝ) p :=
  fun ⟨_, _, hδ⟩ ↦ not_exists_isClassicalConvexityModulus_pi_fin_two ⟨_, hδ⟩

/-- Separation witness: `fun ε ↦ min ε 1` fails to be a classical convexity modulus on `ℝ` (even
though `(ε / 2) * min ε 1` is a relative-norm convexity modulus on `ℝ`). -/
theorem not_isClassicalConvexityModulus_real_min_one :
    ¬ IsClassicalConvexityModulus ℝ (fun ε ↦ min ε 1) := by
  intro hδ
  have h := hδ.norm_add_div_two_le one_pos (x := (1 : ℝ)) (y := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h

/-- Separation witness: `fun ε ↦ (ε / 2) * min ε 1` is a relative-norm convexity modulus on `ℝ`,
showing that `(ε / 2) * δ ε` can satisfy `IsConvexityModulus` even when `δ` fails
`IsClassicalConvexityModulus`. -/
theorem isConvexityModulus_real_half_mul_min_one :
    IsConvexityModulus ℝ (fun ε ↦ (ε / 2) * min ε 1) := by
  refine isConvexityModulus_real_half.mono ?_ (fun ε hε ↦ mul_pos (half_pos hε) (lt_min hε one_pos))
    (fun ε hε ↦ mul_le_of_le_one_right (half_pos hε).le (min_le_right ε 1))
  intro ε₁ hε₁ ε₂ hε₂ h₁₂
  have hε₁' : 0 < ε₁ := hε₁
  have hε₂' : 0 < ε₂ := hε₂
  exact mul_le_mul (by linarith) (min_le_min h₁₂ le_rfl)
    (le_min hε₁'.le zero_le_one) (by positivity)

end NormedSpace

end PaperLib
