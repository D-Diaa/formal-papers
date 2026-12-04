/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.RankOneSDP

import PaperLib.Analysis.Matrix.GeneralizedSpectrum
import PaperLib.Analysis.Matrix.RayleighBound

/-!
# Univariate Matrix-Pencil Reduction for Generalized Rayleigh Quotient Sums

For real symmetric matrices `B, D, W : Matrix n n ℝ` with `W.PosDef`, this module develops the
spherical optimization theory of generalized Rayleigh quotient plus quadratic form objectives
`⟪x, B x⟫ / ⟪x, W x⟫ + ⟪x, D x⟫`: algebraic and pencil-epigraph characterizations, strong rank-one
semidefinite relaxation exactness for every feasible parameter `μ`, reduction of spherical
maximization to univariate maximization over the extreme generalized eigenvalue interval
`[μ_min, μ_max]`, and primal-univariate global maximizer correspondence.

## Main declarations

- **Generalized Rayleigh quotient plus quadratic sum (`Optimization`)**:
  `Optimization.rayleighQuotientSum`, `Optimization.rayleighQuotientSum_def`,
  `Optimization.rayleighQuotientSum_zero`, `Optimization.rayleighQuotientSum_zero_left`,
  `Optimization.rayleighQuotientSum_zero_mid`, `Optimization.rayleighQuotientSum_neg`,
  `Optimization.rayleighQuotientSum_neg_matrices`, `Optimization.rayleighQuotientSum_smul_left`,
  `Optimization.rayleighQuotientSum_smul_mid`, `Optimization.rayleighQuotientSum_smul`,
  `Optimization.rayleighQuotientSum_unit_smul`,
  `Optimization.inner_toEuclideanLin_pos_of_posDef`,
  `Optimization.inner_toEuclideanLin_pos_of_norm_eq_one`,
  `Optimization.inner_toEuclideanLin_ne_zero_of_posDef`,
  `Optimization.le_rayleigh_div_iff_inner_sub_nonneg`,
  `Optimization.add_le_rayleighQuotientSum_iff_inner_sub_nonneg`,
  `Optimization.rayleighQuotientSum_eq_add_of_inner_sub_eq_zero`.
- **Univariate pencil reduction, SDP exactness & maximizer correspondence (`Optimization`)**:
  `Optimization.univariatePencilMax`, `Optimization.univariatePencilMax_def`,
  `Optimization.univariatePencilMax_zero_mid`, `Optimization.sdpPencilMax`,
  `Optimization.sdpPencilMax_def`, `Optimization.sdpPencilMax_zero_mid`,
  `Optimization.sdpPencilMax_eq_univariatePencilMax`,
  `Optimization.sdpPencilMax_eq_univariatePencilMax_of_posDef`,
  `Optimization.sSup_univariatePencilMax_eq_sSup_rayleighQuotientSum`,
  `Optimization.sSup_sdpPencilMax_eq_sSup_rayleighQuotientSum`,
  `Optimization.exists_isLeast_isGreatest_genRayleigh`,
  `Optimization.sSup_Icc_sInf_sSup_univariatePencilMax_eq_sSup_rayleighQuotientSum`,
  `Optimization.isMaxOn_univariatePencilMax_of_isMaxOn_rayleighQuotientSum`,
  `Optimization.isMaxOn_rayleighQuotientSum_of_isMaxOn_univariatePencilMax`.
- **Concrete `Fin 2` and `Fin 3` witnesses (`Optimization`)**:
  `Optimization.rayleighQuotientSum_fin_two_witness`,
  `Optimization.rayleighQuotientSum_fin_three_witness`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Optimization

/-! ### 1. Generalized Rayleigh Quotient plus Quadratic Sum API -/

section RayleighQuotientSumAPI

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inner_toEuclideanLin_eq_dotProduct_opt
    (A : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Generalized Rayleigh quotient plus quadratic form objective
`⟪x, B x⟫ / ⟪x, W x⟫ + ⟪x, D x⟫` on `EuclideanSpace ℝ n`. -/
def rayleighQuotientSum (B D W : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ + ⟪x, D.toEuclideanLin x⟫_ℝ

/-- Definitional expansion of `Optimization.rayleighQuotientSum`. -/
theorem rayleighQuotientSum_def (B D W : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    rayleighQuotientSum B D W x =
      ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ + ⟪x, D.toEuclideanLin x⟫_ℝ := by rfl

@[simp]
theorem rayleighQuotientSum_zero (B D W : Matrix n n ℝ) :
    rayleighQuotientSum B D W 0 = 0 := by simp [rayleighQuotientSum_def]

@[simp]
theorem rayleighQuotientSum_zero_left (D W : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    rayleighQuotientSum 0 D W x = ⟪x, D.toEuclideanLin x⟫_ℝ := by simp [rayleighQuotientSum_def]

@[simp]
theorem rayleighQuotientSum_zero_mid (B W : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    rayleighQuotientSum B 0 W x = ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ := by
  simp [rayleighQuotientSum_def]

@[simp]
theorem rayleighQuotientSum_neg (B D W : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    rayleighQuotientSum B D W (-x) = rayleighQuotientSum B D W x := by
  simp [rayleighQuotientSum_def]

@[simp]
theorem rayleighQuotientSum_neg_matrices (B D W : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    rayleighQuotientSum (-B) (-D) W x = -rayleighQuotientSum B D W x := by
  simp [rayleighQuotientSum_def, neg_div]; ring

@[simp]
theorem rayleighQuotientSum_smul_left (c : ℝ) (B D W : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    rayleighQuotientSum (c • B) D W x =
      c * (⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ) +
        ⟪x, D.toEuclideanLin x⟫_ℝ := by
  rw [rayleighQuotientSum_def, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply,
    real_inner_smul_right, mul_div_assoc]

@[simp]
theorem rayleighQuotientSum_smul_mid (c : ℝ) (B D W : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    rayleighQuotientSum B (c • D) W x =
      ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ +
        c * ⟪x, D.toEuclideanLin x⟫_ℝ := by
  rw [rayleighQuotientSum_def, map_smul Matrix.toEuclideanLin, LinearMap.smul_apply,
    real_inner_smul_right]

/-- Scaling behavior of `rayleighQuotientSum B D W (c • x)` for nonzero `c : ℝ`: the generalized
Rayleigh quotient is scale-invariant while the quadratic term scales by `c ^ 2`. -/
theorem rayleighQuotientSum_smul {c : ℝ} (hc : c ≠ 0) (B D W : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) :
    rayleighQuotientSum B D W (c • x) =
      ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ +
        c ^ 2 * ⟪x, D.toEuclideanLin x⟫_ℝ := by
  rw [rayleighQuotientSum_def]
  simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
  have hcc : c * c ≠ 0 := mul_ne_zero hc hc
  rw [show c * (c * ⟪x, B.toEuclideanLin x⟫_ℝ) = (c * c) * ⟪x, B.toEuclideanLin x⟫_ℝ by ring,
    show c * (c * ⟪x, W.toEuclideanLin x⟫_ℝ) = (c * c) * ⟪x, W.toEuclideanLin x⟫_ℝ by ring,
    mul_div_mul_left _ _ hcc]
  ring

/-- Unit-scalar invariance `rayleighQuotientSum B D W (c • x) = rayleighQuotientSum B D W x`
whenever `|c| = 1`. -/
theorem rayleighQuotientSum_unit_smul {c : ℝ} (hc : |c| = 1) (B D W : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) :
    rayleighQuotientSum B D W (c • x) = rayleighQuotientSum B D W x := by
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hc; exact zero_ne_one hc
  have hc_sq : c ^ 2 = 1 := by rw [← sq_abs, hc, one_pow]
  rw [rayleighQuotientSum_smul hc_ne, hc_sq, one_mul, rayleighQuotientSum_def]

/-- Positive-definiteness of `W` ensures `0 < ⟪x, W.toEuclideanLin x⟫_ℝ` for every `x ≠ 0`. -/
theorem inner_toEuclideanLin_pos_of_posDef {W : Matrix n n ℝ} (hW : W.PosDef)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) :
    0 < ⟪x, W.toEuclideanLin x⟫_ℝ := by
  have hx_lp : x.ofLp ≠ 0 := fun h0 ↦ hx (by ext i; exact congrFun h0 i)
  have hpos := hW.dotProduct_mulVec_pos hx_lp
  simp only [star_trivial] at hpos
  rwa [inner_toEuclideanLin_eq_dotProduct_opt]

/-- Positive-definiteness of `W` ensures `0 < ⟪x, W.toEuclideanLin x⟫_ℝ` on the unit sphere. -/
theorem inner_toEuclideanLin_pos_of_norm_eq_one {W : Matrix n n ℝ} (hW : W.PosDef)
    {x : EuclideanSpace ℝ n} (hx : ‖x‖ = 1) :
    0 < ⟪x, W.toEuclideanLin x⟫_ℝ :=
  inner_toEuclideanLin_pos_of_posDef hW (fun h0 ↦ by simp [h0] at hx)

/-- Positive-definiteness of `W` ensures `⟪x, W.toEuclideanLin x⟫_ℝ ≠ 0` for every `x ≠ 0`. -/
theorem inner_toEuclideanLin_ne_zero_of_posDef {W : Matrix n n ℝ} (hW : W.PosDef)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) :
    ⟪x, W.toEuclideanLin x⟫_ℝ ≠ 0 :=
  (inner_toEuclideanLin_pos_of_posDef hW hx).ne'

/-- Generalized Rayleigh quotient lower bound equivalence `μ ≤ ⟪x, B x⟫ / ⟪x, W x⟫` iff
`0 ≤ ⟪x, (B - μ • W) x⟫` when `W.PosDef` and `x ≠ 0`. -/
theorem le_rayleigh_div_iff_inner_sub_nonneg {B W : Matrix n n ℝ} (hW : W.PosDef)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) (μ : ℝ) :
    μ ≤ ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ ↔
      0 ≤ ⟪x, (B - μ • W).toEuclideanLin x⟫_ℝ := by
  have hpos : 0 < ⟪x, W.toEuclideanLin x⟫_ℝ := inner_toEuclideanLin_pos_of_posDef hW hx
  rw [le_div_iff₀ hpos, map_sub Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin,
    LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right, real_inner_smul_right,
    sub_nonneg, mul_comm]

/-- Pencil epigraph equivalence `μ + ⟪x, D x⟫ ≤ rayleighQuotientSum B D W x` iff
`0 ≤ ⟪x, (B - μ • W) x⟫` when `W.PosDef` and `x ≠ 0`. -/
theorem add_le_rayleighQuotientSum_iff_inner_sub_nonneg {B D W : Matrix n n ℝ} (hW : W.PosDef)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) (μ : ℝ) :
    μ + ⟪x, D.toEuclideanLin x⟫_ℝ ≤ rayleighQuotientSum B D W x ↔
      0 ≤ ⟪x, (B - μ • W).toEuclideanLin x⟫_ℝ := by
  rw [rayleighQuotientSum_def, add_le_add_iff_right]
  exact le_rayleigh_div_iff_inner_sub_nonneg hW hx μ

/-- Exact pencil identity `rayleighQuotientSum B D W x = μ + ⟪x, D x⟫` when
`⟪x, (B - μ • W) x⟫ = 0`, `W.PosDef`, and `x ≠ 0`. -/
theorem rayleighQuotientSum_eq_add_of_inner_sub_eq_zero {B D W : Matrix n n ℝ} (hW : W.PosDef)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) {μ : ℝ}
    (h0 : ⟪x, (B - μ • W).toEuclideanLin x⟫_ℝ = 0) :
    rayleighQuotientSum B D W x = μ + ⟪x, D.toEuclideanLin x⟫_ℝ := by
  have hne : ⟪x, W.toEuclideanLin x⟫_ℝ ≠ 0 := inner_toEuclideanLin_ne_zero_of_posDef hW hx
  rw [map_sub Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin,
    LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right, real_inner_smul_right,
    sub_eq_zero] at h0
  rw [rayleighQuotientSum_def, h0, mul_div_cancel_right₀ _ hne]

end RayleighQuotientSumAPI

/-! ### 2. Univariate Pencil Reduction, SDP Exactness, and Maximizer Correspondence -/

section UnivariateAndSDPPencilMax

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma sSup_eq_zero_of_subset_singleton_zero {S : Set ℝ} (hS : S ⊆ {(0 : ℝ)}) :
    sSup S = 0 := by
  by_cases hne : S.Nonempty
  · obtain ⟨y, hy⟩ := hne
    have hy0 : y = 0 := hS hy
    rw [Set.Subset.antisymm hS (by rintro z rfl; exact hy0 ▸ hy), csSup_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Univariate parametric objective `μ + sup_{‖x‖=1, ⟪x, (B - μ W) x⟫ ≥ 0} ⟪x, D x⟫` for
maximizing `rayleighQuotientSum B D W` over the unit sphere. -/
def univariatePencilMax (B D W : Matrix n n ℝ) (μ : ℝ) : ℝ :=
  μ + sSup {⟪x, D.toEuclideanLin x⟫_ℝ |
    (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1) (_ : 0 ≤ ⟪x, (B - μ • W).toEuclideanLin x⟫_ℝ)}

/-- Definitional expansion of `Optimization.univariatePencilMax`. -/
theorem univariatePencilMax_def (B D W : Matrix n n ℝ) (μ : ℝ) :
    univariatePencilMax B D W μ =
      μ + sSup {⟪x, D.toEuclideanLin x⟫_ℝ |
        (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1) (_ : 0 ≤ ⟪x, (B - μ • W).toEuclideanLin x⟫_ℝ)} := by
  rfl

@[simp]
theorem univariatePencilMax_zero_mid (B W : Matrix n n ℝ) (μ : ℝ) :
    univariatePencilMax B 0 W μ = μ := by
  rw [univariatePencilMax_def,
    sSup_eq_zero_of_subset_singleton_zero (by rintro y ⟨x, -, -, rfl⟩; simp), add_zero]

omit [DecidableEq n] in
/-- Trace-one semidefinite relaxation `μ + sup_{X ⪰ 0, tr(X)=1, tr((B - μ W) X) ≥ 0} tr(D X)`
of `univariatePencilMax B D W μ`. -/
def sdpPencilMax (B D W : Matrix n n ℝ) (μ : ℝ) : ℝ :=
  μ + sSup {(D * X).trace |
    (X : Matrix n n ℝ) (_ : X.PosSemidef) (_ : X.trace = 1)
    (_ : 0 ≤ ((B - μ • W) * X).trace)}

omit [DecidableEq n] in
/-- Definitional expansion of `Optimization.sdpPencilMax`. -/
theorem sdpPencilMax_def (B D W : Matrix n n ℝ) (μ : ℝ) :
    sdpPencilMax B D W μ =
      μ + sSup {(D * X).trace |
        (X : Matrix n n ℝ) (_ : X.PosSemidef) (_ : X.trace = 1)
        (_ : 0 ≤ ((B - μ • W) * X).trace)} := by
  rfl

omit [DecidableEq n] in
@[simp]
theorem sdpPencilMax_zero_mid (B W : Matrix n n ℝ) (μ : ℝ) :
    sdpPencilMax B 0 W μ = μ := by
  rw [sdpPencilMax_def,
    sSup_eq_zero_of_subset_singleton_zero (by rintro y ⟨X, -, -, -, rfl⟩; simp), add_zero]

/-- **Strong SDP exactness for every feasible `μ`**: whenever `{x | ‖x‖ = 1 ∧ 0 ≤ ⟪x, (B - μ W) x⟫}`
is nonempty, `sdpPencilMax B D W μ = univariatePencilMax B D W μ`. -/
theorem sdpPencilMax_eq_univariatePencilMax
    {B D W : Matrix n n ℝ} (hB : B.IsSymm) (hD : D.IsSymm) (hW : W.IsSymm)
    {μ : ℝ}
    (hfeas : ∃ x : EuclideanSpace ℝ n, ‖x‖ = 1 ∧ 0 ≤ ⟪x, (B - μ • W).toEuclideanLin x⟫_ℝ) :
    sdpPencilMax B D W μ = univariatePencilMax B D W μ := by
  have hBW : (B - μ • W).IsSymm := hB.sub (hW.smul μ)
  rw [sdpPencilMax_def, univariatePencilMax_def, Matrix.rankOneSDP_sSup_eq hBW hD hfeas]

/-- Strong SDP exactness for every feasible `μ` when `W.PosDef`. -/
theorem sdpPencilMax_eq_univariatePencilMax_of_posDef
    {B D W : Matrix n n ℝ} (hB : B.IsSymm) (hD : D.IsSymm) (hW : W.PosDef)
    {μ : ℝ}
    (hfeas : ∃ x : EuclideanSpace ℝ n, ‖x‖ = 1 ∧ 0 ≤ ⟪x, (B - μ • W).toEuclideanLin x⟫_ℝ) :
    sdpPencilMax B D W μ = univariatePencilMax B D W μ :=
  sdpPencilMax_eq_univariatePencilMax hB hD hW.isHermitian.isSymm hfeas

private lemma bddAbove_sphere_quad_sub (D : Matrix n n ℝ) (P : EuclideanSpace ℝ n → Prop) :
    BddAbove {⟪x, D.toEuclideanLin x⟫_ℝ | (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1) (_ : P x)} := by
  refine ((isCompact_sphere (0 : EuclideanSpace ℝ n) 1).image
      (continuous_id.inner D.toEuclideanLin.continuous_of_finiteDimensional)).bddAbove.mono ?_
  rintro y ⟨x, hx, -, rfl⟩
  exact ⟨x, by simpa using hx, rfl⟩

private lemma rayleighQuotientSum_le_univariatePencilMax
    {B D W : Matrix n n ℝ} (hW : W.PosDef) {x : EuclideanSpace ℝ n} (hx : ‖x‖ = 1) :
    rayleighQuotientSum B D W x ≤
      univariatePencilMax B D W
        (⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ) := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  set μ : ℝ := ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ
  have hfeas : 0 ≤ ⟪x, (B - μ • W).toEuclideanLin x⟫_ℝ :=
    (le_rayleigh_div_iff_inner_sub_nonneg hW hx_ne μ).mp le_rfl
  have hDx_le : ⟪x, D.toEuclideanLin x⟫_ℝ ≤ sSup {⟪z, D.toEuclideanLin z⟫_ℝ |
      (z : EuclideanSpace ℝ n) (_ : ‖z‖ = 1) (_ : 0 ≤ ⟪z, (B - μ • W).toEuclideanLin z⟫_ℝ)} :=
    le_csSup (bddAbove_sphere_quad_sub D _) ⟨x, hx, hfeas, rfl⟩
  rw [rayleighQuotientSum_def, univariatePencilMax_def]
  linarith

private lemma univariatePencilMax_le_of_forall_rayleighQuotientSum_le
    {B D W : Matrix n n ℝ} (hW : W.PosDef) {μ μ_max M : ℝ} (hμ : μ ≤ μ_max)
    (hmax_mem : μ_max ∈ {⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ |
      (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)})
    (hM : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 → rayleighQuotientSum B D W x ≤ M) :
    univariatePencilMax B D W μ ≤ M := by
  obtain ⟨x_max, hx_max_norm, hx_max_eq⟩ := hmax_mem
  have hx_max_ne : x_max ≠ 0 := fun h0 ↦ by simp [h0] at hx_max_norm
  have hfeas_max : 0 ≤ ⟪x_max, (B - μ • W).toEuclideanLin x_max⟫_ℝ :=
    (le_rayleigh_div_iff_inner_sub_nonneg hW hx_max_ne μ).mp (hμ.trans_eq hx_max_eq.symm)
  have hS_le : sSup {⟪x, D.toEuclideanLin x⟫_ℝ |
      (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1) (_ : 0 ≤ ⟪x, (B - μ • W).toEuclideanLin x⟫_ℝ)} ≤
        M - μ := by
    refine csSup_le ⟨⟪x_max, D.toEuclideanLin x_max⟫_ℝ, x_max, hx_max_norm, hfeas_max, rfl⟩ ?_
    rintro z ⟨x, hx_norm, hx_feas, rfl⟩
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_norm
    have h1 := (add_le_rayleighQuotientSum_iff_inner_sub_nonneg (D := D) hW hx_ne μ).mpr hx_feas
    have h2 := hM x hx_norm
    linarith
  rw [univariatePencilMax_def]
  linarith

private lemma bddAbove_rayleighQuotientSum_sphere [Nonempty n]
    {B D W : Matrix n n ℝ} (hD : D.IsSymm) {μ_max : ℝ}
    (hmax : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 →
      ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ ≤ μ_max) :
    BddAbove {rayleighQuotientSum B D W x | (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)} := by
  have hD_herm : D.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hD
  refine ⟨μ_max + hD_herm.eigenvalues₀ ⟨0, Fintype.card_pos⟩, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  have h2 : ⟪x, D.toEuclideanLin x⟫_ℝ ≤ hD_herm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have hle := hD_herm.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq x
    rwa [hx, one_pow, mul_one] at hle
  rw [rayleighQuotientSum_def]
  exact add_le_add (hmax x hx) h2

/-- **Univariate parametric reduction of spherical Rayleigh-plus-quadratic optimization**:
maximizing `rayleighQuotientSum B D W` over the unit sphere equals maximizing
`univariatePencilMax B D W μ` over `μ ∈ [μ_min, μ_max]`. -/
theorem sSup_univariatePencilMax_eq_sSup_rayleighQuotientSum
    [Nonempty n] {B D W : Matrix n n ℝ} (hD : D.IsSymm) (hW : W.PosDef)
    {μ_min μ_max : ℝ}
    (hmin : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 →
      μ_min ≤ ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ)
    (hmax : IsGreatest
      {⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ |
        (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)} μ_max) :
    sSup {univariatePencilMax B D W μ | μ ∈ Set.Icc μ_min μ_max} =
      sSup {rayleighQuotientSum B D W x | (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)} := by
  let S_uni : Set ℝ := {univariatePencilMax B D W μ | μ ∈ Set.Icc μ_min μ_max}
  let S_obj : Set ℝ := {rayleighQuotientSum B D W x | (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)}
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let e₀ : EuclideanSpace ℝ n := EuclideanSpace.single i₀ 1
  have hS_obj_ne : S_obj.Nonempty := ⟨rayleighQuotientSum B D W e₀, e₀, by simp [e₀], rfl⟩
  have hmax_all : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 →
      ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ ≤ μ_max :=
    fun x hx ↦ hmax.2 ⟨x, hx, rfl⟩
  have hS_obj_bdd : BddAbove S_obj := bddAbove_rayleighQuotientSum_sphere hD hmax_all
  obtain ⟨x_max, hx_max_norm, hx_max_eq⟩ := hmax.1
  have hμ_le : μ_min ≤ μ_max := (hmin x_max hx_max_norm).trans_eq hx_max_eq
  have hS_uni_ne : S_uni.Nonempty :=
    ⟨univariatePencilMax B D W μ_max, μ_max, ⟨hμ_le, le_rfl⟩, rfl⟩
  have h_uni_le : ∀ μ ∈ Set.Icc μ_min μ_max, univariatePencilMax B D W μ ≤ sSup S_obj :=
    fun μ hμ ↦ univariatePencilMax_le_of_forall_rayleighQuotientSum_le hW hμ.2 hmax.1
      fun x hx ↦ le_csSup hS_obj_bdd ⟨x, hx, rfl⟩
  have hS_uni_bdd : BddAbove S_uni := ⟨sSup S_obj, by rintro y ⟨μ, hμ, rfl⟩; exact h_uni_le μ hμ⟩
  refine le_antisymm (csSup_le hS_uni_ne (by rintro y ⟨μ, hμ, rfl⟩; exact h_uni_le μ hμ)) ?_
  refine csSup_le hS_obj_ne ?_
  rintro y ⟨x, hx_norm, rfl⟩
  exact (rayleighQuotientSum_le_univariatePencilMax hW hx_norm).trans
    (le_csSup hS_uni_bdd ⟨_, ⟨hmin x hx_norm, hmax_all x hx_norm⟩, rfl⟩)

/-- **Rank-one SDP univariate reduction equivalence**: maximizing `sdpPencilMax B D W μ` over
`μ ∈ [μ_min, μ_max]` equals maximizing `rayleighQuotientSum B D W` over the unit sphere. -/
theorem sSup_sdpPencilMax_eq_sSup_rayleighQuotientSum
    [Nonempty n] {B D W : Matrix n n ℝ} (hB : B.IsSymm) (hD : D.IsSymm) (hW : W.PosDef)
    {μ_min μ_max : ℝ}
    (hmin : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 →
      μ_min ≤ ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ)
    (hmax : IsGreatest
      {⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ |
        (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)} μ_max) :
    sSup {sdpPencilMax B D W μ | μ ∈ Set.Icc μ_min μ_max} =
      sSup {rayleighQuotientSum B D W x | (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)} := by
  obtain ⟨x_max, hx_max_norm, hx_max_eq⟩ := hmax.1
  have hx_max_ne : x_max ≠ 0 := fun h0 ↦ by simp [h0] at hx_max_norm
  have himg : {sdpPencilMax B D W μ | μ ∈ Set.Icc μ_min μ_max} =
      {univariatePencilMax B D W μ | μ ∈ Set.Icc μ_min μ_max} := by
    refine Set.image_congr fun μ hμ ↦ ?_
    exact sdpPencilMax_eq_univariatePencilMax_of_posDef hB hD hW ⟨x_max, hx_max_norm,
      (le_rayleigh_div_iff_inner_sub_nonneg hW hx_max_ne μ).mp (hμ.2.trans_eq hx_max_eq.symm)⟩
  rw [himg]
  exact sSup_univariatePencilMax_eq_sSup_rayleighQuotientSum hD hW hmin hmax

omit [DecidableEq n] in
private lemma quad_mulVec_congr (V A : Matrix n n ℝ) (y : n → ℝ) :
    (V *ᵥ y) ⬝ᵥ (A *ᵥ (V *ᵥ y)) = y ⬝ᵥ ((Vᵀ * A * V) *ᵥ y) := by
  calc (V *ᵥ y) ⬝ᵥ (A *ᵥ (V *ᵥ y))
      = (y ᵥ* Vᵀ) ⬝ᵥ (A *ᵥ (V *ᵥ y)) := by rw [Matrix.vecMul_transpose]
    _ = y ⬝ᵥ (Vᵀ *ᵥ (A *ᵥ (V *ᵥ y))) := (Matrix.dotProduct_mulVec y Vᵀ _).symm
    _ = y ⬝ᵥ ((Vᵀ * A * V) *ᵥ y) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- **Existence and generalized-eigenvalue attainment of extreme generalized Rayleigh quotients**:
for `B.IsSymm` and `W.PosDef` on a nonempty finite index type `n`, the set of generalized Rayleigh
quotients on the unit sphere has both a least element `μ_min` and a greatest element `μ_max`. -/
theorem exists_isLeast_isGreatest_genRayleigh
    [Nonempty n] {B W : Matrix n n ℝ} (hB : B.IsSymm) (hW : W.PosDef) :
    ∃ μ_min μ_max : ℝ,
      IsLeast {⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ |
        (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)} μ_min ∧
      IsGreatest {⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ |
        (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)} μ_max := by
  obtain ⟨V, d, hVd, hV_unit⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hW hB
  obtain ⟨hVWV, hVBV⟩ := PaperLib.Matrix.isPencilEigenbasis_iff.mp hVd
  obtain ⟨j_min, -, hj_min⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  obtain ⟨j_max, -, hj_max⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  have hcol_att (j : n) : ∃ u : EuclideanSpace ℝ n, ‖u‖ = 1 ∧
      ⟪u, B.toEuclideanLin u⟫_ℝ / ⟪u, W.toEuclideanLin u⟫_ℝ = d j := by
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ V i j)
    have hv_ne : v ≠ 0 := fun h0 ↦ hVd.col_ne_zero j (congrArg WithLp.ofLp h0)
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u : EuclideanSpace ℝ n := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hv_norm_pos.le, inv_mul_cancel₀ hv_norm_pos.ne']
    have hvW : ⟪v, W.toEuclideanLin v⟫_ℝ = 1 := by
      rw [inner_toEuclideanLin_eq_dotProduct_opt]; exact hVd.col_dotProduct_mulVec_self j
    have hvB : ⟪v, B.toEuclideanLin v⟫_ℝ = d j := by
      rw [inner_toEuclideanLin_eq_dotProduct_opt, hVd.mulVec_col j, dotProduct_smul, smul_eq_mul,
        hVd.col_dotProduct_mulVec_self j, mul_one]
    refine ⟨u, hu_norm, ?_⟩
    simp only [u, map_smul, inner_smul_left, inner_smul_right, conj_trivial, hvB, hvW]
    have hinv_ne : ‖v‖⁻¹ * ‖v‖⁻¹ ≠ 0 :=
      mul_ne_zero (inv_ne_zero hv_norm_pos.ne') (inv_ne_zero hv_norm_pos.ne')
    rw [show ‖v‖⁻¹ * (‖v‖⁻¹ * d j) = (‖v‖⁻¹ * ‖v‖⁻¹) * d j by ring,
      show ‖v‖⁻¹ * (‖v‖⁻¹ * 1) = (‖v‖⁻¹ * ‖v‖⁻¹) * 1 by ring,
      mul_div_mul_left _ _ hinv_ne, div_one]
  obtain ⟨u_min, hu_min_norm, hu_min_eq⟩ := hcol_att j_min
  obtain ⟨u_max, hu_max_norm, hu_max_eq⟩ := hcol_att j_max
  have hbounds : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 →
      d j_min ≤ ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ ∧
        ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ ≤ d j_max := by
    intro x hx_norm
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_norm
    have hxW_pos : 0 < ⟪x, W.toEuclideanLin x⟫_ℝ := inner_toEuclideanLin_pos_of_posDef hW hx_ne
    have hV_det : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV_unit
    let y : n → ℝ := V⁻¹ *ᵥ x.ofLp
    have hVy : V *ᵥ y = x.ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV_det, Matrix.one_mulVec]
    have hxW_sum : ⟪x, W.toEuclideanLin x⟫_ℝ = ∑ j : n, y j * y j := by
      rw [inner_toEuclideanLin_eq_dotProduct_opt, ← hVy, quad_mulVec_congr V W y, hVWV,
        Matrix.one_mulVec]
      rfl
    have hxB_sum : ⟪x, B.toEuclideanLin x⟫_ℝ = ∑ j : n, d j * (y j * y j) := by
      rw [inner_toEuclideanLin_eq_dotProduct_opt, ← hVy, quad_mulVec_congr V B y, hVBV]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h_lo : d j_min * ⟪x, W.toEuclideanLin x⟫_ℝ ≤ ⟪x, B.toEuclideanLin x⟫_ℝ := by
      rw [hxW_sum, hxB_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hj_min j (Finset.mem_univ j)) (mul_self_nonneg (y j))
    have h_hi : ⟪x, B.toEuclideanLin x⟫_ℝ ≤ d j_max * ⟪x, W.toEuclideanLin x⟫_ℝ := by
      rw [hxW_sum, hxB_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hj_max j (Finset.mem_univ j)) (mul_self_nonneg (y j))
    exact ⟨(le_div_iff₀ hxW_pos).mpr h_lo, (div_le_iff₀ hxW_pos).mpr h_hi⟩
  refine ⟨d j_min, d j_max,
    ⟨⟨u_min, hu_min_norm, hu_min_eq⟩, fun _ ⟨x, hx, h⟩ ↦ h ▸ (hbounds x hx).1⟩,
    ⟨u_max, hu_max_norm, hu_max_eq⟩, fun _ ⟨x, hx, h⟩ ↦ h ▸ (hbounds x hx).2⟩

/-- Canonical `sInf`/`sSup`-interval form of the univariate parametric reduction for
`rayleighQuotientSum B D W`. -/
theorem sSup_Icc_sInf_sSup_univariatePencilMax_eq_sSup_rayleighQuotientSum
    [Nonempty n] {B D W : Matrix n n ℝ} (hB : B.IsSymm) (hD : D.IsSymm) (hW : W.PosDef) :
    let R : Set ℝ := {⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ |
      (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)}
    sSup {univariatePencilMax B D W μ | μ ∈ Set.Icc (sInf R) (sSup R)} =
      sSup {rayleighQuotientSum B D W x | (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)} := by
  dsimp only
  obtain ⟨μ_min, μ_max, hmin, hmax⟩ := exists_isLeast_isGreatest_genRayleigh hB hW
  rw [hmin.csInf_eq, hmax.csSup_eq]
  exact sSup_univariatePencilMax_eq_sSup_rayleighQuotientSum hD hW
    (fun x hx ↦ hmin.2 ⟨x, hx, rfl⟩) hmax

/-- **Primal-to-univariate maximizer correspondence**: if `xStar` (`‖xStar‖ = 1`) maximizes
`rayleighQuotientSum B D W` on the unit sphere `{x | ‖x‖ = 1}`, then its generalized Rayleigh
quotient `μStar := ⟪xStar, B xStar⟫ / ⟪xStar, W xStar⟫` lies in `[μ_min, μ_max]` and maximizes
`univariatePencilMax B D W` on `[μ_min, μ_max]` with matching optimal value
`univariatePencilMax B D W μStar = rayleighQuotientSum B D W xStar`. -/
theorem isMaxOn_univariatePencilMax_of_isMaxOn_rayleighQuotientSum
    {B D W : Matrix n n ℝ} (hW : W.PosDef)
    {μ_min μ_max : ℝ}
    (hmin : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 →
      μ_min ≤ ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ)
    (hmax : IsGreatest
      {⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ |
        (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)} μ_max)
    {xStar : EuclideanSpace ℝ n} (hxStar : ‖xStar‖ = 1)
    (hopt : IsMaxOn (rayleighQuotientSum B D W) {x : EuclideanSpace ℝ n | ‖x‖ = 1} xStar) :
    let μStar : ℝ := ⟪xStar, B.toEuclideanLin xStar⟫_ℝ / ⟪xStar, W.toEuclideanLin xStar⟫_ℝ
    μStar ∈ Set.Icc μ_min μ_max ∧
      IsMaxOn (univariatePencilMax B D W) (Set.Icc μ_min μ_max) μStar ∧
      univariatePencilMax B D W μStar = rayleighQuotientSum B D W xStar := by
  dsimp only
  set μStar : ℝ := ⟪xStar, B.toEuclideanLin xStar⟫_ℝ / ⟪xStar, W.toEuclideanLin xStar⟫_ℝ
  have hμStar_mem : μStar ∈ Set.Icc μ_min μ_max :=
    ⟨hmin xStar hxStar, hmax.2 ⟨xStar, hxStar, rfl⟩⟩
  have hub_uni : ∀ μ ∈ Set.Icc μ_min μ_max,
      univariatePencilMax B D W μ ≤ rayleighQuotientSum B D W xStar :=
    fun μ hμ ↦ univariatePencilMax_le_of_forall_rayleighQuotientSum_le hW hμ.2 hmax.1
      fun x hx ↦ isMaxOn_iff.mp hopt x hx
  have heq_val : univariatePencilMax B D W μStar = rayleighQuotientSum B D W xStar :=
    le_antisymm (hub_uni μStar hμStar_mem) (rayleighQuotientSum_le_univariatePencilMax hW hxStar)
  exact ⟨hμStar_mem, isMaxOn_iff.mpr fun μ hμ ↦ (hub_uni μ hμ).trans_eq heq_val.symm, heq_val⟩

/-- **Univariate-to-primal maximizer correspondence and active pencil constraint**: if `μStar`
maximizes `univariatePencilMax B D W` on `[μ_min, μ_max]` and `xStar` (`‖xStar‖ = 1`,
`0 ≤ ⟪xStar, (B - μStar • W) xStar⟫`) attains the pencil subproblem supremum at `μStar`, then
`xStar` maximizes `rayleighQuotientSum B D W` on `{x | ‖x‖ = 1}` and satisfies
`⟪xStar, B xStar⟫ / ⟪xStar, W xStar⟫ = μStar` and `⟪xStar, (B - μStar • W) xStar⟫ = 0`. -/
theorem isMaxOn_rayleighQuotientSum_of_isMaxOn_univariatePencilMax
    {B D W : Matrix n n ℝ} (hW : W.PosDef)
    {μ_min μ_max : ℝ}
    (hmin : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 →
      μ_min ≤ ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ)
    (hmax : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 →
      ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ ≤ μ_max)
    {μStar : ℝ}
    (hμ_opt : IsMaxOn (univariatePencilMax B D W) (Set.Icc μ_min μ_max) μStar)
    {xStar : EuclideanSpace ℝ n} (hxStar : ‖xStar‖ = 1)
    (hfeas : 0 ≤ ⟪xStar, (B - μStar • W).toEuclideanLin xStar⟫_ℝ)
    (hatt : ⟪xStar, D.toEuclideanLin xStar⟫_ℝ =
      sSup {⟪x, D.toEuclideanLin x⟫_ℝ | (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)
        (_ : 0 ≤ ⟪x, (B - μStar • W).toEuclideanLin x⟫_ℝ)}) :
    IsMaxOn (rayleighQuotientSum B D W) {x : EuclideanSpace ℝ n | ‖x‖ = 1} xStar ∧
      ⟪xStar, B.toEuclideanLin xStar⟫_ℝ / ⟪xStar, W.toEuclideanLin xStar⟫_ℝ = μStar ∧
      ⟪xStar, (B - μStar • W).toEuclideanLin xStar⟫_ℝ = 0 := by
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by simp [h0] at hxStar
  have huni_star : univariatePencilMax B D W μStar = μStar + ⟪xStar, D.toEuclideanLin xStar⟫_ℝ := by
    rw [univariatePencilMax_def, ← hatt]
  have hstar_lb : μStar + ⟪xStar, D.toEuclideanLin xStar⟫_ℝ ≤ rayleighQuotientSum B D W xStar :=
    (add_le_rayleighQuotientSum_iff_inner_sub_nonneg hW hxStar_ne μStar).mpr hfeas
  have hray_ub : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 →
      rayleighQuotientSum B D W x ≤ μStar + ⟪xStar, D.toEuclideanLin xStar⟫_ℝ := fun x hx ↦
    (rayleighQuotientSum_le_univariatePencilMax hW hx).trans
      ((isMaxOn_iff.mp hμ_opt _ ⟨hmin x hx, hmax x hx⟩).trans_eq huni_star)
  have hmax_sph : IsMaxOn (rayleighQuotientSum B D W) {x : EuclideanSpace ℝ n | ‖x‖ = 1} xStar :=
    isMaxOn_iff.mpr fun x hx ↦ (hray_ub x hx).trans hstar_lb
  have hval_eq : rayleighQuotientSum B D W xStar = μStar + ⟪xStar, D.toEuclideanLin xStar⟫_ℝ :=
    le_antisymm (hray_ub xStar hxStar) hstar_lb
  have hquot_eq :
      ⟪xStar, B.toEuclideanLin xStar⟫_ℝ / ⟪xStar, W.toEuclideanLin xStar⟫_ℝ = μStar := by
    rw [rayleighQuotientSum_def] at hval_eq
    linarith
  have hact : ⟪xStar, (B - μStar • W).toEuclideanLin xStar⟫_ℝ = 0 := by
    have hW_pos : 0 < ⟪xStar, W.toEuclideanLin xStar⟫_ℝ :=
      inner_toEuclideanLin_pos_of_posDef hW hxStar_ne
    have hB_eq : ⟪xStar, B.toEuclideanLin xStar⟫_ℝ = μStar * ⟪xStar, W.toEuclideanLin xStar⟫_ℝ :=
      (div_eq_iff hW_pos.ne').mp hquot_eq
    rw [map_sub Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin, LinearMap.sub_apply,
      LinearMap.smul_apply, inner_sub_right, real_inner_smul_right, hB_eq, sub_self]
  exact ⟨hmax_sph, hquot_eq, hact⟩

end UnivariateAndSDPPencilMax

/-! ### 3. Concrete `Fin 2` and `Fin 3` Witnesses -/

section Witnesses

private lemma norm_toLp_fin_two_eq {a b : ℝ} :
    ‖WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_fin_two_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    x 0 ^ 2 + x 1 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x
  rw [hx, one_pow, Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

private lemma inner_diagonal_fin_two (d : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (Matrix.diagonal d).toEuclideanLin x⟫_ℝ = d 0 * x 0 ^ 2 + d 1 * x 1 ^ 2 := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  ring

private lemma inner_swap_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]).toEuclideanLin x⟫_ℝ = 2 * x 0 * x 1 := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma inner_diagonal_fin_three (d : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, (Matrix.diagonal d).toEuclideanLin x⟫_ℝ =
      d 0 * x 0 ^ 2 + d 1 * x 1 ^ 2 + d 2 * x 2 ^ 2 := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec_diagonal, Fin.sum_univ_three]
  ring

/-- **Concrete `Fin 2` generalized Rayleigh quotient + quadratic sum witness**: for
`B = diagonal ![1, 3]`, `D = Matrix.of ![![0, 1], ![1, 0]]`, and `W = 1`, the generalized Rayleigh
quotient ranges over `[1, 3]`, strong SDP exactness holds at `μ = 2`, and both the univariate
pencil maximum over `μ ∈ [1, 3]` and the spherical maximum of `rayleighQuotientSum B D W` equal
`2 + √2`. -/
theorem rayleighQuotientSum_fin_two_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let s : ℝ := Real.sqrt 2
    let xOpt : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (![Real.sqrt ((s - 1) / (2 * s)), Real.sqrt ((s + 1) / (2 * s))] : Fin 2 → ℝ)
    B.IsSymm ∧ D.IsSymm ∧ W.PosDef ∧
      ‖xOpt‖ = 1 ∧
      rayleighQuotientSum B D W xOpt = 2 + s ∧
      sdpPencilMax B D W 2 = univariatePencilMax B D W 2 ∧
      sSup {univariatePencilMax B D W μ | μ ∈ Set.Icc (1 : ℝ) 3} = 2 + s ∧
      sSup {rayleighQuotientSum B D W x |
        (x : EuclideanSpace ℝ (Fin 2)) (_ : ‖x‖ = 1)} = 2 + s := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  set W : Matrix (Fin 2) (Fin 2) ℝ := 1
  set s : ℝ := Real.sqrt 2
  set a₀ : ℝ := Real.sqrt ((s - 1) / (2 * s))
  set a₁ : ℝ := Real.sqrt ((s + 1) / (2 * s))
  set xOpt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![a₀, a₁] : Fin 2 → ℝ)
  have hB : B.IsSymm := Matrix.isSymm_diagonal _
  have hD : D.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hW : W.PosDef := Matrix.PosDef.one
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_gt_one : 1 < s := by nlinarith
  have ha₀_sq : a₀ ^ 2 = (s - 1) / (2 * s) := Real.sq_sqrt (by positivity)
  have ha₁_sq : a₁ ^ 2 = (s + 1) / (2 * s) := Real.sq_sqrt (by positivity)
  have ha_sum : a₀ ^ 2 + a₁ ^ 2 = 1 := by
    rw [ha₀_sq, ha₁_sq]; field_simp [hs_pos.ne']; ring
  have hx_norm_sq : ‖xOpt‖ ^ 2 = 1 := by rw [norm_toLp_fin_two_eq, ha_sum]
  have hx_norm : ‖xOpt‖ = 1 := by
    calc ‖xOpt‖ = Real.sqrt (‖xOpt‖ ^ 2) := (Real.sqrt_sq (norm_nonneg xOpt)).symm
      _ = 1 := by rw [hx_norm_sq, Real.sqrt_one]
  have ha_prod : a₀ * a₁ = 1 / (2 * s) := by
    have hprod_sq : (a₀ * a₁) ^ 2 = (1 / (2 * s)) ^ 2 := by
      rw [mul_pow, ha₀_sq, ha₁_sq]; field_simp [hs_pos.ne']; linarith [hs_sq]
    have hnn1 : 0 ≤ a₀ * a₁ := by positivity
    have hnn2 : 0 ≤ 1 / (2 * s) := by positivity
    nlinarith
  have hW_eval (x : EuclideanSpace ℝ (Fin 2)) (hx : ‖x‖ = 1) :
      ⟪x, W.toEuclideanLin x⟫_ℝ = 1 := by
    rw [show W = 1 from rfl, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, hx, one_pow]
  have hB_eval (x : EuclideanSpace ℝ (Fin 2)) :
      ⟪x, B.toEuclideanLin x⟫_ℝ = x 0 ^ 2 + 3 * x 1 ^ 2 := by
    rw [show B = Matrix.diagonal ![1, 3] from rfl, inner_diagonal_fin_two]; simp
  have hray_eval (x : EuclideanSpace ℝ (Fin 2)) (hx : ‖x‖ = 1) :
      rayleighQuotientSum B D W x = x 0 ^ 2 + 3 * x 1 ^ 2 + 2 * x 0 * x 1 := by
    rw [rayleighQuotientSum_def, hW_eval x hx, div_one, hB_eval x,
      show D = Matrix.of ![![(0 : ℝ), 1], ![1, 0]] from rfl, inner_swap_fin_two]
  have hx_opt_val : rayleighQuotientSum B D W xOpt = 2 + s := by
    rw [hray_eval xOpt hx_norm]
    have hx0 : xOpt 0 = a₀ := rfl
    have hx1 : xOpt 1 = a₁ := rfl
    rw [hx0, hx1, ha₀_sq, ha₁_sq, show 2 * a₀ * a₁ = 2 * (a₀ * a₁) by ring, ha_prod]
    field_simp [hs_pos.ne']; linarith [hs_sq]
  have hray_le (x : EuclideanSpace ℝ (Fin 2)) (hx : ‖x‖ = 1) :
      rayleighQuotientSum B D W x ≤ 2 + s := by
    rw [hray_eval x hx]
    have hsq := norm_sq_fin_two_of_norm_eq_one hx
    have hdiff : (1 + s) * (2 + s - (x 0 ^ 2 + 3 * x 1 ^ 2 + 2 * x 0 * x 1)) =
        ((1 + s) * x 0 - x 1) ^ 2 := by
      calc (1 + s) * (2 + s - (x 0 ^ 2 + 3 * x 1 ^ 2 + 2 * x 0 * x 1))
          = (1 + s) * ((2 + s) * (x 0 ^ 2 + x 1 ^ 2) -
              (x 0 ^ 2 + 3 * x 1 ^ 2 + 2 * x 0 * x 1)) := by rw [hsq, mul_one]
        _ = (1 + s) ^ 2 * x 0 ^ 2 - 2 * (1 + s) * x 0 * x 1 + (s ^ 2 - 1) * x 1 ^ 2 := by ring
        _ = (1 + s) ^ 2 * x 0 ^ 2 - 2 * (1 + s) * x 0 * x 1 + x 1 ^ 2 := by rw [hs_sq]; ring
        _ = ((1 + s) * x 0 - x 1) ^ 2 := by ring
    have hmul_nn : 0 ≤ (1 + s) * (2 + s - (x 0 ^ 2 + 3 * x 1 ^ 2 + 2 * x 0 * x 1)) := by
      rw [hdiff]; exact sq_nonneg _
    have hsub_nn : 0 ≤ 2 + s - (x 0 ^ 2 + 3 * x 1 ^ 2 + 2 * x 0 * x 1) :=
      nonneg_of_mul_nonneg_right hmul_nn (by linarith)
    linarith
  have hsSup_ray : sSup {rayleighQuotientSum B D W x |
      (x : EuclideanSpace ℝ (Fin 2)) (_ : ‖x‖ = 1)} = 2 + s :=
    le_antisymm
      (csSup_le ⟨2 + s, xOpt, hx_norm, hx_opt_val⟩ (fun _ ⟨x, hx, h⟩ ↦ h ▸ hray_le x hx))
      (le_csSup ⟨2 + s, fun _ ⟨x, hx, h⟩ ↦ h ▸ hray_le x hx⟩ ⟨xOpt, hx_norm, hx_opt_val⟩)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hgen_eval (x : EuclideanSpace ℝ (Fin 2)) (hx : ‖x‖ = 1) :
      ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ = x 0 ^ 2 + 3 * x 1 ^ 2 := by
    rw [hW_eval x hx, div_one, hB_eval x]
  have hmin : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 →
      (1 : ℝ) ≤ ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ := by
    intro x hx; rw [hgen_eval x hx]
    have hsq := norm_sq_fin_two_of_norm_eq_one hx
    nlinarith [sq_nonneg (x 1)]
  have hmax : IsGreatest
      {⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ |
        (x : EuclideanSpace ℝ (Fin 2)) (_ : ‖x‖ = 1)} 3 := by
    refine ⟨⟨e₁, he₁, by rw [hgen_eval e₁ he₁]; simp [e₁]⟩, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    rw [hgen_eval x hx]
    have hsq := norm_sq_fin_two_of_norm_eq_one hx
    nlinarith [sq_nonneg (x 0)]
  have hsdp_2 : sdpPencilMax B D W 2 = univariatePencilMax B D W 2 := by
    refine sdpPencilMax_eq_univariatePencilMax_of_posDef hB hD hW ⟨e₁, he₁, ?_⟩
    have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by simp [h0] at he₁
    refine (le_rayleigh_div_iff_inner_sub_nonneg hW he₁_ne 2).mp ?_
    rw [hgen_eval e₁ he₁]; simp [e₁]; norm_num
  have hsSup_uni :
      sSup {univariatePencilMax B D W μ | μ ∈ Set.Icc (1 : ℝ) 3} = 2 + s := by
    rw [sSup_univariatePencilMax_eq_sSup_rayleighQuotientSum hD hW hmin hmax, hsSup_ray]
  exact ⟨hB, hD, hW, hx_norm, hx_opt_val, hsdp_2, hsSup_uni, hsSup_ray⟩

/-- **Concrete `Fin 3` generalized Rayleigh quotient + quadratic sum witness**: for
`B = diagonal ![1, 2, 4]`, `D = diagonal ![3, 0, -1]`, and `W = diagonal ![1, 1, 2]`,
strong SDP exactness holds at `μ = 2` and the univariate pencil maximum over `μ ∈ [1, 2]` equals
the spherical maximum of `rayleighQuotientSum B D W`. -/
theorem rayleighQuotientSum_fin_three_witness :
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 4]
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 0, -1]
    let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 2]
    B.IsSymm ∧ D.IsSymm ∧ W.PosDef ∧
      sdpPencilMax B D W 2 = univariatePencilMax B D W 2 ∧
      sSup {univariatePencilMax B D W μ | μ ∈ Set.Icc (1 : ℝ) 2} =
        sSup {rayleighQuotientSum B D W x |
          (x : EuclideanSpace ℝ (Fin 3)) (_ : ‖x‖ = 1)} := by
  dsimp only
  set B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 4]
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 0, -1]
  set W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 2]
  have hB : B.IsSymm := Matrix.isSymm_diagonal _
  have hD : D.IsSymm := Matrix.isSymm_diagonal _
  have hW : W.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hB_eval (x : EuclideanSpace ℝ (Fin 3)) :
      ⟪x, B.toEuclideanLin x⟫_ℝ = x 0 ^ 2 + 2 * x 1 ^ 2 + 4 * x 2 ^ 2 := by
    rw [show B = Matrix.diagonal ![1, 2, 4] from rfl, inner_diagonal_fin_three]; simp
  have hW_eval (x : EuclideanSpace ℝ (Fin 3)) :
      ⟪x, W.toEuclideanLin x⟫_ℝ = x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 := by
    rw [show W = Matrix.diagonal ![1, 1, 2] from rfl, inner_diagonal_fin_three]; simp
  have hmin : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 →
      (1 : ℝ) ≤ ⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ := by
    intro x hx
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
    rw [le_div_iff₀ (inner_toEuclideanLin_pos_of_posDef hW hx_ne), one_mul, hB_eval x, hW_eval x]
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have hmax : IsGreatest
      {⟪x, B.toEuclideanLin x⟫_ℝ / ⟪x, W.toEuclideanLin x⟫_ℝ |
        (x : EuclideanSpace ℝ (Fin 3)) (_ : ‖x‖ = 1)} 2 := by
    refine ⟨⟨e₁, he₁, by rw [hB_eval e₁, hW_eval e₁]; simp [e₁]⟩, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
    rw [div_le_iff₀ (inner_toEuclideanLin_pos_of_posDef hW hx_ne), hB_eval x, hW_eval x]
    nlinarith [sq_nonneg (x 0)]
  have hsdp_2 : sdpPencilMax B D W 2 = univariatePencilMax B D W 2 := by
    refine sdpPencilMax_eq_univariatePencilMax_of_posDef hB hD hW ⟨e₁, he₁, ?_⟩
    have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by simp [h0] at he₁
    refine (le_rayleigh_div_iff_inner_sub_nonneg hW he₁_ne 2).mp ?_
    rw [hB_eval e₁, hW_eval e₁]; simp [e₁]
  exact ⟨hB, hD, hW, hsdp_2,
    sSup_univariatePencilMax_eq_sSup_rayleighQuotientSum hD hW hmin hmax⟩

end Witnesses

end Optimization

end

end
