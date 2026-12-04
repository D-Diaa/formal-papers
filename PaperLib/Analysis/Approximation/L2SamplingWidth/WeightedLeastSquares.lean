module

public import PaperLib.Analysis.Approximation.L2SamplingWidth.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import PaperLib.Probability.Concentration.LeverageScoreSampling
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Weighted Least Squares and Two-Block Importance Discretization

Given a finite orthonormal trial family `φ : Fin r₁ → Lp 𝕜 2 μ` (`RCLike 𝕜`) with pointwise
functions `φ_fn : Fin r₁ → D → 𝕜`, weighted least-squares (WLS) reconstruction on sample nodes
`x : Fin k → D` with nonnegative weights `lam : Fin k → ℝ` turns any positive lower frame bound on
the empirical trial Gram matrix into an explicit linear recovery rule in `Lp 𝕜 2 μ` (and hence an
upper bound on `MeasureTheory.linearSamplingWidth`). On arbitrary measurable spaces `(D, μ)` without
assuming `σ`-finiteness, combining a three-component importance density with two-sided Matrix
Chernoff concentration on a product probability space produces finite node sets simultaneously
controlling a rank-`r₁` trial Gram matrix from below (`3 / 4`) and a `(d₂ + 1)`-dimensional
aliasing-plus-envelope block from above (`5 / 4`). All results are proved under standard Lean
axioms.

## Main declarations

* `MeasureTheory.exists_weightedLeastSquares_lp_recovery`: abstract weighted least-squares recovery
  in `Lp 𝕜 2 μ` decomposing squared `L_2(μ)` error into best trial-subspace approximation error plus
  `c₁⁻¹` times the `lam`-weighted squared aliasing residual at the sample nodes.
* `MeasureTheory.exists_weightedLeastSquares_functionSpaceL2_recovery`,
  `MeasureTheory.linearSamplingWidth_le_of_weightedLeastSquares`: specialization to
  `FunctionSpaceL2 𝕜 F D μ` and resulting bound on `linearSamplingWidth 𝕜 F D μ k`.
* `MeasureTheory.exists_threeComponent_importanceDensity`: construction of the normalized
  three-component importance density `ρ = ρ₀ / Z` (`1 ≤ Z ≤ 3`) and probability measure
  `μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))` without `[SigmaFinite μ]`.
* `MeasureTheory.exists_twoBlock_matrixChernoff_discretization`: continuous-to-finite two-block
  Matrix Chernoff discretization yielding support-regular sample nodes with `(3 / 4)` lower and
  `(5 / 4)` upper spectral frame bounds and `3 * M_bud / N` per-node Euclidean budgets.
* `MeasureTheory.exists_weightedLeastSquares_euclideanSpace_exact`,
  `MeasureTheory.exists_twoBlock_discretization_euclideanSpace`: exact zero-residual WLS recovery
  and concrete two-block discretization witnesses on `EuclideanSpace 𝕜 (Fin d)` over
  `(Fin d, Measure.count)`.
-/

public section

open Filter ProbabilityTheory
open scoped ComplexOrder ENNReal NNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace MeasureTheory

/-! ### 1. Weighted Least-Squares Recovery in `Lp 𝕜 2 μ` and `FunctionSpaceL2` -/

section WeightedLeastSquares

private lemma orth_proj_sub_alias_norm_sq {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {r₁ : ℕ} {φ : Fin r₁ → E}
    (hφ : Orthonormal 𝕜 φ) (g : E) (q : Fin r₁ → 𝕜) :
    ‖(g - ∑ a : Fin r₁, ⟪φ a, g⟫_𝕜 • φ a) - ∑ a : Fin r₁, q a • φ a‖ ^ 2 =
      ‖g - ∑ a : Fin r₁, ⟪φ a, g⟫_𝕜 • φ a‖ ^ 2 + ∑ a : Fin r₁, ‖q a‖ ^ 2 := by
  set r_proj : E := g - ∑ a : Fin r₁, ⟪φ a, g⟫_𝕜 • φ a
  set e_alias : E := ∑ a : Fin r₁, q a • φ a
  have h_orth_b : ∀ b : Fin r₁, ⟪φ b, r_proj⟫_𝕜 = 0 := fun b ↦ by
    simp only [r_proj, inner_sub_right, inner_sum, inner_smul_right, orthonormal_iff_ite.mp hφ]
    simp
  have h_inner_zero : ⟪r_proj, e_alias⟫_𝕜 = 0 := by
    simp only [e_alias, inner_sum]
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [inner_smul_right, ← inner_conj_symm, h_orth_b b, map_zero, mul_zero]
  have h_pyth : ‖r_proj - e_alias‖ ^ 2 = ‖r_proj‖ ^ 2 + ‖e_alias‖ ^ 2 := by
    have h1 := @norm_sub_sq 𝕜 E _ _ _ r_proj e_alias
    rw [h_inner_zero, map_zero, mul_zero, sub_zero] at h1
    exact h1
  have h_parseval : ‖e_alias‖ ^ 2 = ∑ a : Fin r₁, ‖q a‖ ^ 2 := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) e_alias
    dsimp only [e_alias] at h1
    rw [sum_inner] at h1
    simp only [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hφ, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    have h2 : (∑ x : Fin r₁, q x * (starRingEnd 𝕜) (q x)) =
        ((∑ a : Fin r₁, ‖q a‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [RCLike.mul_conj, RCLike.ofReal_pow]
    rw [h2, ← RCLike.ofReal_pow] at h1
    exact RCLike.ofReal_injective h1.symm
  rw [h_pyth, h_parseval]

private lemma star_dotProduct_conjTranspose_mul_self {𝕜 : Type*} [RCLike 𝕜] {k r₁ : ℕ}
    (M : Matrix (Fin k) (Fin r₁) 𝕜) (z : Fin r₁ → 𝕜) :
    star z ⬝ᵥ (Mᴴ * M) *ᵥ z = ((∑ s : Fin k, ‖(M *ᵥ z) s‖ ^ 2 : ℝ) : 𝕜) := by
  calc star z ⬝ᵥ (Mᴴ * M) *ᵥ z
      = star z ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ z)) := by rw [Matrix.mulVec_mulVec]
    _ = star (M *ᵥ z) ⬝ᵥ (M *ᵥ z) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    _ = ((∑ s : Fin k, ‖(M *ᵥ z) s‖ ^ 2 : ℝ) : 𝕜) := by
        simp only [dotProduct, Pi.star_apply, RCLike.ofReal_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]

private lemma posDef_gram_of_lower_bound {𝕜 : Type*} [RCLike 𝕜] {k r₁ : ℕ}
    (M : Matrix (Fin k) (Fin r₁) 𝕜) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hframe : ∀ z : Fin r₁ → 𝕜, c₁ * ∑ a : Fin r₁, ‖z a‖ ^ 2 ≤ ∑ s : Fin k, ‖(M *ᵥ z) s‖ ^ 2) :
    (Mᴴ * M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_conjTranspose_mul_self M)
    fun z hz ↦ ?_
  have hz_exists : ∃ a : Fin r₁, z a ≠ 0 := by
    by_contra! hall
    exact hz (funext hall)
  obtain ⟨a₀, ha₀⟩ := hz_exists
  have hz_pos : 0 < ∑ a : Fin r₁, ‖z a‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr ha₀))
      (Finset.single_le_sum (fun a _ ↦ sq_nonneg ‖z a‖) (Finset.mem_univ a₀))
  have hMq_pos : 0 < ∑ s : Fin k, ‖(M *ᵥ z) s‖ ^ 2 := (mul_pos hc₁ hz_pos).trans_le (hframe z)
  rw [star_dotProduct_conjTranspose_mul_self, RCLike.pos_iff]
  exact ⟨by simpa using hMq_pos, by simp⟩

private lemma sum_norm_mulVec_sq_le_of_gram_eq {𝕜 : Type*} [RCLike 𝕜] {k r₁ : ℕ}
    (M : Matrix (Fin k) (Fin r₁) 𝕜) (q : Fin r₁ → 𝕜) (w : Fin k → 𝕜)
    (hGq : (Mᴴ * M) *ᵥ q = Mᴴ *ᵥ w) :
    ∑ s : Fin k, ‖(M *ᵥ q) s‖ ^ 2 ≤ ∑ s : Fin k, ‖w s‖ ^ 2 := by
  set S : ℝ := ∑ s : Fin k, ‖(M *ᵥ q) s‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun s _ ↦ sq_nonneg _
  have h_id : ((S : ℝ) : 𝕜) = star (M *ᵥ q) ⬝ᵥ w := by
    calc ((S : ℝ) : 𝕜)
        = star q ⬝ᵥ (Mᴴ * M) *ᵥ q := (star_dotProduct_conjTranspose_mul_self M q).symm
      _ = star q ⬝ᵥ (Mᴴ *ᵥ w) := by rw [hGq]
      _ = star (M *ᵥ q) ⬝ᵥ w := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  have h_le_sum : S ≤ ∑ s : Fin k, ‖(M *ᵥ q) s‖ * ‖w s‖ := by
    have hnorm : S = ‖((S : ℝ) : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg hS_nn]
    rw [hnorm, h_id]
    exact (norm_sum_le Finset.univ fun s ↦ star ((M *ᵥ q) s) * w s).trans_eq
      (Finset.sum_congr rfl fun s _ ↦ by rw [norm_mul, norm_star])
  have h_sq : S ^ 2 ≤ S * ∑ s : Fin k, ‖w s‖ ^ 2 :=
    (pow_le_pow_left₀ hS_nn h_le_sum 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s ↦ ‖(M *ᵥ q) s‖) (fun s ↦ ‖w s‖))
  rcases eq_or_lt_of_le hS_nn with h0 | hpos
  · rw [← h0]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · nlinarith

/-- **Weighted least-squares recovery in `Lp 𝕜 2 μ`**: given an orthonormal family
`φ : Fin r₁ → Lp 𝕜 2 μ` (`RCLike 𝕜`), arbitrary pointwise functions `φ_fn : Fin r₁ → D → 𝕜`, sample
nodes `x : Fin k → D`, and nonnegative weights `lam : Fin k → ℝ` satisfying a lower frame bound with
constant `c₁ > 0`, there exist reconstruction elements `ψ_rec : Fin k → Lp 𝕜 2 μ` whose squared
`L_2(μ)` error on any `g : Lp 𝕜 2 μ` and sample vector `y : Fin k → 𝕜` is bounded by the squared
best-approximation error on `span {φ_a}` plus `c₁⁻¹` times the `lam`-weighted squared aliasing
residual. -/
theorem exists_weightedLeastSquares_lp_recovery {𝕜 : Type*} {D : Type*} [RCLike 𝕜]
    [MeasurableSpace D] {μ : Measure D} {r₁ k : ℕ} {φ : Fin r₁ → Lp 𝕜 2 μ}
    (hφ : Orthonormal 𝕜 φ) (φ_fn : Fin r₁ → D → 𝕜) (x : Fin k → D)
    {lam : Fin k → ℝ} (hlam : ∀ s, 0 ≤ lam s) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hframe : ∀ z : Fin r₁ → 𝕜,
      c₁ * ∑ a : Fin r₁, ‖z a‖ ^ 2 ≤
        ∑ s : Fin k, lam s * ‖∑ a : Fin r₁, z a * φ_fn a (x s)‖ ^ 2) :
    ∃ ψ_rec : Fin k → Lp 𝕜 2 μ, ∀ (g : Lp 𝕜 2 μ) (y : Fin k → 𝕜),
      ‖g - ∑ s : Fin k, y s • ψ_rec s‖ ^ 2 ≤
        ‖g - ∑ a : Fin r₁, ⟪φ a, g⟫_𝕜 • φ a‖ ^ 2 +
          c₁⁻¹ * ∑ s : Fin k, lam s * ‖y s - ∑ a : Fin r₁, ⟪φ a, g⟫_𝕜 * φ_fn a (x s)‖ ^ 2 := by
  let M : Matrix (Fin k) (Fin r₁) 𝕜 :=
    Matrix.of fun s a ↦ ((Real.sqrt (lam s) : ℝ) : 𝕜) * φ_fn a (x s)
  have hMz_apply : ∀ (z : Fin r₁ → 𝕜) (s : Fin k),
      (M *ᵥ z) s = ((Real.sqrt (lam s) : ℝ) : 𝕜) * ∑ a : Fin r₁, z a * φ_fn a (x s) := by
    intro z s
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hMz_norm_sq : ∀ z : Fin r₁ → 𝕜,
      ∑ s : Fin k, ‖(M *ᵥ z) s‖ ^ 2 =
        ∑ s : Fin k, lam s * ‖∑ a : Fin r₁, z a * φ_fn a (x s)‖ ^ 2 := fun z ↦
    Finset.sum_congr rfl fun s _ ↦ by
      rw [hMz_apply, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs, Real.sq_sqrt (hlam s)]
  have hframe_M : ∀ z : Fin r₁ → 𝕜,
      c₁ * ∑ a : Fin r₁, ‖z a‖ ^ 2 ≤ ∑ s : Fin k, ‖(M *ᵥ z) s‖ ^ 2 :=
    fun z ↦ (hframe z).trans_eq (hMz_norm_sq z).symm
  set G : Matrix (Fin r₁) (Fin r₁) 𝕜 := Mᴴ * M
  have hG_det : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (posDef_gram_of_lower_bound M hc₁ hframe_M).isUnit
  let A : Matrix (Fin r₁) (Fin k) 𝕜 := G⁻¹ * Mᴴ
  have hAM : A * M = 1 := by
    change G⁻¹ * Mᴴ * M = 1
    rw [Matrix.mul_assoc, show Mᴴ * M = G from rfl, Matrix.nonsing_inv_mul G hG_det]
  let ψ_rec : Fin k → Lp 𝕜 2 μ :=
    fun s ↦ ∑ a : Fin r₁, (A a s * ((Real.sqrt (lam s) : ℝ) : 𝕜)) • φ a
  refine ⟨ψ_rec, fun g y ↦ ?_⟩
  let u : Fin r₁ → 𝕜 := fun a ↦ ⟪φ a, g⟫_𝕜
  let w_tilde : Fin k → 𝕜 :=
    fun s ↦ ((Real.sqrt (lam s) : ℝ) : 𝕜) * (y s - ∑ a : Fin r₁, u a * φ_fn a (x s))
  let q : Fin r₁ → 𝕜 := A *ᵥ w_tilde
  have hy_decomp : ∀ s : Fin k,
      ((Real.sqrt (lam s) : ℝ) : 𝕜) * y s = (M *ᵥ u) s + w_tilde s := fun s ↦ by
    simp only [hMz_apply, w_tilde]; ring
  have h_rec_eq : ∑ s : Fin k, y s • ψ_rec s =
      (∑ a : Fin r₁, u a • φ a) + ∑ a : Fin r₁, q a • φ a := by
    calc ∑ s : Fin k, y s • ψ_rec s
        = ∑ s : Fin k, ∑ a : Fin r₁,
            (A a s * (((Real.sqrt (lam s) : ℝ) : 𝕜) * y s)) • φ a :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_smul]; congr 1; ring
      _ = ∑ a : Fin r₁,
            (∑ s : Fin k, A a s * (((Real.sqrt (lam s) : ℝ) : 𝕜) * y s)) • φ a := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_smul.symm
      _ = ∑ a : Fin r₁, (A *ᵥ (M *ᵥ u + w_tilde)) a • φ a :=
          Finset.sum_congr rfl fun a _ ↦ by
            congr 1; simp only [Matrix.mulVec, dotProduct, Pi.add_apply, hy_decomp]
      _ = (∑ a : Fin r₁, u a • φ a) + ∑ a : Fin r₁, q a • φ a := by
          have hAw : A *ᵥ (M *ᵥ u + w_tilde) = u + q := by
            rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hAM, Matrix.one_mulVec]
          simp only [hAw, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have h_pyth : ‖g - ∑ s : Fin k, y s • ψ_rec s‖ ^ 2 =
      ‖g - ∑ a : Fin r₁, u a • φ a‖ ^ 2 + ∑ a : Fin r₁, ‖q a‖ ^ 2 := by
    rw [h_rec_eq, sub_add_eq_sub_sub]
    exact orth_proj_sub_alias_norm_sq hφ g q
  have hGq : G *ᵥ q = Mᴴ *ᵥ w_tilde := by
    change G *ᵥ ((G⁻¹ * Mᴴ) *ᵥ w_tilde) = Mᴴ *ᵥ w_tilde
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG_det, Matrix.one_mul]
  have hw_norm : ∑ s : Fin k, ‖w_tilde s‖ ^ 2 =
      ∑ s : Fin k, lam s * ‖y s - ∑ a : Fin r₁, u a * φ_fn a (x s)‖ ^ 2 :=
    Finset.sum_congr rfl fun s _ ↦ by
      simp only [w_tilde, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs, Real.sq_sqrt (hlam s)]
  have hq_le_w : c₁ * ∑ a : Fin r₁, ‖q a‖ ^ 2 ≤ ∑ s : Fin k, ‖w_tilde s‖ ^ 2 :=
    (hframe_M q).trans (sum_norm_mulVec_sq_le_of_gram_eq M q w_tilde hGq)
  have hq_bound : ∑ a : Fin r₁, ‖q a‖ ^ 2 ≤
      c₁⁻¹ * ∑ s : Fin k, lam s * ‖y s - ∑ a : Fin r₁, u a * φ_fn a (x s)‖ ^ 2 := by
    rw [← hw_norm]
    calc ∑ a : Fin r₁, ‖q a‖ ^ 2
        = c₁⁻¹ * (c₁ * ∑ a : Fin r₁, ‖q a‖ ^ 2) := by rw [inv_mul_cancel_left₀ hc₁.ne']
      _ ≤ c₁⁻¹ * ∑ s : Fin k, ‖w_tilde s‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hq_le_w (inv_nonneg.mpr hc₁.le)
  linarith

/-- **Weighted least-squares recovery for `FunctionSpaceL2`**: specializing
`exists_weightedLeastSquares_lp_recovery` to `g = toLpCLM f` and point evaluations
`y s = coeCLM f (x s)` yields a linear sampling reconstruction rule on `F`. -/
theorem exists_weightedLeastSquares_functionSpaceL2_recovery {𝕜 : Type*} {F : Type*} {D : Type*}
    [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace D] {μ : Measure D}
    [FunctionSpaceL2 𝕜 F D μ] {r₁ k : ℕ} {φ : Fin r₁ → Lp 𝕜 2 μ}
    (hφ : Orthonormal 𝕜 φ) (φ_fn : Fin r₁ → D → 𝕜) (x : Fin k → D)
    {lam : Fin k → ℝ} (hlam : ∀ s, 0 ≤ lam s) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hframe : ∀ z : Fin r₁ → 𝕜,
      c₁ * ∑ a : Fin r₁, ‖z a‖ ^ 2 ≤
        ∑ s : Fin k, lam s * ‖∑ a : Fin r₁, z a * φ_fn a (x s)‖ ^ 2) :
    ∃ ψ_rec : Fin k → Lp 𝕜 2 μ, ∀ f : F,
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f -
          ∑ s : Fin k,
            FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x s) • ψ_rec s‖ ^ 2 ≤
        ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f -
            ∑ a : Fin r₁,
              ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f⟫_𝕜 • φ a‖ ^ 2 +
          c₁⁻¹ * ∑ s : Fin k, lam s *
            ‖FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x s) -
              ∑ a : Fin r₁,
                ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f⟫_𝕜 *
                  φ_fn a (x s)‖ ^ 2 := by
  obtain ⟨ψ_rec, hψ⟩ := exists_weightedLeastSquares_lp_recovery hφ φ_fn x hlam hc₁ hframe
  exact ⟨ψ_rec, fun f ↦ hψ (FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f)
    (fun s ↦ FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x s))⟩

/-- **Linear sampling width bound via weighted least squares**: if the weighted least-squares
right-hand side is bounded by `c ^ 2` (`0 ≤ c`) for every `f : F` in the closed unit ball, then
`linearSamplingWidth 𝕜 F D μ k ≤ c`. -/
theorem linearSamplingWidth_le_of_weightedLeastSquares {𝕜 : Type*} {F : Type*} {D : Type*}
    [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace D] {μ : Measure D}
    [FunctionSpaceL2 𝕜 F D μ] {r₁ k : ℕ} {φ : Fin r₁ → Lp 𝕜 2 μ}
    (hφ : Orthonormal 𝕜 φ) (φ_fn : Fin r₁ → D → 𝕜) (x : Fin k → D)
    {lam : Fin k → ℝ} (hlam : ∀ s, 0 ≤ lam s) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hframe : ∀ z : Fin r₁ → 𝕜,
      c₁ * ∑ a : Fin r₁, ‖z a‖ ^ 2 ≤
        ∑ s : Fin k, lam s * ‖∑ a : Fin r₁, z a * φ_fn a (x s)‖ ^ 2)
    {c : ℝ} (hc : 0 ≤ c)
    (herr : ∀ f : F, ‖f‖ ≤ 1 →
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f -
          ∑ a : Fin r₁,
            ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f⟫_𝕜 • φ a‖ ^ 2 +
        c₁⁻¹ * ∑ s : Fin k, lam s *
          ‖FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x s) -
            ∑ a : Fin r₁,
              ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f⟫_𝕜 *
                φ_fn a (x s)‖ ^ 2 ≤ c ^ 2) :
    linearSamplingWidth 𝕜 F D μ k ≤ c := by
  obtain ⟨ψ_rec, hψ⟩ :=
    exists_weightedLeastSquares_functionSpaceL2_recovery (F := F) hφ φ_fn x hlam hc₁ hframe
  refine linearSamplingWidth_le_of_forall x ψ_rec hc fun f hf ↦ ?_
  have hsq := (hψ f).trans (herr f hf)
  nlinarith [norm_nonneg (FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f -
    ∑ s : Fin k, FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x s) • ψ_rec s)]

end WeightedLeastSquares

/-! ### 2. Three-Component Importance Density Without `σ`-Finiteness -/

section ImportanceDensity

private lemma integrable_star_mul_of_ae {𝕜 : Type*} {D : Type*} [RCLike 𝕜] [MeasurableSpace D]
    {μ : Measure D} {f g : Lp 𝕜 2 μ} {f_fn g_fn : D → 𝕜}
    (hf : (f : D → 𝕜) =ᵐ[μ] f_fn) (hg : (g : D → 𝕜) =ᵐ[μ] g_fn) :
    Integrable (fun x : D ↦ star (f_fn x) * g_fn x) μ :=
  (L2.integrable_inner f g).congr <| hf.and hg |>.mono fun _ ⟨hfx, hgx⟩ ↦ by
    simp only [RCLike.inner_apply, RCLike.star_def, hfx, hgx, mul_comm]

private lemma integral_star_mul_of_ae {𝕜 : Type*} {D : Type*} [RCLike 𝕜] [MeasurableSpace D]
    {μ : Measure D} {f g : Lp 𝕜 2 μ} {f_fn g_fn : D → 𝕜}
    (hf : (f : D → 𝕜) =ᵐ[μ] f_fn) (hg : (g : D → 𝕜) =ᵐ[μ] g_fn) :
    ∫ x : D, star (f_fn x) * g_fn x ∂μ = ⟪f, g⟫_𝕜 := by
  rw [L2.inner_def]
  exact integral_congr_ae <| hf.and hg |>.mono fun _ ⟨hfx, hgx⟩ ↦ by
    simp only [RCLike.inner_apply, RCLike.star_def, hfx, hgx, mul_comm]

private lemma integrable_norm_sq_of_ae {𝕜 : Type*} {D : Type*} [RCLike 𝕜] [MeasurableSpace D]
    {μ : Measure D} {f : Lp 𝕜 2 μ} {f_fn : D → 𝕜} (hf : (f : D → 𝕜) =ᵐ[μ] f_fn) :
    Integrable (fun x : D ↦ ‖f_fn x‖ ^ 2) μ :=
  (RCLike.reCLM.integrable_comp (integrable_star_mul_of_ae hf hf)).congr <|
    Eventually.of_forall fun _ ↦ by
      simp only [RCLike.reCLM_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
        RCLike.ofReal_re]

private lemma integral_norm_sq_of_ae {𝕜 : Type*} {D : Type*} [RCLike 𝕜] [MeasurableSpace D]
    {μ : Measure D} {f : Lp 𝕜 2 μ} {f_fn : D → 𝕜} (hf : (f : D → 𝕜) =ᵐ[μ] f_fn) :
    ∫ x : D, ‖f_fn x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have h1 : (fun x : D ↦ ‖f_fn x‖ ^ 2) =
      fun x : D ↦ RCLike.reCLM (star (f_fn x) * f_fn x) := funext fun _ ↦ by
    simp only [RCLike.reCLM_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  rw [h1, RCLike.reCLM.integral_comp_comm (integrable_star_mul_of_ae hf hf),
    integral_star_mul_of_ae hf hf, RCLike.reCLM_apply, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- **Three-component importance density on arbitrary measurable spaces**: without assuming
`[SigmaFinite μ]`, for `1 ≤ r₁ ≤ M_bud`, orthonormal systems `φ` and `ψ` in `Lp 𝕜 2 μ` with
measurable `μ`-a.e. representatives `φ_fn` and `ψ_fn`, weights `γ : Fin d₂ → ℝ` satisfying
`∑ j, γ j ^ 2 ≤ M_bud`, and a measurable nonnegative `μ`-integrable envelope `η` with
`∫ x, η x ∂μ ≤ E_bound` (`E_bound > 0`), the unnormalized density `ρ₀` has integral `Z ∈ [1, 3]`,
and `ρ = ρ₀ / Z` defines a probability measure `ν = μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))`
assigning measure `0` to `{x | ρ x ≤ 0}` and to every `μ`-null measurable set. -/
theorem exists_threeComponent_importanceDensity {𝕜 : Type*} {D : Type*} [RCLike 𝕜]
    [MeasurableSpace D] {μ : Measure D} {r₁ d₂ M_bud : ℕ}
    (hr₁ : 1 ≤ r₁) (hM_bud : r₁ ≤ M_bud)
    {φ : Fin r₁ → Lp 𝕜 2 μ} {φ_fn : Fin r₁ → D → 𝕜}
    (hφ_orth : Orthonormal 𝕜 φ) (hφ_meas : ∀ a : Fin r₁, Measurable (φ_fn a))
    (hφ_ae : ∀ a : Fin r₁, (φ a : D → 𝕜) =ᵐ[μ] φ_fn a)
    {ψ : Fin d₂ → Lp 𝕜 2 μ} {ψ_fn : Fin d₂ → D → 𝕜}
    (hψ_orth : Orthonormal 𝕜 ψ) (hψ_meas : ∀ j : Fin d₂, Measurable (ψ_fn j))
    (hψ_ae : ∀ j : Fin d₂, (ψ j : D → 𝕜) =ᵐ[μ] ψ_fn j)
    {γ : Fin d₂ → ℝ} (hγ_sum : ∑ j : Fin d₂, γ j ^ 2 ≤ (M_bud : ℝ))
    {η : D → ℝ} {E_bound : ℝ} (hη_meas : Measurable η) (hη_nn : ∀ x : D, 0 ≤ η x)
    (hη_int : Integrable η μ) (hE_pos : 0 < E_bound) (hη_le : ∫ x : D, η x ∂μ ≤ E_bound) :
    let ρ₀ : D → ℝ := fun x ↦
      (r₁ : ℝ)⁻¹ * ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2 +
        (M_bud : ℝ)⁻¹ * ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2 +
        η x / E_bound
    ∃ (Z : ℝ) (ρ : D → ℝ),
      1 ≤ Z ∧ Z ≤ 3 ∧
      (∀ x : D, ρ x = ρ₀ x / Z) ∧
      (∀ x : D, ρ₀ x ≤ 3 * ρ x) ∧
      Measurable ρ ∧ (∀ x : D, 0 ≤ ρ x) ∧ Integrable ρ μ ∧ ∫ x : D, ρ x ∂μ = 1 ∧
      IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)) ∧
      (μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)) {x : D | ρ x ≤ 0} = 0 ∧
      (∀ E_bad : Set D, MeasurableSet E_bad → μ E_bad = 0 →
        (μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)) E_bad = 0) := by
  intro ρ₀
  have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast hr₁
  have hM_pos : (0 : ℝ) < (M_bud : ℝ) := by exact_mod_cast hr₁.trans hM_bud
  have hρ₀_meas : Measurable ρ₀ :=
    (((Finset.measurable_sum Finset.univ fun a _ ↦
      (hφ_meas a).norm.pow_const 2).const_mul (r₁ : ℝ)⁻¹).add
      ((Finset.measurable_sum Finset.univ fun j _ ↦
        ((hψ_meas j).norm.pow_const 2).const_mul (γ j ^ 2)).const_mul (M_bud : ℝ)⁻¹)).add
      (hη_meas.div_const E_bound)
  have hρ₀_nn : ∀ x : D, 0 ≤ ρ₀ x := fun x ↦
    add_nonneg
      (add_nonneg
        (mul_nonneg (inv_nonneg.mpr hr₁_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_nonneg (inv_nonneg.mpr hM_pos.le)
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg (γ j)) (sq_nonneg _))))
      (div_nonneg (hη_nn x) hE_pos.le)
  have hint_φ : Integrable (fun x : D ↦ (r₁ : ℝ)⁻¹ * ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun a _ ↦ integrable_norm_sq_of_ae (hφ_ae a)).const_mul _
  have hint_ψ : Integrable (fun x : D ↦
      (M_bud : ℝ)⁻¹ * ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_norm_sq_of_ae (hψ_ae j)).const_mul (γ j ^ 2)).const_mul _
  have hint_η : Integrable (fun x : D ↦ η x / E_bound) μ := hη_int.div_const E_bound
  have hρ₀_int : Integrable ρ₀ μ := (hint_φ.add hint_ψ).add hint_η
  set Z : ℝ := ∫ x : D, ρ₀ x ∂μ
  have h_int_φ_eq : ∫ x : D, (r₁ : ℝ)⁻¹ * ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2 ∂μ = 1 := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun a _ ↦
      integrable_norm_sq_of_ae (hφ_ae a)]
    have ha_one : ∀ a : Fin r₁, ∫ x : D, ‖φ_fn a x‖ ^ 2 ∂μ = 1 := fun a ↦ by
      rw [integral_norm_sq_of_ae (hφ_ae a), hφ_orth.1 a, one_pow]
    simp_rw [ha_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hr₁_pos.ne']
  have h_int_ψ_bounds :
      0 ≤ ∫ x : D, (M_bud : ℝ)⁻¹ * ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2 ∂μ ∧
      ∫ x : D, (M_bud : ℝ)⁻¹ * ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2 ∂μ ≤ 1 := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
      (integrable_norm_sq_of_ae (hψ_ae j)).const_mul (γ j ^ 2)]
    have hj_eq : ∀ j : Fin d₂, ∫ x : D, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2 ∂μ = γ j ^ 2 := fun j ↦ by
      rw [integral_const_mul, integral_norm_sq_of_ae (hψ_ae j), hψ_orth.1 j, one_pow, mul_one]
    simp_rw [hj_eq]
    refine ⟨mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun j _ ↦ sq_nonneg (γ j)),
      ?_⟩
    exact (mul_le_mul_of_nonneg_left hγ_sum (inv_nonneg.mpr hM_pos.le)).trans_eq
      (inv_mul_cancel₀ hM_pos.ne')
  have h_int_η_bounds : 0 ≤ ∫ x : D, η x / E_bound ∂μ ∧ ∫ x : D, η x / E_bound ∂μ ≤ 1 := by
    rw [integral_div]
    exact ⟨div_nonneg (integral_nonneg hη_nn) hE_pos.le, (div_le_one hE_pos).mpr hη_le⟩
  have hZ_split : Z =
      (∫ x : D, (r₁ : ℝ)⁻¹ * ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2 ∂μ) +
      (∫ x : D, (M_bud : ℝ)⁻¹ * ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2 ∂μ) +
      ∫ x : D, η x / E_bound ∂μ := by
    dsimp only [Z, ρ₀]
    exact (integral_add (hint_φ.add hint_ψ) hint_η).trans
      (congrArg (· + _) (integral_add hint_φ hint_ψ))
  have hZ_ge : 1 ≤ Z := by linarith [h_int_φ_eq, h_int_ψ_bounds.1, h_int_η_bounds.1]
  have hZ_le : Z ≤ 3 := by linarith [h_int_φ_eq, h_int_ψ_bounds.2, h_int_η_bounds.2]
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ_ge
  let ρ : D → ℝ := fun x ↦ ρ₀ x / Z
  have hρ_meas : Measurable ρ := hρ₀_meas.div_const Z
  have hρ_nn : ∀ x : D, 0 ≤ ρ x := fun x ↦ div_nonneg (hρ₀_nn x) hZ_pos.le
  have hρ_int : Integrable ρ μ := hρ₀_int.div_const Z
  have hρ_integral : ∫ x : D, ρ x ∂μ = 1 := by
    change ∫ x : D, ρ₀ x / Z ∂μ = 1
    rw [integral_div, show ∫ x : D, ρ₀ x ∂μ = Z from rfl, div_self hZ_pos.ne']
  have hρ₀_le : ∀ x : D, ρ₀ x ≤ 3 * ρ x := fun x ↦ by
    have hZρ : ρ₀ x = Z * ρ x := by simp only [ρ, mul_div_cancel₀ _ hZ_pos.ne']
    nlinarith [hρ_nn x]
  set ν : Measure D := μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int (Eventually.of_forall hρ_nn),
      hρ_integral, ENNReal.ofReal_one]⟩
  have hν_nonpos : ν {x : D | ρ x ≤ 0} = 0 := by
    have hmeas_set : MeasurableSet {x : D | ρ x ≤ 0} := measurableSet_le hρ_meas measurable_const
    rw [withDensity_apply _ hmeas_set,
      setLIntegral_congr_fun hmeas_set (fun _ hx ↦ ENNReal.ofReal_eq_zero.mpr hx), lintegral_zero]
  have hν_null : ∀ E_bad : Set D, MeasurableSet E_bad → μ E_bad = 0 → ν E_bad = 0 :=
    fun E_bad hE_meas hE_zero ↦ by
      rw [withDensity_apply _ hE_meas, Measure.restrict_eq_zero.mpr hE_zero, lintegral_zero_measure]
  exact ⟨Z, ρ, hZ_ge, hZ_le, fun _ ↦ rfl, hρ₀_le, hρ_meas, hρ_nn, hρ_int, hρ_integral, hν_prob,
    hν_nonpos, hν_null⟩

end ImportanceDensity

/-! ### 3. Continuous-to-Finite Two-Block Matrix Chernoff Discretization -/

section TwoBlockDiscretization

private lemma star_dotProduct_vecMulVec_self_star {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    (v z : d → 𝕜) :
    star z ⬝ᵥ Matrix.vecMulVec v (star v) *ᵥ z = ((‖star v ⬝ᵥ z‖ ^ 2 : ℝ) : 𝕜) := by
  have h1 : star z ⬝ᵥ Matrix.vecMulVec v (star v) *ᵥ z = star (star v ⬝ᵥ z) * (star v ⬝ᵥ z) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
      star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]

private lemma re_inner_sum_vecMulVec_eq {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {N : ℕ} (v : Fin N → d → 𝕜) (z : d → 𝕜) :
    RCLike.re ⟪WithLp.toLp 2 z,
      (∑ i : Fin N, Matrix.vecMulVec (v i) (star (v i))).toEuclideanLin (WithLp.toLp 2 z)⟫_𝕜 =
      ∑ i : Fin N, ‖star (v i) ⬝ᵥ z‖ ^ 2 := by
  set z_e : EuclideanSpace 𝕜 d := WithLp.toLp 2 z
  have hlin : (∑ i : Fin N, Matrix.vecMulVec (v i) (star (v i))).toEuclideanLin z_e =
      ∑ i : Fin N, (Matrix.vecMulVec (v i) (star (v i))).toEuclideanLin z_e := by
    simp [Matrix.toEuclideanLin, map_sum]
  rw [hlin, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h_in : ⟪z_e, (Matrix.vecMulVec (v i) (star (v i))).toEuclideanLin z_e⟫_𝕜 =
      star z ⬝ᵥ (Matrix.vecMulVec (v i) (star (v i)) *ᵥ z) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [h_in, star_dotProduct_vecMulVec_self_star, RCLike.ofReal_re]

private lemma posSemidef_vecMulVec_self_star {𝕜 d : Type*} [RCLike 𝕜] [Finite d] (v : d → 𝕜) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  let _ : Fintype d := Fintype.ofFinite d
  have hH : (Matrix.vecMulVec v (star v)).IsHermitian := by
    ext a b; simp [Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦ ?_
  rw [star_dotProduct_vecMulVec_self_star, RCLike.nonneg_iff]
  exact ⟨by rw [RCLike.ofReal_re]; exact sq_nonneg _, by simp⟩

private lemma vecMulVec_self_star_mem_Icc {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {v : d → 𝕜} {R : ℝ} (hv : ∑ a : d, ‖v a‖ ^ 2 ≤ R) :
    0 ≤ Matrix.vecMulVec v (star v) ∧ Matrix.vecMulVec v (star v) ≤ R • (1 : Matrix d d 𝕜) := by
  have hpsd := posSemidef_vecMulVec_self_star v
  refine ⟨Matrix.nonneg_iff_posSemidef.mpr hpsd, ?_⟩
  rw [Matrix.le_iff]
  have hH : (R • (1 : Matrix d d 𝕜) - Matrix.vecMulVec v (star v)).IsHermitian := by
    have hR1 : (R • (1 : Matrix d d 𝕜)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
    exact hR1.sub hpsd.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self z⟩
  have h1 : RCLike.re (star z ⬝ᵥ (1 : Matrix d d 𝕜) *ᵥ z) = ∑ a : d, ‖z a‖ ^ 2 := by
    simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have h2 : RCLike.re (star z ⬝ᵥ Matrix.vecMulVec v (star v) *ᵥ z) = ‖star v ⬝ᵥ z‖ ^ 2 := by
    rw [star_dotProduct_vecMulVec_self_star, RCLike.ofReal_re]
  have hcs : ‖star v ⬝ᵥ z‖ ^ 2 ≤ R * ∑ a : d, ‖z a‖ ^ 2 := by
    have hnorm : ‖star v ⬝ᵥ z‖ ≤ ∑ a : d, ‖v a‖ * ‖z a‖ :=
      (norm_sum_le Finset.univ fun a ↦ star (v a) * z a).trans_eq
        (Finset.sum_congr rfl fun a _ ↦ by rw [norm_mul, norm_star])
    exact ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ ‖v a‖) (fun a ↦ ‖z a‖))).trans
      (mul_le_mul_of_nonneg_right hv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, map_sub,
    RCLike.smul_re, h1, h2, sub_nonneg]
  exact hcs

private lemma matrix_eq_sum_single {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    (M : Matrix d d 𝕜) :
    M = ∑ a : d, ∑ b : d, M a b • Matrix.single a b (1 : 𝕜) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; split_ifs with h
      · exfalso; tauto
      · rfl
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with h
    · exfalso; tauto
    · rfl
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma measurable_and_aestronglyMeasurable_vecMulVec {𝕜 d D : Type*} [RCLike 𝕜]
    [Finite d] [MeasurableSpace D] (ν : Measure D) {v : D → d → 𝕜}
    (hv : ∀ a : d, Measurable (fun x : D ↦ v x a)) :
    Measurable (fun x : D ↦ Matrix.vecMulVec (v x) (star (v x))) ∧
      AEStronglyMeasurable (fun x : D ↦ Matrix.vecMulVec (v x) (star (v x))) ν := by
  classical
  cases nonempty_fintype d
  have hent : ∀ a b : d, Measurable (fun x : D ↦ v x a * star (v x b)) :=
    fun a b ↦ (hv a).mul (continuous_star.measurable.comp (hv b))
  refine ⟨measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ hent a b, ?_⟩
  have heq : (fun x : D ↦ Matrix.vecMulVec (v x) (star (v x))) =
      fun x : D ↦ ∑ a : d, ∑ b : d,
        (v x a * star (v x b)) • (Matrix.single a b (1 : 𝕜) : Matrix d d 𝕜) :=
    funext fun x ↦ matrix_eq_sum_single (Matrix.vecMulVec (v x) (star (v x)))
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
      (hent a b).aestronglyMeasurable.smul_const (Matrix.single a b (1 : 𝕜) : Matrix d d 𝕜)

private lemma integrable_and_integral_matrix_of_entries {𝕜 d Ω : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → Matrix d d 𝕜}
    (hint : ∀ a b : d, Integrable (fun ω ↦ F ω a b) μ) :
    Integrable F μ ∧ ∫ ω, F ω ∂μ = Matrix.of fun a b ↦ ∫ ω, F ω a b ∂μ := by
  have hF_eq : F = fun ω ↦ ∑ a : d, ∑ b : d, F ω a b • Matrix.single a b (1 : 𝕜) :=
    funext fun ω ↦ matrix_eq_sum_single (F ω)
  have hF_int : Integrable F μ := by
    rw [hF_eq]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hint a b).smul_const (Matrix.single a b (1 : 𝕜))
  refine ⟨hF_int, ?_⟩
  conv_lhs => rw [hF_eq]
  rw [integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ (hint a b).smul_const (Matrix.single a b (1 : 𝕜))]
  have h_inner : ∀ a : d,
      (∫ ω, ∑ b : d, F ω a b • Matrix.single a b (1 : 𝕜) ∂μ) =
        ∑ b : d, (∫ ω, F ω a b ∂μ) • Matrix.single a b (1 : 𝕜) := fun a ↦ by
    rw [integral_finsetSum Finset.univ fun b _ ↦ (hint a b).smul_const _]
    exact Finset.sum_congr rfl fun b _ ↦ integral_smul_const _ _
  simp_rw [h_inner]
  exact (matrix_eq_sum_single (Matrix.of fun a b ↦ ∫ ω, F ω a b ∂μ)).symm

private lemma integral_mono_loewner {𝕜 d Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    [MeasurableSpace Ω] {μ : Measure Ω} {F G : Ω → Matrix d d 𝕜}
    (hF : Integrable F μ) (hG : Integrable G μ) (hle : ∀ ω, F ω ≤ G ω) :
    ∫ ω, F ω ∂μ ≤ ∫ ω, G ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hG hF]
  have hpsd : ∀ ω, (G ω - F ω).PosSemidef := fun ω ↦ Matrix.le_iff.mp (hle ω)
  have hH : (∫ ω, (G ω - F ω) ∂μ).IsHermitian := by
    let T : Matrix d d 𝕜 →L[ℝ] Matrix d d 𝕜 :=
      { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add
        map_smul' := fun c M ↦ by simp [Matrix.conjTranspose_smul]
        cont := continuous_matrix fun i j ↦ continuous_star.comp (continuous_id.matrix_elem j i) }
    change T (∫ ω, (G ω - F ω) ∂μ) = ∫ ω, (G ω - F ω) ∂μ
    exact (T.integral_comp_comm (hG.sub hF)).symm.trans
      (integral_congr_ae (Eventually.of_forall fun ω ↦ (hpsd ω).isHermitian))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self v⟩
  let L : Matrix d d 𝕜 →L[ℝ] ℝ :=
    { toFun := fun M ↦ RCLike.re (star v ⬝ᵥ M *ᵥ v)
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul, RCLike.smul_re]
      cont := by fun_prop }
  change 0 ≤ L (∫ ω, (G - F) ω ∂μ)
  rw [(L.integral_comp_comm (hG.sub hF)).symm]
  exact integral_nonneg fun ω ↦ (hpsd ω).re_dotProduct_nonneg v

private lemma norm_le_of_zero_le_le_smul_one {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    [Nonempty d] {M : Matrix d d 𝕜} {R : ℝ} (h0 : 0 ≤ M)
    (hR : M ≤ R • (1 : Matrix d d 𝕜)) : ‖M‖ ≤ R := by
  have hpsd : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp h0
  rw [hpsd.l2_opNorm_eq_maxEigenvalue]
  obtain ⟨i₀, hi₀⟩ := hpsd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [← hi₀]
  have hv := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (hpsd.isHermitian.eigenvectorBasis i₀)
  rw [EuclideanSpace.inner_eq_star_dotProduct, hpsd.isHermitian.eigenvectorBasis.norm_eq_one i₀,
    dotProduct_comm] at hv
  have h1 : RCLike.re (star (hpsd.isHermitian.eigenvectorBasis i₀).ofLp ⬝ᵥ
      (hpsd.isHermitian.eigenvectorBasis i₀).ofLp) = 1 := by
    simpa only [one_pow, RCLike.ofReal_one, RCLike.one_re] using congrArg RCLike.re hv
  simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    hpsd.isHermitian.mulVec_eigenvectorBasis i₀, dotProduct_sub, dotProduct_smul, map_sub,
    RCLike.smul_re, h1, mul_one, sub_nonneg] using
    (Matrix.le_iff.mp hR).re_dotProduct_nonneg (hpsd.isHermitian.eigenvectorBasis i₀).ofLp

private lemma diag_loewner_le_smul_one {𝕜 d : Type*} [RCLike 𝕜] [Finite d] [DecidableEq d]
    {D_mat : Matrix d d 𝕜} {m : ℝ} (h_off : ∀ a b : d, a ≠ b → D_mat a b = 0)
    (h_diag : ∀ a : d, ∃ c : ℝ, D_mat a a = (c : 𝕜) ∧ c ≤ m) :
    D_mat ≤ m • (1 : Matrix d d 𝕜) := by
  let _ : Fintype d := Fintype.ofFinite d
  rw [Matrix.le_iff]
  have hDiff_H : (m • (1 : Matrix d d 𝕜) - D_mat).IsHermitian := by
    ext a b
    rcases eq_or_ne a b with rfl | hne
    · obtain ⟨c, hc, _⟩ := h_diag a
      simp [hc, RCLike.real_smul_eq_coe_mul]
    · simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hne, Matrix.one_apply_ne hne.symm, h_off a b hne,
        h_off b a hne.symm, smul_zero, sub_zero, star_zero]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hDiff_H fun z ↦
    RCLike.nonneg_iff.mpr ⟨?_, hDiff_H.im_star_dotProduct_mulVec_self z⟩
  have hquad : RCLike.re (star z ⬝ᵥ (m • (1 : Matrix d d 𝕜) - D_mat) *ᵥ z) =
      ∑ a : d, (m - RCLike.re (D_mat a a)) * ‖z a‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · obtain ⟨c, hc, _⟩ := h_diag a
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, hc,
        RCLike.real_smul_eq_coe_mul, mul_one, RCLike.ofReal_re]
      rw [show star (z a) * (((m : 𝕜) - (c : 𝕜)) * z a) =
          (((m - c : ℝ) : 𝕜)) * ((starRingEnd 𝕜) (z a) * z a) by
            rw [RCLike.star_def]; push_cast; ring,
        RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    · intro b _ hba
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hba.symm,
        h_off a b hba.symm, smul_zero, sub_zero, zero_mul]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hquad]
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ?_ (sq_nonneg _)
  obtain ⟨c, hc, hc_le⟩ := h_diag a
  rw [hc, RCLike.ofReal_re]; linarith

private lemma twoBlock_u_block_props {𝕜 D : Type*} [RCLike 𝕜] [MeasurableSpace D]
    {μ : Measure D} {r₁ M_bud N : ℕ} (hr₁ : 1 ≤ r₁) (hM_bud : r₁ ≤ M_bud) (hN_pos : 0 < N)
    {φ : Fin r₁ → Lp 𝕜 2 μ} {φ_fn : Fin r₁ → D → 𝕜}
    (hφ_orth : Orthonormal 𝕜 φ) (hφ_meas : ∀ a : Fin r₁, Measurable (φ_fn a))
    (hφ_ae : ∀ a : Fin r₁, (φ a : D → 𝕜) =ᵐ[μ] φ_fn a)
    {ρ : D → ℝ} (hρ_meas : Measurable ρ) (hρ_nn : ∀ x : D, 0 ≤ ρ x)
    (hφ_zero : ∀ {x : D}, ρ x = 0 → ∀ a : Fin r₁, φ_fn a x = 0)
    (hφ_bound : ∀ x : D, (r₁ : ℝ)⁻¹ * ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2 ≤ 3 * ρ x) :
    let s_N : D → ℝ := fun x ↦ Real.sqrt (((N : ℝ) * ρ x)⁻¹)
    let u_vec : D → Fin r₁ → 𝕜 := fun x a ↦ (s_N x : 𝕜) * star (φ_fn a x)
    let M₁ : D → Matrix (Fin r₁) (Fin r₁) 𝕜 := fun x ↦ Matrix.vecMulVec (u_vec x) (star (u_vec x))
    let ν : Measure D := μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)
    (∀ (x : D) (z₁ : Fin r₁ → 𝕜),
      ‖star (u_vec x) ⬝ᵥ z₁‖ ^ 2 = ((N : ℝ) * ρ x)⁻¹ * ‖∑ a : Fin r₁, z₁ a * φ_fn a x‖ ^ 2) ∧
    (∀ x : D, ∑ a : Fin r₁, ‖u_vec x a‖ ^ 2 ≤ (3 * M_bud : ℝ) / (N : ℝ)) ∧
    Measurable M₁ ∧ AEStronglyMeasurable M₁ ν ∧
    ∫ x : D, M₁ x ∂ν = ((N : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin r₁) (Fin r₁) 𝕜) := by
  intro s_N u_vec M₁ ν
  have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast hr₁
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hs_meas : Measurable s_N := ((hρ_meas.const_mul (N : ℝ)).inv).sqrt
  have hs_sq : ∀ x : D, s_N x ^ 2 = ((N : ℝ) * ρ x)⁻¹ := fun x ↦
    Real.sq_sqrt (inv_nonneg.mpr (mul_nonneg hN_pos_r.le (hρ_nn x)))
  have hstar_u : ∀ (x : D) (a : Fin r₁), star (u_vec x a) = (s_N x : 𝕜) * φ_fn a x := fun x a ↦ by
    dsimp only [u_vec]; rw [star_mul', star_star, RCLike.star_def, RCLike.conj_ofReal]
  have hu_quad : ∀ (x : D) (z₁ : Fin r₁ → 𝕜),
      ‖star (u_vec x) ⬝ᵥ z₁‖ ^ 2 =
        ((N : ℝ) * ρ x)⁻¹ * ‖∑ a : Fin r₁, z₁ a * φ_fn a x‖ ^ 2 := fun x z₁ ↦ by
    have hdot : star (u_vec x) ⬝ᵥ z₁ = (s_N x : 𝕜) * ∑ a : Fin r₁, z₁ a * φ_fn a x := by
      simp only [dotProduct, Pi.star_apply, hstar_u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdot, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs, hs_sq]
  have hu_budget : ∀ x : D, ∑ a : Fin r₁, ‖u_vec x a‖ ^ 2 ≤ (3 * M_bud : ℝ) / (N : ℝ) := fun x ↦ by
    have h_eq : ∑ a : Fin r₁, ‖u_vec x a‖ ^ 2 = s_N x ^ 2 * ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [u_vec, norm_mul, norm_star, RCLike.norm_ofReal, mul_pow, sq_abs]
    rw [h_eq, hs_sq]
    rcases eq_or_lt_of_le (hρ_nn x) with h0 | hpos
    · rw [← h0, mul_zero, inv_zero, zero_mul]
      exact div_nonneg (by positivity) hN_pos_r.le
    · have hr_le_M : (r₁ : ℝ) ≤ (M_bud : ℝ) := by exact_mod_cast hM_bud
      have hsum_le : ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2 ≤ (M_bud : ℝ) * (3 * ρ x) := by
        calc ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2
            = (r₁ : ℝ) * ((r₁ : ℝ)⁻¹ * ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2) := by
              rw [mul_inv_cancel_left₀ hr₁_pos.ne']
          _ ≤ (r₁ : ℝ) * (3 * ρ x) := mul_le_mul_of_nonneg_left (hφ_bound x) hr₁_pos.le
          _ ≤ (M_bud : ℝ) * (3 * ρ x) := mul_le_mul_of_nonneg_right hr_le_M (by positivity)
      calc ((N : ℝ) * ρ x)⁻¹ * ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2
          ≤ ((N : ℝ) * ρ x)⁻¹ * ((M_bud : ℝ) * (3 * ρ x)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (3 * M_bud : ℝ) / (N : ℝ) := by field_simp [hN_pos_r.ne', hpos.ne']
  have hu_meas : ∀ a : Fin r₁, Measurable (fun x : D ↦ u_vec x a) := fun a ↦
    (RCLike.continuous_ofReal.measurable.comp hs_meas).mul
      (continuous_star.measurable.comp (hφ_meas a))
  obtain ⟨hM₁_meas, hM₁_sm⟩ := measurable_and_aestronglyMeasurable_vecMulVec ν hu_meas
  have hρ_M₁ : ∀ (x : D) (a b : Fin r₁),
      (ρ x • M₁ x) a b = (((N : ℝ)⁻¹ : ℝ) : 𝕜) * (star (φ_fn a x) * φ_fn b x) := by
    intro x a b
    simp only [Matrix.smul_apply, M₁, Matrix.vecMulVec_apply, Pi.star_apply, hstar_u, u_vec,
      RCLike.real_smul_eq_coe_mul]
    rcases eq_or_lt_of_le (hρ_nn x) with h0 | hpos
    · simp [← h0, hφ_zero h0.symm a]
    · have hmul : ((ρ x : 𝕜) * ((s_N x : 𝕜) * (s_N x : 𝕜))) = (((N : ℝ)⁻¹ : ℝ) : 𝕜) := by
        have hreal : ρ x * s_N x ^ 2 = (N : ℝ)⁻¹ := by
          rw [hs_sq]; field_simp [hN_pos_r.ne', hpos.ne']
        exact_mod_cast (by linarith [sq (s_N x)] : ρ x * (s_N x * s_N x) = (N : ℝ)⁻¹)
      calc (ρ x : 𝕜) * ((s_N x : 𝕜) * star (φ_fn a x) * ((s_N x : 𝕜) * φ_fn b x))
          = ((ρ x : 𝕜) * ((s_N x : 𝕜) * (s_N x : 𝕜))) * (star (φ_fn a x) * φ_fn b x) := by ring
        _ = (((N : ℝ)⁻¹ : ℝ) : 𝕜) * (star (φ_fn a x) * φ_fn b x) := by rw [hmul]
  have hM₁_exp : ∫ x : D, M₁ x ∂ν = ((N : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin r₁) (Fin r₁) 𝕜) := by
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun x : D ↦ (ENNReal.ofReal (ρ x)).toReal • M₁ x) = fun x : D ↦ ρ x • M₁ x :=
      funext fun x ↦ by rw [ENNReal.toReal_ofReal (hρ_nn x)]
    rw [hcongr]
    have hent_int : ∀ a b : Fin r₁, Integrable (fun x : D ↦ (ρ x • M₁ x) a b) μ := fun a b ↦ by
      simp_rw [hρ_M₁ _ a b]
      exact (integrable_star_mul_of_ae (hφ_ae a) (hφ_ae b)).const_mul _
    rw [(integrable_and_integral_matrix_of_entries hent_int).2]
    ext a b
    simp only [Matrix.of_apply]
    simp_rw [hρ_M₁ _ a b]
    rw [integral_const_mul, integral_star_mul_of_ae (hφ_ae a) (hφ_ae b),
      orthonormal_iff_ite.mp hφ_orth a b]
    simp [Matrix.one_apply, RCLike.real_smul_eq_coe_mul]
  exact ⟨hu_quad, hu_budget, hM₁_meas, hM₁_sm, hM₁_exp⟩

private lemma twoBlock_w_quad_and_budget {𝕜 D : Type*} [RCLike 𝕜]
    {d₂ M_bud N : ℕ} (hM_one : 1 ≤ M_bud) (hN_pos : 0 < N) {ψ_fn : Fin d₂ → D → 𝕜}
    {γ : Fin d₂ → ℝ} {η : D → ℝ} {E_bound : ℝ} (hη_nn : ∀ x : D, 0 ≤ η x) (hE_pos : 0 < E_bound)
    {ρ : D → ℝ} (hρ_nn : ∀ x : D, 0 ≤ ρ x)
    (h_bound : ∀ x : D,
      (M_bud : ℝ)⁻¹ * ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2 + η x / E_bound ≤ 3 * ρ x) :
    let s_N : D → ℝ := fun x ↦ Real.sqrt (((N : ℝ) * ρ x)⁻¹)
    let w_vec : D → Fin (d₂ + 1) → 𝕜 := fun x ↦
      Fin.cons ((s_N x * Real.sqrt (η x / (2 * E_bound)) : ℝ) : 𝕜)
        (fun j ↦ ((s_N x * (γ j / Real.sqrt 2) : ℝ) : 𝕜) * star (ψ_fn j x))
    (∀ x : D, ‖star (w_vec x) ⬝ᵥ Pi.single (0 : Fin (d₂ + 1)) (1 : 𝕜)‖ ^ 2 =
      ((N : ℝ) * ρ x)⁻¹ * (η x / (2 * E_bound))) ∧
    (∀ (x : D) (c : Fin d₂ → 𝕜),
      ‖star (w_vec x) ⬝ᵥ Fin.cons (0 : 𝕜) c‖ ^ 2 =
        ((N : ℝ) * ρ x)⁻¹ * ((1 / 2 : ℝ) * ‖∑ j : Fin d₂, c j * (γ j • ψ_fn j x)‖ ^ 2)) ∧
    (∀ x : D, ∑ b : Fin (d₂ + 1), ‖w_vec x b‖ ^ 2 ≤ (3 * M_bud : ℝ) / (N : ℝ)) := by
  intro s_N w_vec
  have hM_pos : (0 : ℝ) < (M_bud : ℝ) := by exact_mod_cast hM_one
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hs_sq : ∀ x : D, s_N x ^ 2 = ((N : ℝ) * ρ x)⁻¹ := fun x ↦
    Real.sq_sqrt (inv_nonneg.mpr (mul_nonneg hN_pos_r.le (hρ_nn x)))
  let w_tail : D → Fin d₂ → 𝕜 :=
    fun x j ↦ ((s_N x * (γ j / Real.sqrt 2) : ℝ) : 𝕜) * star (ψ_fn j x)
  have hstar_wt : ∀ (x : D) (j : Fin d₂),
      star (w_tail x j) = ((s_N x * (γ j / Real.sqrt 2) : ℝ) : 𝕜) * ψ_fn j x := fun x j ↦ by
    dsimp only [w_tail]; rw [star_mul', star_star, RCLike.star_def, RCLike.conj_ofReal]
  have hw_quad_zero : ∀ x : D,
      ‖star (w_vec x) ⬝ᵥ Pi.single (0 : Fin (d₂ + 1)) (1 : 𝕜)‖ ^ 2 =
        ((N : ℝ) * ρ x)⁻¹ * (η x / (2 * E_bound)) := fun x ↦ by
    rw [dotProduct_single, mul_one, Pi.star_apply, norm_star,
      show w_vec x 0 = ((s_N x * Real.sqrt (η x / (2 * E_bound)) : ℝ) : 𝕜) from Fin.cons_zero _ _,
      RCLike.norm_ofReal, sq_abs, mul_pow, hs_sq,
      Real.sq_sqrt (div_nonneg (hη_nn x) (by positivity))]
  have hw_quad_tail : ∀ (x : D) (c : Fin d₂ → 𝕜),
      ‖star (w_vec x) ⬝ᵥ Fin.cons (0 : 𝕜) c‖ ^ 2 =
        ((N : ℝ) * ρ x)⁻¹ *
          ((1 / 2 : ℝ) * ‖∑ j : Fin d₂, c j * (γ j • ψ_fn j x)‖ ^ 2) := fun x c ↦ by
    have hdot : star (w_vec x) ⬝ᵥ Fin.cons (0 : 𝕜) c =
        (((s_N x / Real.sqrt 2) : ℝ) : 𝕜) * ∑ j : Fin d₂, c j * (γ j • ψ_fn j x) := by
      rw [dotProduct, Fin.sum_univ_succ]
      simp only [Pi.star_apply, Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ, w_vec,
        show ∀ j, ((s_N x * (γ j / Real.sqrt 2) : ℝ) : 𝕜) * star (ψ_fn j x) = w_tail x j from
          fun _ ↦ rfl,
        hstar_wt, RCLike.real_smul_eq_coe_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    rw [hdot, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs, div_pow, hs_sq,
      Real.sq_sqrt zero_le_two]
    ring
  have hw_budget : ∀ x : D,
      ∑ b : Fin (d₂ + 1), ‖w_vec x b‖ ^ 2 ≤ (3 * M_bud : ℝ) / (N : ℝ) := fun x ↦ by
    have h_eq : ∑ b : Fin (d₂ + 1), ‖w_vec x b‖ ^ 2 =
        s_N x ^ 2 * ((1 / 2 : ℝ) * (η x / E_bound + ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2)) := by
      rw [Fin.sum_univ_succ]
      simp only [w_vec, Fin.cons_zero, Fin.cons_succ, norm_mul, norm_star, RCLike.norm_ofReal,
        mul_pow, sq_abs]
      rw [Real.sq_sqrt (div_nonneg (hη_nn x) (by positivity))]
      have htail_sum : ∑ j : Fin d₂,
          s_N x ^ 2 * (γ j / Real.sqrt 2) ^ 2 * ‖ψ_fn j x‖ ^ 2 =
          s_N x ^ 2 * ((1 / 2 : ℝ) * ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [div_pow, Real.sq_sqrt zero_le_two]; ring
      rw [htail_sum]; ring
    rw [h_eq, hs_sq]
    rcases eq_or_lt_of_le (hρ_nn x) with h0 | hpos
    · rw [← h0, mul_zero, inv_zero, zero_mul]; exact div_nonneg (by positivity) hN_pos_r.le
    · have hM_ge_one : (1 : ℝ) ≤ (M_bud : ℝ) := by exact_mod_cast hM_one
      have hψ_nn : 0 ≤ ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hη_nn_div : 0 ≤ η x / E_bound := div_nonneg (hη_nn x) hE_pos.le
      have h_mul := mul_le_mul_of_nonneg_left (h_bound x) hM_pos.le
      rw [mul_add, mul_inv_cancel_left₀ hM_pos.ne'] at h_mul
      have h_half : (1 / 2 : ℝ) * (η x / E_bound + ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2) ≤
          (M_bud : ℝ) * (3 * ρ x) := by nlinarith
      calc ((N : ℝ) * ρ x)⁻¹ *
            ((1 / 2 : ℝ) * (η x / E_bound + ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2))
          ≤ ((N : ℝ) * ρ x)⁻¹ * ((M_bud : ℝ) * (3 * ρ x)) :=
            mul_le_mul_of_nonneg_left h_half (by positivity)
        _ = (3 * M_bud : ℝ) / (N : ℝ) := by field_simp [hN_pos_r.ne', hpos.ne']
  exact ⟨hw_quad_zero, hw_quad_tail, hw_budget⟩

private lemma twoBlock_w_exp_le {𝕜 D : Type*} [RCLike 𝕜] [MeasurableSpace D]
    {μ : Measure D} {d₂ M_bud N : ℕ} (hN_pos : 0 < N)
    {ψ : Fin d₂ → Lp 𝕜 2 μ} {ψ_fn : Fin d₂ → D → 𝕜}
    (hψ_orth : Orthonormal 𝕜 ψ) (hψ_meas : ∀ j : Fin d₂, Measurable (ψ_fn j))
    (hψ_ae : ∀ j : Fin d₂, (ψ j : D → 𝕜) =ᵐ[μ] ψ_fn j)
    {γ : Fin d₂ → ℝ} (hγ_nn : ∀ j : Fin d₂, 0 ≤ γ j) (hγ_le : ∀ j : Fin d₂, γ j ≤ 1)
    {η : D → ℝ} {E_bound : ℝ} (hη_meas : Measurable η) (hη_nn : ∀ x : D, 0 ≤ η x)
    (hη_int : Integrable η μ) (hE_pos : 0 < E_bound) (hη_le : ∫ x : D, η x ∂μ ≤ E_bound)
    {ρ : D → ℝ} (hρ_meas : Measurable ρ) (hρ_nn : ∀ x : D, 0 ≤ ρ x)
    (hν_prob : IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)))
    (h_zero : ∀ {x : D}, ρ x = 0 → η x = 0 ∧ ∀ j : Fin d₂, γ j * ‖ψ_fn j x‖ = 0) :
    let s_N : D → ℝ := fun x ↦ Real.sqrt (((N : ℝ) * ρ x)⁻¹)
    let w_vec : D → Fin (d₂ + 1) → 𝕜 := fun x ↦
      Fin.cons ((s_N x * Real.sqrt (η x / (2 * E_bound)) : ℝ) : 𝕜)
        (fun j ↦ ((s_N x * (γ j / Real.sqrt 2) : ℝ) : 𝕜) * star (ψ_fn j x))
    let M₂ : D → Matrix (Fin (d₂ + 1)) (Fin (d₂ + 1)) 𝕜 :=
      fun x ↦ Matrix.vecMulVec (w_vec x) (star (w_vec x))
    let ν : Measure D := μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)
    (∀ x : D, ∑ b : Fin (d₂ + 1), ‖w_vec x b‖ ^ 2 ≤ (3 * M_bud : ℝ) / (N : ℝ)) →
      Measurable M₂ ∧ Integrable M₂ ν ∧
        ∫ x : D, M₂ x ∂ν ≤ ((N : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin (d₂ + 1)) (Fin (d₂ + 1)) 𝕜) := by
  intro s_N w_vec M₂ ν hw_budget
  let _ : IsProbabilityMeasure ν := hν_prob
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hs_meas : Measurable s_N := ((hρ_meas.const_mul (N : ℝ)).inv).sqrt
  have hs_sq : ∀ x : D, s_N x ^ 2 = ((N : ℝ) * ρ x)⁻¹ := fun x ↦
    Real.sq_sqrt (inv_nonneg.mpr (mul_nonneg hN_pos_r.le (hρ_nn x)))
  let w_head : D → 𝕜 := fun x ↦ ((s_N x * Real.sqrt (η x / (2 * E_bound)) : ℝ) : 𝕜)
  let w_tail : D → Fin d₂ → 𝕜 :=
    fun x j ↦ ((s_N x * (γ j / Real.sqrt 2) : ℝ) : 𝕜) * star (ψ_fn j x)
  let w_neg : D → Fin (d₂ + 1) → 𝕜 := fun x ↦ Fin.cons (w_head x) (fun j ↦ -w_tail x j)
  have hstar_wt : ∀ (x : D) (j : Fin d₂),
      star (w_tail x j) = ((s_N x * (γ j / Real.sqrt 2) : ℝ) : 𝕜) * ψ_fn j x := fun x j ↦ by
    dsimp only [w_tail]; rw [star_mul', star_star, RCLike.star_def, RCLike.conj_ofReal]
  set R : ℝ := (3 * M_bud : ℝ) / (N : ℝ)
  have hw_neg_budget : ∀ x : D, ∑ b : Fin (d₂ + 1), ‖w_neg x b‖ ^ 2 ≤ R := fun x ↦
    (Finset.sum_congr rfl fun b _ ↦ by
      cases b using Fin.cases <;> simp [w_neg, w_vec, w_head, w_tail]).le.trans (hw_budget x)
  have hw_meas : ∀ b : Fin (d₂ + 1), Measurable (fun x : D ↦ w_vec x b) := fun b ↦ by
    cases b using Fin.cases with
    | zero =>
      exact RCLike.continuous_ofReal.measurable.comp
        (hs_meas.mul (hη_meas.div_const (2 * E_bound)).sqrt)
    | succ j =>
      exact (RCLike.continuous_ofReal.measurable.comp
        (hs_meas.mul measurable_const)).mul (continuous_star.measurable.comp (hψ_meas j))
  have hw_neg_meas : ∀ b : Fin (d₂ + 1), Measurable (fun x : D ↦ w_neg x b) := fun b ↦ by
    cases b using Fin.cases with
    | zero => exact hw_meas 0
    | succ j => exact (hw_meas j.succ).neg
  obtain ⟨hM₂_meas, hM₂_sm⟩ := measurable_and_aestronglyMeasurable_vecMulVec ν hw_meas
  let M₂_neg : D → Matrix (Fin (d₂ + 1)) (Fin (d₂ + 1)) 𝕜 :=
    fun x ↦ Matrix.vecMulVec (w_neg x) (star (w_neg x))
  obtain ⟨_, hM₂_neg_sm⟩ := measurable_and_aestronglyMeasurable_vecMulVec ν hw_neg_meas
  have hM₂_int : Integrable M₂ ν := Integrable.of_bound hM₂_sm R (Eventually.of_forall fun x ↦
    norm_le_of_zero_le_le_smul_one (vecMulVec_self_star_mem_Icc (hw_budget x)).1
      (vecMulVec_self_star_mem_Icc (hw_budget x)).2)
  have hM₂_neg_int : Integrable M₂_neg ν :=
    Integrable.of_bound hM₂_neg_sm R (Eventually.of_forall fun x ↦
      norm_le_of_zero_le_le_smul_one (vecMulVec_self_star_mem_Icc (hw_neg_budget x)).1
        (vecMulVec_self_star_mem_Icc (hw_neg_budget x)).2)
  let B₂ : D → Matrix (Fin (d₂ + 1)) (Fin (d₂ + 1)) 𝕜 := M₂ + M₂_neg
  let B₂_target : D → Fin (d₂ + 1) → Fin (d₂ + 1) → 𝕜 := fun x b₁ b₂ ↦
    Fin.cases (Fin.cases ((((N : ℝ)⁻¹ * (η x / E_bound) : ℝ) : 𝕜)) (fun _ ↦ 0) b₂)
      (fun j₁ ↦ Fin.cases 0
        (fun j₂ ↦ ((((N : ℝ)⁻¹ * (γ j₁ * γ j₂) : ℝ) : 𝕜)) * (star (ψ_fn j₁ x) * ψ_fn j₂ x)) b₂) b₁
  have hρ_B₂ : ∀ (x : D) (b₁ b₂ : Fin (d₂ + 1)), (ρ x • B₂ x) b₁ b₂ = B₂_target x b₁ b₂ := by
    intro x b₁ b₂
    cases b₁ using Fin.cases with
    | zero =>
      cases b₂ using Fin.cases with
      | zero =>
        simp only [B₂_target, Fin.cases_zero, B₂, Pi.add_apply, M₂, M₂_neg, Matrix.smul_apply,
          Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, w_vec, w_neg, Fin.cons_zero,
          w_head, RCLike.star_def, RCLike.conj_ofReal, RCLike.real_smul_eq_coe_mul]
        rcases eq_or_lt_of_le (hρ_nn x) with h0 | hpos
        · simp [← h0, (h_zero h0.symm).1]
        · have hsq_η := Real.mul_self_sqrt (div_nonneg (hη_nn x) (by positivity : 0 ≤ 2 * E_bound))
          have hmul_s : ρ x * (s_N x * s_N x) = (N : ℝ)⁻¹ := by
            rw [← sq, hs_sq]; field_simp [hN_pos_r.ne', hpos.ne']
          have hreal : ρ x * (s_N x * Real.sqrt (η x / (2 * E_bound)) *
                (s_N x * Real.sqrt (η x / (2 * E_bound))) +
              s_N x * Real.sqrt (η x / (2 * E_bound)) *
                (s_N x * Real.sqrt (η x / (2 * E_bound)))) =
              (N : ℝ)⁻¹ * (η x / E_bound) := by
            calc ρ x * _
                = (ρ x * (s_N x * s_N x)) *
                    (2 * (Real.sqrt (η x / (2 * E_bound)) * Real.sqrt (η x / (2 * E_bound)))) := by
                  ring
              _ = (N : ℝ)⁻¹ * (η x / E_bound) := by rw [hmul_s, hsq_η]; ring
          exact_mod_cast hreal
      | succ _ =>
        simp [B₂_target, B₂, Pi.add_apply, M₂, M₂_neg, Matrix.vecMulVec_apply, w_vec, w_neg,
          w_head, w_tail]
    | succ j₁ =>
      cases b₂ using Fin.cases with
      | zero =>
        simp [B₂_target, B₂, Pi.add_apply, M₂, M₂_neg, Matrix.vecMulVec_apply, w_vec, w_neg,
          w_head, w_tail]
      | succ j₂ =>
        have hw_succ : ∀ j, w_vec x j.succ = w_tail x j := fun _ ↦ rfl
        simp only [B₂_target, Fin.cases_succ, B₂, Pi.add_apply, M₂, M₂_neg, Matrix.smul_apply,
          Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, hw_succ, w_neg, Fin.cons_succ,
          star_neg, neg_mul_neg, hstar_wt, RCLike.real_smul_eq_coe_mul]
        dsimp only [w_tail]
        rcases eq_or_lt_of_le (hρ_nn x) with h0 | hpos
        · have hj₁ : (γ j₁ : 𝕜) * star (ψ_fn j₁ x) = 0 := norm_eq_zero.mp <| by
            rw [norm_mul, norm_star, RCLike.norm_ofReal, abs_of_nonneg (hγ_nn j₁)]
            exact (h_zero h0.symm).2 j₁
          rw [← h0, RCLike.ofReal_zero, zero_mul]; symm
          calc (((N : ℝ)⁻¹ * (γ j₁ * γ j₂) : ℝ) : 𝕜) * (star (ψ_fn j₁ x) * ψ_fn j₂ x)
              = (((N : ℝ)⁻¹ * γ j₂ : ℝ) : 𝕜) * ((γ j₁ : 𝕜) * star (ψ_fn j₁ x)) * ψ_fn j₂ x := by
                push_cast; ring
            _ = 0 := by rw [hj₁, mul_zero, zero_mul]
        · have h_coef : (ρ x : 𝕜) * (2 * (((s_N x * (γ j₁ / Real.sqrt 2) : ℝ) : 𝕜) *
              ((s_N x * (γ j₂ / Real.sqrt 2) : ℝ) : 𝕜))) =
              (((N : ℝ)⁻¹ * (γ j₁ * γ j₂) : ℝ) : 𝕜) := by
            have hmul_s : ρ x * s_N x ^ 2 = (N : ℝ)⁻¹ := by
              rw [hs_sq]; field_simp [hN_pos_r.ne', hpos.ne']
            exact_mod_cast (calc
              ρ x * (2 * ((s_N x * (γ j₁ / Real.sqrt 2)) * (s_N x * (γ j₂ / Real.sqrt 2))))
                  = (ρ x * s_N x ^ 2) * (2 / Real.sqrt 2 ^ 2) * (γ j₁ * γ j₂) := by ring
                _ = (N : ℝ)⁻¹ * (γ j₁ * γ j₂) := by rw [hmul_s, Real.sq_sqrt zero_le_two]; ring)
          calc (ρ x : 𝕜) * (((s_N x * (γ j₁ / Real.sqrt 2) : ℝ) : 𝕜) * star (ψ_fn j₁ x) *
                  (((s_N x * (γ j₂ / Real.sqrt 2) : ℝ) : 𝕜) * ψ_fn j₂ x) +
                ((s_N x * (γ j₁ / Real.sqrt 2) : ℝ) : 𝕜) * star (ψ_fn j₁ x) *
                  (((s_N x * (γ j₂ / Real.sqrt 2) : ℝ) : 𝕜) * ψ_fn j₂ x))
              = ((ρ x : 𝕜) * (2 * (((s_N x * (γ j₁ / Real.sqrt 2) : ℝ) : 𝕜) *
                  ((s_N x * (γ j₂ / Real.sqrt 2) : ℝ) : 𝕜)))) *
                  (star (ψ_fn j₁ x) * ψ_fn j₂ x) := by ring
            _ = (((N : ℝ)⁻¹ * (γ j₁ * γ j₂) : ℝ) : 𝕜) * (star (ψ_fn j₁ x) * ψ_fn j₂ x) := by
                rw [h_coef]
  refine ⟨hM₂_meas, hM₂_int, ?_⟩
  refine (integral_mono_loewner hM₂_int (hM₂_int.add hM₂_neg_int) fun x ↦ by
    rw [Matrix.le_iff]
    simpa [B₂, Pi.add_apply] using posSemidef_vecMulVec_self_star (w_neg x)).trans ?_
  rw [integral_withDensity_eq_integral_toReal_smul hρ_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun x : D ↦ (ENNReal.ofReal (ρ x)).toReal • B₂ x) = fun x : D ↦ ρ x • B₂ x from
      funext fun x ↦ by rw [ENNReal.toReal_ofReal (hρ_nn x)]]
  have hent_int : ∀ b₁ b₂ : Fin (d₂ + 1), Integrable (fun x : D ↦ (ρ x • B₂ x) b₁ b₂) μ := by
    intro b₁ b₂; simp_rw [hρ_B₂ _ b₁ b₂]
    cases b₁ using Fin.cases <;> cases b₂ using Fin.cases
    · exact (RCLike.ofRealCLM (K := 𝕜)).integrable_comp
        ((hη_int.div_const E_bound).const_mul (N : ℝ)⁻¹)
    · exact integrable_zero _ _ _
    · exact integrable_zero _ _ _
    · exact (integrable_star_mul_of_ae (hψ_ae _) (hψ_ae _)).const_mul _
  rw [(integrable_and_integral_matrix_of_entries hent_int).2]
  refine diag_loewner_le_smul_one (fun b₁ b₂ hne ↦ ?_) (fun b ↦ ?_)
  · simp only [Matrix.of_apply, hρ_B₂ _ b₁ b₂]
    cases b₁ using Fin.cases <;> cases b₂ using Fin.cases
    · exact absurd rfl hne
    · simp [B₂_target]
    · simp [B₂_target]
    · simp only [B₂_target, Fin.cases_succ, integral_const_mul,
        integral_star_mul_of_ae (hψ_ae _) (hψ_ae _), orthonormal_iff_ite.mp hψ_orth _ _,
        ite_eq_right (fun h ↦ hne (congrArg Fin.succ h)), mul_zero]
  · cases b using Fin.cases with
    | zero =>
      refine ⟨(N : ℝ)⁻¹ * ((∫ x : D, η x ∂μ) / E_bound), ?_,
        mul_le_of_le_one_right (inv_nonneg.mpr hN_pos_r.le) ((div_le_one hE_pos).mpr hη_le)⟩
      simp only [Matrix.of_apply, hρ_B₂ _ 0 0, B₂_target, Fin.cases_zero]
      simpa [integral_const_mul, integral_div] using (RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm
        ((hη_int.div_const E_bound).const_mul (N : ℝ)⁻¹)
    | succ j =>
      refine ⟨(N : ℝ)⁻¹ * γ j ^ 2, ?_,
        mul_le_of_le_one_right (inv_nonneg.mpr hN_pos_r.le) (pow_le_one₀ (hγ_nn j) (hγ_le j))⟩
      simp only [Matrix.of_apply, hρ_B₂ _ j.succ j.succ, B₂_target, Fin.cases_succ,
        integral_const_mul, integral_star_mul_of_ae (hψ_ae j) (hψ_ae j),
        orthonormal_iff_ite.mp hψ_orth j j, ↓reduceIte, mul_one, sq]

private lemma importanceDensity_zero_and_bounds {𝕜 D : Type*} [RCLike 𝕜] {r₁ d₂ M_bud : ℕ}
    (hr₁ : 1 ≤ r₁) (hM_bud : r₁ ≤ M_bud) {φ_fn : Fin r₁ → D → 𝕜} {ψ_fn : Fin d₂ → D → 𝕜}
    {γ : Fin d₂ → ℝ} {η : D → ℝ} {E_bound : ℝ} (hη_nn : ∀ x : D, 0 ≤ η x) (hE_pos : 0 < E_bound)
    {Z : ℝ} (hZ_ge : 1 ≤ Z) {ρ : D → ℝ}
    (hρ_def : ∀ x : D, ρ x =
      ((r₁ : ℝ)⁻¹ * ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2 +
        (M_bud : ℝ)⁻¹ * ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2 + η x / E_bound) / Z)
    (hρ₀_le : ∀ x : D,
      (r₁ : ℝ)⁻¹ * ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2 +
        (M_bud : ℝ)⁻¹ * ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2 + η x / E_bound ≤ 3 * ρ x) :
    (∀ {x : D}, ρ x = 0 →
      (∀ a : Fin r₁, φ_fn a x = 0) ∧ η x = 0 ∧ (∀ j : Fin d₂, γ j * ‖ψ_fn j x‖ = 0)) ∧
    (∀ x : D, (r₁ : ℝ)⁻¹ * ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2 ≤ 3 * ρ x) ∧
    (∀ x : D,
      (M_bud : ℝ)⁻¹ * ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2 + η x / E_bound ≤ 3 * ρ x) := by
  have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast hr₁
  have hM_pos : (0 : ℝ) < (M_bud : ℝ) := by exact_mod_cast hr₁.trans hM_bud
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ_ge
  have h_t1 : ∀ x : D, 0 ≤ (r₁ : ℝ)⁻¹ * ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2 := fun _ ↦
    mul_nonneg (inv_nonneg.mpr hr₁_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h_t2 : ∀ x : D, 0 ≤ (M_bud : ℝ)⁻¹ * ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2 := fun _ ↦
    mul_nonneg (inv_nonneg.mpr hM_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have h_t3 : ∀ x : D, 0 ≤ η x / E_bound := fun x ↦ div_nonneg (hη_nn x) hE_pos.le
  refine ⟨fun {x} hρ0 ↦ ?_, fun x ↦ by linarith [hρ₀_le x, h_t2 x, h_t3 x],
    fun x ↦ by linarith [hρ₀_le x, h_t1 x]⟩
  have hρ₀0 : (r₁ : ℝ)⁻¹ * ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2 +
      (M_bud : ℝ)⁻¹ * ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2 + η x / E_bound = 0 := by
    have := hρ_def x; rw [hρ0, eq_comm, div_eq_zero_iff] at this
    exact this.resolve_right hZ_pos.ne'
  have ht1 : ∑ a : Fin r₁, ‖φ_fn a x‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith [h_t1 x, h_t2 x, h_t3 x] : (r₁ : ℝ)⁻¹ * _ = 0)).resolve_left
      (inv_ne_zero hr₁_pos.ne')
  have ht2 : ∑ j : Fin d₂, γ j ^ 2 * ‖ψ_fn j x‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith [h_t1 x, h_t2 x, h_t3 x] : (M_bud : ℝ)⁻¹ * _ = 0)).resolve_left
      (inv_ne_zero hM_pos.ne')
  have ht3 : η x = 0 :=
    (div_eq_zero_iff.mp (by linarith [h_t1 x, h_t2 x, h_t3 x] : η x / E_bound = 0)).resolve_right
      hE_pos.ne'
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at ht1
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_nonneg (sq_nonneg (γ j)) (sq_nonneg _))] at ht2
  exact ⟨fun a ↦ by simpa using ht1 a (Finset.mem_univ a), ht3,
    fun j ↦ by nlinarith [ht2 j (Finset.mem_univ j), sq_nonneg (γ j * ‖ψ_fn j x‖)]⟩

/-- **Continuous-to-finite two-block Matrix Chernoff discretization**: without assuming
`[SigmaFinite μ]`, under the hypotheses of `exists_threeComponent_importanceDensity` together with a
measurable `μ`-null exceptional set `E_bad`, there exist a threshold `N₀ : ℕ` and an importance
density `ρ : D → ℝ` such that for every `N ≥ N₀` with `0 < N`, there exist sample nodes
`y : Fin N → D` outside `E_bad` with `0 < ρ (y i)` and vectors `u : Fin N → Fin r₁ → 𝕜`,
`w : Fin N → Fin (d₂ + 1) → 𝕜` realizing exact rank-one quadratic forms, simultaneous `(3 / 4)`
lower and `(5 / 4)` upper spectral frame bounds, and uniform `3 * M_bud / N` per-node Euclidean
budgets. -/
theorem exists_twoBlock_matrixChernoff_discretization {𝕜 : Type*} {D : Type*} [RCLike 𝕜]
    [MeasurableSpace D] {μ : Measure D} {r₁ d₂ M_bud : ℕ}
    (hr₁ : 1 ≤ r₁) (hM_bud : r₁ ≤ M_bud)
    {φ : Fin r₁ → Lp 𝕜 2 μ} {φ_fn : Fin r₁ → D → 𝕜}
    (hφ_orth : Orthonormal 𝕜 φ) (hφ_meas : ∀ a : Fin r₁, Measurable (φ_fn a))
    (hφ_ae : ∀ a : Fin r₁, (φ a : D → 𝕜) =ᵐ[μ] φ_fn a)
    {ψ : Fin d₂ → Lp 𝕜 2 μ} {ψ_fn : Fin d₂ → D → 𝕜}
    (hψ_orth : Orthonormal 𝕜 ψ) (hψ_meas : ∀ j : Fin d₂, Measurable (ψ_fn j))
    (hψ_ae : ∀ j : Fin d₂, (ψ j : D → 𝕜) =ᵐ[μ] ψ_fn j)
    {γ : Fin d₂ → ℝ} (hγ_nn : ∀ j : Fin d₂, 0 ≤ γ j) (hγ_le : ∀ j : Fin d₂, γ j ≤ 1)
    (hγ_sum : ∑ j : Fin d₂, γ j ^ 2 ≤ (M_bud : ℝ))
    {η : D → ℝ} {E_bound : ℝ} (hη_meas : Measurable η) (hη_nn : ∀ x : D, 0 ≤ η x)
    (hη_int : Integrable η μ) (hE_pos : 0 < E_bound) (hη_le : ∫ x : D, η x ∂μ ≤ E_bound)
    {E_bad : Set D} (hE_bad_meas : MeasurableSet E_bad) (hE_bad_null : μ E_bad = 0) :
    ∃ (N₀ : ℕ) (ρ : D → ℝ),
      ∀ {N : ℕ}, N₀ ≤ N → 0 < N →
        ∃ (y : Fin N → D) (u : Fin N → Fin r₁ → 𝕜) (w : Fin N → Fin (d₂ + 1) → 𝕜),
          (∀ i : Fin N, y i ∉ E_bad ∧ 0 < ρ (y i)) ∧
          (∀ (i : Fin N) (z₁ : Fin r₁ → 𝕜),
            ‖star (u i) ⬝ᵥ z₁‖ ^ 2 =
              ((N : ℝ) * ρ (y i))⁻¹ * ‖∑ a : Fin r₁, z₁ a * φ_fn a (y i)‖ ^ 2) ∧
          (∀ i : Fin N,
            ‖star (w i) ⬝ᵥ Pi.single (0 : Fin (d₂ + 1)) (1 : 𝕜)‖ ^ 2 =
              ((N : ℝ) * ρ (y i))⁻¹ * (η (y i) / (2 * E_bound))) ∧
          (∀ (i : Fin N) (c : Fin d₂ → 𝕜),
            ‖star (w i) ⬝ᵥ Fin.cons (0 : 𝕜) c‖ ^ 2 =
              ((N : ℝ) * ρ (y i))⁻¹ *
                ((1 / 2 : ℝ) * ‖∑ j : Fin d₂, c j * (γ j • ψ_fn j (y i))‖ ^ 2)) ∧
          (∀ z₁ : Fin r₁ → 𝕜,
            (3 / 4 : ℝ) * ∑ a : Fin r₁, ‖z₁ a‖ ^ 2 ≤
              ∑ i : Fin N, ‖star (u i) ⬝ᵥ z₁‖ ^ 2) ∧
          (∀ z₂ : Fin (d₂ + 1) → 𝕜,
            ∑ i : Fin N, ‖star (w i) ⬝ᵥ z₂‖ ^ 2 ≤
              (5 / 4 : ℝ) * ∑ b : Fin (d₂ + 1), ‖z₂ b‖ ^ 2) ∧
          (∀ i : Fin N, ∑ a : Fin r₁, ‖u i a‖ ^ 2 ≤ (3 * M_bud : ℝ) / (N : ℝ)) ∧
          (∀ i : Fin N, ∑ b : Fin (d₂ + 1), ‖w i b‖ ^ 2 ≤ (3 * M_bud : ℝ) / (N : ℝ)) := by
  obtain ⟨Z, ρ, hZ_ge, _, hρ_def, hρ₀_le, hρ_meas, hρ_nn, _, _, hν_prob, hν_nonpos, hν_null⟩ :=
    exists_threeComponent_importanceDensity hr₁ hM_bud hφ_orth hφ_meas hφ_ae hψ_orth hψ_meas hψ_ae
      hγ_sum hη_meas hη_nn hη_int hE_pos hη_le
  set ν : Measure D := μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  let _ : IsProbabilityMeasure ν := hν_prob
  obtain ⟨hρ_zero_imp, hφ_bound, hw_bound⟩ :=
    importanceDensity_zero_and_bounds hr₁ hM_bud hη_nn hE_pos hZ_ge hρ_def hρ₀_le
  let N₀ : ℕ := 144 * M_bud * (r₁ + d₂ + 2) + 1
  refine ⟨N₀, ρ, fun {N} hN₀ hN_pos ↦ ?_⟩
  have hne_r₁ : Nonempty (Fin r₁) := ⟨⟨0, hr₁⟩⟩
  have hM_one : 1 ≤ M_bud := hr₁.trans hM_bud
  have hM_pos : (0 : ℝ) < (M_bud : ℝ) := by exact_mod_cast hM_one
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let s_N : D → ℝ := fun x ↦ Real.sqrt (((N : ℝ) * ρ x)⁻¹)
  let u_vec : D → Fin r₁ → 𝕜 := fun x a ↦ (s_N x : 𝕜) * star (φ_fn a x)
  let w_vec : D → Fin (d₂ + 1) → 𝕜 := fun x ↦
    Fin.cons ((s_N x * Real.sqrt (η x / (2 * E_bound)) : ℝ) : 𝕜)
      (fun j ↦ ((s_N x * (γ j / Real.sqrt 2) : ℝ) : 𝕜) * star (ψ_fn j x))
  let M₁ : D → Matrix (Fin r₁) (Fin r₁) 𝕜 := fun x ↦ Matrix.vecMulVec (u_vec x) (star (u_vec x))
  let M₂ : D → Matrix (Fin (d₂ + 1)) (Fin (d₂ + 1)) 𝕜 :=
    fun x ↦ Matrix.vecMulVec (w_vec x) (star (w_vec x))
  obtain ⟨hu_quad, hu_budget, hM₁_meas, hM₁_sm, hM₁_exp⟩ :=
    twoBlock_u_block_props hr₁ hM_bud hN_pos hφ_orth hφ_meas hφ_ae hρ_meas hρ_nn
      (fun h0 ↦ (hρ_zero_imp h0).1) hφ_bound
  obtain ⟨hw_quad_zero, hw_quad_tail, hw_budget⟩ :=
    twoBlock_w_quad_and_budget hM_one hN_pos hη_nn hE_pos hρ_nn hw_bound
  obtain ⟨hM₂_meas, hM₂_int, hM₂_exp_le⟩ :=
    twoBlock_w_exp_le hN_pos hψ_orth hψ_meas hψ_ae hγ_nn hγ_le hη_meas hη_nn hη_int hE_pos hη_le
      hρ_meas hρ_nn hν_prob (fun h0 ↦ (hρ_zero_imp h0).2) hw_budget
  set R : ℝ := (3 * M_bud : ℝ) / (N : ℝ)
  have hR_pos : 0 < R := div_pos (by positivity) hN_pos_r
  set P : Measure (Fin N → D) := Measure.pi fun _ : Fin N ↦ ν
  let X₁ : Fin N → (Fin N → D) → Matrix (Fin r₁) (Fin r₁) 𝕜 := fun i ω ↦ M₁ (ω i)
  let X₂ : Fin N → (Fin N → D) → Matrix (Fin (d₂ + 1)) (Fin (d₂ + 1)) 𝕜 := fun i ω ↦ M₂ (ω i)
  have hX₁_ind : iIndepFun X₁ P :=
    (iIndepFun_pi (X := fun _ : Fin N ↦ (id : D → D)) (fun _ ↦ aemeasurable_id)).comp
      (fun _ ↦ M₁) (fun _ ↦ hM₁_meas)
  have hX₂_ind : iIndepFun X₂ P :=
    (iIndepFun_pi (X := fun _ : Fin N ↦ (id : D → D)) (fun _ ↦ aemeasurable_id)).comp
      (fun _ ↦ M₂) (fun _ ↦ hM₂_meas)
  have hX₁_meas : ∀ i : Fin N, AEMeasurable (X₁ i) P :=
    fun i ↦ (hM₁_meas.comp (measurable_pi_apply i)).aemeasurable
  have hX₂_meas : ∀ i : Fin N, AEMeasurable (X₂ i) P :=
    fun i ↦ (hM₂_meas.comp (measurable_pi_apply i)).aemeasurable
  have hX₁_nn : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ ω, 0 ≤ X₁ i ω :=
    fun _ _ ω ↦ (vecMulVec_self_star_mem_Icc (hu_budget (ω _))).1
  have hX₂_nn : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ ω, 0 ≤ X₂ i ω :=
    fun _ _ ω ↦ (vecMulVec_self_star_mem_Icc (hw_budget (ω _))).1
  have hX₁_le : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      ∀ᵐ ω ∂P, X₁ i ω ≤ R • (1 : Matrix (Fin r₁) (Fin r₁) 𝕜) :=
    fun i _ ↦ Eventually.of_forall fun ω ↦ (vecMulVec_self_star_mem_Icc (hu_budget (ω i))).2
  have hX₂_le : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      ∀ᵐ ω ∂P, X₂ i ω ≤ R • (1 : Matrix (Fin (d₂ + 1)) (Fin (d₂ + 1)) 𝕜) :=
    fun i _ ↦ Eventually.of_forall fun ω ↦ (vecMulVec_self_star_mem_Icc (hw_budget (ω i))).2
  have hX₁_sum_exp : ∑ i : Fin N, ∫ ω, X₁ i ω ∂P = (1 : Matrix (Fin r₁) (Fin r₁) 𝕜) := by
    have hi_eq : ∀ i : Fin N, ∫ ω, X₁ i ω ∂P =
        ((N : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin r₁) (Fin r₁) 𝕜) := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin N ↦ ν) i
      have hsm : AEStronglyMeasurable M₁ (P.map fun ω ↦ ω i) := by
        rw [hmp.map_eq]; exact hM₁_sm
      have hmap : ∫ ω, M₁ (ω i) ∂P = ∫ x, M₁ x ∂ν := by
        rw [← hmp.map_eq]
        exact (integral_map (measurable_pi_apply i).aemeasurable hsm).symm
      exact hmap.trans hM₁_exp
    simp_rw [hi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN_pos_r.ne', one_smul]
  have hX₂_sum_exp_le : ∑ i : Fin N, ∫ ω, X₂ i ω ∂P ≤
      (1 : Matrix (Fin (d₂ + 1)) (Fin (d₂ + 1)) 𝕜) := by
    have hi_le : ∀ i : Fin N, ∫ ω, X₂ i ω ∂P ≤
        ((N : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin (d₂ + 1)) (Fin (d₂ + 1)) 𝕜) := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin N ↦ ν) i
      have hsm : AEStronglyMeasurable M₂ (P.map fun ω ↦ ω i) := by
        rw [hmp.map_eq]; exact hM₂_int.aestronglyMeasurable
      have hmap : ∫ ω, M₂ (ω i) ∂P = ∫ x, M₂ x ∂ν := by
        rw [← hmp.map_eq]
        exact (integral_map (measurable_pi_apply i).aemeasurable hsm).symm
      exact hmap.le.trans hM₂_exp_le
    have hsum_le : ∑ i : Fin N, ∫ ω, X₂ i ω ∂P ≤
        ∑ _i : Fin N, ((N : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin (d₂ + 1)) (Fin (d₂ + 1)) 𝕜) := by
      rw [Matrix.le_iff, ← Finset.sum_sub_distrib]
      exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.PosSemidef.zero fun i _ ↦ Matrix.le_iff.mp (hi_le i)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_inv_cancel₀ hN_pos_r.ne'] using hsum_le
  have hlo := Matrix.probReal_minEigenvalue_sum_le_exp_div_three hX₁_ind hX₁_meas hR_pos
    zero_le_one (s := Finset.univ) (μ_min := 1) (δ := 1 / 4) hX₁_nn hX₁_le
    (by rw [hX₁_sum_exp, one_smul]) (by norm_num) (by norm_num)
  have hup := Matrix.probReal_maxEigenvalue_sum_ge_le_exp_div_three hX₂_ind hX₂_meas hR_pos
    (s := Finset.univ) (μ_max := 1) (δ := 1 / 4) hX₂_nn hX₂_le
    (by simpa only [one_smul] using hX₂_sum_exp_le) (by norm_num) (by norm_num)
  set t_exp : ℝ := (N : ℝ) / (144 * (M_bud : ℝ))
  have hexp_eq : -(1 / 4 : ℝ) ^ 2 * 1 / (3 * R) = -t_exp := by
    simp only [R, t_exp]; field_simp [hN_pos_r.ne', hM_pos.ne']; ring
  rw [hexp_eq, Fintype.card_fin] at hlo hup
  let B_0 : Set (Fin N → D) := {ω | ∃ i : Fin N, ω i ∈ E_bad ∨ ρ (ω i) ≤ 0}
  have hB0_zero : P.real B_0 = 0 := by
    have hB0_eq : B_0 = ⋃ i : Fin N, (fun ω : Fin N → D ↦ ω i) ⁻¹' (E_bad ∪ {x : D | ρ x ≤ 0}) := by
      ext ω; simp [B_0]
    have hP_zero : P B_0 = 0 := by
      rw [hB0_eq, measure_iUnion_null_iff]
      intro i
      have hS_meas : MeasurableSet (E_bad ∪ {x : D | ρ x ≤ 0}) :=
        hE_bad_meas.union (measurableSet_le hρ_meas measurable_const)
      rw [(measurePreserving_eval (fun _ : Fin N ↦ ν) i).measure_preimage
        hS_meas.nullMeasurableSet]
      exact measure_union_null (hν_null E_bad hE_bad_meas hE_bad_null) hν_nonpos
    simp [Measure.real, hP_zero]
  let E_lo : Set (Fin N → D) :=
    {ω | (Matrix.isHermitian_sum_of_nonneg hX₁_nn ω).minEigenvalue ≤ (1 - 1 / 4 : ℝ) * 1}
  let E_hi : Set (Fin N → D) :=
    {ω | (1 + 1 / 4 : ℝ) * 1 ≤ (Matrix.isHermitian_sum_of_nonneg hX₂_nn ω).maxEigenvalue}
  change P.real E_lo ≤ _ at hlo
  change P.real E_hi ≤ _ at hup
  have hexists_y : ∃ y : Fin N → D, y ∉ B_0 ∧ y ∉ E_lo ∧ y ∉ E_hi := by
    by_contra! hall
    have huniv : (Set.univ : Set (Fin N → D)) ⊆ (B_0 ∪ E_lo) ∪ E_hi := by
      intro ω _
      by_cases h1 : ω ∈ B_0
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : ω ∈ E_lo
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (hall ω h1 h2)
    have h1_le : (1 : ℝ) ≤ P.real B_0 + P.real E_lo + P.real E_hi := by
      have h_u := probReal_univ (μ := P)
      have h_m := measureReal_mono (μ := P) huniv
      have h_u1 := measureReal_union_le (μ := P) (B_0 ∪ E_lo) E_hi
      have h_u2 := measureReal_union_le (μ := P) B_0 E_lo
      linarith
    have ht_gt : (r₁ : ℝ) + (d₂ : ℝ) + 2 ≤ t_exp := by
      have hN_ineq : 144 * M_bud * (r₁ + d₂ + 2) ≤ N := by omega
      have hN_cast : (144 * M_bud * (r₁ + d₂ + 2) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ineq
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < 144 * (M_bud : ℝ))).mpr (by linarith)
    have hexp_gt : (r₁ : ℝ) + ((d₂ + 1 : ℕ) : ℝ) < Real.exp t_exp := by
      push_cast; linarith [Real.add_one_le_exp t_exp]
    have hprod_lt_one : ((r₁ : ℝ) + ((d₂ + 1 : ℕ) : ℝ)) * Real.exp (-t_exp) < 1 := by
      calc ((r₁ : ℝ) + ((d₂ + 1 : ℕ) : ℝ)) * Real.exp (-t_exp)
          < Real.exp t_exp * Real.exp (-t_exp) := mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith [hB0_zero, hlo, hup, show ((r₁ : ℝ) + ((d₂ + 1 : ℕ) : ℝ)) * Real.exp (-t_exp) =
      (r₁ : ℝ) * Real.exp (-t_exp) + ((d₂ + 1 : ℕ) : ℝ) * Real.exp (-t_exp) by ring]
  obtain ⟨y, hy_B0, hy_lo, hy_hi⟩ := hexists_y
  refine ⟨y, fun i ↦ u_vec (y i), fun i ↦ w_vec (y i), fun i ↦ ?_, fun i z₁ ↦ hu_quad (y i) z₁,
    fun i ↦ hw_quad_zero (y i), fun i c ↦ hw_quad_tail (y i) c, fun z₁ ↦ ?_, fun z₂ ↦ ?_,
    fun i ↦ hu_budget (y i), fun i ↦ hw_budget (y i)⟩
  · have hi : ¬ (y i ∈ E_bad ∨ ρ (y i) ≤ 0) := fun h ↦ hy_B0 ⟨i, h⟩
    push Not at hi; exact hi
  · have hmin : (3 / 4 : ℝ) ≤ (Matrix.isHermitian_sum_of_nonneg hX₁_nn y).minEigenvalue := by
      have hnot : ¬ (Matrix.isHermitian_sum_of_nonneg hX₁_nn y).minEigenvalue ≤
          (1 - 1 / 4 : ℝ) * 1 := hy_lo
      linarith
    let z₁_e : EuclideanSpace 𝕜 (Fin r₁) := WithLp.toLp 2 z₁
    calc (3 / 4 : ℝ) * ∑ a : Fin r₁, ‖z₁ a‖ ^ 2
        = (3 / 4 : ℝ) * ‖z₁_e‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
      _ ≤ (Matrix.isHermitian_sum_of_nonneg hX₁_nn y).minEigenvalue * ‖z₁_e‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
      _ ≤ RCLike.re ⟪z₁_e, (∑ i : Fin N, X₁ i y).toEuclideanLin z₁_e⟫_𝕜 :=
          (Matrix.isHermitian_sum_of_nonneg hX₁_nn y).minEigenvalue_mul_norm_sq_le_re_inner z₁_e
      _ = ∑ i : Fin N, ‖star (u_vec (y i)) ⬝ᵥ z₁‖ ^ 2 :=
          re_inner_sum_vecMulVec_eq (fun i ↦ u_vec (y i)) z₁
  · have hmax : (Matrix.isHermitian_sum_of_nonneg hX₂_nn y).maxEigenvalue ≤ (5 / 4 : ℝ) := by
      have hnot : ¬ (1 + 1 / 4 : ℝ) * 1 ≤
          (Matrix.isHermitian_sum_of_nonneg hX₂_nn y).maxEigenvalue := hy_hi
      linarith
    let z₂_e : EuclideanSpace 𝕜 (Fin (d₂ + 1)) := WithLp.toLp 2 z₂
    calc ∑ i : Fin N, ‖star (w_vec (y i)) ⬝ᵥ z₂‖ ^ 2
        = RCLike.re ⟪z₂_e, (∑ i : Fin N, X₂ i y).toEuclideanLin z₂_e⟫_𝕜 :=
          (re_inner_sum_vecMulVec_eq (fun i ↦ w_vec (y i)) z₂).symm
      _ ≤ (Matrix.isHermitian_sum_of_nonneg hX₂_nn y).maxEigenvalue * ‖z₂_e‖ ^ 2 :=
          (Matrix.isHermitian_sum_of_nonneg hX₂_nn y).re_inner_le_maxEigenvalue_mul_norm_sq z₂_e
      _ ≤ (5 / 4 : ℝ) * ‖z₂_e‖ ^ 2 := mul_le_mul_of_nonneg_right hmax (sq_nonneg _)
      _ = (5 / 4 : ℝ) * ∑ b : Fin (d₂ + 1), ‖z₂ b‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]

end TwoBlockDiscretization

/-! ### 4. Exact Recovery and Discretization Witnesses on `EuclideanSpace 𝕜 (Fin d)` -/

section EuclideanWitnesses

private lemma orthonormal_euclideanSpace_single_lpTwoCount (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    Orthonormal 𝕜 (fun a : Fin d ↦
      euclideanSpaceLpTwoCountLI 𝕜 d (EuclideanSpace.single a (1 : 𝕜))) := by
  have hb : Orthonormal 𝕜 (fun a : Fin d ↦ EuclideanSpace.single a (1 : 𝕜)) := by
    convert (EuclideanSpace.basisFun (Fin d) 𝕜).orthonormal with a
    ext i
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  exact (euclideanSpaceLpTwoCountLI 𝕜 d).toLinearIsometry.orthonormal_comp_iff.mpr hb

/-- **Exact zero-residual weighted least-squares recovery on `EuclideanSpace 𝕜 (Fin d)`**: for
every `d : ℕ`, the canonical coordinate basis on `(Fin d, Measure.count)` with nodes `x s = s` and
unit weights `lam s = 1` satisfies the isometric frame identity (`c₁ = 1`), and the weighted
least-squares recovery vectors of `exists_weightedLeastSquares_functionSpaceL2_recovery`
reconstruct every `f : EuclideanSpace 𝕜 (Fin d)` with zero residual. -/
theorem exists_weightedLeastSquares_euclideanSpace_exact (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    let φ : Fin d → Lp 𝕜 2 (Measure.count : Measure (Fin d)) :=
      fun a ↦ euclideanSpaceLpTwoCountLI 𝕜 d (EuclideanSpace.single a (1 : 𝕜))
    let φ_fn : Fin d → Fin d → 𝕜 := fun a ↦ Pi.single a (1 : 𝕜)
    Orthonormal 𝕜 φ ∧
      (∀ z : Fin d → 𝕜,
        ∑ a : Fin d, ‖z a‖ ^ 2 = ∑ s : Fin d, ‖∑ a : Fin d, z a * φ_fn a s‖ ^ 2) ∧
      ∃ ψ_rec : Fin d → Lp 𝕜 2 (Measure.count : Measure (Fin d)),
        ∀ f : EuclideanSpace 𝕜 (Fin d),
          ∑ s : Fin d, f.ofLp s • ψ_rec s =
            FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := EuclideanSpace 𝕜 (Fin d)) (D := Fin d)
              (μ := Measure.count) f := by
  intro φ φ_fn
  have hφ_orth : Orthonormal 𝕜 φ := orthonormal_euclideanSpace_single_lpTwoCount 𝕜 d
  have hsum_single : ∀ (z : Fin d → 𝕜) (s : Fin d), ∑ a : Fin d, z a * φ_fn a s = z s := by
    intro z s
    rw [Finset.sum_eq_single s]
    · simp [φ_fn]
    · intro a _ has; simp [φ_fn, Pi.single_eq_of_ne' has]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hframe_eq : ∀ z : Fin d → 𝕜,
      ∑ a : Fin d, ‖z a‖ ^ 2 = ∑ s : Fin d, ‖∑ a : Fin d, z a * φ_fn a s‖ ^ 2 := fun z ↦ by
    simp_rw [hsum_single]
  refine ⟨hφ_orth, hframe_eq, ?_⟩
  obtain ⟨ψ_rec, hψ⟩ := exists_weightedLeastSquares_functionSpaceL2_recovery
    (F := EuclideanSpace 𝕜 (Fin d)) hφ_orth φ_fn id (lam := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    zero_lt_one (fun z ↦ by simp [← hframe_eq z])
  refine ⟨ψ_rec, fun f ↦ ?_⟩
  let f_lp := FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := EuclideanSpace 𝕜 (Fin d)) (D := Fin d)
    (μ := Measure.count) f
  have hinner : ∀ a : Fin d, ⟪φ a, f_lp⟫_𝕜 = f.ofLp a := fun a ↦ by
    have hι : f_lp = euclideanSpaceLpTwoCountLI 𝕜 d f := by
      dsimp only [f_lp]; rw [toLpCLM_euclideanSpace]; rfl
    rw [hι, (euclideanSpaceLpTwoCountLI 𝕜 d).inner_map_map]
    simp [EuclideanSpace.inner_single_left]
  have hproj : ∑ a : Fin d, ⟪φ a, f_lp⟫_𝕜 • φ a = f_lp := by
    have hf_sum : f = ∑ a : Fin d, f.ofLp a • EuclideanSpace.single a (1 : 𝕜) := by
      ext s; simp [Pi.single_apply]
    simp_rw [hinner]
    dsimp only [f_lp]
    rw [toLpCLM_euclideanSpace]
    conv_rhs => rw [hf_sum]
    simp [φ, map_sum, map_smul]
  have hspec : ‖f_lp - ∑ s : Fin d, f.ofLp s • ψ_rec s‖ ^ 2 ≤
      ‖f_lp - ∑ a : Fin d, ⟪φ a, f_lp⟫_𝕜 • φ a‖ ^ 2 +
        (1 : ℝ)⁻¹ * ∑ s : Fin d, 1 * ‖f.ofLp s - ∑ a : Fin d, ⟪φ a, f_lp⟫_𝕜 * φ_fn a s‖ ^ 2 := by
    simpa only [id_eq, coeCLM_euclideanSpace_apply] using hψ f
  have hrhs0 : ‖f_lp - ∑ a : Fin d, ⟪φ a, f_lp⟫_𝕜 • φ a‖ ^ 2 +
      (1 : ℝ)⁻¹ * ∑ s : Fin d, 1 * ‖f.ofLp s - ∑ a : Fin d, ⟪φ a, f_lp⟫_𝕜 * φ_fn a s‖ ^ 2 = 0 := by
    rw [hproj, sub_self]
    simp_rw [hinner, hsum_single, sub_self]
    simp
  have hnorm0 : ‖f_lp - ∑ s : Fin d, f.ofLp s • ψ_rec s‖ = 0 := by
    nlinarith [hspec.trans_eq hrhs0, norm_nonneg (f_lp - ∑ s : Fin d, f.ofLp s • ψ_rec s)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

/-- **Concrete two-block Matrix Chernoff discretization witness on `EuclideanSpace 𝕜 (Fin d)`**:
for every `d ≥ 1`, the canonical coordinate basis `φ = ψ`, unit weights `γ = 1` (`M_bud = d`),
constant envelope `η = 1` (`E_bound = d`), and `E_bad = ∅` on `(Fin d, Measure.count)` satisfy all
hypotheses of `exists_twoBlock_matrixChernoff_discretization`, yielding a threshold `N₀ : ℕ` and a
strictly positive density `ρ : Fin d → ℝ` realizing simultaneous `(3 / 4)` lower and `(5 / 4)`
upper spectral discretization for all `N ≥ max N₀ 1`. -/
theorem exists_twoBlock_discretization_euclideanSpace (𝕜 : Type*) [RCLike 𝕜] {d : ℕ}
    (hd : 1 ≤ d) :
    let φ_fn : Fin d → Fin d → 𝕜 := fun a ↦ Pi.single a (1 : 𝕜)
    ∃ (N₀ : ℕ) (ρ : Fin d → ℝ),
      (∀ s : Fin d, 0 < ρ s) ∧
      ∀ {N : ℕ}, max N₀ 1 ≤ N →
        ∃ (y : Fin N → Fin d) (u : Fin N → Fin d → 𝕜) (w : Fin N → Fin (d + 1) → 𝕜),
          (∀ (i : Fin N) (z₁ : Fin d → 𝕜),
            ‖star (u i) ⬝ᵥ z₁‖ ^ 2 =
              ((N : ℝ) * ρ (y i))⁻¹ * ‖∑ a : Fin d, z₁ a * φ_fn a (y i)‖ ^ 2) ∧
          (∀ i : Fin N,
            ‖star (w i) ⬝ᵥ Pi.single (0 : Fin (d + 1)) (1 : 𝕜)‖ ^ 2 =
              ((N : ℝ) * ρ (y i))⁻¹ * ((2 * (d : ℝ))⁻¹)) ∧
          (∀ (i : Fin N) (c : Fin d → 𝕜),
            ‖star (w i) ⬝ᵥ Fin.cons (0 : 𝕜) c‖ ^ 2 =
              ((N : ℝ) * ρ (y i))⁻¹ * ((1 / 2 : ℝ) * ‖c (y i)‖ ^ 2)) ∧
          (∀ z₁ : Fin d → 𝕜,
            (3 / 4 : ℝ) * ∑ a : Fin d, ‖z₁ a‖ ^ 2 ≤
              ∑ i : Fin N, ‖star (u i) ⬝ᵥ z₁‖ ^ 2) ∧
          (∀ z₂ : Fin (d + 1) → 𝕜,
            ∑ i : Fin N, ‖star (w i) ⬝ᵥ z₂‖ ^ 2 ≤
              (5 / 4 : ℝ) * ∑ b : Fin (d + 1), ‖z₂ b‖ ^ 2) ∧
          (∀ i : Fin N, ∑ a : Fin d, ‖u i a‖ ^ 2 ≤ (3 * (d : ℝ)) / (N : ℝ)) ∧
          (∀ i : Fin N, ∑ b : Fin (d + 1), ‖w i b‖ ^ 2 ≤ (3 * (d : ℝ)) / (N : ℝ)) := by
  intro φ_fn
  let φ : Fin d → Lp 𝕜 2 (Measure.count : Measure (Fin d)) :=
    fun a ↦ euclideanSpaceLpTwoCountLI 𝕜 d (EuclideanSpace.single a (1 : 𝕜))
  have hφ_orth : Orthonormal 𝕜 φ := orthonormal_euclideanSpace_single_lpTwoCount 𝕜 d
  have hφ_meas : ∀ a : Fin d, Measurable (φ_fn a) := fun a ↦ measurable_of_countable (φ_fn a)
  have hφ_ae : ∀ a : Fin d, (φ a : Fin d → 𝕜) =ᵐ[Measure.count] φ_fn a := fun a ↦ by
    filter_upwards with s
    rw [coeFn_euclideanSpaceLpTwoCountLI]
    simp [φ_fn, Pi.single_apply]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hη_int : Integrable (fun _ : Fin d ↦ (1 : ℝ)) (Measure.count : Measure (Fin d)) :=
    integrable_const (1 : ℝ)
  have hη_integral : ∫ _ : Fin d, (1 : ℝ) ∂(Measure.count : Measure (Fin d)) ≤ (d : ℝ) := by
    simp [integral_const, Measure.real]
  obtain ⟨N₀, ρ, hdisc⟩ := exists_twoBlock_matrixChernoff_discretization
    (μ := (Measure.count : Measure (Fin d))) hd le_rfl
    hφ_orth hφ_meas hφ_ae hφ_orth hφ_meas hφ_ae
    (γ := fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (by simp)
    (η := fun _ ↦ 1) (E_bound := (d : ℝ)) measurable_const (fun _ ↦ zero_le_one)
    hη_int hd_pos hη_integral (E_bad := ∅) MeasurableSet.empty measure_empty
  have hsum_single : ∀ (c : Fin d → 𝕜) (s : Fin d),
      ∑ j : Fin d, c j * ((1 : ℝ) • φ_fn j s) = c s := fun c s ↦ by
    rw [Finset.sum_eq_single s]
    · simp [φ_fn]
    · intro j _ hjs; simp [φ_fn, Pi.single_eq_of_ne' hjs]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hρ_pos : ∀ s : Fin d, 0 < ρ s := fun s ↦ by
    obtain ⟨y, u, _, hy_reg, hu_quad, _, _, hu_lo, _, _, _⟩ :=
      hdisc (N := max N₀ 1) (le_max_left N₀ 1) (lt_of_lt_of_le Nat.one_pos (le_max_right N₀ 1))
    have hlo_s := hu_lo (Pi.single s (1 : 𝕜))
    have hlhs : ∑ a : Fin d, ‖Pi.single (M := fun _ : Fin d ↦ 𝕜) s (1 : 𝕜) a‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro a _ has; simp [Pi.single_eq_of_ne has]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [hlhs, mul_one] at hlo_s
    have hexists_i : ∃ i : Fin (max N₀ 1), y i = s := by
      by_contra! hne
      have hrhs_zero : ∑ i : Fin (max N₀ 1),
          ‖star (u i) ⬝ᵥ Pi.single (M := fun _ : Fin d ↦ 𝕜) s (1 : 𝕜)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [hu_quad i (Pi.single s (1 : 𝕜))]
          have hsum0 : ∑ a : Fin d,
              Pi.single (M := fun _ : Fin d ↦ 𝕜) s (1 : 𝕜) a * φ_fn a (y i) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by
              rcases eq_or_ne a s with rfl | has
              · simp [φ_fn, Pi.single_eq_of_ne (hne i)]
              · simp [Pi.single_eq_of_ne has]
          simp [hsum0]
      linarith
    obtain ⟨i, rfl⟩ := hexists_i
    exact (hy_reg i).2
  refine ⟨N₀, ρ, hρ_pos, fun {N} hN ↦ ?_⟩
  obtain ⟨y, u, w, _, hu_quad, hw_zero, hw_tail, hu_lo, hw_hi, hu_b, hw_b⟩ :=
    hdisc ((le_max_left N₀ 1).trans hN) (lt_of_lt_of_le Nat.one_pos ((le_max_right N₀ 1).trans hN))
  exact ⟨y, u, w, hu_quad, fun i ↦ by simpa [one_div] using hw_zero i,
    fun i c ↦ by simpa only [hsum_single] using hw_tail i c, hu_lo, hw_hi,
    fun i ↦ by simpa using hu_b i, fun i ↦ by simpa using hw_b i⟩

end EuclideanWitnesses

end MeasureTheory
