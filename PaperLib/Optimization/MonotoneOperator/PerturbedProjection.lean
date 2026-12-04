/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.SaddlePoint
public import TauCeti.Analysis.Convex.Strong

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Perturbed Projected Forward Iterations and Product-Space Saddle-Point Operators

Quantitative contraction, neighborhood-convergence, and primal-dual saddle-point operator theory
for exact and additively perturbed projected forward schemes on real Hilbert spaces, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Affine contraction recurrences & asymptotic neighborhood bounds**:
   discrete convolution bound, uniform geometric-sum bound, asymptotic `Filter.limsup`
   neighborhood bound, and exact limit / `Filter.limsup` equality attainment at constant forcing.
2. **Exact projected forward step (Koshal–Nedić–Shanbhag)**:
   one-step squared-norm contraction towards a Stampacchia variational inequality solution for
   strongly monotone Lipschitz operators on nonempty closed convex subsets of real Hilbert spaces,
   and optimal step-size contraction at `γ = μ / L ^ 2`.
3. **Perturbed projected forward step & neighborhood convergence**:
   parametric Young-inequality contraction bounds under additive operator perturbations, canonical
   balanced bound (`c₁ = μ / 2`, `c₀ = 1`), feasibility invariance, finite-horizon iterate bound,
   and asymptotic neighborhood bound for step sizes `2 * γ * L ^ 2 < μ`.
4. **Product-space saddle-point operator bridge**:
   `L²`-product constraint set `MonotoneOperator.saddleSet` and primal-dual operator
   `MonotoneOperator.saddleOp` on `WithLp 2 (E × F)`, coordinatewise splitting of
   `Optimization.metricProj`, strong monotonicity for strongly convex-strongly concave
   differentiable Lagrangians, variational inequality equivalence with `IsSaddlePointOn`, and
   unique saddle-point existence.
5. **Bilinear-quadratic saddle-point and sharpness witnesses**:
   concrete strongly convex-strongly concave bilinearly coupled Lagrangian on `[-1, 1] × [0, ∞)`
   and constant-forcing sharpness of the affine recurrence `limsup` bound.

## Main definitions

- `MonotoneOperator.saddleSet`, `MonotoneOperator.saddleOp`
- `MonotoneOperator.bilinearQuadLagrangian`, `MonotoneOperator.bilinearQuadGradX`,
  `MonotoneOperator.bilinearQuadGradY`

## Main results

- Affine recurrences: `MonotoneOperator.le_pow_mul_add_sum_of_affine_recurrence`,
  `MonotoneOperator.le_pow_mul_add_div_of_affine_recurrence`,
  `MonotoneOperator.limsup_le_of_affine_recurrence`,
  `MonotoneOperator.limsup_eq_of_affine_recurrence_eq`
- Exact & perturbed projected forward steps: `MonotoneOperator.norm_metricProj_sub_smul_sq_le`,
  `MonotoneOperator.norm_metricProj_sub_smul_sq_le_opt`,
  `MonotoneOperator.norm_metricProj_sub_smul_add_sq_le_young_sharp`,
  `MonotoneOperator.norm_metricProj_sub_smul_add_sq_le_young`,
  `MonotoneOperator.norm_metricProj_sub_smul_add_sq_le`,
  `MonotoneOperator.mem_of_perturbed_proj_iter`,
  `MonotoneOperator.norm_sub_sq_le_of_perturbed_proj_iter`,
  `MonotoneOperator.limsup_norm_sq_le_of_perturbed_proj_iter`
- Saddle-point operator bridge: `MonotoneOperator.metricProj_saddleSet`,
  `MonotoneOperator.isStronglyMonotoneOperatorOn_saddleOp`,
  `MonotoneOperator.isVariationalInequalitySol_saddleOp_iff_isSaddlePointOn_of_convexOn`,
  `MonotoneOperator.isVariationalInequalitySol_saddleOp_iff_isSaddlePointOn`,
  `MonotoneOperator.existsUnique_isSaddlePointOn_of_strongConvex_strongConcave`
- Witnesses: `MonotoneOperator.bilinearQuadSaddle_witness`,
  `MonotoneOperator.affine_recurrence_limsup_sharpness_witness`

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017,
  ISBN 978-3-319-48310-8, doi:10.1007/978-3-319-48311-5.
* J. Koshal, A. Nedić, and U. V. Shanbhag, *Multiuser optimization: distributed algorithms and
  error analysis*, SIAM Journal on Optimization **21** (2011), no. 3, 1046–1081.
* J.-L. Lions and G. Stampacchia, *Variational inequalities*, Communications on Pure and Applied
  Mathematics **20** (1967), no. 3, 493–519.

## Tags

projected forward method, perturbed iteration, variational inequality, saddle point, strong
monotonicity, Hilbert space
-/

public section

open Filter Finset Set
open scoped InnerProductSpace NNReal Topology

namespace MonotoneOperator

/-! ### Affine Contraction Recurrence and Asymptotic Neighborhood Bound -/

section AffineRecurrence

/-- Discrete convolution bound for a scalar affine contraction recurrence: if `0 ≤ q`, `0 ≤ C`,
and `u (k + 1) ≤ q * u k + C * E k` for all `k : ℕ`, then
`u k ≤ q ^ k * u 0 + C * ∑ l ∈ Finset.range k, q ^ (k - 1 - l) * E l` for every `k : ℕ`. -/
theorem le_pow_mul_add_sum_of_affine_recurrence {u E : ℕ → ℝ} {q C : ℝ} (hq : 0 ≤ q)
    (hC : 0 ≤ C) (hrec : ∀ k, u (k + 1) ≤ q * u k + C * E k) (k : ℕ) :
    u k ≤ q ^ k * u 0 + C * ∑ l ∈ Finset.range k, q ^ (k - 1 - l) * E l := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : q * (∑ l ∈ Finset.range k, q ^ (k - 1 - l) * E l) + E k ≤
        ∑ l ∈ Finset.range (k + 1), q ^ (k - l) * E l := by
      refine le_of_eq ?_
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlk : l + 1 ≤ k := Finset.mem_range.mp hl
      have hsub : k - l = (k - 1 - l) + 1 := by omega
      rw [hsub, pow_succ', mul_assoc]
    calc u (k + 1)
        ≤ q * u k + C * E k := hrec k
      _ ≤ q * (q ^ k * u 0 + C * ∑ l ∈ Finset.range k, q ^ (k - 1 - l) * E l) + C * E k :=
          add_le_add (mul_le_mul_of_nonneg_left ih hq) le_rfl
      _ = q ^ (k + 1) * u 0 +
            C * (q * (∑ l ∈ Finset.range k, q ^ (k - 1 - l) * E l) + E k) := by
          rw [pow_succ']
          ring
      _ ≤ q ^ (k + 1) * u 0 + C * ∑ l ∈ Finset.range (k + 1), q ^ (k + 1 - 1 - l) * E l :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (by simpa using hsum) hC)

/-- Geometric-series bound for a scalar affine contraction recurrence with uniformly bounded
forcing: if `0 ≤ q < 1`, `0 ≤ C`, `0 ≤ Ebar`, `E k ≤ Ebar` for all `k`, and
`u (k + 1) ≤ q * u k + C * E k` for all `k`, then
`u k ≤ q ^ k * u 0 + (C / (1 - q)) * Ebar` for every `k : ℕ`. -/
theorem le_pow_mul_add_div_of_affine_recurrence {u E : ℕ → ℝ} {q C Ebar : ℝ} (hq : 0 ≤ q)
    (hq1 : q < 1) (hC : 0 ≤ C) (hEbar : 0 ≤ Ebar) (hE : ∀ k, E k ≤ Ebar)
    (hrec : ∀ k, u (k + 1) ≤ q * u k + C * E k) (k : ℕ) :
    u k ≤ q ^ k * u 0 + (C / (1 - q)) * Ebar := by
  have hconv := le_pow_mul_add_sum_of_affine_recurrence hq hC hrec k
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hsum_le : ∑ l ∈ Finset.range k, q ^ (k - 1 - l) * E l ≤
      (∑ l ∈ Finset.range k, q ^ (k - 1 - l)) * Ebar := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hE l) (pow_nonneg hq _)
  have hreflect : ∑ l ∈ Finset.range k, q ^ (k - 1 - l) = ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_range_reflect (fun i ↦ q ^ i) k
  have hgeom : ∑ i ∈ Finset.range k, q ^ i ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq1.ne, show (q ^ k - 1) / (q - 1) = (1 - q ^ k) / (1 - q) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq k]) h1q.le
  have hprod : ∑ l ∈ Finset.range k, q ^ (k - 1 - l) * E l ≤ (1 / (1 - q)) * Ebar := by
    rw [hreflect] at hsum_le
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hgeom hEbar)
  calc u k
      ≤ q ^ k * u 0 + C * ∑ l ∈ Finset.range k, q ^ (k - 1 - l) * E l := hconv
    _ ≤ q ^ k * u 0 + C * ((1 / (1 - q)) * Ebar) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hprod hC)
    _ = q ^ k * u 0 + (C / (1 - q)) * Ebar := by ring

/-- Asymptotic neighborhood bound for a nonnegative affine contraction recurrence: if `0 ≤ q < 1`,
`0 ≤ C`, `0 ≤ Ebar`, `0 ≤ u k`, `E k ≤ Ebar`, and `u (k + 1) ≤ q * u k + C * E k` for all `k : ℕ`,
then `Filter.limsup u Filter.atTop ≤ (C / (1 - q)) * Ebar`. -/
theorem limsup_le_of_affine_recurrence {u E : ℕ → ℝ} {q C Ebar : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hC : 0 ≤ C) (hEbar : 0 ≤ Ebar) (hu : ∀ k, 0 ≤ u k) (hE : ∀ k, E k ≤ Ebar)
    (hrec : ∀ k, u (k + 1) ≤ q * u k + C * E k) :
    Filter.limsup u Filter.atTop ≤ (C / (1 - q)) * Ebar := by
  set B : ℕ → ℝ := fun k ↦ q ^ k * u 0 + (C / (1 - q)) * Ebar
  have hB_lim : Tendsto B atTop (𝓝 ((C / (1 - q)) * Ebar)) := by
    have hpow : Tendsto (fun k : ℕ ↦ q ^ k * u 0) atTop (𝓝 (0 * u 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (u 0)
    simpa [B] using hpow.add_const ((C / (1 - q)) * Ebar)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
    IsCoboundedUnder.of_frequently_ge (a := 0) (Eventually.of_forall hu).frequently
  have hle : ∀ᶠ k in atTop, u k ≤ B k :=
    Eventually.of_forall (le_pow_mul_add_div_of_affine_recurrence hq hq1 hC hEbar hE hrec)
  exact (limsup_le_limsup hle hcobdd hB_lim.isBoundedUnder_le).trans_eq hB_lim.limsup_eq

/-- Exact limit and `Filter.limsup` attainment for a constant-forcing affine recurrence: if
`0 ≤ q < 1` and `u (k + 1) = q * u k + C * Ebar` for all `k : ℕ`, then `u` converges to
`(C / (1 - q)) * Ebar` and `Filter.limsup u Filter.atTop = (C / (1 - q)) * Ebar`. -/
theorem limsup_eq_of_affine_recurrence_eq {u : ℕ → ℝ} {q C Ebar : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hrec : ∀ k, u (k + 1) = q * u k + C * Ebar) :
    Tendsto u atTop (𝓝 ((C / (1 - q)) * Ebar)) ∧
      Filter.limsup u Filter.atTop = (C / (1 - q)) * Ebar := by
  set L := (C / (1 - q)) * Ebar
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hclosed : ∀ k : ℕ, u k = q ^ k * (u 0 - L) + L := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hrec k, ih, pow_succ']
      dsimp only [L]
      field_simp [h1q]
      ring
  have htend : Tendsto u atTop (𝓝 L) := by
    have hpow : Tendsto (fun k : ℕ ↦ q ^ k * (u 0 - L) + L) atTop (𝓝 (0 * (u 0 - L) + L)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (u 0 - L)).add_const L
    rw [zero_mul, zero_add] at hpow
    exact hpow.congr fun k ↦ (hclosed k).symm
  exact ⟨htend, htend.limsup_eq⟩

end AffineRecurrence

/-! ### Exact and Perturbed Projected Forward Steps on Hilbert Spaces -/

section ProjectedForward

private lemma modulus_le_lipschitz_of_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {Φ : E → E} {μ L : ℝ}
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K μ Φ)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y) :
    μ ≤ L := by
  have hd_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hne
  have h1 : μ * ‖x - y‖ ^ 2 ≤ ‖Φ x - Φ y‖ * ‖x - y‖ :=
    (hstrong x hx y hy).trans (real_inner_le_norm _ _)
  have h2 : ‖Φ x - Φ y‖ * ‖x - y‖ ≤ L * ‖x - y‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (hlip x hx y hy) hd_pos.le
    linarith [sq ‖x - y‖]
  exact le_of_mul_le_mul_right (h1.trans h2) (sq_pos_of_pos hd_pos)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma metricProj_fixed_of_isVariationalInequalitySol {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {Φ : H → H} {zStar : H}
    (hsol : GameTheory.IsVariationalInequalitySol K Φ zStar) {γ : ℝ} (hγ : 0 < γ) :
    Optimization.metricProj K (zStar - γ • Φ zStar) = zStar := by
  rw [Optimization.metricProj_eq_hilbertProjection hne hclosed hconv]
  exact (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
    hne hclosed.isComplete hconv hγ).mp hsol

private lemma norm_metricProj_sub_isVariationalInequalitySol_sq_le {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {Φ : H → H} {zStar : H}
    (hsol : GameTheory.IsVariationalInequalitySol K Φ zStar) {γ : ℝ} (hγ : 0 < γ) (z w : H) :
    ‖Optimization.metricProj K (z - γ • w) - zStar‖ ^ 2 ≤
      ‖(z - zStar) - γ • (w - Φ zStar)‖ ^ 2 := by
  have hfix := metricProj_fixed_of_isVariationalInequalitySol hne hclosed hconv hsol hγ
  have hlip := (Optimization.lipschitzWith_one_metricProj K).dist_le_mul
    (z - γ • w) (zStar - γ • Φ zStar)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  rw [hfix, show (z - γ • w) - (zStar - γ • Φ zStar) = (z - zStar) - γ • (w - Φ zStar) by
    rw [smul_sub]; abel] at hlip
  exact pow_le_pow_left₀ (norm_nonneg _) hlip 2

/-- **Exact projected forward step contraction** (Koshal–Nedić–Shanbhag): if `K` is a nonempty
closed convex subset of a real Hilbert space `H`, `Φ : H → H` is `μ`-strongly monotone and
`L`-Lipschitz (`0 ≤ L`) on `K`, and `zStar` solves `VI(K, Φ)`, then for every `z ∈ K` and `0 < γ`,
`‖metricProj K (z - γ • Φ z) - zStar‖ ^ 2 ≤ (1 - 2 * γ * μ + γ ^ 2 * L ^ 2) * ‖z - zStar‖ ^ 2`. -/
theorem norm_metricProj_sub_smul_sq_le {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {Φ : H → H} {μ L : ℝ} (hL0 : 0 ≤ L)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K μ Φ)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖)
    {zStar : H} (hsol : GameTheory.IsVariationalInequalitySol K Φ zStar)
    {z : H} (hz : z ∈ K) {γ : ℝ} (hγ : 0 < γ) :
    ‖Optimization.metricProj K (z - γ • Φ z) - zStar‖ ^ 2 ≤
      (1 - 2 * γ * μ + γ ^ 2 * L ^ 2) * ‖z - zStar‖ ^ 2 := by
  have hproj := norm_metricProj_sub_isVariationalInequalitySol_sq_le
    hne hclosed hconv hsol hγ z (Φ z)
  have hexp : ‖(z - zStar) - γ • (Φ z - Φ zStar)‖ ^ 2 =
      ‖z - zStar‖ ^ 2 - 2 * (γ * ⟪Φ z - Φ zStar, z - zStar⟫_ℝ) +
        γ ^ 2 * ‖Φ z - Φ zStar‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (z - zStar),
      norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
  have hstr : μ * ‖z - zStar‖ ^ 2 ≤ ⟪Φ z - Φ zStar, z - zStar⟫_ℝ :=
    hstrong z hz zStar hsol.mem
  have hlip_sq : ‖Φ z - Φ zStar‖ ^ 2 ≤ L ^ 2 * ‖z - zStar‖ ^ 2 := by
    nlinarith [hlip z hz zStar hsol.mem, mul_nonneg hL0 (norm_nonneg (z - zStar)),
      norm_nonneg (Φ z - Φ zStar)]
  nlinarith [sq_nonneg γ]

/-- **Optimal step-size exact projected forward contraction**: setting `γ = μ / L ^ 2` for `0 < μ`
and `0 < L` yields
`‖metricProj K (z - (μ / L ^ 2) • Φ z) - zStar‖ ^ 2 ≤ (1 - μ ^ 2 / L ^ 2) * ‖z - zStar‖ ^ 2`. -/
theorem norm_metricProj_sub_smul_sq_le_opt {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {Φ : H → H} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K μ Φ)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖)
    {zStar : H} (hsol : GameTheory.IsVariationalInequalitySol K Φ zStar)
    {z : H} (hz : z ∈ K) :
    ‖Optimization.metricProj K (z - (μ / L ^ 2) • Φ z) - zStar‖ ^ 2 ≤
      (1 - μ ^ 2 / L ^ 2) * ‖z - zStar‖ ^ 2 := by
  have hγ : 0 < μ / L ^ 2 := div_pos hμ (sq_pos_of_pos hL)
  have hstep := norm_metricProj_sub_smul_sq_le hne hclosed hconv hL.le hstrong hlip hsol hz hγ
  have hcoef : 1 - 2 * (μ / L ^ 2) * μ + (μ / L ^ 2) ^ 2 * L ^ 2 = 1 - μ ^ 2 / L ^ 2 := by
    have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL.ne'
    field_simp [hL2]
    ring
  rwa [hcoef] at hstep

/-- **Sharp parametric perturbed projected forward bound**: for `z ∈ K`, additive error `e : H`,
step size `0 < γ`, and Young parameters `0 < c₀`, `0 < c₁`,
`‖metricProj K (z - γ • (Φ z + e)) - zStar‖ ^ 2` is bounded above by
`(1 + 2 * γ * (c₁ - μ) + γ ^ 2 * (1 + c₀) * L ^ 2) * ‖z - zStar‖ ^ 2 +`
`(γ / (2 * c₁) + γ ^ 2 * (1 + 1 / c₀)) * ‖e‖ ^ 2`. -/
theorem norm_metricProj_sub_smul_add_sq_le_young_sharp {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {Φ : H → H} {μ L : ℝ} (hL0 : 0 ≤ L)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K μ Φ)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖)
    {zStar : H} (hsol : GameTheory.IsVariationalInequalitySol K Φ zStar)
    {z : H} (hz : z ∈ K) (e : H) {γ c₀ c₁ : ℝ} (hγ : 0 < γ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ‖Optimization.metricProj K (z - γ • (Φ z + e)) - zStar‖ ^ 2 ≤
      (1 + 2 * γ * (c₁ - μ) + γ ^ 2 * (1 + c₀) * L ^ 2) * ‖z - zStar‖ ^ 2 +
        (γ / (2 * c₁) + γ ^ 2 * (1 + 1 / c₀)) * ‖e‖ ^ 2 := by
  have hproj := norm_metricProj_sub_isVariationalInequalitySol_sq_le
    hne hclosed hconv hsol hγ z (Φ z + e)
  set d := z - zStar
  set Δ := Φ z - Φ zStar
  have hrw : (z - zStar) - γ • (Φ z + e - Φ zStar) = d - γ • (Δ + e) := by
    dsimp only [d, Δ]; congr 2; abel
  rw [hrw] at hproj
  have hexp1 : ‖d - γ • (Δ + e)‖ ^ 2 =
      ‖d‖ ^ 2 - 2 * γ * ⟪Δ, d⟫_ℝ - 2 * γ * ⟪e, d⟫_ℝ + γ ^ 2 * ‖Δ + e‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, inner_add_right, real_inner_comm d Δ,
      real_inner_comm d e, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
    ring
  have hstr : μ * ‖d‖ ^ 2 ≤ ⟪Δ, d⟫_ℝ := hstrong z hz zStar hsol.mem
  have hyoung1 : -2 * ⟪e, d⟫_ℝ ≤ 2 * c₁ * ‖d‖ ^ 2 + (1 / (2 * c₁)) * ‖e‖ ^ 2 := by
    have hcs : -⟪e, d⟫_ℝ ≤ ‖e‖ * ‖d‖ := by
      have := real_inner_le_norm (-e) d
      rwa [inner_neg_left, norm_neg] at this
    have hsq : 0 ≤ (2 * c₁ * ‖d‖ - ‖e‖) ^ 2 := sq_nonneg _
    have hdiv : (2 * c₁ * ‖d‖ - ‖e‖) ^ 2 / (2 * c₁) =
        2 * c₁ * ‖d‖ ^ 2 - 2 * (‖e‖ * ‖d‖) + (1 / (2 * c₁)) * ‖e‖ ^ 2 := by
      field_simp [hc₁.ne']
      ring
    have hnn : 0 ≤ 2 * c₁ * ‖d‖ ^ 2 - 2 * (‖e‖ * ‖d‖) + (1 / (2 * c₁)) * ‖e‖ ^ 2 := by
      rw [← hdiv]
      exact div_nonneg hsq (by positivity)
    linarith
  have hyoung2 : ‖Δ + e‖ ^ 2 ≤ (1 + c₀) * ‖Δ‖ ^ 2 + (1 + 1 / c₀) * ‖e‖ ^ 2 := by
    have hexp2 : ‖Δ + e‖ ^ 2 = ‖Δ‖ ^ 2 + 2 * ⟪Δ, e⟫_ℝ + ‖e‖ ^ 2 := norm_add_sq_real Δ e
    have hcs : ⟪Δ, e⟫_ℝ ≤ ‖Δ‖ * ‖e‖ := real_inner_le_norm Δ e
    have hsq : 0 ≤ (c₀ * ‖Δ‖ - ‖e‖) ^ 2 := sq_nonneg _
    have hdiv : (c₀ * ‖Δ‖ - ‖e‖) ^ 2 / c₀ =
        c₀ * ‖Δ‖ ^ 2 - 2 * (‖Δ‖ * ‖e‖) + (1 / c₀) * ‖e‖ ^ 2 := by
      field_simp [hc₀.ne']
      ring
    have hnn : 0 ≤ c₀ * ‖Δ‖ ^ 2 - 2 * (‖Δ‖ * ‖e‖) + (1 / c₀) * ‖e‖ ^ 2 := by
      rw [← hdiv]
      exact div_nonneg hsq hc₀.le
    linarith
  have hlip_sq : ‖Δ‖ ^ 2 ≤ L ^ 2 * ‖d‖ ^ 2 := by
    nlinarith [hlip z hz zStar hsol.mem, mul_nonneg hL0 (norm_nonneg d), norm_nonneg Δ]
  have hstep1 : -2 * γ * ⟪e, d⟫_ℝ ≤
      2 * γ * c₁ * ‖d‖ ^ 2 + (γ / (2 * c₁)) * ‖e‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hyoung1 hγ.le
    linarith [show γ * (2 * c₁ * ‖d‖ ^ 2 + (1 / (2 * c₁)) * ‖e‖ ^ 2) =
      2 * γ * c₁ * ‖d‖ ^ 2 + (γ / (2 * c₁)) * ‖e‖ ^ 2 by ring]
  have hstep2 : γ ^ 2 * ‖Δ + e‖ ^ 2 ≤
      γ ^ 2 * (1 + c₀) * L ^ 2 * ‖d‖ ^ 2 + γ ^ 2 * (1 + 1 / c₀) * ‖e‖ ^ 2 := by
    have hΔL : (1 + c₀) * ‖Δ‖ ^ 2 ≤ (1 + c₀) * (L ^ 2 * ‖d‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hlip_sq (by linarith)
    have := mul_le_mul_of_nonneg_left (hyoung2.trans (add_le_add hΔL le_rfl)) (sq_nonneg γ)
    linarith
  nlinarith

/-- **Parametric perturbed projected forward bound**: for `z ∈ K`, additive error `e : H`, step
size `0 < γ`, and Young parameters `0 < c₀`, `0 < c₁`,
`‖metricProj K (z - γ • (Φ z + e)) - zStar‖ ^ 2` is bounded above by
`(1 + 2 * γ * (c₁ - μ) + γ ^ 2 * (1 + c₀) * L ^ 2) * ‖z - zStar‖ ^ 2 +`
`(2 * γ / c₁ + γ ^ 2 * (1 + 1 / c₀)) * ‖e‖ ^ 2`. -/
theorem norm_metricProj_sub_smul_add_sq_le_young {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {Φ : H → H} {μ L : ℝ} (hL0 : 0 ≤ L)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K μ Φ)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖)
    {zStar : H} (hsol : GameTheory.IsVariationalInequalitySol K Φ zStar)
    {z : H} (hz : z ∈ K) (e : H) {γ c₀ c₁ : ℝ} (hγ : 0 < γ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ‖Optimization.metricProj K (z - γ • (Φ z + e)) - zStar‖ ^ 2 ≤
      (1 + 2 * γ * (c₁ - μ) + γ ^ 2 * (1 + c₀) * L ^ 2) * ‖z - zStar‖ ^ 2 +
        (2 * γ / c₁ + γ ^ 2 * (1 + 1 / c₀)) * ‖e‖ ^ 2 := by
  refine (norm_metricProj_sub_smul_add_sq_le_young_sharp hne hclosed hconv hL0 hstrong hlip hsol
    hz e hγ hc₀ hc₁).trans ?_
  have hcoef : γ / (2 * c₁) ≤ 2 * γ / c₁ := by
    rw [div_le_div_iff₀ (by positivity) hc₁]
    nlinarith
  nlinarith [sq_nonneg ‖e‖]

/-- **Balanced perturbed projected forward bound** (`c₁ = μ / 2`, `c₀ = 1`): for `0 < μ`, `0 ≤ L`,
`z ∈ K`, `e : H`, and `0 < γ`,
`‖metricProj K (z - γ • (Φ z + e)) - zStar‖ ^ 2 ≤`
`(1 - γ * μ + 2 * γ ^ 2 * L ^ 2) * ‖z - zStar‖ ^ 2 + (4 * γ / μ + 2 * γ ^ 2) * ‖e‖ ^ 2`. -/
theorem norm_metricProj_sub_smul_add_sq_le {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {Φ : H → H} {μ L : ℝ} (hμ : 0 < μ) (hL0 : 0 ≤ L)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K μ Φ)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖)
    {zStar : H} (hsol : GameTheory.IsVariationalInequalitySol K Φ zStar)
    {z : H} (hz : z ∈ K) (e : H) {γ : ℝ} (hγ : 0 < γ) :
    ‖Optimization.metricProj K (z - γ • (Φ z + e)) - zStar‖ ^ 2 ≤
      (1 - γ * μ + 2 * γ ^ 2 * L ^ 2) * ‖z - zStar‖ ^ 2 +
        (4 * γ / μ + 2 * γ ^ 2) * ‖e‖ ^ 2 := by
  have hy := norm_metricProj_sub_smul_add_sq_le_young hne hclosed hconv hL0 hstrong hlip hsol
    hz e hγ one_pos (half_pos hμ)
  have hc1 : 1 + 2 * γ * (μ / 2 - μ) + γ ^ 2 * (1 + (1 : ℝ)) * L ^ 2 =
      1 - γ * μ + 2 * γ ^ 2 * L ^ 2 := by ring
  have hc2 : 2 * γ / (μ / 2) + γ ^ 2 * (1 + 1 / (1 : ℝ)) = 4 * γ / μ + 2 * γ ^ 2 := by
    field_simp [hμ.ne']
    ring
  rwa [hc1, hc2] at hy

/-- Feasibility of perturbed projected forward iterates: if `z 0 ∈ K` and
`z (k + 1) = metricProj K (z k - γ • (Φ (z k) + e k))` for all `k`, then `z k ∈ K` for all `k`. -/
theorem mem_of_perturbed_proj_iter {K : Set H} (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {Φ : H → H} {z e : ℕ → H} {γ : ℝ} (hz0 : z 0 ∈ K)
    (hiter : ∀ k, z (k + 1) = Optimization.metricProj K (z k - γ • (Φ (z k) + e k))) (k : ℕ) :
    z k ∈ K := by
  induction k with
  | zero => exact hz0
  | succ k _ =>
    rw [hiter k]
    exact Optimization.metricProj_mem ⟨z 0, hz0⟩ hclosed hconv _

/-- **Finite-horizon iterate bound for perturbed projected forward iterations**: if `z 0 ∈ K`,
`z (k + 1) = metricProj K (z k - γ • (Φ (z k) + e k))`, `0 < μ`, `0 ≤ L`, `0 < γ`,
`2 * γ * L ^ 2 < μ`, `0 ≤ Ebar`, and `‖e k‖ ^ 2 ≤ Ebar` for all `k`, then for every `k : ℕ`,
`‖z k - zStar‖ ^ 2 ≤`
`(max 0 (1 - γ * μ + 2 * γ ^ 2 * L ^ 2)) ^ k * ‖z 0 - zStar‖ ^ 2 +`
`((4 / μ + 2 * γ) / (μ - 2 * γ * L ^ 2)) * Ebar`, and when `¬ K.Subsingleton` (or `μ ≤ L`) the
contraction factor `1 - γ * μ + 2 * γ ^ 2 * L ^ 2` is positive so `max 0` may be omitted. -/
theorem norm_sub_sq_le_of_perturbed_proj_iter {K : Set H} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {Φ : H → H} {μ L : ℝ} (hμ : 0 < μ) (hL0 : 0 ≤ L)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K μ Φ)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖)
    {zStar : H} (hsol : GameTheory.IsVariationalInequalitySol K Φ zStar)
    {z e : ℕ → H} {γ Ebar : ℝ} (hz0 : z 0 ∈ K)
    (hiter : ∀ k, z (k + 1) = Optimization.metricProj K (z k - γ • (Φ (z k) + e k)))
    (hγ : 0 < γ) (hγ_step : 2 * γ * L ^ 2 < μ) (hEbar : 0 ≤ Ebar)
    (he : ∀ k, ‖e k‖ ^ 2 ≤ Ebar) (k : ℕ) :
    ‖z k - zStar‖ ^ 2 ≤
      (max 0 (1 - γ * μ + 2 * γ ^ 2 * L ^ 2)) ^ k * ‖z 0 - zStar‖ ^ 2 +
        ((4 / μ + 2 * γ) / (μ - 2 * γ * L ^ 2)) * Ebar := by
  have hz_mem : ∀ n, z n ∈ K := mem_of_perturbed_proj_iter hclosed hconv hz0 hiter
  have hdenom : 0 < μ - 2 * γ * L ^ 2 := sub_pos.mpr hγ_step
  have hcoef_nonneg : 0 ≤ ((4 / μ + 2 * γ) / (μ - 2 * γ * L ^ 2)) * Ebar :=
    mul_nonneg (div_nonneg (by positivity) hdenom.le) hEbar
  by_cases hsub : K.Subsingleton
  · have hzk : z k = zStar := hsub (hz_mem k) hsol.mem
    have hz0_eq : z 0 = zStar := hsub hz0 hsol.mem
    simp [hzk, hz0_eq, hcoef_nonneg]
  · obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hsub
    have hμL : μ ≤ L := modulus_le_lipschitz_of_ne hstrong hlip hx hy hxy
    set q := 1 - γ * μ + 2 * γ ^ 2 * L ^ 2
    have hq_pos : 0 < q := by
      have h2q : 2 - 4 * γ * L + 4 * γ ^ 2 * L ^ 2 ≤ 2 * q := by
        dsimp only [q]
        nlinarith [mul_le_mul_of_nonneg_left hμL hγ.le]
      nlinarith [sq_nonneg (1 - 2 * γ * L)]
    have hq_lt1 : q < 1 := by
      dsimp only [q]
      nlinarith
    have hmax_eq : max 0 q = q := max_eq_right hq_pos.le
    rw [hmax_eq]
    set C := 4 * γ / μ + 2 * γ ^ 2
    have hC_nonneg : 0 ≤ C := by dsimp only [C]; positivity
    have hrec : ∀ n, ‖z (n + 1) - zStar‖ ^ 2 ≤ q * ‖z n - zStar‖ ^ 2 + C * ‖e n‖ ^ 2 := by
      intro n
      rw [hiter n]
      exact norm_metricProj_sub_smul_add_sq_le ⟨z 0, hz0⟩ hclosed hconv hμ hL0 hstrong hlip hsol
        (hz_mem n) (e n) hγ
    have hbound := le_pow_mul_add_div_of_affine_recurrence (u := fun n ↦ ‖z n - zStar‖ ^ 2)
      (E := fun n ↦ ‖e n‖ ^ 2) hq_pos.le hq_lt1 hC_nonneg hEbar he hrec k
    have hratio : C / (1 - q) = (4 / μ + 2 * γ) / (μ - 2 * γ * L ^ 2) := by
      have h1q : 1 - q = γ * (μ - 2 * γ * L ^ 2) := by dsimp only [q]; ring
      have hC_eq : C = γ * (4 / μ + 2 * γ) := by dsimp only [C]; ring
      rw [h1q, hC_eq, mul_div_mul_left _ _ hγ.ne']
    rwa [hratio] at hbound

/-- **Asymptotic neighborhood convergence for perturbed projected forward iterations**: under the
same assumptions (`z 0 ∈ K`, `0 < μ`, `0 ≤ L`, `0 < γ`, `2 * γ * L ^ 2 < μ`, `0 ≤ Ebar`, and
`∀ k, ‖e k‖ ^ 2 ≤ Ebar`),
`Filter.limsup (fun k ↦ ‖z k - zStar‖ ^ 2) Filter.atTop ≤`
`((4 / μ + 2 * γ) / (μ - 2 * γ * L ^ 2)) * Ebar`. -/
theorem limsup_norm_sq_le_of_perturbed_proj_iter {K : Set H} (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {Φ : H → H} {μ L : ℝ} (hμ : 0 < μ) (hL0 : 0 ≤ L)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K μ Φ)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖)
    {zStar : H} (hsol : GameTheory.IsVariationalInequalitySol K Φ zStar)
    {z e : ℕ → H} {γ Ebar : ℝ} (hz0 : z 0 ∈ K)
    (hiter : ∀ k, z (k + 1) = Optimization.metricProj K (z k - γ • (Φ (z k) + e k)))
    (hγ : 0 < γ) (hγ_step : 2 * γ * L ^ 2 < μ) (hEbar : 0 ≤ Ebar)
    (he : ∀ k, ‖e k‖ ^ 2 ≤ Ebar) :
    Filter.limsup (fun k ↦ ‖z k - zStar‖ ^ 2) Filter.atTop ≤
      ((4 / μ + 2 * γ) / (μ - 2 * γ * L ^ 2)) * Ebar := by
  set q₀ := max 0 (1 - γ * μ + 2 * γ ^ 2 * L ^ 2)
  set R := ((4 / μ + 2 * γ) / (μ - 2 * γ * L ^ 2)) * Ebar
  have hq₀_nonneg : 0 ≤ q₀ := le_max_left _ _
  have hq₀_lt1 : q₀ < 1 := max_lt zero_lt_one (by nlinarith)
  set B : ℕ → ℝ := fun k ↦ q₀ ^ k * ‖z 0 - zStar‖ ^ 2 + R
  have hB_lim : Tendsto B atTop (𝓝 R) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀_nonneg hq₀_lt1).mul_const
      (‖z 0 - zStar‖ ^ 2)
    simpa [B] using hpow.add_const R
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖z k - zStar‖ ^ 2) :=
    IsCoboundedUnder.of_frequently_ge (a := 0) (Eventually.of_forall fun _ ↦ sq_nonneg _).frequently
  have hle : ∀ᶠ k in atTop, ‖z k - zStar‖ ^ 2 ≤ B k := Eventually.of_forall
    (norm_sub_sq_le_of_perturbed_proj_iter hclosed hconv hμ hL0 hstrong hlip hsol hz0 hiter
      hγ hγ_step hEbar he)
  exact (limsup_le_limsup hle hcobdd hB_lim.isBoundedUnder_le).trans_eq hB_lim.limsup_eq

end ProjectedForward

/-! ### Product-Space Saddle-Point Operator Bridge -/

section SaddleBridge

section SaddleSetAndOp

/-- Product constraint set `{z | z.fst ∈ X ∧ z.snd ∈ Y}` in `WithLp 2 (E × F)`. -/
@[expose]
def saddleSet {E F : Type*} (X : Set E) (Y : Set F) : Set (WithLp 2 (E × F)) :=
  {z | z.fst ∈ X ∧ z.snd ∈ Y}

/-- Definitional unfolding of `MonotoneOperator.saddleSet`. -/
theorem saddleSet_def {E F : Type*} (X : Set E) (Y : Set F) :
    saddleSet X Y = {z : WithLp 2 (E × F) | z.fst ∈ X ∧ z.snd ∈ Y} :=
  rfl

/-- Membership characterization for `MonotoneOperator.saddleSet`. -/
@[simp, grind =]
theorem mem_saddleSet_iff {E F : Type*} {X : Set E} {Y : Set F} {z : WithLp 2 (E × F)} :
    z ∈ saddleSet X Y ↔ z.fst ∈ X ∧ z.snd ∈ Y :=
  Iff.rfl

/-- Nonemptiness of `saddleSet X Y` from nonemptiness of `X` and `Y`. -/
theorem nonempty_saddleSet {E F : Type*} {X : Set E} {Y : Set F}
    (hX : X.Nonempty) (hY : Y.Nonempty) : (saddleSet X Y).Nonempty := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  exact ⟨WithLp.toLp 2 (x, y), hx, hy⟩

/-- Closedness of `saddleSet X Y` in `WithLp 2 (E × F)` when `X` and `Y` are closed. -/
theorem isClosed_saddleSet {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {X : Set E} {Y : Set F} (hX : IsClosed X) (hY : IsClosed Y) :
    IsClosed (saddleSet X Y) :=
  (hX.preimage (WithLp.continuous_fst (p := 2) (α := E) (β := F))).inter
    (hY.preimage (WithLp.continuous_snd (p := 2) (α := E) (β := F)))

/-- Convexity of `saddleSet X Y` when `X` and `Y` are convex. -/
theorem convex_saddleSet {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F}
    (hX : Convex ℝ X) (hY : Convex ℝ Y) : Convex ℝ (saddleSet X Y) :=
  fun _ hz₁ _ hz₂ _ _ ha hb hab ↦ ⟨hX hz₁.1 hz₂.1 ha hb hab, hY hz₁.2 hz₂.2 ha hb hab⟩

/-- Primal-dual saddle-point operator `z ↦ (gradX z.fst z.snd, -gradY z.fst z.snd)` on
`WithLp 2 (E × F)`. -/
@[expose]
def saddleOp {E F : Type*} [Neg F] (gradX : E → F → E) (gradY : E → F → F)
    (z : WithLp 2 (E × F)) : WithLp 2 (E × F) :=
  WithLp.toLp 2 (gradX z.fst z.snd, -gradY z.fst z.snd)

/-- Definitional unfolding of `MonotoneOperator.saddleOp`. -/
theorem saddleOp_def {E F : Type*} [Neg F] (gradX : E → F → E) (gradY : E → F → F)
    (z : WithLp 2 (E × F)) :
    saddleOp gradX gradY z = WithLp.toLp 2 (gradX z.fst z.snd, -gradY z.fst z.snd) :=
  rfl

/-- Primal coordinate of `MonotoneOperator.saddleOp`. -/
@[simp, grind =]
theorem saddleOp_fst {E F : Type*} [Neg F] (gradX : E → F → E) (gradY : E → F → F)
    (z : WithLp 2 (E × F)) :
    (saddleOp gradX gradY z).fst = gradX z.fst z.snd :=
  rfl

/-- Dual coordinate of `MonotoneOperator.saddleOp`. -/
@[simp, grind =]
theorem saddleOp_snd {E F : Type*} [Neg F] (gradX : E → F → E) (gradY : E → F → F)
    (z : WithLp 2 (E × F)) :
    (saddleOp gradX gradY z).snd = -gradY z.fst z.snd :=
  rfl

end SaddleSetAndOp

section SaddleHilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Coordinatewise splitting of `Optimization.metricProj` on `saddleSet X Y` for nonempty closed
convex subsets `X : Set E` and `Y : Set F` of real Hilbert spaces. -/
theorem metricProj_saddleSet [CompleteSpace E] [CompleteSpace F] {X : Set E} {Y : Set F}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcv : Convex ℝ X)
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hYcv : Convex ℝ Y)
    (z : WithLp 2 (E × F)) :
    Optimization.metricProj (saddleSet X Y) z =
      WithLp.toLp 2 (Optimization.metricProj X z.fst, Optimization.metricProj Y z.snd) := by
  symm
  rw [Optimization.eq_metricProj_iff (nonempty_saddleSet hXne hYne)
    (isClosed_saddleSet hXcl hYcl) (convex_saddleSet hXcv hYcv)]
  refine ⟨⟨Optimization.metricProj_mem hXne hXcl hXcv z.fst,
    Optimization.metricProj_mem hYne hYcl hYcv z.snd⟩, fun w hw ↦ ?_⟩
  rw [WithLp.prod_inner_apply]
  exact add_nonpos (Optimization.inner_sub_metricProj_le_zero hXne hXcl hXcv z.fst hw.1)
    (Optimization.inner_sub_metricProj_le_zero hYne hYcl hYcv z.snd hw.2)

/-- **Strong monotonicity of the saddle-point operator**: if `L(·, y)` is `μ`-strongly convex on
`X` with partial gradient `gradX · y` for every `y ∈ Y`, and `-L(x, ·)` is `μ`-strongly convex on
`Y` with `-gradY x ·` as its gradient (`HasFDerivWithinAt (L x ·) (innerSL ℝ (gradY x y)) Y y`)
for every `x ∈ X`, then `saddleOp gradX gradY` is `μ`-strongly monotone on `saddleSet X Y`. -/
theorem isStronglyMonotoneOperatorOn_saddleOp {X : Set E} {Y : Set F} {L : E → F → ℝ}
    {gradX : E → F → E} {gradY : E → F → F} {μ : ℝ}
    (hconvX : ∀ y ∈ Y, StrongConvexOn X μ (fun x ↦ L x y))
    (hgradX : ∀ y ∈ Y, ∀ x ∈ X,
      HasFDerivWithinAt (fun x' ↦ L x' y) (innerSL ℝ (gradX x y)) X x)
    (hconcY : ∀ x ∈ X, StrongConvexOn Y μ (fun y ↦ -L x y))
    (hgradY : ∀ x ∈ X, ∀ y ∈ Y,
      HasFDerivWithinAt (fun y' ↦ L x y') (innerSL ℝ (gradY x y)) Y y) :
    GameTheory.IsStronglyMonotoneOperatorOn (saddleSet X Y) μ (saddleOp gradX gradY) := by
  intro z₁ hz₁ z₂ hz₂
  rcases hz₁ with ⟨hx₁, hy₁⟩
  rcases hz₂ with ⟨hx₂, hy₂⟩
  have h1 := (hconvX z₁.snd hy₁).add_add_le_of_hasFDerivWithinAt hx₁ hx₂
    (hgradX z₁.snd hy₁ z₁.fst hx₁)
  have h2 := (hconvX z₂.snd hy₂).add_add_le_of_hasFDerivWithinAt hx₂ hx₁
    (hgradX z₂.snd hy₂ z₂.fst hx₂)
  have h3 := (hconcY z₁.fst hx₁).add_add_le_of_hasFDerivWithinAt hy₁ hy₂
    (hgradY z₁.fst hx₁ z₁.snd hy₁).neg
  have h4 := (hconcY z₂.fst hx₂).add_add_le_of_hasFDerivWithinAt hy₂ hy₁
    (hgradY z₂.fst hx₂ z₂.snd hy₂).neg
  simp only [neg_apply, innerSL_apply_apply,
    norm_sub_rev z₂.fst z₁.fst, norm_sub_rev z₂.snd z₁.snd] at h1 h2 h3 h4
  have h1' : ⟪gradX z₁.fst z₁.snd, z₁.fst - z₂.fst⟫_ℝ ≥
      L z₁.fst z₁.snd - L z₂.fst z₁.snd + μ / 2 * ‖z₁.fst - z₂.fst‖ ^ 2 := by
    rw [show z₂.fst - z₁.fst = -(z₁.fst - z₂.fst) by abel, inner_neg_right] at h1
    linarith
  have h3' : ⟪-gradY z₁.fst z₁.snd, z₁.snd - z₂.snd⟫_ℝ ≥
      -L z₁.fst z₁.snd + L z₁.fst z₂.snd + μ / 2 * ‖z₁.snd - z₂.snd‖ ^ 2 := by
    have hsub : z₂.snd - z₁.snd = -(z₁.snd - z₂.snd) := by abel
    rw [hsub, inner_neg_right] at h3
    rw [inner_neg_left]
    linarith
  have h4' : ⟪-gradY z₂.fst z₂.snd, z₁.snd - z₂.snd⟫_ℝ ≤
      -L z₂.fst z₁.snd + L z₂.fst z₂.snd - μ / 2 * ‖z₁.snd - z₂.snd‖ ^ 2 := by
    rw [inner_neg_left]
    linarith
  rw [WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
    saddleOp_fst, saddleOp_snd, inner_sub_left]
  linarith

private lemma fderiv_sub_nonneg_of_minOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} (hScv : Convex ℝ S) {f : V → ℝ} {f' : V →L[ℝ] ℝ} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (hmin : ∀ w ∈ S, f u ≤ f w)
    (hdf : HasFDerivWithinAt f f' S u) : 0 ≤ f' (v - u) := by
  let g : ℝ → ℝ := fun t ↦ f (u + t • (v - u))
  have hg_deriv : HasDerivWithinAt g (f' (v - u)) (Ioi 0) 0 :=
    HasDerivWithinAt.mono_of_mem_nhdsWithin (hdf.hasLineDerivWithinAt (v - u)) <|
      mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun _ ht ↦
        hScv.add_smul_sub_mem hu hv (Ioo_subset_Icc_self ht)
  have hgs : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (f' (v - u))) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hg_deriv
  have hnonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope g 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hge := hmin _ (hScv.add_smul_sub_mem hu hv (Ioo_subset_Icc_self ht))
    simp only [slope_def_field, g, sub_zero, zero_smul, add_zero]
    exact div_nonneg (sub_nonneg.mpr hge) ht.1.le
  exact ge_of_tendsto hgs hnonneg

/-- **Variational inequality vs. saddle-point equivalence** for convex-concave differentiable
Lagrangians: for `zStar ∈ saddleSet X Y`, `zStar` solves `VI(saddleSet X Y, saddleOp gradX gradY)`
if and only if `IsSaddlePointOn X Y L zStar.fst zStar.snd`. -/
theorem isVariationalInequalitySol_saddleOp_iff_isSaddlePointOn_of_convexOn
    {X : Set E} {Y : Set F} (hXcv : Convex ℝ X) (hYcv : Convex ℝ Y)
    {L : E → F → ℝ} {gradX : E → F → E} {gradY : E → F → F}
    (hconvX : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ L x y))
    (hgradX : ∀ y ∈ Y, ∀ x ∈ X,
      HasFDerivWithinAt (fun x' ↦ L x' y) (innerSL ℝ (gradX x y)) X x)
    (hconcY : ∀ x ∈ X, ConvexOn ℝ Y (fun y ↦ -L x y))
    (hgradY : ∀ x ∈ X, ∀ y ∈ Y,
      HasFDerivWithinAt (fun y' ↦ L x y') (innerSL ℝ (gradY x y)) Y y)
    {zStar : WithLp 2 (E × F)} (hzStar : zStar ∈ saddleSet X Y) :
    GameTheory.IsVariationalInequalitySol (saddleSet X Y) (saddleOp gradX gradY) zStar ↔
      IsSaddlePointOn X Y L zStar.fst zStar.snd := by
  rcases hzStar with ⟨hxStar, hyStar⟩
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun ⟨_, hvi⟩ x hx y hy ↦ ?_, fun hsaddle ↦ ⟨⟨hxStar, hyStar⟩, fun w hw ↦ ?_⟩⟩
  · have hvi_x := hvi (WithLp.toLp 2 (x, zStar.snd)) ⟨hx, hyStar⟩
    have hvi_y := hvi (WithLp.toLp 2 (zStar.fst, y)) ⟨hxStar, hy⟩
    rw [WithLp.prod_inner_apply] at hvi_x hvi_y
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
      WithLp.toLp_fst, WithLp.toLp_snd, saddleOp_fst, saddleOp_snd, sub_self,
      inner_zero_right, add_zero, zero_add, inner_neg_left] at hvi_x hvi_y
    have hscX : StrongConvexOn X 0 (fun x' ↦ L x' zStar.snd) :=
      strongConvexOn_zero.mpr (hconvX zStar.snd hyStar)
    have hscY : StrongConvexOn Y 0 (fun y' ↦ -L zStar.fst y') :=
      strongConvexOn_zero.mpr (hconcY zStar.fst hxStar)
    have h1 := hscX.add_add_le_of_hasFDerivWithinAt hxStar hx
      (hgradX zStar.snd hyStar zStar.fst hxStar)
    have h2 := hscY.add_add_le_of_hasFDerivWithinAt hyStar hy
      (hgradY zStar.fst hxStar zStar.snd hyStar).neg
    simp only [neg_apply, innerSL_apply_apply, zero_div, zero_mul, add_zero] at h1 h2
    linarith
  · rcases hw with ⟨hwx, hwy⟩
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
      saddleOp_fst, saddleOp_snd, inner_neg_left]
    have hdirX := fderiv_sub_nonneg_of_minOn hXcv hxStar hwx
      (fun x hx ↦ hsaddle x hx zStar.snd hyStar) (hgradX zStar.snd hyStar zStar.fst hxStar)
    have hdirY := fderiv_sub_nonneg_of_minOn hYcv hyStar hwy
      (fun y hy ↦ neg_le_neg (hsaddle zStar.fst hxStar y hy))
      (hgradY zStar.fst hxStar zStar.snd hyStar).neg
    simp only [neg_apply, innerSL_apply_apply] at hdirX hdirY
    linarith

/-- **Variational inequality vs. saddle-point equivalence** under `μ`-strong convexity-concavity
(`0 ≤ μ`): for `zStar ∈ saddleSet X Y`, `zStar` solves `VI(saddleSet X Y, saddleOp gradX gradY)`
if and only if `IsSaddlePointOn X Y L zStar.fst zStar.snd`. -/
theorem isVariationalInequalitySol_saddleOp_iff_isSaddlePointOn
    {X : Set E} {Y : Set F} (hXne : X.Nonempty) (hYne : Y.Nonempty)
    {L : E → F → ℝ} {gradX : E → F → E} {gradY : E → F → F} {μ : ℝ} (hμ : 0 ≤ μ)
    (hconvX : ∀ y ∈ Y, StrongConvexOn X μ (fun x ↦ L x y))
    (hgradX : ∀ y ∈ Y, ∀ x ∈ X,
      HasFDerivWithinAt (fun x' ↦ L x' y) (innerSL ℝ (gradX x y)) X x)
    (hconcY : ∀ x ∈ X, StrongConvexOn Y μ (fun y ↦ -L x y))
    (hgradY : ∀ x ∈ X, ∀ y ∈ Y,
      HasFDerivWithinAt (fun y' ↦ L x y') (innerSL ℝ (gradY x y)) Y y)
    {zStar : WithLp 2 (E × F)} (hzStar : zStar ∈ saddleSet X Y) :
    GameTheory.IsVariationalInequalitySol (saddleSet X Y) (saddleOp gradX gradY) zStar ↔
      IsSaddlePointOn X Y L zStar.fst zStar.snd := by
  obtain ⟨x₀, hx₀⟩ := hXne
  obtain ⟨y₀, hy₀⟩ := hYne
  exact isVariationalInequalitySol_saddleOp_iff_isSaddlePointOn_of_convexOn
    (hconvX y₀ hy₀).1 (hconcY x₀ hx₀).1
    (fun y hy ↦ strongConvexOn_zero.mp ((hconvX y hy).mono hμ)) hgradX
    (fun x hx ↦ strongConvexOn_zero.mp ((hconcY x hx).mono hμ)) hgradY hzStar

/-- **Unique saddle-point existence** for strongly convex-strongly concave differentiable
Lagrangians with Lipschitz primal-dual gradient on real Hilbert spaces. -/
theorem existsUnique_isSaddlePointOn_of_strongConvex_strongConcave
    [CompleteSpace E] [CompleteSpace F] {X : Set E} {Y : Set F}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hYne : Y.Nonempty) (hYcl : IsClosed Y)
    {L : E → F → ℝ} {gradX : E → F → E} {gradY : E → F → F} {μ L_Φ : ℝ}
    (hμ : 0 < μ) (hL_Φ : 0 ≤ L_Φ)
    (hconvX : ∀ y ∈ Y, StrongConvexOn X μ (fun x ↦ L x y))
    (hgradX : ∀ y ∈ Y, ∀ x ∈ X,
      HasFDerivWithinAt (fun x' ↦ L x' y) (innerSL ℝ (gradX x y)) X x)
    (hconcY : ∀ x ∈ X, StrongConvexOn Y μ (fun y ↦ -L x y))
    (hgradY : ∀ x ∈ X, ∀ y ∈ Y,
      HasFDerivWithinAt (fun y' ↦ L x y') (innerSL ℝ (gradY x y)) Y y)
    (hlip : ∀ z₁ ∈ saddleSet X Y, ∀ z₂ ∈ saddleSet X Y,
      ‖saddleOp gradX gradY z₁ - saddleOp gradX gradY z₂‖ ≤ L_Φ * ‖z₁ - z₂‖) :
    ∃! zStar : WithLp 2 (E × F),
      zStar ∈ saddleSet X Y ∧ IsSaddlePointOn X Y L zStar.fst zStar.snd := by
  have hXcv : Convex ℝ X := (hconvX hYne.some hYne.some_mem).1
  have hYcv : Convex ℝ Y := (hconcY hXne.some hXne.some_mem).1
  have hKne : (saddleSet X Y).Nonempty := nonempty_saddleSet hXne hYne
  have hKcl : IsClosed (saddleSet X Y) := isClosed_saddleSet hXcl hYcl
  have hKcv : Convex ℝ (saddleSet X Y) := convex_saddleSet hXcv hYcv
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn (saddleSet X Y) μ
      (saddleOp gradX gradY) :=
    isStronglyMonotoneOperatorOn_saddleOp hconvX hgradX hconcY hgradY
  let L_eff := μ + L_Φ
  have hμ_le : μ ≤ L_eff := le_add_of_nonneg_right hL_Φ
  have hlip_eff : ∀ z₁ ∈ saddleSet X Y, ∀ z₂ ∈ saddleSet X Y,
      ‖saddleOp gradX gradY z₁ - saddleOp gradX gradY z₂‖ ≤ L_eff * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦
    (hlip z₁ hz₁ z₂ hz₂).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hμ.le) (norm_nonneg _))
  obtain ⟨zStar, hzStar_sol, hzStar_uniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      hKne hKcl.isComplete hKcv hμ hμ_le hstrong hlip_eff
  have hzStar_mem : zStar ∈ saddleSet X Y := hzStar_sol.mem
  have hzStar_sp : IsSaddlePointOn X Y L zStar.fst zStar.snd :=
    (isVariationalInequalitySol_saddleOp_iff_isSaddlePointOn hXne hYne hμ.le
      hconvX hgradX hconcY hgradY hzStar_mem).mp hzStar_sol
  refine ⟨zStar, ⟨hzStar_mem, hzStar_sp⟩, fun w ⟨hw_mem, hw_sp⟩ ↦ hzStar_uniq w ?_⟩
  exact (isVariationalInequalitySol_saddleOp_iff_isSaddlePointOn hXne hYne hμ.le
    hconvX hgradX hconcY hgradY hw_mem).mpr hw_sp

end SaddleHilbert

end SaddleBridge

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete strongly convex-strongly concave bilinearly coupled Lagrangian
`L(x, y) = x * y + (1 / 2) * x ^ 2 - (1 / 2) * y ^ 2` on `ℝ × ℝ`. -/
@[expose]
noncomputable def bilinearQuadLagrangian (x y : ℝ) : ℝ :=
  x * y + (1 / 2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * y ^ 2

/-- Definitional unfolding of `MonotoneOperator.bilinearQuadLagrangian`. -/
theorem bilinearQuadLagrangian_def (x y : ℝ) :
    bilinearQuadLagrangian x y = x * y + (1 / 2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * y ^ 2 := rfl

/-- Primal partial gradient `∂_x L(x, y) = y + x` of `bilinearQuadLagrangian`. -/
@[expose]
def bilinearQuadGradX (x y : ℝ) : ℝ :=
  y + x

/-- Definitional unfolding of `MonotoneOperator.bilinearQuadGradX`. -/
theorem bilinearQuadGradX_def (x y : ℝ) : bilinearQuadGradX x y = y + x := rfl

/-- Dual partial gradient `∂_y L(x, y) = x - y` of `bilinearQuadLagrangian`. -/
@[expose]
def bilinearQuadGradY (x y : ℝ) : ℝ :=
  x - y

/-- Definitional unfolding of `MonotoneOperator.bilinearQuadGradY`. -/
theorem bilinearQuadGradY_def (x y : ℝ) : bilinearQuadGradY x y = x - y := rfl

private lemma strongConvexOn_bilinearQuad_primal {X : Set ℝ} (hX : Convex ℝ X) (y : ℝ) :
    StrongConvexOn X 1 (fun x ↦ bilinearQuadLagrangian x y) := by
  rw [strongConvexOn_iff_convex]
  have hlin : (fun x : ℝ ↦ bilinearQuadLagrangian x y - (1 : ℝ) / 2 * ‖x‖ ^ 2) =
      fun x : ℝ ↦ y * x - (1 / 2 : ℝ) * y ^ 2 := by
    ext x
    simp only [bilinearQuadLagrangian, Real.norm_eq_abs, sq_abs]
    ring
  rw [hlin]
  exact ((LinearMap.mulLeft ℝ y).convexOn hX).sub (concaveOn_const _ hX)

private lemma strongConvexOn_bilinearQuad_dual {Y : Set ℝ} (hY : Convex ℝ Y) (x : ℝ) :
    StrongConvexOn Y 1 (fun y ↦ -bilinearQuadLagrangian x y) := by
  rw [strongConvexOn_iff_convex]
  have hlin : (fun y : ℝ ↦ -bilinearQuadLagrangian x y - (1 : ℝ) / 2 * ‖y‖ ^ 2) =
      fun y : ℝ ↦ (-x) * y - (1 / 2 : ℝ) * x ^ 2 := by
    ext y
    simp only [bilinearQuadLagrangian, Real.norm_eq_abs, sq_abs]
    ring
  rw [hlin]
  exact ((LinearMap.mulLeft ℝ (-x)).convexOn hY).sub (concaveOn_const _ hY)

private lemma hasFDerivWithinAt_bilinearQuad_primal (X : Set ℝ) (x y : ℝ) :
    HasFDerivWithinAt (fun x' : ℝ ↦ bilinearQuadLagrangian x' y)
      (innerSL ℝ (bilinearQuadGradX x y)) X x := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * t) (1 * x + x * 1) x := hid.mul hid
    exact (hmul.congr_of_eventuallyEq (Eventually.of_forall sq)).congr_deriv (by ring)
  have hd : HasDerivAt (fun x' : ℝ ↦ bilinearQuadLagrangian x' y)
      (bilinearQuadGradX x y) x := by
    unfold bilinearQuadLagrangian bilinearQuadGradX
    exact ((hid.mul_const y).add (hsq.const_mul (1 / 2 : ℝ)) |>.sub_const
      ((1 / 2 : ℝ) * y ^ 2)).congr_deriv (by ring)
  refine hd.hasFDerivAt.hasFDerivWithinAt.congr_fderiv ?_
  ext
  simp [innerSL_apply_apply, mul_comm]

private lemma hasFDerivWithinAt_bilinearQuad_dual (Y : Set ℝ) (x y : ℝ) :
    HasFDerivWithinAt (fun y' : ℝ ↦ bilinearQuadLagrangian x y')
      (innerSL ℝ (bilinearQuadGradY x y)) Y y := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id y
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * t) (1 * y + y * 1) y := hid.mul hid
    exact (hmul.congr_of_eventuallyEq (Eventually.of_forall sq)).congr_deriv (by ring)
  have hd : HasDerivAt (fun y' : ℝ ↦ bilinearQuadLagrangian x y')
      (bilinearQuadGradY x y) y := by
    unfold bilinearQuadLagrangian bilinearQuadGradY
    exact ((hid.const_mul x).add_const ((1 / 2 : ℝ) * x ^ 2) |>.sub
      (hsq.const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  refine hd.hasFDerivAt.hasFDerivWithinAt.congr_fderiv ?_
  ext
  simp [innerSL_apply_apply, mul_comm]

private lemma lipschitz_saddleOp_bilinearQuad (z₁ z₂ : WithLp 2 (ℝ × ℝ)) :
    ‖saddleOp bilinearQuadGradX bilinearQuadGradY z₁ -
        saddleOp bilinearQuadGradX bilinearQuadGradY z₂‖ ≤
      Real.sqrt 2 * ‖z₁ - z₂‖ := by
  have hsq : ‖saddleOp bilinearQuadGradX bilinearQuadGradY z₁ -
      saddleOp bilinearQuadGradX bilinearQuadGradY z₂‖ ^ 2 =
      2 * ‖z₁ - z₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.sub_fst, WithLp.sub_snd, saddleOp_fst, saddleOp_snd,
      bilinearQuadGradX, bilinearQuadGradY, Real.norm_eq_abs, sq_abs]
    ring
  have hrhs_nonneg : 0 ≤ Real.sqrt 2 * ‖z₁ - z₂‖ :=
    mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _)
  have hrhs_sq : (Real.sqrt 2 * ‖z₁ - z₂‖) ^ 2 = 2 * ‖z₁ - z₂‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [norm_nonneg (saddleOp bilinearQuadGradX bilinearQuadGradY z₁ -
    saddleOp bilinearQuadGradX bilinearQuadGradY z₂)]

/-- **Non-vacuity witness on `WithLp 2 (ℝ × ℝ)`**: on `X × Y = [-1, 1] × [0, ∞)`, the coupled
Lagrangian `L(x, y) = x * y + (1 / 2) * x ^ 2 - (1 / 2) * y ^ 2` induces a `1`-strongly monotone,
`√2`-Lipschitz saddle operator with unique saddle point `(0, 0)`, and every perturbed projected
forward trajectory with step size `γ = 1 / 8` and `‖e k‖ ^ 2 ≤ Ebar` (`0 ≤ Ebar`) converges to the
explicit neighborhood `(17 / 2) * Ebar`. -/
theorem bilinearQuadSaddle_witness :
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Y : Set ℝ := Set.Ici (0 : ℝ)
    let K : Set (WithLp 2 (ℝ × ℝ)) := saddleSet X Y
    let Φ : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) :=
      saddleOp bilinearQuadGradX bilinearQuadGradY
    GameTheory.IsStronglyMonotoneOperatorOn K 1 Φ ∧
      IsSaddlePointOn X Y bilinearQuadLagrangian 0 0 ∧
      (∀ zStar ∈ K, IsSaddlePointOn X Y bilinearQuadLagrangian zStar.fst zStar.snd →
        zStar = 0) ∧
      (∀ (z e : ℕ → WithLp 2 (ℝ × ℝ)) (Ebar : ℝ),
        z 0 ∈ K →
        (∀ k, z (k + 1) = Optimization.metricProj K (z k - (1 / 8 : ℝ) • (Φ (z k) + e k))) →
        0 ≤ Ebar → (∀ k, ‖e k‖ ^ 2 ≤ Ebar) →
        Filter.limsup (fun k ↦ ‖z k‖ ^ 2) Filter.atTop ≤ (17 / 2 : ℝ) * Ebar) := by
  intro X Y K Φ
  have hXne : X.Nonempty := ⟨0, by simp [X]⟩
  have hYne : Y.Nonempty := ⟨0, by simp [Y]⟩
  have hXcl : IsClosed X := isClosed_Icc
  have hYcl : IsClosed Y := isClosed_Ici
  have hXcv : Convex ℝ X := convex_Icc (-1) 1
  have hYcv : Convex ℝ Y := convex_Ici 0
  have hconvX : ∀ y ∈ Y, StrongConvexOn X 1 (fun x ↦ bilinearQuadLagrangian x y) :=
    fun y _ ↦ strongConvexOn_bilinearQuad_primal hXcv y
  have hconcY : ∀ x ∈ X, StrongConvexOn Y 1 (fun y ↦ -bilinearQuadLagrangian x y) :=
    fun x _ ↦ strongConvexOn_bilinearQuad_dual hYcv x
  have hgradX : ∀ y ∈ Y, ∀ x ∈ X,
      HasFDerivWithinAt (fun x' ↦ bilinearQuadLagrangian x' y)
        (innerSL ℝ (bilinearQuadGradX x y)) X x :=
    fun y _ x _ ↦ hasFDerivWithinAt_bilinearQuad_primal X x y
  have hgradY : ∀ x ∈ X, ∀ y ∈ Y,
      HasFDerivWithinAt (fun y' ↦ bilinearQuadLagrangian x y')
        (innerSL ℝ (bilinearQuadGradY x y)) Y y :=
    fun x _ y _ ↦ hasFDerivWithinAt_bilinearQuad_dual Y x y
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn K 1 Φ :=
    isStronglyMonotoneOperatorOn_saddleOp hconvX hgradX hconcY hgradY
  have h0_mem : (0 : WithLp 2 (ℝ × ℝ)) ∈ K := by simp [K, X, Y]
  have h0_sp : IsSaddlePointOn X Y bilinearQuadLagrangian 0 0 := by
    intro x _ y _
    unfold bilinearQuadLagrangian
    nlinarith [sq_nonneg x, sq_nonneg y]
  obtain ⟨zStar, _, hzStar_uniq⟩ :=
    existsUnique_isSaddlePointOn_of_strongConvex_strongConcave
      hXne hXcl hYne hYcl one_pos (Real.sqrt_nonneg 2) hconvX hgradX hconcY hgradY
      (fun z₁ _ z₂ _ ↦ lipschitz_saddleOp_bilinearQuad z₁ z₂)
  have hzStar_eq_zero : zStar = 0 := (hzStar_uniq 0 ⟨h0_mem, h0_sp⟩).symm
  have h0_sol : GameTheory.IsVariationalInequalitySol K Φ 0 :=
    (isVariationalInequalitySol_saddleOp_iff_isSaddlePointOn hXne hYne zero_le_one
      hconvX hgradX hconcY hgradY h0_mem).mpr h0_sp
  refine ⟨hstrong, h0_sp, fun w hw_mem hw_sp ↦ ?_, fun z e Ebar hz0 hiter hEbar he ↦ ?_⟩
  · exact (hzStar_uniq w ⟨hw_mem, hw_sp⟩).trans hzStar_eq_zero
  · have hKcl : IsClosed K := isClosed_saddleSet hXcl hYcl
    have hKcv : Convex ℝ K := convex_saddleSet hXcv hYcv
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hstep_cond : 2 * (1 / 8 : ℝ) * (Real.sqrt 2) ^ 2 < 1 := by
      rw [hsq2]; norm_num
    have hlim := limsup_norm_sq_le_of_perturbed_proj_iter hKcl hKcv one_pos (Real.sqrt_nonneg 2)
      hstrong (fun z₁ _ z₂ _ ↦ lipschitz_saddleOp_bilinearQuad z₁ z₂) h0_sol hz0 hiter
      (by norm_num) hstep_cond hEbar he
    have hcoef : ((4 / (1 : ℝ) + 2 * (1 / 8 : ℝ)) / (1 - 2 * (1 / 8 : ℝ) * (Real.sqrt 2) ^ 2)) =
        (17 / 2 : ℝ) := by
      rw [hsq2]; norm_num
    rw [hcoef] at hlim
    simpa only [sub_zero] using hlim

/-- **Sharpness witness for `limsup_le_of_affine_recurrence`**: for any `0 ≤ q < 1`, `0 ≤ C`,
`0 ≤ Ebar`, and `0 ≤ u₀`, the exact affine recurrence `u (k + 1) = q * u k + C * Ebar` with
constant forcing `E k = Ebar` satisfies all hypotheses of `limsup_le_of_affine_recurrence` and
attains the upper bound `(C / (1 - q)) * Ebar` with equality. -/
theorem affine_recurrence_limsup_sharpness_witness {q C Ebar u₀ : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hC : 0 ≤ C) (hEbar : 0 ≤ Ebar) (hu₀ : 0 ≤ u₀) :
    ∃ u : ℕ → ℝ, u 0 = u₀ ∧ (∀ k, 0 ≤ u k) ∧
      (∀ k, u (k + 1) = q * u k + C * Ebar) ∧
      Filter.limsup u Filter.atTop = (C / (1 - q)) * Ebar := by
  let u : ℕ → ℝ := fun k ↦ Nat.rec u₀ (fun _ uk ↦ q * uk + C * Ebar) k
  have hu_rec : ∀ k, u (k + 1) = q * u k + C * Ebar := fun _ ↦ rfl
  have hu_nonneg : ∀ k, 0 ≤ u k := by
    intro k
    induction k with
    | zero => exact hu₀
    | succ k ih =>
      rw [hu_rec k]
      exact add_nonneg (mul_nonneg hq ih) (mul_nonneg hC hEbar)
  exact ⟨u, rfl, hu_nonneg, hu_rec, (limsup_eq_of_affine_recurrence_eq hq hq1 hu_rec).2⟩

end Witnesses

end MonotoneOperator
