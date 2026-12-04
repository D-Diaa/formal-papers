/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.MetricBundle.SnowflakeEmbedding

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.LinearAlgebra.Matrix.DiagDominant

/-!
# Euclidean Snowflake Embeddings of Finite Metric Spaces

This module proves Assouad-style Euclidean snowflaking for arbitrary finite metric spaces and
exhibits the four-vertex star metric space $K_{1,3}$ showing that a strictly sub-unit exponent
$\alpha < 1$ is necessary in general for isometric Euclidean snowflaking. All public declarations
live in `namespace PaperLib.Metric` and are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

1. **Finite metric Euclidean snowflake theorem**: every finite metric space `(X, d)` admits an
   exponent $\alpha \in (0, 1]$, a dimension $D \le |X|$, and an isometric $\alpha$-snowflake map
   $f : X \to \mathbb{R}^D$ satisfying $\mathrm{dist}(f(x), f(y)) = \mathrm{dist}(x, y)^\alpha$
   (`PaperLib.Metric.exists_finite_snowflake_euclidean_embedding`), and hence a snowflake embedding
   in the sense of `PaperLib.Metric.IsSnowflakeEmbedding`
   (`PaperLib.Metric.exists_finite_snowflake_isSnowflakeEmbedding_euclidean`).
   The proof chooses $\beta \in (0, 1]$ small enough that $|1 - \mathrm{dist}(x, y)^\beta| < 1/|X|$
   for all $x \ne y$, shows that the Gram target matrix
   $M_{ij} = \frac{1}{2}(1 - \mathrm{dist}(x_i, x_j)^\beta)$ is real Hermitian and strictly row
   diagonally dominant (hence positive definite and positive semidefinite), and reads off the
   vectors $f(x_i) \in \mathbb{R}^{|X|}$ as columns of the lower-triangular Cholesky factor of $M$
   at exponent $\alpha = \beta / 2$.
2. **Four-vertex star metric space $K_{1,3}$ (`PaperLib.Metric.StarGraphFour`)**: constructed on
   `Fin 4` with center `0`, leaves `1, 2, 3`, shortest-path graph metric
   `PaperLib.Metric.starGraphFourDist` (`0` on the diagonal, `1` between center and leaves, `2`
   between distinct leaves), and its `Fintype` and `MetricSpace` instances.
3. **Obstruction at $\alpha = 1$ and positive witness at $\alpha = 1/2$**: by the Euclidean
   parallelogram law, `PaperLib.Metric.StarGraphFour` admits no isometric embedding into any real
   inner-product space (`PaperLib.Metric.not_isometry_innerProductSpace_star_fin4`), and in
   particular no isometric embedding or isometric $\alpha = 1$ snowflake embedding into
   `EuclideanSpace ℝ (Fin D)` for any `D : ℕ`
   (`PaperLib.Metric.not_isometry_euclidean_star_fin4`,
   `PaperLib.Metric.not_exists_snowflake_one_euclidean_star_fin4`,
   `PaperLib.Metric.not_exists_dist_eq_star_fin4`), whereas
   `PaperLib.Metric.starGraphFourHalfSnowflake` gives an explicit isometric $(1/2)$-snowflake
   embedding into $\mathbb{R}^3$ (`PaperLib.Metric.dist_starGraphFourHalfSnowflake`,
   `PaperLib.Metric.isSnowflakeEmbedding_starGraphFourHalfSnowflake`).

## Main definitions

- `PaperLib.Metric.StarGraphFour`: four-vertex star graph $K_{1,3}$ on `Fin 4`.
- `PaperLib.Metric.instDecidableEqStarGraphFour`, `PaperLib.Metric.instFintypeStarGraphFour`,
  `PaperLib.Metric.instMetricSpaceStarGraphFour`: decidable equality, finiteness, and shortest-path
  metric space instances on `PaperLib.Metric.StarGraphFour`.
- `PaperLib.Metric.starGraphFourDist`: shortest-path graph distance on
  `PaperLib.Metric.StarGraphFour`.
- `PaperLib.Metric.starGraphFourHalfSnowflake`: explicit isometric $(1/2)$-snowflake map from
  `PaperLib.Metric.StarGraphFour` into `EuclideanSpace ℝ (Fin 3)`.

## Main results

- `PaperLib.Metric.exists_finite_snowflake_euclidean_embedding`,
  `PaperLib.Metric.exists_finite_snowflake_isSnowflakeEmbedding_euclidean`: existence of isometric
  Euclidean snowflake embeddings of dimension $D \le |X|$ for every finite metric space `X`.
- `PaperLib.Metric.card_starGraphFour`, `PaperLib.Metric.starGraphFourDist_def`,
  `PaperLib.Metric.starGraphFourDist_self`, `PaperLib.Metric.starGraphFourDist_center_leaf`,
  `PaperLib.Metric.starGraphFourDist_leaf_center`, `PaperLib.Metric.starGraphFourDist_leaf_leaf`,
  `PaperLib.Metric.dist_starGraphFour_eq`: cardinality and distance API for
  `PaperLib.Metric.StarGraphFour`.
- `PaperLib.Metric.not_isometry_innerProductSpace_star_fin4`,
  `PaperLib.Metric.not_isometry_euclidean_star_fin4`,
  `PaperLib.Metric.not_exists_snowflake_one_euclidean_star_fin4`,
  `PaperLib.Metric.not_exists_dist_eq_star_fin4`: obstruction to isometric ($\alpha = 1$)
  embedding of $K_{1,3}$ into real inner-product and Euclidean spaces.
- `PaperLib.Metric.starGraphFourHalfSnowflake_def`,
  `PaperLib.Metric.dist_starGraphFourHalfSnowflake`,
  `PaperLib.Metric.isSnowflakeEmbedding_starGraphFourHalfSnowflake`: verification of the explicit
  $(1/2)$-snowflake embedding of $K_{1,3}$ into $\mathbb{R}^3$.

## References

- P. Assouad, *Plongements lipschitziens dans $\mathbb{R}^n$*, Bull. Soc. Math. France **111**
  (1983), 429–448, doi:10.24033/bsmf.1997.
- I. J. Schoenberg, *Metric spaces and positive definite functions*, Trans. Amer. Math. Soc. **44**
  (1938), 522–536, doi:10.1090/s0002-9947-1938-1501980-0.
- J. Heinonen, *Lectures on Analysis on Metric Spaces*, Springer, 2001,
  doi:10.1007/978-1-4613-0131-8.
- M. M. Deza and M. Laurent, *Geometry of Cuts and Metrics*, Springer, 1997,
  doi:10.1007/978-3-642-04295-9.
- J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002,
  doi:10.1007/978-1-4613-0039-7.

## Tags

finite metric space, snowflake embedding, Assouad theorem, Cholesky factorization, star graph
-/

public section

open scoped Matrix

namespace PaperLib.Metric

open _root_.Metric (tendsto_nhds_nhds)

/-! ### Euclidean Snowflake Embedding of Finite Metric Spaces -/

section FiniteSnowflakeEmbedding

private lemma exists_pos_delta_rpow_sub_one_lt {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → |1 - r ^ t| < ε := by
  have hcont : Continuous (fun t : ℝ ↦ r ^ t) := by
    have hfun : (fun t : ℝ ↦ r ^ t) = fun t : ℝ ↦ Real.exp (Real.log r * t) := by
      ext t
      exact Real.rpow_def_of_pos hr t
    rw [hfun]
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have htend : Filter.Tendsto (fun t : ℝ ↦ r ^ t) (nhds 0) (nhds 1) := by
    simpa only [Real.rpow_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  obtain ⟨δ, hδ_pos, hδ⟩ := tendsto_nhds_nhds.mp htend ε hε
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have hdist : dist t 0 < δ := by
    simpa only [Real.dist_eq, sub_zero] using ht
  have hres := hδ hdist
  simpa only [Real.dist_eq, abs_sub_comm] using hres

private lemma exists_rpow_sub_one_lt_of_ne {X : Type*} [Finite X] [MetricSpace X] [Nonempty X]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∀ x y : X, x ≠ y → |1 - dist x y ^ β| < ε := by
  classical
  have := Fintype.ofFinite X
  have hδ_pair : ∀ p : X × X, ∃ δ : ℝ, 0 < δ ∧
      (p.1 ≠ p.2 → ∀ t : ℝ, |t| < δ → |1 - dist p.1 p.2 ^ t| < ε) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, zero_lt_one, fun hne _ _ ↦ absurd hp hne⟩
    · obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_delta_rpow_sub_one_lt (dist_pos.mpr hp) hε
      exact ⟨δ, hδ_pos, fun _ ↦ hδ⟩
  choose δ hδ_pos hδ_bound using hδ_pair
  have huniv_ne : (Finset.univ : Finset (X × X)).Nonempty := Finset.univ_nonempty
  let δ₀ : ℝ := min 1 (Finset.univ.inf' huniv_ne δ)
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min zero_lt_one ?_
    rw [Finset.lt_inf'_iff]
    intro p _
    exact hδ_pos p
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, ?_, fun x y hxy ↦ ?_⟩
  · have hδ₀_le_one : δ₀ ≤ 1 := min_le_left _ _
    linarith
  · have hβ_lt_δ₀ : δ₀ / 2 < δ₀ := half_lt_self hδ₀_pos
    have hδ₀_le_inf : δ₀ ≤ Finset.univ.inf' huniv_ne δ := min_le_right _ _
    have hinf_le : Finset.univ.inf' huniv_ne δ ≤ δ (x, y) :=
      Finset.inf'_le δ (Finset.mem_univ (x, y))
    have hβ_lt_δ : |δ₀ / 2| < δ (x, y) := by
      rw [abs_of_pos (half_pos hδ₀_pos)]
      exact hβ_lt_δ₀.trans_le (hδ₀_le_inf.trans hinf_le)
    exact hδ_bound (x, y) hxy (δ₀ / 2) hβ_lt_δ

/-- Every finite metric space `(X, d)` admits an exponent $\alpha \in (0, 1]$, a Euclidean
dimension $D \le |X|$, and a map $f : X \to \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;D)$
satisfying $\mathrm{dist}(f(x), f(y)) = \mathrm{dist}(x, y)^\alpha$ for all $x, y \in X$. -/
theorem exists_finite_snowflake_euclidean_embedding {X : Type*} [Fintype X] [MetricSpace X] :
    ∃ (α : ℝ) (D : ℕ) (f : X → EuclideanSpace ℝ (Fin D)),
      0 < α ∧ α ≤ 1 ∧ D ≤ Fintype.card X ∧ ∀ x y : X, dist (f x) (f y) = dist x y ^ α := by
  classical
  -- Step 1: Handle subsingletons (`|X| ≤ 1`) directly with `α = 1`, `D = |X|`, and `f ≡ 0`.
  by_cases hcard : Fintype.card X ≤ 1
  · have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hcard
    refine ⟨1, Fintype.card X, fun _ ↦ 0, zero_lt_one, le_rfl, le_rfl, fun x y ↦ ?_⟩
    rw [Subsingleton.elim x y, dist_self, dist_self, Real.zero_rpow one_ne_zero]
  · -- Step 2: For `|X| > 1`, pick `β ∈ (0, 1]` so `|1 - dist x y ^ β| < 1 / |X|` on `x ≠ y`.
    have hn_gt : 1 < Fintype.card X := Nat.lt_of_not_ge hcard
    set n : ℕ := Fintype.card X
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne_X : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨β, hβ_pos, hβ_le_one, hβ_bound⟩ :=
      exists_rpow_sub_one_lt_of_ne (X := X) (one_div_pos.mpr hn_pos)
    -- Step 3: Build the symmetric strictly row-diagonally-dominant Gram target `M`.
    let e : X ≃ Fin n := Fintype.equivFin X
    let M : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ (1 - dist (e.symm i) (e.symm j) ^ β) / 2
    have hM_diag_eq : ∀ i : Fin n, M i i = 1 / 2 := fun i ↦ by
      simp [M, dist_self, Real.zero_rpow hβ_pos.ne']
    have hM_herm : M.IsHermitian :=
      Matrix.IsHermitian.ext fun i j ↦ by simp [M, dist_comm]
    have hM_diag_nonneg : ∀ i : Fin n, 0 ≤ RCLike.re (M i i) := fun i ↦ by
      rw [RCLike.re_to_real, hM_diag_eq i]
      norm_num
    have hM_dom : M.IsStrictlyRowDiagDominant := by
      rw [Matrix.isStrictlyRowDiagDominant_iff]
      intro i
      rw [Matrix.offDiagRowSum_def, hM_diag_eq i, Real.norm_of_nonneg (by norm_num)]
      have hterm : ∀ j ∈ Finset.univ.erase i, ‖M i j‖ ≤ 1 / (2 * (n : ℝ)) := fun j hj ↦ by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have hne : e.symm i ≠ e.symm j := e.symm.injective.ne hji.symm
        have hbd := hβ_bound (e.symm i) (e.symm j) hne
        have hdiv : |1 - dist (e.symm i) (e.symm j) ^ β| / 2 < (1 / (n : ℝ)) / 2 :=
          div_lt_div_of_pos_right hbd zero_lt_two
        have hnorm : ‖M i j‖ = |1 - dist (e.symm i) (e.symm j) ^ β| / 2 := by
          simp only [M, Matrix.of_apply, Real.norm_eq_abs, abs_div,
            abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        rw [hnorm]
        have heq_rhs : (1 / (n : ℝ)) / 2 = 1 / (2 * (n : ℝ)) := by ring
        exact (hdiv.trans_eq heq_rhs).le
      have hsum_le : ∑ j ∈ Finset.univ.erase i, ‖M i j‖ ≤
          ((n - 1 : ℕ) : ℝ) * (1 / (2 * (n : ℝ))) := by
        calc ∑ j ∈ Finset.univ.erase i, ‖M i j‖
            ≤ ∑ _j ∈ Finset.univ.erase i, (1 / (2 * (n : ℝ))) := Finset.sum_le_sum hterm
          _ = ((Finset.univ.erase i).card : ℝ) * (1 / (2 * (n : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((n - 1 : ℕ) : ℝ) * (1 / (2 * (n : ℝ))) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      have hcard_lt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      have hlt_half : ((n - 1 : ℕ) : ℝ) * (1 / (2 * (n : ℝ))) < 1 / 2 := by
        calc ((n - 1 : ℕ) : ℝ) * (1 / (2 * (n : ℝ)))
            < (n : ℝ) * (1 / (2 * (n : ℝ))) :=
              mul_lt_mul_of_pos_right hcard_lt (by positivity)
          _ = 1 / 2 := by field_simp [hn_pos.ne']
      exact hsum_le.trans_lt hlt_half
    -- Step 4: Factor `M = Lᵀ * L` via Cholesky and read off `f(x)` from the columns of `L`.
    have hM_pd : M.PosDef := hM_herm.posDef_of_isStrictlyRowDiagDominant hM_diag_nonneg hM_dom
    have hM_psd : M.PosSemidef := hM_pd.posSemidef
    let L : Matrix (Fin n) (Fin n) ℝ := hM_psd.choleskyLower
    have hL : Lᵀ * L = M := hM_psd.transpose_choleskyLower_mul_self
    have hgram : ∀ i j : Fin n, ∑ k : Fin n, L k i * L k j = M i j := fun i j ↦ by
      rw [← hL, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_apply]
    let f : X → EuclideanSpace ℝ (Fin n) := fun x ↦ WithLp.toLp 2 (fun k ↦ L k (e x))
    refine ⟨β / 2, n, f, half_pos hβ_pos, by linarith, le_rfl, fun x y ↦ ?_⟩
    have hsq : dist (f x) (f y) ^ 2 = dist x y ^ β := by
      rw [EuclideanSpace.dist_sq_eq]
      have hexp : ∑ k : Fin n, dist (f x k) (f y k) ^ 2 =
          (∑ k : Fin n, L k (e x) * L k (e x)) + (∑ k : Fin n, L k (e y) * L k (e y)) -
            2 * ∑ k : Fin n, L k (e x) * L k (e y) := by
        have hterm : ∀ k : Fin n, dist (f x k) (f y k) ^ 2 =
            L k (e x) * L k (e x) + L k (e y) * L k (e y) - 2 * (L k (e x) * L k (e y)) :=
          fun k ↦ by
            simp only [f, Real.dist_eq, sq_abs]
            ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hexp, hgram (e x) (e x), hgram (e y) (e y), hgram (e x) (e y),
        hM_diag_eq (e x), hM_diag_eq (e y)]
      simp only [M, Matrix.of_apply, Equiv.symm_apply_apply]
      ring
    rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_eq_rpow,
      ← Real.rpow_mul dist_nonneg, div_eq_mul_one_div β 2]

/-- Every finite metric space `(X, d)` admits an $\alpha$-snowflake embedding (in the sense of
`Metric.IsSnowflakeEmbedding`) into `EuclideanSpace ℝ (Fin D)` with $D \le |X|$. -/
theorem exists_finite_snowflake_isSnowflakeEmbedding_euclidean
    {X : Type*} [Fintype X] [MetricSpace X] :
    ∃ (α : ℝ) (D : ℕ) (f : X → EuclideanSpace ℝ (Fin D)),
      D ≤ Fintype.card X ∧ IsSnowflakeEmbedding α f := by
  obtain ⟨α, D, f, hα0, hα1, hD, hdist⟩ :=
    exists_finite_snowflake_euclidean_embedding (X := X)
  refine ⟨α, D, f, hD, isSnowflakeEmbedding_iff.mpr ⟨hα0, hα1, 1, 1, zero_lt_one, le_rfl, ?_⟩⟩
  intro x y
  simp only [one_mul, hdist x y, le_rfl, and_self]

end FiniteSnowflakeEmbedding

/-! ### Four-Vertex Star Metric Space $K_{1,3}$ and Obstruction at $\alpha = 1$ -/

section StarGraphFourObstruction

/-- The four-vertex star graph $K_{1,3}$ with center `⟨0⟩` and three leaves `⟨1⟩`, `⟨2⟩`, `⟨3⟩`,
equipped with the shortest-path graph metric. -/
@[ext]
structure StarGraphFour where
  /-- Underlying vertex index in `Fin 4`, where `0` is the center and `1, 2, 3` are leaves. -/
  val : Fin 4

/-- Decidable equality on `PaperLib.Metric.StarGraphFour`. -/
instance instDecidableEqStarGraphFour : DecidableEq StarGraphFour := fun x y ↦
  decidable_of_iff (x.val = y.val) StarGraphFour.ext_iff.symm

/-- `PaperLib.Metric.StarGraphFour` is finite. -/
instance instFintypeStarGraphFour : Fintype StarGraphFour :=
  Fintype.ofEquiv (Fin 4)
    { toFun := StarGraphFour.mk
      invFun := StarGraphFour.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `PaperLib.Metric.StarGraphFour` has cardinality `4`. -/
@[simp]
theorem card_starGraphFour : Fintype.card StarGraphFour = 4 := by
  have hbij : Function.Bijective StarGraphFour.val :=
    ⟨fun _ _ h ↦ StarGraphFour.ext h, fun i ↦ ⟨⟨i⟩, rfl⟩⟩
  exact (Fintype.card_of_bijective hbij).trans (Fintype.card_fin 4)

/-- Shortest-path graph distance on the four-vertex star $K_{1,3}$: `0` on the diagonal, `1`
between the center `0` and any leaf, and `2` between distinct leaves. -/
@[expose]
def starGraphFourDist (x y : StarGraphFour) : ℝ :=
  if x = y then 0 else if x.val = 0 ∨ y.val = 0 then 1 else 2

/-- Definitional unfolding of `PaperLib.Metric.starGraphFourDist`. -/
theorem starGraphFourDist_def (x y : StarGraphFour) :
    starGraphFourDist x y =
      if x = y then 0 else if x.val = 0 ∨ y.val = 0 then 1 else 2 := rfl

/-- The star-graph distance from any vertex to itself is `0`. -/
@[simp, grind =]
theorem starGraphFourDist_self (x : StarGraphFour) : starGraphFourDist x x = 0 := by
  simp [starGraphFourDist]

/-- The star-graph distance from the center `⟨0⟩` to any leaf (`x.val ≠ 0`) is `1`. -/
@[simp, grind =]
theorem starGraphFourDist_center_leaf {x : StarGraphFour} (hx : x.val ≠ 0) :
    starGraphFourDist ⟨0⟩ x = 1 := by
  have hne : (⟨0⟩ : StarGraphFour) ≠ x := fun h ↦ hx (congrArg StarGraphFour.val h).symm
  simp [starGraphFourDist, hne]

/-- The star-graph distance from any leaf (`x.val ≠ 0`) to the center `⟨0⟩` is `1`. -/
@[simp, grind =]
theorem starGraphFourDist_leaf_center {x : StarGraphFour} (hx : x.val ≠ 0) :
    starGraphFourDist x ⟨0⟩ = 1 := by
  have hne : x ≠ (⟨0⟩ : StarGraphFour) := fun h ↦ hx (congrArg StarGraphFour.val h)
  simp [starGraphFourDist, hne]

/-- The star-graph distance between any two distinct leaves is `2`. -/
@[simp]
theorem starGraphFourDist_leaf_leaf {x y : StarGraphFour}
    (hx : x.val ≠ 0) (hy : y.val ≠ 0) (hxy : x ≠ y) :
    starGraphFourDist x y = 2 := by
  simp [starGraphFourDist, hxy, hx, hy]

private lemma starGraphFourDist_nonneg (x y : StarGraphFour) : 0 ≤ starGraphFourDist x y := by
  dsimp only [starGraphFourDist]
  split_ifs <;> norm_num

private lemma starGraphFourDist_le_two (x y : StarGraphFour) : starGraphFourDist x y ≤ 2 := by
  dsimp only [starGraphFourDist]
  split_ifs <;> norm_num

private lemma one_le_starGraphFourDist_of_ne {x y : StarGraphFour} (hxy : x ≠ y) :
    1 ≤ starGraphFourDist x y := by
  dsimp only [starGraphFourDist]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
  split_ifs <;> norm_num

/-- Metric space structure on `PaperLib.Metric.StarGraphFour` given by
`PaperLib.Metric.starGraphFourDist`. -/
instance instMetricSpaceStarGraphFour : MetricSpace StarGraphFour where
  dist := starGraphFourDist
  dist_self := starGraphFourDist_self
  dist_comm x y := by
    simp only [starGraphFourDist, eq_comm (a := x) (b := y), or_comm]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz
      rw [starGraphFourDist_self]
      exact add_nonneg (starGraphFourDist_nonneg x y) (starGraphFourDist_nonneg y x)
    · by_cases hxy : x = y
      · subst hxy
        rw [starGraphFourDist_self, zero_add]
      · by_cases hyz : y = z
        · subst hyz
          rw [starGraphFourDist_self, add_zero]
        · calc starGraphFourDist x z
              ≤ 2 := starGraphFourDist_le_two x z
            _ = 1 + 1 := by norm_num
            _ ≤ starGraphFourDist x y + starGraphFourDist y z :=
                add_le_add (one_le_starGraphFourDist_of_ne hxy)
                  (one_le_starGraphFourDist_of_ne hyz)
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    have hge := one_le_starGraphFourDist_of_ne hne
    linarith

/-- The metric distance on `PaperLib.Metric.StarGraphFour` agrees with
`PaperLib.Metric.starGraphFourDist`. -/
@[simp, grind =]
theorem dist_starGraphFour_eq (x y : StarGraphFour) : dist x y = starGraphFourDist x y := rfl

/-- The four-vertex star metric space `PaperLib.Metric.StarGraphFour` ($K_{1,3}$) admits no
isometric embedding into any real inner-product space (by the parallelogram law). -/
theorem not_isometry_innerProductSpace_star_fin4
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : StarGraphFour → E) : ¬ Isometry f := by
  intro hf
  let c : StarGraphFour := ⟨0⟩
  let v₁ : StarGraphFour := ⟨1⟩
  let v₂ : StarGraphFour := ⟨2⟩
  let v₃ : StarGraphFour := ⟨3⟩
  let u₁ : E := f v₁ - f c
  let u₂ : E := f v₂ - f c
  let u₃ : E := f v₃ - f c
  have hu₁ : ‖u₁‖ = 1 := by
    rw [← dist_eq_norm, hf.dist_eq, dist_starGraphFour_eq,
      starGraphFourDist_leaf_center (by decide)]
  have hu₂ : ‖u₂‖ = 1 := by
    rw [← dist_eq_norm, hf.dist_eq, dist_starGraphFour_eq,
      starGraphFourDist_leaf_center (by decide)]
  have hu₃ : ‖u₃‖ = 1 := by
    rw [← dist_eq_norm, hf.dist_eq, dist_starGraphFour_eq,
      starGraphFourDist_leaf_center (by decide)]
  have h₁₂ : ‖u₁ - u₂‖ = 2 := by
    have hsub : u₁ - u₂ = f v₁ - f v₂ := by simp only [u₁, u₂]; abel
    rw [hsub, ← dist_eq_norm, hf.dist_eq, dist_starGraphFour_eq,
      starGraphFourDist_leaf_leaf (by decide) (by decide) (by decide)]
  have h₁₃ : ‖u₁ - u₃‖ = 2 := by
    have hsub : u₁ - u₃ = f v₁ - f v₃ := by simp only [u₁, u₃]; abel
    rw [hsub, ← dist_eq_norm, hf.dist_eq, dist_starGraphFour_eq,
      starGraphFourDist_leaf_leaf (by decide) (by decide) (by decide)]
  have h₂₃ : ‖u₂ - u₃‖ = 2 := by
    have hsub : u₂ - u₃ = f v₂ - f v₃ := by simp only [u₂, u₃]; abel
    rw [hsub, ← dist_eq_norm, hf.dist_eq, dist_starGraphFour_eq,
      starGraphFourDist_leaf_leaf (by decide) (by decide) (by decide)]
  have hpara₁₂ : ‖u₁ + u₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 = 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) :=
    parallelogram_law_with_norm ℝ u₁ u₂
  have hpara₁₃ : ‖u₁ + u₃‖ ^ 2 + ‖u₁ - u₃‖ ^ 2 = 2 * (‖u₁‖ ^ 2 + ‖u₃‖ ^ 2) :=
    parallelogram_law_with_norm ℝ u₁ u₃
  rw [hu₁, hu₂, h₁₂] at hpara₁₂
  rw [hu₁, hu₃, h₁₃] at hpara₁₃
  have hsum₁₂ : u₁ + u₂ = 0 := by
    have hsq0 : ‖u₁ + u₂‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hsum₁₃ : u₁ + u₃ = 0 := by
    have hsq0 : ‖u₁ + u₃‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have heq₂₃ : u₂ = u₃ := by
    calc u₂ = (u₁ + u₂) - u₁ := by abel
      _ = (u₁ + u₃) - u₁ := by rw [hsum₁₂, hsum₁₃]
      _ = u₃ := by abel
  rw [heq₂₃, sub_self, norm_zero] at h₂₃
  norm_num at h₂₃

/-- Concrete negative witness at $\alpha = 1$: `PaperLib.Metric.StarGraphFour` ($K_{1,3}$) admits
no isometric embedding into `EuclideanSpace ℝ (Fin D)` for any dimension `D : ℕ`. -/
theorem not_isometry_euclidean_star_fin4 :
    ¬ ∃ (D : ℕ) (f : StarGraphFour → EuclideanSpace ℝ (Fin D)), Isometry f := by
  rintro ⟨D, f, hf⟩
  exact not_isometry_innerProductSpace_star_fin4 (EuclideanSpace ℝ (Fin D)) f hf

/-- Concrete negative witness showing that $\alpha = 1$ fails in
`PaperLib.Metric.exists_finite_snowflake_euclidean_embedding` on `PaperLib.Metric.StarGraphFour`:
no `D : ℕ` and `f : PaperLib.Metric.StarGraphFour → EuclideanSpace ℝ (Fin D)` satisfy
`∀ x y, dist (f x) (f y) = dist x y ^ (1 : ℝ)`. -/
theorem not_exists_snowflake_one_euclidean_star_fin4 :
    ¬ ∃ (D : ℕ) (f : StarGraphFour → EuclideanSpace ℝ (Fin D)),
      ∀ x y : StarGraphFour, dist (f x) (f y) = dist x y ^ (1 : ℝ) := by
  rintro ⟨D, f, hf⟩
  refine not_isometry_euclidean_star_fin4 ⟨D, f, Isometry.of_dist_eq fun x y ↦ ?_⟩
  simpa only [Real.rpow_one] using hf x y

/-- Explicit `Fin 4` formulation of the $K_{1,3}$ obstruction: no `D : ℕ` and
`f : Fin 4 → EuclideanSpace ℝ (Fin D)` satisfy `dist (f i) (f j) = 0` for `i = j`, `1` when
`i = 0 ∨ j = 0` (`i ≠ j`), and `2` otherwise. -/
theorem not_exists_dist_eq_star_fin4 :
    ¬ ∃ (D : ℕ) (f : Fin 4 → EuclideanSpace ℝ (Fin D)),
      ∀ i j : Fin 4,
        dist (f i) (f j) = if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 2 := by
  rintro ⟨D, f, hf⟩
  refine not_isometry_euclidean_star_fin4 ⟨D, fun x ↦ f x.val, Isometry.of_dist_eq fun x y ↦ ?_⟩
  rw [hf x.val y.val, dist_starGraphFour_eq, starGraphFourDist_def]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hval : x.val ≠ y.val := fun h ↦ hxy (StarGraphFour.ext h)
    simp [hxy, hval]

/-- Explicit isometric $(1/2)$-snowflake map from `PaperLib.Metric.StarGraphFour` into
`EuclideanSpace ℝ (Fin 3)`, sending the center `⟨0⟩` to `0` and the leaves `⟨1⟩, ⟨2⟩, ⟨3⟩` to the
standard orthonormal basis vectors of $\mathbb{R}^3$. -/
@[expose]
noncomputable def starGraphFourHalfSnowflake (x : StarGraphFour) : EuclideanSpace ℝ (Fin 3) :=
  if x.val = 0 then 0 else EuclideanSpace.single ⟨x.val.val - 1, by omega⟩ 1

/-- Definitional unfolding of `PaperLib.Metric.starGraphFourHalfSnowflake`. -/
theorem starGraphFourHalfSnowflake_def (x : StarGraphFour) :
    starGraphFourHalfSnowflake x =
      if x.val = 0 then 0 else EuclideanSpace.single ⟨x.val.val - 1, by omega⟩ 1 := rfl

/-- `PaperLib.Metric.starGraphFourHalfSnowflake` satisfies
$\mathrm{dist}(f(x), f(y)) = \mathrm{dist}(x, y)^{1/2}$ for all $x, y \in K_{1,3}$. -/
theorem dist_starGraphFourHalfSnowflake (x y : StarGraphFour) :
    dist (starGraphFourHalfSnowflake x) (starGraphFourHalfSnowflake y) =
      dist x y ^ (1 / 2 : ℝ) := by
  have hb : Orthonormal ℝ (fun k : Fin 3 ↦ EuclideanSpace.single k (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  by_cases hxy : x = y
  · subst hxy
    simp [Real.zero_rpow]
  · by_cases hx0 : x.val = 0
    · have hy0 : y.val ≠ 0 := fun hy ↦ hxy (StarGraphFour.ext (hx0.trans hy.symm))
      have hx_eq : x = ⟨0⟩ := StarGraphFour.ext hx0
      rw [starGraphFourHalfSnowflake_def, starGraphFourHalfSnowflake_def,
        ite_eq_left hx0, ite_eq_right hy0, dist_zero_left, hb.1 ⟨y.val.val - 1, by omega⟩, hx_eq,
        dist_starGraphFour_eq, starGraphFourDist_center_leaf hy0, Real.one_rpow]
    · by_cases hy0 : y.val = 0
      · have hy_eq : y = ⟨0⟩ := StarGraphFour.ext hy0
        rw [starGraphFourHalfSnowflake_def, starGraphFourHalfSnowflake_def,
          ite_eq_right hx0, ite_eq_left hy0, dist_zero_right, hb.1 ⟨x.val.val - 1, by omega⟩,
          hy_eq, dist_starGraphFour_eq, starGraphFourDist_leaf_center hx0, Real.one_rpow]
      · let i : Fin 3 := ⟨x.val.val - 1, by omega⟩
        let j : Fin 3 := ⟨y.val.val - 1, by omega⟩
        have hij : i ≠ j := by
          intro h
          apply hxy
          ext
          have hv := congrArg Fin.val h
          dsimp only [i, j] at hv
          have hxpos : x.val.val ≠ 0 := fun h0 ↦ hx0 (Fin.ext h0)
          have hypos : y.val.val ≠ 0 := fun h0 ↦ hy0 (Fin.ext h0)
          omega
        have hsq : dist (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) ^ 2 =
            2 := by
          rw [dist_eq_norm, norm_sub_sq_real, hb.1 i, hb.1 j, hb.2 hij]
          norm_num
        rw [starGraphFourHalfSnowflake_def, starGraphFourHalfSnowflake_def,
          ite_eq_right hx0, ite_eq_right hy0, ← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_eq_rpow,
          dist_starGraphFour_eq, starGraphFourDist_leaf_leaf hx0 hy0 hxy]

/-- Positive $(1/2)$-snowflake witness for `PaperLib.Metric.StarGraphFour` in $\mathbb{R}^3$. -/
theorem isSnowflakeEmbedding_starGraphFourHalfSnowflake :
    IsSnowflakeEmbedding (1 / 2) starGraphFourHalfSnowflake := by
  refine isSnowflakeEmbedding_iff.mpr ⟨by norm_num, by norm_num, 1, 1, zero_lt_one, le_rfl, ?_⟩
  intro x y
  simp only [one_mul, dist_starGraphFourHalfSnowflake x y, le_rfl, and_self]

end StarGraphFourObstruction

end PaperLib.Metric
