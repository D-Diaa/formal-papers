/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.QueryComplexity.RelationalAdversary
public import PaperLib.Computability.QueryComplexity.ThreeDimGreen

/-!
# Grid Staircase and Three-Dimensional Green-Kernel Adversary Bounds

This module instantiates the Aaronson–Zhang relational adversary method on the origin-anchored
folded staircase family (`QueryComplexity.GridVertex.originStaircaseFunc`) and on the symmetric
off-diagonal three-dimensional walk Green-kernel weight matrix
(`QueryComplexity.threeDimGreenAdversaryWeight`), establishing constant $t$-round and adaptive
randomized local search lower bounds on the $d$-dimensional grid graph $G_{d, n}$, and general
and uniform-walk multi-round and adaptive Green-kernel lower bounds on the three-dimensional
grid graph $G_{3, n}$.

## Main definitions

This module introduces no new definitions; it instantiates the relational adversary framework from
`PaperLib.Computability.QueryComplexity.RelationalAdversary`, the origin-anchored folded
staircase family from `PaperLib.Computability.QueryComplexity.GridStaircase`, and the
three-dimensional walk Green-kernel weights from
`PaperLib.Computability.QueryComplexity.ThreeDimGreen`.

## Main results

- `PaperLib.QueryComplexity.GridVertex.le_randQueryComplexityWithProb_gridGraph_of_staircase`,
  `PaperLib.QueryComplexity.GridVertex.le_randAdaptiveWithProb_gridGraph_of_staircase`,
  `PaperLib.QueryComplexity.GridVertex.conflictWeight_originStaircaseUniformWeight_le`,
  `PaperLib.QueryComplexity.GridVertex.le_randQueryComplexityWithProb_gridGraph`,
  `PaperLib.QueryComplexity.GridVertex.le_randAdaptiveQueryComplexityWithProb_gridGraph`,
  `PaperLib.QueryComplexity.GridVertex.le_randQueryComplexity_gridGraph`,
  `PaperLib.QueryComplexity.GridVertex.le_randAdaptiveQueryComplexity_gridGraph`: general
  zero-diagonal staircase relational adversary bounds and constant $t$-round and adaptive lower
  bounds $2c - 1 \le R^{(t)}_c(G_{d, n}), R^{\mathrm{adap}}_c(G_{d, n})$ and
  $4/5 \le R^{(t)}(G_{d, n}), R^{\mathrm{adap}}(G_{d, n})$ on $[n]^d$.
- `PaperLib.QueryComplexity.conflictWeight_threeDimGreenAdversaryWeight_le_card_mul`,
  `PaperLib.QueryComplexity.conflictWeight_threeDimGreenAdversaryWeight_le_pow_mul`,
  `PaperLib.QueryComplexity.le_randQueryComplexityWithProb_of_threeDimWalkGreenWeight`,
  `PaperLib.QueryComplexity.le_randAdaptiveQueryComplexityWithProb_of_threeDimWalkGreenWeight`:
  conflict bounds and three-dimensional walk Green-kernel relational adversary reductions for
  $R^{(t)}_c$ and $R^{\mathrm{adap}}_c$ on $G_{3, n}$.
- `PaperLib.QueryComplexity.le_randQueryComplexityWithProb_gridGraph_of_uniformGridWalkStep`,
  `PaperLib.QueryComplexity.le_randQueryComplexity_gridGraph_of_uniformGridWalkStep`,
  `PaperLib.QueryComplexity.le_randAdaptiveQueryComplexity_gridGraph_of_uniformGridWalkStep`:
  concrete instantiation on `QueryComplexity.uniformGridWalkStep` yielding
  $17 / 120 \le R^{(t)}(G_{3, n})$ and $17 / 120 \le R^{\mathrm{adap}}(G_{3, n})$ for $n \ge 2$.

## References

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN 978-0-521-42426-4.
- [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021], 3rd ed., Probability Theory
  and Stochastic Modelling **99**, Springer, 2021, ISBN 978-3-030-61870-4,
  doi:10.1007/978-3-030-61871-1.
- S. Aaronson, *Lower bounds for local search by quantum arguments*, SIAM Journal on Computing
  **35** (2006), no. 4, 804–824.
- S. Zhang, *Tight bounds for randomized and quantum local search*, SIAM Journal on Computing
  **39** (2009), no. 3, 948–977.

## Tags

query complexity, local search, relational adversary, grid graph, Green's function
-/

public section

open QueryComplexity

namespace PaperLib.QueryComplexity

private lemma nonempty_gridVertex {d n : ℕ} (hn : 1 ≤ n) : Nonempty (GridVertex d n) :=
  ⟨fun _ ↦ ⟨0, hn⟩⟩

section OriginStaircaseAdversary

open QueryComplexity.GridVertex

namespace GridVertex

variable {d n : ℕ}

/-- For $d \ge 1$, $n \ge 1$, $t \ge 1$, $c \le 1$, and any symmetric non-negative zero-diagonal
relational matrix $W$ on $[n]^d$ with constant row sum $D \ge 0$ and conflict cap
$\Delta_{\max} > 0$ over the origin staircase family,
$(2c - 1) D / \Delta_{\max} \le R^{(t)}_c(G_{d, n})$. -/
theorem le_randQueryComplexityWithProb_gridGraph_of_staircase
    (hd : 1 ≤ d) (hn : 1 ≤ n) {t : ℕ} (ht : 1 ≤ t) {c : ℝ} (hc : c ≤ 1)
    (W : GridVertex d n → GridVertex d n → ℝ) {D Δmax : ℝ}
    (hnonneg : ∀ y z, 0 ≤ W y z) (hsymm : ∀ y z, W y z = W z y) (hdiag : ∀ y, W y y = 0)
    (hrow : ∀ y, ∑ z, W y z = D) (hD_nonneg : 0 ≤ D) (hΔpos : 0 < Δmax)
    (hconflict : ∀ y v, conflictWeight originStaircaseFunc W y v ≤ Δmax) :
    (2 * c - 1) * D / Δmax ≤ (randQueryComplexityWithProb (gridGraph d n) t c : ℝ) := by
  have : Nonempty (GridVertex d n) := nonempty_gridVertex hn
  refine le_randQueryComplexityWithProb_of_relational_adversary (gridGraph d n) ht hc
    originStaircaseFunc W hnonneg hsymm (fun y z v hy hz ↦ ?_) hrow hD_nonneg hΔpos hconflict
  rw [disjoint_isLocalMin_originStaircaseFunc hd hn hy hz]
  exact hdiag z

/-- For $d \ge 1$, $n \ge 1$, $c \le 1$, and any symmetric non-negative zero-diagonal relational
matrix $W$ on $[n]^d$ with constant row sum $D \ge 0$ and conflict cap $\Delta_{\max} > 0$ over the
origin staircase family, $(2c - 1) D / \Delta_{\max} \le R^{\mathrm{adap}}_c(G_{d, n})$. -/
theorem le_randAdaptiveWithProb_gridGraph_of_staircase
    (hd : 1 ≤ d) (hn : 1 ≤ n) {c : ℝ} (hc : c ≤ 1)
    (W : GridVertex d n → GridVertex d n → ℝ) {D Δmax : ℝ}
    (hnonneg : ∀ y z, 0 ≤ W y z) (hsymm : ∀ y z, W y z = W z y) (hdiag : ∀ y, W y y = 0)
    (hrow : ∀ y, ∑ z, W y z = D) (hD_nonneg : 0 ≤ D) (hΔpos : 0 < Δmax)
    (hconflict : ∀ y v, conflictWeight originStaircaseFunc W y v ≤ Δmax) :
    (2 * c - 1) * D / Δmax ≤ (randAdaptiveQueryComplexityWithProb (gridGraph d n) c : ℝ) := by
  have : Nonempty (GridVertex d n) := nonempty_gridVertex hn
  rw [randAdaptiveQueryComplexityWithProb_def]
  exact le_randQueryComplexityWithProb_gridGraph_of_staircase hd hn Fintype.card_pos hc W
    hnonneg hsymm hdiag hrow hD_nonneg hΔpos hconflict

/-- For $n \ge 1$, the conflict weight of `QueryComplexity.GridVertex.originStaircaseUniformWeight`
at any $(y, v)$ is at most $n^d - 1$. -/
lemma conflictWeight_originStaircaseUniformWeight_le (hn : 1 ≤ n) (y v : GridVertex d n) :
    conflictWeight originStaircaseFunc (originStaircaseUniformWeight d n) y v ≤
      (n ^ d : ℝ) - 1 := by
  rw [conflictWeight_apply, ← sum_originStaircaseUniformWeight hn y]
  exact Finset.sum_le_sum fun z _ ↦
    pairwiseConflictWeight_le originStaircaseUniformWeight_nonneg y z v

/-- For $d \ge 1$, $n \ge 2$, $t \ge 1$, and $c \le 1$, the $t$-round randomized query complexity
of local search on $G_{d, n}$ satisfies $2c - 1 \le R^{(t)}_c(G_{d, n})$. -/
theorem le_randQueryComplexityWithProb_gridGraph (hd : 1 ≤ d) (hn : 2 ≤ n) {t : ℕ} (ht : 1 ≤ t)
    {c : ℝ} (hc : c ≤ 1) :
    2 * c - 1 ≤ (randQueryComplexityWithProb (gridGraph d n) t c : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hpow : 2 ≤ n ^ d := (pow_one 2).symm.le.trans
    ((Nat.pow_le_pow_right (by omega) hd).trans (Nat.pow_le_pow_left hn d))
  have hpow_cast : (2 : ℝ) ≤ (n ^ d : ℝ) := by exact_mod_cast hpow
  have hD_pos : (0 : ℝ) < (n ^ d : ℝ) - 1 := by linarith
  have hbound := le_randQueryComplexityWithProb_gridGraph_of_staircase hd hn1 ht hc
    (originStaircaseUniformWeight d n) originStaircaseUniformWeight_nonneg
    originStaircaseUniformWeight_symm originStaircaseUniformWeight_self
    (sum_originStaircaseUniformWeight hn1) hD_pos.le hD_pos
    (conflictWeight_originStaircaseUniformWeight_le hn1)
  rwa [mul_div_cancel_right₀ _ hD_pos.ne'] at hbound

/-- For $d \ge 1$, $n \ge 2$, and $c \le 1$, the fully adaptive randomized query complexity of local
search on $G_{d, n}$ satisfies $2c - 1 \le R^{\mathrm{adap}}_c(G_{d, n})$. -/
theorem le_randAdaptiveQueryComplexityWithProb_gridGraph (hd : 1 ≤ d) (hn : 2 ≤ n) {c : ℝ}
    (hc : c ≤ 1) :
    2 * c - 1 ≤ (randAdaptiveQueryComplexityWithProb (gridGraph d n) c : ℝ) := by
  have : Nonempty (GridVertex d n) := nonempty_gridVertex (by omega)
  rw [randAdaptiveQueryComplexityWithProb_def]
  exact le_randQueryComplexityWithProb_gridGraph hd hn Fintype.card_pos hc

/-- For $d \ge 1$, $n \ge 2$, and $t \ge 1$, the $t$-round randomized query complexity of local
search on $G_{d, n}$ at threshold $9/10$ satisfies $4/5 \le R^{(t)}(G_{d, n})$. -/
theorem le_randQueryComplexity_gridGraph (hd : 1 ≤ d) (hn : 2 ≤ n) {t : ℕ} (ht : 1 ≤ t) :
    (4 / 5 : ℝ) ≤ (randQueryComplexity (gridGraph d n) t : ℝ) := by
  rw [randQueryComplexity_def]
  linarith [le_randQueryComplexityWithProb_gridGraph hd hn ht (c := 9 / 10) (by norm_num)]

/-- For $d \ge 1$ and $n \ge 2$, the fully adaptive randomized query complexity of local search on
$G_{d, n}$ at threshold $9/10$ satisfies $4/5 \le R^{\mathrm{adap}}(G_{d, n})$. -/
theorem le_randAdaptiveQueryComplexity_gridGraph (hd : 1 ≤ d) (hn : 2 ≤ n) :
    (4 / 5 : ℝ) ≤ (randAdaptiveQueryComplexity (gridGraph d n) : ℝ) := by
  rw [randAdaptiveQueryComplexity_def]
  linarith [le_randAdaptiveQueryComplexityWithProb_gridGraph hd hn (c := 9 / 10) (by norm_num)]

end GridVertex

end OriginStaircaseAdversary

section ThreeDimGreenAdversary

/-- For $l \ge 1$, $c_L \ge 0$, and a walk $p$ obeying $p(i + 1, y) \le (c_L / l^3)(i + 1)^{-3/2}$
for $i < m$, the conflict weight of `QueryComplexity.threeDimGreenAdversaryWeight` at $(y, v)$ is
bounded by $3 (c_L / l^3)$ times the number of targets conflicting with $y$ at $v$. -/
theorem conflictWeight_threeDimGreenAdversaryWeight_le_card_mul {n l m : ℕ}
    {p : ℕ → GridVertex 3 n → ℝ} {cL : ℝ} (hl : 1 ≤ l) (hcL : 0 ≤ cL)
    (hstep : ∀ i < m, ∀ y : GridVertex 3 n,
      p (i + 1) y ≤ (cL / (l : ℝ) ^ 3) * (((i : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹)
    (y v : GridVertex 3 n) :
    conflictWeight (GridVertex.originStaircaseFunc (d := 3) (n := n))
      (threeDimGreenAdversaryWeight p m) y v ≤
      ((Finset.univ.filter (fun z : GridVertex 3 n ↦
        GridVertex.originStaircaseFunc y v ≠ GridVertex.originStaircaseFunc z v)).card : ℝ) *
        (3 * (cL / (l : ℝ) ^ 3)) := by
  classical
  rw [conflictWeight_eq_sum_filter]
  refine (Finset.sum_le_sum fun z _ ↦ threeDimGreenAdversaryWeight_le hl hcL hstep y z).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- For $l \ge 1$, $c_L \ge 0$, and a walk $p$ obeying $p(i + 1, y) \le (c_L / l^3)(i + 1)^{-3/2}$
for $i < m$, the conflict weight of `QueryComplexity.threeDimGreenAdversaryWeight` at $(y, v)$ is
at most $n^3 \cdot 3 (c_L / l^3)$. -/
theorem conflictWeight_threeDimGreenAdversaryWeight_le_pow_mul {n l m : ℕ}
    {p : ℕ → GridVertex 3 n → ℝ} {cL : ℝ} (hl : 1 ≤ l) (hcL : 0 ≤ cL)
    (hstep : ∀ i < m, ∀ y : GridVertex 3 n,
      p (i + 1) y ≤ (cL / (l : ℝ) ^ 3) * (((i : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹)
    (y v : GridVertex 3 n) :
    conflictWeight (GridVertex.originStaircaseFunc (d := 3) (n := n))
      (threeDimGreenAdversaryWeight p m) y v ≤
      (n : ℝ) ^ 3 * (3 * (cL / (l : ℝ) ^ 3)) := by
  classical
  have hcard_le : (Finset.univ.filter (fun z : GridVertex 3 n ↦
      GridVertex.originStaircaseFunc y v ≠ GridVertex.originStaircaseFunc z v)).card ≤ n ^ 3 :=
    (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, GridVertex.card])
  exact (conflictWeight_threeDimGreenAdversaryWeight_le_card_mul hl hcL hstep y v).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le)
      (mul_nonneg (by norm_num) (div_nonneg hcL (pow_pos (Nat.cast_pos.mpr hl) 3).le)))

/-- For $n \ge 1$, $l \ge 1$, $t \ge 1$, $c \le 1$, $c_L \ge 0$, $\Delta_{\max} > 0$, and any
normalized non-negative walk $p$ on $[n]^3$ obeying $p(i + 1, y) \le (c_L / l^3)(i + 1)^{-3/2}$
and Green conflict cap $\Delta_{\max}$, the $t$-round randomized query complexity satisfies
$((2c - 1) m - 3 (c_L / l^3)) / \Delta_{\max} \le R^{(t)}_c(G_{3, n})$. -/
theorem le_randQueryComplexityWithProb_of_threeDimWalkGreenWeight {n l m t : ℕ} [NeZero n]
    (ht : 1 ≤ t) (hl : 1 ≤ l) {c cL Δmax : ℝ} (hc : c ≤ 1) (hcL : 0 ≤ cL) (hΔpos : 0 < Δmax)
    {p : ℕ → GridVertex 3 n → ℝ} (hp : ∀ i y, 0 ≤ p (i + 1) y)
    (hsum : ∀ i < m, ∑ y : GridVertex 3 n, p (i + 1) y = 1)
    (hstep : ∀ i < m, ∀ y : GridVertex 3 n,
      p (i + 1) y ≤ (cL / (l : ℝ) ^ 3) * (((i : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹)
    (hconflict : ∀ y v : GridVertex 3 n,
      conflictWeight (GridVertex.originStaircaseFunc (d := 3) (n := n))
        (threeDimGreenAdversaryWeight p m) y v ≤ Δmax) :
    ((2 * c - 1) * (m : ℝ) - 3 * (cL / (l : ℝ) ^ 3)) / Δmax ≤
      (randQueryComplexityWithProb (gridGraph 3 n) t c : ℝ) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have : Nonempty (GridVertex 3 n) := nonempty_gridVertex hn
  let N : ℝ := (Fintype.card (GridVertex 3 n) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hdisj : ∀ y z v : GridVertex 3 n,
      IsLocalMin (gridGraph 3 n) (GridVertex.originStaircaseFunc y) v →
      IsLocalMin (gridGraph 3 n) (GridVertex.originStaircaseFunc z) v →
      threeDimGreenAdversaryWeight p m y z = 0 := fun y z _ hy hz ↦ by
    rw [GridVertex.disjoint_isLocalMin_originStaircaseFunc (by decide) hn hy hz]
    exact threeDimGreenAdversaryWeight_self p m z
  have hsum_ge : N * ((m : ℝ) - 3 * (cL / (l : ℝ) ^ 3)) ≤
      ∑ y : GridVertex 3 n, ∑ z : GridVertex 3 n, threeDimGreenAdversaryWeight p m y z := by
    have hconst : N * ((m : ℝ) - 3 * (cL / (l : ℝ) ^ 3)) =
        ∑ _ : GridVertex 3 n, ((m : ℝ) - 3 * (cL / (l : ℝ) ^ 3)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hconst]
    exact Finset.sum_le_sum fun y _ ↦ sum_threeDimGreenAdversaryWeight_ge hl hcL hsum hstep y
  have hadv := le_randQueryComplexityWithProb_of_weighted_relational_adversary (gridGraph 3 n) ht
    hc (GridVertex.originStaircaseFunc (d := 3) (n := n)) (threeDimGreenAdversaryWeight p m)
    (threeDimGreenAdversaryWeight_nonneg hp m) (threeDimGreenAdversaryWeight_comm p m)
    hdisj hsum_ge (fun y ↦ sum_threeDimGreenAdversaryWeight_le hp hsum y) hΔpos hconflict
  have hrew : (N * ((m : ℝ) - 3 * (cL / (l : ℝ) ^ 3)) - 2 * (1 - c) * N * (m : ℝ)) / (N * Δmax) =
      ((2 * c - 1) * (m : ℝ) - 3 * (cL / (l : ℝ) ^ 3)) / Δmax := by
    have hnum : N * ((m : ℝ) - 3 * (cL / (l : ℝ) ^ 3)) - 2 * (1 - c) * N * (m : ℝ) =
        N * ((2 * c - 1) * (m : ℝ) - 3 * (cL / (l : ℝ) ^ 3)) := by ring
    rw [hnum]
    exact mul_div_mul_left _ _ hN.ne'
  exact hrew ▸ hadv

/-- For $n \ge 1$, $l \ge 1$, $c \le 1$, $c_L \ge 0$, $\Delta_{\max} > 0$, and any normalized
non-negative walk $p$ on $[n]^3$ obeying $p(i + 1, y) \le (c_L / l^3)(i + 1)^{-3/2}$ and Green
conflict cap $\Delta_{\max}$, the fully adaptive randomized query complexity satisfies
$((2c - 1) m - 3 (c_L / l^3)) / \Delta_{\max} \le R^{\mathrm{adap}}_c(G_{3, n})$. -/
theorem le_randAdaptiveQueryComplexityWithProb_of_threeDimWalkGreenWeight {n l m : ℕ} [NeZero n]
    (hl : 1 ≤ l) {c cL Δmax : ℝ} (hc : c ≤ 1) (hcL : 0 ≤ cL) (hΔpos : 0 < Δmax)
    {p : ℕ → GridVertex 3 n → ℝ} (hp : ∀ i y, 0 ≤ p (i + 1) y)
    (hsum : ∀ i < m, ∑ y : GridVertex 3 n, p (i + 1) y = 1)
    (hstep : ∀ i < m, ∀ y : GridVertex 3 n,
      p (i + 1) y ≤ (cL / (l : ℝ) ^ 3) * (((i : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹)
    (hconflict : ∀ y v : GridVertex 3 n,
      conflictWeight (GridVertex.originStaircaseFunc (d := 3) (n := n))
        (threeDimGreenAdversaryWeight p m) y v ≤ Δmax) :
    ((2 * c - 1) * (m : ℝ) - 3 * (cL / (l : ℝ) ^ 3)) / Δmax ≤
      (randAdaptiveQueryComplexityWithProb (gridGraph 3 n) c : ℝ) := by
  have : Nonempty (GridVertex 3 n) := nonempty_gridVertex (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [randAdaptiveQueryComplexityWithProb_def]
  exact le_randQueryComplexityWithProb_of_threeDimWalkGreenWeight Fintype.card_pos hl hc hcL
    hΔpos hp hsum hstep hconflict

/-- For $n \ge 1$, $t \ge 1$, and $c \le 1$, the $t$-round randomized query complexity of local
search on the three-dimensional grid graph $G_{3, n}$ satisfies
$((2c - 1) - 3 / n^3) / 3 \le R^{(t)}_c(G_{3, n})$. -/
theorem le_randQueryComplexityWithProb_gridGraph_of_uniformGridWalkStep {n t : ℕ}
    (hn : 1 ≤ n) (ht : 1 ≤ t) {c : ℝ} (hc : c ≤ 1) :
    ((2 * c - 1) - 3 / (n : ℝ) ^ 3) / 3 ≤
      (randQueryComplexityWithProb (gridGraph 3 n) t c : ℝ) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hn3_ne : ((n : ℝ) ^ 3) ≠ 0 := (pow_pos (Nat.cast_pos.mpr hn) 3).ne'
  have hstep : ∀ i < 1, ∀ y : GridVertex 3 n,
      uniformGridWalkStep n (i + 1) y ≤
        ((1 : ℝ) / (n : ℝ) ^ 3) * (((i : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ := by
    intro i hi y
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    simp only [uniformGridWalkStep_apply, CharP.cast_eq_zero, zero_add, Real.one_rpow, inv_one,
      mul_one, le_refl]
  have hconf : ∀ y v : GridVertex 3 n,
      conflictWeight (GridVertex.originStaircaseFunc (d := 3) (n := n))
        (threeDimGreenAdversaryWeight (uniformGridWalkStep n) 1) y v ≤ 3 := fun y v ↦ by
    refine (conflictWeight_threeDimGreenAdversaryWeight_le_pow_mul hn
      (by norm_num : (0 : ℝ) ≤ 1) hstep y v).trans ?_
    exact le_of_eq (by field_simp [hn3_ne])
  have hmain := le_randQueryComplexityWithProb_of_threeDimWalkGreenWeight ht hn hc
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 3)
    (fun i y ↦ uniformGridWalkStep_nonneg n (i + 1) y)
    (fun i _ ↦ sum_uniformGridWalkStep hn (i + 1)) hstep hconf
  have hsimp : ((2 * c - 1) * ((1 : ℕ) : ℝ) - 3 * ((1 : ℝ) / (n : ℝ) ^ 3)) / 3 =
      ((2 * c - 1) - 3 / (n : ℝ) ^ 3) / 3 := by
    push_cast
    ring
  rwa [hsimp] at hmain

/-- For $n \ge 2$ and $t \ge 1$, the $t$-round randomized query complexity of local search on the
three-dimensional grid graph $G_{3, n}$ at threshold $9/10$ satisfies
$17 / 120 \le R^{(t)}(G_{3, n})$. -/
theorem le_randQueryComplexity_gridGraph_of_uniformGridWalkStep {n t : ℕ}
    (hn : 2 ≤ n) (ht : 1 ≤ t) :
    (17 / 120 : ℝ) ≤ (randQueryComplexity (gridGraph 3 n) t : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hpow : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
  have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast hpow
  have hdiv : 3 / (n : ℝ) ^ 3 ≤ 3 / 8 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn3
  rw [randQueryComplexity_def]
  have h := le_randQueryComplexityWithProb_gridGraph_of_uniformGridWalkStep hn1 ht
    (c := 9 / 10) (by norm_num)
  linarith

/-- For $n \ge 2$, the fully adaptive randomized query complexity of local search on the
three-dimensional grid graph $G_{3, n}$ at threshold $9/10$ satisfies
$17 / 120 \le R^{\mathrm{adap}}(G_{3, n})$. -/
theorem le_randAdaptiveQueryComplexity_gridGraph_of_uniformGridWalkStep {n : ℕ} (hn : 2 ≤ n) :
    (17 / 120 : ℝ) ≤ (randAdaptiveQueryComplexity (gridGraph 3 n) : ℝ) := by
  have : Nonempty (GridVertex 3 n) := nonempty_gridVertex (by omega)
  rw [randAdaptiveQueryComplexity_eq]
  exact le_randQueryComplexity_gridGraph_of_uniformGridWalkStep hn Fintype.card_pos

end ThreeDimGreenAdversary

end PaperLib.QueryComplexity
