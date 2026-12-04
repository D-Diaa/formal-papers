/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.GameTheory.RegularizedMatrixGame

/-!
# Unregularized Matrix-Game Gap, Entropic Regularization Bias, and Saddle-Point Stability

Unregularized two-player zero-sum matrix games on finite probability simplices, their exploitability
(Nash gap), entropic regularization bias and Lipschitz stability, and upper hemicontinuity of
entropically regularized saddle points as the regularization parameter vanishes and the payoff
matrix converges, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.GameTheory.matrixPayoff`, `PaperLib.GameTheory.matrixGameValue`,
  `PaperLib.GameTheory.matrixNashSet`: bilinear matrix payoff, minimax value, and compact convex
  Nash equilibrium set on `{p | IsProbDist p} ×ˢ {q | IsProbDist q}`.
* `PaperLib.GameTheory.matrixNashGap`: matrix-game Nash gap (exploitability) over the finite
  probability simplices.
* `PaperLib.GameTheory.entropicRegPayoff`, `PaperLib.GameTheory.entropicRegValue`,
  `PaperLib.GameTheory.entropicRegSaddle`: entropically regularized matrix games using
  `shiftedNegEntropy`.
* `PaperLib.GameTheory.matrixNashDist`: product Euclidean distance to `matrixNashSet`.

## Main results

* `PaperLib.GameTheory.matrixGameValue_eq_maximinValue`,
  `PaperLib.GameTheory.abs_matrixGameValue_sub_le`,
  `PaperLib.GameTheory.nonempty_matrixNashSet`, `PaperLib.GameTheory.isCompact_matrixNashSet`,
  `PaperLib.GameTheory.convex_matrixNashSet`: strong minimax duality, $1$-Lipschitz stability of
  the game value, and nonemptiness, compactness, and convexity of the Nash equilibrium set.
* `PaperLib.GameTheory.matrixNashGap_eq_sup'_sub_inf'`, `PaperLib.GameTheory.matrixNashGap_nonneg`,
  `PaperLib.GameTheory.matrixNashGap_eq_zero_iff`,
  `PaperLib.GameTheory.abs_matrixNashGap_sub_matrix_le`,
  `PaperLib.GameTheory.matrixNashGap_le_add_l1NormVec`,
  `PaperLib.GameTheory.matrixNashGap_regMatrixSaddle_le`: pure-strategy exploitability formula,
  characterization of Nash equilibria, Lipschitz bounds, and regularization bias bound.
* `PaperLib.GameTheory.existsUnique_isSaddlePointOn_entropicRegPayoff`,
  `PaperLib.GameTheory.l1NormVec_entropicRegSaddle_sub_le`,
  `PaperLib.GameTheory.matrixNashGap_entropicRegSaddle_le`,
  `PaperLib.GameTheory.abs_entropicRegValue_sub_matrixGameValue_le`: uniqueness, $(2 / \eta)$
  $\ell^1$-Lipschitz stability, and $\eta (\log |A| + \log |B|)$ gap and value bias bounds.
* `PaperLib.GameTheory.continuous_matrixNashDist`,
  `PaperLib.GameTheory.tendsto_matrixNashDist_zero_of_tendsto_entropicRegSaddle`,
  `PaperLib.GameTheory.tendsto_entropicRegSaddle_of_unique_nash`: continuity of the Nash-set
  distance and upper hemicontinuity (plus full convergence under a unique Nash equilibrium).
* `PaperLib.GameTheory.matrixGameValue_matchingPenniesMatrix`,
  `PaperLib.GameTheory.matrixNashGap_matchingPenniesMatrix_barycenter`,
  `PaperLib.GameTheory.matrixNashGap_matchingPenniesMatrix_pure_pos`,
  `PaperLib.GameTheory.notMem_matrixNashSet_matchingPenniesMatrix_pure`,
  `PaperLib.GameTheory.exists_nontrivial_positive_matrixNashGap`: non-degenerate `Fin 2`
  Matching Pennies examples.

## References

* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Math. Ann. 100 (1928), no. 1, 295–320,
  `doi:10.1007/bf01448847`.
* J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*, Springer,
  New York, 2000, `doi:10.1007/978-1-4612-1394-9`.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`, ISBN `978-0-521-83378-3`.
* Y. Nesterov, *Smooth minimization of non-smooth functions*, Math. Program. 103 (2005), 127–152,
  `doi:10.1007/s10107-004-0552-5`.
* P. Mertikopoulos and W. H. Sandholm, *Learning in Games via Reinforcement and Regularization*,
  Math. Oper. Res. 41 (2016), no. 4, 1297–1324, `doi:10.1287/moor.2016.0778`.

## Tags

matrix game, Nash equilibrium, exploitability, Nash gap, entropic regularization, upper
hemicontinuity
-/

public section

open Filter Set Topology ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace PaperLib.GameTheory

open _root_.GameTheory

/-! ### 1. Unregularized matrix-game payoff, value, and Nash equilibrium set -/

section UnregularizedMatrixGame
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Unregularized bilinear matrix-game payoff
$\sum_{a \in A} \sum_{b \in B} p(a) M_{ab} q(b)$ on finite strategy spaces. -/
@[expose] def matrixPayoff (M : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) : ℝ :=
  ∑ a, ∑ b, p a * M a b * q b

/-- Definitional equality for `matrixPayoff`. -/
theorem matrixPayoff_def (M : Matrix A B ℝ) :
    matrixPayoff M = fun p q ↦ ∑ a, ∑ b, p a * M a b * q b := rfl

/-- Pointwise evaluation formula for `matrixPayoff`. -/
@[grind =] theorem matrixPayoff_apply (M : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) :
    matrixPayoff M p q = ∑ a, ∑ b, p a * M a b * q b := rfl

/-- `matrixPayoff` coincides with `regMatrixPayoff` at regularization parameter `0`. -/
theorem matrixPayoff_eq_regMatrixPayoff_zero (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ)
    (M : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) :
    matrixPayoff M p q = regMatrixPayoff wA wB 0 M p q := by
  simp [matrixPayoff_apply]

private lemma regMatrixPayoff_zero_eq_matrixPayoff (wA : (A → ℝ) → ℝ) (wB : (B → ℝ) → ℝ)
    (M : Matrix A B ℝ) :
    regMatrixPayoff wA wB 0 M = matrixPayoff M := by
  funext p q; exact (matrixPayoff_eq_regMatrixPayoff_zero wA wB M p q).symm

/-- `matrixPayoff` is linear in the payoff matrix `M`. -/
theorem matrixPayoff_sub_matrix (M M' : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) :
    matrixPayoff M p q - matrixPayoff M' p q = matrixPayoff (M - M') p q := by
  simp only [matrixPayoff_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left additivity of `matrixPayoff` in the row strategy. -/
theorem matrixPayoff_add_left (M : Matrix A B ℝ) (p₁ p₂ : A → ℝ) (q : B → ℝ) :
    matrixPayoff M (p₁ + p₂) q = matrixPayoff M p₁ q + matrixPayoff M p₂ q := by
  simp only [matrixPayoff_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left scalar homogeneity of `matrixPayoff` in the row strategy. -/
theorem matrixPayoff_smul_left (M : Matrix A B ℝ) (c : ℝ) (p : A → ℝ) (q : B → ℝ) :
    matrixPayoff M (c • p) q = c * matrixPayoff M p q := by
  simp only [matrixPayoff_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right additivity of `matrixPayoff` in the column strategy. -/
theorem matrixPayoff_add_right (M : Matrix A B ℝ) (p : A → ℝ) (q₁ q₂ : B → ℝ) :
    matrixPayoff M p (q₁ + q₂) = matrixPayoff M p q₁ + matrixPayoff M p q₂ := by
  simp only [matrixPayoff_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right scalar homogeneity of `matrixPayoff` in the column strategy. -/
theorem matrixPayoff_smul_right (M : Matrix A B ℝ) (c : ℝ) (p : A → ℝ) (q : B → ℝ) :
    matrixPayoff M p (c • q) = c * matrixPayoff M p q := by
  simp only [matrixPayoff_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `matrixPayoff M` is jointly continuous on `(A → ℝ) × (B → ℝ)`. -/
@[fun_prop] theorem continuous_matrixPayoff (M : Matrix A B ℝ) :
    Continuous (Function.uncurry (matrixPayoff M)) := by
  change Continuous (fun pq : (A → ℝ) × (B → ℝ) ↦ ∑ a, ∑ b, pq.1 a * M a b * pq.2 b)
  fun_prop

/-- Simplex-weighted matrix payoff is bounded in absolute value by the entrywise matrix norm. -/
theorem abs_matrixPayoff_le_norm (M : Matrix A B ℝ) {p : A → ℝ} (hp : IsProbDist p)
    {q : B → ℝ} (hq : IsProbDist q) :
    |matrixPayoff M p q| ≤ ‖M‖ :=
  abs_bilin_le_norm M hp hq

/-- Matrix perturbation bound `|matrixPayoff M p q - matrixPayoff M' p q| ≤ ‖M - M'‖` on the
probability simplices. -/
theorem abs_matrixPayoff_sub_matrix_le (M M' : Matrix A B ℝ) {p : A → ℝ} (hp : IsProbDist p)
    {q : B → ℝ} (hq : IsProbDist q) :
    |matrixPayoff M p q - matrixPayoff M' p q| ≤ ‖M - M'‖ := by
  rw [matrixPayoff_sub_matrix]
  exact abs_matrixPayoff_le_norm (M - M') hp hq

/-- Left-strategy $\ell^1$ Lipschitz bound for `matrixPayoff` when `IsProbDist q`. -/
theorem abs_matrixPayoff_sub_left_le (M : Matrix A B ℝ) (p₁ p₂ : A → ℝ)
    {q : B → ℝ} (hq : IsProbDist q) :
    |matrixPayoff M p₁ q - matrixPayoff M p₂ q| ≤ ‖M‖ * l1NormVec (p₁ - p₂) := by
  have hsub : matrixPayoff M p₁ q - matrixPayoff M p₂ q =
      ∑ a, ∑ b, (p₁ a - p₂ a) * M a b * q b := by
    simp only [matrixPayoff_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub]
  exact abs_bilin_sub_left_le M p₁ p₂ hq

/-- Right-strategy $\ell^1$ Lipschitz bound for `matrixPayoff` when `IsProbDist p`. -/
theorem abs_matrixPayoff_sub_right_le (M : Matrix A B ℝ) {p : A → ℝ} (hp : IsProbDist p)
    (q₁ q₂ : B → ℝ) :
    |matrixPayoff M p q₁ - matrixPayoff M p q₂| ≤ ‖M‖ * l1NormVec (q₁ - q₂) := by
  have hsub : matrixPayoff M p q₁ - matrixPayoff M p q₂ =
      ∑ a, ∑ b, p a * M a b * (q₁ b - q₂ b) := by
    simp only [matrixPayoff_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub]
  exact abs_bilin_sub_right_le M hp q₁ q₂

/-- Unregularized minimax value of a two-player zero-sum matrix game on the probability simplices.
-/
@[expose] noncomputable def matrixGameValue (M : Matrix A B ℝ) : ℝ :=
  regMatrixValue (fun _ ↦ 0) (fun _ ↦ 0) 0 M

/-- Definitional equality for `matrixGameValue`. -/
theorem matrixGameValue_def (M : Matrix A B ℝ) :
    matrixGameValue M = regMatrixValue (fun _ ↦ 0) (fun _ ↦ 0) 0 M := rfl

/-- `matrixGameValue M` equals the minimax value of `matrixPayoff M` on the probability simplices.
-/
theorem matrixGameValue_eq_minimaxValue (M : Matrix A B ℝ) :
    matrixGameValue M =
      minimaxValue {p | IsProbDist p} {q | IsProbDist q} (matrixPayoff M) := by
  rw [matrixGameValue_def, regMatrixValue_def, regMatrixPayoff_zero_eq_matrixPayoff]

/-- Strong minimax duality: on nonempty finite strategy spaces, `matrixGameValue M` equals the
maximin value of `matrixPayoff M`. -/
theorem matrixGameValue_eq_maximinValue [Nonempty A] [Nonempty B] (M : Matrix A B ℝ) :
    matrixGameValue M =
      maximinValue {p | IsProbDist p} {q | IsProbDist q} (matrixPayoff M) := by
  have h := maximinValue_eq_regMatrixValue (wA := fun _ ↦ 0) (wB := fun _ ↦ 0) le_rfl M
    continuousOn_const continuousOn_const (convexOn_const 0 convex_isProbDist)
    (convexOn_const 0 convex_isProbDist)
  rw [regMatrixPayoff_zero_eq_matrixPayoff] at h
  exact h.symm

/-- At any feasible saddle point `(p, q)` of `matrixPayoff M`, `matrixGameValue M` equals
`matrixPayoff M p q`. -/
theorem matrixGameValue_eq_of_isSaddlePointOn {M : Matrix A B ℝ} {p : A → ℝ} {q : B → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q)
    (hs : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (matrixPayoff M) p q) :
    matrixGameValue M = matrixPayoff M p q := by
  have hs' : IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
      (regMatrixPayoff (fun _ ↦ 0) (fun _ ↦ 0) 0 M) p q := by
    rwa [regMatrixPayoff_zero_eq_matrixPayoff]
  have h := (maximinValue_eq_and_regMatrixValue_eq_of_isSaddlePointOn
    continuousOn_const continuousOn_const hp hq hs').2
  rw [regMatrixPayoff_zero_eq_matrixPayoff] at h
  exact h.symm

/-- Non-expansiveness ($1$-Lipschitz continuity) of `matrixGameValue` in the entrywise matrix
norm. -/
theorem abs_matrixGameValue_sub_le [Nonempty A] [Nonempty B] (M M' : Matrix A B ℝ) :
    |matrixGameValue M - matrixGameValue M'| ≤ ‖M - M'‖ :=
  abs_regMatrixValue_sub_le (wA := fun _ ↦ 0) (wB := fun _ ↦ 0) le_rfl M M'
    continuousOn_const continuousOn_const (convexOn_const 0 convex_isProbDist)
    (convexOn_const 0 convex_isProbDist)

/-- Set of mixed-strategy Nash equilibria (feasible saddle points) of the zero-sum matrix game
`M` on `{p | IsProbDist p} ×ˢ {q | IsProbDist q}`. -/
@[expose] def matrixNashSet (M : Matrix A B ℝ) : Set ((A → ℝ) × (B → ℝ)) :=
  {pq | IsProbDist pq.1 ∧ IsProbDist pq.2 ∧
    IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (matrixPayoff M) pq.1 pq.2}

/-- Definitional equality for `matrixNashSet`. -/
theorem matrixNashSet_def (M : Matrix A B ℝ) :
    matrixNashSet M = {pq | IsProbDist pq.1 ∧ IsProbDist pq.2 ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (matrixPayoff M) pq.1 pq.2} := rfl

/-- Membership characterization for `matrixNashSet`. -/
@[grind =] theorem mem_matrixNashSet_iff (M : Matrix A B ℝ) (pq : (A → ℝ) × (B → ℝ)) :
    pq ∈ matrixNashSet M ↔ IsProbDist pq.1 ∧ IsProbDist pq.2 ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (matrixPayoff M) pq.1 pq.2 := Iff.rfl

/-- First strategy of a Nash equilibrium in `matrixNashSet M` is a probability distribution. -/
theorem isProbDist_fst_of_mem_matrixNashSet {M : Matrix A B ℝ} {pq : (A → ℝ) × (B → ℝ)}
    (hpq : pq ∈ matrixNashSet M) : IsProbDist pq.1 := hpq.1

/-- Second strategy of a Nash equilibrium in `matrixNashSet M` is a probability distribution. -/
theorem isProbDist_snd_of_mem_matrixNashSet {M : Matrix A B ℝ} {pq : (A → ℝ) × (B → ℝ)}
    (hpq : pq ∈ matrixNashSet M) : IsProbDist pq.2 := hpq.2.1

/-- Any element of `matrixNashSet M` is a saddle point of `matrixPayoff M` on the simplices. -/
theorem isSaddlePointOn_of_mem_matrixNashSet {M : Matrix A B ℝ} {pq : (A → ℝ) × (B → ℝ)}
    (hpq : pq ∈ matrixNashSet M) :
    IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (matrixPayoff M) pq.1 pq.2 := hpq.2.2

/-- Every zero-sum matrix game on nonempty finite strategy spaces admits at least one Nash
equilibrium. -/
theorem nonempty_matrixNashSet [Nonempty A] [Nonempty B] (M : Matrix A B ℝ) :
    (matrixNashSet M).Nonempty := by
  obtain ⟨p, hp, q, hq, hs⟩ := exists_isSaddlePointOn_regMatrixPayoff
    (wA := fun _ ↦ 0) (wB := fun _ ↦ 0) le_rfl M continuousOn_const continuousOn_const
    (convexOn_const 0 convex_isProbDist) (convexOn_const 0 convex_isProbDist)
  rw [regMatrixPayoff_zero_eq_matrixPayoff] at hs
  exact ⟨(p, q), hp, hq, hs⟩

/-- The Nash equilibrium set `matrixNashSet M` is closed in `(A → ℝ) × (B → ℝ)`. -/
theorem isClosed_matrixNashSet (M : Matrix A B ℝ) : IsClosed (matrixNashSet M) := by
  have heq : matrixNashSet M = ({p : A → ℝ | IsProbDist p} ×ˢ {q : B → ℝ | IsProbDist q}) ∩
      ⋂ p' ∈ {p : A → ℝ | IsProbDist p}, ⋂ q' ∈ {q : B → ℝ | IsProbDist q},
        {pq : (A → ℝ) × (B → ℝ) | matrixPayoff M pq.1 q' ≤ matrixPayoff M p' pq.2} := by
    ext ⟨p, q⟩
    simp only [mem_matrixNashSet_iff, mem_inter_iff, mem_prod, mem_ofPred_eq, mem_iInter]
    exact ⟨fun ⟨hp, hq, hs⟩ ↦ ⟨⟨hp, hq⟩, fun p' hp' q' hq' ↦ hs p' hp' q' hq'⟩,
      fun ⟨⟨hp, hq⟩, hs⟩ ↦ ⟨hp, hq, fun p' hp' q' hq' ↦ hs p' hp' q' hq'⟩⟩
  rw [heq]
  refine (isClosed_isProbDist.prod isClosed_isProbDist).inter <|
    isClosed_biInter fun p' _ ↦ isClosed_biInter fun q' _ ↦ isClosed_le ?_ ?_
  · exact (continuous_matrixPayoff M).comp (continuous_fst.prodMk continuous_const)
  · exact (continuous_matrixPayoff M).comp (continuous_const.prodMk continuous_snd)

/-- The Nash equilibrium set `matrixNashSet M` is compact in `(A → ℝ) × (B → ℝ)`. -/
theorem isCompact_matrixNashSet (M : Matrix A B ℝ) : IsCompact (matrixNashSet M) :=
  (isCompact_isProbDist.prod isCompact_isProbDist).of_isClosed_subset
    (isClosed_matrixNashSet M) fun _ h ↦ ⟨h.1, h.2.1⟩

/-- The Nash equilibrium set `matrixNashSet M` is convex over `ℝ`. -/
theorem convex_matrixNashSet (M : Matrix A B ℝ) : Convex ℝ (matrixNashSet M) := by
  intro ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ a b ha hb hab
  refine ⟨convex_isProbDist h₁.1 h₂.1 ha hb hab, convex_isProbDist h₁.2.1 h₂.2.1 ha hb hab,
    fun p' hp' q' hq' ↦ ?_⟩
  change matrixPayoff M (a • p₁ + b • p₂) q' ≤ matrixPayoff M p' (a • q₁ + b • q₂)
  rw [matrixPayoff_add_left, matrixPayoff_smul_left, matrixPayoff_smul_left,
    matrixPayoff_add_right, matrixPayoff_smul_right, matrixPayoff_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁.2.2 p' hp' q' hq') ha)
    (mul_le_mul_of_nonneg_left (h₂.2.2 p' hp' q' hq') hb)

/-- Every Nash equilibrium `(p, q) ∈ matrixNashSet M` attains `matrixGameValue M`. -/
theorem matrixPayoff_eq_matrixGameValue_of_mem_matrixNashSet {M : Matrix A B ℝ}
    {pq : (A → ℝ) × (B → ℝ)} (hpq : pq ∈ matrixNashSet M) :
    matrixPayoff M pq.1 pq.2 = matrixGameValue M :=
  (matrixGameValue_eq_of_isSaddlePointOn hpq.1 hpq.2.1 hpq.2.2).symm

end UnregularizedMatrixGame

/-! ### 2. Matrix-game Nash gap (exploitability) and regularization bias bound -/

section MatrixNashGap
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Exploitability (Nash gap) of a strategy pair `(p, q)` in the zero-sum matrix game `M`:
$\mathrm{Gap}_M(p, q) = \sup_{q' \in \Delta_B} p^\top M q' - \inf_{p' \in \Delta_A} (p')^\top M q$.
-/
@[expose] noncomputable def matrixNashGap (M : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) : ℝ :=
  sSup ((fun q' ↦ matrixPayoff M p q') '' {q' | IsProbDist q'}) -
    sInf ((fun p' ↦ matrixPayoff M p' q) '' {p' | IsProbDist p'})

/-- Definitional equality for `matrixNashGap`. -/
theorem matrixNashGap_def (M : Matrix A B ℝ) :
    matrixNashGap M = fun p q ↦
      sSup ((fun q' ↦ matrixPayoff M p q') '' {q' | IsProbDist q'}) -
        sInf ((fun p' ↦ matrixPayoff M p' q) '' {p' | IsProbDist p'}) := rfl

/-- Pointwise evaluation formula for `matrixNashGap`. -/
@[grind =] theorem matrixNashGap_apply (M : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) :
    matrixNashGap M p q =
      sSup ((fun q' ↦ matrixPayoff M p q') '' {q' | IsProbDist q'}) -
        sInf ((fun p' ↦ matrixPayoff M p' q) '' {p' | IsProbDist p'}) := rfl

private lemma bddAbove_image_matrixPayoff_right (M : Matrix A B ℝ) (p : A → ℝ) :
    BddAbove ((fun q' ↦ matrixPayoff M p q') '' {q' | IsProbDist q'}) :=
  (isCompact_isProbDist.image
    ((continuous_matrixPayoff M).comp (continuous_const.prodMk continuous_id))).bddAbove

private lemma bddBelow_image_matrixPayoff_left (M : Matrix A B ℝ) (q : B → ℝ) :
    BddBelow ((fun p' ↦ matrixPayoff M p' q) '' {p' | IsProbDist p'}) :=
  (isCompact_isProbDist.image
    ((continuous_matrixPayoff M).comp (continuous_id.prodMk continuous_const))).bddBelow

private lemma matrixPayoff_single_right [DecidableEq B] (M : Matrix A B ℝ) (p : A → ℝ) (b : B) :
    matrixPayoff M p (Pi.single b (1 : ℝ)) = ∑ a, p a * M a b := by
  simp only [matrixPayoff_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [hb']
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma matrixPayoff_single_left [DecidableEq A] (M : Matrix A B ℝ) (a : A) (q : B → ℝ) :
    matrixPayoff M (Pi.single a (1 : ℝ)) q = ∑ b, M a b * q b := by
  simp only [matrixPayoff_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; simp [ha']
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma sSup_matrixPayoff_eq_sup' [Nonempty B] (M : Matrix A B ℝ) (p : A → ℝ) :
    sSup ((fun q' ↦ matrixPayoff M p q') '' {q' | IsProbDist q'}) =
      Finset.univ.sup' Finset.univ_nonempty (fun b ↦ ∑ a, p a * M a b) := by
  classical
  set u := Finset.univ.sup' Finset.univ_nonempty (fun b ↦ ∑ a, p a * M a b)
  apply le_antisymm
  · refine csSup_le (nonempty_isProbDist.image _) ?_
    rintro _ ⟨q', hq', rfl⟩
    calc matrixPayoff M p q'
        = ∑ b, (∑ a, p a * M a b) * q' b := by
            rw [matrixPayoff_apply, Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]
      _ ≤ ∑ b, u * q' b := Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right
            (Finset.le_sup' (f := fun b ↦ ∑ a, p a * M a b) (Finset.mem_univ b)) (hq'.nonneg b)
      _ = u := by rw [← Finset.mul_sum, hq'.sum_eq_one, mul_one]
  · refine Finset.sup'_le _ _ fun b _ ↦ ?_
    rw [← matrixPayoff_single_right M p b]
    exact le_csSup (bddAbove_image_matrixPayoff_right M p)
      ⟨Pi.single b (1 : ℝ), isProbDist_pi_single b, rfl⟩

private lemma sInf_matrixPayoff_eq_inf' [Nonempty A] (M : Matrix A B ℝ) (q : B → ℝ) :
    sInf ((fun p' ↦ matrixPayoff M p' q) '' {p' | IsProbDist p'}) =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ ∑ b, M a b * q b) := by
  classical
  set l := Finset.univ.inf' Finset.univ_nonempty (fun a ↦ ∑ b, M a b * q b)
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun a _ ↦ ?_
    rw [← matrixPayoff_single_left M a q]
    exact csInf_le (bddBelow_image_matrixPayoff_left M q)
      ⟨Pi.single a (1 : ℝ), isProbDist_pi_single a, rfl⟩
  · refine le_csInf (nonempty_isProbDist.image _) ?_
    rintro _ ⟨p', hp', rfl⟩
    calc l = ∑ a, p' a * l := by rw [← Finset.sum_mul, hp'.sum_eq_one, one_mul]
      _ ≤ ∑ a, p' a * (∑ b, M a b * q b) := Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.inf'_le (f := fun a ↦ ∑ b, M a b * q b) (Finset.mem_univ a)) (hp'.nonneg a)
      _ = matrixPayoff M p' q := by
            rw [matrixPayoff_apply]
            exact Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sSup_matrixPayoff_sub_le_of_pointwise {M N : Matrix A B ℝ} {p p' : A → ℝ}
    {q : B → ℝ} (hq : IsProbDist q) {δ : ℝ}
    (hpt : ∀ q', IsProbDist q' → matrixPayoff M p q' - matrixPayoff N p' q' ≤ δ) :
    sSup ((fun q' ↦ matrixPayoff M p q') '' {q' | IsProbDist q'}) -
      sSup ((fun q' ↦ matrixPayoff N p' q') '' {q' | IsProbDist q'}) ≤ δ := by
  have hle : sSup ((fun q' ↦ matrixPayoff M p q') '' {q' | IsProbDist q'}) ≤
      sSup ((fun q' ↦ matrixPayoff N p' q') '' {q' | IsProbDist q'}) + δ := by
    refine csSup_le ⟨_, ⟨q, hq, rfl⟩⟩ ?_
    rintro _ ⟨q', hq', rfl⟩
    have h1 := le_csSup (bddAbove_image_matrixPayoff_right N p') ⟨q', hq', rfl⟩
    have h2 := hpt q' hq'
    linarith
  linarith

private lemma sInf_matrixPayoff_sub_le_of_pointwise {M N : Matrix A B ℝ} {p : A → ℝ}
    {q q' : B → ℝ} (hp : IsProbDist p) {δ : ℝ}
    (hpt : ∀ p', IsProbDist p' → matrixPayoff M p' q - matrixPayoff N p' q' ≤ δ) :
    sInf ((fun p' ↦ matrixPayoff M p' q) '' {p' | IsProbDist p'}) -
      sInf ((fun p' ↦ matrixPayoff N p' q') '' {p' | IsProbDist p'}) ≤ δ := by
  have hle : sInf ((fun p' ↦ matrixPayoff M p' q) '' {p' | IsProbDist p'}) - δ ≤
      sInf ((fun p' ↦ matrixPayoff N p' q') '' {p' | IsProbDist p'}) := by
    refine le_csInf ⟨_, ⟨p, hp, rfl⟩⟩ ?_
    rintro _ ⟨p', hp', rfl⟩
    have h1 := csInf_le (bddBelow_image_matrixPayoff_left M q) ⟨p', hp', rfl⟩
    have h2 := hpt p' hp'
    linarith
  linarith

/-- Pure-strategy formula for `matrixNashGap`: the best-response supremum and infimum over the
simplices are attained at pure actions. -/
theorem matrixNashGap_eq_sup'_sub_inf' [Nonempty A] [Nonempty B] (M : Matrix A B ℝ)
    (p : A → ℝ) (q : B → ℝ) :
    matrixNashGap M p q =
      Finset.univ.sup' Finset.univ_nonempty (fun b ↦ ∑ a, p a * M a b) -
        Finset.univ.inf' Finset.univ_nonempty (fun a ↦ ∑ b, M a b * q b) := by
  rw [matrixNashGap_apply, sSup_matrixPayoff_eq_sup', sInf_matrixPayoff_eq_inf']

/-- `matrixNashGap M p q` is nonnegative for any feasible probability distributions `p`, `q`. -/
theorem matrixNashGap_nonneg (M : Matrix A B ℝ) {p : A → ℝ} (hp : IsProbDist p)
    {q : B → ℝ} (hq : IsProbDist q) :
    0 ≤ matrixNashGap M p q := by
  rw [matrixNashGap_apply]
  have hup : matrixPayoff M p q ≤ sSup ((fun q' ↦ matrixPayoff M p q') '' {q' | IsProbDist q'}) :=
    le_csSup (bddAbove_image_matrixPayoff_right M p) ⟨q, hq, rfl⟩
  have hlo : sInf ((fun p' ↦ matrixPayoff M p' q) '' {p' | IsProbDist p'}) ≤ matrixPayoff M p q :=
    csInf_le (bddBelow_image_matrixPayoff_left M q) ⟨p, hp, rfl⟩
  linarith

/-- On feasible probability distributions `p`, `q`, `matrixNashGap M p q = 0` iff `(p, q)` is a
Nash equilibrium of `M`. -/
theorem matrixNashGap_eq_zero_iff (M : Matrix A B ℝ) {p : A → ℝ} (hp : IsProbDist p)
    {q : B → ℝ} (hq : IsProbDist q) :
    matrixNashGap M p q = 0 ↔ (p, q) ∈ matrixNashSet M := by
  constructor
  · intro h0
    rw [matrixNashGap_apply, sub_eq_zero] at h0
    refine ⟨hp, hq, fun p' hp' q' hq' ↦ ?_⟩
    calc matrixPayoff M p q'
        ≤ sSup ((fun q'' ↦ matrixPayoff M p q'') '' {q'' | IsProbDist q''}) :=
          le_csSup (bddAbove_image_matrixPayoff_right M p) ⟨q', hq', rfl⟩
      _ = sInf ((fun p'' ↦ matrixPayoff M p'' q) '' {p'' | IsProbDist p''}) := h0
      _ ≤ matrixPayoff M p' q :=
          csInf_le (bddBelow_image_matrixPayoff_left M q) ⟨p', hp', rfl⟩
  · rintro ⟨_, _, hs⟩
    have hnn := matrixNashGap_nonneg M hp hq
    have hup : sSup ((fun q' ↦ matrixPayoff M p q') '' {q' | IsProbDist q'}) ≤
        matrixPayoff M p q := by
      refine csSup_le ⟨_, ⟨q, hq, rfl⟩⟩ ?_
      rintro _ ⟨q', hq', rfl⟩; exact hs p hp q' hq'
    have hlo : matrixPayoff M p q ≤
        sInf ((fun p' ↦ matrixPayoff M p' q) '' {p' | IsProbDist p'}) := by
      refine le_csInf ⟨_, ⟨p, hp, rfl⟩⟩ ?_
      rintro _ ⟨p', hp', rfl⟩; exact hs p' hp' q hq
    rw [matrixNashGap_apply] at hnn ⊢
    linarith

/-- $2$-Lipschitz continuity of `matrixNashGap` with respect to the payoff matrix in the entrywise
norm. -/
theorem abs_matrixNashGap_sub_matrix_le (M M' : Matrix A B ℝ) {p : A → ℝ} (hp : IsProbDist p)
    {q : B → ℝ} (hq : IsProbDist q) :
    |matrixNashGap M p q - matrixNashGap M' p q| ≤ 2 * ‖M - M'‖ := by
  have hsup : ∀ N N' : Matrix A B ℝ,
      sSup ((fun q' ↦ matrixPayoff N p q') '' {q' | IsProbDist q'}) -
        sSup ((fun q' ↦ matrixPayoff N' p q') '' {q' | IsProbDist q'}) ≤ ‖N - N'‖ := fun N N' ↦
    sSup_matrixPayoff_sub_le_of_pointwise hq fun q' hq' ↦
      (le_abs_self _).trans (abs_matrixPayoff_sub_matrix_le N N' hp hq')
  have hinf : ∀ N N' : Matrix A B ℝ,
      sInf ((fun p' ↦ matrixPayoff N p' q) '' {p' | IsProbDist p'}) -
        sInf ((fun p' ↦ matrixPayoff N' p' q) '' {p' | IsProbDist p'}) ≤ ‖N - N'‖ := fun N N' ↦
    sInf_matrixPayoff_sub_le_of_pointwise hp fun p' hp' ↦
      (le_abs_self _).trans (abs_matrixPayoff_sub_matrix_le N N' hp' hq)
  have hS1 := hsup M M'; have hS2 := norm_sub_rev M' M ▸ hsup M' M
  have hI1 := hinf M M'; have hI2 := norm_sub_rev M' M ▸ hinf M' M
  rw [matrixNashGap_apply, matrixNashGap_apply, abs_sub_le_iff]
  constructor <;> linarith

/-- Strategy perturbation bound for `matrixNashGap` in terms of the $\ell^1$ strategy distances. -/
theorem matrixNashGap_le_add_l1NormVec [Nonempty A] [Nonempty B] (M : Matrix A B ℝ)
    (p p' : A → ℝ) (q q' : B → ℝ) :
    matrixNashGap M p' q' ≤
      matrixNashGap M p q + ‖M‖ * (l1NormVec (p' - p) + l1NormVec (q' - q)) := by
  obtain ⟨p₀, hp₀⟩ := nonempty_isProbDist (A := A)
  obtain ⟨q₀, hq₀⟩ := nonempty_isProbDist (A := B)
  have hsup := sSup_matrixPayoff_sub_le_of_pointwise hq₀ (M := M) (N := M) (p := p') (p' := p)
    fun q'' hq'' ↦ (le_abs_self _).trans (abs_matrixPayoff_sub_left_le M p' p hq'')
  have hinf := sInf_matrixPayoff_sub_le_of_pointwise hp₀ (M := M) (N := M) (q := q) (q' := q')
    fun p'' hp'' ↦ (le_abs_self _).trans
      (l1NormVec_sub_comm q q' ▸ abs_matrixPayoff_sub_right_le M hp'' q q')
  rw [matrixNashGap_apply, matrixNashGap_apply]
  linarith

/-- **Regularization bias bound for `matrixNashGap`**: if `wA`, `wB` are continuous convex
penalties bounded on the simplices by `0 ≤ wA ≤ CA` and `0 ≤ wB ≤ CB`, then for `0 ≤ η`, the
unregularized Nash gap of `regMatrixSaddle wA wB η M` is at most `η * (CA + CB)`. -/
theorem matrixNashGap_regMatrixSaddle_le [Nonempty A] [Nonempty B]
    {wA : (A → ℝ) → ℝ} {wB : (B → ℝ) → ℝ} {CA CB η : ℝ} (hη : 0 ≤ η) (M : Matrix A B ℝ)
    (hwA_cont : ContinuousOn wA {p | IsProbDist p})
    (hwB_cont : ContinuousOn wB {q | IsProbDist q})
    (hwA_conv : ConvexOn ℝ {p | IsProbDist p} wA)
    (hwB_conv : ConvexOn ℝ {q | IsProbDist q} wB)
    (hwA_nn : ∀ p, IsProbDist p → 0 ≤ wA p) (hwA_le : ∀ p, IsProbDist p → wA p ≤ CA)
    (hwB_nn : ∀ q, IsProbDist q → 0 ≤ wB q) (hwB_le : ∀ q, IsProbDist q → wB q ≤ CB) :
    matrixNashGap M (regMatrixSaddle wA wB η M).1 (regMatrixSaddle wA wB η M).2 ≤
      η * (CA + CB) := by
  obtain ⟨hp, hq, hs⟩ := regMatrixSaddle_spec hη M hwA_cont hwB_cont hwA_conv hwB_conv
  set p := (regMatrixSaddle wA wB η M).1
  set q := (regMatrixSaddle wA wB η M).2
  have hsup : sSup ((fun q' ↦ matrixPayoff M p q') '' {q' | IsProbDist q'}) ≤
      matrixPayoff M p q + η * CB := by
    refine csSup_le (nonempty_isProbDist.image _) ?_
    rintro _ ⟨q', hq', rfl⟩
    have hsd := hs p hp q' hq'
    rw [regMatrixPayoff_apply, regMatrixPayoff_apply] at hsd
    have hdiff : wB q' - wB q ≤ CB := by linarith [hwB_le q' hq', hwB_nn q hq]
    have hmul : η * (wB q' - wB q) ≤ η * CB := mul_le_mul_of_nonneg_left hdiff hη
    dsimp only
    rw [matrixPayoff_apply, matrixPayoff_apply]
    linarith
  have hinf : matrixPayoff M p q - η * CA ≤
      sInf ((fun p' ↦ matrixPayoff M p' q) '' {p' | IsProbDist p'}) := by
    refine le_csInf (nonempty_isProbDist.image _) ?_
    rintro _ ⟨p', hp', rfl⟩
    have hsd := hs p' hp' q hq
    rw [regMatrixPayoff_apply, regMatrixPayoff_apply] at hsd
    have hdiff : wA p' - wA p ≤ CA := by linarith [hwA_le p' hp', hwA_nn p hp]
    have hmul : η * (wA p' - wA p) ≤ η * CA := mul_le_mul_of_nonneg_left hdiff hη
    dsimp only
    rw [matrixPayoff_apply, matrixPayoff_apply]
    linarith
  rw [matrixNashGap_apply]
  linarith

end MatrixNashGap

/-! ### 3. Entropically regularized matrix games -/

section EntropicRegularizedGame
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Entropically regularized matrix-game payoff using `shiftedNegEntropy` on both simplices. -/
@[expose] noncomputable def entropicRegPayoff (η : ℝ) (M : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) :
    ℝ :=
  regMatrixPayoff shiftedNegEntropy shiftedNegEntropy η M p q

/-- Definitional equality for `entropicRegPayoff`. -/
theorem entropicRegPayoff_def (η : ℝ) (M : Matrix A B ℝ) :
    entropicRegPayoff η M = regMatrixPayoff shiftedNegEntropy shiftedNegEntropy η M := rfl

/-- Pointwise evaluation formula for `entropicRegPayoff`. -/
@[grind =] theorem entropicRegPayoff_apply (η : ℝ) (M : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) :
    entropicRegPayoff η M p q =
      matrixPayoff M p q + η * shiftedNegEntropy p - η * shiftedNegEntropy q := rfl

/-- At `η = 0`, `entropicRegPayoff 0 M` reduces to the unregularized `matrixPayoff M`. -/
@[simp, grind =] theorem entropicRegPayoff_zero (M : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) :
    entropicRegPayoff 0 M p q = matrixPayoff M p q := by
  simp [entropicRegPayoff_apply]

/-- Minimax value of the entropically regularized matrix game at regularization strength `η`. -/
@[expose] noncomputable def entropicRegValue (η : ℝ) (M : Matrix A B ℝ) : ℝ :=
  regMatrixValue shiftedNegEntropy shiftedNegEntropy η M

/-- Definitional equality for `entropicRegValue`. -/
theorem entropicRegValue_def (η : ℝ) (M : Matrix A B ℝ) :
    entropicRegValue η M = regMatrixValue shiftedNegEntropy shiftedNegEntropy η M := rfl

/-- At `η = 0`, `entropicRegValue 0 M` equals `matrixGameValue M`. -/
@[simp, grind =] theorem entropicRegValue_zero (M : Matrix A B ℝ) :
    entropicRegValue 0 M = matrixGameValue M := by
  rw [entropicRegValue_def, regMatrixValue_def, regMatrixPayoff_zero_eq_matrixPayoff,
    matrixGameValue_eq_minimaxValue]

/-- Canonical saddle-point selector for the entropically regularized matrix game. -/
@[expose] noncomputable def entropicRegSaddle (η : ℝ) (M : Matrix A B ℝ) : (A → ℝ) × (B → ℝ) :=
  regMatrixSaddle shiftedNegEntropy shiftedNegEntropy η M

/-- Definitional equality for `entropicRegSaddle`. -/
theorem entropicRegSaddle_def (η : ℝ) (M : Matrix A B ℝ) :
    entropicRegSaddle η M = regMatrixSaddle shiftedNegEntropy shiftedNegEntropy η M := rfl

private lemma convexOn_shiftedNegEntropy {C : Type*} [Fintype C] :
    ConvexOn ℝ {p : C → ℝ | IsProbDist p} shiftedNegEntropy :=
  isStronglyConvexWrt_l1NormVec_shiftedNegEntropy.convexOn zero_le_one

/-- For `0 < η` on nonempty finite strategy spaces, the entropically regularized matrix game
admits a unique feasible saddle point. -/
theorem existsUnique_isSaddlePointOn_entropicRegPayoff [Nonempty A] [Nonempty B]
    {η : ℝ} (hη : 0 < η) (M : Matrix A B ℝ) :
    ∃! pq : (A → ℝ) × (B → ℝ), IsProbDist pq.1 ∧ IsProbDist pq.2 ∧
      IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q}
        (entropicRegPayoff η M) pq.1 pq.2 :=
  existsUnique_isSaddlePointOn_regMatrixPayoff zero_lt_one hη
    isStronglyConvexWrt_l1NormVec_shiftedNegEntropy
    isStronglyConvexWrt_l1NormVec_shiftedNegEntropy M
    continuous_shiftedNegEntropy.continuousOn continuous_shiftedNegEntropy.continuousOn

/-- First component of `entropicRegSaddle η M` lies in the probability simplex for `0 ≤ η`. -/
theorem entropicRegSaddle_mem_fst [Nonempty A] [Nonempty B] {η : ℝ} (hη : 0 ≤ η)
    (M : Matrix A B ℝ) : IsProbDist (entropicRegSaddle η M).1 :=
  regMatrixSaddle_mem_fst hη M continuous_shiftedNegEntropy.continuousOn
    continuous_shiftedNegEntropy.continuousOn convexOn_shiftedNegEntropy convexOn_shiftedNegEntropy

/-- Second component of `entropicRegSaddle η M` lies in the probability simplex for `0 ≤ η`. -/
theorem entropicRegSaddle_mem_snd [Nonempty A] [Nonempty B] {η : ℝ} (hη : 0 ≤ η)
    (M : Matrix A B ℝ) : IsProbDist (entropicRegSaddle η M).2 :=
  regMatrixSaddle_mem_snd hη M continuous_shiftedNegEntropy.continuousOn
    continuous_shiftedNegEntropy.continuousOn convexOn_shiftedNegEntropy convexOn_shiftedNegEntropy

/-- `entropicRegSaddle η M` is a feasible saddle point of `entropicRegPayoff η M` for `0 ≤ η`. -/
theorem entropicRegSaddle_isSaddlePointOn [Nonempty A] [Nonempty B] {η : ℝ} (hη : 0 ≤ η)
    (M : Matrix A B ℝ) :
    IsSaddlePointOn {p | IsProbDist p} {q | IsProbDist q} (entropicRegPayoff η M)
      (entropicRegSaddle η M).1 (entropicRegSaddle η M).2 :=
  regMatrixSaddle_isSaddlePointOn hη M continuous_shiftedNegEntropy.continuousOn
    continuous_shiftedNegEntropy.continuousOn convexOn_shiftedNegEntropy convexOn_shiftedNegEntropy

/-- Evaluating `entropicRegPayoff η M` at `entropicRegSaddle η M` yields `entropicRegValue η M`. -/
theorem entropicRegSaddle_payoff_eq_entropicRegValue [Nonempty A] [Nonempty B]
    {η : ℝ} (hη : 0 ≤ η) (M : Matrix A B ℝ) :
    entropicRegPayoff η M (entropicRegSaddle η M).1 (entropicRegSaddle η M).2 =
      entropicRegValue η M :=
  regMatrixSaddle_payoff_eq_regMatrixValue hη M continuous_shiftedNegEntropy.continuousOn
    continuous_shiftedNegEntropy.continuousOn convexOn_shiftedNegEntropy convexOn_shiftedNegEntropy

/-- $(2 / \eta)$ $\ell^1$-Lipschitz stability of `entropicRegSaddle η` in the payoff matrix. -/
theorem l1NormVec_entropicRegSaddle_sub_le [Nonempty A] [Nonempty B] {η : ℝ} (hη : 0 < η)
    (M M' : Matrix A B ℝ) :
    l1NormVec ((entropicRegSaddle η M).1 - (entropicRegSaddle η M').1) +
        l1NormVec ((entropicRegSaddle η M).2 - (entropicRegSaddle η M').2) ≤
      (2 / η) * ‖M - M'‖ := by
  rw [entropicRegSaddle_def, entropicRegSaddle_def]
  simpa only [one_mul] using l1NormVec_regMatrixSaddle_sub_le zero_lt_one hη
    isStronglyConvexWrt_l1NormVec_shiftedNegEntropy
    isStronglyConvexWrt_l1NormVec_shiftedNegEntropy M M'
    continuous_shiftedNegEntropy.continuousOn continuous_shiftedNegEntropy.continuousOn

/-- Unregularized Nash-gap bias bound for `entropicRegSaddle η M`:
`matrixNashGap M (entropicRegSaddle η M).1 (entropicRegSaddle η M).2 ≤ η * (log |A| + log |B|)`. -/
theorem matrixNashGap_entropicRegSaddle_le [Nonempty A] [Nonempty B] {η : ℝ} (hη : 0 ≤ η)
    (M : Matrix A B ℝ) :
    matrixNashGap M (entropicRegSaddle η M).1 (entropicRegSaddle η M).2 ≤
      η * (Real.log (Fintype.card A) + Real.log (Fintype.card B)) :=
  matrixNashGap_regMatrixSaddle_le hη M
    continuous_shiftedNegEntropy.continuousOn continuous_shiftedNegEntropy.continuousOn
    convexOn_shiftedNegEntropy convexOn_shiftedNegEntropy
    (fun _ hp ↦ shiftedNegEntropy_nonneg hp) (fun _ hp ↦ shiftedNegEntropy_le_log_card hp)
    (fun _ hq ↦ shiftedNegEntropy_nonneg hq) (fun _ hq ↦ shiftedNegEntropy_le_log_card hq)

/-- Value approximation bound between entropically regularized and unregularized matrix games:
`|entropicRegValue η M - matrixGameValue M| ≤ η * (log |A| + log |B|)`. -/
theorem abs_entropicRegValue_sub_matrixGameValue_le [Nonempty A] [Nonempty B]
    {η : ℝ} (hη : 0 ≤ η) (M : Matrix A B ℝ) :
    |entropicRegValue η M - matrixGameValue M| ≤
      η * (Real.log (Fintype.card A) + Real.log (Fintype.card B)) := by
  obtain ⟨⟨p₀, q₀⟩, hp₀, hq₀, hs₀⟩ := nonempty_matrixNashSet M
  have hv₀ : matrixPayoff M p₀ q₀ = matrixGameValue M :=
    matrixPayoff_eq_matrixGameValue_of_mem_matrixNashSet ⟨hp₀, hq₀, hs₀⟩
  set pη := (entropicRegSaddle η M).1
  set qη := (entropicRegSaddle η M).2
  have hpη : IsProbDist pη := entropicRegSaddle_mem_fst hη M
  have hqη : IsProbDist qη := entropicRegSaddle_mem_snd hη M
  have hsη := entropicRegSaddle_isSaddlePointOn hη M
  have hvη : entropicRegPayoff η M pη qη = entropicRegValue η M :=
    entropicRegSaddle_payoff_eq_entropicRegValue hη M
  have hlogA_nn : 0 ≤ Real.log (Fintype.card A) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hlogB_nn : 0 ≤ Real.log (Fintype.card B) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hup : entropicRegValue η M - matrixGameValue M ≤
      η * (Real.log (Fintype.card A) + Real.log (Fintype.card B)) := by
    have h1 := hsη p₀ hp₀ qη hqη
    have h2 := hs₀ p₀ hp₀ qη hqη
    rw [entropicRegPayoff_apply, entropicRegPayoff_apply] at h1
    rw [← hvη, entropicRegPayoff_apply, ← hv₀]
    have hHA : η * shiftedNegEntropy p₀ ≤ η * Real.log (Fintype.card A) :=
      mul_le_mul_of_nonneg_left (shiftedNegEntropy_le_log_card hp₀) hη
    have hHB : 0 ≤ η * shiftedNegEntropy qη := mul_nonneg hη (shiftedNegEntropy_nonneg hqη)
    have hlogB : 0 ≤ η * Real.log (Fintype.card B) := mul_nonneg hη hlogB_nn
    linarith
  have hlo : matrixGameValue M - entropicRegValue η M ≤
      η * (Real.log (Fintype.card A) + Real.log (Fintype.card B)) := by
    have h1 := hsη pη hpη q₀ hq₀
    have h2 := hs₀ pη hpη q₀ hq₀
    rw [entropicRegPayoff_apply, entropicRegPayoff_apply] at h1
    rw [← hvη, entropicRegPayoff_apply, ← hv₀]
    have hHB : η * shiftedNegEntropy q₀ ≤ η * Real.log (Fintype.card B) :=
      mul_le_mul_of_nonneg_left (shiftedNegEntropy_le_log_card hq₀) hη
    have hHA : 0 ≤ η * shiftedNegEntropy pη := mul_nonneg hη (shiftedNegEntropy_nonneg hpη)
    have hlogA : 0 ≤ η * Real.log (Fintype.card A) := mul_nonneg hη hlogA_nn
    linarith
  exact abs_sub_le_iff.mpr ⟨hup, hlo⟩

end EntropicRegularizedGame

/-! ### 4. Euclidean distance to the Nash set and upper hemicontinuity -/

section NashDistanceAndStability
variable {A B : Type*} [Fintype A] [Fintype B]

private noncomputable def euclidProdDist (x y : (A → ℝ) × (B → ℝ)) : ℝ :=
  Real.sqrt ((∑ a, (x.1 a - y.1 a) ^ 2) + (∑ b, (x.2 b - y.2 b) ^ 2))

private lemma euclidProdDist_nonneg (x y : (A → ℝ) × (B → ℝ)) : 0 ≤ euclidProdDist x y :=
  Real.sqrt_nonneg _

private lemma euclidProdDist_self (x : (A → ℝ) × (B → ℝ)) : euclidProdDist x x = 0 := by
  simp [euclidProdDist]

private lemma euclidProdDist_comm (x y : (A → ℝ) × (B → ℝ)) :
    euclidProdDist x y = euclidProdDist y x := by
  simp only [euclidProdDist]
  congr 1
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma euclidProdDist_eq_zero_iff (x y : (A → ℝ) × (B → ℝ)) :
    euclidProdDist x y = 0 ↔ x = y := by
  have hnnA : 0 ≤ ∑ a, (x.1 a - y.1 a) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnnB : 0 ≤ ∑ b, (x.2 b - y.2 b) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [euclidProdDist, Real.sqrt_eq_zero (add_nonneg hnnA hnnB),
    add_eq_zero_iff_of_nonneg hnnA hnnB,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · rintro ⟨hA, hB⟩
    exact Prod.ext
      (funext fun a ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hA a (Finset.mem_univ a))))
      (funext fun b ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hB b (Finset.mem_univ b))))
  · rintro rfl
    exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private lemma euclidProdDist_triangle (x y z : (A → ℝ) × (B → ℝ)) :
    euclidProdDist x z ≤ euclidProdDist x y + euclidProdDist y z := by
  let u : A ⊕ B → ℝ := Sum.elim (fun a ↦ x.1 a - y.1 a) (fun b ↦ x.2 b - y.2 b)
  let v : A ⊕ B → ℝ := Sum.elim (fun a ↦ y.1 a - z.1 a) (fun b ↦ y.2 b - z.2 b)
  have hu : ∑ i, u i ^ 2 = (∑ a, (x.1 a - y.1 a) ^ 2) + (∑ b, (x.2 b - y.2 b) ^ 2) := by
    simp [u, Fintype.sum_sum_type]
  have hv : ∑ i, v i ^ 2 = (∑ a, (y.1 a - z.1 a) ^ 2) + (∑ b, (y.2 b - z.2 b) ^ 2) := by
    simp [v, Fintype.sum_sum_type]
  have huv : ∑ i, (u i + v i) ^ 2 = (∑ a, (x.1 a - z.1 a) ^ 2) + (∑ b, (x.2 b - z.2 b) ^ 2) := by
    simp only [Fintype.sum_sum_type, u, v, Sum.elim_inl, Sum.elim_inr]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hU_nn : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV_nn : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdot : ∑ i, u i * v i ≤ Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2) := by
    have hsq : (∑ i, u i * v i) ^ 2 ≤
        (Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hU_nn, Real.sq_sqrt hV_nn]; exact hcs
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hexp : ∑ i, (u i + v i) ^ 2 =
      (∑ i, u i ^ 2) + 2 * (∑ i, u i * v i) + (∑ i, v i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq_le : ∑ i, (u i + v i) ^ 2 ≤
      (Real.sqrt (∑ i, u i ^ 2) + Real.sqrt (∑ i, v i ^ 2)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hU_nn, Real.sq_sqrt hV_nn]; linarith
  simpa only [euclidProdDist, ← hu, ← hv, ← huv] using
    (Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq_le⟩)

private lemma continuous_euclidProdDist_left (y : (A → ℝ) × (B → ℝ)) :
    Continuous (fun x ↦ euclidProdDist x y) := by
  unfold euclidProdDist; fun_prop

private lemma continuous_euclidProdDist_right (x : (A → ℝ) × (B → ℝ)) :
    Continuous (fun y ↦ euclidProdDist x y) := by
  unfold euclidProdDist; fun_prop

/-- Euclidean distance from a strategy pair `(p, q)` to the Nash equilibrium set `matrixNashSet M`.
-/
@[expose] noncomputable def matrixNashDist (M : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) : ℝ :=
  sInf ((fun pq : (A → ℝ) × (B → ℝ) ↦
    Real.sqrt ((∑ a, (p a - pq.1 a) ^ 2) + (∑ b, (q b - pq.2 b) ^ 2))) '' matrixNashSet M)

/-- Definitional equality for `matrixNashDist`. -/
theorem matrixNashDist_def (M : Matrix A B ℝ) :
    matrixNashDist M = fun p q ↦ sInf ((fun pq : (A → ℝ) × (B → ℝ) ↦
      Real.sqrt ((∑ a, (p a - pq.1 a) ^ 2) + (∑ b, (q b - pq.2 b) ^ 2))) ''
        matrixNashSet M) := rfl

/-- `matrixNashDist M p q` is always nonnegative. -/
theorem matrixNashDist_nonneg (M : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ) :
    0 ≤ matrixNashDist M p q :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ Real.sqrt_nonneg _

/-- `matrixNashDist M p q` is bounded above by the Euclidean distance to any Nash equilibrium
`pq ∈ matrixNashSet M`. -/
theorem matrixNashDist_le_of_mem {M : Matrix A B ℝ} {p : A → ℝ} {q : B → ℝ}
    {pq : (A → ℝ) × (B → ℝ)} (hpq : pq ∈ matrixNashSet M) :
    matrixNashDist M p q ≤
      Real.sqrt ((∑ a, (p a - pq.1 a) ^ 2) + (∑ b, (q b - pq.2 b) ^ 2)) :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ Real.sqrt_nonneg _⟩ ⟨pq, hpq, rfl⟩

/-- On nonempty finite strategy spaces, `matrixNashDist M p q = 0` iff `(p, q) ∈ matrixNashSet M`.
-/
theorem matrixNashDist_eq_zero_iff [Nonempty A] [Nonempty B] (M : Matrix A B ℝ)
    (p : A → ℝ) (q : B → ℝ) :
    matrixNashDist M p q = 0 ↔ (p, q) ∈ matrixNashSet M := by
  constructor
  · intro h0
    obtain ⟨pqStar, hpqStar, hmin⟩ := (isCompact_matrixNashSet M).exists_isMinOn
      (nonempty_matrixNashSet M) (continuous_euclidProdDist_right (p, q)).continuousOn
    have hle : euclidProdDist (p, q) pqStar ≤ matrixNashDist M p q := by
      refine le_csInf ((nonempty_matrixNashSet M).image _) ?_
      rintro _ ⟨pq, hpq, rfl⟩; exact hmin hpq
    have heq0 : euclidProdDist (p, q) pqStar = 0 :=
      le_antisymm (hle.trans_eq h0) (euclidProdDist_nonneg _ _)
    rwa [(euclidProdDist_eq_zero_iff (p, q) pqStar).mp heq0]
  · intro hpq
    exact le_antisymm
      ((matrixNashDist_le_of_mem hpq).trans_eq (euclidProdDist_self (p, q)))
      (matrixNashDist_nonneg M p q)

/-- `matrixNashDist M` is jointly continuous on `(A → ℝ) × (B → ℝ)`. -/
@[fun_prop] theorem continuous_matrixNashDist (M : Matrix A B ℝ) :
    Continuous (Function.uncurry (matrixNashDist M)) := by
  by_cases hne : (matrixNashSet M).Nonempty
  · rw [continuous_iff_continuousAt]
    intro x
    have hlip : ∀ y : (A → ℝ) × (B → ℝ),
        |matrixNashDist M y.1 y.2 - matrixNashDist M x.1 x.2| ≤ euclidProdDist y x := by
      have hdir : ∀ u v : (A → ℝ) × (B → ℝ),
          matrixNashDist M u.1 u.2 - matrixNashDist M v.1 v.2 ≤ euclidProdDist u v := fun u v ↦ by
        have hle : matrixNashDist M u.1 u.2 - euclidProdDist u v ≤ matrixNashDist M v.1 v.2 := by
          refine le_csInf (hne.image _) ?_
          rintro _ ⟨pq, hpq, rfl⟩
          have h1 : matrixNashDist M u.1 u.2 ≤ euclidProdDist u pq := matrixNashDist_le_of_mem hpq
          have h2 : euclidProdDist u pq ≤ euclidProdDist u v + euclidProdDist v pq :=
            euclidProdDist_triangle u v pq
          change matrixNashDist M u.1 u.2 - euclidProdDist u v ≤ euclidProdDist v pq
          linarith
        linarith
      intro y
      exact abs_sub_le_iff.mpr ⟨hdir y x, euclidProdDist_comm x y ▸ hdir x y⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont : ContinuousAt (fun y ↦ euclidProdDist y x) x :=
      (continuous_euclidProdDist_left x).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hby := hball hy
    rw [euclidProdDist_self, Real.dist_eq, sub_zero,
      abs_of_nonneg (euclidProdDist_nonneg y x)] at hby
    rw [Real.dist_eq]
    exact (hlip y).trans_lt hby
  · have hemp : matrixNashSet M = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hconst : Function.uncurry (matrixNashDist M) = fun _ ↦ 0 := by
      ext ⟨p, q⟩; simp [matrixNashDist, hemp]
    rw [hconst]
    exact continuous_const

private lemma limit_entropicRegSaddle_mem_matrixNashSet [Nonempty A] [Nonempty B]
    {M : ℕ → Matrix A B ℝ} {M₀ : Matrix A B ℝ} {η : ℕ → ℝ} {ns : ℕ → ℕ}
    {p₀ : A → ℝ} {q₀ : B → ℝ}
    (hM : Tendsto M atTop (𝓝 M₀)) (hη_nonneg : ∀ n, 0 ≤ η n) (hη : Tendsto η atTop (𝓝 0))
    (hns : Tendsto ns atTop atTop)
    (hp₀ : IsProbDist p₀) (hq₀ : IsProbDist q₀)
    (hx : Tendsto (fun k ↦ entropicRegSaddle (η (ns k)) (M (ns k))) atTop (𝓝 (p₀, q₀))) :
    (p₀, q₀) ∈ matrixNashSet M₀ := by
  refine ⟨hp₀, hq₀, fun p' hp' q' hq' ↦ ?_⟩
  let pk : ℕ → A → ℝ := fun k ↦ (entropicRegSaddle (η (ns k)) (M (ns k))).1
  let qk : ℕ → B → ℝ := fun k ↦ (entropicRegSaddle (η (ns k)) (M (ns k))).2
  have hM' : Tendsto (fun k ↦ M (ns k)) atTop (𝓝 M₀) := hM.comp hns
  have hη' : Tendsto (fun k ↦ η (ns k)) atTop (𝓝 0) := hη.comp hns
  have hp_lim : Tendsto pk atTop (𝓝 p₀) :=
    continuous_fst.continuousAt.tendsto.comp hx
  have hq_lim : Tendsto qk atTop (𝓝 q₀) :=
    continuous_snd.continuousAt.tendsto.comp hx
  have hM_entry : ∀ a b, Tendsto (fun k ↦ M (ns k) a b) atTop (𝓝 (M₀ a b)) := fun a b ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ Matrix.norm_apply_le_norm (M (ns k) - M₀))
        (tendsto_iff_norm_sub_tendsto_zero.mp hM')
  have hL_pay : Tendsto (fun k ↦ matrixPayoff (M (ns k)) (pk k) q') atTop
      (𝓝 (matrixPayoff M₀ p₀ q')) := by
    simp only [matrixPayoff_apply]
    exact tendsto_finsetSum Finset.univ fun a _ ↦
      tendsto_finsetSum Finset.univ fun b _ ↦
        (((continuous_apply a).continuousAt.tendsto.comp hp_lim).mul (hM_entry a b)).mul_const
          (q' b)
  have hR_pay : Tendsto (fun k ↦ matrixPayoff (M (ns k)) p' (qk k)) atTop
      (𝓝 (matrixPayoff M₀ p' q₀)) := by
    simp only [matrixPayoff_apply]
    exact tendsto_finsetSum Finset.univ fun a _ ↦
      tendsto_finsetSum Finset.univ fun b _ ↦
        (tendsto_const_nhds.mul (hM_entry a b)).mul
          ((continuous_apply b).continuousAt.tendsto.comp hq_lim)
  have hH_p : Tendsto (fun k ↦ shiftedNegEntropy (pk k)) atTop (𝓝 (shiftedNegEntropy p₀)) :=
    continuous_shiftedNegEntropy.continuousAt.tendsto.comp hp_lim
  have hH_q : Tendsto (fun k ↦ shiftedNegEntropy (qk k)) atTop (𝓝 (shiftedNegEntropy q₀)) :=
    continuous_shiftedNegEntropy.continuousAt.tendsto.comp hq_lim
  have hL : Tendsto (fun k ↦ entropicRegPayoff (η (ns k)) (M (ns k)) (pk k) q') atTop
      (𝓝 (matrixPayoff M₀ p₀ q')) := by
    have h1 := (hL_pay.add (hη'.mul hH_p)).sub
      (hη'.mul (tendsto_const_nhds (x := shiftedNegEntropy q')))
    have hval : matrixPayoff M₀ p₀ q' + 0 * shiftedNegEntropy p₀ - 0 * shiftedNegEntropy q' =
        matrixPayoff M₀ p₀ q' := by ring
    rw [hval] at h1
    exact h1.congr fun k ↦ (entropicRegPayoff_apply (η (ns k)) (M (ns k)) (pk k) q').symm
  have hR : Tendsto (fun k ↦ entropicRegPayoff (η (ns k)) (M (ns k)) p' (qk k)) atTop
      (𝓝 (matrixPayoff M₀ p' q₀)) := by
    have h1 := (hR_pay.add (hη'.mul (tendsto_const_nhds (x := shiftedNegEntropy p')))).sub
      (hη'.mul hH_q)
    have hval : matrixPayoff M₀ p' q₀ + 0 * shiftedNegEntropy p' - 0 * shiftedNegEntropy q₀ =
        matrixPayoff M₀ p' q₀ := by ring
    rw [hval] at h1
    exact h1.congr fun k ↦ (entropicRegPayoff_apply (η (ns k)) (M (ns k)) p' (qk k)).symm
  exact le_of_tendsto_of_tendsto hL hR <| Eventually.of_forall fun k ↦
    entropicRegSaddle_isSaddlePointOn (hη_nonneg (ns k)) (M (ns k)) p' hp' q' hq'

private lemma exists_subseq_entropicRegSaddle_tendsto_mem_matrixNashSet
    [Nonempty A] [Nonempty B]
    {M : ℕ → Matrix A B ℝ} {M₀ : Matrix A B ℝ} {η : ℕ → ℝ}
    (hM : Tendsto M atTop (𝓝 M₀)) (hη_nonneg : ∀ n, 0 ≤ η n) (hη : Tendsto η atTop (𝓝 0))
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    ∃ (p₀ : A → ℝ) (q₀ : B → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ entropicRegSaddle (η (ns (φ k))) (M (ns (φ k)))) atTop (𝓝 (p₀, q₀)) ∧
      (p₀, q₀) ∈ matrixNashSet M₀ := by
  have hmem : ∀ k, entropicRegSaddle (η (ns k)) (M (ns k)) ∈
      {p : A → ℝ | IsProbDist p} ×ˢ {q : B → ℝ | IsProbDist q} := fun k ↦
    ⟨entropicRegSaddle_mem_fst (hη_nonneg (ns k)) (M (ns k)),
      entropicRegSaddle_mem_snd (hη_nonneg (ns k)) (M (ns k))⟩
  obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, φ, hφ, hlim⟩ :=
    (isCompact_isProbDist.prod isCompact_isProbDist).tendsto_subseq hmem
  exact ⟨p₀, q₀, φ, hφ, hlim,
    limit_entropicRegSaddle_mem_matrixNashSet hM hη_nonneg hη
      (hns.comp hφ.tendsto_atTop) hp₀ hq₀ hlim⟩

/-- **Upper hemicontinuity of entropically regularized saddle points**: if `M n → M₀` and
`0 ≤ η n → 0`, then the Euclidean distance from `entropicRegSaddle (η n) (M n)` to
`matrixNashSet M₀` tends to `0`. -/
theorem tendsto_matrixNashDist_zero_of_tendsto_entropicRegSaddle [Nonempty A] [Nonempty B]
    {M : ℕ → Matrix A B ℝ} {M₀ : Matrix A B ℝ} {η : ℕ → ℝ}
    (hM : Tendsto M atTop (𝓝 M₀)) (hη_nonneg : ∀ n, 0 ≤ η n) (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n ↦ matrixNashDist M₀ (entropicRegSaddle (η n) (M n)).1
      (entropicRegSaddle (η n) (M n)).2) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨p₀, q₀, φ, _, hlim, hNash⟩ :=
    exists_subseq_entropicRegSaddle_tendsto_mem_matrixNashSet hM hη_nonneg hη hns
  have hdist0 : matrixNashDist M₀ p₀ q₀ = 0 := (matrixNashDist_eq_zero_iff M₀ p₀ q₀).mpr hNash
  refine ⟨φ, ?_⟩
  have hcomp := (continuous_matrixNashDist M₀).continuousAt.tendsto.comp hlim
  rw [Function.uncurry_apply_pair, hdist0] at hcomp
  exact hcomp.congr fun k ↦ rfl

/-- **Convergence of entropically regularized saddle points under a unique Nash equilibrium**:
if `M n → M₀`, `0 ≤ η n → 0`, and `matrixNashSet M₀ = {(pStar, qStar)}`, then
`entropicRegSaddle (η n) (M n) → (pStar, qStar)`. -/
theorem tendsto_entropicRegSaddle_of_unique_nash [Nonempty A] [Nonempty B]
    {M : ℕ → Matrix A B ℝ} {M₀ : Matrix A B ℝ} {η : ℕ → ℝ} {pStar : A → ℝ} {qStar : B → ℝ}
    (hM : Tendsto M atTop (𝓝 M₀)) (hη_nonneg : ∀ n, 0 ≤ η n) (hη : Tendsto η atTop (𝓝 0))
    (huniq : matrixNashSet M₀ = {(pStar, qStar)}) :
    Tendsto (fun n ↦ entropicRegSaddle (η n) (M n)) atTop (𝓝 (pStar, qStar)) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨p₀, q₀, φ, _, hlim, hNash⟩ :=
    exists_subseq_entropicRegSaddle_tendsto_mem_matrixNashSet hM hη_nonneg hη hns
  rw [huniq, mem_singleton_iff] at hNash
  exact ⟨φ, hNash ▸ hlim⟩

end NashDistanceAndStability

/-! ### 5. Non-degenerate `Fin 2` Matching Pennies evaluations -/

section FinTwoExamples

private lemma isProbDist_barycenter_fin_two : IsProbDist (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using isProbDist_uniform (A := Fin 2)

private lemma isSaddlePointOn_matchingPenniesMatrix_barycenter_unreg :
    IsSaddlePointOn {p : Fin 2 → ℝ | IsProbDist p} {q : Fin 2 → ℝ | IsProbDist q}
      (matrixPayoff (Matrix.of matchingPenniesMatrix))
      (fun _ ↦ (2 : ℝ)⁻¹) (fun _ ↦ (2 : ℝ)⁻¹) := fun p _ q _ ↦ by
  simp only [matrixPayoff_apply, Fin.sum_univ_two, Matrix.of_apply, matchingPenniesMatrix_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  linarith

/-- The unregularized minimax value of Matching Pennies on `Fin 2` equals `0`. -/
theorem matrixGameValue_matchingPenniesMatrix :
    matrixGameValue (Matrix.of matchingPenniesMatrix) = 0 := by
  rw [matrixGameValue_eq_of_isSaddlePointOn isProbDist_barycenter_fin_two
    isProbDist_barycenter_fin_two isSaddlePointOn_matchingPenniesMatrix_barycenter_unreg]
  simp only [matrixPayoff_apply, Fin.sum_univ_two, Matrix.of_apply, matchingPenniesMatrix_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  norm_num

/-- At the uniform barycenter on `Fin 2`, Matching Pennies has zero Nash gap. -/
theorem matrixNashGap_matchingPenniesMatrix_barycenter :
    matrixNashGap (Matrix.of matchingPenniesMatrix)
      (fun _ ↦ (2 : ℝ)⁻¹) (fun _ ↦ (2 : ℝ)⁻¹) = 0 :=
  (matrixNashGap_eq_zero_iff (Matrix.of matchingPenniesMatrix)
    isProbDist_barycenter_fin_two isProbDist_barycenter_fin_two).mpr
    ⟨isProbDist_barycenter_fin_two, isProbDist_barycenter_fin_two,
      isSaddlePointOn_matchingPenniesMatrix_barycenter_unreg⟩

/-- The pure strategy pair `(e₀, e₀)` in Matching Pennies on `Fin 2` has strictly positive Nash
gap. -/
theorem matrixNashGap_matchingPenniesMatrix_pure_pos :
    0 < matrixNashGap (Matrix.of matchingPenniesMatrix)
      (Pi.single (0 : Fin 2) (1 : ℝ)) (Pi.single (0 : Fin 2) (1 : ℝ)) := by
  let e0 : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
  rw [matrixNashGap_eq_sup'_sub_inf']
  have hsup : (1 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun b : Fin 2 ↦ ∑ a : Fin 2, e0 a * (Matrix.of matchingPenniesMatrix) a b) := by
    calc (1 : ℝ) = ∑ a : Fin 2, e0 a * (Matrix.of matchingPenniesMatrix) a 1 := by
          simp [e0, Fin.sum_univ_two, matchingPenniesMatrix_apply]
      _ ≤ _ := Finset.le_sup' (f := fun b : Fin 2 ↦
          ∑ a : Fin 2, e0 a * (Matrix.of matchingPenniesMatrix) a b) (Finset.mem_univ (1 : Fin 2))
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun a : Fin 2 ↦ ∑ b : Fin 2, (Matrix.of matchingPenniesMatrix) a b * e0 b) ≤ -1 := by
    calc _ ≤ ∑ b : Fin 2, (Matrix.of matchingPenniesMatrix) 0 b * e0 b :=
          Finset.inf'_le (f := fun a : Fin 2 ↦
            ∑ b : Fin 2, (Matrix.of matchingPenniesMatrix) a b * e0 b)
            (Finset.mem_univ (0 : Fin 2))
      _ = -1 := by simp [e0, Fin.sum_univ_two, matchingPenniesMatrix_apply]
  linarith

/-- The pure strategy pair `(e₀, e₀)` does not belong to the Nash equilibrium set of Matching
Pennies on `Fin 2`. -/
theorem notMem_matrixNashSet_matchingPenniesMatrix_pure :
    (Pi.single (0 : Fin 2) (1 : ℝ), Pi.single (0 : Fin 2) (1 : ℝ)) ∉
      matrixNashSet (Matrix.of matchingPenniesMatrix) := by
  intro hmem
  have he0 : IsProbDist (Pi.single (0 : Fin 2) (1 : ℝ)) := isProbDist_pi_single (0 : Fin 2)
  have h0 := (matrixNashGap_eq_zero_iff (Matrix.of matchingPenniesMatrix) he0 he0).mpr hmem
  have hpos := matrixNashGap_matchingPenniesMatrix_pure_pos
  linarith

/-- There exist nontrivial finite strategy spaces, a payoff matrix `M`, and feasible probability
distributions `p`, `q` with strictly positive Nash gap and `(p, q) ∉ matrixNashSet M`. -/
theorem exists_nontrivial_positive_matrixNashGap :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : Nontrivial A) (_ : Nontrivial B)
      (M : Matrix A B ℝ) (p : A → ℝ) (q : B → ℝ),
      IsProbDist p ∧ IsProbDist q ∧ 0 < matrixNashGap M p q ∧ (p, q) ∉ matrixNashSet M :=
  ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    Matrix.of matchingPenniesMatrix, Pi.single 0 1, Pi.single 0 1,
    isProbDist_pi_single 0, isProbDist_pi_single 0,
    matrixNashGap_matchingPenniesMatrix_pure_pos,
    notMem_matrixNashSet_matchingPenniesMatrix_pure⟩

end FinTwoExamples

end PaperLib.GameTheory
end
