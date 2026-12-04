module

public import PaperLib.Geometry.SpherePacking.KissingNumber

import PaperLib.Geometry.SpherePacking.ClosedBallKissing
import PaperLib.Geometry.SpherePacking.KissingLattice
import PaperLib.Meta.Megatheorem

/-!
# Dimension-16 Kissing Number SDP Upper Bound (Machado--de Oliveira Filho)

Pillar module recording the Machado--de Oliveira Filho (2018) symmetry-reduced three-point
semidefinite programming upper bound `kissingNumber 16 ≤ 7332` via `megatheorem`, its
`@[megatheorem_corollary]` Solymosi--Wong closed-ball consequences (`m ≤ 7333` and `m ≤ 7332`),
and unmarked (under standard Lean axioms) positivity (via the Barnes--Wall lower bound) and
hypothesis-sharpness witnesses in `EuclideanSpace ℝ (Fin 16)`.

## Main results

- `PaperLib.Geometry.Packing.machadoOliveiraFilho_kissingNumber_sixteen_le`: canonical
  `megatheorem` asserting `kissingNumber 16 ≤ 7332` (Machado--de Oliveira Filho 2018).
- `PaperLib.Geometry.Packing.card_closedBalls_le_7333_dim16`,
  `PaperLib.Geometry.Packing.card_closedBalls_le_7333_dim16_of_pairwise_ne`,
  `PaperLib.Geometry.Packing.card_closedBalls_le_7332_dim16_of_ne`: `@[megatheorem_corollary]`
  closed-ball cardinality bounds in `EuclideanSpace ℝ (Fin 16)`.
- `PaperLib.Geometry.Packing.kissingNumber_sixteen_pos`,
  `PaperLib.Geometry.Packing.exists_closedBalls_gt_7333_dim16_of_not_injective`,
  `PaperLib.Geometry.Packing.exists_closedBalls_gt_7333_dim16_of_ball_mem`: unmarked positivity
  and hypothesis-sharpness witnesses under standard Lean axioms in `EuclideanSpace ℝ (Fin 16)`.

## References

- F. C. Machado and F. M. de Oliveira Filho, *Improving the Semidefinite Programming Bound for the
  Kissing Number by Exploiting Polynomial Symmetry*, Experimental Mathematics **27** (2018), no. 3,
  362–369, `doi:10.1080/10586458.2017.1286273`.
- C. Bachoc and F. Vallentin, *New upper bounds for kissing numbers from semidefinite programming*,
  J. Amer. Math. Soc. **21** (2008), no. 3, 909–924, `doi:10.1090/S0894-0347-07-00589-9`.
- J. Solymosi and C. Wong, *An application of kissing number in sum-product estimates*, Acta Math.
  Hungar. **155** (2018), no. 1, 47–60, `doi:10.1007/s10474-018-0831-x`.
- E. S. Barnes and G. E. Wall, *Some extreme forms defined in terms of Abelian groups*, J. Austral.
  Math. Soc. **1** (1959), no. 1, 47–63, `doi:10.1017/S1446788700025064`.
- J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Grundlehren
  der mathematischen Wissenschaften **290**, Springer, New York, 1999,
  `doi:10.1007/978-1-4757-6568-7`.
- K. Bezdek, *Lectures on Sphere Arrangements – the Discrete Geometric Side*, Fields Institute
  Monographs **32**, Springer, New York, 2013, `doi:10.1007/978-1-4614-8118-8`.
-/

public section

namespace PaperLib.Geometry.Packing

open EuclideanGeometry

/-- **Machado--de Oliveira Filho (2018) dimension-16 kissing number upper bound**:
`kissingNumber 16 ≤ 7332`, proved via symmetry-reduced Bachoc--Vallentin three-point semidefinite
programming and verified rational positive-semidefinite block certificates
(F. C. Machado and F. M. de Oliveira Filho, *Improving the Semidefinite Programming Bound for the
Kissing Number by Exploiting Polynomial Symmetry*, *Experimental Mathematics* **27** (2018), no. 3,
362–369, `doi:10.1080/10586458.2017.1286273`; building on C. Bachoc and F. Vallentin, *New upper
bounds for kissing numbers from semidefinite programming*, *J. Amer. Math. Soc.* **21** (2008),
no. 3, 909–924, `doi:10.1090/S0894-0347-07-00589-9`). -/
megatheorem machadoOliveiraFilho_kissingNumber_sixteen_le : kissingNumber 16 ≤ 7332

/-- **Dimension-16 closed-ball kissing bound**: at most `7333` closed balls in `ℝ¹⁶` with
pairwise distinct centers can contain a point `P` without any center lying in the open interior of
another ball. -/
@[megatheorem_corollary]
theorem card_closedBalls_le_7333_dim16 {ι : Type*} [Fintype ι]
    (P : EuclideanSpace ℝ (Fin 16)) (Q : ι → EuclideanSpace ℝ (Fin 16)) (r : ι → ℝ)
    (hQ : Function.Injective Q) (hP : ∀ i, P ∈ Metric.closedBall (Q i) (r i))
    (hball : ∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) :
    Fintype.card ι ≤ 7333 :=
  (card_closedBalls_le_kissingNumber_add_one P Q r hQ hP hball).trans
    (Nat.succ_le_succ machadoOliveiraFilho_kissingNumber_sixteen_le)

/-- **Dimension-16 closed-ball kissing bound (pairwise-distinct balls form)**: replaces
`Function.Injective Q` by pairwise distinct closed balls and nonnegative radii `0 ≤ r i`. -/
@[megatheorem_corollary]
theorem card_closedBalls_le_7333_dim16_of_pairwise_ne {ι : Type*} [Fintype ι]
    (P : EuclideanSpace ℝ (Fin 16)) (Q : ι → EuclideanSpace ℝ (Fin 16)) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hdist : Pairwise fun i j ↦ Metric.closedBall (Q i) (r i) ≠ Metric.closedBall (Q j) (r j))
    (hP : ∀ i, P ∈ Metric.closedBall (Q i) (r i))
    (hball : ∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) :
    Fintype.card ι ≤ 7333 :=
  (card_closedBalls_le_kissingNumber_add_one_of_pairwise_ne P Q r hr hdist hP hball).trans
    (Nat.succ_le_succ machadoOliveiraFilho_kissingNumber_sixteen_le)

/-- **Dimension-16 off-center closed-ball kissing bound**: if every ball center `Q i` is distinct
from `P`, then at most `7332` balls satisfy the interior-exclusion condition. -/
@[megatheorem_corollary]
theorem card_closedBalls_le_7332_dim16_of_ne {ι : Type*} [Fintype ι]
    (P : EuclideanSpace ℝ (Fin 16)) (Q : ι → EuclideanSpace ℝ (Fin 16)) (r : ι → ℝ)
    (hne : ∀ i, Q i ≠ P) (hP : ∀ i, P ∈ Metric.closedBall (Q i) (r i))
    (hball : ∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) :
    Fintype.card ι ≤ 7332 :=
  (card_closedBalls_le_kissingNumber_of_ne P Q r hne hP hball).trans
    machadoOliveiraFilho_kissingNumber_sixteen_le

/-- Positivity of `kissingNumber 16` via the Barnes--Wall lower bound (`4320 ≤ kissingNumber 16`),
proved under standard Lean axioms. -/
theorem kissingNumber_sixteen_pos : 0 < kissingNumber 16 :=
  lt_of_lt_of_le (by norm_num) le_kissingNumber_sixteen

/-- Sharpness counterexample in `ℝ¹⁶`: dropping distinct centers (`Function.Injective Q`) violates
the `≤ 7333` bound via `7334` radius-`0` balls at the origin. -/
theorem exists_closedBalls_gt_7333_dim16_of_not_injective :
    ∃ (P : EuclideanSpace ℝ (Fin 16)) (Q : Fin 7334 → EuclideanSpace ℝ (Fin 16))
      (r : Fin 7334 → ℝ),
      (∀ i, P ∈ Metric.closedBall (Q i) (r i)) ∧
      (∀ i j, i ≠ j → Q i ∉ Metric.ball (Q j) (r j)) ∧
      7333 < Fintype.card (Fin 7334) :=
  ⟨0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ by simp, fun _ _ _ ↦ by simp, by norm_num⟩

/-- Sharpness counterexample in `ℝ¹⁶`: dropping the open-ball exclusion `Q i ∉ ball (Q j) (r j)`
violates the `≤ 7333` bound even for injective centers. -/
theorem exists_closedBalls_gt_7333_dim16_of_ball_mem :
    ∃ (P : EuclideanSpace ℝ (Fin 16)) (Q : Fin 7334 → EuclideanSpace ℝ (Fin 16))
      (r : Fin 7334 → ℝ),
      Function.Injective Q ∧ (∀ i, P ∈ Metric.closedBall (Q i) (r i)) ∧
      7333 < Fintype.card (Fin 7334) := by
  let Q : Fin 7334 → EuclideanSpace ℝ (Fin 16) :=
    fun i ↦ EuclideanSpace.single 0 ((i.val : ℝ) + 1)
  refine ⟨0, Q, fun _ ↦ 8000, fun i j hij ↦ Fin.ext ?_, fun i ↦ ?_, by norm_num⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 16) ↦ v 0) hij
    simp only [Q, PiLp.single_apply, Fin.isValue, ↓reduceIte] at h0
    exact_mod_cast (by linarith : (i.val : ℝ) = j.val)
  · simp only [Q, Metric.mem_closedBall, dist_zero_left, PiLp.norm_single, Real.norm_eq_abs]
    have hi : (i.val : ℝ) < 7334 := by exact_mod_cast i.isLt
    rw [abs_of_nonneg (by positivity)]; linarith

end PaperLib.Geometry.Packing
