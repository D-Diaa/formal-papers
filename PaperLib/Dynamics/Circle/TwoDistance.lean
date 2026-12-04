/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Circle.ThreeDistance

/-!
# Two-Distance Partition for Irrational Circle Rotations

This module formalizes the $q_{k+1}$-point circle partition
$\mathcal{A}_k(\alpha) = \{\{q\alpha\} : -1 \le q \le q_{k+1}(\alpha) - 2\} \subset [0, 1)$
for an irrational angle $\alpha$, building on `PaperLib.Dynamics.Circle.ThreeDistance`. We
construct the cyclic neighbor permutation `Dynamics.twoDistStepEquiv` and its positively oriented
version `Dynamics.twoDistPosEquiv`, prove that the circular gaps of $\mathcal{A}_k(\alpha)$ are
$D_k(\alpha)$ and $D_{k+1}(\alpha) + D_k(\alpha)$ with multiplicities
$q_{k+1}(\alpha) - q_k(\alpha)$ and $q_k(\alpha)$, identify the exact neighbors of $0$ and
$1 - \alpha = \{-\alpha\}$, establish the $k \ge 3$ bounds
$d^\ast, d^{\ast\ast} < \min(\alpha, 1 - \alpha)$, and exhibit the sharp boundary counterexample
at $\alpha = 2 - \sqrt{2}$ and $k = 1$.

## Main definitions

- `Dynamics.akOrbitPt`, `Dynamics.akPartitionFinset`, `Dynamics.sortedAkPt`,
  `Dynamics.akPartitionGap`: shifted orbit points `{(j - 1) α}` for `0 ≤ j < q_{k+1}(α)`,
  partition finset $\mathcal{A}_k(\alpha) \subset [0, 1)$, strictly increasing enumeration, and
  circular gap lengths.
- `Dynamics.twoDistStepFun`, `Dynamics.twoDistStepInvFun`, `Dynamics.twoDistStepEquiv`,
  `Dynamics.twoDistStepLen`, `Dynamics.twoDistPosEquiv`, `Dynamics.twoDistPosLen`: explicit
  two-distance successor permutation, its positively oriented orientation, and assigned step
  lengths.
- `Dynamics.akLeftGap`, `Dynamics.akRightGap`: left and right partition gaps $d^\ast(\alpha, k)$
  and $d^{\ast\ast}(\alpha, k)$ adjacent to `0` and `{-α}`.

## Main results

- `Dynamics.injective_akOrbitPt`, `Dynamics.mem_akPartitionFinset_iff`,
  `Dynamics.card_akPartitionFinset`, `Dynamics.strictMono_sortedAkPt`: partition injectivity,
  integer-orbit characterization, cardinality `q_{k+1}(α)`, and strict monotonicity.
- `Dynamics.twoDistStep_mod_one`, `Dynamics.twoDistPos_mod_one`, `Dynamics.sum_twoDistStepLen`,
  `Dynamics.exists_equiv_akPartitionGap_eq_twoDistStepLen`, `Dynamics.akPartitionGap_mem_twoDist`,
  `Dynamics.card_akPartitionGap_eq_cfApproxDist`,
  `Dynamics.card_akPartitionGap_eq_add_cfApproxDist`,
  `Dynamics.card_akPartitionGap_eq_distInt`, `Dynamics.card_akPartitionGap_eq_add_distInt`:
  two-distance gap theorem, exact gap multiplicities, and sharp `Real.distInt` bridges.
- `Dynamics.twoDistPosEquiv_not_lt_and_lt`, `Dynamics.twoDistPosEquiv_le_and_le`,
  `Dynamics.akOrbitPt_lt_twoDistPosEquiv_of_lt_max`,
  `Dynamics.twoDistPosEquiv_sub_akOrbitPt_eq_of_lt_max`: order-successor separation and interior
  step identities.
- `Dynamics.akNeighborNegOne_left`, `Dynamics.akNeighborNegOne_right`,
  `Dynamics.akNeighborZero_left_of_two_le`, `Dynamics.akNeighborZero_right_of_two_le`,
  `Dynamics.akNeighborZero_left_of_three_le`, `Dynamics.akNeighborZero_right_of_three_le`:
  exact left and right neighbors of `{-α}` and `0` in $\mathcal{A}_k(\alpha)$.
- `Dynamics.cfApproxDist_add_cfApproxDist_succ_lt_min_of_three_le`,
  `Dynamics.akLeftGap_lt_min_of_three_le`, `Dynamics.akRightGap_lt_min_of_three_le`,
  `Dynamics.not_mem_akPartitionFinset_twoSubSqrtTwo`: unconditional $k \ge 3$ small-gap bounds and
  sharpness counterexample at $2 - \sqrt{2}$, $k = 1$.

## References

- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, ISBN 978-0-521-34187-5, doi:10.1017/cbo9780511809187.
- C. D. Olds, *Continued Fractions*, Mathematical Association of America, 1963,
  ISBN 978-0-88385-926-1, doi:10.5948/upo9780883859261.
- W. de Melo and S. van Strien, *One-Dimensional Dynamics*, Springer-Verlag, Berlin, 1993,
  ISBN 978-3-642-78043-1, doi:10.1007/978-3-642-78043-1.
- T. van Ravenstein, *The Three Gap Theorem (Steinhaus Conjecture)*, J. Aust. Math. Soc. (1988),
  doi:10.1017/s1446788700031062.
- P. Alessandri and V. Berthé, *Three distance theorems and combinatorics on words*,
  Enseign. Math. (1998), doi:10.5169/seals-63900.
- J. Marklof and A. Strömbergsson, *The Three Gap Theorem and the Space of Lattices*,
  Amer. Math. Monthly **124** (2017), no. 8, 741–745, doi:10.4169/amer.math.monthly.124.8.741.

## Tags

circle rotation, two-distance partition, continued fractions, Ostrowski partition
-/

public section

namespace Dynamics

open PaperLib.Dynamics

/-! ### The $q_{k+1}$-Partition $\mathcal{A}_k(\alpha)$ -/

/-- The `j`-th point `{(j - 1) * α}` of $\mathcal{A}_k(\alpha) \subset [0, 1)$. -/
@[expose] noncomputable def akOrbitPt (α : ℝ) (k : ℕ) (j : Fin (convDen α (k + 1))) : ℝ :=
  Int.fract (((j : ℤ) - 1 : ℝ) * α)

/-- Definitional formula for `akOrbitPt α k j`. -/
theorem akOrbitPt_def (α : ℝ) (k : ℕ) (j : Fin (convDen α (k + 1))) :
    akOrbitPt α k j = Int.fract (((j : ℤ) - 1 : ℝ) * α) := rfl

/-- Integer-cast form `akOrbitPt α k j = Int.fract ((((j : ℤ) - 1 : ℤ) : ℝ) * α)`. -/
theorem akOrbitPt_eq_fract_intCast_sub_one (α : ℝ) (k : ℕ) (j : Fin (convDen α (k + 1))) :
    akOrbitPt α k j = Int.fract ((((j.val : ℤ) - 1 : ℤ) : ℝ) * α) := by
  rw [akOrbitPt_def]; push_cast; rfl

/-- Nonnegativity `0 ≤ akOrbitPt α k j`. -/
theorem akOrbitPt_nonneg (α : ℝ) (k : ℕ) (j : Fin (convDen α (k + 1))) : 0 ≤ akOrbitPt α k j :=
  Int.fract_nonneg _

/-- Upper bound `akOrbitPt α k j < 1`. -/
theorem akOrbitPt_lt_one (α : ℝ) (k : ℕ) (j : Fin (convDen α (k + 1))) : akOrbitPt α k j < 1 :=
  Int.fract_lt_one _

/-- The `0`-th partition point equals `Int.fract (-α)`. -/
@[simp, grind =]
theorem akOrbitPt_zero_eq_fract_neg (α : ℝ) (k : ℕ) (h0 : 0 < convDen α (k + 1)) :
    akOrbitPt α k ⟨0, h0⟩ = Int.fract (-α) := by simp [akOrbitPt_def]

/-- For `0 < α < 1`, the `0`-th partition point equals `1 - α`. -/
theorem akOrbitPt_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (h0 : 0 < convDen α (k + 1)) :
    akOrbitPt α k ⟨0, h0⟩ = 1 - α := by
  rw [akOrbitPt_zero_eq_fract_neg, fract_neg_eq_one_sub hα0 hα1]

/-- Whenever `2 ≤ convDen α (k + 1)`, the `1`-st partition point equals `0`. -/
@[simp, grind =]
theorem akOrbitPt_one (α : ℝ) {k : ℕ} (h2 : 2 ≤ convDen α (k + 1)) :
    akOrbitPt α k ⟨1, by omega⟩ = 0 := by simp [akOrbitPt_def]

/-- For irrational `α`, the partition enumeration `akOrbitPt α k` is injective. -/
theorem injective_akOrbitPt {α : ℝ} (hα : Irrational α) (k : ℕ) :
    Function.Injective (akOrbitPt α k) := fun j₁ j₂ h ↦ by
  by_contra hne
  rw [akOrbitPt_eq_fract_intCast_sub_one, akOrbitPt_eq_fract_intCast_sub_one] at h
  exact fract_intCast_mul_ne_of_ne hα (fun heq ↦ hne (Fin.ext (by omega))) h

/-- The finite partition set $\mathcal{A}_k(\alpha) = \{\{q\alpha\} : -1 \le q \le q_{k+1} - 2\}$
in `[0, 1)`. -/
@[expose] noncomputable def akPartitionFinset (α : ℝ) (k : ℕ) : Finset ℝ :=
  Finset.univ.image (akOrbitPt α k)

/-- Definitional formula for `akPartitionFinset α k`. -/
theorem akPartitionFinset_def (α : ℝ) (k : ℕ) :
    akPartitionFinset α k = Finset.univ.image (akOrbitPt α k) := rfl

/-- Membership in `akPartitionFinset α k` via index `j : Fin (convDen α (k + 1))`. -/
theorem mem_akPartitionFinset {α : ℝ} {k : ℕ} {x : ℝ} :
    x ∈ akPartitionFinset α k ↔ ∃ j : Fin (convDen α (k + 1)), akOrbitPt α k j = x := by
  simp [akPartitionFinset_def]

/-- Characterization of membership in `akPartitionFinset α k` via `-1 ≤ q ≤ q_{k+1}(α) - 2`. -/
theorem mem_akPartitionFinset_iff {α : ℝ} {k : ℕ} {x : ℝ} :
    x ∈ akPartitionFinset α k ↔
      ∃ q : ℤ, -1 ≤ q ∧ q ≤ (convDen α (k + 1) : ℤ) - 2 ∧ Int.fract ((q : ℝ) * α) = x := by
  rw [mem_akPartitionFinset]; constructor
  · rintro ⟨j, rfl⟩
    exact ⟨(j.val : ℤ) - 1, by omega, by have := j.isLt; omega,
      (akOrbitPt_eq_fract_intCast_sub_one α k j).symm⟩
  · rintro ⟨q, hq1, hq2, rfl⟩
    refine ⟨⟨(q + 1).toNat, by omega⟩, ?_⟩
    rw [akOrbitPt_eq_fract_intCast_sub_one]; congr 2
    exact_mod_cast (by omega : (((q + 1).toNat : ℤ) - 1) = q)

/-- For irrational `α`, `akPartitionFinset α k` has cardinality `convDen α (k + 1)`. -/
theorem card_akPartitionFinset {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (akPartitionFinset α k).card = convDen α (k + 1) := by
  rw [akPartitionFinset_def, Finset.card_image_of_injective _ (injective_akOrbitPt hα k),
    Finset.card_fin]

/-- The `i`-th point in the strictly increasing enumeration of `akPartitionFinset α k`. -/
@[expose] noncomputable def sortedAkPt {α : ℝ} (hα : Irrational α) (k : ℕ)
    (i : Fin (convDen α (k + 1))) : ℝ :=
  sortedPt (fun j ↦ akOrbitPt α k (finCongr (Nat.sub_add_cancel (one_le_convDen hα (k + 1))) j))
    ((injective_akOrbitPt hα k).comp (finCongr _).injective)
    ((finCongr (Nat.sub_add_cancel (one_le_convDen hα (k + 1)))).symm i)

/-- Definitional formula for `sortedAkPt hα k i`. -/
theorem sortedAkPt_def {α : ℝ} (hα : Irrational α) (k : ℕ) (i : Fin (convDen α (k + 1))) :
    sortedAkPt hα k i =
      sortedPt (fun j ↦ akOrbitPt α k (finCongr (Nat.sub_add_cancel (one_le_convDen hα (k + 1))) j))
        ((injective_akOrbitPt hα k).comp (finCongr _).injective)
        ((finCongr (Nat.sub_add_cancel (one_le_convDen hα (k + 1)))).symm i) := rfl

/-- Strict monotonicity of `sortedAkPt hα k`. -/
theorem strictMono_sortedAkPt {α : ℝ} (hα : Irrational α) (k : ℕ) :
    StrictMono (sortedAkPt hα k) := fun _ _ h ↦
  strictMono_sortedPt _ _ (by simpa only [Fin.lt_def, finCongr_symm, finCongr_apply,
    Fin.val_cast] using h)

/-- The `i`-th circular gap length of $\mathcal{A}_k(\alpha)$ on `[0, 1)`. -/
@[expose] noncomputable def akPartitionGap {α : ℝ} (hα : Irrational α) (k : ℕ)
    (i : Fin (convDen α (k + 1))) : ℝ :=
  circlePartitionGap
    (fun j ↦ sortedAkPt hα k (finCongr (Nat.sub_add_cancel (one_le_convDen hα (k + 1))) j))
    ((finCongr (Nat.sub_add_cancel (one_le_convDen hα (k + 1)))).symm i)

/-- Definitional formula for `akPartitionGap hα k i`. -/
theorem akPartitionGap_def {α : ℝ} (hα : Irrational α) (k : ℕ) (i : Fin (convDen α (k + 1))) :
    akPartitionGap hα k i = circlePartitionGap
      (fun j ↦ sortedAkPt hα k (finCongr (Nat.sub_add_cancel (one_le_convDen hα (k + 1))) j))
      ((finCongr (Nat.sub_add_cancel (one_le_convDen hα (k + 1)))).symm i) := rfl

/-! ### Explicit Two-Distance Successor Permutation and Gap Multiplicities -/

/-- Forward map of the two-distance permutation on `Fin (convDen α (k + 1))`. -/
@[expose] noncomputable def twoDistStepFun (α : ℝ) (k : ℕ) (j : Fin (convDen α (k + 1))) :
    Fin (convDen α (k + 1)) :=
  if h : j.val < convDen α (k + 1) - convDen α k then ⟨j.val + convDen α k, by omega⟩
  else ⟨j.val - (convDen α (k + 1) - convDen α k), by omega⟩

/-- Definitional formula for `twoDistStepFun α k j`. -/
theorem twoDistStepFun_def (α : ℝ) (k : ℕ) (j : Fin (convDen α (k + 1))) :
    twoDistStepFun α k j =
      if h : j.val < convDen α (k + 1) - convDen α k then ⟨j.val + convDen α k, by omega⟩
      else ⟨j.val - (convDen α (k + 1) - convDen α k), by omega⟩ := rfl

/-- Inverse map of the two-distance permutation on `Fin (convDen α (k + 1))`. -/
@[expose] noncomputable def twoDistStepInvFun (α : ℝ) (k : ℕ) (j : Fin (convDen α (k + 1))) :
    Fin (convDen α (k + 1)) :=
  if h : j.val < convDen α k then ⟨j.val + (convDen α (k + 1) - convDen α k), by omega⟩
  else ⟨j.val - convDen α k, by omega⟩

/-- Definitional formula for `twoDistStepInvFun α k j`. -/
theorem twoDistStepInvFun_def (α : ℝ) (k : ℕ) (j : Fin (convDen α (k + 1))) :
    twoDistStepInvFun α k j =
      if h : j.val < convDen α k then ⟨j.val + (convDen α (k + 1) - convDen α k), by omega⟩
      else ⟨j.val - convDen α k, by omega⟩ := rfl

/-- Explicit two-distance successor permutation on `Fin (convDen α (k + 1))`. -/
@[expose] noncomputable def twoDistStepEquiv (α : ℝ) (k : ℕ) :
    Equiv.Perm (Fin (convDen α (k + 1))) where
  toFun := twoDistStepFun α k
  invFun := twoDistStepInvFun α k
  left_inv j := by
    ext; rw [twoDistStepInvFun_def, twoDistStepFun_def]
    by_cases h : j.val < convDen α (k + 1) - convDen α k
    · rw [dite_eq_left h, dite_eq_right (by dsimp; omega)]; dsimp; omega
    · rw [dite_eq_right h, dite_eq_left (by dsimp; omega)]; dsimp; omega
  right_inv j := by
    ext; rw [twoDistStepFun_def, twoDistStepInvFun_def]
    by_cases h : j.val < convDen α k
    · rw [dite_eq_left h, dite_eq_right (by dsimp; omega)]; dsimp; omega
    · rw [dite_eq_right h, dite_eq_left (by dsimp; omega)]; dsimp; omega

/-- Forward application of `twoDistStepEquiv α k`. -/
@[simp, grind =]
theorem twoDistStepEquiv_apply (α : ℝ) (k : ℕ) (j : Fin (convDen α (k + 1))) :
    twoDistStepEquiv α k j = twoDistStepFun α k j := rfl

/-- Inverse application of `twoDistStepEquiv α k`. -/
@[simp, grind =]
theorem twoDistStepEquiv_symm_apply (α : ℝ) (k : ℕ) (j : Fin (convDen α (k + 1))) :
    (twoDistStepEquiv α k).symm j = twoDistStepInvFun α k j := rfl

/-- Step length assigned to `j` by `twoDistStepEquiv`: `D_k(α)` on `j < q_{k+1} - q_k` and
`D_{k+1}(α) + D_k(α)` otherwise. -/
@[expose] noncomputable def twoDistStepLen (α : ℝ) (k : ℕ) (j : Fin (convDen α (k + 1))) : ℝ :=
  if j.val < convDen α (k + 1) - convDen α k then cfApproxDist α k
  else cfApproxDist α (k + 1) + cfApproxDist α k

/-- Definitional formula for `twoDistStepLen α k j`. -/
theorem twoDistStepLen_def (α : ℝ) (k : ℕ) (j : Fin (convDen α (k + 1))) :
    twoDistStepLen α k j = if j.val < convDen α (k + 1) - convDen α k then cfApproxDist α k
      else cfApproxDist α (k + 1) + cfApproxDist α k := rfl

/-- Step length `twoDistStepLen α k j = D_k(α)` on the lower index piece `j < q_{k+1} - q_k`. -/
@[simp, grind =]
theorem twoDistStepLen_of_lt {α : ℝ} {k : ℕ} {j : Fin (convDen α (k + 1))}
    (h : j.val < convDen α (k + 1) - convDen α k) : twoDistStepLen α k j = cfApproxDist α k :=
  ite_eq_left h

/-- Step length `twoDistStepLen α k j = D_{k+1}(α) + D_k(α)` on the upper index piece
`q_{k+1} - q_k ≤ j`. -/
@[simp, grind =]
theorem twoDistStepLen_of_le {α : ℝ} {k : ℕ} {j : Fin (convDen α (k + 1))}
    (h : convDen α (k + 1) - convDen α k ≤ j.val) :
    twoDistStepLen α k j = cfApproxDist α (k + 1) + cfApproxDist α k :=
  ite_eq_right (not_lt_of_ge h)

/-- Positively oriented cyclic successor permutation on `Fin (convDen α (k + 1))`. -/
@[expose] noncomputable def twoDistPosEquiv (α : ℝ) (k : ℕ) :
    Equiv.Perm (Fin (convDen α (k + 1))) :=
  if Even k then twoDistStepEquiv α k else (twoDistStepEquiv α k).symm

/-- Definitional formula for `twoDistPosEquiv α k`. -/
theorem twoDistPosEquiv_def (α : ℝ) (k : ℕ) :
    twoDistPosEquiv α k = if Even k then twoDistStepEquiv α k else (twoDistStepEquiv α k).symm :=
  rfl

/-- Positively oriented step length assigned to `j : Fin (convDen α (k + 1))`. -/
@[expose] noncomputable def twoDistPosLen (α : ℝ) (k : ℕ) (j : Fin (convDen α (k + 1))) : ℝ :=
  if Even k then twoDistStepLen α k j else twoDistStepLen α k ((twoDistStepEquiv α k).symm j)

/-- Definitional formula for `twoDistPosLen α k j`. -/
theorem twoDistPosLen_def (α : ℝ) (k : ℕ) (j : Fin (convDen α (k + 1))) :
    twoDistPosLen α k j = if Even k then twoDistStepLen α k j
      else twoDistStepLen α k ((twoDistStepEquiv α k).symm j) := rfl

private lemma eq_of_eq_add_int {x d : ℝ} {m : ℤ} (h : x = d + m) (h1 : -1 < x - d)
    (h2 : x - d < 1) : x = d := by
  have : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
  have : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
  obtain rfl : m = 0 := by omega
  push_cast at h; linarith

private lemma cfApproxDist_succ_add_le_pred {α : ℝ} (hα : Irrational α) (k : ℕ) :
    cfApproxDist α (k + 1) + cfApproxDist α k ≤ cfApproxDistPred α k := by
  have := cfApproxDist_succ_add_mul_eq hα k
  have : (1 : ℝ) ≤ (cfPartQuotNat α (k + 1) : ℝ) := by
    exact_mod_cast one_le_cfPartQuotNat_succ hα k
  nlinarith [cfApproxDist_nonneg α k]

/-- Strict positivity `0 < twoDistStepLen α k j` for irrational `α`. -/
theorem twoDistStepLen_pos {α : ℝ} (hα : Irrational α) (k : ℕ) (j : Fin (convDen α (k + 1))) :
    0 < twoDistStepLen α k j := by
  have := cfApproxDist_pos hα k; have := cfApproxDist_pos hα (k + 1)
  rw [twoDistStepLen_def]; split_ifs <;> linarith

/-- Strict upper bound `twoDistStepLen α k j < 1` for irrational `α` and `2 ≤ convDen α (k + 1)`. -/
theorem twoDistStepLen_lt_one {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hq : 2 ≤ convDen α (k + 1)) (j : Fin (convDen α (k + 1))) : twoDistStepLen α k j < 1 := by
  rw [twoDistStepLen_def]; split_ifs
  · exact threeDistGapOne_def α k ▸ threeDistGapOne_lt_one hα k
  · cases k with
    | zero =>
      have hrec := cfApproxDist_succ_add_mul_eq hα 0; rw [cfApproxDistPred_zero] at hrec
      have : (2 : ℝ) ≤ (cfPartQuotNat α 1 : ℝ) := by rw [← convDen_one]; exact_mod_cast hq
      nlinarith [cfApproxDist_pos hα 0]
    | succ m =>
      exact (cfApproxDist_succ_add_le_pred hα (m + 1)).trans_lt
        (by rw [cfApproxDistPred_succ]; exact threeDistGapOne_def α m ▸ threeDistGapOne_lt_one hα m)

/-- Strict positivity `0 < twoDistPosLen α k j` for irrational `α`. -/
theorem twoDistPosLen_pos {α : ℝ} (hα : Irrational α) (k : ℕ) (j : Fin (convDen α (k + 1))) :
    0 < twoDistPosLen α k j := by
  rw [twoDistPosLen_def]; split_ifs <;> exact twoDistStepLen_pos hα k _

/-- Strict upper bound `twoDistPosLen α k j < 1` for irrational `α` and `2 ≤ convDen α (k + 1)`. -/
theorem twoDistPosLen_lt_one {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hq : 2 ≤ convDen α (k + 1)) (j : Fin (convDen α (k + 1))) : twoDistPosLen α k j < 1 := by
  rw [twoDistPosLen_def]; split_ifs <;> exact twoDistStepLen_lt_one hα hq _

/-- Modulo-`1` step identity:
`akOrbitPt α k (twoDistStepEquiv α k j) - akOrbitPt α k j ≡ (-1)^k * twoDistStepLen α k j`
modulo `1`. -/
theorem twoDistStep_mod_one {α : ℝ} (hα : Irrational α) (k : ℕ) (j : Fin (convDen α (k + 1))) :
    ∃ m : ℤ, akOrbitPt α k (twoDistStepEquiv α k j) - akOrbitPt α k j =
      (-1 : ℝ) ^ k * twoDistStepLen α k j + m := by
  rw [twoDistStepEquiv_apply]
  have hle := convDen_le_succ hα k; have hD0 := cfApproxDist_eq_neg_one_pow_mul hα k
  have hD1 := cfApproxDist_eq_neg_one_pow_mul hα (k + 1)
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have ⟨m₀, hm₀⟩ : ∃ m : ℤ, akOrbitPt α k (twoDistStepFun α k j) - akOrbitPt α k j =
      (((twoDistStepFun α k j).val : ℝ) - (j.val : ℝ)) * α + m :=
    ⟨⌊(((j : ℤ) - 1 : ℝ) * α)⌋ - ⌊((((twoDistStepFun α k j : Fin _) : ℤ) - 1 : ℝ) * α)⌋, by
      rw [akOrbitPt_def, akOrbitPt_def, Int.fract, Int.fract]; push_cast; ring⟩
  rw [twoDistStepFun_def] at hm₀ ⊢; rw [twoDistStepLen_def]; split_ifs at hm₀ ⊢ with hlt
  · dsimp only at hm₀; refine ⟨m₀ + convNum α k, ?_⟩; rw [hm₀, hD0]; push_cast
    linear_combination -((convDen α k : ℝ) * α - (convNum α k : ℝ)) * hsq
  · dsimp only at hm₀
    have hsub : ((j.val - (convDen α (k + 1) - convDen α k) : ℕ) : ℝ) - (j.val : ℝ) =
        (convDen α k : ℝ) - (convDen α (k + 1) : ℝ) := by
      rw [Nat.cast_sub (not_lt.mp hlt), Nat.cast_sub hle]; ring
    refine ⟨m₀ + (convNum α k - convNum α (k + 1)), ?_⟩; rw [hm₀, hsub, hD0, hD1, pow_succ]
    push_cast; linear_combination (((convDen α (k + 1) : ℝ) * α - (convNum α (k + 1) : ℝ)) -
      ((convDen α k : ℝ) * α - (convNum α k : ℝ))) * hsq

/-- Positive-orientation modulo-`1` step identity for `twoDistPosEquiv`. -/
theorem twoDistPos_mod_one {α : ℝ} (hα : Irrational α) (k : ℕ) (j : Fin (convDen α (k + 1))) :
    ∃ m : ℤ, akOrbitPt α k (twoDistPosEquiv α k j) - akOrbitPt α k j = twoDistPosLen α k j + m := by
  rw [twoDistPosEquiv_def, twoDistPosLen_def]; split_ifs with hev
  · obtain ⟨m, hm⟩ := twoDistStep_mod_one hα k j; rw [hev.neg_one_pow, one_mul] at hm; exact ⟨m, hm⟩
  · obtain ⟨m, hm⟩ := twoDistStep_mod_one hα k ((twoDistStepEquiv α k).symm j)
    rw [Equiv.apply_symm_apply, (Nat.not_even_iff_odd.mp hev).neg_one_pow, neg_one_mul] at hm
    exact ⟨-m, by push_cast; linarith⟩

private lemma card_fin_lt {n a : ℕ} (ha : a ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.val < a).card = a :=
  (Finset.card_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin a))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun i _ ↦ ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩,
      Fin.ext rfl⟩)).trans (Finset.card_fin a)

private lemma card_fin_not_lt {n a : ℕ} (ha : a ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ ¬ j.val < a).card = n - a := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun j : Fin n ↦ j.val < a)
  rw [card_fin_lt ha, Finset.card_fin] at this; omega

/-- For irrational `α` and every `k : ℕ`, the two-distance step lengths sum to `1`. -/
theorem sum_twoDistStepLen {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ∑ j : Fin (convDen α (k + 1)), twoDistStepLen α k j = 1 := by
  have hle := convDen_le_succ hα k
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (convDen α (k + 1)) ↦ j.val < convDen α (k + 1) - convDen α k),
    Finset.sum_congr rfl fun j hj ↦ twoDistStepLen_of_lt (Finset.mem_filter.mp hj).2,
    Finset.sum_congr rfl fun j hj ↦ twoDistStepLen_of_le (not_lt.mp (Finset.mem_filter.mp hj).2),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_fin_lt (Nat.sub_le _ _),
    card_fin_not_lt (Nat.sub_le _ _), Nat.cast_sub hle, Nat.sub_sub_self hle]
  have hbez := convDen_mul_cfApproxDistPred_add hα (k + 1)
  rw [cfApproxDistPred_succ, convDenPred_succ] at hbez; linarith

/-- For irrational `α` and every `k : ℕ`, the positively oriented step lengths sum to `1`. -/
theorem sum_twoDistPosLen {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ∑ j : Fin (convDen α (k + 1)), twoDistPosLen α k j = 1 := by
  simp_rw [twoDistPosLen_def]; split_ifs
  · exact sum_twoDistStepLen hα k
  · rw [Equiv.sum_comp (twoDistStepEquiv α k).symm]; exact sum_twoDistStepLen hα k

/-- Two-distance gap bijection: there is a permutation `e` of `Fin (convDen α (k + 1))` with
`akPartitionGap hα k i = twoDistStepLen α k (e i)` for all `i`. -/
theorem exists_equiv_akPartitionGap_eq_twoDistStepLen {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ∃ e : Equiv.Perm (Fin (convDen α (k + 1))),
      ∀ i : Fin (convDen α (k + 1)), akPartitionGap hα k i = twoDistStepLen α k (e i) := by
  let c := finCongr (Nat.sub_add_cancel (one_le_convDen hα (k + 1)))
  by_cases hq : 2 ≤ convDen α (k + 1)
  · -- Step 1: Identify gaps with `twoDistPosLen` via the circle-partition successor theorem.
    let x' : Fin (convDen α (k + 1) - 1 + 1) → ℝ := fun j ↦ akOrbitPt α k (c j)
    have hx' : Function.Injective x' := (injective_akOrbitPt hα k).comp c.injective
    have hs_eq : (fun j ↦ sortedAkPt hα k (c j)) = sortedPt x' hx' := by
      funext j; simp [sortedAkPt_def, x', c]
    have hgap : ∀ i, akPartitionGap hα k i = twoDistPosLen α k (c (sortPerm x' hx' (c.symm i))) :=
      fun i ↦ by
        rw [akPartitionGap_def]; change circlePartitionGap (fun j ↦ sortedAkPt hα k (c j)) _ = _
        rw [hs_eq]
        exact circlePartitionGap_sortedPt_eq_apply_sortPerm hx' (fun j ↦ akOrbitPt_nonneg α k (c j))
          (fun j ↦ akOrbitPt_lt_one α k (c j)) (σ := (c.trans (twoDistPosEquiv α k)).trans c.symm)
          (d := fun j ↦ twoDistPosLen α k (c j)) (fun j ↦ twoDistPosLen_pos hα k (c j))
          (fun j ↦ twoDistPosLen_lt_one hα hq (c j))
          (by rw [Equiv.sum_comp c, sum_twoDistPosLen hα k])
          (fun j ↦ by simpa [x'] using twoDistPos_mod_one hα k (c j)) (c.symm i)
    -- Step 2: Undo the `Even k` orientation flip to express the permutation via `twoDistStepLen`.
    let e₀ := (c.symm.trans (sortPerm x' hx')).trans c
    by_cases hev : Even k
    · exact ⟨e₀, fun i ↦ by rw [hgap i, twoDistPosLen_def, ite_eq_left hev]; rfl⟩
    · exact ⟨e₀.trans (twoDistStepEquiv α k).symm,
        fun i ↦ by rw [hgap i, twoDistPosLen_def, ite_eq_right hev]; rfl⟩
  · -- Step 3: Degenerate 1-point partition (`q_{k+1} = 1`): single wrap-around gap equals `1`.
    have hq1 : convDen α (k + 1) = 1 := by have := one_le_convDen hα (k + 1); omega
    refine ⟨Equiv.refl _, fun i ↦ ?_⟩
    have hsum1 := sum_twoDistStepLen hα k
    rw [show (Finset.univ : Finset (Fin (convDen α (k + 1)))) = {i} by
        ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by have := i.isLt; have := j.isLt; omega), Finset.sum_singleton] at hsum1
    rw [akPartitionGap_def, Equiv.refl_apply, hsum1,
      show c.symm i = Fin.last _ by ext; simp [c, Fin.last]; have := i.isLt; omega,
      circlePartitionGap_last,
      show (0 : Fin (convDen α (k + 1) - 1 + 1)) = Fin.last _ by ext; simp [Fin.last]; omega]
    ring

/-- Two-distance theorem: every circular gap of $\mathcal{A}_k(\alpha)$ equals
`cfApproxDist α k` or `cfApproxDist α (k + 1) + cfApproxDist α k`. -/
theorem akPartitionGap_mem_twoDist {α : ℝ} (hα : Irrational α) (k : ℕ)
    (i : Fin (convDen α (k + 1))) :
    akPartitionGap hα k i ∈ ({cfApproxDist α k, cfApproxDist α (k + 1) + cfApproxDist α k} :
      Set ℝ) := by
  obtain ⟨e, he⟩ := exists_equiv_akPartitionGap_eq_twoDistStepLen hα k
  rw [he i, twoDistStepLen_def]; split_ifs <;> simp

private lemma card_filter_akPartitionGap_eq {α : ℝ} (hα : Irrational α) (k : ℕ) (g : ℝ) :
    (Finset.univ.filter fun i : Fin (convDen α (k + 1)) ↦ akPartitionGap hα k i = g).card =
      (Finset.univ.filter fun j : Fin (convDen α (k + 1)) ↦ twoDistStepLen α k j = g).card := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_akPartitionGap_eq_twoDistStepLen hα k
  exact Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ by simp_all) (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, by simp_all, e.apply_symm_apply j⟩)

/-- Exact multiplicity of `D_k(α)` in $\mathcal{A}_k(\alpha)$: `q_{k+1}(α) - q_k(α)`. -/
theorem card_akPartitionGap_eq_cfApproxDist {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (Finset.univ.filter fun i : Fin (convDen α (k + 1)) ↦
      akPartitionGap hα k i = cfApproxDist α k).card = convDen α (k + 1) - convDen α k := by
  classical
  have hne : cfApproxDist α (k + 1) + cfApproxDist α k ≠ cfApproxDist α k := by
    linarith [cfApproxDist_pos hα (k + 1)]
  rw [card_filter_akPartitionGap_eq hα k,
    show (Finset.univ.filter fun j : Fin (convDen α (k + 1)) ↦
        twoDistStepLen α k j = cfApproxDist α k) =
        Finset.univ.filter fun j ↦ j.val < convDen α (k + 1) - convDen α k by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [twoDistStepLen_def]
      split_ifs with h <;> simp [h, hne],
    card_fin_lt (Nat.sub_le _ _)]

/-- Exact multiplicity of `D_{k+1}(α) + D_k(α)` in $\mathcal{A}_k(\alpha)$: `q_k(α)`. -/
theorem card_akPartitionGap_eq_add_cfApproxDist {α : ℝ} (hα : Irrational α) (k : ℕ) :
    (Finset.univ.filter fun i : Fin (convDen α (k + 1)) ↦
      akPartitionGap hα k i = cfApproxDist α (k + 1) + cfApproxDist α k).card = convDen α k := by
  classical
  have hne : cfApproxDist α k ≠ cfApproxDist α (k + 1) + cfApproxDist α k := by
    linarith [cfApproxDist_pos hα (k + 1)]
  rw [card_filter_akPartitionGap_eq hα k,
    show (Finset.univ.filter fun j : Fin (convDen α (k + 1)) ↦
        twoDistStepLen α k j = cfApproxDist α (k + 1) + cfApproxDist α k) =
        Finset.univ.filter fun j ↦ ¬ j.val < convDen α (k + 1) - convDen α k by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [twoDistStepLen_def]
      split_ifs with h <;> simp [h, hne],
    card_fin_not_lt (Nat.sub_le _ _), Nat.sub_sub_self (convDen_le_succ hα k)]

/-- Sharp `Real.distInt` multiplicity of `‖q_k α‖` under `2 ≤ convDen α (k + 1)`. -/
theorem card_akPartitionGap_eq_distInt {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hq : 2 ≤ convDen α (k + 1)) :
    (Finset.univ.filter fun i : Fin (convDen α (k + 1)) ↦
      akPartitionGap hα k i = Real.distInt ((convDen α k : ℝ) * α)).card =
      convDen α (k + 1) - convDen α k := by
  rw [distInt_convDen_eq_cfApproxDist hα hq]; exact card_akPartitionGap_eq_cfApproxDist hα k

/-- Sharp `Real.distInt` multiplicity of `‖q_{k+1} α‖ + ‖q_k α‖` under `2 ≤ convDen α (k + 1)`. -/
theorem card_akPartitionGap_eq_add_distInt {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hq : 2 ≤ convDen α (k + 1)) :
    (Finset.univ.filter fun i : Fin (convDen α (k + 1)) ↦
      akPartitionGap hα k i =
        Real.distInt ((convDen α (k + 1) : ℝ) * α) + Real.distInt ((convDen α k : ℝ) * α)).card =
      convDen α k := by
  rw [distInt_convDen_succ_eq_cfApproxDist hα k, distInt_convDen_eq_cfApproxDist hα hq]
  exact card_akPartitionGap_eq_add_cfApproxDist hα k

private lemma twoDistPosEquiv_ne_self {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hq : 2 ≤ convDen α (k + 1)) (j : Fin (convDen α (k + 1))) : twoDistPosEquiv α k j ≠ j :=
  fun heq ↦ by
    obtain ⟨m, hm⟩ := twoDistPos_mod_one hα k j; rw [heq, sub_self] at hm
    have := twoDistPosLen_pos hα k j; have := twoDistPosLen_lt_one hα hq j
    linarith [eq_of_eq_add_int hm (by linarith) (by linarith)]

/-- Adjacent-pair separation for `twoDistPosEquiv`: if `akOrbitPt α k j < akOrbitPt α k (σ j)`,
no partition point lies strictly between them. -/
theorem twoDistPosEquiv_not_lt_and_lt {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hq : 2 ≤ convDen α (k + 1)) {j : Fin (convDen α (k + 1))}
    (hlt : akOrbitPt α k j < akOrbitPt α k (twoDistPosEquiv α k j))
    (l : Fin (convDen α (k + 1))) :
    ¬ (akOrbitPt α k j < akOrbitPt α k l ∧
      akOrbitPt α k l < akOrbitPt α k (twoDistPosEquiv α k j)) := by
  let c := finCongr (Nat.sub_add_cancel (one_le_convDen hα (k + 1)))
  simpa using not_lt_and_lt_of_lt_apply ((injective_akOrbitPt hα k).comp c.injective)
    (fun i ↦ akOrbitPt_nonneg α k (c i)) (fun i ↦ akOrbitPt_lt_one α k (c i))
    (σ := (c.trans (twoDistPosEquiv α k)).trans c.symm) (d := fun i ↦ twoDistPosLen α k (c i))
    (fun i ↦ twoDistPosLen_pos hα k (c i)) (fun i ↦ twoDistPosLen_lt_one hα hq (c i))
    (by rw [Equiv.sum_comp c, sum_twoDistPosLen hα k])
    (fun i ↦ by simpa using twoDistPos_mod_one hα k (c i)) (j := c.symm j) (by simpa using hlt)
    (c.symm l)

/-- Adjacent-pair extremality (wrap-around case) for `twoDistPosEquiv`. -/
theorem twoDistPosEquiv_le_and_le {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hq : 2 ≤ convDen α (k + 1)) {j : Fin (convDen α (k + 1))}
    (hlt : akOrbitPt α k (twoDistPosEquiv α k j) < akOrbitPt α k j)
    (l : Fin (convDen α (k + 1))) :
    akOrbitPt α k (twoDistPosEquiv α k j) ≤ akOrbitPt α k l ∧
      akOrbitPt α k l ≤ akOrbitPt α k j := by
  let c := finCongr (Nat.sub_add_cancel (one_le_convDen hα (k + 1)))
  simpa using le_and_le_of_apply_lt ((injective_akOrbitPt hα k).comp c.injective)
    (fun i ↦ akOrbitPt_nonneg α k (c i)) (fun i ↦ akOrbitPt_lt_one α k (c i))
    (σ := (c.trans (twoDistPosEquiv α k)).trans c.symm) (d := fun i ↦ twoDistPosLen α k (c i))
    (fun i ↦ twoDistPosLen_pos hα k (c i)) (fun i ↦ twoDistPosLen_lt_one hα hq (c i))
    (by rw [Equiv.sum_comp c, sum_twoDistPosLen hα k])
    (fun i ↦ by simpa using twoDistPos_mod_one hα k (c i)) (j := c.symm j) (by simpa using hlt)
    (c.symm l)

/-- Interior difference formula for `twoDistPosEquiv`. -/
theorem twoDistPosEquiv_sub_akOrbitPt_eq_of_lt {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hq : 2 ≤ convDen α (k + 1)) {j : Fin (convDen α (k + 1))}
    (hlt : akOrbitPt α k j < akOrbitPt α k (twoDistPosEquiv α k j)) :
    akOrbitPt α k (twoDistPosEquiv α k j) - akOrbitPt α k j = twoDistPosLen α k j := by
  obtain ⟨m, hm⟩ := twoDistPos_mod_one hα k j
  have := akOrbitPt_nonneg α k j; have := akOrbitPt_lt_one α k (twoDistPosEquiv α k j)
  have := twoDistPosLen_pos hα k j; have := twoDistPosLen_lt_one hα hq j
  exact eq_of_eq_add_int hm (by linarith) (by linarith)

private lemma one_add_twoDistPosEquiv_sub_akOrbitPt_eq_of_lt {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hq : 2 ≤ convDen α (k + 1)) {j : Fin (convDen α (k + 1))}
    (hlt : akOrbitPt α k (twoDistPosEquiv α k j) < akOrbitPt α k j) :
    1 + akOrbitPt α k (twoDistPosEquiv α k j) - akOrbitPt α k j = twoDistPosLen α k j := by
  obtain ⟨m, hm⟩ := twoDistPos_mod_one hα k j
  have := akOrbitPt_lt_one α k j; have := akOrbitPt_nonneg α k (twoDistPosEquiv α k j)
  have := twoDistPosLen_pos hα k j; have := twoDistPosLen_lt_one hα hq j
  exact eq_of_eq_add_int (m := m + 1) (by push_cast; linarith) (by linarith) (by linarith)

/-! ### Left and Right Gaps, Exact Neighbors of `0` and `1 - α`, and Small-Gap Bounds -/

/-- Left partition gap $d^\ast(\alpha, k)$ adjacent to `0` and `1 - α`. -/
@[expose] noncomputable def akLeftGap (α : ℝ) (k : ℕ) : ℝ :=
  if Even k then cfApproxDist α (k + 1) + cfApproxDist α k else cfApproxDist α k

/-- Definitional formula for `akLeftGap α k`. -/
theorem akLeftGap_def (α : ℝ) (k : ℕ) :
    akLeftGap α k =
      if Even k then cfApproxDist α (k + 1) + cfApproxDist α k else cfApproxDist α k := rfl

/-- Right partition gap $d^{\ast\ast}(\alpha, k)$ adjacent to `0` and `1 - α`. -/
@[expose] noncomputable def akRightGap (α : ℝ) (k : ℕ) : ℝ :=
  if Even k then cfApproxDist α k else cfApproxDist α (k + 1) + cfApproxDist α k

/-- Definitional formula for `akRightGap α k`. -/
theorem akRightGap_def (α : ℝ) (k : ℕ) :
    akRightGap α k =
      if Even k then cfApproxDist α k else cfApproxDist α (k + 1) + cfApproxDist α k := rfl

/-- Strict positivity `0 < akLeftGap α k` for irrational `α`. -/
theorem akLeftGap_pos {α : ℝ} (hα : Irrational α) (k : ℕ) : 0 < akLeftGap α k := by
  rw [akLeftGap_def]; split_ifs <;> linarith [cfApproxDist_pos hα (k + 1), cfApproxDist_pos hα k]

/-- Strict positivity `0 < akRightGap α k` for irrational `α`. -/
theorem akRightGap_pos {α : ℝ} (hα : Irrational α) (k : ℕ) : 0 < akRightGap α k := by
  rw [akRightGap_def]; split_ifs <;> linarith [cfApproxDist_pos hα (k + 1), cfApproxDist_pos hα k]

/-- Sum identity `d^* + d^{**} = 2 * D_k(α) + D_{k+1}(α)`. -/
theorem akLeftGap_add_akRightGap (α : ℝ) (k : ℕ) :
    akLeftGap α k + akRightGap α k = 2 * cfApproxDist α k + cfApproxDist α (k + 1) := by
  rw [akLeftGap_def, akRightGap_def]; split_ifs <;> ring

/-- Unordered pair identity `{d^*, d^{**}} = {D_k(α), D_{k+1}(α) + D_k(α)}`. -/
theorem akLeftGap_akRightGap_pair_eq (α : ℝ) (k : ℕ) :
    ({akLeftGap α k, akRightGap α k} : Set ℝ) =
      {cfApproxDist α k, cfApproxDist α (k + 1) + cfApproxDist α k} := by
  rw [akLeftGap_def, akRightGap_def]; split_ifs <;> ext x <;> simp [or_comm]

/-- Minimum of the two partition gaps: `min d^* d^{**} = D_k(α)`. -/
theorem min_akLeftGap_akRightGap {α : ℝ} (hα : Irrational α) (k : ℕ) :
    min (akLeftGap α k) (akRightGap α k) = cfApproxDist α k := by
  rw [akLeftGap_def, akRightGap_def]; have := cfApproxDist_pos hα (k + 1)
  split_ifs <;> [exact min_eq_right (by linarith); exact min_eq_left (by linarith)]

/-- Maximum of the two partition gaps: `max d^* d^{**} = D_{k+1}(α) + D_k(α)`. -/
theorem max_akLeftGap_akRightGap {α : ℝ} (hα : Irrational α) (k : ℕ) :
    max (akLeftGap α k) (akRightGap α k) = cfApproxDist α (k + 1) + cfApproxDist α k := by
  rw [akLeftGap_def, akRightGap_def]; have := cfApproxDist_pos hα (k + 1)
  split_ifs <;> [exact max_eq_left (by linarith); exact max_eq_right (by linarith)]

private lemma convDen_succ_sub_convDen {α : ℝ} (hα : Irrational α) (k : ℕ) :
    convDen α (k + 1) - convDen α k =
      (cfPartQuotNat α (k + 1) - 1) * convDen α k + convDenPred α k := by
  have := Nat.sub_add_cancel (one_le_cfPartQuotNat_succ hα k)
  have : (cfPartQuotNat α (k + 1) - 1) * convDen α k + convDen α k =
      cfPartQuotNat α (k + 1) * convDen α k := by rw [← Nat.add_one_mul, this]
  rw [convDen_succ_eq]; omega

private lemma one_le_convDen_succ_sub_of_one_le {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ convDen α (k + 1) - convDen α k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [convDen_succ_sub_convDen hα (m + 1), convDenPred_succ]; have := one_le_convDen hα m; omega

/-- For irrational `α` and `3 ≤ k`, `2 ≤ convDen α k`. -/
theorem two_le_convDen_of_three_le {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 3 ≤ k) :
    2 ≤ convDen α k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
  exact two_le_convDen_add_two hα m

/-- For irrational `α` and `3 ≤ k`, `2 ≤ convDen α (k + 1) - convDen α k`. -/
theorem two_le_convDen_succ_sub_of_three_le {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 3 ≤ k) :
    2 ≤ convDen α (k + 1) - convDen α k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [convDen_succ_sub_convDen hα (m + 3), convDenPred_succ]
  have := two_le_convDen_add_two hα m; omega

private lemma twoDistPosEquiv_val_and_len_of_lt {α : ℝ} {k : ℕ} {j : Fin (convDen α (k + 1))}
    (hqk : j.val < convDen α k) (hsub : j.val < convDen α (k + 1) - convDen α k) :
    (twoDistPosEquiv α k j).val =
        (if Even k then j.val + convDen α k else j.val + (convDen α (k + 1) - convDen α k)) ∧
      twoDistPosLen α k j = akRightGap α k := by
  rw [twoDistPosEquiv_def, twoDistPosLen_def, akRightGap_def]; split_ifs with hev
  · rw [twoDistStepEquiv_apply, twoDistStepFun_def, dite_eq_left hsub,
      twoDistStepLen_of_lt hsub]; exact ⟨rfl, rfl⟩
  · rw [twoDistStepEquiv_symm_apply, twoDistStepInvFun_def, dite_eq_left hqk,
      twoDistStepLen_of_le (by dsimp; omega)]; exact ⟨rfl, rfl⟩

private lemma twoDistPosEquiv_symm_val_and_len_of_lt {α : ℝ} {k : ℕ} {j : Fin (convDen α (k + 1))}
    (hqk : j.val < convDen α k) (hsub : j.val < convDen α (k + 1) - convDen α k) :
    ((twoDistPosEquiv α k).symm j).val =
        (if Even k then j.val + (convDen α (k + 1) - convDen α k) else j.val + convDen α k) ∧
      twoDistPosLen α k ((twoDistPosEquiv α k).symm j) = akLeftGap α k := by
  rw [twoDistPosEquiv_def, akLeftGap_def]; split_ifs with hev
  · rw [twoDistStepEquiv_symm_apply, twoDistStepInvFun_def, dite_eq_left hqk, twoDistPosLen_def,
      ite_eq_left hev, twoDistStepLen_of_le (by dsimp; omega)]; exact ⟨rfl, rfl⟩
  · rw [Equiv.symm_symm, twoDistStepEquiv_apply, twoDistStepFun_def, dite_eq_left hsub,
      twoDistPosLen_def, ite_eq_right hev, twoDistStepEquiv_symm_apply, twoDistStepInvFun_def,
      dite_eq_right (by dsimp; omega), twoDistStepLen_of_lt (by dsimp; omega)]; exact ⟨rfl, rfl⟩

private lemma cfApproxDist_antitone {α : ℝ} (hα : Irrational α) : Antitone (cfApproxDist α) :=
  (strictAnti_nat_of_succ_lt (cfApproxDist_succ_lt hα)).antitone

private lemma fract_ne_zero_of_irrational {α : ℝ} (hα : Irrational α) : Int.fract α ≠ 0 :=
  fun h0 ↦ by obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp h0; exact hα ⟨z, by simpa using hz⟩

private lemma cfApproxDist_one_le_fract_neg {α : ℝ} (hα : Irrational α) :
    cfApproxDist α 1 ≤ Int.fract (-α) := by
  have hrec := cfApproxDist_succ_add_mul_eq hα 0
  rw [cfApproxDistPred_zero, cfApproxDist_zero] at hrec
  have : (1 : ℝ) ≤ (cfPartQuotNat α 1 : ℝ) := by exact_mod_cast one_le_cfPartQuotNat_succ hα 0
  rw [Int.fract_neg (fract_ne_zero_of_irrational hα)]; nlinarith [Int.fract_nonneg α]

/-- Left neighbor of `{-α}` in $\mathcal{A}_k(\alpha)$ for irrational `α` and `1 ≤ k`: it equals
`Int.fract (-α) - akLeftGap α k` with no point of $\mathcal{A}_k(\alpha)$ strictly between. -/
theorem akNeighborNegOne_left {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 1 ≤ k) :
    let p := if Even k then Int.fract ((((convDen α (k + 1) - convDen α k : ℕ) : ℤ) - 1 : ℝ) * α)
      else Int.fract (((convDen α k : ℤ) - 1 : ℝ) * α)
    p ∈ akPartitionFinset α k ∧ p = Int.fract (-α) - akLeftGap α k ∧
      ∀ x ∈ akPartitionFinset α k, ¬ (p < x ∧ x < Int.fract (-α)) := by
  intro p
  have hq2 : 2 ≤ convDen α (k + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact two_le_convDen_add_two hα m
  -- Step 1: Identify the predecessor index `jL` of `j₀ = 0` under `twoDistPosEquiv α k`.
  let j₀ : Fin (convDen α (k + 1)) := ⟨0, one_le_convDen hα (k + 1)⟩
  let jL := (twoDistPosEquiv α k).symm j₀
  obtain ⟨hval, hlen⟩ := twoDistPosEquiv_symm_val_and_len_of_lt (j := j₀)
    (one_le_convDen hα k) (one_le_convDen_succ_sub_of_one_le hα hk)
  have hpt : akOrbitPt α k jL = p := by
    rw [akOrbitPt_def]; simp only [jL, hval, j₀, p]; split_ifs <;> simp
  -- Step 2: Deduce `p = Int.fract (-α) - akLeftGap α k` from the modulo-`1` step identity.
  have hle : akLeftGap α k ≤ Int.fract (-α) := by
    rw [akLeftGap_def]; split_ifs with hev
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by rcases hev with ⟨r, rfl⟩; omega)
      have := cfApproxDist_succ_add_le_pred hα (m + 2); rw [cfApproxDistPred_succ] at this
      linarith [cfApproxDist_antitone hα (by omega : 1 ≤ m + 1), cfApproxDist_one_le_fract_neg hα]
    · exact (cfApproxDist_antitone hα hk).trans (cfApproxDist_one_le_fract_neg hα)
  obtain ⟨m, hm⟩ := twoDistPos_mod_one hα k jL; rw [Equiv.apply_symm_apply] at hm
  change akOrbitPt α k j₀ - akOrbitPt α k jL = twoDistPosLen α k jL + m at hm
  rw [akOrbitPt_zero_eq_fract_neg, hpt, hlen] at hm
  have hgap_pos := akLeftGap_pos hα k
  have hp_nonneg : 0 ≤ p := hpt ▸ akOrbitPt_nonneg α k jL
  have hp_lt_one : p < 1 := hpt ▸ akOrbitPt_lt_one α k jL
  have heq : p = Int.fract (-α) - akLeftGap α k := by
    linarith [eq_of_eq_add_int hm (by linarith [hle, hp_lt_one])
      (by linarith [hgap_pos, hp_nonneg, Int.fract_lt_one (-α)])]
  -- Step 3: Conclude gap emptiness strictly between `p` and `Int.fract (-α)`.
  refine ⟨mem_akPartitionFinset.mpr ⟨jL, hpt⟩, heq, fun x hx ↦ ?_⟩
  obtain ⟨l, rfl⟩ := mem_akPartitionFinset.mp hx
  have hlt : akOrbitPt α k jL < akOrbitPt α k (twoDistPosEquiv α k jL) := by
    rw [Equiv.apply_symm_apply, hpt, akOrbitPt_zero_eq_fract_neg, heq]; linarith
  have hno := twoDistPosEquiv_not_lt_and_lt hα hq2 hlt l; rw [Equiv.apply_symm_apply] at hno
  change ¬ (akOrbitPt α k jL < akOrbitPt α k l ∧ akOrbitPt α k l < akOrbitPt α k j₀) at hno
  rwa [hpt, akOrbitPt_zero_eq_fract_neg] at hno

/-- Exact right neighbor of `{-α}` in $\mathcal{A}_k(\alpha)$ when `akRightGap α k < Int.fract α`:
it equals `Int.fract (-α) + akRightGap α k` with no point strictly between. -/
theorem akNeighborNegOne_right {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 1 ≤ k)
    (hr : akRightGap α k < Int.fract α) :
    let p := if Even k then Int.fract (((convDen α k : ℤ) - 1 : ℝ) * α)
      else Int.fract ((((convDen α (k + 1) - convDen α k : ℕ) : ℤ) - 1 : ℝ) * α)
    p ∈ akPartitionFinset α k ∧ p = Int.fract (-α) + akRightGap α k ∧
      ∀ x ∈ akPartitionFinset α k, ¬ (Int.fract (-α) < x ∧ x < p) := by
  intro p
  have hq2 : 2 ≤ convDen α (k + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact two_le_convDen_add_two hα m
  let j₀ : Fin (convDen α (k + 1)) := ⟨0, one_le_convDen hα (k + 1)⟩
  obtain ⟨hval, hlen⟩ := twoDistPosEquiv_val_and_len_of_lt (j := j₀)
    (one_le_convDen hα k) (one_le_convDen_succ_sub_of_one_le hα hk)
  have hpt : akOrbitPt α k (twoDistPosEquiv α k j₀) = p := by
    rw [akOrbitPt_def]; simp only [hval, j₀, p]; split_ifs <;> simp
  obtain ⟨m, hm⟩ := twoDistPos_mod_one hα k j₀; rw [akOrbitPt_zero_eq_fract_neg, hpt, hlen] at hm
  have := Int.fract_neg (fract_ne_zero_of_irrational hα); have := akRightGap_pos hα k
  have := hpt ▸ akOrbitPt_nonneg α k _; have := hpt ▸ akOrbitPt_lt_one α k _
  have heq : p = Int.fract (-α) + akRightGap α k := by
    linarith [eq_of_eq_add_int hm (by linarith) (by linarith [Int.fract_nonneg (-α)])]
  refine ⟨mem_akPartitionFinset.mpr ⟨twoDistPosEquiv α k j₀, hpt⟩, heq, fun x hx ↦ ?_⟩
  obtain ⟨l, rfl⟩ := mem_akPartitionFinset.mp hx
  have hlt : akOrbitPt α k j₀ < akOrbitPt α k (twoDistPosEquiv α k j₀) := by
    rw [akOrbitPt_zero_eq_fract_neg, hpt, heq]; linarith
  have hno := twoDistPosEquiv_not_lt_and_lt hα hq2 hlt l
  rwa [akOrbitPt_zero_eq_fract_neg, hpt] at hno

/-- Sharp left neighbor of `0` in $\mathcal{A}_k(\alpha)$ under `2 ≤ convDen α k` and
`2 ≤ convDen α (k + 1) - convDen α k`: it equals `1 - akLeftGap α k` and is the maximum. -/
theorem akNeighborZero_left_of_two_le {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hqk : 2 ≤ convDen α k) (hsub : 2 ≤ convDen α (k + 1) - convDen α k) :
    let p := if Even k then Int.fract (((convDen α (k + 1) - convDen α k : ℕ) : ℝ) * α)
      else Int.fract ((convDen α k : ℝ) * α)
    p ∈ akPartitionFinset α k ∧ p = 1 - akLeftGap α k ∧ ∀ x ∈ akPartitionFinset α k, x ≤ p := by
  intro p
  let j₁ : Fin (convDen α (k + 1)) := ⟨1, by omega⟩
  let jL := (twoDistPosEquiv α k).symm j₁
  obtain ⟨hval, hlen⟩ := twoDistPosEquiv_symm_val_and_len_of_lt (j := j₁)
    (by dsimp [j₁]; omega) (by dsimp [j₁]; omega)
  have hpt : akOrbitPt α k jL = p := by
    rw [akOrbitPt_def]; simp only [jL, hval, j₁, p]; split_ifs <;> simp
  have hj₁ : akOrbitPt α k j₁ = 0 := akOrbitPt_one α (by omega)
  have hlt : akOrbitPt α k (twoDistPosEquiv α k jL) < akOrbitPt α k jL := by
    rw [Equiv.apply_symm_apply]; exact hj₁.symm ▸ (akOrbitPt_nonneg α k jL).lt_of_ne' fun h0 ↦
      twoDistPosEquiv_ne_self hα (by omega) j₁ <| by
        simpa [jL] using (congrArg (twoDistPosEquiv α k)
          (injective_akOrbitPt hα k (h0.trans hj₁.symm))).symm
  have hwrap := one_add_twoDistPosEquiv_sub_akOrbitPt_eq_of_lt hα (by omega) hlt
  rw [Equiv.apply_symm_apply] at hwrap
  change 1 + akOrbitPt α k j₁ - akOrbitPt α k jL = twoDistPosLen α k jL at hwrap
  rw [hj₁, hpt, hlen] at hwrap
  refine ⟨mem_akPartitionFinset.mpr ⟨jL, hpt⟩, by linarith, fun x hx ↦ ?_⟩
  obtain ⟨l, rfl⟩ := mem_akPartitionFinset.mp hx
  have hmax := (twoDistPosEquiv_le_and_le hα (by omega) hlt l).2; rwa [hpt] at hmax

/-- Sharp right neighbor of `0` in $\mathcal{A}_k(\alpha)$ under `2 ≤ convDen α k` and
`2 ≤ convDen α (k + 1) - convDen α k`: it equals `akRightGap α k`, the least positive point. -/
theorem akNeighborZero_right_of_two_le {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hqk : 2 ≤ convDen α k) (hsub : 2 ≤ convDen α (k + 1) - convDen α k) :
    let p := if Even k then Int.fract ((convDen α k : ℝ) * α)
      else Int.fract (((convDen α (k + 1) - convDen α k : ℕ) : ℝ) * α)
    p ∈ akPartitionFinset α k ∧ p = akRightGap α k ∧
      ∀ x ∈ akPartitionFinset α k, 0 < x → p ≤ x := by
  intro p
  let j₁ : Fin (convDen α (k + 1)) := ⟨1, by omega⟩
  obtain ⟨hval, hlen⟩ := twoDistPosEquiv_val_and_len_of_lt (j := j₁)
    (by dsimp [j₁]; omega) (by dsimp [j₁]; omega)
  have hpt : akOrbitPt α k (twoDistPosEquiv α k j₁) = p := by
    rw [akOrbitPt_def]; simp only [hval, j₁, p]; split_ifs <;> simp
  have hj₁ : akOrbitPt α k j₁ = 0 := akOrbitPt_one α (by omega)
  have hlt : akOrbitPt α k j₁ < akOrbitPt α k (twoDistPosEquiv α k j₁) := by
    rw [hj₁]; exact (akOrbitPt_nonneg α k _).lt_of_ne' fun h0 ↦
      twoDistPosEquiv_ne_self hα (by omega) j₁ (injective_akOrbitPt hα k (h0.trans hj₁.symm))
  have hdiff := twoDistPosEquiv_sub_akOrbitPt_eq_of_lt hα (by omega) hlt
  rw [hj₁, hpt, hlen, sub_zero] at hdiff
  refine ⟨mem_akPartitionFinset.mpr ⟨twoDistPosEquiv α k j₁, hpt⟩, hdiff, fun x hx hxpos ↦ ?_⟩
  obtain ⟨l, rfl⟩ := mem_akPartitionFinset.mp hx
  have hno := twoDistPosEquiv_not_lt_and_lt hα (by omega) hlt l
  rw [hj₁, hpt] at hno; exact not_lt.mp fun hlt' ↦ hno ⟨hxpos, hlt'⟩

/-- Unconditional left neighbor of `0` in $\mathcal{A}_k(\alpha)$ for `3 ≤ k`. -/
theorem akNeighborZero_left_of_three_le {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 3 ≤ k) :
    let p := if Even k then Int.fract (((convDen α (k + 1) - convDen α k : ℕ) : ℝ) * α)
      else Int.fract ((convDen α k : ℝ) * α)
    p ∈ akPartitionFinset α k ∧ p = 1 - akLeftGap α k ∧ ∀ x ∈ akPartitionFinset α k, x ≤ p :=
  akNeighborZero_left_of_two_le hα (two_le_convDen_of_three_le hα hk)
    (two_le_convDen_succ_sub_of_three_le hα hk)

/-- Unconditional right neighbor of `0` in $\mathcal{A}_k(\alpha)$ for `3 ≤ k`. -/
theorem akNeighborZero_right_of_three_le {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 3 ≤ k) :
    let p := if Even k then Int.fract ((convDen α k : ℝ) * α)
      else Int.fract (((convDen α (k + 1) - convDen α k : ℕ) : ℝ) * α)
    p ∈ akPartitionFinset α k ∧ p = akRightGap α k ∧
      ∀ x ∈ akPartitionFinset α k, 0 < x → p ≤ x :=
  akNeighborZero_right_of_two_le hα (two_le_convDen_of_three_le hα hk)
    (two_le_convDen_succ_sub_of_three_le hα hk)

/-- Non-maximal partition points move strictly right under `twoDistPosEquiv`. -/
theorem akOrbitPt_lt_twoDistPosEquiv_of_lt_max {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hqk : 2 ≤ convDen α k) (hsub : 2 ≤ convDen α (k + 1) - convDen α k)
    (j : Fin (convDen α (k + 1))) (hj : akOrbitPt α k j < 1 - akLeftGap α k) :
    akOrbitPt α k j < akOrbitPt α k (twoDistPosEquiv α k j) := by
  obtain ⟨hmax_mem, hmax_eq, _⟩ := akNeighborZero_left_of_two_le hα hqk hsub
  obtain ⟨l₀, hl₀⟩ := mem_akPartitionFinset.mp hmax_mem
  by_contra hnot_lt
  have hne : akOrbitPt α k (twoDistPosEquiv α k j) ≠ akOrbitPt α k j := fun heq ↦
    twoDistPosEquiv_ne_self hα (by omega) j (injective_akOrbitPt hα k heq)
  linarith [(twoDistPosEquiv_le_and_le hα (by omega) (lt_of_le_of_ne (not_lt.mp hnot_lt) hne) l₀).2]

/-- Non-maximal step difference identity under `twoDistPosEquiv`. -/
theorem twoDistPosEquiv_sub_akOrbitPt_eq_of_lt_max {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hqk : 2 ≤ convDen α k) (hsub : 2 ≤ convDen α (k + 1) - convDen α k)
    (j : Fin (convDen α (k + 1))) (hj : akOrbitPt α k j < 1 - akLeftGap α k) :
    akOrbitPt α k (twoDistPosEquiv α k j) - akOrbitPt α k j = twoDistPosLen α k j :=
  twoDistPosEquiv_sub_akOrbitPt_eq_of_lt hα (by omega)
    (akOrbitPt_lt_twoDistPosEquiv_of_lt_max hα hqk hsub j hj)

/-- Unconditional $k \ge 3$ small-gap bound: for irrational `α ∈ (0, 1)` and `3 ≤ k`,
`cfApproxDist α k + cfApproxDist α (k + 1) < min α (1 - α)`. -/
theorem cfApproxDist_add_cfApproxDist_succ_lt_min_of_three_le {α : ℝ} (hα : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 3 ≤ k) :
    cfApproxDist α k + cfApproxDist α (k + 1) < min α (1 - α) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsum := cfApproxDist_succ_add_le_pred hα (m + 3); rw [cfApproxDistPred_succ] at hsum
  have hlt1 := (cfApproxDist_antitone hα (by omega : 2 ≤ m + 2)).trans_lt
    (cfApproxDist_succ_lt hα 1)
  have hlt0 := cfApproxDist_succ_lt hα 0
  rw [cfApproxDist_zero, Int.fract_eq_self.mpr ⟨hα0.le, hα1⟩] at hlt0
  have hle1 := cfApproxDist_one_le_fract_neg hα; rw [fract_neg_eq_one_sub hα0 hα1] at hle1
  exact lt_min (by linarith) (by linarith)

/-- Unconditional $k \ge 3$ small-gap bound `akLeftGap α k < min α (1 - α)`. -/
theorem akLeftGap_lt_min_of_three_le {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 3 ≤ k) : akLeftGap α k < min α (1 - α) := by
  have := cfApproxDist_add_cfApproxDist_succ_lt_min_of_three_le hα hα0 hα1 hk
  have := cfApproxDist_pos hα (k + 1); rw [akLeftGap_def]; split_ifs <;> linarith

/-- Unconditional $k \ge 3$ small-gap bound `akRightGap α k < min α (1 - α)`. -/
theorem akRightGap_lt_min_of_three_le {α : ℝ} (hα : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    {k : ℕ} (hk : 3 ≤ k) : akRightGap α k < min α (1 - α) := by
  have := cfApproxDist_add_cfApproxDist_succ_lt_min_of_three_le hα hα0 hα1 hk
  have := cfApproxDist_pos hα (k + 1); rw [akRightGap_def]; split_ifs <;> linarith

/-! ### Sharp Boundary Counterexample at `twoSubSqrtTwo = 2 - √2` -/

/-- Sharp boundary counterexample at `α = 2 - √2`, `k = 1`: because `q₁ = 1` and `q₂ = 2`,
`q₂ - 2 = 0` and `{q₁ * α} = {α} ∉ akPartitionFinset twoSubSqrtTwo 1`. -/
theorem not_mem_akPartitionFinset_twoSubSqrtTwo :
    Int.fract ((convDen twoSubSqrtTwo 1 : ℝ) * twoSubSqrtTwo) ∉
      akPartitionFinset twoSubSqrtTwo 1 := by
  have h1 : (1 : ℝ) < √2 :=
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1) ▸ Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have h2 : √2 < 2 :=
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2) ▸ Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hsq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq1 : convDen twoSubSqrtTwo 1 = 1 := by
    rw [convDen_one, cfPartQuotNat_def, cfPartQuot_twoSubSqrtTwo_one]; rfl
  have hiter1 : cfIter twoSubSqrtTwo 1 = 1 + √2 / 2 := by
    rw [cfIter_succ, cfIter_zero,
      Int.fract_eq_self.mpr ⟨by linarith [half_lt_twoSubSqrtTwo], twoSubSqrtTwo_lt_one⟩,
      twoSubSqrtTwo_def]
    have : (2 : ℝ) - √2 ≠ 0 := by linarith
    field_simp; nlinarith
  have hiter2 : cfIter twoSubSqrtTwo 2 = √2 := by
    rw [cfIter_succ, show Int.fract (cfIter twoSubSqrtTwo 1) = √2 / 2 by
      rw [hiter1, show (1 : ℝ) + √2 / 2 = √2 / 2 + (1 : ℤ) by push_cast; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]]
    have : √2 ≠ 0 := by linarith
    field_simp; exact hsq.symm
  have hq2 : convDen twoSubSqrtTwo 2 = 2 := by
    have hpq2 : cfPartQuot twoSubSqrtTwo 2 = 1 := by
      rw [cfPartQuot_def, hiter2, Int.floor_eq_iff]
      exact ⟨by push_cast; exact h1.le, by push_cast; linarith⟩
    rw [convDen_add_two, hq1, convDen_zero, cfPartQuotNat_def, hpq2]; rfl
  rw [mem_akPartitionFinset_iff, hq1, hq2]; rintro ⟨q, hq1', hq2', heq⟩
  exact (fract_intCast_mul_ne_of_ne irrational_twoSubSqrtTwo (show q ≠ 1 by omega))
    (by simpa using heq)

end Dynamics
