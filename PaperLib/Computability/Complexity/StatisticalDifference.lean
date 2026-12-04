/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Computability.Complexity.Distributions
public import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.PolyTime
public import CslibFrontier.Probability.Hellinger

import Cslib.Computability.Circuit.Boolean.Basic
import Cslib.Computability.Circuit.Composition
import Cslib.Probability.StatisticalDistance
import CslibFrontier.Computability.Circuit.Boolean.Polarization
import CslibFrontier.Computability.Circuit.OutputDistribution
import CslibFrontier.Computability.Circuit.Replication
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.Polarization
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.XOR
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Difference, Sharp Direct-Product Amplification, and Polarization

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
bridge, amplification, and polarization theorems for finite statistical distance and the promise
problem `Cslib.Complexity.StatisticalDifference` built directly on `Cslib`, `CslibFrontier`, and
`PaperLib.Computability.Complexity.Distributions`:

1. **Metric and Hellinger bridges**: equality between `_root_.Computability.statisticalDistance` and
   the canonical scoped `MetricSpace (PMF α)` distance `dist`, together with the sharp Le Cam /
   Bhattacharyya upper bound `bhattacharyya μ ν ≤ Real.exp (-(dist μ ν ^ 2) / 2)`.
2. **Sharp direct-product amplification**: the factor-of-`2`-free Hellinger lower bound
   `1 - Real.exp (-((k : ℝ) * dist μ ν ^ 2) / 2) ≤ dist (iid μ k) (iid ν k)` paired with the
   subadditive upper bound `(k : ℝ) * dist μ ν`.
3. **Circuit-pair operations on `SDInstance`**: deterministic post-processing (`sdInstanceComp`,
   data-processing contraction), `k`-fold independent replication (`sdInstanceReplicate`), and
   the exact `(j + 1)`-fold XOR-pair transformation (`sdInstanceXorMix`).
4. **Sharp Hellinger polarization and polynomial-time polarization**: the factor-of-`2`-free
   polarization lower bound `one_sub_mul_exp_le_dist_polarize` and the polynomial-time
   Sahai–Vadhan polarization reduction (`exists_polyTime_polarize_statisticalDifference` and
   `exists_polyTime_polarize_mapsTo_statisticalDifference`).

## Main definitions

* `PaperLib.Computability.Complexity.sdInstanceComp`: post-compose both circuits of an `SDInstance`
  with a common Boolean circuit `D`.
* `PaperLib.Computability.Complexity.sdInstanceReplicate`: `k`-fold independent replication of an
  `SDInstance`.
* `PaperLib.Computability.Complexity.sdInstanceXorMix`: `(j + 1)`-fold XOR-pair transformation of
  an `SDInstance`.

## Main results

* `PaperLib.Computability.Complexity.statisticalDistance_eq_dist`: equivalence of
  `Computability.statisticalDistance` and `dist` on finite `PMF`s.
* `PaperLib.Computability.Complexity.bhattacharyya_sq_le_one_sub_dist_sq`,
  `PaperLib.Computability.Complexity.bhattacharyya_le_exp_neg_dist_sq_div_two`: Le Cam quadratic
  and exponential bounds on the Bhattacharyya affinity.
* `PaperLib.Computability.Complexity.one_sub_exp_le_dist_iid`,
  `PaperLib.Computability.Complexity.dist_iid_sandwich`: sharp factor-of-`2`-free direct-product
  lower bound and two-sided sandwich.
* `PaperLib.Computability.Complexity.sdInstanceComp_distance_le`,
  `PaperLib.Computability.Complexity.sdInstanceReplicate_distance`,
  `PaperLib.Computability.Complexity.sdInstanceReplicate_distance_bounds`,
  `PaperLib.Computability.Complexity.one_sub_mul_le_dist_xorMix`,
  `PaperLib.Computability.Complexity.sdInstanceXorMix_distance`,
  `PaperLib.Computability.Complexity.sdInstanceXorMix_distance_le_pow`,
  `PaperLib.Computability.Complexity.one_sub_mul_le_sdInstanceXorMix_distance`: distance laws for
  circuit post-processing, replication, and XOR-pair transformations.
* `PaperLib.Computability.Complexity.one_sub_mul_exp_le_dist_polarize`,
  `PaperLib.Computability.Complexity.exists_polyTime_polarize_statisticalDifference`,
  `PaperLib.Computability.Complexity.exists_polyTime_polarize_mapsTo_statisticalDifference`: sharp
  polarization lower bound and polynomial-time polarization for `StatisticalDifference`.

## References

* A. Sahai and S. Vadhan, *A complete problem for statistical zero knowledge*, Journal of the ACM
  **50**(2) (2003), 196–249, `doi:10.1145/636865.636868`.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, `ISBN 978-0-521-42426-4`.
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Section 2.4,
  `doi:10.1007/b13794`.
-/

public section

namespace PaperLib.Computability.Complexity

open Cslib.Circuits Cslib.Complexity Cslib.Probability.PMF Turing.MultiTapeTM
open scoped Cslib.Probability.PMF

/-! ### 1. Distance Bridge, Bhattacharyya Exponential Bound, and Direct Product -/

section DirectProduct

/-- On any finite type, `Computability.statisticalDistance` coincides with the canonical
`Cslib.Probability.PMF` metric distance `dist`. -/
theorem statisticalDistance_eq_dist {α : Type*} [Fintype α] (P Q : PMF α) :
    _root_.Computability.statisticalDistance P Q = dist P Q := by
  rw [_root_.Computability.statisticalDistance_def, dist_eq]
  ring

/-- Le Cam's quadratic inequality between Bhattacharyya affinity and statistical distance:
`bhattacharyya μ ν ^ 2 ≤ 1 - dist μ ν ^ 2`. -/
theorem bhattacharyya_sq_le_one_sub_dist_sq {α : Type*} [Fintype α] (μ ν : PMF α) :
    bhattacharyya μ ν ^ 2 ≤ 1 - dist μ ν ^ 2 := by
  have h := dist_sq_le_hellingerSq_mul_two_sub μ ν
  rw [hellingerSq_eq_one_sub_bhattacharyya] at h
  linarith

/-- Exponential upper bound on the Bhattacharyya affinity via statistical distance:
`bhattacharyya μ ν ≤ Real.exp (-(dist μ ν ^ 2) / 2)`. -/
theorem bhattacharyya_le_exp_neg_dist_sq_div_two {α : Type*} [Fintype α] (μ ν : PMF α) :
    bhattacharyya μ ν ≤ Real.exp (-(dist μ ν ^ 2) / 2) := by
  have hsq : bhattacharyya μ ν ^ 2 ≤ 1 - dist μ ν ^ 2 := bhattacharyya_sq_le_one_sub_dist_sq μ ν
  have hexp1 : 1 - dist μ ν ^ 2 ≤ Real.exp (-(dist μ ν ^ 2)) := by
    linarith [Real.add_one_le_exp (-(dist μ ν ^ 2))]
  have hexp2 : Real.exp (-(dist μ ν ^ 2)) = Real.exp (-(dist μ ν ^ 2) / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le (hsq.trans (hexp1.trans_eq hexp2))

/-- **Sharp direct-product lower bound**: `k` independent draws from `μ` and `ν` satisfy
`1 - Real.exp (-((k : ℝ) * dist μ ν ^ 2) / 2) ≤ dist (iid μ k) (iid ν k)`. -/
theorem one_sub_exp_le_dist_iid {α : Type*} [Fintype α] (μ ν : PMF α) (k : ℕ) :
    1 - Real.exp (-((k : ℝ) * dist μ ν ^ 2) / 2) ≤ dist (iid μ k) (iid ν k) := by
  have hbc : bhattacharyya (iid μ k) (iid ν k) ≤ Real.exp (-((k : ℝ) * dist μ ν ^ 2) / 2) := by
    rw [bhattacharyya_iid]
    calc
      bhattacharyya μ ν ^ k ≤ Real.exp (-(dist μ ν ^ 2) / 2) ^ k :=
        pow_le_pow_left₀ (bhattacharyya_nonneg μ ν) (bhattacharyya_le_exp_neg_dist_sq_div_two μ ν) k
      _ = Real.exp (-((k : ℝ) * dist μ ν ^ 2) / 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have hhell : 1 - bhattacharyya (iid μ k) (iid ν k) ≤ dist (iid μ k) (iid ν k) := by
    simpa only [hellingerSq_eq_one_sub_bhattacharyya] using hellingerSq_le_dist (iid μ k) (iid ν k)
  linarith

/-- **Direct-product sandwich**: `k` independent draws from `μ` and `ν` have statistical distance
between `1 - Real.exp (-((k : ℝ) * dist μ ν ^ 2) / 2)` and `(k : ℝ) * dist μ ν`. -/
theorem dist_iid_sandwich {α : Type*} [Fintype α] (μ ν : PMF α) (k : ℕ) :
    1 - Real.exp (-((k : ℝ) * dist μ ν ^ 2) / 2) ≤ dist (iid μ k) (iid ν k) ∧
      dist (iid μ k) (iid ν k) ≤ (k : ℝ) * dist μ ν :=
  ⟨one_sub_exp_le_dist_iid μ ν k, dist_iid_le μ ν k⟩

end DirectProduct

/-! ### 2. Circuit-Pair Operations on `SDInstance` -/

section CircuitOps

/-- Post-compose both circuits of an `SDInstance` with a common De Morgan circuit `D`. -/
@[expose]
def sdInstanceComp (x : SDInstance) {p : ℕ} (D : Circuit Boolean.signature x.outputs p) :
    SDInstance :=
  ⟨x.inputs, p, D.comp x.left, D.comp x.right⟩

@[simp]
theorem sdInstanceComp_inputs (x : SDInstance) {p : ℕ}
    (D : Circuit Boolean.signature x.outputs p) :
    (sdInstanceComp x D).inputs = x.inputs :=
  rfl

@[simp]
theorem sdInstanceComp_outputs (x : SDInstance) {p : ℕ}
    (D : Circuit Boolean.signature x.outputs p) :
    (sdInstanceComp x D).outputs = p :=
  rfl

@[simp]
theorem sdInstanceComp_left (x : SDInstance) {p : ℕ}
    (D : Circuit Boolean.signature x.outputs p) :
    (sdInstanceComp x D).left = D.comp x.left :=
  rfl

@[simp]
theorem sdInstanceComp_right (x : SDInstance) {p : ℕ}
    (D : Circuit Boolean.signature x.outputs p) :
    (sdInstanceComp x D).right = D.comp x.right :=
  rfl

/-- **Circuit data-processing inequality**: post-composing both circuits of an `SDInstance` with a
common circuit `D` does not increase statistical distance. -/
theorem sdInstanceComp_distance_le (x : SDInstance) {p : ℕ}
    (D : Circuit Boolean.signature x.outputs p) :
    (sdInstanceComp x D).distance ≤ x.distance := by
  change dist ((D.comp x.left).outputDist Boolean.interpretation)
      ((D.comp x.right).outputDist Boolean.interpretation) ≤
    dist (x.left.outputDist Boolean.interpretation) (x.right.outputDist Boolean.interpretation)
  rw [Circuit.outputDist_comp, Circuit.outputDist_comp]
  exact dist_map_le _ _ (D.eval Boolean.interpretation)

/-- Form `k` independent disjoint-input copies of both circuits in an `SDInstance`. -/
@[expose]
def sdInstanceReplicate (x : SDInstance) (k : ℕ) : SDInstance :=
  ⟨k * x.inputs, k * x.outputs, x.left.replicate k, x.right.replicate k⟩

@[simp]
theorem sdInstanceReplicate_inputs (x : SDInstance) (k : ℕ) :
    (sdInstanceReplicate x k).inputs = k * x.inputs :=
  rfl

@[simp]
theorem sdInstanceReplicate_outputs (x : SDInstance) (k : ℕ) :
    (sdInstanceReplicate x k).outputs = k * x.outputs :=
  rfl

@[simp]
theorem sdInstanceReplicate_left (x : SDInstance) (k : ℕ) :
    (sdInstanceReplicate x k).left = x.left.replicate k :=
  rfl

@[simp]
theorem sdInstanceReplicate_right (x : SDInstance) (k : ℕ) :
    (sdInstanceReplicate x k).right = x.right.replicate k :=
  rfl

/-- The statistical distance of `sdInstanceReplicate x k` equals the statistical distance between
the `k`-fold independent products of the output distributions of `x.left` and `x.right`. -/
theorem sdInstanceReplicate_distance (x : SDInstance) (k : ℕ) :
    (sdInstanceReplicate x k).distance =
      dist (iid (x.left.outputDist Boolean.interpretation) k)
        (iid (x.right.outputDist Boolean.interpretation) k) := by
  change dist ((x.left.replicate k).outputDist Boolean.interpretation)
      ((x.right.replicate k).outputDist Boolean.interpretation) = _
  rw [Circuit.outputDist_replicate, Circuit.outputDist_replicate]
  exact dist_map_of_injective _ _
    (Cslib.BitString.blocksEquiv (m := k) (k := x.outputs) (α := Bool)).symm.injective

/-- Two-sided direct-product bounds for `sdInstanceReplicate x k`. -/
theorem sdInstanceReplicate_distance_bounds (x : SDInstance) (k : ℕ) :
    1 - Real.exp (-((k : ℝ) * x.distance ^ 2) / 2) ≤ (sdInstanceReplicate x k).distance ∧
      (sdInstanceReplicate x k).distance ≤ (k : ℝ) * x.distance := by
  rw [sdInstanceReplicate_distance]
  exact dist_iid_sandwich _ _ k

/-- High-distance preservation under `xorMix`: if `1 - ε ≤ dist p₀ p₁` with `ε ∈ [0, 1]` and
`k ≠ 0`, then `1 - (k : ℝ) * ε ≤ dist (xorMix p₀ p₁ k false) (xorMix p₀ p₁ k true)`. -/
theorem one_sub_mul_le_dist_xorMix {α : Type*} [Fintype α] (p₀ p₁ : PMF α) {k : ℕ}
    (hk : k ≠ 0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (h : 1 - ε ≤ dist p₀ p₁) :
    1 - (k : ℝ) * ε ≤ dist (xorMix p₀ p₁ k false) (xorMix p₀ p₁ k true) := by
  have _ := hε0
  rw [dist_xorMix p₀ p₁ hk]
  calc
    1 - (k : ℝ) * ε = 1 + (k : ℝ) * (-ε) := by ring
    _ ≤ (1 + (-ε)) ^ k := one_add_mul_le_pow (by linarith) k
    _ = (1 - ε) ^ k := by ring_nf
    _ ≤ dist p₀ p₁ ^ k := pow_le_pow_left₀ (by linarith) h k

/-- Apply the `(j + 1)`-coordinate XOR-pair construction to an `SDInstance`. -/
@[expose]
def sdInstanceXorMix (x : SDInstance) (j : ℕ) : SDInstance :=
  ⟨j + (j + 1) * x.inputs, (j + 1) * x.outputs,
    Boolean.xorMixCircuit x.left x.right j false,
    Boolean.xorMixCircuit x.left x.right j true⟩

@[simp]
theorem sdInstanceXorMix_inputs (x : SDInstance) (j : ℕ) :
    (sdInstanceXorMix x j).inputs = j + (j + 1) * x.inputs :=
  rfl

@[simp]
theorem sdInstanceXorMix_outputs (x : SDInstance) (j : ℕ) :
    (sdInstanceXorMix x j).outputs = (j + 1) * x.outputs :=
  rfl

@[simp]
theorem sdInstanceXorMix_left (x : SDInstance) (j : ℕ) :
    (sdInstanceXorMix x j).left = Boolean.xorMixCircuit x.left x.right j false :=
  rfl

@[simp]
theorem sdInstanceXorMix_right (x : SDInstance) (j : ℕ) :
    (sdInstanceXorMix x j).right = Boolean.xorMixCircuit x.left x.right j true :=
  rfl

/-- **Exact XOR-pair distance**: `(sdInstanceXorMix x j).distance = x.distance ^ (j + 1)`. -/
theorem sdInstanceXorMix_distance (x : SDInstance) (j : ℕ) :
    (sdInstanceXorMix x j).distance = x.distance ^ (j + 1) := by
  change dist ((Boolean.xorMixCircuit x.left x.right j false).outputDist Boolean.interpretation)
      ((Boolean.xorMixCircuit x.left x.right j true).outputDist Boolean.interpretation) = _
  rw [Boolean.outputDist_xorMixCircuit, Boolean.outputDist_xorMixCircuit,
    dist_map_of_injective _ _
      (Cslib.BitString.blocksEquiv (m := j + 1) (k := x.outputs) (α := Bool)).symm.injective,
    dist_xorMix _ _ (Nat.succ_ne_zero j)]
  rfl

/-- Low-distance amplification for `sdInstanceXorMix`: if `x.distance ≤ β`, then
`(sdInstanceXorMix x j).distance ≤ β ^ (j + 1)`. -/
theorem sdInstanceXorMix_distance_le_pow (x : SDInstance) (j : ℕ) {β : ℝ} (h : x.distance ≤ β) :
    (sdInstanceXorMix x j).distance ≤ β ^ (j + 1) := by
  rw [sdInstanceXorMix_distance]
  exact pow_le_pow_left₀ x.distance_nonneg h (j + 1)

/-- High-distance preservation for `sdInstanceXorMix`: if `1 - ε ≤ x.distance` with `ε ∈ [0, 1]`,
then `1 - ((j + 1 : ℕ) : ℝ) * ε ≤ (sdInstanceXorMix x j).distance`. -/
theorem one_sub_mul_le_sdInstanceXorMix_distance (x : SDInstance) (j : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (h : 1 - ε ≤ x.distance) :
    1 - ((j + 1 : ℕ) : ℝ) * ε ≤ (sdInstanceXorMix x j).distance := by
  have _ := hε0
  rw [sdInstanceXorMix_distance]
  calc
    1 - ((j + 1 : ℕ) : ℝ) * ε = 1 + ((j + 1 : ℕ) : ℝ) * (-ε) := by ring
    _ ≤ (1 + (-ε)) ^ (j + 1) := one_add_mul_le_pow (by linarith) (j + 1)
    _ = (1 - ε) ^ (j + 1) := by ring_nf
    _ ≤ x.distance ^ (j + 1) := pow_le_pow_left₀ (by linarith) h (j + 1)

end CircuitOps

/-! ### 3. Sharp Hellinger Polarization and Polynomial-Time Polarization -/

section Polarization

/-- **Sharp polarization lower bound**: for `lam ≠ 0` and `k ≠ 0`, the polarized distributions
satisfy `1 - (k : ℝ) * Real.exp (-((ell : ℝ) * dist p₀ p₁ ^ (2 * lam)) / 2) ≤
dist (polarize p₀ p₁ lam ell k false) (polarize p₀ p₁ lam ell k true)`. -/
theorem one_sub_mul_exp_le_dist_polarize {Ω : Type*} [Fintype Ω] (p₀ p₁ : PMF Ω) {lam : ℕ}
    (hlam : lam ≠ 0) (ell : ℕ) {k : ℕ} (hk : k ≠ 0) :
    1 - (k : ℝ) * Real.exp (-((ell : ℝ) * dist p₀ p₁ ^ (2 * lam)) / 2) ≤
      dist (polarize p₀ p₁ lam ell k false) (polarize p₀ p₁ lam ell k true) := by
  have hmid : 1 - Real.exp (-((ell : ℝ) * dist p₀ p₁ ^ (2 * lam)) / 2) ≤
      dist (iid (xorMix p₀ p₁ lam false) ell) (iid (xorMix p₀ p₁ lam true) ell) := by
    have h := one_sub_exp_le_dist_iid (xorMix p₀ p₁ lam false) (xorMix p₀ p₁ lam true) ell
    rwa [dist_xorMix p₀ p₁ hlam, ← pow_mul, mul_comm lam 2] at h
  have hexp_le : Real.exp (-((ell : ℝ) * dist p₀ p₁ ^ (2 * lam)) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ (ell : ℝ) * dist p₀ p₁ ^ (2 * lam) := by positivity
    linarith
  exact one_sub_mul_le_dist_xorMix
    (iid (xorMix p₀ p₁ lam false) ell) (iid (xorMix p₀ p₁ lam true) ell)
    hk (Real.exp_pos _).le hexp_le hmid

/-- **Polynomial-time Sahai–Vadhan polarization**: for constant thresholds `0 ≤ β < α ^ 2 ≤ 1`,
there exists a polynomial-time map `f : SDInstance × ℕ → SDInstance` (with error parameter `r` in
unary) mapping yes-instances of `StatisticalDifference α β` to distance at least `1 - 2 ^ (-r)` and
no-instances to distance at most `2 ^ (-r)`. -/
theorem exists_polyTime_polarize_statisticalDifference {α β : ℝ} (hβ : 0 ≤ β)
    (hβα : β < α ^ 2) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ f : SDInstance × ℕ → SDInstance,
      ComputableInPolyTime f (encPair encSDInstance encUnary) encSDInstance ∧
      ∀ (x : SDInstance) (r : ℕ),
        (x ∈ (StatisticalDifference α β).yes → 1 - (2 : ℝ) ^ (-(r : ℤ)) ≤ (f (x, r)).distance) ∧
        (x ∈ (StatisticalDifference α β).no → (f (x, r)).distance ≤ (2 : ℝ) ^ (-(r : ℤ))) := by
  obtain ⟨f, hf, hdist⟩ := SDInstance.exists_computableInPolyTime_polarize_unary hβ hβα hα hα1
  have hβα' : β < α := hβα.trans_le (pow_le_of_le_one hα hα1 two_ne_zero)
  refine ⟨f, hf, fun x r => ⟨fun hyes => ?_, fun hno => ?_⟩⟩
  · have h1 := (hdist x r).1 (mem_yes_statisticalDifference.mp hyes)
    have hpow : (1 / 2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
      have hhalf : (2 : ℝ) ^ (-(r : ℤ)) = (1 / 2 : ℝ) ^ r := by
        rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
      rw [hhalf, pow_succ]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ r := by positivity
      linarith
    linarith
  · have h2 := (hdist x r).2 ((mem_no_statisticalDifference hβα').mp hno)
    have hpow : (1 / 2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
      have hhalf : (2 : ℝ) ^ (-(r : ℤ)) = (1 / 2 : ℝ) ^ r := by
        rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
      rw [hhalf, pow_succ]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ r := by positivity
      linarith
    exact h2.trans hpow

/-- **Promise-problem mapping form of polynomial-time polarization**: for constant thresholds
`0 ≤ β < α ^ 2 ≤ 1`, there exists a polynomial-time map `f : SDInstance × ℕ → SDInstance` such
that for every `r ≥ 2`, `fun x => f (x, r)` maps `(StatisticalDifference α β).yes` into
`(StatisticalDifference (1 - 2 ^ (-r)) (2 ^ (-r))).yes` and `(StatisticalDifference α β).no` into
`(StatisticalDifference (1 - 2 ^ (-r)) (2 ^ (-r))).no`. -/
theorem exists_polyTime_polarize_mapsTo_statisticalDifference {α β : ℝ} (hβ : 0 ≤ β)
    (hβα : β < α ^ 2) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ f : SDInstance × ℕ → SDInstance,
      ComputableInPolyTime f (encPair encSDInstance encUnary) encSDInstance ∧
      ∀ r : ℕ, 2 ≤ r →
        Set.MapsTo (fun x => f (x, r))
          (StatisticalDifference α β).yes
          (StatisticalDifference (1 - (2 : ℝ) ^ (-(r : ℤ))) ((2 : ℝ) ^ (-(r : ℤ)))).yes ∧
        Set.MapsTo (fun x => f (x, r))
          (StatisticalDifference α β).no
          (StatisticalDifference (1 - (2 : ℝ) ^ (-(r : ℤ))) ((2 : ℝ) ^ (-(r : ℤ)))).no := by
  obtain ⟨f, hf, hdist⟩ := exists_polyTime_polarize_statisticalDifference hβ hβα hα hα1
  refine ⟨f, hf, fun r hr => ⟨fun x hx => (hdist x r).1 hx, fun x hx => ?_⟩⟩
  have hpow_le : (2 : ℝ) ^ (-(r : ℤ)) ≤ 1 / 4 := by
    have hhalf : (2 : ℝ) ^ (-(r : ℤ)) = (1 / 2 : ℝ) ^ r := by
      rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
    rw [hhalf]
    calc
      (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
      _ = 1 / 4 := by norm_num
  have hgap : (2 : ℝ) ^ (-(r : ℤ)) < 1 - (2 : ℝ) ^ (-(r : ℤ)) := by linarith
  exact (mem_no_statisticalDifference hgap).2 ((hdist x r).2 hx)

end Polarization

/-! ### 4. Private Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private example :
    let id1 : Circuit Boolean.signature 1 1 := Circuit.id Boolean.signature 1
    let constFalse1 : Circuit Boolean.signature 1 1 :=
      Circuit.oneGate (Boolean.Op.const false) Fin.elim0
    let constTrue1 : Circuit Boolean.signature 1 1 :=
      Circuit.oneGate (Boolean.Op.const true) Fin.elim0
    let x0 : SDInstance := ⟨1, 1, id1, id1⟩
    let x1 : SDInstance := ⟨1, 1, constFalse1, constTrue1⟩
    x0.distance = 0 ∧ x1.distance = 1 := by
  intro id1 constFalse1 constTrue1 x0 x1
  refine ⟨dist_self _, ?_⟩
  change dist (constFalse1.outputDist Boolean.interpretation)
      (constTrue1.outputDist Boolean.interpretation) = 1
  rw [dist_eq_one_of_disjoint_support]
  rw [Set.disjoint_left]
  intro a ha b
  simp only [Circuit.outputDist, PMF.mem_support_map_iff] at ha b
  obtain ⟨u, _, rfl⟩ := ha
  obtain ⟨v, _, hEq⟩ := b
  have h0 := congrFun hEq 0
  change true = false at h0
  exact Bool.false_ne_true h0.symm

private example :
    let id1 : Circuit Boolean.signature 1 1 := Circuit.id Boolean.signature 1
    let constFalse1 : Circuit Boolean.signature 1 1 :=
      Circuit.oneGate (Boolean.Op.const false) Fin.elim0
    let x : SDInstance := ⟨1, 1, id1, constFalse1⟩
    x.distance = 1 / 2 ∧
      (sdInstanceReplicate x 2).distance = 3 / 4 ∧
      (sdInstanceXorMix x 1).distance = 1 / 4 ∧
      1 / 2 < (sdInstanceReplicate x 2).distance ∧
      (sdInstanceXorMix x 1).distance < 1 / 2 := by
  intro id1 constFalse1 x
  have hid_eval : id1.eval Boolean.interpretation = id := by
    ext u i; rfl
  have hid_pmf : id1.outputDist Boolean.interpretation = uniformOfFintype (Cslib.BitString 1) := by
    rw [Circuit.outputDist, hid_eval, PMF.map_id]
  let b0 : Cslib.BitString 1 := fun _ => false
  let b1 : Cslib.BitString 1 := fun _ => true
  have hcf_eval : constFalse1.eval Boolean.interpretation = Function.const _ b0 := by
    ext u i; rfl
  have hcf_pmf : constFalse1.outputDist Boolean.interpretation = PMF.pure b0 := by
    rw [Circuit.outputDist, hcf_eval, PMF.map_const]
  have hdist_x : x.distance = 1 / 2 := by
    change dist (id1.outputDist Boolean.interpretation)
        (constFalse1.outputDist Boolean.interpretation) = 1 / 2
    rw [dist_eq, hid_pmf, hcf_pmf]
    have hsum :
        ∑ a : Cslib.BitString 1,
            |(uniformOfFintype (Cslib.BitString 1) a).toReal - (PMF.pure b0 a).toReal| = 1 := by
      have huniv : (Finset.univ : Finset (Cslib.BitString 1)) = {b0, b1} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases h0 : f 0
        · left; ext i; fin_cases i; exact h0
        · right; ext i; fin_cases i; exact h0
      have hne : b0 ≠ b1 := by
        intro h
        have := congrFun h 0
        simp [b0, b1] at this
      rw [huniv, Finset.sum_pair hne]
      have hid : ∀ a : Cslib.BitString 1,
          (uniformOfFintype (Cslib.BitString 1) a).toReal = 1 / 2 := by
        intro a
        rw [uniformOfFintype_apply]
        simp [Fintype.card_bool]
      have hcf0 : (PMF.pure b0 b0).toReal = 1 := by simp
      have hcf1 : (PMF.pure b0 b1).toReal = 0 := by simp [PMF.pure_apply, hne.symm]
      rw [hid b0, hid b1, hcf0, hcf1]
      norm_num
    rw [hsum]
  have hrep : (sdInstanceReplicate x 2).distance = 3 / 4 := by
    rw [sdInstanceReplicate_distance, hid_pmf, hcf_pmf, dist_eq]
    have h1 : ∀ v : Fin 2 → Cslib.BitString 1,
        (iid (uniformOfFintype (Cslib.BitString 1)) 2 v).toReal = 1 / 4 := by
      intro v
      rw [iid_apply, ENNReal.toReal_prod]
      have hcoord : ∀ i : Fin 2,
          (uniformOfFintype (Cslib.BitString 1) (v i)).toReal = 1 / 2 := by
        intro i
        rw [uniformOfFintype_apply]
        simp [Fintype.card_bool]
      simp_rw [hcoord]
      norm_num
    let v0 : Fin 2 → Cslib.BitString 1 := fun _ => b0
    have h2 : ∀ v : Fin 2 → Cslib.BitString 1,
        (iid (PMF.pure b0) 2 v).toReal = if v = v0 then 1 else 0 := by
      intro v
      rw [iid_apply]
      by_cases hv : v = v0
      · subst hv
        simp [v0]
      · have hex : ∃ i : Fin 2, v i ≠ b0 := by
          by_contra hall
          push Not at hall
          exact hv (funext hall)
        obtain ⟨i0, hi0⟩ := hex
        have hprod0 : (∏ i : Fin 2, PMF.pure b0 (v i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [PMF.pure_apply, hi0])
        rw [hprod0, ite_eq_right_iff.mpr (fun h => absurd h hv)]
        simp
    have hsum :
        ∑ v : Fin 2 → Cslib.BitString 1,
            |(iid (uniformOfFintype (Cslib.BitString 1)) 2 v).toReal -
              (iid (PMF.pure b0) 2 v).toReal| = 3 / 2 := by
      have hterm : ∀ v : Fin 2 → Cslib.BitString 1,
          |(iid (uniformOfFintype (Cslib.BitString 1)) 2 v).toReal -
            (iid (PMF.pure b0) 2 v).toReal| =
            (if v = v0 then 1 / 2 else 0) + 1 / 4 := by
        intro v
        rw [h1 v, h2 v]
        split_ifs <;> norm_num
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul]
      norm_num
    rw [hsum]
    norm_num
  have hxor : (sdInstanceXorMix x 1).distance = 1 / 4 := by
    rw [sdInstanceXorMix_distance, hdist_x]
    norm_num
  refine ⟨hdist_x, hrep, hxor, ?_, ?_⟩ <;> linarith

private example :
    (StatisticalDifference (1 - (2 : ℝ) ^ (-(1 : ℤ))) ((2 : ℝ) ^ (-(1 : ℤ)))).no = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  rw [StatisticalDifference, PromiseProblem.mem_no_gapMax] at hx
  norm_num at hx

end Witnesses

end PaperLib.Computability.Complexity
