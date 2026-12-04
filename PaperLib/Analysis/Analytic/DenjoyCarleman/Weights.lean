/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Denjoy–Carleman Weights, Smoothness Classes, Bang Degree, and Associated Functions

This module develops the foundational theory of Denjoy–Carleman weight sequences, quasianalyticity
criteria, $(\mu^{|N}, M_0)$-smoothness and Denjoy–Carleman classes on real intervals,
almost-increasing normalized root sequences, the Bang complexity degree $N(\mu, M_0, a, b)$, and
the associated function $\omega_M(t)$.

## Main definitions

* **Admissible & quasianalytic weights**: `PaperLib.DenjoyCarleman.IsAdmissibleWeight`,
  `PaperLib.DenjoyCarleman.weightSeq`, `PaperLib.DenjoyCarleman.IsQuasianalyticWeight`.
* **Smoothness classes**: `PaperLib.DenjoyCarleman.IsWeightSmoothOn`,
  `PaperLib.DenjoyCarleman.IsDenjoyCarlemanOn`.
* **Almost-increasing root sequences**: `PaperLib.DenjoyCarleman.factorialWeightSeq`,
  `PaperLib.DenjoyCarleman.normalizedRootSeq`, `PaperLib.DenjoyCarleman.IsAlmostIncreasingRoot`.
* **Bang degree & $\eta_\mu$**: `PaperLib.DenjoyCarleman.bangStartIndex`,
  `PaperLib.DenjoyCarleman.IsBangAdmissible`, `PaperLib.DenjoyCarleman.bangDegree`,
  `PaperLib.DenjoyCarleman.bangEta`.
* **Associated function $\omega_M$**: `PaperLib.DenjoyCarleman.associatedFun`.

## Main results

* **Admissible & quasianalytic weights**: `PaperLib.DenjoyCarleman.weightSeq_sq_le`,
  `PaperLib.DenjoyCarleman.isQuasianalyticWeight_iff_not_summable`,
  `PaperLib.DenjoyCarleman.isQuasianalyticWeight_iff_unbounded`,
  `PaperLib.DenjoyCarleman.isQuasianalyticWeight_id`,
  `PaperLib.DenjoyCarleman.not_isQuasianalyticWeight_sq`.
* **Smoothness classes**: `PaperLib.DenjoyCarleman.isDenjoyCarlemanOn_iff`,
  `PaperLib.DenjoyCarleman.isDenjoyCarlemanOn_iff_one`.
* **Almost-increasing root sequences**: `PaperLib.DenjoyCarleman.prod_factorialWeightSeq_le`,
  `PaperLib.DenjoyCarleman.prod_factorialWeightSeq_le_of_one`,
  `PaperLib.DenjoyCarleman.prod_factorialWeightSeq_le_pow_card`,
  `PaperLib.DenjoyCarleman.exists_counterexample_prod_factorialWeightSeq_pow_card`,
  `PaperLib.DenjoyCarleman.isAlmostIncreasingRoot_one_of_monotone_div`.
* **Bang degree & $\eta_\mu$**: `PaperLib.DenjoyCarleman.isBangAdmissible_of_quasianalytic`,
  `PaperLib.DenjoyCarleman.bangDegree_eq_two_mul_iff`,
  `PaperLib.DenjoyCarleman.isBangAdmissible_scale_iff`,
  `PaperLib.DenjoyCarleman.bangDegree_scale`, `PaperLib.DenjoyCarleman.bangDegree_mono_a`,
  `PaperLib.DenjoyCarleman.bangDegree_anti_b`, `PaperLib.DenjoyCarleman.bangDegree_mono_M₀`,
  `PaperLib.DenjoyCarleman.bangDegree_mono_weight`, `PaperLib.DenjoyCarleman.bangEta_eq_ceil`,
  `PaperLib.DenjoyCarleman.bangEta_mono`, `PaperLib.DenjoyCarleman.bangEta_mono_weight`.
* **Associated function $\omega_M$**: `PaperLib.DenjoyCarleman.bddAbove_associatedFun_set`,
  `PaperLib.DenjoyCarleman.associatedFun_nonneg`,
  `PaperLib.DenjoyCarleman.pow_div_exp_associatedFun_le`,
  `PaperLib.DenjoyCarleman.associatedFun_mono`,
  `PaperLib.DenjoyCarleman.log_isLittleO_associatedFun`,
  `PaperLib.DenjoyCarleman.associatedFun_isBigO_id_of_analytic`,
  `PaperLib.DenjoyCarleman.associatedFun_isLittleO_id_of_tendsto_div`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics in
  Mathematics, Springer, 2003, doi:10.1007/978-3-642-61497-2.
* S. G. Krantz and H. R. Parks, *A Primer of Real Analytic Functions*, Birkhäuser, 2002,
  doi:10.1007/978-0-8176-8134-0.
* V. Thilliez, "On quasianalytic local rings", *Expositiones Mathematicae* 26 (2008), no. 1,
  1–23, doi:10.1016/j.exmath.2007.04.001.
* E. Bierstone and P. D. Milman, "Resolution of singularities in Denjoy–Carleman classes",
  *Selecta Mathematica* 10 (2004), 1–28, doi:10.1007/s00029-004-0327-0.
-/

public section

open Filter Finset Asymptotics

namespace PaperLib.DenjoyCarleman

/-! ### 1. Admissible and Quasianalytic Weights -/

/-- An admissible Denjoy–Carleman weight is a sequence $\mu : \mathbb{N} \to \mathbb{R}$ that is
strictly positive and nondecreasing on indices $j \ge 1$. -/
@[expose] def IsAdmissibleWeight (μ : ℕ → ℝ) : Prop :=
  (∀ j, 1 ≤ j → 0 < μ j) ∧ ∀ i j, 1 ≤ i → i ≤ j → μ i ≤ μ j

/-- Definitional unfolding of `IsAdmissibleWeight`. -/
lemma isAdmissibleWeight_def (μ : ℕ → ℝ) :
    IsAdmissibleWeight μ ↔
      (∀ j, 1 ≤ j → 0 < μ j) ∧ ∀ i j, 1 ≤ i → i ≤ j → μ i ≤ μ j :=
  Iff.rfl

@[grind =]
lemma isAdmissibleWeight_iff (μ : ℕ → ℝ) :
    IsAdmissibleWeight μ ↔
      (∀ j, 1 ≤ j → 0 < μ j) ∧ ∀ i j, 1 ≤ i → i ≤ j → μ i ≤ μ j :=
  Iff.rfl

lemma IsAdmissibleWeight.pos {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ) {j : ℕ} (hj : 1 ≤ j) :
    0 < μ j :=
  hμ.1 j hj

lemma IsAdmissibleWeight.nonneg {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ) {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ μ j :=
  (hμ.pos hj).le

lemma IsAdmissibleWeight.mono {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) : μ i ≤ μ j :=
  hμ.2 i j hi hij

/-- Scaling an admissible weight by a positive factor $r > 0$ yields an admissible weight. -/
lemma IsAdmissibleWeight.scale {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ) {r : ℝ} (hr : 0 < r) :
    IsAdmissibleWeight (fun j ↦ r * μ j) :=
  ⟨fun _ hj ↦ mul_pos hr (hμ.pos hj),
    fun _ _ hi hij ↦ mul_le_mul_of_nonneg_left (hμ.mono hi hij) hr.le⟩

lemma isAdmissibleWeight_scale_iff {μ : ℕ → ℝ} {r : ℝ} (hr : 0 < r) :
    IsAdmissibleWeight (fun j ↦ r * μ j) ↔ IsAdmissibleWeight μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.scale hr⟩
  have hinv : 0 < r⁻¹ := inv_pos.mpr hr
  have h' := h.scale hinv
  have heq : (fun j ↦ r⁻¹ * (r * μ j)) = μ := by
    ext j; field_simp
  rwa [heq] at h'

/-- Positive witness: the analytic weight $\mu(j) = j$ is admissible. -/
lemma isAdmissibleWeight_id : IsAdmissibleWeight (fun j : ℕ ↦ (j : ℝ)) :=
  ⟨fun _ hj ↦ Nat.cast_pos.mpr (by omega), fun _ _ _ hij ↦ Nat.cast_le.mpr hij⟩

/-- Positive witness: the quadratic weight $\mu(j) = j^2$ is admissible. -/
lemma isAdmissibleWeight_sq : IsAdmissibleWeight (fun j : ℕ ↦ ((j : ℝ) ^ 2)) :=
  ⟨fun _ hj ↦ sq_pos_of_pos (Nat.cast_pos.mpr (by omega)),
    fun i j _ hij ↦ by
      have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hle : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      nlinarith⟩

/-- Negative witness: the constant zero sequence is not an admissible weight. -/
lemma not_isAdmissibleWeight_zero : ¬ IsAdmissibleWeight (fun _ : ℕ ↦ (0 : ℝ)) := by
  intro h
  exact lt_irrefl 0 (h.pos le_rfl)

/-- Negative witness: a strictly decreasing positive sequence $j \mapsto (j : \mathbb{R})^{-1}$ is
not an admissible weight. -/
lemma not_isAdmissibleWeight_inv : ¬ IsAdmissibleWeight (fun j : ℕ ↦ (j : ℝ)⁻¹) := by
  intro h
  have h12 := h.mono (i := 1) (j := 2) le_rfl (by omega)
  norm_num at h12

/-- The multiplicative weight sequence $M_j = M_0 \prod_{i=1}^j \mu_i$ generated by $(\mu, M_0)$. -/
@[expose] def weightSeq (μ : ℕ → ℝ) (M₀ : ℝ) (j : ℕ) : ℝ :=
  M₀ * ∏ i ∈ Finset.Icc 1 j, μ i

/-- Definitional unfolding of `weightSeq`. -/
lemma weightSeq_def (μ : ℕ → ℝ) (M₀ : ℝ) (j : ℕ) :
    weightSeq μ M₀ j = M₀ * ∏ i ∈ Finset.Icc 1 j, μ i :=
  rfl

@[simp, grind =]
lemma weightSeq_zero (μ : ℕ → ℝ) (M₀ : ℝ) : weightSeq μ M₀ 0 = M₀ := by
  simp [weightSeq]

@[simp, grind =]
lemma weightSeq_succ (μ : ℕ → ℝ) (M₀ : ℝ) (j : ℕ) :
    weightSeq μ M₀ (j + 1) = weightSeq μ M₀ j * μ (j + 1) := by
  rw [weightSeq, weightSeq, mul_assoc]
  congr 1
  have hsub : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsub, Finset.prod_insert (by simp)]
  ring

lemma weightSeq_one (μ : ℕ → ℝ) (M₀ : ℝ) : weightSeq μ M₀ 1 = M₀ * μ 1 := by
  simp [weightSeq_succ]

lemma weightSeq_pos {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ) {M₀ : ℝ} (hM₀ : 0 < M₀) (j : ℕ) :
    0 < weightSeq μ M₀ j := by
  rw [weightSeq]
  exact mul_pos hM₀ (Finset.prod_pos fun i hi ↦ hμ.pos (Finset.mem_Icc.mp hi).1)

lemma weightSeq_nonneg {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (j : ℕ) :
    0 ≤ weightSeq μ M₀ j := by
  rw [weightSeq]
  exact mul_nonneg hM₀ (Finset.prod_nonneg fun i hi ↦ hμ.nonneg (Finset.mem_Icc.mp hi).1)

/-- Scaling formula: replacing $\mu$ by $r \mu$ and $M_0$ by $s M_0$ multiplies $M_j$ by $s r^j$. -/
lemma weightSeq_scale (μ : ℕ → ℝ) (M₀ r s : ℝ) (j : ℕ) :
    weightSeq (fun i ↦ r * μ i) (s * M₀) j = s * r ^ j * weightSeq μ M₀ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [weightSeq_succ, weightSeq_succ, ih]
    ring

lemma weightSeq_mul_left (μ : ℕ → ℝ) (M₀ : ℝ) (j : ℕ) :
    weightSeq μ M₀ j = M₀ * weightSeq μ 1 j := by
  simp [weightSeq]

lemma weightSeq_id (j : ℕ) : weightSeq (fun i : ℕ ↦ (i : ℝ)) 1 j = (j.factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [weightSeq_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

/-- Logarithmic convexity $M_j^2 \le M_{j-1} M_{j+1}$ for every $j \ge 1$ when $\mu$ is admissible
and $M_0 \ge 0$. -/
theorem weightSeq_sq_le {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    {j : ℕ} (hj : 1 ≤ j) :
    weightSeq μ M₀ j ^ 2 ≤ weightSeq μ M₀ (j - 1) * weightSeq μ M₀ (j + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [weightSeq_succ (j := k + 1), weightSeq_succ (j := k)]
  have hMk : 0 ≤ weightSeq μ M₀ k := weightSeq_nonneg hμ hM₀ k
  have hμ1 : 0 ≤ μ (k + 1) := hμ.nonneg (by omega)
  have hle : μ (k + 1) ≤ μ (k + 2) := hμ.mono (by omega) (by omega)
  calc
    (weightSeq μ M₀ k * μ (k + 1)) ^ 2
        = (weightSeq μ M₀ k ^ 2 * μ (k + 1)) * μ (k + 1) := by ring
    _ ≤ (weightSeq μ M₀ k ^ 2 * μ (k + 1)) * μ (k + 2) := by gcongr
    _ = weightSeq μ M₀ k * (weightSeq μ M₀ k * μ (k + 1) * μ (k + 2)) := by ring

/-- An admissible weight $\mu$ is quasianalytic if the reciprocal series $\sum_{j \ge 1} \mu_j^{-1}$
diverges to $+\infty$. -/
@[expose] def IsQuasianalyticWeight (μ : ℕ → ℝ) : Prop :=
  IsAdmissibleWeight μ ∧ Tendsto (fun n ↦ ∑ j ∈ Finset.Icc 1 n, (μ j)⁻¹) atTop atTop

/-- Definitional unfolding of `IsQuasianalyticWeight`. -/
lemma isQuasianalyticWeight_def (μ : ℕ → ℝ) :
    IsQuasianalyticWeight μ ↔
      IsAdmissibleWeight μ ∧ Tendsto (fun n ↦ ∑ j ∈ Finset.Icc 1 n, (μ j)⁻¹) atTop atTop :=
  Iff.rfl

@[simp, grind =]
lemma isQuasianalyticWeight_iff (μ : ℕ → ℝ) :
    IsQuasianalyticWeight μ ↔
      IsAdmissibleWeight μ ∧ Tendsto (fun n ↦ ∑ j ∈ Finset.Icc 1 n, (μ j)⁻¹) atTop atTop :=
  Iff.rfl

lemma IsQuasianalyticWeight.admissible {μ : ℕ → ℝ} (hμ : IsQuasianalyticWeight μ) :
    IsAdmissibleWeight μ :=
  hμ.1

lemma IsQuasianalyticWeight.tendsto_sum_inv {μ : ℕ → ℝ} (hμ : IsQuasianalyticWeight μ) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.Icc 1 n, (μ j)⁻¹) atTop atTop :=
  hμ.2

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ j ∈ Finset.range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsub, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]

private lemma monotone_sum_inv {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ) :
    Monotone (fun n ↦ ∑ j ∈ Finset.Icc 1 n, (μ j)⁻¹) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
  intro i hi _
  exact inv_nonneg.mpr (hμ.nonneg (Finset.mem_Icc.mp hi).1)

/-- For an admissible weight $\mu$, quasianalyticity is equivalent to the unboundedness of the
partial sums $\sum_{j=1}^n \mu_j^{-1}$. -/
theorem isQuasianalyticWeight_iff_unbounded {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ) :
    IsQuasianalyticWeight μ ↔ ∀ B : ℝ, ∃ n : ℕ, B < ∑ j ∈ Finset.Icc 1 n, (μ j)⁻¹ := by
  refine ⟨fun h B ↦ ?_, fun h ↦ ⟨hμ, ?_⟩⟩
  · have hev := h.2.eventually_gt_atTop B
    obtain ⟨n, hn⟩ := hev.exists
    exact ⟨n, hn⟩
  · rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨n, hn⟩ := h B
    refine ⟨n, fun m hm ↦ le_trans hn.le (monotone_sum_inv hμ hm)⟩

/-- For an admissible weight $\mu$, quasianalyticity is equivalent to non-summability of
$j \mapsto \mu_{j+1}^{-1}$. -/
theorem isQuasianalyticWeight_iff_not_summable {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ) :
    IsQuasianalyticWeight μ ↔ ¬ Summable (fun j : ℕ ↦ (μ (j + 1))⁻¹) := by
  have hnonneg : ∀ j : ℕ, 0 ≤ (μ (j + 1))⁻¹ := fun j ↦ inv_nonneg.mpr (hμ.nonneg (by omega))
  rw [isQuasianalyticWeight_iff_unbounded hμ]
  constructor
  · intro hunb hsum
    obtain ⟨n, hn⟩ := hunb (∑' j : ℕ, (μ (j + 1))⁻¹)
    rw [sum_Icc_one_eq_sum_range] at hn
    exact not_lt.mpr (hsum.sum_le_tsum (Finset.range n) (fun j _ ↦ hnonneg j)) hn
  · intro hnsum B
    by_contra hle
    push Not at hle
    apply hnsum
    refine summable_of_sum_range_le hnonneg (c := B) fun n ↦ ?_
    rw [← sum_Icc_one_eq_sum_range (fun j ↦ (μ j)⁻¹) n]
    exact hle n

/-- Scaling a quasianalytic weight by $r > 0$ preserves quasianalyticity. -/
lemma IsQuasianalyticWeight.scale {μ : ℕ → ℝ} (hμ : IsQuasianalyticWeight μ) {r : ℝ} (hr : 0 < r) :
    IsQuasianalyticWeight (fun j ↦ r * μ j) := by
  refine ⟨hμ.1.scale hr, ?_⟩
  have heq : (fun n ↦ ∑ j ∈ Finset.Icc 1 n, (r * μ j)⁻¹) =
      fun n ↦ r⁻¹ * ∑ j ∈ Finset.Icc 1 n, (μ j)⁻¹ := by
    ext n
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_inv]
  rw [heq]
  exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr hr) hμ.2

/-- Positive witness: the analytic weight $\mu(j) = j$ is quasianalytic (divergence of the harmonic
series). -/
theorem isQuasianalyticWeight_id : IsQuasianalyticWeight (fun j : ℕ ↦ (j : ℝ)) := by
  rw [isQuasianalyticWeight_iff_not_summable isAdmissibleWeight_id]
  intro hsum
  have h1 : Summable (fun j : ℕ ↦ ((j : ℝ))⁻¹) := by
    rw [← summable_nat_add_iff 1]
    simpa using hsum
  exact Real.not_summable_natCast_inv h1

/-- Negative witness: the Gevrey-2 weight $\mu(j) = j^2$ is admissible but not quasianalytic. -/
theorem not_isQuasianalyticWeight_sq : ¬ IsQuasianalyticWeight (fun j : ℕ ↦ ((j : ℝ) ^ 2)) := by
  rw [isQuasianalyticWeight_iff_not_summable isAdmissibleWeight_sq]
  push Not
  have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))
  rw [← summable_nat_add_iff 1] at h
  simpa using h

/-! ### 2. $(\mu^{|N}, M_0)$-Smoothness and Denjoy–Carleman Classes -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is $(\mu^{|N}, M_0)$-smooth on
$I \subseteq \mathbb{R}$ if $f$ is $C^N$ on $I$ and $|f^{(j)}_I(x)| \le M_j$ for all
$j \in \mathbb{N}$ with $j \le N$ and all $x \in I$. -/
@[expose] def IsWeightSmoothOn (μ : ℕ → ℝ) (M₀ : ℝ) (N : ℕ∞) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (N : WithTop ℕ∞) f I ∧
    ∀ j : ℕ, (j : ℕ∞) ≤ N → ∀ x ∈ I, |iteratedDerivWithin j f I x| ≤ weightSeq μ M₀ j

/-- Definitional unfolding of `IsWeightSmoothOn`. -/
lemma isWeightSmoothOn_def (μ : ℕ → ℝ) (M₀ : ℝ) (N : ℕ∞) (I : Set ℝ) (f : ℝ → ℝ) :
    IsWeightSmoothOn μ M₀ N I f ↔
      ContDiffOn ℝ (N : WithTop ℕ∞) f I ∧
        ∀ j : ℕ, (j : ℕ∞) ≤ N → ∀ x ∈ I, |iteratedDerivWithin j f I x| ≤ weightSeq μ M₀ j :=
  Iff.rfl

@[grind =]
lemma isWeightSmoothOn_iff (μ : ℕ → ℝ) (M₀ : ℝ) (N : ℕ∞) (I : Set ℝ) (f : ℝ → ℝ) :
    IsWeightSmoothOn μ M₀ N I f ↔
      ContDiffOn ℝ (N : WithTop ℕ∞) f I ∧
        ∀ j : ℕ, (j : ℕ∞) ≤ N → ∀ x ∈ I, |iteratedDerivWithin j f I x| ≤ weightSeq μ M₀ j :=
  Iff.rfl

lemma IsWeightSmoothOn.contDiffOn {μ : ℕ → ℝ} {M₀ : ℝ} {N : ℕ∞} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsWeightSmoothOn μ M₀ N I f) : ContDiffOn ℝ (N : WithTop ℕ∞) f I :=
  hf.1

lemma IsWeightSmoothOn.abs_iteratedDerivWithin_le {μ : ℕ → ℝ} {M₀ : ℝ} {N : ℕ∞} {I : Set ℝ}
    {f : ℝ → ℝ} (hf : IsWeightSmoothOn μ M₀ N I f) {j : ℕ} (hj : (j : ℕ∞) ≤ N) {x : ℝ}
    (hx : x ∈ I) : |iteratedDerivWithin j f I x| ≤ weightSeq μ M₀ j :=
  hf.2 j hj x hx

lemma IsWeightSmoothOn.of_le {μ : ℕ → ℝ} {M₀ : ℝ} {M N : ℕ∞} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsWeightSmoothOn μ M₀ N I f) (hMN : M ≤ N) : IsWeightSmoothOn μ M₀ M I f :=
  ⟨hf.1.of_le (WithTop.coe_le_coe.mpr hMN), fun j hj ↦ hf.2 j (hj.trans hMN)⟩

/-- A function $f : \mathbb{R} \to \mathbb{R}$ belongs to the Denjoy–Carleman class $C_M(I)$
generated by $(\mu, M_0)$ if there exist $C, \rho > 0$ such that $f$ is
$(\rho \mu^{|\infty}, C M_0)$-smooth on $I$. -/
@[expose] def IsDenjoyCarlemanOn (μ : ℕ → ℝ) (M₀ : ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ C > 0, ∃ ρ > 0, IsWeightSmoothOn (fun j ↦ ρ * μ j) (C * M₀) ⊤ I f

/-- Definitional unfolding of `IsDenjoyCarlemanOn`. -/
lemma isDenjoyCarlemanOn_def (μ : ℕ → ℝ) (M₀ : ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsDenjoyCarlemanOn μ M₀ I f ↔
      ∃ C > 0, ∃ ρ > 0, IsWeightSmoothOn (fun j ↦ ρ * μ j) (C * M₀) ⊤ I f :=
  Iff.rfl

/-- Characterization of the Denjoy–Carleman class $C_M(I)$ by explicit geometric derivative bounds
$|f^{(j)}_I(x)| \le C \rho^j M_j$. -/
@[grind =]
theorem isDenjoyCarlemanOn_iff (μ : ℕ → ℝ) (M₀ : ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsDenjoyCarlemanOn μ M₀ I f ↔
      ContDiffOn ℝ (⊤ : ℕ∞) f I ∧
        ∃ C > 0, ∃ ρ > 0, ∀ j : ℕ, ∀ x ∈ I,
          |iteratedDerivWithin j f I x| ≤ C * ρ ^ j * weightSeq μ M₀ j := by
  constructor
  · rintro ⟨C, hC, ρ, hρ, hcd, hbd⟩
    refine ⟨hcd, C, hC, ρ, hρ, fun j x hx ↦ ?_⟩
    have h := hbd j le_top x hx
    rwa [weightSeq_scale] at h
  · rintro ⟨hcd, C, hC, ρ, hρ, hbd⟩
    refine ⟨C, hC, ρ, hρ, hcd, fun j _ x hx ↦ ?_⟩
    rw [weightSeq_scale]
    exact hbd j x hx

/-- For any $M_0 > 0$, the Denjoy–Carleman class $C_{(\mu, M_0)}(I)$ is independent of the
positive normalization constant $M_0$ (it equals $C_{(\mu, 1)}(I)$). -/
theorem isDenjoyCarlemanOn_iff_one (μ : ℕ → ℝ) {M₀ : ℝ} (hM₀ : 0 < M₀) (I : Set ℝ) (f : ℝ → ℝ) :
    IsDenjoyCarlemanOn μ M₀ I f ↔ IsDenjoyCarlemanOn μ 1 I f := by
  rw [isDenjoyCarlemanOn_iff, isDenjoyCarlemanOn_iff]
  constructor <;> rintro ⟨hcd, C, hC, ρ, hρ, hbd⟩
  · refine ⟨hcd, C * M₀, mul_pos hC hM₀, ρ, hρ, fun j x hx ↦ ?_⟩
    have h := hbd j x hx
    rw [weightSeq_mul_left μ M₀ j] at h
    linarith
  · refine ⟨hcd, C / M₀, div_pos hC hM₀, ρ, hρ, fun j x hx ↦ ?_⟩
    have h := hbd j x hx
    calc
      |iteratedDerivWithin j f I x| ≤ C * ρ ^ j * weightSeq μ 1 j := h
      _ = C / M₀ * ρ ^ j * weightSeq μ M₀ j := by
          rw [weightSeq_mul_left μ M₀ j]; field_simp

/-- Positive witness: constant functions are $(\mu^{|N}, M_0)$-smooth whenever $|c| \le M_0$ and
$M_0 \ge 0$ for an admissible weight $\mu$. -/
lemma isWeightSmoothOn_const {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ) {M₀ c : ℝ}
    (hM₀ : 0 ≤ M₀) (hc : |c| ≤ M₀) (N : ℕ∞) (I : Set ℝ) :
    IsWeightSmoothOn μ M₀ N I (fun _ ↦ c) := by
  refine ⟨contDiffOn_const, fun j _ x _ ↦ ?_⟩
  rw [iteratedDerivWithin_const]
  split_ifs with hj
  · subst hj
    simpa using hc
  · rw [abs_zero]
    exact weightSeq_nonneg hμ hM₀ j

/-- Negative witness: on $[0, 1]$, the constant function $2$ is not $(\mu^{|\infty}, 1)$-smooth. -/
lemma not_isWeightSmoothOn_const (μ : ℕ → ℝ) :
    ¬ IsWeightSmoothOn μ 1 ⊤ (Set.Icc 0 1) (fun _ ↦ (2 : ℝ)) := by
  intro h
  have h0 := h.abs_iteratedDerivWithin_le (j := 0) (by simp) (x := 0) ⟨le_rfl, zero_le_one⟩
  simp only [iteratedDerivWithin_zero, weightSeq_zero] at h0
  norm_num at h0

/-! ### 3. Normalized Root Sequence and Almost-Increasing Weights -/

/-- The factorial-normalized weight $b_j := (\mu_1 \cdots \mu_j) / j!$. -/
@[expose] noncomputable def factorialWeightSeq (μ : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∏ i ∈ Finset.Icc 1 j, μ i) / (j.factorial : ℝ)

/-- Definitional unfolding of `factorialWeightSeq`. -/
lemma factorialWeightSeq_def (μ : ℕ → ℝ) (j : ℕ) :
    factorialWeightSeq μ j = (∏ i ∈ Finset.Icc 1 j, μ i) / (j.factorial : ℝ) :=
  rfl

@[simp, grind =]
lemma factorialWeightSeq_zero (μ : ℕ → ℝ) : factorialWeightSeq μ 0 = 1 := by
  simp [factorialWeightSeq]

lemma factorialWeightSeq_succ (μ : ℕ → ℝ) (j : ℕ) :
    factorialWeightSeq μ (j + 1) = factorialWeightSeq μ j * (μ (j + 1) / (j + 1 : ℝ)) := by
  rw [factorialWeightSeq, factorialWeightSeq]
  have hsub : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsub, Finset.prod_insert (by simp), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp

lemma factorialWeightSeq_pos {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ) (j : ℕ) :
    0 < factorialWeightSeq μ j := by
  rw [factorialWeightSeq]
  refine div_pos (Finset.prod_pos fun i hi ↦ hμ.pos (Finset.mem_Icc.mp hi).1) ?_
  exact Nat.cast_pos.mpr (Nat.factorial_pos j)

lemma factorialWeightSeq_eq_prod_div (μ : ℕ → ℝ) (j : ℕ) :
    factorialWeightSeq μ j = ∏ i ∈ Finset.Icc 1 j, (μ i / (i : ℝ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [factorialWeightSeq_succ, ih]
    have hsub : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsub, Finset.prod_insert (by simp), mul_comm]
    push_cast
    rfl

/-- The normalized $j$-th root sequence $a_j := ((\mu_1 \cdots \mu_j) / j!)^{1/j}$. -/
@[expose] noncomputable def normalizedRootSeq (μ : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((∏ i ∈ Finset.Icc 1 j, μ i) / (j.factorial : ℝ)) ^ ((j : ℝ)⁻¹)

/-- Definitional unfolding of `normalizedRootSeq`. -/
lemma normalizedRootSeq_def (μ : ℕ → ℝ) (j : ℕ) :
    normalizedRootSeq μ j = ((∏ i ∈ Finset.Icc 1 j, μ i) / (j.factorial : ℝ)) ^ ((j : ℝ)⁻¹) :=
  rfl

lemma normalizedRootSeq_eq_rpow (μ : ℕ → ℝ) (j : ℕ) :
    normalizedRootSeq μ j = (factorialWeightSeq μ j) ^ ((j : ℝ)⁻¹) :=
  rfl

lemma normalizedRootSeq_pos {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ) (j : ℕ) :
    0 < normalizedRootSeq μ j :=
  Real.rpow_pos_of_pos (factorialWeightSeq_pos hμ j) _

lemma normalizedRootSeq_pow {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ) {j : ℕ} (hj : 1 ≤ j) :
    (normalizedRootSeq μ j) ^ j = factorialWeightSeq μ j := by
  rw [normalizedRootSeq_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (factorialWeightSeq_pos hμ j).le]
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [inv_mul_cancel₀ hj', Real.rpow_one]

/-- A weight $\mu$ has an almost-increasing normalized root sequence with constant $H \ge 1$ if
$a_i \le H a_j$ whenever $1 \le i \le j$. -/
@[expose] def IsAlmostIncreasingRoot (μ : ℕ → ℝ) (H : ℝ) : Prop :=
  1 ≤ H ∧ ∀ i j, 1 ≤ i → i ≤ j → normalizedRootSeq μ i ≤ H * normalizedRootSeq μ j

/-- Definitional unfolding of `IsAlmostIncreasingRoot`. -/
lemma isAlmostIncreasingRoot_def (μ : ℕ → ℝ) (H : ℝ) :
    IsAlmostIncreasingRoot μ H ↔
      1 ≤ H ∧ ∀ i j, 1 ≤ i → i ≤ j → normalizedRootSeq μ i ≤ H * normalizedRootSeq μ j :=
  Iff.rfl

@[grind =]
lemma isAlmostIncreasingRoot_iff (μ : ℕ → ℝ) (H : ℝ) :
    IsAlmostIncreasingRoot μ H ↔
      1 ≤ H ∧ ∀ i j, 1 ≤ i → i ≤ j → normalizedRootSeq μ i ≤ H * normalizedRootSeq μ j :=
  Iff.rfl

/-- If $j \mapsto \mu_j / j$ is nondecreasing on $j \ge 1$, then $a_j$ is increasing
(i.e. almost increasing with constant $H = 1$). -/
theorem isAlmostIncreasingRoot_one_of_monotone_div {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ)
    (hmono : ∀ i j, 1 ≤ i → i ≤ j → μ i / (i : ℝ) ≤ μ j / (j : ℝ)) :
    IsAlmostIncreasingRoot μ 1 := by
  refine ⟨le_rfl, fun i j hi hij ↦ ?_⟩
  rw [one_mul]
  have hstep : ∀ n : ℕ, 1 ≤ n → normalizedRootSeq μ n ≤ normalizedRootSeq μ (n + 1) := by
    intro n hn
    have hbn : 0 < factorialWeightSeq μ n := factorialWeightSeq_pos hμ n
    have hbn1 : 0 < factorialWeightSeq μ (n + 1) := factorialWeightSeq_pos hμ (n + 1)
    have hpow : (factorialWeightSeq μ n) ^ (n + 1) ≤ (factorialWeightSeq μ (n + 1)) ^ n := by
      rw [factorialWeightSeq_succ, mul_pow, pow_succ]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hbn.le n)
      rw [factorialWeightSeq_eq_prod_div]
      calc
        ∏ r ∈ Finset.Icc 1 n, (μ r / (r : ℝ))
            ≤ ∏ _r ∈ Finset.Icc 1 n, (μ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
              refine Finset.prod_le_prod₀ (fun r hr ↦ div_nonneg
                (hμ.nonneg (Finset.mem_Icc.mp hr).1) (Nat.cast_nonneg r)) ?_
              intro r hr
              exact hmono r (n + 1) (Finset.mem_Icc.mp hr).1
                (le_trans (Finset.mem_Icc.mp hr).2 (Nat.le_succ n))
        _ = (μ (n + 1) / ((n + 1 : ℕ) : ℝ)) ^ n := by
              rw [Finset.prod_const, Nat.card_Icc]
              simp
        _ = (μ (n + 1) / (n + 1 : ℝ)) ^ n := by push_cast; rfl
    have hpos_prod : (0 : ℝ) < (n : ℝ) * (n + 1 : ℝ) := by positivity
    have hpow_r : (factorialWeightSeq μ n) ^ (((n : ℝ)⁻¹) * ((n : ℝ) * (n + 1 : ℝ))) ≤
        (factorialWeightSeq μ (n + 1)) ^ ((((n + 1 : ℕ) : ℝ)⁻¹) * ((n : ℝ) * (n + 1 : ℝ))) := by
      have h1 : (n : ℝ)⁻¹ * ((n : ℝ) * (n + 1 : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp
      have h2 : ((n + 1 : ℕ) : ℝ)⁻¹ * ((n : ℝ) * (n + 1 : ℝ)) = (n : ℝ) := by
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]
      exact hpow
    rw [Real.rpow_mul hbn.le, Real.rpow_mul hbn1.le] at hpow_r
    exact (Real.rpow_le_rpow_iff (normalizedRootSeq_pos hμ n).le
      (normalizedRootSeq_pos hμ (n + 1)).le hpos_prod).mp hpow_r
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (hstep m (hi.trans hm))

/-- Positive witness: the analytic weight $\mu(j) = j$ has $a_j = 1$, hence is almost increasing
with constant $H = 1$. -/
lemma isAlmostIncreasingRoot_id : IsAlmostIncreasingRoot (fun j : ℕ ↦ (j : ℝ)) 1 :=
  isAlmostIncreasingRoot_one_of_monotone_div isAdmissibleWeight_id fun i j hi _ ↦ by
    have hi' : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_self hi', div_self hj']

/-- Negative witness: `IsAlmostIncreasingRoot` fails whenever $H < 1$. -/
lemma not_isAlmostIncreasingRoot_of_lt_one (μ : ℕ → ℝ) {H : ℝ} (hH : H < 1) :
    ¬ IsAlmostIncreasingRoot μ H :=
  fun h ↦ not_lt.mpr h.1 hH

/-- Sharp supermultiplicativity bound under `IsAlmostIncreasingRoot μ H`: if $a_i \le H a_j$ for
$1 \le i \le j$, then $\prod_{i} b_{j_i} \le H^k b_k$ whenever $j_i \ge 1$ and $\sum_i j_i = k$. -/
theorem prod_factorialWeightSeq_le {ι : Type*} [Fintype ι] {μ : ℕ → ℝ}
    (hμ : IsAdmissibleWeight μ) {H : ℝ} (hH : IsAlmostIncreasingRoot μ H)
    (j : ι → ℕ) {k : ℕ} (hj : ∀ i, 1 ≤ j i) (hsum : ∑ i, j i = k) :
    ∏ i, factorialWeightSeq μ (j i) ≤ H ^ k * factorialWeightSeq μ k := by
  by_cases hne : IsEmpty ι
  · have hk : k = 0 := by rw [← hsum]; simp
    subst hk
    simp
  · rw [not_isEmpty_iff] at hne
    obtain ⟨i₀⟩ := hne
    have hk_pos : 1 ≤ k := by
      rw [← hsum]
      exact le_trans (hj i₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    have hle_k : ∀ i : ι, j i ≤ k := fun i ↦ by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hterm : ∀ i : ι, factorialWeightSeq μ (j i) ≤
        H ^ j i * (normalizedRootSeq μ k) ^ j i := fun i ↦ by
      rw [← normalizedRootSeq_pow hμ (hj i), ← mul_pow]
      exact pow_le_pow_left₀ (normalizedRootSeq_pos hμ (j i)).le
        (hH.2 (j i) k (hj i) (hle_k i)) (j i)
    calc
      ∏ i, factorialWeightSeq μ (j i)
          ≤ ∏ i, (H ^ j i * (normalizedRootSeq μ k) ^ j i) :=
            Finset.prod_le_prod₀ (fun i _ ↦ (factorialWeightSeq_pos hμ (j i)).le)
              fun i _ ↦ hterm i
      _ = (∏ i, H ^ j i) * ∏ i, (normalizedRootSeq μ k) ^ j i := Finset.prod_mul_distrib
      _ = H ^ (∑ i, j i) * (normalizedRootSeq μ k) ^ (∑ i, j i) := by
            rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      _ = H ^ k * factorialWeightSeq μ k := by
            rw [hsum, normalizedRootSeq_pow hμ hk_pos]

/-- Supermultiplicativity for increasing normalized root sequences ($H = 1$):
$\prod_i b_{j_i} \le b_k$ whenever $j_i \ge 1$ and $\sum_i j_i = k$. -/
theorem prod_factorialWeightSeq_le_of_one {ι : Type*} [Fintype ι] {μ : ℕ → ℝ}
    (hμ : IsAdmissibleWeight μ) (hH : IsAlmostIncreasingRoot μ 1)
    (j : ι → ℕ) {k : ℕ} (hj : ∀ i, 1 ≤ j i) (hsum : ∑ i, j i = k) :
    ∏ i, factorialWeightSeq μ (j i) ≤ factorialWeightSeq μ k := by
  simpa using prod_factorialWeightSeq_le hμ hH j hj hsum

/-- Card-exponent variant: under the stronger condition $b_i \le H b_j^{i/j}$ for $1 \le i \le j$,
we obtain $\prod_i b_{j_i} \le H^{|\iota|} b_k$. -/
theorem prod_factorialWeightSeq_le_pow_card {ι : Type*} [Fintype ι] {μ : ℕ → ℝ}
    (hμ : IsAdmissibleWeight μ) {H : ℝ}
    (hH : ∀ i j, 1 ≤ i → i ≤ j →
      factorialWeightSeq μ i ≤ H * (factorialWeightSeq μ j) ^ ((i : ℝ) / (j : ℝ)))
    (j : ι → ℕ) {k : ℕ} (hj : ∀ i, 1 ≤ j i) (hsum : ∑ i, j i = k) :
    ∏ i, factorialWeightSeq μ (j i) ≤ H ^ (Fintype.card ι) * factorialWeightSeq μ k := by
  by_cases hne : IsEmpty ι
  · have hk : k = 0 := by rw [← hsum]; simp
    subst hk
    simp [Fintype.card_eq_zero]
  · rw [not_isEmpty_iff] at hne
    obtain ⟨i₀⟩ := hne
    have hk_pos : 1 ≤ k := by
      rw [← hsum]
      exact le_trans (hj i₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    have hle_k : ∀ i : ι, j i ≤ k := fun i ↦ by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hbk : 0 < factorialWeightSeq μ k := factorialWeightSeq_pos hμ k
    calc
      ∏ i, factorialWeightSeq μ (j i)
          ≤ ∏ i, (H * (factorialWeightSeq μ k) ^ ((j i : ℝ) / (k : ℝ))) :=
            Finset.prod_le_prod₀ (fun i _ ↦ (factorialWeightSeq_pos hμ (j i)).le)
              fun i _ ↦ hH (j i) k (hj i) (hle_k i)
      _ = (∏ _i : ι, H) * ∏ i, (factorialWeightSeq μ k) ^ ((j i : ℝ) / (k : ℝ)) :=
            Finset.prod_mul_distrib
      _ = H ^ (Fintype.card ι) * (factorialWeightSeq μ k) ^ (∑ i, ((j i : ℝ) / (k : ℝ))) := by
            rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_sum_of_pos hbk]
      _ = H ^ (Fintype.card ι) * factorialWeightSeq μ k := by
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hexp : ∑ i, ((j i : ℝ) / (k : ℝ)) = 1 := by
              rw [← Finset.sum_div, ← Nat.cast_sum, hsum, div_self hk_ne]
            rw [hexp, Real.rpow_one]

/-- Counterexample showing that `IsAlmostIncreasingRoot μ H` alone does NOT imply the
$H^{|\iota|}$ bound when $H > 1$: for $\mu_j = \max(5, j)$ and $H = 5$, we have
`IsAlmostIncreasingRoot μ 5`, yet $b_4 \cdot b_4 > 5^2 \cdot b_8$. -/
theorem exists_counterexample_prod_factorialWeightSeq_pow_card :
    ∃ (μ : ℕ → ℝ) (H : ℝ), IsAdmissibleWeight μ ∧ IsAlmostIncreasingRoot μ H ∧
      H ^ 2 * factorialWeightSeq μ 8 < factorialWeightSeq μ 4 * factorialWeightSeq μ 4 := by
  let μ : ℕ → ℝ := fun j ↦ max 5 (j : ℝ)
  refine ⟨μ, 5, ?_, ?_, ?_⟩
  · refine ⟨fun j _ ↦ lt_of_lt_of_le (by norm_num) (le_max_left 5 (j : ℝ)), ?_⟩
    intro i j _ hij
    exact max_le_max_left 5 (Nat.cast_le.mpr hij)
  · refine ⟨by norm_num, fun i j hi _ ↦ ?_⟩
    have hbj_ge : 1 ≤ factorialWeightSeq μ j := by
      rw [factorialWeightSeq_eq_prod_div]
      refine Finset.one_le_prod₀ fun r hr ↦ ?_
      have hr0 : (0 : ℝ) < (r : ℝ) :=
        Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)
      exact (one_le_div hr0).mpr (le_max_right 5 (r : ℝ))
    have haj_ge : 1 ≤ normalizedRootSeq μ j := by
      rw [normalizedRootSeq_eq_rpow]
      exact Real.one_le_rpow hbj_ge (inv_nonneg.mpr (Nat.cast_nonneg j))
    have hbi_le : factorialWeightSeq μ i ≤ (5 : ℝ) ^ i := by
      rw [factorialWeightSeq_eq_prod_div]
      have hsub : ∏ r ∈ Finset.Icc 1 i, (μ r / (r : ℝ)) ≤ ∏ _r ∈ Finset.Icc 1 i, (5 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun r hr ↦ div_nonneg
          (le_trans (by norm_num) (le_max_left 5 (r : ℝ))) (Nat.cast_nonneg r)) ?_
        intro r hr
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hr).1
        have hr0 : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le zero_lt_one hr1
        rw [div_le_iff₀ hr0]
        exact max_le (by linarith) (by linarith)
      simpa [Nat.card_Icc] using hsub
    have hai_le : normalizedRootSeq μ i ≤ 5 := by
      have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [normalizedRootSeq_eq_rpow]
      calc
        (factorialWeightSeq μ i) ^ ((i : ℝ)⁻¹)
            ≤ ((5 : ℝ) ^ i) ^ ((i : ℝ)⁻¹) :=
              Real.rpow_le_rpow (by
                rw [factorialWeightSeq_eq_prod_div]
                exact Finset.prod_nonneg fun r _ ↦ div_nonneg
                  (le_trans (by norm_num) (le_max_left 5 (r : ℝ))) (Nat.cast_nonneg r))
                hbi_le (inv_nonneg.mpr hi0.le)
        _ = (5 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                mul_inv_cancel₀ hi0.ne', Real.rpow_one]
    linarith
  · have hb4 : factorialWeightSeq μ 4 = 625 / 24 := by
      rw [factorialWeightSeq_eq_prod_div]
      have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
      rw [hIcc]
      norm_num [μ]
    have hb8 : factorialWeightSeq μ 8 = 625 / 24 := by
      rw [factorialWeightSeq_eq_prod_div]
      have hIcc : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
      rw [hIcc]
      norm_num [μ]
    rw [hb4, hb8]
    norm_num

/-! ### 4. The Bang Degree $N(\mu, M_0, a, b)$ and $\eta_\mu(t)$ -/

/-- Starting index $j_0 = \lceil \log(M_0 / b) \rceil_{\mathbb{N}}$ in the definition of the
Bang degree. -/
@[expose] noncomputable def bangStartIndex (M₀ b : ℝ) : ℕ :=
  Nat.ceil (Real.log (M₀ / b))

/-- Definitional unfolding of `bangStartIndex`. -/
lemma bangStartIndex_def (M₀ b : ℝ) : bangStartIndex M₀ b = Nat.ceil (Real.log (M₀ / b)) :=
  rfl

lemma bangStartIndex_mono_left {M₀ M₀' b : ℝ} (hM₀ : 0 < M₀) (hb : 0 < b) (hle : M₀ ≤ M₀') :
    bangStartIndex M₀ b ≤ bangStartIndex M₀' b :=
  Nat.ceil_mono (Real.log_le_log (div_pos hM₀ hb) (div_le_div_of_nonneg_right hle hb.le))

lemma bangStartIndex_anti_right {M₀ b b' : ℝ} (hM₀ : 0 < M₀) (hb : 0 < b) (hle : b ≤ b') :
    bangStartIndex M₀ b' ≤ bangStartIndex M₀ b := by
  have hb' : 0 < b' := lt_of_lt_of_le hb hle
  exact Nat.ceil_mono (Real.log_le_log (div_pos hM₀ hb') (div_le_div_of_nonneg_left hM₀.le hb hle))

lemma bangStartIndex_scale (M₀ b s : ℝ) (hs : 0 < s) :
    bangStartIndex (s * M₀) b = bangStartIndex M₀ (b / s) := by
  simp only [bangStartIndex]
  congr 2
  field_simp

/-- Admissibility condition for the Bang degree $N(\mu, M_0, a, b)$: $\mu$ is an admissible weight,
$M_0, a, b > 0$, and the tail series $\sum_{j = j_0 + 1}^\infty \mu_j^{-1}$ strictly exceeds
$a e$, where $j_0 = \lceil \log(M_0 / b) \rceil_{\mathbb{N}}$. -/
@[expose] def IsBangAdmissible (μ : ℕ → ℝ) (M₀ a b : ℝ) : Prop :=
  IsAdmissibleWeight μ ∧ 0 < M₀ ∧ 0 < a ∧ 0 < b ∧
    ∃ n : ℕ, a * Real.exp 1 < ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) n, (μ j)⁻¹

/-- Definitional unfolding of `IsBangAdmissible`. -/
lemma isBangAdmissible_def (μ : ℕ → ℝ) (M₀ a b : ℝ) :
    IsBangAdmissible μ M₀ a b ↔
      IsAdmissibleWeight μ ∧ 0 < M₀ ∧ 0 < a ∧ 0 < b ∧
        ∃ n : ℕ, a * Real.exp 1 < ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) n, (μ j)⁻¹ :=
  Iff.rfl

@[grind =]
lemma isBangAdmissible_iff (μ : ℕ → ℝ) (M₀ a b : ℝ) :
    IsBangAdmissible μ M₀ a b ↔
      IsAdmissibleWeight μ ∧ 0 < M₀ ∧ 0 < a ∧ 0 < b ∧
        ∃ n : ℕ, a * Real.exp 1 < ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) n, (μ j)⁻¹ :=
  Iff.rfl

private lemma sum_Icc_split (f : ℕ → ℝ) (j₀ n : ℕ) (h : j₀ ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, f j =
      (∑ j ∈ Finset.Icc 1 j₀, f j) + ∑ j ∈ Finset.Icc (j₀ + 1) n, f j := by
  rw [← Finset.sum_union]
  · congr 1
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_Icc] at hx hy
    omega

/-- Every quasianalytic weight is Bang-admissible for all $M_0, a, b > 0$. -/
theorem isBangAdmissible_of_quasianalytic {μ : ℕ → ℝ} (hμ : IsQuasianalyticWeight μ)
    {M₀ a b : ℝ} (hM₀ : 0 < M₀) (ha : 0 < a) (hb : 0 < b) :
    IsBangAdmissible μ M₀ a b := by
  refine ⟨hμ.admissible, hM₀, ha, hb, ?_⟩
  let j₀ := bangStartIndex M₀ b
  let B := (∑ j ∈ Finset.Icc 1 j₀, (μ j)⁻¹) + a * Real.exp 1
  obtain ⟨n, hn⟩ := (isQuasianalyticWeight_iff_unbounded hμ.admissible).mp hμ B
  have hle : j₀ ≤ n := by
    by_contra hlt
    push Not at hlt
    have h1 : ∑ j ∈ Finset.Icc 1 n, (μ j)⁻¹ ≤ ∑ j ∈ Finset.Icc 1 j₀, (μ j)⁻¹ :=
      monotone_sum_inv hμ.admissible hlt.le
    have hae : 0 < a * Real.exp 1 := mul_pos ha (Real.exp_pos 1)
    linarith
  refine ⟨n, ?_⟩
  have hsp := sum_Icc_split (fun j ↦ (μ j)⁻¹) j₀ n hle
  linarith

/-- Positive witness: `IsBangAdmissible` holds for $\mu(j) = j$ with $(M_0, a, b) = (1, 1, 1)$. -/
lemma isBangAdmissible_id : IsBangAdmissible (fun j : ℕ ↦ (j : ℝ)) 1 1 1 :=
  isBangAdmissible_of_quasianalytic isQuasianalyticWeight_id one_pos one_pos one_pos

/-- Negative witness: `IsBangAdmissible` fails when $a \le 0$. -/
lemma not_isBangAdmissible_of_a_nonpos (μ : ℕ → ℝ) (M₀ b : ℝ) {a : ℝ} (ha : a ≤ 0) :
    ¬ IsBangAdmissible μ M₀ a b :=
  fun h ↦ not_lt.mpr ha h.2.2.1

/-- The Bang degree
$N(\mu, M_0, a, b) := 2 \sup \{ n \in \mathbb{N} : \sum_{j = j_0 + 1}^n \mu_j^{-1} < a e \}$. -/
@[expose] noncomputable def bangDegree (μ : ℕ → ℝ) (M₀ a b : ℝ) : ℕ :=
  2 * sSup {n : ℕ | ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) n, (μ j)⁻¹ < a * Real.exp 1}

/-- Definitional unfolding of `bangDegree`. -/
lemma bangDegree_def (μ : ℕ → ℝ) (M₀ a b : ℝ) :
    bangDegree μ M₀ a b =
      2 * sSup {n : ℕ | ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) n, (μ j)⁻¹ < a * Real.exp 1} :=
  rfl

private lemma bangSet_nonempty {μ : ℕ → ℝ} {M₀ a b : ℝ} (ha : 0 < a) :
    {n : ℕ | ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) n, (μ j)⁻¹ < a * Real.exp 1}.Nonempty := by
  refine ⟨bangStartIndex M₀ b, ?_⟩
  have hempty : Finset.Icc (bangStartIndex M₀ b + 1) (bangStartIndex M₀ b) = ∅ := by
    ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [Set.mem_ofPred_eq, hempty, Finset.sum_empty]
  exact mul_pos ha (Real.exp_pos 1)

private lemma bangSet_bddAbove {μ : ℕ → ℝ} {M₀ a b : ℝ} (h : IsBangAdmissible μ M₀ a b) :
    BddAbove {n : ℕ | ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) n, (μ j)⁻¹ < a * Real.exp 1} := by
  obtain ⟨hμ, _, _, _, n₀, hn₀⟩ := h
  refine ⟨n₀, fun m hm ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hsub : Finset.Icc (bangStartIndex M₀ b + 1) n₀ ⊆
      Finset.Icc (bangStartIndex M₀ b + 1) m := Finset.Icc_subset_Icc_right hgt.le
  have hle : ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) n₀, (μ j)⁻¹ ≤
      ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) m, (μ j)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦
      inv_nonneg.mpr (hμ.nonneg (by have := (Finset.mem_Icc.mp hi).1; omega))
  exact not_lt.mpr hle (lt_trans hm hn₀)

lemma bangDegree_even (μ : ℕ → ℝ) (M₀ a b : ℝ) :
    bangDegree μ M₀ a b = 2 * (bangDegree μ M₀ a b / 2) := by
  simp [bangDegree]

/-- The half Bang degree $n = N / 2$ satisfies $j_0 \le n$. -/
lemma bangStartIndex_le_bangDegree_div_two {μ : ℕ → ℝ} {M₀ a b : ℝ}
    (h : IsBangAdmissible μ M₀ a b) :
    bangStartIndex M₀ b ≤ bangDegree μ M₀ a b / 2 := by
  rw [bangDegree, Nat.mul_div_right _ (by decide)]
  apply le_csSup (bangSet_bddAbove h)
  have hempty : Finset.Icc (bangStartIndex M₀ b + 1) (bangStartIndex M₀ b) = ∅ := by
    ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [Set.mem_ofPred_eq, hempty, Finset.sum_empty]
  exact mul_pos h.2.2.1 (Real.exp_pos 1)

/-- The partial sum up to $N / 2$ is strictly less than $a e$. -/
lemma sum_inv_lt_of_bangAdmissible {μ : ℕ → ℝ} {M₀ a b : ℝ} (h : IsBangAdmissible μ M₀ a b) :
    ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) (bangDegree μ M₀ a b / 2), (μ j)⁻¹ <
      a * Real.exp 1 := by
  rw [bangDegree, Nat.mul_div_right _ (by decide)]
  exact Nat.sSup_mem (bangSet_nonempty h.2.2.1) (bangSet_bddAbove h)

/-- The partial sum up to $N / 2 + 1$ is at least $a e$. -/
lemma le_sum_inv_succ_of_bangAdmissible {μ : ℕ → ℝ} {M₀ a b : ℝ} (h : IsBangAdmissible μ M₀ a b) :
    a * Real.exp 1 ≤
      ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) (bangDegree μ M₀ a b / 2 + 1), (μ j)⁻¹ := by
  by_contra hlt
  push Not at hlt
  have hmem : bangDegree μ M₀ a b / 2 + 1 ∈
      {n : ℕ | ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) n, (μ j)⁻¹ < a * Real.exp 1} := hlt
  have hle := le_csSup (bangSet_bddAbove h) hmem
  rw [bangDegree, Nat.mul_div_right _ (by decide)] at hle
  omega

/-- Exact characterization of the Bang degree: $N(\mu, M_0, a, b) = 2 n$ if and only if
$j_0 \le n$ and $\sum_{j=j_0+1}^n \mu_j^{-1} < a e \le \sum_{j=j_0+1}^{n+1} \mu_j^{-1}$. -/
theorem bangDegree_eq_two_mul_iff {μ : ℕ → ℝ} {M₀ a b : ℝ} (h : IsBangAdmissible μ M₀ a b)
    (n : ℕ) :
    bangDegree μ M₀ a b = 2 * n ↔
      bangStartIndex M₀ b ≤ n ∧
        ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) n, (μ j)⁻¹ < a * Real.exp 1 ∧
        a * Real.exp 1 ≤ ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) (n + 1), (μ j)⁻¹ := by
  constructor
  · intro heq
    have hn : n = bangDegree μ M₀ a b / 2 := by omega
    subst hn
    exact ⟨bangStartIndex_le_bangDegree_div_two h,
      sum_inv_lt_of_bangAdmissible h, le_sum_inv_succ_of_bangAdmissible h⟩
  · rintro ⟨_, hlt, hge⟩
    rw [bangDegree]
    congr 1
    apply le_antisymm
    · apply csSup_le (bangSet_nonempty h.2.2.1)
      intro m hm
      by_contra hgt
      push Not at hgt
      have hsub : Finset.Icc (bangStartIndex M₀ b + 1) (n + 1) ⊆
          Finset.Icc (bangStartIndex M₀ b + 1) m := Finset.Icc_subset_Icc_right (by omega)
      have hle : ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) (n + 1), (μ j)⁻¹ ≤
          ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) m, (μ j)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦
          inv_nonneg.mpr (h.1.nonneg (by have := (Finset.mem_Icc.mp hi).1; omega))
      linarith [hm.out]
    · exact le_csSup (bangSet_bddAbove h) hlt

/-- Scaling invariance of Bang admissibility: $(r \mu, s M_0, a, b)$ is Bang-admissible iff
$(\mu, M_0, r a, b / s)$ is Bang-admissible (for $r, s > 0$). -/
theorem isBangAdmissible_scale_iff {μ : ℕ → ℝ} {M₀ a b r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IsBangAdmissible (fun j ↦ r * μ j) (s * M₀) a b ↔ IsBangAdmissible μ M₀ (r * a) (b / s) := by
  simp only [isBangAdmissible_iff, isAdmissibleWeight_scale_iff hr,
    bangStartIndex_scale M₀ b s hs]
  have hsum_eq : ∀ n : ℕ,
      ∑ j ∈ Finset.Icc (bangStartIndex M₀ (b / s) + 1) n, (r * μ j)⁻¹ =
        r⁻¹ * ∑ j ∈ Finset.Icc (bangStartIndex M₀ (b / s) + 1) n, (μ j)⁻¹ := by
    intro n
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_inv]
  constructor
  · rintro ⟨hμ, hsM, ha, hb, n, hn⟩
    have hM₀ : 0 < M₀ := by nlinarith
    refine ⟨hμ, hM₀, mul_pos hr ha, div_pos hb hs, n, ?_⟩
    rw [hsum_eq n] at hn
    have h1 := mul_lt_mul_of_pos_left hn hr
    have h2 : r * (r⁻¹ * ∑ j ∈ Finset.Icc (bangStartIndex M₀ (b / s) + 1) n, (μ j)⁻¹) =
        ∑ j ∈ Finset.Icc (bangStartIndex M₀ (b / s) + 1) n, (μ j)⁻¹ := by field_simp
    linarith
  · rintro ⟨hμ, hM₀, hra, hbs, n, hn⟩
    have ha : 0 < a := by nlinarith
    have hb : 0 < b := by
      have := mul_pos hbs hs
      rwa [div_mul_cancel₀ _ hs.ne'] at this
    refine ⟨hμ, mul_pos hs hM₀, ha, hb, n, ?_⟩
    rw [hsum_eq n]
    have h1 := mul_lt_mul_of_pos_left hn (inv_pos.mpr hr)
    have h2 : r⁻¹ * (r * a * Real.exp 1) = a * Real.exp 1 := by field_simp
    linarith

/-- Scaling invariance of the Bang degree: $N(r \mu, s M_0, a, b) = N(\mu, M_0, r a, b / s)$
for all $r, s > 0$. -/
theorem bangDegree_scale (μ : ℕ → ℝ) (M₀ a b : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    bangDegree (fun j ↦ r * μ j) (s * M₀) a b = bangDegree μ M₀ (r * a) (b / s) := by
  simp only [bangDegree, bangStartIndex_scale M₀ b s hs]
  congr 1
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  have hsum_eq : ∑ j ∈ Finset.Icc (bangStartIndex M₀ (b / s) + 1) n, (r * μ j)⁻¹ =
      r⁻¹ * ∑ j ∈ Finset.Icc (bangStartIndex M₀ (b / s) + 1) n, (μ j)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_inv]
  rw [hsum_eq]
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_left h hr
    have h2 : r * (r⁻¹ * ∑ j ∈ Finset.Icc (bangStartIndex M₀ (b / s) + 1) n, (μ j)⁻¹) =
        ∑ j ∈ Finset.Icc (bangStartIndex M₀ (b / s) + 1) n, (μ j)⁻¹ := by field_simp
    linarith
  · intro h
    have h1 := mul_lt_mul_of_pos_left h (inv_pos.mpr hr)
    have h2 : r⁻¹ * (r * a * Real.exp 1) = a * Real.exp 1 := by field_simp
    linarith

/-- Monotonicity of the Bang degree in $a$:
$a_1 \le a_2 \implies N(\mu, M_0, a_1, b) \le N(\mu, M_0, a_2, b)$. -/
theorem bangDegree_mono_a {μ : ℕ → ℝ} {M₀ a₁ a₂ b : ℝ}
    (h₁ : IsBangAdmissible μ M₀ a₁ b) (h₂ : IsBangAdmissible μ M₀ a₂ b) (ha : a₁ ≤ a₂) :
    bangDegree μ M₀ a₁ b ≤ bangDegree μ M₀ a₂ b := by
  simp only [bangDegree]
  apply Nat.mul_le_mul_left
  apply csSup_le_csSup (bangSet_bddAbove h₂) (bangSet_nonempty h₁.2.2.1)
  intro n hn
  exact lt_of_lt_of_le hn (mul_le_mul_of_nonneg_right ha (Real.exp_pos 1).le)

/-- Antitonicity of the Bang degree in $b$:
$b_1 \le b_2 \implies N(\mu, M_0, a, b_2) \le N(\mu, M_0, a, b_1)$. -/
theorem bangDegree_anti_b {μ : ℕ → ℝ} {M₀ a b₁ b₂ : ℝ}
    (h₁ : IsBangAdmissible μ M₀ a b₁) (h₂ : IsBangAdmissible μ M₀ a b₂) (hb : b₁ ≤ b₂) :
    bangDegree μ M₀ a b₂ ≤ bangDegree μ M₀ a b₁ := by
  simp only [bangDegree]
  apply Nat.mul_le_mul_left
  apply csSup_le_csSup (bangSet_bddAbove h₁) (bangSet_nonempty h₂.2.2.1)
  intro n hn
  have hj₀ : bangStartIndex M₀ b₂ ≤ bangStartIndex M₀ b₁ :=
    bangStartIndex_anti_right h₁.2.1 h₁.2.2.2.1 hb
  have hsub : Finset.Icc (bangStartIndex M₀ b₁ + 1) n ⊆
      Finset.Icc (bangStartIndex M₀ b₂ + 1) n :=
    Finset.Icc_subset_Icc_left (Nat.add_le_add_right hj₀ 1)
  have hle : ∑ j ∈ Finset.Icc (bangStartIndex M₀ b₁ + 1) n, (μ j)⁻¹ ≤
      ∑ j ∈ Finset.Icc (bangStartIndex M₀ b₂ + 1) n, (μ j)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦
      inv_nonneg.mpr (h₁.1.nonneg (by have := (Finset.mem_Icc.mp hi).1; omega))
  exact lt_of_le_of_lt hle hn

/-- Monotonicity of the Bang degree in $M_0$:
$M_0 \le M_0' \implies N(\mu, M_0, a, b) \le N(\mu, M_0', a, b)$. -/
theorem bangDegree_mono_M₀ {μ : ℕ → ℝ} {M₀ M₀' a b : ℝ}
    (h₁ : IsBangAdmissible μ M₀ a b) (h₂ : IsBangAdmissible μ M₀' a b) (hM : M₀ ≤ M₀') :
    bangDegree μ M₀ a b ≤ bangDegree μ M₀' a b := by
  simp only [bangDegree]
  apply Nat.mul_le_mul_left
  apply csSup_le_csSup (bangSet_bddAbove h₂) (bangSet_nonempty h₁.2.2.1)
  intro n hn
  have hj₀ : bangStartIndex M₀ b ≤ bangStartIndex M₀' b :=
    bangStartIndex_mono_left h₁.2.1 h₁.2.2.2.1 hM
  have hsub : Finset.Icc (bangStartIndex M₀' b + 1) n ⊆
      Finset.Icc (bangStartIndex M₀ b + 1) n :=
    Finset.Icc_subset_Icc_left (Nat.add_le_add_right hj₀ 1)
  have hle : ∑ j ∈ Finset.Icc (bangStartIndex M₀' b + 1) n, (μ j)⁻¹ ≤
      ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) n, (μ j)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦
      inv_nonneg.mpr (h₁.1.nonneg (by have := (Finset.mem_Icc.mp hi).1; omega))
  exact lt_of_le_of_lt hle hn

/-- Monotonicity of the Bang degree in the weight $\mu$: if $\mu_1(j) \le \mu_2(j)$ for all
$j \ge 1$, then $N(\mu_1, M_0, a, b) \le N(\mu_2, M_0, a, b)$. -/
theorem bangDegree_mono_weight {μ₁ μ₂ : ℕ → ℝ} {M₀ a b : ℝ}
    (h₁ : IsBangAdmissible μ₁ M₀ a b) (h₂ : IsBangAdmissible μ₂ M₀ a b)
    (hμ : ∀ j, 1 ≤ j → μ₁ j ≤ μ₂ j) :
    bangDegree μ₁ M₀ a b ≤ bangDegree μ₂ M₀ a b := by
  simp only [bangDegree]
  apply Nat.mul_le_mul_left
  apply csSup_le_csSup (bangSet_bddAbove h₂) (bangSet_nonempty h₁.2.2.1)
  intro n hn
  have hle : ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) n, (μ₂ j)⁻¹ ≤
      ∑ j ∈ Finset.Icc (bangStartIndex M₀ b + 1) n, (μ₁ j)⁻¹ := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    exact inv_anti₀ (h₁.1.pos hj1) (hμ j hj1)
  exact lt_of_le_of_lt hle hn

/-- The function $\eta_\mu(t) := N(\mu, e^t, 2, 1)$ measuring the Bang complexity at scale $e^t$. -/
@[expose] noncomputable def bangEta (μ : ℕ → ℝ) (t : ℝ) : ℕ :=
  bangDegree μ (Real.exp t) 2 1

/-- Definitional unfolding of `bangEta`. -/
lemma bangEta_def (μ : ℕ → ℝ) (t : ℝ) :
    bangEta μ t = bangDegree μ (Real.exp t) 2 1 :=
  rfl

lemma bangStartIndex_exp_one (t : ℝ) : bangStartIndex (Real.exp t) 1 = Nat.ceil t := by
  simp [bangStartIndex, Real.log_exp]

/-- Ceiling invariance $\eta_\mu(t) = \eta_\mu(\lceil t \rceil_{\mathbb{N}})$. -/
theorem bangEta_eq_ceil (μ : ℕ → ℝ) (t : ℝ) :
    bangEta μ t = bangEta μ (Nat.ceil t : ℝ) := by
  simp only [bangEta, bangDegree, bangStartIndex_exp_one, Nat.ceil_natCast]

/-- Monotonicity of $\eta_\mu(t)$ in $t$ for any quasianalytic weight $\mu$. -/
theorem bangEta_mono {μ : ℕ → ℝ} (hμ : IsQuasianalyticWeight μ) : Monotone (bangEta μ) := by
  intro s t hst
  exact bangDegree_mono_M₀
    (isBangAdmissible_of_quasianalytic hμ (Real.exp_pos s) two_pos one_pos)
    (isBangAdmissible_of_quasianalytic hμ (Real.exp_pos t) two_pos one_pos)
    (Real.exp_le_exp.mpr hst)

/-- Monotonicity of $\eta_\mu(t)$ in the weight $\mu$. -/
theorem bangEta_mono_weight {μ₁ μ₂ : ℕ → ℝ}
    (h₁ : IsQuasianalyticWeight μ₁) (h₂ : IsQuasianalyticWeight μ₂)
    (hμ : ∀ j, 1 ≤ j → μ₁ j ≤ μ₂ j) (t : ℝ) :
    bangEta μ₁ t ≤ bangEta μ₂ t :=
  bangDegree_mono_weight
    (isBangAdmissible_of_quasianalytic h₁ (Real.exp_pos t) two_pos one_pos)
    (isBangAdmissible_of_quasianalytic h₂ (Real.exp_pos t) two_pos one_pos)
    hμ

/-- Scaling relation $\eta_{a \mu}(t) = N(\mu, e^t, 2 a, 1)$ for $a > 0$. -/
lemma bangEta_scale (μ : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    bangEta (fun j ↦ a * μ j) t = bangDegree μ (Real.exp t) (2 * a) 1 := by
  have h := bangDegree_scale μ (Real.exp t) 2 1 ha one_pos
  simpa [bangEta, mul_comm] using h

/-! ### 5. Associated Function $\omega_M(t)$ -/

/-- The associated function $\omega_M(t) := \sup_{k \in \mathbb{N}} \log(t^k / M_k)$ of the
normalized weight sequence $M_k = \prod_{i=1}^k \mu_i$ ($M_0 = 1$). -/
@[expose] noncomputable def associatedFun (μ : ℕ → ℝ) (t : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ k : ℕ, x = Real.log (t ^ k / weightSeq μ 1 k)}

/-- Definitional unfolding of `associatedFun`. -/
lemma associatedFun_def (μ : ℕ → ℝ) (t : ℝ) :
    associatedFun μ t = sSup {x : ℝ | ∃ k : ℕ, x = Real.log (t ^ k / weightSeq μ 1 k)} :=
  rfl

private lemma associatedFun_set_nonempty (μ : ℕ → ℝ) (t : ℝ) :
    {x : ℝ | ∃ k : ℕ, x = Real.log (t ^ k / weightSeq μ 1 k)}.Nonempty :=
  ⟨0, 0, by simp⟩

/-- If $\mu$ is admissible and $\mu_j \to +\infty$, then the supremum defining $\omega_M(t)$ is
bounded above for every $t > 0$. -/
theorem bddAbove_associatedFun_set {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ)
    (htend : Tendsto μ atTop atTop) {t : ℝ} (ht : 0 < t) :
    BddAbove {x : ℝ | ∃ k : ℕ, x = Real.log (t ^ k / weightSeq μ 1 k)} := by
  obtain ⟨K, hK⟩ := (htend.eventually_ge_atTop t).exists_forall_of_atTop
  have hstep : ∀ k : ℕ, K ≤ k → t ^ (k + 1) / weightSeq μ 1 (k + 1) ≤
      t ^ k / weightSeq μ 1 k := by
    intro k hk
    rw [pow_succ, weightSeq_succ]
    have hMk : 0 < weightSeq μ 1 k := weightSeq_pos hμ one_pos k
    have hμk : 0 < μ (k + 1) := hμ.pos (by omega)
    have hle : t ≤ μ (k + 1) := hK (k + 1) (by omega)
    calc
      t ^ k * t / (weightSeq μ 1 k * μ (k + 1))
          = (t ^ k / weightSeq μ 1 k) * (t / μ (k + 1)) := by ring
      _ ≤ (t ^ k / weightSeq μ 1 k) * 1 := by
          gcongr
          exact (div_le_one hμk).mpr hle
      _ = t ^ k / weightSeq μ 1 k := mul_one _
  have htail : ∀ k : ℕ, K ≤ k → t ^ k / weightSeq μ 1 k ≤ t ^ K / weightSeq μ 1 K := by
    intro k hk
    induction hk with
    | refl => exact le_rfl
    | @step m hm ih => exact (hstep m hm).trans ih
  let S : Finset ℝ := (Finset.range (K + 1)).image (fun k ↦ Real.log (t ^ k / weightSeq μ 1 k))
  have hSne : S.Nonempty := ⟨Real.log (t ^ 0 / weightSeq μ 1 0),
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K), rfl⟩⟩
  refine ⟨S.max' hSne, ?_⟩
  rintro x ⟨k, rfl⟩
  by_cases hk : k ≤ K
  · exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
  · have hK_lt : K ≤ k := by omega
    have hpos : 0 < t ^ k / weightSeq μ 1 k :=
      div_pos (pow_pos ht k) (weightSeq_pos hμ one_pos k)
    have hlog : Real.log (t ^ k / weightSeq μ 1 k) ≤ Real.log (t ^ K / weightSeq μ 1 K) :=
      Real.log_le_log hpos (htail k hK_lt)
    exact hlog.trans (Finset.le_max' S _
      (Finset.mem_image.mpr ⟨K, Finset.mem_range.mpr (Nat.lt_succ_self K), rfl⟩))

lemma log_div_weightSeq_le_associatedFun {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ)
    (htend : Tendsto μ atTop atTop) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Real.log (t ^ k / weightSeq μ 1 k) ≤ associatedFun μ t :=
  le_csSup (bddAbove_associatedFun_set hμ htend ht) ⟨k, rfl⟩

/-- Nonnegativity $\omega_M(t) \ge 0$ for all $t > 0$ (from the $k = 0$ term). -/
theorem associatedFun_nonneg {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ)
    (htend : Tendsto μ atTop atTop) {t : ℝ} (ht : 0 < t) :
    0 ≤ associatedFun μ t := by
  have h0 := log_div_weightSeq_le_associatedFun hμ htend ht 0
  simpa using h0

/-- Fundamental Komatsu inequality: $t^j / e^{\omega_M(t)} \le M_j$ for all $j \in \mathbb{N}$
and $t > 0$. -/
theorem pow_div_exp_associatedFun_le {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ)
    (htend : Tendsto μ atTop atTop) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    t ^ j / Real.exp (associatedFun μ t) ≤ weightSeq μ 1 j := by
  have hpos : 0 < t ^ j / weightSeq μ 1 j :=
    div_pos (pow_pos ht j) (weightSeq_pos hμ one_pos j)
  have hlog := log_div_weightSeq_le_associatedFun hμ htend ht j
  have hexp : t ^ j / weightSeq μ 1 j ≤ Real.exp (associatedFun μ t) := by
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlog
  rw [div_le_iff₀ (Real.exp_pos _)]
  have h1 := (div_le_iff₀ (weightSeq_pos hμ one_pos j)).mp hexp
  linarith

/-- Monotonicity of $\omega_M$ on $(0, \infty)$. -/
theorem associatedFun_mono {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ)
    (htend : Tendsto μ atTop atTop) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    associatedFun μ s ≤ associatedFun μ t := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  refine csSup_le (associatedFun_set_nonempty μ s) ?_
  rintro x ⟨k, rfl⟩
  have hpos : 0 < s ^ k / weightSeq μ 1 k := div_pos (pow_pos hs k) (weightSeq_pos hμ one_pos k)
  have hle : s ^ k / weightSeq μ 1 k ≤ t ^ k / weightSeq μ 1 k :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hs.le hst k) (weightSeq_pos hμ one_pos k).le
  exact (Real.log_le_log hpos hle).trans (log_div_weightSeq_le_associatedFun hμ htend ht k)

/-- Logarithmic growth lower bound: $\log t = o(\omega_M(t))$ as $t \to +\infty$ whenever
$\mu_j \to +\infty$. -/
theorem log_isLittleO_associatedFun {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ)
    (htend : Tendsto μ atTop atTop) :
    Real.log =o[atTop] associatedFun μ := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 / c ≤ (k : ℝ) := exists_nat_ge (2 / c)
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (div_pos two_pos hc) hk
  have hMk : 0 < weightSeq μ 1 k := weightSeq_pos hμ one_pos k
  let T := max 2 (Real.exp (2 * Real.log (weightSeq μ 1 k) / (k : ℝ)))
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 < t := by linarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hbound : 2 * Real.log (weightSeq μ 1 k) / (k : ℝ) ≤ Real.log t := by
    have h1 : Real.exp (2 * Real.log (weightSeq μ 1 k) / (k : ℝ)) ≤ t :=
      le_trans (le_max_right _ _) ht
    rw [← Real.log_exp (2 * Real.log (weightSeq μ 1 k) / (k : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hlogMk : Real.log (weightSeq μ 1 k) ≤ ((k : ℝ) / 2) * Real.log t := by
    have h1 := mul_le_mul_of_nonneg_left hbound hk_pos.le
    rw [mul_div_cancel₀ _ hk_pos.ne'] at h1
    linarith
  have hω : ((k : ℝ) / 2) * Real.log t ≤ associatedFun μ t := by
    have hterm := log_div_weightSeq_le_associatedFun hμ htend ht0 k
    rw [Real.log_div (pow_pos ht0 k).ne' hMk.ne', Real.log_pow] at hterm
    linarith
  have hω_nonneg : 0 ≤ associatedFun μ t := associatedFun_nonneg hμ htend ht0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogt_pos, abs_of_nonneg hω_nonneg]
  have hck : 1 ≤ c * ((k : ℝ) / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hk hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at h1
    linarith
  calc
    Real.log t = 1 * Real.log t := (one_mul _).symm
    _ ≤ (c * ((k : ℝ) / 2)) * Real.log t := mul_le_mul_of_nonneg_right hck hlogt_pos.le
    _ = c * (((k : ℝ) / 2) * Real.log t) := by ring
    _ ≤ c * associatedFun μ t := mul_le_mul_of_nonneg_left hω hc.le

/-- Upper bound for weights bounded below by a linear sequence: if $c j \le \mu_j$ for all
$j \ge 1$ ($c > 0$), then $\omega_M(t) \le t / c$ for all $t > 0$, hence $\omega_M(t) = O(t)$. -/
theorem associatedFun_le_div_of_linear_lower {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ)
    {c : ℝ} (hc : 0 < c) (hlin : ∀ j : ℕ, 1 ≤ j → c * (j : ℝ) ≤ μ j) {t : ℝ} (ht : 0 < t) :
    associatedFun μ t ≤ t / c := by
  refine csSup_le (associatedFun_set_nonempty μ t) ?_
  rintro x ⟨k, rfl⟩
  have hMk_ge : c ^ k * (k.factorial : ℝ) ≤ weightSeq μ 1 k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [weightSeq_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have h1 : c * ((k + 1 : ℕ) : ℝ) ≤ μ (k + 1) := hlin (k + 1) (by omega)
      calc
        c ^ k * c * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
            = (c ^ k * (k.factorial : ℝ)) * (c * ((k + 1 : ℕ) : ℝ)) := by ring
        _ ≤ weightSeq μ 1 k * μ (k + 1) :=
            mul_le_mul ih h1 (by positivity) (weightSeq_pos hμ one_pos k).le
  have hterm_le : t ^ k / weightSeq μ 1 k ≤ Real.exp (t / c) := by
    have h1 : t ^ k / weightSeq μ 1 k ≤ (t / c) ^ k / (k.factorial : ℝ) := by
      rw [div_pow, div_div]
      exact div_le_div_of_nonneg_left (pow_nonneg ht.le k) (by positivity) hMk_ge
    exact h1.trans (Real.pow_div_factorial_le_exp (t / c) (div_nonneg ht.le hc.le) k)
  have hpos : 0 < t ^ k / weightSeq μ 1 k :=
    div_pos (pow_pos ht k) (weightSeq_pos hμ one_pos k)
  rw [← Real.log_exp (t / c)]
  exact Real.log_le_log hpos hterm_le

/-- For any admissible weight bounded below by $c j$ ($c > 0$), $\omega_M(t) = O(t)$ as
$t \to +\infty$. -/
theorem associatedFun_isBigO_id_of_analytic {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ)
    (htend : Tendsto μ atTop atTop) {c : ℝ} (hc : 0 < c)
    (hlin : ∀ j : ℕ, 1 ≤ j → c * (j : ℝ) ≤ μ j) :
    associatedFun μ =O[atTop] (id : ℝ → ℝ) := by
  refine Asymptotics.IsBigO.of_bound c⁻¹ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hnn : 0 ≤ associatedFun μ t := associatedFun_nonneg hμ htend ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg hnn, abs_of_pos ht,
    inv_mul_eq_div]
  exact associatedFun_le_div_of_linear_lower hμ hc hlin ht

/-- If $\mu_j / j \to +\infty$, then $\omega_M(t) = o(t)$ as $t \to +\infty$. -/
theorem associatedFun_isLittleO_id_of_tendsto_div {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ)
    (hdiv : Tendsto (fun j : ℕ ↦ μ j / (j : ℝ)) atTop atTop) :
    associatedFun μ =o[atTop] (id : ℝ → ℝ) := by
  have htend : Tendsto μ atTop atTop := by
    rw [tendsto_atTop_atTop] at hdiv ⊢
    intro B
    obtain ⟨N, hN⟩ := hdiv (max B 0)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_trans (le_max_right N 1) hn)
    have h1 := hN n (le_trans (le_max_left N 1) hn)
    have h2 : max B 0 ≤ μ n / (n : ℝ) := h1
    have h3 : (max B 0) * (n : ℝ) ≤ μ n := (le_div_iff₀ (by linarith)).mp h2
    have h4 : max B 0 ≤ (max B 0) * (n : ℝ) :=
      le_mul_of_one_le_right (le_max_right B 0) hn1
    exact le_trans (le_max_left B 0) (h4.trans h3)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := (hdiv.eventually_ge_atTop (2 / ε)).exists_forall_of_atTop
  have hlin_tail : ∀ j : ℕ, max K 1 ≤ j → (2 / ε) * (j : ℝ) ≤ μ j := by
    intro j hj
    have hj0 : (0 : ℝ) < (j : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right K 1) hj))
    exact (le_div_iff₀ hj0).mp (hK j (le_trans (le_max_left K 1) hj))
  let K₀ := max K 1
  let c₀ : ℝ := ∏ i ∈ Finset.Icc 1 K₀, max 1 ((2 / ε) * (i : ℝ) / μ i)
  have hc₀_pos : 0 < c₀ :=
    Finset.prod_pos fun _ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMk_ge : ∀ k : ℕ, (2 / ε) ^ k * (k.factorial : ℝ) ≤ c₀ * weightSeq μ 1 k := by
    intro k
    have hprod_id : ∏ i ∈ Finset.Icc 1 k, ((2 / ε) * (i : ℝ)) =
        (2 / ε) ^ k * (k.factorial : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
      have hfac : ∏ i ∈ Finset.Icc 1 k, (i : ℝ) = (k.factorial : ℝ) := by
        simpa [weightSeq] using weightSeq_id k
      rw [hfac]
      simp
    rw [← hprod_id]
    have hdiv_le : (∏ i ∈ Finset.Icc 1 k, ((2 / ε) * (i : ℝ))) / weightSeq μ 1 k ≤ c₀ := by
      rw [weightSeq, one_mul, ← Finset.prod_div_distrib]
      calc
        ∏ i ∈ Finset.Icc 1 k, ((2 / ε) * (i : ℝ) / μ i)
            ≤ ∏ i ∈ Finset.Icc 1 k,
                (if i ≤ K₀ then max 1 ((2 / ε) * (i : ℝ) / μ i) else 1) := by
              refine Finset.prod_le_prod₀
                (fun i hi ↦ div_nonneg (by positivity) (hμ.nonneg (Finset.mem_Icc.mp hi).1)) ?_
              intro i hi
              split_ifs with hle
              · exact le_max_right _ _
              · exact (div_le_one (hμ.pos (Finset.mem_Icc.mp hi).1)).mpr
                  (hlin_tail i (by omega))
        _ = ∏ i ∈ (Finset.Icc 1 k).filter (· ≤ K₀), max 1 ((2 / ε) * (i : ℝ) / μ i) := by
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        _ ≤ ∏ i ∈ Finset.Icc 1 K₀, max 1 ((2 / ε) * (i : ℝ) / μ i) := by
              have hsub : (Finset.Icc 1 k).filter (· ≤ K₀) ⊆ Finset.Icc 1 K₀ := by
                intro x hx
                simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
                exact ⟨hx.1.1, hx.2⟩
              exact Finset.prod_le_prod_of_subset_of_one_le₀ hsub
                (fun _ _ ↦ le_trans zero_le_one (le_max_left _ _))
                (fun _ _ _ ↦ le_max_left _ _)
    exact (div_le_iff₀ (weightSeq_pos hμ one_pos k)).mp hdiv_le
  let T := max 1 (2 * Real.log c₀ / ε)
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 < t := by linarith
  have hlogc : Real.log c₀ ≤ ε / 2 * t := by
    have h1 : 2 * Real.log c₀ / ε ≤ t := le_trans (le_max_right _ _) ht
    have h2 := mul_le_mul_of_nonneg_left h1 hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at h2
    linarith
  have hω_le : associatedFun μ t ≤ Real.log c₀ + ε / 2 * t := by
    refine csSup_le (associatedFun_set_nonempty μ t) ?_
    rintro x ⟨k, rfl⟩
    have hterm_le : t ^ k / weightSeq μ 1 k ≤ c₀ * Real.exp (ε / 2 * t) := by
      have h1 : t ^ k / weightSeq μ 1 k ≤ c₀ * ((ε / 2 * t) ^ k / (k.factorial : ℝ)) := by
        have hMk : 0 < weightSeq μ 1 k := weightSeq_pos hμ one_pos k
        have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hinv : (2 / ε) ^ k * (ε / 2) ^ k = 1 := by
          rw [← mul_pow]
          have : (2 / ε) * (ε / 2) = 1 := by field_simp
          rw [this, one_pow]
        have hstep := mul_le_mul_of_nonneg_left (hMk_ge k)
          (pow_nonneg (by positivity : (0 : ℝ) ≤ ε / 2) k)
        have hstep2 : (k.factorial : ℝ) ≤ c₀ * ((ε / 2) ^ k * weightSeq μ 1 k) := by
          have : (ε / 2) ^ k * ((2 / ε) ^ k * (k.factorial : ℝ)) = (k.factorial : ℝ) := by
            rw [← mul_assoc, mul_comm ((ε / 2) ^ k), hinv, one_mul]
          linarith
        rw [mul_pow, div_le_iff₀ hMk]
        calc
          t ^ k = (t ^ k / (k.factorial : ℝ)) * (k.factorial : ℝ) := by field_simp
          _ ≤ (t ^ k / (k.factorial : ℝ)) * (c₀ * ((ε / 2) ^ k * weightSeq μ 1 k)) :=
              mul_le_mul_of_nonneg_left hstep2 (by positivity)
          _ = c₀ * ((ε / 2) ^ k * t ^ k / (k.factorial : ℝ)) * weightSeq μ 1 k := by ring
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.pow_div_factorial_le_exp (ε / 2 * t) (by positivity) k) hc₀_pos.le)
    have hpos : 0 < t ^ k / weightSeq μ 1 k :=
      div_pos (pow_pos ht0 k) (weightSeq_pos hμ one_pos k)
    calc
      Real.log (t ^ k / weightSeq μ 1 k)
          ≤ Real.log (c₀ * Real.exp (ε / 2 * t)) := Real.log_le_log hpos hterm_le
      _ = Real.log c₀ + ε / 2 * t := by
          rw [Real.log_mul hc₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hnn : 0 ≤ associatedFun μ t := associatedFun_nonneg hμ htend ht0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg hnn, abs_of_pos ht0]
  linarith

end PaperLib.DenjoyCarleman
