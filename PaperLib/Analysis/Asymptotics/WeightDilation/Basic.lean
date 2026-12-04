module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Nat.Log
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Positive Monotone Weights, Summing Weights, and Dilation Indices

This module develops the general theory of positive nondecreasing divergent weight sequences
$\omega \colon \mathbb{N} \to \mathbb{R}$ (evaluated on positive indices $n \ge 1$), doubling
weights, summing weights $\widetilde{\omega}(m) = \sum_{n=1}^m \omega(n) / n$, lower and upper
dilation sequences $\varphi_\omega$ and $\Phi_\omega$, and lower and upper dilation indices
$i_\omega$ and $I_\omega$ (taking values in $\mathbb{R}_{\ge 0}^\infty$ so infinite upper
dilations are represented faithfully without junk values).

## Main definitions

* `PaperLib.WeightDilation.IsWeight`: nondecreasing positive weights diverging to $+\infty$.
* `PaperLib.WeightDilation.IsDoublingWeight`, `PaperLib.WeightDilation.IsDoubling`:
  $\theta$-doubling and doubling weights.
* `PaperLib.WeightDilation.summingWeight`: summing weight
  $\widetilde{\omega}(m) = \sum_{n=1}^m \omega(n)/n$.
* `PaperLib.WeightDilation.lowerDilation`, `PaperLib.WeightDilation.upperDilation`: lower and
  upper dilation sequences $\varphi_\omega(M)$ and $\Phi_\omega(M)$.
* `PaperLib.WeightDilation.lowerDilationIndex`, `PaperLib.WeightDilation.upperDilationIndex`:
  lower and upper dilation indices $i_\omega, I_\omega \in \mathbb{R}_{\ge 0}^\infty$.

## Main results

* `PaperLib.WeightDilation.IsDoublingWeight.summingWeight`: doubling preservation for
  $\widetilde{\omega}$.
* `PaperLib.WeightDilation.IsWeight.isDoubling_tfae`: doubling characterization via upper
  dilations.
* `PaperLib.WeightDilation.IsWeight.lowerDilationIndex_le_upperDilationIndex`: ordering of lower
  and upper dilation indices.
* `PaperLib.WeightDilation.IsWeight.tendsto_lowerDilationIndex`,
  `PaperLib.WeightDilation.IsWeight.tendsto_upperDilationIndex`: asymptotic convergence of the
  normalized logarithmic dilation sequences.
* `PaperLib.WeightDilation.IsWeight.isDoubling_iff_upperDilationIndex_lt_top`: finiteness
  characterization of doubling weights.
* `PaperLib.WeightDilation.IsDoublingWeight.rpow`: stability of doubling and positive lower
  dilation index under positive real powers $\omega^q$.
* `PaperLib.WeightDilation.IsDoublingWeight.le_mul_summingWeight`,
  `PaperLib.WeightDilation.IsWeight.summingWeight_div_bddAbove_iff`,
  `PaperLib.WeightDilation.IsDoubling.summingWeight_equiv`: equivalence
  $\omega(N) \asymp \widetilde{\omega}(N)$.
* `PaperLib.WeightDilation.IsDoubling.exists_mul_rpow_bound`: multiplicative power majorization
  above the upper dilation index.

## References

* N. H. Bingham, C. M. Goldie, and J. L. Teugels, *Regular Variation*, Cambridge University
  Press, 1987. DOI: 10.1017/cbo9780511721434.
* D. W. Boyd, *Indices of Function Spaces and their Relationship to Interpolation*, Canad. J.
  Math. **21** (1969), 1245–1254. DOI: 10.4153/cjm-1969-137-x.
* D. Boyd, *Indices for the Orlicz spaces*, Pacific J. Math. **38** (1971), no. 2, 315–323.
  DOI: 10.2140/pjm.1971.38.315.
* W. Matuszewska, *On a generalization of regularly increasing functions*, Studia Math. **24**
  (1964), no. 3, 271–279. DOI: 10.4064/sm-24-3-271-279.
-/

open Filter Topology

namespace PaperLib.WeightDilation

public section

/-! ### Weights, Doubling Weights, and Summing Weights -/

/-- A sequence `ω : ℕ → ℝ` is a positive nondecreasing divergent weight if `0 < ω 1`, `ω` is
nondecreasing on positive integers `1 ≤ m ≤ n`, and `ω n → +∞` as `n → ∞`. -/
def IsWeight (ω : ℕ → ℝ) : Prop :=
  0 < ω 1 ∧ (∀ m n, 1 ≤ m → m ≤ n → ω m ≤ ω n) ∧ Tendsto ω atTop atTop

lemma isWeight_def (ω : ℕ → ℝ) :
    IsWeight ω = (0 < ω 1 ∧ (∀ m n, 1 ≤ m → m ≤ n → ω m ≤ ω n) ∧ Tendsto ω atTop atTop) := by
  rfl

@[grind =]
lemma isWeight_iff (ω : ℕ → ℝ) :
    IsWeight ω ↔ 0 < ω 1 ∧ (∀ m n, 1 ≤ m → m ≤ n → ω m ≤ ω n) ∧ Tendsto ω atTop atTop := by
  rfl

/-- A weight `ω` is `θ`-doubling if `IsWeight ω`, `1 ≤ θ`, and `ω (2 * n) ≤ θ * ω n` for all
`n ≥ 1`. -/
def IsDoublingWeight (ω : ℕ → ℝ) (θ : ℝ) : Prop :=
  IsWeight ω ∧ 1 ≤ θ ∧ ∀ n, 1 ≤ n → ω (2 * n) ≤ θ * ω n

lemma isDoublingWeight_def (ω : ℕ → ℝ) (θ : ℝ) :
    IsDoublingWeight ω θ = (IsWeight ω ∧ 1 ≤ θ ∧ ∀ n, 1 ≤ n → ω (2 * n) ≤ θ * ω n) := by
  rfl

@[grind =]
lemma isDoublingWeight_iff (ω : ℕ → ℝ) (θ : ℝ) :
    IsDoublingWeight ω θ ↔ IsWeight ω ∧ 1 ≤ θ ∧ ∀ n, 1 ≤ n → ω (2 * n) ≤ θ * ω n := by
  rfl

/-- A weight `ω` is doubling if it is `θ`-doubling for some `θ ≥ 1`. -/
def IsDoubling (ω : ℕ → ℝ) : Prop :=
  ∃ θ, IsDoublingWeight ω θ

lemma isDoubling_def (ω : ℕ → ℝ) : IsDoubling ω = (∃ θ, IsDoublingWeight ω θ) := by rfl

@[grind =]
lemma isDoubling_iff (ω : ℕ → ℝ) : IsDoubling ω ↔ ∃ θ, IsDoublingWeight ω θ := by rfl

section WeightAPI

variable {ω : ℕ → ℝ} {θ : ℝ}

lemma IsWeight.pos_one (hω : IsWeight ω) : 0 < ω 1 := hω.1

lemma IsWeight.mono (hω : IsWeight ω) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : ω m ≤ ω n :=
  hω.2.1 m n hm hmn

lemma IsWeight.tendsto_atTop (hω : IsWeight ω) : Tendsto ω atTop atTop := hω.2.2

lemma IsWeight.pos (hω : IsWeight ω) {n : ℕ} (hn : 1 ≤ n) : 0 < ω n :=
  lt_of_lt_of_le hω.pos_one (hω.mono le_rfl hn)

lemma IsWeight.nonneg (hω : IsWeight ω) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ ω n :=
  (hω.pos hn).le

lemma IsWeight.ne_zero (hω : IsWeight ω) {n : ℕ} (hn : 1 ≤ n) : ω n ≠ 0 :=
  (hω.pos hn).ne'

lemma IsDoublingWeight.isWeight (h : IsDoublingWeight ω θ) : IsWeight ω := h.1

lemma IsDoublingWeight.one_le (h : IsDoublingWeight ω θ) : 1 ≤ θ := h.2.1

lemma IsDoublingWeight.pos_const (h : IsDoublingWeight ω θ) : 0 < θ :=
  lt_of_lt_of_le zero_lt_one h.one_le

lemma IsDoublingWeight.doubling (h : IsDoublingWeight ω θ) {n : ℕ} (hn : 1 ≤ n) :
    ω (2 * n) ≤ θ * ω n :=
  h.2.2 n hn

lemma IsDoublingWeight.isDoubling (h : IsDoublingWeight ω θ) : IsDoubling ω := ⟨θ, h⟩

lemma IsDoubling.isWeight (h : IsDoubling ω) : IsWeight ω :=
  let ⟨_, hθ⟩ := h; hθ.isWeight

lemma IsDoublingWeight.pow_two_mul_le (h : IsDoublingWeight ω θ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ω (2 ^ k * n) ≤ θ ^ k * ω n := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ω (2 ^ (k + 1) * n)
        = ω (2 * (2 ^ k * n)) := by ring_nf
      _ ≤ θ * ω (2 ^ k * n) := h.doubling (Nat.mul_pos (by positivity) hn)
      _ ≤ θ * (θ ^ k * ω n) := by gcongr; exact h.pos_const.le
      _ = θ ^ (k + 1) * ω n := by ring

end WeightAPI

/-- The summing weight associated with `ω : ℕ → ℝ`, defined by
$\widetilde{\omega}(m) = \sum_{n=1}^m \omega(n) / n$. -/
noncomputable def summingWeight (ω : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 m, ω n / (n : ℝ)

lemma summingWeight_def (ω : ℕ → ℝ) (m : ℕ) :
    summingWeight ω m = ∑ n ∈ Finset.Icc 1 m, ω n / (n : ℝ) := by
  rfl

@[simp, grind =]
lemma summingWeight_zero (ω : ℕ → ℝ) : summingWeight ω 0 = 0 := by
  simp [summingWeight_def]

@[simp, grind =]
lemma summingWeight_one (ω : ℕ → ℝ) : summingWeight ω 1 = ω 1 := by
  simp [summingWeight_def]

lemma summingWeight_succ (ω : ℕ → ℝ) (m : ℕ) :
    summingWeight ω (m + 1) = summingWeight ω m + ω (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  simp only [summingWeight_def]
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  ring

lemma IsWeight.summingWeight_mono {ω : ℕ → ℝ} (hω : IsWeight ω) {m n : ℕ} (hmn : m ≤ n) :
    summingWeight ω m ≤ summingWeight ω n := by
  simp only [summingWeight_def]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
  intro k hk _
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  exact div_nonneg (hω.nonneg hk1) (Nat.cast_nonneg k)

lemma IsWeight.summingWeight_pos {ω : ℕ → ℝ} (hω : IsWeight ω) {m : ℕ} (hm : 1 ≤ m) :
    0 < summingWeight ω m :=
  lt_of_lt_of_le (by simpa [summingWeight_one] using hω.pos_one) (hω.summingWeight_mono hm)

/-- Lower bound $\ln 2 \le \sum_{k=m}^{2m-1} 1/k$ for all $m \ge 1$. -/
private lemma harmonic_tail_ge_log_two (m : ℕ) (hm : 1 ≤ m) :
    Real.log 2 ≤ ∑ k ∈ Finset.Ico m (2 * m), (1 : ℝ) / (k : ℝ) := by
  have hterm : ∀ k ∈ Finset.Ico m (2 * m),
      Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ (1 : ℝ) / (k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans hm (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hnum_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hnum_pos hk_pos)
    have hsub : ((k : ℝ) + 1) / (k : ℝ) - 1 = (1 : ℝ) / (k : ℝ) := by
      field_simp
      ring
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  have htele : ∑ k ∈ Finset.Ico m (2 * m), Real.log (((k : ℝ) + 1) / (k : ℝ)) = Real.log 2 := by
    have h1 : ∀ k ∈ Finset.Ico m (2 * m),
        Real.log (((k : ℝ) + 1) / (k : ℝ)) =
          Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      intro k hk
      have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      rw [Nat.cast_add, Nat.cast_one]
      exact Real.log_div (by positivity) (by positivity)
    rw [Finset.sum_congr rfl h1]
    have hbij : ∑ k ∈ Finset.Ico m (2 * m), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
        ∑ i ∈ Finset.range m,
          (Real.log ((m + (i + 1) : ℕ) : ℝ) - Real.log ((m + i : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun k _ ↦ k - m) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_Ico] at hk₁ hk₂
        omega
      · intro i hi
        refine ⟨m + i, ?_, by omega⟩
        simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
        omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        have hA : m + (k - m + 1) = k + 1 := by omega
        have hB : m + (k - m) = k := by omega
        rw [hA, hB]
    rw [hbij, Finset.sum_range_sub (fun i ↦ Real.log ((m + i : ℕ) : ℝ)) m]
    rw [show m + m = 2 * m by omega, show m + 0 = m by omega]
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    push_cast
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp
  linarith

/-- For any positive nondecreasing divergent weight `ω`, the summing weight `summingWeight ω` is
also a positive nondecreasing divergent weight. -/
theorem IsWeight.summingWeight {ω : ℕ → ℝ} (hω : IsWeight ω) :
    IsWeight (PaperLib.WeightDilation.summingWeight ω) := by
  refine ⟨by simpa [summingWeight_one] using hω.pos_one,
    fun m n _ hmn ↦ hω.summingWeight_mono hmn, ?_⟩
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hω.tendsto_atTop (B / Real.log 2)
  refine ⟨2 * max N₀ 1, fun m hm ↦ ?_⟩
  set M := m / 2
  have hM_ge_N₀ : N₀ ≤ M := by omega
  have hM_ge_1 : 1 ≤ M := by omega
  have hsub : Finset.Ico M (2 * M) ⊆ Finset.Icc 1 m := by
    intro k hk
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
    omega
  have hsum_ge : ∑ k ∈ Finset.Ico M (2 * M), ω k / (k : ℝ) ≤
      PaperLib.WeightDilation.summingWeight ω m := by
    rw [summingWeight_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ ?_
    exact div_nonneg (hω.nonneg (Finset.mem_Icc.mp hk).1) (Nat.cast_nonneg k)
  have hterm_ge : ∑ k ∈ Finset.Ico M (2 * M), ω M * ((1 : ℝ) / (k : ℝ)) ≤
      ∑ k ∈ Finset.Ico M (2 * M), ω k / (k : ℝ) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_ge : M ≤ k := (Finset.mem_Ico.mp hk).1
    have hω_le : ω M ≤ ω k := hω.mono hM_ge_1 hk_ge
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hω_le (Nat.cast_nonneg k)
  rw [← Finset.mul_sum] at hterm_ge
  have hlog_le := harmonic_tail_ge_log_two M hM_ge_1
  have hωM_ge : B / Real.log 2 ≤ ω M := hN₀ M hM_ge_N₀
  have hprod : B ≤ ω M * Real.log 2 := by
    calc B = (B / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ ω M * Real.log 2 := by gcongr
  have hmul_le : ω M * Real.log 2 ≤ ω M * ∑ k ∈ Finset.Ico M (2 * M), (1 : ℝ) / (k : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_le (hω.nonneg hM_ge_1)
  linarith

/-- If `ω` is `θ`-doubling, then its summing weight `summingWeight ω` is `(3 * θ / 2)`-doubling. -/
theorem IsDoublingWeight.summingWeight {ω : ℕ → ℝ} {θ : ℝ} (hω : IsDoublingWeight ω θ) :
    IsDoublingWeight (PaperLib.WeightDilation.summingWeight ω) (3 * θ / 2) := by
  refine ⟨hω.isWeight.summingWeight, by linarith [hω.one_le], ?_⟩
  intro m hm
  have hsplit : PaperLib.WeightDilation.summingWeight ω (2 * m) =
      ∑ k ∈ Finset.Icc 1 m,
        (ω (2 * k - 1) / ((2 * k - 1 : ℕ) : ℝ) + ω (2 * k) / ((2 * k : ℕ) : ℝ)) := by
    rw [summingWeight_def]
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp [Finset.Icc_eq_cons_Ico]
        ring
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have ih' := ih hm1
        have hLHS : ∑ n ∈ Finset.Icc 1 (2 * (m + 1)), ω n / (n : ℝ) =
            ∑ n ∈ Finset.Icc 1 (2 * m), ω n / (n : ℝ) +
              ω (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) +
              ω (2 * m + 2) / ((2 * m + 2 : ℕ) : ℝ) := by
          have h1 : Finset.Icc 1 (2 * (m + 1)) =
              insert (2 * m + 2) (insert (2 * m + 1) (Finset.Icc 1 (2 * m))) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          ring
        have hRHS : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hLHS, ih', hRHS, Finset.sum_insert (by simp)]
        have hA : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        have hB : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [hA, hB]
        ring
  rw [hsplit, summingWeight_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hω_odd : ω (2 * k - 1) ≤ ω (2 * k) := hω.isWeight.mono (by omega) (by omega)
  have hω_even : ω (2 * k) ≤ θ * ω k := hω.doubling hk1
  have hodd_le : ω (2 * k - 1) ≤ θ * ω k := le_trans hω_odd hω_even
  have hden_odd : (k : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k ≤ 2 * k - 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h2k_cast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  have h1 : ω (2 * k - 1) / ((2 * k - 1 : ℕ) : ℝ) ≤ θ * ω k / (k : ℝ) := by
    calc ω (2 * k - 1) / ((2 * k - 1 : ℕ) : ℝ)
        ≤ (θ * ω k) / ((2 * k - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hodd_le (Nat.cast_nonneg _)
      _ ≤ (θ * ω k) / (k : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg hω.pos_const.le (hω.isWeight.nonneg hk1))
            hk_pos hden_odd
  have h2 : ω (2 * k) / ((2 * k : ℕ) : ℝ) ≤ (θ * ω k) / (2 * (k : ℝ)) := by
    rw [h2k_cast]
    exact div_le_div_of_nonneg_right hω_even (by positivity)
  have hsum : θ * ω k / (k : ℝ) + θ * ω k / (2 * (k : ℝ)) = 3 * θ / 2 * (ω k / (k : ℝ)) := by
    field_simp
    ring
  linarith

/-! ### Lower and Upper Dilation Sequences -/

/-- The lower dilation sequence $\varphi_\omega(M) = \inf_{k \ge 1} \omega(Mk)/\omega(k)$ of a
sequence `ω : ℕ → ℝ`. -/
noncomputable def lowerDilation (ω : ℕ → ℝ) (M : ℕ) : ℝ :=
  ⨅ k : ℕ+, ω (M * k) / ω k

lemma lowerDilation_def (ω : ℕ → ℝ) (M : ℕ) :
    lowerDilation ω M = ⨅ k : ℕ+, ω (M * k) / ω k := by
  rfl

/-- The upper dilation sequence $\Phi_\omega(M) = \sup_{k \ge 1} \omega(Mk)/\omega(k) \in
\mathbb{R}_{\ge 0}^\infty$ of a sequence `ω : ℕ → ℝ`. -/
noncomputable def upperDilation (ω : ℕ → ℝ) (M : ℕ) : ENNReal :=
  ⨆ k : ℕ+, ENNReal.ofReal (ω (M * k) / ω k)

lemma upperDilation_def (ω : ℕ → ℝ) (M : ℕ) :
    upperDilation ω M = ⨆ k : ℕ+, ENNReal.ofReal (ω (M * k) / ω k) := by
  rfl

section DilationSeq

variable {ω : ℕ → ℝ}

private lemma bddBelow_ratio_range (hω : IsWeight ω) {M : ℕ} (hM : 1 ≤ M) :
    BddBelow (Set.range fun k : ℕ+ ↦ ω (M * k) / ω k) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (one_le_div (hω.pos k.pos)).mpr (hω.mono k.pos (Nat.le_mul_of_pos_left k hM))

lemma IsWeight.lowerDilation_le_ratio (hω : IsWeight ω) {M : ℕ} (hM : 1 ≤ M) {k : ℕ}
    (hk : 1 ≤ k) : lowerDilation ω M ≤ ω (M * k) / ω k := by
  simpa [lowerDilation_def] using
    ciInf_le (bddBelow_ratio_range hω hM) (⟨k, hk⟩ : ℕ+)

lemma IsWeight.le_lowerDilation_iff (hω : IsWeight ω) {M : ℕ} (hM : 1 ≤ M) {c : ℝ} :
    c ≤ lowerDilation ω M ↔ ∀ k, 1 ≤ k → c ≤ ω (M * k) / ω k := by
  rw [lowerDilation_def, le_ciInf_iff (bddBelow_ratio_range hω hM)]
  exact ⟨fun h k hk ↦ h ⟨k, hk⟩, fun h k ↦ h k k.pos⟩

lemma IsWeight.one_le_lowerDilation (hω : IsWeight ω) {M : ℕ} (hM : 1 ≤ M) :
    1 ≤ lowerDilation ω M :=
  (hω.le_lowerDilation_iff hM).mpr fun k hk ↦
    (one_le_div (hω.pos hk)).mpr (hω.mono hk (Nat.le_mul_of_pos_left k hM))

lemma IsWeight.lowerDilation_pos (hω : IsWeight ω) {M : ℕ} (hM : 1 ≤ M) :
    0 < lowerDilation ω M :=
  lt_of_lt_of_le zero_lt_one (hω.one_le_lowerDilation hM)

lemma IsWeight.lowerDilation_one (hω : IsWeight ω) : lowerDilation ω 1 = 1 := by
  apply le_antisymm
  · have h := hω.lowerDilation_le_ratio le_rfl le_rfl
    simpa [div_self hω.pos_one.ne'] using h
  · exact hω.one_le_lowerDilation le_rfl

lemma IsWeight.lowerDilation_le_div_one (hω : IsWeight ω) {M : ℕ} (hM : 1 ≤ M) :
    lowerDilation ω M ≤ ω M / ω 1 := by
  simpa using hω.lowerDilation_le_ratio hM le_rfl

lemma ratio_le_upperDilation {M k : ℕ} (hk : 1 ≤ k) :
    ENNReal.ofReal (ω (M * k) / ω k) ≤ upperDilation ω M :=
  le_iSup (fun j : ℕ+ ↦ ENNReal.ofReal (ω (M * j) / ω j)) ⟨k, hk⟩

lemma upperDilation_le_iff {M : ℕ} {c : ENNReal} :
    upperDilation ω M ≤ c ↔ ∀ k, 1 ≤ k → ENNReal.ofReal (ω (M * k) / ω k) ≤ c := by
  rw [upperDilation_def, iSup_le_iff]
  exact ⟨fun h k hk ↦ h ⟨k, hk⟩, fun h k ↦ h k k.pos⟩

lemma IsWeight.one_le_upperDilation (hω : IsWeight ω) {M : ℕ} (hM : 1 ≤ M) :
    1 ≤ upperDilation ω M := by
  calc (1 : ENNReal) = ENNReal.ofReal 1 := by simp
    _ ≤ ENNReal.ofReal (ω (M * 1) / ω 1) := by
        apply ENNReal.ofReal_le_ofReal
        exact (one_le_div hω.pos_one).mpr (hω.mono le_rfl (by simpa using hM))
    _ ≤ upperDilation ω M := ratio_le_upperDilation le_rfl

lemma IsWeight.upperDilation_one (hω : IsWeight ω) : upperDilation ω 1 = 1 := by
  apply le_antisymm
  · rw [upperDilation_le_iff]
    intro k hk
    simp [div_self (hω.ne_zero hk)]
  · exact hω.one_le_upperDilation le_rfl

lemma ofReal_div_one_le_upperDilation {M : ℕ} :
    ENNReal.ofReal (ω M / ω 1) ≤ upperDilation ω M := by
  simpa using ratio_le_upperDilation (ω := ω) (M := M) le_rfl

lemma IsWeight.ofReal_lowerDilation_le_upperDilation (hω : IsWeight ω) {M : ℕ} (hM : 1 ≤ M) :
    ENNReal.ofReal (lowerDilation ω M) ≤ upperDilation ω M :=
  le_trans (ENNReal.ofReal_le_ofReal (hω.lowerDilation_le_div_one hM))
    ofReal_div_one_le_upperDilation

lemma IsWeight.lowerDilation_le_toReal_upperDilation (hω : IsWeight ω) {M : ℕ} (hM : 1 ≤ M)
    (hfin : upperDilation ω M ≠ ⊤) :
    lowerDilation ω M ≤ (upperDilation ω M).toReal := by
  have h := hω.ofReal_lowerDilation_le_upperDilation hM
  rw [← ENNReal.ofReal_toReal hfin] at h
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h

lemma IsWeight.mul_le_upperDilation_toReal (hω : IsWeight ω) {M k : ℕ} (hk : 1 ≤ k)
    (hfin : upperDilation ω M ≠ ⊤) :
    ω (M * k) ≤ (upperDilation ω M).toReal * ω k := by
  have hle := ratio_le_upperDilation (ω := ω) (M := M) hk
  rw [← ENNReal.ofReal_toReal hfin] at hle
  have hdiv : ω (M * k) / ω k ≤ (upperDilation ω M).toReal :=
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  exact (div_le_iff₀ (hω.pos hk)).mp hdiv

lemma IsWeight.lowerDilation_mul_ge (hω : IsWeight ω) {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) :
    lowerDilation ω M₁ * lowerDilation ω M₂ ≤ lowerDilation ω (M₁ * M₂) := by
  rw [hω.le_lowerDilation_iff (Nat.mul_pos hM₁ hM₂)]
  intro k hk
  have hM₂k : 1 ≤ M₂ * k := Nat.mul_pos hM₂ hk
  have h1 := hω.lowerDilation_le_ratio hM₁ hM₂k
  have h2 := hω.lowerDilation_le_ratio hM₂ hk
  have hprod : lowerDilation ω M₁ * lowerDilation ω M₂ ≤
      (ω (M₁ * (M₂ * k)) / ω (M₂ * k)) * (ω (M₂ * k) / ω k) :=
    mul_le_mul h1 h2 (hω.lowerDilation_pos hM₂).le
      (div_nonneg (hω.nonneg (Nat.mul_pos hM₁ hM₂k)) (hω.nonneg hM₂k))
  have hcancel : (ω (M₁ * (M₂ * k)) / ω (M₂ * k)) * (ω (M₂ * k) / ω k) =
      ω (M₁ * M₂ * k) / ω k := by
    rw [mul_assoc, div_mul_div_cancel₀ (hω.ne_zero hM₂k)]
  linarith

lemma IsWeight.upperDilation_mul_le (hω : IsWeight ω) {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) :
    upperDilation ω (M₁ * M₂) ≤ upperDilation ω M₁ * upperDilation ω M₂ := by
  rw [upperDilation_le_iff]
  intro k hk
  have hM₂k : 1 ≤ M₂ * k := Nat.mul_pos hM₂ hk
  have hsplit : ω (M₁ * M₂ * k) / ω k =
      (ω (M₁ * (M₂ * k)) / ω (M₂ * k)) * (ω (M₂ * k) / ω k) := by
    rw [mul_assoc, div_mul_div_cancel₀ (hω.ne_zero hM₂k)]
  rw [hsplit, ENNReal.ofReal_mul (div_nonneg (hω.nonneg (Nat.mul_pos hM₁ hM₂k)) (hω.nonneg hM₂k))]
  exact mul_le_mul' (ratio_le_upperDilation hM₂k) (ratio_le_upperDilation hk)

lemma IsWeight.lowerDilation_pow_le (hω : IsWeight ω) {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    (lowerDilation ω M) ^ n ≤ lowerDilation ω (M ^ n) := by
  induction n with
  | zero => simp [hω.lowerDilation_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc (lowerDilation ω M) ^ n * lowerDilation ω M
        ≤ lowerDilation ω (M ^ n) * lowerDilation ω M :=
          mul_le_mul_of_nonneg_right ih (hω.lowerDilation_pos hM).le
      _ ≤ lowerDilation ω (M ^ n * M) :=
          hω.lowerDilation_mul_ge (Nat.one_le_pow n M hM) hM

lemma IsWeight.upperDilation_pow_le (hω : IsWeight ω) {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    upperDilation ω (M ^ n) ≤ (upperDilation ω M) ^ n := by
  induction n with
  | zero => simp [hω.upperDilation_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc upperDilation ω (M ^ n * M)
        ≤ upperDilation ω (M ^ n) * upperDilation ω M :=
          hω.upperDilation_mul_le (Nat.one_le_pow n M hM) hM
      _ ≤ (upperDilation ω M) ^ n * upperDilation ω M :=
          mul_le_mul_left ih (upperDilation ω M)

lemma IsWeight.lowerDilation_mono (hω : IsWeight ω) {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM : M₁ ≤ M₂) :
    lowerDilation ω M₁ ≤ lowerDilation ω M₂ := by
  rw [hω.le_lowerDilation_iff (le_trans hM₁ hM)]
  intro k hk
  calc lowerDilation ω M₁ ≤ ω (M₁ * k) / ω k := hω.lowerDilation_le_ratio hM₁ hk
    _ ≤ ω (M₂ * k) / ω k :=
        div_le_div_of_nonneg_right
          (hω.mono (Nat.mul_pos hM₁ hk) (Nat.mul_le_mul_right k hM)) (hω.nonneg hk)

lemma IsWeight.upperDilation_mono (hω : IsWeight ω) {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM : M₁ ≤ M₂) :
    upperDilation ω M₁ ≤ upperDilation ω M₂ := by
  rw [upperDilation_le_iff]
  intro k hk
  calc ENNReal.ofReal (ω (M₁ * k) / ω k)
      ≤ ENNReal.ofReal (ω (M₂ * k) / ω k) :=
        ENNReal.ofReal_le_ofReal <| div_le_div_of_nonneg_right
          (hω.mono (Nat.mul_pos hM₁ hk) (Nat.mul_le_mul_right k hM)) (hω.nonneg hk)
    _ ≤ upperDilation ω M₂ := ratio_le_upperDilation hk

/-- Characterization of doubling weights via finiteness of the upper dilation sequence. -/
theorem IsWeight.isDoubling_tfae (hω : IsWeight ω) :
    List.TFAE
      [IsDoubling ω,
       ∀ M, 1 ≤ M → upperDilation ω M < ⊤,
       ∃ M₀, 2 ≤ M₀ ∧ upperDilation ω M₀ < ⊤] := by
  tfae_have 1 → 3 := by
    rintro ⟨θ, hθ⟩
    refine ⟨2, le_rfl, ?_⟩
    have hle : upperDilation ω 2 ≤ ENNReal.ofReal θ := by
      rw [upperDilation_le_iff]
      intro k hk
      apply ENNReal.ofReal_le_ofReal
      exact (div_le_iff₀ (hω.pos hk)).mpr (hθ.doubling hk)
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  tfae_have 3 → 2 := by
    rintro ⟨M₀, hM₀, hfin⟩ M hM
    obtain ⟨k, hk⟩ : ∃ k : ℕ, M ≤ M₀ ^ k :=
      ⟨M, (Nat.lt_pow_self (by omega : 1 < M₀)).le⟩
    calc upperDilation ω M
        ≤ upperDilation ω (M₀ ^ k) := hω.upperDilation_mono hM hk
      _ ≤ (upperDilation ω M₀) ^ k := hω.upperDilation_pow_le (by omega) k
      _ < ⊤ := ENNReal.pow_lt_top hfin
  tfae_have 2 → 1 := by
    intro hall
    have hfin2 : upperDilation ω 2 ≠ ⊤ := (hall 2 (by omega)).ne
    have h1 : (1 : ℝ) ≤ (upperDilation ω 2).toReal := by
      have h := hω.one_le_upperDilation (by omega : 1 ≤ 2)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hfin2] at h
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h
    exact ⟨(upperDilation ω 2).toReal, hω, h1, fun n hn ↦
      hω.mul_le_upperDilation_toReal hn hfin2⟩
  tfae_finish

lemma IsWeight.isDoubling_iff_forall_upperDilation_lt_top (hω : IsWeight ω) :
    IsDoubling ω ↔ ∀ M, 1 ≤ M → upperDilation ω M < ⊤ :=
  hω.isDoubling_tfae.out 1 2

lemma IsWeight.isDoubling_iff_exists_upperDilation_lt_top (hω : IsWeight ω) :
    IsDoubling ω ↔ ∃ M₀, 2 ≤ M₀ ∧ upperDilation ω M₀ < ⊤ :=
  hω.isDoubling_tfae.out 1 3

lemma IsDoubling.upperDilation_lt_top (hω : IsDoubling ω) {M : ℕ} (hM : 1 ≤ M) :
    upperDilation ω M < ⊤ :=
  (hω.isWeight.isDoubling_iff_forall_upperDilation_lt_top.mp hω) M hM

lemma IsDoubling.upperDilation_ne_top (hω : IsDoubling ω) {M : ℕ} (hM : 1 ≤ M) :
    upperDilation ω M ≠ ⊤ :=
  (hω.upperDilation_lt_top hM).ne

end DilationSeq

/-! ### Lower and Upper Dilation Indices -/

/-- The lower dilation index
$i_\omega = \sup_{M \ge 2} \frac{\ln \varphi_\omega(M)}{\ln M} \in \mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def lowerDilationIndex (ω : ℕ → ℝ) : ENNReal :=
  ⨆ M : {M : ℕ // 2 ≤ M}, ENNReal.ofReal (Real.log (lowerDilation ω M.1) / Real.log (M.1 : ℝ))

lemma lowerDilationIndex_def (ω : ℕ → ℝ) :
    lowerDilationIndex ω =
      ⨆ M : {M : ℕ // 2 ≤ M},
        ENNReal.ofReal (Real.log (lowerDilation ω M.1) / Real.log (M.1 : ℝ)) := by
  rfl

/-- The upper dilation index
$I_\omega = \inf_{M \ge 2} \frac{\ln \Phi_\omega(M)}{\ln M} \in \mathbb{R}_{\ge 0}^\infty$
(taking the value $\infty$ at any $M \ge 2$ where $\Phi_\omega(M) = \infty$). -/
noncomputable def upperDilationIndex (ω : ℕ → ℝ) : ENNReal :=
  ⨅ M : {M : ℕ // 2 ≤ M},
    if upperDilation ω M.1 = ⊤ then ⊤
    else ENNReal.ofReal (Real.log (upperDilation ω M.1).toReal / Real.log (M.1 : ℝ))

lemma upperDilationIndex_def (ω : ℕ → ℝ) :
    upperDilationIndex ω =
      ⨅ M : {M : ℕ // 2 ≤ M},
        if upperDilation ω M.1 = ⊤ then ⊤
        else ENNReal.ofReal (Real.log (upperDilation ω M.1).toReal / Real.log (M.1 : ℝ)) := by
  rfl

section DilationIndices

variable {ω : ℕ → ℝ}

private lemma log_nat_pos {M : ℕ} (hM : 2 ≤ M) : 0 < Real.log (M : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < M))

private lemma log_lowerDilation_div_nonneg (hω : IsWeight ω) {M : ℕ} (hM : 2 ≤ M) :
    0 ≤ Real.log (lowerDilation ω M) / Real.log (M : ℝ) :=
  div_nonneg (Real.log_nonneg (hω.one_le_lowerDilation (by omega))) (log_nat_pos hM).le

lemma IsWeight.one_le_toReal_upperDilation (hω : IsWeight ω) {M : ℕ} (hM : 1 ≤ M)
    (hfin : upperDilation ω M ≠ ⊤) : 1 ≤ (upperDilation ω M).toReal := by
  have h := hω.one_le_upperDilation hM
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hfin] at h
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h

private lemma log_upperDilation_div_nonneg (hω : IsWeight ω) {M : ℕ} (hM : 2 ≤ M)
    (hfin : upperDilation ω M ≠ ⊤) :
    0 ≤ Real.log (upperDilation ω M).toReal / Real.log (M : ℝ) :=
  div_nonneg (Real.log_nonneg (hω.one_le_toReal_upperDilation (by omega) hfin))
    (log_nat_pos hM).le

lemma le_lowerDilationIndex_of_ge_two {M : ℕ} (hM : 2 ≤ M) :
    ENNReal.ofReal (Real.log (lowerDilation ω M) / Real.log (M : ℝ)) ≤ lowerDilationIndex ω :=
  le_iSup (fun N : {N : ℕ // 2 ≤ N} ↦
    ENNReal.ofReal (Real.log (lowerDilation ω N.1) / Real.log (N.1 : ℝ))) ⟨M, hM⟩

lemma lowerDilationIndex_le_iff {c : ENNReal} :
    lowerDilationIndex ω ≤ c ↔
      ∀ M, 2 ≤ M → ENNReal.ofReal (Real.log (lowerDilation ω M) / Real.log (M : ℝ)) ≤ c := by
  rw [lowerDilationIndex_def, iSup_le_iff]
  exact ⟨fun h M hM ↦ h ⟨M, hM⟩, fun h M ↦ h M.1 M.2⟩

lemma lt_lowerDilationIndex_iff {c : ENNReal} :
    c < lowerDilationIndex ω ↔
      ∃ M, 2 ≤ M ∧ c < ENNReal.ofReal (Real.log (lowerDilation ω M) / Real.log (M : ℝ)) := by
  rw [lowerDilationIndex_def, lt_iSup_iff]
  exact ⟨fun ⟨⟨M, hM⟩, h⟩ ↦ ⟨M, hM, h⟩, fun ⟨M, hM, h⟩ ↦ ⟨⟨M, hM⟩, h⟩⟩

lemma upperDilationIndex_le_of_ge_two {M : ℕ} (hM : 2 ≤ M) (hfin : upperDilation ω M ≠ ⊤) :
    upperDilationIndex ω ≤
      ENNReal.ofReal (Real.log (upperDilation ω M).toReal / Real.log (M : ℝ)) := by
  calc upperDilationIndex ω
      ≤ (if upperDilation ω M = ⊤ then ⊤
         else ENNReal.ofReal (Real.log (upperDilation ω M).toReal / Real.log (M : ℝ))) :=
        iInf_le (fun N : {N : ℕ // 2 ≤ N} ↦
          if upperDilation ω N.1 = ⊤ then ⊤
          else ENNReal.ofReal (Real.log (upperDilation ω N.1).toReal / Real.log (N.1 : ℝ)))
          ⟨M, hM⟩
    _ = ENNReal.ofReal (Real.log (upperDilation ω M).toReal / Real.log (M : ℝ)) := by
        simp [hfin]

lemma le_upperDilationIndex_iff {c : ENNReal} :
    c ≤ upperDilationIndex ω ↔
      ∀ M, 2 ≤ M → upperDilation ω M ≠ ⊤ →
        c ≤ ENNReal.ofReal (Real.log (upperDilation ω M).toReal / Real.log (M : ℝ)) := by
  rw [upperDilationIndex_def, le_iInf_iff]
  constructor
  · intro h M hM hfin
    have h' := h ⟨M, hM⟩
    simpa [hfin] using h'
  · intro h ⟨M, hM⟩
    by_cases hfin : upperDilation ω M = ⊤
    · simp [hfin]
    · simp [hfin, h M hM hfin]

lemma upperDilationIndex_lt_iff {c : ENNReal} :
    upperDilationIndex ω < c ↔
      ∃ M, 2 ≤ M ∧ upperDilation ω M ≠ ⊤ ∧
        ENNReal.ofReal (Real.log (upperDilation ω M).toReal / Real.log (M : ℝ)) < c := by
  rw [upperDilationIndex_def, iInf_lt_iff]
  constructor
  · rintro ⟨⟨M, hM⟩, hlt⟩
    have hfin : upperDilation ω M ≠ ⊤ := by
      intro htop
      simp [htop] at hlt
    simp only [hfin, ↓reduceIte] at hlt
    exact ⟨M, hM, hfin, hlt⟩
  · rintro ⟨M, hM, hfin, hlt⟩
    exact ⟨⟨M, hM⟩, by simpa [hfin] using hlt⟩

/-- For every `M₁, M₂ ≥ 2` with `Φ_ω(M₂) < ∞`, the lower log-ratio at `M₁` is bounded above by the
upper log-ratio at `M₂`. -/
private lemma log_lowerDilation_div_le_log_upperDilation_div (hω : IsWeight ω)
    {M₁ M₂ : ℕ} (hM₁ : 2 ≤ M₁) (hM₂ : 2 ≤ M₂) (hfin₂ : upperDilation ω M₂ ≠ ⊤) :
    Real.log (lowerDilation ω M₁) / Real.log (M₁ : ℝ) ≤
      Real.log (upperDilation ω M₂).toReal / Real.log (M₂ : ℝ) := by
  set a := Real.log (lowerDilation ω M₁) / Real.log (M₁ : ℝ)
  set b := Real.log (upperDilation ω M₂).toReal / Real.log (M₂ : ℝ)
  have hlog₁ : 0 < Real.log (M₁ : ℝ) := log_nat_pos hM₁
  have hlog₂ : 0 < Real.log (M₂ : ℝ) := log_nat_pos hM₂
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < a - b := sub_pos.mpr hlt
  have hb_nonneg : 0 ≤ b := log_upperDilation_div_nonneg hω hM₂ hfin₂
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.log (M₂ : ℝ) * b / ((a - b) * Real.log (M₁ : ℝ)))
  set N := max n 1
  have hN1 : 1 ≤ N := le_max_right _ _
  set k := Nat.log M₂ (M₁ ^ N) + 1
  have hpow_lt : M₁ ^ N < M₂ ^ k := Nat.lt_pow_succ_log_self (by omega : 1 < M₂) (M₁ ^ N)
  have hpow_ge : M₂ ^ (k - 1) ≤ M₁ ^ N := by
    simpa [k] using Nat.pow_log_le_self M₂ (pow_ne_zero N (by omega : M₁ ≠ 0))
  have hfin_k : upperDilation ω (M₂ ^ k) ≠ ⊤ := by
    have hle := hω.upperDilation_pow_le (by omega : 1 ≤ M₂) k
    exact (lt_of_le_of_lt hle (ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr hfin₂))).ne
  have hφ_le_Φ : lowerDilation ω M₁ ^ N ≤ (upperDilation ω M₂).toReal ^ k := by
    have h1 : lowerDilation ω M₁ ^ N ≤ lowerDilation ω (M₁ ^ N) :=
      hω.lowerDilation_pow_le (by omega) N
    have h2 : lowerDilation ω (M₁ ^ N) ≤ lowerDilation ω (M₂ ^ k) :=
      hω.lowerDilation_mono (Nat.one_le_pow N M₁ (by omega)) hpow_lt.le
    have h3 : lowerDilation ω (M₂ ^ k) ≤ (upperDilation ω (M₂ ^ k)).toReal :=
      hω.lowerDilation_le_toReal_upperDilation (Nat.one_le_pow k M₂ (by omega)) hfin_k
    have h4 : (upperDilation ω (M₂ ^ k)).toReal ≤ (upperDilation ω M₂).toReal ^ k := by
      have hpow := hω.upperDilation_pow_le (by omega : 1 ≤ M₂) k
      have := ENNReal.toReal_mono (ENNReal.pow_ne_top hfin₂) hpow
      simpa [ENNReal.toReal_pow] using this
    linarith
  have hlog_ineq : (N : ℝ) * Real.log (lowerDilation ω M₁) ≤
      (k : ℝ) * Real.log (upperDilation ω M₂).toReal := by
    have h := Real.log_le_log (pow_pos (hω.lowerDilation_pos (by omega)) N) hφ_le_Φ
    simpa [Real.log_pow] using h
  have hk_bound : ((k - 1 : ℕ) : ℝ) * Real.log (M₂ : ℝ) ≤ (N : ℝ) * Real.log (M₁ : ℝ) := by
    have h : ((M₂ ^ (k - 1) : ℕ) : ℝ) ≤ ((M₁ ^ N : ℕ) : ℝ) := by exact_mod_cast hpow_ge
    have hlog := Real.log_le_log (by positivity) h
    simpa [Real.log_pow] using hlog
  have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    simp only [k, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hk_le : (k : ℝ) ≤ (N : ℝ) * Real.log (M₁ : ℝ) / Real.log (M₂ : ℝ) + 1 := by
    rw [hk_cast]
    have : ((k - 1 : ℕ) : ℝ) ≤ (N : ℝ) * Real.log (M₁ : ℝ) / Real.log (M₂ : ℝ) :=
      (le_div_iff₀ hlog₂).mpr hk_bound
    linarith
  have hlog_eq₁ : Real.log (lowerDilation ω M₁) = a * Real.log (M₁ : ℝ) := by
    simp only [a]; field_simp
  have hlog_eq₂ : Real.log (upperDilation ω M₂).toReal = b * Real.log (M₂ : ℝ) := by
    simp only [b]; field_simp
  rw [hlog_eq₁, hlog_eq₂] at hlog_ineq
  have hstep : (N : ℝ) * (a * Real.log (M₁ : ℝ)) ≤
      ((N : ℝ) * Real.log (M₁ : ℝ) / Real.log (M₂ : ℝ) + 1) * (b * Real.log (M₂ : ℝ)) := by
    calc (N : ℝ) * (a * Real.log (M₁ : ℝ))
        ≤ (k : ℝ) * (b * Real.log (M₂ : ℝ)) := hlog_ineq
      _ ≤ ((N : ℝ) * Real.log (M₁ : ℝ) / Real.log (M₂ : ℝ) + 1) * (b * Real.log (M₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_le (mul_nonneg hb_nonneg hlog₂.le)
  have hsimp : ((N : ℝ) * Real.log (M₁ : ℝ) / Real.log (M₂ : ℝ) + 1) * (b * Real.log (M₂ : ℝ)) =
      (N : ℝ) * (b * Real.log (M₁ : ℝ)) + Real.log (M₂ : ℝ) * b := by
    field_simp
  rw [hsimp] at hstep
  have hN_le : (N : ℝ) ≤ Real.log (M₂ : ℝ) * b / ((a - b) * Real.log (M₁ : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hdiff hlog₁)]
    linarith
  have hN_gt : Real.log (M₂ : ℝ) * b / ((a - b) * Real.log (M₁ : ℝ)) < (N : ℝ) :=
    lt_of_lt_of_le hn (by exact_mod_cast le_max_left n 1)
  linarith

/-- For every weight `ω`, the lower dilation index is at most the upper dilation index. -/
theorem IsWeight.lowerDilationIndex_le_upperDilationIndex (hω : IsWeight ω) :
    lowerDilationIndex ω ≤ upperDilationIndex ω := by
  rw [le_upperDilationIndex_iff]
  intro M₂ hM₂ hfin₂
  rw [lowerDilationIndex_le_iff]
  intro M₁ hM₁
  exact ENNReal.ofReal_le_ofReal (log_lowerDilation_div_le_log_upperDilation_div hω hM₁ hM₂ hfin₂)

/-- A weight `ω` is doubling if and only if its upper dilation index is finite. -/
theorem IsWeight.isDoubling_iff_upperDilationIndex_lt_top (hω : IsWeight ω) :
    IsDoubling ω ↔ upperDilationIndex ω < ⊤ := by
  rw [hω.isDoubling_iff_exists_upperDilation_lt_top]
  constructor
  · rintro ⟨M₀, hM₀, hfin⟩
    exact lt_of_le_of_lt (upperDilationIndex_le_of_ge_two hM₀ hfin.ne) ENNReal.ofReal_lt_top
  · intro hlt
    by_contra hnot
    push Not at hnot
    have htop : upperDilationIndex ω = ⊤ := by
      rw [upperDilationIndex_def, iInf_eq_top]
      intro ⟨M, hM⟩
      have hMtop : upperDilation ω M = ⊤ := top_le_iff.mp (hnot M hM)
      simp [hMtop]
    exact hlt.ne htop

/-- The normalized logarithmic lower dilation sequence converges to `lowerDilationIndex ω` in
`ℝ≥0∞`. -/
theorem IsWeight.tendsto_lowerDilationIndex (hω : IsWeight ω) :
    Tendsto
      (fun M : ℕ ↦ ENNReal.ofReal (Real.log (lowerDilation ω M) / Real.log (M : ℝ)))
      atTop (𝓝 (lowerDilationIndex ω)) := by
  rw [tendsto_order]
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [lowerDilationIndex_def, lt_iSup_iff] at ha
    obtain ⟨⟨M₀, hM₀⟩, hM₀_gt⟩ := ha
    set r := Real.log (lowerDilation ω M₀) / Real.log (M₀ : ℝ)
    have hr_nonneg : 0 ≤ r := log_lowerDilation_div_nonneg hω hM₀
    have ha_ne_top : a ≠ ⊤ := (lt_of_lt_of_le hM₀_gt le_top).ne
    have ha_lt_r : a.toReal < r := by
      rw [← ENNReal.ofReal_toReal ha_ne_top] at hM₀_gt
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp hM₀_gt))).mp hM₀_gt
    have hlogM₀ : 0 < Real.log (M₀ : ℝ) := log_nat_pos hM₀
    have hgap : 0 < r - a.toReal := sub_pos.mpr ha_lt_r
    obtain ⟨K, hK⟩ := exists_nat_gt (a.toReal / (r - a.toReal))
    have hK_ge : ∀ k : ℕ, K ≤ k → a.toReal < ((k : ℝ) / ((k : ℝ) + 1)) * r := by
      intro k hk
      have hk_gt : a.toReal / (r - a.toReal) < (k : ℝ) :=
        lt_of_lt_of_le hK (by exact_mod_cast hk)
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_mul_eq_mul_div, lt_div_iff₀ hk1_pos]
      have : a.toReal < (k : ℝ) * (r - a.toReal) := (div_lt_iff₀ hgap).mp hk_gt
      linarith
    filter_upwards [eventually_ge_atTop (max (M₀ ^ max K 1) 2)] with M hM
    have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
    have hM_pow : M₀ ^ max K 1 ≤ M := le_trans (le_max_left _ _) hM
    set k := Nat.log M₀ M
    have hk_ge : max K 1 ≤ k := (Nat.le_log_iff_pow_le (by omega : 1 < M₀) (by omega)).mpr hM_pow
    have hk_K : K ≤ k := le_trans (le_max_left _ _) hk_ge
    have hk_pos : 1 ≤ k := le_trans (le_max_right _ _) hk_ge
    have hpow_le : M₀ ^ k ≤ M := Nat.pow_log_le_self M₀ (by omega)
    have hpow_gt : M < M₀ ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < M₀) M
    have hφ_ge : lowerDilation ω M₀ ^ k ≤ lowerDilation ω M :=
      le_trans (hω.lowerDilation_pow_le (by omega) k)
        (hω.lowerDilation_mono (Nat.one_le_pow k M₀ (by omega)) hpow_le)
    have hlog_φ : (k : ℝ) * Real.log (lowerDilation ω M₀) ≤ Real.log (lowerDilation ω M) := by
      have h := Real.log_le_log (pow_pos (hω.lowerDilation_pos (by omega)) k) hφ_ge
      simpa [Real.log_pow] using h
    have hlog_M : Real.log (M : ℝ) ≤ ((k : ℝ) + 1) * Real.log (M₀ : ℝ) := by
      have h : (M : ℝ) ≤ ((M₀ ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hpow_gt.le
      have hlog := Real.log_le_log (by positivity) h
      simpa [Real.log_pow, Nat.cast_add, Nat.cast_one] using hlog
    have hquot : ((k : ℝ) / ((k : ℝ) + 1)) * r ≤
        Real.log (lowerDilation ω M) / Real.log (M : ℝ) := by
      have hlogM_pos : 0 < Real.log (M : ℝ) := log_nat_pos hM2
      have hden_pos : 0 < ((k : ℝ) + 1) * Real.log (M₀ : ℝ) := by positivity
      calc ((k : ℝ) / ((k : ℝ) + 1)) * r
          = ((k : ℝ) * Real.log (lowerDilation ω M₀)) /
              (((k : ℝ) + 1) * Real.log (M₀ : ℝ)) := by
            simp only [r]; field_simp
        _ ≤ Real.log (lowerDilation ω M) / (((k : ℝ) + 1) * Real.log (M₀ : ℝ)) :=
            div_le_div_of_nonneg_right hlog_φ hden_pos.le
        _ ≤ Real.log (lowerDilation ω M) / Real.log (M : ℝ) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (hω.one_le_lowerDilation (by omega)))
              hlogM_pos hlog_M
    have hlt_real : a.toReal < Real.log (lowerDilation ω M) / Real.log (M : ℝ) :=
      lt_of_lt_of_le (hK_ge k hk_K) hquot
    rw [← ENNReal.ofReal_toReal ha_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (lt_of_le_of_lt ENNReal.toReal_nonneg hlt_real)).mpr hlt_real
  · intro b hb
    filter_upwards [eventually_ge_atTop 2] with M hM
    exact lt_of_le_of_lt (le_lowerDilationIndex_of_ge_two hM) hb

/-- The normalized logarithmic upper dilation sequence converges to `upperDilationIndex ω` in
`ℝ≥0∞`. -/
theorem IsWeight.tendsto_upperDilationIndex (hω : IsWeight ω) :
    Tendsto
      (fun M : ℕ ↦
        if upperDilation ω M = ⊤ then ⊤
        else ENNReal.ofReal (Real.log (upperDilation ω M).toReal / Real.log (M : ℝ)))
      atTop (𝓝 (upperDilationIndex ω)) := by
  rw [tendsto_order]
  refine ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_ge_atTop 2] with M hM
    refine lt_of_lt_of_le ha ?_
    by_cases hfin : upperDilation ω M = ⊤
    · simp [hfin]
    · simp [hfin, upperDilationIndex_le_of_ge_two hM hfin]
  · intro b hb
    have hb' : upperDilationIndex ω < b := hb
    rw [upperDilationIndex_def, iInf_lt_iff] at hb'
    obtain ⟨⟨M₀, hM₀⟩, hM₀_lt⟩ := hb'
    have hfin₀ : upperDilation ω M₀ ≠ ⊤ := by
      intro htop
      simp [htop] at hM₀_lt
    simp only [hfin₀, ↓reduceIte] at hM₀_lt
    have hdoub : IsDoubling ω :=
      hω.isDoubling_iff_exists_upperDilation_lt_top.mpr ⟨M₀, hM₀, lt_top_iff_ne_top.mpr hfin₀⟩
    by_cases hb_top : b = ⊤
    · subst hb_top
      filter_upwards [eventually_ge_atTop 2] with M hM
      have hfinM : upperDilation ω M ≠ ⊤ := hdoub.upperDilation_ne_top (by omega)
      simp [hfinM]
    · set r := Real.log (upperDilation ω M₀).toReal / Real.log (M₀ : ℝ)
      have hr_nonneg : 0 ≤ r := log_upperDilation_div_nonneg hω hM₀ hfin₀
      have hr_lt_b : r < b.toReal := by
        rw [← ENNReal.ofReal_toReal hb_top] at hM₀_lt
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr_nonneg).mp hM₀_lt
      have hb_pos : 0 < b.toReal := lt_of_le_of_lt hr_nonneg hr_lt_b
      have hlogM₀ : 0 < Real.log (M₀ : ℝ) := log_nat_pos hM₀
      have hgap : 0 < b.toReal - r := sub_pos.mpr hr_lt_b
      obtain ⟨K, hK⟩ := exists_nat_gt (r / (b.toReal - r))
      have hK_ge : ∀ k : ℕ, K ≤ k → 1 ≤ k → (((k : ℝ) + 1) / (k : ℝ)) * r < b.toReal := by
        intro k hk hk1
        have hk_gt : r / (b.toReal - r) < (k : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hk)
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hk_pos]
        have : r < (k : ℝ) * (b.toReal - r) := (div_lt_iff₀ hgap).mp hk_gt
        linarith
      filter_upwards [eventually_ge_atTop (max (M₀ ^ max K 1) 2)] with M hM
      have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
      have hM_pow : M₀ ^ max K 1 ≤ M := le_trans (le_max_left _ _) hM
      have hfinM : upperDilation ω M ≠ ⊤ := hdoub.upperDilation_ne_top (by omega)
      simp only [hfinM, ↓reduceIte]
      set k := Nat.log M₀ M
      have hk_ge : max K 1 ≤ k :=
        (Nat.le_log_iff_pow_le (by omega : 1 < M₀) (by omega)).mpr hM_pow
      have hk_K : K ≤ k := le_trans (le_max_left _ _) hk_ge
      have hk_pos : 1 ≤ k := le_trans (le_max_right _ _) hk_ge
      have hpow_le : M₀ ^ k ≤ M := Nat.pow_log_le_self M₀ (by omega)
      have hpow_gt : M < M₀ ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < M₀) M
      have hΦ_le : (upperDilation ω M).toReal ≤ (upperDilation ω M₀).toReal ^ (k + 1) := by
        have h1 : upperDilation ω M ≤ upperDilation ω (M₀ ^ (k + 1)) :=
          hω.upperDilation_mono (by omega) hpow_gt.le
        have h2 : upperDilation ω (M₀ ^ (k + 1)) ≤ (upperDilation ω M₀) ^ (k + 1) :=
          hω.upperDilation_pow_le (by omega) (k + 1)
        have h := ENNReal.toReal_mono (ENNReal.pow_ne_top hfin₀) (le_trans h1 h2)
        simpa [ENNReal.toReal_pow] using h
      have hΦ_pos : 0 < (upperDilation ω M).toReal :=
        lt_of_lt_of_le zero_lt_one (hω.one_le_toReal_upperDilation (by omega) hfinM)
      have hlog_Φ : Real.log (upperDilation ω M).toReal ≤
          ((k : ℝ) + 1) * Real.log (upperDilation ω M₀).toReal := by
        have h := Real.log_le_log hΦ_pos hΦ_le
        simpa [Real.log_pow, Nat.cast_add, Nat.cast_one] using h
      have hlog_M : (k : ℝ) * Real.log (M₀ : ℝ) ≤ Real.log (M : ℝ) := by
        have h : ((M₀ ^ k : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hpow_le
        have hlog := Real.log_le_log (by positivity) h
        simpa [Real.log_pow] using hlog
      have hquot : Real.log (upperDilation ω M).toReal / Real.log (M : ℝ) ≤
          (((k : ℝ) + 1) / (k : ℝ)) * r := by
        have hlogM_pos : 0 < Real.log (M : ℝ) := log_nat_pos hM2
        have hden_pos : 0 < (k : ℝ) * Real.log (M₀ : ℝ) := by positivity
        calc Real.log (upperDilation ω M).toReal / Real.log (M : ℝ)
            ≤ (((k : ℝ) + 1) * Real.log (upperDilation ω M₀).toReal) / Real.log (M : ℝ) :=
              div_le_div_of_nonneg_right hlog_Φ hlogM_pos.le
          _ ≤ (((k : ℝ) + 1) * Real.log (upperDilation ω M₀).toReal) /
                ((k : ℝ) * Real.log (M₀ : ℝ)) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (by positivity)
                  (Real.log_nonneg (hω.one_le_toReal_upperDilation (by omega) hfin₀)))
                hden_pos hlog_M
          _ = (((k : ℝ) + 1) / (k : ℝ)) * r := by
              simp only [r]; field_simp
      have hlt_real : Real.log (upperDilation ω M).toReal / Real.log (M : ℝ) < b.toReal :=
        lt_of_le_of_lt hquot (hK_ge k hk_K hk_pos)
      rw [← ENNReal.ofReal_toReal hb_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr hlt_real

/-! ### Power Weights and Summing-Weight Comparisons -/

/-- Raising a weight to a positive real power `q > 0` yields a weight whose lower dilation is the
`q`-th power of the original lower dilation. -/
lemma IsWeight.rpow (hω : IsWeight ω) {q : ℝ} (hq : 0 < q) :
    IsWeight (fun n ↦ (ω n) ^ q) := by
  refine ⟨Real.rpow_pos_of_pos hω.pos_one q,
    fun m n hm hmn ↦ Real.rpow_le_rpow (hω.nonneg hm) (hω.mono hm hmn) hq.le, ?_⟩
  exact (tendsto_rpow_atTop hq).comp hω.tendsto_atTop

lemma IsWeight.lowerDilation_rpow (hω : IsWeight ω) {q : ℝ} (hq : 0 < q) {M : ℕ} (hM : 1 ≤ M) :
    lowerDilation (fun n ↦ (ω n) ^ q) M = (lowerDilation ω M) ^ q := by
  have hωq := hω.rpow hq
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    set c := lowerDilation (fun n ↦ (ω n) ^ q) M
    have hc_pos : 0 < c := hωq.lowerDilation_pos hM
    have hle : ∀ k, 1 ≤ k → c ^ q⁻¹ ≤ ω (M * k) / ω k := by
      intro k hk
      have h := hωq.lowerDilation_le_ratio hM hk
      have hdiv : (ω (M * k)) ^ q / (ω k) ^ q = (ω (M * k) / ω k) ^ q :=
        (Real.div_rpow (hω.nonneg (Nat.mul_pos hM hk)) (hω.nonneg hk) q).symm
      rw [hdiv] at h
      have hinv := Real.rpow_le_rpow hc_pos.le h (inv_nonneg.mpr hq.le)
      rwa [← Real.rpow_mul (div_nonneg (hω.nonneg (Nat.mul_pos hM hk)) (hω.nonneg hk)),
        mul_inv_cancel₀ hq.ne', Real.rpow_one] at hinv
    have hinf : c ^ q⁻¹ ≤ lowerDilation ω M := (hω.le_lowerDilation_iff hM).mpr hle
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hc_pos.le _) hinf hq.le
    rw [← Real.rpow_mul hc_pos.le, inv_mul_cancel₀ hq.ne', Real.rpow_one] at hpow
    linarith
  · rw [hωq.le_lowerDilation_iff hM]
    intro k hk
    rw [← Real.div_rpow (hω.nonneg (Nat.mul_pos hM hk)) (hω.nonneg hk) q]
    exact Real.rpow_le_rpow (hω.lowerDilation_pos hM).le
      (hω.lowerDilation_le_ratio hM hk) hq.le

lemma IsWeight.lowerDilationIndex_rpow_pos (hω : IsWeight ω) {q : ℝ} (hq : 0 < q)
    (hi : 0 < lowerDilationIndex ω) :
    0 < lowerDilationIndex (fun n ↦ (ω n) ^ q) := by
  rw [lowerDilationIndex_def, lt_iSup_iff] at hi
  obtain ⟨⟨M, hM⟩, hM_pos⟩ := hi
  have hlog_pos : 0 < Real.log (lowerDilation ω M) / Real.log (M : ℝ) :=
    ENNReal.ofReal_pos.mp hM_pos
  have hlogφ_pos : 0 < Real.log (lowerDilation ω M) :=
    (div_pos_iff_of_pos_right (log_nat_pos hM)).mp hlog_pos
  refine lt_of_lt_of_le ?_ (le_lowerDilationIndex_of_ge_two (ω := fun n ↦ (ω n) ^ q) hM)
  rw [hω.lowerDilation_rpow hq (by omega), Real.log_rpow (hω.lowerDilation_pos (by omega))]
  exact ENNReal.ofReal_pos.mpr (div_pos (mul_pos hq hlogφ_pos) (log_nat_pos hM))

/-- If `ω` is `θ`-doubling with positive lower dilation index and `q > 0`, then `n ↦ (ω n) ^ q`
is `(θ ^ q)`-doubling with positive lower dilation index. -/
theorem IsDoublingWeight.rpow {θ : ℝ} (hω : IsDoublingWeight ω θ) {q : ℝ} (hq : 0 < q)
    (hi : 0 < lowerDilationIndex ω) :
    IsDoublingWeight (fun n ↦ (ω n) ^ q) (θ ^ q) ∧
      0 < lowerDilationIndex (fun n ↦ (ω n) ^ q) := by
  refine ⟨⟨hω.isWeight.rpow hq, Real.one_le_rpow hω.one_le hq.le, fun n hn ↦ ?_⟩,
    hω.isWeight.lowerDilationIndex_rpow_pos hq hi⟩
  calc (ω (2 * n)) ^ q
      ≤ (θ * ω n) ^ q :=
        Real.rpow_le_rpow (hω.isWeight.nonneg (by omega)) (hω.doubling hn) hq.le
    _ = θ ^ q * (ω n) ^ q :=
        Real.mul_rpow hω.pos_const.le (hω.isWeight.nonneg hn)

/-- If `ω` is `θ`-doubling, then $\omega(N) \le \frac{\theta}{\ln 2} \widetilde{\omega}(N)$ for
every $N \ge 1$. -/
theorem IsDoublingWeight.le_mul_summingWeight {θ : ℝ} (hω : IsDoublingWeight ω θ)
    {N : ℕ} (hN : 1 ≤ N) :
    ω N ≤ (θ / Real.log 2) * PaperLib.WeightDilation.summingWeight ω N := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  by_cases hN1 : N = 1
  · subst hN1
    rw [summingWeight_one]
    have hcoeff : 1 ≤ θ / Real.log 2 := by
      rw [one_le_div hlog2_pos]
      linarith [hω.one_le]
    nlinarith [hω.isWeight.pos_one]
  · set M := (N + 1) / 2
    have hM1 : 1 ≤ M := by omega
    have h2M_ge : N ≤ 2 * M := by omega
    have hsub : Finset.Ico M (2 * M) ⊆ Finset.Icc 1 N := by
      intro k hk
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
      omega
    have hsum_ge : ∑ k ∈ Finset.Ico M (2 * M), ω k / (k : ℝ) ≤
        PaperLib.WeightDilation.summingWeight ω N := by
      rw [summingWeight_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ ?_
      exact div_nonneg (hω.isWeight.nonneg (Finset.mem_Icc.mp hk).1) (Nat.cast_nonneg k)
    have hω_le : ω N ≤ θ * ω M :=
      le_trans (hω.isWeight.mono hN h2M_ge) (hω.doubling hM1)
    have hterm : ∑ k ∈ Finset.Ico M (2 * M), ω M * ((1 : ℝ) / (k : ℝ)) ≤
        ∑ k ∈ Finset.Ico M (2 * M), ω k / (k : ℝ) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right
        (hω.isWeight.mono hM1 (Finset.mem_Ico.mp hk).1) (Nat.cast_nonneg k)
    rw [← Finset.mul_sum] at hterm
    have hlog := harmonic_tail_ge_log_two M hM1
    have hstep : ω M * Real.log 2 ≤ PaperLib.WeightDilation.summingWeight ω N := by
      have := mul_le_mul_of_nonneg_left hlog (hω.isWeight.nonneg hM1)
      linarith
    have hmul : θ * (ω M * Real.log 2) ≤ θ * PaperLib.WeightDilation.summingWeight ω N :=
      mul_le_mul_of_nonneg_left hstep hω.pos_const.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    nlinarith

/-- For a weight `ω`, the ratio $\widetilde{\omega}(N) / \omega(N)$ is uniformly bounded above on
$N \ge 1$ if and only if $i_\omega > 0$. -/
theorem IsWeight.summingWeight_div_bddAbove_iff (hω : IsWeight ω) :
    (∃ C > 0, ∀ N, 1 ≤ N → PaperLib.WeightDilation.summingWeight ω N ≤ C * ω N) ↔
      0 < lowerDilationIndex ω := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    obtain ⟨r, hr⟩ := exists_nat_gt (C / Real.log 2)
    set R := max r 1
    have hR1 : 1 ≤ R := le_max_right _ _
    have hR_gt : C / Real.log 2 < (R : ℝ) := lt_of_lt_of_le hr (by exact_mod_cast le_max_left r 1)
    have hM₀ : 2 ≤ 2 ^ R := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ R := Nat.pow_le_pow_right (by omega) hR1
    have hφ_ge : (R : ℝ) * Real.log 2 / C ≤ lowerDilation ω (2 ^ R) := by
      rw [hω.le_lowerDilation_iff (by omega)]
      intro k hk
      have hblocks : (R : ℝ) * Real.log 2 ≤
          ∑ n ∈ Finset.Ico k (2 ^ R * k), (1 : ℝ) / (n : ℝ) := by
        clear hr hR_gt hM₀ hR1
        induction R with
        | zero => simp
        | succ m ih =>
          have hdisj : Disjoint (Finset.Ico k (2 ^ m * k))
              (Finset.Ico (2 ^ m * k) (2 ^ (m + 1) * k)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_Ico] at hx1 hx2
            omega
          have hpow1 : k ≤ 2 ^ m * k := Nat.le_mul_of_pos_left k (by positivity)
          have hpow2 : 2 ^ m * k ≤ 2 ^ (m + 1) * k :=
            Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))
          have hunion : Finset.Ico k (2 ^ (m + 1) * k) =
              Finset.Ico k (2 ^ m * k) ∪ Finset.Ico (2 ^ m * k) (2 ^ (m + 1) * k) := by
            ext x
            simp only [Finset.mem_Ico, Finset.mem_union]
            omega
          rw [hunion, Finset.sum_union hdisj]
          have hblock := harmonic_tail_ge_log_two (2 ^ m * k) (Nat.mul_pos (by positivity) hk)
          have h2eq : 2 * (2 ^ m * k) = 2 ^ (m + 1) * k := by ring
          rw [h2eq] at hblock
          push_cast
          linarith
      have hsub : Finset.Ico k (2 ^ R * k) ⊆ Finset.Icc 1 (2 ^ R * k) := by
        intro n hn
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
        omega
      have hsum_ge :
          ω k * ((R : ℝ) * Real.log 2) ≤ PaperLib.WeightDilation.summingWeight ω (2 ^ R * k) := by
        calc ω k * ((R : ℝ) * Real.log 2)
            ≤ ω k * ∑ n ∈ Finset.Ico k (2 ^ R * k), (1 : ℝ) / (n : ℝ) :=
              mul_le_mul_of_nonneg_left hblocks (hω.nonneg hk)
          _ = ∑ n ∈ Finset.Ico k (2 ^ R * k), ω k / (n : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
          _ ≤ ∑ n ∈ Finset.Ico k (2 ^ R * k), ω n / (n : ℝ) := by
              refine Finset.sum_le_sum fun n hn ↦ div_le_div_of_nonneg_right
                (hω.mono hk (Finset.mem_Ico.mp hn).1) (Nat.cast_nonneg n)
          _ ≤ PaperLib.WeightDilation.summingWeight ω (2 ^ R * k) := by
              rw [summingWeight_def]
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦
                div_nonneg (hω.nonneg (Finset.mem_Icc.mp hn).1) (Nat.cast_nonneg n)
      have hup := hbound (2 ^ R * k) (Nat.mul_pos (by positivity) hk)
      have _hcomb : ω k * ((R : ℝ) * Real.log 2) ≤ C * ω (2 ^ R * k) := le_trans hsum_ge hup
      rw [div_le_div_iff₀ hC (hω.pos hk)]
      linarith
    have hgt1 : 1 < lowerDilation ω (2 ^ R) := by
      have : 1 < (R : ℝ) * Real.log 2 / C := by
        rw [one_lt_div hC]
        exact (div_lt_iff₀ hlog2).mp hR_gt
      linarith
    refine lt_of_lt_of_le ?_ (le_lowerDilationIndex_of_ge_two (ω := ω) hM₀)
    exact ENNReal.ofReal_pos.mpr (div_pos (Real.log_pos hgt1) (log_nat_pos hM₀))
  · intro hi
    rw [lowerDilationIndex_def, lt_iSup_iff] at hi
    obtain ⟨⟨M, hM⟩, hM_pos⟩ := hi
    have hlog_pos : 0 < Real.log (lowerDilation ω M) / Real.log (M : ℝ) :=
      ENNReal.ofReal_pos.mp hM_pos
    have hlogφ_pos : 0 < Real.log (lowerDilation ω M) :=
      (div_pos_iff_of_pos_right (log_nat_pos hM)).mp hlog_pos
    set φ := lowerDilation ω M
    have hφ_gt1 : 1 < φ := by
      by_contra hle
      push Not at hle
      have := Real.log_nonpos (hω.lowerDilation_pos (by omega)).le hle
      linarith
    have hφ_inv_lt : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ_gt1
    have hgeom_den : 0 < 1 - φ⁻¹ := sub_pos.mpr hφ_inv_lt
    refine ⟨(M : ℝ) * (1 + (1 - φ⁻¹)⁻¹), by positivity, fun N hN ↦ ?_⟩
    set K := Nat.log M N
    have hMK_le : M ^ K ≤ N := Nat.pow_log_le_self M (by omega)
    have hcover : Finset.Icc 1 N ⊆
        (Finset.range (K + 1)).biUnion
          (fun j ↦ Finset.Ico (M ^ j) (M ^ (j + 1)) ∩ Finset.Icc 1 N) := by
      intro n hn
      simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter,
        Finset.mem_Ico] at hn ⊢
      refine ⟨Nat.log M n, ?_, ⟨Nat.pow_log_le_self M (by omega),
        Nat.lt_pow_succ_log_self (by omega : 1 < M) n⟩, hn⟩
      exact Nat.lt_succ_of_le (Nat.log_mono_right hn.2)
    have hdisj : Set.PairwiseDisjoint (Finset.range (K + 1) : Set ℕ)
        (fun j ↦ Finset.Ico (M ^ j) (M ^ (j + 1)) ∩ Finset.Icc 1 N) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxi hxj
      simp only [Finset.mem_inter, Finset.mem_Ico] at hxi hxj
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · have hle : M ^ (i + 1) ≤ M ^ j := Nat.pow_le_pow_right (by omega) hlt
        omega
      · have hle : M ^ (j + 1) ≤ M ^ i := Nat.pow_le_pow_right (by omega) hgt
        omega
    have hsum_le : PaperLib.WeightDilation.summingWeight ω N ≤
        ∑ j ∈ Finset.range (K + 1),
          ∑ n ∈ Finset.Ico (M ^ j) (M ^ (j + 1)) ∩ Finset.Icc 1 N, ω n / (n : ℝ) := by
      rw [summingWeight_def, ← Finset.sum_biUnion hdisj]
      refine Finset.sum_le_sum_of_subset_of_nonneg hcover fun n hn _ ↦ ?_
      simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_Icc] at hn
      obtain ⟨_, _, _, hn1, _⟩ := hn
      exact div_nonneg (hω.nonneg hn1) (Nat.cast_nonneg n)
    have hblock_top : ∑ n ∈ Finset.Ico (M ^ K) (M ^ (K + 1)) ∩ Finset.Icc 1 N, ω n / (n : ℝ) ≤
        (M : ℝ) * ω N := by
      have hcard : (Finset.Ico (M ^ K) (M ^ (K + 1)) ∩ Finset.Icc 1 N).card ≤ M ^ (K + 1) := by
        calc (Finset.Ico (M ^ K) (M ^ (K + 1)) ∩ Finset.Icc 1 N).card
            ≤ (Finset.Ico (M ^ K) (M ^ (K + 1))).card :=
              Finset.card_le_card Finset.inter_subset_left
          _ = M ^ (K + 1) - M ^ K := Nat.card_Ico _ _
          _ ≤ M ^ (K + 1) := Nat.sub_le _ _
      calc ∑ n ∈ Finset.Ico (M ^ K) (M ^ (K + 1)) ∩ Finset.Icc 1 N, ω n / (n : ℝ)
          ≤ ∑ _n ∈ Finset.Ico (M ^ K) (M ^ (K + 1)) ∩ Finset.Icc 1 N,
              ω N / ((M ^ K : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_Icc] at hn
            calc ω n / (n : ℝ)
                ≤ ω N / (n : ℝ) :=
                  div_le_div_of_nonneg_right (hω.mono hn.2.1 hn.2.2) (Nat.cast_nonneg n)
              _ ≤ ω N / ((M ^ K : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_left (hω.nonneg hN)
                    (by exact_mod_cast Nat.pow_pos (by omega : 0 < M))
                    (by exact_mod_cast hn.1.1)
        _ = ((Finset.Ico (M ^ K) (M ^ (K + 1)) ∩ Finset.Icc 1 N).card : ℝ) *
              (ω N / ((M ^ K : ℕ) : ℝ)) := by simp
        _ ≤ ((M ^ (K + 1) : ℕ) : ℝ) * (ω N / ((M ^ K : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
              (div_nonneg (hω.nonneg hN) (Nat.cast_nonneg _))
        _ = (M : ℝ) * ω N := by
            push_cast
            have hMK_ne : (M : ℝ) ^ K ≠ 0 := pow_ne_zero K (by positivity)
            rw [pow_succ]
            field_simp
    have hblock_lt : ∀ j ∈ Finset.range K,
        ∑ n ∈ Finset.Ico (M ^ j) (M ^ (j + 1)) ∩ Finset.Icc 1 N, ω n / (n : ℝ) ≤
          (M : ℝ) * (φ⁻¹ ^ (K - 1 - j) * ω N) := by
      intro j hj
      have hjK : j < K := Finset.mem_range.mp hj
      have hcard : (Finset.Ico (M ^ j) (M ^ (j + 1)) ∩ Finset.Icc 1 N).card ≤ M ^ (j + 1) := by
        calc (Finset.Ico (M ^ j) (M ^ (j + 1)) ∩ Finset.Icc 1 N).card
            ≤ (Finset.Ico (M ^ j) (M ^ (j + 1))).card :=
              Finset.card_le_card Finset.inter_subset_left
          _ = M ^ (j + 1) - M ^ j := Nat.card_Ico _ _
          _ ≤ M ^ (j + 1) := Nat.sub_le _ _
      have hterm : ∀ n ∈ Finset.Ico (M ^ j) (M ^ (j + 1)) ∩ Finset.Icc 1 N,
          ω n / (n : ℝ) ≤ (φ⁻¹ ^ (K - 1 - j) * ω N) / ((M ^ j : ℕ) : ℝ) := by
        intro n hn
        simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_Icc] at hn
        have hmul_le : M ^ (K - 1 - j) * n ≤ N := by
          have h1 : M ^ (K - 1 - j) * n ≤ M ^ (K - 1 - j) * M ^ (j + 1) :=
            Nat.mul_le_mul_left _ hn.1.2.le
          have h2 : M ^ (K - 1 - j) * M ^ (j + 1) = M ^ K := by
            rw [← pow_add]
            congr 1
            omega
          omega
        have hφ_pow : φ ^ (K - 1 - j) ≤ ω (M ^ (K - 1 - j) * n) / ω n :=
          le_trans (hω.lowerDilation_pow_le (by omega) (K - 1 - j))
            (hω.lowerDilation_le_ratio (Nat.one_le_pow _ M (by omega)) hn.2.1)
        have hωn_le : ω n ≤ φ⁻¹ ^ (K - 1 - j) * ω N := by
          have h1 : φ ^ (K - 1 - j) * ω n ≤ ω (M ^ (K - 1 - j) * n) :=
            (le_div_iff₀ (hω.pos hn.2.1)).mp hφ_pow
          have h2 : ω (M ^ (K - 1 - j) * n) ≤ ω N :=
            hω.mono (Nat.mul_pos (Nat.pow_pos (by omega)) hn.2.1) hmul_le
          have hφ_pos : 0 < φ ^ (K - 1 - j) := pow_pos (by linarith) _
          rw [inv_pow, inv_mul_eq_div, le_div_iff₀' hφ_pos]
          linarith
        calc ω n / (n : ℝ)
            ≤ (φ⁻¹ ^ (K - 1 - j) * ω N) / (n : ℝ) :=
              div_le_div_of_nonneg_right hωn_le (Nat.cast_nonneg n)
          _ ≤ (φ⁻¹ ^ (K - 1 - j) * ω N) / ((M ^ j : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (mul_nonneg (by positivity) (hω.nonneg hN))
                (by exact_mod_cast Nat.pow_pos (by omega : 0 < M))
                (by exact_mod_cast hn.1.1)
      calc ∑ n ∈ Finset.Ico (M ^ j) (M ^ (j + 1)) ∩ Finset.Icc 1 N, ω n / (n : ℝ)
          ≤ ∑ _n ∈ Finset.Ico (M ^ j) (M ^ (j + 1)) ∩ Finset.Icc 1 N,
              (φ⁻¹ ^ (K - 1 - j) * ω N) / ((M ^ j : ℕ) : ℝ) := Finset.sum_le_sum hterm
        _ = ((Finset.Ico (M ^ j) (M ^ (j + 1)) ∩ Finset.Icc 1 N).card : ℝ) *
              ((φ⁻¹ ^ (K - 1 - j) * ω N) / ((M ^ j : ℕ) : ℝ)) := by simp
        _ ≤ ((M ^ (j + 1) : ℕ) : ℝ) * ((φ⁻¹ ^ (K - 1 - j) * ω N) / ((M ^ j : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
              (div_nonneg (mul_nonneg (by positivity) (hω.nonneg hN)) (Nat.cast_nonneg _))
        _ = (M : ℝ) * (φ⁻¹ ^ (K - 1 - j) * ω N) := by
            push_cast
            have hMj_ne : (M : ℝ) ^ j ≠ 0 := pow_ne_zero j (by positivity)
            rw [pow_succ]
            field_simp
    rw [Finset.sum_range_succ] at hsum_le
    have hlt_sum : ∑ j ∈ Finset.range K,
        ∑ n ∈ Finset.Ico (M ^ j) (M ^ (j + 1)) ∩ Finset.Icc 1 N, ω n / (n : ℝ) ≤
        (M : ℝ) * (1 - φ⁻¹)⁻¹ * ω N := by
      calc ∑ j ∈ Finset.range K,
            ∑ n ∈ Finset.Ico (M ^ j) (M ^ (j + 1)) ∩ Finset.Icc 1 N, ω n / (n : ℝ)
          ≤ ∑ j ∈ Finset.range K, (M : ℝ) * (φ⁻¹ ^ (K - 1 - j) * ω N) :=
            Finset.sum_le_sum hblock_lt
        _ = (M : ℝ) * ω N * ∑ j ∈ Finset.range K, φ⁻¹ ^ (K - 1 - j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (M : ℝ) * ω N * ∑ i ∈ Finset.range K, φ⁻¹ ^ i := by
            congr 1
            refine Finset.sum_bij (fun j _ ↦ K - 1 - j) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
            · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_range] at hj₁ hj₂; omega
            · intro i hi
              refine ⟨K - 1 - i, ?_, ?_⟩ <;> (simp only [Finset.mem_range] at hi ⊢; omega)
            · intro j _; rfl
        _ ≤ (M : ℝ) * ω N * (1 - φ⁻¹)⁻¹ := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg M) (hω.nonneg hN))
            rw [geom_sum_eq hφ_inv_lt.ne]
            have hnum : 1 - φ⁻¹ ^ K ≤ 1 := by
              have : 0 ≤ φ⁻¹ ^ K := pow_nonneg (inv_nonneg.mpr (by linarith)) K
              linarith
            calc (φ⁻¹ ^ K - 1) / (φ⁻¹ - 1)
                = (1 - φ⁻¹ ^ K) / (1 - φ⁻¹) := by
                  rw [← neg_div_neg_eq]; ring_nf
              _ ≤ 1 / (1 - φ⁻¹) := div_le_div_of_nonneg_right hnum hgeom_den.le
              _ = (1 - φ⁻¹)⁻¹ := one_div _
        _ = (M : ℝ) * (1 - φ⁻¹)⁻¹ * ω N := by ring
    linarith

/-- If `ω` is a doubling weight with positive lower dilation index, then `ω` and its summing
weight `summingWeight ω` are equivalent up to positive multiplicative constants. -/
theorem IsDoubling.summingWeight_equiv (hω : IsDoubling ω) (hi : 0 < lowerDilationIndex ω) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ N, 1 ≤ N →
      c₁ * ω N ≤ PaperLib.WeightDilation.summingWeight ω N ∧
        PaperLib.WeightDilation.summingWeight ω N ≤ c₂ * ω N := by
  obtain ⟨θ, hθ⟩ := hω
  obtain ⟨c₂, hc₂, hup⟩ := hθ.isWeight.summingWeight_div_bddAbove_iff.mpr hi
  refine ⟨Real.log 2 / θ, div_pos (Real.log_pos one_lt_two) hθ.pos_const, c₂, hc₂, fun N hN ↦ ?_⟩
  refine ⟨?_, hup N hN⟩
  have hlow := hθ.le_mul_summingWeight hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hθ_pos : 0 < θ := hθ.pos_const
  rw [div_mul_eq_mul_div, div_le_iff₀ hθ_pos]
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2] at hlow
  linarith

/-- If `ω` is a doubling weight and `upperDilationIndex ω < ENNReal.ofReal α`, then there exists
`C > 0` such that `ω (M * k) ≤ C * (M : ℝ) ^ α * ω k` for all `M, k ≥ 1`. -/
theorem IsDoubling.exists_mul_rpow_bound (hω : IsDoubling ω) {α : ℝ}
    (hα : upperDilationIndex ω < ENNReal.ofReal α) :
    ∃ C > 0, ∀ M k, 1 ≤ M → 1 ≤ k → ω (M * k) ≤ C * (M : ℝ) ^ α * ω k := by
  have hα_pos : 0 < α := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hα
    exact not_lt_zero hα
  have htend := hω.isWeight.tendsto_upperDilationIndex
  have hev : ∀ᶠ M in atTop,
      (if upperDilation ω M = ⊤ then ⊤
       else ENNReal.ofReal (Real.log (upperDilation ω M).toReal / Real.log (M : ℝ))) <
        ENNReal.ofReal α :=
    htend.eventually (gt_mem_nhds hα)
  rw [eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  set M₁ := max M₀ 2
  have hM₁_ge2 : 2 ≤ M₁ := le_max_right _ _
  have hbig : ∀ M, M₁ ≤ M → ∀ k, 1 ≤ k → ω (M * k) ≤ (M : ℝ) ^ α * ω k := by
    intro M hM k hk
    have hM2 : 2 ≤ M := le_trans hM₁_ge2 hM
    have hfinM : upperDilation ω M ≠ ⊤ := hω.upperDilation_ne_top (by omega)
    have hlt := hM₀ M (le_trans (le_max_left _ _) hM)
    simp only [hfinM, ↓reduceIte] at hlt
    have hlog_lt : Real.log (upperDilation ω M).toReal / Real.log (M : ℝ) < α :=
      (ENNReal.ofReal_lt_ofReal_iff hα_pos).mp hlt
    have hlogM : 0 < Real.log (M : ℝ) := log_nat_pos hM2
    have hlog_le : Real.log (upperDilation ω M).toReal ≤ α * Real.log (M : ℝ) :=
      ((div_lt_iff₀ hlogM).mp hlog_lt).le
    have hΦ_le : (upperDilation ω M).toReal ≤ (M : ℝ) ^ α := by
      have hΦ_pos : 0 < (upperDilation ω M).toReal :=
        lt_of_lt_of_le zero_lt_one (hω.isWeight.one_le_toReal_upperDilation (by omega) hfinM)
      rw [← Real.exp_log hΦ_pos, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (M : ℝ))]
      exact Real.exp_le_exp.mpr (by linarith)
    calc ω (M * k)
        ≤ (upperDilation ω M).toReal * ω k :=
          hω.isWeight.mul_le_upperDilation_toReal hk hfinM
      _ ≤ (M : ℝ) ^ α * ω k :=
          mul_le_mul_of_nonneg_right hΦ_le (hω.isWeight.nonneg hk)
  refine ⟨(M₁ : ℝ) ^ α, Real.rpow_pos_of_pos (by positivity) α, fun M k hM hk ↦ ?_⟩
  by_cases hle : M₁ ≤ M
  · calc ω (M * k)
        ≤ (M : ℝ) ^ α * ω k := hbig M hle k hk
      _ ≤ (M₁ : ℝ) ^ α * (M : ℝ) ^ α * ω k := by
          have h1 : 1 ≤ (M₁ : ℝ) ^ α :=
            Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ M₁)) hα_pos.le
          have hnonneg : 0 ≤ (M : ℝ) ^ α * ω k :=
            mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) α) (hω.isWeight.nonneg hk)
          nlinarith
  · push Not at hle
    have h1 : ω (M * k) ≤ ω (M₁ * k) :=
      hω.isWeight.mono (Nat.mul_pos hM hk) (Nat.mul_le_mul_right k hle.le)
    have h2 : ω (M₁ * k) ≤ (M₁ : ℝ) ^ α * ω k := hbig M₁ le_rfl k hk
    have h3 : 1 ≤ (M : ℝ) ^ α :=
      Real.one_le_rpow (by exact_mod_cast hM) hα_pos.le
    have hnonneg : 0 ≤ (M₁ : ℝ) ^ α * ω k :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M₁) α) (hω.isWeight.nonneg hk)
    nlinarith

end DilationIndices

end

end PaperLib.WeightDilation
