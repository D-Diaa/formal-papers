/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Order.Northcott.Enumeration

/-!
# Riesz Means, Eigenvalue Counting, and Coercive Complex Spectral Sequences

Reusable library theory for first-order spectral Riesz means, Weyl eigenvalue counting functions,
two-sided Riesz-mean / counting-function sandwiches with Tauberian asymptotic limit transfer, and
monotone divergent spectral sequences (with form Bessel inequalities) for coercive Hermitian
sesquilinear forms on complex Hilbert spaces, proved under standard Lean axioms.

## Main definitions

* `PaperLib.BerezinLieb.rieszMean`: the first-order Riesz mean `R₁(λ; Λ) = ∑' n, max 0 (Λ - λₙ)`
  of a real sequence at threshold `Λ`.
* `PaperLib.BerezinLieb.eigvalCount`: the eigenvalue counting function
  `N(λ; Λ) = #{n ∈ ℕ : λₙ ≤ Λ}`.
* `PaperLib.BerezinLieb.harmonicDiagOpComplex`: the compact, injective, dense-range harmonic
  diagonal operator `x ↦ (n ↦ (n + 1)⁻¹ * x n)` on `ℓ²(ℕ, ℂ)`.
* `PaperLib.BerezinLieb.unilateralRightShiftComplex`: the contractive unilateral right shift on
  `ℓ²(ℕ, ℂ)`.
* `PaperLib.BerezinLieb.shiftedHarmonicOpComplex`: the shifted harmonic operator on `ℓ²(ℕ, ℂ)`
  obtained by composing the right shift with the harmonic diagonal operator.

## Main results

* `PaperLib.BerezinLieb.rieszMean_eq_sum_filter`, `PaperLib.BerezinLieb.rieszMean_eq_sum_range`,
  `PaperLib.BerezinLieb.eigvalCount_eq_card_filter`, `PaperLib.BerezinLieb.setOf_le_eq_Iio`:
  finite-sum, monotonicity, and sublevel-set characterizations for divergent real sequences.
* `PaperLib.BerezinLieb.rieszMean_div_le_eigvalCount`,
  `PaperLib.BerezinLieb.tau_mul_eigvalCount_le_rieszMean_sub`,
  `PaperLib.BerezinLieb.eigvalCount_le_rieszMean_div`,
  `PaperLib.BerezinLieb.rieszMean_sub_le_tau_mul_eigvalCount`:
  two-sided finite-difference sandwich inequalities between `rieszMean` and `eigvalCount`.
* `PaperLib.BerezinLieb.tendsto_eigvalCount_div_of_tendsto_rieszMean_div`,
  `PaperLib.BerezinLieb.tendsto_eigvalCount_div_sub_one_of_tendsto_rieszMean_div`:
  Tauberian asymptotic limit transfer from first-order Riesz means to eigenvalue counting.
* `PaperLib.BerezinLieb.tsum_eigval_mul_norm_inner_sq_le`,
  `PaperLib.BerezinLieb.exists_hilbertBasis_nat_of_isCompactOperator_complex`,
  `PaperLib.BerezinLieb.max_zero_sub_re_le_tsum_norm_inner_sq_mul_max_zero_sub`:
  spectral sequence existence, form Bessel inequality, and pointwise Berezin–Lieb Jensen lower
  bound for bounded coercive Hermitian sesquilinear forms on complex Hilbert spaces.
* `PaperLib.BerezinLieb.eigvalCount_nat_succ`, `PaperLib.BerezinLieb.rieszMean_nat_succ`,
  `PaperLib.BerezinLieb.exists_hilbertBasis_nat_harmonicDiagOpComplex`:
  concrete harmonic arithmetic and `ℓ²(ℕ, ℂ)` spectral instantiations.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics*, Academic Press (1972),
  `doi:10.1016/b978-0-12-585001-8.x5001-6`.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer (2003),
  `doi:10.1007/978-3-642-61497-2`.
* M. Aizenman and E. H. Lieb, *On semi-classical bounds for eigenvalues of Schrödinger operators*,
  Physics Letters A **66** (1978), no. 6, 427–429, `doi:10.1016/0375-9601(78)90385-7`.
* A. Laptev and T. Weidl, *Sharp Lieb-Thirring inequalities in high dimensions*,
  Acta Mathematica **184** (2000), no. 1, 87–111, `doi:10.1007/bf02392782`.
* C. D. Sogge, *On the Convergence of Riesz Means on Compact Manifolds*,
  The Annals of Mathematics **126** (1987), no. 3, 439–447, `doi:10.2307/1971356`.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.BerezinLieb

/-! ### Riesz means of order one -/

section RieszMean

/-- The first-order Riesz mean `R₁(λ; Λ) = ∑' n, max 0 (Λ - λₙ)` of a real sequence `eigval`
at threshold `lam`. -/
def rieszMean (eigval : ℕ → ℝ) (lam : ℝ) : ℝ :=
  ∑' n : ℕ, max 0 (lam - eigval n)

/-- Definitional equality for `rieszMean`. -/
theorem rieszMean_def (eigval : ℕ → ℝ) (lam : ℝ) :
    rieszMean eigval lam = ∑' n : ℕ, max 0 (lam - eigval n) := by rfl

/-- Every first-order Riesz mean is nonnegative. -/
theorem rieszMean_nonneg (eigval : ℕ → ℝ) (lam : ℝ) : 0 ≤ rieszMean eigval lam :=
  tsum_nonneg fun _ ↦ le_max_left 0 _

/-- When `eigval → +∞`, strictly sublevel sets `{n : ℕ | eigval n < lam}` are finite. -/
theorem finite_lt_of_tendsto_atTop {eigval : ℕ → ℝ} (htend : Tendsto eigval atTop atTop)
    (lam : ℝ) : {n : ℕ | eigval n < lam}.Finite := by
  obtain ⟨N, hN⟩ := (tendsto_atTop.1 htend lam).exists_forall_of_atTop
  refine (Set.finite_Iio N).subset fun n (hn : eigval n < lam) ↦ ?_
  by_contra hnN
  exact not_le.2 hn (hN n (not_lt.1 hnN))

/-- When `eigval → +∞`, `n ↦ max 0 (lam - eigval n)` is finitely supported and summable. -/
theorem summable_rieszMean_of_tendsto_atTop {eigval : ℕ → ℝ}
    (htend : Tendsto eigval atTop atTop) (lam : ℝ) :
    Summable (fun n : ℕ ↦ max 0 (lam - eigval n)) := by
  refine summable_of_ne_finset_zero (s := (finite_lt_of_tendsto_atTop htend lam).toFinset)
    fun n hn ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hn
  exact max_eq_left (sub_nonpos.mpr hn)

/-- Monotonicity of `rieszMean eigval` under summability at the larger threshold. -/
theorem rieszMean_mono_of_summable {eigval : ℕ → ℝ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (hsum : Summable (fun n : ℕ ↦ max 0 (lam₂ - eigval n))) :
    rieszMean eigval lam₁ ≤ rieszMean eigval lam₂ := by
  have hle : ∀ n : ℕ, max 0 (lam₁ - eigval n) ≤ max 0 (lam₂ - eigval n) :=
    fun n ↦ max_le_max_left 0 (sub_le_sub_right hlam (eigval n))
  exact Summable.tsum_le_tsum hle
    (Summable.of_nonneg_of_le (fun _ ↦ le_max_left 0 _) hle hsum) hsum

/-- When `eigval → +∞`, `lam ↦ rieszMean eigval lam` is nondecreasing. -/
theorem rieszMean_mono {eigval : ℕ → ℝ} (htend : Tendsto eigval atTop atTop) :
    Monotone (rieszMean eigval) :=
  fun _ _ hlam ↦ rieszMean_mono_of_summable hlam (summable_rieszMean_of_tendsto_atTop htend _)

/-- If `lam ≤ eigval n` for every `n`, then `rieszMean eigval lam = 0`. -/
theorem rieszMean_eq_zero_of_forall_le {eigval : ℕ → ℝ} {lam : ℝ}
    (hle : ∀ n, lam ≤ eigval n) : rieszMean eigval lam = 0 := by
  simp only [rieszMean_def]
  convert tsum_zero with n
  exact max_eq_left (sub_nonpos.mpr (hle n))

/-- When `eigval → +∞`, `rieszMean eigval lam` reduces to the finite sum of `lam - eigval n`
over `{n : ℕ | eigval n < lam}`. -/
theorem rieszMean_eq_sum_filter {eigval : ℕ → ℝ} (htend : Tendsto eigval atTop atTop)
    (lam : ℝ) :
    rieszMean eigval lam =
      ∑ n ∈ (finite_lt_of_tendsto_atTop htend lam).toFinset, (lam - eigval n) := by
  rw [rieszMean_def, tsum_eq_sum (s := (finite_lt_of_tendsto_atTop htend lam).toFinset)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
    exact max_eq_right (sub_nonneg.mpr hn.le)
  · intro n hn
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hn
    exact max_eq_left (sub_nonpos.mpr hn)

end RieszMean

/-! ### Eigenvalue counting function -/

section EigvalCount

/-- The eigenvalue counting function `N(λ; Λ) = #{n ∈ ℕ : eigval n ≤ lam}`. -/
def eigvalCount (eigval : ℕ → ℝ) (lam : ℝ) : ℕ :=
  Set.ncard {n : ℕ | eigval n ≤ lam}

/-- Definitional equality for `eigvalCount`. -/
theorem eigvalCount_def (eigval : ℕ → ℝ) (lam : ℝ) :
    eigvalCount eigval lam = Set.ncard {n : ℕ | eigval n ≤ lam} := by rfl

/-- When `eigval → +∞`, sublevel sets `{n : ℕ | eigval n ≤ lam}` are finite. -/
theorem finite_le_of_tendsto_atTop {eigval : ℕ → ℝ} (htend : Tendsto eigval atTop atTop)
    (lam : ℝ) : {n : ℕ | eigval n ≤ lam}.Finite :=
  (finite_lt_of_tendsto_atTop htend (lam + 1)).subset fun _ (hn : eigval _ ≤ lam) ↦
    lt_of_le_of_lt hn (lt_add_one _)

/-- Monotonicity of `eigvalCount eigval` when the upper sublevel set is finite. -/
theorem eigvalCount_mono_of_finite {eigval : ℕ → ℝ} {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (hfin : {n : ℕ | eigval n ≤ lam₂}.Finite) :
    eigvalCount eigval lam₁ ≤ eigvalCount eigval lam₂ :=
  Set.ncard_le_ncard (fun _ (hn : eigval _ ≤ lam₁) ↦ hn.trans hlam) hfin

/-- When `eigval → +∞`, `lam ↦ eigvalCount eigval lam` is nondecreasing. -/
theorem eigvalCount_mono {eigval : ℕ → ℝ} (htend : Tendsto eigval atTop atTop) :
    Monotone (eigvalCount eigval) :=
  fun _ _ hlam ↦ eigvalCount_mono_of_finite hlam (finite_le_of_tendsto_atTop htend _)

/-- If `lam < eigval n` for every `n`, then `eigvalCount eigval lam = 0`. -/
theorem eigvalCount_eq_zero_of_forall_lt {eigval : ℕ → ℝ} {lam : ℝ}
    (hlt : ∀ n, lam < eigval n) : eigvalCount eigval lam = 0 := by
  have hempty : {n : ℕ | eigval n ≤ lam} = ∅ :=
    Set.eq_empty_of_forall_notMem fun n (hn : eigval n ≤ lam) ↦ not_le.2 (hlt n) hn
  rw [eigvalCount_def, hempty, Set.ncard_empty]

/-- When `eigval → +∞`, `eigvalCount eigval lam` equals `(finite_le_of_tendsto_atTop ...).card`. -/
theorem eigvalCount_eq_card_filter {eigval : ℕ → ℝ} (htend : Tendsto eigval atTop atTop)
    (lam : ℝ) :
    eigvalCount eigval lam = (finite_le_of_tendsto_atTop htend lam).toFinset.card :=
  Set.ncard_eq_toFinset_card _ (finite_le_of_tendsto_atTop htend lam)

private lemma ncard_Iio_eq (k : ℕ) : (Set.Iio k).ncard = k := by
  rw [Set.ncard_eq_toFinset_card _ (Set.finite_Iio k)]
  simp

/-- For nondecreasing `eigval → +∞`, `{n : ℕ | eigval n ≤ lam}` equals
`Set.Iio (eigvalCount eigval lam)`. -/
theorem setOf_le_eq_Iio {eigval : ℕ → ℝ} (hmono : Monotone eigval)
    (htend : Tendsto eigval atTop atTop) (lam : ℝ) :
    {n : ℕ | eigval n ≤ lam} = Set.Iio (eigvalCount eigval lam) := by
  let s := {n : ℕ | eigval n ≤ lam}
  have hs_fin : s.Finite := finite_le_of_tendsto_atTop htend lam
  have hsub : Set.Iio s.ncard ⊆ s := fun x (hx : x < s.ncard) ↦ by
    by_contra hxs
    have hs_sub : s ⊆ Set.Iio x := fun j hj ↦ by
      by_contra hjx
      exact hxs (le_trans (hmono (not_lt.1 hjx)) hj)
    have hcard : s.ncard ≤ x := by
      simpa only [ncard_Iio_eq] using Set.ncard_le_ncard hs_sub (Set.finite_Iio x)
    exact not_lt.2 hcard hx
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [ncard_Iio_eq]) hs_fin).symm

/-- For nondecreasing `eigval → +∞`, `{n | eigval n ≤ lam}.toFinset` equals
`Finset.range (eigvalCount eigval lam)`. -/
theorem toFinset_le_eq_range {eigval : ℕ → ℝ} (hmono : Monotone eigval)
    (htend : Tendsto eigval atTop atTop) (lam : ℝ) :
    (finite_le_of_tendsto_atTop htend lam).toFinset = Finset.range (eigvalCount eigval lam) := by
  ext n; simp [setOf_le_eq_Iio hmono htend lam]

/-- For nondecreasing `eigval → +∞`, `rieszMean eigval lam` equals the sum over
`Finset.range (eigvalCount eigval lam)`. -/
theorem rieszMean_eq_sum_range {eigval : ℕ → ℝ} (hmono : Monotone eigval)
    (htend : Tendsto eigval atTop atTop) (lam : ℝ) :
    rieszMean eigval lam = ∑ n ∈ Finset.range (eigvalCount eigval lam), (lam - eigval n) := by
  rw [rieszMean_eq_sum_filter htend lam, ← toFinset_le_eq_range hmono htend lam]
  refine Finset.sum_subset (fun n hn ↦ ?_) fun n hn hlt ↦ ?_
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn ⊢; exact hn.le
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hlt
    exact sub_eq_zero.mpr (le_antisymm hn hlt).symm

end EigvalCount

/-! ### Riesz-mean / counting-function sandwich and limit transfer -/

section Sandwich

private lemma summable_indicator_le {eigval : ℕ → ℝ} (htend : Tendsto eigval atTop atTop)
    (lam c : ℝ) : Summable ({n : ℕ | eigval n ≤ lam}.indicator fun _ ↦ c) := by
  refine summable_of_ne_finset_zero (s := (finite_le_of_tendsto_atTop htend lam).toFinset)
    fun n hn ↦ ?_
  rw [Set.Finite.mem_toFinset] at hn
  exact Set.indicator_of_notMem hn _

private lemma tsum_indicator_le {eigval : ℕ → ℝ} (htend : Tendsto eigval atTop atTop)
    (lam c : ℝ) :
    (∑' n : ℕ, {n : ℕ | eigval n ≤ lam}.indicator (fun _ ↦ c) n) =
      (eigvalCount eigval lam : ℝ) * c := by
  rw [tsum_eq_sum (s := (finite_le_of_tendsto_atTop htend lam).toFinset)]
  · rw [Finset.sum_congr rfl fun n hn ↦
      Set.indicator_of_mem ((Set.Finite.mem_toFinset _).1 hn) _]
    rw [Finset.sum_const, nsmul_eq_mul, eigvalCount_eq_card_filter htend lam]
  · intro n hn
    exact Set.indicator_of_notMem ((Set.Finite.mem_toFinset _).not.mp hn) _

/-- **Upper bound on the normalized Riesz mean**: for a nonnegative sequence `eigval → +∞`
and any `lam > 0`, `rieszMean eigval lam / lam ≤ eigvalCount eigval lam`. -/
theorem rieszMean_div_le_eigvalCount {eigval : ℕ → ℝ} (hnonneg : ∀ n, 0 ≤ eigval n)
    (htend : Tendsto eigval atTop atTop) {lam : ℝ} (hlam : 0 < lam) :
    rieszMean eigval lam / lam ≤ eigvalCount eigval lam := by
  rw [div_le_iff₀ hlam, rieszMean_eq_sum_filter htend lam, eigvalCount_eq_card_filter htend lam]
  have hsub : (finite_lt_of_tendsto_atTop htend lam).toFinset ⊆
      (finite_le_of_tendsto_atTop htend lam).toFinset := by
    intro n hn; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn ⊢; exact hn.le
  calc ∑ n ∈ (finite_lt_of_tendsto_atTop htend lam).toFinset, (lam - eigval n)
      ≤ ∑ _n ∈ (finite_lt_of_tendsto_atTop htend lam).toFinset, lam :=
        Finset.sum_le_sum fun n _ ↦ sub_le_self lam (hnonneg n)
    _ = ((finite_lt_of_tendsto_atTop htend lam).toFinset.card : ℝ) * lam := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((finite_le_of_tendsto_atTop htend lam).toFinset.card : ℝ) * lam := by gcongr

/-- **Forward Riesz-mean difference bound**: for `eigval → +∞`, `lam > 0`, and `tau > 0`,
`tau * lam * eigvalCount eigval lam ≤ rieszMean eigval ((tau + 1) * lam) - rieszMean eigval lam`. -/
theorem tau_mul_eigvalCount_le_rieszMean_sub {eigval : ℕ → ℝ}
    (htend : Tendsto eigval atTop atTop) {lam tau : ℝ} (hlam : 0 < lam) (htau : 0 < tau) :
    tau * lam * (eigvalCount eigval lam : ℝ) ≤
      rieszMean eigval ((tau + 1) * lam) - rieszMean eigval lam := by
  have hsum1 := summable_rieszMean_of_tendsto_atTop htend ((tau + 1) * lam)
  have hsum2 := summable_rieszMean_of_tendsto_atTop htend lam
  have hsumInd := summable_indicator_le htend lam (tau * lam)
  have hle : ∀ n : ℕ, {k : ℕ | eigval k ≤ lam}.indicator (fun _ ↦ tau * lam) n ≤
      max 0 ((tau + 1) * lam - eigval n) - max 0 (lam - eigval n) := by
    intro n; by_cases hn : eigval n ≤ lam
    · have hn' : eigval n ≤ (tau + 1) * lam := by nlinarith
      rw [Set.indicator_of_mem hn, max_eq_right (sub_nonneg.mpr hn'),
        max_eq_right (sub_nonneg.mpr hn)]; linarith
    · rw [Set.indicator_of_notMem hn, max_eq_left (sub_nonpos.mpr (le_of_not_ge hn)), sub_zero]
      exact le_max_left 0 _
  have htsum := Summable.tsum_le_tsum hle hsumInd (hsum1.sub hsum2)
  rw [tsum_indicator_le htend lam (tau * lam), hsum1.tsum_sub hsum2,
    mul_comm (eigvalCount eigval lam : ℝ) (tau * lam)] at htsum
  exact htsum

/-- **Lower bound on the counting function (Markov/Tauberian step)**: for `eigval → +∞`,
`lam > 0`, and `tau > 0`,
`(eigvalCount eigval lam : ℝ) ≤ rieszMean eigval ((tau + 1) * lam) / (tau * lam)`. -/
theorem eigvalCount_le_rieszMean_div {eigval : ℕ → ℝ}
    (htend : Tendsto eigval atTop atTop) {lam tau : ℝ} (hlam : 0 < lam) (htau : 0 < tau) :
    (eigvalCount eigval lam : ℝ) ≤ rieszMean eigval ((tau + 1) * lam) / (tau * lam) := by
  rw [le_div_iff₀ (mul_pos htau hlam), mul_comm (eigvalCount eigval lam : ℝ) (tau * lam)]
  linarith [tau_mul_eigvalCount_le_rieszMean_sub htend hlam htau, rieszMean_nonneg eigval lam]

/-- **Backward Riesz-mean difference bound**: for `eigval → +∞`, `lam > 0`, and `0 < tau`,
`rieszMean eigval lam - rieszMean eigval ((1 - tau) * lam) ≤ tau * lam * eigvalCount eigval lam`. -/
theorem rieszMean_sub_le_tau_mul_eigvalCount {eigval : ℕ → ℝ}
    (htend : Tendsto eigval atTop atTop) {lam tau : ℝ} (hlam : 0 < lam) (htau : 0 < tau) :
    rieszMean eigval lam - rieszMean eigval ((1 - tau) * lam) ≤
      tau * lam * (eigvalCount eigval lam : ℝ) := by
  have hsum1 := summable_rieszMean_of_tendsto_atTop htend lam
  have hsum2 := summable_rieszMean_of_tendsto_atTop htend ((1 - tau) * lam)
  have hsumInd := summable_indicator_le htend lam (tau * lam)
  have hle : ∀ n : ℕ, max 0 (lam - eigval n) - max 0 ((1 - tau) * lam - eigval n) ≤
      {k : ℕ | eigval k ≤ lam}.indicator (fun _ ↦ tau * lam) n := by
    intro n; by_cases hn : eigval n ≤ lam
    · rw [Set.indicator_of_mem hn, max_eq_right (sub_nonneg.mpr hn)]
      linarith [le_max_right (0 : ℝ) ((1 - tau) * lam - eigval n)]
    · have hn' : (1 - tau) * lam ≤ eigval n := by nlinarith [le_of_not_ge hn]
      rw [Set.indicator_of_notMem hn, max_eq_left (sub_nonpos.mpr (le_of_not_ge hn)),
        max_eq_left (sub_nonpos.mpr hn'), sub_zero]
  have htsum := Summable.tsum_le_tsum hle (hsum1.sub hsum2) hsumInd
  rw [hsum1.tsum_sub hsum2, tsum_indicator_le htend lam (tau * lam),
    mul_comm (eigvalCount eigval lam : ℝ) (tau * lam)] at htsum
  exact htsum

private lemma tendsto_rpow_slope_right (γ : ℝ) :
    Tendsto (fun tau : ℝ ↦ ((tau + 1) ^ γ - 1) / tau) (𝓝[>] 0) (𝓝 γ) := by
  have h0 : (0 : ℝ) + 1 ≠ 0 := by norm_num
  have hderiv : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ γ) γ 0 := by
    convert (Real.hasDerivAt_rpow_const (x := (0 : ℝ) + 1) (p := γ) (Or.inl h0)).comp
      (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const 1) using 1
    · rfl
    · simp
  refine (hderiv.tendsto_slope_zero.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)).congr'
    (Eventually.of_forall fun tau ↦ ?_)
  simp only [zero_add, Real.one_rpow, smul_eq_mul]; ring

private lemma tendsto_rpow_slope_left (γ : ℝ) :
    Tendsto (fun tau : ℝ ↦ (1 - (1 - tau) ^ γ) / tau) (𝓝[>] 0) (𝓝 γ) := by
  have h0 : (0 : ℝ) + 1 ≠ 0 := by norm_num
  have hderiv : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ γ) γ 0 := by
    convert (Real.hasDerivAt_rpow_const (x := (0 : ℝ) + 1) (p := γ) (Or.inl h0)).comp
      (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const 1) using 1
    · rfl
    · simp
  have hneg : Tendsto (fun tau : ℝ ↦ -tau) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, eventually_nhdsWithin_of_forall fun _ ht ↦ neg_ne_zero.2 (ne_of_gt ht)⟩
    simpa only [neg_zero] using (tendsto_neg (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine ((hderiv.tendsto_slope_zero).comp hneg).congr' (Eventually.of_forall fun tau ↦ ?_)
  simp only [Function.comp_apply, zero_add, Real.one_rpow, smul_eq_mul]; rw [neg_add_eq_sub]; ring

/-- **Asymptotic limit transfer from Riesz means to eigenvalue counting**: if `eigval → +∞`
and `rieszMean eigval lam / lam ^ (α + 1) → c` as `lam → +∞`, then
`(eigvalCount eigval lam : ℝ) / lam ^ α → (α + 1) * c` as `lam → +∞`. -/
theorem tendsto_eigvalCount_div_of_tendsto_rieszMean_div
    {eigval : ℕ → ℝ} (htend : Tendsto eigval atTop atTop) {α c : ℝ}
    (hriesz : Tendsto (fun lam : ℝ ↦ rieszMean eigval lam / lam ^ (α + 1)) atTop (𝓝 c)) :
    Tendsto (fun lam : ℝ ↦ (eigvalCount eigval lam : ℝ) / lam ^ α)
      atTop (𝓝 ((α + 1) * c)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let U : ℝ → ℝ := fun tau ↦ ((tau + 1) ^ (α + 1) - 1) / tau * c
  let L : ℝ → ℝ := fun tau ↦ (1 - (1 - tau) ^ (α + 1)) / tau * c
  have hU_tend : Tendsto U (𝓝[>] 0) (𝓝 ((α + 1) * c)) :=
    (tendsto_rpow_slope_right (α + 1)).mul_const c
  have hL_tend : Tendsto L (𝓝[>] 0) (𝓝 ((α + 1) * c)) :=
    (tendsto_rpow_slope_left (α + 1)).mul_const c
  have hlt1 : ∀ᶠ tau : ℝ in 𝓝[>] 0, tau < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
  have hev_tau : ∀ᶠ tau : ℝ in 𝓝[>] 0,
      0 < tau ∧ tau < 1 ∧ dist (U tau) ((α + 1) * c) < ε / 2 ∧
        dist (L tau) ((α + 1) * c) < ε / 2 :=
    (eventually_nhdsWithin_of_forall fun _ ht ↦ ht).and
      (hlt1.and ((Metric.tendsto_nhds.1 hU_tend (ε / 2) (half_pos hε)).and
        (Metric.tendsto_nhds.1 hL_tend (ε / 2) (half_pos hε))))
  obtain ⟨tau, htau0, htau1, hU_dist, hL_dist⟩ := hev_tau.exists
  have hpos_tau1 : 0 < tau + 1 := by linarith
  have hpos_sub : 0 < 1 - tau := by linarith
  let upper : ℝ → ℝ := fun lam ↦
    (rieszMean eigval ((tau + 1) * lam) - rieszMean eigval lam) / (tau * lam ^ (α + 1))
  let lower : ℝ → ℝ := fun lam ↦
    (rieszMean eigval lam - rieszMean eigval ((1 - tau) * lam)) / (tau * lam ^ (α + 1))
  have hupper_tend : Tendsto upper atTop (𝓝 (U tau)) := by
    have h1 : Tendsto (fun lam : ℝ ↦ rieszMean eigval ((tau + 1) * lam) /
        ((tau + 1) * lam) ^ (α + 1)) atTop (𝓝 c) :=
      hriesz.comp (Tendsto.const_mul_atTop hpos_tau1 tendsto_id)
    have hcomb : Tendsto (fun lam : ℝ ↦
        ((tau + 1) ^ (α + 1) * (rieszMean eigval ((tau + 1) * lam) /
          ((tau + 1) * lam) ^ (α + 1)) - rieszMean eigval lam / lam ^ (α + 1)) / tau)
        atTop (𝓝 (U tau)) := by
      have hnum := (h1.const_mul ((tau + 1) ^ (α + 1))).sub hriesz
      have hlim : (((tau + 1) ^ (α + 1) * c - c) / tau) = U tau := by simp only [U]; ring
      simpa only [hlim] using hnum.div_const tau
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hpow1 : ((tau + 1) * lam) ^ (α + 1) = (tau + 1) ^ (α + 1) * lam ^ (α + 1) :=
      Real.mul_rpow hpos_tau1.le hlam.le
    have hpow_ne : lam ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hlam (α + 1)).ne'
    have htau1_ne : (tau + 1) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hpos_tau1 (α + 1)).ne'
    simp only [upper]; rw [hpow1]; field_simp [hpow_ne, htau1_ne, htau0.ne']
  have hlower_tend : Tendsto lower atTop (𝓝 (L tau)) := by
    have h1 : Tendsto (fun lam : ℝ ↦ rieszMean eigval ((1 - tau) * lam) /
        ((1 - tau) * lam) ^ (α + 1)) atTop (𝓝 c) :=
      hriesz.comp (Tendsto.const_mul_atTop hpos_sub tendsto_id)
    have hcomb : Tendsto (fun lam : ℝ ↦
        (rieszMean eigval lam / lam ^ (α + 1) - (1 - tau) ^ (α + 1) *
          (rieszMean eigval ((1 - tau) * lam) / ((1 - tau) * lam) ^ (α + 1))) / tau)
        atTop (𝓝 (L tau)) := by
      have hnum := hriesz.sub (h1.const_mul ((1 - tau) ^ (α + 1)))
      have hlim : ((c - (1 - tau) ^ (α + 1) * c) / tau) = L tau := by simp only [L]; ring
      simpa only [hlim] using hnum.div_const tau
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hpow1 : ((1 - tau) * lam) ^ (α + 1) = (1 - tau) ^ (α + 1) * lam ^ (α + 1) :=
      Real.mul_rpow hpos_sub.le hlam.le
    have hpow_ne : lam ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hlam (α + 1)).ne'
    have hsub_ne : (1 - tau) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hpos_sub (α + 1)).ne'
    simp only [lower]; rw [hpow1]; field_simp [hpow_ne, hsub_ne, htau0.ne']
  have hev_lam : ∀ᶠ lam : ℝ in atTop,
      0 < lam ∧ dist (upper lam) (U tau) < ε / 2 ∧ dist (lower lam) (L tau) < ε / 2 :=
    (eventually_gt_atTop (0 : ℝ)).and
      ((eventually_atTop.2 (Metric.tendsto_atTop.1 hupper_tend (ε / 2) (half_pos hε))).and
        (eventually_atTop.2 (Metric.tendsto_atTop.1 hlower_tend (ε / 2) (half_pos hε))))
  obtain ⟨N, hN⟩ := hev_lam.exists_forall_of_atTop
  refine ⟨N, fun lam hlamN ↦ ?_⟩
  obtain ⟨hlam, hu_d, hl_d⟩ := hN lam hlamN
  have hden : 0 < tau * lam ^ (α + 1) := mul_pos htau0 (Real.rpow_pos_of_pos hlam (α + 1))
  have hpow_split : lam ^ (α + 1) = lam ^ α * lam := Real.rpow_add_one hlam.ne' α
  have hmid : (eigvalCount eigval lam : ℝ) / lam ^ α =
      (tau * lam * (eigvalCount eigval lam : ℝ)) / (tau * lam ^ (α + 1)) := by
    rw [hpow_split]; field_simp [htau0.ne', hlam.ne', (Real.rpow_pos_of_pos hlam α).ne']
  have hlo : lower lam ≤ (eigvalCount eigval lam : ℝ) / lam ^ α := by
    rw [hmid]
    exact div_le_div_of_nonneg_right
      (rieszMean_sub_le_tau_mul_eigvalCount htend hlam htau0) hden.le
  have hhi : (eigvalCount eigval lam : ℝ) / lam ^ α ≤ upper lam := by
    rw [hmid]
    exact div_le_div_of_nonneg_right
      (tau_mul_eigvalCount_le_rieszMean_sub htend hlam htau0) hden.le
  rw [Real.dist_eq] at hu_d hl_d hU_dist hL_dist ⊢
  rw [abs_sub_lt_iff] at hu_d hl_d hU_dist hL_dist ⊢
  constructor <;> linarith

/-- **Shifted-exponent asymptotic limit transfer**: if `eigval → +∞` and
`rieszMean eigval lam / lam ^ α → c` as `lam → +∞`, then
`(eigvalCount eigval lam : ℝ) / lam ^ (α - 1) → α * c` as `lam → +∞`. -/
theorem tendsto_eigvalCount_div_sub_one_of_tendsto_rieszMean_div
    {eigval : ℕ → ℝ} (htend : Tendsto eigval atTop atTop) {α c : ℝ}
    (hriesz : Tendsto (fun lam : ℝ ↦ rieszMean eigval lam / lam ^ α) atTop (𝓝 c)) :
    Tendsto (fun lam : ℝ ↦ (eigvalCount eigval lam : ℝ) / lam ^ (α - 1))
      atTop (𝓝 (α * c)) := by
  simpa only [sub_add_cancel] using
    tendsto_eigvalCount_div_of_tendsto_rieszMean_div htend (α := α - 1) (c := c)
      (by simpa only [sub_add_cancel] using hriesz)

end Sandwich

/-! ### Complex coercive sesquilinear form spectral sequences and form Bessel inequality -/

section ComplexSpectralSequence

/-- **Bessel's inequality in the form inner product**: if `B` is a Hermitian nonnegative
sesquilinear form on `V`, `J : V →L[ℂ] H`, and `(basis, eigval, eigvec)` is an orthonormal
variational eigensystem with `eigval n ≥ 0`, `J (eigvec n) = basis n`, and
`B (eigvec n) v = eigval n * ⟪J (eigvec n), J v⟫_ℂ`, then for every `v : V`,
`∑' n, eigval n * ‖⟪basis n, J v⟫_ℂ‖ ^ 2 ≤ (B v v).re`. -/
theorem tsum_eigval_mul_norm_inner_sq_le
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hsymm : ∀ u v : V, B v u = star (B u v))
    (hnonneg : ∀ u : V, 0 ≤ (B u u).re)
    {J : V →L[ℂ] H}
    (basis : HilbertBasis ℕ ℂ H)
    (eigval : ℕ → ℝ)
    (heig_nonneg : ∀ n, 0 ≤ eigval n)
    (eigvec : ℕ → V)
    (hJeq : ∀ n, J (eigvec n) = basis n)
    (heig : ∀ (n : ℕ) (v : V), B (eigvec n) v = (eigval n : ℂ) * ⟪J (eigvec n), J v⟫_ℂ)
    (v : V) :
    Summable (fun n ↦ eigval n * ‖⟪basis n, J v⟫_ℂ‖ ^ 2) ∧
      ∑' n, eigval n * ‖⟪basis n, J v⟫_ℂ‖ ^ 2 ≤ (B v v).re := by
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ eigval n * ‖⟪basis n, J v⟫_ℂ‖ ^ 2 :=
    fun n ↦ mul_nonneg (heig_nonneg n) (sq_nonneg _)
  have hrange : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, eigval n * ‖⟪basis n, J v⟫_ℂ‖ ^ 2 ≤ (B v v).re := by
    intro N
    let F := Finset.range N
    let c : ℕ → ℂ := fun n ↦ ⟪basis n, J v⟫_ℂ
    let s : V := ∑ n ∈ F, c n • eigvec n
    have hBsv : B s v = ∑ n ∈ F, (eigval n : ℂ) * (star (c n) * c n) := by
      simp only [s, map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [heig n v, hJeq n]
      change star (c n) * ((eigval n : ℂ) * c n) = (eigval n : ℂ) * (star (c n) * c n)
      ring
    have hBvs : B v s = ∑ n ∈ F, (eigval n : ℂ) * (star (c n) * c n) := by
      rw [hsymm s v, hBsv, star_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [star_mul, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]; ring
    have hBss : B s s = ∑ n ∈ F, (eigval n : ℂ) * (star (c n) * c n) := by
      simp only [s, map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hinner : ∑ x ∈ F, c x * B (eigvec n) (eigvec x) = c n * (eigval n : ℂ) := by
        have hterm : ∀ x : ℕ, c x * B (eigvec n) (eigvec x) =
            if x = n then c n * (eigval n : ℂ) else 0 := by
          intro x; rw [heig n (eigvec x), hJeq n, hJeq x]
          split_ifs with hxn
          · subst hxn; rw [inner_self_eq_norm_sq_to_K, basis.orthonormal.1 x]; simp
          · rw [basis.orthonormal.2 (Ne.symm hxn), mul_zero, mul_zero]
        simp_rw [hterm]; simp [hn]
      simp_rw [← Complex.star_def, ← mul_assoc, mul_comm _ (star (c n)), mul_assoc]
      rw [← Finset.mul_sum, hinner]; ring
    have hBsub : B (v - s) (v - s) =
        B v v - ∑ n ∈ F, (eigval n : ℂ) * (star (c n) * c n) := by
      have hexp : B (v - s) (v - s) = B v v - B v s - B s v + B s s := by
        simp only [map_sub, LinearMap.sub_apply]; ring
      rw [hexp, hBvs, hBsv, hBss]; ring
    have hre_term : ∀ n : ℕ, ((eigval n : ℂ) * (star (c n) * c n)).re =
        eigval n * ‖c n‖ ^ 2 := by
      intro n
      have hcc : star (c n) * c n = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hcc, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h0 : 0 ≤ (B (v - s) (v - s)).re := hnonneg (v - s)
    rw [hBsub, Complex.sub_re, Complex.re_sum] at h0
    simp_rw [hre_term] at h0; linarith
  exact ⟨summable_of_sum_range_le hterm_nonneg hrange,
    Real.tsum_le_of_sum_range_le hterm_nonneg hrange⟩

/-- **Spectral sequence of a coercive Hermitian sesquilinear form on a complex Hilbert space.**
Let `B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ` be a bounded coercive Hermitian sesquilinear form on a complex
Hilbert space `V`, and let `J : V →L[ℂ] H` be a compact operator with dense range into an
infinite-dimensional complex Hilbert space `H`. Via the Lax–Milgram solution operator
`S : H →L[ℂ] H`, there exist a Hilbert basis `basis : HilbertBasis ℕ ℂ H`, a nondecreasing
positive eigenvalue sequence `eigval : ℕ → ℝ` tending to `+∞`, and eigenfunctions
`eigvec : ℕ → V` such that `J (eigvec n) = basis n`,
`B (eigvec n) v = (eigval n : ℂ) * ⟪J (eigvec n), J v⟫_ℂ`, and Bessel's inequality holds in
the `B`-inner product. -/
theorem exists_hilbertBasis_nat_of_isCompactOperator_complex
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hsymm : ∀ u v : V, B v u = star (B u v))
    (hbound : ∃ C : ℝ, ∀ u v : V, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖)
    (hcoerc : ∃ γ : ℝ, 0 < γ ∧ ∀ u : V, γ * ‖u‖ ^ 2 ≤ (B u u).re)
    {J : V →L[ℂ] H}
    (hJ : IsCompactOperator J)
    (hdense : DenseRange J)
    (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ (basis : HilbertBasis ℕ ℂ H) (eigval : ℕ → ℝ) (eigvec : ℕ → V),
      (∀ n, 0 < eigval n) ∧
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ n, J (eigvec n) = basis n) ∧
      (∀ (n : ℕ) (v : V), B (eigvec n) v = (eigval n : ℂ) * ⟪J (eigvec n), J v⟫_ℂ) ∧
      ∀ v : V,
        Summable (fun n ↦ eigval n * ‖⟪basis n, J v⟫_ℂ‖ ^ 2) ∧
        ∑' n, eigval n * ‖⟪basis n, J v⟫_ℂ‖ ^ 2 ≤ (B v v).re := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨γ, hγ, hco⟩ := hcoerc
  let Bc : V →L⋆[ℂ] V →L[ℂ] ℂ := B.mkContinuous₂ C hC
  let A : V →L[ℂ] V := InnerProductSpace.continuousLinearMapOfBilin Bc
  have hA : ∀ u v : V, ⟪A u, v⟫_ℂ = B u v :=
    fun u v ↦ InnerProductSpace.continuousLinearMapOfBilin_apply Bc u v
  have hA_unit : IsUnit A := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A (c := ⟨γ, hγ.le⟩) hγ
      fun u ↦ ?_
    calc ‖u‖ ^ 2 * (⟨γ, hγ.le⟩ : ℝ≥0)
        = γ * ‖u‖ ^ 2 := by simp [mul_comm]
      _ ≤ (B u u).re := hco u
      _ = (⟪A u, u⟫_ℂ).re := by rw [hA]
      _ ≤ ‖⟪A u, u⟫_ℂ‖ := Complex.re_le_norm _
  obtain ⟨uA, huA⟩ := hA_unit
  let Aequiv : V ≃L[ℂ] V := ContinuousLinearEquiv.ofUnit uA
  have hAequiv : ∀ u v : V, B (Aequiv.symm u) v = ⟪u, v⟫_ℂ := by
    intro u v; rw [← hA]
    have happ : A (Aequiv.symm u) = u := by
      have h1 : (Aequiv : V →L[ℂ] V) (Aequiv.symm u) = u := Aequiv.apply_symm_apply u
      have h2 : (Aequiv : V →L[ℂ] V) = A := huA
      rwa [h2] at h1
    rw [happ]
  let T : H →L[ℂ] V := Aequiv.symm.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint J)
  let S : H →L[ℂ] H := J.comp T
  have hT : ∀ (h : H) (v : V), B (T h) v = ⟪h, J v⟫_ℂ := fun h v ↦ by
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [hAequiv, ContinuousLinearMap.adjoint_inner_left]
  have hS_compact : IsCompactOperator S := hJ.comp_clm T
  have hS_symm : LinearMap.IsSymmetric (S : H →ₗ[ℂ] H) := by
    intro x y
    calc ⟪(S : H →ₗ[ℂ] H) x, y⟫_ℂ
        = ⟪J (T x), y⟫_ℂ := rfl
      _ = star ⟪y, J (T x)⟫_ℂ := (inner_conj_symm _ _).symm
      _ = star (B (T y) (T x)) := by rw [hT y (T x)]
      _ = B (T x) (T y) := (hsymm (T y) (T x)).symm
      _ = ⟪x, J (T y)⟫_ℂ := hT x (T y)
      _ = ⟪x, (S : H →ₗ[ℂ] H) y⟫_ℂ := rfl
  have hS_ker : LinearMap.ker (S : H →ₗ[ℂ] H) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun h hh ↦ ?_
    have hSh : J (T h) = 0 := hh
    have hB0 : B (T h) (T h) = 0 := by rw [hT h (T h), hSh, inner_zero_right]
    have hnorm0 : ‖T h‖ ^ 2 = 0 := by
      have hle := hco (T h); rw [hB0, Complex.zero_re] at hle; nlinarith [sq_nonneg ‖T h‖]
    have hTh0 : T h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    refine hdense.eq_zero_of_inner_left ℂ fun v ↦ ?_
    rw [← hT h v, hTh0, map_zero, LinearMap.zero_apply]
  obtain ⟨s, b, nu, hb, hnu, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      hS_compact hS_symm hS_ker
  have hSx : ∀ x : s, J (T (x : H)) = nu x • (x : H) := fun x ↦ by
    simpa only [ContinuousLinearMap.coe_coe, S, ContinuousLinearMap.comp_apply] using
      Module.End.mem_eigenspace_iff.mp (hev x).1
  have hnorm_x : ∀ x : s, ‖(x : H)‖ = 1 := fun x ↦ by rw [← hb]; exact b.orthonormal.1 x
  have hnu_eq : ∀ x : s, nu x = B (T (x : H)) (T (x : H)) := fun x ↦ by
    have h1 : ⟪(x : H), (x : H)⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm_x x]; simp
    calc nu x = nu x * ⟪(x : H), (x : H)⟫_ℂ := by rw [h1, mul_one]
      _ = ⟪(x : H), nu x • (x : H)⟫_ℂ := (inner_smul_right _ _ _).symm
      _ = ⟪(x : H), J (T (x : H))⟫_ℂ := by rw [hSx x]
      _ = B (T (x : H)) (T (x : H)) := (hT (x : H) (T (x : H))).symm
  let mu : s → ℝ := fun x ↦ (nu x).re
  have hmu_eq : ∀ x : s, ((mu x : ℝ) : ℂ) = nu x := fun x ↦ by
    apply Complex.ext
    · rfl
    · have him : (B (T (x : H)) (T (x : H))).im = 0 :=
        Complex.conj_eq_iff_im.mp (hsymm (T (x : H)) (T (x : H))).symm
      rw [← hnu_eq x] at him; simp [him]
  have hmu_pos : ∀ x : s, 0 < mu x := fun x ↦ by
    have hTx_ne : T (x : H) ≠ 0 := by
      intro hzero; have h0 := hSx x; rw [hzero, map_zero] at h0
      exact (hev x).2 ((smul_eq_zero.mp h0.symm).resolve_left (hnu x))
    have hpos_norm : 0 < ‖T (x : H)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hTx_ne)
    have hco_x := hco (T (x : H)); rw [← hnu_eq x] at hco_x
    exact lt_of_lt_of_le (mul_pos hγ hpos_norm) hco_x
  let kappa : s → ℝ := fun x ↦ (mu x)⁻¹
  have hkappa_pos : ∀ x : s, 0 < kappa x := fun x ↦ inv_pos.mpr (hmu_pos x)
  let u : s → V := fun x ↦ (kappa x : ℂ) • T (x : H)
  have hJu : ∀ x : s, J (u x) = (x : H) := fun x ↦ by
    dsimp only [u]
    rw [map_smul, hSx x, smul_smul, ← hmu_eq x, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (hmu_pos x).ne', Complex.ofReal_one, one_smul]
  have heq : ∀ (x : s) (v : V),
      B (u x) v = (kappa x : ℂ) * ⟪J (u x), J v⟫_ℂ := fun x v ↦ by
    rw [hJu x]
    simp only [u, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, Complex.conj_ofReal, hT]
  have hS_diag : ∀ x : s, S (b x) = (mu x : ℂ) • b x := fun x ↦ by
    rw [hb, hmu_eq x]; exact Module.End.mem_eigenspace_iff.mp (hev x).1
  have hfin : ∀ R : ℝ, {x : s | kappa x ≤ R}.Finite := by
    intro R; rcases le_or_gt R 0 with hR | hR
    · exact Set.finite_empty.subset fun x hx ↦ absurd ((hkappa_pos x).trans_le hx) hR.not_gt
    · refine (b.orthonormal.finite_setOf_le_norm_apply hS_compact (inv_pos.2 hR)).subset
        fun x (hx : kappa x ≤ R) ↦ ?_
      rw [Set.mem_ofPred_eq, hS_diag x, norm_smul, b.orthonormal.1 x, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (hmu_pos x).le]
      simpa only [kappa, inv_inv] using inv_anti₀ (hkappa_pos x) hx
  have : Infinite s := by
    rw [← not_finite_iff_infinite]; intro hs; have := Fintype.ofFinite s
    exact hinf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le kappa hfin
  let basis : HilbertBasis ℕ ℂ H :=
    HilbertBasis.mk (b.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, b.dense_span])
  have hbasis : ∀ n : ℕ, basis n = b (e n) := fun n ↦ by
    simp only [basis, HilbertBasis.coe_mk, Function.comp_apply]
  let eigval : ℕ → ℝ := kappa ∘ e
  let eigvec : ℕ → V := u ∘ e
  have hpos' : ∀ n, 0 < eigval n := fun n ↦ hkappa_pos (e n)
  have htend' : Tendsto eigval atTop atTop :=
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin e.injective
  have hJeq' : ∀ n, J (eigvec n) = basis n := fun n ↦ by
    change J (u (e n)) = basis n; rw [hJu (e n), hbasis n, hb]
  have heig' : ∀ (n : ℕ) (v : V),
      B (eigvec n) v = (eigval n : ℂ) * ⟪J (eigvec n), J v⟫_ℂ := fun n v ↦ heq (e n) v
  have hnonnegB : ∀ v : V, 0 ≤ (B v v).re :=
    fun v ↦ le_trans (mul_nonneg hγ.le (sq_nonneg _)) (hco v)
  refine ⟨basis, eigval, eigvec, hpos', he, htend', hJeq', heig', fun v ↦ ?_⟩
  exact tsum_eigval_mul_norm_inner_sq_le B hsymm hnonnegB basis eigval
    (fun n ↦ (hpos' n).le) eigvec hJeq' heig' v

/-- **Pointwise Berezin–Lieb Jensen lower bound for first-order Riesz means**: for any
normalized vector `‖J v‖ = 1` in the domain of an orthonormal variational eigensystem,
`max 0 (lam - (B v v).re) ≤ ∑' n, ‖⟪basis n, J v⟫_ℂ‖ ^ 2 * max 0 (lam - eigval n)`. -/
theorem max_zero_sub_re_le_tsum_norm_inner_sq_mul_max_zero_sub
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hsymm : ∀ u v : V, B v u = star (B u v))
    (hnonneg : ∀ u : V, 0 ≤ (B u u).re)
    {J : V →L[ℂ] H}
    (basis : HilbertBasis ℕ ℂ H)
    (eigval : ℕ → ℝ)
    (heig_nonneg : ∀ n, 0 ≤ eigval n)
    (htend : Tendsto eigval atTop atTop)
    (eigvec : ℕ → V)
    (hJeq : ∀ n, J (eigvec n) = basis n)
    (heig : ∀ (n : ℕ) (v : V), B (eigvec n) v = (eigval n : ℂ) * ⟪J (eigvec n), J v⟫_ℂ)
    {v : V} (hv : ‖J v‖ = 1) (lam : ℝ) :
    max 0 (lam - (B v v).re) ≤
      ∑' n : ℕ, ‖⟪basis n, J v⟫_ℂ‖ ^ 2 * max 0 (lam - eigval n) := by
  let w : ℕ → ℝ := fun n ↦ ‖⟪basis n, J v⟫_ℂ‖ ^ 2
  have hw_nonneg : ∀ n, 0 ≤ w n := fun n ↦ sq_nonneg _
  have hw_summable : Summable w := basis.summable_norm_sq_inner (J v)
  have hw_sum : ∑' n : ℕ, w n = 1 := by rw [basis.tsum_norm_sq_inner (J v), hv, one_pow]
  obtain ⟨hB_sum, hB_le⟩ := tsum_eigval_mul_norm_inner_sq_le B hsymm hnonneg basis eigval
    heig_nonneg eigvec hJeq heig v
  have hw_eig_sum : Summable (fun n ↦ w n * eigval n) := by simpa only [mul_comm] using hB_sum
  have hmax_sum : Summable (fun n ↦ w n * max 0 (lam - eigval n)) := by
    refine summable_of_ne_finset_zero (s := (finite_lt_of_tendsto_atTop htend lam).toFinset)
      fun n hn ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hn
    rw [max_eq_left (sub_nonpos.mpr hn), mul_zero]
  have hsub_eq : (fun n ↦ w n * (lam - eigval n)) = fun n ↦ w n * lam - w n * eigval n :=
    funext fun n ↦ mul_sub (w n) lam (eigval n)
  have hlin : lam - (B v v).re ≤ ∑' n : ℕ, w n * max 0 (lam - eigval n) := by
    calc lam - (B v v).re
        ≤ lam - ∑' n : ℕ, eigval n * w n := by linarith
      _ = (∑' n : ℕ, w n * lam) - ∑' n : ℕ, w n * eigval n := by
          rw [tsum_mul_right, hw_sum, one_mul]
          congr 1; exact tsum_congr fun n ↦ mul_comm (eigval n) (w n)
      _ = ∑' n : ℕ, w n * (lam - eigval n) := by
          rw [hsub_eq, (hw_summable.mul_right lam).tsum_sub hw_eig_sum]
      _ ≤ ∑' n : ℕ, w n * max 0 (lam - eigval n) :=
          Summable.tsum_le_tsum
            (fun n ↦ mul_le_mul_of_nonneg_left (le_max_right 0 _) (hw_nonneg n))
            (hsub_eq ▸ (hw_summable.mul_right lam).sub hw_eig_sum) hmax_sum
  exact max_le (tsum_nonneg fun n ↦ mul_nonneg (hw_nonneg n) (le_max_left 0 _)) hlin

end ComplexSpectralSequence

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete arithmetic witness for `eigvalCount` on `n ↦ (n : ℝ) + 1`: at any `k : ℕ`,
`eigvalCount (fun n : ℕ ↦ (n : ℝ) + 1) k = k`. -/
theorem eigvalCount_nat_succ (k : ℕ) :
    eigvalCount (fun n : ℕ ↦ (n : ℝ) + 1) (k : ℝ) = k := by
  have hset : {n : ℕ | (n : ℝ) + 1 ≤ (k : ℝ)} = Set.Iio k := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    exact_mod_cast (by omega : n + 1 ≤ k ↔ n < k)
  rw [eigvalCount_def, hset, ncard_Iio_eq]

/-- Concrete arithmetic witness for `rieszMean` on `n ↦ (n : ℝ) + 1`: at any `k : ℕ`,
`rieszMean (fun n : ℕ ↦ (n : ℝ) + 1) k = ∑ n ∈ Finset.range k, ((k : ℝ) - ((n : ℝ) + 1))`. -/
theorem rieszMean_nat_succ (k : ℕ) :
    rieszMean (fun n : ℕ ↦ (n : ℝ) + 1) (k : ℝ) =
      ∑ n ∈ Finset.range k, ((k : ℝ) - ((n : ℝ) + 1)) := by
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hmono : Monotone (fun n : ℕ ↦ (n : ℝ) + 1) := fun m n hmn ↦ by simp [hmn]
  rw [rieszMean_eq_sum_range hmono htend (k : ℝ), eigvalCount_nat_succ k]

/-- The harmonic diagonal operator `x ↦ (n ↦ ((n : ℝ) + 1)⁻¹ * x n)` on `ℓ²(ℕ, ℂ)`. -/
def harmonicDiagOpComplex : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2)
    (⟨fun n ↦ (((n : ℝ) + 1 : ℝ) : ℂ)⁻¹, memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩; dsimp only
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩ :
      lp (fun _ : ℕ ↦ ℂ) ⊤)

@[simp, grind =]
theorem harmonicDiagOpComplex_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    harmonicDiagOpComplex x n = (((n : ℝ) + 1 : ℝ) : ℂ)⁻¹ * x n :=
  lp.diagonalCLM_apply _ x n

/-- `harmonicDiagOpComplex` is a compact operator on `ℓ²(ℕ, ℂ)`. -/
theorem isCompactOperator_harmonicDiagOpComplex :
    IsCompactOperator harmonicDiagOpComplex := by
  rw [harmonicDiagOpComplex]
  refine lp.isCompactOperator_diagonalCLM (p := 2) _ ?_
  rw [Nat.cofinite_eq_atTop]
  have hnorm : (fun n : ℕ ↦ ‖(((n : ℝ) + 1 : ℝ) : ℂ)⁻¹‖) =
      fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
    funext n; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
  change Tendsto (fun n : ℕ ↦ ‖(((n : ℝ) + 1 : ℝ) : ℂ)⁻¹‖) atTop (𝓝 0)
  rw [hnorm]; exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- `harmonicDiagOpComplex` is injective on `ℓ²(ℕ, ℂ)`. -/
theorem injective_harmonicDiagOpComplex : Function.Injective harmonicDiagOpComplex := by
  intro x y hxy; ext n
  have hn := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f n) hxy
  simp only [harmonicDiagOpComplex_apply] at hn
  have hne : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact mul_left_cancel₀ (inv_ne_zero hne) hn

/-- `harmonicDiagOpComplex` is a contraction on `ℓ²(ℕ, ℂ)`. -/
theorem norm_harmonicDiagOpComplex_le (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖harmonicDiagOpComplex x‖ ≤ ‖x‖ := by
  have hop : ‖harmonicDiagOpComplex‖ ≤ 1 := by
    rw [harmonicDiagOpComplex, lp.norm_diagonalCLM]
    refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
    change ‖(((n : ℝ) + 1 : ℝ) : ℂ)⁻¹‖ ≤ 1
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact (harmonicDiagOpComplex.le_opNorm x).trans (by nlinarith [norm_nonneg x])

/-- `harmonicDiagOpComplex` has dense range in `ℓ²(ℕ, ℂ)`. -/
theorem denseRange_harmonicDiagOpComplex : DenseRange harmonicDiagOpComplex := by
  intro x
  have hsum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, lp.single 2 n (x n)) atTop (𝓝 x) :=
    (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top x).tendsto_sum_nat
  refine mem_closure_of_tendsto hsum (Eventually.of_forall fun N ↦ ?_)
  refine ⟨∑ n ∈ Finset.range N, lp.single 2 n ((((n : ℝ) + 1 : ℝ) : ℂ) * x n), ?_⟩
  rw [map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_; ext k
  rw [harmonicDiagOpComplex_apply, lp.single_apply, lp.single_apply]
  by_cases hk : k = n
  · subst hk; simp only [Pi.single_eq_same]
    have hne : (((k : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · simp [hk]

/-- The complex Hilbert space `ℓ²(ℕ, ℂ)` is infinite-dimensional. -/
theorem not_finiteDimensional_lp_nat_complex :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  have horth : Orthonormal ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) := by
    refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_⟩
    · rw [lp.norm_single (by norm_num), norm_one]
    · dsimp only
      rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hmn, inner_zero_right]
  have hcard : Cardinal.aleph0 ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    simpa [Cardinal.mk_nat] using horth.linearIndependent.cardinal_le_rank
  exact (not_lt_of_ge hcard) (Module.rank_lt_aleph0 ℂ (lp (fun _ : ℕ ↦ ℂ) 2))

private lemma isCoercive_innerSL_lp_complex :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ u : lp (fun _ : ℕ ↦ ℂ) 2, γ * ‖u‖ ^ 2 ≤ (innerSL ℂ u u).re :=
  ⟨1, zero_lt_one, fun u ↦ by
    change 1 * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, u⟫_ℂ
    rw [one_mul, @norm_sq_eq_re_inner ℂ]⟩

/-- Positive non-vacuity witness on `ℓ²(ℕ, ℂ)`: the standard inner product and
`harmonicDiagOpComplex` satisfy all hypotheses of
`exists_hilbertBasis_nat_of_isCompactOperator_complex`. -/
theorem exists_hilbertBasis_nat_harmonicDiagOpComplex :
    ∃ (basis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (eigval : ℕ → ℝ)
      (eigvec : ℕ → lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ n, 0 < eigval n) ∧
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ n, harmonicDiagOpComplex (eigvec n) = basis n) ∧
      (∀ (n : ℕ) (v : lp (fun _ : ℕ ↦ ℂ) 2),
        ⟪eigvec n, v⟫_ℂ =
          (eigval n : ℂ) * ⟪harmonicDiagOpComplex (eigvec n), harmonicDiagOpComplex v⟫_ℂ) ∧
      ∀ v : lp (fun _ : ℕ ↦ ℂ) 2,
        Summable (fun n ↦ eigval n * ‖⟪basis n, harmonicDiagOpComplex v⟫_ℂ‖ ^ 2) ∧
        ∑' n, eigval n * ‖⟪basis n, harmonicDiagOpComplex v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let B : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ⋆[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪u, v⟫_ℂ
          map_add' := inner_add_right u
          map_smul' := fun c v ↦ inner_smul_right u v c }
      map_add' := fun u₁ u₂ ↦ by ext v; exact inner_add_left u₁ u₂ v
      map_smul' := fun c u ↦ by ext v; exact inner_smul_left u v c }
  have hsymm : ∀ u v : lp (fun _ : ℕ ↦ ℂ) 2, B v u = star (B u v) :=
    fun u v ↦ (inner_conj_symm v u).symm
  have hbound : ∃ C : ℝ, ∀ u v : lp (fun _ : ℕ ↦ ℂ) 2, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖ :=
    ⟨1, fun u v ↦ by simpa only [B, LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      norm_inner_le_norm u v⟩
  obtain ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, heig, hbessel⟩ :=
    exists_hilbertBasis_nat_of_isCompactOperator_complex
      B hsymm hbound isCoercive_innerSL_lp_complex
      isCompactOperator_harmonicDiagOpComplex denseRange_harmonicDiagOpComplex
      not_finiteDimensional_lp_nat_complex
  refine ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, heig, fun v ↦ ?_⟩
  simpa only [B, LinearMap.coe_mk, AddHom.coe_mk, inner_self_eq_norm_sq_to_K,
    Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] using hbessel v

/-- The unilateral right shift `(y₀, y₁, …) ↦ (0, y₀, y₁, …)` on `ℓ²(ℕ, ℂ)`. -/
def unilateralRightShiftComplex :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨{k : ℕ | 1 ≤ k}.indicator (x ∘ fun k ↦ k - 1),
          Memℓp.indicator_comp (lp.memℓp x) fun _ ha _ hb hab ↦ tsub_inj_left ha hb hab⟩
      map_add' := fun x y ↦ by
        ext n
        change {k : ℕ | 1 ≤ k}.indicator ((x + y : lp (fun _ : ℕ ↦ ℂ) 2) ∘ (· - 1)) n =
          {k : ℕ | 1 ≤ k}.indicator (x ∘ (· - 1)) n +
          {k : ℕ | 1 ≤ k}.indicator (y ∘ (· - 1)) n
        cases n with
        | zero => simp
        | succ k =>
          have hmem : k + 1 ∈ {m : ℕ | 1 ≤ m} := Nat.succ_pos k
          simp only [Set.indicator_of_mem hmem, Function.comp_apply, Nat.add_sub_cancel]; rfl
      map_smul' := fun c x ↦ by
        ext n; cases n with | zero => simp [Pi.smul_apply] | succ k => simp [Pi.smul_apply] }
    1
    (fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp
        (fun _ ha _ hb hab ↦ tsub_inj_left ha hb hab) fun _ ↦ rfl)

@[simp, grind =]
theorem unilateralRightShiftComplex_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    unilateralRightShiftComplex x 0 = 0 := by simp [unilateralRightShiftComplex]

@[simp, grind =]
theorem unilateralRightShiftComplex_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    unilateralRightShiftComplex x (n + 1) = x n := by simp [unilateralRightShiftComplex]

/-- `unilateralRightShiftComplex` is a contraction on `ℓ²(ℕ, ℂ)`. -/
theorem norm_unilateralRightShiftComplex_le (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖unilateralRightShiftComplex x‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_eq_indicator_comp
    (fun _ ha _ hb hab ↦ tsub_inj_left ha hb hab) fun _ ↦ rfl

/-- The shifted harmonic operator on `ℓ²(ℕ, ℂ)`, sending
`(x₀, x₁, …) ↦ (0, x₀ / 1, x₁ / 2, …)`. -/
def shiftedHarmonicOpComplex : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  unilateralRightShiftComplex.comp harmonicDiagOpComplex

@[simp, grind =]
theorem shiftedHarmonicOpComplex_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    shiftedHarmonicOpComplex x 0 = 0 := by simp [shiftedHarmonicOpComplex]

@[simp, grind =]
theorem shiftedHarmonicOpComplex_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    shiftedHarmonicOpComplex x (n + 1) = (((n : ℝ) + 1 : ℝ) : ℂ)⁻¹ * x n := by
  simp [shiftedHarmonicOpComplex]

/-- `shiftedHarmonicOpComplex` is compact on `ℓ²(ℕ, ℂ)`. -/
theorem isCompactOperator_shiftedHarmonicOpComplex :
    IsCompactOperator shiftedHarmonicOpComplex :=
  isCompactOperator_harmonicDiagOpComplex.clm_comp unilateralRightShiftComplex

/-- `shiftedHarmonicOpComplex` is injective on `ℓ²(ℕ, ℂ)`. -/
theorem injective_shiftedHarmonicOpComplex :
    Function.Injective shiftedHarmonicOpComplex := by
  intro x y hxy; ext n
  have hn := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f (n + 1)) hxy
  simp only [shiftedHarmonicOpComplex_apply_succ] at hn
  have hne : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact mul_left_cancel₀ (inv_ne_zero hne) hn

/-- `shiftedHarmonicOpComplex` is a contraction on `ℓ²(ℕ, ℂ)`. -/
theorem norm_shiftedHarmonicOpComplex_le (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖shiftedHarmonicOpComplex x‖ ≤ ‖x‖ :=
  (norm_unilateralRightShiftComplex_le (harmonicDiagOpComplex x)).trans
    (norm_harmonicDiagOpComplex_le x)

/- Sharpness witness showing that the dense-range hypothesis in
`exists_hilbertBasis_nat_of_isCompactOperator_complex` cannot be omitted: `innerSL ℂ` and
`shiftedHarmonicOpComplex` on `ℓ²(ℕ, ℂ)` satisfy coercivity, Hermitian symmetry, compactness,
injectivity, contractivity, and infinite-dimensionality, yet possess no `ℕ`-indexed Hilbert basis
of `ℓ²(ℕ, ℂ)` contained in the range of `shiftedHarmonicOpComplex`. -/
private theorem shiftedHarmonicOpComplex_sharpness_witness :
    (∃ γ : ℝ, 0 < γ ∧
      ∀ u : lp (fun _ : ℕ ↦ ℂ) 2, γ * ‖u‖ ^ 2 ≤ (innerSL ℂ u u).re) ∧
      (∀ u v : lp (fun _ : ℕ ↦ ℂ) 2, innerSL ℂ v u = star (innerSL ℂ u v)) ∧
      IsCompactOperator shiftedHarmonicOpComplex ∧
      Function.Injective shiftedHarmonicOpComplex ∧
      (∀ x : lp (fun _ : ℕ ↦ ℂ) 2, ‖shiftedHarmonicOpComplex x‖ ≤ ‖x‖) ∧
      ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ¬ ∃ (basis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (eigval : ℕ → ℝ)
        (eigvec : ℕ → lp (fun _ : ℕ ↦ ℂ) 2),
        (∀ n, 0 < eigval n) ∧
        Monotone eigval ∧
        Tendsto eigval atTop atTop ∧
        (∀ n, shiftedHarmonicOpComplex (eigvec n) = basis n) ∧
        ∀ (n : ℕ) (v : lp (fun _ : ℕ ↦ ℂ) 2),
          innerSL ℂ (eigvec n) v =
            (eigval n : ℂ) *
              ⟪shiftedHarmonicOpComplex (eigvec n), shiftedHarmonicOpComplex v⟫_ℂ := by
  refine ⟨isCoercive_innerSL_lp_complex,
    fun u v ↦ (inner_conj_symm v u).symm,
    isCompactOperator_shiftedHarmonicOpComplex,
    injective_shiftedHarmonicOpComplex,
    norm_shiftedHarmonicOpComplex_le,
    not_finiteDimensional_lp_nat_complex, ?_⟩
  rintro ⟨basis, _, eigvec, -, -, -, hJeq, -⟩
  let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have hrepr : basis.repr e0 = 0 := by
    ext n
    rw [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply, ← hJeq n,
      lp.inner_single_right, shiftedHarmonicOpComplex_apply_zero, inner_zero_left]
  have he0 : e0 = 0 := basis.repr.map_eq_zero_iff.mp hrepr
  have h0 : e0 0 = 0 := by rw [he0]; rfl
  simp [e0] at h0

end Witnesses

end PaperLib.BerezinLieb
