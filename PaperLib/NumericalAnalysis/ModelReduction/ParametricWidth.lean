module

public import PaperLib.NumericalAnalysis.ModelReduction.Bifidelity
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Stechkin $\ell^\beta$ Expansions and Parametric Kolmogorov-Width Decay

Reusable Cohen–DeVore–Schwab / Stechkin $\ell^\beta$ best-$K$-term truncation and Kolmogorov
$K$-width decay infrastructure in Lean with standard axioms for parametric expansions in normed and
inner product spaces:

1. **Stechkin $\ell^\beta$ threshold lemma without sorting** (`0 < β`, `β ≤ 1` / `β < 1`):
   over any arbitrary (possibly uncountable and unordered) index type `ι`, $\ell^\beta \subseteq
   \ell^1$ summability and norm bound `∑' ν, a ν ≤ S ^ (1 / β)`, finiteness and cardinality bound
   `≤ K` of the superlevel set `{ν : ι | (S / (K + 1)) ^ (1 / β) < a ν}`, and the exact Stechkin
   tail $\ell^1$ bound `∑' ν : {ν : ι // ν ∉ Λ}, a ν.1 ≤ S ^ (1 / β) / (K + 1) ^ (1 / β - 1)` (in
   both subtype and `ite` forms).
2. **Bounded-basis parametric expansions and Kolmogorov $K$-width decay**:
   `HasBoundedBasisExpansion`, automatic mode norm summability, uniform state boundedness
   `‖u z‖ ≤ S ^ (1 / β)`, uniform $K$-term truncation error bounds, and algebraic Kolmogorov
   $K$-width decay `Metric.kolmogorovWidth ℝ (Set.range u) K ≤ S ^ (1 / β) / (K + 1) ^ (1 / β - 1)`
   (as well as on `u '' Z₀` for any `Z₀ : Set Z`) for all `K : ℕ`.
3. **Affine $\ell^\beta$ initial-data representations and continuous affine operator transfer**:
   `affineBasisCoeff`, `affineBasisMode`, and `affineParametricInput` indexed over `Option ι`,
   preserving bounded-basis $\ell^\beta$ expansions under composition with any continuous affine map
   `x ↦ u₀ + L x` (`L : X →L[ℝ] H`), with hypercube specialization on `[-1, 1]^ι`.
4. **End-to-end greedy bi-fidelity projection and Bochner $L^2(\mu; H)$ corollaries**:
   combining Stechkin Kolmogorov-width decay with the BMPPT / NGX greedy bounds from
   `PaperLib.NumericalAnalysis.ModelReduction.Bifidelity` on both the exact manifold and
   $\varepsilon_{\mathrm{train}}$-dense training sets, pointwise and in `bochnerL2Norm μ`.
5. **Concrete infinite-dimensional non-vacuity and $\beta = 1$ sharpness witnesses**:
   geometric-mode witness in `lp (fun _ : ℕ ↦ ℝ) 2` at `β = 1 / 2` ($q = 1$), uniform
   non-decay sharpness `1 / 2 ≤ kolmogorovWidth ℝ (Set.range u) K` at `β = 1` in
   `lp (fun _ : ℕ ↦ ℝ) 1`, and exact Euclidean hypercube $K$-width `1 / (K + 1)` on
   `EuclideanSpace ℝ (Fin (K + 1))`.

## Main declarations (in `PaperLib.ReducedOrder`)

- `finite_lt_of_summable_rpow`, `card_lt_threshold_le`, `summable_of_summable_rpow`,
  `tsum_le_rpow_inv_of_summable_rpow`, `exists_finset_card_le_tsum_compl_le`,
  `exists_finset_card_le_tsum_ite_le`.
- `HasBoundedBasisExpansion`, `hasBoundedBasisExpansion_def`, `hasBoundedBasisExpansion_iff`,
  `hasBoundedBasisExpansion_of_rpow`, `norm_le_of_hasBoundedBasisExpansion_rpow`,
  `isBounded_range_of_hasBoundedBasisExpansion_rpow`, `exists_finset_norm_sub_sum_le_of_rpow`,
  `kolmogorovWidth_image_le_of_rpow`, `kolmogorovWidth_range_le_of_rpow`.
- `affineBasisCoeff`, `affineBasisMode`, `affineParametricInput`,
  `hasBoundedBasisExpansion_affineParametricInput`,
  `kolmogorovWidth_range_affineParametricInput_le`, `hasBoundedBasisExpansion_comp_affine`,
  `kolmogorovWidth_image_comp_affineParametricInput_le`,
  `kolmogorovWidth_range_comp_affineParametricInput_le`,
  `kolmogorovWidth_range_hypercube_comp_affine_le`.
- `norm_bifidelityProjErr_le_of_rpow_greedy`, `bochnerL2Norm_bifidelityProjErr_le_of_rpow_greedy`,
  `norm_bifidelityProjErr_le_of_rpow_greedy_dense`,
  `bochnerL2Norm_bifidelityProjErr_le_of_rpow_greedy_dense`,
  `bochnerL2Norm_sub_bifidelitySurrogate_le_of_rpow_greedy`.
- `kolmogorovWidth_lp_one_beta_one_sharpness`, `kolmogorovWidth_euclidean_hypercube_fin`.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace BigOperators Topology ENNReal

namespace PaperLib.ReducedOrder

/-! ### 1. Stechkin $\ell^\beta$ Threshold Lemma Without Sorting -/

section StechkinThreshold
variable {ι : Type*}

/-- Every finite subset of `{ν : ι | τ < a ν}` at threshold `τ = (S / (K + 1)) ^ (1 / β)` (`0 < S`,
`0 < β`) has cardinality at most `K`. -/
theorem card_finset_le_of_lt_threshold {a : ι → ℝ} (ha : ∀ ν, 0 ≤ a ν) {β S : ℝ}
    (hβ0 : 0 < β) (hS_pos : 0 < S) (hsum : Summable fun ν ↦ (a ν) ^ β)
    (hS : (∑' ν, (a ν) ^ β) ≤ S) (K : ℕ) {F : Finset ι}
    (hF : ∀ ν ∈ F, (S / ((K : ℝ) + 1)) ^ (1 / β) < a ν) :
    F.card ≤ K := by
  by_contra hlt
  push Not at hlt
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  set τ : ℝ := (S / ((K : ℝ) + 1)) ^ (1 / β)
  have hdiv_pos : 0 < S / ((K : ℝ) + 1) := div_pos hS_pos hK1_pos
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hdiv_pos _
  have hτ_rpow : τ ^ β = S / ((K : ℝ) + 1) := by
    dsimp [τ]
    rw [← Real.rpow_mul hdiv_pos.le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have hne : F.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hlt)
  have hcard_real : (K : ℝ) + 1 ≤ (F.card : ℝ) := by exact_mod_cast hlt
  have hsum_lt : ∑ _ν ∈ F, τ ^ β < ∑ ν ∈ F, (a ν) ^ β :=
    Finset.sum_lt_sum_of_nonempty hne fun ν hν ↦ Real.rpow_lt_rpow hτ_pos.le (hF ν hν) hβ0
  have hsum_le : ∑ ν ∈ F, (a ν) ^ β ≤ S :=
    (hsum.sum_le_tsum F fun ν _ ↦ Real.rpow_nonneg (ha ν) β).trans hS
  have hlow : S ≤ ∑ _ν ∈ F, τ ^ β := by
    rw [Finset.sum_const, nsmul_eq_mul, hτ_rpow]
    calc S = ((K : ℝ) + 1) * (S / ((K : ℝ) + 1)) := (mul_div_cancel₀ S hK1_pos.ne').symm
      _ ≤ (F.card : ℝ) * (S / ((K : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hcard_real hdiv_pos.le
  exact lt_irrefl S ((hlow.trans_lt hsum_lt).trans_le hsum_le)

/-- For `0 < β` and `0 < S`, the superlevel set `{ν : ι | (S / (K + 1)) ^ (1 / β) < a ν}` of an
$\ell^\beta$-summable family is finite without any countability or sorting assumption on `ι`. -/
theorem finite_lt_of_summable_rpow {a : ι → ℝ} (ha : ∀ ν, 0 ≤ a ν) {β S : ℝ}
    (hβ0 : 0 < β) (hS_pos : 0 < S) (hsum : Summable fun ν ↦ (a ν) ^ β)
    (hS : (∑' ν, (a ν) ^ β) ≤ S) (K : ℕ) :
    {ν : ι | (S / ((K : ℝ) + 1)) ^ (1 / β) < a ν}.Finite := by
  by_contra hinf
  obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf (K + 1)
  have hle := card_finset_le_of_lt_threshold ha hβ0 hS_pos hsum hS K fun _ hν ↦ hF_sub hν
  omega

/-- The `toFinset` of `{ν : ι | (S / (K + 1)) ^ (1 / β) < a ν}` has cardinality at most `K`. -/
theorem card_lt_threshold_le {a : ι → ℝ} (ha : ∀ ν, 0 ≤ a ν) {β S : ℝ}
    (hβ0 : 0 < β) (hS_pos : 0 < S) (hsum : Summable fun ν ↦ (a ν) ^ β)
    (hS : (∑' ν, (a ν) ^ β) ≤ S) (K : ℕ) :
    (finite_lt_of_summable_rpow ha hβ0 hS_pos hsum hS K).toFinset.card ≤ K :=
  card_finset_le_of_lt_threshold ha hβ0 hS_pos hsum hS K fun _ hν ↦
    ((finite_lt_of_summable_rpow ha hβ0 hS_pos hsum hS K).mem_toFinset).mp hν

private lemma rpow_le_mul_rpow_of_le {x S β : ℝ} (hx : 0 ≤ x) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hS_pos : 0 < S) (hx_rpow : x ^ β ≤ S) :
    x ≤ S ^ (1 / β - 1) * x ^ β := by
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hβ0.ne', mul_zero]
  · have hx_le : x ≤ S ^ (1 / β) := by
      calc x = (x ^ β) ^ (1 / β) := by
            rw [← Real.rpow_mul hpos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one]
        _ ≤ S ^ (1 / β) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hpos.le β) hx_rpow (one_div_pos.mpr hβ0).le
    have hS1_pos : 0 < S ^ (1 / β) := Real.rpow_pos_of_pos hS_pos _
    have hrpow_div : x / S ^ (1 / β) ≤ (x / S ^ (1 / β)) ^ β := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (div_pos hpos hS1_pos)
          ((div_le_one hS1_pos).mpr hx_le) hβ1
    rw [Real.div_rpow hpos.le hS1_pos.le,
      ← Real.rpow_mul hS_pos.le, one_div_mul_cancel hβ0.ne', Real.rpow_one] at hrpow_div
    have hmul := (div_le_div_iff₀ hS1_pos hS_pos).mp hrpow_div
    have heq : x ^ β * S ^ (1 / β) / S = S ^ (1 / β - 1) * x ^ β := by
      rw [mul_comm (x ^ β), mul_div_right_comm, ← Real.rpow_sub_one hS_pos.ne']
    exact ((le_div_iff₀ hS_pos).mpr hmul).trans_eq heq

/-- Monotonicity embedding $\ell^\beta \subseteq \ell^1$ for `0 < β ≤ 1` over an arbitrary index
type `ι`: if `a ν ≥ 0` and `∑' ν, (a ν) ^ β` converges, then `∑' ν, a ν` converges. -/
theorem summable_of_summable_rpow {a : ι → ℝ} (ha : ∀ ν, 0 ≤ a ν) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hsum : Summable fun ν ↦ (a ν) ^ β) :
    Summable a := by
  set S₀ : ℝ := ∑' ν, (a ν) ^ β
  have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun ν ↦ Real.rpow_nonneg (ha ν) β
  rcases hS₀_nn.eq_or_lt with hS₀_zero | hS₀_pos
  · have ha_zero : a = 0 := by
      ext ν
      have hν_le : (a ν) ^ β ≤ 0 := by
        rw [hS₀_zero]
        exact hsum.le_tsum ν fun μ _ ↦ Real.rpow_nonneg (ha μ) β
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (ha ν) (Ne.symm hne)) β).not_ge hν_le
    rw [ha_zero]
    exact summable_zero
  · exact Summable.of_nonneg_of_le ha
      (fun ν ↦ rpow_le_mul_rpow_of_le (ha ν) hβ0 hβ1 hS₀_pos
        (hsum.le_tsum ν fun μ _ ↦ Real.rpow_nonneg (ha μ) β))
      (hsum.mul_left _)

/-- Sharp $\ell^1 \le \ell^\beta$ norm inequality for `0 < β ≤ 1`: if `∑' ν, (a ν) ^ β ≤ S`, then
`∑' ν, a ν ≤ S ^ (1 / β)`. -/
theorem tsum_le_rpow_inv_of_summable_rpow {a : ι → ℝ} (ha : ∀ ν, 0 ≤ a ν) {β S : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hsum : Summable fun ν ↦ (a ν) ^ β)
    (hS : (∑' ν, (a ν) ^ β) ≤ S) :
    (∑' ν, a ν) ≤ S ^ (1 / β) := by
  have hS_nn : 0 ≤ S := (tsum_nonneg fun ν ↦ Real.rpow_nonneg (ha ν) β).trans hS
  rcases hS_nn.eq_or_lt with rfl | hS_pos
  · have ha_zero : a = 0 := by
      ext ν
      have hν_le : (a ν) ^ β ≤ 0 := (hsum.le_tsum ν fun μ _ ↦ Real.rpow_nonneg (ha μ) β).trans hS
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (ha ν) (Ne.symm hne)) β).not_ge hν_le
    rw [ha_zero]
    simp only [Pi.zero_apply, tsum_zero]
    exact Real.rpow_nonneg le_rfl _
  · have hsum_a := summable_of_summable_rpow ha hβ0 hβ1 hsum
    calc ∑' ν, a ν
          ≤ ∑' ν, S ^ (1 / β - 1) * (a ν) ^ β :=
            hsum_a.tsum_le_tsum
              (fun ν ↦ rpow_le_mul_rpow_of_le (ha ν) hβ0 hβ1 hS_pos
                ((hsum.le_tsum ν fun μ _ ↦ Real.rpow_nonneg (ha μ) β).trans hS))
              (hsum.mul_left _)
      _ = S ^ (1 / β - 1) * ∑' ν, (a ν) ^ β := tsum_mul_left
      _ ≤ S ^ (1 / β - 1) * S :=
            mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hS_pos.le _)
      _ = S ^ (1 / β) := by
            conv_rhs => rw [show 1 / β = (1 / β - 1) + 1 by ring]
            rw [Real.rpow_add hS_pos, Real.rpow_one]

/-- **Stechkin $\ell^\beta$ tail bound without sorting** (subtype form): for `0 < β < 1`, any
nonnegative family `a : ι → ℝ` with `∑' ν, (a ν) ^ β ≤ S`, and every `K : ℕ`, there exists
`Λ : Finset ι` with `Λ.card ≤ K` such that
`∑' ν : {ν : ι // ν ∉ Λ}, a ν.1 ≤ S ^ (1 / β) / (K + 1) ^ (1 / β - 1)`. -/
theorem exists_finset_card_le_tsum_compl_le {a : ι → ℝ} (ha : ∀ ν, 0 ≤ a ν) {β S : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hsum : Summable fun ν ↦ (a ν) ^ β)
    (hS : (∑' ν, (a ν) ^ β) ≤ S) (K : ℕ) :
    ∃ Λ : Finset ι, Λ.card ≤ K ∧
      (∑' ν : {ν : ι // ν ∉ Λ}, a ν.1) ≤ S ^ (1 / β) / ((K : ℝ) + 1) ^ (1 / β - 1) := by
  have hS_nn : 0 ≤ S := (tsum_nonneg fun ν ↦ Real.rpow_nonneg (ha ν) β).trans hS
  rcases hS_nn.eq_or_lt with rfl | hS_pos
  · refine ⟨∅, Nat.zero_le K, ?_⟩
    have ha_zero : ∀ ν : {ν : ι // ν ∉ (∅ : Finset ι)}, a ν.1 = 0 := fun ν ↦ by
      have hν_le : (a ν.1) ^ β ≤ 0 :=
        (hsum.le_tsum ν.1 fun μ _ ↦ Real.rpow_nonneg (ha μ) β).trans hS
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (ha ν.1) (Ne.symm hne)) β).not_ge hν_le
    simp only [ha_zero, tsum_zero]
    exact div_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg (by positivity) _)
  · have hfin := finite_lt_of_summable_rpow ha hβ0 hS_pos hsum hS K
    let Λ : Finset ι := hfin.toFinset
    refine ⟨Λ, card_lt_threshold_le ha hβ0 hS_pos hsum hS K, ?_⟩
    have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    set τ : ℝ := (S / ((K : ℝ) + 1)) ^ (1 / β)
    have hdiv_pos : 0 < S / ((K : ℝ) + 1) := div_pos hS_pos hK1_pos
    have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hdiv_pos _
    have hpt : ∀ ν : {ν : ι // ν ∉ Λ}, a ν.1 ≤ τ ^ (1 - β) * (a ν.1) ^ β := fun ν ↦ by
      have ha_le_τ : a ν.1 ≤ τ := by
        by_contra hgt
        push Not at hgt
        exact ν.2 (hfin.mem_toFinset.mpr hgt)
      rcases (ha ν.1).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hβ0.ne', mul_zero]
      · calc a ν.1 = (a ν.1) ^ ((1 - β) + β) := by simp [Real.rpow_one]
          _ = (a ν.1) ^ (1 - β) * (a ν.1) ^ β := Real.rpow_add hpos (1 - β) β
          _ ≤ τ ^ (1 - β) * (a ν.1) ^ β :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hpos.le ha_le_τ (sub_pos.mpr hβ1).le)
                  (Real.rpow_nonneg hpos.le β)
    have hsum_a_sub : Summable fun ν : {ν : ι // ν ∉ Λ} ↦ a ν.1 :=
      (summable_of_summable_rpow ha hβ0 hβ1.le hsum).comp_injective Subtype.val_injective
    have hsum_β_sub : Summable fun ν : {ν : ι // ν ∉ Λ} ↦ (a ν.1) ^ β :=
      hsum.comp_injective Subtype.val_injective
    have hsub_le_S : (∑' ν : {ν : ι // ν ∉ Λ}, (a ν.1) ^ β) ≤ S := by
      change (∑' ν : ({ν : ι | ν ∉ Λ} : Set ι), (a ν.1) ^ β) ≤ S
      rw [tsum_subtype {ν : ι | ν ∉ Λ} fun ν ↦ (a ν) ^ β]
      exact ((hsum.indicator {ν : ι | ν ∉ Λ}).tsum_le_tsum
        (Set.indicator_le_self' fun ν _ ↦ Real.rpow_nonneg (ha ν) β) hsum).trans hS
    calc ∑' ν : {ν : ι // ν ∉ Λ}, a ν.1
          ≤ ∑' ν : {ν : ι // ν ∉ Λ}, τ ^ (1 - β) * (a ν.1) ^ β :=
            hsum_a_sub.tsum_le_tsum hpt (hsum_β_sub.mul_left _)
      _ = τ ^ (1 - β) * ∑' ν : {ν : ι // ν ∉ Λ}, (a ν.1) ^ β := tsum_mul_left
      _ ≤ τ ^ (1 - β) * S :=
            mul_le_mul_of_nonneg_left hsub_le_S (Real.rpow_nonneg hτ_pos.le _)
      _ = S ^ (1 / β) / ((K : ℝ) + 1) ^ (1 / β - 1) := by
            dsimp [τ]
            rw [← Real.rpow_mul hdiv_pos.le,
              show 1 / β * (1 - β) = 1 / β - 1 by field_simp [hβ0.ne'],
              Real.div_rpow hS_pos.le hK1_pos.le, div_mul_eq_mul_div]
            congr 1
            conv_rhs => rw [show 1 / β = (1 / β - 1) + 1 by ring]
            rw [Real.rpow_add hS_pos, Real.rpow_one]

/-- **Stechkin $\ell^\beta$ tail bound without sorting** (`ite` form): when `ι` has decidable
equality, there exists `Λ : Finset ι` with `Λ.card ≤ K` such that
`∑' ν, (if ν ∈ Λ then 0 else a ν) ≤ S ^ (1 / β) / (K + 1) ^ (1 / β - 1)`. -/
theorem exists_finset_card_le_tsum_ite_le [DecidableEq ι] {a : ι → ℝ} (ha : ∀ ν, 0 ≤ a ν)
    {β S : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hsum : Summable fun ν ↦ (a ν) ^ β)
    (hS : (∑' ν, (a ν) ^ β) ≤ S) (K : ℕ) :
    ∃ Λ : Finset ι, Λ.card ≤ K ∧
      (∑' ν, (if ν ∈ Λ then 0 else a ν)) ≤ S ^ (1 / β) / ((K : ℝ) + 1) ^ (1 / β - 1) := by
  obtain ⟨Λ, hcard, htail⟩ := exists_finset_card_le_tsum_compl_le ha hβ0 hβ1 hsum hS K
  refine ⟨Λ, hcard, ?_⟩
  have heq : (fun ν : ι ↦ if ν ∈ Λ then 0 else a ν) = Set.indicator {ν : ι | ν ∉ Λ} a := by
    ext ν
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> rfl
  rwa [heq, ← tsum_subtype {ν : ι | ν ∉ Λ} a]

end StechkinThreshold

/-! ### 2. Bounded-Basis Parametric Expansions and Kolmogorov $K$-Width Decay -/

section BoundedBasisExpansion
variable {Z H ι : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- A parametric state map `u : Z → H` admits a *bounded-basis expansion* with scalar basis
functions `ψ : ι → Z → ℝ` and modes `w : ι → H` if `|ψ ν z| ≤ 1` uniformly, `∑' ν, ‖w ν‖ < ∞`,
and `∑_ν ψ ν z • w ν` converges unconditionally to `u z` for every `z : Z`. -/
def HasBoundedBasisExpansion (ψ : ι → Z → ℝ) (w : ι → H) (u : Z → H) : Prop :=
  (∀ ν z, |ψ ν z| ≤ 1) ∧ Summable (fun ν ↦ ‖w ν‖) ∧ ∀ z, HasSum (fun ν ↦ ψ ν z • w ν) (u z)

/-- Definitional formula for `PaperLib.ReducedOrder.HasBoundedBasisExpansion`. -/
theorem hasBoundedBasisExpansion_def (ψ : ι → Z → ℝ) (w : ι → H) (u : Z → H) :
    HasBoundedBasisExpansion ψ w u ↔
      (∀ ν z, |ψ ν z| ≤ 1) ∧ Summable (fun ν ↦ ‖w ν‖) ∧
        ∀ z, HasSum (fun ν ↦ ψ ν z • w ν) (u z) := Iff.rfl

/-- Characterization of `PaperLib.ReducedOrder.HasBoundedBasisExpansion`. -/
theorem hasBoundedBasisExpansion_iff (ψ : ι → Z → ℝ) (w : ι → H) (u : Z → H) :
    HasBoundedBasisExpansion ψ w u ↔
      (∀ ν z, |ψ ν z| ≤ 1) ∧ Summable (fun ν ↦ ‖w ν‖) ∧
        ∀ z, HasSum (fun ν ↦ ψ ν z • w ν) (u z) := Iff.rfl

/-- Any bounded-basis expansion satisfies the uniform truncation residual bound
`‖u z - ∑ ν ∈ Λ, ψ ν z • w ν‖ ≤ ∑' ν : {ν : ι // ν ∉ Λ}, ‖w ν.1‖` without requiring completeness
of `H`. -/
theorem HasBoundedBasisExpansion.norm_sub_sum_le {ψ : ι → Z → ℝ} {w : ι → H} {u : Z → H}
    (hu : HasBoundedBasisExpansion ψ w u) (Λ : Finset ι) (z : Z) :
    ‖u z - ∑ ν ∈ Λ, ψ ν z • w ν‖ ≤ ∑' ν : {ν : ι // ν ∉ Λ}, ‖w ν.1‖ := by
  classical
  rcases hu with ⟨hψ, hw_sum, hhasSum⟩
  have hw_compl : Summable fun x : {ν : ι // ν ∉ Λ} ↦ ‖w x.1‖ :=
    hw_sum.comp_injective Subtype.val_injective
  have htend : Tendsto (fun F : Finset ι ↦ ‖(∑ ν ∈ F, ψ ν z • w ν) - ∑ ν ∈ Λ, ψ ν z • w ν‖)
      atTop (𝓝 ‖u z - ∑ ν ∈ Λ, ψ ν z • w ν‖) := by
    simpa only [sub_eq_add_neg, SummationFilter.unconditional_filter] using
      (((hhasSum z).add_const (-∑ ν ∈ Λ, ψ ν z • w ν)).norm)
  have hev : ∀ᶠ F : Finset ι in atTop,
      ‖(∑ ν ∈ F, ψ ν z • w ν) - ∑ ν ∈ Λ, ψ ν z • w ν‖ ≤ ∑' x : {ν : ι // ν ∉ Λ}, ‖w x.1‖ := by
    refine Filter.eventually_atTop.mpr ⟨Λ, fun F hΛF ↦ ?_⟩
    have hdiff : (∑ ν ∈ F, ψ ν z • w ν) - ∑ ν ∈ Λ, ψ ν z • w ν = ∑ ν ∈ F \ Λ, ψ ν z • w ν := by
      rw [← Finset.sum_sdiff hΛF]
      abel
    have hbij : ∑ ν ∈ F \ Λ, ‖w ν‖ = ∑ x ∈ F.subtype (fun ν ↦ ν ∉ Λ), ‖w x.1‖ := by
      refine Finset.sum_bij (fun ν hν ↦ ⟨ν, (Finset.mem_sdiff.mp hν).2⟩)
        (fun ν hν ↦ Finset.mem_subtype.mpr (Finset.mem_sdiff.mp hν).1)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun x hx ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_subtype.mp hx, x.2⟩, Subtype.ext rfl⟩)
        fun _ _ ↦ rfl
    rw [hdiff]
    calc ‖∑ ν ∈ F \ Λ, ψ ν z • w ν‖
          ≤ ∑ ν ∈ F \ Λ, ‖ψ ν z • w ν‖ := norm_sum_le _ _
      _ ≤ ∑ ν ∈ F \ Λ, ‖w ν‖ := Finset.sum_le_sum fun ν _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) (hψ ν z)
      _ = ∑ x ∈ F.subtype (fun ν ↦ ν ∉ Λ), ‖w x.1‖ := hbij
      _ ≤ ∑' x : {ν : ι // ν ∉ Λ}, ‖w x.1‖ :=
            hw_compl.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
  exact le_of_tendsto htend hev

/-- Pointwise $\ell^1$ norm bound `‖u z‖ ≤ ∑' ν, ‖w ν‖` for any bounded-basis expansion. -/
theorem HasBoundedBasisExpansion.norm_le_tsum {ψ : ι → Z → ℝ} {w : ι → H} {u : Z → H}
    (hu : HasBoundedBasisExpansion ψ w u) (z : Z) :
    ‖u z‖ ≤ ∑' ν, ‖w ν‖ := by
  have h := hu.norm_sub_sum_le ∅ z
  have heq : (∑' ν : {ν : ι // ν ∉ (∅ : Finset ι)}, ‖w ν.1‖) = ∑' ν : ι, ‖w ν‖ :=
    (Equiv.subtypeUnivEquiv (by simp)).tsum_eq fun ν ↦ ‖w ν‖
  simpa [heq] using h

/-- Automatic `HasBoundedBasisExpansion` from $\ell^\beta$ mode summability (`0 < β ≤ 1`). -/
theorem hasBoundedBasisExpansion_of_rpow {ψ : ι → Z → ℝ} {w : ι → H} {u : Z → H}
    (hψ : ∀ ν z, |ψ ν z| ≤ 1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hw_β : Summable fun ν ↦ ‖w ν‖ ^ β)
    (hu : ∀ z, HasSum (fun ν ↦ ψ ν z • w ν) (u z)) :
    HasBoundedBasisExpansion ψ w u :=
  ⟨hψ, summable_of_summable_rpow (fun _ ↦ norm_nonneg _) hβ0 hβ1 hw_β, hu⟩

/-- Uniform state bound `‖u z‖ ≤ S ^ (1 / β)` for an $\ell^\beta$ bounded-basis expansion
(`0 < β ≤ 1`, `∑' ν, ‖w ν‖ ^ β ≤ S`). -/
theorem norm_le_of_hasBoundedBasisExpansion_rpow {ψ : ι → Z → ℝ} {w : ι → H} {u : Z → H}
    (hψ : ∀ ν z, |ψ ν z| ≤ 1) {β S : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hw_β : Summable fun ν ↦ ‖w ν‖ ^ β) (hS : (∑' ν, ‖w ν‖ ^ β) ≤ S)
    (hu : ∀ z, HasSum (fun ν ↦ ψ ν z • w ν) (u z)) (z : Z) :
    ‖u z‖ ≤ S ^ (1 / β) :=
  ((hasBoundedBasisExpansion_of_rpow hψ hβ0 hβ1 hw_β hu).norm_le_tsum z).trans
    (tsum_le_rpow_inv_of_summable_rpow (fun _ ↦ norm_nonneg _) hβ0 hβ1 hw_β hS)

/-- Boundedness of `Set.range u` in `H` for any $\ell^\beta$ bounded-basis expansion
(`0 < β ≤ 1`). -/
theorem isBounded_range_of_hasBoundedBasisExpansion_rpow {ψ : ι → Z → ℝ} {w : ι → H} {u : Z → H}
    (hψ : ∀ ν z, |ψ ν z| ≤ 1) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hw_β : Summable fun ν ↦ ‖w ν‖ ^ β)
    (hu : ∀ z, HasSum (fun ν ↦ ψ ν z • w ν) (u z)) :
    Bornology.IsBounded (Set.range u) := by
  refine (Metric.isBounded_closedBall (x := (0 : H))
    (r := (∑' ν, ‖w ν‖ ^ β) ^ (1 / β))).subset ?_
  rintro _ ⟨z, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using
    norm_le_of_hasBoundedBasisExpansion_rpow hψ hβ0 hβ1 hw_β le_rfl hu z

/-- Uniform $K$-term Stechkin truncation error bound for bounded-basis $\ell^\beta$ expansions
(`0 < β < 1`): for every `K : ℕ`, there exists `Λ : Finset ι` with `Λ.card ≤ K` such that
`‖u z - ∑ ν ∈ Λ, ψ ν z • w ν‖ ≤ S ^ (1 / β) / (K + 1) ^ (1 / β - 1)` for all `z : Z`. -/
theorem exists_finset_norm_sub_sum_le_of_rpow {ψ : ι → Z → ℝ} {w : ι → H} {u : Z → H}
    (hψ : ∀ ν z, |ψ ν z| ≤ 1) {β S : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hw_β : Summable fun ν ↦ ‖w ν‖ ^ β) (hS : (∑' ν, ‖w ν‖ ^ β) ≤ S)
    (hu : ∀ z, HasSum (fun ν ↦ ψ ν z • w ν) (u z)) (K : ℕ) :
    ∃ Λ : Finset ι, Λ.card ≤ K ∧ ∀ z : Z,
      ‖u z - ∑ ν ∈ Λ, ψ ν z • w ν‖ ≤ S ^ (1 / β) / ((K : ℝ) + 1) ^ (1 / β - 1) := by
  have hexp := hasBoundedBasisExpansion_of_rpow hψ hβ0 hβ1.le hw_β hu
  obtain ⟨Λ, hcard, htail⟩ :=
    exists_finset_card_le_tsum_compl_le (fun ν ↦ norm_nonneg (w ν)) hβ0 hβ1 hw_β hS K
  exact ⟨Λ, hcard, fun z ↦ (hexp.norm_sub_sum_le Λ z).trans htail⟩

/-- **Cohen–DeVore–Schwab / Stechkin Kolmogorov $K$-width decay** on `u '' Z₀` for any parameter
subset `Z₀ : Set Z` (`0 < β < 1`):
`Metric.kolmogorovWidth ℝ (u '' Z₀) K ≤ S ^ (1 / β) / (K + 1) ^ (1 / β - 1)` for all `K : ℕ`. -/
theorem kolmogorovWidth_image_le_of_rpow {ψ : ι → Z → ℝ} {w : ι → H} {u : Z → H}
    (hψ : ∀ ν z, |ψ ν z| ≤ 1) {β S : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hw_β : Summable fun ν ↦ ‖w ν‖ ^ β) (hS : (∑' ν, ‖w ν‖ ^ β) ≤ S)
    (hu : ∀ z, HasSum (fun ν ↦ ψ ν z • w ν) (u z)) (Z₀ : Set Z) (K : ℕ) :
    Metric.kolmogorovWidth ℝ (u '' Z₀) K ≤ S ^ (1 / β) / ((K : ℝ) + 1) ^ (1 / β - 1) := by
  classical
  have hS_nn : 0 ≤ S := (tsum_nonneg fun ν ↦ Real.rpow_nonneg (norm_nonneg _) β).trans hS
  obtain ⟨Λ, hcard, htrunc⟩ := exists_finset_norm_sub_sum_le_of_rpow hψ hβ0 hβ1 hw_β hS hu K
  let V : Submodule ℝ H := Submodule.span ℝ ((Λ.image w : Finset H) : Set H)
  have hV_rank : Module.rank ℝ V ≤ K := by
    calc Module.rank ℝ V
          ≤ ((Λ.image w).card : Cardinal) := rank_span_finset_le (Λ.image w)
      _ ≤ (K : Cardinal) := by exact_mod_cast Finset.card_image_le.trans hcard
  have hr_nn : 0 ≤ S ^ (1 / β) / ((K : ℝ) + 1) ^ (1 / β - 1) :=
    div_nonneg (Real.rpow_nonneg hS_nn _) (Real.rpow_nonneg (by positivity) _)
  refine Metric.kolmogorovWidth_le_of_forall_infDist_le hV_rank hr_nn ?_
  rintro _ ⟨z, _, rfl⟩
  have hmem : (∑ ν ∈ Λ, ψ ν z • w ν) ∈ V :=
    Submodule.sum_mem V fun ν hν ↦ Submodule.smul_mem V (ψ ν z)
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem w hν)))
  calc Metric.infDist (u z) (V : Set H)
        ≤ dist (u z) (∑ ν ∈ Λ, ψ ν z • w ν) := Metric.infDist_le_dist_of_mem hmem
    _ = ‖u z - ∑ ν ∈ Λ, ψ ν z • w ν‖ := dist_eq_norm _ _
    _ ≤ S ^ (1 / β) / ((K : ℝ) + 1) ^ (1 / β - 1) := htrunc z

/-- **Cohen–DeVore–Schwab / Stechkin Kolmogorov $K$-width decay** on the full solution manifold
`Set.range u` (`0 < β < 1`):
`Metric.kolmogorovWidth ℝ (Set.range u) K ≤ S ^ (1 / β) / (K + 1) ^ (1 / β - 1)` for all `K : ℕ`.
-/
theorem kolmogorovWidth_range_le_of_rpow {ψ : ι → Z → ℝ} {w : ι → H} {u : Z → H}
    (hψ : ∀ ν z, |ψ ν z| ≤ 1) {β S : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hw_β : Summable fun ν ↦ ‖w ν‖ ^ β) (hS : (∑' ν, ‖w ν‖ ^ β) ≤ S)
    (hu : ∀ z, HasSum (fun ν ↦ ψ ν z • w ν) (u z)) (K : ℕ) :
    Metric.kolmogorovWidth ℝ (Set.range u) K ≤ S ^ (1 / β) / ((K : ℝ) + 1) ^ (1 / β - 1) := by
  simpa only [Set.image_univ] using
    kolmogorovWidth_image_le_of_rpow hψ hβ0 hβ1 hw_β hS hu Set.univ K

end BoundedBasisExpansion

/-! ### 3. Affine $\ell^\beta$ Initial-Data Representations and Continuous-Linear-Operator Transfer
-/

section AffineParametricInput

/-- Augmented scalar basis functions on `Option ι` assigning the constant function `1` to `none`
and `coord j` to `some j`. -/
def affineBasisCoeff {Z ι : Type*} (coord : ι → Z → ℝ) : Option ι → Z → ℝ
  | none, _ => 1
  | some j, z => coord j z

/-- Definitional formula for `PaperLib.ReducedOrder.affineBasisCoeff`. -/
theorem affineBasisCoeff_def {Z ι : Type*} (coord : ι → Z → ℝ) (o : Option ι) (z : Z) :
    affineBasisCoeff coord o z = Option.elim o 1 (fun j ↦ coord j z) := by
  cases o <;> rfl

/-- Evaluation of `PaperLib.ReducedOrder.affineBasisCoeff` at `none`. -/
@[simp, grind =] theorem affineBasisCoeff_none {Z ι : Type*} (coord : ι → Z → ℝ) (z : Z) :
    affineBasisCoeff coord none z = 1 := by rfl

/-- Evaluation of `PaperLib.ReducedOrder.affineBasisCoeff` at `some j`. -/
@[simp, grind =] theorem affineBasisCoeff_some {Z ι : Type*} (coord : ι → Z → ℝ) (j : ι) (z : Z) :
    affineBasisCoeff coord (some j) z = coord j z := by rfl

/-- Uniform unit bound on `affineBasisCoeff coord` from `∀ j z, |coord j z| ≤ 1`. -/
theorem abs_affineBasisCoeff_le_one {Z ι : Type*} {coord : ι → Z → ℝ}
    (hcoord : ∀ j z, |coord j z| ≤ 1) (o : Option ι) (z : Z) :
    |affineBasisCoeff coord o z| ≤ 1 := by
  cases o with
  | none => simp
  | some j => exact hcoord j z

/-- Augmented mode family on `Option ι` assigning the mean state `f₀` to `none` and `g j` to
`some j`. -/
def affineBasisMode {X ι : Type*} (f₀ : X) (g : ι → X) : Option ι → X
  | none => f₀
  | some j => g j

/-- Definitional formula for `PaperLib.ReducedOrder.affineBasisMode`. -/
theorem affineBasisMode_def {X ι : Type*} (f₀ : X) (g : ι → X) (o : Option ι) :
    affineBasisMode f₀ g o = Option.elim o f₀ g := by
  cases o <;> rfl

/-- Evaluation of `PaperLib.ReducedOrder.affineBasisMode` at `none`. -/
@[simp, grind =] theorem affineBasisMode_none {X ι : Type*} (f₀ : X) (g : ι → X) :
    affineBasisMode f₀ g none = f₀ := by rfl

/-- Evaluation of `PaperLib.ReducedOrder.affineBasisMode` at `some j`. -/
@[simp, grind =] theorem affineBasisMode_some {X ι : Type*} (f₀ : X) (g : ι → X) (j : ι) :
    affineBasisMode f₀ g (some j) = g j := by rfl

/-- Cohen–DeVore affine parametric input representation `f_in z = f₀ + ∑' j, coord j z • g j`. -/
noncomputable def affineParametricInput {Z X ι : Type*} [AddCommMonoid X] [TopologicalSpace X]
    [Module ℝ X] (coord : ι → Z → ℝ) (f₀ : X) (g : ι → X) (z : Z) : X :=
  f₀ + ∑' j, coord j z • g j

/-- Definitional formula for `PaperLib.ReducedOrder.affineParametricInput`. -/
theorem affineParametricInput_def {Z X ι : Type*} [AddCommMonoid X] [TopologicalSpace X]
    [Module ℝ X] (coord : ι → Z → ℝ) (f₀ : X) (g : ι → X) :
    affineParametricInput coord f₀ g = fun z ↦ f₀ + ∑' j, coord j z • g j := by rfl

/-- Pointwise evaluation of `PaperLib.ReducedOrder.affineParametricInput`. -/
@[simp, grind =] theorem affineParametricInput_apply {Z X ι : Type*} [AddCommMonoid X]
    [TopologicalSpace X] [Module ℝ X] (coord : ι → Z → ℝ) (f₀ : X) (g : ι → X) (z : Z) :
    affineParametricInput coord f₀ g z = f₀ + ∑' j, coord j z • g j := by rfl

private lemma hasSum_option_elim {M ι : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (b : M) {f : ι → M} {a : M} (hf : HasSum f a) :
    HasSum (fun o : Option ι ↦ Option.elim o b f) (b + a) := by
  have h1 : HasSum (fun o : Option ι ↦ if o = none then b else 0) b := hasSum_ite_eq none b
  have h2 : HasSum (fun o : Option ι ↦ Option.elim o 0 f) a := by
    refine ((Option.some_injective ι).hasSum_iff ?_).mp hf
    rintro (_ | j) hj
    · rfl
    · exact absurd ⟨j, rfl⟩ hj
  have hadd := h1.add h2
  convert hadd using 1
  ext (_ | j) <;> simp

private lemma summable_option_elim {M ι : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (b : M) {f : ι → M} (hf : Summable f) :
    Summable (fun o : Option ι ↦ Option.elim o b f) :=
  (hasSum_option_elim b hf.hasSum).summable

private lemma tsum_option_elim {M ι : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] [T2Space M] (b : M) {f : ι → M} (hf : Summable f) :
    (∑' o : Option ι, Option.elim o b f) = b + ∑' j : ι, f j :=
  (hasSum_option_elim b hf.hasSum).tsum_eq

/-- Composing any bounded-basis expansion `u : Z → X` with a continuous affine map
`x ↦ u₀ + L x` (`L : X →L[ℝ] H`) yields a bounded-basis expansion over `Option ι`. -/
theorem hasBoundedBasisExpansion_comp_affine {Z X H ι : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {ψ : ι → Z → ℝ} {w : ι → X} {u : Z → X} (hu : HasBoundedBasisExpansion ψ w u)
    (u₀ : H) (L : X →L[ℝ] H) :
    HasBoundedBasisExpansion (affineBasisCoeff ψ) (affineBasisMode u₀ (fun ν ↦ L (w ν)))
      (fun z ↦ u₀ + L (u z)) := by
  rcases hu with ⟨hψ, hw_sum, hhasSum⟩
  refine ⟨abs_affineBasisCoeff_le_one hψ, ?_, fun z ↦ ?_⟩
  · have hLw : Summable fun ν : ι ↦ ‖L (w ν)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ L.le_opNorm (w ν))
        (hw_sum.mul_left ‖L‖)
    have heq : (fun o : Option ι ↦ ‖affineBasisMode u₀ (fun ν ↦ L (w ν)) o‖) =
        fun o : Option ι ↦ Option.elim o ‖u₀‖ (fun ν ↦ ‖L (w ν)‖) := by
      ext (_ | ν) <;> rfl
    rw [heq]
    exact summable_option_elim ‖u₀‖ hLw
  · have hLsum : HasSum (fun ν : ι ↦ ψ ν z • L (w ν)) (L (u z)) := by
      simpa only [map_smul] using (hhasSum z).mapL L
    have heq : (fun o : Option ι ↦
        affineBasisCoeff ψ o z • affineBasisMode u₀ (fun ν ↦ L (w ν)) o) =
        fun o : Option ι ↦ Option.elim o u₀ (fun ν ↦ ψ ν z • L (w ν)) := by
      ext (_ | ν) <;> simp
    rw [heq]
    exact hasSum_option_elim u₀ hLsum

section BanachInput
variable {Z X H ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- In a complete normed space `X`, `affineParametricInput coord f₀ g` satisfies
`HasBoundedBasisExpansion` over `Option ι` whenever `|coord j z| ≤ 1` and `∑' j, ‖g j‖ ^ β < ∞`
(`0 < β ≤ 1`). -/
theorem hasBoundedBasisExpansion_affineParametricInput {coord : ι → Z → ℝ}
    (hcoord : ∀ j z, |coord j z| ≤ 1) (f₀ : X) {g : ι → X} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hg : Summable fun j ↦ ‖g j‖ ^ β) :
    HasBoundedBasisExpansion (affineBasisCoeff coord) (affineBasisMode f₀ g)
      (affineParametricInput coord f₀ g) := by
  have hg_norm : Summable fun j ↦ ‖g j‖ :=
    summable_of_summable_rpow (fun _ ↦ norm_nonneg _) hβ0 hβ1 hg
  refine ⟨abs_affineBasisCoeff_le_one hcoord, ?_, fun z ↦ ?_⟩
  · have heq : (fun o : Option ι ↦ ‖affineBasisMode f₀ g o‖) =
        fun o : Option ι ↦ Option.elim o ‖f₀‖ (fun j ↦ ‖g j‖) := by
      ext (_ | j) <;> rfl
    rw [heq]
    exact summable_option_elim ‖f₀‖ hg_norm
  · have hsum_z : Summable fun j ↦ coord j z • g j :=
      Summable.of_norm_bounded hg_norm fun j ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hcoord j z)
    have heq : (fun o : Option ι ↦ affineBasisCoeff coord o z • affineBasisMode f₀ g o) =
        fun o : Option ι ↦ Option.elim o f₀ (fun j ↦ coord j z • g j) := by
      ext (_ | j) <;> simp
    rw [heq, affineParametricInput_apply]
    exact hasSum_option_elim f₀ hsum_z.hasSum

/-- Kolmogorov $K$-width decay of an affine $\ell^\beta$ input family
`f_in z = f₀ + ∑' j, coord j z • g j` (`0 < β < 1`):
`Metric.kolmogorovWidth ℝ (Set.range (affineParametricInput coord f₀ g)) K ≤
  (‖f₀‖ ^ β + ∑' j, ‖g j‖ ^ β) ^ (1 / β) / (K + 1) ^ (1 / β - 1)`. -/
theorem kolmogorovWidth_range_affineParametricInput_le {coord : ι → Z → ℝ}
    (hcoord : ∀ j z, |coord j z| ≤ 1) (f₀ : X) {g : ι → X} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hg : Summable fun j ↦ ‖g j‖ ^ β) (K : ℕ) :
    Metric.kolmogorovWidth ℝ (Set.range (affineParametricInput coord f₀ g)) K ≤
      (‖f₀‖ ^ β + ∑' j, ‖g j‖ ^ β) ^ (1 / β) / ((K : ℝ) + 1) ^ (1 / β - 1) := by
  have hexp := hasBoundedBasisExpansion_affineParametricInput hcoord f₀ hβ0 hβ1.le hg
  have heq : (fun o : Option ι ↦ ‖affineBasisMode f₀ g o‖ ^ β) =
      fun o : Option ι ↦ Option.elim o (‖f₀‖ ^ β) (fun j ↦ ‖g j‖ ^ β) := by
    ext (_ | j) <;> rfl
  have hsum_opt : Summable fun o : Option ι ↦ ‖affineBasisMode f₀ g o‖ ^ β := by
    rw [heq]
    exact summable_option_elim (‖f₀‖ ^ β) hg
  have htsum_eq : (∑' o : Option ι, ‖affineBasisMode f₀ g o‖ ^ β) =
      ‖f₀‖ ^ β + ∑' j, ‖g j‖ ^ β := by
    rw [heq]
    exact tsum_option_elim (‖f₀‖ ^ β) hg
  exact kolmogorovWidth_range_le_of_rpow hexp.1 hβ0 hβ1 hsum_opt htsum_eq.le hexp.2.2 K

/-- Composing `affineParametricInput coord f₀ g` with a continuous affine map `x ↦ u₀ + L x`
(`L : X →L[ℝ] H`) preserves the bounded-basis expansion over `Option ι` with constant mode
`u₀ + L f₀` and fluctuation modes `fun j ↦ L (g j)`. -/
theorem hasBoundedBasisExpansion_comp_affineParametricInput {coord : ι → Z → ℝ}
    (hcoord : ∀ j z, |coord j z| ≤ 1) (f₀ : X) {g : ι → X} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hg : Summable fun j ↦ ‖g j‖ ^ β)
    (u₀ : H) (L : X →L[ℝ] H) :
    HasBoundedBasisExpansion (affineBasisCoeff coord)
      (affineBasisMode (u₀ + L f₀) (fun j ↦ L (g j)))
      (fun z ↦ u₀ + L (affineParametricInput coord f₀ g z)) := by
  have hg_norm : Summable fun j ↦ ‖g j‖ :=
    summable_of_summable_rpow (fun _ ↦ norm_nonneg _) hβ0 hβ1 hg
  have hLg_norm : Summable fun j ↦ ‖L (g j)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ L.le_opNorm (g j))
      (hg_norm.mul_left ‖L‖)
  refine ⟨abs_affineBasisCoeff_le_one hcoord, ?_, fun z ↦ ?_⟩
  · have heq : (fun o : Option ι ↦ ‖affineBasisMode (u₀ + L f₀) (fun j ↦ L (g j)) o‖) =
        fun o : Option ι ↦ Option.elim o ‖u₀ + L f₀‖ (fun j ↦ ‖L (g j)‖) := by
      ext (_ | j) <;> rfl
    rw [heq]
    exact summable_option_elim ‖u₀ + L f₀‖ hLg_norm
  · have hsum_z : Summable fun j ↦ coord j z • g j :=
      Summable.of_norm_bounded hg_norm fun j ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hcoord j z)
    have hLsum : HasSum (fun j ↦ coord j z • L (g j)) (L (∑' j, coord j z • g j)) := by
      simpa only [map_smul] using hsum_z.hasSum.mapL L
    have heq : (fun o : Option ι ↦
        affineBasisCoeff coord o z • affineBasisMode (u₀ + L f₀) (fun j ↦ L (g j)) o) =
        fun o : Option ι ↦ Option.elim o (u₀ + L f₀) (fun j ↦ coord j z • L (g j)) := by
      ext (_ | j) <;> simp
    dsimp only
    rw [heq, affineParametricInput_apply, map_add, ← add_assoc]
    exact hasSum_option_elim (u₀ + L f₀) hLsum

/-- **Continuous-affine-operator Kolmogorov $K$-width transfer** on `Z₀ : Set Z`: for
`f_in = affineParametricInput coord f₀ g` (`0 < β < 1`) and `L : X →L[ℝ] H`,
`Metric.kolmogorovWidth ℝ ((fun z ↦ u₀ + L (f_in z)) '' Z₀) K ≤ C₀ / (K + 1) ^ (1 / β - 1)`
with `C₀ = (‖u₀ + L f₀‖ ^ β + ‖L‖ ^ β * ∑' j, ‖g j‖ ^ β) ^ (1 / β)`. -/
theorem kolmogorovWidth_image_comp_affineParametricInput_le {coord : ι → Z → ℝ}
    (hcoord : ∀ j z, |coord j z| ≤ 1) (f₀ : X) {g : ι → X} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hg : Summable fun j ↦ ‖g j‖ ^ β)
    (u₀ : H) (L : X →L[ℝ] H) (Z₀ : Set Z) (K : ℕ) :
    Metric.kolmogorovWidth ℝ ((fun z ↦ u₀ + L (affineParametricInput coord f₀ g z)) '' Z₀) K ≤
      (‖u₀ + L f₀‖ ^ β + ‖L‖ ^ β * ∑' j, ‖g j‖ ^ β) ^ (1 / β) /
        ((K : ℝ) + 1) ^ (1 / β - 1) := by
  have hexp := hasBoundedBasisExpansion_comp_affineParametricInput hcoord f₀ hβ0 hβ1.le hg u₀ L
  have hLg_le : ∀ j : ι, ‖L (g j)‖ ^ β ≤ ‖L‖ ^ β * ‖g j‖ ^ β := fun j ↦
    (Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm (g j)) hβ0.le).trans_eq
      (Real.mul_rpow (norm_nonneg L) (norm_nonneg (g j)))
  have hLg_β : Summable fun j ↦ ‖L (g j)‖ ^ β :=
    Summable.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg (norm_nonneg _) β) hLg_le (hg.mul_left _)
  have heq : (fun o : Option ι ↦ ‖affineBasisMode (u₀ + L f₀) (fun j ↦ L (g j)) o‖ ^ β) =
      fun o : Option ι ↦ Option.elim o (‖u₀ + L f₀‖ ^ β) (fun j ↦ ‖L (g j)‖ ^ β) := by
    ext (_ | j) <;> rfl
  have hsum_opt : Summable fun o : Option ι ↦
      ‖affineBasisMode (u₀ + L f₀) (fun j ↦ L (g j)) o‖ ^ β := by
    rw [heq]
    exact summable_option_elim (‖u₀ + L f₀‖ ^ β) hLg_β
  have htsum_le : (∑' o : Option ι, ‖affineBasisMode (u₀ + L f₀) (fun j ↦ L (g j)) o‖ ^ β) ≤
      ‖u₀ + L f₀‖ ^ β + ‖L‖ ^ β * ∑' j, ‖g j‖ ^ β := by
    rw [heq, tsum_option_elim (‖u₀ + L f₀‖ ^ β) hLg_β]
    gcongr
    exact (hLg_β.tsum_le_tsum hLg_le (hg.mul_left _)).trans_eq tsum_mul_left
  exact kolmogorovWidth_image_le_of_rpow hexp.1 hβ0 hβ1 hsum_opt htsum_le hexp.2.2 Z₀ K

/-- **Continuous-affine-operator Kolmogorov $K$-width transfer** on the full range
`Set.range (fun z ↦ u₀ + L (affineParametricInput coord f₀ g z))` (`0 < β < 1`). -/
theorem kolmogorovWidth_range_comp_affineParametricInput_le {coord : ι → Z → ℝ}
    (hcoord : ∀ j z, |coord j z| ≤ 1) (f₀ : X) {g : ι → X} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hg : Summable fun j ↦ ‖g j‖ ^ β)
    (u₀ : H) (L : X →L[ℝ] H) (K : ℕ) :
    Metric.kolmogorovWidth ℝ
        (Set.range fun z ↦ u₀ + L (affineParametricInput coord f₀ g z)) K ≤
      (‖u₀ + L f₀‖ ^ β + ‖L‖ ^ β * ∑' j, ‖g j‖ ^ β) ^ (1 / β) /
        ((K : ℝ) + 1) ^ (1 / β - 1) := by
  simpa only [Set.image_univ] using
    kolmogorovWidth_image_comp_affineParametricInput_le hcoord f₀ hβ0 hβ1 hg u₀ L Set.univ K

/-- Hypercube specialization on `Z = {z : ι → ℝ // ∀ j, z j ∈ Set.Icc (-1) 1}` for
`z ↦ u₀ + L (f₀ + ∑' j, z.1 j • g j)` (`0 < β < 1`). -/
theorem kolmogorovWidth_range_hypercube_comp_affine_le (f₀ : X) {g : ι → X} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hg : Summable fun j ↦ ‖g j‖ ^ β)
    (u₀ : H) (L : X →L[ℝ] H) (K : ℕ) :
    Metric.kolmogorovWidth ℝ
        (Set.range fun z : {z : ι → ℝ // ∀ j, z j ∈ Set.Icc (-1) 1} ↦
          u₀ + L (f₀ + ∑' j, z.1 j • g j)) K ≤
      (‖u₀ + L f₀‖ ^ β + ‖L‖ ^ β * ∑' j, ‖g j‖ ^ β) ^ (1 / β) /
        ((K : ℝ) + 1) ^ (1 / β - 1) := by
  have hcoord : ∀ (j : ι) (z : {z : ι → ℝ // ∀ j, z j ∈ Set.Icc (-1) 1}), |z.1 j| ≤ 1 :=
    fun j z ↦ abs_le.mpr (z.2 j)
  simpa only [affineParametricInput_apply] using
    kolmogorovWidth_range_comp_affineParametricInput_le hcoord f₀ hβ0 hβ1 hg u₀ L K

end BanachInput
end AffineParametricInput

/-! ### 4. End-to-End Greedy Bi-Fidelity Projection and Bochner $L^2(\mu; H)$ Corollaries -/

section BifidelityCorollaries
variable {Z H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℕ}

/-- **End-to-end greedy bi-fidelity projection bound** on an $\varepsilon_{\mathrm{train}}$-dense
parameter training subset `Γ : Set Z` under Stechkin $\ell^\beta$ mode decay (`0 < β < 1`,
`q = 1 / β - 1 > 0`). -/
theorem norm_bifidelityProjErr_le_of_rpow_greedy_dense {ψ : ι → Z → ℝ} {w : ι → H} {uL : Z → H}
    (hψ : ∀ ν z, |ψ ν z| ≤ 1) {β S : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hw_β : Summable fun ν ↦ ‖w ν‖ ^ β) (hS : (∑' ν, ‖w ν‖ ^ β) ≤ S)
    (huL : ∀ z, HasSum (fun ν ↦ ψ ν z • w ν) (uL z))
    {γ : Fin K → Z} (hG : (bifidelityGram uL γ).PosDef)
    {Γ : Set Z} {ε_train : ℝ} (hε : 0 ≤ ε_train)
    (hgreedy : IsGreedySequenceOn (uL '' Γ) (uL ∘ γ))
    (hdense : ∀ z : Z, ∃ z' ∈ Γ, ‖uL z - uL z'‖ ≤ ε_train) (z : Z) :
    ‖bifidelityProjErr uL γ z‖ ≤
      (Real.sqrt 2 * (3 / 2 : ℝ) ^ ((1 / β - 1) / 2) * S ^ (1 / β)) /
        ((K : ℝ) / 2 + 1) ^ ((1 / β - 1) / 2) + ε_train := by
  have hS_nn : 0 ≤ S := (tsum_nonneg fun ν ↦ Real.rpow_nonneg (norm_nonneg _) β).trans hS
  have hbdd_range := isBounded_range_of_hasBoundedBasisExpansion_rpow hψ hβ0 hβ1.le hw_β huL
  have hbdd_train : Bornology.IsBounded (uL '' Γ) :=
    hbdd_range.subset (Set.image_subset_range uL Γ)
  have hq : 0 < 1 / β - 1 := sub_pos.mpr (one_lt_one_div hβ0 hβ1)
  refine norm_bifidelityProjErr_le_of_greedy_dense hG hbdd_train (Real.rpow_nonneg hS_nn _) hq hε
    (fun m ↦ kolmogorovWidth_image_le_of_rpow hψ hβ0 hβ1 hw_β hS huL Γ m)
    hgreedy
    (by rintro _ ⟨z₀, rfl⟩; obtain ⟨z', hz', hd⟩ := hdense z₀; exact ⟨uL z', ⟨z', hz', rfl⟩, hd⟩)
    (Metric.bddAbove_image_infDist_of_isBounded hbdd_range _)
    ⟨z, rfl⟩

/-- **Exact-manifold greedy bi-fidelity projection bound** under Stechkin $\ell^\beta$ mode decay
(`0 < β < 1`, `q = 1 / β - 1 > 0`). -/
theorem norm_bifidelityProjErr_le_of_rpow_greedy {ψ : ι → Z → ℝ} {w : ι → H} {uL : Z → H}
    (hψ : ∀ ν z, |ψ ν z| ≤ 1) {β S : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hw_β : Summable fun ν ↦ ‖w ν‖ ^ β) (hS : (∑' ν, ‖w ν‖ ^ β) ≤ S)
    (huL : ∀ z, HasSum (fun ν ↦ ψ ν z • w ν) (uL z))
    {γ : Fin K → Z} (hG : (bifidelityGram uL γ).PosDef)
    (hgreedy : IsGreedySequenceOn (Set.range uL) (uL ∘ γ)) (z : Z) :
    ‖bifidelityProjErr uL γ z‖ ≤
      (Real.sqrt 2 * (3 / 2 : ℝ) ^ ((1 / β - 1) / 2) * S ^ (1 / β)) /
        ((K : ℝ) / 2 + 1) ^ ((1 / β - 1) / 2) := by
  have h := norm_bifidelityProjErr_le_of_rpow_greedy_dense hψ hβ0 hβ1 hw_β hS huL hG
    (Γ := Set.univ) le_rfl (by simpa only [Set.image_univ] using hgreedy)
    (fun z₀ ↦ ⟨z₀, Set.mem_univ z₀, by simp⟩) z
  simpa only [add_zero] using h

/-- **Bochner $L^2(\mu; H)$ greedy bi-fidelity projection bound** on a probability space `(Z, μ)`
from an $\varepsilon_{\mathrm{train}}$-dense training set `Γ : Set Z` (`0 < β < 1`). -/
theorem bochnerL2Norm_bifidelityProjErr_le_of_rpow_greedy_dense [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {ψ : ι → Z → ℝ} {w : ι → H} {uL : Z → H}
    (hψ : ∀ ν z, |ψ ν z| ≤ 1) {β S : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hw_β : Summable fun ν ↦ ‖w ν‖ ^ β) (hS : (∑' ν, ‖w ν‖ ^ β) ≤ S)
    (huL : ∀ z, HasSum (fun ν ↦ ψ ν z • w ν) (uL z))
    {γ : Fin K → Z} (hG : (bifidelityGram uL γ).PosDef)
    {Γ : Set Z} {ε_train : ℝ} (hε : 0 ≤ ε_train)
    (hgreedy : IsGreedySequenceOn (uL '' Γ) (uL ∘ γ))
    (hdense : ∀ z : Z, ∃ z' ∈ Γ, ‖uL z - uL z'‖ ≤ ε_train) :
    bochnerL2Norm μ (bifidelityProjErr uL γ) ≤
      (Real.sqrt 2 * (3 / 2 : ℝ) ^ ((1 / β - 1) / 2) * S ^ (1 / β)) /
        ((K : ℝ) / 2 + 1) ^ ((1 / β - 1) / 2) + ε_train := by
  have hS_nn : 0 ≤ S := (tsum_nonneg fun ν ↦ Real.rpow_nonneg (norm_nonneg _) β).trans hS
  have hB_nn : 0 ≤ (Real.sqrt 2 * (3 / 2 : ℝ) ^ ((1 / β - 1) / 2) * S ^ (1 / β)) /
      ((K : ℝ) / 2 + 1) ^ ((1 / β - 1) / 2) + ε_train :=
    add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg (by norm_num) _)) (Real.rpow_nonneg hS_nn _))
      (Real.rpow_nonneg (by positivity) _)) hε
  exact bochnerL2Norm_le_of_forall_norm_le μ hB_nn fun z ↦
    norm_bifidelityProjErr_le_of_rpow_greedy_dense hψ hβ0 hβ1 hw_β hS huL hG hε hgreedy hdense z

/-- **Exact-manifold Bochner $L^2(\mu; H)$ greedy bi-fidelity projection bound** on a probability
space `(Z, μ)` under Stechkin $\ell^\beta$ mode decay (`0 < β < 1`). -/
theorem bochnerL2Norm_bifidelityProjErr_le_of_rpow_greedy [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {ψ : ι → Z → ℝ} {w : ι → H} {uL : Z → H}
    (hψ : ∀ ν z, |ψ ν z| ≤ 1) {β S : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hw_β : Summable fun ν ↦ ‖w ν‖ ^ β) (hS : (∑' ν, ‖w ν‖ ^ β) ≤ S)
    (huL : ∀ z, HasSum (fun ν ↦ ψ ν z • w ν) (uL z))
    {γ : Fin K → Z} (hG : (bifidelityGram uL γ).PosDef)
    (hgreedy : IsGreedySequenceOn (Set.range uL) (uL ∘ γ)) :
    bochnerL2Norm μ (bifidelityProjErr uL γ) ≤
      (Real.sqrt 2 * (3 / 2 : ℝ) ^ ((1 / β - 1) / 2) * S ^ (1 / β)) /
        ((K : ℝ) / 2 + 1) ^ ((1 / β - 1) / 2) := by
  have h := bochnerL2Norm_bifidelityProjErr_le_of_rpow_greedy_dense μ hψ hβ0 hβ1 hw_β hS huL hG
    (Γ := Set.univ) le_rfl (by simpa only [Set.image_univ] using hgreedy)
    fun z₀ ↦ ⟨z₀, Set.mem_univ z₀, by simp⟩
  simpa only [add_zero] using h

/-- **Combined end-to-end Bochner $L^2(\mu; H)$ bi-fidelity surrogate bound** on a probability
space `(Z, μ)` under Stechkin $\ell^\beta$ low-fidelity mode decay (`0 < β < 1`). -/
theorem bochnerL2Norm_sub_bifidelitySurrogate_le_of_rpow_greedy [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {ψ : ι → Z → ℝ} {w : ι → H} {uH uL : Z → H}
    (hψ : ∀ ν z, |ψ ν z| ≤ 1) {β S : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hw_β : Summable fun ν ↦ ‖w ν‖ ^ β) (hS : (∑' ν, ‖w ν‖ ^ β) ≤ S)
    (huL : ∀ z, HasSum (fun ν ↦ ψ ν z • w ν) (uL z))
    {γ : Fin K → Z} (hG : (bifidelityGram uL γ).PosDef)
    (huH_lp : MemLp uH 2 μ) (huL_lp : MemLp uL 2 μ)
    {M_node : ℝ} (hM : ∀ k : Fin K, ‖uH (γ k) - uL (γ k)‖ ≤ M_node)
    (hgreedy : IsGreedySequenceOn (Set.range uL) (uL ∘ γ)) :
    bochnerL2Norm μ (fun z ↦ uH z - bifidelitySurrogate uL uH γ z) ≤
      bochnerL2Norm μ (bifidelityModelDiff uH uL) +
        (Real.sqrt 2 * (3 / 2 : ℝ) ^ ((1 / β - 1) / 2) * S ^ (1 / β)) /
          ((K : ℝ) / 2 + 1) ^ ((1 / β - 1) / 2) +
        Real.sqrt ((K : ℝ) / bifidelityGramMinEig uL γ) * bochnerL2Norm μ uL * M_node := by
  refine (bochnerL2Norm_sub_bifidelitySurrogate_stability_le_of_memLp μ hG huH_lp huL_lp hM).trans
    ?_
  gcongr
  exact bochnerL2Norm_bifidelityProjErr_le_of_rpow_greedy μ hψ hβ0 hβ1 hw_β hS huL hG hgreedy

end BifidelityCorollaries

/-! ### 5. Concrete Infinite-Dimensional Non-Vacuity and $\beta = 1$ Sharpness Witnesses -/

section Witnesses

/-- Concrete infinite-dimensional Hilbert-space witness in `lp (fun _ : ℕ ↦ ℝ) 2` at `β = 1 / 2`
($q = 1 / \beta - 1 = 1$): exhibits geometric modes `w n = (1 / 4) ^ n • e_n` over
`Z = [-1, 1]^ℕ` satisfying `HasBoundedBasisExpansion`, `∑' n, ‖w n‖ ^ (1 / 2) = 2`, nontrivial
zero-width `1 ≤ kolmogorovWidth ℝ (Set.range u) 0`, and `O((K + 1)⁻¹)` decay
`kolmogorovWidth ℝ (Set.range u) K ≤ 4 / (K + 1)` for all `K : ℕ`. -/
private theorem kolmogorovWidth_lp_two_geometric_witness :
    ∃ (ψ : ℕ → {z : ℕ → ℝ // ∀ n : ℕ, z n ∈ Set.Icc (-1) 1} → ℝ)
      (w : ℕ → lp (fun _ : ℕ ↦ ℝ) 2)
      (u : {z : ℕ → ℝ // ∀ n : ℕ, z n ∈ Set.Icc (-1) 1} → lp (fun _ : ℕ ↦ ℝ) 2),
      HasBoundedBasisExpansion ψ w u ∧
      Summable (fun n : ℕ ↦ ‖w n‖ ^ (1 / 2 : ℝ)) ∧
      (∑' n : ℕ, ‖w n‖ ^ (1 / 2 : ℝ)) = 2 ∧
      1 ≤ Metric.kolmogorovWidth ℝ (Set.range u) 0 ∧
      ∀ K : ℕ, Metric.kolmogorovWidth ℝ (Set.range u) K ≤ 4 / ((K : ℝ) + 1) := by
  let Z := {z : ℕ → ℝ // ∀ n : ℕ, z n ∈ Set.Icc (-1) 1}
  let ψ : ℕ → Z → ℝ := fun n z ↦ z.1 n
  let w : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ ((1 / 4 : ℝ) ^ n) • lp.single 2 n (1 : ℝ)
  let u : Z → lp (fun _ : ℕ ↦ ℝ) 2 := fun z ↦ ∑' n : ℕ, ψ n z • w n
  have hψ : ∀ n z, |ψ n z| ≤ 1 := fun n z ↦ abs_le.mpr (z.2 n)
  have hw_norm : ∀ n : ℕ, ‖w n‖ = (1 / 4 : ℝ) ^ n := fun n ↦ by
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) n),
      lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one]
  have hw_half : ∀ n : ℕ, ‖w n‖ ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ n := fun n ↦ by
    rw [hw_norm n, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have h4 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4]
  have hw_β : Summable fun n : ℕ ↦ ‖w n‖ ^ (1 / 2 : ℝ) := by
    simp_rw [hw_half]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htsum_β : (∑' n : ℕ, ‖w n‖ ^ (1 / 2 : ℝ)) = 2 := by
    simp_rw [hw_half]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hw_sum : Summable fun n : ℕ ↦ ‖w n‖ :=
    summable_of_summable_rpow (fun _ ↦ norm_nonneg _) (by norm_num) (by norm_num) hw_β
  have hu_hasSum : ∀ z : Z, HasSum (fun n : ℕ ↦ ψ n z • w n) (u z) := fun z ↦
    (Summable.of_norm_bounded hw_sum fun n ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hψ n z)).hasSum
  have hexp : HasBoundedBasisExpansion ψ w u := ⟨hψ, hw_sum, hu_hasSum⟩
  have hd0 : 1 ≤ Metric.kolmogorovWidth ℝ (Set.range u) 0 := by
    have hbdd := isBounded_range_of_hasBoundedBasisExpansion_rpow hψ
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hw_β hu_hasSum
    rw [Metric.kolmogorovWidth_zero ℝ hbdd]
    let z₀ : Z := ⟨fun n ↦ if n = 0 then 1 else 0, fun n ↦ by dsimp only; split_ifs <;> norm_num⟩
    have huz₀ : u z₀ = w 0 := by
      dsimp [u, ψ, z₀]
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [hn]
    have hw0_norm : ‖u z₀‖ = 1 := by rw [huz₀, hw_norm 0, pow_zero]
    have hbdd_norm : BddAbove (norm '' Set.range u) := by
      simpa [Metric.worstApproxError_bot] using
        Metric.bddAbove_image_infDist_of_isBounded hbdd (⊥ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    exact hw0_norm.symm.le.trans (le_csSup hbdd_norm ⟨u z₀, ⟨z₀, rfl⟩, rfl⟩)
  refine ⟨ψ, w, u, hexp, hw_β, htsum_β, hd0, fun K ↦ ?_⟩
  have hwidth := kolmogorovWidth_range_le_of_rpow hψ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hw_β htsum_β.le hu_hasSum K
  have hconst : (2 : ℝ) ^ (1 / (1 / 2 : ℝ)) / ((K : ℝ) + 1) ^ (1 / (1 / 2 : ℝ) - 1) =
      4 / ((K : ℝ) + 1) := by
    rw [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    norm_num
  rwa [hconst] at hwidth

private lemma exists_sign_annihilator_step {N K : ℕ} (V : Submodule ℝ (Fin N → ℝ))
    (hV : Module.finrank ℝ V ≤ K) {η : Fin N → ℝ}
    (hη_le : ∀ i : Fin N, |η i| ≤ 1)
    (hη_orth : ∀ v ∈ V, ∑ i : Fin N, η i * v i = 0)
    (hcard_lt : (Finset.univ.filter fun i : Fin N ↦ |η i| = 1).card < N - K) :
    ∃ η' : Fin N → ℝ, (∀ i : Fin N, |η' i| ≤ 1) ∧
      (∀ v ∈ V, ∑ i : Fin N, η' i * v i = 0) ∧
      (Finset.univ.filter fun i : Fin N ↦ |η i| = 1).card <
        (Finset.univ.filter fun i : Fin N ↦ |η' i| = 1).card := by
  let S₁ : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ |η i| = 1
  let U : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ |η i| < 1
  have hpart : S₁ ∪ U = Finset.univ := by
    ext i
    simp only [S₁, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ (hη_le i).lt_or_eq.symm⟩
  have hdisj : Disjoint S₁ U := by
    rw [Finset.disjoint_filter]
    intro i _ h1 hlt
    linarith
  have hcard_sum : S₁.card + U.card = N := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hpart, Finset.card_fin] at h
    exact h.symm
  have hS₁_lt : S₁.card < N - K := hcard_lt
  have hU_gt : K < U.card := by omega
  let r := Module.finrank ℝ V
  let b := Module.finBasis ℝ V
  let T : (U → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun d j ↦ ∑ i : U, d i * (b j).1 i.1
      map_add' := fun d₁ d₂ ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c d ↦ by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    have hdom : Module.finrank ℝ (U → ℝ) = U.card := by simp
    have hcod : Module.finrank ℝ (LinearMap.range T) ≤ K :=
      (Submodule.finrank_le (LinearMap.range T)).trans (by simpa [r] using hV)
    omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨d, hd_ker, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let δ : Fin N → ℝ := fun i ↦ if hi : i ∈ U then d ⟨i, hi⟩ else 0
  have hδ_orth : ∀ v ∈ V, ∑ i : Fin N, δ i * v i = 0 := fun v hv ↦ by
    let vV : V := ⟨v, hv⟩
    have hv_eq : v = ∑ j : Fin r, (b.repr vV j) • (b j).1 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (b.sum_repr vV).symm
    have hsum_U : ∑ i : Fin N, δ i * v i = ∑ i : U, d i * v i.1 := by
      dsimp [δ]
      rw [← Finset.sum_subset (Finset.subset_univ U) fun i _ hi ↦ by simp [hi]]
      rw [← Finset.sum_attach U fun i ↦ (if hi : i ∈ U then d ⟨i, hi⟩ else 0) * v i]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    rw [hsum_U]
    have hTd : ∀ j : Fin r, ∑ i : U, d i * (b j).1 i.1 = 0 :=
      congrFun (LinearMap.mem_ker.mp hd_ker)
    calc ∑ i : U, d i * v i.1
          = ∑ i : U, d i * (∑ j : Fin r, b.repr vV j * (b j).1 i.1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            conv_lhs => rw [hv_eq]
            simp
      _ = ∑ j : Fin r, b.repr vV j * (∑ i : U, d i * (b j).1 i.1) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hTd j, mul_zero]
  let supp : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ δ i ≠ 0
  have hsupp_ne : supp.Nonempty := by
    have hex : ∃ u : U, d u ≠ 0 := Function.ne_iff.mp hd_ne
    obtain ⟨⟨i₀, hi₀⟩, hdi₀⟩ := hex
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simp [δ, hi₀, hdi₀]⟩⟩
  let stepLen : Fin N → ℝ := fun i ↦ if 0 < δ i then (1 - η i) / δ i else (1 + η i) / (-δ i)
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := supp.exists_min_image stepLen hsupp_ne
  set t : ℝ := stepLen i₀
  have hstep_pos : ∀ i ∈ supp, 0 < stepLen i := fun i hi ↦ by
    have hδi : δ i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hiU : i ∈ U := by by_contra hnot; simp [δ, hnot] at hδi
    have hlt1 : |η i| < 1 := (Finset.mem_filter.mp hiU).2
    have hbounds := abs_lt.mp hlt1
    dsimp [stepLen]
    split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · have hneg : 0 < -δ i := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hδi)
      exact div_pos (by linarith) hneg
  have ht_pos : 0 < t := hstep_pos i₀ hi₀_mem
  let η' : Fin N → ℝ := fun i ↦ η i + t * δ i
  have hη'_le : ∀ i : Fin N, |η' i| ≤ 1 := fun i ↦ by
    by_cases hδi : δ i = 0
    · simpa [η', hδi] using hη_le i
    · have hi_supp : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hδi⟩
      have hti : t ≤ stepLen i := hi₀_min i hi_supp
      have hiU : i ∈ U := by by_contra hnot; simp [δ, hnot] at hδi
      have hbounds := abs_lt.mp (Finset.mem_filter.mp hiU).2
      rw [abs_le]
      dsimp [η', stepLen] at hti ⊢
      split_ifs at hti with hpos
      · have hmul : t * δ i ≤ 1 - η i := (le_div_iff₀ hpos).mp hti
        have hnn : 0 ≤ t * δ i := mul_nonneg ht_pos.le hpos.le
        exact ⟨by linarith, by linarith⟩
      · have hneg : 0 < -δ i := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hδi)
        have hmul : t * (-δ i) ≤ 1 + η i := (le_div_iff₀ hneg).mp hti
        have hnp : t * δ i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le (not_lt.mp hpos)
        exact ⟨by linarith, by linarith⟩
  have hη'_orth : ∀ v ∈ V, ∑ i : Fin N, η' i * v i = 0 := fun v hv ↦ by
    have hsplit : (∑ i : Fin N, η' i * v i) =
        (∑ i : Fin N, η i * v i) + t * ∑ i : Fin N, δ i * v i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [η']; ring
    rw [hsplit, hη_orth v hv, hδ_orth v hv, mul_zero, add_zero]
  have hi₀_sat : |η' i₀| = 1 := by
    have hδi₀ : δ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    dsimp [η', t, stepLen]
    split_ifs with hpos
    · rw [div_mul_cancel₀ _ hpos.ne', add_sub_cancel, abs_one]
    · have hneg_ne : -δ i₀ ≠ 0 := neg_ne_zero.mpr hδi₀
      have hval : η i₀ + (1 + η i₀) / -δ i₀ * δ i₀ = -1 := by
        field_simp [hδi₀, hneg_ne]
        ring
      rw [hval, abs_neg, abs_one]
  have hi₀_not_S₁ : i₀ ∉ S₁ := by
    have hδi₀ : δ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀U : i₀ ∈ U := by by_contra hnot; simp [δ, hnot] at hδi₀
    exact Finset.disjoint_right.mp hdisj hi₀U
  have hsub : Insert.insert i₀ S₁ ⊆ Finset.univ.filter fun i : Fin N ↦ |η' i| = 1 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi₀_sat⟩
    · have hi_not_U : i ∉ U := Finset.disjoint_left.mp hdisj hiS
      have hδ0 : δ i = 0 := by simp [δ, hi_not_U]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
        simpa [η', hδ0] using (Finset.mem_filter.mp hiS).2⟩
  refine ⟨η', hη'_le, hη'_orth, ?_⟩
  change S₁.card < (Finset.univ.filter fun i : Fin N ↦ |η' i| = 1).card
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hi₀_not_S₁] at hcard_le
  omega

private lemma exists_sign_annihilator {N K : ℕ} (V : Submodule ℝ (Fin N → ℝ))
    (hV : Module.finrank ℝ V ≤ K) :
    ∀ c : ℕ, c ≤ N - K → ∃ η : Fin N → ℝ, (∀ i : Fin N, |η i| ≤ 1) ∧
      (∀ v ∈ V, ∑ i : Fin N, η i * v i = 0) ∧
      c ≤ (Finset.univ.filter fun i : Fin N ↦ |η i| = 1).card
  | 0, _ => ⟨0, fun _ ↦ by simp, fun _ _ ↦ by simp, Nat.zero_le _⟩
  | c + 1, hc => by
      obtain ⟨η, hη_le, hη_orth, hcard⟩ :=
        exists_sign_annihilator V hV c (Nat.le_of_succ_le hc)
      by_cases hlt : (Finset.univ.filter fun i : Fin N ↦ |η i| = 1).card < N - K
      · obtain ⟨η', hη'_le, hη'_orth, hlt'⟩ :=
          exists_sign_annihilator_step V hV hη_le hη_orth hlt
        exact ⟨η', hη'_le, hη'_orth, by omega⟩
      · exact ⟨η, hη_le, hη_orth, by omega⟩

/-- **Endpoint $\beta = 1$ sharpness in $\ell^1(\mathbb{N})$**: for every `K : ℕ`, there exists a
bounded-basis expansion `(ψ, w, u)` in `lp (fun _ : ℕ ↦ ℝ) 1` over `Z = [-1, 1]^ℕ` with unit
$\ell^1$ mode sum `∑' n : ℕ, ‖w n‖ ^ 1 = 1` whose Kolmogorov $K$-width satisfies
`1 / 2 ≤ Metric.kolmogorovWidth ℝ (Set.range u) K`, showing that `β < 1` cannot be relaxed to
`β = 1` for uniform algebraic decay in `K`. -/
theorem kolmogorovWidth_lp_one_beta_one_sharpness (K : ℕ) :
    ∃ (ψ : ℕ → {z : ℕ → ℝ // ∀ n : ℕ, z n ∈ Set.Icc (-1) 1} → ℝ)
      (w : ℕ → lp (fun _ : ℕ ↦ ℝ) 1)
      (u : {z : ℕ → ℝ // ∀ n : ℕ, z n ∈ Set.Icc (-1) 1} → lp (fun _ : ℕ ↦ ℝ) 1),
      HasBoundedBasisExpansion ψ w u ∧
      (∑' n : ℕ, ‖w n‖ ^ (1 : ℝ)) = 1 ∧
      1 / 2 ≤ Metric.kolmogorovWidth ℝ (Set.range u) K := by
  let N : ℕ := 2 * (K + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let Z := {z : ℕ → ℝ // ∀ n : ℕ, z n ∈ Set.Icc (-1) 1}
  let ψ : ℕ → Z → ℝ := fun n z ↦ z.1 n
  let w : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 :=
    fun n ↦ if n < N then (1 / (N : ℝ)) • lp.single 1 n (1 : ℝ) else 0
  let u : Z → lp (fun _ : ℕ ↦ ℝ) 1 := fun z ↦ ∑ n ∈ Finset.range N, ψ n z • w n
  have hψ : ∀ n z, |ψ n z| ≤ 1 := fun n z ↦ abs_le.mpr (z.2 n)
  have hw_norm : ∀ n : ℕ, ‖w n‖ = if n < N then 1 / (N : ℝ) else 0 := fun n ↦ by
    dsimp [w]
    split_ifs with hn
    · rw [norm_smul, Real.norm_of_nonneg (by positivity),
        lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_one, mul_one]
    · exact norm_zero
  have hw_supp : ∀ n ∉ Finset.range N, w n = 0 := fun n hn ↦ by
    have hge : ¬ n < N := by simpa [Finset.mem_range] using hn
    simp [w, hge]
  have hw_sum : Summable fun n : ℕ ↦ ‖w n‖ :=
    summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ by simp [hw_supp n hn]
  have hu_hasSum : ∀ z : Z, HasSum (fun n : ℕ ↦ ψ n z • w n) (u z) := fun z ↦
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [hw_supp n hn]
  have hexp : HasBoundedBasisExpansion ψ w u := ⟨hψ, hw_sum, hu_hasSum⟩
  have htsum_one : (∑' n : ℕ, ‖w n‖ ^ (1 : ℝ)) = 1 := by
    simp only [Real.rpow_one]
    have htsum_eq : (∑' n : ℕ, ‖w n‖) = ∑ n ∈ Finset.range N, ‖w n‖ :=
      (hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [hw_supp n hn]).tsum_eq
    rw [htsum_eq]
    calc ∑ n ∈ Finset.range N, ‖w n‖
          = ∑ _n ∈ Finset.range N, (1 / (N : ℝ)) :=
            Finset.sum_congr rfl fun n hn ↦ by simp [hw_norm, Finset.mem_range.mp hn]
      _ = 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hN_pos.ne']
  have hbdd : Bornology.IsBounded (Set.range u) :=
    isBounded_range_of_hasBoundedBasisExpansion_rpow hψ zero_lt_one le_rfl
      (by simpa only [Real.rpow_one] using hw_sum) hu_hasSum
  refine ⟨ψ, w, u, hexp, htsum_one, (Metric.le_kolmogorovWidth_iff hbdd).mpr fun V hV_rank ↦ ?_⟩
  have hV_fin : FiniteDimensional ℝ V :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hV_rank (Cardinal.natCast_lt_aleph0 (n := K)))
  have hV_finrank : Module.finrank ℝ V ≤ K := by
    rw [← Module.finrank_eq_rank] at hV_rank
    exact_mod_cast hV_rank
  let proj : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun x i ↦ x i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmap_finrank : Module.finrank ℝ (V.map proj) ≤ K :=
    (Submodule.finrank_map_le proj V).trans hV_finrank
  obtain ⟨η, hη_le, hη_orth, hcard⟩ :=
    exists_sign_annihilator (V.map proj) hmap_finrank (N - K) le_rfl
  let z_star : Z :=
    ⟨fun n ↦ if hn : n < N then (if 0 ≤ η ⟨n, hn⟩ then 1 else -1) else 0,
      fun n ↦ by
        dsimp only
        split_ifs <;> norm_num⟩
  have huz_coord : ∀ i : Fin N, (u z_star) i.1 =
      (1 / (N : ℝ)) * (if 0 ≤ η i then 1 else -1) := fun i ↦ by
    have hsum_coord : (u z_star) i.1 = ∑ n ∈ Finset.range N, (ψ n z_star • w n) i.1 := by
      dsimp [u]
      let eval_i : lp (fun _ : ℕ ↦ ℝ) 1 →+ ℝ :=
        { toFun := fun x ↦ x i.1
          map_add' := fun _ _ ↦ rfl
          map_zero' := rfl }
      exact map_sum eval_i (fun n ↦ ψ n z_star • w n) (Finset.range N)
    have hwi : w i.1 = (1 / (N : ℝ)) • lp.single 1 i.1 (1 : ℝ) := by simp [w, i.isLt]
    rw [hsum_coord, Finset.sum_eq_single i.1]
    · rw [hwi]
      simp only [ψ, z_star, i.isLt, dite_true, lp.coeFn_smul, Pi.smul_apply,
        lp.single_apply_self, smul_eq_mul, mul_one]
      ring
    · intro n hn hni
      have hn_lt : n < N := Finset.mem_range.mp hn
      simp [w, hn_lt, lp.single_apply, Ne.symm hni]
    · intro hi; exact absurd (Finset.mem_range.mpr i.isLt) hi
  have hsum_abs_η : (N - K : ℝ) ≤ ∑ i : Fin N, |η i| := by
    have hcard_real : ((N - K : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun i : Fin N ↦ |η i| = 1).card : ℝ) := by exact_mod_cast hcard
    have hsub_eq : ((N - K : ℕ) : ℝ) = (N : ℝ) - (K : ℝ) := Nat.cast_sub (by omega : K ≤ N)
    calc (N : ℝ) - (K : ℝ)
          = ((N - K : ℕ) : ℝ) := hsub_eq.symm
      _ ≤ ((Finset.univ.filter fun i : Fin N ↦ |η i| = 1).card : ℝ) := hcard_real
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ |η i| = 1), |η i| := by
            rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2,
              Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i : Fin N, |η i| :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ abs_nonneg (η i)
  have hinf_ge : 1 / 2 ≤ Metric.infDist (u z_star) (V : Set (lp (fun _ : ℕ ↦ ℝ) 1)) := by
    have : Nonempty V := ⟨⟨0, V.zero_mem⟩⟩
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun v ↦ ?_
    rw [dist_eq_norm]
    have hnorm_lp1 :=
      lp.norm_eq_tsum_rpow (p := 1) (by norm_num) (u z_star - (v : lp (fun _ : ℕ ↦ ℝ) 1))
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] at hnorm_lp1
    have hsum_le_norm : ∑ i : Fin N, |(u z_star) i.1 - (v : lp (fun _ : ℕ ↦ ℝ) 1) i.1| ≤
        ‖u z_star - (v : lp (fun _ : ℕ ↦ ℝ) 1)‖ := by
      rw [hnorm_lp1]
      have hsumm : Summable fun n : ℕ ↦ ‖(u z_star - (v : lp (fun _ : ℕ ↦ ℝ) 1)) n‖ := by
        simpa using (lp.memℓp (u z_star - (v : lp (fun _ : ℕ ↦ ℝ) 1))).summable (by norm_num)
      have hfin_eq : (∑ i : Fin N, |(u z_star) i.1 - (v : lp (fun _ : ℕ ↦ ℝ) 1) i.1|) =
          ∑ n ∈ Finset.range N, ‖(u z_star - (v : lp (fun _ : ℕ ↦ ℝ) 1)) n‖ := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun n ↦ ‖(u z_star - (v : lp (fun _ : ℕ ↦ ℝ) 1)) n‖) N]
        exact Finset.sum_congr rfl fun i _ ↦ Real.norm_eq_abs _
      rw [hfin_eq]
      exact hsumm.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _
    have horth_v : ∑ i : Fin N, η i * (v : lp (fun _ : ℕ ↦ ℝ) 1) i.1 = 0 :=
      hη_orth (proj v.1) ⟨v.1, v.2, rfl⟩
    have hpair_u : ∑ i : Fin N, η i * (u z_star) i.1 =
        (1 / (N : ℝ)) * ∑ i : Fin N, |η i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [huz_coord i]
      split_ifs with hnn
      · rw [abs_of_nonneg hnn]; ring
      · rw [abs_of_neg (not_le.mp hnn)]; ring
    have hhalf_le : (1 / 2 : ℝ) ≤ (1 / (N : ℝ)) * ((N : ℝ) - (K : ℝ)) := by
      have hN_eq : (N : ℝ) = 2 * ((K : ℝ) + 1) := by dsimp [N]; push_cast; ring
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) hN_pos, hN_eq]
      linarith
    calc (1 / 2 : ℝ)
          ≤ (1 / (N : ℝ)) * ((N : ℝ) - (K : ℝ)) := hhalf_le
      _ ≤ (1 / (N : ℝ)) * ∑ i : Fin N, |η i| :=
            mul_le_mul_of_nonneg_left hsum_abs_η (by positivity)
      _ = ∑ i : Fin N, η i * ((u z_star) i.1 - (v : lp (fun _ : ℕ ↦ ℝ) 1) i.1) := by
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib, hpair_u, horth_v, sub_zero]
      _ ≤ ∑ i : Fin N, |η i * ((u z_star) i.1 - (v : lp (fun _ : ℕ ↦ ℝ) 1) i.1)| :=
            Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ ≤ ∑ i : Fin N, |(u z_star) i.1 - (v : lp (fun _ : ℕ ↦ ℝ) 1) i.1| :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) (hη_le i)
      _ ≤ ‖u z_star - (v : lp (fun _ : ℕ ↦ ℝ) 1)‖ := hsum_le_norm
  exact hinf_ge.trans (Metric.infDist_le_worstApproxError
    (Metric.bddAbove_image_infDist_of_isBounded hbdd V) ⟨z_star, rfl⟩)

/-- **Exact $K$-width of the $\ell^1$-normalized hypercube in `EuclideanSpace ℝ (Fin (K + 1))`**:
with `w k = (1 / (K + 1)) • e_k` (`∑ k, ‖w k‖ ^ 1 = 1`), the parametric map
`u z = ∑ k, z k • w k` over `[-1, 1]^(K + 1)` has exact Kolmogorov $K$-width `1 / (K + 1)`. -/
theorem kolmogorovWidth_euclidean_hypercube_fin (K : ℕ) :
    (∑ k : Fin (K + 1),
        ‖((1 / ((K : ℝ) + 1)) • EuclideanSpace.single k (1 : ℝ) :
          EuclideanSpace ℝ (Fin (K + 1)))‖) = 1 ∧
      Metric.kolmogorovWidth ℝ
        (Set.range fun z : {z : Fin (K + 1) → ℝ // ∀ k, z k ∈ Set.Icc (-1) 1} ↦
          ∑ k : Fin (K + 1), z.1 k • ((1 / ((K : ℝ) + 1)) • EuclideanSpace.single k (1 : ℝ) :
            EuclideanSpace ℝ (Fin (K + 1)))) K =
        1 / ((K : ℝ) + 1) := by
  let E := EuclideanSpace ℝ (Fin (K + 1))
  let Z := {z : Fin (K + 1) → ℝ // ∀ k, z k ∈ Set.Icc (-1) 1}
  let w : Fin (K + 1) → E := fun k ↦ (1 / ((K : ℝ) + 1)) • EuclideanSpace.single k 1
  let u : Z → E := fun z ↦ ∑ k : Fin (K + 1), z.1 k • w k
  change (∑ k : Fin (K + 1), ‖w k‖) = 1 ∧ Metric.kolmogorovWidth ℝ (Set.range u) K =
    1 / ((K : ℝ) + 1)
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hw_norm : ∀ k : Fin (K + 1), ‖w k‖ = 1 / ((K : ℝ) + 1) := fun k ↦ by
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
  have hsum_w : (∑ k : Fin (K + 1), ‖w k‖) = 1 := by
    simp_rw [hw_norm]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast
    field_simp [hK1_pos.ne']
  have heval_sum : ∀ (s : Finset (Fin (K + 1))) (f : Fin (K + 1) → E) (k : Fin (K + 1)),
      (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := fun s f k ↦ by
    let eval_k : E →+ ℝ :=
      { toFun := fun x ↦ x k
        map_add' := fun _ _ ↦ rfl
        map_zero' := rfl }
    exact map_sum eval_k f s
  have hu_coord : ∀ (z : Z) (k : Fin (K + 1)), u z k = z.1 k / ((K : ℝ) + 1) := fun z k ↦ by
    change (∑ j : Fin (K + 1), z.1 j • w j) k = z.1 k / ((K : ℝ) + 1)
    rw [heval_sum Finset.univ (fun j ↦ z.1 j • w j) k, Finset.sum_eq_single k]
    · rw [PiLp.smul_apply]
      have hwk : w k k = 1 / ((K : ℝ) + 1) := by
        dsimp only [w]
        rw [PiLp.smul_apply]
        simp
      rw [hwk, smul_eq_mul]
      ring
    · intro j _ hjk
      rw [PiLp.smul_apply]
      have hwjk : w j k = 0 := by
        dsimp only [w]
        rw [PiLp.smul_apply]
        simp [Ne.symm hjk]
      simp [hwjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hbdd : Bornology.IsBounded (Set.range u) := by
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset ?_
    rintro _ ⟨z, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    calc ‖u z‖
          ≤ ∑ k : Fin (K + 1), ‖z.1 k • w k‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin (K + 1), ‖w k‖ := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr (z.2 k))
      _ = 1 := hsum_w
  refine ⟨hsum_w, le_antisymm ?_ ?_⟩
  · let S_fin : Finset E :=
      (Finset.univ.erase 0).image fun k : Fin (K + 1) ↦ EuclideanSpace.single k (1 : ℝ)
    let V₀ : Submodule ℝ E := Submodule.span ℝ (S_fin : Set E)
    have hV₀_rank : Module.rank ℝ V₀ ≤ K := by
      calc Module.rank ℝ V₀
            ≤ (S_fin.card : Cardinal) := rank_span_finset_le S_fin
        _ ≤ ((Finset.univ.erase (0 : Fin (K + 1))).card : Cardinal) := by
              exact_mod_cast Finset.card_image_le
        _ = (K : Cardinal) := by simp
    refine Metric.kolmogorovWidth_le_of_forall_infDist_le hV₀_rank (by positivity) ?_
    rintro _ ⟨z, rfl⟩
    let v_z : E :=
      ∑ k ∈ Finset.univ.erase (0 : Fin (K + 1)),
        (z.1 k / ((K : ℝ) + 1)) • EuclideanSpace.single k (1 : ℝ)
    have hv_mem : v_z ∈ V₀ :=
      Submodule.sum_mem V₀ fun k hk ↦ Submodule.smul_mem V₀ _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk)))
    have hdiff : u z - v_z = (z.1 0 / ((K : ℝ) + 1)) • EuclideanSpace.single 0 (1 : ℝ) := by
      ext k
      rw [PiLp.sub_apply, hu_coord z k, heval_sum (Finset.univ.erase 0)
        (fun j ↦ (z.1 j / ((K : ℝ) + 1)) • EuclideanSpace.single j (1 : ℝ)) k]
      by_cases hk0 : k = 0
      · subst hk0
        have hsum0 : ∑ j ∈ Finset.univ.erase (0 : Fin (K + 1)),
            ((z.1 j / ((K : ℝ) + 1)) • EuclideanSpace.single j (1 : ℝ) : E) 0 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
        rw [hsum0, sub_zero]
        simp
      · rw [Finset.sum_eq_single k]
        · simp [hk0]
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro hk_er
          exact absurd (Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩) hk_er
    calc Metric.infDist (u z) (V₀ : Set E)
          ≤ dist (u z) v_z := Metric.infDist_le_dist_of_mem hv_mem
      _ = ‖u z - v_z‖ := dist_eq_norm _ _
      _ = |z.1 0| / ((K : ℝ) + 1) := by
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hK1_pos,
              PiLp.norm_single, norm_one, mul_one]
      _ ≤ 1 / ((K : ℝ) + 1) := by
            gcongr
            exact abs_le.mpr (z.2 0)
  · refine (Metric.le_kolmogorovWidth_iff hbdd).mpr fun V hV_rank ↦ ?_
    have hV_finrank : Module.finrank ℝ V ≤ K := by
      rw [← Module.finrank_eq_rank] at hV_rank
      exact_mod_cast hV_rank
    have horth_pos : 0 < Module.finrank ℝ Vᗮ := by
      have hsum := V.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin] at hsum
      omega
    have horth_ne : Vᗮ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at horth_pos
      exact lt_irrefl 0 horth_pos
    obtain ⟨ξ, hξ_mem, hξ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
    let η : E := (‖ξ‖⁻¹) • ξ
    have hη_mem : η ∈ Vᗮ := Submodule.smul_mem Vᗮ _ hξ_mem
    have hη_norm : ‖η‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ_pos.ne']
    let z_η : Z :=
      ⟨fun k ↦ if 0 ≤ η k then 1 else -1, fun k ↦ by dsimp only; split_ifs <;> norm_num⟩
    have hinner_ge : 1 / ((K : ℝ) + 1) ≤ ⟪u z_η, η⟫_ℝ := by
      have hsq_sum : ∑ k : Fin (K + 1), (η k) ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hη_norm, one_pow]
      have habs_ge : (1 : ℝ) ≤ ∑ k : Fin (K + 1), |η k| := by
        rw [← hsq_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk_le : |η k| ≤ 1 := by
          calc |η k| = ‖η k‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖η‖ := PiLp.norm_apply_le η k
            _ = 1 := hη_norm
        rw [← sq_abs]
        nlinarith [abs_nonneg (η k)]
      have hinner_eq : ⟪u z_η, η⟫_ℝ =
          (1 / ((K : ℝ) + 1)) * ∑ k : Fin (K + 1), |η k| := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hu_coord z_η k]
        dsimp [z_η]
        split_ifs with hnn
        · rw [abs_of_nonneg hnn]; simp [div_eq_mul_inv, mul_comm]
        · rw [abs_of_neg (not_le.mp hnn)]; simp [div_eq_mul_inv]; ring
      rw [hinner_eq]
      simpa using mul_le_mul_of_nonneg_left habs_ge (by positivity)
    have hle_inf : 1 / ((K : ℝ) + 1) ≤ Metric.infDist (u z_η) (V : Set E) := by
      have : Nonempty V := ⟨⟨0, V.zero_mem⟩⟩
      rw [Metric.infDist_eq_iInf]
      refine le_ciInf fun v ↦ ?_
      rw [dist_eq_norm]
      have horth_v : ⟪(v : E), η⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' V η).mp hη_mem v.1 v.2
      calc 1 / ((K : ℝ) + 1)
            ≤ ⟪u z_η, η⟫_ℝ := hinner_ge
        _ = ⟪u z_η - (v : E), η⟫_ℝ := by rw [inner_sub_left, horth_v, sub_zero]
        _ ≤ ‖u z_η - (v : E)‖ * ‖η‖ := real_inner_le_norm _ _
        _ = ‖u z_η - (v : E)‖ := by rw [hη_norm, mul_one]
    exact hle_inf.trans (Metric.infDist_le_worstApproxError
      (Metric.bddAbove_image_infDist_of_isBounded hbdd V) ⟨z_η, rfl⟩)

end Witnesses
end PaperLib.ReducedOrder
