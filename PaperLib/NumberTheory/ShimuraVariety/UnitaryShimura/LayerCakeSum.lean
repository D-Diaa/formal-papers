/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuasiCanonicalModuli

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Abel and Layer-Cake Summation for Kudla–Rapoport Serre–Tate Jet Multiplicities

Develops the finite integer floor-quotient layer-cake (Abel) summation theory for prime-power
Chebyshev weights (G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*,
6th ed., Oxford University Press, 2008, Sections 22.1–22.2) and proves the exact finite-place
Kudla–Rapoport jet summation identity (`krUniformFiniteJet_eq_krLayerCakeSum`) for Bruinier, Howard,
  Kudla, Rapoport,
and Yang (*Modularity of Generating Series of Divisors on Unitary Shimura Varieties*, *Astérisque*
**421**, 2020, Theorem B and Theorem 7.2.1):

1. **Integer Floor-Quotient Layer-Cake Counting**: proves the symmetric positive floor-quotient
   inversion `q ≤ N / k ↔ k ≤ N / q`, identifies the filtered level set
   `{k ∈ Icc (v + 1) N | q ≤ N / k}` with `Icc (v + 1) (N / q)` for `1 ≤ q`, and evaluates its
   cardinality to the truncated integer difference `N / q - v`.
2. **Prime-Power Chebyshev Truncations and Half-Cutoff Stabilization**: defines the general
   prime-power Chebyshev functional `primePowTruncatedSum` and floor-quotient multiplicity sum
   `primePowQuotientJetSum`, proves ambient-box invariance `primePowTruncatedSum_eq_ambient`,
   proves half-cutoff stabilization `primePowQuotientJetSum_half_cutoff` for `1 ≤ v`, and derives
   both the unrestricted and half-cutoff Abel summation identities.
3. **Kudla–Rapoport Quadratic Density Bounds and `krUniformFiniteJet_eq_krLayerCakeSum`**:
  establishes
   `0 ≤ krQuadDensity D hD p i ≤ 2 * log p` for `1 ≤ p`, proves `krUniformFiniteJet_half_cutoff`
   and `krLayerCakeSum_eq_half_cutoff` under `1 ≤ ν σ` on `cmInflatedSubgroup ιK`, and combines
   them to prove `krUniformFiniteJet_eq_krLayerCakeSum` matching `main_theorem`.
4. **Closed Ground Realization and Cutoff Sharpness over `ℚ(√-3)`**: proves low-order vanishing for
   `K_ord ≤ 1`, establishes strict positivity `log 3 ≤ krLayerCakeSum` at `K_ord = 6` over
   `_root_.UnitaryShimura.QuadNeg3`, and proves `quadNeg3_half_cutoff_false_at_zero` showing that
   half-cutoff stabilization fails when `1 ≤ ν σ` is omitted (`ν = 0`, `K_ord = 3`).

## Main declarations

* `LayerCakeSum.primePowTruncatedSum`,
  `LayerCakeSum.primePowQuotientJetSum`.
* `LayerCakeSum.filter_Icc_le_div_eq_Icc`,
  `LayerCakeSum.card_filter_Icc_le_div`,
  `LayerCakeSum.primePowTruncatedSum_eq_ambient`,
  `LayerCakeSum.primePowQuotientJetSum_half_cutoff`,
  `LayerCakeSum.primePowQuotientJetSum_eq_sum_truncated`.
* `LayerCakeSum.krQuadDensity_nonneg`,
  `LayerCakeSum.krQuadDensity_le_two_mul_log`,
  `LayerCakeSum.krUniformFiniteJet_half_cutoff`,
  `LayerCakeSum.krLayerCakeSum_eq_half_cutoff`,
  `LayerCakeSum.krUniformFiniteJet_eq_krLayerCakeSum`.
* `LayerCakeSum.krLayerCakeSum_eq_zero_of_le_one`,
  `LayerCakeSum.quadNeg3_layerCake_pos`,
  `LayerCakeSum.quadNeg3_half_cutoff_false_at_zero`.
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Complex Finset IsDedekindDomain NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LocalSplitWhittaker
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuasiCanonicalModuli
open scoped BigOperators NumberField Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LayerCakeSum

/-! ### 0. Truncated Prime-Power Chebyshev Difference and Layer-Cake Summation -/

/-- Truncated prime-power Chebyshev difference sum `∑_{p^i ≤ M} krQuadDensity D hD p i`. -/
@[expose] noncomputable def krChebyshevDiff (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (M : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime,
    ∑ i ∈ Finset.Icc 1 M,
      if p ^ i ≤ M then krQuadDensity D hD p i else 0

/-- Layer-cake / Abel summation form of `krUniformFiniteJet` at full cutoff `K_ord`. -/
@[expose] noncomputable def krLayerCakeSum.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  ((cmSet ιK).card : ℝ)⁻¹ *
    ∑ τ ∈ cmSet ιK,
      ∑ k ∈ Finset.Icc (ν τ + 1) K_ord,
        krChebyshevDiff D hD (K_ord / k)

/-! ### 1. Exact Integer Floor-Quotient Layer-Cake Counting -/

section FloorQuotientCounting

private theorem le_div_iff_le_div_of_pos {N q k : ℕ} (hq : 0 < q) (hk : 0 < k) :
    q ≤ N / k ↔ k ≤ N / q := by
  rw [Nat.le_div_iff_mul_le hk, Nat.le_div_iff_mul_le hq, mul_comm]

/-- For every `1 ≤ q`, the upper level set of `k ↦ N / k` at threshold `q` inside
`Finset.Icc (v + 1) N` coincides with the contiguous interval `Finset.Icc (v + 1) (N / q)`. -/
theorem filter_Icc_le_div_eq_Icc (N q v : ℕ) (hq : 1 ≤ q) :
    (Finset.Icc (v + 1) N).filter (fun k ↦ q ≤ N / k) = Finset.Icc (v + 1) (N / q) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hq_pos : 0 < q := by omega
  constructor
  · rintro ⟨⟨hvk, _⟩, hdiv⟩
    have hk_pos : 0 < k := by omega
    exact ⟨hvk, (le_div_iff_le_div_of_pos hq_pos hk_pos).mp hdiv⟩
  · rintro ⟨hvk, hk_le⟩
    have hk_pos : 0 < k := by omega
    have hdiv_le : N / q ≤ N := Nat.div_le_self N q
    exact ⟨⟨hvk, hk_le.trans hdiv_le⟩, (le_div_iff_le_div_of_pos hq_pos hk_pos).mpr hk_le⟩

/-- **Integer Floor-Quotient Layer-Cake Cardinality Identity**: for `1 ≤ q`, the number of integers
`k ∈ [v + 1, N]` satisfying `q ≤ N / k` equals the truncated difference `N / q - v`. -/
theorem card_filter_Icc_le_div (N q v : ℕ) (hq : 1 ≤ q) :
    ((Finset.Icc (v + 1) N).filter (fun k ↦ q ≤ N / k)).card = N / q - v := by
  rw [filter_Icc_le_div_eq_Icc N q v hq, Nat.card_Icc]
  omega

/-- Weighted real indicator sum of `q ≤ N / k` across `k ∈ Finset.Icc (v + 1) N` for `1 ≤ q`. -/
theorem sum_ite_le_div_Icc (N q v : ℕ) (hq : 1 ≤ q) (c : ℝ) :
    (∑ k ∈ Finset.Icc (v + 1) N, if q ≤ N / k then c else 0) =
      c * (((N / q - v : ℕ)) : ℝ) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_filter_Icc_le_div N q v hq, mul_comm]

end FloorQuotientCounting

/-! ### 2. Prime-Power Chebyshev Truncations and Half-Cutoff Abel Summation -/

section PrimePowAbelSummation

/-- Truncated prime-power Chebyshev sum `∑_{p^i ≤ M} w p i` attached to an arbitrary prime-power
weight `w : ℕ → ℕ → ℝ` at cutoff `M : ℕ`. -/
@[expose] noncomputable def primePowTruncatedSum (w : ℕ → ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime,
    ∑ i ∈ Finset.Icc 1 M,
      if p ^ i ≤ M then w p i else 0

/-- Definitional unfolding of `primePowTruncatedSum`. -/
theorem primePowTruncatedSum_def (w : ℕ → ℕ → ℝ) (M : ℕ) :
    primePowTruncatedSum w M =
      ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 M,
          if p ^ i ≤ M then w p i else 0 := by
  rw [primePowTruncatedSum]

/-- Evaluation of `primePowTruncatedSum` at `M = 0`. -/
@[scoped simp]
theorem primePowTruncatedSum_zero (w : ℕ → ℕ → ℝ) :
    primePowTruncatedSum w 0 = 0 := by
  rw [primePowTruncatedSum_def]
  have hemp : (Finset.range 1).filter Nat.Prime = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    intro hp
    have hp0 : p = 0 := by omega
    rw [hp0]
    exact Nat.not_prime_zero
  rw [hemp, Finset.sum_empty]

/-- Evaluation of `primePowTruncatedSum` at `M = 1`. -/
@[scoped simp]
theorem primePowTruncatedSum_one (w : ℕ → ℕ → ℝ) :
    primePowTruncatedSum w 1 = 0 := by
  rw [primePowTruncatedSum_def]
  have hemp : (Finset.range 2).filter Nat.Prime = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    intro hp
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · exact Nat.not_prime_zero
    · exact Nat.not_prime_one
  rw [hemp, Finset.sum_empty]

private theorem exp_lt_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) : i < p ^ i :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le i)

/-- **Ambient-Box Stabilization of `primePowTruncatedSum`**: for every `M ≤ N`, extending both the
prime range to `N` and the exponent range to `Finset.Icc 1 N` leaves `primePowTruncatedSum w M`
unchanged because every prime power `p ^ i ≤ M` already satisfies `p ≤ M` and `i ≤ M`. -/
theorem primePowTruncatedSum_eq_ambient (w : ℕ → ℕ → ℝ) {M N : ℕ} (hMN : M ≤ N) :
    primePowTruncatedSum w M =
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 N,
          if p ^ i ≤ M then w p i else 0 := by
  rw [primePowTruncatedSum_def]
  have hinner : ∀ p ∈ (Finset.range (M + 1)).filter Nat.Prime,
      (∑ i ∈ Finset.Icc 1 M, if p ^ i ≤ M then w p i else 0) =
        ∑ i ∈ Finset.Icc 1 N, if p ^ i ≤ M then w p i else 0 := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hMN) ?_
    intro i hiN hiM
    simp only [Finset.mem_Icc] at hiN hiM
    have hMi : M < i := by omega
    have hpow : M < p ^ i := hMi.trans (exp_lt_prime_pow hp_prime i)
    exact ite_eq_right (not_le.mpr hpow)
  rw [Finset.sum_congr rfl hinner]
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  · intro p hpN hpM
    simp only [Finset.mem_filter, Finset.mem_range] at hpN hpM
    have hMp : M < p := by
      by_contra hle
      exact hpM ⟨by omega, hpN.2⟩
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hp_le : p ≤ p ^ i := Nat.le_self_pow (by omega : i ≠ 0) p
    exact ite_eq_right (not_le.mpr (hMp.trans_le hp_le))

/-- Nonnegativity of `primePowTruncatedSum w M` when `w p i ≥ 0` on prime powers. -/
theorem primePowTruncatedSum_nonneg {w : ℕ → ℕ → ℝ} (M : ℕ)
    (hw : ∀ {p i : ℕ}, p.Prime → 1 ≤ i → 0 ≤ w p i) :
    0 ≤ primePowTruncatedSum w M := by
  rw [primePowTruncatedSum_def]
  refine Finset.sum_nonneg fun p hp ↦ Finset.sum_nonneg fun i hi ↦ ?_
  by_cases hle : p ^ i ≤ M
  · rw [ite_eq_left hle]
    exact hw (Finset.mem_filter.mp hp).2 (Finset.mem_Icc.mp hi).1
  · rw [ite_eq_right hle]

/-- Monotonicity of `primePowTruncatedSum w` in the cutoff `M` for nonnegative weights `w`. -/
theorem primePowTruncatedSum_mono {w : ℕ → ℕ → ℝ} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (hw : ∀ {p i : ℕ}, p.Prime → 1 ≤ i → 0 ≤ w p i) :
    primePowTruncatedSum w M₁ ≤ primePowTruncatedSum w M₂ := by
  rw [primePowTruncatedSum_eq_ambient w hM, primePowTruncatedSum_def]
  refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun i hi ↦ ?_
  by_cases h1 : p ^ i ≤ M₁
  · rw [ite_eq_left h1, ite_eq_left (h1.trans hM)]
  · rw [ite_eq_right h1]
    by_cases h2 : p ^ i ≤ M₂
    · rw [ite_eq_left h2]
      exact hw (Finset.mem_filter.mp hp).2 (Finset.mem_Icc.mp hi).1
    · rw [ite_eq_right h2]

/-- Single-cutoff floor-quotient prime-power multiplicity sum
`∑_{p ≤ N_cut} ∑_{1 ≤ i ≤ N_cut} w p i * ((K_ord / p ^ i - v : ℕ) : ℝ)`. -/
@[expose] noncomputable def primePowQuotientJetSum (w : ℕ → ℕ → ℝ) (N_cut K_ord v : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
    ∑ i ∈ Finset.Icc 1 N_cut,
      w p i * (((K_ord / p ^ i - v : ℕ)) : ℝ)

/-- Definitional unfolding of `primePowQuotientJetSum`. -/
theorem primePowQuotientJetSum_def (w : ℕ → ℕ → ℝ) (N_cut K_ord v : ℕ) :
    primePowQuotientJetSum w N_cut K_ord v =
      ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 N_cut,
          w p i * (((K_ord / p ^ i - v : ℕ)) : ℝ) := by
  rw [primePowQuotientJetSum]

/-- **Half-Cutoff Stabilization of `primePowQuotientJetSum`**: whenever `1 ≤ v`, every prime power
with `p > K_ord / 2` or `i > K_ord / 2` satisfies `K_ord / p ^ i ≤ 1 ≤ v`, so truncating at
`K_ord / 2` equals truncating at `K_ord`. -/
theorem primePowQuotientJetSum_half_cutoff (w : ℕ → ℕ → ℝ) (K_ord : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    primePowQuotientJetSum w K_ord K_ord v =
      primePowQuotientJetSum w (K_ord / 2) K_ord v := by
  rw [primePowQuotientJetSum_def, primePowQuotientJetSum_def]
  have hhalf : K_ord / 2 ≤ K_ord := Nat.div_le_self K_ord 2
  symm
  have hinner : ∀ p ∈ (Finset.range (K_ord / 2 + 1)).filter Nat.Prime,
      (∑ i ∈ Finset.Icc 1 (K_ord / 2), w p i * (((K_ord / p ^ i - v : ℕ)) : ℝ)) =
        ∑ i ∈ Finset.Icc 1 K_ord, w p i * (((K_ord / p ^ i - v : ℕ)) : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hhalf) ?_
    intro i hiK hiH
    simp only [Finset.mem_Icc] at hiK hiH
    have hgt : K_ord / 2 < i := by omega
    have hpow : K_ord / 2 < p ^ i := hgt.trans (exp_lt_prime_pow hp_prime i)
    have hmul : K_ord < 2 * p ^ i := by omega
    have hdiv_lt : K_ord / p ^ i < 2 := by
      rw [mul_comm] at hmul
      exact Nat.div_lt_of_lt_mul hmul
    have hsub : K_ord / p ^ i - v = 0 := by omega
    rw [hsub, Nat.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  · intro p hpK hpH
    simp only [Finset.mem_filter, Finset.mem_range] at hpK hpH
    have hgt : K_ord / 2 < p := by
      by_contra hle
      exact hpH ⟨by omega, hpK.2⟩
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hp_le : p ≤ p ^ i := Nat.le_self_pow (by omega : i ≠ 0) p
    have hpow : K_ord / 2 < p ^ i := hgt.trans_le hp_le
    have hmul : K_ord < 2 * p ^ i := by omega
    have hdiv_lt : K_ord / p ^ i < 2 := by
      rw [mul_comm] at hmul
      exact Nat.div_lt_of_lt_mul hmul
    have hsub : K_ord / p ^ i - v = 0 := by omega
    rw [hsub, Nat.cast_zero, mul_zero]

/-- **Half-Cutoff Abel Summation Identity**: for `1 ≤ v`, `primePowQuotientJetSum` at truncation
`K_ord / 2` equals the layer-cake sum of `primePowTruncatedSum w (K_ord / k)` over
`k ∈ Finset.Icc (v + 1) K_ord`. -/
theorem primePowQuotientJetSum_half_eq_sum (w : ℕ → ℕ → ℝ) (K_ord : ℕ) {v : ℕ}
    (hv : 1 ≤ v) :
    primePowQuotientJetSum w (K_ord / 2) K_ord v =
      ∑ k ∈ Finset.Icc (v + 1) K_ord, primePowTruncatedSum w (K_ord / k) := by
  have hamb : ∀ k ∈ Finset.Icc (v + 1) K_ord,
      primePowTruncatedSum w (K_ord / k) =
        ∑ p ∈ (Finset.range (K_ord / 2 + 1)).filter Nat.Prime,
          ∑ i ∈ Finset.Icc 1 (K_ord / 2),
            if p ^ i ≤ K_ord / k then w p i else 0 := by
    intro k hk
    have hk_ge : 2 ≤ k := by
      have hv1 : v + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      omega
    have hdiv_le : K_ord / k ≤ K_ord / 2 := Nat.div_le_div_left hk_ge (by omega : 0 < 2)
    exact primePowTruncatedSum_eq_ambient w hdiv_le
  rw [Finset.sum_congr rfl hamb, Finset.sum_comm]
  rw [primePowQuotientJetSum_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.sum_comm]
  have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow1 : 1 ≤ p ^ i := Nat.one_le_pow i p hp_pos
  exact (sum_ite_le_div_Icc K_ord (p ^ i) v hpow1 (w p i)).symm

/-- **Unrestricted Prime-Power Abel / Layer-Cake Summation Identity** (Hardy and Wright, Sections
22.1–22.2): for every weight `w : ℕ → ℕ → ℝ` and all `K_ord v : ℕ`, `primePowQuotientJetSum`
equals the layer-cake sum of `primePowTruncatedSum w (K_ord / k)` over `Icc (v + 1) K_ord`. -/
theorem primePowQuotientJetSum_eq_sum_truncated (w : ℕ → ℕ → ℝ) (K_ord v : ℕ) :
    primePowQuotientJetSum w K_ord K_ord v =
      ∑ k ∈ Finset.Icc (v + 1) K_ord, primePowTruncatedSum w (K_ord / k) := by
  have hamb : ∀ k ∈ Finset.Icc (v + 1) K_ord,
      primePowTruncatedSum w (K_ord / k) =
        ∑ p ∈ (Finset.range (K_ord + 1)).filter Nat.Prime,
          ∑ i ∈ Finset.Icc 1 K_ord,
            if p ^ i ≤ K_ord / k then w p i else 0 :=
    fun k _ ↦ primePowTruncatedSum_eq_ambient w (Nat.div_le_self K_ord k)
  rw [Finset.sum_congr rfl hamb, Finset.sum_comm, primePowQuotientJetSum_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.sum_comm]
  have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (sum_ite_le_div_Icc K_ord (p ^ i) v (Nat.one_le_pow i p hp_pos) (w p i)).symm

end PrimePowAbelSummation

/-! ### 3. Kudla–Rapoport Quadratic Density Bounds and Proof of
`krUniformFiniteJet_eq_krLayerCakeSum` -/

section KudlaRapoportLayerCake

private theorem abs_quadChar_re_pow_le_one (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (p i : ℕ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    |((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i| ≤ 1 := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hnorm : ‖_root_.UnitaryShimura.quadChar D hD (p : ZMod D)‖ ≤ 1 :=
    DirichletCharacter.norm_le_one (_root_.UnitaryShimura.quadChar D hD) (p : ZMod D)
  have hre : |(_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans hnorm
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hre

private theorem quadDensity_formula (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (p i : ℕ) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    krQuadDensity D hD p i =
      if p ∣ D then Real.log (p : ℝ)
      else (1 - ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i) * Real.log (p : ℝ) :=
  rfl

private theorem uniformJet_formula.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    krUniformFiniteJet D hD ιK N_cut K_ord ν =
      ∑ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.Icc 1 N_cut,
          krQuadDensity D hD p i *
            (((cmSet ιK).card : ℝ)⁻¹ *
              ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ)) :=
  rfl

private theorem layerCake_formula.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    krLayerCakeSum D hD ιK K_ord ν =
      ((cmSet ιK).card : ℝ)⁻¹ *
        ∑ τ ∈ cmSet ιK,
          ∑ k ∈ Finset.Icc (ν τ + 1) K_ord,
            krChebyshevDiff D hD (K_ord / k) :=
  rfl

/-- Nonnegativity of the local Kudla–Rapoport quadratic derivative density `krQuadDensity D hD p i`
for all `1 ≤ p`. -/
theorem krQuadDensity_nonneg (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p : ℕ} (hp : 1 ≤ p) (i : ℕ) :
    0 ≤ krQuadDensity D hD p i := by
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp)
  rw [quadDensity_formula D hD p i]
  split_ifs with hdvd
  · exact hlog
  · have habs := abs_quadChar_re_pow_le_one D hD p i
    have hle1 : ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i ≤ 1 :=
      (le_abs_self _).trans habs
    exact mul_nonneg (by linarith) hlog

/-- Upper bound `krQuadDensity D hD p i ≤ 2 * Real.log p` for all `1 ≤ p`. -/
theorem krQuadDensity_le_two_mul_log (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p : ℕ} (hp : 1 ≤ p) (i : ℕ) :
    krQuadDensity D hD p i ≤ 2 * Real.log (p : ℝ) := by
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp)
  rw [quadDensity_formula D hD p i]
  split_ifs with hdvd
  · linarith
  · have habs := abs_quadChar_re_pow_le_one D hD p i
    have hge_neg1 : -1 ≤ ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i :=
      neg_le_of_abs_le habs
    have hcoeff : 1 - ((_root_.UnitaryShimura.quadChar D hD (p : ZMod D)).re) ^ i ≤ 2 := by linarith
    nlinarith

/-- Identification of `krChebyshevDiff D hD` with `primePowTruncatedSum (krQuadDensity D hD)`. -/
theorem krChebyshevDiff_eq_primePowTruncatedSum (D : ℕ)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (M : ℕ) :
    krChebyshevDiff D hD M = primePowTruncatedSum (krQuadDensity D hD) M := by
  rw [primePowTruncatedSum_def]
  rfl

/-- Nonnegativity and cutoff monotonicity of `krChebyshevDiff D hD`. -/
theorem krChebyshevDiff_nonneg_and_mono (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    0 ≤ krChebyshevDiff D hD M₁ ∧ krChebyshevDiff D hD M₁ ≤ krChebyshevDiff D hD M₂ := by
  rw [krChebyshevDiff_eq_primePowTruncatedSum, krChebyshevDiff_eq_primePowTruncatedSum]
  refine ⟨primePowTruncatedSum_nonneg M₁ fun hp _ ↦ krQuadDensity_nonneg D hD hp.one_le _,
    primePowTruncatedSum_mono hM fun hp _ ↦ krQuadDensity_nonneg D hD hp.one_le _⟩

/-- Rewrites `krUniformFiniteJet` as the `cmSet ιK`-average of `primePowQuotientJetSum` with weight
`krQuadDensity D hD`. -/
theorem krUniformFiniteJet_eq_avg_quotientSum.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (N_cut K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) :
    krUniformFiniteJet D hD ιK N_cut K_ord ν =
      ((cmSet ιK).card : ℝ)⁻¹ *
        ∑ τ ∈ cmSet ιK, primePowQuotientJetSum (krQuadDensity D hD) N_cut K_ord (ν τ) := by
  rw [uniformJet_formula]
  simp_rw [primePowQuotientJetSum_def]
  have hterm : ∀ p i : ℕ,
      krQuadDensity D hD p i *
          (((cmSet ιK).card : ℝ)⁻¹ * ∑ τ ∈ cmSet ιK, (((K_ord / p ^ i - ν τ : ℕ)) : ℝ)) =
        ((cmSet ιK).card : ℝ)⁻¹ *
          ∑ τ ∈ cmSet ιK, krQuadDensity D hD p i * (((K_ord / p ^ i - ν τ : ℕ)) : ℝ) := by
    intro p i
    rw [← mul_assoc, mul_comm (krQuadDensity D hD p i) (((cmSet ιK).card : ℝ)⁻¹), mul_assoc,
      Finset.mul_sum]
  simp_rw [hterm]
  simp_rw [← Finset.mul_sum]
  refine congrArg ((((cmSet ιK).card : ℝ)⁻¹) * ·) ?_
  simp_rw [Finset.mul_sum]
  have hinner_swap : ∀ p ∈ (Finset.range (N_cut + 1)).filter Nat.Prime,
      (∑ i ∈ Finset.Icc 1 N_cut,
        ∑ τ ∈ cmSet ιK, krQuadDensity D hD p i * (((K_ord / p ^ i - ν τ : ℕ)) : ℝ)) =
      ∑ τ ∈ cmSet ιK,
        ∑ i ∈ Finset.Icc 1 N_cut,
          krQuadDensity D hD p i * (((K_ord / p ^ i - ν τ : ℕ)) : ℝ) :=
    fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl hinner_swap, Finset.sum_comm]

/-- **Half-Cutoff Stabilization of `krUniformFiniteJet`**: whenever `1 ≤ ν σ` for all
`σ ∈ cmInflatedSubgroup ιK`, `krUniformFiniteJet` at cutoff `K_ord` already stabilizes at the half
cutoff `K_ord / 2`. -/
theorem krUniformFiniteJet_half_cutoff.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (K_ord : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    krUniformFiniteJet D hD ιK K_ord K_ord ν =
      krUniformFiniteJet D hD ιK (K_ord / 2) K_ord ν := by
  rw [krUniformFiniteJet_eq_avg_quotientSum, krUniformFiniteJet_eq_avg_quotientSum]
  congr 1
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  exact primePowQuotientJetSum_half_cutoff (krQuadDensity D hD) K_ord
    (hν_pos τ ((mem_cmSet ιK τ).mp hτ))

/-- **Half-Cutoff Layer-Cake Identity for `krLayerCakeSum`**: whenever `1 ≤ ν σ` for all
`σ ∈ cmInflatedSubgroup ιK`, `krUniformFiniteJet` at cutoff `K_ord / 2` equals
`krLayerCakeSum D hD ιK K_ord ν`. -/
theorem krLayerCakeSum_eq_half_cutoff.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (K_ord : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    krUniformFiniteJet D hD ιK (K_ord / 2) K_ord ν =
      krLayerCakeSum D hD ιK K_ord ν := by
  rw [krUniformFiniteJet_eq_avg_quotientSum, layerCake_formula]
  congr 1
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have h1 : 1 ≤ ν τ := hν_pos τ ((mem_cmSet ιK τ).mp hτ)
  rw [primePowQuotientJetSum_half_eq_sum (krQuadDensity D hD) K_ord h1]
  rfl

/-- **Main Theorem (`LayerCakeJetSummation`)**: exact finite Abel / layer-cake summation identity
`krUniformFiniteJet D hD ιK K_ord K_ord ν = krLayerCakeSum D hD ιK K_ord ν` whenever `1 ≤ ν σ` on
`cmInflatedSubgroup ιK`. -/
theorem krUniformFiniteJet_eq_krLayerCakeSum.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    (K_ord : ℕ) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    krUniformFiniteJet D hD ιK K_ord K_ord ν = krLayerCakeSum D hD ιK K_ord ν :=
  (krUniformFiniteJet_half_cutoff D hD ιK K_ord hν_pos).trans
    (krLayerCakeSum_eq_half_cutoff D hD ιK K_ord hν_pos)

end KudlaRapoportLayerCake

/-! ### 4. Low-Order Vanishing, Ground Positivity on `ℚ(√-3)`, and Cutoff Sharpness -/

section GroundAndSharpness

/-- When `K_ord ≤ 1` and `1 ≤ ν σ` on `cmInflatedSubgroup ιK`, both `krUniformFiniteJet` and
`krLayerCakeSum` vanish identically. -/
theorem krLayerCakeSum_eq_zero_of_le_one.{u}
    {K E : Type u} [Field K] [Field E] [NumberField E] [Algebra ℚ K]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K →ₐ[ℚ] E)
    {K_ord : ℕ} (hK : K_ord ≤ 1) {ν : (E ≃ₐ[ℚ] E) → ℕ}
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    krUniformFiniteJet D hD ιK K_ord K_ord ν = 0 ∧ krLayerCakeSum D hD ιK K_ord ν = 0 := by
  have hlayer0 : krLayerCakeSum D hD ιK K_ord ν = 0 := by
    rw [layerCake_formula]
    have hsum0 : (∑ τ ∈ cmSet ιK, ∑ k ∈ Finset.Icc (ν τ + 1) K_ord,
        krChebyshevDiff D hD (K_ord / k)) = 0 := by
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      have h1 : 1 ≤ ν τ := hν_pos τ ((mem_cmSet ιK τ).mp hτ)
      have hemp : Finset.Icc (ν τ + 1) K_ord = ∅ :=
        Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
    rw [hsum0, mul_zero]
  exact ⟨(krUniformFiniteJet_eq_krLayerCakeSum D hD ιK K_ord hν_pos).trans hlayer0, hlayer0⟩

private theorem log_three_le_krChebyshevDiff_three :
    Real.log 3 ≤ krChebyshevDiff 3 quadNeg3_discr_props.2.2.1 3 := by
  set hD3 := quadNeg3_discr_props.2.2.1
  rw [krChebyshevDiff_eq_primePowTruncatedSum, primePowTruncatedSum_def]
  have h3_mem : 3 ∈ (Finset.range 4).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_three⟩
  have h1_mem : 1 ∈ Finset.Icc 1 3 := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hle_outer := Finset.single_le_sum (f := fun p ↦
      ∑ i ∈ Finset.Icc 1 3, if p ^ i ≤ 3 then krQuadDensity 3 hD3 p i else 0)
    (fun p hp ↦ by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      split_ifs
      · exact krQuadDensity_nonneg 3 hD3 (Finset.mem_filter.mp hp).2.one_le i
      · exact le_rfl) h3_mem
  have hle_inner := Finset.single_le_sum
    (f := fun i ↦ if 3 ^ i ≤ 3 then krQuadDensity 3 hD3 3 i else 0)
    (fun i _ ↦ by
      split_ifs
      · exact krQuadDensity_nonneg 3 hD3 (by omega) i
      · exact le_rfl) h1_mem
  have heval : (if 3 ^ 1 ≤ 3 then krQuadDensity 3 hD3 3 1 else 0) = Real.log 3 := by
    rw [pow_one, ite_eq_left le_rfl, quadDensity_formula 3 hD3 3 1, ite_eq_left (dvd_refl 3),
      Nat.cast_ofNat]
  rw [heval] at hle_inner
  exact hle_inner.trans hle_outer

/-- **Closed `0`-Binder Ground Realization on `ℚ(√-3)` (`D = 3`, `K_ord = 6`)**: verifies the exact
layer-cake identity and strict positivity `Real.log 3 ≤ krLayerCakeSum` for cutoff `ν = 1`. -/
theorem quadNeg3_layerCake_pos :
    let hD3 := quadNeg3_discr_props.2.2.1
    let ιK := AlgHom.id ℚ _root_.UnitaryShimura.QuadNeg3
    krUniformFiniteJet 3 hD3 ιK 6 6 (fun _ ↦ 1) = krLayerCakeSum 3 hD3 ιK 6 (fun _ ↦ 1) ∧
      Real.log 3 ≤ krLayerCakeSum 3 hD3 ιK 6 (fun _ ↦ 1) := by
  set hD3 := quadNeg3_discr_props.2.2.1
  set ιK := AlgHom.id ℚ _root_.UnitaryShimura.QuadNeg3
  refine ⟨krUniformFiniteJet_eq_krLayerCakeSum 3 hD3 ιK 6 (fun _ _ ↦ le_rfl), ?_⟩
  rw [layerCake_formula]
  have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
  have htau_ge : ∀ τ ∈ cmSet ιK,
      Real.log 3 ≤ ∑ k ∈ Finset.Icc 2 6, krChebyshevDiff 3 hD3 (6 / k) := by
    intro τ _
    have h2_mem : 2 ∈ Finset.Icc 2 6 := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum (f := fun k ↦ krChebyshevDiff 3 hD3 (6 / k))
      (fun k _ ↦ (krChebyshevDiff_nonneg_and_mono 3 hD3 le_rfl).1) h2_mem
    have hdiv : 6 / 2 = 3 := by norm_num
    rw [hdiv] at hle
    exact log_three_le_krChebyshevDiff_three.trans hle
  have hsum_ge : ((cmSet ιK).card : ℝ) * Real.log 3 ≤
      ∑ τ ∈ cmSet ιK, ∑ k ∈ Finset.Icc 2 6, krChebyshevDiff 3 hD3 (6 / k) := by
    have hconst : ((cmSet ιK).card : ℝ) * Real.log 3 =
        ∑ _τ ∈ cmSet ιK, Real.log 3 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact Finset.sum_le_sum htau_ge
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hcard_pos.le)
  rwa [inv_mul_cancel_left₀ hcard_pos.ne'] at hmul

/-- **Sharpness of `1 ≤ ν σ` for Half-Cutoff Stabilization**: at `ν = 0` and `K_ord = 3` over
`ℚ(√-3)` (`D = 3`), the half-cutoff sum `krUniformFiniteJet 3 hD3 ιK (3 / 2) 3 0` vanishes while
`Real.log 3 ≤ krUniformFiniteJet 3 hD3 ιK 3 3 0`, so half-cutoff stabilization fails without
`1 ≤ ν σ`. -/
theorem quadNeg3_half_cutoff_false_at_zero :
    let hD3 := quadNeg3_discr_props.2.2.1
    let ιK := AlgHom.id ℚ _root_.UnitaryShimura.QuadNeg3
    krUniformFiniteJet 3 hD3 ιK (3 / 2) 3 (fun _ ↦ 0) = 0 ∧
      Real.log 3 ≤ krUniformFiniteJet 3 hD3 ιK 3 3 (fun _ ↦ 0) ∧
      krUniformFiniteJet 3 hD3 ιK 3 3 (fun _ ↦ 0) ≠
        krUniformFiniteJet 3 hD3 ιK (3 / 2) 3 (fun _ ↦ 0) := by
  set hD3 := quadNeg3_discr_props.2.2.1
  set ιK := AlgHom.id ℚ _root_.UnitaryShimura.QuadNeg3
  have hhalf0 : krUniformFiniteJet 3 hD3 ιK (3 / 2) 3 (fun _ ↦ 0) = 0 := by
    have hdiv1 : 3 / 2 = 1 := by norm_num
    rw [hdiv1, uniformJet_formula]
    have hemp : (Finset.range 2).filter Nat.Prime = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro hp
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
      · exact Nat.not_prime_zero
      · exact Nat.not_prime_one
    rw [hemp, Finset.sum_empty]
  have hfull_ge : Real.log 3 ≤ krUniformFiniteJet 3 hD3 ιK 3 3 (fun _ ↦ 0) := by
    rw [krUniformFiniteJet_eq_avg_quotientSum]
    have hcard_pos : (0 : ℝ) < ((cmSet ιK).card : ℝ) := Nat.cast_pos.mpr (cmSet_pos ιK)
    have hq_ge : Real.log 3 ≤ primePowQuotientJetSum (krQuadDensity 3 hD3) 3 3 0 := by
      rw [primePowQuotientJetSum_eq_sum_truncated]
      have h1_mem : 1 ∈ Finset.Icc 1 3 := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hle := Finset.single_le_sum
        (f := fun k ↦ primePowTruncatedSum (krQuadDensity 3 hD3) (3 / k))
        (fun k _ ↦ primePowTruncatedSum_nonneg (3 / k)
          fun hp _ ↦ krQuadDensity_nonneg 3 hD3 hp.one_le _) h1_mem
      rw [Nat.div_one, ← krChebyshevDiff_eq_primePowTruncatedSum] at hle
      exact log_three_le_krChebyshevDiff_three.trans hle
    have hsum_ge : ((cmSet ιK).card : ℝ) * Real.log 3 ≤
        ∑ _τ ∈ cmSet ιK, primePowQuotientJetSum (krQuadDensity 3 hD3) 3 3 0 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left hq_ge hcard_pos.le
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hcard_pos.le)
    rwa [inv_mul_cancel_left₀ hcard_pos.ne'] at hmul
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨hhalf0, hfull_ge, fun heq ↦ ?_⟩
  linarith

end GroundAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.LayerCakeSum
