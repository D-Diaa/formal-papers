/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.PNat.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Discrete Dyadic Tail Hardy Inequality and Dyadic Power Sums

Establishes the discrete dyadic tail Hardy inequality in `ℝ≥0∞` for arbitrary positive exponents
`p, r₀, α > 0`, geometric tail majorants, and the dyadic block decomposition bound for weighted
power sums of antitone sequences. These pure sequence inequalities underpin the
Garrigós–Hernández–de Natividade Lorentz embeddings for unconditional Markushevich bases in
`p`-Banach and quasi-Banach spaces.

## Main declarations

- `GreedyBasis.sum_geom_le`: finite geometric partial-sum bound `∑ n ∈ s, ρ ^ n ≤ (1 - ρ)⁻¹`.
- `GreedyBasis.dyadic_tail_hardy_ennreal`: discrete dyadic tail Hardy inequality in `ℝ≥0∞` across
  both exponent regimes `r₀ ≤ p` (subadditivity) and `r₀ > p` (weighted convexity / Jensen).
- `GreedyBasis.dyadic_rpow_sum_split`: dyadic block upper bound for `∑_{k=1}^{2^R - 1} k^γ f(k) / k`
  when `f : ℕ → ℝ` is nonnegative and antitone.
- `GreedyBasis.dyadic_rpow_const_sum_le`: dyadic upper bound for `∑_{k=1}^{2^R - 1} k^γ / k`.
-/

public section

open Finset Function
open scoped ENNReal

namespace GreedyBasis

section DiscreteHardy

private lemma iSup_rpow_eq {ι : Type*} (F : ι → ENNReal) {θ : ℝ} (hθ0 : 0 < θ) :
    (⨆ i : ι, F i) ^ θ = ⨆ i : ι, (F i) ^ θ := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ENNReal.rpow_le_rpow (le_iSup F i) hθ0.le)
  refine le_of_forall_lt fun c hc ↦ ?_
  have hc' : c ^ (1 / θ) < ⨆ i : ι, F i := by
    have hlt := ENNReal.rpow_lt_rpow hc (one_div_pos.mpr hθ0)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne', ENNReal.rpow_one] at hlt
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp hc'
  refine lt_of_lt_of_le ?_ (le_iSup (fun i : ι ↦ (F i) ^ θ) i)
  calc c = (c ^ (1 / θ)) ^ θ := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hθ0.ne', ENNReal.rpow_one]
    _ < (F i) ^ θ := ENNReal.rpow_lt_rpow hi hθ0

private lemma sum_rpow_le_of_le_one {ι : Type*} (s : Finset ι) (g : ι → ENNReal)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (∑ i ∈ s, g i) ^ θ ≤ ∑ i ∈ s, g i ^ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hθ0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow (g a) (∑ i ∈ s, g i) hθ0.le hθ1).trans
      (add_le_add_right ih _)

private lemma tsum_rpow_le_tsum_of_le_one {ι : Type*} (g : ι → ENNReal)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (∑' i : ι, g i) ^ θ ≤ ∑' i : ι, g i ^ θ := by
  classical
  rw [tsum_eq_iSup_sum, iSup_rpow_eq (fun s : Finset ι ↦ ∑ i ∈ s, g i) hθ0]
  exact iSup_le fun s ↦ (sum_rpow_le_of_le_one s g hθ0 hθ1).trans (sum_le_tsum s)

private lemma real_rpow_sum_mul_le {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    {γ : ℝ} (hγ : 1 ≤ γ) (hw : ∀ i ∈ s, 0 ≤ w i) (hwsum : ∑ i ∈ s, w i ≤ 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, w i * x i) ^ γ ≤ ∑ i ∈ s, w i * x i ^ γ := by
  let S : ℝ := ∑ i ∈ s, w i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hw
  by_cases hS0 : S = 0
  · have hwi0 : ∀ i ∈ s, w i = 0 := fun i hi ↦
      le_antisymm (hS0 ▸ Finset.single_le_sum hw hi) (hw i hi)
    have hL0 : ∑ i ∈ s, w i * x i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hwi0 i hi, zero_mul]
    have hR0 : ∑ i ∈ s, w i * x i ^ γ = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hwi0 i hi, zero_mul]
    rw [hL0, hR0, Real.zero_rpow (by linarith)]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hj := Real.rpow_arith_mean_le_arith_mean_rpow s (fun i ↦ w i / S) x
      (fun i hi ↦ div_nonneg (hw i hi) hS_pos.le)
      (by rw [← Finset.sum_div, div_self hS_pos.ne'])
      (fun i hi ↦ hx i hi) hγ
    have hS_eq : ∑ i ∈ s, w i / S * x i = (∑ i ∈ s, w i * x i) / S := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ div_mul_eq_mul_div (w i) S (x i)
    have hS_eq2 : ∑ i ∈ s, w i / S * x i ^ γ = (∑ i ∈ s, w i * x i ^ γ) / S := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ div_mul_eq_mul_div (w i) S (x i ^ γ)
    rw [hS_eq, hS_eq2] at hj
    have hmul : S ^ γ * ((∑ i ∈ s, w i * x i) / S) ^ γ ≤
        S ^ γ * ((∑ i ∈ s, w i * x i ^ γ) / S) :=
      mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hS_pos.le γ)
    have hsum_nn : 0 ≤ ∑ i ∈ s, w i * x i :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hx i hi)
    rw [← Real.mul_rpow hS_pos.le (div_nonneg hsum_nn hS_pos.le),
      mul_div_cancel₀ _ hS_pos.ne'] at hmul
    have hS_pow_le : S ^ γ ≤ S := by
      have hdiv : S ^ (γ - 1) ≤ 1 := Real.rpow_le_one hS_pos.le hwsum (by linarith)
      calc S ^ γ = S * S ^ (γ - 1) := by
            conv_lhs => rw [show γ = 1 + (γ - 1) by ring, Real.rpow_add hS_pos, Real.rpow_one]
        _ ≤ S * 1 := mul_le_mul_of_nonneg_left hdiv hS_pos.le
        _ = S := mul_one S
    have hR_nn : 0 ≤ ∑ i ∈ s, w i * x i ^ γ :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_nonneg (hx i hi) γ)
    calc (∑ i ∈ s, w i * x i) ^ γ
        ≤ S ^ γ * ((∑ i ∈ s, w i * x i ^ γ) / S) := hmul
      _ ≤ S * ((∑ i ∈ s, w i * x i ^ γ) / S) :=
          mul_le_mul_of_nonneg_right hS_pow_le (div_nonneg hR_nn hS_pos.le)
      _ = ∑ i ∈ s, w i * x i ^ γ := mul_div_cancel₀ _ hS_pos.ne'

/-- Finite geometric partial-sum bound: for `0 ≤ ρ < 1` and any finite set `s : Finset ℕ`,
`∑ n ∈ s, ρ ^ n ≤ (1 - ρ)⁻¹`. -/
theorem sum_geom_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (s : Finset ℕ) :
    ∑ n ∈ s, ρ ^ n ≤ (1 - ρ)⁻¹ := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ∈ s, n < N :=
    ⟨s.sup id + 1, fun n hn ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  calc ∑ n ∈ s, ρ ^ n ≤ ∑ n ∈ Finset.range N, ρ ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ Finset.mem_range.mpr (hN n hn))
          fun n _ _ ↦ pow_nonneg hρ0 n
    _ = (1 - ρ ^ N) / (1 - ρ) := by
        rw [geom_sum_eq hρ1.ne]
        have hsub : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1.ne
        field_simp [hsub, h1ρ.ne']
        ring
    _ ≤ (1 - ρ)⁻¹ := by
        rw [div_le_iff₀ h1ρ, inv_mul_cancel₀ h1ρ.ne']
        linarith [pow_nonneg hρ0 N]

private lemma tsum_nat_shift_ge (f : ℕ → ENNReal) (r : ℕ) :
    (∑' j : ℕ, if r ≤ j then f j else 0) = ∑' t : ℕ, f (r + t) := by
  have h1 := CompleteLattice.summable.sum_add_tsum_nat_add'
    (f := fun j : ℕ ↦ if r ≤ j then f j else 0) (k := r)
  have hrange : (∑ i ∈ Finset.range r, if r ≤ i then f i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ite_eq_right (not_le_of_gt (Finset.mem_range.mp hi))
  rw [hrange, zero_add] at h1
  rw [← h1]
  exact tsum_congr fun t ↦ by rw [Nat.add_comm t r, ite_eq_left (Nat.le_add_right r t)]

private lemma ennreal_tsum_geom_tail {η : ℝ} (hη : 0 < η) (r : ℕ) :
    (∑' k : ℕ, if k ≤ r then ENNReal.ofReal ((2 : ℝ) ^ (-(((r - k : ℕ) : ℝ) * η))) else 0) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-η))⁻¹) := by
  have h2neg_pos : (0 : ℝ) < (2 : ℝ) ^ (-η) := Real.rpow_pos_of_pos zero_lt_two (-η)
  have h2neg_lt : (2 : ℝ) ^ (-η) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsum :
      (∑' k : ℕ, if k ≤ r then ENNReal.ofReal ((2 : ℝ) ^ (-(((r - k : ℕ) : ℝ) * η))) else 0) =
        ∑ k ∈ Finset.range (r + 1), ENNReal.ofReal (((2 : ℝ) ^ (-η)) ^ (r - k)) := by
    rw [tsum_eq_sum (s := Finset.range (r + 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      congr 1
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-η)) (r - k), ← Real.rpow_mul zero_le_two, neg_mul]
      ring_nf
    · intro k hk
      rw [ite_eq_right (fun h ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))]
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ pow_nonneg h2neg_pos.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ k ∈ Finset.range (r + 1), ((2 : ℝ) ^ (-η)) ^ (r - k)
      = ∑ t ∈ Finset.range (r + 1), ((2 : ℝ) ^ (-η)) ^ t := Finset.sum_range_reflect
          (fun t ↦ ((2 : ℝ) ^ (-η)) ^ t) (r + 1)
    _ ≤ (1 - (2 : ℝ) ^ (-η))⁻¹ := sum_geom_le h2neg_pos.le h2neg_lt _

/-- **Discrete dyadic tail Hardy inequality in `ℝ≥0∞`**:
for `0 < p`, `0 < r₀`, `0 < α`, and any sequence `u : ℕ → ℝ` with `u j ≥ 0`,
$$\left(\sum_{j=0}^\infty 2^{-j\alpha p} u_j^p\right)^{r_0/p}
  + \sum_{r=0}^\infty \left(\sum_{j=r}^\infty 2^{-(j-r)\alpha p} u_j^p\right)^{r_0/p}
  \le C_H \sum_{j=0}^\infty u_j^{r_0},$$
where $C_H > 0$ depends only on $p, r_0, \alpha$. -/
theorem dyadic_tail_hardy_ennreal {p r₀ α : ℝ} (hp : 0 < p) (hr₀ : 0 < r₀) (hα : 0 < α) :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ u : ℕ → ℝ, (∀ j : ℕ, 0 ≤ u j) →
      (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * α * p)) * u j ^ p)) ^ (r₀ / p) +
        ∑' r : ℕ, (∑' j : ℕ, if r ≤ j then
            ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p)
          else 0) ^ (r₀ / p) ≤
        ENNReal.ofReal C_H * ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀) := by
  set θ : ℝ := r₀ / p
  have hθ : 0 < θ := div_pos hr₀ hp
  by_cases hθ1 : θ ≤ 1
  · have hαr₀ : 0 < α * r₀ := mul_pos hα hr₀
    have h2lt : (2 : ℝ) ^ (-(α * r₀)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    set C₁ : ℝ := 1 + (1 - (2 : ℝ) ^ (-(α * r₀)))⁻¹
    have hC₁ : 0 < C₁ := by positivity
    refine ⟨C₁, hC₁, fun u hu ↦ ?_⟩
    have hpow_r₀ : ∀ (k j : ℕ),
        ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * α * p)) * u j ^ p) ^ θ =
          ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (α * r₀)))) * ENNReal.ofReal (u j ^ r₀) :=
      fun k j ↦ by
        rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos zero_lt_two _).le,
          ENNReal.mul_rpow_of_nonneg _ _ hθ.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le hθ.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hu j) p) hθ.le,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (hu j)]
        congr 2
        · dsimp only [θ]; field_simp [hp.ne']
        · dsimp only [θ]; field_simp [hp.ne']
    have hterm1 :
        (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * α * p)) * u j ^ p)) ^ θ ≤
          ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀) := by
      calc (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * α * p)) * u j ^ p)) ^ θ
          ≤ ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * α * p)) * u j ^ p) ^ θ :=
            tsum_rpow_le_tsum_of_le_one _ hθ hθ1
        _ ≤ ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀) := by
            refine tsum_le_tsum fun j ↦ ?_
            rw [hpow_r₀ j j]
            have hle1 : ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * (α * r₀)))) ≤ 1 := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal
                (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by nlinarith))
            calc ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * (α * r₀)))) * ENNReal.ofReal (u j ^ r₀)
                ≤ 1 * ENNReal.ofReal (u j ^ r₀) := mul_le_mul_left hle1 _
              _ = ENNReal.ofReal (u j ^ r₀) := one_mul _
    have hterm2 :
        (∑' r : ℕ, (∑' j : ℕ, if r ≤ j then
            ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p) else 0) ^ θ) ≤
          ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(α * r₀)))⁻¹) * ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀) := by
      have h1 : ∀ r : ℕ,
          (∑' j : ℕ, if r ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p) else 0) ^ θ ≤
            ∑' j : ℕ, if r ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * (α * r₀)))) *
                ENNReal.ofReal (u j ^ r₀) else 0 := fun r ↦ by
        calc _ ≤ ∑' j : ℕ, (if r ≤ j then
                ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p) else 0) ^ θ :=
              tsum_rpow_le_tsum_of_le_one _ hθ hθ1
          _ = ∑' j : ℕ, if r ≤ j then
                ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * (α * r₀)))) *
                  ENNReal.ofReal (u j ^ r₀) else 0 := by
              refine tsum_congr fun j ↦ ?_
              split_ifs
              · exact hpow_r₀ (j - r) j
              · exact ENNReal.zero_rpow_of_pos hθ
      calc (∑' r : ℕ, (∑' j : ℕ, if r ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p) else 0) ^ θ)
          ≤ ∑' r : ℕ, ∑' j : ℕ, if r ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * (α * r₀)))) *
                ENNReal.ofReal (u j ^ r₀) else 0 := tsum_le_tsum h1
        _ = ∑' j : ℕ, (∑' r : ℕ, if r ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * (α * r₀)))) else 0) *
                ENNReal.ofReal (u j ^ r₀) := by
            rw [tsum_comm]
            refine tsum_congr fun j ↦ ?_
            rw [← ENNReal.tsum_mul_right]
            exact tsum_congr fun r ↦ by split_ifs <;> simp
        _ ≤ ∑' j : ℕ, ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(α * r₀)))⁻¹) * ENNReal.ofReal (u j ^ r₀) :=
            tsum_le_tsum fun j ↦ mul_le_mul_left (ennreal_tsum_geom_tail hαr₀ j) _
        _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(α * r₀)))⁻¹) *
              ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀) :=
            ENNReal.tsum_mul_left
    calc (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * α * p)) * u j ^ p)) ^ θ +
          ∑' r : ℕ, (∑' j : ℕ, if r ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p) else 0) ^ θ
        ≤ 1 * ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀) +
            ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(α * r₀)))⁻¹) *
              ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀) := by
          simpa only [one_mul] using add_le_add hterm1 hterm2
      _ = (1 + ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(α * r₀)))⁻¹)) *
            ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀) := (add_mul _ _ _).symm
      _ = ENNReal.ofReal C₁ * ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr (by linarith))]
  · have hθge1 : 1 ≤ θ := (not_le.mp hθ1).le
    set δ : ℝ := α * p / 2
    have hδ : 0 < δ := by positivity
    set ρ : ℝ := (2 : ℝ) ^ (-δ)
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos zero_lt_two _
    have hρ_lt : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    set β : ℝ := α * r₀ / 2
    have hβ : 0 < β := by positivity
    have h2β_lt : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    set M₀ : ℝ := (1 - ρ) ^ (-θ)
    set C₂ : ℝ := M₀ * (1 + (1 - (2 : ℝ) ^ (-β))⁻¹)
    have hC₂ : 0 < C₂ := by positivity
    refine ⟨C₂, hC₂, fun u hu ↦ ?_⟩
    have hslice_bound : ∀ r : ℕ,
        (∑' j : ℕ, if r ≤ j then
            ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p) else 0) ^ θ ≤
          ENNReal.ofReal M₀ *
            ∑' j : ℕ, if r ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * β))) *
                ENNReal.ofReal (u j ^ r₀) else 0 := fun r ↦ by
      have hfin : ∀ N : ℕ,
          (∑ t ∈ Finset.range N,
              ENNReal.ofReal ((2 : ℝ) ^ (-((t : ℝ) * α * p)) * u (r + t) ^ p)) ^ θ ≤
            ENNReal.ofReal M₀ *
              ∑ t ∈ Finset.range N,
                ENNReal.ofReal ((2 : ℝ) ^ (-((t : ℝ) * β)) * u (r + t) ^ r₀) := fun N ↦ by
        let w : ℕ → ℝ := fun t ↦ (1 - ρ) * ρ ^ t
        let z : ℕ → ℝ := fun t ↦ (1 - ρ)⁻¹ * ρ ^ t * u (r + t) ^ p
        have hw_nn : ∀ t ∈ Finset.range N, 0 ≤ w t := fun t _ ↦ by positivity
        have hz_nn : ∀ t ∈ Finset.range N, 0 ≤ z t := fun t _ ↦
          mul_nonneg (mul_nonneg (inv_nonneg.mpr h1ρ.le) (pow_nonneg hρ_pos.le t))
            (Real.rpow_nonneg (hu (r + t)) p)
        have hw_sum : ∑ t ∈ Finset.range N, w t ≤ 1 := by
          dsimp only [w]
          rw [← Finset.mul_sum]
          have h1 := sum_geom_le hρ_pos.le hρ_lt (Finset.range N)
          calc (1 - ρ) * ∑ t ∈ Finset.range N, ρ ^ t ≤ (1 - ρ) * (1 - ρ)⁻¹ :=
                mul_le_mul_of_nonneg_left h1 h1ρ.le
            _ = 1 := mul_inv_cancel₀ h1ρ.ne'
        have hterm_eq : ∀ t : ℕ,
            w t * z t = (2 : ℝ) ^ (-((t : ℝ) * α * p)) * u (r + t) ^ p := fun t ↦ by
          dsimp only [w, z, ρ, δ]
          have hρ2 : ((2 : ℝ) ^ (-(α * p / 2))) ^ t * ((2 : ℝ) ^ (-(α * p / 2))) ^ t =
              (2 : ℝ) ^ (-((t : ℝ) * α * p)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
              ← Real.rpow_add two_pos]
            congr 1; ring
          calc (1 - ρ) * ρ ^ t * ((1 - ρ)⁻¹ * ρ ^ t * u (r + t) ^ p)
              = ((1 - ρ) * (1 - ρ)⁻¹) * (ρ ^ t * ρ ^ t) * u (r + t) ^ p := by ring
            _ = (2 : ℝ) ^ (-((t : ℝ) * α * p)) * u (r + t) ^ p := by
                rw [mul_inv_cancel₀ h1ρ.ne', one_mul, hρ2]
        have hrhs_eq : ∀ t : ℕ,
            w t * z t ^ θ ≤ M₀ * ((2 : ℝ) ^ (-((t : ℝ) * β)) * u (r + t) ^ r₀) := fun t ↦ by
          dsimp only [w, z, M₀]
          have h1ρp : ((1 - ρ)⁻¹) ^ θ = (1 - ρ) ^ (-θ) := by
            rw [Real.inv_rpow h1ρ.le θ, Real.rpow_neg h1ρ.le]
          have hρt : (ρ ^ t) ^ θ = (2 : ℝ) ^ (-((t : ℝ) * β)) := by
            dsimp only [ρ, δ, β, θ]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
              ← Real.rpow_mul zero_le_two]
            congr 1; field_simp [hp.ne']
          have hu_rpow : (u (r + t) ^ p) ^ θ = u (r + t) ^ r₀ := by
            rw [← Real.rpow_mul (hu (r + t))]; dsimp only [θ]; congr 1; field_simp [hp.ne']
          rw [mul_assoc ((1 - ρ)⁻¹) (ρ ^ t),
            Real.mul_rpow (inv_nonneg.mpr h1ρ.le)
              (mul_nonneg (pow_nonneg hρ_pos.le t) (Real.rpow_nonneg (hu (r + t)) p)),
            Real.mul_rpow (pow_nonneg hρ_pos.le t) (Real.rpow_nonneg (hu (r + t)) p),
            h1ρp, hρt, hu_rpow]
          have hρ_le1 : ρ ^ t ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt.le
          have h1ρ_le1 : 1 - ρ ≤ 1 := by linarith
          have hrem_nn : 0 ≤ (1 - ρ) ^ (-θ) * ((2 : ℝ) ^ (-((t : ℝ) * β)) * u (r + t) ^ r₀) :=
            mul_nonneg (Real.rpow_pos_of_pos h1ρ (-θ)).le
              (mul_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le (Real.rpow_nonneg (hu (r + t)) _))
          calc (1 - ρ) * ρ ^ t * ((1 - ρ) ^ (-θ) * ((2 : ℝ) ^ (-((t : ℝ) * β)) * u (r + t) ^ r₀))
              = (1 - ρ) * (ρ ^ t * ((1 - ρ) ^ (-θ) *
                  ((2 : ℝ) ^ (-((t : ℝ) * β)) * u (r + t) ^ r₀))) := by ring
            _ ≤ 1 * (1 * ((1 - ρ) ^ (-θ) * ((2 : ℝ) ^ (-((t : ℝ) * β)) * u (r + t) ^ r₀))) :=
                mul_le_mul h1ρ_le1 (mul_le_mul_of_nonneg_right hρ_le1 hrem_nn)
                  (mul_nonneg (pow_nonneg hρ_pos.le t) hrem_nn) zero_le_one
            _ = (1 - ρ) ^ (-θ) * ((2 : ℝ) ^ (-((t : ℝ) * β)) * u (r + t) ^ r₀) := by ring
        have hj := real_rpow_sum_mul_le (Finset.range N) w z hθge1 hw_nn hw_sum hz_nn
        have hj' : (∑ t ∈ Finset.range N, (2 : ℝ) ^ (-((t : ℝ) * α * p)) * u (r + t) ^ p) ^ θ ≤
            M₀ * ∑ t ∈ Finset.range N, (2 : ℝ) ^ (-((t : ℝ) * β)) * u (r + t) ^ r₀ := by
          calc _ = (∑ t ∈ Finset.range N, w t * z t) ^ θ := by
                congr 1; exact Finset.sum_congr rfl fun t _ ↦ (hterm_eq t).symm
            _ ≤ ∑ t ∈ Finset.range N, w t * z t ^ θ := hj
            _ ≤ ∑ t ∈ Finset.range N, M₀ * ((2 : ℝ) ^ (-((t : ℝ) * β)) * u (r + t) ^ r₀) :=
                Finset.sum_le_sum fun t _ ↦ hrhs_eq t
            _ = M₀ * ∑ t ∈ Finset.range N, (2 : ℝ) ^ (-((t : ℝ) * β)) * u (r + t) ^ r₀ := by
                rw [← Finset.mul_sum]
        have hLHS_nn : 0 ≤ ∑ t ∈ Finset.range N,
            (2 : ℝ) ^ (-((t : ℝ) * α * p)) * u (r + t) ^ p := Finset.sum_nonneg fun t _ ↦
          mul_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le (Real.rpow_nonneg (hu (r + t)) p)
        have hRHS_nn : ∀ t ∈ Finset.range N,
            0 ≤ (2 : ℝ) ^ (-((t : ℝ) * β)) * u (r + t) ^ r₀ := fun t _ ↦
          mul_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le (Real.rpow_nonneg (hu (r + t)) r₀)
        rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ mul_nonneg
            (Real.rpow_pos_of_pos zero_lt_two _).le (Real.rpow_nonneg (hu (r + t)) p)),
          ENNReal.ofReal_rpow_of_nonneg hLHS_nn hθ.le,
          ← ENNReal.ofReal_sum_of_nonneg hRHS_nn,
          ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos h1ρ (-θ)).le]
        exact ENNReal.ofReal_le_ofReal hj'
      have htsum_eq :
          (∑' j : ℕ, if r ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p) else 0) =
            ⨆ N : ℕ, ∑ t ∈ Finset.range N,
              ENNReal.ofReal ((2 : ℝ) ^ (-((t : ℝ) * α * p)) * u (r + t) ^ p) := by
        rw [tsum_nat_shift_ge (fun j ↦ ENNReal.ofReal
          ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p)) r]
        have hcongr : (∑' t : ℕ,
            ENNReal.ofReal ((2 : ℝ) ^ (-(((r + t - r : ℕ) : ℝ) * α * p)) * u (r + t) ^ p)) =
            ∑' t : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((t : ℝ) * α * p)) * u (r + t) ^ p) :=
          tsum_congr fun t ↦ by simp only [Nat.add_sub_cancel_left]
        rw [hcongr, ENNReal.tsum_eq_iSup_nat]
      have hrhs_tsum :
          (∑' j : ℕ, if r ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * β))) * ENNReal.ofReal (u j ^ r₀)
            else 0) =
            ∑' t : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((t : ℝ) * β)) * u (r + t) ^ r₀) := by
        rw [tsum_nat_shift_ge (fun j ↦ ENNReal.ofReal
          ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * β))) * ENNReal.ofReal (u j ^ r₀)) r]
        refine tsum_congr fun t ↦ ?_
        simp only [Nat.add_sub_cancel_left]
        rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos zero_lt_two _).le]
      rw [htsum_eq, hrhs_tsum, iSup_rpow_eq _ hθ]
      refine iSup_le fun N ↦ (hfin N).trans (mul_le_mul_right ?_ _)
      rw [ENNReal.tsum_eq_iSup_nat]
      exact le_iSup (fun M ↦ ∑ t ∈ Finset.range M,
        ENNReal.ofReal ((2 : ℝ) ^ (-((t : ℝ) * β)) * u (r + t) ^ r₀)) N
    have hterm1 :
        (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * α * p)) * u j ^ p)) ^ θ ≤
          ENNReal.ofReal M₀ * ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀) := by
      have h0 := hslice_bound 0
      simpa only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] using h0.trans (mul_le_mul_right
        (tsum_le_tsum fun j ↦ by
          have hle1 : ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * β))) ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by nlinarith))
          calc ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * β))) * ENNReal.ofReal (u j ^ r₀)
              ≤ 1 * ENNReal.ofReal (u j ^ r₀) := mul_le_mul_left hle1 _
            _ = ENNReal.ofReal (u j ^ r₀) := one_mul _) _)
    have hterm2 :
        (∑' r : ℕ, (∑' j : ℕ, if r ≤ j then
            ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p) else 0) ^ θ) ≤
          ENNReal.ofReal (M₀ * (1 - (2 : ℝ) ^ (-β))⁻¹) *
            ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀) := by
      calc (∑' r : ℕ, (∑' j : ℕ, if r ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p) else 0) ^ θ)
          ≤ ∑' r : ℕ, ENNReal.ofReal M₀ * ∑' j : ℕ, if r ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * β))) *
                ENNReal.ofReal (u j ^ r₀) else 0 := tsum_le_tsum hslice_bound
        _ = ENNReal.ofReal M₀ * ∑' r : ℕ, ∑' j : ℕ, if r ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * β))) *
                ENNReal.ofReal (u j ^ r₀) else 0 := ENNReal.tsum_mul_left
        _ = ENNReal.ofReal M₀ * ∑' j : ℕ, (∑' r : ℕ, if r ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * β))) else 0) *
                ENNReal.ofReal (u j ^ r₀) := by
            congr 1; rw [tsum_comm]; refine tsum_congr fun j ↦ ?_
            rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun r ↦ by split_ifs <;> simp
        _ ≤ ENNReal.ofReal M₀ * ∑' j : ℕ, ENNReal.ofReal ((1 - (2 : ℝ) ^ (-β))⁻¹) *
              ENNReal.ofReal (u j ^ r₀) := mul_le_mul_right
            (tsum_le_tsum fun j ↦ mul_le_mul_left (ennreal_tsum_geom_tail hβ j) _) _
        _ = ENNReal.ofReal (M₀ * (1 - (2 : ℝ) ^ (-β))⁻¹) *
              ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀) := by
            rw [ENNReal.tsum_mul_left, ← mul_assoc,
              ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos h1ρ (-θ)).le]
    calc (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * α * p)) * u j ^ p)) ^ θ +
          ∑' r : ℕ, (∑' j : ℕ, if r ≤ j then
              ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p) else 0) ^ θ
        ≤ ENNReal.ofReal M₀ * ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀) +
            ENNReal.ofReal (M₀ * (1 - (2 : ℝ) ^ (-β))⁻¹) *
              ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀) := add_le_add hterm1 hterm2
      _ = ENNReal.ofReal C₂ * ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀) := by
          rw [← add_mul, ← ENNReal.ofReal_add (Real.rpow_pos_of_pos h1ρ (-θ)).le
            (mul_nonneg (Real.rpow_pos_of_pos h1ρ (-θ)).le (inv_nonneg.mpr (by linarith)))]
          congr 2; dsimp only [C₂]; ring

/-- Dyadic block upper bound for weighted power sums of antitone nonnegative sequences:
for `0 < γ` and any antitone `f : ℕ → ℝ` with `f ≥ 0`,
`∑ k ∈ Icc 1 (2 ^ R - 1), (k : ℝ) ^ γ * f k / k` is bounded above by
`2 ^ γ * ∑ j ∈ range R, 2 ^ (j * γ) * f (2 ^ j - 1)`. -/
theorem dyadic_rpow_sum_split (f : ℕ → ℝ) (R : ℕ) (hnn : ∀ k, 0 ≤ f k)
    (hanti : Antitone f) {γ : ℝ} (hγ : 0 < γ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ R - 1), (k : ℝ) ^ γ * f k / (k : ℝ) ≤
      (2 : ℝ) ^ γ * ∑ j ∈ Finset.range R, (2 : ℝ) ^ ((j : ℝ) * γ) * f (2 ^ j - 1) := by
  have hsplit : ∀ R : ℕ,
      Finset.Icc (1 : ℕ) (2 ^ R - 1) =
        (Finset.range R).biUnion fun j ↦ Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1) := by
    intro R
    induction R with
    | zero => simp
    | succ R ih =>
      rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]
      have h1 : 1 ≤ 2 ^ R := Nat.one_le_pow _ _ zero_lt_two
      have h2 : 2 ^ (R + 1) = 2 * 2 ^ R := by ring
      omega
  have hdisj :
      Pairwise (Disjoint on fun j : ℕ ↦ Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)) := by
    intro j₁ j₂ hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    change Disjoint (Finset.Icc (2 ^ j₁) (2 ^ (j₁ + 1) - 1))
      (Finset.Icc (2 ^ j₂) (2 ^ (j₂ + 1) - 1))
    rw [Finset.disjoint_left]; intro k hk₁ hk₂
    simp only [Finset.mem_Icc] at hk₁ hk₂
    have hpos : 1 ≤ 2 ^ (j₁ + 1) := Nat.one_le_pow _ _ zero_lt_two
    have hle : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right zero_lt_two hlt
    omega
  rw [hsplit R, Finset.sum_biUnion (hdisj.set_pairwise _), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ zero_lt_two
  have hcard : (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).card = 2 ^ j := by
    rw [Nat.card_Icc]
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    omega
  calc ∑ k ∈ Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1), (k : ℝ) ^ γ * f k / (k : ℝ)
      ≤ ∑ _k ∈ Finset.Icc (2 ^ j : ℕ) (2 ^ (j + 1) - 1),
          ((2 : ℝ) ^ (j + 1)) ^ γ * f (2 ^ j - 1) / (2 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        obtain ⟨hklo, hkhi⟩ := Finset.mem_Icc.mp hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          have hk1 : 1 ≤ k := h2j_pos.trans hklo
          exact_mod_cast hk1
        have h1 : (2 : ℝ) ^ j ≤ (k : ℝ) := by exact_mod_cast hklo
        have h2 : (k : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
          have : k ≤ 2 ^ (j + 1) := by omega
          exact_mod_cast this
        have hpow_le : (k : ℝ) ^ γ ≤ ((2 : ℝ) ^ (j + 1)) ^ γ :=
          Real.rpow_le_rpow hk_pos.le h2 hγ.le
        have hf_le : f k ≤ f (2 ^ j - 1) := hanti (by omega)
        have hf_nn : 0 ≤ f (2 ^ j - 1) := hnn (2 ^ j - 1)
        exact div_le_div₀ (mul_nonneg (by positivity) hf_nn)
          (mul_le_mul hpow_le hf_le (hnn k) (by positivity))
          (by positivity) h1
    _ = ((2 : ℝ) ^ j : ℝ) * (((2 : ℝ) ^ (j + 1)) ^ γ * f (2 ^ j - 1) / (2 : ℝ) ^ j) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_cast
    _ = (2 : ℝ) ^ γ * ((2 : ℝ) ^ ((j : ℝ) * γ) * f (2 ^ j - 1)) := by
        have h2jp : (2 : ℝ) ^ j ≠ 0 := by positivity
        have hpow_split :
            ((2 : ℝ) ^ (j + 1)) ^ γ = (2 : ℝ) ^ γ * (2 : ℝ) ^ ((j : ℝ) * γ) := by
          rw [← Real.rpow_natCast 2 (j + 1), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add two_pos]
          congr 1; push_cast; ring
        rw [mul_div_cancel₀ _ h2jp, hpow_split]; ring

/-- Dyadic upper bound for pure power harmonic sums: for `0 < γ` and every `R : ℕ`,
`∑ k ∈ Icc 1 (2 ^ R - 1), (k : ℝ) ^ γ / k ≤ (2 ^ γ / (2 ^ γ - 1)) * 2 ^ (R * γ)`. -/
theorem dyadic_rpow_const_sum_le (R : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ R - 1), (k : ℝ) ^ γ / (k : ℝ) ≤
      (2 : ℝ) ^ γ / ((2 : ℝ) ^ γ - 1) * (2 : ℝ) ^ ((R : ℝ) * γ) := by
  have h1 := dyadic_rpow_sum_split (fun _ ↦ 1) R (fun _ ↦ zero_le_one)
    (fun _ _ _ ↦ le_rfl) hγ
  simp only [mul_one] at h1
  have h2gt1 : 1 < (2 : ℝ) ^ γ := Real.one_lt_rpow one_lt_two hγ
  have h2sub : 0 < (2 : ℝ) ^ γ - 1 := sub_pos.mpr h2gt1
  have hgeom : ∑ j ∈ Finset.range R, (2 : ℝ) ^ ((j : ℝ) * γ) ≤
      ((2 : ℝ) ^ ((R : ℝ) * γ) - 1) / ((2 : ℝ) ^ γ - 1) := by
    have hcongr : ∑ j ∈ Finset.range R, (2 : ℝ) ^ ((j : ℝ) * γ) =
        ∑ j ∈ Finset.range R, ((2 : ℝ) ^ γ) ^ j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ γ) j, ← Real.rpow_mul zero_le_two, mul_comm]
    have hpowR : ((2 : ℝ) ^ γ) ^ R = (2 : ℝ) ^ ((R : ℝ) * γ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ γ) R, ← Real.rpow_mul zero_le_two, mul_comm]
    rw [hcongr, geom_sum_eq h2gt1.ne', hpowR]
  refine h1.trans ?_
  calc (2 : ℝ) ^ γ * ∑ j ∈ Finset.range R, (2 : ℝ) ^ ((j : ℝ) * γ)
      ≤ (2 : ℝ) ^ γ * (((2 : ℝ) ^ ((R : ℝ) * γ) - 1) / ((2 : ℝ) ^ γ - 1)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ (2 : ℝ) ^ γ * ((2 : ℝ) ^ ((R : ℝ) * γ) / ((2 : ℝ) ^ γ - 1)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by linarith) h2sub.le) (by positivity)
    _ = (2 : ℝ) ^ γ / ((2 : ℝ) ^ γ - 1) * (2 : ℝ) ^ ((R : ℝ) * γ) := by ring

end DiscreteHardy

end GreedyBasis
