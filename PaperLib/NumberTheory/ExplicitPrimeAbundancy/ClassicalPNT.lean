module

public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroFree
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Prime Number Theorem with Sub-Exponential Error Term

This module proves the classical de la Vallée Poussin form of the Prime Number Theorem with error
term $O(x \exp(-c \sqrt{\log x}))$ for Chebyshev's functions $\psi(x)$ and $\vartheta(x)$, together
with the Cesàro-weighted prime sum
$$\sum_{p \le x} \Bigl(1 - \frac{p}{x}\Bigr) \log p = \frac{1}{x} \int_1^x \vartheta(t)\,dt
  = \frac{x}{2} + O\bigl(x \exp(-c \sqrt{\log x})\bigr).$$

The argument uses only standard Lean axioms: combining the truncated explicit formula
(`RiemannZeta.exists_psi_truncated_explicit_formula`), the Vinogradov-type zero-free region
(`RiemannZeta.exists_vinogradov_zero_free_region`), and the global zero-counting bound
(`RiemannZeta.exists_zetaZeroCount_zero_le`) at truncation height
$T = \exp(\sqrt{\log x_1})$ yields $|\psi(x) - x| \le C x \exp(-c \sqrt{\log x})$ for all
$x \ge 2$. Transferring via $|\psi(x) - \vartheta(x)| \le C_0 \sqrt{x}$ gives the corresponding
bound for $\vartheta(x)$, and integrating over $[1, x]$ with a split at $\sqrt{x}$ gives the
bound for `Chebyshev.weightedTheta`.

## Main declarations

- `Chebyshev.weightedTheta`: the Cesàro-weighted sum $\sum_{p \le x} (1 - p / x) \log p$, with
  `Chebyshev.weightedTheta_def`, `Chebyshev.weightedTheta_of_lt_two`,
  `Chebyshev.weightedTheta_of_le_two`, `Chebyshev.weightedTheta_nonneg`,
  `Chebyshev.weightedTheta_pos`, `Chebyshev.weightedTheta_mono`, and
  `Chebyshev.weightedTheta_le_theta`
- `Chebyshev.integral_theta_eq_sum` and `Chebyshev.weightedTheta_eq_inv_mul_integral_theta`:
  exact integral representation $x^{-1} \int_1^x \vartheta(t)\,dt$ for $x \ge 1$
- `Chebyshev.exists_abs_psi_sub_self_le_exp_sqrt_log`: classical PNT error bound for $\psi(x)$
- `Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log`: classical PNT error bound for
  $\vartheta(x)$
- `Chebyshev.exists_abs_weightedTheta_sub_half_le_exp_sqrt_log`: classical PNT error bound for
  `Chebyshev.weightedTheta`
- `Chebyshev.exists_classical_pnt_bounds`: simultaneous uniform $(c, C)$ for $\psi(x)$,
  $\vartheta(x)$, and `Chebyshev.weightedTheta`
- `Chebyshev.tendsto_weightedTheta_div_self_atTop`, `Chebyshev.exists_theta_ge_half_self`, and
  `Chebyshev.exists_weightedTheta_ge_quarter_self`: asymptotic ratio and quantitative lower bounds
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Topology

namespace Chebyshev

/-! ### Cesàro-Weighted Chebyshev First Function and Integral Identity -/

/-- The Cesàro-weighted Chebyshev first function `∑_{p ≤ x} (1 - p / x) log p`, summing over all
prime numbers `p ≤ ⌊x⌋₊`. -/
noncomputable def weightedTheta (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 - (p : ℝ) / x) * Real.log p

/-- Unfolded sum formula for `Chebyshev.weightedTheta`. -/
theorem weightedTheta_def (x : ℝ) :
    weightedTheta x = ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 - (p : ℝ) / x) * Real.log p :=
  rfl

/-- Every prime `p ≤ ⌊x⌋₊` satisfies `(p : ℝ) ≤ x`. -/
private lemma cast_le_of_mem_filter_Iic_prime {x : ℝ} {p : ℕ}
    (hp : p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime) : (p : ℝ) ≤ x := by
  obtain ⟨hp_le, hp_prime⟩ := Finset.mem_filter.mp hp
  have hp_iic : p ≤ ⌊x⌋₊ := Finset.mem_Iic.mp hp_le
  have hx_nn : 0 ≤ x := by
    by_contra hlt
    push Not at hlt
    have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hlt.le
    have hp2 : 2 ≤ p := hp_prime.two_le
    omega
  exact (Nat.cast_le.mpr hp_iic).trans (Nat.floor_le hx_nn)

/-- `Chebyshev.weightedTheta x = 0` for all `x < 2`, since no prime satisfies `p ≤ x`. -/
theorem weightedTheta_of_lt_two {x : ℝ} (hx : x < 2) : weightedTheta x = 0 := by
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hpx : (p : ℝ) ≤ x := cast_le_of_mem_filter_Iic_prime hp
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.two_le
  linarith

/-- `Chebyshev.weightedTheta x = 0` for all `x ≤ 2` (at `x = 2`, the weight `1 - 2 / 2` vanishes).
-/
theorem weightedTheta_of_le_two {x : ℝ} (hx : x ≤ 2) : weightedTheta x = 0 := by
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hpx : (p : ℝ) ≤ x := cast_le_of_mem_filter_Iic_prime hp
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.two_le
  have hpx2 : x = 2 ∧ (p : ℝ) = 2 := ⟨by linarith, by linarith⟩
  rw [hpx2.1, hpx2.2, div_self two_ne_zero, sub_self, zero_mul]

/-- `Chebyshev.weightedTheta 0 = 0`. -/
@[simp, grind =]
theorem weightedTheta_zero : weightedTheta 0 = 0 :=
  weightedTheta_of_lt_two zero_lt_two

/-- `Chebyshev.weightedTheta 1 = 0`. -/
@[simp, grind =]
theorem weightedTheta_one : weightedTheta 1 = 0 :=
  weightedTheta_of_lt_two one_lt_two

/-- `Chebyshev.weightedTheta 2 = 0`. -/
@[simp, grind =]
theorem weightedTheta_two : weightedTheta 2 = 0 :=
  weightedTheta_of_le_two le_rfl

/-- `Chebyshev.weightedTheta x` is nonnegative for every real `x`. -/
theorem weightedTheta_nonneg (x : ℝ) : 0 ≤ weightedTheta x := by
  refine Finset.sum_nonneg fun p hp ↦ ?_
  have hpx : (p : ℝ) ≤ x := cast_le_of_mem_filter_Iic_prime hp
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp_prime.two_le
  have hx_pos : 0 < x := by linarith
  have hdiv : (p : ℝ) / x ≤ 1 := (div_le_one hx_pos).mpr hpx
  exact mul_nonneg (sub_nonneg.mpr hdiv) (Real.log_nonneg (by linarith))

/-- `Chebyshev.weightedTheta x` is strictly positive whenever `2 < x`. -/
theorem weightedTheta_pos {x : ℝ} (hx : 2 < x) : 0 < weightedTheta x := by
  have hx_pos : 0 < x := by linarith
  have h2_mem : 2 ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime := by
    rw [Finset.mem_filter, Finset.mem_Iic]
    exact ⟨(Nat.le_floor_iff hx_pos.le).mpr (by exact_mod_cast hx.le), Nat.prime_two⟩
  refine Finset.sum_pos' (fun p hp ↦ ?_) ⟨2, h2_mem, ?_⟩
  · have hpx : (p : ℝ) ≤ x := cast_le_of_mem_filter_Iic_prime hp
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.two_le
    exact mul_nonneg (sub_nonneg.mpr ((div_le_one hx_pos).mpr hpx)) (Real.log_nonneg (by linarith))
  · have hdiv : ((2 : ℕ) : ℝ) / x < 1 := (div_lt_one hx_pos).mpr (by exact_mod_cast hx)
    exact mul_pos (sub_pos.mpr hdiv) (Real.log_pos (by norm_num))

/-- `Chebyshev.weightedTheta` is monotone on `ℝ`. -/
theorem weightedTheta_mono : Monotone weightedTheta := by
  intro x y hxy
  rcases lt_or_ge x 2 with hx2 | hx2
  · rw [weightedTheta_of_lt_two hx2]
    exact weightedTheta_nonneg y
  · have hx_pos : 0 < x := by linarith
    have hy_pos : 0 < y := by linarith
    have hsub : (Finset.Iic ⌊x⌋₊).filter Nat.Prime ⊆ (Finset.Iic ⌊y⌋₊).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Iic_subset_Iic.mpr (Nat.floor_mono hxy))
    calc weightedTheta x
        ≤ ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 - (p : ℝ) / y) * Real.log p := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.two_le
          have hdiv : (p : ℝ) / y ≤ (p : ℝ) / x :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg p) hx_pos hxy
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by linarith))
      _ ≤ weightedTheta y := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_
          have hpy : (p : ℝ) ≤ y := cast_le_of_mem_filter_Iic_prime hp
          have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.two_le
          exact mul_nonneg (sub_nonneg.mpr ((div_le_one hy_pos).mpr hpy))
            (Real.log_nonneg (by linarith))

/-- `Chebyshev.weightedTheta x ≤ Chebyshev.theta x` for all `x : ℝ`. -/
theorem weightedTheta_le_theta (x : ℝ) : weightedTheta x ≤ Chebyshev.theta x := by
  rcases lt_or_ge x 2 with hx2 | hx2
  · rw [weightedTheta_of_lt_two hx2, Chebyshev.theta_eq_zero_of_lt_two hx2]
  · have hx_pos : 0 < x := by linarith
    have hset : Finset.Iic ⌊x⌋₊ = Finset.Icc 0 ⌊x⌋₊ := by
      ext p; simp
    rw [weightedTheta_def, hset, Chebyshev.theta_eq_sum_Icc]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.two_le
    have hw : 1 - (p : ℝ) / x ≤ 1 := sub_le_self _ (by positivity)
    calc (1 - (p : ℝ) / x) * Real.log p ≤ 1 * Real.log p :=
          mul_le_mul_of_nonneg_right hw (Real.log_nonneg (by linarith))
      _ = Real.log p := one_mul _

/-- Step-indicator integral `∫ t in 1..x, (if a ≤ t then c else 0) = (x - a) * c` for
`1 ≤ a ≤ x` and `0 ≤ c`. -/
private lemma integral_ite_le_eq {a x c : ℝ} (ha : 1 ≤ a) (hax : a ≤ x) (hc : 0 ≤ c) :
    (∫ t in (1 : ℝ)..x, if a ≤ t then c else 0) = (x - a) * c := by
  have hmono : Monotone (fun t : ℝ ↦ if a ≤ t then c else 0) := by
    intro u v huv
    dsimp only
    split_ifs with hu hv hv
    · exact le_rfl
    · exact absurd (hu.trans huv) hv
    · exact hc
    · exact le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hmono.intervalIntegrable (a := 1) (b := a)) (hmono.intervalIntegrable (a := a) (b := x))]
  have hleft : (∫ t in (1 : ℝ)..a, if a ≤ t then c else 0) = 0 := by
    rw [intervalIntegral.integral_of_le ha, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hzero : Set.EqOn (fun t : ℝ ↦ if a ≤ t then c else 0) (fun _ ↦ (0 : ℝ)) (Set.Ioo 1 a) :=
      fun t ht ↦ ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr ht.2 h))
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hzero, MeasureTheory.integral_zero]
  have hright : (∫ t in a..x, if a ≤ t then c else 0) = (x - a) * c := by
    have hcongr : (∫ t in a..x, if a ≤ t then c else 0) = ∫ _ in a..x, c := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hax] at ht
      exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht.1))
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  rw [hleft, hright, zero_add]

/-- Exact sum formula for the integral of `Chebyshev.theta`: for all `x ≥ 1`,
`∫ t in 1..x, Chebyshev.theta t = ∑_{p ≤ x} (x - p) log p`. -/
theorem integral_theta_eq_sum {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, Chebyshev.theta t =
      ∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (x - (p : ℝ)) * Real.log p := by
  set S : Finset ℕ := (Finset.Iic ⌊x⌋₊).filter Nat.Prime
  have hmono_p : ∀ p ∈ S, Monotone (fun t : ℝ ↦ if (p : ℝ) ≤ t then Real.log p else 0) := by
    intro p hp u v huv
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
    dsimp only
    split_ifs with hu hv hv
    · exact le_rfl
    · exact absurd (hu.trans huv) hv
    · exact Real.log_nonneg hp1
    · exact le_rfl
  have hcongr : ∫ t in (1 : ℝ)..x, Chebyshev.theta t =
      ∫ t in (1 : ℝ)..x, ∑ p ∈ S, if (p : ℝ) ≤ t then Real.log p else 0 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hfilter : (Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime =
        S.filter (fun p : ℕ ↦ (p : ℝ) ≤ t) := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_Icc, zero_le, true_and, Finset.mem_Iic]
      constructor
      · rintro ⟨hpt, hp⟩
        exact ⟨⟨hpt.trans (Nat.floor_mono ht.2), hp⟩, (Nat.le_floor_iff ht0).mp hpt⟩
      · rintro ⟨⟨_, hp⟩, hpt⟩
        exact ⟨(Nat.le_floor_iff ht0).mpr hpt, hp⟩
    rw [Chebyshev.theta_eq_sum_Icc, hfilter, Finset.sum_filter]
  have hsum_int : ∀ T : Finset ℕ, (∀ p ∈ T, p ∈ S) →
      IntervalIntegrable (fun t : ℝ ↦ ∑ p ∈ T, if (p : ℝ) ≤ t then Real.log p else 0)
        volume 1 x ∧
      (∫ t in (1 : ℝ)..x, ∑ p ∈ T, if (p : ℝ) ≤ t then Real.log p else 0) =
        ∑ p ∈ T, ∫ t in (1 : ℝ)..x, if (p : ℝ) ≤ t then Real.log p else 0 := by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, intervalIntegral.integral_zero, and_true]
      exact intervalIntegrable_const
    | @insert a T ha ih =>
      have haS : a ∈ S := hT a (Finset.mem_insert_self a T)
      have hTS : ∀ p ∈ T, p ∈ S := fun p hp ↦ hT p (Finset.mem_insert_of_mem hp)
      obtain ⟨hT_int, hT_eq⟩ := ih hTS
      have ha_int : IntervalIntegrable
          (fun t : ℝ ↦ if (a : ℝ) ≤ t then Real.log a else 0) volume 1 x :=
        (hmono_p a haS).intervalIntegrable
      have hsum_fn : (fun t : ℝ ↦ ∑ p ∈ insert a T, if (p : ℝ) ≤ t then Real.log p else 0) =
          fun t : ℝ ↦ (if (a : ℝ) ≤ t then Real.log a else 0) +
            ∑ p ∈ T, if (p : ℝ) ≤ t then Real.log p else 0 := by
        ext t; exact Finset.sum_insert ha
      rw [hsum_fn]
      refine ⟨ha_int.add hT_int, ?_⟩
      rw [intervalIntegral.integral_add ha_int hT_int, hT_eq, Finset.sum_insert ha]
  rw [hcongr, (hsum_int S fun _ h ↦ h).2]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
  have hpx : (p : ℝ) ≤ x := cast_le_of_mem_filter_Iic_prime hp
  exact integral_ite_le_eq hp1 hpx (Real.log_nonneg hp1)

/-- Exact integral identity for the Cesàro-weighted Chebyshev function: for all `x ≥ 1`,
`Chebyshev.weightedTheta x = x⁻¹ * ∫ t in 1..x, Chebyshev.theta t`. -/
theorem weightedTheta_eq_inv_mul_integral_theta {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.weightedTheta x = x⁻¹ * ∫ t in (1 : ℝ)..x, Chebyshev.theta t := by
  have hx0 : x ≠ 0 := by linarith
  rw [integral_theta_eq_sum hx, Finset.mul_sum, weightedTheta_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  field_simp [hx0]

/-! ### Elementary Analytic Helpers for Sub-Exponential Error Terms -/

/-- `Chebyshev.psi` is invariant under replacing `u` by `⌊u⌋₊ + 1 / 2`. -/
private lemma psi_floor_add_half_eq (u : ℝ) :
    Chebyshev.psi ((Nat.floor u : ℝ) + 1 / 2) = Chebyshev.psi u := by
  have hfl : Nat.floor ((Nat.floor u : ℝ) + 1 / 2) = Nat.floor u := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_psi_coe_floor u, hfl]

/-- Every zero of `riemannZeta` is bounded uniformly away from `0`. -/
private lemma exists_norm_ge_of_riemannZeta_eq_zero :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → r₀ ≤ ‖ρ‖ := by
  have hcont : ContinuousAt riemannZeta 0 :=
    (differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).continuousAt
  have hne : riemannZeta 0 ≠ 0 := by
    rw [riemannZeta_zero]
    norm_num
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hne)
  refine ⟨r₀, hr₀, fun ρ hρ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hball (by simpa [dist_eq_norm] using hlt) hρ

/-- Elementary sub-exponential decay: for any `a > 0`, `γ > 0`, `B : ℝ`, and `ε > 0`, there exists
`X₁ ≥ 3` such that `(Real.log x) ^ B * Real.exp (-a * (Real.log x) ^ γ) ≤ ε` for all `x ≥ X₁`. -/
private lemma exists_log_rpow_mul_exp_neg_rpow_le {a γ B ε : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ X₁ : ℝ, 3 ≤ X₁ ∧ ∀ x : ℝ, X₁ ≤ x →
      (Real.log x) ^ B * Real.exp (-a * (Real.log x) ^ γ) ≤ ε := by
  set k : ℕ := Nat.ceil (B / γ) + 1
  have hkγ : B + γ ≤ (k : ℝ) * γ := by
    have h1 : B / γ ≤ (Nat.ceil (B / γ) : ℝ) := Nat.le_ceil _
    have h2 : B ≤ (Nat.ceil (B / γ) : ℝ) * γ := (div_le_iff₀ hγ).mp h1
    dsimp only [k]; push_cast; nlinarith
  set M : ℝ := (k.factorial : ℝ) / a ^ k
  have hM_pos : 0 < M := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos ha k)
  set U₀ : ℝ := max 2 ((M / ε) ^ (1 / γ) + 1)
  have hU₀_ge2 : 2 ≤ U₀ := le_max_left _ _
  refine ⟨Real.exp U₀, by linarith [Real.add_one_le_exp U₀], fun x hx ↦ ?_⟩
  set u : ℝ := Real.log x
  have hu_ge : U₀ ≤ u := by
    have h1 := Real.log_le_log (Real.exp_pos U₀) hx
    rwa [Real.log_exp] at h1
  have hu_ge1 : 1 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  have hexp_le : Real.exp (-a * u ^ γ) ≤ M * u ^ (-((k : ℝ) * γ)) := by
    have hpow := Real.pow_div_factorial_le_exp (a * u ^ γ) (by positivity) k
    rw [mul_pow, ← Real.rpow_natCast (u ^ γ), ← Real.rpow_mul hu_pos.le,
      mul_comm γ (k : ℝ)] at hpow
    rw [show -a * u ^ γ = -(a * u ^ γ) by ring, Real.exp_neg, Real.rpow_neg hu_pos.le,
      ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    rw [show M = (k.factorial : ℝ) / a ^ k from rfl, div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos ha k)]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hpow
    linarith
  have hu_pow_le : u ^ B * u ^ (-((k : ℝ) * γ)) ≤ u ^ (-γ) := by
    rw [← Real.rpow_add hu_pos]
    exact Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith)
  have hM_uγ : M * u ^ (-γ) ≤ ε := by
    have h1 : (M / ε) ^ (1 / γ) ≤ u := by
      have : (M / ε) ^ (1 / γ) + 1 ≤ U₀ := le_max_right _ _
      linarith
    have h2 : M / ε ≤ u ^ γ := by
      calc M / ε = ((M / ε) ^ (1 / γ)) ^ γ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
        _ ≤ u ^ γ := Real.rpow_le_rpow (by positivity) h1 hγ.le
    rw [Real.rpow_neg hu_pos.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h3 := (div_le_iff₀ hε).mp h2
    linarith
  calc u ^ B * Real.exp (-a * u ^ γ)
      ≤ u ^ B * (M * u ^ (-((k : ℝ) * γ))) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = M * (u ^ B * u ^ (-((k : ℝ) * γ))) := by ring
    _ ≤ M * u ^ (-γ) := mul_le_mul_of_nonneg_left hu_pow_le hM_pos.le
    _ ≤ ε := hM_uγ

/-- Completing the square compares `√x` with `x * exp (-c * √(log x))` for all `x ≥ 1` and any
`c : ℝ`. -/
private lemma sqrt_le_exp_mul_self_mul_exp_neg_sqrt_log (c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt x ≤ Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  set s : ℝ := Real.sqrt (Real.log x)
  have hs_sq : s ^ 2 = Real.log x := Real.sq_sqrt hlog_nn
  have hlhs : Real.sqrt x = Real.exp (s ^ 2 / 2) := by
    rw [hs_sq, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]
    congr 1; ring
  have hrhs : Real.exp (c ^ 2 / 2) * x * Real.exp (-c * s) =
      Real.exp (c ^ 2 / 2 + s ^ 2 - c * s) := by
    conv_lhs => rw [← Real.exp_log hx_pos, ← hs_sq]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hlhs, hrhs]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s - c)])

/-- Zero-sum estimate at truncation height `T = exp (√(log x₁))` using a sub-logarithmic
zero-free region `1 - c_zf / (log (|Im ρ| + 3)) ^ α` with `0 < α < 1`. -/
private lemma norm_zetaZeroSum_le_mul_exp_neg_half_sqrt_log
    {c_zf α C₀ r₀ x₁ T' : ℝ}
    (hc_zf : 0 < c_zf) (hα_pos : 0 < α)
    (hzf : ∀ s : ℂ, 1 - c_zf / (Real.log (|s.im| + 3)) ^ α ≤ s.re → riemannZeta s ≠ 0)
    (hC₀ : 0 < C₀)
    (hzero : ∀ T : ℝ, 2 ≤ T → (RiemannZeta.zetaZeroCount 0 T : ℝ) ≤ C₀ * T * Real.log T)
    (hr₀ : 0 < r₀) (hnorm_ρ : ∀ ρ : ℂ, riemannZeta ρ = 0 → r₀ ≤ ‖ρ‖)
    (hx₁_ge1 : 1 ≤ x₁)
    (hlog_ge9 : 9 ≤ Real.log x₁)
    (hT'_lo : Real.exp (Real.sqrt (Real.log x₁)) ≤ T')
    (hT'_hi : T' ≤ Real.exp (Real.sqrt (Real.log x₁)) + 1)
    (habsorb : 3 ≤ (c_zf / (2 : ℝ) ^ α) * (Real.log x₁) ^ ((1 - α) / 2))
    (hdecay : (Real.log x₁) ^ (1 / 2 : ℝ) *
      Real.exp (-((c_zf / (2 : ℝ) ^ α) / 2) * (Real.log x₁) ^ (1 - α / 2)) ≤ r₀ / (4 * C₀)) :
    ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ ≤
      x₁ * Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x₁)) := by
  set u : ℝ := Real.log x₁
  set s : ℝ := Real.sqrt u
  set T : ℝ := Real.exp s
  set a₀ : ℝ := c_zf / (2 : ℝ) ^ α
  set β : ℝ := 1 - α / 2
  have ha₀_pos : 0 < a₀ := div_pos hc_zf (Real.rpow_pos_of_pos two_pos α)
  have hu_pos : 0 < u := by linarith
  have hs_ge3 : 3 ≤ s := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hlog_ge9
  have hx₁_pos : 0 < x₁ := by linarith
  have hT_ge4 : 4 ≤ T := by dsimp only [T]; linarith [Real.add_one_le_exp s]
  have hT'_ge2 : 2 ≤ T' := by linarith
  have hT'3_le : T' + 3 ≤ Real.exp (2 * s) := by
    have h2_le_T : 2 ≤ T := by linarith
    have hmul : 2 * T ≤ T * T := mul_le_mul_of_nonneg_right h2_le_T (by positivity)
    have hTT : T * T = Real.exp (2 * s) := by
      dsimp only [T]; rw [← Real.exp_add, two_mul]
    linarith
  have hterm : ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
      ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ ≤
        (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((x₁ / r₀) * Real.exp (-a₀ * u ^ β)) := by
    intro ρ hρ
    obtain ⟨hζ, _, _, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
    have hρ_lt : ρ.re < 1 - c_zf / (Real.log (|ρ.im| + 3)) ^ α := by
      by_contra hge; push Not at hge; exact hzf ρ hge hζ
    have hlog_im_pos : 0 < Real.log (|ρ.im| + 3) :=
      Real.log_pos (by linarith [abs_nonneg ρ.im])
    have hlog_im_le : Real.log (|ρ.im| + 3) ≤ 2 * u ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.log (|ρ.im| + 3)
          ≤ Real.log (Real.exp (2 * s)) :=
            Real.log_le_log (by linarith [abs_nonneg ρ.im]) (by linarith)
        _ = 2 * s := Real.log_exp (2 * s)
    have hpow_le : (Real.log (|ρ.im| + 3)) ^ α ≤ (2 : ℝ) ^ α * u ^ (α / 2) := by
      calc (Real.log (|ρ.im| + 3)) ^ α
          ≤ (2 * u ^ (1 / 2 : ℝ)) ^ α := Real.rpow_le_rpow hlog_im_pos.le hlog_im_le hα_pos.le
        _ = (2 : ℝ) ^ α * (u ^ (1 / 2 : ℝ)) ^ α :=
            Real.mul_rpow two_pos.le (Real.rpow_nonneg hu_pos.le _)
        _ = (2 : ℝ) ^ α * u ^ (α / 2) := by
            rw [← Real.rpow_mul hu_pos.le]; congr 2; ring
    have hre_sub : ρ.re - 1 ≤ -a₀ / u ^ (α / 2) := by
      have hdiv : a₀ / u ^ (α / 2) ≤ c_zf / (Real.log (|ρ.im| + 3)) ^ α := by
        rw [show a₀ / u ^ (α / 2) = c_zf / ((2 : ℝ) ^ α * u ^ (α / 2)) by
          dsimp only [a₀]; rw [div_div]]
        exact div_le_div_of_nonneg_left hc_zf.le (Real.rpow_pos_of_pos hlog_im_pos α) hpow_le
      rw [neg_div]; linarith
    have hx_pow : x₁ ^ ρ.re ≤ x₁ * Real.exp (-a₀ * u ^ β) := by
      have hsplit : x₁ ^ ρ.re = x₁ * x₁ ^ (ρ.re - 1) := by
        conv_lhs => rw [show ρ.re = 1 + (ρ.re - 1) by ring]
        rw [Real.rpow_add hx₁_pos, Real.rpow_one]
      have hmon : x₁ ^ (ρ.re - 1) ≤ x₁ ^ (-a₀ / u ^ (α / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hx₁_ge1 hre_sub
      have hexp_eq : x₁ ^ (-a₀ / u ^ (α / 2)) = Real.exp (-a₀ * u ^ β) := by
        rw [Real.rpow_def_of_pos hx₁_pos]
        congr 1
        have hdiv_pow : u / u ^ (α / 2) = u ^ β := by
          dsimp only [β]; rw [Real.rpow_sub hu_pos, Real.rpow_one]
        calc u * (-a₀ / u ^ (α / 2)) = -a₀ * (u / u ^ (α / 2)) := by ring
          _ = -a₀ * u ^ β := by rw [hdiv_pow]
      rw [hsplit, ← hexp_eq]
      exact mul_le_mul_of_nonneg_left hmon hx₁_pos.le
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hx₁_pos]
    calc (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ ρ.re / ‖ρ‖
        ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) * (x₁ * Real.exp (-a₀ * u ^ β)) / r₀ := by
          gcongr; exact hnorm_ρ ρ hζ
      _ = (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((x₁ / r₀) * Real.exp (-a₀ * u ^ β)) := by ring
  have hcount : (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T', (RiemannZeta.zetaZeroOrder ρ : ℝ)) ≤
      4 * C₀ * s * Real.exp s := by
    rw [(Nat.cast_sum (RiemannZeta.zetaZerosInBox 0 T') RiemannZeta.zetaZeroOrder).symm]
    have hlogT'_le : Real.log T' ≤ 2 * s := by
      calc Real.log T' ≤ Real.log (Real.exp (2 * s)) := Real.log_le_log (by linarith) (by linarith)
        _ = 2 * s := Real.log_exp (2 * s)
    have hT'_le_2T : T' ≤ 2 * T := by linarith
    calc (RiemannZeta.zetaZeroCount 0 T' : ℝ)
        ≤ C₀ * T' * Real.log T' := hzero T' hT'_ge2
      _ ≤ C₀ * (2 * T) * (2 * s) := by gcongr; exact Real.log_nonneg (by linarith)
      _ = 4 * C₀ * s * Real.exp s := by dsimp only [T]; ring
  have hexp_split : Real.exp s * Real.exp (-a₀ * u ^ β) ≤
      Real.exp (-(a₀ / 2) * u ^ β) * Real.exp (-(1 / 2 : ℝ) * s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have huβ_eq : u ^ β = s * u ^ ((1 - α) / 2) := by
      rw [show s = u ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow u, ← Real.rpow_add hu_pos]
      congr 1; dsimp only [β]; ring
    have h3s : 3 * s ≤ a₀ * u ^ β := by
      rw [huβ_eq]
      calc 3 * s ≤ (a₀ * u ^ ((1 - α) / 2)) * s :=
            mul_le_mul_of_nonneg_right habsorb (by linarith)
        _ = a₀ * (s * u ^ ((1 - α) / 2)) := by ring
    linarith
  have hcoef : (4 * C₀ / r₀) * s * Real.exp (-(a₀ / 2) * u ^ β) ≤ 1 := by
    rw [show s = u ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow u]
    have hmul := mul_le_mul_of_nonneg_left hdecay (by positivity : (0 : ℝ) ≤ 4 * C₀ / r₀)
    have hcan : (4 * C₀ / r₀) * (r₀ / (4 * C₀)) = 1 := by field_simp [hr₀.ne', hC₀.ne']
    linarith
  calc ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖
      ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((x₁ / r₀) * Real.exp (-a₀ * u ^ β)) :=
        Finset.sum_le_sum hterm
    _ = (∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T', (RiemannZeta.zetaZeroOrder ρ : ℝ)) *
          ((x₁ / r₀) * Real.exp (-a₀ * u ^ β)) := (Finset.sum_mul ..).symm
    _ ≤ (4 * C₀ * s * Real.exp s) * ((x₁ / r₀) * Real.exp (-a₀ * u ^ β)) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = (x₁ * (4 * C₀ / r₀) * s) * (Real.exp s * Real.exp (-a₀ * u ^ β)) := by ring
    _ ≤ (x₁ * (4 * C₀ / r₀) * s) *
          (Real.exp (-(a₀ / 2) * u ^ β) * Real.exp (-(1 / 2 : ℝ) * s)) :=
        mul_le_mul_of_nonneg_left hexp_split (by positivity)
    _ = ((4 * C₀ / r₀) * s * Real.exp (-(a₀ / 2) * u ^ β)) *
          (x₁ * Real.exp (-(1 / 2 : ℝ) * s)) := by ring
    _ ≤ 1 * (x₁ * Real.exp (-(1 / 2 : ℝ) * s)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = x₁ * Real.exp (-(1 / 2 : ℝ) * s) := one_mul _

/-! ### Classical PNT Bounds for `Chebyshev.psi`, `Chebyshev.theta`, and `weightedTheta` -/

/-- Compact-regime bound on `|Chebyshev.psi x - x|` for `2 ≤ x ≤ X₀`. -/
private lemma abs_psi_sub_self_le_of_le {x X₀ : ℝ} (hx2 : 2 ≤ x) (hxX : x ≤ X₀) :
    |Chebyshev.psi x - x| ≤
      ((Real.log 4 + 5) * Real.exp ((1 / 4 : ℝ) * Real.sqrt (Real.log X₀))) *
        x * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have habs_lin : |Chebyshev.psi x - x| ≤ (Real.log 4 + 5) * x := by
    have := Chebyshev.psi_le_const_mul_self hx_pos.le
    have := Chebyshev.psi_nonneg x
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log X₀) :=
    Real.sqrt_le_sqrt (Real.log_le_log hx_pos hxX)
  have hone_le : 1 ≤ Real.exp ((1 / 4 : ℝ) * Real.sqrt (Real.log X₀)) *
      Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
  calc |Chebyshev.psi x - x|
      ≤ ((Real.log 4 + 5) * x) * 1 := by rw [mul_one]; exact habs_lin
    _ ≤ ((Real.log 4 + 5) * x) * (Real.exp ((1 / 4 : ℝ) * Real.sqrt (Real.log X₀)) *
          Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x))) :=
        mul_le_mul_of_nonneg_left hone_le (by positivity)
    _ = ((Real.log 4 + 5) * Real.exp ((1 / 4 : ℝ) * Real.sqrt (Real.log X₀))) *
          x * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) := by ring

/-- Compares `exp (-(1 / 2) * √(log x₁))` with `exp (-(1 / 4) * √(log x))` when `x / 2 ≤ x₁`
and `9 ≤ log x₁`. -/
private lemma exp_neg_half_sqrt_log_le_quarter {x x₁ : ℝ}
    (hx2 : 2 ≤ x) (hge : x / 2 ≤ x₁) (hu9 : 9 ≤ Real.log x₁) :
    Real.exp (-(1 / 2 : ℝ) * Real.sqrt (Real.log x₁)) ≤
      Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
  have h1 : Real.log x - Real.log 2 ≤ Real.log x₁ := by
    rw [← Real.log_div hx_pos.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) hge
  have hsqrt_cmp : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt (Real.log x₁) := by
    calc Real.sqrt (Real.log x) / 2
        = Real.sqrt (Real.log x / 4) := by
          rw [Real.sqrt_div (Real.log_nonneg (by linarith)),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (Real.log x₁) :=
          Real.sqrt_le_sqrt (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)])
  exact Real.exp_le_exp.mpr (by linarith)

/-- Classical Prime Number Theorem for Chebyshev's second function `ψ`: there exist absolute
constants `c > 0` and `C > 0` such that
`|Chebyshev.psi x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))` for all `x ≥ 2`. -/
theorem exists_abs_psi_sub_self_le_exp_sqrt_log :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨C_exp, hC_exp, hexp⟩ := RiemannZeta.exists_psi_truncated_explicit_formula
  obtain ⟨c_zf, α, hc_zf, hα_pos, hα_lt1, hzf⟩ := RiemannZeta.exists_vinogradov_zero_free_region
  obtain ⟨C₀, hC₀, hzero⟩ := RiemannZeta.exists_zetaZeroCount_zero_le
  obtain ⟨r₀, hr₀, hnorm_ρ⟩ := exists_norm_ge_of_riemannZeta_eq_zero
  set a₀ : ℝ := c_zf / (2 : ℝ) ^ α
  have ha₀_pos : 0 < a₀ := div_pos hc_zf (Real.rpow_pos_of_pos two_pos α)
  have hδ_pos : 0 < (1 - α) / 2 := by linarith
  have hβ_pos : 0 < 1 - α / 2 := by linarith
  obtain ⟨X₁, _, hX₁⟩ := exists_log_rpow_mul_exp_neg_rpow_le
    (a := 1 / 2) (γ := 1 / 2) (B := 2) (ε := 1) (by norm_num) (by norm_num) zero_lt_one
  obtain ⟨X₂, _, hX₂⟩ := exists_log_rpow_mul_exp_neg_rpow_le
    (a := a₀ / 2) (γ := 1 - α / 2) (B := 1 / 2) (ε := r₀ / (4 * C₀))
    (by positivity) hβ_pos (by positivity)
  set U_abs : ℝ := max 9 ((3 / a₀) ^ (1 / ((1 - α) / 2)))
  set X₀ : ℝ := 2 * max (Real.exp U_abs) (max X₁ X₂)
  have hX₀_ge18 : 18 ≤ X₀ := by
    have h9 : (9 : ℝ) ≤ Real.exp U_abs := by
      have hU : (9 : ℝ) ≤ U_abs := le_max_left _ _
      linarith [Real.add_one_le_exp U_abs]
    have h2 : Real.exp U_abs ≤ max (Real.exp U_abs) (max X₁ X₂) := le_max_left _ _
    dsimp only [X₀]; linarith
  set C_large : ℝ := 4 * C_exp + 4
  set C_small : ℝ := (Real.log 4 + 5) * Real.exp ((1 / 4 : ℝ) * Real.sqrt (Real.log X₀))
  set C : ℝ := max C_large C_small
  refine ⟨1 / 4, C, by norm_num, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x hx2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  rcases le_or_gt X₀ x with hx_big | hx_small
  · set m : ℕ := Nat.floor x
    set x₁ : ℝ := (m : ℝ) + 1 / 2
    have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hm_gt : x - 1 < (m : ℝ) := Nat.sub_one_lt_floor x
    have hx₁_sub : |x₁ - x| ≤ 1 := abs_le.mpr ⟨by dsimp only [x₁]; linarith,
      by dsimp only [x₁]; linarith⟩
    have hx₁_ge_half : x / 2 ≤ x₁ := by dsimp only [x₁]; linarith
    have hx₁_le_two : x₁ ≤ 2 * x := by dsimp only [x₁]; linarith
    have hx₁_pos : 0 < x₁ := by linarith
    have hm_ge2 : 2 ≤ m := Nat.le_floor (by norm_num; linarith)
    have hx₁_ge_max : max (Real.exp U_abs) (max X₁ X₂) ≤ x₁ := by
      dsimp only [X₀] at hx_big; linarith
    have hx₁_U : U_abs ≤ Real.log x₁ := by
      have h := Real.log_le_log (Real.exp_pos U_abs) ((le_max_left _ _).trans hx₁_ge_max)
      rwa [Real.log_exp] at h
    set u : ℝ := Real.log x₁
    set s : ℝ := Real.sqrt u
    set T : ℝ := Real.exp s
    have hu_ge9 : 9 ≤ u := (le_max_left _ _).trans hx₁_U
    have hu_pos : 0 < u := by linarith
    have hs_ge3 : 3 ≤ s := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hu_ge9
    have hs_sq : s ^ 2 = u := Real.sq_sqrt hu_pos.le
    have hT_ge2 : 2 ≤ T := by dsimp only [T]; linarith [Real.add_one_le_exp s]
    have hT_le_half : T ≤ x₁ / 2 := by
      have h2e : 2 * Real.exp s ≤ Real.exp u := by
        have h2 : (2 : ℝ) ≤ Real.exp (u - s) := by
          linarith [Real.add_one_le_exp (u - s), show 6 ≤ u - s by nlinarith]
        calc 2 * Real.exp s ≤ Real.exp (u - s) * Real.exp s :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos s).le
          _ = Real.exp u := by rw [← Real.exp_add, sub_add_cancel]
      rw [Real.exp_log hx₁_pos] at h2e; dsimp only [T]; linarith
    have hT1_le_m : T + 1 ≤ (m : ℝ) := by dsimp only [x₁] at hx₁_ge_half hT_le_half; linarith
    obtain ⟨T', hT'_lo, hT'_hi, hformula⟩ := hexp T hT_ge2
    have hform := hformula m hm_ge2 hT1_le_m
    change ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) +
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ ≤
        C_exp * (x₁ * u ^ 2 / T + u) at hform
    have habsorb : 3 ≤ a₀ * u ^ ((1 - α) / 2) := by
      have h1 : (3 / a₀) ^ (1 / ((1 - α) / 2)) ≤ u := (le_max_right _ _).trans hx₁_U
      have h2 : 3 / a₀ ≤ u ^ ((1 - α) / 2) := by
        calc 3 / a₀ = ((3 / a₀) ^ (1 / ((1 - α) / 2))) ^ ((1 - α) / 2) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
          _ ≤ u ^ ((1 - α) / 2) := Real.rpow_le_rpow (by positivity) h1 hδ_pos.le
      linarith [(div_le_iff₀ ha₀_pos).mp h2]
    set Z : ℂ := ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ
    have hZ : ‖Z‖ ≤ x₁ * Real.exp (-(1 / 2 : ℝ) * s) :=
      norm_zetaZeroSum_le_mul_exp_neg_half_sqrt_log hc_zf hα_pos hzf hC₀ hzero hr₀ hnorm_ρ
        (by linarith) hu_ge9 hT'_lo hT'_hi habsorb
        (hX₂ x₁ (((le_max_right _ _).trans (le_max_right _ _)).trans hx₁_ge_max))
    have hd1 : u ^ 2 * Real.exp (-(1 / 2 : ℝ) * s) ≤ 1 := by
      have h := hX₁ x₁ (((le_max_left _ _).trans (le_max_right _ _)).trans hx₁_ge_max)
      rwa [show (u : ℝ) ^ (2 : ℝ) = u ^ (2 : ℕ) from Real.rpow_natCast u 2,
        ← Real.sqrt_eq_rpow] at h
    have hper1 : x₁ * u ^ 2 / T ≤ x₁ * Real.exp (-(1 / 2 : ℝ) * s) := by
      have hdiv : x₁ * u ^ 2 / T =
          (u ^ 2 * Real.exp (-(1 / 2 : ℝ) * s)) * (x₁ * Real.exp (-(1 / 2 : ℝ) * s)) := by
        dsimp only [T]
        rw [div_eq_mul_inv, ← Real.exp_neg,
          show x₁ * u ^ 2 * Real.exp (-s) = x₁ * u ^ 2 *
            (Real.exp (-(1 / 2 : ℝ) * s) * Real.exp (-(1 / 2 : ℝ) * s)) by
            rw [← Real.exp_add]; congr 2; ring]
        ring
      rw [hdiv]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hd1 (by positivity : 0 ≤ x₁ * Real.exp (-(1 / 2 : ℝ) * s))
    have hper2 : u ≤ x₁ * Real.exp (-(1 / 2 : ℝ) * s) := by
      refine (le_div_iff₀ (by positivity : 0 < T) |>.mpr ?_).trans hper1
      calc u * T ≤ u * x₁ := mul_le_mul_of_nonneg_left (by linarith) hu_pos.le
        _ ≤ u ^ 2 * x₁ := mul_le_mul_of_nonneg_right (by nlinarith) hx₁_pos.le
        _ = x₁ * u ^ 2 := mul_comm _ _
    have hpsi_x : |Chebyshev.psi x - x| ≤
        (2 * C_exp + 2) * (x₁ * Real.exp (-(1 / 2 : ℝ) * s)) := by
      have hnorm_eq : |Chebyshev.psi x₁ - x₁| = ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have htri1 : ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ)‖ ≤
          ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) + Z‖ + ‖Z‖ := by
        simpa only [add_sub_cancel_right] using
          norm_sub_le ((Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) + Z) Z
      have hform' : ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) + Z‖ ≤
          2 * C_exp * (x₁ * Real.exp (-(1 / 2 : ℝ) * s)) := by
        linarith [hform.trans (mul_le_mul_of_nonneg_left (add_le_add hper1 hper2) hC_exp.le)]
      have htri2 : |Chebyshev.psi x - x| ≤ |Chebyshev.psi x₁ - x₁| + |x₁ - x| := by
        rw [← psi_floor_add_half_eq x,
          show Chebyshev.psi x₁ - x = (Chebyshev.psi x₁ - x₁) + (x₁ - x) by ring]
        exact abs_add_le _ _
      linarith
    have hexp_cmp := exp_neg_half_sqrt_log_le_quarter hx2 hx₁_ge_half hu_ge9
    calc |Chebyshev.psi x - x|
        ≤ (2 * C_exp + 2) * (x₁ * Real.exp (-(1 / 2 : ℝ) * s)) := hpsi_x
      _ ≤ (2 * C_exp + 2) * ((2 * x) * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hx₁_le_two hexp_cmp (by positivity) (by positivity)) (by positivity)
      _ = C_large * x * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) := by
          dsimp only [C_large]; ring
      _ ≤ C * x * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_left _ _
  · exact (abs_psi_sub_self_le_of_le hx2 hx_small.le).trans (by gcongr; exact le_max_right _ _)

/-- Classical Prime Number Theorem for Chebyshev's first function `ϑ`: there exist absolute
constants `c > 0` and `C > 0` such that
`|Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))` for all `x ≥ 2`. -/
theorem exists_abs_theta_sub_self_le_exp_sqrt_log :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, C₁, hc, hC₁, hpsi⟩ := exists_abs_psi_sub_self_le_exp_sqrt_log
  obtain ⟨M₀, hM₀⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  set M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c, C₁ + M * Real.exp (c ^ 2 / 2), hc, by positivity, fun x hx ↦ ?_⟩
  have hdiff : |Chebyshev.psi x - Chebyshev.theta x| ≤
      M * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))]
    calc Chebyshev.psi x - Chebyshev.theta x
        ≤ M₀ * Real.sqrt x := hM₀ x
      _ ≤ M * Real.sqrt x := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg x)
      _ ≤ M * (Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_left (sqrt_le_exp_mul_self_mul_exp_neg_sqrt_log c (by linarith))
            hM_pos.le
      _ = M * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
  have htri : |Chebyshev.theta x - x| ≤
      |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := by
    rw [show Chebyshev.theta x - x =
      (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) by ring]
    exact abs_sub _ _
  calc |Chebyshev.theta x - x|
      ≤ C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) +
          M * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) :=
        htri.trans (add_le_add (hpsi x hx) hdiff)
    _ = (C₁ + M * Real.exp (c ^ 2 / 2)) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring

/-- Integral upper bound for `∫ t in 2..x, |Chebyshev.theta t - t|` from a classical PNT bound on
`Chebyshev.theta`, proved by splitting `[2, x]` at `√x` for `x ≥ 4`. -/
private lemma integral_abs_theta_sub_le {c₁ C₁ x : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁)
    (htheta : ∀ t : ℝ, 2 ≤ t →
      |Chebyshev.theta t - t| ≤ C₁ * t * Real.exp (-c₁ * Real.sqrt (Real.log t)))
    (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, |Chebyshev.theta t - t| ≤
      C₁ * (1 + Real.exp ((c₁ / 2) ^ 2 / 2) +
          Real.exp ((c₁ / 2) * Real.sqrt (Real.log 4))) *
        x ^ 2 * Real.exp (-(c₁ / 2) * Real.sqrt (Real.log x)) := by
  set c : ℝ := c₁ / 2
  have hc : 0 < c := half_pos hc₁
  have hx_pos : 0 < x := by linarith
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ |Chebyshev.theta t - t|) volume a b :=
    fun a b ↦
      (Chebyshev.theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)).abs
  have hlin : ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ C₁ * t := fun t ht ↦ by
    have hexp1 : Real.exp (-c₁ * Real.sqrt (Real.log t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log t)])
    calc |Chebyshev.theta t - t|
        ≤ C₁ * t * Real.exp (-c₁ * Real.sqrt (Real.log t)) := htheta t ht
      _ ≤ C₁ * t * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = C₁ * t := mul_one _
  rcases le_or_gt 4 x with hx4 | hx4
  · have h2_sq : 2 ≤ Real.sqrt x := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hx4
    have hsq_x : Real.sqrt x ≤ x := by
      calc Real.sqrt x ≤ Real.sqrt (x * x) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_mul_self hx_pos.le
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 2 (Real.sqrt x))
      (hint (Real.sqrt x) x)]
    have hlow : ∫ t in (2 : ℝ)..Real.sqrt x, |Chebyshev.theta t - t| ≤
        C₁ * Real.exp (c ^ 2 / 2) * x ^ 2 * Real.exp (-c * Real.sqrt (Real.log x)) := by
      have h1 : ∫ t in (2 : ℝ)..Real.sqrt x, |Chebyshev.theta t - t| ≤
          ∫ _ in (2 : ℝ)..Real.sqrt x, C₁ * Real.sqrt x :=
        intervalIntegral.integral_mono_on h2_sq (hint 2 (Real.sqrt x)) intervalIntegrable_const
          fun t ht ↦ (hlin t ht.1).trans (mul_le_mul_of_nonneg_left ht.2 hC₁.le)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have h2 : (Real.sqrt x - 2) * (C₁ * Real.sqrt x) ≤ C₁ * x := by
        calc (Real.sqrt x - 2) * (C₁ * Real.sqrt x)
            ≤ Real.sqrt x * (C₁ * Real.sqrt x) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = C₁ * (Real.sqrt x * Real.sqrt x) := by ring
          _ = C₁ * x := by rw [Real.mul_self_sqrt hx_pos.le]
      have hx_le : x ≤ Real.exp (c ^ 2 / 2) * x ^ 2 * Real.exp (-c * Real.sqrt (Real.log x)) := by
        have h1sq : (1 : ℝ) ≤ Real.sqrt x := by linarith
        have hsq := h1sq.trans (sqrt_le_exp_mul_self_mul_exp_neg_sqrt_log c (by linarith))
        have hm := mul_le_mul_of_nonneg_left hsq hx_pos.le
        linarith [show x * (Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x))) =
          Real.exp (c ^ 2 / 2) * x ^ 2 * Real.exp (-c * Real.sqrt (Real.log x)) by ring]
      calc ∫ t in (2 : ℝ)..Real.sqrt x, |Chebyshev.theta t - t|
          ≤ C₁ * x := h1.trans h2
        _ ≤ C₁ * (Real.exp (c ^ 2 / 2) * x ^ 2 * Real.exp (-c * Real.sqrt (Real.log x))) :=
            mul_le_mul_of_nonneg_left hx_le hC₁.le
        _ = C₁ * Real.exp (c ^ 2 / 2) * x ^ 2 * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
    have hhigh : ∫ t in Real.sqrt x..x, |Chebyshev.theta t - t| ≤
        C₁ * x ^ 2 * Real.exp (-c * Real.sqrt (Real.log x)) := by
      have h1 : ∫ t in Real.sqrt x..x, |Chebyshev.theta t - t| ≤
          ∫ _ in Real.sqrt x..x, C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
        refine intervalIntegral.integral_mono_on hsq_x (hint (Real.sqrt x) x)
          intervalIntegrable_const fun t ht ↦ ?_
        have hlogt : Real.log x / 4 ≤ Real.log t := by
          have hsq_log : Real.log x / 2 ≤ Real.log t := by
            rw [← Real.log_sqrt hx_pos.le]
            exact Real.log_le_log (by positivity) ht.1
          linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
        have hsqrt_t : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt (Real.log t) := by
          calc Real.sqrt (Real.log x) / 2
              = Real.sqrt (Real.log x / 4) := by
                rw [Real.sqrt_div (Real.log_nonneg (by linarith)),
                  show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            _ ≤ Real.sqrt (Real.log t) := Real.sqrt_le_sqrt hlogt
        have hexp_t : Real.exp (-c₁ * Real.sqrt (Real.log t)) ≤
            Real.exp (-c * Real.sqrt (Real.log x)) :=
          Real.exp_le_exp.mpr (by dsimp only [c]; nlinarith)
        calc |Chebyshev.theta t - t|
            ≤ C₁ * t * Real.exp (-c₁ * Real.sqrt (Real.log t)) := htheta t (h2_sq.trans ht.1)
          _ ≤ C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by gcongr; exact ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      refine h1.trans ?_
      calc (x - Real.sqrt x) * (C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)))
          ≤ x * (C₁ * x * Real.exp (-c * Real.sqrt (Real.log x))) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg x]) (by positivity)
        _ = C₁ * x ^ 2 * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
    have hextra : 0 ≤ C₁ * Real.exp (c * Real.sqrt (Real.log 4)) * x ^ 2 *
        Real.exp (-c * Real.sqrt (Real.log x)) := by positivity
    linarith [add_le_add hlow hhigh]
  · have h1 : ∫ t in (2 : ℝ)..x, |Chebyshev.theta t - t| ≤ ∫ _ in (2 : ℝ)..x, C₁ * x :=
      intervalIntegral.integral_mono_on hx (hint 2 x) intervalIntegrable_const
        fun t ht ↦ (hlin t ht.1).trans (mul_le_mul_of_nonneg_left ht.2 hC₁.le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 : (x - 2) * (C₁ * x) ≤ C₁ * x ^ 2 := by nlinarith
    have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log 4) :=
      Real.sqrt_le_sqrt (Real.log_le_log hx_pos hx4.le)
    have hone_le : 1 ≤ Real.exp (c * Real.sqrt (Real.log 4)) *
        Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have h3 : C₁ * x ^ 2 ≤
        C₁ * Real.exp (c * Real.sqrt (Real.log 4)) * x ^ 2 *
          Real.exp (-c * Real.sqrt (Real.log x)) := by
      calc C₁ * x ^ 2 = (C₁ * x ^ 2) * 1 := (mul_one _).symm
        _ ≤ (C₁ * x ^ 2) * (Real.exp (c * Real.sqrt (Real.log 4)) *
              Real.exp (-c * Real.sqrt (Real.log x))) :=
            mul_le_mul_of_nonneg_left hone_le (by positivity)
        _ = C₁ * Real.exp (c * Real.sqrt (Real.log 4)) * x ^ 2 *
              Real.exp (-c * Real.sqrt (Real.log x)) := by ring
    have hextra : 0 ≤ C₁ * (1 + Real.exp (c ^ 2 / 2)) * x ^ 2 *
        Real.exp (-c * Real.sqrt (Real.log x)) := by positivity
    linarith [h1.trans (h2.trans h3)]

/-- Classical Prime Number Theorem for the Cesàro-weighted Chebyshev function: there exist absolute
constants `c > 0` and `C > 0` such that
`|Chebyshev.weightedTheta x - x / 2| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))` for all
`x ≥ 2`. -/
theorem exists_abs_weightedTheta_sub_half_le_exp_sqrt_log :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.weightedTheta x - x / 2| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, htheta⟩ := exists_abs_theta_sub_self_le_exp_sqrt_log
  set c : ℝ := c₁ / 2
  have hc : 0 < c := half_pos hc₁
  set K_int : ℝ := C₁ * (1 + Real.exp (c ^ 2 / 2) + Real.exp (c * Real.sqrt (Real.log 4)))
  set C : ℝ := K_int + 2 * Real.exp (c ^ 2 / 2)
  refine ⟨c, C, hc, by positivity, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hint_id : ∫ t in (1 : ℝ)..x, t = (x ^ 2 - 1) / 2 := by
    have hd : ∀ t ∈ Set.uIcc (1 : ℝ) x, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := fun t _ ↦ by
      simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 1 x)]
    ring
  have hdiff_int : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t - t) volume a b :=
    fun a b ↦ Chebyshev.theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)
  have hdecomp : Chebyshev.weightedTheta x - x / 2 =
      x⁻¹ * (∫ t in (1 : ℝ)..2, (Chebyshev.theta t - t)) +
        x⁻¹ * (∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t)) - (2 * x)⁻¹ := by
    have hsub : (∫ t in (1 : ℝ)..x, (Chebyshev.theta t - t)) =
        (∫ t in (1 : ℝ)..x, Chebyshev.theta t) - (x ^ 2 - 1) / 2 := by
      rw [← hint_id]
      exact intervalIntegral.integral_sub Chebyshev.theta_mono.intervalIntegrable
        (continuous_id.intervalIntegrable 1 x)
    have hadj : (∫ t in (1 : ℝ)..x, (Chebyshev.theta t - t)) =
        (∫ t in (1 : ℝ)..2, (Chebyshev.theta t - t)) +
          ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) :=
      (intervalIntegral.integral_add_adjacent_intervals (hdiff_int 1 2) (hdiff_int 2 x)).symm
    rw [weightedTheta_eq_inv_mul_integral_theta hx1]
    have hx0 : x ≠ 0 := hx_pos.ne'
    have hid_sum : x⁻¹ * (∫ t in (1 : ℝ)..x, Chebyshev.theta t) - x / 2 =
        x⁻¹ * ((∫ t in (1 : ℝ)..x, (Chebyshev.theta t - t)) + (x ^ 2 - 1) / 2) - x / 2 := by
      rw [hsub]; ring
    rw [hid_sum, hadj]
    field_simp [hx0]
    ring
  have h12 : |∫ t in (1 : ℝ)..2, (Chebyshev.theta t - t)| ≤ 2 := by
    have hzero : ∫ t in (1 : ℝ)..2, (Chebyshev.theta t - t) = ∫ t in (1 : ℝ)..2, (-t) := by
      rw [intervalIntegral.integral_of_le one_le_two, intervalIntegral.integral_of_le one_le_two,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [Chebyshev.theta_eq_zero_of_lt_two ht.2, zero_sub]
    rw [hzero]
    calc |∫ t in (1 : ℝ)..2, (-t)|
        ≤ ∫ t in (1 : ℝ)..2, |-t| := intervalIntegral.abs_integral_le_integral_abs one_le_two
      _ ≤ ∫ _ in (1 : ℝ)..2, (2 : ℝ) := by
          refine intervalIntegral.integral_mono_on one_le_two
            (continuous_id.neg.abs.intervalIntegrable 1 2) intervalIntegrable_const fun t ht ↦ ?_
          rw [abs_neg, abs_of_pos (by linarith [ht.1])]; exact ht.2
      _ = 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hconst_err : |x⁻¹ * (∫ t in (1 : ℝ)..2, (Chebyshev.theta t - t))| + |(2 * x)⁻¹| ≤
      2 * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hx_pos), abs_of_pos (by positivity : 0 < (2 * x)⁻¹)]
    have hle2 : x⁻¹ * |∫ t in (1 : ℝ)..2, (Chebyshev.theta t - t)| + (2 * x)⁻¹ ≤ 2 := by
      have hinv : x⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ two_pos hx
      have h2inv : (2 * x)⁻¹ ≤ 1 / 4 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
      nlinarith [abs_nonneg (∫ t in (1 : ℝ)..2, (Chebyshev.theta t - t))]
    have h1_le : (1 : ℝ) ≤ Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      have h1sq : (1 : ℝ) ≤ Real.sqrt x := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
      exact h1sq.trans (sqrt_le_exp_mul_self_mul_exp_neg_sqrt_log c hx1)
    nlinarith
  have hmain_err : |x⁻¹ * (∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t))| ≤
      K_int * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hx_pos)]
    calc x⁻¹ * |∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t)|
        ≤ x⁻¹ * ∫ t in (2 : ℝ)..x, |Chebyshev.theta t - t| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hx)
            (inv_nonneg.mpr hx_pos.le)
      _ ≤ x⁻¹ * (K_int * x ^ 2 * Real.exp (-c * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_left (integral_abs_theta_sub_le hc₁ hC₁ htheta hx)
            (inv_nonneg.mpr hx_pos.le)
      _ = K_int * x * Real.exp (-c * Real.sqrt (Real.log x)) := by field_simp [hx_pos.ne']
  rw [hdecomp]
  have htri : |x⁻¹ * (∫ t in (1 : ℝ)..2, (Chebyshev.theta t - t)) +
      x⁻¹ * (∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t)) - (2 * x)⁻¹| ≤
      |x⁻¹ * (∫ t in (1 : ℝ)..2, (Chebyshev.theta t - t))| +
        |x⁻¹ * (∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t))| + |(2 * x)⁻¹| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  calc |x⁻¹ * (∫ t in (1 : ℝ)..2, (Chebyshev.theta t - t)) +
          x⁻¹ * (∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t)) - (2 * x)⁻¹|
      ≤ K_int * x * Real.exp (-c * Real.sqrt (Real.log x)) +
          2 * Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by linarith
    _ = C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by dsimp only [C]; ring

/-- Unified classical Prime Number Theorem: there exist absolute constants `c > 0` and `C > 0`
simultaneously bounding `|Chebyshev.psi x - x|`, `|Chebyshev.theta x - x|`, and
`|Chebyshev.weightedTheta x - x / 2|` by `C * x * Real.exp (-c * Real.sqrt (Real.log x))` for all
`x ≥ 2`. -/
theorem exists_classical_pnt_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) ∧
      |Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) ∧
      |Chebyshev.weightedTheta x - x / 2| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hpsi⟩ := exists_abs_psi_sub_self_le_exp_sqrt_log
  obtain ⟨c₂, C₂, hc₂, hC₂, htheta⟩ := exists_abs_theta_sub_self_le_exp_sqrt_log
  obtain ⟨c₃, C₃, hc₃, hC₃, hw⟩ := exists_abs_weightedTheta_sub_half_le_exp_sqrt_log
  set c : ℝ := min c₁ (min c₂ c₃)
  set C : ℝ := max C₁ (max C₂ C₃)
  have hc : 0 < c := lt_min hc₁ (lt_min hc₂ hc₃)
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hmono : ∀ (c' C' x : ℝ), 0 < C' → c ≤ c' → C' ≤ C → 2 ≤ x →
      C' * x * Real.exp (-c' * Real.sqrt (Real.log x)) ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x)) := fun c' C' x _ hcc hCC hx ↦ by
    have hexp : Real.exp (-c' * Real.sqrt (Real.log x)) ≤
        Real.exp (-c * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])
    have hx_pos : 0 < x := by linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCC hx_pos.le) hexp (by positivity) (by positivity)
  refine ⟨c, C, hc, hC, fun x hx ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (hpsi x hx).trans (hmono c₁ C₁ x hC₁ (min_le_left _ _) (le_max_left _ _) hx)
  · exact (htheta x hx).trans (hmono c₂ C₂ x hC₂ ((min_le_right _ _).trans (min_le_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) hx)
  · exact (hw x hx).trans (hmono c₃ C₃ x hC₃ ((min_le_right _ _).trans (min_le_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hx)

/-! ### Asymptotic Limit and Quantitative Lower-Bound Corollaries -/

/-- Prime Number Theorem for the Cesàro-weighted Chebyshev function:
`Chebyshev.weightedTheta x / x → 1 / 2` as `x → ∞`. -/
theorem tendsto_weightedTheta_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Chebyshev.weightedTheta x / x) atTop (𝓝 (1 / 2)) := by
  obtain ⟨c, C, hc, _, hw⟩ := exists_abs_weightedTheta_sub_half_le_exp_sqrt_log
  have hsqrt : Tendsto (fun x : ℝ ↦ c * Real.sqrt (Real.log x)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  have hexp : Tendsto (fun x : ℝ ↦ C * Real.exp (-c * Real.sqrt (Real.log x))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsqrt)).const_mul C
    simpa only [mul_zero, Function.comp_apply, neg_mul] using h
  have hsub : Tendsto (fun x : ℝ ↦ Chebyshev.weightedTheta x / x - 1 / 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have heq : Chebyshev.weightedTheta x / x - 1 / 2 =
        (Chebyshev.weightedTheta x - x / 2) / x := by field_simp [hx_pos.ne']
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hx_pos, div_le_iff₀ hx_pos]
    linarith [hw x hx]
  simpa only [zero_add, sub_add_cancel] using hsub.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))

/-- For any `c > 0`, `C > 0`, and `ε > 0`, `C * exp (-c * √(log x)) ≤ ε` for sufficiently large
`x ≥ 2`. -/
private lemma exists_mul_exp_neg_sqrt_log_le {c C ε : ℝ} (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → C * Real.exp (-c * Real.sqrt (Real.log x)) ≤ ε := by
  set s₀ : ℝ := max 0 (Real.log (C / ε) / c)
  refine ⟨max 2 (Real.exp (s₀ ^ 2)), le_max_left _ _, fun x hx ↦ ?_⟩
  have hlog : s₀ ^ 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (s₀ ^ 2)) ((le_max_right _ _).trans hx)
    rwa [Real.log_exp] at h
  have hs : Real.log (C / ε) / c ≤ Real.sqrt (Real.log x) := by
    calc Real.log (C / ε) / c ≤ s₀ := le_max_right _ _
      _ = Real.sqrt (s₀ ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
      _ ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt hlog
  have hmul : Real.log (C / ε) ≤ c * Real.sqrt (Real.log x) := by
    rw [mul_comm]; exact (div_le_iff₀ hc).mp hs
  have hexp : Real.exp (-c * Real.sqrt (Real.log x)) ≤ ε / C := by
    calc Real.exp (-c * Real.sqrt (Real.log x))
        ≤ Real.exp (-Real.log (C / ε)) := Real.exp_le_exp.mpr (by linarith)
      _ = ε / C := by rw [Real.exp_neg, Real.exp_log (div_pos hC hε), inv_div]
  calc C * Real.exp (-c * Real.sqrt (Real.log x))
      ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hexp hC.le
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Quantitative PNT lower bound for `Chebyshev.theta`: there exists `X₀ ≥ 2` such that
`x / 2 ≤ Chebyshev.theta x` for all `x ≥ X₀`. -/
theorem exists_theta_ge_half_self :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → x / 2 ≤ Chebyshev.theta x := by
  obtain ⟨c, C, hc, hC, htheta⟩ := exists_abs_theta_sub_self_le_exp_sqrt_log
  obtain ⟨X₀, hX₀, hsmall⟩ := exists_mul_exp_neg_sqrt_log_le hc hC (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨X₀, hX₀, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hX₀.trans hx
  have herr : |Chebyshev.theta x - x| ≤ x / 2 := by
    calc |Chebyshev.theta x - x|
        ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := htheta x hx2
      _ = x * (C * Real.exp (-c * Real.sqrt (Real.log x))) := by ring
      _ ≤ x * (1 / 2) := mul_le_mul_of_nonneg_left (hsmall x hx) (by linarith)
      _ = x / 2 := by ring
  linarith [(abs_le.mp herr).1]

/-- Quantitative PNT lower bound for `Chebyshev.weightedTheta`: there exists `X₀ ≥ 2` such that
`x / 4 ≤ Chebyshev.weightedTheta x` for all `x ≥ X₀`. -/
theorem exists_weightedTheta_ge_quarter_self :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → x / 4 ≤ Chebyshev.weightedTheta x := by
  obtain ⟨c, C, hc, hC, hw⟩ := exists_abs_weightedTheta_sub_half_le_exp_sqrt_log
  obtain ⟨X₀, hX₀, hsmall⟩ := exists_mul_exp_neg_sqrt_log_le hc hC (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨X₀, hX₀, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hX₀.trans hx
  have herr : |Chebyshev.weightedTheta x - x / 2| ≤ x / 4 := by
    calc |Chebyshev.weightedTheta x - x / 2|
        ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := hw x hx2
      _ = x * (C * Real.exp (-c * Real.sqrt (Real.log x))) := by ring
      _ ≤ x * (1 / 4) := mul_le_mul_of_nonneg_left (hsmall x hx) (by linarith)
      _ = x / 4 := by ring
  linarith [(abs_le.mp herr).1]

end Chebyshev
