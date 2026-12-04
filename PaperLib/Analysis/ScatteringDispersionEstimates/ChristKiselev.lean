module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Dyadic Mass Splitting and the Christ–Kiselev Retarded Integral Lemma

This module proves the Christ–Kiselev lemma (`TauCeti.christKiselev_retarded_le`) upgrading
full-time bounded integral operators $F \mapsto (t \mapsto U(t) \int_A U(s)^* F(s)\, ds)$ with
strictly ordered time exponents $1 \le p < q < \infty$ to retarded integral operators on $s < t$
over any measurable subset $I \subseteq \mathbb{R}$, with the explicit dyadic constant
$C(p, q) = 2^{-1 / p} (1 - 2^{-(1 / p - 1 / q)})^{-1}$.

## Main declarations

* `TauCeti.aestronglyMeasurable_clm_apply`: pointwise application of a strongly measurable family
  of continuous linear maps `t ↦ U t` to an almost everywhere strongly measurable curve `v` is
  almost everywhere strongly measurable.
* `TauCeti.christKiselev_retarded_le`: Christ–Kiselev dyadic mass-splitting lemma for retarded
  integral operators $t \mapsto U(t) \int_{I \cap (-\infty, t)} U(s)^* F(s)\, ds$ when
  $1 \le p < q < \infty$.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace InnerProduct Topology

namespace TauCeti

/-! ### Dyadic binary splitting and helper measurability / series lemmas -/

section ChristKiselev

/-- Every pair of real numbers `0 ≤ x < y ≤ 1` has a unique dyadic splitting level `j ≥ 0` and
index `k < 2 ^ j` such that `x ∈ [(2 k) / 2 ^ (j + 1), (2 k + 1) / 2 ^ (j + 1))` and `y` lies in
the right half `[(2 k + 1) / 2 ^ (j + 1), (2 k + 2) / 2 ^ (j + 1))` (or equals `1` when
`k = 2 ^ j - 1`). -/
private theorem existsUnique_dyadic_split {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x < y) (hy1 : y ≤ 1) :
    ∃! p : ℕ × ℕ, p.2 < 2 ^ p.1 ∧
      (2 * p.2 : ℝ) / (2 : ℝ) ^ (p.1 + 1) ≤ x ∧
      x < (2 * p.2 + 1 : ℝ) / (2 : ℝ) ^ (p.1 + 1) ∧
      (2 * p.2 + 1 : ℝ) / (2 : ℝ) ^ (p.1 + 1) ≤ y ∧
      (y < (2 * p.2 + 2 : ℝ) / (2 : ℝ) ^ (p.1 + 1) ∨ (y = 1 ∧ p.2 + 1 = 2 ^ p.1)) := by
  rcases hy1.eq_or_lt with rfl | hy1_lt
  · have h1x_pos : 0 < 1 - x := sub_pos.2 hxy
    have hex : ∃ n : ℕ, 1 < (2 : ℝ) ^ (n + 1) * (1 - x) := by
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - x))
      have hpow : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
        have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
        have h2 : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by
          rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
        exact h1.trans h2
      have h1 : 1 / (1 - x) < (2 : ℝ) ^ (n + 1) := hn.trans hpow
      rw [div_lt_iff₀ h1x_pos] at h1
      exact ⟨n, by linarith⟩
    classical
    let j := Nat.find hex
    have hj_gt : 1 < (2 : ℝ) ^ (j + 1) * (1 - x) := Nat.find_spec hex
    have hj_le : (2 : ℝ) ^ j * (1 - x) ≤ 1 := by
      cases hj0 : j with
      | zero => simp; linarith
      | succ m =>
        have hnot := Nat.find_min hex (show m < j by rw [hj0]; exact Nat.lt_succ_self m)
        push Not at hnot
        exact hnot
    set k := 2 ^ j - 1
    have hpow_ge : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hk_add : k + 1 = 2 ^ j := Nat.sub_add_cancel hpow_ge
    have hk_lt : k < 2 ^ j := by omega
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
    have h2k : (2 * k : ℝ) = (2 : ℝ) ^ (j + 1) - 2 := by
      have : 2 * k + 2 = 2 ^ (j + 1) := by rw [pow_succ']; omega
      have hcast : ((2 * k + 2 : ℕ) : ℝ) = ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    have h2k1 : (2 * k + 1 : ℝ) = (2 : ℝ) ^ (j + 1) - 1 := by linarith
    have h2j1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ']
    refine ⟨(j, k), ⟨hk_lt, ?_, ?_, ?_, Or.inr ⟨rfl, hk_add⟩⟩, ?_⟩
    · rw [div_le_iff₀ hpow_pos, h2k, h2j1]; nlinarith
    · rw [lt_div_iff₀ hpow_pos, h2k1]; linarith
    · rw [div_le_iff₀ hpow_pos, h2k1]; linarith
    · rintro ⟨j', k'⟩ ⟨hk'lt, h1, h2, _, h4⟩
      have hpow'_pos : (0 : ℝ) < (2 : ℝ) ^ (j' + 1) := by positivity
      have hk'_eq : k' + 1 = 2 ^ j' := by
        rcases h4 with h4lt | ⟨-, hk'eq⟩
        · exfalso
          have h4' := (lt_div_iff₀ hpow'_pos).1 h4lt
          have hle : 2 * k' + 2 ≤ 2 ^ (j' + 1) := by
            have : k' < 2 ^ j' := hk'lt
            rw [pow_succ']; omega
          have hcast : (2 * k' + 2 : ℝ) ≤ (2 : ℝ) ^ (j' + 1) := by exact_mod_cast hle
          linarith
        · exact hk'eq
      have h2k' : (2 * k' : ℝ) = (2 : ℝ) ^ (j' + 1) - 2 := by
        have : 2 * k' + 2 = 2 ^ (j' + 1) := by rw [pow_succ']; omega
        have hcast : ((2 * k' + 2 : ℕ) : ℝ) = ((2 ^ (j' + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast
        linarith
      have h1' : (2 : ℝ) ^ (j' + 1) - 2 ≤ (2 : ℝ) ^ (j' + 1) * x := by
        have := (div_le_iff₀ hpow'_pos).1 h1; linarith
      have h2' : (2 : ℝ) ^ (j' + 1) * x < (2 : ℝ) ^ (j' + 1) - 1 := by
        have := (lt_div_iff₀ hpow'_pos).1 h2; linarith
      have hj'_spec : 1 < (2 : ℝ) ^ (j' + 1) * (1 - x) := by linarith
      have hj_le' : j ≤ j' := Nat.find_min' hex hj'_spec
      have hj'_le : j' ≤ j := by
        by_contra! hlt
        have hpow_le : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ j' := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
        have h2j' : (2 : ℝ) ^ (j' + 1) = 2 * (2 : ℝ) ^ j' := by rw [pow_succ']
        have : (2 : ℝ) ^ j' * (1 - x) ≤ 1 := by nlinarith
        have : (2 : ℝ) ^ (j + 1) * (1 - x) ≤ (2 : ℝ) ^ j' * (1 - x) := by nlinarith
        linarith
      have hj_eq : j' = j := le_antisymm hj'_le hj_le'
      subst hj_eq
      exact Prod.ext rfl (by omega)
  · have hy0 : 0 ≤ y := hx0.trans hxy.le
    have hex : ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 1) * x⌋₊ < ⌊(2 : ℝ) ^ (n + 1) * y⌋₊ := by
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (y - x))
      have hpow : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
        have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
        have h2 : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by
          rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
        exact h1.trans h2
      have hdiff : 1 < (2 : ℝ) ^ (n + 1) * (y - x) := by
        have hpos : 0 < y - x := sub_pos.2 hxy
        have h1 : 1 / (y - x) < (2 : ℝ) ^ (n + 1) := hn.trans hpow
        rw [div_lt_iff₀ hpos] at h1
        linarith
      refine ⟨n, ?_⟩
      have hx_lt : (⌊(2 : ℝ) ^ (n + 1) * x⌋₊ : ℝ) + 1 < (2 : ℝ) ^ (n + 1) * y := by
        have hfl : (⌊(2 : ℝ) ^ (n + 1) * x⌋₊ : ℝ) ≤ (2 : ℝ) ^ (n + 1) * x :=
          Nat.floor_le (by positivity)
        linarith
      exact Nat.lt_of_succ_le (Nat.le_floor (by exact_mod_cast hx_lt.le))
    classical
    let j := Nat.find hex
    have hj_spec : ⌊(2 : ℝ) ^ (j + 1) * x⌋₊ < ⌊(2 : ℝ) ^ (j + 1) * y⌋₊ := Nat.find_spec hex
    have hsame : ⌊(2 : ℝ) ^ j * x⌋₊ = ⌊(2 : ℝ) ^ j * y⌋₊ := by
      cases hj0 : j with
      | zero =>
        simp only [pow_zero, one_mul]
        rw [Nat.floor_eq_zero.2 (hxy.trans hy1_lt), Nat.floor_eq_zero.2 hy1_lt]
      | succ m =>
        have hnot := Nat.find_min hex (show m < j by rw [hj0]; exact Nat.lt_succ_self m)
        push Not at hnot
        exact le_antisymm
          (Nat.floor_mono (mul_le_mul_of_nonneg_left hxy.le (by positivity))) hnot
    set k := ⌊(2 : ℝ) ^ j * x⌋₊
    have hk_lt : k < 2 ^ j := by
      have hlt : (2 : ℝ) ^ j * x < (2 : ℝ) ^ j := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        nlinarith [hxy.trans hy1_lt]
      exact (Nat.floor_lt (by positivity)).2 (by exact_mod_cast hlt)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
    have hx_lo : (2 * k : ℝ) ≤ (2 : ℝ) ^ (j + 1) * x := by
      have := Nat.floor_le (a := (2 : ℝ) ^ j * x) (by positivity)
      rw [pow_succ']; linarith
    have hy_hi : (2 : ℝ) ^ (j + 1) * y < (2 * k + 2 : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((2 : ℝ) ^ j * y)
      rw [← hsame] at h1; rw [pow_succ']; linarith
    have hfx_ge : 2 * k ≤ ⌊(2 : ℝ) ^ (j + 1) * x⌋₊ := Nat.le_floor (by exact_mod_cast hx_lo)
    have hfy_lt : ⌊(2 : ℝ) ^ (j + 1) * y⌋₊ < 2 * k + 2 :=
      (Nat.floor_lt (by positivity)).2 (by exact_mod_cast hy_hi)
    have hfx_eq : ⌊(2 : ℝ) ^ (j + 1) * x⌋₊ = 2 * k := by omega
    have hfy_eq : ⌊(2 : ℝ) ^ (j + 1) * y⌋₊ = 2 * k + 1 := by omega
    have hx_hi : (2 : ℝ) ^ (j + 1) * x < (2 * k + 1 : ℝ) := by
      have := Nat.lt_floor_add_one ((2 : ℝ) ^ (j + 1) * x)
      rw [hfx_eq] at this; push_cast at this; exact this
    have hy_lo : (2 * k + 1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) * y := by
      have := Nat.floor_le (a := (2 : ℝ) ^ (j + 1) * y) (by positivity)
      rw [hfy_eq] at this; push_cast at this; exact this
    refine ⟨(j, k), ⟨hk_lt, (div_le_iff₀ hpow_pos).2 (by linarith),
      (lt_div_iff₀ hpow_pos).2 (by linarith), (div_le_iff₀ hpow_pos).2 (by linarith),
      Or.inl ((lt_div_iff₀ hpow_pos).2 (by linarith))⟩, ?_⟩
    rintro ⟨j', k'⟩ ⟨-, h1, h2, h3, h4⟩
    have h4lt : y < (2 * k' + 2 : ℝ) / (2 : ℝ) ^ (j' + 1) := by
      rcases h4 with h4lt | ⟨hy_eq, -⟩
      · exact h4lt
      · exact absurd hy_eq hy1_lt.ne
    have hpow'_pos : (0 : ℝ) < (2 : ℝ) ^ (j' + 1) := by positivity
    have h1' : (2 * k' : ℝ) ≤ (2 : ℝ) ^ (j' + 1) * x := by
      have := (div_le_iff₀ hpow'_pos).1 h1; linarith
    have h2' : (2 : ℝ) ^ (j' + 1) * x < (2 * k' + 1 : ℝ) := by
      have := (lt_div_iff₀ hpow'_pos).1 h2; linarith
    have h3' : (2 * k' + 1 : ℝ) ≤ (2 : ℝ) ^ (j' + 1) * y := by
      have := (div_le_iff₀ hpow'_pos).1 h3; linarith
    have h4' : (2 : ℝ) ^ (j' + 1) * y < (2 * k' + 2 : ℝ) := by
      have := (lt_div_iff₀ hpow'_pos).1 h4lt; linarith
    have hfx' : ⌊(2 : ℝ) ^ (j' + 1) * x⌋₊ = 2 * k' := by
      rw [Nat.floor_eq_iff (by positivity)]; push_cast; exact ⟨h1', h2'⟩
    have hfy' : ⌊(2 : ℝ) ^ (j' + 1) * y⌋₊ = 2 * k' + 1 := by
      rw [Nat.floor_eq_iff (by positivity)]; push_cast; exact ⟨h3', by linarith⟩
    have hj_le : j ≤ j' := Nat.find_min' hex (show ⌊(2 : ℝ) ^ (j' + 1) * x⌋₊ <
      ⌊(2 : ℝ) ^ (j' + 1) * y⌋₊ by rw [hfx', hfy']; exact Nat.lt_succ_self _)
    have hj'_le : j' ≤ j := by
      by_contra! hlt
      obtain ⟨d, hd⟩ : ∃ d : ℕ, j' = (j + 1) + d := ⟨j' - (j + 1), by omega⟩
      have hmul : (2 : ℝ) ^ j' = (2 : ℝ) ^ d * (2 : ℝ) ^ (j + 1) := by
        rw [hd, pow_add, mul_comm]
      have hx_lt_int : (2 : ℝ) ^ j' * x < ((2 ^ d * (2 * k + 1) : ℕ) : ℝ) := by
        rw [hmul, mul_assoc]; push_cast
        have hposd : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        nlinarith
      have hy_ge_int : ((2 ^ d * (2 * k + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ j' * y := by
        rw [hmul, mul_assoc]; push_cast
        have hposd : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        nlinarith
      have h2j' : (2 : ℝ) ^ (j' + 1) = 2 * (2 : ℝ) ^ j' := by rw [pow_succ']
      have hx'_lo : (k' : ℝ) ≤ (2 : ℝ) ^ j' * x := by nlinarith
      have hy'_hi : (2 : ℝ) ^ j' * y < (k' : ℝ) + 1 := by nlinarith
      have hnat1 : k' < 2 ^ d * (2 * k + 1) := by exact_mod_cast hx'_lo.trans_lt hx_lt_int
      have hnat2 : 2 ^ d * (2 * k + 1) < k' + 1 := by exact_mod_cast hy_ge_int.trans_lt hy'_hi
      omega
    have hj_eq : j' = j := le_antisymm hj'_le hj_le
    subst hj_eq
    have hfx_same : 2 * k' = 2 * k := hfx'.symm.trans hfx_eq
    exact Prod.ext rfl (by omega)

/-- Countable Minkowski inequality for `eLpNorm` of a pointwise `tsum` of `ℝ≥0∞`-valued
a.e. measurable functions when `1 ≤ q`. -/
private theorem eLpNorm_tsum_ennreal_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) ν) :
    eLpNorm (fun x ↦ ∑' n, f n x) q ν ≤ ∑' n, eLpNorm (f n) q ν := by
  have hpart (K : ℕ) : eLpNorm (fun x ↦ ∑ n ∈ Finset.range K, f n x) q ν ≤
      ∑' n, eLpNorm (f n) q ν := by
    have hsum := eLpNorm_sum_le (μ := ν) (s := Finset.range K) (f := f) hq1
    have hrew : (∑ n ∈ Finset.range K, f n) = fun x ↦ ∑ n ∈ Finset.range K, f n x := by
      funext x; simp
    rw [← hrew]
    exact hsum.trans (sum_le_tsum _)
  have hmono : ∀ x, Monotone fun K : ℕ ↦ ∑ n ∈ Finset.range K, f n x :=
    fun x K₁ K₂ hle ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hle)
  have hsup : (fun x ↦ ∑' n, f n x) = fun x ↦ ⨆ K : ℕ, ∑ n ∈ Finset.range K, f n x :=
    funext fun _ ↦ ENNReal.tsum_eq_iSup_nat
  rw [hsup, eLpNorm_iSup_eq_iSup_eLpNorm (fun K ↦ Finset.aemeasurable_fun_sum _ fun n _ ↦ hf n)
    (ae_of_all _ hmono)]
  exact iSup_le hpart

/-- Countable triangle inequality for `eLpNorm · r μ` along a convergent `L²` series
`HasSum v w` whenever `1 ≤ r ≤ ∞`. -/
private theorem eLpNorm_Lp_le_tsum_of_hasSum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℝ≥0∞} (hr : 1 ≤ r) {v : ℕ → Lp ℂ 2 μ} {w : Lp ℂ 2 μ} (hsum : HasSum v w) :
    eLpNorm w r μ ≤ ∑' j, eLpNorm (v j) r μ := by
  have htend : Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range K, v j) atTop (𝓝 w) :=
    hsum.tendsto_sum_nat
  have hbound (K : ℕ) :
      eLpNorm ((∑ j ∈ Finset.range K, v j : Lp ℂ 2 μ) : X → ℂ) r μ ≤
        ∑' j, eLpNorm (v j) r μ := by
    have htri : eLpNorm ((∑ j ∈ Finset.range K, v j : Lp ℂ 2 μ) : X → ℂ) r μ ≤
        ∑ j ∈ Finset.range K, eLpNorm (v j) r μ := by
      induction K with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        rw [eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero]
      | succ K ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hadd := eLpNorm_add_le
          (f := ((∑ j ∈ Finset.range K, v j : Lp ℂ 2 μ) : X → ℂ))
          (g := (v K : X → ℂ)) (p := r) (μ := μ) hr
        exact ((eLpNorm_congr_ae (Lp.coeFn_add _ _)).le.trans hadd).trans
          (add_le_add_left ih _)
    exact htri.trans (sum_le_tsum _)
  have hclosed : IsClosed {u : Lp ℂ 2 μ | eLpNorm u r μ ≤ ∑' j, eLpNorm (v j) r μ} :=
    (lowerSemicontinuous_iff_isClosed_preimage.1 (lowerSemicontinuous_eLpNorm_Lp .rfl r)) _
  exact hclosed.mem_of_tendsto htend (Eventually.of_forall hbound)

/-- Strict antitone left-exhaustion of a nonempty subset `T ⊆ ℝ` by elements of `T` away from
`sInf T`. -/
private theorem exists_antitone_exhaust_sInf {T : Set ℝ} (hne : T.Nonempty) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ T) ∧ Antitone u ∧
      ∀ s ∈ T, (∃ n, u n < s) ∨ s = sInf T := by
  classical
  have hex1 (n : ℕ) : ∃ x ∈ T,
      if BddBelow T then x < sInf T + ((n : ℝ) + 1)⁻¹ else x < -(n : ℝ) := by
    by_cases hbb : BddBelow T
    · obtain ⟨x, hxT, hxlt⟩ := exists_lt_of_csInf_lt hne
        (lt_add_of_pos_right _ (inv_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)))
      exact ⟨x, hxT, by rw [ite_eq_left hbb]; exact hxlt⟩
    · have : ∃ x ∈ T, x < -(n : ℝ) := by
        by_contra! hall
        exact hbb ⟨-(n : ℝ), hall⟩
      obtain ⟨x, hxT, hxlt⟩ := this
      exact ⟨x, hxT, by rw [ite_eq_right hbb]; exact hxlt⟩
  choose u₀ hu₀_mem hu₀_spec using hex1
  let u : ℕ → ℝ := fun n ↦ Nat.rec (u₀ 0) (fun m acc ↦ min acc (u₀ (m + 1))) n
  have hu_mem : ∀ n, u n ∈ T := fun n ↦ by
    induction n with
    | zero => exact hu₀_mem 0
    | succ m ih =>
      dsimp only [u]
      rcases min_cases (u m) (u₀ (m + 1)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact ih
      · exact hu₀_mem (m + 1)
  have hu_le : ∀ n, u n ≤ u₀ n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ m => exact min_le_right _ _
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun m ↦ min_le_left _ _
  refine ⟨u, hu_mem, hu_anti, fun s hs ↦ ?_⟩
  by_cases hbb : BddBelow T
  · rcases (csInf_le hbb hs).eq_or_lt with heq | hlt
    · exact Or.inr heq.symm
    · left
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have hspec := hu₀_spec n
      rw [ite_eq_left hbb] at hspec
      rw [one_div] at hn
      exact ⟨n, (hu_le n).trans_lt (by linarith)⟩
  · left
    obtain ⟨n, hn⟩ := exists_nat_ge (-s)
    have hspec := hu₀_spec n
    rw [ite_eq_right hbb] at hspec
    exact ⟨n, (hu_le n).trans_lt (hspec.trans_le (by linarith))⟩

/-- Every nonempty subset `S ⊆ ℝ` is equal a.e. to an increasing countable union of half-open
intervals `S ∩ Ico (u n) (v n)` with `u n, v n ∈ S` and `u n ≤ v n`. -/
private theorem exists_antitone_monotone_Ico_cover {S : Set ℝ} (hne : S.Nonempty) :
    ∃ (u v : ℕ → ℝ), (∀ n, u n ∈ S) ∧ (∀ n, v n ∈ S) ∧ (∀ n, u n ≤ v n) ∧
      Antitone u ∧ Monotone v ∧ S =ᵐ[volume] ⋃ n : ℕ, S ∩ Ico (u n) (v n) := by
  obtain ⟨u, hu_mem, hu_anti, hu_cov⟩ := exists_antitone_exhaust_sInf hne
  have hne_neg : ((- ·) ⁻¹' S).Nonempty := let ⟨x, hx⟩ := hne; ⟨-x, by simpa⟩
  obtain ⟨w, hw_mem, hw_anti, hw_cov⟩ := exists_antitone_exhaust_sInf hne_neg
  let u' (n : ℕ) : ℝ := min (u n) (-w 0)
  let v' (n : ℕ) : ℝ := max (u 0) (-w n)
  have hw_neg_mem (n : ℕ) : -w n ∈ S := by simpa using hw_mem n
  have hu'_mem (n : ℕ) : u' n ∈ S := by
    dsimp only [u']
    rcases min_cases (u n) (-w 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact hu_mem n
    · exact hw_neg_mem 0
  have hv'_mem (n : ℕ) : v' n ∈ S := by
    dsimp only [v']
    rcases max_cases (u 0) (-w n) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact hu_mem 0
    · exact hw_neg_mem n
  have hv_mono : Monotone fun n ↦ -w n := fun _ _ h ↦ neg_le_neg (hw_anti h)
  have huv' (n : ℕ) : u' n ≤ v' n :=
    (min_le_right _ _).trans ((hv_mono (Nat.zero_le n)).trans (le_max_right _ _))
  have hu'_anti : Antitone u' := fun _ _ h ↦ min_le_min_right _ (hu_anti h)
  have hv'_mono : Monotone v' := fun _ _ h ↦ max_le_max_left _ (hv_mono h)
  refine ⟨u', v', hu'_mem, hv'_mem, huv', hu'_anti, hv'_mono, ?_⟩
  have hsub : (⋃ n : ℕ, S ∩ Ico (u' n) (v' n)) ⊆ S := iUnion_subset fun _ ↦ inter_subset_left
  have hdiff_sub : S \ (⋃ n : ℕ, S ∩ Ico (u' n) (v' n)) ⊆ {sInf S, -sInf ((- ·) ⁻¹' S)} := by
    intro s ⟨hs, hnot⟩
    rcases hu_cov s hs with ⟨n₁, hn₁⟩ | rfl
    · rcases hw_cov (-s) (by simpa) with ⟨n₂, hn₂⟩ | hneg_eq
      · exfalso
        apply hnot
        refine mem_iUnion.2 ⟨max n₁ n₂, hs, ?_, ?_⟩
        · exact (min_le_left _ _).trans ((hu_anti (le_max_left n₁ n₂)).trans hn₁.le)
        · exact (lt_neg_of_lt_neg hn₂).trans_le
            ((hv_mono (le_max_right n₁ n₂)).trans (le_max_right _ _))
      · exact Or.inr (neg_eq_iff_eq_neg.1 hneg_eq)
    · exact Or.inl rfl
  have hnull : volume (S \ (⋃ n : ℕ, S ∩ Ico (u' n) (v' n))) = 0 :=
    measure_mono_null hdiff_sub ((Set.toFinite _).measure_zero volume)
  have hempty : (⋃ n : ℕ, S ∩ Ico (u' n) (v' n)) \ S = ∅ := Set.sdiff_eq_empty.2 hsub
  exact ae_eq_set.2 ⟨hnull, by rw [hempty, measure_empty]⟩

/-- Pointwise application of a strongly measurable family of continuous linear maps `t ↦ U t` to an
almost everywhere strongly measurable curve `v` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_clm_apply {H K : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K] {ν : Measure ℝ}
    {U : ℝ → H →L[ℂ] K} (hU : ∀ x : H, AEStronglyMeasurable (fun t ↦ U t x) ν)
    {v : ℝ → H} (hv : AEStronglyMeasurable v ν) :
    AEStronglyMeasurable (fun t ↦ U t (v t)) ν := by
  set v' : ℝ → H := hv.mk v
  have hv'_meas : StronglyMeasurable v' := hv.stronglyMeasurable_mk
  have hstep (n : ℕ) :
      AEStronglyMeasurable (fun t ↦ U t (hv'_meas.approx n t)) ν := by
    let φ := hv'_meas.approx n
    have hrew : (fun t ↦ U t (φ t)) =
        ∑ c ∈ φ.range, (φ ⁻¹' {c}).indicator (fun t ↦ U t c) := by
      ext t
      rw [Finset.sum_apply, Finset.sum_eq_single (φ t)]
      · rw [Set.indicator_of_mem rfl]
      · intro c _ hne
        rw [Set.indicator_of_notMem (fun h ↦ hne.symm h)]
      · intro hnot
        exact absurd (φ.mem_range_self t) hnot
    rw [hrew]
    exact Finset.aestronglyMeasurable_sum _ fun c _ ↦
      (hU c).indicator (φ.measurableSet_fiber c)
  have htend : ∀ᵐ t ∂ν, Tendsto (fun n ↦ U t (hv'_meas.approx n t)) atTop (𝓝 (U t (v t))) := by
    filter_upwards [hv.ae_eq_mk] with t ht
    rw [ht]
    exact ((U t).continuous.tendsto _).comp (hv'_meas.tendsto_approx t)
  exact aestronglyMeasurable_of_tendsto_ae atTop hstep htend

/-- **Christ–Kiselev retarded lemma.** Let `1 ≤ p < q < ∞` (`p, q : ℝ≥0`), `1 ≤ r₁`, `r₂' ≠ 0`,
`U : ℝ → L²(X, μ) →L[ℂ] L²(X, μ)`, `I ⊆ ℝ` measurable, and `F : ℝ → L²(X, μ)` almost everywhere
strongly measurable with `s ↦ (U s)† (F s)` integrable on `I`. Suppose that for every measurable
`A ⊆ I`,
`‖t ↦ ‖U t (∫ s in A, (U s)† (F s))‖_{L^{r₁}}‖_{L^q(I)} ≤ M * ‖s ↦ ‖F s‖_{L^{r₂'}}‖_{L^p(A)}`.
Then the retarded integral `t ↦ U t (∫ s in I ∩ Iio t, (U s)† (F s))` satisfies
`‖t ↦ ‖U t (∫ s in I ∩ Iio t, (U s)† (F s))‖_{L^{r₁}}‖_{L^q(I)} ≤ C(p, q) * M * ‖F‖_{L^p L^{r₂'}}`,
where `C(p, q) = 2 ^ (-1 / p) / (1 - 2 ^ (-(1 / p - 1 / q)))`. -/
theorem christKiselev_retarded_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ≥0} (hp1 : 1 ≤ p) (hpq : p < q) {r₁ r₂' : ℝ≥0∞} (hr₁ : 1 ≤ r₁) (hr₂' : r₂' ≠ 0)
    {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hU_meas : ∀ v : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t v) volume)
    {I : Set ℝ} (hI : MeasurableSet I) {F : ℝ → Lp ℂ 2 μ}
    (hF : AEStronglyMeasurable F volume)
    (hUF : IntegrableOn (fun s ↦ ((U s)†) (F s)) I volume)
    {M : ℝ≥0∞}
    (hM : ∀ A : Set ℝ, MeasurableSet A → A ⊆ I →
      eLpNorm (fun t ↦ eLpNorm (U t (∫ s in A, ((U s)†) (F s))) r₁ μ) q (volume.restrict I) ≤
        M * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p (volume.restrict A)) :
    eLpNorm (fun t ↦ eLpNorm (U t (∫ s in I ∩ Iio t, ((U s)†) (F s))) r₁ μ) q
        (volume.restrict I) ≤
      (2 : ℝ≥0∞) ^ (-(1 / (p : ℝ))) *
        (1 - (2 : ℝ≥0∞) ^ (-((1 / (p : ℝ)) - 1 / (q : ℝ))))⁻¹ * M *
        eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p (volume.restrict I) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans_le hp1
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (zero_lt_one.trans_le hp1).trans hpq
  have hp0 : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le hp1).ne'
  have hq0 : (q : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ((zero_lt_one.trans_le hp1).trans hpq).ne'
  have hq1 : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hp1.trans hpq.le
  have hr₁0 : r₁ ≠ 0 := (zero_lt_one.trans_le hr₁).ne'
  have hcont_ret : Continuous (fun t : ℝ ↦ ∫ s in I ∩ Iio t, ((U s)†) (F s)) := by
    refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
    have hrew (S : Set ℝ) (hS : MeasurableSet S) :
        ∫ s in I ∩ S, ((U s)†) (F s) =
          ∫ s in I, S.indicator (fun s ↦ ((U s)†) (F s)) s := by
      rw [integral_indicator hS, Measure.restrict_restrict hS, Set.inter_comm]
    rw [ContinuousAt]
    simp_rw [hrew _ measurableSet_Iio]
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖((U s)†) (F s)‖)
      (Eventually.of_forall fun _ ↦ hUF.aestronglyMeasurable.indicator measurableSet_Iio)
      (Eventually.of_forall fun t ↦ ae_of_all _ fun s ↦ by
        by_cases hs : s ∈ Iio t <;> simp [hs])
      hUF.norm ?_
    have hne_ae : ∀ᵐ s ∂(volume.restrict I), s ≠ t₀ := by
      have hvol : (volume.restrict I) {t₀} = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton t₀)]
        exact measure_mono_null inter_subset_left (by simp)
      exact ae_iff.2 (by simp [hvol])
    filter_upwards [hne_ae] with s hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioi_mem_nhds hlt) fun t ht ↦ by
        dsimp only
        rw [Set.indicator_of_mem hlt, Set.indicator_of_mem ht])
    · exact tendsto_const_nhds.congr' (Filter.Eventually.mono (Iio_mem_nhds hgt) fun t ht ↦ by
        dsimp only
        rw [Set.indicator_of_notMem (not_lt_of_gt hgt), Set.indicator_of_notMem (not_lt_of_gt ht)])
  set β : ℝ := 1 / (p : ℝ) - 1 / (q : ℝ)
  have hβ_pos : 0 < β := sub_pos.2 (one_div_lt_one_div_of_lt hp_pos (by exact_mod_cast hpq))
  set γ : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-β)
  have hCK_ne_zero : (2 : ℝ≥0∞) ^ (-(1 / (p : ℝ))) * (1 - γ)⁻¹ ≠ 0 :=
    mul_ne_zero (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
      (ENNReal.inv_ne_zero.2 (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))
  set b : ℝ → ℝ≥0∞ := fun s ↦ eLpNorm (F s) r₂' μ
  have hb_meas : AEMeasurable b (volume.restrict I) :=
    hF.restrict.aemeasurable_eLpNorm_Lp .rfl r₂'
  set N : ℝ≥0∞ := eLpNorm b p (volume.restrict I)
  rcases eq_or_ne N 0 with hN0 | hN_pos
  · have hF0 : ∀ᵐ s ∂(volume.restrict I), b s = 0 := (eLpNorm_eq_zero_iff hp0).1 hN0
    have hInt0 (t : ℝ) : ∫ s in I ∩ Iio t, ((U s)†) (F s) = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hsub : ∀ᵐ s ∂(volume.restrict (I ∩ Iio t)), b s = 0 :=
        ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hF0
      filter_upwards [hsub] with s hs
      have hFs0 : F s = 0 :=
        Lp.ext (((eLpNorm_eq_zero_iff hr₂').1 hs).trans (Lp.coeFn_zero ℂ 2 μ).symm)
      rw [hFs0, map_zero]
      rfl
    have hlhs : (fun t ↦ eLpNorm (U t (∫ s in I ∩ Iio t, ((U s)†) (F s))) r₁ μ) = 0 := by
      ext t
      rw [hInt0 t, map_zero, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero]
      rfl
    rw [hlhs, eLpNorm_zero]
    exact zero_le
  rcases eq_or_ne M ∞ with rfl | hM_ne_top
  · rw [ENNReal.mul_top hCK_ne_zero, ENNReal.top_mul hN_pos]
    exact le_top
  rcases eq_or_ne M 0 with rfl | hM_pos
  · have hq_ae (a : ℚ) :
        ∀ᵐ τ ∂(volume.restrict I),
          eLpNorm (U τ (∫ s in I ∩ Iio (a : ℝ), ((U s)†) (F s))) r₁ μ = 0 := by
      have hle := hM (I ∩ Iio (a : ℝ)) (hI.inter measurableSet_Iio) inter_subset_left
      rw [zero_mul] at hle
      exact (eLpNorm_eq_zero_iff hq0).1 (le_antisymm hle zero_le)
    have hall_q : ∀ᵐ τ ∂(volume.restrict I), ∀ a : ℚ,
        U τ (∫ s in I ∩ Iio (a : ℝ), ((U s)†) (F s)) = 0 := by
      rw [ae_all_iff]
      intro a
      filter_upwards [hq_ae a] with τ hτ
      exact Lp.ext (((eLpNorm_eq_zero_iff hr₁0).1 hτ).trans (Lp.coeFn_zero ℂ 2 μ).symm)
    have hvanish : ∀ᵐ τ ∂(volume.restrict I),
        eLpNorm (U τ (∫ s in I ∩ Iio τ, ((U s)†) (F s))) r₁ μ = 0 := by
      filter_upwards [hall_q] with τ hτ
      have hex_q (n : ℕ) : ∃ a : ℚ, τ - ((n : ℝ) + 1)⁻¹ < (a : ℝ) ∧ (a : ℝ) < τ :=
        exists_rat_btwn (sub_lt_self τ (inv_pos.2 (by positivity)))
      choose a ha_lo ha_hi using hex_q
      have ha_tend : Tendsto (fun n : ℕ ↦ (a n : ℝ)) atTop (𝓝 τ) := by
        have hlo_tend : Tendsto (fun n : ℕ ↦ τ - ((n : ℝ) + 1)⁻¹) atTop (𝓝 τ) := by
          have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [sub_zero] using (tendsto_const_nhds (x := τ)).sub h1
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_tend tendsto_const_nhds
          (fun n ↦ (ha_lo n).le) (fun n ↦ (ha_hi n).le)
      have hint_tend : Tendsto (fun n : ℕ ↦ ∫ s in I ∩ Iio (a n : ℝ), ((U s)†) (F s))
          atTop (𝓝 (∫ s in I ∩ Iio τ, ((U s)†) (F s))) :=
        (hcont_ret.tendsto τ).comp ha_tend
      have hU_tend := ((U τ).continuous.tendsto _).comp hint_tend
      have hU_zero : Tendsto (fun n : ℕ ↦ U τ (∫ s in I ∩ Iio (a n : ℝ), ((U s)†) (F s)))
          atTop (𝓝 0) := by
        simpa only [hτ] using (tendsto_const_nhds (x := (0 : Lp ℂ 2 μ)))
      have heq : U τ (∫ s in I ∩ Iio τ, ((U s)†) (F s)) = 0 :=
        tendsto_nhds_unique hU_tend hU_zero
      rw [heq, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero]
    rw [(eLpNorm_eq_zero_iff hq0).2 hvanish]
    exact zero_le
  rcases eq_or_ne N ∞ with hN_top | hN_ne_top
  · rw [hN_top, ENNReal.mul_top (mul_ne_zero hCK_ne_zero hM_pos)]
    exact le_top
  have hL_eq : ∫⁻ s in I, b s ^ (p : ℝ) = N ^ (p : ℝ) := by
    have := eLpNorm_rpow_eq_lintegral (μ := volume.restrict I) hp0 ENNReal.coe_ne_top hb_meas
    simpa only [ENNReal.coe_toReal] using this.symm
  set L : ℝ≥0∞ := N ^ (p : ℝ)
  have hL_pos : 0 < L := ENNReal.rpow_pos (pos_iff_ne_zero.2 hN_pos) hN_ne_top
  have hL_ne_top : L ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg hp_pos.le hN_ne_top).ne
  have hL_real_pos : 0 < L.toReal := ENNReal.toReal_pos hL_pos.ne' hL_ne_top
  let m (t : ℝ) : ℝ := (∫⁻ s in I ∩ Iio t, b s ^ (p : ℝ)).toReal / L.toReal
  have hm_le_L (t : ℝ) : ∫⁻ s in I ∩ Iio t, b s ^ (p : ℝ) ≤ L := by
    rw [← hL_eq]; exact lintegral_mono_set inter_subset_left
  have hm_ne_top (t : ℝ) : ∫⁻ s in I ∩ Iio t, b s ^ (p : ℝ) ≠ ∞ :=
    ne_top_of_le_ne_top hL_ne_top (hm_le_L t)
  have hm_mono : Monotone m := fun t₁ t₂ hle ↦
    div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (hm_ne_top t₂)
        (lintegral_mono_set (inter_subset_inter_right I (Iio_subset_Iio hle))))
      ENNReal.toReal_nonneg
  have hm_nonneg (t : ℝ) : 0 ≤ m t := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hm_le_one (t : ℝ) : m t ≤ 1 :=
    (div_le_one hL_real_pos).2 (ENNReal.toReal_mono hL_ne_top (hm_le_L t))
  have hm_meas : Measurable m := hm_mono.measurable
  have hmass_of_osc {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ I) {δ : ℝ} (hδ : 0 ≤ δ)
      (hosc : ∀ u ∈ S, ∀ v ∈ S, u ≤ v → m v - m u ≤ δ) :
      ∫⁻ s in S, b s ^ (p : ℝ) ≤ ENNReal.ofReal δ * L := by
    by_cases hne : S.Nonempty
    · have hsub_Ico (u v : ℝ) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v) :
          ∫⁻ s in S ∩ Ico u v, b s ^ (p : ℝ) ≤ ENNReal.ofReal δ * L := by
        have hsub : S ∩ Ico u v ⊆ (I ∩ Iio v) \ (I ∩ Iio u) := by
          rintro s ⟨hsS, hsu, hsv⟩
          exact ⟨⟨hS_sub hsS, hsv⟩, fun h ↦ not_lt_of_ge hsu h.2⟩
        have hadd : (∫⁻ s in I ∩ Iio u, b s ^ (p : ℝ)) +
            (∫⁻ s in (I ∩ Iio v) \ (I ∩ Iio u), b s ^ (p : ℝ)) =
            ∫⁻ s in I ∩ Iio v, b s ^ (p : ℝ) := by
          have hun : (I ∩ Iio u) ∪ ((I ∩ Iio v) \ (I ∩ Iio u)) = I ∩ Iio v :=
            union_sdiff_cancel (inter_subset_inter_right I (Iio_subset_Iio huv))
          have hlu := lintegral_union (μ := volume) (f := fun s ↦ b s ^ (p : ℝ))
            (A := I ∩ Iio u) (B := (I ∩ Iio v) \ (I ∩ Iio u))
            ((hI.inter measurableSet_Iio).diff (hI.inter measurableSet_Iio))
            disjoint_sdiff_self_right
          rw [← hlu, hun]
        have hfin_u := hm_ne_top u
        have hfin_v := hm_ne_top v
        have hfin_d : ∫⁻ s in (I ∩ Iio v) \ (I ∩ Iio u), b s ^ (p : ℝ) ≠ ∞ :=
          ne_top_of_le_ne_top hfin_v (lintegral_mono_set sdiff_subset)
        refine (lintegral_mono_set hsub).trans ?_
        rw [← ENNReal.toReal_le_toReal hfin_d
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL_ne_top)]
        have hreal_add := congrArg ENNReal.toReal hadd
        rw [ENNReal.toReal_add hfin_u hfin_d] at hreal_add
        have hm_diff : m v - m u =
            (∫⁻ s in (I ∩ Iio v) \ (I ∩ Iio u), b s ^ (p : ℝ)).toReal / L.toReal := by
          simp only [m]
          rw [← sub_div, ← hreal_add, add_sub_cancel_left]
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ]
        exact (div_le_iff₀ hL_real_pos).1 (hm_diff ▸ hosc u hu v hv huv)
      obtain ⟨u, v, hu_mem, hv_mem, huv, hu_anti, hv_mono, hcover⟩ :=
        exists_antitone_monotone_Ico_cover hne
      rw [setLIntegral_congr hcover]
      have hset_mono : Monotone fun n : ℕ ↦ S ∩ Ico (u n) (v n) :=
        fun _ _ hle ↦ inter_subset_inter_right _ (Ico_subset_Ico (hu_anti hle) (hv_mono hle))
      have hrew_int (T : Set ℝ) (hTm : MeasurableSet T) (hTsub : T ⊆ I) :
          ∫⁻ s in T, b s ^ (p : ℝ) = ∫⁻ s in I, T.indicator (fun s ↦ b s ^ (p : ℝ)) s := by
        rw [lintegral_indicator hTm, Measure.restrict_restrict hTm,
          inter_eq_self_of_subset_left hTsub]
      rw [hrew_int _ (MeasurableSet.iUnion fun _ ↦ hS_meas.inter measurableSet_Ico)
        (iUnion_subset fun _ ↦ inter_subset_left.trans hS_sub)]
      have hsup_ind :
          (⋃ n : ℕ, S ∩ Ico (u n) (v n)).indicator (fun s ↦ b s ^ (p : ℝ)) =
            fun s ↦ ⨆ n : ℕ, (S ∩ Ico (u n) (v n)).indicator (fun s ↦ b s ^ (p : ℝ)) s := by
        ext s
        by_cases hs : s ∈ ⋃ n : ℕ, S ∩ Ico (u n) (v n)
        · rw [Set.indicator_of_mem hs]
          obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 hs
          refine le_antisymm ?_ (iSup_le fun n ↦ by
            by_cases hn : s ∈ S ∩ Ico (u n) (v n) <;> simp [hn])
          calc b s ^ (p : ℝ)
              = (S ∩ Ico (u n₀) (v n₀)).indicator (fun s ↦ b s ^ (p : ℝ)) s :=
                (Set.indicator_of_mem hn₀ (fun s ↦ b s ^ (p : ℝ))).symm
            _ ≤ ⨆ n : ℕ, (S ∩ Ico (u n) (v n)).indicator (fun s ↦ b s ^ (p : ℝ)) s :=
                le_iSup (fun n ↦ (S ∩ Ico (u n) (v n)).indicator (fun s ↦ b s ^ (p : ℝ)) s) n₀
        · rw [Set.indicator_of_notMem hs]
          symm
          refine ENNReal.iSup_eq_zero.2 fun n ↦ ?_
          rw [Set.indicator_of_notMem (fun h ↦ hs (mem_iUnion.2 ⟨n, h⟩))]
      rw [hsup_ind, lintegral_iSup'
        (fun n ↦ (hb_meas.pow_const _).indicator (hS_meas.inter measurableSet_Ico))
        (ae_of_all _ fun s n₁ n₂ hle ↦ by
          dsimp only
          by_cases hs : s ∈ S ∩ Ico (u n₁) (v n₁)
          · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hset_mono hle hs)]
          · rw [Set.indicator_of_notMem hs]; exact zero_le)]
      refine iSup_le fun n ↦ ?_
      rw [← hrew_int _ (hS_meas.inter measurableSet_Ico) (inter_subset_left.trans hS_sub)]
      exact hsub_Ico (u n) (v n) (hu_mem n) (hv_mem n) (huv n)
    · rw [not_nonempty_iff_eq_empty.1 hne, setLIntegral_empty]
      exact zero_le
  let E0 (j k : ℕ) : Set ℝ :=
    I ∩ m ⁻¹' Ico ((2 * k : ℝ) / (2 : ℝ) ^ (j + 1)) ((2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1))
  let E1 (j k : ℕ) : Set ℝ :=
    I ∩ {t : ℝ | (2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ m t ∧
      (m t < (2 * k + 2 : ℝ) / (2 : ℝ) ^ (j + 1) ∨ (m t = 1 ∧ k + 1 = 2 ^ j))}
  have hE0_meas (j k : ℕ) : MeasurableSet (E0 j k) := hI.inter (hm_meas measurableSet_Ico)
  have hE1_meas (j k : ℕ) : MeasurableSet (E1 j k) := by
    refine hI.inter ?_
    have h1 : MeasurableSet {t : ℝ | (2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ m t} :=
      hm_meas measurableSet_Ici
    have h2 : MeasurableSet {t : ℝ | m t < (2 * k + 2 : ℝ) / (2 : ℝ) ^ (j + 1)} :=
      hm_meas measurableSet_Iio
    have h3 : MeasurableSet {t : ℝ | m t = 1 ∧ k + 1 = 2 ^ j} :=
      (hm_meas (measurableSet_singleton 1)).inter (MeasurableSet.const _)
    exact h1.inter (h2.union h3)
  have hE0_mass (j k : ℕ) :
      ∫⁻ s in E0 j k, b s ^ (p : ℝ) ≤ (2 : ℝ≥0∞) ^ (-((j + 1 : ℕ) : ℝ)) * L := by
    have h1 : ENNReal.ofReal (((2 : ℝ) ^ (j + 1))⁻¹) = (2 : ℝ≥0∞) ^ (-((j + 1 : ℕ) : ℝ)) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_natCast,
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat]
    rw [← h1]
    refine hmass_of_osc (hE0_meas j k) inter_subset_left (by positivity) fun u hu v hv _ ↦ ?_
    have hu1 : (2 * k : ℝ) / (2 : ℝ) ^ (j + 1) ≤ m u := hu.2.1
    have hv2 : m v < (2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1) := hv.2.2
    have hsub : (2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1) - (2 * k : ℝ) / (2 : ℝ) ^ (j + 1) =
        ((2 : ℝ) ^ (j + 1))⁻¹ := by
      rw [← sub_div, add_sub_cancel_left, one_div]
    linarith
  have hE0_eLp (j k : ℕ) :
      eLpNorm b p (volume.restrict (E0 j k)) ≤ (2 : ℝ≥0∞) ^ (-((j + 1 : ℕ) : ℝ) / (p : ℝ)) * N := by
    have hpow := eLpNorm_rpow_eq_lintegral (μ := volume.restrict (E0 j k)) hp0 ENNReal.coe_ne_top
      (hb_meas.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
    simp only [ENNReal.coe_toReal] at hpow
    have hle : eLpNorm b p (volume.restrict (E0 j k)) ^ (p : ℝ) ≤
        ((2 : ℝ≥0∞) ^ (-((j + 1 : ℕ) : ℝ) / (p : ℝ)) * N) ^ (p : ℝ) := by
      rw [hpow, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
        div_mul_cancel₀ _ hp_pos.ne']
      exact hE0_mass j k
    exact (ENNReal.rpow_le_rpow_iff hp_pos).1 hle
  have hE1_disj (j : ℕ) : Pairwise (Disjoint on fun k : Fin (2 ^ j) ↦ E1 j k) := by
    have hlt_disj (k₁ k₂ : Fin (2 ^ j)) (hlt : (k₁ : ℕ) < (k₂ : ℕ)) :
        Disjoint (E1 j k₁) (E1 j k₂) := by
      rw [Set.disjoint_left]
      intro t ht₁ ht₂
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
      have hlo₂ : (2 * (k₂ : ℕ) + 1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ m t := ht₂.2.1
      rcases ht₁.2.2 with hhi₁ | ⟨-, hk₁eq⟩
      · have h2k : (2 * (k₁ : ℕ) + 2 : ℝ) ≤ (2 * (k₂ : ℕ) + 1 : ℝ) := by
          have : 2 * (k₁ : ℕ) + 2 ≤ 2 * (k₂ : ℕ) + 1 := by omega
          exact_mod_cast this
        have : (2 * (k₁ : ℕ) + 2 : ℝ) / (2 : ℝ) ^ (j + 1) ≤
            (2 * (k₂ : ℕ) + 1 : ℝ) / (2 : ℝ) ^ (j + 1) :=
          div_le_div_of_nonneg_right h2k hpow_pos.le
        linarith
      · omega
    intro k₁ k₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_disj k₁ k₂ hlt
    · exact (hlt_disj k₂ k₁ hgt).symm
  have hlevel_zero (t : ℝ) :
      ∫ s in {s ∈ I ∩ Iio t | m s = m t}, ((U s)†) (F s) = 0 := by
    set S := {s ∈ I ∩ Iio t | m s = m t}
    have hSm : MeasurableSet S :=
      (hI.inter measurableSet_Iio).inter (hm_meas (measurableSet_singleton (m t)))
    have hSsub : S ⊆ I := fun _ hs ↦ hs.1.1
    have hmass0 : ∫⁻ s in S, b s ^ (p : ℝ) = 0 := by
      have hle := hmass_of_osc hSm hSsub le_rfl fun u hu v hv _ ↦ by
        rw [hu.2, hv.2, sub_self]
      simpa using hle
    have hb0 : ∀ᵐ s ∂(volume.restrict S), b s = 0 := by
      have hp0' := (lintegral_eq_zero_iff' ((hb_meas.mono_measure
        (Measure.restrict_mono hSsub le_rfl)).pow_const _)).1 hmass0
      filter_upwards [hp0'] with s hs
      exact (ENNReal.rpow_eq_zero_iff.1 hs).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 hp_pos.not_gt)
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hb0] with s hs
    have hFs0 : F s = 0 :=
      Lp.ext (((eLpNorm_eq_zero_iff hr₂').1 hs).trans (Lp.coeFn_zero ℂ 2 μ).symm)
    rw [hFs0, map_zero]
    rfl
  let vjk (j k : ℕ) : Lp ℂ 2 μ := ∫ s in E0 j k, ((U s)†) (F s)
  let w (j : ℕ) (t : ℝ) : Lp ℂ 2 μ :=
    ∑ k : Fin (2 ^ j), (E1 j k).indicator (fun τ ↦ U τ (vjk j k)) t
  have hpoint (t : ℝ) (ht : t ∈ I) :
      eLpNorm (U t (∫ s in I ∩ Iio t, ((U s)†) (F s))) r₁ μ ≤
        ∑' j : ℕ, eLpNorm (w j t) r₁ μ := by
    classical
    set Slt := {s ∈ I ∩ Iio t | m s < m t}
    set Seq := {s ∈ I ∩ Iio t | m s = m t}
    have hSeq_m : MeasurableSet Seq :=
      (hI.inter measurableSet_Iio).inter (hm_meas (measurableSet_singleton (m t)))
    have hunion : I ∩ Iio t = Slt ∪ Seq := by
      ext s
      constructor
      · intro hs
        rcases (hm_mono hs.2.le).lt_or_eq with hlt | heq
        · exact Or.inl ⟨hs, hlt⟩
        · exact Or.inr ⟨hs, heq⟩
      · rintro (⟨hs, -⟩ | ⟨hs, -⟩) <;> exact hs
    have hdisj_lt_eq : Disjoint Slt Seq := Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.ne h2.2
    have hint_eq : ∫ s in I ∩ Iio t, ((U s)†) (F s) = ∫ s in Slt, ((U s)†) (F s) := by
      rw [hunion, setIntegral_union hdisj_lt_eq hSeq_m
        (hUF.mono_set (fun _ h ↦ h.1.1)) (hUF.mono_set (fun _ h ↦ h.1.1)),
        hlevel_zero t, add_zero]
    let A (j : ℕ) : Set ℝ := ⋃ k : Fin (2 ^ j), if t ∈ E1 j k then E0 j k else ∅
    have hA_meas (j : ℕ) : MeasurableSet (A j) :=
      MeasurableSet.iUnion fun k ↦ by split_ifs <;> [exact hE0_meas j k; exact MeasurableSet.empty]
    have hA_union : (⋃ j : ℕ, A j) = Slt := by
      ext s
      simp only [mem_iUnion, A]
      constructor
      · rintro ⟨j, k, hsk⟩
        by_cases htE : t ∈ E1 j k
        · rw [ite_eq_left htE] at hsk
          have hlt_m : m s < m t := lt_of_lt_of_le hsk.2.2 htE.2.1
          have hlt_s : s < t := by
            by_contra! hle
            exact not_lt_of_ge (hm_mono hle) hlt_m
          exact ⟨⟨hsk.1, hlt_s⟩, hlt_m⟩
        · rw [ite_eq_right htE] at hsk; exact False.elim hsk
      · rintro ⟨⟨hsI, -⟩, hlt_m⟩
        obtain ⟨⟨j, k⟩, ⟨hk_lt, h1, h2, h3, h4⟩, -⟩ :=
          existsUnique_dyadic_split (hm_nonneg s) hlt_m (hm_le_one t)
        refine ⟨j, ⟨k, hk_lt⟩, ?_⟩
        have htE : t ∈ E1 j k := ⟨ht, h3, h4⟩
        rw [ite_eq_left htE]
        exact ⟨hsI, h1, h2⟩
    have hA_disj : Pairwise (Disjoint on A) := by
      intro j₁ j₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro s hs₁ hs₂
      simp only [A, mem_iUnion] at hs₁ hs₂
      obtain ⟨k₁, hk₁⟩ := hs₁
      obtain ⟨k₂, hk₂⟩ := hs₂
      by_cases ht₁ : t ∈ E1 j₁ k₁
      · rw [ite_eq_left ht₁] at hk₁
        by_cases ht₂ : t ∈ E1 j₂ k₂
        · rw [ite_eq_left ht₂] at hk₂
          have hlt_m : m s < m t := lt_of_lt_of_le hk₁.2.2 ht₁.2.1
          obtain ⟨p, _, hp_uniq⟩ := existsUnique_dyadic_split (hm_nonneg s) hlt_m (hm_le_one t)
          have hp₁ : (j₁, (k₁ : ℕ)) = p :=
            hp_uniq (j₁, k₁) ⟨k₁.2, hk₁.2.1, hk₁.2.2, ht₁.2.1, ht₁.2.2⟩
          have hp₂ : (j₂, (k₂ : ℕ)) = p :=
            hp_uniq (j₂, k₂) ⟨k₂.2, hk₂.2.1, hk₂.2.2, ht₂.2.1, ht₂.2.2⟩
          exact hne (congrArg Prod.fst (hp₁.trans hp₂.symm))
        · rw [ite_eq_right ht₂] at hk₂; exact hk₂
      · rw [ite_eq_right ht₁] at hk₁; exact hk₁
    have hA_int (j : ℕ) : U t (∫ s in A j, ((U s)†) (F s)) = w j t := by
      by_cases hex : ∃ k : Fin (2 ^ j), t ∈ E1 j k
      · obtain ⟨k₀, hk₀⟩ := hex
        have huniq (k : Fin (2 ^ j)) : t ∈ E1 j k ↔ k = k₀ := by
          refine ⟨fun hk ↦ ?_, fun h ↦ h ▸ hk₀⟩
          by_contra hne
          exact Set.disjoint_left.1 (hE1_disj j hne) hk hk₀
        have hAeq : A j = E0 j k₀ := by
          ext s
          simp only [A, mem_iUnion]
          constructor
          · rintro ⟨k, hk⟩
            by_cases htk : t ∈ E1 j k
            · rw [ite_eq_left htk] at hk
              rwa [(huniq k).1 htk] at hk
            · rw [ite_eq_right htk] at hk; exact False.elim hk
          · intro hs
            exact ⟨k₀, by rw [ite_eq_left hk₀]; exact hs⟩
        have hw_eq : w j t = U t (vjk j k₀) := by
          dsimp only [w]
          rw [Finset.sum_eq_single k₀]
          · exact Set.indicator_of_mem hk₀ _
          · intro k _ hne; exact Set.indicator_of_notMem (mt (huniq k).1 hne) _
          · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
        rw [hAeq, hw_eq]
      · push Not at hex
        have hAeq : A j = ∅ := by
          ext s
          simp only [A, mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
          intro k
          rw [ite_eq_right (hex k)]
          exact id
        have hw_eq : w j t = 0 := by
          dsimp only [w]
          exact Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hex k) _
        rw [hAeq, setIntegral_empty, map_zero, hw_eq]
    have hsum_int :
        HasSum (fun j : ℕ ↦ ∫ s in A j, ((U s)†) (F s)) (∫ s in Slt, ((U s)†) (F s)) := by
      rw [← hA_union]
      exact hasSum_integral_iUnion hA_meas hA_disj
        (hUF.mono_set (by rw [hA_union]; exact fun _ h ↦ h.1.1))
    have hsum_U : HasSum (fun j : ℕ ↦ w j t) (U t (∫ s in I ∩ Iio t, ((U s)†) (F s))) := by
      rw [hint_eq]
      have hmap := hsum_int.map (U t) (U t).continuous
      have hfun : (⇑(U t) ∘ fun j ↦ ∫ s in A j, ((U s)†) (F s)) = fun j ↦ w j t :=
        funext hA_int
      rwa [hfun] at hmap
    exact eLpNorm_Lp_le_tsum_of_hasSum hr₁ hsum_U
  have hw_meas (j : ℕ) : AEMeasurable (fun t ↦ eLpNorm (w j t) r₁ μ) (volume.restrict I) := by
    have hwm : AEStronglyMeasurable (w j) (volume.restrict I) := by
      have : w j = ∑ k : Fin (2 ^ j), (E1 j k).indicator (fun τ ↦ U τ (vjk j k)) := by
        funext t; simp [w]
      rw [this]
      exact Finset.aestronglyMeasurable_sum _ fun k _ ↦
        (hU_meas (vjk j k)).restrict.indicator (hE1_meas j k)
    exact hwm.aemeasurable_eLpNorm_Lp .rfl r₁
  have hlevel_bound (j : ℕ) :
      eLpNorm (fun t ↦ eLpNorm (w j t) r₁ μ) q (volume.restrict I) ≤
        (2 : ℝ≥0∞) ^ (-(1 / (p : ℝ))) * γ ^ j * M * N := by
    have hpoint_pow (t : ℝ) :
        eLpNorm (w j t) r₁ μ ^ (q : ℝ) =
          ∑ k : Fin (2 ^ j),
            (E1 j k).indicator (fun τ ↦ eLpNorm (U τ (vjk j k)) r₁ μ ^ (q : ℝ)) t := by
      by_cases hex : ∃ k : Fin (2 ^ j), t ∈ E1 j k
      · obtain ⟨k₀, hk₀⟩ := hex
        have huniq (k : Fin (2 ^ j)) : t ∈ E1 j k ↔ k = k₀ := by
          refine ⟨fun hk ↦ ?_, fun h ↦ h ▸ hk₀⟩
          by_contra hne
          exact Set.disjoint_left.1 (hE1_disj j hne) hk hk₀
        have hw_eq : w j t = U t (vjk j k₀) := by
          dsimp only [w]
          rw [Finset.sum_eq_single k₀]
          · exact Set.indicator_of_mem hk₀ _
          · intro k _ hne; exact Set.indicator_of_notMem (mt (huniq k).1 hne) _
          · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
        rw [hw_eq, Finset.sum_eq_single k₀]
        · exact (Set.indicator_of_mem hk₀
            (fun τ ↦ eLpNorm (U τ (vjk j k₀)) r₁ μ ^ (q : ℝ))).symm
        · intro k _ hne; exact Set.indicator_of_notMem (mt (huniq k).1 hne) _
        · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
      · push Not at hex
        have hw_eq : w j t = 0 := by
          dsimp only [w]
          exact Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hex k) _
        rw [hw_eq, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero,
          ENNReal.zero_rpow_of_pos hq_pos]
        symm
        exact Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hex k) _
    have hlhs_pow :
        eLpNorm (fun t ↦ eLpNorm (w j t) r₁ μ) q (volume.restrict I) ^ (q : ℝ) ≤
          ((2 : ℝ≥0∞) ^ (-(1 / (p : ℝ))) * γ ^ j * M * N) ^ (q : ℝ) := by
      have heq := eLpNorm_rpow_eq_lintegral (μ := volume.restrict I) hq0 ENNReal.coe_ne_top
        (hw_meas j)
      simp only [ENNReal.coe_toReal] at heq
      rw [heq]
      simp_rw [hpoint_pow]
      have htsum_eq :
          (∫⁻ t in I, ∑ k : Fin (2 ^ j),
            (E1 j k).indicator (fun τ ↦ eLpNorm (U τ (vjk j k)) r₁ μ ^ (q : ℝ)) t) =
          ∑ k : Fin (2 ^ j), ∫⁻ t in I,
            (E1 j k).indicator (fun τ ↦ eLpNorm (U τ (vjk j k)) r₁ μ ^ (q : ℝ)) t := by
        have h1 : (fun t ↦ ∑ k : Fin (2 ^ j),
              (E1 j k).indicator (fun τ ↦ eLpNorm (U τ (vjk j k)) r₁ μ ^ (q : ℝ)) t) =
            fun t ↦ ∑' k : Fin (2 ^ j),
              (E1 j k).indicator (fun τ ↦ eLpNorm (U τ (vjk j k)) r₁ μ ^ (q : ℝ)) t :=
          funext fun t ↦ (tsum_fintype _).symm
        rw [h1, lintegral_tsum (β := Fin (2 ^ j)) (μ := volume.restrict I)
          (f := fun k t ↦ (E1 j k).indicator
            (fun τ ↦ eLpNorm (U τ (vjk j k)) r₁ μ ^ (q : ℝ)) t)
          (fun k ↦
            (((hU_meas (vjk j k)).restrict.aemeasurable_eLpNorm_Lp .rfl r₁).pow_const _).indicator
              (hE1_meas j k)), tsum_fintype]
      rw [htsum_eq]
      have hterm (k : Fin (2 ^ j)) :
          ∫⁻ t in I,
            (E1 j k).indicator (fun τ ↦ eLpNorm (U τ (vjk j k)) r₁ μ ^ (q : ℝ)) t ≤
            (M * ((2 : ℝ≥0∞) ^ (-((j + 1 : ℕ) : ℝ) / (p : ℝ)) * N)) ^ (q : ℝ) := by
        have h1 : ∫⁻ t in I,
            (E1 j k).indicator (fun τ ↦ eLpNorm (U τ (vjk j k)) r₁ μ ^ (q : ℝ)) t ≤
            ∫⁻ t in I, eLpNorm (U t (vjk j k)) r₁ μ ^ (q : ℝ) :=
          lintegral_mono fun t ↦ Set.indicator_le_self _ _ t
        have h2 : ∫⁻ t in I, eLpNorm (U t (vjk j k)) r₁ μ ^ (q : ℝ) =
            eLpNorm (fun t ↦ eLpNorm (U t (vjk j k)) r₁ μ) q (volume.restrict I) ^ (q : ℝ) := by
          have := eLpNorm_rpow_eq_lintegral (μ := volume.restrict I) hq0 ENNReal.coe_ne_top
            ((hU_meas (vjk j k)).restrict.aemeasurable_eLpNorm_Lp .rfl r₁)
          simpa only [ENNReal.coe_toReal] using this.symm
        refine h1.trans ?_
        rw [h2]
        refine ENNReal.rpow_le_rpow ?_ hq_pos.le
        exact (hM (E0 j k) (hE0_meas j k) inter_subset_left).trans
          (mul_le_mul_right (hE0_eLp j k) M)
      refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      have hrpow_id : (2 : ℝ≥0∞) ^ j * ((2 : ℝ≥0∞) ^ (-((j + 1 : ℕ) : ℝ) / (p : ℝ))) ^ (q : ℝ) =
          ((2 : ℝ≥0∞) ^ (-(1 / (p : ℝ))) * γ ^ j) ^ (q : ℝ) := by
        rw [← ENNReal.rpow_natCast (2 : ℝ≥0∞) j, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
          ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_natCast γ j, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
        congr 1
        simp only [β]
        push_cast
        have hqne : (q : ℝ) ≠ 0 := hq_pos.ne'
        field_simp
        ring
      have hfinal :
          (2 : ℝ≥0∞) ^ j * (M * ((2 : ℝ≥0∞) ^ (-((j + 1 : ℕ) : ℝ) / (p : ℝ)) * N)) ^ (q : ℝ) =
            ((2 : ℝ≥0∞) ^ (-(1 / (p : ℝ))) * γ ^ j * M * N) ^ (q : ℝ) := by
        calc (2 : ℝ≥0∞) ^ j * (M * ((2 : ℝ≥0∞) ^ (-((j + 1 : ℕ) : ℝ) / (p : ℝ)) * N)) ^ (q : ℝ)
            = (2 : ℝ≥0∞) ^ j * (((2 : ℝ≥0∞) ^ (-((j + 1 : ℕ) : ℝ) / (p : ℝ))) ^ (q : ℝ) *
                (M * N) ^ (q : ℝ)) := by
                rw [mul_left_comm M, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
          _ = ((2 : ℝ≥0∞) ^ j * ((2 : ℝ≥0∞) ^ (-((j + 1 : ℕ) : ℝ) / (p : ℝ))) ^ (q : ℝ)) *
                (M * N) ^ (q : ℝ) := by rw [mul_assoc]
          _ = ((2 : ℝ≥0∞) ^ (-(1 / (p : ℝ))) * γ ^ j) ^ (q : ℝ) * (M * N) ^ (q : ℝ) := by
                rw [hrpow_id]
          _ = ((2 : ℝ≥0∞) ^ (-(1 / (p : ℝ))) * γ ^ j * M * N) ^ (q : ℝ) := by
                rw [← ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
                congr 1
                ring
      exact hfinal.le
    exact (ENNReal.rpow_le_rpow_iff hq_pos).1 hlhs_pow
  have hret_meas :
      AEStronglyMeasurable
        (fun t ↦ eLpNorm (U t (∫ s in I ∩ Iio t, ((U s)†) (F s))) r₁ μ) (volume.restrict I) := by
    have hU_ret : AEStronglyMeasurable
        (fun t ↦ U t (∫ s in I ∩ Iio t, ((U s)†) (F s))) (volume.restrict I) :=
      aestronglyMeasurable_clm_apply (fun x ↦ (hU_meas x).restrict) hcont_ret.aestronglyMeasurable
    exact (hU_ret.aemeasurable_eLpNorm_Lp .rfl r₁).aestronglyMeasurable
  calc eLpNorm (fun t ↦ eLpNorm (U t (∫ s in I ∩ Iio t, ((U s)†) (F s))) r₁ μ) q
        (volume.restrict I)
      ≤ eLpNorm (fun t ↦ ∑' j : ℕ, eLpNorm (w j t) r₁ μ) q (volume.restrict I) := by
          refine eLpNorm_mono_eNorm_ae hret_meas ?_
          filter_upwards [ae_restrict_mem hI] with t ht
          simpa only [eNorm_eq_self] using hpoint t ht
    _ ≤ ∑' j : ℕ, eLpNorm (fun t ↦ eLpNorm (w j t) r₁ μ) q (volume.restrict I) :=
          eLpNorm_tsum_ennreal_le hq1 hw_meas
    _ ≤ ∑' j : ℕ, (2 : ℝ≥0∞) ^ (-(1 / (p : ℝ))) * γ ^ j * M * N :=
          tsum_le_tsum hlevel_bound
    _ = (2 : ℝ≥0∞) ^ (-(1 / (p : ℝ))) * (∑' j : ℕ, γ ^ j) * M * N := by
          simp_rw [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ = (2 : ℝ≥0∞) ^ (-(1 / (p : ℝ))) * (1 - γ)⁻¹ * M * N := by
          rw [ENNReal.tsum_geometric]

end ChristKiselev

end TauCeti
