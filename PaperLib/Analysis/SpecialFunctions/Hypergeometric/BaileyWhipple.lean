module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Bailey's `${}_2F_1(1 / 2)`, Whipple's `${}_3F_2(1)`, and Digamma `${}_3F_2(1)` Summation

This module proves Bailey's half-argument `${}_2F_1` summation theorem, Whipple's
`${}_3F_2(a, 1 - a, c; e, 2c + 1 - e; 1)` summation theorem (and its `c = 1` specialization
`${}_3F_2(a, 1 - a, 1; e, 3 - e; 1)`), and the digamma and trigamma `${}_3F_2(a, 1, 1; c, 2; 1)`
summation formulas:

1. **Bailey's `${}_2F_1(a, 1 - a; e; 1 / 2)` and Whipple's `${}_3F_2(1)` summation**:
   Bailey's half-argument evaluation (`PaperLib.Real.hasSum_bailey_half`,
   `PaperLib.Real.ordinaryHypergeometric_self_one_sub_half`) via `e → e + 2` telescoping, and
   Whipple's `${}_3F_2(a, 1 - a, c; e, 2c + 1 - e; 1)` summation
   (`PaperLib.Real.hasSum_whipple_general`) via `c → c + 1` telescoping to Bailey's limit,
   specializing at `c = 1` to `PaperLib.Real.hasSum_whipple_one_of_ne`,
   `PaperLib.Real.hasSum_whipple_one`, `PaperLib.Real.tsum_whipple_one`, and
   `PaperLib.Hypergeometric.generalized_whipple_three_two`.
2. **Digamma and trigamma `${}_3F_2(a, 1, 1; c, 2; 1)` summation**:
   proved via exact `c → c + 1` reduction to Gauss's `${}_2F_1(a, 1; c + 1; 1)` sum and Gauss's
   digamma series (`PaperLib.Real.hasSum_ascPochhammer_div_mul_succ_of_ne`,
   `PaperLib.Real.hasSum_ascPochhammer_div_mul_succ`,
   `PaperLib.Real.tsum_ascPochhammer_div_mul_succ`,
   `PaperLib.Hypergeometric.generalized_digamma_three_two`), together with the `a = 1` trigamma
   evaluation `PaperLib.Real.hasSum_ascPochhammer_one_div_mul_succ` and Basel case
   `PaperLib.Real.hasSum_one_div_natCast_add_one_sq`.
3. **Concrete witness and boundary sharpness**:
   odd-square evaluation `PaperLib.Real.hasSum_inv_two_mul_add_one_sq` (`π² / 8`) from Whipple's
   theorem at `(a, e) = (1 / 2, 3 / 2)` and harmonic boundary divergence
   `PaperLib.Real.not_summable_ascPochhammer_div_mul_succ_self` at `a = c`.

## Main declarations

* `PaperLib.Real.hasSum_bailey_half`, `PaperLib.Real.ordinaryHypergeometric_self_one_sub_half`,
  `PaperLib.Real.summable_abs_whipple_general`, `PaperLib.Real.hasSum_whipple_general`,
  `PaperLib.Real.hasSum_whipple_one_of_ne`, `PaperLib.Real.hasSum_whipple_one`,
  `PaperLib.Real.tsum_whipple_one`, `PaperLib.Hypergeometric.generalized_whipple_three_two`.
* `PaperLib.Real.summable_abs_ascPochhammer_div_mul_succ`,
  `PaperLib.Real.hasSum_ascPochhammer_div_mul_succ_of_ne`,
  `PaperLib.Real.hasSum_ascPochhammer_div_mul_succ`,
  `PaperLib.Real.tsum_ascPochhammer_div_mul_succ`,
  `PaperLib.Real.hasSum_ascPochhammer_one_div_mul_succ`,
  `PaperLib.Real.hasSum_one_div_natCast_add_one_sq`,
  `PaperLib.Hypergeometric.generalized_digamma_three_two`.
* `PaperLib.Real.hasSum_inv_two_mul_add_one_sq`,
  `PaperLib.Real.not_summable_ascPochhammer_div_mul_succ_self`.
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Asymptotics Nat Topology

section Helpers

private lemma ascPochhammer_eval_ne_zero {c : ℝ} (hc : ∀ k : ℕ, c + k ≠ 0) (n : ℕ) :
    (ascPochhammer ℝ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

private lemma ascPochhammer_mono (n : ℕ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (ascPochhammer ℝ n).eval u ≤ (ascPochhammer ℝ n).eval v := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      ((ascPochhammer_pos j u hu).le.trans ih)

private lemma ascPochhammer_eval_eq_prod_range (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ n).eval a = ∏ j ∈ range n, (a + j) := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma tendsto_prod_range_const {k : ℕ} {f : ℕ → ℕ → ℝ} {c : ℝ}
    (hf : ∀ j ∈ range k, Tendsto (fun m : ℕ ↦ f m j) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ ↦ ∏ j ∈ range k, f m j) atTop (𝓝 (c ^ k)) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have ih' := ih fun j hj ↦ hf j (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)))
    have hn := hf n (mem_range.mpr (Nat.lt_succ_self n))
    rw [pow_succ]
    exact (ih'.mul hn).congr fun m ↦ (prod_range_succ (f m) n).symm

private lemma isEquivalent_pochhammer_three_div_three {α₁ α₂ α₃ β₁ β₂ β₃ : ℝ}
    (hα₁ : ∀ k : ℕ, α₁ ≠ -k) (hα₂ : ∀ k : ℕ, α₂ ≠ -k) (hα₃ : ∀ k : ℕ, α₃ ≠ -k)
    (hβ₁ : ∀ k : ℕ, β₁ + k ≠ 0) (hβ₂ : ∀ k : ℕ, β₂ + k ≠ 0) (hβ₃ : ∀ k : ℕ, β₃ + k ≠ 0) :
    (fun n : ℕ ↦
      ((ascPochhammer ℝ n).eval α₁ * (ascPochhammer ℝ n).eval α₂ * (ascPochhammer ℝ n).eval α₃) /
        ((ascPochhammer ℝ n).eval β₁ * (ascPochhammer ℝ n).eval β₂ *
          (ascPochhammer ℝ n).eval β₃)) ~[atTop]
      fun n : ℕ ↦
        (Real.Gamma β₁ * Real.Gamma β₂ * Real.Gamma β₃ /
          (Real.Gamma α₁ * Real.Gamma α₂ * Real.Gamma α₃)) *
          (n : ℝ) ^ (α₁ + α₂ + α₃ - (β₁ + β₂ + β₃)) := by
  have hβ₁' : ∀ k : ℕ, β₁ ≠ -k := fun k hk ↦ hβ₁ k (by linear_combination hk)
  have hβ₂' : ∀ k : ℕ, β₂ ≠ -k := fun k hk ↦ hβ₂ k (by linear_combination hk)
  have hβ₃' : ∀ k : ℕ, β₃ ≠ -k := fun k hk ↦ hβ₃ k (by linear_combination hk)
  have hGα₁ := Real.Gamma_ne_zero hα₁
  have hGα₂ := Real.Gamma_ne_zero hα₂
  have hGα₃ := Real.Gamma_ne_zero hα₃
  have hGβ₁ := Real.Gamma_ne_zero hβ₁'
  have hGβ₂ := Real.Gamma_ne_zero hβ₂'
  have hGβ₃ := Real.Gamma_ne_zero hβ₃'
  have hquot := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦
      Real.Gamma β₁ * Real.Gamma β₂ * Real.Gamma β₃ /
        (Real.Gamma α₁ * Real.Gamma α₂ * Real.Gamma α₃))).mul
    ((((Real.isEquivalent_Gamma_natCast_add_one_add (α₁ - 1)).mul
      (Real.isEquivalent_Gamma_natCast_add_one_add (α₂ - 1))).mul
      (Real.isEquivalent_Gamma_natCast_add_one_add (α₃ - 1))).div
      (((Real.isEquivalent_Gamma_natCast_add_one_add (β₁ - 1)).mul
        (Real.isEquivalent_Gamma_natCast_add_one_add (β₂ - 1))).mul
        (Real.isEquivalent_Gamma_natCast_add_one_add (β₃ - 1))))
  refine (hquot.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hGβ₁n : Real.Gamma (β₁ + n) ≠ 0 := Real.Gamma_ne_zero fun k (hk : β₁ + n = -k) ↦
      hβ₁ (n + k) (by push_cast; linear_combination hk)
    have hGβ₂n : Real.Gamma (β₂ + n) ≠ 0 := Real.Gamma_ne_zero fun k (hk : β₂ + n = -k) ↦
      hβ₂ (n + k) (by push_cast; linear_combination hk)
    have hGβ₃n : Real.Gamma (β₃ + n) ≠ 0 := Real.Gamma_ne_zero fun k (hk : β₃ + n = -k) ↦
      hβ₃ (n + k) (by push_cast; linear_combination hk)
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [show (n : ℝ) + 1 + (α₁ - 1) = α₁ + n by ring,
      show (n : ℝ) + 1 + (α₂ - 1) = α₂ + n by ring,
      show (n : ℝ) + 1 + (α₃ - 1) = α₃ + n by ring,
      show (n : ℝ) + 1 + (β₁ - 1) = β₁ + n by ring,
      show (n : ℝ) + 1 + (β₂ - 1) = β₂ + n by ring,
      show (n : ℝ) + 1 + (β₃ - 1) = β₃ + n by ring,
      ← Real.Gamma_add_nat_div_Gamma_eq α₁ hα₁, ← Real.Gamma_add_nat_div_Gamma_eq α₂ hα₂,
      ← Real.Gamma_add_nat_div_Gamma_eq α₃ hα₃, ← Real.Gamma_add_nat_div_Gamma_eq β₁ hβ₁',
      ← Real.Gamma_add_nat_div_Gamma_eq β₂ hβ₂', ← Real.Gamma_add_nat_div_Gamma_eq β₃ hβ₃']
    field_simp [hGα₁, hGα₂, hGα₃, hGβ₁, hGβ₂, hGβ₃, hGβ₁n, hGβ₂n, hGβ₃n]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [Pi.mul_apply, Pi.div_apply]
    congr 1
    have hcancel :
        (n : ℝ) ^ (α₁ - 1) * (n ! : ℝ) * ((n : ℝ) ^ (α₂ - 1) * (n ! : ℝ)) *
          ((n : ℝ) ^ (α₃ - 1) * (n ! : ℝ)) /
          ((n : ℝ) ^ (β₁ - 1) * (n ! : ℝ) * ((n : ℝ) ^ (β₂ - 1) * (n ! : ℝ)) *
            ((n : ℝ) ^ (β₃ - 1) * (n ! : ℝ))) =
        (n : ℝ) ^ (α₁ - 1) * (n : ℝ) ^ (α₂ - 1) * (n : ℝ) ^ (α₃ - 1) /
          ((n : ℝ) ^ (β₁ - 1) * (n : ℝ) ^ (β₂ - 1) * (n : ℝ) ^ (β₃ - 1)) := by
      field_simp [hfac]
    rw [hcancel, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
      ← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
    congr 1; ring

private lemma eventually_zero_pochhammer_three {α₁ α₂ α₃ : ℝ}
    (h : (∃ k : ℕ, α₁ = -k) ∨ (∃ k : ℕ, α₂ = -k) ∨ ∃ k : ℕ, α₃ = -k) :
    ∃ K : ℕ, ∀ n, K < n →
      (ascPochhammer ℝ n).eval α₁ * (ascPochhammer ℝ n).eval α₂ * (ascPochhammer ℝ n).eval α₃ =
        0 := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    refine ⟨k, fun n hkn ↦ ?_⟩ <;>
    (rw [ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) hkn]; ring)

private lemma summable_abs_pochhammer_three_div_three {α₁ α₂ α₃ β₁ β₂ β₃ : ℝ}
    (hβ₁ : ∀ k : ℕ, β₁ + k ≠ 0) (hβ₂ : ∀ k : ℕ, β₂ + k ≠ 0) (hβ₃ : ∀ k : ℕ, β₃ + k ≠ 0)
    (hexp : α₁ + α₂ + α₃ + 1 < β₁ + β₂ + β₃) :
    Summable (fun n : ℕ ↦
      |((ascPochhammer ℝ n).eval α₁ * (ascPochhammer ℝ n).eval α₂ * (ascPochhammer ℝ n).eval α₃) /
        ((ascPochhammer ℝ n).eval β₁ * (ascPochhammer ℝ n).eval β₂ *
          (ascPochhammer ℝ n).eval β₃)|) := by
  by_cases hα : (∃ k : ℕ, α₁ = -k) ∨ (∃ k : ℕ, α₂ = -k) ∨ ∃ k : ℕ, α₃ = -k
  · obtain ⟨K, hK⟩ := eventually_zero_pochhammer_three hα
    refine summable_of_ne_finset_zero (s := range (K + 1)) fun n hn ↦ ?_
    rw [hK n (by rw [mem_range, not_lt] at hn; omega), zero_div, abs_zero]
  push Not at hα
  obtain ⟨hα₁, hα₂, hα₃⟩ := hα
  let C := |Real.Gamma β₁ * Real.Gamma β₂ * Real.Gamma β₃ /
    (Real.Gamma α₁ * Real.Gamma α₂ * Real.Gamma α₃)|
  have hsum := (Real.summable_nat_rpow.mpr
    (by linarith : α₁ + α₂ + α₃ - (β₁ + β₂ + β₃) < -1)).mul_left C
  refine summable_of_isBigO_nat hsum
    ((isEquivalent_pochhammer_three_div_three hα₁ hα₂ hα₃ hβ₁ hβ₂ hβ₃).isBigO.norm_left.trans
      (Asymptotics.isBigO_of_le atTop fun n ↦ ?_))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))]

private lemma tendsto_pochhammer_three_div_three_zero {α₁ α₂ α₃ β₁ β₂ β₃ : ℝ}
    (hβ₁ : ∀ k : ℕ, β₁ + k ≠ 0) (hβ₂ : ∀ k : ℕ, β₂ + k ≠ 0) (hβ₃ : ∀ k : ℕ, β₃ + k ≠ 0)
    (hexp : α₁ + α₂ + α₃ < β₁ + β₂ + β₃) :
    Tendsto (fun n : ℕ ↦
      ((ascPochhammer ℝ n).eval α₁ * (ascPochhammer ℝ n).eval α₂ * (ascPochhammer ℝ n).eval α₃) /
        ((ascPochhammer ℝ n).eval β₁ * (ascPochhammer ℝ n).eval β₂ *
          (ascPochhammer ℝ n).eval β₃)) atTop (𝓝 0) := by
  by_cases hα : (∃ k : ℕ, α₁ = -k) ∨ (∃ k : ℕ, α₂ = -k) ∨ ∃ k : ℕ, α₃ = -k
  · obtain ⟨K, hK⟩ := eventually_zero_pochhammer_three hα
    refine tendsto_atTop_of_eventually_const (i₀ := K + 1) fun n hn ↦ ?_
    rw [hK n (by omega), zero_div]
  push Not at hα
  obtain ⟨hα₁, hα₂, hα₃⟩ := hα
  have heq := isEquivalent_pochhammer_three_div_three hα₁ hα₂ hα₃ hβ₁ hβ₂ hβ₃
  have hlim : Tendsto (fun n : ℕ ↦
      (Real.Gamma β₁ * Real.Gamma β₂ * Real.Gamma β₃ /
        (Real.Gamma α₁ * Real.Gamma α₂ * Real.Gamma α₃)) *
        (n : ℝ) ^ (α₁ + α₂ + α₃ - (β₁ + β₂ + β₃))) atTop (𝓝 0) := by
    have hr := ((tendsto_rpow_neg_atTop (by linarith : 0 < (β₁ + β₂ + β₃) - (α₁ + α₂ + α₃))).comp
      tendsto_natCast_atTop_atTop).const_mul
      (Real.Gamma β₁ * Real.Gamma β₂ * Real.Gamma β₃ /
        (Real.Gamma α₁ * Real.Gamma α₂ * Real.Gamma α₃))
    rw [mul_zero] at hr
    exact hr.congr fun n ↦ by dsimp only [Function.comp_apply]; congr 2; ring
  exact heq.symm.tendsto_nhds hlim

private lemma tendsto_ascPochhammer_mul_div_mul {α β γ δ : ℝ} (hsum : α + β = γ + δ)
    (hγ : ∀ k : ℕ, γ + k ≠ 0) (hδ : ∀ k : ℕ, δ + k ≠ 0) :
    Tendsto (fun m : ℕ ↦
      ((ascPochhammer ℝ m).eval α * (ascPochhammer ℝ m).eval β) /
        ((ascPochhammer ℝ m).eval γ * (ascPochhammer ℝ m).eval δ))
      atTop (𝓝 (Real.Gamma γ * Real.Gamma δ / (Real.Gamma α * Real.Gamma β))) := by
  by_cases hα : ∃ j : ℕ, α = -j
  · obtain ⟨j, rfl⟩ := hα
    rw [Real.Gamma_neg_nat_eq_zero, zero_mul, div_zero]
    exact tendsto_atTop_of_eventually_const (i₀ := j + 1) fun m hm ↦ by
      rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), zero_mul, zero_div]
  by_cases hβ : ∃ j : ℕ, β = -j
  · obtain ⟨j, rfl⟩ := hβ
    rw [Real.Gamma_neg_nat_eq_zero, mul_zero, div_zero]
    exact tendsto_atTop_of_eventually_const (i₀ := j + 1) fun m hm ↦ by
      rw [ascPochhammer_eval_neg_natCast_of_lt (by omega), mul_zero, zero_div]
  push Not at hα hβ
  have heq := isEquivalent_pochhammer_three_div_three hα hβ
    (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k] : ∀ k : ℕ, (1 : ℝ) ≠ -k)
    hγ hδ (fun k ↦ by positivity : ∀ k : ℕ, (1 : ℝ) + k ≠ 0)
  have hconst : Tendsto (fun m : ℕ ↦
      (Real.Gamma γ * Real.Gamma δ * Real.Gamma 1 /
        (Real.Gamma α * Real.Gamma β * Real.Gamma 1)) *
        (m : ℝ) ^ (α + β + 1 - (γ + δ + 1)))
      atTop (𝓝 (Real.Gamma γ * Real.Gamma δ / (Real.Gamma α * Real.Gamma β))) := by
    simp only [show α + β + 1 - (γ + δ + 1) = 0 by linarith, Real.rpow_zero, mul_one,
      Real.Gamma_one]
    exact tendsto_const_nhds
  refine (heq.symm.tendsto_nhds hconst).congr fun m ↦ ?_
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  simp only [ascPochhammer_eval_one]
  field_simp [hm_ne]

end Helpers

namespace PaperLib.Real

open _root_.Real

/-! ### 1. Bailey's `${}_2F_1(a, 1 - a; e; 1 / 2)` and Whipple's `${}_3F_2(1)` Summation -/

private lemma tsum_bailey_step_e_two (a : ℝ) {e : ℝ} (he : ∀ k : ℕ, e + k ≠ 0) :
    (e / 2) * ((e + 1) / 2) *
        (∑' k : ℕ, ordinaryHypergeometricCoefficient a (1 - a) e k * (1 / 2 : ℝ) ^ k) =
      ((a + e) / 2) * ((1 - a + e) / 2) *
        (∑' k : ℕ, ordinaryHypergeometricCoefficient a (1 - a) (e + 2) k * (1 / 2 : ℝ) ^ k) := by
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hs0 := (hasSum_ordinaryHypergeometric a (1 - a) e hnorm).summable
  have hs2 := (hasSum_ordinaryHypergeometric a (1 - a) (e + 2) hnorm).summable
  let G : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | m + 1 =>
        (ascPochhammer ℝ (m + 1)).eval a * (ascPochhammer ℝ (m + 1)).eval (1 - a) /
          ((m ! : ℝ) * (ascPochhammer ℝ m).eval (e + 2) * (2 : ℝ) ^ m)
  have he0 : e ≠ 0 := by simpa using he 0
  have he1 : e + 1 ≠ 0 := by simpa [add_comm] using he 1
  have hpoch2 : (ascPochhammer ℝ 2).eval e = e * (e + 1) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; ring
  have htele : ∀ k : ℕ, G (k + 1) - G k =
      (a + e) * (1 - a + e) *
          (ordinaryHypergeometricCoefficient a (1 - a) (e + 2) k * (1 / 2 : ℝ) ^ k) -
        e * (e + 1) *
          (ordinaryHypergeometricCoefficient a (1 - a) e k * (1 / 2 : ℝ) ^ k) := fun k ↦ by
    cases k with
    | zero =>
      dsimp only [G]
      simp only [ordinaryHypergeometricCoefficient, pow_zero, mul_one, ascPochhammer_zero,
        eval_one, Nat.factorial_zero, Nat.cast_one, inv_one, sub_zero]
      rw [show (ascPochhammer ℝ 1).eval a = a by simp,
        show (ascPochhammer ℝ 1).eval (1 - a) = 1 - a by simp]
      ring
    | succ m =>
      have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      have h2m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      have hpoch_e2 : (ascPochhammer ℝ m).eval (e + 2) ≠ 0 :=
        ascPochhammer_eval_ne_zero (fun j ↦ by
          simpa [show e + 2 + (j : ℝ) = e + ((j + 2 : ℕ) : ℝ) by push_cast; ring]
            using he (j + 2)) m
      have hem1 : e + 1 + (m : ℝ) ≠ 0 := by
        simpa [show e + 1 + (m : ℝ) = e + ((m + 1 : ℕ) : ℝ) by push_cast; ring] using he (m + 1)
      have hem2 : e + 2 + (m : ℝ) ≠ 0 := by
        simpa [show e + 2 + (m : ℝ) = e + ((m + 2 : ℕ) : ℝ) by push_cast; ring] using he (m + 2)
      have he_m1 : (ascPochhammer ℝ (m + 1)).eval e =
          e * (e + 1) * (ascPochhammer ℝ m).eval (e + 2) / (e + 1 + (m : ℝ)) := by
        rw [eq_div_iff hem1]
        have h := Hypergeometric.ascPochhammer_eval_add 2 m e
        rw [hpoch2, show e + ((2 : ℕ) : ℝ) = e + 2 by push_cast; ring,
          show 2 + m = (m + 1) + 1 by omega, ascPochhammer_succ_eval] at h
        push_cast at h
        linear_combination h
      change G (m + 2) - G (m + 1) = _
      dsimp only [G, ordinaryHypergeometricCoefficient]
      rw [he_m1, ascPochhammer_succ_eval (m + 1) a, ascPochhammer_succ_eval (m + 1) (1 - a),
        ascPochhammer_succ_eval m (e + 2), Nat.factorial_succ m, pow_succ (2 : ℝ) m,
        one_div, inv_pow, pow_succ (2 : ℝ) m]
      push_cast
      field_simp [he0, he1, hm_fac, hm1_ne, h2m_ne, hpoch_e2, hem1, hem2]
      ring
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    suffices hs : Tendsto (fun m : ℕ ↦ G (m + 1)) atTop (𝓝 0) from
      (tendsto_add_atTop_iff_nat 1).mp hs
    have hsum_shift :=
      ((hasSum_ordinaryHypergeometric (a + 1) (2 - a) (e + 2) hnorm).summable.mul_left
        (a * (1 - a))).tendsto_atTop_zero
    refine hsum_shift.congr fun m ↦ ?_
    have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    dsimp only [G, ordinaryHypergeometricCoefficient]
    rw [Hypergeometric.ascPochhammer_eval_succ_left m a,
      Hypergeometric.ascPochhammer_eval_succ_left m (1 - a),
      show 1 - a + 1 = 2 - a by ring, one_div, inv_pow]
    field_simp [hm_fac, h2m_ne]
  have hdiff_sum := (hs2.hasSum.mul_left ((a + e) * (1 - a + e))).sub
    (hs0.hasSum.mul_left (e * (e + 1)))
  have hsum_zero : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, (G (k + 1) - G k)) atTop (𝓝 0) := by
    have hsub : (fun N : ℕ ↦ ∑ k ∈ range N, (G (k + 1) - G k)) = G :=
      funext fun N ↦ by rw [sum_range_sub, show G 0 = 0 from rfl, sub_zero]
    rwa [hsub]
  have hdiff := tendsto_nhds_unique (hdiff_sum.congr_fun htele).tendsto_sum_nat hsum_zero
  linear_combination -hdiff / 4

/-- **Bailey's `${}_2F_1(a, 1 - a; e; 1 / 2)` summation (`HasSum` form)**: for any `a, e : ℝ`
with `∀ k : ℕ, e + k ≠ 0`, `HasSum (fun k ↦ d_k(a, 1 - a, e) * (1 / 2) ^ k)`
`(Γ(e / 2) * Γ((e + 1) / 2) / (Γ((a + e) / 2) * Γ((1 - a + e) / 2)))`. -/
theorem hasSum_bailey_half (a : ℝ) {e : ℝ} (he : ∀ k : ℕ, e + k ≠ 0) :
    HasSum (fun k : ℕ ↦ ordinaryHypergeometricCoefficient a (1 - a) e k * (1 / 2 : ℝ) ^ k)
      (Real.Gamma (e / 2) * Real.Gamma ((e + 1) / 2) /
        (Real.Gamma ((a + e) / 2) * Real.Gamma ((1 - a + e) / 2))) := by
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hs := (hasSum_ordinaryHypergeometric a (1 - a) e hnorm).summable
  suffices htsum :
      (∑' k : ℕ, ordinaryHypergeometricCoefficient a (1 - a) e k * (1 / 2 : ℝ) ^ k) =
        Real.Gamma (e / 2) * Real.Gamma ((e + 1) / 2) /
          (Real.Gamma ((a + e) / 2) * Real.Gamma ((1 - a + e) / 2)) from
    htsum ▸ hs.hasSum
  let F : ℝ → ℝ := fun γ ↦
    ∑' k : ℕ, ordinaryHypergeometricCoefficient a (1 - a) γ k * (1 / 2 : ℝ) ^ k
  have he_half1 : ∀ k : ℕ, e / 2 + k ≠ 0 := fun k h ↦ he (2 * k) (by push_cast; linarith)
  have he_half2 : ∀ k : ℕ, (e + 1) / 2 + k ≠ 0 := fun k h ↦
    he (2 * k + 1) (by push_cast; linarith)
  have hiter : ∀ m : ℕ, F e =
      (((ascPochhammer ℝ m).eval ((a + e) / 2) * (ascPochhammer ℝ m).eval ((1 - a + e) / 2)) /
        ((ascPochhammer ℝ m).eval (e / 2) * (ascPochhammer ℝ m).eval ((e + 1) / 2))) *
        F (e + 2 * (m : ℝ)) := by
    intro m
    induction m with
    | zero => simp [F]
    | succ m ih =>
      have hem : ∀ k : ℕ, e + 2 * (m : ℝ) + k ≠ 0 := fun k ↦ by
        simpa [show e + 2 * (m : ℝ) + (k : ℝ) = e + ((2 * m + k : ℕ) : ℝ) by push_cast; ring]
          using he (2 * m + k)
      have hstep := tsum_bailey_step_e_two a hem
      change ((e + 2 * (m : ℝ)) / 2) * ((e + 2 * (m : ℝ) + 1) / 2) * F (e + 2 * (m : ℝ)) =
        ((a + (e + 2 * (m : ℝ))) / 2) * ((1 - a + (e + 2 * (m : ℝ))) / 2) *
          F (e + 2 * (m : ℝ) + 2) at hstep
      have hd1 : e / 2 + (m : ℝ) ≠ 0 := he_half1 m
      have hd2 : (e + 1) / 2 + (m : ℝ) ≠ 0 := he_half2 m
      have hp1 := ascPochhammer_eval_ne_zero he_half1 m
      have hp2 := ascPochhammer_eval_ne_zero he_half2 m
      have hstep_div : F (e + 2 * (m : ℝ)) =
          (((a + e) / 2 + (m : ℝ)) * ((1 - a + e) / 2 + (m : ℝ))) /
            ((e / 2 + (m : ℝ)) * ((e + 1) / 2 + (m : ℝ))) *
            F (e + 2 * ((m + 1 : ℕ) : ℝ)) := by
        rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hd1 hd2),
          show e + 2 * ((m + 1 : ℕ) : ℝ) = e + 2 * (m : ℝ) + 2 by push_cast; ring]
        linear_combination hstep
      rw [ih, hstep_div, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      field_simp [hd1, hd2, hp1, hp2]
  have hF_lim : Tendsto (fun m : ℕ ↦ F (e + 2 * (m : ℝ))) atTop (𝓝 1) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (-e / 2)
    have heM : 0 < e + 2 * (M : ℝ) := by linarith
    suffices hshift : Tendsto (fun m : ℕ ↦ F (e + 2 * ((m + M : ℕ) : ℝ))) atTop (𝓝 1) from
      (tendsto_add_atTop_iff_nat M).mp hshift
    have hmaj : Summable (fun k : ℕ ↦
        |ordinaryHypergeometricCoefficient a (1 - a) (e + 2 * (M : ℝ)) k * (1 / 2 : ℝ) ^ k|) :=
      (hasSum_ordinaryHypergeometric a (1 - a) (e + 2 * (M : ℝ)) hnorm).summable.abs
    have hdom : Tendsto (fun m : ℕ ↦
        ∑' k : ℕ,
          ordinaryHypergeometricCoefficient a (1 - a) (e + 2 * ((m + M : ℕ) : ℝ)) k *
            (1 / 2 : ℝ) ^ k)
        atTop (𝓝 (∑' k : ℕ, if k = 0 then (1 : ℝ) else 0)) := by
      refine tendsto_tsum_of_dominated_convergence hmaj (fun k ↦ ?_)
        (Eventually.of_forall fun m k ↦ ?_)
      · cases k with
        | zero => simp [ordinaryHypergeometricCoefficient]
        | succ n =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hdiv : Tendsto
              (fun m : ℕ ↦ (ascPochhammer ℝ (n + 1)).eval (e + 2 * ((m + M : ℕ) : ℝ)))
              atTop atTop := by
            refine tendsto_atTop_mono (fun m ↦ ?_)
              (tendsto_atTop_add_const_left atTop e
                ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M)).const_mul_atTop
                  two_pos))
            rw [Hypergeometric.ascPochhammer_eval_succ_left]
            have h1 : 1 ≤ (ascPochhammer ℝ n).eval (1 : ℝ) := by
              rw [ascPochhammer_eval_one]; exact_mod_cast Nat.factorial_pos n
            have h2 := ascPochhammer_mono n zero_lt_one
              (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m] :
                1 ≤ e + 2 * ((m + M : ℕ) : ℝ) + 1)
            have hpos : 0 < e + 2 * ((m + M : ℕ) : ℝ) := by
              push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
            dsimp only [Function.comp_apply]
            nlinarith
          have hz := (tendsto_inv_atTop_zero.comp hdiv).const_mul
            ((((n + 1)! : ℝ)⁻¹ * (ascPochhammer ℝ (n + 1)).eval a *
              (ascPochhammer ℝ (n + 1)).eval (1 - a)) * (1 / 2 : ℝ) ^ (n + 1))
          rw [mul_zero] at hz
          exact hz.congr fun m ↦ by
            dsimp only [Function.comp_apply, ordinaryHypergeometricCoefficient]
            ring
      · have huv : e + 2 * (M : ℝ) ≤ e + 2 * ((m + M : ℕ) : ℝ) := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
        have hpos := ascPochhammer_pos k (e + 2 * (M : ℝ)) heM
        have hle := ascPochhammer_mono k heM huv
        rw [Real.norm_eq_abs]
        simp only [ordinaryHypergeometricCoefficient, abs_mul, abs_inv, abs_of_pos hpos,
          abs_of_pos (hpos.trans_le hle)]
        gcongr
    simpa only [F, tsum_ite_eq] using hdom
  have hratio := tendsto_ascPochhammer_mul_div_mul
    (α := (a + e) / 2) (β := (1 - a + e) / 2) (γ := e / 2) (δ := (e + 1) / 2)
    (by ring) he_half1 he_half2
  have hprod := hratio.mul hF_lim
  rw [mul_one] at hprod
  exact tendsto_nhds_unique tendsto_const_nhds (hprod.congr fun m ↦ (hiter m).symm)

/-- **Bailey's `${}_2F_1(a, 1 - a; e; 1 / 2)` evaluation** for `∀ k : ℕ, e + k ≠ 0`. -/
theorem ordinaryHypergeometric_self_one_sub_half (a : ℝ) {e : ℝ} (he : ∀ k : ℕ, e + k ≠ 0) :
    ordinaryHypergeometric a (1 - a) e (1 / 2 : ℝ) =
      Real.Gamma (e / 2) * Real.Gamma ((e + 1) / 2) /
        (Real.Gamma ((a + e) / 2) * Real.Gamma ((1 - a + e) / 2)) :=
  (hasSum_ordinaryHypergeometric a (1 - a) e (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).unique
    (hasSum_bailey_half a he)

/-- Absolute summability of Whipple's `${}_3F_2(a, 1 - a, c; e, 2c + 1 - e; 1)` series for
`0 < c` away from lower-parameter poles. -/
theorem summable_abs_whipple_general (a : ℝ) {c e : ℝ} (hc : 0 < c)
    (he : ∀ k : ℕ, e + k ≠ 0) (he' : ∀ k : ℕ, 2 * c + 1 - e + k ≠ 0) :
    Summable (fun k : ℕ ↦
      |((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a) *
          (ascPochhammer ℝ k).eval c) /
        ((k ! : ℝ) * (ascPochhammer ℝ k).eval e *
          (ascPochhammer ℝ k).eval (2 * c + 1 - e))|) := by
  have h1 : ∀ k : ℕ, (1 : ℝ) + k ≠ 0 := fun k ↦ by positivity
  refine (summable_abs_pochhammer_three_div_three (α₁ := a) (α₂ := 1 - a) (α₃ := c)
    h1 he he' (by linarith)).congr fun k ↦ ?_
  rw [ascPochhammer_eval_one]

private lemma whipple_step_rational (a c e m : ℝ)
    (hm1 : m + 1 ≠ 0) (hem : e + m ≠ 0) (hxm2 : 2 * c + 3 - e + m ≠ 0) :
    ((a + m + 1) * (2 - a + m) * (c + 1 + m)) /
        ((m + 1) * (e + m) * (2 * c + 3 - e + m)) - 1 =
      (a + 2 * c + 1 - e) * (2 + 2 * c - a - e) *
          ((c + 1 + m) / ((m + 1) * (e + m) * (2 * c + 3 - e + m))) -
        (c * (2 * c + 2 - e + m)) / ((m + 1) * (e + m)) := by
  field_simp [hm1, hem, hxm2]
  ring

private lemma tsum_whipple_step_c_one (a : ℝ) {c e : ℝ} (hc : 0 < c)
    (he : ∀ k : ℕ, e + k ≠ 0) (he' : ∀ k : ℕ, 2 * c + 1 - e + k ≠ 0) :
    ((2 * c + 1 - e) / 2) * ((2 * c + 2 - e) / 2) *
        (∑' k : ℕ,
          ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a) *
            (ascPochhammer ℝ k).eval c) /
            ((k ! : ℝ) * (ascPochhammer ℝ k).eval e *
              (ascPochhammer ℝ k).eval (2 * c + 1 - e))) =
      ((a + 2 * c + 1 - e) / 2) * ((2 + 2 * c - a - e) / 2) *
        (∑' k : ℕ,
          ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a) *
            (ascPochhammer ℝ k).eval (c + 1)) /
            ((k ! : ℝ) * (ascPochhammer ℝ k).eval e *
              (ascPochhammer ℝ k).eval (2 * (c + 1) + 1 - e))) := by
  have he'1 : ∀ k : ℕ, 2 * (c + 1) + 1 - e + k ≠ 0 := fun k ↦ by
    simpa [show 2 * (c + 1) + 1 - e + (k : ℝ) = 2 * c + 1 - e + ((k + 2 : ℕ) : ℝ) by
      push_cast; ring] using he' (k + 2)
  have hs0 := (summable_abs_whipple_general a hc he he').of_abs
  have hs1 := (summable_abs_whipple_general a (by linarith : 0 < c + 1) he he'1).of_abs
  let G : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | m + 1 =>
        ((ascPochhammer ℝ (m + 1)).eval a * (ascPochhammer ℝ (m + 1)).eval (1 - a) *
          (ascPochhammer ℝ m).eval (c + 1)) /
          ((m ! : ℝ) * (ascPochhammer ℝ m).eval e * (ascPochhammer ℝ m).eval (2 * c + 3 - e))
  have hx0 : 2 * c + 1 - e ≠ 0 := by simpa using he' 0
  have hx1 : 2 * c + 2 - e ≠ 0 := by
    simpa [show 2 * c + 1 - e + (1 : ℝ) = 2 * c + 2 - e by ring] using he' 1
  have hpoch2 : (ascPochhammer ℝ 2).eval (2 * c + 1 - e) = (2 * c + 1 - e) * (2 * c + 2 - e) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; ring
  have htele : ∀ k : ℕ, G (k + 1) - G k =
      (a + 2 * c + 1 - e) * (2 + 2 * c - a - e) *
          (((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a) *
            (ascPochhammer ℝ k).eval (c + 1)) /
            ((k ! : ℝ) * (ascPochhammer ℝ k).eval e *
              (ascPochhammer ℝ k).eval (2 * (c + 1) + 1 - e))) -
        (2 * c + 1 - e) * (2 * c + 2 - e) *
          (((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a) *
            (ascPochhammer ℝ k).eval c) /
            ((k ! : ℝ) * (ascPochhammer ℝ k).eval e *
              (ascPochhammer ℝ k).eval (2 * c + 1 - e))) := fun k ↦ by
    cases k with
    | zero =>
      dsimp only [G]
      simp only [ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, mul_one,
        div_one, sub_zero]
      rw [show (ascPochhammer ℝ 1).eval a = a by simp,
        show (ascPochhammer ℝ 1).eval (1 - a) = 1 - a by simp]
      ring
    | succ m =>
      have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hpe : (ascPochhammer ℝ m).eval e ≠ 0 := ascPochhammer_eval_ne_zero he m
      have hem : e + (m : ℝ) ≠ 0 := he m
      have hpx3 : (ascPochhammer ℝ m).eval (2 * c + 3 - e) ≠ 0 :=
        ascPochhammer_eval_ne_zero (fun j ↦ by
          simpa [show 2 * c + 3 - e + (j : ℝ) = 2 * c + 1 - e + ((j + 2 : ℕ) : ℝ) by
            push_cast; ring] using he' (j + 2)) m
      have hxm1 : 2 * c + 2 - e + (m : ℝ) ≠ 0 := by
        simpa [show 2 * c + 2 - e + (m : ℝ) = 2 * c + 1 - e + ((m + 1 : ℕ) : ℝ) by push_cast; ring]
          using he' (m + 1)
      have hxm2 : 2 * c + 3 - e + (m : ℝ) ≠ 0 := by
        simpa [show 2 * c + 3 - e + (m : ℝ) = 2 * c + 1 - e + ((m + 2 : ℕ) : ℝ) by push_cast; ring]
          using he' (m + 2)
      have hx_m1 : (ascPochhammer ℝ (m + 1)).eval (2 * c + 1 - e) =
          (2 * c + 1 - e) * (2 * c + 2 - e) * (ascPochhammer ℝ m).eval (2 * c + 3 - e) /
            (2 * c + 2 - e + (m : ℝ)) := by
        rw [eq_div_iff hxm1]
        have h := Hypergeometric.ascPochhammer_eval_add 2 m (2 * c + 1 - e)
        rw [hpoch2, show 2 * c + 1 - e + ((2 : ℕ) : ℝ) = 2 * c + 3 - e by push_cast; ring,
          show 2 + m = (m + 1) + 1 by omega, ascPochhammer_succ_eval] at h
        push_cast at h
        linear_combination h
      have hx_shift : (ascPochhammer ℝ (m + 1)).eval (2 * (c + 1) + 1 - e) =
          (ascPochhammer ℝ m).eval (2 * c + 3 - e) * (2 * c + 3 - e + (m : ℝ)) := by
        rw [show 2 * (c + 1) + 1 - e = 2 * c + 3 - e by ring, ascPochhammer_succ_eval]
      let B := G (m + 1)
      have hGm2 : G (m + 2) =
          B * (((a + (m : ℝ) + 1) * (2 - a + (m : ℝ)) * (c + 1 + (m : ℝ))) /
            (((m : ℝ) + 1) * (e + (m : ℝ)) * (2 * c + 3 - e + (m : ℝ)))) := by
        dsimp only [B, G]
        rw [ascPochhammer_succ_eval (m + 1) a, ascPochhammer_succ_eval (m + 1) (1 - a),
          ascPochhammer_succ_eval m (c + 1), ascPochhammer_succ_eval m e,
          ascPochhammer_succ_eval m (2 * c + 3 - e), Nat.factorial_succ m]
        push_cast
        rw [show 1 - a + ((m : ℝ) + 1) = 2 - a + (m : ℝ) by ring]
        field_simp [hm_fac, hm1_ne, hpe, hem, hpx3, hxm2]; ring
      have hT1 :
          ((ascPochhammer ℝ (m + 1)).eval a * (ascPochhammer ℝ (m + 1)).eval (1 - a) *
              (ascPochhammer ℝ (m + 1)).eval (c + 1)) /
            (((m + 1)! : ℝ) * (ascPochhammer ℝ (m + 1)).eval e *
              (ascPochhammer ℝ (m + 1)).eval (2 * (c + 1) + 1 - e)) =
          B * ((c + 1 + (m : ℝ)) /
            (((m : ℝ) + 1) * (e + (m : ℝ)) * (2 * c + 3 - e + (m : ℝ)))) := by
        dsimp only [B, G]
        rw [ascPochhammer_succ_eval m (c + 1), ascPochhammer_succ_eval m e, hx_shift,
          Nat.factorial_succ m]
        push_cast
        field_simp [hm_fac, hm1_ne, hpe, hem, hpx3, hxm2]
      have hT0 :
          (2 * c + 1 - e) * (2 * c + 2 - e) *
            (((ascPochhammer ℝ (m + 1)).eval a * (ascPochhammer ℝ (m + 1)).eval (1 - a) *
              (ascPochhammer ℝ (m + 1)).eval c) /
              (((m + 1)! : ℝ) * (ascPochhammer ℝ (m + 1)).eval e *
                (ascPochhammer ℝ (m + 1)).eval (2 * c + 1 - e))) =
          B * ((c * (2 * c + 2 - e + (m : ℝ))) / (((m : ℝ) + 1) * (e + (m : ℝ)))) := by
        dsimp only [B, G]
        rw [Hypergeometric.ascPochhammer_eval_succ_left m c, ascPochhammer_succ_eval m e, hx_m1,
          Nat.factorial_succ m]
        push_cast
        set P := (2 * c + 1 - e) * (2 * c + 2 - e)
        have hP : P ≠ 0 := mul_ne_zero hx0 hx1
        field_simp [hP, hm_fac, hm1_ne, hpe, hem, hpx3, hxm1]
      change G (m + 2) - B = _
      rw [hGm2, hT1, hT0]
      linear_combination B * whipple_step_rational a c e (m : ℝ) hm1_ne hem hxm2
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    suffices hs : Tendsto (fun m : ℕ ↦ G (m + 1)) atTop (𝓝 0) from
      (tendsto_add_atTop_iff_nat 1).mp hs
    have h1 : ∀ k : ℕ, (1 : ℝ) + k ≠ 0 := fun k ↦ by positivity
    have hx3 : ∀ k : ℕ, (2 * c + 3 - e) + k ≠ 0 := fun k ↦ by
      simpa [show 2 * c + 3 - e + (k : ℝ) = 2 * c + 1 - e + ((k + 2 : ℕ) : ℝ) by push_cast; ring]
        using he' (k + 2)
    have h0 := (tendsto_pochhammer_three_div_three_zero (α₁ := a + 1) (α₂ := 2 - a) (α₃ := c + 1)
      h1 he hx3 (by linarith)).const_mul (a * (1 - a))
    rw [mul_zero] at h0
    refine h0.congr fun m ↦ ?_
    dsimp only [G]
    rw [Hypergeometric.ascPochhammer_eval_succ_left m a,
      Hypergeometric.ascPochhammer_eval_succ_left m (1 - a),
      show 1 - a + 1 = 2 - a by ring, ascPochhammer_eval_one]
    ring
  have hdiff_sum := (hs1.hasSum.mul_left ((a + 2 * c + 1 - e) * (2 + 2 * c - a - e))).sub
    (hs0.hasSum.mul_left ((2 * c + 1 - e) * (2 * c + 2 - e)))
  have hsum_zero : Tendsto (fun N : ℕ ↦ ∑ k ∈ range N, (G (k + 1) - G k)) atTop (𝓝 0) := by
    have hsub : (fun N : ℕ ↦ ∑ k ∈ range N, (G (k + 1) - G k)) = G :=
      funext fun N ↦ by rw [sum_range_sub, show G 0 = 0 from rfl, sub_zero]
    rwa [hsub]
  have hdiff := tendsto_nhds_unique (hdiff_sum.congr_fun htele).tendsto_sum_nat hsum_zero
  linear_combination -hdiff / 4

/-- **Whipple's general `${}_3F_2(a, 1 - a, c; e, 2c + 1 - e; 1)` summation (`HasSum` form)**:
for all `a : ℝ`, `0 < c`, `∀ k : ℕ, e + k ≠ 0`, and `∀ k : ℕ, 2 * c + 1 - e + k ≠ 0`. -/
theorem hasSum_whipple_general (a : ℝ) {c e : ℝ} (hc : 0 < c)
    (he : ∀ k : ℕ, e + k ≠ 0) (he' : ∀ k : ℕ, 2 * c + 1 - e + k ≠ 0) :
    HasSum
      (fun k : ℕ ↦
        ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a) *
          (ascPochhammer ℝ k).eval c) /
          ((k ! : ℝ) * (ascPochhammer ℝ k).eval e *
            (ascPochhammer ℝ k).eval (2 * c + 1 - e)))
      (Real.pi * (2 : ℝ) ^ (1 - 2 * c) * Real.Gamma e * Real.Gamma (2 * c + 1 - e) /
        (Real.Gamma ((a + e) / 2) * Real.Gamma ((a + 2 * c + 1 - e) / 2) *
          Real.Gamma ((1 - a + e) / 2) * Real.Gamma ((2 + 2 * c - a - e) / 2))) := by
  have hs := (summable_abs_whipple_general a hc he he').of_abs
  suffices htsum :
      (∑' k : ℕ,
        ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a) *
          (ascPochhammer ℝ k).eval c) /
          ((k ! : ℝ) * (ascPochhammer ℝ k).eval e *
            (ascPochhammer ℝ k).eval (2 * c + 1 - e))) =
      Real.pi * (2 : ℝ) ^ (1 - 2 * c) * Real.Gamma e * Real.Gamma (2 * c + 1 - e) /
        (Real.Gamma ((a + e) / 2) * Real.Gamma ((a + 2 * c + 1 - e) / 2) *
          Real.Gamma ((1 - a + e) / 2) * Real.Gamma ((2 + 2 * c - a - e) / 2)) from
    htsum ▸ hs.hasSum
  let W : ℝ → ℝ := fun γ ↦
    ∑' k : ℕ,
      ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a) *
        (ascPochhammer ℝ k).eval γ) /
        ((k ! : ℝ) * (ascPochhammer ℝ k).eval e *
          (ascPochhammer ℝ k).eval (2 * γ + 1 - e))
  have hx_half1 : ∀ k : ℕ, (2 * c + 1 - e) / 2 + k ≠ 0 := fun k h ↦
    he' (2 * k) (by push_cast; linarith)
  have hx_half2 : ∀ k : ℕ, (2 * c + 2 - e) / 2 + k ≠ 0 := fun k h ↦
    he' (2 * k + 1) (by push_cast; linarith)
  have hiter : ∀ m : ℕ, W c =
      (((ascPochhammer ℝ m).eval ((a + 2 * c + 1 - e) / 2) *
          (ascPochhammer ℝ m).eval ((2 + 2 * c - a - e) / 2)) /
        ((ascPochhammer ℝ m).eval ((2 * c + 1 - e) / 2) *
          (ascPochhammer ℝ m).eval ((2 * c + 2 - e) / 2))) * W (c + (m : ℝ)) := by
    intro m
    induction m with
    | zero => simp [W]
    | succ m ih =>
      have hcm_pos : 0 < c + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have he'm : ∀ k : ℕ, 2 * (c + (m : ℝ)) + 1 - e + k ≠ 0 := fun k ↦ by
        simpa [show 2 * (c + (m : ℝ)) + 1 - e + (k : ℝ) =
          2 * c + 1 - e + ((2 * m + k : ℕ) : ℝ) by push_cast; ring] using he' (2 * m + k)
      have hstep := tsum_whipple_step_c_one a hcm_pos he he'm
      change ((2 * (c + (m : ℝ)) + 1 - e) / 2) * ((2 * (c + (m : ℝ)) + 2 - e) / 2) *
        W (c + (m : ℝ)) =
        ((a + 2 * (c + (m : ℝ)) + 1 - e) / 2) * ((2 + 2 * (c + (m : ℝ)) - a - e) / 2) *
          W (c + (m : ℝ) + 1) at hstep
      have hd1 : (2 * c + 1 - e) / 2 + (m : ℝ) ≠ 0 := hx_half1 m
      have hd2 : (2 * c + 2 - e) / 2 + (m : ℝ) ≠ 0 := hx_half2 m
      have hstep_div : W (c + (m : ℝ)) =
          (((a + 2 * c + 1 - e) / 2 + (m : ℝ)) * ((2 + 2 * c - a - e) / 2 + (m : ℝ))) /
            (((2 * c + 1 - e) / 2 + (m : ℝ)) * ((2 * c + 2 - e) / 2 + (m : ℝ))) *
            W (c + ((m + 1 : ℕ) : ℝ)) := by
        rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hd1 hd2), Nat.cast_succ, ← add_assoc]
        linear_combination hstep
      rw [ih, hstep_div, ← mul_assoc, div_mul_div_comm, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      congr 2 <;> ring
  have hW_lim : Tendsto (fun m : ℕ ↦ W (c + (m : ℝ))) atTop
      (𝓝 (Real.Gamma (e / 2) * Real.Gamma ((e + 1) / 2) /
        (Real.Gamma ((a + e) / 2) * Real.Gamma ((1 - a + e) / 2)))) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (|1 - e| + 1)
    let u₀ : ℝ := c + (M : ℝ)
    have hu₀_gt : |1 - e| + 1 < u₀ := by dsimp [u₀]; linarith
    have hu₀_pos : 0 < u₀ := by linarith [abs_nonneg (1 - e), hu₀_gt]
    have h1e : -(u₀ - 1) ≤ 1 - e := by
      have := neg_abs_le (1 - e); linarith [hu₀_gt]
    let J : ℕ := ⌈|1 - e|⌉₊
    let CJ : ℝ := ∏ j ∈ range J, (2 * u₀ + 1 - e + j) / (u₀ + j)
    have hCJ_ge_one : ∀ j : ℕ, 1 ≤ (2 * u₀ + 1 - e + j) / (u₀ + j) := fun j ↦ by
      have hpos : 0 < u₀ + j := by linarith [Nat.cast_nonneg (α := ℝ) j]
      rw [one_le_div hpos]
      linarith
    have he'_u₀ : ∀ k : ℕ, 2 * u₀ + 1 - e + k ≠ 0 := fun k ↦ by
      have : 0 < 2 * u₀ + 1 - e + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact this.ne'
    have hmaj := (summable_abs_whipple_general a hu₀_pos he he'_u₀).mul_left CJ
    suffices hshift : Tendsto (fun m : ℕ ↦ W (c + ((m + M : ℕ) : ℝ))) atTop
        (𝓝 (∑' k : ℕ, ordinaryHypergeometricCoefficient a (1 - a) e k * (1 / 2 : ℝ) ^ k)) by
      rw [(hasSum_bailey_half a he).tsum_eq] at hshift
      exact (tendsto_add_atTop_iff_nat M).mp hshift
    refine tendsto_tsum_of_dominated_convergence hmaj (fun k ↦ ?_)
      (Eventually.of_forall fun m k ↦ ?_)
    · have hratio : Tendsto (fun m : ℕ ↦
          (ascPochhammer ℝ k).eval (c + ((m + M : ℕ) : ℝ)) /
            (ascPochhammer ℝ k).eval (2 * (c + ((m + M : ℕ) : ℝ)) + 1 - e))
          atTop (𝓝 ((1 / 2 : ℝ) ^ k)) := by
        have hprod := tendsto_prod_range_const (k := k) (c := (1 / 2 : ℝ))
          (f := fun m j ↦
            (c + ((m + M : ℕ) : ℝ) + j) / (2 * (c + ((m + M : ℕ) : ℝ)) + 1 - e + j))
          fun j _ ↦ by
            have hlin : Tendsto (fun m : ℕ ↦ c + ((m + M : ℕ) : ℝ) + j) atTop atTop :=
              tendsto_atTop_add_const_right atTop (j : ℝ)
                (tendsto_atTop_add_const_left atTop c
                  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M)))
            have hinv : Tendsto (fun m : ℕ ↦ (1 - e - j) * (c + ((m + M : ℕ) : ℝ) + j)⁻¹)
                atTop (𝓝 0) := by
              simpa using (tendsto_inv_atTop_zero.comp hlin).const_mul (1 - e - j)
            have hden : Tendsto (fun m : ℕ ↦ 2 + (1 - e - j) * (c + ((m + M : ℕ) : ℝ) + j)⁻¹)
                atTop (𝓝 2) := by
              simpa using hinv.const_add 2
            have h2 := hden.inv₀ two_ne_zero
            rw [← one_div] at h2
            refine h2.congr fun m ↦ ?_
            have hpos : 0 < c + ((m + M : ℕ) : ℝ) + j := by
              have : u₀ ≤ c + ((m + M : ℕ) : ℝ) := by
                dsimp [u₀]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
              linarith [Nat.cast_nonneg (α := ℝ) j]
            field_simp [hpos.ne']
            ring
        refine hprod.congr fun m ↦ ?_
        rw [ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range, prod_div_distrib]
      have hmul := hratio.const_mul (ordinaryHypergeometricCoefficient a (1 - a) e k)
      refine hmul.congr fun m ↦ ?_
      dsimp only [ordinaryHypergeometricCoefficient]
      ring
    · let u : ℝ := c + ((m + M : ℕ) : ℝ)
      have hu_ge : u₀ ≤ u := by
        dsimp [u, u₀]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hu_pos : 0 < u := hu₀_pos.trans_le hu_ge
      have h2u_pos : 0 < 2 * u + 1 - e := by linarith
      have h2u₀_pos : 0 < 2 * u₀ + 1 - e := by linarith
      have hpoch_ratio :
          (ascPochhammer ℝ k).eval u / (ascPochhammer ℝ k).eval (2 * u + 1 - e) ≤
            CJ * ((ascPochhammer ℝ k).eval u₀ / (ascPochhammer ℝ k).eval (2 * u₀ + 1 - e)) := by
        have hstep_le : ∀ j : ℕ,
            (u + j) / (2 * u + 1 - e + j) ≤
              (if j < J then (2 * u₀ + 1 - e + j) / (u₀ + j) else 1) *
                ((u₀ + j) / (2 * u₀ + 1 - e + j)) := fun j ↦ by
          have hu₀j : 0 < u₀ + j := by linarith [Nat.cast_nonneg (α := ℝ) j]
          have h2uj : 0 < 2 * u + 1 - e + j := by linarith [Nat.cast_nonneg (α := ℝ) j]
          have h2u₀j : 0 < 2 * u₀ + 1 - e + j := by linarith [Nat.cast_nonneg (α := ℝ) j]
          split_ifs with hj
          · rw [div_mul_div_cancel₀ hu₀j.ne', div_self h2u₀j.ne', div_le_one h2uj]
            linarith
          · rw [one_mul, div_le_div_iff₀ h2uj h2u₀j]
            have hj_ge : |1 - e| ≤ (j : ℝ) := Nat.le_of_ceil_le (not_lt.mp hj)
            have h1ej : 1 - e - (j : ℝ) ≤ 0 := by linarith [le_abs_self (1 - e)]
            have hid : (u + j) * (2 * u₀ + 1 - e + j) - (u₀ + j) * (2 * u + 1 - e + j) =
                (u - u₀) * (1 - e - j) := by ring
            have hprod_nonpos : (u - u₀) * (1 - e - j) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu_ge) h1ej
            linarith [hid, hprod_nonpos]
        have hprod_le :
            (∏ j ∈ range k, (u + j) / (2 * u + 1 - e + j)) ≤
              (∏ j ∈ range k, if j < J then (2 * u₀ + 1 - e + j) / (u₀ + j) else 1) *
                (∏ j ∈ range k, (u₀ + j) / (2 * u₀ + 1 - e + j)) := by
          rw [← prod_mul_distrib]
          clear! W
          induction k with
          | zero => simp
          | succ n ih =>
            rw [prod_range_succ, prod_range_succ]
            have hun : 0 < u + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have h2un : 0 < 2 * u + 1 - e + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hnn_lhs : 0 ≤ ∏ j ∈ range n, (u + j) / (2 * u + 1 - e + j) :=
              prod_nonneg fun j _ ↦ div_nonneg
                (by linarith [Nat.cast_nonneg (α := ℝ) j])
                (by linarith [Nat.cast_nonneg (α := ℝ) j])
            have hnn_step : 0 ≤ (u + n) / (2 * u + 1 - e + n) := div_nonneg hun.le h2un.le
            exact mul_le_mul ih (hstep_le n) hnn_step (hnn_lhs.trans ih)
        have hite_le :
            (∏ j ∈ range k, if j < J then (2 * u₀ + 1 - e + j) / (u₀ + j) else 1) ≤ CJ := by
          dsimp only [CJ]
          have hsub :
              (∏ j ∈ range k, if j < J then (2 * u₀ + 1 - e + j) / (u₀ + j) else 1) ≤
                ∏ j ∈ range (max k J),
                  if j < J then (2 * u₀ + 1 - e + j) / (u₀ + j) else 1 := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left k J)
            rw [hd]
            clear hd
            induction d with
            | zero => simp
            | succ d ih =>
              rw [Nat.add_succ, prod_range_succ]
              have hge1 :
                  1 ≤ if k + d < J then (2 * u₀ + 1 - e + ↑(k + d)) / (u₀ + ↑(k + d)) else 1 := by
                split_ifs
                · exact hCJ_ge_one (k + d)
                · exact le_rfl
              have hnn : 0 ≤ ∏ x ∈ range (k + d),
                  if x < J then (2 * u₀ + 1 - e + ↑x) / (u₀ + ↑x) else 1 :=
                prod_nonneg fun x _ ↦ by
                  split_ifs
                  · exact zero_le_one.trans (hCJ_ge_one x)
                  · exact zero_le_one
              exact ih.trans (le_mul_of_one_le_right hnn hge1)
          have heq_max :
              (∏ j ∈ range (max k J),
                if j < J then (2 * u₀ + 1 - e + j) / (u₀ + j) else 1) =
              ∏ j ∈ range J, (2 * u₀ + 1 - e + j) / (u₀ + j) := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right k J)
            rw [hd]
            clear hd
            induction d with
            | zero =>
              rw [Nat.add_zero]
              exact prod_congr rfl fun j hj ↦ ite_eq_left (mem_range.mp hj)
            | succ d ih =>
              rw [Nat.add_succ, prod_range_succ, ite_eq_right (by omega), mul_one, ih]
          rwa [heq_max] at hsub
        rw [ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range,
          ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range,
          ← prod_div_distrib, ← prod_div_distrib]
        exact hprod_le.trans (mul_le_mul_of_nonneg_right hite_le
          (prod_nonneg fun j _ ↦ div_nonneg
            (by linarith [Nat.cast_nonneg (α := ℝ) j])
            (by linarith [Nat.cast_nonneg (α := ℝ) j])))
      have hpu := ascPochhammer_pos k u hu_pos
      have hp2u := ascPochhammer_pos k (2 * u + 1 - e) h2u_pos
      have hpu₀ := ascPochhammer_pos k u₀ hu₀_pos
      have hp2u₀ := ascPochhammer_pos k (2 * u₀ + 1 - e) h2u₀_pos
      have hk_pos : (0 : ℝ) < k ! := Nat.cast_pos.mpr k.factorial_pos
      rw [Real.norm_eq_abs]
      have hlhs :
          |((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a) *
              (ascPochhammer ℝ k).eval u) /
            ((k ! : ℝ) * (ascPochhammer ℝ k).eval e *
              (ascPochhammer ℝ k).eval (2 * u + 1 - e))| =
          |(ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a) /
            ((k ! : ℝ) * (ascPochhammer ℝ k).eval e)| *
            ((ascPochhammer ℝ k).eval u / (ascPochhammer ℝ k).eval (2 * u + 1 - e)) := by
        simp only [abs_div, abs_mul, abs_of_pos hpu, abs_of_pos hp2u, abs_of_pos hk_pos]
        ring
      have hrhs :
          CJ * |((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a) *
              (ascPochhammer ℝ k).eval u₀) /
            ((k ! : ℝ) * (ascPochhammer ℝ k).eval e *
              (ascPochhammer ℝ k).eval (2 * u₀ + 1 - e))| =
          |(ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a) /
            ((k ! : ℝ) * (ascPochhammer ℝ k).eval e)| *
            (CJ * ((ascPochhammer ℝ k).eval u₀ /
              (ascPochhammer ℝ k).eval (2 * u₀ + 1 - e))) := by
        simp only [abs_div, abs_mul, abs_of_pos hpu₀, abs_of_pos hp2u₀, abs_of_pos hk_pos]
        ring
      change |((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a) *
          (ascPochhammer ℝ k).eval u) /
        ((k ! : ℝ) * (ascPochhammer ℝ k).eval e *
          (ascPochhammer ℝ k).eval (2 * u + 1 - e))| ≤ _
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_left hpoch_ratio (abs_nonneg _)
  have hratio := tendsto_ascPochhammer_mul_div_mul
    (α := (a + 2 * c + 1 - e) / 2) (β := (2 + 2 * c - a - e) / 2)
    (γ := (2 * c + 1 - e) / 2) (δ := (2 * c + 2 - e) / 2)
    (by ring) hx_half1 hx_half2
  have hprod := hratio.mul hW_lim
  have hdup_e : Real.Gamma (e / 2) * Real.Gamma ((e + 1) / 2) =
      Real.Gamma e * (2 : ℝ) ^ (1 - e) * √π := by
    have h := Real.Gamma_mul_Gamma_add_half (e / 2)
    rw [show e / 2 + 1 / 2 = (e + 1) / 2 by ring,
      show 2 * (e / 2) = e by ring] at h
    exact h
  have hdup_x : Real.Gamma ((2 * c + 1 - e) / 2) * Real.Gamma ((2 * c + 2 - e) / 2) =
      Real.Gamma (2 * c + 1 - e) * (2 : ℝ) ^ (e - 2 * c) * √π := by
    have h := Real.Gamma_mul_Gamma_add_half ((2 * c + 1 - e) / 2)
    rw [show (2 * c + 1 - e) / 2 + 1 / 2 = (2 * c + 2 - e) / 2 by ring,
      show 2 * ((2 * c + 1 - e) / 2) = 2 * c + 1 - e by ring,
      show 1 - (2 * c + 1 - e) = e - 2 * c by ring] at h
    exact h
  have hrhs_eq :
      (Real.Gamma ((2 * c + 1 - e) / 2) * Real.Gamma ((2 * c + 2 - e) / 2) /
          (Real.Gamma ((a + 2 * c + 1 - e) / 2) * Real.Gamma ((2 + 2 * c - a - e) / 2))) *
        (Real.Gamma (e / 2) * Real.Gamma ((e + 1) / 2) /
          (Real.Gamma ((a + e) / 2) * Real.Gamma ((1 - a + e) / 2))) =
      Real.pi * (2 : ℝ) ^ (1 - 2 * c) * Real.Gamma e * Real.Gamma (2 * c + 1 - e) /
        (Real.Gamma ((a + e) / 2) * Real.Gamma ((a + 2 * c + 1 - e) / 2) *
          Real.Gamma ((1 - a + e) / 2) * Real.Gamma ((2 + 2 * c - a - e) / 2)) := by
    rw [hdup_e, hdup_x, div_mul_div_comm]
    congr 1
    · calc
        Real.Gamma (2 * c + 1 - e) * (2 : ℝ) ^ (e - 2 * c) * √π *
            (Real.Gamma e * (2 : ℝ) ^ (1 - e) * √π)
          = (√π * √π) * ((2 : ℝ) ^ (1 - e) * (2 : ℝ) ^ (e - 2 * c)) *
              Real.Gamma e * Real.Gamma (2 * c + 1 - e) := by ring
        _ = Real.pi * (2 : ℝ) ^ (1 - 2 * c) * Real.Gamma e * Real.Gamma (2 * c + 1 - e) := by
            rw [Real.mul_self_sqrt Real.pi_pos.le, ← Real.rpow_add two_pos,
              show 1 - e + (e - 2 * c) = 1 - 2 * c by ring]
    · ring
  rw [hrhs_eq] at hprod
  exact tendsto_nhds_unique tendsto_const_nhds (hprod.congr fun m ↦ (hiter m).symm)

/-- **Whipple's `${}_3F_2(a, 1 - a, 1; e, 3 - e; 1)` summation** away from lower-parameter poles
(`∀ k : ℕ, e + k ≠ 0` and `∀ k : ℕ, 3 - e + k ≠ 0`). -/
theorem hasSum_whipple_one_of_ne (a : ℝ) {e : ℝ}
    (he : ∀ k : ℕ, e + k ≠ 0) (he' : ∀ k : ℕ, 3 - e + k ≠ 0) :
    HasSum
      (fun k : ℕ ↦
        ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a)) /
          ((ascPochhammer ℝ k).eval e * (ascPochhammer ℝ k).eval (3 - e)))
      (Real.pi * Real.Gamma e * Real.Gamma (3 - e) /
        (2 * Real.Gamma ((a + e) / 2) * Real.Gamma ((a + 3 - e) / 2) *
          Real.Gamma ((1 - a + e) / 2) * Real.Gamma ((4 - a - e) / 2))) := by
  have he'1 : ∀ k : ℕ, 2 * (1 : ℝ) + 1 - e + k ≠ 0 := fun k ↦ by
    rw [show 2 * (1 : ℝ) + 1 - e = 3 - e by ring]; exact he' k
  have h := hasSum_whipple_general a zero_lt_one he he'1
  have hrhs :
      Real.pi * (2 : ℝ) ^ (1 - 2 * (1 : ℝ)) * Real.Gamma e * Real.Gamma (2 * (1 : ℝ) + 1 - e) /
        (Real.Gamma ((a + e) / 2) * Real.Gamma ((a + 2 * (1 : ℝ) + 1 - e) / 2) *
          Real.Gamma ((1 - a + e) / 2) * Real.Gamma ((2 + 2 * (1 : ℝ) - a - e) / 2)) =
      Real.pi * Real.Gamma e * Real.Gamma (3 - e) /
        (2 * Real.Gamma ((a + e) / 2) * Real.Gamma ((a + 3 - e) / 2) *
          Real.Gamma ((1 - a + e) / 2) * Real.Gamma ((4 - a - e) / 2)) := by
    rw [show (1 : ℝ) - 2 * 1 = -1 by ring, Real.rpow_neg_one,
      show 2 * (1 : ℝ) + 1 - e = 3 - e by ring,
      show a + 2 * (1 : ℝ) + 1 - e = a + 3 - e by ring,
      show 2 + 2 * (1 : ℝ) - a - e = 4 - a - e by ring]
    field_simp
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [ascPochhammer_eval_one, show 2 * (1 : ℝ) + 1 - e = 3 - e by ring]
  field_simp [hk_ne]

/-- **Whipple's `${}_3F_2(a, 1 - a, 1; e, 3 - e; 1)` summation (`HasSum` form)**:
for any `a : ℝ` and `0 < e < 3`, evaluating `(a)_k * (1 - a)_k / ((e)_k * (3 - e)_k)` in closed
form via four Gamma values. -/
theorem hasSum_whipple_one {a e : ℝ} (he0 : 0 < e) (he3 : e < 3) :
    HasSum
      (fun k : ℕ ↦
        ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a)) /
          ((ascPochhammer ℝ k).eval e * (ascPochhammer ℝ k).eval (3 - e)))
      (Real.pi * Real.Gamma e * Real.Gamma (3 - e) /
        (2 * Real.Gamma ((a + e) / 2) * Real.Gamma ((a + 3 - e) / 2) *
          Real.Gamma ((1 - a + e) / 2) * Real.Gamma ((4 - a - e) / 2))) :=
  hasSum_whipple_one_of_ne a (fun k ↦ by positivity)
    (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- **Whipple's `${}_3F_2(a, 1 - a, 1; e, 3 - e; 1)` summation (`tsum` form)** for `0 < e < 3`. -/
theorem tsum_whipple_one {a e : ℝ} (he0 : 0 < e) (he3 : e < 3) :
    (∑' k : ℕ,
      ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (1 - a)) /
        ((ascPochhammer ℝ k).eval e * (ascPochhammer ℝ k).eval (3 - e))) =
      Real.pi * Real.Gamma e * Real.Gamma (3 - e) /
        (2 * Real.Gamma ((a + e) / 2) * Real.Gamma ((a + 3 - e) / 2) *
          Real.Gamma ((1 - a + e) / 2) * Real.Gamma ((4 - a - e) / 2)) :=
  (hasSum_whipple_one he0 he3).tsum_eq

/-! ### 2. Digamma and Trigamma `${}_3F_2(a, 1, 1; c, 2; 1)` Summation -/

/-- Absolute summability of `(a)_k / ((c)_k * (k + 1))` when `∀ k : ℕ, c + k ≠ 0` and `a < c`. -/
theorem summable_abs_ascPochhammer_div_mul_succ {a c : ℝ}
    (hc : ∀ k : ℕ, c + k ≠ 0) (hac : a < c) :
    Summable (fun k : ℕ ↦
      |(ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * ((k : ℝ) + 1))|) := by
  have h1 : ∀ k : ℕ, (1 : ℝ) + k ≠ 0 := fun k ↦ by positivity
  have h2 : ∀ k : ℕ, (2 : ℝ) + k ≠ 0 := fun k ↦ by positivity
  refine (summable_abs_pochhammer_three_div_three (α₁ := a) (α₂ := 1) (α₃ := 1)
    hc h2 h1 (by linarith)).congr fun k ↦ ?_
  have hp2 : (ascPochhammer ℝ k).eval (2 : ℝ) = (k ! : ℝ) * ((k : ℝ) + 1) := by
    have h := ascPochhammer_succ_eval k (1 : ℝ)
    rw [Hypergeometric.ascPochhammer_eval_succ_left k 1, one_mul, one_add_one_eq_two,
      ascPochhammer_eval_one, add_comm (1 : ℝ)] at h
    exact h
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [ascPochhammer_eval_one, hp2]
  congr 1
  field_simp [hk_ne]

private lemma tendsto_sum_inv_mul_inv_shift {a c : ℝ}
    (hc1 : ∀ k : ℕ, c - 1 + k ≠ 0) (hac : a < c) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, 1 / ((c - 1 + n) * (c - a + n))) atTop
      (𝓝 ((∑' k : ℕ, (ascPochhammer ℝ k).eval a /
        ((ascPochhammer ℝ k).eval c * ((k : ℝ) + 1))) / (c - 1))) := by
  let D : ℝ → ℝ := fun γ ↦
    ∑' k : ℕ, (ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval γ * ((k : ℝ) + 1))
  have hstep : ∀ n : ℕ,
      D (c + n) / (c - 1 + n) - D (c + ((n + 1 : ℕ) : ℝ)) / (c - 1 + ((n + 1 : ℕ) : ℝ)) =
        1 / ((c - 1 + n) * (c - a + n)) := by
    intro n
    have hcn_m1 : c - 1 + (n : ℝ) ≠ 0 := hc1 n
    have hcn_0 : c + (n : ℝ) ≠ 0 := by
      have h := hc1 (n + 1)
      rwa [show c - 1 + ((n + 1 : ℕ) : ℝ) = c + (n : ℝ) by push_cast; ring] at h
    have hcn : ∀ k : ℕ, c + (n : ℝ) + k ≠ 0 := fun k ↦ by
      have h := hc1 (n + 1 + k)
      rwa [show c - 1 + ((n + 1 + k : ℕ) : ℝ) = c + (n : ℝ) + k by push_cast; ring] at h
    have hcn1 : ∀ k : ℕ, c + (n : ℝ) + 1 + k ≠ 0 := fun k ↦ by
      have h := hcn (k + 1)
      rwa [show c + (n : ℝ) + ((k + 1 : ℕ) : ℝ) = c + (n : ℝ) + 1 + k by push_cast; ring] at h
    have hs_n := (summable_abs_ascPochhammer_div_mul_succ hcn
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : a < c + n)).of_abs
    have hs_n1 := (summable_abs_ascPochhammer_div_mul_succ hcn1
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : a < c + n + 1)).of_abs
    have hcan_pos : 0 < c - a + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hgauss := Real.hasSum_ordinaryHypergeometricCoefficient (a := a) (b := 1)
      (c := c + (n : ℝ) + 1) hcn1 (by linarith : 0 < c + (n : ℝ) + 1 - a - 1)
    have hpoint : ∀ k : ℕ,
        ordinaryHypergeometricCoefficient a 1 (c + (n : ℝ) + 1) k =
          (c + (n : ℝ)) *
              ((ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval (c + n) * ((k : ℝ) + 1))) -
            (c - 1 + (n : ℝ)) *
              ((ascPochhammer ℝ k).eval a /
                ((ascPochhammer ℝ k).eval (c + (n : ℝ) + 1) * ((k : ℝ) + 1))) := fun k ↦ by
      have hk_fac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hpc1 : (ascPochhammer ℝ k).eval (c + (n : ℝ) + 1) ≠ 0 :=
        ascPochhammer_eval_ne_zero hcn1 k
      have hcnk : c + (n : ℝ) + (k : ℝ) ≠ 0 := hcn k
      have hp_rel : (ascPochhammer ℝ k).eval (c + (n : ℝ)) =
          (c + (n : ℝ)) * (ascPochhammer ℝ k).eval (c + (n : ℝ) + 1) /
            (c + (n : ℝ) + (k : ℝ)) :=
        (eq_div_iff hcnk).mpr (ascPochhammer_eval_succ k (c + (n : ℝ))).symm
      dsimp only [ordinaryHypergeometricCoefficient]
      rw [ascPochhammer_eval_one, hp_rel]
      field_simp [hcn_0, hk_fac, hk1, hpc1, hcnk]
      ring
    have hdiff_val :
        (c + (n : ℝ)) * D (c + n) - (c - 1 + (n : ℝ)) * D (c + (n : ℝ) + 1) =
          (c + (n : ℝ)) / (c - a + (n : ℝ)) := by
      have hcomb := ((hs_n.hasSum.mul_left (c + (n : ℝ))).sub
        (hs_n1.hasSum.mul_left (c - 1 + (n : ℝ)))).congr_fun hpoint
      have heq := hcomb.unique hgauss
      have hGcn_ne : Real.Gamma (c + (n : ℝ)) ≠ 0 :=
        Real.Gamma_ne_zero fun k hk ↦ hcn k (by linear_combination hk)
      have hGcan_ne : Real.Gamma (c - a + (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hcan_pos).ne'
      rw [show c + (n : ℝ) + 1 - a - 1 = c - a + (n : ℝ) by ring,
        show c + (n : ℝ) + 1 - a = (c - a + (n : ℝ)) + 1 by ring,
        show c + (n : ℝ) + 1 - 1 = c + (n : ℝ) by ring,
        Real.Gamma_add_one hcn_0, Real.Gamma_add_one hcan_pos.ne'] at heq
      rw [heq]
      field_simp [hcn_0, hGcn_ne, hGcan_ne, hcan_pos.ne']
    rw [show c + ((n + 1 : ℕ) : ℝ) = c + (n : ℝ) + 1 by push_cast; ring,
      show c - 1 + ((n + 1 : ℕ) : ℝ) = c + (n : ℝ) by push_cast; ring]
    have hdiff_mul :
        ((c + (n : ℝ)) * D (c + n) - (c - 1 + (n : ℝ)) * D (c + (n : ℝ) + 1)) *
          (c - a + (n : ℝ)) =
        c + (n : ℝ) := (eq_div_iff hcan_pos.ne').mp hdiff_val
    field_simp [hcn_m1, hcn_0, hcan_pos.ne']
    linear_combination hdiff_mul
  have htail : Tendsto (fun N : ℕ ↦ D (c + (N : ℝ)) / (c - 1 + (N : ℝ))) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (1 - c)
    have hcM_gt : 1 < c + (M : ℝ) := by linarith
    have hcM_pos : 0 < c + (M : ℝ) := by linarith
    have hmaj := summable_abs_ascPochhammer_div_mul_succ (a := a) (c := c + (M : ℝ))
      (fun k ↦ by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) M])
    let C := ∑' k : ℕ,
      |(ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval (c + (M : ℝ)) * ((k : ℝ) + 1))|
    suffices hshift : Tendsto
        (fun m : ℕ ↦ D (c + ((m + M : ℕ) : ℝ)) / (c - 1 + ((m + M : ℕ) : ℝ))) atTop (𝓝 0) from
      (tendsto_add_atTop_iff_nat M).mp hshift
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlin : Tendsto (fun m : ℕ ↦ c - 1 + ((m + M : ℕ) : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop (c - 1)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M))
    have hub : Tendsto (fun m : ℕ ↦ C / (c - 1 + ((m + M : ℕ) : ℝ))) atTop (𝓝 0) := by
      have hmul := (tendsto_inv_atTop_zero.comp hlin).const_mul C
      rw [mul_zero] at hmul
      exact hmul.congr fun m ↦ (div_eq_mul_inv C _).symm
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hub
    have hden_pos : 0 < c - 1 + ((m + M : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have huv : c + (M : ℝ) ≤ c + ((m + M : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hD_le : |D (c + ((m + M : ℕ) : ℝ))| ≤ C := by
      have hs_m := summable_abs_ascPochhammer_div_mul_succ (a := a) (c := c + ((m + M : ℕ) : ℝ))
        (fun k ↦ by
          have : 0 < c + ((m + M : ℕ) : ℝ) + k := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
          exact this.ne')
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) M])
      have hnorm_le := norm_tsum_le_tsum_norm (f := fun k : ℕ ↦
        (ascPochhammer ℝ k).eval a /
          ((ascPochhammer ℝ k).eval (c + ((m + M : ℕ) : ℝ)) * ((k : ℝ) + 1)))
        (by simpa only [Real.norm_eq_abs] using hs_m)
      simp only [Real.norm_eq_abs] at hnorm_le
      refine hnorm_le.trans (Summable.tsum_le_tsum (fun k ↦ ?_) hs_m hmaj)
      have hp0 := ascPochhammer_pos k (c + (M : ℝ)) hcM_pos
      have hple := ascPochhammer_mono k hcM_pos huv
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hp0,
        abs_of_pos (hp0.trans_le hple), abs_of_pos hk1]
      gcongr
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right hD_le hden_pos.le
  have hsub := (tendsto_const_nhds (x := D c / (c - 1))).sub htail
  rw [sub_zero] at hsub
  refine hsub.congr fun N ↦ ?_
  have ht := sum_range_sub' (fun n : ℕ ↦ D (c + n) / (c - 1 + n)) N
  simp only [Nat.cast_zero, add_zero] at ht
  rw [← sum_congr rfl fun n _ ↦ hstep n, ht]

private lemma hasSum_real_gaussSeries {u : ℝ} (hu : ∀ k : ℕ, u + k ≠ 0) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) - 1 / (u + k))
      (Real.digamma u + Real.eulerMascheroniConstant) := by
  have hs := Complex.hasSum_re (Complex.summable_gaussSeries (u : ℂ)).hasSum
  have heq := congrArg Complex.re (Complex.digamma_eq_gaussSeries (s := (u : ℂ)) fun k hk ↦
    hu k (by exact_mod_cast (by linear_combination hk : (u : ℂ) + k = 0)))
  rw [Complex.digamma_ofReal, Complex.ofReal_re, Complex.add_re, Complex.neg_re,
    Complex.ofReal_re] at heq
  rw [show (∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((u : ℂ) + k))).re =
    Real.digamma u + Real.eulerMascheroniConstant by linarith] at hs
  refine hs.congr_fun fun k ↦ ?_
  have hc : 1 / ((k : ℂ) + 1) - 1 / ((u : ℂ) + k) =
      (((1 / ((k : ℝ) + 1) - 1 / (u + k) : ℝ)) : ℂ) := by push_cast; rfl
  rw [hc, Complex.ofReal_re]

/-- **Digamma `${}_3F_2(a, 1, 1; c, 2; 1)` summation** away from poles (`∀ k : ℕ, c - 1 + k ≠ 0`,
`a < c`, and `a ≠ 1`):
`HasSum (fun k ↦ (a)_k / ((c)_k * (k + 1))) ((c - 1) / (1 - a) * (ψ(c - a) - ψ(c - 1)))`. -/
theorem hasSum_ascPochhammer_div_mul_succ_of_ne {a c : ℝ}
    (hc1 : ∀ k : ℕ, c - 1 + k ≠ 0) (hac : a < c) (ha : a ≠ 1) :
    HasSum
      (fun k : ℕ ↦ (ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * ((k : ℝ) + 1)))
      ((c - 1) / (1 - a) * (Real.digamma (c - a) - Real.digamma (c - 1))) := by
  have hc : ∀ k : ℕ, c + k ≠ 0 := fun k ↦ by
    have h := hc1 (k + 1)
    rwa [show c - 1 + ((k + 1 : ℕ) : ℝ) = c + k by push_cast; ring] at h
  have hs := (summable_abs_ascPochhammer_div_mul_succ hc hac).of_abs
  have hc1_0 : c - 1 ≠ 0 := by simpa using hc1 0
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have hca_pole : ∀ k : ℕ, (c - a) + k ≠ 0 := fun k ↦ by
    have : 0 < c - a + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact this.ne'
  have hdig := (((hasSum_real_gaussSeries hca_pole).sub
    (hasSum_real_gaussSeries hc1)).mul_left (1 / (1 - a))).congr_fun
    (g := fun n : ℕ ↦ 1 / ((c - 1 + n) * (c - a + n))) fun n ↦ by
      have h1 : c - 1 + (n : ℝ) ≠ 0 := hc1 n
      have h2 : c - a + (n : ℝ) ≠ 0 := hca_pole n
      field_simp [h1a, h1, h2]
      ring
  have heq := tendsto_nhds_unique (tendsto_sum_inv_mul_inv_shift hc1 hac) hdig.tendsto_sum_nat
  have htsum :
      (∑' k : ℕ, (ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * ((k : ℝ) + 1))) =
        (c - 1) / (1 - a) * (Real.digamma (c - a) - Real.digamma (c - 1)) := by
    rw [div_eq_iff hc1_0] at heq
    rw [heq]; ring
  exact htsum ▸ hs.hasSum

/-- **Digamma `${}_3F_2(a, 1, 1; c, 2; 1)` summation (`HasSum` form)**:
for `1 < c`, `a < c`, and `a ≠ 1`,
`HasSum (fun k ↦ (a)_k / ((c)_k * (k + 1))) ((c - 1) / (1 - a) * (ψ(c - a) - ψ(c - 1)))`. -/
theorem hasSum_ascPochhammer_div_mul_succ {a c : ℝ} (hc : 1 < c) (hac : a < c) (ha : a ≠ 1) :
    HasSum
      (fun k : ℕ ↦ (ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * ((k : ℝ) + 1)))
      ((c - 1) / (1 - a) * (Real.digamma (c - a) - Real.digamma (c - 1))) :=
  hasSum_ascPochhammer_div_mul_succ_of_ne
    (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) hac ha

/-- **Digamma `${}_3F_2(a, 1, 1; c, 2; 1)` summation (`tsum` form)** for `1 < c`, `a < c`, `a ≠ 1`.
-/
theorem tsum_ascPochhammer_div_mul_succ {a c : ℝ} (hc : 1 < c) (hac : a < c) (ha : a ≠ 1) :
    (∑' k : ℕ, (ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval c * ((k : ℝ) + 1))) =
      (c - 1) / (1 - a) * (Real.digamma (c - a) - Real.digamma (c - 1)) :=
  (hasSum_ascPochhammer_div_mul_succ hc hac ha).tsum_eq

/-- **Confluent `a = 1` trigamma `${}_3F_2(1, 1, 1; c, 2; 1)` summation**: for `1 < c`,
`HasSum (fun k ↦ (1)_k / ((c)_k * (k + 1))) ((c - 1) * ψ^{(1)}(c - 1))`. -/
theorem hasSum_ascPochhammer_one_div_mul_succ {c : ℝ} (hc : 1 < c) :
    HasSum
      (fun k : ℕ ↦
        (ascPochhammer ℝ k).eval (1 : ℝ) / ((ascPochhammer ℝ k).eval c * ((k : ℝ) + 1)))
      ((c - 1) * Real.polygamma 1 (c - 1)) := by
  have hc1_pos : 0 < c - 1 := by linarith
  have hc1 : ∀ k : ℕ, c - 1 + k ≠ 0 := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc_ne : ∀ k : ℕ, c + k ≠ 0 := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hs := (summable_abs_ascPochhammer_div_mul_succ (a := 1) hc_ne hc).of_abs
  have htrig : HasSum (fun n : ℕ ↦ 1 / ((c - 1 + n) * (c - 1 + n)))
      (Real.polygamma 1 (c - 1)) :=
    (Real.hasSum_polygamma_of_pos (le_refl 1) hc1_pos).congr_fun fun n ↦ by
      simp [sq]
  have heq := tendsto_nhds_unique (tendsto_sum_inv_mul_inv_shift (a := 1) hc1 hc)
    htrig.tendsto_sum_nat
  have htsum :
      (∑' k : ℕ,
        (ascPochhammer ℝ k).eval (1 : ℝ) / ((ascPochhammer ℝ k).eval c * ((k : ℝ) + 1))) =
        (c - 1) * Real.polygamma 1 (c - 1) := by
    rw [div_eq_iff hc1_pos.ne'] at heq
    linarith
  exact htsum ▸ hs.hasSum

/-- **Basel specialization (`a = 1, c = 2`)**:
`HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6)`. -/
theorem hasSum_one_div_natCast_add_one_sq :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := hasSum_ascPochhammer_one_div_mul_succ (c := 2) one_lt_two
  rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul, Real.polygamma_one_one] at h
  refine h.congr_fun fun k ↦ ?_
  have hp2 : (ascPochhammer ℝ k).eval (2 : ℝ) = (k ! : ℝ) * ((k : ℝ) + 1) := by
    have hs := ascPochhammer_succ_eval k (1 : ℝ)
    rw [Hypergeometric.ascPochhammer_eval_succ_left k 1, one_mul, one_add_one_eq_two,
      ascPochhammer_eval_one, add_comm (1 : ℝ)] at hs
    exact hs
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [ascPochhammer_eval_one, hp2, sq]
  field_simp [hk_ne]

/-! ### 3. Concrete Witness and Boundary Sharpness -/

/-- **Odd-square series evaluation via Whipple's `${}_3F_2` theorem at `(a, e) = (1 / 2, 3 / 2)`**:
`HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ 2) (π ^ 2 / 8)`. -/
theorem hasSum_inv_two_mul_add_one_sq :
    HasSum (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 8) := by
  have hw := hasSum_whipple_one (a := 1 / 2) (e := 3 / 2) (by norm_num) (by norm_num)
  have hG32 : Real.Gamma (3 / 2 : ℝ) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hrhs :
      Real.pi * Real.Gamma (3 / 2 : ℝ) * Real.Gamma (3 - (3 / 2 : ℝ)) /
        (2 * Real.Gamma ((1 / 2 + 3 / 2) / 2) * Real.Gamma ((1 / 2 + 3 - 3 / 2) / 2) *
          Real.Gamma ((1 - 1 / 2 + 3 / 2) / 2) * Real.Gamma ((4 - 1 / 2 - 3 / 2) / 2)) =
      Real.pi ^ 2 / 8 := by
    rw [show (3 : ℝ) - 3 / 2 = 3 / 2 by norm_num,
      show ((1 / 2 : ℝ) + 3 / 2) / 2 = 1 by norm_num,
      show ((1 / 2 : ℝ) + 3 - 3 / 2) / 2 = 1 by norm_num,
      show (1 - (1 / 2 : ℝ) + 3 / 2) / 2 = 1 by norm_num,
      show (4 - (1 / 2 : ℝ) - 3 / 2) / 2 = 1 by norm_num,
      Real.Gamma_one, hG32]
    calc
      Real.pi * (√π / 2) * (√π / 2) / (2 * 1 * 1 * 1 * 1)
        = Real.pi * (√π * √π) / 8 := by ring
      _ = Real.pi ^ 2 / 8 := by rw [Real.mul_self_sqrt Real.pi_pos.le, sq]
  rw [hrhs, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (3 : ℝ) - 3 / 2 = 3 / 2 by norm_num] at hw
  refine hw.congr_fun fun k ↦ ?_
  have hden : (ascPochhammer ℝ k).eval (3 / 2 : ℝ) ≠ 0 :=
    ascPochhammer_eval_ne_zero (fun j ↦ by positivity) k
  have hk_odd : (2 : ℝ) * k + 1 ≠ 0 := by positivity
  have hr : (ascPochhammer ℝ k).eval (1 / 2 : ℝ) / (ascPochhammer ℝ k).eval (3 / 2 : ℝ) =
      1 / (2 * (k : ℝ) + 1) := by
    have hrel := ascPochhammer_eval_succ k (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hrel
    field_simp [hden, hk_odd]
    linear_combination -2 * hrel
  symm
  calc
    (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) /
        ((ascPochhammer ℝ k).eval (3 / 2 : ℝ) * (ascPochhammer ℝ k).eval (3 / 2 : ℝ))
      = ((ascPochhammer ℝ k).eval (1 / 2 : ℝ) / (ascPochhammer ℝ k).eval (3 / 2 : ℝ)) ^ 2 := by
        ring
    _ = 1 / (2 * (k : ℝ) + 1) ^ 2 := by rw [hr, one_div, inv_pow, one_div]

/-- **Boundary sharpness of `a < c` in `PaperLib.Real.hasSum_ascPochhammer_div_mul_succ`**: at
`a = c` with `0 < c`, the series `(c)_k / ((c)_k * (k + 1))` diverges (`¬ Summable`). -/
theorem not_summable_ascPochhammer_div_mul_succ_self {c : ℝ} (hc : 0 < c) :
    ¬ Summable (fun k : ℕ ↦
      (ascPochhammer ℝ k).eval c / ((ascPochhammer ℝ k).eval c * ((k : ℝ) + 1))) := by
  intro hs
  have h1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) := by
    refine hs.congr fun k ↦ ?_
    have hpc : (ascPochhammer ℝ k).eval c ≠ 0 := (ascPochhammer_pos k c hc).ne'
    push_cast
    field_simp [hpc]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp h1)

end PaperLib.Real

namespace PaperLib.Hypergeometric

open _root_.Hypergeometric

/-- **Whipple's `${}_3F_2(a, 1 - a, 1; e, 3 - e; 1)` summation** in `Hypergeometric.generalized`
form for `0 < e < 3`. -/
theorem generalized_whipple_three_two {a e : ℝ} (he0 : 0 < e) (he3 : e < 3) :
    generalized ![a, 1 - a, 1] ![e, 3 - e] (1 : ℝ) =
      Real.pi * Real.Gamma e * Real.Gamma (3 - e) /
        (2 * Real.Gamma ((a + e) / 2) * Real.Gamma ((a + 3 - e) / 2) *
          Real.Gamma ((1 - a + e) / 2) * Real.Gamma ((4 - a - e) / 2)) := by
  rw [generalized_def, ← PaperLib.Real.tsum_whipple_one he0 he3]
  refine tsum_congr fun k ↦ ?_
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_one]
  field_simp [hk_ne]

/-- **Digamma `${}_3F_2(a, 1, 1; c, 2; 1)` summation** in `Hypergeometric.generalized` form for
`1 < c`, `a < c`, and `a ≠ 1`. -/
theorem generalized_digamma_three_two {a c : ℝ} (hc : 1 < c) (hac : a < c) (ha : a ≠ 1) :
    generalized ![a, 1, 1] ![c, 2] (1 : ℝ) =
      (c - 1) / (1 - a) * (Real.digamma (c - a) - Real.digamma (c - 1)) := by
  rw [generalized_def, ← PaperLib.Real.tsum_ascPochhammer_div_mul_succ hc hac ha]
  refine tsum_congr fun k ↦ ?_
  have hp2 : (ascPochhammer ℝ k).eval (2 : ℝ) = (k ! : ℝ) * ((k : ℝ) + 1) := by
    have hs := ascPochhammer_succ_eval k (1 : ℝ)
    rw [ascPochhammer_eval_succ_left k 1, one_mul, one_add_one_eq_two,
      ascPochhammer_eval_one, add_comm (1 : ℝ)] at hs
    exact hs
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_one, hp2]
  field_simp [hk_ne]

end PaperLib.Hypergeometric

end
