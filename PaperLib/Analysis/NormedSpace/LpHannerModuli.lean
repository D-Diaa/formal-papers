module

public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Analysis.Convex.Uniform.Modulus

import PaperLib.Analysis.NormedSpace.LpHanner
import PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Basic.Real.Sign

/-!
# Moduli of Convexity and Smoothness and Norm Equivalence on Finite `ℓᵖ`

This module builds on `PaperLib.Analysis.NormedSpace.LpHanner` to establish the sharp
quantitative moduli of convexity and smoothness, qualitative uniform convexity and smoothness (with
endpoint failure witnesses at `p = 1, ∞`), and sharp norm-equivalence constants against `ℓ²` on
finite real `ℓᵖ` spaces `PiLp p (fun _ : ι ↦ ℝ)` for `[Fintype ι]`:

1. **Exact and quadratic/power-law moduli of convexity and smoothness**:
   - For `1 ≤ p ≤ 2`: exact formula `PiLp.modulusOfSmoothness_eq_of_le_two` when `[Nontrivial ι]`
     and sharp upper bound `PiLp.modulusOfSmoothness_le_of_le_two` (`ρ(τ) ≤ |τ| ^ p / p`).
   - For `2 ≤ p < ∞`: exact formula `PiLp.modulusOfConvexity_eq_of_two_le` when `[Nontrivial ι]`,
     sharp lower bound `PiLp.modulusOfConvexity_ge_of_two_le` (`ε ^ p / (p * 2 ^ p) ≤ δ(ε)`),
     and quadratic smoothness bound `PiLp.modulusOfSmoothness_le_of_two_le`
     (`ρ(τ) ≤ ((p - 1) / 2) * τ ^ 2`).
   - For `1 < p ≤ 2`: quadratic convexity bound `PiLp.modulusOfConvexity_ge_of_le_two`
     (`((p - 1) / 8) * ε ^ 2 ≤ δ(ε)`), deduced from `2 ≤ q < ∞` via Lindenstrauss duality.
   - Qualitative `PiLp.uniformConvexSpace` and `PiLp.isUniformlySmooth` for `1 < p < ∞`, and
     endpoint failure witnesses at `p = 1` and `p = ∞`.
2. **Sharp norm-equivalence constants** between `PiLp p (fun _ : ι ↦ ℝ)` and
   `PiLp 2 (fun _ : ι ↦ ℝ)` (`PiLp.norm_two_le_mul_norm`, `PiLp.norm_le_mul_norm_two`, and
   exact-attainment witnesses).

## Main declarations

* `PiLp.modulusOfConvexity_ge_of_le_two`, `PiLp.le_modulusOfConvexity_of_two_le`,
  `PiLp.modulusOfConvexity_eq_of_two_le`, `PiLp.modulusOfConvexity_ge_of_two_le`
* `PiLp.modulusOfSmoothness_le_one_add_rpow_of_le_two`, `PiLp.modulusOfSmoothness_eq_of_le_two`,
  `PiLp.modulusOfSmoothness_le_of_le_two`, `PiLp.modulusOfSmoothness_le_of_two_le`
* `PiLp.uniformConvexSpace`, `PiLp.isUniformlySmooth`
* `PiLp.not_uniformConvexSpace_one`, `PiLp.not_uniformConvexSpace_top`,
  `PiLp.not_isUniformlySmooth_one`, `PiLp.not_isUniformlySmooth_top`
* `PiLp.norm_two_le_mul_norm`, `PiLp.norm_le_mul_norm_two`,
  `PiLp.exists_norm_two_eq_mul_norm`, `PiLp.exists_norm_eq_mul_norm_two`
-/

public section

open Filter Metric Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace PiLp

/-! ### Quantitative moduli of smoothness and convexity -/

section Moduli

variable {ι : Type*} [Fintype ι]

private lemma rpow_inv_one_add_le {q u : ℝ} (hq : 1 ≤ q) (hu : 0 ≤ u) :
    (1 + u) ^ q⁻¹ ≤ 1 + u / q := by
  have hq0 : 0 < q := by linarith
  rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hq0,
    ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hq0.ne', Real.rpow_one]
  have hneg : (-1 : ℝ) ≤ u / q := by
    have : 0 ≤ u / q := div_nonneg hu hq0.le
    linarith
  have hb := one_add_mul_self_le_rpow_one_add hneg hq
  rwa [mul_div_cancel₀ _ hq0.ne'] at hb

private lemma one_sub_rpow_inv_le {q u : ℝ} (hq : 1 ≤ q) (hu1 : u ≤ 1) :
    (1 - u) ^ q⁻¹ ≤ 1 - u / q := by
  have hq0 : 0 < q := by linarith
  have h1u : 0 ≤ 1 - u / q := by
    have : u / q ≤ 1 := (div_le_one hq0).mpr (hu1.trans hq)
    linarith
  have hneg1 : -1 ≤ -(u / q) := by
    have : u / q ≤ 1 := (div_le_one hq0).mpr (hu1.trans hq)
    linarith
  have hb := one_add_mul_self_le_rpow_one_add hneg1 hq
  have hlhs : 1 + q * -(u / q) = 1 - u := by field_simp [hq0.ne']; ring
  have hrhs : 1 + -(u / q) = 1 - u / q := by ring
  rw [hlhs, hrhs] at hb
  calc (1 - u) ^ q⁻¹
      ≤ ((1 - u / q) ^ q) ^ q⁻¹ := Real.rpow_le_rpow (sub_nonneg.mpr hu1) hb (by positivity)
    _ = 1 - u / q := Real.rpow_rpow_inv h1u hq0.ne'

/-- **Sharp upper bound on the modulus of smoothness for `1 ≤ p ≤ 2`.**
`ρ_{ℓ^p}(τ) ≤ (1 + |τ| ^ p) ^ (1 / p) - 1`. -/
theorem modulusOfSmoothness_le_one_add_rpow_of_le_two {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₂ : p ≤ 2) (τ : ℝ) :
    NormedSpace.modulusOfSmoothness (PiLp p (fun _ : ι ↦ ℝ)) τ ≤
      (1 + |τ| ^ p.toReal) ^ p.toReal⁻¹ - 1 := by
  have hp_top : p ≠ ∞ := (hp₂.trans_lt (by norm_num)).ne
  set q := p.toReal
  have hq₁ : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  have hq₀ : 0 < q := by linarith
  have h1le : 1 ≤ (1 + |τ| ^ q) ^ q⁻¹ :=
    Real.one_le_rpow (by linarith [Real.rpow_nonneg (abs_nonneg τ) q]) (by positivity)
  rw [NormedSpace.modulusOfSmoothness_le_iff]
  refine ⟨by linarith, fun x y hx hy ↦ ?_⟩
  have hclark := norm_add_rpow_add_norm_sub_rpow_le_two_mul (Fact.out : 1 ≤ p) hp₂ x (τ • y)
  have hx' : ‖x‖ ^ q ≤ 1 := by simpa using Real.rpow_le_rpow (norm_nonneg x) hx hq₀.le
  have hy' : ‖τ • y‖ ^ q ≤ |τ| ^ q := by
    rw [norm_smul, Real.norm_eq_abs]
    exact Real.rpow_le_rpow (by positivity) (mul_le_of_le_one_right (abs_nonneg τ) hy) hq₀.le
  have hsum : ‖x + τ • y‖ ^ q + ‖x - τ • y‖ ^ q ≤ 2 * (1 + |τ| ^ q) :=
    hclark.trans (by gcongr)
  have hmean : ((‖x + τ • y‖ + ‖x - τ • y‖) / 2) ^ q ≤ (‖x + τ • y‖ ^ q + ‖x - τ • y‖ ^ q) / 2 := by
    have hconv := (convexOn_rpow hq₁).2 (mem_Ici.mpr (norm_nonneg (x + τ • y)))
      (mem_Ici.mpr (norm_nonneg (x - τ • y))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    change (1 / 2 * ‖x + τ • y‖ + 1 / 2 * ‖x - τ • y‖) ^ q ≤
        1 / 2 * ‖x + τ • y‖ ^ q + 1 / 2 * ‖x - τ • y‖ ^ q at hconv
    have hl : (‖x + τ • y‖ + ‖x - τ • y‖) / 2 = 1 / 2 * ‖x + τ • y‖ + 1 / 2 * ‖x - τ • y‖ := by
      ring
    have hr : (‖x + τ • y‖ ^ q + ‖x - τ • y‖ ^ q) / 2 =
        1 / 2 * ‖x + τ • y‖ ^ q + 1 / 2 * ‖x - τ • y‖ ^ q := by ring
    rw [hl, hr]
    exact hconv
  have hpow_le : ((‖x + τ • y‖ + ‖x - τ • y‖) / 2) ^ q ≤ 1 + |τ| ^ q := by linarith
  have hroot : (‖x + τ • y‖ + ‖x - τ • y‖) / 2 ≤ (1 + |τ| ^ q) ^ q⁻¹ := by
    calc (‖x + τ • y‖ + ‖x - τ • y‖) / 2
        = (((‖x + τ • y‖ + ‖x - τ • y‖) / 2) ^ q) ^ q⁻¹ :=
          (Real.rpow_rpow_inv (by positivity) hq₀.ne').symm
      _ ≤ (1 + |τ| ^ q) ^ q⁻¹ := Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
  linarith

/-- **Exact modulus of smoothness on nontrivial finite `ℓᵖ` for `1 ≤ p ≤ 2`.**
When `[Nontrivial ι]`, `ρ_{ℓ^p}(τ) = (1 + |τ| ^ p) ^ (1 / p) - 1`. -/
theorem modulusOfSmoothness_eq_of_le_two [Nontrivial ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₂ : p ≤ 2) (τ : ℝ) :
    NormedSpace.modulusOfSmoothness (PiLp p (fun _ : ι ↦ ℝ)) τ =
      (1 + |τ| ^ p.toReal) ^ p.toReal⁻¹ - 1 := by
  classical
  refine le_antisymm (modulusOfSmoothness_le_one_add_rpow_of_le_two hp₂ τ) ?_
  have hp_top : p ≠ ∞ := (hp₂.trans_lt (by norm_num)).ne
  set q := p.toReal
  have hq₀ : 0 < q := lt_of_lt_of_le zero_lt_one
    (by simpa [q] using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p))
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let x : PiLp p (fun _ : ι ↦ ℝ) := PiLp.single p i 1
  let y : PiLp p (fun _ : ι ↦ ℝ) := PiLp.single p j 1
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : ‖y‖ = 1 := by simp [y]
  have hnorm_pm (σ : ℝ) : ‖x + σ • y‖ = (1 + |σ| ^ q) ^ q⁻¹ := by
    rw [PiLp.norm_eq_sum hq₀, one_div]
    congr 1
    have hsum : ∑ k : ι, ‖(x + σ • y) k‖ ^ q = ‖(x + σ • y) i‖ ^ q + ‖(x + σ • y) j‖ ^ q := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, ‖(x + σ • y) k‖ ^ q = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [x, y, hki, hkj, Real.zero_rpow hq₀.ne']
      rw [hrest, add_zero]
    rw [hsum]
    simp [x, y, hij, hij.symm, Real.norm_eq_abs, Real.one_rpow]
  have hle := NormedSpace.le_modulusOfSmoothness (PiLp p (fun _ : ι ↦ ℝ)) (τ := τ) hx.le hy.le
  have hneg : x - τ • y = x + (-τ) • y := by rw [neg_smul, sub_eq_add_neg]
  rw [hneg, hnorm_pm τ, hnorm_pm (-τ), abs_neg] at hle
  linarith

/-- **Power-law modulus of smoothness bound for `1 ≤ p ≤ 2`.**
`ρ_{ℓ^p}(τ) ≤ |τ| ^ p / p`. -/
theorem modulusOfSmoothness_le_of_le_two {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₂ : p ≤ 2) (τ : ℝ) :
    NormedSpace.modulusOfSmoothness (PiLp p (fun _ : ι ↦ ℝ)) τ ≤ |τ| ^ p.toReal / p.toReal := by
  have hp_top : p ≠ ∞ := (hp₂.trans_lt (by norm_num)).ne
  have hq₁ : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  exact (modulusOfSmoothness_le_one_add_rpow_of_le_two hp₂ τ).trans
    (by linarith [rpow_inv_one_add_le hq₁ (Real.rpow_nonneg (abs_nonneg τ) p.toReal)])

/-- **Clarkson modulus of convexity bound for `2 ≤ p < ∞`.**
`1 - (1 - (ε / 2) ^ p) ^ (1 / p) ≤ δ_{ℓ^p}(ε)` for `0 ≤ ε ≤ 2`. -/
theorem le_modulusOfConvexity_of_two_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₂ : 2 ≤ p) (hp_top : p ≠ ∞) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₂ : ε ≤ 2) :
    1 - (1 - (ε / 2) ^ p.toReal) ^ p.toReal⁻¹ ≤
      TauCeti.modulusOfConvexity (PiLp p (fun _ : ι ↦ ℝ)) ε := by
  set q := p.toReal
  have hq₂ : 2 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp₂
  have hq₀ : 0 < q := by linarith
  have he2 : (ε / 2) ^ q ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hq₀.le
  rw [TauCeti.le_modulusOfConvexity_iff]
  refine ⟨sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr he2) _), fun x y hx hy hxy ↦ ?_⟩
  have hclark := norm_add_rpow_add_norm_sub_rpow_le_clarkson hp₂ hp_top x y
  have hx' : ‖x‖ ^ q ≤ 1 := by simpa using Real.rpow_le_rpow (norm_nonneg x) hx hq₀.le
  have hy' : ‖y‖ ^ q ≤ 1 := by simpa using Real.rpow_le_rpow (norm_nonneg y) hy hq₀.le
  have h2q : (2 : ℝ) ^ (q - 1) * (‖x‖ ^ q + ‖y‖ ^ q) ≤ 2 ^ q := by
    calc (2 : ℝ) ^ (q - 1) * (‖x‖ ^ q + ‖y‖ ^ q)
        ≤ 2 ^ (q - 1) * (1 + 1) := by gcongr
      _ = 2 ^ q := by rw [Real.rpow_sub_one two_ne_zero]; ring
  have hsub : ε ^ q ≤ ‖x - y‖ ^ q := Real.rpow_le_rpow hε₀ hxy hq₀.le
  have hadd_le : ‖x + y‖ ^ q ≤ 2 ^ q - ε ^ q := by linarith
  have hdiv : (‖x + y‖ / 2) ^ q ≤ 1 - (ε / 2) ^ q := by
    rw [Real.div_rpow (norm_nonneg _) zero_le_two, Real.div_rpow hε₀ zero_le_two,
      div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two q)]
    have h2pos : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two q).ne'
    calc ‖x + y‖ ^ q ≤ 2 ^ q - ε ^ q := hadd_le
      _ = (1 - ε ^ q / 2 ^ q) * 2 ^ q := by field_simp [h2pos]
  have hroot : ‖x + y‖ / 2 ≤ (1 - (ε / 2) ^ q) ^ q⁻¹ := by
    calc ‖x + y‖ / 2 = ((‖x + y‖ / 2) ^ q) ^ q⁻¹ :=
          (Real.rpow_rpow_inv (by positivity) hq₀.ne').symm
      _ ≤ (1 - (ε / 2) ^ q) ^ q⁻¹ := Real.rpow_le_rpow (by positivity) hdiv (by positivity)
  linarith

/-- **Exact modulus of convexity on nontrivial finite `ℓᵖ` for `2 ≤ p < ∞`.**
When `[Nontrivial ι]` and `0 ≤ ε ≤ 2`, `δ_{ℓ^p}(ε) = 1 - (1 - (ε / 2) ^ p) ^ (1 / p)`. -/
theorem modulusOfConvexity_eq_of_two_le [Nontrivial ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₂ : 2 ≤ p) (hp_top : p ≠ ∞) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₂ : ε ≤ 2) :
    TauCeti.modulusOfConvexity (PiLp p (fun _ : ι ↦ ℝ)) ε =
      1 - (1 - (ε / 2) ^ p.toReal) ^ p.toReal⁻¹ := by
  classical
  refine le_antisymm ?_ (le_modulusOfConvexity_of_two_le hp₂ hp_top hε₀ hε₂)
  set q := p.toReal
  have hq₀ : 0 < q := by
    have : 2 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp₂
    linarith
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  rcases hε₂.eq_or_lt with rfl | hε_lt
  · let x : PiLp p (fun _ : ι ↦ ℝ) := PiLp.single p i 1
    have hx : ‖x‖ = 1 := by simp [x]
    have hnx : ‖-x‖ = 1 := by simp [hx]
    have hsep : (2 : ℝ) ≤ ‖x - (-x)‖ := by
      rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_of_nonneg zero_le_two, hx, mul_one]
    have hmod := TauCeti.modulusOfConvexity_le (PiLp p (fun _ : ι ↦ ℝ)) hx.le hnx.le hsep
    simpa [add_neg_cancel, Real.zero_rpow (inv_ne_zero hq₀.ne')] using hmod
  · set a : ℝ := (1 - (ε / 2) ^ q) ^ q⁻¹
    have hepow_lt : (ε / 2) ^ q < 1 :=
      Real.rpow_lt_one (by linarith) (by linarith) hq₀
    have ha_pos : 0 < a := Real.rpow_pos_of_pos (sub_pos.mpr hepow_lt) _
    set b : ℝ := ε / 2
    have hb_nn : 0 ≤ b := by dsimp [b]; positivity
    have hsum_q : a ^ q + b ^ q = 1 := by
      have haq : a ^ q = 1 - (ε / 2) ^ q := Real.rpow_inv_rpow (sub_nonneg.mpr hepow_lt.le) hq₀.ne'
      dsimp [b]
      linarith
    let x : PiLp p (fun _ : ι ↦ ℝ) := PiLp.single p i a + PiLp.single p j b
    let y : PiLp p (fun _ : ι ↦ ℝ) := PiLp.single p i a - PiLp.single p j b
    have hnorm_pm (c : ℝ) :
        ‖PiLp.single (β := fun _ : ι ↦ ℝ) p i a +
          PiLp.single (β := fun _ : ι ↦ ℝ) p j c‖ ^ q = |a| ^ q + |c| ^ q := by
      rw [norm_rpow_eq_sum_abs hq₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
          |(PiLp.single (β := fun _ : ι ↦ ℝ) p i a +
            PiLp.single (β := fun _ : ι ↦ ℝ) p j c) k| ^ q = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [hki, hkj, Real.zero_rpow hq₀.ne']
      rw [hrest, add_zero]
      simp [q, hij, hij.symm]
    have hx_norm : ‖x‖ = 1 := by
      have hx_q : ‖x‖ ^ q = 1 := by
        simpa [x, abs_of_pos ha_pos, abs_of_nonneg hb_nn, hsum_q] using hnorm_pm b
      calc ‖x‖ = (‖x‖ ^ q) ^ q⁻¹ := (Real.rpow_rpow_inv (norm_nonneg _) hq₀.ne').symm
        _ = 1 := by rw [hx_q, Real.one_rpow]
    have hy_norm : ‖y‖ = 1 := by
      have hy_q : ‖y‖ ^ q = 1 := by
        have hy_eq : y = PiLp.single p i a + PiLp.single p j (-b) := by
          dsimp [y]; rw [PiLp.single_neg, sub_eq_add_neg]
        rw [hy_eq]
        simpa [abs_of_pos ha_pos, abs_of_nonneg hb_nn, hsum_q] using hnorm_pm (-b)
      calc ‖y‖ = (‖y‖ ^ q) ^ q⁻¹ := (Real.rpow_rpow_inv (norm_nonneg _) hq₀.ne').symm
        _ = 1 := by rw [hy_q, Real.one_rpow]
    have hxy_sub : x - y = PiLp.single p j (2 * b) := by
      dsimp [x, y]; ext k
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.single_apply]
      split_ifs <;> ring
    have hxy_sep : ε ≤ ‖x - y‖ := by
      rw [hxy_sub, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
      dsimp [b]; linarith
    have hxy_add : x + y = PiLp.single p i (2 * a) := by
      dsimp [x, y]; ext k
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.single_apply]
      split_ifs <;> ring
    have hmod := TauCeti.modulusOfConvexity_le (PiLp p (fun _ : ι ↦ ℝ))
      hx_norm.le hy_norm.le hxy_sep
    rw [hxy_add, PiLp.norm_single, Real.norm_of_nonneg (by positivity)] at hmod
    simpa [a] using hmod

/-- **Power-law lower bound on the modulus of convexity for `2 ≤ p < ∞`.**
`ε ^ p / (p * 2 ^ p) ≤ δ_{ℓ^p}(ε)` for `0 ≤ ε ≤ 2`. -/
theorem modulusOfConvexity_ge_of_two_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₂ : 2 ≤ p) (hp_top : p ≠ ∞) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₂ : ε ≤ 2) :
    ε ^ p.toReal / (p.toReal * 2 ^ p.toReal) ≤
      TauCeti.modulusOfConvexity (PiLp p (fun _ : ι ↦ ℝ)) ε := by
  set q := p.toReal
  have hq₁ : 1 ≤ q := by
    have : 2 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp₂
    linarith
  have hq₀ : 0 < q := by linarith
  have he2_le : (ε / 2) ^ q ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hq₀.le
  have hbern := one_sub_rpow_inv_le hq₁ he2_le
  have hdiv : (ε / 2) ^ q / q = ε ^ q / (q * 2 ^ q) := by
    rw [Real.div_rpow hε₀ zero_le_two, div_div, mul_comm (2 ^ q) q]
  exact (by linarith : ε ^ q / (q * 2 ^ q) ≤ 1 - (1 - (ε / 2) ^ q) ^ q⁻¹).trans
    (le_modulusOfConvexity_of_two_le hp₂ hp_top hε₀ hε₂)

section SmoothnessTwoLe

private noncomputable def smoothF (q t : ℝ) : ℝ :=
  (((1 + t) ^ q + |1 - t| ^ q) / 2) ^ q⁻¹

private noncomputable def smoothFDeriv (q t : ℝ) : ℝ :=
  (((1 + t) ^ q + |1 - t| ^ q) / 2) ^ (q⁻¹ - 1) *
    ((1 + t) ^ (q - 1) - Real.sign (1 - t) * |1 - t| ^ (q - 1)) / 2

private lemma smoothS_ge_one {q t : ℝ} (hq : 1 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 ≤ ((1 + t) ^ q + |1 - t| ^ q) / 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr ht1)]
  have hconv := (convexOn_rpow hq).2 (mem_Ici.mpr (by linarith : 0 ≤ 1 + t))
    (mem_Ici.mpr (by linarith : 0 ≤ 1 - t)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  change (1 / 2 * (1 + t) + 1 / 2 * (1 - t)) ^ q ≤
      1 / 2 * (1 + t) ^ q + 1 / 2 * (1 - t) ^ q at hconv
  have havg : 1 / 2 * (1 + t) + 1 / 2 * (1 - t) = 1 := by ring
  rw [havg, Real.one_rpow] at hconv
  linarith

private lemma smoothS_pos {q t : ℝ} (ht0 : 0 ≤ t) :
    0 < ((1 + t) ^ q + |1 - t| ^ q) / 2 := by
  have h1 : 0 < (1 + t) ^ q := Real.rpow_pos_of_pos (by linarith) q
  have h2 : 0 ≤ |1 - t| ^ q := Real.rpow_nonneg (abs_nonneg _) q
  linarith

private lemma hasDerivAt_smoothF {q t : ℝ} (hq : 1 < q) (ht0 : 0 ≤ t) :
    HasDerivAt (smoothF q) (smoothFDeriv q t) t := by
  have hq0 : q ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ q) (q * (1 + t) ^ (q - 1)) t := by
    have h1t : 0 < 1 + t := by linarith
    have h := ((hasDerivAt_id t).const_add 1).rpow_const (p := q) (Or.inl h1t.ne')
    refine h.congr_deriv ?_
    change 1 * q * (1 + t) ^ (q - 1) = q * (1 + t) ^ (q - 1)
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ |1 - s| ^ q)
      (-(q * |1 - t| ^ (q - 1) * Real.sign (1 - t))) t := by
    have hcomp := (hasDerivAt_abs_rpow hq (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
    exact hcomp.congr_deriv (by ring)
  have hS : HasDerivAt (fun s : ℝ ↦ ((1 + s) ^ q + |1 - s| ^ q) / 2)
      ((q * (1 + t) ^ (q - 1) - q * |1 - t| ^ (q - 1) * Real.sign (1 - t)) / 2) t := by
    simpa [sub_eq_add_neg] using (h1.add h2).div_const 2
  have hpow := hS.rpow_const (p := q⁻¹) (Or.inl (smoothS_pos ht0).ne')
  refine hpow.congr_deriv ?_
  dsimp [smoothFDeriv]
  field_simp [hq0]

private lemma continuous_smoothF {q : ℝ} (hq : 1 < q) : Continuous (smoothF q) := by
  have hS : Continuous (fun r : ℝ ↦ ((1 + r) ^ q + |1 - r| ^ q) / 2) :=
    (((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)).add
      ((continuous_const.sub continuous_id).abs.rpow_const
        fun _ ↦ Or.inr (by linarith))).div_const 2
  exact hS.rpow_const fun _ ↦ Or.inr (by positivity)

private lemma smoothFDeriv_continuousOn {q : ℝ} (hq : 1 < q) :
    ContinuousOn (smoothFDeriv q) (Ici 0) := by
  have hScont : Continuous (fun t : ℝ ↦ ((1 + t) ^ q + |1 - t| ^ q) / 2) :=
    (((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)).add
      ((continuous_const.sub continuous_id).abs.rpow_const
        fun _ ↦ Or.inr (by linarith))).div_const 2
  have h1 : ContinuousOn (fun t : ℝ ↦ (((1 + t) ^ q + |1 - t| ^ q) / 2) ^ (q⁻¹ - 1)) (Ici 0) := by
    intro t ht
    exact ((hScont.continuousAt.rpow_const (Or.inl (smoothS_pos ht).ne'))).continuousWithinAt
  have h2 : Continuous (fun t : ℝ ↦ (1 + t) ^ (q - 1)) :=
    (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)
  exact ((h1.mul (h2.sub (continuous_sign_mul_abs_sub_rpow hq)).continuousOn).div_const 2).congr
    fun _ _ ↦ rfl

private lemma hasDerivAt_smoothFDeriv_Ioo {q t : ℝ} (hq : 2 ≤ q) (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (smoothFDeriv q)
      ((q - 1) * (1 - t ^ 2) ^ (q - 2) * (((1 + t) ^ q + |1 - t| ^ q) / 2) ^ (q⁻¹ - 2)) t := by
  have hq0 : q ≠ 0 := by linarith
  have hqinv_ne : 1 + (q⁻¹ - 2) ≠ 0 := by
    have : q⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos hq
    linarith
  set u := 1 + t
  set v := 1 - t
  have hu : 0 < u := by dsimp [u]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  let Sfn : ℝ → ℝ := fun s ↦ ((1 + s) ^ q + (1 - s) ^ q) / 2
  let Dfn : ℝ → ℝ := fun s ↦ (1 + s) ^ (q - 1) - (1 - s) ^ (q - 1)
  have hS : HasDerivAt Sfn (q * (u ^ (q - 1) - v ^ (q - 1)) / 2) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ q) (q * u ^ (q - 1)) t := by
      have h := ((hasDerivAt_id t).const_add 1).rpow_const (p := q) (Or.inl hu.ne')
      simpa [u, mul_comm, mul_assoc, mul_left_comm] using h
    have hb : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ q) (-(q * v ^ (q - 1))) t := by
      have hd := ((hasDerivAt_id t).const_sub 1).rpow_const (p := q) (Or.inl hv.ne')
      refine hd.congr_deriv ?_
      change -1 * q * (1 - t) ^ (q - 1) = -(q * v ^ (q - 1))
      dsimp [v]; ring
    exact ((ha.add hb).div_const 2).congr_deriv (by ring)
  have hD : HasDerivAt Dfn ((q - 1) * (u ^ (q - 2) + v ^ (q - 2))) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (q - 1)) ((q - 1) * u ^ (q - 2)) t := by
      have h := ((hasDerivAt_id t).const_add 1).rpow_const (p := q - 1) (Or.inl hu.ne')
      refine h.congr_deriv ?_
      change 1 * (q - 1) * (1 + t) ^ (q - 1 - 1) = (q - 1) * u ^ (q - 2)
      dsimp [u]; ring_nf
    have hb : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (q - 1)) (-((q - 1) * v ^ (q - 2))) t := by
      have hd := ((hasDerivAt_id t).const_sub 1).rpow_const (p := q - 1) (Or.inl hv.ne')
      refine hd.congr_deriv ?_
      change -1 * (q - 1) * (1 - t) ^ (q - 1 - 1) = -((q - 1) * v ^ (q - 2))
      dsimp [v]; ring_nf
    exact (ha.sub hb).congr_deriv (by ring)
  have hSpos : 0 < Sfn t := by dsimp [Sfn]; positivity
  have hSpow : HasDerivAt (fun s : ℝ ↦ Sfn s ^ (q⁻¹ - 1))
      ((q⁻¹ - 1) * Sfn t ^ (q⁻¹ - 2) * (q * (u ^ (q - 1) - v ^ (q - 1)) / 2)) t := by
    have hd := hS.rpow_const (p := q⁻¹ - 1) (Or.inl hSpos.ne')
    exact hd.congr_deriv (by ring_nf)
  have hprod := (hSpow.mul hD).div_const 2
  have hev : smoothFDeriv q =ᶠ[𝓝 t] fun s : ℝ ↦ Sfn s ^ (q⁻¹ - 1) * Dfn s / 2 := by
    filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
    dsimp [smoothFDeriv, Sfn, Dfn]
    rw [abs_of_pos (sub_pos.mpr hs.2), Real.sign_of_pos (sub_pos.mpr hs.2), one_mul]
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [abs_of_pos hv]
  have hS_eq : Sfn t = (u ^ q + v ^ q) / 2 := rfl
  have hS_pow : Sfn t ^ (q⁻¹ - 1) = Sfn t * Sfn t ^ (q⁻¹ - 2) := by
    rw [← Real.rpow_one_add' hSpos.le hqinv_ne]
    congr 1; ring
  have hu_pow : u ^ q = u ^ 2 * u ^ (q - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hu]; congr 1; norm_num
  have hv_pow : v ^ q = v ^ 2 * v ^ (q - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hv]; congr 1; norm_num
  have hu_pow1 : u ^ (q - 1) = u * u ^ (q - 2) := by
    rw [← Real.rpow_one_add' hu.le (by linarith : 1 + (q - 2) ≠ 0)]; congr 1; ring
  have hv_pow1 : v ^ (q - 1) = v * v ^ (q - 2) := by
    rw [← Real.rpow_one_add' hv.le (by linarith : 1 + (q - 2) ≠ 0)]; congr 1; ring
  have huv_eq : (1 - t ^ 2) ^ (q - 2) = u ^ (q - 2) * v ^ (q - 2) := by
    rw [← Real.mul_rpow hu.le hv.le]
    congr 1; dsimp [u, v]; ring
  have halg : (u ^ q + v ^ q) * (u ^ (q - 2) + v ^ (q - 2)) - (u ^ (q - 1) - v ^ (q - 1)) ^ 2 =
      4 * (u ^ (q - 2) * v ^ (q - 2)) := by
    rw [hu_pow, hv_pow, hu_pow1, hv_pow1]
    have huv4 : (u + v) ^ 2 = 4 := by dsimp [u, v]; ring
    linear_combination u ^ (q - 2) * v ^ (q - 2) * huv4
  have hD_eq : Dfn t = u ^ (q - 1) - v ^ (q - 1) := rfl
  rw [hD_eq, hS_pow, hS_eq, huv_eq]
  have hq_inv : (q⁻¹ - 1) * q = -(q - 1) := by field_simp [hq0]; ring
  calc ((q⁻¹ - 1) * ((u ^ q + v ^ q) / 2) ^ (q⁻¹ - 2) * (q * (u ^ (q - 1) - v ^ (q - 1)) / 2) *
          (u ^ (q - 1) - v ^ (q - 1)) +
          (u ^ q + v ^ q) / 2 * ((u ^ q + v ^ q) / 2) ^ (q⁻¹ - 2) *
            ((q - 1) * (u ^ (q - 2) + v ^ (q - 2)))) / 2
      = (q - 1) / 4 * (((u ^ q + v ^ q) * (u ^ (q - 2) + v ^ (q - 2)) -
          (u ^ (q - 1) - v ^ (q - 1)) ^ 2) * ((u ^ q + v ^ q) / 2) ^ (q⁻¹ - 2)) := by
        have : (q⁻¹ - 1) * q = -(q - 1) := hq_inv
        linear_combination (u ^ (q - 1) - v ^ (q - 1)) ^ 2 *
          ((u ^ q + v ^ q) / 2) ^ (q⁻¹ - 2) / 4 * this
    _ = (q - 1) * (u ^ (q - 2) * v ^ (q - 2)) * ((u ^ q + v ^ q) / 2) ^ (q⁻¹ - 2) := by
        rw [halg]; ring

private lemma hasDerivAt_smoothFDeriv_Ioi {q t : ℝ} (hq : 2 ≤ q) (ht1 : 1 < t) :
    HasDerivAt (smoothFDeriv q)
      ((q - 1) * (t ^ 2 - 1) ^ (q - 2) * (((1 + t) ^ q + |1 - t| ^ q) / 2) ^ (q⁻¹ - 2)) t := by
  have hq0 : q ≠ 0 := by linarith
  have hqinv_ne : 1 + (q⁻¹ - 2) ≠ 0 := by
    have : q⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos hq
    linarith
  set u := t + 1
  set v := t - 1
  have hu : 0 < u := by dsimp [u]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  let Sfn : ℝ → ℝ := fun s ↦ ((s + 1) ^ q + (s - 1) ^ q) / 2
  let Dfn : ℝ → ℝ := fun s ↦ (s + 1) ^ (q - 1) + (s - 1) ^ (q - 1)
  have hS : HasDerivAt Sfn (q * (u ^ (q - 1) + v ^ (q - 1)) / 2) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ q) (q * u ^ (q - 1)) t := by
      have h := ((hasDerivAt_id t).add_const 1).rpow_const (p := q) (Or.inl hu.ne')
      simpa [u, mul_comm, mul_assoc, mul_left_comm] using h
    have hb : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ q) (q * v ^ (q - 1)) t := by
      have h := ((hasDerivAt_id t).sub_const 1).rpow_const (p := q) (Or.inl hv.ne')
      simpa [v, mul_comm, mul_assoc, mul_left_comm] using h
    exact ((ha.add hb).div_const 2).congr_deriv (by ring)
  have hD : HasDerivAt Dfn ((q - 1) * (u ^ (q - 2) + v ^ (q - 2))) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ (q - 1)) ((q - 1) * u ^ (q - 2)) t := by
      have h := ((hasDerivAt_id t).add_const 1).rpow_const (p := q - 1) (Or.inl hu.ne')
      refine h.congr_deriv ?_
      change 1 * (q - 1) * (t + 1) ^ (q - 1 - 1) = (q - 1) * u ^ (q - 2)
      dsimp [u]; ring_nf
    have hb : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ (q - 1)) ((q - 1) * v ^ (q - 2)) t := by
      have h := ((hasDerivAt_id t).sub_const 1).rpow_const (p := q - 1) (Or.inl hv.ne')
      refine h.congr_deriv ?_
      change 1 * (q - 1) * (t - 1) ^ (q - 1 - 1) = (q - 1) * v ^ (q - 2)
      dsimp [v]; ring_nf
    exact (ha.add hb).congr_deriv (by ring)
  have hSpos : 0 < Sfn t := by dsimp [Sfn]; positivity
  have hSpow : HasDerivAt (fun s : ℝ ↦ Sfn s ^ (q⁻¹ - 1))
      ((q⁻¹ - 1) * Sfn t ^ (q⁻¹ - 2) * (q * (u ^ (q - 1) + v ^ (q - 1)) / 2)) t := by
    have hd := hS.rpow_const (p := q⁻¹ - 1) (Or.inl hSpos.ne')
    exact hd.congr_deriv (by ring_nf)
  have hprod := (hSpow.mul hD).div_const 2
  have hev : smoothFDeriv q =ᶠ[𝓝 t] fun s : ℝ ↦ Sfn s ^ (q⁻¹ - 1) * Dfn s / 2 := by
    filter_upwards [eventually_gt_nhds ht1] with s hs
    dsimp [smoothFDeriv, Sfn, Dfn]
    rw [add_comm 1 s, abs_of_neg (sub_neg.mpr hs), Real.sign_of_neg (sub_neg.mpr hs), neg_sub]
    ring
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [add_comm 1 t, abs_of_neg (sub_neg.mpr ht1), neg_sub]
  have hS_eq : Sfn t = (u ^ q + v ^ q) / 2 := rfl
  have hS_pow : Sfn t ^ (q⁻¹ - 1) = Sfn t * Sfn t ^ (q⁻¹ - 2) := by
    rw [← Real.rpow_one_add' hSpos.le hqinv_ne]
    congr 1; ring
  have hu_pow : u ^ q = u ^ 2 * u ^ (q - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hu]; congr 1; norm_num
  have hv_pow : v ^ q = v ^ 2 * v ^ (q - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hv]; congr 1; norm_num
  have hu_pow1 : u ^ (q - 1) = u * u ^ (q - 2) := by
    rw [← Real.rpow_one_add' hu.le (by linarith : 1 + (q - 2) ≠ 0)]; congr 1; ring
  have hv_pow1 : v ^ (q - 1) = v * v ^ (q - 2) := by
    rw [← Real.rpow_one_add' hv.le (by linarith : 1 + (q - 2) ≠ 0)]; congr 1; ring
  have huv_eq : (t ^ 2 - 1) ^ (q - 2) = u ^ (q - 2) * v ^ (q - 2) := by
    rw [← Real.mul_rpow hu.le hv.le]
    congr 1; dsimp [u, v]; ring
  have halg : (u ^ q + v ^ q) * (u ^ (q - 2) + v ^ (q - 2)) - (u ^ (q - 1) + v ^ (q - 1)) ^ 2 =
      4 * (u ^ (q - 2) * v ^ (q - 2)) := by
    rw [hu_pow, hv_pow, hu_pow1, hv_pow1]
    have huv4 : (u - v) ^ 2 = 4 := by dsimp [u, v]; ring
    linear_combination u ^ (q - 2) * v ^ (q - 2) * huv4
  have hD_eq : Dfn t = u ^ (q - 1) + v ^ (q - 1) := rfl
  rw [hD_eq, hS_pow, hS_eq, huv_eq]
  have hq_inv : (q⁻¹ - 1) * q = -(q - 1) := by field_simp [hq0]; ring
  calc ((q⁻¹ - 1) * ((u ^ q + v ^ q) / 2) ^ (q⁻¹ - 2) * (q * (u ^ (q - 1) + v ^ (q - 1)) / 2) *
          (u ^ (q - 1) + v ^ (q - 1)) +
          (u ^ q + v ^ q) / 2 * ((u ^ q + v ^ q) / 2) ^ (q⁻¹ - 2) *
            ((q - 1) * (u ^ (q - 2) + v ^ (q - 2)))) / 2
      = (q - 1) / 4 * (((u ^ q + v ^ q) * (u ^ (q - 2) + v ^ (q - 2)) -
          (u ^ (q - 1) + v ^ (q - 1)) ^ 2) * ((u ^ q + v ^ q) / 2) ^ (q⁻¹ - 2)) := by
        have : (q⁻¹ - 1) * q = -(q - 1) := hq_inv
        linear_combination (u ^ (q - 1) + v ^ (q - 1)) ^ 2 *
          ((u ^ q + v ^ q) / 2) ^ (q⁻¹ - 2) / 4 * this
    _ = (q - 1) * (u ^ (q - 2) * v ^ (q - 2)) * ((u ^ q + v ^ q) / 2) ^ (q⁻¹ - 2) := by
        rw [halg]; ring

private lemma mono_slope_Icc {q : ℝ} (hq : 2 ≤ q) :
    MonotoneOn (fun s : ℝ ↦ (q - 1) * s - smoothFDeriv q s) (Icc 0 1) := by
  have hq1 : 1 < q := by linarith
  have hcontD : ContinuousOn (fun s : ℝ ↦ (q - 1) * s - smoothFDeriv q s) (Icc 0 1) :=
    ((continuous_const.mul continuous_id).continuousOn).sub
      ((smoothFDeriv_continuousOn hq1).mono Icc_subset_Ici_self)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcontD (f' := fun s ↦
    (q - 1) - (q - 1) * (1 - s ^ 2) ^ (q - 2) *
      (((1 + s) ^ q + |1 - s| ^ q) / 2) ^ (q⁻¹ - 2)) ?_ ?_
  · intro s hs
    rw [interior_Icc] at hs
    have hlin : HasDerivAt (fun r : ℝ ↦ (q - 1) * r) (q - 1) s := by
      simpa using (hasDerivAt_id s).const_mul (q - 1)
    exact (hlin.sub (hasDerivAt_smoothFDeriv_Ioo hq hs.1 hs.2)).hasDerivWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have h1 : (1 - s ^ 2) ^ (q - 2) ≤ 1 :=
      Real.rpow_le_one (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.1]) (by linarith)
    have hS1 : 1 ≤ ((1 + s) ^ q + |1 - s| ^ q) / 2 := smoothS_ge_one hq1.le hs.1.le hs.2.le
    have h2 : (((1 + s) ^ q + |1 - s| ^ q) / 2) ^ (q⁻¹ - 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hS1 (by
        have : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1.le
        linarith)
    have hprod : (1 - s ^ 2) ^ (q - 2) * (((1 + s) ^ q + |1 - s| ^ q) / 2) ^ (q⁻¹ - 2) ≤ 1 :=
      calc (1 - s ^ 2) ^ (q - 2) * (((1 + s) ^ q + |1 - s| ^ q) / 2) ^ (q⁻¹ - 2)
          ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    nlinarith [show 0 ≤ q - 1 by linarith]

private lemma smoothF_le_quad_Icc {q t : ℝ} (hq : 2 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    smoothF q t ≤ 1 + ((q - 1) / 2) * t ^ 2 := by
  have hq1 : 1 < q := by linarith
  have hmonoD := mono_slope_Icc hq
  have hD_nn : ∀ s ∈ Icc (0 : ℝ) 1, smoothFDeriv q s ≤ (q - 1) * s := by
    intro s hs
    have h0 := hmonoD ⟨le_rfl, zero_le_one⟩ hs hs.1
    have hf0 : smoothFDeriv q 0 = 0 := by simp [smoothFDeriv]
    change (q - 1) * 0 - smoothFDeriv q 0 ≤ (q - 1) * s - smoothFDeriv q s at h0
    rw [mul_zero, hf0, sub_zero] at h0
    linarith
  have hcontG : ContinuousOn (fun s : ℝ ↦ 1 + (q - 1) / 2 * s ^ 2 - smoothF q s) (Icc 0 1) :=
    ((continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn).sub
      (continuous_smoothF hq1).continuousOn
  have hmonoG : MonotoneOn (fun s : ℝ ↦ 1 + (q - 1) / 2 * s ^ 2 - smoothF q s) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcontG
      (f' := fun s ↦ (q - 1) * s - smoothFDeriv q s) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hq' : HasDerivAt (fun r : ℝ ↦ 1 + (q - 1) / 2 * r ^ 2) ((q - 1) * s) s := by
        have hd := ((hasDerivAt_pow 2 s).const_mul ((q - 1) / 2)).const_add 1
        exact hd.congr_deriv (by ring)
      exact (hq'.sub (hasDerivAt_smoothF hq1 hs.1.le)).hasDerivWithinAt
    · intro s hs
      have hsub : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
      linarith [hD_nn s hsub]
  have h0le := hmonoG ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  have hf0 : smoothF q 0 = 1 := by simp [smoothF]
  change 1 + (q - 1) / 2 * 0 ^ 2 - smoothF q 0 ≤ 1 + (q - 1) / 2 * t ^ 2 - smoothF q t at h0le
  rw [hf0] at h0le
  linarith

private lemma smoothF_le_quad_of_le_three {q t : ℝ} (hq2 : 2 ≤ q) (hq3 : q ≤ 3) (ht0 : 0 ≤ t) :
    smoothF q t ≤ 1 + ((q - 1) / 2) * t ^ 2 := by
  rcases le_total t 1 with ht1 | ht1
  · exact smoothF_le_quad_Icc hq2 ht0 ht1
  · have hq1 : 1 < q := by linarith
    have hcontD : ContinuousOn (fun s : ℝ ↦ (q - 1) * s - smoothFDeriv q s) (Ici 0) :=
      ((continuous_const.mul continuous_id).continuousOn).sub (smoothFDeriv_continuousOn hq1)
    have hmonoD1 := mono_slope_Icc hq2
    have hmonoD2 : MonotoneOn (fun s : ℝ ↦ (q - 1) * s - smoothFDeriv q s) (Ici 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
        (hcontD.mono (Ici_subset_Ici.mpr zero_le_one)) (f' := fun s ↦
          (q - 1) - (q - 1) * (s ^ 2 - 1) ^ (q - 2) *
            (((1 + s) ^ q + |1 - s| ^ q) / 2) ^ (q⁻¹ - 2)) ?_ ?_
      · intro s hs
        rw [interior_Ici] at hs
        have hlin : HasDerivAt (fun r : ℝ ↦ (q - 1) * r) (q - 1) s := by
          simpa using (hasDerivAt_id s).const_mul (q - 1)
        exact (hlin.sub (hasDerivAt_smoothFDeriv_Ioi hq2 hs)).hasDerivWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        have hs1 : (1 : ℝ) < s := hs
        set S := ((1 + s) ^ q + |1 - s| ^ q) / 2
        have hS_ge_jensen : (1 + s ^ 2) ^ (q / 2) ≤ S := by
          have hconv := (convexOn_rpow (by linarith : 1 ≤ q / 2)).2
            (mem_Ici.mpr (sq_nonneg (1 + s))) (mem_Ici.mpr (sq_nonneg (1 - s)))
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          have h1s : 0 ≤ 1 + s := by linarith
          have hpow1 : ((1 + s) ^ 2) ^ (q / 2) = (1 + s) ^ q := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h1s]
            congr 1; push_cast; ring
          have hpow2 : ((1 - s) ^ 2) ^ (q / 2) = |1 - s| ^ q := by
            rw [← sq_abs (1 - s), ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
            congr 1; push_cast; ring
          change (1 / 2 * (1 + s) ^ 2 + 1 / 2 * (1 - s) ^ 2) ^ (q / 2) ≤
              1 / 2 * ((1 + s) ^ 2) ^ (q / 2) + 1 / 2 * ((1 - s) ^ 2) ^ (q / 2) at hconv
          have havg' : 1 / 2 * (1 + s) ^ 2 + 1 / 2 * (1 - s) ^ 2 = 1 + s ^ 2 := by ring
          rw [havg', hpow1, hpow2] at hconv
          calc (1 + s ^ 2) ^ (q / 2)
              ≤ 1 / 2 * (1 + s) ^ q + 1 / 2 * |1 - s| ^ q := hconv
            _ = S := by dsimp [S]; ring
        have h1s2 : 1 ≤ 1 + s ^ 2 := by linarith [sq_nonneg s]
        have hS_ge_1s2 : 1 + s ^ 2 ≤ S :=
          ((Real.rpow_le_rpow_of_exponent_le h1s2 (by linarith : 1 ≤ q / 2)).trans'
            (by rw [Real.rpow_one])).trans hS_ge_jensen
        have hS_ge1 : 1 ≤ S := h1s2.trans hS_ge_1s2
        have hs2_gt : 0 ≤ s ^ 2 - 1 := by nlinarith
        have hts_le_S : s ^ 2 - 1 ≤ S := by linarith
        have hpow_le : (s ^ 2 - 1) ^ (q - 2) ≤ S ^ (q - 2) :=
          Real.rpow_le_rpow hs2_gt hts_le_S (by linarith)
        have hqinv : q⁻¹ ≤ 1 / 2 := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) two_pos]
          linarith
        have hexp_nonpos : (q - 2) + (q⁻¹ - 2) ≤ 0 := by linarith
        have hS_le1 : S ^ ((q - 2) + (q⁻¹ - 2)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hS_ge1 hexp_nonpos
        have hprod : (s ^ 2 - 1) ^ (q - 2) * S ^ (q⁻¹ - 2) ≤ 1 := by
          calc (s ^ 2 - 1) ^ (q - 2) * S ^ (q⁻¹ - 2)
              ≤ S ^ (q - 2) * S ^ (q⁻¹ - 2) := by gcongr
            _ = S ^ ((q - 2) + (q⁻¹ - 2)) := (Real.rpow_add (zero_lt_one.trans_le hS_ge1) _ _).symm
            _ ≤ 1 := hS_le1
        nlinarith [show 0 ≤ q - 1 by linarith]
    have hD_nn : ∀ s ∈ Ici (0 : ℝ), smoothFDeriv q s ≤ (q - 1) * s := by
      intro s hs
      have hf0 : smoothFDeriv q 0 = 0 := by simp [smoothFDeriv]
      have h01 : 0 ≤ (q - 1) * 1 - smoothFDeriv q 1 := by
        have h := hmonoD1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
        change (q - 1) * 0 - smoothFDeriv q 0 ≤ (q - 1) * 1 - smoothFDeriv q 1 at h
        rwa [mul_zero, hf0, sub_zero] at h
      rcases le_total s 1 with hs1 | hs1
      · have h := hmonoD1 ⟨le_rfl, zero_le_one⟩ ⟨hs, hs1⟩ hs
        change (q - 1) * 0 - smoothFDeriv q 0 ≤ (q - 1) * s - smoothFDeriv q s at h
        rw [mul_zero, hf0, sub_zero] at h
        linarith
      · have h := hmonoD2 le_rfl hs1 hs1
        change (q - 1) * 1 - smoothFDeriv q 1 ≤ (q - 1) * s - smoothFDeriv q s at h
        linarith
    have hcontG : ContinuousOn (fun s : ℝ ↦ 1 + (q - 1) / 2 * s ^ 2 - smoothF q s) (Ici 0) :=
      ((continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn).sub
        (continuous_smoothF hq1).continuousOn
    have hmonoG : MonotoneOn (fun s : ℝ ↦ 1 + (q - 1) / 2 * s ^ 2 - smoothF q s) (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcontG
        (f' := fun s ↦ (q - 1) * s - smoothFDeriv q s) ?_ ?_
      · intro s hs
        rw [interior_Ici] at hs
        have hq' : HasDerivAt (fun r : ℝ ↦ 1 + (q - 1) / 2 * r ^ 2) ((q - 1) * s) s := by
          have hd := ((hasDerivAt_pow 2 s).const_mul ((q - 1) / 2)).const_add 1
          exact hd.congr_deriv (by ring)
        exact (hq'.sub (hasDerivAt_smoothF hq1 hs.le)).hasDerivWithinAt
      · intro s hs
        have hsub : s ∈ Ici (0 : ℝ) := interior_subset hs
        linarith [hD_nn s hsub]
    have h0le := hmonoG le_rfl ht0 ht0
    have hf0 : smoothF q 0 = 1 := by simp [smoothF]
    change 1 + (q - 1) / 2 * 0 ^ 2 - smoothF q 0 ≤ 1 + (q - 1) / 2 * t ^ 2 - smoothF q t at h0le
    rw [hf0] at h0le
    linarith

end SmoothnessTwoLe

/-- **Quadratic upper bound on the modulus of smoothness for `2 ≤ p < ∞`.**
`ρ_{ℓ^p}(τ) ≤ ((p - 1) / 2) * τ ^ 2`. -/
theorem modulusOfSmoothness_le_of_two_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₂ : 2 ≤ p) (hp_top : p ≠ ∞) (τ : ℝ) :
    NormedSpace.modulusOfSmoothness (PiLp p (fun _ : ι ↦ ℝ)) τ ≤
      ((p.toReal - 1) / 2) * τ ^ 2 := by
  rw [← NormedSpace.modulusOfSmoothness_abs, ← sq_abs τ]
  set t := |τ|
  have ht : 0 ≤ t := abs_nonneg τ
  set q := p.toReal
  have hq₂ : 2 ≤ q := by simpa [q] using ENNReal.toReal_mono hp_top hp₂
  have hq₀ : 0 < q := by linarith
  by_cases hbig : 2 ≤ (q - 1) * t
  · have hlin : t ≤ ((q - 1) / 2) * t ^ 2 := by nlinarith
    exact (NormedSpace.modulusOfSmoothness_le_abs _ t).trans (by rwa [abs_of_nonneg ht])
  · push Not at hbig
    have hscalar : smoothF q t ≤ 1 + ((q - 1) / 2) * t ^ 2 := by
      rcases le_or_gt q 3 with hq3 | hq3
      · exact smoothF_le_quad_of_le_three hq₂ hq3 ht
      · have ht1 : t ≤ 1 := by
          have h2q : 2 * t ≤ (q - 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht
          nlinarith
        exact smoothF_le_quad_Icc hq₂ ht ht1
    rw [NormedSpace.modulusOfSmoothness_le_iff]
    refine ⟨mul_nonneg (by linarith) (sq_nonneg t), fun x y hx hy ↦ ?_⟩
    have hhanner := norm_add_rpow_add_norm_sub_rpow_le hp₂ hp_top x (t • y)
    have hny : ‖t • y‖ ≤ t := by
      rw [norm_smul, Real.norm_of_nonneg ht]
      exact mul_le_of_le_one_right ht hy
    have hmono1 :
        (‖x‖ + ‖t • y‖) ^ q + |‖x‖ - ‖t • y‖| ^ q ≤ (1 + ‖t • y‖) ^ q + |1 - ‖t • y‖| ^ q := by
      have hm := abs_add_rpow_add_abs_sub_rpow_mono_left (by linarith : 1 ≤ q) ‖t • y‖
        (norm_nonneg x) zero_le_one hx
      simpa only [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg (t • y)),
        abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖t • y‖),
        abs_of_nonneg (by positivity : 0 ≤ 1 + ‖t • y‖)] using hm
    have hmono2 : (1 + ‖t • y‖) ^ q + |1 - ‖t • y‖| ^ q ≤ (1 + t) ^ q + |1 - t| ^ q := by
      have hm := abs_add_rpow_add_abs_sub_rpow_mono_right (by linarith : 1 ≤ q) 1
        (norm_nonneg (t • y)) ht hny
      simpa only [abs_of_nonneg (by positivity : 0 ≤ 1 + ‖t • y‖),
        abs_of_nonneg (by positivity : 0 ≤ 1 + t)] using hm
    have hpow_le : ‖x + t • y‖ ^ q + ‖x - t • y‖ ^ q ≤ (1 + t) ^ q + |1 - t| ^ q :=
      hhanner.trans (hmono1.trans hmono2)
    have hmean : ((‖x + t • y‖ + ‖x - t • y‖) / 2) ^ q ≤
        (‖x + t • y‖ ^ q + ‖x - t • y‖ ^ q) / 2 := by
      have hconv := (convexOn_rpow (by linarith : 1 ≤ q)).2
        (mem_Ici.mpr (norm_nonneg (x + t • y))) (mem_Ici.mpr (norm_nonneg (x - t • y)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      change (1 / 2 * ‖x + t • y‖ + 1 / 2 * ‖x - t • y‖) ^ q ≤
          1 / 2 * ‖x + t • y‖ ^ q + 1 / 2 * ‖x - t • y‖ ^ q at hconv
      have hl : (‖x + t • y‖ + ‖x - t • y‖) / 2 = 1 / 2 * ‖x + t • y‖ + 1 / 2 * ‖x - t • y‖ := by
        ring
      have hr : (‖x + t • y‖ ^ q + ‖x - t • y‖ ^ q) / 2 =
          1 / 2 * ‖x + t • y‖ ^ q + 1 / 2 * ‖x - t • y‖ ^ q := by ring
      rw [hl, hr]
      exact hconv
    have hroot : (‖x + t • y‖ + ‖x - t • y‖) / 2 ≤ smoothF q t := by
      calc (‖x + t • y‖ + ‖x - t • y‖) / 2
          = (((‖x + t • y‖ + ‖x - t • y‖) / 2) ^ q) ^ q⁻¹ :=
            (Real.rpow_rpow_inv (by positivity) hq₀.ne').symm
        _ ≤ smoothF q t := Real.rpow_le_rpow (by positivity)
            (hmean.trans (div_le_div_of_nonneg_right hpow_le zero_le_two)) (by positivity)
    linarith

/-- **Quadratic lower bound on the modulus of convexity for `1 < p ≤ 2`.**
`((p - 1) / 8) * ε ^ 2 ≤ δ_{ℓ^p}(ε)` for `0 ≤ ε ≤ 2`, deduced from `2 ≤ q < ∞` via Lindenstrauss
duality. -/
theorem modulusOfConvexity_ge_of_le_two {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₂ : ε ≤ 2) :
    ((p.toReal - 1) / 8) * ε ^ 2 ≤ TauCeti.modulusOfConvexity (PiLp p (fun _ : ι ↦ ℝ)) ε := by
  have hp_top : p ≠ ∞ := (hp₂.trans_lt (by norm_num)).ne
  have hpR₁ : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp₁
  have hpR₂ : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp₂
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : Subsingleton (PiLp p (fun _ : ι ↦ ℝ)) := inferInstance
    rw [TauCeti.modulusOfConvexity_eq_one_of_subsingleton]
    nlinarith [sq_nonneg ε]
  · set q : ℝ≥0∞ := p.conjExponent
    have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
    have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp₁).ne
    have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    have hpqR : p.toReal.HolderConjugate q.toReal := hpq.toReal hpR₁
    have hq₂ : 2 ≤ q := by
      rw [← ENNReal.toReal_le_toReal (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hq_top]
      have hsub : (q.toReal - 1) * p.toReal = q.toReal := hpqR.symm.sub_one_mul_conj
      simp only [ENNReal.toReal_ofNat]
      nlinarith
    set τ : ℝ := (p.toReal - 1) * ε / 2
    have hτ : 0 ≤ τ := by positivity
    have hdual := modulusOfSmoothness_eq_sSup_holderConjugate (ι := ι) hpq.symm hτ
    have hmem : τ * ε / 2 - TauCeti.modulusOfConvexity (PiLp p (fun _ : ι ↦ ℝ)) ε ≤
        NormedSpace.modulusOfSmoothness (PiLp q (fun _ : ι ↦ ℝ)) τ := by
      rw [hdual]
      refine le_csSup ⟨|τ|, ?_⟩ ⟨ε, ⟨hε₀, hε₂⟩, rfl⟩
      rintro _ ⟨ε', ⟨hε'0, hε'2⟩, rfl⟩
      have hδ := TauCeti.modulusOfConvexity_nonneg (PiLp p (fun _ : ι ↦ ℝ)) ε'
      have hτ' : τ * ε' ≤ |τ| * 2 :=
        (mul_le_mul_of_nonneg_right (le_abs_self τ) hε'0).trans
          (mul_le_mul_of_nonneg_left hε'2 (abs_nonneg τ))
      linarith
    have hsmooth := modulusOfSmoothness_le_of_two_le (ι := ι) hq₂ hq_top τ
    have hq_id : (q.toReal - 1) / 2 * τ ^ 2 = ((p.toReal - 1) / 8) * ε ^ 2 := by
      have hconj : (q.toReal - 1) * p.toReal = q.toReal := hpqR.symm.sub_one_mul_conj
      have hsub : (q.toReal - 1) * (p.toReal - 1) = 1 := by linarith
      dsimp [τ]
      calc (q.toReal - 1) / 2 * ((p.toReal - 1) * ε / 2) ^ 2
          = ((q.toReal - 1) * (p.toReal - 1)) * (p.toReal - 1) / 8 * ε ^ 2 := by ring
        _ = ((p.toReal - 1) / 8) * ε ^ 2 := by rw [hsub]; ring
    have htau_id : τ * ε / 2 = ((p.toReal - 1) / 4) * ε ^ 2 := by
      dsimp [τ]; ring
    linarith

/-- **Uniform convexity of finite `ℓᵖ` for `1 < p < ∞`.** -/
theorem uniformConvexSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp_top : p ≠ ∞) :
    UniformConvexSpace (PiLp p (fun _ : ι ↦ ℝ)) := by
  rw [TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos]
  intro ε hε
  by_cases hε₂ : ε ≤ 2
  · rcases le_or_gt p 2 with hp₂ | hp₂
    · have hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp₁
      have hpos : 0 < ((p.toReal - 1) / 8) * ε ^ 2 := by positivity
      exact hpos.trans_le (modulusOfConvexity_ge_of_le_two hp₁ hp₂ hε.le hε₂)
    · have hpR : 0 < p.toReal := by
        have : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp₁
        linarith
      have hpos : 0 < ε ^ p.toReal / (p.toReal * 2 ^ p.toReal) := by positivity
      exact hpos.trans_le (modulusOfConvexity_ge_of_two_le hp₂.le hp_top hε.le hε₂)
  · push Not at hε₂
    rw [TauCeti.modulusOfConvexity_eq_one_of_two_lt _ hε₂]
    exact one_pos

/-- **Uniform smoothness of finite `ℓᵖ` for `1 < p < ∞`.** -/
theorem isUniformlySmooth {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsUniformlySmooth (PiLp p (fun _ : ι ↦ ℝ)) := by
  rw [NormedSpace.isUniformlySmooth_iff]
  intro η hη
  have hpR₁ : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp₁
  rcases le_or_gt p 2 with hp₂ | hp₂
  · set c := (η * p.toReal) ^ (p.toReal - 1)⁻¹
    refine ⟨min 1 c, lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _), fun τ hτ hτ_lt ↦ ?_⟩
    have hτc : τ ≤ c := hτ_lt.le.trans (min_le_right _ _)
    have hpow : τ ^ (p.toReal - 1) ≤ η * p.toReal := by
      calc τ ^ (p.toReal - 1) ≤ c ^ (p.toReal - 1) :=
            Real.rpow_le_rpow hτ.le hτc (by linarith)
        _ = η * p.toReal := Real.rpow_inv_rpow (by positivity) (by linarith)
    have hsplit : τ ^ p.toReal = τ ^ (p.toReal - 1) * τ := by
      rw [← Real.rpow_add_one hτ.ne' (p.toReal - 1), sub_add_cancel]
    have hbound := modulusOfSmoothness_le_of_le_two (ι := ι) hp₂ τ
    rw [abs_of_pos hτ, hsplit] at hbound
    calc NormedSpace.modulusOfSmoothness (PiLp p (fun _ : ι ↦ ℝ)) τ
        ≤ τ ^ (p.toReal - 1) * τ / p.toReal := hbound
      _ ≤ (η * p.toReal) * τ / p.toReal := by gcongr
      _ = η * τ := by field_simp [show p.toReal ≠ 0 by linarith]
  · set C := (p.toReal - 1) / 2
    have hC : 0 < C := by dsimp [C]; linarith
    refine ⟨η / C, div_pos hη hC, fun τ hτ hτ_lt ↦ ?_⟩
    have hbound := modulusOfSmoothness_le_of_two_le (ι := ι) hp₂.le hp_top τ
    have hCτ : C * τ ≤ η := (le_div_iff₀' hC).mp hτ_lt.le
    calc NormedSpace.modulusOfSmoothness (PiLp p (fun _ : ι ↦ ℝ)) τ
        ≤ C * τ ^ 2 := hbound
      _ = (C * τ) * τ := by ring
      _ ≤ η * τ := mul_le_mul_of_nonneg_right hCτ hτ.le

/-! ### Endpoint failure witnesses at `p = 1` and `p = ∞` -/

/-- When `[Nontrivial ι]`, `PiLp 1 (fun _ : ι ↦ ℝ)` is not uniformly convex. -/
theorem not_uniformConvexSpace_one [Nontrivial ι] :
    ¬ UniformConvexSpace (PiLp 1 (fun _ : ι ↦ ℝ)) := by
  classical
  intro huc
  obtain ⟨δ, hδ, hball⟩ := UniformConvexSpace.uniform_convex (E := PiLp 1 (fun _ : ι ↦ ℝ)) two_pos
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let x : PiLp 1 (fun _ : ι ↦ ℝ) := PiLp.single 1 i 1
  let y : PiLp 1 (fun _ : ι ↦ ℝ) := PiLp.single 1 j 1
  have hx : ‖x‖ = 1 := by simp [x]
  have hy : ‖y‖ = 1 := by simp [y]
  have hpm (s : ℝ) : ‖x + s • y‖ = 1 + |s| := by
    rw [PiLp.norm_eq_of_L1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, ‖(x + s • y) k‖ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [x, y, hki, hkj]
    rw [hrest, add_zero]
    simp [x, y, hij, hij.symm, Real.norm_eq_abs]
  have hsub : (2 : ℝ) ≤ ‖x - y‖ := by
    have heq : x - y = x + (-1 : ℝ) • y := by rw [neg_one_smul, sub_eq_add_neg]
    rw [heq, hpm (-1)]
    norm_num
  have hadd : ‖x + y‖ = 2 := by
    have h := hpm (1 : ℝ)
    rw [one_smul, abs_one] at h
    linarith
  have hle := hball hx hy hsub
  linarith

/-- When `[Nontrivial ι]`, `PiLp ∞ (fun _ : ι ↦ ℝ)` is not uniformly convex. -/
theorem not_uniformConvexSpace_top [Nontrivial ι] :
    ¬ UniformConvexSpace (PiLp ∞ (fun _ : ι ↦ ℝ)) := by
  classical
  intro huc
  obtain ⟨δ, hδ, hball⟩ := UniformConvexSpace.uniform_convex (E := PiLp ∞ (fun _ : ι ↦ ℝ)) two_pos
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let x : PiLp ∞ (fun _ : ι ↦ ℝ) := PiLp.single ∞ i 1 + PiLp.single ∞ j 1
  let y : PiLp ∞ (fun _ : ι ↦ ℝ) := PiLp.single ∞ i 1 - PiLp.single ∞ j 1
  have hx : ‖x‖ = 1 := by
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun k ↦ ?_) fun r hr ↦ ⟨i, ?_⟩
    · by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [x, hki, hkj, hij]
    · simp only [x, PiLp.add_apply, PiLp.single_apply, hij, ite_true, ite_false, add_zero,
        norm_one]
      exact hr
  have hy : ‖y‖ = 1 := by
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun k ↦ ?_) fun r hr ↦ ⟨i, ?_⟩
    · by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [y, hki, hkj, hij]
    · simp only [y, PiLp.sub_apply, PiLp.single_apply, hij, ite_true, ite_false, sub_zero,
        norm_one]
      exact hr
  have hadd : 2 ≤ ‖x + y‖ := by
    have h2 : (2 : ℝ) = ‖(x + y) i‖ := by
      simp [x, y]
      norm_num
    rw [h2]
    exact PiLp.norm_apply_le (x + y) i
  have hsub : 2 ≤ ‖x - y‖ := by
    have h2 : (2 : ℝ) = ‖(x - y) j‖ := by
      simp [x, y]
      norm_num
    rw [h2]
    exact PiLp.norm_apply_le (x - y) j
  have hle := hball hx hy hsub
  linarith

/-- When `[Nontrivial ι]`, `PiLp 1 (fun _ : ι ↦ ℝ)` is not uniformly smooth. -/
theorem not_isUniformlySmooth_one [Nontrivial ι] :
    ¬ NormedSpace.IsUniformlySmooth (PiLp 1 (fun _ : ι ↦ ℝ)) := by
  rw [isUniformlySmooth_iff_uniformConvexSpace_holderConjugate (ENNReal.HolderConjugate.one_top)]
  exact not_uniformConvexSpace_top

/-- When `[Nontrivial ι]`, `PiLp ∞ (fun _ : ι ↦ ℝ)` is not uniformly smooth. -/
theorem not_isUniformlySmooth_top [Nontrivial ι] :
    ¬ NormedSpace.IsUniformlySmooth (PiLp ∞ (fun _ : ι ↦ ℝ)) := by
  rw [isUniformlySmooth_iff_uniformConvexSpace_holderConjugate (ENNReal.HolderConjugate.top_one)]
  exact not_uniformConvexSpace_one

end Moduli

/-! ### Sharp norm-equivalence constants between `PiLp p` and `PiLp 2` -/

section NormEquiv

variable {ι : Type*} [Fintype ι]

/-- **Sharp `ℓ²`-vs-`ℓᵖ` upper bound.** For `1 ≤ p < ∞` and `x : PiLp p (fun _ : ι ↦ ℝ)`,
`‖WithLp.toLp 2 (WithLp.ofLp x)‖ ≤ (Fintype.card ι : ℝ) ^ max 0 (1 / 2 - 1 / p.toReal) * ‖x‖`. -/
theorem norm_two_le_mul_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (x : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖WithLp.toLp 2 (WithLp.ofLp x)‖ ≤
      (Fintype.card ι : ℝ) ^ max (0 : ℝ) (1 / 2 - 1 / p.toReal) * ‖x‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hx : x = 0 := Subsingleton.elim _ _
    subst hx; simp
  have hx_eq : WithLp.toLp 2 (WithLp.ofLp x) = PiLp.idCLM ℝ ι p 2 x :=
    (PiLp.idCLM_def ℝ ι p 2 x).symm
  rw [hx_eq]
  refine (PiLp.idCLM ℝ ι p 2).le_opNorm x |>.trans_eq ?_
  congr 1
  rcases le_or_gt p 2 with hp₂ | hp₂
  · rw [PiLp.norm_idCLM_of_le hp₂]
    have hp0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one
      (by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p))
    have hpR₂ : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp₂
    have hneg : 1 / 2 - 1 / p.toReal ≤ 0 := by
      have : 1 / 2 ≤ 1 / p.toReal := one_div_le_one_div_of_le hp0 hpR₂
      linarith
    rw [max_eq_left hneg, Real.rpow_zero]
  · rw [PiLp.norm_idCLM_of_lt hp₂]
    have hpR₂ : 2 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal (by norm_num) hp_top).mpr hp₂
    have hpos : 0 ≤ 1 / 2 - 1 / p.toReal := by
      have : 1 / p.toReal ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hpR₂.le
      linarith
    have hinv2 : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by norm_num
    have hinvp : (p⁻¹).toReal = 1 / p.toReal := by rw [ENNReal.toReal_inv, one_div]
    rw [hinv2, hinvp, max_eq_right hpos]

/-- **Sharp `ℓᵖ`-vs-`ℓ²` upper bound.** For `1 ≤ p < ∞` and `x : PiLp p (fun _ : ι ↦ ℝ)`,
`‖x‖ ≤ (Fintype.card ι : ℝ) ^ max 0 (1 / p.toReal - 1 / 2) * ‖WithLp.toLp 2 (WithLp.ofLp x)‖`. -/
theorem norm_le_mul_norm_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (x : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖x‖ ≤
      (Fintype.card ι : ℝ) ^ max (0 : ℝ) (1 / p.toReal - 1 / 2) *
        ‖WithLp.toLp 2 (WithLp.ofLp x)‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hx : x = 0 := Subsingleton.elim _ _
    subst hx; simp
  have hx_eq : x = PiLp.idCLM ℝ ι 2 p (WithLp.toLp 2 (WithLp.ofLp x)) :=
    (PiLp.idCLM_def ℝ ι 2 p (WithLp.toLp 2 (WithLp.ofLp x))).symm
  conv_lhs => rw [hx_eq]
  refine (PiLp.idCLM ℝ ι 2 p).le_opNorm (WithLp.toLp 2 (WithLp.ofLp x)) |>.trans_eq ?_
  congr 1
  rcases le_or_gt 2 p with hp₂ | hp₂
  · rw [PiLp.norm_idCLM_of_le hp₂]
    have hpR₂ : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp₂
    have hneg : 1 / p.toReal - 1 / 2 ≤ 0 := by
      have : 1 / p.toReal ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hpR₂
      linarith
    rw [max_eq_left hneg, Real.rpow_zero]
  · rw [PiLp.norm_idCLM_of_lt hp₂]
    have hp0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one
      (by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p))
    have hpR₂ : p.toReal < 2 := by
      simpa using (ENNReal.toReal_lt_toReal hp_top (by norm_num)).mpr hp₂
    have hpos : 0 ≤ 1 / p.toReal - 1 / 2 := by
      have : 1 / 2 ≤ 1 / p.toReal := one_div_le_one_div_of_le hp0 hpR₂.le
      linarith
    have hinv2 : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by norm_num
    have hinvp : (p⁻¹).toReal = 1 / p.toReal := by rw [ENNReal.toReal_inv, one_div]
    rw [hinv2, hinvp, max_eq_right hpos]

/-- **Sharpness of `PiLp.norm_two_le_mul_norm`.** On every nonempty finite index type `ι`, the
constant `(Fintype.card ι : ℝ) ^ max 0 (1 / 2 - 1 / p.toReal)` is attained by a nonzero vector. -/
theorem exists_norm_two_eq_mul_norm [Nonempty ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ∃ x : PiLp p (fun _ : ι ↦ ℝ), x ≠ 0 ∧
      ‖WithLp.toLp 2 (WithLp.ofLp x)‖ =
        (Fintype.card ι : ℝ) ^ max (0 : ℝ) (1 / 2 - 1 / p.toReal) * ‖x‖ := by
  classical
  have hp0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one
    (by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p))
  rcases le_or_gt p 2 with hp₂ | hp₂
  · let i₀ : ι := Classical.arbitrary ι
    refine ⟨PiLp.single (β := fun _ : ι ↦ ℝ) p i₀ 1, ?_, ?_⟩
    · intro h
      have := congrArg (fun u : PiLp p (fun _ : ι ↦ ℝ) ↦ u i₀) h
      simp at this
    · have hpR₂ : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp₂
      have hneg : 1 / 2 - 1 / p.toReal ≤ 0 := by
        have := one_div_le_one_div_of_le hp0 hpR₂
        linarith
      have h2 : WithLp.toLp 2 (WithLp.ofLp (PiLp.single (β := fun _ : ι ↦ ℝ) p i₀ 1)) =
          PiLp.single (β := fun _ : ι ↦ ℝ) 2 i₀ 1 := by
        ext j; simp
      rw [h2, PiLp.norm_single, PiLp.norm_single, max_eq_left hneg, Real.rpow_zero, one_mul]
  · refine ⟨WithLp.toLp p (fun _ ↦ 1), ?_, ?_⟩
    · intro h
      have := congrArg (fun u : PiLp p (fun _ : ι ↦ ℝ) ↦ u (Classical.arbitrary ι)) h
      simp at this
    · have hpR₂ : 2 < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal (by norm_num) hp_top).mpr hp₂
      have hpos : 0 ≤ 1 / 2 - 1 / p.toReal := by
        have := one_div_le_one_div_of_le two_pos hpR₂.le
        linarith
      have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
      have h2 : ‖WithLp.toLp 2 (WithLp.ofLp (WithLp.toLp p (fun _ : ι ↦ (1 : ℝ))))‖ =
          (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) := by
        rw [WithLp.ofLp_toLp, PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        simp [ENNReal.toReal_ofNat]
      have hp_norm : ‖WithLp.toLp p (fun _ : ι ↦ (1 : ℝ))‖ =
          (Fintype.card ι : ℝ) ^ (1 / p.toReal) := by
        rw [PiLp.norm_eq_sum hp0]
        simp
      rw [h2, hp_norm, max_eq_right hpos, ← Real.rpow_add hn]
      congr 1; ring

/-- **Sharpness of `PiLp.norm_le_mul_norm_two`.** On every nonempty finite index type `ι`, the
constant `(Fintype.card ι : ℝ) ^ max 0 (1 / p.toReal - 1 / 2)` is attained by a nonzero vector. -/
theorem exists_norm_eq_mul_norm_two [Nonempty ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ∃ x : PiLp p (fun _ : ι ↦ ℝ), x ≠ 0 ∧
      ‖x‖ =
        (Fintype.card ι : ℝ) ^ max (0 : ℝ) (1 / p.toReal - 1 / 2) *
          ‖WithLp.toLp 2 (WithLp.ofLp x)‖ := by
  classical
  have hp0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one
    (by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p))
  rcases le_or_gt 2 p with hp₂ | hp₂
  · let i₀ : ι := Classical.arbitrary ι
    refine ⟨PiLp.single (β := fun _ : ι ↦ ℝ) p i₀ 1, ?_, ?_⟩
    · intro h
      have := congrArg (fun u : PiLp p (fun _ : ι ↦ ℝ) ↦ u i₀) h
      simp at this
    · have hpR₂ : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp₂
      have hneg : 1 / p.toReal - 1 / 2 ≤ 0 := by
        have := one_div_le_one_div_of_le two_pos hpR₂
        linarith
      have h2 : WithLp.toLp 2 (WithLp.ofLp (PiLp.single (β := fun _ : ι ↦ ℝ) p i₀ 1)) =
          PiLp.single (β := fun _ : ι ↦ ℝ) 2 i₀ 1 := by
        ext j; simp
      rw [h2, PiLp.norm_single, PiLp.norm_single, max_eq_left hneg, Real.rpow_zero, one_mul]
  · refine ⟨WithLp.toLp p (fun _ ↦ 1), ?_, ?_⟩
    · intro h
      have := congrArg (fun u : PiLp p (fun _ : ι ↦ ℝ) ↦ u (Classical.arbitrary ι)) h
      simp at this
    · have hpR₂ : p.toReal < 2 := by
        simpa using (ENNReal.toReal_lt_toReal hp_top (by norm_num)).mpr hp₂
      have hpos : 0 ≤ 1 / p.toReal - 1 / 2 := by
        have := one_div_le_one_div_of_le hp0 hpR₂.le
        linarith
      have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
      have h2 : ‖WithLp.toLp 2 (WithLp.ofLp (WithLp.toLp p (fun _ : ι ↦ (1 : ℝ))))‖ =
          (Fintype.card ι : ℝ) ^ (1 / 2 : ℝ) := by
        rw [WithLp.ofLp_toLp, PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        simp [ENNReal.toReal_ofNat]
      have hp_norm : ‖WithLp.toLp p (fun _ : ι ↦ (1 : ℝ))‖ =
          (Fintype.card ι : ℝ) ^ (1 / p.toReal) := by
        rw [PiLp.norm_eq_sum hp0]
        simp
      rw [h2, hp_norm, max_eq_right hpos, ← Real.rpow_add hn]
      congr 1; ring

end NormEquiv

end PiLp
