/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.HeckeTrace
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.NewtonPolygon.Slopes
public import TauCeti.NumberTheory.Padics.ExpLog

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Sequence.Basic

/-!
# Bergdall–Pollack Ghost Series, Companion Weight Duality, and Gouvêa Slope Distributions

This module develops the combinatorial, `p`-adic analytic, and measure-theoretic foundations of
Bergdall–Pollack–Liu–Truong–Xiao–Zhao ghost series for overconvergent modular forms, together with
the canonical Gouvêa–Mazur and Gouvêa slope-distribution conjectures:

1. **Normalized `p`-adic real valuation and weight points**
   (`ModularForm.GhostSeries.padicNormAddVal`, `ModularForm.GhostSeries.weightPoint`,
   `ModularForm.GhostSeries.norm_weightPoint_sub_eq`):
   constructs the base-`p` additive valuation `AddValuation K (WithTop ℝ)` on any ultrametric normed
   field `K` (`v(p) = 1` on `ℚ_[p]`-algebras), defines the classical weight point
   `w_k = exp(p(k - 2)) - 1 ∈ ℤ_[p]`, and proves the exact `p`-adic distance identity
   `‖w_k - w_{k'}‖ = p⁻¹ * ‖k - k'‖` and injectivity for odd primes `p ≠ 2`.
2. **Serre-weight rank recipes and ghost series** (`ModularForm.GhostSeries.iwahoriClassicalRank`,
   `ModularForm.GhostSeries.unramifiedClassicalRank`, `ModularForm.GhostSeries.newClassicalRank`,
   `ModularForm.GhostSeries.ghostExp`, `ModularForm.GhostSeries.ghostCoeffPoly`,
   `ModularForm.GhostSeries.ghostSeries`): proves the closed-form Iwahori rank identity
   `2 k_• + 2 - 2 δ_ε` on weight progressions, uniform finite support of ghost multiplicities,
   monicity and boundary-halo norm formulas `‖g_n(w_⋆)‖ = ‖w_⋆‖^(deg g_n)` for `p⁻¹ < ‖w_⋆‖`, and
   classical-weight vanishing sharpness.
3. **Companion Serre-weight ghost-series identity** (`ModularForm.GhostSeries.companionWeightParam`,
   `ModularForm.GhostSeries.companionCharShift`,
   `ModularForm.GhostSeries.ghostSeries_eq_companion_of_ne`,
   `ModularForm.GhostSeries.ghostSeries_zero_eq_one_add_X_mul_companion`): proves unconditionally
   that for `p ≥ 5`, `1 ≤ a ≤ p - 4`, and `(a', s') = (p - 3 - a, {a + s + 1})`, the ghost series
   coincide for `s ∉ {0, p - 2 - a}` and satisfy `G_σ = 1 + X * G_{σ'}` at `s = 0` (and
   symmetrically at `s = p - 2 - a`).
4. **Polygon stretching, Gouvêa limiting measure, and open conjectures**
   (`ModularForm.GhostSeries.stretchPolygon`, `ModularForm.GhostSeries.gouveaLimitMeasure`,
   `ModularForm.GhostSeries.GouveaMazurConjecture`,
   `ModularForm.GhostSeries.GouveaSlopeDistributionConjecture`): proves unit-slope multiplicity
   scaling under `m`-fold polygon stretching, probability normalization and `x ↦ 1 - x` reflection
   symmetry of Gouvêa's limiting measure, uniqueness of classical `U_p`-slope multisets on
   `S_k(Γ_0(Np))`, and states the canonical open Gouvêa–Mazur and Gouvêa distribution conjectures.

## Main declarations

* `ModularForm.GhostSeries.padicNormAddVal`, `ModularForm.GhostSeries.norm_eq_rpow_padicNormAddVal`,
  `ModularForm.GhostSeries.padicNormAddVal_pow_untop₀`,
  `ModularForm.GhostSeries.weightPoint`, `ModularForm.GhostSeries.norm_weightPoint_sub_eq`,
  `ModularForm.GhostSeries.weightPoint_injective`.
* `ModularForm.GhostSeries.modSubOne`, `ModularForm.GhostSeries.ghostBaseWeight`,
  `ModularForm.GhostSeries.ghostWeight`, `ModularForm.GhostSeries.iwahoriClassicalRank`,
  `ModularForm.GhostSeries.unramifiedClassicalRank`, `ModularForm.GhostSeries.newClassicalRank`,
  `ModularForm.GhostSeries.iwahoriClassicalRank_at_ghostWeight`.
* `ModularForm.GhostSeries.ghostExp`, `ModularForm.GhostSeries.ghostCoeffPoly`,
  `ModularForm.GhostSeries.ghostSeries`, `ModularForm.GhostSeries.ghostNewtonPolygon`,
  `ModularForm.GhostSeries.ghostClassicalSlope`,
  `ModularForm.GhostSeries.norm_eval₂_ghostCoeffPoly_halo`,
  `ModularForm.GhostSeries.eval₂_ghostCoeffPoly_eq_zero_of_pos_exp`.
* `ModularForm.GhostSeries.companionWeightParam`, `ModularForm.GhostSeries.companionCharShift`,
  `ModularForm.GhostSeries.ghostSeries_eq_companion_of_ne`,
  `ModularForm.GhostSeries.ghostSeries_zero_eq_one_add_X_mul_companion`,
  `ModularForm.GhostSeries.ghostSeries_companion_eq_one_add_X_mul_of_sub`,
  `ModularForm.GhostSeries.ghostCoeffPoly_seven_two_zero_one`.
* `ModularForm.GhostSeries.stretchPolygon`, `ModularForm.GhostSeries.unitSlope_stretchPolygon`,
  `ModularForm.GhostSeries.gouveaLimitMeasure`,
  `ModularForm.GhostSeries.isProbabilityMeasure_gouveaLimitMeasure`,
  `ModularForm.GhostSeries.HasClassicalUpSlopeMultiset`,
  `ModularForm.GhostSeries.GouveaMazurConjecture`,
  `ModularForm.GhostSeries.GouveaSlopeDistributionConjecture`.

## Implementation notes

In published proofs of the companion Serre-weight identity at `s = 0`, the intermediate shift
relation between ghost multiplicities is `m_{n+1}^{(ε)}(k) = m_n^{(ε)'}(k)` for `n ≥ 1` with
`m_1^{(ε)}(k) = 0` (rather than `m_n = m_{n+1}'`), which yields the stated formal power series
identity `G_σ^{(1 × ω^a)}(w, t) = 1 + t G_{σ'}^{(1 × ω^a)}(w, t)`.
-/

public section

open Filter MeasureTheory Polynomial Topology
open scoped ENNReal

namespace ModularForm.GhostSeries

/-! ### 1. Normalized `p`-adic real valuation and classical weight points -/

section PadicValuationAndWeights

/-- Normalized base-`p` additive real valuation `v_p : K → WithTop ℝ` on an ultrametric normed
field `K`, sending `0 ↦ ⊤` and `x ≠ 0 ↦ -log ‖x‖ / log p`. -/
noncomputable def padicNormAddVal (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    [IsUltrametricDist K] : AddValuation K (WithTop ℝ) :=
  AddValuation.of
    (fun x : K ↦
      @ite (WithTop ℝ) (x = 0) (Classical.propDecidable _) ⊤
        ((-Real.log ‖x‖ / Real.log (p : ℝ)) : ℝ))
    (by simp)
    (by simp)
    (fun x y ↦ by
      classical
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
      by_cases hx : x = 0
      · subst hx; simp
      · by_cases hy : y = 0
        · subst hy; simp
        · by_cases hxy : x + y = 0
          · simp [hxy]
          · simp only [hx, hy, hxy, ↓reduceIte, ← WithTop.coe_min, WithTop.coe_le_coe]
            have hxy_pos : 0 < ‖x + y‖ := norm_pos_iff.mpr hxy
            have hmax_le : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y
            have hlog_le : Real.log ‖x + y‖ ≤ Real.log (max ‖x‖ ‖y‖) :=
              Real.log_le_log hxy_pos hmax_le
            rcases le_total ‖x‖ ‖y‖ with hle | hle
            · rw [max_eq_right hle] at hlog_le
              refine le_trans (min_le_right _ _) ?_
              exact div_le_div_of_nonneg_right (neg_le_neg hlog_le) hlogp.le
            · rw [max_eq_left hle] at hlog_le
              refine le_trans (min_le_left _ _) ?_
              exact div_le_div_of_nonneg_right (neg_le_neg hlog_le) hlogp.le)
    (fun x y ↦ by
      classical
      by_cases hx : x = 0
      · subst hx; simp
      · by_cases hy : y = 0
        · subst hy; simp
        · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
          simp only [hx, hy, hxy, ↓reduceIte, ← WithTop.coe_add, WithTop.coe_eq_coe, norm_mul,
            Real.log_mul (norm_pos_iff.mpr hx).ne' (norm_pos_iff.mpr hy).ne']
          ring)

@[simp]
theorem padicNormAddVal_apply_of_ne_zero {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] {x : K} (hx : x ≠ 0) :
    padicNormAddVal p K x = ((-Real.log ‖x‖ / Real.log (p : ℝ)) : ℝ) := by
  classical
  simp [padicNormAddVal, hx]

/-- Exponential recovery `‖x‖ = p ^ (-(padicNormAddVal p K x).untop₀)` for `x ≠ 0`. -/
theorem norm_eq_rpow_padicNormAddVal {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] {x : K} (hx : x ≠ 0) :
    ‖x‖ = (p : ℝ) ^ (-(padicNormAddVal p K x).untop₀) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp1
  have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp1).ne'
  rw [padicNormAddVal_apply_of_ne_zero hx, WithTop.untop₀_coe, Real.rpow_def_of_pos hp0]
  have hmul : Real.log (p : ℝ) * -(-Real.log ‖x‖ / Real.log (p : ℝ)) = Real.log ‖x‖ := by
    field_simp [hlogp]
  rw [hmul, Real.exp_log (norm_pos_iff.mpr hx)]

/-- Additive `p`-adic valuation of a power `x ^ e` for `x ≠ 0`. -/
theorem padicNormAddVal_pow_untop₀ {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] {x : K} (hx : x ≠ 0) (e : ℕ) :
    (padicNormAddVal p K (x ^ e)).untop₀ = (e : ℝ) * (padicNormAddVal p K x).untop₀ := by
  rw [padicNormAddVal_apply_of_ne_zero (pow_ne_zero e hx), padicNormAddVal_apply_of_ne_zero hx,
    WithTop.untop₀_coe, WithTop.untop₀_coe, norm_pow, Real.log_pow]
  ring

private def weightExpDepth (p : ℕ) : ℕ :=
  if p = 2 then 2 else 1

private lemma one_lt_sub_one_mul_weightExpDepth {p : ℕ} [hp : Fact p.Prime] :
    1 < (p - 1) * weightExpDepth p := by
  have hp2 := hp.out.two_le
  unfold weightExpDepth
  split_ifs with h <;> omega

private lemma norm_prime_mul_int_le_inv {p : ℕ} [Fact p.Prime] (m : ℤ) :
    ‖(p : ℚ_[p]) * (m : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
  rw [zpow_neg_one, norm_mul, Padic.norm_p]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (Padic.norm_int_le_one m)

private lemma norm_padic_exp_eq_one {p : ℕ} [hp : Fact p.Prime] {i : ℕ} (hi : 1 < (p - 1) * i)
    {x : ℚ_[p]} (hx : ‖x‖ ≤ (p : ℝ) ^ (-(i : ℤ))) : ‖NormedSpace.exp x‖ = 1 := by
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  have hlt : (p : ℝ) ^ (-(i : ℤ)) < 1 :=
    zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by simpa using Nat.pos_of_ne_zero hi0)
  have hsub : ‖NormedSpace.exp x - 1‖ < ‖(1 : ℚ_[p])‖ := by
    rw [Padic.norm_exp_sub_one hi hx, norm_one]
    exact hx.trans_lt hlt
  have hadd : NormedSpace.exp x = (NormedSpace.exp x - 1) + 1 := by ring
  rw [hadd, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hsub.ne, max_eq_right hsub.le,
    norm_one]

private lemma padic_exp_add {p : ℕ} [Fact p.Prime] {i : ℕ} (hi : 1 < (p - 1) * i)
    {x y : ℚ_[p]} (hx : ‖x‖ ≤ (p : ℝ) ^ (-(i : ℤ))) (hy : ‖y‖ ≤ (p : ℝ) ^ (-(i : ℤ))) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y := by
  have hu : ‖NormedSpace.exp x - 1‖ ≤ (p : ℝ) ^ (-(i : ℤ)) := by
    rwa [Padic.norm_exp_sub_one hi hx]
  have hv : ‖NormedSpace.exp y - 1‖ ≤ (p : ℝ) ^ (-(i : ℤ)) := by
    rwa [Padic.norm_exp_sub_one hi hy]
  have huv : ‖NormedSpace.exp x * NormedSpace.exp y - 1‖ ≤ (p : ℝ) ^ (-(i : ℤ)) := by
    have hrew : NormedSpace.exp x * NormedSpace.exp y - 1 =
        (NormedSpace.exp x - 1) * NormedSpace.exp y + (NormedSpace.exp y - 1) := by ring
    rw [hrew]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hv)
    rw [norm_mul, norm_padic_exp_eq_one hi hy, mul_one]
    exact hu
  have hlog : NormedSpace.log (NormedSpace.exp x * NormedSpace.exp y) = x + y := by
    rw [Padic.log_mul hi hu hv, Padic.log_exp hi hx, Padic.log_exp hi hy]
  rw [← hlog, Padic.exp_log hi huv]

private noncomputable def weightPointVal (p : ℕ) [Fact p.Prime] (k : ℤ) : ℚ_[p] :=
  @ite ℚ_[p] (‖(p : ℚ_[p]) * ((k - 2 : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(weightExpDepth p : ℤ)))
    (Classical.propDecidable _)
    (NormedSpace.exp ((p : ℚ_[p]) * ((k - 2 : ℤ) : ℚ_[p])) - 1) 0

private lemma norm_weightPointVal_le_one (p : ℕ) [hp : Fact p.Prime] (k : ℤ) :
    ‖weightPointVal p k‖ ≤ 1 := by
  unfold weightPointVal
  split_ifs with h
  · rw [Padic.norm_exp_sub_one one_lt_sub_one_mul_weightExpDepth h]
    exact h.trans (zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_lt.le) (by simp))
  · simp

/-- Classical `p`-adic weight point `w_k = exp(p(k - 2)) - 1 ∈ ℤ_[p]` (for `p ≠ 2`, and guarded on
the convergence disc of `NormedSpace.exp` in general). -/
noncomputable def weightPoint (p : ℕ) [Fact p.Prime] (k : ℤ) : ℤ_[p] :=
  ⟨weightPointVal p k, norm_weightPointVal_le_one p k⟩

/-- For `p ≠ 2`, `(weightPoint p k : ℚ_[p]) = NormedSpace.exp (p * (k - 2)) - 1`. -/
theorem coe_weightPoint_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℤ) :
    ((weightPoint p k : ℤ_[p]) : ℚ_[p]) =
      NormedSpace.exp ((p : ℚ_[p]) * ((k - 2 : ℤ) : ℚ_[p])) - 1 := by
  have hd : weightExpDepth p = 1 := by simp [weightExpDepth, hp2]
  have h : ‖(p : ℚ_[p]) * ((k - 2 : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(weightExpDepth p : ℤ)) := by
    rw [hd]
    exact norm_prime_mul_int_le_inv (k - 2)
  change weightPointVal p k = _
  unfold weightPointVal
  split_ifs
  rfl

@[simp]
theorem weightPoint_two (p : ℕ) [Fact p.Prime] : weightPoint p 2 = 0 := by
  ext
  change weightPointVal p 2 = 0
  unfold weightPointVal
  split_ifs <;> simp

/-- Every classical weight point `w_k` has `p`-adic norm at most `p⁻¹` when `p ≠ 2`. -/
theorem norm_weightPoint_le {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (k : ℤ) :
    ‖((weightPoint p k : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have h1 : 1 < (p - 1) * 1 := by have := hp.out.two_le; omega
  have h := norm_prime_mul_int_le_inv (p := p) (k - 2)
  rw [coe_weightPoint_of_ne_two hp2 k, Padic.norm_exp_sub_one h1 h, norm_mul, Padic.norm_p]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (Padic.norm_int_le_one (k - 2))

/-- Exact `p`-adic distance between weight points:
`‖w_k - w_{k'}‖ = p⁻¹ * ‖(k - k' : ℤ)‖` for `p ≠ 2`. -/
theorem norm_weightPoint_sub_eq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (k k' : ℤ) :
    ‖((weightPoint p k : ℤ_[p]) : ℚ_[p]) - ((weightPoint p k' : ℤ_[p]) : ℚ_[p])‖ =
      (p : ℝ)⁻¹ * ‖((k - k' : ℤ) : ℚ_[p])‖ := by
  have h1 : 1 < (p - 1) * 1 := by have := hp.out.two_le; omega
  have hk' := norm_prime_mul_int_le_inv (p := p) (k' - 2)
  have hdiff := norm_prime_mul_int_le_inv (p := p) (k - k')
  rw [coe_weightPoint_of_ne_two hp2 k, coe_weightPoint_of_ne_two hp2 k']
  have hsplit : (p : ℚ_[p]) * ((k - 2 : ℤ) : ℚ_[p]) =
      (p : ℚ_[p]) * ((k' - 2 : ℤ) : ℚ_[p]) + (p : ℚ_[p]) * ((k - k' : ℤ) : ℚ_[p]) := by
    push_cast
    ring
  have hsub : (NormedSpace.exp ((p : ℚ_[p]) * ((k - 2 : ℤ) : ℚ_[p])) - 1) -
      (NormedSpace.exp ((p : ℚ_[p]) * ((k' - 2 : ℤ) : ℚ_[p])) - 1) =
      NormedSpace.exp ((p : ℚ_[p]) * ((k' - 2 : ℤ) : ℚ_[p])) *
        (NormedSpace.exp ((p : ℚ_[p]) * ((k - k' : ℤ) : ℚ_[p])) - 1) := by
    rw [hsplit, padic_exp_add h1 hk' hdiff]
    ring
  rw [hsub, norm_mul, norm_padic_exp_eq_one h1 hk', one_mul, Padic.norm_exp_sub_one h1 hdiff,
    norm_mul, Padic.norm_p]

/-- For odd primes `p ≠ 2`, `k ↦ weightPoint p k` is injective on `ℤ`. -/
theorem weightPoint_injective {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Function.Injective (weightPoint p) := by
  intro k k' heq
  have h0 : ‖((weightPoint p k : ℤ_[p]) : ℚ_[p]) - ((weightPoint p k' : ℤ_[p]) : ℚ_[p])‖ = 0 := by
    rw [heq, sub_self, norm_zero]
  have hp_inv_ne : ((p : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [norm_weightPoint_sub_eq hp2 k k', mul_eq_zero] at h0
  have hk0 : ‖((k - k' : ℤ) : ℚ_[p])‖ = 0 := h0.resolve_left hp_inv_ne
  have hcast : ((k - k' : ℤ) : ℚ_[p]) = 0 := norm_eq_zero.mp hk0
  have hint : k - k' = 0 := Int.cast_eq_zero.mp hcast
  omega

end PadicValuationAndWeights

/-! ### 2. Classical rank recipes and Bergdall–Pollack ghost series -/

/-- Canonical representative `{m} ∈ {0, ..., p - 2}` of `m : ℤ` modulo `p - 1`. -/
def modSubOne (p : ℕ) (m : ℤ) : ℕ :=
  (m % ((p : ℤ) - 1)).toNat

theorem modSubOne_eq (p : ℕ) (m : ℤ) : modSubOne p m = (m % ((p : ℤ) - 1)).toNat := by
  rfl

theorem modSubOne_lt {p : ℕ} (hp : 2 < p) (m : ℤ) : modSubOne p m < p - 1 := by
  unfold modSubOne
  have hpos : (0 : ℤ) < (p : ℤ) - 1 := by omega
  have _hnonneg : 0 ≤ m % ((p : ℤ) - 1) := Int.emod_nonneg m (by omega)
  have hlt : m % ((p : ℤ) - 1) < (p : ℤ) - 1 := Int.emod_lt_of_pos m hpos
  omega

theorem coe_modSubOne_eq_emod {p : ℕ} (hp : 2 < p) (m : ℤ) :
    (modSubOne p m : ℤ) = m % ((p : ℤ) - 1) := by
  unfold modSubOne
  exact Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))

theorem modSubOne_natCast_of_lt {p n : ℕ} (hn : n < p - 1) : modSubOne p (n : ℤ) = n := by
  unfold modSubOne
  have hlt : (n : ℤ) < (p : ℤ) - 1 := by omega
  rw [Int.emod_eq_of_lt (by positivity) hlt]
  omega

/-- Base weight `k_ε = 2 + {a + 2 s}` of the `s`-th relevant weight disk for `σ_{a, b}`. -/
def ghostBaseWeight (p a s : ℕ) : ℕ :=
  2 + modSubOne p ((a : ℤ) + 2 * (s : ℤ))

theorem ghostBaseWeight_eq (p a s : ℕ) :
    ghostBaseWeight p a s = 2 + modSubOne p ((a : ℤ) + 2 * (s : ℤ)) := by
  rfl

/-- Weight `k = k_ε + (p - 1) * k_•` indexed by `k_• : ℕ`. -/
def ghostWeight (p a s k_bullet : ℕ) : ℕ :=
  ghostBaseWeight p a s + (p - 1) * k_bullet

theorem ghostWeight_eq (p a s k_bullet : ℕ) :
    ghostWeight p a s k_bullet = ghostBaseWeight p a s + (p - 1) * k_bullet := by
  rfl

@[simp]
theorem ghostWeight_zero (p a s : ℕ) : ghostWeight p a s 0 = ghostBaseWeight p a s := by
  simp [ghostWeight]

/-- Shift indicator `δ_ε = ⌊(s + {a + s}) / (p - 1)⌋ ∈ {0, 1}`. -/
def deltaShift (p a s : ℕ) : ℤ :=
  ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1)

theorem deltaShift_eq (p a s : ℕ) :
    deltaShift p a s = ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) := by
  rfl

/-- Iwahori-level classical dimension `d_k^Iw(ε · (1 × ω^{2-k}))`. -/
def iwahoriClassicalRank (p a s : ℕ) (k : ℤ) : ℤ :=
  (k - 2 - (s : ℤ)) / ((p : ℤ) - 1) +
    (k - 2 - (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) + 2

theorem iwahoriClassicalRank_eq (p a s : ℕ) (k : ℤ) :
    iwahoriClassicalRank p a s k =
      (k - 2 - (s : ℤ)) / ((p : ℤ) - 1) +
        (k - 2 - (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) + 2 := by
  rfl

/-- Closed-form identity `d_k^Iw(ε̃_1) = 2 k_• + 2 - 2 δ_ε` at `k = k_ε + (p - 1) k_•`. -/
theorem iwahoriClassicalRank_at_ghostWeight {p a s : ℕ} (hp : 2 < p) (hs : s < p - 1)
    (k_bullet : ℕ) :
    iwahoriClassicalRank p a s (ghostWeight p a s k_bullet : ℤ) =
      2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s := by
  unfold iwahoriClassicalRank ghostWeight ghostBaseWeight deltaShift
  have hu_lt : modSubOne p ((a : ℤ) + (s : ℤ)) < p - 1 := modSubOne_lt hp _
  have hu_eq : (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) = ((a : ℤ) + (s : ℤ)) % ((p : ℤ) - 1) :=
    coe_modSubOne_eq_emod hp _
  have hw_eq : (modSubOne p ((a : ℤ) + 2 * (s : ℤ)) : ℤ) =
      ((a : ℤ) + 2 * (s : ℤ)) % ((p : ℤ) - 1) :=
    coe_modSubOne_eq_emod hp _
  set q : ℤ := (p : ℤ) - 1
  have hq : q ≠ 0 := by omega
  set u : ℤ := (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)
  set d : ℤ := ((s : ℤ) + u) / q
  have hsu_mod : ((s : ℤ) + u) % q = (modSubOne p ((a : ℤ) + 2 * (s : ℤ)) : ℤ) := by
    rw [hw_eq]
    have hsum : (a : ℤ) + 2 * (s : ℤ) = (s : ℤ) + ((a : ℤ) + (s : ℤ)) := by ring
    rw [hsum, hu_eq, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have hsu_def : ((s : ℤ) + u) % q = (s : ℤ) + u - q * d := Int.emod_def ((s : ℤ) + u) q
  have hp1_cast : ((p - 1 : ℕ) : ℤ) = q := by dsimp [q]; omega
  have hcast : ((2 + modSubOne p ((a : ℤ) + 2 * (s : ℤ)) + (p - 1) * k_bullet : ℕ) : ℤ) =
      2 + (modSubOne p ((a : ℤ) + 2 * (s : ℤ)) : ℤ) + q * (k_bullet : ℤ) := by
    push_cast
    rw [hp1_cast]
  have hnum1 : ((2 + modSubOne p ((a : ℤ) + 2 * (s : ℤ)) + (p - 1) * k_bullet : ℕ) : ℤ) -
      2 - (s : ℤ) = u + ((k_bullet : ℤ) - d) * q := by
    rw [hcast, ← hsu_mod, hsu_def]
    ring
  have hnum2 : ((2 + modSubOne p ((a : ℤ) + 2 * (s : ℤ)) + (p - 1) * k_bullet : ℕ) : ℤ) -
      2 - u = (s : ℤ) + ((k_bullet : ℤ) - d) * q := by
    rw [hcast, ← hsu_mod, hsu_def]
    ring
  change (((2 + modSubOne p ((a : ℤ) + 2 * (s : ℤ)) + (p - 1) * k_bullet : ℕ) : ℤ) -
      2 - (s : ℤ)) / q +
    (((2 + modSubOne p ((a : ℤ) + 2 * (s : ℤ)) + (p - 1) * k_bullet : ℕ) : ℤ) -
      2 - u) / q + 2 = 2 * (k_bullet : ℤ) + 2 - 2 * d
  rw [hnum1, hnum2, Int.add_mul_ediv_right _ _ hq, Int.add_mul_ediv_right _ _ hq,
    Int.ediv_eq_zero_of_lt (by positivity) (by omega),
    Int.ediv_eq_zero_of_lt (by positivity) (by omega)]
  ring

/-- First shift parameter `t_1^{(ε)}` in the `K_p`-level classical rank formula. -/
def urShift1 (p a s : ℕ) : ℤ :=
  if a + s < p - 1 then (s : ℤ) + deltaShift p a s
  else (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) + deltaShift p a s + 1

theorem urShift1_eq (p a s : ℕ) :
    urShift1 p a s =
      if a + s < p - 1 then (s : ℤ) + deltaShift p a s
      else (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) + deltaShift p a s + 1 := by
  rfl

/-- Second shift parameter `t_2^{(ε)}` in the `K_p`-level classical rank formula. -/
def urShift2 (p a s : ℕ) : ℤ :=
  if a + s < p - 1 then (a : ℤ) + (s : ℤ) + deltaShift p a s + 2
  else (s : ℤ) + deltaShift p a s + 1

theorem urShift2_eq (p a s : ℕ) :
    urShift2 p a s =
      if a + s < p - 1 then (a : ℤ) + (s : ℤ) + deltaShift p a s + 2
      else (s : ℤ) + deltaShift p a s + 1 := by
  rfl

/-- Unramified (`K_p`-level) classical dimension `d_k^ur(ε_1)` at `k = k_ε + (p - 1) k_•`. -/
def unramifiedClassicalRank (p a s k_bullet : ℕ) : ℤ :=
  ((k_bullet : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) +
    ((k_bullet : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) + 2

theorem unramifiedClassicalRank_eq (p a s k_bullet : ℕ) :
    unramifiedClassicalRank p a s k_bullet =
      ((k_bullet : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) +
        ((k_bullet : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) + 2 := by
  rfl

/-- Newform classical dimension `d_k^new(ε_1) = d_k^Iw(ε̃_1) - 2 d_k^ur(ε_1)` at `k_•`. -/
def newClassicalRank (p a s k_bullet : ℕ) : ℤ :=
  (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s) - 2 * unramifiedClassicalRank p a s k_bullet

theorem newClassicalRank_eq (p a s k_bullet : ℕ) :
    newClassicalRank p a s k_bullet =
      (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s) -
        2 * unramifiedClassicalRank p a s k_bullet := by
  rfl

/-- Uniform finite-support cutoff `(p + 1) * (n + 2)` for `ghostExp p a s n`. -/
def ghostSupportBound (p n : ℕ) : ℕ :=
  (p + 1) * (n + 2)

theorem ghostSupportBound_eq (p n : ℕ) : ghostSupportBound p n = (p + 1) * (n + 2) := by
  rfl

/-- Ghost multiplicity `m_n^{(ε)}(k)` at `k = k_ε + (p - 1) k_•` (with `m_0 = 0`). -/
def ghostExp (p a s n k_bullet : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let d_ur := unramifiedClassicalRank p a s k_bullet
    let d_iw := 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s
    if d_ur < (n : ℤ) ∧ (n : ℤ) < d_iw - d_ur then
      (min ((n : ℤ) - d_ur) (d_iw - d_ur - (n : ℤ))).toNat
    else 0

theorem ghostExp_eq (p a s n k_bullet : ℕ) :
    ghostExp p a s n k_bullet =
      if n = 0 then 0
      else
        let d_ur := unramifiedClassicalRank p a s k_bullet
        let d_iw := 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s
        if d_ur < (n : ℤ) ∧ (n : ℤ) < d_iw - d_ur then
          (min ((n : ℤ) - d_ur) (d_iw - d_ur - (n : ℤ))).toNat
        else 0 := by
  rfl

@[simp]
theorem ghostExp_zero_left (p a s k_bullet : ℕ) : ghostExp p a s 0 k_bullet = 0 := by
  simp [ghostExp]

/-- Uniform vanishing of `ghostExp p a s n k_bullet` for `k_bullet ≥ ghostSupportBound p n`
when `2 < p`, `a < p - 1`, and `s < p - 1`. -/
theorem ghostExp_eq_zero_of_ge_bound {p a s n k_bullet : ℕ} (hp : 2 < p) (ha : a < p - 1)
    (hs : s < p - 1) (hk : ghostSupportBound p n ≤ k_bullet) :
    ghostExp p a s n k_bullet = 0 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  unfold ghostExp
  simp only [hn0, ↓reduceIte, ite_eq_right_iff]
  rintro ⟨hd_lt, _⟩
  exfalso
  have hu_lt : modSubOne p ((a : ℤ) + (s : ℤ)) < p - 1 := modSubOne_lt hp _
  have hdelta_le : deltaShift p a s ≤ 1 := by
    unfold deltaShift
    have hlt2 : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
      Int.ediv_lt_of_lt_mul (by omega) (by omega)
    omega
  have ht1_le : urShift1 p a s ≤ (p : ℤ) := by
    unfold urShift1
    split_ifs <;> omega
  have ht2_le : urShift2 p a s ≤ 2 * (p : ℤ) := by
    unfold urShift2
    split_ifs <;> omega
  have hk_ge : ((p : ℤ) + 1) * ((n : ℤ) + 2) ≤ (k_bullet : ℤ) := by
    unfold ghostSupportBound at hk
    exact_mod_cast hk
  have h1 : (n : ℤ) ≤ ((k_bullet : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) := by
    apply Int.le_ediv_of_mul_le (by omega)
    nlinarith
  have h2 : 0 ≤ ((k_bullet : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) := by
    apply Int.ediv_nonneg _ (by omega)
    nlinarith
  unfold unramifiedClassicalRank at hd_lt
  omega

/-- The `n`-th ghost coefficient polynomial `g_n^{(ε)}(w) ∈ ℤ_[p][w]`. -/
noncomputable def ghostCoeffPoly (p : ℕ) [Fact p.Prime] (a s n : ℕ) : Polynomial ℤ_[p] :=
  ∏ k_bullet ∈ Finset.range (ghostSupportBound p n),
    (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k_bullet : ℤ))) ^
      ghostExp p a s n k_bullet

theorem ghostCoeffPoly_eq (p : ℕ) [Fact p.Prime] (a s n : ℕ) :
    ghostCoeffPoly p a s n =
      ∏ k_bullet ∈ Finset.range (ghostSupportBound p n),
        (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k_bullet : ℤ))) ^
          ghostExp p a s n k_bullet := by
  rfl

@[simp]
theorem ghostCoeffPoly_zero (p : ℕ) [Fact p.Prime] (a s : ℕ) : ghostCoeffPoly p a s 0 = 1 := by
  simp [ghostCoeffPoly]

/-- Every ghost coefficient polynomial `ghostCoeffPoly p a s n` is monic. -/
theorem monic_ghostCoeffPoly (p : ℕ) [Fact p.Prime] (a s n : ℕ) :
    (ghostCoeffPoly p a s n).Monic := by
  unfold ghostCoeffPoly
  exact monic_prod_of_monic _ _ fun k _ ↦ (monic_X_sub_C _).pow _

/-- Exact degree of `ghostCoeffPoly p a s n` as the sum of ghost multiplicities. -/
theorem natDegree_ghostCoeffPoly (p : ℕ) [Fact p.Prime] (a s n : ℕ) :
    (ghostCoeffPoly p a s n).natDegree =
      ∑ k_bullet ∈ Finset.range (ghostSupportBound p n), ghostExp p a s n k_bullet := by
  unfold ghostCoeffPoly
  rw [natDegree_prod_of_monic _ _ (fun k _ ↦ (monic_X_sub_C _).pow _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]

/-- Formal Bergdall–Pollack ghost power series `G_σ^{(ε)}(w, t) = ∑_{n ≥ 0} g_n^{(ε)}(w) t^n`
in `(ℤ_[p][w])⟦t⟧`. -/
noncomputable def ghostSeries (p : ℕ) [Fact p.Prime] (a s : ℕ) : PowerSeries (Polynomial ℤ_[p]) :=
  PowerSeries.mk (ghostCoeffPoly p a s)

@[simp]
theorem coeff_ghostSeries (p : ℕ) [Fact p.Prime] (a s n : ℕ) :
    PowerSeries.coeff n (ghostSeries p a s) = ghostCoeffPoly p a s n :=
  PowerSeries.coeff_mk n (ghostCoeffPoly p a s)

@[simp]
theorem constantCoeff_ghostSeries (p : ℕ) [Fact p.Prime] (a s : ℕ) :
    PowerSeries.constantCoeff (ghostSeries p a s) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_ghostSeries, ghostCoeffPoly_zero]

/-- Specialization `G_σ^{(ε)}(w_⋆, t) ∈ R⟦t⟧` of `ghostSeries p a s` at `w = w_⋆` along a ring
homomorphism `ι : ℤ_[p] →+* R`. -/
noncomputable def evalGhostSeries (p : ℕ) [Fact p.Prime] (a s : ℕ) {R : Type*} [CommRing R]
    (ι : ℤ_[p] →+* R) (w_star : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ Polynomial.eval₂ ι w_star (ghostCoeffPoly p a s n)

@[simp]
theorem coeff_evalGhostSeries (p : ℕ) [Fact p.Prime] (a s n : ℕ) {R : Type*} [CommRing R]
    (ι : ℤ_[p] →+* R) (w_star : R) :
    PowerSeries.coeff n (evalGhostSeries p a s ι w_star) =
      Polynomial.eval₂ ι w_star (ghostCoeffPoly p a s n) :=
  PowerSeries.coeff_mk n _

/-- Newton polygon of `G_{a, s}(w_⋆, t)` at `w_⋆ ∈ K` with respect to `padicNormAddVal p K`. -/
noncomputable def ghostNewtonPolygon (p : ℕ) [Fact p.Prime] (a s : ℕ) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (w_star : K) : ℕ → WithTop ℝ :=
  (evalGhostSeries p a s ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p]))
    w_star).newtonPolygon (padicNormAddVal p K)

theorem ghostNewtonPolygon_eq (p : ℕ) [Fact p.Prime] (a s : ℕ) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (w_star : K) :
    ghostNewtonPolygon p a s w_star =
      (evalGhostSeries p a s ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p]))
        w_star).newtonPolygon (padicNormAddVal p K) := by
  rfl

/-- `i`-th unit slope of the ghost Newton polygon specialized at the classical weight `w_k ∈ ℚ_[p]`.
-/
noncomputable def ghostClassicalSlope (p : ℕ) [Fact p.Prime] (a s : ℕ) (k : ℤ) (i : ℕ) : ℝ :=
  TauCeti.unitSlope (ghostNewtonPolygon p a s ((weightPoint p k : ℤ_[p]) : ℚ_[p])) i

theorem ghostClassicalSlope_eq (p : ℕ) [Fact p.Prime] (a s : ℕ) (k : ℤ) (i : ℕ) :
    ghostClassicalSlope p a s k i =
      TauCeti.unitSlope (ghostNewtonPolygon p a s ((weightPoint p k : ℤ_[p]) : ℚ_[p])) i := by
  rfl

/-! ### 3. Boundary spectral-halo norm identity and classical-weight sharpness -/

/-- **Boundary spectral-halo norm identity**: in any ultrametric normed `ℚ_[p]`-field `K` (`p ≠ 2`),
for every `w_⋆ ∈ K` with `p⁻¹ < ‖w_⋆‖` (in particular on the halo annulus `p⁻¹ < ‖w_⋆‖ < 1`),
`‖g_n(w_⋆)‖ = ‖w_⋆‖ ^ (deg g_n)`. -/
theorem norm_eval₂_ghostCoeffPoly_halo {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a s n : ℕ)
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
    {w_star : K} (hw : (p : ℝ)⁻¹ < ‖w_star‖) :
    ‖Polynomial.eval₂ ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
        (ghostCoeffPoly p a s n)‖ =
      ‖w_star‖ ^ (ghostCoeffPoly p a s n).natDegree := by
  rw [natDegree_ghostCoeffPoly]
  unfold ghostCoeffPoly
  let φ := Polynomial.eval₂RingHom ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
  change ‖φ (∏ k_bullet ∈ Finset.range (ghostSupportBound p n),
    (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k_bullet : ℤ))) ^
      ghostExp p a s n k_bullet)‖ = _
  rw [map_prod, norm_prod]
  have hterm : ∀ k ∈ Finset.range (ghostSupportBound p n),
      ‖φ ((Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k : ℤ))) ^
            ghostExp p a s n k)‖ =
        ‖w_star‖ ^ ghostExp p a s n k := by
    intro k _
    dsimp [φ]
    simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
      RingHom.comp_apply, norm_pow]
    congr 1
    set wk_qp : ℚ_[p] := (algebraMap ℤ_[p] ℚ_[p]) (weightPoint p (ghostWeight p a s k : ℤ))
    have hwk_le : ‖algebraMap ℚ_[p] K wk_qp‖ ≤ (p : ℝ)⁻¹ := by
      rw [norm_algebraMap']
      exact norm_weightPoint_le hp2 (ghostWeight p a s k : ℤ)
    have hlt : ‖-(algebraMap ℚ_[p] K wk_qp)‖ < ‖w_star‖ := by
      rw [norm_neg]
      exact hwk_le.trans_lt hw
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
      max_eq_left hlt.le]
  rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]

/-- **Classical-weight sharpness**: if `ghostExp p a s n k_bullet > 0` (with `2 < p`, `a < p - 1`,
`s < p - 1`), then `ghostCoeffPoly p a s n` vanishes at the classical weight point `w_k`
(`‖w_k‖ ≤ p⁻¹`), showing the hypothesis `p⁻¹ < ‖w_⋆‖` in `norm_eval₂_ghostCoeffPoly_halo` cannot
be dropped. -/
theorem eval₂_ghostCoeffPoly_eq_zero_of_pos_exp {p : ℕ} [Fact p.Prime] {a s n k_bullet : ℕ}
    (hp : 2 < p) (ha : a < p - 1) (hs : s < p - 1) (hexp : 0 < ghostExp p a s n k_bullet)
    {R : Type*} [CommRing R] (ι : ℤ_[p] →+* R) :
    Polynomial.eval₂ ι (ι (weightPoint p (ghostWeight p a s k_bullet : ℤ)))
      (ghostCoeffPoly p a s n) = 0 := by
  have hk_lt : k_bullet < ghostSupportBound p n := by
    by_contra hge
    have h0 := ghostExp_eq_zero_of_ge_bound hp ha hs (Nat.le_of_not_lt hge)
    omega
  unfold ghostCoeffPoly
  let φ := Polynomial.eval₂RingHom ι (ι (weightPoint p (ghostWeight p a s k_bullet : ℤ)))
  change φ _ = 0
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hk_lt) ?_
  dsimp [φ]
  simp [zero_pow hexp.ne']

/-! ### 4. Companion Serre-weight duality for ghost series -/

/-- Companion Serre weight parameter `a' = p - 3 - a`. -/
def companionWeightParam (p a : ℕ) : ℕ :=
  p - 3 - a

/-- Companion character shift `s'_ε = {a + s_ε + 1}`. -/
def companionCharShift (p a s : ℕ) : ℕ :=
  modSubOne p ((a : ℤ) + (s : ℤ) + 1)

/-- Companion weights `(a, s)` and `(a', s')` share the exact same base weight `k_ε` for `p ≥ 5`
and `a ≤ p - 3`. -/
theorem ghostBaseWeight_companion {p a s : ℕ} (hp : 5 ≤ p) (ha : a ≤ p - 3) :
    ghostBaseWeight p (companionWeightParam p a) (companionCharShift p a s) =
      ghostBaseWeight p a s := by
  unfold ghostBaseWeight companionWeightParam companionCharShift
  congr 1
  unfold modSubOne
  congr 1
  have hp2 : 2 < p := by omega
  have h1 : (modSubOne p ((a : ℤ) + (s : ℤ) + 1) : ℤ) =
      ((a : ℤ) + (s : ℤ) + 1) % ((p : ℤ) - 1) :=
    coe_modSubOne_eq_emod hp2 _
  change (((p - 3 - a : ℕ) : ℤ) + 2 * (modSubOne p ((a : ℤ) + (s : ℤ) + 1) : ℤ)) %
      ((p : ℤ) - 1) = ((a : ℤ) + 2 * (s : ℤ)) % ((p : ℤ) - 1)
  rw [h1]
  have hcast : ((p - 3 - a : ℕ) : ℤ) = (p : ℤ) - 3 - (a : ℤ) := by omega
  rw [hcast]
  have hring : (p : ℤ) - 3 - (a : ℤ) + 2 * ((a : ℤ) + (s : ℤ) + 1) =
      ((a : ℤ) + 2 * (s : ℤ)) + 1 * ((p : ℤ) - 1) := by ring
  conv_lhs =>
    rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod, hring,
      Int.add_mul_emod_self_right]

private lemma ghostExp_companion_of_ne {p a s : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (hs0 : s ≠ 0) (hsa : s ≠ p - 2 - a) (n k_bullet : ℕ) :
    ghostExp p (companionWeightParam p a) (companionCharShift p a s) n k_bullet =
      ghostExp p a s n k_bullet := by
  set a' := companionWeightParam p a
  set s' := companionCharShift p a s
  have ha'_eq : (a' : ℤ) = (p : ℤ) - 3 - (a : ℤ) := by
    dsimp [a', companionWeightParam]; omega
  rcases lt_or_ge (a + s) (p - 2) with hlt | hge
  · -- Case `1 ≤ s ≤ p - 3 - a`, so `a + s ≤ p - 3 < p - 1`
    have hs'_eq : s' = a + s + 1 := by
      dsimp [s', companionCharShift]
      have hcast : (a : ℤ) + (s : ℤ) + 1 = ((a + s + 1 : ℕ) : ℤ) := by omega
      rw [hcast]
      exact modSubOne_natCast_of_lt (p := p) (n := a + s + 1) (by omega)
    have hu : modSubOne p ((a : ℤ) + (s : ℤ)) = a + s := by
      have hcast : (a : ℤ) + (s : ℤ) = ((a + s : ℕ) : ℤ) := by omega
      rw [hcast]
      exact modSubOne_natCast_of_lt (p := p) (n := a + s) (by omega)
    have hu' : modSubOne p ((a' : ℤ) + (s' : ℤ)) = s - 1 := by
      unfold modSubOne
      have hsum : (a' : ℤ) + (s' : ℤ) = ((s - 1 : ℕ) : ℤ) + 1 * ((p : ℤ) - 1) := by
        rw [ha'_eq, hs'_eq]; omega
      rw [hsum, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by positivity) (by omega)]
      omega
    have hdel : deltaShift p a' s' = deltaShift p a s := by
      unfold deltaShift
      rw [hu, hu', hs'_eq]
      congr 1
      omega
    have has_lt : a + s < p - 1 := by omega
    have has'_ge : ¬ (a' + s' < p - 1) := by
      dsimp [a', companionWeightParam]; rw [hs'_eq]; omega
    have ht1 : urShift1 p a' s' = urShift1 p a s := by
      unfold urShift1
      simp only [has'_ge, has_lt, ↓reduceIte]
      rw [hu', hdel]
      omega
    have ht2 : urShift2 p a' s' = urShift2 p a s := by
      unfold urShift2
      simp only [has'_ge, has_lt, ↓reduceIte]
      rw [hdel, hs'_eq]
      omega
    have hur : unramifiedClassicalRank p a' s' k_bullet =
        unramifiedClassicalRank p a s k_bullet := by
      unfold unramifiedClassicalRank
      rw [ht1, ht2]
    unfold ghostExp
    rw [hur, hdel]
  · -- Case `p - 1 - a ≤ s ≤ p - 2` (`a + s ≥ p - 2` and `s ≠ p - 2 - a` gives `a + s ≥ p - 1`)
    have has_ge_p1 : p - 1 ≤ a + s := by omega
    have hs'_eq : s' = a + s + 2 - p := by
      dsimp [s', companionCharShift]
      unfold modSubOne
      have hsum : (a : ℤ) + (s : ℤ) + 1 = ((a + s + 2 - p : ℕ) : ℤ) + 1 * ((p : ℤ) - 1) := by
        omega
      rw [hsum, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by positivity) (by omega)]
      omega
    have hu : modSubOne p ((a : ℤ) + (s : ℤ)) = a + s + 1 - p := by
      unfold modSubOne
      have hsum : (a : ℤ) + (s : ℤ) = ((a + s + 1 - p : ℕ) : ℤ) + 1 * ((p : ℤ) - 1) := by omega
      rw [hsum, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by positivity) (by omega)]
      omega
    have hu' : modSubOne p ((a' : ℤ) + (s' : ℤ)) = s - 1 := by
      have hsum_nat : a' + s' = s - 1 := by
        dsimp [a', companionWeightParam]; rw [hs'_eq]; omega
      have : (a' : ℤ) + (s' : ℤ) = ((s - 1 : ℕ) : ℤ) := by exact_mod_cast hsum_nat
      rw [this]
      exact modSubOne_natCast_of_lt (p := p) (n := s - 1) (by omega)
    have hdel : deltaShift p a' s' = deltaShift p a s := by
      unfold deltaShift
      rw [hu, hu', hs'_eq]
      congr 1
      omega
    have has_not_lt : ¬ (a + s < p - 1) := by omega
    have has'_lt : a' + s' < p - 1 := by
      dsimp [a', companionWeightParam]; rw [hs'_eq]; omega
    have ht1 : urShift1 p a' s' = urShift1 p a s := by
      unfold urShift1
      simp only [has'_lt, has_not_lt, ↓reduceIte]
      rw [hu, hdel, hs'_eq]
      omega
    have ht2 : urShift2 p a' s' = urShift2 p a s := by
      unfold urShift2
      simp only [has'_lt, has_not_lt, ↓reduceIte]
      rw [hdel, hs'_eq]
      dsimp [a', companionWeightParam]
      omega
    have hur : unramifiedClassicalRank p a' s' k_bullet =
        unramifiedClassicalRank p a s k_bullet := by
      unfold unramifiedClassicalRank
      rw [ht1, ht2]
    unfold ghostExp
    rw [hur, hdel]

/-- **Companion Serre-weight ghost-series coincidence** (`s ∉ {0, p - 2 - a}`): for `p ≥ 5`,
`1 ≤ a ≤ p - 4`, and `s < p - 1` with `s ∉ {0, p - 2 - a}`, the ghost series of `(a, s)` and its
companion `(p - 3 - a, {a + s + 1})` are identically equal. -/
theorem ghostSeries_eq_companion_of_ne {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 5 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (hs0 : s ≠ 0) (hsa : s ≠ p - 2 - a) :
    ghostSeries p a s = ghostSeries p (companionWeightParam p a) (companionCharShift p a s) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_ghostSeries, coeff_ghostSeries]
  unfold ghostCoeffPoly
  refine Finset.prod_congr rfl fun k_bullet _ ↦ ?_
  have hw : ghostWeight p (companionWeightParam p a) (companionCharShift p a s) k_bullet =
      ghostWeight p a s k_bullet := by
    unfold ghostWeight
    rw [ghostBaseWeight_companion hp (by omega)]
  rw [hw, ghostExp_companion_of_ne hp ha1 ha2 hs hs0 hsa n k_bullet]

private lemma ghostExp_zero_char_one {p a : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (k_bullet : ℕ) : ghostExp p a 0 1 k_bullet = 0 := by
  have hdel : deltaShift p a 0 = 0 := by
    unfold deltaShift
    have hu : modSubOne p ((a : ℤ) + ((0 : ℕ) : ℤ)) = a := by
      simpa using modSubOne_natCast_of_lt (p := p) (n := a) (by omega)
    rw [hu]
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hur_ge : 1 ≤ unramifiedClassicalRank p a 0 k_bullet := by
    unfold unramifiedClassicalRank urShift1 urShift2
    have has_lt : a < p - 1 := by omega
    simp only [add_zero, Nat.cast_zero, has_lt, ↓reduceIte, hdel, sub_zero]
    have h1 : 0 ≤ (k_bullet : ℤ) / ((p : ℤ) + 1) :=
      Int.ediv_nonneg (by omega) (by omega)
    have h2 : -1 ≤ ((k_bullet : ℤ) - ((a : ℤ) + 2)) / ((p : ℤ) + 1) := by
      apply Int.le_ediv_of_mul_le (by omega)
      omega
    omega
  unfold ghostExp
  simp only [one_ne_zero, ↓reduceIte, ite_eq_right_iff]
  rintro ⟨hlt, _⟩
  omega

private lemma ghostExp_succ_zero_eq_companion {p a : ℕ} (hp : 5 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (m k_bullet : ℕ) (hm : 1 ≤ m) :
    ghostExp p a 0 (m + 1) k_bullet =
      ghostExp p (companionWeightParam p a) (companionCharShift p a 0) m k_bullet := by
  set a' := companionWeightParam p a
  set s' := companionCharShift p a 0
  have hs'_eq : s' = a + 1 := by
    dsimp [s', companionCharShift]
    have hcast : (a : ℤ) + 0 + 1 = ((a + 1 : ℕ) : ℤ) := by omega
    rw [hcast]
    exact modSubOne_natCast_of_lt (p := p) (n := a + 1) (by omega)
  have hu : modSubOne p ((a : ℤ) + ((0 : ℕ) : ℤ)) = a := by
    simpa using modSubOne_natCast_of_lt (p := p) (n := a) (by omega)
  have hu' : modSubOne p ((a' : ℤ) + (s' : ℤ)) = p - 2 := by
    have hsum_nat : a' + s' = p - 2 := by
      dsimp [a', companionWeightParam]; rw [hs'_eq]; omega
    have : (a' : ℤ) + (s' : ℤ) = ((p - 2 : ℕ) : ℤ) := by exact_mod_cast hsum_nat
    rw [this]
    exact modSubOne_natCast_of_lt (p := p) (n := p - 2) (by omega)
  have hdel : deltaShift p a 0 = 0 := by
    unfold deltaShift
    rw [hu]
    exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hdel' : deltaShift p a' s' = 1 := by
    unfold deltaShift
    rw [hu', hs'_eq]
    have hsum : ((a + 1 : ℕ) : ℤ) + ((p - 2 : ℕ) : ℤ) = (a : ℤ) + 1 * ((p : ℤ) - 1) := by omega
    rw [hsum, Int.add_mul_ediv_right _ _ (by omega),
      Int.ediv_eq_zero_of_lt (by positivity) (by omega), zero_add]
  have has_lt : a + 0 < p - 1 := by omega
  have has'_lt : a' + s' < p - 1 := by
    dsimp [a', companionWeightParam]; rw [hs'_eq]; omega
  have ht1' : urShift1 p a' s' = urShift2 p a 0 := by
    unfold urShift1 urShift2
    simp only [has'_lt, has_lt, ↓reduceIte]
    rw [hdel', hdel, hs'_eq]
    omega
  have ht2' : urShift2 p a' s' = urShift1 p a 0 + ((p : ℤ) + 1) := by
    unfold urShift2 urShift1
    simp only [has'_lt, has_lt, ↓reduceIte]
    rw [hdel', hdel, hs'_eq]
    dsimp [a', companionWeightParam]
    omega
  have hur : unramifiedClassicalRank p a 0 k_bullet =
      unramifiedClassicalRank p a' s' k_bullet + 1 := by
    unfold unramifiedClassicalRank
    rw [ht1', ht2']
    have hdiv : ((k_bullet : ℤ) - (urShift1 p a 0 + ((p : ℤ) + 1))) / ((p : ℤ) + 1) =
        ((k_bullet : ℤ) - urShift1 p a 0) / ((p : ℤ) + 1) - 1 := by
      have hsub : (k_bullet : ℤ) - (urShift1 p a 0 + ((p : ℤ) + 1)) =
          ((k_bullet : ℤ) - urShift1 p a 0) + (-1) * ((p : ℤ) + 1) := by ring
      rw [hsub, Int.add_mul_ediv_right _ _ (by omega)]
      ring
    rw [hdiv]
    omega
  unfold ghostExp
  have hm0 : m ≠ 0 := by omega
  have hm1 : m + 1 ≠ 0 := by omega
  simp only [hm0, hm1, ↓reduceIte, hur, hdel, hdel']
  split_ifs with hc1 hc2
  · congr 1
    omega
  · omega
  · omega
  · rfl

/-- **Exceptional companion ghost-series identity at `s = 0` (`ε = 1 × ω^a`)**:
`G_σ^{(1 × ω^a)}(w, t) = 1 + t G_{σ'}^{(1 × ω^a)}(w, t)` for `p ≥ 5` and `1 ≤ a ≤ p - 4`. -/
theorem ghostSeries_zero_eq_one_add_X_mul_companion {p : ℕ} [Fact p.Prime] {a : ℕ} (hp : 5 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) :
    ghostSeries p a 0 =
      1 + PowerSeries.X * ghostSeries p (companionWeightParam p a) (companionCharShift p a 0) := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | m
  · simp
  · rcases m with _ | r
    · simp only [coeff_ghostSeries, map_add, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte,
        zero_add, PowerSeries.coeff_succ_X_mul, ghostCoeffPoly_zero]
      unfold ghostCoeffPoly
      exact Finset.prod_eq_one fun k _ ↦ by
        rw [ghostExp_zero_char_one hp ha1 ha2 k, pow_zero]
    · simp only [coeff_ghostSeries, map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
        zero_add, PowerSeries.coeff_succ_X_mul]
      set a' := companionWeightParam p a
      set s' := companionCharShift p a 0
      have hle_bound : ghostSupportBound p (r + 1) ≤ ghostSupportBound p (r + 2) := by
        unfold ghostSupportBound; nlinarith
      unfold ghostCoeffPoly
      rw [← Finset.prod_range_mul_prod_Ico _ hle_bound]
      have htail : ∏ k ∈ Finset.Ico (ghostSupportBound p (r + 1)) (ghostSupportBound p (r + 2)),
          (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a 0 k : ℤ))) ^
            ghostExp p a 0 (r + 2) k = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hk_ge : ghostSupportBound p (r + 1) ≤ k := (Finset.mem_Ico.mp hk).1
        have hs'_lt : s' < p - 1 := modSubOne_lt (by omega) _
        have hexp0 : ghostExp p a' s' (r + 1) k = 0 :=
          ghostExp_eq_zero_of_ge_bound (by omega) (by dsimp [a', companionWeightParam]; omega)
            hs'_lt hk_ge
        rw [ghostExp_succ_zero_eq_companion hp ha1 ha2 (r + 1) k (by omega), hexp0, pow_zero]
      rw [htail, mul_one]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hw : ghostWeight p a 0 k = ghostWeight p a' s' k := by
        unfold ghostWeight
        rw [ghostBaseWeight_companion hp (by omega)]
      rw [hw, ghostExp_succ_zero_eq_companion hp ha1 ha2 (r + 1) k (by omega)]

/-- **Exceptional companion ghost-series identity at `s = p - 2 - a` (`ε = ω^{a+1} × ω⁻¹`)**:
`G_{σ'}^{(ε)}(w, t) = 1 + t G_σ^{(ε)}(w, t)` for `p ≥ 5` and `1 ≤ a ≤ p - 4`. -/
theorem ghostSeries_companion_eq_one_add_X_mul_of_sub {p : ℕ} [Fact p.Prime] {a : ℕ} (hp : 5 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) :
    ghostSeries p (companionWeightParam p a) (companionCharShift p a (p - 2 - a)) =
      1 + PowerSeries.X * ghostSeries p a (p - 2 - a) := by
  have ha'_inv : companionWeightParam p (companionWeightParam p a) = a := by
    unfold companionWeightParam; omega
  have hs'_zero : companionCharShift p a (p - 2 - a) = 0 := by
    unfold companionCharShift modSubOne
    have hsum : (a : ℤ) + ((p - 2 - a : ℕ) : ℤ) + 1 = 1 * ((p : ℤ) - 1) := by omega
    rw [hsum, Int.mul_emod_left]
    rfl
  have hs''_inv : companionCharShift p (companionWeightParam p a) 0 = p - 2 - a := by
    unfold companionCharShift companionWeightParam
    have hsum : ((p - 3 - a : ℕ) : ℤ) + ((0 : ℕ) : ℤ) + 1 = ((p - 2 - a : ℕ) : ℤ) := by omega
    rw [hsum]
    exact modSubOne_natCast_of_lt (p := p) (n := p - 2 - a) (by omega)
  have hmain := ghostSeries_zero_eq_one_add_X_mul_companion (p := p)
    (a := companionWeightParam p a) hp (by unfold companionWeightParam; omega)
    (by unfold companionWeightParam; omega)
  rw [ha'_inv, hs''_inv] at hmain
  rw [hs'_zero]
  exact hmain

/-- **Unconditional base case** (`(p, a, s, n) = (7, 2, 0, 1)`, under standard Lean axioms):
`g_1^{(1 × ω^2)}(w) = 1`. -/
theorem ghostCoeffPoly_seven_two_zero_one {p : ℕ} [Fact p.Prime] (hp : p = 7) :
    ghostCoeffPoly p 2 0 1 = 1 := by
  subst hp
  have h0 : ghostSeries 7 2 0 =
      1 + PowerSeries.X * ghostSeries 7 (companionWeightParam 7 2) (companionCharShift 7 2 0) :=
    ghostSeries_zero_eq_one_add_X_mul_companion (p := 7) (a := 2) (by decide) (by decide)
      (by decide)
  have hc1 := congrArg (PowerSeries.coeff 1) h0
  simpa [coeff_ghostSeries] using hc1

/-! ### 5. Polygon stretching, Gouvêa's limiting measure, and canonical open conjectures -/

/-- `m`-fold simultaneous horizontal and vertical stretching of a sequence `h : ℕ → WithTop ℝ`,
linearly interpolating on each `m`-interval `[m q, m (q + 1)]`. -/
noncomputable def stretchPolygon (m : ℕ) (h : ℕ → WithTop ℝ) (n : ℕ) : WithTop ℝ :=
  if m = 0 then h n
  else if n % m = 0 then (h (n / m)).map fun y ↦ (m : ℝ) * y
  else
    match h (n / m), h (n / m + 1) with
    | (y₀ : ℝ), (y₁ : ℝ) =>
        ((((m - n % m : ℕ) : ℝ) * y₀ + ((n % m : ℕ) : ℝ) * y₁ : ℝ) : WithTop ℝ)
    | _, _ => ⊤

/-- At every lattice multiple `m * q` (`m ≥ 1`), `stretchPolygon m h (m * q)` multiplies `h q` by
`m`. -/
@[simp]
theorem stretchPolygon_mul_right {m : ℕ} (hm : 0 < m) (h : ℕ → WithTop ℝ) (q : ℕ) :
    stretchPolygon m h (m * q) = (h q).map fun y ↦ (m : ℝ) * y := by
  unfold stretchPolygon
  simp [hm.ne', Nat.mul_div_right q hm]

/-- Every unit edge of `stretchPolygon m h` (`m ≥ 1`) at index `n` has the exact same unit slope
as `h` at index `n / m`. -/
theorem unitSlope_stretchPolygon {m : ℕ} (hm : 0 < m) (h : ℕ → WithTop ℝ) (n : ℕ)
    {y₀ y₁ : ℝ} (hy₀ : h (n / m) = (y₀ : ℝ)) (hy₁ : h (n / m + 1) = (y₁ : ℝ)) :
    TauCeti.unitSlope (stretchPolygon m h) n = y₁ - y₀ := by
  set q := n / m
  set r := n % m
  have hr_lt : r < m := Nat.mod_lt n hm
  have hn_eq : n = m * q + r := (Nat.div_add_mod n m).symm
  have hval_n : stretchPolygon m h n =
      ((((m - r : ℕ) : ℝ) * y₀ + (r : ℝ) * y₁ : ℝ) : WithTop ℝ) := by
    unfold stretchPolygon
    simp only [hm.ne', ↓reduceIte]
    by_cases hr0 : r = 0
    · simp [r, q, hr0, hy₀]
    · simp [r, q, hr0, hy₀, hy₁]
  have hval_succ : stretchPolygon m h (n + 1) =
      ((((m - r : ℕ) : ℝ) * y₀ + (r : ℝ) * y₁ + (y₁ - y₀) : ℝ) : WithTop ℝ) := by
    by_cases hrm : r + 1 < m
    · have hdiv_s : (n + 1) / m = q := by
        rw [hn_eq, add_assoc, Nat.mul_add_div hm, Nat.div_eq_of_lt hrm, add_zero]
      have hmod_s : (n + 1) % m = r + 1 := by
        rw [hn_eq, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hrm]
      unfold stretchPolygon
      simp only [hm.ne', hmod_s, Nat.succ_ne_zero r, ↓reduceIte, hdiv_s, hy₀, hy₁]
      rw [WithTop.coe_eq_coe]
      have hsub : ((m - (r + 1) : ℕ) : ℝ) = ((m - r : ℕ) : ℝ) - 1 := by
        have : m - r = (m - (r + 1)) + 1 := by omega
        push_cast [this]; ring
      rw [hsub]
      push_cast
      ring
    · have hrm_eq : r + 1 = m := by omega
      have hsucc_eq : n + 1 = m * (q + 1) := by
        calc
          n + 1 = m * q + (r + 1) := by omega
          _ = m * q + m := by rw [hrm_eq]
          _ = m * (q + 1) := by ring
      rw [hsucc_eq, stretchPolygon_mul_right hm h (q + 1), hy₁]
      simp only [WithTop.map_coe, WithTop.coe_eq_coe]
      have hsub1 : ((m - r : ℕ) : ℝ) = 1 := by
        have : m - r = 1 := by omega
        simp [this]
      have hr_cast : (r : ℝ) = (m : ℝ) - 1 := by
        have : (r : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hrm_eq
        linarith
      rw [hsub1, hr_cast]
      ring
  rw [TauCeti.unitSlope_def, hval_n, hval_succ, WithTop.untop₀_coe, WithTop.untop₀_coe]
  ring

/-- Uniform probability measure `δ_{[a, b]}` on `[a, b] ⊆ ℝ` (for `a < b`). -/
noncomputable def uniformIntervalMeasure (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (b - a)⁻¹ • Measure.restrict volume (Set.Icc a b)

/-- Gouvêa's limiting normalized slope distribution
`1/(p+1) δ_{[0, 1/(p+1)]} + 1/(p+1) δ_{[p/(p+1), 1]} + (p-1)/(p+1) δ_{1/2}` on `ℝ`. -/
noncomputable def gouveaLimitMeasure (p : ℕ) : Measure ℝ :=
  ENNReal.ofReal ((p : ℝ) + 1)⁻¹ • uniformIntervalMeasure 0 ((p : ℝ) + 1)⁻¹ +
    ENNReal.ofReal ((p : ℝ) + 1)⁻¹ • uniformIntervalMeasure ((p : ℝ) / ((p : ℝ) + 1)) 1 +
    ENNReal.ofReal (((p : ℝ) - 1) / ((p : ℝ) + 1)) • Measure.dirac (1 / 2 : ℝ)

/-- Unweighted Lebesgue + Dirac simplification of `gouveaLimitMeasure p`. -/
theorem gouveaLimitMeasure_eq_restrict_add_dirac (p : ℕ) :
    gouveaLimitMeasure p =
      Measure.restrict volume (Set.Icc 0 ((p : ℝ) + 1)⁻¹) +
        Measure.restrict volume (Set.Icc ((p : ℝ) / ((p : ℝ) + 1)) 1) +
        ENNReal.ofReal (((p : ℝ) - 1) / ((p : ℝ) + 1)) • Measure.dirac (1 / 2 : ℝ) := by
  unfold gouveaLimitMeasure uniformIntervalMeasure
  have hp_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have h1 : (((p : ℝ) + 1)⁻¹ - 0)⁻¹ = (p : ℝ) + 1 := by
    rw [sub_zero, inv_inv]
  have h2 : (1 - (p : ℝ) / ((p : ℝ) + 1))⁻¹ = (p : ℝ) + 1 := by
    have : 1 - (p : ℝ) / ((p : ℝ) + 1) = ((p : ℝ) + 1)⁻¹ := by
      field_simp [hp_pos.ne']
      ring
    rw [this, inv_inv]
  rw [h1, h2, smul_smul, smul_smul, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ hp_pos.ne', ENNReal.ofReal_one, one_smul, one_smul]

/-- For `1 ≤ p`, `gouveaLimitMeasure p` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_gouveaLimitMeasure {p : ℕ} (hp : 1 ≤ p) :
    IsProbabilityMeasure (gouveaLimitMeasure p) := by
  constructor
  rw [gouveaLimitMeasure_eq_restrict_add_dirac]
  simp only [FunLike.coe_add, Pi.add_apply, Measure.restrict_apply_univ, Real.volume_Icc,
    smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one, sub_zero]
  have hp_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hinv_nn : (0 : ℝ) ≤ ((p : ℝ) + 1)⁻¹ := by positivity
  have hdiv_le : (p : ℝ) / ((p : ℝ) + 1) ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
  rw [← ENNReal.ofReal_add hinv_nn (by linarith),
    ← ENNReal.ofReal_add (by linarith) (div_nonneg (by linarith) hp_pos.le)]
  have hsum : ((p : ℝ) + 1)⁻¹ + (1 - (p : ℝ) / ((p : ℝ) + 1)) +
      ((p : ℝ) - 1) / ((p : ℝ) + 1) = 1 := by
    field_simp [hp_pos.ne']
    ring
  rw [hsum, ENNReal.ofReal_one]

/-- Bundled `ProbabilityMeasure ℝ` form of `gouveaLimitMeasure p` for `1 ≤ p`. -/
noncomputable def gouveaLimitProbMeasure (p : ℕ) (hp : 1 ≤ p) : ProbabilityMeasure ℝ :=
  ⟨gouveaLimitMeasure p, isProbabilityMeasure_gouveaLimitMeasure hp⟩

/-- The underlying `Measure ℝ` of `gouveaLimitProbMeasure p hp` is `gouveaLimitMeasure p`. -/
theorem coe_gouveaLimitProbMeasure (p : ℕ) (hp : 1 ≤ p) :
    (gouveaLimitProbMeasure p hp : Measure ℝ) = gouveaLimitMeasure p := by
  rfl

/-- Canonical `p`-adic `U_p`-slope multiset relation for the classical cusp-form space
`S_k(Γ_0(Np))`: `Q ∈ ℚ[X]` lifts the reverse characteristic polynomial `det(1 - X U_p)` of
`CuspForm.heckeTCuspGamma0 (N * p) k p`, and `S` is its `p`-adic Newton slope multiset. -/
def HasClassicalUpSlopeMultiset (N p : ℕ) [Fact p.Prime] [NeZero (N * p)] (k : ℤ)
    (S : Multiset ℝ) : Prop :=
  ∃ Q : Polynomial ℚ,
    Q.map (algebraMap ℚ ℂ) = ((CuspForm.heckeTCuspGamma0 (N * p) k p).charpoly).reverse ∧
      S = (Q.map (algebraMap ℚ ℚ_[p])).newtonSlopes (padicNormAddVal p ℚ_[p])

/-- Uniqueness of the `p`-adic `U_p`-slope multiset on `S_k(Γ_0(Np))`. -/
theorem hasClassicalUpSlopeMultiset_unique {N p : ℕ} [Fact p.Prime] [NeZero (N * p)] {k : ℤ}
    {S₁ S₂ : Multiset ℝ} (h₁ : HasClassicalUpSlopeMultiset N p k S₁)
    (h₂ : HasClassicalUpSlopeMultiset N p k S₂) : S₁ = S₂ := by
  rcases h₁ with ⟨Q₁, hQ₁, rfl⟩
  rcases h₂ with ⟨Q₂, hQ₂, rfl⟩
  have hQ : Q₁ = Q₂ :=
    Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective (hQ₁.trans hQ₂.symm)
  rw [hQ]

/-- Base-case witness: on `S_4(Γ_0(2 · 2)) = S_4(Γ_0(4)) = 0`, the classical `U_p`-slope multiset
is empty (`0`). -/
theorem hasClassicalUpSlopeMultiset_two_two_four :
    HasClassicalUpSlopeMultiset 2 2 4 0 := by
  refine ⟨1, ?_, ?_⟩
  · have : Subsingleton (CuspForm
        ((CongruenceSubgroup.Gamma0 (2 * 2)).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 4) :=
      CuspForm.subsingleton_gamma0_four_weight_four
    have hcp : (CuspForm.heckeTCuspGamma0 (2 * 2) 4 2).charpoly = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
        (by rw [LinearMap.charpoly_natDegree]; exact Module.finrank_zero_of_subsingleton)
    rw [hcp]
    ext i
    by_cases hi : i = 0
    · simp [Polynomial.coeff_reverse, Polynomial.revAt, hi]
    · simp [Polynomial.coeff_reverse, Polynomial.revAt, hi]
  · simpa using (Polynomial.newtonSlopes_monomial (R := ℚ_[2])
      (v := padicNormAddVal 2 ℚ_[2]) 0 (1 : ℚ_[2])).symm

/-- Empirical probability measure on `ℝ` of a finite slope multiset `S` normalized by `k - 1`
(defaulting to `δ_{1/2}` when `S` is empty). -/
noncomputable def normalizedSlopeMeasure (k : ℕ) (S : Multiset ℝ) : Measure ℝ :=
  if S = 0 then Measure.dirac (1 / 2 : ℝ)
  else (S.card : ℝ≥0∞)⁻¹ • (S.map fun α ↦ Measure.dirac (α / ((k : ℝ) - 1))).sum

/-- Defining formula for `normalizedSlopeMeasure k S`. -/
theorem normalizedSlopeMeasure_eq (k : ℕ) (S : Multiset ℝ) :
    normalizedSlopeMeasure k S =
      if S = 0 then Measure.dirac (1 / 2 : ℝ)
      else (S.card : ℝ≥0∞)⁻¹ • (S.map fun α ↦ Measure.dirac (α / ((k : ℝ) - 1))).sum := by
  rfl

/-- `normalizedSlopeMeasure k S` is always a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_normalizedSlopeMeasure (k : ℕ) (S : Multiset ℝ) :
    IsProbabilityMeasure (normalizedSlopeMeasure k S) := by
  unfold normalizedSlopeMeasure
  split_ifs with hS
  · infer_instance
  · constructor
    have hcard_ne : (S.card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Multiset.card_eq_zero.mp hS)
    have hcard_top : (S.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top S.card
    have hsum_univ : ∀ M : Multiset ℝ,
        ((M.map fun α ↦ Measure.dirac (α / ((k : ℝ) - 1))).sum) Set.univ = (M.card : ℝ≥0∞) := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | @cons a M ih =>
        simp [ih, add_comm]
    rw [smul_apply, hsum_univ S, smul_eq_mul, ENNReal.inv_mul_cancel hcard_ne hcard_top]

/-- Bundled `ProbabilityMeasure ℝ` form of `normalizedSlopeMeasure k S`. -/
noncomputable def normalizedSlopeProbMeasure (k : ℕ) (S : Multiset ℝ) : ProbabilityMeasure ℝ :=
  ⟨normalizedSlopeMeasure k S, isProbabilityMeasure_normalizedSlopeMeasure k S⟩

/-- The underlying `Measure ℝ` of `normalizedSlopeProbMeasure k S` is `normalizedSlopeMeasure k S`.
-/
theorem coe_normalizedSlopeProbMeasure (k : ℕ) (S : Multiset ℝ) :
    (normalizedSlopeProbMeasure k S : Measure ℝ) = normalizedSlopeMeasure k S := by
  rfl

/-- **Gouvêa–Mazur Conjecture** (`\label{Conj:Gouvea-mazur}`, linear-exponent form): for prime `p`
and tame level `N ≥ 1`, there exist constants `A, B ∈ ℕ` (so `M(n) = A n + B` is linear in `n`)
such that whenever `k₁, k₂ > 2 n + 2` and `k₁ ≡ k₂ (mod (p - 1) p^{M(n)})`, the `U_p`-slope
multisets on `S_{k₁}(Γ_0(Np))` and `S_{k₂}(Γ_0(Np))` agree up to slope `n`. -/
def GouveaMazurConjecture (p N : ℕ) [Fact p.Prime] [NeZero (N * p)] : Prop :=
  ∃ A B : ℕ, ∀ n k₁ k₂ : ℕ,
    2 * n + 2 < k₁ → 2 * n + 2 < k₂ →
    k₁ ≡ k₂ [MOD (p - 1) * p ^ (A * n + B)] →
    ∀ S₁ S₂ : Multiset ℝ,
      HasClassicalUpSlopeMultiset N p (k₁ : ℤ) S₁ →
      HasClassicalUpSlopeMultiset N p (k₂ : ℤ) S₂ →
      S₁.filter (· ≤ (n : ℝ)) = S₂.filter (· ≤ (n : ℝ))

@[simp]
theorem gouveaMazurConjecture_iff (p N : ℕ) [Fact p.Prime] [NeZero (N * p)] :
    GouveaMazurConjecture p N ↔
      ∃ A B : ℕ, ∀ n k₁ k₂ : ℕ,
        2 * n + 2 < k₁ → 2 * n + 2 < k₂ →
        k₁ ≡ k₂ [MOD (p - 1) * p ^ (A * n + B)] →
        ∀ S₁ S₂ : Multiset ℝ,
          HasClassicalUpSlopeMultiset N p (k₁ : ℤ) S₁ →
          HasClassicalUpSlopeMultiset N p (k₂ : ℤ) S₂ →
          S₁.filter (· ≤ (n : ℝ)) = S₂.filter (· ≤ (n : ℝ)) :=
  Iff.rfl

/-- **Gouvêa's Slope Distribution Conjecture** (Gouvêa, *Where the slopes are*, J. Ramanujan Math.
Soc. 16 (2001), 75–99): for prime `p` and tame level `N` coprime to `p`, as even classical weights
`k = 2 m → ∞`, the normalized empirical `U_p`-slope measures on `S_k(Γ_0(Np))` converge weakly to
`gouveaLimitProbMeasure p`. -/
def GouveaSlopeDistributionConjecture (p N : ℕ) [Fact p.Prime] [NeZero (N * p)] : Prop :=
  Nat.Coprime N p →
    ∃ S : ℕ → Multiset ℝ,
      (∀ᶠ m in atTop, S m ≠ 0 ∧ HasClassicalUpSlopeMultiset N p ((2 * m : ℕ) : ℤ) (S m)) ∧
        Tendsto (fun m : ℕ ↦ normalizedSlopeProbMeasure (2 * m) (S m)) atTop
          (𝓝 (gouveaLimitProbMeasure p (Nat.Prime.one_le Fact.out)))

@[simp]
theorem gouveaSlopeDistributionConjecture_iff (p N : ℕ) [Fact p.Prime] [NeZero (N * p)] :
    GouveaSlopeDistributionConjecture p N ↔
      (Nat.Coprime N p →
        ∃ S : ℕ → Multiset ℝ,
          (∀ᶠ m in atTop, S m ≠ 0 ∧ HasClassicalUpSlopeMultiset N p ((2 * m : ℕ) : ℤ) (S m)) ∧
            Tendsto (fun m : ℕ ↦ normalizedSlopeProbMeasure (2 * m) (S m)) atTop
              (𝓝 (gouveaLimitProbMeasure p (Nat.Prime.one_le Fact.out)))) :=
  Iff.rfl

end ModularForm.GhostSeries
