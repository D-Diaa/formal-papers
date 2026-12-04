/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij
public import TauCeti.Analysis.Sobolev.Trace.Extension

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.Trace.HalfSpace
import TauCeti.Analysis.Sobolev.Trace.Hyperplane
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Half-Space Fractional Trace Bound and Dyadic Shell Estimates

This module establishes the radial/dyadic lower Lebesgue integral estimates on finite-dimensional
real inner product spaces and proves the flat half-space fractional Slobodeckij trace inequality
`[halfSpaceTrace 0 u]_{H^{1/2}(E)} ≤ C ‖u‖_{W^{1,2}(ℝ_+ × E)}`.

## Main declarations

* `TauCeti.PDE.enorm_gagliardoDiffQuotient_half_sq`, `TauCeti.PDE.gagliardoSeminorm_half_sq_eq`,
  `TauCeti.PDE.gagliardoSeminorm_half_le_ofReal_iff`: squared $H^{1/2}$ Gagliardo seminorm as a
  product lower Lebesgue integral.
* `TauCeti.PDE.lintegral_norm_rpow_neg_ge_le`, `TauCeti.PDE.lintegral_norm_rpow_neg_gt_le`,
  `TauCeti.PDE.lintegral_norm_rpow_one_sub_dim_le`,
  `TauCeti.PDE.lintegral_norm_rpow_neg_annulus_le`: dyadic shell and radial integral bounds.
* `TauCeti.PDE.gagliardoSeminorm_halfSpaceTrace_le`: $H^1(\mathbb{R}_+ \times E) \to H^{1/2}(E)$
  fractional trace inequality.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal

/-! ### Section 1: Gagliardo $H^{1/2}$ Representation -/

section GagliardoHelpers

/-- Pointwise identity rewriting the squared $H^{1/2}$ Gagliardo difference quotient. -/
theorem enorm_gagliardoDiffQuotient_half_sq {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (u : E → ℝ) (z : E × E) :
    ‖gagliardoDiffQuotient n (1 / 2) 2 u z‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ((u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) := by
  rw [gagliardoDiffQuotient_apply, ENNReal.rpow_two, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  congr 1
  have hexp : (((n : ℝ) + (1 / 2 : ℝ) * 2) / 2) = ((n : ℝ) + 1) / 2 := by ring
  rw [hexp, div_pow]
  congr 1
  rcases eq_or_lt_of_le (norm_nonneg (z.1 - z.2)) with h0 | hpos
  · rw [← h0, Real.zero_rpow (by positivity), zero_pow two_ne_zero,
      zero_pow (Nat.succ_ne_zero n)]
  · rw [← Real.rpow_natCast (‖z.1 - z.2‖ ^ (((n : ℝ) + 1) / 2)) 2,
      ← Real.rpow_mul hpos.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
      ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]

/-- Squared $H^{1/2}$ Gagliardo seminorm as a product lower Lebesgue integral. -/
theorem gagliardoSeminorm_half_sq_eq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (n : ℕ) (μ : Measure E) (u : E → ℝ) :
    gagliardoSeminorm n (1 / 2) 2 univ μ u ^ (2 : ℝ) =
      ∫⁻ z, ENNReal.ofReal ((u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) ∂(μ.prod μ) := by
  rw [gagliardoSeminorm_apply, Measure.restrict_univ, eLpNorm'_eq_lintegral_eNorm,
    ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
  exact lintegral_congr fun z ↦ enorm_gagliardoDiffQuotient_half_sq n u z

/-- Characterization of an upper bound on `gagliardoSeminorm n (1 / 2) 2 univ μ u` via the
squared product lower Lebesgue integral. -/
theorem gagliardoSeminorm_half_le_ofReal_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (n : ℕ) (μ : Measure E) (u : E → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    gagliardoSeminorm n (1 / 2) 2 univ μ u ≤ ENNReal.ofReal C ↔
      ∫⁻ z, ENNReal.ofReal ((u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1)) ∂(μ.prod μ) ≤
        ENNReal.ofReal (C ^ 2) := by
  rw [← gagliardoSeminorm_half_sq_eq, ENNReal.ofReal_pow hC, ← ENNReal.rpow_two,
    ← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)]

/-- Squared $L^2$-norm written as a lower Lebesgue integral of `ENNReal.ofReal (‖g x‖ ^ 2)`. -/
theorem ofReal_norm_sq_eq_lintegral {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} (g : Lp F 2 μ) :
    ENNReal.ofReal (‖g‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ := by
  have h1 : ENNReal.ofReal (‖g‖ ^ 2) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_two,
      MeasureTheory.Lp.eNorm_def,
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable g),
      eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, ENNReal.toReal_ofNat,
      one_div_mul_cancel (two_ne_zero (α := ℝ)), ENNReal.rpow_one]
  rw [h1]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

end GagliardoHelpers

/-! ### Section 2: Dyadic Shell and Radial Bounds -/

section DyadicShells

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Dyadic shell tail bound for `‖h‖ ^ (-(dim E + α))` on `{h | a ≤ ‖h‖}`. -/
theorem lintegral_norm_rpow_neg_ge_le {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    ∫⁻ h in {h : E | a ≤ ‖h‖},
      ENNReal.ofReal (‖h‖ ^ (-((finrank ℝ E : ℝ) + α))) ∂(volume : Measure E) ≤
    ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E / (1 - (2 : ℝ) ^ (-α)) * a ^ (-α)) *
      (volume : Measure E) (ball 0 1) := by
  set n : ℕ := finrank ℝ E
  let S : ℕ → Set E := fun k ↦
    {h : E | a * (2 : ℝ) ^ k ≤ ‖h‖ ∧ ‖h‖ < a * (2 : ℝ) ^ (k + 1)}
  have hcov : {h : E | a ≤ ‖h‖} ⊆ ⋃ k : ℕ, S k := by
    intro h hh
    have hex : ∃ k : ℕ, ‖h‖ < a * (2 : ℝ) ^ (k + 1) := by
      obtain ⟨k, hk⟩ := exists_nat_gt (‖h‖ / a)
      refine ⟨k, ?_⟩
      have h2k : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := k)).trans
          (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
      have hlt : ‖h‖ / a < (2 : ℝ) ^ (k + 1) := hk.trans h2k
      simpa [mul_comm] using (div_lt_iff₀ ha).mp hlt
    let k := Nat.find hex
    refine mem_iUnion.mpr ⟨k, ?_, Nat.find_spec hex⟩
    cases hk0 : k with
    | zero => simpa using hh
    | succ j =>
      have hmin : ¬ (‖h‖ < a * (2 : ℝ) ^ (j + 1)) := Nat.find_min hex (by omega : j < k)
      exact not_lt.mp hmin
  have hshell (k : ℕ) :
      ∫⁻ h in S k, ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + α))) ∂(volume : Measure E) ≤
        ENNReal.ofReal ((2 : ℝ) ^ n * a ^ (-α)) *
          (volume : Measure E) (ball 0 1) * ENNReal.ofReal ((2 : ℝ) ^ (-α)) ^ k := by
    have hpos : 0 < a * (2 : ℝ) ^ k := by positivity
    have hSm : MeasurableSet (S k) :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    have hsub : S k ⊆ closedBall (0 : E) (a * (2 : ℝ) ^ (k + 1)) := fun h hh ↦ by
      rw [mem_closedBall_zero_iff]; exact hh.2.le
    calc
      ∫⁻ h in S k, ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + α))) ∂(volume : Measure E)
          ≤ ∫⁻ _ in S k, ENNReal.ofReal ((a * (2 : ℝ) ^ k) ^ (-((n : ℝ) + α)))
              ∂(volume : Measure E) :=
          setLIntegral_mono' hSm fun h hh ↦ ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_nonpos hpos hh.1 (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      _ = ENNReal.ofReal ((a * (2 : ℝ) ^ k) ^ (-((n : ℝ) + α))) *
            (volume : Measure E) (S k) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((a * (2 : ℝ) ^ k) ^ (-((n : ℝ) + α))) *
            (volume : Measure E) (closedBall (0 : E) (a * (2 : ℝ) ^ (k + 1))) := by gcongr
      _ = ENNReal.ofReal ((a * (2 : ℝ) ^ k) ^ (-((n : ℝ) + α)) * (a * (2 : ℝ) ^ (k + 1)) ^ n) *
            (volume : Measure E) (ball 0 1) := by
          rw [Measure.addHaar_closedBall volume (0 : E) (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * a ^ (-α)) *
            (volume : Measure E) (ball 0 1) * ENNReal.ofReal ((2 : ℝ) ^ (-α)) ^ k := by
          have halg :
              (a * (2 : ℝ) ^ k) ^ (-((n : ℝ) + α)) * (a * (2 : ℝ) ^ (k + 1)) ^ n =
                ((2 : ℝ) ^ n * a ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ k := by
            rw [Real.mul_rpow ha.le (by positivity), mul_pow, ← pow_mul,
              ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast a n, ← Real.rpow_natCast (2 : ℝ) ((k + 1) * n),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast (2 : ℝ) n]
            calc
              a ^ (-((n : ℝ) + α)) * (2 : ℝ) ^ ((k : ℝ) * -((n : ℝ) + α)) *
                  (a ^ (n : ℝ) * (2 : ℝ) ^ (((k + 1) * n : ℕ) : ℝ))
                  = (a ^ (-((n : ℝ) + α)) * a ^ (n : ℝ)) *
                    ((2 : ℝ) ^ ((k : ℝ) * -((n : ℝ) + α)) *
                      (2 : ℝ) ^ (((k + 1) * n : ℕ) : ℝ)) := by ring
              _ = a ^ (-α) * (2 : ℝ) ^ ((n : ℝ) + (-α) * (k : ℝ)) := by
                  rw [← Real.rpow_add ha, ← Real.rpow_add (by norm_num)]
                  congr 2
                  · ring
                  · push_cast; ring
              _ = (2 : ℝ) ^ (n : ℝ) * a ^ (-α) * (2 : ℝ) ^ ((-α) * (k : ℝ)) := by
                  rw [Real.rpow_add (by norm_num)]; ring
          rw [halg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
          ring
  have hlt1 : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have h1sub : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.mpr hlt1
  calc
    ∫⁻ h in {h : E | a ≤ ‖h‖},
        ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + α))) ∂(volume : Measure E)
        ≤ ∫⁻ h in ⋃ k : ℕ, S k,
            ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + α))) ∂(volume : Measure E) :=
        lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ h in S k,
          ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + α))) ∂(volume : Measure E) :=
        lintegral_iUnion_le S _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n * a ^ (-α)) *
          (volume : Measure E) (ball 0 1) * ENNReal.ofReal ((2 : ℝ) ^ (-α)) ^ k :=
        tsum_le_tsum hshell
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * a ^ (-α)) * (volume : Measure E) (ball 0 1) *
          ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-α)) ^ k := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * a ^ (-α)) * (volume : Measure E) (ball 0 1) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ (-α)))⁻¹ := by rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-α)) * a ^ (-α)) *
          (volume : Measure E) (ball 0 1) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
          ← ENNReal.ofReal_inv_of_pos h1sub, mul_right_comm,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

/-- Strict tail bound for `‖h‖ ^ (-(dim E + α))` on `{h | a < ‖h‖}`. -/
theorem lintegral_norm_rpow_neg_gt_le {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    ∫⁻ h in {h : E | a < ‖h‖},
      ENNReal.ofReal (‖h‖ ^ (-((finrank ℝ E : ℝ) + α))) ∂(volume : Measure E) ≤
    ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E / (1 - (2 : ℝ) ^ (-α)) * a ^ (-α)) *
      (volume : Measure E) (ball 0 1) :=
  (lintegral_mono_set (s := {h : E | a < ‖h‖}) (t := {h : E | a ≤ ‖h‖})
    (fun _ hh ↦ mem_ofPred.mpr (le_of_lt (mem_ofPred.mp hh)))).trans
    (lintegral_norm_rpow_neg_ge_le hα ha)

/-- Inner ball bound for `‖h‖ ^ (1 - dim E)` on `{h | 0 < ‖h‖ ∧ ‖h‖ ≤ R}`. -/
theorem lintegral_norm_rpow_one_sub_dim_le (hE : 1 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) :
    ∫⁻ h in {h : E | 0 < ‖h‖ ∧ ‖h‖ ≤ R},
      ENNReal.ofReal (‖h‖ ^ (1 - (finrank ℝ E : ℝ))) ∂(volume : Measure E) ≤
    ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E * R) * (volume : Measure E) (ball 0 1) := by
  set n : ℕ := finrank ℝ E
  let S : ℕ → Set E := fun k ↦
    {h : E | R * (1 / 2 : ℝ) ^ (k + 1) < ‖h‖ ∧ ‖h‖ ≤ R * (1 / 2 : ℝ) ^ k}
  have hcov : {h : E | 0 < ‖h‖ ∧ ‖h‖ ≤ R} ⊆ ⋃ k : ℕ, S k := by
    intro h hh
    have hex : ∃ k : ℕ, R * (1 / 2 : ℝ) ^ (k + 1) < ‖h‖ := by
      obtain ⟨k, hk⟩ := exists_nat_gt (R / ‖h‖)
      refine ⟨k, ?_⟩
      have h2k : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := k)).trans
          (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
      have hlt : R / ‖h‖ < (2 : ℝ) ^ (k + 1) := hk.trans h2k
      have hmul : R < ‖h‖ * (2 : ℝ) ^ (k + 1) := by
        simpa [mul_comm] using (div_lt_iff₀ hh.1).mp hlt
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      exact (div_lt_iff₀ (by positivity)).mpr hmul
    let k := Nat.find hex
    refine mem_iUnion.mpr ⟨k, Nat.find_spec hex, ?_⟩
    cases hk0 : k with
    | zero => simpa using hh.2
    | succ j =>
      have hmin : ¬ (R * (1 / 2 : ℝ) ^ (j + 1) < ‖h‖) := Nat.find_min hex (by omega : j < k)
      exact not_lt.mp hmin
  have hn1 : 1 - (n : ℝ) ≤ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hE
    linarith
  have hshell (k : ℕ) :
      ∫⁻ h in S k, ENNReal.ofReal (‖h‖ ^ (1 - (n : ℝ))) ∂(volume : Measure E) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * R) *
          (volume : Measure E) (ball 0 1) * ENNReal.ofReal (1 / 2 : ℝ) ^ k := by
    have hpos : 0 < R * (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hSm : MeasurableSet (S k) :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    have hsub : S k ⊆ closedBall (0 : E) (R * (1 / 2 : ℝ) ^ k) := fun h hh ↦ by
      rw [mem_closedBall_zero_iff]; exact hh.2
    calc
      ∫⁻ h in S k, ENNReal.ofReal (‖h‖ ^ (1 - (n : ℝ))) ∂(volume : Measure E)
          ≤ ∫⁻ _ in S k, ENNReal.ofReal ((R * (1 / 2 : ℝ) ^ (k + 1)) ^ (1 - (n : ℝ)))
              ∂(volume : Measure E) :=
          setLIntegral_mono' hSm fun h hh ↦
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hpos hh.1.le hn1)
      _ = ENNReal.ofReal ((R * (1 / 2 : ℝ) ^ (k + 1)) ^ (1 - (n : ℝ))) *
            (volume : Measure E) (S k) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((R * (1 / 2 : ℝ) ^ (k + 1)) ^ (1 - (n : ℝ))) *
            (volume : Measure E) (closedBall (0 : E) (R * (1 / 2 : ℝ) ^ k)) := by gcongr
      _ = ENNReal.ofReal ((R * (1 / 2 : ℝ) ^ (k + 1)) ^ (1 - (n : ℝ)) *
            (R * (1 / 2 : ℝ) ^ k) ^ n) * (volume : Measure E) (ball 0 1) := by
          rw [Measure.addHaar_closedBall volume (0 : E) (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * R) *
            (volume : Measure E) (ball 0 1) * ENNReal.ofReal (1 / 2 : ℝ) ^ k := by
          have halg :
              (R * (1 / 2 : ℝ) ^ (k + 1)) ^ (1 - (n : ℝ)) * (R * (1 / 2 : ℝ) ^ k) ^ n =
                ((2 : ℝ) ^ (n - 1) * R) * (1 / 2 : ℝ) ^ k := by
            have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Nat.cast_sub hE, Nat.cast_one]
            rw [Real.mul_rpow hR.le (by positivity), mul_pow,
              ← Real.rpow_natCast R n, ← Real.rpow_natCast (2 : ℝ) (n - 1), hn_cast,
              one_div, ← Real.rpow_neg_one (2 : ℝ),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-1 : ℝ)) (k + 1),
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-1 : ℝ)) k, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ ((-1 : ℝ) * (k : ℝ))) n,
              ← Real.rpow_mul (by norm_num)]
            calc
              R ^ (1 - (n : ℝ)) *
                  (2 : ℝ) ^ ((-1 : ℝ) * (((k + 1 : ℕ) : ℝ) * (1 - (n : ℝ)))) *
                  (R ^ (n : ℝ) * (2 : ℝ) ^ ((-1 : ℝ) * (k : ℝ) * (n : ℝ)))
                  = (R ^ (1 - (n : ℝ)) * R ^ (n : ℝ)) *
                    ((2 : ℝ) ^ ((-1 : ℝ) * (((k + 1 : ℕ) : ℝ) * (1 - (n : ℝ)))) *
                      (2 : ℝ) ^ ((-1 : ℝ) * (k : ℝ) * (n : ℝ))) := by ring
              _ = R ^ (1 : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 1) + (-1 : ℝ) * (k : ℝ)) := by
                  rw [← Real.rpow_add hR, ← Real.rpow_add (by norm_num)]
                  congr 2
                  · ring
                  · push_cast; ring
              _ = (2 : ℝ) ^ ((n : ℝ) - 1) * R * (2 : ℝ) ^ ((-1 : ℝ) * (k : ℝ)) := by
                  rw [Real.rpow_one, Real.rpow_add (by norm_num)]; ring
          rw [halg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
          ring
  calc
    ∫⁻ h in {h : E | 0 < ‖h‖ ∧ ‖h‖ ≤ R},
        ENNReal.ofReal (‖h‖ ^ (1 - (n : ℝ))) ∂(volume : Measure E)
        ≤ ∫⁻ h in ⋃ k : ℕ, S k,
            ENNReal.ofReal (‖h‖ ^ (1 - (n : ℝ))) ∂(volume : Measure E) :=
        lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ h in S k,
          ENNReal.ofReal (‖h‖ ^ (1 - (n : ℝ))) ∂(volume : Measure E) :=
        lintegral_iUnion_le S _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * R) *
          (volume : Measure E) (ball 0 1) * ENNReal.ofReal (1 / 2 : ℝ) ^ k :=
        tsum_le_tsum hshell
    _ = ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * R) * (volume : Measure E) (ball 0 1) *
          ∑' k : ℕ, ENNReal.ofReal (1 / 2 : ℝ) ^ k := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((2 : ℝ) ^ (n - 1) * R) * (volume : Measure E) (ball 0 1) *
          (1 - ENNReal.ofReal (1 / 2 : ℝ))⁻¹ := by rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * R) * (volume : Measure E) (ball 0 1) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num),
          ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2),
          mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hpow : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel hE]
        calc
          (2 : ℝ) ^ (n - 1) * R * (1 - 1 / 2 : ℝ)⁻¹ = (2 : ℝ) ^ (n - 1) * 2 * R := by ring
          _ = (2 : ℝ) ^ n * R := by rw [hpow]

/-- Annulus bound for `‖h‖ ^ (-dim E)` on `{h | t / 2 ≤ ‖h‖ ∧ ‖h‖ ≤ t}`. -/
theorem lintegral_norm_rpow_neg_annulus_le {t : ℝ} (ht : 0 < t) :
    ∫⁻ h in {h : E | t / 2 ≤ ‖h‖ ∧ ‖h‖ ≤ t},
      ENNReal.ofReal (‖h‖ ^ (-(finrank ℝ E : ℝ))) ∂(volume : Measure E) ≤
    ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * (volume : Measure E) (ball 0 1) := by
  set n : ℕ := finrank ℝ E
  let A : Set E := {h : E | t / 2 ≤ ‖h‖ ∧ ‖h‖ ≤ t}
  have hA : MeasurableSet A :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hsub : A ⊆ closedBall (0 : E) t := fun h hh ↦ by
    rw [mem_closedBall_zero_iff]; exact hh.2
  have hn_neg : -(n : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    ∫⁻ h in A, ENNReal.ofReal (‖h‖ ^ (-(n : ℝ))) ∂(volume : Measure E)
        ≤ ∫⁻ _ in A, ENNReal.ofReal ((t / 2) ^ (-(n : ℝ))) ∂(volume : Measure E) :=
        setLIntegral_mono' hA fun h hh ↦
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) hh.1 hn_neg)
    _ = ENNReal.ofReal ((t / 2) ^ (-(n : ℝ))) * (volume : Measure E) A := by rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal ((t / 2) ^ (-(n : ℝ))) * (volume : Measure E) (closedBall (0 : E) t) := by
        gcongr
    _ = ENNReal.ofReal ((t / 2) ^ (-(n : ℝ)) * t ^ n) * (volume : Measure E) (ball 0 1) := by
        rw [Measure.addHaar_closedBall volume (0 : E) ht.le, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ((2 : ℝ) ^ n) * (volume : Measure E) (ball 0 1) := by
        congr 2
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div]
        field_simp [pow_ne_zero n ht.ne']

end DyadicShells

/-! ### Section 3: Half-Space $H^1 \to H^{1/2}$ Trace Inequality -/

section HalfSpaceTraceBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of the canonical map `(t, x) ↦ WithLp.toLp 2 (t, x)`. -/
private theorem continuous_toLp_prod :
    Continuous (fun p : ℝ × E ↦ WithLp.toLp 2 p) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous

/-- Elementary Cauchy--Schwarz inequality for real integrals over a measure space. -/
private theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu2 : Integrable (fun x ↦ u x ^ 2) μ)
    (hv2 : Integrable (fun x ↦ v x ^ 2) μ) (huv : Integrable (fun x ↦ u x * v x) μ) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ) := by
  have hquad (s : ℝ) :
      0 ≤ s ^ 2 * (∫ x, u x ^ 2 ∂μ) - 2 * s * (∫ x, u x * v x ∂μ) + (∫ x, v x ^ 2 ∂μ) := by
    have hnn : 0 ≤ ∫ x, ((s ^ 2 * u x ^ 2 - 2 * s * (u x * v x)) + v x ^ 2) ∂μ :=
      integral_nonneg fun x ↦ by
        have hsq : (s ^ 2 * u x ^ 2 - 2 * s * (u x * v x)) + v x ^ 2 = (s * u x - v x) ^ 2 := by
          ring
        rw [hsq]; exact sq_nonneg _
    have h1 : Integrable (fun x ↦ s ^ 2 * u x ^ 2) μ := hu2.const_mul (s ^ 2)
    have h2 : Integrable (fun x ↦ 2 * s * (u x * v x)) μ := huv.const_mul (2 * s)
    have h12 : Integrable (fun x ↦ s ^ 2 * u x ^ 2 - 2 * s * (u x * v x)) μ := h1.sub h2
    rw [integral_add h12 hv2, integral_sub h1 h2, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  set A := ∫ x, u x ^ 2 ∂μ
  set B := ∫ x, u x * v x ∂μ
  set C := ∫ x, v x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hlin (s : ℝ) : 0 ≤ -2 * s * B + C := by
      have h := hquad s; rw [← hA0] at h; linarith
    have hB0 : B = 0 := by
      by_contra hne
      have h := hlin ((C + 1) / (2 * B))
      have : -2 * ((C + 1) / (2 * B)) * B + C = -1 := by field_simp [hne]; ring
      linarith
    rw [hB0, ← hA0]; norm_num
  · have h := hquad (B / A)
    have hmul : 0 ≤ A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) := mul_nonneg hA h
    have hsimp : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hApos.ne']; ring
    linarith

/-- Weighted Cauchy--Schwarz bound `(∫_0^R f(τ) dτ)^2 ≤ 2 R^{1/2} ∫_0^R τ^{1/2} f(τ)^2 dτ`
for continuous `f`. -/
private theorem sq_integral_le_weighted {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 < R) :
    (∫ τ in Ioo (0 : ℝ) R, f τ) ^ 2 ≤
      2 * R ^ (1 / 2 : ℝ) * ∫ τ in Ioo (0 : ℝ) R, τ ^ (1 / 2 : ℝ) * f τ ^ 2 := by
  let μ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) R)
  let u : ℝ → ℝ := fun τ ↦ τ ^ (-(1 / 4 : ℝ))
  let v : ℝ → ℝ := fun τ ↦ τ ^ (1 / 4 : ℝ) * f τ
  have hu2_eq : (fun τ ↦ u τ ^ 2) =ᵐ[μ] fun τ ↦ τ ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.1.le]; norm_num
  have hv2_eq : (fun τ ↦ v τ ^ 2) =ᵐ[μ] fun τ ↦ τ ^ (1 / 2 : ℝ) * f τ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    dsimp only [v]
    rw [mul_pow, ← Real.rpow_natCast (τ ^ (1 / 4 : ℝ)), ← Real.rpow_mul hτ.1.le]; norm_num
  have huv_eq : (fun τ ↦ u τ * v τ) =ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    dsimp only [u, v]
    rw [← mul_assoc, ← Real.rpow_add hτ.1]; norm_num
  have hpow_int : IntervalIntegrable (fun τ : ℝ ↦ τ ^ (-(1 / 2 : ℝ))) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
  have hu2_int : Integrable (fun τ : ℝ ↦ τ ^ (-(1 / 2 : ℝ))) μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp hpow_int
  have hv2_cont : ContinuousOn (fun τ : ℝ ↦ τ ^ (1 / 2 : ℝ) * f τ ^ 2) (Icc 0 R) :=
    (ContinuousOn.rpow_const continuousOn_id (fun _ _ ↦ Or.inr (by norm_num))).mul
      (hf.continuousOn.pow 2)
  have hv2_int : Integrable (fun τ : ℝ ↦ τ ^ (1 / 2 : ℝ) * f τ ^ 2) μ :=
    hv2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf_int : Integrable f μ := hf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hcs := sq_integral_mul_le (hu2_int.congr hu2_eq.symm)
    (hv2_int.congr hv2_eq.symm) (hf_int.congr huv_eq.symm)
  rw [integral_congr_ae huv_eq, integral_congr_ae hu2_eq, integral_congr_ae hv2_eq] at hcs
  have hint_u : ∫ τ in Ioo (0 : ℝ) R, τ ^ (-(1 / 2 : ℝ)) = 2 * R ^ (1 / 2 : ℝ) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
      Real.zero_rpow (by norm_num), sub_zero]
    ring_nf
  simpa only [μ, hint_u] using hcs

omit [MeasurableSpace E] [BorelSpace E] in
/-- Vertical FTC bound for a smooth compactly supported function. -/
private theorem testFunction_vert_le (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
    (y : E) {t R : ℝ} (ht0 : 0 ≤ t) (htR : t ≤ R) :
    |φ (WithLp.toLp 2 (t, y)) - φ (WithLp.toLp 2 (0, y))| ≤
      ∫ τ in Ioo (0 : ℝ) R, ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (τ, y))‖ := by
  have hφ_c1 : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) := φ.contDiff.of_le (by simp)
  let γ : ℝ → WithLp 2 (ℝ × E) := fun τ ↦ WithLp.toLp 2 (τ, y)
  have hγ_cont : Continuous γ :=
    continuous_toLp_prod.comp (continuous_id.prodMk continuous_const)
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ φ (γ τ))
        (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (γ τ) (WithLp.toLp 2 ((1 : ℝ), (0 : E)))) τ := by
    intro τ _
    have hprod : HasDerivAt (fun τ : ℝ ↦ (τ, y)) ((1 : ℝ), (0 : E)) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ y)
    have hγ : HasDerivAt γ (WithLp.toLp 2 ((1 : ℝ), (0 : E))) τ :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp_hasDerivAt τ hprod
    exact (hφ_c1.differentiable one_ne_zero (γ τ)).hasFDerivAt.comp_hasDerivAt τ hγ
  have hcont_d : Continuous (fun τ ↦ fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (γ τ)
      (WithLp.toLp 2 ((1 : ℝ), (0 : E)))) :=
    (ContinuousLinearMap.apply ℝ ℝ (WithLp.toLp 2 ((1 : ℝ), (0 : E)))).continuous.comp
      ((hφ_c1.continuous_fderiv one_ne_zero).comp hγ_cont)
  have hG_y : Continuous (fun τ ↦ ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (γ τ)‖) :=
    ((InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm.continuous.comp
      (hφ_c1.continuous_fderiv one_ne_zero)).norm.comp hγ_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_d.intervalIntegrable 0 t)
  calc
    |φ (WithLp.toLp 2 (t, y)) - φ (WithLp.toLp 2 (0, y))|
        = |∫ τ in (0 : ℝ)..t, fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (γ τ)
            (WithLp.toLp 2 ((1 : ℝ), (0 : E)))| := by rw [← hftc]
    _ ≤ ∫ τ in (0 : ℝ)..t, |fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (γ τ)
          (WithLp.toLp 2 ((1 : ℝ), (0 : E)))| :=
        intervalIntegral.abs_integral_le_integral_abs ht0
    _ ≤ ∫ τ in (0 : ℝ)..t, ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (γ τ)‖ := by
        refine intervalIntegral.integral_mono_on ht0 (hcont_d.abs.intervalIntegrable 0 t)
          (hG_y.intervalIntegrable 0 t) fun τ _ ↦ ?_
        rw [← Real.norm_eq_abs]
        refine ((fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (γ τ)).le_opNorm _).trans ?_
        have h1 : ‖WithLp.toLp 2 ((1 : ℝ), (0 : E))‖ = 1 := by simp [WithLp.norm_toLp_fst]
        rw [h1, mul_one, ← LinearIsometryEquiv.norm_map
          (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm]
        rfl
    _ ≤ ∫ τ in (0 : ℝ)..R, ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (γ τ)‖ :=
        intervalIntegral.integral_mono_interval le_rfl ht0 htR
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hG_y.intervalIntegrable 0 R)
    _ = ∫ τ in Ioo (0 : ℝ) R, ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (γ τ)‖ := by
        rw [intervalIntegral.integral_of_le (ht0.trans htR),
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Horizontal FTC bound for a smooth compactly supported function. -/
private theorem testFunction_horiz_le (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
    (t : ℝ) (x h : E) :
    |φ (WithLp.toLp 2 (t, x + h)) - φ (WithLp.toLp 2 (t, x))| ≤
      ‖h‖ * ∫ s in Ioc (0 : ℝ) 1,
        ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, x + s • h))‖ := by
  have hφ_c1 : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) := φ.contDiff.of_le (by simp)
  let γ : ℝ → WithLp 2 (ℝ × E) := fun s ↦ WithLp.toLp 2 (t, x + s • h)
  have hγ_cont : Continuous γ :=
    continuous_toLp_prod.comp
      (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const)))
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ φ (γ s))
        (fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (γ s) (WithLp.toLp 2 ((0 : ℝ), h))) s := by
    intro s _
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h s := by
      simpa using ((hasDerivAt_id s).smul_const h).const_add x
    have hprod : HasDerivAt (fun s : ℝ ↦ (t, x + s • h)) ((0 : ℝ), h) s :=
      (hasDerivAt_const s t).prodMk hline
    have hγ : HasDerivAt γ (WithLp.toLp 2 ((0 : ℝ), h)) s :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp_hasDerivAt s hprod
    exact (hφ_c1.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s hγ
  have hcont_d : Continuous (fun s ↦ fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (γ s)
      (WithLp.toLp 2 ((0 : ℝ), h))) :=
    (ContinuousLinearMap.apply ℝ ℝ (WithLp.toLp 2 ((0 : ℝ), h))).continuous.comp
      ((hφ_c1.continuous_fderiv one_ne_zero).comp hγ_cont)
  have hG_s : Continuous (fun s ↦ ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (γ s)‖) :=
    ((InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm.continuous.comp
      (hφ_c1.continuous_fderiv one_ne_zero)).norm.comp hγ_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_d.intervalIntegrable 0 1)
  have hγ1 : γ 1 = WithLp.toLp 2 (t, x + h) := by simp [γ]
  have hγ0 : γ 0 = WithLp.toLp 2 (t, x) := by simp [γ]
  calc
    |φ (WithLp.toLp 2 (t, x + h)) - φ (WithLp.toLp 2 (t, x))|
        = |∫ s in (0 : ℝ)..1, fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (γ s)
            (WithLp.toLp 2 ((0 : ℝ), h))| := by rw [← hγ1, ← hγ0, ← hftc]
    _ ≤ ∫ s in (0 : ℝ)..1, |fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (γ s)
          (WithLp.toLp 2 ((0 : ℝ), h))| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, ‖h‖ * ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (γ s)‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one (hcont_d.abs.intervalIntegrable 0 1)
          ((continuous_const.mul hG_s).intervalIntegrable 0 1) fun s _ ↦ ?_
        rw [← Real.norm_eq_abs]
        refine ((fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) (γ s)).le_opNorm _).trans ?_
        have hh : ‖WithLp.toLp 2 ((0 : ℝ), h)‖ = ‖h‖ := by simp [WithLp.norm_toLp_snd]
        rw [hh, mul_comm, ← LinearIsometryEquiv.norm_map
          (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm]
        rfl
    _ = ‖h‖ * ∫ s in Ioc (0 : ℝ) 1, ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (γ s)‖ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]

/-- Integrability of a continuous function on a product of half-open intervals. -/
private theorem integrable_Ioc_prod_Ioc_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (a b c d : ℝ) :
    Integrable f ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  have hint : IntegrableOn f (Ioc a b ×ˢ Ioc c d) (volume.prod volume) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  exact hint

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Averaged horizontal-vertical difference bound for any function satisfying vertical and
horizontal gradient integral bounds with continuous majorant `G`. -/
private theorem diff_sq_le_of_vert_horiz {f : ℝ → E → ℝ} {G : ℝ → E → ℝ}
    (hG : Continuous (fun p : ℝ × E ↦ G p.1 p.2))
    (hvert : ∀ (y : E) {t R : ℝ}, 0 ≤ t → t ≤ R → |f t y - f 0 y| ≤ ∫ τ in Ioo (0 : ℝ) R, G τ y)
    (hhoriz : ∀ (t : ℝ) (x h : E),
      |f t (x + h) - f t x| ≤ ‖h‖ * ∫ s in Ioc (0 : ℝ) 1, G t (x + s • h))
    (x h : E) (hr : 0 < ‖h‖) :
    (f 0 (x + h) - f 0 x) ^ 2 ≤
      3 * (2 * (2 * ‖h‖) ^ (1 / 2 : ℝ) *
        ∫ τ in Ioo (0 : ℝ) (2 * ‖h‖), τ ^ (1 / 2 : ℝ) * G τ (x + h) ^ 2) +
      3 * (2 * (2 * ‖h‖) ^ (1 / 2 : ℝ) *
        ∫ τ in Ioo (0 : ℝ) (2 * ‖h‖), τ ^ (1 / 2 : ℝ) * G τ x ^ 2) +
      3 * (‖h‖ * ∫ t in Ioc ‖h‖ (2 * ‖h‖), ∫ s in Ioc (0 : ℝ) 1, G t (x + s • h) ^ 2) := by
  set r := ‖h‖
  set A1 := ∫ τ in Ioo (0 : ℝ) (2 * r), G τ (x + h)
  set A2 := ∫ τ in Ioo (0 : ℝ) (2 * r), G τ x
  set B := ∫ t in Ioc r (2 * r), ∫ s in Ioc (0 : ℝ) 1, G t (x + s • h)
  have hpt (t : ℝ) (ht : t ∈ Icc r (2 * r)) :
      |f 0 (x + h) - f 0 x| ≤ A1 + A2 + r * ∫ s in Ioc (0 : ℝ) 1, G t (x + s • h) := by
    have hsplit : f 0 (x + h) - f 0 x =
        (-(f t (x + h) - f 0 (x + h)) + (f t (x + h) - f t x)) + (f t x - f 0 x) := by ring
    have h1 := hvert (x + h) (hr.le.trans ht.1) ht.2
    have h2 := hvert x (hr.le.trans ht.1) ht.2
    have h3 := hhoriz t x h
    have htri1 := abs_add_le (-(f t (x + h) - f 0 (x + h)) + (f t (x + h) - f t x))
      (f t x - f 0 x)
    have htri2 := abs_add_le (-(f t (x + h) - f 0 (x + h))) (f t (x + h) - f t x)
    rw [abs_neg] at htri2
    rw [hsplit]
    linarith
  have hG_ts : Continuous (fun p : ℝ × ℝ ↦ G p.1 (x + p.2 • h)) :=
    hG.comp (continuous_fst.prodMk
      (continuous_const.add (continuous_snd.smul continuous_const)))
  have hB_int : Integrable (fun p : ℝ × ℝ ↦ G p.1 (x + p.2 • h))
      ((volume.restrict (Ioc r (2 * r))).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    integrable_Ioc_prod_Ioc_of_continuous hG_ts r (2 * r) 0 1
  have hinner_int : Integrable (fun t : ℝ ↦ ∫ s in Ioc (0 : ℝ) 1, G t (x + s • h))
      (volume.restrict (Ioc r (2 * r))) := hB_int.integral_prod_left
  have havg : |f 0 (x + h) - f 0 x| ≤ A1 + A2 + B := by
    have hint_le : ∫ _ in Ioc r (2 * r), |f 0 (x + h) - f 0 x| ≤
        ∫ t in Ioc r (2 * r), (A1 + A2 + r * ∫ s in Ioc (0 : ℝ) 1, G t (x + s • h)) :=
      setIntegral_mono_on (integrableOn_const (by simp))
        ((integrableOn_const (by simp)).add (hinner_int.const_mul r)) measurableSet_Ioc
        fun t ht ↦ hpt t (Ioc_subset_Icc_self ht)
    have hmeas_r : ((volume : Measure ℝ) (Ioc r (2 * r))).toReal = r := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hmeas_r,
      integral_add (integrableOn_const (by simp)) (hinner_int.const_mul r),
      setIntegral_const, smul_eq_mul, Measure.real_def, hmeas_r, integral_const_mul] at hint_le
    nlinarith
  have hsq_step : (f 0 (x + h) - f 0 x) ^ 2 ≤ 3 * A1 ^ 2 + 3 * A2 ^ 2 + 3 * B ^ 2 := by
    have hsq1 : (f 0 (x + h) - f 0 x) ^ 2 ≤ (A1 + A2 + B) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) havg 2
    nlinarith [sq_nonneg (A1 - A2), sq_nonneg (A1 - B), sq_nonneg (A2 - B)]
  have hA1 : A1 ^ 2 ≤ 2 * (2 * r) ^ (1 / 2 : ℝ) *
      ∫ τ in Ioo (0 : ℝ) (2 * r), τ ^ (1 / 2 : ℝ) * G τ (x + h) ^ 2 :=
    sq_integral_le_weighted (hG.comp (continuous_id.prodMk continuous_const)) (by positivity)
  have hA2 : A2 ^ 2 ≤ 2 * (2 * r) ^ (1 / 2 : ℝ) *
      ∫ τ in Ioo (0 : ℝ) (2 * r), τ ^ (1 / 2 : ℝ) * G τ x ^ 2 :=
    sq_integral_le_weighted (hG.comp (continuous_id.prodMk continuous_const)) (by positivity)
  have hB : B ^ 2 ≤ r * ∫ t in Ioc r (2 * r), ∫ s in Ioc (0 : ℝ) 1, G t (x + s • h) ^ 2 := by
    let μP := (volume.restrict (Ioc r (2 * r))).prod (volume.restrict (Ioc (0 : ℝ) 1))
    have hG2_int : Integrable (fun p : ℝ × ℝ ↦ G p.1 (x + p.2 • h) ^ 2) μP :=
      integrable_Ioc_prod_Ioc_of_continuous (hG_ts.pow 2) r (2 * r) 0 1
    have hcs := sq_integral_mul_le (integrable_const ((1 : ℝ) ^ 2)) hG2_int (by simpa using hB_int)
    have h1_val : ∫ _ : ℝ × ℝ, (1 : ℝ) ^ 2 ∂μP = r := by
      rw [integral_const, smul_eq_mul, one_pow, mul_one, Measure.real_def, ← univ_prod_univ,
        Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal (by norm_num)]
      ring
    have hB_eq : ∫ p : ℝ × ℝ, (1 : ℝ) * G p.1 (x + p.2 • h) ∂μP = B := by
      simp only [one_mul, μP, integral_prod _ hB_int, B]
    have hB2_eq : ∫ p : ℝ × ℝ, G p.1 (x + p.2 • h) ^ 2 ∂μP =
        ∫ t in Ioc r (2 * r), ∫ s in Ioc (0 : ℝ) 1, G t (x + s • h) ^ 2 :=
      integral_prod _ hG2_int
    rw [h1_val, hB_eq, hB2_eq] at hcs
    exact hcs
  linarith

/-- Tonelli bound for the vertical term in the half-space trace inequality. -/
private theorem lintegral_vertical_term_le {G : ℝ → E → ℝ}
    (hG : Continuous (fun p : ℝ × E ↦ G p.1 p.2)) :
    let n := finrank ℝ E
    let K1 : ℝ := (2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
    let wBall : ℝ := ((volume : Measure E) (ball 0 1)).toReal
    (∫⁻ x : E, ∫⁻ h : E,
      ENNReal.ofReal (6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖h‖ ^ (-((n : ℝ) + 1 / 2))) *
        ∫⁻ τ in Ioo (0 : ℝ) (2 * ‖h‖), ENNReal.ofReal (τ ^ (1 / 2 : ℝ) * G τ x ^ 2)) ≤
      ENNReal.ofReal (12 * K1 * wBall) *
        ∫⁻ x : E, ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (G τ x ^ 2) := by
  intro n K1 wBall
  have hw_eq : (volume : Measure E) (ball 0 1) = ENNReal.ofReal wBall :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hK1_pos : 0 < K1 :=
    div_pos (by positivity)
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)))
  have hw_nn : 0 ≤ wBall := ENNReal.toReal_nonneg
  have hinner (x : E) :
      (∫⁻ h : E,
        ENNReal.ofReal (6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖h‖ ^ (-((n : ℝ) + 1 / 2))) *
          ∫⁻ τ in Ioo (0 : ℝ) (2 * ‖h‖), ENNReal.ofReal (τ ^ (1 / 2 : ℝ) * G τ x ^ 2)) ≤
        ENNReal.ofReal (12 * K1 * wBall) *
          ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (G τ x ^ 2) := by
    let S : Set (E × ℝ) := {p : E × ℝ | 0 < ‖p.1‖ ∧ p.2 < 2 * ‖p.1‖}
    let F : E × ℝ → ℝ≥0∞ :=
      S.indicator fun p ↦
        ENNReal.ofReal (6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖p.1‖ ^ (-((n : ℝ) + 1 / 2))) *
          ENNReal.ofReal (p.2 ^ (1 / 2 : ℝ) * G p.2 x ^ 2)
    have hF_meas : Measurable F := by
      have hs : MeasurableSet S :=
        (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).measurableSet.inter
          (isOpen_lt continuous_snd
            (continuous_const.mul (continuous_norm.comp continuous_fst))).measurableSet
      have hf1 : Measurable (fun p : E × ℝ ↦
          ENNReal.ofReal (6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖p.1‖ ^ (-((n : ℝ) + 1 / 2)))) :=
        (measurable_const.mul
          ((continuous_norm.comp continuous_fst).measurable.pow_const _)).ennreal_ofReal
      have hf2 : Measurable (fun p : E × ℝ ↦ ENNReal.ofReal (p.2 ^ (1 / 2 : ℝ) * G p.2 x ^ 2)) :=
        ((continuous_snd.measurable.pow_const _).mul
          ((hG.comp (continuous_snd.prodMk continuous_const)).pow 2).measurable).ennreal_ofReal
      exact (hf1.mul hf2).indicator hs
    have hrew :
        (∫⁻ h : E,
          ENNReal.ofReal (6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖h‖ ^ (-((n : ℝ) + 1 / 2))) *
            ∫⁻ τ in Ioo (0 : ℝ) (2 * ‖h‖), ENNReal.ofReal (τ ^ (1 / 2 : ℝ) * G τ x ^ 2)) =
          ∫⁻ h : E, ∫⁻ τ in Ioi (0 : ℝ), F (h, τ) := by
      refine lintegral_congr fun h ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun τ ↦ ?_
      by_cases hτ : τ ∈ Ioo (0 : ℝ) (2 * ‖h‖)
      · have hpos : 0 < ‖h‖ := by linarith [hτ.1, hτ.2]
        rw [indicator_of_mem hτ, indicator_of_mem (show τ ∈ Ioi (0 : ℝ) from hτ.1)]
        dsimp only [F]
        rw [indicator_of_mem (show (h, τ) ∈ S from ⟨hpos, hτ.2⟩)]
      · rw [indicator_of_notMem hτ]
        by_cases hτ0 : τ ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hτ0]
          have hnot : (h, τ) ∉ S := fun hp ↦ hτ ⟨hτ0, hp.2⟩
          dsimp only [F]
          rw [indicator_of_notMem hnot]
        · rw [indicator_of_notMem hτ0]
    have hswap : (∫⁻ h : E, ∫⁻ τ in Ioi (0 : ℝ), F (h, τ)) =
        ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ h : E, F (h, τ) :=
      lintegral_lintegral_swap (μ := (volume : Measure E)) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun h τ ↦ F (h, τ)) hF_meas.aemeasurable
    rw [hrew, hswap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun τ hτ ↦ ?_)
    have hτpos : 0 < τ := hτ
    let B : Set E := {h : E | τ / 2 < ‖h‖}
    have hBm : MeasurableSet B := (isOpen_lt continuous_const continuous_norm).measurableSet
    have hslice : (∫⁻ h : E, F (h, τ)) =
        ENNReal.ofReal (6 * (2 : ℝ) ^ (1 / 2 : ℝ)) * ENNReal.ofReal (τ ^ (1 / 2 : ℝ) * G τ x ^ 2) *
          ∫⁻ h in B, ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + 1 / 2))) := by
      rw [← lintegral_const_mul' _ _
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
        ← lintegral_indicator hBm]
      refine lintegral_congr fun h ↦ ?_
      by_cases hgt : τ / 2 < ‖h‖
      · have hpos : 0 < ‖h‖ := (by positivity : (0 : ℝ) < τ / 2).trans hgt
        have hlt : τ < 2 * ‖h‖ := by linarith
        dsimp only [F]
        rw [indicator_of_mem (show (h, τ) ∈ S from ⟨hpos, hlt⟩),
          indicator_of_mem (show h ∈ B from hgt), ENNReal.ofReal_mul (by positivity)]
        ring
      · have hnot : (h, τ) ∉ S := fun h' ↦ hgt (by linarith [h'.2])
        dsimp only [F]
        rw [indicator_of_notMem hnot, indicator_of_notMem (show h ∉ B from hgt)]
    rw [hslice]
    have htail := lintegral_norm_rpow_neg_gt_le (E := E) (α := 1 / 2) (a := τ / 2)
      (by norm_num) (by positivity)
    calc
      ENNReal.ofReal (6 * (2 : ℝ) ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal (τ ^ (1 / 2 : ℝ) * G τ x ^ 2) *
          ∫⁻ h in B, ENNReal.ofReal (‖h‖ ^ (-((n : ℝ) + 1 / 2)))
          ≤ ENNReal.ofReal (6 * (2 : ℝ) ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal (τ ^ (1 / 2 : ℝ) * G τ x ^ 2) *
            (ENNReal.ofReal (K1 * (τ / 2) ^ (-(1 / 2 : ℝ))) * (volume : Measure E) (ball 0 1)) := by
          gcongr
      _ = ENNReal.ofReal (12 * K1 * wBall) * ENNReal.ofReal (G τ x ^ 2) := by
          rw [hw_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hcancel : τ ^ (1 / 2 : ℝ) * (τ / 2) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.div_rpow hτpos.le (by norm_num), Real.rpow_neg hτpos.le,
              Real.rpow_neg (by norm_num), div_inv_eq_mul]
            field_simp [(Real.rpow_pos_of_pos hτpos (1 / 2 : ℝ)).ne']
          have h2half : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
            rw [← Real.rpow_add two_pos]; norm_num
          calc
            6 * (2 : ℝ) ^ (1 / 2 : ℝ) * (τ ^ (1 / 2 : ℝ) * G τ x ^ 2) *
                (K1 * (τ / 2) ^ (-(1 / 2 : ℝ)) * wBall)
                = 6 * ((2 : ℝ) ^ (1 / 2 : ℝ) *
                    (τ ^ (1 / 2 : ℝ) * (τ / 2) ^ (-(1 / 2 : ℝ)))) * K1 * wBall * G τ x ^ 2 := by
                ring
            _ = 6 * ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) * K1 * wBall * G τ x ^ 2 := by
                rw [hcancel]
            _ = 12 * K1 * wBall * G τ x ^ 2 := by rw [h2half]; ring
  calc
    (∫⁻ x : E, ∫⁻ h : E,
        ENNReal.ofReal (6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖h‖ ^ (-((n : ℝ) + 1 / 2))) *
          ∫⁻ τ in Ioo (0 : ℝ) (2 * ‖h‖), ENNReal.ofReal (τ ^ (1 / 2 : ℝ) * G τ x ^ 2))
        ≤ ∫⁻ x : E, ENNReal.ofReal (12 * K1 * wBall) *
            ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (G τ x ^ 2) := lintegral_mono hinner
    _ = ENNReal.ofReal (12 * K1 * wBall) *
          ∫⁻ x : E, ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (G τ x ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Tonelli bound for the horizontal term in the half-space trace inequality. -/
private theorem lintegral_horizontal_term_le {G : ℝ → E → ℝ}
    (hG : Continuous (fun p : ℝ × E ↦ G p.1 p.2))
    (hfin : ∀ t : ℝ, (∫⁻ x : E, ENNReal.ofReal (G t x ^ 2)) ≠ ⊤) :
    let n := finrank ℝ E
    let wBall : ℝ := ((volume : Measure E) (ball 0 1)).toReal
    (∫⁻ x : E, ∫⁻ h : E,
      ENNReal.ofReal (3 * ‖h‖ ^ (-(n : ℝ))) *
        ∫⁻ t in Ioc ‖h‖ (2 * ‖h‖), ∫⁻ s in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (G t (x + s • h) ^ 2)) ≤
      ENNReal.ofReal (3 * (2 : ℝ) ^ n * wBall) *
        ∫⁻ x : E, ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (G τ x ^ 2) := by
  intro n wBall
  have hw_eq : (volume : Measure E) (ball 0 1) = ENNReal.ofReal wBall :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hw_nn : 0 ≤ wBall := ENNReal.toReal_nonneg
  have hG_meas : Measurable (fun p : ℝ × E ↦ ENNReal.ofReal (G p.1 p.2 ^ 2)) :=
    (hG.pow 2).measurable.ennreal_ofReal
  let T3 : E × E → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (3 * ‖p.2‖ ^ (-(n : ℝ))) *
      ∫⁻ t in Ioc ‖p.2‖ (2 * ‖p.2‖), ∫⁻ s in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (G t (p.1 + s • p.2) ^ 2)
  have hT3_meas : Measurable T3 := by
    have hpre : Measurable (fun p : E × E ↦ ENNReal.ofReal (3 * ‖p.2‖ ^ (-(n : ℝ)))) :=
      (measurable_const.mul
        ((continuous_norm.comp continuous_snd).measurable.pow_const _)).ennreal_ofReal
    have hs_inner : Measurable (fun q : (E × E) × ℝ ↦
        ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (G q.2 (q.1.1 + s • q.1.2) ^ 2)) := by
      have hf : Measurable (fun r : ((E × E) × ℝ) × ℝ ↦
          ENNReal.ofReal (G r.1.2 (r.1.1.1 + r.2 • r.1.1.2) ^ 2)) :=
        ((hG.comp ((continuous_snd.comp continuous_fst).prodMk
          ((continuous_fst.comp (continuous_fst.comp continuous_fst)).add
            (continuous_snd.smul
              (continuous_snd.comp (continuous_fst.comp continuous_fst)))))).pow 2).measurable
          |>.ennreal_ofReal
      exact hf.lintegral_prod_right'
    have hset_t : MeasurableSet {q : (E × E) × ℝ | ‖q.1.2‖ < q.2 ∧ q.2 ≤ 2 * ‖q.1.2‖} :=
      (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_fst))
        continuous_snd).measurableSet.inter
        (isClosed_le continuous_snd
          (continuous_const.mul
            (continuous_norm.comp (continuous_snd.comp continuous_fst)))).measurableSet
    have ht_outer : Measurable (fun p : E × E ↦
        ∫⁻ t : ℝ, {q : (E × E) × ℝ | ‖q.1.2‖ < q.2 ∧ q.2 ≤ 2 * ‖q.1.2‖}.indicator
          (fun q ↦ ∫⁻ s in Ioc (0 : ℝ) 1,
            ENNReal.ofReal (G q.2 (q.1.1 + s • q.1.2) ^ 2)) (p, t)) :=
      (hs_inner.indicator hset_t).lintegral_prod_right'
    have hfun : T3 = fun p ↦ ENNReal.ofReal (3 * ‖p.2‖ ^ (-(n : ℝ))) *
        ∫⁻ t : ℝ, {q : (E × E) × ℝ | ‖q.1.2‖ < q.2 ∧ q.2 ≤ 2 * ‖q.1.2‖}.indicator
          (fun q ↦ ∫⁻ s in Ioc (0 : ℝ) 1,
            ENNReal.ofReal (G q.2 (q.1.1 + s • q.1.2) ^ 2)) (p, t) := by
      ext ⟨x, h⟩
      dsimp only [T3]
      congr 1
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Ioc ‖h‖ (2 * ‖h‖)
      · rw [indicator_of_mem ht,
          indicator_of_mem (show ((x, h), t) ∈ {q : (E × E) × ℝ | ‖q.1.2‖ < q.2 ∧ q.2 ≤ 2 * ‖q.1.2‖}
            from ht)]
      · rw [indicator_of_notMem ht,
          indicator_of_notMem (show ((x, h), t) ∉
            {q : (E × E) × ℝ | ‖q.1.2‖ < q.2 ∧ q.2 ≤ 2 * ‖q.1.2‖} from ht)]
    rw [hfun]
    exact hpre.mul ht_outer
  change (∫⁻ x : E, ∫⁻ h : E, T3 (x, h)) ≤ _
  rw [lintegral_lintegral_swap hT3_meas.aemeasurable]
  have hinner_h (h : E) :
      (∫⁻ x : E, T3 (x, h)) =
        ENNReal.ofReal (3 * ‖h‖ ^ (-(n : ℝ))) *
          ∫⁻ t in Ioc ‖h‖ (2 * ‖h‖), ∫⁻ x : E, ENNReal.ofReal (G t x ^ 2) := by
    dsimp only [T3]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hxt_meas : Measurable (fun p : E × ℝ ↦
        ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (G p.2 (p.1 + s • h) ^ 2)) := by
      have hf : Measurable (fun q : (E × ℝ) × ℝ ↦
          ENNReal.ofReal (G q.1.2 (q.1.1 + q.2 • h) ^ 2)) :=
        ((hG.comp ((continuous_snd.comp continuous_fst).prodMk
          ((continuous_fst.comp continuous_fst).add
            (continuous_snd.smul continuous_const)))).pow 2).measurable.ennreal_ofReal
      exact hf.lintegral_prod_right'
    rw [lintegral_lintegral_swap hxt_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    have hxs_meas : Measurable (fun p : E × ℝ ↦ ENNReal.ofReal (G t (p.1 + p.2 • h) ^ 2)) :=
      ((hG.comp (continuous_const.prodMk
        (continuous_fst.add (continuous_snd.smul continuous_const)))).pow 2).measurable
        |>.ennreal_ofReal
    rw [lintegral_lintegral_swap hxs_meas.aemeasurable]
    have hconst :
        (∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x : E, ENNReal.ofReal (G t (x + s • h) ^ 2)) =
          ∫⁻ _ in Ioc (0 : ℝ) 1, ∫⁻ x : E, ENNReal.ofReal (G t x ^ 2) :=
      setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦
        lintegral_add_right_eq_self (fun x : E ↦ ENNReal.ofReal (G t x ^ 2)) (s • h)
    rw [hconst, setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  let SH : Set (E × ℝ) := {p : E × ℝ | 0 < ‖p.1‖ ∧ ‖p.1‖ < p.2 ∧ p.2 ≤ 2 * ‖p.1‖}
  let H : E × ℝ → ℝ≥0∞ :=
    SH.indicator fun p ↦
      ENNReal.ofReal (3 * ‖p.1‖ ^ (-(n : ℝ))) * ∫⁻ x : E, ENNReal.ofReal (G p.2 x ^ 2)
  have hH_meas : Measurable H := by
    have hs : MeasurableSet SH :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).measurableSet.inter
        ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_snd).measurableSet.inter
          (isClosed_le continuous_snd
            (continuous_const.mul (continuous_norm.comp continuous_fst))).measurableSet)
    have hf1 : Measurable (fun p : E × ℝ ↦ ENNReal.ofReal (3 * ‖p.1‖ ^ (-(n : ℝ)))) :=
      (measurable_const.mul
        ((continuous_norm.comp continuous_fst).measurable.pow_const _)).ennreal_ofReal
    have hf2 : Measurable (fun p : E × ℝ ↦ ∫⁻ x : E, ENNReal.ofReal (G p.2 x ^ 2)) :=
      hG_meas.lintegral_prod_right'.comp continuous_snd.measurable
    exact (hf1.mul hf2).indicator hs
  have hrew : (∫⁻ h : E, ∫⁻ x : E, T3 (x, h)) = ∫⁻ h : E, ∫⁻ t in Ioi (0 : ℝ), H (h, t) := by
    refine lintegral_congr fun h ↦ ?_
    rw [hinner_h h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Ioc ‖h‖ (2 * ‖h‖)
    · have hpos : 0 < ‖h‖ := by linarith [ht.1, ht.2]
      have ht0 : t ∈ Ioi (0 : ℝ) := hpos.trans ht.1
      rw [indicator_of_mem ht, indicator_of_mem ht0]
      dsimp only [H]
      rw [indicator_of_mem (show (h, t) ∈ SH from ⟨hpos, ht.1, ht.2⟩)]
    · rw [indicator_of_notMem ht]
      by_cases ht0 : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem ht0]
        have hnot : (h, t) ∉ SH := fun hp ↦ ht ⟨hp.2.1, hp.2.2⟩
        dsimp only [H]
        rw [indicator_of_notMem hnot]
      · rw [indicator_of_notMem ht0]
  have hswapH : (∫⁻ h : E, ∫⁻ t in Ioi (0 : ℝ), H (h, t)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ h : E, H (h, t) :=
    lintegral_lintegral_swap (μ := (volume : Measure E)) (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun h t ↦ H (h, t)) hH_meas.aemeasurable
  have hswapG : (∫⁻ x : E, ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (G τ x ^ 2)) =
      ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ x : E, ENNReal.ofReal (G τ x ^ 2) :=
    lintegral_lintegral_swap (μ := (volume : Measure E)) (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun x τ ↦ ENNReal.ofReal (G τ x ^ 2)) (hG_meas.comp measurable_swap).aemeasurable
  rw [hrew, hswapH, hswapG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ ?_)
  have htpos : 0 < t := ht
  let A : Set E := {h : E | t / 2 ≤ ‖h‖ ∧ ‖h‖ ≤ t}
  have hAm : MeasurableSet A :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hsub_ann : ∀ h : E, (0 < ‖h‖ ∧ ‖h‖ < t ∧ t ≤ 2 * ‖h‖) → h ∈ A :=
    fun h hh ↦ ⟨by linarith, hh.2.1.le⟩
  calc
    (∫⁻ h : E, H (h, t))
        ≤ ∫⁻ h in A,
            ENNReal.ofReal 3 * ENNReal.ofReal (‖h‖ ^ (-(n : ℝ))) *
              ∫⁻ x : E, ENNReal.ofReal (G t x ^ 2) := by
        rw [← lintegral_indicator hAm]
        refine lintegral_mono fun h ↦ ?_
        by_cases hh : (h, t) ∈ SH
        · dsimp only [H]
          rw [indicator_of_mem hh, indicator_of_mem (hsub_ann h hh),
            ENNReal.ofReal_mul (by norm_num)]
        · dsimp only [H]
          rw [indicator_of_notMem hh]
          exact zero_le
    _ = ENNReal.ofReal 3 *
          (∫⁻ h in A, ENNReal.ofReal (‖h‖ ^ (-(n : ℝ)))) *
          ∫⁻ x : E, ENNReal.ofReal (G t x ^ 2) := by
        rw [lintegral_mul_const' _ _ (hfin t), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal ((2 : ℝ) ^ n) * (volume : Measure E) (ball 0 1)) *
          ∫⁻ x : E, ENNReal.ofReal (G t x ^ 2) := by
        gcongr; exact lintegral_norm_rpow_neg_annulus_le htpos
    _ = ENNReal.ofReal (3 * (2 : ℝ) ^ n * wBall) * ∫⁻ x : E, ENNReal.ofReal (G t x ^ 2) := by
        rw [hw_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise `ℝ≥0∞` Gagliardo difference-quotient upper bound for any function satisfying
vertical and horizontal gradient integral bounds with continuous majorant `G`. -/
private theorem quotient_le_of_vert_horiz {f : ℝ → E → ℝ} {G : ℝ → E → ℝ}
    (hG : Continuous (fun p : ℝ × E ↦ G p.1 p.2))
    (hvert : ∀ (y : E) {t R : ℝ}, 0 ≤ t → t ≤ R → |f t y - f 0 y| ≤ ∫ τ in Ioo (0 : ℝ) R, G τ y)
    (hhoriz : ∀ (t : ℝ) (x h : E),
      |f t (x + h) - f t x| ≤ ‖h‖ * ∫ s in Ioc (0 : ℝ) 1, G t (x + s • h))
    (x h : E) :
    let n := finrank ℝ E
    ENNReal.ofReal ((f 0 (x + h) - f 0 x) ^ 2 / ‖h‖ ^ (n + 1)) ≤
      ENNReal.ofReal (6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖h‖ ^ (-((n : ℝ) + 1 / 2))) *
        (∫⁻ τ in Ioo (0 : ℝ) (2 * ‖h‖), ENNReal.ofReal (τ ^ (1 / 2 : ℝ) * G τ (x + h) ^ 2)) +
      ENNReal.ofReal (6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖h‖ ^ (-((n : ℝ) + 1 / 2))) *
        (∫⁻ τ in Ioo (0 : ℝ) (2 * ‖h‖), ENNReal.ofReal (τ ^ (1 / 2 : ℝ) * G τ x ^ 2)) +
      ENNReal.ofReal (3 * ‖h‖ ^ (-(n : ℝ))) *
        ∫⁻ t in Ioc ‖h‖ (2 * ‖h‖), ∫⁻ s in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (G t (x + s • h) ^ 2) := by
  intro n
  rcases eq_or_lt_of_le (norm_nonneg h) with h0 | hpos
  · have : ‖h‖ ^ (n + 1) = 0 := by rw [← h0, zero_pow (Nat.succ_ne_zero n)]
    simp [this]
  · have hle := diff_sq_le_of_vert_horiz hG hvert hhoriz x h hpos
    have hdiv := div_le_div_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ ‖h‖ ^ (n + 1))
    have hpow1 : 3 * (2 * (2 * ‖h‖) ^ (1 / 2 : ℝ)) / ‖h‖ ^ (n + 1) =
        6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖h‖ ^ (-((n : ℝ) + 1 / 2)) := by
      rw [Real.mul_rpow (by norm_num) hpos.le, ← Real.rpow_natCast ‖h‖ (n + 1),
        Nat.cast_add, Nat.cast_one]
      calc
        3 * (2 * ((2 : ℝ) ^ (1 / 2 : ℝ) * ‖h‖ ^ (1 / 2 : ℝ))) / ‖h‖ ^ ((n : ℝ) + 1)
            = 6 * (2 : ℝ) ^ (1 / 2 : ℝ) * (‖h‖ ^ (1 / 2 : ℝ) / ‖h‖ ^ ((n : ℝ) + 1)) := by ring
        _ = 6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖h‖ ^ ((1 / 2 : ℝ) - ((n : ℝ) + 1)) := by
            rw [← Real.rpow_sub hpos]
        _ = 6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖h‖ ^ (-((n : ℝ) + 1 / 2)) := by congr 2; ring
    have hpow3 : 3 * ‖h‖ / ‖h‖ ^ (n + 1) = 3 * ‖h‖ ^ (-(n : ℝ)) := by
      rw [pow_succ, Real.rpow_neg hpos.le, Real.rpow_natCast]
      field_simp [hpos.ne', pow_ne_zero n hpos.ne']
    have hIoo_eq (y : E) :
        ENNReal.ofReal (∫ τ in Ioo (0 : ℝ) (2 * ‖h‖), τ ^ (1 / 2 : ℝ) * G τ y ^ 2) =
          ∫⁻ τ in Ioo (0 : ℝ) (2 * ‖h‖), ENNReal.ofReal (τ ^ (1 / 2 : ℝ) * G τ y ^ 2) := by
      have hc : ContinuousOn (fun τ : ℝ ↦ τ ^ (1 / 2 : ℝ) * G τ y ^ 2) (Icc 0 (2 * ‖h‖)) :=
        (ContinuousOn.rpow_const continuousOn_id (fun _ _ ↦ Or.inr (by norm_num))).mul
          ((hG.comp (continuous_id.prodMk continuous_const)).continuousOn.pow 2)
      exact ofReal_integral_eq_lintegral_ofReal
        (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦
          mul_nonneg (Real.rpow_nonneg hτ.1.le _) (sq_nonneg _))
    have h3_eq : ENNReal.ofReal (∫ t in Ioc ‖h‖ (2 * ‖h‖),
          ∫ s in Ioc (0 : ℝ) 1, G t (x + s • h) ^ 2) =
        ∫⁻ t in Ioc ‖h‖ (2 * ‖h‖),
          ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (G t (x + s • h) ^ 2) := by
      have hG_ts : Continuous (fun p : ℝ × ℝ ↦ G p.1 (x + p.2 • h) ^ 2) :=
        (hG.comp (continuous_fst.prodMk
          (continuous_const.add (continuous_snd.smul continuous_const)))).pow 2
      have hintP := integrable_Ioc_prod_Ioc_of_continuous hG_ts ‖h‖ (2 * ‖h‖) 0 1
      rw [ofReal_integral_eq_lintegral_ofReal hintP.integral_prod_left
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      have hct : Continuous (fun s : ℝ ↦ G t (x + s • h) ^ 2) :=
        hG_ts.comp (continuous_const.prodMk continuous_id)
      exact ofReal_integral_eq_lintegral_ofReal
        (hct.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    set c1 : ℝ := 6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖h‖ ^ (-((n : ℝ) + 1 / 2))
    set c3 : ℝ := 3 * ‖h‖ ^ (-(n : ℝ))
    have hc1_nn : 0 ≤ c1 := by positivity
    have hc3_nn : 0 ≤ c3 := by positivity
    set I1 := ∫ τ in Ioo (0 : ℝ) (2 * ‖h‖), τ ^ (1 / 2 : ℝ) * G τ (x + h) ^ 2
    set I2 := ∫ τ in Ioo (0 : ℝ) (2 * ‖h‖), τ ^ (1 / 2 : ℝ) * G τ x ^ 2
    set I3 := ∫ t in Ioc ‖h‖ (2 * ‖h‖), ∫ s in Ioc (0 : ℝ) 1, G t (x + s • h) ^ 2
    have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦
      mul_nonneg (Real.rpow_nonneg hτ.1.le _) (sq_nonneg _)
    have hI2_nn : 0 ≤ I2 := setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦
      mul_nonneg (Real.rpow_nonneg hτ.1.le _) (sq_nonneg _)
    have hI3_nn : 0 ≤ I3 := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
    have hrew : (3 * (2 * (2 * ‖h‖) ^ (1 / 2 : ℝ) * I1) +
        3 * (2 * (2 * ‖h‖) ^ (1 / 2 : ℝ) * I2) + 3 * (‖h‖ * I3)) / ‖h‖ ^ (n + 1) =
        c1 * I1 + c1 * I2 + c3 * I3 := by
      rw [← hpow1, ← hpow3]; ring
    calc
      ENNReal.ofReal ((f 0 (x + h) - f 0 x) ^ 2 / ‖h‖ ^ (n + 1))
          ≤ ENNReal.ofReal (c1 * I1 + c1 * I2 + c3 * I3) :=
          ENNReal.ofReal_le_ofReal (hdiv.trans_eq hrew)
      _ = _ := by
          rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hc1_nn hI1_nn)
                (mul_nonneg hc1_nn hI2_nn)) (mul_nonneg hc3_nn hI3_nn),
            ENNReal.ofReal_add (mul_nonneg hc1_nn hI1_nn) (mul_nonneg hc1_nn hI2_nn),
            ENNReal.ofReal_mul hc1_nn, ENNReal.ofReal_mul hc1_nn, ENNReal.ofReal_mul hc3_nn,
            hIoo_eq (x + h), hIoo_eq x, h3_eq]

/-- Horizontal slice finiteness of `‖∇φ(t, ·)‖^2` for a test function. -/
private theorem testFunction_slice_lintegral_ne_top
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) (t : ℝ) :
    (∫⁻ x : E, ENNReal.ofReal (‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, x))‖ ^ 2)) ≠
      ⊤ := by
  have hφ_c1 : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) := φ.contDiff.of_le (by simp)
  have hG_cont : Continuous (fun p : ℝ × E ↦
      ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (p.1, p.2))‖) :=
    ((InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm.continuous.comp
      (hφ_c1.continuous_fderiv one_ne_zero)).norm.comp continuous_toLp_prod
  have hct : Continuous (fun x : E ↦
      ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, x))‖ ^ 2) :=
    (hG_cont.comp (continuous_const.prodMk continuous_id)).pow 2
  have hcs : HasCompactSupport (fun x : E ↦
      ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, x))‖ ^ 2) := by
    have hgrad_cs : HasCompactSupport (∇ (φ : WithLp 2 (ℝ × E) → ℝ)) :=
      (φ.hasCompactSupport.fderiv ℝ).comp_left (map_zero _)
    have hcomp_slice : IsCompact ((fun x : E ↦ WithLp.toLp 2 (t, x)) ⁻¹'
        tsupport (∇ (φ : WithLp 2 (ℝ × E) → ℝ))) := by
      have hcl : IsClosed ((fun x : E ↦ WithLp.toLp 2 (t, x)) ⁻¹'
          tsupport (∇ (φ : WithLp 2 (ℝ × E) → ℝ))) :=
        (isClosed_tsupport _).preimage
          (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id))
      have hbdd : Bornology.IsBounded ((fun x : E ↦ WithLp.toLp 2 (t, x)) ⁻¹'
          tsupport (∇ (φ : WithLp 2 (ℝ × E) → ℝ))) := by
        obtain ⟨R, hR⟩ := hgrad_cs.isCompact.isBounded.subset_closedBall 0
        refine isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx ↦ ?_⟩
        have hmem := hR hx
        rw [mem_closedBall_zero_iff] at hmem
        exact (WithLp.norm_snd_le (x := WithLp.toLp 2 (t, x))).trans hmem
      exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hcl, hbdd⟩
    refine HasCompactSupport.of_support_subset_isCompact hcomp_slice fun x hx ↦ ?_
    have hne : ∇ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (t, x)) ≠ 0 := by
      intro h0; exact hx (by simp [h0])
    exact subset_tsupport _ hne
  exact (hct.integrable_of_hasCompactSupport hcs).lintegral_lt_top.ne

/-- Double lower Lebesgue integral of a sum of three functions, the first two jointly measurable. -/
private theorem lintegral_lintegral_add_three {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {F₁ F₂ F₃ : α → α → ℝ≥0∞}
    (h1 : Measurable (Function.uncurry F₁)) (h2 : Measurable (Function.uncurry F₂)) :
    (∫⁻ x, ∫⁻ y, (F₁ x y + F₂ x y + F₃ x y) ∂μ ∂μ) =
      (∫⁻ x, ∫⁻ y, F₁ x y ∂μ ∂μ) + (∫⁻ x, ∫⁻ y, F₂ x y ∂μ ∂μ) +
        (∫⁻ x, ∫⁻ y, F₃ x y ∂μ ∂μ) := by
  have hinner (x : α) :
      (∫⁻ y, (F₁ x y + F₂ x y + F₃ x y) ∂μ) =
        (∫⁻ y, F₁ x y ∂μ) + (∫⁻ y, F₂ x y ∂μ) + (∫⁻ y, F₃ x y ∂μ) := by
    have h1x : Measurable (F₁ x) := h1.comp (measurable_const.prodMk measurable_id)
    have h2x : Measurable (F₂ x) := h2.comp (measurable_const.prodMk measurable_id)
    have h12x : Measurable (fun y ↦ F₁ x y + F₂ x y) := h1x.add h2x
    rw [lintegral_add_left h12x, lintegral_add_left h1x]
  simp_rw [hinner]
  have h1m : Measurable (fun x ↦ ∫⁻ y, F₁ x y ∂μ) := h1.lintegral_prod_right'
  have h2m : Measurable (fun x ↦ ∫⁻ y, F₂ x y ∂μ) := h2.lintegral_prod_right'
  have h12m : Measurable (fun x ↦ (∫⁻ y, F₁ x y ∂μ) + ∫⁻ y, F₂ x y ∂μ) := h1m.add h2m
  rw [lintegral_add_left h12m, lintegral_add_left h1m]

/-- Abstract half-space Gagliardo integral bound for any function satisfying vertical and
horizontal gradient integral bounds with continuous majorant `G`. -/
private theorem gagliardo_lintegral_le_of_vert_horiz {f : ℝ → E → ℝ} {G : ℝ → E → ℝ}
    (hf0 : Continuous (f 0)) (hG : Continuous (fun p : ℝ × E ↦ G p.1 p.2))
    (hvert : ∀ (y : E) {t R : ℝ}, 0 ≤ t → t ≤ R → |f t y - f 0 y| ≤ ∫ τ in Ioo (0 : ℝ) R, G τ y)
    (hhoriz : ∀ (t : ℝ) (x h : E),
      |f t (x + h) - f t x| ≤ ‖h‖ * ∫ s in Ioc (0 : ℝ) 1, G t (x + s • h))
    (hfin : ∀ t : ℝ, (∫⁻ x : E, ENNReal.ofReal (G t x ^ 2)) ≠ ⊤) :
    let n := finrank ℝ E
    let wBall : ℝ := ((volume : Measure E) (ball 0 1)).toReal
    let K1 : ℝ := (2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
    (∫⁻ z : E × E,
      ENNReal.ofReal ((f 0 z.1 - f 0 z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))
        ∂((volume : Measure E).prod volume)) ≤
    ENNReal.ofReal ((24 * K1 + 3 * (2 : ℝ) ^ n) * wBall) *
      ∫⁻ x : E, ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (G τ x ^ 2) := by
  intro n wBall K1
  have hK1_pos : 0 < K1 :=
    div_pos (by positivity)
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)))
  have hw_nn : 0 ≤ wBall := ENNReal.toReal_nonneg
  have hchange :
      (∫⁻ z : E × E,
        ENNReal.ofReal ((f 0 z.1 - f 0 z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))
          ∂((volume : Measure E).prod volume)) =
      ∫⁻ x : E, ∫⁻ h : E,
        ENNReal.ofReal ((f 0 (x + h) - f 0 x) ^ 2 / ‖h‖ ^ (n + 1)) := by
    have hmeas_q : Measurable (fun z : E × E ↦
        ENNReal.ofReal ((f 0 z.1 - f 0 z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))) :=
      (((((hf0.comp continuous_fst).sub (hf0.comp continuous_snd)).pow 2).measurable).div
        (((continuous_fst.sub continuous_snd).norm).pow (n + 1)).measurable).ennreal_ofReal
    rw [lintegral_prod_symm _ hmeas_q.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    simpa only [add_sub_cancel_left] using
      (lintegral_add_left_eq_self (fun y : E ↦
        ENNReal.ofReal ((f 0 y - f 0 x) ^ 2 / ‖y - x‖ ^ (n + 1))) x).symm
  set Ehalf : ℝ≥0∞ := ∫⁻ x : E, ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (G τ x ^ 2)
  let T1 : E → E → ℝ≥0∞ := fun x h ↦
    ENNReal.ofReal (6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖h‖ ^ (-((n : ℝ) + 1 / 2))) *
      ∫⁻ τ in Ioo (0 : ℝ) (2 * ‖h‖), ENNReal.ofReal (τ ^ (1 / 2 : ℝ) * G τ (x + h) ^ 2)
  let T2 : E → E → ℝ≥0∞ := fun x h ↦
    ENNReal.ofReal (6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖h‖ ^ (-((n : ℝ) + 1 / 2))) *
      ∫⁻ τ in Ioo (0 : ℝ) (2 * ‖h‖), ENNReal.ofReal (τ ^ (1 / 2 : ℝ) * G τ x ^ 2)
  let T3 : E → E → ℝ≥0∞ := fun x h ↦
    ENNReal.ofReal (3 * ‖h‖ ^ (-(n : ℝ))) *
      ∫⁻ t in Ioc ‖h‖ (2 * ‖h‖), ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (G t (x + s • h) ^ 2)
  have hT1_meas : Measurable (Function.uncurry T1) := by
    have hpre : Measurable (fun p : E × E ↦
        ENNReal.ofReal (6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖p.2‖ ^ (-((n : ℝ) + 1 / 2)))) :=
      (measurable_const.mul
        ((continuous_norm.comp continuous_snd).measurable.pow_const _)).ennreal_ofReal
    let S1 : Set ((E × E) × ℝ) := {q : (E × E) × ℝ | 0 < q.2 ∧ q.2 < 2 * ‖q.1.2‖}
    have hs : MeasurableSet S1 :=
      (isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd
          (continuous_const.mul
            (continuous_norm.comp (continuous_snd.comp continuous_fst)))).measurableSet
    have hf : Measurable (fun q : (E × E) × ℝ ↦
        ENNReal.ofReal (q.2 ^ (1 / 2 : ℝ) * G q.2 (q.1.1 + q.1.2) ^ 2)) :=
      ((continuous_snd.measurable.pow_const _).mul
        ((hG.comp (continuous_snd.prodMk
          ((continuous_fst.comp continuous_fst).add
            (continuous_snd.comp continuous_fst)))).pow 2).measurable).ennreal_ofReal
    have hfun : Function.uncurry T1 = fun p : E × E ↦
        ENNReal.ofReal (6 * (2 : ℝ) ^ (1 / 2 : ℝ) * ‖p.2‖ ^ (-((n : ℝ) + 1 / 2))) *
          ∫⁻ τ : ℝ, S1.indicator
            (fun q ↦ ENNReal.ofReal (q.2 ^ (1 / 2 : ℝ) * G q.2 (q.1.1 + q.1.2) ^ 2)) (p, τ) := by
      ext ⟨x, h⟩
      dsimp only [Function.uncurry_apply_pair, T1]
      congr 1
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun τ ↦ ?_
      by_cases hτ : τ ∈ Ioo (0 : ℝ) (2 * ‖h‖)
      · rw [indicator_of_mem hτ, indicator_of_mem (show ((x, h), τ) ∈ S1 from hτ)]
      · rw [indicator_of_notMem hτ, indicator_of_notMem (show ((x, h), τ) ∉ S1 from hτ)]
    rw [hfun]
    exact hpre.mul (hf.indicator hs).lintegral_prod_right'
  have hT2_meas : Measurable (Function.uncurry T2) := by
    have hshift : Function.uncurry T2 =
        (Function.uncurry T1) ∘ (fun p : E × E ↦ (p.1 - p.2, p.2)) := by
      ext ⟨x, h⟩; simp [T1, T2]
    rw [hshift]
    exact hT1_meas.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd).measurable
  have hT1_eq_T2 : (∫⁻ x : E, ∫⁻ h : E, T1 x h) = ∫⁻ x : E, ∫⁻ h : E, T2 x h := by
    rw [lintegral_lintegral_swap hT1_meas.aemeasurable,
      lintegral_lintegral_swap hT2_meas.aemeasurable]
    refine lintegral_congr fun h ↦ ?_
    simpa [T1, T2] using lintegral_add_right_eq_self (fun x : E ↦ T2 x h) h
  have hT2_bound := lintegral_vertical_term_le hG
  have hT3_bound := lintegral_horizontal_term_le hG hfin
  rw [hchange]
  calc
    (∫⁻ x : E, ∫⁻ h : E, ENNReal.ofReal ((f 0 (x + h) - f 0 x) ^ 2 / ‖h‖ ^ (n + 1)))
        ≤ ∫⁻ x : E, ∫⁻ h : E, (T1 x h + T2 x h + T3 x h) :=
        lintegral_mono fun x ↦ lintegral_mono fun h ↦
          quotient_le_of_vert_horiz hG hvert hhoriz x h
    _ = (∫⁻ x : E, ∫⁻ h : E, T1 x h) + (∫⁻ x : E, ∫⁻ h : E, T2 x h) +
          (∫⁻ x : E, ∫⁻ h : E, T3 x h) :=
        lintegral_lintegral_add_three hT1_meas hT2_meas
    _ ≤ ENNReal.ofReal (12 * K1 * wBall) * Ehalf +
          ENNReal.ofReal (12 * K1 * wBall) * Ehalf +
          ENNReal.ofReal (3 * (2 : ℝ) ^ n * wBall) * Ehalf := by
        rw [hT1_eq_T2]
        exact add_le_add (add_le_add hT2_bound hT2_bound) hT3_bound
    _ = ENNReal.ofReal ((24 * K1 + 3 * (2 : ℝ) ^ n) * wBall) * Ehalf := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring

/-- Half-space $H^{1/2}$ trace estimate for test functions on `ℝ × E`. -/
private theorem gagliardoSeminorm_ofTestFunction_le :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      ∫⁻ z : E × E,
        ENNReal.ofReal ((φ (WithLp.toLp 2 (0, z.1)) - φ (WithLp.toLp 2 (0, z.2))) ^ 2 /
          ‖z.1 - z.2‖ ^ (finrank ℝ E + 1)) ∂((volume : Measure E).prod volume) ≤
      ENNReal.ofReal (C ^ 2) *
        ∫⁻ w in normalHalfSpace (E := E) 0,
          ENNReal.ofReal (‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) w‖ ^ 2) := by
  set n : ℕ := finrank ℝ E
  set wBall : ℝ := ((volume : Measure E) (ball 0 1)).toReal
  set K1 : ℝ := (2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
  have hK1_pos : 0 < K1 :=
    div_pos (by positivity)
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)))
  have hw_nn : 0 ≤ wBall := ENNReal.toReal_nonneg
  set Csq : ℝ := (24 * K1 + 3 * (2 : ℝ) ^ n) * wBall + 1
  have hCsq_pos : 0 < Csq := by positivity
  refine ⟨Real.sqrt Csq, Real.sqrt_pos.mpr hCsq_pos, fun φ ↦ ?_⟩
  rw [Real.sq_sqrt hCsq_pos.le]
  let f : ℝ → E → ℝ := fun τ y ↦ φ (WithLp.toLp 2 (τ, y))
  let G : ℝ → E → ℝ := fun τ y ↦ ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (τ, y))‖
  have hφ_c1 : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) := φ.contDiff.of_le (by simp)
  have hf0_cont : Continuous (f 0) :=
    φ.continuous.comp (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id))
  have hG_cont : Continuous (fun p : ℝ × E ↦ G p.1 p.2) :=
    ((InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm.continuous.comp
      (hφ_c1.continuous_fderiv one_ne_zero)).norm.comp continuous_toLp_prod
  have hG_meas : Measurable (fun p : ℝ × E ↦ ENNReal.ofReal (G p.1 p.2 ^ 2)) :=
    (hG_cont.pow 2).measurable.ennreal_ofReal
  have hE_half :
      (∫⁻ x : E, ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (G τ x ^ 2)) =
      ∫⁻ w in normalHalfSpace (E := E) 0,
        ENNReal.ofReal (‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) w‖ ^ 2) := by
    have hswap : (∫⁻ x : E, ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (G τ x ^ 2)) =
        ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ x : E, ENNReal.ofReal (G τ x ^ 2) :=
      lintegral_lintegral_swap (μ := (volume : Measure E)) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x τ ↦ ENNReal.ofReal (G τ x ^ 2)) (hG_meas.comp measurable_swap).aemeasurable
    rw [hswap, ← lintegral_prod _ hG_meas.aemeasurable]
    have hpre : WithLp.toLp 2 ⁻¹' (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
        Ioi (0 : ℝ) ×ˢ (univ : Set E) := by
      ext ⟨τ, x⟩; simp [mem_normalHalfSpace]
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toHomeomorph.toMeasurableEquiv
    have hmp := (WithLp.volume_preserving_toLp ℝ E).setLIntegral_comp_preimage_emb
      e.measurableEmbedding
      (fun w ↦ ENNReal.ofReal (‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) w‖ ^ 2))
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
    rw [← hmp, hpre, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hmain := gagliardo_lintegral_le_of_vert_horiz hf0_cont hG_cont
    (fun y _ _ ht0 htR ↦ testFunction_vert_le φ y ht0 htR)
    (fun t x h ↦ testFunction_horiz_le φ t x h)
    (testFunction_slice_lintegral_ne_top φ)
  rw [← hE_half]
  exact hmain.trans (by gcongr; linarith)

/-- Half-space squared gradient norm identity for a restricted test function. -/
private theorem lintegral_gradient_sq_ofTestFunction_le
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    (∫⁻ w in normalHalfSpace (E := E) 0,
      ENNReal.ofReal (‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) w‖ ^ 2)) ≤
      ENNReal.ofReal (‖W1p.restrictL (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := 2)
        (le_top (a := normalHalfSpace (E := E) 0))
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2) := by
  let R := W1p.restrictL (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := 2)
    (le_top (a := normalHalfSpace (E := E) 0))
  have hgrad_ae :
      W1p.gradient (R (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =ᵐ[
        volume.restrict (normalHalfSpace (E := E) 0)]
        ∇ (φ : WithLp 2 (ℝ × E) → ℝ) := by
    apply (W1p.gradient_restrictL_ae le_top _).trans
    rw [W1p.gradient_ofTestFunctionₗ]
    have hφg := gradientTestFunctionLp_apply_ae (mu := (volume : Measure (WithLp 2 (ℝ × E)))) 2 φ
    simp only [Opens.coe_top, Measure.restrict_univ] at hφg
    exact hφg.filter_mono (ae_mono Measure.restrict_le_self)
  have hgrad_norm :
      (∫⁻ w in normalHalfSpace (E := E) 0,
        ENNReal.ofReal (‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) w‖ ^ 2)) =
      ENNReal.ofReal (‖W1p.gradient (R (W1p.ofTestFunctionₗ volume ⊤ 2 φ))‖ ^ 2) := by
    rw [ofReal_norm_sq_eq_lintegral]
    refine lintegral_congr_ae ?_
    filter_upwards [hgrad_ae] with w hw
    rw [hw]
  rw [hgrad_norm]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_gradient_le _) 2)

/-- Almost-everywhere congruence for the squared $H^{1/2}$ Gagliardo integral on `E`. -/
private theorem gagliardo_lintegral_congr_ae {n : ℕ} {g₁ g₂ : E → ℝ} (h : g₁ =ᵐ[volume] g₂) :
    (∫⁻ z : E × E, ENNReal.ofReal ((g₁ z.1 - g₁ z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))
      ∂((volume : Measure E).prod volume)) =
    (∫⁻ z : E × E, ENNReal.ofReal ((g₂ z.1 - g₂ z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))
      ∂((volume : Measure E).prod volume)) := by
  refine lintegral_congr_ae ?_
  filter_upwards
    [(Measure.quasiMeasurePreserving_fst
        (μ := (volume : Measure E)) (ν := (volume : Measure E))).ae h,
     (Measure.quasiMeasurePreserving_snd
        (μ := (volume : Measure E)) (ν := (volume : Measure E))).ae h]
    with z h1 h2
  rw [h1, h2]

/-- Fatou-type lower semicontinuity of the squared $H^{1/2}$ Gagliardo integral along an a.e.
convergent sequence of `AEMeasurable` functions. -/
private theorem gagliardo_lintegral_liminf_le {n : ℕ} {g : ℕ → E → ℝ} {g_lim : E → ℝ}
    {B : ℕ → ℝ} {B_lim : ℝ}
    (hg_meas : ∀ k, AEMeasurable (g k) (volume : Measure E))
    (hae : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun k ↦ g k x) atTop (𝓝 (g_lim x)))
    (hstep : ∀ k,
      (∫⁻ z : E × E, ENNReal.ofReal ((g k z.1 - g k z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))
        ∂((volume : Measure E).prod volume)) ≤ ENNReal.ofReal (B k))
    (hB : Tendsto B atTop (𝓝 B_lim)) :
    (∫⁻ z : E × E, ENNReal.ofReal ((g_lim z.1 - g_lim z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))
      ∂((volume : Measure E).prod volume)) ≤ ENNReal.ofReal B_lim := by
  let f : ℕ → E × E → ℝ≥0∞ := fun k z ↦
    ENNReal.ofReal ((g k z.1 - g k z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))
  let f_lim : E × E → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal ((g_lim z.1 - g_lim z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))
  have hf_meas (k : ℕ) : AEMeasurable (f k) ((volume : Measure E).prod volume) := by
    have h1 := (hg_meas k).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    have h2 := (hg_meas k).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    have hden : Measurable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ (n + 1)) :=
      (((continuous_fst.sub continuous_snd).norm).pow _).measurable
    exact (((h1.sub h2).pow_const 2).div hden.aemeasurable).ennreal_ofReal
  have hflim_ae : ∀ᵐ z ∂((volume : Measure E).prod volume),
      f_lim z = liminf (fun k ↦ f k z) atTop := by
    filter_upwards
      [(Measure.quasiMeasurePreserving_fst
          (μ := (volume : Measure E)) (ν := (volume : Measure E))).ae hae,
       (Measure.quasiMeasurePreserving_snd
          (μ := (volume : Measure E)) (ν := (volume : Measure E))).ae hae]
      with z hz1 hz2
    have ht : Tendsto (fun k ↦ f k z) atTop (𝓝 (f_lim z)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((hz1.sub hz2).pow 2).div_const _)
    exact ht.liminf_eq.symm
  have hlim_rhs : Tendsto (fun k ↦ ENNReal.ofReal (B k)) atTop (𝓝 (ENNReal.ofReal B_lim)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB
  calc
    (∫⁻ z, f_lim z ∂((volume : Measure E).prod volume))
        = ∫⁻ z, liminf (fun k ↦ f k z) atTop ∂((volume : Measure E).prod volume) :=
        lintegral_congr_ae hflim_ae
    _ ≤ liminf (fun k ↦ ∫⁻ z, f k z ∂((volume : Measure E).prod volume)) atTop :=
        lintegral_liminf_le' hf_meas
    _ ≤ liminf (fun k ↦ ENNReal.ofReal (B k)) atTop :=
        liminf_le_liminf (Eventually.of_forall hstep)
    _ = ENNReal.ofReal B_lim := hlim_rhs.liminf_eq

/-- Extract a convergent sequence from a dense range in a metric space. -/
private theorem exists_seq_tendsto_of_denseRange {α X : Type*} [PseudoMetricSpace X]
    {f : α → X} (hd : DenseRange f) (x : X) :
    ∃ a : ℕ → α, Tendsto (fun k ↦ f (a k)) atTop (𝓝 x) := by
  have hmem := Metric.mem_closure_range_iff.mp (hd x)
  choose a ha using fun k : ℕ ↦ hmem (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨a, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hdk : dist (f (a k)) x < 1 / ((k : ℝ) + 1) := by rw [dist_comm]; exact ha k
  have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  exact lt_trans (lt_of_lt_of_le hdk hle) hN

/-- Squared $H^{1/2}$ Gagliardo integral bound for the hyperplane trace of a test function in terms
of its half-space `W1p` norm. -/
private theorem gagliardo_lintegral_hyperplaneTrace_ofTestFunction_le
    {C : ℝ}
    (htest : ∀ φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      (∫⁻ z : E × E,
        ENNReal.ofReal
          ((φ (WithLp.toLp 2 (0, z.1)) - φ (WithLp.toLp 2 (0, z.2))) ^ 2 /
            ‖z.1 - z.2‖ ^ (finrank ℝ E + 1)) ∂((volume : Measure E).prod volume)) ≤
        ENNReal.ofReal (C ^ 2) *
          ∫⁻ w in normalHalfSpace (E := E) 0,
            ENNReal.ofReal (‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) w‖ ^ 2))
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    (∫⁻ z : E × E,
      ENNReal.ofReal
        ((W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0
            (W1p.ofTestFunctionₗ volume ⊤ 2 φ) z.1 -
          W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0
            (W1p.ofTestFunctionₗ volume ⊤ 2 φ) z.2) ^ 2 /
          ‖z.1 - z.2‖ ^ (finrank ℝ E + 1)) ∂((volume : Measure E).prod volume)) ≤
      ENNReal.ofReal ((C * ‖W1p.restrictL (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := 2)
        (le_top (a := normalHalfSpace (E := E) 0))
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖) ^ 2) := by
  rw [gagliardo_lintegral_congr_ae
    (W1p.hyperplaneTrace_ofTestFunction_apply_ae (E := E) (p := 2) ENNReal.ofNat_ne_top 0 φ)]
  refine (htest φ).trans ?_
  rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg C)]
  exact mul_le_mul_right (lintegral_gradient_sq_ofTestFunction_le φ) _

/-- Pushing a convergent sequence forward along a continuous linear map to an equal target. -/
private theorem tendsto_comp_clm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {a : ℕ → X} {x : X} {y : Y}
    (ha : Tendsto a atTop (𝓝 x)) (hxy : L x = y) :
    Tendsto (fun k ↦ L (a k)) atTop (𝓝 y) :=
  hxy ▸ (L.continuous.tendsto x).comp ha

/-- Given `u ∈ W^{1,2}` on the half-space, there exists a sequence of whole-space test functions
whose restrictions converge to `u` in `W^{1,2}` on the half-space and whose hyperplane traces
converge to `W1p.halfSpaceTrace 0 u` in `L^2(E)`. -/
private theorem exists_testFunction_seq_approx
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      Tendsto (fun k ↦ W1p.restrictL (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := 2)
        (le_top (a := normalHalfSpace (E := E) 0)) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ k)))
        atTop (𝓝 u) ∧
      Tendsto (fun k ↦ W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0
        (W1p.ofTestFunctionₗ volume ⊤ 2 (φ k)))
        atTop (𝓝 (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u)) := by
  obtain ⟨φ, hφ⟩ := exists_seq_tendsto_of_denseRange
    (W1p.denseRange_ofTestFunctionₗ_top (E := WithLp 2 (ℝ × E))
      (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := 2) ENNReal.ofNat_ne_top)
    (W1p.extendByReflectionL 0 u)
  exact ⟨φ,
    tendsto_comp_clm _ hφ (W1p.restrictL_extendByReflectionL 0 u),
    tendsto_comp_clm _ hφ (W1p.halfSpaceTrace_apply ENNReal.ofNat_ne_top 0 u).symm⟩

/-- **Half-space fractional $H^1 \to H^{1/2}$ trace inequality**: on `normalHalfSpace 0`, the
Gagliardo--Slobodeckij $H^{1/2}(E)$ seminorm of `W1p.halfSpaceTrace 0 u` is bounded by a
dimension-dependent constant times `‖u‖_{W^{1,2}}`. -/
theorem gagliardoSeminorm_halfSpaceTrace_le :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2,
      gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ (volume : Measure E)
        (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u) ≤ ENNReal.ofReal (C * ‖u‖) := by
  obtain ⟨C, hC, htest⟩ := gagliardoSeminorm_ofTestFunction_le (E := E)
  refine ⟨C, hC, fun u ↦ ?_⟩
  rw [gagliardoSeminorm_half_le_ofReal_iff _ _ _ (mul_nonneg hC.le (norm_nonneg u))]
  obtain ⟨φ, hR_tendsto, hT_tendsto⟩ := exists_testFunction_seq_approx u
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hT_tendsto).exists_seq_tendsto_ae
  exact gagliardo_lintegral_liminf_le
    (fun k ↦ (Lp.aestronglyMeasurable _).aemeasurable) hae
    (fun k ↦ gagliardo_lintegral_hyperplaneTrace_ofTestFunction_le htest (φ (ns k)))
    ((tendsto_const_nhds.mul ((hR_tendsto.comp hns.tendsto_atTop).norm)).pow 2)

end HalfSpaceTraceBound

end TauCeti.PDE
