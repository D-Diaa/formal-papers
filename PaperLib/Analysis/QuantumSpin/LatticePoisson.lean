/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantumSpin.ReflectionPositivity
public import PaperLib.Analysis.QuantumSpin.TorusLattice
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Lattice Norm Inequalities, Basset $K_{1/2}$ Integral, and Shifted Jacobi--Poisson Summation

Analytic and lattice summation building blocks used for continuum-subordinated Euclidean lattice
kernels on $\mathbb{Z}^d$:

* `QuantumSpin.update_neg_eq_zero_iff`, `QuantumSpin.sum_sq_update_neg`,
  `QuantumSpin.natAbs_cast_eq_abs`, `QuantumSpin.natAbs_cast_sq`,
  `QuantumSpin.natAbs_cast_le_sq`, `QuantumSpin.sq_sum_natAbs_le_mul_sum_sq`:
  coordinate-hyperplane flip invariance and $\ell^1$/$\ell^2$ integer-vector comparisons.
* `QuantumSpin.integrable_tsum_of_summable_norm`,
  `QuantumSpin.integrableOn_inv_sqrt_mul_exp_sub_inv`,
  `QuantumSpin.integral_inv_sqrt_mul_exp_sub_inv`: countable Fubini integrability criterion and
  the Laplace--Basset $K_{1/2}$ integral
  $\int_0^\infty \sigma^{-1/2} e^{-B\sigma - A/\sigma}\,d\sigma$.
* `QuantumSpin.summable_exp_neg_mul_natAbs`, `QuantumSpin.tsum_exp_neg_abs_int_shift`,
  `QuantumSpin.gaussTrigMode`, `QuantumSpin.abs_gaussTrigMode_le_one`,
  `QuantumSpin.summable_exp_neg_shifted_sq`, `QuantumSpin.tsum_exp_neg_mul_shifted_sq`,
  `QuantumSpin.tsum_fintype_prod`: shifted one-dimensional exponential/Gaussian sums,
  Jacobi--Poisson summation into real trigonometric modes, and finite-product `tsum` factorization.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal

namespace QuantumSpin

/-! ### Section 1: Lattice Flip Identities, Norm Comparisons, and Basset Integral -/

/-- Updating coordinate `dir` of `z : Fin d → ℤ` to `-z dir` vanishes iff `z = 0`. -/
theorem update_neg_eq_zero_iff {d : ℕ} (dir : Fin d) (z : Fin d → ℤ) :
    Function.update z dir (-z dir) = 0 ↔ z = 0 :=
  ⟨fun hz ↦ funext fun j ↦ by
      by_cases hj : j = dir
      · subst hj; simpa using congr_fun hz j
      · simpa [hj] using congr_fun hz j,
    fun h ↦ by subst h; ext j; by_cases hj : j = dir <;> simp [hj]⟩

/-- Coordinate-hyperplane flip preserves the Euclidean squared norm on `ℤ^d`. -/
theorem sum_sq_update_neg {d : ℕ} (dir : Fin d) (z : Fin d → ℤ) :
    (∑ j : Fin d, ((Function.update z dir (-z dir) j : ℤ) : ℝ) ^ 2) =
      ∑ j : Fin d, (z j : ℝ) ^ 2 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ dir),
    ← Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ (z j : ℝ) ^ 2) (Finset.mem_univ dir)]
  simp only [Function.update_self, Int.cast_neg, neg_sq]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Casting `k.natAbs` to `ℝ` equals `|(k : ℝ)|`. -/
theorem natAbs_cast_eq_abs (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
  rcases Int.natAbs_eq k with h | h
  · have hR : (k : ℝ) = (k.natAbs : ℝ) := by rw [← Int.cast_natCast, ← h]
    rw [hR, abs_of_nonneg (Nat.cast_nonneg _)]
  · have hR : (k : ℝ) = -(k.natAbs : ℝ) := by rw [← Int.cast_natCast k.natAbs, ← Int.cast_neg, ← h]
    rw [hR, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Squaring `k.natAbs` in `ℝ` equals `(k : ℝ) ^ 2`. -/
theorem natAbs_cast_sq (k : ℤ) : ((k.natAbs : ℝ)) ^ 2 = (k : ℝ) ^ 2 := by
  rw [natAbs_cast_eq_abs, sq_abs]

/-- For an integer `k`, `(k.natAbs : ℝ) ≤ (k : ℝ) ^ 2`. -/
theorem natAbs_cast_le_sq (k : ℤ) : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
  have hn : k.natAbs ≤ k.natAbs * k.natAbs := Nat.le_mul_self _
  have hcast : ((k.natAbs * k.natAbs : ℕ) : ℝ) = (k : ℝ) ^ 2 := by
    rw [Nat.cast_mul, ← sq, natAbs_cast_sq]
  exact (Nat.cast_le.mpr hn).trans_eq hcast

/-- Cauchy--Schwarz bound comparing `‖v‖₁²` with `|ι| · ‖v‖₂²` for `v : ι → ℤ`. -/
theorem sq_sum_natAbs_le_mul_sum_sq {ι : Type*} [Fintype ι] (v : ι → ℤ) :
    (∑ j : ι, ((v j).natAbs : ℝ)) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j : ι, (v j : ℝ) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : ι ↦ (1 : ℝ)) (fun j : ι ↦ ((v j).natAbs : ℝ))
  have h1 : (∑ _j : ι, (1 : ℝ) ^ 2) = (Fintype.card ι : ℝ) := by simp
  have h2 : (∑ j : ι, (((v j).natAbs : ℝ)) ^ 2) = ∑ j : ι, (v j : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ natAbs_cast_sq (v j)
  simpa only [one_mul, h1, h2] using hcs

/-- A countable sum of integrable real functions with summable `L¹` norms is integrable. -/
theorem integrable_tsum_of_summable_norm {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Countable ι] {f : ι → α → ℝ} (hf_int : ∀ i, Integrable (f i) μ)
    (hf_sum : Summable fun i ↦ ∫ a, ‖f i a‖ ∂μ) :
    Integrable (fun a ↦ ∑' i, f i a) μ := by
  have hlt : ∑' i, ∫⁻ a, ‖f i a‖ₑ ∂μ < ⊤ := by
    have heq : (fun i ↦ ∫⁻ a, ‖f i a‖ₑ ∂μ) = fun i ↦ ENNReal.ofReal (∫ a, ‖f i a‖ ∂μ) :=
      funext fun i ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hf_int i)).symm
    rw [heq]; exact hf_sum.tsum_ofReal_lt_top
  have hmeas : AEStronglyMeasurable (fun a ↦ ∑' i, f i a) μ := by
    have hae : ∀ᵐ a ∂μ, Summable fun i ↦ ‖f i a‖ := by
      have h1 : ∫⁻ a, ∑' i, ‖f i a‖ₑ ∂μ < ⊤ := by
        rwa [lintegral_tsum fun i ↦ (hf_int i).aestronglyMeasurable.eNorm]
      refine (ae_lt_top' (AEMeasurable.tsum fun i ↦ (hf_int i).aestronglyMeasurable.eNorm)
        h1.ne).mono fun a ha ↦ ?_
      have hne : ∑' i, ENNReal.ofReal ‖f i a‖ ≠ ⊤ := by
        simpa [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using ha.ne
      exact (ENNReal.summable_toReal hne).congr fun i ↦ ENNReal.toReal_ofReal (norm_nonneg _)
    have hlim : ∀ᵐ a ∂μ, Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, f i a) atTop
        (𝓝 (∑' i, f i a)) :=
      hae.mono fun a ha ↦ (Summable.of_norm ha).hasSum
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun s ↦ Finset.aestronglyMeasurable_fun_sum s fun i _ ↦ (hf_int i).aestronglyMeasurable)
      hlim
  refine ⟨hmeas, ?_⟩
  change ∫⁻ a, ‖∑' i, f i a‖ₑ ∂μ < ⊤
  have hle : ∫⁻ a, ‖∑' i, f i a‖ₑ ∂μ ≤ ∫⁻ a, ∑' i, ‖f i a‖ₑ ∂μ :=
    lintegral_mono fun a ↦ eNorm_tsum_le_tsum_eNorm
  rw [lintegral_tsum fun i ↦ (hf_int i).aestronglyMeasurable.eNorm] at hle
  exact lt_of_le_of_lt hle hlt

/-- Integrability of `σ ↦ σ ^ (-1 / 2) * exp (-B * σ - A / σ)` on `(0, ∞)` for `B > 0`
and `A ≥ 0`. -/
theorem integrableOn_inv_sqrt_mul_exp_sub_inv {B A : ℝ} (hB : 0 < B) (hA : 0 ≤ A) :
    IntegrableOn (fun σ : ℝ ↦ σ ^ (-(1 : ℝ) / 2) * Real.exp (-B * σ - A / σ))
      (Ioi 0) volume := by
  have hdom : IntegrableOn (fun σ : ℝ ↦ σ ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(B * σ)))
      (Ioi 0) volume :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num) hB
  have hcont : ContinuousOn
      (fun σ : ℝ ↦ σ ^ (-(1 : ℝ) / 2) * Real.exp (-B * σ - A / σ)) (Ioi 0) :=
    (continuousOn_id.rpow_const fun σ (hσ : 0 < σ) ↦ Or.inl hσ.ne').mul
      (((continuousOn_const.mul continuousOn_id).sub
        (continuousOn_const.div continuousOn_id fun σ (hσ : 0 < σ) ↦ hσ.ne')).rexp)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun σ (hσ : 0 < σ) ↦ ?_))
  have hf0 : 0 ≤ σ ^ (-(1 : ℝ) / 2) * Real.exp (-B * σ - A / σ) :=
    mul_nonneg (Real.rpow_pos_of_pos hσ _).le (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hf0, show (-(1 : ℝ) / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [div_nonneg hA hσ.le]))
    (Real.rpow_pos_of_pos hσ _).le

/-- Exact evaluation of `∫₀^∞ σ ^ (-1 / 2) * exp (-B * σ - A / σ) dσ` via the Basset--Macdonald
`K_{1/2}` formula for `B > 0` and `A > 0`. -/
theorem integral_inv_sqrt_mul_exp_sub_inv {B A : ℝ} (hB : 0 < B) (hA : 0 < A) :
    ∫ σ in Ioi (0 : ℝ), σ ^ (-(1 : ℝ) / 2) * Real.exp (-B * σ - A / σ) =
      Real.sqrt (Real.pi / B) * Real.exp (-2 * Real.sqrt (A * B)) := by
  let r : ℝ := 2 * Real.sqrt (A * B)
  have hr : 0 < r := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hA hB))
  have hr2 : 0 < r / 2 := half_pos hr
  let G : ℝ → ℝ := fun u ↦ u ^ (-(1 : ℝ) / 2) * Real.exp (-u - r ^ 2 / (4 * u))
  have hbasset : ∫ u in Ioi (0 : ℝ), G u = Real.sqrt Real.pi * Real.exp (-r) := by
    have hsub := integral_comp_mul_left_Ioi G 0 hr2
    rw [mul_zero, smul_eq_mul] at hsub
    have hcongr : ∫ v in Ioi (0 : ℝ), G (r / 2 * v) =
        (r / 2) ^ (-(1 : ℝ) / 2) *
          ∫ v in Ioi (0 : ℝ), v ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(r / 2) * (v + v⁻¹)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
      dsimp only [G]
      rw [Real.mul_rpow hr2.le hv.le, mul_assoc,
        show (-(1 : ℝ) / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num]
      congr 2; congr 1; field_simp [hr.ne', hv.ne']; ring
    have hint : ∫ u in Ioi (0 : ℝ), G u =
        (r / 2) * ((r / 2) ^ (-(1 : ℝ) / 2) *
          ∫ v in Ioi (0 : ℝ), v ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(r / 2) * (v + v⁻¹))) := by
      rw [← hcongr, hsub, mul_inv_cancel_left₀ hr2.ne']
    have hbK := Real.besselK_eq_basset_integral (1 / 2) hr
    have hbK_val := Real.besselK_one_half hr
    have hpow : (r / 2) * (r / 2) ^ (-(1 : ℝ) / 2) * 2 * Real.sqrt (Real.pi / (2 * r)) =
        Real.sqrt Real.pi := by
      have h1 : (r / 2) * (r / 2) ^ (-(1 : ℝ) / 2) = Real.sqrt (r / 2) := by
        rw [Real.sqrt_eq_rpow]
        conv_rhs => rw [show (1 / 2 : ℝ) = 1 + (-(1 : ℝ) / 2) by norm_num]
        rw [Real.rpow_add hr2, Real.rpow_one]
      have h2 : Real.sqrt (r / 2) * 2 * Real.sqrt (Real.pi / (2 * r)) =
          Real.sqrt Real.pi := by
        have hsq : (Real.sqrt (r / 2) * 2 * Real.sqrt (Real.pi / (2 * r))) ^ 2 = Real.pi := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hr2.le, Real.sq_sqrt (by positivity)]
          field_simp [hr.ne']
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (r / 2) * 2 *
          Real.sqrt (Real.pi / (2 * r))), hsq]
      rw [h1, h2]
    rw [hint]
    have hI : ∫ v in Ioi (0 : ℝ), v ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(r / 2) * (v + v⁻¹)) =
        2 * (Real.sqrt (Real.pi / (2 * r)) * Real.exp (-r)) := by
      linarith [hbK, hbK_val]
    rw [hI]
    linear_combination Real.exp (-r) * hpow
  have hsubB := integral_comp_mul_left_Ioi G 0 hB
  rw [mul_zero, smul_eq_mul, hbasset] at hsubB
  have hcongrB : ∫ σ in Ioi (0 : ℝ), G (B * σ) =
      B ^ (-(1 : ℝ) / 2) *
        ∫ σ in Ioi (0 : ℝ), σ ^ (-(1 : ℝ) / 2) * Real.exp (-B * σ - A / σ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ (hσ : 0 < σ) ↦ ?_
    dsimp only [G]
    rw [Real.mul_rpow hB.le hσ.le, mul_assoc]
    congr 2; congr 1
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt (mul_pos hA hB).le]
    field_simp [hB.ne', hσ.ne']; ring
  rw [hcongrB] at hsubB
  have hBpow_ne : B ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  have hsolve : ∫ σ in Ioi (0 : ℝ), σ ^ (-(1 : ℝ) / 2) * Real.exp (-B * σ - A / σ) =
      (B ^ (-(1 : ℝ) / 2))⁻¹ * (B⁻¹ * (Real.sqrt Real.pi * Real.exp (-r))) := by
    rw [← hsubB, inv_mul_cancel_left₀ hBpow_ne]
  have hBinv : (B ^ (-(1 : ℝ) / 2))⁻¹ = Real.sqrt B := by
    rw [← Real.rpow_neg hB.le, show -(-(1 : ℝ) / 2) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [hsolve, hBinv, Real.sqrt_div Real.pi_pos.le]
  have hsqrtB : Real.sqrt B * B⁻¹ = (Real.sqrt B)⁻¹ := by
    have hsq := Real.mul_self_sqrt hB.le
    field_simp [(Real.sqrt_pos.mpr hB).ne', hB.ne']
    linarith
  dsimp only [r]
  rw [show -(2 * Real.sqrt (A * B)) = -2 * Real.sqrt (A * B) by ring]
  linear_combination Real.sqrt Real.pi * Real.exp (-2 * Real.sqrt (A * B)) * hsqrtB

/-! ### Section 2: Shifted Exponential/Gaussian Lattice Sums and Jacobi--Poisson Formula -/

/-- Summability of `k ↦ exp (-b * |k|)` on `ℤ` for `b > 0`. -/
theorem summable_exp_neg_mul_natAbs {b : ℝ} (hb : 0 < b) :
    Summable (fun k : ℤ ↦ Real.exp (-b * (k.natAbs : ℝ))) := by
  have hyuk := (isReflectionPositiveKernel_yukawa (d := 1) (ℓ := 0) zero_le_one hb).summable
  let e : ℤ ≃ (Fin 1 → ℤ) :=
    { toFun := fun k _ ↦ k
      invFun := fun z ↦ z 0
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ funext fun j ↦ by rw [Fin.eq_zero j] }
  refine (e.summable_iff.mpr hyuk).congr fun k ↦ ?_
  simp [e, yukawaKernel_apply]

/-- Closed-form geometric evaluation of the periodized exponential sum
`∑ k : ℤ, exp (-b * |r + L * k|)` for `0 < b` and `0 ≤ r < L`. -/
theorem tsum_exp_neg_abs_int_shift {b : ℝ} (hb : 0 < b) {L r : ℕ} (hL : 0 < L)
    (hr : r < L) :
    ∑' k : ℤ, Real.exp (-b * |(r : ℝ) + (L : ℝ) * (k : ℝ)|) =
      (Real.exp (-b * (r : ℝ)) + Real.exp (-b * ((L - r : ℕ) : ℝ))) /
        (1 - Real.exp (-b * (L : ℝ))) := by
  let q : ℝ := Real.exp (-b * (L : ℝ))
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt : q < 1 :=
    Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos (neg_lt_zero.2 hb) (Nat.cast_pos.2 hL))
  have hgeo := summable_geometric_of_lt_one hq_nn hq_lt
  let eInt : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Nat.cast (fun n ↦ -((n + 1 : ℕ) : ℤ))
      invFun := fun k ↦ if 0 ≤ k then Sum.inl k.toNat else Sum.inr (k.natAbs - 1)
      left_inv := fun x ↦ by
        rcases x with n | n
        · simp
        · have hneg : ¬ (0 ≤ -((n + 1 : ℕ) : ℤ)) := by omega
          simp only [Sum.elim_inr, hneg, ite_false, Int.natAbs_neg, Int.natAbs_natCast,
            Nat.add_sub_cancel]
      right_inv := fun k ↦ by
        by_cases hk : 0 ≤ k
        · simp [hk]
        · simp only [hk, ite_false, Sum.elim_inr]; omega }
  have h1 : ∀ n : ℕ,
      Real.exp (-b * |(r : ℝ) + (L : ℝ) * ((n : ℤ) : ℝ)|) = Real.exp (-b * (r : ℝ)) * q ^ n :=
    fun n ↦ by
      have hnn : 0 ≤ (r : ℝ) + (L : ℝ) * ((n : ℤ) : ℝ) := by positivity
      rw [abs_of_nonneg hnn]
      dsimp only [q]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h2 : ∀ n : ℕ,
      Real.exp (-b * |(r : ℝ) + (L : ℝ) * ((-((n + 1 : ℕ) : ℤ)) : ℝ)|) =
        Real.exp (-b * ((L - r : ℕ) : ℝ)) * q ^ n := fun n ↦ by
    have hle : (r : ℝ) + (L : ℝ) * ((-((n + 1 : ℕ) : ℤ)) : ℝ) ≤ 0 := by
      have hr' : (r : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hr.le
      push_cast; nlinarith
    rw [abs_of_nonpos hle, Nat.cast_sub hr.le]
    dsimp only [q]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hs1 : Summable (fun n : ℕ ↦ Real.exp (-b * |(r : ℝ) + (L : ℝ) * ((n : ℤ) : ℝ)|)) :=
    (hgeo.mul_left _).congr fun n ↦ (h1 n).symm
  have hs2 : Summable (fun n : ℕ ↦
      Real.exp (-b * |(r : ℝ) + (L : ℝ) * ((-((n + 1 : ℕ) : ℤ)) : ℝ)|)) :=
    (hgeo.mul_left _).congr fun n ↦ (h2 n).symm
  rw [← eInt.tsum_eq]
  have helim : (fun x : ℕ ⊕ ℕ ↦ Real.exp (-b * |(r : ℝ) + (L : ℝ) * (eInt x : ℝ)|)) =
      Sum.elim (fun n : ℕ ↦ Real.exp (-b * |(r : ℝ) + (L : ℝ) * ((n : ℤ) : ℝ)|))
        (fun n : ℕ ↦ Real.exp (-b * |(r : ℝ) + (L : ℝ) * ((-((n + 1 : ℕ) : ℤ)) : ℝ)|)) :=
    funext fun x ↦ by rcases x with n | n <;> simp [eInt]
  rw [helim, hs1.tsum_sum hs2, funext h1, funext h2]
  dsimp only [Sum.elim]
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt]; ring

/-- Real cosine/sine trigonometric Fourier mode on `[0, L]` indexed by `p : ℤ × Bool`. -/
def gaussTrigMode (L : ℝ) (p : ℤ × Bool) (t : ℝ) : ℝ :=
  if p.2 then Real.cos (2 * Real.pi * (p.1 : ℝ) * t / L)
  else Real.sin (2 * Real.pi * (p.1 : ℝ) * t / L)

/-- Pointwise bound `|gaussTrigMode L p t| ≤ 1`. -/
theorem abs_gaussTrigMode_le_one (L : ℝ) (p : ℤ × Bool) (t : ℝ) :
    |gaussTrigMode L p t| ≤ 1 := by
  dsimp only [gaussTrigMode]
  split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

/-- Summability of the shifted 1D Gaussian lattice series `k ↦ exp (-α * (u + L * k) ^ 2)` for
`α > 0` and `L > 0`. -/
theorem summable_exp_neg_shifted_sq {α L : ℝ} (hα : 0 < α) (hL : 0 < L) (u : ℝ) :
    Summable (fun k : ℤ ↦ Real.exp (-α * (u + L * (k : ℝ)) ^ 2)) := by
  have hb : 0 < α * L ^ 2 / 2 := by positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
    ((summable_exp_neg_mul_natAbs hb).mul_left (Real.exp (α * u ^ 2)))
  have hsq : L ^ 2 / 2 * (k.natAbs : ℝ) - u ^ 2 ≤ (u + L * (k : ℝ)) ^ 2 := by
    have h1 : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := natAbs_cast_le_sq k
    have h2 : 0 ≤ (2 * u + L * (k : ℝ)) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L ^ 2 / 2)]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Jacobi--Poisson summation formula expressing the periodized 1D Gaussian kernel
`∑ k : ℤ, exp (-α * (x - y + L * k) ^ 2)` as a positive trigonometric series over `ℤ × Bool`. -/
theorem tsum_exp_neg_mul_shifted_sq {α L : ℝ} (hα : 0 < α) (hL : 0 < L) (x y : ℝ) :
    ∑' k : ℤ, Real.exp (-α * (x - y + L * (k : ℝ)) ^ 2) =
      (Real.sqrt (Real.pi / α) / L) *
        ∑' p : ℤ × Bool, Real.exp (-(Real.pi ^ 2 * (p.1 : ℝ) ^ 2 / (α * L ^ 2))) *
          (gaussTrigMode L p x * gaussTrigMode L p y) := by
  let aR : ℝ := Real.pi / (α * L ^ 2)
  have haR : 0 < aR := by positivity
  let a : ℂ := (aR : ℂ)
  have ha_re : 0 < a.re := by simpa [a] using haR
  let δ : ℝ := (x - y) / L
  let b : ℂ := -Complex.I * (δ : ℂ)
  have hpoiss := Complex.tsum_exp_neg_quadratic ha_re b
  have hcpow : a ^ (1 / 2 : ℂ) = (Real.sqrt aR : ℂ) := by
    dsimp only [a]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow haR.le, ← Real.sqrt_eq_rpow]
  have hrhs_term : ∀ k : ℤ,
      Complex.exp (-(Real.pi : ℂ) / a * ((k : ℂ) + Complex.I * b) ^ 2) =
        (Real.exp (-α * (x - y + L * (k : ℝ)) ^ 2) : ℂ) := fun k ↦ by
    rw [Complex.ofReal_exp]
    congr 1
    dsimp only [a, aR, b, δ]
    have hI : Complex.I * (-Complex.I * (((x - y) / L : ℝ) : ℂ)) =
        (((x - y) / L : ℝ) : ℂ) := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [hI]
    push_cast
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    field_simp; ring
  have hrhs_eq : (1 / a ^ (1 / 2 : ℂ) *
      ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / a * ((k : ℂ) + Complex.I * b) ^ 2)).re =
      (1 / Real.sqrt aR) * ∑' k : ℤ, Real.exp (-α * (x - y + L * (k : ℝ)) ^ 2) := by
    simp_rw [hrhs_term, hcpow, ← Complex.ofReal_tsum]
    norm_cast
  have hlhs_term : ∀ n : ℤ,
      Complex.exp (-(Real.pi : ℂ) * a * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (n : ℂ)) =
        (Real.exp (-Real.pi * aR * (n : ℝ) ^ 2) : ℂ) *
          Complex.exp (((-2 * Real.pi * δ * (n : ℝ) : ℝ) : ℂ) * Complex.I) := fun n ↦ by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; dsimp only [a, b]; push_cast; ring
  have hsumm_env : Summable (fun n : ℤ ↦ Real.exp (-Real.pi * aR * (n : ℝ) ^ 2)) := by
    have hb0 : 0 < Real.pi * aR := mul_pos Real.pi_pos haR
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
      (summable_exp_neg_mul_natAbs hb0)
    exact Real.exp_le_exp.mpr (by nlinarith [natAbs_cast_le_sq n])
  have hsumm_lhs : Summable (fun n : ℤ ↦
      Complex.exp (-(Real.pi : ℂ) * a * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (n : ℂ))) := by
    refine Summable.of_norm (hsumm_env.congr fun n ↦ ?_)
    rw [hlhs_term, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hlhs_re : (∑' n : ℤ,
      Complex.exp (-(Real.pi : ℂ) * a * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (n : ℂ))).re =
      ∑' n : ℤ, Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2 / (α * L ^ 2))) *
        (gaussTrigMode L (n, true) x * gaussTrigMode L (n, true) y +
          gaussTrigMode L (n, false) x * gaussTrigMode L (n, false) y) := by
    rw [Complex.re_tsum hsumm_lhs]
    refine tsum_congr fun n ↦ ?_
    rw [hlhs_term, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    have hexp_eq : -Real.pi * aR * (n : ℝ) ^ 2 = -(Real.pi ^ 2 * (n : ℝ) ^ 2 / (α * L ^ 2)) := by
      dsimp only [aR]; field_simp [hα.ne', hL.ne']
    have hcos_eq : Real.cos (-2 * Real.pi * δ * (n : ℝ)) =
        gaussTrigMode L (n, true) x * gaussTrigMode L (n, true) y +
          gaussTrigMode L (n, false) x * gaussTrigMode L (n, false) y := by
      have harg : -2 * Real.pi * δ * (n : ℝ) =
          -(2 * Real.pi * (n : ℝ) * x / L - 2 * Real.pi * (n : ℝ) * y / L) := by
        dsimp only [δ]; field_simp [hL.ne']
      rw [harg, Real.cos_neg, Real.cos_sub]
      rfl
    rw [hexp_eq, hcos_eq]
  have hre := congrArg Complex.re hpoiss
  rw [hrhs_eq, hlhs_re] at hre
  have hsqrt_aR : Real.sqrt aR = Real.sqrt (Real.pi / α) / L := by
    dsimp only [aR]
    rw [show Real.pi / (α * L ^ 2) = (Real.pi / α) / L ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hL.le]
  have hprod_sum : Summable (fun p : ℤ × Bool ↦
      Real.exp (-(Real.pi ^ 2 * (p.1 : ℝ) ^ 2 / (α * L ^ 2))) *
        (gaussTrigMode L p x * gaussTrigMode L p y)) := by
    refine Summable.of_norm_bounded (g := fun p : ℤ × Bool ↦
        Real.exp (-Real.pi * aR * (p.1 : ℝ) ^ 2)) ?_ fun p ↦ ?_
    · refine (summable_prod_of_nonneg fun _ ↦ (Real.exp_pos _).le).2
        ⟨fun _ ↦ Summable.of_finite, ?_⟩
      simpa [tsum_fintype] using hsumm_env.mul_left 2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
      have h1 : |gaussTrigMode L p x| * |gaussTrigMode L p y| ≤ 1 :=
        (mul_le_mul (abs_gaussTrigMode_le_one L p x) (abs_gaussTrigMode_le_one L p y)
          (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      have hexp_eq : -(Real.pi ^ 2 * (p.1 : ℝ) ^ 2 / (α * L ^ 2)) =
          -Real.pi * aR * (p.1 : ℝ) ^ 2 := by dsimp only [aR]; field_simp [hα.ne', hL.ne']
      rw [hexp_eq]
      exact mul_le_of_le_one_right (Real.exp_pos _).le h1
  rw [hprod_sum.tsum_prod' fun _ ↦ Summable.of_finite]
  have hbool : (∑' n : ℤ, ∑' s : Bool,
      Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2 / (α * L ^ 2))) *
        (gaussTrigMode L (n, s) x * gaussTrigMode L (n, s) y)) =
      ∑' n : ℤ, Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2 / (α * L ^ 2))) *
        (gaussTrigMode L (n, true) x * gaussTrigMode L (n, true) y +
          gaussTrigMode L (n, false) x * gaussTrigMode L (n, false) y) := by
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype, Fintype.sum_bool]; ring
  rw [hbool, hre, hsqrt_aR]
  have hsqrt_ne : Real.sqrt (Real.pi / α) / L ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.mpr (div_pos Real.pi_pos hα)).ne' hL.ne'
  field_simp [hsqrt_ne]

private lemma tsum_fin_prod_norm {n : ℕ} {α : Type*} (f : Fin n → α → ℝ)
    (hf : ∀ j, Summable (fun a ↦ ‖f j a‖)) :
    Summable (fun g : Fin n → α ↦ ‖∏ j : Fin n, f j (g j)‖) ∧
      ∑' g : Fin n → α, (∏ j : Fin n, f j (g j)) = ∏ j : Fin n, ∑' a : α, f j a := by
  induction n with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    simp
  | succ n ih =>
    obtain ⟨ih_norm, ih_eq⟩ := ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
    let e : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) :=
      { toFun := fun p ↦ Fin.cases p.1 p.2
        invFun := fun g ↦ (g 0, fun j ↦ g j.succ)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun g ↦ funext fun i ↦ by cases i using Fin.cases <;> rfl }
    have hprod_norm : Summable (fun p : α × (Fin n → α) ↦
        ‖f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)‖) := by
      simp_rw [norm_mul]
      refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)).2
        ⟨fun a ↦ ih_norm.mul_left ‖f 0 a‖, ?_⟩
      simpa only [tsum_mul_left] using (hf 0).mul_right _
    have hnorm : Summable (fun g : Fin (n + 1) → α ↦ ‖∏ j : Fin (n + 1), f j (g j)‖) := by
      rw [← e.summable_iff]
      refine hprod_norm.congr fun ⟨a, g'⟩ ↦ ?_
      change ‖f 0 a * ∏ j : Fin n, f j.succ (g' j)‖ = ‖∏ j : Fin (n + 1), f j (e (a, g') j)‖
      rw [Fin.prod_univ_succ]; rfl
    refine ⟨hnorm, ?_⟩
    rw [← e.tsum_eq]
    have hcongr : (fun p : α × (Fin n → α) ↦ ∏ j : Fin (n + 1), f j (e p j)) =
        fun p : α × (Fin n → α) ↦ f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) :=
      funext fun ⟨a, g'⟩ ↦ Fin.prod_univ_succ _
    rw [hcongr, ← tsum_mul_tsum_of_summable_norm (hf 0) ih_norm, ih_eq, Fin.prod_univ_succ]

/-- Fubini-style exchange of a `Fintype`-indexed finite product and an absolutely summable `tsum`
over `g : ι → α`. -/
theorem tsum_fintype_prod {ι α : Type*} [Fintype ι] (f : ι → α → ℝ)
    (hf : ∀ i, Summable (fun a ↦ ‖f i a‖)) :
    Summable (fun g : ι → α ↦ ‖∏ i : ι, f i (g i)‖) ∧
      ∑' g : ι → α, (∏ i : ι, f i (g i)) = ∏ i : ι, ∑' a : α, f i a := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ePi : (Fin (Fintype.card ι) → α) ≃ (ι → α) := Equiv.piCongrLeft' (fun _ ↦ α) e.symm
  obtain ⟨hnorm_fin, heq_fin⟩ :=
    tsum_fin_prod_norm (fun j : Fin (Fintype.card ι) ↦ f (e.symm j)) (fun j ↦ hf (e.symm j))
  have hprod_eq : ∀ h : Fin (Fintype.card ι) → α,
      (∏ i : ι, f i (ePi h i)) = ∏ j : Fin (Fintype.card ι), f (e.symm j) (h j) := fun h ↦ by
    rw [← e.symm.prod_comp]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [ePi]
  refine ⟨ePi.summable_iff.mp (hnorm_fin.congr fun h ↦ (congrArg norm (hprod_eq h)).symm), ?_⟩
  rw [← ePi.tsum_eq]
  simp_rw [hprod_eq]
  rw [heq_fin, ← e.symm.prod_comp]

end QuantumSpin
