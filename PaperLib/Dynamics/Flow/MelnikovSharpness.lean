module

public import PaperLib.Dynamics.Flow.MelnikovSplitting

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Sharpness and Joint Non-Vacuity for Planar Melnikov Splitting

Constructs explicit $C^1$-smooth planar Hamiltonian systems with a $C^2$ open crossing locus, an
exact homoclinic separatrix, and spatially compactly supported perturbations demonstrating both
joint non-vacuity of `Dynamics.melnikov_transversalZero_split` at a simple Melnikov zero (with a
time-periodic perturbation) and failure of homoclinic splitting when the Melnikov derivative
vanishes at a degenerate zero (with a non-periodic perturbation).

## Main declarations

- `Dynamics.melnikov_split_sharpness`: joint non-vacuity witness for
  `Dynamics.melnikov_transversalZero_split` and sharpness counterexample showing that non-splitting
  ($H(q^u(t_0, \varepsilon, 0)) \neq H(q^s(t_0, \varepsilon, 0))$ for all $t_0 \in W$ and
  $\varepsilon \in (0, \delta)$) can occur when $M(0) = 0$ and $M'(0) = 0$.
-/

public section

namespace Dynamics

open Filter MeasureTheory Set
open scoped Topology

section MelnikovSharpness

private lemma integral_odd_eq_zero {h : ℝ → ℝ} (hi : Integrable h)
    (hodd : ∀ t, h (-t) = -h t) : ∫ t : ℝ, h t = 0 := by
  have h1 : ∫ t in Iic (0 : ℝ), h t = -∫ t in Ioi (0 : ℝ), h t := by
    have h2 : (fun t ↦ h t) = fun t ↦ -h (-t) := funext fun t ↦ by rw [hodd, neg_neg]
    conv_lhs => rw [h2, integral_neg, integral_comp_neg_Iic (c := (0 : ℝ)) h]
    simp
  rw [← intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn, h1, neg_add_cancel]

private noncomputable def sharpV (x : ℝ) : ℝ :=
  if x ≤ 2 then -(1 / 8) * (3 - Real.sqrt (9 - 4 * x)) ^ 2 * (9 - 4 * x) else x - 5 / 2

private noncomputable def sharpdV (x : ℝ) : ℝ :=
  if x ≤ 2 then (1 / 2) * (3 - Real.sqrt (9 - 4 * x)) * (3 - 2 * Real.sqrt (9 - 4 * x)) else 1

private noncomputable def sharpH (z : ℝ × ℝ) : ℝ := z.2 ^ 2 / 2 + sharpV z.1

private lemma hasDerivAt_sharpLeft {x : ℝ} (hx : x < 9 / 4) :
    HasDerivAt (fun s ↦ -(1 / 8 : ℝ) * (3 - Real.sqrt (9 - 4 * s)) ^ 2 * (9 - 4 * s))
      ((1 / 2 : ℝ) * (3 - Real.sqrt (9 - 4 * x)) * (3 - 2 * Real.sqrt (9 - 4 * x))) x := by
  have hpos : 0 < 9 - 4 * x := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ 9 - 4 * s) (-4) x :=
    (((hasDerivAt_id' x).const_mul 4).const_sub 9).congr_deriv (by ring)
  have hr : HasDerivAt (fun s ↦ Real.sqrt (9 - 4 * s))
      ((-4) / (2 * Real.sqrt (9 - 4 * x))) x := hlin.sqrt hpos.ne'
  have hr2 : Real.sqrt (9 - 4 * x) ^ 2 = 9 - 4 * x := Real.sq_sqrt hpos.le
  have hrne : Real.sqrt (9 - 4 * x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ((((hr.const_sub 3).pow 2).const_mul (-(1 / 8 : ℝ))).mul hlin).congr_deriv ?_
  have halg : ∀ u v : ℝ, u ≠ 0 → u ^ 2 = v →
      -(1 / 8 : ℝ) * (↑(2 : ℕ) * (3 - u) ^ (2 - 1) * -((-4) / (2 * u))) * v +
        -(1 / 8) * (3 - u) ^ 2 * (-4) =
      1 / 2 * (3 - u) * (3 - 2 * u) := fun u v hu huv ↦ by
    subst huv; rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one]; field_simp [hu]; ring
  exact halg _ _ hrne hr2

private lemma hasDerivAt_sharpV (x : ℝ) : HasDerivAt sharpV (sharpdV x) x := by
  rcases lt_trichotomy x 2 with hlt | rfl | hgt
  · refine (hasDerivAt_sharpLeft (by linarith)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
        simp [sharpV, le_of_lt (show s < 2 from hs)]) |>.congr_deriv ?_
    simp [sharpdV, hlt.le]
  · have h2 : sharpdV 2 = 1 := by norm_num [sharpdV]
    rw [h2]
    have hIic : HasDerivWithinAt sharpV 1 (Iic 2) 2 :=
      ((hasDerivAt_sharpLeft (by norm_num)).congr_deriv (by norm_num)).hasDerivWithinAt.congr_of_mem
        (fun s hs ↦ by simp [sharpV, show s ≤ 2 from hs]) (by simp)
    have hIci : HasDerivWithinAt sharpV 1 (Ici 2) 2 :=
      ((hasDerivAt_id (2 : ℝ)).sub_const (5 / 2)).hasDerivWithinAt.congr_of_mem (fun s hs ↦ by
        rcases eq_or_lt_of_le (show (2 : ℝ) ≤ s from hs) with rfl | hlt
        · norm_num [sharpV]
        · simp [sharpV, not_le_of_gt hlt]) (by simp)
    exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := (2 : ℝ))]; exact hIic.union hIci)
  · refine (((hasDerivAt_id x).sub_const (5 / 2)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
        simp [sharpV, not_le_of_gt (show 2 < s from hs)])).congr_deriv ?_
    simp [sharpdV, not_le_of_gt hgt]

private lemma continuous_sharpdV : Continuous sharpdV := by
  refine Continuous.if_le ?_ continuous_const continuous_id continuous_const fun _ h ↦ by
    subst h; norm_num
  exact (continuous_const.mul (continuous_const.sub
    ((continuous_const.sub (continuous_const.mul continuous_id)).sqrt))).mul
    (continuous_const.sub (continuous_const.mul
      ((continuous_const.sub (continuous_const.mul continuous_id)).sqrt)))

private lemma sharpH_props :
    (∀ z : ℝ × ℝ, DifferentiableAt ℝ sharpH z ∧ sympGrad sharpH z = (z.2, -sharpdV z.1)) ∧
      ContDiffOn ℝ 2 sharpH {z : ℝ × ℝ | 2 < z.1} := by
  have hfd : ∀ z : ℝ × ℝ, HasFDerivAt sharpH
      (sharpdV z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    fun z ↦ by
      have h1 := (hasDerivAt_sharpV z.1).comp_hasFDerivAt z
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have h2 := ((hasDerivAt_pow 2 z.2).div_const 2).comp_hasFDerivAt z
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      refine (h2.add h1).congr_fderiv ?_
      ext <;> simp [add_comm]
  refine ⟨fun z ↦ ⟨(hfd z).differentiableAt, ?_⟩, ?_⟩
  · rw [sympGrad_apply, (hfd z).fderiv]; ext <;> simp
  · refine ((((contDiff_snd.pow 2).div_const 2).add
      (contDiff_fst.sub (contDiff_const (c := (5 / 2 : ℝ))))).contDiffOn
        (s := {z : ℝ × ℝ | 2 < z.1})).congr fun z hz ↦ ?_
    simp [sharpH, sharpV, not_le_of_gt (show (2 : ℝ) < z.1 from hz)]

private noncomputable def sharpX₀ (t : ℝ) : ℝ :=
  if t < -1 then 3 * Real.exp (t + 1) - Real.exp (2 * (t + 1))
  else if t ≤ 1 then 5 / 2 - t ^ 2 / 2
  else 3 * Real.exp (-(t - 1)) - Real.exp (2 * -(t - 1))

private noncomputable def sharpY₀ (t : ℝ) : ℝ :=
  if t < -1 then 3 * Real.exp (t + 1) - 2 * Real.exp (2 * (t + 1))
  else if t ≤ 1 then -t
  else -3 * Real.exp (-(t - 1)) + 2 * Real.exp (2 * -(t - 1))

private noncomputable def sharpQ₀ (t : ℝ) : ℝ × ℝ := (sharpX₀ t, sharpY₀ t)

private lemma sharpQ₀_homoclinic :
    (∀ t : ℝ, HasDerivAt sharpQ₀ (sympGrad sharpH (sharpQ₀ t)) t) ∧
      (∀ t : ℝ, sharpH (sharpQ₀ t) = 0) ∧
      Tendsto sharpQ₀ atBot (𝓝 (0, 0)) ∧ Tendsto sharpQ₀ atTop (𝓝 (0, 0)) ∧
      (∀ t : ℝ, t ≤ -1 → sharpX₀ t ≤ 2) ∧ (∀ t : ℝ, 0 ≤ t → sharpY₀ t ≤ 0) := by
  have hexp2 : ∀ u : ℝ, Real.exp (2 * u) = Real.exp u ^ 2 := fun u ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
  have hxL : ∀ s : ℝ, HasDerivAt (fun r ↦ 3 * Real.exp (r + 1) - Real.exp (2 * (r + 1)))
      (3 * Real.exp (s + 1) - 2 * Real.exp (2 * (s + 1))) s := fun s ↦ by
    have h1 := ((Real.hasDerivAt_exp (s + 1)).comp s
      ((hasDerivAt_id s).add_const 1)).const_mul 3
    have h2 := ((Real.hasDerivAt_exp (2 * (s + 1))).comp s
      (((hasDerivAt_id s).add_const 1).const_mul 2))
    exact (h1.sub h2).congr_deriv (by simp; ring)
  have hxM : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ 5 / 2 - r ^ 2 / 2) (-s) s := fun s ↦
    ((hasDerivAt_const s (5 / 2 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv
      (by simp)
  have hxR : ∀ s : ℝ, HasDerivAt (fun r ↦ 3 * Real.exp (-(r - 1)) - Real.exp (2 * -(r - 1)))
      (-3 * Real.exp (-(s - 1)) + 2 * Real.exp (2 * -(s - 1))) s := fun s ↦ by
    have h1 := ((Real.hasDerivAt_exp (-(s - 1))).comp s
      (((hasDerivAt_id s).sub_const 1).neg)).const_mul 3
    have h2 := ((Real.hasDerivAt_exp (2 * -(s - 1))).comp s
      ((((hasDerivAt_id s).sub_const 1).neg).const_mul 2))
    exact (h1.sub h2).congr_deriv (by simp; ring)
  have hxD : ∀ t : ℝ, HasDerivAt sharpX₀ (sharpY₀ t) t := fun t ↦ by
    rcases lt_trichotomy t (-1) with hlt1 | rfl | hgt1
    · refine ((hxL t).congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hlt1) fun s hs ↦ by
        simp [sharpX₀, show s < -1 from hs])).congr_deriv (by simp [sharpY₀, hlt1])
    · have h1 : HasDerivWithinAt sharpX₀ (sharpY₀ (-1)) (Iic (-1)) (-1) :=
        ((hxL (-1)).congr_deriv (by norm_num [sharpY₀])).hasDerivWithinAt.congr_of_mem
          (fun s hs ↦ by
            rcases eq_or_lt_of_le (show s ≤ -1 from hs) with rfl | hlt
            · norm_num [sharpX₀]
            · simp [sharpX₀, hlt]) (by simp)
      have h2 : HasDerivWithinAt sharpX₀ (sharpY₀ (-1)) (Ici (-1)) (-1) :=
        ((hxM (-1)).congr_deriv (by norm_num [sharpY₀])).hasDerivWithinAt.congr_of_eventuallyEq
          (eventually_of_mem (Ico_mem_nhdsGE (by norm_num : (-1 : ℝ) < 1)) fun s hs ↦ by
            simp [sharpX₀, not_lt_of_ge hs.1, le_of_lt hs.2]) (by norm_num [sharpX₀])
      exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := (-1 : ℝ))]; exact h1.union h2)
    · rcases lt_trichotomy t 1 with hlt2 | rfl | hgt2
      · refine ((hxM t).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hgt1 hlt2)
          fun s hs ↦ by simp [sharpX₀, not_lt_of_ge (le_of_lt hs.1), le_of_lt hs.2])).congr_deriv
            (by simp [sharpY₀, not_lt_of_ge (le_of_lt hgt1), le_of_lt hlt2])
      · have h1 : HasDerivWithinAt sharpX₀ (sharpY₀ 1) (Iic 1) 1 :=
          ((hxM 1).congr_deriv (by norm_num [sharpY₀])).hasDerivWithinAt.congr_of_eventuallyEq
            (eventually_of_mem (Ioc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 1)) fun s hs ↦ by
              simp [sharpX₀, not_lt_of_ge (le_of_lt hs.1), hs.2]) (by norm_num [sharpX₀])
        have h2 : HasDerivWithinAt sharpX₀ (sharpY₀ 1) (Ici 1) 1 :=
          ((hxR 1).congr_deriv (by norm_num [sharpY₀])).hasDerivWithinAt.congr_of_mem
            (fun s hs ↦ by
              rcases eq_or_lt_of_le (show (1 : ℝ) ≤ s from hs) with rfl | hlt
              · norm_num [sharpX₀]
              · simp [sharpX₀, not_le_of_gt hlt, (by linarith : ¬ s < -1)]) (by simp)
        exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := (1 : ℝ))]; exact h1.union h2)
      · refine ((hxR t).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hgt2) fun s hs ↦ by
          have hs1 : 1 < s := hs
          simp [sharpX₀, not_le_of_gt hs1, (by linarith : ¬ s < -1)])).congr_deriv
            (by simp [sharpY₀, not_le_of_gt hgt2, (by linarith : ¬ t < -1)])
  have hy_tail : ∀ u : ℝ, 0 < u → u ≤ 1 →
      sharpdV (3 * u - u ^ 2) = (1 / 2) * (2 * u) * (4 * u - 3) := fun u hu0 hu1 ↦ by
    have hxle : 3 * u - u ^ 2 ≤ 2 := by nlinarith
    have hsq : 9 - 4 * (3 * u - u ^ 2) = (3 - 2 * u) ^ 2 := by ring
    simp only [sharpdV, hxle, ↓reduceIte, hsq, Real.sqrt_sq (by linarith : 0 ≤ 3 - 2 * u)]
    ring
  have hH_tail : ∀ u : ℝ, 0 < u → u ≤ 1 →
      (3 * u - 2 * u ^ 2) ^ 2 / 2 + sharpV (3 * u - u ^ 2) = 0 := fun u hu0 hu1 ↦ by
    have hxle : 3 * u - u ^ 2 ≤ 2 := by nlinarith
    have hsq : 9 - 4 * (3 * u - u ^ 2) = (3 - 2 * u) ^ 2 := by ring
    simp only [sharpV, hxle, ↓reduceIte, hsq, Real.sqrt_sq (by linarith : 0 ≤ 3 - 2 * u)]
    ring
  have hyL : ∀ s : ℝ, HasDerivAt (fun r ↦ 3 * Real.exp (r + 1) - 2 * Real.exp (2 * (r + 1)))
      (3 * Real.exp (s + 1) - 4 * Real.exp (2 * (s + 1))) s := fun s ↦ by
    have h1 := ((Real.hasDerivAt_exp (s + 1)).comp s
      ((hasDerivAt_id s).add_const 1)).const_mul 3
    have h2 := ((Real.hasDerivAt_exp (2 * (s + 1))).comp s
      (((hasDerivAt_id s).add_const 1).const_mul 2)).const_mul 2
    exact (h1.sub h2).congr_deriv (by simp; ring)
  have hyR : ∀ s : ℝ, HasDerivAt (fun r ↦ -3 * Real.exp (-(r - 1)) + 2 * Real.exp (2 * -(r - 1)))
      (3 * Real.exp (-(s - 1)) - 4 * Real.exp (2 * -(s - 1))) s := fun s ↦ by
    have h1 := ((Real.hasDerivAt_exp (-(s - 1))).comp s
      (((hasDerivAt_id s).sub_const 1).neg)).const_mul (-3)
    have h2 := ((Real.hasDerivAt_exp (2 * -(s - 1))).comp s
      ((((hasDerivAt_id s).sub_const 1).neg).const_mul 2)).const_mul 2
    exact (h1.add h2).congr_deriv (by simp; ring)
  have hy_eqL : ∀ s ≤ -1, -sharpdV (sharpX₀ s) =
      3 * Real.exp (s + 1) - 4 * Real.exp (2 * (s + 1)) := fun s hs ↦ by
    have hu0 : 0 < Real.exp (s + 1) := Real.exp_pos _
    have hu1 : Real.exp (s + 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hx : sharpX₀ s = 3 * Real.exp (s + 1) - Real.exp (s + 1) ^ 2 := by
      rcases eq_or_lt_of_le hs with rfl | hlt
      · norm_num [sharpX₀]
      · simp only [sharpX₀, hlt, ↓reduceIte, hexp2]
    rw [hx, hy_tail _ hu0 hu1, hexp2]; ring
  have hy_eqR : ∀ s ≥ 1, -sharpdV (sharpX₀ s) =
      3 * Real.exp (-(s - 1)) - 4 * Real.exp (2 * -(s - 1)) := fun s hs ↦ by
    have hu0 : 0 < Real.exp (-(s - 1)) := Real.exp_pos _
    have hu1 : Real.exp (-(s - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hx : sharpX₀ s = 3 * Real.exp (-(s - 1)) - Real.exp (-(s - 1)) ^ 2 := by
      rcases eq_or_lt_of_le hs with rfl | hlt
      · norm_num [sharpX₀]
      · simp only [sharpX₀, not_le_of_gt hlt, (by linarith : ¬ s < -1), ↓reduceIte, hexp2]
    rw [hx, hy_tail _ hu0 hu1, hexp2]; ring
  have hy_eqM : ∀ s ∈ Icc (-1 : ℝ) 1, -sharpdV (sharpX₀ s) = -1 := fun s hs ↦ by
    have hx : sharpX₀ s = 5 / 2 - s ^ 2 / 2 := by
      simp [sharpX₀, not_lt_of_ge hs.1, hs.2]
    have hx2 : 2 ≤ sharpX₀ s := by rw [hx]; nlinarith [hs.1, hs.2]
    rcases eq_or_lt_of_le hx2 with heq | hgt
    · rw [← heq]; norm_num [sharpdV]
    · simp [sharpdV, not_le_of_gt hgt]
  have hyD : ∀ t : ℝ, HasDerivAt sharpY₀ (-sharpdV (sharpX₀ t)) t := fun t ↦ by
    rcases lt_trichotomy t (-1) with hlt1 | rfl | hgt1
    · refine ((hyL t).congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hlt1) fun s hs ↦ by
        simp [sharpY₀, show s < -1 from hs])).congr_deriv (hy_eqL t hlt1.le).symm
    · have h1 : HasDerivWithinAt sharpY₀ (-sharpdV (sharpX₀ (-1))) (Iic (-1)) (-1) :=
        ((hyL (-1)).congr_deriv (hy_eqL (-1) le_rfl).symm).hasDerivWithinAt.congr_of_mem
          (fun s hs ↦ by
            rcases eq_or_lt_of_le (show s ≤ -1 from hs) with rfl | hlt
            · norm_num [sharpY₀]
            · simp [sharpY₀, hlt]) (by simp)
      have h2 : HasDerivWithinAt sharpY₀ (-sharpdV (sharpX₀ (-1))) (Ici (-1)) (-1) :=
        (((hasDerivAt_id (-1 : ℝ)).neg).congr_deriv (by
          rw [hy_eqM (-1) ⟨le_rfl, by norm_num⟩])).hasDerivWithinAt.congr_of_eventuallyEq
          (eventually_of_mem (Ico_mem_nhdsGE (by norm_num : (-1 : ℝ) < 1)) fun s hs ↦ by
            simp [sharpY₀, not_lt_of_ge hs.1, le_of_lt hs.2]) (by norm_num [sharpY₀])
      exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := (-1 : ℝ))]; exact h1.union h2)
    · rcases lt_trichotomy t 1 with hlt2 | rfl | hgt2
      · refine (((hasDerivAt_id t).neg).congr_of_eventuallyEq
          (eventually_of_mem (Ioo_mem_nhds hgt1 hlt2) fun s hs ↦ by
            simp [sharpY₀, not_lt_of_ge (le_of_lt hs.1), le_of_lt hs.2])).congr_deriv
              (hy_eqM t ⟨le_of_lt hgt1, le_of_lt hlt2⟩).symm
      · have h1 : HasDerivWithinAt sharpY₀ (-sharpdV (sharpX₀ 1)) (Iic 1) 1 :=
          (((hasDerivAt_id (1 : ℝ)).neg).congr_deriv (by
            rw [hy_eqM 1 ⟨by norm_num, le_rfl⟩])).hasDerivWithinAt.congr_of_eventuallyEq
            (eventually_of_mem (Ioc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 1)) fun s hs ↦ by
              simp [sharpY₀, not_lt_of_ge (le_of_lt hs.1), hs.2]) (by norm_num [sharpY₀])
        have h2 : HasDerivWithinAt sharpY₀ (-sharpdV (sharpX₀ 1)) (Ici 1) 1 :=
          ((hyR 1).congr_deriv (hy_eqR 1 le_rfl).symm).hasDerivWithinAt.congr_of_mem
            (fun s hs ↦ by
              rcases eq_or_lt_of_le (show (1 : ℝ) ≤ s from hs) with rfl | hlt
              · norm_num [sharpY₀]
              · simp [sharpY₀, not_le_of_gt hlt, (by linarith : ¬ s < -1)]) (by simp)
        exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := (1 : ℝ))]; exact h1.union h2)
      · refine ((hyR t).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hgt2) fun s hs ↦ by
          have hs1 : 1 < s := hs
          simp [sharpY₀, not_le_of_gt hs1, (by linarith : ¬ s < -1)])).congr_deriv
            (hy_eqR t hgt2.le).symm
  refine ⟨fun t ↦ ((hxD t).prodMk (hyD t)).congr_deriv (by
    rw [(sharpH_props.1 (sharpQ₀ t)).2]; rfl), fun t ↦ ?_, ?_, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · by_cases hlt1 : t < -1
    · have hu0 : 0 < Real.exp (t + 1) := Real.exp_pos _
      have hu1 : Real.exp (t + 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      simp only [sharpH, sharpQ₀, sharpX₀, sharpY₀, hlt1, ↓reduceIte, hexp2]
      exact hH_tail (Real.exp (t + 1)) hu0 hu1
    · by_cases hle1 : t ≤ 1
      · simp only [sharpH, sharpQ₀, sharpX₀, sharpY₀, hlt1, hle1, ↓reduceIte]
        have hx2 : 2 ≤ 5 / 2 - t ^ 2 / 2 := by nlinarith [not_lt.mp hlt1]
        rcases eq_or_lt_of_le hx2 with heq | hgt
        · rw [← heq]; have ht1 : t ^ 2 = 1 := by linarith
          norm_num [sharpV]; linarith
        · simp only [sharpV, not_le_of_gt hgt, ↓reduceIte]; ring
      · have hu0 : 0 < Real.exp (-(t - 1)) := Real.exp_pos _
        have hu1 : Real.exp (-(t - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        simp only [sharpH, sharpQ₀, sharpX₀, sharpY₀, hlt1, hle1, ↓reduceIte, hexp2]
        rw [show (-3 * Real.exp (-(t - 1)) + 2 * Real.exp (-(t - 1)) ^ 2) ^ 2 =
          (3 * Real.exp (-(t - 1)) - 2 * Real.exp (-(t - 1)) ^ 2) ^ 2 by ring]
        exact hH_tail (Real.exp (-(t - 1))) hu0 hu1
  · have hbot1 : Tendsto (fun t : ℝ ↦ Real.exp (t + 1)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b ↦
        eventually_atBot.mpr ⟨b - 1, fun t ht ↦ by linarith⟩)
    have hbot2 : Tendsto (fun t : ℝ ↦ Real.exp (2 * (t + 1))) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b ↦
        eventually_atBot.mpr ⟨b / 2 - 1, fun t ht ↦ by linarith⟩)
    have hev_bot : sharpQ₀ =ᶠ[atBot] fun t : ℝ ↦
        (3 * Real.exp (t + 1) - Real.exp (2 * (t + 1)),
         3 * Real.exp (t + 1) - 2 * Real.exp (2 * (t + 1))) :=
      eventually_atBot.mpr ⟨(-2 : ℝ), fun t ht ↦ by
        simp [sharpQ₀, sharpX₀, sharpY₀, (by linarith : t < -1)]⟩
    refine Tendsto.congr' hev_bot.symm ?_
    simpa [nhds_prod_eq] using
      (((tendsto_const_nhds (x := (3 : ℝ))).mul hbot1).sub hbot2).prodMk
        (((tendsto_const_nhds (x := (3 : ℝ))).mul hbot1).sub
          ((tendsto_const_nhds (x := (2 : ℝ))).mul hbot2))
  · have htop1 : Tendsto (fun t : ℝ ↦ Real.exp (-(t - 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b ↦
        eventually_atTop.mpr ⟨1 - b, fun t ht ↦ by linarith⟩)
    have htop2 : Tendsto (fun t : ℝ ↦ Real.exp (2 * -(t - 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b ↦
        eventually_atTop.mpr ⟨1 - b / 2, fun t ht ↦ by linarith⟩)
    have hev_top : sharpQ₀ =ᶠ[atTop] fun t : ℝ ↦
        (3 * Real.exp (-(t - 1)) - Real.exp (2 * -(t - 1)),
         -3 * Real.exp (-(t - 1)) + 2 * Real.exp (2 * -(t - 1))) :=
      eventually_atTop.mpr ⟨(2 : ℝ), fun t ht ↦ by
        simp [sharpQ₀, sharpX₀, sharpY₀, (by linarith : ¬ t < -1), (by linarith : ¬ t ≤ 1)]⟩
    refine Tendsto.congr' hev_top.symm ?_
    simpa [nhds_prod_eq] using
      (((tendsto_const_nhds (x := (3 : ℝ))).mul htop1).sub htop2).prodMk
        (((tendsto_const_nhds (x := (-3 : ℝ))).mul htop1).add
          ((tendsto_const_nhds (x := (2 : ℝ))).mul htop2))
  · rcases eq_or_lt_of_le ht with rfl | hlt
    · norm_num [sharpX₀]
    · simp only [sharpX₀, hlt, ↓reduceIte, hexp2]
      have hu0 : 0 < Real.exp (t + 1) := Real.exp_pos _
      have hu1 : Real.exp (t + 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
  · by_cases hle1 : t ≤ 1
    · simp [sharpY₀, (by linarith : ¬ t < -1), hle1, ht]
    · simp only [sharpY₀, (by linarith : ¬ t < -1), hle1, ↓reduceIte, hexp2]
      have hu0 : 0 < Real.exp (-(t - 1)) := Real.exp_pos _
      have hu1 : Real.exp (-(t - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith

private lemma sharpX₀_le_two (t : ℝ) (ht : t ≤ -1) : sharpX₀ t ≤ 2 :=
  sharpQ₀_homoclinic.2.2.2.2.1 t ht

private lemma sharpY₀_nonpos (t : ℝ) (ht : 0 ≤ t) : sharpY₀ t ≤ 0 :=
  sharpQ₀_homoclinic.2.2.2.2.2 t ht

private lemma bump_antideriv_props {ψ : ℝ → ℝ} (hψc : Continuous ψ)
    (hψsupp : ∀ t : ℝ, t ∉ Ioo (-3 / 4 : ℝ) (-1 / 4) → ψ t = 0)
    (hψ01 : ∀ t : ℝ, 0 ≤ ψ t ∧ ψ t ≤ 1) :
    let Ψ : ℝ → ℝ := fun t ↦ ∫ r in (-1 : ℝ)..t, ψ r
    (∀ t : ℝ, HasDerivAt Ψ (ψ t) t) ∧
      (∀ t : ℝ, t ≤ -3 / 4 → Ψ t = 0) ∧
      (∀ t : ℝ, -1 / 4 ≤ t → Ψ t = Ψ 0) ∧
      (Ψ 0 = ∫ r : ℝ, ψ r) ∧
      (∀ t : ℝ, 0 ≤ Ψ t ∧ Ψ t ≤ 1 / 2) ∧
      ((∃ c ∈ Ioo (-3 / 4 : ℝ) (-1 / 4), 0 < ψ c) → 0 < Ψ 0) := by
  dsimp only
  let Ψ : ℝ → ℝ := fun t ↦ ∫ r in (-1 : ℝ)..t, ψ r
  have hzero_left : ∀ t : ℝ, t ≤ -3 / 4 → Ψ t = 0 := fun t ht ↦ by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ ?_).trans
      intervalIntegral.integral_zero
    apply hψsupp; intro hmem
    rcases Set.mem_uIcc.mp hr with h1 | h1 <;> linarith [h1.1, h1.2, hmem.1]
  have hconst_right : ∀ t : ℝ, -1 / 4 ≤ t → Ψ t = Ψ 0 := fun t ht ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hψc.intervalIntegrable (μ := volume) (-1) 0) (hψc.intervalIntegrable (μ := volume) 0 t)
    have hz : ∫ r in (0 : ℝ)..t, ψ r = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ ?_).trans
        intervalIntegral.integral_zero
      apply hψsupp; intro hmem
      rcases Set.mem_uIcc.mp hr with h1 | h1 <;> linarith [h1.1, h1.2, hmem.2]
    dsimp [Ψ]; linarith
  have hfull : Ψ 0 = ∫ r : ℝ, ψ r := by
    dsimp [Ψ]
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦
      hψsupp r fun hmem ↦ hr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hmid : ∀ t ∈ Icc (-3 / 4 : ℝ) (-1 / 4), 0 ≤ Ψ t ∧ Ψ t ≤ 1 / 2 := fun t ht ↦ by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hψc.intervalIntegrable (μ := volume) (-1) (-3 / 4))
      (hψc.intervalIntegrable (μ := volume) (-3 / 4) t)
    have hΨt : Ψ t = ∫ r in (-3 / 4 : ℝ)..t, ψ r := by
      have hz := hzero_left (-3 / 4) le_rfl; dsimp [Ψ] at hz ⊢; linarith
    rw [hΨt]
    refine ⟨intervalIntegral.integral_nonneg ht.1 fun r _ ↦ (hψ01 r).1, ?_⟩
    have hle := intervalIntegral.integral_mono_on ht.1 (hψc.intervalIntegrable _ _)
      (_root_.intervalIntegrable_const (μ := volume)) fun r _ ↦ (hψ01 r).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    exact hle.trans (by linarith [ht.2])
  refine ⟨fun t ↦ intervalIntegral.integral_hasDerivAt_right (hψc.intervalIntegrable _ _)
      (hψc.stronglyMeasurableAtFilter volume (𝓝 t)) hψc.continuousAt,
    hzero_left, hconst_right, hfull, fun t ↦ ?_, fun ⟨c, hc, hcp⟩ ↦ ?_⟩
  · by_cases ht1 : t ≤ -3 / 4
    · change 0 ≤ Ψ t ∧ Ψ t ≤ 1 / 2; rw [hzero_left t ht1]; norm_num
    · by_cases ht2 : t ≤ -1 / 4
      · exact hmid t ⟨(not_le.mp ht1).le, ht2⟩
      · change 0 ≤ Ψ t ∧ Ψ t ≤ 1 / 2
        rw [hconst_right t (not_le.mp ht2).le, ← hconst_right (-1 / 4) le_rfl]
        exact hmid (-1 / 4) ⟨by norm_num, le_rfl⟩
  · have hpos := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (-1 : ℝ) < 0) continuousOn_const hψc.continuousOn
      (fun r _ ↦ (hψ01 r).1) ⟨c, ⟨by linarith [hc.1], by linarith [hc.2]⟩, hcp⟩
    simpa [Ψ] using hpos

private noncomputable def sharpChi : ContDiffBump (19 / 8 : ℝ) :=
  ⟨9 / 40, 3 / 10, by norm_num, by norm_num⟩

private lemma sharpChi_one {x : ℝ} (hx : x ∈ Icc (43 / 20 : ℝ) (52 / 20)) :
    sharpChi x = 1 :=
  sharpChi.one_of_mem_closedBall (by
    rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_le]
    dsimp [sharpChi]; constructor <;> linarith [hx.1, hx.2])

private lemma sharpChi_zero {x : ℝ} (hx : x ≤ 2) : sharpChi x = 0 :=
  sharpChi.zero_of_le_dist (by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    dsimp [sharpChi]; linarith)

private lemma sharpMidMem {t : ℝ} (ht : t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4)) :
    sharpX₀ t = 5 / 2 - t ^ 2 / 2 ∧ sharpY₀ t = -t ∧
      sharpX₀ t ∈ Icc (71 / 32 : ℝ) (79 / 32) := by
  have hx : sharpX₀ t = 5 / 2 - t ^ 2 / 2 := by
    simp [sharpX₀, (by linarith [ht.1] : ¬ t < -1), (by linarith [ht.2] : t ≤ 1)]
  have hy : sharpY₀ t = -t := by
    simp [sharpY₀, (by linarith [ht.1] : ¬ t < -1), (by linarith [ht.2] : t ≤ 1)]
  refine ⟨hx, hy, ?_⟩; rw [hx]
  have hsq1 : (1 / 16 : ℝ) ≤ t ^ 2 := by nlinarith [ht.2]
  have hsq2 : t ^ 2 ≤ 9 / 16 := by nlinarith [ht.1, ht.2]
  exact ⟨by linarith, by linarith⟩

private lemma sharpKillOut (F : ℝ → ℝ) (t : ℝ)
    (hF : ∀ y ∉ Ioo (1 / 4 : ℝ) (3 / 4), F y = 0)
    (u : ℝ) (hu1 : t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) → sharpChi (sharpX₀ t + u) = 1)
    (hu0 : t ≤ -1 → u = 0) :
    sharpChi (sharpX₀ t + u) * F (sharpY₀ t) =
      if t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) then F (-t) else 0 := by
  by_cases ht : t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4)
  · simp only [ht, ↓reduceIte, hu1 ht, one_mul, (sharpMidMem ht).2.1]
  · simp only [ht, ↓reduceIte]
    by_cases hle1 : t ≤ -1
    · rw [hu0 hle1, add_zero, sharpChi_zero (sharpX₀_le_two t hle1), zero_mul]
    · have hgt1 : -1 < t := not_le.mp hle1
      have hFy0 : F (sharpY₀ t) = 0 := by
        apply hF; intro hmem
        by_cases hle1' : t ≤ 1
        · have hy : sharpY₀ t = -t := by simp [sharpY₀, not_lt_of_ge hgt1.le, hle1']
          rw [hy] at hmem; exact ht ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
        · have hy := sharpY₀_nonpos t (by linarith [not_le.mp hle1'])
          linarith [hmem.1]
      rw [hFy0, mul_zero]

private lemma sharpWedgeSimp (g₁ : ℝ × ℝ → ℝ → ℝ) (x y s : ℝ) (hx2 : 2 ≤ x) :
    sympWedge (sympGrad sharpH (x, y)) (g₁ (x, y) s, 0) = g₁ (x, y) s := by
  rw [sympWedge_apply, (sharpH_props.1 (x, y)).2]
  have hd : sharpdV x = 1 := by
    rcases eq_or_lt_of_le hx2 with rfl | hgt
    · norm_num [sharpdV]
    · simp [sharpdV, not_le_of_gt hgt]
  dsimp; rw [hd]; ring

private lemma melnikov_split_sharpness_nonvacuity :
    ∃ (H : ℝ × ℝ → ℝ) (g : (ℝ × ℝ) × ℝ → ℝ × ℝ) (q₀ : ℝ → ℝ × ℝ)
      (qU qS : ℝ → ℝ → ℝ → ℝ × ℝ) (hLim : ℝ → ℝ)
      (U₀ : Set (ℝ × ℝ)) (W : Set ℝ) (t₀Star δ M' : ℝ),
      IsOpen U₀ ∧ IsOpen W ∧ t₀Star ∈ W ∧ 0 < δ ∧
        (∀ z : ℝ × ℝ, DifferentiableAt ℝ H z) ∧ ContDiffOn ℝ 2 H U₀ ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, qU t₀ ε 0 ∈ U₀ ∧ qS t₀ ε 0 ∈ U₀) ∧
        ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ qU p.1 p.2 0) (W ×ˢ Ioo (-δ) δ) ∧
        ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ qS p.1 p.2 0) (W ×ˢ Ioo (-δ) δ) ∧
        (∀ t₀ ∈ W, ∀ t ≤ 0, qU t₀ 0 t = q₀ t) ∧
        (∀ t₀ ∈ W, ∀ t ≥ 0, qS t₀ 0 t = q₀ t) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ≤ 0,
          HasDerivAt (qU t₀ ε) (sympGrad H (qU t₀ ε t) + ε • g (qU t₀ ε t, t + t₀)) t) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ≥ 0,
          HasDerivAt (qS t₀ ε) (sympGrad H (qS t₀ ε t) + ε • g (qS t₀ ε t, t + t₀)) t) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, Tendsto (fun t ↦ H (qU t₀ ε t)) atBot (𝓝 (hLim ε))) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, Tendsto (fun t ↦ H (qS t₀ ε t)) atTop (𝓝 (hLim ε))) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ,
          AEStronglyMeasurable (fun t ↦ sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀)))
            (volume.restrict (Iic 0)) ∧
          AEStronglyMeasurable (fun t ↦ sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀)))
            (volume.restrict (Ioi 0))) ∧
        (∀ t₀ ∈ W, ∀ t ≤ 0,
          Tendsto (fun ε ↦ sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀)))
            (𝓝 0) (𝓝 (sympWedge (sympGrad H (q₀ t)) (g (q₀ t, t + t₀))))) ∧
        (∀ t₀ ∈ W, ∀ t > 0,
          Tendsto (fun ε ↦ sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀)))
            (𝓝 0) (𝓝 (sympWedge (sympGrad H (q₀ t)) (g (q₀ t, t + t₀))))) ∧
        (∀ t₀ ∈ W, ∃ B : ℝ → ℝ, Integrable B ∧ ∀ ε ∈ Ioo (-δ) δ,
          (∀ t ≤ 0, |sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀))| ≤ B t) ∧
          (∀ t > 0, |sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀))| ≤ B t)) ∧
        melnikovFunction (sympGrad H) g q₀ t₀Star = 0 ∧
        HasDerivAt (melnikovFunction (sympGrad H) g q₀) M' t₀Star ∧ M' ≠ 0 ∧
        (∀ t : ℝ, HasDerivAt q₀ (sympGrad H (q₀ t)) t ∧ H (q₀ t) = 0) ∧
        Tendsto q₀ atBot (𝓝 (0, 0)) ∧ Tendsto q₀ atTop (𝓝 (0, 0)) ∧
        (∃ (O W' : Set ℝ) (τ₀ : ℝ → ℝ),
          IsOpen O ∧ (0 : ℝ) ∈ O ∧ O ⊆ Ioo (-δ) δ ∧
          IsOpen W' ∧ t₀Star ∈ W' ∧ W' ⊆ W ∧
          ContDiffOn ℝ 1 τ₀ O ∧ τ₀ 0 = t₀Star ∧ (∀ ε ∈ O, τ₀ ε ∈ W') ∧
          (∀ ε ∈ O, ε ≠ 0 → H (qU (τ₀ ε) ε 0) = H (qS (τ₀ ε) ε 0)) ∧
          (∀ ε ∈ O, ε ≠ 0 → ∀ t₀ ∈ W', H (qU t₀ ε 0) = H (qS t₀ ε 0) ↔ t₀ = τ₀ ε)) := by
  let U₀ : Set (ℝ × ℝ) := {z : ℝ × ℝ | 2 < z.1}
  have hU₀ : IsOpen U₀ := isOpen_Ioi.preimage continuous_fst
  obtain ⟨hH_diff_sg, hH_c2⟩ := sharpH_props
  obtain ⟨hq₀_ode, hq₀_H, hq₀_bot, hq₀_top, _, hY₀_nonpos⟩ := sharpQ₀_homoclinic
  have hq₀_x : ∀ t : ℝ, HasDerivAt sharpX₀ (sharpY₀ t) t := fun t ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hq₀_ode t)).congr_deriv
      (by rw [(hH_diff_sg (sharpQ₀ t)).2]; rfl)
  have hq₀_y : ∀ t : ℝ, HasDerivAt sharpY₀ (-sharpdV (sharpX₀ t)) t := fun t ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hq₀_ode t)).congr_deriv
      (by rw [(hH_diff_sg (sharpQ₀ t)).2]; rfl)
  have hq₀_cont : Continuous sharpX₀ ∧ Continuous sharpY₀ :=
    ⟨continuous_iff_continuousAt.mpr fun t ↦ (hq₀_x t).continuousAt,
     continuous_iff_continuousAt.mpr fun t ↦ (hq₀_y t).continuousAt⟩
  have hsg_cont : Continuous (sympGrad sharpH) :=
    (continuous_congr fun z ↦ (hH_diff_sg z).2).mpr
      (continuous_snd.prodMk (continuous_sharpdV.comp continuous_fst).neg)
  let φ_y : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hφ_supp : ∀ y : ℝ, y ∉ Ioo (1 / 4 : ℝ) (3 / 4) → φ_y y = 0 := fun y hy ↦
    φ_y.zero_of_le_dist (by
      rw [Real.dist_eq]; by_cases hy1 : y ≤ 1 / 4
      · rw [abs_of_nonpos (by linarith)]; dsimp [φ_y]; linarith
      · have : 3 / 4 ≤ y := by by_contra h; exact hy ⟨not_le.mp hy1, not_le.mp h⟩
        rw [abs_of_nonneg (by linarith)]; dsimp [φ_y]; linarith)
  let W : Set ℝ := Ioo 0 4
  let δ : ℝ := 1 / 40
  let t₀Star : ℝ := 1 / 2 + Real.pi / 2
  let g : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun (z, s) ↦ (sharpChi z.1 * φ_y z.2 * Real.cos s, 0)
  let α : ℝ → ℝ → ℝ := fun t₀ t ↦ ∫ r in (-1 : ℝ)..t, φ_y (-r) * Real.cos (r + t₀)
  let qU : ℝ → ℝ → ℝ → ℝ × ℝ := fun t₀ ε t ↦ (sharpX₀ t + ε * α t₀ t, sharpY₀ t)
  let qS : ℝ → ℝ → ℝ → ℝ × ℝ := fun _ _ t ↦ sharpQ₀ t
  have hW : IsOpen W := isOpen_Ioo
  have ht₀_W : t₀Star ∈ W := by
    dsimp only [W, t₀Star]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_lt_four]⟩
  have hδ : 0 < δ := by norm_num [δ]
  have hα_deriv : ∀ t₀ t : ℝ, HasDerivAt (α t₀) (φ_y (-t) * Real.cos (t + t₀)) t :=
    fun t₀ t ↦
      have hc : Continuous (fun r : ℝ ↦ φ_y (-r) * Real.cos (r + t₀)) :=
        (φ_y.continuous.comp continuous_neg).mul
          (Real.continuous_cos.comp (continuous_id.add (continuous_const (y := t₀))))
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
  have hφ_neg_supp : ∀ t : ℝ, t ∉ Ioo (-3 / 4 : ℝ) (-1 / 4) → φ_y (-t) = 0 := fun t ht ↦
    hφ_supp (-t) fun hm ↦ ht ⟨by linarith [hm.2], by linarith [hm.1]⟩
  obtain ⟨_, _, _, _, hΨ_bd, _⟩ :=
    bump_antideriv_props (ψ := fun r ↦ φ_y (-r)) (φ_y.continuous.comp continuous_neg)
      hφ_neg_supp fun _ ↦ ⟨φ_y.nonneg, φ_y.le_one⟩
  have hα_zero_left : ∀ t₀ t : ℝ, t ≤ -3 / 4 → α t₀ t = 0 := fun t₀ t ht ↦ by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ ?_).trans
      intervalIntegral.integral_zero
    have hrm : r ≤ -3 / 4 := by rcases Set.mem_uIcc.mp hr with h1 | h1 <;> linarith [h1.2]
    rw [hφ_neg_supp r fun hm ↦ by linarith [hm.1], zero_mul]
  have hα_bd : ∀ t₀ t : ℝ, t ∈ Icc (-1 : ℝ) 0 → |α t₀ t| ≤ 1 / 2 := fun t₀ t ht ↦ by
    have hci : Continuous (fun r : ℝ ↦ φ_y (-r) * Real.cos (r + t₀)) :=
      (φ_y.continuous.comp continuous_neg).mul
        (Real.continuous_cos.comp (continuous_id.add (continuous_const (y := t₀))))
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (a := (-1 : ℝ)) (b := t) (f := fun r ↦ φ_y (-r) * Real.cos (r + t₀)) ht.1
    have h2 := intervalIntegral.integral_mono_on ht.1
      (hci.norm.intervalIntegrable (μ := volume) _ _)
      ((φ_y.continuous.comp continuous_neg).intervalIntegrable (μ := volume) _ _) fun r _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg φ_y.nonneg]
        exact mul_le_of_le_one_right φ_y.nonneg (Real.abs_cos_le_one _)
    change |α t₀ t| ≤ 1 / 2; rw [← Real.norm_eq_abs]
    exact h1.trans (h2.trans (hΨ_bd t).2)
  have hα_mid : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
      sharpChi (sharpX₀ t + ε * α t₀ t) = 1 ∧ 2 ≤ sharpX₀ t + ε * α t₀ t :=
    fun t₀ _ ε hε t ht ↦ by
      have hxb := (sharpMidMem ht).2.2
      dsimp only [δ] at hε; have hε' : |ε| < 1 / 40 := abs_lt.mpr hε
      have habs : |ε * α t₀ t| < 1 / 80 := by
        rw [abs_mul]; nlinarith [hε', hα_bd t₀ t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          abs_nonneg ε, abs_nonneg (α t₀ t)]
      have hlo : 43 / 20 ≤ sharpX₀ t + ε * α t₀ t := by linarith [abs_lt.mp habs, hxb.1]
      have hhi : sharpX₀ t + ε * α t₀ t ≤ 52 / 20 := by linarith [abs_lt.mp habs, hxb.2]
      exact ⟨sharpChi_one ⟨hlo, hhi⟩, by linarith⟩
  have hqU_mem : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, qU t₀ ε 0 ∈ U₀ ∧ qS t₀ ε 0 ∈ U₀ :=
    fun t₀ _ ε hε ↦ by
      dsimp only [δ] at hε; have hε' : |ε| < 1 / 40 := abs_lt.mpr hε
      have habs : |ε * α t₀ 0| < 1 / 80 := by
        rw [abs_mul]; nlinarith [hε', hα_bd t₀ 0 ⟨by norm_num, le_rfl⟩,
          abs_nonneg ε, abs_nonneg (α t₀ 0)]
      have hx0 : sharpX₀ 0 = 5 / 2 := by norm_num [sharpX₀]
      refine ⟨?_, ?_⟩
      · change 2 < sharpX₀ 0 + ε * α t₀ 0; rw [hx0]; linarith [abs_lt.mp habs]
      · change 2 < sharpX₀ 0; rw [hx0]; norm_num
  have hα_0_eq : ∀ t₀ : ℝ, α t₀ 0 =
      Real.cos t₀ * (∫ r in (-1 : ℝ)..0, φ_y (-r) * Real.cos r) -
        Real.sin t₀ * (∫ r in (-1 : ℝ)..0, φ_y (-r) * Real.sin r) := fun t₀ ↦ by
    have hc1 : Continuous (fun r : ℝ ↦ Real.cos t₀ * (φ_y (-r) * Real.cos r)) :=
      (continuous_const (y := Real.cos t₀)).mul
        ((φ_y.continuous.comp continuous_neg).mul Real.continuous_cos)
    have hc2 : Continuous (fun r : ℝ ↦ Real.sin t₀ * (φ_y (-r) * Real.sin r)) :=
      (continuous_const (y := Real.sin t₀)).mul
        ((φ_y.continuous.comp continuous_neg).mul Real.continuous_sin)
    have heq : (fun r : ℝ ↦ φ_y (-r) * Real.cos (r + t₀)) =
        fun r ↦ Real.cos t₀ * (φ_y (-r) * Real.cos r) -
          Real.sin t₀ * (φ_y (-r) * Real.sin r) := funext fun r ↦ by rw [Real.cos_add]; ring
    dsimp [α]; rw [heq, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hqU_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ qU p.1 p.2 0) (W ×ˢ Ioo (-δ) δ) := by
    have hα0_c2 : ContDiffOn ℝ 2 (fun t₀ : ℝ ↦ α t₀ 0) univ :=
      ((Real.contDiff_cos.mul (contDiff_const (c := ∫ r in (-1 : ℝ)..0, φ_y (-r) * Real.cos r))).sub
        (Real.contDiff_sin.mul
          (contDiff_const (c := ∫ r in (-1 : ℝ)..0, φ_y (-r) * Real.sin r)))).contDiffOn.congr
        fun t₀ _ ↦ hα_0_eq t₀
    exact ((contDiffOn_const (c := sharpX₀ 0)).add (contDiffOn_snd.mul
      (hα0_c2.comp contDiffOn_fst fun _ _ ↦ Set.mem_univ _))).prodMk
        (contDiffOn_const (c := sharpY₀ 0))
  have hM_form : ∀ t₀ : ℝ,
      melnikovFunction (sympGrad sharpH) g sharpQ₀ t₀ =
        (∫ u : ℝ, φ_y (1 / 2 - u) * Real.cos u) * Real.cos (t₀ - 1 / 2) := fun t₀ ↦ by
    have hfn : (fun t : ℝ ↦ sympWedge (sympGrad sharpH (sharpQ₀ t)) (g (sharpQ₀ t, t + t₀))) =
        fun t ↦ φ_y (-t) * Real.cos (t + t₀) := funext fun t ↦ by
      have hc := sharpKillOut φ_y t hφ_supp 0 (fun h ↦ by
        rw [add_zero]; exact sharpChi_one ⟨by linarith [(sharpMidMem h).2.2.1],
          by linarith [(sharpMidMem h).2.2.2]⟩) (fun _ ↦ rfl)
      rw [add_zero] at hc
      by_cases ht : t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4)
      · have h2 : 2 ≤ sharpX₀ t := by linarith [(sharpMidMem ht).2.2.1]
        simp only [ht, ↓reduceIte] at hc
        dsimp [sharpQ₀, g]
        rw [sharpWedgeSimp (fun z s ↦ sharpChi z.1 * φ_y z.2 * Real.cos s) (sharpX₀ t) (sharpY₀ t)
          (t + t₀) h2, hc]
      · simp only [ht, ↓reduceIte] at hc
        dsimp [sharpQ₀, g]
        rw [hc, zero_mul, sympWedge_apply, mul_zero, mul_zero, sub_zero, hφ_neg_supp t ht,
          zero_mul]
    rw [melnikovFunction_apply, hfn]
    have hshift : ∫ t : ℝ, φ_y (-t) * Real.cos (t + t₀) =
        ∫ u : ℝ, φ_y (1 / 2 - u) * Real.cos (u + (t₀ - 1 / 2)) := by
      rw [← integral_add_right_eq_self (fun u ↦ φ_y (1 / 2 - u) * Real.cos (u + (t₀ - 1 / 2)))
        (1 / 2 : ℝ)]
      congr 1; ext t; ring_nf
    rw [hshift]
    have hci : ∀ ψ : ℝ → ℝ, Continuous ψ → (∀ u, |ψ u| ≤ 1) →
        Integrable (fun u : ℝ ↦ φ_y (1 / 2 - u) * ψ u) := fun ψ hψc _ ↦ by
      have hc : Continuous (fun u : ℝ ↦ φ_y (1 / 2 - u) * ψ u) :=
        (φ_y.continuous.comp ((continuous_const (y := (1 / 2 : ℝ))).sub continuous_id)).mul hψc
      refine ((hc.continuousOn.integrableOn_Icc (a := -1) (b := 1)).integrable_indicator
        measurableSet_Icc).congr (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Icc (-1 : ℝ) 1
      · simp [Set.indicator_of_mem hu]
      · have h0 : φ_y (1 / 2 - u) = 0 := hφ_supp _ fun hm ↦ hu
          ⟨by linarith [hm.2], by linarith [hm.1]⟩
        dsimp only; rw [Set.indicator_of_notMem hu, h0, zero_mul]
    have hi_c := (hci Real.cos Real.continuous_cos Real.abs_cos_le_one).const_mul
      (Real.cos (t₀ - 1 / 2))
    have hi_s := (hci Real.sin Real.continuous_sin Real.abs_sin_le_one).const_mul
      (Real.sin (t₀ - 1 / 2))
    have hodd : ∫ u : ℝ, φ_y (1 / 2 - u) * Real.sin u = 0 :=
      integral_odd_eq_zero (hci Real.sin Real.continuous_sin Real.abs_sin_le_one) fun u ↦ by
        rw [show 1 / 2 - -u = 1 / 2 + u by ring, ← φ_y.sub u, Real.sin_neg]; ring
    have heq : (fun u : ℝ ↦ φ_y (1 / 2 - u) * Real.cos (u + (t₀ - 1 / 2))) =
        fun u ↦ (Real.cos (t₀ - 1 / 2) * (φ_y (1 / 2 - u) * Real.cos u) -
          Real.sin (t₀ - 1 / 2) * (φ_y (1 / 2 - u) * Real.sin u)) := funext fun u ↦ by
      rw [Real.cos_add]; ring
    rw [heq, integral_sub hi_c hi_s, integral_const_mul, integral_const_mul, hodd, mul_zero,
      sub_zero, mul_comm]
  let C_M : ℝ := ∫ u : ℝ, φ_y (1 / 2 - u) * Real.cos u
  have hCM_pos : 0 < C_M := by
    have hc : Continuous (fun u : ℝ ↦ φ_y (1 / 2 - u) * Real.cos u) :=
      (φ_y.continuous.comp ((continuous_const (y := (1 / 2 : ℝ))).sub continuous_id)).mul
        Real.continuous_cos
    have hsupp : ∀ u : ℝ, u ∉ Ioo (-1 / 4 : ℝ) (1 / 4) → φ_y (1 / 2 - u) * Real.cos u = 0 :=
      fun u hu ↦ by rw [hφ_supp _ fun hm ↦ hu ⟨by linarith [hm.2], by linarith [hm.1]⟩, zero_mul]
    have hnn : ∀ u : ℝ, 0 ≤ φ_y (1 / 2 - u) * Real.cos u := fun u ↦ by
      by_cases hu : u ∈ Ioo (-1 / 4 : ℝ) (1 / 4)
      · exact mul_nonneg φ_y.nonneg (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [hu.1, Real.pi_gt_d2], by linarith [hu.2, Real.pi_gt_d2]⟩)
      · rw [hsupp u hu]
    have hfull : ∫ u : ℝ, φ_y (1 / 2 - u) * Real.cos u =
        ∫ u in (-1 / 4 : ℝ)..(1 / 4), φ_y (1 / 2 - u) * Real.cos u := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-1 / 4 : ℝ) (1 / 4))
        fun u hu ↦ hsupp u fun hm ↦ hu ⟨hm.1, hm.2.le⟩).symm
    rw [show C_M = _ from hfull]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ ↦ (0 : ℝ)) (by norm_num) continuousOn_const hc.continuousOn (fun u _ ↦ hnn u)
      ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩ |>.trans_le' (by simp)
    have h1 : φ_y (1 / 2) = 1 :=
      φ_y.one_of_mem_closedBall (Metric.mem_closedBall_self φ_y.rIn_pos.le)
    rw [sub_zero, h1, Real.cos_zero, mul_one]; exact zero_lt_one
  have hM_zero : melnikovFunction (sympGrad sharpH) g sharpQ₀ t₀Star = 0 := by
    rw [hM_form]; simp [t₀Star]
  have hM_deriv : HasDerivAt (melnikovFunction (sympGrad sharpH) g sharpQ₀) (-C_M) t₀Star := by
    have hd := ((Real.hasDerivAt_cos (t₀Star - 1 / 2)).comp t₀Star
      ((hasDerivAt_id t₀Star).sub_const (1 / 2))).const_mul C_M
    have heq : (fun t₀ ↦ C_M * Real.cos (t₀ - 1 / 2)) =
        melnikovFunction (sympGrad sharpH) g sharpQ₀ := funext fun t₀ ↦ (hM_form t₀).symm
    rw [← heq]; refine hd.congr_deriv ?_; simp [t₀Star]
  have hqU_ode : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ≤ 0,
      HasDerivAt (qU t₀ ε)
        (sympGrad sharpH (qU t₀ ε t) + ε • g (qU t₀ ε t, t + t₀)) t :=
    fun t₀ ht₀ ε hε t ht0 ↦ by
      have hd1 := (hq₀_x t).add ((hα_deriv t₀ t).const_mul ε)
      have hd2 := hq₀_y t
      refine (hd1.prodMk hd2).congr_deriv ?_
      have hgx : sharpChi (sharpX₀ t + ε * α t₀ t) * φ_y (sharpY₀ t) =
          if t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) then φ_y (-t) else 0 :=
        sharpKillOut φ_y t hφ_supp (ε * α t₀ t) (fun ht ↦ (hα_mid t₀ ht₀ ε hε t ht).1)
          fun hle1 ↦ by rw [hα_zero_left t₀ t (by linarith), mul_zero]
      have hsg : sympGrad sharpH (qU t₀ ε t) =
          (sharpY₀ t, -sharpdV (sharpX₀ t + ε * α t₀ t)) := (hH_diff_sg (qU t₀ ε t)).2
      have hdV_eq : sharpdV (sharpX₀ t + ε * α t₀ t) = sharpdV (sharpX₀ t) := by
        by_cases hlt : t ≤ -3 / 4
        · rw [hα_zero_left t₀ t hlt, mul_zero, add_zero]
        · have hgt : -3 / 4 < t := not_le.mp hlt
          have hx_eq : sharpX₀ t = 5 / 2 - t ^ 2 / 2 := by
            simp [sharpX₀, (by linarith : ¬ t < -1), (by linarith : t ≤ 1)]
          have hsq : t ^ 2 < 9 / 16 := by nlinarith
          dsimp only [δ] at hε; have hε' : |ε| < 1 / 40 := abs_lt.mpr hε
          have habs : |ε * α t₀ t| < 1 / 80 := by
            rw [abs_mul]; nlinarith [hε', hα_bd t₀ t ⟨by linarith, ht0⟩,
              abs_nonneg ε, abs_nonneg (α t₀ t)]
          have h2a : 2 < sharpX₀ t + ε * α t₀ t := by
            rw [hx_eq]; linarith [abs_lt.mp habs]
          have h2b : 2 < sharpX₀ t := by rw [hx_eq]; linarith
          simp [sharpdV, not_le_of_gt h2a, not_le_of_gt h2b]
      have hgx' : sharpChi (sharpX₀ t + ε * α t₀ t) * φ_y (sharpY₀ t) * Real.cos (t + t₀) =
          φ_y (-t) * Real.cos (t + t₀) := by
        rw [hgx]; split_ifs with hm
        · rfl
        · rw [hφ_neg_supp t hm, zero_mul]
      ext
      · dsimp only [qU, g, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [congrArg Prod.fst hsg, hgx']
      · dsimp only [qU, g, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [congrArg Prod.snd hsg, hdV_eq, mul_zero, add_zero]
  have hqS_ode : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ≥ 0,
      HasDerivAt (qS t₀ ε)
        (sympGrad sharpH (qS t₀ ε t) + ε • g (qS t₀ ε t, t + t₀)) t :=
    fun t₀ _ ε _ t ht ↦ by
      have hφ0 : φ_y (sharpY₀ t) = 0 := hφ_supp _ fun hm ↦ by
        linarith [hY₀_nonpos t ht, hm.1]
      refine (hq₀_ode t).congr_deriv ?_
      dsimp [qS, g, sharpQ₀]; rw [hφ0, mul_zero, zero_mul]; ext <;> simp
  have hqU_lim : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ,
      Tendsto (fun t ↦ sharpH (qU t₀ ε t)) atBot (𝓝 0) := fun t₀ _ ε _ ↦
    Tendsto.congr' (eventually_atBot.mpr ⟨-1, fun t ht ↦ by
      dsimp [qU]; rw [hα_zero_left t₀ t (by linarith), mul_zero, add_zero]
      exact (hq₀_H t).symm⟩) tendsto_const_nhds
  have hqS_lim : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ,
      Tendsto (fun t ↦ sharpH (qS t₀ ε t)) atTop (𝓝 0) := fun _ _ _ _ ↦ by
    simp [qS, hq₀_H]
  have hqU_cont : ∀ t₀ ε, Continuous (qU t₀ ε) := fun t₀ ε ↦
    (hq₀_cont.1.add ((continuous_const (y := ε)).mul (continuous_iff_continuousAt.mpr fun t ↦
      (hα_deriv t₀ t).continuousAt))).prodMk hq₀_cont.2
  have hg_cont : Continuous g :=
    (((sharpChi.continuous.comp (continuous_fst.comp continuous_fst)).mul
      (φ_y.continuous.comp (continuous_snd.comp continuous_fst))).mul
      (Real.continuous_cos.comp continuous_snd)).prodMk (continuous_const (y := (0 : ℝ)))
  have hmeas : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ,
      AEStronglyMeasurable
        (fun t ↦ sympWedge (sympGrad sharpH (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀)))
        (volume.restrict (Iic 0)) ∧
      AEStronglyMeasurable
        (fun t ↦ sympWedge (sympGrad sharpH (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀)))
        (volume.restrict (Ioi 0)) := fun t₀ _ ε _ ↦ by
    have hw : ∀ q : ℝ → ℝ × ℝ, Continuous q → Continuous fun t ↦
        sympWedge (sympGrad sharpH (q t)) (g (q t, t + t₀)) := fun q hqc ↦ by
      simp_rw [sympWedge_apply]
      have h1 := hsg_cont.comp hqc
      have h2 := hg_cont.comp (hqc.prodMk (continuous_id.add (continuous_const (y := t₀))))
      exact ((continuous_fst.comp h1).mul (continuous_snd.comp h2)).sub
        ((continuous_snd.comp h1).mul (continuous_fst.comp h2))
    exact ⟨(hw _ (hqU_cont t₀ ε)).aestronglyMeasurable.restrict,
      (hw _ (hq₀_cont.1.prodMk hq₀_cont.2)).aestronglyMeasurable.restrict⟩
  have htend_U : ∀ t₀ ∈ W, ∀ t ≤ 0,
      Tendsto (fun ε ↦ sympWedge (sympGrad sharpH (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀)))
        (𝓝 0) (𝓝 (sympWedge (sympGrad sharpH (sharpQ₀ t)) (g (sharpQ₀ t, t + t₀)))) :=
    fun t₀ _ t _ ↦ by
      have hqc : Continuous fun ε ↦ qU t₀ ε t :=
        ((continuous_const (y := sharpX₀ t)).add
          (continuous_id.mul (continuous_const (y := α t₀ t)))).prodMk
            (continuous_const (y := sharpY₀ t))
      have hc : Continuous fun ε ↦
          sympWedge (sympGrad sharpH (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀)) := by
        simp_rw [sympWedge_apply]
        have h1 := hsg_cont.comp hqc
        have h2 := hg_cont.comp (hqc.prodMk (continuous_const (y := t + t₀)))
        exact ((continuous_fst.comp h1).mul (continuous_snd.comp h2)).sub
          ((continuous_snd.comp h1).mul (continuous_fst.comp h2))
      simpa [qU, sharpQ₀] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have htend_S : ∀ t₀ ∈ W, ∀ t > 0,
      Tendsto (fun ε ↦ sympWedge (sympGrad sharpH (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀)))
        (𝓝 0) (𝓝 (sympWedge (sympGrad sharpH (sharpQ₀ t)) (g (sharpQ₀ t, t + t₀)))) :=
    fun _ _ _ _ ↦ tendsto_const_nhds
  have hbound : ∀ t₀ ∈ W, ∃ B : ℝ → ℝ, Integrable B ∧ ∀ ε ∈ Ioo (-δ) δ,
      (∀ t ≤ 0, |sympWedge (sympGrad sharpH (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀))| ≤ B t) ∧
      (∀ t > 0, |sympWedge (sympGrad sharpH (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀))| ≤ B t) :=
    fun t₀ _ ↦ by
      let B : ℝ → ℝ := Set.indicator (Icc (-1 : ℝ) 0) (fun _ ↦ (1 : ℝ))
      refine ⟨B, (integrableOn_const (C := (1 : ℝ)) (by simp)).integrable_indicator
        measurableSet_Icc, fun ε hε ↦ ⟨fun t ht0 ↦ ?_, fun t htp ↦ ?_⟩⟩
      · by_cases ht1 : t ∈ Icc (-1 : ℝ) 0
        · dsimp [B]; rw [Set.indicator_of_mem ht1]
          by_cases hgt : -3 / 4 < t
          · have hx_eq : sharpX₀ t = 5 / 2 - t ^ 2 / 2 := by
              simp [sharpX₀, (by linarith : ¬ t < -1), (by linarith : t ≤ 1)]
            have hsq : t ^ 2 < 9 / 16 := by nlinarith
            dsimp only [δ] at hε; have hε' : |ε| < 1 / 40 := abs_lt.mpr hε
            have habs : |ε * α t₀ t| < 1 / 80 := by
              rw [abs_mul]; nlinarith [hε', hα_bd t₀ t ht1, abs_nonneg ε,
                abs_nonneg (α t₀ t)]
            have hx2 : 2 ≤ sharpX₀ t + ε * α t₀ t := by
              rw [hx_eq]; linarith [abs_lt.mp habs]
            rw [show qU t₀ ε t = (sharpX₀ t + ε * α t₀ t, sharpY₀ t) from rfl,
              show g ((sharpX₀ t + ε * α t₀ t, sharpY₀ t), t + t₀) =
                ((sharpChi (sharpX₀ t + ε * α t₀ t) * φ_y (sharpY₀ t) * Real.cos (t + t₀)), 0)
                from rfl,
              sharpWedgeSimp (fun z s ↦ sharpChi z.1 * φ_y z.2 * Real.cos s) _ _ _ hx2]
            rw [abs_mul, abs_mul]
            have h1 : |sharpChi (sharpX₀ t + ε * α t₀ t)| ≤ 1 :=
              abs_le.mpr ⟨by linarith [sharpChi.nonneg (x := sharpX₀ t + ε * α t₀ t)],
                sharpChi.le_one⟩
            have h2 : |φ_y (sharpY₀ t)| ≤ 1 :=
              abs_le.mpr ⟨by linarith [φ_y.nonneg (x := sharpY₀ t)], φ_y.le_one⟩
            exact (mul_le_mul ((mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq
              (one_mul 1)) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq
              (one_mul 1)
          · have hφ0 : φ_y (sharpY₀ t) = 0 := by
              by_cases hle1 : t ≤ -1
              · have hlt : t = -1 := le_antisymm hle1 ht1.1
                subst hlt; apply hφ_supp; norm_num [sharpY₀]
              · have hgt1 : -1 < t := not_le.mp hle1
                have hy : sharpY₀ t = -t := by
                  simp [sharpY₀, not_lt_of_ge hgt1.le, (by linarith : t ≤ 1)]
                apply hφ_supp; rw [hy]; intro hm; linarith [hm.2]
            dsimp [qU, g]; rw [hφ0, mul_zero, zero_mul, sympWedge_apply]
            simp only [mul_zero, sub_zero, abs_zero]
            exact zero_le_one
        · have hlt1 : t < -1 := by
            by_contra h; exact ht1 ⟨not_lt.mp h, ht0⟩
          have hχ0 : sharpChi (sharpX₀ t + ε * α t₀ t) = 0 := by
            rw [hα_zero_left t₀ t (by linarith), mul_zero, add_zero]
            exact sharpChi_zero (sharpX₀_le_two t hlt1.le)
          dsimp [qU, g]; rw [hχ0, zero_mul, zero_mul, sympWedge_apply]
          simp [B, Set.indicator_of_notMem ht1]
      · have hφ0 : φ_y (sharpY₀ t) = 0 := hφ_supp _ fun hm ↦ by
          linarith [hY₀_nonpos t htp.le, hm.1]
        dsimp [qS, g, sharpQ₀]; rw [hφ0, mul_zero, zero_mul, sympWedge_apply]
        simp [B, show t ∉ Icc (-1 : ℝ) 0 from fun hm ↦ by linarith [hm.2]]
  have hsplit := (melnikov_transversalZero_split hW ht₀_W hδ (fun z ↦ (hH_diff_sg z).1)
    hH_c2 (fun t₀ ht₀ ε hε ↦ (hqU_mem t₀ ht₀ ε hε).1)
    (fun t₀ ht₀ ε hε ↦ (hqU_mem t₀ ht₀ ε hε).2) hqU_c2
    (contDiffOn_const (c := sharpQ₀ 0)) (fun _ _ t _ ↦ by simp [qU, sharpQ₀])
    (fun _ _ _ _ ↦ rfl) hqU_ode hqS_ode hqU_lim hqS_lim
    (fun t₀ ht₀ ε hε ↦ (hmeas t₀ ht₀ ε hε).1) (fun t₀ ht₀ ε hε ↦ (hmeas t₀ ht₀ ε hε).2)
    htend_U htend_S hbound hM_zero hM_deriv (neg_ne_zero.mpr hCM_pos.ne')).2
  obtain ⟨O, W', τ₀, hO, h0O, hOsub, hW', ht₀W', hW'sub, hτc1, hτ0, hτmem, hτeq, hτuniq, _⟩ :=
    hsplit
  exact ⟨sharpH, g, sharpQ₀, qU, qS, fun _ ↦ 0, U₀, W, t₀Star, δ, -C_M,
    hU₀, hW, ht₀_W, hδ, fun z ↦ (hH_diff_sg z).1, hH_c2, hqU_mem, hqU_c2,
    contDiffOn_const (c := sharpQ₀ 0), fun _ _ t _ ↦ by simp [qU, sharpQ₀],
    fun _ _ _ _ ↦ rfl, hqU_ode, hqS_ode, hqU_lim, hqS_lim, hmeas, htend_U, htend_S,
    hbound, hM_zero, hM_deriv, neg_ne_zero.mpr hCM_pos.ne',
    fun t ↦ ⟨hq₀_ode t, hq₀_H t⟩, hq₀_bot, hq₀_top,
    O, W', τ₀, hO, h0O, hOsub, hW', ht₀W', hW'sub, hτc1, hτ0, hτmem, hτeq, hτuniq⟩

private noncomputable def sharpDegB : ContDiffBump (21 / 32 : ℝ) :=
  ⟨1 / 32, 3 / 32, by norm_num, by norm_num⟩

private noncomputable def sharpDegPhi2 : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩

private noncomputable def sharpDegB1 (y : ℝ) : ℝ := sharpDegB y

private noncomputable def sharpDegB2 (y : ℝ) : ℝ := sharpDegB (y + 5 / 16)

private noncomputable def sharpDegIntB1 (t : ℝ) : ℝ :=
  ∫ r in (-1 : ℝ)..t, sharpDegB1 (-r)

private noncomputable def sharpDegIntB2 (t : ℝ) : ℝ :=
  ∫ r in (-1 : ℝ)..t, sharpDegB2 (-r)

private noncomputable def sharpDegIntPhi2 (t : ℝ) : ℝ :=
  ∫ r in (-1 : ℝ)..t, sharpDegPhi2 (-r)

private noncomputable def sharpDegG (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  (sharpChi p.1.1 * ((sharpDegB1 p.1.2 - sharpDegB2 p.1.2) +
    sharpDegPhi2 p.1.2 * ((p.2 + p.1.2) ^ 2 + (p.1.1 - (5 / 2 - p.1.2 ^ 2 / 2)))), 0)

private noncomputable def sharpDegU (t₀ ε t : ℝ) : ℝ :=
  ε * sharpDegIntB1 t * Real.exp (ε * sharpDegIntPhi2 t) +
    (Real.exp (ε * sharpDegIntPhi2 t) - 1) * t₀ ^ 2 - ε * sharpDegIntB2 t

private lemma melnikov_split_sharpness_degenerate :
    ∃ (H : ℝ × ℝ → ℝ) (g : (ℝ × ℝ) × ℝ → ℝ × ℝ) (q₀ : ℝ → ℝ × ℝ)
      (qU qS : ℝ → ℝ → ℝ → ℝ × ℝ) (hLim : ℝ → ℝ)
      (U₀ : Set (ℝ × ℝ)) (W : Set ℝ) (δ : ℝ),
      IsOpen U₀ ∧ IsOpen W ∧ (0 : ℝ) ∈ W ∧ 0 < δ ∧
        (∀ z : ℝ × ℝ, DifferentiableAt ℝ H z) ∧ ContDiffOn ℝ 2 H U₀ ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, qU t₀ ε 0 ∈ U₀ ∧ qS t₀ ε 0 ∈ U₀) ∧
        ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ qU p.1 p.2 0) (W ×ˢ Ioo (-δ) δ) ∧
        ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ qS p.1 p.2 0) (W ×ˢ Ioo (-δ) δ) ∧
        (∀ t₀ ∈ W, ∀ t ≤ 0, qU t₀ 0 t = q₀ t) ∧
        (∀ t₀ ∈ W, ∀ t ≥ 0, qS t₀ 0 t = q₀ t) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ≤ 0,
          HasDerivAt (qU t₀ ε) (sympGrad H (qU t₀ ε t) + ε • g (qU t₀ ε t, t + t₀)) t) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ≥ 0,
          HasDerivAt (qS t₀ ε) (sympGrad H (qS t₀ ε t) + ε • g (qS t₀ ε t, t + t₀)) t) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, Tendsto (fun t ↦ H (qU t₀ ε t)) atBot (𝓝 (hLim ε))) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, Tendsto (fun t ↦ H (qS t₀ ε t)) atTop (𝓝 (hLim ε))) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ,
          AEStronglyMeasurable (fun t ↦ sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀)))
            (volume.restrict (Iic 0)) ∧
          AEStronglyMeasurable (fun t ↦ sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀)))
            (volume.restrict (Ioi 0))) ∧
        (∀ t₀ ∈ W, ∀ t ≤ 0,
          Tendsto (fun ε ↦ sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀)))
            (𝓝 0) (𝓝 (sympWedge (sympGrad H (q₀ t)) (g (q₀ t, t + t₀))))) ∧
        (∀ t₀ ∈ W, ∀ t > 0,
          Tendsto (fun ε ↦ sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀)))
            (𝓝 0) (𝓝 (sympWedge (sympGrad H (q₀ t)) (g (q₀ t, t + t₀))))) ∧
        (∀ t₀ ∈ W, ∃ B : ℝ → ℝ, Integrable B ∧ ∀ ε ∈ Ioo (-δ) δ,
          (∀ t ≤ 0, |sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀))| ≤ B t) ∧
          (∀ t > 0, |sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀))| ≤ B t)) ∧
        melnikovFunction (sympGrad H) g q₀ 0 = 0 ∧
        HasDerivAt (melnikovFunction (sympGrad H) g q₀) 0 0 ∧
        (∀ ε ∈ Ioo 0 δ, ∀ t₀ ∈ W, H (qU t₀ ε 0) ≠ H (qS t₀ ε 0)) := by
  let U₀ : Set (ℝ × ℝ) := {z : ℝ × ℝ | 2 < z.1}
  have hU₀ : IsOpen U₀ := isOpen_Ioi.preimage continuous_fst
  obtain ⟨hH_diff_sg, hH_c2⟩ := sharpH_props
  obtain ⟨hq₀_ode, hq₀_H, _, _, _, hY₀_nonpos⟩ := sharpQ₀_homoclinic
  have hq₀_x : ∀ t : ℝ, HasDerivAt sharpX₀ (sharpY₀ t) t := fun t ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hq₀_ode t)).congr_deriv
      (by rw [(hH_diff_sg (sharpQ₀ t)).2]; rfl)
  have hq₀_y : ∀ t : ℝ, HasDerivAt sharpY₀ (-sharpdV (sharpX₀ t)) t := fun t ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hq₀_ode t)).congr_deriv
      (by rw [(hH_diff_sg (sharpQ₀ t)).2]; rfl)
  have hq₀_cont : Continuous sharpX₀ ∧ Continuous sharpY₀ :=
    ⟨continuous_iff_continuousAt.mpr fun t ↦ (hq₀_x t).continuousAt,
     continuous_iff_continuousAt.mpr fun t ↦ (hq₀_y t).continuousAt⟩
  have hsg_cont : Continuous (sympGrad sharpH) :=
    (continuous_congr fun z ↦ (hH_diff_sg z).2).mpr
      (continuous_snd.prodMk (continuous_sharpdV.comp continuous_fst).neg)
  let W : Set ℝ := Ioo (-1 : ℝ) 1
  let δ : ℝ := 1 / 40
  let qU : ℝ → ℝ → ℝ → ℝ × ℝ := fun t₀ ε t ↦ (sharpX₀ t + sharpDegU t₀ ε t, sharpY₀ t)
  let qS : ℝ → ℝ → ℝ → ℝ × ℝ := fun _ _ t ↦ sharpQ₀ t
  have hW : IsOpen W := isOpen_Ioo
  have h0W : (0 : ℝ) ∈ W := ⟨by norm_num, by norm_num⟩
  have hδ : 0 < δ := by norm_num [δ]
  have hb₁_supp : ∀ y : ℝ, y ∉ Ioo (9 / 16 : ℝ) (3 / 4) → sharpDegB1 y = 0 := fun y hy ↦
    sharpDegB.zero_of_le_dist (by
      rw [Real.dist_eq]
      by_cases hy1 : y ≤ 9 / 16
      · rw [abs_of_nonpos (by linarith)]; dsimp [sharpDegB]; linarith
      · have : 3 / 4 ≤ y := by by_contra h; exact hy ⟨not_le.mp hy1, not_le.mp h⟩
        rw [abs_of_nonneg (by linarith)]; dsimp [sharpDegB]; linarith)
  have hb₂_supp : ∀ y : ℝ, y ∉ Ioo (1 / 4 : ℝ) (7 / 16) → sharpDegB2 y = 0 := fun y hy ↦
    hb₁_supp (y + 5 / 16) fun hm ↦ hy ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hφ₂_supp : ∀ y : ℝ, y ∉ Ioo (7 / 16 : ℝ) (9 / 16) → sharpDegPhi2 y = 0 := fun y hy ↦
    sharpDegPhi2.zero_of_le_dist (by
      rw [Real.dist_eq]
      by_cases hy1 : y ≤ 7 / 16
      · rw [abs_of_nonpos (by linarith)]; dsimp [sharpDegPhi2]; linarith
      · have : 9 / 16 ≤ y := by by_contra h; exact hy ⟨not_le.mp hy1, not_le.mp h⟩
        rw [abs_of_nonneg (by linarith)]; dsimp [sharpDegPhi2]; linarith)
  have hb₁_ns : ∀ t : ℝ, t ∉ Ioo (-3 / 4 : ℝ) (-1 / 4) → sharpDegB1 (-t) = 0 := fun t ht ↦
    hb₁_supp (-t) fun hm ↦ ht ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hb₂_ns : ∀ t : ℝ, t ∉ Ioo (-3 / 4 : ℝ) (-1 / 4) → sharpDegB2 (-t) = 0 := fun t ht ↦
    hb₂_supp (-t) fun hm ↦ ht ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hφ₂_ns : ∀ t : ℝ, t ∉ Ioo (-3 / 4 : ℝ) (-1 / 4) → sharpDegPhi2 (-t) = 0 := fun t ht ↦
    hφ₂_supp (-t) fun hm ↦ ht ⟨by linarith [hm.2], by linarith [hm.1]⟩
  obtain ⟨hB₁_der, hB₁_left, _, hB₁_full, hB₁_bd, hB₁_pos⟩ :=
    bump_antideriv_props (ψ := fun r ↦ sharpDegB1 (-r))
      (sharpDegB.continuous.comp continuous_neg) hb₁_ns
      fun _ ↦ ⟨sharpDegB.nonneg, sharpDegB.le_one⟩
  obtain ⟨hB₂_der, hB₂_left, _, hB₂_full, hB₂_bd, _⟩ :=
    bump_antideriv_props (ψ := fun r ↦ sharpDegB2 (-r))
      (sharpDegB.continuous.comp (continuous_neg.add (continuous_const (y := (5 / 16 : ℝ))))) hb₂_ns
      fun _ ↦ ⟨sharpDegB.nonneg, sharpDegB.le_one⟩
  obtain ⟨hΦ_der, hΦ_left, _, hΦ_full, hΦ_bd, hΦ_pos⟩ :=
    bump_antideriv_props (ψ := fun r ↦ sharpDegPhi2 (-r))
      (sharpDegPhi2.continuous.comp continuous_neg) hφ₂_ns
      fun _ ↦ ⟨sharpDegPhi2.nonneg, sharpDegPhi2.le_one⟩
  have hIb_eq : sharpDegIntB2 0 = sharpDegIntB1 0 := by
    have hB2f : sharpDegIntB2 0 = ∫ r : ℝ, sharpDegB2 (-r) := hB₂_full
    have hB1f : sharpDegIntB1 0 = ∫ r : ℝ, sharpDegB1 (-r) := hB₁_full
    rw [hB2f, hB1f]
    have hsh : (fun r : ℝ ↦ sharpDegB2 (-r)) = fun r : ℝ ↦ sharpDegB (-(r + (-5 / 16))) := by
      ext r; dsimp [sharpDegB2]; ring_nf
    rw [hsh]; dsimp [sharpDegB1]
    exact integral_add_right_eq_self (μ := volume) (fun r : ℝ ↦ sharpDegB (-r)) (-5 / 16 : ℝ)
  have hIb_pos : 0 < sharpDegIntB1 0 := hB₁_pos ⟨-21 / 32, ⟨by norm_num, by norm_num⟩, by
    have h1 : sharpDegB (21 / 32) = 1 :=
      sharpDegB.one_of_mem_closedBall (Metric.mem_closedBall_self sharpDegB.rIn_pos.le)
    change 0 < sharpDegB1 (-(-21 / 32))
    rw [show -(-21 / 32 : ℝ) = 21 / 32 by norm_num]; dsimp [sharpDegB1]; rw [h1]; exact zero_lt_one⟩
  have hIφ_pos : 0 < sharpDegIntPhi2 0 := hΦ_pos ⟨-1 / 2, ⟨by norm_num, by norm_num⟩, by
    have h1 : sharpDegPhi2 (1 / 2) = 1 :=
      sharpDegPhi2.one_of_mem_closedBall (Metric.mem_closedBall_self sharpDegPhi2.rIn_pos.le)
    change 0 < sharpDegPhi2 (-(-1 / 2))
    rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, h1]; exact zero_lt_one⟩
  have hΦ_zero_b₁ : ∀ t : ℝ, sharpDegB1 (-t) ≠ 0 → sharpDegIntPhi2 t = 0 := fun t hne ↦ by
    have hlt : -3 / 4 < t ∧ t < -9 / 16 := by
      by_contra hnot; apply hne; apply hb₁_supp; intro hm
      exact hnot ⟨by linarith [hm.2], by linarith [hm.1]⟩
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ ?_).trans
      intervalIntegral.integral_zero
    have hrm : r ≤ -9 / 16 := by rcases Set.mem_uIcc.mp hr with h1 | h1 <;> linarith [h1.2]
    exact hφ₂_supp (-r) fun hm ↦ by linarith [hm.2]
  have hB₂_zero_φ₂ : ∀ t : ℝ, sharpDegPhi2 (-t) ≠ 0 → sharpDegIntB2 t = 0 := fun t hne ↦ by
    have hlt : -9 / 16 < t ∧ t < -7 / 16 := by
      by_contra hnot; apply hne; apply hφ₂_supp; intro hm
      exact hnot ⟨by linarith [hm.2], by linarith [hm.1]⟩
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ ?_).trans
      intervalIntegral.integral_zero
    have hrm : r ≤ -7 / 16 := by rcases Set.mem_uIcc.mp hr with h1 | h1 <;> linarith [h1.2]
    exact hb₂_supp (-r) fun hm ↦ by linarith [hm.2]
  have hu_bd : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t : ℝ, |sharpDegU t₀ ε t| < 1 / 16 :=
    fun t₀ ht₀ ε hε t ↦ by
      dsimp only [δ] at hε; have hε' : |ε| < 1 / 40 := abs_lt.mpr hε
      dsimp only [W] at ht₀; have ht₀' : |t₀| < 1 := abs_lt.mpr ht₀
      have hθ : |ε * sharpDegIntPhi2 t| ≤ 1 / 80 := by
        have hbd : 0 ≤ sharpDegIntPhi2 t ∧ sharpDegIntPhi2 t ≤ 1 / 2 := hΦ_bd t
        rw [abs_mul, abs_of_nonneg hbd.1]
        nlinarith [hε', hbd.1, hbd.2, abs_nonneg ε]
      have hexp_ub : Real.exp (1 / 80 : ℝ) ≤ 1 + 1 / 40 := by
        have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 80) (by norm_num) (n := 2)
          (by decide)
        norm_num [Finset.sum_range_succ, Nat.factorial] at hb; linarith
      have hexp_ge : 1 - 1 / 40 ≤ Real.exp (ε * sharpDegIntPhi2 t) := by
        linarith [Real.add_one_le_exp (ε * sharpDegIntPhi2 t), abs_le.mp hθ]
      have hexp_le : Real.exp (ε * sharpDegIntPhi2 t) ≤ 1 + 1 / 40 :=
        (Real.exp_le_exp.mpr (abs_le.mp hθ).2).trans hexp_ub
      have hexp_sub : |Real.exp (ε * sharpDegIntPhi2 t) - 1| ≤ 1 / 40 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have ht0sq : t₀ ^ 2 < 1 := by nlinarith [ht₀', abs_nonneg t₀, sq_abs t₀]
      have h1 : |ε * sharpDegIntB1 t * Real.exp (ε * sharpDegIntPhi2 t)| < 5 / 320 := by
        have hbd1 : 0 ≤ sharpDegIntB1 t ∧ sharpDegIntB1 t ≤ 1 / 2 := hB₁_bd t
        have h1a : |ε| * sharpDegIntB1 t < 1 / 80 := by
          nlinarith [hε', hbd1.1, hbd1.2, abs_nonneg ε]
        rw [abs_mul, abs_mul, abs_of_nonneg hbd1.1, abs_of_pos (Real.exp_pos _)]
        nlinarith [h1a, hexp_le, Real.exp_pos (ε * sharpDegIntPhi2 t),
          mul_nonneg (abs_nonneg ε) hbd1.1]
      have h2 : |(Real.exp (ε * sharpDegIntPhi2 t) - 1) * t₀ ^ 2| < 1 / 40 := by
        rw [abs_mul, abs_sq]; nlinarith [hexp_sub, ht0sq, sq_nonneg t₀]
      have h3 : |ε * sharpDegIntB2 t| < 1 / 80 := by
        have hbd2 : 0 ≤ sharpDegIntB2 t ∧ sharpDegIntB2 t ≤ 1 / 2 := hB₂_bd t
        rw [abs_mul, abs_of_nonneg hbd2.1]
        nlinarith [hε', hbd2.1, hbd2.2, abs_nonneg ε]
      dsimp only [sharpDegU]
      calc |ε * sharpDegIntB1 t * Real.exp (ε * sharpDegIntPhi2 t) +
              (Real.exp (ε * sharpDegIntPhi2 t) - 1) * t₀ ^ 2 - ε * sharpDegIntB2 t|
          ≤ |ε * sharpDegIntB1 t * Real.exp (ε * sharpDegIntPhi2 t)| +
              |(Real.exp (ε * sharpDegIntPhi2 t) - 1) * t₀ ^ 2| + |ε * sharpDegIntB2 t| :=
            (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ < 5 / 320 + 1 / 40 + 1 / 80 := by linarith
        _ < 1 / 16 := by norm_num
  have hu_left : ∀ t₀ ε t : ℝ, t ≤ -3 / 4 → sharpDegU t₀ ε t = 0 := fun t₀ ε t ht ↦ by
    dsimp only [sharpDegU]
    have h1 : sharpDegIntB1 t = 0 := hB₁_left t ht
    have h2 : sharpDegIntB2 t = 0 := hB₂_left t ht
    have h3 : sharpDegIntPhi2 t = 0 := hΦ_left t ht
    rw [h1, h2, h3, mul_zero, Real.exp_zero]; ring
  have hu_mid : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
      sharpChi (sharpX₀ t + sharpDegU t₀ ε t) = 1 ∧ 2 ≤ sharpX₀ t + sharpDegU t₀ ε t :=
    fun t₀ ht₀ ε hε t ht ↦ by
      have hxb := (sharpMidMem ht).2.2
      have hub := hu_bd t₀ ht₀ ε hε t
      have hlo : 43 / 20 ≤ sharpX₀ t + sharpDegU t₀ ε t := by linarith [abs_lt.mp hub, hxb.1]
      have hhi : sharpX₀ t + sharpDegU t₀ ε t ≤ 52 / 20 := by linarith [abs_lt.mp hub, hxb.2]
      exact ⟨sharpChi_one ⟨hlo, hhi⟩, by linarith⟩
  have hqU_mem : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, qU t₀ ε 0 ∈ U₀ ∧ qS t₀ ε 0 ∈ U₀ :=
    fun t₀ ht₀ ε hε ↦ by
      have hx0 : sharpX₀ 0 = 5 / 2 := by norm_num [sharpX₀]
      have hub := hu_bd t₀ ht₀ ε hε 0
      refine ⟨?_, ?_⟩
      · change 2 < sharpX₀ 0 + sharpDegU t₀ ε 0; rw [hx0]; linarith [abs_lt.mp hub]
      · change 2 < sharpX₀ 0; rw [hx0]; norm_num
  have hu0_eq : ∀ t₀ ε : ℝ,
      sharpDegU t₀ ε 0 = ε * sharpDegIntB1 0 * (Real.exp (ε * sharpDegIntPhi2 0) - 1) +
        (Real.exp (ε * sharpDegIntPhi2 0) - 1) * t₀ ^ 2 := fun t₀ ε ↦ by
    dsimp [sharpDegU]; rw [hIb_eq]; ring
  have hqU_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ qU p.1 p.2 0) (W ×ˢ Ioo (-δ) δ) := by
    have hu_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ sharpDegU p.1 p.2 0) (W ×ˢ Ioo (-δ) δ) :=
      (((contDiff_snd.mul (contDiff_const (c := sharpDegIntB1 0))).mul
        (((contDiff_snd.mul (contDiff_const (c := sharpDegIntPhi2 0))).exp).sub
          (contDiff_const (c := (1 : ℝ))))).add
        ((((contDiff_snd.mul (contDiff_const (c := sharpDegIntPhi2 0))).exp).sub
          (contDiff_const (c := (1 : ℝ)))).mul
          (contDiff_fst.pow 2))).contDiffOn.congr fun p _ ↦ hu0_eq p.1 p.2
    exact ((contDiffOn_const (c := sharpX₀ 0)).add hu_c2).prodMk
      (contDiffOn_const (c := sharpY₀ 0))
  have hu_deriv : ∀ t₀ ε t : ℝ, HasDerivAt (sharpDegU t₀ ε)
      (ε * ((sharpDegB1 (-t) - sharpDegB2 (-t)) +
        sharpDegPhi2 (-t) * (t₀ ^ 2 + sharpDegU t₀ ε t))) t := fun t₀ ε t ↦ by
    have hB₁d : HasDerivAt sharpDegIntB1 (sharpDegB1 (-t)) t := (hB₁_der t).congr_deriv rfl
    have hB₂d : HasDerivAt sharpDegIntB2 (sharpDegB2 (-t)) t := (hB₂_der t).congr_deriv rfl
    have hΦd : HasDerivAt sharpDegIntPhi2 (sharpDegPhi2 (-t)) t := (hΦ_der t).congr_deriv rfl
    have h1 : HasDerivAt (fun s ↦ ε * sharpDegIntB1 s * Real.exp (ε * sharpDegIntPhi2 s))
        (ε * sharpDegB1 (-t) * Real.exp (ε * sharpDegIntPhi2 t) +
          ε * sharpDegIntB1 t * ((ε * sharpDegPhi2 (-t)) * Real.exp (ε * sharpDegIntPhi2 t)))
        t := by
      have he := (hΦd.const_mul ε).exp
      exact ((hB₁d.const_mul ε).mul he).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ (Real.exp (ε * sharpDegIntPhi2 s) - 1) * t₀ ^ 2)
        (((ε * sharpDegPhi2 (-t)) * Real.exp (ε * sharpDegIntPhi2 t)) * t₀ ^ 2) t :=
      (((hΦd.const_mul ε).exp.sub_const 1).mul_const (t₀ ^ 2)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s ↦ ε * sharpDegIntB2 s) (ε * sharpDegB2 (-t)) t :=
      hB₂d.const_mul ε
    refine ((h1.add h2).sub h3).congr_deriv ?_
    have ht1 : ε * sharpDegB1 (-t) * Real.exp (ε * sharpDegIntPhi2 t) = ε * sharpDegB1 (-t) := by
      by_cases hb : sharpDegB1 (-t) = 0
      · simp [hb]
      · rw [hΦ_zero_b₁ t hb, mul_zero, Real.exp_zero, mul_one]
    have ht2 : ε * sharpDegPhi2 (-t) * (ε * sharpDegIntB1 t * Real.exp (ε * sharpDegIntPhi2 t) +
          Real.exp (ε * sharpDegIntPhi2 t) * t₀ ^ 2) =
        ε * sharpDegPhi2 (-t) * (t₀ ^ 2 + sharpDegU t₀ ε t) := by
      by_cases hp : sharpDegPhi2 (-t) = 0
      · simp [hp]
      · dsimp [sharpDegU]; rw [hB₂_zero_φ₂ t hp, mul_zero, sub_zero]; ring
    calc ε * sharpDegB1 (-t) * Real.exp (ε * sharpDegIntPhi2 t) +
          ε * sharpDegIntB1 t * (ε * sharpDegPhi2 (-t) * Real.exp (ε * sharpDegIntPhi2 t)) +
          ε * sharpDegPhi2 (-t) * Real.exp (ε * sharpDegIntPhi2 t) * t₀ ^ 2 -
          ε * sharpDegB2 (-t)
        = ε * sharpDegB1 (-t) * Real.exp (ε * sharpDegIntPhi2 t) - ε * sharpDegB2 (-t) +
            ε * sharpDegPhi2 (-t) * (ε * sharpDegIntB1 t * Real.exp (ε * sharpDegIntPhi2 t) +
              Real.exp (ε * sharpDegIntPhi2 t) * t₀ ^ 2) := by ring
      _ = ε * ((sharpDegB1 (-t) - sharpDegB2 (-t)) +
            sharpDegPhi2 (-t) * (t₀ ^ 2 + sharpDegU t₀ ε t)) := by rw [ht1, ht2]; ring
  have hF_supp : ∀ y : ℝ, y ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
      sharpDegB1 y = 0 ∧ sharpDegB2 y = 0 ∧ sharpDegPhi2 y = 0 := fun y hy ↦
    ⟨hb₁_supp y fun hm ↦ hy ⟨by linarith [hm.1], hm.2⟩,
     hb₂_supp y fun hm ↦ hy ⟨hm.1, by linarith [hm.2]⟩,
     hφ₂_supp y fun hm ↦ hy ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩
  have hg_eval : ∀ (t₀ ε t : ℝ), t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) →
      sharpChi (sharpX₀ t + sharpDegU t₀ ε t) = 1 →
      sharpDegG (qU t₀ ε t, t + t₀) =
        ((sharpDegB1 (-t) - sharpDegB2 (-t)) +
          sharpDegPhi2 (-t) * (t₀ ^ 2 + sharpDegU t₀ ε t), 0) :=
    fun t₀ ε t ht hχ1 ↦ by
      have hm := sharpMidMem ht
      dsimp [sharpDegG, qU]; rw [hχ1, one_mul, hm.2.1, hm.1]
      congr 1; ring_nf
  have hg_out : ∀ (t₀ ε t : ℝ), t ∉ Ioo (-3 / 4 : ℝ) (-1 / 4) →
      (t ≤ -1 → sharpDegU t₀ ε t = 0) → sharpDegG (qU t₀ ε t, t + t₀) = (0, 0) :=
    fun t₀ ε t ht hu0 ↦ by
      have h1 : sharpChi (sharpX₀ t + sharpDegU t₀ ε t) *
          (sharpDegB1 (sharpY₀ t) - sharpDegB2 (sharpY₀ t)) = 0 := by
        have hk := sharpKillOut (fun y ↦ sharpDegB1 y - sharpDegB2 y) t
          (fun y hy ↦ by rw [(hF_supp y hy).1, (hF_supp y hy).2.1, sub_self])
          (sharpDegU t₀ ε t) (fun hm ↦ absurd hm ht) hu0
        simp only [ht, ↓reduceIte] at hk; exact hk
      have h2 : sharpChi (sharpX₀ t + sharpDegU t₀ ε t) * sharpDegPhi2 (sharpY₀ t) = 0 := by
        have hk := sharpKillOut (fun y ↦ sharpDegPhi2 y) t
          (fun y hy ↦ (hF_supp y hy).2.2) (sharpDegU t₀ ε t)
          (fun hm ↦ absurd hm ht) hu0
        simp only [ht, ↓reduceIte] at hk; exact hk
      dsimp [sharpDegG, qU]; ext
      · calc sharpChi (sharpX₀ t + sharpDegU t₀ ε t) *
              ((sharpDegB1 (sharpY₀ t) - sharpDegB2 (sharpY₀ t)) +
                sharpDegPhi2 (sharpY₀ t) * ((t + t₀ + sharpY₀ t) ^ 2 +
                  (sharpX₀ t + sharpDegU t₀ ε t - (5 / 2 - sharpY₀ t ^ 2 / 2))))
            = sharpChi (sharpX₀ t + sharpDegU t₀ ε t) *
                (sharpDegB1 (sharpY₀ t) - sharpDegB2 (sharpY₀ t)) +
                (sharpChi (sharpX₀ t + sharpDegU t₀ ε t) * sharpDegPhi2 (sharpY₀ t)) *
                  ((t + t₀ + sharpY₀ t) ^ 2 +
                    (sharpX₀ t + sharpDegU t₀ ε t - (5 / 2 - sharpY₀ t ^ 2 / 2))) := by ring
          _ = 0 := by rw [h1, h2]; ring
      · rfl
  have hqU_ode : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ≤ 0,
      HasDerivAt (qU t₀ ε)
        (sympGrad sharpH (qU t₀ ε t) + ε • sharpDegG (qU t₀ ε t, t + t₀)) t :=
    fun t₀ ht₀ ε hε t _ ↦ by
      refine ((hq₀_x t).add (hu_deriv t₀ ε t) |>.prodMk (hq₀_y t)).congr_deriv ?_
      have hsg : sympGrad sharpH (qU t₀ ε t) =
          (sharpY₀ t, -sharpdV (sharpX₀ t + sharpDegU t₀ ε t)) := (hH_diff_sg (qU t₀ ε t)).2
      have hdV_eq : sharpdV (sharpX₀ t + sharpDegU t₀ ε t) = sharpdV (sharpX₀ t) := by
        by_cases hlt : t ≤ -3 / 4
        · rw [hu_left t₀ ε t hlt, add_zero]
        · have hgt : -3 / 4 < t := not_le.mp hlt
          have hx_eq : sharpX₀ t = 5 / 2 - t ^ 2 / 2 := by
            simp [sharpX₀, (by linarith : ¬ t < -1), (by linarith : t ≤ 1)]
          have hsq : t ^ 2 < 9 / 16 := by nlinarith
          have h2a : 2 < sharpX₀ t + sharpDegU t₀ ε t := by
            rw [hx_eq]; linarith [abs_lt.mp (hu_bd t₀ ht₀ ε hε t)]
          have h2b : 2 < sharpX₀ t := by rw [hx_eq]; linarith
          simp [sharpdV, not_le_of_gt h2a, not_le_of_gt h2b]
      have hg1 : (sharpDegG (qU t₀ ε t, t + t₀)).1 =
          (sharpDegB1 (-t) - sharpDegB2 (-t)) +
            sharpDegPhi2 (-t) * (t₀ ^ 2 + sharpDegU t₀ ε t) := by
        by_cases ht : t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4)
        · rw [hg_eval t₀ ε t ht (hu_mid t₀ ht₀ ε hε t ht).1]
        · rw [hg_out t₀ ε t ht fun h ↦ hu_left t₀ ε t (by linarith), hb₁_ns t ht,
            hb₂_ns t ht, hφ₂_ns t ht]; ring
      have hg2 : (sharpDegG (qU t₀ ε t, t + t₀)).2 = 0 := rfl
      ext
      · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [congrArg Prod.fst hsg, hg1]
      · dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [congrArg Prod.snd hsg, hg2, hdV_eq, mul_zero, add_zero]
  have hqS_ode : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ≥ 0,
      HasDerivAt (qS t₀ ε)
        (sympGrad sharpH (qS t₀ ε t) + ε • sharpDegG (qS t₀ ε t, t + t₀)) t :=
    fun t₀ _ ε _ t ht ↦ by
      have hy0 := hY₀_nonpos t ht
      have hf := hF_supp (sharpY₀ t) fun hm ↦ by linarith [hm.1]
      refine (hq₀_ode t).congr_deriv ?_
      dsimp [qS, sharpDegG, sharpQ₀]; rw [hf.1, hf.2.1, hf.2.2]; ext <;> simp
  have hqU_lim : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ,
      Tendsto (fun t ↦ sharpH (qU t₀ ε t)) atBot (𝓝 0) := fun t₀ _ ε _ ↦
    Tendsto.congr' (eventually_atBot.mpr ⟨-1, fun t ht ↦ by
      dsimp [qU]; rw [hu_left t₀ ε t (by linarith), add_zero]
      exact (hq₀_H t).symm⟩) tendsto_const_nhds
  have hqS_lim : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ,
      Tendsto (fun t ↦ sharpH (qS t₀ ε t)) atTop (𝓝 0) := fun _ _ _ _ ↦ by
    simp [qS, hq₀_H]
  have hu_cont : ∀ t₀ ε, Continuous (sharpDegU t₀ ε) := fun t₀ ε ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hu_deriv t₀ ε t).continuousAt
  have hqU_cont : ∀ t₀ ε, Continuous (qU t₀ ε) := fun t₀ ε ↦
    (hq₀_cont.1.add (hu_cont t₀ ε)).prodMk hq₀_cont.2
  have hg_cont : Continuous sharpDegG := by
    refine ((sharpChi.continuous.comp (continuous_fst.comp continuous_fst)).mul ?_).prodMk
      (continuous_const (y := (0 : ℝ)))
    have hfst : Continuous fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 := continuous_fst.comp continuous_fst
    have hsnd : Continuous fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 := continuous_snd.comp continuous_fst
    have hb1c : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ sharpDegB1 p.1.2) :=
      sharpDegB.continuous.comp hsnd
    have hb2c : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ sharpDegB2 p.1.2) :=
      sharpDegB.continuous.comp (hsnd.add (continuous_const (y := (5 / 16 : ℝ))))
    exact (hb1c.sub hb2c).add ((sharpDegPhi2.continuous.comp hsnd).mul
      (((continuous_snd.add hsnd).pow 2).add
        (hfst.sub ((continuous_const (y := (5 / 2 : ℝ))).sub ((hsnd.pow 2).div_const 2)))))
  have hmeas : ∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ,
      AEStronglyMeasurable
        (fun t ↦ sympWedge (sympGrad sharpH (qU t₀ ε t)) (sharpDegG (qU t₀ ε t, t + t₀)))
        (volume.restrict (Iic 0)) ∧
      AEStronglyMeasurable
        (fun t ↦ sympWedge (sympGrad sharpH (qS t₀ ε t)) (sharpDegG (qS t₀ ε t, t + t₀)))
        (volume.restrict (Ioi 0)) := fun t₀ _ ε _ ↦ by
    have hw : ∀ q : ℝ → ℝ × ℝ, Continuous q → Continuous fun t ↦
        sympWedge (sympGrad sharpH (q t)) (sharpDegG (q t, t + t₀)) := fun q hqc ↦ by
      simp_rw [sympWedge_apply]
      have h1 := hsg_cont.comp hqc
      have h2 := hg_cont.comp (hqc.prodMk (continuous_id.add (continuous_const (y := t₀))))
      exact ((continuous_fst.comp h1).mul (continuous_snd.comp h2)).sub
        ((continuous_snd.comp h1).mul (continuous_fst.comp h2))
    exact ⟨(hw _ (hqU_cont t₀ ε)).aestronglyMeasurable.restrict,
      (hw _ (hq₀_cont.1.prodMk hq₀_cont.2)).aestronglyMeasurable.restrict⟩
  have htend_U : ∀ t₀ ∈ W, ∀ t ≤ 0,
      Tendsto (fun ε ↦ sympWedge (sympGrad sharpH (qU t₀ ε t)) (sharpDegG (qU t₀ ε t, t + t₀)))
        (𝓝 0) (𝓝 (sympWedge (sympGrad sharpH (sharpQ₀ t)) (sharpDegG (sharpQ₀ t, t + t₀)))) :=
    fun t₀ _ t _ ↦ by
      have huc : Continuous fun ε ↦ sharpDegU t₀ ε t :=
        (((continuous_id.mul (continuous_const (y := sharpDegIntB1 t))).mul
          (Real.continuous_exp.comp
            (continuous_id.mul (continuous_const (y := sharpDegIntPhi2 t))))).add
          (((Real.continuous_exp.comp
            (continuous_id.mul (continuous_const (y := sharpDegIntPhi2 t)))).sub
            (continuous_const (y := (1 : ℝ)))).mul
            (continuous_const (y := t₀ ^ 2)))).sub
          (continuous_id.mul (continuous_const (y := sharpDegIntB2 t)))
      have hqc : Continuous fun ε ↦ qU t₀ ε t :=
        ((continuous_const (y := sharpX₀ t)).add huc).prodMk
          (continuous_const (y := sharpY₀ t))
      have hc : Continuous fun ε ↦
          sympWedge (sympGrad sharpH (qU t₀ ε t)) (sharpDegG (qU t₀ ε t, t + t₀)) := by
        simp_rw [sympWedge_apply]
        have h1 := hsg_cont.comp hqc
        have h2 := hg_cont.comp (hqc.prodMk (continuous_const (y := t + t₀)))
        exact ((continuous_fst.comp h1).mul (continuous_snd.comp h2)).sub
          ((continuous_snd.comp h1).mul (continuous_fst.comp h2))
      simpa [qU, sharpQ₀, sharpDegU] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have htend_S : ∀ t₀ ∈ W, ∀ t > 0,
      Tendsto (fun ε ↦ sympWedge (sympGrad sharpH (qS t₀ ε t)) (sharpDegG (qS t₀ ε t, t + t₀)))
        (𝓝 0) (𝓝 (sympWedge (sympGrad sharpH (sharpQ₀ t)) (sharpDegG (sharpQ₀ t, t + t₀)))) :=
    fun _ _ _ _ ↦ tendsto_const_nhds
  have hbound : ∀ t₀ ∈ W, ∃ B : ℝ → ℝ, Integrable B ∧ ∀ ε ∈ Ioo (-δ) δ,
      (∀ t ≤ 0, |sympWedge (sympGrad sharpH (qU t₀ ε t)) (sharpDegG (qU t₀ ε t, t + t₀))| ≤ B t) ∧
      (∀ t > 0, |sympWedge (sympGrad sharpH (qS t₀ ε t)) (sharpDegG (qS t₀ ε t, t + t₀))| ≤ B t) :=
    fun t₀ ht₀ ↦ by
      dsimp only [W] at ht₀; have ht₀' : |t₀| < 1 := abs_lt.mpr ht₀
      let B : ℝ → ℝ := Set.indicator (Icc (-1 : ℝ) 0) (fun _ ↦ (3 : ℝ))
      refine ⟨B, (integrableOn_const (C := (3 : ℝ)) (by simp)).integrable_indicator
        measurableSet_Icc, fun ε hε ↦ ⟨fun t _ ↦ ?_, fun t htp ↦ ?_⟩⟩
      · by_cases ht : t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4)
        · have hmem : t ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          dsimp [B]; rw [Set.indicator_of_mem hmem]
          have hm := hu_mid t₀ ht₀ ε hε t ht
          have hw0 := sharpWedgeSimp (fun _ _ ↦ (sharpDegG (qU t₀ ε t, t + t₀)).1)
            (sharpX₀ t + sharpDegU t₀ ε t) (sharpY₀ t) (t + t₀) hm.2
          have hge := hg_eval t₀ ε t ht hm.1
          have hwe : sympWedge (sympGrad sharpH (qU t₀ ε t)) (sharpDegG (qU t₀ ε t, t + t₀)) =
              (sharpDegB1 (-t) - sharpDegB2 (-t)) +
                sharpDegPhi2 (-t) * (t₀ ^ 2 + sharpDegU t₀ ε t) := by
            change sympWedge (sympGrad sharpH (sharpX₀ t + sharpDegU t₀ ε t, sharpY₀ t))
              ((sharpDegG (qU t₀ ε t, t + t₀)).1, 0) = _
            rw [hw0, hge]
          rw [hwe]
          have h1 : |sharpDegB1 (-t) - sharpDegB2 (-t)| ≤ 1 := by
            dsimp only [sharpDegB1, sharpDegB2]; rw [abs_le]
            constructor <;> linarith [sharpDegB.nonneg (x := -t), sharpDegB.le_one (x := -t),
              sharpDegB.nonneg (x := -t + 5 / 16), sharpDegB.le_one (x := -t + 5 / 16)]
          have h2 : |sharpDegPhi2 (-t) * (t₀ ^ 2 + sharpDegU t₀ ε t)| ≤ 2 := by
            rw [abs_mul, abs_of_nonneg sharpDegPhi2.nonneg]
            have ht0sq : t₀ ^ 2 < 1 := by nlinarith [ht₀', abs_nonneg t₀, sq_abs t₀]
            have htu : |t₀ ^ 2 + sharpDegU t₀ ε t| ≤ 2 :=
              (abs_add_le _ _).trans (by rw [abs_sq]; linarith [hu_bd t₀ ht₀ ε hε t])
            exact (mul_le_mul sharpDegPhi2.le_one htu (abs_nonneg _) zero_le_one).trans_eq
              (one_mul 2)
          exact (abs_add_le _ _).trans (by linarith)
        · have hgo := hg_out t₀ ε t ht fun h ↦ hu_left t₀ ε t (by linarith)
          dsimp [qU]; rw [hgo, sympWedge_apply, mul_zero, mul_zero, sub_zero, abs_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) _
      · have hf := hF_supp (sharpY₀ t) fun hm ↦ by linarith [hY₀_nonpos t htp.le, hm.1]
        dsimp [qS, sharpDegG, sharpQ₀]; rw [hf.1, hf.2.1, hf.2.2]
        simp only [sub_self, zero_mul, add_zero, sympWedge_apply, mul_zero, abs_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) _
  have hM_form : ∀ t₀ : ℝ,
      melnikovFunction (sympGrad sharpH) sharpDegG sharpQ₀ t₀ = sharpDegIntPhi2 0 * t₀ ^ 2 :=
    fun t₀ ↦ by
      have hfn : (fun t : ℝ ↦
          sympWedge (sympGrad sharpH (sharpQ₀ t)) (sharpDegG (sharpQ₀ t, t + t₀))) =
          fun t ↦ (sharpDegB1 (-t) - sharpDegB2 (-t)) + t₀ ^ 2 * sharpDegPhi2 (-t) :=
        funext fun t ↦ by
          by_cases ht : t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4)
          · have hm := sharpMidMem ht
            have h2 : 2 ≤ sharpX₀ t := by linarith [hm.2.2.1]
            have hχ1 : sharpChi (sharpX₀ t) = 1 := sharpChi_one
              ⟨by linarith [hm.2.2.1], by linarith [hm.2.2.2]⟩
            rw [show sharpQ₀ t = (sharpX₀ t, sharpY₀ t) from rfl,
              show sharpDegG ((sharpX₀ t, sharpY₀ t), t + t₀) =
                ((sharpDegG ((sharpX₀ t, sharpY₀ t), t + t₀)).1, 0) from rfl,
              sharpWedgeSimp (fun z s ↦ (sharpDegG (z, s)).1) (sharpX₀ t) (sharpY₀ t)
                (t + t₀) h2]
            dsimp [sharpDegG, sharpQ₀]; rw [hχ1, one_mul, hm.2.1, hm.1]; ring
          · have hgo := hg_out t₀ 0 t ht fun _ ↦ by simp [sharpDegU]
            have hu0_val : sharpDegU t₀ 0 t = 0 := by simp [sharpDegU]
            dsimp [qU] at hgo; rw [hu0_val, add_zero] at hgo
            dsimp [sharpQ₀]; rw [hgo, sympWedge_apply, mul_zero, mul_zero, sub_zero,
              hb₁_ns t ht, hb₂_ns t ht, hφ₂_ns t ht]; ring
      have hci : ∀ ψ : ℝ → ℝ, Continuous ψ → (∀ t ∉ Ioo (-3 / 4 : ℝ) (-1 / 4), ψ t = 0) →
          Integrable ψ := fun ψ hψc hψs ↦
        ((hψc.continuousOn.integrableOn_Icc (a := -1) (b := 0)).integrable_indicator
          measurableSet_Icc).congr (Eventually.of_forall fun t ↦ by
            by_cases ht : t ∈ Icc (-1 : ℝ) 0
            · rw [Set.indicator_of_mem ht]
            · rw [Set.indicator_of_notMem ht, hψs t fun hm ↦ ht
                ⟨by linarith [hm.1], by linarith [hm.2]⟩])
      have hi1 := hci (fun t ↦ sharpDegB1 (-t)) (sharpDegB.continuous.comp continuous_neg) hb₁_ns
      have hi2 := hci (fun t ↦ sharpDegB2 (-t))
        (sharpDegB.continuous.comp (continuous_neg.add (continuous_const (y := (5 / 16 : ℝ)))))
        hb₂_ns
      have hi3 := (hci (fun t ↦ sharpDegPhi2 (-t))
        (sharpDegPhi2.continuous.comp continuous_neg) hφ₂_ns).const_mul (t₀ ^ 2)
      have hB₁f : ∫ r : ℝ, sharpDegB1 (-r) = sharpDegIntB1 0 := hB₁_full.symm
      have hB₂f : ∫ r : ℝ, sharpDegB2 (-r) = sharpDegIntB2 0 := hB₂_full.symm
      have hΦf : ∫ r : ℝ, sharpDegPhi2 (-r) = sharpDegIntPhi2 0 := hΦ_full.symm
      rw [melnikovFunction_apply, hfn]
      have hsub := (integral_add (hi1.sub hi2) hi3).trans
        (congrArg (· + ∫ t, t₀ ^ 2 * sharpDegPhi2 (-t)) (integral_sub hi1 hi2))
      refine hsub.trans ?_
      rw [hB₁f, hB₂f, hIb_eq, sub_self, zero_add, integral_const_mul, hΦf]
      ring
  have hM0 : melnikovFunction (sympGrad sharpH) sharpDegG sharpQ₀ 0 = 0 := by
    rw [hM_form]; ring
  have hMd : HasDerivAt (melnikovFunction (sympGrad sharpH) sharpDegG sharpQ₀) 0 0 := by
    have heq : (fun t₀ ↦ sharpDegIntPhi2 0 * t₀ ^ 2) =
        melnikovFunction (sympGrad sharpH) sharpDegG sharpQ₀ := funext fun t₀ ↦ (hM_form t₀).symm
    rw [← heq]
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (sharpDegIntPhi2 0)
  have hneq : ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ t₀ ∈ W,
      sharpH (qU t₀ ε 0) ≠ sharpH (qS t₀ ε 0) := fun ε hε t₀ _ ↦ by
    have hxp : 1 < Real.exp (ε * sharpDegIntPhi2 0) :=
      Real.one_lt_exp_iff.mpr (mul_pos hε.1 hIφ_pos)
    have hu0_pos : 0 < sharpDegU t₀ ε 0 := by
      rw [hu0_eq]
      have h1 : 0 < ε * sharpDegIntB1 0 * (Real.exp (ε * sharpDegIntPhi2 0) - 1) :=
        mul_pos (mul_pos hε.1 hIb_pos) (sub_pos.mpr hxp)
      have h2 : 0 ≤ (Real.exp (ε * sharpDegIntPhi2 0) - 1) * t₀ ^ 2 :=
        mul_nonneg (sub_pos.mpr hxp).le (sq_nonneg t₀)
      linarith
    have hx0 : sharpX₀ 0 = 5 / 2 := by norm_num [sharpX₀]
    have hy0 : sharpY₀ 0 = 0 := by norm_num [sharpY₀]
    have hHS : sharpH (qS t₀ ε 0) = 0 := hq₀_H 0
    have hHU : sharpH (qU t₀ ε 0) = sharpDegU t₀ ε 0 := by
      have hgt2 : ¬ (5 / 2 : ℝ) + sharpDegU t₀ ε 0 ≤ 2 := by linarith
      dsimp [sharpH, qU, sharpV]; simp only [hy0, hx0, hgt2, ↓reduceIte]; ring
    rw [hHU, hHS]; exact hu0_pos.ne'
  exact ⟨sharpH, sharpDegG, sharpQ₀, qU, qS, fun _ ↦ 0, U₀, W, δ,
    hU₀, hW, h0W, hδ, fun z ↦ (hH_diff_sg z).1, hH_c2, hqU_mem, hqU_c2,
    contDiffOn_const (c := sharpQ₀ 0), fun _ _ t _ ↦ by simp [qU, sharpDegU, sharpQ₀],
    fun _ _ _ _ ↦ rfl, hqU_ode, hqS_ode, hqU_lim, hqS_lim, hmeas, htend_U, htend_S,
    hbound, hM0, hMd, hneq⟩

/-- **Joint Non-Vacuity and Nondegeneracy Sharpness for Melnikov Splitting.**
1. There exists a planar $C^1$-smooth Hamiltonian system with a $C^2$ open locus $U_0$, homoclinic
   orbit $q_0(t) \to (0, 0)$ ($H(q_0(t)) = 0$), and compactly supported time-periodic forcing $g$
   jointly satisfying every hypothesis and splitting conclusion of
   `melnikov_transversalZero_split` with a simple zero $M(t_0^*) = 0$, $M'(t_0^*) \neq 0$.
2. When $M'(t_0^*) \neq 0$ fails ($M(0) = 0$ and $M'(0) = 0$), all remaining hypotheses of
   `melnikov_transversalZero_split` can still hold while
   $H(q^u(t_0, \varepsilon, 0)) \neq H(q^s(t_0, \varepsilon, 0))$ for every $t_0 \in W$ and
   $\varepsilon \in (0, \delta)$. -/
theorem melnikov_split_sharpness :
    (∃ (H : ℝ × ℝ → ℝ) (g : (ℝ × ℝ) × ℝ → ℝ × ℝ) (q₀ : ℝ → ℝ × ℝ)
        (qU qS : ℝ → ℝ → ℝ → ℝ × ℝ) (hLim : ℝ → ℝ)
        (U₀ : Set (ℝ × ℝ)) (W : Set ℝ) (t₀Star δ M' : ℝ),
      IsOpen U₀ ∧ IsOpen W ∧ t₀Star ∈ W ∧ 0 < δ ∧
        (∀ z : ℝ × ℝ, DifferentiableAt ℝ H z) ∧ ContDiffOn ℝ 2 H U₀ ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, qU t₀ ε 0 ∈ U₀ ∧ qS t₀ ε 0 ∈ U₀) ∧
        ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ qU p.1 p.2 0) (W ×ˢ Ioo (-δ) δ) ∧
        ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ qS p.1 p.2 0) (W ×ˢ Ioo (-δ) δ) ∧
        (∀ t₀ ∈ W, ∀ t ≤ 0, qU t₀ 0 t = q₀ t) ∧
        (∀ t₀ ∈ W, ∀ t ≥ 0, qS t₀ 0 t = q₀ t) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ≤ 0,
          HasDerivAt (qU t₀ ε) (sympGrad H (qU t₀ ε t) + ε • g (qU t₀ ε t, t + t₀)) t) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ≥ 0,
          HasDerivAt (qS t₀ ε) (sympGrad H (qS t₀ ε t) + ε • g (qS t₀ ε t, t + t₀)) t) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, Tendsto (fun t ↦ H (qU t₀ ε t)) atBot (𝓝 (hLim ε))) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, Tendsto (fun t ↦ H (qS t₀ ε t)) atTop (𝓝 (hLim ε))) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ,
          AEStronglyMeasurable (fun t ↦ sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀)))
            (volume.restrict (Iic 0)) ∧
          AEStronglyMeasurable (fun t ↦ sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀)))
            (volume.restrict (Ioi 0))) ∧
        (∀ t₀ ∈ W, ∀ t ≤ 0,
          Tendsto (fun ε ↦ sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀)))
            (𝓝 0) (𝓝 (sympWedge (sympGrad H (q₀ t)) (g (q₀ t, t + t₀))))) ∧
        (∀ t₀ ∈ W, ∀ t > 0,
          Tendsto (fun ε ↦ sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀)))
            (𝓝 0) (𝓝 (sympWedge (sympGrad H (q₀ t)) (g (q₀ t, t + t₀))))) ∧
        (∀ t₀ ∈ W, ∃ B : ℝ → ℝ, Integrable B ∧ ∀ ε ∈ Ioo (-δ) δ,
          (∀ t ≤ 0, |sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀))| ≤ B t) ∧
          (∀ t > 0, |sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀))| ≤ B t)) ∧
        melnikovFunction (sympGrad H) g q₀ t₀Star = 0 ∧
        HasDerivAt (melnikovFunction (sympGrad H) g q₀) M' t₀Star ∧ M' ≠ 0 ∧
        (∀ t : ℝ, HasDerivAt q₀ (sympGrad H (q₀ t)) t ∧ H (q₀ t) = 0) ∧
        Tendsto q₀ atBot (𝓝 (0, 0)) ∧ Tendsto q₀ atTop (𝓝 (0, 0)) ∧
        (∃ (O W' : Set ℝ) (τ₀ : ℝ → ℝ),
          IsOpen O ∧ (0 : ℝ) ∈ O ∧ O ⊆ Ioo (-δ) δ ∧
          IsOpen W' ∧ t₀Star ∈ W' ∧ W' ⊆ W ∧
          ContDiffOn ℝ 1 τ₀ O ∧ τ₀ 0 = t₀Star ∧ (∀ ε ∈ O, τ₀ ε ∈ W') ∧
          (∀ ε ∈ O, ε ≠ 0 → H (qU (τ₀ ε) ε 0) = H (qS (τ₀ ε) ε 0)) ∧
          (∀ ε ∈ O, ε ≠ 0 → ∀ t₀ ∈ W', H (qU t₀ ε 0) = H (qS t₀ ε 0) ↔ t₀ = τ₀ ε))) ∧
    (∃ (H : ℝ × ℝ → ℝ) (g : (ℝ × ℝ) × ℝ → ℝ × ℝ) (q₀ : ℝ → ℝ × ℝ)
        (qU qS : ℝ → ℝ → ℝ → ℝ × ℝ) (hLim : ℝ → ℝ)
        (U₀ : Set (ℝ × ℝ)) (W : Set ℝ) (δ : ℝ),
      IsOpen U₀ ∧ IsOpen W ∧ (0 : ℝ) ∈ W ∧ 0 < δ ∧
        (∀ z : ℝ × ℝ, DifferentiableAt ℝ H z) ∧ ContDiffOn ℝ 2 H U₀ ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, qU t₀ ε 0 ∈ U₀ ∧ qS t₀ ε 0 ∈ U₀) ∧
        ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ qU p.1 p.2 0) (W ×ˢ Ioo (-δ) δ) ∧
        ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ qS p.1 p.2 0) (W ×ˢ Ioo (-δ) δ) ∧
        (∀ t₀ ∈ W, ∀ t ≤ 0, qU t₀ 0 t = q₀ t) ∧
        (∀ t₀ ∈ W, ∀ t ≥ 0, qS t₀ 0 t = q₀ t) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ≤ 0,
          HasDerivAt (qU t₀ ε) (sympGrad H (qU t₀ ε t) + ε • g (qU t₀ ε t, t + t₀)) t) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, ∀ t ≥ 0,
          HasDerivAt (qS t₀ ε) (sympGrad H (qS t₀ ε t) + ε • g (qS t₀ ε t, t + t₀)) t) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, Tendsto (fun t ↦ H (qU t₀ ε t)) atBot (𝓝 (hLim ε))) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ, Tendsto (fun t ↦ H (qS t₀ ε t)) atTop (𝓝 (hLim ε))) ∧
        (∀ t₀ ∈ W, ∀ ε ∈ Ioo (-δ) δ,
          AEStronglyMeasurable (fun t ↦ sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀)))
            (volume.restrict (Iic 0)) ∧
          AEStronglyMeasurable (fun t ↦ sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀)))
            (volume.restrict (Ioi 0))) ∧
        (∀ t₀ ∈ W, ∀ t ≤ 0,
          Tendsto (fun ε ↦ sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀)))
            (𝓝 0) (𝓝 (sympWedge (sympGrad H (q₀ t)) (g (q₀ t, t + t₀))))) ∧
        (∀ t₀ ∈ W, ∀ t > 0,
          Tendsto (fun ε ↦ sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀)))
            (𝓝 0) (𝓝 (sympWedge (sympGrad H (q₀ t)) (g (q₀ t, t + t₀))))) ∧
        (∀ t₀ ∈ W, ∃ B : ℝ → ℝ, Integrable B ∧ ∀ ε ∈ Ioo (-δ) δ,
          (∀ t ≤ 0, |sympWedge (sympGrad H (qU t₀ ε t)) (g (qU t₀ ε t, t + t₀))| ≤ B t) ∧
          (∀ t > 0, |sympWedge (sympGrad H (qS t₀ ε t)) (g (qS t₀ ε t, t + t₀))| ≤ B t)) ∧
        melnikovFunction (sympGrad H) g q₀ 0 = 0 ∧
        HasDerivAt (melnikovFunction (sympGrad H) g q₀) 0 0 ∧
        (∀ ε ∈ Ioo 0 δ, ∀ t₀ ∈ W, H (qU t₀ ε 0) ≠ H (qS t₀ ε 0))) :=
  ⟨melnikov_split_sharpness_nonvacuity, melnikov_split_sharpness_degenerate⟩

end MelnikovSharpness

end Dynamics
