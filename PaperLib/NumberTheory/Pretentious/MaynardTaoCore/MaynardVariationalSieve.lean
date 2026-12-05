module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.CoordinateSimplex

import TauCeti.MeasureTheory.Integral.FullSimplex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Maynard Continuous Simplex Variational Bounds

Continuous variational theory for the Maynard--Tao multidimensional sieve method:
- **Continuous simplex functionals** (`maynardIntegralI`, `maynardIntegralJ`, `maynardRatio`) on
  the canonical coordinate simplex `TauCeti.coordinateSimplex (Fin k)` and its Lebesgue volume
  $(k!)^{-1}$.
- **Constant-weight evaluation** $M_{d+1}(1) = 2(d+1)/(d+2)$ and concrete $d = 1$ witness.
- **Maynard's product trial function** (`maynardTrialFactor`, `maynardTrialFn`), exact 1D moment
  integrals, product-integral reduction, and the quantitative Chebyshev variational lower bound
  (`maynardRatio_maynardTrialFn_ge`).
- **Logarithmic growth and unboundedness** (`exists_maynardRatio_ge_log_sub`,
  `exists_maynardRatio_gt`), together with an explicit barrier-beating witness at $d = 200$
  (`maynardRatio_maynardTrialFn_two_hundred_gt_two`).

All results are proved unconditionally from standard Lean axioms.
-/

public section

namespace Pretentious

open Finset MeasureTheory Set
open scoped BigOperators ENNReal Pointwise

/-! ## Continuous Maynard Simplex Variational Ratio -/

private lemma setIntegral_coordinateSimplex_eq_fullSimplex (m : ℕ) (g : (Fin m → ℝ) → ℝ) :
    ∫ y in TauCeti.coordinateSimplex (Fin m), g y = ∫ u in TauCeti.fullSimplex m, g u.ofLp := by
  rw [← (PiLp.volume_preserving_ofLp (Fin m)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurableEmbedding,
    show WithLp.ofLp ⁻¹' TauCeti.coordinateSimplex (Fin m) = TauCeti.fullSimplex m by ext u; simp]

private lemma integral_sub_sum_pow_fullSimplex (m : ℕ) :
    ∀ n : ℕ, ∫ u in TauCeti.fullSimplex m, (1 - ∑ i : Fin m, u i) ^ n =
      (n.factorial : ℝ) / ((m + n).factorial : ℝ) := by
  induction m with
  | zero =>
    intro n
    have hv : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      rw [show (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
        Measure.pi_of_empty]; simp
    have hvLp : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      simpa [hv] using (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage
        MeasurableSet.univ.nullMeasurableSet
    simp [TauCeti.fullSimplex_zero_eq_univ, Measure.real, hvLp,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℝ) ≠ 0)]
  | succ m ih =>
    intro n
    have hcont : Continuous fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (1 - ∑ i : Fin (m + 1), u i) ^ n := by
      have hu : ∀ i : Fin (m + 1), Continuous fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦ u i :=
        fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).continuous
      fun_prop
    rw [TauCeti.setIntegral_fullSimplex_eq_iterated
      (hcont.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex _)) 0,
      setIntegral_congr_fun (TauCeti.isClosed_coordinateSimplex _).measurableSet fun y hy ↦ by
        set S : ℝ := 1 - ∑ k, y k
        have hS : 0 ≤ S := sub_nonneg.mpr ((TauCeti.mem_coordinateSimplex _ _).1 hy).2
        simp_rw [show ∀ t : ℝ, 1 - ∑ i : Fin (m + 1),
          (WithLp.toLp 2 (Fin.insertNth 0 t y) : EuclideanSpace ℝ (Fin (m + 1))) i = S - t from
          fun t ↦ by simp [S, Fin.sum_univ_succ]; ring]
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS,
          intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ n) S, sub_self, sub_zero,
          integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero],
      setIntegral_coordinateSimplex_eq_fullSimplex]
    simp_rw [div_eq_mul_inv]; rw [integral_mul_const, ih (n + 1),
      show m + (n + 1) = m + 1 + n by omega, Nat.factorial_succ n]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hmn : ((m + 1 + n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [hn1, hmn]

/-- The `ℝ≥0∞`-valued Lebesgue measure of `TauCeti.coordinateSimplex (Fin k)` is `(k!)⁻¹`. -/
theorem volume_coordinateSimplex_fin (k : ℕ) :
    volume (TauCeti.coordinateSimplex (Fin k)) = ENNReal.ofReal ((k.factorial : ℝ)⁻¹) := by
  have hreal : volume.real (TauCeti.fullSimplex k) = (k.factorial : ℝ)⁻¹ := by
    simpa [one_div] using integral_sub_sum_pow_fullSimplex k 0
  rw [← (PiLp.volume_preserving_ofLp (Fin k)).measure_preimage
      (TauCeti.isClosed_coordinateSimplex (Fin k)).measurableSet.nullMeasurableSet,
    show WithLp.ofLp ⁻¹' TauCeti.coordinateSimplex (Fin k) = TauCeti.fullSimplex k by ext u; simp,
    ← hreal, Measure.real,
    ENNReal.ofReal_toReal (TauCeti.isCompact_fullSimplex k).measure_lt_top.ne]

/-- The real-valued Lebesgue volume of `TauCeti.coordinateSimplex (Fin k)` is `(k!)⁻¹`. -/
theorem volume_real_coordinateSimplex_fin (k : ℕ) :
    volume.real (TauCeti.coordinateSimplex (Fin k)) = (k.factorial : ℝ)⁻¹ := by
  rw [Measure.real, volume_coordinateSimplex_fin,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))]

/-- The $k$-dimensional Maynard denominator integral $I_k(F) = \int_{\Delta_k} F(u)^2\,du$. -/
noncomputable def maynardIntegralI (k : ℕ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ u in TauCeti.coordinateSimplex (Fin k), (F u) ^ 2

theorem maynardIntegralI_def (k : ℕ) (F : (Fin k → ℝ) → ℝ) :
    maynardIntegralI k F = ∫ u in TauCeti.coordinateSimplex (Fin k), (F u) ^ 2 := by rfl

/-- The $j$-th Maynard numerator integral $J_j(F)$. -/
noncomputable def maynardIntegralJ {d : ℕ} (j : Fin (d + 1)) (F : (Fin (d + 1) → ℝ) → ℝ) : ℝ :=
  ∫ v in TauCeti.coordinateSimplex (Fin d),
    (∫ t in (0 : ℝ)..(1 - ∑ i, v i), F (j.insertNth t v)) ^ 2

theorem maynardIntegralJ_def {d : ℕ} (j : Fin (d + 1)) (F : (Fin (d + 1) → ℝ) → ℝ) :
    maynardIntegralJ j F =
      ∫ v in TauCeti.coordinateSimplex (Fin d),
        (∫ t in (0 : ℝ)..(1 - ∑ i, v i), F (j.insertNth t v)) ^ 2 := by rfl

/-- The Maynard variational ratio $M_{d+1}(F) = (\sum_j J_j(F)) / I_{d+1}(F)$. -/
noncomputable def maynardRatio {d : ℕ} (F : (Fin (d + 1) → ℝ) → ℝ) : ℝ :=
  (∑ j : Fin (d + 1), maynardIntegralJ j F) / maynardIntegralI (d + 1) F

theorem maynardRatio_def {d : ℕ} (F : (Fin (d + 1) → ℝ) → ℝ) :
    maynardRatio F = (∑ j : Fin (d + 1), maynardIntegralJ j F) / maynardIntegralI (d + 1) F := by
  rfl

theorem maynardIntegralI_nonneg (k : ℕ) (F : (Fin k → ℝ) → ℝ) : 0 ≤ maynardIntegralI k F :=
  setIntegral_nonneg (TauCeti.isClosed_coordinateSimplex (Fin k)).measurableSet
    fun _ _ ↦ sq_nonneg _

theorem maynardIntegralJ_nonneg {d : ℕ} (j : Fin (d + 1)) (F : (Fin (d + 1) → ℝ) → ℝ) :
    0 ≤ maynardIntegralJ j F :=
  setIntegral_nonneg (TauCeti.isClosed_coordinateSimplex (Fin d)).measurableSet
    fun _ _ ↦ sq_nonneg _

theorem maynardRatio_nonneg {d : ℕ} (F : (Fin (d + 1) → ℝ) → ℝ) : 0 ≤ maynardRatio F :=
  div_nonneg (Finset.sum_nonneg fun j _ ↦ maynardIntegralJ_nonneg j F)
    (maynardIntegralI_nonneg (d + 1) F)

@[simp] theorem maynardIntegralI_zero (k : ℕ) : maynardIntegralI k (fun _ ↦ 0) = 0 := by
  simp [maynardIntegralI_def]

@[simp] theorem maynardIntegralJ_zero {d : ℕ} (j : Fin (d + 1)) :
    maynardIntegralJ j (fun _ ↦ 0) = 0 := by simp [maynardIntegralJ_def]

@[simp] theorem maynardRatio_zero (d : ℕ) :
    maynardRatio (fun _ : Fin (d + 1) → ℝ ↦ 0) = 0 := by simp [maynardRatio_def]

theorem maynardIntegralI_const_mul (k : ℕ) (c : ℝ) (F : (Fin k → ℝ) → ℝ) :
    maynardIntegralI k (fun u ↦ c * F u) = c ^ 2 * maynardIntegralI k F := by
  simp only [maynardIntegralI_def, mul_pow]; exact integral_const_mul _ _

theorem maynardIntegralJ_const_mul {d : ℕ} (j : Fin (d + 1)) (c : ℝ)
    (F : (Fin (d + 1) → ℝ) → ℝ) :
    maynardIntegralJ j (fun u ↦ c * F u) = c ^ 2 * maynardIntegralJ j F := by
  simp only [maynardIntegralJ_def, intervalIntegral.integral_const_mul, mul_pow]
  exact integral_const_mul _ _

/-- Nonzero scaling invariance of `maynardRatio`. -/
theorem maynardRatio_const_mul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (F : (Fin (d + 1) → ℝ) → ℝ) :
    maynardRatio (fun u ↦ c * F u) = maynardRatio F := by
  rw [maynardRatio_def, maynardRatio_def, maynardIntegralI_const_mul,
    show ∑ j : Fin (d + 1), maynardIntegralJ j (fun u ↦ c * F u) =
      c ^ 2 * ∑ j : Fin (d + 1), maynardIntegralJ j F by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ maynardIntegralJ_const_mul j c F,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Exact evaluation of $I_k(1) = (k!)^{-1}$. -/
theorem maynardIntegralI_const_one (k : ℕ) :
    maynardIntegralI k (fun _ ↦ 1) = (k.factorial : ℝ)⁻¹ := by
  simp [maynardIntegralI_def, volume_real_coordinateSimplex_fin]

/-- Exact evaluation of $J_j(1) = 2 / (d + 2)!$. -/
theorem maynardIntegralJ_const_one {d : ℕ} (j : Fin (d + 1)) :
    maynardIntegralJ j (fun _ ↦ 1) = 2 / ((d + 2).factorial : ℝ) := by
  rw [maynardIntegralJ_def]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  rw [setIntegral_coordinateSimplex_eq_fullSimplex]
  simpa using integral_sub_sum_pow_fullSimplex d 2

/-- Exact evaluation of the constant-weight Maynard ratio $M_{d+1}(1) = 2(d+1)/(d+2) < 2$. -/
theorem maynardRatio_const_one (d : ℕ) :
    maynardRatio (fun _ : Fin (d + 1) → ℝ ↦ 1) = 2 * ((d : ℝ) + 1) / ((d : ℝ) + 2) := by
  rw [maynardRatio_def, maynardIntegralI_const_one]
  simp only [maynardIntegralJ_const_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [show ((d + 2).factorial : ℝ) = ((d : ℝ) + 2) * ((d + 1).factorial : ℝ) by
    rw [show d + 2 = (d + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring]
  have hd1 : ((d + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  push_cast; field_simp [hd1, hd2]

/-- Concrete non-vacuity check: for $d = 1$ ($k = 2$), the constant weight gives ratio $4/3$. -/
theorem maynardRatio_const_one_one : maynardRatio (fun _ : Fin 2 → ℝ ↦ 1) = 4 / 3 := by
  rw [maynardRatio_const_one 1]; norm_num

/-! ### Maynard's Trial Function and Exact 1D Integrals -/

/-- One-dimensional factor $g_{A,T}(u) = (1 + A u)^{-1} \mathbf{1}_{[0, T]}(u)$. -/
noncomputable def maynardTrialFactor (A T u : ℝ) : ℝ :=
  if 0 ≤ u ∧ u ≤ T then 1 / (1 + A * u) else 0

theorem maynardTrialFactor_def (A T u : ℝ) :
    maynardTrialFactor A T u = if 0 ≤ u ∧ u ≤ T then 1 / (1 + A * u) else 0 := by rfl

theorem maynardTrialFactor_nonneg {A : ℝ} (hA : 0 ≤ A) (T u : ℝ) :
    0 ≤ maynardTrialFactor A T u := by
  rw [maynardTrialFactor_def]; split_ifs with h
  · exact div_nonneg zero_le_one (by nlinarith [h.1])
  · exact le_rfl

theorem maynardTrialFactor_le_one {A : ℝ} (hA : 0 ≤ A) (T u : ℝ) :
    maynardTrialFactor A T u ≤ 1 := by
  rw [maynardTrialFactor_def]; split_ifs with h
  · exact div_le_one_of_le₀ (by nlinarith [h.1]) (by nlinarith [h.1])
  · exact zero_le_one

theorem measurable_maynardTrialFactor (A T : ℝ) : Measurable (maynardTrialFactor A T) := by
  rw [show maynardTrialFactor A T = (Set.Icc 0 T).indicator (fun u ↦ 1 / (1 + A * u)) by
    ext u; simp [maynardTrialFactor_def, Set.indicator, Set.mem_Icc]]
  exact Measurable.indicator (by fun_prop) measurableSet_Icc

/-- Maynard's $k$-dimensional product trial function $F_{k,A,T}(t) = \prod_i g_{A,T}(k t_i)$. -/
noncomputable def maynardTrialFn (k : ℕ) (A T : ℝ) (t : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, maynardTrialFactor A T ((k : ℝ) * t i)

theorem maynardTrialFn_def (k : ℕ) (A T : ℝ) (t : Fin k → ℝ) :
    maynardTrialFn k A T t = ∏ i : Fin k, maynardTrialFactor A T ((k : ℝ) * t i) := by rfl

theorem maynardTrialFn_nonneg (k : ℕ) {A : ℝ} (hA : 0 ≤ A) (T : ℝ) (t : Fin k → ℝ) :
    0 ≤ maynardTrialFn k A T t := Finset.prod_nonneg fun _ _ ↦ maynardTrialFactor_nonneg hA T _

theorem maynardTrialFn_le_one (k : ℕ) {A : ℝ} (hA : 0 ≤ A) (T : ℝ) (t : Fin k → ℝ) :
    maynardTrialFn k A T t ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ maynardTrialFactor_nonneg hA T _)
    (fun _ _ ↦ maynardTrialFactor_le_one hA T _)

theorem measurable_maynardTrialFn (k : ℕ) (A T : ℝ) : Measurable (maynardTrialFn k A T) := by
  unfold maynardTrialFn; exact Finset.measurable_prod _ fun i _ ↦
    (measurable_maynardTrialFactor A T).comp (measurable_const.mul (measurable_pi_apply i))

private lemma one_add_mul_pos_of_mem_uIcc {A T u : ℝ} (hA : 0 < A) (hT : 0 ≤ T)
    (hu : u ∈ Set.uIcc 0 T) : 0 < 1 + A * u := by rw [Set.uIcc_of_le hT] at hu; nlinarith [hu.1]

private lemma continuousOn_inv_one_add_mul {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T) :
    ContinuousOn (fun u ↦ 1 / (1 + A * u)) (Set.uIcc 0 T) := fun _u hu ↦
  (continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
    (one_add_mul_pos_of_mem_uIcc hA hT hu).ne').continuousWithinAt

private lemma continuousOn_sq_inv_one_add_mul {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T) :
    ContinuousOn (fun u ↦ (1 / (1 + A * u)) ^ 2) (Set.uIcc 0 T) :=
  (continuousOn_inv_one_add_mul hA hT).pow 2

/-- First exact 1D integral: with $T = (e^A - 1)/A$, $\int_0^T (1 + A u)^{-1}\,du = 1$. -/
theorem intervalIntegral_inv_one_add_mul {A : ℝ} (hA : 0 < A) :
    ∫ u in (0 : ℝ)..((Real.exp A - 1) / A), 1 / (1 + A * u) = 1 := by
  set T : ℝ := (Real.exp A - 1) / A
  have hT : 0 ≤ T := div_nonneg (sub_nonneg.mpr (Real.one_le_exp hA.le)) hA.le
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun x ↦ Real.log (1 + A * x) / A) (1 / (1 + A * u)) u := fun u hu ↦ by
    have hpos := one_add_mul_pos_of_mem_uIcc hA hT hu
    convert (((by simpa using ((hasDerivAt_id u).const_mul A).const_add (1 : ℝ) :
      HasDerivAt (fun x ↦ 1 + A * x) A u).log hpos.ne').div_const A) using 1
    field_simp [hA.ne', hpos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuousOn_inv_one_add_mul hA hT).intervalIntegrable,
    show 1 + A * T = Real.exp A by dsimp [T]; field_simp [hA.ne']; ring]
  simp only [mul_zero, add_zero, Real.log_one, zero_div, sub_zero, Real.log_exp]
  exact div_self hA.ne'

/-- Second exact 1D integral: $\int_0^T (1 + A u)^{-2}\,du = (1 - e^{-A})/A$. -/
theorem intervalIntegral_sq_inv_one_add_mul {A : ℝ} (hA : 0 < A) :
    ∫ u in (0 : ℝ)..((Real.exp A - 1) / A), (1 / (1 + A * u)) ^ 2 = (1 - Real.exp (-A)) / A := by
  set T : ℝ := (Real.exp A - 1) / A
  have hT : 0 ≤ T := div_nonneg (sub_nonneg.mpr (Real.one_le_exp hA.le)) hA.le
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun x ↦ -(1 / (A * (1 + A * x)))) ((1 / (1 + A * u)) ^ 2) u := fun u hu ↦ by
    have hpos := one_add_mul_pos_of_mem_uIcc hA hT hu
    convert ((((by simpa using ((hasDerivAt_id u).const_mul A).const_add (1 : ℝ) :
      HasDerivAt (fun x ↦ 1 + A * x) A u).const_mul A).inv (mul_pos hA hpos).ne').neg) using 1
    · ext x; simp [one_div]
    · field_simp [hA.ne', hpos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuousOn_sq_inv_one_add_mul hA hT).intervalIntegrable,
    show 1 + A * T = Real.exp A by dsimp [T]; field_simp [hA.ne']; ring,
    mul_zero, add_zero, mul_one, Real.exp_neg]
  field_simp [hA.ne', (Real.exp_pos A).ne']; ring

/-- Third exact 1D integral: $\int_0^T u (1 + A u)^{-2}\,du = (A - 1 + e^{-A})/A^2$. -/
theorem intervalIntegral_mul_inv_one_add_mul_sq {A : ℝ} (hA : 0 < A) :
    ∫ u in (0 : ℝ)..((Real.exp A - 1) / A), u / (1 + A * u) ^ 2 =
      (A - 1 + Real.exp (-A)) / A ^ 2 := by
  set T : ℝ := (Real.exp A - 1) / A
  have hT : 0 ≤ T := div_nonneg (sub_nonneg.mpr (Real.one_le_exp hA.le)) hA.le
  rw [intervalIntegral.integral_congr (g := fun u ↦ A⁻¹ * (1 / (1 + A * u) - (1 / (1 + A * u)) ^ 2))
      fun u hu ↦ by
        have hpos := one_add_mul_pos_of_mem_uIcc hA hT hu; field_simp [hA.ne', hpos.ne']; ring,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuousOn_inv_one_add_mul hA hT).intervalIntegrable
      (continuousOn_sq_inv_one_add_mul hA hT).intervalIntegrable,
    intervalIntegral_inv_one_add_mul hA, intervalIntegral_sq_inv_one_add_mul hA]
  field_simp [hA.ne']; ring

/-- Second-moment upper bound: $\int_0^T u^2 (1 + A u)^{-2}\,du \le T / A^2$. -/
theorem intervalIntegral_sq_mul_inv_one_add_mul_sq_le {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T) :
    ∫ u in (0 : ℝ)..T, u ^ 2 / (1 + A * u) ^ 2 ≤ T / A ^ 2 := by
  have hint : IntervalIntegrable (fun u ↦ u ^ 2 / (1 + A * u) ^ 2) volume 0 T := by
    rw [show (fun u ↦ u ^ 2 / (1 + A * u) ^ 2) = fun u ↦ u ^ 2 * (1 / (1 + A * u)) ^ 2 by
      ext u; rw [one_div, inv_pow, div_eq_mul_inv]]
    exact ((continuousOn_id.pow 2).mul (continuousOn_sq_inv_one_add_mul hA hT)).intervalIntegrable
  calc
    ∫ u in (0 : ℝ)..T, u ^ 2 / (1 + A * u) ^ 2
      ≤ ∫ _u in (0 : ℝ)..T, (1 / A ^ 2 : ℝ) :=
        intervalIntegral.integral_mono_on hT hint intervalIntegrable_const fun u hu ↦ by
          rw [div_le_div_iff₀ (sq_pos_of_pos (by nlinarith [hu.1])) (sq_pos_of_pos hA)]
          nlinarith [hu.1]
    _ = T / A ^ 2 := by simp [div_eq_mul_inv]

/-! ### Product-Integral Reduction and Chebyshev Variational Bound -/

private lemma indicator_pi_prod {ι : Type*} [Fintype ι] (s : ι → Set ℝ)
    (f : ι → ℝ → ℝ) (x : ι → ℝ) :
    (Set.univ.pi s).indicator (fun u ↦ ∏ i, f i (u i)) x = ∏ i, (s i).indicator (f i) (x i) := by
  by_cases hx : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hx]
    exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) _).symm
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
    rcases hx with ⟨i₀, hi₀⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm

private lemma setIntegral_pi_Icc_prod {m : ℕ} {T : ℝ} (hT : 0 ≤ T) (f : Fin m → ℝ → ℝ) :
    ∫ u in Set.univ.pi (fun _ : Fin m ↦ Set.Icc (0 : ℝ) T), ∏ i, f i (u i) =
      ∏ i : Fin m, ∫ t in (0 : ℝ)..T, f i t := by
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
  simp_rw [indicator_pi_prod]; rw [integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hT]

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ⟨hint, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨ha'.add hint, (integral_add ha' hint).trans (by rw [heq])⟩

private lemma maynardIntegralI_maynardTrialFn_pos {k : ℕ} (hk : 1 ≤ k) {A T : ℝ}
    (hA : 0 < A) (hT : 0 < T) : 0 < maynardIntegralI k (maynardTrialFn k A T) := by
  rw [maynardIntegralI_def]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set δ : ℝ := min (T / k) (1 / k)
  have hδ_pos : 0 < δ := lt_min (div_pos hT hkpos) (div_pos zero_lt_one hkpos)
  set Q : Set (Fin k → ℝ) := Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) δ)
  have hQ_sub : Q ⊆ TauCeti.coordinateSimplex (Fin k) := fun u hu ↦
    (TauCeti.mem_coordinateSimplex _ _).2 ⟨fun i ↦ (hu i trivial).1,
      ((Finset.sum_le_sum fun i _ ↦ (hu i trivial).2).trans_eq (by simp)).trans <|
        (mul_le_mul_of_nonneg_left (show δ ≤ 1 / (k : ℝ) from min_le_right _ _) hkpos.le).trans_eq
          (mul_one_div_cancel hkpos.ne')⟩
  have hF_bound : ∀ u ∈ Q, (1 / (1 + A * T)) ^ (2 * k) ≤ (maynardTrialFn k A T u) ^ 2 :=
    fun u hu ↦ by
    have h1 : (1 / (1 + A * T)) ^ k ≤ maynardTrialFn k A T u := by
      rw [maynardTrialFn_def]
      refine (by simp : (1 / (1 + A * T)) ^ k = ∏ _i : Fin k, (1 / (1 + A * T))).trans_le
        (Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg zero_le_one (by nlinarith)) fun i _ ↦ ?_)
      have hui := hu i trivial
      have hku_le : (k : ℝ) * u i ≤ T :=
        (mul_le_mul_of_nonneg_left (hui.2.trans (min_le_left _ _)) hkpos.le).trans_eq
          (mul_div_cancel₀ T hkpos.ne')
      rw [maynardTrialFactor_def,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨mul_nonneg hkpos.le hui.1, hku_le⟩ h]
      exact one_div_le_one_div_of_le (by nlinarith [mul_nonneg hkpos.le hui.1]) (by nlinarith)
    simpa [pow_mul, mul_comm] using
      pow_le_pow_left₀ (pow_nonneg (div_nonneg zero_le_one (by nlinarith)) k) h1 2
  have hvol_ne : volume (TauCeti.coordinateSimplex (Fin k)) ≠ ⊤ := by
    rw [volume_coordinateSimplex_fin]; exact ENNReal.ofReal_lt_top.ne
  have hF_int :
      IntegrableOn (fun u ↦ (maynardTrialFn k A T u) ^ 2) (TauCeti.coordinateSimplex (Fin k)) :=
    Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const (hs := hvol_ne))
      ((measurable_maynardTrialFn k A T).pow_const 2).aestronglyMeasurable (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [maynardTrialFn_nonneg k hA.le T u, maynardTrialFn_le_one k hA.le T u])
  have hstep1 := setIntegral_mono_on ((integrableOn_const (hs := hvol_ne)).mono_set hQ_sub)
    (hF_int.mono_set hQ_sub) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hF_bound
  have hstep2 := setIntegral_mono_set hF_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall hQ_sub)
  have hQ_vol : ∫ _u in Q, (1 / (1 + A * T)) ^ (2 * k) = δ ^ k * (1 / (1 + A * T)) ^ (2 * k) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real,
      show volume Q = ENNReal.ofReal (δ ^ k) by
        dsimp [Q]; rw [show (volume : Measure (Fin k → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
          Measure.pi_pi]; simp [Real.volume_Icc, ENNReal.ofReal_pow hδ_pos.le],
      ENNReal.toReal_ofReal (pow_nonneg hδ_pos.le k)]
  have hpos : 0 < δ ^ k * (1 / (1 + A * T)) ^ (2 * k) :=
    mul_pos (pow_pos hδ_pos k) (pow_pos (div_pos zero_lt_one (by nlinarith)) _)
  linarith

private lemma maynardIntegralI_maynardTrialFn_le {k : ℕ} (hk : 1 ≤ k) {A : ℝ} (hA : 0 < A) :
    maynardIntegralI k (maynardTrialFn k A ((Real.exp A - 1) / A)) ≤
      (((1 - Real.exp (-A)) / A) / (k : ℝ)) ^ k := by
  set T : ℝ := (Real.exp A - 1) / A
  have hT : 0 ≤ T := div_nonneg (sub_nonneg.mpr (Real.one_le_exp hA.le)) hA.le
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [maynardIntegralI_def]
  set Q : Set (Fin k → ℝ) := Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) (T / (k : ℝ)))
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hzero : ∀ u ∉ Q, (maynardTrialFn k A T u) ^ 2 = 0 := fun u hu ↦ by
    simp only [Q, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, not_forall] at hu
    rcases hu with ⟨i, hi⟩
    have hfi : maynardTrialFactor A T ((k : ℝ) * u i) = 0 := by
      rw [maynardTrialFactor_def]; exact ite_eq_right_iff.mpr fun hmem ↦
        (hi ⟨nonneg_of_mul_nonneg_right hmem.1 hkpos, (le_div_iff₀' hkpos).mpr hmem.2⟩).elim
    rw [maynardTrialFn_def, Finset.prod_eq_zero (Finset.mem_univ i) hfi, zero_pow two_ne_zero]
  have hcongr : Set.EqOn (fun u ↦ (maynardTrialFn k A T u) ^ 2)
      (fun u ↦ ∏ i : Fin k, (1 / (1 + A * ((k : ℝ) * u i))) ^ 2) Q := fun u hu ↦ by
    dsimp only; rw [maynardTrialFn_def, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ congrArg (· ^ 2) ?_
    rw [maynardTrialFactor_def, ite_eq_left_iff.mpr fun h ↦
      absurd ⟨mul_nonneg hkpos.le (hu i trivial).1, (le_div_iff₀' hkpos).mp (hu i trivial).2⟩ h]
  have hint_Q : IntegrableOn (fun u ↦ (maynardTrialFn k A T u) ^ 2) Q :=
    (ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      (continuousOn_finsetProd Finset.univ fun i _ ↦
        (continuousOn_sq_inv_one_add_mul hA hT).comp
          (continuousOn_const.mul (continuous_apply i).continuousOn) fun u hu ↦ by
            rw [Set.uIcc_of_le hT]
            exact ⟨mul_nonneg hkpos.le (hu i trivial).1,
              (le_div_iff₀' hkpos).mp (hu i trivial).2⟩)).congr_fun hcongr.symm hQ_meas
  have hset_eq : ∫ u in TauCeti.coordinateSimplex (Fin k), (maynardTrialFn k A T u) ^ 2 =
      ∫ u in TauCeti.coordinateSimplex (Fin k) ∩ Q, (maynardTrialFn k A T u) ^ 2 := by
    have hmeas := (TauCeti.isClosed_coordinateSimplex (Fin k)).measurableSet
    rw [← integral_indicator hmeas, ← integral_indicator (hmeas.inter hQ_meas)]
    congr 1; ext u
    by_cases h1 : u ∈ TauCeti.coordinateSimplex (Fin k) <;> by_cases h2 : u ∈ Q <;>
      simp [h1, h2, hzero]
  refine (hset_eq.le.trans (setIntegral_mono_set hint_Q (ae_of_all _ fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall Set.inter_subset_right))).trans_eq ?_
  rw [setIntegral_congr_fun hQ_meas hcongr,
    setIntegral_pi_Icc_prod (m := k) (div_nonneg hT hkpos.le)
      (fun (_ : Fin k) x ↦ (1 / (1 + A * ((k : ℝ) * x))) ^ 2)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1
  rw [intervalIntegral.integral_comp_mul_left (f := fun x ↦ (1 / (1 + A * x)) ^ 2) hkpos.ne',
    mul_zero, mul_div_cancel₀ T hkpos.ne', smul_eq_mul,
    intervalIntegral_sq_inv_one_add_mul hA, inv_mul_eq_div]

private lemma chebyshev_tail_bound {d : ℕ} {A : ℝ} (hA : 0 < A) {η : ℝ} (hη : 0 < η) :
    let T : ℝ := (Real.exp A - 1) / A
    let γ : ℝ := (1 - Real.exp (-A)) / A
    let μ : ℝ := (A - 1 + Real.exp (-A)) / (A * (1 - Real.exp (-A)))
    let Q : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) T)
    let B : Set (Fin d → ℝ) := Q ∩ {u | η < ∑ i : Fin d, (u i - μ)}
    ∫ u in B, ∏ i : Fin d, (1 / (1 + A * u i)) ^ 2 ≤
      γ ^ d * ((d : ℝ) * (T / (A ^ 2 * γ)) / η ^ 2) := by
  intro T γ μ Q B
  have hT : 0 ≤ T := div_nonneg (sub_nonneg.mpr (Real.one_le_exp hA.le)) hA.le
  have h1e : 0 < 1 - Real.exp (-A) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hA)]
  have hγ : 0 < γ := div_pos h1e hA
  have hB_meas : MeasurableSet B := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).inter <|
    measurableSet_lt measurable_const <|
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).sub measurable_const
  let w : (Fin d → ℝ) → ℝ := fun u ↦ ∏ i : Fin d, (1 / (1 + A * u i)) ^ 2
  have hw_cont : ContinuousOn w Q := continuousOn_finsetProd _ fun i _ ↦
    (continuousOn_sq_inv_one_add_mul hA hT).comp (continuous_apply i).continuousOn fun u hu ↦ by
      rw [Set.uIcc_of_le hT]; exact hu i trivial
  have hQ_compact : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsq_int : IntegrableOn
      (fun u : Fin d → ℝ ↦ ((∑ i : Fin d, (u i - μ)) ^ 2 / η ^ 2) * w u) Q :=
    ((((continuousOn_finsetSum _ fun i _ ↦
      (continuous_apply i).continuousOn.sub continuousOn_const).pow 2).div_const _).mul
      hw_cont).integrableOn_compact hQ_compact
  have hstep12 : ∫ u in B, w u ≤ ∫ u in Q, ((∑ i : Fin d, (u i - μ)) ^ 2 / η ^ 2) * w u :=
    (setIntegral_mono_on ((hw_cont.integrableOn_compact hQ_compact).mono_set Set.inter_subset_left)
      (hsq_int.mono_set Set.inter_subset_left) hB_meas fun u hu ↦ by
        have hw_nn : 0 ≤ w u := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
        have hgt : η < ∑ i : Fin d, (u i - μ) := hu.2
        have h1le : 1 ≤ (∑ i : Fin d, (u i - μ)) ^ 2 / η ^ 2 :=
          (one_le_div (sq_pos_of_pos hη)).mpr (by nlinarith)
        nlinarith).trans (setIntegral_mono_set hsq_int (ae_of_all _ fun u ↦ mul_nonneg
      (div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
      (Filter.Eventually.of_forall Set.inter_subset_left))
  have hterm_int : ∀ i l : Fin d,
      IntegrableOn (fun u : Fin d → ℝ ↦ (u i - μ) * (u l - μ) * w u) Q := fun i l ↦
    ((((continuous_apply i).continuousOn.sub continuousOn_const).mul
      ((continuous_apply l).continuousOn.sub continuousOn_const)).mul
      hw_cont).integrableOn_compact hQ_compact
  have hQ_eval : ∫ u in Q, ((∑ i : Fin d, (u i - μ)) ^ 2 / η ^ 2) * w u =
      (η ^ 2)⁻¹ * ∑ i : Fin d, ∑ l : Fin d, ∫ u in Q, (u i - μ) * (u l - μ) * w u := by
    simp_rw [show ∀ u : Fin d → ℝ, ((∑ i : Fin d, (u i - μ)) ^ 2 / η ^ 2) * w u =
      (η ^ 2)⁻¹ * ∑ i : Fin d, ∑ l : Fin d, (u i - μ) * (u l - μ) * w u from fun u ↦ by
        rw [div_eq_inv_mul, mul_assoc]; congr 1
        rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]]
    rw [integral_const_mul, (integral_finset_sum' _ fun i _ ↦
      (integral_finset_sum' _ fun l _ ↦ hterm_int i l).1).2]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (integral_finset_sum' _ fun l _ ↦ hterm_int i l).2
  have hc2 := continuousOn_sq_inv_one_add_mul hA hT
  have hmean_zero : ∫ t in (0 : ℝ)..T, (t - μ) * (1 / (1 + A * t)) ^ 2 = 0 := by
    have ht1 : IntervalIntegrable (fun t ↦ t * (1 / (1 + A * t)) ^ 2) volume 0 T :=
      (continuousOn_id.mul hc2).intervalIntegrable
    have ht2 : IntervalIntegrable (fun t ↦ μ * (1 / (1 + A * t)) ^ 2) volume 0 T :=
      (continuousOn_const.mul hc2).intervalIntegrable
    rw [show (fun t ↦ (t - μ) * (1 / (1 + A * t)) ^ 2) =
        fun t ↦ t * (1 / (1 + A * t)) ^ 2 - μ * (1 / (1 + A * t)) ^ 2 by ext t; ring,
      intervalIntegral.integral_sub ht1 ht2, intervalIntegral.integral_const_mul,
      show (fun t ↦ t * (1 / (1 + A * t)) ^ 2) = fun t ↦ t / (1 + A * t) ^ 2 by
        ext t; rw [one_div, inv_pow, div_eq_mul_inv],
      intervalIntegral_mul_inv_one_add_mul_sq hA, intervalIntegral_sq_inv_one_add_mul hA]
    dsimp [μ]; field_simp [hA.ne', h1e.ne']; ring
  have hvar_le : ∫ t in (0 : ℝ)..T, (t - μ) ^ 2 * (1 / (1 + A * t)) ^ 2 ≤ T / A ^ 2 := by
    have h1 : IntervalIntegrable (fun t ↦ t ^ 2 * (1 / (1 + A * t)) ^ 2) volume 0 T :=
      ((continuousOn_id.pow 2).mul hc2).intervalIntegrable
    have h2 : IntervalIntegrable (fun t ↦ (t - μ) * (1 / (1 + A * t)) ^ 2) volume 0 T :=
      ((continuousOn_id.sub continuousOn_const).mul hc2).intervalIntegrable
    rw [show (fun t ↦ (t - μ) ^ 2 * (1 / (1 + A * t)) ^ 2) =
        fun t ↦ t ^ 2 * (1 / (1 + A * t)) ^ 2 -
          (2 * μ) * ((t - μ) * (1 / (1 + A * t)) ^ 2) - μ ^ 2 * (1 / (1 + A * t)) ^ 2 by
        ext t; ring,
      intervalIntegral.integral_sub (h1.sub (h2.const_mul _)) (hc2.intervalIntegrable.const_mul _),
      intervalIntegral.integral_sub h1 (h2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hmean_zero, mul_zero, sub_zero,
      intervalIntegral_sq_inv_one_add_mul hA,
      show (fun t ↦ t ^ 2 * (1 / (1 + A * t)) ^ 2) = fun t ↦ t ^ 2 / (1 + A * t) ^ 2 by
        ext t; rw [one_div, inv_pow, div_eq_mul_inv]]
    linarith [intervalIntegral_sq_mul_inv_one_add_mul_sq_le hA hT, mul_nonneg (sq_nonneg μ) hγ.le]
  have hoff : ∀ i l : Fin d, i ≠ l → ∫ u in Q, (u i - μ) * (u l - μ) * w u = 0 := fun i l hil ↦ by
    simp_rw [show ∀ u : Fin d → ℝ, (u i - μ) * (u l - μ) * w u =
      ∏ m : Fin d, ((if m = i then u m - μ else 1) * (if m = l then u m - μ else 1) *
        (1 / (1 + A * u m)) ^ 2) from fun u ↦ by
      simp_rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]; rfl]
    rw [setIntegral_pi_Icc_prod (m := d) hT
      (fun m t ↦ (if m = i then t - μ else 1) * (if m = l then t - μ else 1) *
        (1 / (1 + A * t)) ^ 2)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hil] using hmean_zero)
  have hdiag : ∀ i : Fin d, ∫ u in Q, (u i - μ) * (u i - μ) * w u ≤ γ ^ (d - 1) * (T / A ^ 2) :=
    fun i ↦ by
      simp_rw [show ∀ u : Fin d → ℝ, (u i - μ) * (u i - μ) * w u =
        ∏ m : Fin d, ((if m = i then (u m - μ) ^ 2 else 1) * (1 / (1 + A * u m)) ^ 2) from
        fun u ↦ by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp only [Finset.mem_univ,
          ite_true, sq, w]]
      rw [setIntegral_pi_Icc_prod (m := d) hT
        (fun m t ↦ (if m = i then (t - μ) ^ 2 else 1) * (1 / (1 + A * t)) ^ 2),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        show ∏ m ∈ Finset.univ.erase i,
            ∫ t in (0 : ℝ)..T, (if m = i then (t - μ) ^ 2 else 1) * (1 / (1 + A * t)) ^ 2 =
            γ ^ (d - 1) by
          rw [Finset.prod_congr rfl fun m hm ↦ by
              simp only [(Finset.mem_erase.mp hm).1, ite_false, one_mul]
              exact intervalIntegral_sq_inv_one_add_mul hA,
            Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin], mul_comm]
      simpa only [ite_true] using mul_le_mul_of_nonneg_left hvar_le (pow_nonneg hγ.le _)
  have hsum_le : ∑ i : Fin d, ∑ l : Fin d, ∫ u in Q, (u i - μ) * (u l - μ) * w u ≤
      (d : ℝ) * (γ ^ (d - 1) * (T / A ^ 2)) :=
    ((Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i (fun l _ hli ↦ hoff i l hli.symm)
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans_le (Finset.sum_le_sum fun i _ ↦ hdiag i)
      ).trans_eq (by simp)
  exact (hstep12.trans_eq hQ_eval).trans
    ((mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (sq_nonneg _))).trans_eq <| by
      cases d with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel, pow_succ]; field_simp [hA.ne', hγ.ne', hη.ne'])

private lemma maynardIntegralJ_maynardTrialFn_ge {d : ℕ} (_hd : 1 ≤ d) (j : Fin (d + 1))
    {A : ℝ} (hA : 0 < A)
    (hη : 0 < (d + 1 : ℝ) - (Real.exp A - 1) / A -
      (d : ℝ) * ((A - 1 + Real.exp (-A)) / (A * (1 - Real.exp (-A))))) :
    let T : ℝ := (Real.exp A - 1) / A
    let γ : ℝ := (1 - Real.exp (-A)) / A
    let μ : ℝ := (A - 1 + Real.exp (-A)) / (A * (1 - Real.exp (-A)))
    γ ^ d / ((d + 1 : ℝ) ^ (d + 2)) *
      (1 - (d : ℝ) * (T / (A ^ 2 * γ)) / ((d + 1 : ℝ) - T - (d : ℝ) * μ) ^ 2) ≤
      maynardIntegralJ j (maynardTrialFn (d + 1) A T) := by
  intro T γ μ
  have hk_cast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; rfl
  have hkpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hT : 0 ≤ T := div_nonneg (sub_nonneg.mpr (Real.one_le_exp hA.le)) hA.le
  set η : ℝ := (d + 1 : ℝ) - T - (d : ℝ) * μ
  have hsplit_fn : ∀ (v : Fin d → ℝ) (t : ℝ), maynardTrialFn (d + 1) A T (j.insertNth t v) =
      maynardTrialFactor A T (((d : ℝ) + 1) * t) *
        ∏ i : Fin d, maynardTrialFactor A T (((d : ℝ) + 1) * v i) := fun v t ↦ by
    rw [maynardTrialFn_def, Fin.prod_univ_succAbove _ j]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hk_cast]
  have hint_g : ∀ a b : ℝ, IntervalIntegrable
      (fun t ↦ maynardTrialFactor A T (((d : ℝ) + 1) * t)) volume a b := fun a b ↦
    IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const
      ((measurable_maynardTrialFactor A T).comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable (ae_of_all _ fun t ↦ by
          dsimp only; rw [Real.norm_of_nonneg (maynardTrialFactor_nonneg hA.le T _)]
          exact maynardTrialFactor_le_one hA.le T _)
  set Rset : Set (Fin d → ℝ) :=
    Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (T / ((d : ℝ) + 1))) ∩
      {v | ∑ i : Fin d, v i ≤ 1 - T / ((d : ℝ) + 1)}
  have hR_meas : MeasurableSet Rset := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).inter <|
    measurableSet_le (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
  have hR_sub : Rset ⊆ TauCeti.coordinateSimplex (Fin d) := fun v hv ↦ by
    have hv2 : ∑ i : Fin d, v i ≤ 1 - T / ((d : ℝ) + 1) := hv.2
    exact (TauCeti.mem_coordinateSimplex _ _).2
      ⟨fun i ↦ (hv.1 i trivial).1, by linarith [div_nonneg hT hkpos.le]⟩
  have hinner_eq : ∀ v ∈ Rset,
      (∫ t in (0 : ℝ)..(1 - ∑ i, v i), maynardTrialFn (d + 1) A T (j.insertNth t v)) ^ 2 =
        (((d : ℝ) + 1) ^ 2)⁻¹ * (∏ i : Fin d, (1 / (1 + A * (((d : ℝ) + 1) * v i))) ^ 2) := by
    intro v hv; have hv2 : ∑ i : Fin d, v i ≤ 1 - T / ((d : ℝ) + 1) := hv.2
    simp_rw [hsplit_fn v]; rw [intervalIntegral.integral_mul_const]
    have htail : ∫ t in (T / ((d : ℝ) + 1))..(1 - ∑ i, v i),
        maynardTrialFactor A T (((d : ℝ) + 1) * t) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        rw [maynardTrialFactor_def]
        exact ite_eq_right_iff.mpr fun hmem ↦ by linarith [(div_lt_iff₀' hkpos).mp ht.1, hmem.2]
    have hcongr : Set.EqOn (fun t ↦ maynardTrialFactor A T (((d : ℝ) + 1) * t))
        (fun t ↦ 1 / (1 + A * (((d : ℝ) + 1) * t))) (Set.uIcc 0 (T / ((d : ℝ) + 1))) :=
          fun t ht ↦ by
      rw [Set.uIcc_of_le (div_nonneg hT hkpos.le)] at ht; dsimp only
      rw [maynardTrialFactor_def, ite_eq_left_iff.mpr fun h ↦
        absurd ⟨mul_nonneg hkpos.le ht.1, (le_div_iff₀' hkpos).mp ht.2⟩ h]
    have hinner_val : ∫ t in (0 : ℝ)..(1 - ∑ i, v i),
        maynardTrialFactor A T (((d : ℝ) + 1) * t) = ((d : ℝ) + 1)⁻¹ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_g _ _) (hint_g _ _), htail,
        add_zero, intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_comp_mul_left (f := fun x ↦ 1 / (1 + A * x)) hkpos.ne',
        mul_zero, mul_div_cancel₀ T hkpos.ne', smul_eq_mul,
        intervalIntegral_inv_one_add_mul hA, mul_one]
    rw [hinner_val, mul_pow, inv_pow, ← Finset.prod_pow]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ congrArg (· ^ 2) ?_
    rw [maynardTrialFactor_def, ite_eq_left_iff.mpr fun h ↦
      absurd ⟨mul_nonneg hkpos.le (hv.1 i trivial).1,
        (le_div_iff₀' hkpos).mp (hv.1 i trivial).2⟩ h]
  have hJ_int : IntegrableOn
      (fun v ↦ (∫ t in (0 : ℝ)..(1 - ∑ i, v i), maynardTrialFn (d + 1) A T (j.insertNth t v)) ^ 2)
      (TauCeti.coordinateSimplex (Fin d)) := by
    have hmeas_inner : Measurable (fun v : Fin d → ℝ ↦
        ∫ t in (0 : ℝ)..(1 - ∑ i, v i), maynardTrialFn (d + 1) A T (j.insertNth t v)) := by
      simp_rw [hsplit_fn, intervalIntegral.integral_mul_const]
      exact ((intervalIntegral.continuous_primitive hint_g 0).measurable.comp
        (measurable_const.sub (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))).mul
        (Finset.measurable_prod _ fun i _ ↦
          (measurable_maynardTrialFactor A T).comp (measurable_const.mul (measurable_pi_apply i)))
    have hvol_ne : volume (TauCeti.coordinateSimplex (Fin d)) ≠ ⊤ := by
      rw [volume_coordinateSimplex_fin]; exact ENNReal.ofReal_lt_top.ne
    refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const (hs := hvol_ne))
      (hmeas_inner.pow_const 2).aestronglyMeasurable ?_
    rw [ae_restrict_iff' (TauCeti.isClosed_coordinateSimplex (Fin d)).measurableSet]
    filter_upwards with v hv
    rw [TauCeti.mem_coordinateSimplex] at hv
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hS_nn : 0 ≤ 1 - ∑ i, v i := sub_nonneg.mpr hv.2
    have hS_le : 1 - ∑ i, v i ≤ 1 := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hv.1 i]
    have hval_nn := intervalIntegral.integral_nonneg (μ := volume) hS_nn fun t _ ↦
      maynardTrialFn_nonneg (d + 1) hA.le T (j.insertNth t v)
    have hval_le : ∫ t in (0 : ℝ)..(1 - ∑ i, v i),
        maynardTrialFn (d + 1) A T (j.insertNth t v) ≤ 1 := by
      simp_rw [hsplit_fn]; rw [intervalIntegral.integral_mul_const]
      have h1 : ∫ t in (0 : ℝ)..(1 - ∑ i, v i), maynardTrialFactor A T (((d : ℝ) + 1) * t) ≤ 1 :=
        (intervalIntegral.integral_mono_on hS_nn (hint_g _ _) intervalIntegrable_const
          fun t _ ↦ maynardTrialFactor_le_one hA.le T _).trans (by simpa using hS_le)
      have h2 := Finset.prod_le_one₀ (s := Finset.univ)
        (fun i _ ↦ maynardTrialFactor_nonneg hA.le T (((d : ℝ) + 1) * v i))
        (fun i _ ↦ maynardTrialFactor_le_one hA.le T (((d : ℝ) + 1) * v i))
      have h2_nn : 0 ≤ ∏ i : Fin d, maynardTrialFactor A T (((d : ℝ) + 1) * v i) :=
        Finset.prod_nonneg fun _ _ ↦ maynardTrialFactor_nonneg hA.le T _
      nlinarith
    nlinarith
  have hstep1 : ∫ v in Rset, (((d : ℝ) + 1) ^ 2)⁻¹ *
      (∏ i : Fin d, (1 / (1 + A * (((d : ℝ) + 1) * v i))) ^ 2) ≤
      maynardIntegralJ j (maynardTrialFn (d + 1) A T) := by
    rw [maynardIntegralJ_def]
    exact (setIntegral_congr_fun hR_meas fun v hv ↦ (hinner_eq v hv).symm).le.trans
      (setIntegral_mono_set hJ_int (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall hR_sub))
  set Q : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) T)
  set Good : Set (Fin d → ℝ) := Q ∩ {u | ∑ i : Fin d, u i ≤ (d + 1 : ℝ) - T}
  set Bad : Set (Fin d → ℝ) := Q ∩ {u | η < ∑ i : Fin d, (u i - μ)}
  have hsmul_set : ((d : ℝ) + 1) • Rset = Good := by
    ext u; simp only [Set.mem_smul_set, Rset, Good, Q, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, true_implies, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      refine ⟨fun i ↦ ⟨mul_nonneg hkpos.le (hv1 i).1, (le_div_iff₀' hkpos).mp (hv1 i).2⟩, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hv2 hkpos.le).trans_eq (by field_simp [hkpos.ne'])
    · rintro ⟨hu1, hu2⟩
      refine ⟨((d : ℝ) + 1)⁻¹ • u, ⟨fun i ↦ ?_, ?_⟩,
        by ext i; simp [mul_inv_cancel_left₀ hkpos.ne']⟩
      · simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
        exact ⟨mul_nonneg (inv_nonneg.mpr hkpos.le) (hu1 i).1,
          mul_le_mul_of_nonneg_left (hu1 i).2 (inv_nonneg.mpr hkpos.le)⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [inv_mul_le_iff₀ hkpos]; exact hu2.trans_eq (by field_simp [hkpos.ne'])
  have hscale : ∫ v in Rset, ∏ i : Fin d, (1 / (1 + A * (((d : ℝ) + 1) * v i))) ^ 2 =
      (((d : ℝ) + 1) ^ d)⁻¹ * ∫ u in Good, ∏ i : Fin d, (1 / (1 + A * u i)) ^ 2 := by
    have h := Measure.setIntegral_comp_smul_of_pos (μ := volume)
      (f := fun u : Fin d → ℝ ↦ ∏ i : Fin d, (1 / (1 + A * u i)) ^ 2) Rset hkpos
    rw [Module.finrank_fin_fun, hsmul_set, smul_eq_mul] at h; exact h
  have hQ_union : Q = Good ∪ Bad := by
    ext u; simp only [Good, Bad, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hu ↦ if hsum : ∑ i : Fin d, u i ≤ (d + 1 : ℝ) - T then Or.inl ⟨hu, hsum⟩
      else Or.inr ⟨hu, by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; dsimp [η]; linarith⟩, fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint Good Bad := Set.disjoint_left.mpr fun u h1 h2 ↦ by
    have h1' : ∑ i : Fin d, u i ≤ (d + 1 : ℝ) - T := h1.2
    have h2' : η < ∑ i : Fin d, (u i - μ) := h2.2
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2'; dsimp [η] at h2'; linarith
  have hw_int : IntegrableOn (fun u : Fin d → ℝ ↦ ∏ i : Fin d, (1 / (1 + A * u i)) ^ 2) Q :=
    ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      (continuousOn_finsetProd _ fun i _ ↦ (continuousOn_sq_inv_one_add_mul hA hT).comp
        (continuous_apply i).continuousOn fun u hu ↦ by rw [Set.uIcc_of_le hT]; exact hu i trivial)
  have hsplit_Q : (∫ u in Good, ∏ i : Fin d, (1 / (1 + A * u i)) ^ 2) +
      (∫ u in Bad, ∏ i : Fin d, (1 / (1 + A * u i)) ^ 2) = γ ^ d := by
    have hBad_meas : MeasurableSet Bad := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).inter <|
      measurableSet_lt measurable_const <|
        Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).sub measurable_const
    have hunion := (setIntegral_union
      (f := fun u : Fin d → ℝ ↦ ∏ i : Fin d, (1 / (1 + A * u i)) ^ 2) hdisj hBad_meas
      (hw_int.mono_set Set.inter_subset_left) (hw_int.mono_set Set.inter_subset_left)).symm
    rw [← hQ_union] at hunion
    exact hunion.trans <| by
      rw [setIntegral_pi_Icc_prod (m := d) hT (fun (_ : Fin d) t ↦ (1 / (1 + A * t)) ^ 2),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        intervalIntegral_sq_inv_one_add_mul hA]
  have hGood_ge : γ ^ d * (1 - (d : ℝ) * (T / (A ^ 2 * γ)) / η ^ 2) ≤
      ∫ u in Good, ∏ i : Fin d, (1 / (1 + A * u i)) ^ 2 := by
    have hcheb := chebyshev_tail_bound (d := d) hA hη
    have hdist : γ ^ d * (1 - (d : ℝ) * (T / (A ^ 2 * γ)) / η ^ 2) =
        γ ^ d - γ ^ d * ((d : ℝ) * (T / (A ^ 2 * γ)) / η ^ 2) := by ring
    linarith
  refine (le_trans ?_ hstep1)
  rw [integral_const_mul, hscale, ← mul_assoc,
    show (((d : ℝ) + 1) ^ 2)⁻¹ * (((d : ℝ) + 1) ^ d)⁻¹ = (((d : ℝ) + 1) ^ (d + 2))⁻¹ by
      rw [← mul_inv, pow_add, mul_comm],
    show γ ^ d / ((d : ℝ) + 1) ^ (d + 2) * (1 - (d : ℝ) * (T / (A ^ 2 * γ)) / η ^ 2) =
      (((d : ℝ) + 1) ^ (d + 2))⁻¹ * (γ ^ d * (1 - (d : ℝ) * (T / (A ^ 2 * γ)) / η ^ 2)) by ring]
  exact mul_le_mul_of_nonneg_left hGood_ge (inv_nonneg.mpr (pow_nonneg hkpos.le _))

/-- **Maynard's quantitative Chebyshev variational lower bound** (Maynard 2015, Prop. 4.3). -/
theorem maynardRatio_maynardTrialFn_ge {d : ℕ} (hd : 1 ≤ d) {A : ℝ} (hA : 0 < A)
    (hη : 0 < (d + 1 : ℝ) - (Real.exp A - 1) / A -
      (d : ℝ) * ((A - 1 + Real.exp (-A)) / (A * (1 - Real.exp (-A))))) :
    let T : ℝ := (Real.exp A - 1) / A
    let γ : ℝ := (1 - Real.exp (-A)) / A
    let μ : ℝ := (A - 1 + Real.exp (-A)) / (A * (1 - Real.exp (-A)))
    0 < maynardIntegralI (d + 1) (maynardTrialFn (d + 1) A T) ∧
      (A / (1 - Real.exp (-A))) *
        (1 - (d : ℝ) * (T / (A ^ 2 * γ)) / ((d + 1 : ℝ) - T - (d : ℝ) * μ) ^ 2) ≤
        maynardRatio (maynardTrialFn (d + 1) A T) := by
  intro T γ μ
  have hI_pos := maynardIntegralI_maynardTrialFn_pos (k := d + 1) (by omega) hA
    (div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hA)) hA)
  refine ⟨hI_pos, ?_⟩
  set err : ℝ := (d : ℝ) * (T / (A ^ 2 * γ)) / ((d + 1 : ℝ) - T - (d : ℝ) * μ) ^ 2
  have h1e : 0 < 1 - Real.exp (-A) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hA)]
  have hγ_pos : 0 < γ := div_pos h1e hA
  by_cases hfactor : 0 ≤ 1 - err
  · have hsum_J : γ ^ d / ((d + 1 : ℝ) ^ (d + 1)) * (1 - err) ≤
        ∑ j : Fin (d + 1), maynardIntegralJ j (maynardTrialFn (d + 1) A T) := by
      have hsum : ((d + 1 : ℕ) : ℝ) * (γ ^ d / ((d + 1 : ℝ) ^ (d + 2)) * (1 - err)) ≤
          ∑ j : Fin (d + 1), maynardIntegralJ j (maynardTrialFn (d + 1) A T) := by
        simpa [T, γ, μ, err] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
          maynardIntegralJ_maynardTrialFn_ge hd j hA hη
      have hk_ne : (d + 1 : ℝ) ≠ 0 := by positivity
      refine le_trans (le_of_eq ?_) hsum
      push_cast; rw [show d + 2 = (d + 1) + 1 by omega, pow_succ]; field_simp [hk_ne]; ring
    have hI_le : maynardIntegralI (d + 1) (maynardTrialFn (d + 1) A T) ≤
        (γ / (d + 1 : ℝ)) ^ (d + 1) := by
      simpa [T, γ] using maynardIntegralI_maynardTrialFn_le (k := d + 1) (by omega) hA
    have hnum_nn : 0 ≤ γ ^ d / (d + 1 : ℝ) ^ (d + 1) * (1 - err) :=
      mul_nonneg (div_nonneg (pow_nonneg hγ_pos.le d) (pow_nonneg (by positivity) _)) hfactor
    rw [maynardRatio_def]
    refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_left hnum_nn hI_pos hI_le).trans
      (div_le_div_of_nonneg_right hsum_J hI_pos.le))
    have hk_ne : (d + 1 : ℝ) ≠ 0 := by positivity
    rw [show A / (1 - Real.exp (-A)) = γ⁻¹ by dsimp [γ]; rw [inv_div], div_pow γ (d + 1 : ℝ),
      pow_succ γ d]; field_simp [hk_ne, hγ_pos.ne']
  · push Not at hfactor
    exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hA.le h1e.le) (by linarith)).trans
      (maynardRatio_nonneg _)

private lemma log_le_div_four {L : ℝ} (hL : 12 ≤ L) : Real.log L ≤ L / 4 := by
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ L / 4 by linarith) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, div_one, zero_add, pow_one, Nat.cast_mul] at hsum; nlinarith

private lemma maynard_log_basic_bounds {d : ℕ} (hd : 200000 ≤ d) :
    let k : ℝ := (d : ℝ) + 1
    let L : ℝ := Real.log k
    let A : ℝ := L - 2 * Real.log L
    let T : ℝ := (Real.exp A - 1) / A
    let γ : ℝ := (1 - Real.exp (-A)) / A
    let μ : ℝ := (A - 1 + Real.exp (-A)) / (A * (1 - Real.exp (-A)))
    12 ≤ L ∧ L / 2 ≤ A ∧ A ≤ L ∧ 1 / 2 ≤ 1 - Real.exp (-A) ∧
      T ≤ 2 * k / L ^ 3 ∧ 3 * k / (4 * L) ≤ k - T - (d : ℝ) * μ ∧ L / 4 ≤ A ^ 2 * γ := by
  intro k L A T γ μ
  have hk_ge : (200001 : ℝ) ≤ k := by
    have hdR : (200000 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [k]; linarith
  have hk_pos : 0 < k := by linarith
  have hexp12 : Real.exp 12 < 200001 := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have he : Real.exp 1 < (272 / 100 : ℝ) :=
      Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 272 / 100)
    exact (pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  have hL_ge : 12 ≤ L := by
    simpa [L, k] using Real.log_le_log (Real.exp_pos 12) (le_trans hexp12.le hk_ge)
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlogL_le : Real.log L ≤ L / 4 := log_le_div_four hL_ge
  have hA_ge : L / 2 ≤ A := by dsimp [A]; linarith
  have hA_pos : 0 < A := by linarith
  have hA_leL : A ≤ L := by dsimp [A]; linarith
  have hexpA_eq : Real.exp A = k / L ^ 2 := by
    dsimp [A]; rw [Real.exp_sub, Real.exp_log hk_pos,
      show 2 * Real.log L = ((2 : ℕ) : ℝ) * Real.log L by norm_num,
      Real.exp_nat_mul, Real.exp_log hL_pos]
  have hexpA_ge : 5 * (A + 1) ≤ Real.exp A := by
    have hsum := Real.sum_le_exp_of_nonneg hA_pos.le 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, div_one, zero_add, pow_one, Nat.cast_mul] at hsum; nlinarith
  have hexpNegA_le : Real.exp (-A) ≤ 1 / (5 * (A + 1)) := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) hexpA_ge
  have hA1_expNeg : (A + 1) * Real.exp (-A) ≤ 1 / 5 :=
    (mul_le_mul_of_nonneg_left hexpNegA_le (by linarith)).trans_eq
      (by field_simp [show A + 1 ≠ 0 by linarith])
  have h1e_ge : 1 / 2 ≤ 1 - Real.exp (-A) := by
    have hle : 1 / (5 * (A + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have h1e_pos : 0 < 1 - Real.exp (-A) := by linarith
  have hT_le : T ≤ 2 * k / L ^ 3 := calc
    T = (Real.exp A - 1) / A := rfl
    _ ≤ (k / L ^ 2) / (L / 2) :=
      div_le_div₀ (by positivity) (by linarith [hexpA_eq]) (by positivity) hA_ge
    _ = 2 * k / L ^ 3 := by field_simp [hL_pos.ne']
  have hT_le_small : T ≤ k / (50 * L) := hT_le.trans <| by
    rw [div_le_div_iff₀ (pow_pos hL_pos 3) (by positivity)]
    have hL2 : 144 ≤ L ^ 2 := by nlinarith
    have hL3 : 100 * L ≤ L ^ 3 := by nlinarith
    nlinarith
  have h1_sub_mu : 4 / (5 * L) ≤ 1 - μ := by
    rw [show 1 - μ = (1 - (A + 1) * Real.exp (-A)) / (A * (1 - Real.exp (-A))) by
      dsimp [μ]; field_simp [hA_pos.ne', h1e_pos.ne']; ring,
      show 4 / (5 * L) = (4 / 5) / L by ring]
    exact div_le_div₀ (by linarith) (by linarith) (mul_pos hA_pos h1e_pos)
      (by nlinarith [Real.exp_pos (-A)])
  have hmu_pos : 0 < μ := div_pos (by linarith [Real.add_one_le_exp (-A), Real.exp_pos (-A)])
    (mul_pos hA_pos h1e_pos)
  have hη_ge : 3 * k / (4 * L) ≤ k - T - (d : ℝ) * μ := by
    have h1 : 4 * k / (5 * L) ≤ k * (1 - μ) :=
      (mul_le_mul_of_nonneg_left h1_sub_mu hk_pos.le).trans_eq' (by ring)
    have hdiff : 4 * k / (5 * L) - k / (50 * L) - 3 * k / (4 * L) = 3 * k / (100 * L) := by
      field_simp [hL_pos.ne']; ring
    have hη_eq : k - T - (d : ℝ) * μ = k * (1 - μ) + μ - T := by dsimp [k]; ring
    have hpos3 : (0 : ℝ) ≤ 3 * k / (100 * L) := by positivity
    linarith
  have hA2γ_ge : L / 4 ≤ A ^ 2 * γ := by
    rw [show A ^ 2 * γ = A * (1 - Real.exp (-A)) by dsimp [γ]; field_simp [hA_pos.ne']]
    nlinarith
  exact ⟨hL_ge, hA_ge, hA_leL, h1e_ge, hT_le, hη_ge, hA2γ_ge⟩

private lemma maynard_log_bound_algebra {d : ℕ} (hd : 200000 ≤ d) :
    let L : ℝ := Real.log (d + 1 : ℝ)
    let A : ℝ := L - 2 * Real.log L
    let T : ℝ := (Real.exp A - 1) / A
    let γ : ℝ := (1 - Real.exp (-A)) / A
    let μ : ℝ := (A - 1 + Real.exp (-A)) / (A * (1 - Real.exp (-A)))
    0 < A ∧ 0 < (d + 1 : ℝ) - T - (d : ℝ) * μ ∧
      L - 2 * Real.log L - 2 ≤
        (A / (1 - Real.exp (-A))) *
          (1 - (d : ℝ) * (T / (A ^ 2 * γ)) / ((d + 1 : ℝ) - T - (d : ℝ) * μ) ^ 2) := by
  intro L A T γ μ; set k : ℝ := (d : ℝ) + 1
  obtain ⟨hL_ge, hA_ge, hA_leL, h1e_ge, hT_le, hη_ge, hA2γ_ge⟩ := maynard_log_basic_bounds hd
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hL_pos : 0 < L := by linarith
  have hA_pos : 0 < A := by linarith
  have h1e_pos : 0 < 1 - Real.exp (-A) := by linarith
  set η : ℝ := k - T - (d : ℝ) * μ
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη_ge
  refine ⟨hA_pos, hη_pos, ?_⟩
  have hT_nn : 0 ≤ T := div_nonneg (sub_nonneg.mpr (Real.one_le_exp hA_pos.le)) hA_pos.le
  have hT_div_nn : 0 ≤ T / (A ^ 2 * γ) :=
    div_nonneg hT_nn (mul_nonneg (sq_nonneg A) (div_nonneg h1e_pos.le hA_pos.le))
  have hnum_err : (d : ℝ) * (T / (A ^ 2 * γ)) ≤ 8 * k ^ 2 / L ^ 4 := by
    have hT_div_le : T / (A ^ 2 * γ) ≤ 8 * k / L ^ 4 := calc
      T / (A ^ 2 * γ) ≤ (2 * k / L ^ 3) / (L / 4) :=
        div_le_div₀ (by positivity) hT_le (by positivity) hA2γ_ge
      _ = 8 * k / L ^ 4 := by field_simp [hL_pos.ne']; ring
    exact (mul_le_mul (by dsimp [k]; linarith) hT_div_le hT_div_nn hk_pos.le).trans_eq (by ring)
  set err : ℝ := (d : ℝ) * (T / (A ^ 2 * γ)) / η ^ 2
  have herr_le : err ≤ 128 / (9 * L ^ 2) := calc
    err ≤ (8 * k ^ 2 / L ^ 4) / (3 * k / (4 * L)) ^ 2 :=
      div_le_div₀ (by positivity) hnum_err (by positivity)
        (pow_le_pow_left₀ (by positivity) hη_ge 2)
    _ = 128 / (9 * L ^ 2) := by field_simp [hk_pos.ne', hL_pos.ne']; ring
  have herr_nn : 0 ≤ err := div_nonneg (mul_nonneg (Nat.cast_nonneg d) hT_div_nn) (sq_nonneg η)
  have hA_err_le : A * err ≤ 2 := calc
    A * err ≤ L * (128 / (9 * L ^ 2)) := mul_le_mul hA_leL herr_le herr_nn hL_pos.le
    _ = 128 / (9 * L) := by field_simp [hL_pos.ne']
    _ ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h1_sub_err_nn : 0 ≤ 1 - err := by
    linarith [(show 128 / (9 * L ^ 2) ≤ 1 by rw [div_le_one (by positivity)]; nlinarith)]
  have hA_div_ge : A ≤ A / (1 - Real.exp (-A)) :=
    (le_div_iff₀ h1e_pos).mpr (by nlinarith [Real.exp_pos (-A)])
  exact (show L - 2 * Real.log L - 2 ≤ A * (1 - err) by dsimp [A]; nlinarith).trans
    (mul_le_mul_of_nonneg_right hA_div_ge h1_sub_err_nn)

/-- **Maynard's Logarithmic Growth Theorem** (Maynard 2015, Prop. 4.3). -/
theorem exists_maynardRatio_ge_log_sub :
    ∃ k₀ : ℕ, ∀ d : ℕ, k₀ ≤ d →
      ∃ F : (Fin (d + 1) → ℝ) → ℝ,
        Measurable F ∧ (∀ u, 0 ≤ F u ∧ F u ≤ 1) ∧
        0 < maynardIntegralI (d + 1) F ∧
        Real.log (d + 1 : ℝ) - 2 * Real.log (Real.log (d + 1 : ℝ)) - 2 ≤ maynardRatio F := by
  refine ⟨200000, fun d hd ↦ ?_⟩
  obtain ⟨hA_pos, hη_pos, halg⟩ := maynard_log_bound_algebra hd
  let L := Real.log (d + 1 : ℝ); let A := L - 2 * Real.log L; let T := (Real.exp A - 1) / A
  obtain ⟨hI_pos, hratio⟩ := maynardRatio_maynardTrialFn_ge (d := d) (by omega) hA_pos hη_pos
  exact ⟨maynardTrialFn (d + 1) A T, measurable_maynardTrialFn (d + 1) A T,
    fun u ↦ ⟨maynardTrialFn_nonneg (d + 1) hA_pos.le T u,
      maynardTrialFn_le_one (d + 1) hA_pos.le T u⟩, hI_pos, halg.trans hratio⟩

/-- Unboundedness of the continuous Maynard variational ratio. -/
theorem exists_maynardRatio_gt (M : ℝ) :
    ∃ (d : ℕ) (F : (Fin (d + 1) → ℝ) → ℝ),
      Measurable F ∧ (∀ u, 0 ≤ F u ∧ F u ≤ 1) ∧
      0 < maynardIntegralI (d + 1) F ∧ M < maynardRatio F := by
  obtain ⟨k₀, hk₀⟩ := exists_maynardRatio_ge_log_sub
  set L₀ : ℝ := max 12 (2 * M + 6); set d : ℕ := max k₀ ⌈Real.exp L₀⌉₊
  obtain ⟨F, hF_meas, hF_bd, hI_pos, hratio⟩ := hk₀ d (le_max_left _ _)
  refine ⟨d, F, hF_meas, hF_bd, hI_pos, ?_⟩
  set L : ℝ := Real.log ((d : ℝ) + 1)
  have hL_ge_L₀ : L₀ ≤ L := by
    have h2 : (⌈Real.exp L₀⌉₊ : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_right k₀ _
    simpa [L] using Real.log_le_log (Real.exp_pos L₀) (by linarith [Nat.le_ceil (Real.exp L₀)])
  have hlogL_le := log_le_div_four (le_trans (le_max_left _ _) hL_ge_L₀)
  exact lt_of_lt_of_le (by linarith [le_trans (le_max_right _ _) hL_ge_L₀]) hratio

/-- Concrete barrier-beating witness: at $d = 200$ ($k = 201$) and $A = 3$, Maynard's trial
function strictly beats the constant-weight barrier $M = 2$. -/
theorem maynardRatio_maynardTrialFn_two_hundred_gt_two :
    0 < maynardIntegralI 201 (maynardTrialFn 201 3 ((Real.exp 3 - 1) / 3)) ∧
      2 < maynardRatio (maynardTrialFn 201 3 ((Real.exp 3 - 1) / 3)) := by
  have he3_eq : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he3_lo : (19 : ℝ) < Real.exp 3 := by
    rw [he3_eq]; exact lt_trans (by norm_num : (19 : ℝ) < (2.71 : ℝ) ^ 3)
      (pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num))
  have he3_hi : Real.exp 3 < 21 := by
    rw [he3_eq]; exact (pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num))
      (Real.exp_pos 1).le (by norm_num)).trans (by norm_num : (2.72 : ℝ) ^ 3 < 21)
  have hne3_hi : Real.exp (-3) < 1 / 19 := by
    rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) he3_lo
  set T := (Real.exp 3 - 1) / 3; set γ := (1 - Real.exp (-3)) / 3
  set μ := (3 - 1 + Real.exp (-3)) / (3 * (1 - Real.exp (-3)))
  have h1_sub_mu : 1 / 4 < 1 - μ := by
    rw [show 1 - μ = (1 - 4 * Real.exp (-3)) / (3 * (1 - Real.exp (-3))) by
      dsimp [μ]; field_simp [show 1 - Real.exp (-3) ≠ 0 by linarith]; ring,
      lt_div_iff₀ (by linarith)]; linarith
  set η : ℝ := (200 + 1 : ℝ) - T - (200 : ℝ) * μ
  have hT_hi : T < 20 / 3 := by dsimp [T]; linarith
  have hη_lo : 40 < η := by linarith [(show η = 1 + 200 * (1 - μ) - T by dsimp [η]; ring)]
  obtain ⟨hI_pos, hratio⟩ := maynardRatio_maynardTrialFn_ge (d := 200) (A := 3) (by omega)
    (by norm_num) (by simpa [η, T, μ] using (show 0 < η by linarith))
  refine ⟨hI_pos, lt_of_lt_of_le ?_ hratio⟩
  have hA2γ_lo : 2.8 < 3 ^ 2 * γ := by
    linarith [(show 3 ^ 2 * γ = 3 * (1 - Real.exp (-3)) by dsimp [γ]; ring)]
  have hT_div_hi : T / (3 ^ 2 * γ) < 2.5 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have herr_hi : (200 : ℝ) * (T / (3 ^ 2 * γ)) / η ^ 2 < 1 / 3 :=
    (div_lt_iff₀ (sq_pos_of_pos (by linarith))).mpr (by nlinarith)
  have h3_div : (3 : ℝ) < 3 / (1 - Real.exp (-3)) :=
    (lt_div_iff₀ (by linarith)).mpr (by linarith [Real.exp_pos (-3)])
  simpa [T, γ, μ, η] using (show (2 : ℝ) < (3 / (1 - Real.exp (-3))) *
    (1 - (200 : ℝ) * (T / (3 ^ 2 * γ)) / η ^ 2) by nlinarith)

end Pretentious
