module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Measure
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Subharmonic
public import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra
import PaperLib.Analysis.NonlinearPotentialPDE.HessianGardingCone
import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeDuality
import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianOperator
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smoothed Maximum and Global Strictly $k$-Subharmonic Defining Functions

This module provides two core geometric-analytic tools used throughout the potential theory and
Perron-envelope approximation of the $k$-Hessian equation on uniformly $(k - 1)$-convex domains:

1. **Quartic $C^2$ smoothed maximum `smax a x y`**: a symmetric, globally $C^2$ regularization of
   `max x y` with `max x y ≤ smax a x y ≤ max x y + (3 / 16) a`, exact outside `|x - y| ≥ a`, and
   preserving both `IsKAdmissibleMatrix k` and `IsStrictKAdmPV k` for $C^2$ inputs.
2. **Global strictly $k$-subharmonic defining function**: for every uniformly $(k - 1)$-convex
   domain $\Omega \subseteq \mathbb{R}^{n+1}$ (`1 ≤ k ≤ n + 1`), there exists a globally $C^2$
   function $\Psi : \mathbb{R}^{n+1} \to \mathbb{R}$ with $\Psi < 0$ on $\Omega$, $\Psi = 0$ on
   $\partial\Omega$, and strictly $k$-admissible Hessian $D^2\Psi(x) \in \Gamma_k$ on an open
   neighborhood of $\overline{\Omega}$.
-/

open scoped Matrix ComplexOrder
open Set Filter Topology Metric

namespace TauCeti.PDE

noncomputable section

public section

/-! ### 1. Matrix Helpers and Quartic $C^2$ Smoothed Maximum -/

section SmoothedMax

private def smaxPoly (s : ℝ) : ℝ := (s + 1) ^ 3 * (3 - s) / 16

private def smaxPolyDeriv (s : ℝ) : ℝ := (s + 1) ^ 2 * (2 - s) / 4

private def smaxPolyDeriv2 (s : ℝ) : ℝ := 3 * (1 - s ^ 2) / 4

private lemma smaxPoly_neg (s : ℝ) : smaxPoly (-s) = smaxPoly s - s := by
  simp only [smaxPoly]; ring

private lemma smaxPoly_neg_one : smaxPoly (-1) = 0 := by simp [smaxPoly]

private lemma smaxPoly_one : smaxPoly 1 = 1 := by norm_num [smaxPoly]

private lemma smaxPolyDeriv_neg_one : smaxPolyDeriv (-1) = 0 := by simp [smaxPolyDeriv]

private lemma smaxPolyDeriv_one : smaxPolyDeriv 1 = 1 := by norm_num [smaxPolyDeriv]

private lemma smaxPolyDeriv2_neg_one : smaxPolyDeriv2 (-1) = 0 := by norm_num [smaxPolyDeriv2]

private lemma smaxPolyDeriv2_one : smaxPolyDeriv2 1 = 0 := by norm_num [smaxPolyDeriv2]

private lemma hasDerivAt_smaxPoly (s : ℝ) : HasDerivAt smaxPoly (smaxPolyDeriv s) s := by
  have h1 : HasDerivAt (fun t : ℝ => (t + 1) ^ 3) (3 * (s + 1) ^ 2 * 1) s :=
    ((hasDerivAt_id s).add_const (1 : ℝ)).pow 3
  have h2 : HasDerivAt (fun t : ℝ => (3 : ℝ) - t) (0 - 1) s :=
    (hasDerivAt_const s (3 : ℝ)).sub (hasDerivAt_id s)
  have h3 := (h1.mul h2).div_const (16 : ℝ)
  exact (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    simp [smaxPoly])).congr_deriv (by simp only [smaxPolyDeriv]; ring)

private lemma hasDerivAt_smaxPolyDeriv (s : ℝ) :
    HasDerivAt smaxPolyDeriv (smaxPolyDeriv2 s) s := by
  have h1 : HasDerivAt (fun t : ℝ => (t + 1) ^ 2) (2 * (s + 1) ^ 1 * 1) s :=
    ((hasDerivAt_id s).add_const (1 : ℝ)).pow 2
  have h2 : HasDerivAt (fun t : ℝ => (2 : ℝ) - t) (0 - 1) s :=
    (hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id s)
  have h3 := (h1.mul h2).div_const (4 : ℝ)
  exact (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    simp [smaxPolyDeriv])).congr_deriv (by simp only [smaxPolyDeriv2]; ring)

private lemma smaxPolyDeriv_mem_Icc {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    0 ≤ smaxPolyDeriv s ∧ smaxPolyDeriv s ≤ 1 := by
  constructor
  · have : 0 ≤ 2 - s := by linarith
    simp only [smaxPolyDeriv]; positivity
  · have h : 1 - smaxPolyDeriv s = (1 - s) ^ 2 * (2 + s) / 4 := by
      simp only [smaxPolyDeriv]; ring
    have hnn : 0 ≤ (1 - s) ^ 2 * (2 + s) / 4 := by
      have : 0 ≤ 2 + s := by linarith
      positivity
    linarith

private lemma smaxPolyDeriv2_nonneg {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    0 ≤ smaxPolyDeriv2 s := by
  have h : 0 ≤ 1 - s ^ 2 := by nlinarith
  simp only [smaxPolyDeriv2]; positivity

private lemma smaxPoly_ge_max {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    max 0 s ≤ smaxPoly s := by
  have h0 : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → 0 ≤ smaxPoly t := fun t ht1 ht2 => by
    have ha : 0 ≤ t + 1 := by linarith
    have hb : 0 ≤ 3 - t := by linarith
    simp only [smaxPoly]; positivity
  refine max_le (h0 s hs1 hs2) ?_
  have hneg := h0 (-s) (by linarith) (by linarith)
  rw [smaxPoly_neg] at hneg
  linarith

private lemma smaxPoly_le_max_add {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    smaxPoly s ≤ max 0 s + 3 / 16 := by
  have hnonpos : ∀ t : ℝ, -1 ≤ t → t ≤ 0 → smaxPoly t ≤ 3 / 16 := fun t ht1 ht2 => by
    have hdiff : 3 / 16 - smaxPoly t = (-t) * (2 + 6 * (1 + t) - t ^ 3) / 16 := by
      simp only [smaxPoly]; ring
    have h1 : 0 ≤ -t := by linarith
    have h2 : 0 ≤ 1 + t := by linarith
    have h3 : 0 ≤ -(t ^ 3) := by nlinarith [sq_nonneg t]
    have h4 : 0 ≤ 2 + 6 * (1 + t) - t ^ 3 := by linarith
    have hnn : 0 ≤ (-t) * (2 + 6 * (1 + t) - t ^ 3) / 16 := by positivity
    linarith
  by_cases hs : s ≤ 0
  · rw [max_eq_left hs, zero_add]; exact hnonpos s hs1 hs
  · push Not at hs
    rw [max_eq_right hs.le]
    have hneg := hnonpos (-s) (by linarith) (by linarith)
    rw [smaxPoly_neg] at hneg
    linarith

/-- One-variable quartic $C^2$ regularization of `t ↦ max 0 t` with transition width `a > 0`. -/
def smaxTheta (a t : ℝ) : ℝ :=
  if t ≤ -a then 0 else if a ≤ t then t else a * smaxPoly (t / a)

/-- First derivative of `smaxTheta a`. -/
def smaxThetaDeriv (a t : ℝ) : ℝ :=
  if t ≤ -a then 0 else if a ≤ t then 1 else smaxPolyDeriv (t / a)

/-- Second derivative of `smaxTheta a`. -/
def smaxThetaDeriv2 (a t : ℝ) : ℝ :=
  if t ≤ -a then 0 else if a ≤ t then 0 else a⁻¹ * smaxPolyDeriv2 (t / a)

@[simp] theorem smaxTheta_of_le_neg {a t : ℝ} (h : t ≤ -a) : smaxTheta a t = 0 := by
  simp [smaxTheta, h]

@[simp] theorem smaxTheta_of_ge {a t : ℝ} (ha : 0 < a) (h : a ≤ t) : smaxTheta a t = t := by
  have hnot : ¬ t ≤ -a := by linarith
  simp [smaxTheta, hnot, h]

theorem smaxTheta_neg {a t : ℝ} (ha : 0 < a) : smaxTheta a (-t) = smaxTheta a t - t := by
  by_cases h1 : t ≤ -a
  · have h2 : a ≤ -t := by linarith
    rw [smaxTheta_of_le_neg h1, smaxTheta_of_ge ha h2]; ring
  · by_cases h2 : a ≤ t
    · have h3 : -t ≤ -a := by linarith
      rw [smaxTheta_of_ge ha h2, smaxTheta_of_le_neg h3]; ring
    · push Not at h1 h2
      have h1' : ¬ -t ≤ -a := by linarith
      have h2' : ¬ a ≤ -t := by linarith
      simp only [smaxTheta, not_le.mpr h1, not_le.mpr h2, h1', h2', ite_false]
      rw [neg_div, smaxPoly_neg, mul_sub, mul_div_cancel₀ _ ha.ne']

theorem max_le_smaxTheta {a t : ℝ} (ha : 0 < a) : max 0 t ≤ smaxTheta a t := by
  by_cases h1 : t ≤ -a
  · rw [smaxTheta_of_le_neg h1]; exact max_le le_rfl (by linarith)
  · by_cases h2 : a ≤ t
    · rw [smaxTheta_of_ge ha h2]; exact max_le (by linarith) le_rfl
    · push Not at h1 h2
      simp only [smaxTheta, not_le.mpr h1, not_le.mpr h2, ite_false]
      have hs1 : -1 ≤ t / a := (le_div_iff₀ ha).mpr (by linarith)
      have hs2 : t / a ≤ 1 := (div_le_iff₀ ha).mpr (by linarith)
      have hle := mul_le_mul_of_nonneg_left (smaxPoly_ge_max hs1 hs2) ha.le
      have hmax : a * max 0 (t / a) = max 0 t := by
        rw [mul_max_of_nonneg _ _ ha.le, mul_zero, mul_div_cancel₀ _ ha.ne']
      linarith

theorem smaxTheta_le_max_add {a t : ℝ} (ha : 0 < a) :
    smaxTheta a t ≤ max 0 t + 3 / 16 * a := by
  by_cases h1 : t ≤ -a
  · rw [smaxTheta_of_le_neg h1]
    have : 0 ≤ max 0 t := le_max_left _ _
    linarith
  · by_cases h2 : a ≤ t
    · rw [smaxTheta_of_ge ha h2]
      have : t ≤ max 0 t := le_max_right _ _
      linarith
    · push Not at h1 h2
      simp only [smaxTheta, not_le.mpr h1, not_le.mpr h2, ite_false]
      have hs1 : -1 ≤ t / a := (le_div_iff₀ ha).mpr (by linarith)
      have hs2 : t / a ≤ 1 := (div_le_iff₀ ha).mpr (by linarith)
      have hle := mul_le_mul_of_nonneg_left (smaxPoly_le_max_add hs1 hs2) ha.le
      have hmax : a * max 0 (t / a) = max 0 t := by
        rw [mul_max_of_nonneg _ _ ha.le, mul_zero, mul_div_cancel₀ _ ha.ne']
      linarith

theorem smaxThetaDeriv_mem_Icc {a t : ℝ} (ha : 0 < a) :
    0 ≤ smaxThetaDeriv a t ∧ smaxThetaDeriv a t ≤ 1 := by
  by_cases h1 : t ≤ -a
  · simp [smaxThetaDeriv, h1]
  · by_cases h2 : a ≤ t
    · simp [smaxThetaDeriv, h1, h2]
    · push Not at h1 h2
      simp only [smaxThetaDeriv, not_le.mpr h1, not_le.mpr h2, ite_false]
      exact smaxPolyDeriv_mem_Icc ((le_div_iff₀ ha).mpr (by linarith))
        ((div_le_iff₀ ha).mpr (by linarith))

theorem smaxThetaDeriv2_nonneg {a t : ℝ} (ha : 0 < a) : 0 ≤ smaxThetaDeriv2 a t := by
  by_cases h1 : t ≤ -a
  · simp [smaxThetaDeriv2, h1]
  · by_cases h2 : a ≤ t
    · simp [smaxThetaDeriv2, h1, h2]
    · push Not at h1 h2
      simp only [smaxThetaDeriv2, not_le.mpr h1, not_le.mpr h2, ite_false]
      exact mul_nonneg (inv_nonneg.mpr ha.le)
        (smaxPolyDeriv2_nonneg ((le_div_iff₀ ha).mpr (by linarith))
          ((div_le_iff₀ ha).mpr (by linarith)))

private lemma hasDerivAt_of_piecewise {a : ℝ} (ha : 0 < a)
    {f f' fL fM fR : ℝ → ℝ}
    (hf_eq : ∀ t, f t = if t ≤ -a then fL t else if a ≤ t then fR t else fM t)
    (hf'_eq : ∀ t, f' t = if t ≤ -a then deriv fL t else if a ≤ t then deriv fR t else deriv fM t)
    (hL : ∀ t, HasDerivAt fL (deriv fL t) t)
    (hM : ∀ t, HasDerivAt fM (deriv fM t) t)
    (hR : ∀ t, HasDerivAt fR (deriv fR t) t)
    (hvalL : fM (-a) = fL (-a)) (hvalR : fM a = fR a)
    (hderL : deriv fM (-a) = deriv fL (-a)) (hderR : deriv fM a = deriv fR a) :
    ∀ t, HasDerivAt f (f' t) t := by
  intro t
  rcases lt_trichotomy t (-a) with htL | hteqL | htgtL
  · have hev : f =ᶠ[𝓝 t] fL := by
      filter_upwards [Iio_mem_nhds htL] with s hs
      simp only [hf_eq s, (mem_Iio.mp hs).le, ite_true]
    simp only [hf'_eq t, htL.le, ite_true]
    exact (hL t).congr_of_eventuallyEq hev
  · rw [hteqL]
    have hleft : HasDerivWithinAt f (deriv fL (-a)) (Iic (-a)) (-a) :=
      (hL (-a)).hasDerivWithinAt.congr
        (fun s hs => by simp only [hf_eq s, mem_Iic.mp hs, ite_true])
        (by simp only [hf_eq (-a), le_rfl, ite_true])
    have hright : HasDerivWithinAt f (deriv fL (-a)) (Ici (-a)) (-a) := by
      have hev : f =ᶠ[𝓝[Ici (-a)] (-a)] fM := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : -a < a)),
          self_mem_nhdsWithin] with s hs1 hs2
        rw [hf_eq s]
        by_cases hle : s ≤ -a
        · have hs_eq : s = -a := le_antisymm hle (mem_Ici.mp hs2)
          rw [hs_eq]
          simp only [le_rfl, ite_true, hvalL]
        · simp only [hle, not_le.mpr (mem_Iio.mp hs1), ite_false]
      exact ((hM (-a)).hasDerivWithinAt.congr_of_eventuallyEq hev
        (by simp only [hf_eq (-a), le_rfl, ite_true, hvalL])).congr_deriv hderL
    have hun := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hun
    simp only [hf'_eq (-a), le_rfl, ite_true]
    exact hun
  · rcases lt_trichotomy t a with htM | hteqR | htR
    · have hev : f =ᶠ[𝓝 t] fM := by
        filter_upwards [Ioo_mem_nhds htgtL htM] with s hs
        simp only [hf_eq s, not_le.mpr (mem_Ioo.mp hs).1, not_le.mpr (mem_Ioo.mp hs).2, ite_false]
      simp only [hf'_eq t, not_le.mpr htgtL, not_le.mpr htM, ite_false]
      exact (hM t).congr_of_eventuallyEq hev
    · rw [hteqR]
      have hnotL : ¬ a ≤ -a := by linarith
      have hleft : HasDerivWithinAt f (deriv fR a) (Iic a) a := by
        have hev : f =ᶠ[𝓝[Iic a] a] fM := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : -a < a)),
            self_mem_nhdsWithin] with s hs1 hs2
          simp only [hf_eq s, not_le.mpr (mem_Ioi.mp hs1), ite_false]
          by_cases hge : a ≤ s
          · have hs_eq : s = a := le_antisymm (mem_Iic.mp hs2) hge
            rw [hs_eq]
            simp only [le_rfl, ite_true, hvalR]
          · simp only [hge, ite_false]
        exact ((hM a).hasDerivWithinAt.congr_of_eventuallyEq hev
          (by simp only [hf_eq a, hnotL, ite_false, le_rfl, ite_true, hvalR])).congr_deriv hderR
      have hright : HasDerivWithinAt f (deriv fR a) (Ici a) a := by
        have hev : f =ᶠ[𝓝[Ici a] a] fR := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hs_ge : a ≤ s := mem_Ici.mp hs
          have hns : ¬ s ≤ -a := by linarith
          simp only [hf_eq s, hns, ite_false, hs_ge, ite_true]
        exact (hR a).hasDerivWithinAt.congr_of_eventuallyEq hev
          (by simp only [hf_eq a, hnotL, ite_false, le_rfl, ite_true])
      have hun := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hun
      simp only [hf'_eq a, hnotL, ite_false, le_rfl, ite_true]
      exact hun
    · have hev : f =ᶠ[𝓝 t] fR := by
        filter_upwards [Ioi_mem_nhds htR] with s hs
        have hs_gt : a < s := mem_Ioi.mp hs
        have hns : ¬ s ≤ -a := by linarith
        simp only [hf_eq s, hns, ite_false, hs_gt.le, ite_true]
      have hnt : ¬ t ≤ -a := by linarith
      simp only [hf'_eq t, hnt, ite_false, htR.le, ite_true]
      exact (hR t).congr_of_eventuallyEq hev

theorem hasDerivAt_smaxTheta {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (smaxTheta a) (smaxThetaDeriv a t) t := by
  let fM : ℝ → ℝ := fun s => a * smaxPoly (s / a)
  have hfM : ∀ s, HasDerivAt fM (smaxPolyDeriv (s / a)) s := fun s => by
    have h1 := ((hasDerivAt_smaxPoly (s / a)).comp s ((hasDerivAt_id s).div_const a)).const_mul a
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp [fM])).congr_deriv (by field_simp [ha.ne'])
  refine hasDerivAt_of_piecewise ha (fL := fun _ => 0) (fM := fM) (fR := id)
    (fun s => rfl) (fun s => by
      simp only [smaxThetaDeriv, deriv_const, deriv_id, (hfM s).deriv])
    (fun s => by simpa using hasDerivAt_const s (0 : ℝ))
    (fun s => by rw [(hfM s).deriv]; exact hfM s)
    (fun s => by simpa using hasDerivAt_id s)
    (by simp [fM, neg_div, div_self ha.ne', smaxPoly_neg_one])
    (by simp [fM, div_self ha.ne', smaxPoly_one])
    (by simp [(hfM (-a)).deriv, neg_div, div_self ha.ne', smaxPolyDeriv_neg_one])
    (by simp [(hfM a).deriv, div_self ha.ne', smaxPolyDeriv_one]) t

theorem hasDerivAt_smaxThetaDeriv {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (smaxThetaDeriv a) (smaxThetaDeriv2 a t) t := by
  let fM : ℝ → ℝ := fun s => smaxPolyDeriv (s / a)
  have hfM : ∀ s, HasDerivAt fM (a⁻¹ * smaxPolyDeriv2 (s / a)) s := fun s => by
    have h1 := (hasDerivAt_smaxPolyDeriv (s / a)).comp s ((hasDerivAt_id s).div_const a)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp [fM])).congr_deriv (by field_simp [ha.ne'])
  refine hasDerivAt_of_piecewise ha (fL := fun _ => 0) (fM := fM) (fR := fun _ => 1)
    (fun s => rfl) (fun s => by
      simp only [smaxThetaDeriv2, deriv_const, (hfM s).deriv])
    (fun s => by simpa using hasDerivAt_const s (0 : ℝ))
    (fun s => by rw [(hfM s).deriv]; exact hfM s)
    (fun s => by simpa using hasDerivAt_const s (1 : ℝ))
    (by simp [fM, neg_div, div_self ha.ne', smaxPolyDeriv_neg_one])
    (by simp [fM, div_self ha.ne', smaxPolyDeriv_one])
    (by simp [(hfM (-a)).deriv, neg_div, div_self ha.ne', smaxPolyDeriv2_neg_one])
    (by simp [(hfM a).deriv, div_self ha.ne', smaxPolyDeriv2_one]) t

theorem continuous_smaxThetaDeriv2 {a : ℝ} (ha : 0 < a) : Continuous (smaxThetaDeriv2 a) := by
  have hM_cont : Continuous (fun s : ℝ => a⁻¹ * smaxPolyDeriv2 (s / a)) :=
    continuous_const.mul (by unfold smaxPolyDeriv2; fun_prop)
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t (-a) with htL | hteqL | htgtL
  · have hev : smaxThetaDeriv2 a =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds htL] with s hs
      simp [smaxThetaDeriv2, (mem_Iio.mp hs).le]
    exact continuousAt_const.congr hev.symm
  · rw [hteqL]
    have hleft : ContinuousWithinAt (smaxThetaDeriv2 a) (Iic (-a)) (-a) :=
      (continuousWithinAt_const (b := (0 : ℝ))).congr
        (fun s hs => by simp only [smaxThetaDeriv2, mem_Iic.mp hs, ite_true])
        (by simp only [smaxThetaDeriv2, le_rfl, ite_true])
    have hright : ContinuousWithinAt (smaxThetaDeriv2 a) (Ici (-a)) (-a) := by
      have hev : smaxThetaDeriv2 a =ᶠ[𝓝[Ici (-a)] (-a)] fun s => a⁻¹ * smaxPolyDeriv2 (s / a) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : -a < a)),
          self_mem_nhdsWithin] with s hs1 hs2
        simp only [smaxThetaDeriv2]
        by_cases hle : s ≤ -a
        · have hs_eq : s = -a := le_antisymm hle (mem_Ici.mp hs2)
          rw [hs_eq]
          simp only [le_rfl, ite_true, neg_div, div_self ha.ne', smaxPolyDeriv2_neg_one, mul_zero]
        · simp only [hle, not_le.mpr (mem_Iio.mp hs1), ite_false]
      exact hM_cont.continuousWithinAt.congr_of_eventuallyEq hev
        (by simp [smaxThetaDeriv2, neg_div, div_self ha.ne', smaxPolyDeriv2_neg_one])
    have hun := hleft.union hright
    rwa [Iic_union_Ici, continuousWithinAt_univ] at hun
  · rcases lt_trichotomy t a with htM | hteqR | htR
    · have hev : smaxThetaDeriv2 a =ᶠ[𝓝 t] fun s => a⁻¹ * smaxPolyDeriv2 (s / a) := by
        filter_upwards [Ioo_mem_nhds htgtL htM] with s hs
        simp [smaxThetaDeriv2, not_le.mpr (mem_Ioo.mp hs).1, not_le.mpr (mem_Ioo.mp hs).2]
      exact hM_cont.continuousAt.congr hev.symm
    · rw [hteqR]
      have hnotL : ¬ a ≤ -a := by linarith
      have hleft : ContinuousWithinAt (smaxThetaDeriv2 a) (Iic a) a := by
        have hev : smaxThetaDeriv2 a =ᶠ[𝓝[Iic a] a] fun s => a⁻¹ * smaxPolyDeriv2 (s / a) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : -a < a)),
            self_mem_nhdsWithin] with s hs1 hs2
          simp only [smaxThetaDeriv2, not_le.mpr (mem_Ioi.mp hs1), ite_false]
          by_cases hge : a ≤ s
          · have hs_eq : s = a := le_antisymm (mem_Iic.mp hs2) hge
            rw [hs_eq]
            simp only [le_rfl, ite_true, div_self ha.ne', smaxPolyDeriv2_one, mul_zero]
          · simp only [hge, ite_false]
        exact hM_cont.continuousWithinAt.congr_of_eventuallyEq hev
          (by simp [smaxThetaDeriv2, hnotL, div_self ha.ne', smaxPolyDeriv2_one])
      have hright : ContinuousWithinAt (smaxThetaDeriv2 a) (Ici a) a := by
        have hev : smaxThetaDeriv2 a =ᶠ[𝓝[Ici a] a] fun _ => 0 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hs_ge : a ≤ s := mem_Ici.mp hs
          have hns : ¬ s ≤ -a := by linarith
          simp only [smaxThetaDeriv2, hns, ite_false, hs_ge, ite_true]
        exact continuousWithinAt_const.congr_of_eventuallyEq hev
          (by simp only [smaxThetaDeriv2, hnotL, ite_false, le_rfl, ite_true])
      have hun := hleft.union hright
      rwa [Iic_union_Ici, continuousWithinAt_univ] at hun
    · have hev : smaxThetaDeriv2 a =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds htR] with s hs
        have hs_gt : a < s := mem_Ioi.mp hs
        have hns : ¬ s ≤ -a := by linarith
        simp only [smaxThetaDeriv2, hns, ite_false, hs_gt.le, ite_true]
      exact continuousAt_const.congr hev.symm

theorem contDiff_smaxTheta {a : ℝ} (ha : 0 < a) : ContDiff ℝ 2 (smaxTheta a) := by
  have h1 : ContDiff ℝ 1 (smaxThetaDeriv a) :=
    contDiff_one_iff_deriv.mpr ⟨fun t => (hasDerivAt_smaxThetaDeriv ha t).differentiableAt, by
      rw [show deriv (smaxThetaDeriv a) = smaxThetaDeriv2 a from
        funext fun t => (hasDerivAt_smaxThetaDeriv ha t).deriv]
      exact continuous_smaxThetaDeriv2 ha⟩
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_smaxTheta ha t).differentiableAt, by simp, ?_⟩
  rw [show deriv (smaxTheta a) = smaxThetaDeriv a from
    funext fun t => (hasDerivAt_smaxTheta ha t).deriv]
  exact h1

/-- Symmetric quartic $C^2$ smoothed maximum `smax a x y = y + smaxTheta a (x - y)` of width
`a > 0`. -/
def smax (a x y : ℝ) : ℝ := y + smaxTheta a (x - y)

theorem smax_comm {a : ℝ} (ha : 0 < a) (x y : ℝ) : smax a x y = smax a y x := by
  simp only [smax]
  have h := smaxTheta_neg ha (t := x - y)
  rw [show -(x - y) = y - x by ring] at h
  linarith

@[simp] theorem smax_eq_right {a x y : ℝ} (h : x - y ≤ -a) : smax a x y = y := by
  rw [smax, smaxTheta_of_le_neg h, add_zero]

@[simp] theorem smax_eq_left {a x y : ℝ} (ha : 0 < a) (h : a ≤ x - y) : smax a x y = x := by
  rw [smax, smaxTheta_of_ge ha h]; ring

theorem max_le_smax {a : ℝ} (ha : 0 < a) (x y : ℝ) : max x y ≤ smax a x y := by
  have h := max_le_smaxTheta ha (t := x - y)
  simp only [smax]
  have hmax : y + max 0 (x - y) = max x y := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_left (sub_nonpos.mpr hxy), max_eq_right hxy, add_zero]
    · rw [max_eq_right (sub_nonneg.mpr hyx), max_eq_left hyx]; ring
  linarith

theorem smax_le_max_add {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    smax a x y ≤ max x y + 3 / 16 * a := by
  have h := smaxTheta_le_max_add ha (t := x - y)
  simp only [smax]
  have hmax : y + max 0 (x - y) = max x y := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_left (sub_nonpos.mpr hxy), max_eq_right hxy, add_zero]
    · rw [max_eq_right (sub_nonneg.mpr hyx), max_eq_left hyx]; ring
  linarith

theorem contDiffOn_smax {N : ℕ} {D : Set (EuclideanSpace ℝ (Fin N))} {a : ℝ} (ha : 0 < a)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 2 u D) (hv : ContDiffOn ℝ 2 v D) :
    ContDiffOn ℝ 2 (fun x => smax a (u x) (v x)) D :=
  hv.add ((contDiff_smaxTheta ha).contDiffOn.comp (hu.sub hv) (mapsTo_univ _ _))

theorem contDiff_smax {N : ℕ} {a : ℝ} (ha : 0 < a) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 2 (fun x => smax a (u x) (v x)) :=
  hv.add ((contDiff_smaxTheta ha).comp (hu.sub hv))

end SmoothedMax

/-! ### 2. Hessian Chain Rule and Admissibility Preservation for `smax` -/

section HessianSmax

variable {N : ℕ}

theorem IsStrictKAdmPV.add_isKAdmissible {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : IsStrictKAdmPV k A)
    (hB : IsKAdmissibleMatrix k B) : IsStrictKAdmPV k (A + B) := by
  have hAB : IsKAdmissibleMatrix k (A + B) := hA.isKAdmissible.addPV hkN hB
  have hge := elemSymmMatrix_add_ge_of_isKAdmissible hk1 hkN hA.isKAdmissible hB
  have hApos : 0 < elemSymmMatrix k A := hA.2 k hk1 le_rfl
  have hBnn : 0 ≤ elemSymmMatrix k B := ((isKAdmissibleMatrix_iff k B).mp hB).2 k hk1 le_rfl
  exact isStrictKAdmissibleMatrix_of_pos hkN hAB (by linarith)

theorem posSemidef_vecMulVec (v : Fin N → ℝ) : (Matrix.vecMulVec v v).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun y => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have hval : dotProduct (star y) ((Matrix.vecMulVec v v).mulVec y) =
        (∑ i : Fin N, v i * y i) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hval]
    exact sq_nonneg _

theorem gradient_ofLp_eq_fderiv_single {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (i : Fin N) :
    (gradient u x).ofLp i = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  have h1 : inner ℝ (gradient u x) (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h1, EuclideanSpace.inner_single_right]
  simp

theorem hessianMatrix_comp_scalar {g : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin N))} (hDo : IsOpen D)
    (hg : ContDiff ℝ 2 g) (hu : ContDiffOn ℝ 2 u D)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D) :
    euclidHessian (fun y => g (u y)) x =
      deriv g (u x) • euclidHessian u x +
        deriv (deriv g) (u x) •
          Matrix.vecMulVec (gradient u x).ofLp (gradient u x).ofLp := by
  have hg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ ((1 : ℕ) + 1) g from hg)).2.2
  have hg_diff : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
    (hg.differentiable (by norm_num) t).hasDerivAt
  have hdg_diff : ∀ t, HasDerivAt (deriv g) (deriv (deriv g) t) t := fun t =>
    (hg1.differentiable one_ne_zero t).hasDerivAt
  have hnhds : D ∈ 𝓝 x := hDo.mem_nhds hx
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt hnhds
  have hu_diff_x : HasFDerivAt u (fderiv ℝ u x) x :=
    (hu_at.differentiableAt (by norm_num)).hasFDerivAt
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    euclidHessian_apply, gradient_ofLp_eq_fderiv_single]
  let ej : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j (1 : ℝ)
  let ei : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i (1 : ℝ)
  have hev : (fun y => fderiv ℝ (fun z => g (u z)) y ej) =ᶠ[𝓝 x]
      fun y => deriv g (u y) * fderiv ℝ u y ej := by
    filter_upwards [hnhds] with y hy
    have huy : HasFDerivAt u (fderiv ℝ u y) y :=
      ((hu.contDiffAt (hDo.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp : HasFDerivAt (fun z => g (u z)) (deriv g (u y) • fderiv ℝ u y) y :=
      (hg_diff (u y)).comp_hasFDerivAt y huy
    rw [hcomp.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hd1 : HasFDerivAt (fun y => deriv g (u y)) (deriv (deriv g) (u x) • fderiv ℝ u x) x :=
    (hdg_diff (u x)).comp_hasFDerivAt x hu_diff_x
  have hdu_c1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu_at.fderiv_right (m := 1) (by norm_num)
  have hd2 : HasFDerivAt (fun y => fderiv ℝ u y ej)
      (fderiv ℝ (fun y => fderiv ℝ u y ej) x) x :=
    (((ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp x
      (hdu_c1.differentiableAt one_ne_zero).hasFDerivAt).differentiableAt).hasFDerivAt
  have hprod : HasFDerivAt (fun y => deriv g (u y) * fderiv ℝ u y ej)
      (deriv g (u x) • fderiv ℝ (fun y => fderiv ℝ u y ej) x +
        fderiv ℝ u x ej • (deriv (deriv g) (u x) • fderiv ℝ u x)) x :=
    (hd1.mul hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  rw [hev.fderiv_eq, hprod.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem pv_hessian_sub {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin N))} (hDo : IsOpen D)
    (hu : ContDiffOn ℝ 2 u D) (hv : ContDiffOn ℝ 2 v D)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D) :
    euclidHessian (fun y => u y - v y) x = euclidHessian u x - euclidHessian v x := by
  have hneg : euclidHessian (fun y => (-1 : ℝ) * v y) x = (-1 : ℝ) • euclidHessian v x :=
    pv_hessian_const_mul hDo hv (-1) hx
  have hEq : (fun y => u y - v y) = fun y => u y + (-1 : ℝ) * v y := by ext y; ring
  rw [hEq, pv_hessian_add hDo hu (contDiffOn_const.mul hv) hx, hneg, neg_one_smul,
    sub_eq_add_neg]

theorem hessianMatrix_smax {a : ℝ} (ha : 0 < a) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin N))} (hDo : IsOpen D)
    (hu : ContDiffOn ℝ 2 u D) (hv : ContDiffOn ℝ 2 v D)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D) :
    euclidHessian (fun y => smax a (u y) (v y)) x =
      (1 - smaxThetaDeriv a (u x - v x)) • euclidHessian v x +
        smaxThetaDeriv a (u x - v x) • euclidHessian u x +
        smaxThetaDeriv2 a (u x - v x) •
          Matrix.vecMulVec (gradient (fun y => u y - v y) x).ofLp
            (gradient (fun y => u y - v y) x).ofLp := by
  have hθ_c2 : ContDiff ℝ 2 (smaxTheta a) := contDiff_smaxTheta ha
  have hd1 : deriv (smaxTheta a) = smaxThetaDeriv a :=
    funext fun t => (hasDerivAt_smaxTheta ha t).deriv
  have hd2 : deriv (smaxThetaDeriv a) = smaxThetaDeriv2 a :=
    funext fun t => (hasDerivAt_smaxThetaDeriv ha t).deriv
  have hcomp := hessianMatrix_comp_scalar hDo hθ_c2 (hu.sub hv) hx
  rw [hd1, hd2, pv_hessian_sub hDo hu hv hx] at hcomp
  have hθuv : ContDiffOn ℝ 2 (fun y => smaxTheta a (u y - v y)) D :=
    hθ_c2.contDiffOn.comp (hu.sub hv) (mapsTo_univ _ _)
  have hadd := pv_hessian_add hDo hv hθuv hx
  change euclidHessian (fun y => v y + smaxTheta a (u y - v y)) x = _
  rw [hadd, hcomp, smul_sub, sub_smul, one_smul]
  abel

theorem isKAdmissibleMatrix_hessianMatrix_smax {k : ℕ} (hkN : k ≤ N) {a : ℝ} (ha : 0 < a)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} {D : Set (EuclideanSpace ℝ (Fin N))} (hDo : IsOpen D)
    (hu : ContDiffOn ℝ 2 u D) (hv : ContDiffOn ℝ 2 v D)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D)
    (hu_adm : IsKAdmissibleMatrix k (euclidHessian u x))
    (hv_adm : IsKAdmissibleMatrix k (euclidHessian v x)) :
    IsKAdmissibleMatrix k (euclidHessian (fun y => smax a (u y) (v y)) x) := by
  rw [hessianMatrix_smax ha hDo hu hv hx]
  obtain ⟨h0, h1⟩ := smaxThetaDeriv_mem_Icc ha (t := u x - v x)
  have h2 := smaxThetaDeriv2_nonneg ha (t := u x - v x)
  have hterm1 : IsKAdmissibleMatrix k
      ((1 - smaxThetaDeriv a (u x - v x)) • euclidHessian v x) :=
    hv_adm.smulPV (by linarith)
  have hterm2 : IsKAdmissibleMatrix k (smaxThetaDeriv a (u x - v x) • euclidHessian u x) :=
    hu_adm.smulPV h0
  have hterm3 : IsKAdmissibleMatrix k (smaxThetaDeriv2 a (u x - v x) •
      Matrix.vecMulVec (gradient (fun y => u y - v y) x).ofLp
        (gradient (fun y => u y - v y) x).ofLp) :=
    Matrix.PosSemidef.isKAdmissibleMatrix ((posSemidef_vecMulVec _).smul h2)
  exact (hterm1.addPV hkN hterm2).addPV hkN hterm3

theorem isStrictKAdmissibleMatrix_hessianMatrix_smax {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {a : ℝ} (ha : 0 < a) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin N))} (hDo : IsOpen D)
    (hu : ContDiffOn ℝ 2 u D) (hv : ContDiffOn ℝ 2 v D)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ D)
    (hu_adm : IsStrictKAdmPV k (euclidHessian u x))
    (hv_adm : IsStrictKAdmPV k (euclidHessian v x)) :
    IsStrictKAdmPV k (euclidHessian (fun y => smax a (u y) (v y)) x) := by
  rw [hessianMatrix_smax ha hDo hu hv hx]
  set lam : ℝ := smaxThetaDeriv a (u x - v x)
  obtain ⟨h0, h1⟩ := smaxThetaDeriv_mem_Icc ha (t := u x - v x)
  have h2 := smaxThetaDeriv2_nonneg ha (t := u x - v x)
  have hcomb : IsStrictKAdmPV k ((1 - lam) • euclidHessian v x +
      lam • euclidHessian u x) := by
    by_cases hl0 : lam = 0
    · simpa [hl0] using hv_adm
    · by_cases hl1 : lam = 1
      · simpa [hl1] using hu_adm
      · have hpos1 : 0 < 1 - lam := sub_pos.mpr (lt_of_le_of_ne h1 hl1)
        have hpos2 : 0 < lam := lt_of_le_of_ne h0 (Ne.symm hl0)
        exact (hv_adm.smul hpos1).add hkN (hu_adm.smul hpos2)
  have hterm3 : IsKAdmissibleMatrix k (smaxThetaDeriv2 a (u x - v x) •
      Matrix.vecMulVec (gradient (fun y => u y - v y) x).ofLp
        (gradient (fun y => u y - v y) x).ofLp) :=
    Matrix.PosSemidef.isKAdmissibleMatrix ((posSemidef_vecMulVec _).smul h2)
  exact hcomb.add_isKAdmissible hk1 hkN hterm3

end HessianSmax

/-! ### 3. Global Strictly $k$-Subharmonic Defining Function -/

section StrictDefiningFunction

variable {n : ℕ}

private theorem exists_orth_mulVec_e0 {v : Fin (n + 1) → ℝ} (hv : v ⬝ᵥ v = 1) :
    ∃ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Qᵀ * Q = 1 ∧ ∀ i : Fin (n + 1), Q i 0 = v i := by
  let e0 : Fin (n + 1) → ℝ := Pi.single (0 : Fin (n + 1)) (1 : ℝ)
  have he0_dot : e0 ⬝ᵥ e0 = 1 := by
    simp only [e0, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  by_cases hve : v = e0
  · refine ⟨1, by simp, fun i => ?_⟩
    rw [hve]
    simp [e0, Matrix.one_apply, Pi.single_apply]
  · let w : Fin (n + 1) → ℝ := v - e0
    set c : ℝ := w ⬝ᵥ w
    have hc_pos : 0 < c := by
      have hne : ∃ i, w i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hve (funext fun i => sub_eq_zero.mp (hall i))
      obtain ⟨i₀, hi₀⟩ := hne
      have hsum : 0 < ∑ i : Fin (n + 1), w i * w i :=
        Finset.sum_pos' (fun i _ => mul_self_nonneg (w i))
          ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
      exact hsum
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := 1 - (2 / c) • Matrix.vecMulVec w w
    have hQ_sym : Qᵀ = Q := by
      ext i j
      simp [Q, Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
    have hww : Matrix.vecMulVec w w * Matrix.vecMulVec w w = c • Matrix.vecMulVec w w := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
      calc ∑ m, w i * w m * (w m * w j)
          = (∑ m, w m * w m) * (w i * w j) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun m _ => by ring
        _ = c * (w i * w j) := rfl
    have hQ_orth : Qᵀ * Q = 1 := by
      rw [hQ_sym]
      simp only [Q, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hww,
        smul_smul]
      have hcoef : 2 / c * (2 / c * c) = 2 / c + 2 / c := by field_simp [hc_pos.ne']; ring
      rw [hcoef, add_smul]
      abel
    have hwe0 : c = -2 * w 0 := by
      have hv0 : v ⬝ᵥ e0 = v 0 := by
        simp only [e0, dotProduct, Pi.single_apply]
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ 0) h
      have hcalc : c = v ⬝ᵥ v - 2 * (v ⬝ᵥ e0) + e0 ⬝ᵥ e0 := by
        simp only [c, w, dotProduct, Pi.sub_apply]
        have h1 : ∑ i : Fin (n + 1), (v i - e0 i) * (v i - e0 i) =
            ∑ i, (v i * v i - 2 * (v i * e0 i) + e0 i * e0 i) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hcalc, hv, he0_dot, hv0]
      simp only [w, e0, Pi.sub_apply, Pi.single_eq_same]
      ring
    refine ⟨Q, hQ_orth, fun i => ?_⟩
    simp only [Q, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply]
    have hdiv : -(2 / c * (w i * w 0)) = w i := by
      rw [hwe0]
      have hw0_ne : w 0 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hwe0; linarith
      field_simp [hw0_ne]
    have hif : (if i = 0 then (1 : ℝ) else 0) = e0 i := by
      simp [e0, Pi.single_apply]
    rw [hif, sub_eq_add_neg, hdiv]
    simp [w]

private theorem elemSymmMatrix_proj_eq_subMat0 {ν : Fin (n + 1) → ℝ}
    {Q H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : Qᵀ * Q = 1) (hQ0 : ∀ i, Q i 0 = ν i)
    {j : ℕ} (hj : j ≤ n) :
    elemSymmMatrix j ((1 - Matrix.vecMulVec ν ν) * H * (1 - Matrix.vecMulVec ν ν)) =
      elemSymmMatrix j (subMat0 (Qᵀ * H * Q)) := by
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := 1 - Matrix.vecMulVec ν ν
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Qᵀ * H * Q
  have hQ' : Q * Qᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hQ
  have hQTν : ∀ r : Fin (n + 1), (Qᵀ *ᵥ ν) r = if r = 0 then 1 else 0 := fun r => by
    have h1 := congrFun (congrFun hQ r) 0
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, hQ0] using h1
  let P0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r s => if r = 0 then 0 else if r = s then 1 else 0
  have hQPQ : Qᵀ * P * Q = P0 := by
    ext r s
    have hvv : (Qᵀ * Matrix.vecMulVec ν ν * Q) r s = (Qᵀ *ᵥ ν) r * (Qᵀ *ᵥ ν) s := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
      calc ∑ k, (∑ m, Qᵀ r m * (ν m * ν k)) * Q k s
          = ∑ k, (∑ m, Qᵀ r m * ν m) * (ν k * Q k s) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun m _ => by ring
        _ = (∑ m, Qᵀ r m * ν m) * (∑ k, Qᵀ s k * ν k) := by
              rw [← Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun k _ => by simp [Matrix.transpose_apply, mul_comm]
    have h1 : Qᵀ * P * Q = 1 - Qᵀ * Matrix.vecMulVec ν ν * Q := by
      simp only [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQ]
    rw [h1, Matrix.sub_apply, hvv, hQTν r, hQTν s]
    by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> simp [P0, Matrix.one_apply, hr, hs, eq_comm]
  let M0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := P0 * B * P0
  have hM0_eq : Qᵀ * (P * H * P) * Q = M0 := by
    calc Qᵀ * (P * H * P) * Q
        = (Qᵀ * P * Q) * (Qᵀ * H * Q) * (Qᵀ * P * Q) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Q Qᵀ, hQ', Matrix.one_mul,
              ← Matrix.mul_assoc Q Qᵀ, hQ', Matrix.one_mul]
      _ = M0 := by rw [hQPQ]
  have hM0_apply : ∀ r s : Fin (n + 1),
      M0 r s = if r = 0 ∨ s = 0 then 0 else B r s := fun r s => by
    have hrow : ∀ r s, (P0 * B) r s = if r = 0 then 0 else B r s := fun r s => by
      simp only [Matrix.mul_apply, P0, Matrix.of_apply]
      by_cases hr : r = 0
      · simp [hr]
      · simp only [hr, ite_false]
        rw [Finset.sum_eq_single r]
        · simp
        · intro m _ hmr; simp [Ne.symm hmr]
        · intro h; exact absurd (Finset.mem_univ r) h
    simp only [M0, Matrix.mul_apply, hrow, P0, Matrix.of_apply]
    by_cases hs : s = 0
    · simp only [hs, or_true, ite_true]
      exact Finset.sum_eq_zero fun m _ => by
        by_cases hm : m = 0 <;> simp [hm]
    · by_cases hr : r = 0
      · simp [hr]
      · simp only [hr, hs, or_self, ite_false]
        rw [Finset.sum_eq_single s]
        · simp [hs]
        · intro m _ hms
          by_cases hm : m = 0 <;> simp [hm, hms]
        · intro h; exact absurd (Finset.mem_univ s) h
  rw [← elemSymmMatrix_conj_orth j hQ, hM0_eq]
  -- Compare characteristic polynomials `(t • 1 + M0).det = t * (t • 1 + subMat0 B).det`
  let p₁ : Polynomial ℝ :=
    ∑ r ∈ Finset.range (n + 2), Polynomial.C (elemSymmMatrix r M0) * Polynomial.X ^ (n + 1 - r)
  let p₂ : Polynomial ℝ :=
    ∑ r ∈ Finset.range (n + 1),
      Polynomial.C (elemSymmMatrix r (subMat0 B)) * Polynomial.X ^ (n + 1 - r)
  have heval : ∀ t : ℝ, p₁.eval t = p₂.eval t := fun t => by
    have hL : p₁.eval t = (t • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) + M0).det := by
      rw [← Polynomial.coe_evalRingHom]
      simp only [p₁, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X]
      exact (det_smul_one_add_eq_sum M0 t).symm
    have hR : p₂.eval t = t * (t • (1 : Matrix (Fin n) (Fin n) ℝ) + subMat0 B).det := by
      rw [det_smul_one_add_eq_sum (subMat0 B) t, Finset.mul_sum, ← Polynomial.coe_evalRingHom]
      simp only [p₂, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [show n + 1 - r = (n - r) + 1 by omega, pow_succ]; ring
    rw [hL, hR, Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, ite_true, mul_one, hM0_apply, true_or, ite_true, add_zero,
        Fin.succAbove_zero]
      congr 1
      congr 1
      ext a b
      simp [Matrix.one_apply, hM0_apply, Fin.succ_ne_zero]
    · intro k _ hk0
      simp [Matrix.add_apply, hM0_apply, hk0.symm]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hp_eq : p₁ = p₂ := Polynomial.funext heval
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff (n + 1 - j)) hp_eq
  have hc1 : p₁.coeff (n + 1 - j) = elemSymmMatrix j M0 := by
    change Polynomial.lcoeff ℝ (n + 1 - j) p₁ = _
    rw [map_sum, Finset.sum_eq_single j]
    · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro r hr hrj
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hrn : r ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hne : n + 1 - j ≠ n + 1 - r := by omega
      simp only [hne, ite_false, mul_zero]
    · intro hjnot; exact absurd (Finset.mem_range.mpr (by omega)) hjnot
  have hc2 : p₂.coeff (n + 1 - j) = elemSymmMatrix j (subMat0 B) := by
    change Polynomial.lcoeff ℝ (n + 1 - j) p₂ = _
    rw [map_sum, Finset.sum_eq_single j]
    · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro r hr hrj
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hne : n + 1 - j ≠ n + 1 - r := by omega
      simp only [hne, ite_false, mul_zero]
    · intro hjnot; exact absurd (Finset.mem_range.mpr (by omega)) hjnot
  linarith

private theorem exists_exp_defining_strictKAdmissible_at {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hρ : ContDiff ℝ 2 ρ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hg_ne : gradient ρ x ≠ 0)
    (hshape : ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 → 0 < elemSymmMatrix j (tangentialShapeOp ρ x)) :
    ∃ A : ℝ, 0 < A ∧
      IsStrictKAdmPV k
        (euclidHessian ρ x +
          A • Matrix.vecMulVec (gradient ρ x).ofLp (gradient ρ x).ofLp) := by
  set g : EuclideanSpace ℝ (Fin (n + 1)) := gradient ρ x
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  set ν : Fin (n + 1) → ℝ := (‖g‖⁻¹ • g).ofLp
  have hν_dot : ν ⬝ᵥ ν = 1 := by
    have hnorm : ‖‖g‖⁻¹ • g‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
    have hsq : ∑ i : Fin (n + 1), (ν i) ^ 2 = ‖‖g‖⁻¹ • g‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ν, Real.norm_eq_abs, PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hg_pos.le)]
      rw [mul_pow, mul_pow, sq_abs]
    have hdot : ν ⬝ᵥ ν = ∑ i : Fin (n + 1), (ν i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => (sq (ν i)).symm
    rw [hdot, hsq, hnorm, one_pow]
  obtain ⟨Q, hQ_orth, hQ0⟩ := exists_orth_mulVec_e0 hν_dot
  set H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := euclidHessian ρ x
  have hH_herm : H.IsHermitian := pv_hessian_isHerm isOpen_univ hρ.contDiffOn (mem_univ x)
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Qᵀ * H * Q
  have hB_sub_pos : ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 → 0 < elemSymmMatrix j (subMat0 B) := by
    intro j hj1 hjk
    have hjn : j ≤ n := by omega
    have hproj := elemSymmMatrix_proj_eq_subMat0 (H := H) hQ_orth hQ0 hjn
    have hts : tangentialShapeOp ρ x =
        ‖g‖⁻¹ • ((1 - Matrix.vecMulVec ν ν) * H * (1 - Matrix.vecMulVec ν ν)) :=
      tangentialShapeOp_def ρ x
    have hsmul := pvElemSymm_smul j ‖g‖⁻¹
      ((1 - Matrix.vecMulVec ν ν) * H * (1 - Matrix.vecMulVec ν ν))
    rw [← hts, hproj] at hsmul
    have hpos_ts := hshape j hj1 hjk
    rw [hsmul] at hpos_ts
    have hpow_pos : 0 < (‖g‖⁻¹) ^ j := by positivity
    nlinarith
  have hg_vec : Matrix.vecMulVec g.ofLp g.ofLp = (‖g‖ ^ 2) • Matrix.vecMulVec ν ν := by
    ext i j
    simp only [ν, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.vecMulVec_apply]
    field_simp [hg_pos.ne']
  have hQTν : ∀ r : Fin (n + 1), (Qᵀ *ᵥ ν) r = if r = 0 then 1 else 0 := fun r => by
    have h1 := congrFun (congrFun hQ_orth r) 0
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, hQ0] using h1
  let E0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r s => if r = 0 ∧ s = 0 then 1 else 0
  have hQggQ : Qᵀ * Matrix.vecMulVec g.ofLp g.ofLp * Q = (‖g‖ ^ 2) • E0 := by
    rw [hg_vec, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext r s
    have hvv : (Qᵀ * Matrix.vecMulVec ν ν * Q) r s = (Qᵀ *ᵥ ν) r * (Qᵀ *ᵥ ν) s := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
      calc ∑ l, (∑ m, Qᵀ r m * (ν m * ν l)) * Q l s
          = ∑ l, (∑ m, Qᵀ r m * ν m) * (ν l * Q l s) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun m _ => by ring
        _ = (∑ m, Qᵀ r m * ν m) * (∑ l, Qᵀ s l * ν l) := by
              rw [← Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun l _ => by simp [Matrix.transpose_apply, mul_comm]
    rw [hvv, hQTν r, hQTν s]
    by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> simp [E0, hr, hs]
  -- Choose A large enough that `elemSymmMatrix j (B + (A * ‖g‖^2) • E0) > 0` for all `1 ≤ j ≤ k`
  let req : ℕ → ℝ := fun j =>
    if j = 1 then (|B.trace| + 1) / ‖g‖ ^ 2
    else if 2 ≤ j ∧ j ≤ k then
      (|B 0 0 * elemSymmMatrix (j - 1) (subMat0 B) + elemSymmMatrix j (subMat0 B) -
          col0 B ⬝ᵥ (newtonTensor (j - 2) (subMat0 B) *ᵥ col0 B)| + 1) /
        (‖g‖ ^ 2 * elemSymmMatrix (j - 1) (subMat0 B))
    else 0
  set A : ℝ := 1 + (Finset.Icc 1 k).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩⟩ req
  have hreq_nn : ∀ j ∈ Finset.Icc 1 k, 0 ≤ req j := fun j hj => by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    by_cases h1 : j = 1
    · simp only [req, h1, ite_true]; positivity
    · have h2 : 2 ≤ j ∧ j ≤ k := ⟨by omega, hjk⟩
      simp only [req, h1, ite_false, h2, and_self, ite_true]
      have hpos := hB_sub_pos (j - 1) (by omega) (by omega)
      positivity
  have hA_pos : 0 < A := by
    have hsup : 0 ≤ (Finset.Icc 1 k).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩⟩ req :=
      le_trans (hreq_nn 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩))
        (Finset.le_sup' req (Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩))
    linarith
  have hA_gt : ∀ j ∈ Finset.Icc 1 k, req j < A := fun j hj =>
    lt_of_le_of_lt (Finset.le_sup' req hj) (by linarith)
  refine ⟨A, hA_pos, ?_, fun j hj1 hjk => ?_⟩
  · exact hH_herm.add ((posSemidef_vecMulVec g.ofLp).isHermitian.smul (isSelfAdjoint_iff.mpr rfl))
  · set M_A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := H + A • Matrix.vecMulVec g.ofLp g.ofLp
    set B_A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := B + (A * ‖g‖ ^ 2) • E0
    have hQMAQ : Qᵀ * M_A * Q = B_A := by
      simp only [M_A, B_A, B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        hQggQ, smul_smul]
    rw [← elemSymmMatrix_conj_orth j hQ_orth, hQMAQ]
    have hBA_herm : B_A.IsHermitian := by
      rw [← hQMAQ]
      have hMA_herm : M_A.IsHermitian :=
        hH_herm.add ((posSemidef_vecMulVec g.ofLp).isHermitian.smul (isSelfAdjoint_iff.mpr rfl))
      have hMA_tr : M_Aᵀ = M_A := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hMA_herm
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hMA_tr, Matrix.mul_assoc]
    by_cases hj_eq1 : j = 1
    · rw [hj_eq1, elemSymmMatrix_one (Nat.succ_pos n)]
      have htrE0 : E0.trace = 1 := by
        simp only [Matrix.trace, Matrix.diag, E0, Matrix.of_apply]
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htrE0, mul_one]
      have hgt := hA_gt 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩)
      simp only [req, ite_true] at hgt
      have h1 : |B.trace| + 1 < A * ‖g‖ ^ 2 := (div_lt_iff₀ (by positivity)).mp hgt
      have h2 := neg_abs_le B.trace
      linarith
    · have hj2 : 2 ≤ j := by omega
      have hjN : j ≤ n + 1 := by omega
      rw [elemSymmMatrix_block_decomp hj2 hjN hBA_herm]
      have hBA00 : B_A 0 0 = B 0 0 + A * ‖g‖ ^ 2 := by simp [B_A, E0]
      have hBA_sub : subMat0 B_A = subMat0 B := by
        ext a b; simp [B_A, E0, Fin.succ_ne_zero]
      have hBA_col : col0 B_A = col0 B := by
        ext a; simp [B_A, E0, Fin.succ_ne_zero]
      rw [hBA00, hBA_sub, hBA_col]
      have hgt := hA_gt j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)
      have hcond : 2 ≤ j ∧ j ≤ k := ⟨hj2, hjk⟩
      simp only [req, hj_eq1, ite_false, hcond, and_self, ite_true] at hgt
      have hpos_sub := hB_sub_pos (j - 1) (by omega) (by omega)
      have hdenom_pos : 0 < ‖g‖ ^ 2 * elemSymmMatrix (j - 1) (subMat0 B) := by positivity
      have h1 := (div_lt_iff₀ hdenom_pos).mp hgt
      set C0 : ℝ := B 0 0 * elemSymmMatrix (j - 1) (subMat0 B) + elemSymmMatrix j (subMat0 B) -
        col0 B ⬝ᵥ (newtonTensor (j - 2) (subMat0 B) *ᵥ col0 B)
      have h2 := neg_abs_le C0
      have hlin : (B 0 0 + A * ‖g‖ ^ 2) * elemSymmMatrix (j - 1) (subMat0 B) +
          elemSymmMatrix j (subMat0 B) -
          col0 B ⬝ᵥ (newtonTensor (j - 2) (subMat0 B) *ᵥ col0 B) =
          C0 + A * (‖g‖ ^ 2 * elemSymmMatrix (j - 1) (subMat0 B)) := by ring
      linarith

private theorem continuous_hessianMatrix_of_contDiff {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (euclidHessian u) := by
  have hD2_cont : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hEq : (fun x => euclidHessian u x i j) = fun x =>
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    ext x
    rw [euclidHessian_apply]
    have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
    have hclm := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp
      x hdiff.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x = _ at hclm
    rw [hclm]; rfl
  rw [hEq]
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
      (EuclideanSpace.single i (1 : ℝ))).continuous.comp hD2_cont))

private theorem hessianMatrix_exp_mul {N : ℕ} (A : ℝ)
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (x : EuclideanSpace ℝ (Fin N)) :
    euclidHessian (fun y => Real.exp (A * ρ y) - 1) x =
      (A * Real.exp (A * ρ x)) •
        (euclidHessian ρ x +
          A • Matrix.vecMulVec (gradient ρ x).ofLp (gradient ρ x).ofLp) := by
  let g : ℝ → ℝ := fun t => Real.exp (A * t) - 1
  have hg_c2 : ContDiff ℝ 2 g :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
  have hg_d1 : ∀ t, HasDerivAt g (A * Real.exp (A * t)) t := fun t => by
    have h1 : HasDerivAt (fun s => A * s) A t := by
      simpa using (hasDerivAt_id t).const_mul A
    have h2 := (Real.hasDerivAt_exp (A * t)).comp t h1
    simpa [g, mul_comm] using h2.sub_const (1 : ℝ)
  have hg_d2 : ∀ t, HasDerivAt (deriv g) (A * (A * Real.exp (A * t))) t := fun t => by
    rw [show deriv g = fun s => A * Real.exp (A * s) from funext fun s => (hg_d1 s).deriv]
    have h1 : HasDerivAt (fun s => A * s) A t := by
      simpa using (hasDerivAt_id t).const_mul A
    have h2 := (Real.hasDerivAt_exp (A * t)).comp t h1
    simpa [mul_comm, mul_left_comm, mul_assoc] using h2.const_mul A
  have hcomp := hessianMatrix_comp_scalar isOpen_univ hg_c2 hρ.contDiffOn (mem_univ x)
  rw [(hg_d1 (ρ x)).deriv, (hg_d2 (ρ x)).deriv] at hcomp
  rw [hcomp, smul_add, smul_smul]
  congr 2; ring

/-- **Global strictly $k$-subharmonic defining function on a uniformly $(k - 1)$-convex domain.**
For `1 ≤ k ≤ n + 1` and any uniformly $(k - 1)$-convex bounded $C^2$ domain $\Omega \subseteq
\mathbb{R}^{n+1}$, there exist an open neighborhood $W \supseteq \overline{\Omega}$ and a globally
$C^2$ function $\Psi : \mathbb{R}^{n+1} \to \mathbb{R}$ with $\Psi < 0$ on $\Omega$, $\Psi = 0$ on
$\partial\Omega$, and $D^2\Psi(x) \in \Gamma_k$ for all $x \in W$. -/
theorem exists_strict_kSubharmonic_defining {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin (n + 1)))) (Ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      IsOpen W ∧ closure Ω ⊆ W ∧ ContDiff ℝ 2 Ψ ∧
      (∀ x ∈ Ω, Ψ x < 0) ∧ (∀ x ∈ frontier Ω, Ψ x = 0) ∧
      (∀ x ∈ W, IsStrictKAdmPV k (euclidHessian Ψ x)) := by
  obtain ⟨hΩ_open, _, hΩ_bdd, ρ, c, hρ_c2, hc_pos, hΩ_eq, hfr_eq, hgrad_ne, hshape⟩ :=
    (isUniformlyKMinusOneConvexDomain_iff k Ω).mp hΩ
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hgrad_cont : Continuous (gradient ρ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hρ_c2.continuous_fderiv (by norm_num))
  have hH_cont : Continuous (euclidHessian ρ) := continuous_hessianMatrix_of_contDiff hρ_c2
  let M : ℝ → E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun A y =>
    euclidHessian ρ y + A • Matrix.vecMulVec (gradient ρ y).ofLp (gradient ρ y).ofLp
  have hM_herm : ∀ A y, (M A y).IsHermitian := fun A y =>
    (pv_hessian_isHerm isOpen_univ hρ_c2.contDiffOn (mem_univ y)).add
      ((posSemidef_vecMulVec _).isHermitian.smul (isSelfAdjoint_iff.mpr rfl))
  have hM_cont : ∀ A, Continuous (M A) := fun A => by
    have hvec : Continuous
        (fun y : E => Matrix.vecMulVec (gradient ρ y).ofLp (gradient ρ y).ofLp) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      have hci : Continuous (fun y : E => (gradient ρ y).ofLp i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).comp hgrad_cont
      have hcj : Continuous (fun y : E => (gradient ρ y).ofLp j) :=
        (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) j).comp hgrad_cont
      exact hci.mul hcj
    exact hH_cont.add (hvec.const_smul A)
  have hU_open : ∀ A, IsOpen {y : E | IsStrictKAdmPV k (M A y)} := fun A => by
    have hEq : {y : E | IsStrictKAdmPV k (M A y)} =
        ⋂ j ∈ Finset.Icc 1 k, {y : E | 0 < elemSymmMatrix j (M A y)} := by
      ext y
      simp only [mem_ofPred_eq, mem_iInter, Finset.mem_Icc]
      exact ⟨fun h j hj => h.2 j hj.1 hj.2, fun h => ⟨hM_herm A y, fun j hj1 hjk => h j ⟨hj1, hjk⟩⟩⟩
    rw [hEq]
    exact isOpen_biInter_finset fun j _ =>
      isOpen_lt continuous_const ((cont_pvElemSymm j).comp (hM_cont A))
  -- Pointwise strictly admissible parameter on `frontier Ω` and finite subcover
  have hpt : ∀ x ∈ frontier Ω, ∃ A : ℝ, 0 < A ∧ IsStrictKAdmPV k (M A x) := fun x hx =>
    exists_exp_defining_strictKAdmissible_at hk1 hkN hρ_c2 (hgrad_ne x hx)
      (fun j hj1 hjk => lt_of_lt_of_le hc_pos (hshape x hx j hj1 hjk))
  let U_of : ℝ → Set E := fun A => {y : E | IsStrictKAdmPV k (M A y)}
  have hcov : frontier Ω ⊆ ⋃ (p : {A : ℝ // 0 < A}), U_of p.1 := fun x hx => by
    obtain ⟨A, hA, hMA⟩ := hpt x hx
    exact mem_iUnion.mpr ⟨⟨A, hA⟩, hMA⟩
  have hcl_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hfr_comp : IsCompact (frontier Ω) := hcl_comp.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  obtain ⟨s, hs_cov⟩ := hfr_comp.elim_finite_subcover (fun p : {A : ℝ // 0 < A} => U_of p.1)
    (fun p => hU_open p.1) hcov
  set A : ℝ := 1 + ∑ p ∈ s, p.1
  have hA_pos : 0 < A := by
    have hsum : 0 ≤ ∑ p ∈ s, p.1 := Finset.sum_nonneg fun p _ => p.2.le
    linarith
  have hA_ge : ∀ p ∈ s, p.1 ≤ A := fun p hp => by
    have h1 : p.1 ≤ ∑ q ∈ s, q.1 :=
      Finset.single_le_sum (fun q _ => q.2.le) hp
    linarith
  let U : Set E := U_of A
  have hU_isOpen : IsOpen U := hU_open A
  have hfr_sub_U : frontier Ω ⊆ U := fun x hx => by
    have hmem := hs_cov hx
    simp only [mem_iUnion] at hmem
    obtain ⟨p, hp, hxp⟩ := hmem
    have hsplit : M A x = M p.1 x + (A - p.1) •
        Matrix.vecMulVec (gradient ρ x).ofLp (gradient ρ x).ofLp := by
      simp only [M, sub_smul]; abel
    change IsStrictKAdmPV k (M A x)
    rw [hsplit]
    exact hxp.add_isKAdmissible hk1 hkN
      (Matrix.PosSemidef.isKAdmissibleMatrix
        ((posSemidef_vecMulVec _).smul (by linarith [hA_ge p hp])))
  -- Define `Ψ₀(x) = exp(A * ρ(x)) - 1`
  let Ψ₀ : E → ℝ := fun x => Real.exp (A * ρ x) - 1
  have hΨ₀_c2 : ContDiff ℝ 2 Ψ₀ :=
    (Real.contDiff_exp.comp (contDiff_const.mul hρ_c2)).sub contDiff_const
  have hΨ₀_neg : ∀ x ∈ Ω, Ψ₀ x < 0 := fun x hx => by
    have hρx : ρ x < 0 := by rw [hΩ_eq] at hx; exact hx
    have hmul : A * ρ x < 0 := mul_neg_of_pos_of_neg hA_pos hρx
    simp only [Ψ₀, sub_neg]
    exact Real.exp_lt_one_iff.mpr hmul
  have hΨ₀_zero : ∀ x ∈ frontier Ω, Ψ₀ x = 0 := fun x hx => by
    have hρx : ρ x = 0 := by rw [hfr_eq] at hx; exact hx
    simp [Ψ₀, hρx]
  have hΨ₀_strict : ∀ x ∈ U, IsStrictKAdmPV k (euclidHessian Ψ₀ x) := fun x hx => by
    rw [hessianMatrix_exp_mul A hρ_c2 x]
    exact hx.smul (mul_pos hA_pos (Real.exp_pos _))
  -- Patch `Ψ₀` on compact `K := closure Ω \ U` with a small strictly convex quadratic `q`
  let K : Set E := closure Ω \ U
  by_cases hK : K.Nonempty
  · have hK_comp : IsCompact K := hcl_comp.diff hU_isOpen
    obtain ⟨xK, hxK, hxK_max⟩ := hK_comp.exists_isMaxOn hK hΨ₀_c2.continuous.continuousOn
    have hxK_Ω : xK ∈ Ω := by
      have h1 : xK ∈ closure Ω := hxK.1
      have h2 : xK ∉ frontier Ω := fun hfr => hxK.2 (hfr_sub_U hfr)
      rw [closure_eq_interior_union_frontier, hΩ_open.interior_eq] at h1
      exact h1.resolve_right h2
    set δ : ℝ := -(Ψ₀ xK) / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [hΨ₀_neg xK hxK_Ω]
    have hΨ₀_K : ∀ x ∈ K, Ψ₀ x ≤ -2 * δ := fun x hx => by
      have hle : Ψ₀ x ≤ Ψ₀ xK := hxK_max hx
      dsimp only [δ]; linarith
    obtain ⟨R₀, hR₀⟩ := hcl_comp.exists_bound_of_continuousOn continuous_id.continuousOn
    set R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hcl_ball : ∀ x ∈ closure Ω, ‖x‖ ≤ R := fun x hx =>
      (hR₀ x hx).trans (le_max_left _ _)
    set ε₀ : ℝ := δ / (4 * R ^ 2 + 1)
    have hε₀_pos : 0 < ε₀ := by positivity
    let q : E → ℝ := fun x => ε₀ * (‖x‖ ^ 2 - R ^ 2) - δ
    have hq_c2 : ContDiff ℝ 2 q :=
      ((contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)).sub contDiff_const).of_le
        (by norm_cast)
    have hq_hess : ∀ x : E, euclidHessian q x = (2 * ε₀) • (1 : Matrix (Fin (n + 1)) _ ℝ) :=
      fun x => by
        have hq_eq : q = fun y => (2 * ε₀) * ((1 / 2 : ℝ) * ‖y‖ ^ 2) + (-(ε₀ * R ^ 2 + δ)) := by
          ext y; simp only [q]; ring
        rw [hq_eq, euclidHessian_add_const,
          pv_hessian_const_mul isOpen_univ
            ((contDiff_const.mul (contDiff_norm_sq ℝ)).of_le (by norm_cast)).contDiffOn
            (2 * ε₀) (mem_univ x),
          euclidHessian_half_norm_sq]
    have hq_strict : ∀ x : E, IsStrictKAdmPV k (euclidHessian q x) := fun x => by
      rw [hq_hess x]
      exact (pv_isStrictKAdm_one hkN).smul (by positivity)
    have hq_le : ∀ x ∈ closure Ω, q x ≤ -δ := fun x hx => by
      have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [hcl_ball x hx, norm_nonneg x]
      simp only [q]; nlinarith
    have hq_gt : ∀ x : E, -5 / 4 * δ < q x := fun x => by
      have h1 : ε₀ * R ^ 2 < δ / 4 := by
        rw [show ε₀ * R ^ 2 = δ * R ^ 2 / (4 * R ^ 2 + 1) by simp [ε₀]; ring,
          div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        nlinarith
      simp only [q]; nlinarith [sq_nonneg ‖x‖]
    set a : ℝ := δ / 4
    have ha_pos : 0 < a := by positivity
    let Ψ : E → ℝ := fun x => smax a (Ψ₀ x) (q x)
    let W₂ : Set E := {x : E | Ψ₀ x - q x < -a}
    have hW₂_open : IsOpen W₂ :=
      isOpen_lt (hΨ₀_c2.continuous.sub hq_c2.continuous) continuous_const
    refine ⟨U ∪ W₂, Ψ, hU_isOpen.union hW₂_open, ?_, contDiff_smax ha_pos hΨ₀_c2 hq_c2,
      ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · refine Or.inr ?_
        have h1 : Ψ₀ x ≤ -2 * δ := hΨ₀_K x ⟨hx, hxU⟩
        have h2 : -5 / 4 * δ < q x := hq_gt x
        change Ψ₀ x - q x < -a
        dsimp only [a]; linarith
    · intro x hx
      have hx_cl : x ∈ closure Ω := subset_closure hx
      by_cases hhigh : -3 / 4 * δ < Ψ₀ x
      · have hdiff : a ≤ Ψ₀ x - q x := by dsimp only [a]; linarith [hq_le x hx_cl]
        rw [show Ψ x = Ψ₀ x from smax_eq_left ha_pos hdiff]
        exact hΨ₀_neg x hx
      · push Not at hhigh
        have hle := smax_le_max_add ha_pos (Ψ₀ x) (q x)
        have hmax : max (Ψ₀ x) (q x) ≤ -3 / 4 * δ := max_le hhigh (by linarith [hq_le x hx_cl])
        change smax a (Ψ₀ x) (q x) < 0
        dsimp only [a] at hle ⊢; linarith
    · intro x hx
      have hx_cl : x ∈ closure Ω := frontier_subset_closure hx
      have hdiff : a ≤ Ψ₀ x - q x := by dsimp only [a]; linarith [hΨ₀_zero x hx, hq_le x hx_cl]
      rw [show Ψ x = Ψ₀ x from smax_eq_left ha_pos hdiff, hΨ₀_zero x hx]
    · intro x hx
      rcases hx with hxU | hxW₂
      · exact isStrictKAdmissibleMatrix_hessianMatrix_smax hk1 hkN ha_pos isOpen_univ
          hΨ₀_c2.contDiffOn hq_c2.contDiffOn (mem_univ x) (hΨ₀_strict x hxU) (hq_strict x)
      · have hev : Ψ =ᶠ[𝓝 x] q := by
          filter_upwards [hW₂_open.mem_nhds hxW₂] with y hy
          exact smax_eq_right hy.le
        have hhess_eq : euclidHessian Ψ x = euclidHessian q x := by
          ext i j
          simp only [euclidHessian_apply]
          have hev_fd : (fun y => fderiv ℝ Ψ y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
              fun y => fderiv ℝ q y (EuclideanSpace.single j 1) := by
            filter_upwards [hev.eventuallyEq_nhds] with y hy
            rw [hy.fderiv_eq]
          rw [hev_fd.fderiv_eq]
        rw [hhess_eq]
        exact hq_strict x
  · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hK
    exact ⟨U, Ψ₀, hU_isOpen, hK, hΨ₀_c2, hΨ₀_neg, hΨ₀_zero, hΨ₀_strict⟩

end StrictDefiningFunction

end

end

end TauCeti.PDE
