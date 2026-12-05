/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.IntervalIntegral

import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

/-!
# Szegő Logarithmic Integrals for Interior Singularities and Riemann-Integrable Weights

Evaluates the Chebyshev logarithmic integrals with interior point singularities `b ∈ [-1, 1]`,
establishes continuous sandwich approximation in the Chebyshev logarithmic integral for bounded
positive Riemann-integrable weights on `[-1, 1]`, deduces Szegő's logarithmic geometric-mean
formula for general Bernstein weights `w₀(x) * ∏ k, |x - b k| ^ s k`, and proves Riemann
integrability of the step weight `if x 0 ≤ 0 then a₁ else a₂`.

## Main declarations

* `Real.intervalIntegrable_log_abs_cos_sub`, `Real.integral_log_abs_cos_sub`,
  `Real.intervalIntegrable_log_abs_sub_div_sqrt`, `Real.integral_log_abs_sub_div_sqrt`:
  Chebyshev logarithmic integrals of `|cos θ - b|` on `[0, π]` and `|x - b|` on `[-1, 1]`.
* `Polynomial.exists_continuousOn_sandwich_of_riemannIntegrable`,
  `Polynomial.intervalIntegrable_log_div_sqrt_of_riemannIntegrable`:
  continuous sandwich approximation and Chebyshev logarithmic integrability for Riemann weights.
* `Polynomial.intervalIntegrable_log_generalBernsteinWeight_div_sqrt`,
  `Polynomial.integral_log_generalBernsteinWeight_div_sqrt`:
  Szegő logarithmic geometric-mean integrability and evaluation for general Bernstein weights.
* `Polynomial.riemannIntegrable_step_zero`: Riemann integrability of a discontinuous step weight.
-/

public section

noncomputable section

open scoped Real

namespace Real

private def logAbsSinHalf (u : ℝ) : ℝ := log |sin (u / 2)|

private lemma logAbsSinHalf_neg (u : ℝ) : logAbsSinHalf (-u) = logAbsSinHalf u := by
  simp [logAbsSinHalf, neg_div]

private lemma periodic_logAbsSinHalf : Function.Periodic logAbsSinHalf (2 * π) := fun u ↦ by
  simp [logAbsSinHalf, show (u + 2 * π) / 2 = u / 2 + π by ring, sin_add_pi]

private lemma intervalIntegrable_logAbsSinHalf (a b : ℝ) :
    IntervalIntegrable logAbsSinHalf MeasureTheory.volume a b := by
  have h := (intervalIntegrable_log_sin (a := a / 2) (b := b / 2)).comp_mul_left (c := (1 / 2 : ℝ))
  rw [show (fun x : ℝ ↦ (log ∘ sin) (1 / 2 * x)) = logAbsSinHalf from
    funext fun x ↦ by simp [logAbsSinHalf, log_abs, div_eq_inv_mul]] at h
  simpa [div_eq_inv_mul] using h

private lemma periodic_logAbsSinHalf_add (α : ℝ) :
    Function.Periodic (fun u : ℝ ↦ logAbsSinHalf (u + α)) (2 * π) := fun u ↦ by
  simpa [add_right_comm] using periodic_logAbsSinHalf (u + α)

private lemma intervalIntegrable_logAbsSinHalf_add (α a b : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ logAbsSinHalf (u + α)) MeasureTheory.volume a b :=
  (periodic_logAbsSinHalf_add α).intervalIntegrable₀ (mul_ne_zero two_ne_zero pi_ne_zero)
    (by simpa using (intervalIntegrable_logAbsSinHalf α (2 * π + α)).comp_add_right α) a b

private lemma integral_logAbsSinHalf_two_pi :
    (∫ u in (0 : ℝ)..(2 * π), logAbsSinHalf u) = -2 * π * log 2 := by
  have hsub := intervalIntegral.integral_comp_div
    (f := fun v ↦ log (sin v)) (a := (0 : ℝ)) (b := 2 * π) (c := (2 : ℝ)) two_ne_zero
  simp only [zero_div, smul_eq_mul] at hsub
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hsub
  rw [show logAbsSinHalf = fun u : ℝ ↦ log (sin (u / 2)) from
    funext fun u ↦ by simp [logAbsSinHalf, log_abs], hsub, integral_log_sin_zero_pi]; ring

private lemma integral_logAbsSinHalf_shift_sum (α : ℝ) :
    (∫ θ in (0 : ℝ)..π, logAbsSinHalf (θ + α)) +
      (∫ θ in (0 : ℝ)..π, logAbsSinHalf (θ - α)) = -2 * π * log 2 := by
  have hcomp := intervalIntegral.integral_comp_neg
    (a := -π) (b := (0 : ℝ)) (f := fun θ ↦ logAbsSinHalf (θ - α))
  simp only [neg_zero, neg_neg] at hcomp
  have hneg : (∫ θ in (0 : ℝ)..π, logAbsSinHalf (θ - α)) =
      ∫ u in (-π)..(0 : ℝ), logAbsSinHalf (u + α) :=
    hcomp.symm.trans (intervalIntegral.integral_congr fun u _ ↦ by
      rw [show -u - α = -(u + α) by ring, logAbsSinHalf_neg])
  rw [hneg, add_comm, intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_logAbsSinHalf_add α (-π) 0) (intervalIntegrable_logAbsSinHalf_add α 0 π)]
  have hshift := (periodic_logAbsSinHalf_add α).intervalIntegral_add_eq (-π) (-α)
  rw [show -π + 2 * π = π by ring] at hshift
  rw [hshift, intervalIntegral.integral_comp_add_right]
  simpa [neg_add_cancel_comm] using integral_logAbsSinHalf_two_pi

private lemma cos_sub_cos_eq (θ α : ℝ) :
    cos θ - cos α = -2 * sin ((θ + α) / 2) * sin ((θ - α) / 2) := by
  have h1 := cos_add ((θ + α) / 2) ((θ - α) / 2); have h2 := cos_sub ((θ + α) / 2) ((θ - α) / 2)
  rw [show (θ + α) / 2 + (θ - α) / 2 = θ by ring] at h1
  rw [show (θ + α) / 2 - (θ - α) / 2 = α by ring] at h2; linarith

private lemma ae_log_abs_cos_sub {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc (0 : ℝ) π →
      log |cos θ - b| = log 2 + logAbsSinHalf (θ + arccos b) + logAbsSinHalf (θ - arccos b) := by
  set α := arccos b
  filter_upwards [show ∀ᵐ θ ∂MeasureTheory.volume, θ ≠ α by rw [MeasureTheory.ae_iff]; simp]
    with θ hθ_ne hmem
  rw [Set.uIoc_of_le pi_pos.le] at hmem
  have hcos_ne : cos θ - cos α ≠ 0 := sub_ne_zero.mpr
    (strictAntiOn_cos.injOn.ne ⟨hmem.1.le, hmem.2⟩ ⟨arccos_nonneg b, arccos_le_pi b⟩ hθ_ne)
  rw [← cos_arccos hb.1 hb.2]; rw [cos_sub_cos_eq] at hcos_ne ⊢
  have hs1 : sin ((θ + α) / 2) ≠ 0 := fun h0 ↦ hcos_ne (by simp [h0])
  have hs2 : sin ((θ - α) / 2) ≠ 0 := fun h0 ↦ hcos_ne (by simp [h0])
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
    log_mul (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hs1)) (abs_ne_zero.mpr hs2),
    log_mul two_ne_zero (abs_ne_zero.mpr hs1)]; rfl

/-- For any `b ∈ [-1, 1]`, `θ ↦ log |cos θ - b|` is interval integrable on `[0, π]`. -/
theorem intervalIntegrable_log_abs_cos_sub {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.log |Real.cos θ - b|) MeasureTheory.volume 0 Real.pi := by
  refine (((intervalIntegrable_const (c := log 2)).add
    (intervalIntegrable_logAbsSinHalf_add (arccos b) 0 π)).add
      (intervalIntegrable_logAbsSinHalf_add (-arccos b) 0 π)).congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_log_abs_cos_sub hb] with θ hθ hmem
  simpa [sub_eq_add_neg] using (hθ hmem).symm

/-- For any `b ∈ [-1, 1]`, `∫ θ in 0..π, log |cos θ - b| = -π * log 2`. -/
theorem integral_log_abs_cos_sub {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.log |Real.cos θ - b|) = -Real.pi * Real.log 2 := by
  have hint1 := intervalIntegrable_logAbsSinHalf_add (arccos b) 0 π
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ logAbsSinHalf (θ - arccos b))
      MeasureTheory.volume 0 π := by
    simpa [sub_eq_add_neg] using intervalIntegrable_logAbsSinHalf_add (-arccos b) 0 π
  rw [intervalIntegral.integral_congr_ae (ae_log_abs_cos_sub hb),
    intervalIntegral.integral_add (intervalIntegrable_const.add hint1) hint2,
    intervalIntegral.integral_add intervalIntegrable_const hint1,
    intervalIntegral.integral_const, add_assoc, integral_logAbsSinHalf_shift_sum]
  simp only [sub_zero, smul_eq_mul]; ring

/-- For any `b ∈ [-1, 1]`, `∫ x in (-1)..1, log |x - b| / √(1 - x ^ 2) = -π * log 2`. -/
theorem integral_log_abs_sub_div_sqrt {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    (∫ x in (-1 : ℝ)..1, Real.log |x - b| / Real.sqrt (1 - x ^ 2)) = -Real.pi * Real.log 2 := by
  have h_div : (fun x : ℝ ↦ log |x - b| / √(1 - x ^ 2)) =
      fun x : ℝ ↦ log |x - b| * √((1 - x ^ 2)⁻¹) := funext fun _ ↦ by rw [sqrt_inv, div_eq_mul_inv]
  rw [h_div, ← Polynomial.Chebyshev.integral_measureT,
    Polynomial.Chebyshev.integral_measureT_eq_integral_cos, integral_log_abs_cos_sub hb]

/-- For any `b ∈ [-1, 1]`, `x ↦ log |x - b| / √(1 - x ^ 2)` is interval integrable on `[-1, 1]`. -/
theorem intervalIntegrable_log_abs_sub_div_sqrt {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log |x - b| / Real.sqrt (1 - x ^ 2))
      MeasureTheory.volume (-1) 1 :=
  intervalIntegral.intervalIntegrable_of_integral_ne_zero (by
    rw [integral_log_abs_sub_div_sqrt hb]
    exact mul_ne_zero (neg_ne_zero.mpr pi_ne_zero) (log_pos one_lt_two).ne')

end Real

namespace Polynomial

open MeasureTheory Set BoxIntegral

private abbrev unitBox : Box (Fin 1) := TauCeti.BoxIntegral.intervalBox (-1) 1 (by norm_num)

private def gridPt (N k : ℕ) : ℝ := -1 + 2 * (k : ℝ) / (N : ℝ)

private lemma gridPt_zero (N : ℕ) : gridPt N 0 = -1 := by simp [gridPt]

private lemma gridPt_self {N : ℕ} (hN : 0 < N) : gridPt N N = 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [gridPt, mul_div_cancel_right₀ _ hN']; norm_num

private lemma gridPt_sub_gridPt (N k : ℕ) : gridPt N (k + 1) - gridPt N k = 2 / (N : ℝ) := by
  simp only [gridPt, Nat.cast_add, Nat.cast_one]; ring

private lemma gridPt_lt_succ {N : ℕ} (hN : 0 < N) (k : ℕ) : gridPt N k < gridPt N (k + 1) := by
  have : (0 : ℝ) < 2 / (N : ℝ) := div_pos two_pos (Nat.cast_pos.mpr hN)
  linarith [gridPt_sub_gridPt N k]

private lemma gridPt_mono {N : ℕ} {i j : ℕ} (hij : i ≤ j) : gridPt N i ≤ gridPt N j := by
  have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; unfold gridPt; gcongr

private lemma gridPt_mem_Icc {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k ≤ N) :
    gridPt N k ∈ Icc (-1 : ℝ) 1 :=
  ⟨by simpa [gridPt_zero] using gridPt_mono (N := N) (Nat.zero_le k),
    by simpa [gridPt_self hN] using gridPt_mono (N := N) hk⟩

private lemma gridIcc_subset {N : ℕ} (hN : 0 < N) (k : Fin N) :
    Icc (gridPt N k.1) (gridPt N (k.1 + 1)) ⊆ Icc (-1 : ℝ) 1 := fun _ hx ↦
  ⟨(gridPt_mem_Icc hN (Nat.le_of_lt k.2)).1.trans hx.1, hx.2.trans (gridPt_mem_Icc hN k.2).2⟩

private def subBox {N : ℕ} (hN : 0 < N) (k : Fin N) : Box (Fin 1) :=
  TauCeti.BoxIntegral.intervalBox (gridPt N k.1) (gridPt N (k.1 + 1)) (gridPt_lt_succ hN k.1)

private lemma subBox_injective {N : ℕ} (hN : 0 < N) : Function.Injective (subBox hN) := by
  intro i j hij
  have hlow : (subBox hN i).lower 0 = (subBox hN j).lower 0 := congrArg (fun J ↦ J.lower 0) hij
  simp only [subBox, TauCeti.BoxIntegral.intervalBox_lower, gridPt] at hlow
  have : 2 * (i.1 : ℝ) = 2 * (j.1 : ℝ) :=
    (div_left_inj₀ (Nat.cast_ne_zero.mpr hN.ne')).mp (by linarith)
  exact Fin.ext (Nat.cast_injective (by linarith : (i.1 : ℝ) = (j.1 : ℝ)))

private def subBoxEmb {N : ℕ} (hN : 0 < N) : Fin N ↪ Box (Fin 1) := ⟨subBox hN, subBox_injective hN⟩

private def uniformPrepartition {N : ℕ} (hN : 0 < N) : Prepartition unitBox where
  boxes := Finset.univ.map (subBoxEmb hN)
  le_of_mem' J hJ := by
    rcases Finset.mem_map.mp hJ with ⟨k, -, rfl⟩
    change subBox hN k ≤ unitBox
    rw [subBox, unitBox, TauCeti.BoxIntegral.intervalBox_le_intervalBox_iff]
    exact ⟨(gridPt_mem_Icc hN (Nat.le_of_lt k.2)).1, (gridPt_mem_Icc hN k.2).2⟩
  pairwiseDisjoint J₁ h₁ J₂ h₂ hne := by
    rcases Finset.mem_map.mp h₁ with ⟨i, -, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨j, -, rfl⟩
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    change x ∈ subBox hN i at hxi; change x ∈ subBox hN j at hxj
    rw [subBox, TauCeti.BoxIntegral.mem_intervalBox] at hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne fun h ↦ hne (congrArg _ h)) with hlt | hgt
    · linarith [hxi.2, hxj.1, gridPt_mono (N := N) hlt]
    · linarith [hxj.2, hxi.1, gridPt_mono (N := N) hgt]

private lemma isPartition_uniformPrepartition {N : ℕ} (hN : 0 < N) :
    (uniformPrepartition hN).IsPartition := by
  intro x hx
  rw [unitBox, TauCeti.BoxIntegral.mem_intervalBox] at hx
  have hcov : ∀ n ≤ N, ∀ y ∈ Ioc (-1 : ℝ) (gridPt N n),
      ∃ k < n, y ∈ Ioc (gridPt N k) (gridPt N (k + 1)) := by
    intro n
    induction n with
    | zero =>
      intro _ y hy; rw [gridPt_zero] at hy; exact False.elim (lt_irrefl _ (hy.1.trans_le hy.2))
    | succ m ih =>
      intro hm y hy
      by_cases hym : y ≤ gridPt N m
      · obtain ⟨k, hk, hyk⟩ := ih (Nat.le_of_succ_le hm) y ⟨hy.1, hym⟩
        exact ⟨k, Nat.lt_succ_of_lt hk, hyk⟩
      · push Not at hym; exact ⟨m, Nat.lt_succ_self m, hym, hy.2⟩
  obtain ⟨k, hk, hxk⟩ := hcov N le_rfl (x 0) (by rwa [gridPt_self hN])
  exact ⟨subBox hN ⟨k, hk⟩, Finset.mem_map.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩,
    by rwa [subBox, TauCeti.BoxIntegral.mem_intervalBox]⟩

private def boxIdx {N : ℕ} (hN : 0 < N) (J : Box (Fin 1)) : Fin N :=
  @Classical.epsilon (Fin N) ⟨⟨0, hN⟩⟩ fun k ↦ subBox hN k = J

private lemma boxIdx_subBox {N : ℕ} (hN : 0 < N) (k : Fin N) : boxIdx hN (subBox hN k) = k :=
  subBox_injective hN
    (@Classical.epsilon_spec (Fin N) (fun i ↦ subBox hN i = subBox hN k) ⟨k, rfl⟩)

private def uniformTagged {N : ℕ} (hN : 0 < N) (ξ : Fin N → ℝ)
    (hξ : ∀ k : Fin N, ξ k ∈ Icc (gridPt N k.1) (gridPt N (k.1 + 1))) :
    TaggedPrepartition unitBox where
  toPrepartition := uniformPrepartition hN
  tag J := fun _ ↦ ξ (boxIdx hN J)
  tag_mem_Icc J := by
    rw [unitBox, TauCeti.BoxIntegral.mem_Icc_intervalBox]
    exact gridIcc_subset hN (boxIdx hN J) (hξ (boxIdx hN J))

private lemma uniformTagged_tag_subBox {N : ℕ} (hN : 0 < N) (ξ : Fin N → ℝ)
    (hξ : ∀ k : Fin N, ξ k ∈ Icc (gridPt N k.1) (gridPt N (k.1 + 1))) (k : Fin N) :
    (uniformTagged hN ξ hξ).tag (subBox hN k) = fun _ ↦ ξ k := by
  change (fun _ : Fin 1 ↦ ξ (boxIdx hN (subBox hN k))) = _; rw [boxIdx_subBox]

private lemma memBaseSet_uniformTagged {N : ℕ} (hN : 0 < N) (ξ : Fin N → ℝ)
    (hξ : ∀ k : Fin N, ξ k ∈ Icc (gridPt N k.1) (gridPt N (k.1 + 1)))
    {r : (Fin 1 → ℝ) → Ioi (0 : ℝ)} (hr_cond : IntegrationParams.Riemann.RCond r)
    (hr_le : 2 / (N : ℝ) ≤ (r 0).1) :
    IntegrationParams.Riemann.MemBaseSet unitBox 0 r (uniformTagged hN ξ hξ) := by
  have hr_eq : ∀ x, (r x).1 = (r 0).1 := fun x ↦ congrArg Subtype.val (hr_cond rfl x)
  refine ⟨?_, ?_, fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h⟩
  · intro J hJ y hy
    rcases Finset.mem_map.mp (show J ∈ Finset.univ.map (subBoxEmb hN) from hJ) with ⟨k, -, rfl⟩
    change y ∈ Box.Icc (subBox hN k) at hy
    rw [subBox, TauCeti.BoxIntegral.mem_Icc_intervalBox] at hy
    change y ∈ Metric.closedBall ((uniformTagged hN ξ hξ).tag (subBox hN k)) _
    rw [uniformTagged_tag_subBox, Metric.mem_closedBall, dist_pi_le_iff (r _).2.le]
    intro i; rw [Fin.eq_zero i, Real.dist_eq, hr_eq, abs_le]
    exact ⟨by linarith [hy.1, (hξ k).2, gridPt_sub_gridPt N k.1],
      by linarith [hy.2, (hξ k).1, gridPt_sub_gridPt N k.1]⟩
  · intro _ J hJ
    rcases Finset.mem_map.mp (show J ∈ Finset.univ.map (subBoxEmb hN) from hJ) with ⟨k, -, rfl⟩
    change (uniformTagged hN ξ hξ).tag (subBox hN k) ∈ Box.Icc (subBox hN k)
    rw [uniformTagged_tag_subBox, subBox, TauCeti.BoxIntegral.mem_Icc_intervalBox]
    exact hξ k

private lemma integralSum_uniformTagged {N : ℕ} (hN : 0 < N) (w₀ : ℝ → ℝ) (ξ : Fin N → ℝ)
    (hξ : ∀ k : Fin N, ξ k ∈ Icc (gridPt N k.1) (gridPt N (k.1 + 1))) :
    integralSum (fun x : Fin 1 → ℝ ↦ w₀ (x 0)) BoxAdditiveMap.volume (uniformTagged hN ξ hξ) =
      ∑ k : Fin N, (2 / (N : ℝ)) * w₀ (ξ k) := by
  unfold integralSum
  change ∑ J ∈ Finset.univ.map (subBoxEmb hN), _ = _
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change BoxAdditiveMap.volume (subBox hN k)
    (w₀ (((uniformTagged hN ξ hξ).tag (subBox hN k)) 0)) = _
  rw [uniformTagged_tag_subBox, BoxAdditiveMap.volume_apply, Fin.prod_univ_one,
    subBox, TauCeti.BoxIntegral.intervalBox_upper, TauCeti.BoxIntegral.intervalBox_lower,
    gridPt_sub_gridPt, smul_eq_mul]

private lemma exists_darboux_oscillation_le {w₀ : ℝ → ℝ}
    (hw_riem : BoxIntegral.Integrable unitBox IntegrationParams.Riemann
      (fun x : Fin 1 → ℝ ↦ w₀ (x 0)) BoxAdditiveMap.volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧
      ∑ k : Fin N, (2 / (N : ℝ)) *
        (sSup (w₀ '' Icc (gridPt N k.1) (gridPt N (k.1 + 1))) -
          sInf (w₀ '' Icc (gridPt N k.1) (gridPt N (k.1 + 1)))) ≤ δ := by
  obtain ⟨r, hr_cond, hCauchy⟩ :=
    (BoxIntegral.integrable_iff_cauchy_basis.mp hw_riem) (δ / 2) (half_pos hδ)
  have hr₀ : 0 < (r 0 0).1 := (r 0 0).2
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (r 0 0).1)
  set N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  have hN_le : 2 / (N : ℝ) ≤ (r 0 0).1 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]
    have hcast : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ n
    nlinarith [(div_lt_iff₀ hr₀).mp hn]
  have hne : ∀ k : Fin N, (w₀ '' Icc (gridPt N k.1) (gridPt N (k.1 + 1))).Nonempty :=
    fun k ↦ ⟨w₀ (gridPt N k.1), gridPt N k.1, ⟨le_rfl, (gridPt_lt_succ hN k.1).le⟩, rfl⟩
  set u : Fin N → ℝ := fun k ↦ sSup (w₀ '' Icc (gridPt N k.1) (gridPt N (k.1 + 1)))
  set ℓ : Fin N → ℝ := fun k ↦ sInf (w₀ '' Icc (gridPt N k.1) (gridPt N (k.1 + 1)))
  have hex₁ : ∀ k : Fin N, ∃ x ∈ Icc (gridPt N k.1) (gridPt N (k.1 + 1)), u k - δ / 8 < w₀ x :=
    fun k ↦ let ⟨_, ⟨x, hx, hEq⟩, hy⟩ := exists_lt_of_lt_csSup (hne k) (by linarith)
      ⟨x, hx, hEq ▸ hy⟩
  have hex₂ : ∀ k : Fin N, ∃ x ∈ Icc (gridPt N k.1) (gridPt N (k.1 + 1)), w₀ x < ℓ k + δ / 8 :=
    fun k ↦ let ⟨_, ⟨x, hx, hEq⟩, hy⟩ := exists_lt_of_csInf_lt (hne k) (by linarith)
      ⟨x, hx, hEq ▸ hy⟩
  choose ξ₁ hξ₁ hξ₁_gt using hex₁
  choose ξ₂ hξ₂ hξ₂_lt using hex₂
  have hdist := hCauchy 0 0 (uniformTagged hN ξ₁ hξ₁) (uniformTagged hN ξ₂ hξ₂)
    (memBaseSet_uniformTagged hN ξ₁ hξ₁ (hr_cond 0) hN_le) (isPartition_uniformPrepartition hN)
    (memBaseSet_uniformTagged hN ξ₂ hξ₂ (hr_cond 0) hN_le) (isPartition_uniformPrepartition hN)
  rw [integralSum_uniformTagged, integralSum_uniformTagged, Real.dist_eq] at hdist
  have hdiff_tags : ∑ k : Fin N, (2 / (N : ℝ)) * (w₀ (ξ₁ k) - w₀ (ξ₂ k)) ≤ δ / 2 := by
    have heq : ∑ k : Fin N, (2 / (N : ℝ)) * (w₀ (ξ₁ k) - w₀ (ξ₂ k)) =
        (∑ k : Fin N, (2 / (N : ℝ)) * w₀ (ξ₁ k)) - ∑ k : Fin N, (2 / (N : ℝ)) * w₀ (ξ₂ k) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; exact (le_abs_self _).trans hdist
  refine ⟨N, hN, ?_⟩
  calc ∑ k : Fin N, (2 / (N : ℝ)) * (u k - ℓ k)
      ≤ ∑ k : Fin N, ((2 / (N : ℝ)) * (w₀ (ξ₁ k) - w₀ (ξ₂ k)) + (2 / (N : ℝ)) * (δ / 4)) :=
        Finset.sum_le_sum fun k _ ↦ by
          have : 0 ≤ 2 / (N : ℝ) := div_nonneg zero_le_two (Nat.cast_nonneg N)
          nlinarith [hξ₁_gt k, hξ₂_lt k]
    _ = (∑ k : Fin N, (2 / (N : ℝ)) * (w₀ (ξ₁ k) - w₀ (ξ₂ k))) + δ / 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        congr 1; field_simp; ring
    _ ≤ δ := by linarith

private def tent (N : ℕ) (η : ℝ) (k : Fin N) (x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - gridPt N k.1) / η) ((gridPt N (k.1 + 1) - x) / η)))

@[fun_prop]
private lemma continuous_tent (N : ℕ) (η : ℝ) (k : Fin N) : Continuous (tent N η k) := by
  unfold tent; fun_prop

private lemma tent_nonneg (N : ℕ) (η : ℝ) (k : Fin N) (x : ℝ) : 0 ≤ tent N η k x := le_max_left 0 _

private lemma tent_le_one (N : ℕ) (η : ℝ) (k : Fin N) (x : ℝ) : tent N η k x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma tent_eq_zero_of_le {N : ℕ} {η : ℝ} (hη : 0 < η) {k : Fin N} {x : ℝ}
    (hx : x ≤ gridPt N k.1) : tent N η k x = 0 :=
  max_eq_left ((min_le_right 1 _).trans ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hη.le)))

private lemma tent_eq_zero_of_ge {N : ℕ} {η : ℝ} (hη : 0 < η) {k : Fin N} {x : ℝ}
    (hx : gridPt N (k.1 + 1) ≤ x) : tent N η k x = 0 :=
  max_eq_left ((min_le_right 1 _).trans ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hη.le)))

private lemma tent_eq_one_of_mem_plateau {N : ℕ} {η : ℝ} (hη : 0 < η) {k : Fin N} {x : ℝ}
    (hx₁ : gridPt N k.1 + η ≤ x) (hx₂ : x ≤ gridPt N (k.1 + 1) - η) : tent N η k x = 1 := by
  unfold tent; rw [min_eq_left (le_min ((le_div_iff₀ hη).mpr (by linarith))
    ((le_div_iff₀ hη).mpr (by linarith))), max_eq_right zero_le_one]

private lemma tent_sum_single {N : ℕ} {η : ℝ} (hη : 0 < η) (α : Fin N → ℝ) (k₀ : Fin N) {x : ℝ}
    (hx : x ∈ Ioo (gridPt N k₀.1) (gridPt N (k₀.1 + 1))) :
    (∑ k : Fin N, α k * tent N η k x) = α k₀ * tent N η k₀ x := by
  refine Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_) (by simp)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt
  · simp [tent_eq_zero_of_ge hη ((gridPt_mono (N := N) hlt).trans hx.1.le)]
  · simp [tent_eq_zero_of_le hη (hx.2.le.trans (gridPt_mono (N := N) hgt))]

private lemma tent_sum_zero_of_not_mem {N : ℕ} {η : ℝ} (hη : 0 < η) (α : Fin N → ℝ) {x : ℝ}
    (hex : ¬∃ k₀ : Fin N, x ∈ Ioo (gridPt N k₀.1) (gridPt N (k₀.1 + 1))) :
    (∑ k : Fin N, α k * tent N η k x) = 0 := by
  push Not at hex; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hle : x ≤ gridPt N k.1
  · simp [tent_eq_zero_of_le hη hle]
  · have hge : gridPt N (k.1 + 1) ≤ x := by
      by_contra hlt; exact hex k ⟨lt_of_not_ge hle, lt_of_not_ge hlt⟩
    simp [tent_eq_zero_of_ge hη hge]

private lemma exists_continuous_log_sandwich_L1 {w₀ : ℝ → ℝ} {c M : ℝ}
    (hc : 0 < c) (hw_bdd : ∀ x ∈ Icc (-1 : ℝ) 1, c ≤ w₀ x ∧ w₀ x ≤ M)
    (hw_riem : BoxIntegral.Integrable unitBox IntegrationParams.Riemann
      (fun x : Fin 1 → ℝ ↦ w₀ (x 0)) BoxAdditiveMap.volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ w_low w_high : ℝ → ℝ, Continuous w_low ∧ Continuous w_high ∧
      (∀ x : ℝ, c ≤ w_low x ∧ w_low x ≤ w_high x ∧ w_high x ≤ M) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, w_low x ≤ w₀ x ∧ w₀ x ≤ w_high x) ∧
      (∫ x in (-1 : ℝ)..1, (Real.log (w_high x) - Real.log (w_low x))) ≤ δ := by
  have hcM : c ≤ M := (hw_bdd 0 ⟨by norm_num, by norm_num⟩).1.trans
    (hw_bdd 0 ⟨by norm_num, by norm_num⟩).2
  obtain ⟨N, hN, hosc⟩ := exists_darboux_oscillation_le hw_riem (mul_pos hc (half_pos hδ))
  have hne : ∀ k : Fin N, (w₀ '' Icc (gridPt N k.1) (gridPt N (k.1 + 1))).Nonempty :=
    fun k ↦ ⟨w₀ (gridPt N k.1), gridPt N k.1, ⟨le_rfl, (gridPt_lt_succ hN k.1).le⟩, rfl⟩
  have hbddA : ∀ k : Fin N, BddAbove (w₀ '' Icc (gridPt N k.1) (gridPt N (k.1 + 1))) :=
    fun k ↦ ⟨M, fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ (hw_bdd x (gridIcc_subset hN k hx)).2⟩
  have hbddB : ∀ k : Fin N, BddBelow (w₀ '' Icc (gridPt N k.1) (gridPt N (k.1 + 1))) :=
    fun k ↦ ⟨c, fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ (hw_bdd x (gridIcc_subset hN k hx)).1⟩
  set u : Fin N → ℝ := fun k ↦ sSup (w₀ '' Icc (gridPt N k.1) (gridPt N (k.1 + 1)))
  set ℓ : Fin N → ℝ := fun k ↦ sInf (w₀ '' Icc (gridPt N k.1) (gridPt N (k.1 + 1)))
  have hc_le_ℓ : ∀ k : Fin N, c ≤ ℓ k := fun k ↦
    le_csInf (hne k) fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ (hw_bdd x (gridIcc_subset hN k hx)).1
  have hu_le_M : ∀ k : Fin N, u k ≤ M := fun k ↦
    csSup_le (hne k) fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ (hw_bdd x (gridIcc_subset hN k hx)).2
  have hℓ_le_u : ∀ k : Fin N, ℓ k ≤ u k := fun k ↦
    (csInf_le (hbddB k) ⟨gridPt N k.1, ⟨le_rfl, (gridPt_lt_succ hN k.1).le⟩, rfl⟩).trans
      (le_csSup (hbddA k) ⟨gridPt N k.1, ⟨le_rfl, (gridPt_lt_succ hN k.1).le⟩, rfl⟩)
  set K : ℝ := Real.log M - Real.log c
  have hK_nonneg : 0 ≤ K := sub_nonneg.mpr (Real.log_le_log hc hcM)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set η : ℝ := min (1 / (2 * (N : ℝ))) (δ / (4 * (N : ℝ) * (K + 1)))
  have hη_pos : 0 < η := lt_min (div_pos one_pos (mul_pos two_pos hN_pos))
    (div_pos hδ (mul_pos (mul_pos (by norm_num) hN_pos) (by linarith)))
  have hη_lt : η < 1 / (N : ℝ) := (min_le_left _ _).trans_lt
    ((div_lt_div_iff₀ (mul_pos two_pos hN_pos) hN_pos).mpr (by linarith))
  set w_low : ℝ → ℝ := fun x ↦ c + ∑ k : Fin N, (ℓ k - c) * tent N η k x
  set w_high : ℝ → ℝ := fun x ↦ M - ∑ k : Fin N, (M - u k) * tent N η k x
  have hcont_low : Continuous w_low := by fun_prop
  have hcont_high : Continuous w_high := by fun_prop
  have hbounds : ∀ x : ℝ, (c ≤ w_low x ∧ w_low x ≤ w_high x ∧ w_high x ≤ M) ∧
      (x ∈ Icc (-1 : ℝ) 1 → w_low x ≤ w₀ x ∧ w₀ x ≤ w_high x) := by
    intro x
    by_cases hex : ∃ k₀ : Fin N, x ∈ Ioo (gridPt N k₀.1) (gridPt N (k₀.1 + 1))
    · obtain ⟨k₀, hxk⟩ := hex
      simp only [w_low, w_high, tent_sum_single hη_pos _ k₀ hxk]
      have := tent_nonneg N η k₀ x; have := tent_le_one N η k₀ x
      have := hc_le_ℓ k₀; have := hu_le_M k₀; have := hℓ_le_u k₀
      have : ℓ k₀ ≤ w₀ x := csInf_le (hbddB k₀) ⟨x, ⟨hxk.1.le, hxk.2.le⟩, rfl⟩
      have : w₀ x ≤ u k₀ := le_csSup (hbddA k₀) ⟨x, ⟨hxk.1.le, hxk.2.le⟩, rfl⟩
      exact ⟨⟨by nlinarith, by nlinarith, by nlinarith⟩, fun _ ↦ ⟨by nlinarith, by nlinarith⟩⟩
    · simp only [w_low, w_high, tent_sum_zero_of_not_mem hη_pos _ hex, add_zero, sub_zero]
      exact ⟨⟨le_rfl, hcM, le_rfl⟩, fun hx ↦ hw_bdd x hx⟩
  set D : ℝ → ℝ := fun x ↦ Real.log (w_high x) - Real.log (w_low x)
  have hD_cont : Continuous D :=
    (hcont_high.log fun x ↦ (hc.trans_le ((hbounds x).1.1.trans (hbounds x).1.2.1)).ne').sub
      (hcont_low.log fun x ↦ (hc.trans_le (hbounds x).1.1).ne')
  have hD_le_K : ∀ x : ℝ, D x ≤ K := fun x ↦
    sub_le_sub (Real.log_le_log (hc.trans_le ((hbounds x).1.1.trans (hbounds x).1.2.1))
      (hbounds x).1.2.2) (Real.log_le_log hc (hbounds x).1.1)
  have hsub_int : ∀ k : Fin N, (∫ x in (gridPt N k.1)..(gridPt N (k.1 + 1)), D x) ≤
      (2 / (N : ℝ)) * ((u k - ℓ k) / c) + 2 * K * η := by
    intro k
    set a := gridPt N k.1; set b := gridPt N (k.1 + 1)
    have hab : b - a = 2 / (N : ℝ) := gridPt_sub_gridPt N k.1
    have hmid : a + η < b - η := by
      have : 2 * η < 2 * (1 / (N : ℝ)) := mul_lt_mul_of_pos_left hη_lt two_pos
      linarith [show 2 * (1 / (N : ℝ)) = 2 / (N : ℝ) by ring]
    have hint1 := hD_cont.intervalIntegrable (μ := volume) a (a + η)
    have hint2 := hD_cont.intervalIntegrable (μ := volume) (a + η) (b - η)
    have hint3 := hD_cont.intervalIntegrable (μ := volume) (b - η) b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hK_seg : ∀ {p q : ℝ}, p ≤ q → (∫ x in p..q, D x) ≤ K * (q - p) := fun hpq ↦
      (intervalIntegral.integral_mono_on hpq (hD_cont.intervalIntegrable (μ := volume) _ _)
        intervalIntegrable_const fun x _ ↦ hD_le_K x).trans_eq (by simp [mul_comm])
    have hplat : ∀ x ∈ Icc (a + η) (b - η), D x ≤ (u k - ℓ k) / c := fun x hx ↦ by
      have hx_oo : x ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have ht1 := tent_eq_one_of_mem_plateau hη_pos hx.1 hx.2
      have hℓ_pos : 0 < ℓ k := hc.trans_le (hc_le_ℓ k)
      have hu_pos : 0 < u k := hℓ_pos.trans_le (hℓ_le_u k)
      calc D x = Real.log (u k / ℓ k) := by
              simp [D, w_low, w_high, tent_sum_single hη_pos _ k hx_oo, ht1,
                (Real.log_div hu_pos.ne' hℓ_pos.ne').symm]
        _ ≤ u k / ℓ k - 1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hℓ_pos)
        _ = (u k - ℓ k) / ℓ k := by rw [sub_div, div_self hℓ_pos.ne']
        _ ≤ (u k - ℓ k) / c :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr (hℓ_le_u k)) hc (hc_le_ℓ k)
    have hI2 : (∫ x in (a + η)..(b - η), D x) ≤ (2 / (N : ℝ)) * ((u k - ℓ k) / c) := by
      calc (∫ x in (a + η)..(b - η), D x)
          ≤ ∫ _ in (a + η)..(b - η), (u k - ℓ k) / c :=
            intervalIntegral.integral_mono_on hmid.le hint2 intervalIntegrable_const hplat
        _ = ((b - η) - (a + η)) * ((u k - ℓ k) / c) := by simp; ring
        _ ≤ (2 / (N : ℝ)) * ((u k - ℓ k) / c) := mul_le_mul_of_nonneg_right (by linarith)
              (div_nonneg (sub_nonneg.mpr (hℓ_le_u k)) hc.le)
    have h1 := hK_seg (by linarith : a ≤ a + η); have h3 := hK_seg (by linarith : b - η ≤ b)
    nlinarith
  refine ⟨w_low, w_high, hcont_low, hcont_high, fun x ↦ (hbounds x).1, fun x hx ↦ (hbounds x).2 hx,
    ?_⟩
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (a := gridPt N) (n := N)
    (μ := volume) (f := D) (fun k _ ↦ hD_cont.intervalIntegrable (μ := volume) _ _)
  rw [gridPt_zero, gridPt_self hN] at hsum_adj
  rw [← hsum_adj, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in gridPt N k..gridPt N (k + 1), D x)]
  calc ∑ k : Fin N, (∫ x in (gridPt N k.1)..(gridPt N (k.1 + 1)), D x)
      ≤ ∑ k : Fin N, ((2 / (N : ℝ)) * ((u k - ℓ k) / c) + 2 * K * η) :=
        Finset.sum_le_sum fun k _ ↦ hsub_int k
    _ = (1 / c) * (∑ k : Fin N, (2 / (N : ℝ)) * (u k - ℓ k)) + (N : ℝ) * (2 * K * η) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ δ / 2 + δ / 2 := add_le_add (by rw [one_div_mul_eq_div, div_le_iff₀' hc]; exact hosc) (by
        have hden : 0 < 4 * (N : ℝ) * (K + 1) :=
          mul_pos (mul_pos (by norm_num) hN_pos) (by linarith)
        have h1 : η ≤ δ / (4 * (N : ℝ) * (K + 1)) := min_le_right _ _
        have h2 : 4 * (N : ℝ) * (K + 1) * η ≤ δ := (le_div_iff₀' hden).mp h1
        nlinarith)
    _ = δ := add_halves δ

private lemma intervalIntegrable_div_sqrt_of_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun x : ℝ ↦ f x / √(1 - x ^ 2)) volume a b := by
  have hf_uIcc : ContinuousOn f (uIcc (-1 : ℝ) 1) := by rwa [uIcc_of_le (by norm_num)]
  have hfull := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul
    hf_uIcc
  rw [show (fun x : ℝ ↦ f x * √((1 - x ^ 2)⁻¹)) = fun x : ℝ ↦ f x / √(1 - x ^ 2) from
    _root_.funext fun _ ↦ by rw [Real.sqrt_inv, div_eq_mul_inv]] at hfull
  refine hfull.mono_set ?_
  rw [uIcc_of_le hab, uIcc_of_le (by norm_num)]
  exact Icc_subset_Icc ha hb

private lemma exists_tail_integral_div_sqrt_le {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧
      K * (∫ x in (-1 : ℝ)..(-1 + τ), 1 / √(1 - x ^ 2)) ≤ ε / 4 ∧
      K * (∫ x in (1 - τ)..1, 1 / √(1 - x ^ 2)) ≤ ε / 4 := by
  have hinv_int : IntervalIntegrable (fun x : ℝ ↦ 1 / √(1 - x ^ 2)) volume (-1) 1 :=
    intervalIntegrable_div_sqrt_of_continuousOn le_rfl le_rfl (by norm_num) continuousOn_const
  have hinv_on : IntegrableOn (fun x : ℝ ↦ 1 / √(1 - x ^ 2)) (uIcc (-1 : ℝ) 1) volume := by
    rw [uIcc_of_le (by norm_num)]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hinv_int
  have hprim_cont : ContinuousOn (fun t : ℝ ↦ ∫ x in (-1 : ℝ)..t, 1 / √(1 - x ^ 2))
      (Icc (-1 : ℝ) 1) := by
    simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
      intervalIntegral.continuousOn_primitive_interval hinv_on
  have hlim := Metric.continuousWithinAt_iff.mp
    (hprim_cont.continuousWithinAt (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Icc (-1) 1))
  obtain ⟨r_ball, hr_ball_pos, hr_ball⟩ :=
    hlim (ε / (4 * (K + 1))) (div_pos hε (mul_pos (by norm_num) (by linarith)))
  set τ : ℝ := min (1 / 2) (r_ball / 2)
  have hτ_pos : 0 < τ := lt_min (by norm_num) (half_pos hr_ball_pos)
  have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
  have hdist_τ : dist (-1 + τ) (-1 : ℝ) < r_ball := by
    rw [Real.dist_eq, show (-1 + τ) - (-1) = τ by ring, abs_of_pos hτ_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr_ball_pos)
  have htail_lt : (∫ x in (-1 : ℝ)..(-1 + τ), 1 / √(1 - x ^ 2)) < ε / (4 * (K + 1)) := by
    have hb := hr_ball ⟨by linarith, by linarith⟩ hdist_τ
    rw [intervalIntegral.integral_same, dist_zero_right, Real.norm_eq_abs] at hb
    exact (le_abs_self _).trans_lt hb
  have htail_K : K * (∫ x in (-1 : ℝ)..(-1 + τ), 1 / √(1 - x ^ 2)) ≤ ε / 4 := by
    have hnonneg : 0 ≤ ∫ x in (-1 : ℝ)..(-1 + τ), 1 / √(1 - x ^ 2) :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
    have h1 : (K + 1) * (∫ x in (-1 : ℝ)..(-1 + τ), 1 / √(1 - x ^ 2)) ≤ ε / 4 :=
      ((lt_div_iff₀' (by linarith : 0 < K + 1)).mp
        (show _ < (ε / 4) / (K + 1) by rwa [div_div])).le
    nlinarith
  have hrtail_eq : (∫ x in (1 - τ)..1, 1 / √(1 - x ^ 2)) =
      ∫ x in (-1 : ℝ)..(-1 + τ), 1 / √(1 - x ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -1) (b := -1 + τ)
      (f := fun x : ℝ ↦ 1 / √(1 - x ^ 2))
    rw [show -(-1 + τ) = 1 - τ by ring, neg_neg] at hcomp
    simpa using hcomp.symm
  exact ⟨τ, hτ_pos, hτ_le_half, htail_K, hrtail_eq ▸ htail_K⟩

/-- **Continuous sandwich approximation for bounded positive Riemann-integrable weights**:
given `w₀ : ℝ → ℝ` bounded between `0 < c` and `M` on `[-1, 1]` and Riemann integrable on
`(-1, 1]`, for every `ε > 0` there exist continuous functions `w_low, w_high` on `[-1, 1]`
satisfying `c ≤ w_low ≤ w₀ ≤ w_high ≤ M` on `[-1, 1]` whose Chebyshev logarithmic integrals differ
by at most `ε`. -/
theorem exists_continuousOn_sandwich_of_riemannIntegrable {w₀ : ℝ → ℝ} {c M : ℝ}
    (hc : 0 < c) (hw_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, c ≤ w₀ x ∧ w₀ x ≤ M)
    (hw_riem : BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox (-1) 1 (by norm_num))
      BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ w₀ (x 0))
      BoxIntegral.BoxAdditiveMap.volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w_low w_high : ℝ → ℝ,
      ContinuousOn w_low (Set.Icc (-1 : ℝ) 1) ∧
      ContinuousOn w_high (Set.Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, c ≤ w_low x ∧ w_low x ≤ w₀ x ∧ w₀ x ≤ w_high x ∧ w_high x ≤ M) ∧
      (∫ x in (-1 : ℝ)..1, Real.log (w_high x) / Real.sqrt (1 - x ^ 2)) -
        (∫ x in (-1 : ℝ)..1, Real.log (w_low x) / Real.sqrt (1 - x ^ 2)) ≤ ε := by
  have hcM : c ≤ M := (hw_bdd 0 ⟨by norm_num, by norm_num⟩).1.trans
    (hw_bdd 0 ⟨by norm_num, by norm_num⟩).2
  set K : ℝ := Real.log M - Real.log c
  obtain ⟨τ, hτ_pos, hτ_le_half, htail_L, htail_R⟩ :=
    exists_tail_integral_div_sqrt_le (sub_nonneg.mpr (Real.log_le_log hc hcM)) hε
  set S : ℝ := 1 / √τ
  have hS_pos : 0 < S := div_pos one_pos (Real.sqrt_pos.mpr hτ_pos)
  obtain ⟨w_low, w_high, hcont_low, hcont_high, hall_bounds, hIcc_sand, hL1⟩ :=
    exists_continuous_log_sandwich_L1 hc hw_bdd hw_riem (div_pos hε (mul_pos two_pos hS_pos))
  refine ⟨w_low, w_high, hcont_low.continuousOn, hcont_high.continuousOn, fun x hx ↦
    ⟨(hall_bounds x).1, (hIcc_sand x hx).1, (hIcc_sand x hx).2, (hall_bounds x).2.2⟩, ?_⟩
  set D : ℝ → ℝ := fun x ↦ Real.log (w_high x) - Real.log (w_low x)
  have hD_cont : Continuous D :=
    (hcont_high.log fun x ↦ (hc.trans_le ((hall_bounds x).1.trans (hall_bounds x).2.1)).ne').sub
      (hcont_low.log fun x ↦ (hc.trans_le (hall_bounds x).1).ne')
  have hD_nonneg : ∀ x : ℝ, 0 ≤ D x := fun x ↦
    sub_nonneg.mpr (Real.log_le_log (hc.trans_le (hall_bounds x).1) (hall_bounds x).2.1)
  have hD_le_K : ∀ x : ℝ, D x ≤ K := fun x ↦
    sub_le_sub (Real.log_le_log (hc.trans_le ((hall_bounds x).1.trans (hall_bounds x).2.1))
      (hall_bounds x).2.2) (Real.log_le_log hc (hall_bounds x).1)
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_div_sqrt_of_continuousOn le_rfl le_rfl (by norm_num)
      (hcont_high.log fun x ↦
        (hc.trans_le ((hall_bounds x).1.trans (hall_bounds x).2.1)).ne').continuousOn)
    (intervalIntegrable_div_sqrt_of_continuousOn le_rfl le_rfl (by norm_num)
      (hcont_low.log fun x ↦ (hc.trans_le (hall_bounds x).1).ne').continuousOn),
    show (fun x : ℝ ↦ Real.log (w_high x) / √(1 - x ^ 2) - Real.log (w_low x) / √(1 - x ^ 2)) =
      fun x : ℝ ↦ D x / √(1 - x ^ 2) from _root_.funext fun _ ↦ (sub_div _ _ _).symm]
  have hint_g1 := intervalIntegrable_div_sqrt_of_continuousOn (a := -1) (b := -1 + τ) le_rfl
    (by linarith) (by linarith) hD_cont.continuousOn
  have hint_g2 := intervalIntegrable_div_sqrt_of_continuousOn (a := -1 + τ) (b := 1 - τ)
    (by linarith) (by linarith) (by linarith) hD_cont.continuousOn
  have hint_g3 := intervalIntegrable_div_sqrt_of_continuousOn (a := 1 - τ) (b := 1) (by linarith)
    le_rfl (by linarith) hD_cont.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_g1.trans hint_g2) hint_g3,
    ← intervalIntegral.integral_add_adjacent_intervals hint_g1 hint_g2]
  have htail_le : ∀ {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b),
      (∫ x in a..b, D x / √(1 - x ^ 2)) ≤ K * ∫ x in a..b, 1 / √(1 - x ^ 2) := fun ha hb hab ↦ by
    refine (intervalIntegral.integral_mono_on hab
      (intervalIntegrable_div_sqrt_of_continuousOn ha hb hab hD_cont.continuousOn)
      (intervalIntegrable_div_sqrt_of_continuousOn ha hb hab (continuousOn_const (c := K)))
      fun x _ ↦ div_le_div_of_nonneg_right (hD_le_K x) (Real.sqrt_nonneg _)).trans_eq ?_
    simp_rw [show ∀ x : ℝ, K / √(1 - x ^ 2) = K * (1 / √(1 - x ^ 2)) from fun _ ↦ by ring]
    exact intervalIntegral.integral_const_mul K _
  have hmid_bound : (∫ x in (-1 + τ)..(1 - τ), D x / √(1 - x ^ 2)) ≤ ε / 2 := by
    have hpt : ∀ x ∈ Icc (-1 + τ) (1 - τ), D x / √(1 - x ^ 2) ≤ S * D x := fun x hx ↦ by
      rw [show S * D x = D x / √τ by simp [S, div_eq_inv_mul]]
      exact div_le_div_of_nonneg_left (hD_nonneg x) (Real.sqrt_pos.mpr hτ_pos)
        (Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2, hτ_le_half]))
    have hD_mid : (∫ x in (-1 + τ)..(1 - τ), D x) ≤ ∫ x in (-1 : ℝ)..1, D x := by
      have hd1 := hD_cont.intervalIntegrable (μ := volume) (-1) (-1 + τ)
      have hd2 := hD_cont.intervalIntegrable (μ := volume) (-1 + τ) (1 - τ)
      have hd3 := hD_cont.intervalIntegrable (μ := volume) (1 - τ) 1
      rw [← intervalIntegral.integral_add_adjacent_intervals (hd1.trans hd2) hd3,
        ← intervalIntegral.integral_add_adjacent_intervals hd1 hd2]
      linarith [intervalIntegral.integral_nonneg (μ := volume) (by linarith : (-1 : ℝ) ≤ -1 + τ)
        fun x _ ↦ hD_nonneg x, intervalIntegral.integral_nonneg (μ := volume)
          (by linarith : (1 : ℝ) - τ ≤ 1) fun x _ ↦ hD_nonneg x]
    calc (∫ x in (-1 + τ)..(1 - τ), D x / √(1 - x ^ 2))
        ≤ ∫ x in (-1 + τ)..(1 - τ), S * D x := intervalIntegral.integral_mono_on (by linarith)
            hint_g2 ((hD_cont.intervalIntegrable (μ := volume) _ _).const_mul S) hpt
      _ = S * ∫ x in (-1 + τ)..(1 - τ), D x := intervalIntegral.integral_const_mul S _
      _ ≤ S * (ε / (2 * S)) := mul_le_mul_of_nonneg_left (hD_mid.trans hL1) hS_pos.le
      _ = ε / 2 := by have := hS_pos.ne'; field_simp
  linarith [(htail_le le_rfl (by linarith) (by linarith)).trans htail_L,
    (htail_le (by linarith) le_rfl (by linarith)).trans htail_R]

/-- If `w₀ : ℝ → ℝ` is bounded between `0 < c` and `M` on `[-1, 1]` and Riemann integrable on
`(-1, 1]`, then `x ↦ log (w₀ x) / √(1 - x ^ 2)` is interval integrable on `[-1, 1]`. -/
theorem intervalIntegrable_log_div_sqrt_of_riemannIntegrable {w₀ : ℝ → ℝ} {c M : ℝ}
    (hc : 0 < c) (hw_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, c ≤ w₀ x ∧ w₀ x ≤ M)
    (hw_riem : BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox (-1) 1 (by norm_num))
      BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ w₀ (x 0))
      BoxIntegral.BoxAdditiveMap.volume) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (w₀ x) / Real.sqrt (1 - x ^ 2))
      MeasureTheory.volume (-1) 1 := by
  choose wl wh hwl_cont hwh_cont hall hsand hL1 using
    fun n : ℕ ↦ exists_continuous_log_sandwich_L1 hc hw_bdd hw_riem
      (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  set a : ℕ → ℝ → ℝ := fun n x ↦ Real.log (wl n x)
  set b : ℕ → ℝ → ℝ := fun n x ↦ Real.log (wh n x)
  have ha_cont : ∀ n, Continuous (a n) := fun n ↦
    (hwl_cont n).log fun x ↦ (hc.trans_le (hall n x).1).ne'
  have hb_cont : ∀ n, Continuous (b n) := fun n ↦
    (hwh_cont n).log fun x ↦ (hc.trans_le ((hall n x).1.trans (hall n x).2.1)).ne'
  have ha_bdd : ∀ x : ℝ, BddAbove (range fun n ↦ a n x) := fun x ↦
    ⟨Real.log M, fun _ ⟨n, hn⟩ ↦ hn ▸ Real.log_le_log (hc.trans_le (hall n x).1)
      ((hall n x).2.1.trans (hall n x).2.2)⟩
  have hb_bdd : ∀ x : ℝ, BddBelow (range fun n ↦ b n x) := fun x ↦
    ⟨Real.log c, fun _ ⟨n, hn⟩ ↦ hn ▸ Real.log_le_log hc
      ((hall n x).1.trans (hall n x).2.1)⟩
  set A : ℝ → ℝ := fun x ↦ ⨆ n : ℕ, a n x
  set B : ℝ → ℝ := fun x ↦ ⨅ n : ℕ, b n x
  have hA_meas : Measurable A := .iSup fun n ↦ (ha_cont n).measurable
  have hB_meas : Measurable B := .iInf fun n ↦ (hb_cont n).measurable
  have hA_le_log : ∀ x ∈ Icc (-1 : ℝ) 1, A x ≤ Real.log (w₀ x) := fun x hx ↦
    ciSup_le fun n ↦ Real.log_le_log (hc.trans_le (hall n x).1) (hsand n x hx).1
  have hlog_le_B : ∀ x ∈ Icc (-1 : ℝ) 1, Real.log (w₀ x) ≤ B x := fun x hx ↦
    le_ciInf fun n ↦ Real.log_le_log (hc.trans_le (hw_bdd x hx).1) (hsand n x hx).2
  have hBA_nonneg : ∀ x ∈ Ioc (-1 : ℝ) 1, 0 ≤ B x - A x := fun x hx ↦
    sub_nonneg.mpr ((hA_le_log x (Ioc_subset_Icc_self hx)).trans
      (hlog_le_B x (Ioc_subset_Icc_self hx)))
  have hBA_int : IntegrableOn (fun x ↦ B x - A x) (Ioc (-1 : ℝ) 1) volume := by
    refine (intervalIntegrable_const (c := Real.log M - Real.log c) (μ := volume)
      (a := -1) (b := 1)).1.mono' (hB_meas.sub hA_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hBA_nonneg x hx)]
    have hA0 := (Real.log_le_log hc (hall 0 x).1).trans (le_ciSup (ha_bdd x) 0)
    have hB0 := (ciInf_le (hb_bdd x) 0).trans
      (Real.log_le_log (hc.trans_le ((hall 0 x).1.trans (hall 0 x).2.1)) (hall 0 x).2.2)
    linarith
  have hint_zero : (∫ x in Ioc (-1 : ℝ) 1, (B x - A x)) = 0 := by
    have hge : 0 ≤ ∫ x in Ioc (-1 : ℝ) 1, (B x - A x) :=
      setIntegral_nonneg measurableSet_Ioc hBA_nonneg
    have hle_n : ∀ n : ℕ, (∫ x in Ioc (-1 : ℝ) 1, (B x - A x)) ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hbn_int := ((hb_cont n).sub (ha_cont n)).intervalIntegrable (μ := volume) (-1) 1
      calc (∫ x in Ioc (-1 : ℝ) 1, (B x - A x))
          ≤ ∫ x in Ioc (-1 : ℝ) 1, (b n x - a n x) :=
            setIntegral_mono_on hBA_int hbn_int.1 measurableSet_Ioc fun x _ ↦
              sub_le_sub (ciInf_le (hb_bdd x) n) (le_ciSup (ha_bdd x) n)
        _ = ∫ x in (-1 : ℝ)..1, (b n x - a n x) :=
            (intervalIntegral.integral_of_le (by norm_num)).symm
        _ ≤ 1 / ((n : ℝ) + 1) := hL1 n
    by_contra hne
    have hpos : 0 < ∫ x in Ioc (-1 : ℝ) 1, (B x - A x) := lt_of_le_of_ne hge (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ∫ x in Ioc (-1 : ℝ) 1, (B x - A x))
    have hlt : 1 / ((n : ℝ) + 1) < ∫ x in Ioc (-1 : ℝ) 1, (B x - A x) := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ hpos).mp hn]
    linarith [hle_n n]
  have hae_zero : ∀ᵐ x ∂volume.restrict (Ioc (-1 : ℝ) 1), B x - A x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono hBA_nonneg) hBA_int).mp hint_zero
  have hlog_meas : AEStronglyMeasurable (fun x ↦ Real.log (w₀ x))
      (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    hA_meas.aestronglyMeasurable.congr (by
      filter_upwards [hae_zero, ae_restrict_mem measurableSet_Ioc] with x hx0 hx
      linarith [hA_le_log x (Ioc_subset_Icc_self hx), hlog_le_B x (Ioc_subset_Icc_self hx)])
  set C₀ : ℝ := |Real.log c| + |Real.log M|
  have hdom : IntegrableOn (fun x : ℝ ↦ C₀ / √(1 - x ^ 2)) (Ioc (-1 : ℝ) 1) volume :=
    (intervalIntegrable_div_sqrt_of_continuousOn le_rfl le_rfl (by norm_num)
      (continuousOn_const (c := C₀))).1
  have hsqrt_meas : Measurable fun x : ℝ ↦ (√(1 - x ^ 2))⁻¹ := by fun_prop
  have hquot_meas : AEStronglyMeasurable (fun x ↦ Real.log (w₀ x) / √(1 - x ^ 2))
      (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    have hmul : AEStronglyMeasurable (fun x ↦ Real.log (w₀ x) * (√(1 - x ^ 2))⁻¹)
        (volume.restrict (Ioc (-1 : ℝ) 1)) := hlog_meas.mul hsqrt_meas.aestronglyMeasurable
    simpa only [div_eq_mul_inv] using hmul
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  refine hdom.mono' hquot_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hwb := hw_bdd x (Ioc_subset_Icc_self hx)
  have habs_log : |Real.log (w₀ x)| ≤ C₀ := abs_le.mpr
    ⟨by linarith [Real.log_le_log hc hwb.1, neg_le_abs (Real.log c), abs_nonneg (Real.log M)],
      by linarith [Real.log_le_log (hc.trans_le hwb.1) hwb.2, le_abs_self (Real.log M),
        abs_nonneg (Real.log c)]⟩
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right habs_log (Real.sqrt_nonneg _)

private lemma ae_log_generalBernsteinWeight_div_sqrt {m : ℕ} (b s : Fin m → ℝ)
    {w₀ : ℝ → ℝ} {c M : ℝ} (hc : 0 < c)
    (hw_bdd : ∀ x ∈ Icc (-1 : ℝ) 1, c ≤ w₀ x ∧ w₀ x ≤ M) :
    ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 1 →
      Real.log (w₀ x * ∏ k : Fin m, |x - b k| ^ s k) / √(1 - x ^ 2) =
        Real.log (w₀ x) / √(1 - x ^ 2) +
          ∑ k : Fin m, s k * (Real.log |x - b k| / √(1 - x ^ 2)) := by
  have hne : ∀ᵐ x ∂volume, x ∉ range b := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬a ∉ range b} = range b := by ext x; simp
    rw [hset]; exact (Set.finite_range b).measure_zero volume
  filter_upwards [hne] with x hx_not_mem hx_uIoc
  rw [uIoc_of_le (by norm_num)] at hx_uIoc
  have hw_pos : 0 < w₀ x := hc.trans_le (hw_bdd x (Ioc_subset_Icc_self hx_uIoc)).1
  have hfac_pos : ∀ k : Fin m, 0 < |x - b k| := fun k ↦
    abs_pos.mpr (sub_ne_zero.mpr fun hEq ↦ hx_not_mem ⟨k, hEq.symm⟩)
  have hrpow_pos : ∀ k : Fin m, 0 < |x - b k| ^ s k := fun k ↦
    Real.rpow_pos_of_pos (hfac_pos k) (s k)
  rw [Real.log_mul hw_pos.ne' (Finset.prod_pos fun k _ ↦ hrpow_pos k).ne',
    Real.log_prod fun k _ ↦ (hrpow_pos k).ne', add_div, Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.log_rpow (hfac_pos k), mul_div_assoc]

private lemma intervalIntegrable_sum_log_abs_sub {m : ℕ} (b s : Fin m → ℝ)
    (hb : ∀ k, b k ∈ Icc (-1 : ℝ) 1) :
    IntervalIntegrable (fun x : ℝ ↦ ∑ k : Fin m, s k * (Real.log |x - b k| / √(1 - x ^ 2)))
      volume (-1) 1 := by
  have h := IntervalIntegrable.sum Finset.univ fun k _ ↦
    (Real.intervalIntegrable_log_abs_sub_div_sqrt (hb k)).const_mul (s k)
  have hfun : (∑ k : Fin m, fun x : ℝ ↦ s k * (Real.log |x - b k| / √(1 - x ^ 2))) =
      fun x : ℝ ↦ ∑ k : Fin m, s k * (Real.log |x - b k| / √(1 - x ^ 2)) := by
    ext x; exact Finset.sum_apply x Finset.univ _
  rwa [hfun] at h

/-- **Chebyshev logarithmic interval integrability for general Bernstein weights**:
for `b k ∈ [-1, 1]`, `s k : ℝ`, and `w₀` bounded between `0 < c` and `M` on `[-1, 1]` and Riemann
integrable on `(-1, 1]`, `x ↦ log (w₀ x * ∏ k, |x - b k| ^ s k) / √(1 - x ^ 2)` is interval
integrable on `[-1, 1]`. -/
theorem intervalIntegrable_log_generalBernsteinWeight_div_sqrt {m : ℕ}
    (b s : Fin m → ℝ) (hb : ∀ k, b k ∈ Set.Icc (-1 : ℝ) 1) {w₀ : ℝ → ℝ} {c M : ℝ}
    (hc : 0 < c) (hw_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, c ≤ w₀ x ∧ w₀ x ≤ M)
    (hw_riem : BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox (-1) 1 (by norm_num))
      BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ w₀ (x 0))
      BoxIntegral.BoxAdditiveMap.volume) :
    IntervalIntegrable
      (fun x : ℝ ↦ Real.log (w₀ x * ∏ k : Fin m, |x - b k| ^ s k) / Real.sqrt (1 - x ^ 2))
      MeasureTheory.volume (-1) 1 := by
  refine ((intervalIntegrable_log_div_sqrt_of_riemannIntegrable hc hw_bdd hw_riem).add
    (intervalIntegrable_sum_log_abs_sub b s hb)).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_log_generalBernsteinWeight_div_sqrt b s hc hw_bdd] with x hx hmem
  exact (hx hmem).symm

/-- **Szegő's logarithmic geometric-mean integral for general Bernstein weights**:
`(1 / π) * ∫ x in (-1)..1, log (w₀ x * ∏ k, |x - b k| ^ s k) / √(1 - x ^ 2)` equals
`(1 / π) * ∫ x in (-1)..1, log (w₀ x) / √(1 - x ^ 2) - (∑ k, s k) * log 2`. -/
theorem integral_log_generalBernsteinWeight_div_sqrt {m : ℕ}
    (b s : Fin m → ℝ) (hb : ∀ k, b k ∈ Set.Icc (-1 : ℝ) 1) {w₀ : ℝ → ℝ} {c M : ℝ}
    (hc : 0 < c) (hw_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, c ≤ w₀ x ∧ w₀ x ≤ M)
    (hw_riem : BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox (-1) 1 (by norm_num))
      BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ ↦ w₀ (x 0))
      BoxIntegral.BoxAdditiveMap.volume) :
    (1 / Real.pi) * (∫ x in (-1 : ℝ)..1,
        Real.log (w₀ x * ∏ k : Fin m, |x - b k| ^ s k) / Real.sqrt (1 - x ^ 2)) =
      (1 / Real.pi) * (∫ x in (-1 : ℝ)..1, Real.log (w₀ x) / Real.sqrt (1 - x ^ 2)) -
        (∑ k : Fin m, s k) * Real.log 2 := by
  have hint_w₀ := intervalIntegrable_log_div_sqrt_of_riemannIntegrable hc hw_bdd hw_riem
  have hint_k : ∀ k : Fin m, IntervalIntegrable
      (fun x : ℝ ↦ s k * (Real.log |x - b k| / √(1 - x ^ 2))) volume (-1) 1 :=
    fun k ↦ (Real.intervalIntegrable_log_abs_sub_div_sqrt (hb k)).const_mul (s k)
  rw [intervalIntegral.integral_congr_ae (ae_log_generalBernsteinWeight_div_sqrt b s hc hw_bdd),
    intervalIntegral.integral_add hint_w₀ (intervalIntegrable_sum_log_abs_sub b s hb),
    intervalIntegral.integral_finsetSum fun k _ ↦ hint_k k]
  have hsum_eval : (∑ k : Fin m, ∫ x in (-1 : ℝ)..1,
      s k * (Real.log |x - b k| / √(1 - x ^ 2))) =
      ∑ k : Fin m, s k * (-Real.pi * Real.log 2) := Finset.sum_congr rfl fun k _ ↦ by
    rw [intervalIntegral.integral_const_mul, Real.integral_log_abs_sub_div_sqrt (hb k)]
  rw [hsum_eval, ← Finset.sum_mul]; have := Real.pi_ne_zero; field_simp; ring

/-- The discontinuous step function `x ↦ if x 0 ≤ 0 then a₁ else a₂` is Riemann integrable on
`(-1, 1]`. -/
theorem riemannIntegrable_step_zero (a₁ a₂ : ℝ) :
    BoxIntegral.Integrable (TauCeti.BoxIntegral.intervalBox (-1) 1 (by norm_num))
      BoxIntegral.IntegrationParams.Riemann
      (fun x : Fin 1 → ℝ ↦ if x 0 ≤ 0 then a₁ else a₂)
      BoxIntegral.BoxAdditiveMap.volume := by
  set f : (Fin 1 → ℝ) → ℝ := fun x ↦ if x 0 ≤ 0 then a₁ else a₂
  change BoxIntegral.Integrable unitBox IntegrationParams.Riemann f
    (volume : Measure (Fin 1 → ℝ)).toBoxAdditive.toSMul
  refine BoxIntegral.integrable_of_bounded_and_ae_continuous (E := ℝ) IntegrationParams.Riemann
    ⟨max |a₁| |a₂|, fun x _ ↦ ?_⟩ (volume : Measure (Fin 1 → ℝ)) ?_
  · simp only [f, Real.norm_eq_abs]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  · have hzero : (volume : Measure (Fin 1 → ℝ)) {(0 : Fin 1 → ℝ)} = 0 := by
      have hvp := volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)
      have hpre : (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ) ⁻¹' {(0 : ℝ)} = {(0 : Fin 1 → ℝ)} :=
        Set.ext fun x ↦ ⟨fun h ↦ _root_.funext fun i ↦ Fin.eq_zero i ▸ h, fun h ↦ congrFun h 0⟩
      rw [← hpre, hvp.measure_preimage (MeasurableSet.singleton (0 : ℝ)).nullMeasurableSet]
      exact measure_singleton 0
    have hae : ∀ᵐ x : Fin 1 → ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff, show {x : Fin 1 → ℝ | ¬x ≠ 0} = {(0 : Fin 1 → ℝ)} from Set.ext fun _ ↦ by simp]
      exact hzero
    filter_upwards [hae] with x hx
    rcases lt_or_gt_of_ne (fun h0 : x 0 = 0 ↦
      hx (_root_.funext fun i ↦ by rw [Fin.eq_zero i, Pi.zero_apply]; exact h0)) with hlt | hgt
    · exact (continuousAt_const (y := a₁)).congr (Filter.eventuallyEq_of_mem
        ((isOpen_lt (continuous_apply 0) continuous_const).mem_nhds (x := x) hlt)
        fun y (hy : y 0 < 0) ↦ by simp [f, le_of_lt hy])
    · exact (continuousAt_const (y := a₂)).congr (Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (x := x) hgt)
        fun y (hy : 0 < y 0) ↦ by simp [f, not_le.mpr hy])

end Polynomial

end
