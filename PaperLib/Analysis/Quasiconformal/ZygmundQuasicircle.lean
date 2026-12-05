module

public import PaperLib.Analysis.FunctionalSpaces.ZygmundClass
public import PaperLib.Analysis.Quasiconformal.Quasisymmetric

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Quasicircle Theorem for Graphs of Zygmund Functions

This module proves that the planar graph $\Gamma_f = \{x + i f(x) : x \in \mathbb{R}\}$ of any
Zygmund function $f \in \Lambda_*(\mathbb{R})$ is an unbounded quasicircle in $\mathbb{C}$ via an
explicit elementary $C^1$-off-$\mathbb{R}$ quasiconformal homeomorphism constructed from a compactly
supported polynomial mollifier.

## Main declarations

* `Complex.isQuasicircleUnbounded_graph_of_isZygmund`: the graph
  `Set.range (fun x : ℝ ↦ (x : ℂ) + (f x : ℂ) * I)` of every Zygmund function `f : ℝ → ℝ` is an
  unbounded quasicircle.
* `Complex.isQuasicircleUnbounded_graphSet_of_isZygmund`: equivalent set-builder formulation for
  `{z : ℂ | z.im = f z.re}`.
* `Complex.isQuasicircleUnbounded_graph_abs`: concrete non-smooth positive witness showing that the
  graph of `abs : ℝ → ℝ` is an unbounded quasicircle.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

section ZygmundQuasicircle

/-! ### 1. Explicit `C^2` compactly supported even polynomial kernel -/

/-- Compactly supported even `C²` polynomial mollifier kernel on `[-1, 1]`. -/
private noncomputable def mollK (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3 else 0

/-- First derivative of `mollK`. -/
private noncomputable def mollK1 (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (-105 / 16 : ℝ) * t * (1 - t ^ 2) ^ 2 else 0

/-- Second derivative of `mollK`. -/
private noncomputable def mollK2 (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (-105 / 16 : ℝ) * (1 - 5 * t ^ 2) * (1 - t ^ 2) else 0

/-- Scale-derivative kernel `-mollK t - t * mollK1 t`. -/
private noncomputable def mollKS (t : ℝ) : ℝ := -mollK t - t * mollK1 t

/-- Mixed spatial-scale derivative kernel `-2 * mollK1 t - t * mollK2 t`. -/
private noncomputable def mollKXS (t : ℝ) : ℝ := -2 * mollK1 t - t * mollK2 t

private lemma mollK_parity (t : ℝ) :
    mollK (-t) = mollK t ∧ mollK2 (-t) = mollK2 t ∧ mollKS (-t) = mollKS t :=
  ⟨by simp only [mollK, abs_neg, neg_sq], by simp only [mollK2, abs_neg, neg_sq],
    by simp only [mollKS, mollK, mollK1, abs_neg, neg_sq]; split_ifs <;> ring⟩

private lemma mollK_supp {t : ℝ} (ht : 1 ≤ |t|) : mollK t = 0 ∧ mollK1 t = 0 ∧ mollK2 t = 0 := by
  have h1 : ∀ h : |t| ≤ 1, 1 - t ^ 2 = 0 := fun h ↦ by nlinarith [sq_abs t, le_antisymm h ht]
  exact ⟨by unfold mollK; split_ifs with h <;> [simp [h1 h]; rfl],
    by unfold mollK1; split_ifs with h <;> [simp [h1 h]; rfl],
    by unfold mollK2; split_ifs with h <;> [simp [h1 h]; rfl]⟩

private lemma hasDerivAt_pw {p p' : ℝ → ℝ} (hp : ∀ t, HasDerivAt p (p' t) t)
    (h1 : p 1 = 0) (hm1 : p (-1) = 0) (h1' : p' 1 = 0) (hm1' : p' (-1) = 0) (t : ℝ) :
    HasDerivAt (fun s ↦ if |s| ≤ 1 then p s else 0) (if |t| ≤ 1 then p' t else 0) t := by
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · simpa [hlt.le] using (hp t).congr_of_eventuallyEq <| Eventually.mono
      ((isOpen_lt continuous_abs continuous_const).mem_nhds hlt) fun s hs ↦ by simp [hs.le]
  · have hpt : p t = 0 ∧ p' t = 0 := by
      rcases (abs_eq zero_le_one).mp heq with rfl | rfl <;> [exact ⟨h1, h1'⟩; exact ⟨hm1, hm1'⟩]
    simp only [heq.le, ↓reduceIte, hpt.2, hasDerivAt_iff_isLittleO]
    have hpo := hasDerivAt_iff_isLittleO.mp (hp t); rw [hpt.1, hpt.2] at hpo
    refine (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun s ↦ ?_⟩).trans_isLittleO hpo
    simp only [hpt.1, sub_zero, smul_zero, one_mul, Real.norm_eq_abs]; split_ifs <;> simp
  · simpa [not_le.mpr hgt] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
      Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt) fun s hs ↦ by
        simp [not_le.mpr hs]

private lemma hasDerivAt_mollK (t : ℝ) : HasDerivAt mollK (mollK1 t) t := by
  refine hasDerivAt_pw (p := fun s ↦ (35 / 32 : ℝ) * (1 - s ^ 2) ^ 3)
    (p' := fun s ↦ (-105 / 16 : ℝ) * s * (1 - s ^ 2) ^ 2) (fun s ↦ ?_)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t
  convert (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)).fun_pow 3).const_mul
    (35 / 32 : ℝ) using 1; ring

private lemma hasDerivAt_mollK1 (t : ℝ) : HasDerivAt mollK1 (mollK2 t) t := by
  refine hasDerivAt_pw (p := fun s ↦ (-105 / 16 : ℝ) * s * (1 - s ^ 2) ^ 2)
    (p' := fun s ↦ (-105 / 16 : ℝ) * (1 - 5 * s ^ 2) * (1 - s ^ 2)) (fun s ↦ ?_)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t
  convert ((hasDerivAt_id' s).const_mul (-105 / 16 : ℝ)).fun_mul
    (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)).fun_pow 2) using 1; ring

@[fun_prop] private lemma continuous_mollK : Continuous mollK :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_mollK t).continuousAt

@[fun_prop] private lemma continuous_mollK1 : Continuous mollK1 :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_mollK1 t).continuousAt

@[fun_prop] private lemma continuous_mollK2 : Continuous mollK2 := by
  rw [show mollK2 = fun t ↦ (-105 / 16 : ℝ) * (1 - 5 * t ^ 2) * max (1 - t ^ 2) 0 by
    ext t; unfold mollK2; split_ifs with h
    · rw [max_eq_left (by nlinarith [sq_abs t, abs_nonneg t])]
    · rw [max_eq_right (by nlinarith [sq_abs t, not_le.mp h]), mul_zero]]
  fun_prop

@[fun_prop] private lemma continuous_mollKS : Continuous mollKS :=
  continuous_mollK.neg.sub (continuous_id.mul continuous_mollK1)

@[fun_prop] private lemma continuous_mollKXS : Continuous mollKXS :=
  (continuous_const.mul continuous_mollK1).sub (continuous_id.mul continuous_mollK2)

private lemma integral_mollK_moments :
    (∫ t in (-1 : ℝ)..1, mollK t = 1) ∧ (∫ t in (-1 : ℝ)..1, mollK1 t = 0) ∧
    (∫ t in (-1 : ℝ)..1, t * mollK1 t = -1) ∧ (∫ t in (-1 : ℝ)..1, mollKS t = 0) ∧
    (∫ t in (-1 : ℝ)..1, mollK2 t = 0) ∧ (∫ t in (-1 : ℝ)..1, mollKXS t = 0) ∧
    (∫ t in (-1 : ℝ)..1, t * mollKXS t = 0) := by
  have hvan : ∀ {F F' : ℝ → ℝ}, (∀ t, HasDerivAt F (F' t) t) → Continuous F' →
      F 1 = 0 → F (-1) = 0 → ∫ t in (-1 : ℝ)..1, F' t = 0 := fun hF hc h1 hm1 ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) (hc.intervalIntegrable _ _),
      h1, hm1, sub_self]
  have h0 : ∫ t in (-1 : ℝ)..1, mollK t = 1 := by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3)
      fun t ht ↦ by rw [uIcc_of_le (by norm_num)] at ht; simp [mollK, abs_le.mpr ht]]
    let P : ℝ → ℝ := fun t ↦
      (35 / 32 : ℝ) * (t - t ^ 3 + (3 / 5 : ℝ) * t ^ 5 - (1 / 7 : ℝ) * t ^ 7)
    have hc : Continuous fun t : ℝ ↦ (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3 := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P) (fun t _ ↦ by
      convert ((((hasDerivAt_id' t).sub (hasDerivAt_pow 3 t)).add
        ((hasDerivAt_pow 5 t).const_mul (3 / 5 : ℝ))).sub
        ((hasDerivAt_pow 7 t).const_mul (1 / 7 : ℝ))).const_mul (35 / 32 : ℝ) using 1; ring)
      (hc.intervalIntegrable _ _)]; norm_num [P]
  have hs0 : mollK 1 = 0 ∧ mollK (-1) = 0 ∧ mollK1 1 = 0 ∧ mollK1 (-1) = 0 :=
    ⟨(mollK_supp (by norm_num)).1, (mollK_supp (by norm_num)).1,
      (mollK_supp (by norm_num)).2.1, (mollK_supp (by norm_num)).2.1⟩
  have hS : ∫ t in (-1 : ℝ)..1, mollKS t = 0 :=
    hvan (F := fun t ↦ -t * mollK t) (fun t ↦ by
      unfold mollKS; convert (hasDerivAt_id' t).neg.fun_mul (hasDerivAt_mollK t) using 1
      simp only [Pi.neg_apply]; ring)
      continuous_mollKS (by simp [hs0.1]) (by simp [hs0.2.1])
  have ht1 : ∫ t in (-1 : ℝ)..1, t * mollK1 t = -1 := by
    have hc0 : Continuous fun t : ℝ ↦ -mollK t := by fun_prop
    have hc1 : Continuous fun t : ℝ ↦ t * mollK1 t := by fun_prop
    have h := hS; unfold mollKS at h
    rw [intervalIntegral.integral_sub (hc0.intervalIntegrable _ _) (hc1.intervalIntegrable _ _),
      intervalIntegral.integral_neg, h0] at h; linarith
  have hXS : ∫ t in (-1 : ℝ)..1, mollKXS t = 0 :=
    hvan (F := mollKS) (fun t ↦ by
      unfold mollKS mollKXS
      convert (hasDerivAt_mollK t).neg.fun_sub
        ((hasDerivAt_id' t).fun_mul (hasDerivAt_mollK1 t)) using 1; ring)
      continuous_mollKXS (by simp [mollKS, hs0.1, hs0.2.2.1]) (by simp [mollKS, hs0.2.1, hs0.2.2.2])
  have htXS : ∫ t in (-1 : ℝ)..1, t * mollKXS t = 0 :=
    hvan (F := fun t ↦ -(t ^ 2) * mollK1 t) (fun t ↦ by
      unfold mollKXS
      convert (hasDerivAt_pow 2 t).neg.fun_mul (hasDerivAt_mollK1 t) using 1
      simp only [Pi.neg_apply]; ring)
      (by fun_prop) (by simp [hs0.2.2.1]) (by simp [hs0.2.2.2])
  exact ⟨h0, hvan hasDerivAt_mollK continuous_mollK1 hs0.1 hs0.2.1, ht1, hS,
    hvan hasDerivAt_mollK1 continuous_mollK2 hs0.2.2.1 hs0.2.2.2, hXS, htXS⟩

private lemma mollK_bounds {t : ℝ} (ht : |t| ≤ 1) :
    |mollK t| ≤ 2 ∧ |mollK1 t| ≤ 7 ∧ |mollK2 t| ≤ 30 ∧ |mollKS t| ≤ 9 ∧ |mollKXS t| ≤ 45 := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have h1t : 0 ≤ 1 - t ^ 2 := by linarith
  have hK : |mollK t| ≤ 2 := by
    simp only [mollK, ht, ↓reduceIte, abs_mul, abs_pow, abs_of_nonneg h1t,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 35 / 32)]; nlinarith [sq_nonneg (1 - t ^ 2)]
  have hK1 : |mollK1 t| ≤ 7 := by
    simp only [mollK1, ht, ↓reduceIte, abs_mul, abs_pow, abs_of_nonneg h1t,
      abs_of_neg (by norm_num : (-105 / 16 : ℝ) < 0)]; nlinarith [sq_nonneg (1 - t ^ 2)]
  have hK2 : |mollK2 t| ≤ 30 := by
    simp only [mollK2, ht, ↓reduceIte, abs_mul, abs_of_nonneg h1t,
      abs_of_neg (by norm_num : (-105 / 16 : ℝ) < 0)]
    have : |1 - 5 * t ^ 2| ≤ 4 := abs_le.mpr ⟨by linarith, by nlinarith⟩
    nlinarith [abs_nonneg (1 - 5 * t ^ 2)]
  have hKS : |mollKS t| ≤ 9 := by
    have := abs_sub (-mollK t) (t * mollK1 t); rw [abs_neg, abs_mul] at this
    unfold mollKS; nlinarith [abs_nonneg t, abs_nonneg (mollK1 t)]
  have hKXS : |mollKXS t| ≤ 45 := by
    have h := abs_sub (-2 * mollK1 t) (t * mollK2 t)
    rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)] at h
    unfold mollKXS; nlinarith [abs_nonneg t, abs_nonneg (mollK2 t)]
  exact ⟨hK, hK1, hK2, hKS, hKXS⟩

/-! ### 2. Mollification `u`, joint `C^1` regularity, and Zygmund bounds -/

private noncomputable def mollU (f : ℝ → ℝ) (x s : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, f (x - s * t) * mollK t

private noncomputable def mollUx (f : ℝ → ℝ) (x s : ℝ) : ℝ :=
  s⁻¹ * ∫ t in (-1 : ℝ)..1, f (x - s * t) * mollK1 t

private noncomputable def mollUs (f : ℝ → ℝ) (x s : ℝ) : ℝ :=
  s⁻¹ * ∫ t in (-1 : ℝ)..1, f (x - s * t) * mollKS t

private noncomputable def mollUxx (f : ℝ → ℝ) (x s : ℝ) : ℝ :=
  s⁻¹ ^ 2 * ∫ t in (-1 : ℝ)..1, f (x - s * t) * mollK2 t

private noncomputable def mollUxs (f : ℝ → ℝ) (x s : ℝ) : ℝ :=
  s⁻¹ ^ 2 * ∫ t in (-1 : ℝ)..1, f (x - s * t) * mollKXS t

private lemma integral_moll_eq_fixed {f K : ℝ → ℝ} (hf : Continuous f) (hK : Continuous K)
    (hKs : ∀ t, 1 ≤ |t| → K t = 0) {x s A B : ℝ} (hs : 0 < s) (hA : A ≤ x - s) (hB : x + s ≤ B) :
    ∫ t in (-1 : ℝ)..1, f (x - s * t) * K t = s⁻¹ * ∫ r in A..B, f r * K ((x - r) / s) := by
  have hch := intervalIntegral.integral_comp_sub_mul (f := fun r ↦ f r * K ((x - r) / s))
    (a := -1) (b := 1) hs.ne' x
  rw [show (fun t ↦ f (x - s * t) * K ((x - (x - s * t)) / s)) =
      fun t ↦ f (x - s * t) * K t by
        ext t; rw [show (x - (x - s * t)) / s = t by field_simp [hs.ne']; ring]] at hch
  rw [show ∫ t in (-1 : ℝ)..1, f (x - s * t) * K t =
      s⁻¹ * ∫ r in (x - s)..(x + s), f r * K ((x - r) / s) by
        simpa [mul_neg, sub_neg_eq_add] using hch]
  congr 1
  have hz : ∀ r, r ∉ Ioo (x - s) (x + s) → f r * K ((x - r) / s) = 0 := fun r hr ↦ by
    have hge : 1 ≤ |(x - r) / s| := by
      rw [abs_div, abs_of_pos hs, one_le_div hs]
      rcases le_or_gt r (x - s) with h | h
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith [not_lt.mp fun h2 ↦ hr ⟨h, h2⟩]) (neg_le_abs _)
    rw [hKs _ hge, mul_zero]
  have hc : Continuous fun r ↦ f r * K ((x - r) / s) := by fun_prop
  have h12 : ∫ r in A..(x - s), f r * K ((x - r) / s) = 0 :=
    intervalIntegral.integral_zero_ae <| Eventually.of_forall fun r hr ↦
      hz r fun h ↦ by rw [uIoc_of_le hA] at hr; linarith [hr.2, h.1]
  have h23 : ∫ r in (x + s)..B, f r * K ((x - r) / s) = 0 :=
    intervalIntegral.integral_zero_ae <| Eventually.of_forall fun r hr ↦
      hz r fun h ↦ by rw [uIoc_of_le hB] at hr; linarith [hr.1, h.2]
  linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable A (x - s)) (hc.intervalIntegrable (x - s) (x + s)),
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable A (x + s)) (hc.intervalIntegrable (x + s) B)]

private lemma hasFDerivAt_moll_joint {f K K' : ℝ → ℝ} (hf : Continuous f)
    (hK : ∀ t, HasDerivAt K (K' t) t) (hK' : Continuous K')
    (hKs : ∀ t, 1 ≤ |t| → K t = 0) (hK's : ∀ t, 1 ≤ |t| → K' t = 0)
    {p₀ : ℝ × ℝ} (hs₀ : 0 < p₀.2) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ ∫ t in (-1 : ℝ)..1, f (p.1 - p.2 * t) * K t)
      ((p₀.2⁻¹ * ∫ t in (-1 : ℝ)..1, f (p₀.1 - p₀.2 * t) * K' t) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p₀.2⁻¹ * ∫ t in (-1 : ℝ)..1, f (p₀.1 - p₀.2 * t) * (-K t - t * K' t)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ; let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hKc : Continuous K := continuous_iff_continuousAt.mpr fun t ↦ (hK t).continuousAt
  let A : ℝ := p₀.1 - 3 * p₀.2; let B : ℝ := p₀.1 + 3 * p₀.2
  have hAB : A ≤ p₀.1 - p₀.2 ∧ p₀.1 + p₀.2 ≤ B := ⟨by dsimp [A]; linarith, by dsimp [B]; linarith⟩
  let U : Set (ℝ × ℝ) := {p | |p.1 - p₀.1| < p₀.2 / 2 ∧ p₀.2 / 2 < p.2 ∧ p.2 < 2 * p₀.2}
  have hU_open : IsOpen U := (isOpen_lt (continuous_fst.sub continuous_const).abs
    continuous_const).inter ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))
  have hp₀_U : p₀ ∈ U := ⟨by simp [hs₀], by linarith, by linarith⟩
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p r ↦ f r * K ((p.1 - r) / p.2)
  let g₁ : (ℝ × ℝ) → ℝ → ℝ := fun p r ↦ f r * K' ((p.1 - r) / p.2) * p.2⁻¹
  let g₂ : (ℝ × ℝ) → ℝ → ℝ := fun p r ↦ -(f r * K' ((p.1 - r) / p.2) * ((p.1 - r) / p.2 ^ 2))
  let DF : (ℝ × ℝ) → ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun p r ↦ g₁ p r • π₁ + g₂ p r • π₂
  have hinv : ∀ {q : ℝ × ℝ}, q.2 ≠ 0 →
      HasFDerivAt (fun p : ℝ × ℝ ↦ p.2⁻¹) (-(q.2 ^ 2)⁻¹ • π₂) q := fun {q} hq ↦
    ((hasDerivAt_inv hq).comp_hasFDerivAt q π₂.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [π₂])
  have hDF : ∀ p ∈ U, ∀ r : ℝ, HasFDerivAt (fun q ↦ F q r) (DF p r) p := fun p hp r ↦ by
    have hps : p.2 ≠ 0 := by linarith [hp.2.1]
    have hq : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 - r) / q.2)
        (p.2⁻¹ • π₁ + (-((p.1 - r) / p.2 ^ 2)) • π₂) p := by
      refine (((π₁.hasFDerivAt (x := p)).sub_const r).mul (hinv hps)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [π₁, π₂, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]; field_simp [hps]; ring
    refine (((hK ((p.1 - r) / p.2)).comp_hasFDerivAt p hq).const_mul (f r)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [DF, g₁, g₂, π₁, π₂, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  have hne : ∀ q ∈ U ×ˢ uIcc A B, q.1.2 ≠ 0 := fun q hq ↦ by linarith [hq.1.2.1]
  have hq_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1 - q.2) / q.1.2) (U ×ˢ uIcc A B) :=
    ((continuous_fst.comp continuous_fst).sub continuous_snd).continuousOn.div
      (continuous_snd.comp continuous_fst).continuousOn hne
  have hfk := (hf.comp continuous_snd).continuousOn.mul (hK'.comp_continuousOn hq_c)
  have hDF_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ DF q.1 q.2) (U ×ˢ uIcc A B) :=
    ((hfk.mul ((continuous_snd.comp continuous_fst).continuousOn.inv₀ hne)).smul
        continuousOn_const).add
      (((hfk.mul (((continuous_fst.comp continuous_fst).sub continuous_snd).continuousOn.div
        ((continuous_snd.comp continuous_fst).continuousOn.pow 2)
        fun q hq ↦ pow_ne_zero 2 (hne q hq))).neg).smul continuousOn_const)
  have hF_c : ContinuousOn (Function.uncurry F) (U ×ˢ uIcc A B) :=
    (hf.comp continuous_snd).continuousOn.mul (hKc.comp_continuousOn hq_c)
  have hI_fd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (f := F) (a := A) (b := B) (hU_open.mem_nhds hp₀_U) hF_c
    (fun r _ p hp ↦ (hDF p hp r).differentiableAt.differentiableWithinAt)
    (hDF_c.congr fun q hq ↦ (hDF q.1 hq.1 q.2).fderiv)
  have hev : (fun p : ℝ × ℝ ↦ ∫ t in (-1 : ℝ)..1, f (p.1 - p.2 * t) * K t) =ᶠ[𝓝 p₀]
      fun p ↦ p.2⁻¹ * ∫ r in A..B, F p r :=
    Eventually.mono (hU_open.mem_nhds hp₀_U) fun p hp ↦ integral_moll_eq_fixed hf hKc hKs
      (by linarith [hp.2.1]) (by dsimp [A]; linarith [(abs_lt.mp hp.1).1, hp.2.2])
      (by dsimp [B]; linarith [(abs_lt.mp hp.1).2, hp.2.2])
  refine (((hinv hs₀.ne').mul hI_fd).congr_of_eventuallyEq hev).congr_fderiv ?_
  have hint_fd : ∫ r in A..B, fderiv ℝ (fun q ↦ F q r) p₀ =
      (∫ r in A..B, g₁ p₀ r) • π₁ + (∫ r in A..B, g₂ p₀ r) • π₂ := by
    rw [intervalIntegral.integral_congr fun r _ ↦ (hDF p₀ hp₀_U r).fderiv]
    change ∫ r in A..B, _ + _ = _
    rw [intervalIntegral.integral_add
        ((by dsimp [g₁]; fun_prop : Continuous _).intervalIntegrable _ _)
        ((by dsimp [g₂]; fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  have hI0 : ∫ r in A..B, F p₀ r = p₀.2 * ∫ t in (-1 : ℝ)..1, f (p₀.1 - p₀.2 * t) * K t := by
    rw [integral_moll_eq_fixed hf hKc hKs hs₀ hAB.1 hAB.2, mul_inv_cancel_left₀ hs₀.ne']
  have hI1 : ∫ r in A..B, g₁ p₀ r = ∫ t in (-1 : ℝ)..1, f (p₀.1 - p₀.2 * t) * K' t := by
    rw [show g₁ p₀ = fun r ↦ p₀.2⁻¹ * (f r * K' ((p₀.1 - r) / p₀.2)) by ext r; dsimp [g₁]; ring,
      intervalIntegral.integral_const_mul, ← integral_moll_eq_fixed hf hK' hK's hs₀ hAB.1 hAB.2]
  have hI2 : ∫ r in A..B, g₂ p₀ r = ∫ t in (-1 : ℝ)..1, f (p₀.1 - p₀.2 * t) * (-t * K' t) := by
    rw [show g₂ p₀ = fun r ↦ p₀.2⁻¹ * (f r * (-((p₀.1 - r) / p₀.2) * K' ((p₀.1 - r) / p₀.2))) by
        ext r; dsimp [g₂]; field_simp [hs₀.ne'],
      intervalIntegral.integral_const_mul,
      ← integral_moll_eq_fixed hf (K := fun t ↦ -t * K' t) (by fun_prop)
        (fun t ht ↦ by rw [hK's t ht, mul_zero]) hs₀ hAB.1 hAB.2]
  have hcomb : ∫ t in (-1 : ℝ)..1, f (p₀.1 - p₀.2 * t) * (-K t - t * K' t) =
      -(∫ t in (-1 : ℝ)..1, f (p₀.1 - p₀.2 * t) * K t) +
      ∫ t in (-1 : ℝ)..1, f (p₀.1 - p₀.2 * t) * (-t * K' t) := by
    rw [show (fun t ↦ f (p₀.1 - p₀.2 * t) * (-K t - t * K' t)) =
        fun t ↦ -(f (p₀.1 - p₀.2 * t) * K t) + f (p₀.1 - p₀.2 * t) * (-t * K' t) by ext t; ring,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_neg]
  rw [hint_fd, hI0, hI1, hI2, hcomb]; refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [π₁, π₂, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]; field_simp [hs₀.ne']; ring

private lemma hasFDerivAt_mollUx {f : ℝ → ℝ} (hf : Continuous f) {p : ℝ × ℝ} (hs : 0 < p.2) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ mollUx f q.1 q.2)
      (mollUxx f p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        mollUxs f p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hJ := hasFDerivAt_moll_joint hf hasDerivAt_mollK1 continuous_mollK2
    (fun _ ht ↦ (mollK_supp ht).2.1) (fun _ ht ↦ (mollK_supp ht).2.2) hs
  have hinv : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2⁻¹)
      (-(p.2 ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    ((hasDerivAt_inv hs.ne').comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      ).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  refine (hinv.mul hJ).congr_fderiv ?_
  have hcomb : ∫ t in (-1 : ℝ)..1, f (p.1 - p.2 * t) * mollKXS t =
      -(∫ t in (-1 : ℝ)..1, f (p.1 - p.2 * t) * mollK1 t) +
      ∫ t in (-1 : ℝ)..1, f (p.1 - p.2 * t) * (-mollK1 t - t * mollK2 t) := by
    rw [show (fun t ↦ f (p.1 - p.2 * t) * mollKXS t) =
        fun t ↦ -(f (p.1 - p.2 * t) * mollK1 t) + f (p.1 - p.2 * t) * (-mollK1 t - t * mollK2 t) by
          ext t; unfold mollKXS; ring,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_neg]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [mollUxx, mollUxs, hcomb, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]; field_simp [hs.ne']; ring

private lemma continuousOn_moll_derivs {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun p : ℝ × ℝ ↦ mollUx f p.1 p.2) {p | 0 < p.2} ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ mollUs f p.1 p.2) {p | 0 < p.2} ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ mollUxx f p.1 p.2) {p | 0 < p.2} ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ mollUxs f p.1 p.2) {p | 0 < p.2} := by
  have hint : ∀ K : ℝ → ℝ, Continuous K →
      Continuous fun p : ℝ × ℝ ↦ ∫ t in (-1 : ℝ)..1, f (p.1 - p.2 * t) * K t := fun K hK ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦ f (q.1.1 - q.1.2 * q.2) * K q.2) (-1) 1
  have hi : ContinuousOn (fun p : ℝ × ℝ ↦ p.2⁻¹) {p | 0 < p.2} :=
    continuous_snd.continuousOn.inv₀ fun _ h ↦ ne_of_gt h
  exact ⟨hi.mul (hint _ continuous_mollK1).continuousOn,
    hi.mul (hint _ continuous_mollKS).continuousOn,
    (hi.pow 2).mul (hint _ continuous_mollK2).continuousOn,
    (hi.pow 2).mul (hint _ continuous_mollKXS).continuousOn⟩

private lemma abs_integral_even_le {M B : ℝ} {f K : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    (hK : Continuous K) (hKe : ∀ t, K (-t) = K t) (hKb : ∀ t, |t| ≤ 1 → |K t| ≤ B)
    (x : ℝ) {s : ℝ} (hs : 0 < s) :
    |(∫ t in (-1 : ℝ)..1, f (x - s * t) * K t) - (∫ t in (-1 : ℝ)..1, K t) * f x| ≤ B * M * s := by
  obtain ⟨hf_cont, hM, _⟩ := Real.isZygmundWith_iff.mp hf
  have h1 : ∫ t in (-1 : ℝ)..1, f (x + s * t) * K t = ∫ t in (-1 : ℝ)..1, f (x - s * t) * K t := by
    simpa [mul_neg, sub_neg_eq_add, hKe] using
      intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) (fun t ↦ f (x - s * t) * K t)
  rw [show (∫ t in (-1 : ℝ)..1, f (x - s * t) * K t) - (∫ t in (-1 : ℝ)..1, K t) * f x =
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, Real.secondDiff f x (s * t) * K t by
    rw [show (fun t ↦ Real.secondDiff f x (s * t) * K t) =
        fun t ↦ (f (x + s * t) * K t + f (x - s * t) * K t) - 2 * f x * K t by
          ext t; simp only [Real.secondDiff_apply]; ring,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, h1]; ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
    (f := fun t ↦ Real.secondDiff f x (s * t) * K t) (C := B * M * s) fun t ht ↦ by
      rw [uIoc_of_le (by norm_num)] at ht; rw [Real.norm_eq_abs, abs_mul]
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have hsd : |Real.secondDiff f x (s * t)| ≤ M * s :=
        (hf.abs_secondDiff_le x (s * t)).trans (by
          rw [abs_mul, abs_of_pos hs]; nlinarith [mul_nonneg hM hs.le])
      calc _ ≤ (M * s) * B := mul_le_mul hsd (hKb t ht1) (abs_nonneg _) (mul_nonneg hM hs.le)
        _ = B * M * s := by ring
  rw [Real.norm_eq_abs] at hbd; norm_num at hbd; linarith

private lemma abs_integral_affine_le {M B : ℝ} {f K : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    (hK : Continuous K) (hK0 : ∫ t in (-1 : ℝ)..1, K t = 0)
    (hKb : ∀ t, |t| ≤ 1 → |K t| ≤ B) (x : ℝ) {s : ℝ} (hs : 0 < s) :
    |(∫ t in (-1 : ℝ)..1, f (x - s * t) * K t) +
      (∫ t in (-1 : ℝ)..1, t * K t) * ((f (x + s) - f (x - s)) / 2)| ≤ 2 * B * M * s := by
  obtain ⟨hf_cont, hM, hf_diff⟩ := Real.isZygmundWith_iff.mp hf
  let m := (f (x + s) - f (x - s)) / (2 * s); let L : ℝ → ℝ := fun u ↦ f (x - s) + m * (u - (x - s))
  have hL : ∫ t in (-1 : ℝ)..1, L (x - s * t) * K t =
      -(∫ t in (-1 : ℝ)..1, t * K t) * ((f (x + s) - f (x - s)) / 2) := by
    rw [show (fun t ↦ L (x - s * t) * K t) =
        fun t ↦ (f (x - s) + m * s) * K t + (-((f (x + s) - f (x - s)) / 2)) * (t * K t) by
          ext t; dsimp [L, m]; field_simp [hs.ne']; ring,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hK0]; ring
  rw [show (∫ t in (-1 : ℝ)..1, f (x - s * t) * K t) +
        (∫ t in (-1 : ℝ)..1, t * K t) * ((f (x + s) - f (x - s)) / 2) =
      ∫ t in (-1 : ℝ)..1, (f (x - s * t) - L (x - s * t)) * K t by
    rw [show (fun t ↦ (f (x - s * t) - L (x - s * t)) * K t) =
        fun t ↦ f (x - s * t) * K t - L (x - s * t) * K t by ext t; ring,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by dsimp [L]; fun_prop : Continuous _).intervalIntegrable _ _), hL]; ring]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
    (f := fun t ↦ (f (x - s * t) - L (x - s * t)) * K t) (C := B * M * s) fun t ht ↦ by
      rw [uIoc_of_le (by norm_num)] at ht; rw [Real.norm_eq_abs, abs_mul]
      have hch := Real.abs_sub_affine_le_of_secondDiff_le (p := x - s) (q := x + s)
        (by linarith) hM hf_cont.continuousOn (fun y h hh _ _ _ ↦ hf_diff y h hh)
        (t := x - s * t) ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
      have hsub : |f (x - s * t) - L (x - s * t)| ≤ M * s := by
        dsimp [L, m]; rw [show x + s - (x - s) = 2 * s by ring] at hch; linarith
      calc _ ≤ (M * s) * B := mul_le_mul hsub (hKb t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
            (abs_nonneg _) (mul_nonneg hM hs.le)
        _ = B * M * s := by ring
  rw [Real.norm_eq_abs] at hbd; norm_num at hbd; linarith

private lemma moll_bounds {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f) (x : ℝ) {s : ℝ}
    (hs : 0 < s) :
    |mollU f x s - f x| ≤ 2 * M * s ∧ |mollUs f x s| ≤ 9 * M ∧
    |s * mollUxx f x s| ≤ 30 * M ∧ |s * mollUxs f x s| ≤ 90 * M := by
  have hm := integral_mollK_moments
  have hdiv : ∀ {a C : ℝ}, |a| ≤ C * s → |s⁻¹ * a| ≤ C := fun h ↦ by
    rw [abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [mollU, hm.1] using abs_integral_even_le hf continuous_mollK
      (fun t ↦ (mollK_parity t).1) (fun _ ht ↦ (mollK_bounds ht).1) x hs
  · exact hdiv <| by
      simpa [hm.2.2.2.1] using abs_integral_even_le hf continuous_mollKS
        (fun t ↦ (mollK_parity t).2.2) (fun _ ht ↦ (mollK_bounds ht).2.2.2.1) x hs
  · rw [mollUxx, show s * (s⁻¹ ^ 2 * ∫ t in (-1 : ℝ)..1, f (x - s * t) * mollK2 t) =
      s⁻¹ * ∫ t in (-1 : ℝ)..1, f (x - s * t) * mollK2 t by field_simp [hs.ne']]
    exact hdiv <| by
      simpa [hm.2.2.2.2.1] using abs_integral_even_le hf continuous_mollK2
        (fun t ↦ (mollK_parity t).2.1) (fun _ ht ↦ (mollK_bounds ht).2.2.1) x hs
  · rw [mollUxs, show s * (s⁻¹ ^ 2 * ∫ t in (-1 : ℝ)..1, f (x - s * t) * mollKXS t) =
      s⁻¹ * ∫ t in (-1 : ℝ)..1, f (x - s * t) * mollKXS t by field_simp [hs.ne']]
    exact hdiv <| by
      have h := abs_integral_affine_le hf continuous_mollKXS hm.2.2.2.2.2.1
        (fun _ ht ↦ (mollK_bounds ht).2.2.2.2) x hs
      rw [hm.2.2.2.2.2.2, zero_mul, add_zero] at h; linarith

private lemma abs_mollUx_sub_scale_le {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    (x : ℝ) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) :
    |mollUx f x s₂ - mollUx f x s₁| ≤ 90 * M * Real.log (s₂ / s₁) := by
  obtain ⟨hf_cont, _, _⟩ := Real.isZygmundWith_iff.mp hf
  have hhd : ∀ t ∈ uIcc s₁ s₂, HasDerivAt (fun s ↦ mollUx f x s) (mollUxs f x t) t := fun t ht ↦ by
    rw [uIcc_of_le hle] at ht
    exact (((hasFDerivAt_mollUx hf_cont (p := (x, t)) (by linarith [ht.1])).comp t
      ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t))).hasDerivAt).congr_deriv (by simp)
  have hcont : ContinuousOn (fun t ↦ mollUxs f x t) (uIcc s₁ s₂) :=
    (continuousOn_moll_derivs hf_cont).2.2.2.comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ by rw [uIcc_of_le hle] at ht; exact lt_of_lt_of_le hs₁ ht.1
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hcont.intervalIntegrable]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (a := s₁) (b := s₂) (μ := volume)
    (g := fun t ↦ 90 * M * t⁻¹) hle (Eventually.of_forall fun t ht ↦ by
      have ht0 : 0 < t := lt_of_lt_of_le hs₁ ht.1.le
      rw [Real.norm_eq_abs, show 90 * M * t⁻¹ = 90 * M / t by ring, le_div_iff₀ ht0, mul_comm]
      simpa [abs_mul, abs_of_pos ht0] using (moll_bounds hf x ht0).2.2.2)
    ((continuousOn_const.mul (continuousOn_id.inv₀ fun t ht ↦ by
      rw [uIcc_of_le hle] at ht; change t ≠ 0; linarith [ht.1])).intervalIntegrable)
  rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hs₁ (lt_of_lt_of_le hs₁ hle)] at h1

private lemma abs_mollUx_sub_x_le {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    {s : ℝ} (hs : 0 < s) (x₁ x₂ : ℝ) :
    |mollUx f x₁ s - mollUx f x₂ s| ≤ (30 * M / s) * |x₁ - x₂| := by
  obtain ⟨hf_cont, _, _⟩ := Real.isZygmundWith_iff.mp hf
  have hhd : ∀ x : ℝ, HasDerivAt (fun y ↦ mollUx f y s) (mollUxx f x s) x := fun x ↦ by
    have h := (hasFDerivAt_mollUx hf_cont (p := (x, s)) hs).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) s x))
    exact h.hasDerivAt.congr_deriv (by simp)
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y ↦ mollUx f y s)
      (fun x _ ↦ (hhd x).hasDerivWithinAt) (fun x _ ↦ by
        rw [Real.norm_eq_abs, le_div_iff₀ hs, mul_comm]
        simpa [abs_mul, abs_of_pos hs] using (moll_bounds hf x hs).2.2.1)
      convex_univ (mem_univ x₂) (mem_univ x₁)

private lemma abs_sub_linear_mollUx_le {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    (x₀ : ℝ) {s : ℝ} (hs : 0 < s) {x : ℝ} (hx : |x - x₀| ≤ 4 * s) :
    |f x - f x₀ - mollUx f x₀ s * (x - x₀)| ≤ 80 * M * s := by
  obtain ⟨hf_cont, hM, hf_diff⟩ := Real.isZygmundWith_iff.mp hf
  let p := x₀ - 4 * s; let q := x₀ + 4 * s; let m4 := (f q - f p) / (q - p)
  have hch : ∀ u ∈ Icc p q, |f u - (f p + m4 * (u - p))| ≤ 4 * M * s := fun u hu ↦ by
    have h := Real.abs_sub_affine_le_of_secondDiff_le (p := p) (q := q) (by dsimp [p, q]; linarith)
      hM hf_cont.continuousOn (fun y h hh _ _ _ ↦ hf_diff y h hh) (t := u) hu
    dsimp [m4]; rw [show q - p = 8 * s by dsimp [p, q]; ring] at h ⊢; linarith
  have h1 := hch x ⟨by dsimp [p]; linarith [(abs_le.mp hx).1],
    by dsimp [q]; linarith [(abs_le.mp hx).2]⟩
  have h0 := hch x₀ ⟨by dsimp [p]; linarith, by dsimp [q]; linarith⟩
  have hlp := hch (x₀ + s) ⟨by dsimp [p]; linarith, by dsimp [q]; linarith⟩
  have hlm := hch (x₀ - s) ⟨by dsimp [p]; linarith, by dsimp [q]; linarith⟩
  have hchord : |f x - f x₀ - m4 * (x - x₀)| ≤ 8 * M * s := by
    rw [show f x - f x₀ - m4 * (x - x₀) =
      (f x - (f p + m4 * (x - p))) - (f x₀ - (f p + m4 * (x₀ - p))) by ring]
    linarith [abs_sub (f x - (f p + m4 * (x - p))) (f x₀ - (f p + m4 * (x₀ - p)))]
  have h14 : |mollUx f x₀ s - (f (x₀ + s) - f (x₀ - s)) / (2 * s)| ≤ 14 * M := by
    have h := abs_integral_affine_le hf continuous_mollK1 integral_mollK_moments.2.1
      (fun _ ht ↦ (mollK_bounds ht).2.1) x₀ hs
    rw [integral_mollK_moments.2.2.1] at h
    rw [mollUx, show s⁻¹ * (∫ t in (-1 : ℝ)..1, f (x₀ - s * t) * mollK1 t) -
        (f (x₀ + s) - f (x₀ - s)) / (2 * s) = s⁻¹ * ((∫ t in (-1 : ℝ)..1,
          f (x₀ - s * t) * mollK1 t) + (-1) * ((f (x₀ + s) - f (x₀ - s)) / 2)) by
        field_simp [hs.ne']; ring, abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs]; linarith
  have h2 : |(f (x₀ + s) - f (x₀ - s)) / (2 * s) - m4| ≤ 4 * M := by
    rw [show (f (x₀ + s) - f (x₀ - s)) / (2 * s) - m4 =
        ((f (x₀ + s) - (f p + m4 * (x₀ + s - p))) -
          (f (x₀ - s) - (f p + m4 * (x₀ - s - p)))) / (2 * s) by field_simp [hs.ne']; ring,
      abs_div, abs_of_pos (by linarith : 0 < 2 * s), div_le_iff₀ (by linarith : 0 < 2 * s)]
    linarith [abs_sub (f (x₀ + s) - (f p + m4 * (x₀ + s - p)))
      (f (x₀ - s) - (f p + m4 * (x₀ - s - p)))]
  have hm_diff : |m4 - mollUx f x₀ s| ≤ 18 * M := by
    rw [abs_sub_comm] at h2 h14
    have := abs_add_le (m4 - (f (x₀ + s) - f (x₀ - s)) / (2 * s))
      ((f (x₀ + s) - f (x₀ - s)) / (2 * s) - mollUx f x₀ s)
    rw [sub_add_sub_cancel] at this; linarith
  have := abs_add_le (f x - f x₀ - m4 * (x - x₀)) ((m4 - mollUx f x₀ s) * (x - x₀))
  rw [show f x - f x₀ - m4 * (x - x₀) + (m4 - mollUx f x₀ s) * (x - x₀) =
    f x - f x₀ - mollUx f x₀ s * (x - x₀) by ring, abs_mul] at this
  nlinarith [mul_le_mul hm_diff hx (abs_nonneg _) (by linarith)]

private lemma abs_sub_linear_mollUx_general {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    (x₀ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |f x - f x₀ - mollUx f x₀ s * (x - x₀)| ≤
      120 * M * (s + |x - x₀| * (1 + |Real.log (|x - x₀| / s)|)) := by
  obtain ⟨_, hM, _⟩ := Real.isZygmundWith_iff.mp hf
  by_cases hle : |x - x₀| ≤ s
  · have := abs_sub_linear_mollUx_le hf x₀ hs (by linarith)
    nlinarith [mul_nonneg (abs_nonneg (x - x₀))
      (by positivity : 0 ≤ 1 + |Real.log (|x - x₀| / s)|)]
  · push Not at hle; set r := |x - x₀|; have hr : 0 < r := lt_trans hs hle
    have hnear := abs_sub_linear_mollUx_le hf x₀ hr (by linarith : |x - x₀| ≤ 4 * r)
    have hsc := abs_mollUx_sub_scale_le hf x₀ hs hle.le
    have hlog : 0 ≤ Real.log (r / s) := Real.log_nonneg ((one_le_div hs).mpr hle.le)
    have htri := abs_add_le (f x - f x₀ - mollUx f x₀ r * (x - x₀))
      ((mollUx f x₀ r - mollUx f x₀ s) * (x - x₀))
    rw [show f x - f x₀ - mollUx f x₀ r * (x - x₀) + (mollUx f x₀ r - mollUx f x₀ s) * (x - x₀) =
      f x - f x₀ - mollUx f x₀ s * (x - x₀) by ring, abs_mul] at htri
    rw [abs_of_nonneg hlog]
    nlinarith [mul_le_mul_of_nonneg_right hsc hr.le, show 0 ≤ 120 * M * s by positivity,
      show 0 ≤ 30 * M * (r * Real.log (r / s)) by positivity]

/-! ### 3. The explicit quasiconformal map `graphMap` and its `C^1` differential -/

private noncomputable def graphMap (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  if z.im = 0 then (z.re : ℂ) + (f z.re : ℂ) * I
  else ((z.re - z.im * mollUx f z.re |z.im| : ℝ) : ℂ) + ((z.im + mollU f z.re |z.im| : ℝ) : ℂ) * I

private lemma graphMap_im_zero {f : ℝ → ℝ} {z : ℂ} (hz : z.im = 0) :
    graphMap f z = (z.re : ℂ) + (f z.re : ℂ) * I := by simp [graphMap, hz]

private lemma graphMap_im_ne {f : ℝ → ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    graphMap f z = ((z.re - z.im * mollUx f z.re |z.im| : ℝ) : ℂ) +
      ((z.im + mollU f z.re |z.im| : ℝ) : ℂ) * I := by simp [graphMap, hz]

private lemma graphMap_conj_neg (f : ℝ → ℝ) (z : ℂ) :
    graphMap (fun x ↦ -f x) (conj z) = conj (graphMap f z) := by
  have hmU : ∀ x s, mollU (fun t ↦ -f t) x s = -mollU f x s := fun x s ↦ by
    simp only [mollU, neg_mul, intervalIntegral.integral_neg]
  have hmUx : ∀ x s, mollUx (fun t ↦ -f t) x s = -mollUx f x s := fun x s ↦ by
    simp only [mollUx, neg_mul, intervalIntegral.integral_neg, mul_neg]
  by_cases hz : z.im = 0
  · rw [graphMap_im_zero (by simp [hz]), graphMap_im_zero hz]; apply Complex.ext <;> simp
  · rw [graphMap_im_ne (by simp [hz]), graphMap_im_ne hz]
    apply Complex.ext <;> simp [hmUx, hmU, abs_neg]; ring

private lemma isZygmundWith_mul {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f) (c : ℝ) :
    Real.IsZygmundWith (|c| * M) (fun x ↦ c * f x) := by
  obtain ⟨hc, hM, hd⟩ := Real.isZygmundWith_iff.mp hf
  refine Real.isZygmundWith_iff.mpr ⟨hc.const_mul c, by positivity, fun x h hh ↦ ?_⟩
  rw [show Real.secondDiff (fun t ↦ c * f t) x h = c * Real.secondDiff f x h by
    simp only [Real.secondDiff_apply]; ring, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd x h hh) (abs_nonneg c)

private noncomputable def graphMapDeriv (f : ℝ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  let σ : ℝ := if 0 < z.im then 1 else -1
  ofRealCLM.comp ((1 - z.im * mollUxx f z.re |z.im|) • reCLM +
      (-mollUx f z.re |z.im| - z.im * σ * mollUxs f z.re |z.im|) • imCLM) +
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I).comp
      ((mollUx f z.re |z.im|) • reCLM + (1 + σ * mollUs f z.re |z.im|) • imCLM)

private lemma hasFDerivAt_graphMap {f : ℝ → ℝ} (hf : Continuous f) {z₀ : ℂ} (hz₀ : z₀.im ≠ 0) :
    HasFDerivAt (graphMap f) (graphMapDeriv f z₀) z₀ := by
  set σ : ℝ := if 0 < z₀.im then 1 else -1
  have hσ_pos : 0 < σ * z₀.im := by
    rcases lt_or_gt_of_ne hz₀ with h | h <;> dsimp [σ] <;> split_ifs <;> linarith
  have hU : {z : ℂ | 0 < σ * z.im} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_im)).mem_nhds hσ_pos
  have habs : ∀ z : ℂ, 0 < σ * z.im → |z.im| = σ * z.im ∧ z.im ≠ 0 := fun z hz ↦ by
    dsimp [σ] at hz ⊢; split_ifs at hz ⊢
    · have h : 0 < z.im := by linarith
      exact ⟨by rw [abs_of_pos h, one_mul], h.ne'⟩
    · have h : z.im < 0 := by linarith
      exact ⟨by rw [abs_of_neg h]; ring, h.ne⟩
  have hp : HasFDerivAt (fun z : ℂ ↦ (z.re, σ * z.im)) (reCLM.prod (σ • imCLM)) z₀ :=
    reCLM.hasFDerivAt.prodMk (imCLM.hasFDerivAt.const_mul σ)
  have hU_fd : HasFDerivAt (fun q : ℝ × ℝ ↦ mollU f q.1 q.2)
      (mollUx f z₀.re (σ * z₀.im) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        mollUs f z₀.re (σ * z₀.im) • ContinuousLinearMap.snd ℝ ℝ ℝ) (z₀.re, σ * z₀.im) :=
    hasFDerivAt_moll_joint hf hasDerivAt_mollK continuous_mollK1
      (fun _ ht ↦ (mollK_supp ht).1) (fun _ ht ↦ (mollK_supp ht).2.1) (p₀ := (z₀.re, σ * z₀.im))
      hσ_pos
  have hre := (reCLM.hasFDerivAt.sub (imCLM.hasFDerivAt.mul
      ((hasFDerivAt_mollUx hf (p := (z₀.re, σ * z₀.im)) hσ_pos).comp z₀ hp))).congr_fderiv
    (by ext v; simp [(habs z₀ hσ_pos).1]; ring :
      _ = (1 - z₀.im * mollUxx f z₀.re |z₀.im|) • reCLM +
        (-mollUx f z₀.re |z₀.im| - z₀.im * σ * mollUxs f z₀.re |z₀.im|) • imCLM)
  have him := (imCLM.hasFDerivAt.add (hU_fd.comp z₀ hp)).congr_fderiv
    (by ext v; simp [(habs z₀ hσ_pos).1]; ring :
      _ = (mollUx f z₀.re |z₀.im|) • reCLM + (1 + σ * mollUs f z₀.re |z₀.im|) • imCLM)
  refine ((ofRealCLM.hasFDerivAt.comp z₀ hre).add
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I).hasFDerivAt.comp z₀ him)
    ).congr_of_eventuallyEq <| Eventually.mono hU fun z hz ↦ by
      obtain ⟨ha, hne⟩ := habs z hz; rw [graphMap_im_ne hne, ha]; simp [Complex.real_smul, add_mul]

private lemma continuousAt_graphMapDeriv {f : ℝ → ℝ} (hf : Continuous f) {z₀ : ℂ}
    (hz₀ : z₀.im ≠ 0) : ContinuousAt (graphMapDeriv f) z₀ := by
  set σ : ℝ := if 0 < z₀.im then 1 else -1
  have hU : {z : ℂ | 0 < σ * z.im} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_im)).mem_nhds
      (by rcases lt_or_gt_of_ne hz₀ with h | h <;> dsimp [σ] <;> split_ifs <;> linarith)
  have hev : graphMapDeriv f =ᶠ[𝓝 z₀] fun z ↦
      ofRealCLM.comp ((1 - z.im * mollUxx f z.re |z.im|) • reCLM +
        (-mollUx f z.re |z.im| - z.im * σ * mollUxs f z.re |z.im|) • imCLM) +
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I).comp
        ((mollUx f z.re |z.im|) • reCLM + (1 + σ * mollUs f z.re |z.im|) • imCLM) :=
    Eventually.mono hU fun z hz ↦ by
      have hif : (if 0 < z.im then (1 : ℝ) else -1) = σ := by
        dsimp [σ] at hz ⊢; split_ifs at hz ⊢ <;> first | rfl | linarith
      simp only [graphMapDeriv, hif]
  refine ContinuousAt.congr ?_ hev.symm
  have hcomp : ∀ g : ℝ × ℝ → ℝ, ContinuousOn g {p | 0 < p.2} →
      ContinuousAt (fun z : ℂ ↦ g (z.re, |z.im|)) z₀ := fun g hg ↦
    (hg.continuousAt ((isOpen_lt continuous_const continuous_snd).mem_nhds (abs_pos.mpr hz₀))).comp
      (continuous_re.prodMk continuous_im.abs).continuousAt
  have hd := continuousOn_moll_derivs hf
  have hux := hcomp _ hd.1; have hus := hcomp _ hd.2.1
  have huxx := hcomp _ hd.2.2.1; have huxs := hcomp _ hd.2.2.2
  exact ((ContinuousLinearMap.compL ℝ ℂ ℝ ℂ ofRealCLM).continuous.continuousAt.comp
    (((continuousAt_const.sub (continuous_im.continuousAt.mul huxx)).smul continuousAt_const).add
      ((hux.neg.sub ((continuous_im.continuousAt.mul continuousAt_const).mul huxs)).smul
        continuousAt_const))).add
    ((ContinuousLinearMap.compL ℝ ℂ ℝ ℂ
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I)).continuous.continuousAt.comp
      ((hux.smul continuousAt_const).add
        ((continuousAt_const.add (continuousAt_const.mul hus)).smul continuousAt_const)))

private lemma one_le_norm_one_add_mul_I (α : ℝ) : 1 ≤ ‖(1 : ℂ) + (α : ℂ) * I‖ := by
  rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_zero, add_zero, add_im, one_im, mul_im, zero_add]; nlinarith [sq_nonneg α]

private lemma wirtinger_graphMap_bounds {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖planarWirtingerDeriv (graphMap f) z - ((1 : ℂ) + (mollUx f z.re |z.im| : ℂ) * I)‖ ≤ 70 * M ∧
    ‖planarWirtingerDerivBar (graphMap f) z‖ ≤ 70 * M := by
  obtain ⟨hf_cont, hM, _⟩ := Real.isZygmundWith_iff.mp hf
  have hs := abs_pos.mpr hz; have hfd := (hasFDerivAt_graphMap hf_cont hz).fderiv
  set σ : ℝ := if 0 < z.im then 1 else -1
  have hσ : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hmb := moll_bounds hf z.re hs
  have h_uxx : |z.im * mollUxx f z.re (|z.im|)| ≤ 30 * M := by
    rw [abs_mul]; simpa [abs_mul, abs_of_pos hs] using hmb.2.2.1
  have h_uxs : |z.im * σ * mollUxs f z.re (|z.im|)| ≤ 90 * M := by
    rw [abs_mul, abs_mul, hσ, mul_one]; simpa [abs_mul, abs_of_pos hs] using hmb.2.2.2
  have h_us : |σ * mollUs f z.re (|z.im|)| ≤ 9 * M := by rw [abs_mul, hσ, one_mul]; exact hmb.2.1
  have h1 : fderiv ℝ (graphMap f) z 1 = ((1 - z.im * mollUxx f z.re |z.im| : ℝ) : ℂ) +
      (mollUx f z.re |z.im| : ℂ) * I := by rw [hfd]; simp [graphMapDeriv]
  have hI : fderiv ℝ (graphMap f) z I =
      ((-mollUx f z.re |z.im| - z.im * σ * mollUxs f z.re |z.im| : ℝ) : ℂ) +
      ((1 + σ * mollUs f z.re |z.im| : ℝ) : ℂ) * I := by rw [hfd]; simp [graphMapDeriv, σ]
  constructor
  · rw [show planarWirtingerDeriv (graphMap f) z - ((1 : ℂ) + (mollUx f z.re |z.im| : ℂ) * I) =
        (((σ * mollUs f z.re |z.im| - z.im * mollUxx f z.re |z.im|) / 2 : ℝ) : ℂ) +
        (((z.im * σ * mollUxs f z.re |z.im|) / 2 : ℝ) : ℂ) * I by
      rw [planarWirtingerDeriv_eq_fderiv, h1, hI]; apply Complex.ext <;> simp <;> ring]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub (σ * mollUs f z.re |z.im|) (z.im * mollUxx f z.re |z.im|)]
  · rw [show planarWirtingerDerivBar (graphMap f) z =
        ((-(z.im * mollUxx f z.re |z.im| + σ * mollUs f z.re |z.im|) / 2 : ℝ) : ℂ) +
        ((-(z.im * σ * mollUxs f z.re |z.im|) / 2 : ℝ) : ℂ) * I by
      rw [planarWirtingerDerivBar_eq_fderiv, h1, hI]; apply Complex.ext <;> simp <;> ring]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (z.im * mollUxx f z.re |z.im|) (σ * mollUs f z.re |z.im|)]

private lemma abs_mollUx_bound_box {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    {R x y : ℝ} (hx : |x| ≤ R) (hy0 : y ≠ 0) :
    |mollUx f x (|y|)| ≤ |mollUx f 0 1| + 30 * M * R + 90 * M * |Real.log (|y|)| := by
  obtain ⟨_, hM, _⟩ := Real.isZygmundWith_iff.mp hf; have hs := abs_pos.mpr hy0
  have h1 : |mollUx f x 1 - mollUx f 0 1| ≤ 30 * M * |x| := by
    simpa [div_one] using abs_mollUx_sub_x_le hf zero_lt_one x 0
  have hscale : |mollUx f x (|y|) - mollUx f x 1| ≤ 90 * M * |Real.log (|y|)| := by
    rcases le_total |y| 1 with hle | hge
    · have h := abs_mollUx_sub_scale_le hf x hs hle
      rw [abs_sub_comm, one_div, Real.log_inv] at h
      rwa [← abs_neg (Real.log (|y|)), abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hs.le hle))]
    · have h := abs_mollUx_sub_scale_le hf x zero_lt_one hge
      rw [div_one] at h; rwa [abs_of_nonneg (Real.log_nonneg hge)]
  have h1' := abs_add_le (mollUx f 0 1) (mollUx f x 1 - mollUx f 0 1)
  have h2' := abs_add_le (mollUx f x 1) (mollUx f x (|y|) - mollUx f x 1)
  rw [add_sub_cancel] at h1' h2'
  nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ 30 * M by positivity)]

private lemma continuous_graphMap {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f) :
    Continuous (graphMap f) := by
  obtain ⟨hf_cont, hM, _⟩ := Real.isZygmundWith_iff.mp hf
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  by_cases hz₀ : z₀.im = 0
  · let g : ℂ → ℂ := fun z ↦ (z.re : ℂ) + (f z.re : ℂ) * I
    have hg : Continuous g := by dsimp [g]; fun_prop
    set C₀ := |mollUx f 0 1| + 30 * M * (|z₀.re| + 1)
    let r : ℂ → ℝ := fun z ↦ (C₀ + 1 + 2 * M) * |z.im| + 180 * M * Real.sqrt |z.im|
    have hr_tend : Tendsto r (𝓝 z₀) (𝓝 0) := by
      have hr : Continuous r := by dsimp [r]; fun_prop
      simpa [r, hz₀] using hr.continuousAt (x := z₀) |>.tendsto
    have hdiff : Tendsto (fun z ↦ graphMap f z - g z) (𝓝 z₀) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hr_tend
      filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      by_cases hzim : z.im = 0
      · simp [graphMap_im_zero hzim, g, r, hzim]
      · have hs := abs_pos.mpr hzim
        have hs1 : |z.im| ≤ 1 := by
          simpa [hz₀] using (Complex.abs_im_le_norm (z - z₀)).trans hz.le
        have hxR : |z.re| ≤ |z₀.re| + 1 := by
          have hre : |z.re - z₀.re| ≤ 1 := by
            simpa using (Complex.abs_re_le_norm (z - z₀)).trans hz.le
          linarith [abs_sub_abs_le_abs_sub z.re z₀.re]
        have hux := abs_mollUx_bound_box hf hxR hzim
        rw [abs_of_nonpos (Real.log_nonpos hs.le hs1)] at hux
        have hslog : |z.im| * (-Real.log |z.im|) ≤ 2 * Real.sqrt |z.im| := by
          have hsq : -Real.log |z.im| = 2 * Real.log (1 / Real.sqrt |z.im|) := by
            rw [one_div, Real.log_inv, Real.log_sqrt hs.le]; ring
          have hm := mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hs))) hs.le
          have hsimp : |z.im| * (1 / Real.sqrt |z.im| - 1) = Real.sqrt |z.im| - |z.im| := by
            have hq := Real.mul_self_sqrt hs.le; field_simp [(Real.sqrt_pos.mpr hs).ne']; linarith
          rw [hsimp] at hm; rw [hsq]; linarith
        rw [graphMap_im_ne hzim, show (((z.re - z.im * mollUx f z.re |z.im| : ℝ) : ℂ) +
              ((z.im + mollU f z.re |z.im| : ℝ) : ℂ) * I) - g z =
            ((-(z.im * mollUx f z.re |z.im|) : ℝ) : ℂ) +
            ((z.im + (mollU f z.re |z.im| - f z.re) : ℝ) : ℂ) * I by dsimp [g]; push_cast; ring]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
          add_zero, add_im, mul_im, zero_add, abs_neg, abs_mul]
        dsimp [r]
        nlinarith [mul_le_mul_of_nonneg_left hux hs.le,
          abs_add_le z.im (mollU f z.re |z.im| - f z.re), (moll_bounds hf z.re hs).1]
    simpa [ContinuousAt, graphMap_im_zero hz₀, g] using hdiff.add hg.continuousAt.tendsto
  · exact (hasFDerivAt_graphMap hf_cont hz₀).continuousAt

/-! ### 4. Graph-domain separation, global injectivity, properness, and homeomorphism -/

private lemma graphMap_im_sub_graph_sign {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    (hM1 : 1000 * M ≤ 1) {z : ℂ} (hz : z.im ≠ 0) :
    0 < ((graphMap f z).im - f (graphMap f z).re) / z.im := by
  obtain ⟨_, hM, _⟩ := Real.isZygmundWith_iff.mp hf
  set x := z.re; set y := z.im; set s := |y|; have hs := abs_pos.mpr hz; set a := mollUx f x s
  have hX : (graphMap f z).re = x - y * a := by rw [graphMap_im_ne hz]; simp [a, x, y, s]
  have hY : (graphMap f z).im = y + mollU f x s := by rw [graphMap_im_ne hz]; simp [x, y, s]
  have hf_ap := abs_sub_linear_mollUx_general hf x hs (graphMap f z).re
  rw [show (graphMap f z).re - x = -y * a by linarith, abs_mul, abs_neg,
    show |y| * |a| / |y| = |a| by field_simp [hs.ne']] at hf_ap
  have hlog : |a| * (1 + |Real.log (|a|)|) ≤ 2 * (1 + a ^ 2) := by
    rw [← sq_abs a]
    rcases eq_or_lt_of_le (abs_nonneg a) with h0 | hpos
    · rw [← h0]; simp
    · rcases le_total |a| 1 with hle | hge
      · rw [abs_of_nonpos (Real.log_nonpos hpos.le hle)]
        have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos))
          hpos.le
        rw [one_div, Real.log_inv, mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at h1
        nlinarith [sq_nonneg |a|]
      · rw [abs_of_nonneg (Real.log_nonneg hge)]
        nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hpos.le,
          sq_nonneg (|a| - 1)]
  have h_cf : |f (graphMap f z).re - f x + y * a ^ 2| ≤ 120 * M * s * (3 + 2 * a ^ 2) := by
    rw [show f (graphMap f z).re - f x + y * a ^ 2 =
      f (graphMap f z).re - f x - mollUx f x s * (-y * a) by dsimp [a]; ring]
    nlinarith [mul_le_mul_of_nonneg_left hlog hs.le]
  have hnum : |(graphMap f z).im - f (graphMap f z).re - y * (1 + a ^ 2)| ≤
      362 * M * s * (1 + a ^ 2) := by
    rw [hY, show y + mollU f x s - f (graphMap f z).re - y * (1 + a ^ 2) =
      (mollU f x s - f x) - (f (graphMap f z).re - f x + y * a ^ 2) by ring]
    have : 0 ≤ 122 * M * s * a ^ 2 := by positivity
    linarith [(abs_sub _ _).trans (add_le_add (moll_bounds hf x hs).1 h_cf)]
  have hq : |((graphMap f z).im - f (graphMap f z).re) / y - (1 + a ^ 2)| ≤
      (1 / 2 : ℝ) * (1 + a ^ 2) := by
    rw [show ((graphMap f z).im - f (graphMap f z).re) / y - (1 + a ^ 2) =
        ((graphMap f z).im - f (graphMap f z).re - y * (1 + a ^ 2)) / y by field_simp [hz],
      abs_div, div_le_iff₀ hs]
    exact hnum.trans (by
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : 362 * M ≤ 1 / 2)
        (by positivity : 0 ≤ s * (1 + a ^ 2))])
  linarith [(abs_le.mp hq).1, sq_nonneg a]

private lemma rotated_projection_approx {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    (x₁ : ℝ) {d : ℝ} (hd : 0 < d) (z : ℂ) (hx : |z.re - x₁| ≤ d) (hy : |z.im| ≤ 4 * d) :
    ‖((1 : ℂ) + (mollUx f x₁ d : ℂ) * I)⁻¹ * (graphMap f z - ((x₁ : ℂ) + (f x₁ : ℂ) * I)) -
      (z - (x₁ : ℂ))‖ ≤ 2000 * M * d := by
  obtain ⟨_, hM, _⟩ := Real.isZygmundWith_iff.mp hf
  set α := mollUx f x₁ d; set A : ℂ := (1 : ℂ) + (α : ℂ) * I
  set w := graphMap f z - ((x₁ : ℂ) + (f x₁ : ℂ) * I); set v := z - (x₁ : ℂ)
  set err : ℂ := w - A * v
  have hA_ge : 1 ≤ ‖A‖ := one_le_norm_one_add_mul_I α
  have hA_ne : A ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [show A⁻¹ * w - v = A⁻¹ * err by
      dsimp only [err]; rw [mul_sub A⁻¹ w (A * v), inv_mul_cancel_left₀ hA_ne], norm_mul, norm_inv]
  have h_im : |err.im| ≤ 88 * M * d := by
    have hfl : |f z.re - f x₁ - α * (z.re - x₁)| ≤ 80 * M * d :=
      abs_sub_linear_mollUx_le hf x₁ hd (by linarith)
    by_cases hzim : z.im = 0
    · rw [show err.im = f z.re - f x₁ - α * (z.re - x₁) by
        dsimp [err, w, v, A]; rw [graphMap_im_zero hzim]; simp [hzim]]; nlinarith
    · have hs := abs_pos.mpr hzim
      rw [show err.im = (mollU f z.re |z.im| - f z.re) + (f z.re - f x₁ - α * (z.re - x₁)) by
        dsimp [err, w, v, A]; rw [graphMap_im_ne hzim]; simp; ring]
      nlinarith [abs_add_le (mollU f z.re |z.im| - f z.re) (f z.re - f x₁ - α * (z.re - x₁)),
        (moll_bounds hf z.re hs).1]
  have h_re : |err.re| ≤ 1500 * M * d := by
    by_cases hzim : z.im = 0
    · rw [show err.re = 0 by dsimp [err, w, v, A]; rw [graphMap_im_zero hzim]; simp [hzim],
        abs_zero]; positivity
    · have hs := abs_pos.mpr hzim
      rw [show err.re = z.im * (α - mollUx f z.re |z.im|) by
        dsimp [err, w, v, A]; rw [graphMap_im_ne hzim]; simp; ring, abs_mul]
      have hux_x : |α - mollUx f z.re d| ≤ 30 * M := by
        have h1 := abs_mollUx_sub_x_le hf hd x₁ z.re; rw [abs_sub_comm x₁ z.re] at h1
        have h2 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 30 * M / d by positivity)
        rw [div_mul_cancel₀ _ hd.ne'] at h2; exact h1.trans h2
      have hux_s : |z.im| * |mollUx f z.re d - mollUx f z.re (|z.im|)| ≤ 1100 * M * d := by
        rcases le_total |z.im| d with hle | hge
        · have hs1 := abs_mollUx_sub_scale_le hf z.re hs hle
          have hlog : |z.im| * Real.log (d / |z.im|) ≤ d := by
            have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hd hs)) hs.le
            rw [show |z.im| * (d / |z.im| - 1) = d - |z.im| by field_simp [hs.ne']] at h1; linarith
          nlinarith [mul_le_mul_of_nonneg_left hs1 hs.le]
        · have hs1 := abs_mollUx_sub_scale_le hf z.re hd hge; rw [abs_sub_comm] at hs1
          have hlog : Real.log (|z.im| / d) ≤ 3 := by
            linarith [Real.log_le_sub_one_of_pos (div_pos hs hd), (div_le_iff₀ hd).mpr hy]
          nlinarith [mul_le_mul hy (hs1.trans (by nlinarith) : _ ≤ 270 * M)
            (abs_nonneg _) (by positivity)]
      have htr := abs_add_le (α - mollUx f z.re d) (mollUx f z.re d - mollUx f z.re (|z.im|))
      rw [sub_add_sub_cancel] at htr
      nlinarith [mul_le_mul_of_nonneg_left htr hs.le, mul_le_mul_of_nonneg_left hux_x hs.le]
  have herr_n : ‖err‖ ≤ 2000 * M * d := by
    nlinarith [Complex.norm_le_abs_re_add_abs_im err, mul_nonneg hM hd.le]
  calc ‖A‖⁻¹ * ‖err‖ ≤ 1 * (2000 * M * d) :=
        mul_le_mul (inv_le_one_of_one_le₀ hA_ge) herr_n (norm_nonneg _) zero_le_one
    _ = 2000 * M * d := one_mul _

private lemma injective_graphMap_upper {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    (hM1 : 100000 * M ≤ 1) {z₁ z₂ : ℂ} (hz₂ : 0 < z₂.im) (hle : z₂.im ≤ z₁.im)
    (heq : graphMap f z₁ = graphMap f z₂) : z₁ = z₂ := by
  obtain ⟨hf_cont, hM, _⟩ := Real.isZygmundWith_iff.mp hf
  by_contra hne
  set d := |z₁.re - z₂.re| + |z₁.im - z₂.im|
  have hd : 0 < d := by
    by_contra hnp; push Not at hnp
    exact hne (Complex.ext
      (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [abs_nonneg (z₁.im - z₂.im)])))
      (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [abs_nonneg (z₁.re - z₂.re)]))))
  by_cases hclose : d ≤ z₁.im / 4
  · set a₁ := mollUx f z₁.re |z₁.im|
    let A : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mulLeftRight ℝ ℂ ((1 : ℂ) + (a₁ : ℂ) * I) 1
    let g : ℂ → ℂ := fun z ↦ graphMap f z - A z
    have hseg : ∀ z ∈ segment ℝ z₂ z₁, z₁.im / 2 ≤ z.im ∧ z.im ≤ z₁.im ∧ |z.re - z₁.re| ≤ d := by
      rintro z hz; rw [segment_eq_image] at hz; obtain ⟨t, ht, rfl⟩ := hz
      have hi : ((1 - t) • z₂ + t • z₁).im = z₁.im - (1 - t) * (z₁.im - z₂.im) := by
        simp [Complex.real_smul]; ring
      have hr : ((1 - t) • z₂ + t • z₁).re - z₁.re = -(1 - t) * (z₁.re - z₂.re) := by
        simp [Complex.real_smul]; ring
      have h1t : (1 - t) * (z₁.im - z₂.im) ≤ d :=
        (mul_le_of_le_one_left (by linarith) (by linarith [ht.1])).trans
          (by dsimp [d]; linarith [le_abs_self (z₁.im - z₂.im), abs_nonneg (z₁.re - z₂.re)])
      refine ⟨by rw [hi]; linarith, by rw [hi]; nlinarith [ht.2], ?_⟩
      rw [hr, abs_mul, abs_neg, abs_of_nonneg (by linarith [ht.2])]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith [ht.1] : 1 - t ≤ 1)
        (abs_nonneg (z₁.re - z₂.re)), abs_nonneg (z₁.im - z₂.im)]
    have hbd : ∀ z ∈ segment ℝ z₂ z₁, ‖fderiv ℝ g z‖ ≤ 1 / 2 := fun z hz ↦ by
      have hz_pos : 0 < z.im := by linarith [(hseg z hz).1]
      have hz1_pos : 0 < z₁.im := lt_of_lt_of_le hz₂ hle
      rw [((hasFDerivAt_graphMap hf_cont hz_pos.ne').fun_sub A.hasFDerivAt).fderiv,
        ← (hasFDerivAt_graphMap hf_cont hz_pos.ne').fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      rw [sub_apply, show A v = ((1 : ℂ) + (a₁ : ℂ) * I) * v by simp [A]; ring,
        fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
      have ⟨hdz, hdzb⟩ := wirtinger_graphMap_bounds hf hz_pos.ne'
      have ha_diff : |mollUx f z.re (|z.im|) - a₁| ≤ 100 * M := by
        dsimp [a₁]; rw [abs_of_pos hz_pos, abs_of_pos hz1_pos]
        have h1 := abs_mollUx_sub_x_le hf hz1_pos z.re z₁.re
        have h2 := abs_mollUx_sub_scale_le hf z.re hz_pos (hseg z hz).2.1; rw [abs_sub_comm] at h2
        have hlog : Real.log (z₁.im / z.im) ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (div_pos hz1_pos hz_pos),
            (div_le_iff₀ hz_pos).mpr (by linarith [(hseg z hz).1] : z₁.im ≤ 2 * z.im)]
        have h1' : (30 * M / z₁.im) * |z.re - z₁.re| ≤ 10 * M := by
          have := mul_le_mul_of_nonneg_left ((hseg z hz).2.2.trans hclose)
            (show 0 ≤ 30 * M / z₁.im by positivity)
          rw [show 30 * M / z₁.im * (z₁.im / 4) = 15 / 2 * M by field_simp [hz1_pos.ne']; ring]
            at this; linarith
        have htr := abs_add_le (mollUx f z.re z.im - mollUx f z.re z₁.im)
          (mollUx f z.re z₁.im - mollUx f z₁.re z₁.im)
        rw [sub_add_sub_cancel] at htr
        nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 90 * M by positivity)]
      have hcoef : ‖planarWirtingerDeriv (graphMap f) z - ((1 : ℂ) + (a₁ : ℂ) * I)‖ ≤ 170 * M := by
        have ht := norm_add_le (planarWirtingerDeriv (graphMap f) z -
            ((1 : ℂ) + (mollUx f z.re |z.im| : ℂ) * I)) (((mollUx f z.re |z.im| - a₁ : ℝ) : ℂ) * I)
        rw [show planarWirtingerDeriv (graphMap f) z - ((1 : ℂ) + (mollUx f z.re |z.im| : ℂ) * I) +
            (((mollUx f z.re |z.im| - a₁ : ℝ) : ℂ) * I) =
          planarWirtingerDeriv (graphMap f) z - ((1 : ℂ) + (a₁ : ℂ) * I) by push_cast; ring,
          norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at ht; linarith
      rw [show planarWirtingerDeriv (graphMap f) z * v +
          planarWirtingerDerivBar (graphMap f) z * conj v - ((1 : ℂ) + (a₁ : ℂ) * I) * v =
        (planarWirtingerDeriv (graphMap f) z - ((1 : ℂ) + (a₁ : ℂ) * I)) * v +
          planarWirtingerDerivBar (graphMap f) z * conj v by ring]
      have ht := norm_add_le ((planarWirtingerDeriv (graphMap f) z - ((1 : ℂ) + (a₁ : ℂ) * I)) * v)
        (planarWirtingerDerivBar (graphMap f) z * conj v)
      rw [norm_mul, norm_mul, Complex.norm_conj] at ht
      nlinarith [mul_le_mul_of_nonneg_right hcoef (norm_nonneg v),
        mul_le_mul_of_nonneg_right hdzb (norm_nonneg v), norm_nonneg v]
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦
      (hasFDerivAt_graphMap hf_cont (by linarith [(hseg z hz).1])).differentiableAt.fun_sub
        A.differentiableAt) hbd (convex_segment z₂ z₁)
      (left_mem_segment ℝ z₂ z₁) (right_mem_segment ℝ z₂ z₁)
    rw [show g z₁ - g z₂ = -(((1 : ℂ) + (a₁ : ℂ) * I) * (z₁ - z₂)) by
      dsimp [g]; rw [heq]; simp [A]; ring, norm_neg, norm_mul] at hmvt
    have hnpos : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    linarith [mul_le_mul_of_nonneg_right (one_le_norm_one_add_mul_I a₁) hnpos.le]
  · push Not at hclose
    have hp1 := rotated_projection_approx hf z₁.re hd z₁ (by simp [hd.le])
      (by rw [abs_of_pos (lt_of_lt_of_le hz₂ hle)]; linarith)
    have hp2 := rotated_projection_approx hf z₁.re hd z₂
      (by rw [abs_sub_comm]; linarith [abs_nonneg (z₁.im - z₂.im)])
      (by rw [abs_of_pos hz₂]; linarith)
    rw [heq] at hp1
    set Q : ℂ := ((1 : ℂ) + (mollUx f z₁.re d : ℂ) * I)⁻¹ *
      (graphMap f z₂ - ((z₁.re : ℂ) + (f z₁.re : ℂ) * I))
    have ht := norm_sub_le (Q - (z₂ - (z₁.re : ℂ))) (Q - (z₁ - (z₁.re : ℂ)))
    rw [show Q - (z₂ - (z₁.re : ℂ)) - (Q - (z₁ - (z₁.re : ℂ))) = z₁ - z₂ by ring] at ht
    have h1 := Complex.abs_re_le_norm (z₁ - z₂); have h2 := Complex.abs_im_le_norm (z₁ - z₂)
    simp only [sub_re, sub_im] at h1 h2; dsimp [d] at *; nlinarith

private lemma injective_graphMap {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    (hM1 : 100000 * M ≤ 1) : Function.Injective (graphMap f) := by
  have h1000 : 1000 * M ≤ 1 := by linarith [(Real.isZygmundWith_iff.mp hf).2.1]
  have hf_neg : Real.IsZygmundWith M (fun x ↦ -f x) := by
    simpa [abs_neg, abs_one, one_mul] using isZygmundWith_mul hf (-1)
  have hneg_s : ∀ {z : ℂ}, z.im < 0 → (graphMap f z).im - f (graphMap f z).re < 0 := fun hz ↦ by
    rcases div_pos_iff.mp (graphMap_im_sub_graph_sign hf h1000 hz.ne) with
      ⟨_, h2⟩ | ⟨h1, _⟩ <;> [linarith; exact h1]
  have hpos_s : ∀ {z : ℂ}, 0 < z.im → 0 < (graphMap f z).im - f (graphMap f z).re := fun hz ↦ by
    rcases div_pos_iff.mp (graphMap_im_sub_graph_sign hf h1000 hz.ne') with
      ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact h1; linarith]
  have hzero_s : ∀ {z : ℂ}, z.im = 0 → (graphMap f z).im - f (graphMap f z).re = 0 := fun hz ↦ by
    rw [graphMap_im_zero hz]; simp
  intro z₁ z₂ heq
  have hsg : (graphMap f z₁).im - f (graphMap f z₁).re =
      (graphMap f z₂).im - f (graphMap f z₂).re := by rw [heq]
  rcases lt_trichotomy z₁.im 0 with h1 | h1 | h1
  · have h2 : z₂.im < 0 := lt_of_not_ge fun h ↦ by
      rcases eq_or_lt_of_le h with h0 | hp
      · linarith [hneg_s h1, hzero_s h0.symm]
      · linarith [hneg_s h1, hpos_s hp]
    have hlow : ∀ w₁ w₂ : ℂ, w₁.im ≤ w₂.im → w₂.im < 0 → graphMap f w₁ = graphMap f w₂ →
        w₁ = w₂ := fun w₁ w₂ hle hw₂ hw ↦ by
      simpa using congrArg conj (injective_graphMap_upper hf_neg hM1
        (z₁ := conj w₁) (z₂ := conj w₂) (by simp [hw₂]) (by simp [hle])
        (by rw [graphMap_conj_neg, graphMap_conj_neg, hw]))
    rcases le_total z₁.im z₂.im with h | h
    · exact hlow z₁ z₂ h h2 heq
    · exact (hlow z₂ z₁ h h1 heq.symm).symm
  · have h2 : z₂.im = 0 := by
      rcases lt_trichotomy z₂.im 0 with h | h | h
      · linarith [hzero_s h1, hneg_s h]
      · exact h
      · linarith [hzero_s h1, hpos_s h]
    have hre := congrArg Complex.re heq
    rw [graphMap_im_zero h1, graphMap_im_zero h2] at hre
    exact Complex.ext (by simpa using hre) (by linarith)
  · have h2 : 0 < z₂.im := lt_of_not_ge fun h ↦ by
      rcases eq_or_lt_of_le h with h0 | hn
      · linarith [hpos_s h1, hzero_s h0]
      · linarith [hpos_s h1, hneg_s hn]
    rcases le_total z₂.im z₁.im with h | h
    · exact injective_graphMap_upper hf hM1 h2 h heq
    · exact (injective_graphMap_upper hf hM1 h1 h heq.symm).symm

private lemma isProperMap_graphMap {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    (hM1 : 100000 * M ≤ 1) : IsProperMap (graphMap f) := by
  have hcoerc : ∀ z : ℂ, (1 / 4 : ℝ) * ‖z‖ ≤ ‖graphMap f z - graphMap f 0‖ := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz]
    · set d := |z.re| + |z.im|
      have hd : 0 < d := by linarith [Complex.norm_le_abs_re_add_abs_im z, norm_pos_iff.mpr hz]
      have hp := rotated_projection_approx hf 0 hd z (by simp [d, abs_nonneg])
        (by dsimp [d]; linarith [abs_nonneg z.re, abs_nonneg z.im])
      rw [show ((0 : ℝ) : ℂ) + (f 0 : ℂ) * I = graphMap f 0 by
            rw [graphMap_im_zero Complex.zero_im]; simp, Complex.ofReal_zero, sub_zero] at hp
      set A : ℂ := (1 : ℂ) + (mollUx f 0 d : ℂ) * I
      have htri : ‖z‖ - ‖A‖⁻¹ * ‖graphMap f z - graphMap f 0‖ ≤ 2000 * M * d := by
        rw [← norm_inv, ← norm_mul]
        linarith [norm_sub_norm_le z (A⁻¹ * (graphMap f z - graphMap f 0)),
          norm_sub_rev z (A⁻¹ * (graphMap f z - graphMap f 0))]
      have h1 := mul_le_mul_of_nonneg_right
        (inv_le_one_of_one_le₀ (one_le_norm_one_add_mul_I (mollUx f 0 d)))
        (norm_nonneg (graphMap f z - graphMap f 0))
      have hd_le : d ≤ 2 * ‖z‖ := by
        dsimp [d]; linarith [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]
      obtain ⟨_, hM, _⟩ := Real.isZygmundWith_iff.mp hf
      nlinarith [mul_le_mul_of_nonneg_left hd_le (show 0 ≤ 2000 * M by positivity)]
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_graphMap hf, fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  refine (isCompact_closedBall (0 : ℂ) (4 * (max R 0 + ‖graphMap f 0‖))).of_isClosed_subset
    (hK.isClosed.preimage (continuous_graphMap hf)) fun z hz ↦ ?_
  have hw : ‖graphMap f z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
  simp only [Metric.mem_closedBall, dist_zero_right]
  linarith [hcoerc z, norm_sub_le (graphMap f z) (graphMap f 0), le_max_left R 0]

private lemma image_graphMap_upper {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    (hM1 : 100000 * M ≤ 1) : graphMap f '' {z : ℂ | 0 < z.im} = {w : ℂ | f w.re < w.im} := by
  obtain ⟨hf_cont, hM, _⟩ := Real.isZygmundWith_iff.mp hf
  let U : Set ℂ := {z : ℂ | 0 < z.im}; let Ω : Set ℂ := {w : ℂ | f w.re < w.im}
  have hsub : graphMap f '' U ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    rcases div_pos_iff.mp (graphMap_im_sub_graph_sign hf (by linarith) hz.ne') with
      ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact sub_pos.mp h1; exact (not_lt.mpr hz.le h2).elim]
  have hopen : IsOpen (graphMap f '' U) := by
    rw [isOpen_iff_mem_nhds]; rintro _ ⟨z, hz, rfl⟩
    have hstr : HasStrictFDerivAt (graphMap f) (graphMapDeriv f z) z :=
      hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
        (Eventually.mono ((isOpen_ne.preimage continuous_im).mem_nhds hz.ne')
          fun _ h ↦ hasFDerivAt_graphMap hf_cont h) (continuousAt_graphMapDeriv hf_cont hz.ne')
    have hlin_inj : Function.Injective (graphMapDeriv f z) := by
      refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
      have h0 : fderiv ℝ (graphMap f) z v = 0 := by
        rw [(hasFDerivAt_graphMap hf_cont hz.ne').fderiv]; exact hv
      rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar] at h0
      have ⟨hdz, hdzb⟩ := wirtinger_graphMap_bounds hf hz.ne'
      have hdz_ge : 3 / 4 ≤ ‖planarWirtingerDeriv (graphMap f) z‖ := by
        have := norm_sub_norm_le ((1 : ℂ) + (mollUx f z.re |z.im| : ℂ) * I)
          (planarWirtingerDeriv (graphMap f) z)
        rw [norm_sub_rev] at this; nlinarith [one_le_norm_one_add_mul_I (mollUx f z.re |z.im|)]
      have hnorm0 : ‖planarWirtingerDeriv (graphMap f) z * v‖ =
          ‖planarWirtingerDerivBar (graphMap f) z * conj v‖ := by
        rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
      rw [norm_mul, norm_mul, Complex.norm_conj] at hnorm0
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
    let e : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (graphMapDeriv f z).toLinearMap
      ⟨hlin_inj, LinearMap.injective_iff_surjective.mp hlin_inj⟩
      ).toContinuousLinearEquivOfContinuous (graphMapDeriv f z).continuous
    rw [show graphMapDeriv f z = (e : ℂ →L[ℝ] ℂ) by ext; rfl] at hstr
    have hmem : graphMap f '' U ∈ Filter.map (graphMap f) (𝓝 z) :=
      Filter.image_mem_map ((isOpen_lt continuous_const continuous_im).mem_nhds hz)
    rwa [hstr.map_nhds_eq_of_equiv] at hmem
  have hclosed_in : closure (graphMap f '' U) ∩ Ω ⊆ graphMap f '' U := by
    rintro w ⟨hw_cl, hw_Ω⟩
    have hcl := (isProperMap_graphMap hf hM1).isClosedMap _ (isClosed_closure (s := U))
    obtain ⟨z, hz_cl, rfl⟩ := hcl.closure_subset_iff.mpr (image_mono subset_closure) hw_cl
    have hz_nn : 0 ≤ z.im := ((isClosed_le continuous_const continuous_im).closure_subset_iff.mpr
      (fun x hx ↦ le_of_lt (show (0 : ℝ) < x.im from hx))) hz_cl
    rcases eq_or_lt_of_le hz_nn with hz0 | hzpos
    · exfalso; rw [graphMap_im_zero hz0.symm] at hw_Ω; simp [Ω] at hw_Ω
    · exact ⟨z, hzpos, rfl⟩
  have hΩ_conn : IsPreconnected Ω := by
    have hsurj : (fun z : ℂ ↦ (z.re : ℂ) + ((z.im + f z.re : ℝ) : ℂ) * I) '' U = Ω := by
      ext w; simp only [Set.mem_image, U, Ω, Set.mem_ofPred_eq]
      exact ⟨by rintro ⟨z, hz, rfl⟩; simp; linarith,
        fun hw ↦ ⟨(w.re : ℂ) + ((w.im - f w.re : ℝ) : ℂ) * I, by simp; linarith,
          by apply Complex.ext <;> simp⟩⟩
    rw [← hsurj]
    exact (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected.image _
      (by fun_prop : Continuous _).continuousOn
  have hopen_compl : IsOpen (Ω \ (graphMap f '' U)) := by
    rw [show Ω \ (graphMap f '' U) = Ω ∩ (closure (graphMap f '' U))ᶜ by
      ext w; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hcl ↦ h2 (hclosed_in ⟨hcl, h1⟩)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun hm ↦ h2 (subset_closure hm)⟩⟩]
    exact (isOpen_lt (hf_cont.comp continuous_re) continuous_im).inter isClosed_closure.isOpen_compl
  refine Subset.antisymm hsub fun w hw ↦ ?_
  by_contra hnot
  obtain ⟨_, _, hw1, hw2⟩ := hΩ_conn (graphMap f '' U) (Ω \ (graphMap f '' U)) hopen hopen_compl
    (fun z hz ↦ by by_cases h : z ∈ graphMap f '' U <;> [exact Or.inl h; exact Or.inr ⟨hz, h⟩])
    ⟨graphMap f I, hsub ⟨I, by simp [U], rfl⟩, ⟨I, by simp [U], rfl⟩⟩ ⟨w, hw, hw, hnot⟩
  exact hw2.2 hw1

private noncomputable def graphHomeomorph {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    (hM1 : 100000 * M ≤ 1) : ℂ ≃ₜ ℂ :=
  have hsurj : Function.Surjective (graphMap f) := fun w ↦ by
    rcases lt_trichotomy (f w.re) w.im with hlt | heq | hgt
    · obtain ⟨z, _, rfl⟩ : w ∈ graphMap f '' {z : ℂ | 0 < z.im} := by
        rw [image_graphMap_upper hf hM1]; exact hlt
      exact ⟨z, rfl⟩
    · exact ⟨(w.re : ℂ), by rw [graphMap_im_zero (by simp)]; apply Complex.ext <;> simp [heq]⟩
    · have hf_neg : Real.IsZygmundWith M (fun x ↦ -f x) := by
        simpa [abs_neg, abs_one, one_mul] using isZygmundWith_mul hf (-1)
      obtain ⟨z, _, hz⟩ : conj w ∈ graphMap (fun x ↦ -f x) '' {z : ℂ | 0 < z.im} := by
        rw [image_graphMap_upper hf_neg hM1]; simp; linarith
      refine ⟨conj z, ?_⟩
      have h1 := graphMap_conj_neg f (conj z); rw [conj_conj] at h1
      have h2 := congrArg conj h1; rw [conj_conj, hz, conj_conj] at h2; exact h2.symm
  let e := Equiv.ofBijective (graphMap f) ⟨injective_graphMap hf hM1, hsurj⟩
  { toEquiv := e, continuous_toFun := continuous_graphMap hf
    continuous_invFun := by
      rw [continuous_iff_isClosed]; intro s hs
      have hpre : e.invFun ⁻¹' s = graphMap f '' s := by
        ext w; simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun h ↦ ⟨e.symm w, h, e.apply_symm_apply w⟩,
          fun ⟨z, hz, hzw⟩ ↦ by rw [← hzw]; change e.symm (e z) ∈ s; rwa [e.symm_apply_apply]⟩
      rw [hpre]; exact (isProperMap_graphMap hf hM1).isClosedMap s hs }

/-! ### 5. ACL, local `L^2` gradient, dilatation, and vertical scaling `Ψ` -/

private lemma ae_im_ne_zero : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 := by
  rw [ae_iff, show {z : ℂ | ¬z.im ≠ 0} =
      Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ ({0} : Set ℝ)) by ext z; simp,
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma norm_fderiv_graphMap_le {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    {R : ℝ} {z : ℂ} (hx : |z.re| ≤ R) (hz : z.im ≠ 0) :
    ‖fderiv ℝ (graphMap f) z‖ ≤
      (1 + |mollUx f 0 1| + 30 * M * R + 140 * M) + 90 * M * |Real.log (|z.im|)| := by
  obtain ⟨_, hM, _⟩ := Real.isZygmundWith_iff.mp hf
  have hR : 0 ≤ R := (abs_nonneg z.re).trans hx
  have ⟨hdz, hdzb⟩ := wirtinger_graphMap_bounds hf hz
  have hux := abs_mollUx_bound_box hf hx hz
  have h1a : ‖(1 : ℂ) + (mollUx f z.re |z.im| : ℂ) * I‖ ≤ 1 + |mollUx f z.re (|z.im|)| := by
    have h := norm_add_le (1 : ℂ) ((mollUx f z.re |z.im| : ℂ) * I)
    rwa [norm_one, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  have hdz_le : ‖planarWirtingerDeriv (graphMap f) z‖ ≤ 1 + |mollUx f z.re (|z.im|)| + 70 * M := by
    have := norm_add_le (planarWirtingerDeriv (graphMap f) z -
        ((1 : ℂ) + (mollUx f z.re |z.im| : ℂ) * I)) ((1 : ℂ) + (mollUx f z.re |z.im| : ℂ) * I)
    rw [sub_add_cancel] at this; linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
  have ht := norm_add_le (planarWirtingerDeriv (graphMap f) z * v)
    (planarWirtingerDerivBar (graphMap f) z * conj v)
  rw [norm_mul, norm_mul, Complex.norm_conj] at ht; nlinarith [norm_nonneg v]

private lemma isACLOn_graphMap {M : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f) :
    IsACLOn Set.univ (graphMap f) := by
  obtain ⟨hf_cont, hM, _⟩ := Real.isZygmundWith_iff.mp hf
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ _
  refine ⟨?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.mono (ae_iff.mpr (by simp : volume {y : ℝ | ¬y ≠ 0} = 0)) fun y hy _ ↦ ?_
    set R := max (max |a₁| |b₁|) 1
    set K := (1 + |mollUx f 0 1| + 30 * M * R + 140 * M) + 90 * M * |Real.log (|y|)|
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal K) ?_
    have hhd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ graphMap f ((t : ℂ) + (y : ℂ) * I))
        (graphMapDeriv f ((x : ℂ) + (y : ℂ) * I) 1) x := fun x ↦
      (hasFDerivAt_graphMap hf_cont (by simp [hy])).comp_hasDerivAt x
        ((hasDerivAt_id' x).ofReal_comp.add_const ((y : ℂ) * I))
    rw [uIcc_of_le ha₁]
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ)
      (fun x _ ↦ (hhd x).differentiableAt)
      (fun x hx ↦ (Real.le_toNNReal_iff_coe_le (by positivity)).mpr ?_) (convex_Icc a₁ b₁)
    rw [(hhd x).deriv, ← (hasFDerivAt_graphMap hf_cont (by simp [hy])).fderiv]
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (graphMap f) ((x : ℂ) + (y : ℂ) * I)) 1
    rw [norm_one, mul_one] at h1
    have hxR : |x| ≤ R := le_trans (abs_le.mpr
      ⟨by linarith [neg_abs_le a₁, le_max_left |a₁| |b₁|, hx.1],
        by linarith [le_abs_self b₁, le_max_right |a₁| |b₁|, hx.2]⟩) (le_max_left _ _)
    have h2 := norm_fderiv_graphMap_le hf (R := R) (z := (x : ℂ) + (y : ℂ) * I)
      (by simpa using hxR) (by simp [hy])
    exact h1.trans (by simpa [K] using h2)
  · refine Eventually.of_forall fun x ↦ ?_
    set R := max |x| 1; set A := 1 + |mollUx f 0 1| + 30 * M * R + 140 * M
    let g : ℝ → ℂ := fun y ↦ graphMap f ((x : ℂ) + (y : ℂ) * I)
    have hcg : Continuous g := (continuous_graphMap hf).comp
      (continuous_const.add (continuous_ofReal.mul continuous_const))
    have hdg : ∀ y : ℝ, y ≠ 0 →
        HasDerivAt g (deriv g y) y ∧ ‖deriv g y‖ ≤ A + 90 * M * |Real.log (|y|)| := fun y hy ↦ by
      have hz : ((x : ℂ) + (y : ℂ) * I).im ≠ 0 := by simp [hy]
      have hline : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
        simpa using ((hasDerivAt_id' y).ofReal_comp.mul_const I).const_add (x : ℂ)
      have h0 : HasDerivAt g (graphMapDeriv f ((x : ℂ) + (y : ℂ) * I) I) y := by
        dsimp only [g]; exact (hasFDerivAt_graphMap hf_cont hz).comp_hasDerivAt y hline
      have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (graphMap f) ((x : ℂ) + (y : ℂ) * I)) I
      rw [norm_I, mul_one] at h1
      have h2 := norm_fderiv_graphMap_le hf (R := R) (z := (x : ℂ) + (y : ℂ) * I) (by simp [R]) hz
      refine ⟨h0.deriv ▸ h0, ?_⟩
      rw [h0.deriv, ← (hasFDerivAt_graphMap hf_cont hz).fderiv]
      exact h1.trans (by simpa [A] using h2)
    have hdom : IntervalIntegrable (fun y : ℝ ↦ A + 90 * M * |Real.log (|y|)|) volume a₂ b₂ :=
      intervalIntegrable_const.add ((intervalIntegral.intervalIntegrable_log'.abs.congr_ae
        (Eventually.of_forall fun y ↦ by rw [Real.log_abs])).const_mul (90 * M))
    have hid : IntervalIntegrable (deriv g) volume a₂ b₂ := by
      rw [intervalIntegrable_iff]
      refine (intervalIntegrable_iff.mp hdom).mono' (measurable_deriv g).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_uIoc]
      exact Eventually.mono (ae_iff.mpr (by simp : volume {y : ℝ | ¬y ≠ 0} = 0))
        fun y hy _ ↦ (hdg y hy).2
    have hftc : EqOn (fun t ↦ g a₂ + ∫ v in a₂..t, deriv g v) g (uIcc a₂ b₂) := fun t ht ↦ by
      rw [uIcc_of_le ha₂] at ht; dsimp only
      have hsub : ∀ p q, a₂ ≤ p → p < q → q ≤ b₂ → (∀ s ∈ Ioo p q, s ≠ 0) →
          ∫ s in p..q, deriv g s = g q - g p := fun p q hp hpq hq hne ↦
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq.le hcg.continuousOn
          (fun s hs ↦ (hdg s (hne s hs)).1)
          (hid.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le ha₂]; exact ⟨hp, hpq.le.trans hq⟩)
            (by rw [uIcc_of_le ha₂]; exact ⟨hp.trans hpq.le, hq⟩)))
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · simp
      · by_cases h0 : (0 : ℝ) ∈ Ioo a₂ t
        · have h0m : (0 : ℝ) ∈ uIcc a₂ b₂ := by
            rw [uIcc_of_le ha₂]; exact ⟨h0.1.le, h0.2.le.trans ht.2⟩
          have hi1 := hid.mono_set (uIcc_subset_uIcc left_mem_uIcc h0m)
          have hi2 := hid.mono_set (uIcc_subset_uIcc h0m (by rwa [uIcc_of_le ha₂]))
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
            hsub a₂ 0 le_rfl h0.1 (h0.2.le.trans ht.2) (fun s hs ↦ hs.2.ne),
            hsub 0 t h0.1.le h0.2 ht.2 (fun s hs ↦ hs.1.ne')]; ring
        · rw [hsub a₂ t le_rfl hlt ht.2 (fun s hs h0s ↦ h0 (h0s ▸ hs))]; ring
    have hc_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ g a₂) a₂ b₂ :=
      (LipschitzWith.const (g a₂)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact (hc_ac.add (hid.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
      fun t ht ↦ by simpa [Pi.add_apply] using hftc ht

private lemma locallyIntegrableOn_fderiv_sq_graphMap {M : ℝ} {f : ℝ → ℝ}
    (hf : Real.IsZygmundWith M f) :
    LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (graphMap f) z‖ ^ 2) Set.univ volume := by
  obtain ⟨_, hM, _⟩ := Real.isZygmundWith_iff.mp hf
  rw [MeasureTheory.locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro K _ hK
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R := max R₀ 1; have hR1 : 1 ≤ R := le_max_right _ _
  have hlog_rp : ∀ t : ℝ, 0 < t → t ≤ R → Real.log t ^ 2 ≤ 16 * R ^ 4 * t ^ (-1 / 2 : ℝ) := by
    intro t ht htR
    have habs : |Real.log t| ≤ 4 * R ^ 2 * t ^ (-1 / 4 : ℝ) := by
      have hp1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (-1 / 4 : ℝ))
      rw [Real.log_rpow ht] at hp1
      have h3 : t ^ (1 / 4 : ℝ) ≤ R :=
        (Real.rpow_le_rpow ht.le htR (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans
          ((Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans
            (by rw [Real.rpow_one]))
      have h4 : t ≤ R ^ 2 * t ^ (-1 / 4 : ℝ) := by
        calc t = t * t ^ (1 / 4 : ℝ) * t ^ (-1 / 4 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add ht]; norm_num
          _ ≤ (R * R) * t ^ (-1 / 4 : ℝ) := mul_le_mul_of_nonneg_right
              (mul_le_mul htR h3 (by positivity) (by linarith)) (Real.rpow_pos_of_pos ht _).le
          _ = R ^ 2 * t ^ (-1 / 4 : ℝ) := by ring
      have : 1 ≤ R ^ 2 := by nlinarith
      exact abs_le.mpr ⟨by nlinarith [Real.rpow_pos_of_pos ht (-1 / 4 : ℝ)],
        by nlinarith [Real.log_le_sub_one_of_pos ht, Real.rpow_pos_of_pos ht (-1 / 4 : ℝ)]⟩
    have hsq : Real.log t ^ 2 ≤ (4 * R ^ 2 * t ^ (-1 / 4 : ℝ)) ^ 2 := by
      rw [← sq_abs (Real.log t)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [mul_pow, ← Real.rpow_natCast (t ^ (-1 / 4 : ℝ)) 2, ← Real.rpow_mul ht.le] at hsq
    norm_num at hsq; linarith
  let S : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Icc (-R) R ×ˢ Icc (-R) R)
  have hsub : K ⊆ S := fun z hz ↦ by
    have hn : ‖z‖ ≤ R := le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hz)
      (le_max_left _ _)
    exact ⟨abs_le.mp ((Complex.abs_re_le_norm z).trans hn),
      abs_le.mp ((Complex.abs_im_le_norm z).trans hn)⟩
  refine IntegrableOn.mono_set ?_ hsub
  set A := 1 + |mollUx f 0 1| + 30 * M * R + 140 * M; set B := 2 * (90 * M) ^ 2 * (16 * R ^ 4)
  have hrp_int : IntegrableOn (fun y : ℝ ↦ |y| ^ (-1 / 2 : ℝ)) (Icc (-R) R) volume := by
    have hp : IntervalIntegrable (fun y : ℝ ↦ y ^ (-1 / 2 : ℝ)) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h1 : IntegrableOn (fun y : ℝ ↦ |y| ^ (-1 / 2 : ℝ)) (Icc 0 R) volume :=
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hp).congr_set_ae
        Ioc_ae_eq_Icc.symm).congr_fun (fun y hy ↦ by rw [abs_of_nonneg hy.1]) measurableSet_Icc
    have h2 : IntegrableOn (fun y : ℝ ↦ |y| ^ (-1 / 2 : ℝ)) (Icc (-R) 0) volume := by
      have hneg := (IntervalIntegrable.iff_comp_neg (a := 0) (b := R)).mp hp; rw [neg_zero] at hneg
      exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        hneg.symm).congr_set_ae Ioc_ae_eq_Icc.symm).congr_fun
          (fun y hy ↦ by rw [abs_of_nonpos hy.2]) measurableSet_Icc
    rw [← Icc_union_Icc_eq_Icc (by linarith : -R ≤ 0) (by linarith : (0 : ℝ) ≤ R)]
    exact h2.union h1
  have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ 2 * A ^ 2 + B * |p.2| ^ (-1 / 2 : ℝ))
      (Icc (-R) R ×ˢ Icc (-R) R) volume := by
    rw [Measure.volume_eq_prod]
    have hfin : volume (Icc (-R) R) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
    have hfin2 : (volume.prod volume) (Icc (-R) R ×ˢ Icc (-R) R) ≠ ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hfin hfin
    exact (integrableOn_const hfin2).add (by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact Integrable.mul_prod (integrableOn_const (C := B) hfin) hrp_int)
  have hdom : IntegrableOn (fun z : ℂ ↦ 2 * A ^ 2 + B * |z.im| ^ (-1 / 2 : ℝ)) S volume :=
    (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding).mpr hprod
  refine hdom.mono' ((measurable_fderiv ℝ (graphMap f)).norm.pow_const 2).aestronglyMeasurable ?_
  rw [ae_restrict_iff' ((measurableSet_Icc.prod measurableSet_Icc).preimage
    Complex.measurableEquivRealProd.measurable)]
  refine ae_im_ne_zero.mono fun z hz hzm ↦ ?_
  have hbd := norm_fderiv_graphMap_le hf (abs_le.mpr hzm.1) hz
  have hsq : ‖fderiv ℝ (graphMap f) z‖ ^ 2 ≤
      2 * A ^ 2 + 2 * (90 * M) ^ 2 * Real.log (|z.im|) ^ 2 := by
    nlinarith [sq_nonneg (A - 90 * M * |Real.log (|z.im|)|), sq_abs (Real.log (|z.im|)),
      norm_nonneg (fderiv ℝ (graphMap f) z)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [mul_le_mul_of_nonneg_left (hlog_rp |z.im| (abs_pos.mpr hz) (abs_le.mpr hzm.2))
    (show 0 ≤ 2 * (90 * M) ^ 2 by positivity)]

private noncomputable def vertScaleCLE (c : ℝ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  let f1 : ℂ →L[ℝ] ℂ := ofRealCLM.comp reCLM +
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I).comp (c⁻¹ • imCLM)
  let f2 : ℂ →L[ℝ] ℂ := ofRealCLM.comp reCLM +
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I).comp (c • imCLM)
  { toLinearEquiv := LinearEquiv.ofLinearMap f1.toLinearMap f2.toLinearMap
      (LinearMap.ext fun z ↦ by
        apply Complex.ext <;> simp [f1, f2, Complex.real_smul, inv_mul_cancel_left₀ hc])
      (LinearMap.ext fun z ↦ by
        apply Complex.ext <;> simp [f1, f2, Complex.real_smul, mul_inv_cancel_left₀ hc])
    continuous_toFun := f1.continuous, continuous_invFun := f2.continuous }

private lemma vertScaleCLE_apply (c : ℝ) (hc : c ≠ 0) (z : ℂ) :
    vertScaleCLE c hc z = (z.re : ℂ) + ((c⁻¹ * z.im : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [vertScaleCLE, Complex.real_smul]

private lemma wirtinger_vertScale_comp_bounds {M c : ℝ} {f : ℝ → ℝ} (hf : Real.IsZygmundWith M f)
    (hc : 0 < c) (hc1 : c ≤ 1) (hM1 : 100000 * M ≤ 1) {z : ℂ} (hz : z.im ≠ 0) :
    let L := vertScaleCLE c hc.ne'; let Ψ : ℂ → ℂ := (L : ℂ → ℂ) ∘ graphMap f
    DifferentiableAt ℝ Ψ z ∧ 0 < complexJacobian Ψ z ∧
      ‖planarWirtingerDerivBar Ψ z‖ ≤ ((2 - c) / (2 + c)) * ‖planarWirtingerDeriv Ψ z‖ := by
  obtain ⟨hf_cont, hM, _⟩ := Real.isZygmundWith_iff.mp hf
  set L := vertScaleCLE c hc.ne'; set Ψ : ℂ → ℂ := (L : ℂ → ℂ) ∘ graphMap f
  set kΨ : ℝ := (2 - c) / (2 + c); set a : ℝ := (1 + c⁻¹) / 2; set b : ℝ := (1 - c⁻¹) / 2
  have hΦ_d := (hasFDerivAt_graphMap hf_cont hz).differentiableAt
  have hL_d : DifferentiableAt ℝ (L : ℂ → ℂ) (graphMap f z) := (L : ℂ →L[ℝ] ℂ).differentiableAt
  set p := planarWirtingerDeriv (graphMap f) z; set q := planarWirtingerDerivBar (graphMap f) z
  have ⟨hdz, hdzb⟩ := wirtinger_graphMap_bounds hf hz
  have hdz_ge : 3 / 4 ≤ ‖p‖ := by
    have := norm_sub_norm_le ((1 : ℂ) + (mollUx f z.re |z.im| : ℂ) * I) p
    rw [norm_sub_rev] at this; nlinarith [one_le_norm_one_add_mul_I (mollUx f z.re |z.im|)]
  have hΦ_r : ‖q‖ ≤ (1 / 3 : ℝ) * ‖p‖ := by nlinarith
  have hLfd : fderiv ℝ (L : ℂ → ℂ) (graphMap f z) = (L : ℂ →L[ℝ] ℂ) :=
    (L : ℂ →L[ℝ] ℂ).hasFDerivAt.fderiv
  have hLw : planarWirtingerDeriv (L : ℂ → ℂ) (graphMap f z) = (a : ℂ) := by
    rw [planarWirtingerDeriv_eq_fderiv, hLfd]; change (2 : ℂ)⁻¹ * (L 1 - I * L I) = (a : ℂ)
    rw [vertScaleCLE_apply, vertScaleCLE_apply]; apply Complex.ext <;> simp [a]; ring
  have hLwb : planarWirtingerDerivBar (L : ℂ → ℂ) (graphMap f z) = (b : ℂ) := by
    rw [planarWirtingerDerivBar_eq_fderiv, hLfd]; change (2 : ℂ)⁻¹ * (L 1 + I * L I) = (b : ℂ)
    rw [vertScaleCLE_apply, vertScaleCLE_apply]; apply Complex.ext <;> simp [b]; ring
  have hnorm_ab : ∀ u v : ℂ, ‖(a : ℂ) * u + (b : ℂ) * conj v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2 + 2 * a * b * (u * v).re := fun u v ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      conj_re, add_im, mul_im, conj_im, add_zero]; ring
  have hX : ‖planarWirtingerDeriv Ψ z‖ ^ 2 =
      a ^ 2 * ‖p‖ ^ 2 + b ^ 2 * ‖q‖ ^ 2 + 2 * a * b * (p * q).re := by
    rw [planarWirtingerDeriv_comp hL_d hΦ_d, hLw, hLwb, hnorm_ab]
  have hY : ‖planarWirtingerDerivBar Ψ z‖ ^ 2 =
      a ^ 2 * ‖q‖ ^ 2 + b ^ 2 * ‖p‖ ^ 2 + 2 * a * b * (p * q).re := by
    rw [planarWirtingerDerivBar_comp hL_d hΦ_d, hLw, hLwb, hnorm_ab, mul_comm q p]
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hbn : 0 ≤ -b := by dsimp [b]; linarith [(one_le_inv₀ hc).mpr hc1]
  have hJ_pos : 0 < complexJacobian Ψ z := by
    rw [complexJacobian_apply, hX, hY,
      show a ^ 2 * ‖p‖ ^ 2 + b ^ 2 * ‖q‖ ^ 2 + 2 * a * b * (p * q).re -
          (a ^ 2 * ‖q‖ ^ 2 + b ^ 2 * ‖p‖ ^ 2 + 2 * a * b * (p * q).re) =
        c⁻¹ * (‖p‖ ^ 2 - ‖q‖ ^ 2) by dsimp [a, b]; ring]
    exact mul_pos (inv_pos.mpr hc) (by nlinarith [norm_nonneg q])
  have hlin : -b * ‖p‖ + a * ‖q‖ ≤ kΨ * (a * ‖p‖ - b * ‖q‖) := by
    have hid : kΨ * (a * ‖p‖ - b * ‖q‖) - (-b * ‖p‖ + a * ‖q‖) =
        (1 / (2 + c)) * (‖p‖ - 3 * ‖q‖) := by
      dsimp [kΨ, a, b]; field_simp [hc.ne', (by linarith : 2 + c ≠ 0)]; ring
    have : 0 ≤ (1 / (2 + c)) * (‖p‖ - 3 * ‖q‖) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hkΨ_nn : 0 ≤ kΨ := div_nonneg (by linarith) (by linarith)
  have hkΨ_lt : kΨ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hre_ge : 0 ≤ ‖p‖ * ‖q‖ + (p * q).re := by
    have h1 : |(p * q).re| ≤ ‖p‖ * ‖q‖ := by simpa [norm_mul] using Complex.abs_re_le_norm (p * q)
    linarith [(abs_le.mp h1).1]
  have hsq : ‖planarWirtingerDerivBar Ψ z‖ ^ 2 ≤ (kΨ * ‖planarWirtingerDeriv Ψ z‖) ^ 2 := by
    rw [mul_pow, hX, hY]
    have hdiff : kΨ ^ 2 * (a ^ 2 * ‖p‖ ^ 2 + b ^ 2 * ‖q‖ ^ 2 + 2 * a * b * (p * q).re) -
          (a ^ 2 * ‖q‖ ^ 2 + b ^ 2 * ‖p‖ ^ 2 + 2 * a * b * (p * q).re) =
        ((kΨ * (a * ‖p‖ - b * ‖q‖)) ^ 2 - (-b * ‖p‖ + a * ‖q‖) ^ 2) +
        (1 - kΨ ^ 2) * (2 * a * (-b)) * (‖p‖ * ‖q‖ + (p * q).re) := by ring
    have h1 : 0 ≤ (kΨ * (a * ‖p‖ - b * ‖q‖)) ^ 2 - (-b * ‖p‖ + a * ‖q‖) ^ 2 := by
      nlinarith [mul_nonneg hbn (norm_nonneg p), mul_nonneg ha_pos.le (norm_nonneg q)]
    have h2 : 0 ≤ (1 - kΨ ^ 2) * (2 * a * (-b)) * (‖p‖ * ‖q‖ + (p * q).re) :=
      mul_nonneg (mul_nonneg (by nlinarith) (by positivity)) hre_ge
    linarith
  exact ⟨hL_d.comp z hΦ_d, hJ_pos,
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hkΨ_nn (norm_nonneg _))).mp hsq⟩

/-! ### 6. Main quasicircle theorems for Zygmund graphs -/

/-- The graph `Set.range (fun x : ℝ ↦ (x : ℂ) + (f x : ℂ) * I)` of any Zygmund function
`f : ℝ → ℝ` is an unbounded quasicircle in `ℂ`. -/
theorem isQuasicircleUnbounded_graph_of_isZygmund {f : ℝ → ℝ} (hf : Real.IsZygmund f) :
    IsQuasicircleUnbounded (Set.range fun x : ℝ ↦ (x : ℂ) + (f x : ℂ) * I) := by
  obtain ⟨M, hfM⟩ := Real.isZygmund_iff_exists_isZygmundWith.mp hf
  obtain ⟨hf_cont, hM, _⟩ := Real.isZygmundWith_iff.mp hfM
  set c : ℝ := min 1 (1 / (100000 * (M + 1)))
  have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hcM : 100000 * (c * M) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right 1 (1 / (100000 * (M + 1))))
      (show 0 ≤ 100000 * M by positivity)
    have h2 : 100000 * M * (1 / (100000 * (M + 1))) = M / (M + 1) := by
      field_simp [show M + 1 ≠ 0 by positivity]
    linarith [(div_le_one (by positivity : 0 < M + 1)).mpr (by linarith : M ≤ M + 1)]
  let g : ℝ → ℝ := fun x ↦ c * f x
  have hg : Real.IsZygmundWith (c * M) g := by
    simpa [abs_of_pos hc_pos] using isZygmundWith_mul hfM c
  let L : ℂ ≃L[ℝ] ℂ := vertScaleCLE c hc_pos.ne'
  let Ψ : ℂ → ℂ := (L : ℂ → ℂ) ∘ graphMap g
  let e_glob : ℂ ≃ₜ ℂ := (graphHomeomorph hg hcM).trans L.toHomeomorph
  set kΨ : ℝ := (2 - c) / (2 + c)
  have hkΨ_bel : IsBeltramiCoeff kΨ :=
    ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  refine ⟨maximalDilatation kΨ, Ψ, ⟨one_le_maximalDilatation hkΨ_bel,
    ⟨(Homeomorph.Set.univ ℂ).trans (e_glob.trans (Homeomorph.Set.univ ℂ).symm), fun _ ↦ rfl⟩,
    isACLOn_comp_left_contDiffOn (isACLOn_graphMap hg) (continuous_graphMap hg).continuousOn
      (mapsTo_univ _ _) ((L : ℂ →L[ℝ] ℂ).contDiff.contDiffOn) isOpen_univ,
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hloc := (MeasureTheory.locallyIntegrableOn_iff isOpen_univ.isLocallyClosed).mp
      (locallyIntegrableOn_fderiv_sq_graphMap hg)
    rw [MeasureTheory.locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
    intro s hs hsc
    refine ((hloc s hs hsc).const_mul (‖(L : ℂ →L[ℝ] ℂ)‖ ^ 2)).mono'
      ((measurable_fderiv ℝ Ψ).norm.pow_const 2).aestronglyMeasurable ?_
    rw [ae_restrict_iff' hsc.measurableSet]
    refine ae_im_ne_zero.mono fun z hz _ ↦ ?_
    have hfd : fderiv ℝ Ψ z = (L : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (graphMap g) z) :=
      ((L : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z
        (hasFDerivAt_graphMap (hf_cont.const_mul c) hz)).fderiv.trans
          (by rw [(hasFDerivAt_graphMap (hf_cont.const_mul c) hz).fderiv])
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hfd, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (ContinuousLinearMap.opNorm_comp_le (L : ℂ →L[ℝ] ℂ) (fderiv ℝ (graphMap g) z)) 2
  · exact ae_restrict_of_ae <| ae_im_ne_zero.mono fun z hz ↦
      (wirtinger_vertScale_comp_bounds hg hc_pos hc_le1 hcM hz).1
  · exact ae_restrict_of_ae <| ae_im_ne_zero.mono fun z hz ↦
      (wirtinger_vertScale_comp_bounds hg hc_pos hc_le1 hcM hz).2.1
  · exact ae_restrict_of_ae <| ae_im_ne_zero.mono fun z hz ↦ by
      rw [beltramiEccentricity_maximalDilatation hkΨ_bel.2]
      exact (wirtinger_vertScale_comp_bounds hg hc_pos hc_le1 hcM hz).2.2
  · ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩; refine ⟨z.re, ?_⟩
      change (z.re : ℂ) + (f z.re : ℂ) * I = L (graphMap g z)
      rw [graphMap_im_zero hz, vertScaleCLE_apply]
      apply Complex.ext <;> simp [g, inv_mul_cancel_left₀ hc_pos.ne']
    · rintro ⟨x, rfl⟩; refine ⟨(x : ℂ), by simp, ?_⟩
      change L (graphMap g (x : ℂ)) = (x : ℂ) + (f x : ℂ) * I
      rw [graphMap_im_zero (by simp), vertScaleCLE_apply]
      apply Complex.ext <;> simp [g, inv_mul_cancel_left₀ hc_pos.ne']

/-- Equivalent set-builder formulation of `Complex.isQuasicircleUnbounded_graph_of_isZygmund`:
for any Zygmund function `f : ℝ → ℝ`, `{z : ℂ | z.im = f z.re}` is an unbounded quasicircle. -/
theorem isQuasicircleUnbounded_graphSet_of_isZygmund {f : ℝ → ℝ} (hf : Real.IsZygmund f) :
    IsQuasicircleUnbounded {z : ℂ | z.im = f z.re} := by
  convert isQuasicircleUnbounded_graph_of_isZygmund hf using 1
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun h ↦ ⟨z.re, by apply Complex.ext <;> simp [h]⟩, by rintro ⟨x, rfl⟩; simp⟩

/-- Concrete non-smooth positive witness: the graph of `abs : ℝ → ℝ` is an unbounded quasicircle. -/
theorem isQuasicircleUnbounded_graph_abs :
    IsQuasicircleUnbounded (Set.range fun x : ℝ ↦ (x : ℂ) + ((|x| : ℝ) : ℂ) * I) :=
  isQuasicircleUnbounded_graph_of_isZygmund Real.isZygmund_abs

end ZygmundQuasicircle

end Complex
