module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.Complex.Circle

/-!
# Osgood Jordan Curves of Positive Planar Lebesgue Measure

This module constructs an explicit Osgood curve in `ℂ` — a Jordan curve whose planar Lebesgue
measure is at least `9 / 16` — via a non-autonomous 7-piece Hilbert-corner iterated function
system on `[0, 1]`. At depth `n`, the contraction factor `α n = (1 - 2 ^ -(n + 3)) / 2 < 1 / 2`
places four pairwise disjoint closed subsquares of side `α n` in the corners of `[0, 1]^2`, joined
by three boundary bridges. Passing to the uniform limit yields a continuous injective arc
`Complex.osgoodArc : ℝ → ℂ` on `[0, 1]` containing nested Cantor compacta of measure at least
`9 / 16`, and closing it along a lower triangular return arc produces `Complex.osgoodJordanCurve`.

## Main declarations

* `Complex.osgoodArc`: the Osgood arc `ℝ → ℂ`, continuous on `ℝ` and injective on `[0, 1]`.
* `Complex.osgoodJordanCurve`: the closed Osgood Jordan curve in `ℂ`.
* `Complex.isJordanCurve_osgoodJordanCurve`: `TauCeti.IsJordanCurve Complex.osgoodJordanCurve`.
* `Complex.nine_div_sixteen_le_volume_osgoodJordanCurve`:
  `(9 / 16 : ℝ≥0∞) ≤ volume osgoodJordanCurve`.
* `Complex.volume_osgoodJordanCurve_pos`: `0 < volume Complex.osgoodJordanCurve`.
* `Complex.exists_isJordanCurve_volume_pos`: existence of a positive-measure Jordan curve in `ℂ`.
-/

public section

namespace Complex

open MeasureTheory Set
open scoped ENNReal Pointwise Topology

/-! ### 1. Shrink factors, corner maps, and piecewise-affine approximants -/

private noncomputable def osgoodShrink (n : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ (n + 3)) / 2

private lemma osgoodShrink_pos (n : ℕ) : 0 < osgoodShrink n := by
  have h : (1 / 2 : ℝ) ^ (n + 3) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  unfold osgoodShrink; linarith

private lemma osgoodShrink_lt_half (n : ℕ) : osgoodShrink n < 1 / 2 := by
  have h : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 3) := by positivity
  unfold osgoodShrink; linarith

private lemma osgoodShrink_lt_one_sub (n : ℕ) : osgoodShrink n < 1 - osgoodShrink n := by
  linarith [osgoodShrink_lt_half n]

private lemma one_sub_sum_le_prod_one_sub {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (k : ℕ) :
    1 - ∑ j ∈ Finset.range k, a j ≤ ∏ j ∈ Finset.range k, (1 - a j) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hS : 0 ≤ ∑ j ∈ Finset.range k, a j := Finset.sum_nonneg fun j _ ↦ (ha j).1
      have h1a : 0 ≤ 1 - a k := sub_nonneg.mpr (ha k).2
      nlinarith [(ha k).1]

private lemma sum_half_pow_add_three (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 3) = 1 / 4 - (1 / 2 : ℝ) ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma three_fourths_le_prod_two_mul_osgoodShrink (k : ℕ) :
    (3 / 4 : ℝ) ≤ ∏ j ∈ Finset.range k, (2 * osgoodShrink j) := by
  have ha : ∀ j, 0 ≤ (1 / 2 : ℝ) ^ (j + 3) ∧ (1 / 2 : ℝ) ^ (j + 3) ≤ 1 := fun j ↦
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hprod := one_sub_sum_le_prod_one_sub ha k
  rw [sum_half_pow_add_three] at hprod
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 2) := by positivity
  have h2 : ∀ j, 2 * osgoodShrink j = 1 - (1 / 2 : ℝ) ^ (j + 3) := fun j ↦ by
    unfold osgoodShrink; ring
  simp only [h2]; linarith

private noncomputable def cornerMap (n : ℕ) : Fin 4 → ℝ × ℝ → ℝ × ℝ
  | 0, (u, v) => (osgoodShrink n * v, osgoodShrink n * u)
  | 1, (u, v) => (osgoodShrink n * u, (1 - osgoodShrink n) + osgoodShrink n * v)
  | 2, (u, v) =>
      ((1 - osgoodShrink n) + osgoodShrink n * u, (1 - osgoodShrink n) + osgoodShrink n * v)
  | 3, (u, v) => (1 - osgoodShrink n * v, osgoodShrink n * (1 - u))

private lemma continuous_cornerMap (n : ℕ) (i : Fin 4) : Continuous (cornerMap n i) := by
  fin_cases i <;> unfold cornerMap <;> fun_prop

private lemma dist_cornerMap (n : ℕ) (i : Fin 4) (p q : ℝ × ℝ) :
    dist (cornerMap n i p) (cornerMap n i q) = osgoodShrink n * dist p q := by
  rcases p with ⟨u₁, v₁⟩; rcases q with ⟨u₂, v₂⟩
  have hα : 0 ≤ osgoodShrink n := (osgoodShrink_pos n).le
  have hs : ∀ x y : ℝ, |osgoodShrink n * x - osgoodShrink n * y| = osgoodShrink n * |x - y| :=
    fun x y ↦ by rw [← mul_sub, abs_mul, abs_of_nonneg hα]
  simp only [Prod.dist_eq, Real.dist_eq]
  fin_cases i <;> simp only [cornerMap]
  · rw [hs v₁ v₂, hs u₁ u₂, max_comm, mul_max_of_nonneg _ _ hα]
  · rw [show 1 - osgoodShrink n + osgoodShrink n * v₁ -
        (1 - osgoodShrink n + osgoodShrink n * v₂) = osgoodShrink n * v₁ - osgoodShrink n * v₂
        by ring, hs u₁ u₂, hs v₁ v₂, mul_max_of_nonneg _ _ hα]
  · rw [show 1 - osgoodShrink n + osgoodShrink n * u₁ -
        (1 - osgoodShrink n + osgoodShrink n * u₂) = osgoodShrink n * u₁ - osgoodShrink n * u₂
        by ring,
      show 1 - osgoodShrink n + osgoodShrink n * v₁ -
        (1 - osgoodShrink n + osgoodShrink n * v₂) = osgoodShrink n * v₁ - osgoodShrink n * v₂
        by ring, hs u₁ u₂, hs v₁ v₂, mul_max_of_nonneg _ _ hα]
  · rw [show |1 - osgoodShrink n * v₁ - (1 - osgoodShrink n * v₂)| =
        |osgoodShrink n * v₁ - osgoodShrink n * v₂| by
        rw [← abs_neg (1 - osgoodShrink n * v₁ - (1 - osgoodShrink n * v₂))]; congr 1; ring,
      show osgoodShrink n * (1 - u₁) - osgoodShrink n * (1 - u₂) =
        -(osgoodShrink n * u₁ - osgoodShrink n * u₂) by ring,
      abs_neg, hs v₁ v₂, hs u₁ u₂, max_comm, mul_max_of_nonneg _ _ hα]

private lemma cornerMap_injective (n : ℕ) (i : Fin 4) : Function.Injective (cornerMap n i) := by
  intro p q hpq
  have hd : dist (cornerMap n i p) (cornerMap n i q) = 0 := by rw [hpq, dist_self]
  rw [dist_cornerMap, mul_eq_zero] at hd
  exact dist_eq_zero.mp (hd.resolve_left (osgoodShrink_pos n).ne')

private lemma cornerMap_mem_unitBox {n : ℕ} {i : Fin 4} {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    cornerMap n i p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rcases hp with ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
  have hα0 := osgoodShrink_pos n; have hα1 := osgoodShrink_lt_half n
  fin_cases i <;> simp only [cornerMap, mem_prod, mem_Icc] <;>
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private def clamp01 (t : ℝ) : ℝ := min 1 (max 0 t)

private noncomputable def arcApprox (n : ℕ) : ℕ → ℝ → ℝ × ℝ
  | 0, t => (clamp01 t, 0)
  | k + 1, t =>
      if t ≤ 1 / 7 then cornerMap n 0 (arcApprox (n + 1) k (7 * t))
      else if t ≤ 2 / 7 then (0, osgoodShrink n + (7 * t - 1) * (1 - 2 * osgoodShrink n))
      else if t ≤ 3 / 7 then cornerMap n 1 (arcApprox (n + 1) k (7 * t - 2))
      else if t ≤ 4 / 7 then (osgoodShrink n + (7 * t - 3) * (1 - 2 * osgoodShrink n),
        1 - osgoodShrink n)
      else if t ≤ 5 / 7 then cornerMap n 2 (arcApprox (n + 1) k (7 * t - 4))
      else if t ≤ 6 / 7 then (1, (1 - osgoodShrink n) - (7 * t - 5) * (1 - 2 * osgoodShrink n))
      else cornerMap n 3 (arcApprox (n + 1) k (7 * t - 6))

private lemma arcApprox_endpoints_and_box (k : ℕ) :
    ∀ n : ℕ, (∀ t, t ≤ 0 → arcApprox n k t = (0, 0)) ∧
      (∀ t, 1 ≤ t → arcApprox n k t = (1, 0)) ∧
      (∀ t, arcApprox n k t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  induction k with
  | zero =>
      intro n
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_⟩
      · simp [arcApprox, clamp01, max_eq_left ht]
      · simp [arcApprox, clamp01, max_eq_right (zero_le_one.trans ht), min_eq_left ht]
      · exact ⟨⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, ⟨le_rfl, zero_le_one⟩⟩
  | succ k ih =>
      intro n
      obtain ⟨h0, h1, hbox⟩ := ih (n + 1)
      have hα0 := osgoodShrink_pos n; have hα1 := osgoodShrink_lt_half n
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_⟩
      · have hle : t ≤ 1 / 7 := ht.trans (by norm_num)
        rw [arcApprox, ite_eq_left hle, h0 (7 * t) (by linarith)]
        simp [cornerMap]
      · unfold arcApprox; split_ifs <;> try linarith
        rw [h1 (7 * t - 6) (by linarith)]; simp [cornerMap]
      · unfold arcApprox; split_ifs
        · exact cornerMap_mem_unitBox (hbox _)
        · exact ⟨⟨le_rfl, zero_le_one⟩, ⟨by nlinarith, by nlinarith⟩⟩
        · exact cornerMap_mem_unitBox (hbox _)
        · exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩⟩
        · exact cornerMap_mem_unitBox (hbox _)
        · exact ⟨⟨zero_le_one, le_rfl⟩, ⟨by nlinarith, by nlinarith⟩⟩
        · exact cornerMap_mem_unitBox (hbox _)

private lemma arcApprox_zero (n k : ℕ) : arcApprox n k 0 = (0, 0) :=
  (arcApprox_endpoints_and_box k n).1 0 le_rfl

private lemma arcApprox_one (n k : ℕ) : arcApprox n k 1 = (1, 0) :=
  (arcApprox_endpoints_and_box k n).2.1 1 le_rfl

private lemma arcApprox_mem_unitBox (n k : ℕ) (t : ℝ) :
    arcApprox n k t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
  (arcApprox_endpoints_and_box k n).2.2 t

private lemma continuous_arcApprox (k : ℕ) : ∀ n : ℕ, Continuous (arcApprox n k) := by
  induction k with
  | zero => exact fun _ ↦ (by unfold clamp01; fun_prop : Continuous clamp01).prodMk continuous_const
  | succ k ih =>
      intro n; have hc := ih (n + 1)
      have hfn : arcApprox n (k + 1) = fun t : ℝ ↦
          if t ≤ 1 / 7 then cornerMap n 0 (arcApprox (n + 1) k (7 * t))
          else if t ≤ 2 / 7 then (0, osgoodShrink n + (7 * t - 1) * (1 - 2 * osgoodShrink n))
          else if t ≤ 3 / 7 then cornerMap n 1 (arcApprox (n + 1) k (7 * t - 2))
          else if t ≤ 4 / 7 then (osgoodShrink n + (7 * t - 3) * (1 - 2 * osgoodShrink n),
            1 - osgoodShrink n)
          else if t ≤ 5 / 7 then cornerMap n 2 (arcApprox (n + 1) k (7 * t - 4))
          else if t ≤ 6 / 7 then
            (1, (1 - osgoodShrink n) - (7 * t - 5) * (1 - 2 * osgoodShrink n))
          else cornerMap n 3 (arcApprox (n + 1) k (7 * t - 6)) := rfl
      rw [hfn]
      refine Continuous.if_le ((continuous_cornerMap n 0).comp (hc.comp (by fun_prop))) ?_
        continuous_id continuous_const fun t ht ↦ ?_
      · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun t ht ↦ ?_
        · refine Continuous.if_le ((continuous_cornerMap n 1).comp (hc.comp (by fun_prop))) ?_
            continuous_id continuous_const fun t ht ↦ ?_
          · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun t ht ↦ ?_
            · refine Continuous.if_le ((continuous_cornerMap n 2).comp (hc.comp (by fun_prop))) ?_
                continuous_id continuous_const fun t ht ↦ ?_
              · refine Continuous.if_le (by fun_prop)
                    ((continuous_cornerMap n 3).comp (hc.comp (by fun_prop)))
                    continuous_id continuous_const fun t ht ↦ ?_
                · subst ht; rw [show (7 * (6 / 7 : ℝ) - 6) = 0 by norm_num, arcApprox_zero]
                  ext <;> dsimp [cornerMap] <;> ring
              · subst ht
                rw [ite_eq_left (by norm_num),
                  show (7 * (5 / 7 : ℝ) - 4) = 1 by norm_num, arcApprox_one]
                ext <;> dsimp [cornerMap] <;> ring
            · subst ht
              rw [ite_eq_left (by norm_num),
                show (7 * (4 / 7 : ℝ) - 4) = 0 by norm_num, arcApprox_zero]
              ext <;> dsimp [cornerMap] <;> ring
          · subst ht
            rw [ite_eq_left (by norm_num),
              show (7 * (3 / 7 : ℝ) - 2) = 1 by norm_num, arcApprox_one]
            ext <;> dsimp [cornerMap] <;> ring
        · subst ht
          rw [ite_eq_left (by norm_num),
            show (7 * (2 / 7 : ℝ) - 2) = 0 by norm_num, arcApprox_zero]
          ext <;> dsimp [cornerMap] <;> ring
      · subst ht
        rw [ite_eq_left (by norm_num), show (7 * (1 / 7 : ℝ)) = 1 by norm_num, arcApprox_one]
        ext <;> dsimp [cornerMap] <;> ring

private lemma dist_arcApprox_succ_le (k : ℕ) :
    ∀ n : ℕ, ∀ t : ℝ, dist (arcApprox n (k + 1) t) (arcApprox n k t) ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero =>
      intro n t
      rcases arcApprox_mem_unitBox n 1 t with ⟨⟨_, _⟩, ⟨_, _⟩⟩
      rcases arcApprox_mem_unitBox n 0 t with ⟨⟨_, _⟩, ⟨_, _⟩⟩
      simp only [pow_zero, Prod.dist_eq, Real.dist_eq, sup_le_iff]
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  | succ k ih =>
      intro n t; have hα : osgoodShrink n ≤ 1 / 2 := (osgoodShrink_lt_half n).le
      unfold arcApprox; split_ifs
      all_goals
        first
        | (simp only [dist_self]; positivity)
        | (rw [dist_cornerMap]; calc
            osgoodShrink n * dist (arcApprox (n + 1) (k + 1) _) (arcApprox (n + 1) k _)
              ≤ (1 / 2) * (1 / 2 : ℝ) ^ k :=
                mul_le_mul hα (ih (n + 1) _) dist_nonneg (by positivity)
            _ = (1 / 2 : ℝ) ^ (k + 1) := by ring)

/-! ### 2. Uniform limit `arcLim`, functional equations, and injectivity -/

private noncomputable def arcLim (n : ℕ) (t : ℝ) : ℝ × ℝ :=
  arcApprox n 0 t + ∑' k : ℕ, (arcApprox n (k + 1) t - arcApprox n k t)

private lemma tendstoUniformly_arcApprox (n : ℕ) :
    TendstoUniformly (arcApprox n) (arcLim n) Filter.atTop := by
  let d : ℕ → ℝ → ℝ × ℝ := fun k t ↦ arcApprox n (k + 1) t - arcApprox n k t
  have hbound : ∀ k t, ‖d k t‖ ≤ (1 / 2 : ℝ) ^ k := fun k t ↦ by
    simpa only [d, ← dist_eq_norm] using dist_arcApprox_succ_le k n t
  have htu := tendstoUniformly_tsum summable_geometric_two hbound
  rw [Metric.tendstoUniformly_iff] at htu ⊢
  intro ε hε; obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (htu ε hε)
  obtain ⟨K, hK⟩ := Finset.exists_nat_subset_range s₀
  refine Filter.eventually_atTop.mpr ⟨K, fun k hk t ↦ ?_⟩
  have hdist := hs₀ (Finset.range k) (hK.trans (Finset.range_mono hk)) t
  have htel : arcApprox n 0 t + ∑ j ∈ Finset.range k, d j t = arcApprox n k t := by
    dsimp [d]; rw [Finset.sum_range_sub (fun j ↦ arcApprox n j t) k]; abel
  rw [← htel, show arcLim n t = arcApprox n 0 t + ∑' j, d j t from rfl, dist_add_left]
  simpa only [dist_comm] using hdist

private lemma continuous_arcLim (n : ℕ) : Continuous (arcLim n) :=
  (tendstoUniformly_arcApprox n).continuous
    (Filter.Eventually.of_forall (continuous_arcApprox · n)).frequently

private lemma tendsto_arcApprox (n : ℕ) (t : ℝ) :
    Filter.Tendsto (fun k ↦ arcApprox n k t) Filter.atTop (𝓝 (arcLim n t)) :=
  (tendstoUniformly_arcApprox n).tendsto_at t

private lemma arcLim_mem_unitBox (n : ℕ) (t : ℝ) :
    arcLim n t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
  (isClosed_Icc.prod isClosed_Icc).mem_of_tendsto (tendsto_arcApprox n t)
    (Filter.Eventually.of_forall fun k ↦ arcApprox_mem_unitBox n k t)

private lemma arcLim_of_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) : arcLim n t = (0, 0) :=
  tendsto_nhds_unique (tendsto_arcApprox n t)
    (tendsto_const_nhds.congr fun k ↦ ((arcApprox_endpoints_and_box k n).1 t ht).symm)

private lemma arcLim_of_one_le (n : ℕ) {t : ℝ} (ht : 1 ≤ t) : arcLim n t = (1, 0) :=
  tendsto_nhds_unique (tendsto_arcApprox n t)
    (tendsto_const_nhds.congr fun k ↦ ((arcApprox_endpoints_and_box k n).2.1 t ht).symm)

private lemma arcLim_eq (n : ℕ) (t : ℝ) :
    arcLim n t =
      if t ≤ 1 / 7 then cornerMap n 0 (arcLim (n + 1) (7 * t))
      else if t ≤ 2 / 7 then (0, osgoodShrink n + (7 * t - 1) * (1 - 2 * osgoodShrink n))
      else if t ≤ 3 / 7 then cornerMap n 1 (arcLim (n + 1) (7 * t - 2))
      else if t ≤ 4 / 7 then (osgoodShrink n + (7 * t - 3) * (1 - 2 * osgoodShrink n),
        1 - osgoodShrink n)
      else if t ≤ 5 / 7 then cornerMap n 2 (arcLim (n + 1) (7 * t - 4))
      else if t ≤ 6 / 7 then (1, (1 - osgoodShrink n) - (7 * t - 5) * (1 - 2 * osgoodShrink n))
      else cornerMap n 3 (arcLim (n + 1) (7 * t - 6)) := by
  refine tendsto_nhds_unique
    ((tendsto_arcApprox n t).comp (Filter.tendsto_add_atTop_nat 1)) ?_
  change Filter.Tendsto (fun k ↦ arcApprox n (k + 1) t) Filter.atTop _
  simp only [arcApprox]
  split_ifs
  · exact ((continuous_cornerMap n 0).tendsto _).comp (tendsto_arcApprox (n + 1) (7 * t))
  · exact tendsto_const_nhds
  · exact ((continuous_cornerMap n 1).tendsto _).comp (tendsto_arcApprox (n + 1) (7 * t - 2))
  · exact tendsto_const_nhds
  · exact ((continuous_cornerMap n 2).tendsto _).comp (tendsto_arcApprox (n + 1) (7 * t - 4))
  · exact tendsto_const_nhds
  · exact ((continuous_cornerMap n 3).tendsto _).comp (tendsto_arcApprox (n + 1) (7 * t - 6))

private lemma arcLim_piece0 {n : ℕ} {t : ℝ} (ht : t ≤ 1 / 7) :
    arcLim n t = cornerMap n 0 (arcLim (n + 1) (7 * t)) := by
  rw [arcLim_eq, ite_eq_left ht]

private lemma arcLim_piece1 {n : ℕ} {t : ℝ} (ht1 : 1 / 7 < t) (ht2 : t < 2 / 7) :
    arcLim n t = (0, osgoodShrink n + (7 * t - 1) * (1 - 2 * osgoodShrink n)) := by
  rw [arcLim_eq]; split_ifs <;> first | rfl | linarith

private lemma arcLim_piece2 {n : ℕ} {t : ℝ} (ht1 : 2 / 7 ≤ t) (ht2 : t ≤ 3 / 7) :
    arcLim n t = cornerMap n 1 (arcLim (n + 1) (7 * t - 2)) := by
  rw [arcLim_eq]; split_ifs <;> first | rfl | linarith | (
    have hte : t = 2 / 7 := by linarith
    subst hte; rw [show (7 * (2 / 7 : ℝ) - 2) = 0 by norm_num, arcLim_of_nonpos (n + 1) le_rfl]
    simp [cornerMap]; ring)

private lemma arcLim_piece3 {n : ℕ} {t : ℝ} (ht1 : 3 / 7 < t) (ht2 : t < 4 / 7) :
    arcLim n t = (osgoodShrink n + (7 * t - 3) * (1 - 2 * osgoodShrink n),
      1 - osgoodShrink n) := by
  rw [arcLim_eq]; split_ifs <;> first | rfl | linarith

private lemma arcLim_piece4 {n : ℕ} {t : ℝ} (ht1 : 4 / 7 ≤ t) (ht2 : t ≤ 5 / 7) :
    arcLim n t = cornerMap n 2 (arcLim (n + 1) (7 * t - 4)) := by
  rw [arcLim_eq]; split_ifs <;> first | rfl | linarith | (
    have hte : t = 4 / 7 := by linarith
    subst hte; rw [show (7 * (4 / 7 : ℝ) - 4) = 0 by norm_num, arcLim_of_nonpos (n + 1) le_rfl]
    simp [cornerMap]; ring)

private lemma arcLim_piece5 {n : ℕ} {t : ℝ} (ht1 : 5 / 7 < t) (ht2 : t < 6 / 7) :
    arcLim n t = (1, (1 - osgoodShrink n) - (7 * t - 5) * (1 - 2 * osgoodShrink n)) := by
  rw [arcLim_eq]; split_ifs <;> first | rfl | linarith

private lemma arcLim_piece6 {n : ℕ} {t : ℝ} (ht1 : 6 / 7 ≤ t) :
    arcLim n t = cornerMap n 3 (arcLim (n + 1) (7 * t - 6)) := by
  rw [arcLim_eq]; split_ifs <;> first | rfl | linarith | (
    have hte : t = 6 / 7 := by linarith
    subst hte; rw [show (7 * (6 / 7 : ℝ) - 6) = 0 by norm_num, arcLim_of_nonpos (n + 1) le_rfl]
    simp [cornerMap]; ring)

private lemma arcLim_coords_classify (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let p := arcLim n t
    let a := osgoodShrink n
    (p.1 ≤ a ∧ p.2 ≤ a → t ≤ 1 / 7) ∧
    (p.1 ≤ a ∧ a < p.2 ∧ p.2 < 1 - a → 1 / 7 < t ∧ t < 2 / 7) ∧
    (p.1 ≤ a ∧ 1 - a ≤ p.2 → 2 / 7 ≤ t ∧ t ≤ 3 / 7) ∧
    (a < p.1 ∧ p.1 < 1 - a → 3 / 7 < t ∧ t < 4 / 7) ∧
    (1 - a ≤ p.1 ∧ 1 - a ≤ p.2 → 4 / 7 ≤ t ∧ t ≤ 5 / 7) ∧
    (1 - a ≤ p.1 ∧ a < p.2 ∧ p.2 < 1 - a → 5 / 7 < t ∧ t < 6 / 7) ∧
    (1 - a ≤ p.1 ∧ p.2 ≤ a → 6 / 7 ≤ t ∧ t ≤ 1) := by
  have hα0 := osgoodShrink_pos n; have hα1 := osgoodShrink_lt_one_sub n
  have h2α : 0 < 1 - 2 * osgoodShrink n := by linarith
  rcases ht with ⟨ht0, ht1⟩; dsimp only; rw [arcLim_eq]
  split_ifs with c1 c2 c3 c4 c5 c6
  · rcases arcLim_mem_unitBox (n + 1) (7 * t) with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    simp only [cornerMap]
    refine ⟨fun _ ↦ c1, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    all_goals exfalso; nlinarith
  · have hc1 : 1 / 7 < t := lt_of_not_ge c1
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨hc1, by nlinarith⟩,
      fun h ↦ ⟨(by nlinarith : t = 2 / 7).ge, by linarith⟩,
      fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    all_goals exfalso; nlinarith
  · rcases arcLim_mem_unitBox (n + 1) (7 * t - 2) with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    simp only [cornerMap]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun _ ↦ ⟨(lt_of_not_ge c2).le, c3⟩,
      fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    all_goals exfalso; nlinarith
  · have hc3 : 3 / 7 < t := lt_of_not_ge c3
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ⟨hc3, by nlinarith⟩,
      fun h ↦ ⟨(by nlinarith : t = 4 / 7).ge, by linarith⟩, fun h ↦ ?_, fun h ↦ ?_⟩
    all_goals exfalso; nlinarith
  · rcases arcLim_mem_unitBox (n + 1) (7 * t - 4) with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    simp only [cornerMap]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
      fun _ ↦ ⟨(lt_of_not_ge c4).le, c5⟩, fun h ↦ ?_, fun h ↦ ?_⟩
    all_goals exfalso; nlinarith
  · have hc5 : 5 / 7 < t := lt_of_not_ge c5
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
      fun h ↦ ⟨hc5, by nlinarith⟩, fun h ↦ ⟨(by nlinarith : t = 6 / 7).ge, by linarith⟩⟩
    all_goals exfalso; nlinarith
  · rcases arcLim_mem_unitBox (n + 1) (7 * t - 6) with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    simp only [cornerMap]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
      fun _ ↦ ⟨(lt_of_not_ge c6).le, ht1⟩⟩
    all_goals exfalso; nlinarith

private lemma abs_sub_div_seven (c t₁ t₂ : ℝ) :
    |t₁ - t₂| = |(7 * t₁ - c) - (7 * t₂ - c)| / 7 := by
  rw [show (7 * t₁ - c) - (7 * t₂ - c) = 7 * (t₁ - t₂) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 7), mul_div_cancel_left₀ _ (by norm_num)]

private lemma abs_sub_le_inv_seven_pow (k : ℕ) :
    ∀ n : ℕ, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      arcLim n t₁ = arcLim n t₂ → |t₁ - t₂| ≤ (1 / 7 : ℝ) ^ k := by
  induction k with
  | zero =>
      intro n t₁ ht₁ t₂ ht₂ _
      simpa using abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
  | succ k ih =>
      intro n t₁ ht₁ t₂ ht₂ heq
      have hα := osgoodShrink_lt_one_sub n
      have h2α : 1 - 2 * osgoodShrink n ≠ 0 := by linarith
      have hc₁ := arcLim_coords_classify n ht₁; have hc₂ := arcLim_coords_classify n ht₂
      rw [heq] at hc₁
      let p := arcLim n t₂; let a := osgoodShrink n
      rcases lt_or_ge p.1 (1 - a) with hx_lt | hx_ge
      · rcases le_or_gt p.1 a with hx_le | hx_gt
        · rcases le_or_gt p.2 a with hy_le | hy_gt
          · have s₁ := hc₁.1 ⟨hx_le, hy_le⟩; have s₂ := hc₂.1 ⟨hx_le, hy_le⟩
            rw [arcLim_piece0 s₁, arcLim_piece0 s₂] at heq
            have hn := ih (n + 1) _ ⟨by linarith [ht₁.1], by linarith⟩
              _ ⟨by linarith [ht₂.1], by linarith⟩ (cornerMap_injective n 0 heq)
            rw [abs_sub_div_seven 0, sub_zero, sub_zero, pow_succ']; linarith
          · rcases lt_or_ge p.2 (1 - a) with hy_lt | hy_ge
            · have s₁ := hc₁.2.1 ⟨hx_le, hy_gt, hy_lt⟩; have s₂ := hc₂.2.1 ⟨hx_le, hy_gt, hy_lt⟩
              rw [arcLim_piece1 s₁.1 s₁.2, arcLim_piece1 s₂.1 s₂.2] at heq
              have ht : t₁ = t₂ := by
                linarith [mul_right_cancel₀ h2α (by linarith [congrArg Prod.snd heq] :
                  (7 * t₁ - 1) * (1 - 2 * a) = (7 * t₂ - 1) * (1 - 2 * a))]
              simp only [ht, sub_self, abs_zero]; positivity
            · have s₁ := hc₁.2.2.1 ⟨hx_le, hy_ge⟩; have s₂ := hc₂.2.2.1 ⟨hx_le, hy_ge⟩
              rw [arcLim_piece2 s₁.1 s₁.2, arcLim_piece2 s₂.1 s₂.2] at heq
              have hn := ih (n + 1) _ ⟨by linarith [s₁.1], by linarith [s₁.2]⟩
                _ ⟨by linarith [s₂.1], by linarith [s₂.2]⟩ (cornerMap_injective n 1 heq)
              rw [abs_sub_div_seven 2, pow_succ']; linarith
        · have s₁ := hc₁.2.2.2.1 ⟨hx_gt, hx_lt⟩; have s₂ := hc₂.2.2.2.1 ⟨hx_gt, hx_lt⟩
          rw [arcLim_piece3 s₁.1 s₁.2, arcLim_piece3 s₂.1 s₂.2] at heq
          have ht : t₁ = t₂ := by
            linarith [mul_right_cancel₀ h2α (by linarith [congrArg Prod.fst heq] :
              (7 * t₁ - 3) * (1 - 2 * a) = (7 * t₂ - 3) * (1 - 2 * a))]
          simp only [ht, sub_self, abs_zero]; positivity
      · rcases le_or_gt (1 - a) p.2 with hy_ge | hy_lt
        · have s₁ := hc₁.2.2.2.2.1 ⟨hx_ge, hy_ge⟩; have s₂ := hc₂.2.2.2.2.1 ⟨hx_ge, hy_ge⟩
          rw [arcLim_piece4 s₁.1 s₁.2, arcLim_piece4 s₂.1 s₂.2] at heq
          have hn := ih (n + 1) _ ⟨by linarith [s₁.1], by linarith [s₁.2]⟩
            _ ⟨by linarith [s₂.1], by linarith [s₂.2]⟩ (cornerMap_injective n 2 heq)
          rw [abs_sub_div_seven 4, pow_succ']; linarith
        · rcases lt_or_ge a p.2 with hy_gt | hy_le
          · have s₁ := hc₁.2.2.2.2.2.1 ⟨hx_ge, hy_gt, hy_lt⟩
            have s₂ := hc₂.2.2.2.2.2.1 ⟨hx_ge, hy_gt, hy_lt⟩
            rw [arcLim_piece5 s₁.1 s₁.2, arcLim_piece5 s₂.1 s₂.2] at heq
            have ht : t₁ = t₂ := by
              linarith [mul_right_cancel₀ h2α (by linarith [congrArg Prod.snd heq] :
                (7 * t₁ - 5) * (1 - 2 * a) = (7 * t₂ - 5) * (1 - 2 * a))]
            simp only [ht, sub_self, abs_zero]; positivity
          · have s₁ := hc₁.2.2.2.2.2.2 ⟨hx_ge, hy_le⟩; have s₂ := hc₂.2.2.2.2.2.2 ⟨hx_ge, hy_le⟩
            rw [arcLim_piece6 s₁.1, arcLim_piece6 s₂.1] at heq
            have hn := ih (n + 1) _ ⟨by linarith [s₁.1], by linarith [s₁.2]⟩
              _ ⟨by linarith [s₂.1], by linarith [s₂.2]⟩ (cornerMap_injective n 3 heq)
            rw [abs_sub_div_seven 6, pow_succ']; linarith

private lemma injOn_arcLim (n : ℕ) : InjOn (arcLim n) (Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hle : ∀ k : ℕ, |t₁ - t₂| ≤ (1 / 7 : ℝ) ^ k :=
    fun k ↦ abs_sub_le_inv_seven_pow k n t₁ ht₁ t₂ ht₂ heq
  have htend : Filter.Tendsto (fun k : ℕ ↦ (1 / 7 : ℝ) ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto htend (Filter.Eventually.of_forall hle)))

/-! ### 3. Public Osgood arc and Jordan curve -/

/-- The Osgood arc `ℝ → ℂ`, defined as the uniform limit of the 7-piece Hilbert-corner
contraction approximants on `[0, 1]` and clamped constantly to `0` on `(-∞, 0]` and `1` on
`[1, ∞)`. -/
noncomputable def osgoodArc (t : ℝ) : ℂ :=
  ((arcLim 0 t).1 : ℂ) + ((arcLim 0 t).2 : ℂ) * I

/-- For `t ≤ 0`, `Complex.osgoodArc t` evaluates to `0`. -/
theorem osgoodArc_of_nonpos {t : ℝ} (ht : t ≤ 0) : osgoodArc t = 0 := by
  simp [osgoodArc, arcLim_of_nonpos 0 ht]

/-- At `t = 0`, `Complex.osgoodArc 0 = 0`. -/
@[simp]
theorem osgoodArc_zero : osgoodArc 0 = 0 := osgoodArc_of_nonpos le_rfl

/-- For `1 ≤ t`, `Complex.osgoodArc t` evaluates to `1`. -/
theorem osgoodArc_of_one_le {t : ℝ} (ht : 1 ≤ t) : osgoodArc t = 1 := by
  simp [osgoodArc, arcLim_of_one_le 0 ht]

/-- At `t = 1`, `Complex.osgoodArc 1 = 1`. -/
@[simp]
theorem osgoodArc_one : osgoodArc 1 = 1 := osgoodArc_of_one_le le_rfl

/-- `Complex.osgoodArc` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_osgoodArc : Continuous osgoodArc := by
  unfold osgoodArc; have hcont := continuous_arcLim 0; fun_prop

/-- `Complex.osgoodArc` is injective on `[0, 1]`. -/
theorem injOn_osgoodArc : InjOn osgoodArc (Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  apply injOn_arcLim 0 ht₁ ht₂
  exact Prod.ext (by simpa [osgoodArc] using congrArg Complex.re heq)
    (by simpa [osgoodArc] using congrArg Complex.im heq)

/-- Every value of `Complex.osgoodArc` lies in the closed unit square `[0, 1] ×ℂ [0, 1]`. -/
theorem osgoodArc_mem_unitSquare (t : ℝ) : osgoodArc t ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by
  rcases arcLim_mem_unitBox 0 t with ⟨h1, h2⟩
  exact mem_reProdIm.mpr ⟨by simpa [osgoodArc] using h1, by simpa [osgoodArc] using h2⟩

private noncomputable def osgoodReturn (t : ℝ) : ℂ :=
  ((1 - t : ℝ) : ℂ) - ((min t (1 - t) : ℝ) : ℂ) * I

/-- The closed Osgood Jordan curve in `ℂ`, obtained by joining `Complex.osgoodArc` on `[0, 1]`
with the lower triangular return arc `t ↦ (1 - t) - min(t, 1 - t) i` on `[0, 1]`. -/
noncomputable def osgoodJordanCurve : Set ℂ :=
  osgoodArc '' Icc 0 1 ∪
    (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) - ((min t (1 - t) : ℝ) : ℂ) * I) '' Icc 0 1

/-- Definitional unfolding of `Complex.osgoodJordanCurve`. -/
theorem osgoodJordanCurve_def :
    osgoodJordanCurve =
      osgoodArc '' Icc 0 1 ∪
        (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) - ((min t (1 - t) : ℝ) : ℂ) * I) '' Icc 0 1 := by
  rfl

/-- Membership characterization for `Complex.osgoodJordanCurve`. -/
theorem mem_osgoodJordanCurve_iff (z : ℂ) :
    z ∈ osgoodJordanCurve ↔
      z ∈ osgoodArc '' Icc 0 1 ∨
        ∃ t ∈ Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) - ((min t (1 - t) : ℝ) : ℂ) * I = z := by
  simp [osgoodJordanCurve_def]

private noncomputable def osgoodCircleMap (z : Circle) : ℂ :=
  if 0 ≤ (z : ℂ).im then osgoodArc ((1 - (z : ℂ).re) / 2)
  else osgoodReturn ((1 + (z : ℂ).re) / 2)

private lemma continuous_osgoodCircleMap : Continuous osgoodCircleMap := by
  unfold osgoodCircleMap osgoodReturn
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const
    (Complex.continuous_im.comp continuous_subtype_val) fun z hz ↦ ?_
  have hsq := Circle.re_sq_add_im_sq z; rw [← hz] at hsq
  have hre : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
    have : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  rcases hre with h1 | h1 <;> simp [h1]

private lemma im_osgoodReturn_neg {z : Circle} (hz : (z : ℂ).im < 0) :
    (osgoodReturn ((1 + (z : ℂ).re) / 2)).im < 0 := by
  have hsq := Circle.re_sq_add_im_sq z
  have hlt : (z : ℂ).re ^ 2 < 1 := by nlinarith [mul_self_pos.mpr hz.ne]
  have hs : 0 < (1 + (z : ℂ).re) / 2 ∧ (1 + (z : ℂ).re) / 2 < 1 := ⟨by nlinarith, by nlinarith⟩
  simp only [osgoodReturn, sub_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one,
    add_zero, zero_sub]
  exact neg_lt_zero.mpr (lt_min hs.1 (sub_pos.mpr hs.2))

private lemma injective_osgoodCircleMap : Function.Injective osgoodCircleMap := by
  intro z₁ z₂ heq
  have hsq₁ := Circle.re_sq_add_im_sq z₁; have hsq₂ := Circle.re_sq_add_im_sq z₂
  have hre₁ : (z₁ : ℂ).re ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hre₂ : (z₂ : ℂ).re ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  unfold osgoodCircleMap at heq
  by_cases him₁ : 0 ≤ (z₁ : ℂ).im <;> by_cases him₂ : 0 ≤ (z₂ : ℂ).im
  · simp only [him₁, him₂, ↓reduceIte] at heq
    have ht₁ : (1 - (z₁ : ℂ).re) / 2 ∈ Icc 0 1 := ⟨by linarith [hre₁.2], by linarith [hre₁.1]⟩
    have ht₂ : (1 - (z₂ : ℂ).re) / 2 ∈ Icc 0 1 := ⟨by linarith [hre₂.2], by linarith [hre₂.1]⟩
    have hre : (z₁ : ℂ).re = (z₂ : ℂ).re := by linarith [injOn_osgoodArc ht₁ ht₂ heq]
    have him : (z₁ : ℂ).im = (z₂ : ℂ).im :=
      (sq_eq_sq₀ him₁ him₂).mp (by rw [← add_right_inj ((z₁ : ℂ).re ^ 2), hsq₁, hre, hsq₂])
    exact Circle.ext (Complex.ext hre him)
  · simp only [him₁, him₂, ↓reduceIte] at heq
    have hm := osgoodArc_mem_unitSquare ((1 - (z₁ : ℂ).re) / 2); rw [mem_reProdIm] at hm
    linarith [hm.2.1, im_osgoodReturn_neg (lt_of_not_ge him₂), congrArg Complex.im heq]
  · simp only [him₁, him₂, ↓reduceIte] at heq
    have hm := osgoodArc_mem_unitSquare ((1 - (z₂ : ℂ).re) / 2); rw [mem_reProdIm] at hm
    linarith [hm.2.1, im_osgoodReturn_neg (lt_of_not_ge him₁), congrArg Complex.im heq]
  · simp only [him₁, him₂, ↓reduceIte] at heq
    have hre_eq := congrArg Complex.re heq
    simp only [osgoodReturn, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im] at hre_eq
    have hre : (z₁ : ℂ).re = (z₂ : ℂ).re := by linarith
    have hn₁ : 0 ≤ -(z₁ : ℂ).im := neg_nonneg.mpr (lt_of_not_ge him₁).le
    have hn₂ : 0 ≤ -(z₂ : ℂ).im := neg_nonneg.mpr (lt_of_not_ge him₂).le
    have hsq : (-(z₁ : ℂ).im) ^ 2 = (-(z₂ : ℂ).im) ^ 2 := by
      rw [neg_sq, neg_sq, ← add_right_inj ((z₁ : ℂ).re ^ 2), hsq₁, hre, hsq₂]
    exact Circle.ext (Complex.ext hre (by linarith [(sq_eq_sq₀ hn₁ hn₂).mp hsq]))

private lemma range_osgoodCircleMap : range osgoodCircleMap = osgoodJordanCurve := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    have hsq := Circle.re_sq_add_im_sq z
    have hre : (z : ℂ).re ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    unfold osgoodCircleMap; split_ifs
    · exact Or.inl ⟨(1 - (z : ℂ).re) / 2, ⟨by linarith [hre.2], by linarith [hre.1]⟩, rfl⟩
    · exact Or.inr ⟨(1 + (z : ℂ).re) / 2, ⟨by linarith [hre.1], by linarith [hre.2]⟩, rfl⟩
  · rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · let x : Icc (-1 : ℝ) 1 := ⟨1 - 2 * t, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
      refine ⟨Circle.upperSemicircle x, ?_⟩
      have him : 0 ≤ (Circle.upperSemicircle x : ℂ).im := by
        simp [Circle.im_upperSemicircle, Real.sqrt_nonneg]
      simp only [osgoodCircleMap, him, ↓reduceIte, Circle.re_upperSemicircle]
      congr 1; dsimp [x]; ring
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact ⟨-1, by simp [osgoodCircleMap]⟩
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · exact ⟨1, by simp [osgoodCircleMap]⟩
        · let x : Icc (-1 : ℝ) 1 := ⟨2 * t - 1, ⟨by linarith, by linarith⟩⟩
          refine ⟨(Circle.upperSemicircle x)⁻¹, ?_⟩
          have hxsq : 0 < 1 - (x : ℝ) ^ 2 := by
            have : (x : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
            nlinarith [this.1, this.2]
          have him : ¬ 0 ≤ (((Circle.upperSemicircle x)⁻¹ : Circle) : ℂ).im := by
            rw [Circle.coe_inv_eq_conj, conj_im, Circle.im_upperSemicircle]
            exact not_le.mpr (neg_neg_of_pos (Real.sqrt_pos.mpr hxsq))
          rw [osgoodCircleMap, ite_eq_right_iff.mpr fun h ↦ absurd h him]
          simp only [Circle.coe_inv_eq_conj, conj_re, Circle.re_upperSemicircle, osgoodReturn]
          dsimp [x]; congr 2 <;> ring

/-- `Complex.osgoodJordanCurve` is a Jordan curve in `ℂ`. -/
theorem isJordanCurve_osgoodJordanCurve : TauCeti.IsJordanCurve osgoodJordanCurve := by
  have hbij : Function.Bijective (fun z : Circle ↦
      (⟨osgoodCircleMap z, range_osgoodCircleMap ▸ mem_range_self z⟩ : osgoodJordanCurve)) :=
    ⟨fun _ _ h ↦ injective_osgoodCircleMap (congrArg Subtype.val h), fun ⟨w, hw⟩ ↦ by
      rw [← range_osgoodCircleMap] at hw; obtain ⟨z, rfl⟩ := hw; exact ⟨z, rfl⟩⟩
  have hcont : Continuous (fun z : Circle ↦
      (⟨osgoodCircleMap z, range_osgoodCircleMap ▸ mem_range_self z⟩ : osgoodJordanCurve)) :=
    continuous_osgoodCircleMap.subtype_mk _
  exact TauCeti.isJordanCurve_iff.mpr
    ⟨(hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)).symm⟩

/-- `Complex.osgoodJordanCurve` is compact. -/
theorem isCompact_osgoodJordanCurve : IsCompact osgoodJordanCurve :=
  isJordanCurve_osgoodJordanCurve.isCompact

/-- `Complex.osgoodJordanCurve` is closed in `ℂ`. -/
theorem isClosed_osgoodJordanCurve : IsClosed osgoodJordanCurve :=
  isJordanCurve_osgoodJordanCurve.isClosed

/-! ### 4. Nested Cantor sets and positive planar Lebesgue measure -/

private noncomputable def cantorProd (n : ℕ) : ℕ → Set (ℝ × ℝ)
  | 0 => Icc 0 1 ×ˢ Icc 0 1
  | k + 1 => ⋃ i : Fin 4, cornerMap n i '' cantorProd (n + 1) k

private lemma cantorProd_subset_unitBox (n k : ℕ) :
    cantorProd n k ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  induction k generalizing n with
  | zero => exact Subset.rfl
  | succ k ih => exact iUnion_subset fun _ _ ⟨_, hq, hqp⟩ ↦ hqp ▸ cornerMap_mem_unitBox (ih _ hq)

private lemma cantorProd_antitone (n : ℕ) : Antitone (cantorProd n) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  induction k generalizing n with
  | zero => exact cantorProd_subset_unitBox n 1
  | succ k ih => exact iUnion_mono fun _ ↦ image_mono (ih (n + 1))

private lemma isCompact_cantorProd (n k : ℕ) : IsCompact (cantorProd n k) := by
  induction k generalizing n with
  | zero => exact isCompact_Icc.prod isCompact_Icc
  | succ k ih => exact isCompact_iUnion fun i ↦ (ih (n + 1)).image (continuous_cornerMap n i)

private lemma cornerMap_image_unitBox_pairwise_disjoint (n : ℕ) :
    Pairwise fun i j : Fin 4 ↦
      Disjoint (cornerMap n i '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
        (cornerMap n j '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
  intro i j hij; rw [Set.disjoint_left]
  rintro p ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
  rcases hq₁ with ⟨⟨hu₁0, hu₁1⟩, ⟨hv₁0, hv₁1⟩⟩
  rcases hq₂ with ⟨⟨hu₂0, hu₂1⟩, ⟨hv₂0, hv₂1⟩⟩
  have hα0 := osgoodShrink_pos n; have hα1 := osgoodShrink_lt_one_sub n
  fin_cases i <;> fin_cases j <;> simp only [cornerMap, Prod.mk.injEq] at heq
  all_goals first | exact absurd rfl hij | nlinarith

private lemma volume_affine_prod (c₁ c₂ r : ℝ) (hr : r ≠ 0) {S : Set (ℝ × ℝ)}
    (hK : IsCompact S) :
    volume ((fun p : ℝ × ℝ ↦ (c₁ + r * p.1, c₂ + r * p.2)) '' S) =
      ENNReal.ofReal (r ^ 2) * volume S := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let v : Fin 2 → ℝ := ![c₁, c₂]
  have he : ∀ y : Fin 2 → ℝ, e y = (y 0, y 1) := fun _ ↦ rfl
  have hv0 : v 0 = c₁ := rfl
  have hv1 : v 1 = c₂ := rfl
  have hmp : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hpre : e ⁻¹' ((fun p : ℝ × ℝ ↦ (c₁ + r * p.1, c₂ + r * p.2)) '' S) =
      v +ᵥ (r • (e ⁻¹' S)) := by
    ext x; simp only [mem_preimage, mem_image, mem_vadd_set_iff_neg_vadd_mem,
      mem_smul_set_iff_inv_smul_mem₀ hr, vadd_eq_add]
    constructor
    · rintro ⟨p, hp, hpx⟩
      have h0 : x 0 = c₁ + r * p.1 := (congrArg Prod.fst hpx).symm
      have h1 : x 1 = c₂ + r * p.2 := (congrArg Prod.snd hpx).symm
      convert hp using 1; rw [he]; ext <;> dsimp
      · rw [hv0, h0]; field_simp [hr]; ring
      · rw [hv1, h1]; field_simp [hr]; ring
    · intro hx; refine ⟨e (r⁻¹ • (-v + x)), hx, ?_⟩
      rw [he, he]; ext <;> dsimp
      · rw [hv0]; field_simp [hr]; ring
      · rw [hv1]; field_simp [hr]; ring
  have hsmul := Measure.addHaar_smul (μ := (volume : Measure (Fin 2 → ℝ))) r (e ⁻¹' S)
  rw [Module.finrank_fin_fun ℝ, abs_of_nonneg (sq_nonneg r)] at hsmul
  have himgK : IsCompact ((fun p : ℝ × ℝ ↦ (c₁ + r * p.1, c₂ + r * p.2)) '' S) :=
    hK.image (by fun_prop)
  rw [← hmp.measure_preimage himgK.measurableSet.nullMeasurableSet, hpre,
    measure_vadd, hsmul, hmp.measure_preimage hK.measurableSet.nullMeasurableSet]

private lemma volume_swap_prod {S : Set (ℝ × ℝ)} (hK : IsCompact S) :
    volume (Prod.swap '' S) = volume S := by
  have hpre : Prod.swap ⁻¹' (Prod.swap '' S) = S := (Equiv.prodComm ℝ ℝ).preimage_image S
  have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    simpa only [Measure.volume_eq_prod] using Measure.measurePreserving_swap
  rw [← hmp.measure_preimage (hK.image continuous_swap).measurableSet.nullMeasurableSet, hpre]

private lemma volume_cornerMap_image (n : ℕ) (i : Fin 4) {S : Set (ℝ × ℝ)} (hK : IsCompact S) :
    volume (cornerMap n i '' S) = ENNReal.ofReal (osgoodShrink n ^ 2) * volume S := by
  have hα := (osgoodShrink_pos n).ne'
  fin_cases i <;> dsimp
  · have hcomp : cornerMap n 0 '' S = Prod.swap ''
        ((fun p : ℝ × ℝ ↦ (0 + osgoodShrink n * p.1, 0 + osgoodShrink n * p.2)) '' S) := by
      ext ⟨x, y⟩; simp [cornerMap, Prod.swap]
    rw [hcomp, volume_swap_prod (hK.image (by fun_prop)), volume_affine_prod 0 0 _ hα hK]
  · have hcomp : cornerMap n 1 '' S = (fun p : ℝ × ℝ ↦ (0 + osgoodShrink n * p.1,
        (1 - osgoodShrink n) + osgoodShrink n * p.2)) '' S := by
      ext ⟨x, y⟩; simp [cornerMap]
    rw [hcomp, volume_affine_prod 0 (1 - osgoodShrink n) _ hα hK]
  · have hcomp : cornerMap n 2 '' S = (fun p : ℝ × ℝ ↦
        ((1 - osgoodShrink n) + osgoodShrink n * p.1,
          (1 - osgoodShrink n) + osgoodShrink n * p.2)) '' S := by
      ext ⟨x, y⟩; simp [cornerMap]
    rw [hcomp, volume_affine_prod (1 - osgoodShrink n) (1 - osgoodShrink n) _ hα hK]
  · have hcomp : cornerMap n 3 '' S = Prod.swap '' ((fun p : ℝ × ℝ ↦
        (osgoodShrink n + (-osgoodShrink n) * p.1, 1 + (-osgoodShrink n) * p.2)) '' S) := by
      ext ⟨x, y⟩; simp only [mem_image, cornerMap, Prod.exists, Prod.mk.injEq, Prod.swap_prod_mk]
      constructor
      · rintro ⟨u, v, huv, rfl, rfl⟩; exact ⟨_, _, ⟨u, v, huv, rfl, rfl⟩, by ring, by ring⟩
      · rintro ⟨_, _, ⟨u, v, huv, rfl, rfl⟩, rfl, rfl⟩; exact ⟨u, v, huv, by ring, by ring⟩
    rw [hcomp, volume_swap_prod (hK.image (by fun_prop)),
      volume_affine_prod _ _ _ (neg_ne_zero.mpr hα) hK, neg_sq]

private lemma volume_cantorProd (k : ℕ) :
    ∀ n : ℕ, volume (cantorProd n k) =
      ENNReal.ofReal ((∏ j ∈ Finset.range k, (2 * osgoodShrink (n + j))) ^ 2) := by
  induction k with
  | zero =>
      intro n
      rw [cantorProd, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      simp
  | succ k ih =>
      intro n
      have hdisj : Pairwise fun i j : Fin 4 ↦
          Disjoint (cornerMap n i '' cantorProd (n + 1) k)
            (cornerMap n j '' cantorProd (n + 1) k) :=
        fun i j hij ↦ (cornerMap_image_unitBox_pairwise_disjoint n hij).mono
          (image_mono (cantorProd_subset_unitBox (n + 1) k))
          (image_mono (cantorProd_subset_unitBox (n + 1) k))
      have hm : ∀ i : Fin 4, MeasurableSet (cornerMap n i '' cantorProd (n + 1) k) := fun i ↦
        ((isCompact_cantorProd (n + 1) k).image (continuous_cornerMap n i)).measurableSet
      rw [cantorProd, measure_iUnion hdisj hm, tsum_fintype, Fin.sum_univ_four]
      have hterm : ∀ i : Fin 4,
          volume (cornerMap n i '' cantorProd (n + 1) k) =
            ENNReal.ofReal (osgoodShrink n ^ 2) * volume (cantorProd (n + 1) k) :=
        fun i ↦ volume_cornerMap_image n i (isCompact_cantorProd (n + 1) k)
      simp only [hterm, ih (n + 1)]
      set P := ENNReal.ofReal ((∏ j ∈ Finset.range k, (2 * osgoodShrink (n + 1 + j))) ^ 2)
      have h4 : ENNReal.ofReal (osgoodShrink n ^ 2) * P + ENNReal.ofReal (osgoodShrink n ^ 2) * P +
          ENNReal.ofReal (osgoodShrink n ^ 2) * P + ENNReal.ofReal (osgoodShrink n ^ 2) * P =
          ENNReal.ofReal ((2 * osgoodShrink n) ^ 2) * P := by
        calc ENNReal.ofReal (osgoodShrink n ^ 2) * P + ENNReal.ofReal (osgoodShrink n ^ 2) * P +
              ENNReal.ofReal (osgoodShrink n ^ 2) * P + ENNReal.ofReal (osgoodShrink n ^ 2) * P
            = (4 : ℝ≥0∞) * (ENNReal.ofReal (osgoodShrink n ^ 2) * P) := by ring
          _ = ENNReal.ofReal (2 ^ 2) * ENNReal.ofReal (osgoodShrink n ^ 2) * P := by
              rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (2 ^ 2) by norm_num, mul_assoc]
          _ = ENNReal.ofReal ((2 * osgoodShrink n) ^ 2) * P := by
              rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      rw [h4, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
        Finset.prod_range_succ' (fun j ↦ 2 * osgoodShrink (n + j)) k, mul_comm (2 * osgoodShrink n)]
      simp only [add_assoc, add_comm 1, add_zero]

private lemma exists_arcLim_dist_le_of_mem_cantorProd (k : ℕ) :
    ∀ n : ℕ, ∀ p ∈ cantorProd n k, ∃ t ∈ Icc (0 : ℝ) 1, dist p (arcLim n t) ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero =>
      intro n p hp; refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rcases hp with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases arcLim_mem_unitBox n 0 with ⟨⟨_, _⟩, ⟨_, _⟩⟩
      simp only [pow_zero, Prod.dist_eq, Real.dist_eq, sup_le_iff]
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  | succ k ih =>
      intro n p hp; rw [cantorProd, mem_iUnion] at hp; rcases hp with ⟨i, q, hq, rfl⟩
      obtain ⟨s, hs, hdist⟩ := ih (n + 1) q hq
      let t : ℝ := (2 * (i : ℝ) + s) / 7
      have hi3 : (i : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      refine ⟨t, ⟨by dsimp [t]; linarith [hs.1], by dsimp [t]; linarith [hs.2]⟩, ?_⟩
      have harc : arcLim n t = cornerMap n i (arcLim (n + 1) s) := by
        fin_cases i
        · rw [arcLim_piece0 (by dsimp [t]; norm_num; linarith [hs.2])]; congr 2; dsimp [t]; ring
        · rw [arcLim_piece2 (by dsimp [t]; norm_num; linarith [hs.1])
            (by dsimp [t]; norm_num; linarith [hs.2])]; congr 2; dsimp [t]; ring
        · rw [arcLim_piece4 (by dsimp [t]; norm_num; linarith [hs.1])
            (by dsimp [t]; norm_num; linarith [hs.2])]; congr 2; dsimp [t]; ring
        · rw [arcLim_piece6 (by dsimp [t]; norm_num; linarith [hs.1])]; congr 2; dsimp [t]; ring
      rw [harc, dist_cornerMap]
      calc osgoodShrink n * dist q (arcLim (n + 1) s)
          ≤ (1 / 2) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul (osgoodShrink_lt_half n).le hdist dist_nonneg (by positivity)
        _ = (1 / 2 : ℝ) ^ (k + 1) := by ring

private noncomputable def cantorComplex (k : ℕ) : Set ℂ :=
  measurableEquivRealProd ⁻¹' cantorProd 0 k

private lemma iInter_cantorComplex_subset_osgoodArc :
    (⋂ k : ℕ, cantorComplex k) ⊆ osgoodArc '' Icc 0 1 := by
  intro z hz
  have hcomp : IsCompact (osgoodArc '' Icc 0 1) := isCompact_Icc.image continuous_osgoodArc
  rw [← hcomp.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have hzk : measurableEquivRealProd z ∈ cantorProd 0 k := mem_iInter.mp hz k
  obtain ⟨t, ht, hdist⟩ := exists_arcLim_dist_le_of_mem_cantorProd k 0 _ hzk
  refine ⟨osgoodArc t, mem_image_of_mem osgoodArc ht, ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
  have hre : |z.re - (osgoodArc t).re| ≤ (1 / 2 : ℝ) ^ k :=
    le_trans (le_max_left _ _) (by simpa [osgoodArc] using hdist)
  have him : |z.im - (osgoodArc t).im| ≤ (1 / 2 : ℝ) ^ k :=
    le_trans (le_max_right _ _) (by simpa [osgoodArc] using hdist)
  have hsum := norm_add_le ((z.re - (osgoodArc t).re : ℝ) : ℂ)
    (((z.im - (osgoodArc t).im : ℝ) : ℂ) * I)
  rw [Complex.norm_real, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at hsum
  have heq : z - osgoodArc t = ((z.re - (osgoodArc t).re : ℝ) : ℂ) +
      ((z.im - (osgoodArc t).im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [dist_eq_norm, heq]; linarith

/-- The planar Lebesgue measure of `Complex.osgoodJordanCurve` is at least `9 / 16`. -/
theorem nine_div_sixteen_le_volume_osgoodJordanCurve :
    (9 / 16 : ℝ≥0∞) ≤ volume osgoodJordanCurve := by
  have hmeas : ∀ k : ℕ, NullMeasurableSet (cantorComplex k) volume := fun k ↦
    ((isCompact_cantorProd 0 k).measurableSet.preimage
      measurableEquivRealProd.measurable).nullMeasurableSet
  have hvol : ∀ k : ℕ, volume (cantorComplex k) = volume (cantorProd 0 k) := fun k ↦
    volume_preserving_equiv_real_prod.measure_preimage
      (isCompact_cantorProd 0 k).measurableSet.nullMeasurableSet
  have hanti : Antitone cantorComplex := fun _ _ h ↦ preimage_mono (cantorProd_antitone 0 h)
  have hfin : volume (cantorComplex 0) ≠ ∞ := by rw [hvol 0, volume_cantorProd 0 0]; simp
  have hinter : volume (⋂ k : ℕ, cantorComplex k) = ⨅ k : ℕ, volume (cantorComplex k) := by
    rw [measure_iInter_eq_iInf_measure_iInter_le hmeas ⟨0, hfin⟩]
    refine iInf_congr fun k ↦ ?_
    have hsub : (⋂ j, ⋂ (_ : j ≤ k), cantorComplex j) = cantorComplex k :=
      subset_antisymm (fun x hx ↦ by simp only [mem_iInter] at hx; exact hx k le_rfl)
        (subset_iInter₂ fun _ hj ↦ hanti hj)
    rw [hsub]
  have h916 : (9 / 16 : ℝ≥0∞) ≤ volume (⋂ k : ℕ, cantorComplex k) := by
    rw [hinter]; refine le_iInf fun k ↦ ?_
    rw [hvol k, volume_cantorProd k 0]; simp only [zero_add]
    have hsq : (9 / 16 : ℝ) ≤ (∏ j ∈ Finset.range k, (2 * osgoodShrink j)) ^ 2 := by
      have h34 := three_fourths_le_prod_two_mul_osgoodShrink k; nlinarith
    rw [show (9 / 16 : ℝ≥0∞) = ENNReal.ofReal (9 / 16) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
    exact ENNReal.ofReal_le_ofReal hsq
  exact h916.trans (measure_mono (iInter_cantorComplex_subset_osgoodArc.trans subset_union_left))

/-- `Complex.osgoodJordanCurve` has strictly positive planar Lebesgue measure. -/
theorem volume_osgoodJordanCurve_pos : 0 < volume osgoodJordanCurve :=
  lt_of_lt_of_le (by norm_num) nine_div_sixteen_le_volume_osgoodJordanCurve

/-- There exists a Jordan curve in `ℂ` with strictly positive planar Lebesgue measure. -/
theorem exists_isJordanCurve_volume_pos :
    ∃ Γ : Set ℂ, TauCeti.IsJordanCurve Γ ∧ 0 < volume Γ :=
  ⟨osgoodJordanCurve, isJordanCurve_osgoodJordanCurve, volume_osgoodJordanCurve_pos⟩

end Complex
