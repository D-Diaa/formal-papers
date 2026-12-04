module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.ContinuousRoots
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal

import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.ParamDeriv
import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.TodaHankel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Polynomial.RealRoots.Ordered

/-!
# Continuous Markov Monotonicity Theorem for Orthogonal Polynomial Zeros

This module proves Markov's monotonicity theorem for the zeros of monic orthogonal polynomials on
an arbitrary subset `s : Set ℝ` with respect to nonnegative integrable weights `w₁, w₂ : ℝ → ℝ`
under standard Lean axioms:

1. **Markov monotonicity (`Polynomial.continuous_markov_root_strictMono`,
   `Polynomial.continuous_markov_root_strictAnti`)**: if `w₁ ≥ 0`, `ψ ≥ 0`, `w₂ x = ψ x * w₁ x`
   on `s`, and `ψ` is strictly increasing (resp. strictly decreasing) on `s`, then the `i`-th
   sorted root of `P₁ n` is strictly smaller (resp. strictly larger) than the `i`-th sorted root
   of `P₂ n`.
2. **`IsMonicOrthogonalOn` convenience wrappers**:
   `Polynomial.IsMonicOrthogonalOn.markov_root_strictMono` and
   `Polynomial.IsMonicOrthogonalOn.markov_root_strictAnti`.
3. **Non-vacuity and sharpness witnesses**: concrete joint witnesses on `(0, 1)` showing strict
   root shift between `w₁(x) = 1` and `w₂(x) = x`, and failure of strict monotonicity when `ψ` is
   constant (`ψ(x) = 2`).

## Main declarations

* `Polynomial.continuous_markov_root_strictMono`,
  `Polynomial.continuous_markov_root_strictAnti`,
  `Polynomial.IsMonicOrthogonalOn.markov_root_strictMono`,
  `Polynomial.IsMonicOrthogonalOn.markov_root_strictAnti`.
* `Polynomial.continuous_markov_witness_strictMono`,
  `Polynomial.not_continuous_markov_witness_strictMono_const`.
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset MeasureTheory
open scoped Polynomial Matrix ContDiff Topology

namespace Polynomial

section ContinuousMarkovMonotonicity

private lemma nodup_sort_strictMono {s : Multiset ℝ} (hnd : s.Nodup) :
    ∀ {i j : ℕ} (hi : i < (s.sort (· ≤ ·)).length) (hj : j < (s.sort (· ≤ ·)).length),
      i < j → (s.sort (· ≤ ·))[i] < (s.sort (· ≤ ·))[j] := fun hi hj hij ↦
  lt_of_le_of_ne (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort s (· ≤ ·)) _ _ hi hj hij)
    fun heq ↦ by
      have hndL : (s.sort (· ≤ ·)).Nodup := by rwa [← Multiset.coe_nodup, Multiset.sort_eq]
      exact hij.ne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndL)
        (a₁ := ⟨_, hi⟩) (a₂ := ⟨_, hj⟩) heq))

private lemma integrableOn_eval_mul_eval_mul_weight_of_pow {s : Set ℝ} {w : ℝ → ℝ}
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s) (p q : ℝ[X]) :
    MeasureTheory.IntegrableOn (fun x ↦ p.eval x * q.eval x * w x) s := by
  have hfun : (fun x ↦ p.eval x * q.eval x * w x) =
      fun x ↦ ∑ k ∈ Finset.range ((p * q).natDegree + 1), (p * q).coeff k * (x ^ k * w x) := by
    ext x
    rw [← eval_mul, (p * q).eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hInt k).const_mul ((p * q).coeff k)

private lemma markov_integral_ratio_pos {s : Set ℝ} {w₁ w₂ ψ : ℝ → ℝ}
    (hw₁_nonneg : ∀ x ∈ s, 0 ≤ w₁ x)
    (hInt₁ : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w₁ x) s)
    (hInt₂ : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w₂ x) s)
    (hw₁_pos : 0 < ∫ x in s, w₁ x)
    (hψ_mono : StrictMonoOn ψ s) (hw_ratio : ∀ x ∈ s, w₂ x = ψ x * w₁ x)
    {P Q : ℝ[X]} {x₀ α : ℝ} (hP_eq : P = (X - C x₀) * Q) (hQ0 : Q ≠ 0)
    (hα_le : ∀ x ∈ s ∩ Set.Iic x₀, ψ x ≤ α) (hα_ge : ∀ x ∈ s ∩ Set.Ioi x₀, α ≤ ψ x) :
    0 < (∫ x in s, P.eval x * Q.eval x * w₂ x) -
      α * (∫ x in s, P.eval x * Q.eval x * w₁ x) := by
  have hfInt₁ := integrableOn_eval_mul_eval_mul_weight_of_pow hInt₁ P Q
  have hfInt₂ := integrableOn_eval_mul_eval_mul_weight_of_pow hInt₂ P Q
  let f : ℝ → ℝ := fun x ↦ P.eval x * Q.eval x * w₂ x - α * (P.eval x * Q.eval x * w₁ x)
  have hfInt : MeasureTheory.IntegrableOn f s := hfInt₂.sub (hfInt₁.const_mul α)
  have hf_eq : ∀ x ∈ s, f x = (x - x₀) * (Q.eval x) ^ 2 * (ψ x - α) * w₁ x := fun x hx ↦ by
    dsimp only [f]
    rw [hw_ratio x hx, hP_eq, eval_mul, eval_sub, eval_X, eval_C]
    ring
  have hf_nonneg : ∀ x ∈ s, 0 ≤ f x := fun x hx ↦ by
    rw [hf_eq x hx]
    have hprod : 0 ≤ (x - x₀) * (ψ x - α) := by
      rcases le_or_gt x x₀ with hle | hgt
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (hα_le x ⟨hx, hle⟩))
      · exact mul_nonneg (sub_pos.mpr hgt).le (sub_nonneg.mpr (hα_ge x ⟨hx, hgt⟩))
    have h1 : 0 ≤ (x - x₀) * (ψ x - α) * (Q.eval x) ^ 2 := mul_nonneg hprod (sq_nonneg _)
    have h2 : 0 ≤ (x - x₀) * (ψ x - α) * (Q.eval x) ^ 2 * w₁ x :=
      mul_nonneg h1 (hw₁_nonneg x hx)
    linarith
  have hw₁Int : MeasureTheory.IntegrableOn w₁ s := by simpa using hInt₁ 0
  let m : ℝ → ℝ := hfInt.aestronglyMeasurable.mk f
  have hfm : f =ᵐ[volume.restrict s] m := hfInt.aestronglyMeasurable.ae_eq_mk
  have hfm_imp : ∀ᵐ x ∂volume, x ∈ s → f x = m x := ae_imp_of_ae_restrict hfm
  let Nf : Set ℝ := {x : ℝ | m x < 0}
  have hNf_meas : MeasurableSet Nf :=
    measurableSet_lt hfInt.aestronglyMeasurable.stronglyMeasurable_mk.measurable measurable_const
  have hNf_null : volume.restrict s Nf = 0 := by
    rw [Measure.restrict_apply hNf_meas]
    refine measure_mono_null (fun x ⟨hxN, hxs⟩ ↦ ?_) (ae_iff.mp hfm_imp)
    intro himp
    have hf0 : 0 ≤ f x := hf_nonneg x hxs
    have hm0 : m x < 0 := hxN
    linarith [himp hxs]
  have hm_nonneg : ∀ᵐ x ∂(volume.restrict s), 0 ≤ m x := by
    rw [ae_iff]; convert hNf_null using 2; ext x; simp [Nf]
  have hae_nonneg : ∀ᵐ x ∂(volume.restrict s), 0 ≤ f x := by
    filter_upwards [hfm, hm_nonneg] with x hfx hmx; exact hfx ▸ hmx
  have hge : 0 ≤ ∫ x in s, f x := MeasureTheory.integral_nonneg_of_ae hae_nonneg
  have hsub_eq : ∫ x in s, f x = (∫ x in s, P.eval x * Q.eval x * w₂ x) -
      α * (∫ x in s, P.eval x * Q.eval x * w₁ x) := by
    rw [MeasureTheory.integral_sub hfInt₂ (hfInt₁.const_mul α), MeasureTheory.integral_const_mul]
  rw [← hsub_eq]
  rcases eq_or_lt_of_le hge with heq | hlt
  · exfalso
    have hae_f0 : f =ᵐ[volume.restrict s] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hae_nonneg hfInt).mp heq.symm
    have hae_f_imp : ∀ᵐ x ∂volume, x ∈ s → f x = 0 := ae_imp_of_ae_restrict hae_f0
    let m₁ : ℝ → ℝ := hw₁Int.aestronglyMeasurable.mk w₁
    have hm₁_ae : w₁ =ᵐ[volume.restrict s] m₁ := hw₁Int.aestronglyMeasurable.ae_eq_mk
    have hm₁_imp : ∀ᵐ x ∂volume, x ∈ s → w₁ x = m₁ x := ae_imp_of_ae_restrict hm₁_ae
    let B : Set ℝ := ({x₀} ∪ {x : ℝ | x ∈ s ∧ ψ x = α}) ∪ (Q.roots.toFinset : Set ℝ)
    have hsub_fin : {x : ℝ | x ∈ s ∧ ψ x = α}.Finite :=
      Set.Subsingleton.finite fun _ (hx : _ ∈ s ∧ ψ _ = α) _ (hy : _ ∈ s ∧ ψ _ = α) ↦
        hψ_mono.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
    have hB_fin : B.Finite := ((Set.finite_singleton x₀).union hsub_fin).union
      Q.roots.toFinset.finite_toSet
    have hB_null : volume B = 0 := hB_fin.measure_zero volume
    let N : Set ℝ := {x : ℝ | m₁ x ≠ 0}
    have hN_meas : MeasurableSet N :=
      (measurableSet_eq_fun hw₁Int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
        measurable_const).compl
    have hN_null : volume.restrict s N = 0 := by
      rw [Measure.restrict_apply hN_meas]
      refine measure_mono_null (fun x ⟨hxN, hxs⟩ ↦ ?_)
        (measure_union_null (measure_union_null (ae_iff.mp hm₁_imp) (ae_iff.mp hae_f_imp)) hB_null)
      by_cases h1 : x ∈ s → w₁ x = m₁ x
      · by_cases h2 : x ∈ s → f x = 0
        · by_cases h3 : x ∈ B
          · exact Or.inr h3
          · exfalso
            have hw₁_eq : w₁ x = m₁ x := h1 hxs
            have hfx0 : f x = 0 := h2 hxs
            have hne_x0 : x - x₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ h3 (Or.inl (Or.inl h))
            have hne_psi : ψ x - α ≠ 0 := sub_ne_zero.mpr fun h ↦ h3 (Or.inl (Or.inr ⟨hxs, h⟩))
            have hne_Q : Q.eval x ≠ 0 := fun h ↦ h3 <| Or.inr <|
              Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hQ0).mpr h))
            rw [hf_eq x hxs] at hfx0
            have hw₁0 : w₁ x = 0 := (mul_eq_zero.mp hfx0).resolve_left
              (mul_ne_zero (mul_ne_zero hne_x0 (pow_ne_zero 2 hne_Q)) hne_psi)
            exact hxN (hw₁_eq ▸ hw₁0)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    have hm₁_0 : m₁ =ᵐ[volume.restrict s] 0 := by
      change ∀ᵐ x ∂(volume.restrict s), m₁ x = 0
      rw [ae_iff]
      convert hN_null using 2
    have hw₁_0 : w₁ =ᵐ[volume.restrict s] 0 := hm₁_ae.trans hm₁_0
    have hw₁_int0 : ∫ x in s, w₁ x = 0 := by
      rw [MeasureTheory.integral_congr_ae hw₁_0]; simp
    linarith
  · exact hlt

private lemma hasDerivAt_integral_eval_mul_const_poly_homotopy {s : Set ℝ} {w₁ w₂ : ℝ → ℝ}
    (hInt₁ : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w₁ x) s)
    (hInt₂ : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w₂ x) s)
    {P : ℝ → ℝ[X]} {dP Q : ℝ[X]} {n : ℕ} {t₀ : ℝ}
    (hP_deg : ∀ᶠ t in nhds t₀, (P t).natDegree ≤ n)
    (hdP_coeff : ∀ k, HasDerivAt (fun t ↦ (P t).coeff k) (dP.coeff k) t₀) :
    HasDerivAt
      (fun t ↦ ∫ x in s, (P t).eval x * Q.eval x * ((1 - t) * w₁ x + t * w₂ x))
      ((∫ x in s, dP.eval x * Q.eval x * ((1 - t₀) * w₁ x + t₀ * w₂ x)) +
        (∫ x in s, (P t₀).eval x * Q.eval x * (w₂ x - w₁ x))) t₀ := by
  let wt : ℝ → ℝ → ℝ := fun t x ↦ (1 - t) * w₁ x + t * w₂ x
  have hQ₁ : ∀ k, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * Q.eval x * w₁ x) s := fun k ↦ by
    convert integrableOn_eval_mul_eval_mul_weight_of_pow hInt₁ (X ^ k) Q using 1
    ext x; simp only [eval_pow, eval_X]
  have hQ₂ : ∀ k, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * Q.eval x * w₂ x) s := fun k ↦ by
    convert integrableOn_eval_mul_eval_mul_weight_of_pow hInt₂ (X ^ k) Q using 1
    ext x; simp only [eval_pow, eval_X]
  have hsum_int : ∀ (u : ℕ → ℝ) (a b : ℝ),
      ∫ x in s, ∑ k ∈ Finset.range (n + 1),
        u k * (a * (x ^ k * Q.eval x * w₁ x) + b * (x ^ k * Q.eval x * w₂ x)) =
      ∑ k ∈ Finset.range (n + 1),
        u k * (a * (∫ x in s, x ^ k * Q.eval x * w₁ x) +
          b * (∫ x in s, x ^ k * Q.eval x * w₂ x)) := fun u a b ↦ by
    rw [MeasureTheory.integral_finsetSum (f := fun k x ↦
        u k * (a * (x ^ k * Q.eval x * w₁ x) + b * (x ^ k * Q.eval x * w₂ x)))
        _ fun k _ ↦ (((hQ₁ k).const_mul a).add ((hQ₂ k).const_mul b)).const_mul (u k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add ((hQ₁ k).const_mul a) ((hQ₂ k).const_mul b),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have heq : (fun t ↦ ∫ x in s, (P t).eval x * Q.eval x * wt t x) =ᶠ[nhds t₀]
      fun t ↦ ∑ k ∈ Finset.range (n + 1), (P t).coeff k *
        ((1 - t) * (∫ x in s, x ^ k * Q.eval x * w₁ x) +
          t * (∫ x in s, x ^ k * Q.eval x * w₂ x)) := by
    filter_upwards [hP_deg] with t ht
    have hfun : (fun x ↦ (P t).eval x * Q.eval x * wt t x) =
        fun x ↦ ∑ k ∈ Finset.range (n + 1), (P t).coeff k *
          ((1 - t) * (x ^ k * Q.eval x * w₁ x) + t * (x ^ k * Q.eval x * w₂ x)) := by
      ext x
      rw [(P t).eval_eq_sum_range' (Nat.lt_succ_of_le ht), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [wt]; ring
    rw [hfun, hsum_int (fun k ↦ (P t).coeff k) (1 - t) t]
  have hsum_deriv : HasDerivAt
      (fun t ↦ ∑ k ∈ Finset.range (n + 1), (P t).coeff k *
        ((1 - t) * (∫ x in s, x ^ k * Q.eval x * w₁ x) +
          t * (∫ x in s, x ^ k * Q.eval x * w₂ x)))
      (∑ k ∈ Finset.range (n + 1),
        (dP.coeff k * ((1 - t₀) * (∫ x in s, x ^ k * Q.eval x * w₁ x) +
            t₀ * (∫ x in s, x ^ k * Q.eval x * w₂ x)) +
          (P t₀).coeff k * (-(∫ x in s, x ^ k * Q.eval x * w₁ x) +
            (∫ x in s, x ^ k * Q.eval x * w₂ x)))) t₀ := by
    refine HasDerivAt.fun_sum fun k _ ↦ (hdP_coeff k).fun_mul ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * (∫ x in s, x ^ k * Q.eval x * w₁ x))
        (-(∫ x in s, x ^ k * Q.eval x * w₁ x)) t₀ := by
      simpa using ((hasDerivAt_const t₀ (1 : ℝ)).fun_sub (hasDerivAt_id t₀)).mul_const
        (∫ x in s, x ^ k * Q.eval x * w₁ x)
    have h2 : HasDerivAt (fun t : ℝ ↦ t * (∫ x in s, x ^ k * Q.eval x * w₂ x))
        (∫ x in s, x ^ k * Q.eval x * w₂ x) t₀ := by
      simpa using (hasDerivAt_id t₀).mul_const (∫ x in s, x ^ k * Q.eval x * w₂ x)
    exact (h1.fun_add h2).congr_deriv (by ring)
  have hdP_deg : dP.natDegree ≤ n := by
    by_contra hgt; push Not at hgt
    have hnz : dP.coeff dP.natDegree ≠ 0 := dP.leadingCoeff_ne_zero.mpr (by
      intro h0; simp [h0] at hgt)
    have hconst : (fun t ↦ (P t).coeff dP.natDegree) =ᶠ[nhds t₀] fun _ ↦ 0 := by
      filter_upwards [hP_deg] with t ht
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ht hgt)
    exact hnz (((hasDerivAt_const t₀ 0).congr_of_eventuallyEq hconst).unique
      (hdP_coeff dP.natDegree)).symm
  have hP0_deg : (P t₀).natDegree ≤ n := hP_deg.self_of_nhds
  have hRhs :
      (∑ k ∈ Finset.range (n + 1),
        (dP.coeff k * ((1 - t₀) * (∫ x in s, x ^ k * Q.eval x * w₁ x) +
            t₀ * (∫ x in s, x ^ k * Q.eval x * w₂ x)) +
          (P t₀).coeff k * (-(∫ x in s, x ^ k * Q.eval x * w₁ x) +
            (∫ x in s, x ^ k * Q.eval x * w₂ x)))) =
      (∫ x in s, dP.eval x * Q.eval x * wt t₀ x) +
        (∫ x in s, (P t₀).eval x * Q.eval x * (w₂ x - w₁ x)) := by
    rw [Finset.sum_add_distrib]
    have hA : (∑ k ∈ Finset.range (n + 1), dP.coeff k *
        ((1 - t₀) * (∫ x in s, x ^ k * Q.eval x * w₁ x) +
          t₀ * (∫ x in s, x ^ k * Q.eval x * w₂ x))) =
        ∫ x in s, dP.eval x * Q.eval x * wt t₀ x := by
      have hfun : (fun x ↦ dP.eval x * Q.eval x * wt t₀ x) =
          fun x ↦ ∑ k ∈ Finset.range (n + 1), dP.coeff k *
            ((1 - t₀) * (x ^ k * Q.eval x * w₁ x) + t₀ * (x ^ k * Q.eval x * w₂ x)) := by
        ext x
        rw [dP.eval_eq_sum_range' (Nat.lt_succ_of_le hdP_deg), Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [wt]; ring
      rw [hfun, hsum_int (fun k ↦ dP.coeff k) (1 - t₀) t₀]
    have hB : (∑ k ∈ Finset.range (n + 1), (P t₀).coeff k *
        (-(∫ x in s, x ^ k * Q.eval x * w₁ x) + (∫ x in s, x ^ k * Q.eval x * w₂ x))) =
        ∫ x in s, (P t₀).eval x * Q.eval x * (w₂ x - w₁ x) := by
      have hfun : (fun x ↦ (P t₀).eval x * Q.eval x * (w₂ x - w₁ x)) =
          fun x ↦ ∑ k ∈ Finset.range (n + 1), (P t₀).coeff k *
            ((-1) * (x ^ k * Q.eval x * w₁ x) + 1 * (x ^ k * Q.eval x * w₂ x)) := by
        ext x
        rw [(P t₀).eval_eq_sum_range' (Nat.lt_succ_of_le hP0_deg), Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hfun, hsum_int (fun k ↦ (P t₀).coeff k) (-1) 1]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hA, hB]
  rw [hRhs] at hsum_deriv
  exact hsum_deriv.congr_of_eventuallyEq heq

private lemma hasDerivAt_root_implicit {P : ℝ → ℝ[X]} {dP : ℝ[X]} {x : ℝ → ℝ} {n : ℕ} {t₀ : ℝ}
    (hP_deg : ∀ᶠ t in nhds t₀, (P t).natDegree ≤ n)
    (hdP_coeff : ∀ k, HasDerivAt (fun t ↦ (P t).coeff k) (dP.coeff k) t₀)
    (hx_cont : ContinuousAt x t₀)
    (hroot : ∀ᶠ t in nhds t₀, (P t).eval (x t) = 0)
    (hderiv_ne : (P t₀).derivative.eval (x t₀) ≠ 0) :
    HasDerivAt x (-dP.eval (x t₀) / (P t₀).derivative.eval (x t₀)) t₀ := by
  let x₀ := x t₀
  let D : ℝ → ℝ → ℝ := fun t y ↦
    ∑ k ∈ Finset.range (n + 1), (P t).coeff k * ∑ j ∈ Finset.range k, y ^ j * x₀ ^ (k - 1 - j)
  have hD_eq : ∀ᶠ t in nhds t₀, ∀ y, (P t).eval y - (P t).eval x₀ = (y - x₀) * D t y := by
    filter_upwards [hP_deg] with t ht y
    rw [(P t).eval_eq_sum_range' (Nat.lt_succ_of_le ht),
      (P t).eval_eq_sum_range' (Nat.lt_succ_of_le ht), ← Finset.sum_sub_distrib]
    dsimp only [D]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hg : (y - x₀) * ∑ j ∈ Finset.range k, y ^ j * x₀ ^ (k - 1 - j) = y ^ k - x₀ ^ k :=
      (Commute.all y x₀).mul_geom_sum₂ k
    rw [← mul_sub, ← hg]
    ring
  have hD_val : D t₀ x₀ = (P t₀).derivative.eval x₀ := by
    dsimp only [D]
    have hP0_deg : (P t₀).natDegree ≤ n := hP_deg.self_of_nhds
    have hsum : ∀ k : ℕ, (∑ j ∈ Finset.range k, x₀ ^ j * x₀ ^ (k - 1 - j)) =
        (k : ℝ) * x₀ ^ (k - 1) := fun k ↦ by
      cases k with
      | zero => simp
      | succ m =>
        have hterm : ∀ j ∈ Finset.range (m + 1), x₀ ^ j * x₀ ^ (m - j) = x₀ ^ m := fun j hj ↦ by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
        simp only [Nat.add_sub_cancel]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp_rw [hsum]
    have hderiv_deg : (P t₀).derivative.natDegree ≤ n :=
      (natDegree_derivative_le (P t₀)).trans ((Nat.sub_le _ 1).trans hP0_deg)
    rw [(P t₀).derivative.eval_eq_sum_range' (Nat.lt_succ_of_le hderiv_deg)]
    have hshift :
        (∑ k ∈ Finset.range (n + 1), (P t₀).coeff k * ((k : ℝ) * x₀ ^ (k - 1))) =
          ∑ k ∈ Finset.range n, (P t₀).coeff (k + 1) * ((k + 1 : ℕ) * x₀ ^ k) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    rw [hshift, Finset.sum_range_succ, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hP0_deg), zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_derivative]; push_cast; ring
  have hD_tendsto : Filter.Tendsto (fun t ↦ D t (x t)) (nhds t₀) (nhds (D t₀ x₀)) := by
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    refine ((hdP_coeff k).continuousAt.tendsto).mul ?_
    exact tendsto_finsetSum _ fun j _ ↦ (hx_cont.pow j).mul tendsto_const_nhds
  rw [hD_val] at hD_tendsto
  have hD_ne : ∀ᶠ t in nhds t₀, D t (x t) ≠ 0 := hD_tendsto.eventually_ne hderiv_ne
  have heval_x0 : HasDerivAt (fun t ↦ (P t).eval x₀) (dP.eval x₀) t₀ := by
    have hP0_deg : (P t₀).natDegree ≤ n := hP_deg.self_of_nhds
    have hdP_deg : dP.natDegree ≤ n := by
      by_contra hgt; push Not at hgt
      have hnz : dP.coeff dP.natDegree ≠ 0 := dP.leadingCoeff_ne_zero.mpr (by
        intro h0; simp [h0] at hgt)
      have hconst : (fun t ↦ (P t).coeff dP.natDegree) =ᶠ[nhds t₀] fun _ ↦ 0 := by
        filter_upwards [hP_deg] with t ht
        exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ht hgt)
      exact hnz (((hasDerivAt_const t₀ 0).congr_of_eventuallyEq hconst).unique
        (hdP_coeff dP.natDegree)).symm
    have heq : (fun t ↦ (P t).eval x₀) =ᶠ[nhds t₀]
        fun t ↦ ∑ k ∈ Finset.range (n + 1), (P t).coeff k * x₀ ^ k := by
      filter_upwards [hP_deg] with t ht
      exact (P t).eval_eq_sum_range' (Nat.lt_succ_of_le ht) x₀
    have hs : HasDerivAt (fun t ↦ ∑ k ∈ Finset.range (n + 1), (P t).coeff k * x₀ ^ k)
        (∑ k ∈ Finset.range (n + 1), dP.coeff k * x₀ ^ k) t₀ :=
      HasDerivAt.fun_sum fun k _ ↦ (hdP_coeff k).mul_const (x₀ ^ k)
    rw [← dP.eval_eq_sum_range' (Nat.lt_succ_of_le hdP_deg) x₀] at hs
    exact hs.congr_of_eventuallyEq heq
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_eq :
      slope x t₀ =ᶠ[nhdsWithin t₀ {t₀}ᶜ]
        fun t ↦ -slope (fun u ↦ (P u).eval x₀) t₀ t / D t (x t) := by
    filter_upwards [nhdsWithin_le_nhds hD_eq, nhdsWithin_le_nhds hroot,
      nhdsWithin_le_nhds hD_ne, self_mem_nhdsWithin] with t htD htroot htDne ht_ne
    have ht_sub : t - t₀ ≠ 0 := sub_ne_zero.mpr ht_ne
    have h0 : (P t₀).eval x₀ = 0 := hroot.self_of_nhds
    have hmul : (x t - x₀) * D t (x t) = -((P t).eval x₀ - (P t₀).eval x₀) := by
      rw [← htD (x t), htroot, h0, zero_sub, sub_zero]
    rw [slope_def_field, slope_def_field]
    field_simp [htDne, ht_sub]
    linear_combination hmul
  have htend_rhs : Filter.Tendsto
      (fun t ↦ -slope (fun u ↦ (P u).eval x₀) t₀ t / D t (x t))
      (nhdsWithin t₀ {t₀}ᶜ) (nhds (-dP.eval x₀ / (P t₀).derivative.eval x₀)) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp heval_x0).neg
    exact hs.div (hD_tendsto.mono_left nhdsWithin_le_nhds) hderiv_ne
  exact htend_rhs.congr' hslope_eq.symm

/-- **Markov's monotonicity theorem (strictly increasing weight ratio)**: let `w₁, w₂` be weights
on `s : Set ℝ` with monic orthogonal polynomial systems `(P₁, h₁)` and `(P₂, h₂)` on `s`. If
`0 ≤ w₁` on `s`, `0 ≤ ψ` on `s`, `ψ` is strictly increasing on `s`, and `w₂ x = ψ x * w₁ x` for
all `x ∈ s`, then for every `n : ℕ` and `i < n`, the `i`-th sorted root of `P₁ n` is strictly
smaller than the `i`-th sorted root of `P₂ n`. -/
theorem continuous_markov_root_strictMono {s : Set ℝ} {w₁ w₂ ψ : ℝ → ℝ}
    {P₁ P₂ : ℕ → ℝ[X]} {h₁ h₂ : ℕ → ℝ}
    (hO₁ : IsMonicOrthogonalOn s w₁ P₁ h₁) (hO₂ : IsMonicOrthogonalOn s w₂ P₂ h₂)
    (hw₁_nonneg : ∀ x ∈ s, 0 ≤ w₁ x) (hψ_nonneg : ∀ x ∈ s, 0 ≤ ψ x)
    (hψ_mono : StrictMonoOn ψ s) (hw_ratio : ∀ x ∈ s, w₂ x = ψ x * w₁ x)
    (n i : ℕ) (hi : i < n) :
    ((P₁ n).roots.sort (· ≤ ·))[i]'(by rw [hO₁.roots_sort_length hw₁_nonneg n]; exact hi) <
      ((P₂ n).roots.sort (· ≤ ·))[i]'(by
        have hw₂_nonneg : ∀ x ∈ s, 0 ≤ w₂ x := fun x hx ↦ by
          rw [hw_ratio x hx]; exact mul_nonneg (hψ_nonneg x hx) (hw₁_nonneg x hx)
        rw [hO₂.roots_sort_length hw₂_nonneg n]; exact hi) := by
  classical
  have hw₂_nonneg : ∀ x ∈ s, 0 ≤ w₂ x := fun x hx ↦ by
    rw [hw_ratio x hx]; exact mul_nonneg (hψ_nonneg x hx) (hw₁_nonneg x hx)
  let wt : ℝ → ℝ → ℝ := fun t x ↦ (1 - t) * w₁ x + t * w₂ x
  have hwt_nonneg : ∀ {t}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ x ∈ s, 0 ≤ wt t x :=
    fun ht x hx ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hw₁_nonneg x hx))
      (mul_nonneg ht.1 (hw₂_nonneg x hx))
  have hwt_int : ∀ t (k : ℕ), MeasureTheory.IntegrableOn (fun x ↦ x ^ k * wt t x) s :=
    fun t k ↦ by
      have h : (fun x ↦ x ^ k * wt t x) =
          fun x ↦ (1 - t) * (x ^ k * w₁ x) + t * (x ^ k * w₂ x) := by ext x; dsimp [wt]; ring
      rw [h]
      exact ((hO₁.integrableOn_pow_mul_weight k).const_mul (1 - t)).add
        ((hO₂.integrableOn_pow_mul_weight k).const_mul t)
  have hwt_pos : ∀ {t}, t ∈ Set.Icc (0 : ℝ) 1 → 0 < ∫ x in s, wt t x := fun {t} ht ↦ by
    have h0₁ := hO₁.integrableOn_pow_mul_weight 0
    have h0₂ := hO₂.integrableOn_pow_mul_weight 0
    simp only [pow_zero, one_mul] at h0₁ h0₂
    have heq : ∫ x in s, wt t x = (1 - t) * (∫ x in s, w₁ x) + t * (∫ x in s, w₂ x) := by
      have hfun : (fun x ↦ wt t x) = fun x ↦ (1 - t) * w₁ x + t * w₂ x := rfl
      rw [hfun, MeasureTheory.integral_add (h0₁.const_mul (1 - t)) (h0₂.const_mul t),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rw [heq]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hO₁.integral_pos_zero
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) hO₁.integral_pos_zero.le)
        (mul_pos ht_pos hO₂.integral_pos_zero)
  let It : ℝ → ℝ[X] →ₗ[ℝ] ℝ := fun t ↦
    momentFunctional fun k ↦ (1 - t) * (∫ x in s, x ^ k * w₁ x) + t * (∫ x in s, x ^ k * w₂ x)
  have hIt_eq : ∀ t, It t = weightedPolyFunctional s (wt t) (hwt_int t) := fun t ↦ by
    dsimp only [It]
    rw [weightedPolyFunctional_def]
    congr 1
    ext k
    have h : (fun x ↦ x ^ k * wt t x) =
        fun x ↦ (1 - t) * (x ^ k * w₁ x) + t * (x ^ k * w₂ x) := by ext x; dsimp [wt]; ring
    rw [h, MeasureTheory.integral_add ((hO₁.integrableOn_pow_mul_weight k).const_mul (1 - t))
      ((hO₂.integrableOn_pow_mul_weight k).const_mul t),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hIt_sq_pos : ∀ {t}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ p : ℝ[X], p ≠ 0 → 0 < It t (p ^ 2) :=
    fun ht p hp ↦ by
      rw [hIt_eq _]
      exact weightedPolyFunctional_sq_pos_of_pos (hwt_nonneg ht) (hwt_int _) (hwt_pos ht) p hp
  let Pt : ℝ → ℝ[X] := fun t ↦
    let H := hankelMatrix (It t) n
    let v : Fin n → ℝ := fun k ↦ -It t (X ^ ((k : ℕ) + n))
    X ^ n + ∑ j : Fin n, C ((H⁻¹ *ᵥ v) j) * X ^ (j : ℕ)
  have hPt_spec : ∀ {t}, t ∈ Set.Icc (0 : ℝ) 1 →
      (Pt t).Monic ∧ (Pt t).natDegree = n ∧ (∀ Q : ℝ[X], Q.degree < n → It t (Pt t * Q) = 0) ∧
        ∀ P' : ℝ[X], P'.Monic → P'.natDegree = n →
          (∀ Q : ℝ[X], Q.degree < n → It t (P' * Q) = 0) → P' = Pt t :=
    fun ht ↦ exists_unique_monic_orthogonal_of_sq_pos (hIt_sq_pos ht) n
  have hPt0 : Pt 0 = P₁ n := by
    refine ((hPt_spec (Set.left_mem_Icc.mpr zero_le_one)).2.2.2 (P₁ n) (hO₁.monic n)
      (hO₁.natDegree n) fun Q hQ ↦ ?_).symm
    rw [hIt_eq 0, weightedPolyFunctional_apply]
    have hfun : (fun x ↦ (P₁ n * Q).eval x * wt 0 x) =
        fun x ↦ Q.eval x * (P₁ n).eval x * w₁ x := by
      ext x; simp only [wt, eval_mul, sub_zero, one_mul, zero_mul, add_zero]; ring
    rw [hfun]
    by_cases hQ0 : Q = 0
    · exact hO₁.integral_eval_mul_eq_zero_of_natDegree_lt (Or.inl hQ0)
    · rw [degree_eq_natDegree hQ0] at hQ
      exact hO₁.integral_eval_mul_eq_zero_of_natDegree_lt (Or.inr (WithBot.coe_lt_coe.mp hQ))
  have hPt1 : Pt 1 = P₂ n := by
    refine ((hPt_spec (Set.right_mem_Icc.mpr zero_le_one)).2.2.2 (P₂ n) (hO₂.monic n)
      (hO₂.natDegree n) fun Q hQ ↦ ?_).symm
    rw [hIt_eq 1, weightedPolyFunctional_apply]
    have hfun : (fun x ↦ (P₂ n * Q).eval x * wt 1 x) =
        fun x ↦ Q.eval x * (P₂ n).eval x * w₂ x := by
      ext x; simp only [wt, eval_mul, sub_self, zero_mul, one_mul, zero_add]; ring
    rw [hfun]
    by_cases hQ0 : Q = 0
    · exact hO₂.integral_eval_mul_eq_zero_of_natDegree_lt (Or.inl hQ0)
    · rw [degree_eq_natDegree hQ0] at hQ
      exact hO₂.integral_eval_mul_eq_zero_of_natDegree_lt (Or.inr (WithBot.coe_lt_coe.mp hQ))
  have hPt_split : ∀ {t}, t ∈ Set.Icc (0 : ℝ) 1 → (Pt t).Splits ∧ (Pt t).roots.Nodup :=
    fun {t} ht ↦ splits_and_nodup_of_continuous_orthogonal (hwt_nonneg ht) (hwt_int t)
      (hwt_pos ht) (hPt_spec ht).2.1 fun Q hQ ↦ by
        have h0 := (hPt_spec ht).2.2.1 Q hQ
        rw [hIt_eq t, weightedPolyFunctional_apply] at h0
        simpa only [eval_mul] using h0
  have hPt_cont : ∀ k : ℕ, ContinuousOn (fun t ↦ (Pt t).coeff k) (Set.Icc 0 1) := by
    have hIt_cont : ∀ m : ℕ, Continuous (fun t ↦ It t (X ^ m)) := fun m ↦ by
      simp_rw [It, momentFunctional_X_pow]
      exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hH_cont : Continuous (fun t ↦ hankelMatrix (It t) n) :=
      continuous_matrix fun a b ↦ by
        simpa only [hankelMatrix_apply] using hIt_cont ((a : ℕ) + (b : ℕ))
    have hv_cont : ∀ b : Fin n, Continuous (fun t ↦ -It t (X ^ ((b : ℕ) + n))) := fun b ↦
      (hIt_cont ((b : ℕ) + n)).neg
    intro k t₀ ht₀
    have hdet_ne : (hankelMatrix (It t₀) n).det ≠ 0 :=
      (det_hankelMatrix_pos_of_sq_pos (hIt_sq_pos ht₀) n).ne'
    have hinv_ring : ContinuousAt (Ring.inverse : ℝ → ℝ) (hankelMatrix (It t₀) n).det := by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet_ne
    have hinv_at : ContinuousAt (fun t ↦ (hankelMatrix (It t) n)⁻¹) t₀ :=
      (continuousAt_matrix_inv (hankelMatrix (It t₀) n) hinv_ring).comp
        (f := fun t ↦ hankelMatrix (It t) n) hH_cont.continuousAt
    have hc_at : ∀ j : Fin n, ContinuousAt
        (fun t ↦ ((hankelMatrix (It t) n)⁻¹ *ᵥ (fun k' : Fin n ↦ -It t (X ^ ((k' : ℕ) + n)))) j)
        t₀ := fun j ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum _ fun m _ ↦
        ((continuous_apply m |>.comp (continuous_apply j)).continuousAt.comp hinv_at).tendsto.mul
          (hv_cont m).continuousAt.tendsto
    have hcoeff_at : ContinuousAt (fun t ↦ (Pt t).coeff k) t₀ := by
      simp_rw [Pt, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
      exact continuousAt_const.tendsto.add (tendsto_finsetSum _ fun j _ ↦ by
        by_cases hjk : k = j.val
        · simpa [hjk] using (hc_at j).tendsto
        · simp [hjk])
    exact hcoeff_at.continuousWithinAt
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  have hF_cont : ∀ k ≤ n, Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ (Pt t.1).coeff k) :=
    fun k _ ↦ continuousOn_iff_continuous_domRestrict.mp (hPt_cont k)
  have hF_deg : ∀ t : Set.Icc (0 : ℝ) 1, (Pt t.1).degree = n := fun t ↦ by
    rw [degree_eq_natDegree (hPt_spec t.2).1.ne_zero, (hPt_spec t.2).2.1]
  have hF_card : ∀ t₀ : Set.Icc (0 : ℝ) 1, ∀ᶠ t in nhds t₀,
      ((Pt t.1).aroots ℂ).toFinset.card ≤ ((Pt t₀.1).aroots ℂ).toFinset.card := fun t₀ ↦ by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hle : ((Pt t.1).aroots ℂ).toFinset.card ≤ n := by
      calc ((Pt t.1).aroots ℂ).toFinset.card
          ≤ ((Pt t.1).aroots ℂ).card := Multiset.toFinset_card_le _
        _ ≤ ((Pt t.1).map (algebraMap ℝ ℂ)).natDegree := card_roots' _
        _ ≤ (Pt t.1).natDegree := natDegree_map_le
        _ = n := (hPt_spec t.2).2.1
    have hge : n ≤ ((Pt t₀.1).aroots ℂ).toFinset.card := by
      have hcard_real : (Pt t₀.1).roots.toFinset.card = n := by
        rw [Multiset.toFinset_card_of_nodup (hPt_split t₀.2).2,
          ← (hPt_split t₀.2).1.natDegree_eq_card_roots, (hPt_spec t₀.2).2.1]
      rw [← hcard_real]
      refine Finset.card_le_card_of_injOn (fun x : ℝ ↦ (x : ℂ)) (fun x hx ↦ ?_)
        (fun x _ y _ hxy ↦ Complex.ofReal_injective hxy)
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_aroots]
      refine ⟨(hPt_spec t₀.2).1.ne_zero, ?_⟩
      have hrt : (Pt t₀.1).IsRoot x :=
        (mem_roots (hPt_spec t₀.2).1.ne_zero).mp (Multiset.mem_toFinset.mp hx)
      dsimp only
      rw [aeval_def, show (x : ℂ) = algebraMap ℝ ℂ x from rfl, eval₂_hom (algebraMap ℝ ℂ) x,
        hrt.eq_zero, map_zero]
    exact hle.trans hge
  obtain ⟨m, r, hr_cont, hr_mono, hr_roots, _⟩ :=
    exists_continuous_ordered_roots_of_preconnectedSpace hF_cont hF_deg hF_card
  have hm : m = n := by
    let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    have hrange : Set.range (r t0) = (Pt 0).roots.toFinset := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe, Multiset.mem_toFinset]
      rw [mem_roots (hPt_spec t0.2).1.ne_zero]
      exact (hr_roots t0 x).symm
    have himg : Finset.univ.image (r t0) = (Pt 0).roots.toFinset := by
      apply Finset.coe_injective
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hrange
    have hc1 : (Finset.univ.image (r t0)).card = m := by
      rw [Finset.card_image_of_injective _ (hr_mono t0).injective, Finset.card_fin]
    have hc2 : (Pt 0).roots.toFinset.card = n := by
      rw [Multiset.toFinset_card_of_nodup (hPt_split t0.2).2,
        ← (hPt_split t0.2).1.natDegree_eq_card_roots, (hPt_spec t0.2).2.1]
    rw [← hc1, himg, hc2]
  let ρ : ℝ → Fin n → ℝ := fun t j ↦
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then r ⟨t, ht⟩ (finCongr hm.symm j) else 0
  have hρ_apply : ∀ {t} (ht : t ∈ Set.Icc (0 : ℝ) 1) (j : Fin n),
      ρ t j = r ⟨t, ht⟩ (finCongr hm.symm j) := fun {t} ht j ↦ by
    dsimp only [ρ]; split_ifs; rfl
  have hρ_range : ∀ {t} (ht : t ∈ Set.Icc (0 : ℝ) 1),
      Set.range (ρ t) = (Pt t).roots.toFinset := fun {t} ht ↦ by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, Multiset.mem_toFinset,
      mem_roots (hPt_spec ht).1.ne_zero]
    constructor
    · rintro ⟨j, rfl⟩
      rw [hρ_apply ht]
      exact (hr_roots ⟨t, ht⟩ _).mpr ⟨_, rfl⟩
    · intro hx
      obtain ⟨k, rfl⟩ := (hr_roots ⟨t, ht⟩ x).mp hx
      refine ⟨finCongr hm k, ?_⟩
      rw [hρ_apply ht]
      simp
  have hρ_mono : ∀ {t} (ht : t ∈ Set.Icc (0 : ℝ) 1), StrictMono (ρ t) := fun {t} ht j k hjk ↦ by
    rw [hρ_apply ht, hρ_apply ht]
    exact hr_mono ⟨t, ht⟩ (Fin.lt_def.mpr hjk)
  have hρ_eq_sort : ∀ {t} (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (hle : ((Pt t).roots.sort (· ≤ ·)).length = n),
      ρ t = fun j : Fin n ↦ ((Pt t).roots.sort (· ≤ ·))[j.val]'(by omega) :=
    fun {t} ht hle ↦ by
      have hsort_mono : StrictMono
          (fun j : Fin n ↦ ((Pt t).roots.sort (· ≤ ·))[j.val]'(by omega)) :=
        fun j k hjk ↦ nodup_sort_strictMono (hPt_split ht).2 (by omega) (by omega) hjk
      have hsort_range : Set.range
          (fun j : Fin n ↦ ((Pt t).roots.sort (· ≤ ·))[j.val]'(by omega)) =
          (Pt t).roots.toFinset := by
        ext x
        simp only [Set.mem_range, Finset.mem_coe, Multiset.mem_toFinset,
          ← Multiset.mem_sort (· ≤ ·)]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ List.getElem_mem _, fun hx ↦ by
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx; exact ⟨⟨k, by omega⟩, rfl⟩⟩
      exact (hρ_mono ht).range_inj_of_wellFoundedLT hsort_mono |>.mp
        ((hρ_range ht).trans hsort_range.symm)
  have hρ0 : ρ 0 ⟨i, hi⟩ =
      ((P₁ n).roots.sort (· ≤ ·))[i]'(by rw [hO₁.roots_sort_length hw₁_nonneg n]; exact hi) := by
    have h0 := congrFun (hρ_eq_sort (Set.left_mem_Icc.mpr zero_le_one) (by
      rw [hPt0, hO₁.roots_sort_length hw₁_nonneg n])) ⟨i, hi⟩
    simpa [hPt0] using h0
  have hρ1 : ρ 1 ⟨i, hi⟩ =
      ((P₂ n).roots.sort (· ≤ ·))[i]'(by rw [hO₂.roots_sort_length hw₂_nonneg n]; exact hi) := by
    have h1 := congrFun (hρ_eq_sort (Set.right_mem_Icc.mpr zero_le_one) (by
      rw [hPt1, hO₂.roots_sort_length hw₂_nonneg n])) ⟨i, hi⟩
    simpa [hPt1] using h1
  rw [← hρ0, ← hρ1]
  have hcont_on : ContinuousOn (fun t ↦ ρ t ⟨i, hi⟩) (Set.Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Set.Icc (0 : ℝ) 1).domRestrict (fun t ↦ ρ t ⟨i, hi⟩) =
        fun t : Set.Icc (0 : ℝ) 1 ↦ r t (finCongr hm.symm ⟨i, hi⟩) := by
      ext t; exact hρ_apply t.2 ⟨i, hi⟩
    rw [heq]
    exact hr_cont (finCongr hm.symm ⟨i, hi⟩)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont_on ?_
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
  intro t₀ ht₀_int
  rw [interior_Icc] at ht₀_int
  have ht₀_icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht₀_int
  have hnhds : Set.Ioo (0 : ℝ) 1 ∈ nhds t₀ := isOpen_Ioo.mem_nhds ht₀_int
  have hW : HasWeightParamDeriv s wt (fun x ↦ w₂ x - w₁ x) t₀ :=
    { integrable_moments := Filter.Eventually.of_forall (hwt_int ·)
      pos_sq := by
        filter_upwards [hnhds] with t ht Q hQ
        have ht_icc := Set.Ioo_subset_Icc_self ht
        simpa only [eval_pow] using integral_mul_pos_of_integral_pos (hwt_nonneg ht_icc)
          (hwt_int t) (hwt_pos ht_icc) (pow_ne_zero 2 hQ) fun x _ ↦ by
            rw [eval_pow]; exact sq_nonneg _
      integrable_deriv_moments := fun k ↦ by
        have h : (fun x ↦ x ^ k * (w₂ x - w₁ x)) =
            fun x ↦ x ^ k * w₂ x - x ^ k * w₁ x := by ext x; ring
        rw [h]
        exact (hO₂.integrableOn_pow_mul_weight k).sub (hO₁.integrableOn_pow_mul_weight k)
      hasDerivAt_moment := fun k ↦ by
        have heq : (fun t ↦ ∫ x in s, x ^ k * wt t x) =
            fun t ↦ (1 - t) * (∫ x in s, x ^ k * w₁ x) + t * (∫ x in s, x ^ k * w₂ x) := by
          ext t
          have h : (fun x ↦ x ^ k * wt t x) =
              fun x ↦ (1 - t) * (x ^ k * w₁ x) + t * (x ^ k * w₂ x) := by ext x; dsimp [wt]; ring
          rw [h, MeasureTheory.integral_add ((hO₁.integrableOn_pow_mul_weight k).const_mul (1 - t))
            ((hO₂.integrableOn_pow_mul_weight k).const_mul t),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        have hder_int : (∫ x in s, x ^ k * (w₂ x - w₁ x)) =
            (∫ x in s, x ^ k * w₂ x) - (∫ x in s, x ^ k * w₁ x) := by
          have h : (fun x ↦ x ^ k * (w₂ x - w₁ x)) =
              fun x ↦ x ^ k * w₂ x - x ^ k * w₁ x := by ext x; ring
          rw [h, MeasureTheory.integral_sub (hO₂.integrableOn_pow_mul_weight k)
            (hO₁.integrableOn_pow_mul_weight k)]
        rw [heq, hder_int]
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * (∫ x in s, x ^ k * w₁ x))
            (-(∫ x in s, x ^ k * w₁ x)) t₀ := by
          simpa using ((hasDerivAt_const t₀ (1 : ℝ)).fun_sub (hasDerivAt_id t₀)).mul_const
            (∫ x in s, x ^ k * w₁ x)
        have h2 : HasDerivAt (fun t : ℝ ↦ t * (∫ x in s, x ^ k * w₂ x))
            (∫ x in s, x ^ k * w₂ x) t₀ := by
          simpa using (hasDerivAt_id t₀).mul_const (∫ x in s, x ^ k * w₂ x)
        exact (h1.fun_add h2).congr_deriv (by ring) }
  have hPt_GS : ∀ t ∈ Set.Icc (0 : ℝ) 1, Pt t = gramSchmidtMonicPoly s (wt t) n := fun t ht ↦ by
    refine ((hPt_spec ht).2.2.2 (gramSchmidtMonicPoly s (wt t) n)
      (gramSchmidtMonicPoly_monic s (wt t) n)
      (gramSchmidtMonicPoly_natDegree s (wt t) n) fun Q hQ ↦ ?_).symm
    have hGS := isMonicOrthogonalOn_gramSchmidt s (wt t) (hwt_int t)
      fun p hp ↦ by
        have h := hIt_sq_pos ht p hp
        rw [hIt_eq t, weightedPolyFunctional_apply] at h
        simpa only [eval_pow] using h
    rw [hIt_eq t, weightedPolyFunctional_apply]
    have hfun : (fun x ↦ (gramSchmidtMonicPoly s (wt t) n * Q).eval x * wt t x) =
        fun x ↦ Q.eval x * (gramSchmidtMonicPoly s (wt t) n).eval x * wt t x := by
      ext x; simp only [eval_mul]; ring
    rw [hfun]
    by_cases hQ0 : Q = 0
    · exact hGS.integral_eval_mul_eq_zero_of_natDegree_lt (Or.inl hQ0)
    · rw [degree_eq_natDegree hQ0] at hQ
      exact hGS.integral_eval_mul_eq_zero_of_natDegree_lt (Or.inr (WithBot.coe_lt_coe.mp hQ))
  have hGS_ev : ∀ᶠ t in nhds t₀, IsMonicOrthogonalOn s (wt t)
      (gramSchmidtMonicPoly s (wt t)) (gramSchmidtNormSq s (wt t)) :=
    hW.eventually_isMonicOrthogonalOn_gramSchmidt
  obtain ⟨dP, _, _, hdP_coeff_GS⟩ := hW.exists_hasDerivAt_poly hGS_ev n
  have hdP_coeff : ∀ k, HasDerivAt (fun t ↦ (Pt t).coeff k) (dP.coeff k) t₀ := fun k ↦ by
    refine (hdP_coeff_GS k).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with t ht
    exact congrArg (fun p : ℝ[X] ↦ p.coeff k) (hPt_GS t (Set.Ioo_subset_Icc_self ht))
  let x₀ : ℝ := ρ t₀ ⟨i, hi⟩
  have hx₀_root : (Pt t₀).IsRoot x₀ := by
    refine (hr_roots ⟨t₀, ht₀_icc⟩ x₀).mpr ⟨finCongr hm.symm ⟨i, hi⟩, ?_⟩
    exact (hρ_apply ht₀_icc ⟨i, hi⟩).symm
  obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hx₀_root
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ (hPt_spec ht₀_icc).1.ne_zero)
  have hQ_deg_nat : Q.natDegree = n - 1 := by
    have hnat : (Pt t₀).natDegree = (X - C x₀).natDegree + Q.natDegree := by
      rw [hPQ, natDegree_mul (X_sub_C_ne_zero x₀) hQ0]
    rw [natDegree_X_sub_C, (hPt_spec ht₀_icc).2.1] at hnat; omega
  have hQ_not_root : Q.eval x₀ ≠ 0 := fun hQx0 ↦ by
    have hdvd2 : (X - C x₀) ^ 2 ∣ Pt t₀ := by
      obtain ⟨R, hQR⟩ := dvd_iff_isRoot.mpr hQx0
      exact ⟨R, by rw [hPQ, hQR]; ring⟩
    have hm : 2 ≤ (Pt t₀).rootMultiplicity x₀ :=
      (le_rootMultiplicity_iff (hPt_spec ht₀_icc).1.ne_zero).mpr hdvd2
    have hcount1 : (Pt t₀).roots.count x₀ = 1 :=
      le_antisymm (Multiset.nodup_iff_count_le_one.mp (hPt_split ht₀_icc).2 x₀)
        (Multiset.count_pos.mpr ((mem_roots (hPt_spec ht₀_icc).1.ne_zero).mpr hx₀_root))
    rw [count_roots] at hcount1
    omega
  have hP_deriv_val : (Pt t₀).derivative.eval x₀ = Q.eval x₀ := by
    have hd := congrArg Polynomial.derivative hPQ
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hd
    have he := congrArg (eval x₀) hd
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at he
    exact he
  have hPt_deg_ev : ∀ᶠ t in nhds t₀, (Pt t).natDegree ≤ n := by
    filter_upwards [hnhds] with t ht
    exact le_of_eq (hPt_spec (Set.Ioo_subset_Icc_self ht)).2.1
  have hx_deriv : HasDerivAt (fun t ↦ ρ t ⟨i, hi⟩)
      (-dP.eval x₀ / (Pt t₀).derivative.eval x₀) t₀ := by
    refine hasDerivAt_root_implicit (P := Pt) (dP := dP) (x := fun t ↦ ρ t ⟨i, hi⟩) (n := n)
      hPt_deg_ev hdP_coeff (hcont_on.continuousAt (Icc_mem_nhds ht₀_int.1 ht₀_int.2))
      (by filter_upwards [hnhds] with t ht
          have ht_icc := Set.Ioo_subset_Icc_self ht
          exact (hr_roots ⟨t, ht_icc⟩ _).mpr ⟨finCongr hm.symm ⟨i, hi⟩,
            (hρ_apply ht_icc ⟨i, hi⟩).symm⟩)
      (hP_deriv_val ▸ hQ_not_root)
  have hQ_deg : Q.degree < n := by
    rw [degree_eq_natDegree hQ0, hQ_deg_nat]; exact_mod_cast (by omega : n - 1 < n)
  have horth_homotopy := hasDerivAt_integral_eval_mul_const_poly_homotopy
    hO₁.integrableOn_pow_mul_weight hO₂.integrableOn_pow_mul_weight hPt_deg_ev hdP_coeff (Q := Q)
  have horth_zero : HasDerivAt
      (fun t ↦ ∫ x in s, (Pt t).eval x * Q.eval x * wt t x) 0 t₀ := by
    refine (hasDerivAt_const t₀ 0).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with t ht
    have ht_icc := Set.Ioo_subset_Icc_self ht
    have h0 := (hPt_spec ht_icc).2.2.1 Q hQ_deg
    rw [hIt_eq t, weightedPolyFunctional_apply] at h0
    simpa only [eval_mul] using h0
  have hdiff_zero : (∫ x in s, dP.eval x * Q.eval x * wt t₀ x) +
      (∫ x in s, (Pt t₀).eval x * Q.eval x * (w₂ x - w₁ x)) = 0 :=
    horth_homotopy.unique horth_zero
  let η : Fin n → ℝ := ρ t₀
  have hη_inj : Function.Injective η := (hρ_mono ht₀_icc).injective
  have hPt_nodal : Pt t₀ = C 1 * Lagrange.nodal Finset.univ η := by
    have himg : Finset.univ.image η = (Pt t₀).roots.toFinset := by
      apply Finset.coe_injective
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hρ_range ht₀_icc
    have hprod_fin : ∏ j : Fin n, (X - C (η j)) =
        ∏ r ∈ (Pt t₀).roots.toFinset, (X - C r) := by
      rw [← himg, Finset.prod_image fun a _ b _ hab ↦ hη_inj hab]
    have hprod_roots : ∏ r ∈ (Pt t₀).roots.toFinset, (X - C r) =
        ((Pt t₀).roots.map (fun r ↦ X - C r)).prod := by
      have hval : (Pt t₀).roots.toFinset.val = (Pt t₀).roots :=
        Multiset.dedup_eq_self.mpr (hPt_split ht₀_icc).2
      rw [Finset.prod_eq_multiset_prod, hval]
    rw [map_one, one_mul, Lagrange.nodal, hprod_fin, hprod_roots]
    have hsp := (hPt_split ht₀_icc).1.eq_prod_roots
    rw [(hPt_spec ht₀_icc).1.leadingCoeff, map_one, one_mul] at hsp
    exact hsp
  have hdPQ_deg : (dP * Q).degree < 2 * n := by
    by_cases hd0 : dP = 0
    · rw [hd0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe (2 * n)
    · rw [degree_mul, degree_eq_natDegree hd0, degree_eq_natDegree hQ0, hQ_deg_nat]
      exact_mod_cast (by omega : dP.natDegree + (n - 1) < 2 * n)
  have hquad := quadrature_exact_of_degree_lt_two_mul (I := It t₀) (η := η) (P := Pt t₀)
    (c := 1) one_ne_zero hη_inj hPt_nodal (fun R hR ↦ (hPt_spec ht₀_icc).2.2.1 R hR) hdPQ_deg
  conv_lhs at hquad => rw [hIt_eq t₀, weightedPolyFunctional_apply]
  simp_rw [eval_mul] at hquad
  have hsum_quad :
      (∑ j : Fin n, christoffelNumber (It t₀) η j * (dP.eval (η j) * Q.eval (η j))) =
        christoffelNumber (It t₀) η ⟨i, hi⟩ * dP.eval x₀ * Q.eval x₀ := by
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp only [η, x₀]; ring
    · intro j _ hjne
      have hj_root : (Pt t₀).eval (η j) = 0 :=
        (mem_roots (hPt_spec ht₀_icc).1.ne_zero).mp (Multiset.mem_toFinset.mp (by
          rw [← Finset.mem_coe, ← hρ_range ht₀_icc]; exact Set.mem_range_self j))
      rw [hPQ, eval_mul, eval_sub, eval_X, eval_C] at hj_root
      have hne_x : η j - x₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hjne (hη_inj h)
      have hQj : Q.eval (η j) = 0 := (mul_eq_zero.mp hj_root).resolve_left hne_x
      simp [hQj]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hlam_pos : 0 < christoffelNumber (It t₀) η ⟨i, hi⟩ :=
    christoffelNumber_pos one_ne_zero hη_inj hPt_nodal
      (fun R hR ↦ (hPt_spec ht₀_icc).2.2.1 R hR) (hIt_sq_pos ht₀_icc) ⟨i, hi⟩
  have hdP_prod : christoffelNumber (It t₀) η ⟨i, hi⟩ * dP.eval x₀ * Q.eval x₀ =
      -(∫ x in s, (Pt t₀).eval x * Q.eval x * (w₂ x - w₁ x)) := by
    linarith [hdiff_zero, hquad, hsum_quad]
  have hs_le_ne : (s ∩ Set.Iic x₀).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : s ⊆ Set.Ici x₀ := fun x hx ↦ by
      by_contra hlt; rw [Set.mem_Ici, not_le] at hlt
      exact Set.eq_empty_iff_forall_notMem.mp hempty x ⟨hx, hlt.le⟩
    have hlt := roots_mem_Ioi_of_continuous_orthogonal (hwt_nonneg ht₀_icc) (hwt_int t₀)
      (hwt_pos ht₀_icc) hsub (hPt_spec ht₀_icc).2.1 (fun R hR ↦ by
        have h0 := (hPt_spec ht₀_icc).2.2.1 R hR
        rw [hIt_eq t₀, weightedPolyFunctional_apply] at h0
        simpa only [eval_mul] using h0) ((mem_roots (hPt_spec ht₀_icc).1.ne_zero).mpr hx₀_root)
    exact lt_irrefl x₀ hlt
  have hs_gt_ne : (s ∩ Set.Ioi x₀).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : s ⊆ Set.Iic x₀ := fun x hx ↦ by
      by_contra hgt; rw [Set.mem_Iic, not_le] at hgt
      exact Set.eq_empty_iff_forall_notMem.mp hempty x ⟨hx, hgt⟩
    have hlt := roots_mem_Iio_of_continuous_orthogonal (hwt_nonneg ht₀_icc) (hwt_int t₀)
      (hwt_pos ht₀_icc) hsub (hPt_spec ht₀_icc).2.1 (fun R hR ↦ by
        have h0 := (hPt_spec ht₀_icc).2.2.1 R hR
        rw [hIt_eq t₀, weightedPolyFunctional_apply] at h0
        simpa only [eval_mul] using h0) ((mem_roots (hPt_spec ht₀_icc).1.ne_zero).mpr hx₀_root)
    exact lt_irrefl x₀ hlt
  obtain ⟨y₀, hy₀⟩ := hs_gt_ne
  have hbdd : BddAbove (ψ '' (s ∩ Set.Iic x₀)) :=
    ⟨ψ y₀, by rintro _ ⟨x, hx, rfl⟩; exact (hψ_mono hx.1 hy₀.1 (lt_of_le_of_lt hx.2 hy₀.2)).le⟩
  let α : ℝ := sSup (ψ '' (s ∩ Set.Iic x₀))
  have hα_le : ∀ x ∈ s ∩ Set.Iic x₀, ψ x ≤ α := fun x hx ↦
    le_csSup hbdd (Set.mem_image_of_mem ψ hx)
  have hα_ge : ∀ x ∈ s ∩ Set.Ioi x₀, α ≤ ψ x := fun x hx ↦
    csSup_le (Set.Nonempty.image ψ hs_le_ne) fun _ ⟨y, hy, hy_eq⟩ ↦
      hy_eq ▸ (hψ_mono hy.1 hx.1 (lt_of_le_of_lt hy.2 hx.2)).le
  have hratio_pos := markov_integral_ratio_pos hw₁_nonneg hO₁.integrableOn_pow_mul_weight
    hO₂.integrableOn_pow_mul_weight hO₁.integral_pos_zero hψ_mono hw_ratio hPQ hQ0
    hα_le hα_ge
  have hPQ_wt : ∫ x in s, (Pt t₀).eval x * Q.eval x * wt t₀ x = 0 := by
    have h0 := (hPt_spec ht₀_icc).2.2.1 Q hQ_deg
    rw [hIt_eq t₀, weightedPolyFunctional_apply] at h0
    simpa only [eval_mul] using h0
  have hPQ_diff : (∫ x in s, (Pt t₀).eval x * Q.eval x * (w₂ x - w₁ x)) =
      (∫ x in s, (Pt t₀).eval x * Q.eval x * w₂ x) -
        (∫ x in s, (Pt t₀).eval x * Q.eval x * w₁ x) := by
    have hfun : (fun x ↦ (Pt t₀).eval x * Q.eval x * (w₂ x - w₁ x)) =
        fun x ↦ (Pt t₀).eval x * Q.eval x * w₂ x - (Pt t₀).eval x * Q.eval x * w₁ x := by
      ext x; ring
    rw [hfun, MeasureTheory.integral_sub
      (integrableOn_eval_mul_eval_mul_weight_of_pow hO₂.integrableOn_pow_mul_weight _ Q)
      (integrableOn_eval_mul_eval_mul_weight_of_pow hO₁.integrableOn_pow_mul_weight _ Q)]
  have hPQ_wt_split : (1 - t₀) * (∫ x in s, (Pt t₀).eval x * Q.eval x * w₁ x) +
      t₀ * (∫ x in s, (Pt t₀).eval x * Q.eval x * w₂ x) = 0 := by
    have hfun : (fun x ↦ (Pt t₀).eval x * Q.eval x * wt t₀ x) =
        fun x ↦ (1 - t₀) * ((Pt t₀).eval x * Q.eval x * w₁ x) +
          t₀ * ((Pt t₀).eval x * Q.eval x * w₂ x) := by ext x; dsimp [wt]; ring
    have hi₁ :=
      (integrableOn_eval_mul_eval_mul_weight_of_pow hO₁.integrableOn_pow_mul_weight (Pt t₀) Q)
    have hi₂ :=
      (integrableOn_eval_mul_eval_mul_weight_of_pow hO₂.integrableOn_pow_mul_weight (Pt t₀) Q)
    rw [hfun, MeasureTheory.integral_add (hi₁.const_mul (1 - t₀)) (hi₂.const_mul t₀),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hPQ_wt
    exact hPQ_wt
  let A : ℝ := (1 - t₀) + t₀ * α
  have hα_nonneg : 0 ≤ α := by
    obtain ⟨z₀, hz₀⟩ := hs_le_ne
    exact le_trans (hψ_nonneg z₀ hz₀.1) (hα_le z₀ hz₀)
  have hA_pos : 0 < A := by nlinarith [ht₀_int.1, ht₀_int.2]
  have hcomb_eq : A * (∫ x in s, (Pt t₀).eval x * Q.eval x * (w₂ x - w₁ x)) =
      (∫ x in s, (Pt t₀).eval x * Q.eval x * w₂ x) -
        α * (∫ x in s, (Pt t₀).eval x * Q.eval x * w₁ x) := by
    dsimp only [A]
    rw [hPQ_diff]
    linear_combination (α - 1) * hPQ_wt_split
  have hrhs_pos : 0 < ∫ x in s, (Pt t₀).eval x * Q.eval x * (w₂ x - w₁ x) := by
    nlinarith [hA_pos, hratio_pos, hcomb_eq]
  have hderiv_val : deriv (fun t ↦ ρ t ⟨i, hi⟩) t₀ =
      (-dP.eval x₀ / (Pt t₀).derivative.eval x₀) := hx_deriv.deriv
  rw [hderiv_val, hP_deriv_val, div_eq_mul_inv]
  have hnum : 0 < -dP.eval x₀ * Q.eval x₀ := by
    have h1 : christoffelNumber (It t₀) η ⟨i, hi⟩ * (-dP.eval x₀ * Q.eval x₀) =
        ∫ x in s, (Pt t₀).eval x * Q.eval x * (w₂ x - w₁ x) := by linarith [hdP_prod]
    nlinarith [hlam_pos, hrhs_pos]
  have hinv_eq : (Q.eval x₀)⁻¹ = Q.eval x₀ * ((Q.eval x₀) ^ 2)⁻¹ := by
    field_simp [hQ_not_root]
  rw [hinv_eq, ← mul_assoc]
  exact mul_pos hnum (inv_pos.mpr (sq_pos_of_ne_zero hQ_not_root))

/-- **Markov's monotonicity theorem (strictly decreasing weight ratio)**: under the same
hypotheses as `Polynomial.continuous_markov_root_strictMono`, if `ψ` is strictly decreasing on
`s` (`StrictAntiOn ψ s`), then for every `n : ℕ` and `i < n`, the `i`-th sorted root of `P₁ n` is
strictly larger than the `i`-th sorted root of `P₂ n`. -/
theorem continuous_markov_root_strictAnti {s : Set ℝ} {w₁ w₂ ψ : ℝ → ℝ}
    {P₁ P₂ : ℕ → ℝ[X]} {h₁ h₂ : ℕ → ℝ}
    (hO₁ : IsMonicOrthogonalOn s w₁ P₁ h₁) (hO₂ : IsMonicOrthogonalOn s w₂ P₂ h₂)
    (hw₁_nonneg : ∀ x ∈ s, 0 ≤ w₁ x) (hψ_nonneg : ∀ x ∈ s, 0 ≤ ψ x)
    (hψ_anti : StrictAntiOn ψ s) (hw_ratio : ∀ x ∈ s, w₂ x = ψ x * w₁ x)
    (n i : ℕ) (hi : i < n) :
    ((P₂ n).roots.sort (· ≤ ·))[i]'(by
        have hw₂_nonneg : ∀ x ∈ s, 0 ≤ w₂ x := fun x hx ↦ by
          rw [hw_ratio x hx]; exact mul_nonneg (hψ_nonneg x hx) (hw₁_nonneg x hx)
        rw [hO₂.roots_sort_length hw₂_nonneg n]; exact hi) <
      ((P₁ n).roots.sort (· ≤ ·))[i]'(by rw [hO₁.roots_sort_length hw₁_nonneg n]; exact hi) := by
  have hw₂_nonneg : ∀ x ∈ s, 0 ≤ w₂ x := fun x hx ↦ by
    rw [hw_ratio x hx]; exact mul_nonneg (hψ_nonneg x hx) (hw₁_nonneg x hx)
  let s' : Set ℝ := (fun x : ℝ ↦ -x) ⁻¹' s
  let w₁' : ℝ → ℝ := fun x ↦ w₁ (-x)
  let w₂' : ℝ → ℝ := fun x ↦ w₂ (-x)
  let ψ' : ℝ → ℝ := fun x ↦ ψ (-x)
  let reflPoly : ℕ → ℝ[X] → ℝ[X] := fun m p ↦ C ((-1 : ℝ) ^ m) * p.comp (-X)
  have hmp : MeasureTheory.MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
    (Homeomorph.neg ℝ).measurableEmbedding
  have hrefl_int : ∀ {f : ℝ → ℝ},
      MeasureTheory.IntegrableOn f s → MeasureTheory.IntegrableOn (fun x ↦ f (-x)) s' :=
    fun hf ↦ (hmp.integrableOn_comp_preimage hemb).mpr hf
  have hrefl_eq : ∀ (f : ℝ → ℝ),
      ∫ x in s', f (-x) = ∫ x in s, f x := fun f ↦
    hmp.setIntegral_preimage_emb hemb f s
  have hrefl_monic_deg : ∀ {p : ℝ[X]} {m : ℕ}, p.Monic → p.natDegree = m →
      (reflPoly m p).Monic ∧ (reflPoly m p).natDegree = m := fun {p m} hpm hpd ↦ by
    have hcomp : p.comp (-X) =
        ∑ k ∈ Finset.range (m + 1), C (p.coeff k * (-1 : ℝ) ^ k) * X ^ k := by
      conv_lhs => rw [p.as_sum_range' (m + 1) (Nat.lt_succ_of_le hpd.le)]
      simp only [sum_comp, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    have hcoeff_m : (reflPoly m p).coeff m = 1 := by
      dsimp only [reflPoly]; rw [hcomp, coeff_C_mul, finsetSum_coeff]
      have hm1 : p.coeff m = 1 := by simpa [hpd] using hpm.coeff_natDegree
      rw [Finset.sum_eq_single m]
      · rw [coeff_C_mul_X_pow]; split_ifs with h
        · rw [hm1, one_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow]
        · exact absurd rfl h
      · intro k _ hkm; rw [coeff_C_mul_X_pow]; split_ifs with h
        · exact absurd h.symm hkm
        · rfl
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
    have hdeg_le : (reflPoly m p).natDegree ≤ m := by
      dsimp only [reflPoly]; rw [hcomp, Finset.mul_sum]
      refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
      rw [← mul_assoc, ← C_mul]
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hdeg_eq : (reflPoly m p).natDegree = m := by
      refine le_antisymm hdeg_le ?_
      by_contra hlt; push Not at hlt
      have h0 := coeff_eq_zero_of_natDegree_lt hlt
      rw [hcoeff_m] at h0; exact one_ne_zero h0
    refine ⟨?_, hdeg_eq⟩
    rw [Monic, leadingCoeff, hdeg_eq, hcoeff_m]
  have hrefl_ortho : ∀ {w : ℝ → ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ},
      IsMonicOrthogonalOn s w P h →
      IsMonicOrthogonalOn s' (fun x ↦ w (-x)) (fun m ↦ reflPoly m (P m)) h :=
    fun {w P h} hO ↦
      { monic := fun m ↦ (hrefl_monic_deg (hO.monic m) (hO.natDegree m)).1
        natDegree := fun m ↦ (hrefl_monic_deg (hO.monic m) (hO.natDegree m)).2
        integrable := fun m k ↦ by
          have hfun : (fun x ↦ (reflPoly m (P m)).eval x * (reflPoly k (P k)).eval x * w (-x)) =
              fun x ↦ ((-1 : ℝ) ^ m * (-1 : ℝ) ^ k) *
                ((P m).eval (-x) * (P k).eval (-x) * w (-x)) := by
            ext x; simp only [reflPoly, eval_mul, eval_C, eval_comp, eval_neg, eval_X]; ring
          rw [hfun]
          exact (hrefl_int (hO.integrable m k)).const_mul _
        integrable_mul_x := fun m k ↦ by
          have hfun : (fun x ↦
              x * (reflPoly m (P m)).eval x * (reflPoly k (P k)).eval x * w (-x)) =
              fun x ↦ -((-1 : ℝ) ^ m * (-1 : ℝ) ^ k) *
                ((-x) * (P m).eval (-x) * (P k).eval (-x) * w (-x)) := by
            ext x; simp only [reflPoly, eval_mul, eval_C, eval_comp, eval_neg, eval_X]; ring
          rw [hfun]
          exact (hrefl_int (hO.integrable_mul_x m k)).const_mul _
        normSq_pos := hO.normSq_pos
        ortho := fun m k ↦ by
          have hfun : (fun x ↦ (reflPoly m (P m)).eval x * (reflPoly k (P k)).eval x * w (-x)) =
              fun x ↦ ((-1 : ℝ) ^ m * (-1 : ℝ) ^ k) *
                ((P m).eval (-x) * (P k).eval (-x) * w (-x)) := by
            ext x; simp only [reflPoly, eval_mul, eval_C, eval_comp, eval_neg, eval_X]; ring
          rw [hfun, MeasureTheory.integral_const_mul,
            hrefl_eq (fun y ↦ (P m).eval y * (P k).eval y * w y), hO.ortho m k]
          split_ifs with heq
          · subst heq; simp [← mul_pow]
          · simp }
  have hO₁' := hrefl_ortho hO₁
  have hO₂' := hrefl_ortho hO₂
  have hw₁'_nonneg : ∀ x ∈ s', 0 ≤ w₁' x := fun x hx ↦ hw₁_nonneg (-x) hx
  have hw₂'_nonneg : ∀ x ∈ s', 0 ≤ w₂' x := fun x hx ↦ hw₂_nonneg (-x) hx
  have hψ'_nonneg : ∀ x ∈ s', 0 ≤ ψ' x := fun x hx ↦ hψ_nonneg (-x) hx
  have hψ'_mono : StrictMonoOn ψ' s' := fun _ ha _ hb hab ↦ hψ_anti hb ha (neg_lt_neg hab)
  have hw'_ratio : ∀ x ∈ s', w₂' x = ψ' x * w₁' x := fun x hx ↦ hw_ratio (-x) hx
  have hj_lt : n - 1 - i < n := by omega
  have hmono := continuous_markov_root_strictMono hO₁' hO₂' hw₁'_nonneg hψ'_nonneg hψ'_mono
    hw'_ratio n (n - 1 - i) hj_lt
  have hrefl_root_idx : ∀ {P : ℕ → ℝ[X]} {w : ℝ → ℝ} {h : ℕ → ℝ}
      (hO : IsMonicOrthogonalOn s w P h) (hw_nn : ∀ x ∈ s, 0 ≤ w x)
      (hO' : IsMonicOrthogonalOn s' (fun x ↦ w (-x)) (fun m ↦ reflPoly m (P m)) h)
      (hw'_nn : ∀ x ∈ s', 0 ≤ w (-x)),
      ((reflPoly n (P n)).roots.sort (· ≤ ·))[n - 1 - i]'(by
        rw [hO'.roots_sort_length hw'_nn n]; exact hj_lt) =
        -((P n).roots.sort (· ≤ ·))[i]'(by rw [hO.roots_sort_length hw_nn n]; exact hi) := by
    intro P w h hO hw_nn hO' hw'_nn
    let f : Fin n → ℝ := fun k ↦
      ((reflPoly n (P n)).roots.sort (· ≤ ·))[k.val]'(by
        rw [hO'.roots_sort_length hw'_nn n]; exact k.isLt)
    let g : Fin n → ℝ := fun k ↦
      -((P n).roots.sort (· ≤ ·))[n - 1 - k.val]'(by
        rw [hO.roots_sort_length hw_nn n]; omega)
    have hf_mono : StrictMono f := fun a b hab ↦
      hO'.roots_sort_strictMono hw'_nn n (by rw [hO'.roots_sort_length hw'_nn n]; exact a.isLt)
        (by rw [hO'.roots_sort_length hw'_nn n]; exact b.isLt) hab
    have hg_mono : StrictMono g := fun a b hab ↦ neg_lt_neg <|
      hO.roots_sort_strictMono hw_nn n (by rw [hO.roots_sort_length hw_nn n]; omega)
        (by rw [hO.roots_sort_length hw_nn n]; omega) (by omega)
    have hf_range : Set.range f = ((reflPoly n (P n)).roots.toFinset : Set ℝ) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe, Multiset.mem_toFinset, ← Multiset.mem_sort (· ≤ ·),
        f]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ List.getElem_mem _, fun hx ↦ by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
        have hk' : k < n := by rwa [← hO'.roots_sort_length hw'_nn n]
        exact ⟨⟨k, hk'⟩, rfl⟩⟩
    have hg_range : Set.range g = ((reflPoly n (P n)).roots.toFinset : Set ℝ) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe, Multiset.mem_toFinset,
        mem_roots (hO'.monic n).ne_zero, g]
      constructor
      · rintro ⟨k, rfl⟩
        have hmem : ((P n).roots.sort (· ≤ ·))[n - 1 - k.val]'(by
            rw [hO.roots_sort_length hw_nn n]; omega) ∈ (P n).roots := by
          rw [← Multiset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
        have hev := (mem_roots (hO.monic n).ne_zero).mp hmem
        dsimp only [reflPoly]
        rw [IsRoot.def, eval_mul, eval_C, eval_comp, eval_neg, eval_X, neg_neg,
          hev.eq_zero, mul_zero]
      · intro hx
        have hev : (P n).eval (-x) = 0 := by
          simp only [reflPoly, IsRoot.def, eval_mul, eval_C, eval_comp, eval_neg, eval_X] at hx
          exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero n (by norm_num))
        have hmem : -x ∈ (P n).roots.sort (· ≤ ·) := by
          rw [Multiset.mem_sort (· ≤ ·), mem_roots (hO.monic n).ne_zero]; exact hev
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
        have hk' : k < n := by rwa [← hO.roots_sort_length hw_nn n]
        refine ⟨⟨n - 1 - k, by omega⟩, ?_⟩
        simp only [show n - 1 - (n - 1 - k) = k by omega]
        linarith
    have heq := congrFun ((hf_mono.range_inj_of_wellFoundedLT hg_mono).mp
      (hf_range.trans hg_range.symm)) ⟨n - 1 - i, hj_lt⟩
    simpa [f, g, show n - 1 - (n - 1 - i) = i by omega] using heq
  rw [hrefl_root_idx hO₁ hw₁_nonneg hO₁' hw₁'_nonneg,
    hrefl_root_idx hO₂ hw₂_nonneg hO₂' hw₂'_nonneg] at hmono
  linarith

/-- Dot-notation wrapper for `Polynomial.continuous_markov_root_strictMono` on
`IsMonicOrthogonalOn`. -/
theorem IsMonicOrthogonalOn.markov_root_strictMono {s : Set ℝ} {w₁ w₂ ψ : ℝ → ℝ}
    {P₁ P₂ : ℕ → ℝ[X]} {h₁ h₂ : ℕ → ℝ}
    (hO₁ : IsMonicOrthogonalOn s w₁ P₁ h₁) (hO₂ : IsMonicOrthogonalOn s w₂ P₂ h₂)
    (hw₁_nonneg : ∀ x ∈ s, 0 ≤ w₁ x) (hψ_nonneg : ∀ x ∈ s, 0 ≤ ψ x)
    (hψ_mono : StrictMonoOn ψ s) (hw_ratio : ∀ x ∈ s, w₂ x = ψ x * w₁ x)
    (n i : ℕ) (hi : i < n) :
    ((P₁ n).roots.sort (· ≤ ·))[i]'(by rw [hO₁.roots_sort_length hw₁_nonneg n]; exact hi) <
      ((P₂ n).roots.sort (· ≤ ·))[i]'(by
        have hw₂_nonneg : ∀ x ∈ s, 0 ≤ w₂ x := fun x hx ↦ by
          rw [hw_ratio x hx]; exact mul_nonneg (hψ_nonneg x hx) (hw₁_nonneg x hx)
        rw [hO₂.roots_sort_length hw₂_nonneg n]; exact hi) :=
  continuous_markov_root_strictMono hO₁ hO₂ hw₁_nonneg hψ_nonneg hψ_mono hw_ratio n i hi

/-- Dot-notation wrapper for `Polynomial.continuous_markov_root_strictAnti` on
`IsMonicOrthogonalOn`. -/
theorem IsMonicOrthogonalOn.markov_root_strictAnti {s : Set ℝ} {w₁ w₂ ψ : ℝ → ℝ}
    {P₁ P₂ : ℕ → ℝ[X]} {h₁ h₂ : ℕ → ℝ}
    (hO₁ : IsMonicOrthogonalOn s w₁ P₁ h₁) (hO₂ : IsMonicOrthogonalOn s w₂ P₂ h₂)
    (hw₁_nonneg : ∀ x ∈ s, 0 ≤ w₁ x) (hψ_nonneg : ∀ x ∈ s, 0 ≤ ψ x)
    (hψ_anti : StrictAntiOn ψ s) (hw_ratio : ∀ x ∈ s, w₂ x = ψ x * w₁ x)
    (n i : ℕ) (hi : i < n) :
    ((P₂ n).roots.sort (· ≤ ·))[i]'(by
        have hw₂_nonneg : ∀ x ∈ s, 0 ≤ w₂ x := fun x hx ↦ by
          rw [hw_ratio x hx]; exact mul_nonneg (hψ_nonneg x hx) (hw₁_nonneg x hx)
        rw [hO₂.roots_sort_length hw₂_nonneg n]; exact hi) <
      ((P₁ n).roots.sort (· ≤ ·))[i]'(by rw [hO₁.roots_sort_length hw₁_nonneg n]; exact hi) :=
  continuous_markov_root_strictAnti hO₁ hO₂ hw₁_nonneg hψ_nonneg hψ_anti hw_ratio n i hi

end ContinuousMarkovMonotonicity

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section ContinuousMarkovWitnesses

private lemma isMonicOrthogonalOn_Ioo_zero_one_x :
    IsMonicOrthogonalOn (Set.Ioo (0 : ℝ) 1) (fun x ↦ x)
      (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun x ↦ x))
      (gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) (fun x ↦ x)) := by
  refine isMonicOrthogonalOn_gramSchmidt (Set.Ioo (0 : ℝ) 1) (fun x ↦ x) ?_ ?_
  · intro k
    have hcont : Continuous (fun x : ℝ ↦ x ^ k * x) := (continuous_pow k).mul continuous_id
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · intro Q hQ
    have hdiff : ((Set.Ioo (0 : ℝ) 1) \ (Q.roots.toFinset : Set ℝ)).Nonempty :=
      ((Set.Ioo_infinite zero_lt_one).sdiff Q.roots.toFinset.finite_toSet).nonempty
    obtain ⟨x₀, hx₀_mem, hx₀_nr⟩ := hdiff
    have hx₀_ne : Q.eval x₀ ≠ 0 := fun h0 ↦
      hx₀_nr (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h0)))
    have hpos_x₀ : 0 < (Q.eval x₀) ^ 2 * x₀ := mul_pos (sq_pos_of_ne_zero hx₀_ne) hx₀_mem.1
    have hcont : Continuous (fun x : ℝ ↦ (Q.eval x) ^ 2 * x) :=
      (Q.continuous.pow 2).mul continuous_id
    have hint_pos : 0 < ∫ x in (0 : ℝ)..1, (Q.eval x) ^ 2 * x :=
      intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
        (fun x hx ↦ mul_nonneg (sq_nonneg _) hx.1.le) ⟨x₀, Set.Ioo_subset_Icc_self hx₀_mem, hpos_x₀⟩
    rwa [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      at hint_pos

private lemma isMonicOrthogonalOn_Ioo_zero_one_const_two :
    IsMonicOrthogonalOn (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 2)
      (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 2))
      (gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 2)) := by
  have hO₁ := isMonicOrthogonalOn_Ioo_zero_one_const_one
  refine isMonicOrthogonalOn_gramSchmidt (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 2) ?_ ?_
  · intro k
    have hfun : (fun x : ℝ ↦ x ^ k * (2 : ℝ)) = fun x ↦ 2 * (x ^ k * 1) := by ext x; ring
    rw [hfun]
    exact (hO₁.integrableOn_pow_mul_weight k).const_mul 2
  · intro Q hQ
    have hfun : (fun x : ℝ ↦ (Q.eval x) ^ 2 * (2 : ℝ)) =
        fun x ↦ 2 * ((Q.eval x) ^ 2 * 1) := by ext x; ring
    rw [hfun, MeasureTheory.integral_const_mul]
    exact mul_pos two_pos (hO₁.integral_sq_pos_of_ne_zero hQ)

/-- Positive joint witness for `Polynomial.continuous_markov_root_strictMono` on `(0, 1)`:
comparing `w₁(x) = 1` (`P₁ 1 = X - 1/2`) against `w₂(x) = x` (`P₂ 1 = X - 2/3`) via the
strictly increasing ratio `ψ(x) = x` establishes the joint hypotheses and gives `1/2 < 2/3`. -/
theorem continuous_markov_witness_strictMono :
    let s := Set.Ioo (0 : ℝ) 1
    let P₁ := gramSchmidtMonicPoly s (fun _ ↦ 1)
    let P₂ := gramSchmidtMonicPoly s (fun x ↦ x)
    let h₁ := gramSchmidtNormSq s (fun _ ↦ 1)
    let h₂ := gramSchmidtNormSq s (fun x ↦ x)
    IsMonicOrthogonalOn s (fun _ ↦ 1) P₁ h₁ ∧ IsMonicOrthogonalOn s (fun x ↦ x) P₂ h₂ ∧
      (∀ n i (hi : i < n),
        ((P₁ n).roots.sort (· ≤ ·))[i]'(by
          rw [isMonicOrthogonalOn_Ioo_zero_one_const_one.roots_sort_length
            (fun _ _ ↦ zero_le_one) n]; exact hi) <
        ((P₂ n).roots.sort (· ≤ ·))[i]'(by
          rw [isMonicOrthogonalOn_Ioo_zero_one_x.roots_sort_length
            (fun _ hx ↦ hx.1.le) n]; exact hi)) :=
  ⟨isMonicOrthogonalOn_Ioo_zero_one_const_one, isMonicOrthogonalOn_Ioo_zero_one_x,
    fun n i hi ↦ continuous_markov_root_strictMono isMonicOrthogonalOn_Ioo_zero_one_const_one
      isMonicOrthogonalOn_Ioo_zero_one_x (fun _ _ ↦ zero_le_one) (fun _ hx ↦ hx.1.le)
      (fun _ _ _ _ h ↦ h) (fun _ _ ↦ (mul_one _).symm) n i hi⟩

/-- Sharpness witness for `Polynomial.continuous_markov_root_strictMono`: scaling `w₁(x) = 1` on
`(0, 1)` by the nonstrictly monotone constant ratio `ψ(x) = 2` (`w₂(x) = 2`) leaves every monic
orthogonal polynomial and root unchanged, so strict monotonicity fails without strict monotonicity
of `ψ`. -/
theorem not_continuous_markov_witness_strictMono_const :
    let s := Set.Ioo (0 : ℝ) 1
    let P₁ := gramSchmidtMonicPoly s (fun _ ↦ 1)
    let h₁ := gramSchmidtNormSq s (fun _ ↦ 1)
    let P₂ := gramSchmidtMonicPoly s (fun _ ↦ 2)
    let h₂ := gramSchmidtNormSq s (fun _ ↦ 2)
    IsMonicOrthogonalOn s (fun _ ↦ 1) P₁ h₁ ∧ IsMonicOrthogonalOn s (fun _ ↦ 2) P₂ h₂ ∧
      P₂ 1 = P₁ 1 ∧
      ¬ (((P₁ 1).roots.sort (· ≤ ·))[0]'(by
            rw [isMonicOrthogonalOn_Ioo_zero_one_const_one.roots_sort_length
              (fun _ _ ↦ zero_le_one) 1]; exact zero_lt_one) <
          ((P₂ 1).roots.sort (· ≤ ·))[0]'(by
            rw [isMonicOrthogonalOn_Ioo_zero_one_const_two.roots_sort_length
              (fun _ _ ↦ by norm_num) 1]; exact zero_lt_one)) := by
  have hO₁ := isMonicOrthogonalOn_Ioo_zero_one_const_one
  have hO₂ := isMonicOrthogonalOn_Ioo_zero_one_const_two
  have hO₂_tmp : IsMonicOrthogonalOn (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 2)
      (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1))
      (fun n ↦ 2 * gramSchmidtNormSq (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) n) :=
    { monic := hO₁.monic
      natDegree := hO₁.natDegree
      integrable := fun m n ↦ by
        have hfun : (fun x ↦ (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) m).eval x *
            (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) n).eval x * (2 : ℝ)) =
            fun x ↦ 2 * ((gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) m).eval x *
              (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) n).eval x * 1) := by
          ext x; ring
        rw [hfun]; exact (hO₁.integrable m n).const_mul 2
      integrable_mul_x := fun m n ↦ by
        have hfun : (fun x ↦ x * (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) m).eval x *
            (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) n).eval x * (2 : ℝ)) =
            fun x ↦ 2 * (x * (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) m).eval x *
              (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) n).eval x * 1) := by
          ext x; ring
        rw [hfun]; exact (hO₁.integrable_mul_x m n).const_mul 2
      normSq_pos := fun n ↦ mul_pos two_pos (hO₁.normSq_pos n)
      ortho := fun m n ↦ by
        have hfun : (fun x ↦ (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) m).eval x *
            (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) n).eval x * (2 : ℝ)) =
            fun x ↦ 2 * ((gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) m).eval x *
              (gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) n).eval x * 1) := by
          ext x; ring
        rw [hfun, MeasureTheory.integral_const_mul, hO₁.ortho m n]
        split_ifs <;> simp }
  have hP_eq : gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 2) 1 =
      gramSchmidtMonicPoly (Set.Ioo (0 : ℝ) 1) (fun _ ↦ 1) 1 :=
    congrFun (hO₂.eq_of_isMonicOrthogonalOn hO₂_tmp).1 1
  refine ⟨hO₁, hO₂, hP_eq, ?_⟩
  simp only [hP_eq, lt_self_iff_false, not_false_eq_true]

end ContinuousMarkovWitnesses

end Polynomial

end
