module

public import PaperLib.Analysis.PorousMedium.FiltrationDistributional1D
public import PaperLib.Analysis.PorousMedium.SineBasis1D

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Brézis–Crandall 1D Elliptic `L¹ ∩ L^∞` Uniqueness

Elliptic Fourier-sine Galerkin duality and `L¹(ℝ) ∩ L^∞(ℝ)` uniqueness for the resolvent difference
equation `w - lam * q_{xx} = 0` under the monotone sign pairing `0 ≤ w * q`.

## Main declarations

- `PorousMedium.elliptic_uniqueness_1D`: Brézis–Crandall (1979) `L¹ ∩ L^∞` elliptic uniqueness.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Elliptic Fourier-Sine Galerkin Duality and `L¹ ∩ L^∞` Uniqueness -/

section EllipticUniqueness

private lemma exists_elliptic_galerkin_sol {L lam ε A : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    (hε : 0 < ε) (N : ℕ)
    {a : ℝ → ℝ} (ha_meas : AEStronglyMeasurable a (volume.restrict (Ioc (-L) L)))
    (ha_lo : ∀ᵐ x ∂volume.restrict (Ioc (-L) L), ε ≤ a x)
    (ha_hi : ∀ᵐ x ∂volume.restrict (Ioc (-L) L), a x ≤ A)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ_supp : ∀ x, L ≤ |x| → θ x = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ φ (-L) = 0 ∧ φ L = 0 ∧
      (∫ x in (-L)..L, (deriv φ x) ^ 2) ≤ ∫ x in (-L)..L, (deriv θ x) ^ 2 ∧
      (2 * lam * ∫ x in (-L)..L, a x * (deriv (deriv φ) x) ^ 2) ≤
        ∫ x in (-L)..L, (deriv θ x) ^ 2 ∧
      ∀ (g : ℝ → ℝ), MemLp g 2 (volume.restrict (Ioc (-L) L)) →
        ∫ x in (-L)..L, g x * φ x =
          (∫ x in (-L)..L, g x * sineProj L N θ x) +
            lam * ∫ x in (-L)..L, sineProj L N g x * (a x * deriv (deriv φ) x) := by
  classical
  have hA : 0 ≤ A := by
    have hne : volume.restrict (Ioc (-L) L) ≠ 0 := by
      simp [Measure.restrict_eq_zero, hL]
    have : (ae (volume.restrict (Ioc (-L) L))).NeBot := ae_neBot.2 hne
    obtain ⟨x, hx⟩ := (ha_lo.and ha_hi).exists
    linarith [hx.1, hx.2]
  have ha_int : ∀ k j : ℕ, IntervalIntegrable
      (fun x ↦ a x * sineBasis L k x * sineBasis L j x) volume (-L) L := fun k j ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hSk : ∃ Ck, ∀ x ∈ Icc (-L) L, |sineBasis L k x| ≤ Ck := by
      obtain ⟨Ck, hCk⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuous_sineBasis L k).continuousOn (s := Icc (-L) L))
      exact ⟨Ck, fun x hx ↦ by simpa [Real.norm_eq_abs] using hCk x hx⟩
    have hSj : ∃ Cj, ∀ x ∈ Icc (-L) L, |sineBasis L j x| ≤ Cj := by
      obtain ⟨Cj, hCj⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuous_sineBasis L j).continuousOn (s := Icc (-L) L))
      exact ⟨Cj, fun x hx ↦ by simpa [Real.norm_eq_abs] using hCj x hx⟩
    rcases hSk with ⟨Ck, hCk⟩
    rcases hSj with ⟨Cj, hCj⟩
    have hmeas : AEStronglyMeasurable (fun x ↦ a x * sineBasis L k x * sineBasis L j x)
        (volume.restrict (Ioc (-L) L)) :=
      (ha_meas.mul (continuous_sineBasis L k).aestronglyMeasurable.restrict).mul
        (continuous_sineBasis L j).aestronglyMeasurable.restrict
    refine (integrableOn_const (C := A * max Ck 0 * max Cj 0)
      (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ha_lo, ha_hi, ae_restrict_mem measurableSet_Ioc] with x hlo hhi hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_trans hε.le hlo)]
    exact mul_le_mul (mul_le_mul hhi ((hCk x (Ioc_subset_Icc_self hx)).trans (le_max_left _ _))
      (abs_nonneg _) hA) ((hCj x (Ioc_subset_Icc_self hx)).trans (le_max_left _ _))
      (abs_nonneg _) (mul_nonneg hA (le_max_right _ _))
  let T : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun c j ↦ c j + lam * ∑ k : Fin N, (sineFreq L k) ^ 2 *
        (∫ x in (-L)..L, a x * sineBasis L k x * sineBasis L j x) * c k
      map_add' := fun c d ↦ by
        ext j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r c ↦ by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring }
  have hT_eq : ∀ (c : Fin N → ℝ),
      ∑ j : Fin N, (sineFreq L j) ^ 2 * c j * T c j =
        ∑ j : Fin N, (sineFreq L j) ^ 2 * c j ^ 2 +
          lam * ∫ x in (-L)..L, a x *
            (∑ k : Fin N, (sineFreq L k) ^ 2 * c k * sineBasis L k x) ^ 2 := fun c ↦ by
    set S : ℝ → ℝ := fun x ↦ ∑ k : Fin N, (sineFreq L k) ^ 2 * c k * sineBasis L k x
    have hS_sq : ∫ x in (-L)..L, a x * S x ^ 2 =
        ∑ j : Fin N, ∑ k : Fin N, (sineFreq L j) ^ 2 * c j * ((sineFreq L k) ^ 2 * c k) *
          ∫ x in (-L)..L, a x * sineBasis L k x * sineBasis L j x := by
      have hfn : (fun x ↦ a x * S x ^ 2) = fun x ↦ ∑ j : Fin N, ∑ k : Fin N,
          ((sineFreq L j) ^ 2 * c j * ((sineFreq L k) ^ 2 * c k)) *
            (a x * sineBasis L k x * sineBasis L j x) := by
        ext x; simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
      have hsum_j : ∀ j ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
          (fun x ↦ ∑ k : Fin N, ((sineFreq L j) ^ 2 * c j * ((sineFreq L k) ^ 2 * c k)) *
            (a x * sineBasis L k x * sineBasis L j x)) volume (-L) L := fun j _ ↦
        (intervalIntegral_finset_sum
          (f := fun (k : Fin N) x ↦
            ((sineFreq L j) ^ 2 * c j * ((sineFreq L k) ^ 2 * c k)) *
            (a x * sineBasis L k x * sineBasis L j x))
          fun k _ ↦ (ha_int k j).const_mul _).1
      rw [hfn, (intervalIntegral_finset_sum hsum_j).2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(intervalIntegral_finset_sum
        (f := fun (k : Fin N) x ↦
          ((sineFreq L j) ^ 2 * c j * ((sineFreq L k) ^ 2 * c k)) *
          (a x * sineBasis L k x * sineBasis L j x))
        fun k _ ↦ (ha_int k j).const_mul _).2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    rw [hS_sq]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
  have hT_inj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun c hc ↦ by
    have h0 := hT_eq c
    simp only [hc, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h0
    set S : ℝ → ℝ := fun x ↦ ∑ k : Fin N, (sineFreq L k) ^ 2 * c k * sineBasis L k x
    have hS_int_nonneg : 0 ≤ ∫ x in (-L)..L, a x * S x ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_nonneg_ae measurableSet_Ioc ?_
      rw [ae_restrict_iff' measurableSet_Ioc] at ha_lo
      filter_upwards [ha_lo] with x hx hmem
      exact mul_nonneg (le_trans hε.le (hx hmem)) (sq_nonneg _)
    have hsum_nonneg : 0 ≤ ∑ j : Fin N, (sineFreq L j) ^ 2 * c j ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hlamS : 0 ≤ lam * ∫ x in (-L)..L, a x * S x ^ 2 := mul_nonneg hlam.le hS_int_nonneg
    have hsum_zero : ∑ j : Fin N, (sineFreq L j) ^ 2 * c j ^ 2 = 0 := by linarith
    ext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)).1
      hsum_zero j (Finset.mem_univ j)
    rcases mul_eq_zero.1 hj with hμ | hcj
    · exact False.elim ((sineFreq_pos hL j).ne' (sq_eq_zero_iff.1 hμ))
    · exact sq_eq_zero_iff.1 hcj
  let θ_hat : Fin N → ℝ := fun j ↦ ∫ x in (-L)..L, θ x * sineBasis L j x
  obtain ⟨c, hc⟩ := T.injective_iff_surjective.1 hT_inj θ_hat
  let φ : ℝ → ℝ := fun x ↦ ∑ k : Fin N, c k * sineBasis L k x
  have hφ_cd : ContDiff ℝ ∞ φ :=
    ContDiff.sum (f := fun (k : Fin N) x ↦ c k * sineBasis L k x) fun k _ ↦
      contDiff_const.mul (contDiff_sineBasis L k)
  have hφ_neg : φ (-L) = 0 := by simp [φ, sineBasis_neg_endpoint]
  have hφ_pos : φ L = 0 := by simp [φ, sineBasis_pos_endpoint hL]
  have hφ_d : ∀ x, deriv φ x = ∑ k : Fin N, c k * deriv (sineBasis L k) x := fun x ↦
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun k _ ↦
      (((contDiff_sineBasis L k).differentiable (by simp) x).hasDerivAt).const_mul (c k)).deriv
  have hφ_dd : ∀ x, deriv (deriv φ) x =
      -∑ k : Fin N, (sineFreq L k) ^ 2 * c k * sineBasis L k x := fun x ↦ by
    have heq : deriv φ = fun y ↦ ∑ k : Fin N, c k * deriv (sineBasis L k) y := funext hφ_d
    rw [heq]
    have hsum : HasDerivAt (fun y ↦ ∑ k : Fin N, c k * deriv (sineBasis L k) y)
        (∑ k : Fin N, c k * (-(sineFreq L k) ^ 2 * sineBasis L k x)) x :=
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun k _ ↦
        (hasDerivAt_deriv_sineBasis L k x).const_mul (c k)
    rw [hsum.deriv, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  have hφ_d_sq : ∫ x in (-L)..L, (deriv φ x) ^ 2 = ∑ j : Fin N, (sineFreq L j) ^ 2 * c j ^ 2 := by
    have hfn : (fun x ↦ (deriv φ x) ^ 2) = fun x ↦ ∑ j : Fin N, ∑ k : Fin N,
        (c j * c k) * (deriv (sineBasis L j) x * deriv (sineBasis L k) x) := by
      ext x; simp only [hφ_d, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
    have hsum_j : ∀ j ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
        (fun x ↦ ∑ k : Fin N, (c j * c k) * (deriv (sineBasis L j) x * deriv (sineBasis L k) x))
        volume (-L) L := fun j _ ↦
      (intervalIntegral_finset_sum
        (f := fun (k : Fin N) x ↦
          (c j * c k) * (deriv (sineBasis L j) x * deriv (sineBasis L k) x))
        fun k _ ↦ (continuous_const.mul (((contDiff_sineBasis L j).continuous_deriv (by simp)).mul
          ((contDiff_sineBasis L k).continuous_deriv (by simp)))).intervalIntegrable (-L) L).1
    rw [hfn, (intervalIntegral_finset_sum hsum_j).2]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(intervalIntegral_finset_sum
      (f := fun (k : Fin N) x ↦
        (c j * c k) * (deriv (sineBasis L j) x * deriv (sineBasis L k) x))
      fun k _ ↦ (continuous_const.mul (((contDiff_sineBasis L j).continuous_deriv (by simp)).mul
        ((contDiff_sineBasis L k).continuous_deriv (by simp)))).intervalIntegrable (-L) L).2]
    have hinner : ∑ k : Fin N, ∫ x in (-L)..L,
          (c j * c k) * (deriv (sineBasis L j) x * deriv (sineBasis L k) x) =
        ∑ k : Fin N, if j = k then (c j * c k) * (sineFreq L j) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_deriv_sineBasis_mul_deriv_sineBasis hL j k]
      by_cases hjk : j = k
      · simp [hjk]
      · have hval : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
        simp only [hjk, hval, ite_false, mul_zero]
    rw [hinner, Finset.sum_ite_eq]
    simp only [hj, ite_true, sq]; ring
  have ha_dd_sq : ∫ x in (-L)..L, a x * (deriv (deriv φ) x) ^ 2 =
      ∫ x in (-L)..L, a x * (∑ k : Fin N, (sineFreq L k) ^ 2 * c k * sineBasis L k x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hφ_dd x, neg_sq]
  have hθ_proj_d_sq : ∑ j : Fin N, (sineFreq L j) ^ 2 * θ_hat j ^ 2 ≤
      ∫ x in (-L)..L, (deriv θ x) ^ 2 := by
    have hproj := sineProj_deriv_energy_le hL N hθ hθ_supp
    rw [integral_deriv_sineProj_sq hL N θ] at hproj
    rwa [← Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ (sineFreq L j) ^ 2 * (∫ y in (-L)..L, θ y * sineBasis L j y) ^ 2) N] at hproj
  have hE := hT_eq c
  rw [hc] at hE
  have hyoung : 2 * ∑ j : Fin N, (sineFreq L j) ^ 2 * c j * θ_hat j ≤
      ∑ j : Fin N, (sineFreq L j) ^ 2 * c j ^ 2 +
        ∑ j : Fin N, (sineFreq L j) ^ 2 * θ_hat j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    nlinarith [sq_nonneg (sineFreq L j * (c j - θ_hat j))]
  have hbound : ∑ j : Fin N, (sineFreq L j) ^ 2 * c j ^ 2 +
      2 * lam * ∫ x in (-L)..L, a x * (deriv (deriv φ) x) ^ 2 ≤
      ∫ x in (-L)..L, (deriv θ x) ^ 2 := by
    rw [ha_dd_sq]; linarith
  have hnonneg_d : 0 ≤ ∑ j : Fin N, (sineFreq L j) ^ 2 * c j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnonneg_a : 0 ≤ 2 * lam * ∫ x in (-L)..L, a x * (deriv (deriv φ) x) ^ 2 := by
    refine mul_nonneg (by positivity) ?_
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_nonneg_ae measurableSet_Ioc ?_
    rw [ae_restrict_iff' measurableSet_Ioc] at ha_lo
    filter_upwards [ha_lo] with x hx hmem
    exact mul_nonneg (le_trans hε.le (hx hmem)) (sq_nonneg _)
  refine ⟨φ, hφ_cd, hφ_neg, hφ_pos, ?_, ?_, fun g hg ↦ ?_⟩
  · rw [hφ_d_sq]; linarith
  · linarith
  · have hgi : IntervalIntegrable g volume (-L) L := by
      have : IsFiniteMeasure (volume.restrict (Ioc (-L) L)) :=
        isFiniteMeasure_restrict.2 (by simp)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
        (hg.integrable one_le_two)
    set g_hat : Fin N → ℝ := fun j ↦ ∫ x in (-L)..L, g x * sineBasis L j x
    have hL1 : ∫ x in (-L)..L, g x * φ x = ∑ j : Fin N, c j * g_hat j := by
      have hfn : (fun x ↦ g x * φ x) =
          fun x ↦ ∑ j : Fin N, c j * (g x * sineBasis L j x) := by
        ext x; simp only [φ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [hfn, (intervalIntegral_finset_sum
        (f := fun (j : Fin N) x ↦ c j * (g x * sineBasis L j x)) fun j _ ↦
        ((hgi.mul_continuousOn (continuous_sineBasis L j).continuousOn).const_mul (c j))).2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    have hR1 : ∫ x in (-L)..L, g x * sineProj L N θ x = ∑ j : Fin N, θ_hat j * g_hat j := by
      have hfn : (fun x ↦ g x * sineProj L N θ x) =
          fun x ↦ ∑ k ∈ Finset.range N,
            (∫ y in (-L)..L, θ y * sineBasis L k y) * (g x * sineBasis L k x) := by
        ext x; simp only [sineProj_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      rw [hfn, (intervalIntegral_finset_sum
        (f := fun k x ↦ (∫ y in (-L)..L, θ y * sineBasis L k y) * (g x * sineBasis L k x))
        fun k _ ↦ ((hgi.mul_continuousOn (continuous_sineBasis L k).continuousOn).const_mul
          _)).2]
      simp_rw [intervalIntegral.integral_const_mul]
      exact (Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        (∫ y in (-L)..L, θ y * sineBasis L j y) * (∫ x in (-L)..L, g x * sineBasis L j x)) N).symm
    have hR2 : ∫ x in (-L)..L, sineProj L N g x * (a x * deriv (deriv φ) x) =
        ∑ j : Fin N, g_hat j *
          (-∑ k : Fin N, (sineFreq L k) ^ 2 * c k *
            ∫ x in (-L)..L, a x * sineBasis L k x * sineBasis L j x) := by
      have hfn : (fun x ↦ sineProj L N g x * (a x * deriv (deriv φ) x)) =
          fun x ↦ ∑ j : Fin N, ∑ k : Fin N, (-(g_hat j * (sineFreq L k) ^ 2 * c k)) *
            (a x * sineBasis L k x * sineBasis L j x) := by
        ext x
        have hs : sineProj L N g x = ∑ j : Fin N, g_hat j * sineBasis L j x :=
          (Fin.sum_univ_eq_sum_range
            (fun j : ℕ ↦ (∫ y in (-L)..L, g y * sineBasis L j y) * sineBasis L j x) N).symm
        rw [hs, hφ_dd x, mul_neg, mul_neg, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have hsum_j : ∀ j ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
          (fun x ↦ ∑ k : Fin N, (-(g_hat j * (sineFreq L k) ^ 2 * c k)) *
            (a x * sineBasis L k x * sineBasis L j x)) volume (-L) L := fun j _ ↦
        (intervalIntegral_finset_sum
          (f := fun (k : Fin N) x ↦ (-(g_hat j * (sineFreq L k) ^ 2 * c k)) *
            (a x * sineBasis L k x * sineBasis L j x))
          fun k _ ↦ (ha_int k j).const_mul _).1
      rw [hfn, (intervalIntegral_finset_sum hsum_j).2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(intervalIntegral_finset_sum
        (f := fun (k : Fin N) x ↦ (-(g_hat j * (sineFreq L k) ^ 2 * c k)) *
          (a x * sineBasis L k x * sineBasis L j x))
        fun k _ ↦ (ha_int k j).const_mul _).2]
      simp_rw [intervalIntegral.integral_const_mul, mul_neg, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    rw [hL1, hR1, hR2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := congrFun hc j
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at hj
    calc c j * g_hat j
        = (θ_hat j - lam * ∑ k : Fin N, (sineFreq L k) ^ 2 *
            (∫ x in (-L)..L, a x * sineBasis L k x * sineBasis L j x) * c k) * g_hat j := by
          rw [← hj]; ring
      _ = θ_hat j * g_hat j +
            lam * (g_hat j * -∑ k : Fin N, (sineFreq L k) ^ 2 * c k *
              ∫ x in (-L)..L, a x * sineBasis L k x * sineBasis L j x) := by
          have hsum_comm :
              (∑ k : Fin N, (sineFreq L k) ^ 2 *
                (∫ x in (-L)..L, a x * sineBasis L k x * sineBasis L j x) * c k) =
              ∑ k : Fin N, (sineFreq L k) ^ 2 * c k *
                ∫ x in (-L)..L, a x * sineBasis L k x * sineBasis L j x :=
            Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hsum_comm]; ring

/-- Cutoff remainder estimate on `[-2R, 2R]` for `2 * lam * q * χ_R' * φ' + lam * q * χ_R'' * φ`. -/
theorem elliptic_cutoff_terms_le {lam Mq C₁ C₂ R Eθ : ℝ}
    (hlam : 0 < lam) (hMq0 : 0 ≤ Mq) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hR_pos : 0 < R)
    (hχ_deriv : (∀ x, |deriv (smoothCutoff R) x| ≤ C₁ / R) ∧
      (∀ x, |deriv (deriv (smoothCutoff R)) x| ≤ C₂ / R ^ 2))
    {q φ : ℝ → ℝ} (hq_meas : AEStronglyMeasurable q volume) (hMq : ∀ᵐ x, |q x| ≤ Mq)
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_neg : φ (-(2 * R)) = 0)
    (hφ_d_E : ∫ x in (-(2 * R))..(2 * R), (deriv φ x) ^ 2 ≤ Eθ) :
    |∫ x in (-(2 * R))..(2 * R), 2 * lam * q x * deriv (smoothCutoff R) x * deriv φ x| +
      |∫ x in (-(2 * R))..(2 * R), lam * q x * deriv (deriv (smoothCutoff R)) x * φ x| ≤
      (2 * lam * Mq * (2 * C₁ * Real.sqrt Eθ) + lam * Mq * (8 * C₂ * Real.sqrt Eθ)) /
        Real.sqrt R := by
  set L : ℝ := 2 * R
  have hL_le : -L ≤ L := by dsimp [L]; linarith
  have hi_qφ' : IntervalIntegrable (fun x ↦ 2 * lam * q x * deriv (smoothCutoff R) x * deriv φ x)
      volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL_le]
    have hd_cont : Continuous (deriv φ) := (contDiff_deriv_of_contDiff_infty hφ_cd).continuous
    obtain ⟨Bd, hBd⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hd_cont.continuousOn (s := Icc (-L) L))
    have hχd_cont : Continuous (deriv (smoothCutoff R)) :=
      (contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R)).continuous
    refine (integrableOn_const (C := 2 * lam * Mq * (C₁ / R) * max Bd 0)
      (hs := measure_Ioc_lt_top.ne)).mono'
      ((((hq_meas.restrict.const_mul (2 * lam)).mul
        hχd_cont.aestronglyMeasurable.restrict).mul hd_cont.aestronglyMeasurable.restrict)) ?_
    filter_upwards [ae_restrict_of_ae hMq, ae_restrict_mem measurableSet_Ioc] with x hqx hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * lam)]
    have hd_le : |deriv φ x| ≤ Bd := by
      simpa [Real.norm_eq_abs] using hBd x (Ioc_subset_Icc_self hx)
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hqx (by positivity))
      (hχ_deriv.1 x) (abs_nonneg _) (by positivity))
      (hd_le.trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hi_qφ : IntervalIntegrable
      (fun x ↦ lam * q x * deriv (deriv (smoothCutoff R)) x * φ x) volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL_le]
    obtain ⟨Bφ, hBφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ_cd.continuous.continuousOn (s := Icc (-L) L))
    have hχdd_cont : Continuous (deriv (deriv (smoothCutoff R))) :=
      (contDiff_deriv_of_contDiff_infty
        (contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R))).continuous
    refine (integrableOn_const (C := lam * Mq * (C₂ / R ^ 2) * max Bφ 0)
      (hs := measure_Ioc_lt_top.ne)).mono'
      ((((hq_meas.restrict.const_mul lam).mul
        hχdd_cont.aestronglyMeasurable.restrict).mul
        hφ_cd.continuous.aestronglyMeasurable.restrict)) ?_
    filter_upwards [ae_restrict_of_ae hMq, ae_restrict_mem measurableSet_Ioc] with x hqx hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hlam]
    have hφ_le : |φ x| ≤ Bφ := by
      simpa [Real.norm_eq_abs] using hBφ x (Ioc_subset_Icc_self hx)
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hqx hlam.le)
      (hχ_deriv.2 x) (abs_nonneg _) (by positivity))
      (hφ_le.trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hB4 : |∫ x in (-L)..L, 2 * lam * q x * deriv (smoothCutoff R) x * deriv φ x| ≤
      2 * lam * Mq * (2 * C₁ * Real.sqrt Eθ) / Real.sqrt R := by
    have h1 : |∫ x in (-L)..L, 2 * lam * q x * deriv (smoothCutoff R) x * deriv φ x| ≤
        2 * lam * Mq * ∫ x in (-L)..L, |deriv (smoothCutoff R) x| * |deriv φ x| := by
      have h_eq : 2 * lam * Mq * ∫ x in (-L)..L, |deriv (smoothCutoff R) x| * |deriv φ x| =
          ∫ x in (-L)..L, 2 * lam * Mq * (|deriv (smoothCutoff R) x| * |deriv φ x|) :=
        (intervalIntegral.integral_const_mul _ _).symm
      rw [h_eq]
      refine (intervalIntegral.abs_integral_le_integral_abs hL_le).trans
        (intervalIntegral.integral_mono_ae_restrict hL_le hi_qφ'.abs ?_ ?_)
      · exact ((((contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R)).continuous.abs).mul
          ((contDiff_deriv_of_contDiff_infty hφ_cd).continuous.abs)).const_mul
            (2 * lam * Mq)).intervalIntegrable (-L) L
      · filter_upwards [ae_restrict_of_ae hMq] with x hqx
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * lam)]
        calc 2 * lam * |q x| * |deriv (smoothCutoff R) x| * |deriv φ x|
            ≤ 2 * lam * Mq * |deriv (smoothCutoff R) x| * |deriv φ x| := by gcongr
          _ = 2 * lam * Mq * (|deriv (smoothCutoff R) x| * |deriv φ x|) := by ring
    have hχd_sq : IntervalIntegrable (fun x ↦ |deriv (smoothCutoff R) x| ^ 2) volume (-L) L :=
      (((contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R)).continuous.abs).pow 2)
        |>.intervalIntegrable (-L) L
    have hφd_sq : IntervalIntegrable (fun x ↦ |deriv φ x| ^ 2) volume (-L) L :=
      (((contDiff_deriv_of_contDiff_infty hφ_cd).continuous.abs).pow 2).intervalIntegrable (-L) L
    have hprod_d : IntervalIntegrable (fun x ↦ |deriv (smoothCutoff R) x| * |deriv φ x|)
        volume (-L) L :=
      (((contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R)).continuous.abs).mul
        ((contDiff_deriv_of_contDiff_infty hφ_cd).continuous.abs)).intervalIntegrable (-L) L
    have hcs := abs_intervalIntegral_mul_le_sqrt hL_le hχd_sq hφd_sq hprod_d
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hL_le fun _ _ ↦ by positivity)] at hcs
    have hχd_bound : ∫ x in (-L)..L, |deriv (smoothCutoff R) x| ^ 2 ≤ 4 * C₁ ^ 2 / R := by
      have hpt : ∫ x in (-L)..L, |deriv (smoothCutoff R) x| ^ 2 ≤
          ∫ _x in (-L)..L, (C₁ / R) ^ 2 := by
        refine intervalIntegral.integral_mono_ae_restrict hL_le hχd_sq
          intervalIntegrable_const (Eventually.of_forall fun x ↦ ?_)
        exact sq_le_sq.2 (by
          rw [abs_abs, abs_of_nonneg (div_nonneg hC₁ hR_pos.le)]
          exact hχ_deriv.1 x)
      refine hpt.trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, show L - -L = 4 * R by simp only [L]; ring]
      field_simp [hR_pos.ne']
    have hφd_bound2 : ∫ x in (-L)..L, |deriv φ x| ^ 2 ≤ Eθ := by
      simpa only [sq_abs] using hφ_d_E
    have hsqrt1 : Real.sqrt (∫ x in (-L)..L, |deriv (smoothCutoff R) x| ^ 2) ≤
        2 * C₁ / Real.sqrt R := by
      have h_eq : (2 * C₁ / Real.sqrt R) ^ 2 = 4 * C₁ ^ 2 / R := by
        rw [div_pow, mul_pow, Real.sq_sqrt hR_pos.le]; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C₁ / Real.sqrt R), h_eq]
      exact Real.sqrt_le_sqrt hχd_bound
    refine h1.trans ?_
    calc 2 * lam * Mq * ∫ x in (-L)..L, |deriv (smoothCutoff R) x| * |deriv φ x|
        ≤ 2 * lam * Mq * (Real.sqrt (∫ x in (-L)..L, |deriv (smoothCutoff R) x| ^ 2) *
            Real.sqrt (∫ x in (-L)..L, |deriv φ x| ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ 2 * lam * Mq * ((2 * C₁ / Real.sqrt R) * Real.sqrt Eθ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsqrt1 (Real.sqrt_le_sqrt hφd_bound2) (Real.sqrt_nonneg _) (by positivity))
            (by positivity)
      _ = 2 * lam * Mq * (2 * C₁ * Real.sqrt Eθ) / Real.sqrt R := by ring
  have hB5 : |∫ x in (-L)..L, lam * q x * deriv (deriv (smoothCutoff R)) x * φ x| ≤
      lam * Mq * (8 * C₂ * Real.sqrt Eθ) / Real.sqrt R := by
    have hφ_Linf : ∀ x ∈ Icc (-L) L, |φ x| ≤ 2 * Real.sqrt R * Real.sqrt Eθ := fun x hx ↦ by
      have hftc : φ x - φ (-L) = ∫ y in (-L)..x, deriv φ y :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ ↦ (hφ_cd.differentiable (by simp) y).hasDerivAt)
          ((contDiff_deriv_of_contDiff_infty hφ_cd).continuous.intervalIntegrable _ _)).symm
      rw [hφ_neg, sub_zero] at hftc
      have h_abs : |φ x| ≤ ∫ y in (-L)..L, |deriv φ y| := by
        rw [hftc]
        have h1 : |∫ y in (-L)..x, deriv φ y| ≤ ∫ y in (-L)..x, |deriv φ y| :=
          intervalIntegral.abs_integral_le_integral_abs hx.1
        refine h1.trans (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (((contDiff_deriv_of_contDiff_infty hφ_cd).continuous.abs).intervalIntegrable (-L) L))
      have hcs := abs_intervalIntegral_mul_le_sqrt hL_le
        (f := fun _ ↦ (1 : ℝ)) (g := fun y ↦ |deriv φ y|)
        intervalIntegrable_const
        ((((contDiff_deriv_of_contDiff_infty hφ_cd).continuous.abs).pow 2).intervalIntegrable
          (-L) L)
        ((contDiff_deriv_of_contDiff_infty hφ_cd).continuous.abs.intervalIntegrable (-L) L
          |>.congr (fun y _ ↦ by simp))
      simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one,
        sq_abs] at hcs
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg hL_le fun _ _ ↦ abs_nonneg _),
        show L - -L = 4 * R by simp only [L]; ring,
        show Real.sqrt (4 * R) = 2 * Real.sqrt R by
          rw [show (4 : ℝ) * R = 2 ^ 2 * R by ring, Real.sqrt_mul (by positivity),
            Real.sqrt_sq zero_le_two]] at hcs
      exact h_abs.trans (hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hφ_d_E)
        (by positivity)))
    have h1 : |∫ x in (-L)..L, lam * q x * deriv (deriv (smoothCutoff R)) x * φ x| ≤
        ∫ x in (-L)..L, lam * Mq * (C₂ / R ^ 2) * (2 * Real.sqrt R * Real.sqrt Eθ) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hL_le).trans
        (intervalIntegral.integral_mono_ae_restrict hL_le hi_qφ.abs
          intervalIntegrable_const ?_)
      filter_upwards [ae_restrict_of_ae hMq, ae_restrict_mem measurableSet_Icc] with x hqx hx
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hlam]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hqx hlam.le)
        (hχ_deriv.2 x) (abs_nonneg _) (by positivity))
        (hφ_Linf x hx) (abs_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, show L - -L = 4 * R by simp only [L]; ring]
    have hRsqrt : 0 < Real.sqrt R := Real.sqrt_pos.2 hR_pos
    field_simp [hR_pos.ne', hRsqrt.ne']
    rw [Real.sq_sqrt hR_pos.le]; ring
  exact (add_le_add hB4 hB5).trans_eq (add_div _ _ _).symm

/-- **Brézis–Crandall 1D Elliptic Uniqueness**: if `lam > 0`, `w ∈ L¹(ℝ) ∩ L^∞(ℝ)`, `q ∈ L^∞(ℝ)`
satisfy `0 ≤ w * q` and `(w = 0 → q = 0)` a.e., and `w - lam q_{xx} = 0` distributionally on `ℝ`,
then `w = 0` almost everywhere. -/
theorem elliptic_uniqueness_1D {lam : ℝ} (hlam : 0 < lam) {w q : ℝ → ℝ}
    (hw_int : Integrable w) (hw_bdd : ∃ M : ℝ, ∀ᵐ x, |w x| ≤ M)
    (hq_meas : AEStronglyMeasurable q volume) (hq_bdd : ∃ M : ℝ, ∀ᵐ x, |q x| ≤ M)
    (hmon : ∀ᵐ x, 0 ≤ w x * q x) (hzero : ∀ᵐ x, w x = 0 → q x = 0)
    (hpde : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ R > 0, ∀ x, R ≤ |x| → φ x = 0) →
      ∫ x, (w x * φ x - lam * q x * deriv (deriv φ) x) = 0) :
    w =ᵐ[volume] 0 := by
  obtain ⟨Mw, hMw⟩ := hw_bdd
  obtain ⟨Mq, hMq⟩ := hq_bdd
  have hMw0 : 0 ≤ Mw := by
    obtain ⟨x, hx⟩ := hMw.exists
    exact (abs_nonneg _).trans hx
  have hMq0 : 0 ≤ Mq := by
    obtain ⟨x, hx⟩ := hMq.exists
    exact (abs_nonneg _).trans hx
  obtain ⟨C₁, C₂, hC₁, hC₂, hχ_deriv⟩ := exists_bound_deriv_smoothCutoff
  refine ae_eq_zero_of_forall_integral_mul_contDiff_compact hw_int fun θ hθ ⟨R₀, hR₀, hθ_supp⟩ ↦ ?_
  have hθd : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  rw [← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (abs_nonneg _)
  rw [zero_add]
  set Eθ : ℝ := ∫ x in (-(R₀ + 1))..(R₀ + 1), (deriv θ x) ^ 2
  have hEθ_nonneg : 0 ≤ Eθ := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hEθ_eq : ∀ L : ℝ, R₀ + 1 ≤ L → ∫ x in (-L)..L, (deriv θ x) ^ 2 = Eθ := fun L hL ↦ by
    have hsupp_d : ∀ S : ℝ, R₀ + 1 ≤ S → ∀ x, S ≤ |x| → (deriv θ x) ^ 2 = 0 := fun S hS x hx ↦ by
      have hnhds : θ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
          (by linarith : R₀ < |x|)] with y hy
        exact hθ_supp y hy.le
      have hdx : deriv θ x = 0 := by simpa [deriv_const] using hnhds.deriv_eq
      rw [hdx, zero_pow two_ne_zero]
    have hfull : ∀ S : ℝ, R₀ + 1 ≤ S →
        ∫ x in (-S)..S, (deriv θ x) ^ 2 = ∫ x : ℝ, (deriv θ x) ^ 2 := fun S hS ↦ by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Icc (-S) S
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have hxS : S ≤ |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with hx | hx
          · exact le_trans (by linarith) (neg_le_abs x)
          · exact le_trans (by linarith) (le_abs_self x)
        exact (hsupp_d S hS x hxS).symm
    rw [hfull L hL, ← hfull (R₀ + 1) le_rfl]
  let Kcut : ℝ := 2 * lam * Mq * (2 * C₁ * Real.sqrt Eθ) +
    lam * Mq * (8 * C₂ * Real.sqrt Eθ)
  have hKcut0 : 0 ≤ Kcut := by positivity
  obtain ⟨R, hR_ge1, hR_geR0, hR_small⟩ :
      ∃ R : ℝ, 1 ≤ R ∧ R₀ + 1 ≤ R ∧ Kcut / Real.sqrt R < η / 4 := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((4 * (Kcut + 1) / η) ^ 2)
    refine ⟨max (max (R₀ + 1) 1) ((n : ℝ) + 1),
      (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_left _ _), ?_⟩
    have hn1 : (n : ℝ) + 1 ≤ max (max (R₀ + 1) 1) ((n : ℝ) + 1) := le_max_right _ _
    have hsqrt_gt : 4 * (Kcut + 1) / η < Real.sqrt (max (max (R₀ + 1) 1) ((n : ℝ) + 1)) := by
      have hpos_lhs : 0 ≤ 4 * (Kcut + 1) / η := by positivity
      rw [← Real.sqrt_sq hpos_lhs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_lt_of_le hn (by linarith))
    have hsqrt_pos : 0 < Real.sqrt (max (max (R₀ + 1) 1) ((n : ℝ) + 1)) :=
      lt_of_le_of_lt (by positivity) hsqrt_gt
    rw [div_lt_iff₀ hsqrt_pos]
    have h1 : Kcut < (η / 4) * (4 * (Kcut + 1) / η) := by
      field_simp [hη.ne']; linarith
    exact h1.trans_le (mul_le_mul_of_nonneg_left hsqrt_gt.le (by positivity))
  have hR_pos : 0 < R := by linarith
  set L : ℝ := 2 * R
  have hL_pos : 0 < L := by positivity
  have hL_ge : R₀ + 1 ≤ L := by linarith
  have hEθ_L : ∫ x in (-L)..L, (deriv θ x) ^ 2 = Eθ := hEθ_eq L hL_ge
  have hwq_int : IntervalIntegrable (fun x ↦ w x ^ 2 + q x ^ 2) volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine (integrableOn_const (C := Mw ^ 2 + Mq ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hw_int.aestronglyMeasurable.restrict.pow 2).add (hq_meas.restrict.pow 2)) ?_
    filter_upwards [ae_restrict_of_ae hMw, ae_restrict_of_ae hMq] with x hwx hqx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : w x ^ 2 ≤ Mw ^ 2 :=
      sq_le_sq.2 (by rw [abs_of_nonneg hMw0]; exact hwx)
    have h2 : q x ^ 2 ≤ Mq ^ 2 :=
      sq_le_sq.2 (by rw [abs_of_nonneg hMq0]; exact hqx)
    linarith
  set Iw : ℝ := ∫ x in (-L)..L, (w x ^ 2 + q x ^ 2)
  have hIw_nonneg : 0 ≤ Iw := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
  obtain ⟨ε, hε_pos, hε_le1, hε_small⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      lam * Real.sqrt (2 * ε * Iw) * Real.sqrt (Eθ / (2 * lam)) < η / 4 := by
    set Cε : ℝ := lam ^ 2 * (2 * Iw) * (Eθ / (2 * lam)) + 1
    have hCε : 0 < Cε := by positivity
    refine ⟨min 1 ((η / 5) ^ 2 / Cε), lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
    set ε := min 1 ((η / 5) ^ 2 / Cε)
    have hε_le : ε ≤ (η / 5) ^ 2 / Cε := min_le_right _ _
    have hsq_lt : (lam * Real.sqrt (2 * ε * Iw) * Real.sqrt (Eθ / (2 * lam))) ^ 2 <
        (η / 4) ^ 2 := by
      have h1 : (lam * Real.sqrt (2 * ε * Iw) * Real.sqrt (Eθ / (2 * lam))) ^ 2 =
          lam ^ 2 * (2 * Iw) * (Eθ / (2 * lam)) * ε := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      have h2 : lam ^ 2 * (2 * Iw) * (Eθ / (2 * lam)) * ε ≤ (η / 5) ^ 2 := by
        calc lam ^ 2 * (2 * Iw) * (Eθ / (2 * lam)) * ε
            ≤ Cε * ε := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ Cε * ((η / 5) ^ 2 / Cε) := mul_le_mul_of_nonneg_left hε_le hCε.le
          _ = (η / 5) ^ 2 := by field_simp [hCε.ne']
      nlinarith [sq_nonneg η]
    rw [← Real.sqrt_sq (by positivity :
        0 ≤ lam * Real.sqrt (2 * ε * Iw) * Real.sqrt (Eθ / (2 * lam))),
      ← Real.sqrt_sq (by positivity : 0 ≤ η / 4)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  set a : ℝ → ℝ := fun x ↦ regDiffusivityPoint (w x) (q x) ε
  set A : ℝ := 1 / ε + ε
  have ha_meas : AEStronglyMeasurable a (volume.restrict (Ioc (-L) L)) :=
    ((measurable_regDiffusivityPoint ε).comp_aemeasurable
      (hw_int.aestronglyMeasurable.restrict.prodMk hq_meas.restrict).aemeasurable)
      |>.aestronglyMeasurable
  have ha_lo : ∀ᵐ x ∂volume.restrict (Ioc (-L) L), ε ≤ a x :=
    (ae_restrict_of_ae hmon).mono fun x hx ↦ regDiffusivityPoint_ge hε_pos hx
  have ha_hi : ∀ᵐ x ∂volume.restrict (Ioc (-L) L), a x ≤ A :=
    Eventually.of_forall fun _ ↦ regDiffusivityPoint_le
  set g : ℝ → ℝ := fun x ↦ smoothCutoff R x * w x
  have hg_mem : MemLp g 2 (volume.restrict (Ioc (-L) L)) := by
    have hmeas_g : AEStronglyMeasurable g (volume.restrict (Ioc (-L) L)) :=
      (contDiff_smoothCutoff R).continuous.aestronglyMeasurable.restrict.mul
        hw_int.aestronglyMeasurable.restrict
    refine MemLp.of_bound hmeas_g Mw ?_
    filter_upwards [ae_restrict_of_ae hMw] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (by rw [abs_of_nonneg (smoothCutoff_nonneg R x)]; exact smoothCutoff_le_one R x)).trans hx
  have hgw_sq : IntervalIntegrable (fun x ↦ g x ^ 2) volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (hg_mem.integrable_norm_pow' (p := 2)).congr
      (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  set Ig2 : ℝ := ∫ x in (-L)..L, g x ^ 2
  have hIg2_nonneg : 0 ≤ Ig2 := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hN_lim1 : Tendsto (fun N : ℕ ↦
      Real.sqrt Ig2 * Real.sqrt (∫ x in (-L)..L, (θ x - sineProj L N θ x) ^ 2)) atTop (𝓝 0) := by
    have hθ_mem : MemLp θ 2 (volume.restrict (Ioc (-L) L)) := by
      obtain ⟨Bθ, hBθ⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hθ.continuous.continuousOn (s := Icc (-L) L))
      refine MemLp.of_bound hθ.continuous.aestronglyMeasurable.restrict (max Bθ 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (hBθ x (Ioc_subset_Icc_self hx)).trans (le_max_left _ _)
    have ht := (tendsto_integral_sq_sub_sineProj hL_pos hθ_mem).sqrt.const_mul (Real.sqrt Ig2)
    simpa [Real.sqrt_zero, mul_zero] using ht
  have hN_lim2 : Tendsto (fun N : ℕ ↦
      lam * Real.sqrt A * Real.sqrt (∫ x in (-L)..L, (g x - sineProj L N g x) ^ 2) *
        Real.sqrt (Eθ / (2 * lam))) atTop (𝓝 0) := by
    have ht := (((tendsto_integral_sq_sub_sineProj hL_pos hg_mem).sqrt.const_mul
      (lam * Real.sqrt A)).mul_const (Real.sqrt (Eθ / (2 * lam))))
    simpa [Real.sqrt_zero, mul_zero, zero_mul] using ht
  obtain ⟨N₁, hN₁⟩ :=
    (hN_lim1.eventually (gt_mem_nhds (by positivity : 0 < η / 4))).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ :=
    (hN_lim2.eventually (gt_mem_nhds (by positivity : 0 < η / 4))).exists_forall_of_atTop
  set N : ℕ := max N₁ N₂
  have hterm1 : Real.sqrt Ig2 * Real.sqrt (∫ x in (-L)..L, (θ x - sineProj L N θ x) ^ 2) < η / 4 :=
    hN₁ N (le_max_left _ _)
  have hterm2 : lam * Real.sqrt A * Real.sqrt (∫ x in (-L)..L, (g x - sineProj L N g x) ^ 2) *
      Real.sqrt (Eθ / (2 * lam)) < η / 4 := hN₂ N (le_max_right _ _)
  obtain ⟨φ, hφ_cd, hφ_neg, _hφ_pos, hφ_d_bound, hφ_a_bound, hφ_eq⟩ :=
    exists_elliptic_galerkin_sol hL_pos hlam hε_pos N ha_meas ha_lo ha_hi hθ
      (fun x hx ↦ hθ_supp x (by linarith))
  have hφ_d_E : ∫ x in (-L)..L, (deriv φ x) ^ 2 ≤ Eθ := hφ_d_bound.trans_eq hEθ_L
  have hφ_a_E : ∫ x in (-L)..L, a x * (deriv (deriv φ) x) ^ 2 ≤ Eθ / (2 * lam) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * lam), mul_comm _ (2 * lam)]
    exact hφ_a_bound.trans_eq hEθ_L
  set ψ : ℝ → ℝ := fun x ↦ smoothCutoff R x * φ x
  have hψ_cd : ContDiff ℝ ∞ ψ := (contDiff_smoothCutoff R).mul hφ_cd
  have hψ_supp : ∀ x, L ≤ |x| → ψ x = 0 := fun x hx ↦ by
    change smoothCutoff R x * φ x = 0
    rw [smoothCutoff_eq_zero_of_two_mul_le hR_pos hx, zero_mul]
  have hpde_ψ := hpde ψ hψ_cd ⟨L, hL_pos, hψ_supp⟩
  have hψ_dd : ∀ x, deriv (deriv ψ) x =
      smoothCutoff R x * deriv (deriv φ) x + 2 * deriv (smoothCutoff R) x * deriv φ x +
        deriv (deriv (smoothCutoff R)) x * φ x := fun x ↦ by
    have hχ_cd := contDiff_smoothCutoff R
    have hψ_d1 : deriv ψ = fun y ↦
        deriv (smoothCutoff R) y * φ y + smoothCutoff R y * deriv φ y := funext fun y ↦
      (((hχ_cd.differentiable (by simp) y).hasDerivAt).mul
        ((hφ_cd.differentiable (by simp) y).hasDerivAt)).deriv
    rw [hψ_d1]
    have h1 : HasDerivAt (fun y ↦ deriv (smoothCutoff R) y * φ y)
        (deriv (deriv (smoothCutoff R)) x * φ x + deriv (smoothCutoff R) x * deriv φ x) x :=
      (((contDiff_deriv_of_contDiff_infty hχ_cd).differentiable (by simp) x).hasDerivAt).mul
        ((hφ_cd.differentiable (by simp) x).hasDerivAt)
    have h2 : HasDerivAt (fun y ↦ smoothCutoff R y * deriv φ y)
        (deriv (smoothCutoff R) x * deriv φ x + smoothCutoff R x * deriv (deriv φ) x) x :=
      ((hχ_cd.differentiable (by simp) x).hasDerivAt).mul
        (((contDiff_deriv_of_contDiff_infty hφ_cd).differentiable (by simp) x).hasDerivAt)
    exact (h1.add h2).deriv.trans (by ring)
  have hfull_eq : ∫ x : ℝ, (w x * ψ x - lam * q x * deriv (deriv ψ) x) =
      ∫ x in (-L)..L, (w x * ψ x - lam * q x * deriv (deriv ψ) x) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc (-L) L
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hxL : L < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
        · exact lt_of_lt_of_le (by linarith) (le_abs_self x)
      have hnhds : ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hxL] with y hy
        exact hψ_supp y hy.le
      have hd1 : deriv ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hnhds.deriv] with y hy; simpa [deriv_const] using hy
      have hd2 : deriv (deriv ψ) x = 0 := by simpa [deriv_const] using hd1.deriv_eq
      dsimp only
      rw [hψ_supp x hxL.le, hd2, mul_zero, mul_zero, sub_zero]
  rw [hfull_eq] at hpde_ψ
  have hi_gφ : IntervalIntegrable (fun x ↦ g x * φ x) volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    obtain ⟨Bφ, hBφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ_cd.continuous.continuousOn (s := Icc (-L) L))
    refine (integrableOn_const (C := Mw * max Bφ 0) (hs := measure_Ioc_lt_top.ne)).mono'
      (hg_mem.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_of_ae hMw, ae_restrict_mem measurableSet_Ioc] with x hwx hx
    rw [Real.norm_eq_abs, abs_mul]
    have hg_le : |g x| ≤ Mw :=
      (abs_mul (smoothCutoff R x) (w x)).trans_le (mul_le_of_le_one_left (abs_nonneg _)
        (by rw [abs_of_nonneg (smoothCutoff_nonneg R x)]; exact smoothCutoff_le_one R x)
        |>.trans hwx)
    have hφ_le : |φ x| ≤ Bφ := by
      simpa [Real.norm_eq_abs] using hBφ x (Ioc_subset_Icc_self hx)
    exact mul_le_mul hg_le (hφ_le.trans (le_max_left _ _)) (abs_nonneg _) hMw0
  have hi_qφ'' : IntervalIntegrable (fun x ↦ lam * q x * smoothCutoff R x * deriv (deriv φ) x)
      volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hdd_cont : Continuous (deriv (deriv φ)) :=
      (contDiff_deriv_of_contDiff_infty (contDiff_deriv_of_contDiff_infty hφ_cd)).continuous
    obtain ⟨Bdd, hBdd⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hdd_cont.continuousOn (s := Icc (-L) L))
    refine (integrableOn_const (C := lam * Mq * max Bdd 0)
      (hs := measure_Ioc_lt_top.ne)).mono'
      ((((hq_meas.restrict.const_mul lam).mul
        (contDiff_smoothCutoff R).continuous.aestronglyMeasurable.restrict).mul
        hdd_cont.aestronglyMeasurable.restrict)) ?_
    filter_upwards [ae_restrict_of_ae hMq, ae_restrict_mem measurableSet_Ioc] with x hqx hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hlam,
      abs_of_nonneg (smoothCutoff_nonneg R x)]
    have hdd_le : |deriv (deriv φ) x| ≤ Bdd := by
      simpa [Real.norm_eq_abs] using hBdd x (Ioc_subset_Icc_self hx)
    exact mul_le_mul
      (mul_le_of_le_one_right (by positivity) (smoothCutoff_le_one R x) |>.trans
        (by gcongr))
      (hdd_le.trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hi_qφ' : IntervalIntegrable (fun x ↦ 2 * lam * q x * deriv (smoothCutoff R) x * deriv φ x)
      volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hd_cont : Continuous (deriv φ) := (contDiff_deriv_of_contDiff_infty hφ_cd).continuous
    obtain ⟨Bd, hBd⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hd_cont.continuousOn (s := Icc (-L) L))
    have hχd_cont : Continuous (deriv (smoothCutoff R)) :=
      (contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R)).continuous
    refine (integrableOn_const (C := 2 * lam * Mq * (C₁ / R) * max Bd 0)
      (hs := measure_Ioc_lt_top.ne)).mono'
      ((((hq_meas.restrict.const_mul (2 * lam)).mul
        hχd_cont.aestronglyMeasurable.restrict).mul hd_cont.aestronglyMeasurable.restrict)) ?_
    filter_upwards [ae_restrict_of_ae hMq, ae_restrict_mem measurableSet_Ioc] with x hqx hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * lam)]
    have hd_le : |deriv φ x| ≤ Bd := by
      simpa [Real.norm_eq_abs] using hBd x (Ioc_subset_Icc_self hx)
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hqx (by positivity))
      ((hχ_deriv R hR_pos).1 x) (abs_nonneg _) (by positivity))
      (hd_le.trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hi_qφ : IntervalIntegrable
      (fun x ↦ lam * q x * deriv (deriv (smoothCutoff R)) x * φ x) volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    obtain ⟨Bφ, hBφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ_cd.continuous.continuousOn (s := Icc (-L) L))
    have hχdd_cont : Continuous (deriv (deriv (smoothCutoff R))) :=
      (contDiff_deriv_of_contDiff_infty
        (contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R))).continuous
    refine (integrableOn_const (C := lam * Mq * (C₂ / R ^ 2) * max Bφ 0)
      (hs := measure_Ioc_lt_top.ne)).mono'
      ((((hq_meas.restrict.const_mul lam).mul
        hχdd_cont.aestronglyMeasurable.restrict).mul
        hφ_cd.continuous.aestronglyMeasurable.restrict)) ?_
    filter_upwards [ae_restrict_of_ae hMq, ae_restrict_mem measurableSet_Ioc] with x hqx hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hlam]
    have hφ_le : |φ x| ≤ Bφ := by
      simpa [Real.norm_eq_abs] using hBφ x (Ioc_subset_Icc_self hx)
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hqx hlam.le)
      ((hχ_deriv R hR_pos).2 x) (abs_nonneg _) (by positivity))
      (hφ_le.trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hpde_split : ∫ x in (-L)..L, g x * φ x =
      (∫ x in (-L)..L, lam * q x * smoothCutoff R x * deriv (deriv φ) x) +
        (∫ x in (-L)..L, 2 * lam * q x * deriv (smoothCutoff R) x * deriv φ x) +
        (∫ x in (-L)..L, lam * q x * deriv (deriv (smoothCutoff R)) x * φ x) := by
    have hfn : (fun x ↦ w x * ψ x - lam * q x * deriv (deriv ψ) x) =
        fun x ↦ g x * φ x - lam * q x * smoothCutoff R x * deriv (deriv φ) x -
          2 * lam * q x * deriv (smoothCutoff R) x * deriv φ x -
          lam * q x * deriv (deriv (smoothCutoff R)) x * φ x := by
      ext x; simp only [g, ψ, hψ_dd]; ring
    rw [hfn, intervalIntegral.integral_sub
        ((hi_gφ.sub hi_qφ'').sub hi_qφ') hi_qφ,
      intervalIntegral.integral_sub (hi_gφ.sub hi_qφ'') hi_qφ',
      intervalIntegral.integral_sub hi_gφ hi_qφ''] at hpde_ψ
    linarith
  have hθ_full : ∫ x : ℝ, w x * θ x = ∫ x in (-L)..L, g x * θ x := by
    have hpt : ∀ x, g x * θ x = w x * θ x := fun x ↦ by
      by_cases hx : |x| ≤ R
      · simp only [g, smoothCutoff_eq_one_of_abs_le hR_pos hx, one_mul]
      · have hθ0 : θ x = 0 := hθ_supp x (by linarith [lt_of_not_ge hx])
        simp [g, hθ0]
    simp_rw [hpt]
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc (-L) L
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hxL : L < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
        · exact lt_of_lt_of_le (by linarith) (le_abs_self x)
      dsimp only; rw [hθ_supp x (by linarith), mul_zero]
  have hi_gθ : IntervalIntegrable (fun x ↦ g x * θ x) volume (-L) L := by
    have hgi : IntervalIntegrable g volume (-L) L := by
      have : IsFiniteMeasure (volume.restrict (Ioc (-L) L)) :=
        isFiniteMeasure_restrict.2 (by simp)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
        (hg_mem.integrable one_le_two)
    exact hgi.mul_continuousOn hθ.continuous.continuousOn
  have hi_gPθ : IntervalIntegrable (fun x ↦ g x * sineProj L N θ x) volume (-L) L := by
    have hgi : IntervalIntegrable g volume (-L) L := by
      have : IsFiniteMeasure (volume.restrict (Ioc (-L) L)) :=
        isFiniteMeasure_restrict.2 (by simp)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
        (hg_mem.integrable one_le_two)
    exact hgi.mul_continuousOn (contDiff_sineProj L N θ).continuous.continuousOn
  have hi_Pg_a : IntervalIntegrable (fun x ↦ sineProj L N g x * (a x * deriv (deriv φ) x))
      volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hdd_cont : Continuous (deriv (deriv φ)) :=
      (contDiff_deriv_of_contDiff_infty (contDiff_deriv_of_contDiff_infty hφ_cd)).continuous
    have hP_cont : Continuous (sineProj L N g) := (contDiff_sineProj L N g).continuous
    obtain ⟨Bdd, hBdd⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hdd_cont.continuousOn (s := Icc (-L) L))
    obtain ⟨BP, hBP⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hP_cont.continuousOn (s := Icc (-L) L))
    refine (integrableOn_const (C := max BP 0 * (A * max Bdd 0))
      (hs := measure_Ioc_lt_top.ne)).mono'
      (hP_cont.aestronglyMeasurable.restrict.mul
        (ha_meas.mul hdd_cont.aestronglyMeasurable.restrict)) ?_
    filter_upwards [ha_lo, ha_hi, ae_restrict_mem measurableSet_Ioc] with x hlo hhi hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_trans hε_pos.le hlo)]
    have hP_le : |sineProj L N g x| ≤ BP := by
      simpa [Real.norm_eq_abs] using hBP x (Ioc_subset_Icc_self hx)
    have hdd_le : |deriv (deriv φ) x| ≤ Bdd := by
      simpa [Real.norm_eq_abs] using hBdd x (Ioc_subset_Icc_self hx)
    exact mul_le_mul (hP_le.trans (le_max_left _ _))
      (mul_le_mul hhi (hdd_le.trans (le_max_left _ _)) (abs_nonneg _) (by positivity))
      (mul_nonneg (le_trans hε_pos.le hlo) (abs_nonneg _)) (le_max_right _ _)
  have hi_g_a : IntervalIntegrable (fun x ↦ g x * (a x * deriv (deriv φ) x)) volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hdd_cont : Continuous (deriv (deriv φ)) :=
      (contDiff_deriv_of_contDiff_infty (contDiff_deriv_of_contDiff_infty hφ_cd)).continuous
    obtain ⟨Bdd, hBdd⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hdd_cont.continuousOn (s := Icc (-L) L))
    refine (integrableOn_const (C := Mw * (A * max Bdd 0))
      (hs := measure_Ioc_lt_top.ne)).mono'
      (hg_mem.aestronglyMeasurable.mul (ha_meas.mul hdd_cont.aestronglyMeasurable.restrict)) ?_
    filter_upwards [ae_restrict_of_ae hMw, ha_lo, ha_hi, ae_restrict_mem measurableSet_Ioc]
      with x hwx hlo hhi hx
    have hg_le : |g x| ≤ Mw :=
      (abs_mul (smoothCutoff R x) (w x)).trans_le (mul_le_of_le_one_left (abs_nonneg _)
        (by rw [abs_of_nonneg (smoothCutoff_nonneg R x)]; exact smoothCutoff_le_one R x)
        |>.trans hwx)
    have hdd_le : |deriv (deriv φ) x| ≤ Bdd := by
      simpa [Real.norm_eq_abs] using hBdd x (Ioc_subset_Icc_self hx)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul hg_le ?_ (abs_nonneg _) hMw0
    rw [abs_mul, abs_of_nonneg (le_trans hε_pos.le hlo)]
    exact mul_le_mul hhi (hdd_le.trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hgal := hφ_eq g hg_mem
  have hE_decomp : ∫ x : ℝ, w x * θ x =
      (∫ x in (-L)..L, g x * (θ x - sineProj L N θ x)) +
        lam * (∫ x in (-L)..L, (g x - sineProj L N g x) * (a x * deriv (deriv φ) x)) +
        lam * (∫ x in (-L)..L, (smoothCutoff R x * (q x - a x * w x)) * deriv (deriv φ) x) +
        (∫ x in (-L)..L, 2 * lam * q x * deriv (smoothCutoff R) x * deriv φ x) +
        (∫ x in (-L)..L, lam * q x * deriv (deriv (smoothCutoff R)) x * φ x) := by
    have h1 : (∫ x in (-L)..L, g x * (θ x - sineProj L N θ x)) =
        (∫ x in (-L)..L, g x * θ x) - (∫ x in (-L)..L, g x * sineProj L N θ x) := by
      simp_rw [mul_sub]; exact intervalIntegral.integral_sub hi_gθ hi_gPθ
    have h2 : (∫ x in (-L)..L, (g x - sineProj L N g x) * (a x * deriv (deriv φ) x)) =
        (∫ x in (-L)..L, g x * (a x * deriv (deriv φ) x)) -
          (∫ x in (-L)..L, sineProj L N g x * (a x * deriv (deriv φ) x)) := by
      simp_rw [sub_mul]; exact intervalIntegral.integral_sub hi_g_a hi_Pg_a
    have h3 : lam * (∫ x in (-L)..L, (smoothCutoff R x * (q x - a x * w x)) * deriv (deriv φ) x) =
        (∫ x in (-L)..L, lam * q x * smoothCutoff R x * deriv (deriv φ) x) -
          lam * (∫ x in (-L)..L, g x * (a x * deriv (deriv φ) x)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hi_qφ'' (hi_g_a.const_mul lam)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [g]; ring
    rw [hθ_full, h1, h2, h3]
    linarith [hpde_split, hgal]
  have hB1 : |∫ x in (-L)..L, g x * (θ x - sineProj L N θ x)| < η / 4 := by
    have hθ_sub_sq : IntervalIntegrable (fun x ↦ (θ x - sineProj L N θ x) ^ 2) volume (-L) L :=
      ((hθ.continuous.sub (contDiff_sineProj L N θ).continuous).pow 2).intervalIntegrable (-L) L
    have hprod : IntervalIntegrable (fun x ↦ g x * (θ x - sineProj L N θ x)) volume (-L) L := by
      simp_rw [mul_sub]; exact hi_gθ.sub hi_gPθ
    exact (abs_intervalIntegral_mul_le_sqrt (by linarith) hgw_sq hθ_sub_sq hprod).trans_lt hterm1
  have hB2 : |lam * ∫ x in (-L)..L, (g x - sineProj L N g x) * (a x * deriv (deriv φ) x)| <
      η / 4 := by
    rw [abs_mul, abs_of_pos hlam]
    have hdd_cont : Continuous (deriv (deriv φ)) :=
      (contDiff_deriv_of_contDiff_infty (contDiff_deriv_of_contDiff_infty hφ_cd)).continuous
    have hf_sq : IntervalIntegrable (fun x ↦ (Real.sqrt A * (g x - sineProj L N g x)) ^ 2)
        volume (-L) L := by
      have hgP_sq : IntervalIntegrable (fun x ↦ (g x - sineProj L N g x) ^ 2) volume (-L) L := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        have hgP_mem : MemLp (fun x ↦ g x - sineProj L N g x) 2 (volume.restrict (Ioc (-L) L)) := by
          obtain ⟨BP, hBP⟩ := isCompact_Icc.exists_bound_of_continuousOn
            ((contDiff_sineProj L N g).continuous.continuousOn (s := Icc (-L) L))
          refine hg_mem.sub (MemLp.of_bound
            (contDiff_sineProj L N g).continuous.aestronglyMeasurable.restrict (max BP 0) ?_)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact (hBP x (Ioc_subset_Icc_self hx)).trans (le_max_left _ _)
        exact (hgP_mem.integrable_norm_pow' (p := 2)).congr
          (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
      simpa [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ A)] using hgP_sq.const_mul A
    have hgv_sq : IntervalIntegrable (fun x ↦ (Real.sqrt (a x) * deriv (deriv φ) x) ^ 2)
        volume (-L) L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      obtain ⟨Bdd, hBdd⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hdd_cont.continuousOn (s := Icc (-L) L))
      refine (integrableOn_const (C := A * max Bdd 0 ^ 2)
        (hs := measure_Ioc_lt_top.ne)).mono'
        (((Real.continuous_sqrt.comp_aestronglyMeasurable ha_meas).mul
          hdd_cont.aestronglyMeasurable.restrict).pow 2) ?_
      filter_upwards [ha_lo, ha_hi, ae_restrict_mem measurableSet_Ioc] with x hlo hhi hx
      rw [Real.norm_eq_abs, mul_pow, Real.sq_sqrt (le_trans hε_pos.le hlo),
        abs_of_nonneg (mul_nonneg (le_trans hε_pos.le hlo) (sq_nonneg _))]
      have hdd_le : |deriv (deriv φ) x| ≤ Bdd := by
        simpa [Real.norm_eq_abs] using hBdd x (Ioc_subset_Icc_self hx)
      have hb : (deriv (deriv φ) x) ^ 2 ≤ max Bdd 0 ^ 2 :=
        sq_le_sq.2 (by
          rw [abs_of_nonneg (le_max_right Bdd 0)]
          exact hdd_le.trans (le_max_left Bdd 0))
      exact mul_le_mul hhi hb (sq_nonneg _) (by positivity)
    have hfg_int : IntervalIntegrable
        (fun x ↦ (Real.sqrt A * (g x - sineProj L N g x)) *
          (Real.sqrt (a x) * deriv (deriv φ) x)) volume (-L) L := by
      have heq : (fun x ↦ (Real.sqrt A * (g x - sineProj L N g x)) *
            (Real.sqrt (a x) * deriv (deriv φ) x)) =
          fun x ↦ Real.sqrt A * ((g x - sineProj L N g x) *
            (Real.sqrt (a x) * deriv (deriv φ) x)) := funext fun _ ↦ by ring
      rw [heq]
      refine IntervalIntegrable.const_mul ?_ _
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have hgP_mem : MemLp (fun x ↦ g x - sineProj L N g x) 2 (volume.restrict (Ioc (-L) L)) := by
        obtain ⟨BP, hBP⟩ := isCompact_Icc.exists_bound_of_continuousOn
          ((contDiff_sineProj L N g).continuous.continuousOn (s := Icc (-L) L))
        refine hg_mem.sub (MemLp.of_bound
          (contDiff_sineProj L N g).continuous.aestronglyMeasurable.restrict (max BP 0) ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact (hBP x (Ioc_subset_Icc_self hx)).trans (le_max_left _ _)
      have h1 : MemLp (fun x ↦ Real.sqrt (a x) * deriv (deriv φ) x) 2
          (volume.restrict (Ioc (-L) L)) := by
        obtain ⟨Bdd, hBdd⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hdd_cont.continuousOn (s := Icc (-L) L))
        refine MemLp.of_bound
          ((Real.continuous_sqrt.comp_aestronglyMeasurable ha_meas).mul
            hdd_cont.aestronglyMeasurable.restrict)
          (Real.sqrt A * max Bdd 0) ?_
        filter_upwards [ha_lo, ha_hi, ae_restrict_mem measurableSet_Ioc] with x hlo hhi hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hdd_le : |deriv (deriv φ) x| ≤ Bdd := by
          simpa [Real.norm_eq_abs] using hBdd x (Ioc_subset_Icc_self hx)
        exact mul_le_mul (Real.sqrt_le_sqrt hhi)
          (hdd_le.trans (le_max_left _ _)) (abs_nonneg _) (Real.sqrt_nonneg _)
      exact hgP_mem.integrable_mul h1
    have h_ae_le : |∫ x in (-L)..L, (g x - sineProj L N g x) * (a x * deriv (deriv φ) x)| ≤
        ∫ x in (-L)..L, |(g x - sineProj L N g x) * (a x * deriv (deriv φ) x)| :=
      intervalIntegral.abs_integral_le_integral_abs (by linarith)
    have hpt_le : ∫ x in (-L)..L, |(g x - sineProj L N g x) * (a x * deriv (deriv φ) x)| ≤
        ∫ x in (-L)..L,
          |Real.sqrt A * (g x - sineProj L N g x)| * |Real.sqrt (a x) * deriv (deriv φ) x| := by
      have hi_diff : IntervalIntegrable
          (fun x ↦ |(g x - sineProj L N g x) * (a x * deriv (deriv φ) x)|) volume (-L) L := by
        simpa only [sub_mul] using (hi_g_a.sub hi_Pg_a).abs
      refine intervalIntegral.integral_mono_ae_restrict (by linarith) hi_diff ?_ ?_
      · exact hfg_int.abs.congr_ae (Eventually.of_forall fun x ↦ abs_mul _ _)
      · filter_upwards [ae_restrict_of_ae hmon] with x hx
        have hax : 0 ≤ a x := le_trans hε_pos.le (regDiffusivityPoint_ge hε_pos hx)
        have hsq : Real.sqrt (a x) ≤ Real.sqrt A :=
          Real.sqrt_le_sqrt regDiffusivityPoint_le
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hax,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        calc |g x - sineProj L N g x| * (a x * |deriv (deriv φ) x|)
            = |g x - sineProj L N g x| *
                (Real.sqrt (a x) * (Real.sqrt (a x) * |deriv (deriv φ) x|)) := by
              rw [← mul_assoc (Real.sqrt (a x)), Real.mul_self_sqrt hax]
          _ ≤ |g x - sineProj L N g x| *
                (Real.sqrt A * (Real.sqrt (a x) * |deriv (deriv φ) x|)) := by
              gcongr
          _ = Real.sqrt A * |g x - sineProj L N g x| * (Real.sqrt (a x) * |deriv (deriv φ) x|) := by
              ring
    have hcs := abs_intervalIntegral_mul_le_sqrt (by linarith : -L ≤ L)
      (f := fun x ↦ |Real.sqrt A * (g x - sineProj L N g x)|)
      (g := fun x ↦ |Real.sqrt (a x) * deriv (deriv φ) x|)
      (hf_sq.congr_ae (Eventually.of_forall fun x ↦ by simp only [sq_abs]))
      (hgv_sq.congr_ae (Eventually.of_forall fun x ↦ by simp only [sq_abs]))
      (hfg_int.abs.congr_ae (Eventually.of_forall fun x ↦ abs_mul _ _))
    have h1_eq : ∫ x in (-L)..L, |Real.sqrt A * (g x - sineProj L N g x)| ^ 2 =
        A * ∫ x in (-L)..L, (g x - sineProj L N g x) ^ 2 := by
      simp_rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ A),
        intervalIntegral.integral_const_mul]
    have h2_eq : ∫ x in (-L)..L, |Real.sqrt (a x) * deriv (deriv φ) x| ^ 2 =
        ∫ x in (-L)..L, a x * deriv (deriv φ) x ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hmon] with x hx _
      rw [sq_abs, mul_pow, Real.sq_sqrt (le_trans hε_pos.le (regDiffusivityPoint_ge hε_pos hx))]
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity),
      h1_eq, h2_eq, Real.sqrt_mul (by positivity)] at hcs
    calc lam * |∫ x in (-L)..L, (g x - sineProj L N g x) * (a x * deriv (deriv φ) x)|
        ≤ lam * (Real.sqrt A * Real.sqrt (∫ x in (-L)..L, (g x - sineProj L N g x) ^ 2) *
            Real.sqrt (∫ x in (-L)..L, a x * deriv (deriv φ) x ^ 2)) := by
          exact mul_le_mul_of_nonneg_left (h_ae_le.trans (hpt_le.trans hcs)) hlam.le
      _ ≤ lam * Real.sqrt A * Real.sqrt (∫ x in (-L)..L, (g x - sineProj L N g x) ^ 2) *
            Real.sqrt (Eθ / (2 * lam)) := by
          have hsqE := Real.sqrt_le_sqrt hφ_a_E
          have hstep :
              lam * (Real.sqrt A * Real.sqrt (∫ x in (-L)..L, (g x - sineProj L N g x) ^ 2) *
                Real.sqrt (∫ x in (-L)..L, a x * deriv (deriv φ) x ^ 2)) ≤
              lam * (Real.sqrt A * Real.sqrt (∫ x in (-L)..L, (g x - sineProj L N g x) ^ 2) *
                Real.sqrt (Eθ / (2 * lam))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsqE (by positivity)) hlam.le
          linarith [show
              lam * (Real.sqrt A * Real.sqrt (∫ x in (-L)..L, (g x - sineProj L N g x) ^ 2) *
                Real.sqrt (Eθ / (2 * lam))) =
              lam * Real.sqrt A * Real.sqrt (∫ x in (-L)..L, (g x - sineProj L N g x) ^ 2) *
                Real.sqrt (Eθ / (2 * lam)) by ring]
      _ < η / 4 := hterm2
  have hB3 : |lam * ∫ x in (-L)..L, (smoothCutoff R x * (q x - a x * w x)) * deriv (deriv φ) x| <
      η / 4 := by
    rw [abs_mul, abs_of_pos hlam]
    have hdd_cont : Continuous (deriv (deriv φ)) :=
      (contDiff_deriv_of_contDiff_infty (contDiff_deriv_of_contDiff_infty hφ_cd)).continuous
    have hu_sq : IntervalIntegrable
        (fun x ↦ (smoothCutoff R x * (q x - a x * w x) / Real.sqrt (a x)) ^ 2) volume (-L) L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      refine (integrableOn_const (C := (Mq + A * Mw) ^ 2 / ε)
        (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
      · exact (((((contDiff_smoothCutoff R).continuous.aestronglyMeasurable.restrict.mul
          (hq_meas.restrict.sub
            (ha_meas.mul hw_int.aestronglyMeasurable.restrict))).aemeasurable).div
          (Real.continuous_sqrt.comp_aestronglyMeasurable ha_meas).aemeasurable
          ).aestronglyMeasurable).pow 2
      · filter_upwards [ae_restrict_of_ae hMw, ae_restrict_of_ae hMq, ha_lo, ha_hi]
          with x hwx hqx hlo hhi
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow,
          Real.sq_sqrt (le_trans hε_pos.le hlo)]
        refine div_le_div₀ (sq_nonneg _) ?_ hε_pos hlo
        have h1 : |smoothCutoff R x * (q x - a x * w x)| ≤ Mq + A * Mw := by
          rw [abs_mul, abs_of_nonneg (smoothCutoff_nonneg R x)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (smoothCutoff_le_one R x)).trans
            ((abs_sub _ _).trans (add_le_add hqx (by
              rw [abs_mul, abs_of_nonneg (le_trans hε_pos.le hlo)]
              exact mul_le_mul hhi hwx (abs_nonneg _) (by positivity))))
        exact sq_le_sq.2 (by rwa [abs_of_nonneg (by positivity : 0 ≤ Mq + A * Mw)])
    have hv_sq : IntervalIntegrable (fun x ↦ (Real.sqrt (a x) * deriv (deriv φ) x) ^ 2)
        volume (-L) L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      obtain ⟨Bdd, hBdd⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hdd_cont.continuousOn (s := Icc (-L) L))
      refine (integrableOn_const (C := A * max Bdd 0 ^ 2)
        (hs := measure_Ioc_lt_top.ne)).mono'
        (((Real.continuous_sqrt.comp_aestronglyMeasurable ha_meas).mul
          hdd_cont.aestronglyMeasurable.restrict).pow 2) ?_
      filter_upwards [ha_lo, ha_hi, ae_restrict_mem measurableSet_Ioc] with x hlo hhi hx
      rw [Real.norm_eq_abs, mul_pow, Real.sq_sqrt (le_trans hε_pos.le hlo),
        abs_of_nonneg (mul_nonneg (le_trans hε_pos.le hlo) (sq_nonneg _))]
      have hdd_le : |deriv (deriv φ) x| ≤ Bdd := by
        simpa [Real.norm_eq_abs] using hBdd x (Ioc_subset_Icc_self hx)
      have hb : deriv (deriv φ) x ^ 2 ≤ max Bdd 0 ^ 2 :=
        sq_le_sq.2 (by
          rw [abs_of_nonneg (le_max_right Bdd 0)]
          exact hdd_le.trans (le_max_left Bdd 0))
      exact mul_le_mul hhi hb (sq_nonneg _) (by positivity)
    have huv : IntervalIntegrable
        (fun x ↦ (smoothCutoff R x * (q x - a x * w x) / Real.sqrt (a x)) *
          (Real.sqrt (a x) * deriv (deriv φ) x)) volume (-L) L := by
      have h_eq : (fun x ↦ (smoothCutoff R x * (q x - a x * w x) / Real.sqrt (a x)) *
            (Real.sqrt (a x) * deriv (deriv φ) x)) =ᶠ[ae (volume.restrict (Ioc (-L) L))]
          fun x ↦ smoothCutoff R x * (q x - a x * w x) * deriv (deriv φ) x := by
        filter_upwards [ha_lo] with x hlo
        have hsq : Real.sqrt (a x) ≠ 0 := (Real.sqrt_pos.2 (lt_of_lt_of_le hε_pos hlo)).ne'
        field_simp [hsq]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have hint_rhs : IntegrableOn
          (fun x ↦ smoothCutoff R x * (q x - a x * w x) * deriv (deriv φ) x) (Ioc (-L) L) := by
        have h1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1
          (hi_qφ''.const_mul (1 / lam)))
        have h2 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hi_g_a)
        refine (h1.sub h2).congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
        simp only [g, Pi.sub_apply]; field_simp [hlam.ne']
      exact hint_rhs.congr h_eq.symm
    have heq_int : ∫ x in (-L)..L, (smoothCutoff R x * (q x - a x * w x)) * deriv (deriv φ) x =
        ∫ x in (-L)..L, (smoothCutoff R x * (q x - a x * w x) / Real.sqrt (a x)) *
          (Real.sqrt (a x) * deriv (deriv φ) x) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hmon] with x hx _
      have hsq : Real.sqrt (a x) ≠ 0 :=
        (Real.sqrt_pos.2 (lt_of_lt_of_le hε_pos (regDiffusivityPoint_ge hε_pos hx))).ne'
      field_simp [hsq]
    have hu_le : ∫ x in (-L)..L, (smoothCutoff R x * (q x - a x * w x) / Real.sqrt (a x)) ^ 2 ≤
        2 * ε * Iw := by
      rw [show 2 * ε * Iw = ∫ x in (-L)..L, 2 * ε * (w x ^ 2 + q x ^ 2) from
        (intervalIntegral.integral_const_mul (2 * ε) _).symm]
      refine intervalIntegral.integral_mono_ae_restrict (by linarith) hu_sq (hwq_int.const_mul _) ?_
      filter_upwards [ae_restrict_of_ae hmon, ae_restrict_of_ae hzero] with x hmx hzx
      have hax : 0 ≤ a x := le_trans hε_pos.le (regDiffusivityPoint_ge hε_pos hmx)
      rw [div_pow, Real.sq_sqrt hax, mul_pow]
      have hχ1 : smoothCutoff R x ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (smoothCutoff_nonneg R x)]
        exact smoothCutoff_le_one R x
      have hnum_le : smoothCutoff R x ^ 2 * (q x - a x * w x) ^ 2 ≤ (q x - a x * w x) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hχ1
      calc smoothCutoff R x ^ 2 * (q x - a x * w x) ^ 2 / a x
          ≤ (q x - a x * w x) ^ 2 / a x := div_le_div_of_nonneg_right hnum_le hax
        _ ≤ 2 * ε * (w x ^ 2 + q x ^ 2) :=
            sq_sub_mul_div_regDiffusivityPoint_le hε_pos hε_le1 hmx hzx
    have hv_le : ∫ x in (-L)..L, (Real.sqrt (a x) * deriv (deriv φ) x) ^ 2 ≤ Eθ / (2 * lam) := by
      refine le_trans ?_ hφ_a_E
      refine le_of_eq (intervalIntegral.integral_congr_ae ?_)
      filter_upwards [hmon] with x hx _
      rw [mul_pow, Real.sq_sqrt (le_trans hε_pos.le (regDiffusivityPoint_ge hε_pos hx))]
    rw [heq_int]
    have hcs := abs_intervalIntegral_mul_le_sqrt (by linarith : -L ≤ L) hu_sq hv_sq huv
    calc lam * |∫ x in (-L)..L, (smoothCutoff R x * (q x - a x * w x) / Real.sqrt (a x)) *
            (Real.sqrt (a x) * deriv (deriv φ) x)|
        ≤ lam * (Real.sqrt (∫ x in (-L)..L,
              (smoothCutoff R x * (q x - a x * w x) / Real.sqrt (a x)) ^ 2) *
            Real.sqrt (∫ x in (-L)..L, (Real.sqrt (a x) * deriv (deriv φ) x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hlam.le
      _ ≤ lam * (Real.sqrt (2 * ε * Iw) * Real.sqrt (Eθ / (2 * lam))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.sqrt_le_sqrt hu_le) (Real.sqrt_le_sqrt hv_le)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hlam.le
      _ = lam * Real.sqrt (2 * ε * Iw) * Real.sqrt (Eθ / (2 * lam)) := by ring
      _ < η / 4 := hε_small
  have hcut_lt : |∫ x in (-L)..L, 2 * lam * q x * deriv (smoothCutoff R) x * deriv φ x| +
      |∫ x in (-L)..L, lam * q x * deriv (deriv (smoothCutoff R)) x * φ x| < η / 4 :=
    (elliptic_cutoff_terms_le hlam hMq0 hC₁ hC₂ hR_pos (hχ_deriv R hR_pos)
      hq_meas hMq hφ_cd hφ_neg hφ_d_E).trans_lt hR_small
  have h_tot : |∫ x : ℝ, w x * θ x| < η := calc
    |∫ x : ℝ, w x * θ x|
        = |((∫ x in (-L)..L, g x * (θ x - sineProj L N θ x)) +
              lam * (∫ x in (-L)..L, (g x - sineProj L N g x) * (a x * deriv (deriv φ) x)) +
              lam * (∫ x in (-L)..L, (smoothCutoff R x * (q x - a x * w x)) * deriv (deriv φ) x)) +
            ((∫ x in (-L)..L, 2 * lam * q x * deriv (smoothCutoff R) x * deriv φ x) +
              (∫ x in (-L)..L, lam * q x * deriv (deriv (smoothCutoff R)) x * φ x))| := by
            rw [hE_decomp]; congr 1; ring
    _ ≤ |∫ x in (-L)..L, g x * (θ x - sineProj L N θ x)| +
          |lam * ∫ x in (-L)..L, (g x - sineProj L N g x) * (a x * deriv (deriv φ) x)| +
          |lam * ∫ x in (-L)..L, (smoothCutoff R x * (q x - a x * w x)) * deriv (deriv φ) x| +
          (|∫ x in (-L)..L, 2 * lam * q x * deriv (smoothCutoff R) x * deriv φ x| +
            |∫ x in (-L)..L, lam * q x * deriv (deriv (smoothCutoff R)) x * φ x|) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ (abs_add_le _ _))
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < η / 4 + η / 4 + η / 4 + η / 4 :=
          add_lt_add (add_lt_add (add_lt_add hB1 hB2) hB3) hcut_lt
    _ = η := by ring
  exact h_tot.le

end EllipticUniqueness

end PorousMedium
