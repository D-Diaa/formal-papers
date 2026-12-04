module

public import PaperLib.Probability.SingularSPDE.DistributionalReconstruction

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Distribution.Regularization
import TauCeti.Analysis.Distribution.TestFunction.Convergence

/-!
# Anisotropic Vanishing-Moment Mollifiers and Taylor Remainder Bounds

This module provides the analytic mollifier toolkit for the Caravenna–Zambotti proof of Hairer's
negative-regularity distributional reconstruction theorem:

1. Dyadic scales `dyadScale` and a compactly supported smooth product mollifier `ρ ∈ 𝓓(ℝ^d, ℝ)`
   with unit integral and vanishing moments up to order `M` via a 1D Vandermonde linear combination.
2. Test-function convolution `convTest`, Young's inequality, LF-topology convergence of
   anisotropically rescaled mollifications, and the symmetric-square telescoping identity.
3. Vanishing-moment Taylor remainder bounds for `(ρ_{n+1} - ρ_n) ⋆ ψ`.
-/

open Finset MeasureTheory TopologicalSpace Filter ContinuousLinearMap
open PaperLib.ProbabilityTheory
open scoped Distributions Topology Convolution ContDiff Pointwise

namespace ProbabilityTheory

/-! ### Section 1: Dyadic scales and anisotropic vanishing-moment mollifier -/

section VanishingMomentMollifier

/-- Dyadic scale $2^{-n}$ for $n \in \mathbb{N}$. -/
public noncomputable def dyadScale (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℤ))

public lemma dyadScale_pos (n : ℕ) : 0 < dyadScale n :=
  zpow_pos two_pos _

public lemma dyadScale_le_one (n : ℕ) : dyadScale n ≤ 1 := by
  rw [dyadScale, zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

@[simp] public lemma dyadScale_zero : dyadScale 0 = 1 := by
  simp [dyadScale]

public lemma dyadScale_succ (n : ℕ) : dyadScale (n + 1) = (2 : ℝ)⁻¹ * dyadScale n := by
  rw [dyadScale, dyadScale, Nat.cast_add, Nat.cast_one, neg_add,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, mul_comm]

public lemma dyadScale_add (m k : ℕ) : dyadScale (m + k) = dyadScale m * dyadScale k := by
  rw [dyadScale, dyadScale, dyadScale, Nat.cast_add, neg_add,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

public lemma dyadScale_antitone {m n : ℕ} (h : m ≤ n) : dyadScale n ≤ dyadScale m := by
  rw [dyadScale, dyadScale, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos two_pos m) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)

public lemma dyadScale_rpow (n : ℕ) (a : ℝ) :
    dyadScale n ^ a = ((2 : ℝ) ^ (-a)) ^ n := by
  rw [dyadScale, ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le,
    ← Real.rpow_natCast ((2 : ℝ) ^ (-a)) n, ← Real.rpow_mul two_pos.le]
  congr 1; push_cast; ring

public lemma exists_dyadScale_bracket {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ n₀ : ℕ, dyadScale (n₀ + 1) < lam ∧ lam ≤ dyadScale n₀ := by
  classical
  have hex : ∃ k : ℕ, dyadScale k < lam := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hlam (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨k, ?_⟩
    simpa [dyadScale, zpow_neg, zpow_natCast, inv_pow] using hk
  let k₁ : ℕ := Nat.find hex
  have hk₁_lt : dyadScale k₁ < lam := Nat.find_spec hex
  have hk₁_pos : 0 < k₁ := by
    by_contra h0
    have hkeq : k₁ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hkeq, dyadScale_zero] at hk₁_lt
    linarith
  refine ⟨k₁ - 1, ?_, ?_⟩
  · rwa [Nat.sub_add_cancel hk₁_pos]
  · exact not_lt.mp (Nat.find_min hex (Nat.sub_lt hk₁_pos Nat.zero_lt_one))

private lemma contDiff_finset_prod' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (1 : ℝ))
  | insert a t hat ih =>
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (f a) := hf a (mem_insert_self a t)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∏ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    simpa [Finset.prod_insert hat] using h1.mul h2

private lemma exists_1d_vanishing_moment_bump (M : ℕ) :
    ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ tsupport η ⊆ Metric.closedBall (0 : ℝ) 1 ∧
      (∫ t : ℝ, η t = 1) ∧ ∀ m : ℕ, 1 ≤ m → m ≤ M → ∫ t : ℝ, t ^ m * η t = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let g : ℝ → ℝ := b.normed volume
  have hg_diff : ContDiff ℝ (⊤ : ℕ∞) g := b.contDiff_normed
  have hg_tsupp : tsupport g ⊆ Metric.closedBall (0 : ℝ) 1 := by
    rw [b.tsupport_normed_eq]
  have hg_int : ∫ t : ℝ, g t = 1 := b.integral_normed
  let v : Fin (M + 1) → ℝ := fun j ↦ (2 : ℝ) ^ (-(j : ℤ))
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hpow : (2 : ℝ) ^ (i : ℕ) = (2 : ℝ) ^ (j : ℕ) := by
      have hinv : ((2 : ℝ) ^ (i : ℕ))⁻¹ = ((2 : ℝ) ^ (j : ℕ))⁻¹ := by
        simpa [v, zpow_neg, zpow_natCast] using hij
      exact inv_injective hinv
    have hnat : (i : ℕ) = (j : ℕ) :=
      (StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2))) hpow
    exact Fin.ext hnat
  let A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := (Matrix.vandermonde v).transpose
  have hdet_ne : A.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  let c : Fin (M + 1) → ℝ := A⁻¹.mulVec (Pi.single 0 (1 : ℝ))
  have hc_sol : ∀ m : Fin (M + 1),
      ∑ j : Fin (M + 1), v j ^ (m : ℕ) * c j = if m = 0 then 1 else 0 := by
    intro m
    have hmul : A.mulVec c = Pi.single 0 (1 : ℝ) := by
      rw [show c = A⁻¹.mulVec (Pi.single 0 (1 : ℝ)) from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.one_mulVec]
    have hm := congrFun hmul m
    simpa [A, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.single_apply, eq_comm]
      using hm
  let η : ℝ → ℝ := fun t ↦
    ∑ j : Fin (M + 1), c j * ((2 : ℝ) ^ (j : ℕ) * g ((2 : ℝ) ^ (j : ℕ) * t))
  have hterm_diff : ∀ j : Fin (M + 1),
      ContDiff ℝ (⊤ : ℕ∞)
        (fun t : ℝ ↦ c j * ((2 : ℝ) ^ (j : ℕ) * g ((2 : ℝ) ^ (j : ℕ) * t))) :=
    fun j ↦ contDiff_const.mul (contDiff_const.mul (hg_diff.comp (contDiff_const.mul contDiff_id)))
  have hterm_supp : ∀ j : Fin (M + 1),
      tsupport (fun t : ℝ ↦ c j * ((2 : ℝ) ^ (j : ℕ) * g ((2 : ℝ) ^ (j : ℕ) * t))) ⊆
        Metric.closedBall (0 : ℝ) 1 := by
    intro j
    refine closure_minimal (fun t ht ↦ ?_) Metric.isClosed_closedBall
    have hgt : g ((2 : ℝ) ^ (j : ℕ) * t) ≠ 0 := fun hz ↦ ht (by simp [hz])
    have hmem : (2 : ℝ) ^ (j : ℕ) * t ∈ Metric.closedBall (0 : ℝ) 1 :=
      hg_tsupp (subset_tsupport g hgt)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
      abs_of_pos (pow_pos two_pos _)] at hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith [abs_nonneg t]
  have hterm_int : ∀ (j : Fin (M + 1)) (m : ℕ),
      Integrable (fun t : ℝ ↦
        t ^ m * (c j * ((2 : ℝ) ^ (j : ℕ) * g ((2 : ℝ) ^ (j : ℕ) * t)))) volume := by
    intro j m
    refine ((continuous_pow m).mul (hterm_diff j).continuous).integrable_of_hasCompactSupport ?_
    have hc_j : HasCompactSupport
        (fun t : ℝ ↦ c j * ((2 : ℝ) ^ (j : ℕ) * g ((2 : ℝ) ^ (j : ℕ) * t))) :=
      (isCompact_closedBall (0 : ℝ) 1).of_isClosed_subset (isClosed_tsupport _) (hterm_supp j)
    exact hc_j.mul_left
  have hmom : ∀ m : ℕ, ∫ t : ℝ, t ^ m * η t =
      (∑ j : Fin (M + 1), v j ^ m * c j) * ∫ u : ℝ, u ^ m * g u := by
    intro m
    have hrewrite : (fun t : ℝ ↦ t ^ m * η t) = fun t : ℝ ↦
        ∑ j : Fin (M + 1), t ^ m * (c j * ((2 : ℝ) ^ (j : ℕ) * g ((2 : ℝ) ^ (j : ℕ) * t))) := by
      ext t; simp [η, Finset.mul_sum]
    rw [hrewrite, integral_finsetSum univ (fun j _ ↦ hterm_int j m), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha_pos : (0 : ℝ) < (2 : ℝ) ^ (j : ℕ) := pow_pos two_pos _
    have hstep : ∫ t : ℝ, t ^ m * (c j * ((2 : ℝ) ^ (j : ℕ) * g ((2 : ℝ) ^ (j : ℕ) * t))) =
        (c j * (2 : ℝ) ^ (j : ℕ) * ((2 : ℝ) ^ (j : ℕ))⁻¹ ^ m) *
          ∫ t : ℝ, ((2 : ℝ) ^ (j : ℕ) * t) ^ m * g ((2 : ℝ) ^ (j : ℕ) * t) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [mul_pow]
      have hcancel : (((2 : ℝ) ^ (j : ℕ))⁻¹) ^ m * ((2 : ℝ) ^ (j : ℕ)) ^ m = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ ha_pos.ne', one_pow]
      calc t ^ m * (c j * ((2 : ℝ) ^ (j : ℕ) * g ((2 : ℝ) ^ (j : ℕ) * t)))
          = c j * (2 : ℝ) ^ (j : ℕ) * 1 * t ^ m * g ((2 : ℝ) ^ (j : ℕ) * t) := by ring
        _ = c j * (2 : ℝ) ^ (j : ℕ) * ((((2 : ℝ) ^ (j : ℕ))⁻¹) ^ m * ((2 : ℝ) ^ (j : ℕ)) ^ m) *
              t ^ m * g ((2 : ℝ) ^ (j : ℕ) * t) := by rw [hcancel]
        _ = c j * (2 : ℝ) ^ (j : ℕ) * ((2 : ℝ) ^ (j : ℕ))⁻¹ ^ m *
              (((2 : ℝ) ^ (j : ℕ)) ^ m * t ^ m * g ((2 : ℝ) ^ (j : ℕ) * t)) := by ring
    rw [hstep, Measure.integral_comp_mul_left (fun u : ℝ ↦ u ^ m * g u) ((2 : ℝ) ^ (j : ℕ)),
      abs_of_pos (inv_pos.mpr ha_pos), smul_eq_mul]
    have hv_eq : v j = ((2 : ℝ) ^ (j : ℕ))⁻¹ := by simp [v, zpow_neg, zpow_natCast]
    rw [hv_eq]
    have hcancel2 : (2 : ℝ) ^ (j : ℕ) * ((2 : ℝ) ^ (j : ℕ))⁻¹ = 1 := mul_inv_cancel₀ ha_pos.ne'
    calc c j * (2 : ℝ) ^ (j : ℕ) * ((2 : ℝ) ^ (j : ℕ))⁻¹ ^ m *
          (((2 : ℝ) ^ (j : ℕ))⁻¹ * ∫ u : ℝ, u ^ m * g u)
        = (((2 : ℝ) ^ (j : ℕ))⁻¹ ^ m * c j) * ((2 : ℝ) ^ (j : ℕ) * ((2 : ℝ) ^ (j : ℕ))⁻¹) *
            ∫ u : ℝ, u ^ m * g u := by ring
      _ = ((2 : ℝ) ^ (j : ℕ))⁻¹ ^ m * c j * ∫ u : ℝ, u ^ m * g u := by rw [hcancel2, mul_one]
  refine ⟨η, ContDiff.sum fun j _ ↦ hterm_diff j, ?_, ?_, ?_⟩
  · refine closure_minimal (fun t ht ↦ ?_) Metric.isClosed_closedBall
    by_contra hnot
    apply ht
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact image_eq_zero_of_notMem_tsupport
      (f := fun t : ℝ ↦ c j * ((2 : ℝ) ^ (j : ℕ) * g ((2 : ℝ) ^ (j : ℕ) * t)))
      fun hmem ↦ hnot (hterm_supp j hmem)
  · have h0 := hmom 0
    simp only [pow_zero, one_mul] at h0
    rw [h0, hg_int, mul_one]
    simpa using hc_sol 0
  · intro m hm1 hmM
    have hm := hmom m
    have hsol := hc_sol ⟨m, Nat.lt_succ_of_le hmM⟩
    have hne : (⟨m, Nat.lt_succ_of_le hmM⟩ : Fin (M + 1)) ≠ 0 := by
      intro h; have hval : m = 0 := congrArg Fin.val h; omega
    simp only [hne, ite_false] at hsol
    rw [hm, hsol, zero_mul]

public lemma exists_vanishing_moment_mollifier (d M : ℕ) :
    ∃ ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ),
      tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1 ∧
      (∫ z : Fin d → ℝ, (ρ : (Fin d → ℝ) → ℝ) z = 1) ∧
      ∀ (k : Fin d → ℕ), k ≠ 0 → (∀ i : Fin d, k i ≤ M) →
        ∫ z : Fin d → ℝ, (∏ i : Fin d, (z i) ^ (k i)) * (ρ : (Fin d → ℝ) → ℝ) z = 0 := by
  obtain ⟨η, hη_diff, hη_tsupp, hη_int, hη_mom⟩ := exists_1d_vanishing_moment_bump M
  let f : (Fin d → ℝ) → ℝ := fun z ↦ ∏ i : Fin d, η (z i)
  have hf_diff : ContDiff ℝ (⊤ : ℕ∞) f :=
    contDiff_finset_prod' univ fun i _ ↦ hη_diff.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)
  have hf_tsupp : tsupport f ⊆ Metric.closedBall (0 : Fin d → ℝ) 1 := by
    refine closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    have hne : η (z i) ≠ 0 := fun h0 ↦ hz (Finset.prod_eq_zero (mem_univ i) h0)
    have hmem := hη_tsupp (subset_tsupport η hne)
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hf_csupp : HasCompactSupport f :=
    (isCompact_closedBall (0 : Fin d → ℝ) 1).of_isClosed_subset (isClosed_tsupport f) hf_tsupp
  let ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) := ⟨f, hf_diff, hf_csupp, Set.subset_univ _⟩
  refine ⟨ρ, hf_tsupp, ?_, ?_⟩
  · change ∫ z : Fin d → ℝ, ∏ i : Fin d, η (z i) = 1
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
    simp [hη_int]
  · intro k hk hkM
    have hrewrite : (fun z : Fin d → ℝ ↦
        (∏ i : Fin d, (z i) ^ (k i)) * (ρ : (Fin d → ℝ) → ℝ) z) =
        fun z : Fin d → ℝ ↦ ∏ i : Fin d, ((z i) ^ (k i) * η (z i)) := by
      ext z
      change (∏ i, (z i) ^ (k i)) * (∏ i, η (z i)) = _
      rw [Finset.prod_mul_distrib]
    rw [hrewrite, MeasureTheory.integral_fintype_prod_volume_eq_prod (fun i t ↦ t ^ k i * η t)]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, k i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hk (funext h)
    exact Finset.prod_eq_zero (mem_univ i₀)
      (hη_mom (k i₀) (Nat.pos_of_ne_zero hi₀) (hkM i₀))

public lemma exists_unitBall_scale {d : ℕ} (r : ℕ) (ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (hsupp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ IsUnitBallTestFunction r (C⁻¹ • ρ) := by
  have hbdd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ z : Fin d → ℝ, ‖iteratedFDeriv ℝ k (ρ : (Fin d → ℝ) → ℝ) z‖ ≤ M := fun k ↦ by
    obtain ⟨M, hM⟩ := ((ρ.contDiff.continuous_iteratedFDeriv (m := k)
      (by simp)).norm).bounded_above_of_compact_support (ρ.hasCompactSupport.iteratedFDeriv k).norm
    exact ⟨max M 0, le_max_right _ _, fun z ↦ by
      have hz := hM z
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hz
      exact hz.trans (le_max_left _ _)⟩
  choose M hM0 hM using hbdd
  let C : ℝ := 1 + ∑ k ∈ Finset.range (r + 1), M k
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ k ∈ Finset.range (r + 1), M k := Finset.sum_nonneg fun k _ ↦ hM0 k
    linarith
  refine ⟨C, hC_pos, ?_, ?_⟩
  · exact (tsupport_smul_subset_right (fun _ ↦ C⁻¹) (ρ : (Fin d → ℝ) → ℝ)).trans hsupp
  · intro k hk z
    have hcoe : ((C⁻¹ • ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) : (Fin d → ℝ) → ℝ) =
        C⁻¹ • (ρ : (Fin d → ℝ) → ℝ) := rfl
    rw [hcoe, iteratedFDeriv_const_smul_apply (ρ.contDiff.contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC_pos)]
    have hMk : M k ≤ C := by
      have hle := Finset.single_le_sum (fun j _ ↦ hM0 j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      linarith
    calc C⁻¹ * ‖iteratedFDeriv ℝ k (ρ : (Fin d → ℝ) → ℝ) z‖
        ≤ C⁻¹ * M k := mul_le_mul_of_nonneg_left (hM k z) (inv_pos.mpr hC_pos).le
      _ ≤ C⁻¹ * C := mul_le_mul_of_nonneg_left hMk (inv_pos.mpr hC_pos).le
      _ = 1 := inv_mul_cancel₀ hC_pos.ne'

public lemma scaledTestFunction_smul {d : ℕ} (s : Fin d → ℕ) (x : Fin d → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (c : ℝ) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    scaledTestFunction s x hlam (c • φ) = c • scaledTestFunction s x hlam φ := by
  ext y
  change lam ^ (-(scalingDim s : ℤ)) * (c * φ (scalingInvApply s lam (y - x))) =
    c * (lam ^ (-(scalingDim s : ℤ)) * φ (scalingInvApply s lam (y - x)))
  ring

private noncomputable def scalingInvCLE' {d : ℕ} (s : Fin d → ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) where
  toFun := scalingInvApply s lam
  invFun z i := lam ^ (s i : ℤ) * z i
  map_add' _ _ := by ext i; simp [scalingInvApply_apply, mul_add]
  map_smul' _ _ := by ext i; simp [scalingInvApply_apply]; ring
  left_inv _ := by
    ext i; simp only [scalingInvApply_apply]
    rw [← mul_assoc, ← zpow_add₀ hlam.ne', add_neg_cancel, zpow_zero, one_mul]
  right_inv _ := by
    ext i; simp only [scalingInvApply_apply]
    rw [← mul_assoc, ← zpow_add₀ hlam.ne', neg_add_cancel, zpow_zero, one_mul]
  continuous_toFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)

private lemma integral_scalingInv_change {d : ℕ} (s : Fin d → ℕ) {lam : ℝ} (hlam : 0 < lam)
    (g : (Fin d → ℝ) → ℝ) :
    ∫ y : Fin d → ℝ, lam ^ (-(scalingDim s : ℤ)) * g (scalingInvApply s lam y) =
      ∫ z : Fin d → ℝ, g z := by
  let L := scalingInvCLE' s hlam
  have hdet : LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      lam ^ (-(scalingDim s : ℤ)) := by
    have heq : (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
        Matrix.toLin' (Matrix.diagonal fun i ↦ lam ^ (-(s i : ℤ))) := by
      ext z i; simp [L, scalingInvCLE', scalingInvApply_apply, Matrix.toLin'_apply,
        Matrix.mulVec_diagonal]
    rw [heq, LinearMap.det_toLin', Matrix.det_diagonal]
    simp only [zpow_neg, zpow_natCast, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum,
      scalingDim_eq_sum]
  have hdet_ne : LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 := by
    rw [hdet]; exact zpow_ne_zero _ hlam.ne'
  have hpos : 0 < lam ^ (-(scalingDim s : ℤ)) := zpow_pos hlam _
  rw [integral_const_mul]
  change lam ^ (-(scalingDim s : ℤ)) * ∫ y, g (L.toHomeomorph.toMeasurableEquiv y) = _
  rw [← integral_map_equiv (μ := volume) L.toHomeomorph.toMeasurableEquiv g]
  have hmeas : Measure.map L.toHomeomorph.toMeasurableEquiv (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal |(LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))⁻¹| •
        (volume : Measure (Fin d → ℝ)) :=
    Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet_ne volume
  rw [hmeas, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    hdet, abs_of_pos (inv_pos.mpr hpos), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

private lemma integral_monomial_mul_scaledTestFunction {d : ℕ} (s : Fin d → ℕ)
    {lam : ℝ} (hlam : 0 < lam) (ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (k : Fin d → ℕ) :
    ∫ y : Fin d → ℝ, (∏ i : Fin d, (y i) ^ (k i)) *
        (scaledTestFunction s 0 hlam ρ : (Fin d → ℝ) → ℝ) y =
      (∏ i : Fin d, lam ^ (s i * k i)) *
        ∫ z : Fin d → ℝ, (∏ i : Fin d, (z i) ^ (k i)) * (ρ : (Fin d → ℝ) → ℝ) z := by
  rw [← integral_const_mul]
  have hchg := integral_scalingInv_change s hlam
    (fun z ↦ (∏ i : Fin d, lam ^ (s i * k i)) * ((∏ i : Fin d, (z i) ^ (k i)) * ρ z))
  rw [← hchg]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  simp only [scaledTestFunction_apply, sub_zero, scalingInvApply_apply]
  have hprod : (∏ i : Fin d, lam ^ (s i * k i)) *
      ∏ i : Fin d, (lam ^ (-(s i : ℤ)) * y i) ^ (k i) = ∏ i : Fin d, (y i) ^ (k i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← mul_assoc, zpow_neg, zpow_natCast, inv_pow, ← pow_mul,
      mul_inv_cancel₀ (pow_pos hlam _).ne', one_mul]
  calc (∏ i : Fin d, (y i) ^ (k i)) *
        (lam ^ (-(scalingDim s : ℤ)) * ρ (fun i ↦ lam ^ (-(s i : ℤ)) * y i))
      = lam ^ (-(scalingDim s : ℤ)) * ((∏ i : Fin d, (y i) ^ (k i)) *
          ρ (fun i ↦ lam ^ (-(s i : ℤ)) * y i)) := by ring
    _ = lam ^ (-(scalingDim s : ℤ)) * (((∏ i : Fin d, lam ^ (s i * k i)) *
          ∏ i : Fin d, (lam ^ (-(s i : ℤ)) * y i) ^ (k i)) *
          ρ (fun i ↦ lam ^ (-(s i : ℤ)) * y i)) := by rw [hprod]
    _ = lam ^ (-(scalingDim s : ℤ)) * ((∏ i : Fin d, lam ^ (s i * k i)) *
          ((∏ i : Fin d, (lam ^ (-(s i : ℤ)) * y i) ^ (k i)) *
          ρ (fun i ↦ lam ^ (-(s i : ℤ)) * y i))) := by ring

end VanishingMomentMollifier

/-! ### Section 2: Test-function convolution, Young's inequality, and telescoping -/

section TestFunctionConvolution

/-- Convolution of two compactly supported smooth test functions on $\mathbb{R}^d$. -/
public noncomputable def convTest {d : ℕ}
    (φ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) where
  toFun := (φ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] (ψ : (Fin d → ℝ) → ℝ)
  contDiff' := ψ.hasCompactSupport.contDiff_convolution_right _
    φ.continuous.locallyIntegrable ψ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.convolution _ ψ.hasCompactSupport
  tsupport_subset' := Set.subset_univ _

@[simp] public lemma convTest_apply {d : ℕ} (φ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (x : Fin d → ℝ) :
    convTest φ ψ x = ∫ y : Fin d → ℝ, φ y * ψ (x - y) := by
  change ((φ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] (ψ : (Fin d → ℝ) → ℝ)) x = _
  simp [MeasureTheory.convolution_def]

private lemma coe_convTest {d : ℕ} (φ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    (convTest φ ψ : (Fin d → ℝ) → ℝ) =
      (φ : (Fin d → ℝ) → ℝ) ⋆[lsmul ℝ ℝ, volume] (ψ : (Fin d → ℝ) → ℝ) := rfl

private lemma convTest_comm {d : ℕ} (φ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    convTest φ ψ = convTest ψ φ := by
  ext x
  have hflip : (lsmul ℝ ℝ (E := ℝ)).flip = lsmul ℝ ℝ := by ext; simp
  exact congrFun (MeasureTheory.convolution_symm (lsmul ℝ ℝ) hflip) x

private lemma convTest_assoc {d : ℕ} (φ ψ χ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    convTest (convTest φ ψ) χ = convTest φ (convTest ψ χ) := by
  ext x
  have hφ_int : Integrable (φ : (Fin d → ℝ) → ℝ) volume :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hψ_int : Integrable (ψ : (Fin d → ℝ) → ℝ) volume :=
    ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hχ_int : Integrable (χ : (Fin d → ℝ) → ℝ) volume :=
    χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hfg : ∀ y, ConvolutionExistsAt (φ : (Fin d → ℝ) → ℝ) (ψ : (Fin d → ℝ) → ℝ) y
      (lsmul ℝ ℝ) volume := fun y ↦
    ψ.hasCompactSupport.convolutionExists_right _ φ.continuous.locallyIntegrable ψ.continuous y
  have hgk : ∀ y, ConvolutionExistsAt (fun z ↦ ‖(ψ : (Fin d → ℝ) → ℝ) z‖)
      (fun z ↦ ‖(χ : (Fin d → ℝ) → ℝ) z‖) y (mul ℝ ℝ) volume := fun y ↦
    χ.hasCompactSupport.norm.convolutionExists_right _
      ψ.continuous.norm.locallyIntegrable χ.continuous.norm y
  have hgk_csupp : HasCompactSupport ((fun z ↦ ‖(ψ : (Fin d → ℝ) → ℝ) z‖) ⋆[mul ℝ ℝ, volume]
      fun z ↦ ‖(χ : (Fin d → ℝ) → ℝ) z‖) :=
    ψ.hasCompactSupport.norm.convolution _ χ.hasCompactSupport.norm
  have hgk_cont : Continuous ((fun z ↦ ‖(ψ : (Fin d → ℝ) → ℝ) z‖) ⋆[mul ℝ ℝ, volume]
      fun z ↦ ‖(χ : (Fin d → ℝ) → ℝ) z‖) :=
    χ.hasCompactSupport.norm.continuous_convolution_right _
      ψ.continuous.norm.locallyIntegrable χ.continuous.norm
  have hfgk : ConvolutionExistsAt (fun z ↦ ‖(φ : (Fin d → ℝ) → ℝ) z‖)
      ((fun z ↦ ‖(ψ : (Fin d → ℝ) → ℝ) z‖) ⋆[mul ℝ ℝ, volume]
        fun z ↦ ‖(χ : (Fin d → ℝ) → ℝ) z‖) x (mul ℝ ℝ) volume :=
    hgk_csupp.convolutionExists_right _ φ.continuous.norm.locallyIntegrable hgk_cont x
  exact MeasureTheory.convolution_assoc (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ)
    (fun a b c ↦ by simp [mul_assoc])
    hφ_int.aestronglyMeasurable hψ_int.aestronglyMeasurable hχ_int.aestronglyMeasurable
    (ae_of_all _ hfg) (ae_of_all _ hgk) hfgk

private lemma convTest_add_left {d : ℕ} (φ₁ φ₂ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    convTest (φ₁ + φ₂) ψ = convTest φ₁ ψ + convTest φ₂ ψ := by
  ext x
  change (((φ₁ : (Fin d → ℝ) → ℝ) + (φ₂ : (Fin d → ℝ) → ℝ)) ⋆[lsmul ℝ ℝ, volume]
      (ψ : (Fin d → ℝ) → ℝ)) x = _
  exact (ψ.hasCompactSupport.convolutionExists_right _
      φ₁.continuous.locallyIntegrable ψ.continuous x).add_distrib
    (ψ.hasCompactSupport.convolutionExists_right _
      φ₂.continuous.locallyIntegrable ψ.continuous x)

public lemma convTest_add_right {d : ℕ} (φ ψ₁ ψ₂ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    convTest φ (ψ₁ + ψ₂) = convTest φ ψ₁ + convTest φ ψ₂ := by
  rw [convTest_comm, convTest_add_left, convTest_comm, convTest_comm ψ₂ φ]

public lemma convTest_smul_right {d : ℕ} (c : ℝ) (φ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    convTest φ (c • ψ) = c • convTest φ ψ := by
  ext x
  change ∫ y : Fin d → ℝ, φ y * (c * ψ (x - y)) = c * ∫ y : Fin d → ℝ, φ y * ψ (x - y)
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; ring

public lemma convTest_sub_left {d : ℕ} (φ₁ φ₂ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    convTest (φ₁ - φ₂) ψ = convTest φ₁ ψ - convTest φ₂ ψ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, convTest_add_left]
  congr 1
  rw [show -φ₂ = (-1 : ℝ) • φ₂ by simp, convTest_comm, convTest_smul_right, convTest_comm]
  simp

public lemma tsupport_convTest_subset {d : ℕ} (φ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    tsupport (convTest φ ψ : (Fin d → ℝ) → ℝ) ⊆
      tsupport (φ : (Fin d → ℝ) → ℝ) + tsupport (ψ : (Fin d → ℝ) → ℝ) := by
  refine closure_minimal ?_
    (φ.hasCompactSupport.isCompact.add ψ.hasCompactSupport.isCompact).isClosed
  exact (support_convolution_subset (lsmul ℝ ℝ)).trans
    (Set.add_subset_add (subset_tsupport _) (subset_tsupport _))

private lemma integrable_prod_conv_kernel {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (Function.uncurry fun x y : Fin d → ℝ ↦ f y * g (x - y))
      (volume.prod volume) := by
  have hcont : Continuous (Function.uncurry fun x y : Fin d → ℝ ↦ f y * g (x - y)) :=
    (hf.comp continuous_snd).mul (hg.comp (continuous_fst.sub continuous_snd))
  have hK : IsCompact ((tsupport f + tsupport g) ×ˢ tsupport f) :=
    (hfc.isCompact.add hgc.isCompact).prod hfc.isCompact
  refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun p hp ↦ ?_)
  by_contra hne
  apply hp
  have hfy : f p.2 ≠ 0 := left_ne_zero_of_mul hne
  have hgxy : g (p.1 - p.2) ≠ 0 := right_ne_zero_of_mul hne
  exact ⟨⟨p.2, subset_tsupport f hfy, p.1 - p.2, subset_tsupport g hgxy, by abel_nf⟩,
    subset_tsupport f hfy⟩

public lemma integral_abs_convTest_le {d : ℕ} (φ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    ∫ x : Fin d → ℝ, |(convTest φ ψ : (Fin d → ℝ) → ℝ) x| ≤
      (∫ y : Fin d → ℝ, |(φ : (Fin d → ℝ) → ℝ) y|) *
        (∫ z : Fin d → ℝ, |(ψ : (Fin d → ℝ) → ℝ) z|) := by
  have hprod_int := integrable_prod_conv_kernel
    φ.continuous.abs φ.hasCompactSupport.abs ψ.continuous.abs ψ.hasCompactSupport.abs
  have hpt : ∀ x : Fin d → ℝ, |(convTest φ ψ : (Fin d → ℝ) → ℝ) x| ≤
      ∫ y : Fin d → ℝ,
        |(φ : (Fin d → ℝ) → ℝ) y| * |(ψ : (Fin d → ℝ) → ℝ) (x - y)| := fun x ↦ by
    rw [convTest_apply]
    exact (MeasureTheory.abs_integral_le_integral_abs).trans
      (le_of_eq (integral_congr_ae (ae_of_all _ fun y ↦ abs_mul _ _)))
  have hconv_int : Integrable (fun x ↦ |(convTest φ ψ : (Fin d → ℝ) → ℝ) x|) volume :=
    (convTest φ ψ).continuous.abs.integrable_of_hasCompactSupport
      (convTest φ ψ).hasCompactSupport.abs
  calc ∫ x : Fin d → ℝ, |(convTest φ ψ : (Fin d → ℝ) → ℝ) x|
      ≤ ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ,
          |(φ : (Fin d → ℝ) → ℝ) y| * |(ψ : (Fin d → ℝ) → ℝ) (x - y)| :=
        integral_mono hconv_int hprod_int.integral_prod_left hpt
    _ = ∫ y : Fin d → ℝ, ∫ x : Fin d → ℝ,
          |(φ : (Fin d → ℝ) → ℝ) y| * |(ψ : (Fin d → ℝ) → ℝ) (x - y)| :=
        MeasureTheory.integral_integral_swap hprod_int
    _ = (∫ y : Fin d → ℝ, |(φ : (Fin d → ℝ) → ℝ) y|) *
          (∫ z : Fin d → ℝ, |(ψ : (Fin d → ℝ) → ℝ) z|) := by
        have hshift : ∀ y : Fin d → ℝ,
            ∫ x : Fin d → ℝ, |(ψ : (Fin d → ℝ) → ℝ) (x - y)| =
              ∫ z : Fin d → ℝ, |(ψ : (Fin d → ℝ) → ℝ) z| := fun y ↦
          integral_sub_right_eq_self (fun z ↦ |(ψ : (Fin d → ℝ) → ℝ) z|) y
        simp_rw [integral_const_mul, hshift, integral_mul_const]

private lemma convTest_scaled_self {d : ℕ} (s : Fin d → ℕ) {lam : ℝ} (hlam : 0 < lam)
    (ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    convTest (scaledTestFunction s 0 hlam ρ) (scaledTestFunction s 0 hlam ρ) =
      scaledTestFunction s 0 hlam (convTest ρ ρ) := by
  ext x
  rw [convTest_apply, scaledTestFunction_apply, convTest_apply]
  simp only [scaledTestFunction_apply, sub_zero]
  rw [← integral_const_mul]
  have hchg := integral_scalingInv_change s hlam
    (fun z ↦ lam ^ (-(scalingDim s : ℤ)) * (ρ z * ρ (scalingInvApply s lam x - z)))
  rw [← hchg]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hlin : scalingInvApply s lam (x - y) =
      scalingInvApply s lam x - scalingInvApply s lam y := by
    ext i; simp [scalingInvApply_apply, mul_sub]
  rw [hlin]; ring

public lemma integral_convTest_self {d : ℕ} (ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    ∫ x : Fin d → ℝ, (convTest ρ ρ : (Fin d → ℝ) → ℝ) x =
      (∫ z : Fin d → ℝ, (ρ : (Fin d → ℝ) → ℝ) z) ^ 2 := by
  have hprod_int := integrable_prod_conv_kernel
    ρ.continuous ρ.hasCompactSupport ρ.continuous ρ.hasCompactSupport
  simp_rw [convTest_apply]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  simp_rw [integral_const_mul, integral_sub_right_eq_self, integral_mul_const, sq]

public lemma tendsto_convTest_scaled {d : ℕ} {s : Fin d → ℕ} (hs : IsScaling s)
    (σ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (hσ_int : ∫ z : Fin d → ℝ, (σ : (Fin d → ℝ) → ℝ) z = 1)
    (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    Tendsto (fun n : ℕ ↦ convTest (scaledTestFunction s 0 (dyadScale_pos n) σ) ψ)
      atTop (𝓝 ψ) := by
  obtain ⟨Rσ, hRσ⟩ :=
    σ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let R : ℝ := max Rσ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hσR : tsupport (σ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) R :=
    hRσ.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hscaled_supp : ∀ n : ℕ,
      tsupport (scaledTestFunction s 0 (dyadScale_pos n) σ : (Fin d → ℝ) → ℝ) ⊆
        Metric.closedBall (0 : Fin d → ℝ) (R * dyadScale n) := by
    intro n
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    rw [Function.mem_support, scaledTestFunction_apply, sub_zero] at hy
    have hmem := hσR (subset_tsupport (σ : (Fin d → ℝ) → ℝ) (right_ne_zero_of_mul hy))
    rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hR_pos.le (dyadScale_pos n).le)).mpr fun i ↦ ?_
    have hi : |dyadScale n ^ (-(s i : ℤ)) * y i| ≤ R := by
      simpa [scalingInvApply_apply, Real.norm_eq_abs] using
        (norm_le_pi_norm (scalingInvApply s (dyadScale n) y) i).trans hmem
    rw [abs_mul, abs_of_pos (zpow_pos (dyadScale_pos n) _), zpow_neg, zpow_natCast] at hi
    have hpow_le : dyadScale n ^ s i ≤ dyadScale n :=
      (pow_le_pow_of_le_one (dyadScale_pos n).le (dyadScale_le_one n) (hs i)).trans_eq (pow_one _)
    have hpos_i : 0 < dyadScale n ^ s i := pow_pos (dyadScale_pos n) _
    rw [Real.norm_eq_abs]
    calc |y i| = dyadScale n ^ s i * ((dyadScale n ^ s i)⁻¹ * |y i|) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos_i.ne', one_mul]
      _ ≤ dyadScale n ^ s i * R := mul_le_mul_of_nonneg_left hi hpos_i.le
      _ ≤ dyadScale n * R := mul_le_mul_of_nonneg_right hpow_le hR_pos.le
      _ = R * dyadScale n := mul_comm _ _
  let K : Set (Fin d → ℝ) := Metric.closedBall (0 : Fin d → ℝ) R + tsupport (ψ : (Fin d → ℝ) → ℝ)
  have hK : IsCompact K := (isCompact_closedBall _ _).add ψ.hasCompactSupport.isCompact
  have hsupp_all : ∀ n : ℕ,
      tsupport (convTest (scaledTestFunction s 0 (dyadScale_pos n) σ) ψ : (Fin d → ℝ) → ℝ) ⊆ K :=
    fun n ↦ (tsupport_convTest_subset _ _).trans (Set.add_subset_add
      ((hscaled_supp n).trans (Metric.closedBall_subset_closedBall
        (by nlinarith [dyadScale_le_one n]))) subset_rfl)
  refine TestFunction.tendsto_of_tendstoUniformly_iteratedFDeriv hK (Set.subset_univ _) hsupp_all
    fun k _ ↦ ?_
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let Mσ : ℝ := ∫ z : Fin d → ℝ, |(σ : (Fin d → ℝ) → ℝ) z|
  have hMσ : 0 ≤ Mσ := integral_nonneg fun _ ↦ abs_nonneg _
  have hε' : 0 < ε / (Mσ + 1) := div_pos hε (by linarith)
  have huc := (ψ.hasCompactSupport.iteratedFDeriv k).uniformContinuous_of_continuous
    (ψ.contDiff.continuous_iteratedFDeriv (m := k) (by simp))
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc (ε / (Mσ + 1)) hε'
  have hlim : Tendsto (fun n : ℕ ↦ R * dyadScale n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [dyadScale, zpow_neg, zpow_natCast, inv_pow, mul_zero] using h0.const_mul R
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn x
  let σn := scaledTestFunction s 0 (dyadScale_pos n) σ
  have hderiv : iteratedFDeriv ℝ k (convTest σn ψ : (Fin d → ℝ) → ℝ) x =
      ∫ y : Fin d → ℝ, (σn : (Fin d → ℝ) → ℝ) y •
        iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) (x - y) := by
    rw [coe_convTest, ψ.hasCompactSupport.iteratedFDeriv_convolution_right _
      σn.continuous.locallyIntegrable ψ.contDiff (by simp), MeasureTheory.convolution_def]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    ext m; simp
  have hσn_int : ∫ y : Fin d → ℝ, (σn : (Fin d → ℝ) → ℝ) y = 1 := by
    rw [integral_scaledTestFunction, hσ_int]
  have hdiff : iteratedFDeriv ℝ k (convTest σn ψ : (Fin d → ℝ) → ℝ) x -
      iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) x =
      ∫ y : Fin d → ℝ, (σn : (Fin d → ℝ) → ℝ) y •
        (iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) (x - y) -
          iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) x) := by
    have h1 : Integrable (fun y ↦ (σn : (Fin d → ℝ) → ℝ) y •
        iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) (x - y)) volume :=
      (σn.continuous.smul ((ψ.contDiff.continuous_iteratedFDeriv (m := k) (by simp)).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        σn.hasCompactSupport.smul_right
    have h2 : Integrable (fun y ↦ (σn : (Fin d → ℝ) → ℝ) y •
        iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) x) volume :=
      (σn.continuous.integrable_of_hasCompactSupport σn.hasCompactSupport).smul_const _
    have hconst : iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) x =
        ∫ y : Fin d → ℝ, (σn : (Fin d → ℝ) → ℝ) y •
          iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) x := by
      rw [integral_smul_const, hσn_int, one_smul]
    calc iteratedFDeriv ℝ k (convTest σn ψ : (Fin d → ℝ) → ℝ) x -
            iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) x
        = (∫ y : Fin d → ℝ, (σn : (Fin d → ℝ) → ℝ) y •
            iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) (x - y)) -
          (∫ y : Fin d → ℝ, (σn : (Fin d → ℝ) → ℝ) y •
            iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) x) := by rw [hderiv, ← hconst]
      _ = ∫ y : Fin d → ℝ, ((σn : (Fin d → ℝ) → ℝ) y •
            iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) (x - y) -
            (σn : (Fin d → ℝ) → ℝ) y • iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) x) :=
          (integral_sub h1 h2).symm
      _ = _ := integral_congr_ae (ae_of_all _ fun y ↦ (smul_sub _ _ _).symm)
  rw [dist_comm, dist_eq_norm, hdiff]
  have hbound : ∀ y : Fin d → ℝ, ‖(σn : (Fin d → ℝ) → ℝ) y •
      (iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) (x - y) -
        iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) x)‖ ≤
      |(σn : (Fin d → ℝ) → ℝ) y| * (ε / (Mσ + 1)) := fun y ↦ by
    by_cases hy : (σn : (Fin d → ℝ) → ℝ) y = 0
    · simp [hy]
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hy_mem := hscaled_supp n (subset_tsupport (σn : (Fin d → ℝ) → ℝ) hy)
      rw [Metric.mem_closedBall, dist_zero_right] at hy_mem
      have hdist : dist (x - y) x < δ := by
        rw [dist_eq_norm, show x - y - x = -y by abel, norm_neg]
        exact lt_of_le_of_lt hy_mem hn
      simpa [dist_eq_norm] using (hδ_uc hdist).le
  have hnorm_le : ‖∫ y : Fin d → ℝ, (σn : (Fin d → ℝ) → ℝ) y •
      (iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) (x - y) -
        iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) x)‖ ≤ Mσ * (ε / (Mσ + 1)) := by
    calc _ ≤ ∫ y : Fin d → ℝ, ‖(σn : (Fin d → ℝ) → ℝ) y •
            (iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) (x - y) -
              iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : Fin d → ℝ, |(σn : (Fin d → ℝ) → ℝ) y| * (ε / (Mσ + 1)) := by
          refine integral_mono ?_ ?_ hbound
          · have hdiff_cont : Continuous (fun y : Fin d → ℝ ↦
                iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) (x - y) -
                  iteratedFDeriv ℝ k (ψ : (Fin d → ℝ) → ℝ) x) :=
              ((ψ.contDiff.continuous_iteratedFDeriv (m := k) (by simp)).comp
                (continuous_const.sub continuous_id)).sub continuous_const
            exact (σn.continuous.smul hdiff_cont).norm.integrable_of_hasCompactSupport
              σn.hasCompactSupport.smul_right.norm
          · exact (σn.continuous.abs.integrable_of_hasCompactSupport
              σn.hasCompactSupport.abs).mul_const _
      _ = Mσ * (ε / (Mσ + 1)) := by
          rw [integral_mul_const, integral_abs_scaledTestFunction]
  have hlt : Mσ * (ε / (Mσ + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  exact lt_of_le_of_lt hnorm_le hlt

private lemma translatePairing_scaled {d : ℕ} (s : Fin d → ℕ) {lam : ℝ} (hlam : 0 < lam)
    (T : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))
    (ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (x : Fin d → ℝ) :
    T.translatePairing (scaledTestFunction s 0 hlam ρ) x =
      T (scaledTestFunction s x hlam ρ) :=
  Distribution.translatePairing_eq T fun y ↦ by simp [scaledTestFunction_apply]

public lemma continuous_dist_scaled {d : ℕ} (s : Fin d → ℕ) {lam : ℝ} (hlam : 0 < lam)
    (T : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)) (ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    Continuous (fun x : Fin d → ℝ ↦ T (scaledTestFunction s x hlam ρ)) := by
  have hc := (T.contDiffOn_translatePairing (scaledTestFunction s 0 hlam ρ)).continuousOn
  have hset : {x : Fin d → ℝ | Set.MapsTo (· + x)
      (tsupport (scaledTestFunction s 0 hlam ρ)) (⊤ : Opens (Fin d → ℝ))} =
      Set.univ := by ext x; simp [Set.MapsTo]
  rw [hset, continuousOn_univ] at hc
  exact hc.congr fun x ↦ translatePairing_scaled s hlam T ρ x

private lemma dist_convTest_eq_integral_scaled {d : ℕ} (s : Fin d → ℕ) {lam : ℝ}
    (hlam : 0 < lam) (T : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))
    (g ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    T (convTest g (scaledTestFunction s 0 hlam ρ)) =
      ∫ x : Fin d → ℝ, (g : (Fin d → ℝ) → ℝ) x * T (scaledTestFunction s x hlam ρ) := by
  have hg_int : Integrable (g : (Fin d → ℝ) → ℝ) volume :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have h := Distribution.apply_eq_integral_smul_translatePairing T
    (scaledTestFunction s 0 hlam ρ) hg_int g.hasCompactSupport
    (fun _ _ _ _ ↦ Set.mem_univ _) (ψ := convTest g (scaledTestFunction s 0 hlam ρ)) rfl
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, translatePairing_scaled]

public lemma telescoping_dist_partial_sum {d : ℕ} (s : Fin d → ℕ)
    (T : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))
    (ρ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (N : ℕ) :
    (∫ x : Fin d → ℝ,
        (convTest (scaledTestFunction s 0 (dyadScale_pos 0) ρ) ψ : (Fin d → ℝ) → ℝ) x *
          T (scaledTestFunction s x (dyadScale_pos 0) ρ)) +
      ∑ n ∈ Finset.range N,
        ∫ x : Fin d → ℝ,
          (convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
              scaledTestFunction s 0 (dyadScale_pos n) ρ) ψ : (Fin d → ℝ) → ℝ) x *
          T (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
              scaledTestFunction s x (dyadScale_pos n) ρ) =
      T (convTest (scaledTestFunction s 0 (dyadScale_pos N) (convTest ρ ρ)) ψ) := by
  let ρn : ℕ → 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) :=
    fun n ↦ scaledTestFunction s 0 (dyadScale_pos n) ρ
  have hbase : (∫ x : Fin d → ℝ, (convTest (ρn 0) ψ : (Fin d → ℝ) → ℝ) x *
      T (scaledTestFunction s x (dyadScale_pos 0) ρ)) =
      T (convTest (scaledTestFunction s 0 (dyadScale_pos 0) (convTest ρ ρ)) ψ) := by
    rw [← dist_convTest_eq_integral_scaled s (dyadScale_pos 0) T (convTest (ρn 0) ψ) ρ,
      convTest_comm (ρn 0) ψ, convTest_assoc ψ (ρn 0) (ρn 0), convTest_comm ψ,
      convTest_scaled_self s (dyadScale_pos 0) ρ]
  have hstep : ∀ n : ℕ,
      (∫ x : Fin d → ℝ, (convTest (ρn (n + 1) - ρn n) ψ : (Fin d → ℝ) → ℝ) x *
        T (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
          scaledTestFunction s x (dyadScale_pos n) ρ)) =
      T (convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) (convTest ρ ρ)) ψ) -
      T (convTest (scaledTestFunction s 0 (dyadScale_pos n) (convTest ρ ρ)) ψ) := by
    intro n
    let g := convTest (ρn (n + 1) - ρn n) ψ
    have hi1 : Integrable (fun x : Fin d → ℝ ↦
        (g : (Fin d → ℝ) → ℝ) x *
          T (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ)) volume :=
      (g.continuous.mul
        (continuous_dist_scaled s (dyadScale_pos (n + 1)) T ρ)).integrable_of_hasCompactSupport
        g.hasCompactSupport.mul_right
    have hi2 : Integrable (fun x : Fin d → ℝ ↦
        (g : (Fin d → ℝ) → ℝ) x *
          T (scaledTestFunction s x (dyadScale_pos n) ρ)) volume :=
      (g.continuous.mul
        (continuous_dist_scaled s (dyadScale_pos n) T ρ)).integrable_of_hasCompactSupport
        g.hasCompactSupport.mul_right
    have hsplit : (∫ x : Fin d → ℝ, (g : (Fin d → ℝ) → ℝ) x *
        T (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
          scaledTestFunction s x (dyadScale_pos n) ρ)) =
        (∫ x : Fin d → ℝ,
          (g : (Fin d → ℝ) → ℝ) x * T (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ)) +
        (∫ x : Fin d → ℝ,
          (g : (Fin d → ℝ) → ℝ) x * T (scaledTestFunction s x (dyadScale_pos n) ρ)) := by
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [map_add, mul_add]
    rw [hsplit, ← dist_convTest_eq_integral_scaled s (dyadScale_pos (n + 1)) T g ρ,
      ← dist_convTest_eq_integral_scaled s (dyadScale_pos n) T g ρ, ← map_add, ← map_sub]
    congr 1
    change convTest (convTest (ρn (n + 1) - ρn n) ψ) (ρn (n + 1)) +
        convTest (convTest (ρn (n + 1) - ρn n) ψ) (ρn n) = _
    rw [convTest_sub_left, convTest_sub_left, convTest_sub_left]
    have h1 : convTest (convTest (ρn (n + 1)) ψ) (ρn (n + 1)) =
        convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) (convTest ρ ρ)) ψ := by
      rw [convTest_comm (ρn (n + 1)) ψ, convTest_assoc ψ (ρn (n + 1)) (ρn (n + 1)),
        convTest_comm ψ, convTest_scaled_self]
    have h2 : convTest (convTest (ρn n) ψ) (ρn n) =
        convTest (scaledTestFunction s 0 (dyadScale_pos n) (convTest ρ ρ)) ψ := by
      rw [convTest_comm (ρn n) ψ, convTest_assoc ψ (ρn n) (ρn n),
        convTest_comm ψ, convTest_scaled_self]
    have hcross : convTest (convTest (ρn n) ψ) (ρn (n + 1)) =
        convTest (convTest (ρn (n + 1)) ψ) (ρn n) := by
      rw [convTest_comm (ρn n) ψ, convTest_assoc ψ (ρn n) (ρn (n + 1)),
        convTest_comm (ρn n) (ρn (n + 1)), ← convTest_assoc ψ (ρn (n + 1)) (ρn n),
        convTest_comm ψ (ρn (n + 1))]
    rw [h1, h2, hcross]
    abel
  induction N with
  | zero => simpa [ρn] using hbase
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, hstep N]
    ring

end TestFunctionConvolution

/-! ### Section 3: Vanishing-moment Taylor remainder estimates -/

section TaylorEstimates

private lemma pi_eq_sum_single {d : ℕ} (y : Fin d → ℝ) :
    y = ∑ i : Fin d, y i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma prod_fin_eq_prod_fiber {d j : ℕ} (y : Fin d → ℝ) (σ : Fin j → Fin d) :
    ∏ l : Fin j, y (σ l) =
      ∏ i : Fin d, (y i) ^ ((Finset.univ.filter fun l : Fin j ↦ σ l = i).card) := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := σ) (t := univ) (fun _ _ ↦ mem_univ _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  calc ∏ l ∈ univ.filter (fun l : Fin j ↦ σ l = i), y (σ l)
      = ∏ _l ∈ univ.filter (fun l : Fin j ↦ σ l = i), y i :=
        Finset.prod_congr rfl fun l hl ↦ by rw [(mem_filter.mp hl).2]
    _ = (y i) ^ ((univ.filter (fun l : Fin j ↦ σ l = i)).card) := Finset.prod_const _

private lemma integral_multilinear_mul_diff_zero {d M : ℕ} {s : Fin d → ℕ}
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_int : ∫ z : Fin d → ℝ, (ρ : (Fin d → ℝ) → ℝ) z = 1)
    (hρ_mom : ∀ k : Fin d → ℕ, k ≠ 0 → (∀ i : Fin d, k i ≤ M) →
      ∫ z : Fin d → ℝ, (∏ i : Fin d, (z i) ^ (k i)) * (ρ : (Fin d → ℝ) → ℝ) z = 0)
    (n : ℕ) {j : ℕ} (hj : j ≤ M)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ Fin d → ℝ) ℝ) :
    ∫ y : Fin d → ℝ,
      ((scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
        scaledTestFunction s 0 (dyadScale_pos n) ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
        (Fin d → ℝ) → ℝ) y * A (fun _ ↦ -y) = 0 := by
  let g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) :=
    scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ - scaledTestFunction s 0 (dyadScale_pos n) ρ
  have hexp : ∀ y : Fin d → ℝ, A (fun _ ↦ -y) =
      ∑ σ : Fin j → Fin d,
        ((-1 : ℝ) ^ j * ∏ i : Fin d, (y i) ^ ((univ.filter fun l : Fin j ↦ σ l = i).card)) *
          A (fun l ↦ Pi.single (σ l) (1 : ℝ)) := fun y ↦ by
    have hneg : (-y : Fin d → ℝ) =
        ∑ i : Fin d, (-y i) • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
      simpa [Pi.neg_apply] using pi_eq_sum_single (-y)
    conv_lhs => rw [hneg]
    rw [show A (fun _ ↦ ∑ i : Fin d, (-y i) • (Pi.single i (1 : ℝ) : Fin d → ℝ)) =
        A.toMultilinearMap
          (fun _ ↦ ∑ i : Fin d, (-y i) • (Pi.single i (1 : ℝ) : Fin d → ℝ))
      from rfl, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    congr 1
    have hprod_neg : ∏ l : Fin j, (-y (σ l)) = (-1 : ℝ) ^ j * ∏ l : Fin j, y (σ l) := by
      rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    simp only [RingHom.id_apply, hprod_neg, prod_fin_eq_prod_fiber]
  have hrewrite : (fun y : Fin d → ℝ ↦ (g : (Fin d → ℝ) → ℝ) y * A (fun _ ↦ -y)) =
      fun y : Fin d → ℝ ↦ ∑ σ : Fin j → Fin d,
        ((-1 : ℝ) ^ j * A (fun l ↦ Pi.single (σ l) (1 : ℝ))) *
          ((∏ i : Fin d, (y i) ^ ((univ.filter fun l : Fin j ↦ σ l = i).card)) *
            (g : (Fin d → ℝ) → ℝ) y) := by
    ext y; rw [hexp y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ by ring
  change ∫ y : Fin d → ℝ, (g : (Fin d → ℝ) → ℝ) y * A (fun _ ↦ -y) = 0
  rw [hrewrite, integral_finsetSum univ]
  · refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [integral_const_mul]
    let k : Fin d → ℕ := fun i ↦ (univ.filter fun l : Fin j ↦ σ l = i).card
    suffices hzero :
        ∫ y : Fin d → ℝ, (∏ i : Fin d, (y i) ^ (k i)) * (g : (Fin d → ℝ) → ℝ) y = 0 by
      rw [hzero, mul_zero]
    have h1_int : Integrable (fun y : Fin d → ℝ ↦ (∏ i : Fin d, (y i) ^ (k i)) *
        (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ : (Fin d → ℝ) → ℝ) y) volume := by
      have hc := (continuous_finsetProd univ fun i _ ↦ (continuous_apply i).pow (k i)).mul
        (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ).continuous
      exact hc.integrable_of_hasCompactSupport
        (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ).hasCompactSupport.mul_left
    have h2_int : Integrable (fun y : Fin d → ℝ ↦ (∏ i : Fin d, (y i) ^ (k i)) *
        (scaledTestFunction s 0 (dyadScale_pos n) ρ : (Fin d → ℝ) → ℝ) y) volume := by
      have hc := (continuous_finsetProd univ fun i _ ↦ (continuous_apply i).pow (k i)).mul
        (scaledTestFunction s 0 (dyadScale_pos n) ρ).continuous
      exact hc.integrable_of_hasCompactSupport
        (scaledTestFunction s 0 (dyadScale_pos n) ρ).hasCompactSupport.mul_left
    have hgsub :
        (fun y : Fin d → ℝ ↦ (∏ i : Fin d, (y i) ^ (k i)) * (g : (Fin d → ℝ) → ℝ) y) =
        fun y : Fin d → ℝ ↦
          (∏ i : Fin d, (y i) ^ (k i)) *
            (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ : (Fin d → ℝ) → ℝ) y -
          (∏ i : Fin d, (y i) ^ (k i)) *
            (scaledTestFunction s 0 (dyadScale_pos n) ρ : (Fin d → ℝ) → ℝ) y := by
      ext y; change _ * ((_ : ℝ) - _) = _; ring
    rw [hgsub, integral_sub h1_int h2_int,
      integral_monomial_mul_scaledTestFunction, integral_monomial_mul_scaledTestFunction]
    by_cases hk0 : k = 0
    · rw [hk0]; simp [hρ_int]
    · have hkM : ∀ i : Fin d, k i ≤ M := fun i ↦ by
        have hle : k i ≤ j := by
          simpa [k] using Finset.card_filter_le (univ : Finset (Fin j)) (fun l ↦ σ l = i)
        exact hle.trans hj
      rw [hρ_mom k hk0 hkM]; ring
  · intro σ _
    have hcont : Continuous (fun y : Fin d → ℝ ↦
        ((-1 : ℝ) ^ j * A (fun l ↦ Pi.single (σ l) (1 : ℝ))) *
          ((∏ i : Fin d, (y i) ^ ((univ.filter fun l : Fin j ↦ σ l = i).card)) *
            (g : (Fin d → ℝ) → ℝ) y)) :=
      continuous_const.mul ((continuous_finsetProd univ fun i _ ↦
        (continuous_apply i).pow _).mul g.continuous)
    exact hcont.integrable_of_hasCompactSupport (g.hasCompactSupport.mul_left.mul_left)

private lemma convTest_diff_eq_taylor_remainder {d M : ℕ} {s : Fin d → ℕ}
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_int : ∫ z : Fin d → ℝ, (ρ : (Fin d → ℝ) → ℝ) z = 1)
    (hρ_mom : ∀ k : Fin d → ℕ, k ≠ 0 → (∀ i : Fin d, k i ≤ M) →
      ∫ z : Fin d → ℝ, (∏ i : Fin d, (z i) ^ (k i)) * (ρ : (Fin d → ℝ) → ℝ) z = 0)
    (n : ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M)
    (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (x : Fin d → ℝ) :
    convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
        scaledTestFunction s 0 (dyadScale_pos n) ρ) ψ x =
      ((Nat.factorial (m - 1) : ℝ)⁻¹) * ∫ y : Fin d → ℝ,
        ((scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
          scaledTestFunction s 0 (dyadScale_pos n) ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
          (Fin d → ℝ) → ℝ) y *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) *
          iteratedFDeriv ℝ m (ψ : (Fin d → ℝ) → ℝ) (x - t • y) (fun _ ↦ -y) := by
  let g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) :=
    scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ - scaledTestFunction s 0 (dyadScale_pos n) ρ
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have htaylor : ∀ y : Fin d → ℝ, ψ (x - y) =
      (∑ j ∈ Finset.range (k + 1),
        (Nat.factorial j : ℝ)⁻¹ * iteratedFDeriv ℝ j (ψ : (Fin d → ℝ) → ℝ) x (fun _ ↦ -y)) +
      (Nat.factorial k : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ k *
        iteratedFDeriv ℝ (k + 1) (ψ : (Fin d → ℝ) → ℝ) (x - t • y) (fun _ ↦ -y) := fun y ↦ by
    have ht := map_add_eq_sum_add_integral_iteratedFDeriv (f := (ψ : (Fin d → ℝ) → ℝ))
      (x := x) (y := -y) (n := k) (fun t _ ↦ ψ.contDiff.contDiffAt.of_le (by simp))
    simpa [smul_eq_mul, smul_neg, sub_eq_add_neg] using ht
  have hsum_int : ∀ j ∈ Finset.range (k + 1),
      Integrable (fun y : Fin d → ℝ ↦ (g : (Fin d → ℝ) → ℝ) y *
        ((Nat.factorial j : ℝ)⁻¹ *
          iteratedFDeriv ℝ j (ψ : (Fin d → ℝ) → ℝ) x (fun _ ↦ -y))) volume := by
    intro j _
    have hcont : Continuous (fun y : Fin d → ℝ ↦
        iteratedFDeriv ℝ j (ψ : (Fin d → ℝ) → ℝ) x (fun _ ↦ -y)) :=
      (iteratedFDeriv ℝ j (ψ : (Fin d → ℝ) → ℝ) x).cont.comp
        (continuous_pi fun _ ↦ continuous_neg)
    exact (g.continuous.mul (continuous_const.mul hcont)).integrable_of_hasCompactSupport
      g.hasCompactSupport.mul_right
  have hrem_int : Integrable (fun y : Fin d → ℝ ↦ (g : (Fin d → ℝ) → ℝ) y *
      ((Nat.factorial k : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ k *
        iteratedFDeriv ℝ (k + 1) (ψ : (Fin d → ℝ) → ℝ) (x - t • y) (fun _ ↦ -y))) volume := by
    have htot_int :
        Integrable (fun y : Fin d → ℝ ↦ (g : (Fin d → ℝ) → ℝ) y * ψ (x - y)) volume :=
      (g.continuous.mul
        (ψ.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        g.hasCompactSupport.mul_right
    have hpoly_int : Integrable (fun y : Fin d → ℝ ↦ (g : (Fin d → ℝ) → ℝ) y *
        ∑ j ∈ Finset.range (k + 1), (Nat.factorial j : ℝ)⁻¹ *
          iteratedFDeriv ℝ j (ψ : (Fin d → ℝ) → ℝ) x (fun _ ↦ -y)) volume := by
      have hre : (fun y : Fin d → ℝ ↦ (g : (Fin d → ℝ) → ℝ) y *
          ∑ j ∈ Finset.range (k + 1), (Nat.factorial j : ℝ)⁻¹ *
            iteratedFDeriv ℝ j (ψ : (Fin d → ℝ) → ℝ) x (fun _ ↦ -y)) =
          fun y : Fin d → ℝ ↦ ∑ j ∈ Finset.range (k + 1), (g : (Fin d → ℝ) → ℝ) y *
            ((Nat.factorial j : ℝ)⁻¹ *
              iteratedFDeriv ℝ j (ψ : (Fin d → ℝ) → ℝ) x (fun _ ↦ -y)) := by
        ext y; exact Finset.mul_sum _ _ _
      rw [hre]; exact integrable_finsetSum _ hsum_int
    refine (htot_int.sub hpoly_int).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.sub_apply]; rw [htaylor y]; ring
  rw [convTest_apply]
  have hsplit : (fun y : Fin d → ℝ ↦ (g : (Fin d → ℝ) → ℝ) y * ψ (x - y)) =
      fun y : Fin d → ℝ ↦
        (∑ j ∈ Finset.range (k + 1), (g : (Fin d → ℝ) → ℝ) y *
          ((Nat.factorial j : ℝ)⁻¹ *
            iteratedFDeriv ℝ j (ψ : (Fin d → ℝ) → ℝ) x (fun _ ↦ -y))) +
        (g : (Fin d → ℝ) → ℝ) y *
          ((Nat.factorial k : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ k *
            iteratedFDeriv ℝ (k + 1) (ψ : (Fin d → ℝ) → ℝ) (x - t • y) (fun _ ↦ -y)) := by
    ext y; rw [htaylor y, mul_add, Finset.mul_sum]
  change ∫ y : Fin d → ℝ, (g : (Fin d → ℝ) → ℝ) y * ψ (x - y) = _
  rw [hsplit, integral_add (integrable_finsetSum _ hsum_int) hrem_int,
    integral_finsetSum _ hsum_int]
  have hpoly_zero : ∑ j ∈ Finset.range (k + 1), ∫ y : Fin d → ℝ, (g : (Fin d → ℝ) → ℝ) y *
      ((Nat.factorial j : ℝ)⁻¹ *
        iteratedFDeriv ℝ j (ψ : (Fin d → ℝ) → ℝ) x (fun _ ↦ -y)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjM : j ≤ M := by
      have hlt : j < k + 1 := mem_range.mp hj
      omega
    have hre : (fun y : Fin d → ℝ ↦ (g : (Fin d → ℝ) → ℝ) y *
        ((Nat.factorial j : ℝ)⁻¹ *
          iteratedFDeriv ℝ j (ψ : (Fin d → ℝ) → ℝ) x (fun _ ↦ -y))) =
        fun y : Fin d → ℝ ↦ (Nat.factorial j : ℝ)⁻¹ *
          ((g : (Fin d → ℝ) → ℝ) y *
            iteratedFDeriv ℝ j (ψ : (Fin d → ℝ) → ℝ) x (fun _ ↦ -y)) := by
      ext y; ring
    rw [hre, integral_const_mul,
      integral_multilinear_mul_diff_zero hρ_int hρ_mom n hjM _, mul_zero]
  rw [hpoly_zero, zero_add, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [Nat.add_sub_cancel, g]; ring

public lemma abs_coord_le_of_scaled_ne_zero {d : ℕ} {s : Fin d → ℕ}
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_supp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1)
    {lam : ℝ} {hlam : 0 < lam} {y : Fin d → ℝ}
    (hne : scaledTestFunction s 0 hlam ρ y ≠ 0) (i : Fin d) :
    |y i| ≤ lam ^ s i := by
  rw [scaledTestFunction_apply, sub_zero] at hne
  have hmem := hρ_supp (subset_tsupport (ρ : (Fin d → ℝ) → ℝ) (right_ne_zero_of_mul hne))
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hi : |lam ^ (-(s i : ℤ)) * y i| ≤ 1 := by
    simpa [scalingInvApply_apply, Real.norm_eq_abs] using
      (norm_le_pi_norm (scalingInvApply s lam y) i).trans hmem
  rw [abs_mul, abs_of_pos (zpow_pos hlam _), zpow_neg, zpow_natCast] at hi
  have hpos : 0 < lam ^ s i := pow_pos hlam _
  calc |y i| = lam ^ s i * ((lam ^ s i)⁻¹ * |y i|) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    _ ≤ lam ^ s i * 1 := mul_le_mul_of_nonneg_left hi hpos.le
    _ = lam ^ s i := mul_one _

private lemma abs_coord_le_of_diff_ne_zero {d : ℕ} {s : Fin d → ℕ}
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_supp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1)
    {n : ℕ} {y : Fin d → ℝ}
    (hne : (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
      scaledTestFunction s 0 (dyadScale_pos n) ρ) y ≠ 0) (i : Fin d) :
    |y i| ≤ dyadScale n ^ s i := by
  by_cases h1 : scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ y ≠ 0
  · exact (abs_coord_le_of_scaled_ne_zero hρ_supp h1 i).trans
      (pow_le_pow_left₀ (dyadScale_pos (n + 1)).le (dyadScale_antitone (Nat.le_succ n)) _)
  · push Not at h1
    have h2 : scaledTestFunction s 0 (dyadScale_pos n) ρ y ≠ 0 := by
      intro hz; apply hne
      change scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ y -
        scaledTestFunction s 0 (dyadScale_pos n) ρ y = 0
      rw [h1, hz, sub_zero]
    exact abs_coord_le_of_scaled_ne_zero hρ_supp h2 i

public lemma norm_le_dyadScale_of_diff_ne_zero {d : ℕ} {s : Fin d → ℕ} (hs : IsScaling s)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_supp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1)
    {n : ℕ} {y : Fin d → ℝ}
    (hne : (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
      scaledTestFunction s 0 (dyadScale_pos n) ρ) y ≠ 0) :
    ‖y‖ ≤ dyadScale n := by
  refine (pi_norm_le_iff_of_nonneg (dyadScale_pos n).le).mpr fun i ↦ ?_
  have hpow : dyadScale n ^ s i ≤ dyadScale n :=
    (pow_le_pow_of_le_one (dyadScale_pos n).le (dyadScale_le_one n) (hs i)).trans_eq (pow_one _)
  simpa [Real.norm_eq_abs] using (abs_coord_le_of_diff_ne_zero hρ_supp hne i).trans hpow

public lemma integral_abs_diff_le {d : ℕ} (s : Fin d → ℕ)
    (ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (n : ℕ) :
    ∫ y : Fin d → ℝ,
      |((scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
        scaledTestFunction s 0 (dyadScale_pos n) ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
        (Fin d → ℝ) → ℝ) y| ≤
      2 * ∫ z : Fin d → ℝ, |(ρ : (Fin d → ℝ) → ℝ) z| := by
  let g₁ := scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ
  let g₂ := scaledTestFunction s 0 (dyadScale_pos n) ρ
  have hi1 : Integrable (fun y : Fin d → ℝ ↦ |(g₁ : (Fin d → ℝ) → ℝ) y|) volume :=
    g₁.continuous.abs.integrable_of_hasCompactSupport g₁.hasCompactSupport.abs
  have hi2 : Integrable (fun y : Fin d → ℝ ↦ |(g₂ : (Fin d → ℝ) → ℝ) y|) volume :=
    g₂.continuous.abs.integrable_of_hasCompactSupport g₂.hasCompactSupport.abs
  have hid :
      Integrable (fun y : Fin d → ℝ ↦ |(g₁ - g₂ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) y|) volume :=
    (g₁ - g₂).continuous.abs.integrable_of_hasCompactSupport (g₁ - g₂).hasCompactSupport.abs
  calc ∫ y : Fin d → ℝ, |(g₁ - g₂ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) y|
      ≤ ∫ y : Fin d → ℝ, (|(g₁ : (Fin d → ℝ) → ℝ) y| + |(g₂ : (Fin d → ℝ) → ℝ) y|) :=
        integral_mono hid (hi1.add hi2) fun y ↦ abs_sub _ _
    _ = (∫ y : Fin d → ℝ, |(g₁ : (Fin d → ℝ) → ℝ) y|) +
        (∫ y : Fin d → ℝ, |(g₂ : (Fin d → ℝ) → ℝ) y|) := integral_add hi1 hi2
    _ = 2 * ∫ z : Fin d → ℝ, |(ρ : (Fin d → ℝ) → ℝ) z| := by
        rw [integral_abs_scaledTestFunction, integral_abs_scaledTestFunction]; ring

private lemma continuous_taylor_remainder_inner {d : ℕ} (m : ℕ)
    (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (x : Fin d → ℝ) :
    Continuous (fun y : Fin d → ℝ ↦
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) *
        iteratedFDeriv ℝ m (ψ : (Fin d → ℝ) → ℝ) (x - t • y) (fun _ ↦ -y)) := by
  have hD : Continuous (fun p : (Fin d → ℝ) × ℝ ↦
      iteratedFDeriv ℝ m (ψ : (Fin d → ℝ) → ℝ) (x - p.2 • p.1)) :=
    (ψ.contDiff.continuous_iteratedFDeriv (m := m) (by simp)).comp
      (continuous_const.sub (continuous_snd.smul continuous_fst))
  have hpair : Continuous (fun p : (Fin d → ℝ) × ℝ ↦
      iteratedFDeriv ℝ m (ψ : (Fin d → ℝ) → ℝ) (x - p.2 • p.1) (fun _ ↦ -p.1)) :=
    continuous_eval.comp (hD.prodMk (continuous_pi fun _ ↦ continuous_fst.neg))
  have hcont2 : Continuous (Function.uncurry fun (y : Fin d → ℝ) (t : ℝ) ↦
      (1 - t) ^ (m - 1) *
        iteratedFDeriv ℝ m (ψ : (Fin d → ℝ) → ℝ) (x - t • y) (fun _ ↦ -y)) :=
    ((continuous_const.sub continuous_snd).pow (m - 1)).mul hpair
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 0 1

private lemma abs_convTest_diff_le_of_pointwise {d M m : ℕ} {s : Fin d → ℕ}
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_int : ∫ z : Fin d → ℝ, (ρ : (Fin d → ℝ) → ℝ) z = 1)
    (hρ_mom : ∀ k : Fin d → ℕ, k ≠ 0 → (∀ i : Fin d, k i ≤ M) →
      ∫ z : Fin d → ℝ, (∏ i : Fin d, (z i) ^ (k i)) * (ρ : (Fin d → ℝ) → ℝ) z = 0)
    (hm1 : 1 ≤ m) (hmM : m ≤ M) (n : ℕ) (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (x : Fin d → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hpt : ∀ y : Fin d → ℝ,
      (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
        scaledTestFunction s 0 (dyadScale_pos n) ρ) y ≠ 0 →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        |iteratedFDeriv ℝ m (ψ : (Fin d → ℝ) → ℝ) (x - t • y) (fun _ ↦ -y)| ≤ K) :
    |convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
        scaledTestFunction s 0 (dyadScale_pos n) ρ) ψ x| ≤
      ((Nat.factorial (m - 1) : ℝ)⁻¹ * (2 * ∫ u : Fin d → ℝ, |(ρ : (Fin d → ℝ) → ℝ) u|)) *
        K := by
  let g : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) :=
    scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ - scaledTestFunction s 0 (dyadScale_pos n) ρ
  rw [convTest_diff_eq_taylor_remainder hρ_int hρ_mom n hm1 hmM ψ x, abs_mul,
    abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
  have hpt_int : ∀ y : Fin d → ℝ,
      |(g : (Fin d → ℝ) → ℝ) y * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) *
          iteratedFDeriv ℝ m (ψ : (Fin d → ℝ) → ℝ) (x - t • y) (fun _ ↦ -y)| ≤
        |(g : (Fin d → ℝ) → ℝ) y| * K := fun y ↦ by
    by_cases hgy : (g : (Fin d → ℝ) → ℝ) y = 0
    · simp [hgy]
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hint_bd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖(1 - t) ^ (m - 1) *
            iteratedFDeriv ℝ m (ψ : (Fin d → ℝ) → ℝ) (x - t • y) (fun _ ↦ -y)‖ ≤ K := by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        have h1t : |(1 - t) ^ (m - 1)| ≤ 1 := by
          rw [abs_pow, abs_of_nonneg (by linarith [ht.2])]
          exact pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
        rw [Real.norm_eq_abs, abs_mul]
        calc |(1 - t) ^ (m - 1)| *
              |iteratedFDeriv ℝ m (ψ : (Fin d → ℝ) → ℝ) (x - t • y) (fun _ ↦ -y)|
            ≤ 1 * K := mul_le_mul h1t (hpt y hgy t ht) (abs_nonneg _) zero_le_one
          _ = K := one_mul _
      have hnb := intervalIntegral.norm_integral_le_of_norm_le_const hint_bd
      simpa [Real.norm_eq_abs] using hnb
  have h1_int : Integrable (fun y : Fin d → ℝ ↦ |(g : (Fin d → ℝ) → ℝ) y *
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) *
        iteratedFDeriv ℝ m (ψ : (Fin d → ℝ) → ℝ) (x - t • y) (fun _ ↦ -y)|) volume :=
    (g.continuous.mul (continuous_taylor_remainder_inner m ψ x)).abs.integrable_of_hasCompactSupport
      g.hasCompactSupport.mul_right.abs
  have h2_int : Integrable (fun y : Fin d → ℝ ↦ |(g : (Fin d → ℝ) → ℝ) y| * K) volume :=
    (g.continuous.abs.integrable_of_hasCompactSupport g.hasCompactSupport.abs).mul_const _
  have hI : |∫ y : Fin d → ℝ, (g : (Fin d → ℝ) → ℝ) y *
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) *
        iteratedFDeriv ℝ m (ψ : (Fin d → ℝ) → ℝ) (x - t • y) (fun _ ↦ -y)| ≤
      (2 * ∫ u : Fin d → ℝ, |(ρ : (Fin d → ℝ) → ℝ) u|) * K := by
    calc _ ≤ ∫ y : Fin d → ℝ, |(g : (Fin d → ℝ) → ℝ) y *
            ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) *
              iteratedFDeriv ℝ m (ψ : (Fin d → ℝ) → ℝ) (x - t • y) (fun _ ↦ -y)| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ y : Fin d → ℝ, |(g : (Fin d → ℝ) → ℝ) y| * K := integral_mono h1_int h2_int hpt_int
      _ = (∫ y : Fin d → ℝ, |(g : (Fin d → ℝ) → ℝ) y|) * K := integral_mul_const _ _
      _ ≤ (2 * ∫ u : Fin d → ℝ, |(ρ : (Fin d → ℝ) → ℝ) u|) * K :=
          mul_le_mul_of_nonneg_right (integral_abs_diff_le s ρ n) hK
  calc ((Nat.factorial (m - 1) : ℝ)⁻¹) * |∫ y : Fin d → ℝ, (g : (Fin d → ℝ) → ℝ) y *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) *
          iteratedFDeriv ℝ m (ψ : (Fin d → ℝ) → ℝ) (x - t • y) (fun _ ↦ -y)|
      ≤ ((Nat.factorial (m - 1) : ℝ)⁻¹) *
          ((2 * ∫ u : Fin d → ℝ, |(ρ : (Fin d → ℝ) → ℝ) u|) * K) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = ((Nat.factorial (m - 1) : ℝ)⁻¹ * (2 * ∫ u : Fin d → ℝ, |(ρ : (Fin d → ℝ) → ℝ) u|)) *
          K := by ring

public lemma abs_convTest_diff_le_of_iteratedFDeriv_le {d M : ℕ} {s : Fin d → ℕ}
    (hs : IsScaling s) {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_supp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1)
    (hρ_int : ∫ z : Fin d → ℝ, (ρ : (Fin d → ℝ) → ℝ) z = 1)
    (hρ_mom : ∀ k : Fin d → ℕ, k ≠ 0 → (∀ i : Fin d, k i ≤ M) →
      ∫ z : Fin d → ℝ, (∏ i : Fin d, (z i) ^ (k i)) * (ρ : (Fin d → ℝ) → ℝ) z = 0)
    (hM1 : 1 ≤ M) (n : ℕ) (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hψB : ∀ w : Fin d → ℝ, ‖iteratedFDeriv ℝ M (ψ : (Fin d → ℝ) → ℝ) w‖ ≤ B)
    (x : Fin d → ℝ) :
    |convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
        scaledTestFunction s 0 (dyadScale_pos n) ρ) ψ x| ≤
      ((Nat.factorial (M - 1) : ℝ)⁻¹ * (2 * ∫ z : Fin d → ℝ, |(ρ : (Fin d → ℝ) → ℝ) z|)) *
        dyadScale n ^ M * B := by
  have hK : 0 ≤ dyadScale n ^ M * B := mul_nonneg (pow_nonneg (dyadScale_pos n).le _) hB
  have hmain := abs_convTest_diff_le_of_pointwise hρ_int hρ_mom hM1 le_rfl n ψ x hK
    fun y hgy t _ ↦ by
      have hy_le : ‖-y‖ ≤ dyadScale n := by
        rw [norm_neg]; exact norm_le_dyadScale_of_diff_ne_zero hs hρ_supp hgy
      have h1 := (iteratedFDeriv ℝ M (ψ : (Fin d → ℝ) → ℝ) (x - t • y)).le_opNorm_mul_pow_of_le
        (m := fun _ : Fin M ↦ -y)
        ((pi_norm_le_iff_of_nonneg (dyadScale_pos n).le).mpr fun _ ↦ hy_le)
      rw [Real.norm_eq_abs] at h1
      calc |iteratedFDeriv ℝ M (ψ : (Fin d → ℝ) → ℝ) (x - t • y) (fun _ ↦ -y)|
          ≤ B * dyadScale n ^ M :=
            h1.trans (mul_le_mul_of_nonneg_right (hψB _) (pow_nonneg (dyadScale_pos n).le _))
        _ = dyadScale n ^ M * B := mul_comm _ _
  exact hmain.trans_eq (by ring)

private lemma iteratedFDeriv_scaledTestFunction_apply {d : ℕ} (s : Fin d → ℕ)
    (z : Fin d → ℝ) {lam : ℝ} (hlam : 0 < lam) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (m : ℕ) (w v : Fin d → ℝ) :
    iteratedFDeriv ℝ m (scaledTestFunction s z hlam φ : (Fin d → ℝ) → ℝ) w (fun _ ↦ v) =
      lam ^ (-(scalingDim s : ℤ)) *
        iteratedFDeriv ℝ m (φ : (Fin d → ℝ) → ℝ) (scalingInvApply s lam (w - z))
          (fun _ ↦ scalingInvApply s lam v) := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := (scalingInvCLE' s hlam).toContinuousLinearMap
  have hfun : (scaledTestFunction s z hlam φ : (Fin d → ℝ) → ℝ) =
      lam ^ (-(scalingDim s : ℤ)) •
        (fun u : Fin d → ℝ ↦ ((φ : (Fin d → ℝ) → ℝ) ∘ L) (u - z)) := by
    ext u
    simp only [scaledTestFunction_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      L, ContinuousLinearEquiv.coe_coe, scalingInvCLE']
    rfl
  rw [hfun, iteratedFDeriv_const_smul_apply, smul_apply, smul_eq_mul,
    iteratedFDeriv_comp_sub, L.iteratedFDeriv_comp_right φ.contDiff _ (by simp)]
  · rfl
  · exact (φ.contDiff.comp (L.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffAt.of_le
      (by simp)

public lemma abs_convTest_diff_scaledTestFunction_le {d M r : ℕ} {s : Fin d → ℕ}
    (hs : IsScaling s) {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_supp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1)
    (hρ_int : ∫ z : Fin d → ℝ, (ρ : (Fin d → ℝ) → ℝ) z = 1)
    (hρ_mom : ∀ k : Fin d → ℕ, k ≠ 0 → (∀ i : Fin d, k i ≤ M) →
      ∫ z : Fin d → ℝ, (∏ i : Fin d, (z i) ^ (k i)) * (ρ : (Fin d → ℝ) → ℝ) z = 0)
    (hr1 : 1 ≤ r) (hrM : r ≤ M) {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hn_le : dyadScale n ≤ lam) (z : Fin d → ℝ) {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hφ : IsUnitBallTestFunction r φ) (x : Fin d → ℝ) :
    |convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
        scaledTestFunction s 0 (dyadScale_pos n) ρ) (scaledTestFunction s z hlam φ) x| ≤
      ((Nat.factorial (r - 1) : ℝ)⁻¹ * (2 * ∫ u : Fin d → ℝ, |(ρ : (Fin d → ℝ) → ℝ) u|)) *
        lam ^ (-(scalingDim s : ℤ)) * (dyadScale n / lam) ^ r := by
  have hratio_pos : 0 < dyadScale n / lam := div_pos (dyadScale_pos n) hlam
  have hratio_le1 : dyadScale n / lam ≤ 1 := (div_le_one hlam).mpr hn_le
  have hK : 0 ≤ lam ^ (-(scalingDim s : ℤ)) * (dyadScale n / lam) ^ r :=
    mul_nonneg (zpow_pos hlam _).le (pow_nonneg hratio_pos.le _)
  have hmain := abs_convTest_diff_le_of_pointwise hρ_int hρ_mom hr1 hrM n
    (scaledTestFunction s z hlam φ) x hK fun y hgy t _ ↦ by
      have hLy : ‖scalingInvApply s lam (-y)‖ ≤ dyadScale n / lam := by
        refine (pi_norm_le_iff_of_nonneg hratio_pos.le).mpr fun i ↦ ?_
        rw [scalingInvApply_apply, Pi.neg_apply, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos (zpow_pos hlam _), zpow_neg, zpow_natCast]
        have hyi : |y i| ≤ dyadScale n ^ s i := abs_coord_le_of_diff_ne_zero hρ_supp hgy i
        have hstep : (lam ^ s i)⁻¹ * |y i| ≤ (dyadScale n / lam) ^ s i := by
          calc (lam ^ s i)⁻¹ * |y i|
              ≤ (lam ^ s i)⁻¹ * dyadScale n ^ s i :=
                mul_le_mul_of_nonneg_left hyi (inv_nonneg.mpr (pow_nonneg hlam.le _))
            _ = (dyadScale n / lam) ^ s i := by rw [div_pow, div_eq_inv_mul]
        exact hstep.trans
          ((pow_le_pow_of_le_one hratio_pos.le hratio_le1 (hs i)).trans_eq (pow_one _))
      rw [iteratedFDeriv_scaledTestFunction_apply, abs_mul, abs_of_pos (zpow_pos hlam _)]
      refine mul_le_mul_of_nonneg_left ?_ (zpow_pos hlam _).le
      have hDφ := hφ.2 r le_rfl (scalingInvApply s lam (x - t • y - z))
      have h1 := (iteratedFDeriv ℝ r (φ : (Fin d → ℝ) → ℝ)
        (scalingInvApply s lam (x - t • y - z))).le_opNorm_mul_pow_of_le
        (m := fun _ : Fin r ↦ scalingInvApply s lam (-y))
        ((pi_norm_le_iff_of_nonneg hratio_pos.le).mpr fun _ ↦ hLy)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hDφ (pow_nonneg hratio_pos.le r))
  exact hmain.trans_eq (by ring)

end TaylorEstimates

end ProbabilityTheory
