module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.SteinTaylor

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Boundary Matching and Smooth $H^k$ Epigraph Extension for Stein's Operator

This module proves quadratic boundary matching `|∂^α (E u)(x) - ∂^α u(x)| ≤ B · δ*(x)^2` across
the Lipschitz graph `{x₂ = φ(x')}` using Taylor expansion at `t₀ = 0`, deduces global `C¹`
regularity of glued derivatives `F_α` for `|α| < k` (`k + 1 ≤ N`), derives distributional weak
derivatives on `univ`, and establishes the smooth $H^k$ epigraph extension theorem
`steinEpigraphExt_smooth_deriv_jet` with purely homogeneous exact-order $L^2$ bounds.
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal

namespace MeasureTheory

section SteinSmoothExtension

private abbrev Euclid2 := EuclideanSpace ℝ (Fin 2)

private theorem lipschitzWith_of_profile {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) : LipschitzWith M.toNNReal φ :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM]
    exact hφ a b

private theorem tangentialCoord_eq (y : Euclid3) :
    PaperLib.Analysis.Sobolev.tangentialCoord y = tangentialCoord y := by
  ext i
  rw [tangentialCoord_apply]
  rfl

private theorem hypograph_eq (φ : Euclid2 → ℝ) :
    PaperLib.Analysis.Sobolev.hypograph φ = hypograph3 φ := by
  ext y
  rw [mem_hypograph3, ← tangentialCoord_eq y]
  rfl

private abbrev steinRegDist' (φ : Euclid2 → ℝ) (M : ℝ) (y : Euclid3) : ℝ :=
  PaperLib.Analysis.Sobolev.steinRegDist φ M.toNNReal y

private theorem steinRegDist'_pos {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) {y : Euclid3} (hy : y ∈ hypograph3 φ) :
    0 < steinRegDist' φ M y :=
  PaperLib.Analysis.Sobolev.steinRegDist_pos (lipschitzWith_of_profile hM.le hφ)
    ((hypograph_eq φ).symm ▸ hy)

private theorem steinRegDist'_le_mul_sub {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) :
    ∃ C > 0, ∀ y ∈ hypograph3 φ, steinRegDist' φ M y ≤ C * (φ (tangentialCoord y) - y 2) := by
  obtain ⟨C, hC, hbd⟩ := PaperLib.Analysis.Sobolev.steinRegDist_le_mul_sub 2 M.toNNReal
  refine ⟨C, hC, fun y hy ↦ ?_⟩
  simpa [steinRegDist', tangentialCoord_eq] using
    hbd (lipschitzWith_of_profile hM.le hφ) y ((hypograph_eq φ).symm ▸ hy)

private theorem exists_boundary_quadratic_match {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (N : ℕ) (α : Fin 3 → ℕ)
    (hαN : multiIndexAbs α + 1 ≤ N) {u : Euclid3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hsupp : HasCompactSupport u) :
    ∃ B ≥ 0, ∀ x ∈ hypograph3 φ,
      |multiIndexPartialDeriv α (steinEpigraphExt φ M N u) x - multiIndexPartialDeriv α u x| ≤
        B * (steinRegDist' φ M x) ^ 2 := by
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := exists_bound_steinMomentKernel N
  obtain ⟨L, hLv, hLeq⟩ := exists_steinDerivTerms α
  have hsup : ∀ η : Fin 3 → ℕ, ∃ S ≥ 0, ∀ z : Euclid3, |multiIndexPartialDeriv η u z| ≤ S := by
    intro η
    obtain ⟨S, hS⟩ :=
      (contDiff_multiIndexPartialDeriv η hu).continuous.bounded_above_of_compact_support
        (hasCompactSupport_multiIndexPartialDeriv η hsupp)
    refine ⟨max S 0, le_max_right _ _, fun z ↦ ?_⟩
    have hz : |multiIndexPartialDeriv η u z| ≤ S := by simpa [Real.norm_eq_abs] using hS z
    exact hz.trans (le_max_left _ _)
  have hlead_bd : ∃ B₀ ≥ 0, ∀ x ∈ hypograph3 φ,
      |(∫ t : ℝ, multiIndexPartialDeriv α u (steinReflectMap φ M t x) * steinMomentKernel N t) -
        multiIndexPartialDeriv α u x| ≤ B₀ * (steinRegDist' φ M x) ^ 2 := by
    obtain ⟨S₂, hS₂, hbd₂⟩ := hsup (α + 2 • unitMultiIndex 2)
    refine ⟨4 * Mψ * S₂, by positivity, fun x hx ↦ ?_⟩
    have hδpos := steinRegDist'_pos hM hφ hx
    let g : ℝ → ℝ := fun s ↦ multiIndexPartialDeriv α u (steinReflectMap φ M s x)
    have hg : ContDiff ℝ ∞ g :=
      (contDiff_multiIndexPartialDeriv α hu).comp (contDiff_steinReflectMap_t x)
    let R : ℝ → ℝ := fun t ↦
      ∫ s in Icc (0 : ℝ) t, ((t - s) ^ 1 / (Nat.factorial 1 : ℝ)) * iteratedDeriv 2 g s
    have hdecomp : ∀ t ∈ Icc (1 : ℝ) 2,
        g t * steinMomentKernel N t =
          g 0 * steinMomentKernel N t +
          iteratedDeriv 1 g 0 * (t * steinMomentKernel N t) +
          R t * steinMomentKernel N t := by
      intro t ht
      have htay := taylor_integral_remainder_smooth hg (by linarith [ht.1] : (0 : ℝ) ≤ t) 1
      have hRt : R t = ∫ s in Icc (0 : ℝ) t, (t - s) * iteratedDeriv (1 + 1) g s := by
        simp [R]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one, div_one, pow_zero, pow_one, sub_zero,
        iteratedDeriv_zero] at htay
      rw [htay, ← hRt]; ring
    have hR_int : IntegrableOn (fun t : ℝ ↦ R t * steinMomentKernel N t)
        (Icc (1 : ℝ) 2) volume := by
      have h1 : IntegrableOn (fun t : ℝ ↦ g t * steinMomentKernel N t) (Icc (1 : ℝ) 2) volume :=
        (hg.continuous.mul (contDiff_steinMomentKernel N).continuous).continuousOn
          |>.integrableOn_compact isCompact_Icc
      have h2 : IntegrableOn (fun t : ℝ ↦ g 0 * steinMomentKernel N t +
          iteratedDeriv 1 g 0 * (t * steinMomentKernel N t)) (Icc (1 : ℝ) 2) volume :=
        ((continuous_const.mul (contDiff_steinMomentKernel N).continuous).add
          (continuous_const.mul (continuous_id.mul
            (contDiff_steinMomentKernel N).continuous))).continuousOn.integrableOn_compact
              isCompact_Icc
      refine (h1.sub h2).congr_fun (fun t ht ↦ ?_) measurableSet_Icc
      simp only [Pi.sub_apply]
      linarith [hdecomp t ht]
    have hsub_eq : (∫ t : ℝ, g t * steinMomentKernel N t) - g 0 =
        ∫ t in Icc (1 : ℝ) 2, R t * steinMomentKernel N t := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (1 : ℝ) 2) fun t ht ↦ by
          have h0 : steinMomentKernel N t = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              ht (Ioo_subset_Icc_self (tsupport_steinMomentKernel_subset N hm))
          simp [h0]]
      rw [setIntegral_congr_fun measurableSet_Icc hdecomp]
      have ha : IntegrableOn (fun t : ℝ ↦ g 0 * steinMomentKernel N t) (Icc (1 : ℝ) 2) volume :=
        (continuous_const.mul (contDiff_steinMomentKernel N).continuous).continuousOn
          |>.integrableOn_compact isCompact_Icc
      have hb : IntegrableOn (fun t : ℝ ↦ iteratedDeriv 1 g 0 * (t * steinMomentKernel N t))
          (Icc (1 : ℝ) 2) volume :=
        (continuous_const.mul (continuous_id.mul
          (contDiff_steinMomentKernel N).continuous)).continuousOn.integrableOn_compact
            isCompact_Icc
      have hab : IntegrableOn (fun t : ℝ ↦ g 0 * steinMomentKernel N t +
          iteratedDeriv 1 g 0 * (t * steinMomentKernel N t)) (Icc (1 : ℝ) 2) volume := ha.add hb
      rw [integral_add hab hR_int, integral_add ha hb,
        integral_const_mul, integral_const_mul,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          exact image_eq_zero_of_notMem_tsupport fun hm ↦
            ht (Ioo_subset_Icc_self (tsupport_steinMomentKernel_subset N hm)),
        integral_steinMomentKernel N, mul_one,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          have h0 : steinMomentKernel N t = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              ht (Ioo_subset_Icc_self (tsupport_steinMomentKernel_subset N hm))
          simp [h0]]
      have h1_zero : ∫ t : ℝ, t * steinMomentKernel N t = 0 := by
        simpa [pow_one] using integral_pow_mul_steinMomentKernel N 1 le_rfl (by omega)
      rw [h1_zero, mul_zero, add_zero, add_sub_cancel_left]
    have hg0 : g 0 = multiIndexPartialDeriv α u x := by simp [g]
    rw [← hg0, hsub_eq]
    have hvol : (volume (Icc (1 : ℝ) 2)).toReal = 1 := by rw [Real.volume_Icc]; norm_num
    calc |∫ t in Icc (1 : ℝ) 2, R t * steinMomentKernel N t|
        ≤ ∫ t in Icc (1 : ℝ) 2, |R t * steinMomentKernel N t| := abs_integral_le_integral_abs
      _ ≤ ∫ _t in Icc (1 : ℝ) 2, (4 * Mψ * S₂) * (steinRegDist' φ M x) ^ 2 := by
          refine setIntegral_mono_on hR_int.abs
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Icc fun t ht ↦ ?_
          have hR_le : |R t| ≤ 4 * S₂ * (steinRegDist' φ M x) ^ 2 := by
            have hderiv2 : ∀ s : ℝ, |iteratedDeriv 2 g s| ≤
                (steinRegDist' φ M x) ^ 2 * S₂ := by
              intro s
              rw [iteratedDeriv_comp_steinReflectMap x (contDiff_multiIndexPartialDeriv α hu) 2 s,
                ← multiIndexPartialDeriv_add_on isOpen_univ (2 • unitMultiIndex 2) α hu.contDiffOn
                  (mem_univ _), add_comm, abs_mul]
              change _ * _ ≤ (steinRegDist' φ M x) ^ 2 * S₂
              rw [abs_of_nonneg (sq_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hbd₂ _) (sq_nonneg _)
            have hint_R : IntegrableOn
                (fun s : ℝ ↦ |((t - s) ^ 1 / (Nat.factorial 1 : ℝ)) * iteratedDeriv 2 g s|)
                (Icc (0 : ℝ) t) volume :=
              ((((continuous_const.sub continuous_id).pow 1).div_const _).mul
                (hg.continuous_iteratedDeriv 2 (by simp))).abs.continuousOn.integrableOn_compact
                  isCompact_Icc
            calc |R t|
                ≤ ∫ s in Icc (0 : ℝ) t,
                    |((t - s) ^ 1 / (Nat.factorial 1 : ℝ)) * iteratedDeriv 2 g s| :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _s in Icc (0 : ℝ) t, 2 * ((steinRegDist' φ M x) ^ 2 * S₂) := by
                  refine setIntegral_mono_on hint_R
                    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                    measurableSet_Icc fun s hs ↦ ?_
                  rw [abs_mul, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
                    abs_of_nonneg (by linarith [hs.2])]
                  exact mul_le_mul (by linarith [ht.2, hs.1]) (hderiv2 s) (abs_nonneg _)
                    (by norm_num)
              _ = (volume (Icc (0 : ℝ) t)).toReal * (2 * ((steinRegDist' φ M x) ^ 2 * S₂)) := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def]
              _ ≤ 2 * (2 * ((steinRegDist' φ M x) ^ 2 * S₂)) := by
                  have hvt : (volume (Icc (0 : ℝ) t)).toReal ≤ 2 := by
                    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [ht.1])]
                    linarith [ht.2]
                  exact mul_le_mul_of_nonneg_right hvt (by positivity)
              _ = 4 * S₂ * (steinRegDist' φ M x) ^ 2 := by ring
          rw [abs_mul]
          calc |R t| * |steinMomentKernel N t|
              ≤ (4 * S₂ * (steinRegDist' φ M x) ^ 2) * Mψ :=
                mul_le_mul hR_le (hMψ t) (abs_nonneg _) (by positivity)
            _ = (4 * Mψ * S₂) * (steinRegDist' φ M x) ^ 2 := by ring
      _ = (4 * Mψ * S₂) * (steinRegDist' φ M x) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol, one_mul]
  have hterm_bd : ∀ τ ∈ L, ∃ Bτ ≥ 0, ∀ x ∈ hypograph3 φ,
      |∫ t : ℝ, τ.eval φ M u t x * steinMomentKernel N t| ≤ Bτ * (steinRegDist' φ M x) ^ 2 := by
    intro τ hτ
    rcases SteinDerivTerm.validFor_iff.mp (hLv τ hτ) with ⟨hr1, _, hge, hsum, hrle⟩
    obtain ⟨Cδ, hCδ, hbdδ⟩ := exists_steinRegDist_listProd_bound hM hφ τ.γs hge
    let d : ℕ := τ.excess
    obtain ⟨S, hS, hbdS⟩ := hsup (τ.β + (d + 2) • unitMultiIndex 2)
    refine ⟨Cδ * (2 : ℝ) ^ (τ.r + d + 2) * Mψ * S, by positivity, fun x hx ↦ ?_⟩
    have hδpos := steinRegDist'_pos hM hφ hx
    let P : ℝ := (τ.γs.map fun γ ↦ multiIndexPartialDeriv γ (steinRegDist' φ M) x).prod
    have hPd : (steinRegDist' φ M x) ^ d * |P| ≤ Cδ := by
      simpa [d, SteinDerivTerm.excess_def] using hbdδ x hx
    let g : ℝ → ℝ := fun s ↦ multiIndexPartialDeriv τ.β u (steinReflectMap φ M s x)
    have hg : ContDiff ℝ ∞ g :=
      (contDiff_multiIndexPartialDeriv τ.β hu).comp (contDiff_steinReflectMap_t x)
    let R : ℝ → ℝ := fun t ↦
      ∫ s in Icc (0 : ℝ) t,
        ((t - s) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) * iteratedDeriv (d + 2) g s
    have hdecomp : ∀ t ∈ Icc (1 : ℝ) 2,
        t ^ τ.r * g t * steinMomentKernel N t =
          (∑ j ∈ Finset.range (d + 2),
            (iteratedDeriv j g 0 / (Nat.factorial j : ℝ)) *
              (t ^ (τ.r + j) * steinMomentKernel N t)) +
          t ^ τ.r * R t * steinMomentKernel N t := by
      intro t ht
      have htay := taylor_integral_remainder_smooth hg (by linarith [ht.1] : (0 : ℝ) ≤ t) (d + 1)
      rw [htay, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_zero, pow_add]; ring
    have hpoly_zero : ∀ j ∈ Finset.range (d + 2),
        ∫ t in Icc (1 : ℝ) 2,
          (iteratedDeriv j g 0 / (Nat.factorial j : ℝ)) *
            (t ^ (τ.r + j) * steinMomentKernel N t) = 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [integral_const_mul,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          have h0 : steinMomentKernel N t = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              ht (Ioo_subset_Icc_self (tsupport_steinMomentKernel_subset N hm))
          simp [h0],
        integral_pow_mul_steinMomentKernel N (τ.r + j) (by omega) (by omega), mul_zero]
    have hR_int : IntegrableOn (fun t : ℝ ↦ t ^ τ.r * R t * steinMomentKernel N t)
        (Icc (1 : ℝ) 2) volume := by
      have h1 : IntegrableOn (fun t : ℝ ↦ t ^ τ.r * g t * steinMomentKernel N t)
          (Icc (1 : ℝ) 2) volume :=
        (((continuous_pow τ.r).mul hg.continuous).mul
          (contDiff_steinMomentKernel N).continuous).continuousOn.integrableOn_compact isCompact_Icc
      have h2 : IntegrableOn (fun t : ℝ ↦ ∑ j ∈ Finset.range (d + 2),
          (iteratedDeriv j g 0 / (Nat.factorial j : ℝ)) * (t ^ (τ.r + j) * steinMomentKernel N t))
          (Icc (1 : ℝ) 2) volume :=
        integrable_finsetSum _ fun j _ ↦
          (continuous_const.mul ((continuous_pow (τ.r + j)).mul
            (contDiff_steinMomentKernel N).continuous)).continuousOn.integrableOn_compact
              isCompact_Icc
      refine (h1.sub h2).congr_fun (fun t ht ↦ ?_) measurableSet_Icc
      simp only [Pi.sub_apply]
      linarith [hdecomp t ht]
    have hcancel : ∫ t : ℝ, τ.eval φ M u t x * steinMomentKernel N t =
        P * ∫ t in Icc (1 : ℝ) 2, t ^ τ.r * R t * steinMomentKernel N t := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (1 : ℝ) 2) fun t ht ↦ by
          have h0 : steinMomentKernel N t = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              ht (Ioo_subset_Icc_self (tsupport_steinMomentKernel_subset N hm))
          simp [h0]]
      have hfac : ∀ t : ℝ, τ.eval φ M u t x * steinMomentKernel N t =
          P * (t ^ τ.r * g t * steinMomentKernel N t) := fun t ↦ by
        simp only [SteinDerivTerm.eval_def, P, g]
        change _ = P * (t ^ τ.r * g t * steinMomentKernel N t)
        ring
      simp_rw [hfac]
      rw [integral_const_mul]
      congr 1
      rw [setIntegral_congr_fun measurableSet_Icc hdecomp]
      have hPoly_int : ∀ j ∈ Finset.range (d + 2),
          IntegrableOn (fun t : ℝ ↦ (iteratedDeriv j g 0 / (Nat.factorial j : ℝ)) *
            (t ^ (τ.r + j) * steinMomentKernel N t)) (Icc (1 : ℝ) 2) volume :=
        fun j _ ↦ (continuous_const.mul ((continuous_pow (τ.r + j)).mul
          (contDiff_steinMomentKernel N).continuous)).continuousOn.integrableOn_compact
            isCompact_Icc
      rw [integral_add (integrable_finsetSum _ hPoly_int) hR_int,
        integral_finsetSum _ hPoly_int, Finset.sum_eq_zero hpoly_zero, zero_add]
    rw [hcancel, ← integral_const_mul]
    have hvol : (volume (Icc (1 : ℝ) 2)).toReal = 1 := by rw [Real.volume_Icc]; norm_num
    calc |∫ t in Icc (1 : ℝ) 2, P * (t ^ τ.r * R t * steinMomentKernel N t)|
        ≤ ∫ t in Icc (1 : ℝ) 2, |P * (t ^ τ.r * R t * steinMomentKernel N t)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _t in Icc (1 : ℝ) 2,
            (Cδ * (2 : ℝ) ^ (τ.r + d + 2) * Mψ * S) * (steinRegDist' φ M x) ^ 2 := by
          refine setIntegral_mono_on (hR_int.const_mul P).abs
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Icc fun t ht ↦ ?_
          have hR_le : |R t| ≤ (2 : ℝ) ^ (d + 2) * S * (steinRegDist' φ M x) ^ (d + 2) := by
            have hderiv : ∀ s : ℝ, |iteratedDeriv (d + 2) g s| ≤
                (steinRegDist' φ M x) ^ (d + 2) * S := by
              intro s
              rw [iteratedDeriv_comp_steinReflectMap x (contDiff_multiIndexPartialDeriv τ.β hu)
                (d + 2) s, ← multiIndexPartialDeriv_add_on isOpen_univ ((d + 2) • unitMultiIndex 2)
                τ.β hu.contDiffOn (mem_univ _), add_comm ((d + 2) • unitMultiIndex 2) τ.β, abs_mul]
              change _ * _ ≤ (steinRegDist' φ M x) ^ (d + 2) * S
              rw [abs_of_nonneg (pow_nonneg hδpos.le _)]
              exact mul_le_mul_of_nonneg_left (hbdS _) (pow_nonneg hδpos.le _)
            have hint_R : IntegrableOn
                (fun s : ℝ ↦
                  |((t - s) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) * iteratedDeriv (d + 2) g s|)
                (Icc (0 : ℝ) t) volume :=
              ((((continuous_const.sub continuous_id).pow (d + 1)).div_const _).mul
                (hg.continuous_iteratedDeriv (d + 2) (by simp))).abs.continuousOn
                |>.integrableOn_compact isCompact_Icc
            calc |R t|
                ≤ ∫ s in Icc (0 : ℝ) t,
                    |((t - s) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) *
                      iteratedDeriv (d + 2) g s| :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _s in Icc (0 : ℝ) t,
                    (2 : ℝ) ^ (d + 1) * ((steinRegDist' φ M x) ^ (d + 2) * S) := by
                  refine setIntegral_mono_on hint_R
                    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                    measurableSet_Icc fun s hs ↦ ?_
                  rw [abs_mul]
                  have hfac1 : |(t - s) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)| ≤
                      (2 : ℝ) ^ (d + 1) := by
                    have hts_nn : 0 ≤ t - s := by linarith [hs.2]
                    have hfac_ge : (1 : ℝ) ≤ (Nat.factorial (d + 1) : ℝ) := by
                      exact_mod_cast Nat.factorial_pos (d + 1)
                    rw [abs_of_nonneg (div_nonneg (pow_nonneg hts_nn _) (by positivity))]
                    calc (t - s) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)
                        ≤ (t - s) ^ (d + 1) / 1 :=
                          div_le_div_of_nonneg_left (pow_nonneg hts_nn _) zero_lt_one hfac_ge
                      _ = (t - s) ^ (d + 1) := div_one _
                      _ ≤ (2 : ℝ) ^ (d + 1) :=
                          pow_le_pow_left₀ hts_nn (by linarith [ht.2, hs.1]) _
                  exact mul_le_mul hfac1 (hderiv s) (abs_nonneg _) (by positivity)
              _ = (volume (Icc (0 : ℝ) t)).toReal *
                    ((2 : ℝ) ^ (d + 1) * ((steinRegDist' φ M x) ^ (d + 2) * S)) := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def]
              _ ≤ 2 * ((2 : ℝ) ^ (d + 1) * ((steinRegDist' φ M x) ^ (d + 2) * S)) := by
                  have hvt : (volume (Icc (0 : ℝ) t)).toReal ≤ 2 := by
                    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [ht.1])]
                    linarith [ht.2]
                  exact mul_le_mul_of_nonneg_right hvt (by positivity)
              _ = (2 : ℝ) ^ (d + 2) * S * (steinRegDist' φ M x) ^ (d + 2) := by
                  rw [pow_succ]; ring
          have ht_pow : |t ^ τ.r| ≤ (2 : ℝ) ^ τ.r := by
            rw [abs_of_nonneg (pow_nonneg (by linarith [ht.1]) _)]
            exact pow_le_pow_left₀ (by linarith [ht.1]) ht.2 τ.r
          rw [abs_mul, abs_mul, abs_mul]
          have hP_R : |P| * |R t| ≤
              Cδ * (2 : ℝ) ^ (d + 2) * S * (steinRegDist' φ M x) ^ 2 := by
            calc |P| * |R t|
                ≤ |P| * ((2 : ℝ) ^ (d + 2) * S * (steinRegDist' φ M x) ^ (d + 2)) :=
                  mul_le_mul_of_nonneg_left hR_le (abs_nonneg P)
              _ = ((steinRegDist' φ M x) ^ d * |P|) *
                    ((2 : ℝ) ^ (d + 2) * S * (steinRegDist' φ M x) ^ 2) := by
                  rw [pow_add]; ring
              _ ≤ Cδ * ((2 : ℝ) ^ (d + 2) * S * (steinRegDist' φ M x) ^ 2) :=
                  mul_le_mul_of_nonneg_right hPd (by positivity)
              _ = Cδ * (2 : ℝ) ^ (d + 2) * S * (steinRegDist' φ M x) ^ 2 := by ring
          calc |P| * (|t ^ τ.r| * |R t| * |steinMomentKernel N t|)
              = (|P| * |R t|) * (|t ^ τ.r| * |steinMomentKernel N t|) := by ring
            _ ≤ (Cδ * (2 : ℝ) ^ (d + 2) * S * (steinRegDist' φ M x) ^ 2) *
                  ((2 : ℝ) ^ τ.r * Mψ) :=
                mul_le_mul hP_R (mul_le_mul ht_pow (hMψ t) (abs_nonneg _) (by positivity))
                  (by positivity) (by positivity)
            _ = (Cδ * (2 : ℝ) ^ (τ.r + d + 2) * Mψ * S) * (steinRegDist' φ M x) ^ 2 := by
                rw [add_assoc, pow_add]; ring
      _ = (Cδ * (2 : ℝ) ^ (τ.r + d + 2) * Mψ * S) * (steinRegDist' φ M x) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol, one_mul]
  have hint_t : ∀ (x : Euclid3) (τ : SteinDerivTerm),
      Integrable (fun t : ℝ ↦ τ.eval φ M u t x * steinMomentKernel N t) volume := fun x τ ↦ by
    simp_rw [SteinDerivTerm.eval_def]
    exact ((((continuous_pow τ.r).mul ((contDiff_multiIndexPartialDeriv τ.β hu).continuous.comp
      (contDiff_steinReflectMap_t x).continuous)).mul continuous_const).mul
      (contDiff_steinMomentKernel N).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_steinMomentKernel N).mul_left
  have hint_list : ∀ (x : Euclid3) (Ls : List SteinDerivTerm),
      Integrable (fun t : ℝ ↦ (Ls.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t)
        volume := by
    intro x Ls
    induction Ls with
    | nil => simp
    | cons b ls ihb =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        exact (hint_t x b).add ihb
  have hsum_L : ∃ BL ≥ 0, ∀ x ∈ hypograph3 φ,
      |∫ t : ℝ, (L.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t| ≤
        BL * (steinRegDist' φ M x) ^ 2 := by
    have hall : ∀ Ls : List SteinDerivTerm, (∀ τ ∈ Ls, τ ∈ L) →
        ∃ B ≥ 0, ∀ x ∈ hypograph3 φ,
          |∫ t : ℝ, (Ls.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t| ≤
            B * (steinRegDist' φ M x) ^ 2 := by
      intro Ls
      induction Ls with
      | nil => intro _; exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
      | cons a l ih =>
          intro hsub
          obtain ⟨Ba, hBa, hbda⟩ := hterm_bd a (hsub a List.mem_cons_self)
          obtain ⟨Bl, hBl, hbdl⟩ := ih fun τ hτ ↦ hsub τ (List.mem_cons_of_mem _ hτ)
          refine ⟨Ba + Bl, add_nonneg hBa hBl, fun x hx ↦ ?_⟩
          simp only [List.map_cons, List.sum_cons, add_mul]
          rw [integral_add (hint_t x a) (hint_list x l)]
          calc |(∫ t, a.eval φ M u t x * steinMomentKernel N t) +
                  ∫ t, (l.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t|
              ≤ |∫ t, a.eval φ M u t x * steinMomentKernel N t| +
                  |∫ t, (l.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t| :=
                abs_add_le _ _
            _ ≤ Ba * (steinRegDist' φ M x) ^ 2 + Bl * (steinRegDist' φ M x) ^ 2 :=
                add_le_add (hbda x hx) (hbdl x hx)
    exact hall L fun _ h ↦ h
  obtain ⟨B₀, hB₀, hbd₀⟩ := hlead_bd
  obtain ⟨BL, hBL, hbdL⟩ := hsum_L
  refine ⟨B₀ + BL, add_nonneg hB₀ hBL, fun x hx ↦ ?_⟩
  rw [(contDiffOn_steinEpigraphExt_hypograph hM hφ N hu).2 α hx]
  have hcongr : (fun t : ℝ ↦
      multiIndexPartialDeriv α (fun y ↦ u (steinReflectMap φ M t y)) x * steinMomentKernel N t) =
      fun t ↦ multiIndexPartialDeriv α u (steinReflectMap φ M t x) * steinMomentKernel N t +
        (L.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t := by
    ext t; rw [hLeq hM hφ hu t hx, add_mul]
  rw [hcongr]
  have hint1 : Integrable (fun t : ℝ ↦
      multiIndexPartialDeriv α u (steinReflectMap φ M t x) * steinMomentKernel N t) volume :=
    (((contDiff_multiIndexPartialDeriv α hu).continuous.comp
      (contDiff_steinReflectMap_t x).continuous).mul
      (contDiff_steinMomentKernel N).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_steinMomentKernel N).mul_left
  rw [integral_add hint1 (hint_list x L)]
  calc |((∫ t, multiIndexPartialDeriv α u (steinReflectMap φ M t x) * steinMomentKernel N t) +
          ∫ t, (L.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t) -
          multiIndexPartialDeriv α u x|
      = |((∫ t, multiIndexPartialDeriv α u (steinReflectMap φ M t x) * steinMomentKernel N t) -
            multiIndexPartialDeriv α u x) +
          ∫ t, (L.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t| := by ring_nf
    _ ≤ |(∫ t, multiIndexPartialDeriv α u (steinReflectMap φ M t x) * steinMomentKernel N t) -
            multiIndexPartialDeriv α u x| +
          |∫ t, (L.map fun τ ↦ τ.eval φ M u t x).sum * steinMomentKernel N t| := abs_add_le _ _
    _ ≤ (B₀ + BL) * (steinRegDist' φ M x) ^ 2 := by linarith [hbd₀ x hx, hbdL x hx]

/-! ### Global $C^1$ glue across the Lipschitz graph and smooth $H^k$ extension -/

private def gluedDeriv (φ : Euclid2 → ℝ) (M : ℝ) (N : ℕ) (u : Euclid3 → ℝ)
    (α : Fin 3 → ℕ) (x : Euclid3) : ℝ :=
  if φ (tangentialCoord x) ≤ x 2 then multiIndexPartialDeriv α u x
  else multiIndexPartialDeriv α (steinEpigraphExt φ M N u) x

private theorem continuous_gluedDeriv {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (N : ℕ) (α : Fin 3 → ℕ)
    (hαN : multiIndexAbs α + 1 ≤ N) {u : Euclid3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hsupp : HasCompactSupport u) :
    Continuous (gluedDeriv φ M N u α) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  obtain ⟨B, hB, hbd⟩ := exists_boundary_quadratic_match hM hφ N α hαN hu hsupp
  obtain ⟨C₁, hC₁, hδ_le⟩ := steinRegDist'_le_mul_sub hM hφ
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases lt_trichotomy (φ (tangentialCoord x₀)) (x₀ 2) with hgt | heq | hlt
  · have hev : gluedDeriv φ M N u α =ᶠ[𝓝 x₀] multiIndexPartialDeriv α u :=
      eventuallyEq_iff_exists_mem.mpr ⟨epigraph3 φ,
        (isOpen_epigraph3 hφc).mem_nhds (mem_epigraph3.mpr hgt),
        fun x hx ↦ ite_eq_left_iff.mpr (fun h ↦ absurd (mem_epigraph3.mp hx).le h)⟩
    exact ((contDiff_multiIndexPartialDeriv α hu).continuous.continuousAt).congr hev.symm
  · have hdiff_bd : ∀ x : Euclid3,
        |gluedDeriv φ M N u α x - multiIndexPartialDeriv α u x| ≤
          B * (C₁ * (M + 1)) ^ 2 * ‖x - x₀‖ ^ 2 := by
      intro x
      by_cases hx : φ (tangentialCoord x) ≤ x 2
      · simp only [gluedDeriv, hx, ↓reduceIte, sub_self, abs_zero]; positivity
      · have hxhyp : x ∈ hypograph3 φ := mem_hypograph3.mpr (not_le.mp hx)
        simp only [gluedDeriv, hx, ↓reduceIte]
        have hgap : φ (tangentialCoord x) - x 2 ≤ (M + 1) * ‖x - x₀‖ := by
          have h1 : φ (tangentialCoord x) - φ (tangentialCoord x₀) ≤ M * ‖x - x₀‖ := by
            have h := (le_abs_self _).trans (hφ (tangentialCoord x) (tangentialCoord x₀))
            have htn : ‖tangentialCoord x - tangentialCoord x₀‖ ≤ ‖x - x₀‖ := by
              have hsub : tangentialCoord x - tangentialCoord x₀ = tangentialCoord (x - x₀) := by
                ext i; simp
              rw [hsub]; exact norm_tangentialCoord_le (x - x₀)
            exact h.trans (mul_le_mul_of_nonneg_left htn hM.le)
          have h2 : x₀ 2 - x 2 ≤ ‖x - x₀‖ := by
            have := PiLp.norm_apply_le (x - x₀) (2 : Fin 3)
            rw [PiLp.sub_apply, Real.norm_eq_abs] at this
            linarith [neg_abs_le (x 2 - x₀ 2)]
          linarith
        have hδx : steinRegDist' φ M x ≤ C₁ * (M + 1) * ‖x - x₀‖ :=
          (hδ_le x hxhyp).trans (by nlinarith)
        calc |multiIndexPartialDeriv α (steinEpigraphExt φ M N u) x -
                multiIndexPartialDeriv α u x|
            ≤ B * (steinRegDist' φ M x) ^ 2 := hbd x hxhyp
          _ ≤ B * (C₁ * (M + 1) * ‖x - x₀‖) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (steinRegDist'_pos hM hφ hxhyp).le hδx 2) hB
          _ = B * (C₁ * (M + 1)) ^ 2 * ‖x - x₀‖ ^ 2 := by ring
    have hdiff_cont : ContinuousAt
        (fun x ↦ gluedDeriv φ M N u α x - multiIndexPartialDeriv α u x) x₀ := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      let K := B * (C₁ * (M + 1)) ^ 2 + 1
      have hKpos : 0 < K := by positivity
      refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hKpos), fun x hx ↦ ?_⟩
      have h0 : gluedDeriv φ M N u α x₀ - multiIndexPartialDeriv α u x₀ = 0 := by
        simp [gluedDeriv, heq]
      rw [h0, Real.dist_eq, sub_zero]
      rw [dist_eq_norm] at hx
      have hlt1 : ‖x - x₀‖ < 1 := lt_of_lt_of_le hx (min_le_left _ _)
      have hlt2 : ‖x - x₀‖ < ε / K := lt_of_lt_of_le hx (min_le_right _ _)
      have hsq : ‖x - x₀‖ ^ 2 ≤ ‖x - x₀‖ := by nlinarith [norm_nonneg (x - x₀)]
      calc |gluedDeriv φ M N u α x - multiIndexPartialDeriv α u x|
          ≤ B * (C₁ * (M + 1)) ^ 2 * ‖x - x₀‖ ^ 2 := hdiff_bd x
        _ ≤ K * ‖x - x₀‖ := by
            have : B * (C₁ * (M + 1)) ^ 2 * ‖x - x₀‖ ^ 2 ≤ B * (C₁ * (M + 1)) ^ 2 * ‖x - x₀‖ :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
            nlinarith [norm_nonneg (x - x₀)]
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hlt2 hKpos
        _ = ε := mul_div_cancel₀ ε hKpos.ne'
    have hsum := hdiff_cont.add (contDiff_multiIndexPartialDeriv α hu).continuous.continuousAt
    exact hsum.congr (EventuallyEq.of_eq (funext fun x ↦ sub_add_cancel _ _))
  · have hxhyp : x₀ ∈ hypograph3 φ := mem_hypograph3.mpr hlt
    have hev : gluedDeriv φ M N u α =ᶠ[𝓝 x₀]
        multiIndexPartialDeriv α (steinEpigraphExt φ M N u) :=
      eventuallyEq_iff_exists_mem.mpr ⟨hypograph3 φ, (isOpen_hypograph3 hφc).mem_nhds hxhyp,
        fun x hx ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (mem_hypograph3.mp hx)))⟩
    have hcd := contDiffOn_multiIndexPartialDeriv (isOpen_hypograph3 hφc) α
      (contDiffOn_steinEpigraphExt_hypograph hM hφ N hu).1
    exact (hcd.continuousOn.continuousAt ((isOpen_hypograph3 hφc).mem_nhds hxhyp)).congr hev.symm

private theorem contDiff_one_gluedDeriv {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (N : ℕ) (α : Fin 3 → ℕ)
    (hαN : multiIndexAbs α + 2 ≤ N) {u : Euclid3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hsupp : HasCompactSupport u) :
    ContDiff ℝ 1 (gluedDeriv φ M N u α) ∧
      ∀ j : Fin 3, partialDerivReal j (gluedDeriv φ M N u α) =
        gluedDeriv φ M N u (α + unitMultiIndex j) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  obtain ⟨B, hB, hbd⟩ := exists_boundary_quadratic_match hM hφ N α (by omega) hu hsupp
  obtain ⟨C₁, hC₁, hδ_le⟩ := steinRegDist'_le_mul_sub hM hφ
  let L : Euclid3 → Euclid3 →L[ℝ] ℝ := fun x ↦
    ∑ j : Fin 3, gluedDeriv φ M N u (α + unitMultiIndex j) x •
      (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ)
  have hLcont : Continuous L :=
    continuous_finsetSum _ fun j _ ↦
      (continuous_gluedDeriv hM hφ N (α + unitMultiIndex j)
        (by rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; omega) hu hsupp).smul
        continuous_const
  have hL_eq_fderiv : ∀ {f : Euclid3 → ℝ} {x : Euclid3}, DifferentiableAt ℝ f x →
      fderiv ℝ f x = ∑ j : Fin 3, partialDerivReal j f x •
        (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ) := by
    intro f x _
    ext v
    have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_three]
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, partialDerivReal_apply, mul_comm]
  have hfd : ∀ x : Euclid3, HasFDerivAt (gluedDeriv φ M N u α) (L x) x := by
    intro x₀
    rcases lt_trichotomy (φ (tangentialCoord x₀)) (x₀ 2) with hgt | heq | hlt
    · have hev : gluedDeriv φ M N u α =ᶠ[𝓝 x₀] multiIndexPartialDeriv α u :=
        eventuallyEq_iff_exists_mem.mpr ⟨epigraph3 φ,
          (isOpen_epigraph3 hφc).mem_nhds (mem_epigraph3.mpr hgt),
          fun x hx ↦ ite_eq_left_iff.mpr (fun h ↦ absurd (mem_epigraph3.mp hx).le h)⟩
      have hfu := ((contDiff_multiIndexPartialDeriv α hu).differentiable (by simp) x₀).hasFDerivAt
      have hLeq : L x₀ = fderiv ℝ (multiIndexPartialDeriv α u) x₀ := by
        rw [hL_eq_fderiv ((contDiff_multiIndexPartialDeriv α hu).differentiable (by simp) x₀)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hstep : partialDerivReal j (multiIndexPartialDeriv α u) x₀ =
            multiIndexPartialDeriv (α + unitMultiIndex j) u x₀ := by
          rw [add_comm, multiIndexPartialDeriv_add_on isOpen_univ (unitMultiIndex j) α
            hu.contDiffOn (mem_univ x₀), multiIndexPartialDeriv_unitMultiIndex]
        rw [hstep]; simp [gluedDeriv, hgt.le]
      rw [hLeq]
      exact hfu.congr_of_eventuallyEq hev
    · have hfu := ((contDiff_multiIndexPartialDeriv α hu).differentiable (by simp) x₀).hasFDerivAt
      have hLeq : L x₀ = fderiv ℝ (multiIndexPartialDeriv α u) x₀ := by
        rw [hL_eq_fderiv ((contDiff_multiIndexPartialDeriv α hu).differentiable (by simp) x₀)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hstep : partialDerivReal j (multiIndexPartialDeriv α u) x₀ =
            multiIndexPartialDeriv (α + unitMultiIndex j) u x₀ := by
          rw [add_comm, multiIndexPartialDeriv_add_on isOpen_univ (unitMultiIndex j) α
            hu.contDiffOn (mem_univ x₀), multiIndexPartialDeriv_unitMultiIndex]
        rw [hstep]; simp [gluedDeriv, heq]
      have hdiff_zero : HasFDerivAt
          (fun x ↦ gluedDeriv φ M N u α x - multiIndexPartialDeriv α u x)
          (0 : Euclid3 →L[ℝ] ℝ) x₀ := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        let K := B * (C₁ * (M + 1)) ^ 2 + 1
        have hKpos : 0 < K := by positivity
        refine Metric.eventually_nhds_iff.mpr ⟨c / K, div_pos hc hKpos, fun h hh ↦ ?_⟩
        rw [dist_zero_right] at hh
        have h0 : gluedDeriv φ M N u α x₀ - multiIndexPartialDeriv α u x₀ = 0 := by
          simp [gluedDeriv, heq]
        simp only [h0, sub_zero, zero_apply, Real.norm_eq_abs]
        by_cases hx : φ (tangentialCoord (x₀ + h)) ≤ (x₀ + h) 2
        · simp only [gluedDeriv, hx, ↓reduceIte, sub_self, abs_zero]; positivity
        · have hxhyp : x₀ + h ∈ hypograph3 φ := mem_hypograph3.mpr (not_le.mp hx)
          simp only [gluedDeriv, hx, ↓reduceIte]
          have hgap : φ (tangentialCoord (x₀ + h)) - (x₀ + h) 2 ≤ (M + 1) * ‖h‖ := by
            have h1 : φ (tangentialCoord (x₀ + h)) - φ (tangentialCoord x₀) ≤ M * ‖h‖ := by
              have h' := (le_abs_self _).trans
                (hφ (tangentialCoord (x₀ + h)) (tangentialCoord x₀))
              have htn : ‖tangentialCoord (x₀ + h) - tangentialCoord x₀‖ ≤ ‖h‖ := by
                have hsub : tangentialCoord (x₀ + h) - tangentialCoord x₀ =
                    tangentialCoord h := by ext i; simp
                rw [hsub]; exact norm_tangentialCoord_le h
              exact h'.trans (mul_le_mul_of_nonneg_left htn hM.le)
            have h2 : x₀ 2 - (x₀ + h) 2 ≤ ‖h‖ := by
              have := PiLp.norm_apply_le h (2 : Fin 3)
              rw [Real.norm_eq_abs] at this
              simp only [PiLp.add_apply]
              linarith [neg_abs_le (h 2)]
            linarith
          have hδx : steinRegDist' φ M (x₀ + h) ≤ C₁ * (M + 1) * ‖h‖ :=
            (hδ_le (x₀ + h) hxhyp).trans (by nlinarith)
          calc |multiIndexPartialDeriv α (steinEpigraphExt φ M N u) (x₀ + h) -
                  multiIndexPartialDeriv α u (x₀ + h)|
              ≤ B * (steinRegDist' φ M (x₀ + h)) ^ 2 := hbd (x₀ + h) hxhyp
            _ ≤ B * (C₁ * (M + 1) * ‖h‖) ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (steinRegDist'_pos hM hφ hxhyp).le hδx 2) hB
            _ = (B * (C₁ * (M + 1)) ^ 2 * ‖h‖) * ‖h‖ := by ring
            _ ≤ (K * (c / K)) * ‖h‖ := by
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
                have : B * (C₁ * (M + 1)) ^ 2 * ‖h‖ ≤ K * ‖h‖ := by
                  nlinarith [norm_nonneg h]
                exact this.trans (mul_le_mul_of_nonneg_left hh.le hKpos.le)
            _ = c * ‖h‖ := by rw [mul_div_cancel₀ c hKpos.ne']
      rw [hLeq]
      simpa [sub_add_cancel] using hdiff_zero.fun_add hfu
    · have hxhyp : x₀ ∈ hypograph3 φ := mem_hypograph3.mpr hlt
      have hev : gluedDeriv φ M N u α =ᶠ[𝓝 x₀]
          multiIndexPartialDeriv α (steinEpigraphExt φ M N u) :=
        eventuallyEq_iff_exists_mem.mpr ⟨hypograph3 φ, (isOpen_hypograph3 hφc).mem_nhds hxhyp,
          fun x hx ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (mem_hypograph3.mp hx)))⟩
      have hcdE := (contDiffOn_steinEpigraphExt_hypograph hM hφ N hu).1
      have hcdα := contDiffOn_multiIndexPartialDeriv (isOpen_hypograph3 hφc) α hcdE
      have hdiffα := (hcdα.contDiffAt ((isOpen_hypograph3 hφc).mem_nhds hxhyp)).differentiableAt
        (by simp)
      have hLeq : L x₀ = fderiv ℝ (multiIndexPartialDeriv α (steinEpigraphExt φ M N u)) x₀ := by
        rw [hL_eq_fderiv hdiffα]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hstep : partialDerivReal j (multiIndexPartialDeriv α (steinEpigraphExt φ M N u)) x₀ =
            multiIndexPartialDeriv (α + unitMultiIndex j) (steinEpigraphExt φ M N u) x₀ := by
          rw [add_comm, multiIndexPartialDeriv_add_on (isOpen_hypograph3 hφc) (unitMultiIndex j) α
            hcdE hxhyp, multiIndexPartialDeriv_unitMultiIndex]
        rw [hstep]; simp [gluedDeriv, not_le.mpr hlt]
      rw [hLeq]
      exact hdiffα.hasFDerivAt.congr_of_eventuallyEq hev
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨L, hLcont, hfd⟩, fun j ↦ funext fun x ↦ ?_⟩
  rw [partialDerivReal_apply, (hfd x).fderiv]
  simp only [L, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul]
  have hproj : ∀ i : Fin 3,
      (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ) (EuclideanSpace.single j 1) =
        if i = j then 1 else 0 := fun i ↦ by
    change (EuclideanSpace.single j (1 : ℝ)) i = _
    by_cases h : i = j <;> simp [h]
  simp [hproj]

private theorem hasMultiIndexWeakDeriv_gluedDeriv {φ : Euclid2 → ℝ} {M : ℝ} (hM : 0 < M)
    (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (N : ℕ) {u : Euclid3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hsupp : HasCompactSupport u) :
    ∀ (m : ℕ) (α : Fin 3 → ℕ), multiIndexAbs α = m → m + 1 ≤ N →
      HasMultiIndexWeakDeriv univ α (steinEpigraphExt φ M N u) (gluedDeriv φ M N u α)
  | 0, α, hα, hN => by
      have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hα.le)
      subst hα0
      have hcont := continuous_gluedDeriv hM hφ N 0 (by simpa using hN) hu hsupp
      have heq : gluedDeriv φ M N u 0 = steinEpigraphExt φ M N u := by
        ext x; by_cases hx : φ (tangentialCoord x) ≤ x 2
        · simp [gluedDeriv, steinEpigraphExt_def, hx]
        · simp [gluedDeriv, steinEpigraphExt_def, hx]
      rw [heq] at hcont ⊢
      exact hasMultiIndexWeakDeriv_zero_index (hcont.locallyIntegrable.locallyIntegrableOn univ)
  | m + 1, α, hα, hN => by
      have hex : ∃ j : Fin 3, 1 ≤ α j := by
        by_contra hall; push Not at hall
        have h0 : multiIndexAbs α = 0 := by
          rw [multiIndexAbs_apply]
          exact Finset.sum_eq_zero fun j _ ↦ Nat.lt_one_iff.mp (hall j)
        omega
      obtain ⟨j, hj⟩ := hex
      let β : Fin 3 → ℕ := fun i ↦ if i = j then α j - 1 else α i
      have hα_eq : β + unitMultiIndex j = α := by
        ext i; by_cases hi : i = j
        · subst hi; simp [β]; omega
        · simp [β, hi]
      have hβ_abs : multiIndexAbs β = m := by
        have := congrArg multiIndexAbs hα_eq
        rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex, hα] at this
        omega
      have ih := hasMultiIndexWeakDeriv_gluedDeriv hM hφ N hu hsupp m β hβ_abs (by omega)
      obtain ⟨hcd1, hpd⟩ := contDiff_one_gluedDeriv hM hφ N β (by omega) hu hsupp
      have hcont_α := continuous_gluedDeriv hM hφ N α (by omega) hu hsupp
      refine ⟨ih.1, hcont_α.locallyIntegrable.locallyIntegrableOn univ, fun ψ hψ ↦ ?_⟩
      have hcomm : multiIndexPartialDeriv α ψ =
          multiIndexPartialDeriv β (partialDerivReal j ψ) := by
        ext z
        rw [← hα_eq, multiIndexPartialDeriv_add_on isOpen_univ β (unitMultiIndex j)
          hψ.2.1.contDiffOn (mem_univ z), multiIndexPartialDeriv_unitMultiIndex]
      rw [hcomm, ih.2.2 (partialDerivReal j ψ) (hψ.partialDerivReal j)]
      have hibp := setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero j hcd1 hψ
      rw [hpd j, hα_eq] at hibp
      have hneg : (∫ x in univ, gluedDeriv φ M N u β x * partialDerivReal j ψ x) =
          -(∫ x in univ, gluedDeriv φ M N u α x * ψ x) := by linarith
      rw [hneg, hα, hβ_abs, pow_succ]
      ring

/-- Smooth $H^k$ epigraph extension with exact-order homogeneous $L^2$ derivative bounds for
`steinEpigraphExt φ M N` whenever `k + 1 ≤ N`. -/
theorem steinEpigraphExt_smooth_deriv_jet {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hM : 0 < M) (hφ : ∀ a b, |φ a - φ b| ≤ M * ‖a - b‖) (k N : ℕ) (hkN : k + 1 ≤ N) :
    ∃ C ≥ 0, ∀ (u : Euclid3 → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
      ∃ F : multiIndicesLe 3 k → Euclid3 → ℝ,
        (∀ α : multiIndicesLe 3 k,
          HasMultiIndexWeakDeriv univ α.1 (steinEpigraphExt φ M N u) (F α)) ∧
        (∀ α : multiIndicesLe 3 k, MemLp (F α) 2 volume) ∧
        (∀ α : multiIndicesLe 3 k, EqOn (F α) (multiIndexPartialDeriv α.1 u) (epigraph3 φ)) ∧
        (F ⟨0, by simp⟩ = steinEpigraphExt φ M N u) ∧
        (∀ α : multiIndicesLe 3 k, multiIndexAbs α.1 < k → ContDiff ℝ 1 (F α)) ∧
        (∀ (α : multiIndicesLe 3 k) (hlt : multiIndexAbs α.1 < k) (j : Fin 3),
          partialDerivReal j (F α) =
            F ⟨α.1 + unitMultiIndex j, mem_multiIndicesLe.mpr
              (by rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; omega)⟩) ∧
        (∀ (m : ℕ) (_ : m ≤ k) (α : multiIndicesLe 3 k), multiIndexAbs α.1 = m →
          lpNorm (F α) 2 volume ≤
            C * ∑ γ : multiIndicesEq 3 m,
              lpNorm (multiIndexPartialDeriv γ.1 u) 2 (volume.restrict (epigraph3 φ))) := by
  have hφc := continuous_of_lipschitz_profile hM.le hφ
  have hC_each : ∀ α : multiIndicesLe 3 k,
      ∃ Cα ≥ 0, ∀ {u : Euclid3 → ℝ}, ContDiff ℝ ∞ u → ∀ x ∈ hypograph3 φ,
        |multiIndexPartialDeriv α.1 (steinEpigraphExt φ M N u) x| ≤
          Cα * ∑ γ : multiIndicesEq 3 (multiIndexAbs α.1),
            ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)| :=
    fun α ↦ exists_pointwise_deriv_bound_hypograph hM hφ N α.1
      (by have := mem_multiIndicesLe.mp α.2; omega)
  let C_raw : multiIndicesLe 3 k → ℝ := fun α ↦ Classical.choose (hC_each α)
  have hC_raw_nn : ∀ α, 0 ≤ C_raw α := fun α ↦ (Classical.choose_spec (hC_each α)).1
  have hC_raw_bd : ∀ α {u : Euclid3 → ℝ}, ContDiff ℝ ∞ u → ∀ x ∈ hypograph3 φ,
      |multiIndexPartialDeriv α.1 (steinEpigraphExt φ M N u) x| ≤
        C_raw α * ∑ γ : multiIndicesEq 3 (multiIndexAbs α.1),
          ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)| :=
    fun α ↦ (Classical.choose_spec (hC_each α)).2
  let Cmax : ℝ := 1 + ∑ α : multiIndicesLe 3 k, C_raw α
  have hCmax_nn : 0 ≤ Cmax := by
    have : 0 ≤ ∑ α : multiIndicesLe 3 k, C_raw α := Finset.sum_nonneg fun α _ ↦ hC_raw_nn α
    linarith
  have hC_le : ∀ α : multiIndicesLe 3 k, C_raw α ≤ Cmax := fun α ↦ by
    have := Finset.single_le_sum (f := C_raw) (fun β _ ↦ hC_raw_nn β) (Finset.mem_univ α)
    linarith
  let Nidx : ℕ := (multiIndicesLe 3 k).card + 1
  refine ⟨Real.sqrt 2 * (Cmax * Nidx), by positivity, fun u hu hsupp ↦ ?_⟩
  let F : multiIndicesLe 3 k → Euclid3 → ℝ := fun α ↦ gluedDeriv φ M N u α.1
  have hF_wd : ∀ α : multiIndicesLe 3 k,
      HasMultiIndexWeakDeriv univ α.1 (steinEpigraphExt φ M N u) (F α) := fun α ↦
    hasMultiIndexWeakDeriv_gluedDeriv hM hφ N hu hsupp (multiIndexAbs α.1) α.1 rfl
      (by have := mem_multiIndicesLe.mp α.2; omega)
  have hF_epi : ∀ α : multiIndicesLe 3 k,
      EqOn (F α) (multiIndexPartialDeriv α.1 u) (epigraph3 φ) :=
    fun α _ hx ↦ ite_eq_left_iff.mpr (fun h ↦ absurd (mem_epigraph3.mp hx).le h)
  have hF_zero : F ⟨0, by simp⟩ = steinEpigraphExt φ M N u := by
    ext x; by_cases hx : φ (tangentialCoord x) ≤ x 2
    · simp [F, gluedDeriv, steinEpigraphExt_def, hx]
    · simp [F, gluedDeriv, steinEpigraphExt_def, hx]
  have hF_lp : ∀ α : multiIndicesLe 3 k,
      MemLp (F α) 2 volume ∧
      lpNorm (F α) 2 volume ≤
        (Real.sqrt 2 * (Cmax * Nidx)) *
          ∑ γ : multiIndicesEq 3 (multiIndexAbs α.1),
            lpNorm (multiIndexPartialDeriv γ.1 u) 2 (volume.restrict (epigraph3 φ)) := by
    intro α
    let m : ℕ := multiIndexAbs α.1
    let S : ℝ := ∑ γ : multiIndicesEq 3 m,
      lpNorm (multiIndexPartialDeriv γ.1 u) 2 (volume.restrict (epigraph3 φ))
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg
    let B : ℝ := Cmax * Nidx * S
    have hB_nn : 0 ≤ B := by positivity
    have hcont_F := continuous_gluedDeriv hM hφ N α.1
      (by have := mem_multiIndicesLe.mp α.2; omega) hu hsupp
    have hγ_mem : ∀ γ : multiIndicesEq 3 m,
        MemLp (multiIndexPartialDeriv γ.1 u) 2 (volume.restrict (epigraph3 φ)) := fun γ ↦
      ((contDiff_multiIndexPartialDeriv γ.1 hu).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_multiIndexPartialDeriv γ.1 hsupp)).restrict _
    have hγ_l2 : ∀ γ : multiIndicesEq 3 m,
        ∫⁻ y in epigraph3 φ, ‖multiIndexPartialDeriv γ.1 u y‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal
            (lpNorm (multiIndexPartialDeriv γ.1 u) 2 (volume.restrict (epigraph3 φ)) ^ 2) := by
      intro γ
      have hfin := (hγ_mem γ).eLpNorm_lt_top
      rw [← toReal_eLpNorm, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hfin.ne, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
          ENNReal.ofNat_ne_top (hγ_mem γ).aestronglyMeasurable]
      have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      rw [h2, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
    have hcard_le : ((multiIndicesEq 3 m).card : ℝ) ≤ (Nidx : ℝ) := by
      have hsub : multiIndicesEq 3 m ⊆ multiIndicesLe 3 k := fun γ hγ ↦
        mem_multiIndicesLe.mpr (by rw [mem_multiIndicesEq.mp hγ]; exact mem_multiIndicesLe.mp α.2)
      exact_mod_cast (Finset.card_le_card hsub).trans (Nat.le_succ _)
    have hCmax_ge1 : (1 : ℝ) ≤ Cmax := by
      have : 0 ≤ ∑ β : multiIndicesLe 3 k, C_raw β := Finset.sum_nonneg fun β _ ↦ hC_raw_nn β
      linarith
    have hNidx_ge1 : (1 : ℝ) ≤ (Nidx : ℝ) := by exact_mod_cast Nat.succ_pos _
    have hepi_bd : ∫⁻ x in epigraph3 φ, ‖F α x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ 2) := by
      have heq : ∫⁻ x in epigraph3 φ, ‖F α x‖ₑ ^ (2 : ℝ) =
          ∫⁻ x in epigraph3 φ, ‖multiIndexPartialDeriv α.1 u x‖ₑ ^ (2 : ℝ) :=
        setLIntegral_congr_fun (isOpen_epigraph3 hφc).measurableSet fun x hx ↦ by rw [hF_epi α hx]
      rw [heq, hγ_l2 ⟨α.1, mem_multiIndicesEq.mpr rfl⟩]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle_S : lpNorm (multiIndexPartialDeriv α.1 u) 2 (volume.restrict (epigraph3 φ)) ≤ S :=
        Finset.single_le_sum (f := fun γ : multiIndicesEq 3 m ↦
            lpNorm (multiIndexPartialDeriv γ.1 u) 2 (volume.restrict (epigraph3 φ)))
          (fun _ _ ↦ lpNorm_nonneg) (Finset.mem_univ ⟨α.1, mem_multiIndicesEq.mpr rfl⟩)
      have hS_le_B : S ≤ B := by
        have h1 : (1 : ℝ) ≤ Cmax * Nidx := by nlinarith
        nlinarith
      exact pow_le_pow_left₀ lpNorm_nonneg (hle_S.trans hS_le_B) 2
    have hhyp_bd : ∫⁻ x in hypograph3 φ, ‖F α x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ 2) := by
      have hsum_sq_le : ∀ x ∈ hypograph3 φ,
          ‖F α x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal (Cmax ^ 2 * (Nidx : ℝ)) *
              ∑ γ : multiIndicesEq 3 m,
                ENNReal.ofReal (∫ s in Icc (1 : ℝ) 2,
                  (multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)) ^ 2) := by
        intro x hx
        have hpt : |F α x| ≤ Cmax * ∑ γ : multiIndicesEq 3 m,
            ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)| := by
          have hFx : F α x = multiIndexPartialDeriv α.1 (steinEpigraphExt φ M N u) x :=
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (mem_hypograph3.mp hx)))
          rw [hFx]
          exact (hC_raw_bd α hu x hx).trans (mul_le_mul_of_nonneg_right (hC_le α)
            (Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg measurableSet_Icc
              fun _ _ ↦ abs_nonneg _))
        have hsq_sum : (∑ γ : multiIndicesEq 3 m,
            ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)|) ^ 2 ≤
            (Nidx : ℝ) * ∑ γ : multiIndicesEq 3 m,
              ∫ s in Icc (1 : ℝ) 2,
                (multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)) ^ 2 := by
          have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (multiIndicesEq 3 m)))
            (f := fun γ : multiIndicesEq 3 m ↦
              ∫ s in Icc (1 : ℝ) 2, |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)|)
          have hcard_eq : (Finset.univ : Finset (multiIndicesEq 3 m)).card =
              (multiIndicesEq 3 m).card := Fintype.card_coe _
          rw [hcard_eq] at hcs
          have h1 : (∑ γ : multiIndicesEq 3 m,
              (∫ s in Icc (1 : ℝ) 2,
                |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)|) ^ 2) ≤
              ∑ γ : multiIndicesEq 3 m,
                ∫ s in Icc (1 : ℝ) 2,
                  (multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)) ^ 2 := by
            refine Finset.sum_le_sum fun γ _ ↦ ?_
            have hcont_γ : Continuous (fun s : ℝ ↦
                multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)) :=
              (contDiff_multiIndexPartialDeriv γ.1 hu).continuous.comp
                (contDiff_steinReflectMap_t x).continuous
            exact sq_integral_abs_le_integral_sq_Icc
              ((hcont_γ.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
              (hcont_γ.abs.continuousOn.integrableOn_compact isCompact_Icc)
          calc (∑ γ : multiIndicesEq 3 m,
                  ∫ s in Icc (1 : ℝ) 2,
                    |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)|) ^ 2
              ≤ ((multiIndicesEq 3 m).card : ℝ) * ∑ γ : multiIndicesEq 3 m,
                  (∫ s in Icc (1 : ℝ) 2,
                    |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)|) ^ 2 := hcs
            _ ≤ (Nidx : ℝ) * ∑ γ : multiIndicesEq 3 m,
                  ∫ s in Icc (1 : ℝ) 2,
                    (multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)) ^ 2 :=
                mul_le_mul hcard_le h1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        have htot : |F α x| ^ 2 ≤
            (Cmax ^ 2 * (Nidx : ℝ)) * ∑ γ : multiIndicesEq 3 m,
              ∫ s in Icc (1 : ℝ) 2,
                (multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)) ^ 2 := by
          calc |F α x| ^ 2
              ≤ (Cmax * ∑ γ : multiIndicesEq 3 m,
                  ∫ s in Icc (1 : ℝ) 2,
                    |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)|) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hpt 2
            _ = Cmax ^ 2 * (∑ γ : multiIndicesEq 3 m,
                  ∫ s in Icc (1 : ℝ) 2,
                    |multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)|) ^ 2 :=
                mul_pow _ _ 2
            _ ≤ Cmax ^ 2 * ((Nidx : ℝ) * ∑ γ : multiIndicesEq 3 m,
                  ∫ s in Icc (1 : ℝ) 2,
                    (multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq_sum (sq_nonneg Cmax)
            _ = (Cmax ^ 2 * (Nidx : ℝ)) * ∑ γ : multiIndicesEq 3 m,
                  ∫ s in Icc (1 : ℝ) 2,
                    (multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)) ^ 2 := by ring
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
          ← ENNReal.ofReal_sum_of_nonneg
            (fun _ _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal htot
      have hsum_lint : ∫⁻ x in hypograph3 φ,
          (∑ γ : multiIndicesEq 3 m,
            ENNReal.ofReal (∫ s in Icc (1 : ℝ) 2,
              (multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)) ^ 2)) ≤
          ENNReal.ofReal (S ^ 2) := by
        have hae_γ : ∀ γ : multiIndicesEq 3 m,
            AEMeasurable (fun x : Euclid3 ↦
              ENNReal.ofReal (∫ s in Icc (1 : ℝ) 2,
                (multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)) ^ 2))
              (volume.restrict (hypograph3 φ)) := by
          intro γ
          have hprod := aestronglyMeasurable_comp_steinReflectMap_prod hM hφ
            (hγ_mem γ).aestronglyMeasurable
          have hsq := (continuous_pow 2).comp_aestronglyMeasurable hprod
          exact ENNReal.measurable_ofReal.comp_aemeasurable hsq.integral_prod_right'.aemeasurable
        rw [lintegral_finsetSum' _ fun γ _ ↦ hae_γ γ]
        calc ∑ γ : multiIndicesEq 3 m,
              ∫⁻ x in hypograph3 φ,
                ENNReal.ofReal (∫ s in Icc (1 : ℝ) 2,
                  (multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)) ^ 2)
            ≤ ∑ γ : multiIndicesEq 3 m,
                ∫⁻ y in epigraph3 φ, ‖multiIndexPartialDeriv γ.1 u y‖ₑ ^ (2 : ℝ) :=
              Finset.sum_le_sum fun γ _ ↦ (ae_integrable_steinReflectMap_Icc hM hφ (hγ_mem γ)).2
          _ = ∑ γ : multiIndicesEq 3 m,
                ENNReal.ofReal
                  (lpNorm (multiIndexPartialDeriv γ.1 u) 2
                    (volume.restrict (epigraph3 φ)) ^ 2) := by
              refine Finset.sum_congr rfl fun γ _ ↦ hγ_l2 γ
          _ = ENNReal.ofReal (∑ γ : multiIndicesEq 3 m,
                lpNorm (multiIndexPartialDeriv γ.1 u) 2 (volume.restrict (epigraph3 φ)) ^ 2) :=
              (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _).symm
          _ ≤ ENNReal.ofReal (S ^ 2) :=
              ENNReal.ofReal_le_ofReal (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ lpNorm_nonneg)
      calc ∫⁻ x in hypograph3 φ, ‖F α x‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ x in hypograph3 φ,
              ENNReal.ofReal (Cmax ^ 2 * (Nidx : ℝ)) *
                ∑ γ : multiIndicesEq 3 m,
                  ENNReal.ofReal (∫ s in Icc (1 : ℝ) 2,
                    (multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)) ^ 2) :=
            setLIntegral_mono' (isOpen_hypograph3 hφc).measurableSet hsum_sq_le
        _ = ENNReal.ofReal (Cmax ^ 2 * (Nidx : ℝ)) *
              ∫⁻ x in hypograph3 φ,
                ∑ γ : multiIndicesEq 3 m,
                  ENNReal.ofReal (∫ s in Icc (1 : ℝ) 2,
                    (multiIndexPartialDeriv γ.1 u (steinReflectMap φ M s x)) ^ 2) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Cmax ^ 2 * (Nidx : ℝ)) * ENNReal.ofReal (S ^ 2) :=
            mul_le_mul_right hsum_lint _
        _ = ENNReal.ofReal (Cmax ^ 2 * (Nidx : ℝ) * S ^ 2) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (B ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hNsq : (Nidx : ℝ) ≤ (Nidx : ℝ) ^ 2 := by nlinarith
            calc Cmax ^ 2 * (Nidx : ℝ) * S ^ 2
                ≤ Cmax ^ 2 * (Nidx : ℝ) ^ 2 * S ^ 2 := by
                  have := mul_le_mul_of_nonneg_left hNsq (sq_nonneg Cmax)
                  exact mul_le_mul_of_nonneg_right this (sq_nonneg S)
              _ = B ^ 2 := by simp [B, mul_pow]
    obtain ⟨hmem, hle⟩ := lpNorm_le_of_setLIntegral_hypograph hφc hcont_F.aestronglyMeasurable
      hB_nn hepi_bd hhyp_bd
    exact ⟨hmem, by simpa [B, S, mul_assoc] using hle⟩
  have hF_cd1 : ∀ α : multiIndicesLe 3 k, multiIndexAbs α.1 < k → ContDiff ℝ 1 (F α) :=
    fun α hlt ↦ (contDiff_one_gluedDeriv hM hφ N α.1 (by omega) hu hsupp).1
  have hF_pd : ∀ (α : multiIndicesLe 3 k) (hlt : multiIndexAbs α.1 < k) (j : Fin 3),
      partialDerivReal j (F α) =
        F ⟨α.1 + unitMultiIndex j, mem_multiIndicesLe.mpr
          (by rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]; omega)⟩ :=
    fun α hlt j ↦ (contDiff_one_gluedDeriv hM hφ N α.1 (by omega) hu hsupp).2 j
  refine ⟨F, hF_wd, fun α ↦ (hF_lp α).1, hF_epi, hF_zero, hF_cd1, hF_pd, fun m _ α hαm ↦ ?_⟩
  subst hαm
  exact (hF_lp α).2

end SteinSmoothExtension

end MeasureTheory
