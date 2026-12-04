module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignHoriz
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert0
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert1
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert2
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert3
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert4
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert5
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert6
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert7
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert8
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert9
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert10
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert11
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert12
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert13
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert14
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaCert15
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Finite-Height Riemann Hypothesis up to `T = 9019`

This module combines the kernel-verified horizontal-line certificate (`checkHoriz16 = true`) with
the 16 kernel-verified sign-change certificate blocks (`ZetaCert0` .. `ZetaCert15`) to prove:

1. `zetaZeroCount_9019`: `zetaZeroCount 9019 = 9000`.
2. `riemannHypothesis_9019`: every zero `ρ` of `riemannZeta` with `0 < ρ.re` and `|ρ.im| ≤ 9019`
   satisfies `ρ.re = 1 / 2` and `13 < |ρ.im|`.
-/

open Complex Real

namespace ExplicitPrimeAbundancy

public section

/-- Pure-`Nat` kernel verification of `Re ζ(σ + 9019 i) > 0` across all 16 subintervals of
`[1/2, 2]`. -/
theorem checkHoriz16_eq_true : checkHoriz16 = true := by
  decide

private theorem thetaShiftNat_9019_bounds :
    282957500000000000 ≤ thetaShiftNat (9019 * 1024) ∧
      thetaShiftNat (9019 * 1024) ≤ 282957502000000000 := by
  decide

/-- Exact count of nontrivial zeros of `riemannZeta` in the upper strip `0 < Im ρ ≤ 9019`. -/
theorem zetaZeroCount_9019 : zetaZeroCount 9019 = 9000 := by
  have hre := checkHoriz16_sound checkHoriz16_eq_true
  have hcnt := abs_zetaZeroCount_sub_lt_half_of_re_pos (T := 9019) (by norm_num) hre
  have hstir := abs_riemannSiegelTheta_sub_le (T := 9019) (by norm_num)
  have hth_err := (abs_thetaShiftNat_sub_thetaMain (tNum := 9019 * 1024)
    (by decide) le_rfl).1
  have h9019 : (((9019 * 1024 : ℕ) : ℝ) / 1024) = 9019 := by norm_num
  rw [h9019, thetaMain_eq] at hth_err
  have hnat := thetaShiftNat_9019_bounds
  have hnat_lo : (282957500000000000 : ℝ) ≤ (thetaShiftNat (9019 * 1024) : ℝ) := by
    exact_mod_cast hnat.1
  have hnat_hi : (thetaShiftNat (9019 * 1024) : ℝ) ≤ (282957502000000000 : ℝ) := by
    exact_mod_cast hnat.2
  have hSL : (signSL : ℝ) = 10000000000000 := by
    change ((10000000000000 : ℕ) : ℝ) = 10000000000000; norm_num
  have hS : (signS : ℝ) = 100000000 := by
    change ((100000000 : ℕ) : ℝ) = 100000000; norm_num
  rw [hSL, hS] at hth_err
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have hth_lo : (28270.616 : ℝ) ≤ riemannSiegelTheta 9019 := by
    have h1 := (abs_le.mp hth_err).2
    have h2 := (abs_le.mp hstir).1
    linarith
  have hth_hi : riemannSiegelTheta 9019 ≤ (28270.619 : ℝ) := by
    have h1 := (abs_le.mp hth_err).1
    have h2 := (abs_le.mp hstir).2
    linarith
  have hdiv_lo : (8998.81 : ℝ) < riemannSiegelTheta 9019 / π := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith
  have hdiv_hi : riemannSiegelTheta 9019 / π < (8998.83 : ℝ) := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith
  have hcnt_lo : (8999 : ℝ) < (zetaZeroCount 9019 : ℝ) := by
    have h1 := (abs_lt.mp hcnt).1
    linarith
  have hcnt_hi : (zetaZeroCount 9019 : ℝ) < (9001 : ℝ) := by
    have h1 := (abs_lt.mp hcnt).2
    linarith
  have hlt1 : 8999 < zetaZeroCount 9019 := by exact_mod_cast hcnt_lo
  have hlt2 : zetaZeroCount 9019 < 9001 := by exact_mod_cast hcnt_hi
  omega

/-- **Finite-height Riemann Hypothesis up to `T = 9019`**: every zero `ρ` of `riemannZeta` with
`0 < ρ.re` and `|ρ.im| ≤ 9019` lies on the critical line `ρ.re = 1 / 2` and satisfies
`13 < |ρ.im|`. -/
theorem riemannHypothesis_9019 {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : 0 < ρ.re)
    (him : |ρ.im| ≤ 9019) : ρ.re = 1 / 2 ∧ 13 < |ρ.im| := by
  have h01 := stitch_cert_zeros (by omega) (by decide) zetaCert0_zeros zetaCert1_zeros
  have h23 := stitch_cert_zeros (by omega) (by decide) zetaCert2_zeros zetaCert3_zeros
  have h45 := stitch_cert_zeros (by omega) (by decide) zetaCert4_zeros zetaCert5_zeros
  have h67 := stitch_cert_zeros (by omega) (by decide) zetaCert6_zeros zetaCert7_zeros
  have h89 := stitch_cert_zeros (by omega) (by decide) zetaCert8_zeros zetaCert9_zeros
  have h1011 := stitch_cert_zeros (by omega) (by decide) zetaCert10_zeros zetaCert11_zeros
  have h1213 := stitch_cert_zeros (by omega) (by decide) zetaCert12_zeros zetaCert13_zeros
  have h1415 := stitch_cert_zeros (by omega) (by decide) zetaCert14_zeros zetaCert15_zeros
  have h03 := stitch_cert_zeros (by omega) (by decide) h01 h23
  have h47 := stitch_cert_zeros (by omega) (by decide) h45 h67
  have h811 := stitch_cert_zeros (by omega) (by decide) h89 h1011
  have h1215 := stitch_cert_zeros (by omega) (by decide) h1213 h1415
  have h07 := stitch_cert_zeros (by omega) (by decide) h03 h47
  have h815 := stitch_cert_zeros (by omega) (by decide) h811 h1215
  have hall := stitch_cert_zeros (by omega) (by decide) h07 h815
  obtain ⟨_, _, _, Z, hZcard, hZmem⟩ := hall
  have hZcard' : Z.card = 9000 := by omega
  have hZ_pos : ∀ t ∈ Z, 0 < t ∧ t ≤ 9019 := by
    intro t ht
    obtain ⟨h1, h2, _⟩ := hZmem t ht
    have hlo : (((13312 : ℕ) : ℝ) / 1024) = 13 := by norm_num
    have hhi : (((9235456 : ℕ) : ℝ) / 1024) = 9019 := by norm_num
    rw [hlo] at h1
    rw [hhi] at h2
    exact ⟨by linarith, h2.le⟩
  have hZ_zero : ∀ t ∈ Z, riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 := fun t ht ↦
    (hardyZ_eq_zero_iff t).mp (hZmem t ht).2.2
  have hcount : zetaZeroCount 9019 ≤ Z.card := by
    rw [zetaZeroCount_9019, hZcard']
  obtain ⟨hre_eq, hmem⟩ :=
    riemannHypothesis_of_zetaZeroCount_le_card hZ_pos hZ_zero hcount hρ hre him
  have hgt13 : 13 < |ρ.im| := by
    have h1 := (hZmem |ρ.im| hmem).1
    have hlo : (((13312 : ℕ) : ℝ) / 1024) = 13 := by norm_num
    rwa [hlo] at h1
  exact ⟨hre_eq, hgt13⟩

end

end ExplicitPrimeAbundancy
