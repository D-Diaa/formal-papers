module

public import PaperLib.Dynamics.NilfactorGowers.AnisoGaussOrthog

import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Strong Type $(2, 2)$ Bounds for Anisotropic Gaussian–Dyadic Operators

This module proves:
1. `exists_lintegral_anisoGaussDyadicSq_sq_le`: strong type $(2, 2)$ for the anisotropic
   Gaussian–dyadic square function `anisoGaussDyadicSq` via martingale-difference decomposition and
   Schur's test on the geometric cross-scale decay from `AnisoGaussOrthog`.
2. `exists_lintegral_signedGaussDyadicOp_sq_le`: uniform strong type $(2, 2)$ for the
   Rademacher-signed finite-scale operator `signedGaussDyadicOp`, with constant independent of the
   cutoff `K` and of signs `ε` satisfying `|ε k| ≤ 1`, via Cotlar–Stein / Schur duality using
   self-adjointness of `G_k - E_k`.
-/

namespace MeasureTheory.ContinuousPolyVar

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

section StrongTypeTwo

/-- **Strong type $(2, 2)$** for the anisotropic Gaussian–dyadic square function
`anisoGaussDyadicSq`. -/
public theorem exists_lintegral_anisoGaussDyadicSq_sq_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : (Fin d → ℝ) → ℂ}, Measurable f → MemLp f 2 volume →
      ∫⁻ x : Fin d → ℝ, anisoGaussDyadicSq d f x ^ (2 : ℝ) ≤
        ENNReal.ofReal C * ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ (2 : ℝ) := by
  let B : ℝ := 12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d + 3 * Real.sqrt (d : ℝ)
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  let S : ℝ := 2 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))
  have hS_pos : 0 < S := by
    dsimp [S]
    exact div_pos (by norm_num) (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by norm_num) (by norm_num)))
  let C : ℝ := 3 * (4 / 3 * (12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d) ^ 2 +
    (B * S) ^ 2) + 1
  refine ⟨C, by dsimp [C]; positivity, fun {f} hf hf2 ↦ ?_⟩
  have hfn_fin : ∀ K : ℕ,
      ∑ k ∈ Finset.range (K + 1),
          ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvg d k f x - anisoDyadicAvg d k f x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal C * ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ (2 : ℝ) := by
    intro K
    set If : ℝ := (∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ (2 : ℝ)).toReal
    have hIf_ne := lintegral_enorm_sq_ne_top hf2
    have hIf_nn : 0 ≤ If := ENNReal.toReal_nonneg
    have hEm2 : ∀ m, MemLp (anisoDyadicAvg d m f) 2 volume :=
      fun m ↦ memLp_anisoDyadicAvg d m one_le_two hf hf2
    have hnorm2_sq : ∀ {u : (Fin d → ℝ) → ℂ}, AEStronglyMeasurable u volume →
        (eLpNorm u 2 volume).toReal ^ 2 = (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)).toReal := fun hu ↦ by
      rw [eLpNorm_two_toReal_eq_sqrt hu, Real.sq_sqrt ENNReal.toReal_nonneg]
    have hreal_bound : ∀ M : ℕ, K < M →
        ∑ k ∈ Finset.range (K + 1),
            (∫⁻ x : Fin d → ℝ,
              ‖anisoGaussAvg d k f x - anisoDyadicAvg d k f x‖ₑ ^ (2 : ℝ)).toReal ≤
          (3 * (4 / 3 * (12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d) ^ 2 + (B * S) ^ 2) +
            3 * ((K + 1 : ℕ) : ℝ) * (8 * (d : ℝ)) * (2 : ℝ) ^ (-(M - K : ℤ))) * If := by
      intro M hKM
      have hk_bound : ∀ k ∈ Finset.range (K + 1),
          (∫⁻ x : Fin d → ℝ,
            ‖anisoGaussAvg d k f x - anisoDyadicAvg d k f x‖ₑ ^ (2 : ℝ)).toReal ≤
            3 * ((12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d) ^ 2 *
              (4 : ℝ) ^ (-(k : ℤ)) * If) +
            3 * (B ^ 2 * S * ∑ m ∈ Finset.range M,
              (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) / 2) *
                (∫⁻ x, ‖anisoDyadicAvg d m f x -
                  anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ)).toReal) +
            3 * (8 * (d : ℝ) * (2 : ℝ) ^ (-(M - k : ℤ)) * If) := by
        intro k hk
        have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        let u0 : (Fin d → ℝ) → ℂ := fun x ↦
          anisoGaussAvg d k (fun y ↦ f y - anisoDyadicAvg d 0 f y) x -
            anisoDyadicAvg d k (fun y ↦ f y - anisoDyadicAvg d 0 f y) x
        let um : ℕ → (Fin d → ℝ) → ℂ := fun m x ↦
          anisoGaussAvg d k (fun y ↦ anisoDyadicAvg d m f y - anisoDyadicAvg d (m + 1) f y) x -
            anisoDyadicAvg d k (fun y ↦ anisoDyadicAvg d m f y - anisoDyadicAvg d (m + 1) f y) x
        let uM : (Fin d → ℝ) → ℂ := fun x ↦
          anisoGaussAvg d k (anisoDyadicAvg d M f) x -
            anisoDyadicAvg d k (anisoDyadicAvg d M f) x
        have hu0 : MemLp u0 2 volume :=
          memLp_gaussSubDyadic d k one_le_two ENNReal.ofNat_ne_top
            (hf.sub (measurable_anisoDyadicAvg d 0 f)) (hf2.sub (hEm2 0))
        have hum : ∀ m, MemLp (um m) 2 volume := fun m ↦
          memLp_gaussSubDyadic d k one_le_two ENNReal.ofNat_ne_top
            ((measurable_anisoDyadicAvg d m f).sub (measurable_anisoDyadicAvg d (m + 1) f))
            ((hEm2 m).sub (hEm2 (m + 1)))
        have huM : MemLp uM 2 volume :=
          memLp_gaussSubDyadic d k one_le_two ENNReal.ofNat_ne_top
            (measurable_anisoDyadicAvg d M f) (hEm2 M)
        have hDk_meas : AEStronglyMeasurable
            (fun x ↦ anisoGaussAvg d k f x - anisoDyadicAvg d k f x) volume :=
          ((measurable_anisoGaussAvg d k hf).sub
            (measurable_anisoDyadicAvg d k f)).aestronglyMeasurable
        have htri : eLpNorm (fun x ↦ anisoGaussAvg d k f x - anisoDyadicAvg d k f x) 2 volume ≤
            eLpNorm u0 2 volume + (∑ m ∈ Finset.range M, eLpNorm (um m) 2 volume) +
              eLpNorm uM 2 volume := by
          have hcongr := eLpNorm_congr_ae (p := 2) (μ := volume)
            (gaussSubDyadic_decomp_ae (k := k) (M := M) hf hf2)
          rw [hcongr]
          have hsum_fn : (fun x ↦ ∑ m ∈ Finset.range M, um m x) = ∑ m ∈ Finset.range M, um m := by
            ext x; simp
          have hsum_mem : MemLp (fun x ↦ ∑ m ∈ Finset.range M, um m x) 2 volume :=
            memLp_finsetSum (Finset.range M) fun m _ ↦ hum m
          have h1 : eLpNorm (fun x ↦ (u0 x + ∑ m ∈ Finset.range M, um m x) + uM x) 2 volume ≤
              eLpNorm (fun x ↦ u0 x + ∑ m ∈ Finset.range M, um m x) 2 volume +
                eLpNorm uM 2 volume :=
            eLpNorm_add_le one_le_two
          have h2 : eLpNorm (fun x ↦ u0 x + ∑ m ∈ Finset.range M, um m x) 2 volume ≤
              eLpNorm u0 2 volume + eLpNorm (fun x ↦ ∑ m ∈ Finset.range M, um m x) 2 volume :=
            eLpNorm_add_le one_le_two
          have h3 : eLpNorm (fun x ↦ ∑ m ∈ Finset.range M, um m x) 2 volume ≤
              ∑ m ∈ Finset.range M, eLpNorm (um m) 2 volume := by
            rw [hsum_fn]
            exact eLpNorm_sum_le one_le_two
          exact h1.trans (add_le_add (h2.trans (add_le_add le_rfl h3)) le_rfl)
        have htri_r :
            (eLpNorm (fun x ↦ anisoGaussAvg d k f x - anisoDyadicAvg d k f x) 2 volume).toReal ≤
            (eLpNorm u0 2 volume).toReal +
              (∑ m ∈ Finset.range M, (eLpNorm (um m) 2 volume).toReal) +
              (eLpNorm uM 2 volume).toReal := by
          have hsum_ne : ∑ m ∈ Finset.range M, eLpNorm (um m) 2 volume ≠ ⊤ :=
            ENNReal.sum_ne_top.mpr fun m _ ↦ (hum m).ne
          have hrhs_ne : eLpNorm u0 2 volume + (∑ m ∈ Finset.range M, eLpNorm (um m) 2 volume) +
              eLpNorm uM 2 volume ≠ ⊤ :=
            ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hu0.ne, hsum_ne⟩, huM.ne⟩
          have htr := ENNReal.toReal_mono hrhs_ne htri
          rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hu0.ne, hsum_ne⟩) huM.ne,
            ENNReal.toReal_add hu0.ne hsum_ne,
            ENNReal.toReal_sum fun m _ ↦ (hum m).ne] at htr
          exact htr
        have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 :=
          fun a b c ↦ by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
        have h0_sq : (eLpNorm u0 2 volume).toReal ^ 2 ≤
            (12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d) ^ 2 * (4 : ℝ) ^ (-(k : ℤ)) * If := by
          rw [hnorm2_sq hu0.aestronglyMeasurable]
          have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIf_ne)
            (lintegral_enorm_gaussSubDyadic_fine_sq_le (k := k) hf hf2)
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hle
          refine hle.trans_eq ?_
          rw [mul_pow, show ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 = (4 : ℝ) ^ (-(k : ℤ)) by
            rw [← zpow_natCast ((2 : ℝ) ^ _), ← zpow_mul, mul_comm, zpow_mul]; norm_num]
        have hM_sq : (eLpNorm uM 2 volume).toReal ^ 2 ≤
            8 * (d : ℝ) * (2 : ℝ) ^ (-(M - k : ℤ)) * If := by
          rw [hnorm2_sq huM.aestronglyMeasurable]
          have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIf_ne)
            (lintegral_enorm_gaussSubDyadic_coarse_sq_le (k := k) (M := M) (by omega) hf hf2)
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal
            (mul_nonneg (by positivity) (zpow_nonneg (by norm_num) _))] at hle
        have hm_sq : (∑ m ∈ Finset.range M, (eLpNorm (um m) 2 volume).toReal) ^ 2 ≤
            B ^ 2 * S * ∑ m ∈ Finset.range M,
              (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) / 2) *
                (∫⁻ x, ‖anisoDyadicAvg d m f x -
                  anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ)).toReal := by
          let w : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) / 2)
          let α : ℕ → ℝ := fun m ↦
            (∫⁻ x, ‖anisoDyadicAvg d m f x - anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ)).toReal
          have hterm_le : ∀ m ∈ Finset.range M,
              (eLpNorm (um m) 2 volume).toReal ≤ B * w m * Real.sqrt (α m) := by
            intro m _
            have hδne := lintegral_enorm_sq_ne_top ((hEm2 m).sub (hEm2 (m + 1)))
            have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hδne)
              (lintegral_enorm_gaussSubDyadic_dyadicDiff_sq_le (k := k) (m := m) hf hf2)
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hle
            change (∫⁻ x, ‖um m x‖ₑ ^ (2 : ℝ)).toReal ≤ (B * w m) ^ 2 * α m at hle
            rw [← hnorm2_sq (hum m).aestronglyMeasurable] at hle
            have hrhs : (B * w m) ^ 2 * α m = (B * w m * Real.sqrt (α m)) ^ 2 := by
              rw [mul_pow (B * w m) (Real.sqrt (α m)),
                Real.sq_sqrt (ENNReal.toReal_nonneg : 0 ≤ α m)]
            rw [hrhs] at hle
            exact le_of_sq_le_sq hle (by dsimp [w]; positivity)
          have hsum_le : ∑ m ∈ Finset.range M, (eLpNorm (um m) 2 volume).toReal ≤
              B * ∑ m ∈ Finset.range M, Real.sqrt (w m) * (Real.sqrt (w m) * Real.sqrt (α m)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun m hm ↦ (hterm_le m hm).trans_eq ?_
            rw [← mul_assoc (Real.sqrt (w m)), Real.mul_self_sqrt (by dsimp [w]; positivity)]
            ring
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
            (fun m ↦ Real.sqrt (w m)) (fun m ↦ Real.sqrt (w m) * Real.sqrt (α m))
          have hsq1 : ∀ m, Real.sqrt (w m) ^ 2 = w m := fun m ↦
            Real.sq_sqrt (by dsimp [w]; positivity)
          have hsq2 : ∀ m, (Real.sqrt (w m) * Real.sqrt (α m)) ^ 2 = w m * α m := fun m ↦ by
            rw [mul_pow, hsq1, Real.sq_sqrt ENNReal.toReal_nonneg]
          simp_rw [hsq1, hsq2] at hcs
          have hSw : ∑ m ∈ Finset.range M, w m ≤ S := by
            have hrew : ∀ m, w m = (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) * (1 / 2 : ℝ)) := fun m ↦ by
              dsimp [w]; rw [div_eq_mul_one_div]
            simp_rw [hrew]
            exact sum_two_rpow_neg_abs_le k M (by norm_num : (0 : ℝ) < 1 / 2)
          calc (∑ m ∈ Finset.range M, (eLpNorm (um m) 2 volume).toReal) ^ 2
              ≤ (B * ∑ m ∈ Finset.range M,
                  Real.sqrt (w m) * (Real.sqrt (w m) * Real.sqrt (α m))) ^ 2 :=
                sq_le_sq' ((neg_nonpos.mpr (mul_nonneg hB_nn
                  (Finset.sum_nonneg fun _ _ ↦ by positivity))).trans
                  (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)) hsum_le
            _ = B ^ 2 * (∑ m ∈ Finset.range M,
                  Real.sqrt (w m) * (Real.sqrt (w m) * Real.sqrt (α m))) ^ 2 := mul_pow _ _ _
            _ ≤ B ^ 2 * ((∑ m ∈ Finset.range M, w m) * ∑ m ∈ Finset.range M, w m * α m) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg B)
            _ ≤ B ^ 2 * (S * ∑ m ∈ Finset.range M, w m * α m) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSw
                  (Finset.sum_nonneg fun m _ ↦ mul_nonneg (by dsimp [w]; positivity)
                    ENNReal.toReal_nonneg)) (sq_nonneg B)
            _ = B ^ 2 * S * ∑ m ∈ Finset.range M, w m * α m := by ring
        rw [← hnorm2_sq hDk_meas]
        have hsq_tri := sq_le_sq' (by
          linarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x ↦ anisoGaussAvg d k f x -
            anisoDyadicAvg d k f x) 2 volume)]) htri_r
        have h3 := hsq3 (eLpNorm u0 2 volume).toReal
          (∑ m ∈ Finset.range M, (eLpNorm (um m) 2 volume).toReal) (eLpNorm uM 2 volume).toReal
        exact hsq_tri.trans (h3.trans (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left h0_sq (by norm_num))
          (mul_le_mul_of_nonneg_left hm_sq (by norm_num)))
          (mul_le_mul_of_nonneg_left hM_sq (by norm_num))))
      have hsum := Finset.sum_le_sum hk_bound
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      have hgeom4 : ∑ k ∈ Finset.range (K + 1), (4 : ℝ) ^ (-(k : ℤ)) ≤ 4 / 3 := by
        have hrew : ∀ k : ℕ, (4 : ℝ) ^ (-(k : ℤ)) = ((1 / 4 : ℝ)) ^ k := fun k ↦ by
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]
        simp_rw [hrew]
        rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1),
          show ((1 / 4 : ℝ) ^ (K + 1) - 1) / (1 / 4 - 1) =
            4 / 3 * (1 - (1 / 4 : ℝ) ^ (K + 1)) by ring]
        have : (1 / 4 : ℝ) ^ (K + 1) ≥ 0 := by positivity
        linarith
      have hterm1 : ∑ k ∈ Finset.range (K + 1),
            (12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d) ^ 2 * (4 : ℝ) ^ (-(k : ℤ)) * If ≤
          4 / 3 * (12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d) ^ 2 * If := by
        have : ∑ k ∈ Finset.range (K + 1),
              (12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d) ^ 2 * (4 : ℝ) ^ (-(k : ℤ)) * If =
            (12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d) ^ 2 * If *
              ∑ k ∈ Finset.range (K + 1), (4 : ℝ) ^ (-(k : ℤ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [this]
        exact (mul_le_mul_of_nonneg_left hgeom4 (by positivity)).trans_eq (by ring)
      have hterm2 : B ^ 2 * S * ∑ k ∈ Finset.range (K + 1),
            ∑ m ∈ Finset.range M,
              (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) / 2) *
                (∫⁻ x, ‖anisoDyadicAvg d m f x -
                  anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ)).toReal ≤
          (B * S) ^ 2 * If := by
        rw [Finset.sum_comm]
        have hinner : ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range (K + 1),
              (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) / 2) *
                (∫⁻ x, ‖anisoDyadicAvg d m f x -
                  anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ)).toReal ≤
            S * If := by
          calc ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range (K + 1),
                  (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) / 2) *
                    (∫⁻ x, ‖anisoDyadicAvg d m f x -
                      anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ)).toReal
              = ∑ m ∈ Finset.range M,
                  (∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) / 2)) *
                    (∫⁻ x, ‖anisoDyadicAvg d m f x -
                      anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ)).toReal :=
                Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
            _ ≤ ∑ m ∈ Finset.range M,
                  S * (∫⁻ x, ‖anisoDyadicAvg d m f x -
                    anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ)).toReal := by
                refine Finset.sum_le_sum fun m _ ↦
                  mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
                have habs_sym : ∀ k : ℕ, (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) / 2) =
                    (2 : ℝ) ^ (-(|(m : ℤ) - k| : ℝ) * (1 / 2 : ℝ)) := fun k ↦ by
                  rw [Int.cast_natCast, abs_sub_comm, ← Int.cast_natCast (R := ℝ) m,
                    div_eq_mul_one_div]
                simp_rw [habs_sym]
                exact sum_two_rpow_neg_abs_le m (K + 1) (by norm_num : (0 : ℝ) < 1 / 2)
            _ = S * ∑ m ∈ Finset.range M,
                  (∫⁻ x, ‖anisoDyadicAvg d m f x -
                    anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ)).toReal :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ S * If := by
                refine mul_le_mul_of_nonneg_left ?_ hS_pos.le
                have hsum_ne : ∀ m ∈ Finset.range M,
                    ∫⁻ x, ‖anisoDyadicAvg d m f x -
                      anisoDyadicAvg d (m + 1) f x‖ₑ ^ (2 : ℝ) ≠ ⊤ :=
                  fun m _ ↦ lintegral_enorm_sq_ne_top ((hEm2 m).sub (hEm2 (m + 1)))
                rw [← ENNReal.toReal_sum hsum_ne]
                exact ENNReal.toReal_mono hIf_ne (sum_lintegral_enorm_dyadicDiff_sq_le M hf hf2)
        calc B ^ 2 * S * ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range (K + 1), _
            ≤ B ^ 2 * S * (S * If) := mul_le_mul_of_nonneg_left hinner (by positivity)
          _ = (B * S) ^ 2 * If := by ring
      have hterm3 : ∑ k ∈ Finset.range (K + 1),
            8 * (d : ℝ) * (2 : ℝ) ^ (-(M - k : ℤ)) * If ≤
          ((K + 1 : ℕ) : ℝ) * (8 * (d : ℝ)) * (2 : ℝ) ^ (-(M - K : ℤ)) * If := by
        calc ∑ k ∈ Finset.range (K + 1), 8 * (d : ℝ) * (2 : ℝ) ^ (-(M - k : ℤ)) * If
            ≤ ∑ _k ∈ Finset.range (K + 1), 8 * (d : ℝ) * (2 : ℝ) ^ (-(M - K : ℤ)) * If := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ?_ (by positivity)) hIf_nn
              exact zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = ((K + 1 : ℕ) : ℝ) * (8 * (d : ℝ)) * (2 : ℝ) ^ (-(M - K : ℤ)) * If := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      calc ∑ k ∈ Finset.range (K + 1),
              (∫⁻ x : Fin d → ℝ,
                ‖anisoGaussAvg d k f x - anisoDyadicAvg d k f x‖ₑ ^ (2 : ℝ)).toReal
          ≤ 3 * (4 / 3 * (12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d) ^ 2 * If) +
            3 * ((B * S) ^ 2 * If) +
            3 * (((K + 1 : ℕ) : ℝ) * (8 * (d : ℝ)) * (2 : ℝ) ^ (-(M - K : ℤ)) * If) :=
            hsum.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hterm1 (by norm_num))
              (mul_le_mul_of_nonneg_left hterm2 (by norm_num)))
              (mul_le_mul_of_nonneg_left hterm3 (by norm_num)))
        _ = _ := by ring
    obtain ⟨L, hL⟩ := exists_nat_gt (3 * ((K + 1 : ℕ) : ℝ) * (8 * (d : ℝ)))
    let M0 : ℕ := K + L + 1
    have htail_le :
        3 * ((K + 1 : ℕ) : ℝ) * (8 * (d : ℝ)) * (2 : ℝ) ^ (-(M0 - K : ℤ)) ≤ 1 := by
      rw [show -(M0 - K : ℤ) = -((L + 1 : ℕ) : ℤ) by dsimp [M0]; omega,
        zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_one (by positivity)]
      have hpow : (L : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
        have h1 : (L : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast Nat.lt_two_pow_self
        have h2 : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (L + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ L)
        linarith
      linarith
    have hfinal_r : ∑ k ∈ Finset.range (K + 1),
        (∫⁻ x : Fin d → ℝ,
          ‖anisoGaussAvg d k f x - anisoDyadicAvg d k f x‖ₑ ^ (2 : ℝ)).toReal ≤ C * If := by
      have h := hreal_bound M0 (by dsimp [M0]; omega)
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hIf_nn)
      dsimp [C]; linarith
    have hterm_ne : ∀ k ∈ Finset.range (K + 1),
        ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvg d k f x - anisoDyadicAvg d k f x‖ₑ ^ (2 : ℝ) ≠ ⊤ :=
      fun k _ ↦ lintegral_enorm_sq_ne_top
        (memLp_gaussSubDyadic d k one_le_two ENNReal.ofNat_ne_top hf hf2)
    rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr hterm_ne), ENNReal.toReal_sum hterm_ne,
      ← ENNReal.ofReal_toReal hIf_ne, ← ENNReal.ofReal_mul (by dsimp [C]; positivity)]
    exact ENNReal.ofReal_le_ofReal hfinal_r
  have hsq : ∀ x, anisoGaussDyadicSq d f x ^ (2 : ℝ) =
      ∑' k : ℕ, ‖anisoGaussAvg d k f x - anisoDyadicAvg d k f x‖ₑ ^ (2 : ℝ) := fun x ↦ by
    rw [anisoGaussDyadicSq_def, ← ENNReal.rpow_mul]; norm_num
  simp_rw [hsq]
  rw [lintegral_tsum (f := fun k x ↦ ‖anisoGaussAvg d k f x - anisoDyadicAvg d k f x‖ₑ ^ (2 : ℝ))
      fun k ↦ (((measurable_anisoGaussAvg d k hf).sub
        (measurable_anisoDyadicAvg d k f)).eNorm.pow_const _).aemeasurable,
    ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N ↦ by
    cases N with
    | zero => simp
    | succ K => exact hfn_fin K

/-- **Uniform strong type $(2, 2)$** for the Rademacher-signed finite-scale operator
`signedGaussDyadicOp`, with constant independent of cutoff `K` and signs `ε` (`|ε k| ≤ 1`). -/
public theorem exists_lintegral_signedGaussDyadicOp_sq_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (ε : Fin (K + 1) → ℝ), (∀ k, |ε k| ≤ 1) →
      ∀ {f : (Fin d → ℝ) → ℂ}, Measurable f → MemLp f 2 volume →
        ∫⁻ x : Fin d → ℝ, ‖signedGaussDyadicOp d K ε f x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal C * ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ (2 : ℝ) := by
  let B : ℝ := 12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d + 3 * Real.sqrt (d : ℝ)
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  let S8 : ℝ := 2 / (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))
  have hS8_pos : 0 < S8 := by
    dsimp [S8]
    exact div_pos (by norm_num) (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by norm_num) (by norm_num)))
  let A : ℝ := 72 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d + B * S8 ^ 2 + 1
  have hA_pos : 0 < A := by dsimp [A]; positivity
  refine ⟨A ^ 2, sq_pos_of_pos hA_pos, fun K ε hε {f} hf hf2 ↦ ?_⟩
  let Tf : (Fin d → ℝ) → ℂ := signedGaussDyadicOp d K ε f
  let g : (Fin d → ℝ) → ℂ := fun x ↦ starRingEnd ℂ (Tf x)
  have hTf_meas : Measurable Tf := measurable_signedGaussDyadicOp d K ε hf
  have hTf2 : MemLp Tf 2 volume := by
    have hterm : ∀ k : Fin (K + 1), MemLp (fun x ↦ (ε k : ℂ) *
        (anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x)) 2 volume := fun k ↦
      (memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top hf hf2).const_mul (ε k : ℂ)
    exact memLp_finsetSum Finset.univ fun k _ ↦ hterm k
  have hg_meas : Measurable g := Complex.continuous_conj.measurable.comp hTf_meas
  have hg2 : MemLp g 2 volume := by
    have heq : ∀ x, ‖g x‖ₑ = ‖Tf x‖ₑ := fun x ↦ by simp [g, eNorm_eq_nnNorm]
    rw [MemLp, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg_meas.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    simp_rw [heq]
    rw [← eLpNorm'_eq_lintegral_eNorm,
      ← eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hTf_meas.aestronglyMeasurable]
    exact hTf2
  have hIf_ne := lintegral_enorm_sq_ne_top hf2
  have hITf_ne := lintegral_enorm_sq_ne_top hTf2
  set If : ℝ := (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ)).toReal
  set IT : ℝ := (∫⁻ x, ‖Tf x‖ₑ ^ (2 : ℝ)).toReal
  have hIf_nn : 0 ≤ If := ENNReal.toReal_nonneg
  have hIT_nn : 0 ≤ IT := ENNReal.toReal_nonneg
  have hCS_int : ∀ {u v : (Fin d → ℝ) → ℂ}, MemLp u 2 volume → MemLp v 2 volume →
      ‖∫ x : Fin d → ℝ, u x * v x‖ ≤
        Real.sqrt (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)).toReal *
          Real.sqrt (∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ)).toReal := by
    intro u v hu hv
    have hle : ‖∫ x, u x * v x‖ₑ ≤ ∫⁻ x, ‖u x‖ₑ * ‖v x‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
      exact lintegral_congr fun x ↦ eNorm_mul (u x) (v x)
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      hu.aestronglyMeasurable.eNorm hv.aestronglyMeasurable.eNorm
    have hrhs_ne : (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (lintegral_enorm_sq_ne_top hu))
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (lintegral_enorm_sq_ne_top hv))
    have hreal := ENNReal.toReal_mono hrhs_ne (hle.trans hholder)
    rw [toReal_eNorm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hreal
    exact hreal
  have hIT_eq : IT = ‖∫ x : Fin d → ℝ, Tf x * g x‖ := by
    have hint_sq : Integrable (fun x ↦ ‖Tf x‖ ^ 2) volume := integrable_sq_of_memLp_two hTf2
    have hpt : ∀ x, Tf x * g x = ((‖Tf x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
      dsimp [g]; rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [hpt]
    rw [integral_complex_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hconv : ∫⁻ x, ‖Tf x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖Tf x‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [show IT = (∫⁻ x, ‖Tf x‖ₑ ^ (2 : ℝ)).toReal from rfl, hconv,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hIg_eq : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)).toReal = IT := by
    congr 1; exact lintegral_congr fun x ↦ by simp [g, eNorm_eq_nnNorm]
  have hM_bound : ∀ M : ℕ, K < M →
      IT ≤ (72 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d + B * S8 ^ 2 +
        3 * ((K + 1 : ℕ) : ℝ) * Real.sqrt (8 * (d : ℝ)) *
          (2 : ℝ) ^ (-(M - K : ℤ) / (2 : ℝ))) * Real.sqrt If * Real.sqrt IT := by
    intro M hKM
    have hEmf2 : ∀ m, MemLp (anisoDyadicAvg d m f) 2 volume :=
      fun m ↦ memLp_anisoDyadicAvg d m one_le_two hf hf2
    have hEmg2 : ∀ m, MemLp (anisoDyadicAvg d m g) 2 volume :=
      fun m ↦ memLp_anisoDyadicAvg d m one_le_two hg_meas hg2
    let f0 : (Fin d → ℝ) → ℂ := fun y ↦ f y - anisoDyadicAvg d 0 f y
    let fm : ℕ → (Fin d → ℝ) → ℂ := fun m y ↦
      anisoDyadicAvg d m f y - anisoDyadicAvg d (m + 1) f y
    let fM : (Fin d → ℝ) → ℂ := anisoDyadicAvg d M f
    let g0 : (Fin d → ℝ) → ℂ := fun y ↦ g y - anisoDyadicAvg d 0 g y
    let gn : ℕ → (Fin d → ℝ) → ℂ := fun n y ↦
      anisoDyadicAvg d n g y - anisoDyadicAvg d (n + 1) g y
    let gM : (Fin d → ℝ) → ℂ := anisoDyadicAvg d M g
    have hf0_m : Measurable f0 := hf.sub (measurable_anisoDyadicAvg d 0 f)
    have hfm_m : ∀ m, Measurable (fm m) := fun m ↦
      (measurable_anisoDyadicAvg d m f).sub (measurable_anisoDyadicAvg d (m + 1) f)
    have hfM_m : Measurable fM := measurable_anisoDyadicAvg d M f
    have hg0_m : Measurable g0 := hg_meas.sub (measurable_anisoDyadicAvg d 0 g)
    have hgn_m : ∀ n, Measurable (gn n) := fun n ↦
      (measurable_anisoDyadicAvg d n g).sub (measurable_anisoDyadicAvg d (n + 1) g)
    have hgM_m : Measurable gM := measurable_anisoDyadicAvg d M g
    have hf0_2 : MemLp f0 2 volume := hf2.sub (hEmf2 0)
    have hfm_2 : ∀ m, MemLp (fm m) 2 volume := fun m ↦ (hEmf2 m).sub (hEmf2 (m + 1))
    have hfM_2 : MemLp fM 2 volume := hEmf2 M
    have hg0_2 : MemLp g0 2 volume := hg2.sub (hEmg2 0)
    have hgn_2 : ∀ n, MemLp (gn n) 2 volume := fun n ↦ (hEmg2 n).sub (hEmg2 (n + 1))
    have hgM_2 : MemLp gM 2 volume := hEmg2 M
    let f1 : (Fin d → ℝ) → ℂ := fun x ↦ ∑ m ∈ Finset.range M, fm m x
    have hf1_eq : f1 = fun x ↦ anisoDyadicAvg d 0 f x - anisoDyadicAvg d M f x := by
      ext x; dsimp [f1, fm]
      have htele : ∀ N : ℕ,
          ∑ m ∈ Finset.range N, (anisoDyadicAvg d m f x - anisoDyadicAvg d (m + 1) f x) =
            anisoDyadicAvg d 0 f x - anisoDyadicAvg d N f x := fun N ↦ by
        induction N with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring
      exact htele M
    have hf1_2 : MemLp f1 2 volume := by rw [hf1_eq]; exact (hEmf2 0).sub (hEmf2 M)
    have hf1_L2_le : Real.sqrt (∫⁻ x, ‖f1 x‖ₑ ^ (2 : ℝ)).toReal ≤ 2 * Real.sqrt If := by
      have hcomb : eLpNorm f1 2 volume ≤ eLpNorm f 2 volume + eLpNorm f 2 volume := by
        have hfn : f1 = anisoDyadicAvg d 0 f + (-anisoDyadicAvg d M f) := by
          rw [hf1_eq]; ext x; simp [sub_eq_add_neg]
        rw [hfn]
        refine (eLpNorm_add_le one_le_two).trans ?_
        rw [eLpNorm_neg]
        exact add_le_add (eLpNorm_anisoDyadicAvg_le d 0 one_le_two hf)
          (eLpNorm_anisoDyadicAvg_le d M one_le_two hf)
      have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf2.ne, hf2.ne⟩) hcomb
      rw [ENNReal.toReal_add hf2.ne hf2.ne, eLpNorm_two_toReal_eq_sqrt hf1_2.aestronglyMeasurable,
        eLpNorm_two_toReal_eq_sqrt hf2.aestronglyMeasurable] at hr
      linarith
    have hsum_int : ∫ x, Tf x * g x =
        ∑ k : Fin (K + 1), (ε k : ℂ) *
          ∫ x, (anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) * g x := by
      have hint_k : ∀ k : Fin (K + 1),
          Integrable (fun x ↦ (ε k : ℂ) *
            (anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) * g x) volume := fun k ↦
        memLp_one_iff_integrable.mp
          (((memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top hf hf2).const_mul _).mul
            hg2)
      calc ∫ x, Tf x * g x
          = ∫ x, ∑ k : Fin (K + 1), (ε k : ℂ) *
              (anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) * g x := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp [Tf]; rw [signedGaussDyadicOp_def, Finset.sum_mul]
        _ = ∑ k : Fin (K + 1), ∫ x, (ε k : ℂ) *
              (anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) * g x :=
            integral_finsetSum Finset.univ fun k _ ↦ hint_k k
        _ = ∑ k : Fin (K + 1), (ε k : ℂ) *
              ∫ x, (anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) * g x := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp_rw [mul_assoc]; rw [integral_const_mul]
    have hk_decomp : ∀ k : Fin (K + 1),
        ∫ x, (anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) * g x =
          (∫ x, (anisoGaussAvg d k.1 f0 x - anisoDyadicAvg d k.1 f0 x) * g x) +
          (∫ x, (anisoGaussAvg d k.1 fM x - anisoDyadicAvg d k.1 fM x) * g x) +
          (∫ x, f1 x * (anisoGaussAvg d k.1 g0 x - anisoDyadicAvg d k.1 g0 x)) +
          (∫ x, f1 x * (anisoGaussAvg d k.1 gM x - anisoDyadicAvg d k.1 gM x)) +
          ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
            ∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * gn n x := by
      intro k
      have h1 : ∫ x, (anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) * g x =
          (∫ x, (anisoGaussAvg d k.1 f0 x - anisoDyadicAvg d k.1 f0 x) * g x) +
          (∑ m ∈ Finset.range M,
            ∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * g x) +
          (∫ x, (anisoGaussAvg d k.1 fM x - anisoDyadicAvg d k.1 fM x) * g x) := by
        have hcongr : ∫ x, (anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) * g x =
            ∫ x, ((anisoGaussAvg d k.1 f0 x - anisoDyadicAvg d k.1 f0 x) * g x +
              (∑ m ∈ Finset.range M,
                (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * g x) +
              (anisoGaussAvg d k.1 fM x - anisoDyadicAvg d k.1 fM x) * g x) := by
          refine integral_congr_ae ?_
          filter_upwards [gaussSubDyadic_decomp_ae (k := k.1) (M := M) hf hf2] with x hx
          rw [hx]; simp only [add_mul, Finset.sum_mul]; rfl
        rw [hcongr]
        have hi0 : Integrable (fun x ↦ (anisoGaussAvg d k.1 f0 x - anisoDyadicAvg d k.1 f0 x) * g x)
            volume := memLp_one_iff_integrable.mp
          ((memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top hf0_m hf0_2).mul hg2)
        have him : ∀ m, Integrable (fun x ↦
            (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * g x) volume :=
          fun m ↦ memLp_one_iff_integrable.mp
            ((memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top (hfm_m m) (hfm_2 m)).mul
              hg2)
        have hiM : Integrable (fun x ↦ (anisoGaussAvg d k.1 fM x - anisoDyadicAvg d k.1 fM x) * g x)
            volume := memLp_one_iff_integrable.mp
          ((memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top hfM_m hfM_2).mul hg2)
        have hisum : Integrable (fun x ↦ ∑ m ∈ Finset.range M,
            (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * g x) volume :=
          integrable_finsetSum (Finset.range M) fun m _ ↦ him m
        have hi0sum : Integrable (fun x ↦
            (anisoGaussAvg d k.1 f0 x - anisoDyadicAvg d k.1 f0 x) * g x +
              ∑ m ∈ Finset.range M,
                (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * g x) volume :=
          hi0.add hisum
        have ha1 := integral_add hi0sum hiM
        have ha2 := integral_add hi0 hisum
        rw [ha1, ha2, integral_finsetSum (Finset.range M) fun m _ ↦ him m]
      have hmid : ∑ m ∈ Finset.range M,
            ∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * g x =
          (∫ x, f1 x * (anisoGaussAvg d k.1 g0 x - anisoDyadicAvg d k.1 g0 x)) +
          (∫ x, f1 x * (anisoGaussAvg d k.1 gM x - anisoDyadicAvg d k.1 gM x)) +
          ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
            ∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * gn n x := by
        simp_rw [fun m ↦ integral_gaussSubDyadic_mul (k := k.1) (hfm_m m) hg_meas (hfm_2 m) hg2]
        have hfis := integral_finsetSum (Finset.range M)
          (f := fun m x ↦ fm m x * (anisoGaussAvg d k.1 g x - anisoDyadicAvg d k.1 g x))
          fun m _ ↦ memLp_one_iff_integrable.mp
            ((hfm_2 m).mul (memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top hg_meas hg2))
        rw [← hfis]
        have hsum_f1 : ∫ x, ∑ m ∈ Finset.range M,
              fm m x * (anisoGaussAvg d k.1 g x - anisoDyadicAvg d k.1 g x) =
            ∫ x, f1 x * (anisoGaussAvg d k.1 g x - anisoDyadicAvg d k.1 g x) :=
          integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [f1]; rw [Finset.sum_mul])
        rw [hsum_f1]
        have hcongr_g : ∫ x, f1 x * (anisoGaussAvg d k.1 g x - anisoDyadicAvg d k.1 g x) =
            ∫ x, (f1 x * (anisoGaussAvg d k.1 g0 x - anisoDyadicAvg d k.1 g0 x) +
              (∑ n ∈ Finset.range M,
                f1 x * (anisoGaussAvg d k.1 (gn n) x - anisoDyadicAvg d k.1 (gn n) x)) +
              f1 x * (anisoGaussAvg d k.1 gM x - anisoDyadicAvg d k.1 gM x)) := by
          refine integral_congr_ae ?_
          filter_upwards [gaussSubDyadic_decomp_ae (k := k.1) (M := M) hg_meas hg2] with x hx
          rw [hx]; simp only [mul_add, Finset.mul_sum]; rfl
        rw [hcongr_g]
        have hj0 : Integrable
            (fun x ↦ f1 x * (anisoGaussAvg d k.1 g0 x - anisoDyadicAvg d k.1 g0 x)) volume :=
          memLp_one_iff_integrable.mp
            (hf1_2.mul (memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top hg0_m hg0_2))
        have hjn : ∀ n, Integrable (fun x ↦
            f1 x * (anisoGaussAvg d k.1 (gn n) x - anisoDyadicAvg d k.1 (gn n) x)) volume :=
          fun n ↦ memLp_one_iff_integrable.mp
            (hf1_2.mul (memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top
              (hgn_m n) (hgn_2 n)))
        have hjM : Integrable
            (fun x ↦ f1 x * (anisoGaussAvg d k.1 gM x - anisoDyadicAvg d k.1 gM x)) volume :=
          memLp_one_iff_integrable.mp
            (hf1_2.mul (memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top hgM_m hgM_2))
        have hjsum : Integrable (fun x ↦ ∑ n ∈ Finset.range M,
            f1 x * (anisoGaussAvg d k.1 (gn n) x - anisoDyadicAvg d k.1 (gn n) x)) volume :=
          integrable_finsetSum (Finset.range M) fun n _ ↦ hjn n
        have hj0sum : Integrable (fun x ↦
            f1 x * (anisoGaussAvg d k.1 g0 x - anisoDyadicAvg d k.1 g0 x) +
              ∑ n ∈ Finset.range M,
                f1 x * (anisoGaussAvg d k.1 (gn n) x - anisoDyadicAvg d k.1 (gn n) x)) volume :=
          hj0.add hjsum
        have hb1 := integral_add hj0sum hjM
        have hb2 := integral_add hj0 hjsum
        rw [hb1, hb2, integral_finsetSum (Finset.range M) fun n _ ↦ hjn n]
        have hmn : ∑ n ∈ Finset.range M,
              ∫ x, f1 x * (anisoGaussAvg d k.1 (gn n) x - anisoDyadicAvg d k.1 (gn n) x) =
            ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
              ∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * gn n x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hexp : ∫ x, f1 x * (anisoGaussAvg d k.1 (gn n) x - anisoDyadicAvg d k.1 (gn n) x) =
              ∑ m ∈ Finset.range M,
                ∫ x, fm m x * (anisoGaussAvg d k.1 (gn n) x - anisoDyadicAvg d k.1 (gn n) x) := by
            have hfis2 := integral_finsetSum (Finset.range M)
              (f := fun m x ↦
                fm m x * (anisoGaussAvg d k.1 (gn n) x - anisoDyadicAvg d k.1 (gn n) x))
              fun m _ ↦ memLp_one_iff_integrable.mp
                ((hfm_2 m).mul (memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top
                  (hgn_m n) (hgn_2 n)))
            rw [← hfis2]
            exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [f1]; rw [Finset.sum_mul])
          rw [hexp]
          exact Finset.sum_congr rfl fun m _ ↦
            (integral_gaussSubDyadic_mul (hfm_m m) (hgn_m n) (hfm_2 m) (hgn_2 n)).symm
        rw [hmn]; ring
      rw [h1, hmid]; ring
    have hge_tri : IT ≤
        (∑ k : Fin (K + 1), ‖∫ x, (anisoGaussAvg d k.1 f0 x - anisoDyadicAvg d k.1 f0 x) * g x‖) +
        (∑ k : Fin (K + 1), ‖∫ x, (anisoGaussAvg d k.1 fM x - anisoDyadicAvg d k.1 fM x) * g x‖) +
        (∑ k : Fin (K + 1), ‖∫ x, f1 x * (anisoGaussAvg d k.1 g0 x - anisoDyadicAvg d k.1 g0 x)‖) +
        (∑ k : Fin (K + 1), ‖∫ x, f1 x * (anisoGaussAvg d k.1 gM x - anisoDyadicAvg d k.1 gM x)‖) +
        (∑ k : Fin (K + 1), ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
          ‖∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * gn n x‖) := by
      rw [hIT_eq, hsum_int]
      calc ‖∑ k : Fin (K + 1), (ε k : ℂ) *
              ∫ x, (anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) * g x‖
          ≤ ∑ k : Fin (K + 1), ‖(ε k : ℂ) *
              ∫ x, (anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) * g x‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin (K + 1),
              ‖∫ x, (anisoGaussAvg d k.1 f x - anisoDyadicAvg d k.1 f x) * g x‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, Complex.norm_real]
            exact mul_le_of_le_one_left (norm_nonneg _) (hε k)
        _ ≤ _ := by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [hk_decomp k]
            have h1 := norm_add_le
              ((∫ x, (anisoGaussAvg d k.1 f0 x - anisoDyadicAvg d k.1 f0 x) * g x) +
                (∫ x, (anisoGaussAvg d k.1 fM x - anisoDyadicAvg d k.1 fM x) * g x) +
                (∫ x, f1 x * (anisoGaussAvg d k.1 g0 x - anisoDyadicAvg d k.1 g0 x)) +
                (∫ x, f1 x * (anisoGaussAvg d k.1 gM x - anisoDyadicAvg d k.1 gM x)))
              (∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
                ∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * gn n x)
            have h2 := norm_add_le
              ((∫ x, (anisoGaussAvg d k.1 f0 x - anisoDyadicAvg d k.1 f0 x) * g x) +
                (∫ x, (anisoGaussAvg d k.1 fM x - anisoDyadicAvg d k.1 fM x) * g x) +
                (∫ x, f1 x * (anisoGaussAvg d k.1 g0 x - anisoDyadicAvg d k.1 g0 x)))
              (∫ x, f1 x * (anisoGaussAvg d k.1 gM x - anisoDyadicAvg d k.1 gM x))
            have h3 := norm_add_le
              ((∫ x, (anisoGaussAvg d k.1 f0 x - anisoDyadicAvg d k.1 f0 x) * g x) +
                (∫ x, (anisoGaussAvg d k.1 fM x - anisoDyadicAvg d k.1 fM x) * g x))
              (∫ x, f1 x * (anisoGaussAvg d k.1 g0 x - anisoDyadicAvg d k.1 g0 x))
            have h4 := norm_add_le
              (∫ x, (anisoGaussAvg d k.1 f0 x - anisoDyadicAvg d k.1 f0 x) * g x)
              (∫ x, (anisoGaussAvg d k.1 fM x - anisoDyadicAvg d k.1 fM x) * g x)
            have h5 : ‖∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
                ∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * gn n x‖ ≤
                ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
                ‖∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * gn n x‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
            exact h1.trans (add_le_add (h2.trans (add_le_add
              (h3.trans (add_le_add h4 le_rfl)) le_rfl)) h5)
    have hgeom2 : ∑ k : Fin (K + 1), (2 : ℝ) ^ (-(k.1 : ℤ)) ≤ 2 := by
      have hrew : ∀ k : Fin (K + 1), (2 : ℝ) ^ (-(k.1 : ℤ)) = (1 / 2 : ℝ) ^ k.1 := fun k ↦ by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      simp_rw [hrew, Fin.sum_univ_eq_sum_range (fun j ↦ (1 / 2 : ℝ) ^ j)]
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
        show ((1 / 2 : ℝ) ^ (K + 1) - 1) / (1 / 2 - 1) =
          2 * (1 - (1 / 2 : ℝ) ^ (K + 1)) by ring]
      have : (1 / 2 : ℝ) ^ (K + 1) ≥ 0 := by positivity
      linarith
    have hfine_sqrt : ∀ {u : (Fin d → ℝ) → ℂ} (hu : Measurable u) (hu2 : MemLp u 2 volume) (k : ℕ),
        Real.sqrt (∫⁻ x, ‖anisoGaussAvg d k (fun y ↦ u y - anisoDyadicAvg d 0 u y) x -
          anisoDyadicAvg d k (fun y ↦ u y - anisoDyadicAvg d 0 u y) x‖ₑ ^ (2 : ℝ)).toReal ≤
          12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d * (2 : ℝ) ^ (-(k : ℤ)) *
            Real.sqrt (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)).toReal := by
      intro u hu hu2 k
      have h1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_enorm_sq_ne_top hu2))
        (lintegral_enorm_gaussSubDyadic_fine_sq_le (k := k) hu hu2)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h1
      calc Real.sqrt _
          ≤ Real.sqrt ((12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d *
              (2 : ℝ) ^ (-(k : ℤ))) ^ 2 * (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)).toReal) := Real.sqrt_le_sqrt h1
        _ = 12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d * (2 : ℝ) ^ (-(k : ℤ)) *
              Real.sqrt (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)).toReal := by
            rw [Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq (mul_nonneg (by positivity) (zpow_nonneg (by norm_num) _))]
    have hcoarse_sqrt : ∀ {u : (Fin d → ℝ) → ℂ} (hu : Measurable u) (hu2 : MemLp u 2 volume)
        (k : Fin (K + 1)),
        Real.sqrt (∫⁻ x, ‖anisoGaussAvg d k.1 (anisoDyadicAvg d M u) x -
          anisoDyadicAvg d k.1 (anisoDyadicAvg d M u) x‖ₑ ^ (2 : ℝ)).toReal ≤
          Real.sqrt (8 * (d : ℝ)) * (2 : ℝ) ^ (-(M - K : ℤ) / (2 : ℝ)) *
            Real.sqrt (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)).toReal := by
      intro u hu hu2 k
      have h1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_enorm_sq_ne_top hu2))
        (lintegral_enorm_gaussSubDyadic_coarse_sq_le (k := k.1) (M := M) (by omega) hu hu2)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (mul_nonneg (by positivity) (zpow_nonneg (by norm_num) _))] at h1
      have hpow : (2 : ℝ) ^ (-(M - k.1 : ℤ)) ≤ (2 : ℝ) ^ (-(M - K : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 := h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) ENNReal.toReal_nonneg)
      calc Real.sqrt _
          ≤ Real.sqrt (8 * (d : ℝ) * (2 : ℝ) ^ (-(M - K : ℤ)) *
              (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)).toReal) := Real.sqrt_le_sqrt h2
        _ = Real.sqrt (8 * (d : ℝ)) * (2 : ℝ) ^ (-(M - K : ℤ) / (2 : ℝ)) *
              Real.sqrt (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ)).toReal := by
            rw [Real.sqrt_mul (mul_nonneg (by positivity) (zpow_nonneg (by norm_num) _)),
              Real.sqrt_mul (by positivity),
              Real.sqrt_eq_rpow ((2 : ℝ) ^ (-(M - K : ℤ))),
              ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
            congr 1; congr 1; congr 1; push_cast; ring
    have hP1 : ∑ k : Fin (K + 1),
          ‖∫ x, (anisoGaussAvg d k.1 f0 x - anisoDyadicAvg d k.1 f0 x) * g x‖ ≤
        24 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d * Real.sqrt If * Real.sqrt IT := by
      calc ∑ k : Fin (K + 1), _
          ≤ ∑ k : Fin (K + 1),
              12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d * (2 : ℝ) ^ (-(k.1 : ℤ)) *
                Real.sqrt If * Real.sqrt IT := Finset.sum_le_sum fun k _ ↦ by
            refine (hCS_int (memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top hf0_m hf0_2)
              hg2).trans ?_
            rw [hIg_eq]
            exact mul_le_mul_of_nonneg_right (hfine_sqrt hf hf2 k.1) (Real.sqrt_nonneg _)
        _ = 12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d * Real.sqrt If * Real.sqrt IT *
              ∑ k : Fin (K + 1), (2 : ℝ) ^ (-(k.1 : ℤ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 24 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d * Real.sqrt If * Real.sqrt IT := by
            have hnn : 0 ≤ 12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d *
                Real.sqrt If * Real.sqrt IT := by positivity
            nlinarith
    have hP2 : ∑ k : Fin (K + 1),
          ‖∫ x, (anisoGaussAvg d k.1 fM x - anisoDyadicAvg d k.1 fM x) * g x‖ ≤
        ((K + 1 : ℕ) : ℝ) * Real.sqrt (8 * (d : ℝ)) *
          (2 : ℝ) ^ (-(M - K : ℤ) / (2 : ℝ)) * Real.sqrt If * Real.sqrt IT := by
      calc ∑ k : Fin (K + 1), _
          ≤ ∑ _k : Fin (K + 1),
              Real.sqrt (8 * (d : ℝ)) * (2 : ℝ) ^ (-(M - K : ℤ) / (2 : ℝ)) *
                Real.sqrt If * Real.sqrt IT := Finset.sum_le_sum fun k _ ↦ by
            refine (hCS_int (memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top hfM_m hfM_2)
              hg2).trans ?_
            rw [hIg_eq]
            exact mul_le_mul_of_nonneg_right (hcoarse_sqrt hf hf2 k) (Real.sqrt_nonneg _)
        _ = ((K + 1 : ℕ) : ℝ) * Real.sqrt (8 * (d : ℝ)) *
              (2 : ℝ) ^ (-(M - K : ℤ) / (2 : ℝ)) * Real.sqrt If * Real.sqrt IT := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hP3 : ∑ k : Fin (K + 1),
          ‖∫ x, f1 x * (anisoGaussAvg d k.1 g0 x - anisoDyadicAvg d k.1 g0 x)‖ ≤
        48 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d * Real.sqrt If * Real.sqrt IT := by
      calc ∑ k : Fin (K + 1), _
          ≤ ∑ k : Fin (K + 1),
              24 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d * (2 : ℝ) ^ (-(k.1 : ℤ)) *
                Real.sqrt If * Real.sqrt IT := Finset.sum_le_sum fun k _ ↦ by
            refine (hCS_int hf1_2 (memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top
              hg0_m hg0_2)).trans ?_
            have hDg := hfine_sqrt hg_meas hg2 k.1
            rw [hIg_eq] at hDg
            calc Real.sqrt (∫⁻ x, ‖f1 x‖ₑ ^ (2 : ℝ)).toReal * _
                ≤ (2 * Real.sqrt If) *
                  (12 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d *
                    (2 : ℝ) ^ (-(k.1 : ℤ)) * Real.sqrt IT) :=
                  mul_le_mul hf1_L2_le hDg (Real.sqrt_nonneg _) (by positivity)
              _ = _ := by ring
        _ = 24 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d * Real.sqrt If * Real.sqrt IT *
              ∑ k : Fin (K + 1), (2 : ℝ) ^ (-(k.1 : ℤ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 48 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d * Real.sqrt If * Real.sqrt IT := by
            have hnn : 0 ≤ 24 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d *
                Real.sqrt If * Real.sqrt IT := by positivity
            nlinarith
    have hP4 : ∑ k : Fin (K + 1),
          ‖∫ x, f1 x * (anisoGaussAvg d k.1 gM x - anisoDyadicAvg d k.1 gM x)‖ ≤
        2 * ((K + 1 : ℕ) : ℝ) * Real.sqrt (8 * (d : ℝ)) *
          (2 : ℝ) ^ (-(M - K : ℤ) / (2 : ℝ)) * Real.sqrt If * Real.sqrt IT := by
      calc ∑ k : Fin (K + 1), _
          ≤ ∑ _k : Fin (K + 1),
              2 * Real.sqrt (8 * (d : ℝ)) * (2 : ℝ) ^ (-(M - K : ℤ) / (2 : ℝ)) *
                Real.sqrt If * Real.sqrt IT := Finset.sum_le_sum fun k _ ↦ by
            refine (hCS_int hf1_2 (memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top
              hgM_m hgM_2)).trans ?_
            have hDg := hcoarse_sqrt hg_meas hg2 k
            rw [hIg_eq] at hDg
            calc Real.sqrt (∫⁻ x, ‖f1 x‖ₑ ^ (2 : ℝ)).toReal * _
                ≤ (2 * Real.sqrt If) *
                  (Real.sqrt (8 * (d : ℝ)) * (2 : ℝ) ^ (-(M - K : ℤ) / (2 : ℝ)) * Real.sqrt IT) :=
                  mul_le_mul hf1_L2_le hDg (Real.sqrt_nonneg _) (by positivity)
              _ = _ := by ring
        _ = 2 * ((K + 1 : ℕ) : ℝ) * Real.sqrt (8 * (d : ℝ)) *
              (2 : ℝ) ^ (-(M - K : ℤ) / (2 : ℝ)) * Real.sqrt If * Real.sqrt IT := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hP5 : ∑ k : Fin (K + 1), ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
          ‖∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * gn n x‖ ≤
        B * S8 ^ 2 * Real.sqrt If * Real.sqrt IT := by
      let α : ℕ → ℝ := fun m ↦ (∫⁻ x, ‖fm m x‖ₑ ^ (2 : ℝ)).toReal
      let β : ℕ → ℝ := fun n ↦ (∫⁻ x, ‖gn n x‖ₑ ^ (2 : ℝ)).toReal
      have hα_nn : ∀ m, 0 ≤ α m := fun _ ↦ ENNReal.toReal_nonneg
      have hβ_nn : ∀ n, 0 ≤ β n := fun _ ↦ ENNReal.toReal_nonneg
      have hmn_k : ∀ (k : Fin (K + 1)) (m n : ℕ),
          ‖∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * gn n x‖ ≤
            B * (2 : ℝ) ^ (-(|(k.1 : ℤ) - m| : ℝ) * (1 / 8 : ℝ)) *
              (2 : ℝ) ^ (-(|(m : ℤ) - n| : ℝ) * (1 / 8 : ℝ)) *
                Real.sqrt (α m) * Real.sqrt (β n) := by
        intro k m n
        have h1 : ‖∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * gn n x‖ ≤
            B * (2 : ℝ) ^ (-(|(k.1 : ℤ) - m| : ℝ) / 2) * Real.sqrt (α m) * Real.sqrt (β n) := by
          refine (hCS_int (memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top
            (hfm_m m) (hfm_2 m)) (hgn_2 n)).trans ?_
          have hdm := ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_enorm_sq_ne_top (hfm_2 m)))
            (lintegral_enorm_gaussSubDyadic_dyadicDiff_sq_le (k := k.1) (m := m) hf hf2)
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hdm
          have hs : Real.sqrt (∫⁻ x, ‖anisoGaussAvg d k.1 (fm m) x -
              anisoDyadicAvg d k.1 (fm m) x‖ₑ ^ (2 : ℝ)).toReal ≤
              B * (2 : ℝ) ^ (-(|(k.1 : ℤ) - m| : ℝ) / 2) * Real.sqrt (α m) := by
            calc Real.sqrt _
                ≤ Real.sqrt ((B * (2 : ℝ) ^ (-(|(k.1 : ℤ) - m| : ℝ) / 2)) ^ 2 * α m) :=
                  Real.sqrt_le_sqrt hdm
              _ = B * (2 : ℝ) ^ (-(|(k.1 : ℤ) - m| : ℝ) / 2) * Real.sqrt (α m) := by
                  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          exact mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
        have h2 : ‖∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * gn n x‖ ≤
            B * (2 : ℝ) ^ (-(|(k.1 : ℤ) - n| : ℝ) / 2) * Real.sqrt (α m) * Real.sqrt (β n) := by
          rw [integral_gaussSubDyadic_mul (hfm_m m) (hgn_m n) (hfm_2 m) (hgn_2 n)]
          refine (hCS_int (hfm_2 m) (memLp_gaussSubDyadic d k.1 one_le_two ENNReal.ofNat_ne_top
            (hgn_m n) (hgn_2 n))).trans ?_
          have hdn := ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_enorm_sq_ne_top (hgn_2 n)))
            (lintegral_enorm_gaussSubDyadic_dyadicDiff_sq_le (k := k.1) (m := n) hg_meas hg2)
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hdn
          have hs : Real.sqrt (∫⁻ x, ‖anisoGaussAvg d k.1 (gn n) x -
              anisoDyadicAvg d k.1 (gn n) x‖ₑ ^ (2 : ℝ)).toReal ≤
              B * (2 : ℝ) ^ (-(|(k.1 : ℤ) - n| : ℝ) / 2) * Real.sqrt (β n) := by
            calc Real.sqrt _
                ≤ Real.sqrt ((B * (2 : ℝ) ^ (-(|(k.1 : ℤ) - n| : ℝ) / 2)) ^ 2 * β n) :=
                  Real.sqrt_le_sqrt hdn
              _ = B * (2 : ℝ) ^ (-(|(k.1 : ℤ) - n| : ℝ) / 2) * Real.sqrt (β n) := by
                  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          calc Real.sqrt (α m) * Real.sqrt _
              ≤ Real.sqrt (α m) *
                  (B * (2 : ℝ) ^ (-(|(k.1 : ℤ) - n| : ℝ) / 2) * Real.sqrt (β n)) :=
                mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
            _ = B * (2 : ℝ) ^ (-(|(k.1 : ℤ) - n| : ℝ) / 2) * Real.sqrt (α m) * Real.sqrt (β n) :=
                by ring
        have hgm : ‖∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * gn n x‖ ≤
            B * (2 : ℝ) ^ (-((|(k.1 : ℤ) - m| : ℝ) + (|(k.1 : ℤ) - n| : ℝ)) / 4) *
              Real.sqrt (α m) * Real.sqrt (β n) := by
          have hsq : ‖∫ x, (anisoGaussAvg d k.1 (fm m) x -
                anisoDyadicAvg d k.1 (fm m) x) * gn n x‖ ^ 2 ≤
              (B * (2 : ℝ) ^ (-((|(k.1 : ℤ) - m| : ℝ) + (|(k.1 : ℤ) - n| : ℝ)) / 4) *
                Real.sqrt (α m) * Real.sqrt (β n)) ^ 2 := by
            calc _ ^ 2
                = ‖∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * gn n x‖ *
                    ‖∫ x, (anisoGaussAvg d k.1 (fm m) x -
                      anisoDyadicAvg d k.1 (fm m) x) * gn n x‖ := sq _
              _ ≤ (B * (2 : ℝ) ^ (-(|(k.1 : ℤ) - m| : ℝ) / 2) * Real.sqrt (α m) * Real.sqrt (β n)) *
                    (B * (2 : ℝ) ^ (-(|(k.1 : ℤ) - n| : ℝ) / 2) *
                      Real.sqrt (α m) * Real.sqrt (β n)) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              _ = (B * (2 : ℝ) ^ (-((|(k.1 : ℤ) - m| : ℝ) + (|(k.1 : ℤ) - n| : ℝ)) / 4) *
                    Real.sqrt (α m) * Real.sqrt (β n)) ^ 2 := by
                  have hexp : (2 : ℝ) ^ (-(|(k.1 : ℤ) - m| : ℝ) / 2) *
                      (2 : ℝ) ^ (-(|(k.1 : ℤ) - n| : ℝ) / 2) =
                      ((2 : ℝ) ^ (-((|(k.1 : ℤ) - m| : ℝ) + (|(k.1 : ℤ) - n| : ℝ)) / 4)) ^ 2 := by
                    rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast,
                      ← Real.rpow_mul (by norm_num)]
                    congr 1; push_cast; ring
                  calc _ = B ^ 2 * ((2 : ℝ) ^ (-(|(k.1 : ℤ) - m| : ℝ) / 2) *
                          (2 : ℝ) ^ (-(|(k.1 : ℤ) - n| : ℝ) / 2)) *
                          (Real.sqrt (α m)) ^ 2 * (Real.sqrt (β n)) ^ 2 := by ring
                    _ = _ := by rw [hexp]; ring
          exact le_of_sq_le_sq hsq (by positivity)
        refine hgm.trans ?_
        have htri_mn : (|(m : ℤ) - n| : ℝ) ≤ (|(k.1 : ℤ) - m| : ℝ) + (|(k.1 : ℤ) - n| : ℝ) := by
          have hzi : |(m : ℤ) - n| ≤ |(k.1 : ℤ) - m| + |(k.1 : ℤ) - n| := by
            have h0 := abs_sub_le (m : ℤ) (k.1 : ℤ) (n : ℤ)
            rwa [abs_sub_comm (m : ℤ) (k.1 : ℤ)] at h0
          exact_mod_cast hzi
        have hexp_le : (2 : ℝ) ^ (-((|(k.1 : ℤ) - m| : ℝ) + (|(k.1 : ℤ) - n| : ℝ)) / 4) ≤
            (2 : ℝ) ^ (-(|(k.1 : ℤ) - m| : ℝ) * (1 / 8 : ℝ)) *
              (2 : ℝ) ^ (-(|(m : ℤ) - n| : ℝ) * (1 / 8 : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have hnn1 : 0 ≤ (|(k.1 : ℤ) - m| : ℝ) := by positivity
            have hnn2 : 0 ≤ (|(k.1 : ℤ) - n| : ℝ) := by positivity
            linarith)
        calc B * (2 : ℝ) ^ (-((|(k.1 : ℤ) - m| : ℝ) + (|(k.1 : ℤ) - n| : ℝ)) / 4) *
              Real.sqrt (α m) * Real.sqrt (β n)
            ≤ B * ((2 : ℝ) ^ (-(|(k.1 : ℤ) - m| : ℝ) * (1 / 8 : ℝ)) *
                (2 : ℝ) ^ (-(|(m : ℤ) - n| : ℝ) * (1 / 8 : ℝ))) *
                Real.sqrt (α m) * Real.sqrt (β n) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp_le hB_nn) (Real.sqrt_nonneg _))
                (Real.sqrt_nonneg _)
          _ = _ := by ring
      have hsum_k : ∑ k : Fin (K + 1), ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
            ‖∫ x, (anisoGaussAvg d k.1 (fm m) x - anisoDyadicAvg d k.1 (fm m) x) * gn n x‖ ≤
          B * S8 * ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
            (2 : ℝ) ^ (-(|(m : ℤ) - n| : ℝ) * (1 / 8 : ℝ)) *
              Real.sqrt (α m) * Real.sqrt (β n) := by
        calc ∑ k : Fin (K + 1), ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, _
            ≤ ∑ k : Fin (K + 1), ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
                B * (2 : ℝ) ^ (-(|(k.1 : ℤ) - m| : ℝ) * (1 / 8 : ℝ)) *
                  (2 : ℝ) ^ (-(|(m : ℤ) - n| : ℝ) * (1 / 8 : ℝ)) *
                    Real.sqrt (α m) * Real.sqrt (β n) :=
              Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦
                hmn_k k m n
          _ = ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
                B * (∑ k : Fin (K + 1), (2 : ℝ) ^ (-(|(k.1 : ℤ) - m| : ℝ) * (1 / 8 : ℝ))) *
                  (2 : ℝ) ^ (-(|(m : ℤ) - n| : ℝ) * (1 / 8 : ℝ)) *
                    Real.sqrt (α m) * Real.sqrt (β n) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          _ ≤ ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
                B * S8 * (2 : ℝ) ^ (-(|(m : ℤ) - n| : ℝ) * (1 / 8 : ℝ)) *
                  Real.sqrt (α m) * Real.sqrt (β n) := by
              refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
              have hSk : ∑ k : Fin (K + 1),
                  (2 : ℝ) ^ (-(|(k.1 : ℤ) - m| : ℝ) * (1 / 8 : ℝ)) ≤ S8 := by
                rw [Fin.sum_univ_eq_sum_range (fun k ↦
                  (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) * (1 / 8 : ℝ)))]
                have hsym : ∀ k : ℕ, (2 : ℝ) ^ (-(|(k : ℤ) - m| : ℝ) * (1 / 8 : ℝ)) =
                    (2 : ℝ) ^ (-(|(m : ℤ) - k| : ℝ) * (1 / 8 : ℝ)) := fun k ↦ by
                  congr 1; simp only [Int.cast_natCast]; rw [abs_sub_comm]
                simp_rw [hsym]
                exact sum_two_rpow_neg_abs_le m (K + 1) (by norm_num : (0 : ℝ) < 1 / 8)
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSk hB_nn)
                    (by positivity)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
          _ = B * S8 * ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
                (2 : ℝ) ^ (-(|(m : ℤ) - n| : ℝ) * (1 / 8 : ℝ)) *
                  Real.sqrt (α m) * Real.sqrt (β n) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun n _ ↦ by ring
      let w : ℕ × ℕ → ℝ := fun p ↦ (2 : ℝ) ^ (-(|(p.1 : ℤ) - p.2| : ℝ) * (1 / 8 : ℝ))
      have hschur : ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
            w (m, n) * Real.sqrt (α m) * Real.sqrt (β n) ≤ S8 * Real.sqrt If * Real.sqrt IT := by
        rw [← Finset.sum_product']
        have hrew : ∑ p ∈ Finset.range M ×ˢ Finset.range M,
              w p * Real.sqrt (α p.1) * Real.sqrt (β p.2) =
            ∑ p ∈ Finset.range M ×ˢ Finset.range M,
              (Real.sqrt (w p) * Real.sqrt (α p.1)) * (Real.sqrt (w p) * Real.sqrt (β p.2)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hw : Real.sqrt (w p) * Real.sqrt (w p) = w p :=
            Real.mul_self_sqrt (by dsimp [w]; positivity)
          calc w p * Real.sqrt (α p.1) * Real.sqrt (β p.2)
              = (Real.sqrt (w p) * Real.sqrt (w p)) * Real.sqrt (α p.1) * Real.sqrt (β p.2) := by
                rw [hw]
            _ = _ := by ring
        rw [hrew]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M ×ˢ Finset.range M)
          (fun p ↦ Real.sqrt (w p) * Real.sqrt (α p.1))
          (fun p ↦ Real.sqrt (w p) * Real.sqrt (β p.2))
        have hsqA : ∑ p ∈ Finset.range M ×ˢ Finset.range M,
              (Real.sqrt (w p) * Real.sqrt (α p.1)) ^ 2 ≤ S8 * If := by
          have h1 : ∀ p : ℕ × ℕ, (Real.sqrt (w p) * Real.sqrt (α p.1)) ^ 2 = w p * α p.1 :=
            fun p ↦ by rw [mul_pow, Real.sq_sqrt (by dsimp [w]; positivity),
              Real.sq_sqrt (hα_nn p.1)]
          simp_rw [h1]
          rw [Finset.sum_product]
          calc ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, w (m, n) * α m
              = ∑ m ∈ Finset.range M, (∑ n ∈ Finset.range M, w (m, n)) * α m :=
                Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
            _ ≤ ∑ m ∈ Finset.range M, S8 * α m := Finset.sum_le_sum fun m _ ↦
                mul_le_mul_of_nonneg_right
                  (sum_two_rpow_neg_abs_le m M (by norm_num : (0 : ℝ) < 1 / 8)) (hα_nn m)
            _ = S8 * ∑ m ∈ Finset.range M, α m := (Finset.mul_sum _ _ _).symm
            _ ≤ S8 * If := by
                refine mul_le_mul_of_nonneg_left ?_ hS8_pos.le
                have hne : ∀ m ∈ Finset.range M, ∫⁻ x, ‖fm m x‖ₑ ^ (2 : ℝ) ≠ ⊤ :=
                  fun m _ ↦ lintegral_enorm_sq_ne_top (hfm_2 m)
                dsimp [α]
                rw [← ENNReal.toReal_sum hne]
                exact ENNReal.toReal_mono hIf_ne (sum_lintegral_enorm_dyadicDiff_sq_le M hf hf2)
        have hsqB : ∑ p ∈ Finset.range M ×ˢ Finset.range M,
              (Real.sqrt (w p) * Real.sqrt (β p.2)) ^ 2 ≤ S8 * IT := by
          have h1 : ∀ p : ℕ × ℕ, (Real.sqrt (w p) * Real.sqrt (β p.2)) ^ 2 = w p * β p.2 :=
            fun p ↦ by rw [mul_pow, Real.sq_sqrt (by dsimp [w]; positivity),
              Real.sq_sqrt (hβ_nn p.2)]
          simp_rw [h1]
          rw [Finset.sum_product, Finset.sum_comm]
          calc ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range M, w (m, n) * β n
              = ∑ n ∈ Finset.range M, (∑ m ∈ Finset.range M, w (m, n)) * β n :=
                Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
            _ ≤ ∑ n ∈ Finset.range M, S8 * β n := Finset.sum_le_sum fun n _ ↦ by
                refine mul_le_mul_of_nonneg_right ?_ (hβ_nn n)
                have hsym : ∀ m : ℕ, w (m, n) =
                    (2 : ℝ) ^ (-(|(n : ℤ) - m| : ℝ) * (1 / 8 : ℝ)) := fun m ↦ by
                  dsimp [w]; congr 1; simp only [Int.cast_natCast]; rw [abs_sub_comm]
                simp_rw [hsym]
                exact sum_two_rpow_neg_abs_le n M (by norm_num : (0 : ℝ) < 1 / 8)
            _ = S8 * ∑ n ∈ Finset.range M, β n := (Finset.mul_sum _ _ _).symm
            _ ≤ S8 * IT := by
                refine mul_le_mul_of_nonneg_left ?_ hS8_pos.le
                have hne : ∀ n ∈ Finset.range M, ∫⁻ x, ‖gn n x‖ₑ ^ (2 : ℝ) ≠ ⊤ :=
                  fun n _ ↦ lintegral_enorm_sq_ne_top (hgn_2 n)
                dsimp [β]
                rw [← ENNReal.toReal_sum hne, ← hIg_eq]
                exact ENNReal.toReal_mono (lintegral_enorm_sq_ne_top hg2)
                  (sum_lintegral_enorm_dyadicDiff_sq_le M hg_meas hg2)
        have hsq_tot : (∑ p ∈ Finset.range M ×ˢ Finset.range M,
              (Real.sqrt (w p) * Real.sqrt (α p.1)) * (Real.sqrt (w p) * Real.sqrt (β p.2))) ^ 2 ≤
            (S8 * Real.sqrt If * Real.sqrt IT) ^ 2 := by
          calc _ ≤ (S8 * If) * (S8 * IT) :=
                hcs.trans (mul_le_mul hsqA hsqB
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
            _ = (S8 * Real.sqrt If * Real.sqrt IT) ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt hIf_nn, Real.sq_sqrt hIT_nn]; ring
        exact le_of_sq_le_sq hsq_tot (by positivity)
      calc _ ≤ B * S8 * (S8 * Real.sqrt If * Real.sqrt IT) :=
            hsum_k.trans (mul_le_mul_of_nonneg_left hschur (by positivity))
        _ = B * S8 ^ 2 * Real.sqrt If * Real.sqrt IT := by ring
    linarith
  obtain ⟨L, hL⟩ := exists_nat_gt (3 * ((K + 1 : ℕ) : ℝ) * Real.sqrt (8 * (d : ℝ)))
  let M0 : ℕ := K + 2 * L + 2
  have htail : 3 * ((K + 1 : ℕ) : ℝ) * Real.sqrt (8 * (d : ℝ)) *
      (2 : ℝ) ^ (-(M0 - K : ℤ) / (2 : ℝ)) ≤ 1 := by
    have hexp : (2 : ℝ) ^ (-(M0 - K : ℤ) / (2 : ℝ)) = ((2 : ℝ) ^ (L + 1))⁻¹ := by
      rw [show (2 : ℝ) ^ (-(M0 - K : ℤ) / (2 : ℝ)) = (2 : ℝ) ^ (-((L + 1 : ℕ) : ℝ)) by
          congr 1; dsimp [M0]; push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [hexp, ← div_eq_mul_inv, div_le_one (by positivity)]
    have hpow : (L : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
      have h1 : (L : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (L + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ L)
      linarith
    linarith
  have hIT_le : IT ≤ A * Real.sqrt If * Real.sqrt IT := by
    have h := hM_bound M0 (by dsimp [M0]; omega)
    have h1 : 72 * (d : ℝ) * (2 * Real.exp (2 * Real.pi)) ^ d + B * S8 ^ 2 +
        3 * ((K + 1 : ℕ) : ℝ) * Real.sqrt (8 * (d : ℝ)) *
          (2 : ℝ) ^ (-(M0 - K : ℤ) / (2 : ℝ)) ≤ A := by
      dsimp [A]; linarith
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hIT_sq : IT ≤ A ^ 2 * If := by
    rcases eq_or_lt_of_le hIT_nn with h0 | hpos
    · rw [← h0]; positivity
    · have hspos : 0 < Real.sqrt IT := Real.sqrt_pos.mpr hpos
      have hsle : Real.sqrt IT ≤ A * Real.sqrt If := by
        have hsq : Real.sqrt IT * Real.sqrt IT ≤ (A * Real.sqrt If) * Real.sqrt IT := by
          rwa [Real.mul_self_sqrt hIT_nn]
        exact le_of_mul_le_mul_right hsq hspos
      calc IT = (Real.sqrt IT) ^ 2 := (Real.sq_sqrt hIT_nn).symm
        _ ≤ (A * Real.sqrt If) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg IT]) hsle
        _ = A ^ 2 * If := by rw [mul_pow, Real.sq_sqrt hIf_nn]
  rw [← ENNReal.ofReal_toReal hITf_ne, ← ENNReal.ofReal_toReal hIf_ne,
    ← ENNReal.ofReal_mul (sq_nonneg A)]
  exact ENNReal.ofReal_le_ofReal hIT_sq

end StrongTypeTwo

end MeasureTheory.ContinuousPolyVar
