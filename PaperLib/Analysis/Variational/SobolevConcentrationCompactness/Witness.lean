module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.Sobolev.D1p0.Dilation

import PaperLib.Analysis.Variational.SobolevConcentrationCompactness.PointwiseAtom
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.Distribution.TestFunction.Dilation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Positive Concentration Witness via Dilation in `D^{1,2}_0(ℝ^3)`

This module provides a non-degenerate positive concentration witness in `D^{1,2}_0(ℝ^3)` via
dilation rescaling of a smooth compactly supported test function, under standard Lean axioms:

* `Variational.dilation_concentration_witness`: constructs `u₀ ∈ D^{1,2}_0(ℝ^3)` and
  `a, b > 0` such that `u_k = dilate (1/(k+1)) u₀` satisfies `‖u_k‖² = a`,
  `‖u_k‖_{L^6}^6 = b`, `u_k ⇀ 0` weakly, `|∇u_k|^2 dx ⇀ a δ₀`, and `|u_k|^6 dx ⇀ b δ₀`.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal Gradient InnerProductSpace
  NNReal Topology

public section

noncomputable section

namespace Variational

private lemma integrable_of_restrict_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] {ρ : Measure E} {f : E → F}
    (h : Integrable f (ρ.restrict (⊤ : Opens E))) : Integrable f ρ := by
  have htop : ρ.restrict (⊤ : Opens E) = ρ := by rw [Opens.coe_top, Measure.restrict_univ]
  exact (congrArg (fun ν ↦ Integrable f ν) htop).mp h

private lemma witness_hexp :
    (6 : ℝ≥0∞)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  rw [finrank_euclideanSpace_fin]
  refine (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr (by norm_num),
      ENNReal.inv_ne_top.mpr (by norm_num)⟩)
    (ENNReal.inv_ne_top.mpr (by norm_num))).mp ?_
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (by norm_num))
    (ENNReal.inv_ne_top.mpr (by norm_num))]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

private def witnessBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private lemma witnessBump_zero :
    witnessBump (0 : EuclideanSpace ℝ (Fin 3)) = 1 :=
  (⟨1 / 2, 1, by norm_num,
    by norm_num⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3))).one_of_mem_closedBall
    (Metric.mem_closedBall_self (by norm_num))

private lemma witnessBump_rOut : witnessBump.rOut = 1 := rfl

private def witnessTestFun : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
  ⟨(witnessBump : EuclideanSpace ℝ (Fin 3) → ℝ), witnessBump.contDiff,
    witnessBump.hasCompactSupport, fun _ _ ↦ Opens.mem_top _⟩

private lemma witnessTestFun_apply (x : EuclideanSpace ℝ (Fin 3)) :
    (witnessTestFun : EuclideanSpace ℝ (Fin 3) → ℝ) x = witnessBump x :=
  rfl

private def witnessU0 :
    TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 :=
  TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 witnessTestFun

private lemma witnessU0_eq :
    witnessU0 = TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 witnessTestFun :=
  rfl

private lemma witness_sobolev_ofTestFunction_ne_zero
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ))
    (hφ : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 0 = 1) :
    TauCeti.D1p0.sobolevEmbeddingL witness_hexp
      (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 φ) ≠ 0 := by
  rw [TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ (by norm_num) witness_hexp]
  intro h0
  have htest0 : TauCeti.testFunctionLp
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (Omega := ⊤) 6
      (0 : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) = 0 := by
    rw [← TauCeti.testFunctionLpₗ_apply, map_zero]
  have hφ0 := TauCeti.testFunctionLp_injective 6 (h0.trans htest0.symm)
  have h0val : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) 0 = 0 :=
    congrArg (fun q : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) ↦ q 0) hφ0
  rw [h0val] at hφ
  exact zero_ne_one hφ

private lemma witness_b_pos :
    0 < ‖TauCeti.D1p0.sobolevEmbeddingL witness_hexp witnessU0‖ ^ 6 := by
  have _ : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hemb : TauCeti.D1p0.sobolevEmbeddingL witness_hexp witnessU0 ≠ 0 := by
    rw [witnessU0_eq]
    refine witness_sobolev_ofTestFunction_ne_zero witnessTestFun ?_
    rw [witnessTestFun_apply]
    exact witnessBump_zero
  exact pow_pos (norm_pos_iff.mpr hemb) 6

private lemma witness_a_pos : 0 < ‖witnessU0‖ ^ 2 := by
  have hsob := TauCeti.D1p0.norm_sobolevEmbeddingL_le (by norm_num) witness_hexp witnessU0
  have hnorm_pos : 0 < ‖TauCeti.D1p0.sobolevEmbeddingL witness_hexp witnessU0‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖TauCeti.D1p0.sobolevEmbeddingL witness_hexp witnessU0‖ = 0 := by
      refine le_antisymm hle ?_
      rw [Lp.norm_def]
      exact ENNReal.toReal_nonneg
    have hb := witness_b_pos
    rw [h0, zero_pow (by norm_num : 6 ≠ 0)] at hb
    exact lt_irrefl 0 hb
  have hu_pos : 0 < ‖witnessU0‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖witnessU0‖ = 0 := le_antisymm hle (norm_nonneg witnessU0)
    rw [h0, mul_zero] at hsob
    linarith
  exact pow_pos hu_pos 2

private def witnessRad (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private lemma witnessRad_pos (k : ℕ) : 0 < witnessRad k := by
  dsimp only [witnessRad]; positivity

private lemma witnessRad_tendsto : Tendsto witnessRad atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private def witnessSeq (k : ℕ) :
    TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 :=
  TauCeti.D1p0.dilate volume 2 (witnessRad k) (witnessRad_pos k) witnessU0

private lemma witnessSeq_norm_eq (k : ℕ) : ‖witnessSeq k‖ = ‖witnessU0‖ := by
  dsimp only [witnessSeq]
  exact (TauCeti.D1p0.dilate volume 2 (witnessRad k) (witnessRad_pos k)).norm_map witnessU0

private lemma witnessSeq_norm (k : ℕ) : ‖witnessSeq k‖ ^ 2 = ‖witnessU0‖ ^ 2 := by
  rw [witnessSeq_norm_eq k]

private lemma witnessSeq_emb_norm (k : ℕ) :
    ‖TauCeti.D1p0.sobolevEmbeddingL witness_hexp (witnessSeq k)‖ ^ 6 =
      ‖TauCeti.D1p0.sobolevEmbeddingL witness_hexp witnessU0‖ ^ 6 := by
  have _ : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  dsimp only [witnessSeq]
  rw [TauCeti.D1p0.sobolevEmbeddingL_dilate (by norm_num) witness_hexp (witnessRad_pos k)
    witnessU0]
  congr 1
  exact (((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
    ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))).dilateLp
    (F := ℝ) 6 (witnessRad k) (witnessRad_pos k)).norm_map
    (TauCeti.D1p0.sobolevEmbeddingL witness_hexp witnessU0)

private lemma witness_mapsTo (k : ℕ) :
    Set.MapsTo (fun x : EuclideanSpace ℝ (Fin 3) ↦ witnessRad k • x)
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) :=
  fun _ _ ↦ Opens.mem_top _

private def witnessPhi (k : ℕ) : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ) :=
  (witnessRad k) ^ (1 - (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / (2 : ℝ≥0∞).toReal) •
    TauCeti.dilateTestFunction (witnessRad_pos k).ne' (witness_mapsTo k) witnessTestFun

private lemma witnessPhi_apply (k : ℕ) (y : EuclideanSpace ℝ (Fin 3)) :
    (witnessPhi k : EuclideanSpace ℝ (Fin 3) → ℝ) y =
      (witnessRad k) ^ (1 - (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / (2 : ℝ≥0∞).toReal) *
        (witnessTestFun : EuclideanSpace ℝ (Fin 3) → ℝ) ((witnessRad k)⁻¹ • y) := by
  change (witnessRad k) ^
      (1 - (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / (2 : ℝ≥0∞).toReal) *
      (TauCeti.dilateTestFunction (witnessRad_pos k).ne' (witness_mapsTo k) witnessTestFun :
        EuclideanSpace ℝ (Fin 3) → ℝ) y = _
  rw [TauCeti.dilateTestFunction_apply]

private lemma witnessSeq_eq (k : ℕ) :
    witnessSeq k = TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 (witnessPhi k) := by
  dsimp only [witnessSeq, witnessPhi]
  rw [witnessU0_eq]
  exact TauCeti.D1p0.dilate_ofTestFunctionₗ (witnessRad_pos k) witnessTestFun

private lemma witnessPhi_zero_nhds (k : ℕ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (witnessRad k)) :
    (witnessPhi k : EuclideanSpace ℝ (Fin 3) → ℝ) =ᶠ[𝓝 x] 0 := by
  filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
  have hge : witnessBump.rOut ≤ dist ((witnessRad k)⁻¹ • y) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (witnessRad_pos k).le),
      witnessBump_rOut]
    have h1 : (1 : ℝ) = (witnessRad k)⁻¹ * witnessRad k :=
      (inv_mul_cancel₀ (witnessRad_pos k).ne').symm
    nlinarith [mul_lt_mul_of_pos_left hy (inv_pos.mpr (witnessRad_pos k))]
  have h0 : (witnessRad k)⁻¹ • y ∉ Function.support (witnessBump :
      EuclideanSpace ℝ (Fin 3) → ℝ) := by
    rw [witnessBump.support_eq, Metric.mem_ball, not_lt]
    exact hge
  have hχ0 : (witnessTestFun : EuclideanSpace ℝ (Fin 3) → ℝ) ((witnessRad k)⁻¹ • y) = 0 := by
    rw [witnessTestFun_apply]
    exact Function.notMem_support.mp h0
  change (witnessPhi k : EuclideanSpace ℝ (Fin 3) → ℝ) y = 0
  rw [witnessPhi_apply, hχ0, mul_zero]

private lemma witnessPhi_zero (k : ℕ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (witnessRad k)) :
    (witnessPhi k : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 :=
  (witnessPhi_zero_nhds k hx).eq_of_nhds

private lemma witnessPhi_grad_zero (k : ℕ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (witnessRad k)) :
    ∇ (witnessPhi k : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := by
  rw [_root_.gradient, (witnessPhi_zero_nhds k hx).fderiv_eq]
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
    (fderiv ℝ (fun _ ↦ (0 : ℝ)) x) = 0
  rw [fderiv_const_apply 0, map_zero]

private lemma witness_grad_supp (k : ℕ) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (witnessRad k) →
        ‖(witnessSeq k : Lp (EuclideanSpace ℝ (Fin 3)) 2
          (volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin 3))))) x‖ ^ 2 = 0 := by
  have hcoe := (TauCeti.gradientTestFunctionLp_apply_ae
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (Omega := ⊤) 2
    (witnessPhi k)).filter_mono
    (ae_mono (le_of_eq (by rw [Opens.coe_top, Measure.restrict_univ])))
  filter_upwards [hcoe] with x hx hxball
  rw [witnessSeq_eq k, TauCeti.D1p0.coe_ofTestFunctionₗ, hx, witnessPhi_grad_zero k hxball,
    norm_zero]
  norm_num

private lemma witness_val_supp (k : ℕ) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (witnessRad k) →
        |(TauCeti.D1p0.sobolevEmbeddingL witness_hexp (witnessSeq k) :
          EuclideanSpace ℝ (Fin 3) → ℝ) x| ^ 6 = 0 := by
  have hcoe := (TauCeti.testFunctionLp_apply_ae
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (Omega := ⊤) 6
    (witnessPhi k)).filter_mono
    (ae_mono (le_of_eq (by rw [Opens.coe_top, Measure.restrict_univ])))
  filter_upwards [hcoe] with x hx hxball
  rw [witnessSeq_eq k, TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ (by norm_num) witness_hexp,
    hx, witnessPhi_zero k hxball, abs_zero]
  norm_num

private lemma witness_grad_int (k : ℕ) :
    Integrable (fun x ↦ ‖(witnessSeq k).1 x‖ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  have h := integrable_of_restrict_top
    ((Lp.memLp (witnessSeq k).1).integrable_norm_rpow (by norm_num) (by norm_num))
  simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using h

private lemma witness_grad_tot (k : ℕ) :
    ∫ x, ‖(witnessSeq k).1 x‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))) =
      ‖witnessU0‖ ^ 2 := by
  have h1 := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (witnessSeq k).1
  have h2 : ∫ x, ‖(witnessSeq k).1 x‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))) =
      ‖witnessSeq k‖ ^ 2 := by
    have htop : (volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) = volume := by
      rw [Opens.coe_top, Measure.restrict_univ]
    have h3 : ∫ x in (⊤ : Opens (EuclideanSpace ℝ (Fin 3))),
        ‖(witnessSeq k).1 x‖ ^ (2 : ℝ≥0∞).toReal ∂volume =
        ∫ x, ‖(witnessSeq k).1 x‖ ^ (2 : ℝ≥0∞).toReal ∂volume :=
      congrArg (fun ν ↦ ∫ x, ‖(witnessSeq k).1 x‖ ^ (2 : ℝ≥0∞).toReal ∂ν) htop
    have h4 : ∫ x, ‖(witnessSeq k).1 x‖ ^ (2 : ℝ≥0∞).toReal ∂volume =
        ‖(witnessSeq k).1‖ ^ (2 : ℝ≥0∞).toReal := h3.symm.trans h1
    simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Submodule.norm_coe,
      Real.rpow_two] using h4
  exact h2.trans (witnessSeq_norm k)

private lemma witness_val_int (k : ℕ) : Integrable (fun x ↦
    |(TauCeti.D1p0.sobolevEmbeddingL witness_hexp (witnessSeq k) :
      EuclideanSpace ℝ (Fin 3) → ℝ) x| ^ 6) volume := by
  have h := integrable_of_restrict_top
    ((Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL witness_hexp (witnessSeq k))).integrable_norm_rpow
      (by norm_num) (by norm_num))
  simpa only [show (6 : ℝ≥0∞).toReal = 6 by norm_num, Real.norm_eq_abs,
    show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h

private lemma witness_val_tot (k : ℕ) :
    ∫ x, |(TauCeti.D1p0.sobolevEmbeddingL witness_hexp (witnessSeq k) :
      EuclideanSpace ℝ (Fin 3) → ℝ) x| ^ 6 ∂volume =
      ‖TauCeti.D1p0.sobolevEmbeddingL witness_hexp witnessU0‖ ^ 6 := by
  have h1 := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num : (6 : ℝ≥0∞) ≠ 0)
    (by norm_num : (6 : ℝ≥0∞) ≠ ⊤)
    (TauCeti.D1p0.sobolevEmbeddingL witness_hexp (witnessSeq k))
  have h2 : ∫ x, |(TauCeti.D1p0.sobolevEmbeddingL witness_hexp (witnessSeq k) :
      EuclideanSpace ℝ (Fin 3) → ℝ) x| ^ 6 ∂volume =
      ‖TauCeti.D1p0.sobolevEmbeddingL witness_hexp (witnessSeq k)‖ ^ 6 := by
    have htop : (volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) = volume := by
      rw [Opens.coe_top, Measure.restrict_univ]
    have h3 : ∫ x in (⊤ : Opens (EuclideanSpace ℝ (Fin 3))),
        ‖(TauCeti.D1p0.sobolevEmbeddingL witness_hexp (witnessSeq k) :
          EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ (6 : ℝ≥0∞).toReal ∂volume =
        ∫ x, ‖(TauCeti.D1p0.sobolevEmbeddingL witness_hexp (witnessSeq k) :
          EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ (6 : ℝ≥0∞).toReal ∂volume :=
      congrArg (fun ν ↦ ∫ x, ‖(TauCeti.D1p0.sobolevEmbeddingL witness_hexp (witnessSeq k) :
        EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ (6 : ℝ≥0∞).toReal ∂ν) htop
    have h4 : ∫ x, ‖(TauCeti.D1p0.sobolevEmbeddingL witness_hexp (witnessSeq k) :
        EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ (6 : ℝ≥0∞).toReal ∂volume =
        ‖TauCeti.D1p0.sobolevEmbeddingL witness_hexp (witnessSeq k)‖ ^
          (6 : ℝ≥0∞).toReal := h3.symm.trans h1
    simpa only [show (6 : ℝ≥0∞).toReal = 6 by norm_num, Real.norm_eq_abs,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h4
  exact h2.trans (witnessSeq_emb_norm k)

private lemma witness_vpsi_inner_bound
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ))
    (hgradψ_mem : MemLp (∇ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)) 2 volume)
    (k : ℕ) :
    |⟪TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 ψ, witnessSeq k⟫_ℝ| ^ 2 ≤
      (eLpNorm (∇ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)) 2
        (volume.restrict (Metric.closedBall 0 (witnessRad k)))).toReal ^ 2 *
        ‖witnessU0‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let vψ := TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 ψ
  have hinner : ⟪vψ, witnessSeq k⟫_ℝ =
      ∫ x, ⟪∇ (ψ : E → ℝ) x, ∇ (witnessPhi k : E → ℝ) x⟫_ℝ ∂volume := by
    rw [witnessSeq_eq k]
    exact TauCeti.D1p0.inner_ofTestFunctionₗ ψ (witnessPhi k)
  let G : E → ℝ :=
    (Metric.closedBall (0 : E) (witnessRad k)).indicator fun y ↦ ‖∇ (ψ : E → ℝ) y‖
  let H : E → ℝ := fun x ↦ ‖∇ (witnessPhi k : E → ℝ) x‖
  have hG_mem : MemLp G 2 volume :=
    hgradψ_mem.norm.indicator Metric.isClosed_closedBall.nullMeasurableSet
  have hgradΦ_supp : HasCompactSupport (∇ (witnessPhi k : E → ℝ)) :=
    HasCompactSupport.of_support_subset_isCompact (witnessPhi k).hasCompactSupport fun x hx ↦ by
      by_contra hnot
      apply hx
      rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero]
  have hH_mem : MemLp H 2 volume :=
    ((witnessPhi k).contDiff.continuous_gradient
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).memLp_of_hasCompactSupport
      hgradΦ_supp |>.norm
  have hG_int_sq : ∫ x, G x ^ 2 ∂volume = (eLpNorm (∇ (ψ : E → ℝ)) 2
      (volume.restrict (Metric.closedBall (0 : E) (witnessRad k)))).toReal ^ 2 := by
    have hres_mem : MemLp (∇ (ψ : E → ℝ)) 2
        (volume.restrict (Metric.closedBall (0 : E) (witnessRad k))) :=
      hgradψ_mem.mono_measure Measure.restrict_le_self
    have hn_sq := hres_mem.norm_toLp_sq
    rw [Lp.norm_toLp] at hn_sq
    rw [hn_sq, ← integral_indicator Metric.isClosed_closedBall.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : E) (witnessRad k)
    · simp only [G, Set.indicator_of_mem hx]
    · simp only [G, Set.indicator_of_notMem hx, zero_pow (by norm_num : 2 ≠ 0)]
  have hH_int_sq : ∫ x, H x ^ 2 ∂volume = ‖witnessU0‖ ^ 2 := by
    have hcoe := (TauCeti.gradientTestFunctionLp_apply_ae (mu := (volume : Measure E))
      (Omega := ⊤) 2 (witnessPhi k)).filter_mono
      (ae_mono (le_of_eq (by rw [Opens.coe_top, Measure.restrict_univ])))
    have heq : ∫ x, H x ^ 2 ∂volume =
        ∫ x, ‖(witnessSeq k : Lp E 2 (volume.restrict (⊤ : Opens E))) x‖ ^ 2 ∂volume :=
      integral_congr_ae (hcoe.mono fun x hx ↦ by
        simp only [H, witnessSeq_eq k, TauCeti.D1p0.coe_ofTestFunctionₗ, hx])
    exact heq.trans (witness_grad_tot k)
  have hpt_le : ∀ x, |⟪∇ (ψ : E → ℝ) x, ∇ (witnessPhi k : E → ℝ) x⟫_ℝ| ≤ G x * H x := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : E) (witnessRad k)
    · simp only [G, H, Set.indicator_of_mem hx]
      exact abs_real_inner_le_norm _ _
    · simp only [H, witnessPhi_grad_zero k hx, norm_zero, mul_zero,
        inner_zero_right, abs_zero, le_refl]
  have hint_gh : Integrable (fun x ↦ G x * H x) volume := hG_mem.integrable_mul hH_mem
  have hint_in : Integrable (fun x ↦ ⟪∇ (ψ : E → ℝ) x, ∇ (witnessPhi k : E → ℝ) x⟫_ℝ) volume := by
    refine Integrable.mono' hint_gh
      (((ψ.contDiff.continuous_gradient (by simp : (∞ : WithTop ℕ∞) ≠ 0)).inner
        ((witnessPhi k).contDiff.continuous_gradient
          (by simp : (∞ : WithTop ℕ∞) ≠ 0))).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hpt_le x)
  have h_abs_le : |⟪vψ, witnessSeq k⟫_ℝ| ≤ ∫ x, G x * H x ∂volume := by
    rw [hinner]
    calc |∫ x, ⟪∇ (ψ : E → ℝ) x, ∇ (witnessPhi k : E → ℝ) x⟫_ℝ ∂volume|
        = ‖∫ x, ⟪∇ (ψ : E → ℝ) x, ∇ (witnessPhi k : E → ℝ) x⟫_ℝ ∂volume‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖⟪∇ (ψ : E → ℝ) x, ∇ (witnessPhi k : E → ℝ) x⟫_ℝ‖ ∂volume :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ x, G x * H x ∂volume :=
            integral_mono hint_in.norm hint_gh fun x ↦ by
              simpa only [Real.norm_eq_abs] using hpt_le x
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hG_mem hH_mem
  have h1 : |⟪vψ, witnessSeq k⟫_ℝ| ^ 2 ≤ (∫ x, G x * H x ∂volume) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h_abs_le 2
  rw [hG_int_sq, hH_int_sq] at hcs
  exact h1.trans hcs

private lemma witness_h1_bound
    (w vψ : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2)
    {ε : ℝ} (hε : 0 < ε)
    (hvψ_dist : ‖w - vψ‖ < ε / (2 * (‖witnessU0‖ + 1))) (k : ℕ) :
    |⟪w - vψ, witnessSeq k⟫_ℝ| < ε / 2 := by
  calc |⟪w - vψ, witnessSeq k⟫_ℝ|
      ≤ ‖w - vψ‖ * ‖witnessSeq k‖ := abs_real_inner_le_norm (w - vψ) (witnessSeq k)
    _ = ‖w - vψ‖ * ‖witnessU0‖ := by rw [witnessSeq_norm_eq k]
    _ ≤ (ε / (2 * (‖witnessU0‖ + 1))) * ‖witnessU0‖ := by gcongr
    _ < (ε / (2 * (‖witnessU0‖ + 1))) * (‖witnessU0‖ + 1) := by gcongr; linarith
    _ = ε / 2 := by field_simp

private lemma witness_ball_tendsto
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ))
    (hgradψ_mem : MemLp (∇ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)) 2 volume) :
    Tendsto (fun k ↦ (eLpNorm (∇ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)) 2
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (witnessRad k)))).toReal
          ^ 2 * ‖witnessU0‖ ^ 2) atTop (𝓝 0) := by
  have ht := ((TauCeti.tendsto_eLpNorm_restrict_closedBall
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hgradψ_mem 0).comp witnessRad_tendsto)
  have htr : Tendsto (fun k ↦ (eLpNorm (∇ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)) 2
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3))
        (witnessRad k)))).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_mul] using
    (htr.pow 2).mul tendsto_const_nhds

private lemma witness_h2_bound
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ))
    (hgradψ_mem : MemLp (∇ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)) 2 volume)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk' : dist ((eLpNorm (∇ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)) 2
      (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3))
        (witnessRad k)))).toReal ^ 2 * ‖witnessU0‖ ^ 2) 0 < (ε / 2) ^ 2) :
    |⟪TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 ψ, witnessSeq k⟫_ℝ| < ε / 2 := by
  have hsq_lt : |⟪TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 ψ, witnessSeq k⟫_ℝ| ^ 2 <
      (ε / 2) ^ 2 := by
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) witness_a_pos.le)] at hk'
    exact (witness_vpsi_inner_bound ψ hgradψ_mem k).trans_lt hk'
  exact (abs_lt_of_sq_lt_sq' hsq_lt (by positivity)).2

private lemma witness_weak_eval
    (ℓ : StrongDual ℝ (TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, dist (ℓ (witnessSeq k)) 0 < ε := by
  obtain ⟨w, hℓ⟩ : ∃ w : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2,
      ∀ v, ℓ v = ⟪w, v⟫_ℝ :=
    ⟨(InnerProductSpace.toDual ℝ
      (TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2)).symm ℓ,
      fun v ↦ (InnerProductSpace.toDual_symm_apply (x := v) (y := ℓ)).symm⟩
  obtain ⟨ψ, hψ_dist⟩ := Metric.denseRange_iff.mp
    (TauCeti.D1p0.denseRange_ofTestFunctionₗ
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (Omega := ⊤) (p := 2))
    w (ε / (2 * (‖witnessU0‖ + 1))) (by positivity)
  rw [dist_eq_norm] at hψ_dist
  have hgradψ_supp : HasCompactSupport (∇ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
    HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun x hx ↦ by
      by_contra hnot
      apply hx
      rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero]
  have hgradψ_mem : MemLp (∇ (ψ : EuclideanSpace ℝ (Fin 3) → ℝ)) 2 volume :=
    (ψ.contDiff.continuous_gradient (by simp : (∞ : WithTop ℕ∞) ≠ 0)).memLp_of_hasCompactSupport
      hgradψ_supp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (witness_ball_tendsto ψ hgradψ_mem)
    ((ε / 2) ^ 2) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1_bound := witness_h1_bound w (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 ψ) hε hψ_dist k
  have h2_bound := witness_h2_bound ψ hgradψ_mem hε (hN k hk)
  rw [Real.dist_eq, sub_zero, hℓ (witnessSeq k)]
  have hsplit : ⟪w, witnessSeq k⟫_ℝ =
      ⟪w - TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 ψ, witnessSeq k⟫_ℝ +
        ⟪TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 ψ, witnessSeq k⟫_ℝ := by
    rw [inner_sub_left, sub_add_cancel]
  rw [hsplit]
  refine (abs_add_le _ _).trans_lt ?_
  simpa only [add_halves] using add_lt_add h1_bound h2_bound

private lemma witness_weak_tendsto :
    Tendsto (fun k ↦ toWeakSpace ℝ
      (TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2) (witnessSeq k))
      atTop (𝓝 0) := by
  have hiff := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto (𝕜 := ℝ)
    (E := TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2)
    (l := atTop) (u := witnessSeq) (x := 0)
  rw [map_zero] at hiff
  refine hiff.mpr fun ℓ ↦ ?_
  rw [map_zero, Metric.tendsto_atTop]
  exact fun _ hε ↦ witness_weak_eval ℓ hε

/-- **Non-degenerate positive concentration witness via dilation in `D^{1,2}_0(ℝ^3)`**:
rescaling a fixed nonzero test function `φ ∈ C_c^∞(ℝ^3)` via `TauCeti.D1p0.dilate` produces a
bounded sequence `u_k` converging weakly to `0` in `D^{1,2}_0(ℝ^3)` with constant positive
Dirichlet energy `a > 0` and critical `L^6` mass `b > 0`, concentrating as point masses
`a δ₀` and `b δ₀` at the origin. -/
theorem dilation_concentration_witness :
    let E := EuclideanSpace ℝ (Fin 3)
    let p : ℝ≥0∞ := 2
    let pstar : ℝ≥0∞ := 6
    have hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹ := by
      rw [finrank_euclideanSpace_fin]
      refine (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr (by norm_num),
          ENNReal.inv_ne_top.mpr (by norm_num)⟩)
        (ENNReal.inv_ne_top.mpr (by norm_num))).mp ?_
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (by norm_num))
        (ENNReal.inv_ne_top.mpr (by norm_num))]
      simp only [pstar, p, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    ∃ (u₀ : TauCeti.D1p0 (volume : Measure E) ⊤ p) (a b : ℝ),
      0 < a ∧ 0 < b ∧
      let u : ℕ → TauCeti.D1p0 (volume : Measure E) ⊤ p := fun k ↦
        TauCeti.D1p0.dilate volume p (1 / ((k : ℝ) + 1)) (by positivity) u₀
      (∀ k, ‖u k‖ ^ 2 = a) ∧
      (∀ k, ‖TauCeti.D1p0.sobolevEmbeddingL hexp (u k)‖ ^ 6 = b) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 (volume : Measure E) ⊤ p) (u k))
        atTop (𝓝 0) ∧
      (∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x, f x *
        ‖(u k : Lp E p (volume.restrict (⊤ : Opens E))) x‖ ^ 2 ∂volume)
        atTop (𝓝 (∫ x, f x ∂(ENNReal.ofReal a • Measure.dirac 0)))) ∧
      (∀ f : C_c(E, ℝ), Tendsto (fun k ↦ ∫ x, f x *
        |(TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) x| ^ 6 ∂volume)
        atTop (𝓝 (∫ x, f x ∂(ENNReal.ofReal b • Measure.dirac 0)))) := by
  intro E p pstar hexp
  refine ⟨witnessU0, ‖witnessU0‖ ^ 2, ‖TauCeti.D1p0.sobolevEmbeddingL witness_hexp witnessU0‖ ^ 6,
    witness_a_pos, witness_b_pos, witnessSeq_norm, witnessSeq_emb_norm, witness_weak_tendsto, ?_,
      ?_⟩
  · exact tendsto_vague_dirac_zero_of_support_ball witness_a_pos.le
      (fun _ _ ↦ sq_nonneg _) witness_grad_int witness_grad_tot witnessRad_tendsto
      witness_grad_supp
  · exact tendsto_vague_dirac_zero_of_support_ball witness_b_pos.le
      (fun _ _ ↦ pow_nonneg (abs_nonneg _) _) witness_val_int witness_val_tot witnessRad_tendsto
      witness_val_supp

end Variational
