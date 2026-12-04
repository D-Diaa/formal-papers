module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Pseudodifferential.Quantization

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.CotlarStein
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint
import TauCeti.Topology.Algebra.InfiniteSum.PiProd

/-!
# Quantitative Scalar $S^0_{0,0}$ Calderón–Vaillancourt Theorem

Quantitative $L^2(\mathbb{R}^d; \mathbb{C})$ boundedness `‖Op_L(a)‖ ≤ cvConst d * M` for
scalar $S^0_{0,0}$ symbols whose spatial and frequency derivatives of order $\le 4d$ are
uniformly bounded by $M$, proved directly via lattice partition of unity, Schur's test, and
Cotlar–Stein.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.opLValue`: scalar left (Kohn–Nirenberg) quantization on
  Schwartz functions, with unfolding identity `opLValue_def` and zero-evaluation lemmas
  `opLValue_zero_symbol`, `opLValue_zero`.
- `Microlocal.SemiclassicalAnalysis.cvConst`, `Microlocal.SemiclassicalAnalysis.cvConst_nonneg`:
  explicit nonnegative dimension-only Calderón–Vaillancourt constant.
- `Microlocal.SemiclassicalAnalysis.exists_opL_L2_bound`: quantitative scalar $S^0_{0,0}$
  Calderón–Vaillancourt $L^2$ operator norm bound.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset ContinuousLinearMap Metric Set Filter
open scoped SchwartzMap RealInnerProductSpace ENNReal NNReal ContDiff Topology

namespace Microlocal

namespace SemiclassicalAnalysis

section CalderonVaillancourt

variable {d : ℕ}

/-- Scalar left (Kohn–Nirenberg) quantization on Schwartz functions:
`opLValue a u x = ∫ exp(2πi ⟪ζ, x⟫) a(x, 2πζ) (𝓕 u ζ) dζ`. -/
@[expose] def opLValue (a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (x : TauCeti.CoordinateSpace d) : ℂ :=
  ∫ ζ : TauCeti.CoordinateSpace d, (𝐞 ⟪ζ, x⟫ : ℂ) * a (x, (2 * π) • ζ) * 𝓕 u ζ

/-- Unfolding identity for scalar left quantization `opLValue`. -/
lemma opLValue_def (a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (x : TauCeti.CoordinateSpace d) :
    opLValue a u x =
      ∫ ζ : TauCeti.CoordinateSpace d, (𝐞 ⟪ζ, x⟫ : ℂ) * a (x, (2 * π) • ζ) * 𝓕 u ζ := rfl

@[simp] lemma opLValue_zero_symbol (u : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (x : TauCeti.CoordinateSpace d) :
    opLValue (0 : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) u x = 0 := by
  simp [opLValue]

@[simp] lemma opLValue_zero (a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (x : TauCeti.CoordinateSpace d) :
    opLValue a 0 x = 0 := by
  simp [opLValue]

private def cvLatticeWeight (k : Fin d → ℤ) : ℝ :=
  ∏ i, ((1 + |(k i : ℝ)|) ^ 2)⁻¹

private lemma cvLatticeWeight_nonneg (k : Fin d → ℤ) : 0 ≤ cvLatticeWeight k :=
  prod_nonneg fun _ _ ↦ by positivity

private lemma summable_cvLatticeWeight : Summable (cvLatticeWeight (d := d)) := by
  refine Summable.prod_pi_of_nonneg (ι := Fin d)
    (f := fun _ (m : ℤ) ↦ ((1 + |(m : ℝ)|) ^ 2)⁻¹)
    (fun _ ↦ ?_) fun _ m ↦ by positivity
  rw [summable_int_iff_summable_nat_and_neg]
  have h : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  refine ⟨h.congr fun m ↦ ?_, h.congr fun m ↦ ?_⟩
  · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m), Nat.cast_succ, add_comm]
  · rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg m),
      Nat.cast_succ, add_comm]

private lemma one_le_cvLatticeWeight_sq {k : Fin d → ℤ} (hk : ∀ i, |k i| ≤ 1) :
    1 ≤ 16 ^ d * cvLatticeWeight k ^ 2 := by
  have h : ∀ i, (16 : ℝ)⁻¹ ≤ (((1 + |(k i : ℝ)|) ^ 2)⁻¹) ^ 2 := fun i ↦ by
    have : |(k i : ℝ)| ≤ 1 := by exact_mod_cast hk i
    rw [inv_pow, ← pow_mul]
    calc (16 : ℝ)⁻¹ = (2 ^ (2 * 2))⁻¹ := by norm_num
      _ ≤ ((1 + |(k i : ℝ)|) ^ (2 * 2))⁻¹ := by gcongr; linarith
  have hprod : (16 : ℝ)⁻¹ ^ d ≤ cvLatticeWeight k ^ 2 := by
    rw [cvLatticeWeight, ← Finset.prod_pow, ← Fin.prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ h i
  rw [inv_pow] at hprod
  calc (1 : ℝ) = 16 ^ d * (16 ^ d)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
    _ ≤ 16 ^ d * cvLatticeWeight k ^ 2 := by gcongr

private lemma inv_one_add_norm_pow_le_cv {x y : TauCeti.CoordinateSpace d}
    {j j' : Fin d → ℤ} (hx : x ∈ closedBall (TauCeti.latticePoint j) √d)
    (hy : y ∈ closedBall (TauCeti.latticePoint j') √d) :
    ((1 + ‖x - y‖) ^ (4 * d))⁻¹ ≤
      (1 + 2 * √d) ^ (4 * d) * cvLatticeWeight (j - j') ^ 2 := by
  set δ := j - j'
  have hδ : 1 + ‖TauCeti.latticePoint δ‖ ≤ (1 + 2 * √d) * (1 + ‖x - y‖) := by
    rw [mem_closedBall, dist_eq_norm] at hx hy
    have heq : TauCeti.latticePoint δ =
        (x - y) - (x - TauCeti.latticePoint j) + (y - TauCeti.latticePoint j') := by
      rw [TauCeti.latticePoint_sub]; abel
    have h := norm_add₃_le (a := x - y) (b := -(x - TauCeti.latticePoint j))
      (c := y - TauCeti.latticePoint j')
    rw [norm_neg, ← sub_eq_add_neg, ← heq] at h
    nlinarith [norm_nonneg (x - y), Real.sqrt_nonneg d]
  have hcoord : ∀ i, |(δ i : ℝ)| ≤ ‖TauCeti.latticePoint δ‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (TauCeti.latticePoint δ) i
  have hprod : ∏ i, (1 + |(δ i : ℝ)|) ^ 4 ≤
      (1 + ‖TauCeti.latticePoint δ‖) ^ (4 * d) := by
    rw [pow_mul, ← Fin.prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by gcongr; exact hcoord i
  have hw : cvLatticeWeight δ ^ 2 = (∏ i, (1 + |(δ i : ℝ)|) ^ 4)⁻¹ := by
    rw [cvLatticeWeight, ← Finset.prod_pow, ← prod_inv_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [inv_pow, ← pow_mul]
  have hpos : 0 < ∏ i, (1 + |(δ i : ℝ)|) ^ 4 := prod_pos fun _ _ ↦ by positivity
  rw [hw]
  calc ((1 + ‖x - y‖) ^ (4 * d))⁻¹
      = (1 + 2 * √d) ^ (4 * d) * (((1 + 2 * √d) * (1 + ‖x - y‖)) ^ (4 * d))⁻¹ := by
        rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ (1 + 2 * √d) ^ (4 * d) *
          ((1 + ‖TauCeti.latticePoint δ‖) ^ (4 * d))⁻¹ := by gcongr
    _ ≤ (1 + 2 * √d) ^ (4 * d) * (∏ i, (1 + |(δ i : ℝ)|) ^ 4)⁻¹ := by gcongr

private def cvCellVolume (d : ℕ) : ℝ≥0 :=
  (volume (closedBall (0 : TauCeti.CoordinateSpace d) √d)).toNNReal

private lemma volume_closedBall_eq_cvCellVolume (c : TauCeti.CoordinateSpace d) :
    volume (closedBall c √d) = cvCellVolume d := by
  rw [cvCellVolume, Measure.addHaar_closedBall_center,
    ENNReal.coe_toNNReal measure_closedBall_lt_top.ne]

private def cvPairWeight (k : (Fin d → ℤ) × (Fin d → ℤ)) : ℝ :=
  cvLatticeWeight k.1 * cvLatticeWeight k.2

private lemma cvPairWeight_nonneg (k : (Fin d → ℤ) × (Fin d → ℤ)) : 0 ≤ cvPairWeight k :=
  mul_nonneg (cvLatticeWeight_nonneg _) (cvLatticeWeight_nonneg _)

private lemma summable_cvPairWeight : Summable (cvPairWeight (d := d)) :=
  summable_cvLatticeWeight.mul_of_nonneg summable_cvLatticeWeight cvLatticeWeight_nonneg
    cvLatticeWeight_nonneg

private def cvBumpBound (d : ℕ) : ℝ :=
  max ((TauCeti.hasCompactSupport_latticeBump.exists_bound_iteratedFDeriv
    (TauCeti.contDiff_latticeBump (n := d)) (4 * d)).choose) 0

private lemma norm_iteratedFDeriv_latticeBump_le (p : ℕ) (hp : p ≤ 4 * d)
    (x : TauCeti.CoordinateSpace d) :
    ‖iteratedFDeriv ℝ p (TauCeti.latticeBump d) x‖ ≤ cvBumpBound d :=
  ((TauCeti.hasCompactSupport_latticeBump.exists_bound_iteratedFDeriv
    (TauCeti.contDiff_latticeBump (n := d)) (4 * d)).choose_spec.2 p hp x).trans (le_max_left _ _)

private def cvPieceConst (d : ℕ) (Cχ C : ℝ) : ℝ :=
  2 ^ (4 * d) * (4 ^ (4 * d) * (2 ^ (4 * d) * (Cχ * Cχ) * (C * C)) * cvCellVolume d) *
    ((1 + 2 * √d) ^ (4 * d) * 16 ^ d)

/-- Explicit dimension-only constant in the scalar $S^0_{0,0}$ Calderón–Vaillancourt bound. -/
def cvConst (d : ℕ) : ℝ :=
  √(cvPieceConst d (cvBumpBound d) ((2 * π) ^ (4 * d)) * cvCellVolume d) *
    (∑' k : (Fin d → ℤ) × (Fin d → ℤ), cvPairWeight k)

/-- The dimension-only Calderón–Vaillancourt constant `cvConst d` is nonnegative. -/
lemma cvConst_nonneg (d : ℕ) : 0 ≤ cvConst d := by
  unfold cvConst
  exact mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg cvPairWeight_nonneg)

private lemma cvPieceConst_nonneg (d : ℕ) (Cχ C : ℝ) : 0 ≤ cvPieceConst d Cχ C := by
  unfold cvPieceConst
  have h1 : 0 ≤ (cvCellVolume d : ℝ) := NNReal.coe_nonneg _
  have h2 : 0 ≤ Cχ * Cχ := mul_self_nonneg Cχ
  have h3 : 0 ≤ C * C := mul_self_nonneg C
  positivity

private lemma cvPieceConst_scale (d : ℕ) (Cχ C M : ℝ) :
    cvPieceConst d Cχ (C * M) = cvPieceConst d Cχ C * M ^ 2 := by
  unfold cvPieceConst; ring

private lemma norm_fourier_cutoff_mul_le {f g : TauCeti.CoordinateSpace d → ℂ}
    (hf : ContDiff ℝ (4 * d) f) (hg : ContDiff ℝ (4 * d) g)
    {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ p ≤ 4 * d, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    (hgC : ∀ p ≤ 4 * d, ∀ x, ‖iteratedFDeriv ℝ p g x‖ ≤ C)
    (j j' : Fin d → ℤ) (w : TauCeti.CoordinateSpace d) :
    ‖𝓕 (fun x ↦ (TauCeti.latticeBump d (x - TauCeti.latticePoint j) *
        TauCeti.latticeBump d (x - TauCeti.latticePoint j')) •
        (ContinuousLinearMap.adjointCompL
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (f x))
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (g x)))) w‖ ≤
      2 ^ (4 * d) * (4 ^ (4 * d) *
        (2 ^ (4 * d) * (cvBumpBound d * cvBumpBound d) * (C * C)) * cvCellVolume d) *
        ((1 + ‖w‖) ^ (4 * d))⁻¹ := by
  set N := 4 * d
  set Cχ := cvBumpBound d
  let smulCLM : ℂ →L[ℝ] (ℂ →L[ℂ] ℂ) :=
    (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ
  have hsmul_norm : ‖smulCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun z ↦ ?_
    simp [smulCLM, mul_comm]
  let fCLM : TauCeti.CoordinateSpace d → (ℂ →L[ℂ] ℂ) := smulCLM ∘ f
  let gCLM : TauCeti.CoordinateSpace d → (ℂ →L[ℂ] ℂ) := smulCLM ∘ g
  have hfCLM : ContDiff ℝ N fCLM := smulCLM.contDiff.comp hf
  have hgCLM : ContDiff ℝ N gCLM := smulCLM.contDiff.comp hg
  have hfCLM_bd : ∀ p ≤ N, ∀ x, ‖iteratedFDeriv ℝ p fCLM x‖ ≤ C := fun p hp x ↦ by
    rw [smulCLM.iteratedFDeriv_comp_left hf.contDiffAt (mod_cast hp)]
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      ((mul_le_mul_of_nonneg_right hsmul_norm (norm_nonneg _)).trans
        (by rw [one_mul]; exact hfC p hp x))
  have hgCLM_bd : ∀ p ≤ N, ∀ x, ‖iteratedFDeriv ℝ p gCLM x‖ ≤ C := fun p hp x ↦ by
    rw [smulCLM.iteratedFDeriv_comp_left hg.contDiffAt (mod_cast hp)]
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      ((mul_le_mul_of_nonneg_right hsmul_norm (norm_nonneg _)).trans
        (by rw [one_mul]; exact hgC p hp x))
  have hχ' : ∀ c : TauCeti.CoordinateSpace d, ∀ p ≤ N, ∀ x,
      ‖iteratedFDeriv ℝ p (fun y ↦ TauCeti.latticeBump d (y - c)) x‖ ≤ Cχ :=
    fun c p hp x ↦ by
      rw [iteratedFDeriv_comp_sub]; exact norm_iteratedFDeriv_latticeBump_le p hp _
  have hφ : ∀ p ≤ N, ∀ x, ‖iteratedFDeriv ℝ p
      (fun y ↦ TauCeti.latticeBump d (y - TauCeti.latticePoint j) *
        TauCeti.latticeBump d (y - TauCeti.latticePoint j')) x‖ ≤ 2 ^ N * (Cχ * Cχ) :=
    fun p hp x ↦ by
      have h := (ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
        (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
        (TauCeti.contDiff_latticeBump.comp (contDiff_id.sub contDiff_const))
        (TauCeti.contDiff_latticeBump.comp (contDiff_id.sub contDiff_const))
        (hχ' (TauCeti.latticePoint j)) (hχ' (TauCeti.latticePoint j')) hp x
      simp only [ContinuousLinearMap.mul_apply', Function.comp_def, id] at h
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hp)
        (mul_self_nonneg Cχ))
  have hcont : ContDiff ℝ N (fun y ↦ TauCeti.latticeBump d (y - TauCeti.latticePoint j) *
      TauCeti.latticeBump d (y - TauCeti.latticePoint j')) :=
    (TauCeti.contDiff_latticeBump.comp (contDiff_id.sub contDiff_const)).mul
      (TauCeti.contDiff_latticeBump.comp (contDiff_id.sub contDiff_const))
  let B := ContinuousLinearMap.adjointCompL (V := ℂ) (W := ℂ)
  have hB : ‖B‖ ≤ 1 :=
    opNorm_le_bound₂ _ zero_le_one fun S T ↦ by
      rw [one_mul]; exact ContinuousLinearMap.norm_adjointCompL_apply_le S T
  have hBfg : ∀ q ≤ N, ∀ y,
      ‖iteratedFDeriv ℝ q (fun y ↦ B (fCLM y) (gCLM y)) y‖ ≤ 2 ^ N * (C * C) :=
    fun q hq y ↦
      (B.norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
        hB hfCLM hgCLM hfCLM_bd hgCLM_bd hq y).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hq) (mul_self_nonneg C))
  have hsmul_bd : ∀ p ≤ N, ∀ x, ‖iteratedFDeriv ℝ p
      (fun y ↦ (TauCeti.latticeBump d (y - TauCeti.latticePoint j) *
        TauCeti.latticeBump d (y - TauCeti.latticePoint j')) •
        B (fCLM y) (gCLM y)) x‖ ≤
      4 ^ N * (2 ^ N * (Cχ * Cχ) * (C * C)) := fun p hp x ↦ by
    have h := (ContinuousLinearMap.lsmul ℝ ℝ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear
      ContinuousLinearMap.opNorm_lsmul_le hcont
      ((B.contDiff.comp hfCLM).clm_apply hgCLM) hφ hBfg hp x
    simp only [ContinuousLinearMap.lsmul_apply] at h
    have := mul_self_nonneg Cχ
    have := mul_self_nonneg C
    refine h.trans ?_
    calc 2 ^ p * (2 ^ N * (Cχ * Cχ) * (2 ^ N * (C * C)))
        ≤ 2 ^ N * (2 ^ N * (Cχ * Cχ) * (2 ^ N * (C * C))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hp) (by positivity)
      _ = 4 ^ N * (2 ^ N * (Cχ * Cχ) * (C * C)) := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  have hsupp : tsupport (fun x ↦ (TauCeti.latticeBump d (x - TauCeti.latticePoint j) *
      TauCeti.latticeBump d (x - TauCeti.latticePoint j')) •
      B (fCLM x) (gCLM x)) ⊆ closedBall (TauCeti.latticePoint j) √d :=
    closure_minimal (fun x hx ↦ TauCeti.mem_closedBall_of_latticeBump_sub_ne_zero
      (left_ne_zero_of_mul (left_ne_zero_of_smul hx))) isClosed_closedBall
  have h := TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset
    (hcont.smul ((B.contDiff.comp hfCLM).clm_apply hgCLM))
    measure_closedBall_lt_top.ne hsupp hsmul_bd w
  rw [Measure.real, volume_closedBall_eq_cvCellVolume, ENNReal.coe_toReal] at h
  rw [le_mul_inv_iff₀ (by positivity), mul_comm]
  exact h

private lemma norm_fourier_cutoff_mul_compAdjoint_le {f g : TauCeti.CoordinateSpace d → ℂ}
    (hf : ContDiff ℝ (4 * d) f) (hg : ContDiff ℝ (4 * d) g)
    {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ p ≤ 4 * d, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    (hgC : ∀ p ≤ 4 * d, ∀ x, ‖iteratedFDeriv ℝ p g x‖ ≤ C)
    (j j' : Fin d → ℤ) (w : TauCeti.CoordinateSpace d) :
    ‖𝓕 (fun x ↦ (TauCeti.latticeBump d (x - TauCeti.latticePoint j) *
        TauCeti.latticeBump d (x - TauCeti.latticePoint j')) •
        (ContinuousLinearMap.compAdjointL
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (f x))
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (g x)))) w‖ ≤
      2 ^ (4 * d) * (4 ^ (4 * d) *
        (2 ^ (4 * d) * (cvBumpBound d * cvBumpBound d) * (C * C)) * cvCellVolume d) *
        ((1 + ‖w‖) ^ (4 * d))⁻¹ := by
  have heq : ∀ x,
      ContinuousLinearMap.compAdjointL (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (f x))
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (g x)) =
      ContinuousLinearMap.adjointCompL (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (f x))
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (g x)) := by
    intro x
    apply ContinuousLinearMap.ext
    intro z
    simp only [ContinuousLinearMap.compAdjointL_apply, ContinuousLinearMap.adjointCompL_apply,
      ContinuousLinearMap.comp_apply]
    have hadj : ∀ (c w : ℂ),
        (ContinuousLinearMap.adjoint (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c)) w =
          starRingEnd ℂ c * w := by
      intro c w
      have h := ContinuousLinearMap.adjoint_inner_right
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) (1 : ℂ) w
      simpa [mul_comm] using h
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, hadj, smul_eq_mul]
    ring
  simp_rw [heq]
  exact norm_fourier_cutoff_mul_le hf hg hC hfC hgC j j' w

private def cvPieceK (a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (ν : (Fin d → ℤ) × (Fin d → ℤ))
    (x ζ : TauCeti.CoordinateSpace d) : ℂ →L[ℂ] ℂ :=
  𝐞 ⟪ζ, x⟫ • ((TauCeti.latticeBump d (x - TauCeti.latticePoint ν.1) *
    TauCeti.latticeBump d (ζ - TauCeti.latticePoint ν.2)) •
    ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (a (x, (2 * π) • ζ)))

private lemma continuous_cvPieceK
    {a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ} (hcont : Continuous a)
    (ν : (Fin d → ℤ) × (Fin d → ℤ)) :
    Continuous (Function.uncurry (cvPieceK a ν)) := by
  have hsmul : Continuous (fun p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d ↦
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (a (p.1, (2 * π) • p.2))) :=
    (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)).continuous.comp
      (hcont.comp (continuous_fst.prodMk (continuous_snd.const_smul (2 * π))))
  exact (Real.continuous_fourierChar.comp (continuous_snd.inner continuous_fst)).smul
    ((((TauCeti.contDiff_latticeBump (k := 0)).continuous.comp
        (continuous_fst.sub continuous_const)).mul
      ((TauCeti.contDiff_latticeBump (k := 0)).continuous.comp
        (continuous_snd.sub continuous_const))).smul hsmul)

private lemma cvPieceK_supp (a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (ν : (Fin d → ℤ) × (Fin d → ℤ)) (x ζ : TauCeti.CoordinateSpace d)
    (h : cvPieceK a ν x ζ ≠ 0) :
    x ∈ closedBall (TauCeti.latticePoint ν.1) √d ∧
      ζ ∈ closedBall (TauCeti.latticePoint ν.2) √d := by
  have h' := right_ne_zero_of_smul h
  have h'' := left_ne_zero_of_smul h'
  exact ⟨TauCeti.mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul h''),
    TauCeti.mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul h'')⟩

private lemma cvPieceK_norm_le {a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ p, ‖a p‖ ≤ M)
    (ν : (Fin d → ℤ) × (Fin d → ℤ)) (x ζ : TauCeti.CoordinateSpace d) :
    ‖cvPieceK a ν x ζ‖ ≤ (⟨M, hM⟩ : ℝ≥0) := by
  simp only [cvPieceK, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (TauCeti.norm_latticeBump_mul_le _ _)).trans ?_
  have hsr :
      ‖ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (a (x, (2 * π) • ζ))‖ ≤
        ‖a (x, (2 * π) • ζ)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    simp [mul_comm]
  exact hsr.trans (h0 _)

private lemma cv_ae_cell
    {K : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d → ℂ →L[ℂ] ℂ}
    {c : ℝ≥0} {j k : Fin d → ℤ}
    (hsupp : ∀ x y, K x y ≠ 0 → x ∈ closedBall (TauCeti.latticePoint j) √d ∧
      y ∈ closedBall (TauCeti.latticePoint k) √d)
    (hc : ∀ x y, ‖K x y‖ ≤ c) :
    (∀ᵐ x ∂volume, ∫⁻ y, ‖K x y‖ₑ ≤ ↑(c * cvCellVolume d)) ∧
      ∀ᵐ y ∂volume, ∫⁻ x, ‖K x y‖ₑ ≤ ↑(c * cvCellVolume d) := by
  have h : ∀ x y, ‖K x y‖ₑ ≤ (closedBall (TauCeti.latticePoint j) √d).indicator
      (fun _ ↦ (closedBall (TauCeti.latticePoint k) √d).indicator
        (fun _ ↦ (c : ℝ≥0∞)) y) x := by
    intro x y
    by_cases hK : K x y = 0
    · rw [hK, eNorm_zero]; exact bot_le
    · obtain ⟨hx, hy⟩ := hsupp x y hK
      simpa [hx, hy, eNorm_le_coe, ← NNReal.coe_le_coe] using hc x y
  refine ⟨.of_forall fun x ↦ ?_, .of_forall fun y ↦ ?_⟩
  · refine (TauCeti.lintegral_enorm_row_le_of_le_indicator
      measurableSet_closedBall h x).trans_eq ?_
    rw [volume_closedBall_eq_cvCellVolume, ENNReal.coe_mul]
  · refine (TauCeti.lintegral_enorm_column_le_of_le_indicator
      measurableSet_closedBall h y).trans_eq ?_
    rw [volume_closedBall_eq_cvCellVolume, ENNReal.coe_mul]

private noncomputable def cvPieceOp
    {a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hcont : Continuous a) {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ p, ‖a p‖ ≤ M)
    (ν : (Fin d → ℤ) × (Fin d → ℤ)) :
    Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
  TauCeti.integralOperatorLp (cvPieceK a ν) 2 (continuous_cvPieceK hcont ν).aestronglyMeasurable
    (cv_ae_cell (cvPieceK_supp a ν) (cvPieceK_norm_le hM h0 ν)).1
    (cv_ae_cell (cvPieceK_supp a ν) (cvPieceK_norm_le hM h0 ν)).2

private lemma cvSchur_norm_le
    {K F : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace d → ℂ →L[ℂ] ℂ}
    {k k' : Fin d → ℤ} {hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume)}
    (hKF : ∀ x y, K x y = ((TauCeti.latticeBump d (x - TauCeti.latticePoint k) *
      TauCeti.latticeBump d (y - TauCeti.latticePoint k') : ℝ) : ℂ) • F x y)
    {r : ℝ} (hr : 0 ≤ r) (hKr : ∀ x y, ‖K x y‖ ≤ r)
    {T : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))}
    (hT : ∀ {A B : ℝ≥0} (hA : ∀ᵐ x ∂volume, ∫⁻ y, ‖K x y‖ₑ ≤ A)
      (hB : ∀ᵐ y ∂volume, ∫⁻ x, ‖K x y‖ₑ ≤ B),
      T = TauCeti.integralOperatorLp K 2 hK hA hB) :
    ‖T‖ ≤ r * cvCellVolume d := by
  have hsupp : ∀ x y, K x y ≠ 0 →
      x ∈ closedBall (TauCeti.latticePoint k) √d ∧
        y ∈ closedBall (TauCeti.latticePoint k') √d := by
    intro x y h
    rw [hKF] at h
    have h' := Complex.ofReal_ne_zero.1 (left_ne_zero_of_smul h)
    exact ⟨TauCeti.mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul h'),
      TauCeti.mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul h')⟩
  obtain ⟨hA, hB⟩ := cv_ae_cell hsupp fun x y ↦ (hKr x y).trans (Real.le_coe_toNNReal _)
  rw [hT hA hB]
  refine TauCeti.norm_integralOperatorLp_le_max.trans ?_
  rw [max_self, NNReal.coe_mul, Real.coe_toNNReal _ hr]

private lemma cvPieceOp_adj_comp_le
    {a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hcont : Continuous a)
    (hx_cd : ∀ ξ, ContDiff ℝ (4 * d) fun y ↦ a (y, ξ))
    {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ p, ‖a p‖ ≤ M)
    (hx_bd : ∀ p ≤ 4 * d, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ a (y, ξ)) x‖ ≤ M)
    (ν μ : (Fin d → ℤ) × (Fin d → ℤ)) :
    ‖ContinuousLinearMap.adjoint (cvPieceOp hcont hM h0 ν) ∘L cvPieceOp hcont hM h0 μ‖ ≤
      cvPieceConst d (cvBumpBound d) ((2 * π) ^ (4 * d) * M) *
        cvPairWeight (ν - μ) ^ 2 * cvCellVolume d := by
  set C' : ℝ := (2 * π) ^ (4 * d) * M
  have hC' : 0 ≤ C' := by positivity
  have hMC' : M ≤ C' := le_mul_of_one_le_left hM (one_le_pow₀ (by linarith [two_le_pi]))
  have hker : ∀ ζ' ζ,
      ∫ x, ContinuousLinearMap.adjoint (cvPieceK a ν x ζ') ∘L cvPieceK a μ x ζ =
      ((TauCeti.latticeBump d (ζ' - TauCeti.latticePoint ν.2) *
        TauCeti.latticeBump d (ζ - TauCeti.latticePoint μ.2) : ℝ) : ℂ) •
        𝓕 (fun x ↦ (TauCeti.latticeBump d (x - TauCeti.latticePoint ν.1) *
          TauCeti.latticeBump d (x - TauCeti.latticePoint μ.1)) •
          ContinuousLinearMap.adjointCompL
            (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (a (x, (2 * π) • ζ')))
            (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (a (x, (2 * π) • ζ))))
          (ζ' - ζ) := by
    intro ζ' ζ
    rw [Real.fourier_eq, ← integral_smul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [cvPieceK, ContinuousLinearMap.adjointCompL_apply, Circle.smul_def,
      ← Complex.coe_smul, map_smulₛₗ, smul_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul]
    congr 1
    have hph : (𝐞 (-⟪x, ζ' - ζ⟫) : ℂ) =
        (starRingEnd ℂ) (𝐞 ⟪ζ', x⟫ : ℂ) * 𝐞 ⟪ζ, x⟫ := by
      rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← Circle.coe_mul,
        ← AddChar.map_add_eq_mul, inner_sub_right, real_inner_comm x ζ', real_inner_comm x ζ,
        neg_sub, neg_add_eq_sub]
    rw [hph, map_mul, Complex.conj_ofReal]
    push_cast; ring
  refine cvSchur_norm_le hker (mul_nonneg (cvPieceConst_nonneg d _ _) (sq_nonneg _))
    (fun ζ' ζ ↦ ?_) (fun hA hB ↦ by
      rw [cvPieceOp, cvPieceOp, TauCeti.adjoint_comp_integralOperatorLp (hA := hA) (hB := hB)])
  rw [hker, norm_smul, Complex.norm_real]
  have hRHS : 0 ≤ cvPieceConst d (cvBumpBound d) C' * cvPairWeight (ν - μ) ^ 2 :=
    mul_nonneg (cvPieceConst_nonneg d _ _) (sq_nonneg _)
  by_cases hc : TauCeti.latticeBump d (ζ' - TauCeti.latticePoint ν.2) *
      TauCeti.latticeBump d (ζ - TauCeti.latticePoint μ.2) = 0
  · simpa [hc] using hRHS
  by_cases hj : ∀ i, |(ν.1 - μ.1) i| ≤ 1
  · have hF := norm_fourier_cutoff_mul_le (hx_cd ((2 * π) • ζ'))
      (hx_cd ((2 * π) • ζ)) hC'
      (fun p hp x ↦ (hx_bd p hp x _).trans hMC') (fun p hp x ↦ (hx_bd p hp x _).trans hMC')
      ν.1 μ.1 (ζ' - ζ)
    refine (mul_le_of_le_one_left (norm_nonneg _) (TauCeti.norm_latticeBump_mul_le _ _)).trans ?_
    have h1 := one_le_cvLatticeWeight_sq hj
    have h2 := inv_one_add_norm_pow_le_cv
      (TauCeti.mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul hc))
      (TauCeti.mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul hc))
    set K₀ := 2 ^ (4 * d) * (4 ^ (4 * d) *
      (2 ^ (4 * d) * (cvBumpBound d * cvBumpBound d) * (C' * C')) * cvCellVolume d)
    have hK₀ : 0 ≤ K₀ := by
      have hvol : 0 ≤ (cvCellVolume d : ℝ) := NNReal.coe_nonneg _
      have hbb : 0 ≤ cvBumpBound d * cvBumpBound d := mul_self_nonneg _
      positivity
    refine hF.trans ?_
    calc K₀ * ((1 + ‖ζ' - ζ‖) ^ (4 * d))⁻¹
        ≤ K₀ * ((1 + 2 * √d) ^ (4 * d) * cvLatticeWeight (ν.2 - μ.2) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hK₀
      _ ≤ K₀ * ((1 + 2 * √d) ^ (4 * d) * cvLatticeWeight (ν.2 - μ.2) ^ 2) *
            (16 ^ d * cvLatticeWeight (ν.1 - μ.1) ^ 2) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = cvPieceConst d (cvBumpBound d) C' * cvPairWeight (ν - μ) ^ 2 := by
          simp only [cvPieceConst, cvPairWeight, Prod.fst_sub, Prod.snd_sub, K₀]; ring
  · obtain ⟨i, hi⟩ := not_forall.1 hj
    have hzero : (fun x ↦ (TauCeti.latticeBump d (x - TauCeti.latticePoint ν.1) *
        TauCeti.latticeBump d (x - TauCeti.latticePoint μ.1)) •
        ContinuousLinearMap.adjointCompL
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (a (x, (2 * π) • ζ')))
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (a (x, (2 * π) • ζ)))) = 0 :=
      funext fun x ↦ by
        rw [TauCeti.latticeBump_mul_eq_zero_of_one_lt_abs (by simpa using not_le.1 hi) x,
          zero_smul, Pi.zero_apply]
    rw [hzero]
    simpa [Real.fourier_eq, Circle.smul_def] using hRHS

private lemma cvPieceOp_comp_adj_le
    {a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hcont : Continuous a)
    (hξ_cd : ∀ x, ContDiff ℝ (4 * d) fun η ↦ a (x, η))
    {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ p, ‖a p‖ ≤ M)
    (hξ_bd : ∀ p ≤ 4 * d, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun η ↦ a (x, η)) ξ‖ ≤ M)
    (ν μ : (Fin d → ℤ) × (Fin d → ℤ)) :
    ‖cvPieceOp hcont hM h0 ν ∘L ContinuousLinearMap.adjoint (cvPieceOp hcont hM h0 μ)‖ ≤
      cvPieceConst d (cvBumpBound d) ((2 * π) ^ (4 * d) * M) *
        cvPairWeight (ν - μ) ^ 2 * cvCellVolume d := by
  set C' : ℝ := (2 * π) ^ (4 * d) * M
  have hC' : 0 ≤ C' := by positivity
  have hker : ∀ x y, ∫ ζ, cvPieceK a ν x ζ ∘L ContinuousLinearMap.adjoint (cvPieceK a μ y ζ) =
      ((TauCeti.latticeBump d (x - TauCeti.latticePoint ν.1) *
        TauCeti.latticeBump d (y - TauCeti.latticePoint μ.1) : ℝ) : ℂ) •
        𝓕 (fun ζ ↦ (TauCeti.latticeBump d (ζ - TauCeti.latticePoint ν.2) *
          TauCeti.latticeBump d (ζ - TauCeti.latticePoint μ.2)) •
          ContinuousLinearMap.compAdjointL
            (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (a (y, (2 * π) • ζ)))
            (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (a (x, (2 * π) • ζ))))
          (y - x) := by
    intro x y
    rw [Real.fourier_eq, ← integral_smul]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp only [cvPieceK, ContinuousLinearMap.compAdjointL_apply, Circle.smul_def,
      ← Complex.coe_smul, map_smulₛₗ, smul_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul]
    congr 1
    have hph : (𝐞 (-⟪ζ, y - x⟫) : ℂ) =
        (𝐞 ⟪ζ, x⟫ : ℂ) * (starRingEnd ℂ) (𝐞 ⟪ζ, y⟫ : ℂ) := by
      rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← Circle.coe_mul,
        ← AddChar.map_add_eq_mul, inner_sub_right, neg_sub, sub_eq_add_neg]
    rw [hph, map_mul, Complex.conj_ofReal]
    push_cast; ring
  have h2π : 1 ≤ ‖2 * π‖ := by
    rw [Real.norm_of_nonneg two_pi_pos.le]; linarith [two_le_pi]
  have hfC : ∀ z, ∀ p ≤ 4 * d, ∀ ζ : TauCeti.CoordinateSpace d,
      ‖iteratedFDeriv ℝ p (fun η ↦ a (z, (2 * π) • η)) ζ‖ ≤ C' :=
    fun z p hp ζ ↦ by
      simpa only [Real.norm_of_nonneg two_pi_pos.le, C'] using
        (hξ_cd z).norm_iteratedFDeriv_comp_const_smul_le (hξ_bd · · z) h2π hp ζ
  refine cvSchur_norm_le hker (mul_nonneg (cvPieceConst_nonneg d _ _) (sq_nonneg _))
    (fun x y ↦ ?_) (fun hA hB ↦ by
      rw [cvPieceOp, cvPieceOp, TauCeti.integralOperatorLp_comp_adjoint (hA := hA) (hB := hB)])
  rw [hker, norm_smul, Complex.norm_real]
  have hRHS : 0 ≤ cvPieceConst d (cvBumpBound d) C' * cvPairWeight (ν - μ) ^ 2 :=
    mul_nonneg (cvPieceConst_nonneg d _ _) (sq_nonneg _)
  by_cases hc : TauCeti.latticeBump d (x - TauCeti.latticePoint ν.1) *
      TauCeti.latticeBump d (y - TauCeti.latticePoint μ.1) = 0
  · simpa [hc] using hRHS
  by_cases hk : ∀ i, |(ν.2 - μ.2) i| ≤ 1
  · have hF := norm_fourier_cutoff_mul_compAdjoint_le
      ((hξ_cd y).comp (contDiff_const_smul _)) ((hξ_cd x).comp (contDiff_const_smul _)) hC'
      (hfC y) (hfC x) ν.2 μ.2 (y - x)
    rw [norm_sub_rev y x] at hF
    refine (mul_le_of_le_one_left (norm_nonneg _) (TauCeti.norm_latticeBump_mul_le _ _)).trans ?_
    have h1 := one_le_cvLatticeWeight_sq hk
    have h2 := inv_one_add_norm_pow_le_cv
      (TauCeti.mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul hc))
      (TauCeti.mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul hc))
    set K₀ := 2 ^ (4 * d) * (4 ^ (4 * d) *
      (2 ^ (4 * d) * (cvBumpBound d * cvBumpBound d) * (C' * C')) * cvCellVolume d)
    have hK₀ : 0 ≤ K₀ := by
      have hvol : 0 ≤ (cvCellVolume d : ℝ) := NNReal.coe_nonneg _
      have hbb : 0 ≤ cvBumpBound d * cvBumpBound d := mul_self_nonneg _
      positivity
    refine hF.trans ?_
    calc K₀ * ((1 + ‖x - y‖) ^ (4 * d))⁻¹
        ≤ K₀ * ((1 + 2 * √d) ^ (4 * d) * cvLatticeWeight (ν.1 - μ.1) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hK₀
      _ ≤ K₀ * ((1 + 2 * √d) ^ (4 * d) * cvLatticeWeight (ν.1 - μ.1) ^ 2) *
            (16 ^ d * cvLatticeWeight (ν.2 - μ.2) ^ 2) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = cvPieceConst d (cvBumpBound d) C' * cvPairWeight (ν - μ) ^ 2 := by
          simp only [cvPieceConst, cvPairWeight, Prod.fst_sub, Prod.snd_sub, K₀]; ring
  · obtain ⟨i, hi⟩ := not_forall.1 hk
    have hzero : (fun ζ ↦ (TauCeti.latticeBump d (ζ - TauCeti.latticePoint ν.2) *
        TauCeti.latticeBump d (ζ - TauCeti.latticePoint μ.2)) •
        ContinuousLinearMap.compAdjointL
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (a (y, (2 * π) • ζ)))
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (a (x, (2 * π) • ζ)))) = 0 :=
      funext fun ζ ↦ by
        rw [TauCeti.latticeBump_mul_eq_zero_of_one_lt_abs (by simpa using not_le.1 hi) ζ,
          zero_smul, Pi.zero_apply]
    rw [hzero]
    simpa [Real.fourier_eq, Circle.smul_def] using hRHS

private lemma hasSum_cvLatticeBump_mul (x ζ : TauCeti.CoordinateSpace d) :
    HasSum (fun ν : (Fin d → ℤ) × (Fin d → ℤ) ↦
      TauCeti.latticeBump d (x - TauCeti.latticePoint ν.1) *
        TauCeti.latticeBump d (ζ - TauCeti.latticePoint ν.2)) 1 := by
  simpa using (TauCeti.hasSum_latticeBump_sub x).mul (TauCeti.hasSum_latticeBump_sub ζ)
    ((TauCeti.hasSum_latticeBump_sub x).summable.mul_of_nonneg
      (TauCeti.hasSum_latticeBump_sub ζ).summable
      (fun _ ↦ TauCeti.latticeBump_nonneg _) fun _ ↦ TauCeti.latticeBump_nonneg _)

private lemma hasSum_integral_cvPieceK
    {a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hcont : Continuous a) {M : ℝ} (h0 : ∀ p, ‖a p‖ ≤ M)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) (x : TauCeti.CoordinateSpace d) :
    HasSum (fun ν ↦ ∫ ζ, cvPieceK a ν x ζ (𝓕 u ζ)) (opLValue a u x) := by
  let g : TauCeti.CoordinateSpace d → ℂ :=
    fun ζ ↦ (𝐞 ⟪ζ, x⟫ : ℂ) * a (x, (2 * π) • ζ) * 𝓕 u ζ
  have hg : Integrable g := by
    refine ((𝓕 u).integrable.norm.const_mul M).mono' ?_ (.of_forall fun ζ ↦ ?_)
    · exact ((continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))).mul
        (hcont.comp (continuous_const.prodMk
          (continuous_id.const_smul (2 * π))))).aestronglyMeasurable.mul
          (𝓕 u).continuous.aestronglyMeasurable
    · simp only [g, norm_mul, Circle.norm_coe, one_mul]
      exact mul_le_mul_of_nonneg_right (h0 _) (norm_nonneg _)
  let w : (Fin d → ℤ) × (Fin d → ℤ) → TauCeti.CoordinateSpace d → ℝ :=
    fun ν ζ ↦ TauCeti.latticeBump d (x - TauCeti.latticePoint ν.1) *
      TauCeti.latticeBump d (ζ - TauCeti.latticePoint ν.2)
  have hw_nn : ∀ ν ζ, 0 ≤ w ν ζ := fun ν ζ ↦
    mul_nonneg (TauCeti.latticeBump_nonneg _) (TauCeti.latticeBump_nonneg _)
  have hF : ∀ ν ζ, cvPieceK a ν x ζ (𝓕 u ζ) = w ν ζ • g ζ := fun ν ζ ↦ by
    simp only [cvPieceK, w, g, Circle.smul_def, smul_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, Complex.real_smul, smul_eq_mul]
    ring
  simp_rw [hF]
  have hmeas_ν : ∀ ν, AEStronglyMeasurable (fun ζ ↦ w ν ζ • g ζ) volume := fun ν ↦
    (((TauCeti.contDiff_latticeBump (k := 0)).continuous.comp
      (continuous_const.sub continuous_const)).mul
      ((TauCeti.contDiff_latticeBump (k := 0)).continuous.comp
        (continuous_id.sub continuous_const))).aestronglyMeasurable.smul hg.1
  have hnorm_ν : ∀ ν, ∀ᵐ ζ ∂volume, ‖w ν ζ • g ζ‖ ≤ w ν ζ * ‖g ζ‖ := fun ν ↦
    .of_forall fun ζ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw_nn ν ζ)]
  have hsumm : ∀ᵐ ζ ∂volume, Summable (fun ν ↦ w ν ζ * ‖g ζ‖) :=
    .of_forall fun ζ ↦ ((hasSum_cvLatticeBump_mul x ζ).mul_right _).summable
  have htsum_eq : (fun ζ ↦ ∑' ν, w ν ζ * ‖g ζ‖) = fun ζ ↦ ‖g ζ‖ :=
    funext fun ζ ↦ by rw [((hasSum_cvLatticeBump_mul x ζ).mul_right ‖g ζ‖).tsum_eq, one_mul]
  have htsum_int : Integrable (fun ζ ↦ ∑' ν, w ν ζ * ‖g ζ‖) volume := by
    rw [htsum_eq]; exact hg.norm
  have hpt_sum : ∀ᵐ ζ ∂volume, HasSum (fun ν ↦ w ν ζ • g ζ) (g ζ) :=
    .of_forall fun ζ ↦ by simpa [w, one_smul] using (hasSum_cvLatticeBump_mul x ζ).smul_const (g ζ)
  exact hasSum_integral_of_dominated_convergence
    (fun ν ζ ↦ w ν ζ * ‖g ζ‖) hmeas_ν hnorm_ν hsumm htsum_int hpt_sum

/-- **Quantitative scalar $S^0_{0,0}$ Calderón–Vaillancourt theorem**:
if `a : ℝᵈ × ℝᵈ → ℂ` is jointly continuous, `C^{4d}` in each variable separately, and all
spatial and frequency derivatives of order `≤ 4d` are uniformly bounded by `M ≥ 0`, then
`Op_L(a)` extends to a bounded operator `T : L²(ℝᵈ; ℂ) →L[ℂ] L²(ℝᵈ; ℂ)` with explicit norm bound
`‖T‖ ≤ cvConst d * M`. -/
theorem exists_opL_L2_bound
    (a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (hcont : Continuous a)
    (hx_cd : ∀ ξ, ContDiff ℝ (4 * d) fun y ↦ a (y, ξ))
    (hξ_cd : ∀ x, ContDiff ℝ (4 * d) fun η ↦ a (x, η))
    {M : ℝ} (hM : 0 ≤ M)
    (hx_bd : ∀ p ≤ 4 * d, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ a (y, ξ)) x‖ ≤ M)
    (hξ_bd : ∀ p ≤ 4 * d, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun η ↦ a (x, η)) ξ‖ ≤ M) :
    ∃ T : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
      ‖T‖ ≤ cvConst d * M ∧
      ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ), T (u.toLp 2) =ᵐ[volume] opLValue a u := by
  have h0 : ∀ p, ‖a p‖ ≤ M := fun p ↦ by
    simpa [norm_iteratedFDeriv_zero] using hx_bd 0 (Nat.zero_le _) p.1 p.2
  set C' : ℝ := (2 * π) ^ (4 * d) * M
  have hD_eq : √(cvPieceConst d (cvBumpBound d) C' * cvCellVolume d) *
      (∑' k : (Fin d → ℤ) × (Fin d → ℤ), cvPairWeight k) = cvConst d * M := by
    rw [show C' = (2 * π) ^ (4 * d) * M from rfl, cvPieceConst_scale,
      show cvPieceConst d (cvBumpBound d) ((2 * π) ^ (4 * d)) * M ^ 2 * cvCellVolume d =
        (cvPieceConst d (cvBumpBound d) ((2 * π) ^ (4 * d)) * cvCellVolume d) * M ^ 2 by ring,
      Real.sqrt_mul (mul_nonneg (cvPieceConst_nonneg d _ _) (NNReal.coe_nonneg _)),
      Real.sqrt_sq hM, cvConst]
    ring
  have hsum :
      ∀ {P : (Fin d → ℤ) × (Fin d → ℤ) → ℝ} (ν : (Fin d → ℤ) × (Fin d → ℤ)),
      (∀ μ, P μ ≤
        cvPieceConst d (cvBumpBound d) C' * cvPairWeight (ν - μ) ^ 2 * cvCellVolume d) →
      ∀ s : Finset ((Fin d → ℤ) × (Fin d → ℤ)),
        ∑ μ ∈ s, √(P μ) ≤ cvConst d * M := by
    intro P ν hP s
    rw [← hD_eq]
    calc ∑ μ ∈ s, √(P μ)
        ≤ ∑ μ ∈ s,
            √(cvPieceConst d (cvBumpBound d) C' * cvCellVolume d) * cvPairWeight (ν - μ) := by
          refine Finset.sum_le_sum fun μ _ ↦ ?_
          calc √(P μ)
              ≤ √(cvPieceConst d (cvBumpBound d) C' *
                  cvPairWeight (ν - μ) ^ 2 * cvCellVolume d) :=
                Real.sqrt_le_sqrt (hP μ)
            _ = √(cvPieceConst d (cvBumpBound d) C' * cvCellVolume d) *
                  cvPairWeight (ν - μ) := by
                rw [show cvPieceConst d (cvBumpBound d) C' *
                      cvPairWeight (ν - μ) ^ 2 * cvCellVolume d =
                    (cvPieceConst d (cvBumpBound d) C' * cvCellVolume d) *
                      cvPairWeight (ν - μ) ^ 2 by ring,
                  Real.sqrt_mul (mul_nonneg (cvPieceConst_nonneg d _ _) (NNReal.coe_nonneg _)),
                  Real.sqrt_sq (cvPairWeight_nonneg _)]
      _ = √(cvPieceConst d (cvBumpBound d) C' * cvCellVolume d) *
            ∑ μ ∈ s, cvPairWeight (ν - μ) := by
          rw [mul_sum]
      _ ≤ √(cvPieceConst d (cvBumpBound d) C' * cvCellVolume d) *
            ∑' k : (Fin d → ℤ) × (Fin d → ℤ), cvPairWeight k := by
          gcongr
          rw [← (Equiv.subLeft ν).tsum_eq]
          exact ((Equiv.subLeft ν).summable_iff.2 summable_cvPairWeight).sum_le_tsum s
            fun _ _ ↦ cvPairWeight_nonneg _
  obtain ⟨S, hS_norm, hS_sum⟩ := TauCeti.exists_hasSum_apply_of_almost_orthogonal
    (cvPieceOp hcont hM h0) (mul_nonneg (cvConst_nonneg d) hM)
    (fun ν s ↦ hsum ν (cvPieceOp_adj_comp_le hcont hx_cd hM h0 hx_bd ν) s)
    (fun ν s ↦ hsum ν (cvPieceOp_comp_adj_le hcont hξ_cd hM h0 hξ_bd ν) s)
  let F_iso : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
    (Lp.fourierTransformₗᵢ (TauCeti.CoordinateSpace d) ℂ).toContinuousLinearEquiv
  refine ⟨S ∘L F_iso, ?_, fun u ↦ ?_⟩
  · have hF_iso : ‖F_iso‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound F_iso zero_le_one fun x ↦ ?_
      rw [one_mul]; exact ((Lp.fourierTransformₗᵢ (TauCeti.CoordinateSpace d) ℂ).norm_map x).le
    calc ‖S ∘L F_iso‖ ≤ ‖S‖ * ‖F_iso‖ := opNorm_comp_le S F_iso
      _ ≤ (cvConst d * M) * 1 :=
          mul_le_mul hS_norm hF_iso (norm_nonneg _) (mul_nonneg (cvConst_nonneg d) hM)
      _ = cvConst d * M := mul_one _
  · have hu : F_iso (u.toLp 2) = (𝓕 u).toLp 2 := SchwartzMap.toLp_fourier_eq u
    rw [ContinuousLinearMap.comp_apply, hu]
    refine Lp.ae_eq_of_hasSum_of_ae_hasSum (hS_sum _) ?_
    have h1 : ∀ᵐ x ∂volume, ∀ ν,
        (cvPieceOp hcont hM h0 ν ((𝓕 u).toLp 2) : TauCeti.CoordinateSpace d → ℂ) x =
          ∫ ζ, cvPieceK a ν x ζ (𝓕 u ζ) := by
      refine ae_all_iff.2 fun ν ↦ ?_
      filter_upwards [TauCeti.coeFn_integralOperatorLp (K := cvPieceK a ν) (p := 2)
        (hK := (continuous_cvPieceK hcont ν).aestronglyMeasurable) ((𝓕 u).toLp 2)] with x hx
      rw [cvPieceOp, hx]
      exact integral_congr_ae (by filter_upwards [(𝓕 u).coeFn_toLp 2] with ζ hζ; rw [hζ])
    filter_upwards [h1] with x hx
    simp_rw [hx]
    exact hasSum_integral_cvPieceK hcont h0 u x

end CalderonVaillancourt

end SemiclassicalAnalysis

end Microlocal
