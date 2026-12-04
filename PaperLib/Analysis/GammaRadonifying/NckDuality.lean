/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.HilbertFactorization
public import PaperLib.Analysis.GammaRadonifying.QuarticKhintchine
public import PaperLib.Analysis.GammaRadonifying.SchattenDuality

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Infimal-Convolution Trace Duality and `1 < p ≤ 2` Noncommutative Khintchine Lower Bounds

This module defines the noncommutative Khintchine infimal-convolution norm `nckInfConv` on finite
families `x : ι → SchattenEnd ℂ K p hp`, proves its exact isometric trace duality against the
column/row intersection norm `max(‖colSquare w‖_{S^q}, ‖rowSquare w‖_{S^q})` (`1 < p < ∞`,
`p.HolderConjugate q`) via Hahn–Banach and `TauCeti.exists_schatten_dual_representation`, derives
the dual-upper-to-primal-lower Gaussian NCK bridge `TauCeti.nckInfConv_le_mul_of_dual_upper` for
`1 < p ≤ 2`, and instantiates it unconditionally at `p = 4 / 3` (`q = 4`) to obtain both the
`p = 4 / 3` noncommutative Khintchine lower bound and unconditional `S^{4/3}` Hilbert-output
factorization.

## Main declarations

* `TauCeti.nckInfConv`, `TauCeti.nckInfConv_def`, `TauCeti.nckInfConv_add_le`,
  `TauCeti.nckInfConv_smul`: infimal-convolution norm on `ι → SchattenEnd ℂ K p hp`.
* `TauCeti.norm_sum_operatorTrace_le_max_mul_nckInfConv`, `TauCeti.exists_norming_of_nckInfConv`,
  `TauCeti.nckInfConv_eq_sSup_tracePairing`: exact isometric trace-pairing duality between
  `nckInfConv` and `max(‖colSquare w‖_{S^q}, ‖rowSquare w‖_{S^q})`.
* `TauCeti.nckInfConv_le_mul_of_dual_upper`, `TauCeti.exists_decomp_of_dual_upper`: conditional
  dual-upper-to-primal-lower Gaussian NCK bridge for `1 < p ≤ 2`.
* `TauCeti.nck_four_thirds_lower`, `TauCeti.hilbertOutputFactorization_four_thirds`: unconditional
  `p = 4 / 3` noncommutative Khintchine lower bound and `S^{4/3}` Hilbert-output factorization.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace TauCeti

/-! ### Section 1: Infimal-Convolution Norm `nckInfConv` and Exact Trace Duality -/

section InfimalConvolutionDuality

variable {ι K : Type*} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma holderConjugate_inv_sum' {p q : ℝ} (hpq : p.HolderConjugate q) :
    1 / p + 1 / q = 1 := by
  simpa only [one_div] using hpq.inv_add_inv_eq_one

omit [Fintype ι] in
private lemma toCLM_sum_schattenEnd {p : ℝ} {hp : 1 ≤ p} (s : Finset ι)
    (f : ι → SchattenEnd ℂ K p hp) :
    (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := by
  rw [← OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ OperatorGauge.Carrier.toContinuousLinearMapL_apply (f i)

/-- The **noncommutative Khintchine infimal-convolution norm** on `ι → SchattenEnd ℂ K p hp`:
`nckInfConv x = inf { ‖colSquare y‖_{S^p} + ‖rowSquare z‖_{S^p} : x = y + z }`. -/
def nckInfConv {p : ℝ} {hp : 1 ≤ p} (x : ι → SchattenEnd ℂ K p hp) : ℝ :=
  sInf {r : ℝ | ∃ y z : ι → SchattenEnd ℂ K p hp,
    (∀ j, x j = y j + z j) ∧
    r = ((OperatorIdealFamily.schatten ℂ p hp).gauge
          (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal +
        ((OperatorIdealFamily.schatten ℂ p hp).gauge
          (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal}

/-- Definitional unfolding of `TauCeti.nckInfConv`. -/
theorem nckInfConv_def {p : ℝ} {hp : 1 ≤ p} (x : ι → SchattenEnd ℂ K p hp) :
    nckInfConv x = sInf {r : ℝ | ∃ y z : ι → SchattenEnd ℂ K p hp,
      (∀ j, x j = y j + z j) ∧
      r = ((OperatorIdealFamily.schatten ℂ p hp).gauge
            (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal +
          ((OperatorIdealFamily.schatten ℂ p hp).gauge
            (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal} := by
  rw [nckInfConv]

private lemma nckInfConv_set_nonempty {p : ℝ} {hp : 1 ≤ p} (x : ι → SchattenEnd ℂ K p hp) :
    {r : ℝ | ∃ y z : ι → SchattenEnd ℂ K p hp,
      (∀ j, x j = y j + z j) ∧
      r = ((OperatorIdealFamily.schatten ℂ p hp).gauge
            (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal +
          ((OperatorIdealFamily.schatten ℂ p hp).gauge
            (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal}.Nonempty :=
  ⟨_, x, 0, fun j ↦ (add_zero (x j)).symm, rfl⟩

private lemma nckInfConv_set_bddBelow {p : ℝ} {hp : 1 ≤ p} (x : ι → SchattenEnd ℂ K p hp) :
    BddBelow {r : ℝ | ∃ y z : ι → SchattenEnd ℂ K p hp,
      (∀ j, x j = y j + z j) ∧
      r = ((OperatorIdealFamily.schatten ℂ p hp).gauge
            (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal +
          ((OperatorIdealFamily.schatten ℂ p hp).gauge
            (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal} :=
  ⟨0, by rintro r ⟨_, _, _, rfl⟩; positivity⟩

/-- `nckInfConv x` is nonnegative. -/
theorem nckInfConv_nonneg {p : ℝ} {hp : 1 ≤ p} (x : ι → SchattenEnd ℂ K p hp) :
    0 ≤ nckInfConv x :=
  le_csInf (nckInfConv_set_nonempty x) (by rintro r ⟨_, _, _, rfl⟩; positivity)

/-- Upper bound `nckInfConv x ≤ ‖colSquare y‖_{S^p} + ‖rowSquare z‖_{S^p}` for any decomposition
`x = y + z`. -/
theorem nckInfConv_le_of_decomp {p : ℝ} {hp : 1 ≤ p} {x y z : ι → SchattenEnd ℂ K p hp}
    (hxyz : ∀ j, x j = y j + z j) :
    nckInfConv x ≤
      ((OperatorIdealFamily.schatten ℂ p hp).gauge
          (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal +
        ((OperatorIdealFamily.schatten ℂ p hp).gauge
          (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal :=
  csInf_le (nckInfConv_set_bddBelow x) ⟨y, z, hxyz, rfl⟩

/-- Approximate attainment of `nckInfConv x` up to any `ε > 0`. -/
theorem exists_decomp_lt_nckInfConv_add {p : ℝ} {hp : 1 ≤ p}
    (x : ι → SchattenEnd ℂ K p hp) {ε : ℝ} (hε : 0 < ε) :
    ∃ y z : ι → SchattenEnd ℂ K p hp,
      (∀ j, x j = y j + z j) ∧
      ((OperatorIdealFamily.schatten ℂ p hp).gauge
          (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal +
        ((OperatorIdealFamily.schatten ℂ p hp).gauge
          (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal <
        nckInfConv x + ε := by
  obtain ⟨r, ⟨y, z, hxyz, rfl⟩, hr⟩ :=
    exists_lt_of_csInf_lt (nckInfConv_set_nonempty x) (lt_add_of_pos_right (nckInfConv x) hε)
  exact ⟨y, z, hxyz, hr⟩

@[simp]
theorem nckInfConv_zero {p : ℝ} {hp : 1 ≤ p} :
    nckInfConv (0 : ι → SchattenEnd ℂ K p hp) = 0 := by
  refine le_antisymm ?_ (nckInfConv_nonneg 0)
  have h := nckInfConv_le_of_decomp (x := (0 : ι → SchattenEnd ℂ K p hp)) (y := 0) (z := 0)
    (fun _ ↦ (add_zero 0).symm)
  have hcol0 : colSquare (fun _ : ι ↦ (0 : K →L[ℂ] K)) = 0 := by rw [colSquare_def]; simp
  have hrow0 : rowSquare (fun _ : ι ↦ (0 : K →L[ℂ] K)) = 0 := by rw [rowSquare_def]; simp
  refine h.trans_eq ?_
  change ((OperatorIdealFamily.schatten ℂ p hp).gauge
        (colSquare fun _ : ι ↦ (0 : K →L[ℂ] K))).toReal +
      ((OperatorIdealFamily.schatten ℂ p hp).gauge
        (rowSquare fun _ : ι ↦ (0 : K →L[ℂ] K))).toReal = 0
  rw [hcol0, hrow0, (OperatorIdealFamily.schatten ℂ p hp).gauge_zero]; simp

/-- Block-column embedding `y ↦ (u ↦ (y_k u)_k)` into `SchattenSpace ℂ K (PiLp 2 ...) p hp`. -/
private def colBlockOpCLM (A : ι → K →L[ℂ] K) :
    K →L[ℂ] PiLp 2 (fun _ : Fin (Fintype.card ι) ↦ K) :=
  let σ := (Fintype.equivFin ι).symm
  LinearMap.mkContinuous
    { toFun u := WithLp.toLp 2 (fun k ↦ A (σ k) u)
      map_add' _ _ := by ext k; simp
      map_smul' _ _ := by ext k; simp }
    (Real.sqrt (∑ k : Fin (Fintype.card ι), ‖A (σ k)‖ ^ 2)) fun u ↦ by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)) two_ne_zero).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ ↦ by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((A (σ k)).le_opNorm u) 2

private lemma gauge_colSquare_eq_colBlockOpCLM (p : ℝ) (hp : 1 ≤ p) (A : ι → K →L[ℂ] K) :
    (OperatorIdealFamily.schatten ℂ p hp).gauge (colSquare A) =
      (OperatorIdealFamily.schatten ℂ p hp).gauge (colBlockOpCLM A) := by
  have hmod : colSquare A = (colBlockOpCLM A).modulus := by
    rw [ContinuousLinearMap.eq_modulus_iff]
    refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.1 (colSquare_nonneg A), ?_⟩
    rw [colSquare_comp_colSquare]
    ext u; refine ext_inner_left ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply,
      FunLike.coe_sum, Finset.sum_apply, inner_sum, ← Equiv.sum_comp (Fintype.equivFin ι).symm]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]; rfl
  rw [hmod, gauge_schatten_modulus]

private lemma colSquare_gauge_lt_top {p : ℝ} {hp : 1 ≤ p} (y : ι → SchattenEnd ℂ K p hp) :
    (OperatorIdealFamily.schatten ℂ p hp).gauge
      (colSquare fun j ↦ (y j).toContinuousLinearMap) < ∞ :=
  (gauge_schatten_colSquare_le_sum p hp _).trans_lt
    (ENNReal.sum_lt_top.2 fun j _ ↦ by
      simpa [OperatorIdealFamily.operatorGauge_apply] using (y j).gauge_lt_top)

private lemma rowSquare_gauge_lt_top {p : ℝ} {hp : 1 ≤ p} (z : ι → SchattenEnd ℂ K p hp) :
    (OperatorIdealFamily.schatten ℂ p hp).gauge
      (rowSquare fun j ↦ (z j).toContinuousLinearMap) < ∞ :=
  (gauge_schatten_rowSquare_le_sum p hp _).trans_lt
    (ENNReal.sum_lt_top.2 fun j _ ↦ by
      simpa [OperatorIdealFamily.operatorGauge_apply] using (z j).gauge_lt_top)

/-- Triangle inequality for `nckInfConv`. -/
theorem nckInfConv_add_le {p : ℝ} {hp : 1 ≤ p} (x₁ x₂ : ι → SchattenEnd ℂ K p hp) :
    nckInfConv (x₁ + x₂) ≤ nckInfConv x₁ + nckInfConv x₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y₁, z₁, hx₁, hbd₁⟩ := exists_decomp_lt_nckInfConv_add x₁ (half_pos hε)
  obtain ⟨y₂, z₂, hx₂, hbd₂⟩ := exists_decomp_lt_nckInfConv_add x₂ (half_pos hε)
  have hdecomp : ∀ j, (x₁ + x₂) j = (y₁ + y₂) j + (z₁ + z₂) j := fun j ↦ by
    simp only [Pi.add_apply, hx₁ j, hx₂ j]; abel
  have hcol : ((OperatorIdealFamily.schatten ℂ p hp).gauge
        (colSquare fun j ↦ ((y₁ + y₂) j).toContinuousLinearMap)).toReal ≤
      ((OperatorIdealFamily.schatten ℂ p hp).gauge
        (colSquare fun j ↦ (y₁ j).toContinuousLinearMap)).toReal +
      ((OperatorIdealFamily.schatten ℂ p hp).gauge
        (colSquare fun j ↦ (y₂ j).toContinuousLinearMap)).toReal := by
    have h1 := gauge_schatten_colSquare_add_le p hp
      (fun j ↦ (y₁ j).toContinuousLinearMap) (fun j ↦ (y₂ j).toContinuousLinearMap)
    rw [← ENNReal.toReal_add (colSquare_gauge_lt_top y₁).ne (colSquare_gauge_lt_top y₂).ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨(colSquare_gauge_lt_top y₁).ne, (colSquare_gauge_lt_top y₂).ne⟩) h1
  have hrow : ((OperatorIdealFamily.schatten ℂ p hp).gauge
        (rowSquare fun j ↦ ((z₁ + z₂) j).toContinuousLinearMap)).toReal ≤
      ((OperatorIdealFamily.schatten ℂ p hp).gauge
        (rowSquare fun j ↦ (z₁ j).toContinuousLinearMap)).toReal +
      ((OperatorIdealFamily.schatten ℂ p hp).gauge
        (rowSquare fun j ↦ (z₂ j).toContinuousLinearMap)).toReal := by
    have h1 := gauge_schatten_rowSquare_add_le p hp
      (fun j ↦ (z₁ j).toContinuousLinearMap) (fun j ↦ (z₂ j).toContinuousLinearMap)
    rw [← ENNReal.toReal_add (rowSquare_gauge_lt_top z₁).ne (rowSquare_gauge_lt_top z₂).ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨(rowSquare_gauge_lt_top z₁).ne, (rowSquare_gauge_lt_top z₂).ne⟩) h1
  linarith [nckInfConv_le_of_decomp hdecomp]

/-- Complex homogeneity `nckInfConv (c • x) = ‖c‖ * nckInfConv x`. -/
theorem nckInfConv_smul {p : ℝ} {hp : 1 ≤ p} (c : ℂ) (x : ι → SchattenEnd ℂ K p hp) :
    nckInfConv (c • x) = ‖c‖ * nckInfConv x := by
  by_cases hc : c = 0
  · subst hc; simp
  have hle : ∀ (a : ℂ) (v : ι → SchattenEnd ℂ K p hp), nckInfConv (a • v) ≤ ‖a‖ * nckInfConv v := by
    intro a v
    by_cases ha : a = 0
    · subst ha; simp
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, z, hv, hbd⟩ := exists_decomp_lt_nckInfConv_add v (div_pos hε (norm_pos_iff.2 ha))
    have hdecomp : ∀ j, (a • v) j = (a • y) j + (a • z) j := fun j ↦ by
      simp only [Pi.smul_apply, hv j, smul_add]
    have hcol_smul : ((OperatorIdealFamily.schatten ℂ p hp).gauge
          (colSquare fun j ↦ ((a • y) j).toContinuousLinearMap)).toReal =
        ‖a‖ * ((OperatorIdealFamily.schatten ℂ p hp).gauge
          (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal := by
      rw [gauge_colSquare_eq_colBlockOpCLM, gauge_colSquare_eq_colBlockOpCLM,
        show (colBlockOpCLM fun j ↦ ((a • y) j).toContinuousLinearMap) =
          a • colBlockOpCLM fun j ↦ (y j).toContinuousLinearMap by ext u k; rfl,
        ← OperatorIdealFamily.operatorGauge_apply,
        ((OperatorIdealFamily.schatten ℂ p hp).operatorGauge _ _).map_smul,
        OperatorIdealFamily.operatorGauge_apply, ENNReal.toReal_mul, toReal_eNorm]
    have hrow_smul : ((OperatorIdealFamily.schatten ℂ p hp).gauge
          (rowSquare fun j ↦ ((a • z) j).toContinuousLinearMap)).toReal =
        ‖a‖ * ((OperatorIdealFamily.schatten ℂ p hp).gauge
          (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal := by
      simp_rw [rowSquare_eq_colSquare_adjoint]
      rw [gauge_colSquare_eq_colBlockOpCLM, gauge_colSquare_eq_colBlockOpCLM,
        show (colBlockOpCLM fun j ↦ adjoint ((a • z) j).toContinuousLinearMap) =
          starRingEnd ℂ a • colBlockOpCLM fun j ↦ adjoint (z j).toContinuousLinearMap by
          ext u k
          change adjoint (a • (z ((Fintype.equivFin ι).symm k)).toContinuousLinearMap) u =
            starRingEnd ℂ a • adjoint (z ((Fintype.equivFin ι).symm k)).toContinuousLinearMap u
          rw [map_smulₛₗ, smul_apply],
        ← OperatorIdealFamily.operatorGauge_apply,
        ((OperatorIdealFamily.schatten ℂ p hp).operatorGauge _ _).map_smul,
        OperatorIdealFamily.operatorGauge_apply, ENNReal.toReal_mul, toReal_eNorm, RCLike.norm_conj]
    have h1 := nckInfConv_le_of_decomp hdecomp
    rw [hcol_smul, hrow_smul, ← mul_add] at h1
    have h2 : ‖a‖ * (((OperatorIdealFamily.schatten ℂ p hp).gauge
          (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal +
        ((OperatorIdealFamily.schatten ℂ p hp).gauge
          (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal) <
        ‖a‖ * (nckInfConv v + ε / ‖a‖) := mul_lt_mul_of_pos_left hbd (norm_pos_iff.2 ha)
    have h3 : ‖a‖ * (nckInfConv v + ε / ‖a‖) = ‖a‖ * nckInfConv v + ε := by
      rw [mul_add, mul_div_cancel₀ _ (norm_ne_zero_iff.2 ha)]
    linarith
  refine le_antisymm (hle c x) ?_
  have hinv := hle c⁻¹ (c • x)
  rw [inv_smul_smul₀ hc, norm_inv] at hinv
  exact (le_inv_mul_iff₀ (norm_pos_iff.2 hc)).1 hinv

/-- Coordinate slice injection into `PiLp 2 (fun _ : Fin (Fintype.card ι) ↦ K)`. -/
private def sliceIn (k : Fin (Fintype.card ι)) :
    K →L[ℂ] PiLp 2 (fun _ : Fin (Fintype.card ι) ↦ K) :=
  LinearMap.mkContinuous
    { toFun v := WithLp.toLp 2 (Pi.single (M := fun _ ↦ K) k v)
      map_add' _ _ := by ext j; by_cases h : j = k <;> simp [h]
      map_smul' _ _ := by ext j; by_cases h : j = k <;> simp [h] }
    1 fun v ↦ by
      rw [one_mul, PiLp.norm_eq_of_L2, Finset.sum_eq_single k]
      · simp [Real.sqrt_sq (norm_nonneg v)]
      · intro j _ hjk; change ‖Pi.single (M := fun _ ↦ K) k v j‖ ^ 2 = 0
        rw [Pi.single_eq_of_ne (M := fun _ ↦ K) hjk, norm_zero, zero_pow two_ne_zero]
      · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- **Forward trace-pairing inequality (`nckInfConv` vs `max(‖colSquare w‖, ‖rowSquare w‖)`).**
For `1 ≤ p, q` with `1 / p + 1 / q = 1`, every `x : ι → SchattenEnd ℂ K p hp` and
`w : ι → SchattenEnd ℂ K q hq` satisfy
`‖∑ j, tr((w j)† (x j))‖ ≤ max(‖colSquare w‖_{S^q}, ‖rowSquare w‖_{S^q}) * nckInfConv x`. -/
theorem norm_sum_operatorTrace_le_max_mul_nckInfConv {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 1 / p + 1 / q = 1) (w : ι → SchattenEnd ℂ K q hq) (x : ι → SchattenEnd ℂ K p hp) :
    ‖∑ j : ι, ((adjoint (w j).toContinuousLinearMap).comp
        (x j).toContinuousLinearMap).operatorTrace‖ ≤
      max ((OperatorIdealFamily.schatten ℂ q hq).gauge
            (colSquare fun j ↦ (w j).toContinuousLinearMap)).toReal
          ((OperatorIdealFamily.schatten ℂ q hq).gauge
            (rowSquare fun j ↦ (w j).toContinuousLinearMap)).toReal *
        nckInfConv x := by
  classical
  set Mw : ℝ := max ((OperatorIdealFamily.schatten ℂ q hq).gauge
        (colSquare fun j ↦ (w j).toContinuousLinearMap)).toReal
      ((OperatorIdealFamily.schatten ℂ q hq).gauge
        (rowSquare fun j ↦ (w j).toContinuousLinearMap)).toReal
  have hMw_nn : 0 ≤ Mw := le_max_of_le_left ENNReal.toReal_nonneg
  have hcol_pair (u : ι → SchattenEnd ℂ K q hq) (y : ι → SchattenEnd ℂ K p hp) :
      ‖∑ j : ι, ((adjoint (u j).toContinuousLinearMap).comp
          (y j).toContinuousLinearMap).operatorTrace‖ ≤
        ((OperatorIdealFamily.schatten ℂ q hq).gauge
          (colSquare fun j ↦ (u j).toContinuousLinearMap)).toReal *
        ((OperatorIdealFamily.schatten ℂ p hp).gauge
          (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal := by
    let σ := (Fintype.equivFin ι).symm
    let U_blk := colBlockOpCLM fun j ↦ (u j).toContinuousLinearMap
    let Y_blk := colBlockOpCLM fun j ↦ (y j).toContinuousLinearMap
    have hU_mem : IsSchatten q hq U_blk := by
      refine OperatorGauge.mem_finiteSubmodule.2 ?_
      rw [OperatorIdealFamily.operatorGauge_apply, ← gauge_colSquare_eq_colBlockOpCLM]
      exact colSquare_gauge_lt_top u
    have hY_mem : IsSchatten p hp Y_blk := by
      refine OperatorGauge.mem_finiteSubmodule.2 ?_
      rw [OperatorIdealFamily.operatorGauge_apply, ← gauge_colSquare_eq_colBlockOpCLM]
      exact colSquare_gauge_lt_top y
    have hop_eq : (adjoint U_blk).comp Y_blk =
        ∑ j : ι, (adjoint (u j).toContinuousLinearMap).comp (y j).toContinuousLinearMap := by
      ext v; refine ext_inner_left ℂ fun z ↦ ?_
      rw [comp_apply, adjoint_inner_right, PiLp.inner_apply, FunLike.coe_sum, Finset.sum_apply,
        inner_sum, ← Equiv.sum_comp σ]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [comp_apply, adjoint_inner_right]; rfl
    obtain ⟨_, hbd⟩ := norm_operatorTrace_adjoint_comp_rect_le hp hq hpq hU_mem hY_mem
    rw [← gauge_colSquare_eq_colBlockOpCLM, ← gauge_colSquare_eq_colBlockOpCLM] at hbd
    have htr_eq : ((adjoint U_blk).comp Y_blk).operatorTrace =
        ∑ j : ι, ((adjoint (u j).toContinuousLinearMap).comp
          (y j).toContinuousLinearMap).operatorTrace := by
      rw [hop_eq, ContinuousLinearMap.operatorTrace_finset_sum]
      intro j _
      exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
        (adjoint_comp_mem_traceClass_of_holder hp hq hpq
          (u j).mem_finiteSubmodule (y j).mem_finiteSubmodule)
        (exists_hilbertBasis ℂ K).choose_spec.choose
    rwa [← htr_eq]
  have hrow_pair (z : ι → SchattenEnd ℂ K p hp) :
      ‖∑ j : ι, ((adjoint (w j).toContinuousLinearMap).comp
          (z j).toContinuousLinearMap).operatorTrace‖ ≤
        ((OperatorIdealFamily.schatten ℂ q hq).gauge
          (rowSquare fun j ↦ (w j).toContinuousLinearMap)).toReal *
        ((OperatorIdealFamily.schatten ℂ p hp).gauge
          (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal := by
    have hconj_sum :
        ‖∑ j : ι, ((adjoint (w j).toContinuousLinearMap).comp
            (z j).toContinuousLinearMap).operatorTrace‖ =
        ‖∑ j : ι, ((adjoint (w j).adjoint.toContinuousLinearMap).comp
            (z j).adjoint.toContinuousLinearMap).operatorTrace‖ := by
      rw [← RCLike.norm_conj, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.star_def, ← ContinuousLinearMap.operatorTrace_adjoint, adjoint_comp,
        adjoint_adjoint, SchattenSpace.toContinuousLinearMap_adjoint,
        SchattenSpace.toContinuousLinearMap_adjoint, adjoint_adjoint]
      have hz_adj : IsSchatten p hp (adjoint (z j).toContinuousLinearMap) := by
        refine OperatorGauge.mem_finiteSubmodule.2 ?_
        rw [OperatorIdealFamily.operatorGauge_apply, gauge_schatten_adjoint]
        simpa [OperatorIdealFamily.operatorGauge_apply] using (z j).gauge_lt_top
      exact operatorTrace_comp_comm_of_holder (p := p) (q := q) hp hq hpq hz_adj
        (w j).mem_finiteSubmodule
    rw [hconj_sum]
    simpa [rowSquare_eq_colSquare_adjoint] using
      hcol_pair (fun j ↦ (w j).adjoint) (fun j ↦ (z j).adjoint)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y, z, hxyz, hbd⟩ :=
    exists_decomp_lt_nckInfConv_add x (div_pos hε (by positivity : 0 < Mw + 1))
  have hsplit_tr : (∑ j : ι, ((adjoint (w j).toContinuousLinearMap).comp
        (x j).toContinuousLinearMap).operatorTrace) =
      (∑ j : ι, ((adjoint (w j).toContinuousLinearMap).comp
        (y j).toContinuousLinearMap).operatorTrace) +
      (∑ j : ι, ((adjoint (w j).toContinuousLinearMap).comp
        (z j).toContinuousLinearMap).operatorTrace) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hxyz j, OperatorGauge.Carrier.toContinuousLinearMap_add, ContinuousLinearMap.comp_add]
    exact ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
      (adjoint_comp_mem_traceClass_of_holder hp hq hpq (w j).mem_finiteSubmodule
        (y j).mem_finiteSubmodule)
      (adjoint_comp_mem_traceClass_of_holder hp hq hpq (w j).mem_finiteSubmodule
        (z j).mem_finiteSubmodule)
  rw [hsplit_tr]
  have hc_le : ((OperatorIdealFamily.schatten ℂ q hq).gauge
      (colSquare fun j ↦ (w j).toContinuousLinearMap)).toReal ≤ Mw := le_max_left _ _
  have hr_le : ((OperatorIdealFamily.schatten ℂ q hq).gauge
      (rowSquare fun j ↦ (w j).toContinuousLinearMap)).toReal ≤ Mw := le_max_right _ _
  have hsum_le :
      ‖(∑ j : ι, ((adjoint (w j).toContinuousLinearMap).comp
          (y j).toContinuousLinearMap).operatorTrace) +
        (∑ j : ι, ((adjoint (w j).toContinuousLinearMap).comp
          (z j).toContinuousLinearMap).operatorTrace)‖ ≤
      Mw * (((OperatorIdealFamily.schatten ℂ p hp).gauge
          (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal +
        ((OperatorIdealFamily.schatten ℂ p hp).gauge
          (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal) := by
    calc ‖_ + _‖
        ≤ ‖∑ j : ι, ((adjoint (w j).toContinuousLinearMap).comp
            (y j).toContinuousLinearMap).operatorTrace‖ +
          ‖∑ j : ι, ((adjoint (w j).toContinuousLinearMap).comp
            (z j).toContinuousLinearMap).operatorTrace‖ := norm_add_le _ _
      _ ≤ Mw * ((OperatorIdealFamily.schatten ℂ p hp).gauge
            (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal +
          Mw * ((OperatorIdealFamily.schatten ℂ p hp).gauge
            (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal :=
          add_le_add
            ((hcol_pair w y).trans
              (mul_le_mul_of_nonneg_right hc_le ENNReal.toReal_nonneg))
            ((hrow_pair z).trans
              (mul_le_mul_of_nonneg_right hr_le ENNReal.toReal_nonneg))
      _ = _ := (mul_add _ _ _).symm
  have hMw_lt : Mw * (nckInfConv x + ε / (Mw + 1)) ≤ Mw * nckInfConv x + ε := by
    rw [mul_add]
    have h1 : Mw * (ε / (Mw + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < Mw + 1)]
      nlinarith
    linarith
  exact hsum_le.trans ((mul_le_mul_of_nonneg_left hbd.le hMw_nn).trans hMw_lt)

/-- **Exact Hahn–Banach / Riesz–Schatten norming witness for `nckInfConv` (`1 < p < ∞`).**
For `p.HolderConjugate q` and any `x : ι → SchattenEnd ℂ K p hpq.lt.le`, there exists
`w : ι → SchattenEnd ℂ K q hpq.symm.lt.le` satisfying
`max(‖colSquare w‖_{S^q}, ‖rowSquare w‖_{S^q}) ≤ 1` and
`∑ j, tr((w j)† (x j)) = (nckInfConv x : ℂ)`. -/
theorem exists_norming_of_nckInfConv {p q : ℝ} (hpq : p.HolderConjugate q)
    (x : ι → SchattenEnd ℂ K p hpq.lt.le) :
    ∃ w : ι → SchattenEnd ℂ K q hpq.symm.lt.le,
      max ((OperatorIdealFamily.schatten ℂ q hpq.symm.lt.le).gauge
            (colSquare fun j ↦ (w j).toContinuousLinearMap)).toReal
          ((OperatorIdealFamily.schatten ℂ q hpq.symm.lt.le).gauge
            (rowSquare fun j ↦ (w j).toContinuousLinearMap)).toReal ≤ 1 ∧
      ∑ j : ι, ((adjoint (w j).toContinuousLinearMap).comp
          (x j).toContinuousLinearMap).operatorTrace = (nckInfConv x : ℂ) := by
  classical
  have hp : 1 ≤ p := hpq.lt.le
  have hq : 1 ≤ q := hpq.symm.lt.le
  have hpq_inv : 1 / p + 1 / q = 1 := holderConjugate_inv_sum' hpq
  rcases eq_or_lt_of_le (nckInfConv_nonneg x) with h0 | hpos
  · refine ⟨0, ?_, ?_⟩
    · have hcol0 : colSquare (fun _ : ι ↦ (0 : K →L[ℂ] K)) = 0 := by rw [colSquare_def]; simp
      have hrow0 : rowSquare (fun _ : ι ↦ (0 : K →L[ℂ] K)) = 0 := by rw [rowSquare_def]; simp
      change max ((OperatorIdealFamily.schatten ℂ q hq).gauge
            (colSquare fun _ : ι ↦ (0 : K →L[ℂ] K))).toReal
          ((OperatorIdealFamily.schatten ℂ q hq).gauge
            (rowSquare fun _ : ι ↦ (0 : K →L[ℂ] K))).toReal ≤ 1
      rw [hcol0, hrow0, (OperatorIdealFamily.schatten ℂ q hq).gauge_zero]; norm_num
    · rw [← h0, Complex.ofReal_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by
        change ((adjoint (0 : K →L[ℂ] K)).comp (x j).toContinuousLinearMap).operatorTrace = 0
        simp
  have hx_ne : x ≠ 0 := fun h0 ↦ hpos.ne' (by rw [h0, nckInfConv_zero])
  let p_sem : Seminorm ℂ (ι → SchattenEnd ℂ K p hp) :=
    Seminorm.ofSMulLE nckInfConv nckInfConv_zero nckInfConv_add_le
      (fun c v ↦ (nckInfConv_smul c v).le)
  let S_sub : Submodule ℂ (ι → SchattenEnd ℂ K p hp) := Submodule.span ℂ {x}
  let coord : S_sub →ₗ[ℂ] ℂ := (LinearEquiv.toSpanNonzeroSingleton ℂ _ x hx_ne).symm.toLinearMap
  let f₀ : Module.Dual ℂ S_sub := (nckInfConv x : ℂ) • coord
  have hf₀_x : f₀ ⟨x, Submodule.subset_span (Set.mem_singleton x)⟩ = (nckInfConv x : ℂ) := by
    change (nckInfConv x : ℂ) * coord ⟨x, _⟩ = _
    have hc1 : coord ⟨x, Submodule.subset_span (Set.mem_singleton x)⟩ = 1 :=
      LinearEquiv.coord_self ℂ _ x hx_ne
    rw [hc1, mul_one]
  have hf₀_le (s : S_sub) : ‖f₀ s‖ ≤ p_sem s.1 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 s.2
    have hs_eq : s = c • (⟨x, Submodule.subset_span (Set.mem_singleton x)⟩ : S_sub) :=
      Subtype.ext hc.symm
    rw [hs_eq, map_smul, hf₀_x, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, Submodule.coe_smul, show p_sem (c • x) = nckInfConv (c • x)
        from rfl, nckInfConv_smul]
  obtain ⟨f, hfx_sub, hf_le⟩ := Module.Dual.exists_extension_of_le_seminorm S_sub f₀ hf₀_le
  have hfx : f x = (nckInfConv x : ℂ) := by
    simpa [hf₀_x] using hfx_sub ⟨x, Submodule.subset_span (Set.mem_singleton x)⟩
  let K_vec := PiLp 2 (fun _ : Fin (Fintype.card ι) ↦ K)
  let eqv := (Fintype.equivFin ι).symm
  let pr_k (k : Fin (Fintype.card ι)) : K_vec →L[ℂ] K :=
    LinearMap.mkContinuous
      { toFun u := u.ofLp k
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      1 fun u ↦ by rw [one_mul]; exact PiLp.norm_apply_le u k
  let colUnpack (Y : SchattenSpace ℂ K K_vec p hp) : ι → SchattenEnd ℂ K p hp := fun j ↦
    ⟨(pr_k (Fintype.equivFin ι j)).comp Y.toContinuousLinearMap, by
      rw [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply]
      refine ((OperatorIdealFamily.schatten ℂ p hp).gauge_comp_left_le _ _).trans_lt ?_
      exact ENNReal.mul_lt_top eNorm_lt_top
        (by simpa [OperatorIdealFamily.operatorGauge_apply] using Y.gauge_lt_top)⟩
  have hcolBlock_unpack (Y : SchattenSpace ℂ K K_vec p hp) :
      (colBlockOpCLM fun j ↦ (colUnpack Y j).toContinuousLinearMap) = Y.toContinuousLinearMap := by
    ext u k; change (pr_k (Fintype.equivFin ι (eqv k)) (Y.toContinuousLinearMap u)) = _
    have hk : Fintype.equivFin ι (eqv k) = k := (Fintype.equivFin ι).apply_symm_apply k
    rw [hk]; rfl
  let φ_col : StrongDual ℂ (SchattenSpace ℂ K K_vec p hp) :=
    LinearMap.mkContinuous
      { toFun Y := f (colUnpack Y)
        map_add' Y₁ Y₂ := by
          have h1 : colUnpack (Y₁ + Y₂) = colUnpack Y₁ + colUnpack Y₂ := by ext j u; rfl
          rw [h1, map_add]
        map_smul' c Y := by
          have h1 : colUnpack (c • Y) = c • colUnpack Y := by ext j u; rfl
          rw [h1, map_smul]; rfl }
      1 fun Y ↦ by
        rw [one_mul]
        refine (hf_le (colUnpack Y)).trans ?_
        have h1 := nckInfConv_le_of_decomp (x := colUnpack Y) (y := colUnpack Y) (z := 0)
          (fun j ↦ (add_zero _).symm)
        have hrow0 : rowSquare (fun _ : ι ↦ (0 : K →L[ℂ] K)) = 0 := by rw [rowSquare_def]; simp
        refine h1.trans_eq ?_
        change ((OperatorIdealFamily.schatten ℂ p hp).gauge
              (colSquare fun j ↦ (colUnpack Y j).toContinuousLinearMap)).toReal +
            ((OperatorIdealFamily.schatten ℂ p hp).gauge
              (rowSquare fun _ : ι ↦ (0 : K →L[ℂ] K))).toReal = ‖Y‖
        rw [hrow0, (OperatorIdealFamily.schatten ℂ p hp).gauge_zero, ENNReal.toReal_zero, add_zero,
          gauge_colSquare_eq_colBlockOpCLM, hcolBlock_unpack, SchattenSpace.norm_def]
  have hφ_col_norm : ‖φ_col‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  obtain ⟨W_col, hW_col_norm, hW_col_rep⟩ := exists_schatten_dual_representation hpq φ_col
  let w : ι → SchattenEnd ℂ K q hq := fun j ↦
    ⟨(pr_k (Fintype.equivFin ι j)).comp W_col.toContinuousLinearMap, by
      rw [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply]
      refine ((OperatorIdealFamily.schatten ℂ q hq).gauge_comp_left_le _ _).trans_lt ?_
      exact ENNReal.mul_lt_top eNorm_lt_top
        (by simpa [OperatorIdealFamily.operatorGauge_apply] using W_col.gauge_lt_top)⟩
  have hW_col_eq : (colBlockOpCLM fun j ↦ (w j).toContinuousLinearMap) =
      W_col.toContinuousLinearMap := by
    ext u k
    change pr_k (Fintype.equivFin ι (eqv k)) (W_col.toContinuousLinearMap u) = _
    have hk : Fintype.equivFin ι (eqv k) = k := (Fintype.equivFin ι).apply_symm_apply k
    rw [hk]; rfl
  have hw_col_le : ((OperatorIdealFamily.schatten ℂ q hq).gauge
      (colSquare fun j ↦ (w j).toContinuousLinearMap)).toReal ≤ 1 := by
    rw [gauge_colSquare_eq_colBlockOpCLM, hW_col_eq, ← SchattenSpace.norm_def]
    exact hW_col_norm.trans hφ_col_norm
  have hf_single (j : ι) (A : SchattenEnd ℂ K p hp) :
      f (Pi.single j A) = ((adjoint (w j).toContinuousLinearMap).comp
        A.toContinuousLinearMap).operatorTrace := by
    set k₀ := Fintype.equivFin ι j
    let Y_j : SchattenSpace ℂ K K_vec p hp :=
      ⟨(sliceIn (ι := ι) (K := K) k₀).comp A.toContinuousLinearMap, by
        rw [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply]
        refine ((OperatorIdealFamily.schatten ℂ p hp).gauge_comp_left_le _ _).trans_lt ?_
        exact ENNReal.mul_lt_top eNorm_lt_top
          (by simpa [OperatorIdealFamily.operatorGauge_apply] using A.gauge_lt_top)⟩
    have hunpack_Yj : colUnpack Y_j = Pi.single j A := by
      ext i u
      by_cases hij : i = j
      · subst hij
        rw [Pi.single_eq_same]
        change Pi.single (M := fun _ ↦ K) k₀ (A.toContinuousLinearMap u) k₀ = _
        simp
      · rw [Pi.single_eq_of_ne hij]
        have hkne : Fintype.equivFin ι i ≠ k₀ := fun h ↦ hij ((Fintype.equivFin ι).injective h)
        change Pi.single (M := fun _ ↦ K) k₀ (A.toContinuousLinearMap u) (Fintype.equivFin ι i) = 0
        exact Pi.single_eq_of_ne (M := fun _ ↦ K) hkne _
    have hrep := hW_col_rep Y_j
    change f (colUnpack Y_j) = _ at hrep
    rw [hunpack_Yj] at hrep
    rw [hrep]; congr 1
    ext u; refine ext_inner_left ℂ fun v ↦ ?_
    rw [comp_apply, comp_apply, adjoint_inner_right, comp_apply, adjoint_inner_right]
    change ⟪W_col.toContinuousLinearMap v,
        WithLp.toLp 2 (Pi.single (M := fun _ ↦ K) k₀ (A.toContinuousLinearMap u))⟫_ℂ =
      ⟪(W_col.toContinuousLinearMap v).ofLp k₀, A.toContinuousLinearMap u⟫_ℂ
    rw [PiLp.inner_apply, Finset.sum_eq_single k₀]
    · simp
    · intro k _ hkk₀; simp [Pi.single_eq_of_ne (M := fun _ ↦ K) hkk₀]
    · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim
  have hf_all (v : ι → SchattenEnd ℂ K p hp) :
      f v = ∑ j : ι, ((adjoint (w j).toContinuousLinearMap).comp
        (v j).toContinuousLinearMap).operatorTrace := by
    have hv_sum : v = ∑ j : ι, Pi.single j (v j) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hf_single j (v j)
  have hw_row_le : ((OperatorIdealFamily.schatten ℂ q hq).gauge
      (rowSquare fun j ↦ (w j).toContinuousLinearMap)).toReal ≤ 1 := by
    let W_row_clm : K →L[ℂ] K_vec :=
      colBlockOpCLM fun j ↦ adjoint (w j).toContinuousLinearMap
    have hW_row_mem : IsSchatten q hq W_row_clm := by
      refine OperatorGauge.mem_finiteSubmodule.2 ?_
      rw [OperatorIdealFamily.operatorGauge_apply,
        ← gauge_colSquare_eq_colBlockOpCLM, ← rowSquare_eq_colSquare_adjoint]
      exact rowSquare_gauge_lt_top w
    let W_row : SchattenSpace ℂ K K_vec q hq := ⟨W_row_clm, hW_row_mem⟩
    have hnorm_eq : ((OperatorIdealFamily.schatten ℂ q hq).gauge
        (rowSquare fun j ↦ (w j).toContinuousLinearMap)).toReal = ‖W_row‖ := by
      rw [rowSquare_eq_colSquare_adjoint, gauge_colSquare_eq_colBlockOpCLM, SchattenSpace.norm_def]
    rw [hnorm_eq]
    obtain ⟨ψ, hψ_norm, hψ_eval⟩ := exists_dual_vector'' ℂ W_row
    obtain ⟨Z, hZ_norm, hZ_rep⟩ := exists_schatten_dual_representation hpq.symm ψ
    have htr_Z : ((adjoint Z.toContinuousLinearMap).comp W_row_clm).operatorTrace =
        star (((adjoint W_row_clm).comp Z.toContinuousLinearMap).operatorTrace) := by
      rw [← ContinuousLinearMap.operatorTrace_adjoint, adjoint_comp, adjoint_adjoint]
    let z_Z : ι → SchattenEnd ℂ K p hp := fun j ↦ (colUnpack Z j).adjoint
    have hop_Wrow : (adjoint W_row_clm).comp Z.toContinuousLinearMap =
        ∑ j : ι, (w j).toContinuousLinearMap.comp (colUnpack Z j).toContinuousLinearMap := by
      ext u; refine ext_inner_left ℂ fun v ↦ ?_
      rw [comp_apply, adjoint_inner_right, PiLp.inner_apply, FunLike.coe_sum, Finset.sum_apply,
        inner_sum, ← Equiv.sum_comp eqv]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ⟪adjoint (w (eqv k)).toContinuousLinearMap v,
        (Z.toContinuousLinearMap u).ofLp k⟫_ℂ =
        ⟪v, (w (eqv k)).toContinuousLinearMap
          (pr_k (Fintype.equivFin ι (eqv k)) (Z.toContinuousLinearMap u))⟫_ℂ
      have hk : Fintype.equivFin ι (eqv k) = k := (Fintype.equivFin ι).apply_symm_apply k
      rw [hk, adjoint_inner_left]; rfl
    have htr_sum : ((adjoint W_row_clm).comp Z.toContinuousLinearMap).operatorTrace =
        star (f z_Z) := by
      rw [hop_Wrow, ContinuousLinearMap.operatorTrace_finset_sum]
      · rw [hf_all z_Z, Complex.star_def, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Complex.star_def, ← ContinuousLinearMap.operatorTrace_adjoint, adjoint_comp,
          SchattenSpace.toContinuousLinearMap_adjoint, adjoint_adjoint, adjoint_adjoint]
        exact operatorTrace_comp_comm_of_holder (p := q) (q := p) hq hp (by linarith)
          (w j).mem_finiteSubmodule (colUnpack Z j).mem_finiteSubmodule
      · intro j _
        have hw_adj_mem : IsSchatten q hq (adjoint (w j).toContinuousLinearMap) := by
          refine OperatorGauge.mem_finiteSubmodule.2 ?_
          rw [OperatorIdealFamily.operatorGauge_apply, gauge_schatten_adjoint]
          simpa [OperatorIdealFamily.operatorGauge_apply] using (w j).gauge_lt_top
        have htc := adjoint_comp_mem_traceClass_of_holder hp hq hpq_inv hw_adj_mem
          (colUnpack Z j).mem_finiteSubmodule
        rw [adjoint_adjoint] at htc
        exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass htc
          (exists_hilbertBasis ℂ K).choose_spec.choose
    have hfz_le : ‖f z_Z‖ ≤ ‖Z‖ := by
      refine (hf_le z_Z).trans ?_
      have h1 := nckInfConv_le_of_decomp (x := z_Z) (y := 0) (z := z_Z)
        (fun j ↦ (zero_add _).symm)
      have hcol0 : colSquare (fun _ : ι ↦ (0 : K →L[ℂ] K)) = 0 := by rw [colSquare_def]; simp
      refine h1.trans_eq ?_
      change ((OperatorIdealFamily.schatten ℂ p hp).gauge
            (colSquare fun _ : ι ↦ (0 : K →L[ℂ] K))).toReal +
          ((OperatorIdealFamily.schatten ℂ p hp).gauge
            (rowSquare fun j ↦ (z_Z j).toContinuousLinearMap)).toReal = ‖Z‖
      have hadj_z : (fun j ↦ adjoint (z_Z j).toContinuousLinearMap) =
          fun j ↦ (colUnpack Z j).toContinuousLinearMap := by
        ext j u; simp [z_Z]
      rw [hcol0, (OperatorIdealFamily.schatten ℂ p hp).gauge_zero, ENNReal.toReal_zero, zero_add,
        rowSquare_eq_colSquare_adjoint, hadj_z, gauge_colSquare_eq_colBlockOpCLM,
        hcolBlock_unpack, SchattenSpace.norm_def]
    have hnorm_W : ‖W_row‖ = ‖ψ W_row‖ := by
      rw [hψ_eval]
      change ‖W_row‖ = ‖(‖W_row‖ : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [hnorm_W, hZ_rep W_row, htr_Z, htr_sum, star_star]
    exact hfz_le.trans (hZ_norm.trans hψ_norm)
  exact ⟨w, max_le hw_col_le hw_row_le, (hf_all x).symm.trans hfx⟩

/-- **Isometric trace-pairing duality for `nckInfConv` (`1 < p < ∞`, `thm:gr-nck-general`):**
`nckInfConv x` equals the supremum of `‖∑ j, tr((w j)† (x j))‖` over all dual families
`w : ι → SchattenEnd ℂ K q` with `max(‖colSquare w‖_{S^q}, ‖rowSquare w‖_{S^q}) ≤ 1`. -/
theorem nckInfConv_eq_sSup_tracePairing {p q : ℝ} (hpq : p.HolderConjugate q)
    (x : ι → SchattenEnd ℂ K p hpq.lt.le) :
    nckInfConv x = sSup {r : ℝ | ∃ w : ι → SchattenEnd ℂ K q hpq.symm.lt.le,
      max ((OperatorIdealFamily.schatten ℂ q hpq.symm.lt.le).gauge
            (colSquare fun j ↦ (w j).toContinuousLinearMap)).toReal
          ((OperatorIdealFamily.schatten ℂ q hpq.symm.lt.le).gauge
            (rowSquare fun j ↦ (w j).toContinuousLinearMap)).toReal ≤ 1 ∧
      r = ‖∑ j : ι, ((adjoint (w j).toContinuousLinearMap).comp
            (x j).toContinuousLinearMap).operatorTrace‖} := by
  have hp : 1 ≤ p := hpq.lt.le
  have hq : 1 ≤ q := hpq.symm.lt.le
  have hpq_inv : 1 / p + 1 / q = 1 := holderConjugate_inv_sum' hpq
  obtain ⟨w₀, hw₀_le, hw₀_tr⟩ := exists_norming_of_nckInfConv hpq x
  have hmem₀ : nckInfConv x ∈ {r : ℝ | ∃ w : ι → SchattenEnd ℂ K q hq,
      max ((OperatorIdealFamily.schatten ℂ q hq).gauge
            (colSquare fun j ↦ (w j).toContinuousLinearMap)).toReal
          ((OperatorIdealFamily.schatten ℂ q hq).gauge
            (rowSquare fun j ↦ (w j).toContinuousLinearMap)).toReal ≤ 1 ∧
      r = ‖∑ j : ι, ((adjoint (w j).toContinuousLinearMap).comp
            (x j).toContinuousLinearMap).operatorTrace‖} := by
    refine ⟨w₀, hw₀_le, ?_⟩
    rw [hw₀_tr, Complex.norm_real, Real.norm_of_nonneg (nckInfConv_nonneg x)]
  have hub : ∀ r ∈ {r : ℝ | ∃ w : ι → SchattenEnd ℂ K q hq,
      max ((OperatorIdealFamily.schatten ℂ q hq).gauge
            (colSquare fun j ↦ (w j).toContinuousLinearMap)).toReal
          ((OperatorIdealFamily.schatten ℂ q hq).gauge
            (rowSquare fun j ↦ (w j).toContinuousLinearMap)).toReal ≤ 1 ∧
      r = ‖∑ j : ι, ((adjoint (w j).toContinuousLinearMap).comp
            (x j).toContinuousLinearMap).operatorTrace‖}, r ≤ nckInfConv x := by
    rintro r ⟨w, hw_le, rfl⟩
    exact (norm_sum_operatorTrace_le_max_mul_nckInfConv hp hq hpq_inv w x).trans
      (mul_le_of_le_one_left (nckInfConv_nonneg x) hw_le)
  exact le_antisymm (le_csSup ⟨nckInfConv x, hub⟩ hmem₀) (csSup_le ⟨nckInfConv x, hmem₀⟩ hub)

end InfimalConvolutionDuality

/-! ### Section 2: `1 < p ≤ 2` Dual-to-Primal NCK Bridge and Unconditional `p = 4 / 3` Bounds -/

section DualToPrimalNCK

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Dual-upper-to-primal-lower noncommutative Khintchine bridge (`1 < p ≤ 2`).**
Let `p.HolderConjugate q` (`1 < p ≤ 2`, `2 ≤ q < ∞`). If the dual exponent `q` satisfies the
Gaussian NCK upper bound `complexGaussianSecondMoment w ≤ B_q * max(‖colSquare w‖_{S^q},
‖rowSquare w‖_{S^q})`, then every finite family `x : ι → SchattenEnd ℂ K p hpq.lt.le` satisfies
`nckInfConv x ≤ B_q * complexGaussianSecondMoment x`. -/
theorem nckInfConv_le_mul_of_dual_upper {ι : Type*} [Fintype ι] {p q B_q : ℝ}
    (hpq : p.HolderConjugate q) (hB_q : 0 ≤ B_q)
    (hupper : ∀ w : ι → SchattenEnd ℂ K q hpq.symm.lt.le,
      complexGaussianSecondMoment w ≤
        B_q * max ((OperatorIdealFamily.schatten ℂ q hpq.symm.lt.le).gauge
                    (colSquare fun j ↦ (w j).toContinuousLinearMap)).toReal
                  ((OperatorIdealFamily.schatten ℂ q hpq.symm.lt.le).gauge
                    (rowSquare fun j ↦ (w j).toContinuousLinearMap)).toReal)
    (x : ι → SchattenEnd ℂ K p hpq.lt.le) :
    nckInfConv x ≤ B_q * complexGaussianSecondMoment x := by
  classical
  have hp : 1 ≤ p := hpq.lt.le
  have hq : 1 ≤ q := hpq.symm.lt.le
  have hpq_inv : 1 / p + 1 / q = 1 := holderConjugate_inv_sum' hpq
  set μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
  obtain ⟨w, hw_max, hw_tr⟩ := exists_norming_of_nckInfConv hpq x
  let Y : EuclideanSpace ℝ (ι × Fin 2) → SchattenEnd ℂ K q hq :=
    fun g ↦ ∑ i : ι, circGauss g i • w i
  let F : EuclideanSpace ℝ (ι × Fin 2) → SchattenEnd ℂ K p hp :=
    fun g ↦ ∑ j : ι, circGauss g j • x j
  have hY_mem : MemLp Y 2 μ := by
    dsimp only [Y]
    refine Finset.induction_on Finset.univ ?_ fun i₀ s hi₀ ih ↦ ?_
    · simpa only [Finset.sum_empty, ← Pi.zero_def] using
        (MemLp.zero : MemLp (0 : EuclideanSpace ℝ (ι × Fin 2) → SchattenEnd ℂ K q hq) 2 μ)
    · have h0 : MemLp (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ circGauss g i₀ • w i₀) 2 μ :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (w i₀)).comp_memLp'
          (memLp_circGauss i₀ 2 (by simp))
      have h1 := h0.add ih
      have h2 : (fun g ↦ ∑ i ∈ insert i₀ s, circGauss g i • w i) =
          (fun g ↦ circGauss g i₀ • w i₀) + fun g ↦ ∑ i ∈ s, circGauss g i • w i := by
        ext g; simp [Finset.sum_insert hi₀]
      rwa [h2]
  have hF_mem : MemLp F 2 μ := by
    dsimp only [F]
    refine Finset.induction_on Finset.univ ?_ fun j₀ s hj₀ ih ↦ ?_
    · simpa only [Finset.sum_empty, ← Pi.zero_def] using
        (MemLp.zero : MemLp (0 : EuclideanSpace ℝ (ι × Fin 2) → SchattenEnd ℂ K p hp) 2 μ)
    · have h0 : MemLp (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ circGauss g j₀ • x j₀) 2 μ :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (x j₀)).comp_memLp'
          (memLp_circGauss j₀ 2 (by simp))
      have h1 := h0.add ih
      have h2 : (fun g ↦ ∑ j ∈ insert j₀ s, circGauss g j • x j) =
          (fun g ↦ circGauss g j₀ • x j₀) + fun g ↦ ∑ j ∈ s, circGauss g j • x j := by
        ext g; simp [Finset.sum_insert hj₀]
      rwa [h2]
  have hpair_eq : ∫ g, ((adjoint (Y g).toContinuousLinearMap).comp
      (F g).toContinuousLinearMap).operatorTrace ∂μ = (nckInfConv x : ℂ) := by
    have htc_ij (i j : ι) :
        (adjoint (w i).toContinuousLinearMap).comp (x j).toContinuousLinearMap ∈
          ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule :=
      adjoint_comp_mem_traceClass_of_holder hp hq hpq_inv (w i).mem_finiteSubmodule
        (x j).mem_finiteSubmodule
    have hpt (g : EuclideanSpace ℝ (ι × Fin 2)) :
        ((adjoint (Y g).toContinuousLinearMap).comp (F g).toContinuousLinearMap).operatorTrace =
          ∑ i : ι, ∑ j : ι, (conj (circGauss g i) * circGauss g j) *
            ((adjoint (w i).toContinuousLinearMap).comp
              (x j).toContinuousLinearMap).operatorTrace := by
      have hY_clm : (Y g).toContinuousLinearMap =
          ∑ i : ι, circGauss g i • (w i).toContinuousLinearMap := by
        rw [toCLM_sum_schattenEnd]
        exact Finset.sum_congr rfl fun i _ ↦ OperatorGauge.Carrier.toContinuousLinearMap_smul _ _
      have hF_clm : (F g).toContinuousLinearMap =
          ∑ j : ι, circGauss g j • (x j).toContinuousLinearMap := by
        rw [toCLM_sum_schattenEnd]
        exact Finset.sum_congr rfl fun j _ ↦ OperatorGauge.Carrier.toContinuousLinearMap_smul _ _
      have hexp_op : (adjoint (Y g).toContinuousLinearMap).comp (F g).toContinuousLinearMap =
          ∑ i : ι, ∑ j : ι, (conj (circGauss g i) * circGauss g j) •
            ((adjoint (w i).toContinuousLinearMap).comp (x j).toContinuousLinearMap) := by
        rw [hY_clm, hF_clm, map_sum]; ext v
        simp only [comp_apply, sum_apply, smul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smulₛₗ, smul_apply, smul_smul, mul_comm]
      rw [hexp_op, ContinuousLinearMap.operatorTrace_finset_sum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ContinuousLinearMap.operatorTrace_finset_sum]
        · exact Finset.sum_congr rfl fun j _ ↦ ContinuousLinearMap.operatorTrace_smul _ _
        · intro j _
          exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
            (Submodule.smul_mem _ _ (htc_ij i j))
            (exists_hilbertBasis ℂ K).choose_spec.choose
      · intro i _
        exact ContinuousLinearMap.HasSummableDiagonalTrace.finset_sum fun j _ ↦
          ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
            (Submodule.smul_mem _ _ (htc_ij i j))
            (exists_hilbertBasis ℂ K).choose_spec.choose
    have hint_ij (i j : ι) : Integrable (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦
        (conj (circGauss g i) * circGauss g j) *
          ((adjoint (w i).toContinuousLinearMap).comp
            (x j).toContinuousLinearMap).operatorTrace) μ := by
      have hmc : MemLp (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ conj (circGauss g i)) 2 μ :=
        Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_circGauss i 2 (by simp))
      exact (hmc.integrable_mul (memLp_circGauss j 2 (by simp))).mul_const _
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    rw [← hw_tr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    rw [Finset.sum_eq_single i]
    · rw [integral_mul_const, integral_conj_circGauss_mul, ite_eq_left rfl, one_mul]
    · intro j _ hji
      rw [integral_mul_const, integral_conj_circGauss_mul, ite_eq_right hji.symm, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hcs := norm_integral_operatorTrace_le_L2 hp hq hpq_inv hY_mem hF_mem
  rw [hpair_eq, Complex.norm_real, Real.norm_of_nonneg (nckInfConv_nonneg x)] at hcs
  have hmom_eq {r : ℝ} {hr : 1 ≤ r} (v : ι → SchattenEnd ℂ K r hr) :
      (∫ g : EuclideanSpace ℝ (ι × Fin 2), ‖∑ i : ι, circGauss g i • v i‖ ^ 2 ∂μ).sqrt =
        complexGaussianSecondMoment v := by
    have hsq := complexGaussianSecondMoment_sq v
    simp_rw [← circGauss_def] at hsq
    rw [← hsq, Real.sqrt_sq (complexGaussianSecondMoment_nonneg v)]
  rw [hmom_eq w, hmom_eq x] at hcs
  have hw_mom : complexGaussianSecondMoment w ≤ B_q :=
    (hupper w).trans (mul_le_of_le_one_right hB_q hw_max)
  exact hcs.trans (mul_le_mul_of_nonneg_right hw_mom (complexGaussianSecondMoment_nonneg x))

/-- Approximate decomposition corollary of `TauCeti.nckInfConv_le_mul_of_dual_upper` matching the
hypothesis signature of `TauCeti.hilbertOutputFactorization_of_nck_le_two`. -/
theorem exists_decomp_of_dual_upper {ι : Type*} [Fintype ι] {p q B_q : ℝ}
    (hpq : p.HolderConjugate q) (hB_q : 0 ≤ B_q)
    (hupper : ∀ w : ι → SchattenEnd ℂ K q hpq.symm.lt.le,
      complexGaussianSecondMoment w ≤
        B_q * max ((OperatorIdealFamily.schatten ℂ q hpq.symm.lt.le).gauge
                    (colSquare fun j ↦ (w j).toContinuousLinearMap)).toReal
                  ((OperatorIdealFamily.schatten ℂ q hpq.symm.lt.le).gauge
                    (rowSquare fun j ↦ (w j).toContinuousLinearMap)).toReal)
    (x : ι → SchattenEnd ℂ K p hpq.lt.le) {ε : ℝ} (hε : 0 < ε) :
    ∃ y z : ι → SchattenEnd ℂ K p hpq.lt.le,
      (∀ j, x j = y j + z j) ∧
      ((OperatorIdealFamily.schatten ℂ p hpq.lt.le).gauge
          (colSquare fun j ↦ (y j).toContinuousLinearMap)).toReal +
        ((OperatorIdealFamily.schatten ℂ p hpq.lt.le).gauge
          (rowSquare fun j ↦ (z j).toContinuousLinearMap)).toReal ≤
        B_q * complexGaussianSecondMoment x + ε := by
  obtain ⟨y, z, hxyz, hlt⟩ := exists_decomp_lt_nckInfConv_add x hε
  refine ⟨y, z, hxyz, hlt.le.trans ?_⟩
  linarith [nckInfConv_le_mul_of_dual_upper hpq hB_q hupper x]

private lemma holderConjugate_four_thirds_four : ((4 : ℝ) / 3).HolderConjugate 4 := by
  rw [Real.holderConjugate_iff]
  exact ⟨by norm_num, by norm_num⟩

/-- **Unconditional noncommutative Khintchine lower bound at `p = 4 / 3` (`thm:gr-nck-general`):**
for every finite family `x : ι → SchattenEnd ℂ K (4 / 3)`,
`nckInfConv x ≤ (2 : ℝ) ^ (1 / (4 : ℝ)) * complexGaussianSecondMoment x`. -/
theorem nck_four_thirds_lower {ι : Type*} [Fintype ι]
    (x : ι → SchattenEnd ℂ K (4 / 3) (by norm_num)) :
    nckInfConv x ≤ (2 : ℝ) ^ (1 / (4 : ℝ)) * complexGaussianSecondMoment x :=
  nckInfConv_le_mul_of_dual_upper holderConjugate_four_thirds_four (by positivity)
    (fun w ↦ (nck_quartic_bounds w).2) x

/-- **Unconditional Hilbert-output factorization at `a = 4 / 3` (`prop:gr-hilbert-factorization`):**
for any complex Hilbert spaces `H, K`, measure space `(M, ν)`, `2 ≤ q ≤ ∞`, and bounded linear
operator `T : H →L[ℂ] Lp ℂ q ν`, there exists a bounded linear extension
`Φ : GammaRadonifying H (SchattenEnd ℂ K (4 / 3)) →L[ℂ] Lp (SchattenEnd ℂ K (4 / 3)) q ν`
of norm at most `2 ^ (1 / 4) * ‖T‖` acting on rank-one operators by
`rankOne h x ↦ (m ↦ star ((T h) m) • x)`. -/
theorem hilbertOutputFactorization_four_thirds
    {H M : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace M] {ν : Measure M} {q : ℝ≥0∞} (hq : 2 ≤ q) [Fact (1 ≤ q)]
    (T : H →L[ℂ] Lp ℂ q ν) :
    ∃ Φ : GammaRadonifying H (SchattenEnd ℂ K (4 / 3) (by norm_num)) →L[ℂ]
        Lp (SchattenEnd ℂ K (4 / 3) (by norm_num)) q ν,
      (∀ h x, (Φ (GammaRadonifying.rankOne h x) : M → SchattenEnd ℂ K (4 / 3) (by norm_num)) =ᵐ[ν]
        fun m ↦ star ((T h) m) • x) ∧
      ‖Φ‖ ≤ (2 : ℝ) ^ (1 / (4 : ℝ)) * ‖T‖ :=
  hilbertOutputFactorization_of_nck_le_two (a := 4 / 3) (by norm_num) (by norm_num) hq T
    (by positivity) fun _ x _ hε ↦
      exists_decomp_of_dual_upper holderConjugate_four_thirds_four (by positivity)
        (fun w ↦ (nck_quartic_bounds w).2) x hε

end DualToPrimalNCK

end TauCeti
