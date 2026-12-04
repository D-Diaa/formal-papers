/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.MatrixOUIBP
public import PaperLib.Probability.RandomMatrixUniversality.BGG.WeylDensity

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-!
# Symmetrized Matrix OU Density, Spatial and Temporal Derivatives

This module averages the matrix Ornstein-Uhlenbeck density `ouMatrixDensity N t μ₀` over the
orthogonal group `O(N) := Matrix.unitaryGroup (Fin N) ℝ` with respect to normalized Haar measure
`TauCeti.haarProb`, producing the `O(N)`-invariant density `symmOUDensity N t μ₀`.

## Main definitions and results
- `frobSqLin`: dual Frobenius squared norm of a linear functional `SymCoord N →L[ℝ] ℝ`.
- `symmOUDensity`: Haar-averaged matrix OU density `p̃_t(c) = ∫_O(N) p_t(U c Uᵀ) dU`.
- `symmOUDensity_comp_adSymCLM`: exact `O(N)`-invariance `p̃_t(V c Vᵀ) = p̃_t(c)`.
- `symmOUDensity_le`, `symmOUDensity_ge`, `symmOUDensity_pos`, `abs_log_symmOUDensity_le`:
  global `O(N)`-invariant upper, lower, and logarithmic growth bounds.
- `integral_symmOUDensity_eq_one`, `integral_symmOUDensity_mul_log_le_matrix`,
  `integral_symmOUDensity_mul_log_le`: probability normalization and Jensen KL contraction.
- `hasFDerivAt_symmOUDensity`, `contDiff_symmOUDensity`, `fderiv_symmOUDensity_apply`:
  differentiation under the Haar integral.
- `frobSqGrad_symmOUDensity_div_le`, `frobSqGrad_log_symmOUDensity_le`:
  Cauchy-Schwarz convexity giving linear-in-`‖c‖_F^2` bound on `frobSqGrad (log p̃_t)`.
- `symmOUDensityDerivT`, `hasDerivAt_symmOUDensity_t`, `abs_symmOUDensityDerivT_le`:
  exact time derivative of `symmOUDensity` and `O(N)`-invariant growth bound.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

/-! ## Section 1: Dual Frobenius Functional Norm and Continuous Orthogonal Action -/

theorem symFrobSq_le_sq_norm {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    symFrobSq c ≤ ((N : ℝ) * ‖c‖) ^ 2 := by
  rw [symFrobSq_def]
  have hd : ∑ i : Fin N, (c.1 i) ^ 2 ≤ (N : ℝ) * ‖c‖ ^ 2 := by
    calc ∑ i : Fin N, (c.1 i) ^ 2
        ≤ ∑ _i : Fin N, ‖c‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : |c.1 i| ≤ ‖c‖ := (norm_le_pi_norm c.1 i).trans (le_max_left _ _)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (N : ℝ) * ‖c‖ ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ho : ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2 ≤
      (Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) * ‖c‖ ^ 2 := by
    calc ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2
        ≤ ∑ _p : {ij : Fin N × Fin N // ij.1 < ij.2}, ‖c‖ ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ by
            have hp : |c.2 p| ≤ ‖c‖ := (norm_le_pi_norm c.2 p).trans (le_max_right _ _)
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
      _ = (Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) * ‖c‖ ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (∑ i : Fin N, (c.1 i) ^ 2) +
        2 * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (c.2 p) ^ 2
      ≤ (N : ℝ) * ‖c‖ ^ 2 +
          2 * ((Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) * ‖c‖ ^ 2) :=
        add_le_add hd (mul_le_mul_of_nonneg_left ho zero_le_two)
    _ = ((N : ℝ) +
          2 * (Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ)) * ‖c‖ ^ 2 := by
        ring
    _ = ((N : ℝ) * ‖c‖) ^ 2 := by rw [card_strictUpper_cast]; ring

/-- Dual Frobenius squared norm of a continuous linear functional `L : SymCoord N →L[ℝ] ℝ`. -/
def frobSqLin {N : ℕ}
    (L : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →L[ℝ] ℝ) : ℝ :=
  (∑ i : Fin N, (L (Pi.single i 1, 0)) ^ 2) +
    (1 / 2 : ℝ) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (L (0, Pi.single p 1)) ^ 2

/-- Definitional expansion of `ProbabilityTheory.frobSqLin`. -/
theorem frobSqLin_def {N : ℕ}
    (L : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →L[ℝ] ℝ) :
    frobSqLin L =
      (∑ i : Fin N, (L (Pi.single i 1, 0)) ^ 2) +
        (1 / 2 : ℝ) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          (L (0, Pi.single p 1)) ^ 2 := (rfl)

@[simp]
theorem frobSqLin_zero {N : ℕ} :
    frobSqLin
      (0 : ((Fin N → ℝ) ×
        ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →L[ℝ] ℝ) = 0 := by
  simp [frobSqLin_def]

@[simp]
theorem frobSqLin_fderiv {N : ℕ}
    (f : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    frobSqLin (fderiv ℝ f c) = frobSqGrad f c := by
  rw [frobSqLin_def, frobSqGrad_eq_sum]

theorem frobSqLin_nonneg {N : ℕ}
    (L : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →L[ℝ] ℝ) :
    0 ≤ frobSqLin L := by
  rw [frobSqLin_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem frobSqLin_smul {N : ℕ} (r : ℝ)
    (L : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →L[ℝ] ℝ) :
    frobSqLin (r • L) = r ^ 2 * frobSqLin L := by
  rw [frobSqLin_def, frobSqLin_def]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma symCoord_decomp {N : ℕ}
    (v : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    v = (∑ i : Fin N, v.1 i • ((Pi.single i (1 : ℝ) : Fin N → ℝ),
          (0 : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ))) +
      (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, v.2 p •
        ((0 : Fin N → ℝ),
          (Pi.single p (1 : ℝ) : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ))) := by
  ext j
  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- Operator norm bound `‖L‖ ≤ N * √(frobSqLin L)` via Cauchy-Schwarz. -/
theorem opNorm_le_frobSqLin {N : ℕ}
    (L : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →L[ℝ] ℝ) :
    ‖L‖ ≤ (N : ℝ) * Real.sqrt (frobSqLin L) := by
  refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun v ↦ ?_
  have hLv : L v = (∑ i : Fin N, v.1 i * L (Pi.single i 1, 0)) +
      (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, v.2 p * L (0, Pi.single p 1)) := by
    conv_lhs => rw [symCoord_decomp v]
    rw [map_add, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
  let a : Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ :=
    Sum.elim (fun i ↦ v.1 i) (fun p ↦ Real.sqrt 2 * v.2 p)
  let b : Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ :=
    Sum.elim (fun i ↦ L (Pi.single i 1, 0))
      (fun p ↦ (Real.sqrt 2)⁻¹ * L (0, Pi.single p 1))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hab : ∑ s, a s * b s = L v := by
    rw [Fintype.sum_sum_type, hLv]
    simp only [a, b, Sum.elim_inl, Sum.elim_inr]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hsq]
  have haa : ∑ s, (a s) ^ 2 = symFrobSq v := by
    rw [Fintype.sum_sum_type, symFrobSq_def]
    simp only [a, Sum.elim_inl, Sum.elim_inr]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hbb : ∑ s, (b s) ^ 2 = frobSqLin L := by
    rw [Fintype.sum_sum_type, frobSqLin_def]
    simp only [b, Sum.elim_inl, Sum.elim_inr]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), one_div]
  rw [hab, haa, hbb] at hcs
  have hsq : (L v) ^ 2 ≤ ((N : ℝ) * Real.sqrt (frobSqLin L) * ‖v‖) ^ 2 := by
    calc (L v) ^ 2 ≤ symFrobSq v * frobSqLin L := hcs
      _ ≤ ((N : ℝ) * ‖v‖) ^ 2 * frobSqLin L :=
          mul_le_mul_of_nonneg_right (symFrobSq_le_sq_norm v) (frobSqLin_nonneg L)
      _ = ((N : ℝ) * Real.sqrt (frobSqLin L) * ‖v‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (frobSqLin_nonneg L)]; ring
  rw [Real.norm_eq_abs]
  exact abs_le_of_sq_le_sq hsq (by positivity)

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have h2 : Continuous (fun x : X ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x : X ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]; exact h1.add h2

/-- Continuity of the single-vector orthogonal conjugation map `U ↦ adSymCLM U c`. -/
theorem continuous_adSymCLM_apply {N : ℕ}
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦ adSymCLM U c) := by
  have hU : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦ U.1) := continuous_subtype_val
  have hmat : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦
      U.1 * realSymOfCoord c * U.1ᵀ) :=
    (hU.matrix_mul continuous_const).matrix_mul hU.matrix_transpose
  have heq : (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦ adSymCLM U c) =
      fun U ↦ (fun i ↦ (U.1 * realSymOfCoord c * U.1ᵀ) i i,
        fun p ↦ (U.1 * realSymOfCoord c * U.1ᵀ) p.1.1 p.1.2) :=
    funext fun U ↦ by rw [adSymCLM_def, symCoordOfReal_def]
  rw [heq]
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun i ↦ ?_
    exact (continuous_apply_apply i i).comp hmat
  · refine continuous_pi fun p ↦ ?_
    exact (continuous_apply_apply p.1.1 p.1.2).comp hmat

/-- Continuity of `adSymCLM : O(N) → (SymCoord N →L[ℝ] SymCoord N)` in the operator norm. -/
theorem continuous_adSymCLM (N : ℕ) :
    Continuous (adSymCLM : Matrix.unitaryGroup (Fin N) ℝ →
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →L[ℝ]
        ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ))) := by
  rw [continuous_iff_continuousAt]
  intro U₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let ed : Fin N → (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
    fun i ↦ (Pi.single i 1, 0)
  let eo : {ij : Fin N × Fin N // ij.1 < ij.2} →
      (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
    fun p ↦ (0, Pi.single p 1)
  let g : Matrix.unitaryGroup (Fin N) ℝ → ℝ := fun U ↦
    (∑ i : Fin N, ‖adSymCLM U (ed i) - adSymCLM U₀ (ed i)‖) +
      (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        ‖adSymCLM U (eo p) - adSymCLM U₀ (eo p)‖)
  have hg_cont : Continuous g := by
    refine (continuous_finset_sum_real _ fun i _ ↦ ?_).add
      (continuous_finset_sum_real _ fun p _ ↦ ?_)
    · exact ((continuous_adSymCLM_apply (ed i)).sub continuous_const).norm
    · exact ((continuous_adSymCLM_apply (eo p)).sub continuous_const).norm
  have hg0 : g U₀ = 0 := by simp [g]
  have hev : ∀ᶠ U in 𝓝 U₀, dist (g U) (g U₀) < ε :=
    (Metric.tendsto_nhds.mp hg_cont.continuousAt) ε hε
  filter_upwards [hev] with U hU
  have hle : ‖adSymCLM U - adSymCLM U₀‖ ≤ g U := by
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) fun v ↦ ?_
    have hv_eq : (adSymCLM U - adSymCLM U₀) v =
        (∑ i : Fin N, v.1 i • (adSymCLM U (ed i) - adSymCLM U₀ (ed i))) +
          (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
            v.2 p • (adSymCLM U (eo p) - adSymCLM U₀ (eo p))) := by
      conv_lhs => rw [symCoord_decomp v]
      rw [map_add, map_sum, map_sum]
      simp only [map_smul, FunLike.coe_sub, Pi.sub_apply, ed, eo]
    rw [hv_eq]
    calc ‖_ + _‖ ≤ ‖∑ i : Fin N, v.1 i • (adSymCLM U (ed i) - adSymCLM U₀ (ed i))‖ +
            ‖∑ p, v.2 p • (adSymCLM U (eo p) - adSymCLM U₀ (eo p))‖ := norm_add_le _ _
      _ ≤ (∑ i : Fin N, ‖v.1 i • (adSymCLM U (ed i) - adSymCLM U₀ (ed i))‖) +
            (∑ p, ‖v.2 p • (adSymCLM U (eo p) - adSymCLM U₀ (eo p))‖) :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ (∑ i : Fin N, ‖v‖ * ‖adSymCLM U (ed i) - adSymCLM U₀ (ed i)‖) +
            (∑ p, ‖v‖ * ‖adSymCLM U (eo p) - adSymCLM U₀ (eo p)‖) := by
          refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_)
            (Finset.sum_le_sum fun p _ ↦ ?_)
          · rw [norm_smul]
            exact mul_le_mul_of_nonneg_right
              ((norm_le_pi_norm v.1 i).trans (le_max_left _ _)) (norm_nonneg _)
          · rw [norm_smul]
            exact mul_le_mul_of_nonneg_right
              ((norm_le_pi_norm v.2 p).trans (le_max_right _ _)) (norm_nonneg _)
      _ = g U * ‖v‖ := by simp only [← Finset.mul_sum, g]; ring
  rw [dist_eq_norm]
  rw [hg0, Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))] at hU
  exact lt_of_le_of_lt hle hU

/-- Joint continuity of `(U, c) ↦ adSymCLM U c`. -/
theorem continuous_adSymCLM_uncurry (N : ℕ) :
    Continuous (fun p : Matrix.unitaryGroup (Fin N) ℝ ×
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ↦ adSymCLM p.1 p.2) :=
  ((continuous_adSymCLM N).comp continuous_fst).clm_apply continuous_snd

/-! ## Section 2: Generalized Cauchy-Schwarz Convexity of Fisher Information -/

private lemma scalar_sq_integral_div_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {a b : α → ℝ} (ha_pos : ∀ ω, 0 < a ω) (ha_int : Integrable a μ)
    (hb_int : Integrable b μ) (hfrac_int : Integrable (fun ω ↦ (b ω) ^ 2 / a ω) μ) :
    (∫ ω, b ω ∂μ) ^ 2 / (∫ ω, a ω ∂μ) ≤ ∫ ω, (b ω) ^ 2 / a ω ∂μ := by
  have ha_sum_pos : 0 < ∫ ω, a ω ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (ha_pos ω).le) ha_int]
    have hsup : Function.support a = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ (ha_pos ω).ne'
    rw [hsup, measure_univ]; exact zero_lt_one
  set A := ∫ ω, a ω ∂μ
  set B := ∫ ω, b ω ∂μ
  set k := B / A
  have hnonneg : 0 ≤ ∫ ω, ((b ω) ^ 2 / a ω - 2 * k * b ω + k ^ 2 * a ω) ∂μ := by
    refine integral_nonneg fun ω ↦ ?_
    have ha := ha_pos ω
    have hsq : 0 ≤ (b ω - k * a ω) ^ 2 / a ω := div_nonneg (sq_nonneg _) ha.le
    calc (0 : ℝ) ≤ (b ω - k * a ω) ^ 2 / a ω := hsq
      _ = (b ω) ^ 2 / a ω - 2 * k * b ω + k ^ 2 * a ω := by field_simp [ha.ne']; ring
  have hint_sub : Integrable (fun ω ↦ (b ω) ^ 2 / a ω - 2 * k * b ω) μ :=
    hfrac_int.sub (hb_int.const_mul (2 * k))
  have hcalc : ∫ ω, ((b ω) ^ 2 / a ω - 2 * k * b ω + k ^ 2 * a ω) ∂μ =
      (∫ ω, (b ω) ^ 2 / a ω ∂μ) - B ^ 2 / A := by
    rw [integral_add hint_sub (ha_int.const_mul (k ^ 2)),
      integral_sub hfrac_int (hb_int.const_mul (2 * k)),
      integral_const_mul, integral_const_mul]
    dsimp only [A, B, k]
    field_simp [ha_sum_pos.ne']
    ring
  linarith

/-- Generalized Cauchy-Schwarz convexity of `frobSqLin L / a`: for any probability measure `μ`,
positive integrable `a : α → ℝ`, and integrable `L : α → (SymCoord N →L[ℝ] ℝ)`,
`frobSqLin (∫ L dμ) / (∫ a dμ) ≤ ∫ (frobSqLin (L ω) / a ω) dμ`. -/
theorem frobSqLin_integral_div_le {α : Type*} [MeasurableSpace α] {N : ℕ}
    {μ : Measure α} [IsProbabilityMeasure μ]
    {a : α → ℝ}
    {L : α → ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →L[ℝ] ℝ}
    (ha_pos : ∀ ω, 0 < a ω) (ha_int : Integrable a μ)
    (hL_int : Integrable L μ)
    (hfrac_int : Integrable (fun ω ↦ frobSqLin (L ω) / a ω) μ) :
    frobSqLin (∫ ω, L ω ∂μ) / (∫ ω, a ω ∂μ) ≤
      ∫ ω, frobSqLin (L ω) / a ω ∂μ := by
  have ha_inv : AEStronglyMeasurable (fun ω ↦ (a ω)⁻¹) μ :=
    measurable_inv.comp_aemeasurable ha_int.aemeasurable |>.aestronglyMeasurable
  have hdiag_int : ∀ i : Fin N, Integrable
      (fun ω ↦ (L ω (Pi.single i 1, 0)) ^ 2 / a ω) μ := fun i ↦ by
    let v : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) := (Pi.single i 1, 0)
    have hm1 : AEStronglyMeasurable (fun ω ↦ L ω v) μ :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable
        hL_int.aestronglyMeasurable
    have hdiv_m : AEStronglyMeasurable (fun ω ↦ (L ω v) ^ 2 / a ω) μ := by
      have hm2 : AEStronglyMeasurable (fun ω ↦ L ω v * L ω v * (a ω)⁻¹) μ :=
        (hm1.mul hm1).mul ha_inv
      exact hm2.congr (ae_of_all _ fun ω ↦ by dsimp only; rw [sq, div_eq_mul_inv])
    refine hfrac_int.mono' hdiv_m (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (ha_pos ω).le)]
    refine div_le_div_of_nonneg_right ?_ (ha_pos ω).le
    rw [frobSqLin_def]
    exact (Finset.single_le_sum (f := fun j : Fin N ↦ (L ω (Pi.single j 1, 0)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hoff_int : ∀ p : {ij : Fin N × Fin N // ij.1 < ij.2}, Integrable
      (fun ω ↦ (L ω (0, Pi.single p 1)) ^ 2 / a ω) μ := fun p ↦ by
    let v : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) := (0, Pi.single p 1)
    have hm1 : AEStronglyMeasurable (fun ω ↦ L ω v) μ :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable
        hL_int.aestronglyMeasurable
    have hdiv_m : AEStronglyMeasurable (fun ω ↦ (L ω v) ^ 2 / a ω) μ := by
      have hm2 : AEStronglyMeasurable (fun ω ↦ L ω v * L ω v * (a ω)⁻¹) μ :=
        (hm1.mul hm1).mul ha_inv
      exact hm2.congr (ae_of_all _ fun ω ↦ by dsimp only; rw [sq, div_eq_mul_inv])
    refine (hfrac_int.const_mul 2).mono' hdiv_m (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (ha_pos ω).le)]
    have hle : (L ω (0, Pi.single p 1)) ^ 2 ≤ 2 * frobSqLin (L ω) := by
      rw [frobSqLin_def]
      have h1 := Finset.single_le_sum
        (f := fun q : {ij : Fin N × Fin N // ij.1 < ij.2} ↦ (L ω (0, Pi.single q 1)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
      have h2 : 0 ≤ ∑ i : Fin N, (L ω (Pi.single i 1, 0)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    calc (L ω (0, Pi.single p 1)) ^ 2 / a ω
        ≤ (2 * frobSqLin (L ω)) / a ω := div_le_div_of_nonneg_right hle (ha_pos ω).le
      _ = 2 * (frobSqLin (L ω) / a ω) := by ring
  have hdiag_le : ∀ i : Fin N,
      ((∫ ω, L ω ∂μ) (Pi.single i 1, 0)) ^ 2 / (∫ ω, a ω ∂μ) ≤
        ∫ ω, (L ω (Pi.single i 1, 0)) ^ 2 / a ω ∂μ := fun i ↦ by
    rw [ContinuousLinearMap.integral_apply hL_int]
    have hb_int : Integrable (fun ω ↦ L ω (Pi.single i 1, 0)) μ :=
      (ContinuousLinearMap.apply ℝ ℝ
        ((Pi.single i (1 : ℝ) : Fin N → ℝ),
          (0 : {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ))).integrable_comp hL_int
    exact scalar_sq_integral_div_le ha_pos ha_int hb_int (hdiag_int i)
  have hoff_le : ∀ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      ((∫ ω, L ω ∂μ) (0, Pi.single p 1)) ^ 2 / (∫ ω, a ω ∂μ) ≤
        ∫ ω, (L ω (0, Pi.single p 1)) ^ 2 / a ω ∂μ := fun p ↦ by
    rw [ContinuousLinearMap.integral_apply hL_int]
    have hb_int : Integrable (fun ω ↦ L ω (0, Pi.single p 1)) μ :=
      (ContinuousLinearMap.apply ℝ ℝ
        ((0 : Fin N → ℝ),
          (Pi.single p (1 : ℝ) :
            {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ))).integrable_comp hL_int
    exact scalar_sq_integral_div_le ha_pos ha_int hb_int (hoff_int p)
  have hrew : (fun ω ↦ frobSqLin (L ω) / a ω) = fun ω ↦
      (∑ i : Fin N, (L ω (Pi.single i 1, 0)) ^ 2 / a ω) +
        (1 / 2 : ℝ) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          (L ω (0, Pi.single p 1)) ^ 2 / a ω := by
    funext ω
    rw [frobSqLin_def, add_div, Finset.sum_div, mul_div_assoc, Finset.sum_div]
  rw [hrew, integral_add (integrable_finsetSum _ fun i _ ↦ hdiag_int i)
      ((integrable_finsetSum _ fun p _ ↦ hoff_int p).const_mul (1 / 2 : ℝ)),
    integral_const_mul, integral_finsetSum _ fun i _ ↦ hdiag_int i,
    integral_finsetSum _ fun p _ ↦ hoff_int p, frobSqLin_def, add_div, Finset.sum_div,
    mul_div_assoc, Finset.sum_div]
  exact add_le_add (Finset.sum_le_sum fun i _ ↦ hdiag_le i)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hoff_le p) (by positivity))

/-! ## Section 3: Symmetrized Matrix OU Density `symmOUDensity` -/

/-- Haar-averaged (`O(N)`-symmetrized) matrix Ornstein-Uhlenbeck density with respect to
`goeCoordMeasure N`. -/
def symmOUDensity (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) : ℝ :=
  ∫ U : Matrix.unitaryGroup (Fin N) ℝ,
    ouMatrixDensity N t μ₀ (adSymCLM U c)
    ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ))

/-- Definitional expansion of `ProbabilityTheory.symmOUDensity`. -/
theorem symmOUDensity_def (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    symmOUDensity N t μ₀ c =
      ∫ U : Matrix.unitaryGroup (Fin N) ℝ,
        ouMatrixDensity N t μ₀ (adSymCLM U c)
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)) := (rfl)

/-- Exact `O(N)`-invariance of `symmOUDensity` under orthogonal conjugation `adSymCLM V`. -/
@[simp]
theorem symmOUDensity_comp_adSymCLM (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (V : Matrix.unitaryGroup (Fin N) ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    symmOUDensity N t μ₀ (adSymCLM V c) = symmOUDensity N t μ₀ c := by
  rw [symmOUDensity_def, symmOUDensity_def]
  have heq : (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦
      ouMatrixDensity N t μ₀ (adSymCLM U (adSymCLM V c))) =
      fun U ↦ ouMatrixDensity N t μ₀ (adSymCLM (U * V) c) :=
    funext fun U ↦ by rw [adSymCLM_mul]
  rw [heq]
  exact integral_mul_right_eq_self
    (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦ ouMatrixDensity N t μ₀ (adSymCLM U c)) V

theorem symmOUDensity_nonneg (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    0 ≤ symmOUDensity N t μ₀ c := by
  rw [symmOUDensity_def]
  exact integral_nonneg fun U ↦ ouMatrixDensity_nonneg N t μ₀ (adSymCLM U c)

private lemma continuous_ouMatrixDensity_adSym {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    Continuous (fun p : Matrix.unitaryGroup (Fin N) ℝ ×
        ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ↦
      ouMatrixDensity N t μ₀ (adSymCLM p.1 p.2)) :=
  (contDiff_ouMatrixDensity hN ht μ₀ hbd).continuous.comp (continuous_adSymCLM_uncurry N)

private lemma integrable_ouMatrixDensity_haar {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    Integrable (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦
        ouMatrixDensity N t μ₀ (adSymCLM U c))
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)) := by
  have hc : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦
      ouMatrixDensity N t μ₀ (adSymCLM U c)) :=
    (contDiff_ouMatrixDensity hN ht μ₀ hbd).continuous.comp (continuous_adSymCLM_apply c)
  refine (integrable_const (ouMatrixUpperBound N B₀ t)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun U ↦ ?_)
  rw [Real.norm_of_nonneg (ouMatrixDensity_nonneg _ _ _ _)]
  exact ouMatrixDensity_le hN ht μ₀ hbd (adSymCLM U c)

/-- Uniform upper bound on `symmOUDensity N t μ₀ c` (identical to `ouMatrixUpperBound`). -/
theorem symmOUDensity_le {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    symmOUDensity N t μ₀ c ≤ ouMatrixUpperBound N B₀ t := by
  rw [symmOUDensity_def]
  calc ∫ U, ouMatrixDensity N t μ₀ (adSymCLM U c)
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ))
      ≤ ∫ _U, ouMatrixUpperBound N B₀ t
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)) :=
        integral_mono (integrable_ouMatrixDensity_haar hN ht μ₀ hbd c)
          (integrable_const _) (fun U ↦ ouMatrixDensity_le hN ht μ₀ hbd (adSymCLM U c))
    _ = ouMatrixUpperBound N B₀ t := by simp

/-- Global `O(N)`-invariant positive Gaussian lower bound on `symmOUDensity N t μ₀ c`. -/
theorem symmOUDensity_ge {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    ((Real.sqrt (1 - Real.exp (-t)))⁻¹) ^
        (N + Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2}) *
      Real.exp (-(N : ℝ) * Real.exp (-t) / (2 * (1 - Real.exp (-t))) * symFrobSq c -
        ((N : ℝ) / 2 + Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2}) *
          B₀ ^ 2 / (1 - Real.exp (-t))) ≤
      symmOUDensity N t μ₀ c := by
  set lb := ((Real.sqrt (1 - Real.exp (-t)))⁻¹) ^
      (N + Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2}) *
    Real.exp (-(N : ℝ) * Real.exp (-t) / (2 * (1 - Real.exp (-t))) * symFrobSq c -
      ((N : ℝ) / 2 + Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2}) *
        B₀ ^ 2 / (1 - Real.exp (-t)))
  rw [symmOUDensity_def]
  calc lb = ∫ _U : Matrix.unitaryGroup (Fin N) ℝ, lb
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)) := by simp
    _ ≤ ∫ U, ouMatrixDensity N t μ₀ (adSymCLM U c)
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)) := by
        refine integral_mono (integrable_const lb)
          (integrable_ouMatrixDensity_haar hN ht μ₀ hbd c) fun U ↦ ?_
        have h := ouMatrixDensity_ge hN ht μ₀ hbd (adSymCLM U c)
        simpa only [symFrobSq_adSymCLM, lb] using h

theorem symmOUDensity_pos {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    0 < symmOUDensity N t μ₀ c := by
  have hs : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  exact lt_of_lt_of_le (by positivity) (symmOUDensity_ge hN ht μ₀ hbd c)

/-- Explicit `O(N)`-invariant quadratic bound on `|log (symmOUDensity N t μ₀ c)|`. -/
theorem abs_log_symmOUDensity_le {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    |Real.log (symmOUDensity N t μ₀ c)| ≤
      (N + Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) *
        (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B₀ ^ 2 / 2 +
          B₀ ^ 2 / (1 - Real.exp (-t))) +
      ((N : ℝ) / (2 * (1 - Real.exp (-t)))) * symFrobSq c := by
  have hs : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  have hs1 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
  have hlogs : Real.log (1 - Real.exp (-t)) ≤ 0 := Real.log_nonpos hs.le hs1
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set K := Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2}
  set s := 1 - Real.exp (-t)
  have hpos := symmOUDensity_pos hN ht μ₀ hbd c
  have hup : Real.log (symmOUDensity N t μ₀ c) ≤
      ((N : ℝ) + K) * (-(1 / 2) * Real.log s + B₀ ^ 2 / 2) := by
    calc Real.log (symmOUDensity N t μ₀ c)
        ≤ Real.log (ouMatrixUpperBound N B₀ t) :=
          Real.log_le_log hpos (symmOUDensity_le hN ht μ₀ hbd c)
      _ = (N : ℝ) * (-(1 / 2) * Real.log s + B₀ ^ 2 / 4) +
            (K : ℝ) * (-(1 / 2) * Real.log s + B₀ ^ 2 / 2) := by
          rw [ouMatrixUpperBound_def, Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow,
            Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_mul (by positivity) (Real.exp_pos _).ne',
            Real.log_inv, Real.log_sqrt hs.le, Real.log_exp, Real.log_exp]
          ring
      _ ≤ ((N : ℝ) + K) * (-(1 / 2) * Real.log s + B₀ ^ 2 / 2) := by
          nlinarith [sq_nonneg B₀, show (0 : ℝ) ≤ (N : ℝ) by positivity]
  have hlo : -Real.log (symmOUDensity N t μ₀ c) ≤
      ((N : ℝ) + K) * (-(1 / 2) * Real.log s + B₀ ^ 2 / s) +
        ((N : ℝ) / (2 * s)) * symFrobSq c := by
    set lb := ((Real.sqrt s)⁻¹) ^ (N + K) *
      Real.exp (-(N : ℝ) * Real.exp (-t) / (2 * s) * symFrobSq c -
        ((N : ℝ) / 2 + K) * B₀ ^ 2 / s)
    have hlb_pos : 0 < lb := by positivity
    have hle_log : Real.log lb ≤ Real.log (symmOUDensity N t μ₀ c) :=
      Real.log_le_log hlb_pos (symmOUDensity_ge hN ht μ₀ hbd c)
    have hlog_lb : Real.log lb =
        ((N : ℝ) + K) * (-(1 / 2) * Real.log s) +
          (-(N : ℝ) * Real.exp (-t) / (2 * s) * symFrobSq c -
            ((N : ℝ) / 2 + K) * B₀ ^ 2 / s) := by
      dsimp only [lb]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
        Real.log_inv, Real.log_sqrt hs.le, Real.log_exp]
      push_cast; ring
    have hneg_log : -Real.log lb =
        ((N : ℝ) + K) * ((1 / 2) * Real.log s) +
          (N : ℝ) * Real.exp (-t) / (2 * s) * symFrobSq c +
          ((N : ℝ) / 2 + K) * B₀ ^ 2 / s := by rw [hlog_lb]; ring
    have hterm1 : ((N : ℝ) + K) * ((1 / 2) * Real.log s) ≤
        ((N : ℝ) + K) * (-(1 / 2) * Real.log s) := by
      have : 0 ≤ ((N : ℝ) + K) := by positivity
      nlinarith
    have hterm2 : (N : ℝ) * Real.exp (-t) / (2 * s) * symFrobSq c ≤
        (N : ℝ) / (2 * s) * symFrobSq c := by
      have hsf_nn := symFrobSq_nonneg c
      have h1 : (N : ℝ) * Real.exp (-t) ≤ (N : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right h1 (by positivity)) hsf_nn
    have hterm3 : ((N : ℝ) / 2 + K) * B₀ ^ 2 / s ≤ ((N : ℝ) + K) * (B₀ ^ 2 / s) := by
      have h1 : 0 ≤ B₀ ^ 2 / s := by positivity
      have h2 : ((N : ℝ) / 2 + K) * B₀ ^ 2 / s = ((N : ℝ) / 2 + K) * (B₀ ^ 2 / s) := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right
        (by linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]) h1
    have h4 : -Real.log (symmOUDensity N t μ₀ c) ≤ -Real.log lb := neg_le_neg hle_log
    linarith
  rw [abs_le]
  have hB2 : 0 ≤ ((N : ℝ) + K) * (B₀ ^ 2 / s) := by positivity
  have hB3 : 0 ≤ ((N : ℝ) + K) * (B₀ ^ 2 / 2) := by positivity
  have hsf : 0 ≤ ((N : ℝ) / (2 * s)) * symFrobSq c :=
    mul_nonneg (by positivity) (symFrobSq_nonneg c)
  constructor <;> linarith

/-- Probability normalization `∫ symmOUDensity N t μ₀ dγ_GOE = 1`. -/
theorem integral_symmOUDensity_eq_one {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    ∫ c, symmOUDensity N t μ₀ c ∂(goeCoordMeasure N) = 1 := by
  let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)
  have hint : Integrable
      (fun p : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
          Matrix.unitaryGroup (Fin N) ℝ ↦
        ouMatrixDensity N t μ₀ (adSymCLM p.2 p.1))
      ((goeCoordMeasure N).prod haar) := by
    have hc : Continuous (fun p :
        ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
          Matrix.unitaryGroup (Fin N) ℝ ↦
        ouMatrixDensity N t μ₀ (adSymCLM p.2 p.1)) :=
      (continuous_ouMatrixDensity_adSym hN ht μ₀ hbd).comp continuous_swap
    refine (integrable_const (ouMatrixUpperBound N B₀ t)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (ouMatrixDensity_nonneg _ _ _ _)]
    exact ouMatrixDensity_le hN ht μ₀ hbd (adSymCLM p.2 p.1)
  have heq : (fun c ↦ symmOUDensity N t μ₀ c) = fun c ↦
      ∫ U, ouMatrixDensity N t μ₀ (adSymCLM U c) ∂haar :=
    funext fun c ↦ symmOUDensity_def N t μ₀ c
  rw [heq, ← integral_prod _ hint, integral_prod_symm _ hint]
  have hinner : ∀ U : Matrix.unitaryGroup (Fin N) ℝ,
      ∫ c, ouMatrixDensity N t μ₀ (adSymCLM U c) ∂(goeCoordMeasure N) = 1 := fun U ↦ by
    have hmp := measurePreserving_adSymCLM_goe hN U
    have hmeas : AEStronglyMeasurable (ouMatrixDensity N t μ₀)
        (Measure.map (adSymCLM U) (goeCoordMeasure N)) := by
      rw [hmp.map_eq]
      exact (contDiff_ouMatrixDensity hN ht μ₀ hbd).continuous.aestronglyMeasurable
    calc ∫ c, ouMatrixDensity N t μ₀ (adSymCLM U c) ∂(goeCoordMeasure N)
        = ∫ c, ouMatrixDensity N t μ₀ c ∂(Measure.map (adSymCLM U) (goeCoordMeasure N)) :=
          (integral_map (adSymCLM U).continuous.measurable.aemeasurable hmeas).symm
      _ = ∫ c, ouMatrixDensity N t μ₀ c ∂(goeCoordMeasure N) := by rw [hmp.map_eq]
      _ = 1 := integral_ouMatrixDensity_eq_one hN ht μ₀
  simp_rw [hinner]
  simp [haar]

/-- Pointwise convexity of `x ↦ x * log x`: `y log y + (log y + 1)(x - y) ≤ x log x`. -/
private lemma mul_log_ge_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * Real.log y + (Real.log y + 1) * (x - y) ≤ x * Real.log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hmul : x * (Real.log y - Real.log x) ≤ x * (y / x - 1) :=
    mul_le_mul_of_nonneg_left h hx.le
  have hrew : x * (y / x - 1) = y - x := by field_simp [hx.ne']
  linarith

/-- Pointwise Jensen contraction for Haar averaging:
`p̃_t(c) log p̃_t(c) ≤ ∫_O(N) p_t(Uc) log p_t(Uc) dU`. -/
theorem symmOUDensity_mul_log_le_integral {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    symmOUDensity N t μ₀ c * Real.log (symmOUDensity N t μ₀ c) ≤
      ∫ U : Matrix.unitaryGroup (Fin N) ℝ,
        ouMatrixDensity N t μ₀ (adSymCLM U c) *
          Real.log (ouMatrixDensity N t μ₀ (adSymCLM U c))
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)) := by
  let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)
  set y := symmOUDensity N t μ₀ c
  have hy : 0 < y := symmOUDensity_pos hN ht μ₀ hbd c
  have hint_p : Integrable (fun U ↦ ouMatrixDensity N t μ₀ (adSymCLM U c)) haar :=
    integrable_ouMatrixDensity_haar hN ht μ₀ hbd c
  have hint_rhs : Integrable (fun U ↦ ouMatrixDensity N t μ₀ (adSymCLM U c) *
      Real.log (ouMatrixDensity N t μ₀ (adSymCLM U c))) haar := by
    have hc : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦
        ouMatrixDensity N t μ₀ (adSymCLM U c) *
          Real.log (ouMatrixDensity N t μ₀ (adSymCLM U c))) := by
      have hp : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦
          ouMatrixDensity N t μ₀ (adSymCLM U c)) :=
        (contDiff_ouMatrixDensity hN ht μ₀ hbd).continuous.comp (continuous_adSymCLM_apply c)
      exact hp.mul (hp.log fun U ↦ (ouMatrixDensity_pos hN ht μ₀ hbd (adSymCLM U c)).ne')
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub_int : Integrable (fun U ↦ ouMatrixDensity N t μ₀ (adSymCLM U c) - y) haar :=
    hint_p.sub (integrable_const y)
  have hint_lhs : Integrable (fun U ↦ y * Real.log y +
      (Real.log y + 1) * (ouMatrixDensity N t μ₀ (adSymCLM U c) - y)) haar :=
    (integrable_const _).add (hsub_int.const_mul _)
  have h1 : ∫ U, (y * Real.log y +
      (Real.log y + 1) * (ouMatrixDensity N t μ₀ (adSymCLM U c) - y)) ∂haar ≤
      ∫ U, ouMatrixDensity N t μ₀ (adSymCLM U c) *
        Real.log (ouMatrixDensity N t μ₀ (adSymCLM U c)) ∂haar :=
    integral_mono hint_lhs hint_rhs fun U ↦
      mul_log_ge_tangent (ouMatrixDensity_pos hN ht μ₀ hbd (adSymCLM U c)) hy
  have h2 : ∫ U, (y * Real.log y +
      (Real.log y + 1) * (ouMatrixDensity N t μ₀ (adSymCLM U c) - y)) ∂haar =
      y * Real.log y := by
    rw [integral_add (integrable_const (y * Real.log y)) (hsub_int.const_mul (Real.log y + 1)),
      integral_const_mul (Real.log y + 1), integral_sub hint_p (integrable_const y)]
    have hy_eq : ∫ U, ouMatrixDensity N t μ₀ (adSymCLM U c) ∂haar = y := rfl
    simp [haar, hy_eq]
  linarith

/-- KL entropy Jensen contraction:
`∫ p̃_t log p̃_t dγ_GOE ≤ ∫ p_t log p_t dγ_GOE`. -/
theorem integral_symmOUDensity_mul_log_le_matrix {N : ℕ} (hN : 1 ≤ N)
    {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    ∫ c, symmOUDensity N t μ₀ c * Real.log (symmOUDensity N t μ₀ c)
        ∂(goeCoordMeasure N) ≤
      ∫ c, ouMatrixDensity N t μ₀ c * Real.log (ouMatrixDensity N t μ₀ c)
        ∂(goeCoordMeasure N) := by
  let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)
  set M := ouMatrixUpperBound N B₀ t
  set Clog := (N + Fintype.card {ij : Fin N × Fin N // ij.1 < ij.2} : ℝ) *
    (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B₀ ^ 2 / 2 + B₀ ^ 2 / (1 - Real.exp (-t)))
  set Dlog := (N : ℝ) / (2 * (1 - Real.exp (-t)))
  have hprod_int : Integrable
      (fun p : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
          Matrix.unitaryGroup (Fin N) ℝ ↦
        ouMatrixDensity N t μ₀ (adSymCLM p.2 p.1) *
          Real.log (ouMatrixDensity N t μ₀ (adSymCLM p.2 p.1)))
      ((goeCoordMeasure N).prod haar) := by
    have hcont_p : Continuous (fun p :
        ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
          Matrix.unitaryGroup (Fin N) ℝ ↦
        ouMatrixDensity N t μ₀ (adSymCLM p.2 p.1)) :=
      (continuous_ouMatrixDensity_adSym hN ht μ₀ hbd).comp continuous_swap
    have hcont : Continuous (fun p :
        ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
          Matrix.unitaryGroup (Fin N) ℝ ↦
        ouMatrixDensity N t μ₀ (adSymCLM p.2 p.1) *
          Real.log (ouMatrixDensity N t μ₀ (adSymCLM p.2 p.1))) :=
      hcont_p.mul (hcont_p.log fun p ↦ (ouMatrixDensity_pos hN ht μ₀ hbd _).ne')
    have hdom : Integrable (fun p :
        ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ×
          Matrix.unitaryGroup (Fin N) ℝ ↦
        M * (Clog + Dlog * symFrobSq p.1)) ((goeCoordMeasure N).prod haar) := by
      have h1 : Integrable (fun c ↦ M * (Clog + Dlog * symFrobSq c)) (goeCoordMeasure N) :=
        ((integrable_const Clog).add ((integrable_symFrobSq_goe N).const_mul Dlog)).const_mul M
      exact h1.comp_fst haar
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouMatrixDensity_nonneg _ _ _ _)]
    have hlog := abs_log_ouMatrixDensity_le hN ht μ₀ hbd (adSymCLM p.2 p.1)
    rw [symFrobSq_adSymCLM] at hlog
    exact mul_le_mul (ouMatrixDensity_le hN ht μ₀ hbd _) hlog (abs_nonneg _)
      (ouMatrixUpperBound_pos ht N B₀).le
  have hint_sym : Integrable
      (fun c ↦ symmOUDensity N t μ₀ c * Real.log (symmOUDensity N t μ₀ c))
      (goeCoordMeasure N) := by
    have hm_sym : StronglyMeasurable (fun c ↦ symmOUDensity N t μ₀ c) := by
      have h := (continuous_ouMatrixDensity_adSym hN ht μ₀ hbd).comp continuous_swap
      exact h.stronglyMeasurable.integral_prod_right'
    have hm : AEStronglyMeasurable
        (fun c ↦ symmOUDensity N t μ₀ c * Real.log (symmOUDensity N t μ₀ c))
        (goeCoordMeasure N) :=
      (hm_sym.measurable.mul (Real.measurable_log.comp hm_sym.measurable)).aestronglyMeasurable
    have hdom : Integrable (fun c ↦ M * (Clog + Dlog * symFrobSq c)) (goeCoordMeasure N) :=
      ((integrable_const Clog).add ((integrable_symFrobSq_goe N).const_mul Dlog)).const_mul M
    refine hdom.mono' hm (ae_of_all _ fun c ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symmOUDensity_nonneg _ _ _ _)]
    exact mul_le_mul (symmOUDensity_le hN ht μ₀ hbd c)
      (abs_log_symmOUDensity_le hN ht μ₀ hbd c) (abs_nonneg _)
      (ouMatrixUpperBound_pos ht N B₀).le
  calc ∫ c, symmOUDensity N t μ₀ c * Real.log (symmOUDensity N t μ₀ c)
        ∂(goeCoordMeasure N)
      ≤ ∫ c, (∫ U, ouMatrixDensity N t μ₀ (adSymCLM U c) *
          Real.log (ouMatrixDensity N t μ₀ (adSymCLM U c)) ∂haar) ∂(goeCoordMeasure N) :=
        integral_mono hint_sym hprod_int.integral_prod_left fun c ↦
          symmOUDensity_mul_log_le_integral hN ht μ₀ hbd c
    _ = ∫ U, (∫ c, ouMatrixDensity N t μ₀ (adSymCLM U c) *
          Real.log (ouMatrixDensity N t μ₀ (adSymCLM U c)) ∂(goeCoordMeasure N)) ∂haar := by
        rw [← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
    _ = ∫ _U : Matrix.unitaryGroup (Fin N) ℝ,
          (∫ c, ouMatrixDensity N t μ₀ c * Real.log (ouMatrixDensity N t μ₀ c)
            ∂(goeCoordMeasure N)) ∂haar := by
        refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
        have hmp := measurePreserving_adSymCLM_goe hN U
        let g : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ :=
          fun c ↦ ouMatrixDensity N t μ₀ c * Real.log (ouMatrixDensity N t μ₀ c)
        have hg_cont : Continuous g :=
          (contDiff_ouMatrixDensity hN ht μ₀ hbd).continuous.mul
            ((contDiff_ouMatrixDensity hN ht μ₀ hbd).continuous.log
              fun c ↦ (ouMatrixDensity_pos hN ht μ₀ hbd c).ne')
        have hmeas : AEStronglyMeasurable g (Measure.map (adSymCLM U) (goeCoordMeasure N)) := by
          rw [hmp.map_eq]; exact hg_cont.aestronglyMeasurable
        calc ∫ c, g (adSymCLM U c) ∂(goeCoordMeasure N)
            = ∫ c, g c ∂(Measure.map (adSymCLM U) (goeCoordMeasure N)) :=
              (integral_map (adSymCLM U).continuous.measurable.aemeasurable hmeas).symm
          _ = ∫ c, g c ∂(goeCoordMeasure N) := by rw [hmp.map_eq]
    _ = ∫ c, ouMatrixDensity N t μ₀ c * Real.log (ouMatrixDensity N t μ₀ c)
          ∂(goeCoordMeasure N) := by simp [haar]

/-- Explicit `O(N^2)` KL entropy upper bound for `symmOUDensity N t μ₀`. -/
theorem integral_symmOUDensity_mul_log_le {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    ∫ c, symmOUDensity N t μ₀ c * Real.log (symmOUDensity N t μ₀ c)
        ∂(goeCoordMeasure N) ≤
      (N : ℝ) ^ 2 * (|Real.log (1 - Real.exp (-t))| + B₀ ^ 2) :=
  (integral_symmOUDensity_mul_log_le_matrix hN ht μ₀ hbd).trans
    (integral_ouMatrixDensity_mul_log_le hN ht μ₀ hbd)

/-! ## Section 4: Spatial Derivative Under the Haar Integral & Fisher Growth Bound -/

/-- Exact Fréchet derivative of `symmOUDensity N t μ₀` obtained by differentiating under the
Haar integral over `O(N)`. -/
theorem hasFDerivAt_symmOUDensity {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c₀ : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    HasFDerivAt (symmOUDensity N t μ₀)
      (∫ U : Matrix.unitaryGroup (Fin N) ℝ,
        (fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM U c₀)).comp (adSymCLM U)
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ))) c₀ := by
  let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)
  have hp_c1 := contDiff_ouMatrixDensity hN ht μ₀ hbd
  have hs : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  set s := 1 - Real.exp (-t)
  set M := ouMatrixUpperBound N B₀ t
  set R := ((N : ℝ) * (‖c₀‖ + 1)) ^ 2
  set K := (N : ℝ) * Real.sqrt (M ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 * ((N : ℝ) * B₀ ^ 2 + R)))
  let F : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →
      Matrix.unitaryGroup (Fin N) ℝ → ℝ :=
    fun c U ↦ ouMatrixDensity N t μ₀ (adSymCLM U c)
  let F' : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →
      Matrix.unitaryGroup (Fin N) ℝ →
        (((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →L[ℝ] ℝ) :=
    fun c U ↦ (fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM U c)).comp (adSymCLM U)
  have hF_meas : ∀ᶠ c in 𝓝 c₀, AEStronglyMeasurable (F c) haar :=
    Eventually.of_forall fun c ↦
      (hp_c1.continuous.comp (continuous_adSymCLM_apply c)).aestronglyMeasurable
  have hF_int : Integrable (F c₀) haar := integrable_ouMatrixDensity_haar hN ht μ₀ hbd c₀
  have hF'_cont : ∀ c, Continuous (F' c) := fun c ↦
    ((hp_c1.continuous_fderiv (by norm_num)).comp
      (continuous_adSymCLM_apply c)).clm_comp (continuous_adSymCLM N)
  have hdiff : ∀ U : Matrix.unitaryGroup (Fin N) ℝ,
      ∀ c ∈ Metric.ball c₀ 1, HasFDerivAt (F · U) (F' c U) c := fun U c _ ↦
    ((hp_c1.differentiable (by norm_num) (adSymCLM U c)).hasFDerivAt).comp c
      (adSymCLM U).hasFDerivAt
  have hbound : ∀ U : Matrix.unitaryGroup (Fin N) ℝ,
      ∀ c ∈ Metric.ball c₀ 1, ‖F' c U‖ ≤ K := by
    intro U c hc
    have hnorm_c : ‖c‖ ≤ ‖c₀‖ + 1 := by
      have : ‖c - c₀‖ < 1 := by simpa [dist_eq_norm] using hc
      linarith [norm_sub_norm_le c c₀]
    have hsf_le : symFrobSq c ≤ R := by
      calc symFrobSq c ≤ ((N : ℝ) * ‖c‖) ^ 2 := symFrobSq_le_sq_norm c
        _ ≤ ((N : ℝ) * (‖c₀‖ + 1)) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            exact mul_le_mul_of_nonneg_left hnorm_c (by positivity)
    have hfrob_eq : frobSqLin (F' c U) = frobSqGrad (ouMatrixDensity N t μ₀) (adSymCLM U c) := by
      have hfd := (hdiff U c hc).fderiv
      rw [← hfd, frobSqLin_fderiv]
      exact frobSqGrad_comp_adSymCLM U (hp_c1.differentiable (by norm_num) (adSymCLM U c))
    have hfrob_le : frobSqLin (F' c U) ≤
        M ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 * ((N : ℝ) * B₀ ^ 2 + R)) := by
      rw [hfrob_eq]
      have h1 := frobSqGrad_ouMatrixDensity_le hN ht μ₀ hbd (adSymCLM U c)
      rw [symFrobSq_adSymCLM] at h1
      have hM2 : (ouMatrixDensity N t μ₀ (adSymCLM U c)) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (ouMatrixDensity_nonneg _ _ _ _)
          (ouMatrixDensity_le hN ht μ₀ hbd _) 2
      refine h1.trans (mul_le_mul hM2 ?_
        (by have := symFrobSq_nonneg c; positivity) (sq_nonneg M))
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    calc ‖F' c U‖ ≤ (N : ℝ) * Real.sqrt (frobSqLin (F' c U)) := opNorm_le_frobSqLin (F' c U)
      _ ≤ K := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfrob_le) (by positivity)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds c₀ zero_lt_one) hF_meas hF_int (hF'_cont c₀).aestronglyMeasurable
    (ae_of_all _ hbound) (integrable_const K) (ae_of_all _ hdiff)
  exact hmain

/-- `symmOUDensity N t μ₀` is `C¹` on all of `SymCoord N`. -/
theorem contDiff_symmOUDensity {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    ContDiff ℝ 1 (symmOUDensity N t μ₀) := by
  let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)
  have hp_c1 := contDiff_ouMatrixDensity hN ht μ₀ hbd
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun c ↦ (hasFDerivAt_symmOUDensity hN ht μ₀ hbd c).differentiableAt, ?_⟩
  have heq : fderiv ℝ (symmOUDensity N t μ₀) = fun c ↦
      ∫ U : Matrix.unitaryGroup (Fin N) ℝ,
        (fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM U c)).comp (adSymCLM U) ∂haar :=
    funext fun c ↦ (hasFDerivAt_symmOUDensity hN ht μ₀ hbd c).fderiv
  rw [heq, continuous_iff_continuousAt]
  intro c₀
  have hs : 0 < 1 - Real.exp (-t) := by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  set s := 1 - Real.exp (-t)
  set M := ouMatrixUpperBound N B₀ t
  set R := ((N : ℝ) * (‖c₀‖ + 1)) ^ 2
  set K := (N : ℝ) * Real.sqrt (M ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 * ((N : ℝ) * B₀ ^ 2 + R)))
  refine continuousAt_of_dominated
    (F := fun c U ↦ (fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM U c)).comp (adSymCLM U))
    (bound := fun _ ↦ K) ?_ ?_ (integrable_const K) ?_
  · exact Eventually.of_forall fun c ↦
      (((hp_c1.continuous_fderiv (by norm_num)).comp
        (continuous_adSymCLM_apply c)).clm_comp (continuous_adSymCLM N)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds c₀ zero_lt_one] with c hc
    refine ae_of_all _ fun U ↦ ?_
    have hnorm_c : ‖c‖ ≤ ‖c₀‖ + 1 := by
      have : ‖c - c₀‖ < 1 := by simpa [dist_eq_norm] using hc
      linarith [norm_sub_norm_le c c₀]
    have hsf_le : symFrobSq c ≤ R := by
      calc symFrobSq c ≤ ((N : ℝ) * ‖c‖) ^ 2 := symFrobSq_le_sq_norm c
        _ ≤ ((N : ℝ) * (‖c₀‖ + 1)) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            exact mul_le_mul_of_nonneg_left hnorm_c (by positivity)
    have hfd : HasFDerivAt (ouMatrixDensity N t μ₀ ∘ adSymCLM U)
        ((fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM U c)).comp (adSymCLM U)) c :=
      ((hp_c1.differentiable (by norm_num) (adSymCLM U c)).hasFDerivAt).comp c
        (adSymCLM U).hasFDerivAt
    have hfrob_eq : frobSqLin ((fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM U c)).comp
        (adSymCLM U)) = frobSqGrad (ouMatrixDensity N t μ₀) (adSymCLM U c) := by
      rw [← hfd.fderiv, frobSqLin_fderiv]
      exact frobSqGrad_comp_adSymCLM U (hp_c1.differentiable (by norm_num) (adSymCLM U c))
    have hfrob_le : frobSqLin ((fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM U c)).comp
        (adSymCLM U)) ≤ M ^ 2 * ((N : ℝ) ^ 2 / s ^ 2 * ((N : ℝ) * B₀ ^ 2 + R)) := by
      rw [hfrob_eq]
      have h1 := frobSqGrad_ouMatrixDensity_le hN ht μ₀ hbd (adSymCLM U c)
      rw [symFrobSq_adSymCLM] at h1
      have hM2 : (ouMatrixDensity N t μ₀ (adSymCLM U c)) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (ouMatrixDensity_nonneg _ _ _ _)
          (ouMatrixDensity_le hN ht μ₀ hbd _) 2
      refine h1.trans (mul_le_mul hM2 ?_
        (by have := symFrobSq_nonneg c; positivity) (sq_nonneg M))
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    calc ‖(fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM U c)).comp (adSymCLM U)‖
        ≤ (N : ℝ) * Real.sqrt (frobSqLin
            ((fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM U c)).comp (adSymCLM U))) :=
          opNorm_le_frobSqLin _
      _ ≤ K := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfrob_le) (by positivity)
  · refine ae_of_all _ fun U ↦ ?_
    exact (((hp_c1.continuous_fderiv (by norm_num)).comp
      (adSymCLM U).continuous).clm_comp continuous_const).continuousAt

/-- Directional derivative formula for `symmOUDensity` under the Haar integral. -/
theorem fderiv_symmOUDensity_apply {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c v : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    fderiv ℝ (symmOUDensity N t μ₀) c v =
      ∫ U : Matrix.unitaryGroup (Fin N) ℝ,
        fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM U c) (adSymCLM U v)
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)) := by
  let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)
  have hp_c1 := contDiff_ouMatrixDensity hN ht μ₀ hbd
  rw [(hasFDerivAt_symmOUDensity hN ht μ₀ hbd c).fderiv]
  have hint : Integrable (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦
      (fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM U c)).comp (adSymCLM U)) haar :=
    (((hp_c1.continuous_fderiv (by norm_num)).comp
      (continuous_adSymCLM_apply c)).clm_comp
      (continuous_adSymCLM N)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simpa using ContinuousLinearMap.integral_apply hint v

/-- Pointwise Fisher information bound on `symmOUDensity` via Cauchy-Schwarz convexity:
`frobSqGrad p̃_t c / p̃_t c ≤ p̃_t c * (N^2 / (1 - e^{-t})^2) * (N * B₀^2 + symFrobSq c)`. -/
theorem frobSqGrad_symmOUDensity_div_le {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    frobSqGrad (symmOUDensity N t μ₀) c / symmOUDensity N t μ₀ c ≤
      symmOUDensity N t μ₀ c *
        ((N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq c)) := by
  let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)
  have hp_c1 := contDiff_ouMatrixDensity hN ht μ₀ hbd
  let a : Matrix.unitaryGroup (Fin N) ℝ → ℝ :=
    fun U ↦ ouMatrixDensity N t μ₀ (adSymCLM U c)
  let L : Matrix.unitaryGroup (Fin N) ℝ →
      (((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →L[ℝ] ℝ) :=
    fun U ↦ (fderiv ℝ (ouMatrixDensity N t μ₀) (adSymCLM U c)).comp (adSymCLM U)
  have ha_pos : ∀ U, 0 < a U := fun U ↦ ouMatrixDensity_pos hN ht μ₀ hbd (adSymCLM U c)
  have ha_int : Integrable a haar := integrable_ouMatrixDensity_haar hN ht μ₀ hbd c
  have hL_cont : Continuous L :=
    ((hp_c1.continuous_fderiv (by norm_num)).comp
      (continuous_adSymCLM_apply c)).clm_comp (continuous_adSymCLM N)
  have hL_int : Integrable L haar :=
    hL_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha_cont : Continuous a := hp_c1.continuous.comp (continuous_adSymCLM_apply c)
  have hfrob_cont : Continuous (fun U ↦ frobSqLin (L U)) := by
    have heq : (fun U ↦ frobSqLin (L U)) = fun U ↦
        (∑ i : Fin N, (L U (Pi.single i 1, 0)) ^ 2) +
          (1 / 2 : ℝ) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
            (L U (0, Pi.single p 1)) ^ 2 := funext fun U ↦ frobSqLin_def (L U)
    rw [heq]
    refine (continuous_finset_sum_real _ fun i _ ↦
      ((hL_cont.clm_apply continuous_const).pow 2)).add
      (continuous_const.mul (continuous_finset_sum_real _ fun p _ ↦
        ((hL_cont.clm_apply continuous_const).pow 2)))
  have hfrac_int : Integrable (fun U ↦ frobSqLin (L U) / a U) haar :=
    (hfrob_cont.div ha_cont fun U ↦ (ha_pos U).ne').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcs := frobSqLin_integral_div_le ha_pos ha_int hL_int hfrac_int
  have hfd_eq : frobSqLin (∫ U, L U ∂haar) = frobSqGrad (symmOUDensity N t μ₀) c := by
    rw [← (hasFDerivAt_symmOUDensity hN ht μ₀ hbd c).fderiv, frobSqLin_fderiv]
  have ha_eq : ∫ U, a U ∂haar = symmOUDensity N t μ₀ c := rfl
  rw [hfd_eq, ha_eq] at hcs
  set C := (N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq c)
  have hpw : ∀ U, frobSqLin (L U) / a U ≤ a U * C := fun U ↦ by
    have hfdU : HasFDerivAt (ouMatrixDensity N t μ₀ ∘ adSymCLM U) (L U) c :=
      ((hp_c1.differentiable (by norm_num) (adSymCLM U c)).hasFDerivAt).comp c
        (adSymCLM U).hasFDerivAt
    have hlin : frobSqLin (L U) = frobSqGrad (ouMatrixDensity N t μ₀) (adSymCLM U c) := by
      rw [← hfdU.fderiv, frobSqLin_fderiv]
      exact frobSqGrad_comp_adSymCLM U (hp_c1.differentiable (by norm_num) (adSymCLM U c))
    rw [hlin]
    have hbd_U := frobSqGrad_ouMatrixDensity_le hN ht μ₀ hbd (adSymCLM U c)
    rw [symFrobSq_adSymCLM] at hbd_U
    have hap := ha_pos U
    rw [div_le_iff₀ hap]
    calc frobSqGrad (ouMatrixDensity N t μ₀) (adSymCLM U c)
        ≤ (a U) ^ 2 * C := hbd_U
      _ = a U * C * a U := by ring
  calc frobSqGrad (symmOUDensity N t μ₀) c / symmOUDensity N t μ₀ c
      ≤ ∫ U, frobSqLin (L U) / a U ∂haar := hcs
    _ ≤ ∫ U, a U * C ∂haar := integral_mono hfrac_int (ha_int.mul_const C) hpw
    _ = symmOUDensity N t μ₀ c * C := by rw [integral_mul_const, ← ha_eq]

/-- Linear-in-`symFrobSq` bound on `frobSqGrad (log ∘ symmOUDensity N t μ₀)`,
independent of the Gaussian lower bound on `symmOUDensity`. -/
theorem frobSqGrad_log_symmOUDensity_le {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    frobSqGrad (fun x ↦ Real.log (symmOUDensity N t μ₀ x)) c ≤
      (N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq c) := by
  have hpos := symmOUDensity_pos hN ht μ₀ hbd c
  have hdiff := (hasFDerivAt_symmOUDensity hN ht μ₀ hbd c).differentiableAt
  have hfd : HasFDerivAt (fun x ↦ Real.log (symmOUDensity N t μ₀ x))
      ((symmOUDensity N t μ₀ c)⁻¹ • fderiv ℝ (symmOUDensity N t μ₀) c) c :=
    (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt c hdiff.hasFDerivAt
  have hsq : frobSqGrad (fun x ↦ Real.log (symmOUDensity N t μ₀ x)) c =
      frobSqGrad (symmOUDensity N t μ₀) c / (symmOUDensity N t μ₀ c) ^ 2 := by
    rw [← frobSqLin_fderiv, hfd.fderiv, frobSqLin_smul, frobSqLin_fderiv]
    field_simp [hpos.ne']
  rw [hsq]
  have h1 := frobSqGrad_symmOUDensity_div_le hN ht μ₀ hbd c
  have hrew : frobSqGrad (symmOUDensity N t μ₀) c / (symmOUDensity N t μ₀ c) ^ 2 =
      frobSqGrad (symmOUDensity N t μ₀) c / symmOUDensity N t μ₀ c /
        symmOUDensity N t μ₀ c := by
    field_simp [hpos.ne']
  rw [hrew, div_le_iff₀ hpos]
  calc frobSqGrad (symmOUDensity N t μ₀) c / symmOUDensity N t μ₀ c
      ≤ symmOUDensity N t μ₀ c *
          ((N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq c)) := h1
    _ = ((N : ℝ) ^ 2 / (1 - Real.exp (-t)) ^ 2 * ((N : ℝ) * B₀ ^ 2 + symFrobSq c)) *
          symmOUDensity N t μ₀ c := mul_comm _ _

/-! ## Section 5: Time Derivative of `symmOUDensity` -/

/-- Haar-averaged time derivative of `symmOUDensity N t μ₀`. -/
def symmOUDensityDerivT (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) : ℝ :=
  ∫ U : Matrix.unitaryGroup (Fin N) ℝ,
    ouMatrixDensityDerivT N t μ₀ (adSymCLM U c)
    ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ))

/-- Definitional expansion of `ProbabilityTheory.symmOUDensityDerivT`. -/
theorem symmOUDensityDerivT_def (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    symmOUDensityDerivT N t μ₀ c =
      ∫ U : Matrix.unitaryGroup (Fin N) ℝ,
        ouMatrixDensityDerivT N t μ₀ (adSymCLM U c)
        ∂(TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)) := (rfl)

@[simp]
theorem symmOUDensityDerivT_comp_adSymCLM (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (V : Matrix.unitaryGroup (Fin N) ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    symmOUDensityDerivT N t μ₀ (adSymCLM V c) = symmOUDensityDerivT N t μ₀ c := by
  rw [symmOUDensityDerivT_def, symmOUDensityDerivT_def]
  have heq : (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦
      ouMatrixDensityDerivT N t μ₀ (adSymCLM U (adSymCLM V c))) =
      fun U ↦ ouMatrixDensityDerivT N t μ₀ (adSymCLM (U * V) c) :=
    funext fun U ↦ by rw [adSymCLM_mul]
  rw [heq]
  exact integral_mul_right_eq_self
    (fun U : Matrix.unitaryGroup (Fin N) ℝ ↦ ouMatrixDensityDerivT N t μ₀ (adSymCLM U c)) V

/-- Measurability of `ouMatrixDensityDerivT N t μ₀` via sequential difference-quotient limit. -/
theorem measurable_ouMatrixDensityDerivT {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    Measurable (ouMatrixDensityDerivT N t μ₀) := by
  have heq : ouMatrixDensityDerivT N t μ₀ =
      fun c ↦ deriv (fun s ↦ ouMatrixDensity N s μ₀ c) t :=
    funext fun c ↦ ((hasDerivAt_ouMatrixDensity_t hN ht μ₀ hbd c).deriv).symm
  -- Even simpler: continuity/measurability via sequential limit of difference quotients!
  have ht2 : (0 : ℝ) < t / 2 := half_pos ht
  have hlim : ∀ c, Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) * (ouMatrixDensity N (t + 1 / ((n : ℝ) + 1)) μ₀ c -
        ouMatrixDensity N t μ₀ c))
      atTop (𝓝 (ouMatrixDensityDerivT N t μ₀ c)) := fun c ↦ by
    have hd := (hasDerivAt_ouMatrixDensity_t hN ht μ₀ hbd c).tendsto_slope_zero_right
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_one_div_add_atTop_nhds_zero_nat)
        (Eventually.of_forall fun n ↦ mem_Ioi.mpr (by positivity))
    refine (hd.comp hinv).congr fun n ↦ ?_
    simp [smul_eq_mul]
  have hm_n : ∀ n : ℕ, Measurable (fun c ↦ ((n : ℝ) + 1) *
      (ouMatrixDensity N (t + 1 / ((n : ℝ) + 1)) μ₀ c -
        ouMatrixDensity N t μ₀ c)) := fun n ↦
    measurable_const.mul ((measurable_ouMatrixDensity N (t + 1 / ((n : ℝ) + 1)) μ₀).sub
      (measurable_ouMatrixDensity N t μ₀))
  exact measurable_of_tendsto_metrizable hm_n (tendsto_pi_nhds.mpr hlim)

/-- Exact time derivative `HasDerivAt` of `symmOUDensity N s μ₀ c` at `t > 0`. -/
theorem hasDerivAt_symmOUDensity_t {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    HasDerivAt (fun s ↦ symmOUDensity N s μ₀ c) (symmOUDensityDerivT N t μ₀ c) t := by
  let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)
  have ht2 : 0 < t / 2 := half_pos ht
  have hs0 : 0 < 1 - Real.exp (-(t / 2)) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht2)]
  set s₀ := 1 - Real.exp (-(t / 2))
  set M₀ := ouMatrixUpperBound N B₀ (t / 2)
  set K := M₀ * ((N : ℝ) * (N : ℝ) / s₀ ^ 2 * (1 + B₀ ^ 2) +
    (2 * (N : ℝ) / s₀ ^ 2) * symFrobSq c)
  have hmem : Set.Ioo (t / 2) (3 * t / 2) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun U ↦ ouMatrixDensity N s μ₀ (adSymCLM U c)) haar := by
    filter_upwards [hmem] with s hs
    exact ((contDiff_ouMatrixDensity hN (lt_trans ht2 hs.1) μ₀ hbd).continuous.comp
      (continuous_adSymCLM_apply c)).aestronglyMeasurable
  have hF_int : Integrable (fun U ↦ ouMatrixDensity N t μ₀ (adSymCLM U c)) haar :=
    integrable_ouMatrixDensity_haar hN ht μ₀ hbd c
  have hF'_meas : AEStronglyMeasurable
      (fun U ↦ ouMatrixDensityDerivT N t μ₀ (adSymCLM U c)) haar :=
    ((measurable_ouMatrixDensityDerivT hN ht μ₀ hbd).comp
      (continuous_adSymCLM_apply c).measurable).aestronglyMeasurable
  have hbound : ∀ U : Matrix.unitaryGroup (Fin N) ℝ, ∀ s ∈ Set.Ioo (t / 2) (3 * t / 2),
      ‖ouMatrixDensityDerivT N s μ₀ (adSymCLM U c)‖ ≤ K := by
    intro U s hs_mem
    have hs_pos : 0 < s := lt_trans ht2 hs_mem.1
    have hse : s₀ ≤ 1 - Real.exp (-s) := by
      have : Real.exp (-s) ≤ Real.exp (-(t / 2)) := Real.exp_le_exp.mpr (by linarith [hs_mem.1])
      linarith
    have hM_le : ouMatrixDensity N s μ₀ (adSymCLM U c) ≤ M₀ :=
      (ouMatrixDensity_le hN hs_pos μ₀ hbd _).trans
        (ouMatrixUpperBound_anti ht2 hs_mem.1.le N B₀)
    have h1 := abs_ouMatrixDensityDerivT_le hN hs_pos μ₀ hbd (adSymCLM U c)
    rw [symFrobSq_adSymCLM] at h1
    rw [Real.norm_eq_abs]
    refine h1.trans ?_
    have hinv : 1 / (1 - Real.exp (-s)) ^ 2 ≤ 1 / s₀ ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hs0)
        (pow_le_pow_left₀ hs0.le hse 2)
    have hfac : (N : ℝ) * (N : ℝ) / (1 - Real.exp (-s)) ^ 2 * (1 + B₀ ^ 2) +
        (2 * (N : ℝ) / (1 - Real.exp (-s)) ^ 2) * symFrobSq c ≤
        (N : ℝ) * (N : ℝ) / s₀ ^ 2 * (1 + B₀ ^ 2) +
          (2 * (N : ℝ) / s₀ ^ 2) * symFrobSq c := by
      refine add_le_add ?_ ?_
      · calc (N : ℝ) * (N : ℝ) / (1 - Real.exp (-s)) ^ 2 * (1 + B₀ ^ 2)
            = ((N : ℝ) * (N : ℝ) * (1 + B₀ ^ 2)) * (1 / (1 - Real.exp (-s)) ^ 2) := by ring
          _ ≤ ((N : ℝ) * (N : ℝ) * (1 + B₀ ^ 2)) * (1 / s₀ ^ 2) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (N : ℝ) * (N : ℝ) / s₀ ^ 2 * (1 + B₀ ^ 2) := by ring
      · calc (2 * (N : ℝ) / (1 - Real.exp (-s)) ^ 2) * symFrobSq c
            = (2 * (N : ℝ) * symFrobSq c) * (1 / (1 - Real.exp (-s)) ^ 2) := by ring
          _ ≤ (2 * (N : ℝ) * symFrobSq c) * (1 / s₀ ^ 2) :=
              mul_le_mul_of_nonneg_left hinv (mul_nonneg (by positivity) (symFrobSq_nonneg c))
          _ = (2 * (N : ℝ) / s₀ ^ 2) * symFrobSq c := by ring
    exact mul_le_mul hM_le hfac (by
      have := symFrobSq_nonneg c; positivity) (ouMatrixUpperBound_pos ht2 N B₀).le
  have hdiff : ∀ U : Matrix.unitaryGroup (Fin N) ℝ, ∀ s ∈ Set.Ioo (t / 2) (3 * t / 2),
      HasDerivAt (fun r ↦ ouMatrixDensity N r μ₀ (adSymCLM U c))
        (ouMatrixDensityDerivT N s μ₀ (adSymCLM U c)) s := fun U s hs_mem ↦
    hasDerivAt_ouMatrixDensity_t hN (lt_trans ht2 hs_mem.1) μ₀ hbd (adSymCLM U c)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hmem hF_meas hF_int hF'_meas
    (ae_of_all _ hbound) (integrable_const K) (ae_of_all _ hdiff)).2

/-- `O(N)`-invariant upper bound on `|symmOUDensityDerivT N t μ₀ c|`. -/
theorem abs_symmOUDensityDerivT_le {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    |symmOUDensityDerivT N t μ₀ c| ≤
      symmOUDensity N t μ₀ c *
        ((N : ℝ) * (N : ℝ) / (1 - Real.exp (-t)) ^ 2 * (1 + B₀ ^ 2) +
          (2 * (N : ℝ) / (1 - Real.exp (-t)) ^ 2) * symFrobSq c) := by
  let haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℝ)
  set C := (N : ℝ) * (N : ℝ) / (1 - Real.exp (-t)) ^ 2 * (1 + B₀ ^ 2) +
    (2 * (N : ℝ) / (1 - Real.exp (-t)) ^ 2) * symFrobSq c
  have hC_nn : 0 ≤ C := by have := symFrobSq_nonneg c; positivity
  have hint_p := integrable_ouMatrixDensity_haar hN ht μ₀ hbd c
  have hmeas_d : AEStronglyMeasurable
      (fun U ↦ ouMatrixDensityDerivT N t μ₀ (adSymCLM U c)) haar :=
    ((measurable_ouMatrixDensityDerivT hN ht μ₀ hbd).comp
      (continuous_adSymCLM_apply c).measurable).aestronglyMeasurable
  have hint_d : Integrable (fun U ↦ |ouMatrixDensityDerivT N t μ₀ (adSymCLM U c)|) haar := by
    refine (hint_p.mul_const C).mono' hmeas_d.norm (ae_of_all _ fun U ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have h := abs_ouMatrixDensityDerivT_le hN ht μ₀ hbd (adSymCLM U c)
    simpa only [symFrobSq_adSymCLM, C] using h
  rw [symmOUDensityDerivT_def, ← Real.norm_eq_abs]
  calc ‖∫ U, ouMatrixDensityDerivT N t μ₀ (adSymCLM U c) ∂haar‖
      ≤ ∫ U, ‖ouMatrixDensityDerivT N t μ₀ (adSymCLM U c)‖ ∂haar :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ U, ouMatrixDensity N t μ₀ (adSymCLM U c) * C ∂haar := by
        refine integral_mono hint_d (hint_p.mul_const C) fun U ↦ ?_
        rw [Real.norm_eq_abs]
        have h := abs_ouMatrixDensityDerivT_le hN ht μ₀ hbd (adSymCLM U c)
        simpa only [symFrobSq_adSymCLM, C] using h
    _ = symmOUDensity N t μ₀ c * C := by rw [integral_mul_const, ← symmOUDensity_def]


end ProbabilityTheory
