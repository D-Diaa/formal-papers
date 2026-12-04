module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Normed.Module.BanachMazur

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Lewis's Ellipsoid and Banach–Mazur Distance for Finite-Dimensional Subspaces of `Lᵖ`

For `1 < p < ∞` and any `d`-dimensional `𝕜`-subspace `E` of `MeasureTheory.Lp 𝕜 p μ`
(`𝕜 ∈ {ℝ, ℂ}`), **Lewis's theorem** (1978) constructs a continuous linear equivalence
`T : EuclideanSpace 𝕜 (Fin d) ≃L[𝕜] E` with `‖T‖ ≤ 1` and `‖T⁻¹‖ ≤ d ^ |1/2 - 1/p|`,
improving John's `√d` bound for `1 < p < ∞`. Combined with John's maximal-volume ellipsoid
theorem at `p = 1, ∞` (where `|1/2 - 1/p| = 1/2`), every `d`-dimensional subspace `E` of
`Lp 𝕜 p μ` (`1 ≤ p ≤ ∞`) satisfies
`banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin d)) E ≤ d ^ |1/2 - 1/p|` and admits a realizing
contraction equivalence.

The proof maximizes `‖det (coordMatrix b f)‖` (where row `i` of `coordMatrix b f` holds the
coordinates of `f i` in a basis `b`) over `f : Fin d → E` subject to
`∫ (∑ k, ‖f_k‖²) ^ (p/2) dμ ≤ d ^ (p/2)`. Differentiating the normalized determinant
along `(I + t • M) f*` at `t = 0` yields the `Lᵖ`-orthogonality identity
`∫ (∑ k, ‖f*_k‖²) ^ (p/2 - 1) * (star (f*_i) * f*_j) dμ = d ^ (p/2 - 1) * δ_{ij}`,
from which Hölder's inequality and pointwise Cauchy–Schwarz yield the sharp bounds for both
`2 ≤ p` and `1 < p < 2`.

## Main declarations

* `MeasureTheory.Lp.exists_lewis_equivalence`: Lewis's ellipsoid theorem for `1 < p < ∞`.
* `MeasureTheory.Lp.banachMazurDist_euclideanSpace_submodule_le`: unified bound
  `banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin d)) E ≤ d ^ |1/2 - p⁻¹.toReal|`
  (`1 ≤ p ≤ ∞`).
* `MeasureTheory.Lp.exists_banachMazur_equivalence_le_rpow`: realizing equivalence
  (`1 ≤ p ≤ ∞`).
* `MeasureTheory.Lp.abs_half_sub_inv_toReal_lt_half`: `|1/2 - p⁻¹.toReal| < 1/2` (`1 < p < ∞`).
* `MeasureTheory.Lp.banachMazurDist_euclideanSpace_line_eq_one`,
  `MeasureTheory.Lp.banachMazurDist_euclideanSpace_fin_two_count_one`: `d = 1` Euclidean
  characterization and `d = 2` sharpness example in `Lp ℝ 1 Measure.count`.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped BigOperators ComplexConjugate ENNReal Matrix Topology

namespace MeasureTheory.Lp

section TupleSqNorm

variable {𝕜 Ω : Type*} [NormedAddCommGroup 𝕜]

private noncomputable def tupleSqNorm {d : ℕ} (g : Fin d → Ω → 𝕜) (ω : Ω) : ℝ :=
  ∑ k : Fin d, ‖g k ω‖ ^ 2

private theorem tupleSqNorm_nonneg {d : ℕ} (g : Fin d → Ω → 𝕜) (ω : Ω) :
    0 ≤ tupleSqNorm g ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem tupleSqNorm_rpow_le_sum_rpow {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 0 < q)
    (g : Fin d → Ω → 𝕜) (ω : Ω) :
    tupleSqNorm g ω ^ (q / 2) ≤ (d : ℝ) ^ (q / 2) * ∑ k : Fin d, ‖g k ω‖ ^ q := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨k₀, -, hk₀⟩ :=
    Finset.exists_max_image Finset.univ (fun k : Fin d ↦ ‖g k ω‖) Finset.univ_nonempty
  have hS : tupleSqNorm g ω ≤ (d : ℝ) * ‖g k₀ ω‖ ^ 2 :=
    (Finset.sum_le_sum fun k _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hk₀ k (Finset.mem_univ k)) 2).trans_eq (by simp)
  have hpow := Real.rpow_le_rpow (tupleSqNorm_nonneg g ω) hS (by positivity : 0 ≤ q / 2)
  rw [Real.mul_rpow (Nat.cast_nonneg d) (sq_nonneg _), ← Real.rpow_natCast ‖g k₀ ω‖ 2,
    ← Real.rpow_mul (norm_nonneg _), show (↑(2 : ℕ) : ℝ) * (q / 2) = q by ring] at hpow
  exact hpow.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun k _ ↦ Real.rpow_nonneg (norm_nonneg (g k ω)) q) (Finset.mem_univ k₀))
    (Real.rpow_nonneg (Nat.cast_nonneg d) _))

end TupleSqNorm

section LewisHelpers

variable {𝕜 Ω : Type*} [RCLike 𝕜] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private noncomputable def coordMatrix {E : Type*} [AddCommGroup E] [Module 𝕜 E] {d : ℕ}
    (b : Basis (Fin d) 𝕜 E) (f : Fin d → E) : Matrix (Fin d) (Fin d) 𝕜 :=
  fun i j ↦ b.repr (f i) j

private noncomputable def coordMatrixCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {d : ℕ} (b : Basis (Fin d) 𝕜 E) :
    (Fin d → E) →L[𝕜] (Fin d → Fin d → 𝕜) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f i j ↦ coordMatrix b f i j
      map_add' := fun f g ↦ by ext i j; simp [coordMatrix]
      map_smul' := fun c f ↦ by ext i j; simp [coordMatrix] }

private theorem coordMatrix_smul {E : Type*} [AddCommGroup E] [Module 𝕜 E] {d : ℕ}
    (b : Basis (Fin d) 𝕜 E) (c : 𝕜) (f : Fin d → E) :
    coordMatrix b (c • f) = c • coordMatrix b f := by ext i j; simp [coordMatrix]

private theorem coordMatrix_mulVec {E : Type*} [AddCommGroup E] [Module 𝕜 E] {d : ℕ}
    (b : Basis (Fin d) 𝕜 E) (A : Matrix (Fin d) (Fin d) 𝕜) (f : Fin d → E) :
    coordMatrix b (fun i ↦ ∑ k, A i k • f k) = A * coordMatrix b f := by
  ext i j; simp [coordMatrix, Matrix.mul_apply, map_sum, map_smul]

private theorem coordMatrix_self {E : Type*} [AddCommGroup E] [Module 𝕜 E] {d : ℕ}
    (b : Basis (Fin d) 𝕜 E) : coordMatrix b b = 1 := by
  ext i j; simp [coordMatrix, Matrix.one_apply, Finsupp.single_apply]

private theorem aestronglyMeasurable_tupleSqNorm {d : ℕ} {g : Fin d → Ω → 𝕜}
    (hg : ∀ k, AEStronglyMeasurable (g k) μ) : AEStronglyMeasurable (tupleSqNorm g) μ :=
  Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ((hg k).norm).pow 2

private theorem integrable_tupleSqNorm_rpow {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {d : ℕ} (hd : 0 < d) (g : Fin d → Ω → 𝕜) (hg : ∀ k, MemLp (g k) p μ) :
    Integrable (fun ω ↦ tupleSqNorm g ω ^ (p.toReal / 2)) μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  refine Integrable.mono' (((integrable_finsetSum Finset.univ fun k _ ↦
      (hg k).integrable_norm_rpow hp0 hp_top)).const_mul ((d : ℝ) ^ (p.toReal / 2)))
    ((Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
      (aestronglyMeasurable_tupleSqNorm fun k ↦ (hg k).aestronglyMeasurable))
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (tupleSqNorm_nonneg g ω) (p.toReal / 2))]
  exact tupleSqNorm_rpow_le_sum_rpow hd hq g ω

private theorem norm_sum_mul_le_norm_mul_rpow_tupleSqNorm {d : ℕ} (a : Fin d → 𝕜)
    (g : Fin d → Ω → 𝕜) (ω : Ω) : ‖∑ k : Fin d, a k * g k ω‖ ≤
      (∑ k : Fin d, ‖a k‖ ^ 2) ^ (1 / 2 : ℝ) * tupleSqNorm g ω ^ (1 / 2 : ℝ) := by
  calc ‖∑ k : Fin d, a k * g k ω‖
      ≤ ∑ k : Fin d, ‖a k‖ * ‖g k ω‖ := by
        simpa only [norm_mul] using norm_sum_le Finset.univ fun k ↦ a k * g k ω
    _ ≤ √(∑ k : Fin d, ‖a k‖ ^ 2) * √(tupleSqNorm g ω) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k ↦ ‖a k‖) (fun k ↦ ‖g k ω‖)
    _ = (∑ k : Fin d, ‖a k‖ ^ 2) ^ (1 / 2 : ℝ) * tupleSqNorm g ω ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

private theorem norm_sum_mul_le_eucl_rpow {d : ℕ} (a : EuclideanSpace 𝕜 (Fin d))
    (g : Fin d → Ω → 𝕜) (ω : Ω) :
    ‖∑ k : Fin d, a k * g k ω‖ ≤ ‖a‖ * tupleSqNorm g ω ^ (1 / 2 : ℝ) := by
  have h := norm_sum_mul_le_norm_mul_rpow_tupleSqNorm a g ω
  rwa [← EuclideanSpace.norm_sq_eq a, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg a)] at h

private theorem coeFn_sum_smul_ae {p : ℝ≥0∞}
    {E : Submodule 𝕜 (Lp 𝕜 p μ)} {d : ℕ} (c : Fin d → 𝕜) (f : Fin d → E) :
    ((∑ k, c k • f k : E) : Lp 𝕜 p μ) =ᵐ[μ]
      fun ω ↦ ∑ k, c k * ((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω := by
  have hsmul : ∀ k, (c k • (f k : Lp 𝕜 p μ) : Lp 𝕜 p μ) =ᵐ[μ]
      fun ω ↦ c k * ((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω := fun k ↦ by
    filter_upwards [Lp.coeFn_smul (c k) (f k : Lp 𝕜 p μ)] with ω hω; simpa [smul_eq_mul] using hω
  rw [Submodule.coe_sum]
  simp_rw [fun k ↦ (Submodule.coe_smul (c k) (f k) :
    ((c k • f k : E) : Lp 𝕜 p μ) = c k • (f k : Lp 𝕜 p μ))]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k ↦ c k • (f k : Lp 𝕜 p μ)),
    ae_all_iff.mpr hsmul] with ω h1 h2
  rw [h1]; exact Finset.sum_congr rfl fun k _ ↦ h2 k

private theorem memLp_and_integral_sum_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {E : Submodule 𝕜 (Lp 𝕜 p μ)} {d : ℕ} (f : Fin d → E)
    (a : EuclideanSpace 𝕜 (Fin d)) :
    MemLp (fun ω ↦ ∑ k, a k * ((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω) p μ ∧
      ∫ ω, ‖∑ k, a k * ((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω‖ ^ p.toReal ∂μ =
        ‖∑ k, a k • f k‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hFa := coeFn_sum_smul_ae a f
  refine ⟨(Lp.memLp ((∑ k, a k • f k : E) : Lp 𝕜 p μ)).ae_eq hFa, ?_⟩
  change _ = ‖((∑ k, a k • f k : E) : Lp 𝕜 p μ)‖ ^ p.toReal
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top]
  exact integral_congr_ae (hFa.mono fun ω hω ↦ by dsimp only at hω; simp only [hω])

private theorem integrable_tupleSqNorm_rpow_sub_one_mul_star {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) {d : ℕ} (hd : 0 < d) (g : Fin d → Ω → 𝕜)
    (hg : ∀ k, MemLp (g k) p μ) (i j : Fin d) :
    Integrable (fun ω ↦ (RCLike.ofReal (tupleSqNorm g ω ^ (p.toReal / 2 - 1)) : 𝕜) *
      (star (g i ω) * g j ω)) μ := by
  have hSm := aestronglyMeasurable_tupleSqNorm fun k ↦ (hg k).aestronglyMeasurable
  have hpow : AEStronglyMeasurable (fun ω ↦ tupleSqNorm g ω ^ (p.toReal / 2 - 1)) μ :=
    ((measurable_id.pow_const _).comp_aemeasurable hSm.aemeasurable).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun ω ↦
      (RCLike.ofReal (tupleSqNorm g ω ^ (p.toReal / 2 - 1)) : 𝕜) *
        (star (g i ω) * g j ω)) μ :=
    ((RCLike.continuous_ofReal (K := 𝕜)).comp_aestronglyMeasurable hpow).mul
      ((continuous_star.comp_aestronglyMeasurable (hg i).aestronglyMeasurable).mul
        (hg j).aestronglyMeasurable)
  refine Integrable.mono' (integrable_tupleSqNorm_rpow hp hp_top hd g hg) hmeas
    (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (tupleSqNorm_nonneg g ω) _),
    norm_mul, norm_star]
  by_cases hS0 : tupleSqNorm g ω = 0
  · have hle : ‖g i ω‖ ^ 2 ≤ tupleSqNorm g ω :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖g k ω‖) (Finset.mem_univ i)
    have hgi0 : g i ω = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hS0 ▸ hle) (sq_nonneg _)))
    have hnz : ‖(0 : 𝕜)‖ = 0 := _root_.norm_zero
    rw [hS0, hgi0, hnz, zero_mul, mul_zero]; exact Real.rpow_nonneg le_rfl _
  · have hS_pos : 0 < tupleSqNorm g ω := lt_of_le_of_ne (tupleSqNorm_nonneg g ω) (Ne.symm hS0)
    have hle : ∀ r, ‖g r ω‖ ^ 2 ≤ tupleSqNorm g ω :=
      fun r ↦ Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖g k ω‖) (Finset.mem_univ r)
    have hij : ‖g i ω‖ * ‖g j ω‖ ≤ tupleSqNorm g ω := by
      have hsq : (‖g i ω‖ * ‖g j ω‖) ^ 2 ≤ tupleSqNorm g ω ^ 2 := by
        rw [mul_pow, sq (tupleSqNorm g ω)]
        exact mul_le_mul (hle i) (hle j) (sq_nonneg _) (tupleSqNorm_nonneg g ω)
      exact (pow_le_pow_iff_left₀ (by positivity) (tupleSqNorm_nonneg g ω) two_ne_zero).1 hsq
    calc tupleSqNorm g ω ^ (p.toReal / 2 - 1) * (‖g i ω‖ * ‖g j ω‖)
        ≤ tupleSqNorm g ω ^ (p.toReal / 2 - 1) * tupleSqNorm g ω :=
          mul_le_mul_of_nonneg_left hij (Real.rpow_nonneg (tupleSqNorm_nonneg g ω) _)
      _ = tupleSqNorm g ω ^ (p.toReal / 2) := by
          conv_lhs => rhs; rw [← Real.rpow_one (tupleSqNorm g ω)]
          rw [← Real.rpow_add hS_pos]; congr 1; ring

private theorem integrable_tupleSqNorm_rpow_mul_norm_sq {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) {d : ℕ} (hd : 0 < d) (g : Fin d → Ω → 𝕜)
    (hg : ∀ k, MemLp (g k) p μ) (a : EuclideanSpace 𝕜 (Fin d))
    (hFa_mem : MemLp (fun ω ↦ ∑ k, a k * g k ω) p μ) :
    Integrable (fun ω ↦ tupleSqNorm g ω ^ (p.toReal / 2 - 1) * ‖∑ k, a k * g k ω‖ ^ 2) μ := by
  have hSm := aestronglyMeasurable_tupleSqNorm fun k ↦ (hg k).aestronglyMeasurable
  have hpow : AEStronglyMeasurable (fun ω ↦ tupleSqNorm g ω ^ (p.toReal / 2 - 1)) μ :=
    ((measurable_id.pow_const _).comp_aemeasurable hSm.aemeasurable).aestronglyMeasurable
  refine Integrable.mono' ((integrable_tupleSqNorm_rpow hp hp_top hd g hg).const_mul (‖a‖ ^ 2))
    (hpow.mul ((hFa_mem.aestronglyMeasurable.norm).pow 2)) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg (tupleSqNorm_nonneg g ω) _) (sq_nonneg _))]
  have hcs := norm_sum_mul_le_eucl_rpow a g ω
  have hsq : ‖∑ k, a k * g k ω‖ ^ 2 ≤ ‖a‖ ^ 2 * tupleSqNorm g ω := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rwa [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (tupleSqNorm_nonneg g ω)] at h
  by_cases hS0 : tupleSqNorm g ω = 0
  · have hF0 : ‖∑ k, a k * g k ω‖ = 0 := le_antisymm (by simpa [hS0] using hcs) (norm_nonneg _)
    rw [hS0, hF0, sq, mul_zero, mul_zero]
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg le_rfl _)
  · have hS_pos : 0 < tupleSqNorm g ω := lt_of_le_of_ne (tupleSqNorm_nonneg g ω) (Ne.symm hS0)
    calc tupleSqNorm g ω ^ (p.toReal / 2 - 1) * ‖∑ k, a k * g k ω‖ ^ 2
        ≤ tupleSqNorm g ω ^ (p.toReal / 2 - 1) * (‖a‖ ^ 2 * tupleSqNorm g ω) :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (tupleSqNorm_nonneg g ω) _)
      _ = ‖a‖ ^ 2 * (tupleSqNorm g ω ^ (p.toReal / 2 - 1) * tupleSqNorm g ω ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = ‖a‖ ^ 2 * tupleSqNorm g ω ^ (p.toReal / 2) := by
          rw [← Real.rpow_add hS_pos]; congr 2; ring

private noncomputable def lewisEnergy {p : ℝ≥0∞}
    {E : Submodule 𝕜 (Lp 𝕜 p μ)} {d : ℕ} (f : Fin d → E) : ℝ :=
  ∫ ω, tupleSqNorm (fun k ↦ ((f k : Lp 𝕜 p μ) : Ω → 𝕜)) ω ^ (p.toReal / 2) ∂μ

private theorem lewisEnergy_eq_of_ae_eq {p : ℝ≥0∞}
    {E : Submodule 𝕜 (Lp 𝕜 p μ)} {d : ℕ} (f : Fin d → E) (g : Fin d → Ω → 𝕜)
    (hfg : ∀ k, ((f k : Lp 𝕜 p μ) : Ω → 𝕜) =ᵐ[μ] g k) :
    lewisEnergy f = ∫ ω, tupleSqNorm g ω ^ (p.toReal / 2) ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr hfg] with ω hω
  simp only [tupleSqNorm, hω]

private theorem lewisEnergy_smul {p : ℝ≥0∞}
    {E : Submodule 𝕜 (Lp 𝕜 p μ)} {d : ℕ} (c : 𝕜) (f : Fin d → E) :
    lewisEnergy (c • f) = ‖c‖ ^ p.toReal * lewisEnergy f := by
  have hae : ∀ k, (((c • f) k : Lp 𝕜 p μ) : Ω → 𝕜) =ᵐ[μ]
      fun ω ↦ c * ((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω := fun k ↦ by
    filter_upwards [Lp.coeFn_smul c (f k : Lp 𝕜 p μ)] with ω hω; simpa [smul_eq_mul] using hω
  rw [lewisEnergy_eq_of_ae_eq (c • f) _ hae]
  have hpt : ∀ ω, tupleSqNorm (fun k ω ↦ c * ((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω) ω ^
      (p.toReal / 2) = ‖c‖ ^ p.toReal * tupleSqNorm
        (fun k ↦ ((f k : Lp 𝕜 p μ) : Ω → 𝕜)) ω ^ (p.toReal / 2) := fun ω ↦ by
    have hsq : tupleSqNorm (fun k ω ↦ c * ((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω) ω =
        ‖c‖ ^ 2 * tupleSqNorm (fun k ↦ ((f k : Lp 𝕜 p μ) : Ω → 𝕜)) ω := by
      simp only [tupleSqNorm, norm_mul, mul_pow, Finset.mul_sum]
    rw [hsq, Real.mul_rpow (sq_nonneg _) (tupleSqNorm_nonneg _ ω), ← Real.rpow_natCast ‖c‖ 2,
      ← Real.rpow_mul (norm_nonneg c), show ((2 : ℕ) : ℝ) * (p.toReal / 2) = p.toReal by ring]
  simp_rw [hpt]; exact integral_const_mul _ _

private theorem norm_rpow_le_lewisEnergy {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {E : Submodule 𝕜 (Lp 𝕜 p μ)} {d : ℕ} (hd : 0 < d)
    (f : Fin d → E) (k : Fin d) : ‖f k‖ ^ p.toReal ≤ lewisEnergy f := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have h1 := (Lp.memLp (f k : Lp 𝕜 p μ)).integrable_norm_rpow hp0 hp_top
  have h2 := integrable_tupleSqNorm_rpow hp hp_top hd
    (fun j ↦ ((f j : Lp 𝕜 p μ) : Ω → 𝕜)) fun j ↦ Lp.memLp (f j : Lp 𝕜 p μ)
  change ‖(f k : Lp 𝕜 p μ)‖ ^ p.toReal ≤ _
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (f k : Lp 𝕜 p μ)]
  refine integral_mono h1 h2 fun ω ↦ ?_
  have hsq : ‖((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω‖ ^ 2 ≤
      tupleSqNorm (fun j ↦ ((f j : Lp 𝕜 p μ) : Ω → 𝕜)) ω :=
    Finset.single_le_sum (f := fun j ↦ ‖((f j : Lp 𝕜 p μ) : Ω → 𝕜) ω‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
  calc ‖((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω‖ ^ p.toReal
      = (‖((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω‖ ^ 2) ^ (p.toReal / 2) := by
        rw [← Real.rpow_natCast (‖_‖) 2, ← Real.rpow_mul (norm_nonneg _),
          show ((2 : ℕ) : ℝ) * (p.toReal / 2) = p.toReal by ring]
    _ ≤ tupleSqNorm (fun j ↦ ((f j : Lp 𝕜 p μ) : Ω → 𝕜)) ω ^ (p.toReal / 2) :=
        Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity)

private theorem lewisEnergy_pos {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {E : Submodule 𝕜 (Lp 𝕜 p μ)} {d : ℕ} (hd : 0 < d) {f : Fin d → E} (hf : f ≠ 0) :
    0 < lewisEnergy f := by
  obtain ⟨k, hk⟩ : ∃ k, f k ≠ 0 := by by_contra! h; exact hf (funext h)
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (norm_pos_iff.mpr hk) _)
    (norm_rpow_le_lewisEnergy hp hp_top hd f k)

private theorem continuous_lewisEnergy {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {E : Submodule 𝕜 (Lp 𝕜 p μ)} [FiniteDimensional 𝕜 E] {d : ℕ}
    (hd : 0 < d) (b : Basis (Fin d) 𝕜 E) :
    Continuous (lewisEnergy (𝕜 := 𝕜) (μ := μ) (p := p) (E := E) (d := d)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let e : Fin d → Ω → 𝕜 := fun j ω ↦ ((b j : Lp 𝕜 p μ) : Ω → 𝕜) ω
  let Ψ : (Fin d → Fin d → 𝕜) → ℝ := fun A ↦
    ∫ ω, tupleSqNorm (fun i ω ↦ ∑ j, A i j * e j ω) ω ^ (p.toReal / 2) ∂μ
  rw [show (lewisEnergy (𝕜 := 𝕜) (μ := μ) (p := p) (E := E) (d := d)) =
      Ψ ∘ coordMatrixCLM b from
    funext fun f ↦ lewisEnergy_eq_of_ae_eq f _ fun i ↦ by
      rw [← b.sum_repr (f i)]; exact coeFn_sum_smul_ae (fun j ↦ coordMatrix b f i j) b]
  refine Continuous.comp (continuous_iff_continuousAt.2 fun A₀ ↦ ?_)
    (coordMatrixCLM b).continuous
  let R : ℝ := ‖A₀‖ + 1
  let C : ℝ := (d : ℝ) ^ (p.toReal / 2) * (d : ℝ) * ((d : ℝ) * R) ^ p.toReal
  refine continuousAt_of_dominated ?_ ?_
    ((integrable_finsetSum Finset.univ fun j _ ↦
      (Lp.memLp (b j : Lp 𝕜 p μ)).integrable_norm_rpow hp0 hp_top).const_mul C) ?_
  · refine Eventually.of_forall fun A ↦
      (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
        (aestronglyMeasurable_tupleSqNorm (𝕜 := 𝕜) (μ := μ) fun i ↦
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            (Lp.aestronglyMeasurable (b j : Lp 𝕜 p μ)).const_mul (A i j))
  · filter_upwards [ball_mem_nhds A₀ one_pos] with A hA
    refine Eventually.of_forall fun ω ↦ ?_
    have hR : 0 ≤ R := by positivity
    have hA_norm : ∀ i j, ‖A i j‖ ≤ R := fun i j ↦ by
      have hij : ‖A i j - A₀ i j‖ < 1 := ((norm_le_pi_norm (A i - A₀ i) j).trans
        (norm_le_pi_norm (A - A₀) i)).trans_lt (mem_ball_iff_norm.mp hA)
      have hA0 : ‖A₀ i j‖ ≤ ‖A₀‖ :=
        (norm_le_pi_norm (A₀ i) j).trans (norm_le_pi_norm A₀ i)
      linarith [norm_sub_norm_le (A i j) (A₀ i j)]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (tupleSqNorm_nonneg _ ω) (p.toReal / 2))]
    refine (tupleSqNorm_rpow_le_sum_rpow hd hq (fun i ω ↦ ∑ j, A i j * e j ω) ω).trans ?_
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_max_image Finset.univ (fun j : Fin d ↦ ‖e j ω‖) Finset.univ_nonempty
    have hmax : ∑ j : Fin d, ‖e j ω‖ ≤ (d : ℝ) * ‖e j₀ ω‖ :=
      (Finset.sum_le_sum fun j _ ↦ hj₀ j (Finset.mem_univ j)).trans_eq (by simp)
    have hrow : ∀ i, ‖∑ j : Fin d, A i j * e j ω‖ ^ p.toReal ≤
        ((d : ℝ) * R) ^ p.toReal * ∑ j : Fin d, ‖e j ω‖ ^ p.toReal := fun i ↦ by
      have hsum_le : ‖∑ j : Fin d, A i j * e j ω‖ ≤ R * ∑ j : Fin d, ‖e j ω‖ :=
        (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA_norm i j) (norm_nonneg _)).trans_eq
          (Finset.mul_sum _ _ _).symm
      calc ‖∑ j : Fin d, A i j * e j ω‖ ^ p.toReal
          ≤ (((d : ℝ) * R) * ‖e j₀ ω‖) ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) (hsum_le.trans (by nlinarith [hmax, hR])) hq.le
        _ = ((d : ℝ) * R) ^ p.toReal * ‖e j₀ ω‖ ^ p.toReal :=
            Real.mul_rpow (by positivity) (norm_nonneg _)
        _ ≤ ((d : ℝ) * R) ^ p.toReal * ∑ j : Fin d, ‖e j ω‖ ^ p.toReal :=
            mul_le_mul_of_nonneg_left (Finset.single_le_sum
              (fun j _ ↦ Real.rpow_nonneg (norm_nonneg (e j ω)) _) (Finset.mem_univ j₀))
              (Real.rpow_nonneg (by positivity) _)
    calc (d : ℝ) ^ (p.toReal / 2) * ∑ i : Fin d, ‖∑ j, A i j * e j ω‖ ^ p.toReal
        ≤ (d : ℝ) ^ (p.toReal / 2) *
            ∑ _i : Fin d, (((d : ℝ) * R) ^ p.toReal * ∑ j : Fin d, ‖e j ω‖ ^ p.toReal) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow i) (by positivity)
      _ = C * ∑ j : Fin d, ‖e j ω‖ ^ p.toReal := by simp [C, mul_assoc]
  · refine Eventually.of_forall fun ω ↦ Continuous.continuousAt ?_
    unfold tupleSqNorm
    refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (by positivity))
    exact continuous_finsetSum Finset.univ fun i _ ↦ (continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp (continuous_apply i)).mul continuous_const).norm.pow 2

private theorem exists_max_lewisEnergy_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {E : Submodule 𝕜 (Lp 𝕜 p μ)} [FiniteDimensional 𝕜 E] {d : ℕ}
    (hd : 0 < d) (b : Basis (Fin d) 𝕜 E) :
    ∃ f : Fin d → E, (coordMatrix b f).det ≠ 0 ∧
      lewisEnergy f = (d : ℝ) ^ (p.toReal / 2) ∧
      ∀ g : Fin d → E, lewisEnergy g ≤ (d : ℝ) ^ (p.toReal / 2) →
        ‖(coordMatrix b g).det‖ ≤ ‖(coordMatrix b f).det‖ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
  let B : ℝ := (d : ℝ) ^ (p.toReal / 2)
  have hB : 0 < B := Real.rpow_pos_of_pos (Nat.cast_pos.2 hd) _
  let K : Set (Fin d → E) := {f | lewisEnergy f ≤ B}
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin d → E)]
    refine ⟨√(d : ℝ), fun f hf ↦ ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro k
    calc ‖f k‖ = (‖f k‖ ^ p.toReal) ^ p.toReal⁻¹ :=
          (Real.rpow_rpow_inv (norm_nonneg _) hq.ne').symm
      _ ≤ B ^ p.toReal⁻¹ := Real.rpow_le_rpow (by positivity)
          ((norm_rpow_le_lewisEnergy hp hp_top hd f k).trans hf) (inv_nonneg.2 hq.le)
      _ = √(d : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg d), Real.sqrt_eq_rpow]
          congr 1; field_simp [hq.ne']
  have : ProperSpace (Fin d → E) := FiniteDimensional.proper_rclike 𝕜 _
  have hK_compact : IsCompact K := isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_lewisEnergy hp hp_top hd b) continuous_const) hK_bdd
  have hb_ne : (b : Fin d → E) ≠ 0 := fun h ↦ b.ne_zero ⟨0, hd⟩ (congrFun h ⟨0, hd⟩)
  have hEb_pos : 0 < lewisEnergy (b : Fin d → E) := lewisEnergy_pos hp hp_top hd hb_ne
  let c₀ : ℝ := (B / lewisEnergy (b : Fin d → E)) ^ p.toReal⁻¹
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (div_pos hB hEb_pos) _
  let f₀ : Fin d → E := (c₀ : 𝕜) • (b : Fin d → E)
  have hf₀_mem : f₀ ∈ K := by
    change lewisEnergy f₀ ≤ B
    rw [lewisEnergy_smul (c₀ : 𝕜) (b : Fin d → E), RCLike.norm_ofReal, abs_of_pos hc₀_pos,
      Real.rpow_inv_rpow (div_pos hB hEb_pos).le hq.ne', div_mul_cancel₀ _ hEb_pos.ne']
  obtain ⟨f, hfK, hfmax⟩ := hK_compact.exists_isMaxOn ⟨f₀, hf₀_mem⟩
    (((continuous_id.matrix_det).comp (coordMatrixCLM b).continuous).norm.continuousOn)
  have hdet_pos : 0 < ‖(coordMatrix b f).det‖ := by
    have hf₀_det : ‖(coordMatrix b f₀).det‖ = c₀ ^ d := by
      dsimp [f₀]; rw [coordMatrix_smul, coordMatrix_self, Matrix.det_smul, Matrix.det_one,
        mul_one, norm_pow, RCLike.norm_ofReal, abs_of_pos hc₀_pos, Fintype.card_fin]
    exact lt_of_lt_of_le (pow_pos hc₀_pos d) (hf₀_det ▸ hfmax hf₀_mem)
  have hdet_ne : (coordMatrix b f).det ≠ 0 := norm_pos_iff.mp hdet_pos
  have hf_ne : f ≠ 0 := fun h ↦ hdet_ne <| by
    have hmat0 : coordMatrix b f = 0 := by ext i j; simp [coordMatrix, h]
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    rw [hmat0, Matrix.det_zero]
  have hEf_pos : 0 < lewisEnergy f := lewisEnergy_pos hp hp_top hd hf_ne
  have hEf_eq : lewisEnergy f = B := by
    refine le_antisymm hfK (not_lt.1 fun hlt ↦ ?_)
    let α : ℝ := (B / lewisEnergy f) ^ p.toReal⁻¹
    have hα1 : 1 < α := by
      rw [← Real.one_rpow p.toReal⁻¹]
      exact Real.rpow_lt_rpow zero_le_one ((one_lt_div hEf_pos).2 hlt) (inv_pos.2 hq)
    let f₁ : Fin d → E := (α : 𝕜) • f
    have hf₁_mem : f₁ ∈ K := by
      change lewisEnergy f₁ ≤ B
      rw [lewisEnergy_smul (α : 𝕜) f, RCLike.norm_ofReal, abs_of_pos (one_pos.trans hα1),
        Real.rpow_inv_rpow (div_pos hB hEf_pos).le hq.ne', div_mul_cancel₀ _ hEf_pos.ne']
    have hdet₁ : ‖(coordMatrix b f₁).det‖ = α ^ d * ‖(coordMatrix b f).det‖ := by
      dsimp [f₁]; rw [coordMatrix_smul, Matrix.det_smul, norm_mul, norm_pow, RCLike.norm_ofReal,
        abs_of_pos (one_pos.trans hα1), Fintype.card_fin]
    exact (lt_mul_of_one_lt_left hdet_pos (one_lt_pow₀ hα1 hd.ne')).not_ge
      (hdet₁ ▸ hfmax hf₁_mem)
  exact ⟨f, hdet_ne, hEf_eq, fun g hg ↦ hfmax hg⟩

end LewisHelpers

section LewisOptimality

variable {𝕜 Ω : Type*} [RCLike 𝕜] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private theorem hasDerivAt_det_one_add_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) 𝕜) :
    HasDerivAt (fun t : ℝ ↦ (1 + (t : 𝕜) • M).det) M.trace 0 := by
  let P : Polynomial 𝕜 :=
    (Matrix.det (1 + (Polynomial.X : Polynomial 𝕜) • M.map Polynomial.C)).divX.divX
  rw [show (fun t : ℝ ↦ (1 + (t : 𝕜) • M).det) =
    fun t : ℝ ↦ 1 + M.trace * (t : 𝕜) + P.eval (t : 𝕜) * (t : 𝕜) ^ 2 from
    funext fun t ↦ Matrix.det_one_add_smul (t : 𝕜) M]
  have ht : HasDerivAt (fun t : ℝ ↦ (t : 𝕜)) 1 0 := by
    simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt
  have h12 : HasDerivAt (fun t : ℝ ↦ 1 + M.trace * (t : 𝕜)) M.trace 0 := by
    simpa using (ht.const_mul M.trace).const_add (1 : 𝕜)
  have h3 : HasDerivAt (fun t : ℝ ↦ P.eval (t : 𝕜) * (t : 𝕜) ^ 2) 0 0 := by
    rw [hasDerivAt_iff_tendsto]
    have hP_cont : ContinuousAt (fun t : ℝ ↦ P.eval (t : 𝕜)) 0 :=
      (P.hasDerivAt (0 : 𝕜)).continuousAt.comp_of_eq
        (RCLike.continuous_ofReal (K := 𝕜)).continuousAt RCLike.ofReal_zero
    have hlim : Tendsto (fun t : ℝ ↦ ‖P.eval (t : 𝕜)‖ * |t|) (𝓝 0) (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using
        hP_cont.norm.tendsto.mul continuous_abs.continuousAt.tendsto
    refine hlim.congr fun t ↦ ?_
    by_cases ht0 : t = 0
    · subst ht0; simp
    · simp only [sub_zero, RCLike.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, smul_zero, Real.norm_eq_abs, norm_mul, norm_pow, RCLike.norm_ofReal]
      field_simp [abs_ne_zero.mpr ht0]
  convert h12.add h3 using 1; ring

private theorem hasDerivAt_norm_sq_det_one_add_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) 𝕜) :
    HasDerivAt (fun t : ℝ ↦ ‖(1 + (t : 𝕜) • M).det‖ ^ 2) (2 * RCLike.re M.trace) 0 := by
  have hdet := hasDerivAt_det_one_add_smul (𝕜 := 𝕜) M
  rw [show (fun t : ℝ ↦ ‖(1 + (t : 𝕜) • M).det‖ ^ 2) = fun t : ℝ ↦
      RCLike.re (1 + (t : 𝕜) • M).det ^ 2 + RCLike.im (1 + (t : 𝕜) • M).det ^ 2 from
    funext fun t ↦ by rw [RCLike.norm_sq_eq_def, sq, sq]]
  have hre : HasDerivAt (fun t : ℝ ↦ RCLike.re (1 + (t : 𝕜) • M).det) (RCLike.re M.trace) 0 := by
    simpa [Function.comp_def] using (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt 0 hdet
  have him : HasDerivAt (fun t : ℝ ↦ RCLike.im (1 + (t : 𝕜) • M).det) (RCLike.im M.trace) 0 := by
    simpa [Function.comp_def] using (RCLike.imCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt 0 hdet
  convert (hre.pow 2).add (him.pow 2) using 1
  simp only [RCLike.ofReal_zero, zero_smul, add_zero, Matrix.det_one, RCLike.one_re, RCLike.one_im]
  ring

private theorem norm_perturb_deriv_le {d : ℕ} {q : ℝ} (hq : 1 < q)
    (M : Matrix (Fin d) (Fin d) 𝕜) (g : Fin d → Ω → 𝕜) {t : ℝ} (ht1 : ‖t‖ ≤ 1) (ω : Ω) :
    let h : Fin d → Ω → 𝕜 := fun i ω ↦ ∑ j, M i j * g j ω
    let u : Fin d → Ω → 𝕜 := fun i ω ↦ g i ω + (t : 𝕜) * h i ω
    let C_M : ℝ := ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2
    ‖q * (tupleSqNorm u ω ^ (q / 2 - 1) * RCLike.re (∑ k, star (u k ω) * h k ω))‖ ≤
      q * (2 * (1 + C_M)) ^ ((q - 1) / 2) * C_M ^ (1 / 2 : ℝ) * tupleSqNorm g ω ^ (q / 2) := by
  intro h u C_M
  have hC_M : 0 ≤ C_M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hH_le : tupleSqNorm h ω ≤ C_M * tupleSqNorm g ω := by
    unfold tupleSqNorm
    calc ∑ i : Fin d, ‖∑ j : Fin d, M i j * g j ω‖ ^ 2
        ≤ ∑ i : Fin d, (∑ j : Fin d, ‖M i j‖ ^ 2) * tupleSqNorm g ω :=
          Finset.sum_le_sum fun i _ ↦ by
            have hsq := pow_le_pow_left₀ (norm_nonneg _)
              (norm_sum_mul_le_norm_mul_rpow_tupleSqNorm (M i) g ω) 2
            rwa [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              Real.sq_sqrt (tupleSqNorm_nonneg g ω)] at hsq
      _ = C_M * tupleSqNorm g ω := by rw [← Finset.sum_mul]
  by_cases hS0 : tupleSqNorm u ω = 0
  · have hu0 : ∀ k, u k ω = 0 := fun k ↦ by
      have hle : ‖u k ω‖ ^ 2 ≤ tupleSqNorm u ω :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j ω‖) (Finset.mem_univ k)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hS0 ▸ hle) (sq_nonneg _)))
    have hnz : ‖(0 : ℝ)‖ = 0 := _root_.norm_zero
    simp only [hu0, star_zero, zero_mul, Finset.sum_const_zero, map_zero, mul_zero]
    rw [hnz]
    exact mul_nonneg (mul_nonneg (mul_nonneg (zero_lt_one.trans hq).le
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hC_M _))
      (Real.rpow_nonneg (tupleSqNorm_nonneg g ω) _)
  · have hS_pos : 0 < tupleSqNorm u ω := lt_of_le_of_ne (tupleSqNorm_nonneg u ω) (Ne.symm hS0)
    have hre_le : |RCLike.re (∑ k, star (u k ω) * h k ω)| ≤
        tupleSqNorm u ω ^ (1 / 2 : ℝ) * tupleSqNorm h ω ^ (1 / 2 : ℝ) := by
      have h1 : |RCLike.re (∑ k, star (u k ω) * h k ω)| ≤ ∑ k, ‖u k ω‖ * ‖h k ω‖ :=
        (RCLike.abs_re_le_norm _).trans <| by
          simpa only [norm_mul, norm_star] using
            norm_sum_le Finset.univ fun k ↦ star (u k ω) * h k ω
      have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k ↦ ‖u k ω‖) (fun k ↦ ‖h k ω‖)
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow] at h2
      exact h1.trans h2
    have hS_le : tupleSqNorm u ω ≤ 2 * (1 + C_M) * tupleSqNorm g ω := by
      have hstep : tupleSqNorm u ω ≤ 2 * (tupleSqNorm g ω + tupleSqNorm h ω) := by
        unfold tupleSqNorm
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have htri : ‖g k ω + (t : 𝕜) * h k ω‖ ≤ ‖g k ω‖ + ‖h k ω‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, RCLike.norm_ofReal]
          have ht_abs : |t| ≤ 1 := by simpa [Real.norm_eq_abs] using ht1
          linarith [mul_le_mul_of_nonneg_right ht_abs (norm_nonneg (h k ω))]
        calc ‖u k ω‖ ^ 2
            ≤ (‖g k ω‖ + ‖h k ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ 2 * (‖g k ω‖ ^ 2 + ‖h k ω‖ ^ 2) := by
              nlinarith [sq_nonneg (‖g k ω‖ - ‖h k ω‖)]
      linarith
    have h_norm :
        ‖q * (tupleSqNorm u ω ^ (q / 2 - 1) * RCLike.re (∑ k, star (u k ω) * h k ω))‖ ≤
          q * tupleSqNorm u ω ^ ((q - 1) / 2) * tupleSqNorm h ω ^ (1 / 2 : ℝ) := by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (zero_lt_one.trans hq),
        abs_of_nonneg (Real.rpow_nonneg (tupleSqNorm_nonneg u ω) _)]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hre_le (Real.rpow_nonneg (tupleSqNorm_nonneg u ω) (q / 2 - 1)))
        (zero_lt_one.trans hq).le
      refine hmul.trans_eq ?_
      rw [← mul_assoc, ← mul_assoc, mul_assoc q, ← Real.rpow_add hS_pos]; congr 3; ring
    calc ‖q * (tupleSqNorm u ω ^ (q / 2 - 1) * RCLike.re (∑ k, star (u k ω) * h k ω))‖
        ≤ q * (2 * (1 + C_M) * tupleSqNorm g ω) ^ ((q - 1) / 2) *
            (C_M * tupleSqNorm g ω) ^ (1 / 2 : ℝ) := by
          refine h_norm.trans ?_
          have h1 := Real.rpow_le_rpow (tupleSqNorm_nonneg u ω) hS_le
            (by linarith : 0 ≤ (q - 1) / 2)
          have h2 := Real.rpow_le_rpow (tupleSqNorm_nonneg h ω) hH_le
            (by norm_num : 0 ≤ (1 / 2 : ℝ))
          gcongr
          · exact Real.rpow_nonneg (tupleSqNorm_nonneg h ω) _
          · exact mul_nonneg (zero_lt_one.trans hq).le (Real.rpow_nonneg (by linarith) _)
      _ = q * (2 * (1 + C_M)) ^ ((q - 1) / 2) * C_M ^ (1 / 2 : ℝ) *
            (tupleSqNorm g ω ^ ((q - 1) / 2) * tupleSqNorm g ω ^ (1 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by linarith) (tupleSqNorm_nonneg g ω),
            Real.mul_rpow hC_M (tupleSqNorm_nonneg g ω)]; ring
      _ = q * (2 * (1 + C_M)) ^ ((q - 1) / 2) * C_M ^ (1 / 2 : ℝ) *
            tupleSqNorm g ω ^ (q / 2) := by
          congr 1
          by_cases hG0 : tupleSqNorm g ω = 0
          · simp [hG0, show (q - 1) / 2 ≠ 0 by linarith, show q / 2 ≠ 0 by linarith]
          · have hG_pos : 0 < tupleSqNorm g ω :=
              lt_of_le_of_ne (tupleSqNorm_nonneg g ω) (Ne.symm hG0)
            rw [← Real.rpow_add hG_pos]; congr 1; ring

private theorem hasDerivAt_perturb_pointwise {d : ℕ} {q : ℝ} (hq : 1 < q)
    (M : Matrix (Fin d) (Fin d) 𝕜) (g : Fin d → Ω → 𝕜) {t : ℝ}
    (hdet_ne : (1 + (t : 𝕜) • M).det ≠ 0) (ω : Ω) :
    let h : Fin d → Ω → 𝕜 := fun i ω ↦ ∑ j, M i j * g j ω
    let u : ℝ → Fin d → Ω → 𝕜 := fun t' i ω ↦ g i ω + (t' : 𝕜) * h i ω
    HasDerivAt (fun t' : ℝ ↦ tupleSqNorm (u t') ω ^ (q / 2))
      (q * (tupleSqNorm (u t) ω ^ (q / 2 - 1) *
        RCLike.re (∑ k, star (u t k ω) * h k ω))) t := by
  intro h u
  by_cases hS0 : tupleSqNorm (u t) ω = 0
  · have hu0 : ∀ i, u t i ω = 0 := fun i ↦ by
      have hle : ‖u t i ω‖ ^ 2 ≤ tupleSqNorm (u t) ω :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u t j ω‖) (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hS0 ▸ hle) (sq_nonneg _)))
    have hmul : Matrix.mulVec (1 + (t : 𝕜) • M) (fun j ↦ g j ω) = 0 := by
      ext i
      have hi := hu0 i
      dsimp [u, h] at hi
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      simpa [Finset.mul_sum, mul_assoc] using hi
    have hg_each : ∀ j, g j ω = 0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmul)
    have hh_each : ∀ i, h i ω = 0 := fun i ↦ by simp [h, hg_each]
    have hF_const : (fun t' : ℝ ↦ tupleSqNorm (u t') ω ^ (q / 2)) = fun _ ↦ (0 : ℝ) := by
      ext t'; simp [tupleSqNorm, u, hg_each, hh_each, show q / 2 ≠ 0 by linarith]
    have hF'_zero : q * (tupleSqNorm (u t) ω ^ (q / 2 - 1) *
        RCLike.re (∑ k, star (u t k ω) * h k ω)) = 0 := by simp [u, hg_each, hh_each]
    rw [hF_const, hF'_zero]; exact hasDerivAt_const t (0 : ℝ)
  · have hS_pos : 0 < tupleSqNorm (u t) ω :=
      lt_of_le_of_ne (tupleSqNorm_nonneg _ ω) (Ne.symm hS0)
    have h_sq_deriv : ∀ k, HasDerivAt (fun t' : ℝ ↦ ‖u t' k ω‖ ^ 2)
        (2 * RCLike.re (star (u t k ω) * h k ω)) t := fun k ↦ by
      have ht' : HasDerivAt (fun t' : ℝ ↦ (t' : 𝕜)) 1 t := by
        simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt
      have hu_deriv : HasDerivAt (fun t' : ℝ ↦ u t' k ω) (h k ω) t := by
        simpa [u] using (ht'.mul_const (h k ω)).const_add (g k ω)
      have hre : HasDerivAt (fun t' : ℝ ↦ RCLike.re (u t' k ω)) (RCLike.re (h k ω)) t := by
        simpa [Function.comp_def] using
          (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt t hu_deriv
      have him : HasDerivAt (fun t' : ℝ ↦ RCLike.im (u t' k ω)) (RCLike.im (h k ω)) t := by
        simpa [Function.comp_def] using
          (RCLike.imCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt t hu_deriv
      rw [show (fun t' : ℝ ↦ ‖u t' k ω‖ ^ 2) =
        fun t' : ℝ ↦ RCLike.re (u t' k ω) ^ 2 + RCLike.im (u t' k ω) ^ 2 from
        funext fun t' ↦ by rw [RCLike.norm_sq_eq_def, sq, sq]]
      convert (hre.pow 2).add (him.pow 2) using 1
      simp only [RCLike.star_def, RCLike.mul_re, RCLike.conj_re, RCLike.conj_im, neg_mul,
        sub_neg_eq_add]
      ring
    have hS_deriv : HasDerivAt (fun t' : ℝ ↦ tupleSqNorm (u t') ω)
        (2 * RCLike.re (∑ k, star (u t k ω) * h k ω)) t := by
      simpa [tupleSqNorm, map_sum, Finset.mul_sum] using
        HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ h_sq_deriv k
    convert hS_deriv.rpow_const (Or.inl hS_pos.ne') using 1; ring

private theorem hasDerivAt_integral_perturb {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {d : ℕ} (hd : 0 < d) (g : Fin d → Ω → 𝕜) (hg : ∀ k, MemLp (g k) p μ)
    (M : Matrix (Fin d) (Fin d) 𝕜) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ ω, tupleSqNorm
        (fun i ω ↦ g i ω + (t : 𝕜) * ∑ j, M i j * g j ω) ω ^ (p.toReal / 2) ∂μ)
      (p.toReal * ∫ ω, tupleSqNorm g ω ^ (p.toReal / 2 - 1) *
        RCLike.re (∑ k, star (g k ω) * ∑ j, M k j * g j ω) ∂μ) 0 := by
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  let h : Fin d → Ω → 𝕜 := fun i ω ↦ ∑ j, M i j * g j ω
  let u : ℝ → Fin d → Ω → 𝕜 := fun t i ω ↦ g i ω + (t : 𝕜) * h i ω
  let F : ℝ → Ω → ℝ := fun t ω ↦ tupleSqNorm (u t) ω ^ (p.toReal / 2)
  let F' : ℝ → Ω → ℝ := fun t ω ↦
    p.toReal * (tupleSqNorm (u t) ω ^ (p.toReal / 2 - 1) *
      RCLike.re (∑ k, star (u t k ω) * h k ω))
  have hdet_cont : Continuous fun t : ℝ ↦ (1 + (t : 𝕜) • M).det :=
    continuous_id.matrix_det.comp (continuous_const.add
      ((RCLike.continuous_ofReal (K := 𝕜)).smul continuous_const))
  obtain ⟨ε, hε0, hε_sub⟩ := Metric.mem_nhds_iff.1
    (hdet_cont.continuousAt (x := (0 : ℝ)) |>.preimage_mem_nhds
      ((isOpen_compl_singleton (x := (0 : 𝕜))).mem_nhds (by simp)))
  let ε₁ := min ε 1
  have hε₁ : 0 < ε₁ := lt_min hε0 zero_lt_one
  let C_M : ℝ := ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2
  let K_b : ℝ := p.toReal * (2 * (1 + C_M)) ^ ((p.toReal - 1) / 2) * C_M ^ (1 / 2 : ℝ)
  have hG_int := integrable_tupleSqNorm_rpow hp hp_top hd g hg
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall fun t ↦
      (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
        (aestronglyMeasurable_tupleSqNorm (𝕜 := 𝕜) (μ := μ) (g := u t) fun i ↦
          (hg i).aestronglyMeasurable.add ((Finset.aestronglyMeasurable_fun_sum Finset.univ
            fun j _ ↦ (hg j).aestronglyMeasurable.const_mul (M i j)).const_mul (t : 𝕜)))
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    have hS := aestronglyMeasurable_tupleSqNorm fun k ↦ (hg k).aestronglyMeasurable
    have hS_pow : AEStronglyMeasurable (fun ω ↦ tupleSqNorm g ω ^ (p.toReal / 2 - 1)) μ :=
      ((measurable_id.pow_const _).comp_aemeasurable hS.aemeasurable).aestronglyMeasurable
    have hre : AEStronglyMeasurable (fun ω ↦ RCLike.re (∑ k, star (g k ω) * h k ω)) μ :=
      (RCLike.continuous_re (K := 𝕜)).comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
          (continuous_star.comp_aestronglyMeasurable (hg k).aestronglyMeasurable).mul
            (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
              (hg j).aestronglyMeasurable.const_mul (M k j)))
    exact ((hS_pow.mul hre).const_mul p.toReal).congr (Eventually.of_forall fun ω ↦ by
      simp only [F', u, Pi.mul_apply, RCLike.ofReal_zero, zero_mul, add_zero])
  have h_bound : ∀ᵐ ω ∂μ, ∀ t ∈ ball (0 : ℝ) ε₁,
      ‖F' t ω‖ ≤ K_b * tupleSqNorm g ω ^ (p.toReal / 2) :=
    Eventually.of_forall fun ω t ht ↦ norm_perturb_deriv_le hq M g
      ((mem_ball_zero_iff.mp ht).le.trans (min_le_right _ _)) ω
  have h_diff : ∀ᵐ ω ∂μ, ∀ t ∈ ball (0 : ℝ) ε₁, HasDerivAt (F · ω) (F' t ω) t :=
    Eventually.of_forall fun ω t ht ↦ hasDerivAt_perturb_pointwise hq M g
      (hε_sub (ball_subset_ball (min_le_left _ _) ht)) ω
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 hε₁)
    hF_meas (by simpa [F, u] using hG_int) hF'_meas h_bound (hG_int.const_mul K_b) h_diff
  simpa only [F, F', u, h, RCLike.ofReal_zero, zero_mul, add_zero, integral_const_mul] using hres.2

private theorem lewis_re_orthogonality_of_max {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {E : Submodule 𝕜 (Lp 𝕜 p μ)} {d : ℕ}
    (hd : 0 < d) (b : Basis (Fin d) 𝕜 E) {f : Fin d → E} (hf_det : (coordMatrix b f).det ≠ 0)
    (hf_eq : lewisEnergy f = (d : ℝ) ^ (p.toReal / 2))
    (hf_max : ∀ g : Fin d → E, lewisEnergy g ≤ (d : ℝ) ^ (p.toReal / 2) →
      ‖(coordMatrix b g).det‖ ≤ ‖(coordMatrix b f).det‖)
    (M : Matrix (Fin d) (Fin d) 𝕜) :
    ∫ ω, tupleSqNorm (fun k ↦ ((f k : Lp 𝕜 p μ) : Ω → 𝕜)) ω ^ (p.toReal / 2 - 1) *
        RCLike.re (∑ k, star (((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω) *
          ∑ l, M k l * ((f l : Lp 𝕜 p μ) : Ω → 𝕜) ω) ∂μ =
      (d : ℝ) ^ (p.toReal / 2 - 1) * RCLike.re M.trace := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
  let g : Fin d → Ω → 𝕜 := fun k ω ↦ ((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω
  let S : Ω → ℝ := tupleSqNorm g
  let B : ℝ := (d : ℝ) ^ (p.toReal / 2)
  have hB : 0 < B := Real.rpow_pos_of_pos (Nat.cast_pos.2 hd) _
  let ft : ℝ → Fin d → E := fun t r ↦ f r + (t : 𝕜) • ∑ l, M r l • f l
  have hft_mat :
      ∀ t : ℝ, coordMatrix b (ft t) = (1 + (t : 𝕜) • M) * coordMatrix b f := fun t ↦ by
    have hft_eq : ft t = fun r ↦ ∑ l, (1 + (t : 𝕜) • M) r l • f l := funext fun r ↦ by
      simp only [ft, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [Finset.smul_sum]
      exact congrArg (f r + ·)
        (Finset.sum_congr rfl fun l _ ↦ (mul_smul (t : 𝕜) (M r l) (f l)).symm)
    rw [hft_eq, coordMatrix_mulVec]
  have hft_ae : ∀ (t : ℝ) (r : Fin d), (((ft t r : E) : Lp 𝕜 p μ) : Ω → 𝕜) =ᵐ[μ]
      fun ω ↦ g r ω + (t : 𝕜) * ∑ l, M r l * g l ω := fun t r ↦ by
    have hsum_ae := coeFn_sum_smul_ae (M r) f
    simp only [ft, Submodule.coe_add, Submodule.coe_smul]
    filter_upwards [Lp.coeFn_add (f r : Lp 𝕜 p μ)
        ((t : 𝕜) • ((∑ l, M r l • f l : E) : Lp 𝕜 p μ)),
      Lp.coeFn_smul (t : 𝕜) ((∑ l, M r l • f l : E) : Lp 𝕜 p μ),
      hsum_ae] with ω ha hs hsum
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hsum]
  let D : ℝ → ℝ := fun t ↦ ∫ ω,
    tupleSqNorm (fun r ω ↦ g r ω + (t : 𝕜) * ∑ l, M r l * g l ω) ω ^ (p.toReal / 2) ∂μ
  have hD_eq : ∀ t, D t = lewisEnergy (ft t) :=
    fun t ↦ (lewisEnergy_eq_of_ae_eq _ _ (hft_ae t)).symm
  have hD_deriv :=
    hasDerivAt_integral_perturb hp hp_top hd g (fun k ↦ Lp.memLp (f k : Lp 𝕜 p μ)) M
  have hD0 : D 0 = B := by rw [hD_eq 0]; simpa [ft] using hf_eq
  have hdet_cont : Continuous fun t : ℝ ↦ (1 + (t : 𝕜) • M).det :=
    continuous_id.matrix_det.comp (continuous_const.add
      ((RCLike.continuous_ofReal (K := 𝕜)).smul continuous_const))
  let α : ℝ := (2 * d : ℝ) / p.toReal
  let ψ : ℝ → ℝ := fun t ↦ ‖(1 + (t : 𝕜) • M).det‖ ^ 2 * D t ^ (-α)
  have hlocalMax : IsLocalMax ψ 0 := by
    filter_upwards [hdet_cont.continuousAt (x := (0 : ℝ)) |>.preimage_mem_nhds
      ((isOpen_compl_singleton (x := (0 : 𝕜))).mem_nhds (by simp))] with t ht
    have hft_ne : ft t ≠ 0 := fun h0 ↦ by
      have hmat0 : coordMatrix b (ft t) = 0 := by ext r s; simp [coordMatrix, h0]
      rw [hft_mat] at hmat0
      have hdet0 := congrArg Matrix.det hmat0
      have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
      rw [Matrix.det_mul, Matrix.det_zero] at hdet0
      exact hf_det ((mul_eq_zero.mp hdet0).resolve_left ht)
    have hDt_pos : 0 < D t := (hD_eq t).symm ▸ lewisEnergy_pos hp hp_top hd hft_ne
    let s : ℝ := (B / D t) ^ p.toReal⁻¹
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos hB hDt_pos) _
    have hs_mem : lewisEnergy ((s : 𝕜) • ft t) ≤ B := by
      rw [lewisEnergy_smul (s : 𝕜) (ft t), ← hD_eq t, RCLike.norm_ofReal,
        abs_of_pos hs_pos, Real.rpow_inv_rpow (div_pos hB hDt_pos).le hq.ne',
        div_mul_cancel₀ _ hDt_pos.ne']
    have hdet_s : ‖(coordMatrix b ((s : 𝕜) • ft t)).det‖ =
        s ^ d * ‖(1 + (t : 𝕜) • M).det‖ * ‖(coordMatrix b f).det‖ := by
      rw [coordMatrix_smul, Matrix.det_smul, hft_mat, Matrix.det_mul, norm_mul, norm_mul,
        norm_pow, RCLike.norm_ofReal, abs_of_pos hs_pos, Fintype.card_fin, mul_assoc]
    have hle1 : s ^ d * ‖(1 + (t : 𝕜) • M).det‖ ≤ 1 := by
      have hpos : 0 < ‖(coordMatrix b f).det‖ := norm_pos_iff.mpr hf_det
      nlinarith [hdet_s ▸ hf_max ((s : 𝕜) • ft t) hs_mem]
    have hle2 : B ^ α * (D t ^ α)⁻¹ * ‖(1 + (t : 𝕜) • M).det‖ ^ 2 ≤ 1 := by
      have hsq := pow_le_pow_left₀ (by positivity) hle1 2
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast s (d * 2),
        ← Real.rpow_mul (div_pos hB hDt_pos).le,
        show p.toReal⁻¹ * ((d * 2 : ℕ) : ℝ) = α by dsimp [α]; push_cast; ring,
        Real.div_rpow hB.le hDt_pos.le, div_eq_mul_inv] at hsq
      simpa only [one_pow] using hsq
    have hψt : ψ t ≤ B ^ (-α) := by
      have hmul : (B ^ α * (D t ^ α)⁻¹ * ‖(1 + (t : 𝕜) • M).det‖ ^ 2) * B ^ (-α) ≤ 1 * B ^ (-α) :=
        mul_le_mul_of_nonneg_right hle2 (Real.rpow_nonneg hB.le _)
      refine le_trans (le_of_eq ?_) (hmul.trans_eq (one_mul _))
      dsimp [ψ]; rw [Real.rpow_neg hDt_pos.le, Real.rpow_neg hB.le]
      field_simp [(Real.rpow_pos_of_pos hB α).ne']
    simpa [ψ, hD0] using hψt
  have hN_deriv := hasDerivAt_norm_sq_det_one_add_smul (𝕜 := 𝕜) M
  have hD_pow_deriv : HasDerivAt (fun t : ℝ ↦ D t ^ (-α))
      ((-α) * B ^ (-α - 1) * (p.toReal * ∫ ω, S ω ^ (p.toReal / 2 - 1) *
        RCLike.re (∑ k, star (g k ω) * ∑ l, M k l * g l ω) ∂μ)) 0 := by
    have hD_deriv' : HasDerivAt D
        (p.toReal * ∫ ω, S ω ^ (p.toReal / 2 - 1) *
          RCLike.re (∑ k, star (g k ω) * ∑ l, M k l * g l ω) ∂μ) 0 := hD_deriv
    have h : HasDerivAt (fun t : ℝ ↦ D t ^ (-α)) _ 0 :=
      hD_deriv'.rpow_const (Or.inl (by rw [hD0]; exact hB.ne'))
    rw [hD0] at h; convert h using 1; ring
  have hψ_deriv : HasDerivAt ψ
      (2 * RCLike.re M.trace * B ^ (-α) + 1 * ((-α) * B ^ (-α - 1) *
        (p.toReal * ∫ ω, S ω ^ (p.toReal / 2 - 1) *
          RCLike.re (∑ k, star (g k ω) * ∑ l, M k l * g l ω) ∂μ))) 0 := by
    change HasDerivAt ((fun t : ℝ ↦ ‖(1 + (t : 𝕜) • M).det‖ ^ 2) * (fun t : ℝ ↦ D t ^ (-α))) _ 0
    convert hN_deriv.mul hD_pow_deriv using 1; simp [hD0]
  have hψ0 := hlocalMax.hasDerivAt_eq_zero hψ_deriv
  rw [show B ^ (-α - 1) = B ^ (-α) * B⁻¹ by
    rw [sub_eq_add_neg, Real.rpow_add hB, Real.rpow_neg_one]] at hψ0
  have hcancel : 2 * RCLike.re M.trace - α * B⁻¹ *
      (p.toReal * ∫ ω, S ω ^ (p.toReal / 2 - 1) *
        RCLike.re (∑ k, star (g k ω) * ∑ l, M k l * g l ω) ∂μ) = 0 :=
    mul_right_cancel₀ (Real.rpow_pos_of_pos hB (-α)).ne' (by linarith)
  have hα_mul : α * p.toReal = 2 * (d : ℝ) := by dsimp [α]; field_simp [hq.ne']
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hB_div : B / (d : ℝ) = (d : ℝ) ^ (p.toReal / 2 - 1) := by
    dsimp [B]; rw [sub_eq_add_neg, Real.rpow_add hd_pos, Real.rpow_neg_one, div_eq_mul_inv]
  rw [← hB_div]
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hd_pos.ne')
  calc 2 * (d : ℝ) * ∫ ω, S ω ^ (p.toReal / 2 - 1) *
        RCLike.re (∑ k, star (g k ω) * ∑ l, M k l * g l ω) ∂μ
      = B * (α * B⁻¹ * (p.toReal * ∫ ω, S ω ^ (p.toReal / 2 - 1) *
          RCLike.re (∑ k, star (g k ω) * ∑ l, M k l * g l ω) ∂μ)) := by
        rw [← hα_mul]; field_simp [hB.ne']
    _ = B * (2 * RCLike.re M.trace) := by rw [sub_eq_zero.mp hcancel]
    _ = 2 * (d : ℝ) * (B / (d : ℝ) * RCLike.re M.trace) := by field_simp [hd_pos.ne']

private theorem lewis_orthogonality_of_max {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {E : Submodule 𝕜 (Lp 𝕜 p μ)} {d : ℕ}
    (hd : 0 < d) (b : Basis (Fin d) 𝕜 E) {f : Fin d → E} (hf_det : (coordMatrix b f).det ≠ 0)
    (hf_eq : lewisEnergy f = (d : ℝ) ^ (p.toReal / 2))
    (hf_max : ∀ g : Fin d → E, lewisEnergy g ≤ (d : ℝ) ^ (p.toReal / 2) →
      ‖(coordMatrix b g).det‖ ≤ ‖(coordMatrix b f).det‖)
    (i j : Fin d) :
    ∫ ω, (RCLike.ofReal (tupleSqNorm (fun k ↦ ((f k : Lp 𝕜 p μ) : Ω → 𝕜)) ω ^
        (p.toReal / 2 - 1)) : 𝕜) *
        (star (((f i : Lp 𝕜 p μ) : Ω → 𝕜) ω) *
          ((f j : Lp 𝕜 p μ) : Ω → 𝕜) ω) ∂μ =
      if i = j then (RCLike.ofReal ((d : ℝ) ^ (p.toReal / 2 - 1)) : 𝕜) else 0 := by
  let g : Fin d → Ω → 𝕜 := fun k ↦ ((f k : Lp 𝕜 p μ) : Ω → 𝕜)
  have hFij_int := integrable_tupleSqNorm_rpow_sub_one_mul_star hp hp_top hd g
    (fun k ↦ Lp.memLp (f k : Lp 𝕜 p μ)) i j
  have hkey := lewis_re_orthogonality_of_max hp hp_top hd b hf_det hf_eq hf_max
  have hsingle_sum : ∀ (c : 𝕜) (v : Fin d → 𝕜),
      (∑ k, star (v k) * ∑ l, Matrix.single i j c k l * v l) =
        c * (star (v i) * v j) := fun c v ↦ by
    have hinner : ∀ k, (∑ l, Matrix.single i j c k l * v l) =
        if k = i then c * v j else 0 := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp [Matrix.single]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
        exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hk]
    simp_rw [hinner]; simp [mul_left_comm]
  have hsingle_tr :
      ∀ c : 𝕜, (Matrix.single i j c).trace = if i = j then c else 0 := fun c ↦ by
    by_cases h : i = j
    · subst h; simp [Matrix.trace, Matrix.single]
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [ite_eq_right_iff]; intro hk; exact absurd (hk.1.trans hk.2.symm) h
  have hre_eq : RCLike.re (∫ ω, (RCLike.ofReal (tupleSqNorm g ω ^ (p.toReal / 2 - 1)) : 𝕜) *
        (star (g i ω) * g j ω) ∂μ) =
      RCLike.re
        (if i = j then (RCLike.ofReal ((d : ℝ) ^ (p.toReal / 2 - 1)) : 𝕜) else 0) := by
    have h1 := hkey (Matrix.single i j (1 : 𝕜))
    simp_rw [hsingle_sum (1 : 𝕜) (fun k ↦ ((f k : Lp 𝕜 p μ) : Ω → 𝕜) _), one_mul,
      hsingle_tr] at h1
    have hcomm := (RCLike.reCLM (K := 𝕜)).integral_comp_comm hFij_int
    simp only [RCLike.reCLM_apply, RCLike.re_ofReal_mul] at hcomm
    dsimp only [g] at hcomm ⊢; rw [← hcomm, h1]
    by_cases hij : i = j <;> simp [hij]
  have him_eq : RCLike.im (∫ ω, (RCLike.ofReal (tupleSqNorm g ω ^ (p.toReal / 2 - 1)) : 𝕜) *
        (star (g i ω) * g j ω) ∂μ) =
      RCLike.im
        (if i = j then (RCLike.ofReal ((d : ℝ) ^ (p.toReal / 2 - 1)) : 𝕜) else 0) := by
    have h1 := hkey (Matrix.single i j (RCLike.I : 𝕜))
    simp_rw [hsingle_sum (RCLike.I : 𝕜) (fun k ↦ ((f k : Lp 𝕜 p μ) : Ω → 𝕜) _),
      hsingle_tr] at h1
    have hcomm := (RCLike.imCLM (K := 𝕜)).integral_comp_comm hFij_int
    simp only [RCLike.imCLM_apply, RCLike.im_ofReal_mul] at hcomm
    have him_re : ∀ z : 𝕜, RCLike.im z = -RCLike.re (RCLike.I * z) :=
      fun z ↦ by rw [RCLike.I_mul_re, neg_neg]
    have hrhs : (d : ℝ) ^ (p.toReal / 2 - 1) *
        RCLike.re (if i = j then (RCLike.I : 𝕜) else 0) = 0 := by split_ifs <;> simp
    rw [hrhs] at h1
    have him0 : ∫ ω, tupleSqNorm g ω ^ (p.toReal / 2 - 1) *
        RCLike.im (star (g i ω) * g j ω) ∂μ = 0 := by
      dsimp only [g]; simp_rw [him_re, mul_neg]; rw [integral_neg, h1, neg_zero]
    rw [← hcomm, him0]
    by_cases hij : i = j <;> simp [hij]
  exact RCLike.ext hre_eq him_eq

private theorem integral_tupleSqNorm_mul_norm_sq_eq {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) {d : ℕ} (hd : 0 < d) (g : Fin d → Ω → 𝕜)
    (hg : ∀ k, MemLp (g k) p μ)
    (horth : ∀ i j,
      ∫ ω, (RCLike.ofReal (tupleSqNorm g ω ^ (p.toReal / 2 - 1)) : 𝕜) *
          (star (g i ω) * g j ω) ∂μ =
        if i = j then (RCLike.ofReal ((d : ℝ) ^ (p.toReal / 2 - 1)) : 𝕜) else 0)
    (a : EuclideanSpace 𝕜 (Fin d)) :
    ∫ ω, tupleSqNorm g ω ^ (p.toReal / 2 - 1) * ‖∑ k, a k * g k ω‖ ^ 2 ∂μ =
      (d : ℝ) ^ (p.toReal / 2 - 1) * ‖a‖ ^ 2 := by
  have hFij_int := integrable_tupleSqNorm_rpow_sub_one_mul_star hp hp_top hd g hg
  have hsum_int : Integrable (fun ω ↦ ∑ i, ∑ j, (star (a i) * a j) *
      ((RCLike.ofReal (tupleSqNorm g ω ^ (p.toReal / 2 - 1)) : 𝕜) *
        (star (g i ω) * g j ω))) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hFij_int i j).const_mul _
  have hpt : ∀ ω, (RCLike.ofReal (tupleSqNorm g ω ^ (p.toReal / 2 - 1)) : 𝕜) *
      (star (∑ i, a i * g i ω) * ∑ j, a j * g j ω) =
      ∑ i, ∑ j, (star (a i) * a j) *
        ((RCLike.ofReal (tupleSqNorm g ω ^ (p.toReal / 2 - 1)) : 𝕜) *
          (star (g i ω) * g j ω)) := fun ω ↦ by
    simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hK_eq : ∫ ω, (RCLike.ofReal (tupleSqNorm g ω ^ (p.toReal / 2 - 1)) : 𝕜) *
      (star (∑ i, a i * g i ω) * ∑ j, a j * g j ω) ∂μ =
      (RCLike.ofReal ((d : ℝ) ^ (p.toReal / 2 - 1)) : 𝕜) * ∑ i, star (a i) * a i := by
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hFij_int i j).const_mul _]
    have hinner : ∀ i, ∫ ω, ∑ j, (star (a i) * a j) *
        ((RCLike.ofReal (tupleSqNorm g ω ^ (p.toReal / 2 - 1)) : 𝕜) *
          (star (g i ω) * g j ω)) ∂μ =
        ∑ j, (star (a i) * a j) *
          (if i = j then (RCLike.ofReal ((d : ℝ) ^ (p.toReal / 2 - 1)) : 𝕜) else 0) :=
      fun i ↦ by
        rw [integral_finsetSum Finset.univ fun j _ ↦ (hFij_int i j).const_mul _]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, horth i j]
    simp_rw [hinner]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hre := congrArg RCLike.re hK_eq
  have hcomm := (RCLike.reCLM (K := 𝕜)).integral_comp_comm
    (hsum_int.congr (Eventually.of_forall fun ω ↦ (hpt ω).symm))
  simp only [RCLike.reCLM_apply, RCLike.re_ofReal_mul] at hcomm
  simp_rw [fun ω ↦ show RCLike.re (star (∑ i, a i * g i ω) * ∑ j, a j * g j ω) =
    ‖∑ k, a k * g k ω‖ ^ 2 by rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]] at hcomm
  rw [← hcomm] at hre
  refine hre.trans ?_
  rw [RCLike.re_ofReal_mul, map_sum, EuclideanSpace.norm_sq_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

end LewisOptimality

section LewisHelpersMain

variable {𝕜 Ω : Type*} [RCLike 𝕜] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private abbrev LewisOrthCond {p : ℝ≥0∞} {E : Submodule 𝕜 (Lp 𝕜 p μ)}
    {d : ℕ} (f : Fin d → E) : Prop :=
  ∀ i j,
    ∫ ω, (RCLike.ofReal (tupleSqNorm (fun k ↦ ((f k : Lp 𝕜 p μ) : Ω → 𝕜)) ω ^
        (p.toReal / 2 - 1)) : 𝕜) *
        (star (((f i : Lp 𝕜 p μ) : Ω → 𝕜) ω) * ((f j : Lp 𝕜 p μ) : Ω → 𝕜) ω) ∂μ =
      if i = j then (RCLike.ofReal ((d : ℝ) ^ (p.toReal / 2 - 1)) : 𝕜) else 0

private theorem memLp_of_rpow_integrable {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf_nn : ∀ ω, 0 ≤ f ω) {r : ℝ} (hr : 0 < r) (hint : Integrable (fun ω ↦ f ω ^ r) μ) :
    MemLp f (ENNReal.ofReal r) μ := by
  rw [← integrable_norm_rpow_iff hf (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le]
  exact hint.congr (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [Real.norm_of_nonneg (hf_nn ω)])

private theorem lewis_quad_setup {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {E : Submodule 𝕜 (Lp 𝕜 p μ)} {d : ℕ} (hd : 0 < d) (f : Fin d → E)
    (horth : LewisOrthCond f) (a : EuclideanSpace 𝕜 (Fin d)) :
    let g : Fin d → Ω → 𝕜 := fun k ω ↦ ((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω
    let S : Ω → ℝ := tupleSqNorm g
    let F_a : Ω → 𝕜 := fun ω ↦ ∑ k, a k * g k ω
    MemLp F_a p μ ∧
      ∫ ω, ‖F_a ω‖ ^ p.toReal ∂μ = ‖∑ k, a k • f k‖ ^ p.toReal ∧
      ∫ ω, S ω ^ (p.toReal / 2 - 1) * ‖F_a ω‖ ^ 2 ∂μ = (d : ℝ) ^ (p.toReal / 2 - 1) * ‖a‖ ^ 2 ∧
      Integrable (fun ω ↦ S ω ^ (p.toReal / 2)) μ ∧
      Integrable (fun ω ↦ ‖F_a ω‖ ^ p.toReal) μ ∧
      Integrable (fun ω ↦ S ω ^ (p.toReal / 2 - 1) * ‖F_a ω‖ ^ 2) μ ∧
      (∀ ω, ‖F_a ω‖ ≤ ‖a‖ * S ω ^ (1 / 2 : ℝ)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  let g : Fin d → Ω → 𝕜 := fun k ω ↦ ((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω
  obtain ⟨hFa_mem, hFa_norm⟩ := memLp_and_integral_sum_smul hp hp_top f a
  exact ⟨hFa_mem, hFa_norm,
    integral_tupleSqNorm_mul_norm_sq_eq hp hp_top hd g (fun k ↦ Lp.memLp (f k : Lp 𝕜 p μ)) horth a,
    integrable_tupleSqNorm_rpow hp hp_top hd g (fun k ↦ Lp.memLp (f k : Lp 𝕜 p μ)),
    hFa_mem.integrable_norm_rpow hp0 hp_top,
    integrable_tupleSqNorm_rpow_mul_norm_sq hp hp_top hd g
      (fun k ↦ Lp.memLp (f k : Lp 𝕜 p μ)) a hFa_mem,
    norm_sum_mul_le_eucl_rpow a g⟩

private theorem norm_le_and_ge_of_two_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (hp2 : 2 ≤ p.toReal) {E : Submodule 𝕜 (Lp 𝕜 p μ)} {d : ℕ} (hd : 0 < d)
    (f : Fin d → E) (hf_eq : lewisEnergy f = (d : ℝ) ^ (p.toReal / 2))
    (horth : LewisOrthCond f) (a : EuclideanSpace 𝕜 (Fin d)) :
    ‖a‖ ≤ ‖∑ k, a k • f k‖ ∧ ‖∑ k, a k • f k‖ ≤ (d : ℝ) ^ (1 / 2 - p.toReal⁻¹) * ‖a‖ := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
  let g : Fin d → Ω → 𝕜 := fun k ω ↦ ((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω
  let S : Ω → ℝ := tupleSqNorm g
  let F_a : Ω → 𝕜 := fun ω ↦ ∑ k, a k * g k ω
  obtain ⟨hFa_mem, hFa_norm, hquad, hS_int, hFa_int, hquad_int, hpt_cs⟩ :=
    lewis_quad_setup hp hp_top hd f horth a
  have hlower : ‖a‖ ≤ ‖∑ k, a k • f k‖ := by
    rcases eq_or_lt_of_le hp2 with hp_eq2 | hp_gt2
    · have h1 : (d : ℝ) ^ (p.toReal / 2 - 1) = 1 := by rw [← hp_eq2]; norm_num
      have h2 : (fun ω ↦ S ω ^ (p.toReal / 2 - 1) * ‖F_a ω‖ ^ 2) =
          fun ω ↦ ‖F_a ω‖ ^ p.toReal := by ext ω; rw [← hp_eq2]; norm_num
      rw [h1, one_mul, h2, hFa_norm, ← hp_eq2, Real.rpow_two] at hquad
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hquad.symm.le
    · set r₁ : ℝ := p.toReal / 2
      set r₂ : ℝ := p.toReal / (p.toReal - 2)
      have hr1 : 1 < r₁ := by dsimp [r₁]; linarith
      have hr1_pos : 0 < r₁ := by positivity
      have hr2_pos : 0 < r₂ := div_pos hq (sub_pos.2 hp_gt2)
      have hsub : p.toReal - 2 ≠ 0 := sub_ne_zero.2 hp_gt2.ne'
      have hconj : r₁.HolderConjugate r₂ := Real.holderConjugate_iff.2 ⟨hr1, by
        dsimp [r₁, r₂]; field_simp [hq.ne', hsub]; ring⟩
      have hu_mem : MemLp (fun ω ↦ ‖F_a ω‖ ^ 2) (ENNReal.ofReal r₁) μ :=
        memLp_of_rpow_integrable ((hFa_mem.aestronglyMeasurable.norm).pow 2)
          (fun _ ↦ sq_nonneg _) hr1_pos (hFa_int.congr (Eventually.of_forall fun ω ↦ by
            dsimp only [Pi.pow_apply]
            rw [← Real.rpow_natCast ‖F_a ω‖ 2, ← Real.rpow_mul (norm_nonneg _)]
            congr 1; dsimp [r₁]; ring))
      have hSm := aestronglyMeasurable_tupleSqNorm
        fun k ↦ (Lp.memLp (f k : Lp 𝕜 p μ)).aestronglyMeasurable
      have hv_mem : MemLp (fun ω ↦ S ω ^ (p.toReal / 2 - 1)) (ENNReal.ofReal r₂) μ :=
        memLp_of_rpow_integrable
          ((measurable_id.pow_const _).comp_aemeasurable hSm.aemeasurable).aestronglyMeasurable
          (fun ω ↦ Real.rpow_nonneg (tupleSqNorm_nonneg g ω) _) hr2_pos
          (hS_int.congr (Eventually.of_forall fun ω ↦ by
            dsimp only [Function.comp_apply, id_eq]
            rw [← Real.rpow_mul (tupleSqNorm_nonneg g ω)]
            congr 1; dsimp [r₂]; field_simp [hsub]; ring))
      have hhold : ∫ ω, S ω ^ (p.toReal / 2 - 1) * ‖F_a ω‖ ^ 2 ∂μ ≤
          (∫ ω, (‖F_a ω‖ ^ 2) ^ r₁ ∂μ) ^ (1 / r₁) *
            (∫ ω, (S ω ^ (p.toReal / 2 - 1)) ^ r₂ ∂μ) ^ (1 / r₂) := by
        simpa only [mul_comm (‖F_a _‖ ^ 2)] using integral_mul_le_Lp_mul_Lq_of_nonneg hconj
          (Eventually.of_forall fun ω ↦ sq_nonneg ‖F_a ω‖)
          (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (tupleSqNorm_nonneg g ω) _) hu_mem hv_mem
      have hint1 : (∫ ω, (‖F_a ω‖ ^ 2) ^ r₁ ∂μ) ^ (1 / r₁) = ‖∑ k, a k • f k‖ ^ 2 := by
        simp_rw [show ∀ ω, (‖F_a ω‖ ^ 2) ^ r₁ = ‖F_a ω‖ ^ p.toReal from fun ω ↦ by
          rw [← Real.rpow_natCast ‖F_a ω‖ 2, ← Real.rpow_mul (norm_nonneg _)]
          congr 1; dsimp [r₁]; ring]
        rw [hFa_norm, ← Real.rpow_natCast ‖∑ k, a k • f k‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; dsimp [r₁]; field_simp [hq.ne']
      have hint2 : (∫ ω, (S ω ^ (p.toReal / 2 - 1)) ^ r₂ ∂μ) ^ (1 / r₂) =
          (d : ℝ) ^ (p.toReal / 2 - 1) := by
        simp_rw [show ∀ ω, (S ω ^ (p.toReal / 2 - 1)) ^ r₂ = S ω ^ (p.toReal / 2) from
          fun ω ↦ by
            rw [← Real.rpow_mul (tupleSqNorm_nonneg g ω)]
            congr 1; dsimp [r₂]; field_simp [hsub]]
        change (lewisEnergy f) ^ (1 / r₂) = _
        rw [hf_eq, ← Real.rpow_mul (Nat.cast_nonneg d)]
        congr 1; dsimp [r₂]; field_simp [hq.ne']; ring
      rw [hquad, hint1, hint2, mul_comm (‖∑ k, a k • f k‖ ^ 2)] at hhold
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (le_of_mul_le_mul_left hhold (Real.rpow_pos_of_pos (Nat.cast_pos.2 hd) _))
  have hupper : ‖∑ k, a k • f k‖ ≤ (d : ℝ) ^ (1 / 2 - p.toReal⁻¹) * ‖a‖ := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      have hmono : ∫ ω, ‖F_a ω‖ ^ p.toReal ∂μ ≤
          ‖a‖ ^ (p.toReal - 2) * ∫ ω, S ω ^ (p.toReal / 2 - 1) * ‖F_a ω‖ ^ 2 ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono hFa_int (hquad_int.const_mul _) fun ω ↦ ?_
        by_cases hF0 : ‖F_a ω‖ = 0
        · simp only [hF0, Real.zero_rpow hq.ne']
          exact mul_nonneg (Real.rpow_nonneg (norm_nonneg a) _)
            (mul_nonneg (Real.rpow_nonneg (tupleSqNorm_nonneg g ω) _) (sq_nonneg _))
        · have hF_pos : 0 < ‖F_a ω‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hF0)
          have hpow1 : ‖F_a ω‖ ^ (p.toReal - 2) ≤
              ‖a‖ ^ (p.toReal - 2) * S ω ^ (p.toReal / 2 - 1) :=
            (Real.rpow_le_rpow (norm_nonneg _) (hpt_cs ω) (sub_nonneg.2 hp2)).trans_eq <| by
              rw [Real.mul_rpow (norm_nonneg a) (Real.rpow_nonneg (tupleSqNorm_nonneg g ω) _),
                ← Real.rpow_mul (tupleSqNorm_nonneg g ω)]; congr 2; ring
          calc ‖F_a ω‖ ^ p.toReal
              = ‖F_a ω‖ ^ (p.toReal - 2) * ‖F_a ω‖ ^ 2 := by
                rw [← Real.rpow_natCast ‖F_a ω‖ 2, ← Real.rpow_add hF_pos]; congr 1; norm_num
            _ ≤ (‖a‖ ^ (p.toReal - 2) * S ω ^ (p.toReal / 2 - 1)) * ‖F_a ω‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hpow1 (sq_nonneg _)
            _ = ‖a‖ ^ (p.toReal - 2) * (S ω ^ (p.toReal / 2 - 1) * ‖F_a ω‖ ^ 2) := by ring
      rw [hFa_norm, hquad] at hmono
      have hmono' :
          ‖∑ k, a k • f k‖ ^ p.toReal ≤ (d : ℝ) ^ (p.toReal / 2 - 1) * ‖a‖ ^ p.toReal :=
        hmono.trans_eq <| by
          rw [mul_left_comm, ← Real.rpow_two ‖a‖, ← Real.rpow_add ha_pos]; congr 2; ring
      calc ‖∑ k, a k • f k‖
          = (‖∑ k, a k • f k‖ ^ p.toReal) ^ p.toReal⁻¹ :=
            (Real.rpow_rpow_inv (norm_nonneg _) hq.ne').symm
        _ ≤ ((d : ℝ) ^ (p.toReal / 2 - 1) * ‖a‖ ^ p.toReal) ^ p.toReal⁻¹ :=
            Real.rpow_le_rpow (by positivity) hmono' (inv_nonneg.2 hq.le)
        _ = (d : ℝ) ^ (1 / 2 - p.toReal⁻¹) * ‖a‖ := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (Nat.cast_nonneg d), Real.rpow_rpow_inv (norm_nonneg a) hq.ne']
            congr 2; field_simp [hq.ne']
  exact ⟨hlower, hupper⟩

private theorem norm_le_and_ge_of_lt_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (hp2 : p.toReal < 2) {E : Submodule 𝕜 (Lp 𝕜 p μ)} {d : ℕ} (hd : 0 < d)
    (f : Fin d → E) (hf_eq : lewisEnergy f = (d : ℝ) ^ (p.toReal / 2))
    (horth : LewisOrthCond f) (a : EuclideanSpace 𝕜 (Fin d)) :
    (d : ℝ) ^ (1 / 2 - p.toReal⁻¹) * ‖a‖ ≤ ‖∑ k, a k • f k‖ ∧ ‖∑ k, a k • f k‖ ≤ ‖a‖ := by
  have hq : 0 < p.toReal :=
    zero_lt_one.trans (by simpa using ENNReal.toReal_strict_mono hp_top hp)
  let g : Fin d → Ω → 𝕜 := fun k ω ↦ ((f k : Lp 𝕜 p μ) : Ω → 𝕜) ω
  let S : Ω → ℝ := tupleSqNorm g
  let F_a : Ω → 𝕜 := fun ω ↦ ∑ k, a k * g k ω
  obtain ⟨hFa_mem, hFa_norm, hquad, hS_int, hFa_int, hquad_int, hpt_cs⟩ :=
    lewis_quad_setup hp hp_top hd f horth a
  have hupper : ‖∑ k, a k • f k‖ ≤ ‖a‖ := by
    set r₁ : ℝ := 2 / p.toReal
    set r₂ : ℝ := 2 / (2 - p.toReal)
    have hr1 : 1 < r₁ := (one_lt_div hq).2 hp2
    have hr1_pos : 0 < r₁ := zero_lt_one.trans hr1
    have hr2_pos : 0 < r₂ := div_pos two_pos (sub_pos.2 hp2)
    have hsub : 2 - p.toReal ≠ 0 := sub_ne_zero.2 hp2.ne'
    have hconj : r₁.HolderConjugate r₂ := Real.holderConjugate_iff.2 ⟨hr1, by
      dsimp [r₁, r₂]; field_simp [hq.ne', hsub]; ring⟩
    let u : Ω → ℝ :=
      fun ω ↦ S ω ^ ((p.toReal / 2 - 1) * (p.toReal / 2)) * ‖F_a ω‖ ^ p.toReal
    let v : Ω → ℝ := fun ω ↦ S ω ^ ((1 - p.toReal / 2) * (p.toReal / 2))
    have hSm := aestronglyMeasurable_tupleSqNorm
      fun k ↦ (Lp.memLp (f k : Lp 𝕜 p μ)).aestronglyMeasurable
    have hu_pow : ∀ ω, u ω ^ r₁ = S ω ^ (p.toReal / 2 - 1) * ‖F_a ω‖ ^ 2 := fun ω ↦ by
      dsimp [u]
      by_cases hS0 : S ω = 0
      · have hF0 : ‖F_a ω‖ = 0 := le_antisymm
          ((hpt_cs ω).trans (by
            change ‖a‖ * S ω ^ (1 / 2 : ℝ) ≤ 0; rw [hS0, Real.zero_rpow (by norm_num), mul_zero]))
          (norm_nonneg _)
        rw [hS0, hF0, Real.zero_rpow hq.ne', mul_zero, Real.zero_rpow hr1_pos.ne', sq, mul_zero,
          mul_zero]
      · have hS_pos : 0 < S ω := lt_of_le_of_ne (tupleSqNorm_nonneg g ω) (Ne.symm hS0)
        rw [Real.mul_rpow (Real.rpow_nonneg hS_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul hS_pos.le, ← Real.rpow_mul (norm_nonneg _),
          ← Real.rpow_natCast ‖F_a ω‖ 2]
        congr 2 <;> (dsimp [r₁]; field_simp [hq.ne'])
    have hv_pow : ∀ ω, v ω ^ r₂ = S ω ^ (p.toReal / 2) := fun ω ↦ by
      dsimp [v]; rw [← Real.rpow_mul (tupleSqNorm_nonneg g ω)]
      congr 1; dsimp [r₂]; field_simp [hsub]
    have hu_mem : MemLp u (ENNReal.ofReal r₁) μ :=
      memLp_of_rpow_integrable
        (((measurable_id.pow_const _).comp_aemeasurable
          hSm.aemeasurable).aestronglyMeasurable.mul
          ((measurable_id.pow_const p.toReal).comp_aemeasurable
            (hFa_mem.aestronglyMeasurable.norm).aemeasurable).aestronglyMeasurable)
        (fun ω ↦ mul_nonneg (Real.rpow_nonneg (tupleSqNorm_nonneg g ω) _)
          (Real.rpow_nonneg (norm_nonneg _) _))
        hr1_pos (hquad_int.congr (Eventually.of_forall fun ω ↦ (hu_pow ω).symm))
    have hv_mem : MemLp v (ENNReal.ofReal r₂) μ :=
      memLp_of_rpow_integrable
        ((measurable_id.pow_const _).comp_aemeasurable hSm.aemeasurable).aestronglyMeasurable
        (fun ω ↦ Real.rpow_nonneg (tupleSqNorm_nonneg g ω) _) hr2_pos
        (hS_int.congr (Eventually.of_forall fun ω ↦ (hv_pow ω).symm))
    have hprod_eq : ∀ ω, u ω * v ω = ‖F_a ω‖ ^ p.toReal := fun ω ↦ by
      dsimp [u, v]
      by_cases hS0 : S ω = 0
      · have hF0 : ‖F_a ω‖ = 0 := le_antisymm
          ((hpt_cs ω).trans (by
            change ‖a‖ * S ω ^ (1 / 2 : ℝ) ≤ 0; rw [hS0, Real.zero_rpow (by norm_num), mul_zero]))
          (norm_nonneg _)
        rw [hS0, hF0, Real.zero_rpow hq.ne', mul_zero, zero_mul]
      · have hS_pos : 0 < S ω := lt_of_le_of_ne (tupleSqNorm_nonneg g ω) (Ne.symm hS0)
        rw [mul_right_comm, ← Real.rpow_add hS_pos,
          show (p.toReal / 2 - 1) * (p.toReal / 2) + (1 - p.toReal / 2) * (p.toReal / 2) = 0
            by ring, Real.rpow_zero, one_mul]
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Eventually.of_forall fun ω ↦ mul_nonneg (Real.rpow_nonneg (tupleSqNorm_nonneg g ω) _)
        (Real.rpow_nonneg (norm_nonneg _) _))
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (tupleSqNorm_nonneg g ω) _) hu_mem hv_mem
    rw [integral_congr_ae (Eventually.of_forall hprod_eq),
      integral_congr_ae (Eventually.of_forall hu_pow),
      integral_congr_ae (Eventually.of_forall hv_pow), hFa_norm, hquad] at hhold
    change _ ≤ _ * (lewisEnergy f) ^ (1 / r₂) at hhold
    rw [hf_eq] at hhold
    have hbound_pow : ‖∑ k, a k • f k‖ ^ p.toReal ≤ ‖a‖ ^ p.toReal := by
      refine hhold.trans_eq ?_
      rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) _) (sq_nonneg ‖a‖),
        ← Real.rpow_mul (Nat.cast_nonneg d), ← Real.rpow_mul (Nat.cast_nonneg d),
        ← Real.rpow_natCast ‖a‖ 2, ← Real.rpow_mul (norm_nonneg a),
        mul_right_comm _ (‖a‖ ^ _), ← Real.rpow_add (Nat.cast_pos.2 hd)]
      rw [show (p.toReal / 2 - 1) * (1 / r₁) + p.toReal / 2 * (1 / r₂) = 0 by
        dsimp [r₁, r₂]; field_simp; ring, Real.rpow_zero, one_mul,
        show ((2 : ℕ) : ℝ) * (1 / r₁) = p.toReal by dsimp [r₁]; field_simp]
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hq).1 hbound_pow
  have hlower : (d : ℝ) ^ (1 / 2 - p.toReal⁻¹) * ‖a‖ ≤ ‖∑ k, a k • f k‖ := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      have hmono : ∫ ω, S ω ^ (p.toReal / 2 - 1) * ‖F_a ω‖ ^ 2 ∂μ ≤
          ‖a‖ ^ (2 - p.toReal) * ∫ ω, ‖F_a ω‖ ^ p.toReal ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono hquad_int (hFa_int.const_mul _) fun ω ↦ ?_
        by_cases hF0 : ‖F_a ω‖ = 0
        · simp [hF0, hq.ne']
        · have hF_pos : 0 < ‖F_a ω‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hF0)
          have hS_ge : (‖F_a ω‖ / ‖a‖) ^ 2 ≤ S ω := by
            have := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) ha_pos.le)
              ((div_le_iff₀' ha_pos).2 (hpt_cs ω)) 2
            rwa [← Real.sqrt_eq_rpow, Real.sq_sqrt (tupleSqNorm_nonneg g ω)] at this
          have hpow_le := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (div_pos hF_pos ha_pos))
            hS_ge (by linarith : p.toReal / 2 - 1 ≤ 0)
          rw [← Real.rpow_natCast (‖F_a ω‖ / ‖a‖) 2,
            ← Real.rpow_mul (div_nonneg (norm_nonneg _) ha_pos.le),
            show ((2 : ℕ) : ℝ) * (p.toReal / 2 - 1) = p.toReal - 2 by ring,
            Real.div_rpow (norm_nonneg _) ha_pos.le] at hpow_le
          calc S ω ^ (p.toReal / 2 - 1) * ‖F_a ω‖ ^ 2
              ≤ (‖F_a ω‖ ^ (p.toReal - 2) / ‖a‖ ^ (p.toReal - 2)) * ‖F_a ω‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
            _ = ‖a‖ ^ (-(p.toReal - 2)) *
                  (‖F_a ω‖ ^ (p.toReal - 2) * ‖F_a ω‖ ^ (2 : ℝ)) := by
                rw [Real.rpow_neg ha_pos.le, Real.rpow_two, div_eq_mul_inv]; ring
            _ = ‖a‖ ^ (2 - p.toReal) * ‖F_a ω‖ ^ p.toReal := by
                rw [← Real.rpow_add hF_pos]; congr 2 <;> ring
      rw [hquad, hFa_norm] at hmono
      have hdiv :
          (d : ℝ) ^ (p.toReal / 2 - 1) * ‖a‖ ^ p.toReal ≤ ‖∑ k, a k • f k‖ ^ p.toReal :=
        le_of_mul_le_mul_left (hmono.trans_eq' <| by
          rw [mul_left_comm, ← Real.rpow_add ha_pos, ← Real.rpow_two]; congr 2; ring)
          (Real.rpow_pos_of_pos ha_pos _)
      calc (d : ℝ) ^ (1 / 2 - p.toReal⁻¹) * ‖a‖
          = ((d : ℝ) ^ (p.toReal / 2 - 1) * ‖a‖ ^ p.toReal) ^ p.toReal⁻¹ := by
            rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) _)
              (Real.rpow_nonneg (norm_nonneg _) _),
              ← Real.rpow_mul (Nat.cast_nonneg d), Real.rpow_rpow_inv (norm_nonneg a) hq.ne']
            congr 2; field_simp [hq.ne']
        _ ≤ (‖∑ k, a k • f k‖ ^ p.toReal) ^ p.toReal⁻¹ :=
            Real.rpow_le_rpow (by positivity) hdiv (inv_nonneg.2 hq.le)
        _ = ‖∑ k, a k • f k‖ := Real.rpow_rpow_inv (norm_nonneg _) hq.ne'
  exact ⟨hlower, hupper⟩

end LewisHelpersMain

section LewisMain

/-- **Lewis's Ellipsoid Theorem.** For `1 < p < ∞` and any finite-dimensional `𝕜`-subspace
`E` of `Lp 𝕜 p μ` (`𝕜 ∈ {ℝ, ℂ}`) of dimension `d = Module.finrank 𝕜 E`, there exists a
continuous linear equivalence `T : EuclideanSpace 𝕜 (Fin d) ≃L[𝕜] E` with `‖T‖ ≤ 1` and
`‖T.symm‖ ≤ d ^ |1/2 - p.toReal⁻¹|`. -/
theorem exists_lewis_equivalence {𝕜 Ω : Type*} [RCLike 𝕜] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (E : Submodule 𝕜 (Lp 𝕜 p μ)) [FiniteDimensional 𝕜 E] :
    ∃ T : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)) ≃L[𝕜] E,
      ‖(T : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)) →L[𝕜] E)‖ ≤ 1 ∧
        ‖(T.symm : E →L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)))‖ ≤
          (Module.finrank 𝕜 E : ℝ) ^ |(1 / 2 : ℝ) - p.toReal⁻¹| := by
  set d := Module.finrank 𝕜 E
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · have : Subsingleton E := by
      rw [← not_nontrivial_iff_subsingleton, ← Module.finrank_pos_iff (R := 𝕜) (M := E)]; omega
    have : Subsingleton (EuclideanSpace 𝕜 (Fin d)) := by
      rw [← not_nontrivial_iff_subsingleton,
        ← Module.finrank_pos_iff (R := 𝕜) (M := EuclideanSpace 𝕜 (Fin d))]; simp [hd0]
    exact ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [d]),
      (ContinuousLinearMap.opNorm_subsingleton _).trans_le zero_le_one,
      (ContinuousLinearMap.opNorm_subsingleton _).trans_le (Real.rpow_nonneg (Nat.cast_nonneg d) _)⟩
  · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
    let b := Module.finBasis 𝕜 E
    obtain ⟨f, hf_det, hf_eq, hf_max⟩ := exists_max_lewisEnergy_le hp hp_top hd b
    have horth := lewis_orthogonality_of_max hp hp_top hd b hf_det hf_eq hf_max
    let L_lin : EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] E :=
      { toFun := fun a ↦ ∑ k, a k • f k
        map_add' := fun a₁ a₂ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    have hlower_pos : ∃ c : ℝ, 0 < c ∧ ∀ a : EuclideanSpace 𝕜 (Fin d), c * ‖a‖ ≤ ‖L_lin a‖ := by
      rcases le_or_gt 2 p.toReal with hp2 | hp2
      · exact ⟨1, one_pos, fun a ↦ by
          rw [one_mul]; exact (norm_le_and_ge_of_two_le hp hp_top hp2 hd f hf_eq horth a).1⟩
      · exact ⟨(d : ℝ) ^ (1 / 2 - p.toReal⁻¹), Real.rpow_pos_of_pos (Nat.cast_pos.2 hd) _,
          fun a ↦ (norm_le_and_ge_of_lt_two hp hp_top hp2 hd f hf_eq horth a).1⟩
    obtain ⟨c, hc, hc_le⟩ := hlower_pos
    have hL_inj : Function.Injective L_lin := (injective_iff_map_eq_zero _).2 fun a ha ↦ by
      have h0 : ‖(0 : E)‖ = 0 := norm_zero
      exact norm_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_right (h0 ▸ ha ▸ hc_le a) hc) (norm_nonneg a))
    let L : EuclideanSpace 𝕜 (Fin d) ≃L[𝕜] E :=
      (L_lin.linearEquivOfInjective hL_inj (by simp [d])).toContinuousLinearEquiv
    have hL_apply : ∀ a, L a = ∑ k, a k • f k := fun _ ↦ rfl
    rcases le_or_gt 2 p.toReal with hp2 | hp2
    · have h0le : 0 ≤ 1 / 2 - p.toReal⁻¹ :=
        sub_nonneg.2 (inv_eq_one_div p.toReal ▸ one_div_le_one_div_of_le two_pos hp2)
      let α : ℝ := (d : ℝ) ^ (-(1 / 2 - p.toReal⁻¹))
      have hα_pos : 0 < α := Real.rpow_pos_of_pos (Nat.cast_pos.2 hd) _
      have hαk : (α : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hα_pos.ne'
      let S_eq : EuclideanSpace 𝕜 (Fin d) ≃L[𝕜] EuclideanSpace 𝕜 (Fin d) :=
        ContinuousLinearEquiv.equivOfInverse
          ((α : 𝕜) • ContinuousLinearMap.id 𝕜 _) (((α⁻¹ : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 _)
          (fun a ↦ by
            change ((α⁻¹ : ℝ) : 𝕜) • ((α : 𝕜) • a) = a
            rw [smul_smul, RCLike.ofReal_inv, inv_mul_cancel₀ hαk, one_smul])
          (fun a ↦ by
            change (α : 𝕜) • (((α⁻¹ : ℝ) : 𝕜) • a) = a
            rw [smul_smul, RCLike.ofReal_inv, mul_inv_cancel₀ hαk, one_smul])
      let T : EuclideanSpace 𝕜 (Fin d) ≃L[𝕜] E := S_eq.trans L
      refine ⟨T, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_,
        ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (Nat.cast_nonneg d) _) fun y ↦ ?_⟩
      · rw [one_mul]; change ‖L ((α : 𝕜) • a)‖ ≤ ‖a‖
        rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hα_pos, hL_apply]
        calc α * ‖∑ k, a k • f k‖
            ≤ α * ((d : ℝ) ^ (1 / 2 - p.toReal⁻¹) * ‖a‖) := mul_le_mul_of_nonneg_left
              (norm_le_and_ge_of_two_le hp hp_top hp2 hd f hf_eq horth a).2 hα_pos.le
          _ = ‖a‖ := by
              rw [← mul_assoc, show α * (d : ℝ) ^ (1 / 2 - p.toReal⁻¹) = 1 by
                dsimp [α]
                rw [← Real.rpow_add (Nat.cast_pos.2 hd), neg_add_cancel, Real.rpow_zero], one_mul]
      · have hTsymm : T.symm y = ((α⁻¹ : ℝ) : 𝕜) • L.symm y := by simp [T, S_eq]
        change ‖T.symm y‖ ≤ _
        rw [hTsymm, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hα_pos)]
        have hlo := (norm_le_and_ge_of_two_le hp hp_top hp2 hd f hf_eq horth (L.symm y)).1
        rw [← hL_apply, ContinuousLinearEquiv.apply_symm_apply] at hlo
        rw [show α⁻¹ = (d : ℝ) ^ |(1 / 2 : ℝ) - p.toReal⁻¹| by
          dsimp [α]; rw [← Real.rpow_neg (Nat.cast_nonneg d), neg_neg, abs_of_nonneg h0le]]
        exact mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    · have hle0 : 1 / 2 - p.toReal⁻¹ ≤ 0 :=
        sub_nonpos.2 (inv_eq_one_div p.toReal ▸ one_div_le_one_div_of_le hq hp2.le)
      refine ⟨L, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_,
        ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (Nat.cast_nonneg d) _) fun y ↦ ?_⟩
      · change ‖L a‖ ≤ 1 * ‖a‖; rw [one_mul, hL_apply]
        exact (norm_le_and_ge_of_lt_two hp hp_top hp2 hd f hf_eq horth a).2
      · have hlo := (norm_le_and_ge_of_lt_two hp hp_top hp2 hd f hf_eq horth (L.symm y)).1
        rw [← hL_apply, ContinuousLinearEquiv.apply_symm_apply] at hlo
        change ‖L.symm y‖ ≤ _; rw [abs_of_nonpos hle0]
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
        have hmul := mul_le_mul_of_nonneg_left hlo
          (Real.rpow_nonneg hd_pos.le (-(1 / 2 - p.toReal⁻¹)))
        rwa [← mul_assoc, ← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hmul

end LewisMain

section BanachMazurUnified

variable {𝕜 Ω : Type*} [RCLike 𝕜] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Strict exponent improvement in Lewis's theorem.** For `1 < p < ∞`,
`|1/2 - p⁻¹.toReal| < 1/2`. -/
theorem abs_half_sub_inv_toReal_lt_half {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    |(1 / 2 : ℝ) - p⁻¹.toReal| < 1 / 2 := by
  have hp1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hinv_pos : 0 < p⁻¹.toReal := ENNReal.toReal_inv p ▸ inv_pos.2 (zero_lt_one.trans hp1)
  have hinv_lt : p⁻¹.toReal < 1 := ENNReal.toReal_inv p ▸ inv_lt_one_of_one_lt₀ hp1
  rw [abs_lt]; constructor <;> linarith

/-- **Realizing equivalence for `1 ≤ p ≤ ∞`.** Every finite-dimensional `𝕜`-subspace `E` of
`Lp 𝕜 p μ` (`1 ≤ p ≤ ∞`) admits `T : EuclideanSpace 𝕜 (Fin d) ≃L[𝕜] E` with `‖T‖ ≤ 1` and
`‖T.symm‖ ≤ d ^ |1/2 - p⁻¹.toReal|`. -/
theorem exists_banachMazur_equivalence_le_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (E : Submodule 𝕜 (Lp 𝕜 p μ)) [FiniteDimensional 𝕜 E] :
    ∃ T : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)) ≃L[𝕜] E,
      ‖(T : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)) →L[𝕜] E)‖ ≤ 1 ∧
        ‖(T.symm : E →L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)))‖ ≤
          (Module.finrank 𝕜 E : ℝ) ^ |(1 / 2 : ℝ) - p⁻¹.toReal| := by
  by_cases hmid : 1 < p ∧ p ≠ ∞
  · rw [ENNReal.toReal_inv]; exact exists_lewis_equivalence hmid.1 hmid.2 E
  · have hexp : |(1 / 2 : ℝ) - p⁻¹.toReal| = 1 / 2 := by
      rcases (Fact.out : 1 ≤ p).eq_or_lt with rfl | hp1
      · norm_num
      · rw [not_and_or, not_lt, not_ne_iff] at hmid
        rcases hmid with h | rfl
        · exact absurd h hp1.not_ge
        · norm_num
    obtain ⟨T, hT⟩ := TauCeti.exists_isMaxVolumeEllipsoid
      (𝕜 := 𝕜) (E := EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E))) (F := E) (by simp)
    refine ⟨T, hT.norm_le_one, ?_⟩
    rw [hexp, ← Real.sqrt_eq_rpow]; simpa using hT.norm_symm_le_sqrt_finrank

/-- **Unified Banach–Mazur distance bound for finite-dimensional subspaces of `Lᵖ`
(`1 ≤ p ≤ ∞`).** For `1 ≤ p ≤ ∞` and any finite-dimensional `𝕜`-subspace `E` of `Lp 𝕜 p μ`
(`d = finrank 𝕜 E`), `banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin d)) E ≤ d ^ |1/2 - p⁻¹.toReal|`. -/
theorem banachMazurDist_euclideanSpace_submodule_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (E : Submodule 𝕜 (Lp 𝕜 p μ)) [FiniteDimensional 𝕜 E] :
    TauCeti.banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E))) E ≤
      (Module.finrank 𝕜 E : ℝ) ^ |(1 / 2 : ℝ) - p⁻¹.toReal| := by
  obtain ⟨T, hT1, hT2⟩ := exists_banachMazur_equivalence_le_rpow E
  exact (TauCeti.banachMazurDist_le T).trans
    ((mul_le_mul hT1 hT2 (by positivity) zero_le_one).trans_eq (one_mul _))

end BanachMazurUnified

section Witnesses

/-- **Positive `[Nontrivial]` witness (`d = 1`).** Any `1`-dimensional subspace `E` of
`Lp 𝕜 p μ` (`1 ≤ p ≤ ∞`) is at Banach–Mazur distance `1` from `EuclideanSpace 𝕜 (Fin 1)`. -/
theorem banachMazurDist_euclideanSpace_line_eq_one {𝕜 Ω : Type*} [RCLike 𝕜]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (E : Submodule 𝕜 (Lp 𝕜 p μ)) [FiniteDimensional 𝕜 E] (hE : Module.finrank 𝕜 E = 1) :
    TauCeti.banachMazurDist 𝕜 (EuclideanSpace 𝕜 (Fin 1)) E = 1 := by
  have hup := banachMazurDist_euclideanSpace_submodule_le (𝕜 := 𝕜) (μ := μ) E
  rw [hE] at hup; simp only [Nat.cast_one, Real.one_rpow] at hup
  exact le_antisymm hup
    (TauCeti.one_le_banachMazurDist ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [hE])⟩)

/-- Explicit `1`-dimensional unit-span witness on `Lp ℝ p (Measure.count : Measure (Fin 2))`. -/
theorem banachMazurDist_euclideanSpace_span_count_fin_two_eq_one {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    let e₀ : Lp ℝ p (Measure.count : Measure (Fin 2)) :=
      (MemLp.of_discrete (f := (Pi.single 0 1 : Fin 2 → ℝ))).toLp _
    Module.finrank ℝ
        (Submodule.span ℝ ({e₀} : Set (Lp ℝ p (Measure.count : Measure (Fin 2))))) = 1 ∧
      TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin 1))
        (Submodule.span ℝ ({e₀} : Set (Lp ℝ p (Measure.count : Measure (Fin 2))))) = 1 := by
  intro e₀
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have hae : e₀ =ᵐ[Measure.count] (Pi.single 0 1 : Fin 2 → ℝ) := MemLp.coeFn_toLp _
    have hpt : e₀ 0 = Pi.single (M := fun _ ↦ ℝ) 0 1 0 := (Measure.ae_count_iff.mp hae) 0
    have h0' : e₀ 0 = 0 := by simp [h0]
    norm_num [h0'] at hpt
  have hdim : Module.finrank ℝ
      (Submodule.span ℝ ({e₀} : Set (Lp ℝ p (Measure.count : Measure (Fin 2))))) = 1 :=
    finrank_span_singleton he₀
  exact ⟨hdim, banachMazurDist_euclideanSpace_line_eq_one _ hdim⟩

/-- **Negative / sharpness `[Nontrivial]` witness (`d = 2`, `p = 1`).** On
`Lp ℝ 1 (Measure.count : Measure (Fin 2))`, `⊤` has Banach–Mazur distance `√2 > 1` from
`EuclideanSpace ℝ (Fin 2)`, saturating `2 ^ |1/2 - 1| = √2`. -/
theorem banachMazurDist_euclideanSpace_fin_two_count_one :
    Module.finrank ℝ (⊤ : Submodule ℝ (Lp ℝ 1 (Measure.count : Measure (Fin 2)))) = 2 ∧
      TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin 2))
        (⊤ : Submodule ℝ (Lp ℝ 1 (Measure.count : Measure (Fin 2)))) = √2 ∧
      1 < TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin 2))
        (⊤ : Submodule ℝ (Lp ℝ 1 (Measure.count : Measure (Fin 2)))) := by
  let μ : Measure (Fin 2) := Measure.count
  let E : Submodule ℝ (Lp ℝ 1 μ) := ⊤
  have hmem : ∀ f : Fin 2 → ℝ, MemLp f 1 μ := fun _ ↦ MemLp.of_discrete
  let toL1 : (Fin 2 → ℝ) →ₗ[ℝ] Lp ℝ 1 μ :=
    { toFun := fun f ↦ (hmem f).toLp f
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(hmem (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp f) ((hmem g).toLp g),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2]; simp only [Pi.add_apply]; rw [h3, h4]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp f),
          (hmem f).coeFn_toLp] with x h1 h2 h3
        rw [h1]; dsimp only [RingHom.id_apply]; rw [h2]; simp only [Pi.smul_apply]; rw [h3] }
  have hnorm_toL1 : ∀ f : Fin 2 → ℝ, ‖toL1 f‖ = |f 0| + |f 1| := fun f ↦ by
    rw [L1.norm_eq_integral_norm]
    have hae : (fun x ↦ ‖(toL1 f) x‖) =ᵐ[μ] fun x ↦ |f x| :=
      ((hmem f).coeFn_toLp).mono fun x hx ↦ by simp [toL1, hx, Real.norm_eq_abs]
    rw [integral_congr_ae hae, integral_fintype Integrable.of_finite]
    simp [μ, Fin.sum_univ_two]
  have hbij : Function.Bijective toL1 := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun f hf ↦ ?_,
      fun u ↦ ⟨fun x ↦ u x, Lp.ext ?_⟩⟩
    · have h0 : ‖toL1 f‖ = 0 := by rw [hf, norm_zero]
      rw [hnorm_toL1] at h0
      ext i; fin_cases i <;> dsimp <;>
        exact abs_eq_zero.mp (by linarith [abs_nonneg (f 0), abs_nonneg (f 1)])
    · filter_upwards [(hmem (fun x ↦ u x)).coeFn_toLp] with x hx; exact hx
  have hfinLp : FiniteDimensional ℝ (Lp ℝ 1 μ) :=
    (LinearEquiv.ofBijective toL1 hbij).finiteDimensional
  have hdim_E : Module.finrank ℝ E = 2 := by
    rw [finrank_top]; simpa using (LinearEquiv.ofBijective toL1 hbij).finrank_eq.symm
  have hup : TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin 2)) E ≤ √2 := by
    have h := banachMazurDist_euclideanSpace_submodule_le (𝕜 := ℝ) (μ := μ) (p := 1) E
    rw [hdim_E] at h; rw [Real.sqrt_eq_rpow]; convert h using 2; norm_num
  have hlow : √2 ≤ TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin 2)) E := by
    rw [TauCeti.banachMazurDist_comm]
    have : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [hdim_E])⟩
    rw [TauCeti.le_banachMazurDist_iff]
    intro T
    let nT : ℝ := ‖(T : E →L[ℝ] EuclideanSpace ℝ (Fin 2))‖
    let nS : ℝ := ‖(T.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] E)‖
    let u₀ : E := ⟨toL1 (Pi.single 0 1), Submodule.mem_top⟩
    let u₁ : E := ⟨toL1 (Pi.single 1 1), Submodule.mem_top⟩
    have hu₀ : ‖u₀‖ = 1 := by change ‖toL1 (Pi.single 0 1)‖ = 1; rw [hnorm_toL1]; norm_num
    have hu₁ : ‖u₁‖ = 1 := by change ‖toL1 (Pi.single 1 1)‖ = 1; rw [hnorm_toL1]; norm_num
    have hadd : ‖u₀ + u₁‖ = 2 := by
      change ‖toL1 (Pi.single 0 1) + toL1 (Pi.single 1 1)‖ = 2; rw [← map_add, hnorm_toL1]; norm_num
    have hsub : ‖u₀ - u₁‖ = 2 := by
      change ‖toL1 (Pi.single 0 1) - toL1 (Pi.single 1 1)‖ = 2; rw [← map_sub, hnorm_toL1]; norm_num
    have hz₀ : ‖T u₀‖ ≤ nT := by simpa [hu₀] using T.toContinuousLinearMap.le_opNorm u₀
    have hz₁ : ‖T u₁‖ ≤ nT := by simpa [hu₁] using T.toContinuousLinearMap.le_opNorm u₁
    have hpara : ‖T u₀ + T u₁‖ ^ 2 + ‖T u₀ - T u₁‖ ^ 2 ≤ 4 * nT ^ 2 := by
      rw [parallelogram_law_with_norm ℝ (T u₀) (T u₁)]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hz₀ 2, pow_le_pow_left₀ (norm_nonneg _) hz₁ 2]
    have hstep : ∀ {w : EuclideanSpace ℝ (Fin 2)} {u : E},
        ‖w‖ ^ 2 ≤ 2 * nT ^ 2 → T.symm w = u → ‖u‖ = 2 → √2 ≤ nT * nS :=
      fun {w u} hw hTu hu ↦ by
        have h2 : (2 : ℝ) ≤ nS * ‖w‖ := by
          calc (2 : ℝ) = ‖T.symm w‖ := by rw [hTu, hu]
            _ ≤ nS * ‖w‖ := (T.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] E).le_opNorm w
        have h4 : (4 : ℝ) ≤ nS ^ 2 * ‖w‖ ^ 2 := by nlinarith [pow_le_pow_left₀ zero_le_two h2 2]
        have hsq : 2 ≤ (nT * nS) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg nS)]
        exact Real.sqrt_le_iff.2 ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _), hsq⟩
    rcases show ‖T u₀ + T u₁‖ ^ 2 ≤ 2 * nT ^ 2 ∨ ‖T u₀ - T u₁‖ ^ 2 ≤ 2 * nT ^ 2 by
        by_contra! hgt; linarith with hle | hle
    · exact hstep hle (by simp [map_add]) hadd
    · exact hstep hle (by simp [map_sub]) hsub
  have heq : TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin 2)) E = √2 := le_antisymm hup hlow
  exact ⟨hdim_E, heq, heq ▸ (Real.lt_sqrt (by norm_num)).2 (by norm_num)⟩

end Witnesses

end MeasureTheory.Lp
