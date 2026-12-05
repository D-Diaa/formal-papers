module

public import PaperLib.Analysis.OrthogonalPolynomials.Zernike
public import PaperLib.Analysis.OrthogonalPolynomials.ZernikeFourier
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Zernike `L²` Hilbert Basis and Completeness on the Unit Disk

Defines `Polynomial.validZernikeIndex`, `Polynomial.ValidZernikeIndex`, and the normalized unit-disk
probability measure `Polynomial.zernikeDiskMeasure` on `EuclideanSpace ℝ (Fin 2)`. Embeds
`Polynomial.zernikeDisk` into `MeasureTheory.Lp 𝕜 2 Polynomial.zernikeDiskMeasure` over any
`[RCLike 𝕜]`, proves orthonormality and `L²` completeness via polynomial-harmonic span closure and
Stone--Weierstrass on the closed unit disk, constructs `Polynomial.zernikeDiskHilbertBasis`, and
deduces Parseval identities, unit-disk completeness, a plane-wave Fourier Parseval identity, and
concrete positive and negative witnesses.

## Main declarations

* **Valid indices and disk measure**: `Polynomial.validZernikeIndex`,
  `Polynomial.validZernikeIndex_def`, `Polynomial.validZernikeIndex_iff`,
  `Polynomial.ValidZernikeIndex`, `Polynomial.zernikeDiskMeasure`,
  `Polynomial.zernikeDiskMeasure_def`, `Polynomial.zernikeDiskMeasure_univ`,
  `Polynomial.instIsProbabilityMeasureZernikeDiskMeasure`,
  `Polynomial.zernikeDiskMeasure_eq_closedBall`, `Polynomial.zernikeDiskMeasure_compl_closedBall`,
  `Polynomial.ae_zernikeDiskMeasure_iff`, `Polynomial.memLp_zernikeDiskMeasure_iff`,
  `Polynomial.integral_zernikeDiskMeasure_smul`, `Polynomial.integral_zernikeDiskMeasure`,
  `Polynomial.integral_zernikeDiskMeasure_rclike`.
* **Zernike `L²` modes and Hilbert basis**: `Polynomial.memLp_zernikeDisk`,
  `Polynomial.zernikeDiskLp`, `Polynomial.coeFn_zernikeDiskLp`,
  `Polynomial.orthonormal_zernikeDiskLp`, `Polynomial.zernikeDisk_span_orthogonal_eq_bot`,
  `Polynomial.zernikeDiskHilbertBasis`, `Polynomial.coe_zernikeDiskHilbertBasis`,
  `Polynomial.coeFn_zernikeDiskHilbertBasis`.
* **Completeness, Parseval, and witnesses**:
  `Polynomial.ae_eq_zero_zernikeDiskMeasure_of_forall_integral_mul_eq_zero`,
  `Polynomial.ae_eq_zero_of_forall_integral_zernikeDisk_mul_eq_zero`,
  `Polynomial.hasSum_repr_zernikeDisk`, `Polynomial.hasSum_sq_repr_zernikeDisk`,
  `Polynomial.tsum_sq_repr_zernikeDisk`, `Polynomial.tsum_normSq_fourier_zernikeDisk_eq_one`,
  `Polynomial.zernikeDisk_parseval_const_one_witness`, `Polynomial.not_validZernikeIndex_two_one`,
  `Polynomial.not_validZernikeIndex_one_two`.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Real ENNReal BoundedContinuousFunction

namespace Polynomial

section MeasureAndIndex

/-- Valid Zernike mode index condition on `(n, m) : ℕ × ℤ`: `|m| ≤ n` and `2 ∣ (n - |m|)`. -/
def validZernikeIndex (n : ℕ) (m : ℤ) : Prop := m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0

/-- Definitional formula for `Polynomial.validZernikeIndex`. -/
theorem validZernikeIndex_def (n : ℕ) (m : ℤ) :
    validZernikeIndex n m = (m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0) := by rfl

/-- Characterization of `Polynomial.validZernikeIndex`. -/
@[simp, grind =] theorem validZernikeIndex_iff (n : ℕ) (m : ℤ) :
    validZernikeIndex n m ↔ m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0 := Iff.rfl

/-- Canonical subtype of valid Zernike mode indices `(n, m) : ℕ × ℤ`. -/
abbrev ValidZernikeIndex : Type := { p : ℕ × ℤ // validZernikeIndex p.1 p.2 }

/-- Normalized Lebesgue area measure `π⁻¹ • volume.restrict (Metric.ball 0 1)` on the unit
disk in `EuclideanSpace ℝ (Fin 2)`. -/
def zernikeDiskMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Metric.ball 0 1)

/-- Definitional formula for `Polynomial.zernikeDiskMeasure`. -/
theorem zernikeDiskMeasure_def :
    zernikeDiskMeasure = (ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Metric.ball 0 1) := by rfl

/-- Total mass `zernikeDiskMeasure Set.univ = 1`. -/
theorem zernikeDiskMeasure_univ : zernikeDiskMeasure Set.univ = 1 := by
  rw [zernikeDiskMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top]

/-- `Polynomial.zernikeDiskMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsProbabilityMeasureZernikeDiskMeasure : IsProbabilityMeasure zernikeDiskMeasure :=
  ⟨zernikeDiskMeasure_univ⟩

/-- Closed-ball representation of `zernikeDiskMeasure`, using that the unit sphere has Haar
measure zero. -/
theorem zernikeDiskMeasure_eq_closedBall :
    zernikeDiskMeasure = (ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Metric.closedBall 0 1) := by
  rw [zernikeDiskMeasure_def]; congr 1
  refine Measure.restrict_congr_set (MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩)
  · rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
  · rw [Metric.closedBall_sdiff_ball, Measure.addHaar_sphere volume 0 1]

/-- The complement of `Metric.closedBall 0 1` has `zernikeDiskMeasure` zero. -/
theorem zernikeDiskMeasure_compl_closedBall :
    zernikeDiskMeasure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 0 := by
  rw [zernikeDiskMeasure_eq_closedBall, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_closedBall.compl, Set.compl_inter_self,
    measure_empty, mul_zero]

/-- Almost-everywhere equivalence between `zernikeDiskMeasure` and
`volume.restrict (Metric.ball 0 1)`. -/
theorem ae_zernikeDiskMeasure_iff {p : EuclideanSpace ℝ (Fin 2) → Prop} :
    (∀ᵐ x ∂zernikeDiskMeasure, p x) ↔ ∀ᵐ x ∂(volume.restrict (Metric.ball 0 1)), p x := by
  rw [zernikeDiskMeasure_def]
  exact Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

/-- Equivalence of `MemLp` with respect to `zernikeDiskMeasure` and
`volume.restrict (Metric.ball 0 1)`. -/
theorem memLp_zernikeDiskMeasure_iff {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E} {p : ℝ≥0∞} :
    MemLp f p zernikeDiskMeasure ↔ MemLp f p (volume.restrict (Metric.ball 0 1)) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hvol : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        ENNReal.ofReal Real.pi • zernikeDiskMeasure := by
      rw [zernikeDiskMeasure_def, smul_smul,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top,
        one_smul]
    exact hvol ▸ hf.smul_measure ENNReal.ofReal_ne_top
  · rw [zernikeDiskMeasure_def]
    exact hf.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')

/-- Integration with respect to `zernikeDiskMeasure` for maps into a normed real vector space. -/
theorem integral_zernikeDiskMeasure_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : EuclideanSpace ℝ (Fin 2) → G) :
    ∫ x, f x ∂zernikeDiskMeasure = (1 / Real.pi) • ∫ x in Metric.ball 0 1, f x := by
  rw [zernikeDiskMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.pi_pos.le, one_div]

/-- Integration with respect to `zernikeDiskMeasure` for real-valued functions. -/
theorem integral_zernikeDiskMeasure (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, f x ∂zernikeDiskMeasure = (1 / Real.pi) * ∫ x in Metric.ball 0 1, f x := by
  simpa only [smul_eq_mul] using integral_zernikeDiskMeasure_smul f

/-- Integration with respect to `zernikeDiskMeasure` for `[RCLike 𝕜]`-valued functions. -/
theorem integral_zernikeDiskMeasure_rclike {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin 2) → 𝕜) :
    ∫ x, f x ∂zernikeDiskMeasure =
      (algebraMap ℝ 𝕜 (1 / Real.pi)) * ∫ x in Metric.ball 0 1, f x := by
  rw [integral_zernikeDiskMeasure_smul, Algebra.smul_def]

end MeasureAndIndex

section LpModes

/-- Every real Cartesian Zernike mode `zernikeDisk n m` belongs to `ℒ²(zernikeDiskMeasure)` over
any `[RCLike 𝕜]`. -/
theorem memLp_zernikeDisk (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (m : ℤ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (algebraMap ℝ 𝕜) (zernikeDisk n m x))
      2 zernikeDiskMeasure := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      (algebraMap ℝ 𝕜) (zernikeDisk n m x) := by
    simp_rw [RCLike.algebraMap_eq_ofReal]
    exact RCLike.continuous_ofReal.comp (continuous_zernikeDisk n m)
  refine MemLp.of_bound hcont.aestronglyMeasurable (zernikeNormConst n m) ?_
  filter_upwards [compl_mem_ae_iff.mpr zernikeDiskMeasure_compl_closedBall] with x hx
  simpa only [RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, Real.norm_eq_abs] using
    abs_zernikeDisk_le n m (Set.notMem_compl_iff.mp hx)

/-- The `Lp 𝕜 2 zernikeDiskMeasure` class of the Cartesian Zernike mode `zernikeDisk n m`. -/
def zernikeDiskLp (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (m : ℤ) : Lp 𝕜 2 zernikeDiskMeasure :=
  (memLp_zernikeDisk 𝕜 n m).toLp _

/-- Almost-everywhere evaluation of `Polynomial.zernikeDiskLp` under `zernikeDiskMeasure`. -/
theorem coeFn_zernikeDiskLp (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (m : ℤ) :
    ⇑(zernikeDiskLp 𝕜 n m) =ᵐ[zernikeDiskMeasure]
      fun x ↦ (algebraMap ℝ 𝕜) (zernikeDisk n m x) := (memLp_zernikeDisk 𝕜 n m).coeFn_toLp

/-- The family `{ zernikeDiskLp 𝕜 k.1.1 k.1.2 | k : ValidZernikeIndex }` is orthonormal in
`Lp 𝕜 2 zernikeDiskMeasure` for any `[RCLike 𝕜]`. -/
theorem orthonormal_zernikeDiskLp (𝕜 : Type*) [RCLike 𝕜] :
    Orthonormal 𝕜 (fun k : ValidZernikeIndex ↦ zernikeDiskLp 𝕜 k.1.1 k.1.2) := by
  rw [orthonormal_iff_ite]; intro i j; rw [MeasureTheory.L2.inner_def]
  have hcongr : ∫ x, inner 𝕜 (zernikeDiskLp 𝕜 i.1.1 i.1.2 x) (zernikeDiskLp 𝕜 j.1.1 j.1.2 x)
      ∂zernikeDiskMeasure =
      ∫ x, ((zernikeDisk i.1.1 i.1.2 x * zernikeDisk j.1.1 j.1.2 x : ℝ) : 𝕜)
        ∂zernikeDiskMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_zernikeDiskLp 𝕜 i.1.1 i.1.2, coeFn_zernikeDiskLp 𝕜 j.1.1 j.1.2]
      with x hix hjx
    rw [hix, hjx]; simp only [RCLike.algebraMap_eq_ofReal]
    rw [RCLike.inner_apply, RCLike.conj_ofReal, RCLike.ofReal_mul, mul_comm]
  rw [hcongr, integral_ofReal, integral_zernikeDiskMeasure,
    integral_zernikeDisk_mul i.2.1 i.2.2 j.2.1 j.2.2]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    simp [hij, hval]

end LpModes

section CompletenessAndHilbertBasis

private abbrev ClosedUnitDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

private def coordComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨x 0, x 1⟩

private def zernikeDiskOnK (n : ℕ) (m : ℤ) : C(ClosedUnitDisk, ℝ) :=
  ⟨fun x ↦ zernikeDisk n m x.1, (continuous_zernikeDisk n m).comp continuous_subtype_val⟩

private def zernikeDiskSpanK : Submodule ℝ C(ClosedUnitDisk, ℝ) :=
  Submodule.span ℝ (Set.range fun k : ValidZernikeIndex ↦ zernikeDiskOnK k.1.1 k.1.2)

private lemma zernikeDiskOnK_mem_span (n : ℕ) (m : ℤ) : zernikeDiskOnK n m ∈ zernikeDiskSpanK := by
  by_cases h : validZernikeIndex n m
  · exact Submodule.subset_span ⟨⟨(n, m), h⟩, rfl⟩
  · rw [validZernikeIndex_iff] at h
    exact (show zernikeDiskOnK n m = 0 by ext x; exact zernikeDisk_of_not h x.1) ▸
      zernikeDiskSpanK.zero_mem

private lemma continuous_coordComplex_pow (m : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (coordComplex x) ^ m) := by
  have hz : Continuous coordComplex := by
    rw [show coordComplex = fun x : EuclideanSpace ℝ (Fin 2) ↦
        (x 0 : ℂ) + (x 1 : ℂ) * Complex.I by ext x; apply Complex.ext <;> simp [coordComplex]]
    exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).add
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).mul
        continuous_const)
  exact hz.pow m

private def polyHarmonicOnK (p : ℝ[X]) (m : ℕ) (f : ℂ → ℝ) (hf : Continuous f) :
    C(ClosedUnitDisk, ℝ) :=
  ⟨fun x ↦ p.eval (x.1 0 ^ 2 + x.1 1 ^ 2) * f ((coordComplex x.1) ^ m), by
    have hsub : Continuous (Subtype.val : ClosedUnitDisk → EuclideanSpace ℝ (Fin 2)) :=
      continuous_subtype_val
    have hrad := (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hsub).pow 2).add
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hsub).pow 2)
    exact (p.continuous.comp hrad).mul (hf.comp ((continuous_coordComplex_pow m).comp hsub))⟩

private abbrev polyHarmonicReOnK (p : ℝ[X]) (m : ℕ) : C(ClosedUnitDisk, ℝ) :=
  polyHarmonicOnK p m Complex.re Complex.continuous_re

private abbrev polyHarmonicImOnK (p : ℝ[X]) (m : ℕ) : C(ClosedUnitDisk, ℝ) :=
  polyHarmonicOnK p m Complex.im Complex.continuous_im

private lemma polyHarmonicReOnK_jacobi (k m : ℕ) :
    polyHarmonicReOnK ((jacobiPoly ℝ 0 (m : ℝ) k).comp (2 * X - 1)) m =
      (zernikeNormConst (2 * k + m) (m : ℤ))⁻¹ • zernikeDiskOnK (2 * k + m) (m : ℤ) := by
  ext x
  have hnc := (zernikeNormConst_pos (2 * k + m) (m : ℤ)).ne'
  have hz := zernikeDisk_eq_complex (n := 2 * k + m) (m := (m : ℤ))
    (by rw [Int.natAbs_natCast]; omega) (by rw [Int.natAbs_natCast]; omega) x.1
  simp only [Int.natAbs_natCast, show (2 * k + m - m) / 2 = k by omega,
    show (0 : ℤ) ≤ (m : ℤ) from Int.natCast_nonneg m, ↓reduceIte] at hz
  simp only [polyHarmonicReOnK, polyHarmonicOnK, zernikeDiskOnK, ContinuousMap.coe_mk,
    ContinuousMap.smul_apply, smul_eq_mul, eval_comp, eval_sub, eval_mul, eval_ofNat, eval_X,
    eval_one, hz, coordComplex]
  field_simp [hnc]

private lemma polyHarmonicImOnK_jacobi (k : ℕ) {m : ℕ} (hm : 0 < m) :
    polyHarmonicImOnK ((jacobiPoly ℝ 0 (m : ℝ) k).comp (2 * X - 1)) m =
      (zernikeNormConst (2 * k + m) (-(m : ℤ)))⁻¹ • zernikeDiskOnK (2 * k + m) (-(m : ℤ)) := by
  ext x
  have hnc := (zernikeNormConst_pos (2 * k + m) (-(m : ℤ))).ne'
  have hz := zernikeDisk_eq_complex (n := 2 * k + m) (m := -(m : ℤ))
    (by rw [Int.natAbs_neg, Int.natAbs_natCast]; omega)
    (by rw [Int.natAbs_neg, Int.natAbs_natCast]; omega) x.1
  simp only [Int.natAbs_neg, Int.natAbs_natCast, show (2 * k + m - m) / 2 = k by omega,
    show ¬ (0 : ℤ) ≤ -(m : ℤ) by omega, ↓reduceIte] at hz
  simp only [polyHarmonicImOnK, polyHarmonicOnK, zernikeDiskOnK, ContinuousMap.coe_mk,
    ContinuousMap.smul_apply, smul_eq_mul, eval_comp, eval_sub, eval_mul, eval_ofNat, eval_X,
    eval_one, hz, coordComplex]
  field_simp [hnc]

private lemma natDegree_jacobi_comp_two_X_sub_one (m k : ℕ) :
    ((jacobiPoly ℝ 0 (m : ℝ) k).comp (2 * X - 1)).natDegree = k := by
  have h2X : (2 * X : ℝ[X]) = C (2 : ℝ) * X := by simp [C_ofNat]
  have hdeg2X : (C (2 : ℝ) * X : ℝ[X]).natDegree = 1 := natDegree_C_mul_X (2 : ℝ) (by norm_num)
  have hlin : (2 * X - 1 : ℝ[X]).natDegree = 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one, h2X, hdeg2X]; omega),
      h2X, hdeg2X]
  rw [natDegree_comp, natDegree_jacobiPoly_of_gt_neg_one (α := 0) (β := (m : ℝ))
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m]) k, hlin, mul_one]

private lemma polyHarmonicRe_and_Im_mem_span (m : ℕ) :
    ∀ d : ℕ, ∀ p : ℝ[X], p.natDegree ≤ d →
      polyHarmonicReOnK p m ∈ zernikeDiskSpanK ∧ polyHarmonicImOnK p m ∈ zernikeDiskSpanK := by
  have hJ_mem : ∀ k : ℕ, polyHarmonicReOnK ((jacobiPoly ℝ 0 (m : ℝ) k).comp (2 * X - 1)) m ∈
      zernikeDiskSpanK ∧
      polyHarmonicImOnK ((jacobiPoly ℝ 0 (m : ℝ) k).comp (2 * X - 1)) m ∈ zernikeDiskSpanK :=
    fun k ↦ ⟨polyHarmonicReOnK_jacobi k m ▸ zernikeDiskSpanK.smul_mem _
        (zernikeDiskOnK_mem_span (2 * k + m) (m : ℤ)), by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact (show polyHarmonicImOnK _ 0 = 0 by ext x; simp [polyHarmonicOnK]) ▸
          zernikeDiskSpanK.zero_mem
      · exact polyHarmonicImOnK_jacobi k hm ▸ zernikeDiskSpanK.smul_mem _
          (zernikeDiskOnK_mem_span (2 * k + m) (-(m : ℤ)))⟩
  intro d; induction d with
  | zero =>
    intro p hp
    have hp_const : p = C (p.coeff 0) := eq_C_of_natDegree_le_zero hp
    refine ⟨?_, ?_⟩
    · rw [show polyHarmonicReOnK p m =
          (p.coeff 0) • polyHarmonicReOnK ((jacobiPoly ℝ 0 (m : ℝ) 0).comp (2 * X - 1)) m by
        ext x; conv_lhs => rw [hp_const]
        simp [polyHarmonicOnK, jacobiPoly_zero]]
      exact zernikeDiskSpanK.smul_mem _ (hJ_mem 0).1
    · rw [show polyHarmonicImOnK p m =
          (p.coeff 0) • polyHarmonicImOnK ((jacobiPoly ℝ 0 (m : ℝ) 0).comp (2 * X - 1)) m by
        ext x; conv_lhs => rw [hp_const]
        simp [polyHarmonicOnK, jacobiPoly_zero]]
      exact zernikeDiskSpanK.smul_mem _ (hJ_mem 0).2
  | succ d ih =>
    intro p hp
    by_cases hpd : p.natDegree ≤ d
    · exact ih p hpd
    · have hp_deg : p.natDegree = d + 1 := by omega
      have hp_ne : p ≠ 0 := by intro h0; subst h0; simp at hp_deg
      set J : ℝ[X] := (jacobiPoly ℝ 0 (m : ℝ) (d + 1)).comp (2 * X - 1)
      have hJ_deg : J.natDegree = d + 1 := natDegree_jacobi_comp_two_X_sub_one m (d + 1)
      have hJ_ne : J ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hJ_deg; omega
      set c : ℝ := p.leadingCoeff / J.leadingCoeff
      have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hp_ne)
        (leadingCoeff_ne_zero.mpr hJ_ne)
      have hcJ : C c * J ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc0) hJ_ne
      set r : ℝ[X] := p - C c * J
      have hr_deg : r.natDegree ≤ d := by
        by_cases hr0 : r = 0
        · simp [hr0]
        · have hdeg_same : p.degree = (C c * J).degree := by
            rw [degree_eq_natDegree hp_ne, degree_eq_natDegree hcJ, hp_deg, natDegree_C_mul hc0,
              hJ_deg]
          have hlc_same : p.leadingCoeff = (C c * J).leadingCoeff := by
            rw [leadingCoeff_mul, leadingCoeff_C,
              div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hJ_ne)]
          have hr_lt := degree_sub_lt_left hdeg_same hp_ne hlc_same
          rw [degree_eq_natDegree hp_ne, hp_deg] at hr_lt
          exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hr0).mpr hr_lt)
      obtain ⟨ihr1, ihr2⟩ := ih r hr_deg
      refine ⟨?_, ?_⟩
      · rw [show polyHarmonicReOnK p m = c • polyHarmonicReOnK J m + polyHarmonicReOnK r m by
          ext x; simp [polyHarmonicOnK, r]; ring]
        exact zernikeDiskSpanK.add_mem (zernikeDiskSpanK.smul_mem _ (hJ_mem (d + 1)).1) ihr1
      · rw [show polyHarmonicImOnK p m = c • polyHarmonicImOnK J m + polyHarmonicImOnK r m by
          ext x; simp [polyHarmonicOnK, r]; ring]
        exact zernikeDiskSpanK.add_mem (zernikeDiskSpanK.smul_mem _ (hJ_mem (d + 1)).2) ihr2

private lemma coordComplex_pow_mul_star (k₁ k₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (coordComplex x ^ k₁ * star (coordComplex x ^ k₂)).re =
      (x 0 ^ 2 + x 1 ^ 2) ^ min k₁ k₂ * (coordComplex x ^ (max k₁ k₂ - min k₁ k₂)).re ∧
    (coordComplex x ^ k₁ * star (coordComplex x ^ k₂)).im =
      (if k₂ ≤ k₁ then (1 : ℝ) else -1) *
        ((x 0 ^ 2 + x 1 ^ 2) ^ min k₁ k₂ * (coordComplex x ^ (max k₁ k₂ - min k₁ k₂)).im) := by
  set z := coordComplex x
  have hzz : z * star z = ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_apply]; simp [z, coordComplex]; ring
  have hpow : ∀ {a b : ℕ}, a ≤ b → z ^ b * star (z ^ a) =
      (((x 0 ^ 2 + x 1 ^ 2) ^ a : ℝ) : ℂ) * z ^ (b - a) := fun {a b} hab ↦ by
    rw [Complex.ofReal_pow, ← hzz, mul_pow, ← star_pow, mul_right_comm (z ^ a), ← pow_add,
      Nat.add_sub_of_le hab]
  by_cases hle : k₂ ≤ k₁
  · simp only [hle, ↓reduceIte, one_mul, min_eq_right hle, max_eq_left hle, hpow hle,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, and_self]
  · have hlt : k₁ ≤ k₂ := Nat.le_of_not_ge hle
    simp only [hle, ↓reduceIte, neg_one_mul, min_eq_left hlt, max_eq_right hlt]
    have hre : (z ^ k₁ * star (z ^ k₂)).re = (z ^ k₂ * star (z ^ k₁)).re := by
      simpa [star_mul, star_star, mul_comm] using (Complex.conj_re (z ^ k₁ * star (z ^ k₂))).symm
    have him : (z ^ k₂ * star (z ^ k₁)).im = -(z ^ k₁ * star (z ^ k₂)).im := by
      simpa [star_mul, star_star, mul_comm] using Complex.conj_im (z ^ k₁ * star (z ^ k₂))
    rw [hre, show (z ^ k₁ * star (z ^ k₂)).im = -(z ^ k₂ * star (z ^ k₁)).im by linarith,
      hpow hlt, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨rfl, rfl⟩

private lemma zernikeDiskOnK_mul_mem_span (i j : ValidZernikeIndex) :
    zernikeDiskOnK i.1.1 i.1.2 * zernikeDiskOnK j.1.1 j.1.2 ∈ zernikeDiskSpanK := by
  set n₁ := i.1.1; set m₁ := i.1.2; set n₂ := j.1.1; set m₂ := j.1.2
  set k₁ := m₁.natAbs; set k₂ := m₂.natAbs
  set c := zernikeNormConst n₁ m₁ * zernikeNormConst n₂ m₂
  set P₁ : ℝ[X] := (jacobiPoly ℝ 0 (k₁ : ℝ) ((n₁ - k₁) / 2)).comp (2 * X - 1)
  set P₂ : ℝ[X] := (jacobiPoly ℝ 0 (k₂ : ℝ) ((n₂ - k₂) / 2)).comp (2 * X - 1)
  set Q₁ : ℝ[X] := C (c / 2) * (P₁ * P₂)
  set Q₂ : ℝ[X] := C (c / 2) * (P₁ * P₂ * X ^ min k₁ k₂)
  set sgn : ℝ := if k₂ ≤ k₁ then 1 else -1
  obtain ⟨hQ₁_re, hQ₁_im⟩ := polyHarmonicRe_and_Im_mem_span (k₁ + k₂) Q₁.natDegree Q₁ le_rfl
  obtain ⟨hQ₂_re, hQ₂_im⟩ :=
    polyHarmonicRe_and_Im_mem_span (max k₁ k₂ - min k₁ k₂) Q₂.natDegree Q₂ le_rfl
  have hprod_base : ∀ x : ClosedUnitDisk,
      zernikeDiskOnK n₁ m₁ x * zernikeDiskOnK n₂ m₂ x =
        c * (P₁.eval (x.1 0 ^ 2 + x.1 1 ^ 2) * P₂.eval (x.1 0 ^ 2 + x.1 1 ^ 2)) *
          ((if 0 ≤ m₁ then (coordComplex x.1 ^ k₁).re else (coordComplex x.1 ^ k₁).im) *
           (if 0 ≤ m₂ then (coordComplex x.1 ^ k₂).re else (coordComplex x.1 ^ k₂).im)) := by
    intro x; change zernikeDisk n₁ m₁ x.1 * zernikeDisk n₂ m₂ x.1 = _
    rw [zernikeDisk_eq_complex i.2.1 i.2.2, zernikeDisk_eq_complex j.2.1 j.2.2]
    simp only [c, P₁, P₂, k₁, k₂, coordComplex, eval_comp, eval_sub, eval_mul, eval_ofNat, eval_X,
      eval_one]; ring
  by_cases hm₁ : 0 ≤ m₁ <;> by_cases hm₂ : 0 ≤ m₂
  · rw [show zernikeDiskOnK n₁ m₁ * zernikeDiskOnK n₂ m₂ =
        polyHarmonicReOnK Q₁ (k₁ + k₂) + polyHarmonicReOnK Q₂ (max k₁ k₂ - min k₁ k₂) by
      ext x; rw [ContinuousMap.mul_apply, hprod_base x]
      simp only [hm₁, hm₂, ↓reduceIte, show ∀ w u : ℂ,
        w.re * u.re = (1 / 2 : ℝ) * ((w * u).re + (w * star u).re) from
        fun w u ↦ by simp [Complex.mul_re]; ring, ← pow_add,
        (coordComplex_pow_mul_star k₁ k₂ x.1).1, ContinuousMap.add_apply, polyHarmonicOnK,
        ContinuousMap.coe_mk, Q₁, Q₂, eval_mul, eval_C, eval_pow, eval_X]; ring]
    exact zernikeDiskSpanK.add_mem hQ₁_re hQ₂_re
  · rw [show zernikeDiskOnK n₁ m₁ * zernikeDiskOnK n₂ m₂ =
        polyHarmonicImOnK Q₁ (k₁ + k₂) + (-sgn) • polyHarmonicImOnK Q₂ (max k₁ k₂ - min k₁ k₂) by
      ext x; rw [ContinuousMap.mul_apply, hprod_base x]
      simp only [hm₁, hm₂, ↓reduceIte, show ∀ w u : ℂ,
        w.re * u.im = (1 / 2 : ℝ) * ((w * u).im - (w * star u).im) from
        fun w u ↦ by simp [Complex.mul_im]; ring, ← pow_add,
        (coordComplex_pow_mul_star k₁ k₂ x.1).2, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        smul_eq_mul, polyHarmonicOnK, ContinuousMap.coe_mk, Q₁, Q₂, sgn, eval_mul, eval_C,
        eval_pow, eval_X]; ring]
    exact zernikeDiskSpanK.add_mem hQ₁_im (zernikeDiskSpanK.smul_mem _ hQ₂_im)
  · rw [show zernikeDiskOnK n₁ m₁ * zernikeDiskOnK n₂ m₂ =
        polyHarmonicImOnK Q₁ (k₁ + k₂) + sgn • polyHarmonicImOnK Q₂ (max k₁ k₂ - min k₁ k₂) by
      ext x; rw [ContinuousMap.mul_apply, hprod_base x]
      simp only [hm₁, hm₂, ↓reduceIte, show ∀ w u : ℂ,
        w.im * u.re = (1 / 2 : ℝ) * ((w * u).im + (w * star u).im) from
        fun w u ↦ by simp [Complex.mul_im]; ring, ← pow_add,
        (coordComplex_pow_mul_star k₁ k₂ x.1).2, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        smul_eq_mul, polyHarmonicOnK, ContinuousMap.coe_mk, Q₁, Q₂, sgn, eval_mul, eval_C,
        eval_pow, eval_X]; ring]
    exact zernikeDiskSpanK.add_mem hQ₁_im (zernikeDiskSpanK.smul_mem _ hQ₂_im)
  · rw [show zernikeDiskOnK n₁ m₁ * zernikeDiskOnK n₂ m₂ =
        polyHarmonicReOnK Q₂ (max k₁ k₂ - min k₁ k₂) - polyHarmonicReOnK Q₁ (k₁ + k₂) by
      ext x; rw [ContinuousMap.mul_apply, hprod_base x]
      simp only [hm₁, hm₂, ↓reduceIte, show ∀ w u : ℂ,
        w.im * u.im = (1 / 2 : ℝ) * ((w * star u).re - (w * u).re) from
        fun w u ↦ by simp [Complex.mul_re]; ring, ← pow_add,
        (coordComplex_pow_mul_star k₁ k₂ x.1).1, ContinuousMap.sub_apply, polyHarmonicOnK,
        ContinuousMap.coe_mk, Q₁, Q₂, eval_mul, eval_C, eval_pow, eval_X]; ring]
    exact zernikeDiskSpanK.sub_mem hQ₂_re hQ₁_re

private def zernikeDiskSubalgebraK : Subalgebra ℝ C(ClosedUnitDisk, ℝ) where
  carrier := zernikeDiskSpanK
  add_mem' := zernikeDiskSpanK.add_mem
  zero_mem' := zernikeDiskSpanK.zero_mem
  mul_mem' {f g} hf hg := by
    refine Submodule.span_induction ?_ (by rw [zero_mul]; exact zernikeDiskSpanK.zero_mem)
      (fun u v _ _ hu hv ↦ by rw [add_mul]; exact zernikeDiskSpanK.add_mem hu hv)
      (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact zernikeDiskSpanK.smul_mem c hu) hf
    rintro _ ⟨i, rfl⟩
    exact Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ zernikeDiskOnK_mul_mem_span i j)
      (by rw [mul_zero]; exact zernikeDiskSpanK.zero_mem)
      (fun u v _ _ hu hv ↦ by rw [mul_add]; exact zernikeDiskSpanK.add_mem hu hv)
      (fun c u _ hu ↦ by rw [mul_smul_comm]; exact zernikeDiskSpanK.smul_mem c hu) hg
  one_mem' := (show (1 : C(ClosedUnitDisk, ℝ)) = zernikeDiskOnK 0 0 by
    ext x; exact (zernikeDisk_zero_zero x.1).symm) ▸ zernikeDiskOnK_mem_span 0 0
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, show (1 : C(ClosedUnitDisk, ℝ)) = zernikeDiskOnK 0 0 by
      ext x; exact (zernikeDisk_zero_zero x.1).symm]
    exact zernikeDiskSpanK.smul_mem r (zernikeDiskOnK_mem_span 0 0)

private lemma zernikeDiskSubalgebraK_separatesPoints :
    zernikeDiskSubalgebraK.SeparatesPoints := fun x y hxy ↦ by
  have hne : ∃ i : Fin 2, x.1 i ≠ y.1 i := by
    by_contra hall; push Not at hall; exact Subtype.coe_ne_coe.mpr hxy (PiLp.ext hall)
  rcases hne with ⟨i, hi⟩
  fin_cases i
  · exact ⟨⇑((1 / 2 : ℝ) • zernikeDiskOnK 1 1), ⟨(1 / 2 : ℝ) • zernikeDiskOnK 1 1,
      zernikeDiskSpanK.smul_mem _ (zernikeDiskOnK_mem_span 1 1), rfl⟩,
      by simpa [zernikeDiskOnK, zernikeDisk_one_one] using hi⟩
  · exact ⟨⇑((1 / 2 : ℝ) • zernikeDiskOnK 1 (-1)), ⟨(1 / 2 : ℝ) • zernikeDiskOnK 1 (-1),
      zernikeDiskSpanK.smul_mem _ (zernikeDiskOnK_mem_span 1 (-1)), rfl⟩,
      by simpa [zernikeDiskOnK, zernikeDisk_one_neg_one] using hi⟩

private lemma coeFn_finsupp_zernikeDiskLp {𝕜 : Type*} [RCLike 𝕜] (c : ValidZernikeIndex →₀ ℝ) :
    ⇑(∑ k ∈ c.support, (algebraMap ℝ 𝕜 (c k)) • zernikeDiskLp 𝕜 k.1.1 k.1.2)
      =ᵐ[zernikeDiskMeasure]
      fun x ↦ (algebraMap ℝ 𝕜) (∑ k ∈ c.support, c k * zernikeDisk k.1.1 k.1.2 x) := by
  classical
  have hs : ∀ s : Finset ValidZernikeIndex,
      ⇑(∑ k ∈ s, (algebraMap ℝ 𝕜 (c k)) • zernikeDiskLp 𝕜 k.1.1 k.1.2)
        =ᵐ[zernikeDiskMeasure]
        fun x ↦ ∑ k ∈ s, (algebraMap ℝ 𝕜 (c k)) * zernikeDiskLp 𝕜 k.1.1 k.1.2 x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero 𝕜 2 zernikeDiskMeasure
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      filter_upwards [Lp.coeFn_add ((algebraMap ℝ 𝕜 (c k)) • zernikeDiskLp 𝕜 k.1.1 k.1.2)
        (∑ j ∈ s, (algebraMap ℝ 𝕜 (c j)) • zernikeDiskLp 𝕜 j.1.1 j.1.2),
        Lp.coeFn_smul (algebraMap ℝ 𝕜 (c k)) (zernikeDiskLp 𝕜 k.1.1 k.1.2), ih]
        with x hadd hsmul hih
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih, Finset.sum_insert hk]
  have hpt := (ae_ball_iff c.support.countable_toSet).mpr
    fun k _ ↦ coeFn_zernikeDiskLp 𝕜 k.1.1 k.1.2
  filter_upwards [hs c.support, hpt] with x hxs hxk
  rw [hxs, map_sum]; exact Finset.sum_congr rfl fun k hk ↦ by rw [hxk k hk, map_mul]

private lemma toLp_boundedContinuous_mem_closure (𝕜 : Type*) [RCLike 𝕜]
    (g : EuclideanSpace ℝ (Fin 2) →ᵇ 𝕜) :
    BoundedContinuousFunction.toLp 2 zernikeDiskMeasure 𝕜 g ∈
      (Submodule.span 𝕜 (Set.range fun k : ValidZernikeIndex ↦
        zernikeDiskLp 𝕜 k.1.1 k.1.2)).topologicalClosure := by
  have : CompactSpace ClosedUnitDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  set S : Submodule 𝕜 (Lp 𝕜 2 zernikeDiskMeasure) :=
    Submodule.span 𝕜 (Set.range fun k : ValidZernikeIndex ↦ zernikeDiskLp 𝕜 k.1.1 k.1.2)
  change BoundedContinuousFunction.toLp 2 zernikeDiskMeasure 𝕜 g ∈
    (S.topologicalClosure : Set (Lp 𝕜 2 zernikeDiskMeasure))
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]; intro ε hε
  let g_re : C(ClosedUnitDisk, ℝ) := ⟨fun x ↦ RCLike.re (g x.1),
    RCLike.continuous_re.comp (g.continuous.comp continuous_subtype_val)⟩
  let g_im : C(ClosedUnitDisk, ℝ) := ⟨fun x ↦ RCLike.im (g x.1),
    RCLike.continuous_im.comp (g.continuous.comp continuous_subtype_val)⟩
  obtain ⟨⟨h₁, hh₁⟩, hh₁_dist⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      zernikeDiskSubalgebraK zernikeDiskSubalgebraK_separatesPoints g_re (ε / 3) (by positivity)
  obtain ⟨⟨h₂, hh₂⟩, hh₂_dist⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      zernikeDiskSubalgebraK zernikeDiskSubalgebraK_separatesPoints g_im (ε / 3) (by positivity)
  obtain ⟨c₁, hc₁⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hh₁
  obtain ⟨c₂, hc₂⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hh₂
  let u₁ : Lp 𝕜 2 zernikeDiskMeasure :=
    ∑ k ∈ c₁.support, (algebraMap ℝ 𝕜 (c₁ k)) • zernikeDiskLp 𝕜 k.1.1 k.1.2
  let u₂ : Lp 𝕜 2 zernikeDiskMeasure :=
    ∑ k ∈ c₂.support, (algebraMap ℝ 𝕜 (c₂ k)) • zernikeDiskLp 𝕜 k.1.1 k.1.2
  let u : Lp 𝕜 2 zernikeDiskMeasure := u₁ + (RCLike.I : 𝕜) • u₂
  have hu₁ : u₁ ∈ S := Submodule.sum_mem S fun k _ ↦
    Submodule.smul_mem S _ (Submodule.subset_span ⟨k, rfl⟩)
  have hu₂ : u₂ ∈ S := Submodule.sum_mem S fun k _ ↦
    Submodule.smul_mem S _ (Submodule.subset_span ⟨k, rfl⟩)
  refine ⟨u, S.add_mem hu₁ (S.smul_mem _ hu₂), ?_⟩
  rw [dist_eq_norm]
  have hbound_ae : ∀ᵐ x ∂zernikeDiskMeasure,
      ‖(BoundedContinuousFunction.toLp 2 zernikeDiskMeasure 𝕜 g - u) x‖ ≤ (2 / 3 : ℝ) * ε := by
    filter_upwards [Lp.coeFn_sub (BoundedContinuousFunction.toLp 2 zernikeDiskMeasure 𝕜 g) u,
      BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := zernikeDiskMeasure) (𝕜 := 𝕜) g,
      Lp.coeFn_add u₁ ((RCLike.I : 𝕜) • u₂), Lp.coeFn_smul (RCLike.I : 𝕜) u₂,
      coeFn_finsupp_zernikeDiskLp (𝕜 := 𝕜) c₁, coeFn_finsupp_zernikeDiskLp (𝕜 := 𝕜) c₂,
      compl_mem_ae_iff.mpr zernikeDiskMeasure_compl_closedBall]
      with x hsub hg hadd hsmul h1 h2 hx
    have hxK : x ∈ ClosedUnitDisk := Set.notMem_compl_iff.mp hx
    have hh1x : ∑ k ∈ c₁.support, c₁ k * zernikeDisk k.1.1 k.1.2 x = h₁ ⟨x, hxK⟩ := by
      simpa [Finsupp.sum, zernikeDiskOnK, smul_eq_mul] using
        congrFun (congrArg DFunLike.coe hc₁) ⟨x, hxK⟩
    have hh2x : ∑ k ∈ c₂.support, c₂ k * zernikeDisk k.1.1 k.1.2 x = h₂ ⟨x, hxK⟩ := by
      simpa [Finsupp.sum, zernikeDiskOnK, smul_eq_mul] using
        congrFun (congrArg DFunLike.coe hc₂) ⟨x, hxK⟩
    have hre_bd : |RCLike.re (g x) - h₁ ⟨x, hxK⟩| ≤ ε / 3 := by
      simpa only [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm, g_re,
        ContinuousMap.coe_mk] using
        (ContinuousMap.norm_coe_le_norm (h₁ - g_re) ⟨x, hxK⟩).trans hh₁_dist.le
    have him_bd : |RCLike.im (g x) - h₂ ⟨x, hxK⟩| ≤ ε / 3 := by
      simpa only [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm, g_im,
        ContinuousMap.coe_mk] using
        (ContinuousMap.norm_coe_le_norm (h₂ - g_im) ⟨x, hxK⟩).trans hh₂_dist.le
    have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
    rw [hsub, Pi.sub_apply, hg, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1, h2,
      hh1x, hh2x, ← RCLike.re_add_im (g x), show ((RCLike.re (g x) : 𝕜) +
        (RCLike.im (g x) : 𝕜) * RCLike.I) - ((algebraMap ℝ 𝕜) (h₁ ⟨x, hxK⟩) +
          RCLike.I * (algebraMap ℝ 𝕜) (h₂ ⟨x, hxK⟩)) =
        ((RCLike.re (g x) - h₁ ⟨x, hxK⟩ : ℝ) : 𝕜) +
          RCLike.I * ((RCLike.im (g x) - h₂ ⟨x, hxK⟩ : ℝ) : 𝕜) by
        simp only [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_sub]; ring]
    calc ‖((RCLike.re (g x) - h₁ ⟨x, hxK⟩ : ℝ) : 𝕜) +
          RCLike.I * ((RCLike.im (g x) - h₂ ⟨x, hxK⟩ : ℝ) : 𝕜)‖
        ≤ ‖((RCLike.re (g x) - h₁ ⟨x, hxK⟩ : ℝ) : 𝕜)‖ +
          ‖RCLike.I * ((RCLike.im (g x) - h₂ ⟨x, hxK⟩ : ℝ) : 𝕜)‖ := norm_add_le _ _
      _ = |RCLike.re (g x) - h₁ ⟨x, hxK⟩| +
          ‖(RCLike.I : 𝕜)‖ * |RCLike.im (g x) - h₂ ⟨x, hxK⟩| := by
        rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
      _ ≤ ε / 3 + 1 * (ε / 3) :=
        add_le_add hre_bd (mul_le_mul hI_le him_bd (abs_nonneg _) zero_le_one)
      _ = (2 / 3 : ℝ) * ε := by ring
  have hnorm_le := MeasureTheory.Lp.norm_le_of_ae_bound (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) * ε)
    hbound_ae
  have hmuniv : measureUnivNNReal zernikeDiskMeasure = 1 := by
    rw [← ENNReal.coe_inj, coe_measureUnivNNReal, measure_univ, ENNReal.coe_one]
  rw [hmuniv, NNReal.coe_one, Real.one_rpow, one_mul] at hnorm_le; linarith

/-- **Orthogonal-complement triviality (`L²` completeness)** of the valid Cartesian Zernike
modes on the unit disk over any `[RCLike 𝕜]`. -/
theorem zernikeDisk_span_orthogonal_eq_bot (𝕜 : Type*) [RCLike 𝕜] :
    (Submodule.span 𝕜 (Set.range fun k : ValidZernikeIndex ↦
      zernikeDiskLp 𝕜 k.1.1 k.1.2))ᗮ = ⊥ := by
  rw [← Submodule.orthogonal_eq_top_iff, Submodule.orthogonal_orthogonal_eq_closure]
  set S : Submodule 𝕜 (Lp 𝕜 2 zernikeDiskMeasure) :=
    Submodule.span 𝕜 (Set.range fun k : ValidZernikeIndex ↦ zernikeDiskLp 𝕜 k.1.1 k.1.2)
  rw [eq_top_iff]; intro f _
  have hrange : Set.range (BoundedContinuousFunction.toLp (E := 𝕜) 2 zernikeDiskMeasure 𝕜) ⊆
      (S.topologicalClosure : Set (Lp 𝕜 2 zernikeDiskMeasure)) := by
    rintro _ ⟨g, rfl⟩; exact toLp_boundedContinuous_mem_closure 𝕜 g
  have hdense : DenseRange (BoundedContinuousFunction.toLp (E := 𝕜) 2 zernikeDiskMeasure 𝕜) :=
    BoundedContinuousFunction.toLp_denseRange (α := EuclideanSpace ℝ (Fin 2)) (p := 2)
      𝕜 zernikeDiskMeasure 𝕜 ENNReal.ofNat_ne_top
  exact (hdense.closure_range ▸ closure_minimal hrange S.isClosed_topologicalClosure)
    (Set.mem_univ f)

/-- **The orthonormal Zernike modes form a complete Hilbert basis of `Lp 𝕜 2 zernikeDiskMeasure`**
for any `[RCLike 𝕜]`. -/
def zernikeDiskHilbertBasis (𝕜 : Type*) [RCLike 𝕜] :
    HilbertBasis ValidZernikeIndex 𝕜 (Lp 𝕜 2 zernikeDiskMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_zernikeDiskLp 𝕜)
    (zernikeDisk_span_orthogonal_eq_bot 𝕜)

/-- Coercion of `Polynomial.zernikeDiskHilbertBasis` to the indexed family of `L²` Zernike
modes. -/
@[simp] theorem coe_zernikeDiskHilbertBasis (𝕜 : Type*) [RCLike 𝕜] :
    ⇑(zernikeDiskHilbertBasis 𝕜) = fun k : ValidZernikeIndex ↦ zernikeDiskLp 𝕜 k.1.1 k.1.2 :=
  HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_zernikeDiskLp 𝕜)
    (zernikeDisk_span_orthogonal_eq_bot 𝕜)

/-- Almost-everywhere evaluation of the `k`-th Hilbert basis vector
`Polynomial.zernikeDiskHilbertBasis 𝕜 k`. -/
theorem coeFn_zernikeDiskHilbertBasis (𝕜 : Type*) [RCLike 𝕜] (k : ValidZernikeIndex) :
    ⇑(zernikeDiskHilbertBasis 𝕜 k) =ᵐ[zernikeDiskMeasure]
      fun x ↦ (algebraMap ℝ 𝕜) (zernikeDisk k.1.1 k.1.2 x) := by
  simpa only [coe_zernikeDiskHilbertBasis] using coeFn_zernikeDiskLp 𝕜 k.1.1 k.1.2

/-- **Unit-disk `L²` completeness under `zernikeDiskMeasure`**: if `f ∈ ℒ²(zernikeDiskMeasure)`
is orthogonal to every valid Zernike mode `zernikeDisk k.1.1 k.1.2`, then
`f =ᵐ[zernikeDiskMeasure] 0`. -/
theorem ae_eq_zero_zernikeDiskMeasure_of_forall_integral_mul_eq_zero
    {𝕜 : Type*} [RCLike 𝕜] {f : EuclideanSpace ℝ (Fin 2) → 𝕜}
    (hf : MemLp f 2 zernikeDiskMeasure)
    (hzero : ∀ k : ValidZernikeIndex,
      ∫ x, (algebraMap ℝ 𝕜 (zernikeDisk k.1.1 k.1.2 x)) * f x ∂zernikeDiskMeasure = 0) :
    f =ᵐ[zernikeDiskMeasure] 0 := by
  let b := zernikeDiskHilbertBasis 𝕜
  let F : Lp 𝕜 2 zernikeDiskMeasure := hf.toLp f
  have hrepr : b.repr F = 0 := by
    ext k
    rw [b.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply, MeasureTheory.L2.inner_def]
    have hcongr : ∫ x, inner 𝕜 (b k x) (F x) ∂zernikeDiskMeasure =
        ∫ x, (algebraMap ℝ 𝕜 (zernikeDisk k.1.1 k.1.2 x)) * f x ∂zernikeDiskMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_zernikeDiskHilbertBasis 𝕜 k, hf.coeFn_toLp] with x hbk hF
      rw [hbk, hF]; simp only [RCLike.algebraMap_eq_ofReal]
      rw [RCLike.inner_apply, RCLike.conj_ofReal, mul_comm]
    rw [hcongr, hzero k]
  exact hf.coeFn_toLp.symm.trans
    (Lp.eq_zero_iff_ae_eq_zero.mp (b.repr.injective (hrepr.trans (map_zero b.repr).symm)))

/-- **Unit-disk `L²` completeness on `Metric.ball 0 1`**: if
`f ∈ ℒ²(volume.restrict (Metric.ball 0 1))` has vanishing integral against every valid Zernike mode
`zernikeDisk k.1.1 k.1.2` over `Metric.ball 0 1`, then `f = 0` Lebesgue-almost everywhere on
`Metric.ball 0 1`. -/
theorem ae_eq_zero_of_forall_integral_zernikeDisk_mul_eq_zero
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Metric.ball 0 1)))
    (hzero : ∀ k : ValidZernikeIndex,
      ∫ x in Metric.ball 0 1, f x * zernikeDisk k.1.1 k.1.2 x = 0) :
    f =ᵐ[volume.restrict (Metric.ball 0 1)] 0 := by
  refine ae_zernikeDiskMeasure_iff.mp
    (ae_eq_zero_zernikeDiskMeasure_of_forall_integral_mul_eq_zero
      (memLp_zernikeDiskMeasure_iff.mpr hf) fun k ↦ ?_)
  rw [integral_zernikeDiskMeasure]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [show (fun x ↦ zernikeDisk k.1.1 k.1.2 x * f x) =
      fun x ↦ f x * zernikeDisk k.1.1 k.1.2 x by ext x; ring, hzero k, mul_zero]

end CompletenessAndHilbertBasis

section ParsevalAndWitnesses

/-- **Unconditional Zernike `L²` series expansion**: every `f : Lp 𝕜 2 zernikeDiskMeasure` equals
the unconditional `L²` sum `∑' k, ⟪zernikeDiskHilbertBasis 𝕜 k, f⟫ • zernikeDiskHilbertBasis 𝕜 k`.
-/
theorem hasSum_repr_zernikeDisk (𝕜 : Type*) [RCLike 𝕜] (f : Lp 𝕜 2 zernikeDiskMeasure) :
    HasSum (fun k : ValidZernikeIndex ↦
      inner 𝕜 (zernikeDiskHilbertBasis 𝕜 k) f • zernikeDiskHilbertBasis 𝕜 k) f := by
  simpa only [(zernikeDiskHilbertBasis 𝕜).repr_apply_apply] using
    (zernikeDiskHilbertBasis 𝕜).hasSum_repr f

/-- **Parseval's identity (`HasSum` form)** for the Zernike Hilbert basis over any `[RCLike 𝕜]`. -/
theorem hasSum_sq_repr_zernikeDisk (𝕜 : Type*) [RCLike 𝕜] (f : Lp 𝕜 2 zernikeDiskMeasure) :
    HasSum (fun k : ValidZernikeIndex ↦ ‖inner 𝕜 (zernikeDiskHilbertBasis 𝕜 k) f‖ ^ 2)
      (‖f‖ ^ 2) := by
  have hs := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    ((zernikeDiskHilbertBasis 𝕜).repr f)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, (zernikeDiskHilbertBasis 𝕜).repr.norm_map f,
    (zernikeDiskHilbertBasis 𝕜).repr_apply_apply] using hs

/-- **Parseval's identity** for the Zernike Hilbert basis:
`∑' k : ValidZernikeIndex, ‖inner 𝕜 (zernikeDiskHilbertBasis 𝕜 k) f‖ ^ 2 = ‖f‖ ^ 2`. -/
theorem tsum_sq_repr_zernikeDisk (𝕜 : Type*) [RCLike 𝕜] (f : Lp 𝕜 2 zernikeDiskMeasure) :
    ∑' k : ValidZernikeIndex, ‖inner 𝕜 (zernikeDiskHilbertBasis 𝕜 k) f‖ ^ 2 = ‖f‖ ^ 2 :=
  (hasSum_sq_repr_zernikeDisk 𝕜 f).tsum_eq

/-- **Fourier plane-wave Parseval identity** on the unit disk: for every frequency
`ξ : EuclideanSpace ℝ (Fin 2)`, the squared moduli of the normalized unit-disk Fourier coefficients
of the Zernike modes sum to `1`. -/
theorem tsum_normSq_fourier_zernikeDisk_eq_one (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∑' k : ValidZernikeIndex, ‖(Real.pi : ℂ)⁻¹ *
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (zernikeDisk k.1.1 k.1.2 x : ℂ) *
          Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)‖ ^ 2 = 1 := by
  let ψ : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x ↦ Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)
  have hψ_cont : Continuous ψ :=
    Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id))).mul continuous_const)
  have hψ_norm : ∀ x, ‖ψ x‖ = 1 := fun x ↦ by
    dsimp [ψ]
    rw [show -2 * (Real.pi : ℂ) * (inner ℝ ξ x : ℂ) * Complex.I =
        (((-2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hψ_mem : MemLp ψ 2 zernikeDiskMeasure :=
    MemLp.of_bound hψ_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦
      (hψ_norm x).le)
  let F : Lp ℂ 2 zernikeDiskMeasure := hψ_mem.toLp ψ
  have hF_norm : ‖F‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) F]
    have hinner : inner ℂ F F = (1 : ℂ) := by
      rw [MeasureTheory.L2.inner_def]
      have hcongr : ∫ x, inner ℂ (F x) (F x) ∂zernikeDiskMeasure =
          ∫ _ : EuclideanSpace ℝ (Fin 2), (1 : ℂ) ∂zernikeDiskMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [hψ_mem.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ_norm x,
          one_pow, Complex.ofReal_one]
      rw [hcongr, integral_const, measureReal_def, zernikeDiskMeasure_univ, ENNReal.toReal_one,
        one_smul]
    rw [hinner, RCLike.one_re]
  have hcoeff : ∀ k : ValidZernikeIndex, inner ℂ (zernikeDiskHilbertBasis ℂ k) F =
      (Real.pi : ℂ)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (zernikeDisk k.1.1 k.1.2 x : ℂ) * ψ x := fun k ↦ by
    rw [MeasureTheory.L2.inner_def]
    have hcongr : ∫ x, inner ℂ (zernikeDiskHilbertBasis ℂ k x) (F x) ∂zernikeDiskMeasure =
        ∫ x, (zernikeDisk k.1.1 k.1.2 x : ℂ) * ψ x ∂zernikeDiskMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_zernikeDiskHilbertBasis ℂ k, hψ_mem.coeFn_toLp] with x hbk hx
      rw [hbk, hx, RCLike.inner_apply, Complex.coe_algebraMap, Complex.conj_ofReal, mul_comm]
    rw [hcongr, integral_zernikeDiskMeasure_rclike, Complex.coe_algebraMap]
    simp [one_div]
  simpa only [hcoeff, hF_norm] using tsum_sq_repr_zernikeDisk ℂ F

/-- **Concrete Parseval and non-piston vanishing witness**: for the constant unit-disk piston
function `f₁ = zernikeDiskLp ℝ 0 0` (which equals `1` almost everywhere under
`zernikeDiskMeasure`), its piston coefficient is `1`, every non-piston Zernike inner product
vanishes, `‖f₁‖ ^ 2 = 1`, and the Parseval sum equals `1`. -/
theorem zernikeDisk_parseval_const_one_witness :
    let k₀ : ValidZernikeIndex := ⟨(0, 0), validZernikeIndex_iff 0 0 |>.mpr ⟨by decide, by decide⟩⟩
    let f₁ : Lp ℝ 2 zernikeDiskMeasure := zernikeDiskLp ℝ 0 0
    (∀ᵐ x ∂zernikeDiskMeasure, f₁ x = 1) ∧
      inner ℝ (zernikeDiskHilbertBasis ℝ k₀) f₁ = 1 ∧
      (∀ k : ValidZernikeIndex, k ≠ k₀ → inner ℝ (zernikeDiskHilbertBasis ℝ k) f₁ = 0) ∧
      ‖f₁‖ ^ 2 = 1 ∧
      ∑' k : ValidZernikeIndex, ‖inner ℝ (zernikeDiskHilbertBasis ℝ k) f₁‖ ^ 2 = 1 := by
  dsimp only
  set k₀ : ValidZernikeIndex := ⟨(0, 0), validZernikeIndex_iff 0 0 |>.mpr ⟨by decide, by decide⟩⟩
  set f₁ : Lp ℝ 2 zernikeDiskMeasure := zernikeDiskLp ℝ 0 0
  have hf₁_ae : ∀ᵐ x ∂zernikeDiskMeasure, f₁ x = 1 := by
    filter_upwards [coeFn_zernikeDiskLp ℝ 0 0] with x hx
    simpa [f₁, zernikeDisk_zero_zero] using hx
  have horth := orthonormal_iff_ite.mp (orthonormal_zernikeDiskLp ℝ)
  have hk0 : inner ℝ (zernikeDiskHilbertBasis ℝ k₀) f₁ = 1 := by
    simpa [k₀, f₁, coe_zernikeDiskHilbertBasis] using horth k₀ k₀
  have hkne : ∀ k : ValidZernikeIndex, k ≠ k₀ → inner ℝ (zernikeDiskHilbertBasis ℝ k) f₁ = 0 :=
    fun k hk ↦ by simpa [k₀, f₁, coe_zernikeDiskHilbertBasis, hk] using horth k k₀
  have hnorm : ‖f₁‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]; simpa [k₀, f₁, coe_zernikeDiskHilbertBasis] using hk0
  exact ⟨hf₁_ae, hk0, hkne, hnorm, by rw [tsum_sq_repr_zernikeDisk ℝ f₁, hnorm]⟩

/-- **Invalid Zernike parity witness**: `(2, 1)` fails `validZernikeIndex` because
`(2 - 1) % 2 = 1 ≠ 0`. -/
theorem not_validZernikeIndex_two_one : ¬ validZernikeIndex 2 1 := by simp [validZernikeIndex_iff]

/-- **Invalid Zernike degree-bound witness**: `(1, 2)` fails `validZernikeIndex` because
`2 ≤ 1` is false. -/
theorem not_validZernikeIndex_one_two : ¬ validZernikeIndex 1 2 := by simp [validZernikeIndex_iff]

end ParsevalAndWitnesses

end Polynomial
end
