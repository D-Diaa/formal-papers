/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.BundleFraming
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Plancherel Sobolev Bounds and Chart Transition Operators

Proves the exact Plancherel identity and `L²` derivative norm equivalences for integer-order
Bessel-potential spaces `H^k(ℝⁿ, W)` on Schwartz functions, develops compactly supported Schwartz
multiplier calculus for smooth radial bump functions, and constructs the bounded chart-transition
and gluing operators `transitionMatrix` and `glueMatrix` on `H^k(ℝⁿ, ℂʳ)` by combining Leibniz,
Faà di Bruno, and Jacobian change of variables with `LinearMap.extendOfNorm`. All proofs hold under
standard Lean axioms.

## Main declarations

- `PaperLib.Geometry.IndexTheory.sq_norm_toBesselPotentialSpaceCLM_eq_sum_iteratedLineDerivOp`,
  `PaperLib.Geometry.IndexTheory.sq_norm_toBesselPotentialSpaceCLM_le_sum_iteratedFDeriv`, and
`PaperLib.Geometry.IndexTheory.integral_sq_norm_iteratedFDeriv_le_sq_norm_toBesselPotentialSpaceCLM`
- `PaperLib.Geometry.IndexTheory.ofRealSchwartz`, `PaperLib.Geometry.IndexTheory.bumpSchwartz`,
  `PaperLib.Geometry.IndexTheory.thetaLocSchwartz`
- `PaperLib.Geometry.IndexTheory.transWeight`, `PaperLib.Geometry.IndexTheory.transSchwartz`,
  `PaperLib.Geometry.IndexTheory.transitionMatrix`, `PaperLib.Geometry.IndexTheory.glueMatrix`,
  `PaperLib.Geometry.IndexTheory.weightLocalComplexSchwartz`
- `PaperLib.Geometry.IndexTheory.sum_transitionMatrix_glueMatrix`,
  `PaperLib.Geometry.IndexTheory.sum_glueMatrix_glueMatrix`,
  `PaperLib.Geometry.IndexTheory.sum_transitionMatrix_weightedComplex`,
  `PaperLib.Geometry.IndexTheory.sum_glueMatrix_weightedComplex`

## References

- L. Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and
  Fourier Analysis*, 2nd ed., Springer, 2003, DOI `10.1007/978-3-642-61497-2`.
- L. Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential
  Operators*, Springer, 2007, DOI `10.1007/978-3-540-49938-1`.
- R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307, DOI `10.1090/pspum/010/0237943`.
- M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. (2) 87
  (1968), 484–530, DOI `10.2307/1970715`.
- M. Atiyah, R. Bott, and V. K. Patodi, *On the heat equation and the index theorem*,
  Invent. Math. 19 (1973), 279–330, DOI `10.1007/bf01425417`.
-/

noncomputable section

open Bundle Filter Finset MeasureTheory Metric Module Set Topology FourierTransform TauCeti
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Real SchwartzMap BesselPotentialSpace
  LineDeriv

namespace PaperLib.Geometry.IndexTheory

/-! ### Plancherel identities and `L²` derivative bounds for `H^k` -/

section PlancherelSobolev

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Coordinate basis directions indexed by a word `w : Fin l → Fin n`. -/
public def coordDir {l : ℕ} (w : Fin l → Fin n) : Fin l → CoordinateSpace n :=
  fun j ↦ EuclideanSpace.single (w j) (1 : ℝ)

/-- Pointwise evaluation of `coordDir`. -/
@[simp] public theorem coordDir_apply {l : ℕ} (w : Fin l → Fin n) (j : Fin l) :
    coordDir w j = EuclideanSpace.single (w j) (1 : ℝ) := by
  rfl

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
private theorem sq_toReal_eLpNorm_two_eq_integral {f : CoordinateSpace n → W}
    (hf : MemLp f 2 (volume : Measure (CoordinateSpace n))) :
    (eLpNorm f 2 (volume : Measure (CoordinateSpace n))).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hint : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume : Measure (CoordinateSpace n)) :=
    hf.norm.integrable_sq
  have hlen : eLpNorm f 2 (volume : Measure (CoordinateSpace n)) =
      (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hlen, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hI, ← Real.rpow_natCast, ← Real.rpow_mul hI]
  norm_num

private theorem integral_sq_norm_fourier_eq (u : 𝓢(CoordinateSpace n, W)) :
    ∫ ξ, ‖𝓕 u ξ‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  rw [← sq_toReal_eLpNorm_two_eq_integral ((𝓕 u).memLp 2 volume),
    ← sq_toReal_eLpNorm_two_eq_integral (u.memLp 2 volume),
    ← SchwartzMap.norm_toLp (f := 𝓕 u), ← SchwartzMap.norm_toLp (f := u),
    SchwartzMap.norm_fourier_toL2_eq]

/-- Squared `H^k` norm of a Schwartz function written as a Fourier integral. -/
public theorem sq_norm_toBesselPotentialSpaceCLM_eq_integral (k : ℕ) (u : 𝓢(CoordinateSpace n, W)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 =
      ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ k * ‖𝓕 u ξ‖ ^ 2 := by
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM,
    sq_toReal_eLpNorm_two_eq_integral
      (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (k : ℝ) u 2)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have hpos : 0 ≤ 1 + ‖ξ‖ ^ 2 := by positivity
  dsimp only
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos _), mul_pow,
    ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul hpos]
  norm_num

/-- Squared `H^0` norm of a Schwartz function equals its `L²` integral. -/
public theorem sq_norm_toBesselPotentialSpaceCLM_zero (u : 𝓢(CoordinateSpace n, W)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2 u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by simp, sq_norm_toBesselPotentialSpaceCLM_eq_integral]
  simpa using integral_sq_norm_fourier_eq u

omit [CompleteSpace W] in
private theorem norm_sq_fourier_iteratedLineDerivOp {l : ℕ} (w : Fin l → Fin n)
    (u : 𝓢(CoordinateSpace n, W)) (ξ : CoordinateSpace n) :
    ‖𝓕 (∂^{coordDir w} u) ξ‖ ^ 2 =
      (2 * π) ^ (2 * l) * (∏ j : Fin l, (ξ (w j)) ^ 2) * ‖𝓕 u ξ‖ ^ 2 := by
  rw [SchwartzMap.fourier_iteratedLineDerivOp_apply, norm_smul, mul_pow, norm_prod,
    ← Finset.prod_pow]
  congr 1
  calc ∏ j : Fin l, ‖(2 * π * Complex.I) * (⟪ξ, coordDir w j⟫ : ℂ)‖ ^ 2
      = ∏ j : Fin l, ((2 * π) ^ 2 * (ξ (w j)) ^ 2) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [coordDir_apply, EuclideanSpace.inner_single_right, one_mul, norm_mul, norm_mul,
          norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_one, mul_pow, sq_abs,
          conj_trivial]
    _ = ((2 * π) ^ 2) ^ l * ∏ j : Fin l, (ξ (w j)) ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (2 * π) ^ (2 * l) * ∏ j : Fin l, (ξ (w j)) ^ 2 := by rw [pow_mul]

/-- Exact Plancherel formula expressing the squared `H^k` norm of a Schwartz function in terms of
its iterated coordinate derivatives of order `≤ k`. -/
public theorem sq_norm_toBesselPotentialSpaceCLM_eq_sum_iteratedLineDerivOp (k : ℕ)
    (u : 𝓢(CoordinateSpace n, W)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 =
      ∑ l ∈ Finset.range (k + 1),
        ((k.choose l : ℝ) / (2 * π) ^ (2 * l)) *
          ∑ w : Fin l → Fin n, ∫ x, ‖∂^{coordDir w} u x‖ ^ 2 := by
  rw [sq_norm_toBesselPotentialSpaceCLM_eq_integral]
  have hpt : ∀ ξ : CoordinateSpace n,
      (1 + ‖ξ‖ ^ 2) ^ k * ‖𝓕 u ξ‖ ^ 2 =
        ∑ l ∈ Finset.range (k + 1),
          ((k.choose l : ℝ) / (2 * π) ^ (2 * l)) *
            ∑ w : Fin l → Fin n, ‖𝓕 (∂^{coordDir w} u) ξ‖ ^ 2 := fun ξ ↦ by
    rw [add_comm (1 : ℝ) (‖ξ‖ ^ 2), add_pow]
    simp only [one_pow, mul_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpi : (2 * π) ^ (2 * l) ≠ 0 := pow_ne_zero _ (by positivity)
    have hnorm : (‖ξ‖ ^ 2) ^ l = ∑ w : Fin l → Fin n, ∏ j : Fin l, (ξ (w j)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      calc (∑ a : Fin n, (ξ a) ^ 2) ^ l
          = ∏ _j : Fin l, ∑ a : Fin n, (ξ a) ^ 2 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∑ w : Fin l → Fin n, ∏ j : Fin l, (ξ (w j)) ^ 2 :=
            Fintype.prod_sum (fun (_ : Fin l) (a : Fin n) ↦ (ξ a) ^ 2)
    rw [hnorm]
    simp_rw [norm_sq_fourier_iteratedLineDerivOp, ← Finset.sum_mul, ← Finset.mul_sum]
    field_simp [hpi]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun l _ ↦ Integrable.const_mul
    (integrable_finsetSum _ fun w _ ↦ ((𝓕 (∂^{coordDir w} u)).memLp 2 volume).norm.integrable_sq) _]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul,
    integral_finsetSum _ fun w _ ↦ ((𝓕 (∂^{coordDir w} u)).memLp 2 volume).norm.integrable_sq]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ integral_sq_norm_fourier_eq _

omit [CompleteSpace W] in
private theorem norm_iteratedFDeriv_sq_le_sum_coordDir (l : ℕ)
    (u : 𝓢(CoordinateSpace n, W)) (x : CoordinateSpace n) :
    ‖iteratedFDeriv ℝ l u x‖ ^ 2 ≤
      (n ^ l : ℝ) * ∑ w : Fin l → Fin n, ‖∂^{coordDir w} u x‖ ^ 2 := by
  have h1 : ‖iteratedFDeriv ℝ l u x‖ ≤ ∑ w : Fin l → Fin n, ‖∂^{coordDir w} u x‖ := by
    refine (norm_iteratedFDeriv_le_sum_coordinateDeriv ((u.smooth l).of_le le_rfl) x).trans ?_
    refine Finset.sum_le_sum fun w _ ↦ le_of_eq ?_
    rw [coordinateDeriv_ofFn_eq_iteratedFDeriv w ((u.smooth l).of_le le_rfl) x,
      SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    rfl
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin l → Fin n)))
    (f := fun w ↦ ‖∂^{coordDir w} u x‖)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

omit [CompleteSpace W] in
private theorem integrable_sq_norm_iteratedFDeriv (l : ℕ) (u : 𝓢(CoordinateSpace n, W)) :
    Integrable (fun x ↦ ‖iteratedFDeriv ℝ l u x‖ ^ 2) (volume : Measure (CoordinateSpace n)) := by
  have hdom : Integrable (fun x ↦ (n ^ l : ℝ) * ∑ w : Fin l → Fin n, ‖∂^{coordDir w} u x‖ ^ 2)
      volume :=
    (integrable_finsetSum _ fun w _ ↦ ((∂^{coordDir w} u).memLp 2 volume).norm.integrable_sq)
      |>.const_mul _
  exact hdom.mono'
    ((((u.smooth l).continuous_iteratedFDeriv le_rfl).norm.pow 2).aestronglyMeasurable)
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_iteratedFDeriv_sq_le_sum_coordDir l u x)

/-- Upper bound for the squared `H^k` norm of a Schwartz function by `L²` norms of its Fréchet
derivatives of orders `0, …, k`. -/
public theorem sq_norm_toBesselPotentialSpaceCLM_le_sum_iteratedFDeriv (k : ℕ)
    (u : 𝓢(CoordinateSpace n, W)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 ≤
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * (n ^ l : ℝ) * ∫ x, ‖iteratedFDeriv ℝ l u x‖ ^ 2 := by
  rw [sq_norm_toBesselPotentialSpaceCLM_eq_sum_iteratedLineDerivOp]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hpi1 : (1 : ℝ) ≤ (2 * π) ^ (2 * l) := one_le_pow₀ (by linarith [Real.two_le_pi])
  have hcoef : (k.choose l : ℝ) / (2 * π) ^ (2 * l) ≤ (k.choose l : ℝ) :=
    div_le_self (Nat.cast_nonneg _) hpi1
  have hsum_nonneg : 0 ≤ ∑ w : Fin l → Fin n, ∫ x, ‖∂^{coordDir w} u x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hterm : ∑ w : Fin l → Fin n, ∫ x, ‖∂^{coordDir w} u x‖ ^ 2 ≤
      (n ^ l : ℝ) * ∫ x, ‖iteratedFDeriv ℝ l u x‖ ^ 2 := by
    calc ∑ w : Fin l → Fin n, ∫ x, ‖∂^{coordDir w} u x‖ ^ 2
        ≤ ∑ _w : Fin l → Fin n, ∫ x, ‖iteratedFDeriv ℝ l u x‖ ^ 2 := by
          refine Finset.sum_le_sum fun w _ ↦
            integral_mono (((∂^{coordDir w} u).memLp 2 volume).norm.integrable_sq)
              (integrable_sq_norm_iteratedFDeriv l u) fun x ↦ ?_
          rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          refine ((iteratedFDeriv ℝ l u x).le_opNorm _).trans (le_of_eq ?_)
          simp [coordDir]
      _ = (n ^ l : ℝ) * ∫ x, ‖iteratedFDeriv ℝ l u x‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
  calc ((k.choose l : ℝ) / (2 * π) ^ (2 * l)) *
          ∑ w : Fin l → Fin n, ∫ x, ‖∂^{coordDir w} u x‖ ^ 2
      ≤ (k.choose l : ℝ) * ∑ w : Fin l → Fin n, ∫ x, ‖∂^{coordDir w} u x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef hsum_nonneg
    _ ≤ (k.choose l : ℝ) * ((n ^ l : ℝ) * ∫ x, ‖iteratedFDeriv ℝ l u x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _)
    _ = (k.choose l : ℝ) * (n ^ l : ℝ) * ∫ x, ‖iteratedFDeriv ℝ l u x‖ ^ 2 := by ring

/-- Lower bound: for every `l ≤ k`, the squared `L²` norm of `iteratedFDeriv ℝ l u` is controlled
by the squared `H^k` norm of `u`. -/
public theorem integral_sq_norm_iteratedFDeriv_le_sq_norm_toBesselPotentialSpaceCLM {k l : ℕ}
    (hlk : l ≤ k) (u : 𝓢(CoordinateSpace n, W)) :
    ∫ x, ‖iteratedFDeriv ℝ l u x‖ ^ 2 ≤
      ((n : ℝ) * (2 * π) ^ 2) ^ l * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 := by
  have hdom : Integrable (fun x ↦ (n ^ l : ℝ) * ∑ w : Fin l → Fin n, ‖∂^{coordDir w} u x‖ ^ 2)
      volume :=
    (integrable_finsetSum _ fun w _ ↦ ((∂^{coordDir w} u).memLp 2 volume).norm.integrable_sq)
      |>.const_mul _
  have hsum_le : ∑ w : Fin l → Fin n, ∫ x, ‖∂^{coordDir w} u x‖ ^ 2 ≤
      (2 * π) ^ (2 * l) * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 := by
    rw [sq_norm_toBesselPotentialSpaceCLM_eq_sum_iteratedLineDerivOp]
    have hmem : l ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hlk)
    have hsingle : ((k.choose l : ℝ) / (2 * π) ^ (2 * l)) *
        ∑ w : Fin l → Fin n, ∫ x, ‖∂^{coordDir w} u x‖ ^ 2 ≤
        ∑ m ∈ Finset.range (k + 1),
          ((k.choose m : ℝ) / (2 * π) ^ (2 * m)) *
            ∑ w : Fin m → Fin n, ∫ x, ‖∂^{coordDir w} u x‖ ^ 2 :=
      Finset.single_le_sum (f := fun m ↦ ((k.choose m : ℝ) / (2 * π) ^ (2 * m)) *
          ∑ w : Fin m → Fin n, ∫ x, ‖∂^{coordDir w} u x‖ ^ 2)
        (fun m _ ↦ mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)) hmem
    have hchoose : (1 : ℝ) ≤ (k.choose l : ℝ) := by
      exact_mod_cast Nat.choose_pos hlk
    have hpi : 0 < (2 * π) ^ (2 * l) := by positivity
    have hsum_nn : 0 ≤ ∑ w : Fin l → Fin n, ∫ x, ‖∂^{coordDir w} u x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : (1 / (2 * π) ^ (2 * l)) * ∑ w : Fin l → Fin n, ∫ x, ‖∂^{coordDir w} u x‖ ^ 2 ≤
        ((k.choose l : ℝ) / (2 * π) ^ (2 * l)) *
          ∑ w : Fin l → Fin n, ∫ x, ‖∂^{coordDir w} u x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hchoose hpi.le) hsum_nn
    have h2 := h1.trans hsingle
    have h3 := mul_le_mul_of_nonneg_left h2 hpi.le
    rw [← mul_assoc, mul_one_div_cancel hpi.ne', one_mul] at h3
    exact h3
  calc ∫ x, ‖iteratedFDeriv ℝ l u x‖ ^ 2
      ≤ ∫ x, (n ^ l : ℝ) * ∑ w : Fin l → Fin n, ‖∂^{coordDir w} u x‖ ^ 2 :=
        integral_mono (integrable_sq_norm_iteratedFDeriv l u) hdom
          (norm_iteratedFDeriv_sq_le_sum_coordDir l u)
    _ = (n ^ l : ℝ) * ∑ w : Fin l → Fin n, ∫ x, ‖∂^{coordDir w} u x‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun w _ ↦
          ((∂^{coordDir w} u).memLp 2 volume).norm.integrable_sq]
    _ ≤ (n ^ l : ℝ) *
          ((2 * π) ^ (2 * l) * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((n : ℝ) * (2 * π) ^ 2) ^ l * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 := by
        rw [show ((n : ℝ) * (2 * π) ^ 2) ^ l = (n : ℝ) ^ l * (2 * π) ^ (2 * l) by
          rw [mul_pow, ← pow_mul], mul_assoc]

end PlancherelSobolev

/-! ### Schwartz scalar cutoffs and multiplication identities -/

section GeneralCutoffs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth compactly supported real function promoted to a complex Schwartz function. -/
public def ofRealSchwartz (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) :
    𝓢(E, ℂ) :=
  (hcs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)

/-- Pointwise evaluation of `ofRealSchwartz`. -/
@[simp] public theorem ofRealSchwartz_apply (g : E → ℝ) (hg : ContDiff ℝ ∞ g)
    (hcs : HasCompactSupport g) (y : E) :
    ofRealSchwartz g hg hcs y = (g y : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ y

/-- Smooth radial bump function promoted to a complex Schwartz function. -/
public def bumpSchwartz [HasContDiffBump E] [FiniteDimensional ℝ E] {x₀ : E}
    (b : ContDiffBump x₀) : 𝓢(E, ℂ) :=
  ofRealSchwartz b b.contDiff b.hasCompactSupport

/-- Pointwise evaluation of `bumpSchwartz`. -/
@[simp] public theorem bumpSchwartz_apply [HasContDiffBump E] [FiniteDimensional ℝ E] {x₀ : E}
    (b : ContDiffBump x₀) (y : E) :
    bumpSchwartz b y = (b y : ℂ) :=
  ofRealSchwartz_apply _ _ _ y

/-- Left multiplication by a radial bump `b` preserves `g` when
`tsupport g ⊆ Metric.closedBall x₀ b.rIn`. -/
public theorem mul_bump_eq_of_tsupport_subset [HasContDiffBump E] {x₀ : E} (b : ContDiffBump x₀)
    {g : E → ℝ} (hg : tsupport g ⊆ Metric.closedBall x₀ b.rIn) (y : E) :
    b y * g y = g y := by
  by_cases hy : y ∈ Metric.closedBall x₀ b.rIn
  · rw [b.one_of_mem_closedBall hy, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hg h), mul_zero]

/-- Right multiplication by a radial bump `b` preserves `g` when
`tsupport g ⊆ Metric.closedBall x₀ b.rIn`. -/
public theorem mul_eq_of_tsupport_subset_bump [HasContDiffBump E] {x₀ : E} (b : ContDiffBump x₀)
    {g : E → ℝ} (hg : tsupport g ⊆ Metric.closedBall x₀ b.rIn) (y : E) :
    g y * b y = g y := by
  rw [mul_comm, mul_bump_eq_of_tsupport_subset b hg y]

/-- The topological support of a radial bump `b` lies inside `Metric.ball x₀ R` for any
`b.rOut < R`. -/
public theorem tsupport_bump_subset_ball [HasContDiffBump E] {x₀ : E} (b : ContDiffBump x₀)
    {R : ℝ} (hR : b.rOut < R) :
    tsupport (b : E → ℝ) ⊆ Metric.ball x₀ R := by
  rw [b.tsupport_eq]
  exact Metric.closedBall_subset_ball hR

end GeneralCutoffs

section ChartCutoffs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {n : ℕ}

/-- Chart partition cutoff `A.thetaLoc i` as a complex Schwartz function. -/
public def thetaLocSchwartz (A : BallAtlas I M n) (i : Fin A.card) : 𝓢(CoordinateSpace n, ℂ) :=
  ofRealSchwartz (A.thetaLoc i) (A.contDiff_thetaLoc i) (A.hasCompactSupport_thetaLoc i)

/-- Pointwise evaluation of `thetaLocSchwartz`. -/
@[simp] public theorem thetaLocSchwartz_apply (A : BallAtlas I M n) (i : Fin A.card)
    (y : CoordinateSpace n) :
    thetaLocSchwartz A i y = (A.thetaLoc i y : ℂ) :=
  ofRealSchwartz_apply _ _ _ y

/-- Composition of Schwartz multiplication operators `smulLeftCLM` on `H^s` follows pointwise
multiplication of their multipliers. -/
public theorem smulLeftCLM_comp_eq_of_mul_eq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] (s : ℝ) (φ ψ η : 𝓢(CoordinateSpace n, ℂ))
    (h : ∀ y, φ y * ψ y = η y) (u : H^{s}(CoordinateSpace n, W)) :
    BesselPotentialSpace.smulLeftCLM s φ (BesselPotentialSpace.smulLeftCLM s ψ u) =
      BesselPotentialSpace.smulLeftCLM s η u := by
  apply BesselPotentialSpace.ext
  simp only [BesselPotentialSpace.toDistr_smulLeftCLM]
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply ψ.hasTemperateGrowth
    φ.hasTemperateGrowth]
  have hfun : ((ψ : CoordinateSpace n → ℂ) * (φ : CoordinateSpace n → ℂ)) =
      (η : CoordinateSpace n → ℂ) := funext fun y ↦ by rw [Pi.mul_apply, mul_comm, h y]
  rw [hfun]

/-- Left multiplication by `bumpSchwartz b` acts trivially on the image of
`ofRealSchwartz g hg hcs` in `H^s` whenever `tsupport g ⊆ Metric.closedBall x₀ b.rIn`. -/
public theorem smulLeftCLM_bump_ofRealSchwartz {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] (s : ℝ) {x₀ : CoordinateSpace n}
    (b : ContDiffBump x₀) {g : CoordinateSpace n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hcs : HasCompactSupport g) (hsupp : tsupport g ⊆ Metric.closedBall x₀ b.rIn)
    (u : H^{s}(CoordinateSpace n, W)) :
    BesselPotentialSpace.smulLeftCLM s (bumpSchwartz b)
        (BesselPotentialSpace.smulLeftCLM s (ofRealSchwartz g hg hcs) u) =
      BesselPotentialSpace.smulLeftCLM s (ofRealSchwartz g hg hcs) u :=
  smulLeftCLM_comp_eq_of_mul_eq s _ _ _ (fun y ↦ by
    simp only [bumpSchwartz_apply, ofRealSchwartz_apply, ← Complex.ofReal_mul,
      mul_bump_eq_of_tsupport_subset b hsupp y]) u

/-- Composing `ofRealSchwartz g hg hcs` with `bumpSchwartz b` on `H^s` reduces to
`ofRealSchwartz g hg hcs` whenever `tsupport g ⊆ Metric.closedBall x₀ b.rIn`. -/
public theorem smulLeftCLM_ofRealSchwartz_bump {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] (s : ℝ) {x₀ : CoordinateSpace n}
    (b : ContDiffBump x₀) {g : CoordinateSpace n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hcs : HasCompactSupport g) (hsupp : tsupport g ⊆ Metric.closedBall x₀ b.rIn)
    (u : H^{s}(CoordinateSpace n, W)) :
    BesselPotentialSpace.smulLeftCLM s (ofRealSchwartz g hg hcs)
        (BesselPotentialSpace.smulLeftCLM s (bumpSchwartz b) u) =
      BesselPotentialSpace.smulLeftCLM s (ofRealSchwartz g hg hcs) u :=
  smulLeftCLM_comp_eq_of_mul_eq s _ _ _ (fun y ↦ by
    simp only [bumpSchwartz_apply, ofRealSchwartz_apply, ← Complex.ofReal_mul,
      mul_eq_of_tsupport_subset_bump b hsupp y]) u

/-- The topological support of `A.thetaLoc i` lies inside `Metric.ball 0 R` for any `2 < R`. -/
public theorem tsupport_thetaLoc_subset_ball (A : BallAtlas I M n) (i : Fin A.card) {R : ℝ}
    (hR : 2 < R) :
    tsupport (A.thetaLoc i) ⊆ Metric.ball (0 : CoordinateSpace n) R :=
  (A.tsupport_thetaLoc_subset i).trans (Metric.closedBall_subset_ball hR)

/-- The topological support of `A.thetaLoc i` lies inside `(A.chart i).target`. -/
public theorem tsupport_thetaLoc_subset_target (A : BallAtlas I M n) (i : Fin A.card) :
    tsupport (A.thetaLoc i) ⊆ (A.chart i).target := by
  rw [A.target_eq]
  exact tsupport_thetaLoc_subset_ball A i (by norm_num)

end ChartCutoffs

/-! ### Localized transition weights, cocycle properties, and Schwartz action -/

section TransitionWeight

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ} {A : BallAtlas I M n}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] {r : ℕ}

omit [T2Space M] in
/-- Local complex coordinates transform by `transMatC` across chart transitions. -/
public theorem localComplex_transition (Frm : BundleFraming A F V r) (s : ComplexSection I F V)
    (i j : Fin A.card) {z : CoordinateSpace n} (hz : z ∈ (A.transition i j).source) :
    Frm.localComplex s i (A.transition i j z) =
      Frm.transMatC i j z (Frm.localComplex s j z) := by
  rw [Frm.localComplex_eq, Frm.localComplex_eq, Frm.transMatC_eq, complexifyCLM_mkComplexEucl,
    Frm.localFun_transition s.re i j hz, Frm.localFun_transition s.im i j hz]

/-- Matrix-valued transition weight `y ↦ w(y) θ_j(Φ_{ji}(y)) M_{ij}(Φ_{ji}(y))` supported on
`dom(Φ_{ji})`. -/
public def transWeight (Frm : BundleFraming A F V r) (i j : Fin A.card)
    (w : CoordinateSpace n → ℝ) (y : CoordinateSpace n) :
    EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r) :=
  (A.transition j i).source.indicator
    (fun z ↦ ((w z * A.thetaLoc j (A.transition j i z) : ℝ) : ℂ) •
      Frm.transMatC i j (A.transition j i z)) y

/-- Pointwise definitional expansion of `transWeight`. -/
public theorem transWeight_def (Frm : BundleFraming A F V r) (i j : Fin A.card)
    (w : CoordinateSpace n → ℝ) (y : CoordinateSpace n) :
    transWeight Frm i j w y =
      (A.transition j i).source.indicator
        (fun z ↦ ((w z * A.thetaLoc j (A.transition j i z) : ℝ) : ℂ) •
          Frm.transMatC i j (A.transition j i z)) y := by rfl

/-- Compact set in chart `i` containing the support of `transWeight Frm i j w`. -/
public def transCompact (A : BallAtlas I M n) (i j : Fin A.card) (w : CoordinateSpace n → ℝ) :
    Set (CoordinateSpace n) :=
  A.chart i '' (((A.chart i).symm '' tsupport w) ∩ tsupport (A.theta j))

/-- Compactness of `transCompact A i j w` when `w` has compact support contained in
`(A.chart i).target`. -/
public theorem isCompact_transCompact (i j : Fin A.card) {w : CoordinateSpace n → ℝ}
    (hw_cs : HasCompactSupport w) (hw_supp : tsupport w ⊆ (A.chart i).target) :
    IsCompact (transCompact A i j w) := by
  have hcw : IsCompact (tsupport w) := hw_cs
  have hsymm_cont : ContinuousOn (A.chart i).symm (tsupport w) :=
    (A.chart i).continuousOn_invFun.mono hw_supp
  have hK1 : IsCompact ((A.chart i).symm '' tsupport w) := hcw.image_of_continuousOn hsymm_cont
  have hKM : IsCompact (((A.chart i).symm '' tsupport w) ∩ tsupport (A.theta j)) :=
    hK1.inter_right isClosed_closure
  have hKM_sub : ((A.chart i).symm '' tsupport w) ∩ tsupport (A.theta j) ⊆ (A.chart i).source := by
    rintro _ ⟨⟨z, hz, rfl⟩, -⟩
    exact (A.chart i).map_target (hw_supp hz)
  exact hKM.image_of_continuousOn ((A.chart i).continuousOn.mono hKM_sub)

/-- `transCompact A i j w` lies inside the domain of the chart transition `Φ_{ji}`. -/
public theorem transCompact_subset_source (i j : Fin A.card) {w : CoordinateSpace n → ℝ}
    (hw_supp : tsupport w ⊆ (A.chart i).target) :
    transCompact A i j w ⊆ (A.transition j i).source := by
  rintro y ⟨x, ⟨⟨z, hz, rfl⟩, hxθ⟩, rfl⟩
  have hzt : z ∈ (A.chart i).target := hw_supp hz
  have hz5 : z ∈ Metric.ball (0 : CoordinateSpace n) 5 := by
    rwa [← A.target_eq i]
  have hright : A.chart i ((A.chart i).symm z) = z := (A.chart i).right_inv hzt
  rw [hright, A.transition_source_eq]
  exact ⟨hz5, A.tsupport_theta_subset_source j hxθ⟩

/-- The support of `transWeight Frm i j w` is contained in `transCompact A i j w`. -/
public theorem support_transWeight_subset (Frm : BundleFraming A F V r) (i j : Fin A.card)
    {w : CoordinateSpace n → ℝ} :
    Function.support (transWeight Frm i j w) ⊆ transCompact A i j w := by
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hnot
  apply hy
  rw [transWeight_def]
  by_cases hdom : y ∈ (A.transition j i).source
  · rw [Set.indicator_of_mem hdom]
    have hdom' := hdom
    rw [A.transition_source_eq] at hdom'
    have hright : A.chart i ((A.chart i).symm y) = y :=
      (A.chart i).right_inv (by rw [A.target_eq]; exact hdom'.1)
    have hnotM : (A.chart i).symm y ∉ ((A.chart i).symm '' tsupport w) ∩ tsupport (A.theta j) :=
      fun hM ↦ hnot ⟨(A.chart i).symm y, hM, hright⟩
    by_cases hw : y ∈ tsupport w
    · have hnt : (A.chart i).symm y ∉ tsupport (A.theta j) :=
        fun ht ↦ hnotM ⟨⟨y, hw, rfl⟩, ht⟩
      have hθ0 : A.theta j ((A.chart i).symm y) = 0 := image_eq_zero_of_notMem_tsupport hnt
      rw [A.transition_apply, A.thetaLoc_comp_chart j hdom'.2, hθ0, mul_zero,
        Complex.ofReal_zero, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport hw, zero_mul, Complex.ofReal_zero, zero_smul]
  · rw [Set.indicator_of_notMem hdom]

/-- The topological support of `transWeight Frm i j w` is contained in `transCompact A i j w`. -/
public theorem tsupport_transWeight_subset (Frm : BundleFraming A F V r) (i j : Fin A.card)
    {w : CoordinateSpace n → ℝ} (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ (A.chart i).target) :
    tsupport (transWeight Frm i j w) ⊆ transCompact A i j w :=
  closure_minimal (support_transWeight_subset Frm i j)
    (isCompact_transCompact i j hw_cs hw_supp).isClosed

/-- Smoothness of the localized transition weight `transWeight Frm i j w`. -/
public theorem contDiff_transWeight [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    (i j : Fin A.card) {w : CoordinateSpace n → ℝ} (hw_diff : ContDiff ℝ ∞ w)
    (hw_cs : HasCompactSupport w) (hw_supp : tsupport w ⊆ (A.chart i).target) :
    ContDiff ℝ ∞ (transWeight Frm i j w) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hdom : y ∈ (A.transition j i).source
  · have hEq : transWeight Frm i j w =ᶠ[𝓝 y] fun z ↦
        ((w z * A.thetaLoc j (A.transition j i z) : ℝ) : ℂ) •
          Frm.transMatC i j (A.transition j i z) := by
      filter_upwards [(A.transition j i).open_source.mem_nhds hdom] with z hz
      exact Set.indicator_of_mem hz _
    refine ContDiffAt.congr_of_eventuallyEq ?_ hEq
    have htr : ContDiffAt ℝ ∞ (A.transition j i) y :=
      (A.contDiffOn_transition j i).contDiffAt ((A.transition j i).open_source.mem_nhds hdom)
    have hθ : ContDiffAt ℝ ∞ (fun z ↦ A.thetaLoc j (A.transition j i z)) y :=
      (A.contDiff_thetaLoc j).contDiffAt.comp y htr
    have hsc : ContDiffAt ℝ ∞
        (fun z ↦ ((w z * A.thetaLoc j (A.transition j i z) : ℝ) : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (hw_diff.contDiffAt.mul hθ)
    have hmap : A.transition j i y ∈ (A.transition i j).source := by
      rw [← A.transition_symm_eq j i]; exact (A.transition j i).mapsTo hdom
    have hM_real : ContDiffAt ℝ ∞ (Frm.transMat i j) (A.transition j i y) :=
      (Frm.contDiffOn_transMat i j).contDiffAt ((A.transition i j).open_source.mem_nhds hmap)
    have hM_C : ContDiffAt ℝ ∞ (fun z ↦ Frm.transMatC i j (A.transition j i z)) y := by
      have hcomp : ContDiffAt ℝ ∞ (fun z ↦ Frm.transMat i j (A.transition j i z)) y :=
        hM_real.comp y htr
      have hlin : ContDiff ℝ ∞ (complexifyCLM (r₁ := r) (r₂ := r)) :=
        (complexifyCLM (r₁ := r) (r₂ := r)).contDiff
      simpa only [Function.comp_def, BundleFraming.transMatC_eq] using hlin.contDiffAt.comp y hcomp
    exact hsc.smul hM_C
  · have hnotK : y ∉ transCompact A i j w :=
      fun hK ↦ hdom (transCompact_subset_source i j hw_supp hK)
    have hEq : transWeight Frm i j w =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards
        [(isCompact_transCompact i j hw_cs hw_supp).isClosed.isOpen_compl.mem_nhds hnotK]
        with z hz
      exact Function.notMem_support.1 fun hs ↦ hz (support_transWeight_subset Frm i j hs)
    exact (contDiffAt_const (c := (0 : EuclideanSpace ℂ (Fin r) →L[ℂ]
      EuclideanSpace ℂ (Fin r)))).congr_of_eventuallyEq hEq

/-- Pointwise action of a localized chart transition operator on a function `u : ℝⁿ → ℂʳ`. -/
public def transSchwartzFun (Frm : BundleFraming A F V r) (i j : Fin A.card)
    (w : CoordinateSpace n → ℝ) (u : CoordinateSpace n → EuclideanSpace ℂ (Fin r))
    (y : CoordinateSpace n) : EuclideanSpace ℂ (Fin r) :=
  (A.transition j i).source.indicator
    (fun z ↦ transWeight Frm i j w z (u (A.transition j i z))) y

/-- Pointwise definitional expansion of `transSchwartzFun`. -/
public theorem transSchwartzFun_def (Frm : BundleFraming A F V r) (i j : Fin A.card)
    (w : CoordinateSpace n → ℝ) (u : CoordinateSpace n → EuclideanSpace ℂ (Fin r))
    (y : CoordinateSpace n) :
    transSchwartzFun Frm i j w u y =
      (A.transition j i).source.indicator
        (fun z ↦ transWeight Frm i j w z (u (A.transition j i z))) y := by rfl

/-- The support of `transSchwartzFun Frm i j w u` is contained in `transCompact A i j w`. -/
public theorem support_transSchwartzFun_subset (Frm : BundleFraming A F V r) (i j : Fin A.card)
    (w : CoordinateSpace n → ℝ) (u : CoordinateSpace n → EuclideanSpace ℂ (Fin r)) :
    Function.support (transSchwartzFun Frm i j w u) ⊆ transCompact A i j w := by
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hnot
  apply hy
  rw [transSchwartzFun_def]
  by_cases hdom : y ∈ (A.transition j i).source
  · rw [Set.indicator_of_mem hdom]
    have hw0 : transWeight Frm i j w y = 0 :=
      Function.notMem_support.1 fun hs ↦ hnot (support_transWeight_subset Frm i j hs)
    rw [hw0, zero_apply]
  · rw [Set.indicator_of_notMem hdom]

/-- Compact support of `transSchwartzFun Frm i j w u`. -/
public theorem hasCompactSupport_transSchwartzFun (Frm : BundleFraming A F V r) (i j : Fin A.card)
    {w : CoordinateSpace n → ℝ} (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ (A.chart i).target)
    (u : CoordinateSpace n → EuclideanSpace ℂ (Fin r)) :
    HasCompactSupport (transSchwartzFun Frm i j w u) :=
  (isCompact_transCompact i j hw_cs hw_supp).of_isClosed_subset isClosed_closure
    (closure_minimal (support_transSchwartzFun_subset Frm i j w u)
      (isCompact_transCompact i j hw_cs hw_supp).isClosed)

/-- Smoothness of `transSchwartzFun Frm i j w u` for smooth `w` and `u`. -/
public theorem contDiff_transSchwartzFun [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (i j : Fin A.card) {w : CoordinateSpace n → ℝ}
    (hw_diff : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ (A.chart i).target)
    {u : CoordinateSpace n → EuclideanSpace ℂ (Fin r)} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (transSchwartzFun Frm i j w u) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hdom : y ∈ (A.transition j i).source
  · have hEq : transSchwartzFun Frm i j w u =ᶠ[𝓝 y] fun z ↦
        (transWeight Frm i j w z).restrictScalars ℝ (u (A.transition j i z)) := by
      filter_upwards [(A.transition j i).open_source.mem_nhds hdom] with z hz
      exact Set.indicator_of_mem hz _
    refine ContDiffAt.congr_of_eventuallyEq ?_ hEq
    have htr : ContDiffAt ℝ ∞ (A.transition j i) y :=
      (A.contDiffOn_transition j i).contDiffAt ((A.transition j i).open_source.mem_nhds hdom)
    have hW : ContDiffAt ℝ ∞ (fun z ↦ (transWeight Frm i j w z).restrictScalars ℝ) y :=
      (ContinuousLinearMap.restrictScalarsL ℂ (EuclideanSpace ℂ (Fin r))
        (EuclideanSpace ℂ (Fin r)) ℝ ℝ).contDiff.contDiffAt.comp y
        (contDiff_transWeight Frm i j hw_diff hw_cs hw_supp).contDiffAt
    exact hW.clm_apply (hu.contDiffAt.comp y htr)
  · have hnotK : y ∉ transCompact A i j w :=
      fun hK ↦ hdom (transCompact_subset_source i j hw_supp hK)
    have hEq : transSchwartzFun Frm i j w u =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards
        [(isCompact_transCompact i j hw_cs hw_supp).isClosed.isOpen_compl.mem_nhds hnotK]
        with z hz
      exact Function.notMem_support.1 fun hs ↦ hz (support_transSchwartzFun_subset Frm i j w u hs)
    exact (contDiffAt_const (c := (0 : EuclideanSpace ℂ (Fin r)))).congr_of_eventuallyEq hEq

/-- Localized transition operator on Schwartz functions. -/
public def transSchwartz [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    (i j : Fin A.card) (w : CoordinateSpace n → ℝ) (hw_diff : ContDiff ℝ ∞ w)
    (hw_cs : HasCompactSupport w) (hw_supp : tsupport w ⊆ (A.chart i).target)
    (u : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) :=
  (hasCompactSupport_transSchwartzFun Frm i j hw_cs hw_supp u).toSchwartzMap
    (contDiff_transSchwartzFun Frm i j hw_diff hw_cs hw_supp (u.smooth ⊤))

/-- Pointwise evaluation of `transSchwartz`. -/
@[simp] public theorem transSchwartz_apply [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (i j : Fin A.card) (w : CoordinateSpace n → ℝ)
    (hw_diff : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ (A.chart i).target)
    (u : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) (y : CoordinateSpace n) :
    transSchwartz Frm i j w hw_diff hw_cs hw_supp u y = transSchwartzFun Frm i j w u y :=
  HasCompactSupport.toSchwartzMap_toFun _ _ y

/-- Additivity of `transSchwartzFun` in the input function `u`. -/
public theorem transSchwartzFun_add (Frm : BundleFraming A F V r) (i j : Fin A.card)
    (w : CoordinateSpace n → ℝ) (u v : CoordinateSpace n → EuclideanSpace ℂ (Fin r))
    (y : CoordinateSpace n) :
    transSchwartzFun Frm i j w (u + v) y =
      transSchwartzFun Frm i j w u y + transSchwartzFun Frm i j w v y := by
  rw [transSchwartzFun_def, transSchwartzFun_def, transSchwartzFun_def]
  by_cases hdom : y ∈ (A.transition j i).source <;> simp [hdom]

/-- Complex scalar homogeneity of `transSchwartzFun` in the input function `u`. -/
public theorem transSchwartzFun_smul (Frm : BundleFraming A F V r) (i j : Fin A.card)
    (w : CoordinateSpace n → ℝ) (c : ℂ) (u : CoordinateSpace n → EuclideanSpace ℂ (Fin r))
    (y : CoordinateSpace n) :
    transSchwartzFun Frm i j w (c • u) y = c • transSchwartzFun Frm i j w u y := by
  rw [transSchwartzFun_def, transSchwartzFun_def]
  by_cases hdom : y ∈ (A.transition j i).source <;> simp [hdom]

/-- `transSchwartzFun` is invariant under pre-multiplication by any radial bump function `b`
centered at `0` with inner radius `2 ≤ b.rIn`. -/
public theorem transSchwartzFun_bump_smul (Frm : BundleFraming A F V r) (i j : Fin A.card)
    (w : CoordinateSpace n → ℝ) (b : ContDiffBump (0 : CoordinateSpace n)) (hb : 2 ≤ b.rIn)
    (u : CoordinateSpace n → EuclideanSpace ℂ (Fin r)) (y : CoordinateSpace n) :
    transSchwartzFun Frm i j w (fun z ↦ (b z : ℂ) • u z) y =
      transSchwartzFun Frm i j w u y := by
  simp only [transSchwartzFun_def, transWeight_def]
  by_cases hdom : y ∈ (A.transition j i).source
  · simp only [Set.indicator_of_mem hdom, smul_apply, map_smul, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, mul_left_comm,
      mul_bump_eq_of_tsupport_subset b
        ((A.tsupport_thetaLoc_subset j).trans (Metric.closedBall_subset_closedBall hb))]
  · simp [hdom]

private theorem real_smul_eq_complex_smul {r : ℕ} (c : ℝ) (v : EuclideanSpace ℂ (Fin r)) :
    c • v = (c : ℂ) • v := by
  rw [← algebraMap_smul ℂ c v, Complex.coe_algebraMap]

/-- Cocycle summation identity for `transSchwartzFun`: composing with `A.thetaLoc j` and summing
over `j` recovers the direct transition from chart `l` to chart `i`. -/
public theorem sum_transSchwartzFun_glue (Frm : BundleFraming A F V r) (i l : Fin A.card)
    (w : CoordinateSpace n → ℝ) (hw_supp : tsupport w ⊆ (A.chart i).target)
    (u : CoordinateSpace n → EuclideanSpace ℂ (Fin r)) (y : CoordinateSpace n) :
    ∑ j : Fin A.card,
        transSchwartzFun Frm i j w (transSchwartzFun Frm j l (A.thetaLoc j) u) y =
      transSchwartzFun Frm i l w u y := by
  by_cases hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5
  · set x : M := (A.chart i).symm y
    have hxi : x ∈ (A.chart i).source :=
      (A.chart i).map_target (by rw [A.target_eq]; exact hy5)
    by_cases hxl : x ∈ (A.chart l).source
    · have hyl : y ∈ (A.transition l i).source := by
        rw [A.transition_source_eq]; exact ⟨hy5, hxl⟩
      have hterm : ∀ j : Fin A.card,
          transSchwartzFun Frm i j w (transSchwartzFun Frm j l (A.thetaLoc j) u) y =
            ((A.theta j x) ^ 2 : ℝ) • transSchwartzFun Frm i l w u y := fun j ↦ by
        by_cases hxj : x ∈ (A.chart j).source
        · have hyj : y ∈ (A.transition j i).source := by
            rw [A.transition_source_eq]; exact ⟨hy5, hxj⟩
          set z : CoordinateSpace n := A.transition j i y with hz_def
          have hz_eq : z = A.chart j x := A.transition_apply j i y
          have hz5 : z ∈ Metric.ball (0 : CoordinateSpace n) 5 := by
            rw [← A.target_eq j, hz_eq]; exact (A.chart j).map_source hxj
          have hzx : (A.chart j).symm z = x := by
            rw [hz_eq]; exact (A.chart j).left_inv hxj
          have hzl : z ∈ (A.transition l j).source := by
            rw [A.transition_source_eq, Set.mem_inter_iff, Set.mem_preimage, hzx]
            exact ⟨hz5, hxl⟩
          have hcomp_tr : A.transition l j z = A.transition l i y := by
            rw [A.transition_apply, A.transition_apply, hzx]
          have hz_ij : z ∈ (A.transition i j).source := by
            rw [A.transition_source_eq, Set.mem_inter_iff, Set.mem_preimage, hzx]
            exact ⟨hz5, hxi⟩
          have hzl_jl : A.transition l j z ∈ (A.transition j l).source := by
            rw [← A.transition_symm_eq l j]; exact (A.transition l j).mapsTo hzl
          have hpt_jl : (A.chart j).symm z = (A.chart l).symm (A.transition l j z) := by
            rw [hzx, A.transition_apply, hzx, (A.chart l).left_inv hxl]
          have hM : (Frm.transMatC i j z).comp (Frm.transMatC j l (A.transition l j z)) =
              Frm.transMatC i l (A.transition l i y) := by
            rw [Frm.transMatC_comp i j l hz_ij hzl_jl hpt_jl, hcomp_tr]
          have hθj : A.thetaLoc j z = A.theta j x := by
            rw [hz_eq]; exact A.thetaLoc_comp_chart j hxj
          have hM_ap : Frm.transMatC i j z
              (Frm.transMatC j l (A.transition l j z) (u (A.transition l j z))) =
              Frm.transMatC i l (A.transition l i y) (u (A.transition l i y)) := by
            rw [← ContinuousLinearMap.comp_apply, hM, hcomp_tr]
          simp only [transSchwartzFun, transWeight, Set.indicator_of_mem hyj,
            Set.indicator_of_mem hyl, ← hz_def, Set.indicator_of_mem hzl, smul_apply, map_smul,
            real_smul_eq_complex_smul, smul_smul]
          rw [hM_ap, hcomp_tr, hθj]
          congr 1
          push_cast
          ring
        · have hnot : y ∉ (A.transition j i).source := by
            rw [A.transition_source_eq]; exact fun h ↦ hxj h.2
          have hθ0 : A.theta j x = 0 :=
            image_eq_zero_of_notMem_tsupport fun ht ↦ hxj (A.tsupport_theta_subset_source j ht)
          simp [transSchwartzFun, Set.indicator_of_notMem hnot, hθ0]
      simp_rw [hterm, ← Finset.sum_smul, A.sum_theta_sq, one_smul]
    · have hnotl : y ∉ (A.transition l i).source := by
        rw [A.transition_source_eq]; exact fun h ↦ hxl h.2
      rw [transSchwartzFun, Set.indicator_of_notMem hnotl]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hxj : x ∈ (A.chart j).source
      · have hzx : (A.chart j).symm (A.transition j i y) = x := by
          rw [A.transition_apply]; exact (A.chart j).left_inv hxj
        have hnot_jl : A.transition j i y ∉ (A.transition l j).source := by
          rw [A.transition_source_eq, Set.mem_inter_iff, Set.mem_preimage, hzx]
          exact fun h ↦ hxl h.2
        simp [transSchwartzFun, Set.indicator_of_notMem hnot_jl]
      · have hnot_ji : y ∉ (A.transition j i).source := by
          rw [A.transition_source_eq]; exact fun h ↦ hxj h.2
        simp [transSchwartzFun, Set.indicator_of_notMem hnot_ji]
  · have hnot_w : y ∉ tsupport w :=
      fun hw ↦ hy5 (by rw [← A.target_eq i]; exact hw_supp hw)
    have hw0 : w y = 0 := image_eq_zero_of_notMem_tsupport hnot_w
    have hzero : ∀ j' v, transSchwartzFun Frm i j' w v y = 0 := fun j' v ↦ by
      simp only [transSchwartzFun_def, transWeight_def]
      by_cases hdom : y ∈ (A.transition j' i).source <;> simp [hdom, hw0]
    rw [hzero l u]
    exact Finset.sum_eq_zero fun j _ ↦ hzero j _

/-- Action of `∑ j, transSchwartzFun Frm i j w` on the weighted local components of a smooth
section `s` recovers `w • localComplex s i`. -/
public theorem sum_transSchwartzFun_weightedComplex (Frm : BundleFraming A F V r) (i : Fin A.card)
    (w : CoordinateSpace n → ℝ) (hw_supp : tsupport w ⊆ (A.chart i).target)
    (s : ComplexSection I F V) (y : CoordinateSpace n) :
    ∑ j : Fin A.card, transSchwartzFun Frm i j w (Frm.weightedComplex s j) y =
      (w y : ℂ) • Frm.localComplex s i y := by
  by_cases hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5
  · set x : M := (A.chart i).symm y
    have hterm : ∀ j : Fin A.card,
        transSchwartzFun Frm i j w (Frm.weightedComplex s j) y =
          ((A.theta j x) ^ 2 : ℝ) • ((w y : ℂ) • Frm.localComplex s i y) := fun j ↦ by
      by_cases hxj : x ∈ (A.chart j).source
      · have hyj : y ∈ (A.transition j i).source := by
          rw [A.transition_source_eq]; exact ⟨hy5, hxj⟩
        set z : CoordinateSpace n := A.transition j i y with hz_def
        have hz_ij : z ∈ (A.transition i j).source := by
          rw [← A.transition_symm_eq j i]; exact (A.transition j i).mapsTo hyj
        have htr_inv : A.transition i j z = y := by
          rw [← A.transition_symm_eq j i]; exact (A.transition j i).left_inv hyj
        have hθj : A.thetaLoc j z = A.theta j x := by
          rw [show z = A.chart j x from A.transition_apply j i y]
          exact A.thetaLoc_comp_chart j hxj
        have hloc : Frm.transMatC i j z (Frm.localComplex s j z) = Frm.localComplex s i y := by
          rw [← localComplex_transition Frm s i j hz_ij, htr_inv]
        simp only [transSchwartzFun, transWeight, Set.indicator_of_mem hyj, ← hz_def,
          Frm.weightedComplex_eq_smul, smul_apply, real_smul_eq_complex_smul, map_smul, smul_smul]
        rw [hloc, hθj]
        congr 1
        push_cast
        ring
      · have hnot : y ∉ (A.transition j i).source := by
          rw [A.transition_source_eq]; exact fun h ↦ hxj h.2
        have hθ0 : A.theta j x = 0 :=
          image_eq_zero_of_notMem_tsupport fun ht ↦ hxj (A.tsupport_theta_subset_source j ht)
        simp [transSchwartzFun, Set.indicator_of_notMem hnot, hθ0]
    simp_rw [hterm, ← Finset.sum_smul, A.sum_theta_sq, one_smul]
  · have hw0 : w y = 0 := image_eq_zero_of_notMem_tsupport fun hw ↦
      hy5 (by rw [← A.target_eq i]; exact hw_supp hw)
    rw [hw0, Complex.ofReal_zero, zero_smul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [transSchwartzFun_def, transWeight_def]
    by_cases hdom : y ∈ (A.transition j i).source <;> simp [hdom, hw0]

private theorem weightedComplex_zero (Frm : BundleFraming A F V r) (i : Fin A.card)
    (y : CoordinateSpace n) : Frm.weightedComplex 0 i y = 0 := by
  simpa using Frm.weightedComplex_smul 0 0 i y

private theorem weightedComplex_sum {ι : Type*} (Frm : BundleFraming A F V r)
    (t : Finset ι) (f : ι → ComplexSection I F V) (i : Fin A.card) (y : CoordinateSpace n) :
    Frm.weightedComplex (∑ j ∈ t, f j) i y = ∑ j ∈ t, Frm.weightedComplex (f j) i y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [weightedComplex_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Frm.weightedComplex_add, ih, Finset.sum_insert ha]

/-- Reconstructing a global smooth complexified section from a tuple of smooth chart functions
`g : Fin A.card → ℝⁿ → ℂʳ` via `∑ j, complexSectionOfLocal j (θ_j • g_j)` yields weighted local
components equal to `∑ j, transSchwartzFun Frm i j (A.thetaLoc i) (g j)`. -/
public theorem weightedComplex_sum_complexSectionOfLocal [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r)
    (g : Fin A.card → CoordinateSpace n → EuclideanSpace ℂ (Fin r))
    (hg : ∀ j, ContDiff ℝ ∞ (g j)) :
    ∃ s : ComplexSection I F V, ∀ (i : Fin A.card) (y : CoordinateSpace n),
      Frm.weightedComplex s i y =
        ∑ j : Fin A.card, transSchwartzFun Frm i j (A.thetaLoc i) (g j) y := by
  have hdiff : ∀ j, ContDiff ℝ ∞ (fun z ↦ (A.thetaLoc j z : ℂ) • g j z) := fun j ↦
    (Complex.ofRealCLM.contDiff.comp (A.contDiff_thetaLoc j)).smul (hg j)
  have hsupp : ∀ j, tsupport (fun z ↦ (A.thetaLoc j z : ℂ) • g j z) ⊆ Metric.ball 0 5 := fun j ↦
    (closure_minimal (fun z hz ↦ by
      rw [Function.mem_support] at hz
      have hne : (A.thetaLoc j z : ℂ) ≠ 0 := left_ne_zero_of_smul hz
      exact A.tsupport_thetaLoc_subset j (subset_tsupport _ (Complex.ofReal_ne_zero.1 hne)))
      Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball (by norm_num))
  have hcs : ∀ j, HasCompactSupport (fun z ↦ (A.thetaLoc j z : ℂ) • g j z) := fun j ↦
    (isCompact_closedBall (0 : CoordinateSpace n) 2).of_isClosed_subset isClosed_closure
      (closure_minimal (fun z hz ↦ by
        rw [Function.mem_support] at hz
        exact A.tsupport_thetaLoc_subset j
          (subset_tsupport _ (Complex.ofReal_ne_zero.1 (left_ne_zero_of_smul hz))))
        Metric.isClosed_closedBall)
  refine ⟨∑ j : Fin A.card,
    Frm.complexSectionOfLocal j (fun z ↦ (A.thetaLoc j z : ℂ) • g j z) (hdiff j) (hcs j) (hsupp j),
    fun i y ↦ ?_⟩
  rw [weightedComplex_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5
  · by_cases hdom : y ∈ (A.transition j i).source
    · set z : CoordinateSpace n := A.transition j i y with hz_def
      have hz_ij : z ∈ (A.transition i j).source := by
        rw [← A.transition_symm_eq j i]; exact (A.transition j i).mapsTo hdom
      have htr_inv : A.transition i j z = y := by
        rw [← A.transition_symm_eq j i]; exact (A.transition j i).left_inv hdom
      have hloc : Frm.localComplex (Frm.complexSectionOfLocal j
          (fun z' ↦ (A.thetaLoc j z' : ℂ) • g j z') (hdiff j) (hcs j) (hsupp j)) i y =
          Frm.transMatC i j z ((A.thetaLoc j z : ℂ) • g j z) := by
        rw [← htr_inv, localComplex_transition Frm _ i j hz_ij,
          Frm.localComplex_complexSectionOfLocal_self]
      rw [Frm.weightedComplex_eq_smul, transSchwartzFun, Set.indicator_of_mem hdom, transWeight,
        Set.indicator_of_mem hdom, ← hz_def, hloc, map_smul, smul_apply, real_smul_eq_complex_smul,
        smul_smul, Complex.ofReal_mul]
    · have hnotj : (A.chart i).symm y ∉ (A.chart j).source := fun hx ↦
        hdom (by rw [A.transition_source_eq]; exact ⟨hy5, hx⟩)
      rw [Frm.weightedComplex_eq_smul, transSchwartzFun, Set.indicator_of_notMem hdom,
        Frm.localComplex_complexSectionOfLocal_eq_zero_of_notMem i j _ _ _ _ hy5 hnotj, smul_zero]
  · have hθ0 : A.thetaLoc i y = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦
      hy5 (tsupport_thetaLoc_subset_ball A i (by norm_num : (2 : ℝ) < 5) ht)
    rw [Frm.weightedComplex_eq_smul, hθ0, zero_smul]
    simp only [transSchwartzFun_def, transWeight_def]
    by_cases hdom : y ∈ (A.transition j i).source <;> simp [hdom, hθ0]

end TransitionWeight

/-! ### Boundedness of chart transitions on `H^k` and gluing operators -/

section TransitionOperators

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ} {A : BallAtlas I M n}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] {r : ℕ}

private theorem exists_uniform_iteratedFDeriv_bound {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {U K : Set (CoordinateSpace n)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {f : CoordinateSpace n → G} (hf : ContDiffOn ℝ ∞ f U) (l : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ l, ∀ y ∈ K, ‖iteratedFDeriv ℝ m f y‖ ≤ B := by
  have hsingle : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖iteratedFDeriv ℝ m f y‖ ≤ C := fun m ↦ by
    have hcont : ContinuousOn (fun y ↦ iteratedFDerivWithin ℝ m f U y) K :=
      (hf.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).mono hKU
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨max 0 C, le_max_left _ _, fun y hy ↦ ?_⟩
    rw [← iteratedFDerivWithin_of_isOpen m hU (hKU hy)]
    exact (hC y hy).trans (le_max_right _ _)
  choose C hC0 hC using hsingle
  refine ⟨∑ m ∈ Finset.range (l + 1), C m, Finset.sum_nonneg fun m _ ↦ hC0 m, fun m hm y hy ↦ ?_⟩
  exact (hC m y hy).trans
    (Finset.single_le_sum (fun m' _ ↦ hC0 m') (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))

omit [T2Space M] in
private theorem exists_abs_det_fderiv_transition_lower_bound (i j : Fin A.card)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (hKU : K ⊆ (A.transition j i).source) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, δ ≤ |(fderiv ℝ (A.transition j i) y).det| := by
  by_cases hne : K.Nonempty
  · have hcont : ContinuousOn (fun y ↦ |(fderiv ℝ (A.transition j i) y).det|) K :=
      ((A.contDiffOn_abs_det_fderiv_transition j i).continuousOn).mono hKU
    obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hcont
    refine ⟨|(fderiv ℝ (A.transition j i) y₀).det|,
      abs_pos.2 (A.det_fderiv_transition_ne_zero j i (hKU hy₀)), fun y hy ↦ hmin hy⟩
  · refine ⟨1, one_pos, fun y hy ↦ (hne ⟨y, hy⟩).elim⟩

private theorem exists_integral_iteratedFDeriv_transSchwartz_le [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (i j : Fin A.card) (w : CoordinateSpace n → ℝ)
    (hw_diff : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ (A.chart i).target) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r)),
      ∫ y, ‖iteratedFDeriv ℝ l (transSchwartz Frm i j w hw_diff hw_cs hw_supp u) y‖ ^ 2 ≤
        C * ∑ m ∈ Finset.range (l + 1), ∫ z, ‖iteratedFDeriv ℝ m u z‖ ^ 2 := by
  set K := transCompact A i j w
  set U := (A.transition j i).source
  have hU : IsOpen U := (A.transition j i).open_source
  have hK : IsCompact K := isCompact_transCompact i j hw_cs hw_supp
  have hKU : K ⊆ U := transCompact_subset_source i j hw_supp
  have hW_diff : ContDiff ℝ ∞ (fun z ↦ (transWeight Frm i j w z).restrictScalars ℝ) :=
    (ContinuousLinearMap.restrictScalarsL ℂ (EuclideanSpace ℂ (Fin r))
      (EuclideanSpace ℂ (Fin r)) ℝ ℝ).contDiff.comp
      (contDiff_transWeight Frm i j hw_diff hw_cs hw_supp)
  obtain ⟨MW, hMW0, hMW⟩ := exists_uniform_iteratedFDeriv_bound hU hK hKU hW_diff.contDiffOn l
  obtain ⟨B, hB0, hB⟩ := exists_uniform_iteratedFDeriv_bound hU hK hKU
    (A.contDiffOn_transition j i) l
  obtain ⟨δ, hδ0, hδ⟩ := exists_abs_det_fderiv_transition_lower_bound i j hK hKU
  set Npart : ℝ := ∑ a ∈ Finset.range (l + 1),
    (l.choose a : ℝ) * MW * (max 1 B ^ (l - a) * (Fintype.card (OrderedFinpartition (l - a)) : ℝ))
  have hNpart0 : 0 ≤ Npart := Finset.sum_nonneg fun a _ ↦ by positivity
  set C₁ : ℝ := Npart ^ 2 * ((l + 1 : ℕ) : ℝ) * δ⁻¹
  refine ⟨C₁, by positivity, fun u ↦ ?_⟩
  set v := transSchwartz Frm i j w hw_diff hw_cs hw_supp u
  have hv_pt : ∀ y, ‖iteratedFDeriv ℝ l v y‖ ≤
      K.indicator
        (fun y ↦ Npart * ∑ m ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ m u (A.transition j i y)‖)
        y := fun y ↦ by
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy]
      have hyU : y ∈ U := hKU hy
      have hEq_v : (v : CoordinateSpace n → EuclideanSpace ℂ (Fin r)) =ᶠ[𝓝 y]
          fun z ↦ (transWeight Frm i j w z).restrictScalars ℝ (u (A.transition j i z)) := by
        filter_upwards [hU.mem_nhds hyU] with z hz
        rw [transSchwartz_apply, transSchwartzFun, Set.indicator_of_mem hz]
        rfl
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hEq_v l).eq_of_nhds,
        ← iteratedFDerivWithin_of_isOpen l hU hyU]
      have hcomp_diff : ContDiffOn ℝ ∞ ((u : CoordinateSpace n → EuclideanSpace ℂ (Fin r)) ∘
          A.transition j i) U :=
        (u.smooth ⊤).comp_contDiffOn (A.contDiffOn_transition j i)
      have hleib := norm_iteratedFDerivWithin_clm_apply (N := (∞ : WithTop ℕ∞)) (n := l)
        hW_diff.contDiffOn hcomp_diff hU.uniqueDiffOn hyU (by simp)
      refine hleib.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have hal : a ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      rw [iteratedFDerivWithin_of_isOpen a hU hyU, iteratedFDerivWithin_of_isOpen (l - a) hU hyU]
      have hfaa : ‖iteratedFDeriv ℝ (l - a)
          ((u : CoordinateSpace n → EuclideanSpace ℂ (Fin r)) ∘ A.transition j i) y‖ ≤
          max 1 B ^ (l - a) * (Fintype.card (OrderedFinpartition (l - a)) : ℝ) *
            ∑ m ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ := by
        have h1 := ContDiffAt.norm_iteratedFDeriv_comp_le_sum (m := l - a)
          ((u.smooth ⊤).contDiffAt.of_le (by simp))
          (((A.contDiffOn_transition j i).contDiffAt (hU.mem_nhds hyU)).of_le (by simp))
          (fun m _ hm ↦ hB m (hm.trans (Nat.sub_le l a)) y hy)
        refine h1.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ c : OrderedFinpartition (l - a), ‖iteratedFDeriv ℝ c.length u (A.transition j i y)‖
            ≤ ∑ _c : OrderedFinpartition (l - a),
                ∑ m ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ := by
              refine Finset.sum_le_sum fun c _ ↦ Finset.single_le_sum
                (f := fun m ↦ ‖iteratedFDeriv ℝ m u (A.transition j i y)‖)
                (fun _ _ ↦ norm_nonneg _)
                (Finset.mem_range.2 (Nat.lt_succ_of_le (c.length_le.trans (Nat.sub_le l a))))
          _ = (Fintype.card (OrderedFinpartition (l - a)) : ℝ) *
                ∑ m ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc (l.choose a : ℝ) * ‖iteratedFDeriv ℝ a (fun z ↦
              (transWeight Frm i j w z).restrictScalars ℝ) y‖ *
            ‖iteratedFDeriv ℝ (l - a)
              ((u : CoordinateSpace n → EuclideanSpace ℂ (Fin r)) ∘ A.transition j i) y‖
          ≤ (l.choose a : ℝ) * MW *
              (max 1 B ^ (l - a) * (Fintype.card (OrderedFinpartition (l - a)) : ℝ) *
                ∑ m ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ m u (A.transition j i y)‖) := by
            gcongr
            exact hMW a hal y hy
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hy]
      have hEq0 : (v : CoordinateSpace n → EuclideanSpace ℂ (Fin r)) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
        rw [transSchwartz_apply]
        exact Function.notMem_support.1 fun hs ↦ hz (support_transSchwartzFun_subset Frm i j w u hs)
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hEq0 l).eq_of_nhds]
      cases l with
      | zero => rw [norm_iteratedFDeriv_zero, norm_zero]
      | succ m => rw [iteratedFDeriv_const_of_ne m.succ_ne_zero, Pi.zero_apply, norm_zero]
  have hv_zero_compl : ∀ y ∉ K, ‖iteratedFDeriv ℝ l v y‖ ^ 2 = 0 := fun y hy ↦ by
    have h0 := hv_pt y
    rw [Set.indicator_of_notMem hy] at h0
    rw [le_antisymm h0 (norm_nonneg _), zero_pow two_ne_zero]
  have hint_v : Integrable (fun y ↦ ‖iteratedFDeriv ℝ l v y‖ ^ 2) volume := by
    have hcs_v : HasCompactSupport (fun y ↦ ‖iteratedFDeriv ℝ l v y‖ ^ 2) :=
      hK.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy ↦ by
        rw [Function.mem_support] at hy
        by_contra hnot
        exact hy (hv_zero_compl y hnot)) hK.isClosed)
    exact (((v.smooth l).continuous_iteratedFDeriv le_rfl).norm.pow
      2).integrable_of_hasCompactSupport hcs_v
  have hint_u : ∀ m : ℕ, Integrable (fun z ↦ ‖iteratedFDeriv ℝ m u z‖ ^ 2) volume :=
    fun m ↦ integrable_sq_norm_iteratedFDeriv m u
  have hint_K : ∀ m : ℕ, IntegrableOn
      (fun y ↦ ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ ^ 2) K volume := fun m ↦
    ((((u.smooth m).continuous_iteratedFDeriv le_rfl).comp_continuousOn
      ((A.contDiffOn_transition j i).continuousOn.mono hKU)).norm.pow 2).integrableOn_compact hK
  have hint_det : ∀ m : ℕ, IntegrableOn
      (fun y ↦ |(fderiv ℝ (A.transition j i) y).det| *
        ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ ^ 2) K volume := fun m ↦
    ((((A.contDiffOn_abs_det_fderiv_transition j i).continuousOn.mono hKU).mul
      ((((u.smooth m).continuous_iteratedFDeriv le_rfl).comp_continuousOn
        ((A.contDiffOn_transition j i).continuousOn.mono hKU)).norm.pow 2))).integrableOn_compact hK
  have hstep1 : ∫ y, ‖iteratedFDeriv ℝ l v y‖ ^ 2 = ∫ y in K, ‖iteratedFDeriv ℝ l v y‖ ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hv_zero_compl).symm
  have hstep2 : ∫ y in K, ‖iteratedFDeriv ℝ l v y‖ ^ 2 ≤
      Npart ^ 2 * ((l + 1 : ℕ) : ℝ) *
        ∑ m ∈ Finset.range (l + 1), ∫ y in K, ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ ^ 2 := by
    rw [← integral_finsetSum _ fun m _ ↦ hint_K m, ← integral_const_mul]
    refine setIntegral_mono_on hint_v.integrableOn
      ((integrable_finsetSum _ fun m _ ↦ hint_K m).const_mul _) hK.measurableSet fun y hy ↦ ?_
    have h1 := hv_pt y
    rw [Set.indicator_of_mem hy] at h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow] at hsq
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (l + 1))
      (f := fun m ↦ ‖iteratedFDeriv ℝ m u (A.transition j i y)‖)
    simp only [Finset.card_range] at hcs
    calc ‖iteratedFDeriv ℝ l v y‖ ^ 2
        ≤ Npart ^ 2 * (∑ m ∈ Finset.range (l + 1),
            ‖iteratedFDeriv ℝ m u (A.transition j i y)‖) ^ 2 := hsq
      _ ≤ Npart ^ 2 * (((l + 1 : ℕ) : ℝ) *
            ∑ m ∈ Finset.range (l + 1), ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = _ := by ring
  have hstep3 : ∀ m ∈ Finset.range (l + 1),
      ∫ y in K, ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ ^ 2 ≤
        δ⁻¹ * ∫ z, ‖iteratedFDeriv ℝ m u z‖ ^ 2 := fun m _ ↦ by
    have h1 : ∫ y in K, ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ ^ 2 ≤
        ∫ y in K, δ⁻¹ * (|(fderiv ℝ (A.transition j i) y).det| *
          ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ ^ 2) := by
      refine setIntegral_mono_on (hint_K m) ((hint_det m).const_mul δ⁻¹) hK.measurableSet
        fun y hy ↦ ?_
      have hge : 1 ≤ δ⁻¹ * |(fderiv ℝ (A.transition j i) y).det| := by
        rw [inv_mul_eq_div, one_le_div hδ0]
        exact hδ y hy
      calc ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ ^ 2
          = 1 * ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ ^ 2 := (one_mul _).symm
        _ ≤ (δ⁻¹ * |(fderiv ℝ (A.transition j i) y).det|) *
              ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hge (sq_nonneg _)
        _ = _ := by ring
    have hcov : ∫ y in K, |(fderiv ℝ (A.transition j i) y).det| *
          ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ ^ 2 =
        ∫ z in A.transition j i '' K, ‖iteratedFDeriv ℝ m u z‖ ^ 2 := by
      symm
      have hf' : ∀ y ∈ K,
          HasFDerivWithinAt (A.transition j i) (fderiv ℝ (A.transition j i) y) K y := fun y hy ↦
        (((A.contDiffOn_transition j i).contDiffAt (hU.mem_nhds (hKU hy))).differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt
      simpa only [smul_eq_mul] using integral_image_eq_integral_abs_det_fderiv_smul volume
        hK.measurableSet hf' ((A.transition j i).injOn.mono hKU)
        (fun z ↦ ‖iteratedFDeriv ℝ m u z‖ ^ 2)
    calc ∫ y in K, ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ ^ 2
        ≤ δ⁻¹ * ∫ y in K, |(fderiv ℝ (A.transition j i) y).det| *
            ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ ^ 2 := by
          rw [← integral_const_mul]; exact h1
      _ = δ⁻¹ * ∫ z in A.transition j i '' K, ‖iteratedFDeriv ℝ m u z‖ ^ 2 := by rw [hcov]
      _ ≤ δ⁻¹ * ∫ z, ‖iteratedFDeriv ℝ m u z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral (hint_u m) (.of_forall fun _ ↦ sq_nonneg _))
            (inv_nonneg.2 hδ0.le)
  calc ∫ y, ‖iteratedFDeriv ℝ l v y‖ ^ 2
      = ∫ y in K, ‖iteratedFDeriv ℝ l v y‖ ^ 2 := hstep1
    _ ≤ Npart ^ 2 * ((l + 1 : ℕ) : ℝ) *
          ∑ m ∈ Finset.range (l + 1), ∫ y in K, ‖iteratedFDeriv ℝ m u (A.transition j i y)‖ ^ 2 :=
        hstep2
    _ ≤ Npart ^ 2 * ((l + 1 : ℕ) : ℝ) *
          ∑ m ∈ Finset.range (l + 1), (δ⁻¹ * ∫ z, ‖iteratedFDeriv ℝ m u z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep3) (by positivity)
    _ = C₁ * ∑ m ∈ Finset.range (l + 1), ∫ z, ‖iteratedFDeriv ℝ m u z‖ ^ 2 := by
        rw [← Finset.mul_sum]; ring

/-- `H^k` boundedness of `transSchwartz` on Schwartz functions. -/
public theorem exists_norm_toBesselPotentialSpaceCLM_transSchwartz_le
    [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r) (k : ℕ) (i j : Fin A.card)
    (w : CoordinateSpace n → ℝ) (hw_diff : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ (A.chart i).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r)),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
          (transSchwartz Frm i j w hw_diff hw_cs hw_supp u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ := by
  choose CL hCL0 hCL using
    exists_integral_iteratedFDeriv_transSchwartz_le Frm i j w hw_diff hw_cs hw_supp
  set M : ℝ := ∑ l ∈ Finset.range (k + 1),
    (k.choose l : ℝ) * (n ^ l : ℝ) * CL l *
      ∑ m ∈ Finset.range (l + 1), ((n : ℝ) * (2 * π) ^ 2) ^ m
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun l _ ↦ mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hCL0 l))
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine ⟨Real.sqrt M, Real.sqrt_nonneg M, fun u ↦ ?_⟩
  have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
        (transSchwartz Frm i j w hw_diff hw_cs hw_supp u)‖ ^ 2 ≤
      M * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 := by
    refine (sq_norm_toBesselPotentialSpaceCLM_le_sum_iteratedFDeriv k _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hsum_m : ∑ m ∈ Finset.range (l + 1), ∫ z, ‖iteratedFDeriv ℝ m u z‖ ^ 2 ≤
        (∑ m ∈ Finset.range (l + 1), ((n : ℝ) * (2 * π) ^ 2) ^ m) *
          ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      exact integral_sq_norm_iteratedFDeriv_le_sq_norm_toBesselPotentialSpaceCLM
        ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)).trans hlk) u
    have hcoef_nn : 0 ≤ (k.choose l : ℝ) * (n ^ l : ℝ) * CL l :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hCL0 l)
    calc (k.choose l : ℝ) * (n ^ l : ℝ) *
            ∫ y, ‖iteratedFDeriv ℝ l (transSchwartz Frm i j w hw_diff hw_cs hw_supp u) y‖ ^ 2
        ≤ (k.choose l : ℝ) * (n ^ l : ℝ) *
            (CL l * ∑ m ∈ Finset.range (l + 1), ∫ z, ‖iteratedFDeriv ℝ m u z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hCL l u) (by positivity)
      _ = (k.choose l : ℝ) * (n ^ l : ℝ) * CL l *
            ∑ m ∈ Finset.range (l + 1), ∫ z, ‖iteratedFDeriv ℝ m u z‖ ^ 2 := by ring
      _ ≤ (k.choose l : ℝ) * (n ^ l : ℝ) * CL l *
            ((∑ m ∈ Finset.range (l + 1), ((n : ℝ) * (2 * π) ^ 2) ^ m) *
              ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_m hcoef_nn
      _ = ((k.choose l : ℝ) * (n ^ l : ℝ) * CL l *
            ∑ m ∈ Finset.range (l + 1), ((n : ℝ) * (2 * π) ^ 2) ^ m) *
            ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 := by ring
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hM0, Real.sqrt_sq (norm_nonneg _)] at h1
  exact h1

/-- Linear map on Schwartz functions into `H^k` induced by `transSchwartz`. -/
private def transLinearMap [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    (k : ℕ) (i j : Fin A.card) (w : CoordinateSpace n → ℝ) (hw_diff : ContDiff ℝ ∞ w)
    (hw_cs : HasCompactSupport w) (hw_supp : tsupport w ⊆ (A.chart i).target) :
    𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) →ₗ[ℂ]
      H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) where
  toFun u :=
    SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
      (transSchwartz Frm i j w hw_diff hw_cs hw_supp u)
  map_add' u v := by
    rw [← map_add]; congr 1; ext1 y; exact transSchwartzFun_add Frm i j w u v y
  map_smul' c u := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; ext1 y; exact transSchwartzFun_smul Frm i j w c u y

/-- Bounded chart-transition operator on `H^k(ℝⁿ, ℂʳ)` with spatial weight `w`. -/
public def transitionMatrix [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    (k : ℕ) (i j : Fin A.card) (w : CoordinateSpace n → ℝ) (hw_diff : ContDiff ℝ ∞ w)
    (hw_cs : HasCompactSupport w) (hw_supp : tsupport w ⊆ (A.chart i).target) :
    H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) →L[ℂ]
      H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) :=
  (transLinearMap Frm k i j w hw_diff hw_cs hw_supp).extendOfNorm
    (SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n)
      (F := EuclideanSpace ℂ (Fin r)) (k : ℝ) 2).toLinearMap

/-- Action of `transitionMatrix` on embedded Schwartz functions. -/
@[simp] public theorem transitionMatrix_toBesselPotentialSpaceCLM [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (i j : Fin A.card) (w : CoordinateSpace n → ℝ)
    (hw_diff : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ (A.chart i).target)
    (u : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    transitionMatrix Frm k i j w hw_diff hw_cs hw_supp
        (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
        (transSchwartz Frm i j w hw_diff hw_cs hw_supp u) := by
  obtain ⟨C, -, hC⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_transSchwartz_le Frm k i j w hw_diff hw_cs hw_supp
  exact LinearMap.extendOfNorm_eq
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := (2 : ℝ≥0∞)) (k : ℝ)
      ENNReal.ofNat_ne_top)
    ⟨C, hC⟩ u

/-- `transitionMatrix` commutes with Sobolev inclusions `H^{k₂} ↪ H^{k₁}`. -/
public theorem inclusion_transitionMatrix [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i j : Fin A.card)
    (w : CoordinateSpace n → ℝ) (hw_diff : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ (A.chart i).target)
    (u : H^{(k₂ : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    BesselPotentialSpace.inclusion (Nat.cast_le.2 hk)
        (transitionMatrix Frm k₂ i j w hw_diff hw_cs hw_supp u) =
      transitionMatrix Frm k₁ i j w hw_diff hw_cs hw_supp
        (BesselPotentialSpace.inclusion (Nat.cast_le.2 hk) u) := by
  have heq :
      BesselPotentialSpace.inclusion (Nat.cast_le.2 hk) ∘L
          transitionMatrix Frm k₂ i j w hw_diff hw_cs hw_supp =
        transitionMatrix Frm k₁ i j w hw_diff hw_cs hw_supp ∘L
          BesselPotentialSpace.inclusion (Nat.cast_le.2 hk) :=
    BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun ψ ↦ by
      simp only [ContinuousLinearMap.comp_apply, transitionMatrix_toBesselPotentialSpaceCLM,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
  exact DFunLike.congr_fun heq u

/-- Left multiplication of `transitionMatrix` by a complex Schwartz function `φ` multiplies its
weight `w` pointwise. -/
public theorem smulLeftCLM_transitionMatrix [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (i j : Fin A.card) (φ : 𝓢(CoordinateSpace n, ℂ))
    {w w' : CoordinateSpace n → ℝ} (hw_diff : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ (A.chart i).target) (hw'_diff : ContDiff ℝ ∞ w')
    (hw'_cs : HasCompactSupport w') (hw'_supp : tsupport w' ⊆ (A.chart i).target)
    (hφw : ∀ y, φ y * (w y : ℂ) = (w' y : ℂ))
    (u : H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    BesselPotentialSpace.smulLeftCLM (k : ℝ) φ
        (transitionMatrix Frm k i j w hw_diff hw_cs hw_supp u) =
      transitionMatrix Frm k i j w' hw'_diff hw'_cs hw'_supp u := by
  have heq :
      BesselPotentialSpace.smulLeftCLM (k : ℝ) φ ∘L
          transitionMatrix Frm k i j w hw_diff hw_cs hw_supp =
        transitionMatrix Frm k i j w' hw'_diff hw'_cs hw'_supp :=
    BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun ψ ↦ by
      simp only [ContinuousLinearMap.comp_apply, transitionMatrix_toBesselPotentialSpaceCLM]
      apply BesselPotentialSpace.ext
      rw [BesselPotentialSpace.toDistr_smulLeftCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
      congr 1
      ext1 y
      rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, transSchwartz_apply,
        transSchwartz_apply]
      simp only [transSchwartzFun_def, transWeight_def]
      by_cases hdom : y ∈ (A.transition j i).source
      · simp only [Set.indicator_of_mem hdom, smul_apply, smul_smul, Complex.ofReal_mul,
          ← mul_assoc, hφw y]
      · simp [hdom]
  exact DFunLike.congr_fun heq u

/-- `transitionMatrix` is right-invariant under `smulLeftCLM k (bumpSchwartz b)` whenever
`2 ≤ b.rIn`. -/
public theorem transitionMatrix_smulLeftCLM_bump [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (i j : Fin A.card) (w : CoordinateSpace n → ℝ)
    (hw_diff : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ (A.chart i).target)
    (b : ContDiffBump (0 : CoordinateSpace n)) (hb : 2 ≤ b.rIn)
    (u : H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    transitionMatrix Frm k i j w hw_diff hw_cs hw_supp
        (BesselPotentialSpace.smulLeftCLM (k : ℝ) (bumpSchwartz b) u) =
      transitionMatrix Frm k i j w hw_diff hw_cs hw_supp u := by
  have heq :
      transitionMatrix Frm k i j w hw_diff hw_cs hw_supp ∘L
          BesselPotentialSpace.smulLeftCLM (k : ℝ) (bumpSchwartz b) =
        transitionMatrix Frm k i j w hw_diff hw_cs hw_supp :=
    BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun ψ ↦ by
      simp only [ContinuousLinearMap.comp_apply]
      have hsm : BesselPotentialSpace.smulLeftCLM (k : ℝ) (bumpSchwartz b)
          (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 ψ) =
          SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
            (SchwartzMap.smulLeftCLM (EuclideanSpace ℂ (Fin r))
              (bumpSchwartz b : CoordinateSpace n → ℂ) ψ) := by
        apply BesselPotentialSpace.ext
        simp [TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
      rw [hsm, transitionMatrix_toBesselPotentialSpaceCLM,
        transitionMatrix_toBesselPotentialSpaceCLM]
      congr 1
      ext1 y
      simp only [transSchwartz_apply]
      have hfn : (SchwartzMap.smulLeftCLM (EuclideanSpace ℂ (Fin r))
          (bumpSchwartz b : CoordinateSpace n → ℂ) ψ :
          CoordinateSpace n → EuclideanSpace ℂ (Fin r)) =
          fun z ↦ (b z : ℂ) • ψ z := funext fun z ↦ by
        rw [SchwartzMap.smulLeftCLM_apply_apply (bumpSchwartz b).hasTemperateGrowth,
          bumpSchwartz_apply]
      rw [hfn, transSchwartzFun_bump_smul Frm i j w b hb]
  exact DFunLike.congr_fun heq u

/-- Standard chart-gluing matrix operator `G_{ij}` on `H^k` with weight `A.thetaLoc i`. -/
public def glueMatrix [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    (k : ℕ) (i j : Fin A.card) :
    H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) →L[ℂ]
      H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) :=
  transitionMatrix Frm k i j (A.thetaLoc i) (A.contDiff_thetaLoc i)
    (A.hasCompactSupport_thetaLoc i) (tsupport_thetaLoc_subset_target A i)

/-- Action of `glueMatrix` on embedded Schwartz functions. -/
@[simp] public theorem glueMatrix_toBesselPotentialSpaceCLM [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (i j : Fin A.card)
    (u : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    glueMatrix Frm k i j (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
        (transSchwartz Frm i j (A.thetaLoc i) (A.contDiff_thetaLoc i)
          (A.hasCompactSupport_thetaLoc i) (tsupport_thetaLoc_subset_target A i) u) :=
  transitionMatrix_toBesselPotentialSpaceCLM Frm k i j _ _ _ _ u

/-- Compatibility of `glueMatrix` with Sobolev inclusion `H^{k₂} ↪ H^{k₁}`. -/
public theorem inclusion_glueMatrix [ContMDiffVectorBundle ∞ F V I] (Frm : BundleFraming A F V r)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i j : Fin A.card)
    (u : H^{(k₂ : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    BesselPotentialSpace.inclusion (Nat.cast_le.2 hk) (glueMatrix Frm k₂ i j u) =
      glueMatrix Frm k₁ i j (BesselPotentialSpace.inclusion (Nat.cast_le.2 hk) u) :=
  inclusion_transitionMatrix Frm hk i j _ _ _ _ u

/-- Left multiplication by `bumpSchwartz b` acts trivially on the image of `glueMatrix` whenever
`2 ≤ b.rIn`. -/
public theorem smulLeftCLM_bump_glueMatrix [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (i j : Fin A.card)
    (b : ContDiffBump (0 : CoordinateSpace n)) (hb : 2 ≤ b.rIn)
    (u : H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    BesselPotentialSpace.smulLeftCLM (k : ℝ) (bumpSchwartz b) (glueMatrix Frm k i j u) =
      glueMatrix Frm k i j u :=
  smulLeftCLM_transitionMatrix Frm k i j (bumpSchwartz b) _ _ _ _ _ _
    (fun y ↦ by
      rw [bumpSchwartz_apply, ← Complex.ofReal_mul,
        mul_bump_eq_of_tsupport_subset b
          ((A.tsupport_thetaLoc_subset i).trans (Metric.closedBall_subset_closedBall hb)) y])
    u

/-- Left multiplication of `transitionMatrix` by `thetaLocSchwartz A i` recovers `glueMatrix`
whenever `A.thetaLoc i y * w y = A.thetaLoc i y` for all `y`. -/
public theorem smulLeftCLM_thetaLoc_transitionMatrix [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (i j : Fin A.card) (w : CoordinateSpace n → ℝ)
    (hw_diff : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ (A.chart i).target)
    (hw_one : ∀ y, A.thetaLoc i y * w y = A.thetaLoc i y)
    (u : H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    BesselPotentialSpace.smulLeftCLM (k : ℝ) (thetaLocSchwartz A i)
        (transitionMatrix Frm k i j w hw_diff hw_cs hw_supp u) =
      glueMatrix Frm k i j u :=
  smulLeftCLM_transitionMatrix Frm k i j (thetaLocSchwartz A i) hw_diff hw_cs hw_supp _ _ _
    (fun y ↦ by rw [thetaLocSchwartz_apply, ← Complex.ofReal_mul, hw_one y]) u

/-- `glueMatrix` is right-invariant under `smulLeftCLM k (bumpSchwartz b)` whenever
`2 ≤ b.rIn`. -/
public theorem glueMatrix_smulLeftCLM_bump [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (i j : Fin A.card)
    (b : ContDiffBump (0 : CoordinateSpace n)) (hb : 2 ≤ b.rIn)
    (u : H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    glueMatrix Frm k i j (BesselPotentialSpace.smulLeftCLM (k : ℝ) (bumpSchwartz b) u) =
      glueMatrix Frm k i j u :=
  transitionMatrix_smulLeftCLM_bump Frm k i j _ _ _ _ b hb u

/-- Cocycle composition identity on `H^k`: `∑ j, T_{ij}^w ∘ G_{jl} = T_{il}^w`. -/
public theorem sum_transitionMatrix_glueMatrix [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (i l : Fin A.card) (w : CoordinateSpace n → ℝ)
    (hw_diff : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ (A.chart i).target)
    (u : H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    ∑ j : Fin A.card,
        transitionMatrix Frm k i j w hw_diff hw_cs hw_supp (glueMatrix Frm k j l u) =
      transitionMatrix Frm k i l w hw_diff hw_cs hw_supp u := by
  have heq :
      (∑ j : Fin A.card,
          transitionMatrix Frm k i j w hw_diff hw_cs hw_supp ∘L glueMatrix Frm k j l) =
        transitionMatrix Frm k i l w hw_diff hw_cs hw_supp :=
    BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun ψ ↦ by
      simp only [sum_apply, ContinuousLinearMap.comp_apply,
        glueMatrix_toBesselPotentialSpaceCLM, transitionMatrix_toBesselPotentialSpaceCLM,
        ← map_sum]
      congr 1
      ext1 y
      simp only [sum_apply, transSchwartz_apply]
      exact sum_transSchwartzFun_glue Frm i l w hw_supp ψ y
  simpa only [sum_apply, ContinuousLinearMap.comp_apply] using DFunLike.congr_fun heq u

/-- Idempotent cocycle identity for `glueMatrix` on `H^k`: `∑ j, G_{ij} ∘ G_{jl} = G_{il}`. -/
public theorem sum_glueMatrix_glueMatrix [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (i l : Fin A.card)
    (u : H^{(k : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r))) :
    ∑ j : Fin A.card, glueMatrix Frm k i j (glueMatrix Frm k j l u) = glueMatrix Frm k i l u :=
  sum_transitionMatrix_glueMatrix Frm k i l _ _ _ _ u

omit [T2Space M] in
/-- Smooth `w • localComplex s i` packaged as a Schwartz function for any smooth compactly
supported weight `w` with `tsupport w ⊆ (A.chart i).target`. -/
public def weightLocalComplexSchwartz [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (i : Fin A.card) (w : CoordinateSpace n → ℝ)
    (hw_diff : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ (A.chart i).target) (s : ComplexSection I F V) :
    𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) := by
  have hfn : ContDiff ℝ ∞ (fun y ↦ (w y : ℂ) • Frm.localComplex s i y) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ (A.chart i).target
    · have hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5 := by
        rwa [← A.target_eq i]
      have hloc_re : ContDiffAt ℝ ∞ (Frm.localFun s.re i) y :=
        (Frm.contDiffOn_localFun s.re i).contDiffAt (Metric.isOpen_ball.mem_nhds hy5)
      have hloc_im : ContDiffAt ℝ ∞ (Frm.localFun s.im i) y :=
        (Frm.contDiffOn_localFun s.im i).contDiffAt (Metric.isOpen_ball.mem_nhds hy5)
      have hloc : ContDiffAt ℝ ∞ (Frm.localComplex s i) y := by
        have hEq : Frm.localComplex s i = fun z ↦
            ofRealEucl r (Frm.localFun s.re i z) +
              Complex.I • ofRealEucl r (Frm.localFun s.im i z) :=
          funext fun z ↦ by rw [Frm.localComplex_eq, mkComplexEucl_eq_add_smul]
        rw [hEq]
        exact ((ofRealEucl r).contDiff.contDiffAt.comp y hloc_re).add
          (((ofRealEucl r).contDiff.contDiffAt.comp y hloc_im).const_smul Complex.I)
      exact (Complex.ofRealCLM.contDiff.comp hw_diff).contDiffAt.smul hloc
    · have hnot : y ∉ tsupport w := fun h ↦ hy (hw_supp h)
      have hEq : (fun z ↦ (w z : ℂ) • Frm.localComplex s i z) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero, zero_smul]
      exact (contDiffAt_const (c := (0 : EuclideanSpace ℂ (Fin r)))).congr_of_eventuallyEq hEq
  have hcs : HasCompactSupport (fun y ↦ (w y : ℂ) • Frm.localComplex s i y) :=
    hw_cs.of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy ↦
        subset_tsupport _ (Complex.ofReal_ne_zero.1 (left_ne_zero_of_smul hy))) isClosed_closure)
  exact hcs.toSchwartzMap hfn

omit [T2Space M] in
/-- Pointwise evaluation of `weightLocalComplexSchwartz`. -/
@[simp] public theorem weightLocalComplexSchwartz_apply [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (i : Fin A.card) (w : CoordinateSpace n → ℝ)
    (hw_diff : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ (A.chart i).target) (s : ComplexSection I F V)
    (y : CoordinateSpace n) :
    weightLocalComplexSchwartz Frm i w hw_diff hw_cs hw_supp s y =
      (w y : ℂ) • Frm.localComplex s i y := by
  dsimp only [weightLocalComplexSchwartz]
  exact HasCompactSupport.toSchwartzMap_toFun _ _ y

/-- Weighted gluing compatibility for smooth sections: applying `transitionMatrix` with weight
`w` to the weighted local components recovers `weightLocalComplexSchwartz` in `H^k`. -/
public theorem sum_transitionMatrix_weightedComplex [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (i : Fin A.card) (w : CoordinateSpace n → ℝ)
    (hw_diff : ContDiff ℝ ∞ w) (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ (A.chart i).target) (s : ComplexSection I F V) :
    ∑ j : Fin A.card, transitionMatrix Frm k i j w hw_diff hw_cs hw_supp
        (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (Frm.weightedComplexSchwartz s j)) =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
        (weightLocalComplexSchwartz Frm i w hw_diff hw_cs hw_supp s) := by
  simp only [transitionMatrix_toBesselPotentialSpaceCLM, ← map_sum]
  congr 1
  ext1 y
  have hfun : ∀ j, (Frm.weightedComplexSchwartz s j :
      CoordinateSpace n → EuclideanSpace ℂ (Fin r)) = Frm.weightedComplex s j :=
    fun j ↦ funext (Frm.weightedComplexSchwartz_apply s j)
  rw [sum_apply, weightLocalComplexSchwartz_apply]
  simp_rw [transSchwartz_apply, hfun]
  exact sum_transSchwartzFun_weightedComplex Frm i w hw_supp s y

/-- Gluing compatibility for smooth sections: `∑ j, G_{ij} (θ_j s_j) = θ_i s_i` in `H^k`. -/
public theorem sum_glueMatrix_weightedComplex [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V r) (k : ℕ) (i : Fin A.card) (s : ComplexSection I F V) :
    ∑ j : Fin A.card, glueMatrix Frm k i j
        (SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (Frm.weightedComplexSchwartz s j)) =
      SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (Frm.weightedComplexSchwartz s i) := by
  have hwt : weightLocalComplexSchwartz Frm i (A.thetaLoc i) (A.contDiff_thetaLoc i)
      (A.hasCompactSupport_thetaLoc i) (tsupport_thetaLoc_subset_target A i) s =
      Frm.weightedComplexSchwartz s i := by
    ext1 y
    rw [weightLocalComplexSchwartz_apply, Frm.weightedComplexSchwartz_apply,
      Frm.weightedComplex_eq_smul, real_smul_eq_complex_smul]
  rw [← hwt]
  exact sum_transitionMatrix_weightedComplex Frm k i (A.thetaLoc i) (A.contDiff_thetaLoc i)
    (A.hasCompactSupport_thetaLoc i) (tsupport_thetaLoc_subset_target A i) s

end TransitionOperators

end PaperLib.Geometry.IndexTheory
