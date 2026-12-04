module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic
public import PaperLib.Analysis.PositiveDefinite.MercerTrace
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Polynomial

import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boundary-Adapted Multiresolution and Dyadic Wavelet Bases on `[0, 1]`

Foundational carrier structures, index equivalences, covariance-kernel spectral theory, and
unconditional Haar and sharpness theorems for boundary-adapted orthonormal wavelet bases on
`Set.Icc (0 : ℝ) 1` equipped with `PaperLib.MeasureTheory.unitIccComapMeasure`, proved in Lean with
standard axioms:

1. **Unit-interval Lebesgue probability space**: `unitIccComapMeasure` is `IsProbabilityMeasure`
   and `IsOpenPosMeasure`, with `‖f.toLp 2 unitIccComapMeasure ℝ‖ ≤ ‖f‖`.
2. **Multiresolution (`BoundaryWaveletMRA`) and dyadic-block (`DyadicWaveletBasis`) carriers**:
   continuous $C^m([0, 1])$ families forming an orthonormal `HilbertBasis` of
   `Lp ℝ 2 unitIccComapMeasure` with polynomial moment cancellation up to degree `m`, two-sided
   $2^{j/2}$ supremum scaling, and uniform spatial overlap `≤ overlapBound`.
3. **Hilbert's-hotel MRA-to-dyadic re-indexing (`BoundaryWaveletMRA.toDyadicWaveletBasis`)**:
   explicit bijection `mraDyadicEquiv` converting any `BoundaryWaveletMRA m` into a
   `DyadicWaveletBasis m` with overlap `max (2 ^ coarseScale) (overlapBound + 1)`.
4. **Pointwise local Weyl bound and truncated covariance kernels**: uniform bound
   `∑ k, (psi r k x) ^ 2 ≤ overlapBound * C ^ 2 * 2 ^ r`, exact eigenpairs, Hilbert–Schmidt norm,
   positive semidefiniteness, and Mercer trace `∑ r ∈ Finset.range (R + 1), 2 ^ r * μ_eig r`.
5. **Unconditional Haar witness and sharpness**: discontinuous Haar orthonormal system
   `dyadicHaarWavelet` on `Set.Icc (0 : ℝ) 1`, dyadic-support $L^\infty$ blowup lower bound
   `K ^ (-1 / 2) * 2 ^ (r / 2) ≤ ‖f‖`, and sharpness of `1 ≤ overlapBound`.

## Main definitions

- `PaperLib.MeasureTheory.unitIccComapMeasure`,
  `PaperLib.MeasureTheory.BoundaryWaveletMRA`, `PaperLib.MeasureTheory.DyadicWaveletBasis`,
  `PaperLib.MeasureTheory.mraDyadicEquiv`,
  `PaperLib.MeasureTheory.BoundaryWaveletMRA.toDyadicWaveletBasis`,
  `PaperLib.MeasureTheory.DyadicWaveletBasis.truncatedKernel`,
  `PaperLib.MeasureTheory.dyadicHaarWavelet`.

## Main results

- `PaperLib.MeasureTheory.norm_toLp_unitIccComapMeasure_le_norm`,
  `PaperLib.MeasureTheory.contDiffOn_unitIcc_dite_iff`,
  `PaperLib.MeasureTheory.BoundaryWaveletMRA.vanishing_moment_polynomial`,
  `PaperLib.MeasureTheory.BoundaryWaveletMRA.abs_integral_wavelet_le_of_polynomial_approx`.
- `PaperLib.MeasureTheory.DyadicWaveletBasis.sum_sq_apply_le`,
  `PaperLib.MeasureTheory.DyadicWaveletBasis.hilbertSchmidtIntegralCLM_truncatedKernel_psi`,
  `PaperLib.MeasureTheory.DyadicWaveletBasis.posSemidef_truncatedKernel`,
  `PaperLib.MeasureTheory.DyadicWaveletBasis.operatorTrace_truncatedKernel`,
  `PaperLib.MeasureTheory.DyadicWaveletBasis.norm_truncatedKernel_toLp_sq`.
- `PaperLib.MeasureTheory.orthonormal_dyadicHaarWaveletLp`,
  `PaperLib.MeasureTheory.ncard_support_dyadicHaarWavelet_le_one`,
  `PaperLib.MeasureTheory.iSup_abs_dyadicHaarWavelet`,
  `PaperLib.MeasureTheory.not_continuous_dyadicHaarWavelet`,
  `PaperLib.MeasureTheory.rpow_neg_half_mul_two_rpow_half_le_norm`,
  `PaperLib.MeasureTheory.not_exists_norm_le_of_dyadic_support`,
  `PaperLib.MeasureTheory.not_forall_ncard_support_le_zero`.

## References

* A. Cohen, I. Daubechies, and P. Vial, *Wavelets on the interval and fast wavelet transforms*,
  Appl. Comput. Harmon. Anal. **1** (1993), no. 1, 54–81, `doi:10.1006/acha.1993.1005`.
* S. Mallat, *A Wavelet Tour of Signal Processing*, Academic Press / Elsevier, 1999,
  `doi:10.1016/b978-0-12-466606-1.x5000-4`.
* Y. Meyer, *Wavelets and Operators*, Cambridge University Press, 1992,
  `doi:10.1017/cbo9780511623820`.
-/

public section

noncomputable section

open Finset Function Set Topology
open MeasureTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate Matrix

namespace PaperLib.MeasureTheory

/-! ### 1. Unit-interval subtype Lebesgue probability measure and smoothness API -/

/-- Canonical Lebesgue probability measure on the compact unit interval `Set.Icc (0 : ℝ) 1`,
obtained as the subtype pullback `Measure.comap Subtype.val volume`. -/
abbrev unitIccComapMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume

/-- Definitional unfolding of `unitIccComapMeasure`. -/
theorem unitIccComapMeasure_def :
    unitIccComapMeasure = Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume := rfl

/-- Measure of any subset `s` of `Set.Icc (0 : ℝ) 1` under `unitIccComapMeasure` equals the
Lebesgue measure of its ambient image in `ℝ`. -/
theorem unitIccComapMeasure_apply (s : Set (Set.Icc (0 : ℝ) 1)) :
    unitIccComapMeasure s = volume (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply volume s

/-- Total measure of `Set.univ` under `unitIccComapMeasure` is `1`. -/
theorem unitIccComapMeasure_univ : unitIccComapMeasure Set.univ = 1 := by
  rw [unitIccComapMeasure_apply, Subtype.coe_image_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

/-- Real-valued total measure of `Set.univ` under `unitIccComapMeasure` is `1`. -/
theorem unitIccComapMeasure_real_univ : unitIccComapMeasure.real Set.univ = 1 := by
  simpa using measureReal_comap_subtype_Icc_univ (zero_le_one' ℝ)

/-- `unitIccComapMeasure` is a probability measure on `Set.Icc (0 : ℝ) 1`. -/
instance instIsProbabilityMeasureUnitIccComapMeasure :
    IsProbabilityMeasure unitIccComapMeasure :=
  ⟨unitIccComapMeasure_univ⟩

/-- `unitIccComapMeasure` assigns strictly positive measure to every nonempty open subset of
`Set.Icc (0 : ℝ) 1`. -/
instance instIsOpenPosMeasureUnitIccComapMeasure : unitIccComapMeasure.IsOpenPosMeasure :=
  isOpenPosMeasure_comap_subtype_Icc zero_lt_one

/-- Bridge from Bochner integration against `unitIccComapMeasure` to `∫ x in Set.Icc 0 1, g' x`. -/
theorem integral_unitIccComapMeasure_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : Set.Icc (0 : ℝ) 1 → E} {g' : ℝ → E}
    (hg : ∀ x : Set.Icc (0 : ℝ) 1, g x = g' x) :
    ∫ x : Set.Icc (0 : ℝ) 1, g x ∂unitIccComapMeasure = ∫ x in Set.Icc (0 : ℝ) 1, g' x :=
  integral_comap_subtype_Icc_eq_setIntegral hg

/-- Bridge from Bochner integration against `unitIccComapMeasure` to `∫ x in (0 : ℝ)..1, g' x`. -/
theorem integral_unitIccComapMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : Set.Icc (0 : ℝ) 1 → E} {g' : ℝ → E}
    (hg : ∀ x : Set.Icc (0 : ℝ) 1, g x = g' x) :
    ∫ x : Set.Icc (0 : ℝ) 1, g x ∂unitIccComapMeasure = ∫ x in (0 : ℝ)..1, g' x :=
  integral_comap_subtype_Icc_eq_intervalIntegral zero_le_one hg

private theorem continuousMap_integrable_unitIcc {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {ν : Measure α} [IsFiniteMeasure ν] (f : C(α, ℝ)) :
    Integrable f ν :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Inner product in `Lp ℝ 2 unitIccComapMeasure` of two continuous functions on `[0, 1]` equals
the integral of their pointwise product. -/
theorem inner_toLp_unitIccComapMeasure (f g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ⟪f.toLp 2 unitIccComapMeasure ℝ, g.toLp 2 unitIccComapMeasure ℝ⟫_ℝ =
      ∫ x : Set.Icc (0 : ℝ) 1, f x * g x ∂unitIccComapMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp (p := 2) (μ := unitIccComapMeasure) (𝕜 := ℝ),
    g.coeFn_toLp (p := 2) (μ := unitIccComapMeasure) (𝕜 := ℝ)] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Squared $L^2([0, 1])$ norm of `f : C(Set.Icc (0 : ℝ) 1, ℝ)` equals `∫ x, (f x) ^ 2`. -/
theorem norm_toLp_unitIccComapMeasure_sq (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ‖f.toLp 2 unitIccComapMeasure ℝ‖ ^ 2 =
      ∫ x : Set.Icc (0 : ℝ) 1, (f x) ^ 2 ∂unitIccComapMeasure := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_unitIccComapMeasure]
  exact integral_congr_ae (.of_forall fun x ↦ (sq (f x)).symm)

/-- On the probability space `([0, 1], unitIccComapMeasure)`, the $L^2$ norm of any continuous
function is bounded above by its uniform norm `‖f‖`. -/
theorem norm_toLp_unitIccComapMeasure_le_norm (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ‖f.toLp 2 unitIccComapMeasure ℝ‖ ≤ ‖f‖ := by
  have hsq : ‖f.toLp 2 unitIccComapMeasure ℝ‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_toLp_unitIccComapMeasure_sq]
    calc ∫ x : Set.Icc (0 : ℝ) 1, (f x) ^ 2 ∂unitIccComapMeasure
        ≤ ∫ _ : Set.Icc (0 : ℝ) 1, ‖f‖ ^ 2 ∂unitIccComapMeasure := by
          refine integral_mono (continuousMap_integrable_unitIcc (f * f) |>.congr
            (.of_forall fun x ↦ (sq (f x)).symm)) (integrable_const _) fun x ↦ ?_
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f x)) (f.norm_coe_le_norm x) 2
      _ = ‖f‖ ^ 2 := by rw [integral_const, unitIccComapMeasure_real_univ, one_smul]
  nlinarith [norm_nonneg (f.toLp 2 unitIccComapMeasure ℝ), norm_nonneg f]

/-- `ContDiffOn ℝ m` on `Set.Icc (0 : ℝ) 1` of the zero-extended representative of
`f : C(Set.Icc (0 : ℝ) 1, ℝ)` depends only on the values on `[0, 1]` and coincides with
`ContDiffOn ℝ m g (Set.Icc (0 : ℝ) 1)` for any ambient function `g : ℝ → ℝ` extending `f`. -/
theorem contDiffOn_unitIcc_dite_iff (m : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {g : ℝ → ℝ}
    (hg : ∀ x : Set.Icc (0 : ℝ) 1, g x = f x) :
    ContDiffOn ℝ m (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0)
        (Set.Icc (0 : ℝ) 1) ↔
      ContDiffOn ℝ m g (Set.Icc (0 : ℝ) 1) :=
  contDiffOn_congr fun x hx ↦ by simp [hx, hg ⟨x, hx⟩]

/-! ### 2. Multiresolution and dyadic wavelet basis carriers on `[0, 1]` -/

/-- A boundary-adapted multiresolution orthonormal wavelet basis of $L^2([0, 1])$ of regularity
order `m : ℕ`: `2 ^ coarseScale` coarse scaling functions and detail wavelets at scales
`j ≥ coarseScale`, all of class $C^m([0, 1])$, forming an orthonormal Hilbert basis of
`Lp ℝ 2 unitIccComapMeasure` with `m + 1` vanishing polynomial moments, two-sided $2^{j/2}$
supremum-norm scaling, and uniformly bounded point overlap. -/
structure BoundaryWaveletMRA (m : ℕ) where
  /-- Coarse resolution level $J_0 \in \mathbb{N}$. -/
  coarseScale : ℕ
  /-- Coarse scaling functions $\varphi_k \in C([0, 1], \mathbb{R})$ for $0 \le k < 2^{J_0}$. -/
  scaling : Fin (2 ^ coarseScale) → C(Set.Icc (0 : ℝ) 1, ℝ)
  /-- Detail wavelets $\psi_{j, k} \in C([0, 1], \mathbb{R})$ for $j \ge J_0$ and $0 \le k < 2^j$.
  -/
  wavelet : ∀ j : ℕ, coarseScale ≤ j → Fin (2 ^ j) → C(Set.Icc (0 : ℝ) 1, ℝ)
  /-- Lower $L^\infty$ dyadic scaling constant $c > 0$. -/
  lowerConst : ℝ
  /-- Upper $L^\infty$ dyadic scaling constant $C \ge c$. -/
  upperConst : ℝ
  /-- Strict positivity of `lowerConst`. -/
  lowerConst_pos : 0 < lowerConst
  /-- Ordering `lowerConst ≤ upperConst`. -/
  lowerConst_le_upperConst : lowerConst ≤ upperConst
  /-- Uniform spatial overlap bound $N \ge 1$. -/
  overlapBound : ℕ
  /-- Positivity `1 ≤ overlapBound`. -/
  one_le_overlapBound : 1 ≤ overlapBound
  /-- $C^m([0, 1])$ smoothness of every coarse scaling function. -/
  contDiffOn_scaling : ∀ k : Fin (2 ^ coarseScale),
    ContDiffOn ℝ m (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then scaling k ⟨x, hx⟩ else 0)
      (Set.Icc (0 : ℝ) 1)
  /-- $C^m([0, 1])$ smoothness of every detail wavelet. -/
  contDiffOn_wavelet : ∀ (j : ℕ) (hj : coarseScale ≤ j) (k : Fin (2 ^ j)),
    ContDiffOn ℝ m (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then wavelet j hj k ⟨x, hx⟩ else 0)
      (Set.Icc (0 : ℝ) 1)
  /-- Combined orthonormal Hilbert basis of $L^2([0, 1])$. -/
  hilbertBasis :
    HilbertBasis (Fin (2 ^ coarseScale) ⊕ (Σ j : {j : ℕ // coarseScale ≤ j}, Fin (2 ^ j.1))) ℝ
      (Lp ℝ 2 unitIccComapMeasure)
  /-- Compatibility of `hilbertBasis` on coarse indices `Sum.inl k`. -/
  hilbertBasis_inl : ∀ k : Fin (2 ^ coarseScale),
    hilbertBasis (Sum.inl k) = (scaling k).toLp 2 unitIccComapMeasure ℝ
  /-- Compatibility of `hilbertBasis` on detail indices `Sum.inr ⟨j, k⟩`. -/
  hilbertBasis_inr : ∀ (j : {j : ℕ // coarseScale ≤ j}) (k : Fin (2 ^ j.1)),
    hilbertBasis (Sum.inr ⟨j, k⟩) = (wavelet j.1 j.2 k).toLp 2 unitIccComapMeasure ℝ
  /-- Vanishing polynomial moments $\int_0^1 x^d \psi_{j, k}(x)\,dx = 0$ for all $0 \le d \le m$.
  -/
  vanishing_moment : ∀ (j : ℕ) (hj : coarseScale ≤ j) (k : Fin (2 ^ j)) (d : ℕ), d ≤ m →
    ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ d * wavelet j hj k x ∂unitIccComapMeasure = 0
  /-- Lower $L^\infty([0, 1])$ dyadic scaling bound $c\,2^{j/2} \le \|\psi_{j, k}\|_\infty$. -/
  norm_lower : ∀ (j : ℕ) (hj : coarseScale ≤ j) (k : Fin (2 ^ j)),
    lowerConst * (2 : ℝ) ^ ((j : ℝ) / 2) ≤ ‖wavelet j hj k‖
  /-- Upper $L^\infty([0, 1])$ dyadic scaling bound $\|\psi_{j, k}\|_\infty \le C\,2^{j/2}$. -/
  norm_upper : ∀ (j : ℕ) (hj : coarseScale ≤ j) (k : Fin (2 ^ j)),
    ‖wavelet j hj k‖ ≤ upperConst * (2 : ℝ) ^ ((j : ℝ) / 2)
  /-- Pointwise support overlap bound $|\{k : \psi_{j, k}(x) \neq 0\}| \le N$. -/
  ncard_support_le : ∀ (j : ℕ) (hj : coarseScale ≤ j) (x : Set.Icc (0 : ℝ) 1),
    {k : Fin (2 ^ j) | wavelet j hj k x ≠ 0}.ncard ≤ overlapBound

namespace BoundaryWaveletMRA

attribute [simp, grind =] hilbertBasis_inl hilbertBasis_inr

variable {m : ℕ} (W : BoundaryWaveletMRA m)

/-- Strict positivity of `W.upperConst`. -/
theorem upperConst_pos : 0 < W.upperConst :=
  W.lowerConst_pos.trans_le W.lowerConst_le_upperConst

/-- Every coarse scaling function has unit $L^2([0, 1])$ norm. -/
@[simp]
theorem norm_scaling_toLp (k : Fin (2 ^ W.coarseScale)) :
    ‖(W.scaling k).toLp 2 unitIccComapMeasure ℝ‖ = 1 := by
  rw [← W.hilbertBasis_inl k]
  exact W.hilbertBasis.orthonormal.1 (Sum.inl k)

/-- Every detail wavelet has unit $L^2([0, 1])$ norm. -/
@[simp]
theorem norm_wavelet_toLp (j : ℕ) (hj : W.coarseScale ≤ j) (k : Fin (2 ^ j)) :
    ‖(W.wavelet j hj k).toLp 2 unitIccComapMeasure ℝ‖ = 1 := by
  rw [← W.hilbertBasis_inr ⟨j, hj⟩ k]
  exact W.hilbertBasis.orthonormal.1 (Sum.inr ⟨⟨j, hj⟩, k⟩)

/-- Every coarse scaling function satisfies `1 ≤ ‖W.scaling k‖` in $C([0, 1], \mathbb{R})$. -/
theorem one_le_norm_scaling (k : Fin (2 ^ W.coarseScale)) : 1 ≤ ‖W.scaling k‖ := by
  simpa only [W.norm_scaling_toLp k] using norm_toLp_unitIccComapMeasure_le_norm (W.scaling k)

/-- Every detail wavelet satisfies `1 ≤ ‖W.wavelet j hj k‖` in $C([0, 1], \mathbb{R})$. -/
theorem one_le_norm_wavelet (j : ℕ) (hj : W.coarseScale ≤ j) (k : Fin (2 ^ j)) :
    1 ≤ ‖W.wavelet j hj k‖ := by
  simpa only [W.norm_wavelet_toLp j hj k] using
    norm_toLp_unitIccComapMeasure_le_norm (W.wavelet j hj k)

/-- Equivalence between `Set.ncard` and `Finset.card` for the active detail support at `x`. -/
@[simp]
theorem card_filter_support_eq_ncard (j : ℕ) (hj : W.coarseScale ≤ j) (x : Set.Icc (0 : ℝ) 1)
    [DecidablePred fun k : Fin (2 ^ j) ↦ W.wavelet j hj k x ≠ 0] :
    (Finset.univ.filter fun k : Fin (2 ^ j) ↦ W.wavelet j hj k x ≠ 0).card =
      {k : Fin (2 ^ j) | W.wavelet j hj k x ≠ 0}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext k; simp

/-- `Finset.filter` form of `ncard_support_le`. -/
theorem card_filter_support_le (j : ℕ) (hj : W.coarseScale ≤ j) (x : Set.Icc (0 : ℝ) 1)
    [DecidablePred fun k : Fin (2 ^ j) ↦ W.wavelet j hj k x ≠ 0] :
    (Finset.univ.filter fun k : Fin (2 ^ j) ↦ W.wavelet j hj k x ≠ 0).card ≤ W.overlapBound := by
  rw [W.card_filter_support_eq_ncard]
  exact W.ncard_support_le j hj x

/-- Interval-integral form of polynomial moment cancellation on `[0, 1]`. -/
theorem intervalIntegral_vanishing_moment (j : ℕ) (hj : W.coarseScale ≤ j) (k : Fin (2 ^ j))
    {g : ℝ → ℝ} (hg : ∀ x : Set.Icc (0 : ℝ) 1, g x = W.wavelet j hj k x) {d : ℕ} (hd : d ≤ m) :
    ∫ x in (0 : ℝ)..1, x ^ d * g x = 0 := by
  rw [← integral_unitIccComapMeasure_eq_intervalIntegral (g := fun x ↦ (x : ℝ) ^ d *
    W.wavelet j hj k x) fun x ↦ by rw [hg x]]
  exact W.vanishing_moment j hj k d hd

/-- Every detail wavelet of `W` is orthogonal on `[0, 1]` to all real polynomials of degree at
most `m`. -/
theorem vanishing_moment_polynomial (j : ℕ) (hj : W.coarseScale ≤ j) (k : Fin (2 ^ j))
    {P : Polynomial ℝ} (hP : P.natDegree ≤ m) :
    ∫ x : Set.Icc (0 : ℝ) 1, P.eval (x : ℝ) * W.wavelet j hj k x ∂unitIccComapMeasure = 0 := by
  have hexp (x : Set.Icc (0 : ℝ) 1) :
      P.eval (x : ℝ) * W.wavelet j hj k x =
        ∑ d ∈ Finset.range (P.natDegree + 1),
          P.coeff d * ((x : ℝ) ^ d * W.wavelet j hj k x) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ ↦ mul_assoc _ _ _
  have hint (d : ℕ) :
      Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ P.coeff d * ((x : ℝ) ^ d * W.wavelet j hj k x))
        unitIccComapMeasure :=
    continuousMap_integrable_unitIcc
      ⟨_, continuous_const.mul ((continuous_subtype_val.pow d).mul (W.wavelet j hj k).continuous)⟩
  simp_rw [hexp]
  rw [integral_finsetSum _ fun d _ ↦ hint d]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd_le : d ≤ m := by have := Finset.mem_range.1 hd; omega
  rw [integral_const_mul, W.vanishing_moment j hj k d hd_le, mul_zero]

/-- **Local polynomial-approximation wavelet coefficient bound**: if `S ⊆ [0, 1]` is measurable,
contains `{x | wavelet j hj k x ≠ 0}`, and `|f x - P.eval x| ≤ M` on `S` for some polynomial `P`
with `P.natDegree ≤ m`, then `|∫ f * wavelet j hj k| ≤ M * (unitIccComapMeasure.real S).sqrt`. -/
theorem abs_integral_wavelet_le_of_polynomial_approx (j : ℕ) (hj : W.coarseScale ≤ j)
    (k : Fin (2 ^ j)) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {P : Polynomial ℝ} (hP : P.natDegree ≤ m)
    {S : Set (Set.Icc (0 : ℝ) 1)} (hS_meas : MeasurableSet S)
    (hS_supp : {x : Set.Icc (0 : ℝ) 1 | W.wavelet j hj k x ≠ 0} ⊆ S)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ x ∈ S, |f x - P.eval (x : ℝ)| ≤ M) :
    |∫ x : Set.Icc (0 : ℝ) 1, f x * W.wavelet j hj k x ∂unitIccComapMeasure| ≤
      M * Real.sqrt (unitIccComapMeasure.real S) := by
  let ψ := W.wavelet j hj k
  let P_cont : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ P.eval (x : ℝ), P.continuous.comp continuous_subtype_val⟩
  let diffC : C(Set.Icc (0 : ℝ) 1, ℝ) := f - P_cont
  have hint_eq :
      (∫ x : Set.Icc (0 : ℝ) 1, f x * ψ x ∂unitIccComapMeasure) =
        ∫ x : Set.Icc (0 : ℝ) 1, S.indicator diffC x * ψ x ∂unitIccComapMeasure := by
    have hfψ : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ f x * ψ x) unitIccComapMeasure :=
      continuousMap_integrable_unitIcc (f * ψ)
    have hPψ : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ P.eval (x : ℝ) * ψ x) unitIccComapMeasure :=
      continuousMap_integrable_unitIcc (P_cont * ψ)
    have hsub :
        (∫ x, f x * ψ x ∂unitIccComapMeasure) -
          ∫ x, P.eval (x : ℝ) * ψ x ∂unitIccComapMeasure =
          ∫ x, diffC x * ψ x ∂unitIccComapMeasure := by
      rw [← integral_sub hfψ hPψ]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [diffC, P_cont, sub_mul])
    rw [W.vanishing_moment_polynomial j hj k hP, sub_zero] at hsub
    rw [hsub]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hxS : x ∈ S
    · simp [hxS]
    · have hψ0 : ψ x = 0 := by_contra fun hne ↦ hxS (hS_supp hne)
      simp [hxS, hψ0]
  have hmemLp : MemLp (S.indicator diffC) 2 unitIccComapMeasure :=
    (diffC.memLp (p := 2) (μ := unitIccComapMeasure) ℝ).indicator hS_meas.nullMeasurableSet
  have hinner :
      ⟪hmemLp.toLp (S.indicator diffC), ψ.toLp 2 unitIccComapMeasure ℝ⟫_ℝ =
        ∫ x : Set.Icc (0 : ℝ) 1, S.indicator diffC x * ψ x ∂unitIccComapMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmemLp.coeFn_toLp,
      ψ.coeFn_toLp (p := 2) (μ := unitIccComapMeasure) (𝕜 := ℝ)] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm_sq : ‖hmemLp.toLp (S.indicator diffC)‖ ^ 2 ≤ M ^ 2 * unitIccComapMeasure.real S := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun x ↦ ⟪hmemLp.toLp (S.indicator diffC) x,
        hmemLp.toLp (S.indicator diffC) x⟫_ℝ) =ᵐ[unitIccComapMeasure]
        S.indicator (fun x ↦ (diffC x) ^ 2) := by
      filter_upwards [hmemLp.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]
      by_cases hxS : x ∈ S <;> simp [hxS, sq]
    rw [integral_congr_ae hae, integral_indicator hS_meas]
    calc ∫ x in S, (diffC x) ^ 2 ∂unitIccComapMeasure
        ≤ ∫ _ in S, M ^ 2 ∂unitIccComapMeasure := by
          refine setIntegral_mono_on
            (continuousMap_integrable_unitIcc (diffC * diffC) |>.congr
              (.of_forall fun x ↦ (sq (diffC x)).symm)).integrableOn
            (integrableOn_const (measure_ne_top _ _)) hS_meas fun x hx ↦ ?_
          have habs : |diffC x| ≤ M := by
            simpa only [diffC, P_cont, ContinuousMap.sub_apply, ContinuousMap.coe_mk] using hM x hx
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = M ^ 2 * unitIccComapMeasure.real S := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hnorm_le :
      ‖hmemLp.toLp (S.indicator diffC)‖ ≤ M * Real.sqrt (unitIccComapMeasure.real S) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine (Real.sqrt_le_sqrt hnorm_sq).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM_nn]
  rw [hint_eq, ← hinner, ← Real.norm_eq_abs]
  calc ‖⟪hmemLp.toLp (S.indicator diffC), ψ.toLp 2 unitIccComapMeasure ℝ⟫_ℝ‖
      ≤ ‖hmemLp.toLp (S.indicator diffC)‖ * ‖ψ.toLp 2 unitIccComapMeasure ℝ‖ :=
        norm_inner_le_norm _ _
    _ = ‖hmemLp.toLp (S.indicator diffC)‖ := by rw [W.norm_wavelet_toLp j hj k, mul_one]
    _ ≤ M * Real.sqrt (unitIccComapMeasure.real S) := hnorm_le

/-- Global polynomial-approximation bound on wavelet coefficients over `[0, 1]`. -/
theorem abs_integral_wavelet_le_norm_sub_polynomial (j : ℕ) (hj : W.coarseScale ≤ j)
    (k : Fin (2 ^ j)) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {P : Polynomial ℝ} (hP : P.natDegree ≤ m) :
    |∫ x : Set.Icc (0 : ℝ) 1, f x * W.wavelet j hj k x ∂unitIccComapMeasure| ≤
      ‖f - ⟨fun x ↦ P.eval (x : ℝ), P.continuous.comp continuous_subtype_val⟩‖ := by
  let P_cont : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ P.eval (x : ℝ), P.continuous.comp continuous_subtype_val⟩
  simpa only [unitIccComapMeasure_real_univ, Real.sqrt_one, mul_one] using
    W.abs_integral_wavelet_le_of_polynomial_approx j hj k f hP MeasurableSet.univ
      (Set.subset_univ _) (norm_nonneg (f - P_cont)) fun x _ ↦ (f - P_cont).norm_coe_le_norm x

end BoundaryWaveletMRA

/-- A dyadic-block orthonormal wavelet basis $(\psi_{r, k})_{r \ge 0,\, 0 \le k < 2^r}$ of
$L^2([0, 1])$ of regularity order `m : ℕ`: continuous functions of class $C^m([0, 1])$ forming an
orthonormal Hilbert basis of `Lp ℝ 2 unitIccComapMeasure` with two-sided $2^{r/2}$ supremum-norm
scaling and uniformly bounded point overlap. -/
structure DyadicWaveletBasis (m : ℕ) where
  /-- Wavelet basis functions $\psi_{r, k} \in C([0, 1], \mathbb{R})$ for $r \in \mathbb{N}$ and
  $0 \le k < 2^r$. -/
  psi : ∀ r : ℕ, Fin (2 ^ r) → C(Set.Icc (0 : ℝ) 1, ℝ)
  /-- Lower $L^\infty$ dyadic scaling constant $c > 0$. -/
  lowerConst : ℝ
  /-- Upper $L^\infty$ dyadic scaling constant $C \ge c$. -/
  upperConst : ℝ
  /-- Strict positivity of `lowerConst`. -/
  lowerConst_pos : 0 < lowerConst
  /-- Ordering `lowerConst ≤ upperConst`. -/
  lowerConst_le_upperConst : lowerConst ≤ upperConst
  /-- Uniform spatial overlap bound $N \ge 1$. -/
  overlapBound : ℕ
  /-- Positivity `1 ≤ overlapBound`. -/
  one_le_overlapBound : 1 ≤ overlapBound
  /-- $C^m([0, 1])$ smoothness of every basis function `psi r k`. -/
  contDiffOn_psi : ∀ (r : ℕ) (k : Fin (2 ^ r)),
    ContDiffOn ℝ m (fun x : ℝ ↦ if hx : x ∈ Set.Icc (0 : ℝ) 1 then psi r k ⟨x, hx⟩ else 0)
      (Set.Icc (0 : ℝ) 1)
  /-- Orthonormal Hilbert basis of $L^2([0, 1])$ indexed by `(r : ℕ) × Fin (2 ^ r)`. -/
  hilbertBasis : HilbertBasis (Σ r : ℕ, Fin (2 ^ r)) ℝ (Lp ℝ 2 unitIccComapMeasure)
  /-- Compatibility identifying `hilbertBasis ⟨r, k⟩` with `(psi r k).toLp 2 unitIccComapMeasure ℝ`.
  -/
  hilbertBasis_apply : ∀ p : Σ r : ℕ, Fin (2 ^ r),
    hilbertBasis p = (psi p.1 p.2).toLp 2 unitIccComapMeasure ℝ
  /-- Lower $L^\infty([0, 1])$ dyadic scaling bound $c\,2^{r/2} \le \|\psi_{r, k}\|_\infty$. -/
  norm_lower : ∀ (r : ℕ) (k : Fin (2 ^ r)),
    lowerConst * (2 : ℝ) ^ ((r : ℝ) / 2) ≤ ‖psi r k‖
  /-- Upper $L^\infty([0, 1])$ dyadic scaling bound $\|\psi_{r, k}\|_\infty \le C\,2^{r/2}$. -/
  norm_upper : ∀ (r : ℕ) (k : Fin (2 ^ r)),
    ‖psi r k‖ ≤ upperConst * (2 : ℝ) ^ ((r : ℝ) / 2)
  /-- Pointwise support overlap bound $|\{k : \psi_{r, k}(x) \neq 0\}| \le N$. -/
  ncard_support_le : ∀ (r : ℕ) (x : Set.Icc (0 : ℝ) 1),
    {k : Fin (2 ^ r) | psi r k x ≠ 0}.ncard ≤ overlapBound

namespace DyadicWaveletBasis

attribute [simp, grind =] hilbertBasis_apply

variable {m : ℕ} (B : DyadicWaveletBasis m)

/-- Strict positivity of `B.upperConst`. -/
theorem upperConst_pos : 0 < B.upperConst :=
  B.lowerConst_pos.trans_le B.lowerConst_le_upperConst

/-- The $L^2$ images of `B.psi` form an orthonormal family in `Lp ℝ 2 unitIccComapMeasure`. -/
theorem orthonormal_psi :
    Orthonormal ℝ
      (fun p : Σ r : ℕ, Fin (2 ^ r) ↦ (B.psi p.1 p.2).toLp 2 unitIccComapMeasure ℝ) := by
  simpa only [← B.hilbertBasis_apply] using B.hilbertBasis.orthonormal

/-- Every basis function `B.psi r k` has unit $L^2([0, 1])$ norm. -/
@[simp]
theorem norm_psi_toLp (r : ℕ) (k : Fin (2 ^ r)) :
    ‖(B.psi r k).toLp 2 unitIccComapMeasure ℝ‖ = 1 :=
  B.orthonormal_psi.1 ⟨r, k⟩

/-- Unit $L^2([0, 1])$ normalization `∫ x, (B.psi r k x) ^ 2 = 1`. -/
@[simp]
theorem integral_psi_sq (r : ℕ) (k : Fin (2 ^ r)) :
    ∫ x : Set.Icc (0 : ℝ) 1, (B.psi r k x) ^ 2 ∂unitIccComapMeasure = 1 := by
  rw [← norm_toLp_unitIccComapMeasure_sq, B.norm_psi_toLp, one_pow]

/-- Exact $L^2([0, 1])$ Kronecker-delta integral of `B.psi r₁ k₁ * B.psi r₂ k₂`. -/
theorem integral_psi_mul_psi (r₁ : ℕ) (k₁ : Fin (2 ^ r₁)) (r₂ : ℕ) (k₂ : Fin (2 ^ r₂)) :
    ∫ x : Set.Icc (0 : ℝ) 1, B.psi r₁ k₁ x * B.psi r₂ k₂ x ∂unitIccComapMeasure =
      if (⟨r₁, k₁⟩ : Σ r : ℕ, Fin (2 ^ r)) = ⟨r₂, k₂⟩ then 1 else 0 := by
  rw [← inner_toLp_unitIccComapMeasure, ← B.hilbertBasis_apply ⟨r₁, k₁⟩,
    ← B.hilbertBasis_apply ⟨r₂, k₂⟩]
  split_ifs with h
  · rw [h, real_inner_self_eq_norm_sq, B.hilbertBasis.orthonormal.1, one_pow]
  · exact B.hilbertBasis.orthonormal.inner_eq_zero h

/-- Pointwise absolute-value bound `|B.psi r k x| ≤ B.upperConst * 2 ^ (r / 2)`. -/
theorem abs_psi_apply_le (r : ℕ) (k : Fin (2 ^ r)) (x : Set.Icc (0 : ℝ) 1) :
    |B.psi r k x| ≤ B.upperConst * (2 : ℝ) ^ ((r : ℝ) / 2) :=
  ((B.psi r k).norm_coe_le_norm x).trans (B.norm_upper r k)

/-- Pointwise square bound `(B.psi r k x) ^ 2 ≤ B.upperConst ^ 2 * 2 ^ r`. -/
theorem psi_apply_sq_le (r : ℕ) (k : Fin (2 ^ r)) (x : Set.Icc (0 : ℝ) 1) :
    (B.psi r k x) ^ 2 ≤ B.upperConst ^ 2 * (2 : ℝ) ^ r := by
  have hpow : ((2 : ℝ) ^ ((r : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ r := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((r : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two,
      Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  calc (B.psi r k x) ^ 2
      = |B.psi r k x| ^ 2 := (sq_abs _).symm
    _ ≤ (B.upperConst * (2 : ℝ) ^ ((r : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (B.abs_psi_apply_le r k x) 2
    _ = B.upperConst ^ 2 * (2 : ℝ) ^ r := by rw [mul_pow, hpow]

/-- Equivalence between `Finset.card` and `Set.ncard` for the active support of `B.psi r` at `x`.
-/
@[simp]
theorem card_filter_support_eq_ncard (r : ℕ) (x : Set.Icc (0 : ℝ) 1)
    [DecidablePred fun k : Fin (2 ^ r) ↦ B.psi r k x ≠ 0] :
    (Finset.univ.filter fun k : Fin (2 ^ r) ↦ B.psi r k x ≠ 0).card =
      {k : Fin (2 ^ r) | B.psi r k x ≠ 0}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext k; simp

/-- `Finset.filter` form of `B.ncard_support_le`. -/
theorem card_filter_support_le (r : ℕ) (x : Set.Icc (0 : ℝ) 1)
    [DecidablePred fun k : Fin (2 ^ r) ↦ B.psi r k x ≠ 0] :
    (Finset.univ.filter fun k : Fin (2 ^ r) ↦ B.psi r k x ≠ 0).card ≤ B.overlapBound := by
  rw [B.card_filter_support_eq_ncard]
  exact B.ncard_support_le r x

end DyadicWaveletBasis

/-! ### 3. Hilbert's-hotel MRA-to-dyadic bijection and basis conversion -/

private theorem two_pow_add_lt_two_pow {r J₀ : ℕ} (hr : r < J₀) (k : Fin (2 ^ r)) :
    2 ^ r + k.1 < 2 ^ J₀ := by
  have h1 : 2 ^ r + k.1 < 2 ^ (r + 1) := by rw [pow_succ]; omega
  exact h1.trans_le (Nat.pow_le_pow_right (by omega) hr)

private theorem sigma_fin_two_pow_ext {r₁ r₂ : ℕ} {k₁ : Fin (2 ^ r₁)} {k₂ : Fin (2 ^ r₂)}
    (hr : r₁ = r₂) (hk : k₁.1 = k₂.1) :
    (⟨r₁, k₁⟩ : Σ r : ℕ, Fin (2 ^ r)) = ⟨r₂, k₂⟩ := by
  subst hr
  exact congrArg (Sigma.mk r₁) (Fin.ext hk)

private theorem detail_sigma_ext {J₀ j₁ j₂ : ℕ} {hj₁ : J₀ ≤ j₁} {hj₂ : J₀ ≤ j₂}
    {l₁ : Fin (2 ^ j₁)} {l₂ : Fin (2 ^ j₂)} (hj : j₁ = j₂) (hl : l₁.1 = l₂.1) :
    (⟨⟨j₁, hj₁⟩, l₁⟩ : Σ j : {j : ℕ // J₀ ≤ j}, Fin (2 ^ j.1)) = ⟨⟨j₂, hj₂⟩, l₂⟩ := by
  subst hj
  exact congrArg (Sigma.mk (⟨j₁, hj₁⟩ : {j : ℕ // J₀ ≤ j})) (Fin.ext hl)

private def hilbertBasisReindex {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : HilbertBasis ι ℝ E) (e : κ ≃ ι) : HilbertBasis κ ℝ E :=
  HilbertBasis.mk (b.orthonormal.comp _ e.injective) (by
    have hrange : Set.range (b ∘ e) = Set.range b := e.surjective.range_comp b
    rw [hrange, b.dense_span])

private theorem hilbertBasisReindex_apply {ι κ E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (b : HilbertBasis ι ℝ E) (e : κ ≃ ι) (k : κ) :
    hilbertBasisReindex b e k = b (e k) := by
  rw [hilbertBasisReindex, HilbertBasis.coe_mk, Function.comp_apply]

private def mraDyadicToFun (J₀ : ℕ) (p : Σ r : ℕ, Fin (2 ^ r)) :
    Fin (2 ^ J₀) ⊕ (Σ j : {j : ℕ // J₀ ≤ j}, Fin (2 ^ j.1)) :=
  if hr : p.1 < J₀ then
    Sum.inl ⟨2 ^ p.1 + p.2.1, two_pow_add_lt_two_pow hr p.2⟩
  else if hr_eq : p.1 = J₀ then
    if _ : p.2.1 = 0 then
      Sum.inl ⟨0, Nat.two_pow_pos J₀⟩
    else
      Sum.inr ⟨⟨J₀, le_rfl⟩, ⟨p.2.1 - 1, by dsimp only; have h2 := p.2.2; subst hr_eq; omega⟩⟩
  else
    if _ : p.2.1 = 0 then
      Sum.inr ⟨⟨p.1 - 1, by omega⟩, ⟨2 ^ (p.1 - 1) - 1, by
        dsimp only; have := Nat.two_pow_pos (p.1 - 1); omega⟩⟩
    else
      Sum.inr ⟨⟨p.1, by omega⟩, ⟨p.2.1 - 1, by dsimp only; have := p.2.2; omega⟩⟩

private def mraDyadicInvFun (J₀ : ℕ) :
    Fin (2 ^ J₀) ⊕ (Σ j : {j : ℕ // J₀ ≤ j}, Fin (2 ^ j.1)) → Σ r : ℕ, Fin (2 ^ r)
  | Sum.inl m =>
    if hm : m.1 = 0 then
      ⟨J₀, ⟨0, Nat.two_pow_pos J₀⟩⟩
    else
      let r := Nat.log 2 m.1
      have hlt : m.1 < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two m.1
      ⟨r, ⟨m.1 - 2 ^ r, by rw [pow_succ] at hlt; omega⟩⟩
  | Sum.inr ⟨⟨j, _⟩, l⟩ =>
    if hl : l.1 + 1 < 2 ^ j then
      ⟨j, ⟨l.1 + 1, hl⟩⟩
    else
      ⟨j + 1, ⟨0, Nat.two_pow_pos (j + 1)⟩⟩

/-- Explicit Hilbert's-hotel equivalence between dyadic block indices `(r : ℕ) × Fin (2 ^ r)` and
multiresolution indices `Fin (2 ^ J₀) ⊕ (Σ j : {j // J₀ ≤ j}, Fin (2 ^ j.1))` for any coarse scale
`J₀ : ℕ`. -/
def mraDyadicEquiv (J₀ : ℕ) :
    (Σ r : ℕ, Fin (2 ^ r)) ≃ Fin (2 ^ J₀) ⊕ (Σ j : {j : ℕ // J₀ ≤ j}, Fin (2 ^ j.1)) where
  toFun := mraDyadicToFun J₀
  invFun := mraDyadicInvFun J₀
  left_inv := by
    rintro ⟨r, k⟩
    dsimp only [mraDyadicToFun]
    by_cases hr : r < J₀
    · simp only [hr, ↓reduceDIte, mraDyadicInvFun]
      have hne : 2 ^ r + k.1 ≠ 0 := by have := Nat.two_pow_pos r; omega
      have hlog : Nat.log 2 (2 ^ r + k.1) = r := by
        rw [Nat.log_eq_iff (Or.inr ⟨by omega, hne⟩)]
        exact ⟨by omega, by rw [pow_succ]; omega⟩
      simp only [hne, ↓reduceDIte]
      refine sigma_fin_two_pow_ext hlog ?_
      dsimp only
      have hpow_eq : 2 ^ Nat.log 2 (2 ^ r + k.1) = 2 ^ r := congrArg (2 ^ ·) hlog
      omega
    · by_cases hr_eq : r = J₀
      · subst hr_eq
        by_cases hk : k.1 = 0
        · simp only [lt_irrefl, ↓reduceDIte, hk, mraDyadicInvFun]
          exact sigma_fin_two_pow_ext rfl hk.symm
        · have hl : k.1 - 1 + 1 < 2 ^ r := by have := k.2; omega
          simp only [lt_irrefl, ↓reduceDIte, hk, mraDyadicInvFun, hl]
          exact sigma_fin_two_pow_ext rfl (by dsimp only; omega)
      · by_cases hk : k.1 = 0
        · have hpos : 0 < 2 ^ (r - 1) := Nat.two_pow_pos (r - 1)
          have hnot : ¬ (2 ^ (r - 1) - 1 + 1 < 2 ^ (r - 1)) := by omega
          simp only [hr, hr_eq, ↓reduceDIte, hk, mraDyadicInvFun, hnot]
          exact sigma_fin_two_pow_ext (by omega) hk.symm
        · have hl : k.1 - 1 + 1 < 2 ^ r := by have := k.2; omega
          simp only [hr, hr_eq, ↓reduceDIte, hk, mraDyadicInvFun, hl]
          exact sigma_fin_two_pow_ext rfl (by dsimp only; omega)
  right_inv := by
    rintro (m | ⟨⟨j, hj⟩, l⟩)
    · by_cases hm : m.1 = 0
      · have hinv : mraDyadicInvFun J₀ (Sum.inl m) = ⟨J₀, ⟨0, Nat.two_pow_pos J₀⟩⟩ := by
          simp [mraDyadicInvFun, hm]
        rw [hinv]
        simp only [mraDyadicToFun, lt_irrefl, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext hm.symm)
      · have hle : 2 ^ Nat.log 2 m.1 ≤ m.1 := Nat.pow_log_le_self 2 hm
        have hr_lt : Nat.log 2 m.1 < J₀ := by
          by_contra hge
          have hpow : 2 ^ J₀ ≤ 2 ^ Nat.log 2 m.1 := Nat.pow_le_pow_right (by omega) (by omega)
          exact absurd (hpow.trans hle) (not_le.2 m.2)
        have hinv : mraDyadicInvFun J₀ (Sum.inl m) =
            ⟨Nat.log 2 m.1, ⟨m.1 - 2 ^ Nat.log 2 m.1, by
              have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two m.1
              rw [pow_succ] at hlt; omega⟩⟩ := by simp [mraDyadicInvFun, hm]
        rw [hinv]
        simp only [mraDyadicToFun, hr_lt, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
    · by_cases hl : l.1 + 1 < 2 ^ j
      · have hinv : mraDyadicInvFun J₀ (Sum.inr ⟨⟨j, hj⟩, l⟩) = ⟨j, ⟨l.1 + 1, hl⟩⟩ := by
          simp [mraDyadicInvFun, hl]
        rw [hinv]
        have hnot_lt : ¬ j < J₀ := by omega
        have hne : l.1 + 1 ≠ 0 := by omega
        by_cases hj_eq : j = J₀
        · subst hj_eq
          simp only [mraDyadicToFun, lt_irrefl, ↓reduceDIte, hne]
          exact congrArg Sum.inr (detail_sigma_ext rfl (by dsimp only; omega))
        · simp only [mraDyadicToFun, hnot_lt, hj_eq, ↓reduceDIte, hne]
          exact congrArg Sum.inr (detail_sigma_ext rfl (by dsimp only; omega))
      · have hinv : mraDyadicInvFun J₀ (Sum.inr ⟨⟨j, hj⟩, l⟩) =
            ⟨j + 1, ⟨0, Nat.two_pow_pos (j + 1)⟩⟩ := by simp [mraDyadicInvFun, hl]
        rw [hinv]
        have hnot_lt : ¬ j + 1 < J₀ := by omega
        have hne_eq : j + 1 ≠ J₀ := by omega
        simp only [mraDyadicToFun, hnot_lt, hne_eq, ↓reduceDIte]
        exact congrArg Sum.inr (detail_sigma_ext (by omega) (by
          dsimp only; rw [Nat.add_sub_cancel]; have h2 : l.1 < 2 ^ j := l.2; omega))

namespace BoundaryWaveletMRA

/-- Convert a `BoundaryWaveletMRA m` on `[0, 1]` into a `DyadicWaveletBasis m` via the
Hilbert's-hotel carry equivalence `mraDyadicEquiv`. -/
def toDyadicWaveletBasis {m : ℕ} (W : BoundaryWaveletMRA m) : DyadicWaveletBasis m :=
  let J₀ := W.coarseScale
  let f : (Σ r : ℕ, Fin (2 ^ r)) → C(Set.Icc (0 : ℝ) 1, ℝ) := fun p ↦
    match mraDyadicEquiv J₀ p with
    | Sum.inl m_idx => W.scaling m_idx
    | Sum.inr ⟨j_idx, l_idx⟩ => W.wavelet j_idx.1 j_idx.2 l_idx
  let c' : ℝ := min ((2 : ℝ) ^ (-((J₀ : ℝ) / 2))) (W.lowerConst * (2 : ℝ) ^ (-(1 / 2 : ℝ)))
  let M_scal : ℝ :=
    Finset.univ.sup' ⟨⟨0, Nat.two_pow_pos J₀⟩, Finset.mem_univ _⟩ fun m_idx ↦ ‖W.scaling m_idx‖
  let C' : ℝ := max M_scal W.upperConst
  have hc'_pos : 0 < c' :=
    lt_min (Real.rpow_pos_of_pos two_pos _)
      (mul_pos W.lowerConst_pos (Real.rpow_pos_of_pos two_pos _))
  have hc'_le_one : c' ≤ 1 :=
    (min_le_left _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (by linarith [Nat.cast_nonneg (α := ℝ) J₀]))
  have hM0 : 1 ≤ M_scal :=
    (W.one_le_norm_scaling ⟨0, Nat.two_pow_pos J₀⟩).trans
      (Finset.le_sup' (fun m_idx ↦ ‖W.scaling m_idx‖) (Finset.mem_univ _))
  have hc'_le_C' : c' ≤ C' := hc'_le_one.trans (hM0.trans (le_max_left _ _))
  have hc'_le_c : c' ≤ W.lowerConst :=
    (min_le_right _ _).trans (mul_le_of_le_one_right W.lowerConst_pos.le
      (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)))
  have hscal_lo (r : ℕ) (hr : r ≤ J₀) (m_idx : Fin (2 ^ J₀)) :
      c' * (2 : ℝ) ^ ((r : ℝ) / 2) ≤ ‖W.scaling m_idx‖ := by
    have hpow_le : (2 : ℝ) ^ ((r : ℝ) / 2) ≤ (2 : ℝ) ^ ((J₀ : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (div_le_div_of_nonneg_right (Nat.cast_le.2 hr) zero_le_two)
    calc c' * (2 : ℝ) ^ ((r : ℝ) / 2)
        ≤ (2 : ℝ) ^ (-((J₀ : ℝ) / 2)) * (2 : ℝ) ^ ((J₀ : ℝ) / 2) :=
          mul_le_mul (min_le_left _ _) hpow_le (by positivity) (by positivity)
      _ = 1 := by rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
      _ ≤ ‖W.scaling m_idx‖ := W.one_le_norm_scaling m_idx
  have hscal_hi (r : ℕ) (m_idx : Fin (2 ^ J₀)) :
      ‖W.scaling m_idx‖ ≤ C' * (2 : ℝ) ^ ((r : ℝ) / 2) :=
    ((Finset.le_sup' (fun i ↦ ‖W.scaling i‖) (Finset.mem_univ m_idx)).trans (le_max_left _ _)).trans
      (le_mul_of_one_le_right (hc'_pos.le.trans hc'_le_C')
        (Real.one_le_rpow one_le_two (by positivity)))
  { psi := fun r k ↦ f ⟨r, k⟩
    lowerConst := c'
    upperConst := C'
    lowerConst_pos := hc'_pos
    lowerConst_le_upperConst := hc'_le_C'
    overlapBound := max (2 ^ J₀) (W.overlapBound + 1)
    one_le_overlapBound := Nat.one_le_two_pow.trans (le_max_left _ _)
    contDiffOn_psi := fun r k ↦ by
      dsimp only [f]
      cases mraDyadicEquiv J₀ ⟨r, k⟩ with
      | inl m_idx => exact W.contDiffOn_scaling m_idx
      | inr jl => exact W.contDiffOn_wavelet jl.1.1 jl.1.2 jl.2
    hilbertBasis := hilbertBasisReindex W.hilbertBasis (mraDyadicEquiv J₀)
    hilbertBasis_apply := fun p ↦ by
      rw [hilbertBasisReindex_apply]; dsimp only [f]
      cases mraDyadicEquiv J₀ p with
      | inl m_idx => exact W.hilbertBasis_inl m_idx
      | inr jl => exact W.hilbertBasis_inr jl.1 jl.2
    norm_lower := fun r k ↦ by
      dsimp only [f, mraDyadicEquiv, Equiv.coe_fn_mk, mraDyadicToFun]
      by_cases hr : r < J₀
      · simp only [hr, ↓reduceDIte]; exact hscal_lo r hr.le _
      · by_cases hr_eq : r = J₀
        · by_cases hk : k.1 = 0 <;> simp only [hr_eq, lt_irrefl, ↓reduceDIte, hk]
          · exact hscal_lo J₀ le_rfl _
          · exact (mul_le_mul_of_nonneg_right hc'_le_c (by positivity)).trans
              (W.norm_lower J₀ le_rfl _)
        · by_cases hk : k.1 = 0 <;> simp only [hr, hr_eq, ↓reduceDIte, hk]
          · have hexp : (((r - 1 : ℕ) : ℝ) / 2) = -(1 / 2 : ℝ) + (r : ℝ) / 2 := by
              rw [Nat.cast_sub (by omega)]; ring
            calc c' * (2 : ℝ) ^ ((r : ℝ) / 2)
                ≤ (W.lowerConst * (2 : ℝ) ^ (-(1 / 2 : ℝ))) * (2 : ℝ) ^ ((r : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
              _ = W.lowerConst * (2 : ℝ) ^ (((r - 1 : ℕ) : ℝ) / 2) := by
                  rw [mul_assoc, ← Real.rpow_add two_pos, ← hexp]
              _ ≤ ‖W.wavelet (r - 1) _ _‖ := W.norm_lower (r - 1) _ _
          · exact (mul_le_mul_of_nonneg_right hc'_le_c (by positivity)).trans (W.norm_lower r _ _)
    norm_upper := fun r k ↦ by
      dsimp only [f, mraDyadicEquiv, Equiv.coe_fn_mk, mraDyadicToFun]
      by_cases hr : r < J₀
      · simp only [hr, ↓reduceDIte]; exact hscal_hi r _
      · by_cases hr_eq : r = J₀
        · by_cases hk : k.1 = 0 <;> simp only [hr_eq, lt_irrefl, ↓reduceDIte, hk]
          · exact hscal_hi J₀ _
          · exact (W.norm_upper J₀ le_rfl _).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        · by_cases hk : k.1 = 0 <;> simp only [hr, hr_eq, ↓reduceDIte, hk]
          · have hpow_le : (2 : ℝ) ^ (((r - 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ ((r : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two
                (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le r 1) zero_le_two)
            exact (W.norm_upper (r - 1) _ _).trans
              (mul_le_mul (le_max_right _ _) hpow_le (by positivity) (hc'_pos.le.trans hc'_le_C'))
          · exact (W.norm_upper r _ _).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    ncard_support_le := fun r x ↦ by
      by_cases hr_le : r ≤ J₀
      · calc {k : Fin (2 ^ r) | f ⟨r, k⟩ x ≠ 0}.ncard
            ≤ (Set.univ : Set (Fin (2 ^ r))).ncard := Set.ncard_le_ncard (Set.subset_univ _)
          _ = 2 ^ r := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
          _ ≤ 2 ^ J₀ := Nat.pow_le_pow_right (by omega) hr_le
          _ ≤ max (2 ^ J₀) (W.overlapBound + 1) := le_max_left _ _
      · have hr_not_lt : ¬ r < J₀ := by omega
        have hr_ne : r ≠ J₀ := by omega
        have hj : J₀ ≤ r := by omega
        let k₀ : Fin (2 ^ r) := ⟨0, Nat.two_pow_pos r⟩
        let S_pos : Set (Fin (2 ^ r)) := {k : Fin (2 ^ r) | k.1 ≠ 0 ∧ f ⟨r, k⟩ x ≠ 0}
        have hsub : {k : Fin (2 ^ r) | f ⟨r, k⟩ x ≠ 0} ⊆ insert k₀ S_pos := fun k hk ↦ by
          by_cases hk0 : k.1 = 0
          · exact Or.inl (Fin.ext hk0)
          · exact Or.inr ⟨hk0, hk⟩
        let sh : Fin (2 ^ r) → Fin (2 ^ r) := fun k ↦ ⟨k.1 - 1, by have := k.2; omega⟩
        have hinj : Set.InjOn sh S_pos := fun k₁ hk₁ k₂ hk₂ heq ↦ by
          have hval : k₁.1 - 1 = k₂.1 - 1 := congrArg Fin.val heq
          exact Fin.ext (by have := hk₁.1; have := hk₂.1; omega)
        have himg : sh '' S_pos ⊆ {l : Fin (2 ^ r) | W.wavelet r hj l x ≠ 0} := by
          rintro _ ⟨k, ⟨hk0, hfk⟩, rfl⟩
          simpa only [Set.mem_ofPred_eq, f, mraDyadicEquiv, Equiv.coe_fn_mk, mraDyadicToFun,
            hr_not_lt, hr_ne, ↓reduceDIte, hk0] using hfk
        calc {k : Fin (2 ^ r) | f ⟨r, k⟩ x ≠ 0}.ncard
            ≤ (insert k₀ S_pos).ncard := Set.ncard_le_ncard hsub
          _ ≤ S_pos.ncard + 1 := Set.ncard_insert_le k₀ S_pos
          _ = (sh '' S_pos).ncard + 1 := by rw [hinj.ncard_image]
          _ ≤ {l : Fin (2 ^ r) | W.wavelet r hj l x ≠ 0}.ncard + 1 :=
              Nat.add_le_add_right (Set.ncard_le_ncard himg) 1
          _ ≤ W.overlapBound + 1 := Nat.add_le_add_right (W.ncard_support_le r hj x) 1
          _ ≤ max (2 ^ J₀) (W.overlapBound + 1) := le_max_right _ _ }

@[simp]
theorem overlapBound_toDyadicWaveletBasis {m : ℕ} (W : BoundaryWaveletMRA m) :
    W.toDyadicWaveletBasis.overlapBound = max (2 ^ W.coarseScale) (W.overlapBound + 1) := by rfl

end BoundaryWaveletMRA

/-! ### 4. Pointwise local Weyl bound and truncated wavelet covariance kernel -/

namespace DyadicWaveletBasis

variable {m : ℕ} (B : DyadicWaveletBasis m)

/-- **Pointwise local Weyl bound**: at every scale `r : ℕ` and point `x ∈ [0, 1]`, the sum of
squares over all `2 ^ r` wavelets at scale `r` satisfies
`∑ k : Fin (2 ^ r), (B.psi r k x) ^ 2 ≤ B.overlapBound * B.upperConst ^ 2 * 2 ^ r`. -/
theorem sum_sq_apply_le (r : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    ∑ k : Fin (2 ^ r), (B.psi r k x) ^ 2 ≤
      B.overlapBound * B.upperConst ^ 2 * (2 : ℝ) ^ r := by
  classical
  let S := Finset.univ.filter fun k : Fin (2 ^ r) ↦ B.psi r k x ≠ 0
  have hsum_eq : ∑ k : Fin (2 ^ r), (B.psi r k x) ^ 2 = ∑ k ∈ S, (B.psi r k x) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk_not ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk_not
    rw [hk_not, zero_pow two_ne_zero]
  rw [hsum_eq]
  calc ∑ k ∈ S, (B.psi r k x) ^ 2
      ≤ ∑ _ ∈ S, (B.upperConst ^ 2 * (2 : ℝ) ^ r) :=
        Finset.sum_le_sum fun k _ ↦ B.psi_apply_sq_le r k x
    _ = (S.card : ℝ) * (B.upperConst ^ 2 * (2 : ℝ) ^ r) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (B.overlapBound : ℝ) * (B.upperConst ^ 2 * (2 : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (B.card_filter_support_le r x)) (by positivity)
    _ = B.overlapBound * B.upperConst ^ 2 * (2 : ℝ) ^ r := by ring

/-- Off-diagonal local Weyl bound: for all `x, y ∈ [0, 1]` and `r : ℕ`,
`∑ k : Fin (2 ^ r), |B.psi r k x * B.psi r k y| ≤ B.overlapBound * B.upperConst ^ 2 * 2 ^ r`. -/
theorem sum_abs_mul_apply_le (r : ℕ) (x y : Set.Icc (0 : ℝ) 1) :
    ∑ k : Fin (2 ^ r), |B.psi r k x * B.psi r k y| ≤
      B.overlapBound * B.upperConst ^ 2 * (2 : ℝ) ^ r := by
  have hcs :
      (∑ k : Fin (2 ^ r), |B.psi r k x| * |B.psi r k y|) ^ 2 ≤
        (∑ k : Fin (2 ^ r), |B.psi r k x| ^ 2) * (∑ k : Fin (2 ^ r), |B.psi r k y| ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ |B.psi r k x|) (fun k ↦ |B.psi r k y|)
  simp_rw [sq_abs] at hcs
  have hM_nn : (0 : ℝ) ≤ B.overlapBound * B.upperConst ^ 2 * (2 : ℝ) ^ r := by positivity
  have hsq :
      (∑ k : Fin (2 ^ r), |B.psi r k x * B.psi r k y|) ^ 2 ≤
        (B.overlapBound * B.upperConst ^ 2 * (2 : ℝ) ^ r) ^ 2 := by
    simp_rw [abs_mul]
    exact hcs.trans (by
      rw [sq]
      exact mul_le_mul (B.sum_sq_apply_le r x) (B.sum_sq_apply_le r y)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hM_nn)
  have hsum_nn : 0 ≤ ∑ k : Fin (2 ^ r), |B.psi r k x * B.psi r k y| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith [hsum_nn]

/-- Rank-one continuous kernel `(x, y) ↦ B.psi r k x * B.psi r k y` on `[0, 1] × [0, 1]`. -/
def rankOneKernel (r : ℕ) (k : Fin (2 ^ r)) :
    C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun p ↦ B.psi r k p.1 * B.psi r k p.2,
    ((B.psi r k).continuous.comp continuous_fst).mul ((B.psi r k).continuous.comp continuous_snd)⟩

@[simp, grind =]
theorem rankOneKernel_apply (r : ℕ) (k : Fin (2 ^ r))
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    B.rankOneKernel r k p = B.psi r k p.1 * B.psi r k p.2 := by rfl

/-- Truncated wavelet covariance kernel
`K_R(x, y) = ∑ r ∈ Finset.range (R + 1), ∑ k : Fin (2 ^ r), μ_eig r * B.psi r k x * B.psi r k y`
as an element of `C([0, 1] × [0, 1], ℝ)`. -/
def truncatedKernel (μ_eig : ℕ → ℝ) (R : ℕ) :
    C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
  ∑ r ∈ Finset.range (R + 1), ∑ k : Fin (2 ^ r), μ_eig r • B.rankOneKernel r k

/-- Definitional unfolding of `DyadicWaveletBasis.truncatedKernel`. -/
theorem truncatedKernel_def (μ_eig : ℕ → ℝ) (R : ℕ) :
    B.truncatedKernel μ_eig R =
      ∑ r ∈ Finset.range (R + 1), ∑ k : Fin (2 ^ r), μ_eig r • B.rankOneKernel r k := by rfl

@[simp, grind =]
theorem truncatedKernel_apply (μ_eig : ℕ → ℝ) (R : ℕ)
    (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    B.truncatedKernel μ_eig R p =
      ∑ r ∈ Finset.range (R + 1), ∑ k : Fin (2 ^ r),
        μ_eig r * B.psi r k p.1 * B.psi r k p.2 := by
  simp only [truncatedKernel, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, rankOneKernel_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- Symmetry `K_R(x, y) = K_R(y, x)` of `truncatedKernel`. -/
theorem truncatedKernel_symm (μ_eig : ℕ → ℝ) (R : ℕ) (x y : Set.Icc (0 : ℝ) 1) :
    B.truncatedKernel μ_eig R (x, y) = B.truncatedKernel μ_eig R (y, x) := by
  simp only [truncatedKernel_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem abs_sum_mul_psi_le (μ_eig : ℕ → ℝ) (S : Finset ℕ) (x y : Set.Icc (0 : ℝ) 1) :
    |∑ r ∈ S, ∑ k : Fin (2 ^ r), μ_eig r * B.psi r k x * B.psi r k y| ≤
      B.overlapBound * B.upperConst ^ 2 * ∑ r ∈ S, (2 : ℝ) ^ r * |μ_eig r| := by
  calc |∑ r ∈ S, ∑ k : Fin (2 ^ r), μ_eig r * B.psi r k x * B.psi r k y|
      ≤ ∑ r ∈ S, |μ_eig r| * (B.overlapBound * B.upperConst ^ 2 * (2 : ℝ) ^ r) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        have hrew : (∑ k : Fin (2 ^ r), μ_eig r * B.psi r k x * B.psi r k y) =
            μ_eig r * ∑ k : Fin (2 ^ r), B.psi r k x * B.psi r k y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
        rw [hrew, abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (B.sum_abs_mul_apply_le r x y)) (abs_nonneg _)
    _ = B.overlapBound * B.upperConst ^ 2 * ∑ r ∈ S, (2 : ℝ) ^ r * |μ_eig r| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise bound on `truncatedKernel` from the local Weyl inequality. -/
theorem abs_truncatedKernel_apply_le (μ_eig : ℕ → ℝ) (R : ℕ) (x y : Set.Icc (0 : ℝ) 1) :
    |B.truncatedKernel μ_eig R (x, y)| ≤
      B.overlapBound * B.upperConst ^ 2 *
        ∑ r ∈ Finset.range (R + 1), (2 : ℝ) ^ r * |μ_eig r| := by
  rw [truncatedKernel_apply]; exact B.abs_sum_mul_psi_le μ_eig _ x y

/-- Uniform Cauchy-tail increment bound between `truncatedKernel μ_eig R₂` and
`truncatedKernel μ_eig R₁` for `R₁ ≤ R₂`. -/
theorem abs_truncatedKernel_sub_le (μ_eig : ℕ → ℝ) {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂)
    (x y : Set.Icc (0 : ℝ) 1) :
    |B.truncatedKernel μ_eig R₂ (x, y) - B.truncatedKernel μ_eig R₁ (x, y)| ≤
      B.overlapBound * B.upperConst ^ 2 *
        ∑ r ∈ Finset.Ico (R₁ + 1) (R₂ + 1), (2 : ℝ) ^ r * |μ_eig r| := by
  rw [truncatedKernel_apply, truncatedKernel_apply,
    ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hR 1), add_sub_cancel_left]
  exact B.abs_sum_mul_psi_le μ_eig _ x y

/-- Exact diagonal integral `∫ x, K_R(x, x) = ∑ r ∈ Finset.range (R + 1), 2 ^ r * μ_eig r`. -/
theorem integral_truncatedKernel_diag (μ_eig : ℕ → ℝ) (R : ℕ) :
    ∫ x : Set.Icc (0 : ℝ) 1, B.truncatedKernel μ_eig R (x, x) ∂unitIccComapMeasure =
      ∑ r ∈ Finset.range (R + 1), (2 : ℝ) ^ r * μ_eig r := by
  have hdiag (x : Set.Icc (0 : ℝ) 1) :
      B.truncatedKernel μ_eig R (x, x) =
        ∑ r ∈ Finset.range (R + 1), ∑ k : Fin (2 ^ r), μ_eig r * (B.psi r k x) ^ 2 := by
    rw [truncatedKernel_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hdiag]
  have hint_term (r : ℕ) (k : Fin (2 ^ r)) :
      Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ μ_eig r * (B.psi r k x) ^ 2) unitIccComapMeasure :=
    continuousMap_integrable_unitIcc ⟨_, ((B.psi r k).continuous.pow 2).const_mul _⟩
  rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun k _ ↦ hint_term r k]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint_term r k]
  have hsum :
      (∑ k : Fin (2 ^ r), ∫ x : Set.Icc (0 : ℝ) 1, μ_eig r * (B.psi r k x) ^ 2
        ∂unitIccComapMeasure) =
        ∑ _ : Fin (2 ^ r), μ_eig r :=
    Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, B.integral_psi_sq r k, mul_one]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]

private theorem hilbertSchmidtIntegralCLM_rankOneKernel (r : ℕ) (k : Fin (2 ^ r))
    (u : Lp ℝ 2 unitIccComapMeasure) :
    hilbertSchmidtIntegralCLM
        ((B.rankOneKernel r k).toLp 2 (unitIccComapMeasure.prod unitIccComapMeasure) ℝ) u =
      ⟪(B.psi r k).toLp 2 unitIccComapMeasure ℝ, u⟫_ℝ •
        (B.psi r k).toLp 2 unitIccComapMeasure ℝ := by
  have hinner : ⟪(B.psi r k).toLp 2 unitIccComapMeasure ℝ, u⟫_ℝ =
      ∫ y : Set.Icc (0 : ℝ) 1, B.psi r k y * u y ∂unitIccComapMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(B.psi r k).coeFn_toLp (p := 2) (μ := unitIccComapMeasure) (𝕜 := ℝ)]
      with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
  refine hilbertSchmidtIntegralCLM_eq_iff.2 ?_
  filter_upwards [Measure.ae_ae_of_ae_prod
      ((B.rankOneKernel r k).coeFn_toLp (p := 2)
        (μ := unitIccComapMeasure.prod unitIccComapMeasure) (𝕜 := ℝ)),
    Lp.coeFn_smul (⟪(B.psi r k).toLp 2 unitIccComapMeasure ℝ, u⟫_ℝ)
      ((B.psi r k).toLp 2 unitIccComapMeasure ℝ),
    (B.psi r k).coeFn_toLp (p := 2) (μ := unitIccComapMeasure) (𝕜 := ℝ)] with x hx hsmul hψ
  have hint :
      (∫ y, ((B.rankOneKernel r k).toLp 2 (unitIccComapMeasure.prod unitIccComapMeasure) ℝ) (x, y) *
        u y ∂unitIccComapMeasure) =
        ∫ y, B.psi r k x * (B.psi r k y * u y) ∂unitIccComapMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hx] with y hy
    rw [hy, rankOneKernel_apply]; ring
  rw [hint, integral_const_mul, hsmul, Pi.smul_apply, hψ, smul_eq_mul, hinner, mul_comm]

/-- Spectral expansion of `hilbertSchmidtIntegralCLM` for `B.truncatedKernel μ_eig R` on any
`u : Lp ℝ 2 unitIccComapMeasure`. -/
theorem hilbertSchmidtIntegralCLM_truncatedKernel_apply (μ_eig : ℕ → ℝ) (R : ℕ)
    (u : Lp ℝ 2 unitIccComapMeasure) :
    hilbertSchmidtIntegralCLM
        ((B.truncatedKernel μ_eig R).toLp 2 (unitIccComapMeasure.prod unitIccComapMeasure) ℝ) u =
      ∑ r ∈ Finset.range (R + 1), ∑ k : Fin (2 ^ r),
        (μ_eig r * ⟪(B.psi r k).toLp 2 unitIccComapMeasure ℝ, u⟫_ℝ) •
          (B.psi r k).toLp 2 unitIccComapMeasure ℝ := by
  simp only [truncatedKernel, map_sum, map_smul, sum_apply, smul_apply,
    hilbertSchmidtIntegralCLM_rankOneKernel, smul_smul]

/-- **Exact wavelet eigenfunction action**: `hilbertSchmidtIntegralCLM` of
`B.truncatedKernel μ_eig R` sends `(B.psi r k).toLp 2 unitIccComapMeasure ℝ` to
`μ_eig r • (B.psi r k).toLp ...` when `r ≤ R` and to `0` when `R < r`. -/
theorem hilbertSchmidtIntegralCLM_truncatedKernel_psi (μ_eig : ℕ → ℝ) (R r : ℕ)
    (k : Fin (2 ^ r)) :
    hilbertSchmidtIntegralCLM
        ((B.truncatedKernel μ_eig R).toLp 2 (unitIccComapMeasure.prod unitIccComapMeasure) ℝ)
        ((B.psi r k).toLp 2 unitIccComapMeasure ℝ) =
      if r ≤ R then μ_eig r • (B.psi r k).toLp 2 unitIccComapMeasure ℝ else 0 := by
  rw [hilbertSchmidtIntegralCLM_truncatedKernel_apply]
  have hinner (r' : ℕ) (k' : Fin (2 ^ r')) :
      ⟪(B.psi r' k').toLp 2 unitIccComapMeasure ℝ,
        (B.psi r k).toLp 2 unitIccComapMeasure ℝ⟫_ℝ =
        if (⟨r', k'⟩ : Σ n : ℕ, Fin (2 ^ n)) = ⟨r, k⟩ then 1 else 0 := by
    rw [← B.hilbertBasis_apply ⟨r', k'⟩, ← B.hilbertBasis_apply ⟨r, k⟩]
    split_ifs with h
    · rw [h, real_inner_self_eq_norm_sq, B.hilbertBasis.orthonormal.1, one_pow]
    · exact B.hilbertBasis.orthonormal.inner_eq_zero h
  simp_rw [hinner]
  split_ifs with hr
  · have hmem : r ∈ Finset.range (R + 1) := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single r
      (fun r' _ hr' ↦ Finset.sum_eq_zero fun k' _ ↦ by
        have hne : (⟨r', k'⟩ : Σ n : ℕ, Fin (2 ^ n)) ≠ ⟨r, k⟩ := fun h ↦ hr' (congrArg Sigma.fst h)
        simp [hne])
      (fun hnot ↦ absurd hmem hnot)]
    rw [Finset.sum_eq_single k
      (fun k' _ hk' ↦ by
        have hne : (⟨r, k'⟩ : Σ n : ℕ, Fin (2 ^ n)) ≠ ⟨r, k⟩ :=
          fun h ↦ hk' (eq_of_heq (Sigma.mk.inj h).2)
        simp [hne])
      (fun hnot ↦ absurd (Finset.mem_univ k) hnot)]
    simp
  · refine Finset.sum_eq_zero fun r' hr' ↦ Finset.sum_eq_zero fun k' _ ↦ ?_
    have hr'_le : r' ≤ R := by have := Finset.mem_range.1 hr'; omega
    have hne : (⟨r', k'⟩ : Σ n : ℕ, Fin (2 ^ n)) ≠ ⟨r, k⟩ := fun h ↦ by
      have hfst : r' = r := congrArg Sigma.fst h
      exact hr (hfst ▸ hr'_le)
    simp [hne]

/-- Eigenvalue equation `T_{K_R} ψ_{r, k} = μ_eig r • ψ_{r, k}` for `r ≤ R`. -/
theorem hilbertSchmidtIntegralCLM_truncatedKernel_psi_of_le (μ_eig : ℕ → ℝ) {R r : ℕ}
    (hr : r ≤ R) (k : Fin (2 ^ r)) :
    hilbertSchmidtIntegralCLM
        ((B.truncatedKernel μ_eig R).toLp 2 (unitIccComapMeasure.prod unitIccComapMeasure) ℝ)
        ((B.psi r k).toLp 2 unitIccComapMeasure ℝ) =
      μ_eig r • (B.psi r k).toLp 2 unitIccComapMeasure ℝ := by
  rw [B.hilbertSchmidtIntegralCLM_truncatedKernel_psi]
  simp [hr]

/-- Annihilation `T_{K_R} ψ_{r, k} = 0` above the cutoff scale (`R < r`). -/
theorem hilbertSchmidtIntegralCLM_truncatedKernel_psi_of_lt (μ_eig : ℕ → ℝ) {R r : ℕ}
    (hr : R < r) (k : Fin (2 ^ r)) :
    hilbertSchmidtIntegralCLM
        ((B.truncatedKernel μ_eig R).toLp 2 (unitIccComapMeasure.prod unitIccComapMeasure) ℝ)
        ((B.psi r k).toLp 2 unitIccComapMeasure ℝ) = 0 := by
  rw [B.hilbertSchmidtIntegralCLM_truncatedKernel_psi]
  simp [not_le.2 hr]

/-- Exact squared $L^2([0, 1]^2)$ / Hilbert–Schmidt norm of `B.truncatedKernel μ_eig R`:
`‖(B.truncatedKernel μ_eig R).toLp 2 (μ × μ) ℝ‖ ^ 2 = ∑ r ∈ range (R + 1), 2 ^ r * (μ_eig r) ^ 2`.
-/
theorem norm_truncatedKernel_toLp_sq (μ_eig : ℕ → ℝ) (R : ℕ) :
    ‖(B.truncatedKernel μ_eig R).toLp 2 (unitIccComapMeasure.prod unitIccComapMeasure) ℝ‖ ^ 2 =
      ∑ r ∈ Finset.range (R + 1), (2 : ℝ) ^ r * (μ_eig r) ^ 2 := by
  set K_Lp := (B.truncatedKernel μ_eig R).toLp 2 (unitIccComapMeasure.prod unitIccComapMeasure) ℝ
  set T_K := hilbertSchmidtIntegralCLM K_Lp
  rw [← PaperLib.MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM K_Lp,
    T_K.sq_hilbertSchmidtNorm B.hilbertBasis]
  have hE : T_K.hilbertSchmidtEnergy B.hilbertBasis =
      ENNReal.ofReal (∑ r ∈ Finset.range (R + 1), (2 : ℝ) ^ r * (μ_eig r) ^ 2) := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have hterm (p : Σ r : ℕ, Fin (2 ^ r)) :
        ‖T_K (B.hilbertBasis p)‖ₑ ^ 2 =
          if p.1 ≤ R then ENNReal.ofReal ((μ_eig p.1) ^ 2) else 0 := by
      rw [B.hilbertBasis_apply, B.hilbertSchmidtIntegralCLM_truncatedKernel_psi]
      split_ifs with hp
      · rw [← ofReal_norm, norm_smul, Real.norm_eq_abs, B.norm_psi_toLp,
          mul_one, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      · simp
    simp_rw [hterm]
    let S : Finset (Σ r : ℕ, Fin (2 ^ r)) :=
      (Finset.range (R + 1)).sigma fun r ↦ (Finset.univ : Finset (Fin (2 ^ r)))
    rw [tsum_eq_sum (s := S) fun p hp_not ↦ by
      have hp_gt : ¬ p.1 ≤ R := fun hle ↦
        hp_not (Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_univ _⟩)
      simp [hp_gt]]
    rw [Finset.sum_sigma, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ R := by have := Finset.mem_range.1 hr; omega
    simp only [hr_le, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [hE, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity)]

/-- Finite-matrix positive semidefiniteness of `B.truncatedKernel μ_eig R` whenever
`∀ r ≤ R, 0 ≤ μ_eig r`. -/
theorem posSemidef_truncatedKernel {μ_eig : ℕ → ℝ} {R : ℕ} (hμ : ∀ r ≤ R, 0 ≤ μ_eig r)
    (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1) :
    (Matrix.of fun i j ↦ B.truncatedKernel μ_eig R (x i, x j)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
      conj_trivial]; exact B.truncatedKernel_symm μ_eig R (x j) (x i)) fun c ↦ ?_
  have hquad :
      star c ⬝ᵥ ((Matrix.of fun i j ↦ B.truncatedKernel μ_eig R (x i, x j)) *ᵥ c) =
        ∑ r ∈ Finset.range (R + 1), ∑ k : Fin (2 ^ r),
          μ_eig r * (∑ i : Fin n, c i * B.psi r k (x i)) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
      conj_trivial, truncatedKernel_apply]
    have h1 :
        (∑ i : Fin n, c i * ∑ j : Fin n,
          (∑ r ∈ Finset.range (R + 1), ∑ k : Fin (2 ^ r),
            μ_eig r * B.psi r k (x i) * B.psi r k (x j)) * c j) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.range (R + 1), ∑ k : Fin (2 ^ r),
          μ_eig r * (c i * B.psi r k (x i)) * (c j * B.psi r k (x j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
      arg 2; ext r
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad]
  exact Finset.sum_nonneg fun r hr ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (hμ r (by have := Finset.mem_range.1 hr; omega)) (sq_nonneg _)

/-- Operator positivity of `hilbertSchmidtIntegralCLM` of `B.truncatedKernel μ_eig R` when
`∀ r ≤ R, 0 ≤ μ_eig r`. -/
theorem isPositive_truncatedKernel {μ_eig : ℕ → ℝ} {R : ℕ} (hμ : ∀ r ≤ R, 0 ≤ μ_eig r) :
    (hilbertSchmidtIntegralCLM
      ((B.truncatedKernel μ_eig R).toLp 2
        (unitIccComapMeasure.prod unitIccComapMeasure) ℝ)).IsPositive :=
  isPositive_hilbertSchmidtIntegralCLM_of_posSemidef (B.posSemidef_truncatedKernel hμ)

/-- Trace-class membership and exact Mercer operator trace
`operatorTrace T_{K_R} = ∑ r ∈ Finset.range (R + 1), 2 ^ r * μ_eig r` when `∀ r ≤ R, 0 ≤ μ_eig r`.
-/
theorem operatorTrace_truncatedKernel {μ_eig : ℕ → ℝ} {R : ℕ} (hμ : ∀ r ≤ R, 0 ≤ μ_eig r) :
    (hilbertSchmidtIntegralCLM
        ((B.truncatedKernel μ_eig R).toLp 2
          (unitIccComapMeasure.prod unitIccComapMeasure) ℝ)).nuclearENorm < ⊤ ∧
      (hilbertSchmidtIntegralCLM
        ((B.truncatedKernel μ_eig R).toLp 2
          (unitIccComapMeasure.prod unitIccComapMeasure) ℝ)).operatorTrace =
        ∑ r ∈ Finset.range (R + 1), (2 : ℝ) ^ r * μ_eig r := by
  obtain ⟨hfin, htr⟩ := mercer_nuclearENorm_lt_top_and_operatorTrace_eq
    (μ := unitIccComapMeasure) (B.posSemidef_truncatedKernel hμ)
  exact ⟨hfin, htr.trans (B.integral_truncatedKernel_diag μ_eig R)⟩

end DyadicWaveletBasis

/-! ### 5. Unconditional Haar orthonormal system and sharpness of wavelet axioms -/

/-- Normalized discontinuous dyadic Haar wavelet on `Set.Icc (0 : ℝ) 1` at scale `r : ℕ` and
position `k : Fin (2 ^ r)`:
`h_{r, k}(x) = 2 ^ (r / 2) * (1_{[2k·2^{-r-1}, (2k+1)·2^{-r-1})}(x) -
1_{[(2k+1)·2^{-r-1}, (2k+2)·2^{-r-1})}(x))`. -/
def dyadicHaarWavelet (r : ℕ) (k : Fin (2 ^ r)) (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  (2 : ℝ) ^ ((r : ℝ) / 2) * haar1D (r + 1) k.1 (x : ℝ)

/-- Definitional unfolding of `dyadicHaarWavelet`. -/
theorem dyadicHaarWavelet_def (r : ℕ) (k : Fin (2 ^ r)) (x : Set.Icc (0 : ℝ) 1) :
    dyadicHaarWavelet r k x = (2 : ℝ) ^ ((r : ℝ) / 2) * haar1D (r + 1) k.1 (x : ℝ) := by rfl

@[fun_prop]
theorem measurable_dyadicHaarWavelet (r : ℕ) (k : Fin (2 ^ r)) :
    Measurable (dyadicHaarWavelet r k) :=
  measurable_const.mul ((measurable_haar1D (r + 1) k.1).comp measurable_subtype_coe)

/-- Pointwise bound `|dyadicHaarWavelet r k x| ≤ 2 ^ (r / 2)` for all `x ∈ [0, 1]`. -/
theorem abs_dyadicHaarWavelet_le (r : ℕ) (k : Fin (2 ^ r)) (x : Set.Icc (0 : ℝ) 1) :
    |dyadicHaarWavelet r k x| ≤ (2 : ℝ) ^ ((r : ℝ) / 2) := by
  rw [dyadicHaarWavelet, abs_mul, abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
  exact mul_le_of_le_one_right (by positivity) (abs_haar1D_le_one (r + 1) k.1 (x : ℝ))

/-- `dyadicHaarWavelet r k` belongs to `MemLp · p unitIccComapMeasure` for every `p : ℝ≥0∞`. -/
theorem memLp_dyadicHaarWavelet (r : ℕ) (k : Fin (2 ^ r)) (p : ℝ≥0∞) :
    MemLp (dyadicHaarWavelet r k) p unitIccComapMeasure :=
  MemLp.of_bound (measurable_dyadicHaarWavelet r k).aestronglyMeasurable
    ((2 : ℝ) ^ ((r : ℝ) / 2))
    (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (abs_dyadicHaarWavelet_le r k x))

/-- $L^2([0, 1])$ class of `dyadicHaarWavelet r k`. -/
def dyadicHaarWaveletLp (r : ℕ) (k : Fin (2 ^ r)) : Lp ℝ 2 unitIccComapMeasure :=
  (memLp_dyadicHaarWavelet r k 2).toLp (dyadicHaarWavelet r k)

/-- Definitional unfolding of `dyadicHaarWaveletLp`. -/
theorem dyadicHaarWaveletLp_def (r : ℕ) (k : Fin (2 ^ r)) :
    dyadicHaarWaveletLp r k = (memLp_dyadicHaarWavelet r k 2).toLp (dyadicHaarWavelet r k) := by rfl

/-- Zero mean `∫ x, dyadicHaarWavelet r k x = 0` on `([0, 1], unitIccComapMeasure)`. -/
@[simp]
theorem integral_dyadicHaarWavelet (r : ℕ) (k : Fin (2 ^ r)) :
    ∫ x : Set.Icc (0 : ℝ) 1, dyadicHaarWavelet r k x ∂unitIccComapMeasure = 0 := by
  rw [integral_unitIccComapMeasure_eq_setIntegral
    (g' := fun t : ℝ ↦ (2 : ℝ) ^ ((r : ℝ) / 2) * haar1D (r + 1) k.1 t)
    (fun _ ↦ dyadicHaarWavelet_def r k _),
    integral_Icc_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc, integral_const_mul,
    setIntegral_Ico_haar1D_eq_zero (Nat.succ_pos r) (by rw [haarPosBound_succ]; exact k.2),
    mul_zero]

/-- **Unconditional dyadic Haar orthonormality on `[0, 1]`**: the family `dyadicHaarWaveletLp`
indexed by `(r : ℕ) × Fin (2 ^ r)` is orthonormal in `Lp ℝ 2 unitIccComapMeasure`. -/
theorem orthonormal_dyadicHaarWaveletLp :
    Orthonormal ℝ (fun p : Σ r : ℕ, Fin (2 ^ r) ↦ dyadicHaarWaveletLp p.1 p.2) := by
  rw [orthonormal_iff_ite]
  rintro ⟨r₁, k₁⟩ ⟨r₂, k₂⟩
  have hinner :
      ⟪dyadicHaarWaveletLp r₁ k₁, dyadicHaarWaveletLp r₂ k₂⟫_ℝ =
        ∫ t in Set.Ico (0 : ℝ) 1,
          ((2 : ℝ) ^ ((r₁ : ℝ) / 2) * haar1D (r₁ + 1) k₁.1 t) *
            ((2 : ℝ) ^ ((r₂ : ℝ) / 2) * haar1D (r₂ + 1) k₂.1 t) := by
    rw [L2.inner_def]
    have hae :
        (∫ x : Set.Icc (0 : ℝ) 1,
          ⟪dyadicHaarWaveletLp r₁ k₁ x, dyadicHaarWaveletLp r₂ k₂ x⟫_ℝ ∂unitIccComapMeasure) =
          ∫ x : Set.Icc (0 : ℝ) 1,
            dyadicHaarWavelet r₁ k₁ x * dyadicHaarWavelet r₂ k₂ x ∂unitIccComapMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [dyadicHaarWaveletLp_def r₁ k₁ ▸ (memLp_dyadicHaarWavelet r₁ k₁ 2).coeFn_toLp,
        dyadicHaarWaveletLp_def r₂ k₂ ▸ (memLp_dyadicHaarWavelet r₂ k₂ 2).coeFn_toLp]
        with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hae, integral_unitIccComapMeasure_eq_setIntegral
      (g' := fun t : ℝ ↦ ((2 : ℝ) ^ ((r₁ : ℝ) / 2) * haar1D (r₁ + 1) k₁.1 t) *
        ((2 : ℝ) ^ ((r₂ : ℝ) / 2) * haar1D (r₂ + 1) k₂.1 t))
      (fun x ↦ by rw [dyadicHaarWavelet_def, dyadicHaarWavelet_def]),
      integral_Icc_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  rw [hinner]
  have hrew :
      (fun t : ℝ ↦ ((2 : ℝ) ^ ((r₁ : ℝ) / 2) * haar1D (r₁ + 1) k₁.1 t) *
        ((2 : ℝ) ^ ((r₂ : ℝ) / 2) * haar1D (r₂ + 1) k₂.1 t)) =
      fun t : ℝ ↦ ((2 : ℝ) ^ ((r₁ : ℝ) / 2) * (2 : ℝ) ^ ((r₂ : ℝ) / 2)) *
        (haar1D (r₁ + 1) k₁.1 t * haar1D (r₂ + 1) k₂.1 t) := by ext t; ring
  rw [hrew, integral_const_mul]
  split_ifs with heq
  · cases heq
    rw [setIntegral_Ico_haar1D_mul_haar1D_self (by rw [haarPosBound_succ]; exact k₁.2)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [← Real.rpow_add two_pos, add_halves, zpow_neg, zpow_natCast, Real.rpow_natCast,
      mul_inv_cancel₀ (by positivity)]
  · rw [setIntegral_Ico_haar1D_mul_haar1D_of_ne
      (by rw [haarPosBound_succ]; exact k₁.2) (by rw [haarPosBound_succ]; exact k₂.2) ?_, mul_zero]
    by_cases hr : r₁ = r₂
    · subst hr
      exact Or.inr fun hk ↦ heq (Sigma.ext rfl (heq_of_eq (Fin.ext hk)))
    · exact Or.inl (by omega)

/-- Spatial overlap bound `≤ 1` for the dyadic Haar system at every scale `r` and `x ∈ [0, 1]`. -/
theorem ncard_support_dyadicHaarWavelet_le_one (r : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    {k : Fin (2 ^ r) | dyadicHaarWavelet r k x ≠ 0}.ncard ≤ 1 := by
  refine (Set.ncard_le_one_iff (Set.toFinite _)).2 fun {k₁ k₂} hk₁ hk₂ ↦ ?_
  by_contra hne
  have hmem₁ : (x : ℝ) ∈ dyadicInterval1D (r : ℤ) (k₁.1 : ℤ) := by
    by_contra hnot
    exact hk₁ (by rw [dyadicHaarWavelet, haar1D_succ_eq_zero_of_notMem hnot, mul_zero])
  have hmem₂ : (x : ℝ) ∈ dyadicInterval1D (r : ℤ) (k₂.1 : ℤ) := by
    by_contra hnot
    exact hk₂ (by rw [dyadicHaarWavelet, haar1D_succ_eq_zero_of_notMem hnot, mul_zero])
  exact Set.disjoint_left.mp
    (disjoint_dyadicInterval1D_of_ne (by exact_mod_cast Fin.val_ne_of_ne hne)) hmem₁ hmem₂

private theorem dyadicInterval1D_subset_unitIcc {r : ℕ} {m : ℤ} (hm0 : 0 ≤ m)
    (hm : m < (2 : ℤ) ^ (r + 1)) :
    dyadicInterval1D ((r : ℤ) + 1) m ⊆ Set.Icc (0 : ℝ) 1 :=
  (dyadicInterval1D_subset_Ico (ℓ := r + 1) hm0 hm).trans Set.Ico_subset_Icc_self

/-- Exact pointwise supremum `⨆ x : Set.Icc 0 1, |dyadicHaarWavelet r k x| = 2 ^ (r / 2)`. -/
theorem iSup_abs_dyadicHaarWavelet (r : ℕ) (k : Fin (2 ^ r)) :
    (⨆ x : Set.Icc (0 : ℝ) 1, |dyadicHaarWavelet r k x|) = (2 : ℝ) ^ ((r : ℝ) / 2) := by
  have hpos_step : (0 : ℝ) < (2 : ℝ) ^ (-((r : ℤ) + 1)) := zpow_pos two_pos _
  let t₀ : ℝ := (2 * (k.1 : ℝ)) * (2 : ℝ) ^ (-((r : ℤ) + 1))
  have ht₀_Ico : t₀ ∈ dyadicInterval1D ((r : ℤ) + 1) (2 * (k.1 : ℤ)) := by
    rw [mem_dyadicInterval1D]; push_cast; exact ⟨le_rfl, by linarith⟩
  have hk_lt : (2 * (k.1 : ℤ)) < (2 : ℤ) ^ (r + 1) := by
    have := k.2; rw [pow_succ']; exact_mod_cast (by omega : 2 * k.1 < 2 * 2 ^ r)
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨t₀, dyadicInterval1D_subset_unitIcc (by positivity) hk_lt ht₀_Ico⟩
  have hx₀_val : dyadicHaarWavelet r k x₀ = (2 : ℝ) ^ ((r : ℝ) / 2) := by
    have hnot_odd : t₀ ∉ dyadicInterval1D ((r : ℤ) + 1) (2 * (k.1 : ℤ) + 1) :=
      Set.disjoint_left.mp (disjoint_dyadicInterval1DEven_odd (r : ℤ) (k.1 : ℤ)) ht₀_Ico
    simp [dyadicHaarWavelet, x₀, haar1D_succ, ht₀_Ico, hnot_odd]
  refine le_antisymm (ciSup_le (abs_dyadicHaarWavelet_le r k)) ?_
  have hbdd : BddAbove (Set.range fun x : Set.Icc (0 : ℝ) 1 ↦ |dyadicHaarWavelet r k x|) :=
    ⟨(2 : ℝ) ^ ((r : ℝ) / 2), by rintro _ ⟨x, rfl⟩; exact abs_dyadicHaarWavelet_le r k x⟩
  calc (2 : ℝ) ^ ((r : ℝ) / 2)
      = |dyadicHaarWavelet r k x₀| := by rw [hx₀_val, abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
    _ ≤ ⨆ x : Set.Icc (0 : ℝ) 1, |dyadicHaarWavelet r k x| := le_ciSup hbdd x₀

/-- Exact essential supremum `eLpNorm (dyadicHaarWavelet r k) ⊤ unitIccComapMeasure = 2 ^ (r / 2)`.
-/
theorem eLpNorm_top_dyadicHaarWavelet (r : ℕ) (k : Fin (2 ^ r)) :
    eLpNorm (dyadicHaarWavelet r k) ⊤ unitIccComapMeasure =
      ENNReal.ofReal ((2 : ℝ) ^ ((r : ℝ) / 2)) := by
  rw [show (⊤ : ℝ≥0∞) = ∞ from rfl,
    eLpNorm_exponent_top (measurable_dyadicHaarWavelet r k).aestronglyMeasurable]
  refine le_antisymm (eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_dyadicHaarWavelet_le r k x)) ?_
  rw [eLpNormEssSup]
  let E_pos : Set (Set.Icc (0 : ℝ) 1) :=
    Subtype.val ⁻¹' dyadicInterval1D ((r : ℤ) + 1) (2 * (k.1 : ℤ))
  have hk_lt : (2 * (k.1 : ℤ)) < (2 : ℤ) ^ (r + 1) := by
    have := k.2; rw [pow_succ']; exact_mod_cast (by omega : 2 * k.1 < 2 * 2 ^ r)
  have hE_pos : unitIccComapMeasure E_pos ≠ 0 := by
    rw [unitIccComapMeasure_apply, Set.image_preimage_eq_inter_range, Subtype.range_coe,
      Set.inter_eq_left.2 (dyadicInterval1D_subset_unitIcc (by positivity) hk_lt),
      volume_dyadicInterval1D]
    exact (ENNReal.ofReal_pos.2 (zpow_pos two_pos _)).ne'
  by_contra hlt
  push Not at hlt
  refine hE_pos (measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 (ae_lt_of_essSup_lt hlt)))
  change ¬ ‖dyadicHaarWavelet r k x‖ₑ < ENNReal.ofReal ((2 : ℝ) ^ ((r : ℝ) / 2))
  push Not
  have hx_mem : (x : ℝ) ∈ dyadicInterval1D ((r : ℤ) + 1) (2 * (k.1 : ℤ)) := hx
  have hnot_odd : (x : ℝ) ∉ dyadicInterval1D ((r : ℤ) + 1) (2 * (k.1 : ℤ) + 1) :=
    Set.disjoint_left.mp (disjoint_dyadicInterval1DEven_odd (r : ℤ) (k.1 : ℤ)) hx_mem
  have hval : dyadicHaarWavelet r k x = (2 : ℝ) ^ ((r : ℝ) / 2) := by
    simp [dyadicHaarWavelet, haar1D_succ, hx_mem, hnot_odd]
  rw [← ofReal_norm, Real.norm_eq_abs, hval, abs_of_pos (Real.rpow_pos_of_pos two_pos _)]

/-- Discontinuity of every dyadic Haar wavelet `dyadicHaarWavelet r k` on `Set.Icc (0 : ℝ) 1`
(demonstrating why the Haar system cannot inhabit `DyadicWaveletBasis 0`). -/
theorem not_continuous_dyadicHaarWavelet (r : ℕ) (k : Fin (2 ^ r)) :
    ¬ Continuous (dyadicHaarWavelet r k) := fun hcont ↦ by
  have hpos_step : (0 : ℝ) < (2 : ℝ) ^ (-((r : ℤ) + 1)) := zpow_pos two_pos _
  let t_pos : ℝ := (2 * (k.1 : ℝ)) * (2 : ℝ) ^ (-((r : ℤ) + 1))
  let t_neg : ℝ := (2 * (k.1 : ℝ) + 1) * (2 : ℝ) ^ (-((r : ℤ) + 1))
  have ht_pos_mem : t_pos ∈ dyadicInterval1D ((r : ℤ) + 1) (2 * (k.1 : ℤ)) := by
    rw [mem_dyadicInterval1D]; push_cast; exact ⟨le_rfl, by linarith⟩
  have ht_neg_mem : t_neg ∈ dyadicInterval1D ((r : ℤ) + 1) (2 * (k.1 : ℤ) + 1) := by
    rw [mem_dyadicInterval1D]; push_cast; exact ⟨le_rfl, by linarith⟩
  have hk_lt_pos : (2 * (k.1 : ℤ)) < (2 : ℤ) ^ (r + 1) := by
    have := k.2; rw [pow_succ']; exact_mod_cast (by omega : 2 * k.1 < 2 * 2 ^ r)
  have hk_lt_neg : (2 * (k.1 : ℤ) + 1) < (2 : ℤ) ^ (r + 1) := by
    have := k.2; rw [pow_succ']; exact_mod_cast (by omega : 2 * k.1 + 1 < 2 * 2 ^ r)
  let x_pos : Set.Icc (0 : ℝ) 1 :=
    ⟨t_pos, dyadicInterval1D_subset_unitIcc (by positivity) hk_lt_pos ht_pos_mem⟩
  let x_neg : Set.Icc (0 : ℝ) 1 :=
    ⟨t_neg, dyadicInterval1D_subset_unitIcc (by positivity) hk_lt_neg ht_neg_mem⟩
  have hc_pos : (0 : ℝ) < (2 : ℝ) ^ ((r : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
  have hx_pos_eq : dyadicHaarWavelet r k x_pos = (2 : ℝ) ^ ((r : ℝ) / 2) := by
    have hnot : t_pos ∉ dyadicInterval1D ((r : ℤ) + 1) (2 * (k.1 : ℤ) + 1) :=
      Set.disjoint_left.mp (disjoint_dyadicInterval1DEven_odd (r : ℤ) (k.1 : ℤ)) ht_pos_mem
    simp [dyadicHaarWavelet, x_pos, haar1D_succ, ht_pos_mem, hnot]
  have hx_neg_eq : dyadicHaarWavelet r k x_neg = -(2 : ℝ) ^ ((r : ℝ) / 2) := by
    have hnot : t_neg ∉ dyadicInterval1D ((r : ℤ) + 1) (2 * (k.1 : ℤ)) :=
      Set.disjoint_right.mp (disjoint_dyadicInterval1DEven_odd (r : ℤ) (k.1 : ℤ)) ht_neg_mem
    simp [dyadicHaarWavelet, x_neg, haar1D_succ, ht_neg_mem, hnot]
  let g : ℝ → ℝ := fun t ↦ dyadicHaarWavelet r k ⟨max 0 (min 1 t),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hg_cont : Continuous g :=
    hcont.comp ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)
  have hg_pos : g t_pos = (2 : ℝ) ^ ((r : ℝ) / 2) := by
    have hclamp : (⟨max 0 (min 1 t_pos),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : Set.Icc (0 : ℝ) 1) = x_pos :=
      Subtype.ext (by dsimp only; rw [min_eq_right x_pos.2.2, max_eq_right x_pos.2.1])
    exact (congrArg (dyadicHaarWavelet r k) hclamp).trans hx_pos_eq
  have hg_neg : g t_neg = -(2 : ℝ) ^ ((r : ℝ) / 2) := by
    have hclamp : (⟨max 0 (min 1 t_neg),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ : Set.Icc (0 : ℝ) 1) = x_neg :=
      Subtype.ext (by dsimp only; rw [min_eq_right x_neg.2.2, max_eq_right x_neg.2.1])
    exact (congrArg (dyadicHaarWavelet r k) hclamp).trans hx_neg_eq
  rcases intermediate_value_Icc' (by linarith : t_pos ≤ t_neg) hg_cont.continuousOn
      (show ((2 : ℝ) ^ ((r : ℝ) / 2) / 2) ∈ Set.Icc (g t_neg) (g t_pos) by
        rw [hg_neg, hg_pos]; constructor <;> linarith) with ⟨t₀, -, ht₀⟩
  rcases haar1D_mem_values (r + 1) k.1 (max 0 (min 1 t₀)) with h1 | h0 | h1'
  · dsimp only [g] at ht₀; rw [dyadicHaarWavelet, h1] at ht₀; linarith
  · dsimp only [g] at ht₀; rw [dyadicHaarWavelet, h0] at ht₀; linarith
  · dsimp only [g] at ht₀; rw [dyadicHaarWavelet, h1'] at ht₀; linarith

/-- **Sharpness of dyadic $2^{r/2}$ $L^\infty$ growth**: if `f : C(Set.Icc (0 : ℝ) 1, ℝ)` has unit
$L^2([0, 1])$ norm and support measure `unitIccComapMeasure.real {x | f x ≠ 0} ≤ K * 2 ^ (-r)` with
`0 < K`, then `K ^ (-(1 / 2 : ℝ)) * 2 ^ ((r : ℝ) / 2) ≤ ‖f‖`. -/
theorem rpow_neg_half_mul_two_rpow_half_le_norm {f : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hf_norm : ‖f.toLp 2 unitIccComapMeasure ℝ‖ = 1) {K : ℝ} (hK : 0 < K) {r : ℕ}
    (hsupp : unitIccComapMeasure.real {x : Set.Icc (0 : ℝ) 1 | f x ≠ 0} ≤
      K * (2 : ℝ) ^ (-(r : ℝ))) :
    K ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((r : ℝ) / 2) ≤ ‖f‖ := by
  let S : Set (Set.Icc (0 : ℝ) 1) := {x | f x ≠ 0}
  have hS_meas : MeasurableSet S := (isOpen_ne_fun f.continuous continuous_const).measurableSet
  have h1_le : 1 ≤ (K * (2 : ℝ) ^ (-(r : ℝ))) * ‖f‖ ^ 2 := by
    calc (1 : ℝ)
        = ∫ x : Set.Icc (0 : ℝ) 1, (f x) ^ 2 ∂unitIccComapMeasure := by
          rw [← norm_toLp_unitIccComapMeasure_sq, hf_norm, one_pow]
      _ = ∫ x in S, (f x) ^ 2 ∂unitIccComapMeasure := by
          rw [← integral_indicator hS_meas]
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          by_cases hx : x ∈ S
          · simp [hx]
          · simp only [S, Set.mem_ofPred_eq, not_not] at hx
            simp [S, hx]
      _ ≤ ∫ _ in S, ‖f‖ ^ 2 ∂unitIccComapMeasure := by
          refine setIntegral_mono_on
            (continuousMap_integrable_unitIcc (f * f) |>.congr
              (.of_forall fun x ↦ (sq (f x)).symm)).integrableOn
            (integrableOn_const (measure_ne_top _ _)) hS_meas fun x _ ↦ ?_
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f x)) (f.norm_coe_le_norm x) 2
      _ = unitIccComapMeasure.real S * ‖f‖ ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ (K * (2 : ℝ) ^ (-(r : ℝ))) * ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsupp (sq_nonneg ‖f‖)
  have hlhs_sq :
      (K ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((r : ℝ) / 2)) ^ 2 = K⁻¹ * (2 : ℝ) ^ (r : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (K ^ _) 2, ← Real.rpow_mul hK.le,
      ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul zero_le_two]
    norm_num [Real.rpow_neg_one]
  have hsq_le : (K ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((r : ℝ) / 2)) ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [hlhs_sq]
    have hcancel : (K⁻¹ * (2 : ℝ) ^ (r : ℝ)) * (K * (2 : ℝ) ^ (-(r : ℝ))) = 1 := by
      calc (K⁻¹ * (2 : ℝ) ^ (r : ℝ)) * (K * (2 : ℝ) ^ (-(r : ℝ)))
          = (K⁻¹ * K) * ((2 : ℝ) ^ (r : ℝ) * (2 : ℝ) ^ (-(r : ℝ))) := by ring
        _ = 1 := by
            rw [inv_mul_cancel₀ hK.ne', ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero,
              mul_one]
    have hmul := mul_le_mul_of_nonneg_left h1_le
      (show 0 ≤ K⁻¹ * (2 : ℝ) ^ (r : ℝ) by positivity)
    rwa [mul_one, ← mul_assoc, hcancel, one_mul] at hmul
  have hlhs_nn : 0 ≤ K ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((r : ℝ) / 2) := by positivity
  nlinarith [norm_nonneg f, hlhs_nn]

/-- **Impossibility of uniform $L^\infty$ boundedness for dyadically supported unit-$L^2$
sequences**: no sequence `f : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)` with `‖(f r).toLp 2 ...‖ = 1` and
`unitIccComapMeasure.real {x | f r x ≠ 0} ≤ K * 2 ^ (-r)` (`0 < K`) can be uniformly bounded in
`C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem not_exists_norm_le_of_dyadic_support {f : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hf_norm : ∀ r : ℕ, ‖(f r).toLp 2 unitIccComapMeasure ℝ‖ = 1) {K : ℝ} (hK : 0 < K)
    (hsupp : ∀ r : ℕ, unitIccComapMeasure.real {x : Set.Icc (0 : ℝ) 1 | f r x ≠ 0} ≤
      K * (2 : ℝ) ^ (-(r : ℝ))) :
    ¬ ∃ M : ℝ, ∀ r : ℕ, ‖f r‖ ≤ M := by
  rintro ⟨M, hM⟩
  have hpos_K : 0 < K ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hK _
  obtain ⟨n, hn⟩ := exists_nat_gt (M / K ^ (-(1 / 2 : ℝ)))
  have hbound := rpow_neg_half_mul_two_rpow_half_le_norm (hf_norm (2 * n)) hK (hsupp (2 * n))
  have hpow : (2 : ℝ) ^ (((2 * n : ℕ) : ℝ) / 2) = (2 : ℝ) ^ n := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast]
  rw [hpow] at hbound
  have hn_lt_pow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have hgt : M < K ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ n := by
    calc M = K ^ (-(1 / 2 : ℝ)) * (M / K ^ (-(1 / 2 : ℝ))) :=
          (mul_div_cancel₀ M hpos_K.ne').symm
      _ < K ^ (-(1 / 2 : ℝ)) * (n : ℝ) := mul_lt_mul_of_pos_left hn hpos_K
      _ < K ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ n := mul_lt_mul_of_pos_left hn_lt_pow hpos_K
  linarith [hM (2 * n)]

/-- **Sharpness of `1 ≤ overlapBound`**: at any scale `r : ℕ`, no family
`psi : Fin (2 ^ r) → C(Set.Icc (0 : ℝ) 1, ℝ)` of unit-$L^2$ functions can satisfy zero overlap
`{k | psi k x ≠ 0}.ncard ≤ 0` for all `x ∈ [0, 1]`. -/
theorem not_forall_ncard_support_le_zero (r : ℕ)
    {psi : Fin (2 ^ r) → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hnorm : ∀ k : Fin (2 ^ r), ‖(psi k).toLp 2 unitIccComapMeasure ℝ‖ = 1) :
    ¬ ∀ x : Set.Icc (0 : ℝ) 1, {k : Fin (2 ^ r) | psi k x ≠ 0}.ncard ≤ 0 := fun hzero ↦ by
  let k₀ : Fin (2 ^ r) := ⟨0, Nat.two_pow_pos r⟩
  have hpsi_zero : psi k₀ = 0 := by
    ext x; by_contra hne
    have hmem : k₀ ∈ {k : Fin (2 ^ r) | psi k x ≠ 0} := hne
    rwa [(Set.ncard_eq_zero).1 (Nat.eq_zero_of_le_zero (hzero x))] at hmem
  have h1 := hnorm k₀
  rw [hpsi_zero, map_zero, norm_zero] at h1; exact zero_ne_one h1

/-- Every unit-$L^2$ continuous function on `Set.Icc (0 : ℝ) 1` is nonzero at infinitely many
points of `[0, 1]` (in particular `{x | f x ≠ 0}.ncard ≤ 0` is impossible). -/
theorem infinite_support_of_norm_toLp_eq_one {f : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hf_norm : ‖f.toLp 2 unitIccComapMeasure ℝ‖ = 1) :
    {x : Set.Icc (0 : ℝ) 1 | f x ≠ 0}.Infinite := fun hfin ↦ by
  have hae_zero : (f : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[unitIccComapMeasure] 0 := by
    rw [Filter.EventuallyEq, ae_iff, unitIccComapMeasure_apply]
    exact (hfin.image Subtype.val).measure_zero volume
  have htoLp_zero : f.toLp 2 unitIccComapMeasure ℝ = 0 := by
    refine Lp.ext ?_
    filter_upwards [f.coeFn_toLp (p := 2) (μ := unitIccComapMeasure) (𝕜 := ℝ), hae_zero,
      Lp.coeFn_zero ℝ 2 unitIccComapMeasure] with x hfx hx0 hz0
    rw [hfx, hz0]; exact hx0
  rw [htoLp_zero, norm_zero] at hf_norm; exact zero_ne_one hf_norm

end PaperLib.MeasureTheory
