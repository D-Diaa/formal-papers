/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BergmanReproducingKernel
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SerreTateMetric
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.UnitaryBallPolydisc
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Basic.NNReal.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# True Petersson-to-Serre–Tate Bergman Operator Norms on Unitary Ball Polydiscs

Constructs the weighted Bergman–Petersson Hilbert space `BergmanJetSpace d k K` on the complex
unit `d`-ball $B_d$ and the Serre–Tate polydisc jet Hilbert space `SerreTateJetSpace d K rad w`,
connects them to `UnitaryPEL.Uniformisation.BallModel` (`PEL`, `AnalyticFamily`, `positiveBall`,
`BallBase`), and proves exact analytic operator-norm identities and upper bounds for bounded
linear jet-evaluation operators (`→L[ℂ]`): point evaluation, partial derivatives, homogeneous
`m`-jets (with polynomial, concentric-circle, and saddle-point bounds), the Petersson-to-Serre–Tate
operator $\Phi_q$ (`‖Φ_q‖² = sup' petToStModeRatio`, reproducing-kernel upper bound, torus
invariance, scaling distortion, and `UnitaryPEL` realization), plus the logarithmic bridge to
`CauchyDerivativeBound` and two drop-one-hypothesis sharpness theorems (plus private realizations).

## References

* W. Rudin, *Function Theory in the Unit Ball of $\mathbb{C}^n$*, Springer, 1980, Ch. 1, 3, 7;
  K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, GTM **226**, Springer, 2005, Ch. 1–2;
  J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, Astérisque **421**, 2020, §7.2.

## Tags

Bergman space, Petersson metric, Serre-Tate polydisc, reproducing kernel, operator norm,
continuous linear map, holomorphic jet evaluation, unitary ball, PEL Shimura variety
-/

public noncomputable section

open Complex Finset Matrix NumberField
open PaperLib.BergmanReproducingKernel
open PaperLib.SerreTateMetric
open PaperLib.SpecialDivisorGreen
open PaperLib.UnitaryBallPolydisc
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open scoped BigOperators NNReal Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BergmanOperatorNorm

/-! ### Section 1: Weighted Bergman–Petersson and Serre–Tate Polydisc Jet Hilbert Spaces -/

section HilbertSpaces

private lemma weighted_re_self {α : Type*} (s : Finset α) (wt : α → ℝ)
    (c : {x : α // x ∈ s} → ℂ) (e : α → ℂ) (he : ∀ x : {x : α // x ∈ s}, e x.1 = c x) :
    (∑ x : {x : α // x ∈ s}, (wt x.1 : ℂ) * starRingEnd ℂ (c x) * c x).re =
      ∑ x ∈ s, wt x * ‖e x‖ ^ 2 := by
  rw [Complex.re_sum]
  rw [Finset.sum_congr rfl (g := fun x : {x : α // x ∈ s} ↦ wt x.1 * ‖e x.1‖ ^ 2) fun x _ ↦ by
    rw [mul_assoc, mul_comm (starRingEnd ℂ (c x)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul, Complex.ofReal_re, he x]]
  exact Finset.sum_coe_sort s (fun x ↦ wt x * ‖e x‖ ^ 2)

/-- Finite-dimensional weighted Bergman–Petersson Hilbert space of order-`< K` holomorphic Taylor
jets on the complex unit `d`-ball `B_d` with weight `k`. -/
@[ext]
structure BergmanJetSpace (d k K : ℕ) where
  /-- Taylor coefficient function restricted to multi-indices of total order `< K`. -/
  coeff : {α : Fin d → ℕ // α ∈ ballMultiIndices d K} → ℂ

namespace BergmanJetSpace

/-- Zero-extension of a `BergmanJetSpace d k K` coefficient vector to all `Fin d → ℕ`. -/
@[expose] def extendCoeff {d k K : ℕ} (f : BergmanJetSpace d k K) : (Fin d → ℕ) → ℂ :=
  fun α ↦ if h : α ∈ ballMultiIndices d K then f.coeff ⟨α, h⟩ else 0

/-- Restriction evaluation of `extendCoeff` on `α ∈ ballMultiIndices d K`. -/
@[simp]
theorem extendCoeff_of_mem {d k K : ℕ} (f : BergmanJetSpace d k K) {α : Fin d → ℕ}
    (hα : α ∈ ballMultiIndices d K) : f.extendCoeff α = f.coeff ⟨α, hα⟩ := by
  simp [extendCoeff, hα]

/-- Zero evaluation of `extendCoeff` outside `ballMultiIndices d K`. -/
theorem extendCoeff_of_not_mem {d k K : ℕ} (f : BergmanJetSpace d k K) {α : Fin d → ℕ}
    (hα : α ∉ ballMultiIndices d K) : f.extendCoeff α = 0 := by
  simp [extendCoeff, hα]

instance instAddCommGroup (d k K : ℕ) : AddCommGroup (BergmanJetSpace d k K) where
  add f g := ⟨fun α ↦ f.coeff α + g.coeff α⟩
  zero := ⟨fun _ ↦ 0⟩
  neg f := ⟨fun α ↦ -f.coeff α⟩
  sub f g := ⟨fun α ↦ f.coeff α - g.coeff α⟩
  nsmul n f := ⟨fun α ↦ n • f.coeff α⟩
  zsmul z f := ⟨fun α ↦ z • f.coeff α⟩
  add_assoc _ _ _ := by ext _; exact add_assoc _ _ _
  zero_add _ := by ext _; exact zero_add _
  add_zero _ := by ext _; exact add_zero _
  neg_add_cancel _ := by ext _; exact neg_add_cancel _
  add_comm _ _ := by ext _; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext _; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext _; exact AddMonoid.nsmul_zero _
  nsmul_succ _ _ := by ext _; exact AddMonoid.nsmul_succ _ _
  zsmul_zero' _ := by ext _; exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' _ _ := by ext _; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext _; exact SubNegMonoid.zsmul_neg' _ _

instance instModule (d k K : ℕ) : Module ℂ (BergmanJetSpace d k K) where
  smul a f := ⟨fun α ↦ a * f.coeff α⟩
  one_smul _ := by ext _; exact one_mul _
  mul_smul _ _ _ := by ext _; exact mul_assoc _ _ _
  smul_zero _ := by ext _; exact mul_zero _
  smul_add _ _ _ := by ext _; exact mul_add _ _ _
  add_smul _ _ _ := by ext _; exact add_mul _ _ _
  zero_smul _ := by ext _; exact zero_mul _

/-- Extension of `f + g` agrees pointwise with `f.extendCoeff + g.extendCoeff`. -/
@[simp]
theorem extendCoeff_add {d k K : ℕ} (f g : BergmanJetSpace d k K) (α : Fin d → ℕ) :
    (f + g).extendCoeff α = f.extendCoeff α + g.extendCoeff α := by
  by_cases hα : α ∈ ballMultiIndices d K
  · simp [hα]; rfl
  · simp [extendCoeff_of_not_mem, hα]

/-- Extension of `a • f` scales `f.extendCoeff` pointwise by `a`. -/
@[simp]
theorem extendCoeff_smul {d k K : ℕ} (a : ℂ) (f : BergmanJetSpace d k K) (α : Fin d → ℕ) :
    (a • f).extendCoeff α = a * f.extendCoeff α := by
  by_cases hα : α ∈ ballMultiIndices d K
  · simp [hα]; rfl
  · simp [extendCoeff_of_not_mem, hα]

private lemma bergmanInner_re_self {d k K : ℕ} (f : BergmanJetSpace d k K) :
    (∑ α : {α : Fin d → ℕ // α ∈ ballMultiIndices d K},
        (ballMonomialNormSq k α.1 : ℂ) * starRingEnd ℂ (f.coeff α) * f.coeff α).re =
      peterssonNormSq d k K f.extendCoeff := by
  rw [peterssonNormSq_def]
  exact weighted_re_self (ballMultiIndices d K) (ballMonomialNormSq k) f.coeff f.extendCoeff
    (fun α ↦ extendCoeff_of_mem f α.2)

instance instInnerProductSpaceCore (d k K : ℕ) :
    InnerProductSpace.Core ℂ (BergmanJetSpace d k K) where
  inner f g := ∑ α : {α : Fin d → ℕ // α ∈ ballMultiIndices d K},
    (ballMonomialNormSq k α.1 : ℂ) * starRingEnd ℂ (f.coeff α) * g.coeff α
  conj_inner_symm f g := by
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
  re_inner_nonneg f := by
    change 0 ≤ (∑ α : {α : Fin d → ℕ // α ∈ ballMultiIndices d K},
      (ballMonomialNormSq k α.1 : ℂ) * starRingEnd ℂ (f.coeff α) * f.coeff α).re
    rw [bergmanInner_re_self]; exact peterssonNormSq_nonneg d k K f.extendCoeff
  add_left f g h := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    change (ballMonomialNormSq k α.1 : ℂ) * starRingEnd ℂ (f.coeff α + g.coeff α) * h.coeff α = _
    rw [map_add]; ring
  smul_left f g r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    change (ballMonomialNormSq k α.1 : ℂ) * starRingEnd ℂ (r * f.coeff α) * g.coeff α = _
    rw [map_mul]; ring
  definite f hf := by
    have hre : peterssonNormSq d k K f.extendCoeff = 0 := by
      rw [← bergmanInner_re_self, hf, Complex.zero_re]
    rw [peterssonNormSq_def] at hre
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦
      mul_nonneg (ballMonomialNormSq_pos k α).le (sq_nonneg _)).mp hre
    ext α; have hα := hzero α.1 α.2; rw [extendCoeff_of_mem f α.2] at hα
    rcases mul_eq_zero.mp hα with hw | hc
    · exact absurd hw (ballMonomialNormSq_pos k α.1).ne'
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hc)

instance instNormedAddCommGroup (d k K : ℕ) : NormedAddCommGroup (BergmanJetSpace d k K) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance instInnerProductSpace (d k K : ℕ) : InnerProductSpace ℂ (BergmanJetSpace d k K) :=
  InnerProductSpace.ofCore _

/-- Exact identification of `inner ℂ f g` with `BergmanReproducingKernel.peterssonInner`. -/
theorem inner_eq_peterssonInner {d k K : ℕ} (f g : BergmanJetSpace d k K) :
    inner ℂ f g = peterssonInner d k K g.extendCoeff f.extendCoeff := by
  rw [peterssonInner_def]
  change ∑ α : {α : Fin d → ℕ // α ∈ ballMultiIndices d K},
      (ballMonomialNormSq k α.1 : ℂ) * starRingEnd ℂ (f.coeff α) * g.coeff α = _
  rw [Finset.sum_congr rfl (g := fun α : {α : Fin d → ℕ // α ∈ ballMultiIndices d K} ↦
      (ballMonomialNormSq k α.1 : ℂ) * g.extendCoeff α.1 * starRingEnd ℂ (f.extendCoeff α.1))
    fun α _ ↦ by rw [extendCoeff_of_mem f α.2, extendCoeff_of_mem g α.2]; ring]
  exact Finset.sum_coe_sort (ballMultiIndices d K) (fun α ↦
    (ballMonomialNormSq k α : ℂ) * g.extendCoeff α * starRingEnd ℂ (f.extendCoeff α))

/-- Exact identification of `‖f‖ ^ 2` on `BergmanJetSpace d k K` with `peterssonNormSq`. -/
theorem norm_sq_eq_peterssonNormSq {d k K : ℕ} (f : BergmanJetSpace d k K) :
    ‖f‖ ^ 2 = peterssonNormSq d k K f.extendCoeff := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]; exact bergmanInner_re_self f

/-- Canonical monomial section `z^α` in `BergmanJetSpace d k K`. -/
@[expose] def monomial (d k K : ℕ) (α : Fin d → ℕ) : BergmanJetSpace d k K :=
  ⟨fun β ↦ if β.1 = α then 1 else 0⟩

/-- Extended coefficient of `monomial d k K α` equals the Kronecker delta at `α`. -/
theorem extendCoeff_monomial {d k K : ℕ} {α : Fin d → ℕ} (hα : α ∈ ballMultiIndices d K)
    (β : Fin d → ℕ) : (monomial d k K α).extendCoeff β = if β = α then 1 else 0 := by
  by_cases hβ : β ∈ ballMultiIndices d K
  · simp [monomial, hβ]
  · have hne : β ≠ α := fun h ↦ hβ (h ▸ hα); simp [extendCoeff_of_not_mem, hβ, hne]

/-- Exact squared Bergman norm `‖monomial d k K α‖ ^ 2 = ballMonomialNormSq k α`. -/
theorem norm_sq_monomial {d k K : ℕ} {α : Fin d → ℕ} (hα : α ∈ ballMultiIndices d K) :
    ‖monomial d k K α‖ ^ 2 = ballMonomialNormSq k α := by
  rw [norm_sq_eq_peterssonNormSq, peterssonNormSq_def, Finset.sum_eq_single α]
  · simp [extendCoeff_monomial hα]
  · intro β _ hβα; simp [extendCoeff_monomial hα, hβα]
  · intro hnot; exact absurd hα hnot

/-- Nonvanishing of every monomial section `monomial d k K α` with `α ∈ ballMultiIndices d K`. -/
theorem monomial_ne_zero {d k K : ℕ} {α : Fin d → ℕ} (hα : α ∈ ballMultiIndices d K) :
    monomial d k K α ≠ 0 := fun h0 ↦ by
  have hsq := norm_sq_monomial (d := d) (k := k) (K := K) hα
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; exact (ballMonomialNormSq_pos k α).ne hsq

/-- Reproducing-kernel section `k_{k, z}` in `BergmanJetSpace d k K` at `z : Fin d → ℂ`. -/
@[expose] def reproducingKernel (d k K : ℕ) (z : Fin d → ℂ) : BergmanJetSpace d k K :=
  ⟨fun α ↦ kernelJetCoeff k z α.1⟩

/-- Exact reproducing-kernel inner product identity
`⟪reproducingKernel d k K z, f⟫_ℂ = weightedJetEval d K f.extendCoeff z`. -/
theorem inner_reproducingKernel_eq_eval {d k K : ℕ} (z : Fin d → ℂ) (f : BergmanJetSpace d k K) :
    inner ℂ (reproducingKernel d k K z) f = weightedJetEval d K f.extendCoeff z := by
  rw [inner_eq_peterssonInner, ← peterssonInner_kernelJetCoeff_eq_eval d k K f.extendCoeff z,
    peterssonInner_def, peterssonInner_def]
  exact Finset.sum_congr rfl fun α hα ↦ by
    rw [extendCoeff_of_mem (reproducingKernel d k K z) hα]; rfl

/-- Exact squared Bergman norm
`‖reproducingKernel d k K z‖ ^ 2 = truncatedBallKernelDiag d k K z`. -/
theorem norm_sq_reproducingKernel {d k K : ℕ} (z : Fin d → ℂ) :
    ‖reproducingKernel d k K z‖ ^ 2 = truncatedBallKernelDiag d k K z := by
  rw [norm_sq_eq_peterssonNormSq, ← peterssonNormSq_kernelJetCoeff d k K z, peterssonNormSq_def,
    peterssonNormSq_def]
  exact Finset.sum_congr rfl fun α hα ↦ by
    rw [extendCoeff_of_mem (reproducingKernel d k K z) hα]; rfl

end BergmanJetSpace

/-- Finite-dimensional Serre–Tate polydisc Bergman jet Hilbert space of order-`< K` jets on
`Δ(rad)` with positive radii `rad : Fin d → ℝ≥0ˣ` and weights `w : Fin d → ℝ≥0ˣ`. -/
@[ext]
structure SerreTateJetSpace (d K : ℕ) (rad w : Fin d → ℝ≥0ˣ) where
  /-- Taylor coefficient function restricted to `jetIndexSet (Fin d) K`. -/
  coeff : {α : Fin d → ℕ // α ∈ jetIndexSet (Fin d) K} → ℂ

namespace SerreTateJetSpace

/-- Real radius profile `(fun i ↦ (rad i).val : Fin d → ℝ)`. -/
@[expose] def radReal {d : ℕ} (rad : Fin d → ℝ≥0ˣ) : Fin d → ℝ := fun i ↦ ((rad i).val : ℝ)

/-- Real Bergman weight profile `(fun i ↦ (w i).val : Fin d → ℝ)`. -/
@[expose] def wtReal {d : ℕ} (w : Fin d → ℝ≥0ˣ) : Fin d → ℝ := fun i ↦ ((w i).val : ℝ)

/-- Strict positivity of every real radius coordinate `0 < radReal rad i`. -/
theorem radReal_pos {d : ℕ} (rad : Fin d → ℝ≥0ˣ) (i : Fin d) : 0 < radReal rad i :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (rad i).ne_zero)

/-- Strict positivity of every real weight coordinate `0 < wtReal w i`. -/
theorem wtReal_pos {d : ℕ} (w : Fin d → ℝ≥0ˣ) (i : Fin d) : 0 < wtReal w i :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (w i).ne_zero)

/-- Zero-extension of a `SerreTateJetSpace d K rad w` coefficient vector to all `Fin d → ℕ`. -/
@[expose] def extendCoeff {d K : ℕ} {rad w : Fin d → ℝ≥0ˣ} (f : SerreTateJetSpace d K rad w) :
    (Fin d → ℕ) → ℂ :=
  fun α ↦ if h : α ∈ jetIndexSet (Fin d) K then f.coeff ⟨α, h⟩ else 0

/-- Restriction evaluation of `extendCoeff` on `α ∈ jetIndexSet (Fin d) K`. -/
@[simp]
theorem extendCoeff_of_mem {d K : ℕ} {rad w : Fin d → ℝ≥0ˣ} (f : SerreTateJetSpace d K rad w)
    {α : Fin d → ℕ} (hα : α ∈ jetIndexSet (Fin d) K) : f.extendCoeff α = f.coeff ⟨α, hα⟩ := by
  simp [extendCoeff, hα]

instance instAddCommGroup (d K : ℕ) (rad w : Fin d → ℝ≥0ˣ) :
    AddCommGroup (SerreTateJetSpace d K rad w) where
  add f g := ⟨fun α ↦ f.coeff α + g.coeff α⟩
  zero := ⟨fun _ ↦ 0⟩
  neg f := ⟨fun α ↦ -f.coeff α⟩
  sub f g := ⟨fun α ↦ f.coeff α - g.coeff α⟩
  nsmul n f := ⟨fun α ↦ n • f.coeff α⟩
  zsmul z f := ⟨fun α ↦ z • f.coeff α⟩
  add_assoc _ _ _ := by ext _; exact add_assoc _ _ _
  zero_add _ := by ext _; exact zero_add _
  add_zero _ := by ext _; exact add_zero _
  neg_add_cancel _ := by ext _; exact neg_add_cancel _
  add_comm _ _ := by ext _; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext _; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext _; exact AddMonoid.nsmul_zero _
  nsmul_succ _ _ := by ext _; exact AddMonoid.nsmul_succ _ _
  zsmul_zero' _ := by ext _; exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' _ _ := by ext _; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext _; exact SubNegMonoid.zsmul_neg' _ _

instance instModule (d K : ℕ) (rad w : Fin d → ℝ≥0ˣ) :
    Module ℂ (SerreTateJetSpace d K rad w) where
  smul a f := ⟨fun α ↦ a * f.coeff α⟩
  one_smul _ := by ext _; exact one_mul _
  mul_smul _ _ _ := by ext _; exact mul_assoc _ _ _
  smul_zero _ := by ext _; exact mul_zero _
  smul_add _ _ _ := by ext _; exact mul_add _ _ _
  add_smul _ _ _ := by ext _; exact add_mul _ _ _
  zero_smul _ := by ext _; exact zero_mul _

private lemma stInner_re_self {d K : ℕ} {rad w : Fin d → ℝ≥0ˣ}
    (f : SerreTateJetSpace d K rad w) :
    (∑ α : {α : Fin d → ℕ // α ∈ jetIndexSet (Fin d) K},
        (bergmanMonomialWeight (radReal rad) (wtReal w) α.1 : ℂ) *
          starRingEnd ℂ (f.coeff α) * f.coeff α).re =
      serreTateJetNormSq K (radReal rad) (wtReal w) f.extendCoeff := by
  rw [serreTateJetNormSq_def]
  exact weighted_re_self (jetIndexSet (Fin d) K) (bergmanMonomialWeight (radReal rad) (wtReal w))
    f.coeff f.extendCoeff (fun α ↦ extendCoeff_of_mem f α.2)

instance instInnerProductSpaceCore (d K : ℕ) (rad w : Fin d → ℝ≥0ˣ) :
    InnerProductSpace.Core ℂ (SerreTateJetSpace d K rad w) where
  inner f g := ∑ α : {α : Fin d → ℕ // α ∈ jetIndexSet (Fin d) K},
    (bergmanMonomialWeight (radReal rad) (wtReal w) α.1 : ℂ) *
      starRingEnd ℂ (f.coeff α) * g.coeff α
  conj_inner_symm f g := by
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
  re_inner_nonneg f := by
    change 0 ≤ (∑ α : {α : Fin d → ℕ // α ∈ jetIndexSet (Fin d) K},
      (bergmanMonomialWeight (radReal rad) (wtReal w) α.1 : ℂ) *
        starRingEnd ℂ (f.coeff α) * f.coeff α).re
    rw [stInner_re_self]
    exact serreTateJetNormSq_nonneg K (fun i ↦ (radReal_pos rad i).le) (wtReal_pos w) f.extendCoeff
  add_left f g h := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    change (bergmanMonomialWeight (radReal rad) (wtReal w) α.1 : ℂ) *
      starRingEnd ℂ (f.coeff α + g.coeff α) * h.coeff α = _
    rw [map_add]; ring
  smul_left f g r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    change (bergmanMonomialWeight (radReal rad) (wtReal w) α.1 : ℂ) *
      starRingEnd ℂ (r * f.coeff α) * g.coeff α = _
    rw [map_mul]; ring
  definite f hf := by
    have hre : serreTateJetNormSq K (radReal rad) (wtReal w) f.extendCoeff = 0 := by
      rw [← stInner_re_self, hf, Complex.zero_re]
    have hzero := (serreTateJetNormSq_eq_zero_iff K (radReal_pos rad) (wtReal_pos w)
      f.extendCoeff).mp hre
    ext α; have hα := hzero α.1 α.2; rwa [extendCoeff_of_mem f α.2] at hα

instance instNormedAddCommGroup (d K : ℕ) (rad w : Fin d → ℝ≥0ˣ) :
    NormedAddCommGroup (SerreTateJetSpace d K rad w) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance instInnerProductSpace (d K : ℕ) (rad w : Fin d → ℝ≥0ˣ) :
    InnerProductSpace ℂ (SerreTateJetSpace d K rad w) :=
  InnerProductSpace.ofCore _

/-- Exact identification of `inner ℂ f g` with `SerreTateMetric.serreTateJetInner`. -/
theorem inner_eq_serreTateJetInner {d K : ℕ} {rad w : Fin d → ℝ≥0ˣ}
    (f g : SerreTateJetSpace d K rad w) :
    inner ℂ f g = serreTateJetInner K (radReal rad) (wtReal w) g.extendCoeff f.extendCoeff := by
  rw [serreTateJetInner_def]
  change ∑ α : {α : Fin d → ℕ // α ∈ jetIndexSet (Fin d) K},
      (bergmanMonomialWeight (radReal rad) (wtReal w) α.1 : ℂ) *
        starRingEnd ℂ (f.coeff α) * g.coeff α = _
  rw [Finset.sum_congr rfl (g := fun α : {α : Fin d → ℕ // α ∈ jetIndexSet (Fin d) K} ↦
      (bergmanMonomialWeight (radReal rad) (wtReal w) α.1 : ℂ) *
        g.extendCoeff α.1 * star (f.extendCoeff α.1))
    fun α _ ↦ by rw [extendCoeff_of_mem f α.2, extendCoeff_of_mem g α.2, Complex.star_def]; ring]
  exact Finset.sum_coe_sort (jetIndexSet (Fin d) K) (fun α ↦
    (bergmanMonomialWeight (radReal rad) (wtReal w) α : ℂ) *
      g.extendCoeff α * star (f.extendCoeff α))

/-- Exact identification of `‖f‖ ^ 2` on `SerreTateJetSpace d K rad w` with `serreTateJetNormSq`.
-/
theorem norm_sq_eq_serreTateJetNormSq {d K : ℕ} {rad w : Fin d → ℝ≥0ˣ}
    (f : SerreTateJetSpace d K rad w) :
    ‖f‖ ^ 2 = serreTateJetNormSq K (radReal rad) (wtReal w) f.extendCoeff := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]; exact stInner_re_self f

end SerreTateJetSpace

end HilbertSpaces

/-! ### Section 2: Exact Operator Norms of Point Evaluation, Derivatives, and Homogeneous Jets -/

section PointEvalAndDerivativeOps

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

/-- Bounded linear point-evaluation functional `f ↦ weightedJetEval d K f.extendCoeff z` on
`BergmanJetSpace d k K`. -/
def bergmanPointEvalOp (d k K : ℕ) (z : Fin d → ℂ) : BergmanJetSpace d k K →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ weightedJetEval d K f.extendCoeff z
      map_add' := fun f g ↦ by
        simp only [weightedJetEval_def, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [BergmanJetSpace.extendCoeff_add, add_mul]
      map_smul' := fun a f ↦ by
        simp only [weightedJetEval_def, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [BergmanJetSpace.extendCoeff_smul, mul_assoc] }
    (Real.sqrt (truncatedBallKernelDiag d k K z))
    (fun f ↦ le_of_sq_le_sq_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by
      rw [mul_pow, Real.sq_sqrt (truncatedBallKernelDiag_nonneg d k K z),
        BergmanJetSpace.norm_sq_eq_peterssonNormSq]
      exact norm_weightedJetEval_sq_le_kernel_mul_petersson d k K f.extendCoeff z))

/-- Evaluation formula for `bergmanPointEvalOp`. -/
@[simp]
theorem bergmanPointEvalOp_apply (d k K : ℕ) (z : Fin d → ℂ) (f : BergmanJetSpace d k K) :
    bergmanPointEvalOp d k K z f = weightedJetEval d K f.extendCoeff z := by rfl

/-- **Exact Bergman Reproducing-Kernel Operator Norm of Point Evaluation**:
`‖bergmanPointEvalOp d k K z‖ = √(truncatedBallKernelDiag d k K z)`. -/
theorem opNorm_bergmanPointEvalOp (d k K : ℕ) (z : Fin d → ℂ) :
    ‖bergmanPointEvalOp d k K z‖ = Real.sqrt (truncatedBallKernelDiag d k K z) := by
  have hup : ‖bergmanPointEvalOp d k K z‖ ≤ Real.sqrt (truncatedBallKernelDiag d k K z) :=
    LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  by_cases h0 : truncatedBallKernelDiag d k K z = 0
  · rw [h0, Real.sqrt_zero] at hup ⊢; exact le_antisymm hup (norm_nonneg _)
  · have hpos : 0 < truncatedBallKernelDiag d k K z :=
      lt_of_le_of_ne (truncatedBallKernelDiag_nonneg d k K z) (Ne.symm h0)
    set kz : BergmanJetSpace d k K := BergmanJetSpace.reproducingKernel d k K z
    have hkz : ‖kz‖ = Real.sqrt (truncatedBallKernelDiag d k K z) := by
      rw [← Real.sqrt_sq (norm_nonneg kz), BergmanJetSpace.norm_sq_reproducingKernel]
    have hval : ‖bergmanPointEvalOp d k K z kz‖ = truncatedBallKernelDiag d k K z := by
      rw [bergmanPointEvalOp_apply, show weightedJetEval d K kz.extendCoeff z =
          weightedJetEval d K (kernelJetCoeff k z) z from by
        simp only [weightedJetEval_def]
        exact Finset.sum_congr rfl fun α hα ↦ by rw [BergmanJetSpace.extendCoeff_of_mem kz hα]; rfl,
        weightedJetEval_kernelJetCoeff, truncatedBallKernel_self, Complex.norm_real,
        Real.norm_of_nonneg hpos.le]
    have hle := (bergmanPointEvalOp d k K z).le_opNorm kz; rw [hval, hkz] at hle
    exact le_antisymm hup (le_of_mul_le_mul_right
      (by rwa [Real.mul_self_sqrt hpos.le]) (Real.sqrt_pos.mpr hpos))

/-- **Full Bergman Kernel and Compact-Ball Operator Norm Upper Bounds** on `B_d`. -/
theorem opNorm_bergmanPointEvalOp_le_ballKernel {d k : ℕ} (hk : 1 ≤ k) (K : ℕ)
    {z : Fin d → ℂ} (hz : InUnitBall z) :
    ‖bergmanPointEvalOp d k K z‖ ≤ Real.sqrt (ballBergmanKernelDiag k z) ∧
      ∀ {ρ : ℝ}, 0 ≤ ρ → ρ < 1 → ballNormSq z ≤ ρ ^ 2 →
        ‖bergmanPointEvalOp d k K z‖ ≤ Real.sqrt (((1 - ρ ^ 2) ^ k)⁻¹) := by
  rw [opNorm_bergmanPointEvalOp]
  exact ⟨Real.sqrt_le_sqrt (truncatedBallKernelDiag_le_ballBergmanKernelDiag hk K hz),
    fun {ρ} hρ0 hρ1 hzρ ↦ Real.sqrt_le_sqrt
      ((truncatedBallKernelDiag_le_ballBergmanKernelDiag hk K hz).trans (by
        have h1mρ : 0 < 1 - ρ ^ 2 := by nlinarith
        rw [ballBergmanKernelDiag_def]
        exact inv_anti₀ (pow_pos h1mρ k) (pow_le_pow_left₀ h1mρ.le (by linarith) k)))⟩

/-- Petersson-weighted point-evaluation functional
`f ↦ (1 - ballNormSq z)^(k / 2) * weightedJetEval d K f.extendCoeff z`. -/
@[expose] def peterssonWeightedEvalOp (d k K : ℕ) (z : Fin d → ℂ) : BergmanJetSpace d k K →L[ℂ] ℂ :=
  ((Real.sqrt ((1 - ballNormSq z) ^ k) : ℝ) : ℂ) • bergmanPointEvalOp d k K z

/-- **Uniform Unit Contraction Bound for Petersson-Weighted Point Evaluation** on `B_d`,
with exact equality `= 1` at `z = 0` whenever `1 ≤ K`. -/
theorem opNorm_peterssonWeightedEvalOp_le_one {d k : ℕ} (hk : 1 ≤ k) (K : ℕ)
    {z : Fin d → ℂ} (hz : InUnitBall z) :
    ‖peterssonWeightedEvalOp d k K z‖ ≤ 1 ∧
      (1 ≤ K → ‖peterssonWeightedEvalOp d k K (0 : Fin d → ℂ)‖ = 1) := by
  have h1mz : 0 < (1 - ballNormSq z) ^ k := pow_pos (one_sub_ballNormSq_pos hz) k
  refine ⟨?_, fun hK ↦ ?_⟩
  · rw [peterssonWeightedEvalOp, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), opNorm_bergmanPointEvalOp, ← Real.sqrt_mul h1mz.le]
    have hk_le := truncatedBallKernelDiag_le_ballBergmanKernelDiag hk K hz
    rw [ballBergmanKernelDiag_def] at hk_le
    exact (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hk_le h1mz.le).trans_eq
      (mul_inv_cancel₀ h1mz.ne'))).trans_eq Real.sqrt_one
  · rw [peterssonWeightedEvalOp, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), opNorm_bergmanPointEvalOp, ballNormSq_zero,
      sub_zero, one_pow, Real.sqrt_one, one_mul, truncatedBallKernelDiag_eq_sum_choose hk K,
      ballNormSq_zero, Finset.sum_eq_single (0 : ℕ) (fun _ _ hm0 ↦ by rw [zero_pow hm0, mul_zero])
      (fun h ↦ absurd (Finset.mem_range.mpr hK) h)]; simp

/-- **`U(d, 1)` Automorphy Operator-Norm Bound** for point evaluation at `g · z`. -/
theorem opNorm_bergmanPointEvalOp_unitary_transform {d k : ℕ} (hk : 1 ≤ k) (K : ℕ)
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    {z : Fin d → ℂ} (hz : InUnitBall z) :
    ‖bergmanPointEvalOp d k K (unitaryBallAct g z)‖ ≤
      ‖unitaryAutomorphyFactor g z‖ ^ k * Real.sqrt (ballBergmanKernelDiag k z) := by
  have h1 := (opNorm_bergmanPointEvalOp_le_ballKernel hk K (unitaryBallAct_mem_unitBall hg hz)).1
  rwa [ballBergmanKernelDiag_unitary_transform k hg hz,
    Real.sqrt_mul (pow_nonneg (norm_nonneg _) _), mul_comm 2 k, pow_mul,
    Real.sqrt_sq (pow_nonneg (norm_nonneg _) k)] at h1

/-- Bounded linear origin `α`-th partial-derivative functional on `BergmanJetSpace d k K`. -/
def bergmanPartialDerivOp (d k K : ℕ) (α : Fin d → ℕ) : BergmanJetSpace d k K →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ originPartialDeriv f.extendCoeff α
      map_add' := fun f g ↦ by
        simp only [originPartialDeriv_def, BergmanJetSpace.extendCoeff_add]; ring
      map_smul' := fun a f ↦ by
        simp only [originPartialDeriv_def, RingHom.id_apply, smul_eq_mul,
          BergmanJetSpace.extendCoeff_smul]; ring }
    (Real.sqrt (derivOpNormSq k α))
    (fun f ↦ by
      change ‖originPartialDeriv f.extendCoeff α‖ ≤ Real.sqrt (derivOpNormSq k α) * ‖f‖
      by_cases hα : α ∈ ballMultiIndices d K
      · refine le_of_sq_le_sq_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
        rw [mul_pow, Real.sq_sqrt (derivOpNormSq_pos k α).le,
          BergmanJetSpace.norm_sq_eq_peterssonNormSq]
        exact norm_originPartialDeriv_sq_le_peterssonNormSq hα f.extendCoeff
      · rw [originPartialDeriv_def, BergmanJetSpace.extendCoeff_of_not_mem f hα, mul_zero,
          norm_zero]
        exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Evaluation formula for `bergmanPartialDerivOp`. -/
@[simp]
theorem bergmanPartialDerivOp_apply (d k K : ℕ) (α : Fin d → ℕ) (f : BergmanJetSpace d k K) :
    bergmanPartialDerivOp d k K α f = originPartialDeriv f.extendCoeff α := by rfl

/-- **Exact Bergman Operator Norm of Origin Partial Derivatives**:
`‖bergmanPartialDerivOp d k K α‖ = √(derivOpNormSq k α)` for `α ∈ ballMultiIndices d K`. -/
theorem opNorm_bergmanPartialDerivOp {d k K : ℕ} {α : Fin d → ℕ}
    (hα : α ∈ ballMultiIndices d K) :
    ‖bergmanPartialDerivOp d k K α‖ = Real.sqrt (derivOpNormSq k α) := by
  set e : BergmanJetSpace d k K := BergmanJetSpace.monomial d k K α
  have hval_sq : ‖bergmanPartialDerivOp d k K α e‖ ^ 2 = derivOpNormSq k α * ‖e‖ ^ 2 := by
    rw [bergmanPartialDerivOp_apply, BergmanJetSpace.norm_sq_monomial hα, originPartialDeriv_def,
      BergmanJetSpace.extendCoeff_monomial hα]
    simp only [↓reduceIte, mul_one, norm_prod]
    rw [derivOpNormSq_mul_ballMonomialNormSq]
    congr 1; exact Finset.prod_congr rfl fun _ _ ↦ Complex.norm_natCast _
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) ?_
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (le_of_mul_le_mul_right (by
    rw [← hval_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((bergmanPartialDerivOp d k K α).le_opNorm e) 2)
    (sq_pos_of_pos (norm_pos_iff.mpr (BergmanJetSpace.monomial_ne_zero hα))))

/-- Elementary multinomial factorial bound: `∏_{i < d} (α i)! ≤ (∑_{i < d} α i)!`. -/
theorem prod_factorial_le_factorial_sum {d : ℕ} (α : Fin d → ℕ) :
    (∏ i : Fin d, (α i).factorial) ≤ (∑ i : Fin d, α i).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have h1 := Nat.choose_mul_factorial_mul_factorial
      (Nat.le_add_right (∑ i : Fin d, α i.castSucc) (α (Fin.last d)))
    rw [Nat.add_sub_cancel_left] at h1
    exact (Nat.mul_le_mul_right _ (ih fun i ↦ α i.castSucc)).trans (by
      calc _ = 1 * _ * _ := by ring
        _ ≤ Nat.choose _ _ * _ * _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.choose_pos (Nat.le_add_right _ _)))
        _ = _ := h1)

/-- Exact identity relating `m! * ((k - 1 + m)! / (k - 1)!)` to `(m!)^2 * C(m + k - 1, m)`. -/
theorem factorial_mul_pochhammer_eq {k m : ℕ} (hk : 1 ≤ k) :
    (m.factorial : ℝ) *
        ((((k - 1 + m).factorial : ℕ) : ℝ) / (((k - 1).factorial : ℕ) : ℝ)) =
      (m.factorial : ℝ) ^ 2 * (Nat.choose (m + k - 1) m : ℝ) := by
  have hch_nat : Nat.choose (m + k - 1) m * m.factorial * (k - 1).factorial =
      (k - 1 + m).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := m + k - 1) (k := m) (by omega)
    rw [show m + k - 1 - m = k - 1 by omega] at h1
    exact h1.trans (congrArg Nat.factorial (by omega))
  have hch : (Nat.choose (m + k - 1) m : ℝ) * (m.factorial : ℝ) *
      (((k - 1).factorial : ℕ) : ℝ) = (((k - 1 + m).factorial : ℕ) : ℝ) := by exact_mod_cast hch_nat
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))]; nlinarith

/-- Elementary polynomial-in-order Bergman binomial bound: `C(m + k - 1, m) ≤ (1 + m)^(k - 1)`. -/
theorem choose_add_sub_one_le_pow {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (Nat.choose (m + k - 1) m : ℝ) ≤ (1 + (m : ℝ)) ^ (k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show m + (r + 1) - 1 = m + r by omega, show r + 1 - 1 = r by omega]; clear hk
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep_nat : (m + r + 1) * Nat.choose (m + r) m = Nat.choose (m + (r + 1)) m * (r + 1) := by
      have h1 := Nat.add_one_mul_choose_eq (m + r) r
      rw [← Nat.choose_symm_add] at h1
      rw [show m + r + 1 = m + (r + 1) by omega] at h1 ⊢; rwa [← Nat.choose_symm_add] at h1
    have hstep : ((m : ℝ) + (r : ℝ) + 1) * (Nat.choose (m + r) m : ℝ) =
        (Nat.choose (m + (r + 1)) m : ℝ) * ((r : ℝ) + 1) := by exact_mod_cast hstep_nat
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    rw [show (Nat.choose (m + (r + 1)) m : ℝ) =
        (((m : ℝ) + (r : ℝ) + 1) / ((r : ℝ) + 1)) * (Nat.choose (m + r) m : ℝ) by
      field_simp [hr1.ne']; linarith, pow_succ']
    exact mul_le_mul ((div_le_iff₀ hr1).mpr (by nlinarith)) ih (Nat.cast_nonneg _) (by positivity)

/-- Concentric-circle Bergman binomial bound: for `1 ≤ k`, `m : ℕ`, `0 < R < 1`,
`C(m + k - 1, m) ≤ (R ^ (2 * m) * (1 - R ^ 2) ^ k)⁻¹`. -/
theorem choose_add_sub_one_le_inv_circle {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) :
    (Nat.choose (m + k - 1) m : ℝ) ≤ (R ^ (2 * m) * (1 - R ^ 2) ^ k)⁻¹ := by
  have hsingle := Finset.single_le_sum (f := fun j ↦ (Nat.choose (j + k - 1) j : ℝ) * (R ^ 2) ^ j)
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hle : (Nat.choose (m + k - 1) m : ℝ) * R ^ (2 * m) ≤ ((1 - R ^ 2) ^ k)⁻¹ := by
    rw [pow_mul]
    exact hsingle.trans (sum_choose_pow_le_inv_one_sub_pow hk (m + 1) (sq_nonneg R) (by nlinarith))
  have hRm : 0 < R ^ (2 * m) := pow_pos hR0 (2 * m)
  rw [mul_inv]; have hmul := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hRm.le)
  rw [mul_assoc, mul_inv_cancel₀ hRm.ne', mul_one] at hmul; linarith

/-- Period-rescaled homogeneous degree-`m` derivative jet evaluation operator
`f ↦ (Λ^{-m} ∂^α f(0))_{|α| = m}` from `BergmanJetSpace d k K` to
`EuclideanSpace ℂ {α // α ∈ homogIndices d m}`. -/
def bergmanHomogJetOp (d k m K : ℕ) (Λ : ℝ) :
    BergmanJetSpace d k K →L[ℂ] EuclideanSpace ℂ {α : Fin d → ℕ // α ∈ homogIndices d m} :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 (fun α : {α : Fin d → ℕ // α ∈ homogIndices d m} ↦
          ((Λ ^ m : ℝ) : ℂ)⁻¹ * originPartialDeriv f.extendCoeff α.1)
      map_add' := fun f g ↦ by
        ext α; simp only [WithLp.ofLp_add, Pi.add_apply, originPartialDeriv_def,
          BergmanJetSpace.extendCoeff_add]; ring
      map_smul' := fun a f ↦ by
        ext α; simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          originPartialDeriv_def, BergmanJetSpace.extendCoeff_smul]; ring }
    (|Λ ^ m|⁻¹ * Real.sqrt ((m.factorial : ℝ) *
      ((((k - 1 + m).factorial : ℕ) : ℝ) / (((k - 1).factorial : ℕ) : ℝ))))
    (fun f ↦ le_of_sq_le_sq_nonneg (by positivity) (by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ α : {α : Fin d → ℕ // α ∈ homogIndices d m},
          ‖((Λ ^ m : ℝ) : ℂ)⁻¹ * originPartialDeriv f.extendCoeff α.1‖ ^ 2 ≤
            (|Λ ^ m|⁻¹) ^ 2 * (m.factorial : ℝ) *
              (‖originPartialDeriv f.extendCoeff α.1‖ ^ 2 /
                (∏ i : Fin d, ((α.1 i).factorial : ℝ))) := fun α ↦ by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hfp : 0 < ∏ i : Fin d, ((α.1 i).factorial : ℝ) :=
          Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hfl : (∏ i : Fin d, ((α.1 i).factorial : ℝ)) ≤ (m.factorial : ℝ) := by
          have hnat := prod_factorial_le_factorial_sum α.1
          rw [mem_homogIndices_iff.mp α.2] at hnat; exact_mod_cast hnat
        exact (mul_le_mul_of_nonneg_right hfl (div_nonneg (sq_nonneg _) hfp.le)).trans_eq'
          (by field_simp [hfp.ne'])
      have hhom : ∑ α ∈ homogIndices d m,
            ‖originPartialDeriv f.extendCoeff α‖ ^ 2 / (∏ i : Fin d, ((α i).factorial : ℝ)) ≤
          ((((k - 1 + m).factorial : ℕ) : ℝ) / (((k - 1).factorial : ℕ) : ℝ)) * ‖f‖ ^ 2 := by
        rw [BergmanJetSpace.norm_sq_eq_peterssonNormSq]
        by_cases hmK : m < K
        · exact sum_homog_norm_originPartialDeriv_sq_le hmK f.extendCoeff
        · rw [Finset.sum_eq_zero fun α hα ↦ by
            have hnot : α ∉ ballMultiIndices d K := by
              rw [mem_ballMultiIndices_iff, mem_homogIndices_iff.mp hα]; exact hmK
            rw [originPartialDeriv_def, BergmanJetSpace.extendCoeff_of_not_mem f hnot,
              mul_zero, norm_zero, zero_pow two_ne_zero, zero_div]]
          exact mul_nonneg (by positivity) (peterssonNormSq_nonneg d k K f.extendCoeff)
      refine (((Finset.sum_le_sum fun α _ ↦ hterm α).trans_eq (by
        rw [← Finset.mul_sum]; congr 1
        exact Finset.sum_coe_sort (homogIndices d m) (fun α ↦
          ‖originPartialDeriv f.extendCoeff α‖ ^ 2 / ∏ i : Fin d, ((α i).factorial : ℝ)))).trans
        (mul_le_mul_of_nonneg_left hhom (by positivity))).trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring))

/-- Coordinate evaluation formula for `bergmanHomogJetOp`. -/
@[simp]
theorem bergmanHomogJetOp_apply (d k m K : ℕ) (Λ : ℝ) (f : BergmanJetSpace d k K)
    (α : {α : Fin d → ℕ // α ∈ homogIndices d m}) :
    (bergmanHomogJetOp d k m K Λ f).ofLp α =
      ((Λ ^ m : ℝ) : ℂ)⁻¹ * originPartialDeriv f.extendCoeff α.1 := by rfl

/-- **Exact Multivariate Operator Norm of `bergmanHomogJetOp`**:
`‖bergmanHomogJetOp d k m K Λ‖ = m! * √(C(m + k - 1, m)) / Λ^m`, attained on `z_0^m`. -/
theorem opNorm_bergmanHomogJetOp {d k m K : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hmK : m < K)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    ‖bergmanHomogJetOp d k m K Λ‖ =
      (m.factorial : ℝ) * Real.sqrt (Nat.choose (m + k - 1) m : ℝ) / Λ ^ m := by
  have hΛm : 0 < Λ ^ m := pow_pos hΛ m
  have hup : ‖bergmanHomogJetOp d k m K Λ‖ ≤
      (m.factorial : ℝ) * Real.sqrt (Nat.choose (m + k - 1) m : ℝ) / Λ ^ m := by
    rw [show (m.factorial : ℝ) * Real.sqrt (Nat.choose (m + k - 1) m : ℝ) / Λ ^ m =
        |Λ ^ m|⁻¹ * Real.sqrt ((m.factorial : ℝ) *
          ((((k - 1 + m).factorial : ℕ) : ℝ) / (((k - 1).factorial : ℕ) : ℝ))) by
      rw [abs_of_pos hΛm, factorial_mul_pochhammer_eq hk, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (Nat.cast_nonneg _), inv_mul_eq_div]]
    exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  let i₀ : Fin d := ⟨0, hd⟩; let α₀ : Fin d → ℕ := Pi.single i₀ m
  have hα₀_sum : ∑ i : Fin d, α₀ i = m := by simp [α₀]
  have hα₀_hom : α₀ ∈ homogIndices d m := mem_homogIndices_iff.mpr hα₀_sum
  have hα₀_ball : α₀ ∈ ballMultiIndices d K := mem_ballMultiIndices_iff.mpr (hα₀_sum ▸ hmK)
  have hα₀_fac : ∏ i : Fin d, ((α₀ i).factorial : ℝ) = (m.factorial : ℝ) := by
    rw [Finset.prod_eq_single i₀ (fun j _ hji ↦ by simp [α₀, Pi.single_eq_of_ne hji])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp [α₀]
  set e : BergmanJetSpace d k K := BergmanJetSpace.monomial d k K α₀
  have hval_sq : ‖bergmanHomogJetOp d k m K Λ e‖ ^ 2 =
      ((m.factorial : ℝ) * Real.sqrt (Nat.choose (m + k - 1) m : ℝ) / Λ ^ m) ^ 2 * ‖e‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨α₀, hα₀_hom⟩]
    · rw [bergmanHomogJetOp_apply, originPartialDeriv_def,
        BergmanJetSpace.extendCoeff_monomial hα₀_ball]
      simp only [↓reduceIte, mul_one, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hΛm.le, norm_prod, mul_pow, inv_pow]
      rw [Finset.prod_congr rfl fun _ _ ↦ Complex.norm_natCast _, hα₀_fac,
        BergmanJetSpace.norm_sq_monomial hα₀_ball]
      have hrel := derivOpNormSq_mul_ballMonomialNormSq k α₀
      rw [derivOpNormSq_def, hα₀_fac, hα₀_sum, factorial_mul_pochhammer_eq hk] at hrel
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), inv_mul_eq_div]
      field_simp [hΛm.ne']
      nlinarith [sq_pos_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos m))]
    · intro α _ hne
      rw [bergmanHomogJetOp_apply, originPartialDeriv_def,
        BergmanJetSpace.extendCoeff_monomial hα₀_ball]
      simp only [show α.1 ≠ α₀ from fun h ↦ hne (Subtype.ext h), ↓reduceIte, mul_zero,
        norm_zero, zero_pow two_ne_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  exact le_antisymm hup (le_of_sq_le_sq_nonneg (norm_nonneg _) (le_of_mul_le_mul_right
    (by rw [← hval_sq, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((bergmanHomogJetOp d k m K Λ).le_opNorm e) 2)
    (sq_pos_of_pos (norm_pos_iff.mpr (BergmanJetSpace.monomial_ne_zero hα₀_ball)))))

/-- Strict positivity `0 < ‖bergmanHomogJetOp d k m K Λ‖`. -/
theorem opNorm_bergmanHomogJetOp_pos {d k m K : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hmK : m < K)
    {Λ : ℝ} (hΛ : 0 < Λ) : 0 < ‖bergmanHomogJetOp d k m K Λ‖ := by
  rw [opNorm_bergmanHomogJetOp hd hk hmK hΛ]
  exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega))))) (pow_pos hΛ m)

/-- **Three True Analytic Upper Bounds on `‖bergmanHomogJetOp d k m K Λ‖`**: polynomial Bergman
bound, concentric-circle Cauchy bound (`0 < R < 1`), and optimal saddle-point bound (`1 ≤ m`). -/
theorem opNorm_bergmanHomogJetOp_analytic_bounds {d k m K : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hmK : m < K) {Λ : ℝ} (hΛ : 0 < Λ) :
    ‖bergmanHomogJetOp d k m K Λ‖ ≤
        (m.factorial : ℝ) * Real.sqrt ((1 + (m : ℝ)) ^ (k - 1)) / Λ ^ m ∧
      (∀ {R : ℝ}, 0 < R → R < 1 →
        ‖bergmanHomogJetOp d k m K Λ‖ ≤
          (m.factorial : ℝ) / (Λ ^ m * R ^ m * Real.sqrt ((1 - R ^ 2) ^ k))) ∧
      (1 ≤ m →
        ‖bergmanHomogJetOp d k m K Λ‖ ≤
          (m.factorial : ℝ) * Real.sqrt (saddleDerivFactor k m) / Λ ^ m) := by
  have hΛm : 0 < Λ ^ m := pow_pos hΛ m
  rw [opNorm_bergmanHomogJetOp hd hk hmK hΛ]
  refine ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (choose_add_sub_one_le_pow hk m)) (Nat.cast_nonneg _)) hΛm.le,
    fun {R} hR0 hR1 ↦ ?_, fun hm1 ↦ ?_⟩
  · have h1mR : 0 < 1 - R ^ 2 := by nlinarith
    have hsq := choose_add_sub_one_le_inv_circle hk m hR0 hR1
    rw [show (R ^ (2 * m) * (1 - R ^ 2) ^ k)⁻¹ =
        ((R ^ m * Real.sqrt ((1 - R ^ 2) ^ k))⁻¹) ^ 2 by
      rw [inv_pow, mul_pow, Real.sq_sqrt (pow_nonneg h1mR.le k), ← pow_mul, mul_comm m 2]] at hsq
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))) (Nat.cast_nonneg _))
      hΛm.le).trans_eq ?_
    have hRm : R ^ m ≠ 0 := (pow_pos hR0 m).ne'
    have hs : Real.sqrt ((1 - R ^ 2) ^ k) ≠ 0 := (Real.sqrt_pos.mpr (pow_pos h1mR k)).ne'
    field_simp [hΛm.ne', hRm, hs]
  · have h1 := derivOpNormSq_one_le_saddle hk hm1
    rw [derivOpNormSq_def, Fin.prod_univ_one, Fin.sum_univ_one,
      factorial_mul_pochhammer_eq hk] at h1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (le_of_mul_le_mul_left h1 (sq_pos_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos m)))))
      (Nat.cast_nonneg _)) hΛm.le

end PointEvalAndDerivativeOps

/-! ### Section 3: True Petersson-to-Serre–Tate Polydisc Jet Operator & `UnitaryPEL` Bridge -/

section PeterssonToSerreTateOperator

/-- Nonemptiness of `ballMultiIndices d K` whenever `1 ≤ K` (witnessed by `0`). -/
theorem ballMultiIndices_nonempty {d K : ℕ} (hK : 1 ≤ K) : (ballMultiIndices d K).Nonempty :=
  ⟨0, mem_ballMultiIndices_iff.mpr (by simp only [Pi.zero_apply, Finset.sum_const_zero]; omega)⟩

/-- Exact squared modewise Bergman-to-Serre–Tate metric ratio at multi-index `α`. -/
@[expose] def petToStModeRatio (k : ℕ) {d : ℕ} (rad w : Fin d → ℝ≥0ˣ) (lam : Fin d → ℂ)
    (α : Fin d → ℕ) : ℝ :=
  bergmanMonomialWeight (SerreTateJetSpace.radReal rad) (SerreTateJetSpace.wtReal w) α *
      (∏ i : Fin d, ‖lam i‖ ^ (2 * α i)) /
    ballMonomialNormSq k α

/-- Nonnegativity of `petToStModeRatio`. -/
theorem petToStModeRatio_nonneg (k : ℕ) {d : ℕ} (rad w : Fin d → ℝ≥0ˣ) (lam : Fin d → ℂ)
    (α : Fin d → ℕ) : 0 ≤ petToStModeRatio k rad w lam α :=
  div_nonneg (mul_nonneg (bergmanMonomialWeight_nonneg
      (fun i ↦ (SerreTateJetSpace.radReal_pos rad i).le) (SerreTateJetSpace.wtReal_pos w) α)
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)) (ballMonomialNormSq_pos k α).le

private def petToStMaxRatioSq (d k K_ord : ℕ) (rad w : Fin d → ℝ≥0ˣ) (lam : Fin d → ℂ) : ℝ :=
  if h : (ballMultiIndices d K_ord).Nonempty then
    (ballMultiIndices d K_ord).sup' h (petToStModeRatio k rad w lam)
  else 0

private lemma petToStMaxRatioSq_nonneg (d k K_ord : ℕ) (rad w : Fin d → ℝ≥0ˣ) (lam : Fin d → ℂ) :
    0 ≤ petToStMaxRatioSq d k K_ord rad w lam := by
  unfold petToStMaxRatioSq; split_ifs with h
  · obtain ⟨α, hα⟩ := h
    exact (petToStModeRatio_nonneg k rad w lam α).trans
      (Finset.le_sup' (petToStModeRatio k rad w lam) hα)
  · exact le_rfl

/-- **True Petersson-to-Serre–Tate Polydisc Jet Evaluation Operator `Φ_q`**: maps a weight-`k`
Bergman–Petersson section `f ∈ BergmanJetSpace d k K` to its rescaled order-`< K_ord` Serre–Tate
polydisc jet `diagScaleJet lam f.extendCoeff ∈ SerreTateJetSpace d K_ord rad w`. -/
def peterssonToSerreTateJetOp (d k K K_ord : ℕ) (hK : K_ord ≤ K)
    (rad w : Fin d → ℝ≥0ˣ) (lam : Fin d → ℂ) :
    BergmanJetSpace d k K →L[ℂ] SerreTateJetSpace d K_ord rad w :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun α ↦ diagScaleJet lam f.extendCoeff α.1⟩
      map_add' := fun f g ↦ by
        ext α; change diagScaleJet lam (f + g).extendCoeff α.1 =
          diagScaleJet lam f.extendCoeff α.1 + diagScaleJet lam g.extendCoeff α.1
        simp only [diagScaleJet_apply, BergmanJetSpace.extendCoeff_add]; ring
      map_smul' := fun a f ↦ by
        ext α
        change diagScaleJet lam (a • f).extendCoeff α.1 = a * diagScaleJet lam f.extendCoeff α.1
        simp only [diagScaleJet_apply, BergmanJetSpace.extendCoeff_smul]; ring }
    (Real.sqrt (petToStMaxRatioSq d k K_ord rad w lam))
    (fun f ↦ le_of_sq_le_sq_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by
      rw [mul_pow, Real.sq_sqrt (petToStMaxRatioSq_nonneg d k K_ord rad w lam),
        SerreTateJetSpace.norm_sq_eq_serreTateJetNormSq,
        BergmanJetSpace.norm_sq_eq_peterssonNormSq, serreTateJetNormSq_def, peterssonNormSq_def,
        Finset.mul_sum]
      have hsub : jetIndexSet (Fin d) K_ord ⊆ ballMultiIndices d K := fun α hα ↦
        mem_ballMultiIndices_iff.mpr (lt_of_lt_of_le (mem_ballMultiIndices_iff.mp hα) hK)
      refine (Finset.sum_le_sum fun α hα ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ ↦
          mul_nonneg (petToStMaxRatioSq_nonneg d k K_ord rad w lam)
            (mul_nonneg (ballMonomialNormSq_pos k β).le (sq_nonneg _)))
      have hle_sup : petToStModeRatio k rad w lam α ≤ petToStMaxRatioSq d k K_ord rad w lam := by
        unfold petToStMaxRatioSq; simp only [show (ballMultiIndices d K_ord).Nonempty from ⟨α, hα⟩,
          ↓reduceDIte]
        exact Finset.le_sup' (petToStModeRatio k rad w lam) hα
      rw [SerreTateJetSpace.extendCoeff_of_mem _ hα]
      change bergmanMonomialWeight (SerreTateJetSpace.radReal rad) (SerreTateJetSpace.wtReal w) α *
          ‖diagScaleJet lam f.extendCoeff α‖ ^ 2 ≤ _
      rw [diagScaleJet_apply, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow,
        Finset.prod_congr rfl fun _ _ ↦ by rw [norm_pow, ← pow_mul, mul_comm]]
      have hw_pos : 0 < ballMonomialNormSq k α := ballMonomialNormSq_pos k α
      rw [show bergmanMonomialWeight (SerreTateJetSpace.radReal rad) (SerreTateJetSpace.wtReal w)
            α * ((∏ i : Fin d, ‖lam i‖ ^ (2 * α i)) * ‖f.extendCoeff α‖ ^ 2) =
          petToStModeRatio k rad w lam α * (ballMonomialNormSq k α * ‖f.extendCoeff α‖ ^ 2) by
        rw [petToStModeRatio]; field_simp [hw_pos.ne']]
      exact mul_le_mul_of_nonneg_right hle_sup (mul_nonneg hw_pos.le (sq_nonneg _))))

/-- Coefficient evaluation formula for `peterssonToSerreTateJetOp`. -/
@[simp]
theorem peterssonToSerreTateJetOp_coeff (d k K K_ord : ℕ) (hK : K_ord ≤ K)
    (rad w : Fin d → ℝ≥0ˣ) (lam : Fin d → ℂ) (f : BergmanJetSpace d k K)
    (α : {α : Fin d → ℕ // α ∈ jetIndexSet (Fin d) K_ord}) :
    (peterssonToSerreTateJetOp d k K K_ord hK rad w lam f).coeff α =
      diagScaleJet lam f.extendCoeff α.1 := by rfl

/-- **Exact Squared Operator Norm Formula for `peterssonToSerreTateJetOp`**: for `1 ≤ K_ord ≤ K`,
`‖Φ_q‖² = sup_{α ∈ ballMultiIndices d K_ord} petToStModeRatio k rad w lam α`. -/
theorem opNorm_peterssonToSerreTateJetOp_sq_eq_sup {d k K K_ord : ℕ} (hK1 : 1 ≤ K_ord)
    (hK : K_ord ≤ K) (rad w : Fin d → ℝ≥0ˣ) (lam : Fin d → ℂ) :
    ‖peterssonToSerreTateJetOp d k K K_ord hK rad w lam‖ ^ 2 =
      (ballMultiIndices d K_ord).sup' (ballMultiIndices_nonempty hK1)
        (petToStModeRatio k rad w lam) := by
  have hne : (ballMultiIndices d K_ord).Nonempty := ballMultiIndices_nonempty hK1
  have hup : ‖peterssonToSerreTateJetOp d k K K_ord hK rad w lam‖ ^ 2 ≤
      (ballMultiIndices d K_ord).sup' hne (petToStModeRatio k rad w lam) := by
    have hnorm : ‖peterssonToSerreTateJetOp d k K K_ord hK rad w lam‖ ≤
        Real.sqrt (petToStMaxRatioSq d k K_ord rad w lam) :=
      LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [Real.sq_sqrt (petToStMaxRatioSq_nonneg d k K_ord rad w lam)] at hsq
    exact hsq.trans_eq (by unfold petToStMaxRatioSq; simp only [hne, ↓reduceDIte])
  refine le_antisymm hup (Finset.sup'_le hne _ fun α hα ↦ ?_)
  have hαK : α ∈ ballMultiIndices d K :=
    mem_ballMultiIndices_iff.mpr (lt_of_lt_of_le (mem_ballMultiIndices_iff.mp hα) hK)
  set e : BergmanJetSpace d k K := BergmanJetSpace.monomial d k K α
  have hval_sq : ‖peterssonToSerreTateJetOp d k K K_ord hK rad w lam e‖ ^ 2 =
      petToStModeRatio k rad w lam α * ‖e‖ ^ 2 := by
    rw [SerreTateJetSpace.norm_sq_eq_serreTateJetNormSq, serreTateJetNormSq_def,
      BergmanJetSpace.norm_sq_monomial hαK, Finset.sum_eq_single α]
    · rw [SerreTateJetSpace.extendCoeff_of_mem _ hα, peterssonToSerreTateJetOp_coeff,
        diagScaleJet_apply, BergmanJetSpace.extendCoeff_monomial hαK]
      simp only [↓reduceIte, mul_one, norm_prod]
      rw [← Finset.prod_pow,
        Finset.prod_congr rfl fun _ _ ↦ by rw [norm_pow, ← pow_mul, mul_comm], petToStModeRatio]
      field_simp [(ballMonomialNormSq_pos k α).ne']
    · intro β hβ hβα
      rw [SerreTateJetSpace.extendCoeff_of_mem _ hβ, peterssonToSerreTateJetOp_coeff,
        diagScaleJet_apply, BergmanJetSpace.extendCoeff_monomial hαK]
      simp only [hβα, ↓reduceIte, mul_zero, norm_zero, zero_pow two_ne_zero]
    · exact fun h ↦ absurd hα h
  exact le_of_mul_le_mul_right (by
    rw [← hval_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((peterssonToSerreTateJetOp d k K K_ord hK rad w lam).le_opNorm e) 2)
    (sq_pos_of_pos (norm_pos_iff.mpr (BergmanJetSpace.monomial_ne_zero hαK)))

/-- Strict positivity `0 < ‖peterssonToSerreTateJetOp d k K K_ord hK rad w lam‖` (`1 ≤ K_ord ≤ K`).
-/
theorem opNorm_peterssonToSerreTateJetOp_pos {d k K K_ord : ℕ} (hK1 : 1 ≤ K_ord)
    (hK : K_ord ≤ K) (rad w : Fin d → ℝ≥0ˣ) (lam : Fin d → ℂ) :
    0 < ‖peterssonToSerreTateJetOp d k K K_ord hK rad w lam‖ := by
  have hpos0 : 0 < petToStModeRatio k rad w lam 0 := by
    rw [petToStModeRatio, bergmanMonomialWeight_def]
    simp only [Pi.zero_apply, mul_zero, zero_add, Nat.cast_zero, pow_zero, Finset.prod_const_one,
      mul_one]
    exact div_pos (Finset.prod_pos fun i _ ↦ div_pos (pow_pos (SerreTateJetSpace.radReal_pos rad i)
      2) (SerreTateJetSpace.wtReal_pos w i)) (ballMonomialNormSq_pos k 0)
  have hsq : 0 < ‖peterssonToSerreTateJetOp d k K K_ord hK rad w lam‖ ^ 2 := by
    rw [opNorm_peterssonToSerreTateJetOp_sq_eq_sup hK1 hK]
    exact hpos0.trans_le (Finset.le_sup' (petToStModeRatio k rad w lam)
      (mem_ballMultiIndices_iff.mpr (by simp only [Pi.zero_apply, Finset.sum_const_zero]; omega)))
  nlinarith [norm_nonneg (peterssonToSerreTateJetOp d k K K_ord hK rad w lam)]

/-- **True Analytic Bergman Reproducing-Kernel Polydisc Operator Norm Bound**: whenever `1 ≤ k`,
`1 ≤ K_ord ≤ K`, `1 ≤ wtReal w i`, and `z_rad := fun i ↦ lam i * rad_i` lies in `B_d`, bounds the
Hilbert–Schmidt sum, `‖Φ_q‖^2`, and `log ‖Φ_q‖` via the unitary ball Bergman kernel. -/
theorem opNorm_peterssonToSerreTateJetOp_le_bergmanKernel {d k K K_ord : ℕ}
    (hk : 1 ≤ k) (hK1 : 1 ≤ K_ord) (hK : K_ord ≤ K)
    (rad w : Fin d → ℝ≥0ˣ) (hw1 : ∀ i, 1 ≤ SerreTateJetSpace.wtReal w i) (lam : Fin d → ℂ)
    (hball : InUnitBall (fun i : Fin d ↦ lam i * (SerreTateJetSpace.radReal rad i : ℂ))) :
    let zRad : Fin d → ℂ := fun i ↦ lam i * (SerreTateJetSpace.radReal rad i : ℂ)
    (∑ α ∈ ballMultiIndices d K_ord, petToStModeRatio k rad w lam α ≤
        (∏ i : Fin d, SerreTateJetSpace.radReal rad i ^ 2) *
          truncatedBallKernelDiag d k K_ord zRad) ∧
      (‖peterssonToSerreTateJetOp d k K K_ord hK rad w lam‖ ^ 2 ≤
        (∏ i : Fin d, SerreTateJetSpace.radReal rad i ^ 2) *
          ballBergmanKernelDiag k zRad) ∧
      Real.log ‖peterssonToSerreTateJetOp d k K K_ord hK rad w lam‖ ≤
        (∑ i : Fin d, Real.log (SerreTateJetSpace.radReal rad i)) +
          ((k : ℝ) / 2) * (ballBergmanPotential zRad - 1) := by
  dsimp only
  set zRad : Fin d → ℂ := fun i ↦ lam i * (SerreTateJetSpace.radReal rad i : ℂ)
  have hwt_le : ∀ α : Fin d → ℕ,
      bergmanMonomialWeight (SerreTateJetSpace.radReal rad) (SerreTateJetSpace.wtReal w) α ≤
        (∏ i : Fin d, SerreTateJetSpace.radReal rad i ^ 2) *
          (∏ i : Fin d, SerreTateJetSpace.radReal rad i ^ (2 * α i)) := fun α ↦ by
    rw [bergmanMonomialWeight_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (pow_nonneg
        (SerreTateJetSpace.radReal_pos rad i).le _)
        (by linarith [Nat.cast_nonneg (α := ℝ) (α i), hw1 i])) fun i _ ↦ ?_
    rw [← pow_add, add_comm 2 (2 * α i)]
    exact div_le_self (pow_nonneg (SerreTateJetSpace.radReal_pos rad i).le _)
      (by linarith [Nat.cast_nonneg (α := ℝ) (α i), hw1 i])
  have hhs : ∑ α ∈ ballMultiIndices d K_ord, petToStModeRatio k rad w lam α ≤
      (∏ i : Fin d, SerreTateJetSpace.radReal rad i ^ 2) *
        truncatedBallKernelDiag d k K_ord zRad := by
    rw [truncatedBallKernelDiag_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    have hzpow : (∏ i : Fin d, SerreTateJetSpace.radReal rad i ^ (2 * α i)) *
        (∏ i : Fin d, ‖lam i‖ ^ (2 * α i)) = ∏ i : Fin d, ‖zRad i‖ ^ (2 * α i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        dsimp only [zRad]
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (SerreTateJetSpace.radReal_pos rad i).le, mul_pow, mul_comm]
    rw [petToStModeRatio, div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hwt_le α)
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _))
      (inv_nonneg.mpr (ballMonomialNormSq_pos k α).le)).trans_eq ?_
    rw [← hzpow]; ring
  have hop_sq : ‖peterssonToSerreTateJetOp d k K K_ord hK rad w lam‖ ^ 2 ≤
      (∏ i : Fin d, SerreTateJetSpace.radReal rad i ^ 2) * ballBergmanKernelDiag k zRad := by
    rw [opNorm_peterssonToSerreTateJetOp_sq_eq_sup hK1 hK]
    exact ((Finset.sup'_le _ _ fun α hα ↦ Finset.single_le_sum (f := petToStModeRatio k rad w lam)
      (fun β _ ↦ petToStModeRatio_nonneg k rad w lam β) hα).trans hhs).trans
      (mul_le_mul_of_nonneg_left (truncatedBallKernelDiag_le_ballBergmanKernelDiag hk K_ord hball)
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
  refine ⟨hhs, hop_sq, ?_⟩
  have hlog := Real.log_le_log
    (sq_pos_of_pos (opNorm_peterssonToSerreTateJetOp_pos hK1 hK rad w lam)) hop_sq
  have hprod_pos : 0 < ∏ i : Fin d, SerreTateJetSpace.radReal rad i ^ 2 :=
    Finset.prod_pos fun i _ ↦ sq_pos_of_pos (SerreTateJetSpace.radReal_pos rad i)
  rw [Real.log_pow, Real.log_mul hprod_pos.ne'
      (lt_of_lt_of_le zero_lt_one (one_le_ballBergmanKernelDiag k hball)).ne',
    Real.log_prod fun i _ ↦ (sq_pos_of_pos (SerreTateJetSpace.radReal_pos rad i)).ne',
    ballBergmanKernelDiag_def, Real.log_inv, Real.log_pow,
    show ∑ i : Fin d, Real.log (SerreTateJetSpace.radReal rad i ^ 2) =
      2 * ∑ i : Fin d, Real.log (SerreTateJetSpace.radReal rad i) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.log_pow]; norm_num]
    at hlog
  rw [ballBergmanPotential_def]; norm_num at hlog; linarith

/-- **Unitary Torus Invariance of `‖peterssonToSerreTateJetOp‖`**: coordinatewise unitary phases
`‖u i‖ = 1` leave `‖Φ_q‖` invariant. -/
theorem opNorm_peterssonToSerreTateJetOp_torus_invariant {d k K K_ord : ℕ}
    (hK1 : 1 ≤ K_ord) (hK : K_ord ≤ K) (rad w : Fin d → ℝ≥0ˣ) (lam u : Fin d → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) :
    ‖peterssonToSerreTateJetOp d k K K_ord hK rad w (fun i ↦ u i * lam i)‖ =
      ‖peterssonToSerreTateJetOp d k K K_ord hK rad w lam‖ := by
  have hsq : ‖peterssonToSerreTateJetOp d k K K_ord hK rad w (fun i ↦ u i * lam i)‖ ^ 2 =
      ‖peterssonToSerreTateJetOp d k K K_ord hK rad w lam‖ ^ 2 := by
    rw [opNorm_peterssonToSerreTateJetOp_sq_eq_sup hK1 hK,
      opNorm_peterssonToSerreTateJetOp_sq_eq_sup hK1 hK]
    exact Finset.sup'_congr (ballMultiIndices_nonempty hK1) rfl fun α _ ↦ by
      rw [petToStModeRatio, petToStModeRatio]; congr 2
      exact Finset.prod_congr rfl fun i _ ↦ by rw [norm_mul, hu i, one_mul]
  exact le_antisymm (le_of_sq_le_sq_nonneg (norm_nonneg _) hsq.le)
    (le_of_sq_le_sq_nonneg (norm_nonneg _) hsq.ge)

/-- **Bounded Diagonal-Scaling Distortion of `‖peterssonToSerreTateJetOp‖`**: if `0 < m ≤ 1 ≤ M`
and `m ≤ ‖lam i‖ ≤ M`, then `m^(K_ord - 1) * ‖Φ(1)‖ ≤ ‖Φ(lam)‖ ≤ M^(K_ord - 1) * ‖Φ(1)‖`. -/
theorem opNorm_peterssonToSerreTateJetOp_diagScale_distortion {d k K K_ord : ℕ}
    (hK1 : 1 ≤ K_ord) (hK : K_ord ≤ K) (rad w : Fin d → ℝ≥0ˣ) {lam : Fin d → ℂ}
    {m M : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (h1M : 1 ≤ M)
    (hlam : ∀ i, m ≤ ‖lam i‖ ∧ ‖lam i‖ ≤ M) :
    m ^ (K_ord - 1) * ‖peterssonToSerreTateJetOp d k K K_ord hK rad w (fun _ ↦ 1)‖ ≤
        ‖peterssonToSerreTateJetOp d k K K_ord hK rad w lam‖ ∧
      ‖peterssonToSerreTateJetOp d k K K_ord hK rad w lam‖ ≤
        M ^ (K_ord - 1) * ‖peterssonToSerreTateJetOp d k K K_ord hK rad w (fun _ ↦ 1)‖ := by
  have hmode : ∀ α ∈ ballMultiIndices d K_ord,
      m ^ (2 * (K_ord - 1)) * petToStModeRatio k rad w (fun _ ↦ 1) α ≤
          petToStModeRatio k rad w lam α ∧
        petToStModeRatio k rad w lam α ≤
          M ^ (2 * (K_ord - 1)) * petToStModeRatio k rad w (fun _ ↦ 1) α := fun α hα ↦ by
    have hdeg : ∑ i : Fin d, α i ≤ K_ord - 1 := by
      have := mem_ballMultiIndices_iff.mp hα; omega
    have hlo_p : m ^ (2 * (K_ord - 1)) ≤ ∏ i : Fin d, ‖lam i‖ ^ (2 * α i) :=
      ((pow_le_pow_of_le_one hm0.le hm1 (Nat.mul_le_mul_left 2 hdeg)).trans_eq
        (by rw [Finset.mul_sum, Finset.prod_pow_eq_pow_sum])).trans
        (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg hm0.le _) fun i _ ↦
          pow_le_pow_left₀ hm0.le (hlam i).1 _)
    have hhi_p : ∏ i : Fin d, ‖lam i‖ ^ (2 * α i) ≤ M ^ (2 * (K_ord - 1)) :=
      ((Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hlam i).2 _).trans_eq
        (by rw [Finset.mul_sum, Finset.prod_pow_eq_pow_sum])).trans
        (pow_le_pow_right₀ h1M (Nat.mul_le_mul_left 2 hdeg))
    have hbase_nn : 0 ≤ bergmanMonomialWeight (SerreTateJetSpace.radReal rad)
        (SerreTateJetSpace.wtReal w) α / ballMonomialNormSq k α :=
      div_nonneg (bergmanMonomialWeight_nonneg (fun i ↦ (SerreTateJetSpace.radReal_pos rad i).le)
        (SerreTateJetSpace.wtReal_pos w) α) (ballMonomialNormSq_pos k α).le
    rw [show petToStModeRatio k rad w (fun _ ↦ 1) α =
        bergmanMonomialWeight (SerreTateJetSpace.radReal rad)
          (SerreTateJetSpace.wtReal w) α / ballMonomialNormSq k α by simp [petToStModeRatio],
      petToStModeRatio, mul_div_right_comm]
    exact ⟨by nlinarith, by nlinarith⟩
  have hne : (ballMultiIndices d K_ord).Nonempty := ballMultiIndices_nonempty hK1
  refine ⟨le_of_sq_le_sq_nonneg (norm_nonneg _) ?_,
    le_of_sq_le_sq_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (norm_nonneg _)) ?_⟩
  · rw [mul_pow, ← pow_mul, mul_comm (K_ord - 1) 2,
      opNorm_peterssonToSerreTateJetOp_sq_eq_sup hK1 hK,
      opNorm_peterssonToSerreTateJetOp_sq_eq_sup hK1 hK]
    have hmp : 0 < m ^ (2 * (K_ord - 1)) := pow_pos hm0 _
    have hsup : (ballMultiIndices d K_ord).sup' hne (petToStModeRatio k rad w (fun _ ↦ 1)) ≤
        (m ^ (2 * (K_ord - 1)))⁻¹ *
          (ballMultiIndices d K_ord).sup' hne (petToStModeRatio k rad w lam) :=
      Finset.sup'_le hne _ fun α hα ↦ by
        have h3 := mul_le_mul_of_nonneg_left
          ((hmode α hα).1.trans (Finset.le_sup' (petToStModeRatio k rad w lam) hα))
          (inv_nonneg.mpr hmp.le)
        rwa [inv_mul_cancel_left₀ hmp.ne'] at h3
    have hmul := mul_le_mul_of_nonneg_left hsup hmp.le; rwa [mul_inv_cancel_left₀ hmp.ne'] at hmul
  · rw [mul_pow, ← pow_mul, mul_comm (K_ord - 1) 2,
      opNorm_peterssonToSerreTateJetOp_sq_eq_sup hK1 hK,
      opNorm_peterssonToSerreTateJetOp_sq_eq_sup hK1 hK]
    exact Finset.sup'_le hne _ fun α hα ↦ (hmode α hα).2.trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (petToStModeRatio k rad w (fun _ ↦ 1)) hα) (pow_nonneg (by linarith) _))


/-- Standard signature-`(1, d)` diagonal Hermitian form `diag(1, -1, ..., -1)` on `ℂ^(d + 1)`. -/
@[expose] def stdPelHermitian (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.diagonal (Fin.cons (1 : ℂ) fun _ : Fin d ↦ (-1 : ℂ))


end PeterssonToSerreTateOperator

/-! ### Section 4: `CauchyDerivativeBound` Polydisc Log-Norm Bridge and Sharpness -/

section CauchyBridgeAndSharpness

/-- **Bergman Binomial Log-Excess Bounded by `cauchyTaylorRemainder`**:
`log C(K_ord + k - 1, K_ord) / (2 * R_ten) ≤ ((k - 1) / 2) * cauchyTaylorRemainder`. -/
theorem log_choose_add_sub_one_div_le_cauchy.{u}
    {K_f E : Type u} [Field K_f] [Field E] [NumberField E] [Algebra ℚ K_f]
    (ιK : K_f →ₐ[ℚ] E) {k R_ten : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R_ten) (K_ord : ℕ)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1) :
    Real.log (Nat.choose (K_ord + k - 1) K_ord : ℝ) / (2 * (R_ten : ℝ)) ≤
      (((k - 1 : ℕ) : ℝ) / 2) * cauchyTaylorRemainder ιK R_ten K_ord ν rad := by
  have hlog : Real.log (Nat.choose (K_ord + k - 1) K_ord : ℝ) ≤
      ((k - 1 : ℕ) : ℝ) * Real.log (1 + (K_ord : ℝ)) :=
    (Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (choose_add_sub_one_le_pow hk K_ord)).trans_eq (Real.log_pow _ _)
  calc Real.log (Nat.choose (K_ord + k - 1) K_ord : ℝ) / (2 * (R_ten : ℝ))
      ≤ (((k - 1 : ℕ) : ℝ) * (1 + Real.log (1 + (K_ord : ℝ)))) / (2 * (R_ten : ℝ)) :=
        div_le_div_of_nonneg_right
          (hlog.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))) (by positivity)
    _ = (((k - 1 : ℕ) : ℝ) / 2) * ((1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ)) := by ring
    _ ≤ (((k - 1 : ℕ) : ℝ) / 2) * cauchyTaylorRemainder ιK R_ten K_ord ν rad :=
        mul_le_mul_of_nonneg_left (one_add_log_div_le_cauchyRemainder ιK hR hν_pos hrad)
          (by positivity)

/-- **Logarithmic Bergman-Jet Operator Norm Upper Bound via `cauchyTaylorRemainder`**:
`log ‖bergmanHomogJetOp‖ / R_ten ≤ (log(K_ord!) - K_ord log Λ) / R_ten + ((k - 1) / 2) *
cauchyTaylorRemainder`. -/
theorem log_opNorm_bergmanHomogJetOp_div_le_cauchy.{u}
    {K_f E : Type u} [Field K_f] [Field E] [NumberField E] [Algebra ℚ K_f]
    (ιK : K_f →ₐ[ℚ] E) {d k K_ord K R_ten : ℕ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hKord : K_ord < K) (hR : 1 ≤ R_ten)
    {Λ : ℝ} (hΛ : 0 < Λ)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1) :
    Real.log ‖bergmanHomogJetOp d k K_ord K Λ‖ / (R_ten : ℝ) =
        (Real.log (K_ord.factorial : ℝ) - (K_ord : ℝ) * Real.log Λ) / (R_ten : ℝ) +
          Real.log (Nat.choose (K_ord + k - 1) K_ord : ℝ) / (2 * (R_ten : ℝ)) ∧
      Real.log ‖bergmanHomogJetOp d k K_ord K Λ‖ / (R_ten : ℝ) ≤
        (Real.log (K_ord.factorial : ℝ) - (K_ord : ℝ) * Real.log Λ) / (R_ten : ℝ) +
          (((k - 1 : ℕ) : ℝ) / 2) * cauchyTaylorRemainder ιK R_ten K_ord ν rad := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hfac : (0 : ℝ) < (K_ord.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K_ord)
  have hch : (0 : ℝ) < (Nat.choose (K_ord + k - 1) K_ord : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have heq : Real.log ‖bergmanHomogJetOp d k K_ord K Λ‖ / (R_ten : ℝ) =
      (Real.log (K_ord.factorial : ℝ) - (K_ord : ℝ) * Real.log Λ) / (R_ten : ℝ) +
        Real.log (Nat.choose (K_ord + k - 1) K_ord : ℝ) / (2 * (R_ten : ℝ)) := by
    rw [opNorm_bergmanHomogJetOp hd hk hKord hΛ,
      Real.log_div (mul_pos hfac (Real.sqrt_pos.mpr hch)).ne' (pow_pos hΛ K_ord).ne',
      Real.log_mul hfac.ne' (Real.sqrt_pos.mpr hch).ne', Real.log_sqrt hch.le, Real.log_pow]
    field_simp [hR_pos.ne']; ring
  refine ⟨heq, ?_⟩
  rw [heq]; linarith [log_choose_add_sub_one_div_le_cauchy ιK hk hR K_ord hν_pos hrad]

/-- **Sharpness 1 (Necessity of Compact Ball Separation `ρ < 1`)**: dropping compact-ball
separation allows `‖bergmanPointEvalOp 1 1 K z‖` to exceed any real threshold `B : ℝ` on `B_1`. -/
theorem sharpness_bergmanPointEvalOp_unbounded_near_boundary (B : ℝ) :
    ∃ (K : ℕ) (z : Fin 1 → ℂ), InUnitBall z ∧ B < ‖bergmanPointEvalOp 1 1 K z‖ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (B ^ 2))
  set M : ℕ := 2 * (N + 1); set K : ℕ := 2 * M
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_le : (1 : ℝ) / (K : ℝ) ≤ 1 :=
    (div_le_one hK_pos).mpr (by exact_mod_cast (show 1 ≤ K by omega))
  let z : Fin 1 → ℂ := fun _ ↦ ((Real.sqrt (1 - (1 : ℝ) / (K : ℝ)) : ℝ) : ℂ)
  have hz_norm : ballNormSq z = 1 - (1 : ℝ) / (K : ℝ) := by
    rw [ballNormSq_def, Fin.sum_univ_one]
    simp only [z, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (sub_nonneg.mpr hinv_le)]
  refine ⟨K, z, by change ballNormSq z < 1; rw [hz_norm]; linarith [div_pos one_pos hK_pos], ?_⟩
  rw [opNorm_bergmanPointEvalOp, truncatedBallKernelDiag_eq_sum_choose le_rfl K z, hz_norm,
    Finset.sum_congr rfl (g := fun m ↦ (1 - (1 : ℝ) / (K : ℝ)) ^ m) fun _ _ ↦ by simp]
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m ↦ (1 - (1 : ℝ) / (K : ℝ)) ^ m)
    (Finset.range_mono (by omega : M ≤ K)) fun m _ _ ↦ pow_nonneg (sub_nonneg.mpr hinv_le) m
  have hsum_half := Finset.sum_le_sum fun m (hm : m ∈ Finset.range M) ↦ show
      (1 / 2 : ℝ) ≤ (1 - (1 : ℝ) / (K : ℝ)) ^ m by
    have hm_le : (m : ℝ) / (K : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hK_pos zero_lt_two]
      exact_mod_cast (show m * 2 ≤ 1 * K by have := Finset.mem_range.mp hm; omega)
    have hbern := one_add_mul_le_pow (a := -((1 : ℝ) / (K : ℝ))) (by linarith) m
    rw [show 1 + (m : ℝ) * -((1 : ℝ) / (K : ℝ)) = 1 - (m : ℝ) / (K : ℝ) by ring,
      show 1 + -((1 : ℝ) / (K : ℝ)) = 1 - (1 : ℝ) / (K : ℝ) by ring] at hbern; linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show (M : ℝ) * (1 / 2 : ℝ) = ((N + 1 : ℕ) : ℝ) by dsimp only [M]; push_cast; ring] at hsum_half
  have hB2_lt : B ^ 2 < ∑ m ∈ Finset.range K, (1 - (1 : ℝ) / (K : ℝ)) ^ m := by
    have h1 : B ^ 2 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have h2 : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  by_cases hB0 : B < 0
  · exact lt_of_lt_of_le hB0 (Real.sqrt_nonneg _)
  · push Not at hB0; simpa [Real.sqrt_sq hB0] using Real.sqrt_lt_sqrt (sq_nonneg B) hB2_lt

-- Concrete `0`-binder sharpness witness (necessity of ball-polydisc embedding `∑ rad_i^2 < 1`):
-- dropping the unit-ball embedding (`rad = ![2]` in `d = 1`, `k = 1`, `K = K_ord = 2`, `w = 1`,
-- `lam = 1`) yields `‖peterssonToSerreTateJetOp‖^2 = 8 > 1`.
private example :
    let rad : Fin 1 → ℝ≥0ˣ := fun _ ↦ Units.mk0 (2 : ℝ≥0) (by norm_num)
    let w : Fin 1 → ℝ≥0ˣ := fun _ ↦ 1
    ‖peterssonToSerreTateJetOp 1 1 2 2 le_rfl rad w (fun _ ↦ 1)‖ ^ 2 = 8 ∧
      1 < ‖peterssonToSerreTateJetOp 1 1 2 2 le_rfl rad w (fun _ ↦ 1)‖ := by
  dsimp only
  set rad : Fin 1 → ℝ≥0ˣ := fun _ ↦ Units.mk0 (2 : ℝ≥0) (by norm_num)
  set w : Fin 1 → ℝ≥0ˣ := fun _ ↦ 1
  have hsq : ‖peterssonToSerreTateJetOp 1 1 2 2 le_rfl rad w (fun _ ↦ 1)‖ ^ 2 = 8 := by
    rw [opNorm_peterssonToSerreTateJetOp_sq_eq_sup (by decide) le_rfl]
    refine le_antisymm (Finset.sup'_le _ _ fun α hα ↦ ?_) ?_
    · have hlt : α 0 < 2 := by simpa [mem_ballMultiIndices_iff] using hα
      rw [petToStModeRatio, bergmanMonomialWeight_def, ballMonomialNormSq_def]
      rcases (show α 0 = 0 ∨ α 0 = 1 by omega) with h | h <;>
        (simp [SerreTateJetSpace.radReal, SerreTateJetSpace.wtReal, rad, w, h]; norm_num)
    · have hval : petToStModeRatio 1 rad w (fun _ ↦ 1) (fun _ : Fin 1 ↦ 1) = 8 := by
        rw [petToStModeRatio, bergmanMonomialWeight_def, ballMonomialNormSq_def]
        simp [SerreTateJetSpace.radReal, SerreTateJetSpace.wtReal, rad, w]; norm_num
      linarith [Finset.le_sup' (petToStModeRatio 1 rad w (fun _ ↦ 1))
        (mem_ballMultiIndices_iff.mpr (by simp : (∑ _ : Fin 1, (1 : ℕ)) < 2))]
  exact ⟨hsq, by
    nlinarith [norm_nonneg (peterssonToSerreTateJetOp 1 1 2 2 le_rfl rad w (fun _ ↦ 1))]⟩

/-- **Sharpness 3 (Necessity of the Bergman Curvature Factor `√C(m + k - 1, m)`)**: for `2 ≤ k`
and `1 ≤ m < K`, `m! / Λ^m < ‖bergmanHomogJetOp d k m K Λ‖`. -/
theorem sharpness_bergmanHomogJetOp_exceeds_factorial_without_bergman {d k m K : ℕ}
    (hd : 1 ≤ d) (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmK : m < K) {Λ : ℝ} (hΛ : 0 < Λ) :
    (m.factorial : ℝ) / Λ ^ m < ‖bergmanHomogJetOp d k m K Λ‖ := by
  rw [opNorm_bergmanHomogJetOp hd (by omega) hmK hΛ]
  have hch_gt1 : (1 : ℝ) < (Nat.choose (m + k - 1) m : ℝ) := by
    have hmono := Nat.choose_le_choose m (show m + 1 ≤ m + k - 1 by omega)
    rw [← Nat.choose_symm (by omega : m ≤ m + 1), Nat.add_sub_cancel_left,
      Nat.choose_one_right] at hmono
    exact_mod_cast (show 1 < Nat.choose (m + k - 1) m by omega)
  have hsqrt : 1 < Real.sqrt (Nat.choose (m + k - 1) m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hch_gt1
  exact div_lt_div_of_pos_right
    (lt_mul_of_one_lt_right (Nat.cast_pos.mpr (Nat.factorial_pos m)) hsqrt) (pow_pos hΛ m)


end CauchyBridgeAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BergmanOperatorNorm
