/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.AnisotropicBasis.HermitePoly
public import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Difference-Stencil Moment Consistency, Homothety Scaling, and Error Indicators

Graded polynomial moment consistency and convergence theory for two-dimensional meshfree difference
stencils and local anisotropic basis functions on `ℝ²`.

## Main definitions

* `PaperLib.NumericalAnalysis.BivPosMultiIndex`: graded bivariate positive multi-indices
  `(xDeg, yDeg)` with `1 ≤ xDeg + yDeg ≤ p`, cardinality `bivPosMultiIndexSize p`, lift
  `bivPosMultiIndexLift`, bijection `bivPosMultiIndexEquiv`, and `bivIdxDx`..`bivIdxDyy`.
* `PaperLib.NumericalAnalysis.scaledTaylorMonomial`, `PaperLib.NumericalAnalysis.bivToMultiIndex`:
  scaled bivariate Taylor monomials and conversion to `RadialBasis.MultiIndex 2 m`.
* `PaperLib.NumericalAnalysis.diffMomentMatrix`,
  `PaperLib.NumericalAnalysis.anisotropicStencilBasis`,
  `PaperLib.NumericalAnalysis.diffStencilWeights`, `PaperLib.NumericalAnalysis.diffStencilOp`:
  moment matrices, anisotropic Wendland--Hermite basis, solved weights, and discrete operators.
* `PaperLib.NumericalAnalysis.embeddedDiffIndicator`: two-order error indicator
  $|L_{\mathrm{high}} - L_{\mathrm{low}}|$.
* `PaperLib.NumericalAnalysis.labfmSixPointStencil`,
  `PaperLib.NumericalAnalysis.labfmSixPointBasis`, `PaperLib.NumericalAnalysis.labfmMomentMatrix`:
  six-point unit-circle stencil for $p = 2$.

## Main results

* `PaperLib.NumericalAnalysis.card_bivPosMultiIndex`,
  `PaperLib.NumericalAnalysis.mvPolynomial_sub_eval_eq_sum_scaledTaylorMonomial`,
  `PaperLib.NumericalAnalysis.taylorPolyWithin_eq_add_sum_scaledTaylorMonomial`,
  `PaperLib.NumericalAnalysis.laplacian_eval_mvPolynomial`: enumeration, Taylor expansion, and `Δ`.
* `PaperLib.NumericalAnalysis.bivPosMultiIndexSize_le_card_erase_of_isUnit`,
  `PaperLib.NumericalAnalysis.bivPosMultiIndexSize_le_card_active_of_isUnit`,
  `PaperLib.NumericalAnalysis.diffStencilWeights_smul_invariant`: rank bounds and window invariance.
* `PaperLib.NumericalAnalysis.diffStencilOp_eq_of_mvPolynomial`,
  `PaperLib.NumericalAnalysis.diffStencilWeights_homothety`,
  `PaperLib.NumericalAnalysis.abs_diffStencilOp_sub_le_of_contDiffOn`,
  `PaperLib.NumericalAnalysis.abs_diffStencilOp_sub_le_anisotropic`: polynomial reproduction and
  $\mathcal{O}(h^{p+1-l})$ bounds.
* `PaperLib.NumericalAnalysis.embeddedDiffIndicator_eq_zero_of_mvPolynomial`,
  `PaperLib.NumericalAnalysis.abs_embeddedDiffIndicator_sub_abs_le`,
  `PaperLib.NumericalAnalysis.isUnit_labfmMomentMatrix_sixPoint`: indicator bounds and
  $p = 2$ invertibility witness.

## References

* J. R. C. King, S. J. Lind, and A. M. A. Nasar, *High order difference schemes using the local
  anisotropic basis function method*, J. Comput. Phys. **415** (2020), 109549,
  `doi:10.1016/j.jcp.2020.109549`.
* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511617539`.
* G. E. Fasshauer, *Meshfree Approximation Methods with MATLAB*, World Scientific, 2007,
  `doi:10.1142/6437`.
* M. Gasca and T. Sauer, *Polynomial interpolation in several variables*, Adv. Comput. Math. **12**
  (2000), 377–410, `doi:10.1023/a:1018981505752`.
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007, `doi:10.1137/1.9780898717839`.
-/

public section

open scoped InnerProductSpace Topology Laplacian Matrix

namespace PaperLib.NumericalAnalysis

/-! ### 1. Graded Bivariate Positive Multi-Indices -/

/-- Graded bivariate positive multi-indices `(xDeg, yDeg) ∈ ℕ × ℕ` with `1 ≤ xDeg + yDeg ≤ p`. -/
@[ext]
structure BivPosMultiIndex (p : ℕ) : Type where
  /-- Degree in the first coordinate. -/
  xDeg : ℕ
  /-- Degree in the second coordinate. -/
  yDeg : ℕ
  /-- Total degree is at least `1`. -/
  one_le_total : 1 ≤ xDeg + yDeg
  /-- Total degree is at most `p`. -/
  total_le : xDeg + yDeg ≤ p
  deriving DecidableEq

/-- Number of bivariate positive multi-indices of total degree at most `p`:
$n(p) = (p^2 + 3p) / 2$. -/
def bivPosMultiIndexSize (p : ℕ) : ℕ := (p ^ 2 + 3 * p) / 2

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.bivPosMultiIndexSize`. -/
theorem bivPosMultiIndexSize_def (p : ℕ) : bivPosMultiIndexSize p = (p ^ 2 + 3 * p) / 2 := by
  rfl

/-- At polynomial order `0`, there are no positive multi-indices: `bivPosMultiIndexSize 0 = 0`. -/
@[simp] theorem bivPosMultiIndexSize_zero : bivPosMultiIndexSize 0 = 0 := by rfl

/-- Recurrence for `bivPosMultiIndexSize`: incrementing `p` adds the `p + 2` multi-indices of
total degree `p + 1`. -/
theorem bivPosMultiIndexSize_succ (p : ℕ) :
    bivPosMultiIndexSize (p + 1) = bivPosMultiIndexSize p + (p + 2) := by
  rw [bivPosMultiIndexSize_def, bivPosMultiIndexSize_def]
  have hnum : (p + 1) ^ 2 + 3 * (p + 1) = (p ^ 2 + 3 * p) + 2 * (p + 2) := by ring
  rw [hnum, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Monotonicity of `bivPosMultiIndexSize` in the polynomial order `p`. -/
theorem bivPosMultiIndexSize_mono {q p : ℕ} (hqp : q ≤ p) :
    bivPosMultiIndexSize q ≤ bivPosMultiIndexSize p := by
  induction hqp with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (by rw [bivPosMultiIndexSize_succ]; omega)

/-- Order-preserving embedding of `BivPosMultiIndex q` into `BivPosMultiIndex p` for `q ≤ p`. -/
def bivPosMultiIndexLift {q p : ℕ} (hqp : q ≤ p) : BivPosMultiIndex q ↪ BivPosMultiIndex p where
  toFun α := ⟨α.xDeg, α.yDeg, α.one_le_total, α.total_le.trans hqp⟩
  inj' a b h := by
    cases a; cases b; cases h; rfl

/-- First coordinate degree of a lifted multi-index `bivPosMultiIndexLift hqp α`. -/
@[simp] theorem bivPosMultiIndexLift_xDeg {q p : ℕ} (hqp : q ≤ p) (α : BivPosMultiIndex q) :
    (bivPosMultiIndexLift hqp α).xDeg = α.xDeg := by rfl

/-- Second coordinate degree of a lifted multi-index `bivPosMultiIndexLift hqp α`. -/
@[simp] theorem bivPosMultiIndexLift_yDeg {q p : ℕ} (hqp : q ≤ p) (α : BivPosMultiIndex q) :
    (bivPosMultiIndexLift hqp α).yDeg = α.yDeg := by rfl

/-- Step equivalence splitting `BivPosMultiIndex (p + 1)` into `BivPosMultiIndex p` and the
`p + 2` multi-indices of exact total degree `p + 1`. -/
def bivPosMultiIndexStepEquiv (p : ℕ) :
    BivPosMultiIndex (p + 1) ≃ BivPosMultiIndex p ⊕ Fin (p + 2) where
  toFun α :=
    if h : α.xDeg + α.yDeg ≤ p then Sum.inl ⟨α.xDeg, α.yDeg, α.one_le_total, h⟩
    else Sum.inr ⟨α.yDeg, by have := α.total_le; omega⟩
  invFun
    | Sum.inl β => ⟨β.xDeg, β.yDeg, β.one_le_total, β.total_le.trans (Nat.le_succ p)⟩
    | Sum.inr j => ⟨p + 1 - j.1, j.1, by omega, by omega⟩
  left_inv α := by
    by_cases h : α.xDeg + α.yDeg ≤ p
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hle := α.total_le
      ext <;> simp; omega
  right_inv x := by
    rcases x with β | j
    · simp [β.total_le]
    · have hlt : ¬ ((p + 1 - j.1) + j.1 ≤ p) := by omega
      simp [hlt]

private lemma bivPosMultiIndexStepEquiv_inl {p : ℕ} (α : BivPosMultiIndex (p + 1))
    (h : α.xDeg + α.yDeg ≤ p) :
    bivPosMultiIndexStepEquiv p α = Sum.inl ⟨α.xDeg, α.yDeg, α.one_le_total, h⟩ := by
  simp [bivPosMultiIndexStepEquiv, h]

private lemma bivPosMultiIndexStepEquiv_inr {p : ℕ} (α : BivPosMultiIndex (p + 1))
    (h : ¬ α.xDeg + α.yDeg ≤ p) :
    bivPosMultiIndexStepEquiv p α = Sum.inr ⟨α.yDeg, by have := α.total_le; omega⟩ := by
  simp [bivPosMultiIndexStepEquiv, h]

/-- Graded-lexicographic bijection from `BivPosMultiIndex p` onto `Fin (bivPosMultiIndexSize p)`,
sending `(α₁, α₂)` of total degree `m = α₁ + α₂` to `(m ^ 2 + m - 2) / 2 + α₂`. -/
def bivPosMultiIndexEquiv (p : ℕ) : BivPosMultiIndex p ≃ Fin (bivPosMultiIndexSize p) :=
  match p with
  | 0 =>
    { toFun := fun α ↦ absurd α.one_le_total (by have := α.total_le; omega)
      invFun := fun i ↦ absurd i.2 (by simp)
      left_inv := fun α ↦ absurd α.one_le_total (by have := α.total_le; omega)
      right_inv := fun i ↦ absurd i.2 (by simp) }
  | p + 1 =>
    (bivPosMultiIndexStepEquiv p).trans
      (((bivPosMultiIndexEquiv p).sumCongr (Equiv.refl (Fin (p + 2)))).trans
        (finSumFinEquiv.trans (finCongr (bivPosMultiIndexSize_succ p).symm)))

/-- Closed-form graded-lexicographic index of `α : BivPosMultiIndex p` under
`bivPosMultiIndexEquiv p`. -/
@[simp] theorem bivPosMultiIndexEquiv_apply {p : ℕ} (α : BivPosMultiIndex p) :
    (bivPosMultiIndexEquiv p α).1 =
      ((α.xDeg + α.yDeg) ^ 2 + (α.xDeg + α.yDeg) - 2) / 2 + α.yDeg := by
  induction p with
  | zero => exact absurd α.one_le_total (by have := α.total_le; omega)
  | succ p ih =>
    rw [bivPosMultiIndexEquiv]
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, finCongr_apply, Fin.val_cast]
    by_cases h : α.xDeg + α.yDeg ≤ p
    · rw [bivPosMultiIndexStepEquiv_inl α h, Sum.map_inl, finSumFinEquiv_apply_left,
        Fin.val_castAdd]
      exact ih ⟨α.xDeg, α.yDeg, α.one_le_total, h⟩
    · have hm : α.xDeg + α.yDeg = p + 1 := by have := α.total_le; omega
      rw [bivPosMultiIndexStepEquiv_inr α h, Sum.map_inr, finSumFinEquiv_apply_right,
        Fin.val_natAdd]
      have hnum : (p + 1) ^ 2 + (p + 1) - 2 = p ^ 2 + 3 * p := by
        zify [show 2 ≤ (p + 1) ^ 2 + (p + 1) by nlinarith]; ring
      simp only [Equiv.refl_apply]
      rw [hm, hnum, bivPosMultiIndexSize_def]

/-- `bivPosMultiIndexEquiv` preserves the `Fin` index under `bivPosMultiIndexLift`. -/
@[simp] theorem bivPosMultiIndexEquiv_bivPosMultiIndexLift {q p : ℕ} (hqp : q ≤ p)
    (α : BivPosMultiIndex q) :
    bivPosMultiIndexEquiv p (bivPosMultiIndexLift hqp α) =
      Fin.castLE (bivPosMultiIndexSize_mono hqp) (bivPosMultiIndexEquiv q α) := by
  ext; rw [bivPosMultiIndexEquiv_apply]; simp

/-- Computable `Fintype` instance on `BivPosMultiIndex p`. -/
instance instFintypeBivPosMultiIndex (p : ℕ) : Fintype (BivPosMultiIndex p) :=
  Fintype.ofEquiv (Fin (bivPosMultiIndexSize p)) (bivPosMultiIndexEquiv p).symm

/-- Cardinality of `BivPosMultiIndex p` equals `bivPosMultiIndexSize p = (p ^ 2 + 3 * p) / 2`. -/
@[simp] theorem card_bivPosMultiIndex (p : ℕ) :
    Fintype.card (BivPosMultiIndex p) = bivPosMultiIndexSize p := by
  rw [Fintype.card_congr (bivPosMultiIndexEquiv p), Fintype.card_fin]

/-- First-order $x$-derivative multi-index `(1, 0)` in `BivPosMultiIndex p` (`1 ≤ p`). -/
def bivIdxDx {p : ℕ} (hp : 1 ≤ p) : BivPosMultiIndex p := ⟨1, 0, by omega, hp⟩

/-- First-order $y$-derivative multi-index `(0, 1)` in `BivPosMultiIndex p` (`1 ≤ p`). -/
def bivIdxDy {p : ℕ} (hp : 1 ≤ p) : BivPosMultiIndex p := ⟨0, 1, by omega, hp⟩

/-- Second-order $xx$-derivative multi-index `(2, 0)` in `BivPosMultiIndex p` (`2 ≤ p`). -/
def bivIdxDxx {p : ℕ} (hp : 2 ≤ p) : BivPosMultiIndex p := ⟨2, 0, by omega, hp⟩

/-- Second-order $xy$-derivative multi-index `(1, 1)` in `BivPosMultiIndex p` (`2 ≤ p`). -/
def bivIdxDxy {p : ℕ} (hp : 2 ≤ p) : BivPosMultiIndex p := ⟨1, 1, by omega, hp⟩

/-- Second-order $yy$-derivative multi-index `(0, 2)` in `BivPosMultiIndex p` (`2 ≤ p`). -/
def bivIdxDyy {p : ℕ} (hp : 2 ≤ p) : BivPosMultiIndex p := ⟨0, 2, by omega, hp⟩

/-- Graded-lexicographic index of `bivIdxDx` is `0`. -/
@[simp] theorem bivPosMultiIndexEquiv_bivIdxDx {p : ℕ} (hp : 1 ≤ p) :
    bivPosMultiIndexEquiv p (bivIdxDx hp) =
      ⟨0, Nat.lt_of_lt_of_le (by decide) (bivPosMultiIndexSize_mono hp)⟩ := by
  ext; simp [bivIdxDx]

/-- Graded-lexicographic index of `bivIdxDy` is `1`. -/
@[simp] theorem bivPosMultiIndexEquiv_bivIdxDy {p : ℕ} (hp : 1 ≤ p) :
    bivPosMultiIndexEquiv p (bivIdxDy hp) =
      ⟨1, Nat.lt_of_lt_of_le (by decide) (bivPosMultiIndexSize_mono hp)⟩ := by
  ext; simp [bivIdxDy]

/-- Graded-lexicographic index of `bivIdxDxx` is `2`. -/
@[simp] theorem bivPosMultiIndexEquiv_bivIdxDxx {p : ℕ} (hp : 2 ≤ p) :
    bivPosMultiIndexEquiv p (bivIdxDxx hp) =
      ⟨2, Nat.lt_of_lt_of_le (by decide) (bivPosMultiIndexSize_mono hp)⟩ := by
  ext; simp [bivIdxDxx]

/-- Graded-lexicographic index of `bivIdxDxy` is `3`. -/
@[simp] theorem bivPosMultiIndexEquiv_bivIdxDxy {p : ℕ} (hp : 2 ≤ p) :
    bivPosMultiIndexEquiv p (bivIdxDxy hp) =
      ⟨3, Nat.lt_of_lt_of_le (by decide) (bivPosMultiIndexSize_mono hp)⟩ := by
  ext; simp [bivIdxDxy]

/-- Graded-lexicographic index of `bivIdxDyy` is `4`. -/
@[simp] theorem bivPosMultiIndexEquiv_bivIdxDyy {p : ℕ} (hp : 2 ≤ p) :
    bivPosMultiIndexEquiv p (bivIdxDyy hp) =
      ⟨4, Nat.lt_of_lt_of_le (by decide) (bivPosMultiIndexSize_mono hp)⟩ := by
  ext; simp [bivIdxDyy]

/-! ### 2. Scaled Taylor Monomials and Exact Polynomial Expansion -/

/-- Scaled bivariate Taylor monomial
$X^\alpha(dx, dy) = \frac{dx^{\alpha_1}\,dy^{\alpha_2}}{\alpha_1!\,\alpha_2!}$. -/
noncomputable def scaledTaylorMonomial (α : ℕ × ℕ) (dx dy : ℝ) : ℝ :=
  dx ^ α.1 * dy ^ α.2 / ((α.1.factorial : ℝ) * (α.2.factorial : ℝ))

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.scaledTaylorMonomial`. -/
theorem scaledTaylorMonomial_def (α : ℕ × ℕ) (dx dy : ℝ) : scaledTaylorMonomial α dx dy =
    dx ^ α.1 * dy ^ α.2 / ((α.1.factorial : ℝ) * (α.2.factorial : ℝ)) := by rfl

/-- Every positive-order scaled Taylor monomial vanishes at `(0, 0)`. -/
@[simp, grind =] theorem scaledTaylorMonomial_zero_zero {α : ℕ × ℕ} (hα : 1 ≤ α.1 + α.2) :
    scaledTaylorMonomial α 0 0 = 0 := by
  rw [scaledTaylorMonomial_def]
  rcases Nat.lt_trichotomy α.1 0 with h1 | h1 | h1
  · exact absurd h1 (Nat.not_lt_zero _)
  · rw [zero_pow (by omega : α.2 ≠ 0), mul_zero, zero_div]
  · rw [zero_pow (by omega : α.1 ≠ 0), zero_mul, zero_div]

/-- Homogeneity of degree `α.1 + α.2` for `scaledTaylorMonomial`. -/
theorem scaledTaylorMonomial_smul (c : ℝ) (α : ℕ × ℕ) (dx dy : ℝ) :
    scaledTaylorMonomial α (c * dx) (c * dy) =
      c ^ (α.1 + α.2) * scaledTaylorMonomial α dx dy := by
  rw [scaledTaylorMonomial_def, scaledTaylorMonomial_def, mul_pow, mul_pow, pow_add]; ring

@[simp] private lemma scaledTaylorMonomial_zero_pair (dx dy : ℝ) :
    scaledTaylorMonomial (0, 0) dx dy = 1 := by simp [scaledTaylorMonomial_def]

private lemma finsupp_sub_apply (f g : Fin 2 →₀ ℕ) (i : Fin 2) : (f - g) i = f i - g i := rfl

private lemma pderiv_iterate_monomial (i : Fin 2) (k : ℕ) (s : Fin 2 →₀ ℕ) (c : ℝ) :
    (MvPolynomial.pderiv i)^[k] (MvPolynomial.monomial s c) =
      MvPolynomial.monomial (s - Finsupp.single i k) (c * ((s i).descFactorial k : ℝ)) := by
  induction k generalizing s c with
  | zero => simp
  | succ k ih =>
    have hexp : s - Finsupp.single i k - Finsupp.single i 1 = s - Finsupp.single i (k + 1) := by
      ext j; by_cases hj : j = i <;> simp [hj]; omega
    rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_monomial, finsupp_sub_apply,
      Finsupp.single_eq_same, hexp, Nat.descFactorial_succ]
    push_cast; ring_nf

private lemma eval_pderiv_iterate_monomial (a b : ℕ) (s : Fin 2 →₀ ℕ) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval z.ofLp
        ((MvPolynomial.pderiv 0)^[a] ((MvPolynomial.pderiv 1)^[b] (MvPolynomial.monomial s c))) =
      c * ((s 0).descFactorial a : ℝ) * ((s 1).descFactorial b : ℝ) *
        z 0 ^ (s 0 - a) * z 1 ^ (s 1 - b) := by
  rw [pderiv_iterate_monomial, pderiv_iterate_monomial, finsupp_sub_apply]
  have h10 : (Finsupp.single (1 : Fin 2) b) 0 = 0 := by simp
  have h01 : (Finsupp.single (0 : Fin 2) a) 1 = 0 := by simp
  rw [h10, Nat.sub_zero]
  by_cases ha : a ≤ s 0 <;> by_cases hb : b ≤ s 1
  · rw [MvPolynomial.eval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl),
      Fin.prod_univ_two]
    simp only [finsupp_sub_apply, h10, h01, Finsupp.single_eq_same, Nat.sub_zero]; ring
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hb)]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge ha)]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge ha)]

private def bivPosSigmaEquiv (p : ℕ) : (Σ k : Fin p, Fin (k.1 + 2)) ≃ BivPosMultiIndex p where
  toFun kj := ⟨kj.2.1, kj.1.1 + 1 - kj.2.1, by omega, by omega⟩
  invFun α :=
    ⟨⟨α.xDeg + α.yDeg - 1, by have h1 := α.one_le_total; have h2 := α.total_le; omega⟩,
      ⟨α.xDeg,
        Nat.lt_succ_of_le (by have h1 := α.one_le_total; dsimp only; omega)⟩⟩
  left_inv kj := by
    have hj := kj.2.2
    exact Sigma.ext (Fin.ext (by simp; omega)) ((Fin.heq_ext_iff (by simp; omega)).mpr (by simp))
  right_inv α := BivPosMultiIndex.ext (by simp) (by simp; have := α.one_le_total; omega)

private lemma sum_range_add_one_eq_zero_add_bivPos {p : ℕ} (f : ℕ × ℕ → ℝ) :
    (∑ k ∈ Finset.range (p + 1), ∑ a ∈ Finset.range (k + 1), f (a, k - a)) =
      f (0, 0) + ∑ α : BivPosMultiIndex p, f (α.xDeg, α.yDeg) := by
  rw [Finset.sum_range_succ', Finset.range_one, Finset.sum_singleton, Nat.sub_zero, add_comm]
  congr 1; rw [← (bivPosSigmaEquiv p).sum_comp, Fintype.sum_sigma]; symm
  exact ((Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ ∑ a ∈ Finset.range (k + 1 + 1), f (a, k + 1 - a)) p).symm.trans
    (Finset.sum_congr rfl fun k _ ↦
      (Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ f (a, k.1 + 1 - a)) (k.1 + 2)).symm)).symm

private lemma monomial_sub_eval_eq_sum_scaledTaylorMonomial {p : ℕ} {s : Fin 2 →₀ ℕ}
    (hs : s 0 + s 1 ≤ p) (c : ℝ) (z x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval x.ofLp (MvPolynomial.monomial s c) -
        MvPolynomial.eval z.ofLp (MvPolynomial.monomial s c) =
      ∑ α : BivPosMultiIndex p,
        MvPolynomial.eval z.ofLp
          ((MvPolynomial.pderiv 0)^[α.xDeg] ((MvPolynomial.pderiv 1)^[α.yDeg]
            (MvPolynomial.monomial s c))) *
          scaledTaylorMonomial (α.xDeg, α.yDeg) (x 0 - z 0) (x 1 - z 1) := by
  let term : ℕ × ℕ → ℝ := fun α ↦
    c * ((s 0).choose α.1 : ℝ) * ((s 1).choose α.2 : ℝ) *
      z 0 ^ (s 0 - α.1) * z 1 ^ (s 1 - α.2) * (x 0 - z 0) ^ α.1 * (x 1 - z 1) ^ α.2
  have hprod_eq : MvPolynomial.eval x.ofLp (MvPolynomial.monomial s c) =
      ∑ α ∈ Finset.range (s 0 + 1) ×ˢ Finset.range (s 1 + 1), term α := by
    rw [MvPolynomial.eval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl),
      Fin.prod_univ_two]
    conv_lhs =>
      rw [(sub_add_cancel (x 0) (z 0)).symm, (sub_add_cancel (x 1) (z 1)).symm, add_pow, add_pow]
    rw [Finset.mul_sum]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    have hrhs : (∑ α ∈ Finset.range (s 0 + 1) ×ˢ Finset.range (s 1 + 1), term α) =
        ∑ a ∈ Finset.range (s 0 + 1), ∑ b ∈ Finset.range (s 1 + 1), term (a, b) :=
      Finset.sum_product _ _ _
    rw [hrhs]; congr 1; ext a; congr 1; ext b; ring
  let S_p : Finset (ℕ × ℕ) :=
    (Finset.range (p + 1) ×ˢ Finset.range (p + 1)).filter fun α ↦ α.1 + α.2 ≤ p
  have hsub_Sp : (∑ α ∈ Finset.range (s 0 + 1) ×ˢ Finset.range (s 1 + 1), term α) =
      ∑ α ∈ S_p, term α := by
    dsimp only [S_p]; refine Finset.sum_subset ?_ ?_
    · intro α hα; obtain ⟨ha, hb⟩ := Finset.mem_product.mp hα
      have ha' : α.1 ≤ s 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hb' : α.2 ≤ s 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · intro α _ hnot; by_cases ha : α.1 ≤ s 0 <;> by_cases hb : α.2 ≤ s 1
      · exact absurd (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha),
          Finset.mem_range.mpr (Nat.lt_succ_of_le hb)⟩) hnot
      · simp [term, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hb)]
      · simp [term, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ha)]
      · simp [term, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ha)]
  let T : Finset (Σ _ : ℕ, ℕ) := (Finset.range (p + 1)).sigma fun k ↦ Finset.range (k + 1)
  have hbij_T : (∑ α ∈ S_p, term α) = ∑ kj ∈ T, term (kj.2, kj.1 - kj.2) := by
    refine (Finset.sum_bij (fun (kj : Σ _ : ℕ, ℕ) _ ↦ (kj.2, kj.1 - kj.2)) ?_ ?_ ?_ ?_).symm
    · intro kj hkj; obtain ⟨hk, ha⟩ := Finset.mem_sigma.mp hkj
      have hk' : kj.1 ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have ha' : kj.2 ≤ kj.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · intro kj₁ hkj₁ kj₂ hkj₂ h
      have ha1 : kj₁.2 ≤ kj₁.1 :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hkj₁).2)
      have ha2 : kj₂.2 ≤ kj₂.1 :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hkj₂).2)
      have hfst : kj₁.2 = kj₂.2 := congrArg Prod.fst h
      have hsnd : kj₁.1 - kj₁.2 = kj₂.1 - kj₂.2 := congrArg Prod.snd h
      exact Sigma.ext (by omega) (heq_of_eq hfst)
    · intro α hα; obtain ⟨_, hsum⟩ := Finset.mem_filter.mp hα
      exact ⟨⟨α.1 + α.2, α.1⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hsum),
         Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right _ _))⟩,
        Prod.ext rfl (Nat.add_sub_cancel_left α.1 α.2)⟩
    · intro _ _; rfl
  have hsigma_eq : (∑ kj ∈ T, term (kj.2, kj.1 - kj.2)) =
      term (0, 0) + ∑ α : BivPosMultiIndex p, term (α.xDeg, α.yDeg) := by
    rw [Finset.sum_sigma]; exact sum_range_add_one_eq_zero_add_bivPos term
  have hterm0 : term (0, 0) = MvPolynomial.eval z.ofLp (MvPolynomial.monomial s c) := by
    rw [MvPolynomial.eval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl),
      Fin.prod_univ_two]
    simp only [term, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, pow_zero]; ring
  rw [hprod_eq, hsub_Sp, hbij_T, hsigma_eq, hterm0, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [eval_pderiv_iterate_monomial, scaledTaylorMonomial_def,
    Nat.descFactorial_eq_factorial_mul_choose (s 0) α.xDeg,
    Nat.descFactorial_eq_factorial_mul_choose (s 1) α.yDeg]
  push_cast
  have hf1 : (α.xDeg.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (α.yDeg.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [term]; field_simp

private lemma pderiv_iterate_sum {ι : Type*} (i : Fin 2) (k : ℕ) (t : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.pderiv i)^[k] (∑ x ∈ t, f x) = ∑ x ∈ t, (MvPolynomial.pderiv i)^[k] (f x) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_sum]

/-- **Exact bivariate polynomial Taylor expansion**: for every `P : MvPolynomial (Fin 2) ℝ` with
`P.totalDegree ≤ p` and all `z, x ∈ ℝ²`,
$$P(x) - P(z) = \sum_{\alpha \in \mathcal{I}_p}
  \partial^\alpha P(z)\,X^\alpha(x_1 - z_1, x_2 - z_2).$$ -/
theorem mvPolynomial_sub_eval_eq_sum_scaledTaylorMonomial {p : ℕ}
    {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.totalDegree ≤ p)
    (z x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval (⇑x) P - MvPolynomial.eval (⇑z) P =
      ∑ α : BivPosMultiIndex p,
        MvPolynomial.eval (⇑z)
          ((MvPolynomial.pderiv 0)^[α.xDeg] ((MvPolynomial.pderiv 1)^[α.yDeg] P)) *
          scaledTaylorMonomial (α.xDeg, α.yDeg) (x 0 - z 0) (x 1 - z 1) := by
  have hderiv : ∀ α : BivPosMultiIndex p,
      MvPolynomial.eval z.ofLp
          ((MvPolynomial.pderiv 0)^[α.xDeg] ((MvPolynomial.pderiv 1)^[α.yDeg] P)) =
        ∑ s ∈ P.support, MvPolynomial.eval z.ofLp
          ((MvPolynomial.pderiv 0)^[α.xDeg] ((MvPolynomial.pderiv 1)^[α.yDeg]
            (MvPolynomial.monomial s (P.coeff s)))) := fun α ↦ by
    conv_lhs => rw [P.as_sum]
    rw [pderiv_iterate_sum, pderiv_iterate_sum, MvPolynomial.eval_sum]
  conv_lhs => rw [P.as_sum]; simp only [MvPolynomial.eval_sum]
  simp only [hderiv, Finset.sum_mul]; rw [← Finset.sum_sub_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_deg : s 0 + s 1 ≤ p := by
    have hle := MvPolynomial.le_totalDegree hs
    have hsum : s.sum (fun _ k ↦ k) = s 0 + s 1 := by
      rw [Finsupp.sum_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ rfl),
        Fin.sum_univ_two]
    omega
  exact monomial_sub_eval_eq_sum_scaledTaylorMonomial hs_deg (P.coeff s) z x

/-- Converts a bivariate multi-index `(a, b)` with `a + b = m` into `RadialBasis.MultiIndex 2 m`. -/
def bivToMultiIndex {m : ℕ} (a b : ℕ) (hab : a + b = m) : RadialBasis.MultiIndex 2 m :=
  ⟨![a, b], by simp [hab]⟩

/-- Underlying coordinate value of `bivToMultiIndex a b hab`. -/
@[simp] theorem bivToMultiIndex_apply {m : ℕ} (a b : ℕ) (hab : a + b = m) (i : Fin 2) :
    (bivToMultiIndex a b hab).1 i = ![a, b] i := by rfl

private lemma wordMultiIndex_ite_fin2 (k : ℕ) (s : Finset (Fin k)) :
    RadialBasis.wordMultiIndex (fun r : Fin k ↦ if r ∈ s then (0 : Fin 2) else 1) =
      bivToMultiIndex s.card (k - s.card)
        (Nat.add_sub_of_le (by simpa using Finset.card_le_univ s)) := by
  ext i; fin_cases i
  · simp [RadialBasis.wordMultiIndex_apply]
  · simp only [RadialBasis.wordMultiIndex_apply, bivToMultiIndex_apply]
    change (Finset.univ.filter fun r : Fin k ↦
        (if r ∈ s then (0 : Fin 2) else 1) = (1 : Fin 2)).card = k - s.card
    have hfilt : (Finset.univ.filter fun r : Fin k ↦
        (if r ∈ s then (0 : Fin 2) else 1) = (1 : Fin 2)) = Finset.univ \ s := by
      ext r; by_cases hr : r ∈ s <;> simp [hr]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

private lemma iteratedFDerivWithin_const_vec_fin2 {k : ℕ}
    {Ψ : Set (EuclideanSpace ℝ (Fin 2))} (hconv : Convex ℝ Ψ)
    (hint : (interior Ψ).Nonempty) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ k φ Ψ) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Ψ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (k.factorial : ℝ)⁻¹ * iteratedFDerivWithin ℝ k φ Ψ z (fun _ ↦ v) =
      ∑ a ∈ Finset.range (k + 1),
        (if h : a ≤ k then
          RadialBasis.multiDerivWithin Ψ (bivToMultiIndex a (k - a) (Nat.add_sub_of_le h)) φ z
        else 0) * scaledTaylorMonomial (a, k - a) (v 0) (v 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hv : (fun _ : Fin k ↦ v) = (fun _ : Fin k ↦ v 0 • e₀) + (fun _ : Fin k ↦ v 1 • e₁) := by
    ext r i; fin_cases i <;> simp [e₀, e₁]
  have hadd : iteratedFDerivWithin ℝ k φ Ψ z (fun _ ↦ v) =
      ∑ s : Finset (Fin k), v 0 ^ s.card * v 1 ^ (k - s.card) *
        (if h : s.card ≤ k then
          RadialBasis.multiDerivWithin Ψ
            (bivToMultiIndex s.card (k - s.card) (Nat.add_sub_of_le h)) φ z else 0) := by
    rw [hv, ContinuousMultilinearMap.map_add_univ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsk : s.card ≤ k := by simpa using Finset.card_le_univ s
    have hpiece : s.piecewise (fun _ : Fin k ↦ v 0 • e₀) (fun _ : Fin k ↦ v 1 • e₁) =
        fun r : Fin k ↦ (if r ∈ s then v 0 else v 1) •
          EuclideanSpace.single (if r ∈ s then (0 : Fin 2) else 1) (1 : ℝ) := by
      ext r; by_cases hr : r ∈ s <;> simp [Finset.piecewise, hr, e₀, e₁]
    rw [hpiece, (iteratedFDerivWithin ℝ k φ Ψ z).map_smul_univ]
    have hprod : (∏ r : Fin k, if r ∈ s then v 0 else v 1) =
        v 0 ^ s.card * v 1 ^ (k - s.card) := by
      rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.filter_notMem_eq_sdiff, Finset.prod_const, Finset.prod_const,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [hprod, RadialBasis.iteratedFDerivWithin_single_eq_multiDerivWithin hconv hint hφ _ hz,
      wordMultiIndex_ite_fin2]
    split_ifs; rfl
  rw [hadd, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (k + 1)) (fun s _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)))]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hfilt : (Finset.univ : Finset (Finset (Fin k))).filter (fun s ↦ s.card = a) =
      Finset.univ.powersetCard a := by rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  have hcard : ∀ s ∈ (Finset.univ : Finset (Fin k)).powersetCard a,
      (k.factorial : ℝ)⁻¹ * (v 0 ^ s.card * v 1 ^ (k - s.card) *
        (if h : s.card ≤ k then
          RadialBasis.multiDerivWithin Ψ
            (bivToMultiIndex s.card (k - s.card) (Nat.add_sub_of_le h)) φ z else 0)) =
      (k.factorial : ℝ)⁻¹ * (v 0 ^ a * v 1 ^ (k - a) *
        RadialBasis.multiDerivWithin Ψ
          (bivToMultiIndex a (k - a) (Nat.add_sub_of_le hak)) φ z) := fun s hs ↦ by
    obtain ⟨_, hsc⟩ := Finset.mem_powersetCard.mp hs; subst hsc; split_ifs; rfl
  rw [hfilt, Finset.sum_congr rfl hcard, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, scaledTaylorMonomial_def]
  split_ifs
  have hchoose : (k.factorial : ℝ) =
      (a.factorial : ℝ) * ((k - a).factorial : ℝ) * (Nat.choose k a : ℝ) := by
    have hnat : k.factorial = a.factorial * (k - a).factorial * Nat.choose k a := by
      rw [Nat.choose_eq_factorial_div_factorial hak,
        Nat.mul_div_cancel' (Nat.factorial_mul_factorial_dvd_factorial hak)]
    exact_mod_cast hnat
  have hfa : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfb : ((k - a).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfc : (Nat.choose k a : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hak))
  rw [hchoose]; field_simp

private lemma multiDerivWithin_bivToMultiIndex_eq {m n a b : ℕ} (hmn : m = n)
    (hm : a + b = m) (hn : a + b = n) (Ψ : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    RadialBasis.multiDerivWithin Ψ (bivToMultiIndex a b hm) φ z =
      RadialBasis.multiDerivWithin Ψ (bivToMultiIndex a b hn) φ z := by
  subst hmn; rfl

/-- **Exact bridge between `RadialBasis.taylorPolyWithin` and `scaledTaylorMonomial` on `ℝ²`**:
on any convex set `Ψ ⊆ ℝ²` with nonempty interior, for `φ ∈ C^p(Ψ)` and `z ∈ Ψ`,
$$T_p^\Psi[\varphi; z](x) = \varphi(z) + \sum_{\alpha \in \mathcal{I}_p}
  D_\Psi^\alpha \varphi(z)\,X^\alpha(x_1 - z_1, x_2 - z_2).$$ -/
theorem taylorPolyWithin_eq_add_sum_scaledTaylorMonomial {p : ℕ}
    {Ψ : Set (EuclideanSpace ℝ (Fin 2))} (hconv : Convex ℝ Ψ)
    (hint : (interior Ψ).Nonempty) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ p φ Ψ) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Ψ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    RadialBasis.taylorPolyWithin p Ψ z φ x =
      φ z + ∑ α : BivPosMultiIndex p,
        RadialBasis.multiDerivWithin Ψ (bivToMultiIndex α.xDeg α.yDeg rfl) φ z *
          scaledTaylorMonomial (α.xDeg, α.yDeg) (x 0 - z 0) (x 1 - z 1) := by
  rw [RadialBasis.taylorPolyWithin_def]
  have hterm : ∀ k ∈ Finset.range (p + 1),
      (k.factorial : ℝ)⁻¹ * iteratedFDerivWithin ℝ k φ Ψ z (fun _ ↦ x - z) =
        ∑ a ∈ Finset.range (k + 1),
          RadialBasis.multiDerivWithin Ψ (bivToMultiIndex a (k - a) rfl) φ z *
            scaledTaylorMonomial (a, k - a) (x 0 - z 0) (x 1 - z 1) := by
    intro k hk
    rw [iteratedFDerivWithin_const_vec_fin2 hconv hint
      (hφ.of_le (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hz (x - z)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    split_ifs
    rw [multiDerivWithin_bivToMultiIndex_eq (Nat.add_sub_of_le hak) rfl (Nat.add_sub_of_le hak)]
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
  rw [Finset.sum_congr rfl hterm, sum_range_add_one_eq_zero_add_bivPos (fun α : ℕ × ℕ ↦
    RadialBasis.multiDerivWithin Ψ (bivToMultiIndex α.1 α.2 rfl) φ z *
      scaledTaylorMonomial α (x 0 - z 0) (x 1 - z 1))]
  have hzero : RadialBasis.multiDerivWithin Ψ (bivToMultiIndex 0 0 rfl) φ z *
      scaledTaylorMonomial (0, 0) (x 0 - z 0) (x 1 - z 1) = φ z := by
    rw [RadialBasis.multiDerivWithin_def, iteratedFDerivWithin_zero_apply,
      scaledTaylorMonomial_zero_pair, mul_one]
  rw [hzero]

private lemma contDiff_eval_mvPolynomial (P : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval x.ofLp P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ ⊤ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ a))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (EuclideanSpace.proj i).contDiff

private lemma fderiv_eval_mvPolynomial_single (P : MvPolynomial (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval y.ofLp P) x
        (EuclideanSpace.single i 1) =
      MvPolynomial.eval x.ofLp (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval y.ofLp (p + q)) =
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval y.ofLp p) +
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval y.ofLp q) := by ext y; simp
    rw [hfun, fderiv_add ((contDiff_eval_mvPolynomial p).differentiable (by simp) x)
      ((contDiff_eval_mvPolynomial q).differentiable (by simp) x)]
    simp [hp, hq]
  | mul_X p j hp =>
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        MvPolynomial.eval y.ofLp (p * MvPolynomial.X j)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval y.ofLp p * y.ofLp j := by ext y; simp
    have hdiff_j : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp j) x :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
    have hproj : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp j) x =
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).fderiv
    rw [hfun, DFunLike.congr_fun
      (fderiv_fun_mul ((contDiff_eval_mvPolynomial p).differentiable (by simp) x) hdiff_j)
      (EuclideanSpace.single i 1)]
    simp only [add_apply, smul_apply, smul_eq_mul, hp, hproj, PiLp.proj_apply,
      MvPolynomial.pderiv_mul, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X,
      MvPolynomial.pderiv_X, Pi.single_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma iteratedFDeriv_cast {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ} (h : m = n) (f : E → F) (z : E)
    (v : Fin n → E) : iteratedFDeriv ℝ m f z (v ∘ Fin.cast h) = iteratedFDeriv ℝ n f z v := by
  subst h; rfl

private lemma iteratedFDeriv_eval_mvPolynomial_biv (b a : ℕ) (P : MvPolynomial (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ (b + a) (fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval y.ofLp P) z
        (fun r ↦ EuclideanSpace.single (if r.1 < a then (0 : Fin 2) else 1) 1) =
      MvPolynomial.eval z.ofLp ((MvPolynomial.pderiv 0)^[a] ((MvPolynomial.pderiv 1)^[b] P)) := by
  induction a generalizing P z with
  | zero =>
    simp only [Nat.not_lt_zero, ↓reduceIte, Function.iterate_zero, id_eq]
    induction b generalizing P z with
    | zero => simp
    | succ b ihb =>
      rw [add_zero] at ihb ⊢
      rw [((contDiff_eval_mvPolynomial P).differentiable_iteratedFDeriv
        (by simp) z).iteratedFDeriv_succ_apply_left']
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          iteratedFDeriv ℝ b (fun w : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval w.ofLp P) y
            (Fin.tail fun _ : Fin (b + 1) ↦ EuclideanSpace.single (1 : Fin 2) 1)) =
          fun y : EuclideanSpace ℝ (Fin 2) ↦
            MvPolynomial.eval y.ofLp ((MvPolynomial.pderiv 1)^[b] P) :=
        funext fun y ↦ ihb P y
      rw [hfun, fderiv_eval_mvPolynomial_single, Function.iterate_succ_apply']
  | succ a iha =>
    change iteratedFDeriv ℝ ((b + a) + 1)
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval y.ofLp P) z
      (fun r ↦ EuclideanSpace.single (if r.1 < a + 1 then (0 : Fin 2) else 1) 1) = _
    rw [((contDiff_eval_mvPolynomial P).differentiable_iteratedFDeriv
      (by simp) z).iteratedFDeriv_succ_apply_left']
    have h0 : ((0 : Fin ((b + a) + 1)).1 < a + 1) := by simp
    have htail : (Fin.tail fun r : Fin ((b + a) + 1) ↦
        EuclideanSpace.single (if r.1 < a + 1 then (0 : Fin 2) else 1) (1 : ℝ)) =
        fun r : Fin (b + a) ↦
          EuclideanSpace.single (if r.1 < a then (0 : Fin 2) else 1) (1 : ℝ) := by
      funext r; simp [Fin.tail]
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        iteratedFDeriv ℝ (b + a) (fun w : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval w.ofLp P) y
          (Fin.tail fun r : Fin ((b + a) + 1) ↦
            EuclideanSpace.single (if r.1 < a + 1 then (0 : Fin 2) else 1) 1)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦
          MvPolynomial.eval y.ofLp ((MvPolynomial.pderiv 0)^[a] ((MvPolynomial.pderiv 1)^[b] P)) :=
      funext fun y ↦ by rw [htail, iha P y]
    rw [hfun, ite_eq_left h0, fderiv_eval_mvPolynomial_single, Function.iterate_succ_apply']

/-- Compatibility of `RadialBasis.multiDerivWithin` with algebraic `MvPolynomial.pderiv` on
`UniqueDiffOn` subsets of `ℝ²`. -/
theorem multiDerivWithin_eval_mvPolynomial {Ψ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΨ : UniqueDiffOn ℝ Ψ) (a b : ℕ) (P : MvPolynomial (Fin 2) ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Ψ) :
    RadialBasis.multiDerivWithin Ψ (bivToMultiIndex a b rfl)
        (fun y ↦ MvPolynomial.eval (⇑y) P) z =
      MvPolynomial.eval (⇑z) ((MvPolynomial.pderiv 0)^[a] ((MvPolynomial.pderiv 1)^[b] P)) := by
  rw [RadialBasis.multiDerivWithin_eq_iteratedFDeriv hΨ _
    ((contDiff_eval_mvPolynomial P).of_le le_top) hz]
  have hword : (fun r : Fin (a + b) ↦
      EuclideanSpace.single (RadialBasis.multiIndexWord (bivToMultiIndex a b rfl) r) (1 : ℝ)) =
      (fun r : Fin (b + a) ↦
        EuclideanSpace.single (if r.1 < a then (0 : Fin 2) else 1) (1 : ℝ)) ∘
        Fin.cast (add_comm a b) := by
    funext r; simp only [Function.comp_apply, Fin.val_cast]; congr 1
    simp only [RadialBasis.multiIndexWord_def, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      bivToMultiIndex_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.reduceSucc]
    rw [List.getElem_append]; simp only [List.length_replicate]; split_ifs <;> simp
  rw [hword, iteratedFDeriv_cast (add_comm a b)]
  exact iteratedFDeriv_eval_mvPolynomial_biv b a P z

/-- Compatibility of `RadialBasis.taylorPolyWithin` with `MvPolynomial` evaluation for polynomials
of total degree at most `p`. -/
theorem taylorPolyWithin_eq_mvPolynomial {p : ℕ}
    {Ψ : Set (EuclideanSpace ℝ (Fin 2))} (hconv : Convex ℝ Ψ)
    (hint : (interior Ψ).Nonempty) {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.totalDegree ≤ p)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Ψ) (x : EuclideanSpace ℝ (Fin 2)) :
    RadialBasis.taylorPolyWithin p Ψ z (fun y ↦ MvPolynomial.eval (⇑y) P) x =
      MvPolynomial.eval (⇑x) P := by
  rw [taylorPolyWithin_eq_add_sum_scaledTaylorMonomial hconv hint
    ((contDiff_eval_mvPolynomial P).of_le le_top).contDiffOn hz x]
  have hU : UniqueDiffOn ℝ Ψ := uniqueDiffOn_convex hconv hint
  have hsum : (∑ α : BivPosMultiIndex p,
      RadialBasis.multiDerivWithin Ψ (bivToMultiIndex α.xDeg α.yDeg rfl)
        (fun y ↦ MvPolynomial.eval (⇑y) P) z *
        scaledTaylorMonomial (α.xDeg, α.yDeg) (x 0 - z 0) (x 1 - z 1)) =
      MvPolynomial.eval (⇑x) P - MvPolynomial.eval (⇑z) P := by
    rw [mvPolynomial_sub_eval_eq_sum_scaledTaylorMonomial hdeg z x]
    exact Finset.sum_congr rfl fun α _ ↦
      by rw [multiDerivWithin_eval_mvPolynomial hU α.xDeg α.yDeg P hz]
  rw [hsum, add_sub_cancel]

/-- Euclidean Laplacian `Δ` of a bivariate `MvPolynomial` on `ℝ²` equals the evaluation of
`pderiv 0 (pderiv 0 P) + pderiv 1 (pderiv 1 P)`. -/
theorem laplacian_eval_mvPolynomial (P : MvPolynomial (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (⇑y) P) z =
      MvPolynomial.eval (⇑z)
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
          MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) := by
  have hdiff : DifferentiableAt ℝ
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval y.ofLp P)) z :=
    ((contDiff_eval_mvPolynomial P).fderiv_right (m := 1) le_top).differentiable (by simp) z
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdiff,
    Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply, MvPolynomial.eval_add]
  have h0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval w.ofLp P) y
        (EuclideanSpace.single 0 1)) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval y.ofLp (MvPolynomial.pderiv 0 P) :=
    funext fun y ↦ fderiv_eval_mvPolynomial_single P y 0
  have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval w.ofLp P) y
        (EuclideanSpace.single 1 1)) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval y.ofLp (MvPolynomial.pderiv 1 P) :=
    funext fun y ↦ fderiv_eval_mvPolynomial_single P y 1
  rw [h0, h1, fderiv_eval_mvPolynomial_single, fderiv_eval_mvPolynomial_single]

/-! ### 3. Difference-Stencil Moment Matrices, Rank Bounds, Homothety, and Convergence -/

/-- Difference-stencil polynomial moment matrix
$$M_{\alpha,\beta} = \sum_{j \in s} X^\alpha(r_j - z)\,W_j^\beta$$
indexed by `BivPosMultiIndex p`. -/
noncomputable def diffMomentMatrix {ι : Type*} (s : Finset ι)
    (r : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) {p : ℕ}
    (W : ι → BivPosMultiIndex p → ℝ) :
    Matrix (BivPosMultiIndex p) (BivPosMultiIndex p) ℝ :=
  Matrix.of fun α β ↦
    ∑ j ∈ s, scaledTaylorMonomial (α.xDeg, α.yDeg) (r j 0 - z 0) (r j 1 - z 1) * W j β

/-- Entry formula for `PaperLib.NumericalAnalysis.diffMomentMatrix`. -/
@[simp] theorem diffMomentMatrix_apply {ι : Type*} (s : Finset ι)
    (r : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) {p : ℕ}
    (W : ι → BivPosMultiIndex p → ℝ) (α β : BivPosMultiIndex p) :
    diffMomentMatrix s r z W α β =
      ∑ j ∈ s, scaledTaylorMonomial (α.xDeg, α.yDeg) (r j 0 - z 0) (r j 1 - z 1) * W j β := by
      rfl

/-- Center-node elimination: removing a stencil node `i` located at the center `r i = z` does not
change `diffMomentMatrix`. -/
theorem diffMomentMatrix_erase_eq {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (r : ι → EuclideanSpace ℝ (Fin 2)) {z : EuclideanSpace ℝ (Fin 2)} {i : ι} (hi : r i = z)
    {p : ℕ} (W : ι → BivPosMultiIndex p → ℝ) :
    diffMomentMatrix (s.erase i) r z W = diffMomentMatrix s r z W := by
  ext α β; simp only [diffMomentMatrix_apply]
  by_cases hi_mem : i ∈ s
  · rw [← Finset.add_sum_erase s _ hi_mem, hi]
    simp [scaledTaylorMonomial_zero_zero (α := (α.xDeg, α.yDeg)) α.one_le_total]
  · rw [Finset.erase_eq_of_notMem hi_mem]

/-- Outer-product rank lower bound: if `diffMomentMatrix s r z W` is invertible and `r i = z`, then
the stencil must contain at least `bivPosMultiIndexSize p = (p ^ 2 + 3 * p) / 2` non-center nodes
in `s.erase i`. -/
theorem bivPosMultiIndexSize_le_card_erase_of_isUnit {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (r : ι → EuclideanSpace ℝ (Fin 2)) {z : EuclideanSpace ℝ (Fin 2)}
    {i : ι} (hi : r i = z) {p : ℕ} (W : ι → BivPosMultiIndex p → ℝ)
    (hunit : IsUnit (diffMomentMatrix s r z W)) :
    bivPosMultiIndexSize p ≤ (s.erase i).card := by
  by_contra hlt; rw [not_le] at hlt
  let T : (BivPosMultiIndex p → ℝ) →ₗ[ℝ] (↥(s.erase i) → ℝ) :=
    { toFun := fun v j ↦ ∑ β : BivPosMultiIndex p, W j.1 β * v β
      map_add' := fun u v ↦ by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ ↦ by ring }
  have hfin : Module.finrank ℝ (↥(s.erase i) → ℝ) <
      Module.finrank ℝ (BivPosMultiIndex p → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, card_bivPosMultiIndex]; exact hlt
  obtain ⟨v, hv_ker, hv_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hfin)
  have hker_j : ∀ j ∈ s.erase i, ∑ β : BivPosMultiIndex p, W j β * v β = 0 := fun j hj ↦ by
    change T v ⟨j, hj⟩ = 0; exact congrFun (LinearMap.mem_ker.mp hv_ker) ⟨j, hj⟩
  have hmul : diffMomentMatrix s r z W *ᵥ v = 0 := by
    rw [← diffMomentMatrix_erase_eq s r hi W]; ext α
    simp only [Matrix.mulVec, dotProduct, diffMomentMatrix_apply, Pi.zero_apply]
    calc ∑ β : BivPosMultiIndex p,
          (∑ j ∈ s.erase i,
            scaledTaylorMonomial (α.xDeg, α.yDeg) (r j 0 - z 0) (r j 1 - z 1) * W j β) * v β
        = ∑ β : BivPosMultiIndex p, ∑ j ∈ s.erase i,
            scaledTaylorMonomial (α.xDeg, α.yDeg) (r j 0 - z 0) (r j 1 - z 1) * (W j β * v β) :=
              Finset.sum_congr rfl fun β _ ↦
                by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j ∈ s.erase i,
            scaledTaylorMonomial (α.xDeg, α.yDeg) (r j 0 - z 0) (r j 1 - z 1) *
              (∑ β : BivPosMultiIndex p, W j β * v β) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun j hj ↦ by rw [hker_j j hj, mul_zero]
  obtain ⟨u, hu⟩ := hunit
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (BivPosMultiIndex p) (BivPosMultiIndex p) ℝ) *ᵥ v :=
            (Matrix.one_mulVec v).symm
      _ = (↑u⁻¹ * diffMomentMatrix s r z W) *ᵥ v := by rw [← hu, Units.inv_mul]
      _ = ↑u⁻¹ *ᵥ (diffMomentMatrix s r z W *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact hv_ne hv0

/-- Canonical anisotropic Wendland--Hermite test basis vector
$W_j^\beta = \Phi_{h, \beta}(r_j - z)$ for stencil node `j`, center `z`, and smoothing length
`h`. -/
noncomputable def anisotropicStencilBasis {ι : Type*} (r : ι → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (h : ℝ) (p : ℕ) (j : ι) (β : BivPosMultiIndex p) : ℝ :=
  anisotropicBasisFun h β.xDeg β.yDeg (r j 0 - z 0) (r j 1 - z 1)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.anisotropicStencilBasis`. -/
theorem anisotropicStencilBasis_def {ι : Type*} (r : ι → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (h : ℝ) (p : ℕ) (j : ι) (β : BivPosMultiIndex p) :
    anisotropicStencilBasis r z h p j β =
      anisotropicBasisFun h β.xDeg β.yDeg (r j 0 - z 0) (r j 1 - z 1) := by rfl

private lemma norm_fin2_eq_sqrt (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma anisotropicStencilBasis_scale {ι : Type*} (ξ : ι → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) {h : ℝ} (hh : 0 < h) (p : ℕ) (j : ι)
    (β : BivPosMultiIndex p) :
    anisotropicStencilBasis (fun k ↦ z + h • ξ k) z h p j β =
      anisotropicStencilBasis ξ 0 1 p j β := by
  simp only [anisotropicStencilBasis_def, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_sub_cancel_left, sub_zero]
  simpa only [mul_one] using anisotropicBasisFun_scale (h := 1) hh β.xDeg β.yDeg (ξ j 0) (ξ j 1)

/-- Compact-support rank bound for `anisotropicStencilBasis`: invertibility of the moment matrix
requires at least `bivPosMultiIndexSize p` non-center neighbors strictly inside the support disk
`‖r j - z‖ < 2 * h`. -/
theorem bivPosMultiIndexSize_le_card_active_of_isUnit {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (r : ι → EuclideanSpace ℝ (Fin 2)) {z : EuclideanSpace ℝ (Fin 2)}
    {i : ι} (hi : r i = z) {h : ℝ} (hh : 0 < h) (p : ℕ)
    (hunit : IsUnit (diffMomentMatrix s r z (anisotropicStencilBasis r z h p))) :
    bivPosMultiIndexSize p ≤ ((s.erase i).filter fun j ↦ ‖r j - z‖ < 2 * h).card := by
  let s_act := (s.erase i).filter fun j ↦ ‖r j - z‖ < 2 * h
  have hsub : diffMomentMatrix s_act r z (anisotropicStencilBasis r z h p) =
      diffMomentMatrix (s.erase i) r z (anisotropicStencilBasis r z h p) := by
    ext α β; simp only [diffMomentMatrix_apply]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj_not ↦ ?_
    have hge : 2 * h ≤ ‖r j - z‖ := by
      by_contra hlt; exact hj_not (Finset.mem_filter.mpr ⟨hj, not_le.mp hlt⟩)
    rw [norm_fin2_eq_sqrt] at hge
    have hW0 : anisotropicStencilBasis r z h p j β = 0 := by
      rw [anisotropicStencilBasis_def]
      exact anisotropicBasisFun_eq_zero_of_two_mul_le hh β.xDeg β.yDeg hge
    rw [hW0, mul_zero]
  have hunit_act : IsUnit (diffMomentMatrix s_act r z (anisotropicStencilBasis r z h p)) := by
    rwa [hsub, diffMomentMatrix_erase_eq s r hi]
  have hi_not : i ∉ s_act := fun hm ↦ Finset.notMem_erase i _ (Finset.mem_filter.mp hm).1
  have hcard := bivPosMultiIndexSize_le_card_erase_of_isUnit s_act r hi
    (anisotropicStencilBasis r z h p) hunit_act
  simpa [Finset.erase_eq_of_notMem hi_not] using hcard

/-- Solved stencil weights $w_j = \sum_{\beta} W_j^\beta \psi_\beta$. -/
def diffStencilWeights {ι : Type*} {p : ℕ} (W : ι → BivPosMultiIndex p → ℝ)
    (ψ : BivPosMultiIndex p → ℝ) (j : ι) : ℝ := ∑ β, W j β * ψ β

/-- Entry formula for `PaperLib.NumericalAnalysis.diffStencilWeights`. -/
@[simp] theorem diffStencilWeights_apply {ι : Type*} {p : ℕ} (W : ι → BivPosMultiIndex p → ℝ)
    (ψ : BivPosMultiIndex p → ℝ) (j : ι) : diffStencilWeights W ψ j = ∑ β, W j β * ψ β := by
  rfl

/-- Discrete difference-stencil operator
$$L(\varphi)(z) = \sum_{j \in s} (\varphi(r_j) - \varphi(z))\,w_j.$$ -/
def diffStencilOp {ι : Type*} (s : Finset ι) (r : ι → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ j ∈ s, (φ (r j) - φ z) * w j

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.diffStencilOp`. -/
@[simp] theorem diffStencilOp_apply {ι : Type*} (s : Finset ι) (r : ι → EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (w : ι → ℝ) :
    diffStencilOp s r z φ w = ∑ j ∈ s, (φ (r j) - φ z) * w j := by rfl

/-- Every difference-stencil operator annihilates constant functions. -/
theorem diffStencilOp_const {ι : Type*} (s : Finset ι)
    (r : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (w : ι → ℝ) :
    diffStencilOp s r z (fun _ ↦ a) w = 0 := by simp [diffStencilOp_apply]

/-- Nonzero scalar invariance: rescaling `W ↦ c • W` (`c ≠ 0`) leaves solved stencil weights
`diffStencilWeights W ((diffMomentMatrix s r z W)⁻¹ *ᵥ C) j` invariant. -/
theorem diffStencilWeights_smul_invariant {ι : Type*} (s : Finset ι)
    (r : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) {p : ℕ}
    (W : ι → BivPosMultiIndex p → ℝ) (C : BivPosMultiIndex p → ℝ)
    {c : ℝ} (hc : c ≠ 0) (j : ι) :
    diffStencilWeights (c • W) ((diffMomentMatrix s r z (c • W))⁻¹ *ᵥ C) j =
      diffStencilWeights W ((diffMomentMatrix s r z W)⁻¹ *ᵥ C) j := by
  set M := diffMomentMatrix s r z W
  have hM_smul : diffMomentMatrix s r z (c • W) = c • M := by
    ext α β; simp only [diffMomentMatrix_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    dsimp only [M]; rw [diffMomentMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hinv_smul : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
    by_cases hdet : IsUnit M.det
    · refine Matrix.inv_eq_right_inv ?_
      calc (c • M) * (c⁻¹ • M⁻¹)
          = (c * c⁻¹) • (M * M⁻¹) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = (1 : ℝ) • (1 : Matrix (BivPosMultiIndex p) (BivPosMultiIndex p) ℝ) := by
            rw [mul_inv_cancel₀ hc, Matrix.mul_nonsing_inv M hdet]
        _ = 1 := one_smul _ _
    · have hnot : ¬ IsUnit (c • M).det := by
        rw [Matrix.det_smul, IsUnit.mul_iff]; exact fun h ↦ hdet h.2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hnot, Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        smul_zero]
  rw [hM_smul, hinv_smul, Matrix.smul_mulVec]
  simp only [diffStencilWeights_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  calc c * W j β * (c⁻¹ * (M⁻¹ *ᵥ C) β)
      = (c * c⁻¹) * (W j β * (M⁻¹ *ᵥ C) β) := by ring
    _ = W j β * (M⁻¹ *ᵥ C) β := by rw [mul_inv_cancel₀ hc, one_mul]

/-- Moment exactness: if `diffMomentMatrix s r z W *ᵥ ψ = C`, then `diffStencilWeights W ψ`
reproduces every positive scaled Taylor monomial to `C α`. -/
theorem sum_scaledTaylorMonomial_mul_diffStencilWeights {ι : Type*} (s : Finset ι)
    (r : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) {p : ℕ}
    (W : ι → BivPosMultiIndex p → ℝ) (ψ C : BivPosMultiIndex p → ℝ)
    (hsol : diffMomentMatrix s r z W *ᵥ ψ = C) (α : BivPosMultiIndex p) :
    ∑ j ∈ s, scaledTaylorMonomial (α.xDeg, α.yDeg) (r j 0 - z 0) (r j 1 - z 1) *
        diffStencilWeights W ψ j = C α := by
  calc ∑ j ∈ s,
        scaledTaylorMonomial (α.xDeg, α.yDeg) (r j 0 - z 0) (r j 1 - z 1) *
          diffStencilWeights W ψ j
      = ∑ j ∈ s, ∑ β : BivPosMultiIndex p,
          (scaledTaylorMonomial (α.xDeg, α.yDeg) (r j 0 - z 0) (r j 1 - z 1) * W j β) * ψ β :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [diffStencilWeights_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun β _ ↦ by ring
    _ = ∑ β : BivPosMultiIndex p,
          (∑ j ∈ s,
            scaledTaylorMonomial (α.xDeg, α.yDeg) (r j 0 - z 0) (r j 1 - z 1) * W j β) * ψ β := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun β _ ↦ (Finset.sum_mul _ _ _).symm
    _ = (diffMomentMatrix s r z W *ᵥ ψ) α := rfl
    _ = C α := congrFun hsol α

/-- **Exact polynomial reproduction**: whenever `diffMomentMatrix s r z W *ᵥ ψ = C`, for every
bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` with `P.totalDegree ≤ p`,
`diffStencilOp s r z (fun x ↦ MvPolynomial.eval (⇑x) P) (diffStencilWeights W ψ)` equals
$\sum_{\alpha \in \mathcal{I}_p} C_\alpha\,\partial^\alpha P(z)$. -/
theorem diffStencilOp_eq_of_mvPolynomial {ι : Type*} (s : Finset ι)
    (r : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) {p : ℕ}
    (W : ι → BivPosMultiIndex p → ℝ) (ψ C : BivPosMultiIndex p → ℝ)
    (hsol : diffMomentMatrix s r z W *ᵥ ψ = C)
    {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.totalDegree ≤ p) :
    diffStencilOp s r z (fun x ↦ MvPolynomial.eval (⇑x) P) (diffStencilWeights W ψ) =
      ∑ α : BivPosMultiIndex p,
        C α * MvPolynomial.eval (⇑z)
          ((MvPolynomial.pderiv 0)^[α.xDeg] ((MvPolynomial.pderiv 1)^[α.yDeg] P)) := by
  rw [diffStencilOp_apply]
  have hexp : ∀ j ∈ s, (MvPolynomial.eval (⇑(r j)) P - MvPolynomial.eval (⇑z) P) *
      diffStencilWeights W ψ j =
      ∑ α : BivPosMultiIndex p,
        MvPolynomial.eval (⇑z)
          ((MvPolynomial.pderiv 0)^[α.xDeg] ((MvPolynomial.pderiv 1)^[α.yDeg] P)) *
          (scaledTaylorMonomial (α.xDeg, α.yDeg) (r j 0 - z 0) (r j 1 - z 1) *
            diffStencilWeights W ψ j) := fun j _ ↦ by
    rw [mvPolynomial_sub_eval_eq_sum_scaledTaylorMonomial hdeg z (r j), Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.mul_sum, sum_scaledTaylorMonomial_mul_diffStencilWeights s r z W ψ C hsol α,
    mul_comm]

private lemma sum_piSingle_pderiv {p : ℕ} (β : BivPosMultiIndex p)
    (P : MvPolynomial (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (∑ α : BivPosMultiIndex p, Pi.single (M := fun _ ↦ ℝ) β (1 : ℝ) α *
        MvPolynomial.eval (⇑z)
          ((MvPolynomial.pderiv 0)^[α.xDeg] ((MvPolynomial.pderiv 1)^[α.yDeg] P))) =
      MvPolynomial.eval (⇑z)
        ((MvPolynomial.pderiv 0)^[β.xDeg] ((MvPolynomial.pderiv 1)^[β.yDeg] P)) := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro α _ hne; simp [Pi.single_eq_of_ne hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- First-order $\partial_x$ specialization of `diffStencilOp_eq_of_mvPolynomial`. -/
theorem diffStencilOp_eq_pderiv_zero_of_mvPolynomial {ι : Type*} (s : Finset ι)
    (r : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) {p : ℕ} (hp : 1 ≤ p)
    (W : ι → BivPosMultiIndex p → ℝ) (ψ : BivPosMultiIndex p → ℝ)
    (hsol : diffMomentMatrix s r z W *ᵥ ψ = Pi.single (bivIdxDx hp) (1 : ℝ))
    {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.totalDegree ≤ p) :
    diffStencilOp s r z (fun x ↦ MvPolynomial.eval (⇑x) P) (diffStencilWeights W ψ) =
      MvPolynomial.eval (⇑z) (MvPolynomial.pderiv 0 P) := by
  rw [diffStencilOp_eq_of_mvPolynomial s r z W ψ _ hsol hdeg, sum_piSingle_pderiv]; simp [bivIdxDx]

/-- First-order $\partial_y$ specialization of `diffStencilOp_eq_of_mvPolynomial`. -/
theorem diffStencilOp_eq_pderiv_one_of_mvPolynomial {ι : Type*} (s : Finset ι)
    (r : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) {p : ℕ} (hp : 1 ≤ p)
    (W : ι → BivPosMultiIndex p → ℝ) (ψ : BivPosMultiIndex p → ℝ)
    (hsol : diffMomentMatrix s r z W *ᵥ ψ = Pi.single (bivIdxDy hp) (1 : ℝ))
    {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.totalDegree ≤ p) :
    diffStencilOp s r z (fun x ↦ MvPolynomial.eval (⇑x) P) (diffStencilWeights W ψ) =
      MvPolynomial.eval (⇑z) (MvPolynomial.pderiv 1 P) := by
  rw [diffStencilOp_eq_of_mvPolynomial s r z W ψ _ hsol hdeg, sum_piSingle_pderiv]; simp [bivIdxDy]

/-- Algebraic Laplacian $\partial_{xx} + \partial_{yy}$ specialization of
`diffStencilOp_eq_of_mvPolynomial`. -/
theorem diffStencilOp_eq_pderiv_laplacian_of_mvPolynomial {ι : Type*} (s : Finset ι)
    (r : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) {p : ℕ} (hp : 2 ≤ p)
    (W : ι → BivPosMultiIndex p → ℝ) (ψ : BivPosMultiIndex p → ℝ)
    (hsol : diffMomentMatrix s r z W *ᵥ ψ =
      Pi.single (bivIdxDxx hp) (1 : ℝ) + Pi.single (bivIdxDyy hp) (1 : ℝ))
    {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.totalDegree ≤ p) :
    diffStencilOp s r z (fun x ↦ MvPolynomial.eval (⇑x) P) (diffStencilWeights W ψ) =
      MvPolynomial.eval (⇑z)
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
          MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) := by
  rw [diffStencilOp_eq_of_mvPolynomial s r z W ψ _ hsol hdeg]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, sum_piSingle_pderiv, bivIdxDxx,
    bivIdxDyy, MvPolynomial.eval_add]
  rfl

/-- Euclidean Laplacian `Δ` specialization of `diffStencilOp_eq_of_mvPolynomial`. -/
theorem diffStencilOp_eq_laplacian_of_mvPolynomial {ι : Type*} (s : Finset ι)
    (r : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) {p : ℕ} (hp : 2 ≤ p)
    (W : ι → BivPosMultiIndex p → ℝ) (ψ : BivPosMultiIndex p → ℝ)
    (hsol : diffMomentMatrix s r z W *ᵥ ψ =
      Pi.single (bivIdxDxx hp) (1 : ℝ) + Pi.single (bivIdxDyy hp) (1 : ℝ))
    {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.totalDegree ≤ p) :
    diffStencilOp s r z (fun x ↦ MvPolynomial.eval (⇑x) P) (diffStencilWeights W ψ) =
      Δ (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (⇑x) P) z := by
  rw [diffStencilOp_eq_pderiv_laplacian_of_mvPolynomial s r z hp W ψ hsol hdeg,
    laplacian_eval_mvPolynomial]

/-- Homothety factorization of `diffMomentMatrix`: under `r j = z + h • ξ j` and `W j β = W₀ j β`,
`diffMomentMatrix s r z W` equals
`diagonal (fun α ↦ h ^ (α.xDeg + α.yDeg)) * diffMomentMatrix s ξ 0 W₀`. -/
theorem diffMomentMatrix_homothety {ι : Type*} (s : Finset ι)
    (r ξ : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) (h : ℝ)
    (hr : ∀ j ∈ s, r j = z + h • ξ j) {p : ℕ} (W W₀ : ι → BivPosMultiIndex p → ℝ)
    (hW : ∀ j ∈ s, ∀ β, W j β = W₀ j β) :
    diffMomentMatrix s r z W =
      Matrix.diagonal (fun α : BivPosMultiIndex p ↦ h ^ (α.xDeg + α.yDeg)) *
        diffMomentMatrix s ξ 0 W₀ := by
  ext α β
  rw [diffMomentMatrix_apply, Matrix.diagonal_mul, diffMomentMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hdx : r j 0 - z 0 = h * ξ j 0 := by simp [hr j hj]
  have hdy : r j 1 - z 1 = h * ξ j 1 := by simp [hr j hj]
  simp only [hdx, hdy, scaledTaylorMonomial_smul, hW j hj β, WithLp.ofLp_zero, Pi.zero_apply,
    sub_zero]
  ring

private lemma isUnit_diagonal_pow {p : ℕ} {h : ℝ} (hh : h ≠ 0) :
    IsUnit (Matrix.diagonal (fun α : BivPosMultiIndex p ↦ h ^ (α.xDeg + α.yDeg))) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun α _ ↦ pow_ne_zero _ hh)

/-- Homothety preserves invertibility of `diffMomentMatrix` for every `h ≠ 0`. -/
theorem isUnit_diffMomentMatrix_homothety {ι : Type*} (s : Finset ι)
    (r ξ : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) {h : ℝ} (hh : h ≠ 0)
    (hr : ∀ j ∈ s, r j = z + h • ξ j) {p : ℕ} (W W₀ : ι → BivPosMultiIndex p → ℝ)
    (hW : ∀ j ∈ s, ∀ β, W j β = W₀ j β) :
    IsUnit (diffMomentMatrix s r z W) ↔ IsUnit (diffMomentMatrix s ξ 0 W₀) := by
  rw [diffMomentMatrix_homothety s r ξ z h hr W W₀ hW]; exact (isUnit_diagonal_pow hh).mul_left_iff

/-- **Homothety scaling of solved stencil weights**: under `r j = z + h • ξ j` (`h > 0`),
`W j β = W₀ j β`, and an order-`l` homogeneous selector `C` (`∀ α, C α ≠ 0 → α.xDeg + α.yDeg = l`),
the solved weights scale as $w_j(h) = h^{-l} w_{0, j}$. -/
theorem diffStencilWeights_homothety {ι : Type*} (s : Finset ι)
    (r ξ : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2))
    {h : ℝ} (hh : 0 < h) (hr : ∀ j ∈ s, r j = z + h • ξ j) {p l : ℕ}
    (W W₀ : ι → BivPosMultiIndex p → ℝ) (hW : ∀ j β, W j β = W₀ j β)
    (C : BivPosMultiIndex p → ℝ) (hC : ∀ α, C α ≠ 0 → α.xDeg + α.yDeg = l) (j : ι) :
    diffStencilWeights W ((diffMomentMatrix s r z W)⁻¹ *ᵥ C) j =
      h⁻¹ ^ l * diffStencilWeights W₀ ((diffMomentMatrix s ξ 0 W₀)⁻¹ *ᵥ C) j := by
  set D : Matrix (BivPosMultiIndex p) (BivPosMultiIndex p) ℝ :=
    Matrix.diagonal (fun α : BivPosMultiIndex p ↦ h ^ (α.xDeg + α.yDeg))
  set Dinv : Matrix (BivPosMultiIndex p) (BivPosMultiIndex p) ℝ :=
    Matrix.diagonal (fun α : BivPosMultiIndex p ↦ h⁻¹ ^ (α.xDeg + α.yDeg))
  set M₀ : Matrix (BivPosMultiIndex p) (BivPosMultiIndex p) ℝ := diffMomentMatrix s ξ 0 W₀
  have hDD : D * Dinv = 1 := by
    ext α β
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, ← mul_pow, mul_inv_cancel₀ hh.ne', one_pow]
    rfl
  have hM_eq : diffMomentMatrix s r z W = D * M₀ :=
    diffMomentMatrix_homothety s r ξ z h hr W W₀ (fun j _ β ↦ hW j β)
  have hinv_eq : (D * M₀)⁻¹ = M₀⁻¹ * Dinv := by
    by_cases hdet : IsUnit M₀.det
    · refine Matrix.inv_eq_right_inv ?_
      calc (D * M₀) * (M₀⁻¹ * Dinv) = D * (M₀ * M₀⁻¹) * Dinv := by simp only [Matrix.mul_assoc]
        _ = D * 1 * Dinv := by rw [Matrix.mul_nonsing_inv M₀ hdet]
        _ = 1 := by rw [Matrix.mul_one, hDD]
    · have hdet0 : M₀.det = 0 := not_not.mp (mt isUnit_iff_ne_zero.mpr hdet)
      have hnot : ¬ IsUnit (D * M₀).det := by
        rw [Matrix.det_mul, hdet0, mul_zero]; exact not_isUnit_zero
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hnot, Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.zero_mul]
  have hDinvC : Dinv *ᵥ C = h⁻¹ ^ l • C := by
    ext α; simp only [Dinv, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hca : C α = 0
    · simp [hca]
    · rw [hC α hca]
  rw [hM_eq, hinv_eq, ← Matrix.mulVec_mulVec, hDinvC, Matrix.mulVec_smul]
  simp only [diffStencilWeights_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [hW j β]; ring

/-- **$\mathcal{O}(h^{p+1-l})$ Taylor remainder convergence bound**: on a convex set `Ψ ⊆ ℝ²` with
nonempty interior, if `φ ∈ C^{p+1}(Ψ)`, `z ∈ Ψ`, `r j = z + h • ξ j` with `‖ξ j‖ ≤ 2` and
`r j ∈ Ψ`, `diffMomentMatrix s ξ 0 W₀` is invertible, `W j β = W₀ j β`, and `C` is homogeneous
of order `l ≤ p + 1`, then
$$\bigl|L_{p,h}^C(\varphi)(z) - L_\Psi^C(\varphi)(z)\bigr| \le
  \frac{(2\sqrt{2})^{p+1}}{(p+1)!}\,M\,\Bigl(\sum_{j \in s} |w_{0,j}|\Bigr)\,h^{p+1-l}.$$ -/
theorem abs_diffStencilOp_sub_le_of_contDiffOn {ι : Type*}
    {Ψ : Set (EuclideanSpace ℝ (Fin 2))} (hconv : Convex ℝ Ψ)
    (hint : (interior Ψ).Nonempty) {p l : ℕ} (hl : l ≤ p + 1)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ (p + 1) φ Ψ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Ψ) {h : ℝ} (hh : 0 < h)
    (s : Finset ι) (r ξ : ι → EuclideanSpace ℝ (Fin 2))
    (hr : ∀ j ∈ s, r j = z + h • ξ j) (hrΨ : ∀ j ∈ s, r j ∈ Ψ) (hξ : ∀ j ∈ s, ‖ξ j‖ ≤ 2)
    (W W₀ : ι → BivPosMultiIndex p → ℝ) (hW : ∀ j β, W j β = W₀ j β)
    (C : BivPosMultiIndex p → ℝ) (hC : ∀ α, C α ≠ 0 → α.xDeg + α.yDeg = l)
    (hunit : IsUnit (diffMomentMatrix s ξ 0 W₀)) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ β : RadialBasis.MultiIndex 2 (p + 1), ∀ x ∈ Ψ,
      |RadialBasis.multiDerivWithin Ψ β φ x| ≤ M) :
    |diffStencilOp s r z φ (diffStencilWeights W ((diffMomentMatrix s r z W)⁻¹ *ᵥ C)) -
        ∑ α : BivPosMultiIndex p,
          C α * RadialBasis.multiDerivWithin Ψ (bivToMultiIndex α.xDeg α.yDeg rfl) φ z| ≤
      ((2 * Real.sqrt 2) ^ (p + 1) / ((p + 1).factorial : ℝ)) * M *
        (∑ j ∈ s, |diffStencilWeights W₀ ((diffMomentMatrix s ξ 0 W₀)⁻¹ *ᵥ C) j|) *
        h ^ (p + 1 - l) := by
  let w : ι → ℝ := diffStencilWeights W ((diffMomentMatrix s r z W)⁻¹ *ᵥ C)
  let w₀ : ι → ℝ := diffStencilWeights W₀ ((diffMomentMatrix s ξ 0 W₀)⁻¹ *ᵥ C)
  have hunit_r : IsUnit (diffMomentMatrix s r z W) :=
    (isUnit_diffMomentMatrix_homothety s r ξ z hh.ne' hr W W₀ (fun j _ β ↦ hW j β)).mpr hunit
  have hsol : diffMomentMatrix s r z W *ᵥ ((diffMomentMatrix s r z W)⁻¹ *ᵥ C) = C := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit_r), Matrix.one_mulVec]
  have hpoly_sum : (∑ j ∈ s, (RadialBasis.taylorPolyWithin p Ψ z φ (r j) - φ z) * w j) =
      ∑ α : BivPosMultiIndex p,
        C α * RadialBasis.multiDerivWithin Ψ (bivToMultiIndex α.xDeg α.yDeg rfl) φ z := by
    have hexp : ∀ j ∈ s, (RadialBasis.taylorPolyWithin p Ψ z φ (r j) - φ z) * w j =
        ∑ α : BivPosMultiIndex p,
          RadialBasis.multiDerivWithin Ψ (bivToMultiIndex α.xDeg α.yDeg rfl) φ z *
            (scaledTaylorMonomial (α.xDeg, α.yDeg) (r j 0 - z 0) (r j 1 - z 1) * w j) := by
      intro j _
      rw [taylorPolyWithin_eq_add_sum_scaledTaylorMonomial hconv hint
        (hφ.of_le (by exact_mod_cast Nat.le_succ p)) hz (r j), add_sub_cancel_left,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.mul_sum,
      sum_scaledTaylorMonomial_mul_diffStencilWeights s r z W _ C hsol α, mul_comm]
  have hdiff_eq : diffStencilOp s r z φ w -
      ∑ α : BivPosMultiIndex p,
        C α * RadialBasis.multiDerivWithin Ψ (bivToMultiIndex α.xDeg α.yDeg rfl) φ z =
      ∑ j ∈ s, (φ (r j) - RadialBasis.taylorPolyWithin p Ψ z φ (r j)) * w j := by
    rw [← hpoly_sum, diffStencilOp_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrem_j : ∀ j ∈ s,
      |φ (r j) - RadialBasis.taylorPolyWithin p Ψ z φ (r j)| ≤
        ((2 * Real.sqrt 2) ^ (p + 1) / ((p + 1).factorial : ℝ)) * M * h ^ (p + 1) := by
    intro j hj
    have htay := RadialBasis.abs_sub_taylorPolyWithin_le (Nat.le_add_left 1 p) hconv hint hφ
      hz (hrΨ j hj) hM_nonneg fun β t ht ↦
        hM β (z + t • (r j - z)) (hconv.add_smul_sub_mem hz (hrΨ j hj) ht)
    simp only [Nat.add_sub_cancel, Nat.cast_ofNat] at htay
    have hnorm : ‖r j - z‖ ≤ 2 * h := by
      rw [hr j hj, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hξ j hj) hh.le
    have hpow : (Real.sqrt 2) ^ (p + 1) * ‖r j - z‖ ^ (p + 1) ≤
        (2 * Real.sqrt 2) ^ (p + 1) * h ^ (p + 1) := by
      calc (Real.sqrt 2) ^ (p + 1) * ‖r j - z‖ ^ (p + 1)
          ≤ (Real.sqrt 2) ^ (p + 1) * (2 * h) ^ (p + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (by positivity)
        _ = (2 * Real.sqrt 2) ^ (p + 1) * h ^ (p + 1) := by ring
    calc |φ (r j) - RadialBasis.taylorPolyWithin p Ψ z φ (r j)|
        ≤ ((Real.sqrt 2) ^ (p + 1) * ‖r j - z‖ ^ (p + 1)) / ((p + 1).factorial : ℝ) * M := by
          simpa [div_mul_eq_mul_div] using htay
      _ ≤ ((2 * Real.sqrt 2) ^ (p + 1) * h ^ (p + 1)) / ((p + 1).factorial : ℝ) * M := by gcongr
      _ = ((2 * Real.sqrt 2) ^ (p + 1) / ((p + 1).factorial : ℝ)) * M * h ^ (p + 1) := by ring
  have hpow_sub : h⁻¹ ^ l * h ^ (p + 1) = h ^ (p + 1 - l) := by
    obtain ⟨k, hk⟩ : ∃ k, p + 1 = k + l := ⟨p + 1 - l, (Nat.sub_add_cancel hl).symm⟩
    rw [hk, Nat.add_sub_cancel, pow_add]
    calc h⁻¹ ^ l * (h ^ k * h ^ l) = h ^ k * (h⁻¹ * h) ^ l := by ring
      _ = h ^ k := by rw [inv_mul_cancel₀ hh.ne', one_pow, mul_one]
  have hinv_nonneg : (0 : ℝ) ≤ h⁻¹ ^ l := pow_nonneg (inv_nonneg.mpr hh.le) l
  rw [hdiff_eq]
  calc |∑ j ∈ s, (φ (r j) - RadialBasis.taylorPolyWithin p Ψ z φ (r j)) * w j|
      ≤ ∑ j ∈ s, |(φ (r j) - RadialBasis.taylorPolyWithin p Ψ z φ (r j)) * w j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ s, |φ (r j) - RadialBasis.taylorPolyWithin p Ψ z φ (r j)| * (h⁻¹ ^ l * |w₀ j|) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [w, w₀]
        rw [abs_mul, diffStencilWeights_homothety s r ξ z hh hr W W₀ hW C hC j, abs_mul,
          abs_of_nonneg hinv_nonneg]
    _ ≤ ∑ j ∈ s, (((2 * Real.sqrt 2) ^ (p + 1) / ((p + 1).factorial : ℝ)) * M * h ^ (p + 1)) *
          (h⁻¹ ^ l * |w₀ j|) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hrem_j j hj) (by positivity)
    _ = ((2 * Real.sqrt 2) ^ (p + 1) / ((p + 1).factorial : ℝ)) * M * (∑ j ∈ s, |w₀ j|) *
          (h⁻¹ ^ l * h ^ (p + 1)) := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ((2 * Real.sqrt 2) ^ (p + 1) / ((p + 1).factorial : ℝ)) * M * (∑ j ∈ s, |w₀ j|) *
          h ^ (p + 1 - l) := by rw [hpow_sub]

/-- Closed-ball specialization of `abs_diffStencilOp_sub_le_of_contDiffOn` for
`anisotropicStencilBasis`: nodes outside `‖ξ j‖ ≤ 2` have zero anisotropic basis weights and
automatically drop out of the error bound on `Metric.closedBall z (2 * h)`. -/
theorem abs_diffStencilOp_sub_le_anisotropic {ι : Type*}
    {p l : ℕ} (hl : l ≤ p + 1) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} {h : ℝ} (hh : 0 < h)
    (hφ : ContDiffOn ℝ (p + 1) φ (Metric.closedBall z (2 * h)))
    (s : Finset ι) (ξ : ι → EuclideanSpace ℝ (Fin 2))
    (C : BivPosMultiIndex p → ℝ) (hC : ∀ α, C α ≠ 0 → α.xDeg + α.yDeg = l)
    (hunit : IsUnit (diffMomentMatrix s ξ 0 (anisotropicStencilBasis ξ 0 1 p)))
    {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ β : RadialBasis.MultiIndex 2 (p + 1), ∀ x ∈ Metric.closedBall z (2 * h),
      |RadialBasis.multiDerivWithin (Metric.closedBall z (2 * h)) β φ x| ≤ M) :
    let r : ι → EuclideanSpace ℝ (Fin 2) := fun j ↦ z + h • ξ j
    let W := anisotropicStencilBasis r z h p
    let W₀ := anisotropicStencilBasis ξ 0 1 p
    |diffStencilOp s r z φ (diffStencilWeights W ((diffMomentMatrix s r z W)⁻¹ *ᵥ C)) -
        ∑ α : BivPosMultiIndex p,
          C α * RadialBasis.multiDerivWithin (Metric.closedBall z (2 * h))
            (bivToMultiIndex α.xDeg α.yDeg rfl) φ z| ≤
      ((2 * Real.sqrt 2) ^ (p + 1) / ((p + 1).factorial : ℝ)) * M *
        (∑ j ∈ s, |diffStencilWeights W₀ ((diffMomentMatrix s ξ 0 W₀)⁻¹ *ᵥ C) j|) *
        h ^ (p + 1 - l) := by
  intro r W W₀
  let s_act := s.filter fun j ↦ ‖ξ j‖ ≤ 2
  have hW_eq : ∀ j β, W j β = W₀ j β := fun j β ↦ anisotropicStencilBasis_scale ξ z hh p j β
  have hW_zero : ∀ j ∈ s, j ∉ s_act → ∀ β, W₀ j β = 0 := fun j hj hj_not β ↦ by
    have hgt : 2 * 1 ≤ Real.sqrt ((ξ j 0 - 0) ^ 2 + (ξ j 1 - 0) ^ 2) := by
      simp only [sub_zero, ← norm_fin2_eq_sqrt, mul_one]
      by_contra hlt; exact hj_not (Finset.mem_filter.mpr ⟨hj, le_of_lt (not_le.mp hlt)⟩)
    exact anisotropicBasisFun_eq_zero_of_two_mul_le zero_lt_one β.xDeg β.yDeg hgt
  have hM0_eq : diffMomentMatrix s_act ξ 0 W₀ = diffMomentMatrix s ξ 0 W₀ := by
    ext α β; simp only [diffMomentMatrix_apply]
    exact Finset.sum_subset (Finset.filter_subset _ _)
      fun j hj hj_not ↦ by rw [hW_zero j hj hj_not β, mul_zero]
  have hMr_eq : diffMomentMatrix s_act r z W = diffMomentMatrix s r z W := by
    ext α β; simp only [diffMomentMatrix_apply]
    exact Finset.sum_subset (Finset.filter_subset _ _)
      fun j hj hj_not ↦ by rw [hW_eq j β, hW_zero j hj hj_not β, mul_zero]
  have hop_eq : diffStencilOp s r z φ (diffStencilWeights W ((diffMomentMatrix s r z W)⁻¹ *ᵥ C)) =
      diffStencilOp s_act r z φ
        (diffStencilWeights W ((diffMomentMatrix s_act r z W)⁻¹ *ᵥ C)) := by
    rw [← hMr_eq, diffStencilOp_apply, diffStencilOp_apply]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj_not ↦ ?_).symm
    have hw0 : diffStencilWeights W ((diffMomentMatrix s_act r z W)⁻¹ *ᵥ C) j = 0 := by
      simp only [diffStencilWeights_apply]
      exact Finset.sum_eq_zero fun β _ ↦ by rw [hW_eq j β, hW_zero j hj hj_not β, zero_mul]
    rw [hw0, mul_zero]
  have hint : (interior (Metric.closedBall z (2 * h))).Nonempty :=
    ⟨z, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds z (by positivity))⟩
  have hbound := abs_diffStencilOp_sub_le_of_contDiffOn (convex_closedBall z (2 * h)) hint hl hφ
    (Metric.mem_closedBall_self (by positivity)) hh s_act r ξ (fun _ _ ↦ rfl)
    (fun j hj ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hh.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hj).2 hh.le)
    (fun j hj ↦ (Finset.mem_filter.mp hj).2) W W₀ hW_eq C hC (hM0_eq ▸ hunit) hM_nonneg hM
  simp only [hM0_eq] at hbound; rw [hop_eq]; refine hbound.trans ?_
  have hsum_le : (∑ j ∈ s_act,
      |diffStencilWeights W₀ ((diffMomentMatrix s ξ 0 W₀)⁻¹ *ᵥ C) j|) ≤
      ∑ j ∈ s, |diffStencilWeights W₀ ((diffMomentMatrix s ξ 0 W₀)⁻¹ *ᵥ C) j| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  gcongr

/-! ### 4. Embedded Two-Order Difference Indicators -/

/-- Embedded two-order difference indicator $\eta = |L_{\mathrm{high}} - L_{\mathrm{low}}|$. -/
def embeddedDiffIndicator (L_high L_low : ℝ) : ℝ := |L_high - L_low|

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.embeddedDiffIndicator`. -/
theorem embeddedDiffIndicator_def (L_high L_low : ℝ) :
    embeddedDiffIndicator L_high L_low = |L_high - L_low| := by rfl

/-- Error-difference identity: $\eta = |(L_{\mathrm{high}} - L_{\mathrm{exact}}) -
(L_{\mathrm{low}} - L_{\mathrm{exact}})|$. -/
theorem embeddedDiffIndicator_eq_abs_error_sub (L_high L_low L_exact : ℝ) :
    embeddedDiffIndicator L_high L_low = |(L_high - L_exact) - (L_low - L_exact)| := by
  rw [embeddedDiffIndicator_def]; ring_nf

private lemma sum_bivPosMultiIndex_eq_lift {q p : ℕ} (hqp : q ≤ p) (f : BivPosMultiIndex p → ℝ)
    (hf : ∀ α : BivPosMultiIndex p, q < α.xDeg + α.yDeg → f α = 0) :
    (∑ α : BivPosMultiIndex p, f α) = ∑ α : BivPosMultiIndex q, f (bivPosMultiIndexLift hqp α) := by
  have hmap : (∑ α : BivPosMultiIndex q, f (bivPosMultiIndexLift hqp α)) =
      ∑ α ∈ Finset.univ.map (bivPosMultiIndexLift hqp), f α :=
    (Finset.sum_map Finset.univ (bivPosMultiIndexLift hqp) f).symm
  rw [hmap]
  refine (Finset.sum_subset (Finset.subset_univ _) fun α _ hnot ↦ ?_).symm
  have hgt : q < α.xDeg + α.yDeg := by
    by_contra hle
    exact hnot (Finset.mem_map.mpr
      ⟨⟨α.xDeg, α.yDeg, α.one_le_total, not_lt.mp hle⟩, Finset.mem_univ _, by rfl⟩)
  exact hf α hgt

private lemma sum_bivPosMultiIndex_pderiv_eq_lift {q p : ℕ} (hqp : q ≤ p)
    (C : BivPosMultiIndex p → ℝ) (hC : ∀ α : BivPosMultiIndex p, q < α.xDeg + α.yDeg → C α = 0)
    (P : MvPolynomial (Fin 2) ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (∑ α : BivPosMultiIndex p, C α * MvPolynomial.eval (⇑z)
        ((MvPolynomial.pderiv 0)^[α.xDeg] ((MvPolynomial.pderiv 1)^[α.yDeg] P))) =
      ∑ α : BivPosMultiIndex q, C (bivPosMultiIndexLift hqp α) * MvPolynomial.eval (⇑z)
        ((MvPolynomial.pderiv 0)^[α.xDeg] ((MvPolynomial.pderiv 1)^[α.yDeg] P)) :=
  sum_bivPosMultiIndex_eq_lift hqp _ fun α hgt ↦ by rw [hC α hgt, zero_mul]

/-- Vanishing of `embeddedDiffIndicator` on polynomials `P` of total degree at most `q` when
`q ≤ p` and the selector `C` vanishes above degree `q`. -/
theorem embeddedDiffIndicator_eq_zero_of_mvPolynomial {ι : Type*} (s : Finset ι)
    (r : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) {q p : ℕ}
    (hqp : q ≤ p) (W_high : ι → BivPosMultiIndex p → ℝ) (W_low : ι → BivPosMultiIndex q → ℝ)
    (ψ_high C : BivPosMultiIndex p → ℝ) (ψ_low : BivPosMultiIndex q → ℝ)
    (hC : ∀ α : BivPosMultiIndex p, q < α.xDeg + α.yDeg → C α = 0)
    (hsol_high : diffMomentMatrix s r z W_high *ᵥ ψ_high = C)
    (hsol_low : diffMomentMatrix s r z W_low *ᵥ ψ_low = fun α ↦ C (bivPosMultiIndexLift hqp α))
    {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.totalDegree ≤ q) :
    embeddedDiffIndicator
        (diffStencilOp s r z (fun x ↦ MvPolynomial.eval (⇑x) P) (diffStencilWeights W_high ψ_high))
        (diffStencilOp s r z (fun x ↦ MvPolynomial.eval (⇑x) P)
          (diffStencilWeights W_low ψ_low)) = 0 := by
  rw [embeddedDiffIndicator_def,
    diffStencilOp_eq_of_mvPolynomial s r z W_high ψ_high C hsol_high (hdeg.trans hqp),
    diffStencilOp_eq_of_mvPolynomial s r z W_low ψ_low _ hsol_low hdeg,
    sum_bivPosMultiIndex_pderiv_eq_lift hqp C hC P z, sub_self, abs_zero]

/-- Exact lower-order truncation error identity: on polynomials `P` of total degree at most `p`,
the embedded indicator equals $|L_{\mathrm{low}}(P)(z) - L_{\mathrm{exact}}(P)(z)|$. -/
theorem embeddedDiffIndicator_eq_lower_error_of_mvPolynomial {ι : Type*} (s : Finset ι)
    (r : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) {q p : ℕ}
    (hqp : q ≤ p) (W_high : ι → BivPosMultiIndex p → ℝ) (W_low : ι → BivPosMultiIndex q → ℝ)
    (ψ_high C : BivPosMultiIndex p → ℝ) (ψ_low : BivPosMultiIndex q → ℝ)
    (hC : ∀ α : BivPosMultiIndex p, q < α.xDeg + α.yDeg → C α = 0)
    (hsol_high : diffMomentMatrix s r z W_high *ᵥ ψ_high = C)
    {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.totalDegree ≤ p) :
    embeddedDiffIndicator
        (diffStencilOp s r z (fun x ↦ MvPolynomial.eval (⇑x) P) (diffStencilWeights W_high ψ_high))
        (diffStencilOp s r z (fun x ↦ MvPolynomial.eval (⇑x) P) (diffStencilWeights W_low ψ_low)) =
      |diffStencilOp s r z (fun x ↦ MvPolynomial.eval (⇑x) P) (diffStencilWeights W_low ψ_low) -
        ∑ α : BivPosMultiIndex q, C (bivPosMultiIndexLift hqp α) * MvPolynomial.eval (⇑z)
          ((MvPolynomial.pderiv 0)^[α.xDeg] ((MvPolynomial.pderiv 1)^[α.yDeg] P))| := by
  rw [embeddedDiffIndicator_def,
    diffStencilOp_eq_of_mvPolynomial s r z W_high ψ_high C hsol_high hdeg,
    sum_bivPosMultiIndex_pderiv_eq_lift hqp C hC P z, abs_sub_comm]

/-- Reverse and direct triangle inequalities for `embeddedDiffIndicator`:
$\bigl||\varepsilon_{\mathrm{low}}| - |\varepsilon_{\mathrm{high}}|\bigr| \le \eta \le
|\varepsilon_{\mathrm{low}}| + |\varepsilon_{\mathrm{high}}|$. -/
theorem abs_embeddedDiffIndicator_sub_abs_le (L_high L_low L_exact : ℝ) :
    |(|L_low - L_exact| - |L_high - L_exact|)| ≤ embeddedDiffIndicator L_high L_low ∧
      embeddedDiffIndicator L_high L_low ≤ |L_low - L_exact| + |L_high - L_exact| := by
  rw [embeddedDiffIndicator_eq_abs_error_sub L_high L_low L_exact]
  refine ⟨?_, ?_⟩
  · rw [abs_sub_comm (L_high - L_exact) (L_low - L_exact)]; exact abs_abs_sub_abs_le _ _
  · rw [add_comm |L_low - L_exact|]; exact abs_sub (L_high - L_exact) (L_low - L_exact)

/-! ### 5. Concrete Six-Point Symmetric Stencil Invertibility Witness -/

/-- Six-point symmetric unit-circle stencil on `ℝ²` consisting of `(±1, 0)`, `(0, ±1)`, and
`±(3/5, 4/5)`. -/
noncomputable def labfmSixPointStencil : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![-1, 0]
  | 2 => WithLp.toLp 2 ![0, 1]
  | 3 => WithLp.toLp 2 ![0, -1]
  | 4 => WithLp.toLp 2 ![3 / 5, 4 / 5]
  | 5 => WithLp.toLp 2 ![-3 / 5, -4 / 5]

/-- Unit-scale order-2 anisotropic Wendland--Hermite basis evaluated on `labfmSixPointStencil`. -/
noncomputable def labfmSixPointBasis (j : Fin 6) (β : BivPosMultiIndex 2) : ℝ :=
  anisotropicBasisFun 1 β.xDeg β.yDeg (labfmSixPointStencil j 0) (labfmSixPointStencil j 1)

/-- Order-2 moment matrix of `labfmSixPointStencil` at the origin with smoothing length `h = 1`. -/
noncomputable def labfmMomentMatrix : Matrix (BivPosMultiIndex 2) (BivPosMultiIndex 2) ℝ :=
  diffMomentMatrix Finset.univ labfmSixPointStencil 0 labfmSixPointBasis

private lemma hermiteℝ_eval_zero (x : ℝ) : (TauCeti.hermiteℝ 0).eval x = 1 := by simp

private lemma hermiteℝ_eval_one (x : ℝ) : (TauCeti.hermiteℝ 1).eval x = x := by simp

private lemma hermiteℝ_eval_two (x : ℝ) : (TauCeti.hermiteℝ 2).eval x = x ^ 2 - 1 := by
  rw [TauCeti.eval_hermiteℝ, Polynomial.hermite_succ]; simp; ring

private lemma anisotropicBasisFun_unit_circle {dx dy : ℝ} (hunit : dx ^ 2 + dy ^ 2 = 1)
    (β₁ β₂ : ℕ) :
    anisotropicBasisFun 1 β₁ β₂ dx dy =
      (3 / 16 : ℝ) * (TauCeti.hermiteℝ β₁).eval dx * (TauCeti.hermiteℝ β₂).eval dy := by
  have hw : wendlandC2Window 1 = 3 / 16 := by rw [wendlandC2Window_eq]; norm_num
  rw [anisotropicBasisFun_eq_hermiteℝ zero_lt_one, hunit, Real.sqrt_one, div_one, hw, div_one,
    div_one]

/-- Invertibility of the `5 × 5` order-2 moment matrix `labfmMomentMatrix` on the six-point
symmetric stencil `labfmSixPointStencil`. -/
theorem isUnit_labfmMomentMatrix_sixPoint : IsUnit labfmMomentMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let e5 : Fin (bivPosMultiIndexSize 2) ≃ Fin 5 :=
    finCongr (by decide : bivPosMultiIndexSize 2 = 5)
  have he0 : (bivPosMultiIndexEquiv 2).symm (e5.symm 0) = bivIdxDx (by decide) :=
    (bivPosMultiIndexEquiv 2).symm_apply_eq.mpr (by ext; simp [e5])
  have he1 : (bivPosMultiIndexEquiv 2).symm (e5.symm 1) = bivIdxDy (by decide) :=
    (bivPosMultiIndexEquiv 2).symm_apply_eq.mpr (by ext; simp [e5])
  have he2 : (bivPosMultiIndexEquiv 2).symm (e5.symm 2) = bivIdxDxx (by decide) :=
    (bivPosMultiIndexEquiv 2).symm_apply_eq.mpr (by ext; simp [e5])
  have he3 : (bivPosMultiIndexEquiv 2).symm (e5.symm 3) = bivIdxDxy (by decide) :=
    (bivPosMultiIndexEquiv 2).symm_apply_eq.mpr (by ext; simp [e5])
  have he4 : (bivPosMultiIndexEquiv 2).symm (e5.symm 4) = bivIdxDyy (by decide) :=
    (bivPosMultiIndexEquiv 2).symm_apply_eq.mpr (by ext; simp [e5])
  let rowTerm (α β : BivPosMultiIndex 2) : ℝ :=
    (∑ j : Fin 6, scaledTaylorMonomial (α.xDeg, α.yDeg) (labfmSixPointStencil j 0)
        (labfmSixPointStencil j 1) * labfmSixPointBasis j β) * v β
  have hrow : ∀ α : BivPosMultiIndex 2,
      rowTerm α (bivIdxDx (by decide)) + rowTerm α (bivIdxDy (by decide)) +
        rowTerm α (bivIdxDxx (by decide)) + rowTerm α (bivIdxDxy (by decide)) +
        rowTerm α (bivIdxDyy (by decide)) = 0 := by
    intro α; have hmul_α := congrFun hv_mul α
    simp only [Matrix.mulVec, dotProduct, labfmMomentMatrix, diffMomentMatrix_apply,
      Pi.zero_apply, WithLp.ofLp_zero, sub_zero] at hmul_α
    rw [← (bivPosMultiIndexEquiv 2).symm.sum_comp, ← e5.symm.sum_comp, Fin.sum_univ_five,
      he0, he1, he2, he3, he4] at hmul_α
    dsimp only [rowTerm]; linarith
  have hunit_j : ∀ j : Fin 6,
      labfmSixPointStencil j 0 ^ 2 + labfmSixPointStencil j 1 ^ 2 = 1 := fun j ↦ by
    fin_cases j <;> simp [labfmSixPointStencil] <;> norm_num
  have hbasis_eval : ∀ (j : Fin 6) (β : BivPosMultiIndex 2),
      labfmSixPointBasis j β =
        (3 / 16 : ℝ) * (TauCeti.hermiteℝ β.xDeg).eval (labfmSixPointStencil j 0) *
          (TauCeti.hermiteℝ β.yDeg).eval (labfmSixPointStencil j 1) := fun j β ↦
    anisotropicBasisFun_unit_circle (hunit_j j) β.xDeg β.yDeg
  have r0 := hrow (bivIdxDx (by decide))
  have r1 := hrow (bivIdxDy (by decide))
  have r2 := hrow (bivIdxDxx (by decide))
  have r3 := hrow (bivIdxDxy (by decide))
  have r4 := hrow (bivIdxDyy (by decide))
  simp only [rowTerm, Fin.sum_univ_six, hbasis_eval, scaledTaylorMonomial_def, bivIdxDx, bivIdxDy,
    bivIdxDxx, bivIdxDxy, bivIdxDyy, hermiteℝ_eval_zero, hermiteℝ_eval_one, hermiteℝ_eval_two,
    labfmSixPointStencil] at r0 r1 r2 r3 r4
  norm_num at r0 r1 r2 r3 r4
  apply hv_ne; ext ⟨a, b, h1, h2⟩
  match a, b, h1, h2 with
  | 1, 0, _, _ | 0, 1, _, _ | 2, 0, _, _ | 1, 1, _, _ | 0, 2, _, _ =>
    simp only [Pi.zero_apply]; linarith
  | 0, 0, _, _ | 0, _ + 3, _, _ | 1, _ + 2, _, _ | 2, _ + 1, _, _ | _ + 3, _, _, _ => omega

/-- Scaled six-point symmetric stencil invertibility at any center `z ∈ ℝ²` and smoothing
length `h > 0`. -/
theorem isUnit_diffMomentMatrix_labfmSixPoint_scale (z : EuclideanSpace ℝ (Fin 2))
    {h : ℝ} (hh : 0 < h) :
    let r : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun j ↦ z + h • labfmSixPointStencil j
    IsUnit (diffMomentMatrix Finset.univ r z (anisotropicStencilBasis r z h 2)) := by
  intro r
  have hr : ∀ j ∈ (Finset.univ : Finset (Fin 6)), r j = z + h • labfmSixPointStencil j :=
    fun _ _ ↦ rfl
  have hW : ∀ j ∈ (Finset.univ : Finset (Fin 6)), ∀ β : BivPosMultiIndex 2,
      anisotropicStencilBasis r z h 2 j β = labfmSixPointBasis j β := fun j _ β ↦ by
    change anisotropicStencilBasis (fun k ↦ z + h • labfmSixPointStencil k) z h 2 j β =
      labfmSixPointBasis j β
    rw [anisotropicStencilBasis_scale labfmSixPointStencil z hh 2 j β]
    simp only [anisotropicStencilBasis_def, WithLp.ofLp_zero, Pi.zero_apply, sub_zero]; rfl
  rw [isUnit_diffMomentMatrix_homothety Finset.univ r labfmSixPointStencil z hh.ne' hr
    (anisotropicStencilBasis r z h 2) labfmSixPointBasis hW]
  exact isUnit_labfmMomentMatrix_sixPoint

end PaperLib.NumericalAnalysis

end
