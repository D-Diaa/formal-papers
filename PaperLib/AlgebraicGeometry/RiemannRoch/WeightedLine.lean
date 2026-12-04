/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.CartanMatrix.Coxeter

/-!
# Rank Invariance, Riemann–Roch Slope Shift, and Coxeter Order Witnesses

Building on `PaperLib.AlgebraicGeometry.WeightedProjectiveLine.CartanMatrix.Coxeter`, this
module establishes the K-theoretic rank and weighted degree linear forms on
`AlgebraicGeometry.StringGroup.CanonicalIndex p → ℤ`, the additive orbifold Riemann–Roch slope
shift under the Coxeter transformation, the infinite-order criterion whenever
$\delta_p(\vec{\omega}_p) \neq 0$, and separating Kronecker versus tubular witnesses. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.canonicalRankForm`: the rank linear form
  $\mathrm{rk}_p(u) = \sum_{y \in I_{\mathrm{can}}(p)} u_y$ on `CanonicalIndex p → ℤ`.
* `PaperLib.AlgebraicGeometry.canonicalDegreeForm`: the weighted degree linear form
  $\deg_p(u) = \sum_{y \in I_{\mathrm{can}}(p)} \delta_p(y)\, u_y$ on `CanonicalIndex p → ℤ`.
* `PaperLib.AlgebraicGeometry.canonicalRankWitness`,
  `PaperLib.AlgebraicGeometry.canonicalDegreeWitness`: dual witness vectors
  $u_0 = e_0 - e_{\vec{c}}$ and $w_0$ satisfying $H_p^{\mathsf{T}} u_0 = \mathbf{1}$ and
  $H_p^{\mathsf{T}} w_0 = d$.

## Main results

* `PaperLib.AlgebraicGeometry.transpose_canonicalCartanMatrix_mulVec_canonicalRankWitness`,
  `PaperLib.AlgebraicGeometry.canonicalCartanMatrix_mulVec_canonicalRankWitness`,
  `PaperLib.AlgebraicGeometry.transpose_canonicalCartanMatrix_mulVec_canonicalDegreeWitness`,
  `PaperLib.AlgebraicGeometry.canonicalCartanMatrix_mulVec_canonicalDegreeWitness`,
  `PaperLib.AlgebraicGeometry.transpose_canonicalCoxeterMatrix_mulVec_ones`,
  `PaperLib.AlgebraicGeometry.transpose_canonicalCoxeterMatrix_mulVec_degree`: dual witness
  evaluations and transpose Coxeter actions on $\mathbf{1}$ and the degree vector $d$.
* `PaperLib.AlgebraicGeometry.canonicalRankForm_coxeter`,
  `PaperLib.AlgebraicGeometry.canonicalDegreeForm_coxeter`,
  `PaperLib.AlgebraicGeometry.canonicalRankForm_coxeter_pow`,
  `PaperLib.AlgebraicGeometry.canonicalDegreeForm_coxeter_pow`,
  `PaperLib.AlgebraicGeometry.canonicalRankForm_coxeter_zpow`,
  `PaperLib.AlgebraicGeometry.canonicalDegreeForm_coxeter_zpow`,
  `PaperLib.AlgebraicGeometry.canonicalRankForm_coxeterInv`,
  `PaperLib.AlgebraicGeometry.canonicalDegreeForm_coxeterInv`: Coxeter rank invariance and
  additive Riemann–Roch slope shift
  $\deg_p(\Phi_p^m u) = \deg_p(u) + m\,\delta_p(\vec{\omega}_p)\,\mathrm{rk}_p(u)$ for all
  $m \in \mathbb{Z}$.
* `PaperLib.AlgebraicGeometry.not_isOfFinOrder_canonicalCoxeterGL_of_degree_dualizing_ne_zero`:
  infinite multiplicative order of `canonicalCoxeterGL p` whenever
  $\delta_p(\vec{\omega}_p) \neq 0$.
* `PaperLib.AlgebraicGeometry.not_isOfFinOrder_canonicalCoxeterGL_one_one`,
  `PaperLib.AlgebraicGeometry.orderOf_canonicalCoxeterGL_four_twos`,
  `PaperLib.AlgebraicGeometry.isOfFinOrder_canonicalCoxeterGL_four_twos`: infinite Coxeter order
  for domestic Kronecker weights `![1, 1]` versus exact Coxeter order `2` for tubular weights
  `![2, 2, 2, 2]`.

## References

* W. Geigle and H. Lenzing, *A class of weighted projective curves arising in representation theory
  of finite-dimensional algebras* (1987), Singularities, Representation of Algebras, and Vector
  Bundles (Lambrecht, 1985), Lecture Notes in Mathematics 1273, 265-297, Sections 1-5.
* C. M. Ringel, *Tame Algebras and Integral Quadratic Forms* (1984), Lecture Notes in Mathematics
  1099, Sections 2.4 and 3.7.
* H. Lenzing, *Weighted projective lines and applications* (2011), Representations of Algebras and
  Related Topics, EMS Series of Congress Reports, 153-187, Sections 1-3.
* I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory* (2006), London Mathematical Society
  Student Texts 65, Cambridge University Press, Chapters III and VII, ISBN 978-0-521-58423-4.
* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras* (1995),
  Cambridge Studies in Advanced Mathematics 36, Cambridge University Press, Chapters VII-VIII,
  ISBN 978-0-521-41134-9.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52, Ch. IV,
  Section 1, ISBN 0-387-90244-9, MR463157.

## Tags

weighted projective line, Geigle-Lenzing string group, Coxeter transformation, Riemann-Roch,
slope shift, K-theory
-/

public section

open Matrix AlgebraicGeometry AlgebraicGeometry.StringGroup

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Rank linear form, weighted degree form, and Riemann–Roch slope shift -/

section RankAndDegree

/-- The rank linear form $\mathrm{rk}_p(u) = \sum_{y \in I_{\mathrm{can}}(p)} u_y$ on
`CanonicalIndex p → ℤ`. -/
def canonicalRankForm {t : ℕ} (p : Fin t → ℕ) : (CanonicalIndex p → ℤ) →ₗ[ℤ] ℤ where
  toFun u := ∑ y : CanonicalIndex p, u y
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- Evaluation of `canonicalRankForm p` as the sum of coordinates. -/
@[grind =] theorem canonicalRankForm_apply {t : ℕ} (p : Fin t → ℕ)
    (u : CanonicalIndex p → ℤ) : canonicalRankForm p u = ∑ y : CanonicalIndex p, u y := by rfl

/-- `canonicalRankForm p` evaluates a basis vector `Pi.single y c` to `c`. -/
@[simp, grind =] theorem canonicalRankForm_single {t : ℕ} (p : Fin t → ℕ)
    (y : CanonicalIndex p) (c : ℤ) : canonicalRankForm p (Pi.single y c) = c := by
  rw [canonicalRankForm_apply]
  simp

/-- `canonicalRankForm p` evaluates a constant vector `fun _ ↦ c` to `|I_can(p)| * c`. -/
theorem canonicalRankForm_const {t : ℕ} (p : Fin t → ℕ) (c : ℤ) :
    canonicalRankForm p (fun _ ↦ c) = (Fintype.card (CanonicalIndex p) : ℤ) * c := by
  rw [canonicalRankForm_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Dot-product pairing representation of `canonicalRankForm p` with the all-ones vector. -/
theorem canonicalRankForm_eq_dotProduct_ones {t : ℕ} (p : Fin t → ℕ)
    (u : CanonicalIndex p → ℤ) :
    canonicalRankForm p u = (fun _ : CanonicalIndex p ↦ (1 : ℤ)) ⬝ᵥ u := by
  simp [canonicalRankForm_apply, dotProduct]

/-- The weighted degree linear form
$\deg_p(u) = \sum_{y \in I_{\mathrm{can}}(p)} \delta_p(y)\, u_y$ on `CanonicalIndex p → ℤ`. -/
def canonicalDegreeForm {t : ℕ} (p : Fin t → ℕ) : (CanonicalIndex p → ℤ) →ₗ[ℤ] ℤ where
  toFun u := ∑ y : CanonicalIndex p, StringGroup.degree p y.toStringGroup * u y
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_left_comm]

/-- Evaluation of `canonicalDegreeForm p` as a weighted sum of coordinates. -/
@[grind =] theorem canonicalDegreeForm_apply {t : ℕ} (p : Fin t → ℕ)
    (u : CanonicalIndex p → ℤ) :
    canonicalDegreeForm p u =
      ∑ y : CanonicalIndex p, StringGroup.degree p y.toStringGroup * u y := by rfl

/-- `canonicalDegreeForm p` evaluates a basis vector `Pi.single y c` to
`StringGroup.degree p y.toStringGroup * c`. -/
@[simp, grind =] theorem canonicalDegreeForm_single {t : ℕ} (p : Fin t → ℕ)
    (y : CanonicalIndex p) (c : ℤ) :
    canonicalDegreeForm p (Pi.single y c) = StringGroup.degree p y.toStringGroup * c := by
  rw [canonicalDegreeForm_apply,
    Fintype.sum_eq_single y fun z hz ↦ by simp [Pi.single_eq_of_ne hz]]
  simp

/-- Dot-product pairing representation of `canonicalDegreeForm p` with the vertex degree
vector. -/
theorem canonicalDegreeForm_eq_dotProduct_degree {t : ℕ} (p : Fin t → ℕ)
    (u : CanonicalIndex p → ℤ) :
    canonicalDegreeForm p u =
      (fun y : CanonicalIndex p ↦ StringGroup.degree p y.toStringGroup) ⬝ᵥ u := by
  simp [canonicalDegreeForm_apply, dotProduct]

/-- Dual witness vector $u_0 = e_0 - e_{\vec{c}}$ for `canonicalRankForm p`. -/
def canonicalRankWitness {t : ℕ} (p : Fin t → ℕ) : CanonicalIndex p → ℤ :=
  Pi.single .zero 1 - Pi.single .top 1

/-- The `.zero` coordinate of `canonicalRankWitness p` is `1`. -/
@[simp, grind =] theorem canonicalRankWitness_zero {t : ℕ} (p : Fin t → ℕ) :
    canonicalRankWitness p .zero = 1 := by
  simp [canonicalRankWitness]

/-- Every interior arm coordinate of `canonicalRankWitness p` is `0`. -/
@[simp, grind =] theorem canonicalRankWitness_arm {t : ℕ} (p : Fin t → ℕ) (i : Fin t)
    (s : Fin (p i - 1)) : canonicalRankWitness p (.arm i s) = 0 := by
  simp [canonicalRankWitness]

/-- The `.top` coordinate of `canonicalRankWitness p` is `-1`. -/
@[simp, grind =] theorem canonicalRankWitness_top {t : ℕ} (p : Fin t → ℕ) :
    canonicalRankWitness p .top = -1 := by
  simp [canonicalRankWitness]

/-- The dual rank witness vector `canonicalRankWitness p` is nonzero for every `p`. -/
theorem canonicalRankWitness_ne_zero {t : ℕ} (p : Fin t → ℕ) :
    canonicalRankWitness p ≠ 0 := by
  intro h
  have h0 := congrFun h .zero
  simp at h0

/-- The rank linear form vanishes on the dual rank witness vector $u_0 = e_0 - e_{\vec{c}}$. -/
@[simp, grind =] theorem canonicalRankForm_canonicalRankWitness {t : ℕ} (p : Fin t → ℕ) :
    canonicalRankForm p (canonicalRankWitness p) = 0 := by
  change canonicalRankForm p (Pi.single .zero 1 - Pi.single .top 1) = 0
  rw [map_sub, canonicalRankForm_single, canonicalRankForm_single, sub_self]

/-- Dual witness vector $w_0 \in \mathbb{Z}^{I_{\mathrm{can}}(p)}$ for `canonicalDegreeForm p`,
taking value `0` at `.zero`, $\delta_p(\vec{x}_i)$ on arm `i`, and
$-\bar{p} - \delta_p(\vec{\omega}_p)$ at `.top`. -/
def canonicalDegreeWitness {t : ℕ} (p : Fin t → ℕ) : CanonicalIndex p → ℤ
  | .zero => 0
  | .arm i _ => StringGroup.degree p (StringGroup.gen p i)
  | .top => -(lcmWeight p : ℤ) - StringGroup.degree p (StringGroup.dualizing p)

/-- The `.zero` coordinate of `canonicalDegreeWitness p` is `0`. -/
@[simp, grind =] theorem canonicalDegreeWitness_zero {t : ℕ} (p : Fin t → ℕ) :
    canonicalDegreeWitness p .zero = 0 := by rfl

/-- The `.arm i s` coordinate of `canonicalDegreeWitness p` is
`StringGroup.degree p (StringGroup.gen p i)`. -/
@[simp, grind =] theorem canonicalDegreeWitness_arm {t : ℕ} (p : Fin t → ℕ) (i : Fin t)
    (s : Fin (p i - 1)) :
    canonicalDegreeWitness p (.arm i s) = StringGroup.degree p (StringGroup.gen p i) := by rfl

/-- The `.top` coordinate of `canonicalDegreeWitness p` is
`-(lcmWeight p : ℤ) - StringGroup.degree p (StringGroup.dualizing p)`. -/
@[simp, grind =] theorem canonicalDegreeWitness_top {t : ℕ} (p : Fin t → ℕ) :
    canonicalDegreeWitness p .top =
      -(lcmWeight p : ℤ) - StringGroup.degree p (StringGroup.dualizing p) := by rfl

/-- Transpose evaluation $H_p^{\mathsf{T}} u_0 = \mathbf{1}$. -/
@[grind =] theorem transpose_canonicalCartanMatrix_mulVec_canonicalRankWitness
    {t : ℕ} (p : Fin t → ℕ) :
    (canonicalCartanMatrix p).transpose *ᵥ canonicalRankWitness p = fun _ ↦ 1 := by
  ext z
  rw [Matrix.mulVec, dotProduct, CanonicalIndex.sum_univ]
  cases z <;> simp

/-- Forward evaluation $H_p u_0 = -\mathbf{1}$. -/
@[grind =] theorem canonicalCartanMatrix_mulVec_canonicalRankWitness
    {t : ℕ} (p : Fin t → ℕ) :
    canonicalCartanMatrix p *ᵥ canonicalRankWitness p = fun _ ↦ -1 := by
  ext y
  rw [Matrix.mulVec, dotProduct, CanonicalIndex.sum_univ]
  cases y <;> simp

private lemma degree_and_witness_eq_zero_of_not_pos {t : ℕ} {p : Fin t → ℕ}
    (hnot : ¬ ∀ i, 0 < p i) : StringGroup.degree p = 0 ∧ canonicalDegreeWitness p = 0 := by
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  have hlcm : lcmWeight p = 0 :=
    Nat.eq_zero_of_zero_dvd (Nat.eq_zero_of_le_zero hi₀ ▸ dvd_lcmWeight p i₀)
  have hdeg : StringGroup.degree p = 0 := by
    ext i <;> simp [StringGroup.degree_gen, StringGroup.degree_canonical, hlcm]
  exact ⟨hdeg, by ext y; cases y <;> simp [hdeg, hlcm]⟩

private lemma sum_arm_degree_gen_of_pos {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    (∑ i : Fin t, (∑ _s : Fin (p i - 1), StringGroup.degree p (StringGroup.gen p i))) =
      2 * (lcmWeight p : ℤ) + StringGroup.degree p (StringGroup.dualizing p) := by
  have hdual :=
    congrArg (StringGroup.degree p) (StringGroup.dualizing_eq_neg_two_canonical_add_sum hp)
  rw [map_add, map_zsmul, map_sum, StringGroup.degree_canonical] at hdual
  simp only [map_nsmul, nsmul_eq_mul, smul_eq_mul] at hdual
  have hconst : ∀ i : Fin t,
      (∑ _s : Fin (p i - 1), StringGroup.degree p (StringGroup.gen p i)) =
        ((p i - 1 : ℕ) : ℤ) * StringGroup.degree p (StringGroup.gen p i) :=
    fun i ↦ by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hconst]
  linarith

private lemma sum_fin_indicator_le {m : ℕ} (s : Fin m) :
    (∑ r : Fin m, if r.1 ≤ s.1 then (1 : ℤ) else 0) = (s.1 : ℤ) + 1 ∧
      (∑ r : Fin m, if s.1 ≤ r.1 then (1 : ℤ) else 0) = ((m - s.1 : ℕ) : ℤ) := by
  have h1 : ∀ r : Fin m, (if r.1 ≤ s.1 then (1 : ℤ) else 0) = if r ≤ s then 1 else 0 :=
    fun r ↦ ite_congr (propext Fin.le_def.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h2 : ∀ r : Fin m, (if s.1 ≤ r.1 then (1 : ℤ) else 0) = if s ≤ r then 1 else 0 :=
    fun r ↦ ite_congr (propext Fin.le_def.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp_rw [h1, h2]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      show Finset.univ.filter (fun r : Fin m ↦ r ≤ s) = Finset.Iic s by ext r; simp,
      Fin.card_Iic, Nat.cast_add, Nat.cast_one]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      show Finset.univ.filter (fun r : Fin m ↦ s ≤ r) = Finset.Ici s by ext r; simp, Fin.card_Ici]

/-- Transpose evaluation $H_p^{\mathsf{T}} w_0 = d$, where $d_y = \delta_p(y)$. -/
@[grind =] theorem transpose_canonicalCartanMatrix_mulVec_canonicalDegreeWitness
    {t : ℕ} (p : Fin t → ℕ) :
    (canonicalCartanMatrix p).transpose *ᵥ canonicalDegreeWitness p =
      fun y ↦ StringGroup.degree p y.toStringGroup := by
  by_cases hp : ∀ i, 0 < p i
  · ext z
    rw [Matrix.mulVec, dotProduct, CanonicalIndex.sum_univ]
    cases z with
    | zero => simp
    | arm i s =>
      simp only [Matrix.transpose_apply, canonicalDegreeWitness_zero, mul_zero, zero_add,
        canonicalCartanMatrix_top_arm, canonicalCartanMatrix_arm_arm, canonicalDegreeWitness_arm,
        CanonicalIndex.toStringGroup_arm, map_nsmul, nsmul_eq_mul, zero_mul, add_zero]
      rw [Fintype.sum_eq_single i fun j hji ↦ by simp [hji]]
      simp only [true_and, ← Finset.sum_mul, (sum_fin_indicator_le s).1, Nat.cast_add,
        Nat.cast_one]
    | top =>
      simp only [Matrix.transpose_apply, canonicalDegreeWitness_zero, mul_zero, zero_add,
        canonicalCartanMatrix_arm_top, one_mul, canonicalCartanMatrix_self,
        canonicalDegreeWitness_top, CanonicalIndex.toStringGroup_top, StringGroup.degree_canonical,
        canonicalDegreeWitness_arm]
      rw [sum_arm_degree_gen_of_pos hp]
      ring
  · obtain ⟨hdeg0, hw0⟩ := degree_and_witness_eq_zero_of_not_pos hp
    ext y
    simp [hw0, hdeg0]

/-- Forward evaluation $H_p w_0 = -d - \delta_p(\vec{\omega}_p)\mathbf{1}$. -/
@[grind =] theorem canonicalCartanMatrix_mulVec_canonicalDegreeWitness
    {t : ℕ} (p : Fin t → ℕ) :
    canonicalCartanMatrix p *ᵥ canonicalDegreeWitness p =
      fun y ↦ -StringGroup.degree p y.toStringGroup -
        StringGroup.degree p (StringGroup.dualizing p) := by
  by_cases hp : ∀ i, 0 < p i
  · ext y
    rw [Matrix.mulVec, dotProduct, CanonicalIndex.sum_univ]
    cases y with
    | top => simp [CanonicalIndex.toStringGroup_top, StringGroup.degree_canonical]
    | zero =>
      simp only [canonicalCartanMatrix_self, canonicalDegreeWitness_zero, mul_zero, zero_add,
        canonicalCartanMatrix_zero_arm, one_mul, canonicalCartanMatrix_zero_top,
        canonicalDegreeWitness_top, CanonicalIndex.toStringGroup_zero, map_zero, neg_zero,
        canonicalDegreeWitness_arm]
      rw [sum_arm_degree_gen_of_pos hp]
      ring
    | arm i s =>
      simp only [canonicalCartanMatrix_arm_zero, canonicalDegreeWitness_zero, mul_zero, zero_add,
        canonicalCartanMatrix_arm_arm, canonicalDegreeWitness_arm, canonicalCartanMatrix_arm_top,
        canonicalDegreeWitness_top, one_mul, CanonicalIndex.toStringGroup_arm, map_nsmul,
        nsmul_eq_mul]
      rw [Fintype.sum_eq_single i fun j hji ↦ by simp [hji.symm]]
      simp only [true_and, ← Finset.sum_mul, (sum_fin_indicator_le s).2]
      have hpi_deg : (p i : ℤ) * StringGroup.degree p (StringGroup.gen p i) =
          (lcmWeight p : ℤ) := by
        have hz := congrArg (StringGroup.degree p) (StringGroup.zsmul_gen p i)
        rwa [map_zsmul, StringGroup.degree_canonical, smul_eq_mul] at hz
      have hcard_cast : (((p i - 1 - s.1 : ℕ) : ℤ)) = (p i : ℤ) - ((s.1 : ℤ) + 1) := by
        have hs := s.isLt
        omega
      rw [hcard_cast, Nat.cast_add, Nat.cast_one, sub_mul, hpi_deg]
      ring
  · obtain ⟨hdeg0, hw0⟩ := degree_and_witness_eq_zero_of_not_pos hp
    ext y
    simp [hw0, hdeg0]

/-- Transpose Coxeter invariance of the all-ones vector:
$\Phi_p^{\mathsf{T}} \mathbf{1} = \mathbf{1}$. -/
@[grind =] theorem transpose_canonicalCoxeterMatrix_mulVec_ones {t : ℕ} (p : Fin t → ℕ) :
    (canonicalCoxeterMatrix p).transpose *ᵥ (fun _ ↦ (1 : ℤ)) = fun _ ↦ 1 := by
  have hu0 : (canonicalCartanInv p).transpose *ᵥ (fun _ : CanonicalIndex p ↦ (1 : ℤ)) =
      canonicalRankWitness p := by
    rw [← transpose_canonicalCartanMatrix_mulVec_canonicalRankWitness p, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, canonicalCartanMatrix_mul_canonicalCartanInv, Matrix.transpose_one,
      Matrix.one_mulVec]
  rw [canonicalCoxeterMatrix_def, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hu0,
    canonicalCartanMatrix_mulVec_canonicalRankWitness]
  ext
  simp

/-- Transpose Coxeter action on the degree vector:
$\Phi_p^{\mathsf{T}} d = d + \delta_p(\vec{\omega}_p)\mathbf{1}$. -/
theorem transpose_canonicalCoxeterMatrix_mulVec_degree {t : ℕ} (p : Fin t → ℕ) :
    (canonicalCoxeterMatrix p).transpose *ᵥ (fun y ↦ StringGroup.degree p y.toStringGroup) =
      fun y ↦ StringGroup.degree p y.toStringGroup +
        StringGroup.degree p (StringGroup.dualizing p) := by
  have hw0 : (canonicalCartanInv p).transpose *ᵥ
      (fun y : CanonicalIndex p ↦ StringGroup.degree p y.toStringGroup) =
        canonicalDegreeWitness p := by
    rw [← transpose_canonicalCartanMatrix_mulVec_canonicalDegreeWitness p, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, canonicalCartanMatrix_mul_canonicalCartanInv, Matrix.transpose_one,
      Matrix.one_mulVec]
  rw [canonicalCoxeterMatrix_def, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hw0,
    canonicalCartanMatrix_mulVec_canonicalDegreeWitness]
  ext y
  simp only [Pi.neg_apply, sub_eq_add_neg, neg_add_rev, neg_neg]
  ring

/-- **Rank invariance** under the Coxeter transformation:
$\mathrm{rk}_p(\Phi_p u) = \mathrm{rk}_p(u)$. -/
@[simp, grind =] theorem canonicalRankForm_coxeter {t : ℕ} (p : Fin t → ℕ)
    (u : CanonicalIndex p → ℤ) :
    canonicalRankForm p (canonicalCoxeterMatrix p *ᵥ u) = canonicalRankForm p u := by
  rw [canonicalRankForm_eq_dotProduct_ones, canonicalRankForm_eq_dotProduct_ones,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_canonicalCoxeterMatrix_mulVec_ones]

/-- **Riemann–Roch degree shift** under the Coxeter transformation:
$\deg_p(\Phi_p u) = \deg_p(u) + \delta_p(\vec{\omega}_p)\,\mathrm{rk}_p(u)$. -/
@[grind =] theorem canonicalDegreeForm_coxeter {t : ℕ} (p : Fin t → ℕ)
    (u : CanonicalIndex p → ℤ) :
    canonicalDegreeForm p (canonicalCoxeterMatrix p *ᵥ u) =
      canonicalDegreeForm p u +
        StringGroup.degree p (StringGroup.dualizing p) * canonicalRankForm p u := by
  rw [canonicalDegreeForm_eq_dotProduct_degree, canonicalDegreeForm_eq_dotProduct_degree,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_canonicalCoxeterMatrix_mulVec_degree]
  simp [dotProduct, canonicalRankForm_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]

/-- Iterated rank invariance for natural-number powers `n : ℕ`. -/
@[grind =] theorem canonicalRankForm_coxeter_pow {t : ℕ} (p : Fin t → ℕ) (n : ℕ)
    (u : CanonicalIndex p → ℤ) :
    canonicalRankForm p ((canonicalCoxeterGL p ^ n).val *ᵥ u) = canonicalRankForm p u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Units.val_mul, val_canonicalCoxeterGL, ← Matrix.mulVec_mulVec,
      canonicalRankForm_coxeter, ih]

/-- Iterated Riemann–Roch degree shift for natural-number powers `n : ℕ`. -/
theorem canonicalDegreeForm_coxeter_pow {t : ℕ} (p : Fin t → ℕ) (n : ℕ)
    (u : CanonicalIndex p → ℤ) :
    canonicalDegreeForm p ((canonicalCoxeterGL p ^ n).val *ᵥ u) =
      canonicalDegreeForm p u +
        (n : ℤ) * StringGroup.degree p (StringGroup.dualizing p) * canonicalRankForm p u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Units.val_mul, val_canonicalCoxeterGL, ← Matrix.mulVec_mulVec,
      canonicalDegreeForm_coxeter, canonicalRankForm_coxeter_pow, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma coxeterGL_pow_mulVec_negSucc {t : ℕ} (p : Fin t → ℕ) (n : ℕ)
    (w : CanonicalIndex p → ℤ) :
    (canonicalCoxeterGL p ^ (n + 1)).val *ᵥ
      ((canonicalCoxeterGL p ^ Int.negSucc n).val *ᵥ w) = w := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
    show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, Units.val_one,
    Matrix.one_mulVec]

/-- **Rank invariance** under arbitrary integer powers `m : ℤ` of the Coxeter transformation:
$\mathrm{rk}_p(\Phi_p^m u) = \mathrm{rk}_p(u)$. -/
@[simp, grind =] theorem canonicalRankForm_coxeter_zpow {t : ℕ} (p : Fin t → ℕ) (m : ℤ)
    (u : CanonicalIndex p → ℤ) :
    canonicalRankForm p ((canonicalCoxeterGL p ^ m).val *ᵥ u) = canonicalRankForm p u := by
  rcases m with n | n
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using canonicalRankForm_coxeter_pow p n u
  · have key := canonicalRankForm_coxeter_pow p (n + 1)
      ((canonicalCoxeterGL p ^ Int.negSucc n).val *ᵥ u)
    rwa [coxeterGL_pow_mulVec_negSucc, eq_comm] at key

/-- **Riemann–Roch degree slope shift** under arbitrary integer powers `m : ℤ` of the Coxeter
transformation:
$\deg_p(\Phi_p^m u) = \deg_p(u) + m\,\delta_p(\vec{\omega}_p)\,\mathrm{rk}_p(u)$. -/
theorem canonicalDegreeForm_coxeter_zpow {t : ℕ} (p : Fin t → ℕ) (m : ℤ)
    (u : CanonicalIndex p → ℤ) :
    canonicalDegreeForm p ((canonicalCoxeterGL p ^ m).val *ᵥ u) =
      canonicalDegreeForm p u +
        m * StringGroup.degree p (StringGroup.dualizing p) * canonicalRankForm p u := by
  rcases m with n | n
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using canonicalDegreeForm_coxeter_pow p n u
  · set v := (canonicalCoxeterGL p ^ Int.negSucc n).val *ᵥ u
    have hdeg := canonicalDegreeForm_coxeter_pow p (n + 1) v
    have hrk : canonicalRankForm p v = canonicalRankForm p u :=
      canonicalRankForm_coxeter_zpow p (Int.negSucc n) u
    rw [coxeterGL_pow_mulVec_negSucc, hrk] at hdeg
    have hneg : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hneg]
    linarith

/-- Rank invariance under the inverse Coxeter matrix `canonicalCoxeterInv p`:
$\mathrm{rk}_p(\Phi_p^{-1} u) = \mathrm{rk}_p(u)$. -/
@[simp, grind =] theorem canonicalRankForm_coxeterInv {t : ℕ} (p : Fin t → ℕ)
    (u : CanonicalIndex p → ℤ) :
    canonicalRankForm p (canonicalCoxeterInv p *ᵥ u) = canonicalRankForm p u := by
  simpa only [zpow_neg_one, val_inv_canonicalCoxeterGL] using
    canonicalRankForm_coxeter_zpow p (-1) u

/-- Inverse Riemann–Roch degree shift under `canonicalCoxeterInv p`:
$\deg_p(\Phi_p^{-1} u) = \deg_p(u) - \delta_p(\vec{\omega}_p)\,\mathrm{rk}_p(u)$. -/
@[grind =] theorem canonicalDegreeForm_coxeterInv {t : ℕ} (p : Fin t → ℕ)
    (u : CanonicalIndex p → ℤ) :
    canonicalDegreeForm p (canonicalCoxeterInv p *ᵥ u) =
      canonicalDegreeForm p u -
        StringGroup.degree p (StringGroup.dualizing p) * canonicalRankForm p u := by
  have h := canonicalDegreeForm_coxeter_zpow p (-1) u
  simp only [zpow_neg_one, val_inv_canonicalCoxeterGL] at h
  linarith

/-- Whenever the dualizing element has nonzero degree (domestic and wild weight types), the
Coxeter unit `canonicalCoxeterGL p` has infinite multiplicative order in
`Matrix.GeneralLinearGroup (CanonicalIndex p) ℤ`. -/
theorem not_isOfFinOrder_canonicalCoxeterGL_of_degree_dualizing_ne_zero {t : ℕ} {p : Fin t → ℕ}
    (hω : StringGroup.degree p (StringGroup.dualizing p) ≠ 0) :
    ¬ IsOfFinOrder (canonicalCoxeterGL p) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn_pos, hpow⟩
  have heval := canonicalDegreeForm_coxeter_pow p n (Pi.single .zero 1)
  rw [hpow, Units.val_one, Matrix.one_mulVec, canonicalRankForm_single, mul_one] at heval
  have hmul : (n : ℤ) * StringGroup.degree p (StringGroup.dualizing p) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).elim (Nat.cast_ne_zero.mpr hn_pos.ne') hω

end RankAndDegree

/-! ### 2. Concrete non-vacuity witnesses: Kronecker `![1, 1]` vs. tubular `![2, 2, 2, 2]` -/

section Witnesses

namespace CanonicalIndex

/-- Every `CanonicalIndex p` has at least the two distinct vertices `zero` and `top`. -/
scoped instance instNontrivial {t : ℕ} (p : Fin t → ℕ) :
    Nontrivial (StringGroup.CanonicalIndex p) := ⟨⟨.zero, .top, fun h ↦ by cases h⟩⟩

end CanonicalIndex

/-- For every weight sequence `p`, `canonicalCartanGL p ≠ 1` in
`Matrix.GeneralLinearGroup (CanonicalIndex p) ℤ`. -/
theorem canonicalCartanGL_ne_one {t : ℕ} (p : Fin t → ℕ) : canonicalCartanGL p ≠ 1 := by
  intro h
  have hmat : (canonicalCartanGL p : Matrix (CanonicalIndex p) (CanonicalIndex p) ℤ) = 1 := by
    rw [h, Units.val_one]
  have h01 := congrFun (congrFun hmat .zero) .top
  simp at h01

/-- Nontriviality of `Matrix.GeneralLinearGroup (CanonicalIndex p) ℤ` for any `p`. -/
scoped instance instNontrivialGeneralLinearGroupCanonicalIndex {t : ℕ} (p : Fin t → ℕ) :
    Nontrivial (Matrix.GeneralLinearGroup (CanonicalIndex p) ℤ) :=
  ⟨⟨canonicalCartanGL p, 1, canonicalCartanGL_ne_one p⟩⟩

/-- Kronecker weights $\mathbf{p} = (1, 1)$ give a canonical interval of cardinality `2`. -/
theorem card_canonicalIndex_one_one : Fintype.card (CanonicalIndex ![1, 1]) = 2 := by
  rw [StringGroup.card_canonicalIndex, Fin.sum_univ_two]
  rfl

/-- For Kronecker weights $\mathbf{p} = (1, 1)$, `lcmWeight ![1, 1] = 1`. -/
theorem lcmWeight_one_one : lcmWeight ![1, 1] = 1 := by
  rw [lcmWeight_def]
  decide

/-- For Kronecker weights $\mathbf{p} = (1, 1)$, the dualizing degree is `-2`. -/
theorem degree_dualizing_one_one :
    StringGroup.degree ![1, 1] (StringGroup.dualizing ![1, 1]) = -2 := by
  rw [StringGroup.dualizing_def, map_sub, map_zsmul, map_sum, Fin.sum_univ_two,
    StringGroup.degree_canonical, StringGroup.degree_gen, StringGroup.degree_gen,
    lcmWeight_one_one]
  norm_num

private lemma card_ge_two_one_one :
    (Finset.univ.filter fun i : Fin 2 ↦ 2 ≤ (![1, 1] : Fin 2 → ℕ) i).card = 0 := by decide

private lemma empty_arm_sum_one_one {M : Type*} [AddCommMonoid M] (i : Fin 2)
    (f : Fin ((![1, 1] : Fin 2 → ℕ) i - 1) → M) : ∑ s, f s = 0 := by
  fin_cases i <;> exact Finset.sum_eq_zero fun s _ ↦ Fin.elim0 s

private lemma coxeter_one_one_single (y u : CanonicalIndex ![1, 1]) :
    (canonicalCoxeterMatrix ![1, 1] *ᵥ Pi.single y 1) u =
      -(canonicalCartanInv ![1, 1] u .zero * canonicalCartanMatrix ![1, 1] y .zero +
        canonicalCartanInv ![1, 1] u .top * canonicalCartanMatrix ![1, 1] y .top) := by
  rw [canonicalCoxeterMatrix_def, Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_single_one, Matrix.mulVec, dotProduct, CanonicalIndex.sum_univ, Fin.sum_univ_two,
    empty_arm_sum_one_one, empty_arm_sum_one_one]
  simp [Matrix.col_apply]

/-- Explicit hyperbolic action of `canonicalCoxeterMatrix ![1, 1]` on $e_0$:
$\Phi_{(1, 1)} e_0 = 3 e_0 - 2 e_{\vec{c}}$. -/
theorem canonicalCoxeterMatrix_one_one_mulVec_zero :
    canonicalCoxeterMatrix ![1, 1] *ᵥ Pi.single .zero 1 =
      (3 : ℤ) • Pi.single .zero 1 - (2 : ℤ) • Pi.single .top 1 := by
  ext u
  rw [coxeter_one_one_single]
  cases u with
  | zero => simp [card_ge_two_one_one]
  | top => simp
  | arm i s => fin_cases i <;> exact Fin.elim0 s

/-- Explicit hyperbolic action of `canonicalCoxeterMatrix ![1, 1]` on $e_{\vec{c}}$:
$\Phi_{(1, 1)} e_{\vec{c}} = 2 e_0 - e_{\vec{c}}$. -/
theorem canonicalCoxeterMatrix_one_one_mulVec_top :
    canonicalCoxeterMatrix ![1, 1] *ᵥ Pi.single .top 1 =
      (2 : ℤ) • Pi.single .zero 1 - Pi.single .top 1 := by
  ext u
  rw [coxeter_one_one_single]
  cases u with
  | zero => simp [card_ge_two_one_one]
  | top => simp
  | arm i s => fin_cases i <;> exact Fin.elim0 s

/-- Negative `IsOfFinOrder` witness: in the domestic Kronecker case $\mathbf{p} = (1, 1)$,
`canonicalCoxeterGL ![1, 1]` has infinite multiplicative order. -/
theorem not_isOfFinOrder_canonicalCoxeterGL_one_one :
    ¬ IsOfFinOrder (canonicalCoxeterGL ![1, 1]) :=
  not_isOfFinOrder_canonicalCoxeterGL_of_degree_dualizing_ne_zero
    (by rw [degree_dualizing_one_one]; decide)

/-- Tubular elliptic weights $\mathbf{p} = (2, 2, 2, 2)$ give a canonical interval of
cardinality `6`. -/
theorem card_canonicalIndex_four_twos : Fintype.card (CanonicalIndex ![2, 2, 2, 2]) = 6 := by
  rw [StringGroup.card_canonicalIndex, Fin.sum_univ_four]
  rfl

/-- For tubular weights $\mathbf{p} = (2, 2, 2, 2)$, `lcmWeight ![2, 2, 2, 2] = 2`. -/
theorem lcmWeight_four_twos : lcmWeight ![2, 2, 2, 2] = 2 := by
  rw [lcmWeight_def]
  decide

/-- For tubular weights $\mathbf{p} = (2, 2, 2, 2)$, `orbifoldEulerChar ![2, 2, 2, 2] = 0`. -/
theorem orbifoldEulerChar_four_twos : orbifoldEulerChar ![2, 2, 2, 2] = 0 := by
  rw [orbifoldEulerChar_fin_four]
  norm_num

/-- For tubular weights $\mathbf{p} = (2, 2, 2, 2)$, the dualizing degree vanishes. -/
theorem degree_dualizing_four_twos :
    StringGroup.degree ![2, 2, 2, 2] (StringGroup.dualizing ![2, 2, 2, 2]) = 0 := by
  rw [StringGroup.dualizing_def, map_sub, map_zsmul, map_sum, Fin.sum_univ_four,
    StringGroup.degree_canonical, StringGroup.degree_gen, StringGroup.degree_gen,
    StringGroup.degree_gen, StringGroup.degree_gen, lcmWeight_four_twos]
  norm_num

/-- In the tubular case $\mathbf{p} = (2, 2, 2, 2)$, `canonicalDegreeForm` is invariant under
`canonicalCoxeterMatrix`. -/
@[simp] theorem canonicalDegreeForm_coxeter_four_twos (u : CanonicalIndex ![2, 2, 2, 2] → ℤ) :
    canonicalDegreeForm ![2, 2, 2, 2] (canonicalCoxeterMatrix ![2, 2, 2, 2] *ᵥ u) =
      canonicalDegreeForm ![2, 2, 2, 2] u := by
  rw [canonicalDegreeForm_coxeter, degree_dualizing_four_twos, zero_mul, add_zero]

private lemma card_ge_two_four_twos :
    (Finset.univ.filter fun i : Fin 4 ↦ 2 ≤ (![2, 2, 2, 2] : Fin 4 → ℕ) i).card = 4 := by decide

private lemma val_zero_four_twos (i : Fin 4)
    (s : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) i - 1)) : s.1 = 0 := by
  have hs := s.isLt
  fin_cases i <;> dsimp at hs <;> omega

private lemma weight_sub_one_four_twos (i : Fin 4) :
    (![2, 2, 2, 2] : Fin 4 → ℕ) i - 1 = 1 := by
  fin_cases i <;> rfl

private lemma arm_eq_iff_four_twos (i j : Fin 4)
    (s : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) i - 1))
    (s' : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) j - 1)) :
    (CanonicalIndex.arm i s = CanonicalIndex.arm j s') ↔ i = j := by
  refine ⟨fun h ↦ by injection h, fun hij ↦ ?_⟩
  subst hij
  exact congrArg _ (Fin.ext (by rw [val_zero_four_twos, val_zero_four_twos]))

private def armZeroFourTwos (i : Fin 4) : CanonicalIndex ![2, 2, 2, 2] :=
  .arm i ⟨0, by rw [weight_sub_one_four_twos]; exact Nat.zero_lt_one⟩

private lemma unit_arm_sum_four_twos {M : Type*} [AddCommMonoid M] (i : Fin 4)
    (g : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) i - 1) → M) :
    ∑ s, g s = g ⟨0, by rw [weight_sub_one_four_twos]; exact Nat.zero_lt_one⟩ := by
  let s₀ : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) i - 1) :=
    ⟨0, by rw [weight_sub_one_four_twos]; exact Nat.zero_lt_one⟩
  exact Fintype.sum_eq_single s₀ fun s hs ↦ absurd (Fin.ext (by rw [val_zero_four_twos i s])) hs

private lemma sum_arms_ite_eq_four_twos (j : Fin 4) (a b : ℤ) :
    (∑ i : Fin 4, if i = j then a else b) = a + 3 * b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    Finset.sum_congr rfl
      fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma canonicalCoxeterMatrix_four_twos_entry (u v : CanonicalIndex ![2, 2, 2, 2]) :
    canonicalCoxeterMatrix ![2, 2, 2, 2] u v =
      match u, v with
      | .zero, .zero => -1 | .zero, .arm _ _ => -1 | .zero, .top => -2
      | .arm _ _, .zero => 1 | .arm i _, .arm j _ => if i = j then 0 else 1 | .arm _ _, .top => 1
      | .top, .zero => -2 | .top, .arm _ _ => -1 | .top, .top => -1 := by
  -- Step 1: Collapse each singleton interior-arm sum to its unique vertex `armZeroFourTwos i`.
  rw [canonicalCoxeterMatrix_def, Matrix.neg_apply, Matrix.mul_apply, CanonicalIndex.sum_univ]
  have hcollapse : ∀ i : Fin 4,
      (∑ s : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) i - 1),
          canonicalCartanInv ![2, 2, 2, 2] u (.arm i s) *
            (canonicalCartanMatrix ![2, 2, 2, 2]).transpose (.arm i s) v) =
        canonicalCartanInv ![2, 2, 2, 2] u (armZeroFourTwos i) *
          canonicalCartanMatrix ![2, 2, 2, 2] v (armZeroFourTwos i) :=
    fun i ↦ unit_arm_sum_four_twos i _
  simp_rw [hcollapse, Matrix.transpose_apply]
  -- Step 2: Evaluate all `9` vertex-kind combinations directly from the Cartan and inverse entries.
  cases u with
  | zero =>
    cases v with
    | zero => simp [armZeroFourTwos, card_ge_two_four_twos]
    | arm j s' =>
      have hsum : (∑ i : Fin 4, canonicalCartanInv ![2, 2, 2, 2] .zero (armZeroFourTwos i) *
          canonicalCartanMatrix ![2, 2, 2, 2] (.arm j s') (armZeroFourTwos i)) = -1 := by
        have hterm : ∀ i : Fin 4, canonicalCartanInv ![2, 2, 2, 2] .zero (armZeroFourTwos i) *
            canonicalCartanMatrix ![2, 2, 2, 2] (.arm j s') (armZeroFourTwos i) =
              if i = j then -1 else 0 := fun i ↦ by
          simp [armZeroFourTwos, val_zero_four_twos j s', eq_comm]
        simp_rw [hterm]
        rw [sum_arms_ite_eq_four_twos]
        ring
      rw [hsum]
      simp [card_ge_two_four_twos]
    | top => simp [armZeroFourTwos, card_ge_two_four_twos]
  | arm i s =>
    have hs0 : s.1 = 0 := val_zero_four_twos i s
    have hi1 : (![2, 2, 2, 2] : Fin 4 → ℕ) i - 1 = 1 := weight_sub_one_four_twos i
    cases v with
    | zero =>
      have hsum : (∑ k : Fin 4, canonicalCartanInv ![2, 2, 2, 2] (.arm i s) (armZeroFourTwos k) *
          canonicalCartanMatrix ![2, 2, 2, 2] .zero (armZeroFourTwos k)) = 1 := by
        have hterm : ∀ k : Fin 4, canonicalCartanInv ![2, 2, 2, 2] (.arm i s) (armZeroFourTwos k) *
            canonicalCartanMatrix ![2, 2, 2, 2] .zero (armZeroFourTwos k) =
              if k = i then 1 else 0 := fun k ↦ by simp [armZeroFourTwos, hs0, eq_comm]
        simp_rw [hterm]
        rw [sum_arms_ite_eq_four_twos]
        ring
      rw [hsum]
      simp [hs0, hi1]
    | arm j s' =>
      have hs'0 : s'.1 = 0 := val_zero_four_twos j s'
      have hsum : (∑ k : Fin 4, canonicalCartanInv ![2, 2, 2, 2] (.arm i s) (armZeroFourTwos k) *
          canonicalCartanMatrix ![2, 2, 2, 2] (.arm j s') (armZeroFourTwos k)) =
            if i = j then 1 else 0 := by
        have hterm : ∀ k : Fin 4, canonicalCartanInv ![2, 2, 2, 2] (.arm i s) (armZeroFourTwos k) *
            canonicalCartanMatrix ![2, 2, 2, 2] (.arm j s') (armZeroFourTwos k) =
              if k = i then (if i = j then 1 else 0) else 0 := fun k ↦ by
          by_cases hki : k = i
          · subst hki; simp [armZeroFourTwos, hs0, hs'0, eq_comm]
          · simp [armZeroFourTwos, hs0, hki, Ne.symm hki]
        simp_rw [hterm]
        rw [sum_arms_ite_eq_four_twos]
        ring
      rw [hsum]
      simp only [canonicalCartanInv_arm_zero, canonicalCartanMatrix_arm_zero, mul_zero,
        canonicalCartanInv_arm_top, hs0, hi1, ↓reduceIte, canonicalCartanMatrix_arm_top, mul_one,
        zero_add, neg_add_rev]
      split_ifs <;> ring
    | top =>
      have hsum : (∑ k : Fin 4, canonicalCartanInv ![2, 2, 2, 2] (.arm i s) (armZeroFourTwos k) *
          canonicalCartanMatrix ![2, 2, 2, 2] .top (armZeroFourTwos k)) = 0 := by
        simp [armZeroFourTwos]
      rw [hsum]
      simp [hs0, hi1]
  | top => cases v <;> simp [armZeroFourTwos]

/-- In the tubular case $\mathbf{p} = (2, 2, 2, 2)$, `canonicalCoxeterMatrix` negates the arm
difference vector $e_{\vec{x}_0} - e_{\vec{x}_1}$. -/
theorem canonicalCoxeterMatrix_four_twos_arm_diff :
    canonicalCoxeterMatrix ![2, 2, 2, 2] *ᵥ
        (Pi.single (.arm 0 ⟨0, by decide⟩) 1 - Pi.single (.arm 1 ⟨0, by decide⟩) 1) =
      -(Pi.single (.arm 0 ⟨0, by decide⟩) 1 - Pi.single (.arm 1 ⟨0, by decide⟩) 1) := by
  ext u
  rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, Pi.sub_apply, Pi.neg_apply, canonicalCoxeterMatrix_four_twos_entry]
  cases u with
  | zero => simp
  | top => simp
  | arm i s =>
    simp only [Pi.single_apply, arm_eq_iff_four_twos]
    fin_cases i <;> decide

/-- `canonicalCoxeterGL ![2, 2, 2, 2]` is a non-identity matrix unit. -/
theorem canonicalCoxeterGL_four_twos_ne_one : canonicalCoxeterGL ![2, 2, 2, 2] ≠ 1 := by
  intro h
  have hmat :
      (canonicalCoxeterGL ![2, 2, 2, 2] :
        Matrix (CanonicalIndex ![2, 2, 2, 2]) (CanonicalIndex ![2, 2, 2, 2]) ℤ) = 1 := by
    rw [h, Units.val_one]
  have h00 := congrFun (congrFun hmat .zero) .zero
  simp [canonicalCoxeterMatrix_four_twos_entry] at h00

/-- In the tubular case $\mathbf{p} = (2, 2, 2, 2)$, `canonicalCoxeterGL ![2, 2, 2, 2]` is an
involution: $\Phi_{(2, 2, 2, 2)}^2 = I_6$. -/
theorem canonicalCoxeterGL_four_twos_sq : canonicalCoxeterGL ![2, 2, 2, 2] ^ 2 = 1 := by
  apply Units.ext
  rw [sq, Units.val_mul, Units.val_one, val_canonicalCoxeterGL]
  ext u v
  rw [Matrix.mul_apply, CanonicalIndex.sum_univ, Matrix.one_apply]
  have hcollapse : ∀ k : Fin 4,
      (∑ s : Fin ((![2, 2, 2, 2] : Fin 4 → ℕ) k - 1),
          canonicalCoxeterMatrix ![2, 2, 2, 2] u (.arm k s) *
            canonicalCoxeterMatrix ![2, 2, 2, 2] (.arm k s) v) =
        canonicalCoxeterMatrix ![2, 2, 2, 2] u (armZeroFourTwos k) *
          canonicalCoxeterMatrix ![2, 2, 2, 2] (armZeroFourTwos k) v :=
    fun k ↦ unit_arm_sum_four_twos k _
  simp_rw [hcollapse]
  have hs_one : ∀ i : Fin 4, (∑ k : Fin 4, if i = k then (0 : ℤ) else 1) = 3 := by decide
  have hs_one' : ∀ j : Fin 4, (∑ k : Fin 4, if k = j then (0 : ℤ) else 1) = 3 := by decide
  have hs_mul : ∀ i j : Fin 4,
      (∑ k : Fin 4, (if i = k then (0 : ℤ) else 1) * (if k = j then 0 else 1)) =
        if i = j then 3 else 2 := by decide
  cases u <;> cases v
  all_goals
    simp only [armZeroFourTwos, canonicalCoxeterMatrix_four_twos_entry, arm_eq_iff_four_twos,
      reduceCtorEq, ↓reduceIte, neg_one_mul, mul_one, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs_one, hs_one', hs_mul]
  all_goals first | (split_ifs <;> norm_num) | norm_num

/-- `canonicalCoxeterGL ![2, 2, 2, 2]` has exact multiplicative order `2`. -/
theorem orderOf_canonicalCoxeterGL_four_twos :
    orderOf (canonicalCoxeterGL ![2, 2, 2, 2]) = 2 :=
  orderOf_eq_prime canonicalCoxeterGL_four_twos_sq canonicalCoxeterGL_four_twos_ne_one

/-- Positive `IsOfFinOrder` witness: in the tubular case $\mathbf{p} = (2, 2, 2, 2)$,
`canonicalCoxeterGL ![2, 2, 2, 2]` has finite multiplicative order. -/
theorem isOfFinOrder_canonicalCoxeterGL_four_twos :
    IsOfFinOrder (canonicalCoxeterGL ![2, 2, 2, 2]) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, canonicalCoxeterGL_four_twos_sq⟩

end Witnesses

end PaperLib.AlgebraicGeometry
