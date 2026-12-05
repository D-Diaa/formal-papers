/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial
public import PaperLib.AlgebraicTopology.CharacteristicClass.ProjectiveTruncation
public import TauCeti.RingTheory.PowerSeries.CharacteristicSeries

import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Nilpotent Chern-Root Genera, Spinor Chirality Hypercubes, and Atiyah–Singer Integrands

Over a commutative $\mathbb{Q}$-algebra $A$, formal power series in $\mathbb{Q}\llbracket X
\rrbracket$ evaluate algebraically on nilpotent elements via finite sums
(`PaperLib.FormalGroup.evalNilpotent1`), assembling into a unital algebra homomorphism
$\mathbb{Q}\llbracket X \rrbracket \to A$. Applying the $\widehat{A}$, Hirzebruch $L$, Todd, and
exponential power series factorwise to formal root tuples defines the multiplicative characteristic
genera and exponential Chern character, the Boolean hypercube half-spinor chirality characters, the
algebraic Atiyah–Singer classical integrand identities (Chern–Gauss–Bonnet, Hirzebruch signature,
and $\mathrm{Spin}^c$ / Hirzebruch–Riemann–Roch), and the matrix Chern–Weil trace character
calculus.

## Main declarations

- `FormalGroup.evalNilpotent1_C`, `FormalGroup.evalNilpotent1_one`,
  `FormalGroup.evalNilpotent1_add`, `FormalGroup.evalNilpotent1_neg`,
  `FormalGroup.evalNilpotent1_sub`, `FormalGroup.evalNilpotent1AlgHom`,
  `FormalGroup.evalNilpotent1_rescale`, `FormalGroup.isUnit_evalNilpotent1`,
  `FormalGroup.evalNilpotent1_exp_add`, `FormalGroup.evalNilpotent1_exp_sum`: nilpotent evaluation
  ring/algebra homomorphism properties, rescaling compatibility, unit preservation, and the finite
  nilpotent exponential addition law.
- `AlgebraicTopology.aHatGenus`, `AlgebraicTopology.hirzebruchLGenus`,
  `AlgebraicTopology.toddGenus`, `AlgebraicTopology.expChernChar`: multiplicative $\widehat{A}$,
  Hirzebruch $L$, and Todd genera and additive exponential Chern character on finite root families,
  with Whitney sum, parity, unit, and tensor-product laws.
- `AlgebraicTopology.spinorWeightSign`, `AlgebraicTopology.IsEvenSpinorChirality`,
  `AlgebraicTopology.spinorRootWeight`, `AlgebraicTopology.halfSpinorPosChernChar`,
  `AlgebraicTopology.halfSpinorNegChernChar`,
  `AlgebraicTopology.halfSpinorPosChernChar_sub_halfSpinorNegChernChar`,
  `AlgebraicTopology.halfSpinorPosChernChar_add_halfSpinorNegChernChar`: Boolean hypercube spinor
  weights, chirality parity predicate, half-spinor characters, and hyperbolic product
  factorizations.
- `AlgebraicTopology.aHatGenus_mul_halfSpinorPos_sub_halfSpinorNeg`,
  `AlgebraicTopology.aHatGenus_mul_halfSpinorPos_add_halfSpinorNeg`,
  `AlgebraicTopology.hirzebruchLGenus_fin_two_of_pow_four_eq_zero`,
  `AlgebraicTopology.aHatGenus_mul_exp_half_firstChernClass`: algebraic Chern–Gauss–Bonnet,
  Hirzebruch signature (and four-dimensional quadratic $L$-truncation), and $\mathrm{Spin}^c$ /
  Todd integrand identities, together with non-vacuity witnesses on `CPNCohomology ℚ 2`.
- `AlgebraicTopology.chernWeilMatrixChar`, `AlgebraicTopology.matrixTensorSum`,
  `AlgebraicTopology.chernWeilMatrixChar_conj`,
  `AlgebraicTopology.chernWeilMatrixChar_fromBlocks_zero`,
  `AlgebraicTopology.chernWeilMatrixChar_matrixTensorSum`: matrix Chern–Weil trace character,
  Lie-algebra Kronecker tensor sum, $\mathrm{GL}_n$-conjugation invariance, block-diagonal
  additivity, and Cauchy binomial convolution.
-/

@[expose] public section
private lemma inv_factorial_mul_choose_rat (k i : ℕ) (hik : i ≤ k) :
    ((k.factorial : ℚ)⁻¹ : ℚ) * (k.choose i : ℚ) =
      (i.factorial : ℚ)⁻¹ * ((k - i).factorial : ℚ)⁻¹ := by
  have hch : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) =
      (k.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hki0 : ((k - i).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hi0, hki0, hk0]
  linarith

namespace FormalGroup
open PaperLib.FormalGroup

section EvalNilpotentRingHom
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
/-- Evaluating a constant formal power series `PowerSeries.C r` at a nilpotent element $a \in A$
yields `algebraMap R A r`. -/
@[simp, grind =] theorem evalNilpotent1_C (r : R) {a : A} (ha : IsNilpotent a) :
    evalNilpotent1 (PowerSeries.C r) a = algebraMap R A r := by
  obtain ⟨M, haM⟩ := ha
  rw [evalNilpotent1_eq_sum_range _ (pow_eq_zero_of_le (n := M + 1) (by omega) haM),
    Finset.sum_eq_single 0]
  · simp [Algebra.smul_def]
  · intro n _ hn; simp [PowerSeries.coeff_C, hn]
  · simp

/-- Evaluating `(1 : PowerSeries R)` at a nilpotent element $a \in A$ yields `1`. -/
@[simp, grind =] theorem evalNilpotent1_one {a : A} (ha : IsNilpotent a) :
    evalNilpotent1 (1 : PowerSeries R) a = 1 := by
  simpa using evalNilpotent1_C (1 : R) ha

/-- Univariate nilpotent evaluation is additive at nilpotent arguments. -/
theorem evalNilpotent1_add (f g : PowerSeries R) {a : A} (ha : IsNilpotent a) :
    evalNilpotent1 (f + g) a = evalNilpotent1 f a + evalNilpotent1 g a := by
  obtain ⟨M, haM⟩ := ha
  rw [evalNilpotent1_eq_sum_range _ haM, evalNilpotent1_eq_sum_range _ haM,
    evalNilpotent1_eq_sum_range _ haM, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [map_add, add_smul]

/-- Univariate nilpotent evaluation preserves negation at nilpotent arguments. -/
theorem evalNilpotent1_neg (f : PowerSeries R) {a : A} (ha : IsNilpotent a) :
    evalNilpotent1 (-f) a = -evalNilpotent1 f a := by
  obtain ⟨M, haM⟩ := ha
  rw [evalNilpotent1_eq_sum_range _ haM, evalNilpotent1_eq_sum_range _ haM,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [map_neg, neg_smul]

/-- Univariate nilpotent evaluation preserves subtraction at nilpotent arguments. -/
theorem evalNilpotent1_sub (f g : PowerSeries R) {a : A} (ha : IsNilpotent a) :
    evalNilpotent1 (f - g) a = evalNilpotent1 f a - evalNilpotent1 g a := by
  rw [sub_eq_add_neg, evalNilpotent1_add _ _ ha, evalNilpotent1_neg _ ha, sub_eq_add_neg]

/-- Unital $R$-algebra homomorphism $R\llbracket X \rrbracket \toₐ[R] A$ evaluating formal power
series at a nilpotent element $a \in \mathrm{Nil}(A)$. -/
noncomputable def evalNilpotent1AlgHom {a : A} (ha : IsNilpotent a) : PowerSeries R →ₐ[R] A where
  toFun g := evalNilpotent1 g a
  map_one' := evalNilpotent1_one ha
  map_mul' f g := evalNilpotent1_mul f g ha
  map_zero' := evalNilpotent1_zero_left a
  map_add' f g := evalNilpotent1_add f g ha
  commutes' r := by rw [PowerSeries.algebraMap_eq]; exact evalNilpotent1_C r ha

@[simp, grind =] theorem evalNilpotent1AlgHom_apply {a : A} (ha : IsNilpotent a)
    (g : PowerSeries R) : evalNilpotent1AlgHom ha g = evalNilpotent1 g a := rfl

/-- Evaluating a rescaled series `PowerSeries.rescale c g` at a nilpotent element $a \in A$ agrees
with evaluating `g` at `c • a`. -/
theorem evalNilpotent1_rescale (c : R) (g : PowerSeries R) {a : A} (ha : IsNilpotent a) :
    evalNilpotent1 (PowerSeries.rescale c g) a = evalNilpotent1 g (c • a) := by
  obtain ⟨M, haM⟩ := ha
  have hca : (c • a) ^ M = 0 := by rw [Algebra.smul_def, mul_pow, haM, mul_zero]
  rw [evalNilpotent1_eq_sum_range _ haM, evalNilpotent1_eq_sum_range _ hca]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [PowerSeries.coeff_rescale, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
    map_mul, map_pow, mul_pow]
  ring

/-- Evaluating `PowerSeries.rescale (-1) g` at a nilpotent element $a \in A$ agrees with evaluating
`g` at `-a`. -/
theorem evalNilpotent1_rescale_neg_one (g : PowerSeries R) {a : A} (ha : IsNilpotent a) :
    evalNilpotent1 (PowerSeries.rescale (-1) g) a = evalNilpotent1 g (-a) := by
  simpa using evalNilpotent1_rescale (-1 : R) g ha

/-- Evaluating a formal power series with invertible constant coefficient at a nilpotent element
produces a unit in $A$. -/
theorem isUnit_evalNilpotent1 {g : PowerSeries R} (hg : IsUnit (PowerSeries.constantCoeff g))
    {a : A} (ha : IsNilpotent a) : IsUnit (evalNilpotent1 g a) :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr hg).map (evalNilpotent1AlgHom ha)

end EvalNilpotentRingHom

section EvalNilpotentExp
variable {A : Type*} [CommRing A] [Algebra ℚ A]
private lemma evalNilpotent1_exp_eq_isNilpotent_exp {a : A} (ha : IsNilpotent a) :
    evalNilpotent1 (PowerSeries.exp ℚ) a = IsNilpotent.exp a := by
  obtain ⟨M, haM⟩ := ha
  rw [evalNilpotent1_eq_sum_range _ haM, IsNilpotent.exp_eq_sum haM]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [PowerSeries.coeff_exp]

/-- Exponential addition law $\exp(a + b) = \exp(a) \, \exp(b)$ for nilpotent elements $a, b$ of
a commutative $\mathbb{Q}$-algebra $A$. -/
theorem evalNilpotent1_exp_add {a b : A} (ha : IsNilpotent a) (hb : IsNilpotent b) :
    evalNilpotent1 (PowerSeries.exp ℚ) (a + b) =
      evalNilpotent1 (PowerSeries.exp ℚ) a * evalNilpotent1 (PowerSeries.exp ℚ) b := by
  rw [evalNilpotent1_exp_eq_isNilpotent_exp ((Commute.all a b).isNilpotent_add ha hb),
    evalNilpotent1_exp_eq_isNilpotent_exp ha, evalNilpotent1_exp_eq_isNilpotent_exp hb]
  exact IsNilpotent.exp_add_of_commute (Commute.all a b) ha hb

/-- Finite-sum exponential law $\exp\bigl(\sum_{i \in s} f(i)\bigr) = \prod_{i \in s}
\exp(f(i))$ when every summand $f(i)$ ($i \in s$) is nilpotent. -/
theorem evalNilpotent1_exp_sum {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, IsNilpotent (f i)) :
    evalNilpotent1 (PowerSeries.exp ℚ) (∑ i ∈ s, f i) =
      ∏ i ∈ s, evalNilpotent1 (PowerSeries.exp ℚ) (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [PowerSeries.constantCoeff_exp]
  | cons i s his ih =>
    have hfi : IsNilpotent (f i) := hf i (Finset.mem_cons_self i s)
    have hfs : ∀ j ∈ s, IsNilpotent (f j) :=
      fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    rw [Finset.sum_cons, Finset.prod_cons, evalNilpotent1_exp_add hfi (isNilpotent_sum hfs), ih hfs]

end EvalNilpotentExp
end FormalGroup

namespace AlgebraicTopology
open PaperLib PaperLib.AlgebraicTopology

section GeneraDefsAndWhitney
variable {ι κ A : Type*} [Fintype ι] [Fintype κ] [CommRing A] [Algebra ℚ A]
/-- Multiplicative $\widehat{A}$-genus $\widehat{A}(x) = \prod_{i \in \iota} \widehat{A}(x_i)$
of a finite formal root tuple $x : \iota \to A$. -/
noncomputable def aHatGenus (x : ι → A) : A :=
  ∏ i : ι, FormalGroup.evalNilpotent1 (TauCeti.aHatSeries ℚ) (x i)

theorem aHatGenus_def (x : ι → A) :
    aHatGenus x = ∏ i : ι, FormalGroup.evalNilpotent1 (TauCeti.aHatSeries ℚ) (x i) := rfl

/-- Multiplicative Hirzebruch $L$-genus $L(x) = \prod_{i \in \iota} L(x_i)$ of a finite formal
root tuple $x : \iota \to A$. -/
noncomputable def hirzebruchLGenus (x : ι → A) : A :=
  ∏ i : ι, FormalGroup.evalNilpotent1 (TauCeti.hirzebruchLSeries ℚ) (x i)

theorem hirzebruchLGenus_def (x : ι → A) :
    hirzebruchLGenus x =
      ∏ i : ι, FormalGroup.evalNilpotent1 (TauCeti.hirzebruchLSeries ℚ) (x i) := rfl

/-- Multiplicative Todd genus $\mathrm{Td}(x) = \prod_{i \in \iota} \mathrm{Td}(x_i)$ of a
finite formal root tuple $x : \iota \to A$. -/
noncomputable def toddGenus (x : ι → A) : A :=
  ∏ i : ι, FormalGroup.evalNilpotent1 (bernoulli'PowerSeries ℚ) (x i)

theorem toddGenus_def (x : ι → A) :
    toddGenus x = ∏ i : ι, FormalGroup.evalNilpotent1 (bernoulli'PowerSeries ℚ) (x i) := rfl

/-- Exponential Chern character $\mathrm{ch}(x) = \sum_{i \in \iota} \exp(x_i)$ of a finite
formal root tuple $x : \iota \to A$. -/
noncomputable def expChernChar (x : ι → A) : A :=
  ∑ i : ι, FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) (x i)

theorem expChernChar_def (x : ι → A) :
    expChernChar x = ∑ i : ι, FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) (x i) := rfl

@[simp, grind =] theorem aHatGenus_zero : aHatGenus (0 : ι → A) = 1 := by simp [aHatGenus_def]

@[simp, grind =] theorem hirzebruchLGenus_zero : hirzebruchLGenus (0 : ι → A) = 1 := by
  simp [hirzebruchLGenus_def]

@[simp, grind =] theorem toddGenus_zero : toddGenus (0 : ι → A) = 1 := by simp [toddGenus_def]

@[simp, grind =] theorem expChernChar_zero : expChernChar (0 : ι → A) = (Fintype.card ι : A) := by
  simp [expChernChar_def]

@[simp, grind =] theorem aHatGenus_of_isEmpty [IsEmpty ι] (x : ι → A) : aHatGenus x = 1 := by
  simp [aHatGenus_def]

@[simp, grind =] theorem hirzebruchLGenus_of_isEmpty [IsEmpty ι] (x : ι → A) :
    hirzebruchLGenus x = 1 := by simp [hirzebruchLGenus_def]

@[simp, grind =] theorem toddGenus_of_isEmpty [IsEmpty ι] (x : ι → A) : toddGenus x = 1 := by
  simp [toddGenus_def]

@[simp, grind =] theorem expChernChar_of_isEmpty [IsEmpty ι] (x : ι → A) :
    expChernChar x = 0 := by simp [expChernChar_def]

/-- Over a one-element index type $\iota$, `aHatGenus x` reduces to its single root factor. -/
@[grind =] theorem aHatGenus_of_unique [Unique ι] (x : ι → A) :
    aHatGenus x = FormalGroup.evalNilpotent1 (TauCeti.aHatSeries ℚ) (x default) := by
  rw [aHatGenus_def, Fintype.prod_unique]

/-- Over a one-element index type $\iota$, `hirzebruchLGenus x` reduces to its single root
factor. -/
@[grind =] theorem hirzebruchLGenus_of_unique [Unique ι] (x : ι → A) :
    hirzebruchLGenus x =
      FormalGroup.evalNilpotent1 (TauCeti.hirzebruchLSeries ℚ) (x default) := by
  rw [hirzebruchLGenus_def, Fintype.prod_unique]

/-- Over a one-element index type $\iota$, `toddGenus x` reduces to its single root factor. -/
@[grind =] theorem toddGenus_of_unique [Unique ι] (x : ι → A) :
    toddGenus x = FormalGroup.evalNilpotent1 (bernoulli'PowerSeries ℚ) (x default) := by
  rw [toddGenus_def, Fintype.prod_unique]

/-- Over a one-element index type $\iota$, `expChernChar x` reduces to its single root summand. -/
@[grind =] theorem expChernChar_of_unique [Unique ι] (x : ι → A) :
    expChernChar x = FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) (x default) := by
  rw [expChernChar_def, Fintype.sum_unique]

/-- Whitney sum multiplicativity $\widehat{A}(x \oplus y) = \widehat{A}(x) \, \widehat{A}(y)$. -/
@[simp, grind =] theorem aHatGenus_sumElim (x : ι → A) (y : κ → A) :
    aHatGenus (Sum.elim x y) = aHatGenus x * aHatGenus y := by
  simp [aHatGenus_def, Fintype.prod_sum_type]

/-- Whitney sum multiplicativity $L(x \oplus y) = L(x) \, L(y)$. -/
@[simp, grind =] theorem hirzebruchLGenus_sumElim (x : ι → A) (y : κ → A) :
    hirzebruchLGenus (Sum.elim x y) = hirzebruchLGenus x * hirzebruchLGenus y := by
  simp [hirzebruchLGenus_def, Fintype.prod_sum_type]

/-- Whitney sum multiplicativity $\mathrm{Td}(x \oplus y) = \mathrm{Td}(x) \, \mathrm{Td}(y)$. -/
@[simp, grind =] theorem toddGenus_sumElim (x : ι → A) (y : κ → A) :
    toddGenus (Sum.elim x y) = toddGenus x * toddGenus y := by
  simp [toddGenus_def, Fintype.prod_sum_type]

/-- Whitney sum additivity $\mathrm{ch}(x \oplus y) = \mathrm{ch}(x) + \mathrm{ch}(y)$. -/
@[simp, grind =] theorem expChernChar_sumElim (x : ι → A) (y : κ → A) :
    expChernChar (Sum.elim x y) = expChernChar x + expChernChar y := by
  simp [expChernChar_def, Fintype.sum_sum_type]

@[simp, grind =] theorem aHatGenus_comp_equiv (e : ι ≃ κ) (x : κ → A) :
    aHatGenus (x ∘ e) = aHatGenus x :=
  Fintype.prod_equiv e
    (fun i ↦ FormalGroup.evalNilpotent1 (TauCeti.aHatSeries ℚ) (x (e i)))
    (fun j ↦ FormalGroup.evalNilpotent1 (TauCeti.aHatSeries ℚ) (x j)) fun _ ↦ rfl

@[simp, grind =] theorem hirzebruchLGenus_comp_equiv (e : ι ≃ κ) (x : κ → A) :
    hirzebruchLGenus (x ∘ e) = hirzebruchLGenus x :=
  Fintype.prod_equiv e
    (fun i ↦ FormalGroup.evalNilpotent1 (TauCeti.hirzebruchLSeries ℚ) (x (e i)))
    (fun j ↦ FormalGroup.evalNilpotent1 (TauCeti.hirzebruchLSeries ℚ) (x j)) fun _ ↦ rfl

@[simp, grind =] theorem toddGenus_comp_equiv (e : ι ≃ κ) (x : κ → A) :
    toddGenus (x ∘ e) = toddGenus x :=
  Fintype.prod_equiv e
    (fun i ↦ FormalGroup.evalNilpotent1 (bernoulli'PowerSeries ℚ) (x (e i)))
    (fun j ↦ FormalGroup.evalNilpotent1 (bernoulli'PowerSeries ℚ) (x j)) fun _ ↦ rfl

@[simp, grind =] theorem expChernChar_comp_equiv (e : ι ≃ κ) (x : κ → A) :
    expChernChar (x ∘ e) = expChernChar x :=
  Fintype.sum_equiv e
    (fun i ↦ FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) (x (e i)))
    (fun j ↦ FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) (x j)) fun _ ↦ rfl

/-- Tensor-product multiplicativity $\mathrm{ch}(x \otimes y) = \mathrm{ch}(x) \,
\mathrm{ch}(y)$ when every root $x_i$ and $y_j$ is nilpotent. -/
theorem expChernChar_tensorRoots {x : ι → A} {y : κ → A}
    (hx : ∀ i : ι, IsNilpotent (x i)) (hy : ∀ j : κ, IsNilpotent (y j)) :
    expChernChar (tensorRoots x y) = expChernChar x * expChernChar y := by
  rw [expChernChar_def, expChernChar_def, expChernChar_def, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [tensorRoots_apply, FormalGroup.evalNilpotent1_exp_add (hx i) (hy j)]

/-- Parity invariance $\widehat{A}(-x) = \widehat{A}(x)$ for nilpotent root tuples. -/
theorem aHatGenus_neg {x : ι → A} (hx : ∀ i : ι, IsNilpotent (x i)) :
    aHatGenus (-x) = aHatGenus x := by
  rw [aHatGenus_def, aHatGenus_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply, ← FormalGroup.evalNilpotent1_rescale_neg_one _ (hx i),
    TauCeti.rescale_neg_one_aHatSeries]

/-- Parity invariance $L(-x) = L(x)$ for nilpotent root tuples. -/
theorem hirzebruchLGenus_neg {x : ι → A} (hx : ∀ i : ι, IsNilpotent (x i)) :
    hirzebruchLGenus (-x) = hirzebruchLGenus x := by
  rw [hirzebruchLGenus_def, hirzebruchLGenus_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply, ← FormalGroup.evalNilpotent1_rescale_neg_one _ (hx i),
    TauCeti.rescale_neg_one_hirzebruchLSeries]

/-- Every nilpotent evaluation $\exp(a)$ is a unit in $A$. -/
theorem isUnit_evalNilpotent1_exp {a : A} (ha : IsNilpotent a) :
    IsUnit (FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) a) :=
  FormalGroup.isUnit_evalNilpotent1 (by simp) ha

/-- For any nilpotent root tuple $x$, `aHatGenus x` is a unit in $A$. -/
theorem isUnit_aHatGenus {x : ι → A} (hx : ∀ i : ι, IsNilpotent (x i)) :
    IsUnit (aHatGenus x) :=
  IsUnit.prod_univ_iff.mpr fun i ↦
    FormalGroup.isUnit_evalNilpotent1 (by simp [TauCeti.constantCoeff_aHatSeries]) (hx i)

/-- For any nilpotent root tuple $x$, `hirzebruchLGenus x` is a unit in $A$. -/
theorem isUnit_hirzebruchLGenus {x : ι → A} (hx : ∀ i : ι, IsNilpotent (x i)) :
    IsUnit (hirzebruchLGenus x) :=
  IsUnit.prod_univ_iff.mpr fun i ↦
    FormalGroup.isUnit_evalNilpotent1 (by simp [TauCeti.constantCoeff_hirzebruchLSeries]) (hx i)

/-- For any nilpotent root tuple $x$, `toddGenus x` is a unit in $A$. -/
theorem isUnit_toddGenus {x : ι → A} (hx : ∀ i : ι, IsNilpotent (x i)) :
    IsUnit (toddGenus x) :=
  IsUnit.prod_univ_iff.mpr fun i ↦
    FormalGroup.isUnit_evalNilpotent1 (by simp [TauCeti.constantCoeff_bernoulli'PowerSeries]) (hx i)

end GeneraDefsAndWhitney

section SpinorHypercube
/-- Signed half-weight $\varepsilon(\sigma, j) = -1/2$ if $\sigma_j = \mathrm{true}$ and $1/2$
if $\sigma_j = \mathrm{false}$ on the Boolean hypercube $\{0, 1\}^m$. -/
def spinorWeightSign {m : ℕ} (σ : Fin m → Bool) (j : Fin m) : ℚ :=
  if σ j then -(1 / 2) else 1 / 2

theorem spinorWeightSign_def {m : ℕ} (σ : Fin m → Bool) (j : Fin m) :
    spinorWeightSign σ j = if σ j then -(1 / 2) else 1 / 2 := rfl

@[simp, grind =] theorem spinorWeightSign_of_true {m : ℕ} {σ : Fin m → Bool} {j : Fin m}
    (h : σ j = true) : spinorWeightSign σ j = -(1 / 2) := by simp [spinorWeightSign_def, h]

@[simp, grind =] theorem spinorWeightSign_of_false {m : ℕ} {σ : Fin m → Bool} {j : Fin m}
    (h : σ j = false) : spinorWeightSign σ j = 1 / 2 := by simp [spinorWeightSign_def, h]

@[simp, grind =] theorem spinorWeightSign_const_true {m : ℕ} (j : Fin m) :
    spinorWeightSign (fun _ : Fin m ↦ true) j = -(1 / 2) := rfl

@[simp, grind =] theorem spinorWeightSign_const_false {m : ℕ} (j : Fin m) :
    spinorWeightSign (fun _ : Fin m ↦ false) j = 1 / 2 := rfl

/-- Even-chirality predicate on $\sigma : \mathrm{Fin}\,m \to \mathrm{Bool}$, asserting that
the Hamming weight $|\{j : \sigma_j = \mathrm{true}\}|$ is even. -/
def IsEvenSpinorChirality {m : ℕ} (σ : Fin m → Bool) : Prop :=
  Even (Finset.univ.filter (fun j : Fin m ↦ σ j = true)).card

@[simp, grind =] theorem isEvenSpinorChirality_iff {m : ℕ} (σ : Fin m → Bool) :
    IsEvenSpinorChirality σ ↔ Even (Finset.univ.filter (fun j : Fin m ↦ σ j = true)).card :=
  Iff.rfl

/-- Decidability of `IsEvenSpinorChirality σ` for $\sigma : \mathrm{Fin}\,m \to
\mathrm{Bool}$. -/
instance instDecidableIsEvenSpinorChirality {m : ℕ} (σ : Fin m → Bool) :
    Decidable (IsEvenSpinorChirality σ) :=
  inferInstanceAs (Decidable (Even (Finset.univ.filter (fun j : Fin m ↦ σ j = true)).card))

/-- The all-`false` bitstring has even spinor chirality in every dimension $m$. -/
theorem isEvenSpinorChirality_const_false (m : ℕ) :
    IsEvenSpinorChirality (fun _ : Fin m ↦ false) := by simp

/-- Positive witness: `fun _ : Fin 1 ↦ false` has even spinor chirality. -/
theorem isEvenSpinorChirality_fin_one_false :
    IsEvenSpinorChirality (fun _ : Fin 1 ↦ false) := isEvenSpinorChirality_const_false 1

/-- Negative witness: `fun _ : Fin 1 ↦ true` has odd spinor chirality. -/
theorem not_isEvenSpinorChirality_fin_one_true :
    ¬ IsEvenSpinorChirality (fun _ : Fin 1 ↦ true) := by simp

/-- Non-vacuity witness for `IsEvenSpinorChirality` in every dimension $m$. -/
theorem exists_isEvenSpinorChirality (m : ℕ) :
    ∃ σ : Fin m → Bool, IsEvenSpinorChirality σ :=
  ⟨fun _ ↦ false, isEvenSpinorChirality_const_false m⟩

/-- Non-tautology witness failing `IsEvenSpinorChirality` in every positive dimension $m + 1$. -/
theorem exists_not_isEvenSpinorChirality_succ (m : ℕ) :
    ∃ σ : Fin (m + 1) → Bool, ¬ IsEvenSpinorChirality σ := by
  refine ⟨fun j ↦ decide (j = 0), ?_⟩
  have hcard : (Finset.univ.filter (fun j : Fin (m + 1) ↦ decide (j = 0) = true)).card = 1 := by
    have heq : Finset.univ.filter (fun j : Fin (m + 1) ↦ decide (j = 0) = true) = {0} := by
      ext j; simp
    rw [heq, Finset.card_singleton]
  rw [isEvenSpinorChirality_iff, hcard]
  exact Nat.not_even_one

private lemma prod_chirality_sign {A : Type*} [CommRing A] {m : ℕ} (σ : Fin m → Bool) :
    (∏ j : Fin m, (if σ j then (-1 : A) else 1)) =
      if IsEvenSpinorChirality σ then 1 else -1 := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  split_ifs with h
  · exact (isEvenSpinorChirality_iff σ |>.mp h).neg_one_pow
  · exact (Nat.not_even_iff_odd.mp (isEvenSpinorChirality_iff σ |>.not.mp h)).neg_one_pow

end SpinorHypercube

section HalfSpinorCharacters
variable {A : Type*} [CommRing A] [Algebra ℚ A]
/-- Signed spinor root weight $\sum_{j=0}^{m-1} \varepsilon(\sigma, j) \, x_j \in A$ attached
to $x : \mathrm{Fin}\,m \to A$ and $\sigma : \mathrm{Fin}\,m \to \mathrm{Bool}$. -/
def spinorRootWeight {m : ℕ} (x : Fin m → A) (σ : Fin m → Bool) : A :=
  ∑ j : Fin m, spinorWeightSign σ j • x j

theorem spinorRootWeight_def {m : ℕ} (x : Fin m → A) (σ : Fin m → Bool) :
    spinorRootWeight x σ = ∑ j : Fin m, spinorWeightSign σ j • x j := rfl

@[simp, grind =] theorem spinorRootWeight_zero_left {m : ℕ} (σ : Fin m → Bool) :
    spinorRootWeight (0 : Fin m → A) σ = 0 := by simp [spinorRootWeight_def]

@[simp, grind =] theorem spinorRootWeight_fin_zero (x : Fin 0 → A) (σ : Fin 0 → Bool) :
    spinorRootWeight x σ = 0 := by simp [spinorRootWeight_def]

/-- Positive half-spinor exponential Chern character $\mathrm{ch}(S^+)(x)$ summing
$\exp(\mathrm{spinorRootWeight}\,x\,\sigma)$ over even-chirality bitstrings $\sigma$. -/
noncomputable def halfSpinorPosChernChar {m : ℕ} (x : Fin m → A) : A :=
  ∑ σ ∈ Finset.univ.filter IsEvenSpinorChirality,
    FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) (spinorRootWeight x σ)

theorem halfSpinorPosChernChar_def {m : ℕ} (x : Fin m → A) :
    halfSpinorPosChernChar x =
      ∑ σ ∈ Finset.univ.filter IsEvenSpinorChirality,
        FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) (spinorRootWeight x σ) := rfl

/-- Negative half-spinor exponential Chern character $\mathrm{ch}(S^-)(x)$ summing
$\exp(\mathrm{spinorRootWeight}\,x\,\sigma)$ over odd-chirality bitstrings $\sigma$. -/
noncomputable def halfSpinorNegChernChar {m : ℕ} (x : Fin m → A) : A :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Bool ↦ ¬ IsEvenSpinorChirality σ),
    FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) (spinorRootWeight x σ)

theorem halfSpinorNegChernChar_def {m : ℕ} (x : Fin m → A) :
    halfSpinorNegChernChar x =
      ∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Bool ↦ ¬ IsEvenSpinorChirality σ),
        FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) (spinorRootWeight x σ) := rfl

private lemma evalNilpotent1_exp_spinorRootWeight {m : ℕ} {x : Fin m → A}
    (hx : ∀ j : Fin m, IsNilpotent (x j)) (σ : Fin m → Bool) :
    FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) (spinorRootWeight x σ) =
      ∏ j : Fin m,
        FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ)
          ((if σ j then -(2⁻¹ : ℚ) else 2⁻¹) • x j) := by
  rw [spinorRootWeight_def, FormalGroup.evalNilpotent1_exp_sum _ _
    (fun j _ ↦ (hx j).smul _)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [spinorWeightSign_def, one_div]

/-- Hypercube product factorization $\mathrm{ch}(S^+)(x) + \mathrm{ch}(S^-)(x) =
\prod_{j=0}^{m-1} (e^{x_j / 2} + e^{-x_j / 2})$ for nilpotent roots $x$. -/
theorem halfSpinorPosChernChar_add_halfSpinorNegChernChar {m : ℕ} {x : Fin m → A}
    (hx : ∀ j : Fin m, IsNilpotent (x j)) :
    halfSpinorPosChernChar x + halfSpinorNegChernChar x =
      ∏ j : Fin m,
        (FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) ((2⁻¹ : ℚ) • x j) +
          FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) ((-(2⁻¹ : ℚ)) • x j)) := by
  rw [halfSpinorPosChernChar_def, halfSpinorNegChernChar_def,
    Finset.sum_filter_add_sum_filter_not]
  let g : Fin m → Bool → A := fun j b ↦
    FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) ((if b then -(2⁻¹ : ℚ) else 2⁻¹) • x j)
  have hterm : ∀ σ : Fin m → Bool,
      FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) (spinorRootWeight x σ) =
        ∏ j : Fin m, g j (σ j) := evalNilpotent1_exp_spinorRootWeight hx
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

/-- Hypercube product factorization $\mathrm{ch}(S^+)(x) - \mathrm{ch}(S^-)(x) =
\prod_{j=0}^{m-1} (e^{x_j / 2} - e^{-x_j / 2})$ for nilpotent roots $x$. -/
theorem halfSpinorPosChernChar_sub_halfSpinorNegChernChar {m : ℕ} {x : Fin m → A}
    (hx : ∀ j : Fin m, IsNilpotent (x j)) :
    halfSpinorPosChernChar x - halfSpinorNegChernChar x =
      ∏ j : Fin m,
        (FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) ((2⁻¹ : ℚ) • x j) -
          FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) ((-(2⁻¹ : ℚ)) • x j)) := by
  let g : Fin m → Bool → A := fun j b ↦
    (if b then (-1 : A) else 1) *
      FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) ((if b then -(2⁻¹ : ℚ) else 2⁻¹) • x j)
  have hprod : ∀ σ : Fin m → Bool, (∏ j : Fin m, g j (σ j)) =
      (if IsEvenSpinorChirality σ then (1 : A) else -1) *
        FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) (spinorRootWeight x σ) := fun σ ↦ by
    simp only [g, Finset.prod_mul_distrib, prod_chirality_sign,
      evalNilpotent1_exp_spinorRootWeight hx]
  have hsum : (∑ σ : Fin m → Bool, ∏ j : Fin m, g j (σ j)) =
      halfSpinorPosChernChar x - halfSpinorNegChernChar x := by
    simp_rw [hprod]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ IsEvenSpinorChirality]
    have hpos : (∑ σ ∈ Finset.univ.filter IsEvenSpinorChirality,
        (if IsEvenSpinorChirality σ then (1 : A) else -1) *
          FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) (spinorRootWeight x σ)) =
        halfSpinorPosChernChar x := by
      rw [halfSpinorPosChernChar_def]
      exact Finset.sum_congr rfl fun σ hσ ↦ by rw [ite_eq_left (Finset.mem_filter.mp hσ).2, one_mul]
    have hneg : (∑ σ ∈ Finset.univ.filter (fun σ : Fin m → Bool ↦ ¬ IsEvenSpinorChirality σ),
        (if IsEvenSpinorChirality σ then (1 : A) else -1) *
          FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) (spinorRootWeight x σ)) =
        -halfSpinorNegChernChar x := by
      rw [halfSpinorNegChernChar_def, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun σ hσ ↦ by
        rw [ite_eq_right (Finset.mem_filter.mp hσ).2, neg_one_mul]
    rw [hpos, hneg, sub_eq_add_neg]
  rw [← hsum, ← Fintype.prod_sum g]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [g, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Total spinor rank evaluation $\mathrm{ch}(S^+)(0) + \mathrm{ch}(S^-)(0) = 2^m$ at $x = 0$. -/
theorem halfSpinorPosChernChar_zero_add_halfSpinorNegChernChar_zero (m : ℕ) :
    halfSpinorPosChernChar (0 : Fin m → A) + halfSpinorNegChernChar (0 : Fin m → A) =
      (2 : A) ^ m := by
  rw [halfSpinorPosChernChar_add_halfSpinorNegChernChar (fun _ ↦ IsNilpotent.zero)]
  simp [one_add_one_eq_two]

/-- Positive half-spinor rank evaluation $\mathrm{ch}(S^+)(0) = 2^m$ in dimension $m + 1$. -/
@[simp, grind =] theorem halfSpinorPosChernChar_zero_succ (m : ℕ) :
    halfSpinorPosChernChar (0 : Fin (m + 1) → A) = (2 : A) ^ m := by
  have hadd := halfSpinorPosChernChar_zero_add_halfSpinorNegChernChar_zero (A := A) (m + 1)
  have hsub : halfSpinorPosChernChar (0 : Fin (m + 1) → A) -
      halfSpinorNegChernChar (0 : Fin (m + 1) → A) = 0 := by
    rw [halfSpinorPosChernChar_sub_halfSpinorNegChernChar (fun _ ↦ IsNilpotent.zero)]
    simp
  have htwo : (2 : A) * halfSpinorPosChernChar (0 : Fin (m + 1) → A) = (2 : A) * (2 : A) ^ m := by
    linear_combination hadd + hsub + (by ring : (2 : A) ^ (m + 1) = (2 : A) * (2 : A) ^ m)
  have hhalf : (2 : A) * algebraMap ℚ A (2⁻¹ : ℚ) = 1 := by
    simpa using TauCeti.natCast_mul_algebraMap_inv (K := A) two_ne_zero
  linear_combination
    algebraMap ℚ A (2⁻¹ : ℚ) * htwo -
      (halfSpinorPosChernChar (0 : Fin (m + 1) → A) - (2 : A) ^ m) * hhalf

/-- Negative half-spinor rank evaluation $\mathrm{ch}(S^-)(0) = 2^m$ in dimension $m + 1$. -/
@[simp, grind =] theorem halfSpinorNegChernChar_zero_succ (m : ℕ) :
    halfSpinorNegChernChar (0 : Fin (m + 1) → A) = (2 : A) ^ m := by
  have hadd := halfSpinorPosChernChar_zero_add_halfSpinorNegChernChar_zero (A := A) (m + 1)
  rw [halfSpinorPosChernChar_zero_succ] at hadd
  linear_combination hadd - (by ring : (2 : A) ^ (m + 1) = (2 : A) ^ m + (2 : A) ^ m)

end HalfSpinorCharacters

section AtiyahSingerIntegrands
variable {A : Type*} [CommRing A] [Algebra ℚ A]
private lemma aHatSeries_mul_rescale_exp_add_rat :
    TauCeti.aHatSeries ℚ *
        (PowerSeries.rescale (2⁻¹ : ℚ) (PowerSeries.exp ℚ) +
          PowerSeries.rescale (-(2⁻¹ : ℚ)) (PowerSeries.exp ℚ)) =
      2 * PowerSeries.rescale (2⁻¹ : ℚ) (TauCeti.hirzebruchLSeries ℚ) := by
  have hL := congrArg (PowerSeries.rescale (2⁻¹ : ℚ)) (TauCeti.hirzebruchLSeries_mul_sub ℚ)
  simp only [map_mul, map_sub, map_add, PowerSeries.rescale_rescale, PowerSeries.rescale_X,
    neg_one_mul] at hL
  have hA := TauCeti.aHatSeries_mul_sub ℚ
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hA
  have h2 : (2 : PowerSeries ℚ) * PowerSeries.C (2⁻¹ : ℚ) = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]
    norm_num
  set ePos := PowerSeries.rescale (2⁻¹ : ℚ) (PowerSeries.exp ℚ)
  set eNeg := PowerSeries.rescale (-(2⁻¹ : ℚ)) (PowerSeries.exp ℚ)
  set Lhalf := PowerSeries.rescale (2⁻¹ : ℚ) (TauCeti.hirzebruchLSeries ℚ)
  apply PowerSeries.mul_X_cancel
  linear_combination
    2 * Lhalf * hA - 2 * TauCeti.aHatSeries ℚ * hL -
      TauCeti.aHatSeries ℚ * (ePos + eNeg) * PowerSeries.X * h2

private lemma evalNilpotent1_aHat_mul_sub {a : A} (ha : IsNilpotent a) :
    FormalGroup.evalNilpotent1 (TauCeti.aHatSeries ℚ) a *
        (FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) ((2⁻¹ : ℚ) • a) -
          FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) ((-(2⁻¹ : ℚ)) • a)) = a := by
  have h := congrArg (FormalGroup.evalNilpotent1AlgHom ha) (TauCeti.aHatSeries_mul_sub ℚ)
  simp only [map_mul, map_sub, FormalGroup.evalNilpotent1AlgHom_apply,
    Algebra.algebraMap_self, RingHom.id_apply, FormalGroup.evalNilpotent1_rescale _ _ ha,
    FormalGroup.evalNilpotent1_X ha] at h
  exact h

private lemma evalNilpotent1_aHat_mul_add {a : A} (ha : IsNilpotent a) :
    FormalGroup.evalNilpotent1 (TauCeti.aHatSeries ℚ) a *
        (FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) ((2⁻¹ : ℚ) • a) +
          FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) ((-(2⁻¹ : ℚ)) • a)) =
      2 * FormalGroup.evalNilpotent1 (TauCeti.hirzebruchLSeries ℚ) ((2⁻¹ : ℚ) • a) := by
  have h := congrArg (FormalGroup.evalNilpotent1AlgHom ha) aHatSeries_mul_rescale_exp_add_rat
  simp only [map_mul, map_add, map_ofNat, FormalGroup.evalNilpotent1AlgHom_apply,
    FormalGroup.evalNilpotent1_rescale _ _ ha] at h
  exact h

/-- Algebraic Chern–Gauss–Bonnet / de Rham integrand identity:
$\widehat{A}(x)\bigl(\mathrm{ch}(S^+)(x) - \mathrm{ch}(S^-)(x)\bigr) = \prod_{j=0}^{m-1}
x_j$ for nilpotent roots $x$. -/
theorem aHatGenus_mul_halfSpinorPos_sub_halfSpinorNeg {m : ℕ} {x : Fin m → A}
    (hx : ∀ j : Fin m, IsNilpotent (x j)) :
    aHatGenus x * (halfSpinorPosChernChar x - halfSpinorNegChernChar x) =
      ∏ j : Fin m, x j := by
  rw [aHatGenus_def, halfSpinorPosChernChar_sub_halfSpinorNegChernChar hx,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ evalNilpotent1_aHat_mul_sub (hx j)

/-- Top-Chern form of the algebraic Chern–Gauss–Bonnet integrand identity:
$\widehat{A}(x)\bigl(\mathrm{ch}(S^+)(x) - \mathrm{ch}(S^-)(x)\bigr) = c_m(x)$. -/
theorem aHatGenus_mul_halfSpinorPos_sub_halfSpinorNeg_eq_topChernClass {m : ℕ} {x : Fin m → A}
    (hx : ∀ j : Fin m, IsNilpotent (x j)) :
    aHatGenus x * (halfSpinorPosChernChar x - halfSpinorNegChernChar x) = topChernClass x := by
  rw [aHatGenus_mul_halfSpinorPos_sub_halfSpinorNeg hx, topChernClass_def]

/-- Algebraic Hirzebruch signature integrand identity:
$\widehat{A}(x)\bigl(\mathrm{ch}(S^+)(x) + \mathrm{ch}(S^-)(x)\bigr) = 2^m \, L(x / 2)$ for
nilpotent roots $x$. -/
theorem aHatGenus_mul_halfSpinorPos_add_halfSpinorNeg {m : ℕ} {x : Fin m → A}
    (hx : ∀ j : Fin m, IsNilpotent (x j)) :
    aHatGenus x * (halfSpinorPosChernChar x + halfSpinorNegChernChar x) =
      (2 : A) ^ m * hirzebruchLGenus (fun j : Fin m ↦ (2⁻¹ : ℚ) • x j) := by
  rw [aHatGenus_def, halfSpinorPosChernChar_add_halfSpinorNegChernChar hx,
    ← Finset.prod_mul_distrib, hirzebruchLGenus_def]
  calc (∏ j : Fin m, FormalGroup.evalNilpotent1 (TauCeti.aHatSeries ℚ) (x j) *
          (FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) ((2⁻¹ : ℚ) • x j) +
            FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) ((-(2⁻¹ : ℚ)) • x j)))
    _ = ∏ j : Fin m,
          (2 : A) * FormalGroup.evalNilpotent1 (TauCeti.hirzebruchLSeries ℚ) ((2⁻¹ : ℚ) • x j) :=
        Finset.prod_congr rfl fun j _ ↦ evalNilpotent1_aHat_mul_add (hx j)
    _ = (2 : A) ^ m *
          ∏ j : Fin m,
            FormalGroup.evalNilpotent1 (TauCeti.hirzebruchLSeries ℚ) ((2⁻¹ : ℚ) • x j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Normalized Hirzebruch signature integrand identity:
$2^{-m} \widehat{A}(x)\bigl(\mathrm{ch}(S^+)(x) + \mathrm{ch}(S^-)(x)\bigr) = L(x / 2)$ for
nilpotent roots $x$. -/
theorem inv_two_pow_smul_aHatGenus_mul_halfSpinorPos_add_halfSpinorNeg {m : ℕ} {x : Fin m → A}
    (hx : ∀ j : Fin m, IsNilpotent (x j)) :
    ((2⁻¹ : ℚ) ^ m) • (aHatGenus x * (halfSpinorPosChernChar x + halfSpinorNegChernChar x)) =
      hirzebruchLGenus (fun j : Fin m ↦ (2⁻¹ : ℚ) • x j) := by
  rw [aHatGenus_mul_halfSpinorPos_add_halfSpinorNeg hx, Algebra.smul_def, map_pow, ← mul_assoc,
    ← mul_pow]
  have hhalf : algebraMap ℚ A (2⁻¹ : ℚ) * (2 : A) = 1 := by
    simpa [mul_comm] using TauCeti.natCast_mul_algebraMap_inv (K := A) two_ne_zero
  rw [hhalf, one_pow, one_mul]

/-- Counterexample witnessing that the $2^m$ spinor-rank factor cannot be omitted from the
unnormalized signature integrand for $m = 1$ over $\mathbb{Q}$ (at $x = 0$, $1 \cdot 2 \neq
1$). -/
theorem aHatGenus_mul_halfSpinorPos_add_halfSpinorNeg_zero_fin_one_ne :
    aHatGenus (0 : Fin 1 → ℚ) *
        (halfSpinorPosChernChar (0 : Fin 1 → ℚ) + halfSpinorNegChernChar (0 : Fin 1 → ℚ)) ≠
      hirzebruchLGenus (fun j : Fin 1 ↦ (2⁻¹ : ℚ) • (0 : Fin 1 → ℚ) j) := by
  rw [aHatGenus_mul_halfSpinorPos_add_halfSpinorNeg (fun _ ↦ IsNilpotent.zero),
    show (fun j : Fin 1 ↦ (2⁻¹ : ℚ) • (0 : Fin 1 → ℚ) j) = 0 by ext; simp, hirzebruchLGenus_zero]
  norm_num

private lemma evalNilpotent1_hirzebruchLSeries_of_pow_four_eq_zero {a : A} (ha : a ^ 4 = 0) :
    FormalGroup.evalNilpotent1 (TauCeti.hirzebruchLSeries ℚ) a =
      1 + algebraMap ℚ A (1 / 3) * a ^ 2 := by
  rw [FormalGroup.evalNilpotent1_eq_sum_range _ ha]
  have h1 : PowerSeries.coeff 1 (TauCeti.hirzebruchLSeries ℚ) = 0 :=
    TauCeti.coeff_hirzebruchLSeries_of_odd ℚ odd_one
  have h3 : PowerSeries.coeff 3 (TauCeti.hirzebruchLSeries ℚ) = 0 :=
    TauCeti.coeff_hirzebruchLSeries_of_odd ℚ (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.constantCoeff_hirzebruchLSeries, one_smul,
    h1, h3, zero_smul, add_zero, TauCeti.coeff_two_hirzebruchLSeries, Algebra.algebraMap_self,
    RingHom.id_apply]
  rw [Algebra.smul_def]

/-- Four-dimensional ($m = 2$) quadratic truncation of the Hirzebruch $L$-genus when
$x_0^4 = 0$ and $x_1^4 = 0$:
$L(x_0, x_1) = 1 + \frac{1}{3}(x_0^2 + x_1^2) + \frac{1}{9} x_0^2 x_1^2$. -/
theorem hirzebruchLGenus_fin_two_of_pow_four_eq_zero {x : Fin 2 → A}
    (hx0 : x 0 ^ 4 = 0) (hx1 : x 1 ^ 4 = 0) :
    hirzebruchLGenus x =
      1 + algebraMap ℚ A (1 / 3) * (x 0 ^ 2 + x 1 ^ 2) +
        algebraMap ℚ A (1 / 9) * (x 0 ^ 2 * x 1 ^ 2) := by
  rw [hirzebruchLGenus_def, Fin.prod_univ_two,
    evalNilpotent1_hirzebruchLSeries_of_pow_four_eq_zero hx0,
    evalNilpotent1_hirzebruchLSeries_of_pow_four_eq_zero hx1]
  have h9 : algebraMap ℚ A (1 / 3) * algebraMap ℚ A (1 / 3) = algebraMap ℚ A (1 / 9) := by
    rw [← map_mul]; norm_num
  calc (1 + algebraMap ℚ A (1 / 3) * x 0 ^ 2) * (1 + algebraMap ℚ A (1 / 3) * x 1 ^ 2)
    _ = 1 + algebraMap ℚ A (1 / 3) * (x 0 ^ 2 + x 1 ^ 2) +
          (algebraMap ℚ A (1 / 3) * algebraMap ℚ A (1 / 3)) * (x 0 ^ 2 * x 1 ^ 2) := by ring
    _ = 1 + algebraMap ℚ A (1 / 3) * (x 0 ^ 2 + x 1 ^ 2) +
          algebraMap ℚ A (1 / 9) * (x 0 ^ 2 * x 1 ^ 2) := by rw [h9]

/-- Four-dimensional Hirzebruch signature formula $L(x_0, x_1) = 1 + \frac{1}{3} p_1(x)$ when
$x_0^4 = 0$, $x_1^4 = 0$, and $x_0^2 x_1^2 = 0$. -/
theorem hirzebruchLGenus_fin_two_eq_one_add_third_pontryaginClass_one {x : Fin 2 → A}
    (hx0 : x 0 ^ 4 = 0) (hx1 : x 1 ^ 4 = 0) (hx01 : x 0 ^ 2 * x 1 ^ 2 = 0) :
    hirzebruchLGenus x = 1 + algebraMap ℚ A (1 / 3) * pontryaginClass x 1 := by
  rw [hirzebruchLGenus_fin_two_of_pow_four_eq_zero hx0 hx1, hx01, mul_zero, add_zero,
    pontryaginClass_one, Fin.sum_univ_two]

/-- Algebraic $\mathrm{Spin}^c$ / Todd identity $\widehat{A}(x) \, \exp\bigl(\frac{1}{2}
c_1(x)\bigr) = \mathrm{Td}(x)$ for any finite tuple $x : \iota \to A$ of nilpotent roots. -/
theorem aHatGenus_mul_exp_half_firstChernClass {ι : Type*} [Fintype ι] {x : ι → A}
    (hx : ∀ i : ι, IsNilpotent (x i)) :
    aHatGenus x *
        FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) ((2⁻¹ : ℚ) • firstChernClass x) =
      toddGenus x := by
  rw [firstChernClass_def, Finset.smul_sum,
    FormalGroup.evalNilpotent1_exp_sum _ _ (fun i _ ↦ (hx i).smul _),
    aHatGenus_def, toddGenus_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h := congrArg (FormalGroup.evalNilpotent1AlgHom (hx i))
    (TauCeti.bernoulli'PowerSeries_eq_rescale_exp_mul_aHatSeries ℚ)
  simp only [map_mul, FormalGroup.evalNilpotent1AlgHom_apply, Algebra.algebraMap_self,
    RingHom.id_apply, FormalGroup.evalNilpotent1_rescale _ _ (hx i)] at h
  rw [h, mul_comm]

/-- Algebraic $\mathrm{Spin}^c$ / Hirzebruch–Riemann–Roch integrand identity
$\widehat{A}(x) \, \exp\bigl(\frac{1}{2} c_1(x)\bigr) \, \mathrm{ch}(y) =
\mathrm{Td}(x) \, \mathrm{ch}(y)$ for nilpotent $x$ and any auxiliary root tuple $y$. -/
theorem aHatGenus_mul_exp_half_firstChernClass_mul_expChernChar {ι κ : Type*}
    [Fintype ι] [Fintype κ] {x : ι → A} (hx : ∀ i : ι, IsNilpotent (x i)) (y : κ → A) :
    aHatGenus x *
        FormalGroup.evalNilpotent1 (PowerSeries.exp ℚ) ((2⁻¹ : ℚ) • firstChernClass x) *
        expChernChar y =
      toddGenus x * expChernChar y := by
  rw [aHatGenus_mul_exp_half_firstChernClass hx]

end AtiyahSingerIntegrands

section MatrixChernWeil

section TensorSumDef
variable {n p R : Type*} [Semiring R] [DecidableEq n] [DecidableEq p]
/-- Lie-algebra Kronecker tensor-sum curvature $\Omega \boxplus \Theta = \Omega \otimes I_p +
I_n \otimes \Theta \in M_{n \times p}(R)$. -/
def matrixTensorSum (Ω : Matrix n n R) (Θ : Matrix p p R) : Matrix (n × p) (n × p) R :=
  Matrix.kroneckerMap (· * ·) Ω (1 : Matrix p p R) +
    Matrix.kroneckerMap (· * ·) (1 : Matrix n n R) Θ

theorem matrixTensorSum_def (Ω : Matrix n n R) (Θ : Matrix p p R) :
    matrixTensorSum Ω Θ =
      Matrix.kroneckerMap (· * ·) Ω (1 : Matrix p p R) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix n n R) Θ := rfl

@[simp, grind =] theorem matrixTensorSum_apply (Ω : Matrix n n R) (Θ : Matrix p p R)
    (i j : n × p) : matrixTensorSum Ω Θ i j =
      Ω i.1 j.1 * (1 : Matrix p p R) i.2 j.2 + (1 : Matrix n n R) i.1 j.1 * Θ i.2 j.2 := rfl

end TensorSumDef

section MatrixCharLaws
variable {n p R : Type*} [CommRing R] [Algebra ℚ R] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p]
/-- Degree-$k$ Chern–Weil matrix character $\mathrm{ch}_k(\Omega) = \frac{1}{k!}
\mathrm{tr}(\Omega^k) \in R$ of a square matrix $\Omega \in M_n(R)$. -/
noncomputable def chernWeilMatrixChar (Ω : Matrix n n R) (k : ℕ) : R :=
  algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * Matrix.trace (Ω ^ k)

theorem chernWeilMatrixChar_def (Ω : Matrix n n R) (k : ℕ) :
    chernWeilMatrixChar Ω k =
      algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * Matrix.trace (Ω ^ k) := rfl

@[simp, grind =] theorem chernWeilMatrixChar_zero (Ω : Matrix n n R) :
    chernWeilMatrixChar Ω 0 = (Fintype.card n : R) := by simp [chernWeilMatrixChar_def]

@[simp, grind =] theorem chernWeilMatrixChar_one (Ω : Matrix n n R) :
    chernWeilMatrixChar Ω 1 = Matrix.trace Ω := by simp [chernWeilMatrixChar_def]

/-- $\mathrm{GL}_n(R)$-conjugation invariance $\mathrm{ch}_k(g \Omega g^{-1}) =
\mathrm{ch}_k(\Omega)$ of the matrix Chern–Weil character. -/
theorem chernWeilMatrixChar_conj (g : Units (Matrix n n R)) (Ω : Matrix n n R) (k : ℕ) :
    chernWeilMatrixChar (g.val * Ω * g⁻¹.val) k = chernWeilMatrixChar Ω k := by
  rw [chernWeilMatrixChar_def, chernWeilMatrixChar_def, Units.conj_pow,
    Matrix.trace_units_conj g (Ω ^ k)]

/-- Block-diagonal additivity $\mathrm{ch}_k(\Omega \oplus \Theta) = \mathrm{ch}_k(\Omega) +
\mathrm{ch}_k(\Theta)$ of the matrix Chern–Weil character. -/
theorem chernWeilMatrixChar_fromBlocks_zero (Ω : Matrix n n R) (Θ : Matrix p p R) (k : ℕ) :
    chernWeilMatrixChar (Matrix.fromBlocks Ω 0 0 Θ) k =
      chernWeilMatrixChar Ω k + chernWeilMatrixChar Θ k := by
  have htr : ∀ (A : Matrix n n R) (D : Matrix p p R),
      Matrix.trace (Matrix.fromBlocks A 0 0 D) = Matrix.trace A + Matrix.trace D :=
    fun A D ↦ by simp [Matrix.trace, Fintype.sum_sum_type]
  rw [chernWeilMatrixChar_def, chernWeilMatrixChar_def, chernWeilMatrixChar_def,
    Matrix.fromBlocks_diagonal_pow, htr, mul_add]

open scoped Kronecker in
/-- Cauchy binomial convolution $\mathrm{ch}_k(\Omega \boxplus \Theta) = \sum_{j=0}^k
\mathrm{ch}_j(\Omega) \, \mathrm{ch}_{k - j}(\Theta)$ for the Kronecker tensor-sum matrix. -/
theorem chernWeilMatrixChar_matrixTensorSum (Ω : Matrix n n R) (Θ : Matrix p p R) (k : ℕ) :
    chernWeilMatrixChar (matrixTensorSum Ω Θ) k =
      ∑ j ∈ Finset.range (k + 1),
        chernWeilMatrixChar Ω j * chernWeilMatrixChar Θ (k - j) := by
  have hcomm : Commute (Ω ⊗ₖ (1 : Matrix p p R)) ((1 : Matrix n n R) ⊗ₖ Θ) := by
    change (Ω ⊗ₖ (1 : Matrix p p R)) * ((1 : Matrix n n R) ⊗ₖ Θ) =
      ((1 : Matrix n n R) ⊗ₖ Θ) * (Ω ⊗ₖ (1 : Matrix p p R))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  have hpowL : ∀ j : ℕ, (Ω ⊗ₖ (1 : Matrix p p R)) ^ j = (Ω ^ j) ⊗ₖ (1 : Matrix p p R) := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← pow_succ]
  have hpowR : ∀ j : ℕ, ((1 : Matrix n n R) ⊗ₖ Θ) ^ j = (1 : Matrix n n R) ⊗ₖ (Θ ^ j) := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← pow_succ]
  rw [chernWeilMatrixChar_def, matrixTensorSum_def]
  change algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
      Matrix.trace ((Ω ⊗ₖ (1 : Matrix p p R) + (1 : Matrix n n R) ⊗ₖ Θ) ^ k) = _
  rw [hcomm.add_pow, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hmap := congrArg (algebraMap ℚ R) (inv_factorial_mul_choose_rat k j hjk)
  simp only [map_mul, map_natCast] at hmap
  rw [hpowL, hpowR, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    ← Nat.cast_comm, ← nsmul_eq_mul, Matrix.trace_smul, Matrix.trace_kronecker, nsmul_eq_mul,
    chernWeilMatrixChar_def, chernWeilMatrixChar_def]
  calc algebraMap ℚ R (k.factorial : ℚ)⁻¹ *
        ((k.choose j : R) * (Matrix.trace (Ω ^ j) * Matrix.trace (Θ ^ (k - j))))
    _ = (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * (k.choose j : R)) *
          (Matrix.trace (Ω ^ j) * Matrix.trace (Θ ^ (k - j))) := by ring
    _ = (algebraMap ℚ R (j.factorial : ℚ)⁻¹ * algebraMap ℚ R ((k - j).factorial : ℚ)⁻¹) *
          (Matrix.trace (Ω ^ j) * Matrix.trace (Θ ^ (k - j))) := by rw [hmap]
    _ = (algebraMap ℚ R (j.factorial : ℚ)⁻¹ * Matrix.trace (Ω ^ j)) *
          (algebraMap ℚ R ((k - j).factorial : ℚ)⁻¹ * Matrix.trace (Θ ^ (k - j))) := by ring

end MatrixCharLaws
end MatrixChernWeil

section ProjectiveNonVacuity
private lemma evalNilpotent1_of_pow_three_eq_zero {A : Type*} [CommRing A] [Algebra ℚ A]
    {g : PowerSeries ℚ} (h0 : PowerSeries.constantCoeff g = 1) (h1 : PowerSeries.coeff 1 g = 0)
    {a : A} (ha : a ^ 3 = 0) :
    FormalGroup.evalNilpotent1 g a = 1 + PowerSeries.coeff 2 g • a ^ 2 := by
  rw [FormalGroup.evalNilpotent1_eq_sum_range _ ha]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    PowerSeries.coeff_zero_eq_constantCoeff, h0, one_smul, h1, zero_smul, add_zero]

private lemma one_add_smul_projectiveOrientationClass_two_sq_ne_one {q : ℚ} (hq : q ≠ 0) :
    (1 : CPNCohomology ℚ 2) + q • projectiveOrientationClass ℚ 2 ^ 2 ≠ 1 := by
  intro h
  have hsmul : q • projectiveOrientationClass ℚ 2 ^ 2 = 0 := by linear_combination h
  have hsq : projectiveOrientationClass ℚ 2 ^ 2 = 0 := by
    have hmul := congrArg (q⁻¹ • ·) hsmul
    rw [smul_zero, smul_smul, inv_mul_cancel₀ hq, one_smul] at hmul
    exact hmul
  exact projectiveOrientationClass_pow_ne_zero (R := ℚ) (k := 2) (N := 2) le_rfl hsq

/-- Explicit evaluation $\widehat{A}(\xi_2) = 1 - \frac{1}{24} \xi_2^2$ on $H_{\mathbb{Q}}^*
(\mathbb{CP}^2)$. -/
theorem aHatGenus_singleton_projectiveOrientationClass_two :
    aHatGenus (![projectiveOrientationClass ℚ 2] : Fin 1 → CPNCohomology ℚ 2) =
      1 + (-1 / 24 : ℚ) • projectiveOrientationClass ℚ 2 ^ 2 := by
  rw [aHatGenus_of_unique, Matrix.cons_val_fin_one,
    evalNilpotent1_of_pow_three_eq_zero (TauCeti.constantCoeff_aHatSeries ℚ)
      (TauCeti.coeff_aHatSeries_of_odd ℚ odd_one) (projectiveOrientationClass_pow_succ 2)]
  simp [TauCeti.coeff_two_aHatSeries]

/-- Explicit evaluation $L(\xi_2) = 1 + \frac{1}{3} \xi_2^2$ on $H_{\mathbb{Q}}^*
(\mathbb{CP}^2)$. -/
theorem hirzebruchLGenus_singleton_projectiveOrientationClass_two :
    hirzebruchLGenus (![projectiveOrientationClass ℚ 2] : Fin 1 → CPNCohomology ℚ 2) =
      1 + (1 / 3 : ℚ) • projectiveOrientationClass ℚ 2 ^ 2 := by
  rw [hirzebruchLGenus_of_unique, Matrix.cons_val_fin_one,
    evalNilpotent1_of_pow_three_eq_zero (TauCeti.constantCoeff_hirzebruchLSeries ℚ)
      (TauCeti.coeff_hirzebruchLSeries_of_odd ℚ odd_one) (projectiveOrientationClass_pow_succ 2)]
  simp [TauCeti.coeff_two_hirzebruchLSeries]

/-- On $H_{\mathbb{Q}}^*(\mathbb{CP}^2)$, $\widehat{A}(\xi_2) \neq 1$. -/
theorem aHatGenus_singleton_projectiveOrientationClass_two_ne_one :
    aHatGenus (![projectiveOrientationClass ℚ 2] : Fin 1 → CPNCohomology ℚ 2) ≠ 1 := by
  rw [aHatGenus_singleton_projectiveOrientationClass_two]
  exact one_add_smul_projectiveOrientationClass_two_sq_ne_one (by norm_num)

/-- On $H_{\mathbb{Q}}^*(\mathbb{CP}^2)$, $L(\xi_2) \neq 1$. -/
theorem hirzebruchLGenus_singleton_projectiveOrientationClass_two_ne_one :
    hirzebruchLGenus (![projectiveOrientationClass ℚ 2] : Fin 1 → CPNCohomology ℚ 2) ≠ 1 := by
  rw [hirzebruchLGenus_singleton_projectiveOrientationClass_two]
  exact one_add_smul_projectiveOrientationClass_two_sq_ne_one (by norm_num)

/-- Non-vacuity witness in $H_{\mathbb{Q}}^*(\mathbb{CP}^2)$ exhibiting a nilpotent class $u$ with
$u^2 \neq 0$ and $u^3 = 0$ where both $\widehat{A}(u) \neq 1$ and $L(u) \neq 1$. -/
theorem exists_nilpotent_cpnCohomology_two_genera_ne_one :
    ∃ u : CPNCohomology ℚ 2,
      IsNilpotent u ∧ u ^ 2 ≠ 0 ∧ u ^ 3 = 0 ∧
        aHatGenus ![u] ≠ 1 ∧ hirzebruchLGenus ![u] ≠ 1 :=
  ⟨projectiveOrientationClass ℚ 2,
    isNilpotent_projectiveOrientationClass 2,
    projectiveOrientationClass_pow_ne_zero (R := ℚ) (k := 2) (N := 2) le_rfl,
    projectiveOrientationClass_pow_succ 2,
    aHatGenus_singleton_projectiveOrientationClass_two_ne_one,
    hirzebruchLGenus_singleton_projectiveOrientationClass_two_ne_one⟩

end ProjectiveNonVacuity

end AlgebraicTopology
