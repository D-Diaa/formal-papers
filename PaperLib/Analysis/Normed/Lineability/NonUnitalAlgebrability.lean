/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.Lineability.Basic
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Non-Unital Algebrability, Strong Algebrability, and Pointwise `ℓᵖ` Banach Algebras

This module develops under standard Lean axioms the general algebraic and functional-analytic
foundations of $\kappa$-algebrability and strong $\kappa$-algebrability for subsets of non-unital
algebras, together with the universal evaluation calculus for multivariate polynomials with zero
constant term, the scoped pointwise Banach algebra structure on $\ell^p$ sequence spaces, and the
existence of continuum-sized $\mathbb{Q}$-linearly independent subsets inside every nonempty open
real interval.

## Main definitions

* `PaperLib.MvPolynomial.zeroConstSubalgebra`, `PaperLib.MvPolynomial.evalZeroConst`: the
  augmentation non-unital subalgebra of multivariate polynomials with zero constant term and its
  universal `NonUnitalAlgHom` into any commutative non-unital `𝕜`-algebra via `Unitization 𝕜 A`.
* `PaperLib.Set.IsAlgebrable`, `PaperLib.Set.IsNonUnitalStronglyAlgebrable`: $\kappa$-algebrability
  and non-unital strong $\kappa$-algebrability of subsets of non-unital `𝕜`-algebras.
* `PaperLib.lp.instPointwiseMul`, `PaperLib.lp.instPointwiseNonUnitalRing`,
  `PaperLib.lp.instPointwiseNonUnitalNormedRing`, `PaperLib.lp.instPointwiseNonUnitalCommRing`,
  `PaperLib.lp.instPointwiseNonUnitalNormedCommRing`, `PaperLib.lp.instPointwiseIsScalarTower`,
  `PaperLib.lp.instPointwiseSMulCommClass`, `PaperLib.lp.evalNonUnitalAlgHom`: scoped
  (`PaperLib.lp.Pointwise`) pointwise Banach algebra instances on `lp B p` for $1 \le p \le \infty$
  and coordinate evaluation homomorphisms.

## Main results

* `PaperLib.MvPolynomial.evalZeroConst_X`, `PaperLib.MvPolynomial.evalZeroConst_monomial`,
  `PaperLib.MvPolynomial.map_evalZeroConst`, `PaperLib.MvPolynomial.evalZeroConst_rename`,
  `PaperLib.MvPolynomial.adjoin_range_X_zeroConstSubalgebra`,
  `PaperLib.MvPolynomial.range_evalZeroConst`, `PaperLib.MvPolynomial.evalZeroConst_unique`,
  `PaperLib.MvPolynomial.linearIndependent_of_injective_evalZeroConst`,
  `PaperLib.MvPolynomial.cardinal_lift_le_of_adjoin_zeroConstSubalgebra_eq_top`,
  `PaperLib.MvPolynomial.cardinal_le_of_adjoin_zeroConstSubalgebra_eq_top`: generator, monomial,
  homomorphism-composition, variable-renaming, range, uniqueness, linear-independence, and
  generating-cardinality API for `PaperLib.MvPolynomial.evalZeroConst`.
* `PaperLib.Set.isAlgebrable_zero`, `PaperLib.Set.isAlgebrable_one_iff`,
  `PaperLib.Set.isNonUnitalStronglyAlgebrable_zero`,
  `PaperLib.Set.isNonUnitalStronglyAlgebrable_iff_nonUnitalAlgEquiv`,
  `PaperLib.Set.IsNonUnitalStronglyAlgebrable.isAlgebrable`,
  `PaperLib.Set.IsNonUnitalStronglyAlgebrable.isLineable`,
  `PaperLib.Set.isNonUnitalStronglyAlgebrable_of_mvPolynomial`,
  `PaperLib.Set.isNonUnitalStronglyAlgebrable_aleph0_of_mvPolynomial`: boundary characterizations at
  $\kappa = 0$ and $\kappa = 1$, equivalence with free non-unital subalgebra embeddings,
  implications to $\kappa$-algebrability and $\kappa$-lineability over fields, and the
  finite-variable multivariate polynomial criterion.
* `PaperLib.Memℓp.mul`, `PaperLib.lp.norm_pointwiseMul_le`, `PaperLib.lp.evalZeroConst_apply`:
  closure of `Memℓp` under coordinatewise multiplication, norm submultiplicativity on `lp B p`, and
  coordinate evaluation of zero-constant-term polynomials in `lp (fun _ : ι ↦ 𝕜) p`.
* `PaperLib.Real.exists_linearIndependent_rat_Ioo`: every nonempty open interval
  $(a, b) \subseteq \mathbb{R}$ contains a $\mathbb{Q}$-linearly independent subset of cardinality
  $\mathfrak{c}$.

## References

* A. Bartoszewicz and S. Głąb, *Strong algebrability of sets of sequences and functions*,
  Proceedings of the American Mathematical Society 141 (2013), no. 3, 827–835,
  DOI: 10.1090/s0002-9939-2012-11377-2.
* L. Bernal-González, D. Pellegrino, and J. Seoane-Sepúlveda, *Linear subsets of nonlinear sets in
  topological vector spaces*, Bulletin of the American Mathematical Society 51 (2013), no. 1,
  71–130, DOI: 10.1090/s0273-0979-2013-01421-6.
* M. Balcerzak, A. Bartoszewicz, and M. Filipczak, *Nonseparable spaceability and strong
  algebrability of sets of continuous singular functions*, Journal of Mathematical Analysis and
  Applications 407 (2013), no. 2, 263–269, DOI: 10.1016/j.jmaa.2013.05.019.
* M. Fabian, P. Habala, P. Hájek, V. Montesinos, and V. Zizler, *Banach Space Theory*, Springer,
  2010, DOI: 10.1007/978-1-4419-7515-7.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998,
  DOI: 10.1007/978-1-4612-0603-3.
-/

public section

open scoped Cardinal ENNReal

universe u v

namespace PaperLib

/-! ### Free commutative non-unital polynomial algebra and universal evaluation -/

namespace MvPolynomial

section ZeroConstSemiring

/-- The augmentation non-unital subalgebra of `MvPolynomial σ 𝕜` consisting of all multivariate
polynomials with zero constant term. -/
def zeroConstSubalgebra (𝕜 σ : Type*) [CommSemiring 𝕜] :
    NonUnitalSubalgebra 𝕜 (_root_.MvPolynomial σ 𝕜) where
  carrier := {P : _root_.MvPolynomial σ 𝕜 | _root_.MvPolynomial.constantCoeff P = 0}
  mul_mem' {P Q} hP _ := by
    change _root_.MvPolynomial.constantCoeff (P * Q) = 0
    rw [map_mul, hP, zero_mul]
  add_mem' {P Q} hP hQ := by
    change _root_.MvPolynomial.constantCoeff (P + Q) = 0
    rw [map_add, hP, hQ, add_zero]
  zero_mem' := by
    change _root_.MvPolynomial.constantCoeff 0 = 0
    exact map_zero _
  smul_mem' c {P} hP := by
    change _root_.MvPolynomial.constantCoeff (c • P) = 0
    rw [Algebra.smul_def, map_mul, hP, mul_zero]

/-- Underlying set characterization of `PaperLib.MvPolynomial.zeroConstSubalgebra`. -/
theorem zeroConstSubalgebra_def (𝕜 σ : Type*) [CommSemiring 𝕜] :
    (zeroConstSubalgebra 𝕜 σ : _root_.Set (_root_.MvPolynomial σ 𝕜)) =
      {P : _root_.MvPolynomial σ 𝕜 | _root_.MvPolynomial.constantCoeff P = 0} := by
  rfl

variable {𝕜 σ τ : Type*} [CommSemiring 𝕜]

/-- A multivariate polynomial belongs to `PaperLib.MvPolynomial.zeroConstSubalgebra 𝕜 σ` if and
only if its constant coefficient vanishes. -/
@[simp, grind =]
theorem mem_zeroConstSubalgebra_iff {P : _root_.MvPolynomial σ 𝕜} :
    P ∈ zeroConstSubalgebra 𝕜 σ ↔ _root_.MvPolynomial.constantCoeff P = 0 :=
  Iff.rfl

/-- Every coordinate indeterminate `MvPolynomial.X i` belongs to `zeroConstSubalgebra 𝕜 σ`. -/
theorem X_mem_zeroConstSubalgebra (i : σ) :
    (_root_.MvPolynomial.X i : _root_.MvPolynomial σ 𝕜) ∈ zeroConstSubalgebra 𝕜 σ :=
  _root_.MvPolynomial.constantCoeff_X (R := 𝕜) i

/-- Every monomial with nonzero multi-index exponent belongs to `zeroConstSubalgebra 𝕜 σ`. -/
theorem monomial_mem_zeroConstSubalgebra {m : σ →₀ ℕ} (hm : m ≠ 0) (c : 𝕜) :
    _root_.MvPolynomial.monomial m c ∈ zeroConstSubalgebra 𝕜 σ := by
  classical
  rw [mem_zeroConstSubalgebra_iff, _root_.MvPolynomial.constantCoeff_eq,
    _root_.MvPolynomial.coeff_monomial]
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hm

/-- Variable renaming maps `zeroConstSubalgebra 𝕜 τ` into `zeroConstSubalgebra 𝕜 σ`. -/
theorem rename_mem_zeroConstSubalgebra (f : τ → σ) {P : _root_.MvPolynomial τ 𝕜}
    (hP : P ∈ zeroConstSubalgebra 𝕜 τ) :
    _root_.MvPolynomial.rename f P ∈ zeroConstSubalgebra 𝕜 σ := by
  rw [mem_zeroConstSubalgebra_iff] at hP ⊢
  rw [_root_.MvPolynomial.constantCoeff_rename, hP]

/-- Positive powers `(X i) ^ (k + 1)` lie in the non-unital subalgebra generated by the
coordinate indeterminates inside `zeroConstSubalgebra 𝕜 σ`. -/
private theorem X_pow_succ_mem_adjoin_range_X (i : σ) :
    ∀ k : ℕ,
      (⟨(_root_.MvPolynomial.X i : _root_.MvPolynomial σ 𝕜) ^ (k + 1), by
        rw [mem_zeroConstSubalgebra_iff, map_pow, _root_.MvPolynomial.constantCoeff_X,
          zero_pow (Nat.succ_ne_zero k)]⟩ : zeroConstSubalgebra 𝕜 σ) ∈
        NonUnitalAlgebra.adjoin 𝕜
          (_root_.Set.range fun j : σ ↦
            (⟨_root_.MvPolynomial.X j, X_mem_zeroConstSubalgebra j⟩ :
              zeroConstSubalgebra 𝕜 σ))
  | 0 => by
    have hmem :
        (⟨_root_.MvPolynomial.X i, X_mem_zeroConstSubalgebra i⟩ :
            zeroConstSubalgebra 𝕜 σ) ∈
          _root_.Set.range fun j : σ ↦
            (⟨_root_.MvPolynomial.X j, X_mem_zeroConstSubalgebra j⟩ :
              zeroConstSubalgebra 𝕜 σ) :=
      ⟨i, rfl⟩
    have heq :
        (⟨(_root_.MvPolynomial.X i : _root_.MvPolynomial σ 𝕜) ^ (0 + 1), by
          rw [mem_zeroConstSubalgebra_iff, map_pow, _root_.MvPolynomial.constantCoeff_X,
            zero_pow (Nat.succ_ne_zero 0)]⟩ : zeroConstSubalgebra 𝕜 σ) =
          ⟨_root_.MvPolynomial.X i, X_mem_zeroConstSubalgebra i⟩ :=
      Subtype.ext (pow_one (_root_.MvPolynomial.X i))
    rw [heq]
    exact NonUnitalAlgebra.subset_adjoin 𝕜 hmem
  | k + 1 => by
    have ih := X_pow_succ_mem_adjoin_range_X i k
    have hX :
        (⟨_root_.MvPolynomial.X i, X_mem_zeroConstSubalgebra i⟩ :
            zeroConstSubalgebra 𝕜 σ) ∈
          NonUnitalAlgebra.adjoin 𝕜
            (_root_.Set.range fun j : σ ↦
              (⟨_root_.MvPolynomial.X j, X_mem_zeroConstSubalgebra j⟩ :
                zeroConstSubalgebra 𝕜 σ)) :=
      NonUnitalAlgebra.subset_adjoin 𝕜 ⟨i, rfl⟩
    have heq :
        (⟨(_root_.MvPolynomial.X i : _root_.MvPolynomial σ 𝕜) ^ (k + 1 + 1), by
          rw [mem_zeroConstSubalgebra_iff, map_pow, _root_.MvPolynomial.constantCoeff_X,
            zero_pow (Nat.succ_ne_zero (k + 1))]⟩ : zeroConstSubalgebra 𝕜 σ) =
          ⟨(_root_.MvPolynomial.X i : _root_.MvPolynomial σ 𝕜) ^ (k + 1), by
            rw [mem_zeroConstSubalgebra_iff, map_pow, _root_.MvPolynomial.constantCoeff_X,
              zero_pow (Nat.succ_ne_zero k)]⟩ *
            ⟨_root_.MvPolynomial.X i, X_mem_zeroConstSubalgebra i⟩ :=
      Subtype.ext (pow_succ (_root_.MvPolynomial.X i) (k + 1))
    rw [heq]
    exact mul_mem ih hX

/-- Nonzero-exponent monomials lie in the non-unital subalgebra generated by the coordinate
indeterminates inside `zeroConstSubalgebra 𝕜 σ`. -/
private theorem monomial_mem_adjoin_range_X {m : σ →₀ ℕ} (hm : m ≠ 0) (c : 𝕜) :
    (⟨_root_.MvPolynomial.monomial m c, monomial_mem_zeroConstSubalgebra hm c⟩ :
        zeroConstSubalgebra 𝕜 σ) ∈
      NonUnitalAlgebra.adjoin 𝕜
        (_root_.Set.range fun j : σ ↦
          (⟨_root_.MvPolynomial.X j, X_mem_zeroConstSubalgebra j⟩ :
            zeroConstSubalgebra 𝕜 σ)) := by
  classical
  induction m using Finsupp.induction generalizing c with
  | zero => exact absurd rfl hm
  | single_add i n m' hi hn ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hXk := X_pow_succ_mem_adjoin_range_X (𝕜 := 𝕜) i k
    by_cases hm' : m' = 0
    · subst hm'
      have heq :
          (⟨_root_.MvPolynomial.monomial (Finsupp.single i (k + 1) + 0) c,
            monomial_mem_zeroConstSubalgebra hm c⟩ : zeroConstSubalgebra 𝕜 σ) =
            c • ⟨(_root_.MvPolynomial.X i : _root_.MvPolynomial σ 𝕜) ^ (k + 1), by
              rw [mem_zeroConstSubalgebra_iff, map_pow, _root_.MvPolynomial.constantCoeff_X,
                zero_pow (Nat.succ_ne_zero k)]⟩ := by
        ext1
        simp [_root_.MvPolynomial.X_pow_eq_monomial, Algebra.smul_def,
          _root_.MvPolynomial.C_mul_monomial]
      rw [heq]
      exact SMulMemClass.smul_mem c hXk
    · have ihm' := ih hm' 1
      have heq :
          (⟨_root_.MvPolynomial.monomial (Finsupp.single i (k + 1) + m') c,
            monomial_mem_zeroConstSubalgebra hm c⟩ : zeroConstSubalgebra 𝕜 σ) =
            c • (⟨(_root_.MvPolynomial.X i : _root_.MvPolynomial σ 𝕜) ^ (k + 1), by
              rw [mem_zeroConstSubalgebra_iff, map_pow, _root_.MvPolynomial.constantCoeff_X,
                zero_pow (Nat.succ_ne_zero k)]⟩ *
                ⟨_root_.MvPolynomial.monomial m' 1,
                  monomial_mem_zeroConstSubalgebra hm' 1⟩) := by
        ext1
        simp [_root_.MvPolynomial.X_pow_eq_monomial, Algebra.smul_def,
          _root_.MvPolynomial.C_mul_monomial]
      rw [heq]
      exact SMulMemClass.smul_mem c (mul_mem hXk ihm')

/-- The augmentation non-unital subalgebra `zeroConstSubalgebra 𝕜 σ` is generated as a non-unital
`𝕜`-algebra by the coordinate indeterminates `{X i | i : σ}`. -/
theorem adjoin_range_X_zeroConstSubalgebra :
    NonUnitalAlgebra.adjoin 𝕜
      (_root_.Set.range fun i : σ ↦
        (⟨_root_.MvPolynomial.X i, X_mem_zeroConstSubalgebra i⟩ :
          zeroConstSubalgebra 𝕜 σ)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro P _
  have hP0 : P.1.coeff 0 = 0 := by
    rw [← _root_.MvPolynomial.constantCoeff_eq]
    exact P.2
  have hdecomp :
      P = ∑ m ∈ P.1.support.attach,
        (⟨_root_.MvPolynomial.monomial m.1 (P.1.coeff m.1),
          monomial_mem_zeroConstSubalgebra
            (fun hm0 ↦ _root_.MvPolynomial.mem_support_iff.mp m.2 (by rw [hm0]; exact hP0))
            (P.1.coeff m.1)⟩ : zeroConstSubalgebra 𝕜 σ) := by
    ext1
    change P.1 = (zeroConstSubalgebra 𝕜 σ).subtype _
    rw [map_sum]
    conv_lhs => rw [_root_.MvPolynomial.as_sum P.1]
    rw [← Finset.sum_attach P.1.support]
    rfl
  rw [hdecomp]
  exact sum_mem fun m _ ↦
    monomial_mem_adjoin_range_X
      (fun hm0 ↦ _root_.MvPolynomial.mem_support_iff.mp m.2 (by rw [hm0]; exact hP0))
      (P.1.coeff m.1)

end ZeroConstSemiring

section EvalZeroConst

variable {𝕜 σ τ A R : Type*} [CommRing 𝕜] [NonUnitalCommRing A] [Module 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

/-- Evaluating a polynomial in `Unitization 𝕜 A` at elements of `A` yields first component equal
to the constant coefficient of the polynomial. -/
private theorem fst_aeval_inr (v : σ → A) (P : _root_.MvPolynomial σ 𝕜) :
    (_root_.MvPolynomial.aeval (fun i : σ ↦ (v i : Unitization 𝕜 A)) P).fst =
      _root_.MvPolynomial.constantCoeff P := by
  have hcomp :
      (Unitization.fstHom (R := 𝕜) (A := A)).comp
        (_root_.MvPolynomial.aeval (fun i : σ ↦ (v i : Unitization 𝕜 A))) =
      _root_.MvPolynomial.aeval (0 : σ → 𝕜) := by
    ext i
    simp
  have h1 := AlgHom.congr_fun hcomp P
  simpa [_root_.MvPolynomial.aeval_zero] using h1

/-- When a polynomial has zero constant term, its evaluation in `Unitization 𝕜 A` at elements of
`A` equals the image under `Unitization.inr` of its second component. -/
private theorem inr_snd_aeval_eq {v : σ → A} {P : _root_.MvPolynomial σ 𝕜}
    (hP : _root_.MvPolynomial.constantCoeff P = 0) :
    (((_root_.MvPolynomial.aeval (fun i : σ ↦ (v i : Unitization 𝕜 A)) P).snd : A) :
        Unitization 𝕜 A) =
      _root_.MvPolynomial.aeval (fun i : σ ↦ (v i : Unitization 𝕜 A)) P := by
  set z := _root_.MvPolynomial.aeval (fun i : σ ↦ (v i : Unitization 𝕜 A)) P
  have hz : z.fst = 0 := (fst_aeval_inr v P).trans hP
  ext <;> simp [hz]

/-- Universal non-unital `𝕜`-algebra evaluation of zero-constant-term multivariate polynomials at
any family `v : σ → A` in a commutative non-unital `𝕜`-algebra `A`. -/
noncomputable def evalZeroConst (v : σ → A) :
    zeroConstSubalgebra 𝕜 σ →ₙₐ[𝕜] A where
  toFun P := (_root_.MvPolynomial.aeval (fun i : σ ↦ (v i : Unitization 𝕜 A)) P.1).snd
  map_smul' c P := by
    apply Unitization.inr_injective (R := 𝕜)
    rw [MonoidHom.id_apply, Unitization.inr_smul, inr_snd_aeval_eq (c • P).2,
      inr_snd_aeval_eq P.2]
    exact map_smul _ c P.1
  map_zero' := by simp
  map_add' P Q := by
    apply Unitization.inr_injective (R := 𝕜)
    rw [Unitization.inr_add, inr_snd_aeval_eq (P + Q).2, inr_snd_aeval_eq P.2,
      inr_snd_aeval_eq Q.2]
    exact map_add _ P.1 Q.1
  map_mul' P Q := by
    apply Unitization.inr_injective (R := 𝕜)
    rw [Unitization.inr_mul, inr_snd_aeval_eq (P * Q).2, inr_snd_aeval_eq P.2,
      inr_snd_aeval_eq Q.2]
    exact map_mul _ P.1 Q.1

/-- Explicit `Unitization.snd` formula for `PaperLib.MvPolynomial.evalZeroConst`. -/
theorem evalZeroConst_def (v : σ → A) (P : zeroConstSubalgebra 𝕜 σ) :
    evalZeroConst v P =
      (_root_.MvPolynomial.aeval (fun i : σ ↦ (v i : Unitization 𝕜 A)) P.1).snd := by
  rfl

/-- Embedding `evalZeroConst v P` into `Unitization 𝕜 A` agrees with `MvPolynomial.aeval` at the
embedded generators `(v i : Unitization 𝕜 A)`. -/
@[simp]
theorem inr_evalZeroConst (v : σ → A) (P : zeroConstSubalgebra 𝕜 σ) :
    (evalZeroConst v P : Unitization 𝕜 A) =
      _root_.MvPolynomial.aeval (fun i : σ ↦ (v i : Unitization 𝕜 A)) P.1 :=
  inr_snd_aeval_eq P.2

/-- Evaluating the coordinate generator `X i` via `evalZeroConst v` returns `v i`. -/
@[simp]
theorem evalZeroConst_X (v : σ → A) (i : σ) :
    evalZeroConst v ⟨_root_.MvPolynomial.X i, X_mem_zeroConstSubalgebra (𝕜 := 𝕜) i⟩ = v i := by
  simp [evalZeroConst_def]

/-- Evaluating a nonzero-exponent monomial `monomial m c` via `evalZeroConst v` returns the
`A`-component of `c • ∏ i ∈ m.support, (v i : Unitization 𝕜 A) ^ (m i)`. -/
theorem evalZeroConst_monomial (v : σ → A) {m : σ →₀ ℕ} (hm : m ≠ 0) (c : 𝕜) :
    evalZeroConst v
        ⟨_root_.MvPolynomial.monomial m c, monomial_mem_zeroConstSubalgebra hm c⟩ =
      (c • ∏ i ∈ m.support, (v i : Unitization 𝕜 A) ^ m i).snd := by
  rw [evalZeroConst_def, _root_.MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod]

/-- Any non-unital `𝕜`-algebra homomorphism `φ : A →ₙₐ[𝕜] R` into a unital commutative
`𝕜`-algebra `R` intertwines `evalZeroConst v` with `MvPolynomial.aeval (fun i ↦ φ (v i))`. -/
theorem map_evalZeroConst [CommRing R] [Algebra 𝕜 R] (φ : A →ₙₐ[𝕜] R) (v : σ → A)
    (P : zeroConstSubalgebra 𝕜 σ) :
    φ (evalZeroConst v P) = _root_.MvPolynomial.aeval (fun i ↦ φ (v i)) P.1 := by
  let Φ : Unitization 𝕜 A →ₐ[𝕜] R :=
    { toFun := fun z ↦ algebraMap 𝕜 R z.fst + φ z.snd
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [Unitization.fst_mul, Unitization.snd_mul, map_mul, map_add, map_smul]
        simp only [Algebra.smul_def]
        ring
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [Unitization.fst_add, Unitization.snd_add, map_add]
        abel
      commutes' := fun r ↦ by
        change algebraMap 𝕜 R (Unitization.inl r : Unitization 𝕜 A).fst +
          φ (Unitization.inl r : Unitization 𝕜 A).snd = algebraMap 𝕜 R r
        simp }
  have hΦ_inr : ∀ a : A, Φ (a : Unitization 𝕜 A) = φ a := fun a ↦ by
    simp [Φ]
  calc
    φ (evalZeroConst v P) = Φ (evalZeroConst v P : Unitization 𝕜 A) := (hΦ_inr _).symm
    _ = (Φ.comp (_root_.MvPolynomial.aeval (fun i : σ ↦ (v i : Unitization 𝕜 A)))) P.1 := by
      rw [inr_evalZeroConst, AlgHom.comp_apply]
    _ = _root_.MvPolynomial.aeval (fun i ↦ φ (v i)) P.1 := by
      congr 1
      ext i
      simp [hΦ_inr]

/-- Compatibility of `evalZeroConst` with variable renaming `MvPolynomial.rename f`. -/
theorem evalZeroConst_rename (v : σ → A) (f : τ → σ) (P : zeroConstSubalgebra 𝕜 τ) :
    evalZeroConst v ⟨_root_.MvPolynomial.rename f P.1, rename_mem_zeroConstSubalgebra f P.2⟩ =
      evalZeroConst (v ∘ f) P := by
  apply Unitization.inr_injective (R := 𝕜)
  rw [inr_evalZeroConst, inr_evalZeroConst, _root_.MvPolynomial.aeval_rename]
  rfl

/-- Uniqueness in the universal property of `zeroConstSubalgebra 𝕜 σ`: any non-unital `𝕜`-algebra
homomorphism `ψ : zeroConstSubalgebra 𝕜 σ →ₙₐ[𝕜] A` sending each `X i` to `v i` coincides with
`evalZeroConst v`. -/
theorem evalZeroConst_unique {v : σ → A} {ψ : zeroConstSubalgebra 𝕜 σ →ₙₐ[𝕜] A}
    (hψ : ∀ i : σ, ψ ⟨_root_.MvPolynomial.X i, X_mem_zeroConstSubalgebra (𝕜 := 𝕜) i⟩ = v i) :
    ψ = evalZeroConst v := by
  ext P
  have htop :
      P ∈ NonUnitalAlgebra.adjoin 𝕜
        (_root_.Set.range fun i : σ ↦
          (⟨_root_.MvPolynomial.X i, X_mem_zeroConstSubalgebra (𝕜 := 𝕜) i⟩ :
            zeroConstSubalgebra 𝕜 σ)) := by
    rw [adjoin_range_X_zeroConstSubalgebra]
    trivial
  induction htop using NonUnitalAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [hψ i, evalZeroConst_X]
  | add x y _ _ hx hy =>
    rw [map_add, map_add, hx, hy]
  | zero =>
    rw [map_zero, map_zero]
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, hx, hy]
  | smul r x _ hx =>
    rw [map_smul ψ r x, map_smul (evalZeroConst v) r x, hx]

/-- The range of `evalZeroConst v` is the non-unital `𝕜`-subalgebra of `A` generated by
`Set.range v`. -/
theorem range_evalZeroConst (v : σ → A) :
    NonUnitalAlgHom.range (evalZeroConst v) = NonUnitalAlgebra.adjoin 𝕜 (_root_.Set.range v) := by
  apply le_antisymm
  · rintro _ ⟨P, rfl⟩
    have htop :
        P ∈ NonUnitalAlgebra.adjoin 𝕜
          (_root_.Set.range fun i : σ ↦
            (⟨_root_.MvPolynomial.X i, X_mem_zeroConstSubalgebra (𝕜 := 𝕜) i⟩ :
              zeroConstSubalgebra 𝕜 σ)) := by
      rw [adjoin_range_X_zeroConstSubalgebra]
      trivial
    induction htop using NonUnitalAlgebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      change evalZeroConst (𝕜 := 𝕜) v
        ⟨_root_.MvPolynomial.X i, X_mem_zeroConstSubalgebra (𝕜 := 𝕜) i⟩ ∈ _
      rw [evalZeroConst_X]
      exact NonUnitalAlgebra.subset_adjoin 𝕜 ⟨i, rfl⟩
    | add x y _ _ hx hy =>
      change evalZeroConst (𝕜 := 𝕜) v (x + y) ∈ _
      rw [map_add]
      exact add_mem hx hy
    | zero =>
      change evalZeroConst (𝕜 := 𝕜) v 0 ∈ _
      rw [map_zero]
      exact zero_mem _
    | mul x y _ _ hx hy =>
      change evalZeroConst (𝕜 := 𝕜) v (x * y) ∈ _
      rw [map_mul]
      exact mul_mem hx hy
    | smul r x _ hx =>
      change evalZeroConst (𝕜 := 𝕜) v (r • x) ∈ _
      rw [map_smul (evalZeroConst (𝕜 := 𝕜) v) r x]
      exact SMulMemClass.smul_mem r hx
  · rw [NonUnitalAlgebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨_root_.MvPolynomial.X i, X_mem_zeroConstSubalgebra (𝕜 := 𝕜) i⟩,
      evalZeroConst_X (𝕜 := 𝕜) v i⟩

end EvalZeroConst

section GeneratingCardinality

/-- Degree-one homogeneous projection from `zeroConstSubalgebra 𝕜 σ` to `σ →₀ 𝕜`. -/
private noncomputable def linPart (𝕜 σ : Type*) [CommSemiring 𝕜] :
    zeroConstSubalgebra 𝕜 σ →ₗ[𝕜] (σ →₀ 𝕜) where
  toFun P :=
    Finsupp.onFinset P.1.vars (fun i ↦ P.1.coeff (Finsupp.single i 1)) fun i hne ↦
      (_root_.MvPolynomial.mem_vars_iff_mem_support i).mpr
        ⟨Finsupp.single i 1, _root_.MvPolynomial.mem_support_iff.mpr hne, by simp⟩
  map_add' P Q := by
    ext i
    simp
  map_smul' c P := by
    ext i
    simp

private theorem linPart_X {𝕜 σ : Type*} [CommSemiring 𝕜] (i : σ) :
    linPart 𝕜 σ ⟨_root_.MvPolynomial.X i, X_mem_zeroConstSubalgebra (𝕜 := 𝕜) i⟩ =
      Finsupp.single i 1 := by
  classical
  ext j
  change (_root_.MvPolynomial.X i : _root_.MvPolynomial σ 𝕜).coeff (Finsupp.single j 1) =
    Finsupp.single i (1 : 𝕜) j
  rw [_root_.MvPolynomial.coeff_X, Finsupp.single_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hsing : Finsupp.single i 1 ≠ Finsupp.single j (1 : ℕ) := fun h ↦
      hij ((Finsupp.single_left_inj Nat.one_ne_zero).mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsing,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij]

private theorem linPart_mul_eq_zero {𝕜 σ : Type*} [CommSemiring 𝕜]
    (P Q : zeroConstSubalgebra 𝕜 σ) :
    linPart 𝕜 σ (P * Q) = 0 := by
  classical
  ext i
  change (P.1 * Q.1).coeff (Finsupp.single i 1) = 0
  rw [_root_.MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  rw [Finset.mem_antidiagonal] at hab
  by_cases ha : a = 0
  · subst ha
    have hP0 : P.1.coeff 0 = 0 := by
      rw [← _root_.MvPolynomial.constantCoeff_eq]
      exact P.2
    rw [hP0, zero_mul]
  · by_cases hb : b = 0
    · subst hb
      have hQ0 : Q.1.coeff 0 = 0 := by
        rw [← _root_.MvPolynomial.constantCoeff_eq]
        exact Q.2
      rw [hQ0, mul_zero]
    · exfalso
      obtain ⟨ia, hia⟩ := Finsupp.support_nonempty_iff.mpr ha
      obtain ⟨ib, hib⟩ := Finsupp.support_nonempty_iff.mpr hb
      have hia_pos : 1 ≤ a ia := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hia)
      have hib_pos : 1 ≤ b ib := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hib)
      have hsum_ge : 2 ≤ (a + b).sum (fun _ n ↦ n) := by
        have h1 : 1 ≤ a.sum (fun _ n ↦ n) :=
          le_trans hia_pos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hia)
        have h2 : 1 ≤ b.sum (fun _ n ↦ n) :=
          le_trans hib_pos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hib)
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        omega
      rw [hab, Finsupp.sum_single_index rfl] at hsum_ge
      omega

/-- Injectivity of `evalZeroConst v` implies `𝕜`-linear independence of `v`. -/
protected theorem linearIndependent_of_injective_evalZeroConst {𝕜 σ A : Type*} [CommRing 𝕜]
    [NonUnitalCommRing A] [Module 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] {v : σ → A}
    (hinj : Function.Injective (evalZeroConst (𝕜 := 𝕜) v)) :
    LinearIndependent 𝕜 v := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  let P : zeroConstSubalgebra 𝕜 σ :=
    ∑ i ∈ l.support,
      l i • (⟨_root_.MvPolynomial.X i, X_mem_zeroConstSubalgebra (𝕜 := 𝕜) i⟩ :
        zeroConstSubalgebra 𝕜 σ)
  have heval : evalZeroConst v P = 0 := by
    rw [map_sum]
    have hsum :
        (∑ i ∈ l.support,
            evalZeroConst v
              (l i • (⟨_root_.MvPolynomial.X i, X_mem_zeroConstSubalgebra (𝕜 := 𝕜) i⟩ :
                zeroConstSubalgebra 𝕜 σ))) =
          ∑ i ∈ l.support, l i • v i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, evalZeroConst_X]
    rw [hsum]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hl
  have hP0 : P = 0 := hinj (heval.trans (map_zero _).symm)
  have hlin : linPart 𝕜 σ P = l := by
    simp only [P, map_sum, map_smul, linPart_X]
    conv_rhs => rw [← Finsupp.sum_single l]
    simp [Finsupp.sum, Finsupp.smul_single]
  rw [← hlin, hP0, map_zero]

/-- Over a field `𝕜`, every generating subset `G` of `zeroConstSubalgebra 𝕜 σ` has cardinality at
least `Cardinal.lift #σ`. -/
theorem cardinal_lift_le_of_adjoin_zeroConstSubalgebra_eq_top {𝕜 : Type u} {σ : Type v}
    [Field 𝕜] {G : _root_.Set (zeroConstSubalgebra 𝕜 σ)}
    (hG : NonUnitalAlgebra.adjoin 𝕜 G = ⊤) :
    _root_.Cardinal.lift.{u} #σ ≤ #G := by
  classical
  have hspan : ∀ x ∈ NonUnitalAlgebra.adjoin 𝕜 G,
      linPart 𝕜 σ x ∈ Submodule.span 𝕜 (linPart 𝕜 σ '' G) := by
    intro x hx
    induction hx using NonUnitalAlgebra.adjoin_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | add y z _ _ hy hz =>
      rw [map_add]
      exact add_mem hy hz
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | mul y z _ _ _ _ =>
      rw [linPart_mul_eq_zero]
      exact zero_mem _
    | smul r y _ hy =>
      rw [map_smul]
      exact Submodule.smul_mem _ r hy
  have htop : Submodule.span 𝕜 (linPart 𝕜 σ '' G) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f = ∑ i ∈ f.support, f i • Finsupp.single i (1 : 𝕜) := by
      conv_lhs => rw [← Finsupp.sum_single f]
      simp [Finsupp.sum, Finsupp.smul_single]
    rw [hf]
    refine sum_mem fun i _ ↦ Submodule.smul_mem _ (f i) ?_
    rw [← linPart_X (𝕜 := 𝕜) i]
    exact hspan _ (by rw [hG]; trivial)
  have hrank : _root_.Cardinal.lift.{u} #σ = Module.rank 𝕜 (σ →₀ 𝕜) := by
    rw [rank_finsupp_self]
  calc
    _root_.Cardinal.lift.{u} #σ = Module.rank 𝕜 (σ →₀ 𝕜) := hrank
    _ = Module.rank 𝕜 (⊤ : Submodule 𝕜 (σ →₀ 𝕜)) := (rank_top 𝕜 (σ →₀ 𝕜)).symm
    _ = Module.rank 𝕜 (Submodule.span 𝕜 (linPart 𝕜 σ '' G)) := by rw [htop]
    _ ≤ #(linPart 𝕜 σ '' G) := rank_span_le _
    _ ≤ #G := _root_.Cardinal.mk_image_le

/-- Over a field `𝕜` in the same universe as `σ`, every generating subset `G` of
`zeroConstSubalgebra 𝕜 σ` satisfies `#σ ≤ #G`. -/
theorem cardinal_le_of_adjoin_zeroConstSubalgebra_eq_top {𝕜 σ : Type u} [Field 𝕜]
    {G : _root_.Set (zeroConstSubalgebra 𝕜 σ)} (hG : NonUnitalAlgebra.adjoin 𝕜 G = ⊤) :
    #σ ≤ #G := by
  simpa using cardinal_lift_le_of_adjoin_zeroConstSubalgebra_eq_top hG

end GeneratingCardinality

end MvPolynomial

/-! ### $\kappa$-algebrability and strong $\kappa$-algebrability -/

namespace Set

section Algebrable

/-- A subset `Y` of a non-unital `𝕜`-algebra `A` is `κ`-algebrable if `Y ∪ {0}` contains a
non-unital `𝕜`-subalgebra `B` for which `κ` is the minimum cardinality of a generating set of `B`
as a non-unital `𝕜`-algebra. -/
def IsAlgebrable (𝕜 : Type*) [CommSemiring 𝕜] {A : Type*} [NonUnitalNonAssocSemiring A]
    [Module 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] (Y : _root_.Set A)
    (κ : _root_.Cardinal) : Prop :=
  ∃ B : NonUnitalSubalgebra 𝕜 A,
    (∃ S : _root_.Set A, #S = κ ∧ NonUnitalAlgebra.adjoin 𝕜 S = B) ∧
    (∀ S : _root_.Set A, NonUnitalAlgebra.adjoin 𝕜 S = B → κ ≤ #S) ∧
    (B : _root_.Set A) ⊆ Y ∪ {0}

variable {𝕜 A : Type*} [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A] [Module 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

private theorem mem_bot_nonUnitalSubalgebra {x : A} (hx : x ∈ (⊥ : NonUnitalSubalgebra 𝕜 A)) :
    x = 0 := by
  rw [← NonUnitalAlgebra.adjoin_empty 𝕜] at hx
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem _ hy => exact False.elim hy
  | add _ _ _ _ hx hy => rw [hx, hy, add_zero]
  | zero => rfl
  | mul _ _ _ _ hx _ => rw [hx, zero_mul]
  | smul r _ _ hx => rw [hx, smul_zero]

/-- Unapplied definitional equality for `PaperLib.Set.IsAlgebrable`. -/
theorem isAlgebrable_def :
    IsAlgebrable 𝕜 (A := A) = fun Y κ ↦
      ∃ B : NonUnitalSubalgebra 𝕜 A,
        (∃ S : _root_.Set A, #S = κ ∧ NonUnitalAlgebra.adjoin 𝕜 S = B) ∧
        (∀ S : _root_.Set A, NonUnitalAlgebra.adjoin 𝕜 S = B → κ ≤ #S) ∧
        (B : _root_.Set A) ⊆ Y ∪ {0} := by
  rfl

/-- Characterization of `PaperLib.Set.IsAlgebrable`. -/
theorem isAlgebrable_iff {Y : _root_.Set A} {κ : _root_.Cardinal} :
    IsAlgebrable 𝕜 Y κ ↔
      ∃ B : NonUnitalSubalgebra 𝕜 A,
        (∃ S : _root_.Set A, #S = κ ∧ NonUnitalAlgebra.adjoin 𝕜 S = B) ∧
        (∀ S : _root_.Set A, NonUnitalAlgebra.adjoin 𝕜 S = B → κ ≤ #S) ∧
        (B : _root_.Set A) ⊆ Y ∪ {0} :=
  Iff.rfl

/-- Monotonicity of `κ`-algebrability under set inclusion. -/
theorem IsAlgebrable.mono {Y Z : _root_.Set A} {κ : _root_.Cardinal} (hY : IsAlgebrable 𝕜 Y κ)
    (hYZ : Y ⊆ Z) :
    IsAlgebrable 𝕜 Z κ := by
  obtain ⟨B, hgen, hmin, hsub⟩ := hY
  exact ⟨B, hgen, hmin, hsub.trans (_root_.Set.union_subset_union_left _ hYZ)⟩

/-- Every subset of a non-unital `𝕜`-algebra is `0`-algebrable (witnessed by `⊥`). -/
@[simp]
theorem isAlgebrable_zero (Y : _root_.Set A) : IsAlgebrable 𝕜 Y 0 := by
  refine ⟨⊥, ⟨∅, by simp, NonUnitalAlgebra.adjoin_empty 𝕜 A⟩, fun _ _ ↦ zero_le, ?_⟩
  intro x hx
  exact Or.inr (mem_bot_nonUnitalSubalgebra hx)

/-- A subset `Y` is `1`-algebrable if and only if there exists a nonzero `a ∈ Y` whose generated
singleton non-unital `𝕜`-subalgebra lies inside `Y ∪ {0}`. -/
theorem isAlgebrable_one_iff {Y : _root_.Set A} :
    IsAlgebrable 𝕜 Y 1 ↔
      ∃ a ∈ Y, a ≠ 0 ∧
        (NonUnitalAlgebra.adjoin 𝕜 ({a} : _root_.Set A) : _root_.Set A) ⊆ Y ∪ {0} := by
  constructor
  · rintro ⟨B, ⟨S, hS_card, rfl⟩, hmin, hsub⟩
    obtain ⟨huniq, ⟨⟨a, haS⟩⟩⟩ := _root_.Cardinal.eq_one_iff_unique.mp hS_card
    have hS_eq : S = {a} := by
      ext x
      exact ⟨fun hx ↦ Subtype.ext_iff.mp (huniq.elim ⟨x, hx⟩ ⟨a, haS⟩),
        fun hx ↦ hx.symm ▸ haS⟩
    subst hS_eq
    have ha0 : a ≠ 0 := by
      rintro rfl
      have hbot : NonUnitalAlgebra.adjoin 𝕜 ({(0 : A)} : _root_.Set A) = ⊥ := by
        rw [eq_bot_iff, NonUnitalAlgebra.adjoin_le_iff, _root_.Set.singleton_subset_iff]
        exact zero_mem _
      have hle := hmin ∅ ((NonUnitalAlgebra.adjoin_empty 𝕜 A).trans hbot.symm)
      simp at hle
    have ha_mem : a ∈ Y ∪ {0} := hsub (NonUnitalAlgebra.self_mem_adjoin_singleton 𝕜 a)
    rcases ha_mem with haY | ha_eq
    · exact ⟨a, haY, ha0, hsub⟩
    · exact absurd (_root_.Set.mem_singleton_iff.mp ha_eq) ha0
  · rintro ⟨a, _, ha0, hsub⟩
    refine ⟨NonUnitalAlgebra.adjoin 𝕜 ({a} : _root_.Set A),
      ⟨{a}, _root_.Cardinal.mk_singleton a, rfl⟩, fun S hS ↦ ?_, hsub⟩
    rw [_root_.Cardinal.one_le_iff_ne_zero, _root_.Cardinal.mk_ne_zero_iff,
      _root_.Set.nonempty_coe_sort, _root_.Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [NonUnitalAlgebra.adjoin_empty] at hS
    have ha_bot : a ∈ (⊥ : NonUnitalSubalgebra 𝕜 A) :=
      hS ▸ NonUnitalAlgebra.self_mem_adjoin_singleton 𝕜 a
    exact ha0 (mem_bot_nonUnitalSubalgebra ha_bot)

end Algebrable

section StronglyAlgebrable

/-- A subset `Y` of a commutative non-unital `𝕜`-algebra `A` is strongly `κ`-algebrable if there
exists a subset `S ⊆ A` of cardinality `κ` that is algebraically independent in the sense that
`PaperLib.MvPolynomial.evalZeroConst ((↑) : S → A)` is injective and whose generated non-unital
`𝕜`-subalgebra lies inside `Y ∪ {0}`. -/
def IsNonUnitalStronglyAlgebrable (𝕜 : Type*) [CommRing 𝕜] {A : Type*} [NonUnitalCommRing A]
    [Module 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] (Y : _root_.Set A) (κ : _root_.Cardinal) : Prop :=
  ∃ S : _root_.Set A, #S = κ ∧
    Function.Injective (PaperLib.MvPolynomial.evalZeroConst (𝕜 := 𝕜) ((↑) : S → A)) ∧
    (NonUnitalAlgebra.adjoin 𝕜 S : _root_.Set A) ⊆ Y ∪ {0}

/-- Unapplied definitional equality for `PaperLib.Set.IsNonUnitalStronglyAlgebrable`. -/
theorem isNonUnitalStronglyAlgebrable_def (𝕜 : Type*) [CommRing 𝕜] {A : Type*}
    [NonUnitalCommRing A] [Module 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    IsNonUnitalStronglyAlgebrable 𝕜 (A := A) = fun Y κ ↦
      ∃ S : _root_.Set A, #S = κ ∧
        Function.Injective (PaperLib.MvPolynomial.evalZeroConst (𝕜 := 𝕜) ((↑) : S → A)) ∧
        (NonUnitalAlgebra.adjoin 𝕜 S : _root_.Set A) ⊆ Y ∪ {0} := by
  rfl

/-- Characterization of `PaperLib.Set.IsNonUnitalStronglyAlgebrable`. -/
theorem isNonUnitalStronglyAlgebrable_iff {𝕜 A : Type*} [CommRing 𝕜] [NonUnitalCommRing A]
    [Module 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] {Y : _root_.Set A} {κ : _root_.Cardinal} :
    IsNonUnitalStronglyAlgebrable 𝕜 Y κ ↔
      ∃ S : _root_.Set A, #S = κ ∧
        Function.Injective (PaperLib.MvPolynomial.evalZeroConst (𝕜 := 𝕜) ((↑) : S → A)) ∧
        (NonUnitalAlgebra.adjoin 𝕜 S : _root_.Set A) ⊆ Y ∪ {0} :=
  Iff.rfl

/-- Monotonicity of strong `κ`-algebrability under set inclusion. -/
theorem IsNonUnitalStronglyAlgebrable.mono {𝕜 A : Type*} [CommRing 𝕜] [NonUnitalCommRing A]
    [Module 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] {Y Z : _root_.Set A} {κ : _root_.Cardinal}
    (hY : IsNonUnitalStronglyAlgebrable 𝕜 Y κ) (hYZ : Y ⊆ Z) :
    IsNonUnitalStronglyAlgebrable 𝕜 Z κ := by
  obtain ⟨S, hcard, hinj, hsub⟩ := hY
  exact ⟨S, hcard, hinj, hsub.trans (_root_.Set.union_subset_union_left _ hYZ)⟩

/-- Every subset of a commutative non-unital `𝕜`-algebra is strongly `0`-algebrable. -/
@[simp]
theorem isNonUnitalStronglyAlgebrable_zero {𝕜 A : Type*} [CommRing 𝕜] [NonUnitalCommRing A]
    [Module 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] (Y : _root_.Set A) :
    IsNonUnitalStronglyAlgebrable 𝕜 Y 0 := by
  refine ⟨∅, by simp, ?_, ?_⟩
  · intro P Q _
    ext1
    have hP : P.1 = _root_.MvPolynomial.C (_root_.MvPolynomial.constantCoeff P.1) :=
      _root_.MvPolynomial.eq_C_of_isEmpty P.1
    have hQ : Q.1 = _root_.MvPolynomial.C (_root_.MvPolynomial.constantCoeff Q.1) :=
      _root_.MvPolynomial.eq_C_of_isEmpty Q.1
    rw [hP, hQ, P.2, Q.2]
  · rw [NonUnitalAlgebra.adjoin_empty]
    intro x hx
    exact Or.inr (mem_bot_nonUnitalSubalgebra hx)

/-- Construct a `NonUnitalAlgEquiv` from an injective `evalZeroConst v` onto any non-unital
subalgebra `B` equal to its range. -/
private noncomputable def evalZeroConstEquiv {𝕜 σ A : Type*} [CommRing 𝕜] [NonUnitalCommRing A]
    [Module 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] {v : σ → A}
    (hinj : Function.Injective (PaperLib.MvPolynomial.evalZeroConst (𝕜 := 𝕜) v))
    (B : NonUnitalSubalgebra 𝕜 A)
    (hB : NonUnitalAlgHom.range (PaperLib.MvPolynomial.evalZeroConst (𝕜 := 𝕜) v) = B) :
    PaperLib.MvPolynomial.zeroConstSubalgebra 𝕜 σ ≃ₙₐ[𝕜] B := by
  let f : PaperLib.MvPolynomial.zeroConstSubalgebra 𝕜 σ → B :=
    fun P ↦ ⟨PaperLib.MvPolynomial.evalZeroConst v P, hB ▸ ⟨P, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun P Q hPQ ↦ hinj (congrArg Subtype.val hPQ), fun y ↦ ?_⟩
    have hy : y.1 ∈ NonUnitalAlgHom.range (PaperLib.MvPolynomial.evalZeroConst (𝕜 := 𝕜) v) := by
      rw [hB]
      exact y.2
    obtain ⟨P, hP⟩ := hy
    exact ⟨P, Subtype.ext hP⟩
  exact
    { Equiv.ofBijective f hbij with
      map_mul' := fun P Q ↦
        Subtype.ext (map_mul (PaperLib.MvPolynomial.evalZeroConst v) P Q)
      map_add' := fun P Q ↦
        Subtype.ext (map_add (PaperLib.MvPolynomial.evalZeroConst v) P Q)
      map_smul' := fun r P ↦
        Subtype.ext (map_smul (PaperLib.MvPolynomial.evalZeroConst v) r P) }

/-- Over a nontrivial commutative ring `𝕜`, strong `κ`-algebrability of `Y ⊆ A` is equivalent to
the existence of a non-unital `𝕜`-subalgebra `B` contained in `Y ∪ {0}` isomorphic as a non-unital
`𝕜`-algebra to `PaperLib.MvPolynomial.zeroConstSubalgebra 𝕜 σ` for an index type `σ` of cardinality
`κ`. -/
theorem isNonUnitalStronglyAlgebrable_iff_nonUnitalAlgEquiv {𝕜 : Type*} [CommRing 𝕜]
    [Nontrivial 𝕜]
    {A : Type u} [NonUnitalCommRing A] [Module 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {Y : _root_.Set A} {κ : _root_.Cardinal.{u}} :
    IsNonUnitalStronglyAlgebrable 𝕜 Y κ ↔
      ∃ (B : NonUnitalSubalgebra 𝕜 A) (σ : Type u),
        #σ = κ ∧ (B : _root_.Set A) ⊆ Y ∪ {0} ∧
        Nonempty (PaperLib.MvPolynomial.zeroConstSubalgebra 𝕜 σ ≃ₙₐ[𝕜] B) := by
  constructor
  · rintro ⟨S, hcard, hinj, hsub⟩
    refine ⟨NonUnitalAlgebra.adjoin 𝕜 S, S, hcard, hsub,
      ⟨evalZeroConstEquiv hinj (NonUnitalAlgebra.adjoin 𝕜 S) ?_⟩⟩
    rw [PaperLib.MvPolynomial.range_evalZeroConst, Subtype.range_coe]
  · rintro ⟨B, σ, hcard, hsub, ⟨e⟩⟩
    let v : σ → A :=
      fun i ↦
        (e ⟨_root_.MvPolynomial.X i,
          PaperLib.MvPolynomial.X_mem_zeroConstSubalgebra (𝕜 := 𝕜) i⟩ : A)
    have hv_inj : Function.Injective v := by
      intro i j hij
      have heq :
          (⟨_root_.MvPolynomial.X i,
            PaperLib.MvPolynomial.X_mem_zeroConstSubalgebra (𝕜 := 𝕜) i⟩ :
              PaperLib.MvPolynomial.zeroConstSubalgebra 𝕜 σ) =
            ⟨_root_.MvPolynomial.X j,
              PaperLib.MvPolynomial.X_mem_zeroConstSubalgebra (𝕜 := 𝕜) j⟩ :=
        e.injective (Subtype.ext hij)
      exact _root_.MvPolynomial.X_injective (congrArg Subtype.val heq)
    let ψ : PaperLib.MvPolynomial.zeroConstSubalgebra 𝕜 σ →ₙₐ[𝕜] A :=
      { toFun := fun P ↦ (e P : A)
        map_smul' := fun r P ↦ congrArg Subtype.val (map_smul e r P)
        map_zero' := congrArg Subtype.val (map_zero e)
        map_add' := fun P Q ↦ congrArg Subtype.val (map_add e P Q)
        map_mul' := fun P Q ↦ congrArg Subtype.val (map_mul e P Q) }
    have hψ : ψ = PaperLib.MvPolynomial.evalZeroConst v :=
      PaperLib.MvPolynomial.evalZeroConst_unique fun i ↦ rfl
    have heval_v_inj :
        Function.Injective (PaperLib.MvPolynomial.evalZeroConst (𝕜 := 𝕜) v) := by
      rw [← hψ]
      exact Subtype.val_injective.comp e.injective
    have hadjoin_eq_B : NonUnitalAlgebra.adjoin 𝕜 (_root_.Set.range v) = B := by
      rw [← PaperLib.MvPolynomial.range_evalZeroConst, ← hψ]
      ext x
      simp only [ψ, NonUnitalAlgHom.mem_range]
      constructor
      · rintro ⟨P, hP⟩
        exact hP ▸ (e P).2
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
    let eqv : σ ≃ _root_.Set.range v := Equiv.ofInjective v hv_inj
    refine ⟨_root_.Set.range v, ?_, ?_, ?_⟩
    · rw [_root_.Cardinal.mk_congr eqv.symm, hcard]
    · intro P Q hPQ
      have h1 :
          PaperLib.MvPolynomial.evalZeroConst v
              ⟨_root_.MvPolynomial.rename eqv.symm P.1,
                PaperLib.MvPolynomial.rename_mem_zeroConstSubalgebra eqv.symm P.2⟩ =
            PaperLib.MvPolynomial.evalZeroConst v
              ⟨_root_.MvPolynomial.rename eqv.symm Q.1,
                PaperLib.MvPolynomial.rename_mem_zeroConstSubalgebra eqv.symm Q.2⟩ := by
        rw [PaperLib.MvPolynomial.evalZeroConst_rename,
          PaperLib.MvPolynomial.evalZeroConst_rename]
        have hcomp : v ∘ eqv.symm = ((↑) : _root_.Set.range v → A) := by
          ext x
          exact Equiv.apply_ofInjective_symm hv_inj x
        rw [hcomp]
        exact hPQ
      have h2 := congrArg Subtype.val (heval_v_inj h1)
      ext1
      simpa [_root_.MvPolynomial.rename_rename] using congrArg (_root_.MvPolynomial.rename eqv) h2
    · rw [hadjoin_eq_B]
      exact hsub

/-- Over a field `𝕜`, every non-unital strongly `κ`-algebrable subset of a commutative
non-unital `𝕜`-algebra is `κ`-algebrable. -/
theorem IsNonUnitalStronglyAlgebrable.isAlgebrable {𝕜 : Type u} [Field 𝕜] {A : Type v}
    [NonUnitalCommRing A] [Module 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {Y : _root_.Set A} {κ : _root_.Cardinal.{v}} (hY : IsNonUnitalStronglyAlgebrable 𝕜 Y κ) :
    IsAlgebrable 𝕜 Y κ := by
  obtain ⟨S, hcard, hinj, hsub⟩ := hY
  set B := NonUnitalAlgebra.adjoin 𝕜 S
  refine ⟨B, ⟨S, hcard, rfl⟩, fun T hT ↦ ?_, hsub⟩
  let e : PaperLib.MvPolynomial.zeroConstSubalgebra 𝕜 S ≃ₙₐ[𝕜] B :=
    evalZeroConstEquiv hinj B
      (by rw [PaperLib.MvPolynomial.range_evalZeroConst, Subtype.range_coe])
  let T' : _root_.Set B := {b : B | (b : A) ∈ T}
  let G : _root_.Set (PaperLib.MvPolynomial.zeroConstSubalgebra 𝕜 S) := e.symm '' T'
  have hG_top : NonUnitalAlgebra.adjoin 𝕜 G = ⊤ := by
    rw [eq_top_iff]
    intro P _
    have hPe : (e P : A) ∈ NonUnitalAlgebra.adjoin 𝕜 T := by
      rw [hT]
      exact (e P).2
    have hpull : ∀ x (hx : x ∈ NonUnitalAlgebra.adjoin 𝕜 T),
        e.symm ⟨x, hT ▸ hx⟩ ∈ NonUnitalAlgebra.adjoin 𝕜 G := by
      intro x hx
      induction hx using NonUnitalAlgebra.adjoin_induction with
      | mem y hy =>
        exact NonUnitalAlgebra.subset_adjoin 𝕜 ⟨⟨y, hT ▸ NonUnitalAlgebra.subset_adjoin 𝕜 hy⟩,
          hy, rfl⟩
      | add y z hy hz ihy ihz =>
        have hadd : (⟨y + z, hT ▸ add_mem hy hz⟩ : B) = ⟨y, hT ▸ hy⟩ + ⟨z, hT ▸ hz⟩ := rfl
        rw [hadd, map_add]
        exact add_mem ihy ihz
      | zero =>
        have hzero : (⟨0, hT ▸ zero_mem _⟩ : B) = 0 := rfl
        rw [hzero, map_zero]
        exact zero_mem _
      | mul y z hy hz ihy ihz =>
        have hmul : (⟨y * z, hT ▸ mul_mem hy hz⟩ : B) = ⟨y, hT ▸ hy⟩ * ⟨z, hT ▸ hz⟩ := rfl
        rw [hmul, map_mul]
        exact mul_mem ihy ihz
      | smul r y hy ihy =>
        have hsmul : (⟨r • y, hT ▸ SMulMemClass.smul_mem r hy⟩ : B) = r • ⟨y, hT ▸ hy⟩ := rfl
        rw [hsmul, map_smul]
        exact SMulMemClass.smul_mem r ihy
    simpa using hpull (e P : A) hPe
  have hcard_G : _root_.Cardinal.lift.{u} #S ≤ #G :=
    PaperLib.MvPolynomial.cardinal_lift_le_of_adjoin_zeroConstSubalgebra_eq_top hG_top
  have hT'_le : #T' ≤ #T := by
    refine _root_.Cardinal.mk_le_of_injective (f := fun x : T' ↦ (⟨(x.1 : A), x.2⟩ : T)) ?_
    intro x y hxy
    ext1
    ext1
    exact congrArg (Subtype.val (p := (· ∈ T))) hxy
  have hG_lift : _root_.Cardinal.lift.{v} #G ≤ _root_.Cardinal.lift.{max u v} #T' :=
    _root_.Cardinal.mk_image_le_lift
  have hS_lift : _root_.Cardinal.lift.{max u v} #S ≤ _root_.Cardinal.lift.{max u v} #T' := by
    have h1 := _root_.Cardinal.lift_le.{v}.mpr hcard_G
    rw [_root_.Cardinal.lift_lift] at h1
    exact h1.trans hG_lift
  have hST' : #S ≤ #T' := _root_.Cardinal.lift_le.mp hS_lift
  rw [← hcard]
  exact hST'.trans hT'_le

/-- Over a field `𝕜`, every non-unital strongly `κ`-algebrable subset of a commutative
non-unital `𝕜`-algebra is `κ`-lineable. -/
theorem IsNonUnitalStronglyAlgebrable.isLineable {𝕜 A : Type*} [Field 𝕜] [NonUnitalCommRing A]
    [Module 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] {Y : _root_.Set A}
    {κ : _root_.Cardinal} (hY : IsNonUnitalStronglyAlgebrable 𝕜 Y κ) :
    IsLineable 𝕜 Y κ := by
  obtain ⟨S, hcard, hinj, hsub⟩ := hY
  have hli : LinearIndependent 𝕜 ((↑) : S → A) :=
    PaperLib.MvPolynomial.linearIndependent_of_injective_evalZeroConst hinj
  rw [PaperLib.Set.isLineable_iff]
  refine ⟨Submodule.span 𝕜 S, ?_, ?_⟩
  · rw [rank_span_set hli, hcard]
  · have hle : Submodule.span 𝕜 S ≤ (NonUnitalAlgebra.adjoin 𝕜 S).toSubmodule :=
      Submodule.span_le.mpr (NonUnitalAlgebra.subset_adjoin 𝕜)
    exact fun x hx ↦ hsub (hle hx)

/-- Finite-variable multivariate polynomial criterion for non-unital strong `κ`-algebrability:
if a family `v : ι → A` indexed by `ι` of cardinality `κ` maps every nonzero `Fin q`-variate
polynomial with zero constant term (along every injection `Fin q ↪ ι`) into `Y \ {0}`, then `Y` is
strongly `κ`-algebrable. -/
theorem isNonUnitalStronglyAlgebrable_of_mvPolynomial {𝕜 : Type*} [CommRing 𝕜]
    [Nontrivial 𝕜]
    {A : Type u} [NonUnitalCommRing A] [Module 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {Y : _root_.Set A} {κ : _root_.Cardinal.{u}} {ι : Type u} (v : ι → A) (hι : #ι = κ)
    (hP : ∀ (q : ℕ) (emb : Fin q ↪ ι) (P : _root_.MvPolynomial (Fin q) 𝕜),
      P ≠ 0 → (hP0 : _root_.MvPolynomial.constantCoeff P = 0) →
        PaperLib.MvPolynomial.evalZeroConst (v ∘ emb)
          ⟨P, PaperLib.MvPolynomial.mem_zeroConstSubalgebra_iff.mpr hP0⟩ ∈ Y \ {0}) :
    IsNonUnitalStronglyAlgebrable 𝕜 Y κ := by
  classical
  have hv_inj : Function.Injective v := by
    intro i₁ i₂ hv_eq
    by_contra hne
    let emb : Fin 2 ↪ ι :=
      { toFun := ![i₁, i₂]
        inj' := fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> simp_all }
    let P : _root_.MvPolynomial (Fin 2) 𝕜 := _root_.MvPolynomial.X 0 - _root_.MvPolynomial.X 1
    have hPne : P ≠ 0 := by
      intro h0
      have hXeq :
          (_root_.MvPolynomial.X 0 : _root_.MvPolynomial (Fin 2) 𝕜) = _root_.MvPolynomial.X 1 :=
        sub_eq_zero.mp h0
      exact Fin.zero_ne_one (_root_.MvPolynomial.X_injective hXeq)
    have hP0 : _root_.MvPolynomial.constantCoeff P = 0 := by
      simp [P]
    have hmem := hP 2 emb P hPne hP0
    have heval :
        PaperLib.MvPolynomial.evalZeroConst (v ∘ emb)
            ⟨P, PaperLib.MvPolynomial.mem_zeroConstSubalgebra_iff.mpr hP0⟩ = 0 := by
      have hsplit :
          (⟨P, PaperLib.MvPolynomial.mem_zeroConstSubalgebra_iff.mpr hP0⟩ :
              PaperLib.MvPolynomial.zeroConstSubalgebra 𝕜 (Fin 2)) =
            ⟨_root_.MvPolynomial.X 0,
              PaperLib.MvPolynomial.X_mem_zeroConstSubalgebra (𝕜 := 𝕜) 0⟩ -
              ⟨_root_.MvPolynomial.X 1,
                PaperLib.MvPolynomial.X_mem_zeroConstSubalgebra (𝕜 := 𝕜) 1⟩ := by
        ext1
        rfl
      rw [hsplit, map_sub, PaperLib.MvPolynomial.evalZeroConst_X,
        PaperLib.MvPolynomial.evalZeroConst_X]
      exact sub_eq_zero.mpr hv_eq
    exact hmem.2 heval
  have hall : ∀ Q : PaperLib.MvPolynomial.zeroConstSubalgebra 𝕜 ι, Q ≠ 0 →
      PaperLib.MvPolynomial.evalZeroConst v Q ∈ Y \ {0} := by
    intro Q hQne
    let s : Finset ι := Q.1.vars
    let q : ℕ := s.card
    let eqv : Fin q ≃ s := s.equivFin.symm
    let emb : Fin q ↪ ι := eqv.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
    have hvars_sub : (Q.1.vars : _root_.Set ι) ⊆ _root_.Set.range emb := by
      intro i hi
      exact ⟨eqv.symm ⟨i, hi⟩, by simp [emb]⟩
    obtain ⟨P, hren⟩ :=
      _root_.MvPolynomial.exists_rename_eq_of_vars_subset_range Q.1 emb emb.injective hvars_sub
    have hPne : P ≠ 0 := by
      intro h0
      apply hQne
      ext1
      rw [← hren, h0, map_zero]
      rfl
    have hP0 : _root_.MvPolynomial.constantCoeff P = 0 := by
      have h1 : _root_.MvPolynomial.constantCoeff (_root_.MvPolynomial.rename emb P) =
          _root_.MvPolynomial.constantCoeff Q.1 :=
        congrArg _root_.MvPolynomial.constantCoeff hren
      rwa [_root_.MvPolynomial.constantCoeff_rename, Q.2] at h1
    let P' : PaperLib.MvPolynomial.zeroConstSubalgebra 𝕜 (Fin q) :=
      ⟨P, PaperLib.MvPolynomial.mem_zeroConstSubalgebra_iff.mpr hP0⟩
    have hren_sub :
        (⟨_root_.MvPolynomial.rename emb P'.1,
            PaperLib.MvPolynomial.rename_mem_zeroConstSubalgebra emb P'.2⟩ :
          PaperLib.MvPolynomial.zeroConstSubalgebra 𝕜 ι) = Q :=
      Subtype.ext hren
    rw [← hren_sub, PaperLib.MvPolynomial.evalZeroConst_rename]
    exact hP q emb P hPne hP0
  have heval_v_inj :
      Function.Injective (PaperLib.MvPolynomial.evalZeroConst (𝕜 := 𝕜) v) := by
    intro Q₁ Q₂ hQ
    by_contra hne
    have hsub_ne : Q₁ - Q₂ ≠ 0 := sub_ne_zero.mpr hne
    have hmem := hall (Q₁ - Q₂) hsub_ne
    rw [map_sub, sub_eq_zero.mpr hQ] at hmem
    exact hmem.2 rfl
  let eqvS : ι ≃ _root_.Set.range v := Equiv.ofInjective v hv_inj
  refine ⟨_root_.Set.range v, ?_, ?_, ?_⟩
  · rw [_root_.Cardinal.mk_congr eqvS.symm, hι]
  · intro P₁ P₂ hP12
    have h1 :
        PaperLib.MvPolynomial.evalZeroConst v
            ⟨_root_.MvPolynomial.rename eqvS.symm P₁.1,
              PaperLib.MvPolynomial.rename_mem_zeroConstSubalgebra eqvS.symm P₁.2⟩ =
          PaperLib.MvPolynomial.evalZeroConst v
            ⟨_root_.MvPolynomial.rename eqvS.symm P₂.1,
              PaperLib.MvPolynomial.rename_mem_zeroConstSubalgebra eqvS.symm P₂.2⟩ := by
      rw [PaperLib.MvPolynomial.evalZeroConst_rename,
        PaperLib.MvPolynomial.evalZeroConst_rename]
      have hcomp : v ∘ eqvS.symm = ((↑) : _root_.Set.range v → A) := by
        ext x
        exact Equiv.apply_ofInjective_symm hv_inj x
      rw [hcomp]
      exact hP12
    have h2 := congrArg Subtype.val (heval_v_inj h1)
    ext1
    simpa [_root_.MvPolynomial.rename_rename] using congrArg (_root_.MvPolynomial.rename eqvS) h2
  · rw [← PaperLib.MvPolynomial.range_evalZeroConst]
    rintro _ ⟨Q, rfl⟩
    by_cases hQ0 : Q = 0
    · subst hQ0
      rw [map_zero]
      exact Or.inr rfl
    · exact Or.inl (hall Q hQ0).1

/-- Countable-sequence (`ℕ`-indexed) specialization of
`PaperLib.Set.isNonUnitalStronglyAlgebrable_of_mvPolynomial` yielding strong `ℵ₀`-algebrability
in arbitrary universe `A : Type u`. -/
theorem isNonUnitalStronglyAlgebrable_aleph0_of_mvPolynomial {𝕜 : Type*} [CommRing 𝕜]
    [Nontrivial 𝕜]
    {A : Type u} [NonUnitalCommRing A] [Module 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {Y : _root_.Set A} (v : ℕ → A)
    (hP : ∀ (q : ℕ) (emb : Fin q ↪ ℕ) (P : _root_.MvPolynomial (Fin q) 𝕜),
      P ≠ 0 → (hP0 : _root_.MvPolynomial.constantCoeff P = 0) →
        PaperLib.MvPolynomial.evalZeroConst (v ∘ emb)
          ⟨P, PaperLib.MvPolynomial.mem_zeroConstSubalgebra_iff.mpr hP0⟩ ∈ Y \ {0}) :
    IsNonUnitalStronglyAlgebrable 𝕜 Y ℵ₀ := by
  refine isNonUnitalStronglyAlgebrable_of_mvPolynomial (ι := ULift.{u} ℕ) (v ∘ ULift.down)
    (by simp) fun q emb P hPne hP0 ↦ ?_
  let emb' : Fin q ↪ ℕ := emb.trans ⟨ULift.down, ULift.down_injective⟩
  exact hP q emb' P hPne hP0

end StronglyAlgebrable

end Set

/-! ### Pointwise Banach algebra structure on `lp` -/

namespace Memℓp

/-- Pointwise multiplication preserves `Memℓp` for every exponent `p : ℝ≥0∞` and family of
non-unital normed rings `B`. -/
theorem mul {ι : Type*} {B : ι → Type*} [∀ i, NonUnitalNormedRing (B i)] {p : ℝ≥0∞}
    {f g : ∀ i, B i} (hf : _root_.Memℓp f p) (hg : _root_.Memℓp g p) :
    _root_.Memℓp (fun i ↦ f i * g i) p := by
  rcases p.trichotomy with (rfl | rfl | hp)
  · rw [memℓp_zero_iff] at hf ⊢
    refine hf.subset fun i hi ↦ ?_
    intro hfi
    apply hi
    simp [hfi]
  · exact hf.infty_mul hg
  · have hp0 : p ≠ 0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
    let g' : _root_.lp B p := ⟨g, hg⟩
    have hbound : ∀ i, ‖f i * g i‖ ≤ ‖(‖g'‖ • fun j ↦ ‖f j‖) i‖ := fun i ↦ by
      calc
        ‖f i * g i‖ ≤ ‖f i‖ * ‖g i‖ := norm_mul_le (f i) (g i)
        _ ≤ ‖f i‖ * ‖g'‖ :=
          mul_le_mul_of_nonneg_left (_root_.lp.norm_apply_le_norm hp0 g' i) (norm_nonneg _)
        _ = ‖g'‖ * ‖f i‖ := mul_comm _ _
        _ ≤ ‖(‖g'‖ • fun j ↦ ‖f j‖) i‖ := _root_.Real.le_norm_self _
    exact (hf.norm.const_smul ‖g'‖).mono' hbound

end Memℓp

namespace lp

section Pointwise

variable {ι : Type*} {B : ι → Type*}

/-- Scoped coordinatewise multiplication on `lp B p` under `open scoped PaperLib.lp.Pointwise`. -/
@[expose, instance_reducible]
def instPointwiseMul [∀ i, NonUnitalNormedRing (B i)] {p : ℝ≥0∞} :
    Mul (_root_.lp B p) where
  mul f g := ⟨fun i ↦ f i * g i, PaperLib.Memℓp.mul f.property g.property⟩

namespace Pointwise
attribute [scoped instance] PaperLib.lp.instPointwiseMul
end Pointwise

open scoped _root_.PaperLib.lp.Pointwise

/-- Coercion to functions commutes with coordinatewise multiplication on `lp B p`. -/
@[simp]
theorem coeFn_pointwiseMul [∀ i, NonUnitalNormedRing (B i)] {p : ℝ≥0∞} (f g : _root_.lp B p) :
    ⇑(f * g) = ⇑f * ⇑g := by
  rfl

/-- Coordinatewise formula for pointwise multiplication on `lp B p`. -/
@[simp]
theorem pointwiseMul_apply [∀ i, NonUnitalNormedRing (B i)] {p : ℝ≥0∞} (f g : _root_.lp B p)
    (i : ι) :
    (f * g) i = f i * g i := by
  rfl

/-- Scoped non-unital ring instance on `lp B p` under coordinatewise multiplication. -/
@[expose, instance_reducible]
noncomputable def instPointwiseNonUnitalRing [∀ i, NonUnitalNormedRing (B i)] {p : ℝ≥0∞} :
    NonUnitalRing (_root_.lp B p) :=
  { (inferInstance : AddCommGroup (_root_.lp B p)), instPointwiseMul with
    left_distrib := fun f g h ↦ _root_.lp.ext <| left_distrib (⇑f) (⇑g) (⇑h)
    right_distrib := fun f g h ↦ _root_.lp.ext <| right_distrib (⇑f) (⇑g) (⇑h)
    zero_mul := fun f ↦ _root_.lp.ext <| zero_mul (⇑f)
    mul_zero := fun f ↦ _root_.lp.ext <| mul_zero (⇑f)
    mul_assoc := fun f g h ↦ _root_.lp.ext <| mul_assoc (⇑f) (⇑g) (⇑h) }

namespace Pointwise
attribute [scoped instance] PaperLib.lp.instPointwiseNonUnitalRing
end Pointwise

/-- Scoped non-unital normed ring instance on `lp B p` for `1 ≤ p ≤ ∞` under coordinatewise
multiplication. -/
@[expose, instance_reducible]
noncomputable def instPointwiseNonUnitalNormedRing [∀ i, NonUnitalNormedRing (B i)]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] : NonUnitalNormedRing (_root_.lp B p) :=
  { instPointwiseNonUnitalRing, _root_.lp.normedAddCommGroup with
    norm_mul_le := fun f g ↦ by
      rcases eq_or_ne p ∞ with (rfl | hp_top)
      · refine _root_.lp.norm_le_of_forall_le (by positivity) fun i ↦ ?_
        calc
          ‖(f * g) i‖ ≤ ‖f i‖ * ‖g i‖ := norm_mul_le (f i) (g i)
          _ ≤ ‖f‖ * ‖g‖ :=
            mul_le_mul (_root_.lp.norm_apply_le_norm ENNReal.top_ne_zero f i)
              (_root_.lp.norm_apply_le_norm ENNReal.top_ne_zero g i) (norm_nonneg _) (norm_nonneg _)
      · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
        have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
        refine _root_.lp.norm_le_of_forall_sum_le hpr (by positivity) fun s ↦ ?_
        calc
          ∑ i ∈ s, ‖(f * g) i‖ ^ p.toReal
            ≤ ∑ i ∈ s, (‖f i‖ * ‖g‖) ^ p.toReal := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              refine _root_.Real.rpow_le_rpow (norm_nonneg _) ?_ hpr.le
              exact (norm_mul_le (f i) (g i)).trans
                (mul_le_mul_of_nonneg_left (_root_.lp.norm_apply_le_norm hp0 g i) (norm_nonneg _))
          _ = (∑ i ∈ s, ‖f i‖ ^ p.toReal) * ‖g‖ ^ p.toReal := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              exact _root_.Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
          _ ≤ ‖f‖ ^ p.toReal * ‖g‖ ^ p.toReal :=
              mul_le_mul_of_nonneg_right (_root_.lp.sum_rpow_le_norm_rpow hpr f s) (by positivity)
          _ = (‖f‖ * ‖g‖) ^ p.toReal :=
              (_root_.Real.mul_rpow (norm_nonneg _) (norm_nonneg _)).symm }

namespace Pointwise
attribute [scoped instance] PaperLib.lp.instPointwiseNonUnitalNormedRing
end Pointwise

open scoped _root_.PaperLib.lp.Pointwise

/-- Norm submultiplicativity of coordinatewise multiplication on `lp B p` for `1 ≤ p ≤ ∞`. -/
theorem norm_pointwiseMul_le [∀ i, NonUnitalNormedRing (B i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f g : _root_.lp B p) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ :=
  norm_mul_le f g

/-- Scoped non-unital commutative ring instance on `lp B p` under coordinatewise multiplication. -/
@[expose, instance_reducible]
noncomputable def instPointwiseNonUnitalCommRing [∀ i, NonUnitalNormedCommRing (B i)]
    {p : ℝ≥0∞} : NonUnitalCommRing (_root_.lp B p) :=
  { instPointwiseNonUnitalRing with
    mul_comm := fun f g ↦ _root_.lp.ext <| mul_comm (⇑f) (⇑g) }

namespace Pointwise
attribute [scoped instance] PaperLib.lp.instPointwiseNonUnitalCommRing
end Pointwise

/-- Scoped non-unital commutative normed ring instance on `lp B p` for `1 ≤ p ≤ ∞` under
coordinatewise multiplication. -/
@[expose, instance_reducible]
noncomputable def instPointwiseNonUnitalNormedCommRing [∀ i, NonUnitalNormedCommRing (B i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] : NonUnitalNormedCommRing (_root_.lp B p) :=
  { instPointwiseNonUnitalNormedRing, instPointwiseNonUnitalCommRing with }

namespace Pointwise
attribute [scoped instance] PaperLib.lp.instPointwiseNonUnitalNormedCommRing
end Pointwise

/-- Scoped `IsScalarTower` instance for coordinatewise multiplication on `lp B p`. -/
theorem instPointwiseIsScalarTower {𝕜 : Type*} [NormedRing 𝕜] [∀ i, NonUnitalNormedRing (B i)]
    [∀ i, Module 𝕜 (B i)] [∀ i, IsBoundedSMul 𝕜 (B i)] [∀ i, IsScalarTower 𝕜 (B i) (B i)]
    {p : ℝ≥0∞} :
    IsScalarTower 𝕜 (_root_.lp B p) (_root_.lp B p) :=
  ⟨fun r f g ↦ _root_.lp.ext <| smul_assoc (N := ∀ i, B i) (α := ∀ i, B i) r (⇑f) (⇑g)⟩

/-- Scoped `SMulCommClass` instance for coordinatewise multiplication on `lp B p`. -/
theorem instPointwiseSMulCommClass {𝕜 : Type*} [NormedRing 𝕜] [∀ i, NonUnitalNormedRing (B i)]
    [∀ i, Module 𝕜 (B i)] [∀ i, IsBoundedSMul 𝕜 (B i)] [∀ i, SMulCommClass 𝕜 (B i) (B i)]
    {p : ℝ≥0∞} :
    SMulCommClass 𝕜 (_root_.lp B p) (_root_.lp B p) :=
  ⟨fun r f g ↦ _root_.lp.ext <| smul_comm (N := ∀ i, B i) (α := ∀ i, B i) r (⇑f) (⇑g)⟩

namespace Pointwise
attribute [scoped instance] PaperLib.lp.instPointwiseIsScalarTower
  PaperLib.lp.instPointwiseSMulCommClass
end Pointwise

open scoped _root_.PaperLib.lp.Pointwise

/-- Coordinate evaluation at `i : ι` on `lp (fun _ : ι ↦ 𝕜) p` as a `NonUnitalAlgHom`. -/
def evalNonUnitalAlgHom (𝕜 : Type*) {ι : Type*} [NormedField 𝕜] {p : ℝ≥0∞}
    (i : ι) : _root_.lp (fun _ : ι ↦ 𝕜) p →ₙₐ[𝕜] 𝕜 where
  toFun f := f i
  map_smul' c f := by simp [smul_eq_mul]
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Structural formula for `PaperLib.lp.evalNonUnitalAlgHom`. -/
theorem evalNonUnitalAlgHom_def (𝕜 : Type*) {ι : Type*} [NormedField 𝕜] {p : ℝ≥0∞} (i : ι) :
    evalNonUnitalAlgHom 𝕜 (p := p) i =
      { toFun := fun f ↦ f i
        map_smul' := fun c f ↦ by simp [smul_eq_mul]
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl } := by
  rfl

/-- Evaluating `PaperLib.lp.evalNonUnitalAlgHom 𝕜 i` at `f` returns `f i`. -/
@[simp, grind =]
theorem evalNonUnitalAlgHom_apply {𝕜 ι : Type*} [NormedField 𝕜] {p : ℝ≥0∞}
    (i : ι) (f : _root_.lp (fun _ : ι ↦ 𝕜) p) :
    evalNonUnitalAlgHom 𝕜 i f = f i := by
  rfl

/-- Coordinatewise evaluation of `PaperLib.MvPolynomial.evalZeroConst v P` in
`lp (fun _ : ι ↦ 𝕜) p` reduces to scalar polynomial evaluation
`_root_.MvPolynomial.aeval (fun s ↦ v s i) P.1`. -/
@[simp]
theorem evalZeroConst_apply {𝕜 σ ι : Type*} [NormedField 𝕜] {p : ℝ≥0∞}
    (v : σ → _root_.lp (fun _ : ι ↦ 𝕜) p) (P : PaperLib.MvPolynomial.zeroConstSubalgebra 𝕜 σ)
    (i : ι) :
    PaperLib.MvPolynomial.evalZeroConst v P i =
      _root_.MvPolynomial.aeval (fun s ↦ v s i) P.1 :=
  PaperLib.MvPolynomial.map_evalZeroConst (evalNonUnitalAlgHom 𝕜 i) v P

end Pointwise

end lp

/-! ### Continuum $\mathbb{Q}$-linearly independent subset of $(a, b) \subseteq \mathbb{R}$ -/

namespace Real

/-- Every nonempty open interval `(a, b) ⊆ ℝ` contains a subset of cardinality `𝔠` that is
linearly independent over `ℚ`. -/
theorem exists_linearIndependent_rat_Ioo {a b : ℝ} (hab : a < b) :
    ∃ Λ : _root_.Set ℝ, Λ ⊆ _root_.Set.Ioo a b ∧ #Λ = 𝔠 ∧
      LinearIndependent ℚ ((↑) : Λ → ℝ) := by
  classical
  let ι := Module.Basis.ofVectorSpaceIndex ℚ ℝ
  let B : Module.Basis ι ℚ ℝ := Module.Basis.ofVectorSpace ℚ ℝ
  have hι_card : #ι = 𝔠 := by
    have h1 := B.mk_eq_rank''
    rw [_root_.Real.rank_rat_real] at h1
    exact h1
  have hsub : ∃ a' b' : ℝ, a ≤ a' ∧ b' ≤ b ∧ a' < b' ∧ (0 : ℝ) ∉ _root_.Set.Ioo a' b' := by
    by_cases hb : 0 < b
    · refine ⟨max a (b / 2), b, le_max_left _ _, le_rfl, max_lt hab (half_lt_self hb), ?_⟩
      rintro ⟨h0, -⟩
      have hpos : 0 < max a (b / 2) := lt_of_lt_of_le (half_pos hb) (le_max_right _ _)
      linarith
    · push Not at hb
      refine ⟨a, b, le_rfl, le_rfl, hab, ?_⟩
      rintro ⟨-, h0⟩
      linarith
  obtain ⟨a', b', haa', hb'b, hab', h0_notMem⟩ := hsub
  have hex_q : ∀ i : ι, ∃ q : ℚ, (q : ℝ) * B i ∈ _root_.Set.Ioo a' b' := by
    intro i
    have hBi : B i ≠ 0 := B.ne_zero i
    rcases lt_or_gt_of_ne hBi with hneg | hpos
    · have hpos' : 0 < -B i := neg_pos.mpr hneg
      have hdiv : (-b') / (-B i) < (-a') / (-B i) :=
        div_lt_div_of_pos_right (neg_lt_neg hab') hpos'
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hdiv
      have h1 : -b' < (q : ℝ) * (-B i) := (div_lt_iff₀ hpos').mp hq1
      have h2 : (q : ℝ) * (-B i) < -a' := (lt_div_iff₀ hpos').mp hq2
      rw [mul_neg] at h1 h2
      exact ⟨q, neg_lt_neg_iff.mp h2, neg_lt_neg_iff.mp h1⟩
    · have hdiv : a' / B i < b' / B i := div_lt_div_of_pos_right hab' hpos
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hdiv
      refine ⟨q, (div_lt_iff₀ hpos).mp hq1, (lt_div_iff₀ hpos).mp hq2⟩
  choose q hq using hex_q
  have hq_ne : ∀ i : ι, q i ≠ 0 := by
    intro i hqi
    apply h0_notMem
    simpa [hqi] using hq i
  let u : ι → ℚˣ := fun i ↦ Units.mk0 (q i) (hq_ne i)
  let v : ι → ℝ := fun i ↦ (u i : ℚ) • B i
  have hv_li : LinearIndependent ℚ v := B.linearIndependent.units_smul u
  have hv_inj : Function.Injective v := hv_li.injective
  have hli_range : LinearIndependent ℚ ((↑) : _root_.Set.range v → ℝ) := by
    have hcomp : ((↑) : _root_.Set.range v → ℝ) = v ∘ (Equiv.ofInjective v hv_inj).symm := by
      ext x
      exact (Equiv.apply_ofInjective_symm hv_inj x).symm
    rw [hcomp]
    exact hv_li.comp _ (Equiv.injective _)
  refine ⟨_root_.Set.range v, ?_, ?_, hli_range⟩
  · rintro _ ⟨i, rfl⟩
    have hv_eq : v i = (q i : ℝ) * B i := by
      simp [v, u, Rat.smul_def]
    rw [hv_eq]
    exact _root_.Set.Ioo_subset_Ioo haa' hb'b (hq i)
  · rw [_root_.Cardinal.mk_congr (Equiv.ofInjective v hv_inj).symm, hι_card]

end Real

end PaperLib
