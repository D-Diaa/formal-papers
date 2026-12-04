/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.RingTheory.Norm.FractionRing
public import TauCeti.RingTheory.Norm.Projective
public import TauCeti.RingTheory.Trace.Projective

import PaperLib.RingTheory.FittingIdeal.McCoy
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Projective Characteristic Polynomials, Trace Expansions, Regular Elements, and Quotient Norms

Reversed and constant-rank monic characteristic polynomials, first-order trace expansions,
dual-number derivatives, Cayley–Hamilton divisibility, non-zero-divisor detection, and total
quotient ring extensions for `LinearMap.projectiveDet` and `Algebra.projectiveNorm`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Algebra.projectiveCharpolyRev`, `PaperLib.LinearMap.projectiveCharpoly`,
  `PaperLib.Algebra.projectiveCharpoly`: reversed and degree-`d` reflected projective
  characteristic polynomials for endomorphisms and finite projective algebras.
* `PaperLib.Algebra.projectiveFractionNorm`: canonical multiplicative extension of
  `Algebra.projectiveNorm` to total quotient rings.

## Main results

* `PaperLib.LinearMap.eval_neg_projectiveCharpolyRev`,
  `PaperLib.LinearMap.exists_projectiveDet_one_sub_smul`,
  `PaperLib.LinearMap.exists_projectiveDet_one_add_smul`,
  `PaperLib.Algebra.projectiveCharpolyRev_eq_projectiveNorm`,
  `PaperLib.Algebra.eval_projectiveCharpolyRev`,
  `PaperLib.Algebra.eval_neg_projectiveCharpolyRev`,
  `PaperLib.Algebra.projectiveCharpolyRev_baseChange`,
  `PaperLib.Algebra.projectiveCharpolyRev_eq_of_algEquiv`,
  `PaperLib.Algebra.projectiveCharpolyRev_prod`,
  `PaperLib.Algebra.projectiveCharpolyRev_eq_reverse_charpoly`,
  `PaperLib.Algebra.coeff_projectiveCharpolyRev_one`,
  `PaperLib.Algebra.exists_projectiveNorm_one_sub_smul`,
  `PaperLib.Algebra.exists_projectiveNorm_one_add_smul`,
  `PaperLib.Algebra.projectiveNorm_one_add_inr_tmul`: line evaluations, base change, isomorphism
  invariance, products, first-order trace expansions, and dual-number derivatives.
* `PaperLib.Module.rankAtStalk_baseChange_eq`,
  `PaperLib.LinearMap.projectiveCharpoly_finrank_eq_charpoly`,
  `PaperLib.LinearMap.projectiveCharpoly_eq_charpoly`,
  `PaperLib.LinearMap.projectiveCharpoly_eq_projectiveDet`,
  `PaperLib.LinearMap.monic_projectiveCharpoly`,
  `PaperLib.LinearMap.natDegree_projectiveCharpoly`,
  `PaperLib.LinearMap.coeff_projectiveCharpolyRev_of_rankAtStalk_eq`,
  `PaperLib.LinearMap.coeff_projectiveCharpoly_zero`,
  `PaperLib.LinearMap.coeff_projectiveCharpoly_sub_one`,
  `PaperLib.LinearMap.aeval_self_projectiveCharpoly`,
  `PaperLib.Algebra.projectiveCharpoly_baseChange`,
  `PaperLib.Algebra.projectiveCharpoly_eq_projectiveNorm`,
  `PaperLib.Algebra.monic_projectiveCharpoly`,
  `PaperLib.Algebra.natDegree_projectiveCharpoly`,
  `PaperLib.Algebra.coeff_projectiveCharpoly_zero`,
  `PaperLib.Algebra.coeff_projectiveCharpoly_sub_one`,
  `PaperLib.Algebra.aeval_self_projectiveCharpoly`: monic constant-rank characteristic polynomials
  and Cayley–Hamilton identities.
* `PaperLib.Algebra.isLeftRegular_iff_projectiveNorm_mem_nonZeroDivisors`,
  `PaperLib.Algebra.dvd_algebraMap_projectiveNorm`,
  `PaperLib.Algebra.projectiveNorm_mem_nonZeroDivisors_iff`: unconditional Cayley–Hamilton
  divisibility and regular-element detection.
* `PaperLib.Algebra.projectiveFractionNorm_algebraMap`,
  `PaperLib.Algebra.projectiveFractionNorm_mk'`,
  `PaperLib.Algebra.projectiveFractionNorm_mul_projectiveNorm_denominator`,
  `PaperLib.Algebra.projectiveFractionNorm_unique`,
  `PaperLib.Algebra.projectiveFractionNorm_eq_fractionNorm`,
  `PaperLib.Algebra.projectiveFractionNorm_zero`,
  `PaperLib.Algebra.projectiveFractionNorm_naturality`,
  `PaperLib.Algebra.projectiveFractionNorm_trans`,
  `PaperLib.Algebra.projectiveNorm_intProd_regular_and_zeroDivisor`: total quotient ring norm
  calculus and concrete non-domain witness over `ℤ × ℤ`.

## References

* O. Goldman, *Determinants in projective modules* (1961), Nagoya Mathematical Journal 18, 27--36.
* [N. Bourbaki, *Algebra I. Chapters 1--3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. III,
  §9, ISBN 3-540-64243-9, Zbl 0904.00001.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press, Ch.
  2--3, Sections 4, 7--8, doi:10.1017/CBO9781139171762, ISBN 978-1-139-17176-2.
* [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*][Eisenbud1995] (1995),
  Graduate Texts in Mathematics 150, Ch. 4 & 8, doi:10.1007/978-1-4612-5350-1, ISBN
  978-0-387-94268-1.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tag 0BIF (the norm of a
  finite locally free algebra).

## Tags

projective determinant, projective norm, characteristic polynomial, trace, Cayley-Hamilton,
non-zero-divisors, total quotient ring
-/

public section

noncomputable section

open Function Module Polynomial TensorProduct
open scoped nonZeroDivisors

namespace PaperLib

private lemma poly_eq_coeff_zero_add_coeff_one_add_sq_mul {R : Type*} [CommRing R] (P : R[X]) :
    P = C (P.coeff 0) + C (P.coeff 1) * X + X ^ 2 * P.divX.divX := by
  conv_lhs => rw [← X_mul_divX_add P, ← X_mul_divX_add P.divX, coeff_divX]
  ring

namespace LinearMap

open _root_.LinearMap

section EndomorphismCharpoly

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- Degree-$d$ reflected characteristic polynomial $\mathrm{reflect}_d(P_{M/R, f})(X)$. -/
noncomputable def projectiveCharpoly (d : ℕ) (f : Module.End R M) : R[X] :=
  (projectiveCharpolyRev f).reflect d

/-- Definitional unfolding of `PaperLib.LinearMap.projectiveCharpoly`. -/
theorem projectiveCharpoly_def (d : ℕ) (f : Module.End R M) :
    projectiveCharpoly d f = (projectiveCharpolyRev f).reflect d := by rfl

/-- Evaluating $P_{M/R, f}(X)$ at $-t \in R$ gives $\det^{\mathrm{proj}}(\mathrm{id}_M + t f)$. -/
theorem eval_neg_projectiveCharpolyRev (f : Module.End R M) (t : R) :
    (projectiveCharpolyRev f).eval (-t) = projectiveDet (1 + t • f) := by
  rw [eval_projectiveCharpolyRev, neg_smul, sub_neg_eq_add]

/-- First-order trace expansion of $\det^{\mathrm{proj}}(\mathrm{id}_M - t \cdot f)$. -/
theorem exists_projectiveDet_one_sub_smul (f : Module.End R M) (t : R) :
    ∃ r : R, projectiveDet (1 - t • f) = 1 - t * projectiveTrace R M f + t ^ 2 * r := by
  rw [← eval_projectiveCharpolyRev]
  set P := projectiveCharpolyRev f
  refine ⟨P.divX.divX.eval t, ?_⟩
  conv_lhs => rw [poly_eq_coeff_zero_add_coeff_one_add_sq_mul P]
  simp only [P, eval_add, eval_mul, eval_C, eval_X, eval_pow, coeff_projectiveCharpolyRev_zero,
    coeff_projectiveCharpolyRev_one]
  ring

/-- First-order trace expansion of $\det^{\mathrm{proj}}(\mathrm{id}_M + t \cdot f)$. -/
theorem exists_projectiveDet_one_add_smul (f : Module.End R M) (t : R) :
    ∃ r : R, projectiveDet (1 + t • f) = 1 + t * projectiveTrace R M f + t ^ 2 * r := by
  obtain ⟨r, hr⟩ := exists_projectiveDet_one_sub_smul f (-t)
  exact ⟨r, by rw [neg_smul, sub_neg_eq_add] at hr; linear_combination hr⟩

end EndomorphismCharpoly

end LinearMap

namespace Algebra

open _root_.Algebra

section NoncommAlgebra

variable (R : Type*) {S : Type*} [CommRing R] [Ring S] [Algebra R S]
  [Module.Finite R S] [Module.Projective R S]

/-- For an associative unital finite projective $R$-algebra $S$, the **reversed characteristic
polynomial** $P_{S/R, x}(X) \in R[X]$ of $x \in S$ is that of left multiplication $L_{S/R}(x)$. -/
noncomputable def projectiveCharpolyRev (x : S) : R[X] :=
  LinearMap.projectiveCharpolyRev (Algebra.lmul R S x)

/-- Definitional unfolding of `PaperLib.Algebra.projectiveCharpolyRev` via
`Algebra.lmul R S x`. -/
theorem projectiveCharpolyRev_def (x : S) :
    projectiveCharpolyRev R x = LinearMap.projectiveCharpolyRev (Algebra.lmul R S x) := by rfl

/-- The **degree-$d$ reflected characteristic polynomial** $\chi_{S/R, d, x}(X) \in R[X]$ of
$x \in S$ over $R$. -/
noncomputable def projectiveCharpoly (d : ℕ) (x : S) : R[X] :=
  LinearMap.projectiveCharpoly d (Algebra.lmul R S x)

/-- Definitional unfolding of `PaperLib.Algebra.projectiveCharpoly` via `Algebra.lmul R S x`. -/
theorem projectiveCharpoly_def (d : ℕ) (x : S) :
    projectiveCharpoly R d x = LinearMap.projectiveCharpoly d (Algebra.lmul R S x) := by rfl

/-- `PaperLib.Algebra.projectiveCharpoly R d x` equals
`(PaperLib.Algebra.projectiveCharpolyRev R x).reflect d`. -/
theorem projectiveCharpoly_eq_reflect (d : ℕ) (x : S) :
    projectiveCharpoly R d x = (projectiveCharpolyRev R x).reflect d := by
  rw [projectiveCharpoly_def, LinearMap.projectiveCharpoly_def, projectiveCharpolyRev_def]

/-- Norm representation $P_{S/R, x}(X) = \mathrm{Nm}_{R[X]}(1 - X \otimes x)$. -/
theorem projectiveCharpolyRev_eq_projectiveNorm (x : S) :
    projectiveCharpolyRev R x =
      Algebra.projectiveNorm R[X] (1 - (Polynomial.X : R[X]) ⊗ₜ[R] x) := by
  rw [projectiveCharpolyRev_def, LinearMap.projectiveCharpolyRev_def, Algebra.projectiveNorm_apply]
  congr 1
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul p s => simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

/-- The reversed characteristic polynomial of $0$ is $1$. -/
@[simp, grind =]
theorem projectiveCharpolyRev_zero : projectiveCharpolyRev R (0 : S) = 1 := by
  rw [projectiveCharpolyRev_def, map_zero, LinearMap.projectiveCharpolyRev_def,
    LinearMap.baseChange_zero, smul_zero]
  exact (congrArg LinearMap.projectiveDet (LinearMap.ext fun _ ↦ sub_zero _)).trans
    LinearMap.projectiveDet.map_one

/-- The constant coefficient of the reversed characteristic polynomial is $1$. -/
@[simp, grind =]
theorem coeff_projectiveCharpolyRev_zero (x : S) : (projectiveCharpolyRev R x).coeff 0 = 1 := by
  rw [projectiveCharpolyRev_def, LinearMap.coeff_projectiveCharpolyRev_zero]

/-- Evaluating the reversed characteristic polynomial at $0$ gives $1$. -/
@[simp, grind =]
theorem eval_zero_projectiveCharpolyRev (x : S) : (projectiveCharpolyRev R x).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_projectiveCharpolyRev_zero]

/-- Evaluating the reversed characteristic polynomial at $1$ gives $\mathrm{Nm}_{S/R}(1 - x)$. -/
@[simp, grind =]
theorem eval_one_projectiveCharpolyRev (x : S) :
    (projectiveCharpolyRev R x).eval 1 = Algebra.projectiveNorm R (1 - x) := by
  rw [projectiveCharpolyRev_def, LinearMap.eval_one_projectiveCharpolyRev,
    Algebra.projectiveNorm_apply, map_sub (Algebra.lmul R S), map_one (Algebra.lmul R S)]

/-- Line evaluation: $P_{S/R, x}(t) = \mathrm{Nm}_{S/R}(1 - t \cdot x)$ for every $t \in R$. -/
theorem eval_projectiveCharpolyRev (x : S) (t : R) :
    (projectiveCharpolyRev R x).eval t = Algebra.projectiveNorm R (1 - t • x) := by
  rw [projectiveCharpolyRev_def, LinearMap.eval_projectiveCharpolyRev,
    Algebra.projectiveNorm_apply, map_sub (Algebra.lmul R S), map_one (Algebra.lmul R S),
    map_smul (Algebra.lmul R S)]

/-- Negative line evaluation: $P_{S/R, x}(-t) = \mathrm{Nm}_{S/R}(1 + t \cdot x)$ for $t \in R$. -/
theorem eval_neg_projectiveCharpolyRev (x : S) (t : R) :
    (projectiveCharpolyRev R x).eval (-t) = Algebra.projectiveNorm R (1 + t • x) := by
  rw [eval_projectiveCharpolyRev, neg_smul, sub_neg_eq_add]

variable {R} in
/-- **Base change of `PaperLib.Algebra.projectiveCharpolyRev`** along any commutative $R$-algebra
$A$. -/
@[simp, grind =]
theorem projectiveCharpolyRev_baseChange (A : Type*) [CommRing A] [Algebra R A] (x : S) :
    projectiveCharpolyRev A ((1 : A) ⊗ₜ[R] x) =
      (projectiveCharpolyRev R x).map (algebraMap R A) := by
  rw [projectiveCharpolyRev_def, projectiveCharpolyRev_def, ← Algebra.baseChange_lmul,
    LinearMap.projectiveCharpolyRev_baseChange]

variable {R} in
/-- **Isomorphism invariance of `PaperLib.Algebra.projectiveCharpolyRev`** across
$e : S \simeq_R T$. -/
theorem projectiveCharpolyRev_eq_of_algEquiv {T : Type*} [Ring T] [Algebra R T]
    [Module.Finite R T] [Module.Projective R T] (e : S ≃ₐ[R] T) (x : S) :
    projectiveCharpolyRev R (e x) = projectiveCharpolyRev R x := by
  rw [projectiveCharpolyRev_def, projectiveCharpolyRev_def]
  simpa only [Polynomial.map_id] using
    LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq
      (θ := RingHom.id R) (θ' := RingHom.id R) e.toLinearEquiv
      (f := Algebra.lmul R S x) (g := Algebra.lmul R T (e x)) (fun y ↦ (map_mul e x y).symm)

/-- **Product multiplicativity of `PaperLib.Algebra.projectiveCharpolyRev`** on $S \times T$. -/
@[simp, grind =]
theorem projectiveCharpolyRev_prod {T : Type*} [Ring T] [Algebra R T]
    [Module.Finite R T] [Module.Projective R T] (x : S) (y : T) :
    projectiveCharpolyRev R (x, y) = projectiveCharpolyRev R x * projectiveCharpolyRev R y := by
  have hprod : Algebra.lmul R (S × T) (x, y) =
      (Algebra.lmul R S x).prodMap (Algebra.lmul R T y) := by ext <;> simp
  rw [projectiveCharpolyRev_def, projectiveCharpolyRev_def, projectiveCharpolyRev_def, hprod]
  obtain ⟨m, π₁, σ₁, -, -, h₁⟩ := Module.Finite.exists_comp_eq_id_of_projective R S
  obtain ⟨n, π₂, σ₂, -, -, h₂⟩ := Module.Finite.exists_comp_eq_id_of_projective R T
  let b₁ := Pi.basisFun R (Fin m)
  let b₂ := Pi.basisFun R (Fin n)
  have h₁₂ : π₁.prodMap π₂ ∘ₗ σ₁.prodMap σ₂ = LinearMap.id :=
    LinearMap.ext fun ⟨a, b⟩ ↦ Prod.ext (LinearMap.congr_fun h₁ a) (LinearMap.congr_fun h₂ b)
  have hconj : σ₁.prodMap σ₂ ∘ₗ (Algebra.lmul R S x).prodMap (Algebra.lmul R T y) ∘ₗ
      π₁.prodMap π₂ =
      (σ₁ ∘ₗ Algebra.lmul R S x ∘ₗ π₁).prodMap (σ₂ ∘ₗ Algebra.lmul R T y ∘ₗ π₂) := by
    ext <;> simp
  rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev_toMatrix (b₁.prod b₂) _ _ h₁₂, hconj,
    LinearMap.toMatrix_prodMap, Matrix.charpolyRev_fromBlocks_zero₁₂,
    LinearMap.projectiveCharpolyRev_eq_charpolyRev_toMatrix b₁ π₁ σ₁ h₁,
    LinearMap.projectiveCharpolyRev_eq_charpolyRev_toMatrix b₂ π₂ σ₂ h₂]

end NoncommAlgebra

section FreeCharpolyRev

/-- On a finite free $R$-algebra $S$, `PaperLib.Algebra.projectiveCharpolyRev R x` is the reverse
of `(Algebra.lmul R S x).charpoly`. -/
theorem projectiveCharpolyRev_eq_reverse_charpoly (R : Type*) {S : Type*} [CommRing R] [Ring S]
    [Algebra R S] [Module.Finite R S] [Module.Free R S] (x : S) :
    projectiveCharpolyRev R x = (Algebra.lmul R S x).charpoly.reverse :=
  LinearMap.projectiveCharpolyRev_eq_reverse_charpoly (Algebra.lmul R S x)

end FreeCharpolyRev


section TraceAndDualNumbers

variable (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Projective R S]

/-- For commutative $S$, the linear coefficient of $P_{S/R, x}(X)$ is $-\mathrm{Tr}_{S/R}(x)$. -/
@[simp, grind =]
theorem coeff_projectiveCharpolyRev_one (x : S) :
    (projectiveCharpolyRev R x).coeff 1 = -Algebra.projectiveTrace R S x := by
  rw [projectiveCharpolyRev_def, LinearMap.coeff_projectiveCharpolyRev_one,
    Algebra.projectiveTrace_apply]

/-- First-order trace expansion of $\mathrm{Nm}_{S/R}(1 - t \cdot x)$. -/
theorem exists_projectiveNorm_one_sub_smul (x : S) (t : R) :
    ∃ r : R, Algebra.projectiveNorm R (1 - t • x) =
      1 - t * Algebra.projectiveTrace R S x + t ^ 2 * r := by
  obtain ⟨r, hr⟩ := LinearMap.exists_projectiveDet_one_sub_smul (Algebra.lmul R S x) t
  refine ⟨r, ?_⟩
  rw [Algebra.projectiveNorm_apply, map_sub (Algebra.lmul R S), map_one (Algebra.lmul R S),
    map_smul (Algebra.lmul R S), Algebra.projectiveTrace_apply]
  exact hr

/-- First-order trace expansion of $\mathrm{Nm}_{S/R}(1 + t \cdot x)$. -/
theorem exists_projectiveNorm_one_add_smul (x : S) (t : R) :
    ∃ r : R, Algebra.projectiveNorm R (1 + t • x) =
      1 + t * Algebra.projectiveTrace R S x + t ^ 2 * r := by
  obtain ⟨r, hr⟩ := LinearMap.exists_projectiveDet_one_add_smul (Algebra.lmul R S x) t
  refine ⟨r, ?_⟩
  rw [Algebra.projectiveNorm_apply, map_add (Algebra.lmul R S), map_one (Algebra.lmul R S),
    map_smul (Algebra.lmul R S), Algebra.projectiveTrace_apply]
  exact hr

variable {R} in
/-- Dual-number derivative $\mathrm{Nm}(1 + \varepsilon \otimes x) =
1 + \mathrm{Tr}_{S/R}(x)\,\varepsilon$ over `TrivSqZeroExt R R`. -/
@[scoped grind =]
theorem projectiveNorm_one_add_inr_tmul (x : S) :
    Algebra.projectiveNorm (TrivSqZeroExt R R)
        (1 + (TrivSqZeroExt.inr (1 : R) : TrivSqZeroExt R R) ⊗ₜ[R] x) =
      1 + TrivSqZeroExt.inr (Algebra.projectiveTrace R S x) := by
  set ε : TrivSqZeroExt R R := TrivSqZeroExt.inr 1
  let ψ : R[X] →ₐ[R] TrivSqZeroExt R R := Polynomial.aeval (-ε)
  have hrT : Algebra.TensorProduct.rTensor S ψ (1 - (Polynomial.X : R[X]) ⊗ₜ[R] x) =
      1 + ε ⊗ₜ[R] x := by
    simp [ψ, map_sub, TensorProduct.neg_tmul, sub_neg_eq_add]
  have hsq : (-ε) ^ 2 = 0 := by rw [sq, neg_mul_neg, TrivSqZeroExt.inr_mul_inr]
  rw [← hrT, Algebra.projectiveNorm_rTensor, ← projectiveCharpolyRev_eq_projectiveNorm]
  set P := projectiveCharpolyRev R x
  change ψ P = 1 + TrivSqZeroExt.inr (Algebra.projectiveTrace R S x)
  conv_lhs => rw [poly_eq_coeff_zero_add_coeff_one_add_sq_mul P]
  simp only [ψ, P, map_add, map_mul, aeval_C, aeval_X, map_pow, hsq, zero_mul, add_zero,
    coeff_projectiveCharpolyRev_zero, map_one, coeff_projectiveCharpolyRev_one, map_neg]
  ext <;> simp [ε, TrivSqZeroExt.algebraMap_eq_inl]

end TraceAndDualNumbers

end Algebra


namespace Module

/-- Extending scalars along any ring homomorphism $R \to A$ preserves constant stalk rank $d$. -/
theorem rankAtStalk_baseChange_eq {R M : Type*} (A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M] {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d) (q : PrimeSpectrum A) :
    Module.rankAtStalk (R := A) (A ⊗[R] M) q = d := by rw [Module.rankAtStalk_baseChange, hd]

end Module

namespace LinearMap

open _root_.LinearMap

section FreeCharpoly

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Free R M]

/-- On a finite free $R$-module $M$, `projectiveCharpoly (finrank R M) f = f.charpoly`. -/
theorem projectiveCharpoly_finrank_eq_charpoly (f : Module.End R M) :
    projectiveCharpoly (Module.finrank R M) f = f.charpoly := by
  nontriviality R
  rw [projectiveCharpoly_def, projectiveCharpolyRev_eq_reverse_charpoly, Polynomial.reverse,
    charpoly_natDegree, reflect_reflect]

/-- When $M$ is free of constant stalk rank $d$, `projectiveCharpoly d f = f.charpoly`. -/
theorem projectiveCharpoly_eq_charpoly {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d) (f : Module.End R M) :
    projectiveCharpoly d f = f.charpoly := by
  nontriviality R
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  have hd_eq : d = Module.finrank R M :=
    (hd p).symm.trans (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := M)) p)
  rw [hd_eq, projectiveCharpoly_finrank_eq_charpoly]

end FreeCharpoly

section ConstantRankCharpoly

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- **Base-change naturality of `PaperLib.LinearMap.projectiveCharpoly`** along any $R$-algebra
$A$. -/
@[simp, grind =]
theorem projectiveCharpoly_baseChange (A : Type*) [CommRing A] [Algebra R A] (d : ℕ)
    (f : Module.End R M) :
    projectiveCharpoly d (f.baseChange A) = (projectiveCharpoly d f).map (algebraMap R A) := by
  ext k
  rw [projectiveCharpoly_def, projectiveCharpoly_def, coeff_map, coeff_reflect, coeff_reflect,
    projectiveCharpolyRev_baseChange, coeff_map]

/-- Subleading coefficient of $\chi_{M/R, d, f}(X)$ for $d \ge 1$. -/
theorem coeff_projectiveCharpoly_sub_one {d : ℕ} (hd1 : 1 ≤ d) (f : Module.End R M) :
    (projectiveCharpoly d f).coeff (d - 1) = -projectiveTrace R M f := by
  rw [projectiveCharpoly_def, coeff_reflect, revAt_le (Nat.sub_le d 1), Nat.sub_sub_self hd1,
    coeff_projectiveCharpolyRev_one]

/-- Monicity of $\chi_{M/R, d, f}(X)$ when $M$ has constant stalk rank $d$. -/
theorem monic_projectiveCharpoly {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d) (f : Module.End R M) :
    (projectiveCharpoly d f).Monic :=
  monic_reflect_projectiveCharpolyRev f
    (natDegree_projectiveCharpolyRev_le (fun p ↦ (hd p).le) f)

/-- Over nontrivial $R$, $\chi_{M/R, d, f}(X)$ has degree $d$ under constant stalk rank $d$. -/
theorem natDegree_projectiveCharpoly [Nontrivial R] {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d) (f : Module.End R M) :
    (projectiveCharpoly d f).natDegree = d := by
  have hdeg_le : (projectiveCharpoly d f).natDegree ≤ d := by
    rw [projectiveCharpoly_def]
    exact natDegree_reflect_le.trans
      (max_le le_rfl (natDegree_projectiveCharpolyRev_le (fun p ↦ (hd p).le) f))
  refine hdeg_le.antisymm (le_natDegree_of_ne_zero ?_)
  rw [projectiveCharpoly_def, coeff_reflect, revAt_le le_rfl, Nat.sub_self,
    coeff_projectiveCharpolyRev_zero]
  exact one_ne_zero

private lemma charpoly_eq_projectiveDet_of_free {A N : Type*} [CommRing A] [AddCommGroup N]
    [Module A N] [Module.Finite A N] [Module.Free A N] (g : Module.End A N) :
    g.charpoly = projectiveDet ((Polynomial.X : A[X]) • LinearMap.id - g.baseChange A[X]) := by
  let b := Module.Free.chooseBasis A N
  let b' := Algebra.TensorProduct.basis A[X] b
  rw [projectiveDet_eq_det, ← det_toMatrix b', ← charpoly_toMatrix g b,
    Matrix.charpoly, Matrix.charmatrix]
  congr 1
  rw [map_sub (toMatrix b' b'), map_smul (toMatrix b' b'), toMatrix_id, toMatrix_baseChange,
    Polynomial.algebraMap_eq, Matrix.scalar_apply]
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma map_projectiveDet_X_sub_baseChange (A : Type*) [CommRing A] [Algebra R A]
    (f : Module.End R M) :
    (projectiveDet ((Polynomial.X : R[X]) • LinearMap.id - f.baseChange R[X])).map
        (algebraMap R A) =
      projectiveDet
        ((Polynomial.X : A[X]) • LinearMap.id - (f.baseChange A).baseChange A[X]) := by
  let φ : R[X] →ₐ[R] A[X] := Polynomial.mapAlg R A
  let _ : Algebra R[X] A[X] := φ.toRingHom.toAlgebra
  have : IsScalarTower R R[X] A[X] := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  let gR : Module.End R[X] (R[X] ⊗[R] M) :=
    (Polynomial.X : R[X]) • LinearMap.id - f.baseChange R[X]
  have hmap : (projectiveDet gR).map (algebraMap R A) = projectiveDet (gR.baseChange A[X]) := by
    simp [projectiveDet_baseChange A[X] gR, RingHom.algebraMap_toAlgebra, φ,
      Polynomial.mapAlg_eq_map]
  let e₁ : A[X] ⊗[R[X]] (R[X] ⊗[R] M) ≃ₗ[A[X]] A[X] ⊗[R] M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange R R[X] A[X] A[X] M
  let e₂ : A[X] ⊗[R] M ≃ₗ[A[X]] A[X] ⊗[A] (A ⊗[R] M) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A A[X] A[X] M).symm
  let e : A[X] ⊗[R[X]] (R[X] ⊗[R] M) ≃ₗ[A[X]] A[X] ⊗[A] (A ⊗[R] M) := e₁.trans e₂
  have he_intertwine : (e : _ →ₗ[A[X]] _) ∘ₗ gR.baseChange A[X] =
      ((Polynomial.X : A[X]) • LinearMap.id - (f.baseChange A).baseChange A[X]) ∘ₗ
      (e : _ →ₗ[A[X]] _) := by
    refine LinearMap.ext fun w ↦ ?_
    induction w using TensorProduct.inductionOn with
    | tmul p y =>
      induction y using TensorProduct.inductionOn with
      | tmul q m =>
        have hqX : (Polynomial.X * q) • p = Polynomial.X * (q • p) := by
          change φ (Polynomial.X * q) * p = Polynomial.X * (φ q * p)
          rw [map_mul, show φ Polynomial.X = Polynomial.X by simp [φ, Polynomial.mapAlg_eq_map],
            mul_assoc]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, baseChange_tmul, gR,
          LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.smul_tmul',
          smul_eq_mul, TensorProduct.tmul_sub, map_sub, LinearEquiv.trans_apply, e, e₁, e₂,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, hqX]
      | add y₁ y₂ hy₁ hy₂ => simp only [tmul_add, map_add, hy₁, hy₂]
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
  have he_conj : (e : _ →ₗ[A[X]] _) ∘ₗ gR.baseChange A[X] ∘ₗ (e.symm : _ →ₗ[A[X]] _) =
      (Polynomial.X : A[X]) • LinearMap.id - (f.baseChange A).baseChange A[X] := by
    rw [← LinearMap.comp_assoc, he_intertwine, LinearMap.comp_assoc, e.comp_symm,
      LinearMap.comp_id]
  rw [hmap, ← projectiveDet_conj _ e, he_conj]

/-- Determinant formula $\chi_{M/R, d, f}(X) = \det^{\mathrm{proj}}(X \cdot \mathrm{id} - f_{R[X]})$
under constant stalk rank $d$. -/
theorem projectiveCharpoly_eq_projectiveDet {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d) (f : Module.End R M) :
    projectiveCharpoly d f =
      projectiveDet ((Polynomial.X : R[X]) • LinearMap.id - f.baseChange R[X]) := by
  ext k
  rw [← sub_eq_zero]
  refine eq_zero_of_localization _ fun J hJ ↦ ?_
  let A := Localization.AtPrime J
  have : Module.Free A (A ⊗[R] M) := free_of_flat_of_isLocalRing
  have hfinrank : Module.finrank A (A ⊗[R] M) = d := by
    rw [← Module.rankAtStalk_eq_finrank_tensorProduct ⟨J, hJ.isPrime⟩, hd ⟨J, hJ.isPrime⟩]
  rw [map_sub, ← coeff_map, ← coeff_map, ← projectiveCharpoly_baseChange, ← hfinrank,
    projectiveCharpoly_finrank_eq_charpoly, map_projectiveDet_X_sub_baseChange,
    charpoly_eq_projectiveDet_of_free, sub_self]

/-- Degree-$d$ coefficient of $P_{M/R, f}(X)$ under constant stalk rank $d$. -/
theorem coeff_projectiveCharpolyRev_of_rankAtStalk_eq {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d) (f : Module.End R M) :
    (projectiveCharpolyRev f).coeff d = (-1) ^ d * projectiveDet f := by
  rw [← sub_eq_zero]
  refine eq_zero_of_localization _ fun J hJ ↦ ?_
  let A := Localization.AtPrime J
  have : Module.Free A (A ⊗[R] M) := free_of_flat_of_isLocalRing
  have hfinrank : Module.finrank A (A ⊗[R] M) = d := by
    rw [← Module.rankAtStalk_eq_finrank_tensorProduct ⟨J, hJ.isPrime⟩, hd ⟨J, hJ.isPrime⟩]
  rw [map_sub, ← coeff_map, ← projectiveCharpolyRev_baseChange, ← hfinrank,
    coeff_projectiveCharpolyRev_finrank, ← projectiveDet_eq_det, hfinrank,
    projectiveDet_baseChange, map_mul, map_pow, map_neg, map_one, sub_self]

/-- Constant coefficient of $\chi_{M/R, d, f}(X)$ under constant stalk rank $d$. -/
theorem coeff_projectiveCharpoly_zero {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d) (f : Module.End R M) :
    (projectiveCharpoly d f).coeff 0 = (-1) ^ d * projectiveDet f := by
  rw [projectiveCharpoly_def, coeff_reflect, revAt_zero,
    coeff_projectiveCharpolyRev_of_rankAtStalk_eq hd]

/-- **Monic Cayley–Hamilton theorem** $\chi_{M/R, d, f}(f) = 0$ under constant stalk rank $d$. -/
theorem aeval_self_projectiveCharpoly {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d) (f : Module.End R M) :
    Polynomial.aeval f (projectiveCharpoly d f) = 0 := by
  rw [projectiveCharpoly_def]
  exact aeval_reflect_projectiveCharpolyRev_eq_zero_of_rankAtStalk_le (fun p ↦ (hd p).le) f

end ConstantRankCharpoly

end LinearMap

namespace Algebra

open _root_.Algebra

section ConstantRankAlgebra

variable (R : Type*) {S : Type*} [CommRing R] [Ring S] [Algebra R S]
  [Module.Finite R S] [Module.Projective R S]

variable {R} in
/-- **Base-change naturality of `PaperLib.Algebra.projectiveCharpoly`** along any $R$-algebra $A$.
-/
@[simp, grind =]
theorem projectiveCharpoly_baseChange (A : Type*) [CommRing A] [Algebra R A] (d : ℕ) (x : S) :
    projectiveCharpoly A d ((1 : A) ⊗ₜ[R] x) =
      (projectiveCharpoly R d x).map (algebraMap R A) := by
  rw [projectiveCharpoly_def, projectiveCharpoly_def, ← Algebra.baseChange_lmul,
    LinearMap.projectiveCharpoly_baseChange]

variable {R} in
/-- When $S$ has constant stalk rank $d$ across $\mathrm{Spec}(R)$,
$\chi_{S/R, d, x}(X) = \mathrm{Nm}_{(R[X] \otimes_R S)/R[X]}(X \otimes 1 - 1 \otimes x)$. -/
theorem projectiveCharpoly_eq_projectiveNorm {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = d) (x : S) :
    projectiveCharpoly R d x =
      Algebra.projectiveNorm R[X]
        ((Polynomial.X : R[X]) ⊗ₜ[R] (1 : S) - (1 : R[X]) ⊗ₜ[R] x) := by
  rw [projectiveCharpoly_def, LinearMap.projectiveCharpoly_eq_projectiveDet hd,
    Algebra.projectiveNorm_apply]
  congr 1
  refine LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul p s => simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

variable {R} in
/-- Monicity of $\chi_{S/R, d, x}(X)$ when $S$ has constant stalk rank $d$. -/
theorem monic_projectiveCharpoly {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = d) (x : S) :
    (projectiveCharpoly R d x).Monic :=
  LinearMap.monic_projectiveCharpoly hd (Algebra.lmul R S x)

variable {R} in
/-- Over nontrivial $R$, $\chi_{S/R, d, x}(X)$ has degree $d$ under constant stalk rank $d$. -/
theorem natDegree_projectiveCharpoly [Nontrivial R] {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = d) (x : S) :
    (projectiveCharpoly R d x).natDegree = d :=
  LinearMap.natDegree_projectiveCharpoly hd (Algebra.lmul R S x)

variable {R} in
/-- Constant coefficient of $\chi_{S/R, d, x}(X)$ under constant stalk rank $d$. -/
theorem coeff_projectiveCharpoly_zero {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = d) (x : S) :
    (projectiveCharpoly R d x).coeff 0 = (-1) ^ d * Algebra.projectiveNorm R x := by
  rw [projectiveCharpoly_def, LinearMap.coeff_projectiveCharpoly_zero hd,
    Algebra.projectiveNorm_apply]

/-- Subleading coefficient of $\chi_{T/R, d, x}(X)$ for commutative $T$ and $d \ge 1$. -/
theorem coeff_projectiveCharpoly_sub_one {T : Type*} [CommRing T] [Algebra R T]
    [Module.Finite R T] [Module.Projective R T] {d : ℕ} (hd1 : 1 ≤ d) (x : T) :
    (projectiveCharpoly R d x).coeff (d - 1) = -Algebra.projectiveTrace R T x := by
  rw [projectiveCharpoly_def, LinearMap.coeff_projectiveCharpoly_sub_one hd1,
    Algebra.projectiveTrace_apply]

variable {R} in
/-- **Monic Cayley–Hamilton theorem** $\chi_{S/R, d, x}(x) = 0$ under constant stalk rank $d$. -/
theorem aeval_self_projectiveCharpoly {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = d) (x : S) :
    Polynomial.aeval x (projectiveCharpoly R d x) = 0 := by
  rw [show Polynomial.aeval x (projectiveCharpoly R d x) =
      (Algebra.lmul R S (Polynomial.aeval x (projectiveCharpoly R d x))) 1 by simp,
    ← Polynomial.aeval_algHom_apply, projectiveCharpoly_def,
    LinearMap.aeval_self_projectiveCharpoly hd, LinearMap.zero_apply]

end ConstantRankAlgebra


section RegularElements

/-- In any associative unital finite projective $R$-algebra $S$, $x \in S$ is left regular if and
only if $\mathrm{Nm}_{S/R}(x) \in R^0$. -/
theorem isLeftRegular_iff_projectiveNorm_mem_nonZeroDivisors {R S : Type*} [CommRing R] [Ring S]
    [Algebra R S] [Module.Finite R S] [Module.Projective R S] {x : S} :
    IsLeftRegular x ↔ Algebra.projectiveNorm R x ∈ R⁰ := by
  rw [Algebra.projectiveNorm_apply,
    ← (Algebra.lmul R S x).injective_iff_projectiveDet_mem_nonZeroDivisors]; rfl

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Projective R S]

/-- **Unconditional Cayley–Hamilton divisibility**: in any commutative finite projective
$R$-algebra $S$, every element $x \in S$ divides $\iota_{R, S}(\mathrm{Nm}_{S/R}(x))$ in $S$. -/
theorem dvd_algebraMap_projectiveNorm (x : S) :
    x ∣ algebraMap R S (Algebra.projectiveNorm R x) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  refine Module.eq_zero_of_localization_maximal
    (fun J _ ↦ Localization.AtPrime J ⊗[R] (S ⧸ Ideal.span {x}))
    (fun J _ ↦ TensorProduct.mk R (Localization.AtPrime J) (S ⧸ Ideal.span {x}) 1) _
    fun J _ ↦ ?_
  let A := Localization.AtPrime J
  have : Module.Free A (A ⊗[R] S) := free_of_flat_of_isLocalRing
  let e := Algebra.TensorProduct.tensorQuotientEquiv (R := R) A S A (Ideal.span {x})
  apply e.injective
  rw [map_zero]
  change Ideal.Quotient.mk
      ((Ideal.span {x}).map (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S))
      ((1 : A) ⊗ₜ[R] algebraMap R S (Algebra.projectiveNorm R x)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have htmul : (1 : A) ⊗ₜ[R] algebraMap R S (Algebra.projectiveNorm R x) =
      algebraMap A (A ⊗[R] S) (Algebra.norm A ((1 : A) ⊗ₜ[R] x)) := by
    rw [← Algebra.projectiveNorm_eq_norm, Algebra.projectiveNorm_baseChange_tmul,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one (R := R) (A := S), TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one (R := R) (A := A)]
  rw [htmul]
  obtain ⟨u, hu⟩ := Algebra.dvd_algebraMap_norm (R := A) ((1 : A) ⊗ₜ[R] x)
  rw [hu]
  exact Ideal.mul_mem_right u _ (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self x))

/-- **Non-zero-divisor detection for the projective norm**: $\mathrm{Nm}_{S/R}(x) \in R^0 \iff
x \in S^0$. -/
@[scoped simp, scoped grind =]
theorem projectiveNorm_mem_nonZeroDivisors_iff {x : S} :
    Algebra.projectiveNorm R x ∈ R⁰ ↔ x ∈ S⁰ := by
  rw [← isLeftRegular_iff_projectiveNorm_mem_nonZeroDivisors, isLeftRegular_iff_isRegular,
    isRegular_iff_mem_nonZeroDivisors]

end RegularElements

section ProjectiveFractionNorm

section Projective

variable (R S QR QS : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Projective R S]
  [CommRing QR] [Algebra R QR] [IsFractionRing R QR]
  [CommRing QS] [Algebra S QS] [IsFractionRing S QS]

/-- The **total quotient projective norm** $\mathrm{Nm}_{Q(S)/Q(R)} : Q(S) \to Q(R)$ extending
`Algebra.projectiveNorm R : S →* R` uniquely to total quotient rings. -/
noncomputable def projectiveFractionNorm : QS →* QR :=
  (IsLocalization.toLocalizationMap S⁰ QS).lift
    (g := (algebraMap R QR).toMonoidHom.comp (projectiveNorm R))
    (fun y ↦ IsLocalization.map_units QR
      ⟨projectiveNorm R (y : S), projectiveNorm_mem_nonZeroDivisors_iff.mpr y.property⟩)

/-- Definitional unfolding of `PaperLib.Algebra.projectiveFractionNorm` via the monoid
localization lift. -/
theorem projectiveFractionNorm_def :
    projectiveFractionNorm R S QR QS =
      (IsLocalization.toLocalizationMap S⁰ QS).lift
        (g := (algebraMap R QR).toMonoidHom.comp (projectiveNorm R))
        (fun y ↦ IsLocalization.map_units QR
          ⟨projectiveNorm R (y : S),
            projectiveNorm_mem_nonZeroDivisors_iff.mpr y.property⟩) := by rfl

/-- Evaluating `PaperLib.Algebra.projectiveFractionNorm` on `algebraMap S QS x` yields
`algebraMap R QR (Algebra.projectiveNorm R x)`. -/
@[simp, grind =]
theorem projectiveFractionNorm_algebraMap (x : S) :
    projectiveFractionNorm R S QR QS (algebraMap S QS x) =
      algebraMap R QR (projectiveNorm R x) :=
  Submonoid.LocalizationMap.lift_eq _ _ x

/-- Fraction formula $\mathrm{Nm}_{Q(S)/Q(R)}(x / y) = \mathrm{Nm}(x) / \mathrm{Nm}(y)$. -/
theorem projectiveFractionNorm_mk' (x : S) (y : S⁰) :
    projectiveFractionNorm R S QR QS (IsLocalization.mk' QS x y) =
      IsLocalization.mk' QR (projectiveNorm R x)
        ⟨projectiveNorm R (y : S), projectiveNorm_mem_nonZeroDivisors_iff.mpr y.property⟩ := by
  apply (Submonoid.LocalizationMap.lift_mk'_spec
    (IsLocalization.toLocalizationMap S⁰ QS)
    (g := (algebraMap R QR).toMonoidHom.comp (projectiveNorm R)) _ x _ y).2
  exact (IsLocalization.mk'_spec' QR _
    (⟨projectiveNorm R (y : S),
      projectiveNorm_mem_nonZeroDivisors_iff.mpr y.property⟩ : R⁰)).symm

/-- Multiplication by the projective norm of a regular denominator clears that denominator. -/
theorem projectiveFractionNorm_mul_projectiveNorm_denominator (z : QS) (x : S) (y : S⁰)
    (hz : z * algebraMap S QS y = algebraMap S QS x) :
    projectiveFractionNorm R S QR QS z * algebraMap R QR (projectiveNorm R (y : S)) =
      algebraMap R QR (projectiveNorm R x) := by
  simpa only [map_mul, projectiveFractionNorm_algebraMap] using
    congrArg (projectiveFractionNorm R S QR QS) hz

/-- Uniqueness of `PaperLib.Algebra.projectiveFractionNorm` from values on $S$. -/
theorem projectiveFractionNorm_unique (g : QS →* QR)
    (hg : ∀ x : S, g (algebraMap S QS x) = algebraMap R QR (projectiveNorm R x)) :
    projectiveFractionNorm R S QR QS = g :=
  Submonoid.LocalizationMap.lift_unique _ _ hg

/-- Zero preservation of `PaperLib.Algebra.projectiveFractionNorm` under positive stalk rank. -/
theorem projectiveFractionNorm_zero
    (hpos : ∀ p : PrimeSpectrum R, 0 < Module.rankAtStalk (R := R) S p) :
    projectiveFractionNorm R S QR QS 0 = 0 := by
  have hzero : projectiveNorm R (0 : S) = 0 := by
    refine eq_zero_of_localization _ fun J hJ ↦ ?_
    let A := Localization.AtPrime J
    have : Module.Free A (A ⊗[R] S) := free_of_flat_of_isLocalRing
    have hfinrank : 0 < Module.finrank A (A ⊗[R] S) := by
      rw [← Module.rankAtStalk_eq_finrank_tensorProduct ⟨J, hJ.isPrime⟩]
      exact hpos ⟨J, hJ.isPrime⟩
    have hne : Nonempty (Module.Free.ChooseBasisIndex A (A ⊗[R] S)) := by
      rw [← Fintype.card_pos_iff, ← Module.finrank_eq_card_chooseBasisIndex]
      exact hfinrank
    rw [← Algebra.projectiveNorm_baseChange_tmul A (0 : S), TensorProduct.tmul_zero,
      Algebra.projectiveNorm_eq_norm, Algebra.norm_apply, map_zero,
      LinearMap.det_zero' (Module.Free.chooseBasis A (A ⊗[R] S))]
  rw [← map_zero (algebraMap S QS), projectiveFractionNorm_algebraMap, hzero, map_zero]

/-- **Model naturality of `PaperLib.Algebra.projectiveFractionNorm`** across compatible algebra
maps. -/
theorem projectiveFractionNorm_naturality (QR' QS' : Type*)
    [CommRing QR'] [Algebra R QR'] [IsFractionRing R QR']
    [CommRing QS'] [Algebra S QS'] [IsFractionRing S QS']
    (f : QR →ₐ[R] QR') (g : QS →ₐ[S] QS') :
    f.toMonoidHom.comp (projectiveFractionNorm R S QR QS) =
      (projectiveFractionNorm R S QR' QS').comp g.toMonoidHom := by
  refine (IsLocalization.toLocalizationMap S⁰ QS).epic_of_localizationMap (MonoidHom.ext fun x ↦ ?_)
  simp [IsLocalization.toLocalizationMap_toMonoidHom]

private lemma projectiveDet_restrictScalars_pi_aux {n : ℕ} (g : Module.End S (Fin n → S)) :
    LinearMap.projectiveDet (g.restrictScalars R) = Algebra.projectiveNorm R g.det := by
  rw [← sub_eq_zero]
  refine eq_zero_of_localization _ fun J _ ↦ ?_
  let A := Localization.AtPrime J
  let B := A ⊗[R] S
  have : Module.Free A B := Module.free_of_flat_of_isLocalRing
  let φ : S →+* B := (Algebra.TensorProduct.includeRight : S →ₐ[R] B).toRingHom
  let Mmat : Matrix (Fin n) (Fin n) S := LinearMap.toMatrix' g
  let gB : Module.End B (Fin n → B) := Matrix.toLin' (φ.mapMatrix Mmat)
  let e : A ⊗[R] (Fin n → S) ≃ₗ[A] (Fin n → B) :=
    TensorProduct.piRight R A A (fun _ : Fin n ↦ S)
  have hconj0 : (e : A ⊗[R] (Fin n → S) →ₗ[A] (Fin n → B)) ∘ₗ
      (g.restrictScalars R).baseChange A =
      gB.restrictScalars A ∘ₗ (e : A ⊗[R] (Fin n → S) →ₗ[A] (Fin n → B)) := by
    ext j s i
    let v : Fin n → S := Pi.single j s
    have hgj : g v i = ∑ k, Mmat i k * v k :=
      congr_fun (show g v = Mmat.mulVec v from congr($((Matrix.toLin'_toMatrix' g).symm) v)) i
    change (1 : A) ⊗ₜ[R] g v i = ∑ k, ((1 : A) ⊗ₜ[R] Mmat i k) * ((1 : A) ⊗ₜ[R] v k)
    rw [hgj, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hconj : (e : A ⊗[R] (Fin n → S) →ₗ[A] (Fin n → B)) ∘ₗ
      (g.restrictScalars R).baseChange A ∘ₗ (e.symm : (Fin n → B) →ₗ[A] A ⊗[R] (Fin n → S)) =
      gB.restrictScalars A := by
    rw [← LinearMap.comp_assoc, hconj0, LinearMap.comp_assoc]; ext v i; simp
  have hdetB : gB.det = (1 : A) ⊗ₜ[R] g.det := by
    rw [LinearMap.det_toLin', ← RingHom.map_det, LinearMap.det_toMatrix']; rfl
  rw [map_sub, ← LinearMap.projectiveDet_baseChange A, ← LinearMap.projectiveDet_conj _ e,
    hconj, LinearMap.projectiveDet_eq_det, LinearMap.det_restrictScalars, hdetB,
    ← Algebra.projectiveNorm_eq_norm, Algebra.projectiveNorm_baseChange_tmul, sub_self]

private lemma projectiveNorm_projectiveNorm_aux {T : Type*} [CommRing T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] [Module.Finite S T] [Module.Projective S T]
    [Module.Finite R T] [Module.Projective R T] (t : T) :
    projectiveNorm R (projectiveNorm S t) = projectiveNorm R t := by
  rw [projectiveNorm_apply (R := S) t, projectiveNorm_apply (R := R) t]
  change projectiveNorm R (LinearMap.projectiveDet (Algebra.lmul S T t)) =
    LinearMap.projectiveDet ((Algebra.lmul S T t).restrictScalars R)
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective S T
  let g : Module.End S (Fin n → S) := σ ∘ₗ Algebra.lmul S T t ∘ₗ π + (1 - σ ∘ₗ π)
  rw [LinearMap.projectiveDet_eq_det_of_comp_eq_id π σ h,
    ← projectiveDet_restrictScalars_pi_aux R S g]
  obtain ⟨k, π', σ', -, -, h'⟩ := Module.Finite.exists_comp_eq_id_of_projective R (Fin n → S)
  have hcomp : (π.restrictScalars R ∘ₗ π') ∘ₗ (σ' ∘ₗ σ.restrictScalars R) = LinearMap.id := by
    ext x
    change π (π' (σ' (σ x))) = x
    rw [show π' (σ' (σ x)) = σ x from LinearMap.congr_fun h' (σ x)]
    exact LinearMap.congr_fun h x
  rw [LinearMap.projectiveDet_eq_det_of_comp_eq_id π' σ' h',
    LinearMap.projectiveDet_eq_det_of_comp_eq_id _ _ hcomp]
  congr 1
  ext x
  simp [g]
  abel

/-- **Tower transitivity of `PaperLib.Algebra.projectiveFractionNorm`** along $R \to S \to T$. -/
theorem projectiveFractionNorm_trans (T QT : Type*) [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Module.Finite S T] [Module.Projective S T]
    [CommRing QT] [Algebra T QT] [IsFractionRing T QT] :
    (projectiveFractionNorm R S QR QS).comp (projectiveFractionNorm S T QS QT) =
      @projectiveFractionNorm R T QR QT _ _ _
        (Module.Finite.trans S T) (Module.Projective.trans R S T) _ _ _ _ _ _ := by
  have : Module.Finite R T := Module.Finite.trans S T
  have : Module.Projective R T := Module.Projective.trans R S T
  exact (projectiveFractionNorm_unique R T QR QT _ fun t ↦ by
    simp [projectiveNorm_projectiveNorm_aux R S]).symm

end Projective

/-- Free-algebra comparison with `Algebra.fractionNorm`. -/
theorem projectiveFractionNorm_eq_fractionNorm (R S QR QS : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] [Module.Free R S]
    [CommRing QR] [Algebra R QR] [IsFractionRing R QR]
    [CommRing QS] [Algebra S QS] [IsFractionRing S QS] :
    projectiveFractionNorm R S QR QS = fractionNorm R S QR QS :=
  projectiveFractionNorm_unique R S QR QS _ fun x ↦ by simp [projectiveNorm_eq_norm]

end ProjectiveFractionNorm

/-- Concrete `[Nontrivial]` non-domain witness on $S = \mathbb{Z} \times \mathbb{Z}$ over
$\mathbb{Z}$ separating regular elements from zero divisors via
`PaperLib.Algebra.projectiveNorm_mem_nonZeroDivisors_iff`:
$(2, 3) \in (\mathbb{Z} \times \mathbb{Z})^0$ with $\mathrm{Nm}(2, 3) = 6 \in \mathbb{Z}^0$, while
$(2, 0) \notin (\mathbb{Z} \times \mathbb{Z})^0$ with $\mathrm{Nm}(2, 0) = 0 \notin \mathbb{Z}^0$.
-/
theorem projectiveNorm_intProd_regular_and_zeroDivisor :
    Algebra.projectiveCharpolyRev ℤ ((2 : ℤ), (3 : ℤ)) =
      (1 - Polynomial.C 2 * Polynomial.X) * (1 - Polynomial.C 3 * Polynomial.X) ∧
    Algebra.projectiveNorm ℤ ((2 : ℤ), (3 : ℤ)) = 6 ∧
    ((2 : ℤ), (3 : ℤ)) ∈ (ℤ × ℤ)⁰ ∧
    Algebra.projectiveNorm ℤ ((2 : ℤ), (0 : ℤ)) = 0 ∧
    ((2 : ℤ), (0 : ℤ)) ∉ (ℤ × ℤ)⁰ := by
  have hchar (a : ℤ) : Algebra.projectiveCharpolyRev ℤ a = 1 - Polynomial.C a * Polynomial.X := by
    rw [projectiveCharpolyRev_def,
      LinearMap.projectiveCharpolyRev_eq_charpolyRev (Basis.singleton Unit ℤ)]
    have hmat : LinearMap.toMatrix (Basis.singleton Unit ℤ) (Basis.singleton Unit ℤ)
        (Algebra.lmul ℤ ℤ a) = Matrix.diagonal (fun _ : Unit ↦ a) := by
      ext i j; simp [LinearMap.toMatrix_apply]
    rw [hmat, Matrix.charpolyRev_diagonal, Fintype.prod_unique]
  have hnorm (a b : ℤ) : Algebra.projectiveNorm ℤ (a, b) = a * b := by
    have h1 := eval_one_projectiveCharpolyRev ℤ ((1 - a, 1 - b) : ℤ × ℤ)
    rw [show (1 : ℤ × ℤ) - (1 - a, 1 - b) = (a, b) by ext <;> simp] at h1
    rw [← h1, projectiveCharpolyRev_prod, eval_mul, hchar, hchar]
    simp
  refine ⟨by rw [projectiveCharpolyRev_prod, hchar, hchar], ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; norm_num
  · rw [← projectiveNorm_mem_nonZeroDivisors_iff (R := ℤ), hnorm, mem_nonZeroDivisors_iff_ne_zero]
    decide
  · rw [hnorm, mul_zero]
  · rw [← projectiveNorm_mem_nonZeroDivisors_iff (R := ℤ), hnorm, mul_zero]
    exact zero_notMem_nonZeroDivisors

end Algebra

end PaperLib

end
