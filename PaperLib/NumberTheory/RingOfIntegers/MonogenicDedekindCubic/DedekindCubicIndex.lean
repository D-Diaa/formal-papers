/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.NumberField.IndexForm.Basic
public import TauCeti.NumberTheory.NumberField.Monogenic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import TauCeti.NumberTheory.NumberField.Index.Cyclotomic
import TauCeti.NumberTheory.NumberField.WorkedExamples.Cubic23.Invariants
import TauCeti.NumberTheory.NumberField.WorkedExamples.DedekindCubic.Invariants
import TauCeti.NumberTheory.NumberField.WorkedExamples.DedekindCubic.PrimesOverTwo

/-!
# Reduced Index Forms, Cyclotomic Power Bases, Prime Splitting Obstructions, and Dedekind's Cubic

This module develops the algebraic index-form theory of monogenic rings of integers, establishes
the cyclotomic power basis and coprime discriminant compositum theorems, proves the prime
splitting common-index-divisor obstruction for reduced index forms, and applies it to Dedekind's
1878 non-monogenic cubic field $\mathbb{Q}(\theta)$ with $\theta^3 - \theta^2 - 2\theta - 8 = 0$.
All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.RingOfIntegers.reducedIndexFormPoly`: the reduced $(n - 1)$-variable
  index form polynomial $I_b^{\mathrm{red}} \in \mathbb{Z}[X_0, \ldots, X_{n-2}]$ attached to a
  $\mathbb{Z}$-basis $b = (b_0, \ldots, b_{n-1})$ of a commutative ring $O$, obtained by setting
  $X_0 \mapsto 0$ and $X_{j+1} \mapsto X_j$ in `PaperLib.NumberField.indexFormPoly b`.
* `PaperLib.NumberTheory.RingOfIntegers.dedekindCubicPoly`: Dedekind's defining cubic polynomial
  $X^3 - X^2 - 2X - 8 \in \mathbb{Z}[X]$.
* `PaperLib.NumberTheory.RingOfIntegers.dedekindCubicBasis`: the integral basis
  $(1, \theta, (\theta^2 - \theta)/2)$ of Dedekind's cubic field $\mathbb{Q}(\theta)$.

## Main results

* `PaperLib.NumberTheory.RingOfIntegers.isHomogeneous_reducedIndexFormPoly`,
  `PaperLib.NumberTheory.RingOfIntegers.discr_powerTuple_eq_reducedIndexFormPoly_sq_mul_discr`,
  `PaperLib.NumberTheory.RingOfIntegers.index_eq_natAbs_eval_reducedIndexFormPoly`,
  `PaperLib.NumberTheory.RingOfIntegers.isMonogenic_iff_exists_reducedIndexFormPoly_natAbs_eq_one`,
  `PaperLib.NumberTheory.RingOfIntegers.monogenicIndexForm_homogeneousDeg_nChoose2`: homogeneity
  of degree $n(n - 1)/2$, Hensel's discriminant factorization, the index identity, and the
  $|I_b^{\mathrm{red}}(y)| = 1$ monogenicity criterion.
* `PaperLib.NumberTheory.RingOfIntegers.cyclotomic_primePow_norm_zeta_sub_one`,
  `PaperLib.NumberTheory.RingOfIntegers.cyclotomic_coprime_discr_compositum`,
  `PaperLib.NumberTheory.RingOfIntegers.cyclotomicRingOfIntegers_zetaPowerBasis`: prime-power
  and composite norms of $\zeta_m - 1$, coprime discriminant compositum, and the explicit
  $\mathbb{Z}$-power basis $\mathcal{O}_K = \mathbb{Z}[\zeta_m]$ for every $m \ge 1$.
* `PaperLib.NumberTheory.RingOfIntegers.ncard_monicIrreduciblesOfDegree_one_zmod`,
  `PaperLib.NumberTheory.RingOfIntegers.primeSplitting_inertiaDeg_obstruction_not_monogenic`,
  `PaperLib.NumberTheory.RingOfIntegers.primeSplitting_degreeOne_obstruction_not_monogenic`: the
  Kummer--Dedekind prime-splitting obstruction forcing $p$ to be a common index divisor and to
  divide every value of $I_b^{\mathrm{red}}$.
* `PaperLib.NumberTheory.RingOfIntegers.reducedIndexFormPoly_eq_binaryCubic_of_dedekindBasis`,
  `PaperLib.NumberTheory.RingOfIntegers.dedekindCubic_x3SubX2Sub2XSub8_nonmonogenic`,
  `PaperLib.NumberTheory.RingOfIntegers.dedekindCubic_theta_index_and_exponent`: explicit binary
  cubic index form $2x_1^3 - x_1^2 x_2 - x_1 x_2^2 - 2x_2^3$, complete splitting of $2$ into
  $3 > 2$ primes of residue degree $1$, common index divisor $2$, and non-monogenicity of
  Dedekind's cubic field.
* `PaperLib.NumberTheory.RingOfIntegers.exists_nonmonogenic_dedekindCubicField`,
  `PaperLib.NumberTheory.RingOfIntegers.isMonogenic_cyclotomicField_fifteen`,
  `PaperLib.NumberTheory.RingOfIntegers.exists_monogenic_cubic23Field`: concrete existence and
  monogenicity/non-monogenicity witnesses.

## References

* R. Dedekind, *Über den Zusammenhang zwischen der Theorie der Ideale und der Theorie der
  höheren Kongruenzen*, Abh. Königl. Ges. Wiss. Göttingen **23** (1878), 1–23.
* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), Springer,
  doi:10.1007/978-3-662-02945-9.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Springer,
  doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, 3rd ed., Springer, 2004,
  doi:10.1007/978-3-662-07001-7, ISBN 978-3-642-06010-6.
* I. Gaál, *Diophantine Equations and Power Integral Bases*, Springer, 2019,
  doi:10.1007/978-3-030-23865-0, ISBN 978-3-030-23864-3.

## Tags

monogenic number field, index form, common index divisor, Dedekind cubic, cyclotomic power basis
-/

public section

open Matrix Module NumberField Polynomial
open scoped NumberField

namespace PaperLib.NumberTheory.RingOfIntegers

/-! ### 1. Reduced `(n - 1)`-Variable Index Form & Monogenicity Equivalence -/

section ReducedIndexForm

private lemma isHomogeneous_reducedVarSubst (n : ℕ) (i : Fin n) :
    (if h : (i : ℕ) = 0 then (0 : MvPolynomial (Fin (n - 1)) ℤ)
      else MvPolynomial.X ⟨(i : ℕ) - 1, by omega⟩).IsHomogeneous 1 := by
  split_ifs
  · exact MvPolynomial.isHomogeneous_zero (Fin (n - 1)) ℤ 1
  · exact MvPolynomial.isHomogeneous_X ℤ _

variable {O : Type*} [CommRing O]

/-- The **reduced $(n - 1)$-variable index form polynomial** attached to a $\mathbb{Z}$-basis
`b : Module.Basis (Fin n) ℤ O`, obtained by setting `X 0 ↦ 0` and `X (j + 1) ↦ X j` in
`PaperLib.NumberField.indexFormPoly b`. -/
noncomputable def reducedIndexFormPoly {n : ℕ} (b : Module.Basis (Fin n) ℤ O) :
    MvPolynomial (Fin (n - 1)) ℤ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i : Fin n ↦
      if h : (i : ℕ) = 0 then 0 else MvPolynomial.X ⟨(i : ℕ) - 1, by omega⟩)
    (PaperLib.NumberField.indexFormPoly b)

/-- Definitional unfolding of `reducedIndexFormPoly`. -/
theorem reducedIndexFormPoly_def {n : ℕ} (b : Module.Basis (Fin n) ℤ O) :
    reducedIndexFormPoly b =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun i : Fin n ↦
          if h : (i : ℕ) = 0 then 0 else MvPolynomial.X ⟨(i : ℕ) - 1, by omega⟩)
        (PaperLib.NumberField.indexFormPoly b) := by
  rw [reducedIndexFormPoly]

/-- Evaluating `reducedIndexFormPoly b` at `y : Fin (n - 1) → ℤ` equals
`PaperLib.NumberField.indexForm b` at the zero-padded vector `(0, y 0, ..., y (n - 2))`. -/
@[simp, grind =]
theorem eval_reducedIndexFormPoly {n : ℕ} (b : Module.Basis (Fin n) ℤ O)
    (y : Fin (n - 1) → ℤ) :
    MvPolynomial.eval y (reducedIndexFormPoly b) =
      PaperLib.NumberField.indexForm b
        (fun i : Fin n ↦ if h : (i : ℕ) = 0 then 0 else y ⟨(i : ℕ) - 1, by omega⟩) := by
  rw [reducedIndexFormPoly_def, MvPolynomial.eval_eval₂]
  have hring : (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id ℤ := by
    ext
    simp
  have hfun :
      (fun i : Fin n ↦ MvPolynomial.eval y
        (if h : (i : ℕ) = 0 then (0 : MvPolynomial (Fin (n - 1)) ℤ)
         else MvPolynomial.X ⟨(i : ℕ) - 1, by omega⟩)) =
      fun i : Fin n ↦ if h : (i : ℕ) = 0 then 0 else y ⟨(i : ℕ) - 1, by omega⟩ := by
    ext i
    split_ifs <;> simp
  rw [hring, hfun]
  exact PaperLib.NumberField.eval_indexFormPoly b _

/-- `reducedIndexFormPoly b` is a homogeneous polynomial of degree `n * (n - 1) / 2`. -/
theorem isHomogeneous_reducedIndexFormPoly {n : ℕ} (b : Module.Basis (Fin n) ℤ O) :
    (reducedIndexFormPoly b).IsHomogeneous (n * (n - 1) / 2) := by
  rw [reducedIndexFormPoly_def]
  simpa only [one_mul] using
    (PaperLib.NumberField.isHomogeneous_indexFormPoly b).eval₂
      MvPolynomial.C
      (fun i : Fin n ↦
        if h : (i : ℕ) = 0 then (0 : MvPolynomial (Fin (n - 1)) ℤ)
        else MvPolynomial.X ⟨(i : ℕ) - 1, by omega⟩)
      (fun r ↦ MvPolynomial.isHomogeneous_C (Fin (n - 1)) r)
      (isHomogeneous_reducedVarSubst n)

/-- Scaling input coordinates by `t : ℤ` scales `MvPolynomial.eval y (reducedIndexFormPoly b)`
by `t ^ (n * (n - 1) / 2)`. -/
theorem eval_smul_reducedIndexFormPoly {n : ℕ} (b : Module.Basis (Fin n) ℤ O) (t : ℤ)
    (y : Fin (n - 1) → ℤ) :
    MvPolynomial.eval (t • y) (reducedIndexFormPoly b) =
      t ^ (n * (n - 1) / 2) * MvPolynomial.eval y (reducedIndexFormPoly b) :=
  (isHomogeneous_reducedIndexFormPoly b).eval_smul t y

/-- When `b 0 = 1`, evaluating `reducedIndexFormPoly b` at `(x 1, ..., x (n - 1))` equals the full
index form `PaperLib.NumberField.indexForm b x`. -/
theorem eval_reducedIndexFormPoly_eq_indexForm {n : ℕ} [NeZero n]
    (b : Module.Basis (Fin n) ℤ O) (hb0 : b 0 = 1) (x : Fin n → ℤ) :
    MvPolynomial.eval (fun j : Fin (n - 1) ↦ x ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩)
        (reducedIndexFormPoly b) =
      PaperLib.NumberField.indexForm b x := by
  rw [eval_reducedIndexFormPoly]
  have hvec :
      (fun i : Fin n ↦ if h : (i : ℕ) = 0 then 0 else
        x ⟨((⟨(i : ℕ) - 1, by omega⟩ : Fin (n - 1)) : ℕ) + 1,
          Nat.add_lt_of_lt_sub (Fin.isLt _)⟩) =
        Function.update x 0 0 := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp
    · have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      have hidx : (⟨((⟨(i : ℕ) - 1, by omega⟩ : Fin (n - 1)) : ℕ) + 1,
          Nat.add_lt_of_lt_sub (Fin.isLt _)⟩ : Fin n) = i := by
        ext; simp only; omega
      simp [hi, hi0, hidx]
  have hupd : Function.update x 0 0 = Function.update x 0 (x 0 + (-x 0)) := by
    simp
  rw [hvec, hupd, PaperLib.NumberField.indexForm_add_intCast b hb0]

/-- When `b 0 = 1` on a `Fin (m + 1)` basis, evaluating `reducedIndexFormPoly b` at
`fun j ↦ x j.succ` equals `PaperLib.NumberField.indexForm b x`. -/
@[simp]
theorem eval_reducedIndexFormPoly_succ {m : ℕ} (b : Module.Basis (Fin (m + 1)) ℤ O)
    (hb0 : b 0 = 1) (x : Fin (m + 1) → ℤ) :
    MvPolynomial.eval (fun j : Fin m ↦ x j.succ) (reducedIndexFormPoly b) =
      PaperLib.NumberField.indexForm b x := by
  have hfn : (fun j : Fin m ↦ x j.succ) =
      fun j : Fin ((m + 1) - 1) ↦ x ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := rfl
  rw [hfn]
  exact eval_reducedIndexFormPoly_eq_indexForm b hb0 x

end ReducedIndexForm

section MonogenicIndexForm

variable {K : Type*} [Field K] [NumberField K]

/-- **Discriminant identity for `reducedIndexFormPoly`**: for any normalized integral basis
`b : Module.Basis (Fin n) ℤ (𝓞 K)` with `b 0 = 1` and any `α : 𝓞 K`, the discriminant of the
power tuple `(1, α, ..., α^{n-1})` equals `(I_b^{red}(y))^2 · d_K`. -/
theorem discr_powerTuple_eq_reducedIndexFormPoly_sq_mul_discr {n : ℕ} [NeZero n]
    (b : Module.Basis (Fin n) ℤ (𝓞 K)) (hb0 : b 0 = 1) (α : 𝓞 K) :
    Algebra.discr ℤ (PaperLib.NumberField.powerTuple n α) =
      (MvPolynomial.eval
          (fun j : Fin (n - 1) ↦ b.repr α ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩)
          (reducedIndexFormPoly b)) ^ 2 *
        NumberField.discr K := by
  have hrepr : ∑ i : Fin n, b.repr α i • b i = α := b.sum_repr α
  rw [eval_reducedIndexFormPoly_eq_indexForm b hb0 (fun i ↦ b.repr α i)]
  have hdiscr := PaperLib.NumberField.discr_powerTuple_eq_indexForm_sq_mul_discr
    b (fun i ↦ b.repr α i)
  rw [hrepr, NumberField.discr_eq_discr K b] at hdiscr
  exact hdiscr

/-- **Discriminant identity for an arbitrary reduced coordinate vector**: for any
`y : Fin (n - 1) → ℤ` and `a₀ : ℤ`, setting `α = a₀ • 1 + ∑ j, y j • b (j + 1)`, the discriminant
`powerTuple n α` is `(MvPolynomial.eval y (reducedIndexFormPoly b))^2 * NumberField.discr K`. -/
theorem discr_powerTuple_sum_eq_reducedIndexFormPoly_sq_mul_discr {n : ℕ} [NeZero n]
    (b : Module.Basis (Fin n) ℤ (𝓞 K)) (hb0 : b 0 = 1) (a₀ : ℤ) (y : Fin (n - 1) → ℤ) :
    Algebra.discr ℤ
        (PaperLib.NumberField.powerTuple n
          (a₀ • (1 : 𝓞 K) +
            ∑ j : Fin (n - 1), y j • b ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩)) =
      (MvPolynomial.eval y (reducedIndexFormPoly b)) ^ 2 * NumberField.discr K := by
  let x : Fin n → ℤ := fun i ↦ if h : (i : ℕ) = 0 then a₀ else y ⟨(i : ℕ) - 1, by omega⟩
  have hxsum : ∑ i : Fin n, x i • b i =
      a₀ • (1 : 𝓞 K) +
        ∑ j : Fin (n - 1), y j • b ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
    congr 1
    · simp [x, hb0]
    · refine Finset.sum_bij (fun i hi ↦ (⟨(i : ℕ) - 1, by
        have h0 : (i : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hlt := i.isLt
        omega⟩ : Fin (n - 1)))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : (i₁ : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
        have h2 : (i₂ : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
        have hv := congrArg Fin.val heq
        dsimp only at hv
        ext
        omega
      · intro j _
        refine ⟨⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩, ?_, by ext; simp⟩
        rw [Finset.mem_erase]
        refine ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
        have hv := congrArg Fin.val heq
        simp only [Fin.val_zero] at hv
        omega
      · intro i hi
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have hival : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hsub : (i : ℕ) - 1 < n - 1 := by
          have := i.isLt
          omega
        have hidx : (⟨(i : ℕ) - 1 + 1, Nat.add_lt_of_lt_sub hsub⟩ : Fin n) = i := by
          ext; simp only; omega
        simp [x, hi0, hidx]
  have heval : MvPolynomial.eval y (reducedIndexFormPoly b) =
    PaperLib.NumberField.indexForm b x := by
    have hy : y = fun j : Fin (n - 1) ↦ x ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩ := by
      ext j
      simp [x]
    rw [hy, eval_reducedIndexFormPoly_eq_indexForm b hb0 x]
  rw [← hxsum, heval, PaperLib.NumberField.discr_powerTuple_eq_indexForm_sq_mul_discr b x,
    NumberField.discr_eq_discr K b]

/-- **Index identity for `reducedIndexFormPoly`**: for any normalized integral basis `b` with
`b 0 = 1` and any `θ : IntegralPrimitiveElement K`, `θ.index` equals the absolute value of
`reducedIndexFormPoly b` evaluated at the non-constant basis coordinates of `θ`. -/
theorem index_eq_natAbs_eval_reducedIndexFormPoly {n : ℕ} [NeZero n]
    (b : Module.Basis (Fin n) ℤ (𝓞 K)) (hb0 : b 0 = 1)
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) :
    θ.index =
      (MvPolynomial.eval
          (fun j : Fin (n - 1) ↦ b.repr θ.1 ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩)
          (reducedIndexFormPoly b)).natAbs := by
  rw [eval_reducedIndexFormPoly_eq_indexForm b hb0 (fun i ↦ b.repr θ.1 i)]
  exact (PaperLib.NumberField.natAbs_indexForm_eq_index b θ).symm

/-- **Index-form solvability characterization of monogenicity**: a number field `K` is monogenic
if and only if the reduced `(n - 1)`-variable index form `reducedIndexFormPoly b` takes value
`±1` at some integer vector `y : Fin (n - 1) → ℤ`. -/
theorem isMonogenic_iff_exists_reducedIndexFormPoly_natAbs_eq_one {n : ℕ} [NeZero n]
    (b : Module.Basis (Fin n) ℤ (𝓞 K)) (hb0 : b 0 = 1) :
    TauCeti.NumberField.IsMonogenic K ↔
      ∃ y : Fin (n - 1) → ℤ, (MvPolynomial.eval y (reducedIndexFormPoly b)).natAbs = 1 := by
  constructor
  · intro hmono
    rw [TauCeti.NumberField.isMonogenic_iff_exists_index_eq_one] at hmono
    obtain ⟨θ, hθ⟩ := hmono
    refine ⟨fun j : Fin (n - 1) ↦ b.repr θ.1 ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩, ?_⟩
    rw [← index_eq_natAbs_eval_reducedIndexFormPoly b hb0 θ, hθ]
  · rintro ⟨y, hy⟩
    let x : Fin n → ℤ := fun i ↦ if h : (i : ℕ) = 0 then 0 else y ⟨(i : ℕ) - 1, by omega⟩
    let α : 𝓞 K := ∑ i : Fin n, x i • b i
    have hdet : b.det (PaperLib.NumberField.powerTuple n α) =
        MvPolynomial.eval y (reducedIndexFormPoly b) := by
      rw [eval_reducedIndexFormPoly]
      exact (PaperLib.NumberField.indexForm_def b x).symm
    have hunit : IsUnit (b.det (PaperLib.NumberField.powerTuple n α)) := by
      rw [hdet]
      exact Int.isUnit_iff_natAbs_eq.mpr hy
    have hspan :
        Submodule.span ℤ (Set.range (PaperLib.NumberField.powerTuple n α)) = ⊤ :=
      (b.is_basis_iff_det.mpr hunit).2
    have hle :
        Submodule.span ℤ (Set.range (PaperLib.NumberField.powerTuple n α)) ≤
          Subalgebra.toSubmodule (Algebra.adjoin ℤ ({α} : Set (𝓞 K))) := by
      refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k ↦ ?_)
      rw [PaperLib.NumberField.powerTuple_apply]
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton α)) (k : ℕ)
    rw [TauCeti.NumberField.isMonogenic_def]
    refine ⟨α, ?_⟩
    rw [eq_top_iff]
    intro z _
    exact hle (hspan ▸ Submodule.mem_top)

/-- **Master theorem for the reduced `(n - 1)`-variable index form**: for any rank-`(m + 1)`
normalized integral basis `b` of `𝓞 K` (`b 0 = 1`),
1. `reducedIndexFormPoly b` is homogeneous of degree `(m + 1) * m / 2`;
2. it matches `PaperLib.NumberField.indexForm b` without translation dependence;
3. `Algebra.discr ℤ (powerTuple (m + 1) α)` factors as `(I_b^{red}(y))^2 * d_K`;
4. `θ.index = (MvPolynomial.eval (fun j ↦ b.repr θ.1 j.succ) (reducedIndexFormPoly b)).natAbs`;
5. `K` is monogenic if and only if `|I_b^{red}(y)| = 1` has a solution `y : Fin m → ℤ`. -/
theorem monogenicIndexForm_homogeneousDeg_nChoose2 {m : ℕ}
    (b : Module.Basis (Fin (m + 1)) ℤ (𝓞 K)) (hb0 : b 0 = 1) :
    (reducedIndexFormPoly b).IsHomogeneous ((m + 1) * m / 2) ∧
      (∀ x : Fin (m + 1) → ℤ,
        MvPolynomial.eval (fun j : Fin m ↦ x j.succ) (reducedIndexFormPoly b) =
          PaperLib.NumberField.indexForm b x) ∧
      (∀ α : 𝓞 K,
        Algebra.discr ℤ (PaperLib.NumberField.powerTuple (m + 1) α) =
          (MvPolynomial.eval (fun j : Fin m ↦ b.repr α j.succ)
            (reducedIndexFormPoly b)) ^ 2 * NumberField.discr K) ∧
      (∀ θ : TauCeti.NumberField.IntegralPrimitiveElement K,
        θ.index =
          (MvPolynomial.eval (fun j : Fin m ↦ b.repr θ.1 j.succ)
            (reducedIndexFormPoly b)).natAbs) ∧
      (TauCeti.NumberField.IsMonogenic K ↔
        ∃ y : Fin m → ℤ, (MvPolynomial.eval y (reducedIndexFormPoly b)).natAbs = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_sub_cancel] using isHomogeneous_reducedIndexFormPoly b
  · intro x
    exact eval_reducedIndexFormPoly_succ b hb0 x
  · intro α
    exact discr_powerTuple_eq_reducedIndexFormPoly_sq_mul_discr b hb0 α
  · intro θ
    exact index_eq_natAbs_eval_reducedIndexFormPoly b hb0 θ
  · exact isMonogenic_iff_exists_reducedIndexFormPoly_natAbs_eq_one b hb0

end MonogenicIndexForm

/-! ### 2. Cyclotomic Fields, Power Basis, Prime-Power Norm & Coprime Compositum -/

section Cyclotomic

/-- For a composite modulus `m > 2` that is not a prime power, `Algebra.norm ℤ (hζ.toInteger - 1)
= 1`. -/
theorem cyclotomic_norm_zeta_sub_one_not_primePow (m : ℕ) (hm2 : 2 < m) (hnot : ¬ IsPrimePow m)
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) :
    have : NeZero m := NeZero.of_gt hm2
    Algebra.norm ℤ (hζ.toInteger - 1) = 1 := by
  have hno : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ m := by
    intro p hp k hpk
    rcases k with _ | k
    · simp at hpk
      omega
    · apply hnot
      rw [← hpk]
      exact hp.isPrimePow.pow (Nat.succ_ne_zero k)
  exact hζ.norm_toInteger_sub_one_eq_one hm2 hno

/-- **Prime-power and composite norms of `ζ_m - 1`**:
1. For an odd prime power `m = p ^ (k + 1)` (`p ≠ 2`), `Algebra.norm ℤ (hζ.toInteger - 1) = p`.
2. For `m = 2 ^ (k + 2)`, `Algebra.norm ℤ (hζ.toInteger - 1) = 2`.
3. For `m = 2`, `Algebra.norm ℤ (hζ.toInteger - 1) = -2`.
4. For `m > 2` not a prime power, `Algebra.norm ℤ (hζ.toInteger - 1) = 1`. -/
theorem cyclotomic_primePow_norm_zeta_sub_one :
    (∀ (p k : ℕ) [Fact p.Prime] (_hp2 : p ≠ 2) (K : Type*) [Field K] [CharZero K]
        [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] {ζ : K}
        (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))),
        Algebra.norm ℤ (hζ.toInteger - 1) = (p : ℤ)) ∧
      (∀ (k : ℕ) (K : Type*) [Field K] [CharZero K]
        [IsCyclotomicExtension {2 ^ (k + 2)} ℚ K] {ζ : K}
        (hζ : IsPrimitiveRoot ζ (2 ^ (k + 2))),
        Algebra.norm ℤ (hζ.toInteger - 1) = 2) ∧
      (∀ (K : Type*) [Field K] [CharZero K] [IsCyclotomicExtension {2} ℚ K] {ζ : K}
        (hζ : IsPrimitiveRoot ζ 2),
        Algebra.norm ℤ (hζ.toInteger - 1) = -2) ∧
      (∀ (m : ℕ) (_hm2 : 2 < m) (_hnot : ¬ IsPrimePow m) (K : Type*) [Field K] [CharZero K]
        [IsCyclotomicExtension {m} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m),
        have : NeZero m := NeZero.of_gt _hm2
        Algebra.norm ℤ (hζ.toInteger - 1) = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p k _ hp2 K _ _ _ ζ hζ
    exact hζ.norm_toInteger_sub_one_of_prime_ne_two hp2
  · intro k K _ _ _ ζ hζ
    exact hζ.norm_toInteger_sub_one_of_eq_two_pow
  · intro K _ _ _ ζ hζ
    exact hζ.norm_toInteger_sub_one_of_eq_two
  · intro m hm2 hnot K _ _ _ ζ hζ
    exact cyclotomic_norm_zeta_sub_one_not_primePow m hm2 hnot hζ

/-- For a prime power `p ^ (k + 1)`, the ideal `(ζ - 1)` has norm `p`, and
`Algebra.norm ℤ (hζ.toInteger - 1)` is associated to `p`. -/
theorem cyclotomic_associated_norm_zeta_sub_one (p k : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p ^ (k + 1)} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) :
    have : NumberField K := IsCyclotomicExtension.numberField {p ^ (k + 1)} ℚ K
    Associated (Algebra.norm ℤ (hζ.toInteger - 1)) (p : ℤ) := by
  have : NumberField K := IsCyclotomicExtension.numberField {p ^ (k + 1)} ℚ K
  exact IsCyclotomicExtension.Rat.associated_norm_zeta_sub_one p k hζ

private lemma adjoin_singleton_eq_top_compositum {K : Type*} [Field K] [NumberField K]
    (F₁ F₂ : IntermediateField ℚ K) {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {ζ₁ : F₁} (hζ₁ : IsPrimitiveRoot ζ₁ m₁) (h₁ : Algebra.adjoin ℤ {hζ₁.toInteger} = ⊤)
    {ζ₂ : F₂} (hζ₂ : IsPrimitiveRoot ζ₂ m₂) (h₂ : Algebra.adjoin ℤ {hζ₂.toInteger} = ⊤)
    (hm : m₁.Coprime m₂) (htop : F₁ ⊔ F₂ = ⊤) (hcpr : IsCoprime (NumberField.discr F₁)
      (NumberField.discr F₂)) (hdisj : F₁.LinearDisjoint F₂)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (m₁ * m₂)) :
    Algebra.adjoin ℤ {hζ.toInteger} = ⊤ := by
  have hζ₁' : IsPrimitiveRoot hζ₁.toInteger m₁ := hζ₁.toInteger_isPrimitiveRoot
  have hζ₁_top := hζ₁'.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F₁) (𝓞 K))
  have hζ₂' : IsPrimitiveRoot hζ₂.toInteger m₂ := hζ₂.toInteger_isPrimitiveRoot
  have hζ₂_top := hζ₂'.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F₂) (𝓞 K))
  rw [← IsDedekindDomain.adjoin_union_eq_top_of_isCoprime_differentialIdeal ℤ (𝓞 K) (𝓞 F₁)
    (𝓞 F₂) hdisj (by simp [← IntermediateField.sup_toSubalgebra_of_left, htop])
    (NumberField.isCoprime_differentIdeal_of_isCoprime_discr _ hcpr) h₁ h₂,
    Set.image_singleton, Set.image_singleton, Set.singleton_union]
  refine (IsPrimitiveRoot.adjoin_pair_eq ℤ hζ₁_top hζ₂_top (NeZero.ne _) (NeZero.ne _) ?_).symm
  rw [Nat.Coprime.lcm_eq_mul hm]
  exact hζ.toInteger_isPrimitiveRoot

/-- **Coprime discriminant compositum theorem**: for coprime `m₁, m₂ ≥ 1` (`m = m₁ * m₂`) and a
primitive `(m₁ * m₂)`-th root of unity `ζ` in `K`, the cyclotomic subfields `F₁ = ℚ⟮ζ ^ m₂⟯` and
`F₂ = ℚ⟮ζ ^ m₁⟯` satisfy:
1. `F₁ ⊔ F₂ = ⊤`;
2. `IsCoprime (NumberField.discr F₁) (NumberField.discr F₂)` and `F₁.LinearDisjoint F₂`;
3. `NumberField.discr K` equals the cyclotomic discriminant formula;
4. `Algebra.adjoin ℤ {hζ.toInteger} = ⊤` and `TauCeti.NumberField.IsMonogenic K` follow from the
   coprime compositum. -/
theorem cyclotomic_coprime_discr_compositum {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hm : m₁.Coprime m₂) {K : Type*} [Field K] [CharZero K]
    [hK : IsCyclotomicExtension {m₁ * m₂} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (m₁ * m₂)) :
    have : NumberField K := IsCyclotomicExtension.numberField {m₁ * m₂} ℚ K
    have : NumberField (IntermediateField.adjoin ℚ {ζ ^ m₂}) :=
      NumberField.of_intermediateField _
    have : NumberField (IntermediateField.adjoin ℚ {ζ ^ m₁}) :=
      NumberField.of_intermediateField _
    IntermediateField.adjoin ℚ {ζ ^ m₂} ⊔ IntermediateField.adjoin ℚ {ζ ^ m₁} = ⊤ ∧
      IsCoprime (NumberField.discr (IntermediateField.adjoin ℚ {ζ ^ m₂}))
        (NumberField.discr (IntermediateField.adjoin ℚ {ζ ^ m₁})) ∧
      (IntermediateField.adjoin ℚ {ζ ^ m₂}).LinearDisjoint
        (IntermediateField.adjoin ℚ {ζ ^ m₁}) ∧
      NumberField.discr K =
        (-1) ^ ((m₁ * m₂).totient / 2) *
          ((m₁ * m₂) ^ (m₁ * m₂).totient /
            ∏ p ∈ (m₁ * m₂).primeFactors, p ^ ((m₁ * m₂).totient / (p - 1))) ∧
      Algebra.adjoin ℤ {hζ.toInteger} = ⊤ ∧
      TauCeti.NumberField.IsMonogenic K := by
  have : NumberField K := IsCyclotomicExtension.numberField {m₁ * m₂} ℚ K
  have : NumberField (IntermediateField.adjoin ℚ {ζ ^ m₂}) :=
    NumberField.of_intermediateField _
  have : NumberField (IntermediateField.adjoin ℚ {ζ ^ m₁}) :=
    NumberField.of_intermediateField _
  have hζ₁ : IsPrimitiveRoot (ζ ^ m₂) m₁ :=
    hζ.pow (NeZero.pos _) (a := m₂) (b := m₁) (by rw [mul_comm])
  have hcyc₁ : IsCyclotomicExtension {m₁} ℚ (IntermediateField.adjoin ℚ {ζ ^ m₂}) :=
    hζ₁.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hζ₂ : IsPrimitiveRoot (ζ ^ m₁) m₂ :=
    hζ.pow (NeZero.pos _) (a := m₁) (b := m₂) rfl
  have hcyc₂ : IsCyclotomicExtension {m₂} ℚ (IntermediateField.adjoin ℚ {ζ ^ m₁}) :=
    hζ₂.intermediateField_adjoin_isCyclotomicExtension ℚ
  have htop : IntermediateField.adjoin ℚ {ζ ^ m₂} ⊔ IntermediateField.adjoin ℚ {ζ ^ m₁} = ⊤ := by
    have : IsCyclotomicExtension {m₁ * m₂} ℚ (⊤ : IntermediateField ℚ K) :=
      hK.equiv _ _ _ IntermediateField.topEquiv.symm
    have : IsCyclotomicExtension {m₁ * m₂} ℚ
        ↥(IntermediateField.adjoin ℚ {ζ ^ m₂} ⊔ IntermediateField.adjoin ℚ {ζ ^ m₁}) := by
      rw [← Nat.Coprime.lcm_eq_mul hm]
      exact IntermediateField.isCyclotomicExtension_lcm_sup ℚ K m₁ m₂
        (IntermediateField.adjoin ℚ {ζ ^ m₂}) (IntermediateField.adjoin ℚ {ζ ^ m₁})
    exact IntermediateField.isCyclotomicExtension_eq {m₁ * m₂} ℚ K _ _
  have hcpr : IsCoprime (NumberField.discr (IntermediateField.adjoin ℚ {ζ ^ m₂}))
      (NumberField.discr (IntermediateField.adjoin ℚ {ζ ^ m₁})) := by
    rw [Int.isCoprime_iff_nat_coprime,
      IsCyclotomicExtension.Rat.natAbs_discr m₁ (IntermediateField.adjoin ℚ {ζ ^ m₂}),
      IsCyclotomicExtension.Rat.natAbs_discr m₂ (IntermediateField.adjoin ℚ {ζ ^ m₁})]
    refine Nat.Coprime.coprime_div_left ?_ (Nat.prod_primeFactors_pow_totient_ediv_dvd _)
    refine Nat.Coprime.coprime_div_right ?_ (Nat.prod_primeFactors_pow_totient_ediv_dvd _)
    exact Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ hm)
  have hdisj : (IntermediateField.adjoin ℚ {ζ ^ m₂}).LinearDisjoint
      (IntermediateField.adjoin ℚ {ζ ^ m₁}) := by
    have : IsGalois ℚ (IntermediateField.adjoin ℚ {ζ ^ m₂}) :=
      IsCyclotomicExtension.isGalois {m₁} ℚ _
    exact NumberField.linearDisjoint_of_isGalois_isCoprime_discr _ _ _ hcpr
  have hdiscr : NumberField.discr K =
      (-1) ^ ((m₁ * m₂).totient / 2) *
        ((m₁ * m₂) ^ (m₁ * m₂).totient /
          ∏ p ∈ (m₁ * m₂).primeFactors, p ^ ((m₁ * m₂).totient / (p - 1))) :=
    IsCyclotomicExtension.Rat.discr (m₁ * m₂) K
  have hζ₁' : IsPrimitiveRoot (IntermediateField.AdjoinSimple.gen ℚ (ζ ^ m₂)) m₁ :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ₁
  have hζ₂' : IsPrimitiveRoot (IntermediateField.AdjoinSimple.gen ℚ (ζ ^ m₁)) m₂ :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ₂
  have hadj : Algebra.adjoin ℤ {hζ.toInteger} = ⊤ :=
    adjoin_singleton_eq_top_compositum (IntermediateField.adjoin ℚ {ζ ^ m₂})
      (IntermediateField.adjoin ℚ {ζ ^ m₁}) hζ₁'
      (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ₁') hζ₂'
      (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ₂') hm htop hcpr hdisj hζ
  exact ⟨htop, hcpr, hdisj, hdiscr, hadj,
    TauCeti.NumberField.isMonogenic_def.mpr ⟨hζ.toInteger, hadj⟩⟩

/-- **Cyclotomic ring-of-integers power basis theorem**: for any `m ≥ 1`, any `m`-th cyclotomic
extension `K / ℚ`, and any primitive `m`-th root of unity `ζ : K`,
1. `hζ.integralPowerBasis` is an explicit `PowerBasis ℤ (𝓞 K)` with generator `hζ.toInteger`
   and dimension `m.totient`;
2. `Algebra.adjoin ℤ {hζ.toInteger} = ⊤`;
3. `TauCeti.NumberField.IsMonogenic K`;
4. the integral primitive element `hζ.toInteger` has index `1`. -/
theorem cyclotomicRingOfIntegers_zetaPowerBasis (m : ℕ) [NeZero m]
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    have : NumberField K := IsCyclotomicExtension.numberField {m} ℚ K
    hζ.integralPowerBasis.gen = hζ.toInteger ∧
      hζ.integralPowerBasis.dim = m.totient ∧
      Algebra.adjoin ℤ {hζ.toInteger} = ⊤ ∧
      TauCeti.NumberField.IsMonogenic K ∧
      TauCeti.NumberField.IntegralPrimitiveElement.index
        ⟨hζ.toInteger, IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ⟩ = 1 := by
  have : NumberField K := IsCyclotomicExtension.numberField {m} ℚ K
  refine ⟨hζ.integralPowerBasis_gen, hζ.integralPowerBasis_dim,
    IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ,
    TauCeti.NumberField.isMonogenic_of_isCyclotomicExtension m, ?_⟩
  let θ₀ : TauCeti.NumberField.IntegralPrimitiveElement K :=
    ⟨hζ.toInteger, IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ⟩
  have hsub : θ₀.adjoin = hζ.integralPrimitiveElement.adjoin := by
    rw [TauCeti.NumberField.IntegralPrimitiveElement.adjoin_def,
      TauCeti.NumberField.IntegralPrimitiveElement.adjoin_def,
      hζ.coe_integralPrimitiveElement]
  change θ₀.index = 1
  rw [TauCeti.NumberField.IntegralPrimitiveElement.index_def, hsub,
    ← TauCeti.NumberField.IntegralPrimitiveElement.index_def]
  exact hζ.integralPrimitiveElement_index

end Cyclotomic

/-! ### 3. Prime Splitting Obstruction & Common Index Divisors -/

section PrimeSplittingObstruction

/-- Over `ZMod p`, there are exactly `p` monic irreducible polynomials of degree `1`. -/
theorem ncard_monicIrreduciblesOfDegree_one_zmod (p : ℕ) [Fact p.Prime] :
    (Polynomial.monicIrreduciblesOfDegree (ZMod p) 1).ncard = p := by
  rw [Polynomial.ncard_monicIrreduciblesOfDegree_one, Nat.card_zmod]

private lemma adjoin_rat_eq_top_of_indexForm_ne_zero
    {K : Type*} [Field K] [NumberField K] {n : ℕ} (b : Module.Basis (Fin n) ℤ (𝓞 K))
    (x : Fin n → ℤ) (hne : PaperLib.NumberField.indexForm b x ≠ 0) :
    Algebra.adjoin ℚ {((∑ i : Fin n, x i • b i : 𝓞 K) : K)} = ⊤ := by
  let α : 𝓞 K := ∑ i : Fin n, x i • b i
  -- Step 1: Invert the rational change-of-basis matrix from `b` to `(1, α, ..., α^{n-1})`.
  let M : Matrix (Fin n) (Fin n) ℚ :=
    (b.toMatrix (PaperLib.NumberField.powerTuple n α)).map (algebraMap ℤ ℚ)
  have hMdet : M.det ≠ 0 := by
    dsimp only [M]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,
      ← PaperLib.NumberField.indexForm_eq_det_toMatrix]
    exact Int.cast_ne_zero.mpr hne
  obtain ⟨N, hNM⟩ := isUnit_iff_exists_inv.mp
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hMdet))
  have hpow_eq : ∀ k : Fin n,
      ((PaperLib.NumberField.powerTuple n α k : 𝓞 K) : K) = ∑ i : Fin n, M i k • (b i : K) := by
    intro k
    have hsum : PaperLib.NumberField.powerTuple n α k =
        ∑ i : Fin n, b.toMatrix (PaperLib.NumberField.powerTuple n α) i k • b i := by
      conv_lhs => rw [← b.sum_repr (PaperLib.NumberField.powerTuple n α k)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Module.Basis.toMatrix_apply]
    have hcoe := congrArg (algebraMap (𝓞 K) K) hsum
    simpa [M, map_sum, map_zsmul, Algebra.smul_def] using hcoe
  -- Step 2: Express every basis element `b i` in `ℚ(α)`.
  have hb_in_adj : ∀ i : Fin n, (b i : K) ∈ Algebra.adjoin ℚ ({(α : K)} : Set K) := by
    intro i
    have hcol : (b i : K) = ∑ k : Fin n, N k i • ((α : K) ^ (k : ℕ)) := by
      have h1 : ∑ k : Fin n, N k i • ((α : K) ^ (k : ℕ)) =
          ∑ k : Fin n, N k i • ∑ j : Fin n, M j k • (b j : K) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk := hpow_eq k
        simp only [PaperLib.NumberField.powerTuple_apply, map_pow,
          NumberField.RingOfIntegers.coe_eq_algebraMap] at hk ⊢
        rw [hk]
      have hdelta : ∀ j : Fin n, (∑ k : Fin n, (N k i * M j k)) = if j = i then 1 else 0 := by
        intro j
        have hij := congrFun (congrFun hNM j) i
        simp only [Matrix.mul_apply, Matrix.one_apply] at hij
        simpa [mul_comm] using hij
      symm
      calc
        ∑ k : Fin n, N k i • ((α : K) ^ (k : ℕ))
            = ∑ k : Fin n, N k i • ∑ j : Fin n, M j k • (b j : K) := h1
        _ = ∑ j : Fin n, ∑ k : Fin n, (N k i * M j k) • (b j : K) := by
              simp_rw [Finset.smul_sum, smul_smul]
              exact Finset.sum_comm
        _ = ∑ j : Fin n, (∑ k : Fin n, (N k i * M j k)) • (b j : K) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.sum_smul]
        _ = ∑ j : Fin n, (if j = i then (1 : ℚ) else 0) • (b j : K) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hdelta j]
        _ = (b i : K) := by simp
    rw [hcol]
    refine Subalgebra.sum_mem _ fun k _ ↦ Subalgebra.smul_mem _ ?_ _
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton (α : K))) (k : ℕ)
  -- Step 3: Clear denominators from arbitrary `z : K` into `𝓞 K` to conclude `ℚ(α) = K`.
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨y, ⟨_, ⟨m, hm0, rfl⟩⟩⟩, hzm⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 K) (nonZeroDivisors ℤ)) z
  have hm_ne : m ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hm0
  have hmK_ne : (m : K) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
  have hz_eq : z = (m : ℚ)⁻¹ • (y : K) := by
    have hmul : z * (m : K) = (y : K) := by
      simpa [NumberField.RingOfIntegers.coe_eq_algebraMap,
        IsScalarTower.algebraMap_eq ℤ (𝓞 K) K] using hzm
    rw [Algebra.smul_def, map_inv₀, map_intCast, eq_inv_mul_iff_mul_eq₀ hmK_ne, mul_comm]
    exact hmul
  have hy_mem : (y : K) ∈ Algebra.adjoin ℚ ({(α : K)} : Set K) := by
    have hy_sum : y = ∑ i : Fin n, b.repr y i • b i := (b.sum_repr y).symm
    have hyK : (y : K) = ∑ i : Fin n, (b.repr y i : ℚ) • (b i : K) := by
      conv_lhs => rw [hy_sum]
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Algebra.smul_def]
    rw [hyK]
    exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ (hb_in_adj i) _
  rw [hz_eq]
  exact Subalgebra.smul_mem _ hy_mem _

private lemma dvd_eval_reducedIndexFormPoly_of_isCommonIndexDivisor
    {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (hcid : TauCeti.NumberField.IsCommonIndexDivisor p K)
    {n : ℕ} (b : Module.Basis (Fin n) ℤ (𝓞 K))
    (y : Fin (n - 1) → ℤ) :
    (p : ℤ) ∣ MvPolynomial.eval y (reducedIndexFormPoly b) := by
  let x : Fin n → ℤ := fun i ↦ if h : (i : ℕ) = 0 then 0 else y ⟨(i : ℕ) - 1, by omega⟩
  let α : 𝓞 K := ∑ i : Fin n, x i • b i
  rw [eval_reducedIndexFormPoly b y]
  by_cases hgen : Algebra.adjoin ℚ {(α : K)} = ⊤
  · let θ : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨α, hgen⟩
    have hxrepr : (fun i : Fin n ↦ b.repr α i) = x := by
      ext i
      rw [show α = ∑ j : Fin n, x j • b j from rfl, map_sum, Finset.sum_apply']
      simp_rw [map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    have hidx : (PaperLib.NumberField.indexForm b x).natAbs = θ.index := by
      rw [← hxrepr]
      exact PaperLib.NumberField.natAbs_indexForm_eq_index b θ
    exact Int.natCast_dvd.mpr (hidx ▸ hcid.dvd_index θ)
  · have hzero : PaperLib.NumberField.indexForm b x = 0 := by
      by_contra hne
      exact hgen (adjoin_rat_eq_top_of_indexForm_ne_zero b x hne)
    rw [hzero]
    exact dvd_zero _

/-- **General inertia-degree prime splitting obstruction**: if a prime `p` has strictly more primes
above `p` of residue degree `d` in `K` than monic irreducible polynomials of degree `d` over `𝔽_p`,
then:
1. `p` is a common index divisor of `K`;
2. `K` is not monogenic;
3. for any normalized integral basis `b` of `𝓞 K` (`b 0 = 1`), `p` divides every integer value
   `MvPolynomial.eval y (reducedIndexFormPoly b)`. -/
theorem primeSplitting_inertiaDeg_obstruction_not_monogenic
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] {d : ℕ}
    (hlt : (Polynomial.monicIrreduciblesOfDegree (ZMod p) d).ncard <
      (TauCeti.NumberField.primesOverOfInertiaDeg K p d).ncard) :
    TauCeti.NumberField.IsCommonIndexDivisor p K ∧
      ¬ TauCeti.NumberField.IsMonogenic K ∧
      (∀ {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) ℤ (𝓞 K)), b 0 = 1 →
        ∀ y : Fin (n - 1) → ℤ, (p : ℤ) ∣ MvPolynomial.eval y (reducedIndexFormPoly b)) := by
  have hcid : TauCeti.NumberField.IsCommonIndexDivisor p K :=
    TauCeti.NumberField.isCommonIndexDivisor_of_ncard_lt_ncard p hlt
  have hnot : ¬ TauCeti.NumberField.IsMonogenic K :=
    hcid.not_isMonogenic (Fact.out : p.Prime).ne_one
  refine ⟨hcid, hnot, fun b _ y ↦ ?_⟩
  exact dvd_eval_reducedIndexFormPoly_of_isCommonIndexDivisor hcid b y

/-- **Degree-one prime splitting obstruction**: since `(monicIrreduciblesOfDegree (ZMod p) 1).ncard
= p`, having strictly more than `p` primes of residue degree `1` above `p` in `K` forces:
1. `(Polynomial.monicIrreduciblesOfDegree (ZMod p) 1).ncard = p`;
2. `TauCeti.NumberField.IsCommonIndexDivisor p K`;
3. `¬ TauCeti.NumberField.IsMonogenic K`;
4. `(p : ℤ) ∣ MvPolynomial.eval y (reducedIndexFormPoly b)` for every `y` and every normalized
   integral basis `b` (`b 0 = 1`). -/
theorem primeSplitting_degreeOne_obstruction_not_monogenic
    {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (hlt : p < (TauCeti.NumberField.primesOverOfInertiaDeg K p 1).ncard) :
    (Polynomial.monicIrreduciblesOfDegree (ZMod p) 1).ncard = p ∧
      TauCeti.NumberField.IsCommonIndexDivisor p K ∧
      ¬ TauCeti.NumberField.IsMonogenic K ∧
      (∀ {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) ℤ (𝓞 K)), b 0 = 1 →
        ∀ y : Fin (n - 1) → ℤ, (p : ℤ) ∣ MvPolynomial.eval y (reducedIndexFormPoly b)) := by
  have hcard : (Polynomial.monicIrreduciblesOfDegree (ZMod p) 1).ncard = p :=
    ncard_monicIrreduciblesOfDegree_one_zmod p
  have hlt' : (Polynomial.monicIrreduciblesOfDegree (ZMod p) 1).ncard <
      (TauCeti.NumberField.primesOverOfInertiaDeg K p 1).ncard := by
    rwa [hcard]
  obtain ⟨hcid, hnot, hdvd⟩ := primeSplitting_inertiaDeg_obstruction_not_monogenic p hlt'
  exact ⟨hcard, hcid, hnot, hdvd⟩

end PrimeSplittingObstruction

/-! ### 4. Dedekind's 1878 Non-Monogenic Cubic Field and Concrete Witnesses -/

section DedekindCubic

/-- Dedekind's defining cubic polynomial `X^3 - X^2 - 2X - 8 ∈ ℤ[X]`. -/
@[expose] noncomputable def dedekindCubicPoly : ℤ[X] :=
  Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - Polynomial.C 8

/-- Definitional unfolding of `dedekindCubicPoly`. -/
theorem dedekindCubicPoly_def :
    dedekindCubicPoly =
      Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - Polynomial.C 8 :=
  rfl

/-- `dedekindCubicPoly` is monic. -/
theorem dedekindCubicPoly_monic : dedekindCubicPoly.Monic := by
  rw [dedekindCubicPoly_def]
  monicity!

/-- `dedekindCubicPoly` has degree `3`. -/
theorem dedekindCubicPoly_natDegree : dedekindCubicPoly.natDegree = 3 := by
  rw [dedekindCubicPoly_def]
  compute_degree <;> norm_num

/-- The polynomial discriminant of `dedekindCubicPoly` is `-2012 = 2^2 * (-503)`. -/
theorem dedekindCubicPoly_discr : dedekindCubicPoly.discr = -2012 := by
  rw [dedekindCubicPoly_def]
  exact TauCeti.NumberField.dedekindCubic_discr_polynomial

/-- `X^3 - X^2 - 2X - 8` has no integer roots (checked via divisibility of `8`). -/
theorem dedekindCubicPoly_eval_ne_zero (m : ℤ) : dedekindCubicPoly.eval m ≠ 0 := by
  intro hm
  have hev : m ^ 3 - m ^ 2 - 2 * m - 8 = 0 := by
    simpa [dedekindCubicPoly_def] using hm
  have hdvd : m ∣ 8 := ⟨m ^ 2 - m - 2, by linear_combination -hev⟩
  have hnat : m.natAbs ∣ 8 := Int.natAbs_dvd_natAbs.mpr hdvd
  have hmem : m.natAbs ∈ Nat.divisors 8 := Nat.mem_divisors.mpr ⟨hnat, by norm_num⟩
  have hdiv : m.natAbs = 1 ∨ m.natAbs = 2 ∨ m.natAbs = 4 ∨ m.natAbs = 8 := by
    have h8 : Nat.divisors 8 = {1, 2, 4, 8} := by decide
    rw [h8] at hmem
    simpa using hmem
  have hm_cases : m = 1 ∨ m = -1 ∨ m = 2 ∨ m = -2 ∨ m = 4 ∨ m = -4 ∨ m = 8 ∨ m = -8 := by
    omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hev

/-- By the Rational Root Theorem (`exists_integer_of_is_root_of_monic`), `dedekindCubicPoly` has
no rational roots. -/
theorem dedekindCubicPoly_rat_eval_ne_zero (q : ℚ) :
    (dedekindCubicPoly.map (algebraMap ℤ ℚ)).eval q ≠ 0 := by
  intro hq
  have haev : Polynomial.aeval q dedekindCubicPoly = 0 := by
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
  obtain ⟨m, rfl, _⟩ := exists_integer_of_is_root_of_monic dedekindCubicPoly_monic haev
  have hm : dedekindCubicPoly.eval m = 0 := by
    apply (algebraMap ℤ ℚ).injective_int
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using haev
  exact dedekindCubicPoly_eval_ne_zero m hm

/-- `dedekindCubicPoly` is irreducible over `ℚ`. -/
theorem irreducible_dedekindCubicPoly_map_rat :
    Irreducible (dedekindCubicPoly.map (algebraMap ℤ ℚ)) :=
  dedekindCubicPoly_monic.irreducible_map_of_natDegree_eq_three
    dedekindCubicPoly_natDegree dedekindCubicPoly_eval_ne_zero

/-- `dedekindCubicPoly` is irreducible in `ℤ[X]`. -/
theorem irreducible_dedekindCubicPoly : Irreducible dedekindCubicPoly :=
  (dedekindCubicPoly_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mpr
    irreducible_dedekindCubicPoly_map_rat

/-- Any algebraic integer `θ : 𝓞 K` satisfying `θ^3 - θ^2 - 2θ - 8 = 0` has `minpoly ℤ θ =
dedekindCubicPoly`. -/
theorem minpoly_eq_dedekindCubicPoly {K : Type*} [Field K] [CharZero K] {θ : 𝓞 K}
    (hθ : θ ^ 3 - θ ^ 2 - 2 * θ - 8 = 0) :
    minpoly ℤ θ = dedekindCubicPoly := by
  have hroot : Polynomial.aeval (θ : K) (dedekindCubicPoly.map (algebraMap ℤ ℚ)) = 0 := by
    have hcoe := congrArg (algebraMap (𝓞 K) K) hθ
    simp only [map_sub, map_pow, map_mul, map_ofNat, map_zero] at hcoe
    simpa [dedekindCubicPoly_def, Polynomial.aeval_def] using hcoe
  have hminQ : minpoly ℚ (θ : K) = dedekindCubicPoly.map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic irreducible_dedekindCubicPoly_map_rat hroot
      (dedekindCubicPoly_monic.map _)).symm
  have hmap : (minpoly ℤ θ).map (algebraMap ℤ ℚ) = dedekindCubicPoly.map (algebraMap ℤ ℚ) := by
    rw [← NumberField.RingOfIntegers.minpoly_coe θ,
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe]
    exact hminQ
  exact Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ) hmap

/-- The integral basis `(1, θ, (θ^2 - θ)/2)` of Dedekind's cubic field. -/
noncomputable def dedekindCubicBasis {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = dedekindCubicPoly) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Module.Basis (Fin 3) ℤ (𝓞 K) :=
  TauCeti.NumberField.dedekindIntegralBasis (by simpa [dedekindCubicPoly_def] using hmin) hgen

/-- The `0`-th vector of `dedekindCubicBasis hmin hgen` is `1`. -/
@[simp]
theorem dedekindCubicBasis_zero {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = dedekindCubicPoly) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    dedekindCubicBasis hmin hgen 0 = 1 := by
  change TauCeti.NumberField.dedekindIntegralBasis _ hgen 0 = 1
  rw [TauCeti.NumberField.dedekindIntegralBasis_apply]
  rfl

/-- The `1`-st vector of `dedekindCubicBasis hmin hgen` is `θ`. -/
@[simp]
theorem dedekindCubicBasis_one {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = dedekindCubicPoly) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    dedekindCubicBasis hmin hgen 1 = θ := by
  change TauCeti.NumberField.dedekindIntegralBasis _ hgen 1 = θ
  rw [TauCeti.NumberField.dedekindIntegralBasis_apply]
  rfl

/-- The `2`-nd vector `β` of `dedekindCubicBasis hmin hgen` satisfies `2 * β = θ^2 - θ`. -/
theorem two_mul_dedekindCubicBasis_two {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = dedekindCubicPoly) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    2 * dedekindCubicBasis hmin hgen 2 = θ ^ 2 - θ := by
  change 2 * TauCeti.NumberField.dedekindIntegralBasis _ hgen 2 = θ ^ 2 - θ
  rw [TauCeti.NumberField.dedekindIntegralBasis_apply]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hsq := TauCeti.NumberField.dedekindCubic_theta_sq
    (TauCeti.NumberField.dedekindCubic_relation (by simpa [dedekindCubicPoly_def] using hmin))
  linear_combination -hsq

/-- Inside `K`, the `2`-nd vector of `dedekindCubicBasis hmin hgen` equals `(θ^2 - θ) / 2`. -/
theorem coe_dedekindCubicBasis_two {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = dedekindCubicPoly) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ((dedekindCubicBasis hmin hgen 2 : 𝓞 K) : K) = ((θ : K) ^ 2 - θ) / 2 := by
  change ((TauCeti.NumberField.dedekindIntegralBasis _ hgen 2 : 𝓞 K) : K) = _
  rw [TauCeti.NumberField.dedekindIntegralBasis_apply]
  simp [TauCeti.NumberField.coe_dedekindBeta]

/-- Pointwise evaluation of `dedekindCubicBasis hmin hgen` across `Fin 3`. -/
theorem dedekindCubicBasis_apply {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = dedekindCubicPoly) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (i : Fin 3) :
    dedekindCubicBasis hmin hgen i = ![1, θ, dedekindCubicBasis hmin hgen 2] i := by
  fin_cases i
  · exact dedekindCubicBasis_zero hmin hgen
  · exact dedekindCubicBasis_one hmin hgen
  · rfl

/-- For ANY integral basis `b` of `𝓞 K` matching `(1, θ, (θ^2 - θ)/2)`, its reduced binary cubic
index form polynomial is `2 X₀^3 - X₀^2 X₁ - X₀ X₁^2 - 2 X₁^3`. -/
theorem reducedIndexFormPoly_eq_binaryCubic_of_dedekindBasis
    {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = dedekindCubicPoly)
    (b : Module.Basis (Fin 3) ℤ (𝓞 K))
    (hb0 : b 0 = 1) (hb1 : b 1 = θ) (hb2 : 2 * b 2 = θ ^ 2 - θ) :
    reducedIndexFormPoly b =
      MvPolynomial.C 2 * MvPolynomial.X 0 ^ 3 -
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
        MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 -
        MvPolynomial.C 2 * MvPolynomial.X 1 ^ 3 := by
  have hrel : θ ^ 3 - θ ^ 2 - 2 * θ - 8 = 0 :=
    TauCeti.NumberField.dedekindCubic_relation (by simpa [dedekindCubicPoly_def] using hmin)
  have hb2_eq : b 2 = TauCeti.NumberField.dedekindBeta hrel := by
    apply NumberField.RingOfIntegers.ext
    have h2 : (2 : K) * (b 2 : K) = (θ : K) ^ 2 - θ := by
      simpa [NumberField.RingOfIntegers.coe_eq_algebraMap, map_ofNat] using
        congrArg (algebraMap (𝓞 K) K) hb2
    rw [TauCeti.NumberField.coe_dedekindBeta]
    linear_combination (1 / 2 : K) * h2
  have hb11 : b 1 * b 1 = (0 : ℤ) • b 0 + (1 : ℤ) • b 1 + (2 : ℤ) • b 2 := by
    rw [hb1, hb2_eq, ← pow_two, TauCeti.NumberField.dedekindCubic_theta_sq hrel]
    simp [zsmul_eq_mul]
  have hb12 : b 1 * b 2 = (4 : ℤ) • b 0 + (1 : ℤ) • b 1 + (0 : ℤ) • b 2 := by
    rw [hb0, hb1, hb2_eq, TauCeti.NumberField.dedekindCubic_theta_mul_beta hrel]
    simp [zsmul_eq_mul]
    ring
  have hb22 : b 2 * b 2 = (-2 : ℤ) • b 0 + (2 : ℤ) • b 1 + (1 : ℤ) • b 2 := by
    rw [hb0, hb1, hb2_eq, ← pow_two, TauCeti.NumberField.dedekindCubic_beta_sq hrel]
    simp [zsmul_eq_mul]
    ring
  have hrepr : ∀ (c₀ c₁ c₂ : ℤ) (k : Fin 3),
      b.repr (c₀ • b 0 + c₁ • b 1 + c₂ • b 2) k = ![c₀, c₁, c₂] k := by
    intro c₀ c₁ c₂ k
    rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul]
    fin_cases k <;> simp
  refine MvPolynomial.funext fun y ↦ ?_
  have hy : y = fun j : Fin 2 ↦ (![0, y 0, y 1] : Fin 3 → ℤ) j.succ := by
    ext j
    fin_cases j <;> simp
  conv_lhs => rw [hy]
  rw [eval_reducedIndexFormPoly_succ b hb0 ![0, y 0, y 1]]
  have hbin := PaperLib.NumberField.indexForm_cubic_eq_binaryCubic b hb0 0 (y 0) (y 1)
  rw [hb11, hb12, hb22, hrepr 0 1 2 1, hrepr 0 1 2 2,
    hrepr 4 1 0 1, hrepr 4 1 0 2, hrepr (-2) 2 1 1, hrepr (-2) 2 1 2] at hbin
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hbin
  rw [hbin]
  simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  ring

/-- The reduced index form of `dedekindCubicBasis hmin hgen` is
`2 X₀^3 - X₀^2 X₁ - X₀ X₁^2 - 2 X₁^3`. -/
theorem reducedIndexFormPoly_dedekindCubicBasis
    {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = dedekindCubicPoly) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    reducedIndexFormPoly (dedekindCubicBasis hmin hgen) =
      MvPolynomial.C 2 * MvPolynomial.X 0 ^ 3 -
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
        MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 -
        MvPolynomial.C 2 * MvPolynomial.X 1 ^ 3 :=
  reducedIndexFormPoly_eq_binaryCubic_of_dedekindBasis hmin (dedekindCubicBasis hmin hgen)
    (dedekindCubicBasis_zero hmin hgen) (dedekindCubicBasis_one hmin hgen)
    (two_mul_dedekindCubicBasis_two hmin hgen)

/-- Every integer value of Dedekind's binary cubic index form `2x₁³ - x₁²x₂ - x₁x₂² - 2x₂³` is
even, because `x₁ x₂ (x₁ + x₂)` is always divisible by `2`. -/
theorem two_dvd_dedekindCubic_binaryIndexForm (x₁ x₂ : ℤ) :
    (2 : ℤ) ∣ 2 * x₁ ^ 3 - x₁ ^ 2 * x₂ - x₁ * x₂ ^ 2 - 2 * x₂ ^ 3 := by
  have hdecomp :
      2 * x₁ ^ 3 - x₁ ^ 2 * x₂ - x₁ * x₂ ^ 2 - 2 * x₂ ^ 3 =
        2 * (x₁ ^ 3 - x₂ ^ 3) - x₁ * x₂ * (x₁ + x₂) := by ring
  rw [hdecomp]
  refine dvd_sub (dvd_mul_right 2 _) ?_
  rcases Int.even_or_odd' x₁ with ⟨a, rfl | rfl⟩ <;>
    rcases Int.even_or_odd' x₂ with ⟨b, rfl | rfl⟩
  · exact ⟨2 * a * b * (2 * a + 2 * b), by ring⟩
  · exact ⟨a * (2 * b + 1) * (2 * a + 2 * b + 1), by ring⟩
  · exact ⟨(2 * a + 1) * b * (2 * a + 2 * b + 1), by ring⟩
  · exact ⟨(2 * a + 1) * (2 * b + 1) * (a + b + 1), by ring⟩

/-- **Dedekind's 1878 non-monogenic cubic theorem**: for any number field `K` generated by a root
`θ : 𝓞 K` of `X^3 - X^2 - 2X - 8`,
1. `NumberField.discr K = -503`;
2. the reduced index form of `dedekindCubicBasis hmin hgen` is
   `2 X₀^3 - X₀^2 X₁ - X₀ X₁^2 - 2 X₁^3`, taking only even values on `ℤ²`;
3. `2` splits completely into `3 > 2` primes of residue degree `1`;
4. `2` is a common index divisor of `K`;
5. `K` is not monogenic (`∀ α : 𝓞 K, Algebra.adjoin ℤ {α} ≠ ⊤`). -/
theorem dedekindCubic_x3SubX2Sub2XSub8_nonmonogenic
    {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = dedekindCubicPoly) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    NumberField.discr K = -503 ∧
      reducedIndexFormPoly (dedekindCubicBasis hmin hgen) =
        MvPolynomial.C 2 * MvPolynomial.X 0 ^ 3 -
          MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
          MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 -
          MvPolynomial.C 2 * MvPolynomial.X 1 ^ 3 ∧
      (∀ x₁ x₂ : ℤ, (2 : ℤ) ∣ 2 * x₁ ^ 3 - x₁ ^ 2 * x₂ - x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) ∧
      (TauCeti.NumberField.primesOverOfInertiaDeg K 2 1).ncard = 3 ∧
      TauCeti.NumberField.IsCommonIndexDivisor 2 K ∧
      ¬ TauCeti.NumberField.IsMonogenic K ∧
      (∀ α : 𝓞 K, Algebra.adjoin ℤ {α} ≠ ⊤) := by
  have hmin' : minpoly ℤ θ = Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X -
      Polynomial.C 8 := by
    simpa [dedekindCubicPoly_def] using hmin
  have hdiscr : NumberField.discr K = -503 :=
    TauCeti.NumberField.dedekindCubic_discr_eq_neg_five_hundred_three hmin' hgen
  have hform := reducedIndexFormPoly_dedekindCubicBasis hmin hgen
  have hsplit : (TauCeti.NumberField.primesOverOfInertiaDeg K 2 1).ncard = 3 := by
    have huniv : TauCeti.NumberField.primesOverOfInertiaDeg K 2 1 = Set.univ := by
      ext ⟨P, hP⟩
      simp only [TauCeti.NumberField.mem_primesOverOfInertiaDeg_iff, Set.mem_univ, iff_true]
      rw [Nat.cast_ofNat] at hP
      exact (TauCeti.NumberField.dedekindCubic_ramificationIdx_eq_one_and_inertiaDeg_eq_one
        hmin' hgen hP).2
    rw [huniv, Set.ncard_univ, Nat.card_coe_set_eq, Nat.cast_ofNat,
      TauCeti.NumberField.dedekindCubic_ncard_primesOver_two_eq_finrank hmin' hgen,
      TauCeti.NumberField.dedekindCubic_finrank_eq_three hmin' hgen]
  have hcid : TauCeti.NumberField.IsCommonIndexDivisor 2 K :=
    TauCeti.NumberField.dedekindCubic_isCommonIndexDivisor_two hmin' hgen
  have hnot : ¬ TauCeti.NumberField.IsMonogenic K :=
    TauCeti.NumberField.dedekindCubic_not_isMonogenic hmin' hgen
  have hno_gen : ∀ α : 𝓞 K, Algebra.adjoin ℤ {α} ≠ ⊤ := by
    intro α hadj
    exact hnot (TauCeti.NumberField.isMonogenic_def.mpr ⟨α, hadj⟩)
  exact ⟨hdiscr, hform, two_dvd_dedekindCubic_binaryIndexForm, hsplit, hcid, hnot, hno_gen⟩

/-- In Dedekind's cubic field, the generating root `θ` has index `2` (`disc(minpoly ℤ θ) = -2012 =
2^2 * (-503)`), and `2` divides the conductor exponent of every integral primitive element. -/
theorem dedekindCubic_theta_index_and_exponent
    {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = dedekindCubicPoly) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    TauCeti.NumberField.IntegralPrimitiveElement.index ⟨θ, hgen⟩ = 2 ∧
      ((minpoly ℤ θ).discr = 2 ^ 2 * NumberField.discr K) ∧
      (∀ α : TauCeti.NumberField.IntegralPrimitiveElement K,
        2 ∣ NumberField.RingOfIntegers.exponent α.1) := by
  have hmin' : minpoly ℤ θ = Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X -
      Polynomial.C 8 := by
    simpa [dedekindCubicPoly_def] using hmin
  let t : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨θ, hgen⟩
  have hidx : t.index = 2 := TauCeti.NumberField.dedekindCubic_index_eq_two hmin' hgen
  have hdisc := t.discr_minpoly_eq_index_sq_mul_discr
  have hcid := TauCeti.NumberField.dedekindCubic_isCommonIndexDivisor_two hmin' hgen
  refine ⟨hidx, ?_, fun α ↦ ?_⟩
  · simpa [t, hidx] using hdisc
  · exact (TauCeti.NumberField.IntegralPrimitiveElement.dvd_index_iff_dvd_exponent α).mp
      (hcid.dvd_index α)

private lemma exists_numberField_of_monic_irreducible (f : ℤ[X]) (hf : f.Monic)
    (hirr : Irreducible (f.map (algebraMap ℤ ℚ))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      minpoly ℤ θ = f ∧ Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
  let p : ℚ[X] := f.map (algebraMap ℤ ℚ)
  have : Fact (Irreducible p) := ⟨hirr⟩
  let K : Type := AdjoinRoot p
  have hp_ne : p ≠ 0 := hirr.ne_zero
  have hpb : PowerBasis ℚ K := AdjoinRoot.powerBasis hp_ne
  have hfin : FiniteDimensional ℚ K := hpb.finite
  have hchar : CharZero K :=
    charZero_of_injective_algebraMap (RingHom.injective (algebraMap ℚ K))
  have : NumberField K := { to_charZero := hchar, to_finiteDimensional := hfin }
  have hint : IsIntegral ℤ (AdjoinRoot.root p) := by
    refine ⟨f, hf, ?_⟩
    rw [← Polynomial.aeval_def, AdjoinRoot.aeval_eq_of_algebra p f]
    change AdjoinRoot.mk p p = 0
    rw [AdjoinRoot.mk_self]
  let θ : 𝓞 K := ⟨AdjoinRoot.root p, hint⟩
  have hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
    have hpb_eq : (AdjoinRoot.powerBasis hp_ne).gen = AdjoinRoot.root p :=
      AdjoinRoot.powerBasis_gen hp_ne
    have hcoe : (θ : K) = AdjoinRoot.root p := rfl
    have hadj := (AdjoinRoot.powerBasis hp_ne).adjoin_gen_eq_top
    rwa [hpb_eq, ← hcoe] at hadj
  have hminQ : minpoly ℚ (θ : K) = p := by
    have hroot : Polynomial.aeval (θ : K) p = 0 :=
      (AdjoinRoot.aeval_eq p).trans AdjoinRoot.mk_self
    exact (minpoly.eq_of_irreducible_of_monic hirr hroot (hf.map _)).symm
  have hminZ : minpoly ℤ θ = f := by
    have hmap : (minpoly ℤ θ).map (algebraMap ℤ ℚ) = f.map (algebraMap ℤ ℚ) := by
      rw [← NumberField.RingOfIntegers.minpoly_coe θ,
        ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe]
      exact hminQ
    exact Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ) hmap
  exact ⟨K, inferInstance, inferInstance, θ, hminZ, hgen⟩

/-- **Unconditional concrete non-monogenic witness**: there exists an explicit cubic number field
(realized as `AdjoinRoot (dedekindCubicPoly.map (algebraMap ℤ ℚ))`) of discriminant `-503` in
which `2` is a common index divisor and `𝓞 K` is not monogenic. -/
theorem exists_nonmonogenic_dedekindCubicField :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      minpoly ℤ θ = dedekindCubicPoly ∧ Algebra.adjoin ℚ {(θ : K)} = ⊤ ∧
        NumberField.discr K = -503 ∧ TauCeti.NumberField.IsCommonIndexDivisor 2 K ∧
        ¬ TauCeti.NumberField.IsMonogenic K := by
  obtain ⟨K, _, _, θ, hmin, hgen⟩ := exists_numberField_of_monic_irreducible
    dedekindCubicPoly dedekindCubicPoly_monic irreducible_dedekindCubicPoly_map_rat
  obtain ⟨hdiscr, _, _, _, hcid, hnot, _⟩ :=
    dedekindCubic_x3SubX2Sub2XSub8_nonmonogenic hmin hgen
  exact ⟨K, inferInstance, inferInstance, θ, hmin, hgen, hdiscr, hcid, hnot⟩

/-- **Composite cyclotomic positive witness**: `CyclotomicField 15 ℚ` (coprime compositum of `3`
and `5`) is monogenic, and `Algebra.norm ℤ (ζ₁₅ - 1) = 1`. -/
theorem isMonogenic_cyclotomicField_fifteen :
    have : IsCyclotomicExtension {15} ℚ (CyclotomicField 15 ℚ) :=
      CyclotomicField.isCyclotomicExtension 15 ℚ
    TauCeti.NumberField.IsMonogenic (CyclotomicField 15 ℚ) ∧
      Algebra.norm ℤ
        ((IsCyclotomicExtension.zeta_spec 15 ℚ (CyclotomicField 15 ℚ)).toInteger - 1) = 1 := by
  have : IsCyclotomicExtension {15} ℚ (CyclotomicField 15 ℚ) :=
    CyclotomicField.isCyclotomicExtension 15 ℚ
  refine ⟨TauCeti.NumberField.isMonogenic_of_isCyclotomicExtension 15, ?_⟩
  have hnot : ¬ IsPrimePow 15 := by
    rintro ⟨p, k, hp, _, hpk⟩
    have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
    have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp').mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_three (hpk ▸ by norm_num : 3 ∣ p ^ k))).symm
    have hp5 : p = 5 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp').mp
      (Nat.Prime.dvd_of_dvd_pow (by decide) (hpk ▸ by norm_num : 5 ∣ p ^ k))).symm
    omega
  exact cyclotomic_norm_zeta_sub_one_not_primePow 15 (by norm_num) hnot
    (IsCyclotomicExtension.zeta_spec 15 ℚ (CyclotomicField 15 ℚ))

/-- **Monogenic non-cyclotomic cubic witness**: there exists a cubic field `K` generated by a root
`θ : 𝓞 K` of `X^3 - X^2 + 1` with `NumberField.discr K = -23` and
`TauCeti.NumberField.IsMonogenic K`. -/
theorem exists_monogenic_cubic23Field :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (θ : 𝓞 K),
      minpoly ℤ θ = Polynomial.X ^ 3 - Polynomial.X ^ 2 + 1 ∧
        Algebra.adjoin ℚ {(θ : K)} = ⊤ ∧ NumberField.discr K = -23 ∧
        TauCeti.NumberField.IsMonogenic K := by
  let f : ℤ[X] := Polynomial.X ^ 3 - Polynomial.X ^ 2 + 1
  have hf_mon : f.Monic := by
    dsimp [f]
    monicity!
  have hf_deg : f.natDegree = 3 := by
    dsimp [f]
    compute_degree <;> norm_num
  have hf_nroot : ∀ m : ℤ, f.eval m ≠ 0 := by
    intro m hm
    have hev : m ^ 3 - m ^ 2 + 1 = 0 := by
      simpa [f] using hm
    have hdvd : m ∣ 1 := ⟨-(m ^ 2 - m), by linear_combination hev⟩
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with rfl | rfl <;> norm_num at hev
  have hirr : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    hf_mon.irreducible_map_of_natDegree_eq_three hf_deg hf_nroot
  obtain ⟨K, _, _, θ, hmin, hgen⟩ := exists_numberField_of_monic_irreducible f hf_mon hirr
  exact ⟨K, inferInstance, inferInstance, θ, hmin, hgen,
    TauCeti.NumberField.Cubic23.discr_eq_neg_twenty_three hmin hgen,
    TauCeti.NumberField.Cubic23.isMonogenic hmin hgen⟩

end DedekindCubic

end PaperLib.NumberTheory.RingOfIntegers
