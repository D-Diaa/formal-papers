/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Duality.Exponents
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.RingTheory.Polynomial.HilbertPoly

import PaperLib.AlgebraicGeometry.ProjectiveSpace.Duality.SerreDuality
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-!
# Binomial and Hypersurface Hilbert Polynomials and Euler Characteristics on Projective Space

Building on `PaperLib.AlgebraicGeometry.ProjectiveSpace.Duality.Exponents`,
`PaperLib.AlgebraicGeometry.ProjectiveSpace.Duality.SerreDuality`, and
`PaperLib.AlgebraicGeometry.Cohomology.SerreDualityProjective`, this module develops:

1. The rational binomial Hilbert polynomial `PaperLib.AlgebraicGeometry.binomialHilbertPoly n` of
   projective $n$-space, its identification with `Polynomial.preHilbertPoly ℚ n 0` and
   `AlgebraicGeometry.projectiveHilbertPoly`, its degree, leading coefficient, nonnegative-integer
   binomial evaluation, canonical-window vanishing, and polynomial Serre reflection identity.
2. The hypersurface Hilbert polynomial `PaperLib.AlgebraicGeometry.hypersurfaceHilbertPoly n d`,
   its degree $n - 1$, leading coefficient $d / (n - 1)!$, and constant-term formula
   $Q_{n, d}(0) = 1 - (-1)^n \binom{d - 1}{n}$.
3. Over fields, cohomological Euler characteristic stabilization, two-term Laurent-cardinality
   reduction, Serre duality reflection, canonical-window vanishing, and exact agreement with
   `PaperLib.AlgebraicGeometry.binomialHilbertPoly` and
   `PaperLib.AlgebraicGeometry.hypersurfaceHilbertPoly` across all integer twists, together with a
   nontriviality and Serre duality theorem on $\mathbb{P}^1_R$ over any nontrivial commutative
   ring $R$.

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.binomialHilbertPoly`: the rational binomial Hilbert polynomial
  $P_n(T) = \frac{1}{n!} \prod_{j = 1}^n (T + j) \in \mathbb{Q}[T]$ of projective $n$-space.
* `PaperLib.AlgebraicGeometry.hypersurfaceHilbertPoly`: the degree-$d$ hypersurface Hilbert
  polynomial $Q_{n, d}(T) = P_n(T) - P_n(T - d) \in \mathbb{Q}[T]$.

## Main results

* `PaperLib.AlgebraicGeometry.binomialHilbertPoly_eq_preHilbertPoly`,
  `PaperLib.AlgebraicGeometry.binomialHilbertPoly_succ_eq_projectiveHilbertPoly`,
  `PaperLib.AlgebraicGeometry.leadingCoeff_binomialHilbertPoly`,
  `PaperLib.AlgebraicGeometry.binomialHilbertPoly_ne_zero`,
  `PaperLib.AlgebraicGeometry.degree_binomialHilbertPoly`,
  `PaperLib.AlgebraicGeometry.eval_natCast_binomialHilbertPoly`,
  `PaperLib.AlgebraicGeometry.eval_intCast_binomialHilbertPoly_eq_zero`,
  `PaperLib.AlgebraicGeometry.comp_neg_binomialHilbertPoly`,
  `PaperLib.AlgebraicGeometry.eval_neg_sub_one_binomialHilbertPoly`: algebraic identifications,
  invariants, evaluations, canonical-window roots, and Serre reflection for $P_n$.
* `PaperLib.AlgebraicGeometry.degree_hypersurfaceHilbertPoly`,
  `PaperLib.AlgebraicGeometry.leadingCoeff_hypersurfaceHilbertPoly`,
  `PaperLib.AlgebraicGeometry.eval_zero_hypersurfaceHilbertPoly`: degree, leading coefficient, and
  constant term of $Q_{n, d}$.
* `PaperLib.Module.Basis.eulerCharBelow_proj_eq_of_le`,
  `PaperLib.Module.Basis.eulerCharBelow_twistingSheaf_eq_of_le`,
  `PaperLib.Module.Basis.eulerCharBelow_twistingSheaf_eq_natCard`,
  `PaperLib.Module.Basis.eulerCharBelow_twistingSheaf_neg_sub_one_sub`,
  `PaperLib.Module.Basis.eulerCharBelow_twistingSheaf_eq_zero_of_mem_Icc`,
  `PaperLib.Module.Basis.eulerCharBelow_twistingSheaf_zero_of_pos`,
  `PaperLib.Module.Basis.eulerCharBelow_twistingSheaf_neg_sub_one`,
  `PaperLib.Module.Basis.eulerCharBelow_twistingSheaf_eq_eval_binomialHilbertPoly`,
  `PaperLib.Module.Basis.eval_hypersurfaceHilbertPoly_eq_eulerCharBelow_sub`: stabilization,
  Laurent-cardinality formula, Serre reflection, canonical-window vanishing, and Hilbert polynomial
  agreement for $\chi_{< n + 1}(\mathbb{P}_K(b), \mathcal{O}(m))$.
* `PaperLib.AlgebraicGeometry.nontrivial_serreDuality_projectiveLine`: nontriviality and Serre
  duality isomorphism for $H^0(\mathbb{P}^1_R, \mathcal{O}(0))$ and
  $H^1(\mathbb{P}^1_R, \mathcal{O}(-2))$ over any nontrivial commutative ring $R$.

## References

* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, New York-Heidelberg, Ch. I, §7; Ch. III, Theorem 5.1 and Exercise III.5.2,
  ISBN 0-387-90244-9, MR463157.
* [D. Eisenbud, *Commutative algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics 150,
  Springer, Chapter 19, §19.1, doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* [The Stacks Project Authors, *Stacks Project*][stacks-project], Lemma 30.8.1 (tag 01XS) and
  Lemma 30.4.2 (tag 01XD).

## Tags

Hilbert polynomial, projective space, hypersurface, Euler characteristic, Serre duality
-/

public section

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules
open _root_.TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped Polynomial

namespace PaperLib

universe u

/-! ### Part 1: Binomial Hilbert Polynomial and Hypersurface Hilbert Polynomial -/

namespace AlgebraicGeometry

/-- The rational binomial Hilbert polynomial
$P_n(T) = \frac{1}{n!} \prod_{j = 1}^n (T + j) \in \mathbb{Q}[T]$ of projective $n$-space. -/
def binomialHilbertPoly (n : ℕ) : ℚ[X] :=
  Polynomial.C ((n.factorial : ℚ)⁻¹) *
    ∏ j ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (j : ℚ))

/-- Unfolding equation for `PaperLib.AlgebraicGeometry.binomialHilbertPoly`. -/
theorem binomialHilbertPoly_def (n : ℕ) :
    binomialHilbertPoly n =
      Polynomial.C ((n.factorial : ℚ)⁻¹) *
        ∏ j ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (j : ℚ)) := by
  rw [binomialHilbertPoly]

/-- At $n = 0$, the binomial Hilbert polynomial is the constant polynomial $1$. -/
@[simp, grind =]
theorem binomialHilbertPoly_zero : binomialHilbertPoly 0 = 1 := by
  simp [binomialHilbertPoly]

private lemma ascPochhammer_comp_X_add_one (n : ℕ) :
    (ascPochhammer ℚ n).comp (Polynomial.X + 1) =
      ∏ j ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (j : ℚ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.mul_comp, ih,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.natCast_comp, Nat.cast_add,
      Nat.cast_one, map_add, map_natCast, map_one, add_assoc]
    congr 2
    rw [add_comm (1 : ℚ[X]) (n : ℚ[X])]

/-- `PaperLib.AlgebraicGeometry.binomialHilbertPoly n` agrees with
`Polynomial.preHilbertPoly ℚ n 0`. -/
theorem binomialHilbertPoly_eq_preHilbertPoly (n : ℕ) :
    binomialHilbertPoly n = Polynomial.preHilbertPoly ℚ n 0 := by
  rw [binomialHilbertPoly, Polynomial.preHilbertPoly, ← ascPochhammer_comp_X_add_one,
    Polynomial.smul_eq_C_mul]
  simp

/-- Compatibility bridge with `_root_.AlgebraicGeometry.projectiveHilbertPoly`: for every
`m : ℕ`, `binomialHilbertPoly (m + 1) = projectiveHilbertPoly m`. -/
theorem binomialHilbertPoly_succ_eq_projectiveHilbertPoly (m : ℕ) :
    binomialHilbertPoly (m + 1) = projectiveHilbertPoly m := by
  rw [binomialHilbertPoly_def, projectiveHilbertPoly_def, Polynomial.smul_eq_C_mul]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [add_comm (1 : ℚ) (j : ℚ)]

/-- Leading coefficient of `PaperLib.AlgebraicGeometry.binomialHilbertPoly n`:
$(n!)^{-1} \in \mathbb{Q}$. -/
@[simp, grind =]
theorem leadingCoeff_binomialHilbertPoly (n : ℕ) :
    (binomialHilbertPoly n).leadingCoeff = (n.factorial : ℚ)⁻¹ := by
  rw [binomialHilbertPoly_eq_preHilbertPoly, Polynomial.leadingCoeff_preHilbertPoly]

/-- `PaperLib.AlgebraicGeometry.binomialHilbertPoly n` is nonzero for every $n \in \mathbb{N}$. -/
theorem binomialHilbertPoly_ne_zero (n : ℕ) : binomialHilbertPoly n ≠ 0 := by
  rw [← Polynomial.leadingCoeff_ne_zero, leadingCoeff_binomialHilbertPoly]
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- Degree of `PaperLib.AlgebraicGeometry.binomialHilbertPoly n`: $\deg(P_n) = n$. -/
@[simp, grind =]
theorem degree_binomialHilbertPoly (n : ℕ) :
    (binomialHilbertPoly n).degree = (n : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (binomialHilbertPoly_ne_zero n),
    binomialHilbertPoly_eq_preHilbertPoly, Polynomial.natDegree_preHilbertPoly]

/-- Evaluation of `PaperLib.AlgebraicGeometry.binomialHilbertPoly n` at any $x \in \mathbb{Q}$. -/
@[simp, grind =]
theorem eval_binomialHilbertPoly (n : ℕ) (x : ℚ) :
    (binomialHilbertPoly n).eval x =
      (n.factorial : ℚ)⁻¹ * ∏ j ∈ Finset.Icc 1 n, (x + (j : ℚ)) := by
  simp [binomialHilbertPoly, Polynomial.eval_prod]

/-- On nonnegative integers $j \in \mathbb{N}$, $P_n(j) = \binom{j + n}{n}$. -/
theorem eval_natCast_binomialHilbertPoly (n j : ℕ) :
    (binomialHilbertPoly n).eval (j : ℚ) = ((j + n).choose n : ℚ) := by
  rw [binomialHilbertPoly_eq_preHilbertPoly,
    Polynomial.preHilbertPoly_eq_choose_add_sub ℚ n (Nat.zero_le _), Nat.sub_zero]

/-- Constant term of `PaperLib.AlgebraicGeometry.binomialHilbertPoly n`: $P_n(0) = 1$. -/
@[grind =]
theorem eval_zero_binomialHilbertPoly (n : ℕ) :
    (binomialHilbertPoly n).eval 0 = 1 := by
  simpa using eval_natCast_binomialHilbertPoly n 0

/-- Vanishing of $P_n(m)$ in the canonical integer window $-n \le m \le -1$. -/
theorem eval_intCast_binomialHilbertPoly_eq_zero {n : ℕ} {m : ℤ}
    (hm_lo : -(n : ℤ) ≤ m) (hm_hi : m ≤ -1) : (binomialHilbertPoly n).eval (m : ℚ) = 0 := by
  rw [eval_binomialHilbertPoly]
  have hk_nonneg : 0 ≤ -m := by omega
  lift -m to ℕ using hk_nonneg with k hk
  have hk_mem : k ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Icc]
    omega
  have hzero : (m : ℚ) + (k : ℚ) = 0 := by
    have hm_eq : m = -(k : ℤ) := by omega
    rw [hm_eq, Int.cast_neg, Int.cast_natCast, neg_add_cancel]
  rw [Finset.prod_eq_zero hk_mem hzero, mul_zero]

/-- Polynomial Serre reflection identity in $\mathbb{Q}[X]$:
$P_n(-X - (n + 1)) = (-1)^n \cdot P_n(X)$. -/
theorem comp_neg_binomialHilbertPoly (n : ℕ) :
    (binomialHilbertPoly n).comp (-Polynomial.X - Polynomial.C ((n : ℚ) + 1)) =
      (-1) ^ n • binomialHilbertPoly n := by
  have hcard : (Finset.Icc 1 n).card = n := by
    rw [Nat.card_Icc]
    omega
  have hprod :
      ∏ j ∈ Finset.Icc 1 n,
        ((-Polynomial.X - Polynomial.C ((n : ℚ) + 1)) + Polynomial.C (j : ℚ)) =
        (-1 : ℚ[X]) ^ n * ∏ j ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (j : ℚ)) := by
    have hneg :
        ∏ j ∈ Finset.Icc 1 n,
          ((-Polynomial.X - Polynomial.C ((n : ℚ) + 1)) + Polynomial.C (j : ℚ)) =
          ∏ j ∈ Finset.Icc 1 n, (-(Polynomial.X + Polynomial.C ((n + 1 - j : ℕ) : ℚ))) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hsub : ((n + 1 - j : ℕ) : ℚ) = (n : ℚ) + 1 - (j : ℚ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [hsub, map_sub, map_add, map_one]
      ring
    rw [hneg, Finset.prod_neg, hcard]
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc,
      Finset.prod_Ico_reflect (fun j ↦ Polynomial.X + Polynomial.C (j : ℚ)) 1
        (Nat.le_succ (n + 1))]
    simp [Finset.Ico_add_one_right_eq_Icc]
  rw [binomialHilbertPoly, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
  simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  rw [hprod, zsmul_eq_mul]
  push_cast
  ring

/-- Evaluation form of Serre reflection for `PaperLib.AlgebraicGeometry.binomialHilbertPoly n`
at any $x \in \mathbb{Q}$: $P_n(-n - 1 - x) = (-1)^n P_n(x)$. -/
theorem eval_neg_sub_one_binomialHilbertPoly (n : ℕ) (x : ℚ) :
    (binomialHilbertPoly n).eval (-(n : ℚ) - 1 - x) =
      (-1 : ℚ) ^ n * (binomialHilbertPoly n).eval x := by
  have h := congrArg (Polynomial.eval x) (comp_neg_binomialHilbertPoly n)
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_smul] at h
  have harg : -x - ((n : ℚ) + 1) = -(n : ℚ) - 1 - x := by ring
  rw [← harg, h, zsmul_eq_mul]
  push_cast
  rfl

/-- The Hilbert polynomial $Q_{n, d}(T) := P_n(T) - P_n(T - d) \in \mathbb{Q}[T]$ of a
degree-$d$ hypersurface in $\mathbb{P}^n$. -/
def hypersurfaceHilbertPoly (n d : ℕ) : ℚ[X] :=
  binomialHilbertPoly n - (binomialHilbertPoly n).comp (Polynomial.X - Polynomial.C (d : ℚ))

/-- Unfolding equation for `PaperLib.AlgebraicGeometry.hypersurfaceHilbertPoly`. -/
theorem hypersurfaceHilbertPoly_def (n d : ℕ) :
    hypersurfaceHilbertPoly n d =
      binomialHilbertPoly n -
        (binomialHilbertPoly n).comp (Polynomial.X - Polynomial.C (d : ℚ)) := by
  rw [hypersurfaceHilbertPoly]

/-- For degree $d = 0$, the hypersurface Hilbert polynomial vanishes identically. -/
@[simp, grind =]
theorem hypersurfaceHilbertPoly_zero_right (n : ℕ) :
    hypersurfaceHilbertPoly n 0 = 0 := by
  simp [hypersurfaceHilbertPoly]

/-- Evaluation of `PaperLib.AlgebraicGeometry.hypersurfaceHilbertPoly n d` at any
$x \in \mathbb{Q}$: $Q_{n, d}(x) = P_n(x) - P_n(x - d)$. -/
@[simp, grind =]
theorem eval_hypersurfaceHilbertPoly (n d : ℕ) (x : ℚ) :
    (hypersurfaceHilbertPoly n d).eval x =
      (binomialHilbertPoly n).eval x - (binomialHilbertPoly n).eval (x - (d : ℚ)) := by
  simp [hypersurfaceHilbertPoly]

private lemma hypersurfaceHilbertPoly_one (n : ℕ) :
    hypersurfaceHilbertPoly (n + 1) 1 = binomialHilbertPoly n := by
  have hshift :
      ∏ j ∈ Finset.Ico 2 (n + 2), (Polynomial.X - Polynomial.C 1 + Polynomial.C (j : ℚ)) =
        ∏ j ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (j : ℚ)) := by
    rw [Finset.prod_Ico_eq_prod_range, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.prod_Ico_eq_prod_range]
    simp only [Nat.add_sub_cancel, show n + 2 - 2 = n by omega]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_one, map_ofNat]
    ring
  rw [hypersurfaceHilbertPoly]
  have hcomp :
      (binomialHilbertPoly (n + 1)).comp (Polynomial.X - Polynomial.C (1 : ℚ)) =
        Polynomial.C (((n + 1).factorial : ℚ)⁻¹) *
          (Polynomial.X * ∏ j ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (j : ℚ))) := by
    rw [binomialHilbertPoly, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp,
      ← Finset.Ico_add_one_right_eq_Icc]
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [show n + 1 + 1 = n + 2 by omega,
      Finset.prod_eq_prod_Ico_succ_bot (by omega : 1 < n + 2), Nat.cast_one, sub_add_cancel,
      hshift]
  have hleft :
      binomialHilbertPoly (n + 1) =
        Polynomial.C (((n + 1).factorial : ℚ)⁻¹) *
          ((∏ j ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (j : ℚ))) *
            (Polynomial.X + Polynomial.C ((n + 1 : ℕ) : ℚ))) := by
    rw [binomialHilbertPoly, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
  rw [Nat.cast_one, hcomp, hleft, binomialHilbertPoly]
  have hfac : (((n + 1).factorial : ℚ)⁻¹) * ((n + 1 : ℕ) : ℚ) = (n.factorial : ℚ)⁻¹ := by
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hne, mul_one]
  calc
    Polynomial.C (((n + 1).factorial : ℚ)⁻¹) *
        ((∏ j ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (j : ℚ))) *
          (Polynomial.X + Polynomial.C ((n + 1 : ℕ) : ℚ))) -
      Polynomial.C (((n + 1).factorial : ℚ)⁻¹) *
        (Polynomial.X * ∏ j ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (j : ℚ)))
      = (Polynomial.C (((n + 1).factorial : ℚ)⁻¹) * Polynomial.C ((n + 1 : ℕ) : ℚ)) *
          ∏ j ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (j : ℚ)) := by ring
    _ = Polynomial.C (n.factorial : ℚ)⁻¹ *
          ∏ j ∈ Finset.Icc 1 n, (Polynomial.X + Polynomial.C (j : ℚ)) := by
        rw [← Polynomial.C_mul, hfac]

private lemma hypersurfaceHilbertPoly_eq_sum (n d : ℕ) :
    hypersurfaceHilbertPoly (n + 1) d =
      ∑ k ∈ Finset.range d,
        (binomialHilbertPoly n).comp (Polynomial.X - Polynomial.C (k : ℚ)) := by
  induction d with
  | zero => simp [hypersurfaceHilbertPoly]
  | succ d ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 := congrArg (fun p : ℚ[X] ↦ p.comp (Polynomial.X - Polynomial.C (d : ℚ)))
      (hypersurfaceHilbertPoly_one n)
    simp only [hypersurfaceHilbertPoly, Polynomial.sub_comp, Polynomial.comp_assoc,
      Polynomial.X_comp, Polynomial.C_comp, Nat.cast_one] at h1
    rw [← h1, hypersurfaceHilbertPoly, hypersurfaceHilbertPoly]
    have harg : Polynomial.X - Polynomial.C ((d + 1 : ℕ) : ℚ) =
        Polynomial.X - Polynomial.C (d : ℚ) - Polynomial.C 1 := by
      rw [Nat.cast_add, Nat.cast_one, map_add, sub_add_eq_sub_sub]
    rw [harg]
    ring

private lemma degree_and_coeff_hypersurfaceHilbertPoly (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (hypersurfaceHilbertPoly (m + 1) d).degree = (m : WithBot ℕ) ∧
      (hypersurfaceHilbertPoly (m + 1) d).leadingCoeff = (d : ℚ) / (m.factorial : ℚ) := by
  -- Step 1: Bound the natural degree of `Q_{m + 1, d}` using the telescoping sum into `P_m`.
  have hcomp_deg (k : ℕ) :
      ((binomialHilbertPoly m).comp (Polynomial.X - Polynomial.C (k : ℚ))).natDegree = m := by
    rw [binomialHilbertPoly_eq_preHilbertPoly, Polynomial.natDegree_comp,
      Polynomial.natDegree_preHilbertPoly, Polynomial.natDegree_X_sub_C, mul_one]
  have hdeg_le : (hypersurfaceHilbertPoly (m + 1) d).natDegree ≤ m := by
    rw [hypersurfaceHilbertPoly_eq_sum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ (hcomp_deg k).le
  -- Step 2: Compute the degree-`m` coefficient as `d / m! ≠ 0` and conclude degree + leadingCoeff.
  have hcoeff : (hypersurfaceHilbertPoly (m + 1) d).coeff m = (d : ℚ) / (m.factorial : ℚ) := by
    rw [hypersurfaceHilbertPoly_eq_sum, Polynomial.finsetSum_coeff]
    have hterm (k : ℕ) :
        ((binomialHilbertPoly m).comp (Polynomial.X - Polynomial.C (k : ℚ))).coeff m =
          (m.factorial : ℚ)⁻¹ := by
      have hlc : ((binomialHilbertPoly m).comp (Polynomial.X - Polynomial.C (k : ℚ))).coeff
          ((binomialHilbertPoly m).comp (Polynomial.X - Polynomial.C (k : ℚ))).natDegree =
          ((binomialHilbertPoly m).comp (Polynomial.X - Polynomial.C (k : ℚ))).leadingCoeff :=
        Polynomial.coeff_natDegree
      rw [hcomp_deg k] at hlc
      rw [hlc, Polynomial.leadingCoeff_comp
        (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero),
        leadingCoeff_binomialHilbertPoly, Polynomial.leadingCoeff_X_sub_C, one_pow, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]
  have hcoeff_ne : (hypersurfaceHilbertPoly (m + 1) d).coeff m ≠ 0 := by
    rw [hcoeff]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hnat := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg_le hcoeff_ne
  have hne : hypersurfaceHilbertPoly (m + 1) d ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  exact ⟨by rw [Polynomial.degree_eq_natDegree hne, hnat],
    by rw [Polynomial.leadingCoeff, hnat, hcoeff]⟩

/-- For $n \ge 1$ and $d \ge 1$, $Q_{n, d}$ has degree $n - 1$. -/
theorem degree_hypersurfaceHilbertPoly {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (hypersurfaceHilbertPoly n d).degree = ((n - 1 : ℕ) : WithBot ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa using (degree_and_coeff_hypersurfaceHilbertPoly m hd).1

/-- For $n \ge 1$ and $d \ge 1$, the leading coefficient of $Q_{n, d}$ is $d / (n - 1)!$. -/
theorem leadingCoeff_hypersurfaceHilbertPoly {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (hypersurfaceHilbertPoly n d).leadingCoeff = (d : ℚ) / ((n - 1).factorial : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa using (degree_and_coeff_hypersurfaceHilbertPoly m hd).2

/-- For any $n \in \mathbb{N}$ and $d \ge 1$, $Q_{n, d}(0) = 1 - (-1)^n \binom{d - 1}{n}$. -/
theorem eval_zero_hypersurfaceHilbertPoly (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (hypersurfaceHilbertPoly n d).eval 0 = 1 - (-1 : ℚ) ^ n * ((d - 1).choose n : ℚ) := by
  rw [eval_hypersurfaceHilbertPoly, eval_zero_binomialHilbertPoly, zero_sub]
  congr 1
  rcases le_or_gt d n with hdn | hdn
  · have hval : (binomialHilbertPoly n).eval (-(d : ℚ)) = 0 := by
      simpa using eval_intCast_binomialHilbertPoly_eq_zero (n := n) (m := -(d : ℤ))
        (by omega) (by omega)
    rw [hval, Nat.choose_eq_zero_of_lt (by omega : d - 1 < n), Nat.cast_zero, mul_zero]
  · set k : ℕ := d - n - 1
    have harg : -(d : ℚ) = -(n : ℚ) - 1 - (k : ℚ) := by
      have hd_eq : d = n + 1 + k := by omega
      rw [hd_eq]
      push_cast
      ring
    have hkn : k + n = d - 1 := by omega
    rw [harg, eval_neg_sub_one_binomialHilbertPoly, eval_natCast_binomialHilbertPoly, hkn]

end AlgebraicGeometry

/-! ### Part 2: Cohomological Euler Characteristics of Twisting Sheaves over Fields -/

namespace Module.Basis

open _root_.TauCeti.SymmetricAlgebra
open PaperLib.AlgebraicGeometry

section Field

variable {K M : Type u} [Field K] [AddCommMonoid M] [Module K M] {κ : Type*} [Fintype κ]
local notation "𝒜" => homogeneousSubmodule K M

/-- Above degree $n$ ($\lvert \kappa \rvert = n + 1$), `eulerCharBelow K (Proj 𝒜) F N` stabilizes
at `N = n + 1` for every quasi-coherent sheaf `F`. -/
theorem eulerCharBelow_proj_eq_of_le (b : _root_.Module.Basis κ K M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (F : (Proj 𝒜).Modules) [F.IsQuasicoherent]
    {N : ℕ} (hN : n + 1 ≤ N) :
    eulerCharBelow K (Proj 𝒜) F N = eulerCharBelow K (Proj 𝒜) F (n + 1) := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction r with
  | zero => rfl
  | succ r ih =>
    have : Subsingleton (Cohomology F (n + 1 + r)) :=
      b.subsingleton_cohomology_proj_of_card_le F (n + 1 + r) (by omega)
    rw [Nat.add_succ, eulerCharBelow_succ, ih (by omega),
      _root_.Module.finrank_zero_of_subsingleton (M := Cohomology F (n + 1 + r)), Nat.cast_zero,
      mul_zero, add_zero]

/-- Truncation stabilization for twisting sheaves $\mathcal{O}(m)$ for all $N \ge n + 1$. -/
theorem eulerCharBelow_twistingSheaf_eq_of_le (b : _root_.Module.Basis κ K M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (m : ℤ) {N : ℕ} (hN : n + 1 ≤ N) :
    eulerCharBelow K (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) N =
      eulerCharBelow K (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (n + 1) :=
  eulerCharBelow_proj_eq_of_le b hκ (Proj.twistingSheaf 𝒜 m) hN

/-- Two-term reduction of $\chi(\mathbb{P}_K(b), \mathcal{O}(m))$ ($n \ge 1$) in terms of Laurent
exponent cardinalities: since intermediate cohomology $0 < q < n$ vanishes, only $H^0$ and $H^n$
contribute. -/
theorem eulerCharBelow_twistingSheaf_eq_natCard (b : _root_.Module.Basis κ K M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) (m : ℤ) :
    eulerCharBelow K (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (n + 1) =
      (Nat.card (nonnegativeExponents κ m) : ℤ) +
        (-1) ^ n * (Nat.card (negativeExponents κ m) : ℤ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [b.eulerCharBelow_twistingSheaf_eq_add m hκ,
    _root_.Module.finrank_eq_of_rank_eq (b.rank_cohomology_zero_twistingSheaf_eq_natCard m),
    _root_.Module.finrank_eq_of_rank_eq (b.rank_cohomology_top_twistingSheaf_eq_natCard hκ hn m)]

/-- **Serre duality reflection law for Euler characteristics on projective space**:
$\chi(\mathbb{P}_K(b), \mathcal{O}(-n - 1 - m)) = (-1)^n \chi(\mathbb{P}_K(b), \mathcal{O}(m))$. -/
theorem eulerCharBelow_twistingSheaf_neg_sub_one_sub (b : _root_.Module.Basis κ K M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) (m : ℤ) :
    eulerCharBelow K (Proj 𝒜) (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1 - m)) (n + 1) =
      (-1) ^ n * eulerCharBelow K (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (n + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have heq : -((r + 1 : ℕ) : ℤ) - 1 - m = -m - (r + 2 : ℤ) := by
    push_cast
    ring
  rw [heq]
  exact b.eulerCharBelow_twistingSheaf_serre_reflection m hκ

/-- **Canonical-window vanishing**: for $-n \le m \le -1$,
$\chi(\mathbb{P}_K(b), \mathcal{O}(m)) = 0$. -/
theorem eulerCharBelow_twistingSheaf_eq_zero_of_mem_Icc (b : _root_.Module.Basis κ K M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) {m : ℤ} (hm_lo : -(n : ℤ) ≤ m)
    (hm_hi : m ≤ -1) : eulerCharBelow K (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (n + 1) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact b.eulerCharBelow_twistingSheaf_eq_zero_of_mem_acyclicWindow hκ
    (by push_cast at hm_lo; omega) (by omega)

/-- At twist $m = 0$, $\chi(\mathbb{P}_K(b), \mathcal{O}(0)) = 1$. -/
theorem eulerCharBelow_twistingSheaf_zero_of_pos (b : _root_.Module.Basis κ K M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) :
    eulerCharBelow K (Proj 𝒜) (Proj.twistingSheaf 𝒜 0) (n + 1) = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact b.eulerCharBelow_twistingSheaf_zero hκ

/-- At canonical twist $m = -n - 1$, $\chi(\mathbb{P}_K(b), \mathcal{O}(-n - 1)) = (-1)^n$. -/
theorem eulerCharBelow_twistingSheaf_neg_sub_one (b : _root_.Module.Basis κ K M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) :
    eulerCharBelow K (Proj 𝒜) (Proj.twistingSheaf 𝒜 (-(n : ℤ) - 1)) (n + 1) = (-1) ^ n := by
  have h := eulerCharBelow_twistingSheaf_neg_sub_one_sub b hκ hn 0
  rw [sub_zero, eulerCharBelow_twistingSheaf_zero_of_pos b hκ hn, mul_one] at h
  exact h

/-- **Exact binomial Hilbert polynomial identity across ALL integer twists**:
for every $m \in \mathbb{Z}$, $(\chi(\mathbb{P}_K(b), \mathcal{O}(m)) : \mathbb{Q}) = P_n(m)$. -/
theorem eulerCharBelow_twistingSheaf_eq_eval_binomialHilbertPoly (b : _root_.Module.Basis κ K M)
    {n : ℕ} (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) (m : ℤ) :
    (eulerCharBelow K (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (n + 1) : ℚ) =
      (binomialHilbertPoly n).eval (m : ℚ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [binomialHilbertPoly_succ_eq_projectiveHilbertPoly]
  exact b.cast_eulerCharBelow_twistingSheaf_eq_eval_projectiveHilbertPoly m hκ

/-- **Hypersurface Hilbert polynomial identity on $\mathbb{P}_K(b)$**:
$Q_{n, d}(m) = \chi(\mathbb{P}_K(b), \mathcal{O}(m)) - \chi(\mathbb{P}_K(b), \mathcal{O}(m - d))$.
-/
theorem eval_hypersurfaceHilbertPoly_eq_eulerCharBelow_sub (b : _root_.Module.Basis κ K M) {n : ℕ}
    (hκ : Fintype.card κ = n + 1) (hn : 1 ≤ n) (d : ℕ) (m : ℤ) :
    (hypersurfaceHilbertPoly n d).eval (m : ℚ) =
      ((eulerCharBelow K (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (n + 1) -
        eulerCharBelow K (Proj 𝒜) (Proj.twistingSheaf 𝒜 (m - (d : ℤ))) (n + 1)) : ℤ) := by
  rw [eval_hypersurfaceHilbertPoly, Int.cast_sub,
    eulerCharBelow_twistingSheaf_eq_eval_binomialHilbertPoly b hκ hn m,
    eulerCharBelow_twistingSheaf_eq_eval_binomialHilbertPoly b hκ hn (m - (d : ℤ))]
  congr 2
  push_cast
  ring

end Field

end Module.Basis

/-! ### Part 3: Nontriviality on $\mathbb{P}^1_{R}$ and Examples on $\mathbb{P}^2_{\mathbb{Q}}$ -/

namespace AlgebraicGeometry

open _root_.TauCeti.SymmetricAlgebra

/-- On $\mathbb{P}^1_R = \mathrm{Proj}(\mathrm{Sym}_R(R^2))$ over any nontrivial commutative ring
$R$ (including $R = \mathbb{Z}$), $H^0(\mathbb{P}^1_R, \mathcal{O}(0))$ and
$H^1(\mathbb{P}^1_R, \mathcal{O}(-2))$ are nontrivial free $R$-modules, and the Serre duality
pairing at $m = 0$ induces an $R$-linear isomorphism
$H^0(\mathbb{P}^1_R, \mathcal{O}(0)) \simeq_R
\mathrm{Hom}_R(H^1(\mathbb{P}^1_R, \mathcal{O}(-2)), R)$. -/
theorem nontrivial_serreDuality_projectiveLine (R : Type u) [CommRing R] [Nontrivial R] :
    let 𝒜 := homogeneousSubmodule R (Fin 2 → R)
    Nontrivial (Cohomology (Proj.twistingSheaf 𝒜 0) 0) ∧
      Nontrivial (Cohomology (Proj.twistingSheaf 𝒜 (-(1 : ℤ) - 1 - 0)) 1) ∧
      Nonempty (Cohomology (Proj.twistingSheaf 𝒜 0) 0 ≃ₗ[R]
        _root_.Module.Dual R (Cohomology (Proj.twistingSheaf 𝒜 (-(1 : ℤ) - 1 - 0)) 1)) := by
  let b := Pi.basisFun R (Fin 2)
  let 𝒜 := homogeneousSubmodule R (Fin 2 → R)
  have h0 : Nontrivial (Cohomology (Proj.twistingSheaf 𝒜 0) 0) :=
    (b.cohomologyZeroCoordEquiv 0).symm.toEquiv.nontrivial_congr.mp
      ⟨Finsupp.single (zeroNonnegativeExponent (Fin 2)) 1, 0,
        Finsupp.single_ne_zero.mpr one_ne_zero⟩
  have htr := b.laurentTraceLinearEquiv (n := 1) (Fintype.card_fin 2) le_rfl
  have h1' : Nontrivial (Cohomology (Proj.twistingSheaf 𝒜 (-(1 : ℤ) - 1)) 1) :=
    htr.toEquiv.nontrivial
  have heq : (-(1 : ℤ) - 1 - 0 : ℤ) = -(1 : ℤ) - 1 := by ring
  have h1 : Nontrivial (Cohomology (Proj.twistingSheaf 𝒜 (-(1 : ℤ) - 1 - 0)) 1) := heq ▸ h1'
  exact ⟨h0, h1, ⟨b.serreDualityLeftEquiv (n := 1) (Fintype.card_fin 2) le_rfl 0⟩⟩

-- Boundary and non-tautology example on `ℙ²_ℚ`:
-- in the canonical window `m = -1`, `χ(ℙ²_ℚ, 𝒪(-1)) = 0`, whereas outside the window
-- `χ(ℙ²_ℚ, 𝒪(0)) = 1 ≠ 0`, and the plane cubic Hilbert polynomial `Q_{2, 3}` has `Q_{2, 3}(0) = 0`
-- while the line `Q_{2, 1}` has `Q_{2, 1}(0) = 1`.
example :
    let 𝒜 := homogeneousSubmodule ℚ (Fin 3 → ℚ)
    (∃ m : ℤ, eulerCharBelow ℚ (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) 3 = 0) ∧
      (∃ m : ℤ, eulerCharBelow ℚ (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) 3 ≠ 0) ∧
      (hypersurfaceHilbertPoly 2 3).eval 0 = 0 ∧
      (hypersurfaceHilbertPoly 2 1).eval 0 = 1 := by
  let b := Pi.basisFun ℚ (Fin 3)
  have hκ : Fintype.card (Fin 3) = 2 + 1 := Fintype.card_fin 3
  have hn : 1 ≤ 2 := by decide
  refine ⟨⟨-1, PaperLib.Module.Basis.eulerCharBelow_twistingSheaf_eq_zero_of_mem_Icc
      b hκ hn (by omega) (by omega)⟩,
    ⟨0, by
      rw [PaperLib.Module.Basis.eulerCharBelow_twistingSheaf_zero_of_pos b hκ hn]
      exact one_ne_zero⟩, ?_, ?_⟩
  · rw [eval_zero_hypersurfaceHilbertPoly 2 (by decide)]
    norm_num
  · rw [eval_zero_hypersurfaceHilbertPoly 2 le_rfl]
    norm_num

end AlgebraicGeometry

end PaperLib

end
end
