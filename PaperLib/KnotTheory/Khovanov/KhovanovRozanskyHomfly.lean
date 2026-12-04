/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Homfly.Integral
public import PaperLib.KnotTheory.JonesPolynomial.DegreeBounds
public import PaperLib.RingTheory.MatrixFactorization.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AdjoinRoot

import PaperLib.KnotTheory.Braid.Jimbo.WeightSpace
import PaperLib.KnotTheory.Homfly.PositiveBraids
import PaperLib.KnotTheory.Homfly.Specialization
import PaperLib.KnotTheory.Homfly.TorusLinks
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Khovanov–Rozansky $\mathfrak{sl}_N$ Matrix-Factorization Homology and HOMFLY-PT Categorification

This module develops the algebraic and combinatorial foundations of Khovanov–Rozansky
$\mathfrak{sl}_N$ matrix-factorization link cohomology, Murakami–Ohtsuki–Yamada (MOY) quantum
combinatorics, triply-graded HOMFLY-PT specialization, and the Bennequin / Gornik–Lobb–Wu
positive-braid $s_N$-formulas under standard Lean axioms:

1. **Symmetric MOY $\mathfrak{sl}_N$ quantum combinatorics and Euler's face theorem**:
   `PaperLib.KnotTheory.Khovanov.moyQuantumInt`, `PaperLib.KnotTheory.Khovanov.moyQuantumFact`,
   and `PaperLib.KnotTheory.Khovanov.moyQuantumBinom` in `ℤ[T;T⁻¹]`, proving Laurent inversion
   symmetry, coefficient nonnegativity in `ℕ[q, q⁻¹]`, classical specialization at `q = 1`, the
   MOY bigon–digon quantum-binomial compatibility identity
   `PaperLib.KnotTheory.Khovanov.moyQuantumBinom_bigon_digon`, and Euler's combinatorial
   face-degree theorem
   `PaperLib.KnotTheory.Khovanov.exists_digon_or_square_of_planar_bipartite_trivalent`
   guaranteeing a digon or square face in every nonempty planar bipartite trivalent graph (together
   with a genus-one sharpness counterexample).
2. **Khovanov–Rozansky $\mathfrak{sl}_N$ circle Jacobi algebras, Gornik deformations, and Koszul
   arc matrix factorizations**:
   `PaperLib.KnotTheory.Khovanov.KhrCircleAlgebra R N` (`R[X] / (X^N)`) and
   `PaperLib.KnotTheory.Khovanov.GornikCircleAlgebra R N β` (`R[X] / (X^N - β^N)`), establishing
   exact vector-space dimension `N`, quantum graded unknot Poincaré polynomial `[N]_q`, explicit
   `N = 2` algebra equivalences with Khovanov and Lee `QuadraticAlgebra` Frobenius rings, generic
   separability of Gornik's deformed polynomial, and the rank-one Koszul arc matrix factorization
   `PaperLib.KnotTheory.Khovanov.khrArcFactorization` in `TauCeti.MatrixFactorization` together
   with its exact homotopy annihilator ideal
   `PaperLib.KnotTheory.Khovanov.homotopyAnnihilator_khrArcFactorization`.
3. **HOMFLY-PT $\mathfrak{sl}_N$ link polynomial specialization, triply-graded specialization, and
   positive-braid Bennequin / Gornik–Lobb–Wu $s_N$-formulas**:
   `PaperLib.KnotTheory.Khovanov.slNLinkPolynomial` and
   `PaperLib.KnotTheory.Khovanov.quotientSlNLinkPolynomial` on `TauCeti.MarkovBraid` and
   `PaperLib.MarkovQuotient`, recovering `[N]_q` on the unknot and specializing `ringHomfly` at
   `a = q^N, z = q - q⁻¹` on both braids and Markov equivalence classes; triply-graded HOMFLY-PT
   Euler specialization along `a ↦ q^N`; and braid-based Bennequin / Gornik–Lobb–Wu formulas
   `PaperLib.KnotTheory.Khovanov.positiveBraidSnFormula` and
   `PaperLib.KnotTheory.Khovanov.positiveBraidSTildeFormula` evaluated on positive braid words,
   two-strand torus braids, and the positive trefoil `twoStrand 3`.

## Main definitions

- `PaperLib.KnotTheory.Khovanov.laurentTUnit`, `PaperLib.KnotTheory.Khovanov.moyQuantumInt`,
  `PaperLib.KnotTheory.Khovanov.moyQuantumFact`, `PaperLib.KnotTheory.Khovanov.moyQuantumBinom`.
- `PaperLib.KnotTheory.Khovanov.KhrCircleAlgebra`, `PaperLib.KnotTheory.Khovanov.khrCircleQDeg`,
  `PaperLib.KnotTheory.Khovanov.khrUnknotPoincare`,
  `PaperLib.KnotTheory.Khovanov.GornikCircleAlgebra`,
  `PaperLib.KnotTheory.Khovanov.gornikCircleAlgebraZeroAlgEquiv`,
  `PaperLib.KnotTheory.Khovanov.khrCircleAlgebraTwoAlgEquiv`,
  `PaperLib.KnotTheory.Khovanov.gornikCircleAlgebraTwoAlgEquiv`,
  `PaperLib.KnotTheory.Khovanov.khrDividedDiff`, `PaperLib.KnotTheory.Khovanov.khrArcPotential`,
  `PaperLib.KnotTheory.Khovanov.khrArcFactorization`.
- `PaperLib.KnotTheory.Khovanov.slNLinkPolynomial`,
  `PaperLib.KnotTheory.Khovanov.quotientSlNLinkPolynomial`,
  `PaperLib.KnotTheory.Khovanov.bigradedEulerChar`,
  `PaperLib.KnotTheory.Khovanov.triplyGradedHomflyPoincare`,
  `PaperLib.KnotTheory.Khovanov.specializeHomflySlN`,
  `PaperLib.KnotTheory.Khovanov.positiveBraidSnFormula`,
  `PaperLib.KnotTheory.Khovanov.positiveBraidSTildeFormula`.

## Main results

- `PaperLib.KnotTheory.Khovanov.mul_moyQuantumInt`,
  `PaperLib.KnotTheory.Khovanov.invert_moyQuantumInt`,
  `PaperLib.KnotTheory.Khovanov.coeff_moyQuantumInt_nonneg`,
  `PaperLib.KnotTheory.Khovanov.eval_one_moyQuantumInt`,
  `PaperLib.KnotTheory.Khovanov.moyQuantumInt_eq_sum_jimboWeight`,
  `PaperLib.KnotTheory.Khovanov.moyQuantumBinom_mul_fact`,
  `PaperLib.KnotTheory.Khovanov.moyQuantumBinom_sub`,
  `PaperLib.KnotTheory.Khovanov.moyQuantumBinom_bigon_digon`,
  `PaperLib.KnotTheory.Khovanov.invert_moyQuantumBinom`,
  `PaperLib.KnotTheory.Khovanov.coeff_moyQuantumBinom_nonneg`,
  `PaperLib.KnotTheory.Khovanov.eval_one_moyQuantumBinom`,
  `PaperLib.KnotTheory.Khovanov.exists_digon_or_square_of_planar_bipartite_trivalent`,
  `PaperLib.KnotTheory.Khovanov.toroidal_bipartite_trivalent_sharpness`.
- `PaperLib.KnotTheory.Khovanov.finrank_khrCircleAlgebra`,
  `PaperLib.KnotTheory.Khovanov.finrank_gornikCircleAlgebra`,
  `PaperLib.KnotTheory.Khovanov.khrUnknotPoincare_eq_moyQuantumInt`,
  `PaperLib.KnotTheory.Khovanov.separable_gornikPolynomial`,
  `PaperLib.KnotTheory.Khovanov.mul_khrDividedDiff`,
  `PaperLib.KnotTheory.Khovanov.aeval_close_khrDividedDiff`,
  `PaperLib.KnotTheory.Khovanov.homotopyAnnihilator_khrArcFactorization`.
- `PaperLib.KnotTheory.Khovanov.slNLinkPolynomial_eq_of_markovEquiv`,
  `PaperLib.KnotTheory.Khovanov.slNLinkPolynomial_unknot`,
  `PaperLib.KnotTheory.Khovanov.slNLinkPolynomial_skein`,
  `PaperLib.KnotTheory.Khovanov.eval₂_slNLinkPolynomial_eq_eval₂_ringHomfly`,
  `PaperLib.KnotTheory.Khovanov.eval₂_quotientSlNLinkPolynomial_eq_eval₂_ringHomfly`,
  `PaperLib.KnotTheory.Khovanov.specializeHomflySlN_triplyGradedHomflyPoincare`,
  `PaperLib.KnotTheory.Khovanov.positiveBraidSnFormula_of_isPositive`,
  `PaperLib.KnotTheory.Khovanov.positiveBraidSTildeFormula_of_isPositive`,
  `PaperLib.KnotTheory.Khovanov.positiveBraidSnFormula_twoStrand`,
  `PaperLib.KnotTheory.Khovanov.positiveBraidSTildeFormula_twoStrand`,
  `PaperLib.KnotTheory.Khovanov.positiveBraidSnFormula_trefoil`,
  `PaperLib.KnotTheory.Khovanov.positiveBraidSTildeFormula_trefoil`.

## References

- H. Murakami, T. Ohtsuki, and S. Yamada, *HOMFLY polynomial via an invariant of colored plane
  graphs*, Enseign. Math. (2) **44** (1998), doi:10.5169/seals-63908.
- M. Khovanov and L. Rozansky, *Matrix factorizations and link homology*, Fund. Math. **199**
  (2008), 1–91, doi:10.4064/fm199-1-1.
- M. Khovanov and L. Rozansky, *Matrix factorizations and link homology II*, Geom. Topol. **12**
  (2008), 1387–1425, doi:10.2140/gt.2008.12.1387, arXiv:math/0505056.
- B. Gornik, *Note on Khovanov link cohomology*, arXiv:math/0402266 (2004),
  doi:10.48550/arxiv.math/0402266.
- H. Wu, *On the quantum filtration of the Khovanov–Rozansky cohomology*, Adv. Math. (2009),
  doi:10.1016/j.aim.2008.12.003, arXiv:math/0612406.
- A. Lobb, *A slice genus lower bound from $\mathfrak{sl}(n)$ Khovanov–Rozansky homology*,
  Adv. Math. **222** (2009), 1220–1276, doi:10.1016/j.aim.2009.06.001, arXiv:math/0702393.
- L. Lewark, *Rasmussen's spectral sequences and the $\mathfrak{sl}_N$-concordance invariants*,
  Adv. Math. (2014), doi:10.1016/j.aim.2014.04.003, arXiv:1310.3100.
- J. Rasmussen, *Some differentials on Khovanov–Rozansky homology*, Geom. Topol. **19** (2015),
  3031–3104, doi:10.2140/gt.2015.19.3031, arXiv:math/0607544.
-/

public section

noncomputable section

open Finset Module
open scoped BigOperators LaurentPolynomial Polynomial

namespace PaperLib.KnotTheory.Khovanov

universe u

/-! ### 1. Symmetric MOY $\mathfrak{sl}_N$ Quantum Combinatorics and Euler's Face Theorem -/

/-- Canonical unit `q = T 1` in the integer Laurent polynomial ring `ℤ[T;T⁻¹]`. -/
def laurentTUnit : (ℤ[T;T⁻¹])ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

/-- Coercion of `laurentTUnit` to `ℤ[T;T⁻¹]`. -/
@[simp, grind =]
theorem coe_laurentTUnit : (laurentTUnit : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 := by rfl

/-- Coercion of `laurentTUnit⁻¹` to `ℤ[T;T⁻¹]`. -/
@[simp, grind =]
theorem coe_laurentTUnit_inv :
    ((laurentTUnit⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T (-1) := by rfl

/-- Integer powers of `laurentTUnit` coerce to Laurent monomials `T m`. -/
@[simp, grind =]
theorem coe_laurentTUnit_zpow (m : ℤ) :
    ((laurentTUnit ^ m : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, coe_laurentTUnit, ← LaurentPolynomial.T_add]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, coe_laurentTUnit_inv, ← LaurentPolynomial.T_add,
      sub_eq_add_neg]

private lemma coeff_T_nonneg (m d : ℤ) : 0 ≤ (LaurentPolynomial.T m : ℤ[T;T⁻¹]).coeff d := by
  rw [LaurentPolynomial.T_apply]
  split_ifs <;> omega

private lemma coeff_add_apply (p q : ℤ[T;T⁻¹]) (d : ℤ) :
    (p + q).coeff d = p.coeff d + q.coeff d := rfl

private lemma coeff_zero_apply (d : ℤ) : (0 : ℤ[T;T⁻¹]).coeff d = 0 := rfl

private lemma coeff_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℤ[T;T⁻¹])
    (hf : ∀ i ∈ s, ∀ d : ℤ, 0 ≤ (f i).coeff d) (d : ℤ) :
    0 ≤ (∑ i ∈ s, f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, coeff_add_apply]
    exact add_nonneg (hf a (Finset.mem_insert_self a s) d)
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma T_mul_list_sum (m : ℤ) (L : List ℤ) :
    (LaurentPolynomial.T m : ℤ[T;T⁻¹]) *
        (L.map (LaurentPolynomial.T : ℤ → ℤ[T;T⁻¹])).sum =
      ((L.map (m + ·)).map (LaurentPolynomial.T : ℤ → ℤ[T;T⁻¹])).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, mul_add, ← LaurentPolynomial.T_add, ih,
      List.map_cons, List.map_cons, List.sum_cons]

private def NonnegTSum (p : ℤ[T;T⁻¹]) : Prop :=
  ∃ L : List ℤ, p = (L.map (LaurentPolynomial.T : ℤ → ℤ[T;T⁻¹])).sum

private lemma coeff_nonneg_of_nonnegTSum {p : ℤ[T;T⁻¹]} (hp : NonnegTSum p) (d : ℤ) :
    0 ≤ p.coeff d := by
  obtain ⟨L, rfl⟩ := hp
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, coeff_add_apply]
    exact add_nonneg (coeff_T_nonneg a d) ih

private lemma T_one_sub_T_neg_one_ne_zero :
    (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 1) h
  rw [show (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]).coeff 1 =
      (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]).coeff 1 -
        (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]).coeff 1 from rfl,
    LaurentPolynomial.T_apply, LaurentPolynomial.T_apply, coeff_zero_apply] at hc
  omega

/-- Symmetric Murakami–Ohtsuki–Yamada quantum integer
`[N]_q = ∑_{k=0}^{N-1} q^{1 - N + 2k} ∈ ℤ[q, q⁻¹]`. -/
def moyQuantumInt (N : ℕ) : ℤ[T;T⁻¹] :=
  ∑ k ∈ Finset.range N, LaurentPolynomial.T (1 - (N : ℤ) + 2 * (k : ℤ))

/-- Definitional expansion of `moyQuantumInt`. -/
theorem moyQuantumInt_def (N : ℕ) :
    moyQuantumInt N = ∑ k ∈ Finset.range N, LaurentPolynomial.T (1 - (N : ℤ) + 2 * (k : ℤ)) := by
  rfl

/-- At `N = 0`, `[0]_q = 0`. -/
@[simp, grind =]
theorem moyQuantumInt_zero : moyQuantumInt 0 = 0 := by
  simp [moyQuantumInt_def]

/-- At `N = 1`, `[1]_q = 1`. -/
@[simp, grind =]
theorem moyQuantumInt_one : moyQuantumInt 1 = 1 := by
  simp [moyQuantumInt_def]

/-- At `N = 2`, `[2]_q = q⁻¹ + q`. -/
theorem moyQuantumInt_two :
    moyQuantumInt 2 = LaurentPolynomial.T (-1) + LaurentPolynomial.T 1 := by
  rw [moyQuantumInt_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- Telescoping relation `(q - q⁻¹) [N]_q = q^N - q^{-N}` in `ℤ[q, q⁻¹]` for every `N : ℕ`. -/
theorem mul_moyQuantumInt (N : ℕ) :
    (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * moyQuantumInt N =
      LaurentPolynomial.T (N : ℤ) - LaurentPolynomial.T (-(N : ℤ)) := by
  rw [moyQuantumInt_def, Finset.mul_sum]
  have hterm (k : ℕ) :
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) *
          LaurentPolynomial.T (1 - (N : ℤ) + 2 * (k : ℤ)) =
        LaurentPolynomial.T (-(N : ℤ) + 2 * ((k + 1 : ℕ) : ℤ)) -
          LaurentPolynomial.T (-(N : ℤ) + 2 * (k : ℤ)) := by
    rw [sub_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    congr 1 <;> (congr 1; push_cast; ring)
  simp_rw [hterm]
  rw [Finset.sum_range_sub
    (fun k : ℕ ↦ (LaurentPolynomial.T (-(N : ℤ) + 2 * (k : ℤ)) : ℤ[T;T⁻¹])) N]
  congr 1 <;> (congr 1; ring)

/-- Laurent inversion symmetry `invert [N]_q = [N]_q` under `q ↦ q⁻¹`. -/
@[simp, grind =]
theorem invert_moyQuantumInt (N : ℕ) :
    LaurentPolynomial.invert (moyQuantumInt N) = moyQuantumInt N := by
  rw [moyQuantumInt_def, map_sum]
  simp_rw [LaurentPolynomial.invert_T]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : k < N := Finset.mem_range.mp hk
  congr 1
  omega

/-- Every Laurent coefficient of `[N]_q` is nonnegative (`[N]_q ∈ ℕ[q, q⁻¹]`). -/
theorem coeff_moyQuantumInt_nonneg (N : ℕ) (d : ℤ) : 0 ≤ (moyQuantumInt N).coeff d := by
  rw [moyQuantumInt_def]
  exact coeff_sum_nonneg _ _ (fun _ _ ↦ coeff_T_nonneg _) d

/-- Evaluating `[N]_q` at `q = 1` recovers `(N : ℤ)`. -/
@[simp, grind =]
theorem eval_one_moyQuantumInt (N : ℕ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) (moyQuantumInt N) = (N : ℤ) := by
  rw [moyQuantumInt_def, map_sum]
  simp

/-- For `N ≥ 1`, `[N]_q` is nonzero in `ℤ[q, q⁻¹]`. -/
theorem moyQuantumInt_ne_zero {N : ℕ} (hN : 1 ≤ N) : moyQuantumInt N ≠ 0 := by
  intro h
  have hev := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
  rw [eval_one_moyQuantumInt, map_zero] at hev
  omega

/-- `[N]_q` equals the sum of `TauCeti.KnotTheory.jimboWeight` weights at `laurentTUnit`. -/
theorem moyQuantumInt_eq_sum_jimboWeight (N : ℕ) :
    moyQuantumInt N = ∑ a : Fin N, TauCeti.KnotTheory.jimboWeight laurentTUnit a := by
  simp_rw [TauCeti.KnotTheory.jimboWeight_def, coe_laurentTUnit_zpow]
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (LaurentPolynomial.T ((N : ℤ) - 1 - 2 * (j : ℤ)) : ℤ[T;T⁻¹])),
    ← Finset.sum_range_reflect, moyQuantumInt_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : k < N := Finset.mem_range.mp hk
  congr 1
  omega

/-- Symmetric quantum factorial `[n]_q! = ∏_{j=1}^n [j]_q ∈ ℤ[q, q⁻¹]`. -/
def moyQuantumFact : ℕ → ℤ[T;T⁻¹]
  | 0 => 1
  | n + 1 => moyQuantumFact n * moyQuantumInt (n + 1)

/-- Base value `[0]_q! = 1`. -/
@[simp, grind =]
theorem moyQuantumFact_zero : moyQuantumFact 0 = 1 := by rfl

/-- Step equation `[n + 1]_q! = [n]_q! [n + 1]_q`. -/
@[simp, grind =]
theorem moyQuantumFact_succ (n : ℕ) :
    moyQuantumFact (n + 1) = moyQuantumFact n * moyQuantumInt (n + 1) := by rfl

/-- Evaluating `[n]_q!` at `q = 1` recovers `(n.factorial : ℤ)`. -/
@[simp, grind =]
theorem eval_one_moyQuantumFact (n : ℕ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) (moyQuantumFact n) = (n.factorial : ℤ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [moyQuantumFact_succ, map_mul, ih, eval_one_moyQuantumInt, Nat.factorial_succ]
    push_cast
    ring

/-- Every symmetric quantum factorial `[n]_q!` is nonzero in `ℤ[q, q⁻¹]`. -/
theorem moyQuantumFact_ne_zero (n : ℕ) : moyQuantumFact n ≠ 0 := by
  induction n with
  | zero => simp
  | succ m ih => exact mul_ne_zero ih (moyQuantumInt_ne_zero (by omega))

/-- Laurent inversion fixes `[n]_q!`. -/
@[simp, grind =]
theorem invert_moyQuantumFact (n : ℕ) :
    LaurentPolynomial.invert (moyQuantumFact n) = moyQuantumFact n := by
  induction n with
  | zero => simp
  | succ m ih => rw [moyQuantumFact_succ, map_mul, ih, invert_moyQuantumInt]

/-- Symmetric MOY quantum binomial coefficient `⟦N; k⟧_q ∈ ℤ[q, q⁻¹]`, defined by the shifted
quantum Pascal recurrence `⟦N + 1; k + 1⟧_q = q^{-(N - k)} ⟦N; k⟧_q + q^{k + 1} ⟦N; k + 1⟧_q`. -/
def moyQuantumBinom : ℕ → ℕ → ℤ[T;T⁻¹]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, k + 1 =>
      LaurentPolynomial.T (-((N : ℤ) - (k : ℤ))) * moyQuantumBinom N k +
        LaurentPolynomial.T ((k : ℤ) + 1) * moyQuantumBinom N (k + 1)

/-- Right boundary condition `⟦N; 0⟧_q = 1`. -/
@[simp, grind =]
theorem moyQuantumBinom_zero_right (N : ℕ) : moyQuantumBinom N 0 = 1 := by
  cases N <;> rfl

/-- Left boundary condition `⟦0; k + 1⟧_q = 0`. -/
@[grind =]
theorem moyQuantumBinom_zero_succ (k : ℕ) : moyQuantumBinom 0 (k + 1) = 0 := by rfl

/-- Shifted quantum Pascal recurrence for `moyQuantumBinom`. -/
theorem moyQuantumBinom_succ_succ (N k : ℕ) :
    moyQuantumBinom (N + 1) (k + 1) =
      LaurentPolynomial.T (-((N : ℤ) - (k : ℤ))) * moyQuantumBinom N k +
        LaurentPolynomial.T ((k : ℤ) + 1) * moyQuantumBinom N (k + 1) := by rfl

/-- Vanishing `⟦N; k⟧_q = 0` whenever `N < k`. -/
@[simp, grind =]
theorem moyQuantumBinom_of_lt {N k : ℕ} (h : N < k) : moyQuantumBinom N k = 0 := by
  induction N generalizing k with
  | zero =>
    rcases k with _ | k
    · omega
    · exact moyQuantumBinom_zero_succ k
  | succ m ih =>
    rcases k with _ | k
    · omega
    · rw [moyQuantumBinom_succ_succ, ih (by omega), ih (by omega), mul_zero, mul_zero, add_zero]

/-- Diagonal boundary condition `⟦N; N⟧_q = 1`. -/
@[simp, grind =]
theorem moyQuantumBinom_self (N : ℕ) : moyQuantumBinom N N = 1 := by
  induction N with
  | zero => exact moyQuantumBinom_zero_right 0
  | succ m ih =>
    rw [moyQuantumBinom_succ_succ, ih, moyQuantumBinom_of_lt (by omega), sub_self, neg_zero,
      LaurentPolynomial.T_zero, one_mul, mul_zero, add_zero]

/-- Special value `⟦N; 1⟧_q = [N]_q` for all `N : ℕ`. -/
@[simp, grind =]
theorem moyQuantumBinom_one_right (N : ℕ) : moyQuantumBinom N 1 = moyQuantumInt N := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [moyQuantumBinom_succ_succ, moyQuantumBinom_zero_right, ih, mul_one, moyQuantumInt_def,
      moyQuantumInt_def, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, sub_zero, mul_zero, add_zero]
    have hfirst :
        (LaurentPolynomial.T (-(m : ℤ)) : ℤ[T;T⁻¹]) =
          LaurentPolynomial.T (1 - ((m + 1 : ℕ) : ℤ)) := by
      congr 1; push_cast; ring
    have hsum :
        (∑ k ∈ Finset.range m,
            (LaurentPolynomial.T ((0 : ℤ) + 1) : ℤ[T;T⁻¹]) *
              LaurentPolynomial.T (1 - (m : ℤ) + 2 * (k : ℤ))) =
          ∑ k ∈ Finset.range m,
            LaurentPolynomial.T (1 - ((m + 1 : ℕ) : ℤ) + 2 * ((k + 1 : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← LaurentPolynomial.T_add]
      congr 1; push_cast; ring
    rw [hfirst, hsum, add_comm]

private lemma moy_qint_split_identity (N k : ℕ) (hk : k < N) :
    LaurentPolynomial.T (-((N : ℤ) - (k : ℤ))) * moyQuantumInt (k + 1) +
        LaurentPolynomial.T ((k : ℤ) + 1) * moyQuantumInt (N - k) =
      moyQuantumInt (N + 1) := by
  apply mul_left_cancel₀ T_one_sub_T_neg_one_ne_zero
  have h1 :
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) *
          (LaurentPolynomial.T (-((N : ℤ) - (k : ℤ))) * moyQuantumInt (k + 1)) =
        LaurentPolynomial.T (-((N : ℤ) - (k : ℤ))) *
          (LaurentPolynomial.T ((k + 1 : ℕ) : ℤ) -
            LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ))) := by
    rw [← mul_assoc, mul_comm (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)), mul_assoc,
      mul_moyQuantumInt]
  have h2 :
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) *
          (LaurentPolynomial.T ((k : ℤ) + 1) * moyQuantumInt (N - k)) =
        LaurentPolynomial.T ((k : ℤ) + 1) *
          (LaurentPolynomial.T ((N - k : ℕ) : ℤ) -
            LaurentPolynomial.T (-((N - k : ℕ) : ℤ))) := by
    rw [← mul_assoc, mul_comm (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)), mul_assoc,
      mul_moyQuantumInt]
  rw [mul_add, h1, h2, mul_moyQuantumInt]
  have hcast : ((N - k : ℕ) : ℤ) = (N : ℤ) - (k : ℤ) := Int.ofNat_sub (le_of_lt hk)
  rw [hcast]
  simp only [mul_sub, ← LaurentPolynomial.T_add]
  have e1 : -((N : ℤ) - (k : ℤ)) + ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 - ((N : ℤ) - (k : ℤ)) := by
    push_cast; ring
  have e2 : -((N : ℤ) - (k : ℤ)) + -((k + 1 : ℕ) : ℤ) = -(((N + 1 : ℕ) : ℤ)) := by
    push_cast; ring
  have e3 : (k : ℤ) + 1 + ((N : ℤ) - (k : ℤ)) = ((N + 1 : ℕ) : ℤ) := by
    push_cast; ring
  have e4 : (k : ℤ) + 1 + -((N : ℤ) - (k : ℤ)) = (k : ℤ) + 1 - ((N : ℤ) - (k : ℤ)) := by ring
  rw [e1, e2, e3, e4]
  abel

/-- Quantum factorial identity `⟦N; k⟧_q [k]_q! [N - k]_q! = [N]_q!` for `k ≤ N`. -/
theorem moyQuantumBinom_mul_fact {N k : ℕ} (hk : k ≤ N) :
    moyQuantumBinom N k * moyQuantumFact k * moyQuantumFact (N - k) = moyQuantumFact N := by
  induction N generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp
  | succ m ih =>
    rcases k with _ | k
    · simp
    · rcases eq_or_lt_of_le hk with heq | hlt
      · obtain rfl : k = m := Nat.succ.inj heq
        simp
      · have hmk : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ_eq_sub m k
        have hsub : m - k = m - (k + 1) + 1 := by omega
        rw [hmk, moyQuantumBinom_succ_succ, add_mul, add_mul]
        have term1 :
            LaurentPolynomial.T (-((m : ℤ) - (k : ℤ))) * moyQuantumBinom m k *
                moyQuantumFact (k + 1) * moyQuantumFact (m - k) =
              LaurentPolynomial.T (-((m : ℤ) - (k : ℤ))) * moyQuantumInt (k + 1) *
                moyQuantumFact m := by
          rw [moyQuantumFact_succ k]
          calc
            LaurentPolynomial.T (-((m : ℤ) - (k : ℤ))) * moyQuantumBinom m k *
                  (moyQuantumFact k * moyQuantumInt (k + 1)) * moyQuantumFact (m - k) =
                LaurentPolynomial.T (-((m : ℤ) - (k : ℤ))) * moyQuantumInt (k + 1) *
                  (moyQuantumBinom m k * moyQuantumFact k * moyQuantumFact (m - k)) := by ring
            _ = LaurentPolynomial.T (-((m : ℤ) - (k : ℤ))) * moyQuantumInt (k + 1) *
                  moyQuantumFact m := by rw [ih (by omega)]
        have term2 :
            LaurentPolynomial.T ((k : ℤ) + 1) * moyQuantumBinom m (k + 1) *
                moyQuantumFact (k + 1) * moyQuantumFact (m - k) =
              LaurentPolynomial.T ((k : ℤ) + 1) * moyQuantumInt (m - k) * moyQuantumFact m := by
          conv_lhs => rw [hsub, moyQuantumFact_succ (m - (k + 1)), ← hsub]
          calc
            LaurentPolynomial.T ((k : ℤ) + 1) * moyQuantumBinom m (k + 1) *
                  moyQuantumFact (k + 1) *
                  (moyQuantumFact (m - (k + 1)) * moyQuantumInt (m - k)) =
                LaurentPolynomial.T ((k : ℤ) + 1) * moyQuantumInt (m - k) *
                  (moyQuantumBinom m (k + 1) * moyQuantumFact (k + 1) *
                    moyQuantumFact (m - (k + 1))) := by ring
            _ = LaurentPolynomial.T ((k : ℤ) + 1) * moyQuantumInt (m - k) *
                  moyQuantumFact m := by rw [ih (by omega)]
        rw [term1, term2, ← add_mul, moy_qint_split_identity m k (by omega), moyQuantumFact_succ,
          mul_comm]

/-- Complement symmetry `⟦N; N - k⟧_q = ⟦N; k⟧_q` for `k ≤ N`. -/
theorem moyQuantumBinom_sub {N k : ℕ} (hk : k ≤ N) :
    moyQuantumBinom N (N - k) = moyQuantumBinom N k := by
  have h1 := moyQuantumBinom_mul_fact (Nat.sub_le N k)
  rw [Nat.sub_sub_self hk] at h1
  have h2 := moyQuantumBinom_mul_fact hk
  apply mul_right_cancel₀ (mul_ne_zero (moyQuantumFact_ne_zero k) (moyQuantumFact_ne_zero (N - k)))
  calc
    moyQuantumBinom N (N - k) * (moyQuantumFact k * moyQuantumFact (N - k)) =
        moyQuantumBinom N (N - k) * moyQuantumFact (N - k) * moyQuantumFact k := by ring
    _ = moyQuantumFact N := h1
    _ = moyQuantumBinom N k * (moyQuantumFact k * moyQuantumFact (N - k)) := by
        rw [← h2]; ring

/-- MOY bigon–digon compatibility identity
`⟦a + b; a⟧_q ⟦N; a + b⟧_q = ⟦N; a⟧_q ⟦N - a; b⟧_q` for `a + b ≤ N`. -/
theorem moyQuantumBinom_bigon_digon {N a b : ℕ} (h : a + b ≤ N) :
    moyQuantumBinom (a + b) a * moyQuantumBinom N (a + b) =
      moyQuantumBinom N a * moyQuantumBinom (N - a) b := by
  have h1 := moyQuantumBinom_mul_fact (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h1
  have h2 := moyQuantumBinom_mul_fact h
  have h3 := moyQuantumBinom_mul_fact (Nat.le_trans (Nat.le_add_right a b) h)
  have h4 := moyQuantumBinom_mul_fact (show b ≤ N - a by omega)
  have hsub : N - a - b = N - (a + b) := by omega
  rw [hsub] at h4
  have hne :
      moyQuantumFact a * moyQuantumFact b * moyQuantumFact (N - (a + b)) *
          moyQuantumFact (a + b) * moyQuantumFact (N - a) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (moyQuantumFact_ne_zero a) (moyQuantumFact_ne_zero b))
          (moyQuantumFact_ne_zero (N - (a + b))))
        (moyQuantumFact_ne_zero (a + b)))
      (moyQuantumFact_ne_zero (N - a))
  apply mul_right_cancel₀ hne
  calc
    moyQuantumBinom (a + b) a * moyQuantumBinom N (a + b) *
          (moyQuantumFact a * moyQuantumFact b * moyQuantumFact (N - (a + b)) *
            moyQuantumFact (a + b) * moyQuantumFact (N - a)) =
        (moyQuantumBinom (a + b) a * moyQuantumFact a * moyQuantumFact b) *
          (moyQuantumBinom N (a + b) * moyQuantumFact (a + b) *
            moyQuantumFact (N - (a + b))) * moyQuantumFact (N - a) := by ring
    _ = moyQuantumFact (a + b) * moyQuantumFact N * moyQuantumFact (N - a) := by rw [h1, h2]
    _ = moyQuantumFact (a + b) *
          (moyQuantumBinom N a * moyQuantumFact a * moyQuantumFact (N - a)) *
          (moyQuantumBinom (N - a) b * moyQuantumFact b *
            moyQuantumFact (N - (a + b))) := by rw [h3, h4]
    _ = moyQuantumBinom N a * moyQuantumBinom (N - a) b *
          (moyQuantumFact a * moyQuantumFact b * moyQuantumFact (N - (a + b)) *
            moyQuantumFact (a + b) * moyQuantumFact (N - a)) := by ring

/-- Laurent inversion symmetry `invert ⟦N; k⟧_q = ⟦N; k⟧_q` for all `N, k : ℕ`. -/
@[simp, grind =]
theorem invert_moyQuantumBinom (N k : ℕ) :
    LaurentPolynomial.invert (moyQuantumBinom N k) = moyQuantumBinom N k := by
  rcases le_or_gt k N with hk | hgt
  · apply mul_right_cancel₀
      (mul_ne_zero (moyQuantumFact_ne_zero k) (moyQuantumFact_ne_zero (N - k)))
    have h := congrArg LaurentPolynomial.invert (moyQuantumBinom_mul_fact hk)
    rw [map_mul, map_mul, invert_moyQuantumFact, invert_moyQuantumFact, invert_moyQuantumFact] at h
    calc
      LaurentPolynomial.invert (moyQuantumBinom N k) *
            (moyQuantumFact k * moyQuantumFact (N - k)) =
          LaurentPolynomial.invert (moyQuantumBinom N k) *
            moyQuantumFact k * moyQuantumFact (N - k) := by ring
      _ = moyQuantumFact N := h
      _ = moyQuantumBinom N k * (moyQuantumFact k * moyQuantumFact (N - k)) := by
          rw [← moyQuantumBinom_mul_fact hk]; ring
  · rw [moyQuantumBinom_of_lt hgt, map_zero]

private lemma moyQuantumBinom_nonnegTSum (N k : ℕ) : NonnegTSum (moyQuantumBinom N k) := by
  induction N generalizing k with
  | zero =>
    rcases k with _ | k
    · exact ⟨[0], by simp⟩
    · exact ⟨[], by simp⟩
  | succ m ih =>
    rcases k with _ | k
    · exact ⟨[0], by simp⟩
    · obtain ⟨L₁, hL₁⟩ := ih k
      obtain ⟨L₂, hL₂⟩ := ih (k + 1)
      refine ⟨L₁.map (-((m : ℤ) - (k : ℤ)) + ·) ++ L₂.map (((k : ℤ) + 1) + ·), ?_⟩
      rw [moyQuantumBinom_succ_succ, hL₁, hL₂, T_mul_list_sum, T_mul_list_sum,
        List.map_append, List.sum_append]

/-- Every Laurent coefficient of `⟦N; k⟧_q` is nonnegative (`⟦N; k⟧_q ∈ ℕ[q, q⁻¹]`). -/
theorem coeff_moyQuantumBinom_nonneg (N k : ℕ) (d : ℤ) :
    0 ≤ (moyQuantumBinom N k).coeff d :=
  coeff_nonneg_of_nonnegTSum (moyQuantumBinom_nonnegTSum N k) d

/-- Evaluating `⟦N; k⟧_q` at `q = 1` recovers the classical binomial coefficient `N.choose k`. -/
@[simp, grind =]
theorem eval_one_moyQuantumBinom (N k : ℕ) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) (moyQuantumBinom N k) = (N.choose k : ℤ) := by
  induction N generalizing k with
  | zero =>
    rcases k with _ | k <;> simp
  | succ m ih =>
    rcases k with _ | k
    · simp
    · rw [moyQuantumBinom_succ_succ, map_add, map_mul, map_mul, LaurentPolynomial.eval₂_T,
        LaurentPolynomial.eval₂_T, one_zpow, one_zpow, Units.val_one, one_mul, one_mul, ih k,
        ih (k + 1), Nat.choose_succ_succ]
      push_cast
      ring

/-- **Euler's Planar MOY Web Reduction Theorem**: in every finite planar bipartite trivalent graph
with `V` vertices, `E` edges, and `F` faces satisfying `3 V = 2 E`, Euler's bound
`V + F ≥ E + 2`, even face degrees `deg f ≥ 2`, and handshake sum `∑ f, deg f = 2 E`, there exists
a digon (`deg f = 2`) or square (`deg f = 4`) face, ensuring termination of the MOY planar web
reduction algorithm. -/
theorem exists_digon_or_square_of_planar_bipartite_trivalent {V E F : ℕ}
    (hTriv : 3 * V = 2 * E) (hEuler : E + 2 ≤ V + F) (deg : Fin F → ℕ)
    (hEven : ∀ f, Even (deg f)) (hGeTwo : ∀ f, 2 ≤ deg f)
    (hSum : ∑ f : Fin F, deg f = 2 * E) :
    ∃ f : Fin F, deg f = 2 ∨ deg f = 4 := by
  by_contra hNone
  push Not at hNone
  have hGeSix : ∀ f : Fin F, 6 ≤ deg f := by
    intro f
    obtain ⟨k, hk⟩ := hEven f
    have h2 := hGeTwo f
    have ⟨hne2, hne4⟩ := hNone f
    omega
  have hLow : F * 6 ≤ ∑ f : Fin F, deg f := by
    simpa using Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) ↦ hGeSix f)
  omega

/-- Sharpness witness for `exists_digon_or_square_of_planar_bipartite_trivalent`: on a genus-one
torus (`V = 2, E = 3, F = 1`, `V - E + F = 0`), a bipartite trivalent theta graph embeds with a
single hexagonal face of degree `6` and zero digon or square faces. -/
theorem toroidal_bipartite_trivalent_sharpness :
    3 * 2 = 2 * 3 ∧
      2 + 1 < 3 + 2 ∧
      (∀ f : Fin 1, Even ((fun _ : Fin 1 ↦ 6) f) ∧ 2 ≤ (fun _ : Fin 1 ↦ 6) f) ∧
      (∑ f : Fin 1, (fun _ : Fin 1 ↦ 6) f) = 2 * 3 ∧
      ¬ ∃ f : Fin 1, (fun _ : Fin 1 ↦ 6) f = 2 ∨ (fun _ : Fin 1 ↦ 6) f = 4 := by
  refine ⟨by norm_num, by norm_num, fun _ ↦ ⟨⟨3, rfl⟩, by norm_num⟩, by simp, ?_⟩
  rintro ⟨_, h | h⟩ <;> norm_num at h

/-! ### 2. Khovanov–Rozansky Circle Jacobi Algebras, Gornik Deformations, and Koszul Arcs -/

/-- The $\mathfrak{sl}_N$ Khovanov–Rozansky circle Jacobi algebra
`A_N(R) = R[X] / (X^N)` associated with the edge potential `X^{N+1}`. -/
abbrev KhrCircleAlgebra (R : Type u) [CommRing R] (N : ℕ) : Type u :=
  AdjoinRoot (Polynomial.X ^ N : R[X])

/-- Quantum degree `1 - N + 2k` of the `k`-th monomial basis element `X^k{1 - N}` in
`KhrCircleAlgebra R N`. -/
def khrCircleQDeg (N : ℕ) (k : Fin N) : ℤ :=
  1 - (N : ℤ) + 2 * (k.val : ℤ)

/-- Definitional formula for `khrCircleQDeg`. -/
theorem khrCircleQDeg_def (N : ℕ) (k : Fin N) :
    khrCircleQDeg N k = 1 - (N : ℤ) + 2 * (k.val : ℤ) := by rfl

/-- Graded quantum dimension `∑_{k=0}^{N-1} q^{1 - N + 2k}` of the $\mathfrak{sl}_N$ unknot
state module `KhrCircleAlgebra R N`. -/
def khrUnknotPoincare (N : ℕ) : ℤ[T;T⁻¹] :=
  ∑ k : Fin N, LaurentPolynomial.T (khrCircleQDeg N k)

/-- Definitional formula for `khrUnknotPoincare`. -/
theorem khrUnknotPoincare_def (N : ℕ) :
    khrUnknotPoincare N = ∑ k : Fin N, LaurentPolynomial.T (khrCircleQDeg N k) := by rfl

/-- The graded quantum dimension of `KhrCircleAlgebra R N` equals `[N]_q`. -/
@[simp, grind =]
theorem khrUnknotPoincare_eq_moyQuantumInt (N : ℕ) :
    khrUnknotPoincare N = moyQuantumInt N := by
  rw [khrUnknotPoincare_def, moyQuantumInt_def]
  simp_rw [khrCircleQDeg_def]
  exact Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ (LaurentPolynomial.T (1 - (N : ℤ) + 2 * (k : ℤ)) : ℤ[T;T⁻¹])) N

/-- Over any field `K`, `KhrCircleAlgebra K N = K[X] / (X^N)` has vector-space dimension `N`. -/
theorem finrank_khrCircleAlgebra (K : Type u) [Field K] (N : ℕ) :
    Module.finrank K (KhrCircleAlgebra K N) = N := by
  have hm : (Polynomial.X ^ N : K[X]).Monic := Polynomial.monic_X_pow N
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' hm), Fintype.card_fin,
    Polynomial.natDegree_X_pow]

/-- Gornik's deformed $\mathfrak{sl}_N$ circle algebra `R[X] / (X^N - β^N)` associated with the
filtered potential `X^{N+1} - (N + 1) β^N X`. -/
abbrev GornikCircleAlgebra (R : Type u) [CommRing R] (N : ℕ) (β : R) : Type u :=
  AdjoinRoot (Polynomial.X ^ N - Polynomial.C (β ^ N) : R[X])

/-- Over any field `K` and `N ≥ 1`, `GornikCircleAlgebra K N β` has vector-space dimension `N`. -/
theorem finrank_gornikCircleAlgebra (K : Type u) [Field K] {N : ℕ} (hN : 1 ≤ N) (β : K) :
    Module.finrank K (GornikCircleAlgebra K N β) = N := by
  have hm : (Polynomial.X ^ N - Polynomial.C (β ^ N) : K[X]).Monic :=
    Polynomial.monic_X_pow_sub_C (β ^ N) (by omega)
  have hdeg : (Polynomial.X ^ N - Polynomial.C (β ^ N) : K[X]).natDegree = N := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    omega
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' hm), Fintype.card_fin, hdeg]

/-- At `β = 0` and `N ≥ 1`, `GornikCircleAlgebra R N 0` is canonically `R`-algebra isomorphic to
`KhrCircleAlgebra R N`. -/
def gornikCircleAlgebraZeroAlgEquiv (R : Type u) [CommRing R] {N : ℕ} (hN : 1 ≤ N) :
    GornikCircleAlgebra R N 0 ≃ₐ[R] KhrCircleAlgebra R N :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom (Polynomial.X ^ N - Polynomial.C ((0 : R) ^ N) : R[X])
      (Algebra.ofId R (KhrCircleAlgebra R N))
      (AdjoinRoot.root (Polynomial.X ^ N : R[X]))
      (by
        have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ N : R[X])
        rw [Polynomial.eval₂_X_pow] at hr
        rw [zero_pow (by omega), map_zero, sub_zero, Polynomial.eval₂_X_pow]
        exact hr))
    (AdjoinRoot.liftAlgHom (Polynomial.X ^ N : R[X])
      (Algebra.ofId R (GornikCircleAlgebra R N 0))
      (AdjoinRoot.root (Polynomial.X ^ N - Polynomial.C ((0 : R) ^ N) : R[X]))
      (by
        have hr :=
          AdjoinRoot.eval₂_root (Polynomial.X ^ N - Polynomial.C ((0 : R) ^ N) : R[X])
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
        rw [Polynomial.eval₂_X_pow, sub_eq_zero.mp hr]
        exact (congrArg (algebraMap R _) (zero_pow (by omega))).trans (map_zero _)))
    (AdjoinRoot.algHom_ext (by simp))
    (AdjoinRoot.algHom_ext (by simp))

/-- At `N = 2`, `KhrCircleAlgebra R 2 = R[X] / (X^2)` is canonically `R`-algebra isomorphic to
Khovanov's Frobenius algebra `QuadraticAlgebra R 0 0`. -/
def khrCircleAlgebraTwoAlgEquiv (R : Type u) [CommRing R] :
    KhrCircleAlgebra R 2 ≃ₐ[R] QuadraticAlgebra R 0 0 :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 : R[X]) (Algebra.ofId R (QuadraticAlgebra R 0 0))
      QuadraticAlgebra.omega (by ext <;> simp [sq]))
    (QuadraticAlgebra.lift ⟨AdjoinRoot.root (Polynomial.X ^ 2 : R[X]), by
      have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 : R[X])
      rw [Polynomial.eval₂_X_pow] at hr
      change AdjoinRoot.root (Polynomial.X ^ 2 : R[X]) *
        AdjoinRoot.root (Polynomial.X ^ 2 : R[X]) = (0 : R) • 1 + (0 : R) • _
      rw [← sq, hr]
      simp⟩)
    (QuadraticAlgebra.algHom_ext (by simp))
    (AdjoinRoot.algHom_ext (by simp))

/-- At `N = 2`, `GornikCircleAlgebra R 2 β = R[X] / (X^2 - β^2)` is canonically `R`-algebra
isomorphic to Lee's deformed algebra `QuadraticAlgebra R (β ^ 2) 0`. -/
def gornikCircleAlgebraTwoAlgEquiv (R : Type u) [CommRing R] (β : R) :
    GornikCircleAlgebra R 2 β ≃ₐ[R] QuadraticAlgebra R (β ^ 2) 0 :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 - Polynomial.C (β ^ 2) : R[X])
      (Algebra.ofId R (QuadraticAlgebra R (β ^ 2) 0))
      QuadraticAlgebra.omega (by ext <;> simp [sq]))
    (QuadraticAlgebra.lift ⟨AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (β ^ 2) : R[X]), by
      have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (β ^ 2) : R[X])
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
      rw [← sq, sub_eq_zero.mp hr, zero_smul, add_zero, Algebra.smul_def, mul_one]
      rfl⟩)
    (QuadraticAlgebra.algHom_ext (by simp))
    (AdjoinRoot.algHom_ext (by simp))

/-- Gornik's deformed polynomial `X^N - β^N` is separable over any field `K` whenever `1 ≤ N`,
`β ≠ 0`, and `(N : K) ≠ 0`, ensuring generic semisimplicity of Gornik cohomology. -/
theorem separable_gornikPolynomial {K : Type u} [Field K] {N : ℕ} (hN : 1 ≤ N) {β : K}
    (hβ : β ≠ 0) (hchar : (N : K) ≠ 0) :
    Polynomial.Separable (Polynomial.X ^ N - Polynomial.C (β ^ N)) := by
  refine ⟨Polynomial.C (-(β ^ N)⁻¹), Polynomial.C (((N : K) * β ^ N)⁻¹) * Polynomial.X, ?_⟩
  rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
  have hβN : β ^ N ≠ 0 := pow_ne_zero N hβ
  have hpow : (Polynomial.X : K[X]) * Polynomial.X ^ (N - 1) = Polynomial.X ^ N := by
    rw [← pow_succ', show N - 1 + 1 = N by omega]
  have h1 :
      Polynomial.C (-(β ^ N)⁻¹) * (Polynomial.X ^ N - Polynomial.C (β ^ N)) =
        Polynomial.C (-(β ^ N)⁻¹) * Polynomial.X ^ N +
          Polynomial.C ((β ^ N)⁻¹ * β ^ N) := by
    rw [mul_sub, ← Polynomial.C_mul, neg_mul]
    simp only [Polynomial.C_neg]
    ring
  have h2 :
      Polynomial.C (((N : K) * β ^ N)⁻¹) * Polynomial.X *
          (Polynomial.C (N : K) * Polynomial.X ^ (N - 1)) =
        Polynomial.C (((N : K) * β ^ N)⁻¹ * (N : K)) * Polynomial.X ^ N := by
    calc
      Polynomial.C (((N : K) * β ^ N)⁻¹) * Polynomial.X *
            (Polynomial.C (N : K) * Polynomial.X ^ (N - 1)) =
          (Polynomial.C (((N : K) * β ^ N)⁻¹) * Polynomial.C (N : K)) *
            (Polynomial.X * Polynomial.X ^ (N - 1)) := by ring
      _ = Polynomial.C (((N : K) * β ^ N)⁻¹ * (N : K)) * Polynomial.X ^ N := by
          rw [← Polynomial.C_mul, hpow]
  have hc1 : -(β ^ N)⁻¹ + ((N : K) * β ^ N)⁻¹ * (N : K) = 0 := by
    field_simp [hβN, hchar]
    ring
  rw [h1, h2]
  calc
    Polynomial.C (-(β ^ N)⁻¹) * Polynomial.X ^ N + Polynomial.C ((β ^ N)⁻¹ * β ^ N) +
          Polynomial.C (((N : K) * β ^ N)⁻¹ * (N : K)) * Polynomial.X ^ N =
        (Polynomial.C (-(β ^ N)⁻¹) + Polynomial.C (((N : K) * β ^ N)⁻¹ * (N : K))) *
          Polynomial.X ^ N + Polynomial.C ((β ^ N)⁻¹ * β ^ N) := by ring
    _ = 1 := by
        rw [← Polynomial.C_add, hc1, map_zero, zero_mul, zero_add, inv_mul_cancel₀ hβN, map_one]

/-- Divided-difference polynomial `∑_{k=0}^N X_true^k X_false^{N-k} ∈ R[X_false, X_true]` factoring
the $\mathfrak{sl}_N$ arc potential `X_true^{N+1} - X_false^{N+1}`. -/
def khrDividedDiff (R : Type u) [CommRing R] (N : ℕ) : MvPolynomial Bool R :=
  ∑ k ∈ Finset.range (N + 1),
    MvPolynomial.X true ^ k * MvPolynomial.X false ^ (N - k)

/-- Open-arc $\mathfrak{sl}_N$ Khovanov–Rozansky potential `X_true^{N+1} - X_false^{N+1}` in
`MvPolynomial Bool R`. -/
def khrArcPotential (R : Type u) [CommRing R] (N : ℕ) : MvPolynomial Bool R :=
  MvPolynomial.X true ^ (N + 1) - MvPolynomial.X false ^ (N + 1)

/-- Exact factorization `(X_true - X_false) * khrDividedDiff R N = X_true^{N+1} - X_false^{N+1}`. -/
theorem mul_khrDividedDiff (R : Type u) [CommRing R] (N : ℕ) :
    (MvPolynomial.X true - MvPolynomial.X false) * khrDividedDiff R N =
      khrArcPotential R N := by
  rw [khrDividedDiff, khrArcPotential]
  induction N with
  | zero => simp
  | succ m ih =>
    have hsplit :
        (∑ k ∈ Finset.range (m + 2),
            (MvPolynomial.X true : MvPolynomial Bool R) ^ k *
              MvPolynomial.X false ^ (m + 1 - k)) =
          MvPolynomial.X false *
            (∑ k ∈ Finset.range (m + 1),
              MvPolynomial.X true ^ k * MvPolynomial.X false ^ (m - k)) +
            MvPolynomial.X true ^ (m + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : k < m + 1 := Finset.mem_range.mp hk
      rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
      ring
    rw [hsplit]
    linear_combination MvPolynomial.X false * ih

/-- Closing an open arc by identifying incoming and outgoing variables `X_true, X_false ↦ X`
specializes `khrDividedDiff R N` to `(N + 1) X^N`, recovering the circle Jacobi relation. -/
theorem aeval_close_khrDividedDiff (R : Type u) [CommRing R] (N : ℕ) :
    MvPolynomial.aeval (fun _ : Bool ↦ (Polynomial.X : R[X])) (khrDividedDiff R N) =
      ((N + 1 : ℕ) : R[X]) * Polynomial.X ^ N := by
  rw [khrDividedDiff, map_sum]
  have hterm :
      ∀ k ∈ Finset.range (N + 1),
        (Polynomial.X : R[X]) ^ k * Polynomial.X ^ (N - k) = Polynomial.X ^ N := by
    intro k hk
    have hle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← pow_add, Nat.add_sub_of_le hle]
  simp only [map_mul, map_pow, MvPolynomial.aeval_X]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Canonical rank-one Koszul arc matrix factorization in `TauCeti.MatrixFactorization` over
`MvPolynomial Bool R` with curvature `khrArcPotential R N`. -/
def khrArcFactorization (R : Type u) [CommRing R] (N : ℕ) :
    TauCeti.MatrixFactorization (MvPolynomial Bool R) (khrArcPotential R N) :=
  TauCeti.MatrixFactorization.rankOne
    (MvPolynomial.X true - MvPolynomial.X false) (khrDividedDiff R N)
    (mul_khrDividedDiff R N)

/-- The homotopy annihilator ideal of the Koszul arc matrix factorization `khrArcFactorization R N`
equals `(X_true - X_false, khrDividedDiff R N)`. -/
theorem homotopyAnnihilator_khrArcFactorization (R : Type u) [CommRing R] (N : ℕ) :
    TauCeti.MatrixFactorization.homotopyAnnihilator (khrArcFactorization R N) =
      Ideal.span {MvPolynomial.X true - MvPolynomial.X false, khrDividedDiff R N} :=
  TauCeti.MatrixFactorization.homotopyAnnihilator_rankOne
    (MvPolynomial.X true - MvPolynomial.X false) (khrDividedDiff R N)
    (mul_khrDividedDiff R N)

/-! ### 3. $\mathfrak{sl}_N$ Link Polynomials, Triply-Graded Specialization, and $s_N$-Formulas -/

/-- Unreduced $\mathfrak{sl}_N$ Jones–Reshetikhin–Turaev / MOY link polynomial
`P_N(β; q) ∈ ℤ[q, q⁻¹]` of a braid presentation `β : TauCeti.MarkovBraid`. -/
def slNLinkPolynomial (N : ℕ) (β : TauCeti.MarkovBraid) : ℤ[T;T⁻¹] :=
  β.jimboTrace (N := N) laurentTUnit

/-- Definitional formula for `slNLinkPolynomial`. -/
theorem slNLinkPolynomial_def (N : ℕ) (β : TauCeti.MarkovBraid) :
    slNLinkPolynomial N β = β.jimboTrace (N := N) laurentTUnit := by rfl

/-- Markov equivalence preserves `slNLinkPolynomial`. -/
theorem slNLinkPolynomial_eq_of_markovEquiv {N : ℕ} {β γ : TauCeti.MarkovBraid}
    (h : TauCeti.MarkovEquiv β γ) : slNLinkPolynomial N β = slNLinkPolynomial N γ :=
  h.jimboTrace_eq laurentTUnit

/-- Descent of `slNLinkPolynomial` to the link-isotopy quotient `PaperLib.MarkovQuotient`. -/
def quotientSlNLinkPolynomial (N : ℕ) (x : PaperLib.MarkovQuotient) : ℤ[T;T⁻¹] :=
  Quotient.liftOn x (slNLinkPolynomial N) fun _ _ h ↦ slNLinkPolynomial_eq_of_markovEquiv h

/-- Evaluation of `quotientSlNLinkPolynomial` on a Markov-braid class. -/
@[simp, grind =]
theorem quotientSlNLinkPolynomial_toMarkovQuotient (N : ℕ) (β : TauCeti.MarkovBraid) :
    quotientSlNLinkPolynomial N (PaperLib.MarkovBraid.toMarkovQuotient β) =
      slNLinkPolynomial N β := by rfl

/-- On the one-strand unknot `⟨0, 1⟩`, `slNLinkPolynomial N` equals `[N]_q`. -/
@[simp, grind =]
theorem slNLinkPolynomial_unknot (N : ℕ) :
    slNLinkPolynomial N ⟨0, 1⟩ = moyQuantumInt N := by
  rw [slNLinkPolynomial_def, TauCeti.MarkovBraid.jimboTrace_one, pow_one,
    moyQuantumInt_eq_sum_jimboWeight]

/-- Oriented $\mathfrak{sl}_N$ MOY/HOMFLY skein relation
`q^N P_N(L_+) - q^{-N} P_N(L_-) = (q - q⁻¹) P_N(L_0)`. -/
theorem slNLinkPolynomial_skein (N : ℕ) {n : ℕ} (b c : TauCeti.BraidGroup (n + 1)) (i : Fin n) :
    LaurentPolynomial.T (N : ℤ) *
          slNLinkPolynomial N ⟨n, b * TauCeti.BraidGroup.sigma (n := n + 1) i * c⟩ -
        LaurentPolynomial.T (-(N : ℤ)) *
          slNLinkPolynomial N ⟨n, b * (TauCeti.BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩ =
      (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * slNLinkPolynomial N ⟨n, b * c⟩ := by
  have h := TauCeti.MarkovBraid.jimboTrace_skein (N := N) laurentTUnit b c i
  have hp1 : ((laurentTUnit ^ N : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T (N : ℤ) := by
    simp
  have hp2 : (((laurentTUnit⁻¹) ^ N : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) =
      LaurentPolynomial.T (-(N : ℤ)) := by
    rw [inv_pow, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, coe_laurentTUnit_zpow]
    congr 1; ring
  simpa only [slNLinkPolynomial_def, hp1, hp2, coe_laurentTUnit, coe_laurentTUnit_inv] using h

/-- Evaluating `slNLinkPolynomial N β` at `q : Rˣ` equals specializing `β.ringHomfly R` at
`(q ^ N, u)` whenever `(u : R) = q - q⁻¹`. -/
theorem eval₂_slNLinkPolynomial_eq_eval₂_ringHomfly {R : Type*} [CommRing R] (N : ℕ) (q u : Rˣ)
    (hu : (u : R) = (q : R) - ((q⁻¹ : Rˣ) : R)) (β : TauCeti.MarkovBraid) :
    LaurentPolynomial.eval₂ (Int.castRingHom R) q (slNLinkPolynomial N β) =
      LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id R) u) (q ^ N)
        (β.ringHomfly R) := by
  have hq :
      LaurentPolynomial.eval₂ (Int.castRingHom R) q (laurentTUnit : ℤ[T;T⁻¹]) = (q : R) := by
    rw [coe_laurentTUnit, LaurentPolynomial.eval₂_T, zpow_one]
  rw [slNLinkPolynomial_def,
    PaperLib.MarkovBraid.map_jimboTrace (LaurentPolynomial.eval₂ (Int.castRingHom R) q) β hq,
    ← TauCeti.MarkovBraid.eval₂_ringHomfly_jimbo N q u hu β]

/-- Quotient counterpart of `eval₂_slNLinkPolynomial_eq_eval₂_ringHomfly` on
`PaperLib.MarkovQuotient`. -/
theorem eval₂_quotientSlNLinkPolynomial_eq_eval₂_ringHomfly {R : Type*} [CommRing R] (N : ℕ)
    (q u : Rˣ) (hu : (u : R) = (q : R) - ((q⁻¹ : Rˣ) : R)) (x : PaperLib.MarkovQuotient) :
    LaurentPolynomial.eval₂ (Int.castRingHom R) q (quotientSlNLinkPolynomial N x) =
      LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id R) u) (q ^ N)
        (TauCeti.MarkovQuotient.ringHomfly R x) := by
  obtain ⟨β, rfl⟩ := PaperLib.MarkovBraid.toMarkovQuotient_surjective x
  rw [quotientSlNLinkPolynomial_toMarkovQuotient,
    TauCeti.MarkovQuotient.ringHomfly_toMarkovQuotient]
  exact eval₂_slNLinkPolynomial_eq_eval₂_ringHomfly N q u hu β

/-- Bigraded Euler characteristic `∑_{(i, j) ∈ S} (-1)^i rk(i, j) q^j ∈ ℤ[q, q⁻¹]` of a
finitely supported bigraded dimension table `rk : ℤ × ℤ → ℕ`. -/
def bigradedEulerChar (S : Finset (ℤ × ℤ)) (rk : ℤ × ℤ → ℕ) : ℤ[T;T⁻¹] :=
  ∑ p ∈ S, ((-1 : ℤ) ^ p.1.natAbs * (rk p : ℤ)) • LaurentPolynomial.T p.2

/-- Triply-graded HOMFLY-PT Euler characteristic
`∑_{(i, j, k) ∈ S} (-1)^k rk(i, j, k) a^j q^i ∈ (ℤ[q, q⁻¹])[a, a⁻¹]` of a finitely supported
triply-graded dimension table `rk : ℤ × ℤ × ℤ → ℕ`. -/
def triplyGradedHomflyPoincare (S : Finset (ℤ × ℤ × ℤ)) (rk : ℤ × ℤ × ℤ → ℕ) :
    LaurentPolynomial ℤ[T;T⁻¹] :=
  ∑ p ∈ S, ((-1 : ℤ) ^ p.2.2.natAbs * (rk p : ℤ)) •
    (LaurentPolynomial.C (LaurentPolynomial.T p.1) * LaurentPolynomial.T p.2.1)

/-- Ring homomorphism specializing `(ℤ[q, q⁻¹])[a, a⁻¹] → ℤ[q, q⁻¹]` along `a ↦ q^N`, matching
Rasmussen's $\mathfrak{sl}_N$ grading collapse `j_N = i + N j`. -/
def specializeHomflySlN (N : ℕ) : LaurentPolynomial ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) (laurentTUnit ^ N)

/-- Specializing `triplyGradedHomflyPoincare` along `a ↦ q^N` collapses tridegree `(i, j, k)` to
quantum degree `i + N j`, matching the `E_1` page of Rasmussen's spectral sequence
`HHH(L) ⇒ KhR_N(L)`. -/
theorem specializeHomflySlN_triplyGradedHomflyPoincare (N : ℕ) (S : Finset (ℤ × ℤ × ℤ))
    (rk : ℤ × ℤ × ℤ → ℕ) :
    specializeHomflySlN N (triplyGradedHomflyPoincare S rk) =
      ∑ p ∈ S, ((-1 : ℤ) ^ p.2.2.natAbs * (rk p : ℤ)) •
        LaurentPolynomial.T (p.1 + (N : ℤ) * p.2.1) := by
  rw [triplyGradedHomflyPoincare, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hm : specializeHomflySlN N
      (LaurentPolynomial.C (LaurentPolynomial.T p.1) * LaurentPolynomial.T p.2.1) =
      LaurentPolynomial.T (p.1 + (N : ℤ) * p.2.1) := by
    rw [specializeHomflySlN, map_mul, LaurentPolynomial.eval₂_C, RingHom.id_apply,
      LaurentPolynomial.eval₂_T, ← zpow_natCast laurentTUnit N, ← zpow_mul,
      coe_laurentTUnit_zpow, ← LaurentPolynomial.T_add]
  rw [map_zsmul, hm]

/-- Bennequin / Gornik–Lobb–Wu positive-braid $s_N$-formula
`(N - 1) * (sl(β) + 1) ∈ ℤ` on a closed braid `β : TauCeti.MarkovBraid`. -/
def positiveBraidSnFormula (N : ℕ) (β : TauCeti.MarkovBraid) : ℤ :=
  ((N : ℤ) - 1) * (PaperLib.MarkovBraid.selfLinking β + 1)

/-- Definitional formula for `positiveBraidSnFormula`. -/
theorem positiveBraidSnFormula_def (N : ℕ) (β : TauCeti.MarkovBraid) :
    positiveBraidSnFormula N β =
      ((N : ℤ) - 1) * (PaperLib.MarkovBraid.selfLinking β + 1) := by rfl

/-- Normalized Bennequin / Gornik–Lobb–Wu positive-braid slice-torus formula
`s_N(β) / (2(N - 1)) ∈ ℝ` for `2 ≤ N` on a closed braid `β : TauCeti.MarkovBraid`. -/
def positiveBraidSTildeFormula (N : ℕ) (_hN : 2 ≤ N) (β : TauCeti.MarkovBraid) : ℝ :=
  (positiveBraidSnFormula N β : ℝ) / (2 * ((N : ℝ) - 1))

/-- Definitional formula for `positiveBraidSTildeFormula`. -/
theorem positiveBraidSTildeFormula_def (N : ℕ) (hN : 2 ≤ N) (β : TauCeti.MarkovBraid) :
    positiveBraidSTildeFormula N hN β =
      (positiveBraidSnFormula N β : ℝ) / (2 * ((N : ℝ) - 1)) := by rfl

/-- On a positive closed braid word `w : TauCeti.BraidWord (m + 1)` on `m + 1` strands,
`positiveBraidSnFormula N ⟨m, w.toBraid⟩ = (N - 1) * (w.length - m)`. -/
theorem positiveBraidSnFormula_of_isPositive (N : ℕ) {m : ℕ} {w : TauCeti.BraidWord (m + 1)}
    (hw : w.IsPositive) :
    positiveBraidSnFormula N ⟨m, w.toBraid⟩ = ((N : ℤ) - 1) * ((w.length : ℤ) - (m : ℤ)) := by
  rw [positiveBraidSnFormula_def, PaperLib.BraidWord.IsPositive.selfLinking_toBraid hw]
  ring

/-- On a positive closed braid word `w : TauCeti.BraidWord (m + 1)` and `2 ≤ N`,
`positiveBraidSTildeFormula N hN ⟨m, w.toBraid⟩ = (w.length - m) / 2` independently of `N`. -/
theorem positiveBraidSTildeFormula_of_isPositive {N : ℕ} (hN : 2 ≤ N) {m : ℕ}
    {w : TauCeti.BraidWord (m + 1)} (hw : w.IsPositive) :
    positiveBraidSTildeFormula N hN ⟨m, w.toBraid⟩ = ((w.length : ℝ) - (m : ℝ)) / 2 := by
  rw [positiveBraidSTildeFormula_def, positiveBraidSnFormula_of_isPositive N hw]
  have hNne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  push_cast
  field_simp [hNne]

/-- On the two-strand torus braid `twoStrand m` (`m : ℤ`),
`positiveBraidSnFormula N (twoStrand m) = (N - 1) * (m - 1)`. -/
theorem positiveBraidSnFormula_twoStrand (N : ℕ) (m : ℤ) :
    positiveBraidSnFormula N (TauCeti.MarkovBraid.twoStrand m) =
      ((N : ℤ) - 1) * (m - 1) := by
  rw [positiveBraidSnFormula_def, _root_.MarkovBraid.selfLinking_twoStrand]
  ring

/-- On the two-strand torus braid `twoStrand m` (`m : ℤ`) and `2 ≤ N`,
`positiveBraidSTildeFormula N hN (twoStrand m) = (m - 1) / 2` independently of `N`. -/
theorem positiveBraidSTildeFormula_twoStrand {N : ℕ} (hN : 2 ≤ N) (m : ℤ) :
    positiveBraidSTildeFormula N hN (TauCeti.MarkovBraid.twoStrand m) =
      ((m : ℝ) - 1) / 2 := by
  rw [positiveBraidSTildeFormula_def, positiveBraidSnFormula_twoStrand]
  have hNne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  push_cast
  field_simp [hNne]

/-- For the positive trefoil braid `twoStrand 3`,
`positiveBraidSnFormula N (twoStrand 3) = 2 * (N - 1)`. -/
@[simp, grind =]
theorem positiveBraidSnFormula_trefoil (N : ℕ) :
    positiveBraidSnFormula N (TauCeti.MarkovBraid.twoStrand 3) = 2 * ((N : ℤ) - 1) := by
  rw [positiveBraidSnFormula_twoStrand]
  ring

/-- For the positive trefoil braid `twoStrand 3` and `2 ≤ N`,
`positiveBraidSTildeFormula N hN (twoStrand 3) = 1`. -/
@[simp, grind =]
theorem positiveBraidSTildeFormula_trefoil {N : ℕ} (hN : 2 ≤ N) :
    positiveBraidSTildeFormula N hN (TauCeti.MarkovBraid.twoStrand 3) = 1 := by
  rw [positiveBraidSTildeFormula_twoStrand]
  norm_num

/- Non-vacuity check under standard Lean axioms: for every `N ≥ 2`, the unknot $\mathfrak{sl}_N$
Jacobi algebra `KhrCircleAlgebra ℚ N` has total dimension `N` and graded dimension `[N]_q`, the
Koszul arc matrix factorization `khrArcFactorization ℚ N` has homotopy annihilator
`(X_true - X_false, khrDividedDiff ℚ N)`, and on the positive trefoil braid `twoStrand 3` one has
`positiveBraidSnFormula N (twoStrand 3) = 2 * (N - 1)`,
`positiveBraidSTildeFormula N hN (twoStrand 3) = 1`, and
`positiveBraidSnFormula 2 (twoStrand 3) = 2`. -/
example {N : ℕ} (hN : 2 ≤ N) :
    Module.finrank ℚ (KhrCircleAlgebra ℚ N) = N ∧
      khrUnknotPoincare N = moyQuantumInt N ∧
      TauCeti.MatrixFactorization.homotopyAnnihilator (khrArcFactorization ℚ N) =
        Ideal.span {MvPolynomial.X true - MvPolynomial.X false, khrDividedDiff ℚ N} ∧
      positiveBraidSnFormula N (TauCeti.MarkovBraid.twoStrand 3) = 2 * ((N : ℤ) - 1) ∧
      positiveBraidSTildeFormula N hN (TauCeti.MarkovBraid.twoStrand 3) = 1 ∧
      positiveBraidSnFormula 2 (TauCeti.MarkovBraid.twoStrand 3) = 2 := by
  refine ⟨finrank_khrCircleAlgebra ℚ N, khrUnknotPoincare_eq_moyQuantumInt N,
    homotopyAnnihilator_khrArcFactorization ℚ N, positiveBraidSnFormula_trefoil N,
    positiveBraidSTildeFormula_trefoil hN, ?_⟩
  rw [positiveBraidSnFormula_trefoil]
  norm_num

end PaperLib.KnotTheory.Khovanov
