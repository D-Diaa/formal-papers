module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Homogeneous Partial Fraction Decomposition

Algebraic partial fraction decomposition for products of distinct linear factors
$\prod_{i=1}^n (a_i + x)^{-1}$ over an arbitrary field $F$, together with the vanishing sum
identity $\sum_{i=1}^n \mu_i = 0$ for $n \ge 2$ distinct poles.

## Main declarations

- `Polynomial.homogeneousPartialFractionCoeff`: explicit partial fraction residue
  $\mu_i = \prod_{j \neq i} (a_j - a_i)^{-1}$.
- `Polynomial.prod_add_inv_eq_sum_div`: partial fraction identity
  $\prod_{i=1}^n (a_i + x)^{-1} = \sum_{i=1}^n \mu_i / (a_i + x)$ for $n \ge 1$ pairwise distinct
  elements $a_1, \dots, a_n \in F$.
- `Polynomial.exists_prod_add_inv_eq_sum_div`: existential formulation of the decomposition.
- `Polynomial.sum_homogeneousPartialFractionCoeff_eq_zero`: vanishing identity
  $\sum_{i=1}^n \mu_i = 0$ for $n \ge 2$ pairwise distinct elements.
- `Polynomial.exists_homogeneousPartialFraction_witness`: explicit non-degenerate witness over
  $\mathbb{Q}$ for $n = 2$.

## Implementation notes

The proof constructs the Lagrange-type interpolating polynomial
$P(X) = \sum_{i=1}^n \mu_i \prod_{j \neq i} (X + a_j)$ of degree at most $n - 1$, shows that
$P(-a_k) = 1$ for all $k$, and deduces $P = 1$ by root counting over the field $F$. All results
hold under standard Lean axioms.
-/

namespace Polynomial

open scoped BigOperators
open Finset

public section

/-- Explicit partial fraction coefficient $\mu_i = \prod_{j \neq i} (a_j - a_i)^{-1}$
for a tuple of elements $a_1, \dots, a_n$ in a field $F$. -/
noncomputable def homogeneousPartialFractionCoeff {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (i : Fin n) : F :=
  ∏ j ∈ Finset.univ.erase i, (a j - a i)⁻¹

/-- Definitional unfolding of `Polynomial.homogeneousPartialFractionCoeff`. -/
theorem homogeneousPartialFractionCoeff_def {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (i : Fin n) :
    homogeneousPartialFractionCoeff a i =
      ∏ j ∈ Finset.univ.erase i, (a j - a i)⁻¹ := by
  rfl

private noncomputable def homPfdPoly {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) : Polynomial F :=
  ∑ i : Fin n,
    Polynomial.C (homogeneousPartialFractionCoeff a i) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (a j))

private lemma homPfdPoly_eval_neg {F : Type*} [Field F] {n : ℕ} {a : Fin n → F}
    (ha : Function.Injective a) (k : Fin n) :
    (homPfdPoly a).eval (-a k) = 1 := by
  change Polynomial.evalRingHom (-a k) (homPfdPoly a) = 1
  rw [homPfdPoly, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  rw [Finset.sum_eq_single k]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_X, homogeneousPartialFractionCoeff_def]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    have hsub : a j - a k ≠ 0 := sub_ne_zero.mpr fun h ↦ hjk (ha h)
    rw [show -a k + a j = a j - a k by ring, inv_mul_cancel₀ hsub]
  · intro i _ hik
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_add, Polynomial.eval_X]
    have hk : k ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
    rw [Finset.prod_eq_zero hk (neg_add_cancel (a k)), mul_zero]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

private lemma natDegree_prod_X_add_C {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (a j))).natDegree = n - 1 := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_add_C (a j))]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private lemma homPfdPoly_eq_one {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → F} (ha : Function.Injective a) :
    homPfdPoly a = 1 := by
  classical
  by_contra hne
  set q : Polynomial F := homPfdPoly a - 1
  have hq_ne : q ≠ 0 := sub_ne_zero.mpr hne
  have hp_deg : (homPfdPoly a).natDegree ≤ n - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_prod_X_add_C a i).le
  have hq_deg : q.natDegree ≤ n - 1 := by
    calc
      q.natDegree ≤ max (homPfdPoly a).natDegree (1 : Polynomial F).natDegree :=
        Polynomial.natDegree_sub_le _ _
      _ ≤ n - 1 := by simpa [Polynomial.natDegree_one] using hp_deg
  let s : Finset F := Finset.univ.image (fun i : Fin n ↦ -a i)
  have hcard : s.card = n := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ ha (neg_injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hsub : s ⊆ q.roots.toFinset := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, homPfdPoly_eval_neg ha k, Polynomial.eval_one, sub_self]
  have hle1 : n ≤ q.roots.toFinset.card := hcard ▸ Finset.card_le_card hsub
  have hle2 : q.roots.toFinset.card ≤ q.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' q)
  omega

/-- Homogeneous partial fraction decomposition: for $n \ge 1$ pairwise distinct elements
$a_1, \dots, a_n$ in a field $F$ and any $x \in F$ with $a_i + x \neq 0$ for all $i$,
$$\prod_{i=1}^n (a_i + x)^{-1} = \sum_{i=1}^n \frac{\mu_i}{a_i + x}.$$ -/
theorem prod_add_inv_eq_sum_div {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → F} (ha : Function.Injective a) {x : F} (hx : ∀ i, a i + x ≠ 0) :
    ∏ i : Fin n, (a i + x)⁻¹ =
      ∑ i : Fin n, homogeneousPartialFractionCoeff a i / (a i + x) := by
  have heval := congrArg (Polynomial.eval x) (homPfdPoly_eq_one hn ha)
  rw [Polynomial.eval_one] at heval
  change Polynomial.evalRingHom x (homPfdPoly a) = 1 at heval
  rw [homPfdPoly, map_sum] at heval
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X] at heval
  set P : F := ∏ j : Fin n, (a j + x)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i
  calc
    ∏ i : Fin n, (a i + x)⁻¹ = P⁻¹ := by rw [Finset.prod_inv_distrib]
    _ = (∑ i : Fin n, homogeneousPartialFractionCoeff a i *
          ∏ j ∈ Finset.univ.erase i, (x + a j)) / P := by
      rw [heval, one_div]
    _ = ∑ i : Fin n, (homogeneousPartialFractionCoeff a i *
          ∏ j ∈ Finset.univ.erase i, (x + a j)) / P :=
      Finset.sum_div _ _ _
    _ = ∑ i : Fin n, homogeneousPartialFractionCoeff a i / (a i + x) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsplit : P = (a i + x) * ∏ j ∈ Finset.univ.erase i, (a j + x) :=
        (Finset.mul_prod_erase Finset.univ (fun j ↦ a j + x) (Finset.mem_univ i)).symm
      have hcomm : ∏ j ∈ Finset.univ.erase i, (x + a j) =
          ∏ j ∈ Finset.univ.erase i, (a j + x) :=
        Finset.prod_congr rfl fun j _ ↦ add_comm x (a j)
      have hne_er : ∏ j ∈ Finset.univ.erase i, (a j + x) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hx j
      rw [hsplit, hcomm, mul_div_mul_right _ _ hne_er]

/-- Existential formulation of the homogeneous partial fraction decomposition over a field $F$:
there exist coefficients $\mu_1, \dots, \mu_n \in F$ depending only on $(a_1, \dots, a_n)$,
given explicitly by $\mu_i = \prod_{j \neq i} (a_j - a_i)^{-1}$, such that
$\prod_{i=1}^n (a_i + x)^{-1} = \sum_{i=1}^n \mu_i / (a_i + x)$ whenever $a_i + x \neq 0$. -/
theorem exists_prod_add_inv_eq_sum_div {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → F} (ha : Function.Injective a) :
    ∃ μ : Fin n → F,
      (∀ i, μ i = ∏ j ∈ Finset.univ.erase i, (a j - a i)⁻¹) ∧
      (∀ x : F, (∀ i, a i + x ≠ 0) →
        ∏ i : Fin n, (a i + x)⁻¹ = ∑ i : Fin n, μ i / (a i + x)) :=
  ⟨homogeneousPartialFractionCoeff a,
    fun i ↦ homogeneousPartialFractionCoeff_def a i,
    fun _ hx ↦ prod_add_inv_eq_sum_div hn ha hx⟩

/-- Vanishing coefficient sum: for $n \ge 2$ pairwise distinct elements $a_1, \dots, a_n$ in a
field $F$, the homogeneous partial fraction coefficients satisfy $\sum_{i=1}^n \mu_i = 0$. -/
theorem sum_homogeneousPartialFractionCoeff_eq_zero {F : Type*} [Field F] {n : ℕ}
    (hn : 2 ≤ n) {a : Fin n → F} (ha : Function.Injective a) :
    ∑ i : Fin n, homogeneousPartialFractionCoeff a i = 0 := by
  have hcoeff := congrArg (fun p : Polynomial F ↦ Polynomial.lcoeff F (n - 1) p)
    (homPfdPoly_eq_one (by omega) ha)
  have h1 : Polynomial.lcoeff F (n - 1) (1 : Polynomial F) = 0 := by
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_one, ite_eq_right_iff]
    omega
  rw [h1, homPfdPoly, map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_C_mul]
  have hmonic : (∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (a j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_add_C (a j)
  have hdeg : (∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (a j))).natDegree =
      n - 1 :=
    natDegree_prod_X_add_C a i
  rw [← hdeg, hmonic.coeff_natDegree, mul_one]

/-- Non-degenerate witness over $\mathbb{Q}$ for $n = 2$ with $a = (0, 1)$, verifying that the
hypotheses of `Polynomial.prod_add_inv_eq_sum_div` and
`Polynomial.sum_homogeneousPartialFractionCoeff_eq_zero` are jointly satisfiable. -/
theorem exists_homogeneousPartialFraction_witness :
    ∃ a : Fin 2 → ℚ,
      Function.Injective a ∧
      ∑ i : Fin 2, homogeneousPartialFractionCoeff a i = 0 ∧
      ∏ i : Fin 2, (a i + 1)⁻¹ =
        ∑ i : Fin 2, homogeneousPartialFractionCoeff a i / (a i + 1) := by
  let a₀ : Fin 2 → ℚ := ![0, 1]
  have hinj : Function.Injective a₀ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [a₀]
  exact ⟨a₀, hinj, sum_homogeneousPartialFractionCoeff_eq_zero le_rfl hinj,
    prod_add_inv_eq_sum_div (n := 2) (by decide) hinj fun i ↦ by
      fin_cases i <;> norm_num [a₀]⟩

end

end Polynomial
