module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Lagrange--Newton Reciprocal Filters and Power-Sum Sharpness Witnesses

This module develops the explicit Lagrange--Newton algebraic theory of shifted reciprocal
interpolating filters over $\mathbb{C}$ and constructs three sharpness counterexample families
demonstrating the minimality of every hypothesis in Turán's first power-sum theorem; see
P. Turán (1984), *On a New Method of Analysis and Its Applications*, Wiley-Interscience, Ch. 6,
and H. L. Montgomery (1994), *Ten Lectures on the Interface Between Analytic Number Theory and
Harmonic Analysis*, CBMS Regional Conference Series in Mathematics, vol. 84, American
Mathematical Society, Ch. 5.

Given $n$ pairwise distinct nonzero complex nodes $z_0, \dots, z_{n-1} \in \mathbb{C}^\times$
and a nonnegative integer shift $m \in \mathbb{N}$, Turán's localized oscillation method constructs
a polynomial
$$P(X) = \sum_{\nu = m + 1}^{m + n} c_\nu X^\nu \in \mathbb{C}[X]$$
supported strictly inside the $n$-step exponent window $[m + 1, m + n]$ with $P(z_j) = 1$ for
every $0 \le j < n$, expressing $\sum_{j=0}^{n-1} b_j$ as a linear combination of the $n$
consecutive power sums $s_\nu = \sum_{j=0}^{n-1} b_j z_j^\nu$ ($\nu \in [m + 1, m + n]$).

We establish five main components in `namespace TuranFirst`:

1. **Lagrange basis polynomials (`TuranFirst.lagrangeBasisNode`)**: Kronecker-delta node
   evaluation, degree bound $\deg \ell_j \le n - 1$ (with equality for distinct nodes), leading
   coefficients, general Lagrange polynomial interpolation, the Lagrange partition of unity
   $\sum_j \ell_j(X) = 1$, and Euler--Lagrange vanishing identities.
2. **Shifted reciprocal filter and node projectors (`TuranFirst.lagrangeRecipFilter`,
   `TuranFirst.lagrangeNodeProjector`)**: support containment in `Finset.Icc (m + 1) (m + n)`,
   unit evaluation at every node $z_j$, exact $n$-window Vandermonde observability of individual
   weights $b_i$, and Turán's power-sum filter duality identity.
3. **Uniqueness and symmetry on the shifted window
   (`TuranFirst.eq_of_support_subset_Icc_of_eval_eq`,
   `TuranFirst.eq_lagrangeRecipFilter_of_support_of_eval`)**: uniqueness of window-supported
   interpolants on $n$ distinct nonzero nodes, node-permutation invariance, and scaling covariance.
4. **Newton divided-difference closed forms ($n = 1, 2$)**: explicit formulas at $n = 1$ and
   $n = 2$ showing complete cancellation of $(z_0 - z_1)^{-1}$ into homogeneous complete symmetric
   polynomials in $(z_0^{-1}, z_1^{-1})$ with uniform exterior-disk $\ell^1$ bound $2m + 3$.
5. **Three hypothesis-sharpness counterexample families**:
   - `TuranFirst.window_length_pred_counterexample`: $n$-th roots of unity with unit weights,
     where all $n - 1$ power sums in $[q n + 1, q n + n - 1]$ vanish identically.
   - `TuranFirst.sub_unit_modulus_decay_counterexample`: sub-unit modulus nodes $0 < r < 1$,
     exhibiting geometric decay $r^\nu \le r^{m+1} < \varepsilon$ across $[m + 1, m + n]$.
   - `TuranFirst.zero_coeff_sum_counterexample`: coalesced unimodular nodes $z = (1, 1)$ with
     cancelling weights $b = (1, -1) \ne 0$, where $\sum_j b_j z_j^\nu = 0$ for every $\nu \in
     \mathbb{N}$.

## Main declarations

- `TuranFirst.lagrangeBasisNode`, `TuranFirst.eval_lagrangeBasisNode_self`,
  `TuranFirst.eval_lagrangeBasisNode_ne`, `TuranFirst.natDegree_lagrangeBasisNode_le`,
  `TuranFirst.natDegree_lagrangeBasisNode_eq`, `TuranFirst.sum_lagrangeBasisNode_eq_one`.
- `TuranFirst.lagrangeNodeProjector`, `TuranFirst.lagrangeRecipFilter`,
  `TuranFirst.support_lagrangeRecipFilter_subset`, `TuranFirst.eval_lagrangeRecipFilter_self`,
  `TuranFirst.sum_coeff_eq_sum_lagrangeRecipFilter_coeff_mul_power_sum`,
  `TuranFirst.eq_zero_of_forall_mem_Icc_lagrange_power_sum_eq_zero`.
- `TuranFirst.eq_zero_of_support_subset_Icc_of_eval_eq_zero`,
  `TuranFirst.eq_of_support_subset_Icc_of_eval_eq`,
  `TuranFirst.eq_lagrangeRecipFilter_of_support_of_eval`,
  `TuranFirst.lagrangeRecipFilter_comp_equiv`,
  `TuranFirst.coeff_lagrangeRecipFilter_mul_left`.
- `TuranFirst.lagrangeRecipFilter_fin_one`, `TuranFirst.lagrangeRecipFilter_fin_two`,
  `TuranFirst.lagrangeRecipFilter_fin_two_eq_newton`,
  `TuranFirst.sum_norm_coeff_lagrangeRecipFilter_fin_two_le`.
- `TuranFirst.lagrangeUnitRootNode`, `TuranFirst.window_length_pred_counterexample`,
  `TuranFirst.sub_unit_modulus_decay_counterexample`,
  `TuranFirst.zero_coeff_sum_counterexample`.
-/

@[expose] public section

namespace TuranFirst

/-! ### 1. Lagrange Basis Polynomials on Finite Node Configurations -/

/-- The $j$-th Lagrange basis polynomial associated to a finite family of complex nodes
`z : Fin n → ℂ`, defined by
$$\ell_j(X) = \prod_{k \in \mathrm{Fin}\,n \setminus \{j\}} (z_j - z_k)^{-1} (X - z_k)$$
(`\ref{def:turan-lagrange-basis-node}`). -/
noncomputable def lagrangeBasisNode {n : ℕ} (z : Fin n → ℂ) (j : Fin n) : Polynomial ℂ :=
  ∏ k ∈ Finset.univ.erase j,
    Polynomial.C (z j - z k)⁻¹ * (Polynomial.X - Polynomial.C (z k))

/-- Definitional product expansion of `TuranFirst.lagrangeBasisNode`
(`\ref{def:turan-lagrange-basis-node}`). -/
theorem lagrangeBasisNode_def {n : ℕ} (z : Fin n → ℂ) (j : Fin n) :
    lagrangeBasisNode z j =
      ∏ k ∈ Finset.univ.erase j,
        Polynomial.C (z j - z k)⁻¹ * (Polynomial.X - Polynomial.C (z k)) :=
  rfl

private lemma linearFactor_natDegree_le (c w : ℂ) :
    (Polynomial.C c * (Polynomial.X - Polynomial.C w)).natDegree ≤ 1 := by
  calc
    (Polynomial.C c * (Polynomial.X - Polynomial.C w)).natDegree
        ≤ (Polynomial.C c).natDegree + (Polynomial.X - Polynomial.C w).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ 0 + 1 := add_le_add (Polynomial.natDegree_C c).le (Polynomial.natDegree_X_sub_C_le w)
    _ = 1 := Nat.zero_add 1

private lemma eval_sum_finset {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Polynomial.eval_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma coeff_sum_finset {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Polynomial.coeff_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma linearFactor_ne_zero_of_ne {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    Polynomial.C c * (Polynomial.X - Polynomial.C w) ≠ 0 :=
  mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (Polynomial.X_sub_C_ne_zero w)

private lemma linearFactor_natDegree_eq_one_of_ne {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    (Polynomial.C c * (Polynomial.X - Polynomial.C w)).natDegree = 1 := by
  rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc) (Polynomial.X_sub_C_ne_zero w)]
  rw [Polynomial.natDegree_C, Polynomial.natDegree_X_sub_C, Nat.zero_add]

/-- At its own node `z j`, `lagrangeBasisNode z j` evaluates to `1` whenever `z` is injective
(`\ref{lem:turan-lagrange-basis-eval}`). -/
theorem eval_lagrangeBasisNode_self {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (j : Fin n) :
    (lagrangeBasisNode z j).eval (z j) = 1 := by
  rw [lagrangeBasisNode_def, Polynomial.eval_prod]
  refine Finset.prod_eq_one fun k hk ↦ ?_
  have hkj : k ≠ j := Finset.ne_of_mem_erase hk
  have hsub : z j - z k ≠ 0 := sub_ne_zero.mpr (hinj.ne hkj.symm)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  exact inv_mul_cancel₀ hsub

/-- At any distinct node index `k ≠ j`, `lagrangeBasisNode z j` evaluates to `0` at `z k`
without requiring injectivity on the remaining nodes (`\ref{lem:turan-lagrange-basis-eval}`). -/
theorem eval_lagrangeBasisNode_ne {n : ℕ} (z : Fin n → ℂ) {j k : Fin n}
    (hkj : k ≠ j) :
    (lagrangeBasisNode z j).eval (z k) = 0 := by
  rw [lagrangeBasisNode_def, Polynomial.eval_prod]
  have hmem : k ∈ (Finset.univ : Finset (Fin n)).erase j :=
    Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
  refine Finset.prod_eq_zero hmem ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    sub_self, mul_zero]

/-- Kronecker-delta evaluation formula for `lagrangeBasisNode` on injective node families
(`\ref{lem:turan-lagrange-basis-eval}`). -/
theorem eval_lagrangeBasisNode_ite {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (j k : Fin n) :
    (lagrangeBasisNode z j).eval (z k) = if k = j then 1 else 0 := by
  split_ifs with hkj
  · subst hkj
    exact eval_lagrangeBasisNode_self hinj k
  · exact eval_lagrangeBasisNode_ne z hkj

/-- For pairwise distinct nodes, every Lagrange basis polynomial `lagrangeBasisNode z j` is
nonzero (`\ref{lem:turan-lagrange-basis-eval}`). -/
theorem lagrangeBasisNode_ne_zero {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (j : Fin n) :
    lagrangeBasisNode z j ≠ 0 := by
  intro hzero
  have heval : (lagrangeBasisNode z j).eval (z j) = 1 :=
    eval_lagrangeBasisNode_self hinj j
  rw [hzero, Polynomial.eval_zero] at heval
  exact zero_ne_one heval

/-- Every Lagrange basis polynomial on `n` nodes has `natDegree` at most `n - 1`, unconditionally
with respect to node collisions (`\ref{prop:turan-lagrange-basis-degree}`). -/
theorem natDegree_lagrangeBasisNode_le {n : ℕ} (z : Fin n → ℂ) (j : Fin n) :
    (lagrangeBasisNode z j).natDegree ≤ n - 1 := by
  rw [lagrangeBasisNode_def]
  refine (Polynomial.natDegree_prod_le ((Finset.univ : Finset (Fin n)).erase j)
    fun k ↦ Polynomial.C (z j - z k)⁻¹ * (Polynomial.X - Polynomial.C (z k))).trans ?_
  refine (Finset.sum_le_sum fun k _ ↦ linearFactor_natDegree_le (z j - z k)⁻¹ (z k)).trans_eq ?_
  rw [Finset.sum_const_nat fun _ _ ↦ rfl, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

/-- When `z` is injective, `lagrangeBasisNode z j` has exact `natDegree` equal to `n - 1`
(`\ref{prop:turan-lagrange-basis-degree}`). -/
theorem natDegree_lagrangeBasisNode_eq {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (j : Fin n) :
    (lagrangeBasisNode z j).natDegree = n - 1 := by
  rw [lagrangeBasisNode_def]
  have hfac_ne : ∀ k ∈ (Finset.univ : Finset (Fin n)).erase j,
      Polynomial.C (z j - z k)⁻¹ * (Polynomial.X - Polynomial.C (z k)) ≠ 0 := by
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    exact linearFactor_ne_zero_of_ne (inv_ne_zero (sub_ne_zero.mpr (hinj.ne hkj.symm))) (z k)
  rw [Polynomial.natDegree_prod _ _ hfac_ne]
  have hdeg_sum :
      ∑ k ∈ (Finset.univ : Finset (Fin n)).erase j,
          (Polynomial.C (z j - z k)⁻¹ * (Polynomial.X - Polynomial.C (z k))).natDegree =
        ∑ _ ∈ (Finset.univ : Finset (Fin n)).erase j, (1 : ℕ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    exact linearFactor_natDegree_eq_one_of_ne
      (inv_ne_zero (sub_ne_zero.mpr (hinj.ne hkj.symm))) (z k)
  rw [hdeg_sum, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

/-- Explicit leading coefficient of `lagrangeBasisNode z j`
(`\ref{prop:turan-lagrange-basis-degree}`). -/
theorem leadingCoeff_lagrangeBasisNode {n : ℕ} (z : Fin n → ℂ) (j : Fin n) :
    (lagrangeBasisNode z j).leadingCoeff =
      ∏ k ∈ Finset.univ.erase j, (z j - z k)⁻¹ := by
  rw [lagrangeBasisNode_def, Polynomial.leadingCoeff_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    (Polynomial.monic_X_sub_C (z k)).leadingCoeff, mul_one]

/-- Constant term (evaluation at `0`) of `lagrangeBasisNode z j`
(`\ref{prop:turan-lagrange-basis-degree}`). -/
theorem eval_zero_lagrangeBasisNode {n : ℕ} (z : Fin n → ℂ) (j : Fin n) :
    (lagrangeBasisNode z j).eval 0 =
      ∏ k ∈ Finset.univ.erase j, (-(z j - z k)⁻¹ * z k) := by
  rw [lagrangeBasisNode_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    zero_sub, mul_neg, neg_mul]

/-- Closed form of `lagrangeBasisNode` on a single node (`n = 1`): the empty product is `1`
(`\ref{prop:turan-lagrange-basis-degree}`). -/
theorem lagrangeBasisNode_fin_one (z : Fin 1 → ℂ) (j : Fin 1) :
    lagrangeBasisNode z j = 1 := by
  rw [lagrangeBasisNode_def]
  have hempty : (Finset.univ : Finset (Fin 1)).erase j = ∅ := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
      not_ne_iff]
    exact Subsingleton.elim k j
  rw [hempty, Finset.prod_empty]

/-- Closed form of `lagrangeBasisNode z 0` on two nodes (`n = 2`)
(`\ref{prop:turan-lagrange-basis-degree}`). -/
theorem lagrangeBasisNode_fin_two_zero (z : Fin 2 → ℂ) :
    lagrangeBasisNode z 0 =
      Polynomial.C (z 0 - z 1)⁻¹ * (Polynomial.X - Polynomial.C (z 1)) := by
  rw [lagrangeBasisNode_def]
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [herase, Finset.prod_singleton]

/-- Closed form of `lagrangeBasisNode z 1` on two nodes (`n = 2`)
(`\ref{prop:turan-lagrange-basis-degree}`). -/
theorem lagrangeBasisNode_fin_two_one (z : Fin 2 → ℂ) :
    lagrangeBasisNode z 1 =
      Polynomial.C (z 1 - z 0)⁻¹ * (Polynomial.X - Polynomial.C (z 0)) := by
  rw [lagrangeBasisNode_def]
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [herase, Finset.prod_singleton]

/-- **Lagrange Polynomial Interpolation Identity**: every polynomial `Q ∈ ℂ[X]` satisfying
`Q = 0 ∨ Q.natDegree < n` equals its Lagrange expansion along `n` pairwise distinct nodes `z`
(`\ref{thm:turan-lagrange-partition-unity}`). -/
theorem eq_sum_eval_mul_lagrangeBasisNode {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (Q : Polynomial ℂ)
    (hdeg : Q = 0 ∨ Q.natDegree < n) :
    Q = ∑ j : Fin n, Polynomial.C (Q.eval (z j)) * lagrangeBasisNode z j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases hdeg with rfl | hlt
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    · exact absurd hlt (Nat.not_lt_zero _)
  · set L : Polynomial ℂ :=
      ∑ j : Fin n, Polynomial.C (Q.eval (z j)) * lagrangeBasisNode z j
    suffices hsub : Q - L = 0 by exact sub_eq_zero.mp hsub
    by_cases hQL : Q - L = 0
    · exact hQL
    · exfalso
      have hL_deg : L.natDegree ≤ n - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
        calc
          (Polynomial.C (Q.eval (z j)) * lagrangeBasisNode z j).natDegree
              ≤ (Polynomial.C (Q.eval (z j))).natDegree +
                  (lagrangeBasisNode z j).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + (n - 1) :=
                add_le_add (Polynomial.natDegree_C _).le (natDegree_lagrangeBasisNode_le z j)
          _ = n - 1 := Nat.zero_add (n - 1)
      have hQ_deg : Q.natDegree ≤ n - 1 := by
        rcases hdeg with rfl | hlt
        · simp only [Polynomial.natDegree_zero, zero_le]
        · omega
      have hdiff_lt : (Q - L).natDegree < Fintype.card (Fin n) := by
        rw [Fintype.card_fin]
        have hle := Polynomial.natDegree_sub_le Q L
        omega
      have heval_zero : ∀ k : Fin n, (Q - L).eval (z k) = 0 := by
        intro k
        rw [Polynomial.eval_sub, sub_eq_zero]
        dsimp [L]
        rw [eval_sum_finset (Finset.univ : Finset (Fin n))
          (fun j ↦ Polynomial.C (Q.eval (z j)) * lagrangeBasisNode z j) (z k)]
        symm
        calc
          (∑ j : Fin n, (Polynomial.C (Q.eval (z j)) * lagrangeBasisNode z j).eval (z k))
              = (Polynomial.C (Q.eval (z k)) * lagrangeBasisNode z k).eval (z k) := by
                refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun hk_abs ↦ ?_)
                · rw [Polynomial.eval_mul, Polynomial.eval_C,
                    eval_lagrangeBasisNode_ne z hjk.symm, mul_zero]
                · exact absurd (Finset.mem_univ k) hk_abs
          _ = Q.eval (z k) := by
                rw [Polynomial.eval_mul, Polynomial.eval_C, eval_lagrangeBasisNode_self hinj k,
                  mul_one]
      exact hQL
        (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (Q - L) hinj heval_zero hdiff_lt)

/-- **Lagrange Partition of Unity**: for `0 < n` pairwise distinct complex nodes `z`, the
Lagrange basis polynomials sum identically to `1` (`\ref{thm:turan-lagrange-partition-unity}`). -/
theorem sum_lagrangeBasisNode_eq_one {n : ℕ} {z : Fin n → ℂ}
    (hn : 0 < n) (hinj : Function.Injective z) :
    ∑ j : Fin n, lagrangeBasisNode z j = 1 := by
  have h1 : (1 : Polynomial ℂ) =
      ∑ j : Fin n, Polynomial.C ((1 : Polynomial ℂ).eval (z j)) * lagrangeBasisNode z j := by
    refine eq_sum_eval_mul_lagrangeBasisNode hinj 1 (Or.inr ?_)
    simpa only [Polynomial.natDegree_one] using hn
  simpa only [Polynomial.eval_one, Polynomial.C_1, one_mul] using h1.symm

/-- Monomial reconstruction identity: for `d < n` and injective `z : Fin n → ℂ`,
`X ^ d = ∑ j : Fin n, C (z j ^ d) * lagrangeBasisNode z j`
(`\ref{thm:turan-lagrange-partition-unity}`). -/
theorem X_pow_eq_sum_pow_mul_lagrangeBasisNode {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) {d : ℕ} (hd : d < n) :
    (Polynomial.X : Polynomial ℂ) ^ d =
      ∑ j : Fin n, Polynomial.C ((z j) ^ d) * lagrangeBasisNode z j := by
  have hinterp := eq_sum_eval_mul_lagrangeBasisNode hinj (Polynomial.X ^ d) (Or.inr ?_)
  · simpa only [Polynomial.eval_pow, Polynomial.eval_X] using hinterp
  · simpa only [Polynomial.natDegree_X_pow] using hd

private lemma coeff_top_lagrangeBasisNode {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (j : Fin n) :
    (lagrangeBasisNode z j).coeff (n - 1) =
      ∏ k ∈ Finset.univ.erase j, (z j - z k)⁻¹ := by
  rw [← natDegree_lagrangeBasisNode_eq hinj j, ← Polynomial.leadingCoeff,
    leadingCoeff_lagrangeBasisNode z j]

/-- **Euler--Lagrange Vanishing Identity**: for injective `z : Fin n → ℂ` and every exponent
`d < n - 1`, `∑ j : Fin n, (z j) ^ d * ∏ k ∈ Finset.univ.erase j, (z j - z k)⁻¹ = 0`
(`\ref{thm:turan-lagrange-partition-unity}`). -/
theorem sum_pow_mul_prod_inv_sub_eq_zero {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) {d : ℕ} (hd : d < n - 1) :
    ∑ j : Fin n, (z j) ^ d * (∏ k ∈ Finset.univ.erase j, (z j - z k)⁻¹) = 0 := by
  have hdn : d < n := Nat.lt_of_lt_pred hd
  have hpoly := congr_arg (fun P : Polynomial ℂ ↦ P.coeff (n - 1))
    (X_pow_eq_sum_pow_mul_lagrangeBasisNode hinj hdn)
  have hlhs : ((Polynomial.X : Polynomial ℂ) ^ d).coeff (n - 1) = 0 := by
    simp only [Polynomial.coeff_X_pow, Nat.ne_of_gt hd, ↓reduceIte]
  rw [hlhs, coeff_sum_finset] at hpoly
  symm
  refine hpoly.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Polynomial.coeff_C_mul, coeff_top_lagrangeBasisNode hinj j]

/-- **Euler--Lagrange Leading Identity**: for `0 < n` and injective `z : Fin n → ℂ`,
`∑ j : Fin n, (z j) ^ (n - 1) * ∏ k ∈ Finset.univ.erase j, (z j - z k)⁻¹ = 1`
(`\ref{thm:turan-lagrange-partition-unity}`). -/
theorem sum_pow_pred_mul_prod_inv_sub_eq_one {n : ℕ} {z : Fin n → ℂ}
    (hn : 0 < n) (hinj : Function.Injective z) :
    ∑ j : Fin n,
      (z j) ^ (n - 1) * (∏ k ∈ Finset.univ.erase j, (z j - z k)⁻¹) = 1 := by
  have hdn : n - 1 < n := Nat.sub_lt hn Nat.one_pos
  have hpoly := congr_arg (fun P : Polynomial ℂ ↦ P.coeff (n - 1))
    (X_pow_eq_sum_pow_mul_lagrangeBasisNode hinj hdn)
  rw [Polynomial.coeff_X_pow_self, coeff_sum_finset] at hpoly
  symm
  refine hpoly.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Polynomial.coeff_C_mul, coeff_top_lagrangeBasisNode hinj j]

/-! ### 2. Shifted Reciprocal Filter, Node Projectors, and Power-Sum Duality -/

/-- The $j$-th shifted reciprocal Lagrange node projector on `[m + 1, m + n]`:
$$F_{m, j}(X) = z_j^{-(m+1)} X^{m+1} \ell_j(X)$$
(`\ref{def:turan-lagrange-recip-filter}`). -/
noncomputable def lagrangeNodeProjector {n : ℕ} (z : Fin n → ℂ) (m : ℕ) (j : Fin n) :
    Polynomial ℂ :=
  Polynomial.C ((z j)⁻¹ ^ (m + 1)) * Polynomial.X ^ (m + 1) * lagrangeBasisNode z j

/-- Definitional expansion of `TuranFirst.lagrangeNodeProjector`
(`\ref{def:turan-lagrange-recip-filter}`). -/
theorem lagrangeNodeProjector_def {n : ℕ} (z : Fin n → ℂ) (m : ℕ) (j : Fin n) :
    lagrangeNodeProjector z m j =
      Polynomial.C ((z j)⁻¹ ^ (m + 1)) * Polynomial.X ^ (m + 1) *
        lagrangeBasisNode z j :=
  rfl

/-- The explicit Lagrange--Newton shifted reciprocal filter polynomial on `[m + 1, m + n]`:
$$L_m(X) = \sum_{j=0}^{n-1} z_j^{-(m+1)} X^{m+1} \ell_j(X)$$
(`\ref{def:turan-lagrange-recip-filter}`). -/
noncomputable def lagrangeRecipFilter {n : ℕ} (z : Fin n → ℂ) (m : ℕ) : Polynomial ℂ :=
  ∑ j : Fin n,
    Polynomial.C ((z j)⁻¹ ^ (m + 1)) * Polynomial.X ^ (m + 1) * lagrangeBasisNode z j

/-- Definitional sum expansion of `TuranFirst.lagrangeRecipFilter`
(`\ref{def:turan-lagrange-recip-filter}`). -/
theorem lagrangeRecipFilter_def {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    lagrangeRecipFilter z m =
      ∑ j : Fin n,
        Polynomial.C ((z j)⁻¹ ^ (m + 1)) * Polynomial.X ^ (m + 1) *
          lagrangeBasisNode z j :=
  rfl

/-- `lagrangeRecipFilter z m` equals the sum of the individual node projectors
`lagrangeNodeProjector z m j` (`\ref{def:turan-lagrange-recip-filter}`). -/
theorem lagrangeRecipFilter_eq_sum_projector {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    lagrangeRecipFilter z m = ∑ j : Fin n, lagrangeNodeProjector z m j :=
  rfl

/-- Common monomial factorization `lagrangeRecipFilter z m = X ^ (m + 1) * ∑ j, ...`
(`\ref{def:turan-lagrange-recip-filter}`). -/
theorem lagrangeRecipFilter_eq_X_pow_mul {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    lagrangeRecipFilter z m =
      Polynomial.X ^ (m + 1) *
        ∑ j : Fin n, Polynomial.C ((z j)⁻¹ ^ (m + 1)) * lagrangeBasisNode z j := by
  rw [lagrangeRecipFilter_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma coeff_X_pow_mul_eq_zero_of_lt (m : ℕ) (Q : Polynomial ℂ)
    {k : ℕ} (hk : k < m + 1) :
    ((Polynomial.X : Polynomial ℂ) ^ (m + 1) * Q).coeff k = 0 := by
  have hdvd : (Polynomial.X : Polynomial ℂ) ^ (m + 1) ∣ Polynomial.X ^ (m + 1) * Q :=
    dvd_mul_right _ _
  exact (Polynomial.X_pow_dvd_iff.mp hdvd) k hk

/-- Every nonzero monomial of `lagrangeNodeProjector z m j` has degree inside
`Finset.Icc (m + 1) (m + n)` (`\ref{prop:turan-lagrange-recip-support-eval}`). -/
theorem support_lagrangeNodeProjector_subset {n : ℕ} (z : Fin n → ℂ) (m : ℕ) (j : Fin n) :
    ∀ k ∈ (lagrangeNodeProjector z m j).support, k ∈ Finset.Icc (m + 1) (m + n) := by
  intro k hk
  have hn : 0 < n := Fin.pos j
  have hcoeff_ne : (lagrangeNodeProjector z m j).coeff k ≠ 0 :=
    Polynomial.mem_support_iff.mp hk
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · refine not_lt.mp fun hlt ↦ ?_
    have hrew : lagrangeNodeProjector z m j =
        Polynomial.X ^ (m + 1) *
          (Polynomial.C ((z j)⁻¹ ^ (m + 1)) * lagrangeBasisNode z j) := by
      rw [lagrangeNodeProjector_def]
      ring
    rw [hrew] at hcoeff_ne
    exact hcoeff_ne (coeff_X_pow_mul_eq_zero_of_lt m _ hlt)
  · have hle_deg : k ≤ (lagrangeNodeProjector z m j).natDegree :=
      Polynomial.le_natDegree_of_mem_supp k hk
    have hdeg_le : (lagrangeNodeProjector z m j).natDegree ≤ m + n := by
      rw [lagrangeNodeProjector_def]
      have h1 := Polynomial.natDegree_mul_le
        (p := Polynomial.C ((z j)⁻¹ ^ (m + 1)) * Polynomial.X ^ (m + 1))
        (q := lagrangeBasisNode z j)
      have h2 := Polynomial.natDegree_mul_le
        (p := Polynomial.C ((z j)⁻¹ ^ (m + 1)))
        (q := (Polynomial.X : Polynomial ℂ) ^ (m + 1))
      have h3 := Polynomial.natDegree_C ((z j)⁻¹ ^ (m + 1))
      have h4 := Polynomial.natDegree_X_pow (R := ℂ) (m + 1)
      have h5 := natDegree_lagrangeBasisNode_le z j
      omega
    exact le_trans hle_deg hdeg_le

/-- Every nonzero monomial of `lagrangeRecipFilter z m` lies inside the shifted exponent window
`Finset.Icc (m + 1) (m + n)` (`\ref{prop:turan-lagrange-recip-support-eval}`). -/
theorem support_lagrangeRecipFilter_subset {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    ∀ k ∈ (lagrangeRecipFilter z m).support, k ∈ Finset.Icc (m + 1) (m + n) := by
  intro k hk
  rw [lagrangeRecipFilter_eq_sum_projector] at hk
  have hne : (∑ j : Fin n, lagrangeNodeProjector z m j).coeff k ≠ 0 :=
    Polynomial.mem_support_iff.mp hk
  rw [coeff_sum_finset] at hne
  obtain ⟨j, _, hjk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact support_lagrangeNodeProjector_subset z m j k (Polynomial.mem_support_iff.mpr hjk)

/-- Coefficients of `lagrangeRecipFilter z m` vanish strictly below `m + 1`
(`\ref{prop:turan-lagrange-recip-support-eval}`). -/
theorem coeff_lagrangeRecipFilter_eq_zero_of_lt {n : ℕ} (z : Fin n → ℂ) (m k : ℕ)
    (hk : k < m + 1) :
    (lagrangeRecipFilter z m).coeff k = 0 := by
  by_contra hne
  have hmem := support_lagrangeRecipFilter_subset z m k (Polynomial.mem_support_iff.mpr hne)
  have hge := (Finset.mem_Icc.mp hmem).1
  omega

/-- Coefficients of `lagrangeRecipFilter z m` vanish strictly above `m + n`
(`\ref{prop:turan-lagrange-recip-support-eval}`). -/
theorem coeff_lagrangeRecipFilter_eq_zero_of_gt {n : ℕ} (z : Fin n → ℂ) (m k : ℕ)
    (hk : m + n < k) :
    (lagrangeRecipFilter z m).coeff k = 0 := by
  by_contra hne
  have hmem := support_lagrangeRecipFilter_subset z m k (Polynomial.mem_support_iff.mpr hne)
  have hle := (Finset.mem_Icc.mp hmem).2
  omega

/-- The degree of `lagrangeRecipFilter z m` never exceeds `m + n`
(`\ref{prop:turan-lagrange-recip-support-eval}`). -/
theorem natDegree_lagrangeRecipFilter_le {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    (lagrangeRecipFilter z m).natDegree ≤ m + n := by
  by_cases hzero : lagrangeRecipFilter z m = 0
  · rw [hzero, Polynomial.natDegree_zero]
    exact Nat.zero_le (m + n)
  · have hmem := Polynomial.natDegree_mem_support_of_ne_zero hzero
    exact (Finset.mem_Icc.mp (support_lagrangeRecipFilter_subset z m _ hmem)).2

/-- `lagrangeRecipFilter z m` vanishes at the origin `0` since `m + 1 ≥ 1`
(`\ref{prop:turan-lagrange-recip-support-eval}`). -/
theorem eval_zero_lagrangeRecipFilter {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    (lagrangeRecipFilter z m).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact coeff_lagrangeRecipFilter_eq_zero_of_lt z m 0 (Nat.succ_pos m)

/-- At its own nonzero node `z j`, `lagrangeNodeProjector z m j` evaluates to `1`
(`\ref{prop:turan-lagrange-recip-support-eval}`). -/
theorem eval_lagrangeNodeProjector_self {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) (m : ℕ) (j : Fin n) :
    (lagrangeNodeProjector z m j).eval (z j) = 1 := by
  rw [lagrangeNodeProjector_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [eval_lagrangeBasisNode_self hinj j, mul_one, ← mul_pow, inv_mul_cancel₀ (hz j), one_pow]

/-- At any distinct node `z k` (`k ≠ j`), `lagrangeNodeProjector z m j` evaluates to `0`
(`\ref{prop:turan-lagrange-recip-support-eval}`). -/
theorem eval_lagrangeNodeProjector_ne {n : ℕ} (z : Fin n → ℂ) (m : ℕ) {j k : Fin n}
    (hkj : k ≠ j) :
    (lagrangeNodeProjector z m j).eval (z k) = 0 := by
  rw [lagrangeNodeProjector_def]
  simp only [Polynomial.eval_mul, eval_lagrangeBasisNode_ne z hkj, mul_zero]

/-- At every nonzero node `z j` of an injective configuration `z : Fin n → ℂ`,
`lagrangeRecipFilter z m` evaluates to `1` (`\ref{prop:turan-lagrange-recip-support-eval}`). -/
theorem eval_lagrangeRecipFilter_self {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) (m : ℕ) (j : Fin n) :
    (lagrangeRecipFilter z m).eval (z j) = 1 := by
  rw [lagrangeRecipFilter_eq_sum_projector, eval_sum_finset]
  calc
    (∑ i : Fin n, (lagrangeNodeProjector z m i).eval (z j))
        = (lagrangeNodeProjector z m j).eval (z j) := by
          refine Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun hj_abs ↦ ?_)
          · exact eval_lagrangeNodeProjector_ne z m hij.symm
          · exact absurd (Finset.mem_univ j) hj_abs
    _ = 1 := eval_lagrangeNodeProjector_self hinj hz m j

private lemma eval_eq_sum_Icc_of_support_subset {m n : ℕ} {P : Polynomial ℂ}
    (hsupp : ∀ k ∈ P.support, k ∈ Finset.Icc (m + 1) (m + n)) (w : ℂ) :
    P.eval w = ∑ ν ∈ Finset.Icc (m + 1) (m + n), P.coeff ν * w ^ ν := by
  rw [Polynomial.eval_eq_sum]
  unfold Polynomial.sum
  dsimp only
  refine Finset.sum_subset (fun k hk ↦ hsupp k hk) fun ν _ hnotmem ↦ ?_
  rw [Polynomial.notMem_support_iff.mp hnotmem, zero_mul]

private lemma weighted_eval_sum_eq_power_sum_pairing {n : ℕ} (z b : Fin n → ℂ)
    (m : ℕ) (P : Polynomial ℂ)
    (hsupp : ∀ k ∈ P.support, k ∈ Finset.Icc (m + 1) (m + n)) :
    ∑ j : Fin n, b j * P.eval (z j) =
      ∑ ν ∈ Finset.Icc (m + 1) (m + n),
        P.coeff ν * ∑ j : Fin n, b j * (z j) ^ ν := by
  have hexpand :
      ∑ j : Fin n, b j * P.eval (z j) =
        ∑ j : Fin n, ∑ ν ∈ Finset.Icc (m + 1) (m + n),
          b j * (P.coeff ν * (z j) ^ ν) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_eq_sum_Icc_of_support_subset hsupp (z j), Finset.mul_sum]
  rw [hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Individual Coefficient Extraction via `lagrangeNodeProjector`**: for `n` pairwise distinct
nonzero nodes `z`, each weight `b i` is recovered from the `n` power sums in
`Finset.Icc (m + 1) (m + n)` (`\ref{thm:turan-lagrange-power-sum-duality}`). -/
theorem coeff_extract_eq_sum_lagrangeNodeProjector_mul_power_sum {n : ℕ}
    {z : Fin n → ℂ} (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0)
    (b : Fin n → ℂ) (m : ℕ) (i : Fin n) :
    b i =
      ∑ ν ∈ Finset.Icc (m + 1) (m + n),
        (lagrangeNodeProjector z m i).coeff ν * ∑ j : Fin n, b j * (z j) ^ ν := by
  rw [← weighted_eval_sum_eq_power_sum_pairing z b m (lagrangeNodeProjector z m i)
    (support_lagrangeNodeProjector_subset z m i)]
  symm
  calc
    (∑ j : Fin n, b j * (lagrangeNodeProjector z m i).eval (z j))
        = b i * (lagrangeNodeProjector z m i).eval (z i) := by
          refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi_abs ↦ ?_)
          · rw [eval_lagrangeNodeProjector_ne z m hji, mul_zero]
          · exact absurd (Finset.mem_univ i) hi_abs
    _ = b i := by rw [eval_lagrangeNodeProjector_self hinj hz m i, mul_one]

/-- **Exact $n$-Window Vandermonde Observability**: for `n` pairwise distinct nonzero complex
nodes `z`, if all `n` consecutive power sums `∑ j, b j * (z j) ^ ν` in
`Finset.Icc (m + 1) (m + n)` vanish, then `b = 0`
(`\ref{thm:turan-lagrange-power-sum-duality}`). -/
theorem eq_zero_of_forall_mem_Icc_lagrange_power_sum_eq_zero {n : ℕ}
    {z : Fin n → ℂ} (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0)
    {b : Fin n → ℂ} {m : ℕ}
    (hvan : ∀ ν ∈ Finset.Icc (m + 1) (m + n), ∑ j : Fin n, b j * (z j) ^ ν = 0) :
    b = 0 := by
  funext i
  rw [Pi.zero_apply, coeff_extract_eq_sum_lagrangeNodeProjector_mul_power_sum hinj hz b m i]
  refine Finset.sum_eq_zero fun ν hν ↦ ?_
  rw [hvan ν hν, mul_zero]

/-- **Turán's Power-Sum Filter Identity**: for `n` pairwise distinct nonzero complex nodes `z`,
the initial coefficient sum `∑ j, b j` equals the pairing of `lagrangeRecipFilter z m` against
the `n` consecutive generalized power sums over `Finset.Icc (m + 1) (m + n)`
(`\ref{thm:turan-lagrange-power-sum-duality}`). -/
theorem sum_coeff_eq_sum_lagrangeRecipFilter_coeff_mul_power_sum {n : ℕ}
    {z : Fin n → ℂ} (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0)
    (b : Fin n → ℂ) (m : ℕ) :
    ∑ j : Fin n, b j =
      ∑ ν ∈ Finset.Icc (m + 1) (m + n),
        (lagrangeRecipFilter z m).coeff ν * ∑ j : Fin n, b j * (z j) ^ ν := by
  rw [← weighted_eval_sum_eq_power_sum_pairing z b m (lagrangeRecipFilter z m)
    (support_lagrangeRecipFilter_subset z m)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_lagrangeRecipFilter_self hinj hz m j, mul_one]

/-- Triangle-inequality lower bound relating `‖∑ j, b j‖` to the coefficient norms of
`lagrangeRecipFilter z m` and the power-sum norms across `Finset.Icc (m + 1) (m + n)`
(`\ref{thm:turan-lagrange-power-sum-duality}`). -/
theorem norm_sum_le_sum_norm_coeff_lagrangeRecipFilter_mul_norm_power_sum {n : ℕ}
    {z : Fin n → ℂ} (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0)
    (b : Fin n → ℂ) (m : ℕ) :
    ‖∑ j : Fin n, b j‖ ≤
      ∑ ν ∈ Finset.Icc (m + 1) (m + n),
        ‖(lagrangeRecipFilter z m).coeff ν‖ * ‖∑ j : Fin n, b j * (z j) ^ ν‖ := by
  rw [sum_coeff_eq_sum_lagrangeRecipFilter_coeff_mul_power_sum hinj hz b m]
  calc
    ‖∑ ν ∈ Finset.Icc (m + 1) (m + n),
        (lagrangeRecipFilter z m).coeff ν * ∑ j : Fin n, b j * (z j) ^ ν‖
        ≤ ∑ ν ∈ Finset.Icc (m + 1) (m + n),
            ‖(lagrangeRecipFilter z m).coeff ν * ∑ j : Fin n, b j * (z j) ^ ν‖ :=
          norm_sum_le _ _
    _ = ∑ ν ∈ Finset.Icc (m + 1) (m + n),
          ‖(lagrangeRecipFilter z m).coeff ν‖ * ‖∑ j : Fin n, b j * (z j) ^ ν‖ :=
          Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _

/-! ### 3. Uniqueness Characterization and Symmetries of the Shifted Filter -/

/-- Any polynomial `D ∈ ℂ[X]` supported inside `Finset.Icc (m + 1) (m + n)` that vanishes on `n`
pairwise distinct nonzero nodes `z : Fin n → ℂ` must be identically zero
(`\ref{lem:turan-shifted-window-zero}`). -/
theorem eq_zero_of_support_subset_Icc_of_eval_eq_zero {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) (m : ℕ)
    (D : Polynomial ℂ)
    (hsupp : ∀ k ∈ D.support, k ∈ Finset.Icc (m + 1) (m + n))
    (heval : ∀ j : Fin n, D.eval (z j) = 0) :
    D = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Polynomial.support_eq_empty.mp ?_
    ext k
    simp only [Finset.notMem_empty, iff_false]
    intro hk
    have hbounds := Finset.mem_Icc.mp (hsupp k hk)
    omega
  · have hdvd : (Polynomial.X : Polynomial ℂ) ^ (m + 1) ∣ D := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      by_contra hd_ne
      have hge := (Finset.mem_Icc.mp (hsupp d (Polynomial.mem_support_iff.mpr hd_ne))).1
      omega
    rcases hdvd with ⟨R, hDR⟩
    have hR_zero : R = 0 := by
      by_contra hR_ne
      have hX_ne : (Polynomial.X : Polynomial ℂ) ^ (m + 1) ≠ 0 :=
        pow_ne_zero (m + 1) Polynomial.X_ne_zero
      have hD_ne : D ≠ 0 := by
        rw [hDR]
        exact mul_ne_zero hX_ne hR_ne
      have hD_deg_le : D.natDegree ≤ m + n :=
        (Finset.mem_Icc.mp
          (hsupp D.natDegree (Polynomial.natDegree_mem_support_of_ne_zero hD_ne))).2
      have hD_deg_eq : D.natDegree = (m + 1) + R.natDegree := by
        rw [hDR, Polynomial.natDegree_mul hX_ne hR_ne, Polynomial.natDegree_X_pow]
      have hR_deg_lt : R.natDegree < Fintype.card (Fin n) := by
        rw [Fintype.card_fin]
        omega
      have hR_eval : ∀ j : Fin n, R.eval (z j) = 0 := by
        intro j
        have hj : ((Polynomial.X : Polynomial ℂ) ^ (m + 1) * R).eval (z j) = 0 := by
          rw [← hDR]
          exact heval j
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hj
        exact (mul_eq_zero.mp hj).resolve_left (pow_ne_zero (m + 1) (hz j))
      exact hR_ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero R hinj hR_eval hR_deg_lt)
    rw [hDR, hR_zero, mul_zero]

/-- Two polynomials supported inside `Finset.Icc (m + 1) (m + n)` that take identical values on
`n` pairwise distinct nonzero nodes `z : Fin n → ℂ` are equal
(`\ref{thm:turan-lagrange-recip-uniqueness}`). -/
theorem eq_of_support_subset_Icc_of_eval_eq {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) (m : ℕ)
    (P Q : Polynomial ℂ)
    (hP : ∀ k ∈ P.support, k ∈ Finset.Icc (m + 1) (m + n))
    (hQ : ∀ k ∈ Q.support, k ∈ Finset.Icc (m + 1) (m + n))
    (heval : ∀ j : Fin n, P.eval (z j) = Q.eval (z j)) :
    P = Q := by
  suffices hsub : P - Q = 0 by exact sub_eq_zero.mp hsub
  refine eq_zero_of_support_subset_Icc_of_eval_eq_zero hinj hz m (P - Q) ?_ ?_
  · intro k hk
    have hdiff_ne : P.coeff k - Q.coeff k ≠ 0 := by
      rw [← Polynomial.coeff_sub]
      exact Polynomial.mem_support_iff.mp hk
    by_cases hPk : P.coeff k = 0
    · rw [hPk, zero_sub, neg_ne_zero] at hdiff_ne
      exact hQ k (Polynomial.mem_support_iff.mpr hdiff_ne)
    · exact hP k (Polynomial.mem_support_iff.mpr hPk)
  · intro j
    rw [Polynomial.eval_sub, heval j, sub_self]

/-- **Uniqueness Characterization of `lagrangeRecipFilter`**: `lagrangeRecipFilter z m` is the
unique polynomial in `ℂ[X]` supported inside `Finset.Icc (m + 1) (m + n)` taking the value `1`
at each of the `n` pairwise distinct nonzero nodes `z j`
(`\ref{thm:turan-lagrange-recip-uniqueness}`). -/
theorem eq_lagrangeRecipFilter_of_support_of_eval {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) (m : ℕ)
    (P : Polynomial ℂ)
    (hsupp : ∀ k ∈ P.support, k ∈ Finset.Icc (m + 1) (m + n))
    (heval : ∀ j : Fin n, P.eval (z j) = 1) :
    P = lagrangeRecipFilter z m := by
  refine eq_of_support_subset_Icc_of_eval_eq hinj hz m P (lagrangeRecipFilter z m)
    hsupp (support_lagrangeRecipFilter_subset z m) ?_
  intro j
  rw [heval j, eval_lagrangeRecipFilter_self hinj hz m j]

/-- Uniqueness characterization of the individual node projector `lagrangeNodeProjector z m i`
on `Finset.Icc (m + 1) (m + n)` (`\ref{thm:turan-lagrange-recip-uniqueness}`). -/
theorem eq_lagrangeNodeProjector_of_support_of_eval {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0) (m : ℕ) (i : Fin n)
    (P : Polynomial ℂ)
    (hsupp : ∀ k ∈ P.support, k ∈ Finset.Icc (m + 1) (m + n))
    (heval : ∀ j : Fin n, P.eval (z j) = if j = i then 1 else 0) :
    P = lagrangeNodeProjector z m i := by
  refine eq_of_support_subset_Icc_of_eval_eq hinj hz m P (lagrangeNodeProjector z m i)
    hsupp (support_lagrangeNodeProjector_subset z m i) ?_
  intro j
  rw [heval j]
  split_ifs with hji
  · subst hji
    exact (eval_lagrangeNodeProjector_self hinj hz m j).symm
  · exact (eval_lagrangeNodeProjector_ne z m hji).symm

/-- **Permutation Symmetry of `lagrangeRecipFilter`**: permuting `n` distinct nonzero nodes via
any `σ : Equiv.Perm (Fin n)` leaves `lagrangeRecipFilter` unchanged
(`\ref{cor:turan-lagrange-recip-symmetry}`). -/
theorem lagrangeRecipFilter_comp_equiv {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0)
    (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    lagrangeRecipFilter (z ∘ σ) m = lagrangeRecipFilter z m := by
  symm
  refine eq_lagrangeRecipFilter_of_support_of_eval (hinj.comp σ.injective)
    (fun j ↦ hz (σ j)) m (lagrangeRecipFilter z m)
    (support_lagrangeRecipFilter_subset z m) ?_
  intro j
  exact eval_lagrangeRecipFilter_self hinj hz m (σ j)

/-- **Scaling Covariance of `lagrangeRecipFilter` Coefficients**: dilating all nodes by `c ≠ 0`
scales the $\nu$-th coefficient of `lagrangeRecipFilter` by `c⁻¹ ^ ν`
(`\ref{cor:turan-lagrange-recip-symmetry}`). -/
theorem coeff_lagrangeRecipFilter_mul_left {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (hz : ∀ j : Fin n, z j ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (m ν : ℕ) :
    (lagrangeRecipFilter (fun j ↦ c * z j) m).coeff ν =
      c⁻¹ ^ ν * (lagrangeRecipFilter z m).coeff ν := by
  set Q : Polynomial ℂ :=
    ∑ r ∈ Finset.Icc (m + 1) (m + n),
      Polynomial.C (c⁻¹ ^ r * (lagrangeRecipFilter z m).coeff r) * Polynomial.X ^ r
  have hQ_coeff : ∀ k : ℕ, Q.coeff k = c⁻¹ ^ k * (lagrangeRecipFilter z m).coeff k := by
    intro k
    dsimp [Q]
    rw [coeff_sum_finset]
    by_cases hk : k ∈ Finset.Icc (m + 1) (m + n)
    · calc
        (∑ r ∈ Finset.Icc (m + 1) (m + n),
            (Polynomial.C (c⁻¹ ^ r * (lagrangeRecipFilter z m).coeff r) *
              Polynomial.X ^ r).coeff k)
            = (Polynomial.C (c⁻¹ ^ k * (lagrangeRecipFilter z m).coeff k) *
                Polynomial.X ^ k).coeff k := by
              refine Finset.sum_eq_single k (fun r _ hrk ↦ ?_) (fun hk_abs ↦ absurd hk hk_abs)
              simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hrk.symm, ↓reduceIte,
                mul_zero]
        _ = c⁻¹ ^ k * (lagrangeRecipFilter z m).coeff k := by
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · have h0 : (lagrangeRecipFilter z m).coeff k = 0 :=
        Polynomial.notMem_support_iff.mp fun hs ↦
          hk (support_lagrangeRecipFilter_subset z m k hs)
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrk : k ≠ r := fun heq ↦ hk (heq ▸ hr)
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hrk, ↓reduceIte, mul_zero]
  have hQ_eq : Q = lagrangeRecipFilter (fun j ↦ c * z j) m := by
    have hinj_c : Function.Injective (fun j ↦ c * z j) :=
      fun _ _ h ↦ hinj (mul_left_cancel₀ hc h)
    have hz_c : ∀ j : Fin n, c * z j ≠ 0 := fun j ↦ mul_ne_zero hc (hz j)
    refine eq_lagrangeRecipFilter_of_support_of_eval hinj_c hz_c m Q ?_ ?_
    · intro k hk
      have hne_orig : (lagrangeRecipFilter z m).coeff k ≠ 0 := by
        intro h0
        apply Polynomial.mem_support_iff.mp hk
        rw [hQ_coeff k, h0, mul_zero]
      exact support_lagrangeRecipFilter_subset z m k (Polynomial.mem_support_iff.mpr hne_orig)
    · intro j
      dsimp [Q]
      rw [eval_sum_finset, ← eval_lagrangeRecipFilter_self hinj hz m j,
        eval_eq_sum_Icc_of_support_subset (support_lagrangeRecipFilter_subset z m)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        mul_pow]
      calc
        c⁻¹ ^ r * (lagrangeRecipFilter z m).coeff r * (c ^ r * z j ^ r)
            = (c⁻¹ * c) ^ r * ((lagrangeRecipFilter z m).coeff r * z j ^ r) := by
              rw [mul_pow]
              ring
        _ = (lagrangeRecipFilter z m).coeff r * z j ^ r := by
              rw [inv_mul_cancel₀ hc, one_pow, one_mul]
  rw [← hQ_eq, hQ_coeff]

/-! ### 4. Newton Divided-Difference Closed Forms ($n = 1, 2$) and Pole Cancellation -/

/-- Closed form of `lagrangeRecipFilter` on a single node (`n = 1`):
`lagrangeRecipFilter z m = C ((z 0)⁻¹ ^ (m + 1)) * X ^ (m + 1)`
(`\ref{prop:turan-lagrange-closed-form-one}`). -/
theorem lagrangeRecipFilter_fin_one (z : Fin 1 → ℂ) (m : ℕ) :
    lagrangeRecipFilter z m =
      Polynomial.C ((z 0)⁻¹ ^ (m + 1)) * Polynomial.X ^ (m + 1) := by
  rw [lagrangeRecipFilter_def, Fin.sum_univ_one, lagrangeBasisNode_fin_one z 0, mul_one]

/-- Single nonzero coefficient of `lagrangeRecipFilter` at `n = 1`
(`\ref{prop:turan-lagrange-closed-form-one}`). -/
theorem coeff_lagrangeRecipFilter_fin_one (z : Fin 1 → ℂ) (m : ℕ) :
    (lagrangeRecipFilter z m).coeff (m + 1) = (z 0)⁻¹ ^ (m + 1) := by
  rw [lagrangeRecipFilter_fin_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]

/-- Modulus of the `(m + 1)`-st coefficient of `lagrangeRecipFilter` at `n = 1`
(`\ref{prop:turan-lagrange-closed-form-one}`). -/
theorem norm_coeff_lagrangeRecipFilter_fin_one (z : Fin 1 → ℂ) (m : ℕ) :
    ‖(lagrangeRecipFilter z m).coeff (m + 1)‖ = ‖z 0‖⁻¹ ^ (m + 1) := by
  rw [coeff_lagrangeRecipFilter_fin_one, norm_pow, norm_inv]

/-- Exact $\ell^1$-norm of the coefficients of `lagrangeRecipFilter` over `Icc (m + 1) (m + 1)`
at `n = 1` (`\ref{prop:turan-lagrange-closed-form-one}`). -/
theorem sum_norm_coeff_lagrangeRecipFilter_fin_one (z : Fin 1 → ℂ) (m : ℕ) :
    ∑ ν ∈ Finset.Icc (m + 1) (m + 1), ‖(lagrangeRecipFilter z m).coeff ν‖ =
      ‖z 0‖⁻¹ ^ (m + 1) := by
  rw [Finset.Icc_self, Finset.sum_singleton, norm_coeff_lagrangeRecipFilter_fin_one]

/-- Explicit two-monomial Lagrange quotient closed form of `lagrangeRecipFilter` on two nodes
(`n = 2`) (`\ref{thm:turan-newton-closed-form-two}`). -/
theorem lagrangeRecipFilter_fin_two (z : Fin 2 → ℂ) (m : ℕ) :
    lagrangeRecipFilter z m =
      Polynomial.C
          ((z 0 * (z 1)⁻¹ ^ (m + 1) - z 1 * (z 0)⁻¹ ^ (m + 1)) * (z 0 - z 1)⁻¹) *
        Polynomial.X ^ (m + 1) +
      Polynomial.C
          (((z 0)⁻¹ ^ (m + 1) - (z 1)⁻¹ ^ (m + 1)) * (z 0 - z 1)⁻¹) *
        Polynomial.X ^ (m + 2) := by
  rw [lagrangeRecipFilter_def, Fin.sum_univ_two, lagrangeBasisNode_fin_two_zero,
    lagrangeBasisNode_fin_two_one]
  have hneg : (z 1 - z 0)⁻¹ = -(z 0 - z 1)⁻¹ := by
    rw [← neg_sub (z 0) (z 1), inv_neg]
  rw [hneg, pow_succ Polynomial.X (m + 1)]
  simp only [map_mul, map_sub, map_neg]
  ring

private lemma sub_pow_eq_sub_mul_homogeneous_sum (u v : ℂ) (N : ℕ) :
    u ^ (N + 1) - v ^ (N + 1) =
      (u - v) * ∑ k ∈ Finset.range (N + 1), u ^ k * v ^ (N - k) := by
  induction N with
  | zero =>
    simp only [Nat.zero_add, pow_one, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      pow_zero, mul_one]
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hshift :
        ∑ k ∈ Finset.range (N + 1), u ^ k * v ^ (N + 1 - k) =
          v * ∑ k ∈ Finset.range (N + 1), u ^ k * v ^ (N - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : N + 1 - k = (N - k) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hshift]
    calc
      u ^ (N + 2) - v ^ (N + 2)
          = (u - v) * u ^ (N + 1) + v * (u ^ (N + 1) - v ^ (N + 1)) := by ring
      _ = (u - v) * u ^ (N + 1) +
            v * ((u - v) * ∑ k ∈ Finset.range (N + 1), u ^ k * v ^ (N - k)) := by rw [ih]
      _ = (u - v) *
            (v * (∑ k ∈ Finset.range (N + 1), u ^ k * v ^ (N - k)) + u ^ (N + 1)) := by ring

/-- **Newton Divided-Difference Formula for `[X ^ (m + 1)] lagrangeRecipFilter` at `n = 2`**:
for distinct nonzero nodes `z 0 ≠ z 1`, `(z 0 - z 1)⁻¹` cancels to yield the homogeneous
reciprocal sum `∑ k ∈ range (m + 2), (z 0)⁻¹ ^ k * (z 1)⁻¹ ^ (m + 1 - k)`
(`\ref{thm:turan-newton-closed-form-two}`). -/
theorem coeff_lagrangeRecipFilter_fin_two_succ {z : Fin 2 → ℂ}
    (hne : z 0 ≠ z 1) (hz0 : z 0 ≠ 0) (hz1 : z 1 ≠ 0) (m : ℕ) :
    (lagrangeRecipFilter z m).coeff (m + 1) =
      ∑ k ∈ Finset.range (m + 2), (z 0)⁻¹ ^ k * (z 1)⁻¹ ^ (m + 1 - k) := by
  have hsub : z 0 - z 1 ≠ 0 := sub_ne_zero.mpr hne
  have h0 : z 0 * (z 0)⁻¹ = 1 := mul_inv_cancel₀ hz0
  have h1 : z 1 * (z 1)⁻¹ = 1 := mul_inv_cancel₀ hz1
  rw [lagrangeRecipFilter_fin_two]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
    Polynomial.coeff_X_pow, show m + 1 ≠ m + 2 by omega, ↓reduceIte, mul_zero, add_zero]
  have hnum :
      z 0 * (z 1)⁻¹ ^ (m + 1) - z 1 * (z 0)⁻¹ ^ (m + 1) =
        z 0 * z 1 * ((z 1)⁻¹ ^ (m + 2) - (z 0)⁻¹ ^ (m + 2)) := by
    calc
      z 0 * (z 1)⁻¹ ^ (m + 1) - z 1 * (z 0)⁻¹ ^ (m + 1)
          = z 0 * (z 1 * (z 1)⁻¹) * (z 1)⁻¹ ^ (m + 1) -
              z 1 * (z 0 * (z 0)⁻¹) * (z 0)⁻¹ ^ (m + 1) := by rw [h0, h1, mul_one, mul_one]
      _ = z 0 * z 1 * ((z 1)⁻¹ ^ (m + 2) - (z 0)⁻¹ ^ (m + 2)) := by
            rw [pow_succ (z 1)⁻¹ (m + 1), pow_succ (z 0)⁻¹ (m + 1)]
            ring
  have hinv_diff : z 0 * z 1 * ((z 1)⁻¹ - (z 0)⁻¹) = z 0 - z 1 := by
    linear_combination z 0 * h1 - z 1 * h0
  rw [hnum, sub_pow_eq_sub_mul_homogeneous_sum (z 1)⁻¹ (z 0)⁻¹ (m + 1)]
  calc
    z 0 * z 1 *
        (((z 1)⁻¹ - (z 0)⁻¹) *
          ∑ k ∈ Finset.range (m + 2), (z 1)⁻¹ ^ k * (z 0)⁻¹ ^ (m + 1 - k)) * (z 0 - z 1)⁻¹
        = ((z 0 * z 1 * ((z 1)⁻¹ - (z 0)⁻¹)) * (z 0 - z 1)⁻¹) *
            ∑ k ∈ Finset.range (m + 2), (z 1)⁻¹ ^ k * (z 0)⁻¹ ^ (m + 1 - k) := by ring
    _ = ∑ k ∈ Finset.range (m + 2), (z 1)⁻¹ ^ k * (z 0)⁻¹ ^ (m + 1 - k) := by
          rw [hinv_diff, mul_inv_cancel₀ hsub, one_mul]
    _ = ∑ k ∈ Finset.range (m + 2), (z 0)⁻¹ ^ k * (z 1)⁻¹ ^ (m + 1 - k) := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [show m + 2 - 1 - k = m + 1 - k by omega,
            show m + 1 - (m + 1 - k) = k by omega, mul_comm]

/-- **Newton Divided-Difference Formula for `[X ^ (m + 2)] lagrangeRecipFilter` at `n = 2`**:
for distinct nonzero nodes `z 0 ≠ z 1`, `[X ^ (m + 2)] lagrangeRecipFilter z m` equals
`- ∑ k ∈ range (m + 1), (z 0)⁻¹ ^ (k + 1) * (z 1)⁻¹ ^ (m + 1 - k)`
(`\ref{thm:turan-newton-closed-form-two}`). -/
theorem coeff_lagrangeRecipFilter_fin_two_add_two {z : Fin 2 → ℂ}
    (hne : z 0 ≠ z 1) (hz0 : z 0 ≠ 0) (hz1 : z 1 ≠ 0) (m : ℕ) :
    (lagrangeRecipFilter z m).coeff (m + 2) =
      -∑ k ∈ Finset.range (m + 1), (z 0)⁻¹ ^ (k + 1) * (z 1)⁻¹ ^ (m + 1 - k) := by
  have hsub : z 0 - z 1 ≠ 0 := sub_ne_zero.mpr hne
  have h0 : z 0 * (z 0)⁻¹ = 1 := mul_inv_cancel₀ hz0
  have h1 : z 1 * (z 1)⁻¹ = 1 := mul_inv_cancel₀ hz1
  rw [lagrangeRecipFilter_fin_two]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
    Polynomial.coeff_X_pow, show m + 2 ≠ m + 1 by omega, ↓reduceIte, mul_zero, zero_add]
  have hinv_diff : (z 0)⁻¹ - (z 1)⁻¹ = -(z 0 - z 1) * ((z 0)⁻¹ * (z 1)⁻¹) := by
    calc
      (z 0)⁻¹ - (z 1)⁻¹
          = (z 1 * (z 1)⁻¹) * (z 0)⁻¹ - (z 0 * (z 0)⁻¹) * (z 1)⁻¹ := by
              rw [h0, h1, one_mul, one_mul]
      _ = -(z 0 - z 1) * ((z 0)⁻¹ * (z 1)⁻¹) := by ring
  rw [sub_pow_eq_sub_mul_homogeneous_sum (z 0)⁻¹ (z 1)⁻¹ m, hinv_diff]
  calc
    -(z 0 - z 1) * ((z 0)⁻¹ * (z 1)⁻¹) *
        (∑ k ∈ Finset.range (m + 1), (z 0)⁻¹ ^ k * (z 1)⁻¹ ^ (m - k)) * (z 0 - z 1)⁻¹
        = -(((z 0 - z 1) * (z 0 - z 1)⁻¹) *
            (((z 0)⁻¹ * (z 1)⁻¹) *
              ∑ k ∈ Finset.range (m + 1), (z 0)⁻¹ ^ k * (z 1)⁻¹ ^ (m - k))) := by ring
    _ = -∑ k ∈ Finset.range (m + 1), (z 0)⁻¹ ^ (k + 1) * (z 1)⁻¹ ^ (m + 1 - k) := by
          rw [mul_inv_cancel₀ hsub, one_mul]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [pow_succ (z 0)⁻¹ k, show m + 1 - k = (m - k) + 1 by omega,
            pow_succ (z 1)⁻¹ (m - k)]
          ring

/-- **Pole-Free Newton Expansion of `lagrangeRecipFilter` at `n = 2`**: for distinct nonzero
nodes `z 0 ≠ z 1`, `lagrangeRecipFilter z m` expands purely in `(z 0)⁻¹` and `(z 1)⁻¹` with no
`(z 0 - z 1)⁻¹` singularity (`\ref{thm:turan-newton-closed-form-two}`). -/
theorem lagrangeRecipFilter_fin_two_eq_newton {z : Fin 2 → ℂ}
    (hne : z 0 ≠ z 1) (hz0 : z 0 ≠ 0) (hz1 : z 1 ≠ 0) (m : ℕ) :
    lagrangeRecipFilter z m =
      Polynomial.C
          (∑ k ∈ Finset.range (m + 2), (z 0)⁻¹ ^ k * (z 1)⁻¹ ^ (m + 1 - k)) *
        Polynomial.X ^ (m + 1) -
      Polynomial.C
          (∑ k ∈ Finset.range (m + 1), (z 0)⁻¹ ^ (k + 1) * (z 1)⁻¹ ^ (m + 1 - k)) *
        Polynomial.X ^ (m + 2) := by
  have hc1 := coeff_lagrangeRecipFilter_fin_two_succ hne hz0 hz1 m
  have hc2 := coeff_lagrangeRecipFilter_fin_two_add_two hne hz0 hz1 m
  ext k
  by_cases hk1 : k = m + 1
  · subst hk1
    rw [hc1]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
      Polynomial.coeff_X_pow, show m + 1 ≠ m + 2 by omega, ↓reduceIte, mul_zero, sub_zero]
  · by_cases hk2 : k = m + 2
    · subst hk2
      rw [hc2]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
        mul_one, Polynomial.coeff_X_pow, show m + 2 ≠ m + 1 by omega, ↓reduceIte, mul_zero,
        zero_sub]
    · have hout : (lagrangeRecipFilter z m).coeff k = 0 := by
        by_cases hlt : k < m + 1
        · exact coeff_lagrangeRecipFilter_eq_zero_of_lt z m k hlt
        · exact coeff_lagrangeRecipFilter_eq_zero_of_gt z m k (by omega)
      rw [hout]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk1, hk2,
        ↓reduceIte, mul_zero, sub_zero]

private lemma norm_homogeneous_inv_sum_le {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (N : ℕ) (f g : ℕ → ℕ) :
    ‖∑ k ∈ Finset.range N, u ^ (f k) * v ^ (g k)‖ ≤ (N : ℝ) := by
  calc
    ‖∑ k ∈ Finset.range N, u ^ (f k) * v ^ (g k)‖
        ≤ ∑ k ∈ Finset.range N, ‖u ^ (f k) * v ^ (g k)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, norm_pow, norm_pow]
          simpa only [mul_one] using
            mul_le_mul (pow_le_one₀ (norm_nonneg _) hu) (pow_le_one₀ (norm_nonneg _) hv)
              (pow_nonneg (norm_nonneg _) _) zero_le_one
    _ = (N : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Uniform exterior-disk $\ell^1$ coefficient bound at `n = 2`: whenever `z 0 ≠ z 1` satisfy
`1 ≤ ‖z 0‖` and `1 ≤ ‖z 1‖`, the coefficient sum of `lagrangeRecipFilter z m` across
`Finset.Icc (m + 1) (m + 2)` is at most `2 * m + 3`, independent of `‖z 0 - z 1‖`
(`\ref{thm:turan-newton-closed-form-two}`). -/
theorem sum_norm_coeff_lagrangeRecipFilter_fin_two_le {z : Fin 2 → ℂ}
    (hne : z 0 ≠ z 1) (hz0 : 1 ≤ ‖z 0‖) (hz1 : 1 ≤ ‖z 1‖) (m : ℕ) :
    ∑ ν ∈ Finset.Icc (m + 1) (m + 2), ‖(lagrangeRecipFilter z m).coeff ν‖ ≤
      2 * (m : ℝ) + 3 := by
  have hne0 : z 0 ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hz0
    linarith
  have hne1 : z 1 ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hz1
    linarith
  have hinv0 : ‖(z 0)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz0
  have hinv1 : ‖(z 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz1
  have hpair : Finset.Icc (m + 1) (m + 2) = {m + 1, m + 2} := by
    ext ν
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hpair, Finset.sum_pair (by omega),
    coeff_lagrangeRecipFilter_fin_two_succ hne hne0 hne1 m,
    coeff_lagrangeRecipFilter_fin_two_add_two hne hne0 hne1 m, norm_neg]
  have hb1 := norm_homogeneous_inv_sum_le hinv0 hinv1 (m + 2) (fun k ↦ k) (fun k ↦ m + 1 - k)
  have hb2 := norm_homogeneous_inv_sum_le hinv0 hinv1 (m + 1) (fun k ↦ k + 1) (fun k ↦ m + 1 - k)
  push_cast at hb1 hb2
  linarith

/-! ### 5. Three Hypothesis-Sharpness Counterexample Families -/

/-- The $k$-th $n$-th root-of-unity node
$$\zeta_{n, k} = \exp\!\left(\frac{2 \pi i k}{n}\right) \in \mathbb{C}$$
used in the optimal window-length counterexample (`\ref{def:turan-unit-root-node}`). -/
noncomputable def lagrangeUnitRootNode (n k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))

/-- Definitional exponential formula for `TuranFirst.lagrangeUnitRootNode`
(`\ref{def:turan-unit-root-node}`). -/
theorem lagrangeUnitRootNode_def (n k : ℕ) :
    lagrangeUnitRootNode n k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) :=
  rfl

/-- At index `k = 0`, `lagrangeUnitRootNode n 0 = 1` (`\ref{def:turan-unit-root-node}`). -/
@[simp]
theorem lagrangeUnitRootNode_zero_right (n : ℕ) :
    lagrangeUnitRootNode n 0 = 1 := by
  simp [lagrangeUnitRootNode_def]

/-- At degenerate modulus `n = 0`, division by zero in `ℂ` yields `lagrangeUnitRootNode 0 k = 1`
(`\ref{def:turan-unit-root-node}`). -/
@[simp]
theorem lagrangeUnitRootNode_zero_left (k : ℕ) :
    lagrangeUnitRootNode 0 k = 1 := by
  simp [lagrangeUnitRootNode_def]

/-- Every root-of-unity node `lagrangeUnitRootNode n k` lies on the unit circle `‖ζ‖ = 1`
(`\ref{thm:turan-window-length-counterexample}`). -/
theorem norm_lagrangeUnitRootNode (n k : ℕ) :
    ‖lagrangeUnitRootNode n k‖ = 1 := by
  rw [lagrangeUnitRootNode_def]
  have hreal :
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ) =
        ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hreal]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma nat_sub_eq_int_mul_of_unitRoot_eq {n a b : ℕ} (hn : 0 < n)
    (heq : lagrangeUnitRootNode n a = lagrangeUnitRootNode n b) :
    ∃ c : ℤ, (a : ℤ) = (b : ℤ) + c * (n : ℤ) := by
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  simp only [lagrangeUnitRootNode_def] at heq
  rcases Complex.exp_eq_exp_iff_exists_int.mp heq with ⟨c, hc⟩
  have hmul :
      (2 * (Real.pi : ℂ) * Complex.I) * (a : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) * ((b : ℂ) + (c : ℂ) * (n : ℂ)) := by
    have hstep := congr_arg (fun w : ℂ ↦ w * (n : ℂ)) hc
    rw [div_mul_cancel₀ _ hn_c, add_mul, div_mul_cancel₀ _ hn_c] at hstep
    linear_combination hstep
  have hcast : (a : ℂ) = (b : ℂ) + (c : ℂ) * (n : ℂ) := mul_left_cancel₀ h2pi_ne hmul
  have hint_c : ((a : ℤ) : ℂ) = (((b : ℤ) + c * (n : ℤ) : ℤ) : ℂ) := by
    push_cast
    exact hcast
  exact ⟨c, Int.cast_injective hint_c⟩

/-- For every `n : ℕ`, the finite node map `fun j : Fin n ↦ lagrangeUnitRootNode n j` is
injective (`\ref{thm:turan-window-length-counterexample}`). -/
theorem injective_lagrangeUnitRootNode_fin (n : ℕ) :
    Function.Injective (fun j : Fin n ↦ lagrangeUnitRootNode n j) := by
  intro j k hjk
  rcases nat_sub_eq_int_mul_of_unitRoot_eq (Fin.pos j) hjk with ⟨c, hint⟩
  have hj_lt : j.1 < n := j.2
  have hk_lt : k.1 < n := k.2
  have hc0 : c = 0 := by
    by_cases hc_pos : 0 < c
    · have hge : (n : ℤ) ≤ c * (n : ℤ) := by nlinarith
      omega
    · by_cases hc_neg : c < 0
      · have hle : c * (n : ℤ) ≤ -(n : ℤ) := by nlinarith
        omega
      · omega
  subst hc0
  exact Fin.ext (by omega)

/-- Whenever `n` does not divide `ν` (and `0 < n`), the unweighted $\nu$-th power sum of the
$n$-th roots of unity vanishes (`\ref{thm:turan-window-length-counterexample}`). -/
theorem sum_pow_lagrangeUnitRootNode_eq_zero {n ν : ℕ}
    (hn : 0 < n) (hndvd : ¬ n ∣ ν) :
    ∑ j : Fin n, (lagrangeUnitRootNode n j) ^ ν = 0 := by
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set ζ : ℂ := lagrangeUnitRootNode n ν
  have hswap : ∀ j : Fin n, (lagrangeUnitRootNode n j) ^ ν = ζ ^ (j : ℕ) := by
    intro j
    dsimp [ζ]
    simp only [lagrangeUnitRootNode_def, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hpow_n : ζ ^ n = 1 := by
    dsimp [ζ]
    rw [lagrangeUnitRootNode_def, ← Complex.exp_nat_mul]
    have hexp :
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (ν : ℂ) / (n : ℂ)) =
          (ν : ℂ) * (2 * Real.pi * Complex.I) := by
      calc
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (ν : ℂ) / (n : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I * (ν : ℂ) / (n : ℂ) * (n : ℂ) := by ring
        _ = 2 * (Real.pi : ℂ) * Complex.I * (ν : ℂ) := div_mul_cancel₀ _ hn_c
        _ = (ν : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [hexp]
    exact Complex.exp_nat_mul_two_pi_mul_I ν
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    have h0 : lagrangeUnitRootNode n ν = lagrangeUnitRootNode n 0 := by
      simpa only [lagrangeUnitRootNode_zero_right] using h1
    rcases nat_sub_eq_int_mul_of_unitRoot_eq hn h0 with ⟨c, hint⟩
    simp only [Nat.cast_zero, zero_add] at hint
    have hc_nonneg : 0 ≤ c := by nlinarith
    have hc_eq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc_nonneg
    rw [← hc_eq, mul_comm] at hint
    exact hndvd ⟨c.toNat, Int.ofNat.inj hint⟩
  have hsum :
      ∑ j : Fin n, (lagrangeUnitRootNode n j) ^ ν = ∑ k ∈ Finset.range n, ζ ^ k :=
    (Finset.sum_congr rfl fun j _ ↦ hswap j).trans
      (Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) n)
  rw [hsum, geom_sum_eq hζ_ne_one n, hpow_n, sub_self, zero_div]

/-- At the $n$-th step `ν = q * n + n = (q + 1) * n`, the root-of-unity power sum constructively
re-aligns to `(n : ℂ)` (`\ref{thm:turan-window-length-counterexample}`). -/
theorem sum_pow_lagrangeUnitRootNode_period (n q : ℕ) (hn : 0 < n) :
    ∑ j : Fin n, (lagrangeUnitRootNode n j) ^ (q * n + n) = (n : ℂ) := by
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hterm : ∀ j : Fin n, (lagrangeUnitRootNode n j) ^ (q * n + n) = 1 := by
    intro j
    rw [lagrangeUnitRootNode_def, ← Complex.exp_nat_mul]
    have hexp :
        ((q * n + n : ℕ) : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ)) =
          (((q + 1) * j.1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      calc
        ((q : ℂ) * (n : ℂ) + (n : ℂ)) *
            (2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) / (n : ℂ))
            = ((q : ℂ) + 1) *
                (2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ) / (n : ℂ) * (n : ℂ)) := by ring
        _ = ((q : ℂ) + 1) * (2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ)) := by
              rw [div_mul_cancel₀ _ hn_c]
        _ = ((q : ℂ) + 1) * (j.1 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [hexp]
    exact Complex.exp_nat_mul_two_pi_mul_I ((q + 1) * j.1)
  calc
    ∑ j : Fin n, (lagrangeUnitRootNode n j) ^ (q * n + n)
        = ∑ _ : Fin n, (1 : ℂ) := Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = (n : ℂ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Sharpness Counterexample Family 1 — Necessity of Window Length `n`**:
for every `n ≥ 2` and every `q : ℕ`, taking `m = q * n`, the $n$-th roots of unity
`z j = exp (2 π i j / n)`, and unit weights `b j = 1` gives `‖z j‖ = 1` (`1 ≤ ‖z j‖`),
`Function.Injective z`, and `‖∑ j, b j‖ = n ≠ 0`, yet **every** power sum in the shortened
`(n - 1)`-step window `Finset.Icc (m + 1) (m + n - 1)` vanishes identically
(`\ref{thm:turan-window-length-counterexample}`). -/
theorem window_length_pred_counterexample {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    let m : ℕ := q * n
    let z : Fin n → ℂ := fun j ↦
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ))
    let b : Fin n → ℂ := fun _ ↦ 1
    (∀ j : Fin n, ‖z j‖ = 1) ∧
      (∀ j : Fin n, 1 ≤ ‖z j‖) ∧
      Function.Injective z ∧
      ‖∑ j : Fin n, b j‖ = (n : ℝ) ∧
      (∑ j : Fin n, b j) ≠ 0 ∧
      ∀ ν ∈ Finset.Icc (m + 1) (m + n - 1),
        ∑ j : Fin n, b j * (z j) ^ ν = 0 := by
  dsimp only
  have hn_pos : 0 < n := by omega
  have hnorm : ∀ j : Fin n,
      ‖Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ))‖ = 1 :=
    fun j ↦ norm_lagrangeUnitRootNode n j
  have hsum_b : ∑ _ : Fin n, (1 : ℂ) = (n : ℂ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  refine ⟨hnorm, fun j ↦ (hnorm j).ge, injective_lagrangeUnitRootNode_fin n, ?_, ?_, ?_⟩
  · rw [hsum_b, Complex.norm_natCast]
  · rw [hsum_b]
    exact Nat.cast_ne_zero.mpr hn_pos.ne'
  · intro ν hν
    have hbounds := Finset.mem_Icc.mp hν
    have hndvd : ¬ n ∣ ν := by
      rintro ⟨c, rfl⟩
      have hgt : q < c := by
        refine not_le.mp fun hle ↦ ?_
        have hmul_le : c * n ≤ q * n := Nat.mul_le_mul_right n hle
        rw [mul_comm c n] at hmul_le
        omega
      have hmul_ge : (q + 1) * n ≤ c * n := Nat.mul_le_mul_right n hgt
      rw [Nat.add_one_mul, mul_comm c n] at hmul_ge
      omega
    have hvan := sum_pow_lagrangeUnitRootNode_eq_zero hn_pos hndvd
    simpa only [lagrangeUnitRootNode_def, one_mul] using hvan

/-- **Sharpness Counterexample Family 2 — Necessity of `1 ≤ min_j ‖z j‖` and Optimality of
`(min_j ‖z j‖) ^ (m + 1)` Scaling**: for any `0 < n`, any sub-unit radius `0 < r < 1`, and any
target threshold `ε > 0`, taking `z = fun _ ↦ (r : ℂ)` and `b = fun j ↦ if j.1 = 0 then 1 else 0`
yields `‖∑ j, b j‖ = 1` while `‖∑ j, b j * (z j) ^ ν‖ = r ^ ν ≤ r ^ (m + 1) < ε` throughout
`Finset.Icc (m + 1) (m + n)` for all sufficiently large `m`
(`\ref{thm:turan-sub-unit-modulus-counterexample}`). -/
theorem sub_unit_modulus_decay_counterexample {n : ℕ} (hn : 0 < n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {ε : ℝ} (hε : 0 < ε) :
    let z : Fin n → ℂ := fun _ ↦ (r : ℂ)
    let b : Fin n → ℂ := fun j ↦ if j.1 = 0 then 1 else 0
    (∀ j : Fin n, ‖z j‖ = r) ∧
      ‖∑ j : Fin n, b j‖ = 1 ∧
      (∀ ν : ℕ, ‖∑ j : Fin n, b j * (z j) ^ ν‖ = r ^ ν) ∧
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        ∀ ν ∈ Finset.Icc (m + 1) (m + n),
          ‖∑ j : Fin n, b j * (z j) ^ ν‖ ≤ r ^ (m + 1) ∧
            r ^ (m + 1) < ε := by
  dsimp only
  let j₀ : Fin n := ⟨0, hn⟩
  have hnorm_r : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hsum_one : (∑ j : Fin n, (if j.1 = 0 then (1 : ℂ) else 0)) = 1 := by
    refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun hj₀_abs ↦ ?_)).trans rfl
    · have hj_ne : j.1 ≠ 0 := fun hval ↦ hj (Fin.ext hval)
      simp only [hj_ne, ↓reduceIte]
    · exact absurd (Finset.mem_univ j₀) hj₀_abs
  have hpow_eval : ∀ ν : ℕ,
      ‖∑ j : Fin n, (if j.1 = 0 then (1 : ℂ) else 0) * (r : ℂ) ^ ν‖ = r ^ ν := by
    intro ν
    have hsingle :
        (∑ j : Fin n, (if j.1 = 0 then (1 : ℂ) else 0) * (r : ℂ) ^ ν) = (r : ℂ) ^ ν := by
      rw [← Finset.sum_mul, hsum_one, one_mul]
    rw [hsingle, norm_pow, hnorm_r]
  refine ⟨fun _ ↦ hnorm_r, ?_, hpow_eval, ?_⟩
  · rw [hsum_one, norm_one]
  · obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hr1
    refine ⟨M, fun m hm ν hν ↦ ?_⟩
    have hν_ge : m + 1 ≤ ν := (Finset.mem_Icc.mp hν).1
    have hm_le : M ≤ m + 1 := by omega
    rw [hpow_eval ν]
    exact ⟨pow_le_pow_of_le_one hr0.le hr1.le hν_ge,
      lt_of_le_of_lt (pow_le_pow_of_le_one hr0.le hr1.le hm_le) hM⟩

/-- **Sharpness Counterexample Family 3 — Necessity of Non-Vanishing Coefficient Sum**:
at `n = 2`, `z = fun _ ↦ (1 : ℂ)`, and `b = ![1, -1]`, every node satisfies `1 ≤ ‖z j‖` and
`b ≠ 0` (`‖b 0‖ + ‖b 1‖ = 2`), yet `∑ j, b j = 0` and `∑ j, b j * (z j) ^ ν = 0` for **all**
`ν : ℕ` (`\ref{thm:turan-zero-coeff-sum-counterexample}`). -/
theorem zero_coeff_sum_counterexample :
    let z : Fin 2 → ℂ := fun _ ↦ (1 : ℂ)
    let b : Fin 2 → ℂ := ![1, -1]
    (∀ j : Fin 2, 1 ≤ ‖z j‖) ∧
      b ≠ 0 ∧
      ‖b 0‖ + ‖b 1‖ = 2 ∧
      ∑ j : Fin 2, b j = 0 ∧
      ∀ ν : ℕ, ∑ j : Fin 2, b j * (z j) ^ ν = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [norm_one]
  · intro hb
    have h0 : (![(1 : ℂ), -1] : Fin 2 → ℂ) 0 = 0 := congr_fun hb 0
    exact one_ne_zero h0
  · simp only [Matrix.cons_val_zero, norm_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_neg]
    norm_num
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_neg_cancel]
  · intro ν
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow,
      mul_one, add_neg_cancel]

end TuranFirst
