module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Turán's Unit-Root Power-Sum Lower Bound and Prime-Window Divergence

Algebraic Newton–Girard recurrences for finite complex tuples, Turán's first main theorem
specialized to a unit anchor root (H. Jacquet and J. A. Shalika 1976, Lemma 1.2, P. Turán 1953),
divergence of finite prime-power Euler-product windows at the boundary abscissa
$\sigma = 1 / (n + 1)$ for arbitrary degree-$n$ complex Satake parameter families
(Jacquet–Shalika 1976, Proposition 2.3), explicit higher-rank witnesses, and sharpness of the
truncation window $\{1, \dots, n + 1\}$ via nontrivial $(n + 1)$-th roots of unity:
* **Monic root polynomials, Vieta coefficients, and Newton's recurrence**:
  `monicRootPoly`, `vietaSymCoeff`, `tuplePowerSum`, `newton_vieta_recurrence`, and
  `tuplePowerSum_gt_deg_recurrence`,
* **Turán's uniform unit-root power-sum lower bound**:
  `augUnitTuple`, `shiftedPowerSum`, `norm_vietaSymCoeff_augUnitTuple_le`,
  `turan_unit_powerSum_lower`, `exists_le_norm_shiftedPowerSum`,
  `exists_le_sq_norm_shiftedPowerSum`, and `exists_le_norm_anchored_powerSum`,
* **Prime-window divergence at $\sigma = 1 / (n + 1)$**:
  `turanPrimeWindow`, `one_div_cube_mul_one_div_le_turanPrimeWindow`,
  `not_summable_one_div_primes_sdiff`, `not_summable_turan_prime_window`, and
  `exists_finset_primes_le_sum_turanPrimeWindow`,
* **Concrete $n \ge 2$ witnesses and $(n + 1)$-th root-of-unity sharpness**:
  `unitaryImagPair`, `asymmNonUnitaryTriple`, `nontrivialRootsTuple`,
  `shiftedPowerSum_nontrivialRootsTuple_eq_zero`,
  `monicRootPoly_augUnitTuple_nontrivialRootsTuple`, and
  `exists_tuple_shiftedPowerSum_eq_zero_Icc_n`.

## Main declarations

- `Automorphic.EdgeLineNonvanishing.monicRootPoly`,
  `Automorphic.EdgeLineNonvanishing.vietaSymCoeff`,
  `Automorphic.EdgeLineNonvanishing.tuplePowerSum`,
  `Automorphic.EdgeLineNonvanishing.newton_vieta_recurrence`,
  `Automorphic.EdgeLineNonvanishing.tuplePowerSum_gt_deg_recurrence`
- `Automorphic.EdgeLineNonvanishing.augUnitTuple`,
  `Automorphic.EdgeLineNonvanishing.shiftedPowerSum`,
  `Automorphic.EdgeLineNonvanishing.norm_vietaSymCoeff_augUnitTuple_le`,
  `Automorphic.EdgeLineNonvanishing.turan_unit_powerSum_lower`,
  `Automorphic.EdgeLineNonvanishing.exists_le_norm_shiftedPowerSum`,
  `Automorphic.EdgeLineNonvanishing.exists_le_sq_norm_shiftedPowerSum`,
  `Automorphic.EdgeLineNonvanishing.exists_le_norm_anchored_powerSum`
- `Automorphic.EdgeLineNonvanishing.turanPrimeWindow`,
  `Automorphic.EdgeLineNonvanishing.one_div_cube_mul_one_div_le_turanPrimeWindow`,
  `Automorphic.EdgeLineNonvanishing.not_summable_one_div_primes_sdiff`,
  `Automorphic.EdgeLineNonvanishing.not_summable_turan_prime_window`,
  `Automorphic.EdgeLineNonvanishing.exists_finset_primes_le_sum_turanPrimeWindow`
- `Automorphic.EdgeLineNonvanishing.unitaryImagPair`,
  `Automorphic.EdgeLineNonvanishing.asymmNonUnitaryTriple`,
  `Automorphic.EdgeLineNonvanishing.nontrivialRootsTuple`,
  `Automorphic.EdgeLineNonvanishing.shiftedPowerSum_nontrivialRootsTuple_eq_zero`,
  `Automorphic.EdgeLineNonvanishing.monicRootPoly_augUnitTuple_nontrivialRootsTuple`,
  `Automorphic.EdgeLineNonvanishing.exists_tuple_shiftedPowerSum_eq_zero_Icc_n`,
  `Automorphic.EdgeLineNonvanishing.not_forall_exists_pos_norm_shiftedPowerSum_Icc_n`
-/

@[expose] public section

open scoped Polynomial

namespace Automorphic.EdgeLineNonvanishing

section NewtonPowerSums

/-- Monic degree-$d$ polynomial $\prod_{j=0}^{d-1} (X - x_j) \in \mathbb{C}[X]$ attached to a
complex tuple $x : \mathrm{Fin}\,d \to \mathbb{C}$. -/
noncomputable def monicRootPoly {d : ℕ} (x : Fin d → ℂ) : Polynomial ℂ :=
  ∏ j : Fin d, (Polynomial.X - Polynomial.C (x j))

/-- Unfolding formula for `Automorphic.EdgeLineNonvanishing.monicRootPoly`. -/
lemma monicRootPoly_def {d : ℕ} (x : Fin d → ℂ) :
    monicRootPoly x = ∏ j : Fin d, (Polynomial.X - Polynomial.C (x j)) := rfl

/-- For the empty tuple $d = 0$, `monicRootPoly` is the constant polynomial $1$. -/
@[scoped simp] theorem monicRootPoly_zero (x : Fin 0 → ℂ) : monicRootPoly x = 1 := by
  rw [monicRootPoly_def]
  exact Finset.prod_empty

/-- Prepending a head root $r$ multiplies `monicRootPoly` on the left by $(X - r)$. -/
theorem monicRootPoly_cons {d : ℕ} (r : ℂ) (x : Fin d → ℂ) :
    monicRootPoly (Fin.cons r x) = (Polynomial.X - Polynomial.C r) * monicRootPoly x := by
  rw [monicRootPoly_def, monicRootPoly_def, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Reindexing a tuple along an equivalence of finite index types preserves `monicRootPoly`. -/
theorem monicRootPoly_comp_equiv {d d' : ℕ} (e : Fin d' ≃ Fin d) (x : Fin d → ℂ) :
    monicRootPoly (x ∘ e) = monicRootPoly x := by
  rw [monicRootPoly_def, monicRootPoly_def]
  exact Equiv.prod_comp e fun j ↦ Polynomial.X - Polynomial.C (x j)

/-- `monicRootPoly x` is always monic. -/
theorem monic_monicRootPoly {d : ℕ} (x : Fin d → ℂ) : (monicRootPoly x).Monic := by
  rw [monicRootPoly_def]
  exact Polynomial.monic_prod_of_monic Finset.univ
    (fun j ↦ Polynomial.X - Polynomial.C (x j)) (fun j _ ↦ Polynomial.monic_X_sub_C (x j))

private lemma natDegree_monicRootPoly {d : ℕ} (x : Fin d → ℂ) :
    (monicRootPoly x).natDegree = d := by
  induction d with
  | zero =>
    rw [monicRootPoly_zero]
    exact Polynomial.natDegree_one
  | succ d ih =>
    have hcons : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    rw [hcons, monicRootPoly_cons]
    have hm1 : (Polynomial.X - Polynomial.C (x 0)).Monic := Polynomial.monic_X_sub_C (x 0)
    have hm2 : (monicRootPoly (Fin.tail x)).Monic := monic_monicRootPoly (Fin.tail x)
    rw [hm1.natDegree_mul hm2, Polynomial.natDegree_X_sub_C, ih (Fin.tail x)]
    omega

/-- `monicRootPoly x` has exact polynomial degree $d$ in `WithBot ℕ`. -/
theorem monicRootPoly_degree {d : ℕ} (x : Fin d → ℂ) :
    (monicRootPoly x).degree = (d : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_monicRootPoly x).ne_zero, natDegree_monicRootPoly]

/-- Pointwise evaluation of `monicRootPoly x` at $z \in \mathbb{C}$ equals $\prod_j (z - x_j)$. -/
theorem eval_monicRootPoly {d : ℕ} (x : Fin d → ℂ) (z : ℂ) :
    (monicRootPoly x).eval z = ∏ j : Fin d, (z - x j) := by
  rw [monicRootPoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- Every coordinate $x_i$ of $x$ is a root of `monicRootPoly x`. -/
theorem eval_monicRootPoly_self {d : ℕ} (x : Fin d → ℂ) (i : Fin d) :
    (monicRootPoly x).eval (x i) = 0 := by
  rw [eval_monicRootPoly]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (x i))

/-- Signed Vieta symmetric coefficient $c_k(x) := [X^{d-k}]\,\prod_{j=0}^{d-1} (X - x_j)$ for
$0 \le k \le d$, so that $\prod_{j=0}^{d-1} (X - x_j) = \sum_{k=0}^d c_k(x) X^{d-k}$. -/
noncomputable def vietaSymCoeff {d : ℕ} (x : Fin d → ℂ) (k : ℕ) : ℂ :=
  (monicRootPoly x).coeff (d - k)

/-- Unfolding formula for `Automorphic.EdgeLineNonvanishing.vietaSymCoeff`. -/
lemma vietaSymCoeff_def {d : ℕ} (x : Fin d → ℂ) (k : ℕ) :
    vietaSymCoeff x k = (monicRootPoly x).coeff (d - k) := rfl

/-- Leading Vieta coefficient: $c_0(x) = 1$. -/
@[scoped simp] theorem vietaSymCoeff_zero {d : ℕ} (x : Fin d → ℂ) : vietaSymCoeff x 0 = 1 := by
  have hlead : (monicRootPoly x).coeff (monicRootPoly x).natDegree = 1 :=
    (monic_monicRootPoly x).leadingCoeff
  rw [natDegree_monicRootPoly] at hlead
  rw [vietaSymCoeff_def, Nat.sub_zero]
  exact hlead

/-- `vietaSymCoeff x k` is invariant under all coordinate permutations $\sigma \in S_d$. -/
theorem vietaSymCoeff_comp_equiv {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℂ) (k : ℕ) :
    vietaSymCoeff (x ∘ σ) k = vietaSymCoeff x k := by
  rw [vietaSymCoeff_def, vietaSymCoeff_def, monicRootPoly_comp_equiv]

/-- Constant-term Vieta formula: $c_d(x) = (-1)^d \prod_{j=0}^{d-1} x_j$. -/
theorem vietaSymCoeff_top {d : ℕ} (x : Fin d → ℂ) :
    vietaSymCoeff x d = (-1 : ℂ) ^ d * ∏ j : Fin d, x j := by
  rw [vietaSymCoeff_def, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, eval_monicRootPoly]
  have hfactor : ∀ j : Fin d, (0 : ℂ) - x j = (-1 : ℂ) * x j := fun j ↦ by ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Pascal–Vieta step recurrence for `Fin.cons r x` in the interior range $1 \le k \le d$:
$c_k(r, x) = c_k(x) - r\,c_{k-1}(x)$. -/
theorem vietaSymCoeff_cons_of_le {d : ℕ} (r : ℂ) (x : Fin d → ℂ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    vietaSymCoeff (Fin.cons r x) k = vietaSymCoeff x k - r * vietaSymCoeff x (k - 1) := by
  rw [vietaSymCoeff_def, monicRootPoly_cons]
  have hsub : d + 1 - k = (d - k) + 1 := by omega
  have hprev : (d - k) + 1 = d - (k - 1) := by omega
  rw [hsub, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
  rw [hprev, ← vietaSymCoeff_def, ← vietaSymCoeff_def]

/-- Boundary Vieta step recurrence at $k = d + 1$: $c_{d+1}(r, x) = -r\,c_d(x)$. -/
theorem vietaSymCoeff_cons_succ {d : ℕ} (r : ℂ) (x : Fin d → ℂ) :
    vietaSymCoeff (Fin.cons r x) (d + 1) = -r * vietaSymCoeff x d := by
  rw [vietaSymCoeff_def, Nat.sub_self, monicRootPoly_cons, sub_mul, Polynomial.coeff_sub]
  rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul, zero_sub, ← neg_mul]
  rw [vietaSymCoeff_def, Nat.sub_self]

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ m ∈ Finset.Icc 1 n, f m = ∑ j ∈ Finset.range n, f (j + 1) := by
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, Finset.range_zero]
  | succ n ih =>
    have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert hnotmem, ih, Finset.sum_range_succ, add_comm]

/-- Coefficient expansion of `monicRootPoly x` evaluated at $z \in \mathbb{C}$:
$\prod_{j=0}^{d-1} (z - x_j) = z^d + \sum_{k=1}^d c_k(x) z^{d-k}$. -/
theorem eval_monicRootPoly_eq_sum_vietaSymCoeff {d : ℕ} (x : Fin d → ℂ) (z : ℂ) :
    (monicRootPoly x).eval z =
      z ^ d + ∑ k ∈ Finset.Icc 1 d, vietaSymCoeff x k * z ^ (d - k) := by
  have hdeg : (monicRootPoly x).natDegree < d + 1 := by
    rw [natDegree_monicRootPoly]
    omega
  rw [Polynomial.eval_eq_sum_range' hdeg, ← Finset.sum_range_reflect]
  have hsimp :
      ∑ j ∈ Finset.range (d + 1),
          (monicRootPoly x).coeff (d + 1 - 1 - j) * z ^ (d + 1 - 1 - j) =
        ∑ j ∈ Finset.range (d + 1), vietaSymCoeff x j * z ^ (d - j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : d + 1 - 1 - j = d - j := by omega
    rw [hidx, ← vietaSymCoeff_def]
  rw [hsimp, Finset.sum_range_succ', vietaSymCoeff_zero, Nat.sub_zero, one_mul, add_comm]
  rw [sum_Icc_one_eq_sum_range]

/-- Specialization of `eval_monicRootPoly_eq_sum_vietaSymCoeff` at $z = 1$:
$\prod_{j=0}^{d-1} (1 - x_j) = 1 + \sum_{k=1}^d c_k(x)$. -/
theorem eval_one_monicRootPoly_eq_sum_vietaSymCoeff {d : ℕ} (x : Fin d → ℂ) :
    (monicRootPoly x).eval 1 = 1 + ∑ k ∈ Finset.Icc 1 d, vietaSymCoeff x k := by
  rw [eval_monicRootPoly_eq_sum_vietaSymCoeff]
  simp only [one_pow, mul_one]

/-- Power sum $p_m(x) := \sum_{j=0}^{d-1} x_j^m$ of order $m \in \mathbb{N}$ of a complex tuple
$x : \mathrm{Fin}\,d \to \mathbb{C}$. -/
def tuplePowerSum {d : ℕ} (x : Fin d → ℂ) (m : ℕ) : ℂ := ∑ j : Fin d, (x j) ^ m

/-- Unfolding formula for `Automorphic.EdgeLineNonvanishing.tuplePowerSum`. -/
lemma tuplePowerSum_def {d : ℕ} (x : Fin d → ℂ) (m : ℕ) :
    tuplePowerSum x m = ∑ j : Fin d, (x j) ^ m := rfl

/-- At exponent $m = 0$, `tuplePowerSum x 0` equals the tuple length $d$. -/
@[scoped simp] theorem tuplePowerSum_zero {d : ℕ} (x : Fin d → ℂ) :
    tuplePowerSum x 0 = (d : ℂ) := by
  rw [tuplePowerSum_def]
  simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Prepending a head coordinate $r$ adds $r^m$ to `tuplePowerSum`. -/
theorem tuplePowerSum_cons {d : ℕ} (r : ℂ) (x : Fin d → ℂ) (m : ℕ) :
    tuplePowerSum (Fin.cons r x) m = r ^ m + tuplePowerSum x m := by
  rw [tuplePowerSum_def, tuplePowerSum_def, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Reindexing a tuple along an equivalence preserves `tuplePowerSum`. -/
theorem tuplePowerSum_comp_equiv {d d' : ℕ} (e : Fin d' ≃ Fin d) (x : Fin d → ℂ) (m : ℕ) :
    tuplePowerSum (x ∘ e) m = tuplePowerSum x m := by
  rw [tuplePowerSum_def, tuplePowerSum_def]
  exact Equiv.sum_comp e fun j ↦ (x j) ^ m

/-- Top-index Newton–Girard identity ($k = d$), deduced directly by summing
`(monicRootPoly x).eval (x i) = 0` over all $i \in \mathrm{Fin}\,d$. -/
theorem newton_vieta_top {d : ℕ} (x : Fin d → ℂ) :
    (d : ℂ) * vietaSymCoeff x d =
      -∑ m ∈ Finset.Icc 1 d, vietaSymCoeff x (d - m) * tuplePowerSum x m := by
  have hdeg : (monicRootPoly x).natDegree < d + 1 := by
    rw [natDegree_monicRootPoly]
    omega
  have hroot : ∀ i : Fin d,
      vietaSymCoeff x d +
        ∑ m ∈ Finset.Icc 1 d, vietaSymCoeff x (d - m) * (x i) ^ m = 0 := by
    intro i
    have hev : (monicRootPoly x).eval (x i) = 0 := eval_monicRootPoly_self x i
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range_succ'] at hev
    rw [pow_zero, mul_one, add_comm] at hev
    rw [← hev]
    congr 1
    · rw [vietaSymCoeff_def, Nat.sub_self]
    · rw [sum_Icc_one_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j + 1 ≤ d := by
        rw [Finset.mem_range] at hj
        omega
      have hsub : d - (d - (j + 1)) = j + 1 := by omega
      rw [vietaSymCoeff_def, hsub]
  have hsum :
      ∑ i : Fin d,
          (vietaSymCoeff x d +
            ∑ m ∈ Finset.Icc 1 d, vietaSymCoeff x (d - m) * (x i) ^ m) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ hroot i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum
  rw [nsmul_eq_mul, Finset.sum_comm] at hsum
  have hfact :
      ∑ y ∈ Finset.Icc 1 d, ∑ x_1 : Fin d, vietaSymCoeff x (d - y) * x x_1 ^ y =
        ∑ m ∈ Finset.Icc 1 d, vietaSymCoeff x (d - m) * tuplePowerSum x m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum, ← tuplePowerSum_def]
  rw [hfact] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

private lemma newton_vieta_cons_interior {d : ℕ} (r : ℂ) (x : Fin d → ℂ)
    (ih : ∀ {k : ℕ}, k ∈ Finset.Icc 1 d →
      (k : ℂ) * vietaSymCoeff x k =
        -∑ m ∈ Finset.Icc 1 k, vietaSymCoeff x (k - m) * tuplePowerSum x m)
    {l : ℕ} (hld : l + 1 ≤ d) :
    ((l + 1 : ℕ) : ℂ) * vietaSymCoeff (Fin.cons r x) (l + 1) =
      -∑ m ∈ Finset.Icc 1 (l + 1),
        vietaSymCoeff (Fin.cons r x) (l + 1 - m) * tuplePowerSum (Fin.cons r x) m := by
  have hl1 : 1 ≤ l + 1 := by omega
  have hih_succ :
      ((l + 1 : ℕ) : ℂ) * vietaSymCoeff x (l + 1) +
        ∑ j ∈ Finset.range (l + 1), vietaSymCoeff x (l - j) * tuplePowerSum x (j + 1) = 0 := by
    have hmem : l + 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hl1, hld⟩
    have hstep := ih hmem
    rw [sum_Icc_one_eq_sum_range] at hstep
    have hidx :
        ∑ j ∈ Finset.range (l + 1), vietaSymCoeff x (l + 1 - (j + 1)) * tuplePowerSum x (j + 1) =
          ∑ j ∈ Finset.range (l + 1), vietaSymCoeff x (l - j) * tuplePowerSum x (j + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub]
    rw [hidx] at hstep
    linear_combination hstep
  have hih_prev :
      (l : ℂ) * vietaSymCoeff x l +
        ∑ j ∈ Finset.range l, vietaSymCoeff x (l - 1 - j) * tuplePowerSum x (j + 1) = 0 := by
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · simp only [CharP.cast_eq_zero, zero_mul, Finset.range_zero, Finset.sum_empty, add_zero]
    · have hmem : l ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hlpos, by omega⟩
      have hstep := ih hmem
      rw [sum_Icc_one_eq_sum_range] at hstep
      have hidx :
          ∑ j ∈ Finset.range l, vietaSymCoeff x (l - (j + 1)) * tuplePowerSum x (j + 1) =
            ∑ j ∈ Finset.range l, vietaSymCoeff x (l - 1 - j) * tuplePowerSum x (j + 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsub : l - (j + 1) = l - 1 - j := by omega
        rw [hsub]
      rw [hidx] at hstep
      linear_combination hstep
  rw [vietaSymCoeff_cons_of_le r x hl1 hld, Nat.add_sub_cancel]
  rw [sum_Icc_one_eq_sum_range]
  have hidx_outer :
      ∑ j ∈ Finset.range (l + 1),
          vietaSymCoeff (Fin.cons r x) (l + 1 - (j + 1)) *
            tuplePowerSum (Fin.cons r x) (j + 1) =
        ∑ j ∈ Finset.range (l + 1),
          vietaSymCoeff (Fin.cons r x) (l - j) *
            tuplePowerSum (Fin.cons r x) (j + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub]
  rw [hidx_outer, Finset.sum_range_succ, Nat.sub_self, vietaSymCoeff_zero, one_mul]
  rw [tuplePowerSum_cons r x (l + 1)]
  let φ : ℕ → ℂ := fun j ↦ vietaSymCoeff x (l - j) * r ^ (j + 1)
  have hterm : ∀ j ∈ Finset.range l,
      vietaSymCoeff (Fin.cons r x) (l - j) * tuplePowerSum (Fin.cons r x) (j + 1) =
        vietaSymCoeff x (l - j) * tuplePowerSum x (j + 1) -
          r * (vietaSymCoeff x (l - 1 - j) * tuplePowerSum x (j + 1)) +
          (φ j - φ (j + 1)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hlj1 : 1 ≤ l - j := by omega
    have hljd : l - j ≤ d := by omega
    have hlj_prev : l - j - 1 = l - 1 - j := by omega
    have hlj_next : l - (j + 1) = l - 1 - j := by omega
    rw [vietaSymCoeff_cons_of_le r x hlj1 hljd, hlj_prev, tuplePowerSum_cons]
    dsimp only [φ]
    rw [hlj_next, pow_succ r (j + 1)]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, Finset.sum_range_sub' φ l]
  dsimp only [φ]
  rw [Nat.sub_zero, pow_one, Nat.sub_self, vietaSymCoeff_zero, one_mul]
  rw [Finset.sum_range_succ, Nat.sub_self, vietaSymCoeff_zero, one_mul] at hih_succ
  push_cast at hih_succ ⊢
  linear_combination hih_succ - r * hih_prev

/-- **Newton's Recurrence Identity** (`newton_vieta_recurrence`): for every tuple
$x : \mathrm{Fin}\,d \to \mathbb{C}$ and every $k \in \{1, \dots, d\}$,
$k\,c_k(x) = -\sum_{m=1}^k c_{k-m}(x)\,p_m(x)$. -/
theorem newton_vieta_recurrence {d : ℕ} (x : Fin d → ℂ) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 d) :
    (k : ℂ) * vietaSymCoeff x k =
      -∑ m ∈ Finset.Icc 1 k, vietaSymCoeff x (k - m) * tuplePowerSum x m := by
  induction d generalizing k with
  | zero =>
    rw [Finset.mem_Icc] at hk
    omega
  | succ d ih =>
    rw [Finset.mem_Icc] at hk
    rcases hk with ⟨hk1, hkd1⟩
    rcases Nat.eq_or_lt_of_le hkd1 with rfl | hklt
    · exact newton_vieta_top x
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      have hld : l + 1 ≤ d := by omega
      have hcons : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      rw [hcons]
      exact newton_vieta_cons_interior (x 0) (Fin.tail x)
        (fun hmem ↦ ih (Fin.tail x) hmem) hld

/-- First Vieta trace identity ($k = 1$): for $d \ge 1$, $c_1(x) = -\sum_{j=0}^{d-1} x_j$. -/
theorem vietaSymCoeff_one {d : ℕ} (x : Fin d → ℂ) (hd : 1 ≤ d) :
    vietaSymCoeff x 1 = -tuplePowerSum x 1 := by
  have hk : 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, hd⟩
  have hrec := newton_vieta_recurrence x hk
  simp only [Nat.cast_one, one_mul, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
    vietaSymCoeff_zero] at hrec
  exact hrec

/-- Higher Girard–Cayley–Hamilton power-sum recurrence for exponents $d + s$ ($s \in \mathbb{N}$):
$p_{d+s}(x) = -\sum_{k=1}^d c_k(x)\,p_{d-k+s}(x)$. -/
theorem tuplePowerSum_gt_deg_recurrence {d : ℕ} (x : Fin d → ℂ) (s : ℕ) :
    tuplePowerSum x (d + s) =
      -∑ k ∈ Finset.Icc 1 d, vietaSymCoeff x k * tuplePowerSum x (d - k + s) := by
  have hcoord : ∀ i : Fin d,
      (x i) ^ (d + s) +
        ∑ k ∈ Finset.Icc 1 d, vietaSymCoeff x k * (x i) ^ (d - k + s) = 0 := by
    intro i
    have hev : (monicRootPoly x).eval (x i) = 0 := eval_monicRootPoly_self x i
    rw [eval_monicRootPoly_eq_sum_vietaSymCoeff] at hev
    have hmul :
        ((x i) ^ d + ∑ k ∈ Finset.Icc 1 d, vietaSymCoeff x k * (x i) ^ (d - k)) * (x i) ^ s =
          0 := by
      rw [hev, zero_mul]
    rw [add_mul, ← pow_add, Finset.sum_mul] at hmul
    rw [← hmul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, ← pow_add]
  have hsum :
      ∑ i : Fin d,
          ((x i) ^ (d + s) +
            ∑ k ∈ Finset.Icc 1 d, vietaSymCoeff x k * (x i) ^ (d - k + s)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ hcoord i
  rw [Finset.sum_add_distrib, ← tuplePowerSum_def, Finset.sum_comm] at hsum
  have hfact :
      ∑ y ∈ Finset.Icc 1 d, ∑ x_1 : Fin d, vietaSymCoeff x y * x x_1 ^ (d - y + s) =
        ∑ k ∈ Finset.Icc 1 d, vietaSymCoeff x k * tuplePowerSum x (d - k + s) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, ← tuplePowerSum_def]
  rw [hfact] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

end NewtonPowerSums

section TuranUnitRoot

/-- Augmentation of a tuple $\beta : \mathrm{Fin}\,n \to \mathbb{C}$ by prepending the unit anchor
root $1$ at coordinate $0$, yielding a tuple in $\mathrm{Fin}\,(n + 1) \to \mathbb{C}$. -/
def augUnitTuple {n : ℕ} (β : Fin n → ℂ) : Fin (n + 1) → ℂ :=
  Fin.cons 1 β

/-- Unfolding formula for `Automorphic.EdgeLineNonvanishing.augUnitTuple`. -/
lemma augUnitTuple_def {n : ℕ} (β : Fin n → ℂ) : augUnitTuple β = Fin.cons 1 β := rfl

/-- Coordinate $0$ of `augUnitTuple β` is the unit anchor $1$. -/
@[scoped simp] theorem augUnitTuple_zero {n : ℕ} (β : Fin n → ℂ) : augUnitTuple β 0 = 1 := rfl

/-- Successor coordinates of `augUnitTuple β` recover $\beta_j$. -/
@[scoped simp] theorem augUnitTuple_succ {n : ℕ} (β : Fin n → ℂ) (j : Fin n) :
    augUnitTuple β j.succ = β j := rfl

/-- Unit-anchored power sum $1 + \sum_{j=0}^{n-1} \beta_j^m$ governing Jacquet–Shalika Lemma 1.2
and local Euler-factor logarithmic derivatives. -/
def shiftedPowerSum {n : ℕ} (β : Fin n → ℂ) (m : ℕ) : ℂ := 1 + ∑ j : Fin n, (β j) ^ m

/-- Unfolding formula for `Automorphic.EdgeLineNonvanishing.shiftedPowerSum`. -/
lemma shiftedPowerSum_def {n : ℕ} (β : Fin n → ℂ) (m : ℕ) :
    shiftedPowerSum β m = 1 + ∑ j : Fin n, (β j) ^ m := rfl

/-- At $m = 0$, `shiftedPowerSum β 0` equals $n + 1$. -/
@[scoped simp] theorem shiftedPowerSum_zero {n : ℕ} (β : Fin n → ℂ) :
    shiftedPowerSum β 0 = (n + 1 : ℂ) := by
  rw [shiftedPowerSum_def]
  simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- Every power sum of `augUnitTuple β` coincides with `shiftedPowerSum β`. -/
@[scoped simp] theorem tuplePowerSum_augUnitTuple {n : ℕ} (β : Fin n → ℂ) (m : ℕ) :
    tuplePowerSum (augUnitTuple β) m = shiftedPowerSum β m := by
  rw [augUnitTuple_def, tuplePowerSum_cons, one_pow, tuplePowerSum_def, shiftedPowerSum_def]

/-- Because $1$ is coordinate $0$ of `augUnitTuple β`, `monicRootPoly (augUnitTuple β)` vanishes
at $z = 1$. -/
theorem eval_one_monicRootPoly_augUnitTuple {n : ℕ} (β : Fin n → ℂ) :
    (monicRootPoly (augUnitTuple β)).eval 1 = 0 := by
  have h0 : (1 : ℂ) = augUnitTuple β 0 := rfl
  rw [h0]
  exact eval_monicRootPoly_self (augUnitTuple β) 0

/-- Vanishing of `monicRootPoly (augUnitTuple β)` at $z = 1$ forces
$1 + \sum_{k=1}^{n+1} c_k(1, \beta) = 0$. -/
theorem one_add_sum_vietaSymCoeff_augUnitTuple {n : ℕ} (β : Fin n → ℂ) :
    1 + ∑ k ∈ Finset.Icc 1 (n + 1), vietaSymCoeff (augUnitTuple β) k = 0 := by
  rw [← eval_one_monicRootPoly_eq_sum_vietaSymCoeff, eval_one_monicRootPoly_augUnitTuple]

/-- Exact sum of Vieta symmetric coefficients of `augUnitTuple β`:
$\sum_{k=1}^{n+1} c_k(1, \beta) = -1$. -/
theorem sum_vietaSymCoeff_augUnitTuple {n : ℕ} (β : Fin n → ℂ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), vietaSymCoeff (augUnitTuple β) k = -1 := by
  have h := one_add_sum_vietaSymCoeff_augUnitTuple β
  linear_combination h

/-- Triangle-inequality lower bound on the Vieta symmetric coefficients of `augUnitTuple β`:
$1 \le \sum_{k=1}^{n+1} \|c_k(1, \beta)\|$. -/
theorem one_le_sum_norm_vietaSymCoeff_augUnitTuple {n : ℕ} (β : Fin n → ℂ) :
    (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (n + 1), ‖vietaSymCoeff (augUnitTuple β) k‖ := by
  have hnorm : ‖∑ k ∈ Finset.Icc 1 (n + 1), vietaSymCoeff (augUnitTuple β) k‖ = 1 := by
    rw [sum_vietaSymCoeff_augUnitTuple, norm_neg, norm_one]
  rw [← hnorm]
  exact norm_sum_le (Finset.Icc 1 (n + 1)) fun k ↦ vietaSymCoeff (augUnitTuple β) k

/-- Strong-induction stability bound from Newton's recurrence: if $M \le 1$ bounds
`‖shiftedPowerSum β m‖` for all $1 \le m \le n + 1$, then $M$ also bounds
`‖vietaSymCoeff (augUnitTuple β) k‖` for all $1 \le k \le n + 1$. -/
theorem norm_vietaSymCoeff_augUnitTuple_le {n : ℕ} (β : Fin n → ℂ) (M : ℝ)
    (hM : M ≤ 1) (hpow : ∀ m ∈ Finset.Icc 1 (n + 1), ‖shiftedPowerSum β m‖ ≤ M)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (n + 1)) :
    ‖vietaSymCoeff (augUnitTuple β) k‖ ≤ M := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk_pair := Finset.mem_Icc.mp hk
    rcases hk_pair with ⟨hk1, hkn1⟩
    have hrec := newton_vieta_recurrence (augUnitTuple β) hk
    have hnorm_lhs :
        (k : ℝ) * ‖vietaSymCoeff (augUnitTuple β) k‖ =
          ‖(k : ℂ) * vietaSymCoeff (augUnitTuple β) k‖ := by
      rw [norm_mul, Complex.norm_natCast]
    have hnorm_eq :
        (k : ℝ) * ‖vietaSymCoeff (augUnitTuple β) k‖ =
          ‖∑ m ∈ Finset.Icc 1 k,
            vietaSymCoeff (augUnitTuple β) (k - m) * shiftedPowerSum β m‖ := by
      rw [hnorm_lhs, hrec, norm_neg]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [tuplePowerSum_augUnitTuple]
    have htri :
        ‖∑ m ∈ Finset.Icc 1 k,
            vietaSymCoeff (augUnitTuple β) (k - m) * shiftedPowerSum β m‖ ≤
          ∑ m ∈ Finset.Icc 1 k,
            ‖vietaSymCoeff (augUnitTuple β) (k - m)‖ * ‖shiftedPowerSum β m‖ := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [norm_mul]
    have hterm_le : ∀ m ∈ Finset.Icc 1 k,
        ‖vietaSymCoeff (augUnitTuple β) (k - m)‖ * ‖shiftedPowerSum β m‖ ≤ M := by
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmk⟩
      have hm_win : m ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨hm1, by omega⟩
      have hpm : ‖shiftedPowerSum β m‖ ≤ M := hpow m hm_win
      have hcoeff_one : ‖vietaSymCoeff (augUnitTuple β) (k - m)‖ ≤ 1 := by
        rcases Nat.eq_or_lt_of_le hmk with rfl | hmlt
        · rw [Nat.sub_self, vietaSymCoeff_zero, norm_one]
        · have hsub_lt : k - m < k := by omega
          have hsub_mem : k - m ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact (ih (k - m) hsub_lt hsub_mem).trans hM
      calc
        ‖vietaSymCoeff (augUnitTuple β) (k - m)‖ * ‖shiftedPowerSum β m‖ ≤ 1 * M :=
          mul_le_mul hcoeff_one hpm (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    have hsum_le :
        (k : ℝ) * ‖vietaSymCoeff (augUnitTuple β) k‖ ≤ (k : ℝ) * M := by
      calc
        (k : ℝ) * ‖vietaSymCoeff (augUnitTuple β) k‖ ≤
            ∑ m ∈ Finset.Icc 1 k,
              ‖vietaSymCoeff (augUnitTuple β) (k - m)‖ * ‖shiftedPowerSum β m‖ := by
          rw [hnorm_eq]
          exact htri
        _ ≤ ∑ _m ∈ Finset.Icc 1 k, M := Finset.sum_le_sum hterm_le
        _ = (k : ℝ) * M := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : k + 1 - 1 = k := by omega
          rw [hcard]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    exact le_of_mul_le_mul_left hsum_le hk_pos

/-- **Turán's Unit-Root Power-Sum Lower Bound** (Turán 1953, Jacquet–Shalika 1976, Lemma 1.2):
for every $n \in \mathbb{N}$ and every unrestricted tuple $\beta : \mathrm{Fin}\,n \to \mathbb{C}$,
there exists $m \in \{1, \dots, n + 1\}$ such that
$\frac{1}{n + 1} \le \|1 + \sum_{j=0}^{n-1} \beta_j^m\|$. -/
theorem turan_unit_powerSum_lower {n : ℕ} (β : Fin n → ℂ) :
    ∃ m ∈ Finset.Icc 1 (n + 1), (1 / (n + 1 : ℝ)) ≤ ‖shiftedPowerSum β m‖ := by
  have hs : (Finset.Icc 1 (n + 1)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨m₀, hm₀, hmax⟩ :=
    Finset.exists_max_image (Finset.Icc 1 (n + 1)) (fun m ↦ ‖shiftedPowerSum β m‖) hs
  refine ⟨m₀, hm₀, ?_⟩
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  by_cases hM : ‖shiftedPowerSum β m₀‖ ≤ 1
  · have hcoeff : ∀ k ∈ Finset.Icc 1 (n + 1),
        ‖vietaSymCoeff (augUnitTuple β) k‖ ≤ ‖shiftedPowerSum β m₀‖ :=
      fun k hk ↦ norm_vietaSymCoeff_augUnitTuple_le β ‖shiftedPowerSum β m₀‖ hM hmax hk
    have hsum_le :
        (1 : ℝ) ≤ (n + 1 : ℝ) * ‖shiftedPowerSum β m₀‖ := by
      calc
        (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (n + 1), ‖vietaSymCoeff (augUnitTuple β) k‖ :=
          one_le_sum_norm_vietaSymCoeff_augUnitTuple β
        _ ≤ ∑ _k ∈ Finset.Icc 1 (n + 1), ‖shiftedPowerSum β m₀‖ :=
          Finset.sum_le_sum hcoeff
        _ = (n + 1 : ℝ) * ‖shiftedPowerSum β m₀‖ := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : n + 1 + 1 - 1 = n + 1 := by omega
          rw [hcard]
          push_cast
          ring
    rwa [div_le_iff₀ hn_pos, mul_comm]
  · have hM_gt : 1 < ‖shiftedPowerSum β m₀‖ := lt_of_not_ge hM
    have hone_div : (1 / (n + 1 : ℝ)) ≤ 1 := by
      rw [div_le_one hn_pos]
      linarith
    exact hone_div.trans hM_gt.le

/-- Explicit sum form of Turán's uniform lower bound: for every $n \in \mathbb{N}$ and every
$\beta : \mathrm{Fin}\,n \to \mathbb{C}$, some $m \in \{1, \dots, n + 1\}$ satisfies
$\frac{1}{n + 1} \le \|1 + \sum_{j=0}^{n-1} \beta_j^m\|$. -/
theorem exists_le_norm_shiftedPowerSum {n : ℕ} (β : Fin n → ℂ) :
    ∃ m ∈ Finset.Icc 1 (n + 1),
      (1 / (n + 1 : ℝ)) ≤ ‖1 + ∑ j : Fin n, (β j) ^ m‖ := by
  obtain ⟨m, hm, hbound⟩ := turan_unit_powerSum_lower β
  rw [shiftedPowerSum_def] at hbound
  exact ⟨m, hm, hbound⟩

/-- Squared-modulus form of Turán's uniform lower bound: for every $n \in \mathbb{N}$ and every
$\beta : \mathrm{Fin}\,n \to \mathbb{C}$, some $m \in \{1, \dots, n + 1\}$ satisfies
$\frac{1}{(n + 1)^2} \le \|1 + \sum_{j=0}^{n-1} \beta_j^m\|^2$. -/
theorem exists_le_sq_norm_shiftedPowerSum {n : ℕ} (β : Fin n → ℂ) :
    ∃ m ∈ Finset.Icc 1 (n + 1),
      (1 / ((n + 1 : ℝ) ^ 2)) ≤ ‖1 + ∑ j : Fin n, (β j) ^ m‖ ^ 2 := by
  obtain ⟨m, hm, hbound⟩ := exists_le_norm_shiftedPowerSum β
  refine ⟨m, hm, ?_⟩
  have hpos : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
  have hsq : (1 / (n + 1 : ℝ)) ^ 2 ≤ ‖1 + ∑ j : Fin n, (β j) ^ m‖ ^ 2 :=
    pow_le_pow_left₀ hpos hbound 2
  rw [one_div_pow] at hsq
  exact hsq

/-- Scaling-invariant anchored Turán lower bound: for any nonzero anchor $z_0 \in \mathbb{C}^\times$
and any tuple $\gamma : \mathrm{Fin}\,n \to \mathbb{C}$, there exists $m \in \{1, \dots, n + 1\}$
such that $\frac{\|z_0\|^m}{n + 1} \le \|z_0^m + \sum_{j=0}^{n-1} \gamma_j^m\|$. -/
theorem exists_le_norm_anchored_powerSum {n : ℕ} (z₀ : ℂ) (hz₀ : z₀ ≠ 0)
    (γ : Fin n → ℂ) :
    ∃ m ∈ Finset.Icc 1 (n + 1),
      ‖z₀‖ ^ m / (n + 1 : ℝ) ≤ ‖z₀ ^ m + ∑ j : Fin n, (γ j) ^ m‖ := by
  obtain ⟨m, hm, hbound⟩ := exists_le_norm_shiftedPowerSum (fun j ↦ γ j / z₀)
  refine ⟨m, hm, ?_⟩
  have hfactor :
      z₀ ^ m + ∑ j : Fin n, (γ j) ^ m =
        z₀ ^ m * (1 + ∑ j : Fin n, (γ j / z₀) ^ m) := by
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hz₀)]
  rw [hfactor, norm_mul, norm_pow]
  have hz_nonneg : 0 ≤ ‖z₀‖ ^ m := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbound hz_nonneg
  have hlhs : ‖z₀‖ ^ m * (1 / (n + 1 : ℝ)) = ‖z₀‖ ^ m / (n + 1 : ℝ) := by ring
  rwa [hlhs] at hmul

end TuranUnitRoot

section PrimeWindowDivergence

/-- Finite-window local prime-power sum at boundary abscissa $\sigma = \frac{1}{n + 1}$ and real
ordinate $t \in \mathbb{R}$ away from a finite ramified set $S \subset \mathbb{N}$:
for $p \notin S$,
$\sum_{m=1}^{n+1} \frac{\|1 + \sum_{j=0}^{n-1} (\alpha_{p, j} p^{-i t})^m\|^2}{m\,p^{m/(n+1)}}$. -/
noncomputable def turanPrimeWindow {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (t : ℝ) (p : ℕ) : ℝ :=
  if p ∈ S then 0
  else
    ∑ m ∈ Finset.Icc 1 (n + 1),
      ‖1 + ∑ j : Fin n, (α p j * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ m‖ ^ 2 /
        ((m : ℝ) * (p : ℝ) ^ ((m : ℝ) / (n + 1 : ℝ)))

/-- Unfolding formula for `Automorphic.EdgeLineNonvanishing.turanPrimeWindow`. -/
lemma turanPrimeWindow_def {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (t : ℝ) (p : ℕ) :
    turanPrimeWindow S α t p =
      if p ∈ S then 0
      else
        ∑ m ∈ Finset.Icc 1 (n + 1),
          ‖1 + ∑ j : Fin n, (α p j * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ m‖ ^ 2 /
            ((m : ℝ) * (p : ℝ) ^ ((m : ℝ) / (n + 1 : ℝ))) :=
  rfl

/-- At every ramified index $p \in S$, `turanPrimeWindow S α t p = 0`. -/
theorem turanPrimeWindow_of_mem {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (t : ℝ) {p : ℕ} (hp : p ∈ S) :
    turanPrimeWindow S α t p = 0 := by
  simp only [turanPrimeWindow_def, hp, ↓reduceIte]

/-- At every unramified index $p \notin S$, `turanPrimeWindow S α t p` unfolds to the finite sum
over $m \in \{1, \dots, n + 1\}$. -/
theorem turanPrimeWindow_of_not_mem {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (t : ℝ) {p : ℕ} (hp : p ∉ S) :
    turanPrimeWindow S α t p =
      ∑ m ∈ Finset.Icc 1 (n + 1),
        ‖1 + ∑ j : Fin n, (α p j * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ m‖ ^ 2 /
          ((m : ℝ) * (p : ℝ) ^ ((m : ℝ) / (n + 1 : ℝ))) := by
  simp only [turanPrimeWindow_def, hp, ↓reduceIte]

/-- `turanPrimeWindow S α t p` is nonnegative for every $p \in \mathbb{N}$. -/
theorem turanPrimeWindow_nonneg {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (t : ℝ) (p : ℕ) :
    0 ≤ turanPrimeWindow S α t p := by
  rw [turanPrimeWindow_def]
  split_ifs with hp
  · exact le_rfl
  · refine Finset.sum_nonneg fun m _ ↦ ?_
    exact div_nonneg (sq_nonneg _) (by positivity)

/-- Pointwise harmonic minorant on unramified positive integers $p \ge 1$, $p \notin S$:
$\frac{1}{(n + 1)^3} \cdot \frac{1}{p} \le \mathrm{turanPrimeWindow}(S, \alpha, t, p)$. -/
theorem one_div_cube_mul_one_div_le_turanPrimeWindow {n : ℕ} (S : Finset ℕ)
    (α : ℕ → Fin n → ℂ) (t : ℝ) {p : ℕ} (hp1 : 1 ≤ p) (hpS : p ∉ S) :
    (1 / ((n + 1 : ℝ) ^ 3)) * (1 / (p : ℝ)) ≤ turanPrimeWindow S α t p := by
  rw [turanPrimeWindow_of_not_mem S α t hpS]
  let β : Fin n → ℂ := fun j ↦ α p j * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))
  obtain ⟨m, hm, hsq⟩ := exists_le_sq_norm_shiftedPowerSum β
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn1⟩
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_le : (m : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hmn1
  have hexp_le : (m : ℝ) / (n + 1 : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hm_le
  have hrpow_pos : (0 : ℝ) < (p : ℝ) ^ ((m : ℝ) / (n + 1 : ℝ)) :=
    Real.rpow_pos_of_pos hp_pos _
  have hrpow_le : (p : ℝ) ^ ((m : ℝ) / (n + 1 : ℝ)) ≤ (p : ℝ) := by
    calc
      (p : ℝ) ^ ((m : ℝ) / (n + 1 : ℝ)) ≤ (p : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp_one hexp_le
      _ = (p : ℝ) := Real.rpow_one (p : ℝ)
  have hden_pos : (0 : ℝ) < (m : ℝ) * (p : ℝ) ^ ((m : ℝ) / (n + 1 : ℝ)) :=
    mul_pos hm_pos hrpow_pos
  have hden_le :
      (m : ℝ) * (p : ℝ) ^ ((m : ℝ) / (n + 1 : ℝ)) ≤ (n + 1 : ℝ) * (p : ℝ) :=
    mul_le_mul hm_le hrpow_le hrpow_pos.le (by positivity)
  let w : ℕ → ℝ := fun k ↦
    ‖1 + ∑ j : Fin n, (β j) ^ k‖ ^ 2 / ((k : ℝ) * (p : ℝ) ^ ((k : ℝ) / (n + 1 : ℝ)))
  have hsingle : w m ≤ ∑ k ∈ Finset.Icc 1 (n + 1), w k :=
    Finset.single_le_sum (fun k _ ↦ div_nonneg (sq_nonneg _) (by positivity)) hm
  have hdiv_one :
      (1 / ((n + 1 : ℝ) ^ 2)) / ((n + 1 : ℝ) * (p : ℝ)) ≤
        (1 / ((n + 1 : ℝ) ^ 2)) / ((m : ℝ) * (p : ℝ) ^ ((m : ℝ) / (n + 1 : ℝ))) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hdiv_two :
      (1 / ((n + 1 : ℝ) ^ 2)) / ((m : ℝ) * (p : ℝ) ^ ((m : ℝ) / (n + 1 : ℝ))) ≤
        ‖1 + ∑ j : Fin n, (β j) ^ m‖ ^ 2 /
          ((m : ℝ) * (p : ℝ) ^ ((m : ℝ) / (n + 1 : ℝ))) :=
    div_le_div_of_nonneg_right hsq hden_pos.le
  have halg :
      (1 / ((n + 1 : ℝ) ^ 3)) * (1 / (p : ℝ)) =
        (1 / ((n + 1 : ℝ) ^ 2)) / ((n + 1 : ℝ) * (p : ℝ)) := by
    field_simp
  rw [halg]
  exact (hdiv_one.trans hdiv_two).trans hsingle

/-- Specialization of `one_div_cube_mul_one_div_le_turanPrimeWindow` to primes
$p \in \mathrm{Nat.Primes}$ outside $S$. -/
theorem one_div_cube_mul_one_div_prime_le_turanPrimeWindow {n : ℕ} (S : Finset ℕ)
    (α : ℕ → Fin n → ℂ) (t : ℝ) (p : Nat.Primes) (hpS : p.1 ∉ S) :
    (1 / ((n + 1 : ℝ) ^ 3)) * (1 / (p.1 : ℝ)) ≤ turanPrimeWindow S α t p.1 :=
  one_div_cube_mul_one_div_le_turanPrimeWindow S α t p.prop.one_lt.le hpS

/-- Removing any finite set $S$ of natural numbers preserves the divergence of the prime
reciprocal series $\sum_{p \notin S} \frac{1}{p}$. -/
theorem not_summable_one_div_primes_sdiff (S : Finset ℕ) :
    ¬Summable (fun p : Nat.Primes ↦ if p.1 ∈ S then (0 : ℝ) else 1 / (p.1 : ℝ)) := by
  intro hsum
  let g₂ : Nat.Primes → ℝ := fun p ↦ if p.1 ∈ S then 1 / (p.1 : ℝ) else 0
  have hg₂_nonneg : 0 ≤ g₂ := by
    intro p
    dsimp only [g₂]
    split_ifs
    · positivity
    · exact le_rfl
  have hg₂_bdd : ∀ u : Finset Nat.Primes,
      ∑ p ∈ u, g₂ p ≤ ∑ k ∈ S, (1 / (k : ℝ)) := by
    intro u
    let emb : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have hfilter :
        ∑ p ∈ u, g₂ p = ∑ p ∈ u.filter (fun p ↦ p.1 ∈ S), (1 / (p.1 : ℝ)) := by
      rw [Finset.sum_filter]
    rw [hfilter]
    have hmap :
        ∑ p ∈ u.filter (fun p ↦ p.1 ∈ S), (1 / (p.1 : ℝ)) =
          ∑ k ∈ (u.filter (fun p ↦ p.1 ∈ S)).map emb, (1 / (k : ℝ)) := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ by positivity)
    intro k hk
    rcases Finset.mem_map.mp hk with ⟨p, hp, rfl⟩
    exact (Finset.mem_filter.mp hp).2
  have hg₂_sum : Summable g₂ := summable_of_sum_le hg₂_nonneg hg₂_bdd
  have hfull : Summable (fun p : Nat.Primes ↦ (1 / (p.1 : ℝ))) := by
    have hadd := hsum.add hg₂_sum
    refine hadd.congr fun p ↦ ?_
    dsimp only [g₂]
    split_ifs
    · ring
    · ring
  exact Nat.Primes.not_summable_one_div hfull

/-- **Prime-Window Divergence at $\sigma = \frac{1}{n + 1}$**
(Jacquet–Shalika 1976, Proposition 2.3): for every rank $n \in \mathbb{N}$, finite ramified set
$S \subset \mathbb{N}$, real ordinate $t \in \mathbb{R}$, and arbitrary Satake parameter family
$\alpha : \mathbb{N} \to \mathrm{Fin}\,n \to \mathbb{C}$, the series
$\sum_{p\text{ prime}} \mathrm{turanPrimeWindow}(S, \alpha, t, p)$ is not summable. -/
theorem not_summable_turan_prime_window {n : ℕ} (S : Finset ℕ)
    (α : ℕ → Fin n → ℂ) (t : ℝ) :
    ¬Summable (fun p : Nat.Primes ↦ turanPrimeWindow S α t p.1) := by
  intro hsum
  let g : Nat.Primes → ℝ := fun p ↦
    if p.1 ∈ S then 0 else (1 / ((n + 1 : ℝ) ^ 3)) * (1 / (p.1 : ℝ))
  have hg_nonneg : ∀ p : Nat.Primes, 0 ≤ g p := by
    intro p
    dsimp only [g]
    split_ifs
    · exact le_rfl
    · positivity
  have hg_le : ∀ p : Nat.Primes, g p ≤ turanPrimeWindow S α t p.1 := by
    intro p
    dsimp only [g]
    split_ifs with hpS
    · rw [turanPrimeWindow_of_mem S α t hpS]
    · exact one_div_cube_mul_one_div_prime_le_turanPrimeWindow S α t p hpS
  have hg_sum : Summable g := hsum.of_nonneg_of_le hg_nonneg hg_le
  have hscaled := hg_sum.mul_left ((n + 1 : ℝ) ^ 3)
  have hc_ne : ((n + 1 : ℝ) ^ 3) ≠ 0 := by positivity
  have hsdiff :
      Summable (fun p : Nat.Primes ↦ if p.1 ∈ S then (0 : ℝ) else 1 / (p.1 : ℝ)) := by
    refine hscaled.congr fun p ↦ ?_
    dsimp only [g]
    split_ifs
    · ring
    · field_simp
  exact not_summable_one_div_primes_sdiff S hsdiff

/-- Unbounded finite-prime partial sums of `turanPrimeWindow`: for every real threshold
$B \in \mathbb{R}$, some finite set of primes $F \subset \mathrm{Nat.Primes}$ satisfies
$B \le \sum_{p \in F} \mathrm{turanPrimeWindow}(S, \alpha, t, p)$. -/
theorem exists_finset_primes_le_sum_turanPrimeWindow {n : ℕ} (S : Finset ℕ)
    (α : ℕ → Fin n → ℂ) (t : ℝ) (B : ℝ) :
    ∃ F : Finset Nat.Primes, B ≤ ∑ p ∈ F, turanPrimeWindow S α t p.1 := by
  by_contra hno
  have hle : ∀ F : Finset Nat.Primes,
      ∑ p ∈ F, turanPrimeWindow S α t p.1 ≤ max B 0 := by
    intro F
    have hlt : ∑ p ∈ F, turanPrimeWindow S α t p.1 < B := by
      by_contra hge
      exact hno ⟨F, le_of_not_gt hge⟩
    exact hlt.le.trans (le_max_left B 0)
  have hnonneg : 0 ≤ (fun p : Nat.Primes ↦ turanPrimeWindow S α t p.1) :=
    fun p ↦ turanPrimeWindow_nonneg S α t p.1
  exact not_summable_turan_prime_window S α t (summable_of_sum_le hnonneg hle)

end PrimeWindowDivergence

section WitnessesAndSharpness

/-- Explicit rank-$2$ unitary imaginary pair $\beta = (i, -i) : \mathrm{Fin}\,2 \to \mathbb{C}$. -/
def unitaryImagPair : Fin 2 → ℂ := ![Complex.I, -Complex.I]

/-- Unfolding formula for `Automorphic.EdgeLineNonvanishing.unitaryImagPair`. -/
lemma unitaryImagPair_def : unitaryImagPair = ![Complex.I, -Complex.I] := rfl

/-- Both coordinates of `unitaryImagPair` lie on the complex unit circle. -/
theorem norm_unitaryImagPair (j : Fin 2) : ‖unitaryImagPair j‖ = 1 := by
  revert j
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [unitaryImagPair_def, Matrix.cons_val_zero, Complex.norm_I]
  · simp only [unitaryImagPair_def, Matrix.cons_val_one, Matrix.cons_val_zero, norm_neg,
      Complex.norm_I]

/-- Exact evaluation `shiftedPowerSum unitaryImagPair 1 = 1`. -/
theorem shiftedPowerSum_unitaryImagPair_one :
    shiftedPowerSum unitaryImagPair 1 = 1 := by
  rw [shiftedPowerSum_def, Fin.sum_univ_two, unitaryImagPair_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_one]
  ring

/-- Exact evaluation `shiftedPowerSum unitaryImagPair 2 = -1`. -/
theorem shiftedPowerSum_unitaryImagPair_two :
    shiftedPowerSum unitaryImagPair 2 = -1 := by
  rw [shiftedPowerSum_def, Fin.sum_univ_two, unitaryImagPair_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, even_two, Even.neg_pow, Complex.I_sq]
  ring

/-- Exact evaluation `shiftedPowerSum unitaryImagPair 3 = 1`. -/
theorem shiftedPowerSum_unitaryImagPair_three :
    shiftedPowerSum unitaryImagPair 3 = 1 := by
  rw [shiftedPowerSum_def, Fin.sum_univ_two, unitaryImagPair_def]
  have hi3 : Complex.I ^ 3 = -Complex.I := by
    calc
      Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq, neg_one_mul]
  have hni3 : (-Complex.I) ^ 3 = Complex.I := by
    calc
      (-Complex.I) ^ 3 = -(Complex.I ^ 3) := by ring
      _ = Complex.I := by rw [hi3, neg_neg]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hi3, hni3]
  ring

/-- Every exponent $m \in \{1, 2, 3\}$ on `unitaryImagPair` achieves modulus $1 \ge \frac{1}{3}$. -/
theorem norm_shiftedPowerSum_unitaryImagPair_ge {m : ℕ} (hm : m ∈ Finset.Icc 1 3) :
    (1 / 3 : ℝ) ≤ ‖shiftedPowerSum unitaryImagPair m‖ := by
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm3⟩
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · rw [shiftedPowerSum_unitaryImagPair_one, norm_one]
    norm_num
  · rw [shiftedPowerSum_unitaryImagPair_two, norm_neg, norm_one]
    norm_num
  · rw [shiftedPowerSum_unitaryImagPair_three, norm_one]
    norm_num

/-- Explicit rank-$3$ asymmetric non-unitary tuple
$\beta = (2, -1 + i, -1 - i) : \mathrm{Fin}\,3 \to \mathbb{C}$, witnessing that
`turan_unit_powerSum_lower` holds without any unitarity or Ramanujan norm assumption. -/
def asymmNonUnitaryTriple : Fin 3 → ℂ := ![(2 : ℂ), -1 + Complex.I, -1 - Complex.I]

/-- Unfolding formula for `Automorphic.EdgeLineNonvanishing.asymmNonUnitaryTriple`. -/
lemma asymmNonUnitaryTriple_def :
    asymmNonUnitaryTriple = ![(2 : ℂ), -1 + Complex.I, -1 - Complex.I] := rfl

/-- Coordinate $0$ of `asymmNonUnitaryTriple` has modulus $2 \ne 1$ (non-unitary). -/
theorem norm_asymmNonUnitaryTriple_zero : ‖asymmNonUnitaryTriple 0‖ = 2 := by
  rw [asymmNonUnitaryTriple_def]
  simp only [Matrix.cons_val_zero, Complex.norm_ofNat]

private lemma asymmTriple_eval (m : ℕ) :
    shiftedPowerSum asymmNonUnitaryTriple m =
      1 + ((2 : ℂ) ^ m + (-1 + Complex.I) ^ m + (-1 - Complex.I) ^ m) := by
  rw [shiftedPowerSum_def, Fin.sum_univ_three, asymmNonUnitaryTriple_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

private lemma sq_neg_one_add_I : (-1 + Complex.I) ^ 2 = -2 * Complex.I := by
  calc
    (-1 + Complex.I) ^ 2 = 1 - 2 * Complex.I + Complex.I ^ 2 := by ring
    _ = -2 * Complex.I := by
      rw [Complex.I_sq]
      ring

private lemma sq_neg_one_sub_I : (-1 - Complex.I) ^ 2 = 2 * Complex.I := by
  calc
    (-1 - Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
    _ = 2 * Complex.I := by
      rw [Complex.I_sq]
      ring

/-- Exact evaluation `shiftedPowerSum asymmNonUnitaryTriple 1 = 1`. -/
theorem shiftedPowerSum_asymmNonUnitaryTriple_one :
    shiftedPowerSum asymmNonUnitaryTriple 1 = 1 := by
  rw [asymmTriple_eval]
  ring

/-- Exact evaluation `shiftedPowerSum asymmNonUnitaryTriple 2 = 5`. -/
theorem shiftedPowerSum_asymmNonUnitaryTriple_two :
    shiftedPowerSum asymmNonUnitaryTriple 2 = 5 := by
  rw [asymmTriple_eval, sq_neg_one_add_I, sq_neg_one_sub_I]
  ring

/-- Exact evaluation `shiftedPowerSum asymmNonUnitaryTriple 3 = 13`. -/
theorem shiftedPowerSum_asymmNonUnitaryTriple_three :
    shiftedPowerSum asymmNonUnitaryTriple 3 = 13 := by
  rw [asymmTriple_eval]
  have hc1 : (-1 + Complex.I) ^ 3 = 2 + 2 * Complex.I := by
    calc
      (-1 + Complex.I) ^ 3 = (-1 + Complex.I) ^ 2 * (-1 + Complex.I) := by ring
      _ = 2 * Complex.I - 2 * Complex.I ^ 2 := by
        rw [sq_neg_one_add_I]
        ring
      _ = 2 + 2 * Complex.I := by
        rw [Complex.I_sq]
        ring
  have hc2 : (-1 - Complex.I) ^ 3 = 2 - 2 * Complex.I := by
    calc
      (-1 - Complex.I) ^ 3 = (-1 - Complex.I) ^ 2 * (-1 - Complex.I) := by ring
      _ = -2 * Complex.I - 2 * Complex.I ^ 2 := by
        rw [sq_neg_one_sub_I]
        ring
      _ = 2 - 2 * Complex.I := by
        rw [Complex.I_sq]
        ring
  rw [hc1, hc2]
  ring

/-- Exact evaluation `shiftedPowerSum asymmNonUnitaryTriple 4 = 9`. -/
theorem shiftedPowerSum_asymmNonUnitaryTriple_four :
    shiftedPowerSum asymmNonUnitaryTriple 4 = 9 := by
  rw [asymmTriple_eval]
  have hc1 : (-1 + Complex.I) ^ 4 = -4 := by
    calc
      (-1 + Complex.I) ^ 4 = ((-1 + Complex.I) ^ 2) ^ 2 := by ring
      _ = 4 * Complex.I ^ 2 := by
        rw [sq_neg_one_add_I]
        ring
      _ = -4 := by
        rw [Complex.I_sq]
        ring
  have hc2 : (-1 - Complex.I) ^ 4 = -4 := by
    calc
      (-1 - Complex.I) ^ 4 = ((-1 - Complex.I) ^ 2) ^ 2 := by ring
      _ = 4 * Complex.I ^ 2 := by
        rw [sq_neg_one_sub_I]
        ring
      _ = -4 := by
        rw [Complex.I_sq]
        ring
  rw [hc1, hc2]
  ring

/-- Explicit Vieta symmetric coefficients $(c_1, c_2, c_3, c_4) = (-1, -2, -2, 4)$ of
`augUnitTuple asymmNonUnitaryTriple`, computed directly via `newton_vieta_recurrence` from
$(p_1, p_2, p_3, p_4) = (1, 5, 13, 9)$. -/
theorem vietaSymCoeff_augUnitTuple_asymmNonUnitaryTriple :
    vietaSymCoeff (augUnitTuple asymmNonUnitaryTriple) 1 = -1 ∧
      vietaSymCoeff (augUnitTuple asymmNonUnitaryTriple) 2 = -2 ∧
      vietaSymCoeff (augUnitTuple asymmNonUnitaryTriple) 3 = -2 ∧
      vietaSymCoeff (augUnitTuple asymmNonUnitaryTriple) 4 = 4 := by
  let y := augUnitTuple asymmNonUnitaryTriple
  have hc1 : vietaSymCoeff y 1 = -1 := by
    rw [vietaSymCoeff_one y (by omega), tuplePowerSum_augUnitTuple,
      shiftedPowerSum_asymmNonUnitaryTriple_one]
  have hc2 : vietaSymCoeff y 2 = -2 := by
    have h2 : (2 : ℕ) ∈ Finset.Icc 1 4 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hrec := newton_vieta_recurrence y h2
    have hsum :
        ∑ m ∈ Finset.Icc 1 2, vietaSymCoeff y (2 - m) * tuplePowerSum y m =
          vietaSymCoeff y 1 * shiftedPowerSum asymmNonUnitaryTriple 1 +
            vietaSymCoeff y 0 * shiftedPowerSum asymmNonUnitaryTriple 2 := by
      rw [sum_Icc_one_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
      dsimp only [y]
      simp only [Nat.reduceSub, tuplePowerSum_augUnitTuple, zero_add, Nat.reduceAdd]
    rw [hsum, hc1, vietaSymCoeff_zero, shiftedPowerSum_asymmNonUnitaryTriple_one,
      shiftedPowerSum_asymmNonUnitaryTriple_two] at hrec
    push_cast at hrec
    linear_combination (1 / 2 : ℂ) * hrec
  have hc3 : vietaSymCoeff y 3 = -2 := by
    have h3 : (3 : ℕ) ∈ Finset.Icc 1 4 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hrec := newton_vieta_recurrence y h3
    have hsum :
        ∑ m ∈ Finset.Icc 1 3, vietaSymCoeff y (3 - m) * tuplePowerSum y m =
          vietaSymCoeff y 2 * shiftedPowerSum asymmNonUnitaryTriple 1 +
            vietaSymCoeff y 1 * shiftedPowerSum asymmNonUnitaryTriple 2 +
            vietaSymCoeff y 0 * shiftedPowerSum asymmNonUnitaryTriple 3 := by
      rw [sum_Icc_one_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      dsimp only [y]
      simp only [Nat.reduceSub, tuplePowerSum_augUnitTuple, zero_add, Nat.reduceAdd]
    rw [hsum, hc2, hc1, vietaSymCoeff_zero, shiftedPowerSum_asymmNonUnitaryTriple_one,
      shiftedPowerSum_asymmNonUnitaryTriple_two,
      shiftedPowerSum_asymmNonUnitaryTriple_three] at hrec
    push_cast at hrec
    linear_combination (1 / 3 : ℂ) * hrec
  have hc4 : vietaSymCoeff y 4 = 4 := by
    have hsum := sum_vietaSymCoeff_augUnitTuple asymmNonUnitaryTriple
    have hexp :
        ∑ k ∈ Finset.Icc 1 4, vietaSymCoeff y k =
          vietaSymCoeff y 1 + vietaSymCoeff y 2 + vietaSymCoeff y 3 + vietaSymCoeff y 4 := by
      rw [sum_Icc_one_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [y] at hexp hc1 hc2 hc3 ⊢
    rw [hexp, hc1, hc2, hc3] at hsum
    linear_combination hsum
  exact ⟨hc1, hc2, hc3, hc4⟩

/-- Every exponent $m \in \{1, 2, 3, 4\}$ on `asymmNonUnitaryTriple` satisfies Turán's bound
$\frac{1}{4} \le \|1 + \sum_{j=0}^2 \beta_j^m\|$. -/
theorem norm_shiftedPowerSum_asymmNonUnitaryTriple_ge {m : ℕ} (hm : m ∈ Finset.Icc 1 4) :
    (1 / 4 : ℝ) ≤ ‖shiftedPowerSum asymmNonUnitaryTriple m‖ := by
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm4⟩
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [shiftedPowerSum_asymmNonUnitaryTriple_one, norm_one]
    norm_num
  · rw [shiftedPowerSum_asymmNonUnitaryTriple_two]
    norm_num
  · rw [shiftedPowerSum_asymmNonUnitaryTriple_three]
    norm_num
  · rw [shiftedPowerSum_asymmNonUnitaryTriple_four]
    norm_num

/-- Tuple of the $n$ nontrivial $(n + 1)$-th roots of unity
$\beta_j = \exp\!\left(2\pi i\,\frac{j + 1}{n + 1}\right)$ ($0 \le j < n$). -/
noncomputable def nontrivialRootsTuple (n : ℕ) : Fin n → ℂ :=
  fun j ↦ Complex.exp (2 * Real.pi * Complex.I * ((j.1 + 1 : ℂ) / (n + 1 : ℂ)))

/-- Unfolding formula for `Automorphic.EdgeLineNonvanishing.nontrivialRootsTuple`. -/
lemma nontrivialRootsTuple_def (n : ℕ) (j : Fin n) :
    nontrivialRootsTuple n j =
      Complex.exp (2 * Real.pi * Complex.I * ((j.1 + 1 : ℂ) / (n + 1 : ℂ))) := rfl

/-- Every coordinate of `nontrivialRootsTuple n` has unit modulus. -/
theorem norm_nontrivialRootsTuple (n : ℕ) (j : Fin n) : ‖nontrivialRootsTuple n j‖ = 1 := by
  rw [nontrivialRootsTuple_def]
  have hexp : (2 * Real.pi * Complex.I * ((j.1 + 1 : ℂ) / (n + 1 : ℂ))) =
      (((2 * Real.pi * ((j.1 + 1 : ℝ) / (n + 1 : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma exp_root_unity_pow (n k m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (n + 1 : ℂ))) ^ m =
      Complex.exp (2 * Real.pi * Complex.I * ((k * m : ℕ) : ℂ) / (n + 1 : ℂ)) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Every coordinate of `nontrivialRootsTuple n` is distinct from $1$. -/
theorem nontrivialRootsTuple_ne_one (n : ℕ) (j : Fin n) :
    nontrivialRootsTuple n j ≠ 1 := by
  rw [nontrivialRootsTuple_def]
  have harg :
      2 * Real.pi * Complex.I * ((j.1 + 1 : ℂ) / (n + 1 : ℂ)) =
        2 * Real.pi * Complex.I * ((j.1 + 1 : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  rw [harg, ne_eq, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (Nat.succ_ne_zero n)]
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j.1) (Nat.succ_lt_succ j.isLt)

/-- Every coordinate of `nontrivialRootsTuple n` satisfies $\beta_j^{n+1} = 1$. -/
theorem nontrivialRootsTuple_pow_succ_eq_one (n : ℕ) (j : Fin n) :
    (nontrivialRootsTuple n j) ^ (n + 1) = 1 := by
  rw [nontrivialRootsTuple_def]
  have hcast : ((j.1 + 1 : ℂ) / (n + 1 : ℂ)) = (((j.1 + 1 : ℕ) : ℂ) / (n + 1 : ℂ)) := by
    push_cast
    rfl
  rw [hcast, exp_root_unity_pow n (j.1 + 1) (n + 1)]
  have hN : n + 1 ≠ 0 := Nat.succ_ne_zero n
  have hcast_den : (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) := by
    push_cast
    rfl
  rw [hcast_den, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN]
  exact dvd_mul_left (n + 1) (j.1 + 1)

/-- For every $m \in \{1, \dots, n\}$, the shifted power sum of `nontrivialRootsTuple n` vanishes
identically: $1 + \sum_{j=0}^{n-1} \beta_j^m = 0$. -/
theorem shiftedPowerSum_nontrivialRootsTuple_eq_zero (n : ℕ) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 n) :
    shiftedPowerSum (nontrivialRootsTuple n) m = 0 := by
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
  have hN : n + 1 ≠ 0 := Nat.succ_ne_zero n
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / ((n + 1 : ℕ) : ℂ))
  have hζ_ne_one : ζ ≠ 1 := by
    dsimp only [ζ]
    rw [ne_eq, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN]
    exact Nat.not_dvd_of_pos_of_lt hm1 (Nat.lt_succ_of_le hmn)
  have hζ_pow : ζ ^ (n + 1) = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have harg :
        ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / ((n + 1 : ℕ) : ℂ)) =
          2 * Real.pi * Complex.I * (((n + 1) * m : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN]
    exact dvd_mul_right (n + 1) m
  have hcoord : ∀ j : Fin n, (nontrivialRootsTuple n j) ^ m = ζ ^ (j.1 + 1) := by
    intro j
    rw [nontrivialRootsTuple_def]
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hgeom_sum :
      shiftedPowerSum (nontrivialRootsTuple n) m = ∑ k ∈ Finset.range (n + 1), ζ ^ k := by
    calc
      shiftedPowerSum (nontrivialRootsTuple n) m =
          1 + ∑ j : Fin n, ζ ^ (j.1 + 1) := by
        rw [shiftedPowerSum_def]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ hcoord j
      _ = 1 + ∑ k ∈ Finset.range n, ζ ^ (k + 1) := by
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ (k + 1)) n
      _ = ∑ k ∈ Finset.range (n + 1), ζ ^ k := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
  rw [hgeom_sum]
  have hmul : (∑ k ∈ Finset.range (n + 1), ζ ^ k) * (ζ - 1) = 0 := by
    rw [geom_sum_mul, hζ_pow, sub_self]
  rcases mul_eq_zero.mp hmul with hsum_zero | hsub_zero
  · exact hsum_zero
  · exact False.elim (hζ_ne_one (sub_eq_zero.mp hsub_zero))

/-- At the boundary exponent $m = n + 1$, the shifted power sum of `nontrivialRootsTuple n` equals
$n + 1$. -/
theorem shiftedPowerSum_nontrivialRootsTuple_succ (n : ℕ) :
    shiftedPowerSum (nontrivialRootsTuple n) (n + 1) = (n + 1 : ℂ) := by
  rw [shiftedPowerSum_def]
  have hones : ∑ j : Fin n, (nontrivialRootsTuple n j) ^ (n + 1) = (n : ℂ) := by
    simp_rw [nontrivialRootsTuple_pow_succ_eq_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hones]
  ring

/-- Cyclotomic reconstruction identity via `newton_vieta_recurrence`: augmenting
`nontrivialRootsTuple n` by the unit root $1$ yields the exact polynomial $X^{n+1} - 1$. -/
theorem monicRootPoly_augUnitTuple_nontrivialRootsTuple (n : ℕ) :
    monicRootPoly (augUnitTuple (nontrivialRootsTuple n)) = Polynomial.X ^ (n + 1) - 1 := by
  let y := augUnitTuple (nontrivialRootsTuple n)
  have hvieta_zero : ∀ k ∈ Finset.Icc 1 n, vietaSymCoeff y k = 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
      have hk_ext : k ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
      have hrec := newton_vieta_recurrence y hk_ext
      have hsum_zero :
          ∑ m ∈ Finset.Icc 1 k, vietaSymCoeff y (k - m) * tuplePowerSum y m = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmk⟩
        have hm_n : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hm1, by omega⟩
        rw [tuplePowerSum_augUnitTuple, shiftedPowerSum_nontrivialRootsTuple_eq_zero n hm_n,
          mul_zero]
      rw [hsum_zero, neg_zero] at hrec
      have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      exact (mul_eq_zero.mp hrec).resolve_left hk_ne
  have hvieta_last : vietaSymCoeff y (n + 1) = -1 := by
    have hsum := sum_vietaSymCoeff_augUnitTuple (nontrivialRootsTuple n)
    have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert hnotmem] at hsum
    have hrest : ∑ k ∈ Finset.Icc 1 n, vietaSymCoeff y k = 0 :=
      Finset.sum_eq_zero hvieta_zero
    dsimp only [y] at hrest ⊢
    rw [hrest, add_zero] at hsum
    exact hsum
  ext j
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  rcases lt_trichotomy j (n + 1) with hjlt | rfl | hjgt
  · have hjne : ¬(j = n + 1) := ne_of_lt hjlt
    simp only [hjne, ↓reduceIte]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp only [↓reduceIte, zero_sub]
      have h0 : (monicRootPoly y).coeff 0 = vietaSymCoeff y (n + 1) := by
        rw [vietaSymCoeff_def, Nat.sub_self]
      dsimp only [y] at h0 hvieta_last ⊢
      rw [h0, hvieta_last]
    · have hj0 : ¬(j = 0) := Nat.pos_iff_ne_zero.mp hjpos
      simp only [hj0, ↓reduceIte, sub_zero]
      have hj_coeff : (monicRootPoly y).coeff j = vietaSymCoeff y (n + 1 - j) := by
        rw [vietaSymCoeff_def]
        have hsub : n + 1 - (n + 1 - j) = j := by omega
        rw [hsub]
      have hk_mem : n + 1 - j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      dsimp only [y] at hj_coeff hvieta_zero ⊢
      rw [hj_coeff, hvieta_zero (n + 1 - j) hk_mem]
  · have hn0 : ¬(n + 1 = 0) := Nat.succ_ne_zero n
    simp only [hn0, ↓reduceIte, sub_zero]
    have htop : (monicRootPoly y).coeff (n + 1) = vietaSymCoeff y 0 := by
      rw [vietaSymCoeff_def, Nat.sub_zero]
    dsimp only [y] at htop ⊢
    rw [htop, vietaSymCoeff_zero]
  · have hjne : ¬(j = n + 1) := ne_of_gt hjgt
    have hj0 : ¬(j = 0) := by omega
    simp only [hjne, hj0, ↓reduceIte, sub_zero]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    rw [natDegree_monicRootPoly]
    exact hjgt

/-- **Exact Sharpness of Turán's Window $\{1, \dots, n + 1\}$**
(`exists_tuple_shiftedPowerSum_eq_zero_Icc_n`): for every $n \in \mathbb{N}$, there exists a
unitary tuple $\beta : \mathrm{Fin}\,n \to \mathbb{C}$ of $(n + 1)$-th roots of unity distinct
from $1$ such that $1 + \sum_{j=0}^{n-1} \beta_j^m = 0$ for all $m \in \{1, \dots, n\}$, while
$1 + \sum_{j=0}^{n-1} \beta_j^{n+1} = n + 1$. -/
theorem exists_tuple_shiftedPowerSum_eq_zero_Icc_n (n : ℕ) :
    ∃ β : Fin n → ℂ,
      (∀ j : Fin n, ‖β j‖ = 1) ∧
        (∀ j : Fin n, β j ≠ 1) ∧
        (∀ m ∈ Finset.Icc 1 n, 1 + ∑ j : Fin n, (β j) ^ m = 0) ∧
        1 + ∑ j : Fin n, (β j) ^ (n + 1) = (n + 1 : ℂ) := by
  refine ⟨nontrivialRootsTuple n, norm_nontrivialRootsTuple n, nontrivialRootsTuple_ne_one n,
    ?_, ?_⟩
  · intro m hm
    rw [← shiftedPowerSum_def]
    exact shiftedPowerSum_nontrivialRootsTuple_eq_zero n hm
  · rw [← shiftedPowerSum_def]
    exact shiftedPowerSum_nontrivialRootsTuple_succ n

/-- Sharpness obstruction on the shortened window $\{1, \dots, n\}$: for every $n \in \mathbb{N}$
and every positive threshold $c > 0$, it is not true that every
$\beta : \mathrm{Fin}\,n \to \mathbb{C}$ admits $m \in \{1, \dots, n\}$ with
$c \le \|1 + \sum_{j=0}^{n-1} \beta_j^m\|$. -/
theorem not_forall_exists_pos_norm_shiftedPowerSum_Icc_n (n : ℕ)
    {c : ℝ} (hc : 0 < c) :
    ¬(∀ β : Fin n → ℂ, ∃ m ∈ Finset.Icc 1 n, c ≤ ‖1 + ∑ j : Fin n, (β j) ^ m‖) := by
  intro hall
  obtain ⟨m, hm, hle⟩ := hall (nontrivialRootsTuple n)
  have hzero : 1 + ∑ j : Fin n, (nontrivialRootsTuple n j) ^ m = 0 := by
    rw [← shiftedPowerSum_def]
    exact shiftedPowerSum_nontrivialRootsTuple_eq_zero n hm
  rw [hzero, norm_zero] at hle
  linarith

end WitnessesAndSharpness

end Automorphic.EdgeLineNonvanishing
