module

public import PaperLib.Combinatorics.Krawtchouk.RealPoly

/-!
# Simple Real Roots and Krasikov's Root Interval for Binary Krawtchouk Polynomials

This module establishes the real root localization, product representations, and Krasikov's
symmetric root interval for normalized binary Krawtchouk polynomials `Krawtchouk.realPoly` and
`Krawtchouk.realEval`:

1. **Simple real roots in `(0, n)`, root pairing, and product formulas**: Chebyshev's
   odd-multiplicity argument proves that for `k ≤ n`, `realPoly n k` splits completely over `ℝ`
   with `k` distinct simple roots `strictMonoRoots n k hk` in `(0, n)`, satisfying the pairing
   `r_i + r_{rev i} = n` and linear and paired product formulas.
2. **Krasikov's root interval**: weighted chain-sequence estimate on the symmetric three-term
   recurrence proving that for `1 ≤ k` and `2 * k ≤ n`, every root `r` of `realEval n k`
   satisfies `|n - 2 * r| ≤ 2 * Real.sqrt (k * (n - k))`.
3. **Positive and sharpness witnesses**: exact roots at `(n, k) = (4, 2)` and sharpness
   counterexample at `(n, k) = (2, 2)` showing `2 * k ≤ n` cannot be dropped.

## Main declarations

- `Krawtchouk.card_roots_realPoly`, `Krawtchouk.card_roots_toFinset_realPoly`,
  `Krawtchouk.splits_realPoly`, `Krawtchouk.nodup_roots_realPoly`,
  `Krawtchouk.mem_Ioo_of_mem_roots_realPoly`
- `Krawtchouk.strictMonoRoots`, `Krawtchouk.strictMonoRoots_def`,
  `Krawtchouk.strictMono_strictMonoRoots`, `Krawtchouk.strictMonoRoots_mem_roots`,
  `Krawtchouk.realPoly_eval_strictMonoRoots`, `Krawtchouk.realEval_strictMonoRoots`,
  `Krawtchouk.strictMonoRoots_mem_Ioo`,
  `Krawtchouk.mem_roots_realPoly_iff_exists_strictMonoRoots`,
  `Krawtchouk.roots_realPoly_eq_ofFn`
- `Krawtchouk.strictMonoRoots_add_rev`, `Krawtchouk.strictMonoRoots_mid_eq_of_odd`,
  `Krawtchouk.realPoly_eq_C_mul_prod`, `Krawtchouk.realEval_eq_prod`,
  `Krawtchouk.realEval_sq_eq_prod_paired`, `Krawtchouk.realEval_even_eq_prod_paired`,
  `Krawtchouk.realEval_odd_eq_prod_paired`
- `Krawtchouk.abs_sub_two_mul_root_le`, `Krawtchouk.root_mem_krasikovInterval`,
  `Krawtchouk.abs_sub_two_mul_strictMonoRoots_le`,
  `Krawtchouk.strictMonoRoots_mem_krasikovInterval`
- `Krawtchouk.exists_krasikov_positive_witness_four_two`,
  `Krawtchouk.exists_krasikov_sharpness_witness_two_two`
-/

@[expose] public section

namespace Krawtchouk

open Finset Nat Polynomial

/-! ### Part 1: Real Simple Roots in `(0, n)`, Root Pairing, and Product Formulas -/

section RealRoots

private lemma polynomial_continuous (R : Polynomial ℝ) : Continuous (fun x : ℝ ↦ R.eval x) := by
  simp_rw [R.eval_eq_sum_range]
  have hc : ∀ s : Finset ℕ, Continuous (fun x : ℝ ↦ ∑ i ∈ s, R.coeff i * x ^ i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_pow a)).add ih
  exact hc _

private lemma eval_constant_sign_on_Icc_of_no_roots {R : Polynomial ℝ} {n : ℕ}
    (hR : ∀ x ∈ Set.Icc (0 : ℝ) n, R.eval x ≠ 0) :
    (∀ x ∈ Set.Icc (0 : ℝ) n, 0 < R.eval x) ∨
      (∀ x ∈ Set.Icc (0 : ℝ) n, R.eval x < 0) := by
  rcases lt_or_gt_of_ne (hR 0 ⟨le_rfl, Nat.cast_nonneg n⟩) with hneg | hpos
  · right; intro x hx; by_contra hge; push Not at hge
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hx.1 (polynomial_continuous R).continuousOn
      ⟨hneg.le, (lt_of_le_of_ne hge (hR x hx).symm).le⟩
    exact hR c ⟨hc.1, hc.2.trans hx.2⟩ hce
  · left; intro x hx; by_contra hle; push Not at hle
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hx.1 (polynomial_continuous R).continuousOn
      ⟨(lt_of_le_of_ne hle (hR x hx)).le, hpos.le⟩
    exact hR c ⟨hc.1, hc.2.trans hx.2⟩ hce

private lemma realPoly_odd_roots_in_Ioo_card_ge {n k : ℕ} (hk : k ≤ n) :
    k ≤ ((realPoly n k).roots.toFinset.filter
      (fun r ↦ r ∈ Set.Ioo (0 : ℝ) n ∧ Odd ((realPoly n k).rootMultiplicity r))).card := by
  classical
  set P := realPoly n k
  have hPne : P ≠ 0 := realPoly_ne_zero hk
  set S : Finset ℝ :=
    P.roots.toFinset.filter (fun r ↦ r ∈ Set.Ioo (0 : ℝ) n ∧ Odd (P.rootMultiplicity r))
  by_contra hlt; push Not at hlt
  let Q : Polynomial ℝ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  have hQdeg : Q.degree < (k : WithBot ℕ) := by
    have hQmonic : Q.Monic := monic_prod_of_monic S (fun r : ℝ ↦ Polynomial.X - Polynomial.C r)
      fun r _ ↦ monic_X_sub_C r
    rw [degree_eq_natDegree hQmonic.ne_zero,
      natDegree_prod_of_monic S (fun r : ℝ ↦ Polynomial.X - Polynomial.C r)
        fun r _ ↦ monic_X_sub_C r]
    simpa using WithBot.coe_lt_coe.mpr hlt
  have horth : ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * Q.eval (j : ℝ) * P.eval (j : ℝ) = 0 := by
    simpa [P, realPoly_eval] using sum_choose_mul_realEval_mul_poly_eval_eq_zero hk hQdeg
  obtain ⟨q, hqp, _, hqroots⟩ := P.exists_prod_multiset_X_sub_C_mul
  have hPfac : P = (∏ r ∈ P.roots.toFinset, (Polynomial.X - Polynomial.C r) ^
      P.rootMultiplicity r) * q := by rw [← prod_multiset_root_eq_finset_root, hqp]
  have hqne : q ≠ 0 := fun hq0 ↦ hPne (by rw [hPfac, hq0, mul_zero])
  set A : Finset ℝ := P.roots.toFinset.filter (fun r ↦ r ∈ Set.Ioo (0 : ℝ) n)
  set B : Finset ℝ := P.roots.toFinset.filter (fun r ↦ r ∉ Set.Ioo (0 : ℝ) n)
  have hsplit : P.roots.toFinset = A ∪ B := (Finset.filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
  let R : Polynomial ℝ := (∏ r ∈ B, (Polynomial.X - Polynomial.C r) ^ P.rootMultiplicity r) * q
  have hRno : ∀ x ∈ Set.Icc (0 : ℝ) n, R.eval x ≠ 0 := by
    intro x hx hRx
    have hxIoo : x ∈ Set.Ioo (0 : ℝ) n := by
      have hPR : ∀ y : ℝ, P.eval y =
          (∏ r ∈ A, (y - r) ^ P.rootMultiplicity r) * R.eval y := fun y ↦ by
        conv_lhs => rw [hPfac, hsplit, Finset.prod_union hdisj, mul_assoc]
        simp [R, eval_mul, eval_prod]
      refine ⟨lt_of_le_of_ne hx.1 fun hx0 ↦ ?_, lt_of_le_of_ne hx.2 fun hxn ↦ ?_⟩
      · have h0 : P.eval 0 = 0 := by
          rw [hPR 0, show R.eval 0 = R.eval x from congrArg R.eval hx0, hRx, mul_zero]
        dsimp only [P] at h0
        rw [realPoly_eval, realEval_at_zero hk] at h0
        exact one_ne_zero h0
      · have hn : P.eval (n : ℝ) = 0 := by
          rw [hPR (n : ℝ), show R.eval (n : ℝ) = R.eval x from congrArg R.eval hxn.symm, hRx,
            mul_zero]
        dsimp only [P] at hn
        rw [realPoly_eval, realEval_at_nat_len hk] at hn
        exact pow_ne_zero k (by norm_num) hn
    rw [eval_mul, eval_prod] at hRx
    rcases mul_eq_zero.mp hRx with hB0 | hq0
    · rcases Finset.prod_eq_zero_iff.mp hB0 with ⟨r, hrB, hr0⟩
      rw [eval_pow, eval_sub, eval_X, eval_C] at hr0
      exact (mem_filter.mp hrB).2 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr0) ▸ hxIoo)
    · exact Multiset.notMem_zero x (hqroots ▸ (mem_roots hqne).mpr hq0)
  have hQPeval : ∀ x : ℝ, Q.eval x * P.eval x =
      (∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0)) * R.eval x := by
    intro x
    have hSA : S ⊆ A := fun r hr ↦ by simp only [S, A, mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.1⟩
    have hPev : P.eval x = (∏ r ∈ A, (x - r) ^ P.rootMultiplicity r) * R.eval x := by
      conv_lhs => rw [hPfac, hsplit, Finset.prod_union hdisj, mul_assoc]
      simp [R, eval_mul, eval_prod]
    have hQev : Q.eval x = ∏ r ∈ A, (x - r) ^ (if r ∈ S then 1 else 0) := by
      rw [← Finset.prod_subset hSA (fun r _ hrS ↦ by simp [hrS])]
      simp [Q, eval_prod]
    rw [hQev, hPev, ← mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (· * R.eval x) (Finset.prod_congr rfl fun r _ ↦ by rw [← pow_add, add_comm])
  have hev : ∀ r ∈ A, Even (P.rootMultiplicity r + if r ∈ S then 1 else 0) := fun r hr ↦ by
    by_cases hodd : Odd (P.rootMultiplicity r)
    · have hrS : r ∈ S := by simp only [S, A, mem_filter] at hr ⊢; exact ⟨hr.1, hr.2, hodd⟩
      simp only [hrS, ↓reduceIte]
      exact hodd.add_odd odd_one
    · have hrS : r ∉ S := fun h ↦ hodd (mem_filter.mp h).2.2
      simp only [hrS, ↓reduceIte, add_zero]
      exact Nat.not_odd_iff_even.mp hodd
  have hW_nn : ∀ x, 0 ≤ ∏ r ∈ A, (x - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0) :=
    fun x ↦ Finset.prod_nonneg fun r hr ↦ (hev r hr).pow_nonneg (x - r)
  have hW0 : 0 < ∏ r ∈ A, (0 - r) ^ (P.rootMultiplicity r + if r ∈ S then 1 else 0) :=
    Finset.prod_pos fun r hr ↦ lt_of_le_of_ne ((hev r hr).pow_nonneg (0 - r))
      (pow_ne_zero _ (by linarith [(mem_filter.mp hr).2.1])).symm
  have hjmem : ∀ j ∈ Finset.range (n + 1), (j : ℝ) ∈ Set.Icc (0 : ℝ) n := fun j hj ↦
    ⟨Nat.cast_nonneg j, by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩
  rcases eval_constant_sign_on_Icc_of_no_roots hRno with hRpos | hRneg
  · have hpos : 0 < ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * Q.eval (j : ℝ) * P.eval (j : ℝ) := by
      refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
      · rw [mul_assoc, hQPeval]
        exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hW_nn _) (hRpos _ (hjmem j hj)).le)
      · rw [Nat.cast_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, hQPeval]
        exact mul_pos hW0 (hRpos 0 ⟨le_rfl, Nat.cast_nonneg n⟩)
    linarith
  · have hpos : 0 < ∑ j ∈ Finset.range (n + 1),
        -((n.choose j : ℝ) * Q.eval (j : ℝ) * P.eval (j : ℝ)) := by
      refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
      · rw [mul_assoc, hQPeval]
        have hle := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (n.choose j))
          (mul_nonpos_of_nonneg_of_nonpos (hW_nn (j : ℝ)) (hRneg _ (hjmem j hj)).le)
        linarith
      · rw [Nat.cast_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, hQPeval]
        have hlt0 := mul_neg_of_pos_of_neg hW0 (hRneg 0 ⟨le_rfl, Nat.cast_nonneg n⟩)
        linarith
    rw [Finset.sum_neg_distrib] at hpos; linarith

/-- Exact root multiplicity count `(realPoly n k).roots.card = k` for `k ≤ n`. -/
theorem card_roots_realPoly {n k : ℕ} (hk : k ≤ n) : (realPoly n k).roots.card = k := by
  classical
  have hodd := realPoly_odd_roots_in_Ioo_card_ge hk
  have h1 := Finset.card_filter_le (realPoly n k).roots.toFinset
    (fun r ↦ r ∈ Set.Ioo (0 : ℝ) n ∧ Odd ((realPoly n k).rootMultiplicity r))
  have h2 := Multiset.toFinset_card_le (realPoly n k).roots
  have h3 : (realPoly n k).roots.card ≤ k := by
    simpa [natDegree_realPoly hk] using card_roots' (realPoly n k)
  omega

/-- Exact distinct root count `(realPoly n k).roots.toFinset.card = k` for `k ≤ n`. -/
theorem card_roots_toFinset_realPoly {n k : ℕ} (hk : k ≤ n) :
    (realPoly n k).roots.toFinset.card = k := by
  classical
  have hodd := realPoly_odd_roots_in_Ioo_card_ge hk
  have h1 := Finset.card_filter_le (realPoly n k).roots.toFinset
    (fun r ↦ r ∈ Set.Ioo (0 : ℝ) n ∧ Odd ((realPoly n k).rootMultiplicity r))
  have h2 := Multiset.toFinset_card_le (realPoly n k).roots
  rw [card_roots_realPoly hk] at h2
  omega

/-- `realPoly n k` splits completely over `ℝ` whenever `k ≤ n`. -/
theorem splits_realPoly {n k : ℕ} (hk : k ≤ n) : (realPoly n k).Splits := by
  rw [splits_iff_card_roots, card_roots_realPoly hk, natDegree_realPoly hk]

/-- All real roots of `realPoly n k` are simple whenever `k ≤ n`. -/
theorem nodup_roots_realPoly {n k : ℕ} (hk : k ≤ n) : (realPoly n k).roots.Nodup := by
  classical
  rw [← Multiset.toFinset_card_eq_card_iff_nodup, card_roots_toFinset_realPoly hk,
    card_roots_realPoly hk]

/-- Every root of `realPoly n k` (`k ≤ n`) lies strictly inside `(0, n)`. -/
theorem mem_Ioo_of_mem_roots_realPoly {n k : ℕ} (hk : k ≤ n) {r : ℝ}
    (hr : r ∈ (realPoly n k).roots) : r ∈ Set.Ioo (0 : ℝ) n := by
  classical
  set S := (realPoly n k).roots.toFinset.filter
    (fun x ↦ x ∈ Set.Ioo (0 : ℝ) n ∧ Odd ((realPoly n k).rootMultiplicity x))
  have hsub : S ⊆ (realPoly n k).roots.toFinset := Finset.filter_subset _ _
  have hcard : S.card = (realPoly n k).roots.toFinset.card := by
    have hle := Finset.card_le_card hsub
    have hge : k ≤ S.card := by convert realPoly_odd_roots_in_Ioo_card_ge hk
    rw [card_roots_toFinset_realPoly hk] at hle ⊢; omega
  have hrS : r ∈ S := by
    rw [Finset.eq_of_subset_of_card_le hsub hcard.ge]; exact Multiset.mem_toFinset.mpr hr
  exact (Finset.mem_filter.mp hrS).2.1

/-- Strictly increasing enumeration `Fin k → ℝ` of the `k` simple roots of `realPoly n k`
in `(0, n)` for `k ≤ n`. -/
noncomputable def strictMonoRoots (n k : ℕ) (hk : k ≤ n) : Fin k → ℝ :=
  (realPoly n k).roots.toFinset.orderEmbOfFin (card_roots_toFinset_realPoly hk)

/-- Definitional expansion of `Krawtchouk.strictMonoRoots`. -/
theorem strictMonoRoots_def (n k : ℕ) (hk : k ≤ n) :
    strictMonoRoots n k hk =
      (realPoly n k).roots.toFinset.orderEmbOfFin (card_roots_toFinset_realPoly hk) := rfl

/-- `strictMonoRoots n k hk` is strictly increasing. -/
theorem strictMono_strictMonoRoots {n k : ℕ} (hk : k ≤ n) :
    StrictMono (strictMonoRoots n k hk) :=
  ((realPoly n k).roots.toFinset.orderEmbOfFin (card_roots_toFinset_realPoly hk)).strictMono

/-- Every `strictMonoRoots n k hk i` belongs to `(realPoly n k).roots`. -/
theorem strictMonoRoots_mem_roots {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    strictMonoRoots n k hk i ∈ (realPoly n k).roots := by
  classical
  exact Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ i)

/-- Every `strictMonoRoots n k hk i` is a root of `realPoly n k`. -/
theorem realPoly_eval_strictMonoRoots {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    (realPoly n k).eval (strictMonoRoots n k hk i) = 0 :=
  ((mem_roots (realPoly_ne_zero hk)).mp (strictMonoRoots_mem_roots hk i)).eq_zero

/-- Every `strictMonoRoots n k hk i` satisfies `realEval n k (strictMonoRoots n k hk i) = 0`. -/
theorem realEval_strictMonoRoots {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    realEval n k (strictMonoRoots n k hk i) = 0 := by
  simpa [realPoly_eval] using realPoly_eval_strictMonoRoots hk i

/-- Every `strictMonoRoots n k hk i` lies strictly in `(0, n)`. -/
theorem strictMonoRoots_mem_Ioo {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    strictMonoRoots n k hk i ∈ Set.Ioo (0 : ℝ) n :=
  mem_Ioo_of_mem_roots_realPoly hk (strictMonoRoots_mem_roots hk i)

/-- Membership in `(realPoly n k).roots` is equivalent to `∃ i, strictMonoRoots n k hk i = x`. -/
theorem mem_roots_realPoly_iff_exists_strictMonoRoots {n k : ℕ} (hk : k ≤ n) {x : ℝ} :
    x ∈ (realPoly n k).roots ↔ ∃ i : Fin k, strictMonoRoots n k hk i = x := by
  classical
  constructor
  · intro hx
    have hx' : x ∈ ((realPoly n k).roots.toFinset : Set ℝ) := Multiset.mem_toFinset.mpr hx
    rw [← Finset.range_orderEmbOfFin _ (card_roots_toFinset_realPoly hk)] at hx'
    rcases hx' with ⟨i, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact strictMonoRoots_mem_roots hk i

/-- Exact multiset identity
`(realPoly n k).roots = (List.ofFn (strictMonoRoots n k hk) : Multiset ℝ)` for `k ≤ n`. -/
theorem roots_realPoly_eq_ofFn {n k : ℕ} (hk : k ≤ n) :
    (realPoly n k).roots = (List.ofFn (strictMonoRoots n k hk) : Multiset ℝ) := by
  have hnodup : ((List.ofFn (strictMonoRoots n k hk) : Multiset ℝ)).Nodup :=
    Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr (strictMono_strictMonoRoots hk).injective)
  refine (Multiset.Nodup.ext (nodup_roots_realPoly hk) hnodup).mpr fun x ↦ ?_
  rw [mem_roots_realPoly_iff_exists_strictMonoRoots hk, Multiset.mem_coe, List.mem_ofFn]

/-- Root-pairing symmetry: `strictMonoRoots n k hk i + strictMonoRoots n k hk i.rev = n`. -/
theorem strictMonoRoots_add_rev {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    strictMonoRoots n k hk i + strictMonoRoots n k hk i.rev = n := by
  classical
  let f : Fin k → ℝ := fun j ↦ (n : ℝ) - strictMonoRoots n k hk j.rev
  have hf_mem : ∀ j : Fin k, f j ∈ (realPoly n k).roots.toFinset := fun j ↦ by
    rw [Multiset.mem_toFinset, mem_roots (realPoly_ne_zero hk), IsRoot.def, realPoly_eval,
      realEval_sub, realEval_strictMonoRoots hk j.rev, mul_zero]
  have hf_mono : StrictMono f := fun a b hab ↦
    sub_lt_sub_left (strictMono_strictMonoRoots hk (Fin.rev_lt_rev.mpr hab)) _
  have hi := congrFun (Finset.orderEmbOfFin_unique (card_roots_toFinset_realPoly hk)
    hf_mem hf_mono) i
  rw [← strictMonoRoots_def n k hk] at hi
  dsimp only [f] at hi
  linarith

/-- For odd degree `k = 2 * m + 1 ≤ n`, the middle root equals `n / 2`. -/
theorem strictMonoRoots_mid_eq_of_odd {n m : ℕ} (hm : 2 * m + 1 ≤ n) :
    strictMonoRoots n (2 * m + 1) hm ⟨m, by omega⟩ = (n : ℝ) / 2 := by
  have hpair := strictMonoRoots_add_rev hm ⟨m, by omega⟩
  have hrev : (⟨m, by omega⟩ : Fin (2 * m + 1)).rev = ⟨m, by omega⟩ := by
    ext; simp [Fin.rev]; omega
  rw [hrev] at hpair; linarith

/-- Root-factored polynomial representation of `realPoly n k` when `k ≤ n`. -/
theorem realPoly_eq_C_mul_prod {n k : ℕ} (hk : k ≤ n) :
    realPoly n k =
      Polynomial.C (realPoly n k).leadingCoeff *
        ∏ i : Fin k, (Polynomial.X - Polynomial.C (strictMonoRoots n k hk i)) := by
  conv_lhs => rw [(splits_realPoly hk).eq_prod_roots, roots_realPoly_eq_ofFn hk]
  rw [← Fin.univ_val_map, Multiset.map_map, Function.comp_def]
  simp [Finset.prod_eq_multiset_prod]

/-- Linear root-product formula `realEval n k x = ∏ i : Fin k, (1 - x / r_i)` for `k ≤ n`. -/
theorem realEval_eq_prod {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    realEval n k x = ∏ i : Fin k, (1 - x / strictMonoRoots n k hk i) := by
  have hne : ∀ i : Fin k, strictMonoRoots n k hk i ≠ 0 := fun i ↦
    (strictMonoRoots_mem_Ioo hk i).1.ne'
  have hev : ∀ y : ℝ, realEval n k y =
      (realPoly n k).leadingCoeff * ∏ i : Fin k, (y - strictMonoRoots n k hk i) := fun y ↦ by
    rw [← realPoly_eval]
    conv_lhs => rw [realPoly_eq_C_mul_prod hk]
    simp [eval_mul, eval_C, eval_prod]
  have h0 : (1 : ℝ) = (realPoly n k).leadingCoeff * ∏ i : Fin k, (-strictMonoRoots n k hk i) := by
    have h0' := hev 0
    rw [realEval_at_zero hk] at h0'
    simpa using h0'
  rw [hev x, eq_inv_of_mul_eq_one_left h0.symm, inv_mul_eq_div, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by field_simp [hne i]; ring

private lemma one_sub_div_mul_pair {x r n : ℝ} (hr0 : r ≠ 0) (hrn : n - r ≠ 0) :
    (1 - x / r) * (1 - x / (n - r)) = 1 - x * (n - x) / (r * (n - r)) := by
  field_simp [hr0, hrn]; ring

/-- Root-paired square formula `realEval n k x ^ 2 = ∏ i, (1 - x * (n - x) / (r_i * (n - r_i)))`. -/
theorem realEval_sq_eq_prod_paired {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    realEval n k x ^ 2 =
      ∏ i : Fin k,
        (1 - x * ((n : ℝ) - x) /
          (strictMonoRoots n k hk i * ((n : ℝ) - strictMonoRoots n k hk i))) := by
  have h1 := realEval_eq_prod hk x
  have h2 : realEval n k x =
      ∏ i : Fin k, (1 - x / ((n : ℝ) - strictMonoRoots n k hk i)) := by
    rw [h1]
    exact Fintype.prod_bijective Fin.rev Fin.rev_bijective _ _ fun i ↦ by
      have hp := strictMonoRoots_add_rev hk i
      rw [show (n : ℝ) - strictMonoRoots n k hk i.rev = strictMonoRoots n k hk i by linarith]
  calc realEval n k x ^ 2 = realEval n k x * realEval n k x := sq _
    _ = (∏ i : Fin k, (1 - x / strictMonoRoots n k hk i)) *
          (∏ i : Fin k, (1 - x / ((n : ℝ) - strictMonoRoots n k hk i))) := by
          conv_lhs => arg 1; rw [h1]
          conv_lhs => arg 2; rw [h2]
    _ = _ := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦
            one_sub_div_mul_pair (strictMonoRoots_mem_Ioo hk i).1.ne'
              (by linarith [(strictMonoRoots_mem_Ioo hk i).2])

private lemma prod_paired_half {n k m : ℕ} (hk : k ≤ n) (hkm : 2 * m ≤ k)
    (S : Finset (Fin k)) (hS : ∀ i : Fin k, i ∈ S ↔ i.val < m ∨ k - m ≤ i.val) (x : ℝ) :
    ∏ i ∈ S, (1 - x / strictMonoRoots n k hk i) =
      ∏ j : Fin m,
        (1 - x * ((n : ℝ) - x) /
          (strictMonoRoots n k hk ⟨j.val, by omega⟩ *
            ((n : ℝ) - strictMonoRoots n k hk ⟨j.val, by omega⟩))) := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun i : Fin k ↦ i.val < m)]
  have hleft :
      ∏ i ∈ S.filter (fun i : Fin k ↦ i.val < m), (1 - x / strictMonoRoots n k hk i) =
        ∏ j : Fin m, (1 - x / strictMonoRoots n k hk ⟨j.val, by omega⟩) := by
    symm
    refine Finset.prod_bij (fun j _ ↦ (⟨j.val, by omega⟩ : Fin k))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨(hS _).mpr (Or.inl j.isLt), j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hright :
      ∏ i ∈ S.filter (fun i : Fin k ↦ ¬ i.val < m), (1 - x / strictMonoRoots n k hk i) =
        ∏ j : Fin m, (1 - x / ((n : ℝ) - strictMonoRoots n k hk ⟨j.val, by omega⟩)) := by
    symm
    refine Finset.prod_bij (fun j _ ↦ (⟨j.val, by omega⟩ : Fin k).rev) ?_ ?_ ?_ ?_
    · intro j _
      refine Finset.mem_filter.mpr ⟨(hS _).mpr (Or.inr ?_), ?_⟩
      · rw [Fin.val_rev]; dsimp; omega
      · rw [Fin.val_rev]; dsimp; omega
    · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val (Fin.rev_injective h))
    · intro i hi
      have hile : k - m ≤ i.val := ((hS i).mp (Finset.mem_filter.mp hi).1).resolve_left
        (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.rev.val, by rw [Fin.val_rev]; omega⟩, Finset.mem_univ _, ?_⟩
      ext; simp [Fin.rev]; omega
    · intro j _
      have hp := strictMonoRoots_add_rev hk (⟨j.val, by omega⟩ : Fin k)
      rw [show strictMonoRoots n k hk (⟨j.val, by omega⟩ : Fin k).rev =
        (n : ℝ) - strictMonoRoots n k hk ⟨j.val, by omega⟩ by linarith]
  rw [hleft, hright, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦
    one_sub_div_mul_pair (strictMonoRoots_mem_Ioo hk ⟨j.val, by omega⟩).1.ne'
      (by linarith [(strictMonoRoots_mem_Ioo hk ⟨j.val, by omega⟩).2])

/-- Even-degree root-paired product formula (`k = 2 * m ≤ n`). -/
theorem realEval_even_eq_prod_paired {n m : ℕ} (hm : 2 * m ≤ n) (x : ℝ) :
    realEval n (2 * m) x =
      ∏ j : Fin m,
        (1 - x * ((n : ℝ) - x) /
          (strictMonoRoots n (2 * m) hm ⟨j.val, by omega⟩ *
            ((n : ℝ) - strictMonoRoots n (2 * m) hm ⟨j.val, by omega⟩))) := by
  rw [realEval_eq_prod hm x]
  exact prod_paired_half hm (le_refl _) Finset.univ (fun i ↦ by simp; omega) x

/-- Odd-degree root-paired product formula (`k = 2 * m + 1 ≤ n`). -/
theorem realEval_odd_eq_prod_paired {n m : ℕ} (hm : 2 * m + 1 ≤ n) (x : ℝ) :
    realEval n (2 * m + 1) x =
      (1 - 2 * x / (n : ℝ)) *
        ∏ j : Fin m,
          (1 - x * ((n : ℝ) - x) /
            (strictMonoRoots n (2 * m + 1) hm ⟨j.val, by omega⟩ *
              ((n : ℝ) - strictMonoRoots n (2 * m + 1) hm ⟨j.val, by omega⟩))) := by
  let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
  rw [realEval_eq_prod hm x, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mid)]
  have hmid : 1 - x / strictMonoRoots n (2 * m + 1) hm mid = 1 - 2 * x / (n : ℝ) := by
    rw [strictMonoRoots_mid_eq_of_odd hm]
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  rw [hmid]
  exact congrArg ((1 - 2 * x / (n : ℝ)) * ·)
    (prod_paired_half hm (Nat.le_succ (2 * m)) (Finset.univ.erase mid)
      (fun i ↦ by simp [mid, Fin.ext_iff]; omega) x)

end RealRoots

/-! ### Part 2: Krasikov's Root Interval (`1 ≤ k`, `2 * k ≤ n`) -/

section KrasikovInterval

private lemma sqrt_choose_pair {n j : ℕ} (hj : j + 1 ≤ n) :
    Real.sqrt (n.choose j : ℝ) * ((n : ℝ) - (j : ℝ)) =
      Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n : ℝ) - (j : ℝ))) * Real.sqrt (n.choose (j + 1) : ℝ) ∧
    Real.sqrt (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n : ℝ) - (j : ℝ))) * Real.sqrt (n.choose j : ℝ) := by
  have hjle := Nat.le_of_succ_le hj
  have hnj : 0 ≤ (n : ℝ) - (j : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hjle)
  have hch : ((j + 1 : ℕ) : ℝ) * (n.choose (j + 1) : ℝ) =
      (n.choose j : ℝ) * ((n : ℝ) - (j : ℝ)) := by
    have hc : ((n.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((n.choose j * (n - j) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n j
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjle, mul_comm (n.choose (j + 1) : ℝ)] at hc
    exact hc
  constructor
  · calc Real.sqrt (n.choose j : ℝ) * ((n : ℝ) - (j : ℝ))
        = Real.sqrt (n.choose j : ℝ) * Real.sqrt (((n : ℝ) - (j : ℝ)) ^ 2) := by
          rw [Real.sqrt_sq hnj]
      _ = Real.sqrt ((n.choose j : ℝ) * ((n : ℝ) - (j : ℝ)) ^ 2) :=
          (Real.sqrt_mul (Nat.cast_nonneg _) _).symm
      _ = Real.sqrt ((((j + 1 : ℕ) : ℝ) * ((n : ℝ) - (j : ℝ))) * (n.choose (j + 1) : ℝ)) := by
          congr 1; linear_combination -((n : ℝ) - (j : ℝ)) * hch
      _ = _ := Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) hnj) _
  · calc Real.sqrt (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)
        = Real.sqrt (n.choose (j + 1) : ℝ) * Real.sqrt (((j + 1 : ℕ) : ℝ) ^ 2) := by
          rw [Real.sqrt_sq (Nat.cast_nonneg _)]
      _ = Real.sqrt ((n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2) :=
          (Real.sqrt_mul (Nat.cast_nonneg _) _).symm
      _ = Real.sqrt ((((j + 1 : ℕ) : ℝ) * ((n : ℝ) - (j : ℝ))) * (n.choose j : ℝ)) := by
          congr 1; linear_combination ((j + 1 : ℕ) : ℝ) * hch
      _ = _ := Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) hnj) _

private lemma krasikov_term_bound {n k j : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (hj : j < k)
    (a b : ℝ) :
    let M : ℝ := Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))
    let w : ℕ → ℝ := fun m ↦ (2 * (k : ℝ) - (m : ℝ)) / (2 * (k : ℝ))
    2 * Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n : ℝ) - (j : ℝ))) * |a| * |b| ≤
      2 * M * (w j * a ^ 2 + (1 - w (j + 1)) * b ^ 2) := by
  intro M w
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1w : 1 - w (j + 1) = ((j + 1 : ℕ) : ℝ) / (2 * (k : ℝ)) := by
    dsimp only [w]; push_cast; field_simp [hkpos.ne']; ring
  have hw_nn : 0 ≤ w j :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : j ≤ 2 * k))) (by linarith)
  have h1w_nn : 0 ≤ 1 - w (j + 1) := by rw [h1w]; positivity
  have hineq : (k : ℝ) * ((n : ℝ) - (j : ℝ)) ≤
      ((n : ℝ) - (k : ℝ)) * (2 * (k : ℝ) - (j : ℝ)) := by
    have hnn : 0 ≤ ((k : ℝ) - (j : ℝ)) * ((n : ℝ) - 2 * (k : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj.le))
        (sub_nonneg.mpr (by exact_mod_cast hkn))
    linarith
  have halg : ((j + 1 : ℕ) : ℝ) * ((n : ℝ) - (j : ℝ)) ≤
      4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (w j * (1 - w (j + 1))) := by
    rw [h1w]; dsimp only [w]
    have hfac : 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) *
        ((2 * (k : ℝ) - (j : ℝ)) / (2 * (k : ℝ)) * (((j + 1 : ℕ) : ℝ) / (2 * (k : ℝ)))) =
        ((j + 1 : ℕ) : ℝ) * (((n : ℝ) - (k : ℝ)) * (2 * (k : ℝ) - (j : ℝ))) / (k : ℝ) := by
      field_simp [hkpos.ne']; ring
    rw [hfac, le_div_iff₀ hkpos]
    calc ((j + 1 : ℕ) : ℝ) * ((n : ℝ) - (j : ℝ)) * (k : ℝ)
        = ((j + 1 : ℕ) : ℝ) * ((k : ℝ) * ((n : ℝ) - (j : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hineq (Nat.cast_nonneg _)
  have hb_le : Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n : ℝ) - (j : ℝ))) ≤
      2 * M * Real.sqrt (w j * (1 - w (j + 1))) := by
    have hMsq : M ^ 2 = (k : ℝ) * ((n : ℝ) - (k : ℝ)) := Real.sq_sqrt
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (by omega : k ≤ n))))
    have hWsq : Real.sqrt (w j * (1 - w (j + 1))) ^ 2 = w j * (1 - w (j + 1)) :=
      Real.sq_sqrt (mul_nonneg hw_nn h1w_nn)
    have hbn : 0 ≤ ((j + 1 : ℕ) : ℝ) * ((n : ℝ) - (j : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (by omega : j ≤ n)))
    refine le_of_sq_le_sq ?_
      (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    rw [Real.sq_sqrt hbn, mul_pow, mul_pow, hMsq, hWsq]; linarith
  have hamgm : 2 * Real.sqrt (w j * (1 - w (j + 1))) * |a| * |b| ≤
      w j * a ^ 2 + (1 - w (j + 1)) * b ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt (w j) * |a| - Real.sqrt (1 - w (j + 1)) * |b|) ^ 2 := sq_nonneg _
    rw [Real.sqrt_mul hw_nn _]
    nlinarith [Real.sq_sqrt hw_nn, Real.sq_sqrt h1w_nn, sq_abs a, sq_abs b]
  calc 2 * Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n : ℝ) - (j : ℝ))) * |a| * |b|
      ≤ 2 * (2 * M * Real.sqrt (w j * (1 - w (j + 1)))) * |a| * |b| := by gcongr
    _ = 2 * M * (2 * Real.sqrt (w j * (1 - w (j + 1))) * |a| * |b|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hamgm (mul_nonneg zero_le_two (Real.sqrt_nonneg _))

/-- **Krasikov's root interval**: for `1 ≤ k` and `2 * k ≤ n`, every root `r` of `realEval n k`
satisfies `|(n : ℝ) - 2 * r| ≤ 2 * Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))`. -/
theorem abs_sub_two_mul_root_le {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) {r : ℝ}
    (hr : realEval n k r = 0) :
    |(n : ℝ) - 2 * r| ≤ 2 * Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) := by
  let v : ℕ → ℝ := fun j ↦ Real.sqrt (n.choose j : ℝ) * realEval n j r
  let b : ℕ → ℝ := fun j ↦ Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n : ℝ) - (j : ℝ)))
  have hv0 : v 0 = 1 := by
    dsimp only [v]; rw [Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one, one_mul, realEval_zero]
  have hvk : v k = 0 := by dsimp only [v]; rw [hr, mul_zero]
  have hVpos : 0 < ∑ j ∈ Finset.range k, v j ^ 2 := by
    have hge := Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_range.mpr hk)
    rw [hv0, one_pow] at hge; linarith
  have hv_rec : ∀ j < k, ((n : ℝ) - 2 * r) * v j =
      b j * v (j + 1) + (if j = 0 then 0 else b (j - 1) * v (j - 1)) := fun j hj ↦ by
    have hmul := congrArg (Real.sqrt (n.choose j : ℝ) * ·)
      (realEval_three_term_recurrence (by omega : j + 1 ≤ n) r)
    have hr1 : Real.sqrt (n.choose j : ℝ) * (((n : ℝ) - (j : ℝ)) * realEval n (j + 1) r) =
        b j * v (j + 1) := by
      calc _ = (Real.sqrt (n.choose j : ℝ) * ((n : ℝ) - (j : ℝ))) * realEval n (j + 1) r := by ring
        _ = (b j * Real.sqrt (n.choose (j + 1) : ℝ)) * realEval n (j + 1) r := by
            rw [(sqrt_choose_pair (by omega : j + 1 ≤ n)).1]
        _ = b j * v (j + 1) := by dsimp only [v]; ring
    have hr2 : Real.sqrt (n.choose j : ℝ) * ((j : ℝ) * realEval n (j - 1) r) =
        if j = 0 then 0 else b (j - 1) * v (j - 1) := by
      rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        rw [show (if m + 1 = 0 then (0 : ℝ) else b (m + 1 - 1) * v (m + 1 - 1)) = b m * v m by simp,
          Nat.add_sub_cancel]
        calc _ = (Real.sqrt (n.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) * realEval n m r := by ring
          _ = (b m * Real.sqrt (n.choose m : ℝ)) * realEval n m r := by
              rw [(sqrt_choose_pair (by omega : m + 1 ≤ n)).2]
          _ = b m * v m := by dsimp only [v]; ring
    rw [show Real.sqrt (n.choose j : ℝ) * (((n : ℝ) - 2 * r) * realEval n j r) =
      ((n : ℝ) - 2 * r) * v j by dsimp only [v]; ring, mul_add, hr1, hr2] at hmul
    exact hmul
  have hsum_id : ((n : ℝ) - 2 * r) * ∑ j ∈ Finset.range k, v j ^ 2 =
      2 * ∑ j ∈ Finset.range (k - 1), b j * v j * v (j + 1) := by
    have h1 : ((n : ℝ) - 2 * r) * ∑ j ∈ Finset.range k, v j ^ 2 =
        ∑ j ∈ Finset.range k, b j * v j * v (j + 1) +
          ∑ j ∈ Finset.range k, (if j = 0 then 0 else b (j - 1) * v (j - 1) * v j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      calc ((n : ℝ) - 2 * r) * v j ^ 2 = (((n : ℝ) - 2 * r) * v j) * v j := by ring
        _ = (b j * v (j + 1) + if j = 0 then 0 else b (j - 1) * v (j - 1)) * v j := by
            rw [hv_rec j (Finset.mem_range.mp hj)]
        _ = _ := by split_ifs <;> ring
    have hs1 : ∑ j ∈ Finset.range k, b j * v j * v (j + 1) =
        ∑ j ∈ Finset.range (k - 1), b j * v j * v (j + 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ,
        show k - 1 + 1 = k by omega, hvk]
      simp
    have hs2 : ∑ j ∈ Finset.range k, (if j = 0 then 0 else b (j - 1) * v (j - 1) * v j) =
        ∑ j ∈ Finset.range (k - 1), b j * v j * v (j + 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ']
      simp
    rw [h1, hs1, hs2, two_mul]
  let M : ℝ := Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))
  let w : ℕ → ℝ := fun m ↦ (2 * (k : ℝ) - (m : ℝ)) / (2 * (k : ℝ))
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hw0 : w 0 = 1 := by
    dsimp only [w]; rw [Nat.cast_zero, sub_zero, div_self (by linarith)]
  have htel : ∑ j ∈ Finset.range (k - 1), (w j * v j ^ 2 + (1 - w (j + 1)) * v (j + 1) ^ 2) ≤
      ∑ j ∈ Finset.range k, v j ^ 2 := by
    have hsplit :
        ∑ j ∈ Finset.range (k - 1), (w j * v j ^ 2 + (1 - w (j + 1)) * v (j + 1) ^ 2) =
          (∑ j ∈ Finset.range (k - 1), v (j + 1) ^ 2) +
            ∑ j ∈ Finset.range (k - 1), (w j * v j ^ 2 - w (j + 1) * v (j + 1) ^ 2) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have htel_eq :
        ∀ m : ℕ, ∑ j ∈ Finset.range m, (w j * v j ^ 2 - w (j + 1) * v (j + 1) ^ 2) =
          w 0 * v 0 ^ 2 - w m * v m ^ 2 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hsplit, htel_eq (k - 1), hw0, one_mul]
    have hV : ∑ j ∈ Finset.range k, v j ^ 2 =
        v 0 ^ 2 + ∑ j ∈ Finset.range (k - 1), v (j + 1) ^ 2 := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ']
      ring
    have hwnn : 0 ≤ w (k - 1) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : k - 1 ≤ 2 * k))) (by linarith)
    linarith [mul_nonneg hwnn (sq_nonneg (v (k - 1)))]
  have hbound : |(n : ℝ) - 2 * r| * ∑ j ∈ Finset.range k, v j ^ 2 ≤
      2 * M * ∑ j ∈ Finset.range k, v j ^ 2 := by
    calc |(n : ℝ) - 2 * r| * ∑ j ∈ Finset.range k, v j ^ 2
        = |((n : ℝ) - 2 * r) * ∑ j ∈ Finset.range k, v j ^ 2| := by rw [abs_mul, abs_of_pos hVpos]
      _ = 2 * |∑ j ∈ Finset.range (k - 1), b j * v j * v (j + 1)| := by
          rw [hsum_id, abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * ∑ j ∈ Finset.range (k - 1), |b j * v j * v (j + 1)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
      _ = ∑ j ∈ Finset.range (k - 1), 2 * b j * |v j| * |v (j + 1)| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
      _ ≤ ∑ j ∈ Finset.range (k - 1),
            2 * M * (w j * v j ^ 2 + (1 - w (j + 1)) * v (j + 1) ^ 2) :=
          Finset.sum_le_sum fun j hj ↦
            krasikov_term_bound hk hkn (lt_trans (Finset.mem_range.mp hj) (by omega))
              (v j) (v (j + 1))
      _ = 2 * M * ∑ j ∈ Finset.range (k - 1),
            (w j * v j ^ 2 + (1 - w (j + 1)) * v (j + 1) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * M * ∑ j ∈ Finset.range k, v j ^ 2 :=
          mul_le_mul_of_nonneg_left htel (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  exact le_of_mul_le_mul_right hbound hVpos

/-- **Krasikov's root interval (closed interval form)** for `1 ≤ k` and `2 * k ≤ n`. -/
theorem root_mem_krasikovInterval {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) {r : ℝ}
    (hr : realEval n k r = 0) :
    (n : ℝ) / 2 - Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) ≤ r ∧
      r ≤ (n : ℝ) / 2 + Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) := by
  have habs := abs_le.mp (abs_sub_two_mul_root_le hk hkn hr)
  constructor <;> linarith

/-- Krasikov's bound applied to every ordered root `strictMonoRoots n k hk i`. -/
theorem abs_sub_two_mul_strictMonoRoots_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n)
    (i : Fin k) :
    |(n : ℝ) - 2 * strictMonoRoots n k (by omega) i| ≤
      2 * Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) :=
  abs_sub_two_mul_root_le hk1 hkn (realEval_strictMonoRoots (by omega) i)

/-- Every ordered root `strictMonoRoots n k hk i` lies in Krasikov's interval
`[n / 2 - √(k(n - k)), n / 2 + √(k(n - k))]` when `1 ≤ k` and `2 * k ≤ n`. -/
theorem strictMonoRoots_mem_krasikovInterval {n k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n)
    (i : Fin k) :
    strictMonoRoots n k (by omega) i ∈
      Set.Icc ((n : ℝ) / 2 - Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))))
        ((n : ℝ) / 2 + Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) :=
  root_mem_krasikovInterval hk1 hkn (realEval_strictMonoRoots (by omega) i)

end KrasikovInterval

/-! ### Part 3: Positive and Sharpness Counterexample Witnesses -/

section ConcreteWitnesses

/-- Concrete positive witness at `(n, k) = (4, 2)`: `realPoly 4 2` has ordered simple roots
`1` and `3` in `(0, 4)` and inside Krasikov's interval `[2 - 2, 2 + 2]`. -/
theorem exists_krasikov_positive_witness_four_two :
    let hk : 2 ≤ 4 := by decide
    realEval 4 2 1 = 0 ∧
      realEval 4 2 3 = 0 ∧
      strictMonoRoots 4 2 hk ⟨0, by decide⟩ = 1 ∧
      strictMonoRoots 4 2 hk ⟨1, by decide⟩ = 3 ∧
      strictMonoRoots 4 2 hk ⟨0, by decide⟩ ∈ Set.Ioo (0 : ℝ) 4 ∧
      strictMonoRoots 4 2 hk ⟨1, by decide⟩ ∈ Set.Ioo (0 : ℝ) 4 ∧
      strictMonoRoots 4 2 hk ⟨0, by decide⟩ ∈
        Set.Icc ((4 : ℝ) / 2 - Real.sqrt ((2 : ℝ) * ((4 : ℝ) - (2 : ℝ))))
          ((4 : ℝ) / 2 + Real.sqrt ((2 : ℝ) * ((4 : ℝ) - (2 : ℝ)))) ∧
      strictMonoRoots 4 2 hk ⟨1, by decide⟩ ∈
        Set.Icc ((4 : ℝ) / 2 - Real.sqrt ((2 : ℝ) * ((4 : ℝ) - (2 : ℝ))))
          ((4 : ℝ) / 2 + Real.sqrt ((2 : ℝ) * ((4 : ℝ) - (2 : ℝ)))) := by
  have hk : 2 ≤ 4 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hr1 : realEval 4 2 1 = 0 := by
    simp only [realEval_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero, realBinom_def,
      Finset.prod_range_succ, Finset.prod_range_zero, hc42]; norm_num
  have hr3 : realEval 4 2 3 = 0 := by
    simp only [realEval_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero, realBinom_def,
      Finset.prod_range_succ, Finset.prod_range_zero, hc42]; norm_num
  have hmem : ∀ i : Fin 2, (![1, 3] : Fin 2 → ℝ) i ∈ (realPoly 4 2).roots.toFinset := by
    intro i; fin_cases i <;>
      rw [Multiset.mem_toFinset, mem_roots (realPoly_ne_zero hk), IsRoot.def, realPoly_eval]
    · exact hr1
    · exact hr3
  have hmono : StrictMono (![1, 3] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have huniq := Finset.orderEmbOfFin_unique (card_roots_toFinset_realPoly hk) hmem hmono
  exact ⟨hr1, hr3, (congrFun huniq ⟨0, by decide⟩).symm.trans (by simp),
    (congrFun huniq ⟨1, by decide⟩).symm.trans (by simp),
    strictMonoRoots_mem_Ioo hk ⟨0, by decide⟩, strictMonoRoots_mem_Ioo hk ⟨1, by decide⟩,
    strictMonoRoots_mem_krasikovInterval (by decide) (by decide) ⟨0, by decide⟩,
    strictMonoRoots_mem_krasikovInterval (by decide) (by decide) ⟨1, by decide⟩⟩

/-- **Sharpness counterexample for `2 * k ≤ n`**: at `(n, k) = (2, 2)`, both
`1 + 1 / Real.sqrt 2` and `1 - 1 / Real.sqrt 2` are roots of `realEval 2 2`, yet
`|(2 : ℝ) - 2 * (1 + 1 / Real.sqrt 2)| > 0 = 2 * Real.sqrt (2 * (2 - 2))`. -/
theorem exists_krasikov_sharpness_witness_two_two :
    let rPos : ℝ := 1 + 1 / Real.sqrt 2
    let rNeg : ℝ := 1 - 1 / Real.sqrt 2
    realEval 2 2 rPos = 0 ∧
      realEval 2 2 rNeg = 0 ∧
      2 * Real.sqrt ((2 : ℝ) * ((2 : ℝ) - (2 : ℝ))) < |(2 : ℝ) - 2 * rPos| ∧
      rPos ∉ Set.Icc ((2 : ℝ) / 2 - Real.sqrt ((2 : ℝ) * ((2 : ℝ) - (2 : ℝ))))
        ((2 : ℝ) / 2 + Real.sqrt ((2 : ℝ) * ((2 : ℝ) - (2 : ℝ)))) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc22 : Nat.choose 2 2 = 1 := by decide
  have heval : ∀ x : ℝ, realEval 2 2 x = 2 * (x - 1) ^ 2 - 1 := fun x ↦ by
    simp only [realEval_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero, realBinom_def,
      Finset.prod_range_succ, Finset.prod_range_zero, hc22]; norm_num; ring
  have hrPos : realEval 2 2 (1 + 1 / Real.sqrt 2) = 0 := by
    rw [heval, show 2 * ((1 + 1 / Real.sqrt 2) - 1) ^ 2 - 1 = 2 / Real.sqrt 2 ^ 2 - 1 by ring,
      hsq2]; norm_num
  have hrNeg : realEval 2 2 (1 - 1 / Real.sqrt 2) = 0 := by
    rw [heval, show 2 * ((1 - 1 / Real.sqrt 2) - 1) ^ 2 - 1 = 2 / Real.sqrt 2 ^ 2 - 1 by ring,
      hsq2]; norm_num
  have hbound : 2 * Real.sqrt ((2 : ℝ) * ((2 : ℝ) - (2 : ℝ))) <
      |(2 : ℝ) - 2 * (1 + 1 / Real.sqrt 2)| := by
    rw [show (2 : ℝ) - 2 * (1 + 1 / Real.sqrt 2) = -(2 / Real.sqrt 2) by ring,
      abs_neg, abs_of_pos (by positivity), sub_self, mul_zero, Real.sqrt_zero, mul_zero]
    positivity
  have hnotmem : (1 + 1 / Real.sqrt 2 : ℝ) ∉
      Set.Icc ((2 : ℝ) / 2 - Real.sqrt ((2 : ℝ) * ((2 : ℝ) - (2 : ℝ))))
        ((2 : ℝ) / 2 + Real.sqrt ((2 : ℝ) * ((2 : ℝ) - (2 : ℝ)))) := by
    rw [sub_self, mul_zero, Real.sqrt_zero, sub_zero, add_zero, Set.mem_Icc]
    intro h
    linarith [h.2, show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
  exact ⟨hrPos, hrNeg, hbound, hnotmem⟩

end ConcreteWitnesses

end Krawtchouk
