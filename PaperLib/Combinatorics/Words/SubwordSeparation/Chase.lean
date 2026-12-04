module

public import PaperLib.Combinatorics.Words.SubwordSeparation.Defs

import PaperLib.Combinatorics.Words.SubwordSeparation.AperiodicWindow
import PaperLib.Combinatorics.Words.SubwordSeparation.SparsePolynomialArc

/-!
# Chase's Quantitative Subword Arc-Separation Theorem and Corollaries

This module proves Zachary Chase's quantitative subword arc-separation theorem (Chase 2021,
Proposition 6.3) on Boolean words $x, y : \mathrm{Fin}\ n \to \mathrm{Bool}$ ($n \ge 2$) and
derives its binary-alphabet, ceiling-window, and unconditional unit-circle consequences:

1. **Chase's subword arc-separation theorem
   (`PaperLib.Tuple.chase_exists_subword_arc_lower_bound`)**:
   there exists an absolute constant $C > 0$ such that for every $n \ge 2$ and every pair of
   distinct words $x \ne y : \mathrm{Fin}\ n \to \mathrm{Bool}$ agreeing on all indices $i$ with
   $i + 1 < \lfloor 2 n^{1/5} \rfloor$, there exist a subword
   $w : \mathrm{Fin}\ \lfloor 2 n^{1/5} \rfloor \to \mathrm{Bool}$ and an angle $\theta \in
   \mathbb{R}$ with $|\theta| \le n^{-2/5}$ satisfying
   \[
     \exp\bigl(-C n^{1/5} (\log n)^5\bigr)
       \le \bigl|(P_{x, w}^{\mathbb{C}} - P_{y, w}^{\mathbb{C}})(e^{i\theta})\bigr|.
   \]
2. **Binary alphabet transport (`PaperLib.Tuple.chase_exists_subword_arc_lower_bound_card_two`)**:
   transfer of Chase's short-arc lower bound to any finite alphabet $\alpha$ of cardinality
   $|\alpha| = 2$ via `Fintype.equivOfCardEq` and `PaperLib.Tuple.comp_subwordIndicatorPoly`.
3. **Ceiling window length (`PaperLib.Tuple.chase_exists_subword_arc_lower_bound_ceil`,
   `PaperLib.Tuple.chase_exists_subword_arc_lower_bound_ceil_card_two`)**:
   extension to subwords of ceiling length $k = \lceil 2 n^{1/5} \rceil$ for $n \ge 3$ by choosing
   $n' = \lceil (k / 2)^5 \rceil \in [n, n^5]$ with $\lfloor 2 (n')^{1/5} \rfloor = k$, prepending
   $n' - n$ common bits via `Fin.append`, and applying
   `PaperLib.Tuple.subwordIndicatorPoly_append_sub`.
4. **Unconditional unit-circle separation
   (`PaperLib.Tuple.chase_exists_subword_unitCircle_lower_bound`,
   `PaperLib.Tuple.chase_exists_subword_unitCircle_lower_bound_card_two`,
   `PaperLib.Tuple.chase_exists_subword_circleSupNorm_lower_bound`,
   `PaperLib.Tuple.chase_exists_subword_unitCircle_lower_bound_ceil`)**:
   full removal of the prefix-agreement hypothesis on the unit circle
   $\mathrm{Metric.sphere}\ (0 : \mathbb{C})\ 1$ by combining Chase's short-arc lower bound (when
   the initial $(k - 1)$-prefixes agree) with Cauchy's peripheral coefficient bound
   `PaperLib.Tuple.exists_mem_Icc_one_le_norm_eval_subwordIndicatorPoly_sub` (when the initial
   $k$-windows disagree).

## Main declarations

* `PaperLib.Tuple.chase_exists_subword_arc_lower_bound`:
  Chase's subword arc-separation theorem at window length $\lfloor 2 n^{1/5} \rfloor$ ($n \ge 2$).
* `PaperLib.Tuple.chase_exists_subword_arc_lower_bound_card_two`:
  lift to arbitrary two-element alphabets (`Fintype.card α = 2`).
* `PaperLib.Tuple.chase_exists_subword_arc_lower_bound_ceil`,
  `PaperLib.Tuple.chase_exists_subword_arc_lower_bound_ceil_card_two`:
  ceiling window length $\lceil 2 n^{1/5} \rceil$ versions ($n \ge 3$).
* `PaperLib.Tuple.chase_exists_subword_unitCircle_lower_bound`,
  `PaperLib.Tuple.chase_exists_subword_unitCircle_lower_bound_card_two`,
  `PaperLib.Tuple.chase_exists_subword_circleSupNorm_lower_bound`,
  `PaperLib.Tuple.chase_exists_subword_unitCircle_lower_bound_ceil`:
  unconditional unit-circle separation bounds without prefix-agreement hypotheses.

## References

* P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Springer, 1995,
  doi:10.1007/978-1-4612-0793-1.
* P. Borwein, T. Erdélyi, and G. Kós, *Littlewood-Type Problems on [0,1]*,
  Proc. London Math. Soc. 79 (1999), 22–46, doi:10.1112/s0024611599011831.
* Z. Chase, *Separating words and trace reconstruction*,
  Proc. 53rd Annual ACM SIGACT Symposium on Theory of Computing (STOC), 2021, 21–31,
  doi:10.1145/3406325.3451118.
* N. Holden and R. Lyons, *Lower bounds for trace reconstruction*,
  Ann. Appl. Probab. 30 (2020), 503–525, doi:10.1214/19-aap1506.
* M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002,
  doi:10.1017/cbo9781107326019.
-/

public section

namespace PaperLib.Tuple

open _root_.Tuple

private lemma rpow_one_fifth_pow_five_aux {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 5 : ℝ)) ^ 5 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma two_le_floor_two_mul_rpow_one_fifth {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊ := by
  refine Nat.le_floor ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  norm_num
  linarith

private lemma floor_two_mul_rpow_one_fifth_le {n : ℕ} (hn : 2 ≤ n) :
    ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊ ≤ n := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h4 : (81 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    calc
      (81 : ℝ) = (3 : ℝ) ^ 4 := by norm_num
      _ ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) h3 4
  have hpow : (2 * (n : ℝ) ^ (1 / 5 : ℝ)) ^ 5 < ((n : ℝ) + 1) ^ 5 := by
    rw [mul_pow, rpow_one_fifth_pow_five_aux (by positivity)]
    have h25 : (2 : ℝ) ^ 5 = 32 := by norm_num
    have h5 : ((n : ℝ) + 1) ^ 5 = ((n : ℝ) + 1) ^ 4 * ((n : ℝ) + 1) := by ring
    nlinarith
  have hlt : 2 * (n : ℝ) ^ (1 / 5 : ℝ) < (n : ℝ) + 1 := by
    by_contra! hge
    exact hpow.not_ge (pow_le_pow_left₀ (by positivity) hge 5)
  exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hlt))

private lemma three_le_ceil_two_mul_rpow_one_fifth {n : ℕ} (hn : 2 ≤ n) :
    3 ≤ ⌈2 * (n : ℝ) ^ (1 / 5 : ℝ)⌉₊ := by
  refine Nat.lt_ceil.mpr ?_
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr : (1 : ℝ) < (n : ℝ) ^ (1 / 5 : ℝ) := Real.one_lt_rpow hn_gt (by norm_num)
  norm_num
  linarith

private lemma ceil_two_mul_rpow_one_fifth_le {n : ℕ} (hn : 3 ≤ n) :
    ⌈2 * (n : ℝ) ^ (1 / 5 : ℝ)⌉₊ ≤ n := by
  refine Nat.ceil_le.mpr ?_
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h4 : (81 : ℝ) ≤ (n : ℝ) ^ 4 := by
    calc
      (81 : ℝ) = (3 : ℝ) ^ 4 := by norm_num
      _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hn_real 4
  have hpow : (2 * (n : ℝ) ^ (1 / 5 : ℝ)) ^ 5 ≤ (n : ℝ) ^ 5 := by
    rw [mul_pow, rpow_one_fifth_pow_five_aux (by positivity)]
    have h25 : (2 : ℝ) ^ 5 = 32 := by norm_num
    have h5 : (n : ℝ) ^ 5 = (n : ℝ) ^ 4 * (n : ℝ) := by ring
    nlinarith
  by_contra! hgt
  have hpow_gt : (n : ℝ) ^ 5 < (2 * (n : ℝ) ^ (1 / 5 : ℝ)) ^ 5 :=
    pow_lt_pow_left₀ hgt (by positivity) (by decide)
  linarith

/-! ### Chase's Subword Arc-Separation Theorem -/

/-- **Chase's subword arc-separation theorem** (Chase 2021): there exists an absolute constant
`C > 0` such that for every `n ≥ 2` and every pair of distinct Boolean words
`x ≠ y : Fin n → Bool` agreeing on all indices `i` with `i.val + 1 < ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊`,
there exist a subword `w : Fin ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊ → Bool` and an angle `θ : ℝ` with
`|θ| ≤ n ^ (-2 / 5)` satisfying
`exp (-C * n ^ (1 / 5) * (log n) ^ 5) ≤ ‖(P_{x, w} - P_{y, w})(exp (θ * I))‖`. -/
theorem chase_exists_subword_arc_lower_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
      ∀ (x y : Fin n → Bool), x ≠ y →
      (∀ i : Fin n, i.val + 1 < ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊ → x i = y i) →
      ∃ (w : Fin ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊ → Bool) (θ : ℝ),
        |θ| ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) ∧
        Real.exp (-C * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤
          ‖(subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).eval
            (Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  obtain ⟨C, hC, hArc⟩ := PaperLib.Polynomial.exists_sparse_lowDegree_arc_lower_bound
  refine ⟨C, hC, fun {n} hn x y hxy hpref ↦ ?_⟩
  let k : ℕ := ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  have hk2 : 2 ≤ k := two_le_floor_two_mul_rpow_one_fifth (by omega)
  have hk_le : k ≤ n := floor_two_mul_rpow_one_fifth_le hn
  obtain ⟨w, Q, σ, d, hσ, hd, hd_lt, hdeg, hQ0, hsparse, hcoeff, hnorm_eq⟩ :=
    exists_subword_sparse_poly_of_prefix_eq hk2 hk_le hxy hpref
  let σ_nat : ℕ := if σ = 0 then 0 else 1
  have hσ_nat : σ_nat = 0 ∨ σ_nat = 1 := by dsimp [σ_nat]; split_ifs <;> simp
  have hσ_cast : (σ_nat : ℂ) = σ := by rcases hσ with rfl | rfl <;> simp [σ_nat]
  have hsparse' :
      ∀ j : ℕ, 1 ≤ j → j < k / 2 + 1 → Q.coeff j = if j = d then -(σ_nat : ℂ) else 0 := by
    simpa only [hσ_cast] using hsparse
  have hL : (n : ℝ) ^ (1 / 5 : ℝ) ≤ ((k / 2 + 1 : ℕ) : ℝ) := by
    have h2L : k + 1 ≤ 2 * (k / 2 + 1) := by omega
    have h2L_real : (k : ℝ) + 1 ≤ 2 * ((k / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast h2L
    have hfloor_lt : 2 * (n : ℝ) ^ (1 / 5 : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hd_le : (d : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    have h2d : 2 * d ≤ k := by omega
    have h2d_real : 2 * (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2d
    have hfloor_le : (k : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
    linarith
  obtain ⟨θ, hθ_abs, hQ_ge⟩ := hArc hn hL hd hd_lt hd_le hσ_nat Q hdeg hQ0 hsparse' hcoeff
  exact ⟨w, θ, hθ_abs, by rwa [hnorm_eq θ]⟩

/-! ### Two-Element Alphabet Lift, Ceiling Window Length, and Unit-Circle Corollaries -/

/-- Binary-alphabet lift of `PaperLib.Tuple.chase_exists_subword_arc_lower_bound` to any finite
type `α` of cardinality `2`. -/
theorem chase_exists_subword_arc_lower_bound_card_two {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
      ∀ (x y : Fin n → α), x ≠ y →
      (∀ i : Fin n, i.val + 1 < ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊ → x i = y i) →
      ∃ (w : Fin ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊ → α) (θ : ℝ),
        |θ| ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) ∧
        Real.exp (-C * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤
          ‖(subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).eval
            (Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  obtain ⟨C, hC, hChase⟩ := chase_exists_subword_arc_lower_bound
  let e : α ≃ Bool := Fintype.equivOfCardEq (by simpa using hα)
  refine ⟨C, hC, fun {n} hn x y hxy hpref ↦ ?_⟩
  have hxy' : e ∘ x ≠ e ∘ y := fun heq ↦
    hxy (funext fun i ↦ e.injective (congr_fun heq i))
  have hpref' : ∀ i : Fin n, i.val + 1 < ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊ → (e ∘ x) i = (e ∘ y) i :=
    fun i hi ↦ congrArg e (hpref i hi)
  obtain ⟨w', θ, hθ, hnorm⟩ := hChase hn (e ∘ x) (e ∘ y) hxy' hpref'
  let w : Fin ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊ → α := e.symm ∘ w'
  have hew : e ∘ w = w' := funext fun r ↦ e.apply_symm_apply (w' r)
  rw [← hew, comp_subwordIndicatorPoly ℂ e.injective x w,
    comp_subwordIndicatorPoly ℂ e.injective y w] at hnorm
  exact ⟨w, θ, hθ, hnorm⟩

private lemma ceil_window_padding_bounds {n : ℕ} (hn : 3 ≤ n) :
    let k := ⌈2 * (n : ℝ) ^ (1 / 5 : ℝ)⌉₊
    let n' := ⌈((k : ℝ) / 2) ^ 5⌉₊
    n ≤ n' ∧
      ⌊2 * (n' : ℝ) ^ (1 / 5 : ℝ)⌋₊ = k ∧
      (n' : ℝ) ^ (-(2 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) ∧
      (n' : ℝ) ^ (1 / 5 : ℝ) * Real.log (n' : ℝ) ^ 5 ≤
        6250 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5 := by
  intro k n'
  have hk3 : 3 ≤ k := three_le_ceil_two_mul_rpow_one_fifth (by omega : 2 ≤ n)
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n_le_k : 2 * (n : ℝ) ^ (1 / 5 : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hn15_le : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (k : ℝ) / 2 := by linarith
  have hn_le_k5 : (n : ℝ) ≤ ((k : ℝ) / 2) ^ 5 := by
    calc
      (n : ℝ) = ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 5 := (rpow_one_fifth_pow_five_aux (by positivity)).symm
      _ ≤ ((k : ℝ) / 2) ^ 5 := pow_le_pow_left₀ (by positivity) hn15_le 5
  have hn'_ge_k5 : ((k : ℝ) / 2) ^ 5 ≤ (n' : ℝ) := Nat.le_ceil _
  have hn_le_n' : n ≤ n' := by exact_mod_cast hn_le_k5.trans hn'_ge_k5
  have hk_le_2n' : (k : ℝ) ≤ 2 * (n' : ℝ) ^ (1 / 5 : ℝ) := by
    by_contra! hlt
    have hlt' : (n' : ℝ) ^ (1 / 5 : ℝ) < (k : ℝ) / 2 := by linarith
    have hpow : (n' : ℝ) < ((k : ℝ) / 2) ^ 5 := by
      calc
        (n' : ℝ) = ((n' : ℝ) ^ (1 / 5 : ℝ)) ^ 5 :=
          (rpow_one_fifth_pow_five_aux (by positivity)).symm
        _ < ((k : ℝ) / 2) ^ 5 := pow_lt_pow_left₀ hlt' (by positivity) (by decide)
    linarith
  have hn'_lt_k1 : 2 * (n' : ℝ) ^ (1 / 5 : ℝ) < (k : ℝ) + 1 := by
    have hceil_lt : (n' : ℝ) < ((k : ℝ) / 2) ^ 5 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hk_gap : ((k : ℝ) / 2) ^ 5 + 1 ≤ (((k : ℝ) + 1) / 2) ^ 5 := by
      have hk4 : 0 ≤ (k : ℝ) ^ 4 := by positivity
      have hk3_pos : 0 ≤ (k : ℝ) ^ 3 := by positivity
      have hexp : (((k : ℝ) + 1) / 2) ^ 5 - (((k : ℝ) / 2) ^ 5 + 1) =
          (5 * (k : ℝ) ^ 4 + 10 * (k : ℝ) ^ 3 + 10 * (k : ℝ) ^ 2 + 5 * (k : ℝ) - 31) / 32 := by
        ring
      nlinarith
    have hn'_lt : (n' : ℝ) < (((k : ℝ) + 1) / 2) ^ 5 := hceil_lt.trans_le hk_gap
    by_contra! hge
    have hge' : ((k : ℝ) + 1) / 2 ≤ (n' : ℝ) ^ (1 / 5 : ℝ) := by linarith
    have hpow : (((k : ℝ) + 1) / 2) ^ 5 ≤ (n' : ℝ) := by
      calc
        (((k : ℝ) + 1) / 2) ^ 5 ≤ ((n' : ℝ) ^ (1 / 5 : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) hge' 5
        _ = (n' : ℝ) := rpow_one_fifth_pow_five_aux (by positivity)
    linarith
  have hfloor : ⌊2 * (n' : ℝ) ^ (1 / 5 : ℝ)⌋₊ = k :=
    le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hn'_lt_k1)))
      (Nat.le_floor hk_le_2n')
  have harc : (n' : ℝ) ^ (-(2 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hn_le_n') (by norm_num)
  have hn'_rpow_le : (n' : ℝ) ^ (1 / 5 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 5 : ℝ) := by
    have hk_lt : (k : ℝ) < 2 * (n : ℝ) ^ (1 / 5 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hn15_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have hn'_le_n5 : (n' : ℝ) ≤ (n : ℝ) ^ 5 := by
    have hn'_le_32n : (n' : ℝ) ≤ 32 * (n : ℝ) := by
      calc
        (n' : ℝ) = ((n' : ℝ) ^ (1 / 5 : ℝ)) ^ 5 :=
          (rpow_one_fifth_pow_five_aux (by positivity)).symm
        _ ≤ (2 * (n : ℝ) ^ (1 / 5 : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) hn'_rpow_le 5
        _ = 32 * (n : ℝ) := by
          rw [mul_pow, rpow_one_fifth_pow_five_aux (by positivity)]
          norm_num
    have h81 : (81 : ℝ) ≤ (n : ℝ) ^ 4 := by
      calc
        (81 : ℝ) = (3 : ℝ) ^ 4 := by norm_num
        _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hn_real 4
    have h5 : (n : ℝ) ^ 5 = (n : ℝ) ^ 4 * (n : ℝ) := by ring
    nlinarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog_n'_nonneg : 0 ≤ Real.log (n' : ℝ) :=
    Real.log_nonneg (by linarith [hn_le_k5.trans hn'_ge_k5])
  have hlog_le : Real.log (n' : ℝ) ≤ 5 * Real.log (n : ℝ) := by
    calc
      Real.log (n' : ℝ) ≤ Real.log ((n : ℝ) ^ 5) :=
        Real.log_le_log (by linarith [hn_le_k5.trans hn'_ge_k5]) hn'_le_n5
      _ = 5 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog5_le : Real.log (n' : ℝ) ^ 5 ≤ 3125 * Real.log (n : ℝ) ^ 5 := by
    calc
      Real.log (n' : ℝ) ^ 5 ≤ (5 * Real.log (n : ℝ)) ^ 5 :=
        pow_le_pow_left₀ hlog_n'_nonneg hlog_le 5
      _ = 3125 * Real.log (n : ℝ) ^ 5 := by ring
  have hprod_le :
      (n' : ℝ) ^ (1 / 5 : ℝ) * Real.log (n' : ℝ) ^ 5 ≤
        6250 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5 := by
    calc
      (n' : ℝ) ^ (1 / 5 : ℝ) * Real.log (n' : ℝ) ^ 5
        ≤ (2 * (n : ℝ) ^ (1 / 5 : ℝ)) * (3125 * Real.log (n : ℝ) ^ 5) :=
          mul_le_mul hn'_rpow_le hlog5_le (pow_nonneg hlog_n'_nonneg 5) (by positivity)
      _ = 6250 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5 := by ring
  exact ⟨hn_le_n', hfloor, harc, hprod_le⟩

/-- Ceiling window-length corollary of Chase's theorem: there exists an absolute constant `C > 0`
such that for every `n ≥ 3` and distinct words `x ≠ y : Fin n → Bool` agreeing on all indices `i`
with `i.val + 1 < ⌈2 * (n : ℝ) ^ (1 / 5 : ℝ)⌉₊`, there exist a subword
`w : Fin ⌈2 * (n : ℝ) ^ (1 / 5 : ℝ)⌉₊ → Bool` and `θ : ℝ` with `|θ| ≤ n ^ (-2 / 5)` satisfying
`exp (-C * n ^ (1 / 5) * (log n) ^ 5) ≤ ‖(P_{x, w} - P_{y, w})(exp (θ * I))‖`. -/
theorem chase_exists_subword_arc_lower_bound_ceil :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃n : ℕ⦄, 3 ≤ n →
      ∀ (x y : Fin n → Bool), x ≠ y →
      (∀ i : Fin n, i.val + 1 < ⌈2 * (n : ℝ) ^ (1 / 5 : ℝ)⌉₊ → x i = y i) →
      ∃ (w : Fin ⌈2 * (n : ℝ) ^ (1 / 5 : ℝ)⌉₊ → Bool) (θ : ℝ),
        |θ| ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) ∧
        Real.exp (-C * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤
          ‖(subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).eval
            (Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  obtain ⟨C, hC, hChase⟩ := chase_exists_subword_arc_lower_bound
  refine ⟨6250 * C, by positivity, fun {n} hn x y hxy hpref ↦ ?_⟩
  let k : ℕ := ⌈2 * (n : ℝ) ^ (1 / 5 : ℝ)⌉₊
  let n' : ℕ := ⌈((k : ℝ) / 2) ^ 5⌉₊
  obtain ⟨hn_le_n', hfloor, harc, hprod_le⟩ := ceil_window_padding_bounds hn
  let m : ℕ := n' - n
  have hmn : m + n = n' := Nat.sub_add_cancel hn_le_n'
  let u : Fin m → Bool := fun _ ↦ false
  let x' : Fin (m + n) → Bool := Fin.append u x
  let y' : Fin (m + n) → Bool := Fin.append u y
  have hmn2 : 2 ≤ m + n := by omega
  have hx'y' : x' ≠ y' := by
    intro heq
    apply hxy
    ext i
    have hi := congr_fun heq (Fin.natAdd m i)
    simpa [x', y', Fin.append_right] using hi
  have hfloor_mn : ⌊2 * ((m + n : ℕ) : ℝ) ^ (1 / 5 : ℝ)⌋₊ = k := by
    rw [hmn]
    exact hfloor
  have hpref_mn :
      ∀ i : Fin (m + n), i.val + 1 < ⌊2 * ((m + n : ℕ) : ℝ) ^ (1 / 5 : ℝ)⌋₊ → x' i = y' i := by
    intro i hi
    rw [hfloor_mn] at hi
    by_cases hlt : i.val < m
    · have heq : i = Fin.castAdd n ⟨i.val, hlt⟩ := by ext; simp
      dsimp only [x', y']
      rw [heq, Fin.append_left, Fin.append_left]
    · have heq : i = Fin.natAdd m ⟨i.val - m, by omega⟩ := by
        ext
        simp only [Fin.val_natAdd]
        omega
      dsimp only [x', y']
      rw [heq, Fin.append_right, Fin.append_right]
      exact hpref ⟨i.val - m, by omega⟩ (by dsimp; omega)
  obtain ⟨w₀, θ, hθ, hnorm⟩ := hChase hmn2 x' y' hx'y' hpref_mn
  let w : Fin k → Bool := w₀ ∘ Fin.cast hfloor_mn.symm
  have hw₀ : w ∘ Fin.cast hfloor_mn = w₀ := by
    ext r
    simp [w]
  rw [← hw₀, subwordIndicatorPoly_comp_cast ℂ hfloor_mn x' w,
    subwordIndicatorPoly_comp_cast ℂ hfloor_mn y' w] at hnorm
  have hshift := subwordIndicatorPoly_append_sub ℂ u hpref w
  have hnorm_eq :
      ‖(subwordIndicatorPoly ℂ x' w - subwordIndicatorPoly ℂ y' w).eval
          (Complex.exp ((θ : ℂ) * Complex.I))‖ =
        ‖(subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).eval
          (Complex.exp ((θ : ℂ) * Complex.I))‖ := by
    dsimp [x', y']
    rw [hshift, Polynomial.eval_mul, ← Polynomial.monomial_one_right_eq_X_pow,
      Polynomial.eval_monomial, one_mul, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I,
      one_pow, one_mul]
  rw [hnorm_eq] at hnorm
  have hθ_le : |θ| ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) := by
    calc
      |θ| ≤ ((m + n : ℕ) : ℝ) ^ (-(2 / 5 : ℝ)) := hθ
      _ = (n' : ℝ) ^ (-(2 / 5 : ℝ)) := by rw [hmn]
      _ ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) := harc
  have hexp_le :
      Real.exp (-(6250 * C) * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤
        Real.exp (-C * ((m + n : ℕ) : ℝ) ^ (1 / 5 : ℝ) * Real.log ((m + n : ℕ) : ℝ) ^ 5) := by
    rw [hmn]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hprod_le hC.le
    linarith
  exact ⟨w, θ, hθ_le, hexp_le.trans hnorm⟩

/-- Binary-alphabet lift of `PaperLib.Tuple.chase_exists_subword_arc_lower_bound_ceil` to any
finite type `α` of cardinality `2`. -/
theorem chase_exists_subword_arc_lower_bound_ceil_card_two {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃n : ℕ⦄, 3 ≤ n →
      ∀ (x y : Fin n → α), x ≠ y →
      (∀ i : Fin n, i.val + 1 < ⌈2 * (n : ℝ) ^ (1 / 5 : ℝ)⌉₊ → x i = y i) →
      ∃ (w : Fin ⌈2 * (n : ℝ) ^ (1 / 5 : ℝ)⌉₊ → α) (θ : ℝ),
        |θ| ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) ∧
        Real.exp (-C * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤
          ‖(subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).eval
            (Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  obtain ⟨C, hC, hCeil⟩ := chase_exists_subword_arc_lower_bound_ceil
  let e : α ≃ Bool := Fintype.equivOfCardEq (by simpa using hα)
  refine ⟨C, hC, fun {n} hn x y hxy hpref ↦ ?_⟩
  have hxy' : e ∘ x ≠ e ∘ y := fun heq ↦
    hxy (funext fun i ↦ e.injective (congr_fun heq i))
  have hpref' : ∀ i : Fin n, i.val + 1 < ⌈2 * (n : ℝ) ^ (1 / 5 : ℝ)⌉₊ → (e ∘ x) i = (e ∘ y) i :=
    fun i hi ↦ congrArg e (hpref i hi)
  obtain ⟨w', θ, hθ, hnorm⟩ := hCeil hn (e ∘ x) (e ∘ y) hxy' hpref'
  let w : Fin ⌈2 * (n : ℝ) ^ (1 / 5 : ℝ)⌉₊ → α := e.symm ∘ w'
  have hew : e ∘ w = w' := funext fun r ↦ e.apply_symm_apply (w' r)
  rw [← hew, comp_subwordIndicatorPoly ℂ e.injective x w,
    comp_subwordIndicatorPoly ℂ e.injective y w] at hnorm
  exact ⟨w, θ, hθ, hnorm⟩

/-- Unconditional unit-circle corollary of Chase's theorem: there exists an absolute constant
`C > 0` such that for every `n ≥ 2` and **all** distinct Boolean words `x ≠ y : Fin n → Bool`
(with no prefix-agreement restriction), there exist `w : Fin ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊ → Bool`
and `z₀ ∈ Metric.sphere (0 : ℂ) 1` satisfying
`exp (-C * n ^ (1 / 5) * (log n) ^ 5) ≤ ‖(P_{x, w} - P_{y, w})(z₀)‖`. -/
theorem chase_exists_subword_unitCircle_lower_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
      ∀ (x y : Fin n → Bool), x ≠ y →
      ∃ (w : Fin ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊ → Bool) (z₀ : ℂ),
        z₀ ∈ Metric.sphere (0 : ℂ) 1 ∧
        Real.exp (-C * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤
          ‖(subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).eval z₀‖ := by
  obtain ⟨C, hC, hChase⟩ := chase_exists_subword_arc_lower_bound
  refine ⟨C, hC, fun {n} hn x y hxy ↦ ?_⟩
  let k : ℕ := ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  have hk_le : k ≤ n := floor_two_mul_rpow_one_fifth_le hn
  by_cases hpref : ∀ i : Fin n, i.val + 1 < k → x i = y i
  · obtain ⟨w, θ, _, hnorm⟩ := hChase hn x y hxy hpref
    refine ⟨w, Complex.exp ((θ : ℂ) * Complex.I), ?_, hnorm⟩
    rw [mem_sphere_zero_iff_norm]
    exact Complex.norm_exp_ofReal_mul_I θ
  · push Not at hpref
    obtain ⟨i, hi, hne⟩ := hpref
    have h0_ne : subwordAt x k ⟨0, by omega⟩ ≠ subwordAt y k ⟨0, by omega⟩ := by
      intro heq
      have hr := congr_fun heq ⟨i.val, by omega⟩
      simp only [subwordAt_apply, zero_add] at hr
      exact hne hr
    obtain ⟨θ, _, h1⟩ := exists_mem_Icc_one_le_norm_eval_subwordIndicatorPoly_sub hk_le h0_ne
    refine ⟨subwordAt x k ⟨0, by omega⟩, Complex.exp ((θ : ℂ) * Complex.I), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      exact Complex.norm_exp_ofReal_mul_I θ
    · have hexp_le_one : Real.exp (-C * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
        have hprod : 0 ≤ C * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5 := by positivity
        linarith
      exact hexp_le_one.trans h1

/-- Binary-alphabet lift of `PaperLib.Tuple.chase_exists_subword_unitCircle_lower_bound` to any
finite type `α` of cardinality `2`. -/
theorem chase_exists_subword_unitCircle_lower_bound_card_two {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
      ∀ (x y : Fin n → α), x ≠ y →
      ∃ (w : Fin ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊ → α) (z₀ : ℂ),
        z₀ ∈ Metric.sphere (0 : ℂ) 1 ∧
        Real.exp (-C * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤
          ‖(subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).eval z₀‖ := by
  obtain ⟨C, hC, hUnit⟩ := chase_exists_subword_unitCircle_lower_bound
  let e : α ≃ Bool := Fintype.equivOfCardEq (by simpa using hα)
  refine ⟨C, hC, fun {n} hn x y hxy ↦ ?_⟩
  have hxy' : e ∘ x ≠ e ∘ y := fun heq ↦
    hxy (funext fun i ↦ e.injective (congr_fun heq i))
  obtain ⟨w', z₀, hz₀, hnorm⟩ := hUnit hn (e ∘ x) (e ∘ y) hxy'
  let w : Fin ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊ → α := e.symm ∘ w'
  have hew : e ∘ w = w' := funext fun r ↦ e.apply_symm_apply (w' r)
  rw [← hew, comp_subwordIndicatorPoly ℂ e.injective x w,
    comp_subwordIndicatorPoly ℂ e.injective y w] at hnorm
  exact ⟨w, z₀, hz₀, hnorm⟩

/-- `Polynomial.circleSupNorm` formulation of Chase's unconditional unit-circle lower bound. -/
theorem chase_exists_subword_circleSupNorm_lower_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
      ∀ (x y : Fin n → Bool), x ≠ y →
      ∃ w : Fin ⌊2 * (n : ℝ) ^ (1 / 5 : ℝ)⌋₊ → Bool,
        Real.exp (-C * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤
          (subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).circleSupNorm := by
  obtain ⟨C, hC, hUnit⟩ := chase_exists_subword_unitCircle_lower_bound
  refine ⟨C, hC, fun {n} hn x y hxy ↦ ?_⟩
  obtain ⟨w, z₀, hz₀, hnorm⟩ := hUnit hn x y hxy
  exact ⟨w, hnorm.trans (Polynomial.norm_eval_le_circleSupNorm hz₀)⟩

/-- Unconditional unit-circle separation at ceiling window length `⌈2 * (n : ℝ) ^ (1 / 5 : ℝ)⌉₊`
for `n ≥ 3` and all distinct Boolean words `x ≠ y : Fin n → Bool`. -/
theorem chase_exists_subword_unitCircle_lower_bound_ceil :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃n : ℕ⦄, 3 ≤ n →
      ∀ (x y : Fin n → Bool), x ≠ y →
      ∃ (w : Fin ⌈2 * (n : ℝ) ^ (1 / 5 : ℝ)⌉₊ → Bool) (z₀ : ℂ),
        z₀ ∈ Metric.sphere (0 : ℂ) 1 ∧
        Real.exp (-C * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤
          ‖(subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).eval z₀‖ := by
  obtain ⟨C, hC, hCeil⟩ := chase_exists_subword_arc_lower_bound_ceil
  refine ⟨C, hC, fun {n} hn x y hxy ↦ ?_⟩
  let k : ℕ := ⌈2 * (n : ℝ) ^ (1 / 5 : ℝ)⌉₊
  have hk_le : k ≤ n := ceil_two_mul_rpow_one_fifth_le hn
  by_cases hpref : ∀ i : Fin n, i.val + 1 < k → x i = y i
  · obtain ⟨w, θ, _, hnorm⟩ := hCeil hn x y hxy hpref
    refine ⟨w, Complex.exp ((θ : ℂ) * Complex.I), ?_, hnorm⟩
    rw [mem_sphere_zero_iff_norm]
    exact Complex.norm_exp_ofReal_mul_I θ
  · push Not at hpref
    obtain ⟨i, hi, hne⟩ := hpref
    have h0_ne : subwordAt x k ⟨0, by omega⟩ ≠ subwordAt y k ⟨0, by omega⟩ := by
      intro heq
      have hr := congr_fun heq ⟨i.val, by omega⟩
      simp only [subwordAt_apply, zero_add] at hr
      exact hne hr
    obtain ⟨θ, _, h1⟩ := exists_mem_Icc_one_le_norm_eval_subwordIndicatorPoly_sub hk_le h0_ne
    refine ⟨subwordAt x k ⟨0, by omega⟩, Complex.exp ((θ : ℂ) * Complex.I), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      exact Complex.norm_exp_ofReal_mul_I θ
    · have hexp_le_one : Real.exp (-C * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
        have hprod : 0 ≤ C * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5 := by positivity
        linarith
      exact hexp_le_one.trans h1

end PaperLib.Tuple
