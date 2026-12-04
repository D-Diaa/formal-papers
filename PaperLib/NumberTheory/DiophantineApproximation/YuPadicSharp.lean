module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicLogarithms
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.NumberField.ResidueDegree

import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sharp $p$-Adic Valuation Bounds of Kunrui Yu

This module registers the sharp 2007 $p$-adic valuation bound of Kunrui Yu (*Forum Math.* **19**,
187–280, p. 190) as a canonical `PaperLib` megatheorem, alongside its modified logarithmic height
and structural constant API, unconditional rational base cases ($n = 1, p = 2$ and $n = 2, p = 3$)
and hypothesis-sharpness counterexamples (vanishing $\Lambda = 0$ at $(2, 4)$, unbounded $p$-adic
order without $\log B$, and the $B = 1$ threshold counterexample refuting $1 \le B$ in place of
$3 \le B$) proved under standard Lean axioms, and `@[megatheorem_corollary]` consequences using
`TauCeti.rationalPrimeBelow` and normalized $\mathfrak{P}$-adic logarithms.

## Main definitions

* `PaperLib.NumberField.yuSharpHeight`: Kunrui Yu's sharp modified logarithmic height
  $h^\star_D(\alpha) = \max\bigl(h(\alpha), \frac{1}{16 e^2 D^2}\bigr)$.
* `PaperLib.NumberField.yuSharpConst`: Kunrui Yu's sharp structural constant
  $C^\star_{\mathrm{Yu}}(n, D, e, f, p) =
  (16 e D)^{2n+2} n^{3/2} \log(2 n D) \log(2 D) e^n \frac{p^f}{(f \log p)^2}$.
* `PaperLib.NumberField.SatisfiesYuSharpBound`: predicate asserting
  $\mathrm{ord}_{\mathfrak{P}}(\prod_j \alpha_j^{b_j} - 1) <
  n\, C^\star_{\mathrm{Yu}}(n, [L:\mathbb{Q}], e, f, p)\, (\log B)\, \prod_j h^\star_D(\alpha_j)$.

## Main results

* `PaperLib.NumberField.yuSharpHeight_def`,
  `PaperLib.NumberField.inv_sixteen_exp_sq_finrank_sq_le_yuSharpHeight`,
  `PaperLib.NumberField.yuSharpHeight_pos`, `PaperLib.NumberField.yuSharpConst_def`,
  `PaperLib.NumberField.yuSharpConst_zero_left`, `PaperLib.NumberField.yuSharpConst_zero_degree`,
  `PaperLib.NumberField.yuSharpConst_pos`, `PaperLib.NumberField.satisfiesYuSharpBound_iff`:
  defining equations, boundary evaluations, and strict positivity lemmas under standard Lean axioms.
* `PaperLib.NumberField.yu_padicLogarithms_sharp_bound_rat_two_three`,
  `PaperLib.NumberField.yu_padicLogarithms_sharp_bound_rat_three_two_five`,
  `PaperLib.NumberField.yuSharpBound_counterexample_B_eq_one`,
  `PaperLib.NumberField.exists_yuSharpBound_prod_zpow_sub_one_eq_zero`,
  `PaperLib.NumberField.exists_padicOrder_one_add_prime_gt`: unconditional base cases and
  hypothesis-sharpness counterexamples under standard Lean axioms.
* `PaperLib.NumberField.yu_padicLogarithms_sharp_bound`: canonical `megatheorem` asserting Kunrui
  Yu's sharp $p$-adic valuation upper bound over arbitrary number fields $L$ and height-one primes
  $\mathfrak{P}$.
* `PaperLib.NumberField.yu_padicLogarithms_sharp_bound_rationalPrimeBelow`,
  `PaperLib.NumberField.yu_padicLogarithms_sharp_bound_yuMaxExponent`,
  `PaperLib.NumberField.inertiaDeg_mul_log_mul_padicOrder_lt_of_yuSharp`: `@[megatheorem_corollary]`
  consequences.

## References

* K. Yu, *$p$-adic logarithmic forms and group varieties III*, Forum Math. **19** (2007),
  187–280, `doi:10.1515/forum.2007.009`.
* K. Yu, *$p$-adic logarithmic forms and group varieties II*, Acta Arith. **89** (1999),
  337–378, `doi:10.4064/aa-89-4-337-378`.
* A. Baker and G. Wüstholz, *Logarithmic Forms and Diophantine Geometry*, New Mathematical
  Monographs **9**, Cambridge University Press, 2007, ISBN `978-0-521-88268-2`,
  `doi:10.1017/cbo9780511542862`.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften, Springer, Berlin, 2000, `doi:10.1007/978-3-662-11569-5`.
* T. N. Shorey and R. Tijdeman, *Exponential Diophantine Equations*, Cambridge University Press,
  1986, `doi:10.1017/cbo9780511566042`.
-/

public section

namespace PaperLib.NumberField

open IsDedekindDomain _root_.NumberField

/-! ### Sharp Kunrui Yu Heights and Constants (under standard Lean axioms) -/

/-- Kunrui Yu's sharp modified logarithmic height at degree `D`:
$h^\star_D(\alpha) = \max\bigl(h(\alpha), \frac{1}{16 e^2 D^2}\bigr)$. -/
noncomputable def yuSharpHeight {L : Type*} [Field L] [CharZero L] (D : ℕ) (α : L) : ℝ :=
  max (absLogHeight₁ α) (1 / (16 * Real.exp 1 ^ 2 * (D : ℝ) ^ 2))

/-- Defining formula for `PaperLib.NumberField.yuSharpHeight`. -/
theorem yuSharpHeight_def {L : Type*} [Field L] [CharZero L] (D : ℕ) (α : L) :
    yuSharpHeight D α = max (absLogHeight₁ α) (1 / (16 * Real.exp 1 ^ 2 * (D : ℝ) ^ 2)) :=
  (rfl)

/-- Lower bound $\frac{1}{16 e^2 D^2} \le h^\star_D(\alpha)$. -/
theorem inv_sixteen_exp_sq_finrank_sq_le_yuSharpHeight {L : Type*} [Field L] [CharZero L]
    (D : ℕ) (α : L) :
    1 / (16 * Real.exp 1 ^ 2 * (D : ℝ) ^ 2) ≤ yuSharpHeight D α :=
  le_max_right _ _

/-- Strict positivity of `PaperLib.NumberField.yuSharpHeight` for `1 ≤ D`. -/
theorem yuSharpHeight_pos {L : Type*} [Field L] [CharZero L] {D : ℕ} (hD : 1 ≤ D) (α : L) :
    0 < yuSharpHeight D α := by
  have _ : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hbase : 0 < 1 / (16 * Real.exp 1 ^ 2 * (D : ℝ) ^ 2) := by positivity [Real.exp_pos 1]
  exact hbase.trans_le (inv_sixteen_exp_sq_finrank_sq_le_yuSharpHeight D α)

/-- Kunrui Yu's sharp $p$-adic structural constant:
$C^\star_{\mathrm{Yu}}(n, D, e, f, p) =
(16 e D)^{2 n + 2} n^{3/2} \log(2 n D) \log(2 D) e^n \frac{p^f}{(f \log p)^2}$. -/
noncomputable def yuSharpConst (n D e f p : ℕ) : ℝ :=
  (16 * Real.exp 1 * (D : ℝ)) ^ (2 * n + 2) * (n : ℝ) ^ ((3 : ℝ) / 2) *
    Real.log (2 * (n : ℝ) * (D : ℝ)) * Real.log (2 * (D : ℝ)) * (e : ℝ) ^ n *
    ((p : ℝ) ^ f / ((f : ℝ) * Real.log (p : ℝ)) ^ 2)

/-- Defining formula for `PaperLib.NumberField.yuSharpConst`. -/
theorem yuSharpConst_def (n D e f p : ℕ) :
    yuSharpConst n D e f p =
      (16 * Real.exp 1 * (D : ℝ)) ^ (2 * n + 2) * (n : ℝ) ^ ((3 : ℝ) / 2) *
        Real.log (2 * (n : ℝ) * (D : ℝ)) * Real.log (2 * (D : ℝ)) * (e : ℝ) ^ n *
        ((p : ℝ) ^ f / ((f : ℝ) * Real.log (p : ℝ)) ^ 2) :=
  (rfl)

/-- At `n = 0`, `PaperLib.NumberField.yuSharpConst 0 D e f p` vanishes. -/
@[simp, grind =]
theorem yuSharpConst_zero_left (D e f p : ℕ) : yuSharpConst 0 D e f p = 0 := by
  rw [yuSharpConst_def, Nat.cast_zero, Real.zero_rpow (by norm_num)]
  simp

/-- At `D = 0`, `PaperLib.NumberField.yuSharpConst n 0 e f p` vanishes. -/
@[simp, grind =]
theorem yuSharpConst_zero_degree (n e f p : ℕ) : yuSharpConst n 0 e f p = 0 := by
  simp [yuSharpConst_def]

/-- Strict positivity of `PaperLib.NumberField.yuSharpConst` for
`1 ≤ n, 1 ≤ D, 1 ≤ e, 1 ≤ f, 2 ≤ p`. -/
theorem yuSharpConst_pos {n D e f p : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hp : 2 ≤ p) :
    0 < yuSharpConst n D e f p := by
  rw [yuSharpConst_def]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have _ : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have _ : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog2nD : 0 < Real.log (2 * (n : ℝ) * (D : ℝ)) := Real.log_pos (by nlinarith)
  have hlog2D : 0 < Real.log (2 * (D : ℝ)) := Real.log_pos (by nlinarith)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  positivity [Real.exp_pos 1]

/-- Single-tuple predicate for Kunrui Yu's sharp $p$-adic valuation bound:
$\mathrm{ord}_{\mathfrak{P}}(\prod_j \alpha_j^{b_j} - 1) <
n\, C^\star_{\mathrm{Yu}}(n, [L:\mathbb{Q}], e, f, p) (\log B) \prod_j h^\star_D(\alpha_j)$. -/
def SatisfiesYuSharpBound {L : Type*} [Field L] [NumberField L]
    (𝔓 : HeightOneSpectrum (𝓞 L)) (p : ℕ) {n : ℕ} (α : Fin n → L) (b : Fin n → ℤ)
    (B : ℝ) : Prop :=
  (padicOrder 𝔓 ((∏ j, α j ^ b j) - 1) : ℝ) <
    (n : ℝ) * yuSharpConst (n := n) (D := Module.finrank ℚ L)
      (e := 𝔓.asIdeal.ramificationIdx ℤ) (f := 𝔓.asIdeal.inertiaDeg ℤ) (p := p) *
      (∏ j, yuSharpHeight (Module.finrank ℚ L) (α j)) * Real.log B

/-- Unfolding characterization of `PaperLib.NumberField.SatisfiesYuSharpBound`. -/
@[simp, grind =]
theorem satisfiesYuSharpBound_iff {L : Type*} [Field L] [NumberField L]
    (𝔓 : HeightOneSpectrum (𝓞 L)) (p : ℕ) {n : ℕ} (α : Fin n → L) (b : Fin n → ℤ)
    (B : ℝ) :
    SatisfiesYuSharpBound 𝔓 p α b B ↔
      (padicOrder 𝔓 ((∏ j, α j ^ b j) - 1) : ℝ) <
        (n : ℝ) * yuSharpConst (n := n) (D := Module.finrank ℚ L)
          (e := 𝔓.asIdeal.ramificationIdx ℤ) (f := 𝔓.asIdeal.inertiaDeg ℤ) (p := p) *
          (∏ j, yuSharpHeight (Module.finrank ℚ L) (α j)) * Real.log B :=
  Iff.rfl

/-! ### Base Cases (under standard Lean axioms) and Threshold-Sharpness Counterexamples -/

private lemma yuSharpConst_mul_prod_yuSharpHeight_ge_rat {n p : ℕ} (hn : 1 ≤ n)
    (hp2 : p = 2 ∨ p = 3) (α : Fin n → ℚ) :
    (4 : ℝ) < (n : ℝ) * yuSharpConst n 1 1 1 p * ∏ j : Fin n, yuSharpHeight 1 (α j) := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hprod_ge : (1 : ℝ) ≤
      (16 * Real.exp 1) ^ (2 * n) * ∏ j : Fin n, yuSharpHeight 1 (α j) := by
    rw [show (16 * Real.exp 1) ^ (2 * n) = ((16 * Real.exp 1) ^ 2) ^ n by rw [pow_mul],
      show ((16 * Real.exp 1) ^ 2) ^ n = ∏ _j : Fin n, (16 * Real.exp 1) ^ 2 by
        simp [Finset.prod_const],
      ← Finset.prod_mul_distrib]
    refine Finset.one_le_prod₀ fun j _ ↦ ?_
    have hlow := inv_sixteen_exp_sq_finrank_sq_le_yuSharpHeight 1 (α j)
    rw [Nat.cast_one, one_pow, mul_one] at hlow
    have heq : (16 * Real.exp 1) ^ 2 * (1 / (16 * Real.exp 1 ^ 2)) = 16 := by
      field_simp [hexp_pos.ne']
    have hmul : (16 * Real.exp 1) ^ 2 * (1 / (16 * Real.exp 1 ^ 2)) ≤
        (16 * Real.exp 1) ^ 2 * yuSharpHeight 1 (α j) := by
      gcongr
    linarith
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
    have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
      rcases le_or_gt (Real.exp (1 / 2 : ℝ)) 2 with hle | hgt
      · have h3 := Real.exp_one_lt_d9
        have hpow : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ), show Real.exp (1 / 2 : ℝ) ≠ 2 from fun h ↦ by
          rw [h] at hpow; linarith]
      · exfalso
        have hpow : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have : (4 : ℝ) < Real.exp 1 := by nlinarith
        linarith [Real.exp_one_lt_d9]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) h2
  have hlog2_pos : 0 < Real.log 2 := by positivity
  have hlog2n : Real.log 2 ≤ Real.log (2 * (n : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    exact Real.log_le_log (by norm_num) (by linarith)
  have hprime_fac : (1 : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ 2 := by
    rcases hp2 with rfl | rfl
    · have hlt : Real.log (2 : ℝ) < 1 := by linarith [Real.log_two_lt_d9]
      norm_num
      rw [one_le_div (sq_pos_of_pos hlog2_pos)]
      nlinarith
    · have hlog3_lt : Real.log (3 : ℝ) ≤ (3 / 2 : ℝ) := by
        have hexp : (3 : ℝ) < Real.exp (3 / 2 : ℝ) := by
          have h1 : (2.7 : ℝ) < Real.exp (1 : ℝ) := by linarith [Real.exp_one_gt_d9]
          have h2 : (1.5 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
            linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
          have hsplit : Real.exp (3 / 2 : ℝ) = Real.exp 1 * Real.exp (1 / 2 : ℝ) := by
            rw [← Real.exp_add]; norm_num
          nlinarith
        exact (calc Real.log (3 : ℝ) < Real.log (Real.exp (3 / 2 : ℝ)) :=
              Real.log_lt_log (by norm_num) hexp
          _ = 3 / 2 := Real.log_exp _).le
      have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
      norm_num
      rw [one_le_div (sq_pos_of_pos hlog3_pos)]
      nlinarith
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hnrpow : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow hn_ge (by norm_num)
  have hextra : (100 : ℝ) < (16 * Real.exp 1) ^ 2 * (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) *
      Real.log (2 * (n : ℝ)) * Real.log 2 * ((p : ℝ) / Real.log (p : ℝ) ^ 2) := by
    have h1 : 16 ^ 2 * 2.7 ^ 2 ≤ (16 * Real.exp 1) ^ 2 := by
      have : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith
    have hlog22 : (1 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ)) * Real.log 2 := by
      have _ : (0 : ℝ) ≤ Real.log 2 := hlog2_pos.le
      have hhalf_le : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by linarith
      nlinarith [mul_le_mul hhalf_le hlog2_half.le (by norm_num) (by linarith)]
    have h12 : (16 ^ 2 * 2.7 ^ 2 : ℝ) * (1 / 4) ≤
        (16 * Real.exp 1) ^ 2 * (Real.log (2 * (n : ℝ)) * Real.log 2) := by
      exact mul_le_mul h1 hlog22 (by norm_num) (by positivity)
    have h2 : (16 ^ 2 * 2.7 ^ 2 : ℝ) * (1 / 4) * 1 ≤
        (16 * Real.exp 1) ^ 2 * (Real.log (2 * (n : ℝ)) * Real.log 2) *
          ((p : ℝ) / Real.log (p : ℝ) ^ 2) := by
      calc (16 ^ 2 * 2.7 ^ 2 : ℝ) * (1 / 4) * 1
          ≤ (16 * Real.exp 1) ^ 2 * (Real.log (2 * (n : ℝ)) * Real.log 2) * 1 := by
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hprime_fac
            (mul_nonneg (sq_nonneg _) (by linarith))
    have hnprod : (1 : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by nlinarith
    have h2_nn : 0 ≤ (16 * Real.exp 1) ^ 2 * (Real.log (2 * (n : ℝ)) * Real.log 2) *
        ((p : ℝ) / Real.log (p : ℝ) ^ 2) := by
      have : 0 ≤ (p : ℝ) / Real.log (p : ℝ) ^ 2 := by positivity
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) this
    have h3 : (16 ^ 2 * 2.7 ^ 2 : ℝ) * (1 / 4) * 1 ≤
        (16 * Real.exp 1) ^ 2 * (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) *
          Real.log (2 * (n : ℝ)) * Real.log 2 * ((p : ℝ) / Real.log (p : ℝ) ^ 2) := by
      calc (16 ^ 2 * 2.7 ^ 2 : ℝ) * (1 / 4) * 1
          ≤ (16 * Real.exp 1) ^ 2 * (Real.log (2 * (n : ℝ)) * Real.log 2) *
              ((p : ℝ) / Real.log (p : ℝ) ^ 2) := h2
        _ ≤ ((16 * Real.exp 1) ^ 2 * (Real.log (2 * (n : ℝ)) * Real.log 2) *
              ((p : ℝ) / Real.log (p : ℝ) ^ 2)) *
              ((n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)) :=
            le_mul_of_one_le_right h2_nn hnprod
        _ = _ := by ring
    norm_num at h3
    linarith
  have heq_main : (n : ℝ) * yuSharpConst n 1 1 1 p * ∏ j : Fin n, yuSharpHeight 1 (α j) =
      ((16 * Real.exp 1) ^ 2 * (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) *
        Real.log (2 * (n : ℝ)) * Real.log 2 * ((p : ℝ) / Real.log (p : ℝ) ^ 2)) *
      ((16 * Real.exp 1) ^ (2 * n) * ∏ j : Fin n, yuSharpHeight 1 (α j)) := by
    rw [yuSharpConst_def]
    simp only [Nat.cast_one, one_pow, mul_one, pow_one, one_mul, pow_add, pow_two]
    ring
  rw [heq_main]
  nlinarith

/-- **Concrete $n = 1, p = 2$ sharp Yu base case (under standard Lean axioms)**: over $\mathbb{Q}$,
  at `B = 3`,
$\alpha = (3)$, $b = (1)$, and `v = (2)`, `SatisfiesYuSharpBound` holds unconditionally since
`padicValRat 2 (3 - 1) = 1`. -/
theorem yu_padicLogarithms_sharp_bound_rat_two_three :
    let v : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
    SatisfiesYuSharpBound v 2 ![(3 : ℚ)] ![(1 : ℤ)] 3 := by
  intro v
  rw [satisfiesYuSharpBound_iff]
  have hv_p : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := by
    have h := Equiv.apply_symm_apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
      (⟨2, Nat.prime_two⟩ : Nat.Primes)
    exact congrArg Subtype.val h
  have hprod : (∏ j : Fin 1, (![(3 : ℚ)] j) ^ (![(1 : ℤ)] j)) - 1 = (2 : ℚ) := by norm_num
  rw [hprod, padicOrder_rat_eq_padicValRat, hv_p, Module.finrank_self,
    ramificationIdx_int_rat, inertiaDeg_int_rat]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) one_lt_two
  rw [hval, Int.cast_one]
  have hconst := yuSharpConst_mul_prod_yuSharpHeight_ge_rat (n := 1) (p := 2) le_rfl (Or.inl rfl)
    ![(3 : ℚ)]
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  nlinarith

/-- **Concrete $n = 2, p = 3$ sharp Yu base case (under standard Lean axioms)**: over $\mathbb{Q}$,
  at `B = 3`,
$\alpha = (2, 5)$, $b = (1, 1)$, and `v = (3)`, `SatisfiesYuSharpBound` holds unconditionally since
`padicValRat 3 (2 * 5 - 1) = 2`. -/
theorem yu_padicLogarithms_sharp_bound_rat_three_two_five :
    let v : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨3, Nat.prime_three⟩ : Nat.Primes)
    SatisfiesYuSharpBound v 3 ![(2 : ℚ), 5] ![(1 : ℤ), 1] 3 := by
  intro v
  rw [satisfiesYuSharpBound_iff]
  have hv_p : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 3 := by
    have h := Equiv.apply_symm_apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
      (⟨3, Nat.prime_three⟩ : Nat.Primes)
    exact congrArg Subtype.val h
  have hprod :
      (∏ j : Fin 2, (![(2 : ℚ), 5] j) ^ (![(1 : ℤ), 1] j)) - 1 = (3 : ℚ) ^ (2 : ℕ) := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  rw [hprod, padicOrder_rat_eq_padicValRat, hv_p, Module.finrank_self,
    ramificationIdx_int_rat, inertiaDeg_int_rat]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hval : padicValRat 3 ((3 : ℚ) ^ (2 : ℕ)) = 2 := by
    rw [padicValRat.pow,
      show padicValRat 3 (3 : ℚ) = 1 from by simpa using padicValRat.self (p := 3) (by norm_num)]
    norm_num
  rw [hval, Int.cast_ofNat]
  have hconst :=
    yuSharpConst_mul_prod_yuSharpHeight_ge_rat (n := 2) (p := 3) (by decide) (Or.inr rfl)
      ![(2 : ℚ), 5]
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  nlinarith

/-- **Threshold sharpness ($B \ge 3$ cannot be weakened to $B \ge 1$) (under standard Lean
  axioms)**: over $\mathbb{Q}$
at $p = 2$, $\alpha = (3)$, and $b = (1)$, setting `B = 1` satisfies `|b 0| ≤ B`, `α 0 ≠ 0`, and
`3^1 - 1 ≠ 0`, yet `log 1 = 0` while `ord_2(3 - 1) = 1 > 0`, refuting `SatisfiesYuSharpBound` at
`B = 1`. -/
theorem yuSharpBound_counterexample_B_eq_one :
    let v : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
    (∀ j : Fin 1, (![(3 : ℚ)] j) ≠ 0) ∧
    (∏ j : Fin 1, (![(3 : ℚ)] j) ^ (![(1 : ℤ)] j)) - 1 ≠ 0 ∧
    (∀ j : Fin 1, |((![(1 : ℤ)] j : ℤ) : ℝ)| ≤ (1 : ℝ)) ∧
    ¬ SatisfiesYuSharpBound v 2 ![(3 : ℚ)] ![(1 : ℤ)] 1 := by
  intro v
  have hv_p : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := by
    have h := Equiv.apply_symm_apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
      (⟨2, Nat.prime_two⟩ : Nat.Primes)
    exact congrArg Subtype.val h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j; norm_num
  · simp; norm_num
  · intro j; simp
  · rw [satisfiesYuSharpBound_iff, Real.log_one, mul_zero, not_lt]
    have hprod : (∏ j : Fin 1, (![(3 : ℚ)] j) ^ (![(1 : ℤ)] j)) - 1 = (2 : ℚ) := by norm_num
    rw [hprod, padicOrder_rat_eq_padicValRat, hv_p]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hval : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) one_lt_two
    rw [hval]
    norm_num

/-- **Sharpness counterexample (under standard Lean axioms) ($\Lambda \ne 0$ cannot be dropped)**:
  over $\mathbb{Q}$,
$\alpha = (2, 4)$ and $b = (2, -1)$ satisfy $\alpha_j \ne 0, 1$ and $b \ne 0$, yet
$\prod_j \alpha_j^{b_j} - 1 = 0$ and the sharp Yu inequality would yield $0 < 0$ at $B = 1$. -/
theorem exists_yuSharpBound_prod_zpow_sub_one_eq_zero :
    ∃ (α : Fin 2 → ℚ) (b : Fin 2 → ℤ),
      (∀ j, α j ≠ 0) ∧ (∀ j, α j ≠ 1) ∧ b ≠ 0 ∧ (∏ j, α j ^ b j) - 1 = 0 :=
  exists_prod_zpow_sub_one_eq_zero

/-- **Sharpness counterexample (under standard Lean axioms) (necessity of $B$-growth)**: for every
  prime `p` and real
threshold `M`, `v_p((1 + p)^{p^k} - 1) ≥ k + 1 > M` for large `k`. -/
theorem exists_padicOrder_one_add_prime_gt (p : ℕ) (hp : p.Prime) (M : ℝ) :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (b : Fin 1 → ℤ),
      Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)} ∧
      b ≠ 0 ∧ (((1 + p : ℕ) : ℚ) ^ b 0) - 1 ≠ 0 ∧
      M < (padicOrder v ((((1 + p : ℕ) : ℚ) ^ b 0) - 1) : ℝ) := by
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
  have hv_p : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := by
    have h := Equiv.apply_symm_apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
      (⟨p, hp⟩ : Nat.Primes)
    exact congrArg Subtype.val h
  have hv_under : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)} := by
    rw [under_int_asIdeal_rat, hv_p]
  obtain ⟨b, hb_ne, hΛ_ne, hord⟩ := exists_padicOrder_gt_const hp M
  refine ⟨v, b, hv_under, hb_ne, ?_, ?_⟩
  · simpa [Fin.prod_univ_one] using hΛ_ne
  · simpa [Fin.prod_univ_one] using hord

/-! ### Kunrui Yu's Sharp p-Adic Bound (Canonical Megatheorem) and Corollaries -/

/-- **Kunrui Yu's Sharp $p$-Adic Valuation Bound**: for every number field `L` of degree
$D = [L : \mathbb{Q}]$, height-one prime ideal $\mathfrak{P}$ of $\mathcal{O}_L$ lying above a
rational prime `p` with ramification index $e$ and inertia degree $f$, $n \ge 1$, nonzero bases
$\alpha_1, \dots, \alpha_n \in L^\times$, integer exponents $b_1, \dots, b_n \in \mathbb{Z}$ with
$\Lambda = \prod_{j=1}^n \alpha_j^{b_j} - 1 \ne 0$, and $B \ge 3$ with $\lvert b_j \rvert \le B$,
\[
  \mathrm{ord}_{\mathfrak{P}}(\Lambda)
  < n\, C^\star_{\mathrm{Yu}}(n, D, e, f, p)\, (\log B)\, \prod_{j=1}^n h^\star_D(\alpha_j).
\]

(Citation: K. Yu, *p-adic logarithmic forms and group varieties III*, Forum Math. **19** (2007),
187–280, p. 190, `doi:10.1515/forum.2007.009`.) -/
megatheorem yu_padicLogarithms_sharp_bound
    {L : Type*} [Field L] [NumberField L]
    (𝔓 : HeightOneSpectrum (𝓞 L))
    {p : ℕ} (hp : p.Prime) (hv : Ideal.under ℤ 𝔓.asIdeal = Ideal.span {(p : ℤ)})
    {n : ℕ} (hn : 1 ≤ n)
    (α : Fin n → L) (hα : ∀ j, α j ≠ 0)
    (b : Fin n → ℤ) (hΛ : (∏ j, α j ^ b j) - 1 ≠ 0)
    {B : ℝ} (h3B : 3 ≤ B) (hB : ∀ j, |(b j : ℝ)| ≤ B) :
    (padicOrder 𝔓 ((∏ j, α j ^ b j) - 1) : ℝ) <
      (n : ℝ) * yuSharpConst (n := n) (D := Module.finrank ℚ L)
        (e := 𝔓.asIdeal.ramificationIdx ℤ) (f := 𝔓.asIdeal.inertiaDeg ℤ) (p := p) *
      (∏ j, yuSharpHeight (Module.finrank ℚ L) (α j)) * Real.log B

/-- **Intrinsic prime-ideal specialization** of Kunrui Yu's sharp $p$-adic bound using
`TauCeti.rationalPrimeBelow 𝔓`, discharging `hp` and `hv` automatically. -/
@[megatheorem_corollary]
theorem yu_padicLogarithms_sharp_bound_rationalPrimeBelow
    {L : Type*} [Field L] [NumberField L]
    (𝔓 : HeightOneSpectrum (𝓞 L))
    {n : ℕ} (hn : 1 ≤ n)
    (α : Fin n → L) (hα : ∀ j, α j ≠ 0)
    (b : Fin n → ℤ) (hΛ : (∏ j, α j ^ b j) - 1 ≠ 0)
    {B : ℝ} (h3B : 3 ≤ B) (hB : ∀ j, |(b j : ℝ)| ≤ B) :
    (padicOrder 𝔓 ((∏ j, α j ^ b j) - 1) : ℝ) <
      (n : ℝ) * yuSharpConst (n := n) (D := Module.finrank ℚ L)
        (e := 𝔓.asIdeal.ramificationIdx ℤ) (f := 𝔓.asIdeal.inertiaDeg ℤ)
        (p := TauCeti.rationalPrimeBelow 𝔓) *
      (∏ j, yuSharpHeight (Module.finrank ℚ L) (α j)) * Real.log B :=
  yu_padicLogarithms_sharp_bound 𝔓 (TauCeti.prime_rationalPrimeBelow 𝔓)
    (TauCeti.under_eq_span_rationalPrimeBelow 𝔓) hn α hα b hΛ h3B hB

/-- **Canonical $B = B_{\mathrm{Yu}}(b)$ specialization** of Kunrui Yu's sharp $p$-adic bound at
`B = yuMaxExponent b`. -/
@[megatheorem_corollary]
theorem yu_padicLogarithms_sharp_bound_yuMaxExponent
    {L : Type*} [Field L] [NumberField L]
    (𝔓 : HeightOneSpectrum (𝓞 L))
    {n : ℕ} (hn : 1 ≤ n)
    (α : Fin n → L) (hα : ∀ j, α j ≠ 0)
    (b : Fin n → ℤ) (hΛ : (∏ j, α j ^ b j) - 1 ≠ 0) :
    SatisfiesYuSharpBound 𝔓 (TauCeti.rationalPrimeBelow 𝔓) α b (yuMaxExponent b : ℝ) := by
  have h3B : (3 : ℝ) ≤ (yuMaxExponent b : ℝ) := by exact_mod_cast three_le_yuMaxExponent b
  have hB : ∀ j, |(b j : ℝ)| ≤ (yuMaxExponent b : ℝ) := fun j ↦ by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast natAbs_le_yuMaxExponent b j
  exact yu_padicLogarithms_sharp_bound_rationalPrimeBelow 𝔓 hn α hα b hΛ h3B hB

/-- **Normalized $\mathfrak{P}$-adic logarithm form** multiplying `padicOrder 𝔓 Λ` by
`f * log p`, cancelling one factor of `f * log p` in `yuSharpConst`. -/
@[megatheorem_corollary]
theorem inertiaDeg_mul_log_mul_padicOrder_lt_of_yuSharp
    {L : Type*} [Field L] [NumberField L]
    (𝔓 : HeightOneSpectrum (𝓞 L))
    {n : ℕ} (hn : 1 ≤ n)
    (α : Fin n → L) (hα : ∀ j, α j ≠ 0)
    (b : Fin n → ℤ) (hΛ : (∏ j, α j ^ b j) - 1 ≠ 0)
    {B : ℝ} (h3B : 3 ≤ B) (hB : ∀ j, |(b j : ℝ)| ≤ B) :
    (𝔓.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (TauCeti.rationalPrimeBelow 𝔓 : ℝ) *
        (padicOrder 𝔓 ((∏ j, α j ^ b j) - 1) : ℝ) <
      (16 * Real.exp 1 * (Module.finrank ℚ L : ℝ)) ^ (2 * n + 2) * (n : ℝ) ^ ((5 : ℝ) / 2) *
        Real.log (2 * (n : ℝ) * (Module.finrank ℚ L : ℝ)) *
        Real.log (2 * (Module.finrank ℚ L : ℝ)) * (𝔓.asIdeal.ramificationIdx ℤ : ℝ) ^ n *
        ((TauCeti.rationalPrimeBelow 𝔓 : ℝ) ^ (𝔓.asIdeal.inertiaDeg ℤ) /
          ((𝔓.asIdeal.inertiaDeg ℤ : ℝ) * Real.log (TauCeti.rationalPrimeBelow 𝔓 : ℝ))) *
        (∏ j, yuSharpHeight (Module.finrank ℚ L) (α j)) * Real.log B := by
  set D : ℕ := Module.finrank ℚ L
  set e : ℕ := 𝔓.asIdeal.ramificationIdx ℤ
  set f : ℕ := 𝔓.asIdeal.inertiaDeg ℤ
  set p : ℕ := TauCeti.rationalPrimeBelow 𝔓
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr (𝔓.asIdeal.inertiaDeg_pos ℤ)
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (TauCeti.prime_rationalPrimeBelow 𝔓).one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hden_pos : 0 < (f : ℝ) * Real.log (p : ℝ) := mul_pos hf_pos hlogp_pos
  have hyu := yu_padicLogarithms_sharp_bound_rationalPrimeBelow 𝔓 hn α hα b hΛ h3B hB
  have hmul : (f : ℝ) * Real.log (p : ℝ) * (padicOrder 𝔓 ((∏ j, α j ^ b j) - 1) : ℝ) <
      (f : ℝ) * Real.log (p : ℝ) *
        ((n : ℝ) * yuSharpConst n D e f p * (∏ j, yuSharpHeight D (α j)) * Real.log B) :=
    mul_lt_mul_of_pos_left hyu hden_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow : (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ ((5 : ℝ) / 2) := by
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    norm_num
  refine hmul.trans_eq ?_
  rw [yuSharpConst_def, ← hrpow]
  field_simp [hden_pos.ne']

end PaperLib.NumberField

end
