module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.Localization.Away.Basic
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import TauCeti.RingTheory.Cyclotomic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Auxiliary Smoothing of Periodic Bernoulli Functions, Cyclotomic Circular $S$-Units, and Milnor
$K_2$ Distribution

Arithmetic and $K$-theoretic foundations of auxiliary-$c$ smoothing for periodic second Bernoulli
functions, cyclotomic circular $S$-units in $\mathbb{Z}[\zeta_M, 1/M]^\times$, and their
Steinberg symbol pairings in $K_2^{\mathrm{M}}(\mathbb{C})$.

## Main definitions

* `bernoulliTwoPoly`, `ratBernoulliTwoPoly`, `periodicBernoulliTwo`, `ratPeriodicBernoulliTwo`:
  the second Bernoulli polynomial $B_2(x)$ and periodic function $\widetilde{B}_2(x) = B_2(\{x\})$.
* `SmoothingMultiplier`, `smoothingMultiplierSixMulAddOne`, `smoothedBernoulliTwo`,
  `ratSmoothedBernoulliTwo`: auxiliary-$c$ smoothing multipliers ($\gcd(c, 6N) = 1$, $|c| > 1$)
  and $c$-smoothed Bernoulli functions.
* `cyclotomicZetaUnit`, `circularAwayFactor`, `smoothedCircularAwayUnit`,
  `cyclotomicAwayComplexEmbedding`: canonical cyclotomic $S$-units
  $1 - \zeta_M^b$ and ${}_c \widetilde{u}_M(b)$ in `Localization.Away (M : TauCeti.Cyclotomic M)`
  together with the complex embedding $\mathbb{Z}[\zeta_M, 1/M] \to \mathbb{C}$.
* `circularFactor`, `smoothedCircularUnit`: complex circular factors $1 - \zeta_N^b$ and
  $c$-smoothed cyclotomic circular units ${}_c u_N(b) \in \mathbb{C}^\times$.
* `smoothedCircularCup`: Steinberg symbol pairing
  $\{{}_c u_M(a_1), {}_d u_L(a_2)\} \in K_2^{\mathrm{M}}(\mathbb{C})$ built via
  `MilnorKTheory.symbol₂`.

## Main results

* `periodicBernoulliTwo_bounds`, `bernoulliTwoPoly_raabe`, `periodicBernoulliTwo_raabe`,
  `periodicBernoulliTwo_two_dim_raabe`: sharp bounds $[-1/12, 1/6]$ and Raabe distribution.
* `twenty_four_dvd_sq_sub_one_of_isCoprime`, `exists_int_half_ratSmoothedBernoulliTwo_torsion`,
  `smoothedBernoulliTwo_two_dim_distribution`: $24 \mid (c^2 - 1)$,
  $\frac{1}{N}\mathbb{Z}$-integrality of $\frac{1}{2}{}_c\widetilde{B}_2$, and smoothed
  two-dimensional distribution.
* `isUnit_one_sub_zeta_zpow_away`, `map_smoothedCircularAwayUnit`,
  `smoothedCircularAwayUnit_c_d_symmetry`, `smoothedCircularUnit_ramified_norm`,
  `smoothedCircularUnit_unramified_euler_norm`: $\mathbb{Z}[\zeta_M, 1/M]^\times$-unit
  construction, $(c, d)$-cocycle symmetry, and horizontal norm compatibility.
* `smoothedCircularCup_swap`, `smoothedCircularCup_vertical_step`,
  `smoothedCircularCup_vertical_tower`, `smoothedCircularCup_unramified_base_step`:
  skew-symmetry, $p$-power vertical tower compatibility, and unramified Euler-factor transition
  in $K_2^{\mathrm{M}}(\mathbb{C})$.

## References

* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), 117--290 (Ch. I, Sections 1--2).
* A. J. Scholl, *An introduction to Kato's Euler systems*, LMS Lecture Note Ser. 254 (1998),
  379--460.
* D. S. Kubert and S. Lang, *Modular Units*, Grundlehren math. Wiss. 244, Springer (1981).
* L. C. Washington, *Introduction to Cyclotomic Fields*, Grad. Texts in Math. 83, Springer (1982).
-/

public section
noncomputable section
namespace PaperLib.NumberTheory.ModularForms.ModularUnits

/-! ### 1. Second Periodic Bernoulli Function and Raabe's Distribution Identity -/

/-- The second Bernoulli polynomial $B_2(x) = x^2 - x + 1/6$ evaluated on $\mathbb{R}$. -/
def bernoulliTwoPoly (x : ℝ) : ℝ := x ^ 2 - x + 1 / 6

/-- The second Bernoulli polynomial $B_2(x) = x^2 - x + 1/6$ evaluated on $\mathbb{Q}$. -/
def ratBernoulliTwoPoly (x : ℚ) : ℚ := x ^ 2 - x + 1 / 6

/-- The periodic second Bernoulli function $\widetilde{B}_2(x) = B_2(\{x\})$ on $\mathbb{R}$. -/
def periodicBernoulliTwo (x : ℝ) : ℝ := bernoulliTwoPoly (Int.fract x)

/-- The periodic second Bernoulli function $\widetilde{B}_2(q) = B_2(\{q\})$ on $\mathbb{Q}$. -/
def ratPeriodicBernoulliTwo (q : ℚ) : ℚ := ratBernoulliTwoPoly (Int.fract q)

/-- Value of the real second Bernoulli polynomial at $0$. -/
@[scoped simp] theorem bernoulliTwoPoly_zero : bernoulliTwoPoly 0 = 1 / 6 := by
  unfold bernoulliTwoPoly
  ring

/-- Value of the rational second Bernoulli polynomial at $0$. -/
@[scoped simp] theorem ratBernoulliTwoPoly_zero : ratBernoulliTwoPoly 0 = 1 / 6 := by
  unfold ratBernoulliTwoPoly
  ring

/-- Agreement of `ratBernoulliTwoPoly` with `Polynomial.bernoulli 2` over $\mathbb{Q}$. -/
theorem ratBernoulliTwoPoly_eq_eval_bernoulli (q : ℚ) :
    ratBernoulliTwoPoly q = (Polynomial.bernoulli 2).eval q := by
  rw [Polynomial.bernoulli, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.eval_add, Polynomial.eval_monomial, bernoulli_zero, bernoulli_one,
    bernoulli_two]
  norm_num [ratBernoulliTwoPoly]
  ring

/-- Agreement of `bernoulliTwoPoly` on rational casts with `Polynomial.bernoulli 2`. -/
theorem bernoulliTwoPoly_eq_eval_bernoulli (q : ℚ) :
    bernoulliTwoPoly (q : ℝ) = (((Polynomial.bernoulli 2).eval q : ℚ) : ℝ) := by
  rw [← ratBernoulliTwoPoly_eq_eval_bernoulli]
  unfold bernoulliTwoPoly ratBernoulliTwoPoly
  push_cast
  ring

/-- Compatibility of `periodicBernoulliTwo` with $\mathbb{Q} \hookrightarrow \mathbb{R}$. -/
theorem periodicBernoulliTwo_ratCast (q : ℚ) :
    periodicBernoulliTwo (q : ℝ) = (ratPeriodicBernoulliTwo q : ℝ) := by
  unfold periodicBernoulliTwo ratPeriodicBernoulliTwo bernoulliTwoPoly ratBernoulliTwoPoly
  have hfr : Int.fract (q : ℝ) = ((Int.fract q : ℚ) : ℝ) := by
    unfold Int.fract
    rw [Rat.floor_cast]
    push_cast
    rfl
  rw [hfr]
  push_cast
  ring

/-- Value of `periodicBernoulliTwo` at $0$. -/
@[scoped simp] theorem periodicBernoulliTwo_zero : periodicBernoulliTwo 0 = 1 / 6 := by
  simp [periodicBernoulliTwo]

/-- Evaluation of `periodicBernoulliTwo` at any integer $n \in \mathbb{Z}$. -/
theorem periodicBernoulliTwo_intCast (n : ℤ) : periodicBernoulliTwo (n : ℝ) = 1 / 6 := by
  simp [periodicBernoulliTwo]

/-- $\mathbb{Z}$-periodicity of `periodicBernoulliTwo`. -/
theorem periodicBernoulliTwo_add_intCast (x : ℝ) (n : ℤ) :
    periodicBernoulliTwo (x + (n : ℝ)) = periodicBernoulliTwo x := by
  simp [periodicBernoulliTwo]

/-- Unit-shift periodicity of `periodicBernoulliTwo`. -/
@[scoped simp] theorem periodicBernoulliTwo_add_one (x : ℝ) :
    periodicBernoulliTwo (x + 1) = periodicBernoulliTwo x := by
  simpa using periodicBernoulliTwo_add_intCast x 1

/-- Reflection symmetry $B_2(1 - t) = B_2(t)$ of the second Bernoulli polynomial. -/
theorem bernoulliTwoPoly_one_sub (t : ℝ) : bernoulliTwoPoly (1 - t) = bernoulliTwoPoly t := by
  unfold bernoulliTwoPoly
  ring

/-- Even reflection symmetry $\widetilde{B}_2(-x) = \widetilde{B}_2(x)$ on $\mathbb{R}$. -/
theorem periodicBernoulliTwo_neg (x : ℝ) : periodicBernoulliTwo (-x) = periodicBernoulliTwo x := by
  unfold periodicBernoulliTwo
  by_cases hx : Int.fract x = 0
  · rw [hx, Int.fract_neg_eq_zero.mpr hx]
  · rw [Int.fract_neg hx]
    exact bernoulliTwoPoly_one_sub (Int.fract x)

/-- Sharp lower and upper bounds $-1/12 \le \widetilde{B}_2(x) \le 1/6$ on $\mathbb{R}$. -/
theorem periodicBernoulliTwo_bounds (x : ℝ) :
    -1 / 12 ≤ periodicBernoulliTwo x ∧ periodicBernoulliTwo x ≤ 1 / 6 := by
  unfold periodicBernoulliTwo bernoulliTwoPoly
  set t : ℝ := Int.fract x
  refine ⟨by linarith [sq_nonneg (t - 1 / 2)], ?_⟩
  have hmul : t * (t - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])
  nlinarith

/-- Minimum value $\widetilde{B}_2(1/2) = -1/12$ attained at $x = 1/2$. -/
theorem periodicBernoulliTwo_half : periodicBernoulliTwo (1 / 2) = -1 / 12 := by
  unfold periodicBernoulliTwo bernoulliTwoPoly
  rw [Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
  norm_num

private lemma sum_range_cast_real (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_cast_real (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℝ) ^ 2) = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Polynomial Raabe multiplication identity $\sum_{j=0}^{m-1} B_2(y + j/m) = m^{-1} B_2(my)$. -/
theorem bernoulliTwoPoly_raabe {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    (∑ j ∈ Finset.range m, bernoulliTwoPoly (y + (j : ℝ) / (m : ℝ))) =
      1 / (m : ℝ) * bernoulliTwoPoly ((m : ℝ) * y) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ j ∈ Finset.range m, bernoulliTwoPoly (y + (j : ℝ) / (m : ℝ)) =
      (y ^ 2 - y + 1 / 6) + (2 * y - 1) / (m : ℝ) * (j : ℝ) +
        1 / (m : ℝ) ^ 2 * (j : ℝ) ^ 2 := by
    intro j _hj
    unfold bernoulliTwoPoly
    field_simp [hm0]
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_range_cast_real, sum_range_sq_cast_real]
  unfold bernoulliTwoPoly
  field_simp [hm0]
  ring

private lemma sum_range_affine_mod {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 1 ≤ m)
    {c : ℤ} (hc : IsCoprime c (m : ℤ)) (k : ℤ) (g : ℕ → M) :
    (∑ i ∈ Finset.range m, g ((k + c * (i : ℤ)) % (m : ℤ)).toNat) = ∑ u ∈ Finset.range m, g u := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  rcases hc with ⟨a, b, hab⟩
  refine Finset.sum_bij (fun i _ ↦ ((k + c * (i : ℤ)) % (m : ℤ)).toNat) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _hi
    have hlt := Int.emod_lt_of_pos (k + c * (i : ℤ)) hmZ
    have _hnn := Int.emod_nonneg (k + c * (i : ℤ)) hmZ.ne'
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ hEq
    rw [Finset.mem_range] at hi₁ hi₂
    have hcEq := congrArg (Nat.cast : ℕ → ℤ) hEq
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne'),
      Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')] at hcEq
    have hsub : ((k + c * (i₁ : ℤ)) - (k + c * (i₂ : ℤ))) % (m : ℤ) = 0 := by
      rw [Int.sub_emod, hcEq, sub_self, Int.zero_emod]
    have hlin : (k + c * (i₁ : ℤ)) - (k + c * (i₂ : ℤ)) = c * ((i₁ : ℤ) - (i₂ : ℤ)) := by ring
    rw [hlin] at hsub
    rcases Int.dvd_of_emod_eq_zero hsub with ⟨q, hq⟩
    have ht : (i₁ : ℤ) - (i₂ : ℤ) = (m : ℤ) * (a * q + b * ((i₁ : ℤ) - (i₂ : ℤ))) := by
      linear_combination -((i₁ : ℤ) - (i₂ : ℤ)) * hab + a * hq
    set t : ℤ := a * q + b * ((i₁ : ℤ) - (i₂ : ℤ))
    rcases (by omega : t ≤ -1 ∨ t = 0 ∨ 1 ≤ t) with htn | ht0 | htp
    · nlinarith
    · have hzero : (i₁ : ℤ) - (i₂ : ℤ) = 0 := by rw [ht, ht0, mul_zero]
      omega
    · nlinarith
  · intro u hu
    rw [Finset.mem_range] at hu
    let i : ℕ := ((a * ((u : ℤ) - k)) % (m : ℤ)).toNat
    have hlt := Int.emod_lt_of_pos (a * ((u : ℤ) - k)) hmZ
    have hnn := Int.emod_nonneg (a * ((u : ℤ) - k)) hmZ.ne'
    refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    have hiZ : (i : ℤ) = (a * ((u : ℤ) - k)) % (m : ℤ) := Int.toNat_of_nonneg hnn
    let q : ℤ := (a * ((u : ℤ) - k)) / (m : ℤ)
    have hau : a * ((u : ℤ) - k) = (m : ℤ) * q + (i : ℤ) := by
      rw [hiZ]
      exact (Int.mul_ediv_add_emod (a * ((u : ℤ) - k)) (m : ℤ)).symm
    have hci : k + c * (i : ℤ) = (u : ℤ) + (m : ℤ) * (-c * q - b * ((u : ℤ) - k)) := by
      linear_combination ((u : ℤ) - k) * hab - c * hau
    rw [hci, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-- **Raabe's distribution theorem for $\widetilde{B}_2$ on $\mathbb{R}$**:
$\sum_{j=0}^{m-1} \widetilde{B}_2(x + j/m) = m^{-1} \widetilde{B}_2(mx)$ for every $m \ge 1$. -/
theorem periodicBernoulliTwo_raabe {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (∑ j ∈ Finset.range m, periodicBernoulliTwo (x + (j : ℝ) / (m : ℝ))) =
      1 / (m : ℝ) * periodicBernoulliTwo ((m : ℝ) * x) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  let k : ℤ := ⌊(m : ℝ) * x⌋
  let r : ℝ := Int.fract ((m : ℝ) * x)
  have hmx : (m : ℝ) * x = (k : ℝ) + r := (Int.floor_add_fract ((m : ℝ) * x)).symm
  have hterm : ∀ j ∈ Finset.range m, periodicBernoulliTwo (x + (j : ℝ) / (m : ℝ)) =
      bernoulliTwoPoly (r / (m : ℝ) + (((k + 1 * (j : ℤ)) % (m : ℤ)).toNat : ℝ) / (m : ℝ)) := by
    intro j _hj
    rw [one_mul]
    let qj : ℤ := (k + (j : ℤ)) / (m : ℤ)
    let uj : ℕ := ((k + (j : ℤ)) % (m : ℤ)).toNat
    have hujZ : (uj : ℤ) = (k + (j : ℤ)) % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
    have huj_lt : uj < m := by
      have hlt := Int.emod_lt_of_pos (k + (j : ℤ)) hmZ
      omega
    have hdivR : (k : ℝ) + (j : ℝ) = (m : ℝ) * (qj : ℝ) + (uj : ℝ) := by
      have hdivZ : k + (j : ℤ) = (m : ℤ) * qj + (uj : ℤ) := by
        rw [hujZ]
        exact (Int.mul_ediv_add_emod (k + (j : ℤ)) (m : ℤ)).symm
      exact_mod_cast hdivZ
    have hshift : x + (j : ℝ) / (m : ℝ) = (r / (m : ℝ) + (uj : ℝ) / (m : ℝ)) + (qj : ℝ) := by
      have hx : x = ((k : ℝ) + r) / (m : ℝ) := by rw [← hmx, mul_div_cancel_left₀ _ hm0]
      rw [hx]
      field_simp [hm0]
      linear_combination hdivR
    rw [hshift, periodicBernoulliTwo_add_intCast]
    unfold periodicBernoulliTwo
    have hnn : 0 ≤ r / (m : ℝ) + (uj : ℝ) / (m : ℝ) := by
      have _hr0 : 0 ≤ r := Int.fract_nonneg ((m : ℝ) * x)
      positivity
    have hlt1 : r / (m : ℝ) + (uj : ℝ) / (m : ℝ) < 1 := by
      have hr1 : r < 1 := Int.fract_lt_one ((m : ℝ) * x)
      have hujR : (uj : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast huj_lt
      calc
        r / (m : ℝ) + (uj : ℝ) / (m : ℝ) = (r + (uj : ℝ)) / (m : ℝ) := by ring
        _ < (m : ℝ) / (m : ℝ) := div_lt_div_of_pos_right (by linarith) hmR
        _ = 1 := div_self hm0
    rw [Int.fract_eq_iff.mpr ⟨hnn, hlt1, ⟨0, by simp⟩⟩]
  rw [Finset.sum_congr rfl hterm,
    sum_range_affine_mod hm isCoprime_one_left k
      (fun u ↦ bernoulliTwoPoly (r / (m : ℝ) + (u : ℝ) / (m : ℝ))),
    bernoulliTwoPoly_raabe hm (r / (m : ℝ)), mul_div_cancel₀ r hm0]
  rfl

/-- Rational Raabe distribution identity on $\mathbb{Q}$. -/
theorem ratPeriodicBernoulliTwo_raabe {m : ℕ} (hm : 1 ≤ m) (q : ℚ) :
    (∑ j ∈ Finset.range m, ratPeriodicBernoulliTwo (q + (j : ℚ) / (m : ℚ))) =
      1 / (m : ℚ) * ratPeriodicBernoulliTwo ((m : ℚ) * q) := by
  apply Rat.cast_injective (α := ℝ)
  push_cast
  have hterm : ∀ j ∈ Finset.range m,
      (ratPeriodicBernoulliTwo (q + (j : ℚ) / (m : ℚ)) : ℝ) =
        periodicBernoulliTwo ((q : ℝ) + (j : ℝ) / (m : ℝ)) := by
    intro j _hj
    rw [← periodicBernoulliTwo_ratCast]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hterm, periodicBernoulliTwo_raabe hm (q : ℝ),
    ← periodicBernoulliTwo_ratCast]
  push_cast
  rfl

/-- Two-dimensional torsion-grid Raabe identity cancelling the $m^{-1}$ scalar factor. -/
theorem periodicBernoulliTwo_two_dim_raabe {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (∑ i ∈ Finset.range m, ∑ _j ∈ Finset.range m,
        periodicBernoulliTwo (x + (i : ℝ) / (m : ℝ))) =
      periodicBernoulliTwo ((m : ℝ) * x) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner : ∀ i ∈ Finset.range m,
      (∑ _j ∈ Finset.range m, periodicBernoulliTwo (x + (i : ℝ) / (m : ℝ))) =
        (m : ℝ) * periodicBernoulliTwo (x + (i : ℝ) / (m : ℝ)) := by
    intro i _hi
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, periodicBernoulliTwo_raabe hm x]
  field_simp [hm0]

/-! ### 2. Smoothing Multipliers, $24$-Divisibility, and $\frac{1}{N}\mathbb{Z}$-Integrality -/

/-- A **Kato smoothing multiplier** of level $N \ge 2$ is an integer $c$ coprime to $6$ and to $N$
with $\lvert c \rvert > 1$. -/
structure SmoothingMultiplier (N : ℕ) where
  /-- Level lower bound $N \ge 2$. -/
  level_ge_two : 2 ≤ N
  /-- Underlying auxiliary smoothing integer $c \in \mathbb{Z}$. -/
  val : ℤ
  /-- Coprimality $\gcd(c, 6) = 1$, clearing the $12$-denominators of $B_2 / 2$. -/
  coprime_six : IsCoprime val 6
  /-- Coprimality $\gcd(c, N) = 1$, ensuring invertibility on $N$-torsion residue classes. -/
  coprime_level : IsCoprime val (N : ℤ)
  /-- Non-degeneracy $\lvert c \rvert > 1$, preventing annihilation against Dirichlet characters. -/
  one_lt_abs : 1 < |val|

private def smoothingMultiplierLevelFiveSeven : SmoothingMultiplier 5 :=
  ⟨by omega, 7, ⟨1, -1, by norm_num⟩, ⟨-2, 3, by norm_num⟩, by norm_num⟩

private def smoothingMultiplierLevelSevenFive : SmoothingMultiplier 7 :=
  ⟨by omega, 5, ⟨-1, 1, by norm_num⟩, ⟨3, -2, by norm_num⟩, by norm_num⟩

/-- Canonical Kato smoothing multiplier $c = 6N + 1$ valid for every level $N \ge 2$. -/
def smoothingMultiplierSixMulAddOne {N : ℕ} (hN : 2 ≤ N) : SmoothingMultiplier N :=
  ⟨hN, 6 * (N : ℤ) + 1, ⟨1, -(N : ℤ), by ring⟩, ⟨1, -6, by ring⟩, by
    rw [abs_of_pos (by omega)]
    omega⟩

/-- The $c$-smoothed periodic second Bernoulli function on $\mathbb{R}$. -/
def smoothedBernoulliTwo (c : ℤ) (x : ℝ) : ℝ :=
  (c : ℝ) ^ 2 * periodicBernoulliTwo x - periodicBernoulliTwo ((c : ℝ) * x)

/-- The $c$-smoothed periodic second Bernoulli function on $\mathbb{Q}$. -/
def ratSmoothedBernoulliTwo (c : ℤ) (q : ℚ) : ℚ :=
  (c : ℚ) ^ 2 * ratPeriodicBernoulliTwo q - ratPeriodicBernoulliTwo ((c : ℚ) * q)

/-- Compatibility of `smoothedBernoulliTwo` with $\mathbb{Q} \hookrightarrow \mathbb{R}$. -/
theorem smoothedBernoulliTwo_ratCast (c : ℤ) (q : ℚ) :
    smoothedBernoulliTwo c (q : ℝ) = (ratSmoothedBernoulliTwo c q : ℝ) := by
  unfold smoothedBernoulliTwo ratSmoothedBernoulliTwo
  push_cast
  rw [periodicBernoulliTwo_ratCast, ← Rat.cast_intCast c, ← Rat.cast_mul,
    periodicBernoulliTwo_ratCast]

/-- At $c = 1$, the smoothed periodic second Bernoulli function vanishes identically. -/
@[scoped simp] theorem smoothedBernoulliTwo_one (x : ℝ) : smoothedBernoulliTwo 1 x = 0 := by
  simp [smoothedBernoulliTwo]

/-- **Auxiliary-$(c, d)$ cocycle symmetry** of `smoothedBernoulliTwo`. -/
theorem smoothedBernoulliTwo_c_d_symmetry (c d : ℤ) (x : ℝ) :
    (d : ℝ) ^ 2 * smoothedBernoulliTwo c x - smoothedBernoulliTwo c ((d : ℝ) * x) =
      (c : ℝ) ^ 2 * smoothedBernoulliTwo d x - smoothedBernoulliTwo d ((c : ℝ) * x) := by
  unfold smoothedBernoulliTwo
  have hmul : (c : ℝ) * ((d : ℝ) * x) = (d : ℝ) * ((c : ℝ) * x) := by ring
  rw [hmul]
  ring

/-- Every integer $c$ coprime to $6$ satisfies $24 \mid (c^2 - 1)$. -/
theorem twenty_four_dvd_sq_sub_one_of_isCoprime {c : ℤ} (hc : IsCoprime c 6) :
    (24 : ℤ) ∣ c ^ 2 - 1 := by
  rcases hc with ⟨u, v, huv⟩
  have hnot2 : ¬ ((2 : ℤ) ∣ c) := by
    rintro ⟨k, rfl⟩
    have heven : (2 : ℤ) ∣ u * (2 * k) + v * 6 := ⟨u * k + v * 3, by ring⟩
    rw [huv] at heven
    omega
  have hnot3 : ¬ ((3 : ℤ) ∣ c) := by
    rintro ⟨k, rfl⟩
    have hdiv3 : (3 : ℤ) ∣ u * (3 * k) + v * 6 := ⟨u * k + v * 2, by ring⟩
    rw [huv] at hdiv3
    omega
  have hdiv8 : (8 : ℤ) ∣ c ^ 2 - 1 := by
    have hc_eq : c = 2 * (c / 2) + 1 := by omega
    rw [hc_eq]
    rcases Int.even_or_odd (c / 2) with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht]
      exact ⟨2 * t ^ 2 + t, by ring⟩
    · rw [ht]
      exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  have hdiv3_sq : (3 : ℤ) ∣ c ^ 2 - 1 := by
    rcases (by omega : c % 3 = 1 ∨ c % 3 = 2) with hm1 | hm2
    · have hc_eq : c = 3 * (c / 3) + 1 := by omega
      rw [hc_eq]
      exact ⟨3 * (c / 3) ^ 2 + 2 * (c / 3), by ring⟩
    · have hc_eq : c = 3 * (c / 3) + 2 := by omega
      rw [hc_eq]
      exact ⟨3 * (c / 3) ^ 2 + 4 * (c / 3) + 1, by ring⟩
  have hcop83 : IsCoprime (8 : ℤ) 3 := ⟨-1, 3, by norm_num⟩
  simpa using hcop83.mul_dvd hdiv8 hdiv3_sq

/-- Every integer $c$ coprime to $6$ satisfies $6 \mid (c^2 - 1)$. -/
theorem six_dvd_sq_sub_one_of_isCoprime {c : ℤ} (hc : IsCoprime c 6) :
    (6 : ℤ) ∣ c ^ 2 - 1 := by
  rcases twenty_four_dvd_sq_sub_one_of_isCoprime hc with ⟨k, hk⟩
  exact ⟨4 * k, by linarith⟩

/-- At the cusp $q = 0$, ${}_c\widetilde{B}_2(0) = (c^2 - 1) / 6 \in 4\mathbb{Z}$ when
$\gcd(c, 6) = 1$. -/
theorem ratSmoothedBernoulliTwo_zero_eq_intCast {c : ℤ} (hc : IsCoprime c 6) :
    ∃ m : ℤ, ratSmoothedBernoulliTwo c 0 = (4 * m : ℤ) := by
  rcases twenty_four_dvd_sq_sub_one_of_isCoprime hc with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  unfold ratSmoothedBernoulliTwo ratPeriodicBernoulliTwo ratBernoulliTwoPoly
  rw [mul_zero, Int.fract_zero]
  have hmQ : ((c : ℚ) ^ 2 - 1) = 24 * (m : ℚ) := by exact_mod_cast hm
  push_cast
  linarith

private lemma fract_intCast_div_natCast {N : ℕ} (hN : 1 ≤ N) (b : ℤ) :
    Int.fract ((b : ℚ) / (N : ℚ)) = (((b % (N : ℤ) : ℤ) : ℚ)) / (N : ℚ) := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNZ : (N : ℤ) ≠ 0 := by omega
  have hNposZ : (0 : ℤ) < (N : ℤ) := by omega
  let q : ℤ := b / (N : ℤ)
  let r : ℤ := b % (N : ℤ)
  have hb : b = (N : ℤ) * q + r := (Int.mul_ediv_add_emod b (N : ℤ)).symm
  have hnn : 0 ≤ (r : ℚ) / (N : ℚ) := by
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Int.emod_nonneg b hNZ
    positivity
  have hlt1 : (r : ℚ) / (N : ℚ) < 1 := by
    have hrlt : (r : ℚ) < (N : ℚ) := by exact_mod_cast Int.emod_lt_of_pos b hNposZ
    exact (div_lt_one (by positivity)).mpr hrlt
  refine Int.fract_eq_iff.mpr ⟨hnn, hlt1, ⟨q, ?_⟩⟩
  have hbQ : (b : ℚ) = (N : ℚ) * (q : ℚ) + (r : ℚ) := by exact_mod_cast hb
  rw [hbQ]
  field_simp [hN0]
  ring

/-- **$\frac{1}{N}\mathbb{Z}$-integrality of smoothed cusp valuations**:
for $\gcd(c, 6) = 1$, $N \ge 1$, and $a \in \mathbb{Z}$, one has
$N \cdot \frac{1}{2} {}_c\widetilde{B}_2(a/N) \in \mathbb{Z}$. -/
theorem exists_int_half_ratSmoothedBernoulliTwo_torsion {c : ℤ} (hc : IsCoprime c 6)
    {N : ℕ} (hN : 1 ≤ N) (a : ℤ) :
    ∃ z : ℤ, (N : ℚ) * (1 / 2 * ratSmoothedBernoulliTwo c ((a : ℚ) / (N : ℚ))) = (z : ℚ) := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let r : ℤ := a % (N : ℤ)
  let s : ℤ := (c * a) % (N : ℤ)
  have hr_fr : Int.fract ((a : ℚ) / (N : ℚ)) = (r : ℚ) / (N : ℚ) := fract_intCast_div_natCast hN a
  have hs_fr : Int.fract ((c : ℚ) * ((a : ℚ) / (N : ℚ))) = (s : ℚ) / (N : ℚ) := by
    have hmul : (c : ℚ) * ((a : ℚ) / (N : ℚ)) = (((c * a : ℤ) : ℚ)) / (N : ℚ) := by
      push_cast
      ring
    rw [hmul]
    exact fract_intCast_div_natCast hN (c * a)
  have hdvd_crs : (N : ℤ) ∣ c * r - s := by
    have hmod : (c * r) % (N : ℤ) = s := by
      dsimp [r, s]
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    refine Int.dvd_of_emod_eq_zero ?_
    rw [Int.sub_emod, hmod]
    simp [s]
  rcases hdvd_crs with ⟨k, hk⟩
  have hs_eq : s = c * r - (N : ℤ) * k := by linarith
  rcases twenty_four_dvd_sq_sub_one_of_isCoprime hc with ⟨m, hm⟩
  rcases Int.even_mul_pred_self c with ⟨uc, huc⟩
  rcases Int.even_mul_succ_self k with ⟨uk, huk⟩
  refine ⟨c * r * k - r * uc - (N : ℤ) * uk + 2 * (N : ℤ) * m, ?_⟩
  unfold ratSmoothedBernoulliTwo ratPeriodicBernoulliTwo
  rw [hr_fr, hs_fr]
  unfold ratBernoulliTwoPoly
  have hsQ : (s : ℚ) = (c : ℚ) * (r : ℚ) - (N : ℚ) * (k : ℚ) := by exact_mod_cast hs_eq
  have hmQ : (c : ℚ) ^ 2 - 1 = 24 * (m : ℚ) := by exact_mod_cast hm
  have hucQ : (c : ℚ) * ((c : ℚ) - 1) = 2 * (uc : ℚ) := by
    exact_mod_cast (by linarith : c * (c - 1) = 2 * uc)
  have hukQ : (k : ℚ) * ((k : ℚ) + 1) = 2 * (uk : ℚ) := by
    exact_mod_cast (by linarith : k * (k + 1) = 2 * uk)
  rw [hsQ]
  push_cast
  field_simp [hN0]
  linear_combination
    (N : ℚ) ^ 2 * hmQ - 6 * (N : ℚ) * (r : ℚ) * hucQ - 6 * (N : ℚ) ^ 2 * hukQ

private lemma sum_range_coprime_mul_mod {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 1 ≤ m)
    {c : ℤ} (hc : IsCoprime c (m : ℤ)) (g : ℕ → M) :
    (∑ i ∈ Finset.range m, g ((c * (i : ℤ)) % (m : ℤ)).toNat) = ∑ u ∈ Finset.range m, g u := by
  simpa using sum_range_affine_mod hm hc 0 g

/-- **Two-dimensional horizontal distribution for `smoothedBernoulliTwo`**. -/
theorem smoothedBernoulliTwo_two_dim_distribution {m : ℕ} (hm : 1 ≤ m) {c : ℤ}
    (hc : IsCoprime c (m : ℤ)) (x : ℝ) :
    (∑ i ∈ Finset.range m, ∑ _j ∈ Finset.range m,
        smoothedBernoulliTwo c (x + (i : ℝ) / (m : ℝ))) =
      smoothedBernoulliTwo c ((m : ℝ) * x) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmZ : (0 : ℤ) < (m : ℤ) := by omega
  unfold smoothedBernoulliTwo
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [periodicBernoulliTwo_two_dim_raabe hm x]
  congr 1
  have hinner : ∀ i ∈ Finset.range m,
      (∑ _j ∈ Finset.range m, periodicBernoulliTwo ((c : ℝ) * (x + (i : ℝ) / (m : ℝ)))) =
        (m : ℝ) * periodicBernoulliTwo ((c : ℝ) * x +
          (((c * (i : ℤ)) % (m : ℤ)).toNat : ℝ) / (m : ℝ)) := by
    intro i _hi
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1
    let q : ℤ := (c * (i : ℤ)) / (m : ℤ)
    let u : ℕ := ((c * (i : ℤ)) % (m : ℤ)).toNat
    have huZ : (u : ℤ) = (c * (i : ℤ)) % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
    have hdivR : (c : ℝ) * (i : ℝ) = (m : ℝ) * (q : ℝ) + (u : ℝ) := by
      have hdivZ : c * (i : ℤ) = (m : ℤ) * q + (u : ℤ) := by
        rw [huZ]
        exact (Int.mul_ediv_add_emod (c * (i : ℤ)) (m : ℤ)).symm
      exact_mod_cast hdivZ
    have hshift : (c : ℝ) * (x + (i : ℝ) / (m : ℝ)) =
        ((c : ℝ) * x + (u : ℝ) / (m : ℝ)) + (q : ℝ) := by
      field_simp [hm0]
      linear_combination hdivR
    rw [hshift, periodicBernoulliTwo_add_intCast]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
    sum_range_coprime_mul_mod hm hc
      (fun u ↦ periodicBernoulliTwo ((c : ℝ) * x + (u : ℝ) / (m : ℝ))),
    periodicBernoulliTwo_raabe hm ((c : ℝ) * x)]
  have hcomm : (m : ℝ) * ((c : ℝ) * x) = (c : ℝ) * ((m : ℝ) * x) := by ring
  rw [hcomm]
  field_simp [hm0]

-- Sharpness witness at c = 2: without 2 ∤ c, ₂B̃₂(0) = 1/2 ∉ ℤ.
example (z : ℤ) : ratSmoothedBernoulliTwo 2 0 ≠ (z : ℚ) := by
  have hval : ratSmoothedBernoulliTwo 2 0 = 1 / 2 := by
    unfold ratSmoothedBernoulliTwo ratPeriodicBernoulliTwo ratBernoulliTwoPoly
    rw [mul_zero, Int.fract_zero]
    norm_num
  rw [hval]
  intro hEq
  have h2Z : (1 : ℤ) = 2 * z := by exact_mod_cast (by linarith : (1 : ℚ) = 2 * (z : ℚ))
  omega

-- Sharpness witness at c = 3: without 3 ∤ c, ₃B̃₂(0) = 4/3 ∉ ℤ.
example (z : ℤ) : ratSmoothedBernoulliTwo 3 0 ≠ (z : ℚ) := by
  have hval : ratSmoothedBernoulliTwo 3 0 = 4 / 3 := by
    unfold ratSmoothedBernoulliTwo ratPeriodicBernoulliTwo ratBernoulliTwoPoly
    rw [mul_zero, Int.fract_zero]
    norm_num
  rw [hval]
  intro hEq
  have h3Z : (4 : ℤ) = 3 * z := by exact_mod_cast (by linarith : (4 : ℚ) = 3 * (z : ℚ))
  omega

-- Concrete rational value ₇B̃₂(1/5) = 2/5 for (N, c) = (5, 7).
example : ratSmoothedBernoulliTwo smoothingMultiplierLevelFiveSeven.val (1 / 5) = 2 / 5 := by
  change ratSmoothedBernoulliTwo 7 (1 / 5) = 2 / 5
  unfold ratSmoothedBernoulliTwo ratPeriodicBernoulliTwo ratBernoulliTwoPoly
  have hfr1 : Int.fract (1 / 5 : ℚ) = 1 / 5 := by
    simpa using fract_intCast_div_natCast (by omega : 1 ≤ 5) 1
  have hfr2 : Int.fract (((7 : ℤ) : ℚ) * (1 / 5 : ℚ)) = 2 / 5 := by
    have h75 : ((7 : ℤ) : ℚ) * (1 / 5 : ℚ) = (7 : ℤ) / (5 : ℕ) := by norm_num
    rw [h75, fract_intCast_div_natCast (by omega : 1 ≤ 5) 7]
    norm_num
  rw [hfr1, hfr2]
  norm_num

-- Concrete rational value ₅B̃₂(1/7) = 8/7 for (N, c) = (7, 5).
example : ratSmoothedBernoulliTwo smoothingMultiplierLevelSevenFive.val (1 / 7) = 8 / 7 := by
  change ratSmoothedBernoulliTwo 5 (1 / 7) = 8 / 7
  unfold ratSmoothedBernoulliTwo ratPeriodicBernoulliTwo ratBernoulliTwoPoly
  have hfr1 : Int.fract (1 / 7 : ℚ) = 1 / 7 := by
    simpa using fract_intCast_div_natCast (by omega : 1 ≤ 7) 1
  have hfr2 : Int.fract (((5 : ℤ) : ℚ) * (1 / 7 : ℚ)) = 5 / 7 := by
    have h57 : ((5 : ℤ) : ℚ) * (1 / 7 : ℚ) = (5 : ℤ) / (7 : ℕ) := by norm_num
    rw [h57, fract_intCast_div_natCast (by omega : 1 ≤ 7) 5]
    norm_num
  rw [hfr1, hfr2]
  norm_num

/-! ### 3. Smoothed Cyclotomic Circular $S$-Units and Horizontal Norm Compatibility -/

private lemma complexRoot_ne_zero (N : ℕ) : TauCeti.Cyclotomic.complexRoot N ≠ 0 := by
  rw [TauCeti.Cyclotomic.complexRoot_def]
  exact Complex.exp_ne_zero _

private lemma complexRoot_pow_eq_one {N : ℕ} (hN : N ≠ 0) :
    TauCeti.Cyclotomic.complexRoot N ^ N = 1 := by
  have : NeZero N := ⟨hN⟩
  exact (TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot (e := N)).pow_eq_one

/-- Compatibility $\zeta_{M p}^{p k} = \zeta_M^k$ across level $M \mid M p$ for
`TauCeti.Cyclotomic.complexRoot`. -/
theorem complexRoot_mul_zpow (M p : ℕ) (hp : p ≠ 0) (k : ℤ) :
    TauCeti.Cyclotomic.complexRoot (M * p) ^ ((p : ℤ) * k) =
      TauCeti.Cyclotomic.complexRoot M ^ k := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [TauCeti.Cyclotomic.complexRoot_def, TauCeti.Cyclotomic.complexRoot_def,
    ← Complex.exp_int_mul, ← Complex.exp_int_mul]
  congr 1
  push_cast
  field_simp [hpC]

/-- Periodicity $\zeta_N^{a + k N} = \zeta_N^a$ for `TauCeti.Cyclotomic.complexRoot`. -/
theorem complexRoot_zpow_add_mul {N : ℕ} (hN : N ≠ 0) (a k : ℤ) :
    TauCeti.Cyclotomic.complexRoot N ^ (a + k * (N : ℤ)) =
      TauCeti.Cyclotomic.complexRoot N ^ a := by
  rw [zpow_add₀ (complexRoot_ne_zero N), mul_comm k (N : ℤ), zpow_mul, zpow_natCast,
    complexRoot_pow_eq_one hN, one_zpow, mul_one]

/-- Nonvanishing $1 - \zeta_N^b \neq 0$ whenever $N \ge 2$ and $N \nmid b$. -/
theorem one_sub_complexRoot_zpow_ne_zero {N : ℕ} (hN : 2 ≤ N) {b : ℤ}
    (hb : ¬ ((N : ℤ) ∣ b)) : 1 - TauCeti.Cyclotomic.complexRoot N ^ b ≠ 0 := by
  have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩
  have hNZ : (0 : ℤ) < (N : ℤ) := by omega
  intro hsub
  have hpow1 : TauCeti.Cyclotomic.complexRoot N ^ b = 1 := (sub_eq_zero.mp hsub).symm
  let r : ℕ := (b % (N : ℤ)).toNat
  have hrZ : (r : ℤ) = b % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg b hNZ.ne')
  have hb_eq : b = (r : ℤ) + (b / (N : ℤ)) * (N : ℤ) := by
    have hdiv := (Int.mul_ediv_add_emod b (N : ℤ)).symm
    linarith
  rw [hb_eq, complexRoot_zpow_add_mul hN0, zpow_natCast] at hpow1
  have hr_dvd : N ∣ r :=
    (TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot (e := N)).dvd_of_pow_eq_one r hpow1
  have hr_lt : r < N := by
    have hlt := Int.emod_lt_of_pos b hNZ
    omega
  have hr0 : r = 0 := Nat.eq_zero_of_dvd_of_lt hr_dvd hr_lt
  exact hb (Int.dvd_of_emod_eq_zero (by omega))

/-- Canonical root-of-unity unit $\zeta_M \in (\mathbb{Z}[\zeta_M])^\times$ inside
`TauCeti.Cyclotomic M` for $M \ge 1$. -/
def cyclotomicZetaUnit {M : ℕ} (hM : 1 ≤ M) : (TauCeti.Cyclotomic M)ˣ where
  val := TauCeti.Cyclotomic.zeta M
  inv := TauCeti.Cyclotomic.zeta M ^ (M - 1)
  val_inv := by
    have : NeZero M := ⟨by omega⟩
    apply TauCeti.Cyclotomic.complexEmbedding_injective (e := M)
    rw [map_mul, map_pow, map_one, TauCeti.Cyclotomic.complexEmbedding_zeta,
      ← pow_succ', Nat.sub_add_cancel hM, complexRoot_pow_eq_one (by omega)]
  inv_val := by
    have : NeZero M := ⟨by omega⟩
    apply TauCeti.Cyclotomic.complexEmbedding_injective (e := M)
    rw [map_mul, map_pow, map_one, TauCeti.Cyclotomic.complexEmbedding_zeta,
      ← pow_succ, Nat.sub_add_cancel hM, complexRoot_pow_eq_one (by omega)]

/-- Coercion of `cyclotomicZetaUnit` to `TauCeti.Cyclotomic M`. -/
@[scoped simp] theorem coe_cyclotomicZetaUnit {M : ℕ} (hM : 1 ≤ M) :
    ((cyclotomicZetaUnit hM : (TauCeti.Cyclotomic M)ˣ) : TauCeti.Cyclotomic M) =
      TauCeti.Cyclotomic.zeta M := by
  unfold cyclotomicZetaUnit
  rfl

/-- Compatibility of integer powers of `cyclotomicZetaUnit` with
`TauCeti.Cyclotomic.complexEmbedding`. -/
theorem complexEmbedding_cyclotomicZetaUnit_zpow {M : ℕ} (hM : 1 ≤ M) [NeZero M] (b : ℤ) :
    TauCeti.Cyclotomic.complexEmbedding
        (((cyclotomicZetaUnit hM ^ b : (TauCeti.Cyclotomic M)ˣ) : TauCeti.Cyclotomic M)) =
      TauCeti.Cyclotomic.complexRoot M ^ b := by
  let f : TauCeti.Cyclotomic M →* ℂ :=
    (TauCeti.Cyclotomic.complexEmbedding (e := M) : TauCeti.Cyclotomic M →+* ℂ)
  have hmap : ((Units.map f (cyclotomicZetaUnit hM ^ b) : ℂˣ) : ℂ) =
      TauCeti.Cyclotomic.complexEmbedding
        (((cyclotomicZetaUnit hM ^ b : (TauCeti.Cyclotomic M)ˣ) : TauCeti.Cyclotomic M)) := rfl
  rw [← hmap, map_zpow, Units.val_zpow_eq_zpow_val]
  congr 1
  exact TauCeti.Cyclotomic.complexEmbedding_zeta

/-- **Cyclotomic $S$-unit theorem in $\mathbb{Z}[\zeta_M, 1/M]$**:
for $M \ge 2$ and $M \nmid b$, the image of $1 - \zeta_M^b$ in
`Localization.Away (M : TauCeti.Cyclotomic M)` is a unit. -/
theorem isUnit_one_sub_zeta_zpow_away {M : ℕ} (hM : 2 ≤ M) {b : ℤ} (hb : ¬ ((M : ℤ) ∣ b)) :
    IsUnit (algebraMap (TauCeti.Cyclotomic M) (Localization.Away (M : TauCeti.Cyclotomic M))
      (1 - ((cyclotomicZetaUnit (by omega : 1 ≤ M) ^ b : (TauCeti.Cyclotomic M)ˣ) :
        TauCeti.Cyclotomic M))) := by
  have hM0 : M ≠ 0 := by omega
  have : NeZero M := ⟨hM0⟩
  set ζ : TauCeti.Cyclotomic M :=
    ((cyclotomicZetaUnit (by omega : 1 ≤ M) ^ b : (TauCeti.Cyclotomic M)ˣ) : TauCeti.Cyclotomic M)
  have hgeom0 : ∑ k ∈ Finset.range M, ζ ^ k = 0 := by
    apply TauCeti.Cyclotomic.complexEmbedding_injective (e := M)
    rw [map_sum, map_zero]
    have hterm : ∀ k ∈ Finset.range M,
        TauCeti.Cyclotomic.complexEmbedding (ζ ^ k) =
          (TauCeti.Cyclotomic.complexRoot M ^ b) ^ k := by
      intro k _hk
      rw [map_pow, complexEmbedding_cyclotomicZetaUnit_zpow (by omega : 1 ≤ M) b]
    rw [Finset.sum_congr rfl hterm]
    have hsub_ne : 1 - TauCeti.Cyclotomic.complexRoot M ^ b ≠ 0 :=
      one_sub_complexRoot_zpow_ne_zero hM hb
    have hζM : (TauCeti.Cyclotomic.complexRoot M ^ b) ^ M = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm b (M : ℤ), zpow_mul, zpow_natCast,
        complexRoot_pow_eq_one hM0, one_zpow]
    have hmul : (TauCeti.Cyclotomic.complexRoot M ^ b - 1) *
        (∑ k ∈ Finset.range M, (TauCeti.Cyclotomic.complexRoot M ^ b) ^ k) = 0 := by
      rw [mul_comm, geom_sum_mul, hζM, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left fun h0 ↦ hsub_ne (by linear_combination -h0)
  let S : TauCeti.Cyclotomic M := ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range j, ζ ^ k
  have hterm : ∀ j ∈ Finset.range M, (1 - ζ) * (∑ k ∈ Finset.range j, ζ ^ k) = 1 - ζ ^ j := by
    intro j _hj
    linear_combination -(geom_sum_mul ζ j)
  have htelescope : (1 - ζ) * S = (M : TauCeti.Cyclotomic M) := by
    dsimp [S]
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hgeom0, sub_zero]
  have hloc :
      algebraMap (TauCeti.Cyclotomic M) (Localization.Away (M : TauCeti.Cyclotomic M)) (1 - ζ) *
        algebraMap (TauCeti.Cyclotomic M) (Localization.Away (M : TauCeti.Cyclotomic M)) S =
      algebraMap (TauCeti.Cyclotomic M) (Localization.Away (M : TauCeti.Cyclotomic M))
        (M : TauCeti.Cyclotomic M) := by
    rw [← map_mul, htelescope]
  have hMunit :
      IsUnit (algebraMap (TauCeti.Cyclotomic M) (Localization.Away (M : TauCeti.Cyclotomic M))
        (M : TauCeti.Cyclotomic M)) :=
    IsLocalization.Away.algebraMap_isUnit (M : TauCeti.Cyclotomic M)
  rw [← hloc] at hMunit
  exact isUnit_of_mul_isUnit_left hMunit

/-- Canonical circular $S$-unit $1 - \zeta_M^b \in (\mathbb{Z}[\zeta_M, 1/M])^\times$ in
`Localization.Away (M : TauCeti.Cyclotomic M)`. -/
def circularAwayFactor {M : ℕ} (hM : 2 ≤ M) {b : ℤ} (hb : ¬ ((M : ℤ) ∣ b)) :
    (Localization.Away (M : TauCeti.Cyclotomic M))ˣ :=
  (isUnit_one_sub_zeta_zpow_away hM hb).unit

/-- Coercion of `circularAwayFactor` into `Localization.Away (M : TauCeti.Cyclotomic M)`. -/
@[scoped simp] theorem coe_circularAwayFactor {M : ℕ} (hM : 2 ≤ M) {b : ℤ}
    (hb : ¬ ((M : ℤ) ∣ b)) :
    ((circularAwayFactor hM hb : (Localization.Away (M : TauCeti.Cyclotomic M))ˣ) :
      Localization.Away (M : TauCeti.Cyclotomic M)) =
      algebraMap (TauCeti.Cyclotomic M) (Localization.Away (M : TauCeti.Cyclotomic M))
        (1 - ((cyclotomicZetaUnit (by omega : 1 ≤ M) ^ b : (TauCeti.Cyclotomic M)ˣ) :
          TauCeti.Cyclotomic M)) := by
  unfold circularAwayFactor
  simp

/-- Coprimality $\gcd(c, N) = 1$ preserves non-divisibility $N \nmid b \implies N \nmid cb$. -/
theorem not_dvd_mul_of_isCoprime {N : ℕ} {c b : ℤ} (hc : IsCoprime c (N : ℤ))
    (hb : ¬ ((N : ℤ) ∣ b)) : ¬ ((N : ℤ) ∣ c * b) := by
  intro hdvd
  rcases hc with ⟨u, v, huv⟩
  rcases hdvd with ⟨k, hk⟩
  exact hb ⟨u * k + v * b, by linear_combination -b * huv + u * hk⟩

/-- Canonical $c$-smoothed cyclotomic circular $S$-unit
${}_c \widetilde{u}_M(b) = (1 - \zeta_M^b)^{c^2} (1 - \zeta_M^{c b})^{-1} \in
(\mathbb{Z}[\zeta_M, 1/M])^\times$. -/
def smoothedCircularAwayUnit {M : ℕ} (hM : 2 ≤ M) {c : ℤ} (hc : IsCoprime c (M : ℤ))
    {b : ℤ} (hb : ¬ ((M : ℤ) ∣ b)) :
    (Localization.Away (M : TauCeti.Cyclotomic M))ˣ :=
  circularAwayFactor hM hb ^ (c ^ 2) * (circularAwayFactor hM (not_dvd_mul_of_isCoprime hc hb))⁻¹

/-- Canonical ring homomorphism $\mathbb{Z}[\zeta_M, 1/M] \to \mathbb{C}$ lifting
`TauCeti.Cyclotomic.complexEmbedding` via `IsLocalization.Away.lift`. -/
def cyclotomicAwayComplexEmbedding {M : ℕ} (hM : 2 ≤ M) :
    Localization.Away (M : TauCeti.Cyclotomic M) →+* ℂ :=
  have : NeZero M := ⟨by omega⟩
  IsLocalization.Away.lift (M : TauCeti.Cyclotomic M)
    (g := TauCeti.Cyclotomic.complexEmbedding (e := M))
    (by
      rw [map_natCast]
      exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))

/-- Un-smoothed complex circular factor $1 - \zeta_N^b \in \mathbb{C}^\times$ for
$N \ge 2, N \nmid b$. -/
def circularFactor {N : ℕ} (hN : 2 ≤ N) {b : ℤ} (hb : ¬ ((N : ℤ) ∣ b)) : ℂˣ :=
  Units.mk0 (1 - TauCeti.Cyclotomic.complexRoot N ^ b) (one_sub_complexRoot_zpow_ne_zero hN hb)

/-- Complex coercion of `circularFactor`. -/
@[scoped simp] theorem coe_circularFactor {N : ℕ} (hN : 2 ≤ N) {b : ℤ}
    (hb : ¬ ((N : ℤ) ∣ b)) :
    ((circularFactor hN hb : ℂˣ) : ℂ) = 1 - TauCeti.Cyclotomic.complexRoot N ^ b := by
  unfold circularFactor
  rfl

/-- The $c$-smoothed cyclotomic circular unit
${}_c u_N(b) = (1 - \zeta_N^b)^{c^2} / (1 - \zeta_N^{cb}) \in \mathbb{C}^\times$. -/
def smoothedCircularUnit {N : ℕ} (hN : 2 ≤ N) {c : ℤ} (hc : IsCoprime c (N : ℤ))
    {b : ℤ} (hb : ¬ ((N : ℤ) ∣ b)) : ℂˣ :=
  circularFactor hN hb ^ (c ^ 2) * (circularFactor hN (not_dvd_mul_of_isCoprime hc hb))⁻¹

/-- Complex coercion of `smoothedCircularUnit`. -/
@[scoped simp] theorem coe_smoothedCircularUnit {N : ℕ} (hN : 2 ≤ N)
    {c : ℤ} (hc : IsCoprime c (N : ℤ)) {b : ℤ} (hb : ¬ ((N : ℤ) ∣ b)) :
    ((smoothedCircularUnit hN hc hb : ℂˣ) : ℂ) =
      (1 - TauCeti.Cyclotomic.complexRoot N ^ b) ^ (c ^ 2) *
        (1 - TauCeti.Cyclotomic.complexRoot N ^ (c * b))⁻¹ := by
  unfold smoothedCircularUnit circularFactor
  simp

/-- The canonical embedding $\mathbb{Z}[\zeta_M, 1/M] \to \mathbb{C}$ sends
`circularAwayFactor hM hb` to `circularFactor hM hb`. -/
theorem map_circularAwayFactor {M : ℕ} (hM : 2 ≤ M) {b : ℤ} (hb : ¬ ((M : ℤ) ∣ b)) :
    Units.map (cyclotomicAwayComplexEmbedding hM : _ →* ℂ) (circularAwayFactor hM hb) =
      circularFactor hM hb := by
  have : NeZero M := ⟨by omega⟩
  ext
  change cyclotomicAwayComplexEmbedding hM (circularAwayFactor hM hb : _) = _
  rw [coe_circularAwayFactor, coe_circularFactor]
  unfold cyclotomicAwayComplexEmbedding
  rw [IsLocalization.Away.lift_eq, map_sub, map_one,
    complexEmbedding_cyclotomicZetaUnit_zpow (by omega : 1 ≤ M) b]

/-- The canonical embedding $\mathbb{Z}[\zeta_M, 1/M] \to \mathbb{C}$ sends
`smoothedCircularAwayUnit hM hc hb` to `smoothedCircularUnit hM hc hb`. -/
theorem map_smoothedCircularAwayUnit {M : ℕ} (hM : 2 ≤ M) {c : ℤ}
    (hc : IsCoprime c (M : ℤ)) {b : ℤ} (hb : ¬ ((M : ℤ) ∣ b)) :
    Units.map (cyclotomicAwayComplexEmbedding hM : _ →* ℂ)
        (smoothedCircularAwayUnit hM hc hb) =
      smoothedCircularUnit hM hc hb := by
  unfold smoothedCircularAwayUnit smoothedCircularUnit
  rw [map_mul, map_zpow, map_inv, map_circularAwayFactor, map_circularAwayFactor]

/-- **Auxiliary-$(c, d)$ cocycle symmetry in $\mathbb{Z}[\zeta_M, 1/M]^\times$** for
`smoothedCircularAwayUnit`. -/
theorem smoothedCircularAwayUnit_c_d_symmetry {M : ℕ} (hM : 2 ≤ M)
    {c d : ℤ} (hc : IsCoprime c (M : ℤ)) (hd : IsCoprime d (M : ℤ))
    {b : ℤ} (hb : ¬ ((M : ℤ) ∣ b)) :
    smoothedCircularAwayUnit hM hc hb ^ (d ^ 2) *
        (smoothedCircularAwayUnit hM hc (not_dvd_mul_of_isCoprime hd hb))⁻¹ =
      smoothedCircularAwayUnit hM hd hb ^ (c ^ 2) *
        (smoothedCircularAwayUnit hM hd (not_dvd_mul_of_isCoprime hc hb))⁻¹ := by
  unfold smoothedCircularAwayUnit
  have hcd_eq :
      circularAwayFactor hM (not_dvd_mul_of_isCoprime hc (not_dvd_mul_of_isCoprime hd hb)) =
        circularAwayFactor hM (not_dvd_mul_of_isCoprime hd (not_dvd_mul_of_isCoprime hc hb)) := by
    ext
    rw [coe_circularAwayFactor, coe_circularAwayFactor]
    have hcd : c * (d * b) = d * (c * b) := by ring
    rw [hcd]
  rw [hcd_eq, mul_zpow, mul_zpow, mul_inv_rev, mul_inv_rev, inv_inv,
    ← zpow_mul, ← zpow_mul, inv_zpow, inv_zpow]
  have hpow_comm : c ^ 2 * d ^ 2 = d ^ 2 * c ^ 2 := by ring
  rw [hpow_comm]
  set x := circularAwayFactor hM hb ^ (d ^ 2 * c ^ 2)
  set y := (circularAwayFactor hM (not_dvd_mul_of_isCoprime hc hb) ^ d ^ 2)⁻¹
  set z := (circularAwayFactor hM (not_dvd_mul_of_isCoprime hd hb) ^ c ^ 2)⁻¹
  set w := circularAwayFactor hM (not_dvd_mul_of_isCoprime hd (not_dvd_mul_of_isCoprime hc hb))
  ac_rfl

/-- **Auxiliary-$(c, d)$ cocycle symmetry in $\mathbb{C}^\times$** for `smoothedCircularUnit`. -/
theorem smoothedCircularUnit_c_d_symmetry {M : ℕ} (hM : 2 ≤ M)
    {c d : ℤ} (hc : IsCoprime c (M : ℤ)) (hd : IsCoprime d (M : ℤ))
    {b : ℤ} (hb : ¬ ((M : ℤ) ∣ b)) :
    smoothedCircularUnit hM hc hb ^ (d ^ 2) *
        (smoothedCircularUnit hM hc (not_dvd_mul_of_isCoprime hd hb))⁻¹ =
      smoothedCircularUnit hM hd hb ^ (c ^ 2) *
        (smoothedCircularUnit hM hd (not_dvd_mul_of_isCoprime hc hb))⁻¹ := by
  have h := congrArg (Units.map (cyclotomicAwayComplexEmbedding hM : _ →* ℂ))
    (smoothedCircularAwayUnit_c_d_symmetry hM hc hd hb)
  simpa only [map_mul, map_zpow, map_inv, map_smoothedCircularAwayUnit] using h

/-- Cyclotomic distribution factorization $\prod_{j=0}^{m-1} (1 - w \zeta_m^j) = 1 - w^m$. -/
theorem prod_one_sub_mul_complexRoot_pow {m : ℕ} (hm : 1 ≤ m) (w : ℂ) :
    (∏ j ∈ Finset.range m, (1 - w * TauCeti.Cyclotomic.complexRoot m ^ j)) = 1 - w ^ m := by
  by_cases hw : w = 0
  · subst hw
    simp [zero_pow (by omega : m ≠ 0)]
  · have hm_pos : 0 < m := by omega
    have : NeZero m := ⟨by omega⟩
    have hprim : IsPrimitiveRoot (TauCeti.Cyclotomic.complexRoot m) m :=
      TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot (e := m)
    have heval := congrArg (Polynomial.eval w⁻¹) (X_pow_sub_C_eq_prod hprim hm_pos (one_pow m))
    simp only [mul_one, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_prod] at heval
    have hmul : w ^ m * (w⁻¹ ^ m - 1) =
        w ^ m * ∏ j ∈ Finset.range m, (w⁻¹ - TauCeti.Cyclotomic.complexRoot m ^ j) :=
      congrArg (w ^ m * ·) heval
    have hwm : w ^ m = ∏ _j ∈ Finset.range m, w := by rw [Finset.prod_const, Finset.card_range]
    have hlhs : w ^ m * (w⁻¹ ^ m - 1) = 1 - w ^ m := by
      rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hw, one_pow]
    rw [hlhs] at hmul
    symm
    rw [hmul]
    conv_lhs =>
      lhs
      rw [hwm]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _hj ↦ ?_
    rw [mul_sub, mul_inv_cancel₀ hw]

/-- Non-divisibility $M \nmid a$ lifts to $M p \nmid (a + j M)$ for every $j \in \mathbb{N}$. -/
theorem not_dvd_lift_mul_level {M p : ℕ} {a : ℤ} (ha : ¬ ((M : ℤ) ∣ a)) (j : ℕ) :
    ¬ (((M * p : ℕ) : ℤ) ∣ a + (j : ℤ) * (M : ℤ)) := by
  rintro ⟨k, hk⟩
  apply ha
  refine ⟨(p : ℤ) * k - (j : ℤ), ?_⟩
  push_cast at hk
  linarith

/-- Coprimality $\gcd(c, M p) = 1$ implies $\gcd(c, M) = 1$. -/
theorem isCoprime_left_of_mul_nat {c : ℤ} {M p : ℕ}
    (hcMp : IsCoprime c ((M * p : ℕ) : ℤ)) : IsCoprime c (M : ℤ) := by
  rcases hcMp with ⟨u, v, huv⟩
  refine ⟨u, v * (p : ℤ), ?_⟩
  push_cast at huv
  linarith

private lemma isCoprime_right_of_mul_nat {c : ℤ} {M p : ℕ}
    (hcMp : IsCoprime c ((M * p : ℕ) : ℤ)) : IsCoprime c (p : ℤ) := by
  rcases hcMp with ⟨u, v, huv⟩
  refine ⟨u, v * (M : ℤ), ?_⟩
  push_cast at huv
  linarith

private lemma prod_range_coprime_mul_mod {G : Type*} [CommMonoid G] {m : ℕ} (hm : 1 ≤ m)
    {c : ℤ} (hc : IsCoprime c (m : ℤ)) (g : ℕ → G) :
    (∏ i ∈ Finset.range m, g ((c * (i : ℤ)) % (m : ℤ)).toNat) = ∏ u ∈ Finset.range m, g u := by
  have h := sum_range_coprime_mul_mod (M := Additive G) hm hc (fun u ↦ Additive.ofMul (g u))
  exact Additive.ofMul.injective (by simpa using h)

/-- Full fiber product $\prod_{j=0}^{p-1} {}_c u_{Mp}(a + jM) = {}_c u_M(a)$ whenever
$M \ge 2$, $p \ge 1$, $\gcd(c, Mp) = 1$, and $M \nmid a$. -/
theorem smoothedCircularUnit_full_lift_prod {M p : ℕ} (hM : 2 ≤ M) (hp : 1 ≤ p)
    {c : ℤ} (hcMp : IsCoprime c ((M * p : ℕ) : ℤ)) {a : ℤ} (ha : ¬ ((M : ℤ) ∣ a)) :
    (∏ j ∈ Finset.range p,
        smoothedCircularUnit (by nlinarith : 2 ≤ M * p) hcMp (not_dvd_lift_mul_level ha j)) =
      smoothedCircularUnit hM (isCoprime_left_of_mul_nat hcMp) ha := by
  have hp0 : p ≠ 0 := by omega
  have hMp0 : M * p ≠ 0 := by positivity
  have hpZ : (0 : ℤ) < (p : ℤ) := by omega
  have hcp : IsCoprime c (p : ℤ) := isCoprime_right_of_mul_nat hcMp
  ext
  change (Units.coeHom ℂ) (∏ j ∈ Finset.range p, _) = _
  rw [map_prod, coe_smoothedCircularUnit]
  have hprod_split :
      (∏ j ∈ Finset.range p,
          (Units.coeHom ℂ) (smoothedCircularUnit (by nlinarith : 2 ≤ M * p) hcMp
              (not_dvd_lift_mul_level ha j))) =
        (∏ j ∈ Finset.range p,
            (1 - TauCeti.Cyclotomic.complexRoot (M * p) ^ (a + (j : ℤ) * (M : ℤ)))) ^
            (c ^ 2) *
          (∏ j ∈ Finset.range p,
            (1 - TauCeti.Cyclotomic.complexRoot (M * p) ^ (c * (a + (j : ℤ) * (M : ℤ)))))⁻¹ := by
    simp only [Units.coeHom_apply, coe_smoothedCircularUnit, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib]
    congr 1
    rw [← Finset.prod_zpow]
  rw [hprod_split]
  have hterm1 : ∀ j ∈ Finset.range p,
      1 - TauCeti.Cyclotomic.complexRoot (M * p) ^ (a + (j : ℤ) * (M : ℤ)) =
        1 - TauCeti.Cyclotomic.complexRoot (M * p) ^ a *
          TauCeti.Cyclotomic.complexRoot p ^ j := by
    intro j _hj
    rw [zpow_add₀ (complexRoot_ne_zero (M * p))]
    congr 2
    rw [mul_comm (j : ℤ) (M : ℤ), Nat.mul_comm M p,
      complexRoot_mul_zpow p M (by omega) (j : ℤ), zpow_natCast]
  have hprod1 :
      (∏ j ∈ Finset.range p,
          (1 - TauCeti.Cyclotomic.complexRoot (M * p) ^ (a + (j : ℤ) * (M : ℤ)))) =
        1 - TauCeti.Cyclotomic.complexRoot M ^ a := by
    rw [Finset.prod_congr rfl hterm1,
      prod_one_sub_mul_complexRoot_pow hp (TauCeti.Cyclotomic.complexRoot (M * p) ^ a),
      ← zpow_natCast _ p, ← zpow_mul, mul_comm a (p : ℤ), complexRoot_mul_zpow M p hp0 a]
  have hterm2 : ∀ j ∈ Finset.range p,
      1 - TauCeti.Cyclotomic.complexRoot (M * p) ^ (c * (a + (j : ℤ) * (M : ℤ))) =
        1 - TauCeti.Cyclotomic.complexRoot (M * p) ^ (c * a) *
          TauCeti.Cyclotomic.complexRoot p ^ ((c * (j : ℤ)) % (p : ℤ)).toNat := by
    intro j _hj
    let q : ℤ := (c * (j : ℤ)) / (p : ℤ)
    let u : ℕ := ((c * (j : ℤ)) % (p : ℤ)).toNat
    have huZ : (u : ℤ) = (c * (j : ℤ)) % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
    have hcj : c * (j : ℤ) = (p : ℤ) * q + (u : ℤ) := by
      rw [huZ]
      exact (Int.mul_ediv_add_emod (c * (j : ℤ)) (p : ℤ)).symm
    have hexp : c * (a + (j : ℤ) * (M : ℤ)) =
        (c * a + (u : ℤ) * (M : ℤ)) + q * ((M * p : ℕ) : ℤ) := by
      push_cast
      linear_combination (M : ℤ) * hcj
    rw [hexp, complexRoot_zpow_add_mul hMp0, zpow_add₀ (complexRoot_ne_zero (M * p))]
    congr 2
    rw [mul_comm (u : ℤ) (M : ℤ), Nat.mul_comm M p,
      complexRoot_mul_zpow p M (by omega) (u : ℤ), zpow_natCast]
  have hprod2 :
      (∏ j ∈ Finset.range p,
          (1 - TauCeti.Cyclotomic.complexRoot (M * p) ^ (c * (a + (j : ℤ) * (M : ℤ))))) =
        1 - TauCeti.Cyclotomic.complexRoot M ^ (c * a) := by
    rw [Finset.prod_congr rfl hterm2,
      prod_range_coprime_mul_mod hp hcp
        (fun u ↦ 1 - TauCeti.Cyclotomic.complexRoot (M * p) ^ (c * a) *
          TauCeti.Cyclotomic.complexRoot p ^ u),
      prod_one_sub_mul_complexRoot_pow hp (TauCeti.Cyclotomic.complexRoot (M * p) ^ (c * a)),
      ← zpow_natCast _ p, ← zpow_mul, mul_comm (c * a) (p : ℤ),
      complexRoot_mul_zpow M p hp0 (c * a)]
  rw [hprod1, hprod2]

/-- An integer coprime to $M \ge 2$ is not divisible by $M$. -/
theorem not_dvd_of_isCoprime_ge_two {M : ℕ} (hM : 2 ≤ M) {a : ℤ}
    (ha : IsCoprime a (M : ℤ)) : ¬ ((M : ℤ) ∣ a) := by
  rintro ⟨k, rfl⟩
  rcases ha with ⟨u, v, huv⟩
  have hle : (M : ℤ) ≤ 1 := Int.le_of_dvd (by omega) ⟨u * k + v, by linear_combination -huv⟩
  omega

/-- If $\gcd(a, M) = 1$ and $p a' \equiv a \pmod{M}$, then $\gcd(a', M) = 1$. -/
theorem isCoprime_of_mul_sub_dvd {M p : ℕ} {a a' : ℤ} (ha : IsCoprime a (M : ℤ))
    (ha' : (M : ℤ) ∣ (p : ℤ) * a' - a) : IsCoprime a' (M : ℤ) := by
  rcases ha with ⟨u, v, huv⟩
  rcases ha' with ⟨k, hk⟩
  exact ⟨u * (p : ℤ), v - u * k, by linear_combination u * hk + huv⟩

/-- **Ramified horizontal norm compatibility ($p \mid M$)** with no Euler correction factor. -/
theorem smoothedCircularUnit_ramified_norm {M p : ℕ} (hM : 2 ≤ M) (hp : p.Prime)
    (hpM : p ∣ M) {c : ℤ} (hcMp : IsCoprime c ((M * p : ℕ) : ℤ))
    {a : ℤ} (ha : IsCoprime a (M : ℤ)) :
    (∀ j < p, IsCoprime (a + (j : ℤ) * (M : ℤ)) ((M * p : ℕ) : ℤ)) ∧
      (∏ j ∈ Finset.range p,
          smoothedCircularUnit (by nlinarith [hp.one_le] : 2 ≤ M * p) hcMp
            (not_dvd_lift_mul_level (not_dvd_of_isCoprime_ge_two hM ha) j)) =
        smoothedCircularUnit hM (isCoprime_left_of_mul_nat hcMp)
          (not_dvd_of_isCoprime_ge_two hM ha) := by
  refine ⟨?_, smoothedCircularUnit_full_lift_prod hM hp.one_le hcMp
    (not_dvd_of_isCoprime_ge_two hM ha)⟩
  intro j _hj
  have hcopM : IsCoprime (a + (j : ℤ) * (M : ℤ)) (M : ℤ) := by
    rcases ha with ⟨u, v, huv⟩
    exact ⟨u, v - u * (j : ℤ), by linear_combination huv⟩
  have hcop_p : IsCoprime (a + (j : ℤ) * (M : ℤ)) (p : ℤ) := by
    rcases hpM with ⟨k, rfl⟩
    exact isCoprime_left_of_mul_nat (M := p) (p := k) (by simpa [Nat.mul_comm] using hcopM)
  simpa [Nat.cast_mul] using hcopM.mul_right hcop_p

/-- **Unramified horizontal norm compatibility ($p \nmid M$)**:
excluding the unique $p$-divisible lift yields ${}_c u_M(a) \cdot {}_c u_M(a')^{-1}$. -/
theorem smoothedCircularUnit_unramified_euler_norm {M p : ℕ} (hM : 2 ≤ M) (hp : p.Prime)
    (hpM : ¬ (p ∣ M)) {c : ℤ} (hcMp : IsCoprime c ((M * p : ℕ) : ℤ))
    {a a' : ℤ} (ha : IsCoprime a (M : ℤ)) (ha' : (M : ℤ) ∣ (p : ℤ) * a' - a) :
    (∏ j ∈ (Finset.range p).filter (fun j : ℕ ↦ ¬ ((p : ℤ) ∣ a + (j : ℤ) * (M : ℤ))),
        smoothedCircularUnit (by nlinarith [hp.one_le] : 2 ≤ M * p) hcMp
          (not_dvd_lift_mul_level (not_dvd_of_isCoprime_ge_two hM ha) j)) =
      smoothedCircularUnit hM (isCoprime_left_of_mul_nat hcMp)
          (not_dvd_of_isCoprime_ge_two hM ha) *
        (smoothedCircularUnit hM (isCoprime_left_of_mul_nat hcMp)
          (not_dvd_of_isCoprime_ge_two hM (isCoprime_of_mul_sub_dvd ha ha')))⁻¹ := by
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  rcases (hp.coprime_iff_not_dvd.mpr hpM).isCoprime with ⟨up, vm, hupvm⟩
  let j₀ : ℕ := (((-a * vm) % (p : ℤ))).toNat
  have hj₀_lt : j₀ < p := by
    have hlt := Int.emod_lt_of_pos (-a * vm) hpZ
    omega
  have hj₀Z : (j₀ : ℤ) = (-a * vm) % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (-a * vm) hpZ.ne')
  have hj₀_dvd : (p : ℤ) ∣ a + (j₀ : ℤ) * (M : ℤ) := by
    let q : ℤ := (-a * vm) / (p : ℤ)
    have hdiv : -a * vm = (p : ℤ) * q + (j₀ : ℤ) := by
      rw [hj₀Z]
      exact (Int.mul_ediv_add_emod (-a * vm) (p : ℤ)).symm
    exact ⟨a * up - q * (M : ℤ), by linear_combination -a * hupvm - (M : ℤ) * hdiv⟩
  have hj₀_unique : ∀ j ∈ Finset.range p, ((p : ℤ) ∣ a + (j : ℤ) * (M : ℤ)) ↔ j = j₀ := by
    intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨?_, fun hEq ↦ hEq ▸ hj₀_dvd⟩
    intro hdvd
    have hdiff : (p : ℤ) ∣ ((j : ℤ) - (j₀ : ℤ)) * (M : ℤ) := by
      have hsub : ((j : ℤ) - (j₀ : ℤ)) * (M : ℤ) =
          (a + (j : ℤ) * (M : ℤ)) - (a + (j₀ : ℤ) * (M : ℤ)) := by ring
      rw [hsub]
      exact dvd_sub hdvd hj₀_dvd
    rcases hdiff with ⟨k, hk⟩
    have ht : (j : ℤ) - (j₀ : ℤ) = (p : ℤ) * (up * ((j : ℤ) - (j₀ : ℤ)) + vm * k) := by
      linear_combination -((j : ℤ) - (j₀ : ℤ)) * hupvm + vm * hk
    set t : ℤ := up * ((j : ℤ) - (j₀ : ℤ)) + vm * k
    rcases (by omega : t ≤ -1 ∨ t = 0 ∨ 1 ≤ t) with htn | ht0 | htp
    · nlinarith
    · have hzero : (j : ℤ) - (j₀ : ℤ) = 0 := by rw [ht, ht0, mul_zero]
      omega
    · nlinarith
  have hfilter_eq :
      (Finset.range p).filter (fun j : ℕ ↦ ¬ ((p : ℤ) ∣ a + (j : ℤ) * (M : ℤ))) =
        (Finset.range p).erase j₀ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hj, hnd⟩ ↦ ⟨fun hEq ↦ hnd (hEq ▸ hj₀_dvd), hj⟩,
      fun ⟨hne, hj⟩ ↦ ⟨hj, fun hd ↦ hne ((hj₀_unique j hj).mp hd)⟩⟩
  rw [hfilter_eq]
  set ha_ndvd := not_dvd_of_isCoprime_ge_two hM ha
  set hcM := isCoprime_left_of_mul_nat hcMp
  set ha'_ndvd := not_dvd_of_isCoprime_ge_two hM (isCoprime_of_mul_sub_dvd ha ha')
  let f : ℕ → ℂˣ := fun j ↦
    smoothedCircularUnit (by nlinarith [hp.one_le] : 2 ≤ M * p) hcMp
      (not_dvd_lift_mul_level ha_ndvd j)
  have hfull : (∏ j ∈ Finset.range p, f j) = smoothedCircularUnit hM hcM ha_ndvd :=
    smoothedCircularUnit_full_lift_prod hM hp.one_le hcMp ha_ndvd
  have hmul_erase : f j₀ * (∏ j ∈ (Finset.range p).erase j₀, f j) = ∏ j ∈ Finset.range p, f j :=
    Finset.mul_prod_erase (Finset.range p) f (Finset.mem_range.mpr hj₀_lt)
  have hfj₀ : f j₀ = smoothedCircularUnit hM hcM ha'_ndvd := by
    rcases hj₀_dvd with ⟨q, hq⟩
    rcases ha' with ⟨km, hkm⟩
    have hqa' : q - a' = (M : ℤ) * (up * ((j₀ : ℤ) - km) + vm * (q - a')) := by
      linear_combination -(q - a') * hupvm - up * hq - up * hkm
    set t : ℤ := up * ((j₀ : ℤ) - km) + vm * (q - a')
    have hq_eq : q = a' + t * (M : ℤ) := by linarith
    ext
    dsimp [f]
    rw [coe_smoothedCircularUnit, coe_smoothedCircularUnit]
    have hroot1 : TauCeti.Cyclotomic.complexRoot (M * p) ^ (a + (j₀ : ℤ) * (M : ℤ)) =
        TauCeti.Cyclotomic.complexRoot M ^ a' := by
      rw [hq, complexRoot_mul_zpow M p hp.ne_zero q, hq_eq,
        complexRoot_zpow_add_mul (by omega)]
    have hroot2 : TauCeti.Cyclotomic.complexRoot (M * p) ^ (c * (a + (j₀ : ℤ) * (M : ℤ))) =
        TauCeti.Cyclotomic.complexRoot M ^ (c * a') := by
      have hcq : c * (a + (j₀ : ℤ) * (M : ℤ)) = (p : ℤ) * (c * q) := by
        rw [hq]
        ring
      have hcqt : c * q = c * a' + (c * t) * (M : ℤ) := by
        rw [hq_eq]
        ring
      rw [hcq, complexRoot_mul_zpow M p hp.ne_zero (c * q), hcqt,
        complexRoot_zpow_add_mul (by omega)]
    rw [hroot1, hroot2]
  have hcomm_erase : (∏ j ∈ (Finset.range p).erase j₀, f j) * f j₀ = ∏ j ∈ Finset.range p, f j := by
    rw [mul_comm, hmul_erase]
  rw [hfj₀, hfull] at hcomm_erase
  exact eq_mul_inv_of_mul_eq hcomm_erase

-- Sharpness of the Euler factor when p ∤ M at (M, p, c, a) = (5, 2, 7, 1).
example :
    let hc10 : IsCoprime (7 : ℤ) ((5 * 2 : ℕ) : ℤ) := ⟨3, -2, by norm_num⟩
    let ha1 : ¬ (((5 : ℕ) : ℤ) ∣ (1 : ℤ)) := by omega
    (∏ j ∈ (Finset.range 2).filter
          (fun j : ℕ ↦ ¬ (((2 : ℕ) : ℤ) ∣ (1 : ℤ) + (j : ℤ) * ((5 : ℕ) : ℤ))),
        smoothedCircularUnit (by norm_num : 2 ≤ 5 * 2) hc10
          (not_dvd_lift_mul_level ha1 j)) ≠
      smoothedCircularUnit (by norm_num : 2 ≤ 5) (isCoprime_left_of_mul_nat hc10) ha1 := by
  intro hc10 ha1
  have hcop1 : IsCoprime (1 : ℤ) ((5 : ℕ) : ℤ) := ⟨1, 0, by norm_num⟩
  have ha3_dvd : ((5 : ℕ) : ℤ) ∣ ((2 : ℕ) : ℤ) * 3 - 1 := ⟨1, by norm_num⟩
  have heuler := smoothedCircularUnit_unramified_euler_norm
    (M := 5) (p := 2) (c := 7) (a := 1) (a' := 3)
    (by norm_num) Nat.prime_two (by omega) hc10 hcop1 ha3_dvd
  rw [heuler]
  intro hEq
  set hc5 := isCoprime_left_of_mul_nat hc10
  set ha3 := not_dvd_of_isCoprime_ge_two (by norm_num : 2 ≤ 5)
    (isCoprime_of_mul_sub_dvd hcop1 ha3_dvd)
  set u1 : ℂˣ := smoothedCircularUnit (by norm_num : 2 ≤ 5) hc5 ha1
  set u3 : ℂˣ := smoothedCircularUnit (by norm_num : 2 ≤ 5) hc5 ha3
  have hu3_eq_one : u3 = 1 :=
    inv_eq_one.mp (mul_left_cancel (by rw [mul_one, hEq] : u1 * u3⁻¹ = u1 * 1))
  have hnorm_u3 : ‖(u3 : ℂ)‖ = 1 := by
    rw [hu3_eq_one]
    simp
  have hval_u3 : (u3 : ℂ) = (1 - TauCeti.Cyclotomic.complexRoot 5 ^ (3 : ℤ)) ^ (49 : ℤ) *
      (1 - TauCeti.Cyclotomic.complexRoot 5 ^ (1 : ℤ))⁻¹ := by
    dsimp [u3]
    rw [coe_smoothedCircularUnit]
    have h21 : (7 : ℤ) * 3 = 1 + 4 * ((5 : ℕ) : ℤ) := by norm_num
    rw [h21, complexRoot_zpow_add_mul (by norm_num)]
    norm_num
  have hsq : ∀ k : ℕ, ‖(1 : ℂ) - TauCeti.Cyclotomic.complexRoot 5 ^ (k : ℤ)‖ ^ 2 =
      2 - 2 * Real.cos (2 * Real.pi * (k : ℝ) / 5) := by
    intro k
    let θ : ℝ := 2 * Real.pi * (k : ℝ) / 5
    have hexp : TauCeti.Cyclotomic.complexRoot 5 ^ (k : ℤ) =
        Complex.cos θ + Complex.sin θ * Complex.I := by
      rw [zpow_natCast, TauCeti.Cyclotomic.complexRoot_def, ← Complex.exp_nat_mul]
      have harg : (k : ℂ) * (2 * ↑Real.pi * Complex.I / ((5 : ℕ) : ℂ)) =
          (θ : ℂ) * Complex.I := by
        dsimp [θ]
        push_cast
        ring
      rw [harg, Complex.exp_mul_I]
    have hrew : (1 : ℂ) - TauCeti.Cyclotomic.complexRoot 5 ^ (k : ℤ) =
        ((1 - Real.cos θ : ℝ) : ℂ) + ((-Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [hexp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    rw [hrew, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
    linarith [Real.cos_sq_add_sin_sq θ]
  set z1 : ℂ := 1 - TauCeti.Cyclotomic.complexRoot 5 ^ (1 : ℤ)
  set z3 : ℂ := 1 - TauCeti.Cyclotomic.complexRoot 5 ^ (3 : ℤ)
  have hz1_sq : ‖z1‖ ^ 2 < 2 := by
    have h := hsq 1
    push_cast at h
    have hc1 : 0 < Real.cos (2 * Real.pi * 1 / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith
  have hz3_sq : 2 < ‖z3‖ ^ 2 := by
    have h := hsq 3
    push_cast at h
    have hshift : 2 * Real.pi * 3 / 5 = Real.pi / 5 + Real.pi := by ring
    rw [hshift, Real.cos_add_pi] at h
    have hc3 : 0 < Real.cos (Real.pi / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith
  have hz1_pos : 0 < ‖z1‖ :=
    norm_pos_iff.mpr (one_sub_complexRoot_zpow_ne_zero (by norm_num) ha1)
  have hz3_gt_one : 1 < ‖z3‖ := by nlinarith [norm_nonneg z3]
  have hz1_lt_z3 : ‖z1‖ < ‖z3‖ := by nlinarith [norm_nonneg z1, norm_nonneg z3]
  have hu3_norm_gt : 1 < ‖(u3 : ℂ)‖ := by
    rw [hval_u3, norm_mul, norm_zpow, norm_inv]
    change 1 < ‖z3‖ ^ (49 : ℤ) * ‖z1‖⁻¹
    rw [zpow_ofNat]
    have hpow_ge : ‖z3‖ ≤ ‖z3‖ ^ 49 := le_self_pow₀ (le_of_lt hz3_gt_one) (by omega)
    exact (lt_mul_inv_iff₀ hz1_pos).mpr (by linarith)
  linarith

/-! ### 4. Steinberg Symbol Distribution in $K_2^{\mathrm{M}}(\mathbb{C})$ -/

private lemma symbol₂_prod_right {F : Type*} [Field F] {ι : Type*} (u : Fˣ) (S : Finset ι)
    (g : ι → Fˣ) :
    MilnorKTheory.symbol₂ u (∏ i ∈ S, g i) = ∑ i ∈ S, MilnorKTheory.symbol₂ u (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [MilnorKTheory.symbol₂_one_right]
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]
    exact Multiplicative.ofAdd.injective
      (MilnorKTheory.isSteinbergSymbol_ofAdd_symbol₂.map_mul_right u (g a) (∏ i ∈ T, g i))

/-- **Steinberg symbol pairing of two smoothed cyclotomic circular units**:
$\{{}_c u_M(a_1), {}_d u_L(a_2)\} \in K_2^{\mathrm{M}}(\mathbb{C})$ via `MilnorKTheory.symbol₂`. -/
def smoothedCircularCup {M L : ℕ} (hM : 2 ≤ M) (hL : 2 ≤ L)
    {c d : ℤ} (hc : IsCoprime c (M : ℤ)) (hd : IsCoprime d (L : ℤ))
    {a₁ a₂ : ℤ} (ha₁ : ¬ ((M : ℤ) ∣ a₁)) (ha₂ : ¬ ((L : ℤ) ∣ a₂)) :
    MilnorKTheory.MilnorKGroup ℂ 2 :=
  MilnorKTheory.symbol₂ (smoothedCircularUnit hM hc ha₁) (smoothedCircularUnit hL hd ha₂)

/-- Skew-symmetry of `smoothedCircularCup` under swapping its two circular-unit slots. -/
theorem smoothedCircularCup_swap {M L : ℕ} (hM : 2 ≤ M) (hL : 2 ≤ L)
    {c d : ℤ} (hc : IsCoprime c (M : ℤ)) (hd : IsCoprime d (L : ℤ))
    {a₁ a₂ : ℤ} (ha₁ : ¬ ((M : ℤ) ∣ a₁)) (ha₂ : ¬ ((L : ℤ) ∣ a₂)) :
    smoothedCircularCup hL hM hd hc ha₂ ha₁ = -smoothedCircularCup hM hL hc hd ha₁ ha₂ := by
  unfold smoothedCircularCup
  exact MilnorKTheory.symbol₂_symm (smoothedCircularUnit hL hd ha₂)
    (smoothedCircularUnit hM hc ha₁)

/-- Lower bound $2 \le N p^n$ for every $N \ge 2$, $p \ge 1$, and $n \in \mathbb{N}$. -/
theorem two_le_level_pow {N p n : ℕ} (hN : 2 ≤ N) (hp : 1 ≤ p) : 2 ≤ N * p ^ n := by
  have hp_pow : 1 ≤ p ^ n := Nat.one_le_pow n p hp
  nlinarith

/-- Coprimality $\gcd(d, N p) = 1$ propagates to $\gcd(d, N p^n) = 1$ for all $n \in \mathbb{N}$. -/
theorem isCoprime_level_pow {d : ℤ} {N p : ℕ} (hd : IsCoprime d ((N * p : ℕ) : ℤ))
    (n : ℕ) : IsCoprime d ((N * p ^ n : ℕ) : ℤ) := by
  simpa [Nat.cast_mul, Nat.cast_pow] using
    (isCoprime_left_of_mul_nat hd).mul_right ((isCoprime_right_of_mul_nat hd).pow_right (n := n))

/-- Non-divisibility $N p^n \nmid a_2$ lifts to $N p^{n+k} \nmid (a_2 + r N p^n)$. -/
theorem not_dvd_lift_level_pow {N p n k : ℕ} {a₂ : ℤ}
    (ha₂ : ¬ (((N * p ^ n : ℕ) : ℤ) ∣ a₂)) (r : ℕ) :
    ¬ (((N * p ^ (n + k) : ℕ) : ℤ) ∣ a₂ + (r : ℤ) * ((N * p ^ n : ℕ) : ℤ)) := by
  have hmul : N * p ^ (n + k) = (N * p ^ n) * p ^ k := by ring
  rw [hmul]
  exact not_dvd_lift_mul_level ha₂ r

/-- **Single-step $p$-power vertical norm compatibility ($N p^{n+1} \to N p^n$)** for
`smoothedCircularCup` in $K_2^{\mathrm{M}}(\mathbb{C})$. -/
theorem smoothedCircularCup_vertical_step {M N p : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hp : p.Prime)
    {c d : ℤ} (hc : IsCoprime c (M : ℤ)) (hdNp : IsCoprime d ((N * p : ℕ) : ℤ))
    {a₁ a₂ : ℤ} (ha₁ : ¬ ((M : ℤ) ∣ a₁)) {n : ℕ}
    (ha₂ : ¬ (((N * p ^ n : ℕ) : ℤ) ∣ a₂)) :
    (∑ j ∈ Finset.range p,
        smoothedCircularCup hM (two_le_level_pow hN hp.one_le (n := n + 1))
          hc (isCoprime_level_pow hdNp (n + 1)) ha₁
          (not_dvd_lift_level_pow (k := 1) ha₂ j)) =
      smoothedCircularCup hM (two_le_level_pow hN hp.one_le (n := n))
        hc (isCoprime_level_pow hdNp n) ha₁ ha₂ := by
  unfold smoothedCircularCup
  rw [← symbol₂_prod_right]
  congr 1
  have hmul : N * p ^ (n + 1) = (N * p ^ n) * p := by ring
  have hcop_step : IsCoprime d (((N * p ^ n) * p : ℕ) : ℤ) := by
    rw [← hmul]
    exact isCoprime_level_pow hdNp (n + 1)
  have hprod := smoothedCircularUnit_full_lift_prod
    (M := N * p ^ n) (p := p) (two_le_level_pow hN hp.one_le (n := n)) hp.one_le
    (c := d) hcop_step ha₂
  refine Eq.trans ?_ hprod
  refine Finset.prod_congr rfl fun j _hj ↦ ?_
  ext
  rw [coe_smoothedCircularUnit, coe_smoothedCircularUnit]
  simp only [hmul]

private lemma sum_range_mul_split {A : Type*} [AddCommGroup A] (a b : ℕ) (g : ℕ → A) :
    (∑ r ∈ Finset.range (b * a), g r) =
      ∑ r₀ ∈ Finset.range a, ∑ j ∈ Finset.range b, g (r₀ + j * a) := by
  induction b with
  | zero => simp
  | succ q ihq =>
    rw [Nat.succ_mul, Finset.sum_range_add, ihq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₀ _hr₀ ↦ ?_
    rw [Finset.sum_range_succ, add_comm (q * a) r₀]

/-- **Multi-step $p$-power vertical tower norm compatibility ($N p^{n+k} \to N p^n$)**
for `smoothedCircularCup` in $K_2^{\mathrm{M}}(\mathbb{C})$ for all $n, k \ge 0$. -/
theorem smoothedCircularCup_vertical_tower {M N p : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hp : p.Prime)
    {c d : ℤ} (hc : IsCoprime c (M : ℤ)) (hdNp : IsCoprime d ((N * p : ℕ) : ℤ))
    {a₁ : ℤ} (ha₁ : ¬ ((M : ℤ) ∣ a₁)) (n k : ℕ)
    {a₂ : ℤ} (ha₂ : ¬ (((N * p ^ n : ℕ) : ℤ) ∣ a₂)) :
    (∑ r ∈ Finset.range (p ^ k),
        smoothedCircularCup hM (two_le_level_pow hN hp.one_le (n := n + k))
          hc (isCoprime_level_pow hdNp (n + k)) ha₁
          (not_dvd_lift_level_pow (k := k) ha₂ r)) =
      smoothedCircularCup hM (two_le_level_pow hN hp.one_le (n := n))
        hc (isCoprime_level_pow hdNp n) ha₁ ha₂ := by
  induction k generalizing a₂ with
  | zero =>
    rw [pow_zero, Finset.range_one, Finset.sum_singleton]
    unfold smoothedCircularCup
    congr 1
    ext
    rw [coe_smoothedCircularUnit, coe_smoothedCircularUnit]
    simp
  | succ m ih =>
    have hbij : ∀ g : ℕ → MilnorKTheory.MilnorKGroup ℂ 2,
        (∑ r ∈ Finset.range (p ^ (m + 1)), g r) =
          ∑ r₀ ∈ Finset.range (p ^ m), ∑ j ∈ Finset.range p, g (r₀ + j * p ^ m) := by
      intro g
      have hpow_comm : p ^ (m + 1) = p * p ^ m := by ring
      rw [hpow_comm]
      exact sum_range_mul_split (p ^ m) p g
    rw [hbij]
    have hinner : ∀ r₀ ∈ Finset.range (p ^ m),
        (∑ j ∈ Finset.range p,
            smoothedCircularCup hM (two_le_level_pow hN hp.one_le (n := n + (m + 1)))
              hc (isCoprime_level_pow hdNp (n + (m + 1))) ha₁
              (not_dvd_lift_level_pow (k := m + 1) ha₂ (r₀ + j * p ^ m))) =
          smoothedCircularCup hM (two_le_level_pow hN hp.one_le (n := n + m))
            hc (isCoprime_level_pow hdNp (n + m)) ha₁
            (not_dvd_lift_level_pow (k := m) ha₂ r₀) := by
      intro r₀ _hr₀
      have hstep := smoothedCircularCup_vertical_step hM hN hp hc hdNp ha₁
        (not_dvd_lift_level_pow (k := m) ha₂ r₀)
      have hadd_assoc : n + m + 1 = n + (m + 1) := by omega
      refine Eq.trans ?_ hstep
      refine Finset.sum_congr rfl fun j _hj ↦ ?_
      have harg : a₂ + ((r₀ + j * p ^ m : ℕ) : ℤ) * ((N * p ^ n : ℕ) : ℤ) =
          (a₂ + (r₀ : ℤ) * ((N * p ^ n : ℕ) : ℤ)) +
            (j : ℤ) * ((N * p ^ (n + m) : ℕ) : ℤ) := by
        push_cast
        ring
      unfold smoothedCircularCup
      congr 1
      ext
      rw [coe_smoothedCircularUnit, coe_smoothedCircularUnit]
      simp only [hadd_assoc, harg]
    rw [Finset.sum_congr rfl hinner]
    exact ih ha₂

/-- **Unramified base-step Euler transition ($N p \to N$, $p \nmid N$)** for
`smoothedCircularCup` in $K_2^{\mathrm{M}}(\mathbb{C})$. -/
theorem smoothedCircularCup_unramified_base_step {M N p : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hp : p.Prime) (hpN : ¬ (p ∣ N))
    {c d : ℤ} (hc : IsCoprime c (M : ℤ)) (hdNp : IsCoprime d ((N * p : ℕ) : ℤ))
    {a₁ a₂ a₂' : ℤ} (ha₁ : ¬ ((M : ℤ) ∣ a₁))
    (ha₂ : IsCoprime a₂ (N : ℤ)) (ha₂' : (N : ℤ) ∣ (p : ℤ) * a₂' - a₂) :
    (∑ j ∈ (Finset.range p).filter (fun j : ℕ ↦ ¬ ((p : ℤ) ∣ a₂ + (j : ℤ) * (N : ℤ))),
        smoothedCircularCup hM (by nlinarith [hp.one_le] : 2 ≤ N * p)
          hc hdNp ha₁ (not_dvd_lift_mul_level (not_dvd_of_isCoprime_ge_two hN ha₂) j)) =
      smoothedCircularCup hM hN hc (isCoprime_left_of_mul_nat hdNp)
          ha₁ (not_dvd_of_isCoprime_ge_two hN ha₂) -
        smoothedCircularCup hM hN hc (isCoprime_left_of_mul_nat hdNp)
          ha₁ (not_dvd_of_isCoprime_ge_two hN (isCoprime_of_mul_sub_dvd ha₂ ha₂')) := by
  unfold smoothedCircularCup
  rw [← symbol₂_prod_right]
  rw [smoothedCircularUnit_unramified_euler_norm hN hp hpN hdNp ha₂ ha₂']
  rw [MilnorKTheory.symbol₂_mul_right, MilnorKTheory.symbol₂_inv_right, sub_eq_add_neg]

end PaperLib.NumberTheory.ModularForms.ModularUnits
