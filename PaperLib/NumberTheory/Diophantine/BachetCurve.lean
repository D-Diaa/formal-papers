module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Prime
import TauCeti.Algebra.QuadraticAlgebra.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber

/-!
# Bachet–Mordell Curves $y^2 = x^3 + k$, Quadratic Descent, and Lebesgue's Curve

For an integer parameter $k \in \mathbb{Z}$, the affine curve $E_k : y^2 = x^3 + k$ is the
classical Bachet–Mordell equation. This module develops:

1. **Bachet–Mordell integral point loci and basic symmetries**: the integral point predicate
   `Int.IsBachetMordellPoint`, the integral locus `Int.bachetMordellSet`, vertical involution
   $(x, y) \mapsto (x, -y)$, and parameter fibering $y^2 - x^3 = k$.
2. **Quadratic unique-factorization classifications for $k = -1$ and $k = -2$**:
   Euler's theorem (`Int.isBachetMordellPoint_neg_one_iff`, `Int.bachetMordellSet_neg_one`) that
   $(1, 0)$ is the sole integer point on $y^2 = x^3 - 1$ via coprime cube descent in the Gaussian
   integers $\mathbb{Z}[i]$, and Fermat's theorem (`Int.isBachetMordellPoint_neg_two_iff`,
   `Int.bachetMordellSet_neg_two`) that $(3, \pm 5)$ are the sole integer points on
   $y^2 = x^3 - 2$ via coprime cube descent in $\mathbb{Z}[\sqrt{-2}]$.
3. **Mordell's quadratic-nonresidue obstruction families**: empty integral loci for the even-cube
   family $k = b^3 - c^2$ (`Int.not_isBachetMordellPoint_pow_three_sub_sq`,
   `Int.bachetMordellSet_pow_three_sub_sq_eq_empty`) when $b \equiv 2 \pmod 4$, $2 \nmid c$, and
   no prime $p \equiv 3 \pmod 4$ divides $c$, and for the odd-cube family $k = a^3 - 4 c^2$
   (`Int.not_isBachetMordellPoint_pow_three_sub_four_mul_sq`,
   `Int.bachetMordellSet_pow_three_sub_four_mul_sq_eq_empty`) when $a \equiv 3 \pmod 4$ and no
   prime $p \equiv 3 \pmod 4$ divides $c$.
4. **Lebesgue's curve $y^2 = x^3 + 7$**: the multivariate polynomial
   `MvPolynomial.lebesgueCurvePoly` ($Y^2 - X^3 - 7 \in \mathbb{Z}[X, Y]$), absence of integer
   points (`Int.not_isBachetMordellPoint_seven`, `Int.bachetMordellSet_seven`), real solvability
   (`MvPolynomial.exists_real_eval₂_lebesgueCurvePoly_eq_zero`), and modular solvability modulo
   every positive integer $q \ge 1$ (`MvPolynomial.exists_zmod_eval_lebesgueCurvePoly_eq_zero`,
   `Int.exists_zmod_sq_eq_pow_three_add_seven`) via Hasse's elliptic-curve point-count bound for
   primes $p \ge 11$, Hensel lifting to prime powers, and Chinese Remainder gluing, contrasted with
   the sharp boundary failure at $q = 0$ (`Int.not_exists_zmod_zero_sq_eq_pow_three_add_seven`).

## Main declarations

- `Int.IsBachetMordellPoint`, `Int.bachetMordellSet`: the Bachet–Mordell integral point predicate
  $y^2 = x^3 + k$ and the integral locus $\mathcal{B}(k) \subseteq \mathbb{Z} \times \mathbb{Z}$.
- `Int.isBachetMordellPoint_neg_one_iff`, `Int.sq_eq_pow_three_sub_one_iff`,
  `Int.bachetMordellSet_neg_one`: Euler's classification $\mathcal{B}(-1) = \{(1, 0)\}$.
- `Int.isBachetMordellPoint_neg_two_iff`, `Int.sq_eq_pow_three_sub_two_iff`,
  `Int.bachetMordellSet_neg_two`: Fermat's classification $\mathcal{B}(-2) = \{(3, 5), (3, -5)\}$.
- `Int.not_isBachetMordellPoint_pow_three_sub_sq`,
  `Int.bachetMordellSet_pow_three_sub_sq_eq_empty`: Mordell's even-cube obstruction family
  $\mathcal{B}(b^3 - c^2) = \emptyset$.
- `Int.not_isBachetMordellPoint_pow_three_sub_four_mul_sq`,
  `Int.bachetMordellSet_pow_three_sub_four_mul_sq_eq_empty`: Mordell's odd-cube obstruction family
  $\mathcal{B}(a^3 - 4 c^2) = \emptyset$.
- `MvPolynomial.lebesgueCurvePoly`, `Int.not_isBachetMordellPoint_seven`,
  `Int.bachetMordellSet_seven`, `MvPolynomial.exists_real_eval₂_lebesgueCurvePoly_eq_zero`,
  `Int.exists_zmod_sq_eq_pow_three_add_seven`,
  `MvPolynomial.exists_zmod_eval_lebesgueCurvePoly_eq_zero`: Lebesgue's curve $y^2 = x^3 + 7$ has
  no integer points yet admits real points and modular solutions modulo every $q \ge 1$.
-/

public section

namespace Int

/-! ### Bachet–Mordell integral point locus and basic symmetries -/

/-- A pair $(x, y) \in \mathbb{Z}^2$ is a Bachet–Mordell integral point of parameter
$k \in \mathbb{Z}$ if $y^2 = x^3 + k$. -/
def IsBachetMordellPoint (k x y : ℤ) : Prop :=
  y ^ 2 = x ^ 3 + k

/-- Definitional unfolding of `Int.IsBachetMordellPoint`. -/
theorem isBachetMordellPoint_def (k x y : ℤ) :
    IsBachetMordellPoint k x y = (y ^ 2 = x ^ 3 + k) := (rfl)

/-- Characterization of `Int.IsBachetMordellPoint`. -/
@[simp, grind =]
theorem isBachetMordellPoint_iff {k x y : ℤ} :
    IsBachetMordellPoint k x y ↔ y ^ 2 = x ^ 3 + k := (Iff.rfl)

/-- The integral point locus $\mathcal{B}(k) = \{(x, y) \in \mathbb{Z} \times \mathbb{Z} :
y^2 = x^3 + k\}$ of the Bachet–Mordell curve $y^2 = x^3 + k$. -/
def bachetMordellSet (k : ℤ) : Set (ℤ × ℤ) :=
  {p | p.2 ^ 2 = p.1 ^ 3 + k}

/-- Definitional unfolding of `Int.bachetMordellSet`. -/
theorem bachetMordellSet_def (k : ℤ) :
    bachetMordellSet k = {p | p.2 ^ 2 = p.1 ^ 3 + k} := (rfl)

/-- Membership characterization for `Int.bachetMordellSet`. -/
@[simp, grind =]
theorem mem_bachetMordellSet_iff {k : ℤ} {p : ℤ × ℤ} :
    p ∈ bachetMordellSet k ↔ p.2 ^ 2 = p.1 ^ 3 + k := (Iff.rfl)

/-- Membership in `Int.bachetMordellSet k` is equivalent to `Int.IsBachetMordellPoint k p.1 p.2`. -/
theorem mem_bachetMordellSet_iff_isBachetMordellPoint {k : ℤ} {p : ℤ × ℤ} :
    p ∈ bachetMordellSet k ↔ IsBachetMordellPoint k p.1 p.2 := (Iff.rfl)

/-- Vertical involution symmetry: $(x, -y)$ is a Bachet–Mordell integral point of parameter $k$ if
and only if $(x, y)$ is. -/
theorem isBachetMordellPoint_neg_right_iff {k x y : ℤ} :
    IsBachetMordellPoint k x (-y) ↔ IsBachetMordellPoint k x y := by
  simp

/-- Vertical involution symmetry on `Int.bachetMordellSet`: $(p_1, -p_2) \in \mathcal{B}(k)$ if and
only if $p \in \mathcal{B}(k)$. -/
theorem neg_snd_mem_bachetMordellSet_iff {k : ℤ} {p : ℤ × ℤ} :
    (p.1, -p.2) ∈ bachetMordellSet k ↔ p ∈ bachetMordellSet k := by
  simp

/-- Parameter fibering: $(x, y)$ is a Bachet–Mordell integral point of parameter $k$ if and only if
$y^2 - x^3 = k$. -/
theorem isBachetMordellPoint_iff_sub_eq {k x y : ℤ} :
    IsBachetMordellPoint k x y ↔ y ^ 2 - x ^ 3 = k := by
  rw [isBachetMordellPoint_iff]
  omega

/-! ### Euler's classification of $y^2 = x^3 - 1$ -/

/-- **Euler's classification of $y^2 = x^3 - 1$**: an integer pair $(x, y) \in \mathbb{Z}^2$
satisfies $y^2 = x^3 - 1$ if and only if $x = 1$ and $y = 0$. -/
theorem sq_eq_pow_three_sub_one_iff {x y : ℤ} :
    y ^ 2 = x ^ 3 - 1 ↔ x = 1 ∧ y = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩
  have hx3 : x ^ 3 = y ^ 2 + 1 := by omega
  have hodd : Odd (x ^ 3) := by
    by_contra heven
    rw [Int.not_odd_iff_even] at heven
    rcases (Int.even_pow.1 heven).1 with ⟨m, rfl⟩
    have hmod : ((y ^ 2 - ((m + m) ^ 3 - 1) : ℤ) : ZMod 4) = 0 := by
      rw [h, sub_self, Int.cast_zero]
    push_cast at hmod
    generalize (y : ZMod 4) = ym, (m : ZMod 4) = mm at hmod
    revert ym mm
    decide
  set α : GaussianInt := ⟨y, 1⟩ with hα
  have hprod : α * star α = (x : GaussianInt) ^ 3 := by
    rw [← Int.cast_pow, hx3]
    ext <;> simp [hα, -Int.cast_pow, -Int.cast_add]
    ring
  obtain ⟨r, s, hrs⟩ := Int.isCoprime_two_left.2 hodd
  have hcop : IsCoprime α (star α) := by
    refine ⟨⟨0, -r⟩ + (s : GaussianInt) * star α, ⟨0, r⟩, ?_⟩
    ext <;> simp [hα, Zsqrtd.intCast_val]
    · linear_combination hrs - s * hx3
    · ring
  obtain ⟨δ, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have hu_cube : ∃ v : GaussianInt, v ^ 3 = (u : GaussianInt) := by
    have hn : Zsqrtd.norm (u : GaussianInt) = 1 ∨ Zsqrtd.norm (u : GaussianInt) = -1 :=
      Int.isUnit_iff.1 (u.isUnit.map Zsqrtd.normMonoidHom)
    have hnn := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) (u : GaussianInt)
    have hnorm : Zsqrtd.norm (u : GaussianInt) = 1 := by omega
    rw [Zsqrtd.norm_def] at hnorm
    generalize (u : GaussianInt) = w at hnorm ⊢
    obtain ⟨ur, ui⟩ := w
    simp only at hnorm
    have hsq : ur ^ 2 + ui ^ 2 = 1 := by linear_combination hnorm
    rcases eq_or_ne ui 0 with rfl | hui
    · rcases sq_eq_one_iff.1 (by linear_combination hsq : ur ^ 2 = 1) with rfl | rfl
      · exact ⟨⟨1, 0⟩, by decide⟩
      · exact ⟨⟨-1, 0⟩, by decide⟩
    · have hui1 : 1 ≤ ui ^ 2 := by
        have habs : 1 ≤ |ui| := Int.one_le_abs hui
        nlinarith [sq_abs ui]
      have hur0 : ur = 0 := by nlinarith [sq_nonneg ur]
      subst hur0
      rcases sq_eq_one_iff.1 (by linear_combination hsq : ui ^ 2 = 1) with rfl | rfl
      · exact ⟨⟨0, -1⟩, by decide⟩
      · exact ⟨⟨0, 1⟩, by decide⟩
  obtain ⟨v, hv⟩ := hu_cube
  have hcube : (δ * v) ^ 3 = α := by rw [mul_pow, hv, hu]
  generalize δ * v = ε at hcube
  obtain ⟨a, b⟩ := ε
  have hre := congrArg Zsqrtd.re hcube
  have him := congrArg Zsqrtd.im hcube
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul, hα] at hre him
  have hb : b * (3 * a ^ 2 - b ^ 2) = 1 := by linear_combination him
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hb with rfl | rfl
  · have ha_impossible : 3 * a ^ 2 = 2 := by linarith
    have ha_nonpos : a ^ 2 ≤ 0 := by omega
    nlinarith [sq_nonneg a]
  · have ha2 : a ^ 2 = 0 := by linarith
    have ha : a = 0 := by nlinarith
    subst ha
    have hy0 : y = 0 := by linarith
    subst hy0
    have hx1 : x ^ 3 = 1 := by omega
    refine ⟨?_, rfl⟩
    nlinarith [sq_nonneg x, sq_nonneg (x - 1)]

/-- **Euler's classification of $\mathcal{B}(-1)$** in predicate form:
`Int.IsBachetMordellPoint (-1) x y` holds if and only if $x = 1$ and $y = 0$. -/
theorem isBachetMordellPoint_neg_one_iff {x y : ℤ} :
    IsBachetMordellPoint (-1) x y ↔ x = 1 ∧ y = 0 := by
  rw [isBachetMordellPoint_iff, ← sub_eq_add_neg, sq_eq_pow_three_sub_one_iff]

/-- **Euler's classification of $\mathcal{B}(-1)$**: the integral locus of $y^2 = x^3 - 1$ is the
singleton $\{(1, 0)\}$. -/
@[simp]
theorem bachetMordellSet_neg_one :
    bachetMordellSet (-1) = {(1, 0)} := by
  ext ⟨x, y⟩
  rw [mem_bachetMordellSet_iff_isBachetMordellPoint, isBachetMordellPoint_neg_one_iff]
  simp

/-! ### Fermat's theorem on $y^2 = x^3 - 2$ -/

/-- **Fermat's theorem on $y^2 = x^3 - 2$**: an integer pair $(x, y) \in \mathbb{Z}^2$ satisfies
$y^2 = x^3 - 2$ if and only if $x = 3$ and $y \in \{5, -5\}$. -/
theorem sq_eq_pow_three_sub_two_iff {x y : ℤ} :
    y ^ 2 = x ^ 3 - 2 ↔ x = 3 ∧ (y = 5 ∨ y = -5) := by
  open QuadraticAlgebra in
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl | rfl⟩ <;> norm_num⟩
  have hx3 : x ^ 3 = y ^ 2 + 2 := by omega
  have hy_odd : Odd y := by
    by_contra heven
    rw [Int.not_odd_iff_even] at heven
    rcases heven with ⟨k, rfl⟩
    have hxeven : Even (x ^ 3) := ⟨2 * k ^ 2 + 1, by rw [hx3]; ring⟩
    rcases (Int.even_pow.1 hxeven).1 with ⟨m, rfl⟩
    have hmod8 : 8 * m ^ 3 = 4 * k ^ 2 + 2 := by linear_combination hx3
    omega
  have hx3_odd : Odd (x ^ 3) := by
    rcases hy_odd with ⟨k, rfl⟩
    exact ⟨2 * k ^ 2 + 2 * k + 1, by rw [hx3]; ring⟩
  have hsf : Squarefree (-2 : ℤ) := (Prime.neg Int.prime_two).squarefree
  have : Fact (¬ IsSquare (-2 : ℤ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩
  have : Fact (¬ IsSquare (QuadraticAlgebra.discr (-2 : ℤ) 0)) :=
    ⟨fun ⟨r, hr⟩ ↦ by rw [QuadraticAlgebra.discr_def] at hr; nlinarith [mul_self_nonneg r]⟩
  have : IsPrincipalIdealRing (QuadraticAlgebra ℤ (-2) 0) :=
    (QuadraticAlgebra.classNumber_eq_one_iff_isPrincipalIdealRing_of_mod_four_ne_one
      hsf (by decide)).1 (QuadraticAlgebra.classNumber_eq_one_of_natAbs_le_two (by decide))
  set α : QuadraticAlgebra ℤ (-2) 0 := ⟨y, 1⟩ with hα
  have hprod : α * star α = (x : QuadraticAlgebra ℤ (-2) 0) ^ 3 := by
    rw [← Int.cast_pow, hx3]
    ext <;> simp [hα, -Int.cast_pow, -Int.cast_add]
    ring
  have hcop : IsCoprime α (star α) := by
    obtain ⟨u, v, huv⟩ := (Int.isCoprime_two_left.2 hx3_odd).pow_left (m := 3)
    refine ⟨⟨0, -2 * u⟩ + (v : QuadraticAlgebra ℤ (-2) 0) * star α, ⟨0, 2 * u⟩, ?_⟩
    ext <;> simp [hα]
    · linear_combination huv - v * hx3
    · ring
  obtain ⟨δ, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have hnorm : QuadraticAlgebra.norm (u : QuadraticAlgebra ℤ (-2) 0) = 1 := by
    have hn := Int.isUnit_iff.1 (u.isUnit.map QuadraticAlgebra.norm)
    have hnn := QuadraticAlgebra.norm_nonneg_of_discr_nonpos
      (by norm_num [QuadraticAlgebra.discr_def]) (u : QuadraticAlgebra ℤ (-2) 0)
    omega
  rw [QuadraticAlgebra.norm_def] at hnorm
  have him : (u : QuadraticAlgebra ℤ (-2) 0).im = 0 := by
    nlinarith [mul_self_nonneg (u : QuadraticAlgebra ℤ (-2) 0).re,
      mul_self_nonneg (u : QuadraticAlgebra ℤ (-2) 0).im]
  have hu2 : (u : QuadraticAlgebra ℤ (-2) 0) ^ 2 = 1 := by
    simp only [him, mul_zero, sub_zero, add_zero] at hnorm
    ext <;> simp [sq, him, hnorm]
  have hcube : (δ * u) ^ 3 = α := by
    rw [mul_pow, pow_succ (u : QuadraticAlgebra ℤ (-2) 0) 2, hu2, one_mul, hu]
  generalize δ * (u : QuadraticAlgebra ℤ (-2) 0) = ε at hcube
  obtain ⟨a, b⟩ := ε
  have hre := congrArg QuadraticAlgebra.re hcube
  have hb_eq := congrArg QuadraticAlgebra.im hcube
  simp only [pow_succ, pow_zero, one_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    hα] at hre hb_eq
  have hb1 : b * (3 * a ^ 2 - 2 * b ^ 2) = 1 := by linear_combination hb_eq
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hb1 with rfl | rfl
  · have ha2 : a ^ 2 = 1 := by linarith
    have ha : a = 1 ∨ a = -1 := sq_eq_one_iff.1 ha2
    have hy : y = 5 ∨ y = -5 := by
      rcases ha with rfl | rfl
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    have hx27 : x ^ 3 = 27 := by
      rcases hy with rfl | rfl <;> omega
    refine ⟨?_, hy⟩
    nlinarith [sq_nonneg (x - 3), sq_nonneg (2 * x + 3)]
  · have ha_impossible : 3 * a ^ 2 = 1 := by linarith
    have ha_nonpos : a ^ 2 ≤ 0 := by omega
    nlinarith [sq_nonneg a]

/-- **Fermat's theorem on $\mathcal{B}(-2)$** in predicate form:
`Int.IsBachetMordellPoint (-2) x y` holds if and only if $x = 3$ and $y \in \{5, -5\}$. -/
theorem isBachetMordellPoint_neg_two_iff {x y : ℤ} :
    IsBachetMordellPoint (-2) x y ↔ x = 3 ∧ (y = 5 ∨ y = -5) := by
  rw [isBachetMordellPoint_iff, ← sub_eq_add_neg, sq_eq_pow_three_sub_two_iff]

/-- **Fermat's theorem on $\mathcal{B}(-2)$**: the integral locus of $y^2 = x^3 - 2$ is
$\{(3, 5), (3, -5)\}$. -/
@[simp]
theorem bachetMordellSet_neg_two :
    bachetMordellSet (-2) = {(3, 5), (3, -5)} := by
  ext ⟨x, y⟩
  simp only [mem_bachetMordellSet_iff_isBachetMordellPoint, isBachetMordellPoint_neg_two_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  tauto

/-! ### Mordell's quadratic-nonresidue obstruction families -/

private lemma exists_prime_mod_four_eq_three_dvd :
    ∀ n : ℕ, n % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let p := n.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hp_odd : p % 2 = 1 := by
      by_contra h2
      have hp2 : p = 2 := (hp_prime.eq_two_or_odd).resolve_right h2
      rw [hp2] at hp_dvd
      omega
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
    · rcases hp_dvd with ⟨m, hm⟩
      have hm_lt : m < n := by
        have hp_gt : 1 < p := hp_prime.one_lt
        have hm_pos : 0 < m := by
          rcases eq_or_ne m 0 with rfl | hm0 <;> omega
        nlinarith
      have hm_mod : m % 4 = 3 := by
        have hp_eq : p = 4 * (p / 4) + 1 := by omega
        have hn_eq : p * m = 4 * ((p / 4) * m) + m := by nth_rw 1 [hp_eq]; ring
        omega
      obtain ⟨q, hq_prime, hq3, hq_dvd⟩ := ih m hm_lt hm_mod
      exact ⟨q, hq_prime, hq3, dvd_trans hq_dvd ⟨p, by rw [hm, mul_comm]⟩⟩
    · exact ⟨p, hp_prime, hp3, hp_dvd⟩

private lemma dvd_of_dvd_sq_add_sq_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    {u v : ℤ} (huv : (p : ℤ) ∣ u ^ 2 + v ^ 2) : (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ((u : ZMod p)) ^ 2 = -((v : ZMod p)) ^ 2 := by
    have hz : ((u ^ 2 + v ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 huv
    push_cast at hz
    linear_combination hz
  by_cases hv0 : (v : ZMod p) = 0
  · have hvp : (p : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).1 hv0
    have hu0 : (u : ZMod p) = 0 := by
      rw [hv0] at hcast
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        sq_eq_zero_iff] at hcast
      exact hcast
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u p).1 hu0, hvp⟩
  · exact absurd hp3 (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hv0 hcast)

private lemma mod_four_eq_one_of_sq_eq_pow_three_add_mod_four_eq_three {x y k : ℤ}
    (hk : k % 4 = 3) (h : y ^ 2 = x ^ 3 + k) : x % 4 = 1 := by
  have hy_mod : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy0 | hy1
    · left
      have hy_eq : y = 2 * (y / 2) := by omega
      have hy2 : y ^ 2 = 4 * (y / 2) ^ 2 := by nth_rw 1 [hy_eq]; ring
      omega
    · right
      rcases (by omega : y % 4 = 1 ∨ y % 4 = 3) with hy1' | hy3'
      · have hy_eq : y = 4 * (y / 4) + 1 := by omega
        have hy2 : y ^ 2 = 4 * (4 * (y / 4) ^ 2 + 2 * (y / 4)) + 1 := by nth_rw 1 [hy_eq]; ring
        omega
      · have hy_eq : y = 4 * (y / 4) + 3 := by omega
        have hy2 : y ^ 2 = 4 * (4 * (y / 4) ^ 2 + 6 * (y / 4) + 2) + 1 := by
          nth_rw 1 [hy_eq]; ring
        omega
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with hx0 | hx1 | hx2 | hx3
  · exfalso
    have hx_eq : x = 4 * (x / 4) := by omega
    have hx3_eq : x ^ 3 = 4 * (16 * (x / 4) ^ 3) := by nth_rw 1 [hx_eq]; ring
    omega
  · exact hx1
  · exfalso
    have hx_eq : x = 4 * (x / 4) + 2 := by omega
    have hx3_eq : x ^ 3 = 4 * (16 * (x / 4) ^ 3 + 24 * (x / 4) ^ 2 + 12 * (x / 4) + 2) := by
      nth_rw 1 [hx_eq]; ring
    omega
  · exfalso
    have hx_eq : x = 4 * (x / 4) + 3 := by omega
    have hx3_eq : x ^ 3 = 4 * (16 * (x / 4) ^ 3 + 36 * (x / 4) ^ 2 + 27 * (x / 4) + 6) + 3 := by
      nth_rw 1 [hx_eq]; ring
    omega

/-- **Mordell's even-cube obstruction family $k = b^3 - c^2$**: if $b \equiv 2 \pmod 4$,
$2 \nmid c$, and no prime $p \equiv 3 \pmod 4$ divides $c$, then $y^2 = x^3 + b^3 - c^2$ has no
integer points. -/
theorem not_isBachetMordellPoint_pow_three_sub_sq {b c : ℤ} (hb : b % 4 = 2)
    (hc_odd : ¬ (2 : ℤ) ∣ c) (hc_prime : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ c)
    (x y : ℤ) : ¬ IsBachetMordellPoint (b ^ 3 - c ^ 2) x y := by
  rw [isBachetMordellPoint_iff]
  intro h
  have hbc : (b ^ 3 - c ^ 2) % 4 = 3 := by
    have hb0 : b = 4 * (b / 4) + 2 := by omega
    rcases (by omega : c % 4 = 1 ∨ c % 4 = 3) with hc1 | hc3
    · have hc0 : c = 4 * (c / 4) + 1 := by omega
      have h_eq : b ^ 3 - c ^ 2 = 4 * (16 * (b / 4) ^ 3 + 24 * (b / 4) ^ 2 + 12 * (b / 4) + 1 -
          4 * (c / 4) ^ 2 - 2 * (c / 4)) + 3 := by nth_rw 1 [hb0, hc0]; ring
      omega
    · have hc0 : c = 4 * (c / 4) + 3 := by omega
      have h_eq : b ^ 3 - c ^ 2 = 4 * (16 * (b / 4) ^ 3 + 24 * (b / 4) ^ 2 + 12 * (b / 4) - 1 -
          4 * (c / 4) ^ 2 - 6 * (c / 4)) + 3 := by nth_rw 1 [hb0, hc0]; ring
      omega
  have hx1 : x % 4 = 1 := mod_four_eq_one_of_sq_eq_pow_three_add_mod_four_eq_three hbc h
  have hc_nz : c ≠ 0 := fun hc0 ↦ hc_odd (hc0 ▸ dvd_zero 2)
  have hsum_pos : 0 < x ^ 3 + b ^ 3 := by
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_nz
    nlinarith [sq_nonneg y]
  have hxb_pos : 0 < x + b := by
    by_contra hle
    push Not at hle
    have hfac : x ^ 3 + b ^ 3 = (x + b) * (x ^ 2 - x * b + b ^ 2) := by ring
    have hq_nonneg : 0 ≤ x ^ 2 - x * b + b ^ 2 := by
      nlinarith [sq_nonneg (2 * x - b), sq_nonneg b]
    nlinarith
  obtain ⟨n, hn_eq⟩ := Int.eq_ofNat_of_zero_le hxb_pos.le
  have hn_mod : n % 4 = 3 := by omega
  obtain ⟨p, hp_prime, hp3, hp_dvd_n⟩ := exists_prime_mod_four_eq_three_dvd n hn_mod
  have hp_dvd_xb : (p : ℤ) ∣ x + b := by
    rw [hn_eq]
    exact Int.ofNat_dvd.2 hp_dvd_n
  have hp_dvd_sum : (p : ℤ) ∣ y ^ 2 + c ^ 2 := by
    have hfac : y ^ 2 + c ^ 2 = (x + b) * (x ^ 2 - x * b + b ^ 2) := by linear_combination h
    rw [hfac]
    exact _root_.dvd_mul_of_dvd_left hp_dvd_xb _
  exact hc_prime p hp_prime hp3
    (dvd_of_dvd_sq_add_sq_of_mod_four_eq_three hp_prime hp3 hp_dvd_sum).2

/-- **Mordell's even-cube obstruction family** in locus form: $\mathcal{B}(b^3 - c^2) = \emptyset$
whenever $b \equiv 2 \pmod 4$, $2 \nmid c$, and no prime $p \equiv 3 \pmod 4$ divides $c$. -/
theorem bachetMordellSet_pow_three_sub_sq_eq_empty {b c : ℤ} (hb : b % 4 = 2)
    (hc_odd : ¬ (2 : ℤ) ∣ c) (hc_prime : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ c) :
    bachetMordellSet (b ^ 3 - c ^ 2) = ∅ := by
  ext ⟨x, y⟩
  rw [mem_bachetMordellSet_iff_isBachetMordellPoint]
  simpa using not_isBachetMordellPoint_pow_three_sub_sq hb hc_odd hc_prime x y

/-- **Mordell's odd-cube obstruction family $k = a^3 - 4 c^2$**: if $a \equiv 3 \pmod 4$ and no
prime $p \equiv 3 \pmod 4$ divides $c$, then $y^2 = x^3 + a^3 - 4 c^2$ has no integer points. -/
theorem not_isBachetMordellPoint_pow_three_sub_four_mul_sq {a c : ℤ} (ha : a % 4 = 3)
    (hc_prime : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ c) (x y : ℤ) :
    ¬ IsBachetMordellPoint (a ^ 3 - 4 * c ^ 2) x y := by
  rw [isBachetMordellPoint_iff]
  intro h
  have hac : (a ^ 3 - 4 * c ^ 2) % 4 = 3 := by
    have ha0 : a = 4 * (a / 4) + 3 := by omega
    have h_eq : a ^ 3 - 4 * c ^ 2 =
        4 * (16 * (a / 4) ^ 3 + 36 * (a / 4) ^ 2 + 27 * (a / 4) + 6 - c ^ 2) + 3 := by
      nth_rw 1 [ha0]; ring
    omega
  have hx1 : x % 4 = 1 := mod_four_eq_one_of_sq_eq_pow_three_add_mod_four_eq_three hac h
  set M : ℤ := x ^ 2 - a * x + a ^ 2 with hM_def
  have ha_nz : a ≠ 0 := by omega
  have hM_pos : 0 < M := by
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha_nz
    nlinarith [sq_nonneg (2 * x - a)]
  have hM_mod : M % 4 = 3 := by
    have hx0 : x = 4 * (x / 4) + 1 := by omega
    have ha0 : a = 4 * (a / 4) + 3 := by omega
    have h_eq : M = 4 * (4 * (x / 4) ^ 2 + 2 * (x / 4) - 4 * (a / 4) * (x / 4) - (a / 4) -
        3 * (x / 4) + 4 * (a / 4) ^ 2 + 6 * (a / 4) + 1) + 3 := by
      rw [hM_def]; nth_rw 1 [hx0]; nth_rw 2 [hx0]; nth_rw 1 [ha0]; nth_rw 2 [ha0]; ring
    omega
  obtain ⟨n, hn_eq⟩ := Int.eq_ofNat_of_zero_le hM_pos.le
  have hn_mod : n % 4 = 3 := by omega
  obtain ⟨p, hp_prime, hp3, hp_dvd_n⟩ := exists_prime_mod_four_eq_three_dvd n hn_mod
  have hp_dvd_M : (p : ℤ) ∣ M := by
    rw [hn_eq]
    exact Int.ofNat_dvd.2 hp_dvd_n
  have hp_dvd_sum : (p : ℤ) ∣ y ^ 2 + (2 * c) ^ 2 := by
    have hfac : y ^ 2 + (2 * c) ^ 2 = (x + a) * M := by
      rw [hM_def]; linear_combination h
    rw [hfac]
    exact _root_.dvd_mul_of_dvd_right hp_dvd_M _
  have hp_dvd_2c : (p : ℤ) ∣ 2 * c :=
    (dvd_of_dvd_sq_add_sq_of_mod_four_eq_three hp_prime hp3 hp_dvd_sum).2
  have hp_cop2 : IsCoprime (p : ℤ) 2 := by
    have hp_odd : Odd (p : ℤ) := ⟨p / 2, by omega⟩
    exact Int.isCoprime_two_right.2 hp_odd
  exact hc_prime p hp_prime hp3 (hp_cop2.dvd_of_dvd_mul_left hp_dvd_2c)

/-- **Mordell's odd-cube obstruction family** in locus form: $\mathcal{B}(a^3 - 4 c^2) = \emptyset$
whenever $a \equiv 3 \pmod 4$ and no prime $p \equiv 3 \pmod 4$ divides $c$. -/
theorem bachetMordellSet_pow_three_sub_four_mul_sq_eq_empty {a c : ℤ} (ha : a % 4 = 3)
    (hc_prime : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ c) :
    bachetMordellSet (a ^ 3 - 4 * c ^ 2) = ∅ := by
  ext ⟨x, y⟩
  rw [mem_bachetMordellSet_iff_isBachetMordellPoint]
  simpa using not_isBachetMordellPoint_pow_three_sub_four_mul_sq ha hc_prime x y

end Int

/-! ### Lebesgue's curve $y^2 = x^3 + 7$ -/

namespace MvPolynomial

/-- The bivariate polynomial $F_{\mathrm{Leb}}(X_0, X_1) := X_1^2 - X_0^3 - 7 \in
\mathbb{Z}[X_0, X_1]$ cutting out Lebesgue's curve $y^2 = x^3 + 7$. -/
noncomputable def lebesgueCurvePoly : MvPolynomial (Fin 2) ℤ :=
  X 1 ^ 2 - X 0 ^ 3 - 7

/-- Definitional unfolding of `MvPolynomial.lebesgueCurvePoly`. -/
theorem lebesgueCurvePoly_def :
    lebesgueCurvePoly = (X 1 ^ 2 - X 0 ^ 3 - 7 : MvPolynomial (Fin 2) ℤ) := (rfl)

/-- Evaluation of `MvPolynomial.lebesgueCurvePoly` along any ring homomorphism into a commutative
ring `R`. -/
@[simp, grind =]
theorem eval₂_lebesgueCurvePoly {R : Type*} [CommRing R] (f : ℤ →+* R) (v : Fin 2 → R) :
    eval₂ f v lebesgueCurvePoly = v 1 ^ 2 - v 0 ^ 3 - 7 := by
  simp [lebesgueCurvePoly_def]

/-- Integer evaluation of `MvPolynomial.lebesgueCurvePoly`. -/
@[simp, grind =]
theorem eval_lebesgueCurvePoly (v : Fin 2 → ℤ) :
    eval v lebesgueCurvePoly = v 1 ^ 2 - v 0 ^ 3 - 7 := by
  simp [lebesgueCurvePoly_def]

/-- **Real solvability of Lebesgue's curve**: the polynomial $F_{\mathrm{Leb}}(X_0, X_1) =
X_1^2 - X_0^3 - 7$ has a real zero (witnessed by $(0, \sqrt{7}) \in \mathbb{R}^2$). -/
theorem exists_real_eval₂_lebesgueCurvePoly_eq_zero :
    ∃ v : Fin 2 → ℝ, eval₂ (Int.castRingHom ℝ) v lebesgueCurvePoly = 0 := by
  refine ⟨![0, Real.sqrt 7], ?_⟩
  rw [eval₂_lebesgueCurvePoly]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  linarith

end MvPolynomial

namespace Int

/-- **Lebesgue's theorem on $y^2 = x^3 + 7$**: no integer pair $(x, y) \in \mathbb{Z}^2$ satisfies
`Int.IsBachetMordellPoint 7 x y` (immediate from Mordell's even-cube obstruction at $b = 2$,
$c = 1$, where $2^3 - 1^2 = 7$). -/
theorem not_isBachetMordellPoint_seven (x y : ℤ) :
    ¬ IsBachetMordellPoint 7 x y := by
  have h7 : (7 : ℤ) = 2 ^ 3 - 1 ^ 2 := by norm_num
  rw [h7]
  exact not_isBachetMordellPoint_pow_three_sub_sq (by decide) (by decide)
    (fun p hp _ hdvd ↦ hp.not_dvd_one (Int.natCast_dvd_natCast.1 hdvd)) x y

/-- **Lebesgue's theorem** in equation form: $y^2 \neq x^3 + 7$ for all $x, y \in \mathbb{Z}$. -/
theorem sq_ne_pow_three_add_seven (x y : ℤ) :
    y ^ 2 ≠ x ^ 3 + 7 :=
  isBachetMordellPoint_iff.not.1 (not_isBachetMordellPoint_seven x y)

/-- **Lebesgue's theorem** in locus form: $\mathcal{B}(7) = \emptyset$. -/
@[simp]
theorem bachetMordellSet_seven :
    bachetMordellSet 7 = ∅ := by
  ext ⟨x, y⟩
  rw [mem_bachetMordellSet_iff_isBachetMordellPoint]
  simpa using not_isBachetMordellPoint_seven x y

/-- Lebesgue's polynomial $F_{\mathrm{Leb}} = X_1^2 - X_0^3 - 7$ has no integer zero in
$\mathbb{Z}^2$. -/
theorem not_exists_eval_lebesgueCurvePoly_eq_zero :
    ¬ ∃ v : Fin 2 → ℤ, MvPolynomial.eval v MvPolynomial.lebesgueCurvePoly = 0 := by
  rintro ⟨v, hv⟩
  rw [MvPolynomial.eval_lebesgueCurvePoly] at hv
  exact sq_ne_pow_three_add_seven (v 0) (v 1) (by omega)

section ModularLebesgue

open Polynomial

private lemma poly_taylor_mod (P : ℤ[X]) (a m : ℤ) :
    P.eval (a + m) ≡ P.eval a + P.derivative.eval a * m [ZMOD m ^ 2] := by
  have hcomp : P.eval (a + m) = (P.taylor a).eval m := by
    rw [taylor_apply, eval_comp, eval_add, eval_X, eval_C, add_comm]
  rw [hcomp]
  set Q := P.taylor a
  have hQ0 : Q.coeff 0 = P.eval a := taylor_coeff_zero a P
  have hQ1 : Q.coeff 1 = P.derivative.eval a := taylor_coeff_one a P
  rw [← hQ0, ← hQ1, Int.modEq_iff_dvd]
  suffices ∀ R : ℤ[X], m ^ 2 ∣ (R.coeff 0 + R.coeff 1 * m) - R.eval m from this Q
  intro R
  induction R using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [coeff_add, eval_add]
    convert dvd_add hf hg using 1
    ring
  | monomial k c =>
    rcases k with _ | _ | k
    · have h0 : (monomial 0 c).coeff 0 = c := coeff_monomial_same 0 c
      have h1 : (monomial 0 c).coeff 1 = 0 := by rw [coeff_monomial]; simp
      rw [h0, h1, eval_monomial]
      simp
    · have h0 : (monomial 1 c).coeff 0 = 0 := by rw [coeff_monomial]; simp
      have h1 : (monomial 1 c).coeff 1 = c := coeff_monomial_same 1 c
      rw [h0, h1, eval_monomial]
      simp
    · have h0 : (monomial (k + 2) c).coeff 0 = 0 := by rw [coeff_monomial]; simp
      have h1 : (monomial (k + 2) c).coeff 1 = 0 := by rw [coeff_monomial]; simp
      rw [h0, h1, eval_monomial]
      exact ⟨-c * m ^ k, by ring⟩

private lemma poly_eval_modEq (Q : ℤ[X]) {a b p : ℤ} (hab : a ≡ b [ZMOD p]) :
    Q.eval a ≡ Q.eval b [ZMOD p] := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [eval_add]
    exact hf.add hg
  | monomial k c =>
    simp only [eval_monomial]
    exact (Int.ModEq.refl c).mul (hab.pow k)

private lemma hensel_lift_int (P : ℤ[X]) {p a₀ : ℤ} (h0 : P.eval a₀ ≡ 0 [ZMOD p])
    (hcop : IsCoprime (P.derivative.eval a₀) p) (r : ℕ) :
    ∃ a : ℤ, P.eval a ≡ 0 [ZMOD p ^ r] ∧ a ≡ a₀ [ZMOD p] := by
  induction r with
  | zero =>
    exact ⟨a₀, by simp [Int.ModEq], Int.ModEq.refl a₀⟩
  | succ r ih =>
    rcases r with _ | r
    · exact ⟨a₀, by simpa using h0, Int.ModEq.refl a₀⟩
    obtain ⟨a, ha_pow, ha_mod⟩ := ih
    obtain ⟨q, hq⟩ : p ^ (r + 1) ∣ P.eval a := by
      simpa [Int.modEq_zero_iff_dvd] using ha_pow
    have hderiv_mod : P.derivative.eval a ≡ P.derivative.eval a₀ [ZMOD p] :=
      poly_eval_modEq P.derivative ha_mod
    have hcop_a : IsCoprime (P.derivative.eval a) p := by
      obtain ⟨u, v, huv⟩ := hcop
      obtain ⟨t, ht⟩ : p ∣ P.derivative.eval a - P.derivative.eval a₀ :=
        Int.ModEq.dvd hderiv_mod.symm
      exact ⟨u, v - u * t, by linear_combination huv + u * ht⟩
    obtain ⟨u, v, huv⟩ := hcop_a
    set k : ℤ := -u * q
    refine ⟨a + k * p ^ (r + 1), ?_, ?_⟩
    · have htaylor := poly_taylor_mod P a (k * p ^ (r + 1))
      have hdiv : p ^ (r + 2) ∣ (k * p ^ (r + 1)) ^ 2 := ⟨k ^ 2 * p ^ r, by ring⟩
      have htaylor' : P.eval (a + k * p ^ (r + 1)) ≡
          P.eval a + P.derivative.eval a * (k * p ^ (r + 1)) [ZMOD p ^ (r + 2)] :=
        htaylor.of_dvd hdiv
      refine htaylor'.trans ?_
      rw [Int.modEq_zero_iff_dvd]
      refine ⟨v * q, ?_⟩
      rw [hq]
      linear_combination -q * p ^ (r + 1) * huv
    · have hkp : a + k * p ^ (r + 1) ≡ a [ZMOD p] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-k * p ^ r, by ring⟩
      exact hkp.trans ha_mod

private lemma lift_cubic_seven {p a₀ : ℤ} (h0 : a₀ ^ 3 + 7 ≡ 0 [ZMOD p])
    (hcop : IsCoprime (3 * a₀ ^ 2) p) (r : ℕ) :
    ∃ a : ℤ, p ^ r ∣ a ^ 3 + 7 := by
  let P : ℤ[X] := X ^ 3 + C 7
  have hP_eval : ∀ z : ℤ, P.eval z = z ^ 3 + 7 := fun z ↦ by simp [P]
  have hP_deriv : P.derivative.eval a₀ = 3 * a₀ ^ 2 := by
    have hd : P.derivative = C 3 * X ^ 2 := by simp [P, derivative_add]
    rw [hd]; simp
  obtain ⟨a, ha, _⟩ := hensel_lift_int P (by rwa [hP_eval]) (by rwa [hP_deriv]) r
  exact ⟨a, by simpa [hP_eval, Int.modEq_zero_iff_dvd] using ha⟩

private lemma lift_quad_const (c : ℤ) {p a₀ : ℤ} (h0 : a₀ ^ 2 - c ≡ 0 [ZMOD p])
    (hcop : IsCoprime (2 * a₀) p) (r : ℕ) :
    ∃ a : ℤ, p ^ r ∣ a ^ 2 - c := by
  let P : ℤ[X] := X ^ 2 - C c
  have hP_eval : ∀ z : ℤ, P.eval z = z ^ 2 - c := fun z ↦ by simp [P]
  have hP_deriv : P.derivative.eval a₀ = 2 * a₀ := by
    have hd : P.derivative = C 2 * X := by simp [P, derivative_sub]
    rw [hd]; simp
  obtain ⟨a, ha, _⟩ := hensel_lift_int P (by rwa [hP_eval]) (by rwa [hP_deriv]) r
  exact ⟨a, by simpa [hP_eval, Int.modEq_zero_iff_dvd] using ha⟩

private lemma exists_zmod_prime_ge_eleven {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    ∃ x y : ZMod p, y ^ 2 = x ^ 3 + 7 ∧ y ≠ 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, 0, 7⟩
  have hΔ : W.Δ ≠ 0 := by
    have hΔ_eq : W.Δ = ((-21168 : ℤ) : ZMod p) := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      norm_num
    rw [hΔ_eq]
    intro hz
    have hdvd : (p : ℤ) ∣ -21168 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-21168) p).1 hz
    have hdvd_nat : p ∣ 21168 := Int.natCast_dvd_natCast.1 (dvd_neg.1 hdvd)
    have hfac : (21168 : ℕ) = 2 ^ 4 * 3 ^ 3 * 7 ^ 2 := by norm_num
    rw [hfac] at hdvd_nat
    rcases hp.dvd_mul.1 hdvd_nat with h23 | h7
    · rcases hp.dvd_mul.1 h23 with h2 | h3
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2); omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h3); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h7); omega
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have hhasse := W.hasse_bound
  rw [Nat.card_zmod p] at hhasse
  have hgt4 : 4 < Nat.card W.toAffine.Point := by
    by_contra hle
    push Not at hle
    have hp_sq : 4 * (p : ℤ) < ((p : ℤ) + 1 - 4) ^ 2 := by nlinarith
    have hmon :
        ((p : ℤ) + 1 - 4) ^ 2 ≤ ((Nat.card W.toAffine.Point : ℤ) - ((p : ℤ) + 1)) ^ 2 := by
      have hcard_le : (Nat.card W.toAffine.Point : ℤ) ≤ 4 := by exact_mod_cast hle
      nlinarith
    linarith
  have hcard_aff : 3 < Nat.card {xy : ZMod p × ZMod p // W.toAffine.Equation xy.1 xy.2} := by
    have heq := W.pointCount_eq_card_point
    rw [WeierstrassCurve.pointCount_def] at heq
    omega
  by_contra hall
  push Not at hall
  let P : (ZMod p)[X] := X ^ 3 + C 7
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun f ↦ f.coeff 3) h0
    simp [P] at hcoeff
  have hdeg : P.degree ≤ 3 := by
    dsimp [P]
    compute_degree!
  let S : Finset (ZMod p) := P.roots.toFinset
  have hS_card : S.card ≤ 3 := by
    have hroots : (Multiset.card P.roots : WithBot ℕ) ≤ 3 :=
      (Polynomial.card_roots hP_ne).trans hdeg
    have hroots_nat : Multiset.card P.roots ≤ 3 := WithBot.coe_le_coe.1 hroots
    exact (Multiset.toFinset_card_le P.roots).trans hroots_nat
  let f : {xy : ZMod p × ZMod p // W.toAffine.Equation xy.1 xy.2} → S := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
    have heq : y ^ 2 = x ^ 3 + 7 := by
      simpa [W, WeierstrassCurve.Affine.equation_iff] using hxy
    have hy0 : y = 0 := hall x y heq
    refine ⟨x, Multiset.mem_toFinset.2 ((mem_roots hP_ne).2 ?_)⟩
    simp [IsRoot, P, ← heq, hy0]
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ hfeq
    have hx : x₁ = x₂ := Subtype.ext_iff.1 hfeq
    have hy₁ : y₁ = 0 := hall x₁ y₁ (by simpa [W, WeierstrassCurve.Affine.equation_iff] using h₁)
    have hy₂ : y₂ = 0 := hall x₂ y₂ (by simpa [W, WeierstrassCurve.Affine.equation_iff] using h₂)
    subst hx hy₁ hy₂
    rfl
  have hle_S : Nat.card {xy : ZMod p × ZMod p // W.toAffine.Equation xy.1 xy.2} ≤ S.card := by
    rw [← Nat.card_eq_finsetCard S]
    exact Nat.card_le_card_of_injective f hf_inj
  omega

private lemma exists_zmod_prime_pow {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ∃ x y : ZMod (p ^ r), y ^ 2 = x ^ 3 + 7 := by
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨a, ha⟩ := lift_cubic_seven (p := 2) (a₀ := 1) (by decide) (by decide) r
    refine ⟨(a : ZMod (2 ^ r)), 0, ?_⟩
    have hz : (((a ^ 3 + 7 : ℤ)) : ZMod (2 ^ r)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ r)).2 (by simpa using ha)
    push_cast at hz; linear_combination -hz
  by_cases hp3 : p = 3
  · subst hp3
    obtain ⟨a, ha⟩ := lift_quad_const 7 (p := 3) (a₀ := 1) (by decide) (by decide) r
    refine ⟨0, (a : ZMod (3 ^ r)), ?_⟩
    have hz : (((a ^ 2 - 7 : ℤ)) : ZMod (3 ^ r)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ r)).2 (by simpa using ha)
    push_cast at hz; linear_combination hz
  by_cases hp5 : p = 5
  · subst hp5
    obtain ⟨a, ha⟩ := lift_cubic_seven (p := 5) (a₀ := 2) (by decide) (by decide) r
    refine ⟨(a : ZMod (5 ^ r)), 0, ?_⟩
    have hz : (((a ^ 3 + 7 : ℤ)) : ZMod (5 ^ r)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (5 ^ r)).2 (by simpa using ha)
    push_cast at hz; linear_combination -hz
  by_cases hp7 : p = 7
  · subst hp7
    obtain ⟨a, ha⟩ := lift_quad_const 8 (p := 7) (a₀ := 1) (by decide) (by decide) r
    refine ⟨1, (a : ZMod (7 ^ r)), ?_⟩
    have hz : (((a ^ 2 - 8 : ℤ)) : ZMod (7 ^ r)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (7 ^ r)).2 (by simpa using ha)
    push_cast at hz; linear_combination hz
  have hp11 : 11 ≤ p := by
    have hp_ge2 := hp.two_le
    by_contra hlt
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · exact (by decide : ¬ Nat.Prime 4) hp
    · exact hp5 rfl
    · exact (by decide : ¬ Nat.Prime 6) hp
    · exact hp7 rfl
    · exact (by decide : ¬ Nat.Prime 8) hp
    · exact (by decide : ¬ Nat.Prime 9) hp
    · exact (by decide : ¬ Nat.Prime 10) hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x₀, y₀, hxy₀, hy₀_ne⟩ := exists_zmod_prime_ge_eleven hp hp11
  let x₁ : ℤ := x₀.val
  let y₁ : ℤ := y₀.val
  have hx₁_cast : (x₁ : ZMod p) = x₀ := by
    simp only [x₁, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hy₁_cast : (y₁ : ZMod p) = y₀ := by
    simp only [y₁, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h0 : y₁ ^ 2 - (x₁ ^ 3 + 7) ≡ 0 [ZMOD p] := by
    rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hx₁_cast, hy₁_cast]
    exact sub_eq_zero.2 hxy₀
  have hcop : IsCoprime (2 * y₁) p := by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    refine ((hp_int.coprime_iff_not_dvd).2 (fun hdvd ↦ ?_)).symm
    rcases hp_int.dvd_or_dvd hdvd with hp2' | hpy
    · have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.1 hp2')
      omega
    · apply hy₀_ne
      rw [← hy₁_cast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hpy
  obtain ⟨a, ha⟩ := lift_quad_const (x₁ ^ 3 + 7) h0 hcop r
  refine ⟨(x₁ : ZMod (p ^ r)), (a : ZMod (p ^ r)), ?_⟩
  have hz : (((a ^ 2 - (x₁ ^ 3 + 7) : ℤ)) : ZMod (p ^ r)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ r)).2 (by simpa using ha)
  push_cast at hz
  linear_combination hz

private lemma crt_zmod_seven {a b n : ℕ} (hdecomp : a * b = n) (hcop : a.Coprime b)
    (h₁ : ∃ x y : ZMod a, y ^ 2 = x ^ 3 + 7) (h₂ : ∃ x y : ZMod b, y ^ 2 = x ^ 3 + 7) :
    ∃ x y : ZMod n, y ^ 2 = x ^ 3 + 7 := by
  subst hdecomp
  obtain ⟨x₁, y₁, hx₁⟩ := h₁
  obtain ⟨x₂, y₂, hx₂⟩ := h₂
  let e := ZMod.chineseRemainder hcop
  refine ⟨e.symm (x₁, x₂), e.symm (y₁, y₂), e.injective ?_⟩
  simp only [map_pow, map_add, map_ofNat, RingEquiv.apply_symm_apply]
  ext
  · simpa using hx₁
  · simpa using hx₂

private lemma exists_zmod_of_pos : ∀ n : ℕ, 0 < n → ∃ x y : ZMod n, y ^ 2 = x ^ 3 + 7 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨0, 0, Subsingleton.elim _ _⟩
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    let r := n.factorization p
    let m := ordCompl[p] n
    have hdecomp : p ^ r * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hcop : (p ^ r).Coprime m := (Nat.coprime_ordCompl hp (by omega)).pow_left r
    have hm_pos : 0 < m := Nat.ordCompl_pos p (by omega)
    have hr_pos : 1 ≤ r :=
      (hp.dvd_iff_one_le_factorization (by omega)).1 (Nat.minFac_dvd n)
    have hm_lt : m < n := by
      have hpr_gt : 1 < p ^ r := one_lt_pow₀ hp.one_lt (by omega)
      nlinarith
    exact crt_zmod_seven hdecomp hcop (exists_zmod_prime_pow hp r) (ih m hm_lt hm_pos)

/-- **Modular solvability of Lebesgue's curve $y^2 = x^3 + 7$ modulo every $q \ge 1$**: for every
nonzero natural number $q$, there exist $x, y \in \mathbb{Z}/q\mathbb{Z}$ with $y^2 = x^3 + 7$. -/
theorem exists_zmod_sq_eq_pow_three_add_seven (q : ℕ) [NeZero q] :
    ∃ x y : ZMod q, y ^ 2 = x ^ 3 + 7 :=
  exists_zmod_of_pos q (Nat.pos_of_ne_zero (NeZero.ne q))

/-- **Sharp boundary failure at $q = 0$**: since $\mathbb{Z}/0\mathbb{Z} = \mathbb{Z}$, the
equation $y^2 = x^3 + 7$ has no solution in `ZMod 0`, showing that `[NeZero q]` in
`Int.exists_zmod_sq_eq_pow_three_add_seven` is sharp. -/
theorem not_exists_zmod_zero_sq_eq_pow_three_add_seven :
    ¬ ∃ x y : ZMod 0, y ^ 2 = x ^ 3 + 7 := by
  rintro ⟨x, y, hxy⟩
  exact sq_ne_pow_three_add_seven x y hxy

end ModularLebesgue

end Int

namespace MvPolynomial

/-- **Modular solvability of $F_{\mathrm{Leb}}$ modulo every $q \ge 1$**: for every nonzero natural
number $q$, Lebesgue's polynomial $X_1^2 - X_0^3 - 7 \in \mathbb{Z}[X_0, X_1]$ has a root in
$(\mathbb{Z}/q\mathbb{Z})^2$. -/
theorem exists_zmod_eval_lebesgueCurvePoly_eq_zero (q : ℕ) [NeZero q] :
    ∃ u : Fin 2 → ZMod q, eval₂ (Int.castRingHom (ZMod q)) u lebesgueCurvePoly = 0 := by
  obtain ⟨x, y, hxy⟩ := Int.exists_zmod_sq_eq_pow_three_add_seven q
  refine ⟨![x, y], ?_⟩
  rw [eval₂_lebesgueCurvePoly]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  linear_combination hxy

/-- **Sharp boundary failure at $q = 0$ for $F_{\mathrm{Leb}}$**: Lebesgue's polynomial has no
zero over `ZMod 0`. -/
theorem not_exists_zmod_zero_eval_lebesgueCurvePoly_eq_zero :
    ¬ ∃ u : Fin 2 → ZMod 0, eval₂ (Int.castRingHom (ZMod 0)) u lebesgueCurvePoly = 0 := by
  rintro ⟨u, hu⟩
  rw [eval₂_lebesgueCurvePoly] at hu
  exact Int.not_exists_zmod_zero_sq_eq_pow_three_add_seven ⟨u 0, u 1, by linear_combination hu⟩

end MvPolynomial

namespace Int

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Positive non-vacuity witness for `Int.IsBachetMordellPoint` on $\mathbb{Z}$. -/
theorem exists_isBachetMordellPoint :
    ∃ k x y : ℤ, IsBachetMordellPoint k x y :=
  ⟨-2, 3, 5, isBachetMordellPoint_iff.2 (by decide)⟩

/-- Negative non-tautology witness for `Int.IsBachetMordellPoint` on $\mathbb{Z}$. -/
theorem exists_not_isBachetMordellPoint :
    ∃ k x y : ℤ, ¬ IsBachetMordellPoint k x y :=
  ⟨7, 0, 0, not_isBachetMordellPoint_seven 0 0⟩

/-- Positive non-vacuity witness: the integral locus $\mathcal{B}(-1)$ is nonempty. -/
theorem bachetMordellSet_neg_one_nonempty :
    (bachetMordellSet (-1)).Nonempty :=
  ⟨(1, 0), by simp⟩

/-- Positive non-vacuity witness: the integral locus $\mathcal{B}(-2)$ is nonempty. -/
theorem bachetMordellSet_neg_two_nonempty :
    (bachetMordellSet (-2)).Nonempty :=
  ⟨(3, 5), by simp⟩

end Int

end
