module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum
import Mathlib.NumberTheory.SumTwoSquares
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Quadratic Polynomial Character Sums, Jacobsthal Sums, and Prime-Power Two-Square Parameters

This module develops complete quadratic polynomial character sums over finite fields of odd
characteristic, the Jacobsthal sum $\phi_F(a) = \sum_{x \in F} \chi_F(x (x^2 + a))$ with its
invariance and scaling laws, the fourth-power criterion for $-1$, and the canonical
sum-of-two-squares parameter $s \equiv 1 \pmod{4}$ attached to split prime powers $p^d$
($p \equiv 1 \pmod{4}$) and inert even prime powers ($p \equiv 3 \pmod{4}$, $2 \mid d$).

## Main declarations

* `PaperLib.FiniteField.sum_comp_sq_eq_sum_one_add_quadraticChar`,
  `PaperLib.FiniteField.sum_quadraticChar_quadratic`,
  `PaperLib.FiniteField.sum_quadraticChar_quadratic_general`,
  `PaperLib.FiniteField.sum_quadraticChar_quadratic_of_disc_eq_zero`: square-fiber weighting and
  complete quadratic polynomial character sum evaluations in odd characteristic.
* `PaperLib.FiniteField.jacobsthalSum`, `PaperLib.FiniteField.jacobsthalSum_def`,
  `PaperLib.FiniteField.jacobsthalSum_zero`, `PaperLib.FiniteField.jacobsthalSum_ringEquiv`,
  `PaperLib.FiniteField.jacobsthalSum_mul_sq_of_ne_zero`,
  `PaperLib.FiniteField.jacobsthalSum_mul_sq`, `PaperLib.FiniteField.jacobsthalSum_mul_pow_four`,
  `PaperLib.FiniteField.jacobsthalSum_eq_zero_of_card_mod_four_eq_three`,
  `PaperLib.FiniteField.isFourthPower_neg_one_iff`: Jacobsthal sums, ring-isomorphism invariance,
  square/fourth-power scaling, vanishing for $|F| \equiv 3 \pmod{4}$, and the fourth-power
  criterion for $-1$.
* `PaperLib.GaussianInt.eq_unit_of_norm_eq_one`,
  `PaperLib.GaussianInt.not_dvd_re_pow_of_norm_eq_prime`,
  `PaperLib.Int.existsUnique_sq_add_sq_prime_pow`,
  `PaperLib.Int.eq_and_sq_eq_of_sq_add_sq_prime_pow`,
  `PaperLib.Int.sq_lt_prime_pow_of_sq_add_sq`,
  `PaperLib.Int.sq_neg_one_pow_mul_prime_pow_half`,
  `PaperLib.Int.emod_four_neg_one_pow_mul_prime_pow_half`,
  `PaperLib.Int.existsUnique_sq_eq_prime_pow_of_mod_four_eq_three`: Gaussian-integer unit
  classification, non-divisibility of real parts of split prime powers, unique canonical
  sum-of-two-squares parameter $s \equiv 1 \pmod{4}$ for $p^d$ ($p \equiv 1 \pmod{4}$), and the
  inert companion $s = (-1)^{d/2} p^{d/2}$ ($p \equiv 3 \pmod{4}$, $2 \mid d$).
-/

public section

namespace PaperLib

/-! ### 1. Quadratic Polynomial Character Sums -/

namespace FiniteField

section QuadraticCharPolynomialSum

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over a finite field `F` of odd characteristic, summing `f (x ^ 2)` over `x : F` weights each
`f y` by `1 + quadraticChar F y`, the number of square roots of `y` in `F`. -/
theorem sum_comp_sq_eq_sum_one_add_quadraticChar (hF : ringChar F ≠ 2) (f : F → ℤ) :
    ∑ x : F, f (x ^ 2) = ∑ y : F, (1 + quadraticChar F y) * f y := by
  simpa only [one_mul, zsmul_eq_mul, Int.cast_id] using
    TauCeti.sum_comp_mul_sq hF (one_ne_zero (α := F)) f

/-- Over a finite field `F` of odd characteristic, the complete quadratic character sum of a monic
quadratic polynomial `x ^ 2 + b * x + c` with nonzero discriminant `b ^ 2 - 4 * c ≠ 0` equals
`-1`. -/
theorem sum_quadraticChar_quadratic (hF : ringChar F ≠ 2) {b c : F}
    (hdisc : b ^ 2 - 4 * c ≠ 0) :
    (∑ x : F, quadraticChar F (x ^ 2 + b * x + c)) = -1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  set d : F := c - b ^ 2 / 4
  have hd : d ≠ 0 := by
    intro hd0
    apply hdisc
    have h4d : 4 * d = 0 := by rw [hd0, mul_zero]
    have h4eq : 4 * d = 4 * c - b ^ 2 := by dsimp [d]; field_simp [h4]
    linear_combination -(h4eq.symm.trans h4d)
  have hshift :
      (∑ x : F, quadraticChar F (x ^ 2 + b * x + c)) =
        ∑ y : F, quadraticChar F (y ^ 2 + d) := by
    rw [← Equiv.sum_comp (Equiv.subRight (b / 2))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Equiv.subRight_apply]
    congr 1
    dsimp [d]
    field_simp [h2, h4]
    ring
  rw [hshift, sum_comp_sq_eq_sum_one_add_quadraticChar hF (fun y ↦ quadraticChar F (y + d))]
  have hsplit :
      (∑ y : F, (1 + quadraticChar F y) * quadraticChar F (y + d)) =
        (∑ y : F, quadraticChar F (y + d)) +
          ∑ y : F, quadraticChar F (y * (1 * y + d)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [add_mul, one_mul, one_mul, map_mul]
  have hsum_shift : ∑ y : F, quadraticChar F (y + d) = 0 := by
    have h := Equiv.sum_comp (Equiv.addRight d) (quadraticChar F)
    change ∑ y : F, quadraticChar F (y + d) = ∑ y : F, quadraticChar F y at h
    exact h.trans (quadraticChar_sum_zero hF)
  rw [hsplit, hsum_shift, _root_.FiniteField.sum_quadraticChar_mul_linear_of_ne_zero hF 1 hd,
    map_one, zero_add]

/-- Over a finite field `F` of odd characteristic, the complete quadratic character sum of
`a * x ^ 2 + b * x + c` with `a ≠ 0` and nonzero discriminant `b ^ 2 - 4 * a * c ≠ 0` equals
`-quadraticChar F a`. -/
theorem sum_quadraticChar_quadratic_general (hF : ringChar F ≠ 2) {a b c : F} (ha : a ≠ 0)
    (hdisc : b ^ 2 - 4 * a * c ≠ 0) :
    (∑ x : F, quadraticChar F (a * x ^ 2 + b * x + c)) = -quadraticChar F a := by
  have hfac : ∀ x : F,
      quadraticChar F (a * x ^ 2 + b * x + c) =
        quadraticChar F a * quadraticChar F (x ^ 2 + (b / a) * x + c / a) := fun x ↦ by
    rw [← map_mul]
    congr 1
    field_simp [ha]
  have hdisc' : (b / a) ^ 2 - 4 * (c / a) ≠ 0 := by
    have heq : (b / a) ^ 2 - 4 * (c / a) = (b ^ 2 - 4 * a * c) / a ^ 2 := by
      field_simp [ha]
    rw [heq]
    exact div_ne_zero hdisc (pow_ne_zero 2 ha)
  simp_rw [hfac, ← Finset.mul_sum, sum_quadraticChar_quadratic hF hdisc', mul_neg_one]

/-- Over a finite field `F` of odd characteristic, the complete quadratic character sum of a
degenerate quadratic polynomial `a * x ^ 2 + b * x + c` with `a ≠ 0` and discriminant
`b ^ 2 - 4 * a * c = 0` equals `(|F| - 1) * quadraticChar F a`. -/
theorem sum_quadraticChar_quadratic_of_disc_eq_zero (hF : ringChar F ≠ 2) {a b c : F}
    (ha : a ≠ 0) (hdisc : b ^ 2 - 4 * a * c = 0) :
    (∑ x : F, quadraticChar F (a * x ^ 2 + b * x + c)) =
      ((Fintype.card F : ℤ) - 1) * quadraticChar F a := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h2a : (2 : F) * a ≠ 0 := mul_ne_zero h2 ha
  have hshift :
      (∑ x : F, quadraticChar F (a * x ^ 2 + b * x + c)) =
        ∑ y : F, quadraticChar F (y * (a * y)) := by
    rw [← Equiv.sum_comp (Equiv.subRight (b / (2 * a)))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Equiv.subRight_apply]
    congr 1
    have hc : 4 * a * c = b ^ 2 := (sub_eq_zero.mp hdisc).symm
    have h4a : (4 : F) * a ≠ 0 := by
      rw [show (4 : F) * a = 2 * (2 * a) by ring]
      exact mul_ne_zero h2 h2a
    apply mul_left_cancel₀ h4a
    have hcalc : (4 * a) * (a * (y - b / (2 * a)) ^ 2 + b * (y - b / (2 * a)) + c) =
        (4 * a) * (y * (a * y)) + (4 * a * c - b ^ 2) := by
      field_simp [h2a]
      ring
    rw [hcalc, hc, sub_self, add_zero]
  rw [hshift, _root_.FiniteField.sum_quadraticChar_mul_self_mul]

end QuadraticCharPolynomialSum

/-! ### 2. Jacobsthal Sums & Fourth-Power Criterion for `-1` -/

section JacobsthalBasic

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The Jacobsthal sum $\phi_F(a) = \sum_{x \in F} \chi_F(x (x^2 + a))$ of parameter `a : F` over
a finite field `F`. -/
def jacobsthalSum (a : F) : ℤ :=
  ∑ x : F, quadraticChar F (x * (x ^ 2 + a))

/-- Defining sum expansion of `PaperLib.FiniteField.jacobsthalSum`. -/
theorem jacobsthalSum_def (a : F) :
    jacobsthalSum a = ∑ x : F, quadraticChar F (x * (x ^ 2 + a)) := by
  rfl

/-- Over a finite field `F` of odd characteristic, `jacobsthalSum (0 : F) = 0`. -/
theorem jacobsthalSum_zero (hF : ringChar F ≠ 2) : jacobsthalSum (0 : F) = 0 := by
  rw [jacobsthalSum_def]
  have hterm : ∀ x : F, quadraticChar F (x * (x ^ 2 + 0)) = quadraticChar F x := fun x ↦ by
    by_cases hx : x = 0
    · simp [hx]
    · rw [add_zero, map_mul, quadraticChar_sq_one' hx, mul_one]
  simp_rw [hterm]
  exact quadraticChar_sum_zero hF

/-- Any ring isomorphism `e : F ≃+* E` between finite fields preserves `jacobsthalSum`. -/
@[simp, grind =]
theorem jacobsthalSum_ringEquiv {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (e : F ≃+* E) (a : F) :
    jacobsthalSum (e a) = jacobsthalSum a := by
  rw [jacobsthalSum_def, jacobsthalSum_def, ← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmap : e.toEquiv x * (e.toEquiv x ^ 2 + e a) = e (x * (x ^ 2 + a)) := by simp
  rw [hmap, _root_.FiniteField.quadraticChar_ringEquiv]

/-- Scaling the parameter of `jacobsthalSum` by the square of a nonzero element `c : F` multiplies
the sum by `quadraticChar F c`. -/
theorem jacobsthalSum_mul_sq_of_ne_zero {c : F} (hc : c ≠ 0) (a : F) :
    jacobsthalSum (c ^ 2 * a) = quadraticChar F c * jacobsthalSum a := by
  rw [jacobsthalSum_def, jacobsthalSum_def, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ c hc)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Equiv.mulLeft₀_apply]
  have hpoly : c * y * ((c * y) ^ 2 + c ^ 2 * a) = c ^ 2 * (c * (y * (y ^ 2 + a))) := by ring
  rw [hpoly, map_mul, quadraticChar_sq_one' hc, one_mul, map_mul]

/-- Over a finite field `F` of odd characteristic, `jacobsthalSum (c ^ 2 * a)` equals
`quadraticChar F c * jacobsthalSum a` for all `c, a : F`. -/
theorem jacobsthalSum_mul_sq (hF : ringChar F ≠ 2) (c a : F) :
    jacobsthalSum (c ^ 2 * a) = quadraticChar F c * jacobsthalSum a := by
  by_cases hc : c = 0
  · subst hc
    simp [jacobsthalSum_zero hF]
  · exact jacobsthalSum_mul_sq_of_ne_zero hc a

/-- Scaling the parameter of `jacobsthalSum` by the fourth power of a nonzero element `c : F`
leaves `jacobsthalSum` invariant. -/
theorem jacobsthalSum_mul_pow_four {c : F} (hc : c ≠ 0) (a : F) :
    jacobsthalSum (c ^ 4 * a) = jacobsthalSum a := by
  rw [show c ^ 4 * a = (c ^ 2) ^ 2 * a by ring,
    jacobsthalSum_mul_sq_of_ne_zero (pow_ne_zero 2 hc) a, quadraticChar_sq_one' hc, one_mul]

/-- Over a finite field `F` with `|F| ≡ 3 (mod 4)`, `jacobsthalSum a = 0` for every `a : F`. -/
theorem jacobsthalSum_eq_zero_of_card_mod_four_eq_three (hF4 : Fintype.card F % 4 = 3) (a : F) :
    jacobsthalSum a = 0 := by
  rw [jacobsthalSum_def]
  have hnsq : ¬IsSquare (-1 : F) := by
    rw [_root_.FiniteField.isSquare_neg_one_iff, not_not]
    exact hF4
  have hodd : Function.Odd (fun x : F ↦ x * (x ^ 2 + a)) := fun x ↦ by ring
  exact quadraticChar_sum_comp_eq_zero_of_odd hnsq hodd

end JacobsthalBasic

section FourthPowerNegOne

variable {F : Type*} [Field F] [Fintype F]

/-- Over a finite field `F` of odd characteristic, `-1` is a fourth power in `F` if and only if
`|F| ≡ 1 (mod 8)`. -/
theorem isFourthPower_neg_one_iff (hF : ringChar F ≠ 2) :
    (∃ u : F, u ^ 4 = -1) ↔ Fintype.card F % 8 = 1 := by
  classical
  have hcard1 : 1 < Fintype.card F := Fintype.one_lt_card
  constructor
  · rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 4 ≠ 0)] at hu
      exact neg_ne_zero.mpr one_ne_zero hu.symm
    let u' : Fˣ := Units.mk0 u hu0
    have hu4 : u' ^ 4 = -1 := by ext; exact hu
    have hu8 : u' ^ 8 = 1 := by
      calc u' ^ 8 = (u' ^ 4) ^ 2 := by rw [← pow_mul]
        _ = (-1 : Fˣ) ^ 2 := by rw [hu4]
        _ = 1 := by simp
    have hu4_ne : u' ^ 4 ≠ 1 := by
      intro h1
      have hval : (-1 : F) = 1 := by
        rw [← hu]
        exact congrArg Units.val h1
      exact Ring.neg_one_ne_one_of_char_ne_two hF hval
    have hord8 : orderOf u' = 8 := by
      have hdvd : orderOf u' ∣ 8 := orderOf_dvd_of_pow_eq_one hu8
      have hndvd : ¬orderOf u' ∣ 4 := fun h ↦ hu4_ne (orderOf_dvd_iff_pow_eq_one.mp h)
      have hle : orderOf u' ≤ 8 := Nat.le_of_dvd (by decide) hdvd
      interval_cases h : orderOf u' <;> omega
    have h8dvd : 8 ∣ Fintype.card F - 1 := by
      rw [← Fintype.card_units, ← hord8]
      exact orderOf_dvd_card
    omega
  · intro hF8
    have h8dvd : 8 ∣ Fintype.card Fˣ := by
      rw [Fintype.card_units]
      omega
    obtain ⟨m, hm⟩ := h8dvd
    have hmpos : 0 < m := by
      rcases m with _ | m
      · rw [mul_zero] at hm
        exact absurd hm Fintype.card_ne_zero
      · exact Nat.succ_pos m
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hordg : orderOf g = Fintype.card Fˣ := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
    refine ⟨((g ^ m : Fˣ) : F), ?_⟩
    have h8 : (((g ^ m : Fˣ) : F) ^ 4) ^ 2 = 1 := by
      rw [← pow_mul, show 4 * 2 = 8 by decide, ← Units.val_pow_eq_pow_val, ← pow_mul,
        mul_comm m 8, ← hm, pow_card_eq_one, Units.val_one]
    rcases sq_eq_one_iff.mp h8 with h1 | hm1
    · exfalso
      have hpow : g ^ (4 * m) = 1 := by
        ext
        rw [mul_comm 4 m, pow_mul, Units.val_pow_eq_pow_val, Units.val_one]
        exact h1
      have hdvd : orderOf g ∣ 4 * m := orderOf_dvd_of_pow_eq_one hpow
      rw [hordg, hm] at hdvd
      have hle : 8 * m ≤ 4 * m := Nat.le_of_dvd (by omega) hdvd
      omega
    · exact hm1

end FourthPowerNegOne

end FiniteField

/-! ### 3. Canonical Sum-of-Two-Squares Parameter for Prime Powers -/

namespace GaussianInt

private lemma norm_eq_sq_add_sq_aux (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

private lemma norm_pow_aux (z : GaussianInt) (d : ℕ) : (z ^ d).norm = z.norm ^ d :=
  map_pow Zsqrtd.normMonoidHom z d

/-- Any Gaussian integer of norm `1` is one of the four units `1, -1, i, -i`. -/
theorem eq_unit_of_norm_eq_one {u : GaussianInt} (hu : u.norm = 1) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
    rw [← norm_eq_sq_add_sq_aux]
    exact hu
  have hre : u.re = 0 ∨ u.re = 1 ∨ u.re = -1 := by
    have hle : u.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.im]
    have hhi : u.re ≤ 1 := by nlinarith [sq_nonneg (u.re - 1)]
    have hlo : -1 ≤ u.re := by nlinarith [sq_nonneg (u.re + 1)]
    omega
  rcases hre with h | h | h
  · have him : u.im = 1 ∨ u.im = -1 := by
      rw [h] at hsq
      exact sq_eq_one_iff.mp (by linarith)
    rcases him with hi | hi
    · exact Or.inr (Or.inr (Or.inl (by ext <;> simp [h, hi])))
    · exact Or.inr (Or.inr (Or.inr (by ext <;> simp [h, hi])))
  · have him : u.im = 0 := by nlinarith [sq_nonneg u.im]
    exact Or.inl (by ext <;> simp [h, him])
  · have him : u.im = 0 := by nlinarith [sq_nonneg u.im]
    exact Or.inr (Or.inl (by ext <;> simp [h, him]))

private lemma prime_of_norm_eq_prime {p : ℕ} (hp : p.Prime) {π : GaussianInt}
    (hπ : π.norm = p) : Prime π := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 : π.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide) π).mpr hu
    have hp1 : p = 1 := Int.ofNat.inj (hπ.symm.trans h1)
    exact hp.ne_one hp1
  · intro a b hab
    have hmul : a.norm * b.norm = p := by
      rw [← Zsqrtd.norm_mul, ← hab, hπ]
    have ha0 : 0 ≤ a.norm := GaussianInt.norm_nonneg a
    have hb0 : 0 ≤ b.norm := GaussianInt.norm_nonneg b
    have hnat : a.norm.natAbs * b.norm.natAbs = p := by
      zify
      rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
      exact hmul
    rcases (Nat.dvd_prime hp).mp ⟨b.norm.natAbs, hnat.symm⟩ with ha1 | hap
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha1)
    · have hb1 : b.norm.natAbs = 1 := by
        rw [hap] at hnat
        exact mul_left_cancel₀ hp.ne_zero (hnat.trans (mul_one p).symm)
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb1)

private lemma not_dvd_star_of_norm_eq_prime_odd {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    {π : GaussianInt} (hπ : π.norm = p) : ¬(π ∣ star π) := by
  rintro ⟨u, hu⟩
  have hunorm : u.norm = 1 := by
    have h1 : π.norm * u.norm = π.norm := by
      rw [← Zsqrtd.norm_mul, ← hu, Zsqrtd.norm_conj]
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    rw [hπ] at h1
    exact mul_left_cancel₀ hp0 (h1.trans (mul_one _).symm)
  have hsq : π.re ^ 2 + π.im ^ 2 = p := by
    rw [← norm_eq_sq_add_sq_aux]
    exact hπ
  rcases eq_unit_of_norm_eq_one hunorm with rfl | rfl | rfl | rfl
  · have him : π.im = 0 := by
      have h := congrArg Zsqrtd.im hu
      simp only [Zsqrtd.im_star, mul_one] at h
      omega
    rw [him] at hsq
    have hnat : π.re.natAbs ^ 2 = p := by zify; linarith [sq_abs π.re]
    exact hp.not_isSquare ⟨π.re.natAbs, by rw [← sq]; exact hnat.symm⟩
  · have hre : π.re = 0 := by
      have h := congrArg Zsqrtd.re hu
      simp only [Zsqrtd.re_star, mul_neg, mul_one, Zsqrtd.re_neg] at h
      omega
    rw [hre] at hsq
    have hnat : π.im.natAbs ^ 2 = p := by zify; linarith [sq_abs π.im]
    exact hp.not_isSquare ⟨π.im.natAbs, by rw [← sq]; exact hnat.symm⟩
  · have hre : π.re = -π.im := by
      have h := congrArg Zsqrtd.re hu
      simp only [Zsqrtd.re_star, Zsqrtd.re_mul] at h
      linarith
    have h2sq : 2 * π.im ^ 2 = p := by rw [hre] at hsq; linarith
    omega
  · have hre : π.re = π.im := by
      have h := congrArg Zsqrtd.re hu
      simp only [Zsqrtd.re_star, Zsqrtd.re_mul] at h
      linarith
    have h2sq : 2 * π.im ^ 2 = p := by rw [hre] at hsq; linarith
    omega

/-- If `π : GaussianInt` has prime norm `p ≡ 1 (mod 4)`, then `p` does not divide `(π ^ d).re` for
any `d : ℕ`. -/
theorem not_dvd_re_pow_of_norm_eq_prime {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    {π : GaussianInt} (hπ : π.norm = p) (d : ℕ) : ¬((p : ℤ) ∣ (π ^ d).re) := by
  intro hdvd_re
  rcases d with _ | d
  · simp only [pow_zero, Zsqrtd.re_one] at hdvd_re
    have hp1 : p = 1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdvd_re)
    exact hp.ne_one hp1
  · have hnorm : (π ^ (d + 1)).re ^ 2 + (π ^ (d + 1)).im ^ 2 = (p : ℤ) ^ (d + 1) := by
      rw [← norm_eq_sq_add_sq_aux, norm_pow_aux, hπ]
    have hdvd_p : (p : ℤ) ∣ (p : ℤ) ^ (d + 1) := dvd_pow_self _ (Nat.succ_ne_zero d)
    have hdvd_im_sq : (p : ℤ) ∣ (π ^ (d + 1)).im ^ 2 := by
      have : (π ^ (d + 1)).im ^ 2 = (p : ℤ) ^ (d + 1) - (π ^ (d + 1)).re ^ 2 := by linarith
      rw [this]
      exact dvd_sub hdvd_p (dvd_pow hdvd_re (by decide : 2 ≠ 0))
    have hdvd_im : (p : ℤ) ∣ (π ^ (d + 1)).im :=
      (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd_im_sq
    obtain ⟨q₁, hq₁⟩ := hdvd_re
    obtain ⟨q₂, hq₂⟩ := hdvd_im
    have hp_dvd : (p : GaussianInt) ∣ π ^ (d + 1) := by
      refine ⟨⟨q₁, q₂⟩, ?_⟩
      ext <;> simp [hq₁, hq₂]
    have hp_eq : (p : GaussianInt) = π * star π := by
      have h := Zsqrtd.norm_eq_mul_conj π
      rw [hπ] at h
      exact_mod_cast h
    have hstar_dvd_pow : star π ∣ π ^ (d + 1) :=
      dvd_trans ⟨π, by rw [hp_eq, mul_comm]⟩ hp_dvd
    have hstar_prime : Prime (star π) :=
      prime_of_norm_eq_prime hp (by rw [Zsqrtd.norm_conj, hπ])
    have hstar_dvd : star π ∣ π := hstar_prime.dvd_of_dvd_pow hstar_dvd_pow
    obtain ⟨w, hw⟩ := hstar_dvd
    exact not_dvd_star_of_norm_eq_prime_odd hp hp4 hπ
      ⟨star w, by simpa [star_mul, mul_comm] using congrArg star hw⟩

end GaussianInt

namespace Int

section PrimePowerTwoSquaresHelpers

private lemma gaussianInt_primary_pow {z : GaussianInt} (hre : z.re % 4 = 1) (him : 2 ∣ z.im)
    (d : ℕ) : (z ^ d).re % 4 = 1 ∧ 2 ∣ (z ^ d).im := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    obtain ⟨k, hk⟩ := ih.2
    obtain ⟨m, hm⟩ := him
    refine ⟨?_, ?_⟩
    · rw [Zsqrtd.re_mul, hk, hm]
      have hrewrite : (z ^ d).re * z.re + -1 * (2 * k) * (2 * m) =
          (z ^ d).re * z.re + 4 * (-(k * m)) := by ring
      rw [hrewrite, Int.add_mul_emod_self_left, Int.mul_emod, ih.1, hre]
      rfl
    · rw [Zsqrtd.im_mul, hk, hm]
      exact ⟨(z ^ d).re * m + k * z.re, by ring⟩

private lemma gaussianInt_eq_unit_mul_pow_or_star {p : ℕ} (hp : p.Prime)
    {π : GaussianInt} (hπ : π.norm = p) :
    ∀ (d : ℕ) (z : GaussianInt), z.norm = (p : ℤ) ^ d → ¬((p : GaussianInt) ∣ z) →
      ∃ u : GaussianInt, u.norm = 1 ∧ (z = u * π ^ d ∨ z = u * (star π) ^ d) := by
  have hπ_prime : Prime π := GaussianInt.prime_of_norm_eq_prime hp hπ
  have hp_eq : (p : GaussianInt) = π * star π := by
    have h := Zsqrtd.norm_eq_mul_conj π
    rw [hπ] at h
    exact_mod_cast h
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  intro d
  induction d with
  | zero =>
    intro z hz _
    exact ⟨z, by simpa using hz, Or.inl (by simp)⟩
  | succ d ih =>
    intro z hz hndvd
    have hz_mul : z * star z = (π * star π) ^ (d + 1) := by
      have h := Zsqrtd.norm_eq_mul_conj z
      rw [hz] at h
      rw [← h, ← hp_eq]
      push_cast
      rfl
    have hπ_dvd : π ∣ z * star z := by
      rw [hz_mul, mul_pow]
      exact dvd_trans (dvd_pow_self π (Nat.succ_ne_zero d)) (dvd_mul_right _ _)
    rcases hπ_prime.dvd_or_dvd hπ_dvd with ⟨w, hw⟩ | ⟨w, hw⟩
    · have hw_norm : w.norm = (p : ℤ) ^ d := by
        have h1 : (p : ℤ) * w.norm = (p : ℤ) * (p : ℤ) ^ d := by
          calc (p : ℤ) * w.norm = π.norm * w.norm := by rw [hπ]
            _ = (π * w).norm := (Zsqrtd.norm_mul _ _).symm
            _ = z.norm := by rw [← hw]
            _ = (p : ℤ) * (p : ℤ) ^ d := by rw [hz, pow_succ']
        exact mul_left_cancel₀ hp0 h1
      have hw_ndvd : ¬((p : GaussianInt) ∣ w) := fun hpw ↦
        hndvd (dvd_trans hpw ⟨π, by rw [hw, mul_comm]⟩)
      obtain ⟨u, hu, hw_eq | hw_eq⟩ := ih w hw_norm hw_ndvd
      · exact ⟨u, hu, Or.inl (by rw [hw, hw_eq, pow_succ']; ring)⟩
      · rcases d with _ | d'
        · exact ⟨u, hu, Or.inl (by rw [hw, hw_eq]; ring)⟩
        · exfalso
          apply hndvd
          refine ⟨u * (star π) ^ d', ?_⟩
          rw [hw, hw_eq, hp_eq, pow_succ']
          ring
    · have hw_eq_z : z = star π * star w := by
        simpa [star_mul, mul_comm] using congrArg star hw
      set w' := star w
      have hw_norm : w'.norm = (p : ℤ) ^ d := by
        have h1 : (p : ℤ) * w'.norm = (p : ℤ) * (p : ℤ) ^ d := by
          calc (p : ℤ) * w'.norm = (star π).norm * w'.norm := by rw [Zsqrtd.norm_conj π, hπ]
            _ = (star π * w').norm := (Zsqrtd.norm_mul _ _).symm
            _ = z.norm := by rw [← hw_eq_z]
            _ = (p : ℤ) * (p : ℤ) ^ d := by rw [hz, pow_succ']
        exact mul_left_cancel₀ hp0 h1
      have hw_ndvd : ¬((p : GaussianInt) ∣ w') := fun hpw ↦
        hndvd (dvd_trans hpw ⟨star π, by rw [hw_eq_z, mul_comm]⟩)
      obtain ⟨u, hu, hw_eq | hw_eq⟩ := ih w' hw_norm hw_ndvd
      · rcases d with _ | d'
        · exact ⟨u, hu, Or.inr (by rw [hw_eq_z, hw_eq]; ring)⟩
        · exfalso
          apply hndvd
          refine ⟨u * π ^ d', ?_⟩
          rw [hw_eq_z, hw_eq, hp_eq, pow_succ']
          ring
      · exact ⟨u, hu, Or.inr (by rw [hw_eq_z, hw_eq, pow_succ']; ring)⟩

private lemma exists_primary_gaussian_of_prime {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ π : GaussianInt, π.norm = p ∧ π.re % 4 = 1 ∧ 2 ∣ π.im := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hparity : (a % 2 = 1 ∧ b % 2 = 0) ∨ (a % 2 = 0 ∧ b % 2 = 1) := by
    have hmod : (a ^ 2 + b ^ 2) % 4 = 1 := by rw [hab]; exact hp4
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · exfalso
      obtain ⟨a', rfl⟩ : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha
      obtain ⟨b', rfl⟩ : 2 ∣ b := Nat.dvd_of_mod_eq_zero hb
      have h4 : (2 * a') ^ 2 + (2 * b') ^ 2 = 4 * (a' ^ 2 + b' ^ 2) := by ring
      omega
    · exact Or.inr ⟨ha, hb⟩
    · exact Or.inl ⟨ha, hb⟩
    · exfalso
      have h1 : a ^ 2 % 4 = 1 := by
        obtain ⟨a', rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
        have : (2 * a' + 1) ^ 2 = 4 * (a' ^ 2 + a') + 1 := by ring
        omega
      have h2 : b ^ 2 % 4 = 1 := by
        obtain ⟨b', rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
        have : (2 * b' + 1) ^ 2 = 4 * (b' ^ 2 + b') + 1 := by ring
        omega
      omega
  have hex : ∃ x y : ℕ, x ^ 2 + y ^ 2 = p ∧ x % 2 = 1 ∧ y % 2 = 0 := by
    rcases hparity with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨a, b, hab, ha, hb⟩
    · exact ⟨b, a, by rw [add_comm]; exact hab, hb, ha⟩
  obtain ⟨x, y, hxy, hx_odd, hy_even⟩ := hex
  have hy_dvd : 2 ∣ (y : ℤ) := by
    obtain ⟨k, hk⟩ : 2 ∣ y := Nat.dvd_of_mod_eq_zero hy_even
    exact ⟨k, by exact_mod_cast hk⟩
  have hx_int_odd : (x : ℤ) % 2 = 1 := by omega
  by_cases hx4 : (x : ℤ) % 4 = 1
  · refine ⟨⟨x, y⟩, ?_, hx4, hy_dvd⟩
    rw [GaussianInt.norm_eq_sq_add_sq_aux]
    dsimp
    exact_mod_cast hxy
  · refine ⟨⟨-(x : ℤ), y⟩, ?_, by dsimp; omega, hy_dvd⟩
    rw [GaussianInt.norm_eq_sq_add_sq_aux]
    dsimp
    rw [neg_sq]
    exact_mod_cast hxy

end PrimePowerTwoSquaresHelpers

/-- For a prime `p ≡ 1 (mod 4)` and any `d : ℕ`, there exists a unique integer `s` such that
`p ^ d = s ^ 2 + t ^ 2` for some `t : ℤ`, `¬ (p : ℤ) ∣ s`, and `s % 4 = 1`. -/
theorem existsUnique_sq_add_sq_prime_pow {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (d : ℕ) :
    ∃! s : ℤ, (∃ t : ℤ, (p ^ d : ℤ) = s ^ 2 + t ^ 2) ∧ ¬((p : ℤ) ∣ s) ∧ s % 4 = 1 := by
  obtain ⟨π, hπ_norm, hπ_re, hπ_im⟩ := exists_primary_gaussian_of_prime hp hp4
  obtain ⟨hpow_re, hpow_im⟩ := gaussianInt_primary_pow hπ_re hπ_im d
  refine ⟨(π ^ d).re,
    ⟨⟨(π ^ d).im, ?_⟩, GaussianInt.not_dvd_re_pow_of_norm_eq_prime hp hp4 hπ_norm d, hpow_re⟩,
    ?_⟩
  · rw [← GaussianInt.norm_eq_sq_add_sq_aux, GaussianInt.norm_pow_aux, hπ_norm]
  · rintro s ⟨⟨t, hst⟩, hndvd, hs4⟩
    let z : GaussianInt := ⟨s, t⟩
    have hz_norm : z.norm = (p : ℤ) ^ d := by
      rw [GaussianInt.norm_eq_sq_add_sq_aux]
      exact hst.symm
    have hz_ndvd : ¬((p : GaussianInt) ∣ z) := by
      rintro ⟨q, hq⟩
      exact hndvd ⟨q.re, by simpa [z] using congrArg Zsqrtd.re hq⟩
    obtain ⟨u, hu_norm, hz_eq | hz_eq⟩ :=
      gaussianInt_eq_unit_mul_pow_or_star hp hπ_norm d z hz_norm hz_ndvd
    · rcases GaussianInt.eq_unit_of_norm_eq_one hu_norm with rfl | rfl | rfl | rfl
      · simpa [z] using congrArg Zsqrtd.re hz_eq
      · have hre : s = -(π ^ d).re := by simpa [z] using congrArg Zsqrtd.re hz_eq
        omega
      · have hre : s = -(π ^ d).im := by
          simpa [z, Zsqrtd.re_mul] using congrArg Zsqrtd.re hz_eq
        obtain ⟨k, hk⟩ := hpow_im
        omega
      · have hre : s = (π ^ d).im := by
          simpa [z, Zsqrtd.re_mul] using congrArg Zsqrtd.re hz_eq
        obtain ⟨k, hk⟩ := hpow_im
        omega
    · set w : GaussianInt := π ^ d
      have hstar_eq : z = u * star w := by rw [hz_eq, star_pow]
      rcases GaussianInt.eq_unit_of_norm_eq_one hu_norm with rfl | rfl | rfl | rfl
      · simpa [z, Zsqrtd.re_star] using congrArg Zsqrtd.re hstar_eq
      · have hre : s = -w.re := by
          simpa [z, Zsqrtd.re_star] using congrArg Zsqrtd.re hstar_eq
        omega
      · have hre : s = w.im := by
          simpa [z, Zsqrtd.re_mul, Zsqrtd.im_star] using congrArg Zsqrtd.re hstar_eq
        obtain ⟨k, hk⟩ := hpow_im
        omega
      · have hre : s = -w.im := by
          simpa [z, Zsqrtd.re_mul, Zsqrtd.im_star] using congrArg Zsqrtd.re hstar_eq
        obtain ⟨k, hk⟩ := hpow_im
        omega

/-- Uniqueness of both `s` and `t ^ 2` in the canonical sum-of-two-squares representation of
`p ^ d` for a prime `p ≡ 1 (mod 4)`. -/
theorem eq_and_sq_eq_of_sq_add_sq_prime_pow {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) {d : ℕ}
    {s₁ t₁ s₂ t₂ : ℤ}
    (h₁ : (p ^ d : ℤ) = s₁ ^ 2 + t₁ ^ 2) (h₂ : (p ^ d : ℤ) = s₂ ^ 2 + t₂ ^ 2)
    (hndvd₁ : ¬((p : ℤ) ∣ s₁)) (hndvd₂ : ¬((p : ℤ) ∣ s₂))
    (hs₁ : s₁ % 4 = 1) (hs₂ : s₂ % 4 = 1) :
    s₁ = s₂ ∧ t₁ ^ 2 = t₂ ^ 2 := by
  obtain ⟨s₀, _, huniq⟩ := existsUnique_sq_add_sq_prime_pow hp hp4 d
  have hs : s₁ = s₂ := (huniq s₁ ⟨⟨t₁, h₁⟩, hndvd₁, hs₁⟩).trans
    (huniq s₂ ⟨⟨t₂, h₂⟩, hndvd₂, hs₂⟩).symm
  exact ⟨hs, by rw [hs] at h₁; linarith⟩

/-- For a prime `p`, `1 ≤ d`, and a representation `p ^ d = s ^ 2 + t ^ 2` with `¬ (p : ℤ) ∣ s`,
one has the strict inequality `s ^ 2 < p ^ d`. -/
theorem sq_lt_prime_pow_of_sq_add_sq {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : 1 ≤ d)
    {s t : ℤ} (h : (p ^ d : ℤ) = s ^ 2 + t ^ 2) (hndvd : ¬((p : ℤ) ∣ s)) :
    s ^ 2 < (p ^ d : ℤ) := by
  have ht : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    have hdvd_sq : (p : ℤ) ∣ s ^ 2 := by
      rw [← h]
      exact dvd_pow_self _ (by omega)
    exact hndvd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd_sq)
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  linarith

/-- For any `p, d : ℕ` with `2 ∣ d`, the integer `(-1) ^ (d / 2) * p ^ (d / 2)` squares to
`p ^ d`. -/
theorem sq_neg_one_pow_mul_prime_pow_half {p d : ℕ} (hd : 2 ∣ d) :
    ((-1 : ℤ) ^ (d / 2) * (p ^ (d / 2) : ℤ)) ^ 2 = (p ^ d : ℤ) := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left k two_pos, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- For any `p : ℕ` with `p % 4 = 3` and any `d : ℕ`,
`((-1) ^ (d / 2) * p ^ (d / 2)) % 4 = 1`. -/
theorem emod_four_neg_one_pow_mul_prime_pow_half {p : ℕ} (hp4 : p % 4 = 3) (d : ℕ) :
    ((-1 : ℤ) ^ (d / 2) * (p ^ (d / 2) : ℤ)) % 4 = 1 := by
  rw [← mul_pow, neg_one_mul]
  have hbase : (-(p : ℤ)) % 4 = 1 := by omega
  induction (d / 2) with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Int.mul_emod, ih, hbase]
    rfl

/-- Companion uniqueness for inert primes `p ≡ 3 (mod 4)` and even `d`: there is a unique
`s : ℤ` with `s ^ 2 = p ^ d` and `s % 4 = 1`, namely `(-1) ^ (d / 2) * p ^ (d / 2)`. -/
theorem existsUnique_sq_eq_prime_pow_of_mod_four_eq_three {p : ℕ} (hp4 : p % 4 = 3)
    {d : ℕ} (hd : 2 ∣ d) :
    ∃! s : ℤ, s ^ 2 = (p ^ d : ℤ) ∧ s % 4 = 1 := by
  refine ⟨(-1 : ℤ) ^ (d / 2) * (p ^ (d / 2) : ℤ),
    ⟨sq_neg_one_pow_mul_prime_pow_half hd, emod_four_neg_one_pow_mul_prime_pow_half hp4 d⟩, ?_⟩
  rintro s ⟨hsq, hs4⟩
  set s₀ : ℤ := (-1 : ℤ) ^ (d / 2) * (p ^ (d / 2) : ℤ)
  have hs₀_sq : s₀ ^ 2 = (p ^ d : ℤ) := sq_neg_one_pow_mul_prime_pow_half hd
  have hs₀_mod : s₀ % 4 = 1 := emod_four_neg_one_pow_mul_prime_pow_half hp4 d
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans hs₀_sq.symm) with rfl | rfl
  · rfl
  · omega

end Int

/-! ### 4. Concrete Witnesses for Basic Results & Characteristic-2 Sharpness -/

namespace FiniteField

section BasicWitnesses

/-- Non-vacuity witness on `ZMod 3` (`3 ≡ 3 (mod 4)`): `jacobsthalSum a = 0` for all `a`. -/
private theorem jacobsthalSum_zmod_three_witness :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∀ a : ZMod 3, jacobsthalSum a = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact jacobsthalSum_eq_zero_of_card_mod_four_eq_three (by rw [ZMod.card])

/-- Non-vacuity witness for quadratic character sums on `ZMod 5`: non-degenerate discriminant gives
`-1`, whereas degenerate discriminant `b ^ 2 - 4 * c = 0` gives `4`. -/
private theorem quadraticChar_quadratic_zmod_five_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    (∑ x : ZMod 5, quadraticChar (ZMod 5) (x ^ 2 + 0 * x + 2)) = -1 ∧
      (∑ x : ZMod 5, quadraticChar (ZMod 5) (1 * x ^ 2 + 2 * x + 1)) = 4 := by
  have hdisc1 : (0 : ZMod 5) ^ 2 - 4 * 2 ≠ 0 := by decide
  have hdisc2 : (2 : ZMod 5) ^ 2 - 4 * 1 * 1 = 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  refine ⟨sum_quadraticChar_quadratic hchar hdisc1, ?_⟩
  have hdeg := sum_quadraticChar_quadratic_of_disc_eq_zero hchar
    (a := (1 : ZMod 5)) (b := 2) (c := 1) one_ne_zero hdisc2
  rw [ZMod.card, map_one, mul_one] at hdeg
  exact hdeg

/-- Sharpness of `ringChar F ≠ 2`: over `ZMod 2`, `jacobsthalSum 0 = 1 ≠ 0` and `-1` is a fourth
power despite `|ZMod 2| % 8 = 2 ≠ 1`. -/
private theorem jacobsthalSum_char_two_sharpness_witness :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    jacobsthalSum (0 : ZMod 2) = 1 ∧ (∃ u : ZMod 2, u ^ 4 = -1) ∧
      Fintype.card (ZMod 2) % 8 ≠ 1 := by
  have hpow : (1 : ZMod 2) ^ 4 = -1 := by decide
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨?_, ⟨1, hpow⟩, by rw [ZMod.card]; decide⟩
  rw [jacobsthalSum_def]
  decide

end BasicWitnesses

end FiniteField

end PaperLib
