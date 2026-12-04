module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Prime.Defs

import PaperLib.Meta.Megatheorem
import Mathlib.Algebra.QuadraticAlgebra.Int
import PaperLib.NumberTheory.Diophantine.FreyHellegouarch
import PaperLib.NumberTheory.GaloisDeformation.SemistableTorsionIrred
import PaperLib.NumberTheory.ModularForms.RatHilbertBridge
import PaperLib.NumberTheory.ModularityLifting.HilbertEllipticModularity
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber

/-!
# Serre–Kraus Ternary Fermat Equations $x^p + y^p + 3^\alpha z^p = 0$ and Small-Exponent Descents

This module formalizes the Serre–Kraus ternary Fermat theorem for coefficients $3^\alpha$ as a
`@[megatheorem_corollary]` theorem deduced from elliptic modularity (`isModular_at_conductor`),
Mazur's rational torsion theorem (`mazur_torsion`), and Hilbert level lowering
(`hilbert_level_lowering`), together with its consequences for $3 x_1^m + x_2^m = x_3^m$ over
$\mathbb{Z}$ and $\mathbb{Q}$, elementary standard-Lean-axioms descents for $m = 4$ and $m = 3$,
and hypothesis-sharpness counterexamples:

1. **Serre–Kraus theorem (`PaperLib.Int.serre_kraus_fermat_three_pow`)**: for every prime $p \ge 5$,
   $\alpha \in \mathbb{N}$, and $x, y, z \in \mathbb{Z}$ with $x^p + y^p + 3^\alpha z^p = 0$, one
   has $x y z = 0$ (`@[megatheorem_corollary]`).
2. **Corollaries for $3 x_1^m + x_2^m = x_3^m$**
   (`PaperLib.Int.eq_zero_of_three_mul_pow_add_pow_eq_pow_prime`,
   `PaperLib.Int.eq_zero_of_three_mul_pow_add_pow_eq_pow`,
   `PaperLib.Rat.eq_zero_of_three_mul_pow_add_pow_eq_pow`), tagged `@[megatheorem_corollary]`.
3. **Quartic Fermat descent ($m = 4$) under standard Lean axioms**
   (`PaperLib.Int.eq_zero_of_sq_eq_pow_four_add_twelve_mul_pow_four`,
   `PaperLib.Int.eq_zero_of_three_mul_pow_four_add_pow_four_eq_pow_four`,
   `PaperLib.Int.eq_zero_of_three_mul_pow_add_pow_eq_pow_of_four_dvd`): infinite descent on
   $x^2 = c^4 + 12 d^4$ and all multiples $4 \mid m$.
4. **Cubic Eisenstein descent ($m = 3$) under standard Lean axioms**
   (`PaperLib.Int.eq_zero_of_three_mul_pow_three_add_pow_three_eq_pow_three`,
   `PaperLib.Int.eq_zero_of_three_mul_pow_add_pow_eq_pow_of_three_dvd`): infinite descent on
   $a^3 + b^3 = 3 c^3$ in $\mathbb{Z}[\frac{1 + \sqrt{-3}}{2}]$ and all multiples $3 \mid m$.
5. **Hypothesis-sharpness counterexamples under standard Lean axioms**
   (`PaperLib.Int.exists_pow_three_add_pow_three_add_nine_mul_pow_three_eq_zero`,
   `PaperLib.Int.mul_two_mul_sq_add_sq_eq_sq`, `PaperLib.Int.infinite_mul_sq_add_sq_eq_sq`,
   `PaperLib.Int.exists_pow_add_pow_add_two_mul_pow_eq_zero`).

## References

- J.-P. Serre, *Duke Math. J.* 54 (1987), no. 1, 179–230, §4.3, Thm. 5.
  DOI: `10.1215/s0012-7094-87-05413-5`.
- K. A. Ribet, *Invent. Math.* 100 (1990), 431–476. DOI: `10.1007/bf01231195`.
- A. Wiles, *Ann. of Math. (2)* 141 (1995), no. 3, 443–551. DOI: `10.2307/2118559`.
- A. Kraus, *Canad. J. Math.* 49 (1997), no. 6, 1139–1161. DOI: `10.4153/cjm-1997-056-2`.

## Tags

ternary Fermat equation, Serre–Kraus theorem, modularity lifting, infinite descent,
Eisenstein integers
-/

public section

namespace PaperLib.Int

/-! ### 1. Serre–Kraus theorem via Frey–Hellegouarch curve and modularity -/

/-- **Serre–Kraus Ternary Fermat Theorem** (J.-P. Serre, *Duke Math. J.* 54(1), 1987, 179–230,
§4.3, Thm. 5, DOI `10.1215/s0012-7094-87-05413-5`; K. A. Ribet, *Invent. Math.* 100, 1990,
431–476, DOI `10.1007/bf01231195`; A. Wiles, *Ann. of Math.* 141(3), 1995, 443–551,
DOI `10.2307/2118559`; A. Kraus, *Canad. J. Math.* 49(6), 1997, 1139–1161,
DOI `10.4153/cjm-1997-056-2`): for every prime $p \ge 5$, every $\alpha \in \mathbb{N}$, and all
integers $x, y, z \in \mathbb{Z}$ satisfying $x^p + y^p + 3^\alpha z^p = 0$, one has
$x y z = 0$. -/
@[megatheorem_corollary]
theorem serre_kraus_fermat_three_pow {p α : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {x y z : ℤ} (h : x ^ p + y ^ p + (3 : ℤ) ^ α * z ^ p = 0) :
    x * y * z = 0 := by
  classical
  by_contra hxyz
  obtain ⟨A, B, C, hsum, hA, hB, hC, hcopAB, hB32, hA4, hdiv2, hdiv⟩ :=
    PaperLib.NumberTheory.exists_primitive_frey_triple_of_ternary_fermat hp hp5 h hxyz
  let E := PaperLib.NumberTheory.freyCurve A B
  let _ : E.IsElliptic := PaperLib.NumberTheory.freyCurve_isElliptic hsum hA hB hC hB32 hA4
  have hsemi := PaperLib.NumberTheory.freyCurve_semistable hsum hA hB hC hcopAB hB32 hA4
  have h2card :=
    PaperLib.NumberTheory.freyCurve_natCard_twoTorsion_eq_four hsum hA hB hC hB32 hA4
  have hirr :=
    PaperLib.NumberTheory.isModPIrreducible_of_semistable_of_fullTwoTorsion E hsemi h2card hp hp5
  have hmod := PaperLib.HilbertModular.isHilbertModular_rat E
  have hdiscr : ¬ p ∣ (NumberField.discr ℚ).natAbs := by
    simpa using hp.not_dvd_one
  obtain ⟨f, _, _, _⟩ := WeierstrassCurve.hilbert_level_lowering E hmod hp hp5 hdiscr
    (fun v _ ↦ hsemi v) hirr
  rcases PaperLib.NumberTheory.freyCurve_levelLoweringIdeal_eq_two_or_six
      hsum hA hB hC hcopAB hB32 hA4 hp hp5 hdiv2 hdiv with h2 | h6
  · exact PaperLib.HilbertModular.isEmpty_newform_rat_two.false (h2 ▸ f)
  · exact PaperLib.HilbertModular.isEmpty_newform_rat_six.false (h6 ▸ f)

example : ∃ (p α : ℕ) (x y z : ℤ),
    p.Prime ∧ 5 ≤ p ∧ x ^ p + y ^ p + (3 : ℤ) ^ α * z ^ p = 0 :=
  ⟨5, 1, 1, -1, 0, by decide, by decide, by decide⟩

/-! ### 2. Quartic Fermat descent ($m = 4$) under standard Lean axioms -/

private def QuarticTwelveSol (x c d : ℤ) : Prop :=
  0 < x ∧ 0 ≤ c ∧ 0 < d ∧ x ^ 2 = c ^ 4 + 12 * d ^ 4

private lemma not_sq_eq_twelve_mul_pow_four_aux :
    ∀ n : ℕ, 0 < n → ∀ x d : ℤ, d.natAbs = n → x ^ 2 ≠ 12 * d ^ 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn x d hd hsq
    have hd_ne : d ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have h3x2 : (3 : ℤ) ∣ x ^ 2 := ⟨4 * d ^ 4, by linear_combination hsq⟩
    have h3x : (3 : ℤ) ∣ x := Int.Prime.dvd_pow' Nat.prime_three h3x2
    rcases h3x with ⟨x', rfl⟩
    have h3x'd : 3 * x' ^ 2 = 4 * d ^ 4 :=
      mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by linear_combination hsq)
    have h3d4 : (3 : ℤ) ∣ 4 * d ^ 4 := ⟨x' ^ 2, by linarith⟩
    have h3d : (3 : ℤ) ∣ d := by
      rcases Int.Prime.dvd_mul' Nat.prime_three h3d4 with h34 | h3d4'
      · omega
      · exact Int.Prime.dvd_pow' Nat.prime_three h3d4'
    rcases h3d with ⟨d', rfl⟩
    have hx'd' : x' ^ 2 = 108 * d' ^ 4 :=
      mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by linear_combination h3x'd)
    have h3x' : (3 : ℤ) ∣ x' := by
      have h3x'2 : (3 : ℤ) ∣ x' ^ 2 := ⟨36 * d' ^ 4, by linear_combination hx'd'⟩
      exact Int.Prime.dvd_pow' Nat.prime_three h3x'2
    rcases h3x' with ⟨x'', rfl⟩
    have hx''d' : x'' ^ 2 = 12 * d' ^ 4 :=
      mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) (by linear_combination hx'd')
    have hd'lt : d'.natAbs < n := by
      have h3m : (3 * d').natAbs = 3 * d'.natAbs := by
        rw [Int.natAbs_mul]; norm_num
      omega
    have hd'pos : 0 < d'.natAbs := by
      rw [Int.natAbs_pos]
      rintro rfl
      simp at hd_ne
    exact ih d'.natAbs hd'lt hd'pos x'' d' rfl hx''d'

private lemma zmod16_pow_four_cases (t : ZMod 16) : t ^ 4 = 0 ∨ t ^ 4 = 1 := by
  revert t; decide

private lemma zmod16_sq_ne_twelve (t : ZMod 16) : t ^ 2 ≠ 12 := by
  revert t; decide

private lemma zmod16_even_pow_four (k : ZMod 16) : (2 * k) ^ 4 = 0 := by
  revert k; decide

private lemma zmod16_odd_pow_four (k : ZMod 16) : (2 * k + 1) ^ 4 = 1 := by
  revert k; decide

private lemma zmod8_sq_odd (k : ZMod 8) : (2 * k + 1) ^ 2 = 1 := by
  revert k; decide

private lemma zmod8_pow_four_odd (k : ZMod 8) : (2 * k + 1) ^ 4 = 1 := by
  revert k; decide

private lemma zmod8_pow_four_even (k : ZMod 8) : (2 * k) ^ 4 = 0 := by
  revert k; decide

private lemma zmod8_pow_four_cases (t : ZMod 8) : t ^ 4 = 0 ∨ t ^ 4 = 1 := by
  revert t; decide

private lemma zmod3_sq_of_ne_zero {t : ZMod 3} (ht : t ≠ 0) : t ^ 2 = 1 := by
  revert t ht; decide

private lemma zmod3_pow_four_cases (t : ZMod 3) : t ^ 4 = 0 ∨ t ^ 4 = 1 := by
  revert t; decide

private lemma zmod3_cube_eq (t : ZMod 3) : t ^ 3 = t := by
  revert t; decide

private lemma zmod9_cube_of_not_three_dvd {t : ZMod 9}
    (ht : ZMod.castHom (show 3 ∣ 9 by decide) (ZMod 3) t ≠ 0) : t ^ 3 = 1 ∨ t ^ 3 = 8 := by
  revert t ht; decide

private lemma zmod9_three_mul_cube (t : ZMod 9) :
    3 * t ^ 3 = 0 ∨ 3 * t ^ 3 = 3 ∨ 3 * t ^ 3 = 6 := by
  revert t; decide

private lemma isCoprime_of_dvd {a b a' b' : ℤ} (h : IsCoprime a b) (ha : a' ∣ a) (hb : b' ∣ b) :
    IsCoprime a' b' := by
  rcases h with ⟨u, v, huv⟩
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  exact ⟨u * ka, v * kb, by linear_combination huv⟩

private lemma isCoprime_of_sum_sub {u₁ u₂ : ℤ} (h : IsCoprime (u₁ + u₂) (u₂ - u₁)) :
    IsCoprime u₁ u₂ := by
  rcases h with ⟨a, b, hab⟩
  exact ⟨a - b, a + b, by linear_combination hab⟩

private lemma three_dvd_of_dvd_mul {a b : ℤ} (h : (3 : ℤ) ∣ a * b) :
    (3 : ℤ) ∣ a ∨ (3 : ℤ) ∣ b :=
  by simpa using Int.Prime.dvd_mul' Nat.prime_three (by simpa using h)

private lemma three_dvd_of_dvd_pow {a : ℤ} {k : ℕ} (h : (3 : ℤ) ∣ a ^ k) : (3 : ℤ) ∣ a := by
  simpa using Int.Prime.dvd_pow' Nat.prime_three (by simpa using h)

private lemma isCoprime_of_mul_eq_gcd {x₁ x₂ a₀ b₀ : ℤ} (hg : Int.gcd x₁ x₂ ≠ 0)
    (ha : x₁ = (Int.gcd x₁ x₂ : ℤ) * a₀) (hb : x₂ = (Int.gcd x₁ x₂ : ℤ) * b₀) :
    IsCoprime a₀ b₀ := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hgcd
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hgcd
  obtain ⟨a', ha'⟩ := Int.natCast_dvd.mpr hpa
  obtain ⟨b', hb'⟩ := Int.natCast_dvd.mpr hpb
  have hdvd1 : p * Int.gcd x₁ x₂ ∣ x₁.natAbs := by
    rw [← Int.natCast_dvd]
    push_cast
    exact ⟨a', by calc x₁ = (x₁.gcd x₂ : ℤ) * a₀ := ha
      _ = (x₁.gcd x₂ : ℤ) * ((p : ℤ) * a') := by rw [ha']
      _ = (p : ℤ) * (x₁.gcd x₂ : ℤ) * a' := by ring⟩
  have hdvd2 : p * Int.gcd x₁ x₂ ∣ x₂.natAbs := by
    rw [← Int.natCast_dvd]
    push_cast
    exact ⟨b', by calc x₂ = (x₁.gcd x₂ : ℤ) * b₀ := hb
      _ = (x₁.gcd x₂ : ℤ) * ((p : ℤ) * b') := by rw [hb']
      _ = (p : ℤ) * (x₁.gcd x₂ : ℤ) * b' := by ring⟩
  have hdvd_g : p * Int.gcd x₁ x₂ ∣ Int.gcd x₁ x₂ := Nat.dvd_gcd hdvd1 hdvd2
  have hle : p * Int.gcd x₁ x₂ ≤ Int.gcd x₁ x₂ :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hg) hdvd_g
  have hp2 : 2 ≤ p := hp.two_le
  have hgpos : 1 ≤ Int.gcd x₁ x₂ := Nat.pos_of_ne_zero hg
  nlinarith

private lemma eq_pow_four_of_mul_eq_pow_four_pos {a b d : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hcop : IsCoprime a b) (h : a * b = d ^ 4) :
    ∃ r s : ℤ, 0 < r ∧ 0 < s ∧ r * s = d ∧ IsCoprime r s ∧ a = r ^ 4 ∧ b = s ^ 4 := by
  obtain ⟨r₀, hr₀⟩ := exists_associated_pow_of_mul_eq_pow' hcop h
  obtain ⟨s₀, hs₀⟩ := exists_associated_pow_of_mul_eq_pow' hcop.symm (by rw [mul_comm, h])
  have har : a = r₀ ^ 4 := by
    rcases Int.associated_iff.mp hr₀ with h1 | h1
    · exact h1.symm
    · have : 0 ≤ r₀ ^ 4 := by positivity
      linarith
  have hbs : b = s₀ ^ 4 := by
    rcases Int.associated_iff.mp hs₀ with h1 | h1
    · exact h1.symm
    · have : 0 ≤ s₀ ^ 4 := by positivity
      linarith
  set r : ℤ := |r₀|
  set s : ℤ := |s₀|
  have hr4_abs : r ^ 4 = a := by
    change |r₀| ^ 4 = a
    rw [har, show |r₀| ^ 4 = (|r₀| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hs4_abs : s ^ 4 = b := by
    change |s₀| ^ 4 = b
    rw [hbs, show |s₀| ^ 4 = (|s₀| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hrpos : 0 < r := abs_pos.mpr fun hr0 ↦ by
    have : r = 0 := by simp [r, hr0]
    rw [this] at hr4_abs; norm_num at hr4_abs; linarith
  have hspos : 0 < s := abs_pos.mpr fun hs0 ↦ by
    have : s = 0 := by simp [s, hs0]
    rw [this] at hs4_abs; norm_num at hs4_abs; linarith
  have hrsd : r * s = d := by
    have h4 : (r * s) ^ 4 = d ^ 4 := by rw [mul_pow, hr4_abs, hs4_abs, h]
    have h2 : ((r * s) ^ 2 - d ^ 2) * ((r * s) ^ 2 + d ^ 2) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp h2 with h21 | h22
    · have h1 : (r * s - d) * (r * s + d) = 0 := by linear_combination h21
      rcases mul_eq_zero.mp h1 with h11 | h12
      · linarith
      · nlinarith
    · nlinarith [sq_nonneg (r * s), sq_nonneg d]
  have hcop_rs : IsCoprime r s :=
    isCoprime_of_dvd (hr4_abs ▸ hs4_abs ▸ hcop)
      (dvd_pow_self r (by decide)) (dvd_pow_self s (by decide))
  exact ⟨r, s, hrpos, hspos, hrsd, hcop_rs, hr4_abs.symm, hs4_abs.symm⟩

private lemma split_twelve_mul_pow_four_of_isCoprime {u₁ u₂ t : ℤ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (ht : 0 < t)
    (hcop : IsCoprime u₁ u₂) (hprod : u₁ * u₂ = 12 * t ^ 4) :
    (∃ α β : ℤ, 0 < α ∧ 0 < β ∧ u₁ = α ^ 4 ∧ u₂ = 12 * β ^ 4 ∧ α * β = t) ∨
    (∃ α β : ℤ, 0 < α ∧ 0 < β ∧ u₁ = 12 * β ^ 4 ∧ u₂ = α ^ 4 ∧ α * β = t) ∨
    (∃ α β : ℤ, 0 < α ∧ 0 < β ∧ Odd α ∧ u₁ = 3 * α ^ 4 ∧ u₂ = 4 * β ^ 4) ∨
    (∃ α β : ℤ, 0 < α ∧ 0 < β ∧ Odd α ∧ u₁ = 4 * β ^ 4 ∧ u₂ = 3 * α ^ 4) := by
  have h4prod : (4 : ℤ) ∣ u₁ * u₂ := ⟨3 * t ^ 4, by linear_combination hprod⟩
  have h3prod : (3 : ℤ) ∣ u₁ * u₂ := ⟨4 * t ^ 4, by linear_combination hprod⟩
  have h2not_both : ¬ ((2 : ℤ) ∣ u₁ ∧ (2 : ℤ) ∣ u₂) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rcases hcop with ⟨p, q, hpq⟩
    rw [ha, hb] at hpq
    have h2dvd1 : (2 : ℤ) ∣ 1 := ⟨p * a + q * b, by linarith⟩
    omega
  have h4cases : (4 : ℤ) ∣ u₁ ∧ ¬ (2 : ℤ) ∣ u₂ ∨ (4 : ℤ) ∣ u₂ ∧ ¬ (2 : ℤ) ∣ u₁ := by
    by_cases h2u1 : (2 : ℤ) ∣ u₁
    · have hnot2u2 : ¬ (2 : ℤ) ∣ u₂ := fun h2u2 ↦ h2not_both ⟨h2u1, h2u2⟩
      have hcop4u2 : IsCoprime (4 : ℤ) u₂ := by
        have hcop2 : IsCoprime (2 : ℤ) u₂ :=
          Int.isCoprime_two_left.mpr (Int.not_even_iff_odd.mp fun he ↦ hnot2u2 he.two_dvd)
        simpa [show (4 : ℤ) = 2 ^ 2 by norm_num] using hcop2.pow_left (m := 2)
      exact Or.inl ⟨hcop4u2.dvd_of_dvd_mul_right h4prod, hnot2u2⟩
    · have hcop4u1 : IsCoprime (4 : ℤ) u₁ := by
        have hcop2 : IsCoprime (2 : ℤ) u₁ :=
          Int.isCoprime_two_left.mpr (Int.not_even_iff_odd.mp fun he ↦ h2u1 he.two_dvd)
        simpa [show (4 : ℤ) = 2 ^ 2 by norm_num] using hcop2.pow_left (m := 2)
      exact Or.inr ⟨hcop4u1.dvd_of_dvd_mul_left h4prod, h2u1⟩
  have h3cases : (3 : ℤ) ∣ u₁ ∧ ¬ (3 : ℤ) ∣ u₂ ∨ (3 : ℤ) ∣ u₂ ∧ ¬ (3 : ℤ) ∣ u₁ := by
    rcases three_dvd_of_dvd_mul h3prod with h31 | h32
    · refine Or.inl ⟨h31, fun ⟨b, hb⟩ ↦ ?_⟩
      rcases hcop with ⟨p, q, hpq⟩; rcases h31 with ⟨a, ha⟩
      rw [ha, hb] at hpq
      have h31' : (3 : ℤ) ∣ 1 := ⟨p * a + q * b, by linarith⟩
      omega
    · refine Or.inr ⟨h32, fun ⟨a, ha⟩ ↦ ?_⟩
      rcases hcop with ⟨p, q, hpq⟩; rcases h32 with ⟨b, hb⟩
      rw [ha, hb] at hpq
      have h31' : (3 : ℤ) ∣ 1 := ⟨p * a + q * b, by linarith⟩
      omega
  rcases h3cases with ⟨h31, _⟩ | ⟨h32, _⟩ <;> rcases h4cases with ⟨h41, h22⟩ | ⟨h42, h21⟩
  · have h12u1 : (12 : ℤ) ∣ u₁ := by
      rcases h31 with ⟨a, ha⟩; rcases h41 with ⟨b, hb⟩
      exact ⟨a - b, by linarith⟩
    rcases h12u1 with ⟨v₁, rfl⟩
    have hv₁ : 0 < v₁ := by nlinarith
    have hprod' : v₁ * u₂ = t ^ 4 :=
      mul_left_cancel₀ (by norm_num : (12 : ℤ) ≠ 0) (by linear_combination hprod)
    obtain ⟨β, α, hβ, hα, hβα, _, hv₁eq, hu₂eq⟩ :=
      eq_pow_four_of_mul_eq_pow_four_pos hv₁ hu₂ ht
        (isCoprime_of_dvd hcop (dvd_mul_left v₁ 12) dvd_rfl) hprod'
    exact Or.inr (Or.inl ⟨α, β, hα, hβ, by rw [hv₁eq], hu₂eq, by linarith⟩)
  · rcases h31 with ⟨v₁, rfl⟩; rcases h42 with ⟨v₂, rfl⟩
    have hv₁ : 0 < v₁ := by nlinarith
    have hv₂ : 0 < v₂ := by nlinarith
    have hprod' : v₁ * v₂ = t ^ 4 :=
      mul_left_cancel₀ (by norm_num : (12 : ℤ) ≠ 0) (by linear_combination hprod)
    obtain ⟨α, β, hα, hβ, _, _, hv₁eq, hv₂eq⟩ :=
      eq_pow_four_of_mul_eq_pow_four_pos hv₁ hv₂ ht
        (isCoprime_of_dvd hcop (dvd_mul_left v₁ 3) (dvd_mul_left v₂ 4)) hprod'
    have hodd_v1 : Odd v₁ := by
      rcases Int.even_or_odd v₁ with he | ho
      · exact absurd (he.mul_left 3).two_dvd h21
      · exact ho
    have hodd_α : Odd α := (Int.odd_pow.mp (hv₁eq ▸ hodd_v1)).resolve_right (by decide)
    exact Or.inr (Or.inr (Or.inl ⟨α, β, hα, hβ, hodd_α, by rw [hv₁eq], by rw [hv₂eq]⟩))
  · rcases h32 with ⟨v₂, rfl⟩; rcases h41 with ⟨v₁, rfl⟩
    have hv₁ : 0 < v₁ := by nlinarith
    have hv₂ : 0 < v₂ := by nlinarith
    have hprod' : v₁ * v₂ = t ^ 4 :=
      mul_left_cancel₀ (by norm_num : (12 : ℤ) ≠ 0) (by linear_combination hprod)
    obtain ⟨β, α, hβ, hα, _, _, hv₁eq, hv₂eq⟩ :=
      eq_pow_four_of_mul_eq_pow_four_pos hv₁ hv₂ ht
        (isCoprime_of_dvd hcop (dvd_mul_left v₁ 4) (dvd_mul_left v₂ 3)) hprod'
    have hodd_v2 : Odd v₂ := by
      rcases Int.even_or_odd v₂ with he | ho
      · exact absurd (he.mul_left 3).two_dvd h22
      · exact ho
    have hodd_α : Odd α := (Int.odd_pow.mp (hv₂eq ▸ hodd_v2)).resolve_right (by decide)
    exact Or.inr (Or.inr (Or.inr ⟨α, β, hα, hβ, hodd_α, by rw [hv₁eq], by rw [hv₂eq]⟩))
  · have h12u2 : (12 : ℤ) ∣ u₂ := by
      rcases h32 with ⟨a, ha⟩; rcases h42 with ⟨b, hb⟩
      exact ⟨a - b, by linarith⟩
    rcases h12u2 with ⟨v₂, rfl⟩
    have hv₂ : 0 < v₂ := by nlinarith
    have hprod' : u₁ * v₂ = t ^ 4 :=
      mul_left_cancel₀ (by norm_num : (12 : ℤ) ≠ 0) (by linear_combination hprod)
    obtain ⟨α, β, hα, hβ, hαβ, _, hu₁eq, hv₂eq⟩ :=
      eq_pow_four_of_mul_eq_pow_four_pos hu₁ hv₂ ht
        (isCoprime_of_dvd hcop dvd_rfl (dvd_mul_left v₂ 12)) hprod'
    exact Or.inl ⟨α, β, hα, hβ, hu₁eq, by rw [hv₂eq], hαβ⟩

private lemma not_odd_sq_eq_three_mul_pow_four_add_four_mul_pow_four {r α β : ℤ}
    (hr : Odd r) (hα : Odd α) : r ^ 2 ≠ 3 * α ^ 4 + 4 * β ^ 4 := by
  intro heq
  rcases hr with ⟨kr, rfl⟩
  rcases hα with ⟨kα, rfl⟩
  have hmod := congrArg (Int.cast (R := ZMod 8)) heq
  push_cast at hmod
  rw [zmod8_sq_odd (kr : ZMod 8), zmod8_pow_four_odd (kα : ZMod 8)] at hmod
  rcases zmod8_pow_four_cases (β : ZMod 8) with hb | hb <;> rw [hb] at hmod <;> revert hmod <;>
    decide

private lemma quartic_twelve_second_descent {c d s r : ℤ} (hs : 0 < s) (hr : 0 < r)
    (hsrd : s * r = d) (hcop_sr : IsCoprime s r) (hc_odd : Odd c) (h3notc : ¬ (3 : ℤ) ∣ c)
    (hc2_eq : c ^ 2 = r ^ 4 - 3 * s ^ 4)
    (hmin : ∀ x' c' d' : ℤ, QuarticTwelveSol x' c' d' → d.natAbs ≤ d'.natAbs) : False := by
  have hr_odd : Odd r := by
    by_contra hre
    rw [Int.not_odd_iff_even] at hre
    rcases hre with ⟨kr, hkr⟩
    have hs_odd : Odd s := by
      rcases Int.even_or_odd s with ⟨ks, hks⟩ | ho
      · exfalso
        rcases hcop_sr with ⟨u, v, huv⟩
        rw [hks, hkr] at huv
        have h21 : (2 : ℤ) ∣ 1 := ⟨u * ks + v * kr, by linarith⟩
        omega
      · exact ho
    rcases hc_odd with ⟨kc, hkc⟩; rcases hs_odd with ⟨ks, hks⟩
    have hmod := congrArg (Int.cast (R := ZMod 8)) hc2_eq
    rw [hkc, hks, (by linarith : r = 2 * kr)] at hmod
    push_cast at hmod
    rw [zmod8_sq_odd (kc : ZMod 8), zmod8_pow_four_even (kr : ZMod 8),
      zmod8_pow_four_odd (ks : ZMod 8)] at hmod
    revert hmod; decide
  have hs_even : Even s := by
    by_contra hse
    rw [Int.not_even_iff_odd] at hse
    rcases hc_odd with ⟨kc, hkc⟩; rcases hr_odd with ⟨kr, hkr⟩; rcases hse with ⟨ks, hks⟩
    have hmod := congrArg (Int.cast (R := ZMod 8)) hc2_eq
    rw [hkc, hkr, hks] at hmod
    push_cast at hmod
    rw [zmod8_sq_odd (kc : ZMod 8), zmod8_pow_four_odd (kr : ZMod 8),
      zmod8_pow_four_odd (ks : ZMod 8)] at hmod
    revert hmod; decide
  rcases hs_even with ⟨t, ht'⟩
  have ht_eq : s = 2 * t := by linarith
  have ht0 : 0 < t := by linarith
  have h2u : (2 : ℤ) ∣ r ^ 2 - c := by
    rcases hr_odd with ⟨kr, rfl⟩; rcases hc_odd with ⟨kc, rfl⟩
    exact ⟨2 * kr ^ 2 + 2 * kr - kc, by ring⟩
  obtain ⟨u₁, hu₁⟩ := h2u
  set u₂ : ℤ := u₁ + c
  have hu_sum : u₁ + u₂ = r ^ 2 := by linear_combination -hu₁
  have hu_sub : u₂ - u₁ = c := by ring
  have hu_prod : u₁ * u₂ = 12 * t ^ 4 := by
    refine mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) ?_
    have h2u2 : 2 * u₂ = r ^ 2 + c := by linarith
    calc
      4 * (u₁ * u₂) = (2 * u₁) * (2 * u₂) := by ring
      _ = (r ^ 2 - c) * (r ^ 2 + c) := by rw [← hu₁, h2u2]
      _ = r ^ 4 - c ^ 2 := by ring
      _ = 3 * (2 * t) ^ 4 := by rw [hc2_eq, ht_eq]; ring
      _ = 4 * (12 * t ^ 4) := by ring
  have hu₁_pos : 0 < u₁ := by
    by_contra hle
    have : 0 < r ^ 2 := sq_pos_of_ne_zero hr.ne'
    have : 0 < 12 * t ^ 4 := by positivity
    have : 0 < u₂ := by linarith
    nlinarith
  have hu₂_pos : 0 < u₂ := by
    have : 0 < 12 * t ^ 4 := by positivity
    nlinarith
  have hcop_rc : IsCoprime r c := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨p, hp, hpr, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hgcd
    obtain ⟨r', hpr'⟩ := Int.natCast_dvd.mpr hpr
    obtain ⟨c', hpc'⟩ := Int.natCast_dvd.mpr hpc
    have hp3s : (p : ℤ) ∣ 3 * s ^ 4 := by
      refine ⟨p ^ 3 * r' ^ 4 - p * c' ^ 2, ?_⟩
      have h1 : 3 * s ^ 4 = r ^ 4 - c ^ 2 := by linarith
      rw [h1, hpr', hpc']
      ring
    rcases Int.Prime.dvd_mul' hp hp3s with hp3 | hps4
    · have hp_eq : p = 3 := by
        have hle := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp hp3)
        have hp2 := hp.two_le
        interval_cases p <;> simp_all
      subst hp_eq
      exact h3notc ⟨c', hpc'⟩
    · obtain ⟨s', hps'⟩ := Int.Prime.dvd_pow' hp hps4
      rcases hcop_sr with ⟨u, v, huv⟩
      rw [hps', hpr'] at huv
      have hp1 : (p : ℤ) ∣ 1 := ⟨u * s' + v * r', by linarith⟩
      have hp1N : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hp1)
      exact absurd (Nat.le_of_dvd one_pos hp1N) (Nat.not_le.mpr hp.one_lt)
  have hcop_u : IsCoprime u₁ u₂ :=
    isCoprime_of_sum_sub (by rw [hu_sum, hu_sub]; exact hcop_rc.pow_left)
  have descend_contra : ∀ α β : ℤ, 0 < α → 0 < β → α * β = t →
      r ^ 2 = α ^ 4 + 12 * β ^ 4 → False := by
    intro α β hα hβ hαβ hnew
    have hle := hmin r α β ⟨hr, le_of_lt hα, hβ, hnew⟩
    have hβt : β.natAbs ≤ t.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr ht0.ne')
        (Int.natAbs_dvd_natAbs.mpr (hαβ ▸ dvd_mul_left β α))
    have htd : t.natAbs < d.natAbs := by
      have hdm : d = 2 * t * r := by rw [← hsrd, ht_eq]
      have hnat : d.natAbs = 2 * t.natAbs * r.natAbs := by
        rw [hdm, Int.natAbs_mul, Int.natAbs_mul]; norm_num
      have hr1 : 1 ≤ r.natAbs := Int.natAbs_pos.mpr hr.ne'
      have ht1 : 0 < t.natAbs := Int.natAbs_pos.mpr ht0.ne'
      nlinarith
    omega
  rcases split_twelve_mul_pow_four_of_isCoprime hu₁_pos hu₂_pos ht0 hcop_u hu_prod with
    ⟨α, β, hα, hβ, hu₁eq, hu₂eq, hαβ⟩ |
    ⟨α, β, hα, hβ, hu₁eq, hu₂eq, hαβ⟩ |
    ⟨α, β, _, _, hα_odd, hu₁eq, hu₂eq⟩ |
    ⟨α, β, _, _, hα_odd, hu₁eq, hu₂eq⟩
  · exact descend_contra α β hα hβ hαβ (by linarith)
  · exact descend_contra α β hα hβ hαβ (by linarith)
  · exact not_odd_sq_eq_three_mul_pow_four_add_four_mul_pow_four (β := β) hr_odd hα_odd
      (by linarith)
  · exact not_odd_sq_eq_three_mul_pow_four_add_four_mul_pow_four (β := β) hr_odd hα_odd
      (by linarith)

private lemma quartic_twelve_minimal_contradiction {x c d : ℤ} (hsol : QuarticTwelveSol x c d)
    (hmin : ∀ x' c' d' : ℤ, QuarticTwelveSol x' c' d' → d.natAbs ≤ d'.natAbs) : False := by
  rcases hsol with ⟨hx0, hc0, hd0, h⟩
  have hcop_cd : IsCoprime c d := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨p, hp, hpc, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hgcd
    obtain ⟨c', rfl⟩ := Int.natCast_dvd.mpr hpc
    obtain ⟨d', rfl⟩ := Int.natCast_dvd.mpr hpd
    have hp4x2 : ((p : ℤ) ^ 2) ^ 2 ∣ x ^ 2 := ⟨c' ^ 4 + 12 * d' ^ 4, by linear_combination h⟩
    obtain ⟨x', rfl⟩ := (Int.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hp4x2
    have hppos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    have h' : x' ^ 2 = c' ^ 4 + 12 * d' ^ 4 :=
      mul_left_cancel₀ (pow_ne_zero 4 hppos.ne') (by linear_combination h)
    have hx'0 : 0 < x' := by nlinarith
    have hc'0 : 0 ≤ c' := by nlinarith
    have hd'0 : 0 < d' := by nlinarith
    have hle := hmin x' c' d' ⟨hx'0, hc'0, hd'0, h'⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hnat : ((p : ℤ) * d').natAbs = p * d'.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hd'pos : 0 < d'.natAbs := Int.natAbs_pos.mpr hd'0.ne'
    rw [hnat] at hle
    nlinarith
  have hc_pos : 0 < c := by
    rcases eq_or_lt_of_le hc0 with hc_zero | hcp
    · exact absurd (by rw [← hc_zero] at h; linarith)
        (not_sq_eq_twelve_mul_pow_four_aux d.natAbs (Int.natAbs_pos.mpr hd0.ne') x d rfl)
    · exact hcp
  have hc_odd : Odd c := by
    by_contra hce
    rw [Int.not_odd_iff_even] at hce
    rcases hce with ⟨c', hc'⟩
    have hc'' : c = 2 * c' := by linarith
    have hd_odd : Odd d := by
      rcases Int.even_or_odd d with ⟨d', hd'⟩ | ho
      · exfalso
        rcases hcop_cd with ⟨u, v, huv⟩
        rw [hc'', (by linarith : d = 2 * d')] at huv
        have h21 : (2 : ℤ) ∣ 1 := ⟨u * c' + v * d', by linarith⟩
        omega
      · exact ho
    rcases hd_odd with ⟨kd, rfl⟩
    have hmod := congrArg (Int.cast (R := ZMod 16)) h
    rw [hc''] at hmod
    push_cast at hmod
    rw [zmod16_even_pow_four (c' : ZMod 16), zmod16_odd_pow_four (kd : ZMod 16)] at hmod
    exact zmod16_sq_ne_twelve (x : ZMod 16) (by linear_combination hmod)
  have hx_odd : Odd x := by
    rcases hc_odd with ⟨kc, hkc⟩
    have hodd_sq : Odd (x ^ 2) := by
      refine ⟨8 * kc ^ 4 + 16 * kc ^ 3 + 12 * kc ^ 2 + 4 * kc + 6 * d ^ 4, ?_⟩
      rw [hkc] at h; linarith
    exact (Int.odd_pow.mp hodd_sq).resolve_right (by decide)
  have h3notc : ¬ (3 : ℤ) ∣ c := by
    rintro ⟨c', rfl⟩
    have h3x2 : (3 : ℤ) ∣ x ^ 2 := ⟨27 * c' ^ 4 + 4 * d ^ 4, by linear_combination h⟩
    obtain ⟨x', rfl⟩ := Int.Prime.dvd_pow' Nat.prime_three h3x2
    have h9d : 3 * x' ^ 2 = 27 * c' ^ 4 + 4 * d ^ 4 :=
      mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by linear_combination h)
    have h3d4 : (3 : ℤ) ∣ 4 * d ^ 4 := ⟨x' ^ 2 - 9 * c' ^ 4, by linear_combination -h9d⟩
    have h3d : (3 : ℤ) ∣ d := by
      rcases Int.Prime.dvd_mul' Nat.prime_three h3d4 with h34 | h3d4'
      · omega
      · exact Int.Prime.dvd_pow' Nat.prime_three h3d4'
    obtain ⟨d', rfl⟩ := h3d
    rcases hcop_cd with ⟨u, v, huv⟩
    have h31 : (3 : ℤ) ∣ 1 := ⟨u * c' + v * d', by linarith⟩
    omega
  have hcop_xc : IsCoprime x c := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨p, hp, hpx, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hgcd
    obtain ⟨x', hpx'⟩ := Int.natCast_dvd.mpr hpx
    obtain ⟨c', hpc'⟩ := Int.natCast_dvd.mpr hpc
    have hp12d : (p : ℤ) ∣ 12 * d ^ 4 := by
      refine ⟨p * x' ^ 2 - p ^ 3 * c' ^ 4, ?_⟩
      have h1 : 12 * d ^ 4 = x ^ 2 - c ^ 4 := by linarith
      rw [h1, hpx', hpc']
      ring
    rcases Int.Prime.dvd_mul' hp hp12d with hp12 | hpd4
    · have hp12N : p ∣ 12 := Int.natCast_dvd_natCast.mp hp12
      have hp_le : p ≤ 12 := Nat.le_of_dvd (by decide) hp12N
      interval_cases p
      all_goals try exact absurd hp (by decide)
      all_goals try omega
      · rcases hc_odd with ⟨kc, hkc⟩; omega
    · obtain ⟨d', hpd'⟩ := Int.Prime.dvd_pow' hp hpd4
      rcases hcop_cd with ⟨u, v, huv⟩
      rw [hpc', hpd'] at huv
      have hp1 : (p : ℤ) ∣ 1 := ⟨u * c' + v * d', by linarith⟩
      have hp1N : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hp1)
      exact absurd (Nat.le_of_dvd one_pos hp1N) (Nat.not_le.mpr hp.one_lt)
  have h2sub : (2 : ℤ) ∣ x - c ^ 2 := by
    rcases hx_odd with ⟨kx, rfl⟩; rcases hc_odd with ⟨kc, rfl⟩
    exact ⟨kx - 2 * kc ^ 2 - 2 * kc, by ring⟩
  obtain ⟨a₁, ha₁⟩ := h2sub
  set a₂ : ℤ := a₁ + c ^ 2
  have ha_sum : a₁ + a₂ = x := by linear_combination -ha₁
  have ha_sub : a₂ - a₁ = c ^ 2 := by ring
  have ha_prod : a₁ * a₂ = 3 * d ^ 4 := by
    refine mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) ?_
    have h2a2 : 2 * a₂ = x + c ^ 2 := by linarith
    calc
      4 * (a₁ * a₂) = (2 * a₁) * (2 * a₂) := by ring
      _ = (x - c ^ 2) * (x + c ^ 2) := by rw [← ha₁, h2a2]
      _ = x ^ 2 - c ^ 4 := by ring
      _ = 4 * (3 * d ^ 4) := by linarith
  have ha₁_pos : 0 < a₁ := by
    by_contra hle
    have : 0 < 3 * d ^ 4 := by positivity
    have : 0 < a₂ := by linarith
    nlinarith
  have ha₂_pos : 0 < a₂ := by
    have : 0 < 3 * d ^ 4 := by positivity
    nlinarith
  have hcop_a : IsCoprime a₁ a₂ :=
    isCoprime_of_sum_sub (by rw [ha_sum, ha_sub]; exact hcop_xc.pow_right)
  have h3a : (3 : ℤ) ∣ a₁ ∨ (3 : ℤ) ∣ a₂ :=
    three_dvd_of_dvd_mul ⟨d ^ 4, by rw [ha_prod]⟩
  rcases h3a with ⟨b₁, hb₁⟩ | ⟨b₂, hb₂⟩
  · have hb₁_pos : 0 < b₁ := by nlinarith
    have hprod_b : b₁ * a₂ = d ^ 4 :=
      mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by rw [hb₁] at ha_prod; linarith)
    obtain ⟨s, r, hs, hr, hsrd, hcop_sr, hb₁_eq, ha₂_eq⟩ :=
      eq_pow_four_of_mul_eq_pow_four_pos hb₁_pos ha₂_pos hd0
        (isCoprime_of_dvd hcop_a ⟨3, by linarith⟩ dvd_rfl) hprod_b
    exact quartic_twelve_second_descent hs hr hsrd hcop_sr hc_odd h3notc
      (by rw [← ha_sub, hb₁, hb₁_eq, ha₂_eq]) hmin
  · have hb₂_pos : 0 < b₂ := by nlinarith
    have hprod_b : a₁ * b₂ = d ^ 4 :=
      mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by rw [hb₂] at ha_prod; linarith)
    obtain ⟨r, s, _, _, _, _, ha₁_eq, hb₂_eq⟩ :=
      eq_pow_four_of_mul_eq_pow_four_pos ha₁_pos hb₂_pos hd0
        (isCoprime_of_dvd hcop_a dvd_rfl ⟨3, by linarith⟩) hprod_b
    have hc2_eq : c ^ 2 = 3 * s ^ 4 - r ^ 4 := by
      rw [← ha_sub, hb₂, hb₂_eq, ha₁_eq]
    have hmod := congrArg (Int.cast (R := ZMod 3)) hc2_eq
    push_cast at hmod
    have hc3 : (c : ZMod 3) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact h3notc
    rw [zmod3_sq_of_ne_zero hc3] at hmod
    rcases zmod3_pow_four_cases (r : ZMod 3) with hr3 | hr3 <;>
      rcases zmod3_pow_four_cases (s : ZMod 3) with hs3 | hs3 <;>
      rw [hr3, hs3] at hmod <;> revert hmod <;> decide

/-- Elementary infinite descent under standard Lean axioms: any integer solution to
$x^2 = c^4 + 12 d^4$ has $d = 0$. -/
theorem eq_zero_of_sq_eq_pow_four_add_twelve_mul_pow_four {x c d : ℤ}
    (h : x ^ 2 = c ^ 4 + 12 * d ^ 4) : d = 0 := by
  classical
  by_contra hd0
  let S : Set ℕ := {n | ∃ x₀ c₀ d₀ : ℤ, QuarticTwelveSol x₀ c₀ d₀ ∧ d₀.natAbs = n}
  have hS : S.Nonempty := by
    refine ⟨d.natAbs, |x|, |c|, |d|, ?_, Int.natAbs_abs d⟩
    have hx_ne : x ≠ 0 := by
      intro hx
      rw [hx] at h
      have h0 : 0 ≤ c ^ 4 := by positivity
      have hd2 : 0 < d ^ 4 := by
        rw [show d ^ 4 = (d ^ 2) ^ 2 by ring]
        exact sq_pos_of_ne_zero (sq_pos_of_ne_zero hd0).ne'
      linarith
    refine ⟨abs_pos.mpr hx_ne, abs_nonneg c, abs_pos.mpr hd0, ?_⟩
    have hc4 : |c| ^ 4 = c ^ 4 := by rw [show |c| ^ 4 = (|c| ^ 2) ^ 2 by ring, sq_abs]; ring
    have hd4 : |d| ^ 4 = d ^ 4 := by rw [show |d| ^ 4 = (|d| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [sq_abs, hc4, hd4]
    exact h
  obtain ⟨x₀, c₀, d₀, hsol, hd₀⟩ := Nat.find_spec hS
  refine quartic_twelve_minimal_contradiction hsol fun x' c' d' hsol' ↦ ?_
  rw [hd₀]
  exact Nat.find_min' hS ⟨x', c', d', hsol', rfl⟩

private lemma three_mul_pow_four_primitive_contradiction {a b c : ℤ}
    (ha_pos : 0 < a) (hc_pos : 0 < c) (hcop_ab : IsCoprime a b)
    (heq : 3 * a ^ 4 + b ^ 4 = c ^ 4) : False := by
  have h3notb : ¬ (3 : ℤ) ∣ b := by
    rintro ⟨b', hb'⟩
    have h3c4 : (3 : ℤ) ∣ c ^ 4 := ⟨a ^ 4 + 27 * b' ^ 4, by rw [← heq, hb']; ring⟩
    obtain ⟨c', hc'⟩ := Int.Prime.dvd_pow' Nat.prime_three h3c4
    push_cast at hc'
    have h3a4 : (3 : ℤ) ∣ a ^ 4 := by
      refine ⟨9 * c' ^ 4 - 9 * b' ^ 4, mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) ?_⟩
      rw [hb', hc'] at heq
      linarith
    obtain ⟨a', ha'⟩ := three_dvd_of_dvd_pow h3a4
    rcases hcop_ab with ⟨u, v, huv⟩
    rw [ha', hb'] at huv
    have h31 : (3 : ℤ) ∣ 1 := ⟨u * a' + v * b', by linarith⟩
    omega
  have h3notc : ¬ (3 : ℤ) ∣ c := by
    rintro ⟨c', hc'⟩
    have h3b4 : (3 : ℤ) ∣ b ^ 4 := ⟨27 * c' ^ 4 - a ^ 4, by rw [hc'] at heq; linarith⟩
    exact h3notb (Int.Prime.dvd_pow' Nat.prime_three h3b4)
  have hcop_bc : IsCoprime b c := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨p, hp, hpb, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hgcd
    obtain ⟨b', hpb'⟩ := Int.natCast_dvd.mpr hpb
    obtain ⟨c', hpc'⟩ := Int.natCast_dvd.mpr hpc
    have hp3a4 : (p : ℤ) ∣ 3 * a ^ 4 := by
      refine ⟨p ^ 3 * c' ^ 4 - p ^ 3 * b' ^ 4, ?_⟩
      rw [hpb', hpc'] at heq
      linear_combination heq
    rcases Int.Prime.dvd_mul' hp hp3a4 with hp3 | hpa4
    · have hp_eq : p = 3 := by
        have hle := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp hp3)
        have hp2 := hp.two_le
        interval_cases p <;> simp_all
      subst hp_eq
      exact h3notb ⟨b', hpb'⟩
    · obtain ⟨a', hpa'⟩ := Int.Prime.dvd_pow' hp hpa4
      rcases hcop_ab with ⟨u, v, huv⟩
      rw [hpa', hpb'] at huv
      have hp1 : (p : ℤ) ∣ 1 := ⟨u * a' + v * b', by linarith⟩
      have hp1N : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hp1)
      exact absurd (Nat.le_of_dvd one_pos hp1N) (Nat.not_le.mpr hp.one_lt)
  have ha_even : Even a := by
    by_contra ha_odd
    rw [Int.not_even_iff_odd] at ha_odd
    rcases ha_odd with ⟨ka, hka⟩
    have hmod := congrArg (Int.cast (R := ZMod 16)) heq
    rw [hka] at hmod
    push_cast at hmod
    rw [zmod16_odd_pow_four (ka : ZMod 16)] at hmod
    rcases zmod16_pow_four_cases (b : ZMod 16) with hb | hb <;>
      rcases zmod16_pow_four_cases (c : ZMod 16) with hc | hc <;>
      rw [hb, hc] at hmod <;> revert hmod <;> decide
  rcases ha_even with ⟨w₀, hw₀⟩
  have ha_eq : a = 2 * w₀ := by linarith
  have hw₀_pos : 0 < w₀ := by linarith
  have hb_odd : Odd b := by
    rcases Int.even_or_odd b with ⟨kb, hkb⟩ | ho
    · exfalso
      rcases hcop_ab with ⟨u, v, huv⟩
      rw [ha_eq, (by linarith : b = 2 * kb)] at huv
      have h21 : (2 : ℤ) ∣ 1 := ⟨u * w₀ + v * kb, by linarith⟩
      omega
    · exact ho
  have hc_odd : Odd c := by
    rcases hb_odd with ⟨kb, hkb⟩
    have hodd_c4 : Odd (c ^ 4) := by
      refine ⟨24 * w₀ ^ 4 + 8 * kb ^ 4 + 16 * kb ^ 3 + 12 * kb ^ 2 + 4 * kb, ?_⟩
      rw [ha_eq, hkb] at heq
      linarith
    exact (Int.odd_pow.mp hodd_c4).resolve_right (by decide)
  have h2u : (2 : ℤ) ∣ c ^ 2 - b ^ 2 := by
    rcases hc_odd with ⟨kc, hkc⟩; rcases hb_odd with ⟨kb, hkb⟩
    refine ⟨2 * kc ^ 2 + 2 * kc - 2 * kb ^ 2 - 2 * kb, ?_⟩
    rw [hkc, hkb]; ring
  obtain ⟨u₁, hu₁⟩ := h2u
  set u₂ : ℤ := u₁ + b ^ 2
  have hu_sum : u₁ + u₂ = c ^ 2 := by linear_combination -hu₁
  have hu_sub : u₂ - u₁ = b ^ 2 := by ring
  have hu_prod : u₁ * u₂ = 12 * w₀ ^ 4 := by
    refine mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) ?_
    have h2u2 : 2 * u₂ = c ^ 2 + b ^ 2 := by linarith
    calc
      4 * (u₁ * u₂) = (2 * u₁) * (2 * u₂) := by ring
      _ = (c ^ 2 - b ^ 2) * (c ^ 2 + b ^ 2) := by rw [← hu₁, h2u2]
      _ = c ^ 4 - b ^ 4 := by ring
      _ = 3 * (2 * w₀) ^ 4 := by rw [← heq, ha_eq]; ring
      _ = 4 * (12 * w₀ ^ 4) := by ring
  have hu₂_pos : 0 < u₂ := by
    have : 0 < c ^ 2 := sq_pos_of_ne_zero hc_pos.ne'
    have : 0 < 12 * w₀ ^ 4 := by positivity
    by_contra hle
    have : 0 < u₁ := by linarith
    nlinarith
  have hu₁_pos : 0 < u₁ := by
    have : 0 < 12 * w₀ ^ 4 := by positivity
    nlinarith
  have hcop_u : IsCoprime u₁ u₂ :=
    isCoprime_of_sum_sub (by rw [hu_sum, hu_sub]; exact hcop_bc.symm.pow)
  have hu₂_odd : Odd u₂ := by
    rcases hc_odd with ⟨kc, hkc⟩; rcases hb_odd with ⟨kb, hkb⟩
    have h2 : 2 * u₂ = c ^ 2 + b ^ 2 := by linear_combination hu_sum + hu_sub
    rw [hkc, hkb] at h2
    exact ⟨kc ^ 2 + kc + kb ^ 2 + kb, by linarith⟩
  have h3notu₂ : ¬ (3 : ℤ) ∣ u₂ := by
    intro ⟨k, hk⟩
    have h2 : c ^ 2 + b ^ 2 = 6 * k := by linarith
    have hmod := congrArg (Int.cast (R := ZMod 3)) h2
    push_cast at hmod
    have h6 : (6 : ZMod 3) = 0 := by decide
    rw [h6, zero_mul] at hmod
    have hc3 : (c : ZMod 3) ≠ 0 := by rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h3notc
    have hb3 : (b : ZMod 3) ≠ 0 := by rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h3notb
    rw [zmod3_sq_of_ne_zero hc3, zmod3_sq_of_ne_zero hb3] at hmod
    revert hmod; decide
  have h3u₁ : (3 : ℤ) ∣ u₁ :=
    (three_dvd_of_dvd_mul ⟨4 * w₀ ^ 4, by rw [hu_prod]; ring⟩).resolve_right h3notu₂
  have h4u₁ : (4 : ℤ) ∣ u₁ := by
    have hcop4 : IsCoprime (4 : ℤ) u₂ := by
      simpa [show (4 : ℤ) = 2 ^ 2 by norm_num] using
        (Int.isCoprime_two_left.mpr hu₂_odd).pow_left (m := 2)
    have h4prod : (4 : ℤ) ∣ u₁ * u₂ := ⟨3 * w₀ ^ 4, by rw [hu_prod]; ring⟩
    exact hcop4.dvd_of_dvd_mul_right h4prod
  have h12u₁ : (12 : ℤ) ∣ u₁ := by
    rcases h3u₁ with ⟨r, hr⟩; rcases h4u₁ with ⟨s, hs⟩
    exact ⟨r - s, by linarith⟩
  obtain ⟨d₀, hd₀⟩ := h12u₁
  have hd₀_pos : 0 < d₀ := by nlinarith
  have hprod_d : d₀ * u₂ = w₀ ^ 4 :=
    mul_left_cancel₀ (by norm_num : (12 : ℤ) ≠ 0) (by rw [hd₀] at hu_prod; linarith)
  obtain ⟨d, c₁, hd_pos, _, _, _, hd₀_eq, hu₂_eq⟩ :=
    eq_pow_four_of_mul_eq_pow_four_pos hd₀_pos hu₂_pos hw₀_pos
      (isCoprime_of_dvd hcop_u ⟨12, by linarith⟩ dvd_rfl) hprod_d
  have h12 : c ^ 2 = c₁ ^ 4 + 12 * d ^ 4 := by
    rw [← hu_sum, hd₀, hd₀_eq, hu₂_eq]; ring
  exact hd_pos.ne' (eq_zero_of_sq_eq_pow_four_add_twelve_mul_pow_four h12)

/-- Elementary infinite descent under standard Lean axioms ($m = 4$): every integer solution to
$3 x_1^4 + x_2^4 = x_3^4$ has $x_1 = 0$. -/
theorem eq_zero_of_three_mul_pow_four_add_pow_four_eq_pow_four {x₁ x₂ x₃ : ℤ}
    (h : 3 * x₁ ^ 4 + x₂ ^ 4 = x₃ ^ 4) : x₁ = 0 := by
  by_contra hx1
  set g : ℤ := (Int.gcd x₁ x₂ : ℤ)
  have hg_pos : 0 < g := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left x₂ hx1)
  obtain ⟨a₀, ha₀⟩ : g ∣ x₁ := Int.gcd_dvd_left x₁ x₂
  obtain ⟨b₀, hb₀⟩ : g ∣ x₂ := Int.gcd_dvd_right x₁ x₂
  have hgx34 : g ^ 4 ∣ x₃ ^ 4 := ⟨3 * a₀ ^ 4 + b₀ ^ 4, by rw [← h, ha₀, hb₀]; ring⟩
  obtain ⟨c₀, hc₀⟩ := (Int.pow_dvd_pow_iff (by norm_num : 4 ≠ 0)).mp hgx34
  have heq₀ : 3 * a₀ ^ 4 + b₀ ^ 4 = c₀ ^ 4 := by
    refine mul_left_cancel₀ (pow_ne_zero 4 hg_pos.ne') ?_
    calc
      g ^ 4 * (3 * a₀ ^ 4 + b₀ ^ 4) = 3 * (g * a₀) ^ 4 + (g * b₀) ^ 4 := by ring
      _ = 3 * x₁ ^ 4 + x₂ ^ 4 := by rw [← ha₀, ← hb₀]
      _ = x₃ ^ 4 := h
      _ = g ^ 4 * c₀ ^ 4 := by rw [hc₀]; ring
  have hcop₀ : IsCoprime a₀ b₀ :=
    isCoprime_of_mul_eq_gcd (Int.gcd_pos_of_ne_zero_left x₂ hx1).ne' ha₀ hb₀
  have ha_ne : a₀ ≠ 0 := by rintro rfl; simp [hx1] at ha₀
  have heq_abs : 3 * |a₀| ^ 4 + |b₀| ^ 4 = |c₀| ^ 4 := by
    have ha4 : |a₀| ^ 4 = a₀ ^ 4 := by rw [show |a₀| ^ 4 = (|a₀| ^ 2) ^ 2 by ring, sq_abs]; ring
    have hb4 : |b₀| ^ 4 = b₀ ^ 4 := by rw [show |b₀| ^ 4 = (|b₀| ^ 2) ^ 2 by ring, sq_abs]; ring
    have hc4 : |c₀| ^ 4 = c₀ ^ 4 := by rw [show |c₀| ^ 4 = (|c₀| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [ha4, hb4, hc4]
    exact heq₀
  set a : ℤ := |a₀|
  set b : ℤ := |b₀|
  set c : ℤ := |c₀|
  have ha_pos : 0 < a := abs_pos.mpr ha_ne
  have heq : 3 * a ^ 4 + b ^ 4 = c ^ 4 := heq_abs
  have hc_pos : 0 < c := by
    have h0 : 0 < 3 * a ^ 4 := by positivity
    have hb4 : 0 ≤ b ^ 4 := by positivity
    exact abs_pos.mpr fun hc0 ↦ by
      have : c = 0 := by simp [c, hc0]
      rw [this] at heq
      linarith
  exact three_mul_pow_four_primitive_contradiction ha_pos hc_pos hcop₀.abs_left.abs_right heq

/-- Elementary reduction under standard Lean axioms: for every $m \in \mathbb{N}$ with
$4 \mid m$, every integer solution to $3 x_1^m + x_2^m = x_3^m$ has $x_1 = 0$. -/
theorem eq_zero_of_three_mul_pow_add_pow_eq_pow_of_four_dvd {m : ℕ} (hm : 4 ∣ m)
    {x₁ x₂ x₃ : ℤ} (h : 3 * x₁ ^ m + x₂ ^ m = x₃ ^ m) : x₁ = 0 := by
  obtain ⟨k, rfl⟩ := hm
  rcases eq_or_ne k 0 with rfl | hk
  · norm_num at h
  · have h4 : 3 * (x₁ ^ k) ^ 4 + (x₂ ^ k) ^ 4 = (x₃ ^ k) ^ 4 := by
      simpa [pow_mul'] using h
    exact (pow_eq_zero_iff hk).mp (eq_zero_of_three_mul_pow_four_add_pow_four_eq_pow_four h4)

/-! ### 3. Cubic Eisenstein descent ($m = 3$) under standard Lean axioms -/

private abbrev R3 := QuadraticAlgebra ℤ (-1) 1

private lemma fact_not_isSquare_discr_r3 :
    Fact (¬ IsSquare (QuadraticAlgebra.discr (-1 : ℤ) 1)) :=
  ⟨fun ⟨r, hr⟩ ↦ by rw [QuadraticAlgebra.discr_def] at hr; nlinarith [mul_self_nonneg r]⟩

private lemma r3_isPrincipalIdealRing : IsPrincipalIdealRing R3 := by
  have hsf : Squarefree (-3 : ℤ) :=
    Int.squarefree_natAbs.mp (show Squarefree 3 from Nat.prime_three.squarefree)
  have : Fact (¬ IsSquare (-3 : ℤ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩
  have hcl := QuadraticAlgebra.classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine
    (d := -3) (by decide) (by decide)
  exact (QuadraticAlgebra.classNumber_eq_one_iff_isPrincipalIdealRing_of_mod_four_eq_one
    (d := -3) hsf (by decide)).mp hcl

private lemma r3_norm_eq (z : R3) :
    z.norm = z.re ^ 2 + z.re * z.im + z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

private lemma r3_unit_eq (u : R3ˣ) :
    (u : R3) = ⟨1, 0⟩ ∨ (u : R3) = ⟨-1, 0⟩ ∨ (u : R3) = ⟨0, 1⟩ ∨
    (u : R3) = ⟨0, -1⟩ ∨ (u : R3) = ⟨-1, 1⟩ ∨ (u : R3) = ⟨1, -1⟩ := by
  have hunit := Int.isUnit_iff.mp (u.isUnit.map QuadraticAlgebra.norm)
  have hnn : 0 ≤ (u : R3).norm := by
    rw [r3_norm_eq]
    nlinarith [sq_nonneg (2 * (u : R3).re + (u : R3).im), sq_nonneg (u : R3).im]
  have hn1 : (u : R3).norm = 1 := by omega
  rw [r3_norm_eq] at hn1
  set ex : ℤ := (u : R3).re
  set ey : ℤ := (u : R3).im
  have hu_mk : (u : R3) = ⟨ex, ey⟩ := rfl
  have hey2 : ey ^ 2 ≤ 1 := by
    have : (2 * ex + ey) ^ 2 + 3 * ey ^ 2 = 4 := by linarith
    nlinarith [sq_nonneg (2 * ex + ey)]
  have hey_range : -1 ≤ ey ∧ ey ≤ 1 := abs_le.mp (by nlinarith [sq_abs ey])
  rcases hey_range with ⟨hey_lo, hey_hi⟩
  interval_cases ey
  · have hex : ex * (ex - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hex with hex0 | h1
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hu_mk, hex0]))))
    · have hex1 : ex = 1 := by linarith
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hu_mk, hex1])))))
  · have hex : ex ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hex with hex1 | hex1
    · exact Or.inl (by rw [hu_mk, hex1])
    · exact Or.inr (Or.inl (by rw [hu_mk, hex1]))
  · have hex : ex * (ex + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hex with hex0 | h1
    · exact Or.inr (Or.inr (Or.inl (by rw [hu_mk, hex0])))
    · have hex1 : ex = -1 := by linarith
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hu_mk, hex1])))))

private lemma r3_exists_unit_mul_cube {z : R3} {s : ℤ}
    (hcop : IsCoprime z (star z)) (hprod : z * star z = (s : R3) ^ 3) :
    ∃ (u : R3) (w : R3), (u = ⟨1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨-1, 1⟩) ∧ z = u * w ^ 3 := by
  have : Fact (¬ IsSquare (QuadraticAlgebra.discr (-1 : ℤ) 1)) := fact_not_isSquare_discr_r3
  have : IsPrincipalIdealRing R3 := r3_isPrincipalIdealRing
  obtain ⟨w₀, ε, hε⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have hz_eq : z = (ε : R3) * w₀ ^ 3 := by rw [mul_comm, hε]
  rcases r3_unit_eq ε with h1 | h1 | h1 | h1 | h1 | h1
  · exact ⟨⟨1, 0⟩, w₀, Or.inl rfl, by rw [hz_eq, h1]⟩
  · refine ⟨⟨1, 0⟩, -w₀, Or.inl rfl, ?_⟩
    rw [hz_eq, h1]
    have hneg : (⟨-1, 0⟩ : R3) = -(⟨1, 0⟩ : R3) := rfl
    rw [hneg]; ring
  · exact ⟨⟨0, 1⟩, w₀, Or.inr (Or.inl rfl), by rw [hz_eq, h1]⟩
  · refine ⟨⟨0, 1⟩, -w₀, Or.inr (Or.inl rfl), ?_⟩
    rw [hz_eq, h1]
    have hneg : (⟨0, -1⟩ : R3) = -(⟨0, 1⟩ : R3) := rfl
    rw [hneg]; ring
  · exact ⟨⟨-1, 1⟩, w₀, Or.inr (Or.inr rfl), by rw [hz_eq, h1]⟩
  · refine ⟨⟨-1, 1⟩, -w₀, Or.inr (Or.inr rfl), ?_⟩
    rw [hz_eq, h1]
    have hneg : (⟨1, -1⟩ : R3) = -(⟨-1, 1⟩ : R3) := rfl
    rw [hneg]; ring

private lemma r3_cube_coords (p q : ℤ) :
    (⟨p, q⟩ : R3) ^ 3 = ⟨p ^ 3 - 3 * p * q ^ 2 - q ^ 3, 3 * p * q * (p + q)⟩ := by
  ext <;> simp [pow_succ] <;> ring

private lemma int_cube_inj {x y : ℤ} (h : x ^ 3 = y ^ 3) : x = y := by
  have h1 : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with hxy | hq
  · linarith
  · have : (2 * x + y) ^ 2 + 3 * y ^ 2 = 0 := by linarith
    have hy0 : y = 0 := by nlinarith [sq_nonneg (2 * x + y)]
    have hx0 : x = 0 := by nlinarith [sq_nonneg (2 * x + y)]
    linarith

private lemma cubic_three_descent_step {x y z₀ u₀ : ℤ}
    (hsum : x + y + z₀ = 0) (hprod : x * y * z₀ = 3 * (-u₀) ^ 3)
    (hxy : IsCoprime x y) (hxz : IsCoprime x z₀) (hyz : IsCoprime y z₀)
    (h3z : (3 : ℤ) ∣ z₀) (hu : u₀ ≠ 0) :
    ∃ a₁ b₁ c₁ : ℤ, a₁ ^ 3 + b₁ ^ 3 = 3 * c₁ ^ 3 ∧ c₁ ≠ 0 ∧ c₁.natAbs ≤ u₀.natAbs := by
  rcases h3z with ⟨w₀, rfl⟩
  have hprod' : (x * y) * w₀ = (-u₀) ^ 3 :=
    mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by linear_combination hprod)
  have hxw : IsCoprime x w₀ := isCoprime_of_dvd hxz dvd_rfl (dvd_mul_left w₀ 3)
  have hyw : IsCoprime y w₀ := isCoprime_of_dvd hyz dvd_rfl (dvd_mul_left w₀ 3)
  have hxyw : IsCoprime (x * y) w₀ := hxw.mul_left hyw
  obtain ⟨c₁, hc₁⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hxyw (by decide) hprod'
  obtain ⟨d, hd⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hxyw (by decide) hprod'
  obtain ⟨a₁, ha₁⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hxy (by decide : Odd 3) hd
  obtain ⟨b₁, hb₁⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hxy (by decide : Odd 3) hd
  refine ⟨a₁, b₁, -c₁, ?_, ?_, ?_⟩
  · rw [← ha₁, ← hb₁]
    linear_combination hsum - 3 * hc₁
  · intro hc0
    have hc1 : c₁ = 0 := neg_eq_zero.mp hc0
    have hw0 : w₀ = 0 := by rw [hc₁, hc1]; norm_num
    rw [hw0, mul_zero] at hprod'
    have hu3 : (-u₀) ^ 3 = 0 := hprod'.symm
    exact hu (neg_eq_zero.mp ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hu3))
  · have hc_dvd_cube : (-c₁) ^ 3 ∣ u₀ ^ 3 := by
      refine ⟨x * y, ?_⟩
      have h1 : x * y * c₁ ^ 3 = (-u₀) ^ 3 := by rw [← hc₁]; exact hprod'
      linear_combination h1
    have hc_dvd : -c₁ ∣ u₀ := (Int.pow_dvd_pow_iff (by norm_num : 3 ≠ 0)).mp hc_dvd_cube
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hu) (Int.natAbs_dvd_natAbs.mpr hc_dvd)

private lemma cubic_three_primitive_of_minimal {a b c : ℤ} (hc0 : 0 < c)
    (h : a ^ 3 + b ^ 3 = 3 * c ^ 3)
    (hmin : ∀ a' b' c' : ℤ, a' ^ 3 + b' ^ 3 = 3 * c' ^ 3 → 0 < c' → c.natAbs ≤ c'.natAbs) :
    IsCoprime a b ∧ ¬ (3 : ℤ) ∣ a ∧ ¬ (3 : ℤ) ∣ b := by
  have hcop_ab : IsCoprime a b := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hgcd
    obtain ⟨a', ha'⟩ := Int.natCast_dvd.mpr hpa
    obtain ⟨b', hb'⟩ := Int.natCast_dvd.mpr hpb
    have hp3c : (p : ℤ) ^ 3 ∣ 3 * c ^ 3 := ⟨a' ^ 3 + b' ^ 3, by rw [← h, ha', hb']; ring⟩
    have hpc : (p : ℤ) ∣ c := by
      by_cases hp3 : p = 3
      · subst hp3
        have h9c : (3 : ℤ) ∣ c ^ 3 := by
          refine ⟨3 * (a' ^ 3 + b' ^ 3), mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) ?_⟩
          rw [ha', hb'] at h
          push_cast at h
          linarith
        exact Int.Prime.dvd_pow' Nat.prime_three h9c
      · have hcop_p3 : IsCoprime ((p : ℤ) ^ 3) 3 := by
          rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_pow, Int.natAbs_natCast]
          have hcp3 : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr fun hd3 ↦ by
            have hle := Nat.le_of_dvd (by decide) hd3
            have hp2 := hp.two_le
            interval_cases p <;> simp_all
          exact hcp3.pow_left 3
        have hcp : (p : ℤ) ^ 3 ∣ c ^ 3 := hcop_p3.dvd_of_dvd_mul_left hp3c
        exact Int.Prime.dvd_pow' hp (dvd_trans (dvd_pow_self _ (by decide)) hcp)
    obtain ⟨c', hc'⟩ := hpc
    have hppos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    have h' : a' ^ 3 + b' ^ 3 = 3 * c' ^ 3 := by
      refine mul_left_cancel₀ (pow_ne_zero 3 hppos.ne') ?_
      rw [ha', hb', hc'] at h
      linear_combination h
    have hc'0 : 0 < c' := by
      have : 0 < (p : ℤ) * c' := by rw [← hc']; exact hc0
      nlinarith
    have hle := hmin a' b' c' h' hc'0
    have hnat : ((p : ℤ) * c').natAbs = p * c'.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hp2 : 2 ≤ p := hp.two_le
    have hc'pos : 0 < c'.natAbs := Int.natAbs_pos.mpr hc'0.ne'
    rw [hc', hnat] at hle
    nlinarith
  have h3nota : ¬ (3 : ℤ) ∣ a := by
    rintro ⟨a', ha'⟩
    have h3b3 : (3 : ℤ) ∣ b ^ 3 := ⟨c ^ 3 - 9 * a' ^ 3, by rw [ha'] at h; linarith⟩
    obtain ⟨b', hb'⟩ := Int.Prime.dvd_pow' Nat.prime_three h3b3
    push_cast at hb'
    rcases hcop_ab with ⟨u, v, huv⟩
    rw [ha', hb'] at huv
    have h31 : (3 : ℤ) ∣ 1 := ⟨u * a' + v * b', by linarith⟩
    omega
  have h3notb : ¬ (3 : ℤ) ∣ b := by
    rintro ⟨b', hb'⟩
    have h3a3 : (3 : ℤ) ∣ a ^ 3 := ⟨c ^ 3 - 9 * b' ^ 3, by rw [hb'] at h; linarith⟩
    obtain ⟨a', ha'⟩ := Int.Prime.dvd_pow' Nat.prime_three h3a3
    push_cast at ha'
    rcases hcop_ab with ⟨u, v, huv⟩
    rw [ha', hb'] at huv
    have h31 : (3 : ℤ) ∣ 1 := ⟨u * a' + v * b', by linarith⟩
    omega
  exact ⟨hcop_ab, h3nota, h3notb⟩

private lemma cubic_three_factor_sum_prod {a b c : ℤ} (hc0 : c ≠ 0)
    (h : a ^ 3 + b ^ 3 = 3 * c ^ 3) (hcop_ab : IsCoprime a b)
    (h3nota : ¬ (3 : ℤ) ∣ a) (h3notb : ¬ (3 : ℤ) ∣ b) :
    ∃ u₀ s : ℤ, u₀ ≠ 0 ∧ a + b = 27 * u₀ ^ 3 ∧ 3 * u₀ * s = c ∧
      3 * s ^ 3 = a ^ 2 - a * b + b ^ 2 ∧ ¬ (3 : ℤ) ∣ s ∧ IsCoprime (a + b) (s ^ 3) := by
  have h9sum : (9 : ℤ) ∣ a ^ 3 + b ^ 3 := by
    have hmod := congrArg (Int.cast (R := ZMod 9)) h
    push_cast at hmod
    have ha3 : ZMod.castHom (show 3 ∣ 9 by decide) (ZMod 3) (a : ZMod 9) ≠ 0 := by
      rw [map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h3nota
    have hb3 : ZMod.castHom (show 3 ∣ 9 by decide) (ZMod 3) (b : ZMod 9) ≠ 0 := by
      rw [map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h3notb
    have hzero : (a : ZMod 9) ^ 3 + (b : ZMod 9) ^ 3 = 0 := by
      rcases zmod9_cube_of_not_three_dvd ha3 with ha9 | ha9 <;>
        rcases zmod9_cube_of_not_three_dvd hb3 with hb9 | hb9 <;>
        rcases zmod9_three_mul_cube (c : ZMod 9) with hc9 | hc9 | hc9
      all_goals
        rw [ha9, hb9, hc9] at hmod
      all_goals first
        | (rw [ha9, hb9]; decide)
        | (exfalso; revert hmod; decide)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast; exact hzero)
  have h3c : (3 : ℤ) ∣ c := by
    obtain ⟨q, hq⟩ := h9sum
    exact three_dvd_of_dvd_pow (⟨q, by linarith⟩ : (3 : ℤ) ∣ c ^ 3)
  have h3ab : (3 : ℤ) ∣ a + b := by
    have hmod := congrArg (Int.cast (R := ZMod 3)) h
    push_cast at hmod
    have h3z : (3 : ZMod 3) = 0 := by decide
    rw [zmod3_cube_eq (a : ZMod 3), zmod3_cube_eq (b : ZMod 3), h3z, zero_mul] at hmod
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; exact hmod)
  obtain ⟨k, hk⟩ := h3ab
  set Q : ℤ := 3 * k ^ 2 - a * b
  have hQ_prod : (a + b) * Q = c ^ 3 := by
    refine mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) ?_
    have ha_eq : a = 3 * k - b := by linarith
    have h1 : (a + b) * (3 * Q) = a ^ 3 + b ^ 3 := by
      simp only [Q]
      rw [ha_eq]
      ring
    linarith
  have h3notQ : ¬ (3 : ℤ) ∣ Q := by
    rintro ⟨q, hq⟩
    have h3mul : (3 : ℤ) ∣ a * b := ⟨k ^ 2 - q, by linarith⟩
    rcases Int.Prime.dvd_mul' Nat.prime_three h3mul with ha3 | hb3
    · exact h3nota ha3
    · exact h3notb hb3
  have hcop_ab_prod : IsCoprime (a + b) (a * b) := by
    have ha' : IsCoprime (a + b) b := by
      rcases hcop_ab with ⟨u, v, huv⟩
      exact ⟨u, v - u, by linear_combination huv⟩
    have hb' : IsCoprime (a + b) a := by
      rcases hcop_ab with ⟨u, v, huv⟩
      exact ⟨v, u - v, by linear_combination huv⟩
    exact hb'.mul_right ha'
  have hcop_sumQ : IsCoprime (a + b) Q := by
    have hQeq : Q = k * (a + b) - a * b := by rw [hk]; ring
    rw [hQeq]
    rcases hcop_ab_prod with ⟨u, v, huv⟩
    exact ⟨u + k * v, -v, by linear_combination huv⟩
  obtain ⟨w, hw⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop_sumQ (by decide) hQ_prod
  obtain ⟨s, hs⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop_sumQ (by decide) hQ_prod
  have hws_eq : w * s = c := int_cube_inj (by rw [mul_pow, ← hw, ← hs, hQ_prod])
  have h3w : (3 : ℤ) ∣ w := by
    have h3ws : (3 : ℤ) ∣ w * s := hws_eq ▸ h3c
    rcases Int.Prime.dvd_mul' Nat.prime_three h3ws with hw3 | hs3
    · exact hw3
    · exfalso; exact h3notQ (hs ▸ dvd_trans hs3 (dvd_pow_self s (by decide)))
  obtain ⟨u₀, hu₀⟩ := h3w
  rw [hu₀] at hw hws_eq
  have hu₀_ne : u₀ ≠ 0 := by rintro rfl; simp at hws_eq; exact hc0 hws_eq.symm
  have h3s3 : 3 * s ^ 3 = a ^ 2 - a * b + b ^ 2 := by
    have ha_eq : a = 3 * k - b := by linarith
    rw [← hs]
    simp only [Q]
    rw [ha_eq]
    ring
  have h3nots : ¬ (3 : ℤ) ∣ s := fun h3s ↦
    h3notQ (hs ▸ dvd_trans h3s (dvd_pow_self s (by decide)))
  exact ⟨u₀, s, hu₀_ne, by rw [hw]; ring, hws_eq, h3s3, h3nots, hs ▸ hcop_sumQ⟩

private lemma cubic_three_eisenstein_step {a b u₀ s : ℤ} (hcop_ab : IsCoprime a b)
    (hab : a + b = 27 * u₀ ^ 3) (hQ : 3 * s ^ 3 = a ^ 2 - a * b + b ^ 2)
    (h3nots : ¬ (3 : ℤ) ∣ s) (hcop_sum_s3 : IsCoprime (a + b) (s ^ 3)) :
    ∃ p q : ℤ, IsCoprime p q ∧ p * q * (p + q) = 3 * u₀ ^ 3 := by
  set m : ℤ := 9 * u₀ ^ 3
  have hab3m : a + b = 3 * m := by rw [hab]; ring
  set z : R3 := ⟨b - 2 * m, m⟩
  have hz_norm : z.norm = s ^ 3 := by
    rw [r3_norm_eq]
    have ha_eq : a = 3 * m - b := by linarith
    have h3 : 3 * ((b - 2 * m) ^ 2 + (b - 2 * m) * m + m ^ 2) = 3 * s ^ 3 := by
      rw [hQ, ha_eq]; ring
    exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by simpa [z] using h3)
  have hz_prod : z * star z = (s : R3) ^ 3 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hz_norm]
    simp [R3]
  have hz_add : z + star z = ((b - a : ℤ) : R3) := by
    ext <;> simp [z]
    linarith
  have hcop_ba_s3 : IsCoprime (b - a) (s ^ 3) := by
    have h3s3 : 3 * s ^ 3 = (b - a) ^ 2 + a * b := by rw [hQ]; ring
    have hcop_ba_ab : IsCoprime (b - a) (a * b) := by
      rcases hcop_ab with ⟨u, v, huv⟩
      have h1 : IsCoprime (b - a) a := ⟨v, u + v, by linear_combination huv⟩
      have h2 : IsCoprime (b - a) b := ⟨-u, u + v, by linear_combination huv⟩
      exact h1.mul_right h2
    have hcop_ba_3s3 : IsCoprime (b - a) (3 * s ^ 3) := by
      rw [h3s3]
      rcases hcop_ba_ab with ⟨u, v, huv⟩
      exact ⟨u - (b - a) * v, v, by linear_combination huv⟩
    exact isCoprime_of_dvd hcop_ba_3s3 dvd_rfl (dvd_mul_left _ 3)
  have hcop_z : IsCoprime z (star z) := by
    obtain ⟨u₁, v₁, huv⟩ := hcop_ba_s3
    refine ⟨(u₁ : R3) + (v₁ : R3) * star z, (u₁ : R3), ?_⟩
    have huvR : (u₁ : R3) * ((b - a : ℤ) : R3) + (v₁ : R3) * (s : R3) ^ 3 = 1 := by
      have := congrArg (Int.cast (R := R3)) huv
      simpa using this
    rw [← hz_add, ← hz_prod] at huvR
    linear_combination huvR
  obtain ⟨ε, w₃, hε, hz_cube⟩ := r3_exists_unit_mul_cube hcop_z hz_prod
  obtain ⟨p, q⟩ := w₃
  have hw_norm : p ^ 2 + p * q + q ^ 2 = s := by
    have hε_norm : ε.norm = 1 := by
      rcases hε with rfl | rfl | rfl <;> simp [r3_norm_eq]
    have hn : (⟨p, q⟩ : R3).norm ^ 3 = s ^ 3 := by
      have hz' := congrArg QuadraticAlgebra.norm hz_cube
      rw [map_mul, map_pow, hε_norm, one_mul, hz_norm] at hz'
      exact hz'.symm
    have hwn := r3_norm_eq (⟨p, q⟩ : R3)
    simp only at hwn
    rw [hwn] at hn
    exact int_cube_inj hn
  have h3notX : ¬ (3 : ℤ) ∣ p ^ 3 - 3 * p * q ^ 2 - q ^ 3 := by
    intro ⟨t, ht⟩
    have h3pq3 : (3 : ℤ) ∣ (p - q) ^ 3 := ⟨t - p ^ 2 * q + 2 * p * q ^ 2, by linarith⟩
    have h3pq : (3 : ℤ) ∣ p - q := Int.Prime.dvd_pow' Nat.prime_three h3pq3
    rcases h3pq with ⟨d', hd'⟩
    have h3s : (3 : ℤ) ∣ s := by
      rw [← hw_norm]
      refine ⟨3 * d' ^ 2 + p * q, ?_⟩
      have : p ^ 2 + p * q + q ^ 2 = (p - q) ^ 2 + 3 * p * q := by ring
      rw [this, hd']; ring
    exact h3nots h3s
  have h3zim : (3 : ℤ) ∣ z.im := ⟨3 * u₀ ^ 3, by simp [z, m]; ring⟩
  have hε_one : ε = ⟨1, 0⟩ := by
    rcases hε with rfl | rfl | rfl
    · rfl
    · exfalso
      have him := congrArg QuadraticAlgebra.im hz_cube
      rw [r3_cube_coords] at him
      simp only [QuadraticAlgebra.im_mul] at him
      have : p ^ 3 - 3 * p * q ^ 2 - q ^ 3 = z.im - 3 * p * q * (p + q) := by
        linear_combination -him
      rcases h3zim with ⟨k₁, hk₁⟩
      exact h3notX ⟨k₁ - p * q * (p + q), by linarith⟩
    · exfalso
      have him := congrArg QuadraticAlgebra.im hz_cube
      rw [r3_cube_coords] at him
      simp only [QuadraticAlgebra.im_mul] at him
      have : p ^ 3 - 3 * p * q ^ 2 - q ^ 3 = z.im := by linear_combination -him
      rcases h3zim with ⟨k₁, hk₁⟩
      exact h3notX ⟨k₁, by linarith⟩
  have h1_r3 : (⟨1, 0⟩ : R3) = 1 := rfl
  rw [hε_one, h1_r3, one_mul, r3_cube_coords] at hz_cube
  have him := congrArg QuadraticAlgebra.im hz_cube
  simp only [z] at him
  have hpq_prod : p * q * (p + q) = 3 * u₀ ^ 3 :=
    mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by linear_combination -him)
  have hcop_ms : IsCoprime m s :=
    isCoprime_of_dvd (hab3m ▸ hcop_sum_s3) (dvd_mul_left m 3) (dvd_pow_self s (by decide))
  have hcop_pq : IsCoprime p q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨ℓ, hℓ, hℓp, hℓq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hgcd
    obtain ⟨p', hℓp'⟩ := Int.natCast_dvd.mpr hℓp
    obtain ⟨q', hℓq'⟩ := Int.natCast_dvd.mpr hℓq
    have hℓs : (ℓ : ℤ) ∣ s := ⟨ℓ * (p' ^ 2 + p' * q' + q' ^ 2), by rw [← hw_norm, hℓp', hℓq']; ring⟩
    have hℓm : (ℓ : ℤ) ∣ m := ⟨3 * ℓ ^ 2 * p' * q' * (p' + q'), by rw [him, hℓp', hℓq']; ring⟩
    obtain ⟨s', hs'⟩ := hℓs; obtain ⟨m', hm'⟩ := hℓm
    rcases hcop_ms with ⟨u₁, v₁, huv⟩
    rw [hm', hs'] at huv
    have hℓ1 : (ℓ : ℤ) ∣ 1 := ⟨u₁ * m' + v₁ * s', by linarith⟩
    have hℓ1N : ℓ ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hℓ1)
    exact absurd (Nat.le_of_dvd one_pos hℓ1N) (Nat.not_le.mpr hℓ.one_lt)
  exact ⟨p, q, hcop_pq, hpq_prod⟩

private lemma cubic_three_minimal_contradiction {a b c : ℤ} (hc0 : 0 < c)
    (h : a ^ 3 + b ^ 3 = 3 * c ^ 3)
    (hmin : ∀ a' b' c' : ℤ, a' ^ 3 + b' ^ 3 = 3 * c' ^ 3 → 0 < c' → c.natAbs ≤ c'.natAbs) :
    False := by
  obtain ⟨hcop_ab, h3nota, h3notb⟩ := cubic_three_primitive_of_minimal hc0 h hmin
  obtain ⟨u₀, s, hu₀_ne, hab, hws_eq, hQ, h3nots, hcop_sum_s3⟩ :=
    cubic_three_factor_sum_prod hc0.ne' h hcop_ab h3nota h3notb
  obtain ⟨p, q, hcop_pq, hpq_prod⟩ :=
    cubic_three_eisenstein_step hcop_ab hab hQ h3nots hcop_sum_s3
  have hcop_pr : IsCoprime p (-(p + q)) := by
    rcases hcop_pq with ⟨u₁, v₁, huv⟩
    exact ⟨u₁ - v₁, -v₁, by linear_combination huv⟩
  have hcop_qr : IsCoprime q (-(p + q)) := by
    rcases hcop_pq with ⟨u₁, v₁, huv⟩
    exact ⟨v₁ - u₁, -u₁, by linear_combination huv⟩
  have h3dvd : (3 : ℤ) ∣ p * q * (p + q) := ⟨u₀ ^ 3, by linear_combination hpq_prod⟩
  have hdvd_cases : (3 : ℤ) ∣ p ∨ (3 : ℤ) ∣ q ∨ (3 : ℤ) ∣ -(p + q) := by
    rcases Int.Prime.dvd_mul' Nat.prime_three h3dvd with h3pq | h3r
    · rcases Int.Prime.dvd_mul' Nat.prime_three h3pq with h3p | h3q
      · exact Or.inl h3p
      · exact Or.inr (Or.inl h3q)
    · exact Or.inr (Or.inr (dvd_neg.mpr h3r))
  have descend : ∀ a₁ b₁ c₁ : ℤ, a₁ ^ 3 + b₁ ^ 3 = 3 * c₁ ^ 3 → c₁ ≠ 0 →
      c₁.natAbs ≤ u₀.natAbs → False := by
    intro a₁ b₁ c₁ heq₁ hc₁ hle₁
    have hc_lt : u₀.natAbs < c.natAbs := by
      have hcn : c.natAbs = 3 * u₀.natAbs * s.natAbs := by
        rw [← hws_eq, Int.natAbs_mul, Int.natAbs_mul]; norm_num
      have hs1 : 1 ≤ s.natAbs := Int.natAbs_pos.mpr (by
        intro hs0; rw [hs0, mul_zero] at hws_eq; omega)
      have hu1 : 0 < u₀.natAbs := Int.natAbs_pos.mpr hu₀_ne
      nlinarith
    rcases lt_trichotomy c₁ 0 with hc1_neg | hc1_zero | hc1_pos
    · have hle := hmin (-a₁) (-b₁) (-c₁) (by linear_combination -heq₁) (by linarith)
      rw [Int.natAbs_neg] at hle
      omega
    · exact hc₁ hc1_zero
    · have hle := hmin a₁ b₁ c₁ heq₁ hc1_pos
      omega
  rcases hdvd_cases with h3p | h3q | h3r
  · obtain ⟨a₁, b₁, c₁, heq₁, hc₁, hle₁⟩ :=
      cubic_three_descent_step (x := q) (y := -(p + q)) (z₀ := p) (u₀ := u₀)
        (by ring) (by linear_combination -hpq_prod) hcop_qr hcop_pq.symm hcop_pr.symm h3p hu₀_ne
    exact descend a₁ b₁ c₁ heq₁ hc₁ hle₁
  · obtain ⟨a₁, b₁, c₁, heq₁, hc₁, hle₁⟩ :=
      cubic_three_descent_step (x := -(p + q)) (y := p) (z₀ := q) (u₀ := u₀)
        (by ring) (by linear_combination -hpq_prod) hcop_pr.symm hcop_qr.symm hcop_pq h3q hu₀_ne
    exact descend a₁ b₁ c₁ heq₁ hc₁ hle₁
  · obtain ⟨a₁, b₁, c₁, heq₁, hc₁, hle₁⟩ :=
      cubic_three_descent_step (x := p) (y := q) (z₀ := -(p + q)) (u₀ := u₀)
        (by ring) (by linear_combination -hpq_prod) hcop_pq hcop_pr hcop_qr h3r hu₀_ne
    exact descend a₁ b₁ c₁ heq₁ hc₁ hle₁

/-- Elementary Eisenstein infinite descent under standard Lean axioms ($m = 3$): every integer
solution to $3 x_1^3 + x_2^3 = x_3^3$ has $x_1 = 0$. -/
theorem eq_zero_of_three_mul_pow_three_add_pow_three_eq_pow_three {x₁ x₂ x₃ : ℤ}
    (h : 3 * x₁ ^ 3 + x₂ ^ 3 = x₃ ^ 3) : x₁ = 0 := by
  classical
  by_contra hx1
  let S : Set ℕ := {n | ∃ a b c : ℤ, a ^ 3 + b ^ 3 = 3 * c ^ 3 ∧ 0 < c ∧ c.natAbs = n}
  have hS : S.Nonempty := by
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · refine ⟨(-x₁).natAbs, -x₃, x₂, -x₁, ?_, by linarith, rfl⟩
      linear_combination h
    · refine ⟨x₁.natAbs, x₃, -x₂, x₁, ?_, hgt, rfl⟩
      linear_combination -h
  obtain ⟨a, b, c, heq, hc0, hcn⟩ := Nat.find_spec hS
  refine cubic_three_minimal_contradiction hc0 heq fun a' b' c' heq' hc'0 ↦ ?_
  rw [hcn]
  exact Nat.find_min' hS ⟨a', b', c', heq', hc'0, rfl⟩

/-- Elementary reduction under standard Lean axioms: for every $m \in \mathbb{N}$ with
$3 \mid m$, every integer solution to $3 x_1^m + x_2^m = x_3^m$ has $x_1 = 0$. -/
theorem eq_zero_of_three_mul_pow_add_pow_eq_pow_of_three_dvd {m : ℕ} (hm : 3 ∣ m)
    {x₁ x₂ x₃ : ℤ} (h : 3 * x₁ ^ m + x₂ ^ m = x₃ ^ m) : x₁ = 0 := by
  obtain ⟨k, rfl⟩ := hm
  rcases eq_or_ne k 0 with rfl | hk
  · norm_num at h
  · have h3 : 3 * (x₁ ^ k) ^ 3 + (x₂ ^ k) ^ 3 = (x₃ ^ k) ^ 3 := by
      simpa [pow_mul'] using h
    exact (pow_eq_zero_iff hk).mp (eq_zero_of_three_mul_pow_three_add_pow_three_eq_pow_three h3)

/-! ### 4. Hypothesis-sharpness counterexamples under standard Lean axioms -/

/-- Sharpness witness for $p = 3$ and $\alpha = 2$: the integers $(1, 2, -1)$ satisfy
$1^3 + 2^3 + 3^2 \cdot (-1)^3 = 0$ with $1 \cdot 2 \cdot (-1) \ne 0$. -/
theorem exists_pow_three_add_pow_three_add_nine_mul_pow_three_eq_zero :
    ∃ x y z : ℤ, x * y * z ≠ 0 ∧ x ^ 3 + y ^ 3 + (3 : ℤ) ^ 2 * z ^ 3 = 0 :=
  ⟨1, 2, -1, by decide⟩

/-- Parametric algebraic identity showing that $q x_1^2 + x_2^2 = x_3^2$ admits nontrivial
solutions for every integer $q \in \mathbb{Z}$. -/
theorem mul_two_mul_sq_add_sq_eq_sq (q t : ℤ) :
    q * (2 * t) ^ 2 + (q * t ^ 2 - 1) ^ 2 = (q * t ^ 2 + 1) ^ 2 := by
  ring

/-- Sharpness witness for $m = 2$: for every integer $q \in \mathbb{Z}$, there are infinitely many
integer triples $(x_1, x_2, x_3) \in \mathbb{Z}^3$ with $x_1 \ne 0$ and
$q x_1^2 + x_2^2 = x_3^2$. -/
theorem infinite_mul_sq_add_sq_eq_sq (q : ℤ) :
    {x : ℤ × ℤ × ℤ | x.1 ≠ 0 ∧ q * x.1 ^ 2 + x.2.1 ^ 2 = x.2.2 ^ 2}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ (2 * ((n : ℤ) + 1), q * ((n : ℤ) + 1) ^ 2 - 1, q * ((n : ℤ) + 1) ^ 2 + 1))
    ?_ ?_
  · intro m n hmn
    have h1 : 2 * ((m : ℤ) + 1) = 2 * ((n : ℤ) + 1) := congrArg Prod.fst hmn
    have h2 : (m : ℤ) = (n : ℤ) := by linarith
    exact Int.ofNat.inj h2
  · intro n
    refine ⟨by omega, mul_two_mul_sq_add_sq_eq_sq q ((n : ℤ) + 1)⟩

/-- Sharpness witness for the coefficient $3^\alpha$: for every odd natural number $p$, replacing
$3^\alpha$ by $2$ admits the nonzero integer solution $(1, 1, -1)$ to $x^p + y^p + 2 z^p = 0$. -/
theorem exists_pow_add_pow_add_two_mul_pow_eq_zero {p : ℕ} (hp : Odd p) :
    ∃ x y z : ℤ, x * y * z ≠ 0 ∧ x ^ p + y ^ p + 2 * z ^ p = 0 :=
  ⟨1, 1, -1, by norm_num, by rw [one_pow, hp.neg_one_pow]; norm_num⟩

/-! ### 5. Corollaries for $3 x_1^m + x_2^m = x_3^m$ over `ℤ` and `ℚ` -/

private lemma eq_zero_of_three_mul_pow_eq_pow_aux :
    ∀ n : ℕ, ∀ {p : ℕ}, 2 ≤ p → ∀ a b : ℤ, a.natAbs = n → 3 * a ^ p = b ^ p → a = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp a b han hab
    rcases eq_or_ne a 0 with rfl | ha0
    · rfl
    · have h3bp : (3 : ℤ) ∣ b ^ p := ⟨a ^ p, hab.symm⟩
      obtain ⟨b', hb'⟩ := three_dvd_of_dvd_pow h3bp
      have hbpow : b ^ p = 3 ^ p * b' ^ p := by rw [hb', mul_pow]
      have h1 : 3 * a ^ p = 3 ^ p * b' ^ p := by rw [hab, hbpow]
      have h3p : (3 : ℤ) ^ p = 3 * 3 ^ (p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
      have h2 : a ^ p = 3 ^ (p - 1) * b' ^ p :=
        mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by rw [h1, h3p]; ring)
      have h3ap : (3 : ℤ) ∣ a ^ p := by
        have h3pow : (3 : ℤ) ∣ 3 ^ (p - 1) := dvd_pow_self 3 (by omega)
        rw [h2]
        exact dvd_mul_of_dvd_left h3pow _
      obtain ⟨a', ha'⟩ := three_dvd_of_dvd_pow h3ap
      have hapow : a ^ p = 3 ^ p * a' ^ p := by rw [ha', mul_pow]
      have h3 : 3 * a' ^ p = b' ^ p :=
        mul_left_cancel₀ (pow_ne_zero (p - 1) (by norm_num : (3 : ℤ) ≠ 0)) (by
          have h2' : 3 ^ p * a' ^ p = 3 ^ (p - 1) * b' ^ p := by rw [← hapow, h2]
          rw [h3p] at h2'
          linear_combination h2')
      have ha'lt : a'.natAbs < n := by
        have hnat : a.natAbs = 3 * a'.natAbs := by rw [ha', Int.natAbs_mul]; norm_num
        have ha'pos : 0 < a'.natAbs := Int.natAbs_pos.mpr fun h0 ↦ by
          rw [h0, mul_zero] at ha'; exact ha0 ha'
        omega
      have ha'0 : a' = 0 := ih a'.natAbs ha'lt hp a' b' rfl h3
      rw [ha', ha'0, mul_zero]

private lemma eq_zero_of_three_mul_pow_eq_pow {p : ℕ} (hp : 2 ≤ p) {a b : ℤ}
    (h : 3 * a ^ p = b ^ p) : a = 0 :=
  eq_zero_of_three_mul_pow_eq_pow_aux a.natAbs hp a b rfl h

/-- Corollary of `PaperLib.Int.serre_kraus_fermat_three_pow`: for every prime $p \ge 5$, every
integer solution to $3 x_1^p + x_2^p = x_3^p$ has $x_1 = 0$. -/
@[megatheorem_corollary]
theorem eq_zero_of_three_mul_pow_add_pow_eq_pow_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {x₁ x₂ x₃ : ℤ} (h : 3 * x₁ ^ p + x₂ ^ p = x₃ ^ p) : x₁ = 0 := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hsk : x₂ ^ p + (-x₃) ^ p + (3 : ℤ) ^ 1 * x₁ ^ p = 0 := by
    rw [hp_odd.neg_pow, pow_one]
    linear_combination h
  have hprod := serre_kraus_fermat_three_pow hp hp5 hsk
  rcases mul_eq_zero.mp hprod with h12 | hx1
  · rcases mul_eq_zero.mp h12 with rfl | hx3
    · rw [zero_pow hp.ne_zero, add_zero] at h
      exact eq_zero_of_three_mul_pow_eq_pow (by omega) h
    · have hx3' : x₃ = 0 := neg_eq_zero.mp hx3
      rw [hx3', zero_pow hp.ne_zero] at h
      have h' : 3 * x₁ ^ p = (-x₂) ^ p := by
        rw [hp_odd.neg_pow]
        linarith
      exact eq_zero_of_three_mul_pow_eq_pow (by omega) h'
  · exact hx1

/-- Combined theorem for all integer exponents $m \ge 3$ over $\mathbb{Z}$: every integer solution
to $3 x_1^m + x_2^m = x_3^m$ has $x_1 = 0$. -/
@[megatheorem_corollary]
theorem eq_zero_of_three_mul_pow_add_pow_eq_pow {m : ℕ} (hm : 3 ≤ m)
    {x₁ x₂ x₃ : ℤ} (h : 3 * x₁ ^ m + x₂ ^ m = x₃ ^ m) : x₁ = 0 := by
  rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt (by omega : 2 < m) with
    h4 | ⟨p, hp, hpm, hpodd⟩
  · exact eq_zero_of_three_mul_pow_add_pow_eq_pow_of_four_dvd h4 h
  · by_cases hp3 : p = 3
    · subst hp3
      exact eq_zero_of_three_mul_pow_add_pow_eq_pow_of_three_dvd hpm h
    · have hp5 : 5 ≤ p := by
        have hp2 := hp.two_le
        rcases hpodd with ⟨k, rfl⟩
        omega
      obtain ⟨k, rfl⟩ := hpm
      have hk : k ≠ 0 := by
        rintro rfl
        omega
      have hp_eq : 3 * (x₁ ^ k) ^ p + (x₂ ^ k) ^ p = (x₃ ^ k) ^ p := by
        simpa [pow_mul'] using h
      exact (pow_eq_zero_iff hk).mp (eq_zero_of_three_mul_pow_add_pow_eq_pow_prime hp hp5 hp_eq)

end PaperLib.Int

namespace PaperLib.Rat

/-- Combined theorem for all integer exponents $m \ge 3$ over $\mathbb{Q}$: every rational solution
to $3 x_1^m + x_2^m = x_3^m$ has $x_1 = 0$. -/
@[megatheorem_corollary]
theorem eq_zero_of_three_mul_pow_add_pow_eq_pow {m : ℕ} (hm : 3 ≤ m)
    {x₁ x₂ x₃ : ℚ} (h : 3 * x₁ ^ m + x₂ ^ m = x₃ ^ m) : x₁ = 0 := by
  set y₁ : ℤ := x₁.num * (x₂.den * x₃.den : ℕ)
  set y₂ : ℤ := x₂.num * (x₁.den * x₃.den : ℕ)
  set y₃ : ℤ := x₃.num * (x₁.den * x₂.den : ℕ)
  set D : ℕ := x₁.den * x₂.den * x₃.den
  have hy1 : (y₁ : ℚ) = (D : ℚ) * x₁ := by
    simp only [y₁, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [← Rat.mul_den_eq_num]
    ring
  have hy2 : (y₂ : ℚ) = (D : ℚ) * x₂ := by
    simp only [y₂, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [← Rat.mul_den_eq_num]
    ring
  have hy3 : (y₃ : ℚ) = (D : ℚ) * x₃ := by
    simp only [y₃, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [← Rat.mul_den_eq_num]
    ring
  have hQ : ((3 * y₁ ^ m + y₂ ^ m : ℤ) : ℚ) = ((y₃ ^ m : ℤ) : ℚ) := by
    push_cast
    rw [hy1, hy2, hy3]
    calc
      3 * ((D : ℚ) * x₁) ^ m + ((D : ℚ) * x₂) ^ m
        = (D : ℚ) ^ m * (3 * x₁ ^ m + x₂ ^ m) := by rw [mul_pow, mul_pow]; ring
      _ = (D : ℚ) ^ m * x₃ ^ m := by rw [h]
      _ = ((D : ℚ) * x₃) ^ m := by rw [mul_pow]
  have hZ : 3 * y₁ ^ m + y₂ ^ m = y₃ ^ m := Int.cast_inj.mp hQ
  have hy1_zero : y₁ = 0 := PaperLib.Int.eq_zero_of_three_mul_pow_add_pow_eq_pow hm hZ
  have hden : ((x₂.den * x₃.den : ℕ) : ℤ) ≠ 0 := by positivity
  have hx1_num : x₁.num = 0 := (mul_eq_zero.mp hy1_zero).resolve_right hden
  exact Rat.num_eq_zero.mp hx1_num

end PaperLib.Rat
