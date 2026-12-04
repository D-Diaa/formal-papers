module

public import PaperLib.NumberTheory.Additive.PolygonalNumber.Defs
public import Mathlib.RingTheory.Coprime.Basic

import PaperLib.NumberTheory.Additive.PolygonalNumber.Universal
import PaperLib.NumberTheory.QuadraticForm.TernaryDiagonal.Defs
import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre

/-!
# Ternary Generalized Pentagonal Universality and Sun's 20-Pair Classification

This module develops algebraic binary norm identities and $5$-descent / $3$-refinement lemmas for
$x^2 + y^2$ and $y^2 + 5z^2$, establishes the completing-the-square characterization of universal
ternary generalized pentagonal sums $p_5(x) + b p_5(y) + c p_5(z)$ via coprime-to-$6$ ternary
representations of $24n + 1 + b + c$, proves Sun's necessary classification showing that any
universal ordered homogeneous ternary polygonal sum $a p_k(x) + b p_k(y) + c p_k(z)$ with
$k \ge 4$, $k \ne 6$, and $0 < a \le b \le c$ satisfies $k = 5$, $a = 1$, and $(b, c)$ belongs to
the explicit $20$-element set `PaperLib.Nat.sunTernaryPentagonalPairs`, and proves unconditionally
the $6$ baseline universal ternary pentagonal sums of Guy and Sun corresponding to
$(b, c) \in \{(1, 1), (1, 2), (1, 4), (1, 5), (2, 2), (2, 4)\}$.

## Main declarations

- `PaperLib.two_mul_add_sq_add_sub_two_mul_sq`, `PaperLib.nine_mul_sq_add_five_mul_sq_add`,
  `PaperLib.nine_mul_sq_add_five_mul_sq_sub`,
  `PaperLib.Int.exists_odd_five_mul_sq_add_sq_of_dvd`,
  `PaperLib.Int.exists_odd_isCoprime_three_sq_add_five_mul_sq`:
  algebraic norm identities over arbitrary commutative rings, odd $5$-descent on $a^2 + b^2$, and
  odd $3$-coprimality refinement on $y^2 + 5z^2$.
- `PaperLib.Nat.isPolygonalUniversal_five_fin_three_iff`:
  completing-the-square characterization of `PaperLib.Nat.IsPolygonalUniversal 5 ![1, b, c]` via
  `IsCoprime · 6` solutions of $x^2 + b y^2 + c z^2 = 24n + 1 + b + c$.
- `PaperLib.Nat.sunTernaryPentagonalPairs`, `PaperLib.Nat.sunTernaryPentagonalPairs_def`,
  `PaperLib.Nat.mem_sunTernaryPentagonalPairs`, `PaperLib.Nat.card_sunTernaryPentagonalPairs`,
  `PaperLib.Nat.sunConjecturedPentagonalPairs`, `PaperLib.Nat.sunConjecturedPentagonalPairs_def`,
  `PaperLib.Nat.mem_sunConjecturedPentagonalPairs`,
  `PaperLib.Nat.card_sunConjecturedPentagonalPairs`,
  `PaperLib.Nat.sunConjecturedPentagonalPairs_subset`,
  `PaperLib.Nat.first_weight_eq_one_of_isPolygonalUniversal_fin_three`,
  `PaperLib.Nat.order_eq_five_of_isPolygonalUniversal_fin_three`,
  `PaperLib.Nat.mem_sunTernaryPentagonalPairs_of_isPolygonalUniversal`,
  `PaperLib.Nat.sun_ternary_polygonal_classification`:
  Sun's $20$-pair necessary classification of universal ternary generalized polygonal sums for
  $k \ge 4$, $k \ne 6$, together with the $14$-pair conjectured subset.
- `PaperLib.Nat.isPolygonalUniversal_five_one_one_one`,
  `PaperLib.Nat.isPolygonalUniversal_five_one_one_two`,
  `PaperLib.Nat.isPolygonalUniversal_five_one_one_four`,
  `PaperLib.Nat.isPolygonalUniversal_five_one_two_two`,
  `PaperLib.Nat.isPolygonalUniversal_five_one_two_four`,
  `PaperLib.Nat.isPolygonalUniversal_five_one_one_five`,
  `PaperLib.Nat.isPolygonalUniversal_five_of_mem_sunBaseline`:
  unconditional universality of the $6$ baseline ternary generalized pentagonal sums.

## References

* M. B. Nathanson, *Additive Number Theory*, Graduate Texts in Mathematics **164**, Springer,
  1996, `doi:10.1007/978-1-4757-3845-2`.
* R. K. Guy, *Every Number is Expressible as the Sum of How Many Polygonal Numbers?*, Amer. Math.
  Monthly **101** (1994), no. 2, 169–172, `doi:10.1080/00029890.1994.11996925`.
* R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004,
  `doi:10.1007/978-0-387-26677-0`.
* E. Grosswald, *Representations of Integers as Sums of Squares*, Springer, 1985,
  `doi:10.1007/978-1-4613-8566-0`.
* M. Bhargava, *On the Conway-Schneeberger fifteen theorem*, in *Quadratic Forms and Their
  Applications*, Contemp. Math. **272**, Amer. Math. Soc., 2000, `doi:10.1090/conm/272/04395`.
-/

public section

section NormIdentitiesAndRefinements

section RingIdentities

namespace PaperLib

variable {R : Type*} [CommRing R]

/-- Over any commutative ring $R$, $(2x + y)^2 + (x - 2y)^2 = 5(x^2 + y^2)$. -/
theorem two_mul_add_sq_add_sub_two_mul_sq (x y : R) :
    (2 * x + y) ^ 2 + (x - 2 * y) ^ 2 = 5 * (x ^ 2 + y ^ 2) := by ring

/-- Over any commutative ring $R$, $9(y^2 + 5z^2) = (2y + 5z)^2 + 5(y - 2z)^2$. -/
theorem nine_mul_sq_add_five_mul_sq_add (y z : R) :
    9 * (y ^ 2 + 5 * z ^ 2) = (2 * y + 5 * z) ^ 2 + 5 * (y - 2 * z) ^ 2 := by ring

/-- Over any commutative ring $R$, $9(y^2 + 5z^2) = (2y - 5z)^2 + 5(y + 2z)^2$. -/
theorem nine_mul_sq_add_five_mul_sq_sub (y z : R) :
    9 * (y ^ 2 + 5 * z ^ 2) = (2 * y - 5 * z) ^ 2 + 5 * (y + 2 * z) ^ 2 := by ring

end PaperLib

end RingIdentities

namespace PaperLib.Int

private lemma sq_emod_three_info (u : ℤ) :
    (u ^ 2 % 3 = 0 ∨ u ^ 2 % 3 = 1) ∧ (u ^ 2 % 3 = 0 ↔ (3 : ℤ) ∣ u) := by
  have h0 : 0 ≤ u % 3 := _root_.Int.emod_nonneg u (by decide)
  have h3 : u % 3 < 3 := _root_.Int.emod_lt_of_pos u (by decide)
  have hsq : u ^ 2 % 3 = (u % 3 * (u % 3)) % 3 := by rw [sq, _root_.Int.mul_emod]
  rw [_root_.Int.dvd_iff_emod_eq_zero, hsq]
  interval_cases u % 3 <;> decide

private lemma sq_emod_three_mem (u : ℤ) : u ^ 2 % 3 = 0 ∨ u ^ 2 % 3 = 1 :=
  (sq_emod_three_info u).1

private lemma sq_emod_three_eq_zero_iff (u : ℤ) : u ^ 2 % 3 = 0 ↔ (3 : ℤ) ∣ u :=
  (sq_emod_three_info u).2

private lemma sq_emod_three_eq_one_iff (u : ℤ) : u ^ 2 % 3 = 1 ↔ ¬ (3 : ℤ) ∣ u := by
  have h := sq_emod_three_mem u
  have hz := sq_emod_three_eq_zero_iff u
  omega

private lemma sq_emod_five_info (u : ℤ) :
    (u ^ 2 % 5 = 0 ∨ u ^ 2 % 5 = 1 ∨ u ^ 2 % 5 = 4) ∧ (u ^ 2 % 5 = 0 ↔ (5 : ℤ) ∣ u) := by
  have h0 : 0 ≤ u % 5 := _root_.Int.emod_nonneg u (by decide)
  have h5 : u % 5 < 5 := _root_.Int.emod_lt_of_pos u (by decide)
  have hsq : u ^ 2 % 5 = (u % 5 * (u % 5)) % 5 := by rw [sq, _root_.Int.mul_emod]
  rw [_root_.Int.dvd_iff_emod_eq_zero, hsq]
  interval_cases u % 5 <;> decide

private lemma dvd_three_of_two_mul_dvd {u : ℤ} (hu : (3 : ℤ) ∣ 2 * u) : (3 : ℤ) ∣ u :=
  _root_.Int.dvd_of_emod_eq_zero (by have := _root_.Int.emod_eq_zero_of_dvd hu; omega)

private lemma sq_pos_of_odd {x : ℤ} (hx : Odd x) : 0 < x ^ 2 := by
  rcases hx with ⟨k, rfl⟩
  exact sq_pos_of_ne_zero (by omega : (2 * k + 1 : ℤ) ≠ 0)

private lemma isCoprime_six_iff {u : ℤ} : IsCoprime u 6 ↔ Odd u ∧ ¬ (3 : ℤ) ∣ u := by
  rw [show (6 : ℤ) = 2 * 3 by rfl, IsCoprime.mul_right_iff]
  refine and_congr ⟨fun ⟨s, t, hst⟩ ↦ ?_, fun hodd ↦ ?_⟩ ⟨fun ⟨s, t, hst⟩ ⟨k, hk⟩ ↦ ?_, fun h3 ↦ ?_⟩
  · rcases _root_.Int.even_or_odd u with ⟨k, rfl⟩ | hodd
    · have : 2 * (s * k + t) = 1 := by linarith
      omega
    · exact hodd
  · rcases hodd with ⟨k, rfl⟩
    exact ⟨1, -k, by ring⟩
  · have : 3 * (s * k + t) = 1 := by rw [hk] at hst; linarith
    omega
  · have hne : u % 3 ≠ 0 := fun h0 ↦ h3 (_root_.Int.dvd_of_emod_eq_zero h0)
    rcases (by omega : u % 3 = 1 ∨ u % 3 = 2) with h | h
    · exact ⟨1, -(u / 3), by omega⟩
    · exact ⟨-1, u / 3 + 1, by omega⟩

private lemma exists_sign_sub_two_mul_emod_five {a b : ℤ} (h5 : (5 : ℤ) ∣ a ^ 2 + b ^ 2) :
    ∃ b' : ℤ, (b' = b ∨ b' = -b) ∧ (a - 2 * b') % 5 = 0 ∧ (2 * a + b') % 5 = 0 := by
  have hmod : (a ^ 2 + b ^ 2) % 5 = 0 := _root_.Int.emod_eq_zero_of_dvd h5
  by_cases hsub : (a - 2 * b) % 5 = 0
  · exact ⟨b, Or.inl rfl, hsub, by omega⟩
  · refine ⟨-b, Or.inr rfl, ?_, ?_⟩
    all_goals
      have hm : (a % 5 * (a % 5) + b % 5 * (b % 5)) % 5 = 0 := by
        simpa [sq, _root_.Int.add_emod, _root_.Int.mul_emod] using hmod
      have ha0 : 0 ≤ a % 5 := _root_.Int.emod_nonneg a (by decide)
      have ha5 : a % 5 < 5 := _root_.Int.emod_lt_of_pos a (by decide)
      have hb0 : 0 ≤ b % 5 := _root_.Int.emod_nonneg b (by decide)
      have hb5 : b % 5 < 5 := _root_.Int.emod_lt_of_pos b (by decide)
      interval_cases ha : a % 5 <;> interval_cases hb : b % 5 <;> omega

/-- If $a, b \in \mathbb{Z}$ are odd and $5 \mid (a^2 + b^2)$, then there exist odd integers
$x, y \in \mathbb{Z}$ such that $a^2 + b^2 = 5(x^2 + y^2)$. -/
theorem exists_odd_five_mul_sq_add_sq_of_dvd {a b : ℤ} (ha : Odd a) (hb : Odd b)
    (h5 : (5 : ℤ) ∣ a ^ 2 + b ^ 2) :
    ∃ x y : ℤ, Odd x ∧ Odd y ∧ a ^ 2 + b ^ 2 = 5 * (x ^ 2 + y ^ 2) := by
  obtain ⟨b', hb'_sign, hsub, hadd⟩ := exists_sign_sub_two_mul_emod_five h5
  have hb'_sq : b' ^ 2 = b ^ 2 := hb'_sign.elim (fun h ↦ by rw [h]) (fun h ↦ by rw [h]; ring)
  have hb'_odd : b' % 2 = 1 := by
    have hb2 : b % 2 = 1 := _root_.Int.odd_iff.mp hb
    rcases hb'_sign with rfl | rfl <;> omega
  have ha2 : a % 2 = 1 := _root_.Int.odd_iff.mp ha
  set x := (2 * a + b') / 5
  set y := (a - 2 * b') / 5
  have hx5 : 5 * x = 2 * a + b' := by dsimp only [x]; omega
  have hy5 : 5 * y = a - 2 * b' := by dsimp only [y]; omega
  have h1 : 2 * x + y = a := by linarith
  have h2 : x - 2 * y = b' := by linarith
  refine ⟨x, y, _root_.Int.odd_iff.mpr (by omega), _root_.Int.odd_iff.mpr (by omega), ?_⟩
  rw [← hb'_sq, ← h1, ← h2, two_mul_add_sq_add_sub_two_mul_sq]

private lemma exists_odd_isCoprime_three_sq_add_five_mul_sq_nat :
    ∀ n : ℕ, 0 < n → ∀ y z : ℤ, Odd y → Odd z → y ^ 2 + 5 * z ^ 2 = (n : ℤ) →
      (3 : ℤ) ∣ y ^ 2 + 5 * z ^ 2 →
      ∃ u v : ℤ, Odd u ∧ Odd v ∧ ¬ (3 : ℤ) ∣ u ∧ ¬ (3 : ℤ) ∣ v ∧
        u ^ 2 + 5 * v ^ 2 = (n : ℤ) := by
  intro n
  induction n using _root_.Nat.strong_induction_on with
  | ind n ih =>
    intro hn y z hy hz hyz h3
    have h3mod : (y ^ 2 + 5 * z ^ 2) % 3 = 0 := _root_.Int.emod_eq_zero_of_dvd h3
    by_cases hy3 : (3 : ℤ) ∣ y
    · obtain ⟨y₁, rfl⟩ := hy3
      have hz3 : (3 : ℤ) ∣ z := by
        have hysq : (3 * y₁) ^ 2 % 3 = 0 :=
          (sq_emod_three_eq_zero_iff (3 * y₁)).mpr (dvd_mul_right 3 y₁)
        have _hzsq := sq_emod_three_mem z
        exact (sq_emod_three_eq_zero_iff z).mp (by omega)
      obtain ⟨z₁, rfl⟩ := hz3
      have hy₁ : Odd y₁ := _root_.Int.odd_iff.mpr (by have := _root_.Int.odd_iff.mp hy; omega)
      have hz₁ : Odd z₁ := _root_.Int.odd_iff.mpr (by have := _root_.Int.odd_iff.mp hz; omega)
      have h9 : 9 * (y₁ ^ 2 + 5 * z₁ ^ 2) = (n : ℤ) := by
        linarith [hyz, show (3 * y₁) ^ 2 + 5 * (3 * z₁) ^ 2 = 9 * (y₁ ^ 2 + 5 * z₁ ^ 2) by ring]
      set n₁ := (y₁ ^ 2 + 5 * z₁ ^ 2).toNat
      have hn₁_eq : y₁ ^ 2 + 5 * z₁ ^ 2 = (n₁ : ℤ) := by dsimp only [n₁]; omega
      obtain ⟨y', z', hy'_odd, hz'_odd, hnot_both, hyz'⟩ :
          ∃ y' z' : ℤ, Odd y' ∧ Odd z' ∧ ¬ ((3 : ℤ) ∣ y' ∧ (3 : ℤ) ∣ z') ∧
            y' ^ 2 + 5 * z' ^ 2 = (n₁ : ℤ) := by
        by_cases hdvd₁ : (3 : ℤ) ∣ y₁ ^ 2 + 5 * z₁ ^ 2
        · obtain ⟨u', v', hu', hv', hu3', _, huv'⟩ :=
            ih n₁ (by omega) (by omega) y₁ z₁ hy₁ hz₁ hn₁_eq hdvd₁
          exact ⟨u', v', hu', hv', fun h ↦ hu3' h.1, huv'⟩
        · exact ⟨y₁, z₁, hy₁, hz₁, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
            hdvd₁ ⟨3 * a ^ 2 + 15 * b ^ 2, by rw [ha, hb]; ring⟩, hn₁_eq⟩
      have hy'2 : y' % 2 = 1 := _root_.Int.odd_iff.mp hy'_odd
      have hz'2 : z' % 2 = 1 := _root_.Int.odd_iff.mp hz'_odd
      have hnot_pm : ¬ ((3 : ℤ) ∣ (y' + z') ∧ (3 : ℤ) ∣ (y' - z')) := by
        rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
        exact hnot_both
          ⟨_root_.Int.dvd_of_emod_eq_zero (by omega), _root_.Int.dvd_of_emod_eq_zero (by omega)⟩
      by_cases hadd : (3 : ℤ) ∣ (y' + z')
      · have hsub : ¬ (3 : ℤ) ∣ (y' - z') := fun h ↦ hnot_pm ⟨hadd, h⟩
        refine ⟨2 * y' - 5 * z', y' + 2 * z',
          _root_.Int.odd_iff.mpr (by omega), _root_.Int.odd_iff.mpr (by omega),
          fun ⟨t, ht⟩ ↦ hsub (dvd_three_of_two_mul_dvd ⟨t + z', by linarith⟩),
          fun ⟨t, ht⟩ ↦ hsub ⟨t - z', by linarith⟩, ?_⟩
        rw [← nine_mul_sq_add_five_mul_sq_sub, hyz', ← hn₁_eq, h9]
      · refine ⟨2 * y' + 5 * z', y' - 2 * z',
          _root_.Int.odd_iff.mpr (by omega), _root_.Int.odd_iff.mpr (by omega),
          fun ⟨t, ht⟩ ↦ hadd (dvd_three_of_two_mul_dvd ⟨t - z', by linarith⟩),
          fun ⟨t, ht⟩ ↦ hadd ⟨t + z', by linarith⟩, ?_⟩
        rw [← nine_mul_sq_add_five_mul_sq_add, hyz', ← hn₁_eq, h9]
    · have hz3 : ¬ (3 : ℤ) ∣ z := by
        have hy1 : y ^ 2 % 3 = 1 := (sq_emod_three_eq_one_iff y).mpr hy3
        have _hzsq := sq_emod_three_mem z
        exact (sq_emod_three_eq_one_iff z).mp (by omega)
      exact ⟨y, z, hy, hz, hy3, hz3, hyz⟩

/-- If $y, z \in \mathbb{Z}$ are odd and $3 \mid (y^2 + 5z^2)$, then there exist odd integers
$u, v \in \mathbb{Z}$ not divisible by $3$ such that $u^2 + 5v^2 = y^2 + 5z^2$. -/
theorem exists_odd_isCoprime_three_sq_add_five_mul_sq {y z : ℤ} (hy : Odd y) (hz : Odd z)
    (h3 : (3 : ℤ) ∣ y ^ 2 + 5 * z ^ 2) :
    ∃ u v : ℤ, Odd u ∧ Odd v ∧ ¬ (3 : ℤ) ∣ u ∧ ¬ (3 : ℤ) ∣ v ∧
      u ^ 2 + 5 * v ^ 2 = y ^ 2 + 5 * z ^ 2 := by
  have hpos : 0 < y ^ 2 + 5 * z ^ 2 := by linarith [sq_pos_of_odd hy, sq_nonneg z]
  set n := (y ^ 2 + 5 * z ^ 2).toNat
  have hn_eq : y ^ 2 + 5 * z ^ 2 = (n : ℤ) := by dsimp only [n]; omega
  rw [hn_eq]
  exact exists_odd_isCoprime_three_sq_add_five_mul_sq_nat n (by omega) y z hy hz hn_eq h3

end PaperLib.Int

end NormIdentitiesAndRefinements

section CompletingTheSquare

namespace PaperLib.Nat

private lemma exists_twenty_four_mul_genPolygonal_five_add_one_eq_sq {u : ℤ}
    (hu : IsCoprime u 6) : ∃ t : ℤ, 24 * genPolygonal 5 t + 1 = u ^ 2 := by
  obtain ⟨hodd, hu3⟩ := Int.isCoprime_six_iff.mp hu
  have hu8 : u ^ 2 % 8 = 1 := _root_.Int.odd_sq_emod_eight hodd
  have hu3' : u ^ 2 % 3 = 1 := (Int.sq_emod_three_eq_one_iff u).mpr hu3
  have h24 : u ^ 2 = 24 * ((u ^ 2 - 1) / 24) + 1 := by omega
  obtain ⟨t, ht⟩ := exists_genPolygonal_five_eq_of_sq_eq hodd hu3 h24
  exact ⟨t, by rw [ht, ← h24]⟩

/-- Completing-the-square characterization of ternary generalized pentagonal universality:
$p_5(x) + b p_5(y) + c p_5(z)$ is universal if and only if for every $n \in \mathbb{N}$ there
exist $x, y, z \in \mathbb{Z}$ coprime to $6$ with $x^2 + b y^2 + c z^2 = 24n + 1 + b + c$. -/
theorem isPolygonalUniversal_five_fin_three_iff (b c : ℕ) :
    IsPolygonalUniversal 5 ![1, b, c] ↔
      ∀ n : ℕ, ∃ x y z : ℤ, IsCoprime x 6 ∧ IsCoprime y 6 ∧ IsCoprime z 6 ∧
        x ^ 2 + (b : ℤ) * y ^ 2 + (c : ℤ) * z ^ 2 = 24 * (n : ℤ) + 1 + (b : ℤ) + (c : ℤ) := by
  rw [isPolygonalUniversal_iff_forall_nat]
  refine ⟨fun hu n ↦ ?_, fun h n ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hu n
    rw [weightedPolygonalSum_def, Fin.sum_univ_three] at hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      _root_.Nat.cast_one, one_mul] at hv
    refine ⟨6 * v 0 - 1, 6 * v 1 - 1, 6 * v 2 - 1,
      ⟨-1, v 0, by ring⟩, ⟨-1, v 1, by ring⟩, ⟨-1, v 2, by ring⟩, ?_⟩
    have h0 := twenty_four_mul_genPolygonal_five_add_one (v 0)
    have h1 := twenty_four_mul_genPolygonal_five_add_one (v 1)
    have h2 := twenty_four_mul_genPolygonal_five_add_one (v 2)
    linear_combination -h0 - (b : ℤ) * h1 - (c : ℤ) * h2 + 24 * hv
  · obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := h n
    obtain ⟨t₀, ht₀⟩ := exists_twenty_four_mul_genPolygonal_five_add_one_eq_sq hx
    obtain ⟨t₁, ht₁⟩ := exists_twenty_four_mul_genPolygonal_five_add_one_eq_sq hy
    obtain ⟨t₂, ht₂⟩ := exists_twenty_four_mul_genPolygonal_five_add_one_eq_sq hz
    rw [isPolygonalRepresented_iff]
    refine ⟨![t₀, t₁, t₂], ?_⟩
    rw [weightedPolygonalSum_def, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      _root_.Nat.cast_one, one_mul]
    have h24 : 24 * (genPolygonal 5 t₀ + (b : ℤ) * genPolygonal 5 t₁ +
        (c : ℤ) * genPolygonal 5 t₂) = 24 * (n : ℤ) := by
      linear_combination ht₀ + (b : ℤ) * ht₁ + (c : ℤ) * ht₂ + hxyz
    omega

end PaperLib.Nat

end CompletingTheSquare

section SunClassification

namespace PaperLib.Nat

/-- Sun's $20$ candidate pairs $(b, c)$ with $1 \le b \le c$ for universal ternary generalized
pentagonal sums $p_5(x) + b p_5(y) + c p_5(z)$. -/
@[expose] def sunTernaryPentagonalPairs : Finset (ℕ × ℕ) :=
  {(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (1, 9), (1, 10),
   (2, 2), (2, 3), (2, 4), (2, 6), (2, 8),
   (3, 3), (3, 4), (3, 6), (3, 7), (3, 8), (3, 9)}

/-- Defining formula for `PaperLib.Nat.sunTernaryPentagonalPairs`. -/
theorem sunTernaryPentagonalPairs_def :
    sunTernaryPentagonalPairs =
      {(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (1, 9), (1, 10),
       (2, 2), (2, 3), (2, 4), (2, 6), (2, 8),
       (3, 3), (3, 4), (3, 6), (3, 7), (3, 8), (3, 9)} := rfl

/-- Membership characterization of `PaperLib.Nat.sunTernaryPentagonalPairs`. -/
@[simp, grind =]
theorem mem_sunTernaryPentagonalPairs {p : ℕ × ℕ} :
    p ∈ sunTernaryPentagonalPairs ↔
      p = (1, 1) ∨ p = (1, 2) ∨ p = (1, 3) ∨ p = (1, 4) ∨ p = (1, 5) ∨
      p = (1, 6) ∨ p = (1, 8) ∨ p = (1, 9) ∨ p = (1, 10) ∨
      p = (2, 2) ∨ p = (2, 3) ∨ p = (2, 4) ∨ p = (2, 6) ∨ p = (2, 8) ∨
      p = (3, 3) ∨ p = (3, 4) ∨ p = (3, 6) ∨ p = (3, 7) ∨ p = (3, 8) ∨ p = (3, 9) := by
  simp [sunTernaryPentagonalPairs_def]

/-- `PaperLib.Nat.sunTernaryPentagonalPairs` has cardinality $20$. -/
theorem card_sunTernaryPentagonalPairs : sunTernaryPentagonalPairs.card = 20 := by decide

/-- Sun's $14$ conjectured (non-baseline) pairs $(b, c)$ inside
`PaperLib.Nat.sunTernaryPentagonalPairs`. -/
@[expose] def sunConjecturedPentagonalPairs : Finset (ℕ × ℕ) :=
  {(1, 3), (1, 6), (1, 8), (1, 9), (1, 10),
   (2, 3), (2, 6), (2, 8),
   (3, 3), (3, 4), (3, 6), (3, 7), (3, 8), (3, 9)}

/-- Defining formula for `PaperLib.Nat.sunConjecturedPentagonalPairs`. -/
theorem sunConjecturedPentagonalPairs_def :
    sunConjecturedPentagonalPairs =
      {(1, 3), (1, 6), (1, 8), (1, 9), (1, 10),
       (2, 3), (2, 6), (2, 8),
       (3, 3), (3, 4), (3, 6), (3, 7), (3, 8), (3, 9)} := rfl

/-- Membership characterization of `PaperLib.Nat.sunConjecturedPentagonalPairs`. -/
@[simp, grind =]
theorem mem_sunConjecturedPentagonalPairs {p : ℕ × ℕ} :
    p ∈ sunConjecturedPentagonalPairs ↔
      p = (1, 3) ∨ p = (1, 6) ∨ p = (1, 8) ∨ p = (1, 9) ∨ p = (1, 10) ∨
      p = (2, 3) ∨ p = (2, 6) ∨ p = (2, 8) ∨
      p = (3, 3) ∨ p = (3, 4) ∨ p = (3, 6) ∨ p = (3, 7) ∨ p = (3, 8) ∨ p = (3, 9) := by
  simp [sunConjecturedPentagonalPairs_def]

/-- `PaperLib.Nat.sunConjecturedPentagonalPairs` has cardinality $14$. -/
theorem card_sunConjecturedPentagonalPairs : sunConjecturedPentagonalPairs.card = 14 := by decide

/-- Every pair in `PaperLib.Nat.sunConjecturedPentagonalPairs` belongs to
`PaperLib.Nat.sunTernaryPentagonalPairs`. -/
theorem sunConjecturedPentagonalPairs_subset :
    sunConjecturedPentagonalPairs ⊆ sunTernaryPentagonalPairs := by decide

private lemma lt_of_mul_genPolygonal_lt {k w n K i : ℕ} (hk : 4 ≤ k)
    (hle : (w : ℤ) * genPolygonal k (Int.altIntSeq i) ≤ (n : ℤ))
    (hK : (n : ℤ) < (w : ℤ) * genPolygonal k (Int.altIntSeq K)) : i < K := by
  by_contra hge
  have hmono : genPolygonal k (Int.altIntSeq K) ≤ genPolygonal k (Int.altIntSeq i) :=
    monotone_genPolygonal_altIntSeq (by omega) (_root_.Nat.le_of_not_lt hge)
  have hmul : (w : ℤ) * genPolygonal k (Int.altIntSeq K) ≤
      (w : ℤ) * genPolygonal k (Int.altIntSeq i) :=
    mul_le_mul_of_nonneg_left hmono (_root_.Nat.cast_nonneg w)
  linarith

private lemma second_weight_le_of_fin_ne {k b c n K₀ : ℕ} (hk : 4 ≤ k) (hbc : b ≤ c)
    (hu : IsPolygonalUniversal k ![1, b, c])
    (hK₀ : (n : ℤ) < genPolygonal k (Int.altIntSeq K₀))
    (hne : ∀ i : Fin K₀, genPolygonal k (Int.altIntSeq i) ≠ (n : ℤ)) : b ≤ n := by
  by_contra hgt
  obtain ⟨x, hx⟩ := hu.represented_nat n
  rw [weightedPolygonalSum_def, Fin.sum_univ_three] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    _root_.Nat.cast_one, one_mul] at hx
  have hp0 : 0 ≤ genPolygonal k (x 0) := genPolygonal_nonneg (by omega) (x 0)
  have hp1 : 0 ≤ genPolygonal k (x 1) := genPolygonal_nonneg (by omega) (x 1)
  have hp2 : 0 ≤ genPolygonal k (x 2) := genPolygonal_nonneg (by omega) (x 2)
  have h1 : genPolygonal k (x 1) = 0 := by nlinarith
  have h2 : genPolygonal k (x 2) = 0 := by nlinarith
  obtain ⟨i, hi⟩ := Int.surjective_altIntSeq (x 0)
  rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero, ← hi] at hx
  have hi_lt : i < K₀ :=
    lt_of_mul_genPolygonal_lt (w := 1) (n := n) hk (by simp [hx]) (by simpa using hK₀)
  exact hne ⟨i, hi_lt⟩ hx

private lemma third_weight_le_of_fin_ne {k b c n K₀ K₁ : ℕ} (hk : 4 ≤ k)
    (hu : IsPolygonalUniversal k ![1, b, c])
    (hK₀ : (n : ℤ) < genPolygonal k (Int.altIntSeq K₀))
    (hK₁ : (n : ℤ) < (b : ℤ) * genPolygonal k (Int.altIntSeq K₁))
    (hne : ∀ i : Fin K₀, ∀ j : Fin K₁,
      genPolygonal k (Int.altIntSeq i) + (b : ℤ) * genPolygonal k (Int.altIntSeq j) ≠ (n : ℤ)) :
    c ≤ n := by
  by_contra hgt
  obtain ⟨x, hx⟩ := hu.represented_nat n
  rw [weightedPolygonalSum_def, Fin.sum_univ_three] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    _root_.Nat.cast_one, one_mul] at hx
  have hp0 : 0 ≤ genPolygonal k (x 0) := genPolygonal_nonneg (by omega) (x 0)
  have hp1 : 0 ≤ genPolygonal k (x 1) := genPolygonal_nonneg (by omega) (x 1)
  have hp2 : 0 ≤ genPolygonal k (x 2) := genPolygonal_nonneg (by omega) (x 2)
  have h2 : genPolygonal k (x 2) = 0 := by nlinarith
  obtain ⟨i, hi⟩ := Int.surjective_altIntSeq (x 0)
  obtain ⟨j, hj⟩ := Int.surjective_altIntSeq (x 1)
  rw [← hi] at hp0
  rw [← hj] at hp1
  rw [h2, mul_zero, add_zero, ← hi, ← hj] at hx
  have hbp1 : 0 ≤ (b : ℤ) * genPolygonal k (Int.altIntSeq j) :=
    mul_nonneg (_root_.Nat.cast_nonneg b) hp1
  have hi_lt : i < K₀ :=
    lt_of_mul_genPolygonal_lt (w := 1) (n := n) hk (by simp; linarith) (by simpa using hK₀)
  have hj_lt : j < K₁ :=
    lt_of_mul_genPolygonal_lt (w := b) (n := n) hk (by linarith) hK₁
  exact hne ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hx

private lemma not_isPolygonalUniversal_of_fin_ne {k a b c n K₀ K₁ K₂ : ℕ} (hk : 4 ≤ k)
    (hK₀ : (n : ℤ) < (a : ℤ) * genPolygonal k (Int.altIntSeq K₀))
    (hK₁ : (n : ℤ) < (b : ℤ) * genPolygonal k (Int.altIntSeq K₁))
    (hK₂ : (n : ℤ) < (c : ℤ) * genPolygonal k (Int.altIntSeq K₂))
    (hne : ∀ i : Fin K₀, ∀ j : Fin K₁, ∀ l : Fin K₂,
      (a : ℤ) * genPolygonal k (Int.altIntSeq i) +
      (b : ℤ) * genPolygonal k (Int.altIntSeq j) +
      (c : ℤ) * genPolygonal k (Int.altIntSeq l) ≠ (n : ℤ)) :
    ¬ IsPolygonalUniversal k ![a, b, c] := by
  intro hu
  obtain ⟨x, hx⟩ := hu.represented_nat n
  rw [weightedPolygonalSum_def, Fin.sum_univ_three] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx
  obtain ⟨i, hi⟩ := Int.surjective_altIntSeq (x 0)
  obtain ⟨j, hj⟩ := Int.surjective_altIntSeq (x 1)
  obtain ⟨l, hl⟩ := Int.surjective_altIntSeq (x 2)
  rw [← hi, ← hj, ← hl] at hx
  have hp0 : 0 ≤ (a : ℤ) * genPolygonal k (Int.altIntSeq i) :=
    mul_nonneg (_root_.Nat.cast_nonneg a) (genPolygonal_nonneg (by omega) _)
  have hp1 : 0 ≤ (b : ℤ) * genPolygonal k (Int.altIntSeq j) :=
    mul_nonneg (_root_.Nat.cast_nonneg b) (genPolygonal_nonneg (by omega) _)
  have hp2 : 0 ≤ (c : ℤ) * genPolygonal k (Int.altIntSeq l) :=
    mul_nonneg (_root_.Nat.cast_nonneg c) (genPolygonal_nonneg (by omega) _)
  exact hne ⟨i, lt_of_mul_genPolygonal_lt hk (by linarith) hK₀⟩
    ⟨j, lt_of_mul_genPolygonal_lt hk (by linarith) hK₁⟩
    ⟨l, lt_of_mul_genPolygonal_lt hk (by linarith) hK₂⟩ hx

private lemma not_univ_dec {k b c : ℕ} (hu : IsPolygonalUniversal k ![1, b, c])
    (n K₀ K₁ K₂ : ℕ)
    (hk : 4 ≤ k := by decide)
    (hK₀ : (n : ℤ) < genPolygonal k (Int.altIntSeq K₀) := by decide)
    (hK₁ : (n : ℤ) < (b : ℤ) * genPolygonal k (Int.altIntSeq K₁) := by decide)
    (hK₂ : (n : ℤ) < (c : ℤ) * genPolygonal k (Int.altIntSeq K₂) := by decide)
    (hne : ∀ i : Fin K₀, ∀ j : Fin K₁, ∀ l : Fin K₂,
      genPolygonal k (Int.altIntSeq i) + (b : ℤ) * genPolygonal k (Int.altIntSeq j) +
      (c : ℤ) * genPolygonal k (Int.altIntSeq l) ≠ (n : ℤ) := by decide) : False :=
  not_isPolygonalUniversal_of_fin_ne hk (by simpa using hK₀) hK₁ hK₂ (by simpa using hne) hu

/-- In any universal ordered homogeneous ternary generalized $k$-gonal sum ($k \ge 4$,
$0 < a \le b \le c$), the leading weight must satisfy $a = 1$. -/
theorem first_weight_eq_one_of_isPolygonalUniversal_fin_three {k a b c : ℕ} (hk4 : 4 ≤ k)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hu : IsPolygonalUniversal k ![a, b, c]) : a = 1 := by
  by_contra ha1
  have ha2 : 2 ≤ a := by omega
  obtain ⟨x, hx⟩ := hu 1 (by decide)
  rw [weightedPolygonalSum_def, Fin.sum_univ_three] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, _root_.Nat.cast_one] at hx
  have hp0 : 0 ≤ genPolygonal k (x 0) := genPolygonal_nonneg (by omega) (x 0)
  have hp1 : 0 ≤ genPolygonal k (x 1) := genPolygonal_nonneg (by omega) (x 1)
  have hp2 : 0 ≤ genPolygonal k (x 2) := genPolygonal_nonneg (by omega) (x 2)
  have h0 : genPolygonal k (x 0) = 0 := by nlinarith
  have h1 : genPolygonal k (x 1) = 0 := by nlinarith
  have h2 : genPolygonal k (x 2) = 0 := by nlinarith
  rw [h0, h1, h2] at hx
  norm_num at hx

private lemma not_isPolygonalUniversal_four_fin_three {b c : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) :
    ¬ IsPolygonalUniversal 4 ![1, b, c] := by
  intro hu
  have hb2 : b ≤ 2 :=
    second_weight_le_of_fin_ne (by decide) hbc hu (K₀ := 3) (by decide) (by decide)
  interval_cases b
  · have hc3 : c ≤ 3 :=
      third_weight_le_of_fin_ne (by decide) hu (K₀ := 3) (K₁ := 3)
        (by decide) (by decide) (by decide)
    interval_cases c
    · exact not_univ_dec hu 7 5 5 5
    · exact not_univ_dec hu 14 7 7 5
    · exact not_univ_dec hu 6 5 5 3
  · have hc5 : c ≤ 5 :=
      third_weight_le_of_fin_ne (by decide) hu (K₀ := 5) (K₁ := 3)
        (by decide) (by decide) (by decide)
    interval_cases c
    · exact not_univ_dec hu 7 5 3 3
    · exact not_univ_dec hu 10 7 5 3
    · exact not_univ_dec hu 14 7 5 3
    · exact not_univ_dec hu 10 7 5 3

private lemma not_isPolygonalUniversal_seven_fin_three {b c : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) :
    ¬ IsPolygonalUniversal 7 ![1, b, c] := by
  intro hu
  have hb2 : b ≤ 2 :=
    second_weight_le_of_fin_ne (by decide) hbc hu (K₀ := 2) (by decide) (by decide)
  interval_cases b
  · have hc3 : c ≤ 3 :=
      third_weight_le_of_fin_ne (by decide) hu (K₀ := 2) (K₁ := 2)
        (by decide) (by decide) (by decide)
    interval_cases c
    · exact not_univ_dec hu 10 4 4 4
    · exact not_univ_dec hu 23 6 6 4
    · exact not_univ_dec hu 6 3 3 2
  · have hc5 : c ≤ 5 :=
      third_weight_le_of_fin_ne (by decide) hu (K₀ := 3) (K₁ := 2)
        (by decide) (by decide) (by decide)
    interval_cases c
    · exact not_univ_dec hu 19 6 4 4
    · exact not_univ_dec hu 31 7 5 4
    · refine not_isPolygonalUniversal_of_fin_ne (by decide) (n := 131)
        (K₀ := 14) (K₁ := 10) (K₂ := 7) (by decide) (by decide) (by decide) ?_ hu
      intro i j l
      revert i j
      fin_cases l <;> decide
    · exact not_univ_dec hu 10 4 3 2

private lemma not_isPolygonalUniversal_ge_eight_fin_three {k b c : ℕ} (hk8 : 8 ≤ k)
    (hb : 1 ≤ b) (hbc : b ≤ c) : ¬ IsPolygonalUniversal k ![1, b, c] := by
  intro hu
  have h2_val : genPolygonal k (Int.altIntSeq 2) = (k : ℤ) - 3 := by
    rw [show Int.altIntSeq 2 = -1 from Int.altIntSeq_two_mul 1, genPolygonal_neg_one]
  have hb2 : b ≤ 2 := second_weight_le_of_fin_ne (by omega) hbc hu (K₀ := 2)
    (by rw [h2_val]; omega) fun i ↦ by fin_cases i <;> simp
  have hguy : k - 4 ≤ 1 + b + c := by
    have h := sub_four_le_sum_nat_of_isPolygonalUniversal hu
    simpa [Fin.sum_univ_three] using h
  interval_cases b
  · have hc3 : c ≤ 3 := third_weight_le_of_fin_ne (by omega) hu (K₀ := 2) (K₁ := 2)
      (by rw [h2_val]; omega) (by rw [h2_val]; omega) fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp
    interval_cases c
    · omega
    · have hk_eq : k = 8 := by omega
      subst hk_eq
      exact not_univ_dec hu 14 4 4 3
    · have hk_le : k ≤ 9 := by omega
      interval_cases k
      · exact not_univ_dec hu 14 4 4 2
      · exact not_univ_dec hu 11 4 4 2
  · have hc4 : c ≤ 4 := third_weight_le_of_fin_ne (by omega) hu (K₀ := 2) (K₁ := 2)
      (by rw [h2_val]; omega) (by rw [h2_val]; omega) fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp
    interval_cases c
    · have hk_le : k ≤ 9 := by omega
      interval_cases k
      · exact not_univ_dec hu 6 3 2 2
      · exact not_univ_dec hu 7 3 2 2
    · have hk_le : k ≤ 10 := by omega
      interval_cases k
      · exact not_univ_dec hu 12 4 3 2
      · exact not_univ_dec hu 17 4 3 2
      · exact not_univ_dec hu 16 4 3 2
    · have hk_le : k ≤ 11 := by omega
      interval_cases k
      · exact not_univ_dec hu 13 4 3 2
      · exact not_univ_dec hu 14 4 3 2
      · exact not_univ_dec hu 17 4 3 2
      · exact not_univ_dec hu 18 4 3 2

/-- If an ordered homogeneous ternary generalized $k$-gonal sum ($k \ge 4$, $k \ne 6$,
$0 < a \le b \le c$) is universal, then necessarily $k = 5$. -/
theorem order_eq_five_of_isPolygonalUniversal_fin_three {k a b c : ℕ} (hk4 : 4 ≤ k)
    (hk6 : k ≠ 6) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : IsPolygonalUniversal k ![a, b, c]) : k = 5 := by
  have ha1 : a = 1 := first_weight_eq_one_of_isPolygonalUniversal_fin_three hk4 ha hab hbc hu
  subst ha1
  rcases lt_or_ge k 8 with hklt | hk8
  · interval_cases k
    · exact (not_isPolygonalUniversal_four_fin_three hab hbc hu).elim
    · rfl
    · exact (hk6 rfl).elim
    · exact (not_isPolygonalUniversal_seven_fin_three hab hbc hu).elim
  · exact (not_isPolygonalUniversal_ge_eight_fin_three hk8 hab hbc hu).elim

/-- If an ordered homogeneous ternary generalized $k$-gonal sum ($k \ge 4$, $k \ne 6$,
$0 < a \le b \le c$) is universal, then $(b, c)$ lies in Sun's $20$-pair set
`PaperLib.Nat.sunTernaryPentagonalPairs`. -/
theorem mem_sunTernaryPentagonalPairs_of_isPolygonalUniversal {k a b c : ℕ} (hk4 : 4 ≤ k)
    (hk6 : k ≠ 6) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : IsPolygonalUniversal k ![a, b, c]) : (b, c) ∈ sunTernaryPentagonalPairs := by
  have ha1 : a = 1 := first_weight_eq_one_of_isPolygonalUniversal_fin_three hk4 ha hab hbc hu
  have hk5 : k = 5 := order_eq_five_of_isPolygonalUniversal_fin_three hk4 hk6 ha hab hbc hu
  subst ha1 hk5
  have hb3 : b ≤ 3 :=
    second_weight_le_of_fin_ne (by decide) hbc hu (K₀ := 3) (by decide) (by decide)
  interval_cases b
  · have hc11 : c ≤ 11 :=
      third_weight_le_of_fin_ne (by decide) hu (K₀ := 5) (K₁ := 5)
        (by decide) (by decide) (by decide)
    interval_cases c <;> try decide
    · exact (not_univ_dec hu 25 8 8 3).elim
    · exfalso
      refine not_isPolygonalUniversal_of_fin_ne (by decide) (n := 43)
        (K₀ := 11) (K₁ := 11) (K₂ := 3) (by decide) (by decide) (by decide) ?_ hu
      intro i j l
      revert i j
      fin_cases l <;> decide
  · have hc8 : c ≤ 8 :=
      third_weight_le_of_fin_ne (by decide) hu (K₀ := 5) (K₁ := 3)
        (by decide) (by decide) (by decide)
    interval_cases c <;> try decide
    · exact (not_univ_dec hu 18 7 5 3).elim
    · exact (not_univ_dec hu 27 9 6 3).elim
  · have hc9 : c ≤ 9 :=
      third_weight_le_of_fin_ne (by decide) hu (K₀ := 5) (K₁ := 3)
        (by decide) (by decide) (by decide)
    interval_cases c <;> try decide
    exact (not_univ_dec hu 19 7 4 3).elim

/-- **Sun's necessary classification of universal ternary generalized polygonal sums**: if
$a p_k(x) + b p_k(y) + c p_k(z)$ is universal with $k \ge 4$, $k \ne 6$, and $0 < a \le b \le c$,
then $k = 5$, $a = 1$, and $(b, c) \in \mathrm{sunTernaryPentagonalPairs}$. -/
theorem sun_ternary_polygonal_classification {k a b c : ℕ} (hk4 : 4 ≤ k) (hk6 : k ≠ 6)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hu : IsPolygonalUniversal k ![a, b, c]) :
    k = 5 ∧ a = 1 ∧ (b, c) ∈ sunTernaryPentagonalPairs :=
  ⟨order_eq_five_of_isPolygonalUniversal_fin_three hk4 hk6 ha hab hbc hu,
   first_weight_eq_one_of_isPolygonalUniversal_fin_three hk4 ha hab hbc hu,
   mem_sunTernaryPentagonalPairs_of_isPolygonalUniversal hk4 hk6 ha hab hbc hu⟩

end PaperLib.Nat

end SunClassification

section BaselineUniversality

namespace PaperLib.Nat

private lemma exists_sq_add_sq_add_sq_not_all_dvd_three {M : ℕ} (hM : 0 < M)
    (a b c : ℤ) (h : a ^ 2 + b ^ 2 + c ^ 2 = (M : ℤ)) :
    ∃ A B C : ℤ, ¬ ((3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B ∧ (3 : ℤ) ∣ C) ∧
      A ^ 2 + B ^ 2 + C ^ 2 = (M : ℤ) := by
  induction M using _root_.Nat.strong_induction_on generalizing a b c with
  | ind M ih =>
    by_cases hall : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b ∧ (3 : ℤ) ∣ c
    · rcases hall with ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩
      have h9 : 9 * (a' ^ 2 + b' ^ 2 + c' ^ 2) = (M : ℤ) := by linarith
      have hM9 : 9 ∣ M := by
        refine ⟨(a' ^ 2 + b' ^ 2 + c' ^ 2).toNat, ?_⟩
        have _hnn : 0 ≤ a' ^ 2 + b' ^ 2 + c' ^ 2 := by positivity
        omega
      rcases hM9 with ⟨M', rfl⟩
      have hsub : a' ^ 2 + b' ^ 2 + c' ^ 2 = (M' : ℤ) := by push_cast at h9; linarith
      obtain ⟨A, B, C, hnot, hABC⟩ := ih M' (by omega) (by omega) a' b' c' hsub
      have hsign : ∃ A₁ B₁ C₁ : ℤ, ¬ (3 : ℤ) ∣ (A₁ - B₁ - C₁) ∧
          A₁ ^ 2 + B₁ ^ 2 + C₁ ^ 2 = (M' : ℤ) := by
        by_cases h0 : ¬ (3 : ℤ) ∣ (A - B - C)
        · exact ⟨A, B, C, h0, hABC⟩
        · push Not at h0
          by_cases hA : (3 : ℤ) ∣ A
          · by_cases hB : (3 : ℤ) ∣ B
            · refine ⟨A, B, -C, fun hd ↦ hnot ⟨hA, hB, Int.dvd_three_of_two_mul_dvd ?_⟩,
                by linear_combination hABC⟩
              convert _root_.dvd_sub hd h0 using 1; ring
            · refine ⟨A, -B, C, fun hd ↦ hB (Int.dvd_three_of_two_mul_dvd ?_),
                by linear_combination hABC⟩
              convert _root_.dvd_sub hd h0 using 1; ring
          · refine ⟨-A, B, C, fun hd ↦ hA (Int.dvd_three_of_two_mul_dvd ?_),
              by linear_combination hABC⟩
            convert _root_.dvd_sub h0 hd using 1; ring
      obtain ⟨A₁, B₁, C₁, hndvd, hsum₁⟩ := hsign
      refine ⟨A₁ + 2 * B₁ + 2 * C₁, 2 * A₁ + B₁ - 2 * C₁, 2 * A₁ - 2 * B₁ + C₁,
        fun hd ↦ hndvd ?_, by push_cast; linear_combination 9 * hsum₁⟩
      convert _root_.dvd_sub hd.1 (dvd_mul_right (3 : ℤ) (B₁ + C₁)) using 1; ring
    · exact ⟨a, b, c, hall, h⟩

/-- Guy's theorem: $p_5(x) + p_5(y) + p_5(z)$ is universal. -/
theorem isPolygonalUniversal_five_one_one_one : IsPolygonalUniversal 5 ![1, 1, 1] := by
  have hvec : (![1, 1, 1] : Fin 3 → ℕ) = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [hvec]
  exact isPolygonalUniversal_five_three

/-- Sun's baseline universality for $p_5(x) + p_5(y) + 2 p_5(z)$. -/
theorem isPolygonalUniversal_five_one_one_two : IsPolygonalUniversal 5 ![1, 1, 2] := by
  rw [isPolygonalUniversal_five_fin_three_iff]
  intro n
  obtain ⟨a, b, c, habc_nat⟩ :=
    (_root_.Nat.isSumThreeSquares_iff_int (12 * n + 2)).mp
      (_root_.Nat.isSumThreeSquares_of_mod_four_eq_two (by omega))
  have habc : a ^ 2 + b ^ 2 + c ^ 2 = 12 * (n : ℤ) + 2 := by push_cast at habc_nat; linarith
  have ha4 := _root_.Int.sq_emod_four a
  have hb4 := _root_.Int.sq_emod_four b
  have hc4 := _root_.Int.sq_emod_four c
  obtain ⟨u, v, w, hu1, hv1, hw0, huvw⟩ :
      ∃ u v w : ℤ, u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 0 ∧
        u ^ 2 + v ^ 2 + w ^ 2 = 12 * (n : ℤ) + 2 := by
    rcases _root_.Int.emod_two_eq_zero_or_one c with hc0 | hc1
    · exact ⟨a, b, c, by omega, by omega, hc0, habc⟩
    · rcases _root_.Int.emod_two_eq_zero_or_one b with hb0 | hb1
      · exact ⟨a, c, b, by omega, hc1, hb0, by linarith⟩
      · exact ⟨b, c, a, hb1, hc1, by omega, by linarith⟩
  obtain ⟨p, q, hp1, hq1, hq3, hpqw⟩ :
      ∃ p q : ℤ, p % 2 = 1 ∧ q % 2 = 1 ∧ ¬ (3 : ℤ) ∣ q ∧
        p ^ 2 + q ^ 2 + w ^ 2 = 12 * (n : ℤ) + 2 := by
    by_cases hv3 : (3 : ℤ) ∣ v
    · have hu3 : ¬ (3 : ℤ) ∣ u := by
        have hvsq := (Int.sq_emod_three_eq_zero_iff v).mpr hv3
        have husq := Int.sq_emod_three_mem u
        have hwsq := Int.sq_emod_three_mem w
        exact (Int.sq_emod_three_eq_one_iff u).mp (by omega)
      exact ⟨v, u, hv1, hu1, hu3, by linarith⟩
    · exact ⟨u, v, hu1, hv1, hv3, huvw⟩
  have hq3_sq : q ^ 2 % 3 = 1 := (Int.sq_emod_three_eq_one_iff q).mpr hq3
  have _hp3 := Int.sq_emod_three_mem p
  have hw3 := Int.sq_emod_three_mem w
  have hpw3 : (p ^ 2 % 3 = 0 ∧ w ^ 2 % 3 = 1) ∨ (p ^ 2 % 3 = 1 ∧ w ^ 2 % 3 = 0) := by omega
  have hadd3 : ¬ (3 : ℤ) ∣ (p + w) := by
    rcases hpw3 with ⟨hp0, hw1⟩ | ⟨hp1', hw0'⟩
    · intro ⟨t, ht⟩
      obtain ⟨kp, hkp⟩ := (Int.sq_emod_three_eq_zero_iff p).mp hp0
      exact (Int.sq_emod_three_eq_one_iff w).mp hw1 ⟨t - kp, by linarith⟩
    · intro ⟨t, ht⟩
      obtain ⟨kw, hkw⟩ := (Int.sq_emod_three_eq_zero_iff w).mp hw0'
      exact (Int.sq_emod_three_eq_one_iff p).mp hp1' ⟨t - kw, by linarith⟩
  have hsub3 : ¬ (3 : ℤ) ∣ (p - w) := by
    rcases hpw3 with ⟨hp0, hw1⟩ | ⟨hp1', hw0'⟩
    · intro ⟨t, ht⟩
      obtain ⟨kp, hkp⟩ := (Int.sq_emod_three_eq_zero_iff p).mp hp0
      exact (Int.sq_emod_three_eq_one_iff w).mp hw1 ⟨kp - t, by linarith⟩
    · intro ⟨t, ht⟩
      obtain ⟨kw, hkw⟩ := (Int.sq_emod_three_eq_zero_iff w).mp hw0'
      exact (Int.sq_emod_three_eq_one_iff p).mp hp1' ⟨t + kw, by linarith⟩
  refine ⟨p + w, p - w, q,
    Int.isCoprime_six_iff.mpr ⟨_root_.Int.odd_iff.mpr (by omega), hadd3⟩,
    Int.isCoprime_six_iff.mpr ⟨_root_.Int.odd_iff.mpr (by omega), hsub3⟩,
    Int.isCoprime_six_iff.mpr ⟨_root_.Int.odd_iff.mpr hq1, hq3⟩, ?_⟩
  push_cast
  linear_combination 2 * hpqw

/-- Sun's baseline universality for $p_5(x) + p_5(y) + 4 p_5(z)$. -/
theorem isPolygonalUniversal_five_one_one_four : IsPolygonalUniversal 5 ![1, 1, 4] := by
  rw [isPolygonalUniversal_five_fin_three_iff]
  intro n
  obtain ⟨a, b, c, habc_nat⟩ :=
    (_root_.Nat.isSumThreeSquares_iff_int (24 * n + 6)).mp
      (_root_.Nat.isSumThreeSquares_of_mod_four_eq_two (by omega))
  obtain ⟨A, B, C, hnot, hABC_nat⟩ :=
    exists_sq_add_sq_add_sq_not_all_dvd_three (by omega : 0 < 24 * n + 6) a b c habc_nat
  have hABC : A ^ 2 + B ^ 2 + C ^ 2 = 24 * (n : ℤ) + 6 := by push_cast at hABC_nat; linarith
  have hA3 := Int.sq_emod_three_mem A
  have hB3 := Int.sq_emod_three_mem B
  have hC3 := Int.sq_emod_three_mem C
  have hndvd : ¬ (3 : ℤ) ∣ A ∧ ¬ (3 : ℤ) ∣ B ∧ ¬ (3 : ℤ) ∣ C := by
    have hA1 : A ^ 2 % 3 = 1 := by
      rcases hA3 with h0 | h1
      · exact (hnot ⟨(Int.sq_emod_three_eq_zero_iff A).mp h0,
          (Int.sq_emod_three_eq_zero_iff B).mp (by omega),
          (Int.sq_emod_three_eq_zero_iff C).mp (by omega)⟩).elim
      · exact h1
    exact ⟨(Int.sq_emod_three_eq_one_iff A).mp hA1,
      (Int.sq_emod_three_eq_one_iff B).mp (by omega),
      (Int.sq_emod_three_eq_one_iff C).mp (by omega)⟩
  have hA4 := _root_.Int.sq_emod_four A
  have hB4 := _root_.Int.sq_emod_four B
  have hC4 := _root_.Int.sq_emod_four C
  obtain ⟨x, y, w, hx1, hy1, hw0, hx3, hy3, hw3, hxyw⟩ :
      ∃ x y w : ℤ, x % 2 = 1 ∧ y % 2 = 1 ∧ w % 2 = 0 ∧
        ¬ (3 : ℤ) ∣ x ∧ ¬ (3 : ℤ) ∣ y ∧ ¬ (3 : ℤ) ∣ w ∧
        x ^ 2 + y ^ 2 + w ^ 2 = 24 * (n : ℤ) + 6 := by
    rcases _root_.Int.emod_two_eq_zero_or_one C with hC0 | hC1
    · exact ⟨A, B, C, by omega, by omega, hC0, hndvd.1, hndvd.2.1, hndvd.2.2, hABC⟩
    · rcases _root_.Int.emod_two_eq_zero_or_one B with hB0 | hB1
      · exact ⟨A, C, B, by omega, hC1, hB0, hndvd.1, hndvd.2.2, hndvd.2.1, by linarith⟩
      · exact ⟨B, C, A, hB1, hC1, by omega, hndvd.2.1, hndvd.2.2, hndvd.1, by linarith⟩
  obtain ⟨z, rfl⟩ := _root_.Int.dvd_of_emod_eq_zero hw0
  have hx8 : x ^ 2 % 8 = 1 := _root_.Int.odd_sq_emod_eight (_root_.Int.odd_iff.mpr hx1)
  have hy8 : y ^ 2 % 8 = 1 := _root_.Int.odd_sq_emod_eight (_root_.Int.odd_iff.mpr hy1)
  have hz4 := _root_.Int.sq_emod_four z
  have hz_odd : Odd z := _root_.Int.odd_iff.mpr (by
    have h4z : (2 * z) ^ 2 = 4 * z ^ 2 := by ring
    omega)
  have hz3 : ¬ (3 : ℤ) ∣ z := fun h ↦ hw3 (dvd_mul_of_dvd_right h 2)
  refine ⟨x, y, z,
    Int.isCoprime_six_iff.mpr ⟨_root_.Int.odd_iff.mpr hx1, hx3⟩,
    Int.isCoprime_six_iff.mpr ⟨_root_.Int.odd_iff.mpr hy1, hy3⟩,
    Int.isCoprime_six_iff.mpr ⟨hz_odd, hz3⟩, ?_⟩
  push_cast
  linear_combination hxyw

private lemma exists_isCoprime_six_sq_add_two_mul_sq {s t : ℤ}
    (hs : Odd s) (ht : Odd t) (hs3 : s ^ 2 % 3 = 0) (ht3 : t ^ 2 % 3 = 0) :
    ∃ u v : ℤ, IsCoprime u 6 ∧ IsCoprime v 6 ∧ u ^ 2 + 2 * v ^ 2 = s ^ 2 + 2 * t ^ 2 := by
  have hs8 : s ^ 2 % 8 = 1 := _root_.Int.odd_sq_emod_eight hs
  have ht8 : t ^ 2 % 8 = 1 := _root_.Int.odd_sq_emod_eight ht
  obtain ⟨u, v, hu6, hv6, huv⟩ :=
    _root_.Int.exists_gcd_six_eq_one_sq_add_two_mul_sq_of_emod_eight_eq_three (s := s) (u := t)
      (_root_.Int.dvd_of_emod_eq_zero (by omega)) (by omega)
  exact ⟨u, v, _root_.Int.isCoprime_iff_gcd_eq_one.mpr hu6,
    _root_.Int.isCoprime_iff_gcd_eq_one.mpr hv6, huv⟩

/-- Sun's baseline universality for $p_5(x) + 2 p_5(y) + 2 p_5(z)$. -/
theorem isPolygonalUniversal_five_one_two_two : IsPolygonalUniversal 5 ![1, 2, 2] := by
  rw [isPolygonalUniversal_five_fin_three_iff]
  intro n
  obtain ⟨a, b, c, habc_nat⟩ :=
    (_root_.Nat.isSumThreeSquares_iff_int (24 * n + 5)).mp
      (_root_.Nat.isSumThreeSquares_of_mod_four_eq_one (by omega))
  have habc : a ^ 2 + b ^ 2 + c ^ 2 = 24 * (n : ℤ) + 5 := by push_cast at habc_nat; linarith
  have ha4 := _root_.Int.sq_emod_four a
  have hb4 := _root_.Int.sq_emod_four b
  have hc4 := _root_.Int.sq_emod_four c
  obtain ⟨x, p, q, hx1, hp0, hq0, hxpq⟩ :
      ∃ x p q : ℤ, x % 2 = 1 ∧ p % 2 = 0 ∧ q % 2 = 0 ∧
        x ^ 2 + p ^ 2 + q ^ 2 = 24 * (n : ℤ) + 5 := by
    rcases _root_.Int.emod_two_eq_zero_or_one a with ha0 | ha1
    · rcases _root_.Int.emod_two_eq_zero_or_one b with hb0 | hb1
      · exact ⟨c, a, b, by omega, ha0, hb0, by linarith⟩
      · exact ⟨b, a, c, hb1, ha0, by omega, by linarith⟩
    · exact ⟨a, b, c, ha1, by omega, by omega, habc⟩
  obtain ⟨p₁, rfl⟩ := _root_.Int.dvd_of_emod_eq_zero hp0
  obtain ⟨q₁, rfl⟩ := _root_.Int.dvd_of_emod_eq_zero hq0
  have hx_odd : Odd x := _root_.Int.odd_iff.mpr hx1
  have hx8 : x ^ 2 % 8 = 1 := _root_.Int.odd_sq_emod_eight hx_odd
  have hp₁4 := _root_.Int.sq_emod_four p₁
  have hq₁4 := _root_.Int.sq_emod_four q₁
  have hpq_par : (p₁ + q₁) % 2 = 1 ∧ (p₁ - q₁) % 2 = 1 := by
    have h4 : (2 * p₁) ^ 2 + (2 * q₁) ^ 2 = 4 * (p₁ ^ 2 + q₁ ^ 2) := by ring
    omega
  obtain ⟨y, z, hy_odd, hz_odd, hxyz⟩ :
      ∃ y z : ℤ, Odd y ∧ Odd z ∧ x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 = 24 * (n : ℤ) + 5 :=
    ⟨p₁ + q₁, p₁ - q₁, _root_.Int.odd_iff.mpr hpq_par.1, _root_.Int.odd_iff.mpr hpq_par.2,
      by linear_combination hxpq⟩
  have hx3 := Int.sq_emod_three_mem x
  have hy3 := Int.sq_emod_three_mem y
  have hz3 := Int.sq_emod_three_mem z
  rcases (by omega : (x ^ 2 % 3 = 1 ∧ y ^ 2 % 3 = 1 ∧ z ^ 2 % 3 = 1) ∨
      (x ^ 2 % 3 = 0 ∧ y ^ 2 % 3 = 0 ∧ z ^ 2 % 3 = 1) ∨
      (x ^ 2 % 3 = 0 ∧ y ^ 2 % 3 = 1 ∧ z ^ 2 % 3 = 0)) with
    ⟨hx1', hy1', hz1'⟩ | ⟨hx0', hy0', hz1'⟩ | ⟨hx0', hy1', hz0'⟩
  · refine ⟨x, y, z,
      Int.isCoprime_six_iff.mpr ⟨hx_odd, (Int.sq_emod_three_eq_one_iff x).mp hx1'⟩,
      Int.isCoprime_six_iff.mpr ⟨hy_odd, (Int.sq_emod_three_eq_one_iff y).mp hy1'⟩,
      Int.isCoprime_six_iff.mpr ⟨hz_odd, (Int.sq_emod_three_eq_one_iff z).mp hz1'⟩, ?_⟩
    push_cast; linarith
  · obtain ⟨u, v, hu6, hv6, huv⟩ := exists_isCoprime_six_sq_add_two_mul_sq hx_odd hy_odd hx0' hy0'
    refine ⟨u, v, z, hu6, hv6,
      Int.isCoprime_six_iff.mpr ⟨hz_odd, (Int.sq_emod_three_eq_one_iff z).mp hz1'⟩, ?_⟩
    push_cast; linarith
  · obtain ⟨u, v, hu6, hv6, huv⟩ := exists_isCoprime_six_sq_add_two_mul_sq hx_odd hz_odd hx0' hz0'
    refine ⟨u, y, v, hu6,
      Int.isCoprime_six_iff.mpr ⟨hy_odd, (Int.sq_emod_three_eq_one_iff y).mp hy1'⟩, hv6, ?_⟩
    push_cast; linarith

/-- Sun's baseline universality for $p_5(x) + 2 p_5(y) + 4 p_5(z)$. -/
theorem isPolygonalUniversal_five_one_two_four : IsPolygonalUniversal 5 ![1, 2, 4] := by
  rw [isPolygonalUniversal_five_fin_three_iff]
  intro n
  obtain ⟨x, y, z, hx_odd, hy_odd, hz_odd, hxyz⟩ :
      ∃ x y z : ℤ, Odd x ∧ Odd y ∧ Odd z ∧ x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 = 24 * (n : ℤ) + 7 := by
    obtain ⟨a, b, y, haby_nat⟩ :=
      _root_.Nat.exists_sq_add_sq_add_two_mul_sq_of_odd (n := 24 * n + 7) ⟨12 * n + 3, by omega⟩
    have haby : a ^ 2 + b ^ 2 + 2 * y ^ 2 = 24 * (n : ℤ) + 7 := by push_cast at haby_nat; linarith
    have ha4 := _root_.Int.sq_emod_four a
    have hb4 := _root_.Int.sq_emod_four b
    have hy4 := _root_.Int.sq_emod_four y
    obtain ⟨x, w, hx1, hw0, hxyw⟩ :
        ∃ x w : ℤ, x % 2 = 1 ∧ w % 2 = 0 ∧ x ^ 2 + w ^ 2 + 2 * y ^ 2 = 24 * (n : ℤ) + 7 := by
      rcases _root_.Int.emod_two_eq_zero_or_one a with ha0 | ha1
      · exact ⟨b, a, by omega, ha0, by linarith⟩
      · exact ⟨a, b, ha1, by omega, haby⟩
    obtain ⟨z, rfl⟩ := _root_.Int.dvd_of_emod_eq_zero hw0
    have hxyz : x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 = 24 * (n : ℤ) + 7 := by linear_combination hxyw
    have hx_odd : Odd x := _root_.Int.odd_iff.mpr hx1
    have hx8 : x ^ 2 % 8 = 1 := _root_.Int.odd_sq_emod_eight hx_odd
    have hz4 := _root_.Int.sq_emod_four z
    exact ⟨x, y, z, hx_odd, _root_.Int.odd_iff.mpr (by omega),
      _root_.Int.odd_iff.mpr (by omega), hxyz⟩
  have hx3 := Int.sq_emod_three_mem x
  have hy3 := Int.sq_emod_three_mem y
  have hz3 := Int.sq_emod_three_mem z
  rcases (by omega : (x ^ 2 % 3 = 1 ∧ y ^ 2 % 3 = 1 ∧ z ^ 2 % 3 = 1) ∨
      (x ^ 2 % 3 = 1 ∧ y ^ 2 % 3 = 0 ∧ z ^ 2 % 3 = 0) ∨
      (x ^ 2 % 3 = 0 ∧ y ^ 2 % 3 = 0 ∧ z ^ 2 % 3 = 1)) with
    ⟨hx1', hy1', hz1'⟩ | ⟨hx1', hy0', hz0'⟩ | ⟨hx0', hy0', hz1'⟩
  · refine ⟨x, y, z,
      Int.isCoprime_six_iff.mpr ⟨hx_odd, (Int.sq_emod_three_eq_one_iff x).mp hx1'⟩,
      Int.isCoprime_six_iff.mpr ⟨hy_odd, (Int.sq_emod_three_eq_one_iff y).mp hy1'⟩,
      Int.isCoprime_six_iff.mpr ⟨hz_odd, (Int.sq_emod_three_eq_one_iff z).mp hz1'⟩, ?_⟩
    push_cast; linarith
  · obtain ⟨u, v, hu6, hv6, huv⟩ := exists_isCoprime_six_sq_add_two_mul_sq hy_odd hz_odd hy0' hz0'
    refine ⟨x, u, v,
      Int.isCoprime_six_iff.mpr ⟨hx_odd, (Int.sq_emod_three_eq_one_iff x).mp hx1'⟩, hu6, hv6, ?_⟩
    push_cast; linarith
  · obtain ⟨u, v, hu6, hv6, huv⟩ := exists_isCoprime_six_sq_add_two_mul_sq hx_odd hy_odd hx0' hy0'
    refine ⟨u, v, z, hu6, hv6,
      Int.isCoprime_six_iff.mpr ⟨hz_odd, (Int.sq_emod_three_eq_one_iff z).mp hz1'⟩, ?_⟩
    push_cast; linarith

/-- Sun's baseline universality for $p_5(x) + p_5(y) + 5 p_5(z)$. -/
theorem isPolygonalUniversal_five_one_one_five : IsPolygonalUniversal 5 ![1, 1, 5] := by
  rw [isPolygonalUniversal_five_fin_three_iff]
  intro n
  obtain ⟨a, b, c, ha, hb, hc, habc_raw⟩ :=
    _root_.Nat.exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three (15 * n + 4)
  have habc : a ^ 2 + b ^ 2 + c ^ 2 = 5 * (24 * (n : ℤ) + 7) := by
    push_cast at habc_raw; linarith
  have ha5 := (Int.sq_emod_five_info a).1
  have hb5 := (Int.sq_emod_five_info b).1
  have hc5 := (Int.sq_emod_five_info c).1
  obtain ⟨p, q, r, hp, hq, hr, hr5, hpqr⟩ :
      ∃ p q r : ℤ, Odd p ∧ Odd q ∧ Odd r ∧ (5 : ℤ) ∣ r ∧
        p ^ 2 + q ^ 2 + r ^ 2 = 5 * (24 * (n : ℤ) + 7) := by
    have hzero : a ^ 2 % 5 = 0 ∨ b ^ 2 % 5 = 0 ∨ c ^ 2 % 5 = 0 := by omega
    rcases hzero with ha0 | hb0 | hc0
    · exact ⟨b, c, a, hb, hc, ha, (Int.sq_emod_five_info a).2.mp ha0, by linarith⟩
    · exact ⟨a, c, b, ha, hc, hb, (Int.sq_emod_five_info b).2.mp hb0, by linarith⟩
    · exact ⟨a, b, c, ha, hb, hc, (Int.sq_emod_five_info c).2.mp hc0, habc⟩
  obtain ⟨z, rfl⟩ := hr5
  have hz_odd : Odd z := _root_.Int.odd_iff.mpr (by have := _root_.Int.odd_iff.mp hr; omega)
  have hpq5 : (5 : ℤ) ∣ p ^ 2 + q ^ 2 :=
    ⟨24 * (n : ℤ) + 7 - 5 * z ^ 2, by linear_combination hpqr⟩
  obtain ⟨x, y, hx_odd, hy_odd, hxy⟩ := Int.exists_odd_five_mul_sq_add_sq_of_dvd hp hq hpq5
  have hxyz : x ^ 2 + y ^ 2 + 5 * z ^ 2 = 24 * (n : ℤ) + 7 := by
    have _h5 : 5 * (x ^ 2 + y ^ 2 + 5 * z ^ 2) = 5 * (24 * (n : ℤ) + 7) := by
      linear_combination -hxy + hpqr
    linarith
  have hx3 := Int.sq_emod_three_mem x
  have hy3 := Int.sq_emod_three_mem y
  have hz3 := Int.sq_emod_three_mem z
  rcases (by omega : (x ^ 2 % 3 = 1 ∧ y ^ 2 % 3 = 1 ∧ z ^ 2 % 3 = 1) ∨
      (x ^ 2 % 3 = 1 ∧ y ^ 2 % 3 = 0 ∧ z ^ 2 % 3 = 0) ∨
      (x ^ 2 % 3 = 0 ∧ y ^ 2 % 3 = 1 ∧ z ^ 2 % 3 = 0)) with
    ⟨hx1', hy1', hz1'⟩ | ⟨hx1', hy0', _hz0'⟩ | ⟨hx0', hy1', _hz0'⟩
  · refine ⟨x, y, z,
      Int.isCoprime_six_iff.mpr ⟨hx_odd, (Int.sq_emod_three_eq_one_iff x).mp hx1'⟩,
      Int.isCoprime_six_iff.mpr ⟨hy_odd, (Int.sq_emod_three_eq_one_iff y).mp hy1'⟩,
      Int.isCoprime_six_iff.mpr ⟨hz_odd, (Int.sq_emod_three_eq_one_iff z).mp hz1'⟩, ?_⟩
    push_cast; linarith
  · obtain ⟨u, v, hu_odd, hv_odd, hu3, hv3, huv⟩ :=
      Int.exists_odd_isCoprime_three_sq_add_five_mul_sq hy_odd hz_odd
        (_root_.Int.dvd_of_emod_eq_zero (by omega))
    refine ⟨x, u, v,
      Int.isCoprime_six_iff.mpr ⟨hx_odd, (Int.sq_emod_three_eq_one_iff x).mp hx1'⟩,
      Int.isCoprime_six_iff.mpr ⟨hu_odd, hu3⟩,
      Int.isCoprime_six_iff.mpr ⟨hv_odd, hv3⟩, ?_⟩
    push_cast; linarith
  · obtain ⟨u, v, hu_odd, hv_odd, hu3, hv3, huv⟩ :=
      Int.exists_odd_isCoprime_three_sq_add_five_mul_sq hx_odd hz_odd
        (_root_.Int.dvd_of_emod_eq_zero (by omega))
    refine ⟨u, y, v,
      Int.isCoprime_six_iff.mpr ⟨hu_odd, hu3⟩,
      Int.isCoprime_six_iff.mpr ⟨hy_odd, (Int.sq_emod_three_eq_one_iff y).mp hy1'⟩,
      Int.isCoprime_six_iff.mpr ⟨hv_odd, hv3⟩, ?_⟩
    push_cast; linarith

private lemma sunBaseline_eq :
    sunTernaryPentagonalPairs \ sunConjecturedPentagonalPairs =
      {(1, 1), (1, 2), (1, 4), (1, 5), (2, 2), (2, 4)} := by decide

/-- Every pair $(b, c)$ in the $6$-element baseline complement
`PaperLib.Nat.sunTernaryPentagonalPairs \ PaperLib.Nat.sunConjecturedPentagonalPairs` yields a
universal ternary generalized pentagonal sum $p_5(x) + b p_5(y) + c p_5(z)$. -/
theorem isPolygonalUniversal_five_of_mem_sunBaseline {b c : ℕ}
    (h : (b, c) ∈ sunTernaryPentagonalPairs \ sunConjecturedPentagonalPairs) :
    IsPolygonalUniversal 5 ![1, b, c] := by
  rw [sunBaseline_eq] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact isPolygonalUniversal_five_one_one_one
  · exact isPolygonalUniversal_five_one_one_two
  · exact isPolygonalUniversal_five_one_one_four
  · exact isPolygonalUniversal_five_one_one_five
  · exact isPolygonalUniversal_five_one_two_two
  · exact isPolygonalUniversal_five_one_two_four

end PaperLib.Nat

end BaselineUniversality
