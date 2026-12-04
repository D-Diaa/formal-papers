module

public import PaperLib.NumberTheory.Additive.PolygonalNumber.Defs
public import Mathlib.RingTheory.Coprime.Basic

import PaperLib.NumberTheory.Additive.PolygonalNumber.Universal

/-!
# Mixed Polygonal Sums, General Square Completions, and Range Identifications

This module extends the basic arithmetic of ordinary and generalized $m$-gonal numbers from
`PaperLib.NumberTheory.Additive.PolygonalNumber.Defs` with rational formulas, the exact
nonnegativity threshold $m \ge 3$, quadratic monotonicity $n^2 \le p_m(n)$ for $m \ge 4$, the
universal square-completion identity $8(m - 2) p_m(x) + (m - 4)^2 = (2(m - 2)x - (m - 4))^2$
together with its $m \in \{5, 7, 11\}$ congruence-lifting specializations, exact range
identifications for triangular, square, and hexagonal numbers, and general mixed weighted ordinary
and generalized polygonal sums with their universality predicates and non-vacuity/non-tautology
witnesses.

## Main declarations

- `PaperLib.Nat.ratCast_genPolygonal`, `PaperLib.Nat.ratCast_polygonalNumber`,
  `PaperLib.Nat.forall_genPolygonal_nonneg_iff`, `PaperLib.Nat.sq_le_polygonalNumber`:
  rational-cast formulas for generalized and ordinary polygonal numbers, exact nonnegativity
  characterization $m \ge 3$, and the square lower bound $n^2 \le p_m(n)$ for $m \ge 4$.
- `PaperLib.Nat.eight_mul_sub_two_mul_genPolygonal_add_sq`, `PaperLib.Int.isCoprime_six_iff`,
  `PaperLib.Nat.exists_six_mul_sub_one_sq_eq_iff`, `PaperLib.Nat.genPolygonal_seven_eq`,
  `PaperLib.Nat.forty_mul_genPolygonal_seven_add_nine`,
  `PaperLib.Nat.exists_ten_mul_sub_three_sq_eq_of_emod_ten`, `PaperLib.Nat.genPolygonal_eleven_eq`,
  `PaperLib.Nat.seventy_two_mul_genPolygonal_eleven_add_forty_nine`,
  `PaperLib.Nat.exists_eighteen_mul_sub_seven_sq_eq_of_odd_of_emod_nine`:
  the universal square-completion identity for all $m \in \mathbb{N}$ and square-lifting criteria
  for $m = 5$, $m = 7$, and $m = 11$.
- `PaperLib.Nat.range_polygonalNumber_three`,
  `PaperLib.Nat.exists_polygonalNumber_three_eq_genPolygonal_three`,
  `PaperLib.Nat.range_genPolygonal_three`, `PaperLib.Nat.mem_range_polygonalNumber_four_iff`,
  `PaperLib.Nat.mem_range_genPolygonal_four_iff`, `PaperLib.Nat.range_genPolygonal_four`,
  `PaperLib.Nat.range_genPolygonal_six`,
  `PaperLib.Nat.range_genPolygonal_six_eq_image_polygonalNumber_three`:
  value-set characterizations for ordinary and generalized triangular, square, and hexagonal
  numbers.
- `PaperLib.Nat.mixedPolygonalSum`, `PaperLib.Nat.mixedPolygonalSum_def`,
  `PaperLib.Nat.mixedPolygonalSum_zero`, `PaperLib.Nat.mixedPolygonalSum_const`,
  `PaperLib.Nat.mixedPolygonalSum_fin_three`, `PaperLib.Nat.mixedGenPolygonalSum`,
  `PaperLib.Nat.mixedGenPolygonalSum_def`, `PaperLib.Nat.mixedGenPolygonalSum_zero`,
  `PaperLib.Nat.mixedGenPolygonalSum_const`, `PaperLib.Nat.mixedGenPolygonalSum_fin_three`,
  `PaperLib.Nat.mixedGenPolygonalSum_nonneg`, `PaperLib.Nat.coe_mixedPolygonalSum`,
  `PaperLib.Nat.IsMixedPolygonalUniversal`, `PaperLib.Nat.isMixedPolygonalUniversal_def`,
  `PaperLib.Nat.isMixedPolygonalUniversal_iff`,
  `PaperLib.Nat.isMixedPolygonalUniversal_iff_surjective`,
  `PaperLib.Nat.isMixedPolygonalUniversal_fin_three_iff`,
  `PaperLib.Nat.IsMixedGenPolygonalUniversal`, `PaperLib.Nat.isMixedGenPolygonalUniversal_def`,
  `PaperLib.Nat.isMixedGenPolygonalUniversal_iff`,
  `PaperLib.Nat.isMixedGenPolygonalUniversal_const_iff`,
  `PaperLib.Nat.isMixedGenPolygonalUniversal_fin_three_iff`,
  `PaperLib.Nat.isMixedGenPolygonalUniversal_iff_range_natCast_subset`,
  `PaperLib.Nat.range_mixedGenPolygonalSum_eq_of_isMixedGenPolygonalUniversal`,
  `PaperLib.Nat.IsMixedPolygonalUniversal.isMixedGenPolygonalUniversal`,
  `PaperLib.Nat.exists_isMixedPolygonalUniversal`,
  `PaperLib.Nat.exists_not_isMixedPolygonalUniversal`,
  `PaperLib.Nat.exists_isMixedGenPolygonalUniversal`,
  `PaperLib.Nat.exists_not_isMixedGenPolygonalUniversal`:
  mixed weighted ordinary and generalized polygonal sums, their universality predicates,
  constant-order and three-term characterizations, range characterizations, ordinary-to-generalized
  implication, and non-vacuity and non-tautology witnesses.

## References

* M. B. Nathanson, *Additive Number Theory*, Graduate Texts in Mathematics **164**, Springer,
  1996, `doi:10.1007/978-1-4757-3845-2`.
* E. Grosswald, *Representations of Integers as Sums of Squares*, Springer, 1985,
  `doi:10.1007/978-1-4613-8566-0`.
* R. K. Guy, *Every Number is Expressible as the Sum of How Many Polygonal Numbers?*, Amer. Math.
  Monthly **101** (1994), no. 2, 169–172, `doi:10.1080/00029890.1994.11996925`.
* R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004,
  `doi:10.1007/978-0-387-26677-0`.
* M. Bhargava, *On the Conway-Schneeberger fifteen theorem*, in *Quadratic Forms and Their
  Applications*, Contemp. Math. **272**, Amer. Math. Soc., 2000,
  `doi:10.1090/conm/272/04395`.
-/

public section

section RationalAndSquareCompletion

namespace PaperLib.Int

/-- An integer $w$ is coprime to $6$ if and only if $w$ is odd and not divisible by $3$. -/
theorem isCoprime_six_iff (w : ℤ) : IsCoprime w 6 ↔ Odd w ∧ ¬ (3 : ℤ) ∣ w := by
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨?_, ?_⟩
    · rcases _root_.Int.even_or_odd w with ⟨k, rfl⟩ | hodd
      · have h2 : (2 : ℤ) ∣ a * (k + k) + b * 6 := ⟨a * k + 3 * b, by ring⟩
        rw [hab] at h2
        omega
      · exact hodd
    · rintro ⟨k, rfl⟩
      have h3 : (3 : ℤ) ∣ a * (3 * k) + b * 6 := ⟨a * k + 2 * b, by ring⟩
      rw [hab] at h3
      omega
  · rintro ⟨hodd, hw3⟩
    have h2 : w % 2 = 1 := _root_.Int.odd_iff.mp hodd
    have h3 : w % 3 ≠ 0 := fun h0 ↦ hw3 (_root_.Int.dvd_of_emod_eq_zero h0)
    have h6 : w % 6 = 1 ∨ w % 6 = 5 := by omega
    rcases h6 with h1 | h5
    · exact ⟨1, -(w / 6), by omega⟩
    · exact ⟨-1, w / 6 + 1, by omega⟩

end PaperLib.Int

namespace PaperLib.Nat

/-- Rational formula for generalized $m$-gonal numbers:
$p_m(x) = (m - 2)\frac{x(x - 1)}{2} + x$ in $\mathbb{Q}$. -/
theorem ratCast_genPolygonal (m : ℕ) (x : ℤ) :
    (genPolygonal m x : ℚ) = ((m : ℚ) - 2) * ((x : ℚ) * ((x : ℚ) - 1) / 2) + (x : ℚ) := by
  have h : (2 : ℚ) * (genPolygonal m x : ℚ) =
      ((m : ℚ) - 2) * (x : ℚ) ^ 2 - ((m : ℚ) - 4) * (x : ℚ) := by
    exact_mod_cast two_mul_genPolygonal m x
  linear_combination h / 2

/-- Rational formula for ordinary $m$-gonal numbers with $m \ge 2$:
$p_m(n) = (m - 2)\frac{n(n - 1)}{2} + n$ in $\mathbb{Q}$. -/
theorem ratCast_polygonalNumber {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (polygonalNumber m n : ℚ) = ((m : ℚ) - 2) * ((n : ℚ) * ((n : ℚ) - 1) / 2) + (n : ℚ) := by
  have h := congrArg (_root_.Int.cast : ℤ → ℚ) (coe_polygonalNumber hm n)
  rw [_root_.Int.cast_natCast, ratCast_genPolygonal, _root_.Int.cast_natCast] at h
  exact h

/-- Generalized $m$-gonal numbers are everywhere nonnegative on $\mathbb{Z}$ if and only if
$m \ge 3$. -/
theorem forall_genPolygonal_nonneg_iff (m : ℕ) :
    (∀ x : ℤ, 0 ≤ genPolygonal m x) ↔ 3 ≤ m := by
  refine ⟨fun h ↦ ?_, fun hm x ↦ genPolygonal_nonneg hm x⟩
  have hneg := h (-1)
  rw [genPolygonal_neg_one] at hneg
  omega

/-- For $m \ge 4$ and every $n \in \mathbb{N}$, the ordinary $m$-gonal number satisfies
$n^2 \le p_m(n)$. -/
theorem sq_le_polygonalNumber {m : ℕ} (hm : 4 ≤ m) (n : ℕ) : n ^ 2 ≤ polygonalNumber m n := by
  have h2 := two_mul_genPolygonal m (n : ℤ)
  rw [← coe_polygonalNumber (by omega : 2 ≤ m) n] at h2
  have hm4 : (0 : ℤ) ≤ (m : ℤ) - 4 := by omega
  have hnn : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
    cases n with
    | zero => simp
    | succ k => push_cast; nlinarith
  have hprod : (0 : ℤ) ≤ ((m : ℤ) - 4) * ((n : ℤ) * ((n : ℤ) - 1)) := mul_nonneg hm4 hnn
  have hint : (n : ℤ) ^ 2 ≤ (polygonalNumber m n : ℤ) := by nlinarith
  exact_mod_cast hint

/-- Universal square-completion identity for generalized $m$-gonal numbers:
$8(m - 2) p_m(x) + (m - 4)^2 = (2(m - 2)x - (m - 4))^2$. -/
theorem eight_mul_sub_two_mul_genPolygonal_add_sq (m : ℕ) (x : ℤ) :
    8 * ((m : ℤ) - 2) * genPolygonal m x + ((m : ℤ) - 4) ^ 2 =
      (2 * ((m : ℤ) - 2) * x - ((m : ℤ) - 4)) ^ 2 := by
  have h := two_mul_genPolygonal m x
  linear_combination 4 * ((m : ℤ) - 2) * h

/-- An integer square $w^2$ has the form $(6x - 1)^2$ for some $x \in \mathbb{Z}$ if and only if
$w$ is coprime to $6$. -/
theorem exists_six_mul_sub_one_sq_eq_iff (w : ℤ) :
    (∃ x : ℤ, (6 * x - 1) ^ 2 = w ^ 2) ↔ IsCoprime w 6 := by
  constructor
  · rintro ⟨x, hx⟩
    have hcases : 6 * x - 1 = w ∨ 6 * x - 1 = -w := by
      have hmul : (6 * x - 1 - w) * (6 * x - 1 + w) = 0 := by linarith
      rcases _root_.Int.mul_eq_zero.mp hmul with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hcases with h | h
    · exact ⟨-1, x, by linarith⟩
    · exact ⟨1, x, by linarith⟩
  · intro hcop
    obtain ⟨hodd, hw3⟩ := (Int.isCoprime_six_iff w).mp hcop
    have h2 : w % 2 = 1 := _root_.Int.odd_iff.mp hodd
    have h3 : w % 3 ≠ 0 := fun h0 ↦ hw3 (_root_.Int.dvd_of_emod_eq_zero h0)
    have h6 : w % 6 = 1 ∨ w % 6 = 5 := by omega
    rcases h6 with h1 | h5
    · refine ⟨-(w / 6), ?_⟩
      have hlin : 6 * (-(w / 6)) - 1 = -w := by omega
      rw [hlin, neg_sq]
    · refine ⟨w / 6 + 1, ?_⟩
      have hlin : 6 * (w / 6 + 1) - 1 = w := by omega
      rw [hlin]

/-- Closed form $p_7(x) = \frac{5x^2 - 3x}{2}$ for generalized heptagonal numbers. -/
theorem genPolygonal_seven_eq (x : ℤ) : genPolygonal 7 x = (5 * x ^ 2 - 3 * x) / 2 := by
  rw [genPolygonal_def]
  congr 1

/-- Square-completion identity $40 p_7(x) + 9 = (10x - 3)^2$ for generalized heptagonal numbers. -/
theorem forty_mul_genPolygonal_seven_add_nine (x : ℤ) :
    40 * genPolygonal 7 x + 9 = (10 * x - 3) ^ 2 := by
  have h := eight_mul_sub_two_mul_genPolygonal_add_sq 7 x
  norm_num at h
  exact h

/-- If $z \equiv 3$ or $7 \pmod{10}$, then $z^2 = (10w - 3)^2$ for some $w \in \mathbb{Z}$. -/
theorem exists_ten_mul_sub_three_sq_eq_of_emod_ten {z : ℤ} (hz : z % 10 = 3 ∨ z % 10 = 7) :
    ∃ w : ℤ, (10 * w - 3) ^ 2 = z ^ 2 := by
  rcases hz with h3 | h7
  · refine ⟨-(z / 10), ?_⟩
    have hlin : 10 * (-(z / 10)) - 3 = -z := by omega
    rw [hlin, neg_sq]
  · refine ⟨z / 10 + 1, ?_⟩
    have hlin : 10 * (z / 10 + 1) - 3 = z := by omega
    rw [hlin]

/-- Closed form $p_{11}(x) = \frac{9x^2 - 7x}{2}$ for generalized hendecagonal numbers. -/
theorem genPolygonal_eleven_eq (x : ℤ) : genPolygonal 11 x = (9 * x ^ 2 - 7 * x) / 2 := by
  rw [genPolygonal_def]
  congr 1

/-- Square-completion identity $72 p_{11}(x) + 49 = (18x - 7)^2$ for generalized hendecagonal
numbers. -/
theorem seventy_two_mul_genPolygonal_eleven_add_forty_nine (x : ℤ) :
    72 * genPolygonal 11 x + 49 = (18 * x - 7) ^ 2 := by
  have h := eight_mul_sub_two_mul_genPolygonal_add_sq 11 x
  norm_num at h
  exact h

/-- If $w$ is odd and $w \equiv 2$ or $7 \pmod{9}$, then $w^2 = (18z - 7)^2$ for some
$z \in \mathbb{Z}$. -/
theorem exists_eighteen_mul_sub_seven_sq_eq_of_odd_of_emod_nine {w : ℤ} (hodd : Odd w)
    (hw9 : w % 9 = 2 ∨ w % 9 = 7) : ∃ z : ℤ, (18 * z - 7) ^ 2 = w ^ 2 := by
  have h2 : w % 2 = 1 := _root_.Int.odd_iff.mp hodd
  rcases hw9 with h92 | h97
  · refine ⟨w / 18 + 1, ?_⟩
    have hlin : 18 * (w / 18 + 1) - 7 = w := by omega
    rw [hlin]
  · refine ⟨-(w / 18), ?_⟩
    have hlin : 18 * (-(w / 18)) - 7 = -w := by omega
    rw [hlin, neg_sq]

end PaperLib.Nat

end RationalAndSquareCompletion

section RangeIdentifications

namespace PaperLib.Nat

/-- The range of ordinary triangular numbers equals the range of $n \mapsto n(n + 1)/2$. -/
theorem range_polygonalNumber_three :
    Set.range (polygonalNumber 3) = Set.range (fun n : ℕ ↦ n * (n + 1) / 2) := by
  congr 1
  funext n
  exact polygonalNumber_three_left n

/-- Every generalized triangular number equals an ordinary triangular number. -/
theorem exists_polygonalNumber_three_eq_genPolygonal_three (x : ℤ) :
    ∃ n : ℕ, (polygonalNumber 3 n : ℤ) = genPolygonal 3 x := by
  rcases le_or_gt 0 x with hx | hx
  · refine ⟨x.toNat, ?_⟩
    rw [coe_polygonalNumber (by decide : 2 ≤ 3), _root_.Int.toNat_of_nonneg hx]
  · refine ⟨(-x - 1).toNat, ?_⟩
    rw [coe_polygonalNumber (by decide : 2 ≤ 3), _root_.Int.toNat_of_nonneg (by omega)]
    have h1 := two_mul_genPolygonal 3 (-x - 1)
    have h2 := two_mul_genPolygonal 3 x
    push_cast at h1 h2
    linarith

/-- The range of generalized triangular numbers coincides with the $\mathbb{Z}$-cast image of the
ordinary triangular numbers. -/
theorem range_genPolygonal_three :
    Set.range (genPolygonal 3) = _root_.Nat.cast '' Set.range (polygonalNumber 3) := by
  ext k
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := exists_polygonalNumber_three_eq_genPolygonal_three x
    exact ⟨polygonalNumber 3 n, ⟨n, rfl⟩, hn⟩
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨(n : ℤ), (coe_polygonalNumber (by decide : 2 ≤ 3) n).symm⟩

/-- A natural number belongs to the range of ordinary $4$-gonal numbers if and only if it is a
square. -/
theorem mem_range_polygonalNumber_four_iff (n : ℕ) :
    n ∈ Set.range (polygonalNumber 4) ↔ IsSquare n := by
  simp only [Set.mem_range, polygonalNumber_four_left, IsSquare, sq]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

/-- An integer belongs to the range of generalized $4$-gonal numbers if and only if it is a
square. -/
theorem mem_range_genPolygonal_four_iff (k : ℤ) :
    k ∈ Set.range (genPolygonal 4) ↔ IsSquare k := by
  simp only [Set.mem_range, genPolygonal_four_eq, IsSquare, sq]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩⟩

/-- The range of generalized $4$-gonal numbers coincides with the $\mathbb{Z}$-cast image of the
ordinary $4$-gonal numbers. -/
theorem range_genPolygonal_four :
    Set.range (genPolygonal 4) = _root_.Nat.cast '' Set.range (polygonalNumber 4) := by
  ext k
  simp only [Set.mem_range, Set.mem_image, polygonalNumber_four_left, genPolygonal_four_eq]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x.natAbs ^ 2, ⟨x.natAbs, rfl⟩, ?_⟩
    rw [_root_.Nat.cast_pow]
    exact _root_.Int.natAbs_sq x
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨(n : ℤ), by push_cast; rfl⟩

/-- The set of generalized hexagonal numbers equals the set of generalized triangular numbers. -/
theorem range_genPolygonal_six :
    Set.range (genPolygonal 6) = Set.range (genPolygonal 3) := by
  ext k
  simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact exists_genPolygonal_three_eq_genPolygonal_six x
  · rintro ⟨t, rfl⟩
    exact exists_genPolygonal_six_eq_genPolygonal_three t

/-- The set of generalized hexagonal numbers coincides with the $\mathbb{Z}$-cast image of the
ordinary triangular numbers. -/
theorem range_genPolygonal_six_eq_image_polygonalNumber_three :
    Set.range (genPolygonal 6) = _root_.Nat.cast '' Set.range (polygonalNumber 3) := by
  rw [range_genPolygonal_six, range_genPolygonal_three]

end PaperLib.Nat

end RangeIdentifications

section MixedPolygonalSums

namespace PaperLib.Nat

/-- Mixed weighted sum $\sum_{j=0}^{\ell-1} a_j p_{m_j}(x_j)$ of ordinary polygonal numbers with
order vector $m : \mathrm{Fin}\,\ell \to \mathbb{N}$ and weight vector
$a : \mathrm{Fin}\,\ell \to \mathbb{N}$. -/
@[expose] def mixedPolygonalSum {ℓ : ℕ} (m a : Fin ℓ → ℕ) (x : Fin ℓ → ℕ) : ℕ :=
  ∑ j : Fin ℓ, a j * polygonalNumber (m j) (x j)

/-- Defining formula for `PaperLib.Nat.mixedPolygonalSum`. -/
theorem mixedPolygonalSum_def {ℓ : ℕ} (m a : Fin ℓ → ℕ) (x : Fin ℓ → ℕ) :
    mixedPolygonalSum m a x = ∑ j : Fin ℓ, a j * polygonalNumber (m j) (x j) := rfl

/-- Evaluating any mixed ordinary polygonal sum at $x = 0$ gives $0$. -/
@[simp, grind =]
theorem mixedPolygonalSum_zero {ℓ : ℕ} (m a : Fin ℓ → ℕ) :
    mixedPolygonalSum m a 0 = 0 := by
  simp [mixedPolygonalSum_def]

/-- A mixed ordinary polygonal sum with constant side count $k$ simplifies to the weighted sum of
ordinary $k$-gonal numbers. -/
theorem mixedPolygonalSum_const {ℓ : ℕ} (k : ℕ) (a : Fin ℓ → ℕ) (x : Fin ℓ → ℕ) :
    mixedPolygonalSum (Function.const _ k) a x =
      ∑ j : Fin ℓ, a j * polygonalNumber k (x j) := rfl

/-- Three-term expansion of `PaperLib.Nat.mixedPolygonalSum`. -/
theorem mixedPolygonalSum_fin_three (i j k a b c x y z : ℕ) :
    mixedPolygonalSum ![i, j, k] ![a, b, c] ![x, y, z] =
      a * polygonalNumber i x + b * polygonalNumber j y + c * polygonalNumber k z := by
  rw [mixedPolygonalSum_def, Fin.sum_univ_three]
  rfl

/-- Mixed weighted sum $\sum_{j=0}^{\ell-1} a_j p_{m_j}(x_j)$ of generalized polygonal numbers
with order vector $m : \mathrm{Fin}\,\ell \to \mathbb{N}$ and weight vector
$a : \mathrm{Fin}\,\ell \to \mathbb{N}$. -/
@[expose] def mixedGenPolygonalSum {ℓ : ℕ} (m a : Fin ℓ → ℕ) (x : Fin ℓ → ℤ) : ℤ :=
  ∑ j : Fin ℓ, (a j : ℤ) * genPolygonal (m j) (x j)

/-- Defining formula for `PaperLib.Nat.mixedGenPolygonalSum`. -/
theorem mixedGenPolygonalSum_def {ℓ : ℕ} (m a : Fin ℓ → ℕ) (x : Fin ℓ → ℤ) :
    mixedGenPolygonalSum m a x = ∑ j : Fin ℓ, (a j : ℤ) * genPolygonal (m j) (x j) := rfl

/-- Evaluating any mixed generalized polygonal sum at $x = 0$ gives $0$. -/
@[simp, grind =]
theorem mixedGenPolygonalSum_zero {ℓ : ℕ} (m a : Fin ℓ → ℕ) :
    mixedGenPolygonalSum m a 0 = 0 := by
  simp [mixedGenPolygonalSum_def]

/-- A mixed generalized polygonal sum with constant side count $k$ equals
`PaperLib.Nat.weightedPolygonalSum k a x`. -/
theorem mixedGenPolygonalSum_const {ℓ : ℕ} (k : ℕ) (a : Fin ℓ → ℕ) (x : Fin ℓ → ℤ) :
    mixedGenPolygonalSum (Function.const _ k) a x = weightedPolygonalSum k a x := rfl

/-- Three-term expansion of `PaperLib.Nat.mixedGenPolygonalSum`. -/
theorem mixedGenPolygonalSum_fin_three (i j k a b c : ℕ) (x y z : ℤ) :
    mixedGenPolygonalSum ![i, j, k] ![a, b, c] ![x, y, z] =
      (a : ℤ) * genPolygonal i x + (b : ℤ) * genPolygonal j y + (c : ℤ) * genPolygonal k z := by
  rw [mixedGenPolygonalSum_def, Fin.sum_univ_three]
  rfl

/-- Every mixed generalized polygonal sum whose side counts satisfy $m_j \ge 3$ is nonnegative. -/
theorem mixedGenPolygonalSum_nonneg {ℓ : ℕ} {m : Fin ℓ → ℕ} (hm : ∀ j, 3 ≤ m j)
    (a : Fin ℓ → ℕ) (x : Fin ℓ → ℤ) : 0 ≤ mixedGenPolygonalSum m a x := by
  rw [mixedGenPolygonalSum_def]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (_root_.Nat.cast_nonneg _) (genPolygonal_nonneg (hm j) _)

/-- When every side count satisfies $m_j \ge 2$, the $\mathbb{Z}$-cast of a mixed ordinary
polygonal sum equals the corresponding mixed generalized polygonal sum. -/
theorem coe_mixedPolygonalSum {ℓ : ℕ} {m : Fin ℓ → ℕ} (hm : ∀ j, 2 ≤ m j)
    (a : Fin ℓ → ℕ) (x : Fin ℓ → ℕ) :
    (mixedPolygonalSum m a x : ℤ) = mixedGenPolygonalSum m a (fun j ↦ (x j : ℤ)) := by
  rw [mixedPolygonalSum_def, mixedGenPolygonalSum_def, _root_.Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [_root_.Nat.cast_mul, coe_polygonalNumber (hm j)]

/-- A mixed weighted ordinary polygonal sum with side counts $m$ and weights $a$ is universal if
every natural number $n \in \mathbb{N}$ is represented by `PaperLib.Nat.mixedPolygonalSum m a`. -/
@[expose] def IsMixedPolygonalUniversal {ℓ : ℕ} (m a : Fin ℓ → ℕ) : Prop :=
  ∀ n : ℕ, ∃ x : Fin ℓ → ℕ, mixedPolygonalSum m a x = n

/-- Defining formula for `PaperLib.Nat.IsMixedPolygonalUniversal`. -/
theorem isMixedPolygonalUniversal_def {ℓ : ℕ} (m a : Fin ℓ → ℕ) :
    IsMixedPolygonalUniversal m a = (∀ n : ℕ, ∃ x : Fin ℓ → ℕ, mixedPolygonalSum m a x = n) := rfl

/-- Unfolding characterization of `PaperLib.Nat.IsMixedPolygonalUniversal`. -/
@[grind =]
theorem isMixedPolygonalUniversal_iff {ℓ : ℕ} (m a : Fin ℓ → ℕ) :
    IsMixedPolygonalUniversal m a ↔ ∀ n : ℕ, ∃ x : Fin ℓ → ℕ, mixedPolygonalSum m a x = n :=
  Iff.rfl

/-- Mixed ordinary polygonal universality is equivalent to surjectivity of
`PaperLib.Nat.mixedPolygonalSum m a`. -/
theorem isMixedPolygonalUniversal_iff_surjective {ℓ : ℕ} (m a : Fin ℓ → ℕ) :
    IsMixedPolygonalUniversal m a ↔ Function.Surjective (mixedPolygonalSum m a) := Iff.rfl

/-- Three-term characterization of mixed ordinary polygonal universality. -/
theorem isMixedPolygonalUniversal_fin_three_iff (i j k a b c : ℕ) :
    IsMixedPolygonalUniversal ![i, j, k] ![a, b, c] ↔
      ∀ n : ℕ, ∃ x y z : ℕ,
        a * polygonalNumber i x + b * polygonalNumber j y + c * polygonalNumber k z = n := by
  rw [isMixedPolygonalUniversal_iff]
  constructor
  · intro hu n
    obtain ⟨v, hv⟩ := hu n
    refine ⟨v 0, v 1, v 2, ?_⟩
    rw [mixedPolygonalSum_def, Fin.sum_univ_three] at hv
    exact hv
  · intro h n
    obtain ⟨x, y, z, hxyz⟩ := h n
    exact ⟨![x, y, z], by rw [mixedPolygonalSum_fin_three, hxyz]⟩

/-- A mixed weighted generalized polygonal sum with side counts $m$ and weights $a$ is universal
if every natural number $n \in \mathbb{N}$ is represented as $(n : \mathbb{Z})$ by
`PaperLib.Nat.mixedGenPolygonalSum m a`. -/
@[expose] def IsMixedGenPolygonalUniversal {ℓ : ℕ} (m a : Fin ℓ → ℕ) : Prop :=
  ∀ n : ℕ, ∃ x : Fin ℓ → ℤ, mixedGenPolygonalSum m a x = (n : ℤ)

/-- Defining formula for `PaperLib.Nat.IsMixedGenPolygonalUniversal`. -/
theorem isMixedGenPolygonalUniversal_def {ℓ : ℕ} (m a : Fin ℓ → ℕ) :
    IsMixedGenPolygonalUniversal m a =
      (∀ n : ℕ, ∃ x : Fin ℓ → ℤ, mixedGenPolygonalSum m a x = (n : ℤ)) := rfl

/-- Unfolding characterization of `PaperLib.Nat.IsMixedGenPolygonalUniversal`. -/
@[grind =]
theorem isMixedGenPolygonalUniversal_iff {ℓ : ℕ} (m a : Fin ℓ → ℕ) :
    IsMixedGenPolygonalUniversal m a ↔
      ∀ n : ℕ, ∃ x : Fin ℓ → ℤ, mixedGenPolygonalSum m a x = (n : ℤ) := Iff.rfl

/-- Mixed generalized polygonal universality with constant side count $k$ is equivalent to
`PaperLib.Nat.IsPolygonalUniversal k a`. -/
theorem isMixedGenPolygonalUniversal_const_iff {ℓ : ℕ} (k : ℕ) (a : Fin ℓ → ℕ) :
    IsMixedGenPolygonalUniversal (Function.const _ k) a ↔ IsPolygonalUniversal k a := by
  rw [isMixedGenPolygonalUniversal_iff, isPolygonalUniversal_iff_forall_nat]
  simp only [isPolygonalRepresented_iff, mixedGenPolygonalSum_const]

/-- Three-term characterization of mixed generalized polygonal universality. -/
theorem isMixedGenPolygonalUniversal_fin_three_iff (i j k a b c : ℕ) :
    IsMixedGenPolygonalUniversal ![i, j, k] ![a, b, c] ↔
      ∀ n : ℕ, ∃ x y z : ℤ,
        (a : ℤ) * genPolygonal i x + (b : ℤ) * genPolygonal j y + (c : ℤ) * genPolygonal k z =
          (n : ℤ) := by
  rw [isMixedGenPolygonalUniversal_iff]
  constructor
  · intro hu n
    obtain ⟨v, hv⟩ := hu n
    refine ⟨v 0, v 1, v 2, ?_⟩
    rw [mixedGenPolygonalSum_def, Fin.sum_univ_three] at hv
    exact hv
  · intro h n
    obtain ⟨x, y, z, hxyz⟩ := h n
    exact ⟨![x, y, z], by rw [mixedGenPolygonalSum_fin_three, hxyz]⟩

/-- Mixed generalized polygonal universality is equivalent to the range of
`PaperLib.Nat.mixedGenPolygonalSum m a` containing the image of `Nat.cast : ℕ → ℤ`. -/
theorem isMixedGenPolygonalUniversal_iff_range_natCast_subset {ℓ : ℕ} (m a : Fin ℓ → ℕ) :
    IsMixedGenPolygonalUniversal m a ↔
      Set.range (_root_.Nat.cast : ℕ → ℤ) ⊆ Set.range (mixedGenPolygonalSum m a) := by
  simp only [isMixedGenPolygonalUniversal_iff, Set.range_subset_iff, Set.mem_range]

/-- When every side count satisfies $m_j \ge 3$, universality of a mixed generalized polygonal sum
identifies its range exactly with the image of `Nat.cast : ℕ → ℤ`. -/
theorem range_mixedGenPolygonalSum_eq_of_isMixedGenPolygonalUniversal {ℓ : ℕ} {m a : Fin ℓ → ℕ}
    (hm : ∀ j, 3 ≤ m j) (hu : IsMixedGenPolygonalUniversal m a) :
    Set.range (mixedGenPolygonalSum m a) = Set.range (_root_.Nat.cast : ℕ → ℤ) := by
  refine Set.Subset.antisymm ?_ ((isMixedGenPolygonalUniversal_iff_range_natCast_subset m a).mp hu)
  rintro _ ⟨x, rfl⟩
  refine ⟨(mixedGenPolygonalSum m a x).toNat, ?_⟩
  exact _root_.Int.toNat_of_nonneg (mixedGenPolygonalSum_nonneg hm a x)

/-- Ordinary mixed polygonal universality implies generalized mixed polygonal universality whenever
all side counts satisfy $m_j \ge 2$. -/
theorem IsMixedPolygonalUniversal.isMixedGenPolygonalUniversal {ℓ : ℕ} {m a : Fin ℓ → ℕ}
    (hm : ∀ j, 2 ≤ m j) (hu : IsMixedPolygonalUniversal m a) :
    IsMixedGenPolygonalUniversal m a := by
  intro n
  obtain ⟨x, hx⟩ := hu n
  refine ⟨fun j ↦ (x j : ℤ), ?_⟩
  rw [← coe_mixedPolygonalSum hm a x, hx]

private lemma not_isMixedGenPolygonalUniversal_five_one :
    ¬ IsMixedGenPolygonalUniversal (Function.const (Fin 1) 5) (1 : Fin 1 → ℕ) := by
  intro hu
  obtain ⟨x, hx⟩ := hu 3
  rw [mixedGenPolygonalSum_def, Fin.sum_univ_one] at hx
  simp only [Function.const_apply, Pi.one_apply, _root_.Nat.cast_one, one_mul] at hx
  have h2 := two_mul_genPolygonal 5 (x 0)
  rw [hx] at h2
  push_cast at h2
  have hlo : -2 ≤ x 0 := by by_contra h; nlinarith
  have hhi : x 0 ≤ 2 := by by_contra h; nlinarith
  interval_cases x 0 <;> norm_num at h2

/-- Non-vacuity witness: by Gauss's triangular number theorem, three ordinary triangular numbers
form a universal mixed ordinary polygonal sum. -/
theorem exists_isMixedPolygonalUniversal :
    ∃ (ℓ : ℕ) (m a : Fin ℓ → ℕ), IsMixedPolygonalUniversal m a := by
  refine ⟨3, ![3, 3, 3], ![1, 1, 1], (isMixedPolygonalUniversal_fin_three_iff 3 3 3 1 1 1).mpr ?_⟩
  intro n
  obtain ⟨x, y, z, h⟩ := exists_sum_three_polygonalNumber_three n
  exact ⟨x, y, z, by simpa using h⟩

/-- Non-tautology witness: a single ordinary pentagonal number is not universal (it omits $3$). -/
theorem exists_not_isMixedPolygonalUniversal :
    ∃ (ℓ : ℕ) (m a : Fin ℓ → ℕ), ¬ IsMixedPolygonalUniversal m a :=
  ⟨1, Function.const _ 5, 1,
    fun hu ↦ not_isMixedGenPolygonalUniversal_five_one
      (hu.isMixedGenPolygonalUniversal fun _ ↦ (by decide : 2 ≤ 5))⟩

/-- Non-vacuity witness: by Guy's generalized pentagonal theorem, three generalized pentagonal
numbers form a universal mixed generalized polygonal sum. -/
theorem exists_isMixedGenPolygonalUniversal :
    ∃ (ℓ : ℕ) (m a : Fin ℓ → ℕ), IsMixedGenPolygonalUniversal m a :=
  ⟨3, Function.const _ 5, 1,
    (isMixedGenPolygonalUniversal_const_iff 5 1).mpr isPolygonalUniversal_five_three⟩

/-- Non-tautology witness: a single generalized pentagonal number is not universal (it omits
$3$). -/
theorem exists_not_isMixedGenPolygonalUniversal :
    ∃ (ℓ : ℕ) (m a : Fin ℓ → ℕ), ¬ IsMixedGenPolygonalUniversal m a :=
  ⟨1, Function.const _ 5, 1, not_isMixedGenPolygonalUniversal_five_one⟩

end PaperLib.Nat

end MixedPolygonalSums
