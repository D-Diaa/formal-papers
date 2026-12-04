module

public import PaperLib.NumberTheory.Additive.PolygonalNumber.Defs
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.ZeroSum

import PaperLib.NumberTheory.QuadraticForm.TernaryDiagonal.Dickson
import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre
import Mathlib.NumberTheory.SumFourSquares

/-!
# Classical Polygonal Universality for Small Sides and the $A_4$ Quaternary Form

This module establishes the sharp unweighted universality thresholds for generalized $m$-gonal
numbers in the classical range $m \in \{3, 4, 5, 6, 8\}$ — namely Gauss's three-triangular theorem,
Lagrange's four-square theorem, Guy's three-pentagonal and three-hexagonal theorems, and Sun's
four-octagonal theorem, each paired with its smallest non-representable witness proving optimality —
and develops the positive-definite quaternary quadratic form $Q_{A_4}$ together with its root
lattice model `TauCeti.IntegralLattice.typeARootLattice 4` and `zeroSumLattice 4`, proving
universality over $\mathbb{N}$ via Dickson's exceptional set for $x^2 + y^2 + 2z^2$ and identifying
its full lattice isometry group with $\{\pm 1\} \times S_5$ of order $240$.

## Main declarations

- `PaperLib.Nat.exists_sum_three_polygonalNumber_three`,
  `PaperLib.Nat.isPolygonalUniversal_three_three`,
  `PaperLib.Nat.not_isPolygonalRepresented_three_two_five`,
  `PaperLib.Nat.not_isPolygonalUniversal_three_two`:
  Gauss's three-triangular theorem and optimality of $\ell = 3$ (omitting $5$ for $\ell = 2$).
- `PaperLib.Nat.isPolygonalUniversal_four_four`,
  `PaperLib.Nat.not_isPolygonalRepresented_four_three_seven`,
  `PaperLib.Nat.not_isPolygonalUniversal_four_three`:
  Lagrange's four-square theorem and optimality of $\ell = 4$ (omitting $7$ for $\ell = 3$).
- `PaperLib.Nat.isPolygonalUniversal_five_three`,
  `PaperLib.Nat.not_isPolygonalRepresented_five_two_eleven`,
  `PaperLib.Nat.not_isPolygonalUniversal_five_two`:
  Guy's generalized pentagonal universality for $\ell = 3$ and optimality (omitting $11$).
- `PaperLib.Nat.isPolygonalUniversal_six_three`,
  `PaperLib.Nat.not_isPolygonalRepresented_six_two_five`,
  `PaperLib.Nat.not_isPolygonalUniversal_six_two`:
  Guy's generalized hexagonal universality for $\ell = 3$ and optimality (omitting $5$).
- `PaperLib.Nat.isPolygonalUniversal_eight_four`,
  `PaperLib.Nat.not_isPolygonalRepresented_eight_three_four`,
  `PaperLib.Nat.not_isPolygonalUniversal_eight_three`:
  Sun's generalized octagonal universality for $\ell = 4$ and optimality (omitting $4$).
- `PaperLib.Int.a4QuadForm`, `PaperLib.Int.a4QuadForm_def`, `PaperLib.Int.a4QuadForm_zero`,
  `PaperLib.Int.two_mul_a4QuadForm`, `PaperLib.Int.a4QuadForm_smul`,
  `PaperLib.Int.a4QuadForm_eq_cartan`, `PaperLib.Int.a4QuadForm_nonneg`,
  `PaperLib.Int.a4QuadForm_eq_zero_iff`, `PaperLib.Int.finite_a4QuadForm_eq`,
  `PaperLib.Int.exists_a4QuadForm_eq`:
  the $A_4$ quaternary quadratic form, its Cartan-coordinate identity, positive definiteness,
  shell finiteness, and universality over $\mathbb{N}$.
- `PaperLib.IntegralLattice.a4ToZeroSumEquiv`, `PaperLib.IntegralLattice.a4ToZeroSumEquiv_apply`,
  `PaperLib.IntegralLattice.norm_a4ToZeroSumEquiv`,
  `PaperLib.IntegralLattice.integralNorm_a4ToZeroSumEquiv`,
  `PaperLib.IntegralLattice.representationNumber_zeroSumLattice_four_pos`,
  `PaperLib.IntegralLattice.representationNumber_typeARootLattice_four_pos`,
  `PaperLib.IntegralLattice.isometryZeroSumLatticeFourMulEquiv`,
  `PaperLib.IntegralLattice.isometryTypeARootLatticeFourMulEquiv`,
  `PaperLib.IntegralLattice.isometryTypeARootLatticeFourMulEquiv_apply`,
  `PaperLib.IntegralLattice.card_isometry_zeroSumLattice_four`,
  `PaperLib.IntegralLattice.card_isometry_typeARootLattice_four`:
  the $\mathbb{Z}$-linear isomorphism $\mathbb{Z}^4 \simeq_{\mathbb{Z}} A_4$, positivity of every
  even-norm representation number of $A_4$, and the isometry group isomorphism
  $\mathrm{O}(A_4) \simeq \{\pm 1\} \times S_5$ of order $240$.

## References

* E. Grosswald, *Representations of Integers as Sums of Squares*, Springer, 1985,
  `doi:10.1007/978-1-4613-8566-0`.
* R. K. Guy, *Every Number is Expressible as the Sum of How Many Polygonal Numbers?*, Amer. Math.
  Monthly **101** (1994), no. 2, 169–172, `doi:10.1080/00029890.1994.11996925`.
* M. B. Nathanson, *Additive Number Theory*, Graduate Texts in Mathematics **164**, Springer,
  1996, `doi:10.1007/978-1-4757-3845-2`.
* M. Bhargava, *On the Conway-Schneeberger fifteen theorem*, in *Quadratic Forms and Their
  Applications*, Contemp. Math. **272**, Amer. Math. Soc., 2000, pp. 27–37,
  `doi:10.1090/conm/272/04395`.
* R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004,
  `doi:10.1007/978-0-387-26677-0`.
-/

public section

section ClassicalSmallSideUniversality

namespace PaperLib.Nat

open _root_.Nat

private lemma sq_emod_three_mem (u : ℤ) : u ^ 2 % 3 = 0 ∨ u ^ 2 % 3 = 1 := by
  rw [sq, Int.mul_emod]
  have h0 : 0 ≤ u % 3 := Int.emod_nonneg u (by decide)
  have h3 : u % 3 < 3 := Int.emod_lt_of_pos u (by decide)
  interval_cases u % 3 <;> decide

private lemma three_dvd_of_sq_emod_three_eq_zero {u : ℤ} (hu : u ^ 2 % 3 = 0) : (3 : ℤ) ∣ u := by
  apply Int.dvd_of_emod_eq_zero
  rw [sq, Int.mul_emod] at hu
  have h0 : 0 ≤ u % 3 := Int.emod_nonneg u (by decide)
  have h3 : u % 3 < 3 := Int.emod_lt_of_pos u (by decide)
  interval_cases u % 3 <;> simp at hu ⊢

private lemma sq_emod_three_eq_one_of_not_dvd {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) : u ^ 2 % 3 = 1 := by
  rcases sq_emod_three_mem u with h0 | h1
  · exact (hu (three_dvd_of_sq_emod_three_eq_zero h0)).elim
  · exact h1

private lemma not_dvd_three_of_sq_emod_three_eq_one {u : ℤ} (hu : u ^ 2 % 3 = 1) :
    ¬ (3 : ℤ) ∣ u := by
  rintro ⟨k, rfl⟩
  have h0 : (3 * k) ^ 2 = 3 * (3 * k ^ 2) := by ring
  omega

private lemma not_dvd_three_triple {a b c : ℤ} (hsum : (a ^ 2 + b ^ 2 + c ^ 2) % 3 = 0)
    (hnot : ¬ ((3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b ∧ (3 : ℤ) ∣ c)) :
    ¬ (3 : ℤ) ∣ a ∧ ¬ (3 : ℤ) ∣ b ∧ ¬ (3 : ℤ) ∣ c := by
  have ha3 := sq_emod_three_mem a
  have hb3 := sq_emod_three_mem b
  have hc3 := sq_emod_three_mem c
  have ha1 : a ^ 2 % 3 = 1 := by
    rcases ha3 with ha0 | ha1
    · exfalso
      exact hnot ⟨three_dvd_of_sq_emod_three_eq_zero ha0,
        three_dvd_of_sq_emod_three_eq_zero (by omega),
        three_dvd_of_sq_emod_three_eq_zero (by omega)⟩
    · exact ha1
  exact ⟨not_dvd_three_of_sq_emod_three_eq_one ha1,
    not_dvd_three_of_sq_emod_three_eq_one (by omega),
    not_dvd_three_of_sq_emod_three_eq_one (by omega)⟩

private lemma sq_emod_four_mem (u : ℤ) : u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1 := by
  rw [sq, Int.mul_emod]
  have h0 : 0 ≤ u % 4 := Int.emod_nonneg u (by decide)
  have h4 : u % 4 < 4 := Int.emod_lt_of_pos u (by decide)
  interval_cases u % 4 <;> decide

private lemma odd_of_sq_emod_four_eq_one {u : ℤ} (hu : u ^ 2 % 4 = 1) : Odd u := by
  rw [Int.odd_iff, show u % 2 = (u % 4) % 2 by omega]
  rw [sq, Int.mul_emod] at hu
  have h0 : 0 ≤ u % 4 := Int.emod_nonneg u (by decide)
  have h4 : u % 4 < 4 := Int.emod_lt_of_pos u (by decide)
  interval_cases u % 4 <;> simp at hu ⊢

private lemma dvd_three_of_two_mul_dvd {u : ℤ} (hu : (3 : ℤ) ∣ 2 * u) : (3 : ℤ) ∣ u :=
  Int.dvd_of_emod_eq_zero (by have := Int.emod_eq_zero_of_dvd hu; omega)

private lemma exists_sq_add_sq_add_sq_not_all_dvd_three {M : ℕ} (hM : 0 < M)
    (a b c : ℤ) (h : a ^ 2 + b ^ 2 + c ^ 2 = (M : ℤ)) :
    ∃ A B C : ℤ, ¬ ((3 : ℤ) ∣ A ∧ (3 : ℤ) ∣ B ∧ (3 : ℤ) ∣ C) ∧
      A ^ 2 + B ^ 2 + C ^ 2 = (M : ℤ) := by
  induction M using Nat.strong_induction_on generalizing a b c with
  | ind M ih =>
    by_cases hall : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b ∧ (3 : ℤ) ∣ c
    · rcases hall with ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩
      have h9 : 9 * (a' ^ 2 + b' ^ 2 + c' ^ 2) = (M : ℤ) := by linarith
      have hM9 : 9 ∣ M := by
        refine ⟨(a' ^ 2 + b' ^ 2 + c' ^ 2).toNat, ?_⟩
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
            · refine ⟨A, B, -C, fun hd ↦ hnot ⟨hA, hB, dvd_three_of_two_mul_dvd ?_⟩,
                by linear_combination hABC⟩
              convert _root_.dvd_sub hd h0 using 1; ring
            · refine ⟨A, -B, C, fun hd ↦ hB (dvd_three_of_two_mul_dvd ?_),
                by linear_combination hABC⟩
              convert _root_.dvd_sub hd h0 using 1; ring
          · refine ⟨-A, B, C, fun hd ↦ hA (dvd_three_of_two_mul_dvd ?_),
              by linear_combination hABC⟩
            convert _root_.dvd_sub h0 hd using 1; ring
      obtain ⟨A₁, B₁, C₁, hndvd, hsum₁⟩ := hsign
      refine ⟨A₁ + 2 * B₁ + 2 * C₁, 2 * A₁ + B₁ - 2 * C₁, 2 * A₁ - 2 * B₁ + C₁,
        fun hd ↦ hndvd ?_, by push_cast; linear_combination 9 * hsum₁⟩
      convert _root_.dvd_sub hd.1 (dvd_mul_right (3 : ℤ) (B₁ + C₁)) using 1; ring
    · exact ⟨a, b, c, hall, h⟩

/-- **Gauss's triangular number theorem**: every natural number $n \in \mathbb{N}$ is a sum of
three ordinary triangular numbers $p_3(x_1) + p_3(x_2) + p_3(x_3)$. -/
theorem exists_sum_three_polygonalNumber_three (n : ℕ) :
    ∃ x₁ x₂ x₃ : ℕ, polygonalNumber 3 x₁ + polygonalNumber 3 x₂ + polygonalNumber 3 x₃ = n := by
  obtain ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, hsum⟩ :=
    exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three n
  refine ⟨(y₁.natAbs - 1) / 2, (y₂.natAbs - 1) / 2, (y₃.natAbs - 1) / 2, ?_⟩
  have hodd_sq : ∀ {y : ℤ}, Odd y →
      8 * (polygonalNumber 3 ((y.natAbs - 1) / 2) : ℤ) + 1 = y ^ 2 := by
    intro y hy
    have hyabs : y.natAbs % 2 = 1 := by rcases hy with ⟨k, rfl⟩; omega
    rw [coe_polygonalNumber (by decide : 2 ≤ 3), eight_mul_genPolygonal_three_add_one]
    have h2 : 2 * (((y.natAbs - 1) / 2 : ℕ) : ℤ) + 1 = (y.natAbs : ℤ) := by omega
    rw [h2, Int.natAbs_sq]
  have h1 := hodd_sq hy₁
  have h2 := hodd_sq hy₂
  have h3 := hodd_sq hy₃
  exact_mod_cast (by push_cast; linarith :
    ((polygonalNumber 3 ((y₁.natAbs - 1) / 2) + polygonalNumber 3 ((y₂.natAbs - 1) / 2) +
      polygonalNumber 3 ((y₃.natAbs - 1) / 2) : ℕ) : ℤ) = (n : ℤ))

/-- Every positive integer (and every natural number) is a sum of three generalized triangular
numbers. -/
theorem isPolygonalUniversal_three_three : IsPolygonalUniversal 3 (1 : Fin 3 → ℕ) := by
  rw [isPolygonalUniversal_iff]
  intro n _
  obtain ⟨x₁, x₂, x₃, hx⟩ := exists_sum_three_polygonalNumber_three n
  rw [isPolygonalRepresented_iff]
  refine ⟨![(x₁ : ℤ), (x₂ : ℤ), (x₃ : ℤ)], ?_⟩
  rw [weightedPolygonalSum_one, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ← coe_polygonalNumber (by decide : 2 ≤ 3)]
  exact_mod_cast hx

private lemma genPolygonal_three_mem_of_le_five {t : ℤ} (ht : genPolygonal 3 t ≤ 5) :
    genPolygonal 3 t = 0 ∨ genPolygonal 3 t = 1 ∨ genPolygonal 3 t = 3 := by
  have h2 := two_mul_genPolygonal 3 t
  push_cast at h2
  have hlo : -3 ≤ t := by by_contra h; nlinarith
  have hhi : t ≤ 2 := by by_contra h; nlinarith
  interval_cases t <;> norm_num at h2 ⊢ <;> omega

/-- The integer $5$ is not a sum of two generalized triangular numbers. -/
theorem not_isPolygonalRepresented_three_two_five :
    ¬ IsPolygonalRepresented 3 (1 : Fin 2 → ℕ) 5 := by
  rw [isPolygonalRepresented_iff]
  rintro ⟨x, hx⟩
  rw [weightedPolygonalSum_one, Fin.sum_univ_two] at hx
  have h0 : 0 ≤ genPolygonal 3 (x 0) := genPolygonal_nonneg (by decide) (x 0)
  have h1 : 0 ≤ genPolygonal 3 (x 1) := genPolygonal_nonneg (by decide) (x 1)
  rcases genPolygonal_three_mem_of_le_five (t := x 0) (by linarith) with h | h | h <;>
    rcases genPolygonal_three_mem_of_le_five (t := x 1) (by linarith) with h' | h' | h' <;> omega

/-- Two generalized triangular numbers are not universal. -/
theorem not_isPolygonalUniversal_three_two : ¬ IsPolygonalUniversal 3 (1 : Fin 2 → ℕ) :=
  fun hu ↦ not_isPolygonalRepresented_three_two_five (hu 5 (by decide))

/-- **Lagrange's four-square theorem**: four unweighted generalized $4$-gonal numbers are
universal. -/
theorem isPolygonalUniversal_four_four : IsPolygonalUniversal 4 (1 : Fin 4 → ℕ) := by
  rw [isPolygonalUniversal_iff]
  intro n _
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  rw [isPolygonalRepresented_iff]
  refine ⟨![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)], ?_⟩
  rw [weightedPolygonalSum_one, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, genPolygonal_four_eq]
  exact_mod_cast h

/-- The integer $7$ is not a sum of three squares (generalized $4$-gonal numbers). -/
theorem not_isPolygonalRepresented_four_three_seven :
    ¬ IsPolygonalRepresented 4 (1 : Fin 3 → ℕ) 7 := by
  rw [isPolygonalRepresented_iff]
  rintro ⟨x, hx⟩
  rw [weightedPolygonalSum_one, Fin.sum_univ_three] at hx
  simp only [genPolygonal_four_eq] at hx
  exact isThreeSquareExceptional_seven.not_isSumThreeSquares
    ((isSumThreeSquares_iff_int 7).mpr ⟨x 0, x 1, x 2, hx⟩)

/-- Three generalized $4$-gonal numbers (squares) are not universal. -/
theorem not_isPolygonalUniversal_four_three : ¬ IsPolygonalUniversal 4 (1 : Fin 3 → ℕ) :=
  fun hu ↦ not_isPolygonalRepresented_four_three_seven (hu 7 (by decide))

/-- **Guy's generalized pentagonal theorem**: three unweighted generalized pentagonal numbers are
universal. -/
theorem isPolygonalUniversal_five_three : IsPolygonalUniversal 5 (1 : Fin 3 → ℕ) := by
  rw [isPolygonalUniversal_iff]
  intro n _
  obtain ⟨a, b, c, _, _, _, habc⟩ :=
    exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three (3 * n)
  have hM : a ^ 2 + b ^ 2 + c ^ 2 = ((24 * n + 3 : ℕ) : ℤ) := by push_cast at habc ⊢; linarith
  obtain ⟨A, B, C, hnot, hABC⟩ :=
    exists_sq_add_sq_add_sq_not_all_dvd_three (by omega : 0 < 24 * n + 3) a b c hM
  have hABC' : A ^ 2 + B ^ 2 + C ^ 2 = 24 * (n : ℤ) + 3 := by push_cast at hABC; linarith
  have hndvd := not_dvd_three_triple (by omega : (A ^ 2 + B ^ 2 + C ^ 2) % 3 = 0) hnot
  have hodd : Odd A ∧ Odd B ∧ Odd C := by
    have hA4 := sq_emod_four_mem A
    have hB4 := sq_emod_four_mem B
    have hC4 := sq_emod_four_mem C
    have _hsum4 : (A ^ 2 + B ^ 2 + C ^ 2) % 4 = 3 := by omega
    exact ⟨odd_of_sq_emod_four_eq_one (by omega), odd_of_sq_emod_four_eq_one (by omega),
      odd_of_sq_emod_four_eq_one (by omega)⟩
  have hlift : ∀ {u : ℤ}, Odd u → ¬ (3 : ℤ) ∣ u →
      ∃ x : ℤ, 24 * genPolygonal 5 x + 1 = u ^ 2 := by
    intro u hu_odd hu3
    have hu8 : u ^ 2 % 8 = 1 := Int.odd_sq_emod_eight hu_odd
    have hu3' : u ^ 2 % 3 = 1 := sq_emod_three_eq_one_of_not_dvd hu3
    have h24 : u ^ 2 = 24 * ((u ^ 2 - 1) / 24) + 1 := by omega
    obtain ⟨x, hx⟩ := exists_genPolygonal_five_eq_of_sq_eq hu_odd hu3 h24
    exact ⟨x, by rw [hx, ← h24]⟩
  obtain ⟨x₁, hx₁⟩ := hlift hodd.1 hndvd.1
  obtain ⟨x₂, hx₂⟩ := hlift hodd.2.1 hndvd.2.1
  obtain ⟨x₃, hx₃⟩ := hlift hodd.2.2 hndvd.2.2
  rw [isPolygonalRepresented_iff]
  refine ⟨![x₁, x₂, x₃], ?_⟩
  rw [weightedPolygonalSum_one, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

private lemma genPolygonal_five_mem_of_le_eleven {t : ℤ} (ht : genPolygonal 5 t ≤ 11) :
    genPolygonal 5 t = 0 ∨ genPolygonal 5 t = 1 ∨ genPolygonal 5 t = 2 ∨
      genPolygonal 5 t = 5 ∨ genPolygonal 5 t = 7 := by
  have h2 := two_mul_genPolygonal 5 t
  push_cast at h2
  have hlo : -2 ≤ t := by by_contra h; nlinarith
  have hhi : t ≤ 2 := by by_contra h; nlinarith
  interval_cases t <;> norm_num at h2 ⊢; omega

/-- The integer $11$ is not a sum of two generalized pentagonal numbers. -/
theorem not_isPolygonalRepresented_five_two_eleven :
    ¬ IsPolygonalRepresented 5 (1 : Fin 2 → ℕ) 11 := by
  rw [isPolygonalRepresented_iff]
  rintro ⟨x, hx⟩
  rw [weightedPolygonalSum_one, Fin.sum_univ_two] at hx
  have h0 : 0 ≤ genPolygonal 5 (x 0) := genPolygonal_nonneg (by decide) (x 0)
  have h1 : 0 ≤ genPolygonal 5 (x 1) := genPolygonal_nonneg (by decide) (x 1)
  rcases genPolygonal_five_mem_of_le_eleven (t := x 0) (by linarith) with h | h | h | h | h <;>
    rcases genPolygonal_five_mem_of_le_eleven (t := x 1) (by linarith) with
      h' | h' | h' | h' | h' <;> omega

/-- Two generalized pentagonal numbers are not universal. -/
theorem not_isPolygonalUniversal_five_two : ¬ IsPolygonalUniversal 5 (1 : Fin 2 → ℕ) :=
  fun hu ↦ not_isPolygonalRepresented_five_two_eleven (hu 11 (by decide))

/-- **Guy's generalized hexagonal theorem**: three unweighted generalized hexagonal numbers are
universal. -/
theorem isPolygonalUniversal_six_three : IsPolygonalUniversal 6 (1 : Fin 3 → ℕ) := by
  rw [isPolygonalUniversal_iff]
  intro n hn
  obtain ⟨t, ht⟩ := isPolygonalUniversal_three_three n hn
  rw [weightedPolygonalSum_one, Fin.sum_univ_three] at ht
  obtain ⟨x₀, hx₀⟩ := exists_genPolygonal_six_eq_genPolygonal_three (t 0)
  obtain ⟨x₁, hx₁⟩ := exists_genPolygonal_six_eq_genPolygonal_three (t 1)
  obtain ⟨x₂, hx₂⟩ := exists_genPolygonal_six_eq_genPolygonal_three (t 2)
  rw [isPolygonalRepresented_iff]
  refine ⟨![x₀, x₁, x₂], ?_⟩
  rw [weightedPolygonalSum_one, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx₀, hx₁, hx₂, ht]

/-- The integer $5$ is not a sum of two generalized hexagonal numbers. -/
theorem not_isPolygonalRepresented_six_two_five :
    ¬ IsPolygonalRepresented 6 (1 : Fin 2 → ℕ) 5 := by
  rw [isPolygonalRepresented_iff]
  rintro ⟨x, hx⟩
  rw [weightedPolygonalSum_one, Fin.sum_univ_two, genPolygonal_six_eq_three,
    genPolygonal_six_eq_three] at hx
  refine not_isPolygonalRepresented_three_two_five ⟨![2 * x 0 - 1, 2 * x 1 - 1], ?_⟩
  rw [weightedPolygonalSum_one, Fin.sum_univ_two]
  simpa using hx

/-- Two generalized hexagonal numbers are not universal. -/
theorem not_isPolygonalUniversal_six_two : ¬ IsPolygonalUniversal 6 (1 : Fin 2 → ℕ) :=
  fun hu ↦ not_isPolygonalRepresented_six_two_five (hu 5 (by decide))

private lemma exists_four_sq_not_dvd_three_of_mod_three_eq_one {M : ℕ}
    (hM4 : 4 ≤ M) (hM3 : M % 3 = 1) :
    ∃ y₁ y₂ y₃ y₄ : ℤ, ¬ (3 : ℤ) ∣ y₁ ∧ ¬ (3 : ℤ) ∣ y₂ ∧ ¬ (3 : ℤ) ∣ y₃ ∧ ¬ (3 : ℤ) ∣ y₄ ∧
      y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2 = (M : ℤ) := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hdiv4 : 4 ∣ M
    · rcases hdiv4 with ⟨M', rfl⟩
      by_cases hM'1 : M' = 1
      · subst hM'1
        exact ⟨1, 1, 1, 1, by decide, by decide, by decide, by decide, by norm_num⟩
      · obtain ⟨u₁, u₂, u₃, u₄, h1, h2, h3, h4, hsum⟩ := ih M' (by omega) (by omega) (by omega)
        have hm2 : ∀ {u : ℤ}, ¬ (3 : ℤ) ∣ u → ¬ (3 : ℤ) ∣ (2 * u) :=
          fun hu hd ↦ hu (dvd_three_of_two_mul_dvd hd)
        exact ⟨2 * u₁, 2 * u₂, 2 * u₃, 2 * u₄, hm2 h1, hm2 h2, hm2 h3, hm2 h4,
          by push_cast; linear_combination 4 * hsum⟩
    · by_cases hlt16 : M < 16
      · rcases (by omega : M = 7 ∨ M = 10 ∨ M = 13) with rfl | rfl | rfl
        · exact ⟨2, 1, 1, 1, by decide, by decide, by decide, by decide, by norm_num⟩
        · exact ⟨2, 2, 1, 1, by decide, by decide, by decide, by decide, by norm_num⟩
        · exact ⟨2, 2, 2, 1, by decide, by decide, by decide, by decide, by norm_num⟩
      · have hd_exists : ∃ d : ℕ, (d = 1 ∨ d = 2 ∨ d = 4) ∧ d ^ 2 ≤ M ∧
            (M - d ^ 2) % 3 = 0 ∧ (M - d ^ 2) % 9 ≠ 0 ∧
            ¬ 4 ∣ (M - d ^ 2) ∧ (M - d ^ 2) % 8 ≠ 7 := by
          rcases (by omega : (M % 8 = 1 ∨ M % 8 = 5) ∨
              (M % 8 = 2 ∨ M % 8 = 6 ∨ M % 8 = 7) ∨ M % 8 = 3) with h8 | h8 | h8
          · by_cases h9 : (M - 4) % 9 ≠ 0
            · exact ⟨2, Or.inr (Or.inl rfl), by omega, by omega, h9, by omega, by omega⟩
            · exact ⟨4, Or.inr (Or.inr rfl), by omega, by omega, by omega, by omega, by omega⟩
          · by_cases h9 : (M - 1) % 9 ≠ 0
            · exact ⟨1, Or.inl rfl, by omega, by omega, h9, by omega, by omega⟩
            · exact ⟨2, Or.inr (Or.inl rfl), by omega, by omega, by omega, by omega, by omega⟩
          · by_cases h9 : (M - 1) % 9 ≠ 0
            · exact ⟨1, Or.inl rfl, by omega, by omega, h9, by omega, by omega⟩
            · exact ⟨4, Or.inr (Or.inr rfl), by omega, by omega, by omega, by omega, by omega⟩
        obtain ⟨d, hd_mem, hd_le, hsub3, hsub9, hsub4, hsub8⟩ := hd_exists
        have hnotex : ¬ (M - d ^ 2).IsThreeSquareExceptional := by
          rw [isThreeSquareExceptional_iff_mod_eight_eq_seven hsub4]
          exact hsub8
        obtain ⟨u, v, w, huvw⟩ := (isSumThreeSquares_iff_int (M - d ^ 2)).mp
          ((isSumThreeSquares_iff_not_isThreeSquareExceptional (M - d ^ 2)).mpr hnotex)
        have hnot_all : ¬ ((3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v ∧ (3 : ℤ) ∣ w) := by
          rintro ⟨⟨u', rfl⟩, ⟨v', rfl⟩, ⟨w', rfl⟩⟩
          have h9 : (9 : ℤ) ∣ ((M - d ^ 2 : ℕ) : ℤ) :=
            ⟨u' ^ 2 + v' ^ 2 + w' ^ 2, by linarith⟩
          have _hmod9 : ((M - d ^ 2 : ℕ) : ℤ) % 9 = 0 := Int.emod_eq_zero_of_dvd h9
          omega
        have hndvd := not_dvd_three_triple (by omega : (u ^ 2 + v ^ 2 + w ^ 2) % 3 = 0) hnot_all
        have hd3 : ¬ (3 : ℤ) ∣ (d : ℤ) := by rcases hd_mem with rfl | rfl | rfl <;> decide
        refine ⟨u, v, w, (d : ℤ), hndvd.1, hndvd.2.1, hndvd.2.2, hd3, ?_⟩
        have hcast : ((M - d ^ 2 : ℕ) : ℤ) = (M : ℤ) - (d : ℤ) ^ 2 := by
          rw [Nat.cast_sub hd_le, Nat.cast_pow]
        linarith

/-- **Sun's generalized octagonal theorem**: four unweighted generalized octagonal numbers are
universal. -/
theorem isPolygonalUniversal_eight_four : IsPolygonalUniversal 8 (1 : Fin 4 → ℕ) := by
  rw [isPolygonalUniversal_iff]
  intro n _
  obtain ⟨y₁, y₂, y₃, y₄, h1, h2, h3, h4, hsum⟩ :=
    exists_four_sq_not_dvd_three_of_mod_three_eq_one (M := 3 * n + 4) (by omega) (by omega)
  have hlift : ∀ {y : ℤ}, ¬ (3 : ℤ) ∣ y → ∃ x : ℤ, 3 * genPolygonal 8 x + 1 = y ^ 2 := by
    intro y hy3
    have hy_mod : y ^ 2 % 3 = 1 := sq_emod_three_eq_one_of_not_dvd hy3
    have h3 : y ^ 2 = 3 * ((y ^ 2 - 1) / 3) + 1 := by omega
    obtain ⟨x, hx⟩ := exists_genPolygonal_eight_eq_of_sq_eq hy3 h3
    exact ⟨x, by rw [hx, ← h3]⟩
  obtain ⟨x₁, hx₁⟩ := hlift h1
  obtain ⟨x₂, hx₂⟩ := hlift h2
  obtain ⟨x₃, hx₃⟩ := hlift h3
  obtain ⟨x₄, hx₄⟩ := hlift h4
  rw [isPolygonalRepresented_iff]
  refine ⟨![x₁, x₂, x₃, x₄], ?_⟩
  rw [weightedPolygonalSum_one, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast at hsum
  linarith

/-- The integer $4$ is not a sum of three generalized octagonal numbers. -/
theorem not_isPolygonalRepresented_eight_three_four :
    ¬ IsPolygonalRepresented 8 (1 : Fin 3 → ℕ) 4 := by
  rw [isPolygonalRepresented_iff]
  rintro ⟨x, hx⟩
  rw [weightedPolygonalSum_one] at hx
  have hle1 : ∀ j : Fin 3, genPolygonal 8 (x j) ≤ 1 := by
    intro j
    have hle4 : genPolygonal 8 (x j) ≤ 4 := by
      rw [← hx]
      exact Finset.single_le_sum (fun i _ ↦ genPolygonal_nonneg (by decide) (x i))
        (Finset.mem_univ j)
    have hx01 : x j = 0 ∨ x j = 1 := by
      by_contra hne
      push Not at hne
      have hlb := sub_three_le_genPolygonal_of_ne_zero_of_ne_one (m := 8) (by decide) hne.1 hne.2
      omega
    rcases hx01 with h | h <;> simp [h]
  have hsum_le : ∑ j : Fin 3, genPolygonal 8 (x j) ≤ ∑ _j : Fin 3, (1 : ℤ) :=
    Finset.sum_le_sum fun j _ ↦ hle1 j
  rw [hx] at hsum_le
  norm_num at hsum_le

/-- Three generalized octagonal numbers are not universal. -/
theorem not_isPolygonalUniversal_eight_three : ¬ IsPolygonalUniversal 8 (1 : Fin 3 → ℕ) :=
  fun hu ↦ not_isPolygonalRepresented_eight_three_four (hu 4 (by decide))

end PaperLib.Nat

end ClassicalSmallSideUniversality

section A4QuaternaryForm

namespace PaperLib.Int

/-- The integral $A_4$ quaternary quadratic form
$Q_{A_4}(x) = \sum_{0 \le i \le j < 4} x_i x_j =
\frac{1}{2}\bigl(\sum_{i=0}^{3} x_i^2 + (\sum_{i=0}^{3} x_i)^2\bigr)$. -/
@[expose] def a4QuadForm (x : Fin 4 → ℤ) : ℤ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 +
    x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3

/-- Defining formula for `PaperLib.Int.a4QuadForm`. -/
theorem a4QuadForm_def (x : Fin 4 → ℤ) :
    a4QuadForm x =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 +
        x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 := rfl

/-- Evaluating `PaperLib.Int.a4QuadForm` at the zero vector gives $0$. -/
@[simp, grind =]
theorem a4QuadForm_zero : a4QuadForm 0 = 0 := by
  simp [a4QuadForm_def]

/-- Twice the $A_4$ quaternary quadratic form equals the Euclidean squared norm of
$(x_0, x_1, x_2, x_3, -(x_0 + x_1 + x_2 + x_3))$ in $\mathbb{Z}^5$. -/
theorem two_mul_a4QuadForm (x : Fin 4 → ℤ) :
    2 * a4QuadForm x =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + (x 0 + x 1 + x 2 + x 3) ^ 2 := by
  rw [a4QuadForm_def]; ring

/-- The $A_4$ quaternary quadratic form is homogeneous of degree $2$. -/
theorem a4QuadForm_smul (c : ℤ) (x : Fin 4 → ℤ) :
    a4QuadForm (c • x) = c ^ 2 * a4QuadForm x := by
  rw [a4QuadForm_def, a4QuadForm_def]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- In partial-sum (simple-root) coordinates $z_i = x_0 + \dots + x_i$, `PaperLib.Int.a4QuadForm`
equals the half-Cartan quadratic form
$z_0^2 + z_1^2 + z_2^2 + z_3^2 - z_0 z_1 - z_1 z_2 - z_2 z_3$. -/
theorem a4QuadForm_eq_cartan (x : Fin 4 → ℤ) :
    let z₀ := x 0
    let z₁ := x 0 + x 1
    let z₂ := x 0 + x 1 + x 2
    let z₃ := x 0 + x 1 + x 2 + x 3
    a4QuadForm x = z₀ ^ 2 + z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 - z₀ * z₁ - z₁ * z₂ - z₂ * z₃ := by
  dsimp only; rw [a4QuadForm_def]; ring

/-- The $A_4$ quaternary quadratic form is everywhere nonnegative on $\mathbb{Z}^4$. -/
theorem a4QuadForm_nonneg (x : Fin 4 → ℤ) : 0 ≤ a4QuadForm x := by
  have h := two_mul_a4QuadForm x
  have hsq : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + (x 0 + x 1 + x 2 + x 3) ^ 2 := by
    positivity
  linarith

/-- The $A_4$ quaternary quadratic form vanishes if and only if the input vector is zero. -/
@[simp, grind =]
theorem a4QuadForm_eq_zero_iff (x : Fin 4 → ℤ) : a4QuadForm x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, a4QuadForm_zero]⟩
  have h := two_mul_a4QuadForm x
  rw [hx, mul_zero] at h
  have h0 : x 0 = 0 := by nlinarith
  have h1 : x 1 = 0 := by nlinarith
  have h2 : x 2 = 0 := by nlinarith
  have h3 : x 3 = 0 := by nlinarith
  ext i
  fin_cases i <;> assumption

/-- Every representation shell $\{x \in \mathbb{Z}^4 \mid Q_{A_4}(x) = k\}$ is finite. -/
theorem finite_a4QuadForm_eq (k : ℤ) : {x : Fin 4 → ℤ | a4QuadForm x = k}.Finite := by
  have hbox : (Set.pi Set.univ fun _ : Fin 4 ↦ Set.Icc (-(2 * |k|)) (2 * |k|)).Finite :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  refine hbox.subset fun x hx i _ ↦ ?_
  have h2 := two_mul_a4QuadForm x
  have hxk : a4QuadForm x = k := hx
  rw [hxk] at h2
  have hsq_le : x i ^ 2 ≤ 2 * |k| := by
    have hk_le : k ≤ |k| := le_abs_self k
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith
  have hxi_le_sq : |x i| ≤ x i ^ 2 := by
    have hle : |x i| ≤ |x i| * |x i| := by
      rcases eq_or_ne (x i) 0 with h0 | hne
      · simp [h0]
      · have h1 : (1 : ℤ) ≤ |x i| := _root_.Int.one_le_abs hne
        nlinarith
    simpa [sq_abs, sq] using hle
  exact abs_le.mp (le_trans hxi_le_sq hsq_le)

private lemma a4QuadForm_ternary_zero (x y z : ℤ) :
    a4QuadForm ![x + z, -x + z, y - z, -y - z] = x ^ 2 + y ^ 2 + 2 * z ^ 2 := by
  rw [a4QuadForm_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma a4QuadForm_ternary_shift (x y z : ℤ) :
    a4QuadForm ![x + z + 1, -x + z + 1, y - z + 1, -y - z + 1] =
      x ^ 2 + y ^ 2 + 2 * z ^ 2 + 10 := by
  rw [a4QuadForm_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Universality of the $A_4$ quaternary quadratic form**: every natural number $k \in \mathbb{N}$
is represented as $Q_{A_4}(x) = k$ for some $x \in \mathbb{Z}^4$. -/
theorem exists_a4QuadForm_eq (k : ℕ) : ∃ x : Fin 4 → ℤ, a4QuadForm x = (k : ℤ) := by
  by_cases hk : _root_.Nat.IsDiagTernaryRepr 1 1 2 k
  · obtain ⟨x, y, z, hxyz⟩ := (_root_.Nat.isDiagTernaryRepr_iff 1 1 2 k).mp hk
    refine ⟨![x + z, -x + z, y - z, -y - z], ?_⟩
    rw [a4QuadForm_ternary_zero]
    push_cast at hxyz
    linarith
  · have hmem : k ∈ _root_.Nat.diagTernaryExceptionalSet 1 1 2 :=
      _root_.Nat.mem_diagTernaryExceptionalSet_iff.mpr hk
    rw [_root_.Nat.diagTernaryExceptionalSet_one_one_two] at hmem
    obtain ⟨a, b, rfl⟩ := hmem
    have hnot_ex : ¬ (16 * b + 4) ∈ _root_.Nat.diagTernaryExceptionalSet 1 1 2 := by
      rw [_root_.Nat.diagTernaryExceptionalSet_one_one_two]
      rintro ⟨r, s, hrs⟩
      rcases r with _ | r
      · simp at hrs; omega
      · have h8 : 8 ∣ 4 ^ (r + 1) * (16 * s + 14) :=
          ⟨4 ^ r * (8 * s + 7), by rw [pow_succ']; ring⟩
        rw [← hrs] at h8
        omega
    have hrepr : _root_.Nat.IsDiagTernaryRepr 1 1 2 (16 * b + 4) := by
      by_contra hno
      exact hnot_ex (_root_.Nat.mem_diagTernaryExceptionalSet_iff.mpr hno)
    obtain ⟨x, y, z, hxyz⟩ := (_root_.Nat.isDiagTernaryRepr_iff 1 1 2 (16 * b + 4)).mp hrepr
    refine ⟨((2 : ℤ) ^ a) • ![x + z + 1, -x + z + 1, y - z + 1, -y - z + 1], ?_⟩
    rw [a4QuadForm_smul, a4QuadForm_ternary_shift]
    have hpow : ((2 : ℤ) ^ a) ^ 2 = (4 : ℤ) ^ a := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow]
    push_cast at hxyz ⊢
    linear_combination (4 : ℤ) ^ a * hxyz

end PaperLib.Int

end A4QuaternaryForm

section A4LatticeBridge

namespace PaperLib.IntegralLattice

open Finset TauCeti TauCeti.IntegralLattice

private def a4ZeroSumVec (x : Fin 4 → ℤ) : Fin 5 → ℚ :=
  Fin.lastCases (-((∑ i : Fin 4, x i : ℤ) : ℚ)) (fun i : Fin 4 ↦ (x i : ℚ))

private lemma a4ZeroSumVec_castSucc (x : Fin 4 → ℤ) (i : Fin 4) :
    a4ZeroSumVec x i.castSucc = (x i : ℚ) :=
  Fin.lastCases_castSucc i

private lemma a4ZeroSumVec_last (x : Fin 4 → ℤ) :
    a4ZeroSumVec x (Fin.last 4) = -((∑ i : Fin 4, x i : ℤ) : ℚ) :=
  Fin.lastCases_last

private lemma a4ZeroSumVec_mem_spc (x : Fin 4 → ℤ) :
    a4ZeroSumVec x ∈ singleParityCheckCode ℚ (Fin 5) := by
  rw [mem_singleParityCheckCode, Fin.sum_univ_castSucc]
  simp only [a4ZeroSumVec_castSucc, a4ZeroSumVec_last, _root_.Int.cast_sum, add_neg_cancel]

private lemma a4ZeroSumVec_mem_carrier (x : Fin 4 → ℤ) :
    (⟨a4ZeroSumVec x, a4ZeroSumVec_mem_spc x⟩ : singleParityCheckCode ℚ (Fin 5)) ∈
      (zeroSumLattice 4).carrier := by
  rw [mem_zeroSumLattice_carrier_iff]
  intro j
  induction j using Fin.lastCases with
  | last =>
    refine ⟨-(∑ i : Fin 4, x i), ?_⟩
    change a4ZeroSumVec x (Fin.last 4) = _
    rw [a4ZeroSumVec_last, _root_.Int.cast_neg]
  | cast i =>
    exact ⟨x i, a4ZeroSumVec_castSucc x i⟩

/-- The canonical $\mathbb{Z}$-linear isomorphism $\mathbb{Z}^4 \simeq_{\mathbb{Z}} A_4$ sending
$(x_0, x_1, x_2, x_3)$ to $(x_0, x_1, x_2, x_3, -(x_0 + x_1 + x_2 + x_3))$ in
`TauCeti.IntegralLattice.zeroSumLattice 4`. -/
noncomputable def a4ToZeroSumEquiv : (Fin 4 → ℤ) ≃ₗ[ℤ] zeroSumLattice 4 where
  toFun x := ⟨⟨a4ZeroSumVec x, a4ZeroSumVec_mem_spc x⟩, a4ZeroSumVec_mem_carrier x⟩
  map_add' x y := by
    apply Subtype.ext; apply Subtype.ext; funext j
    induction j using Fin.lastCases with
    | last =>
      simp only [Submodule.coe_add, Pi.add_apply, a4ZeroSumVec_last, Finset.sum_add_distrib,
        _root_.Int.cast_add, neg_add]
    | cast i =>
      simp only [Submodule.coe_add, Pi.add_apply, a4ZeroSumVec_castSucc, _root_.Int.cast_add]
  map_smul' c x := by
    apply Subtype.ext; apply Subtype.ext; funext j
    rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Pi.smul_apply, zsmul_eq_mul]
    induction j using Fin.lastCases with
    | last =>
      change a4ZeroSumVec (c • x) (Fin.last 4) = (c : ℚ) * a4ZeroSumVec x (Fin.last 4)
      rw [a4ZeroSumVec_last, a4ZeroSumVec_last]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, _root_.Int.cast_mul, mul_neg]
    | cast i =>
      change a4ZeroSumVec (c • x) i.castSucc = (c : ℚ) * a4ZeroSumVec x i.castSucc
      rw [a4ZeroSumVec_castSucc, a4ZeroSumVec_castSucc]
      simp only [Pi.smul_apply, smul_eq_mul, _root_.Int.cast_mul]
  invFun v i := ⌊((v : singleParityCheckCode ℚ (Fin 5)) : Fin 5 → ℚ) i.castSucc⌋
  left_inv x := by funext i; simp [a4ZeroSumVec_castSucc]
  right_inv v := by
    apply Subtype.ext; apply Subtype.ext; funext j
    have hv_int : ∀ k : Fin 5,
        ((⌊((v : singleParityCheckCode ℚ (Fin 5)) : Fin 5 → ℚ) k⌋ : ℤ) : ℚ) =
          ((v : singleParityCheckCode ℚ (Fin 5)) : Fin 5 → ℚ) k := by
      intro k
      obtain ⟨m, hm⟩ := (mem_zeroSumLattice_carrier_iff 4 v.1).mp v.2 k
      rw [hm, _root_.Int.floor_intCast]
    induction j using Fin.lastCases with
    | last =>
      change a4ZeroSumVec (fun i ↦ ⌊((v : singleParityCheckCode ℚ (Fin 5)) : Fin 5 → ℚ)
        i.castSucc⌋) (Fin.last 4) = _
      rw [a4ZeroSumVec_last, _root_.Int.cast_sum]
      simp only [hv_int]
      have hsum : ∑ k : Fin 5, ((v : singleParityCheckCode ℚ (Fin 5)) : Fin 5 → ℚ) k = 0 :=
        (mem_singleParityCheckCode _ _).mp v.1.2
      rw [Fin.sum_univ_castSucc] at hsum
      linarith
    | cast i =>
      change a4ZeroSumVec (fun i ↦ ⌊((v : singleParityCheckCode ℚ (Fin 5)) : Fin 5 → ℚ)
        i.castSucc⌋) i.castSucc = _
      rw [a4ZeroSumVec_castSucc, hv_int]

/-- Coordinate evaluation of `PaperLib.IntegralLattice.a4ToZeroSumEquiv`. -/
theorem a4ToZeroSumEquiv_apply (x : Fin 4 → ℤ) (j : Fin 5) :
    ((a4ToZeroSumEquiv x : singleParityCheckCode ℚ (Fin 5)) : Fin 5 → ℚ) j =
      Fin.lastCases (-((∑ i : Fin 4, x i : ℤ) : ℚ)) (fun i : Fin 4 ↦ (x i : ℚ)) j := by
  rw [a4ToZeroSumEquiv]
  rfl

/-- The first four coordinates of `PaperLib.IntegralLattice.a4ToZeroSumEquiv x` are `x i`. -/
@[simp, grind =]
theorem coe_a4ToZeroSumEquiv_castSucc (x : Fin 4 → ℤ) (i : Fin 4) :
    ((a4ToZeroSumEquiv x : singleParityCheckCode ℚ (Fin 5)) : Fin 5 → ℚ) i.castSucc =
      (x i : ℚ) :=
  a4ZeroSumVec_castSucc x i

/-- The fifth coordinate of `PaperLib.IntegralLattice.a4ToZeroSumEquiv x` is
$-(x_0 + x_1 + x_2 + x_3)$. -/
theorem coe_a4ToZeroSumEquiv_last (x : Fin 4 → ℤ) :
    ((a4ToZeroSumEquiv x : singleParityCheckCode ℚ (Fin 5)) : Fin 5 → ℚ) (Fin.last 4) =
      -((∑ i : Fin 4, x i : ℤ) : ℚ) :=
  a4ZeroSumVec_last x

/-- The inverse of `PaperLib.IntegralLattice.a4ToZeroSumEquiv` recovers the first four integer
coordinates of a zero-sum vector in `zeroSumLattice 4`. -/
@[simp, grind =]
theorem coe_a4ToZeroSumEquiv_symm_apply (v : zeroSumLattice 4) (i : Fin 4) :
    ((a4ToZeroSumEquiv.symm v i : ℤ) : ℚ) =
      ((v : singleParityCheckCode ℚ (Fin 5)) : Fin 5 → ℚ) i.castSucc := by
  have hv := congrFun (congrArg Subtype.val (congrArg Subtype.val
    (a4ToZeroSumEquiv.apply_symm_apply v))) i.castSucc
  simpa only [coe_a4ToZeroSumEquiv_castSucc] using hv

/-- The rational norm in `zeroSumLattice 4` of `a4ToZeroSumEquiv x` equals
`2 * PaperLib.Int.a4QuadForm x`. -/
theorem norm_a4ToZeroSumEquiv (x : Fin 4 → ℤ) :
    (zeroSumLattice 4).norm (a4ToZeroSumEquiv x : singleParityCheckCode ℚ (Fin 5)) =
      2 * (PaperLib.Int.a4QuadForm x : ℚ) := by
  rw [norm_apply, zeroSumLattice_form, zeroSumForm_apply, dotProduct, Fin.sum_univ_castSucc]
  simp only [coe_a4ToZeroSumEquiv_castSucc, coe_a4ToZeroSumEquiv_last, Fin.sum_univ_four]
  have h2q : (2 : ℚ) * (PaperLib.Int.a4QuadForm x : ℚ) =
      (x 0 : ℚ) ^ 2 + (x 1 : ℚ) ^ 2 + (x 2 : ℚ) ^ 2 + (x 3 : ℚ) ^ 2 +
        ((x 0 : ℚ) + (x 1 : ℚ) + (x 2 : ℚ) + (x 3 : ℚ)) ^ 2 := by
    exact_mod_cast PaperLib.Int.two_mul_a4QuadForm x
  push_cast
  linarith

/-- The integral norm in `zeroSumLattice 4` of `a4ToZeroSumEquiv x` equals
`2 * PaperLib.Int.a4QuadForm x`. -/
theorem integralNorm_a4ToZeroSumEquiv (x : Fin 4 → ℤ) :
    (zeroSumLattice 4).integralNorm (a4ToZeroSumEquiv x) = 2 * PaperLib.Int.a4QuadForm x := by
  have h := norm_a4ToZeroSumEquiv x
  rw [← (zeroSumLattice 4).integralNorm_cast] at h
  exact_mod_cast h

/-- Every even nonnegative integer $2k$ ($k \in \mathbb{N}$) has strictly positive representation
number in the coordinate model `zeroSumLattice 4` of the $A_4$ root lattice. -/
theorem representationNumber_zeroSumLattice_four_pos (k : ℕ) :
    0 < (zeroSumLattice 4).representationNumber (2 * (k : ℚ)) := by
  obtain ⟨x, hx⟩ := PaperLib.Int.exists_a4QuadForm_eq k
  have hmem : a4ToZeroSumEquiv x ∈ (zeroSumLattice 4).vectorsOfNorm (2 * (k : ℚ)) := by
    rw [mem_vectorsOfNorm, norm_a4ToZeroSumEquiv, hx, _root_.Int.cast_natCast]
  have hne : (zeroSumLattice 4).vectorsOfNorm (2 * (k : ℚ)) ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨a4ToZeroSumEquiv x, hmem⟩
  exact _root_.Nat.pos_of_ne_zero
    (mt (isPosDef_zeroSumLattice 4).representationNumber_eq_zero_iff.mp hne)

/-- Every even nonnegative integer $2k$ ($k \in \mathbb{N}$) has strictly positive representation
number in `TauCeti.IntegralLattice.typeARootLattice 4`. -/
theorem representationNumber_typeARootLattice_four_pos (k : ℕ) :
    0 < (typeARootLattice 4).representationNumber (2 * (k : ℚ)) := by
  rw [(typeAIsometryZeroSumLattice 4).representationNumber_eq (2 * (k : ℚ))]
  exact representationNumber_zeroSumLattice_four_pos k

/-! ### The isometry group of the $A_4$ root lattice -/

private def signedPermAmbient (ε : ℤˣ) (σ : Equiv.Perm (Fin 5)) :
    singleParityCheckCode ℚ (Fin 5) ≃ₗ[ℚ] singleParityCheckCode ℚ (Fin 5) where
  toFun v := ⟨fun i ↦ ((ε : ℤ) : ℚ) * (v : Fin 5 → ℚ) (σ⁻¹ i), by
    rw [mem_singleParityCheckCode, ← Finset.mul_sum,
      Equiv.sum_comp σ⁻¹ (fun j ↦ (v : Fin 5 → ℚ) j), (mem_singleParityCheckCode _ _).mp v.2,
      mul_zero]⟩
  map_add' u v := by apply Subtype.ext; funext i; simp [mul_add]
  map_smul' c v := by apply Subtype.ext; funext i; simp [mul_left_comm]
  invFun v := ⟨fun i ↦ ((ε : ℤ) : ℚ) * (v : Fin 5 → ℚ) (σ i), by
    rw [mem_singleParityCheckCode, ← Finset.mul_sum,
      Equiv.sum_comp σ (fun j ↦ (v : Fin 5 → ℚ) j), (mem_singleParityCheckCode _ _).mp v.2,
      mul_zero]⟩
  left_inv v := by
    apply Subtype.ext; funext i
    have hε : ((ε : ℤ) : ℚ) * ((ε : ℤ) : ℚ) = 1 := by
      rcases _root_.Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    simp [← mul_assoc, hε]
  right_inv v := by
    apply Subtype.ext; funext i
    have hε : ((ε : ℤ) : ℚ) * ((ε : ℤ) : ℚ) = 1 := by
      rcases _root_.Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    simp [← mul_assoc, hε]

private noncomputable def signedPermZeroSumIsometry (ε : ℤˣ) (σ : Equiv.Perm (Fin 5)) :
    Isometry (zeroSumLattice 4) (zeroSumLattice 4) where
  toLinearEquiv := signedPermAmbient ε σ
  map_app' u v := by
    simp only [zeroSumLattice_form, zeroSumForm_apply, dotProduct, signedPermAmbient]
    have hε : ((ε : ℤ) : ℚ) * ((ε : ℤ) : ℚ) = 1 := by
      rcases _root_.Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    calc
      ∑ i : Fin 5, (((ε : ℤ) : ℚ) * (u : Fin 5 → ℚ) (σ⁻¹ i)) *
          (((ε : ℤ) : ℚ) * (v : Fin 5 → ℚ) (σ⁻¹ i))
        = ∑ i : Fin 5, (u : Fin 5 → ℚ) (σ⁻¹ i) * (v : Fin 5 → ℚ) (σ⁻¹ i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            linear_combination ((u : Fin 5 → ℚ) (σ⁻¹ i) * (v : Fin 5 → ℚ) (σ⁻¹ i)) * hε
      _ = ∑ i : Fin 5, (u : Fin 5 → ℚ) i * (v : Fin 5 → ℚ) i :=
          Equiv.sum_comp σ⁻¹ (fun j ↦ (u : Fin 5 → ℚ) j * (v : Fin 5 → ℚ) j)
  map_carrier := by
    ext v
    rw [Submodule.mem_map]
    refine ⟨?_, fun hv ↦
      ⟨(signedPermAmbient ε σ).symm v, ?_, (signedPermAmbient ε σ).apply_symm_apply v⟩⟩
    · rintro ⟨u, hu, rfl⟩
      rw [mem_zeroSumLattice_carrier_iff] at hu ⊢
      intro i
      obtain ⟨m, hm⟩ := hu (σ⁻¹ i)
      refine ⟨(ε : ℤ) * m, ?_⟩
      change ((ε : ℤ) : ℚ) * (u : Fin 5 → ℚ) (σ⁻¹ i) = (((ε : ℤ) * m : ℤ) : ℚ)
      rw [hm, _root_.Int.cast_mul]
    · rw [mem_zeroSumLattice_carrier_iff] at hv ⊢
      intro i
      obtain ⟨m, hm⟩ := hv (σ i)
      refine ⟨(ε : ℤ) * m, ?_⟩
      change ((ε : ℤ) : ℚ) * (v : Fin 5 → ℚ) (σ i) = (((ε : ℤ) * m : ℤ) : ℚ)
      rw [hm, _root_.Int.cast_mul]

private lemma signedPermZeroSumIsometry_apply (ε : ℤˣ) (σ : Equiv.Perm (Fin 5))
    (v : singleParityCheckCode ℚ (Fin 5)) (i : Fin 5) :
    (signedPermZeroSumIsometry ε σ v : Fin 5 → ℚ) i =
      ((ε : ℤ) : ℚ) * (v : Fin 5 → ℚ) (σ⁻¹ i) := rfl

private noncomputable def signedPermHom :
    ℤˣ × Equiv.Perm (Fin 5) →* Isometry (zeroSumLattice 4) (zeroSumLattice 4) where
  toFun p := signedPermZeroSumIsometry p.1 p.2
  map_one' := by
    apply Isometry.ext; intro v; apply Subtype.ext; funext i
    simp [signedPermZeroSumIsometry_apply]
  map_mul' p q := by
    apply Isometry.ext; intro v; apply Subtype.ext; funext i
    simp [signedPermZeroSumIsometry_apply, mul_assoc]

private def zeroSumRootVec (a b : Fin 5) : singleParityCheckCode ℚ (Fin 5) :=
  ⟨Pi.single a 1 - Pi.single b 1, by
    rw [mem_singleParityCheckCode]
    simp [Finset.sum_sub_distrib]⟩

private lemma zeroSumRootVec_apply (a b j : Fin 5) :
    (zeroSumRootVec a b : Fin 5 → ℚ) j = (if j = a then 1 else 0) - (if j = b then 1 else 0) := by
  simp [zeroSumRootVec, Pi.single_apply]

private lemma zeroSumRootVec_mem_carrier (a b : Fin 5) :
    zeroSumRootVec a b ∈ (zeroSumLattice 4).carrier := by
  rw [mem_zeroSumLattice_carrier_iff]
  intro j
  refine ⟨(if j = a then 1 else 0) - (if j = b then 1 else 0), ?_⟩
  rw [zeroSumRootVec_apply]
  split_ifs <;> norm_num

private lemma zeroSumRootVec_dotProduct (a b c d : Fin 5) :
    (zeroSumRootVec a b : Fin 5 → ℚ) ⬝ᵥ (zeroSumRootVec c d : Fin 5 → ℚ) =
      (if a = c then 1 else 0) - (if a = d then 1 else 0) -
        (if b = c then 1 else 0) + (if b = d then 1 else 0) := by
  simp only [zeroSumRootVec, dotProduct_sub, dotProduct_single, Pi.sub_apply, Pi.single_apply,
    mul_one, eq_comm (a := c), eq_comm (a := d)]
  ring

private lemma zeroSumRootVec_dotProduct_eq_one_iff {a b c d : Fin 5} (hab : a ≠ b) (hcd : c ≠ d) :
    (zeroSumRootVec a b : Fin 5 → ℚ) ⬝ᵥ (zeroSumRootVec c d : Fin 5 → ℚ) = 1 ↔
      (a = c ∧ b ≠ d) ∨ (b = d ∧ a ≠ c) := by
  rw [zeroSumRootVec_dotProduct]
  split_ifs <;> simp_all <;> norm_num

private lemma signedPermZeroSumIsometry_zeroSumRootVec (ε : ℤˣ) (σ : Equiv.Perm (Fin 5))
    (a b : Fin 5) :
    signedPermZeroSumIsometry ε σ (zeroSumRootVec a b) =
      if ε = 1 then zeroSumRootVec (σ a) (σ b) else zeroSumRootVec (σ b) (σ a) := by
  apply Subtype.ext
  funext j
  rw [signedPermZeroSumIsometry_apply, zeroSumRootVec_apply, Equiv.Perm.inv_def]
  have hσa : σ.symm j = a ↔ j = σ a := Equiv.symm_apply_eq σ
  have hσb : σ.symm j = b ↔ j = σ b := Equiv.symm_apply_eq σ
  rcases _root_.Int.units_eq_one_or ε with rfl | rfl <;> simp [zeroSumRootVec_apply, hσa, hσb]

private lemma signedPermHom_injective : Function.Injective signedPermHom := by
  rw [injective_iff_map_eq_one]
  rintro ⟨ε, σ⟩ h
  have happly : ∀ a b : Fin 5,
      signedPermZeroSumIsometry ε σ (zeroSumRootVec a b) = zeroSumRootVec a b := fun a b ↦ by
    simpa [signedPermHom] using congrArg (fun f : Isometry (zeroSumLattice 4) (zeroSumLattice 4) ↦
      f (zeroSumRootVec a b)) h
  rcases _root_.Int.units_eq_one_or ε with rfl | rfl
  · refine Prod.ext rfl (Equiv.ext fun a ↦ ?_)
    obtain ⟨b, hba⟩ : ∃ b : Fin 5, b ≠ a :=
      if ha : a = 0 then ⟨1, by rw [ha]; decide⟩ else ⟨0, Ne.symm ha⟩
    have heq := congrFun (congrArg Subtype.val (happly a b)) a
    rw [signedPermZeroSumIsometry_zeroSumRootVec] at heq
    simp only [↓reduceIte, zeroSumRootVec_apply, hba.symm] at heq
    by_contra hne
    have hne' : a ≠ σ a := fun he ↦ hne he.symm
    simp only [hne', ↓reduceIte] at heq
    split_ifs at heq <;> norm_num at heq
  · exfalso
    have h01 := congrFun (congrArg Subtype.val (happly 0 1)) 0
    have h02 := congrFun (congrArg Subtype.val (happly 0 2)) 0
    rw [signedPermZeroSumIsometry_zeroSumRootVec] at h01 h02
    simp only [show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, zeroSumRootVec_apply,
      show (0 : Fin 5) ≠ 1 by decide, show (0 : Fin 5) ≠ 2 by decide] at h01 h02
    have hσ1 : σ 1 = 0 := by
      by_contra hne
      simp only [Ne.symm hne, ↓reduceIte] at h01
      split_ifs at h01 <;> norm_num at h01
    have hσ2 : σ 2 = 0 := by
      by_contra hne
      simp only [Ne.symm hne, ↓reduceIte] at h02
      split_ifs at h02 <;> norm_num at h02
    exact absurd (σ.injective (hσ1.trans hσ2.symm)) (by decide)

private lemma exists_eq_zeroSumRootVec_of_norm_two {v : singleParityCheckCode ℚ (Fin 5)}
    (hv : v ∈ (zeroSumLattice 4).carrier) (hnorm : (zeroSumLattice 4).norm v = 2) :
    ∃ a b : Fin 5, a ≠ b ∧ v = zeroSumRootVec a b := by
  choose z hz using (mem_zeroSumLattice_carrier_iff 4 v).mp hv
  have hsumz : ∑ i : Fin 5, z i = 0 := by
    have hq : ∑ i : Fin 5, (v : Fin 5 → ℚ) i = 0 := (mem_singleParityCheckCode _ _).mp v.2
    exact_mod_cast (by simpa only [hz] using hq : ∑ i : Fin 5, (z i : ℚ) = 0)
  have hsqz : ∑ i : Fin 5, z i ^ 2 = 2 := by
    rw [norm_apply, zeroSumLattice_form, zeroSumForm_apply, dotProduct] at hnorm
    exact_mod_cast (by simpa only [hz, sq] using hnorm : ∑ i : Fin 5, (z i : ℚ) ^ 2 = 2)
  have hmem : ∀ i : Fin 5, z i = -1 ∨ z i = 0 ∨ z i = 1 := by
    intro i
    have hle : z i ^ 2 ≤ 2 := by
      rw [← hsqz]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i)
    have hlo : -1 ≤ z i := by by_contra h; nlinarith
    have hhi : z i ≤ 1 := by by_contra h; nlinarith
    omega
  let S : Finset (Fin 5) := Finset.univ.filter fun i ↦ z i ≠ 0
  have hcard : S.card = 2 := by
    have hsum_card : (S.card : ℤ) = ∑ i : Fin 5, z i ^ 2 := by
      rw [Finset.card_eq_sum_ones, _root_.Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hmem i with h | h | h <;> simp [h]
    omega
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hcard
  have hzero : ∀ j : Fin 5, j ≠ a → j ≠ b → z j = 0 := by
    intro j hja hjb
    by_contra hj
    have hmemS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hSab] at hmemS
    simp [hja, hjb] at hmemS
  have haS : a ∈ S := by rw [hSab]; exact Finset.mem_insert_self a {b}
  have ha_ne : z a ≠ 0 := (Finset.mem_filter.mp haS).2
  have hsum_ab : z a + z b = 0 := by
    have hsplit : ∑ i : Fin 5, z i = ∑ i ∈ S, z i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    rw [hsplit, hSab, Finset.sum_pair hab] at hsumz
    exact hsumz
  rcases hmem a with ha | ha | ha
  · have hb : z b = 1 := by omega
    refine ⟨b, a, hab.symm, Subtype.ext (funext fun j ↦ ?_)⟩
    rw [hz j, zeroSumRootVec_apply]
    by_cases hjb : j = b
    · subst hjb; simp [hab.symm, hb]
    · by_cases hja : j = a
      · subst hja; simp [hab, ha]
      · simp [hjb, hja, hzero j hja hjb]
  · exact (ha_ne ha).elim
  · have hb : z b = -1 := by omega
    refine ⟨a, b, hab, Subtype.ext (funext fun j ↦ ?_)⟩
    rw [hz j, zeroSumRootVec_apply]
    by_cases hja : j = a
    · subst hja; simp [hab, ha]
    · by_cases hjb : j = b
      · subst hjb; simp [hab.symm, hb]
      · simp [hja, hjb, hzero j hja hjb]

private lemma rigidity_perm_of_shared_head {u v : Fin 4 → Fin 5}
    (huv : ∀ k, u k ≠ v k)
    (hdot : ∀ {k₁ k₂ : Fin 4}, k₁ ≠ k₂ →
      (u k₁ = u k₂ ∧ v k₁ ≠ v k₂) ∨ (v k₁ = v k₂ ∧ u k₁ ≠ u k₂))
    (hu01 : u 0 = u 1) (hv01 : v 0 ≠ v 1) :
    ∃ σ : Equiv.Perm (Fin 5), σ 0 = u 0 ∧ ∀ k : Fin 4, σ k.succ = v k ∧ u k = u 0 := by
  have hu_all : ∀ k : Fin 4, u k = u 0 := by
    intro k
    by_cases hk0 : k = 0
    · rw [hk0]
    · by_cases hk1 : k = 1
      · rw [hk1, hu01]
      · by_contra hne
        have hv0 : v k = v 0 := by
          rcases hdot hk0 with ⟨h, _⟩ | ⟨h, _⟩
          · exact (hne h).elim
          · exact h
        have hv1 : v k = v 1 := by
          rcases hdot hk1 with ⟨h, _⟩ | ⟨h, _⟩
          · exact (hne (h.trans hu01.symm)).elim
          · exact h
        exact hv01 (hv0.symm.trans hv1)
  have hv_inj : Function.Injective v := by
    intro k₁ k₂ heq
    by_contra hne
    rcases hdot hne with ⟨_, hvne⟩ | ⟨_, hune⟩
    · exact hvne heq
    · exact hune ((hu_all k₁).trans (hu_all k₂).symm)
  let f : Fin 5 → Fin 5 := Fin.cases (u 0) v
  have hf_inj : Function.Injective f := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ k => exact (huv k ((hu_all k).trans hij)).elim
    | succ k₁ =>
      induction j using Fin.cases with
      | zero => exact (huv k₁ ((hu_all k₁).trans hij.symm)).elim
      | succ k₂ => exact congrArg Fin.succ (hv_inj hij)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), rfl,
    fun k ↦ ⟨rfl, hu_all k⟩⟩

private lemma signedPermHom_surjective : Function.Surjective signedPermHom := by
  intro φ
  have hex : ∀ k : Fin 4, ∃ p q : Fin 5, p ≠ q ∧
      φ (zeroSumRootVec 0 k.succ) = zeroSumRootVec p q := by
    intro k
    refine exists_eq_zeroSumRootVec_of_norm_two
      ((φ.apply_mem_carrier_iff _).mpr (zeroSumRootVec_mem_carrier 0 k.succ)) ?_
    rw [φ.norm_apply, norm_apply, zeroSumLattice_form, zeroSumForm_apply,
      zeroSumRootVec_dotProduct]
    have h0k : (0 : Fin 5) ≠ k.succ := (Fin.succ_ne_zero k).symm
    simp [h0k, h0k.symm]
    norm_num
  choose p q hpq hφ using hex
  have hdot : ∀ {k₁ k₂ : Fin 4}, k₁ ≠ k₂ →
      (p k₁ = p k₂ ∧ q k₁ ≠ q k₂) ∨ (q k₁ = q k₂ ∧ p k₁ ≠ p k₂) := by
    intro k₁ k₂ hne
    have h1 : (zeroSumRootVec (p k₁) (q k₁) : Fin 5 → ℚ) ⬝ᵥ
        (zeroSumRootVec (p k₂) (q k₂) : Fin 5 → ℚ) = 1 := by
      rw [← hφ k₁, ← hφ k₂, ← zeroSumForm_apply, ← zeroSumLattice_form, φ.map_app,
        zeroSumLattice_form, zeroSumForm_apply, zeroSumRootVec_dotProduct]
      have h01 : k₁.succ ≠ 0 := Fin.succ_ne_zero k₁
      have h02 : (0 : Fin 5) ≠ k₂.succ := (Fin.succ_ne_zero k₂).symm
      have h12 : k₁.succ ≠ k₂.succ := fun h ↦ hne (Fin.succ_injective _ h)
      simp [h01, h02, h12]
    exact (zeroSumRootVec_dotProduct_eq_one_iff (hpq k₁) (hpq k₂)).mp h1
  have hagree : ∀ (ε : ℤˣ) (σ : Equiv.Perm (Fin 5)),
      (∀ k : Fin 4, signedPermZeroSumIsometry ε σ (zeroSumRootVec 0 k.succ) =
        φ (zeroSumRootVec 0 k.succ)) →
      signedPermHom (ε, σ) = φ := by
    intro ε σ hgen
    apply Isometry.ext
    have hlin : (signedPermHom (ε, σ) : singleParityCheckCode ℚ (Fin 5) ≃ₗ[ℚ]
        singleParityCheckCode ℚ (Fin 5)).toLinearMap =
        (φ : singleParityCheckCode ℚ (Fin 5) ≃ₗ[ℚ]
          singleParityCheckCode ℚ (Fin 5)).toLinearMap := by
      apply (zeroSumBasis 4).ext
      intro i
      have hbasis_eq : zeroSumBasis 4 i = zeroSumRootVec i.castSucc i.succ := by
        apply Subtype.ext; funext j
        rw [coe_zeroSumBasis_apply, zeroSumSimpleRoot_apply, zeroSumRootVec_apply]
      rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, Isometry.coe_toLinearEquiv,
        Isometry.coe_toLinearEquiv, hbasis_eq]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · exact hgen 0
      · have hdiff : zeroSumRootVec k.succ.castSucc k.succ.succ =
            zeroSumRootVec 0 k.succ.succ - zeroSumRootVec 0 k.castSucc.succ := by
          apply Subtype.ext; funext j
          simp only [Submodule.coe_sub, Pi.sub_apply, zeroSumRootVec_apply, Fin.castSucc_succ]
          ring
        rw [hdiff, map_sub, map_sub]
        change signedPermZeroSumIsometry ε σ (zeroSumRootVec 0 k.succ.succ) -
            signedPermZeroSumIsometry ε σ (zeroSumRootVec 0 k.castSucc.succ) =
          φ (zeroSumRootVec 0 k.succ.succ) - φ (zeroSumRootVec 0 k.castSucc.succ)
        rw [hgen k.succ, hgen k.castSucc]
    exact fun x ↦ LinearMap.congr_fun hlin x
  rcases hdot (show (0 : Fin 4) ≠ 1 by decide) with ⟨hp01, hq01⟩ | ⟨hq01, hp01⟩
  · obtain ⟨σ, hσ0, hσk⟩ := rigidity_perm_of_shared_head hpq hdot hp01 hq01
    refine ⟨(1, σ), hagree 1 σ fun k ↦ ?_⟩
    rw [signedPermZeroSumIsometry_zeroSumRootVec, hφ k, hσ0, (hσk k).1, (hσk k).2]
    simp
  · obtain ⟨σ, hσ0, hσk⟩ := rigidity_perm_of_shared_head (fun k ↦ (hpq k).symm)
      (fun hne ↦ (hdot hne).symm) hq01 hp01
    refine ⟨(-1, σ), hagree (-1) σ fun k ↦ ?_⟩
    rw [signedPermZeroSumIsometry_zeroSumRootVec, hφ k, hσ0, (hσk k).1, (hσk k).2]
    simp

/-- **Isometry group of the coordinate $A_4$ root lattice**: canonical group isomorphism
$\{\pm 1\} \times S_5 \simeq^* \mathrm{O}(A_4)$ onto
`Isometry (zeroSumLattice 4) (zeroSumLattice 4)`. -/
noncomputable def isometryZeroSumLatticeFourMulEquiv :
    ℤˣ × Equiv.Perm (Fin 5) ≃* Isometry (zeroSumLattice 4) (zeroSumLattice 4) :=
  MulEquiv.ofBijective signedPermHom ⟨signedPermHom_injective, signedPermHom_surjective⟩

/-- Evaluation of `PaperLib.IntegralLattice.isometryZeroSumLatticeFourMulEquiv` on coordinates of a
vector in the zero-sum hyperplane. -/
@[simp]
theorem isometryZeroSumLatticeFourMulEquiv_apply (ε : ℤˣ) (σ : Equiv.Perm (Fin 5))
    (v : singleParityCheckCode ℚ (Fin 5)) (i : Fin 5) :
    (isometryZeroSumLatticeFourMulEquiv (ε, σ) v : Fin 5 → ℚ) i =
      ((ε : ℤ) : ℚ) * (v : Fin 5 → ℚ) (σ⁻¹ i) := by
  rw [isometryZeroSumLatticeFourMulEquiv]
  rfl

/-- **Isometry group of the simple-root $A_4$ lattice**: canonical group isomorphism
$\{\pm 1\} \times S_5 \simeq^* \mathrm{O}(\mathrm{typeARootLattice}\,4)$. -/
noncomputable def isometryTypeARootLatticeFourMulEquiv :
    ℤˣ × Equiv.Perm (Fin 5) ≃* Isometry (typeARootLattice 4) (typeARootLattice 4) :=
  isometryZeroSumLatticeFourMulEquiv.trans (typeAIsometryZeroSumLattice 4).conjMulEquiv.symm

/-- Evaluation of `PaperLib.IntegralLattice.isometryTypeARootLatticeFourMulEquiv` via conjugation
by `TauCeti.IntegralLattice.typeAIsometryZeroSumLattice 4`. -/
theorem isometryTypeARootLatticeFourMulEquiv_apply (p : ℤˣ × Equiv.Perm (Fin 5)) :
    isometryTypeARootLatticeFourMulEquiv p =
      (typeAIsometryZeroSumLattice 4).conjMulEquiv.symm
        (isometryZeroSumLatticeFourMulEquiv p) := by
  rw [isometryTypeARootLatticeFourMulEquiv]
  rfl

/-- The isometry group of `zeroSumLattice 4` has order $240$. -/
theorem card_isometry_zeroSumLattice_four :
    _root_.Nat.card (Isometry (zeroSumLattice 4) (zeroSumLattice 4)) = 240 := by
  rw [← _root_.Nat.card_congr isometryZeroSumLatticeFourMulEquiv.toEquiv, _root_.Nat.card_prod,
    _root_.Nat.card_eq_fintype_card, _root_.Nat.card_eq_fintype_card, Fintype.card_perm]
  decide

/-- **Order of the $A_4$ root lattice isometry group**: the full isometry group of
`TauCeti.IntegralLattice.typeARootLattice 4` has cardinality $240$. -/
theorem card_isometry_typeARootLattice_four :
    _root_.Nat.card (Isometry (typeARootLattice 4) (typeARootLattice 4)) = 240 := by
  rw [(typeAIsometryZeroSumLattice 4).natCard_isometry_eq]
  exact card_isometry_zeroSumLattice_four

end PaperLib.IntegralLattice

end A4LatticeBridge
