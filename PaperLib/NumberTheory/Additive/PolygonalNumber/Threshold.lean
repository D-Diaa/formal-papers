module

public import PaperLib.NumberTheory.Additive.PolygonalNumber.Defs

import PaperLib.NumberTheory.Additive.PolygonalNumber.Universal
import PaperLib.NumberTheory.QuadraticForm.TernaryDiagonal.Dickson

/-!
# Polygonal Universality Thresholds, $1+2+4$ Triangular Forms, and $A_4$ Multiple Sums

This module develops foundational results and threshold predicates for weighted generalized
$m$-gonal sums (`PaperLib.Nat.IsPolygonalRepresented`, `PaperLib.Nat.IsPolygonalUniversal`):

1. Universality of the ternary generalized triangular form $P_3(x) + 2 P_3(y) + 4 P_3(z)$,
   deduced from Dickson's classification of the exceptional set of $x^2 + y^2 + 2z^2$.
2. Representation of every nonnegative multiple $A(m - 2)k$ ($k \in \mathbb{N}$) by five equal
   copies $\sum_{j=0}^{4} A \, P_m(x_j)$ via universality of the $A_4$ quaternary quadratic form.
3. The Kane--Liu finiteness threshold predicate `PaperLib.Nat.IsPolygonalThreshold` and
   linear-growth threshold predicate `PaperLib.Nat.IsPolygonalLinearThreshold`, together with the
   unconditional lower bound $37 \le C$ witnessed by the quaternary pentagonal form
   $P_5 + P_5 + 11 P_5 + 33 P_5$.

## Main declarations

- `PaperLib.Nat.isPolygonalUniversal_three_one_two_four`:
  $P_3(x) + 2 P_3(y) + 4 P_3(z)$ is universal.
- `PaperLib.Nat.isPolygonalRepresented_five_const_mul_sub_two`:
  $\sum_{j=0}^{4} A \, P_m(x_j)$ represents $(A : \mathbb{Z})((m : \mathbb{Z}) - 2)(k : \mathbb{Z})$
  for every $m, A, k \in \mathbb{N}$.
- `PaperLib.Nat.IsPolygonalThreshold`, `PaperLib.Nat.isPolygonalThreshold_def`,
  `PaperLib.Nat.isPolygonalThreshold_iff`, `PaperLib.Nat.IsPolygonalThreshold.universal`,
  `PaperLib.Nat.IsPolygonalThreshold.mono`, `PaperLib.Nat.IsPolygonalLinearThreshold`,
  `PaperLib.Nat.isPolygonalLinearThreshold_def`, `PaperLib.Nat.isPolygonalLinearThreshold_iff`,
  `PaperLib.Nat.IsPolygonalLinearThreshold.threshold`,
  `PaperLib.Nat.IsPolygonalLinearThreshold.universal`,
  `PaperLib.Nat.thirty_seven_le_of_isPolygonalLinearThreshold`:
  universality threshold predicates and the sharp linear-threshold lower bound $37 \le C$.

## References

* [M. B. Nathanson, *Additive Number Theory*][nathanson_1996_additive_bases], Springer, 1996.
* [E. Grosswald, *Representations of Integers as Sums of Squares*][grosswald_1985_sums_of_squares],
  Springer, 1985.
* [M. Bhargava, *On the Conway-Schneeberger fifteen theorem*][bhargava_2000_fifteen_theorem],
  in *Quadratic Forms and Their Applications*, Contemp. Math. 272, AMS, 2000.
* [R. K. Guy, *Every Number is Expressible as the Sum of How Many Polygonal
  Numbers?*][guy_1994_polygonal_numbers], Amer. Math. Monthly 101 (1994), 169–172.
* [R. K. Guy, *Unsolved Problems in Number Theory*][guy_2004_upnt], 3rd ed., Springer, 2004.
-/

public section

namespace PaperLib.Nat

section ClassicalPrerequisites

private lemma odd_sq_emod_eight_zero_one_four (u : ℤ) :
    u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 ∨ u ^ 2 % 8 = 4 := by
  rw [sq, _root_.Int.mul_emod]
  have h0 : 0 ≤ u % 8 := _root_.Int.emod_nonneg u (by decide)
  have h8 : u % 8 < 8 := _root_.Int.emod_lt_of_pos u (by decide)
  interval_cases u % 8 <;> decide

private lemma odd_of_sq_emod_eight_eq_one {u : ℤ} (hu : u ^ 2 % 8 = 1) : Odd u := by
  rw [_root_.Int.odd_iff, show u % 2 = (u % 8) % 2 by omega]
  rw [sq, _root_.Int.mul_emod] at hu
  have h0 : 0 ≤ u % 8 := _root_.Int.emod_nonneg u (by decide)
  have h8 : u % 8 < 8 := _root_.Int.emod_lt_of_pos u (by decide)
  interval_cases u % 8 <;> simp at hu ⊢

private lemma half_odd_of_sq_emod_eight_eq_four {u : ℤ} (hu : u ^ 2 % 8 = 4) :
    ∃ d : ℤ, u = 2 * d ∧ Odd d := by
  have h4 : u % 8 = 2 ∨ u % 8 = 6 := by
    rw [sq, _root_.Int.mul_emod] at hu
    have h0 : 0 ≤ u % 8 := _root_.Int.emod_nonneg u (by decide)
    have h8 : u % 8 < 8 := _root_.Int.emod_lt_of_pos u (by decide)
    interval_cases u % 8 <;> simp at hu ⊢
  refine ⟨u / 2, by omega, ?_⟩
  rw [_root_.Int.odd_iff]
  omega

/-- The ternary generalized triangular form $P_3(x) + 2 P_3(y) + 4 P_3(z)$ is universal. -/
theorem isPolygonalUniversal_three_one_two_four : IsPolygonalUniversal 3 ![1, 2, 4] := by
  rw [isPolygonalUniversal_iff]
  intro n _
  have hnot_ex : ¬ (8 * n + 7) ∈ _root_.Nat.diagTernaryExceptionalSet 1 1 2 := by
    rw [_root_.Nat.diagTernaryExceptionalSet_one_one_two]
    rintro ⟨k, l, hkl⟩
    have heven : 2 ∣ 4 ^ k * (16 * l + 14) := by
      refine dvd_mul_of_dvd_right ⟨8 * l + 7, by ring⟩ _
    rw [← hkl] at heven
    omega
  have hrepr : _root_.Nat.IsDiagTernaryRepr 1 1 2 (8 * n + 7) := by
    by_contra hno
    exact hnot_ex (_root_.Nat.mem_diagTernaryExceptionalSet_iff.mpr hno)
  obtain ⟨a, b, c, habc⟩ := (_root_.Nat.isDiagTernaryRepr_iff 1 1 2 (8 * n + 7)).mp hrepr
  have habc' : a ^ 2 + b ^ 2 + 2 * c ^ 2 = 8 * (n : ℤ) + 7 := by
    push_cast at habc; linarith
  have ha8 := odd_sq_emod_eight_zero_one_four a
  have hb8 := odd_sq_emod_eight_zero_one_four b
  have hc8 := odd_sq_emod_eight_zero_one_four c
  have hmod8 : (a ^ 2 + b ^ 2 + 2 * c ^ 2) % 8 = 7 := by omega
  have hc_odd : Odd c := by
    have hc1 : c ^ 2 % 8 = 1 := by
      rcases ha8 with ha | ha | ha <;> rcases hb8 with hb | hb | hb <;>
        rcases hc8 with hc | hc | hc <;> omega
    exact odd_of_sq_emod_eight_eq_one hc1
  have hab_cases : (a ^ 2 % 8 = 1 ∧ b ^ 2 % 8 = 4) ∨ (a ^ 2 % 8 = 4 ∧ b ^ 2 % 8 = 1) := by
    rcases ha8 with ha | ha | ha <;> rcases hb8 with hb | hb | hb <;>
      rcases hc8 with hc | hc | hc <;> omega
  have hnorm : ∃ u v : ℤ, Odd u ∧ Odd v ∧ u ^ 2 + 2 * c ^ 2 + 4 * v ^ 2 = 8 * (n : ℤ) + 7 := by
    rcases hab_cases with ⟨ha1, hb4⟩ | ⟨ha4, hb1⟩
    · obtain ⟨v, rfl, hv⟩ := half_odd_of_sq_emod_eight_eq_four hb4
      exact ⟨a, v, odd_of_sq_emod_eight_eq_one ha1, hv, by linear_combination habc'⟩
    · obtain ⟨v, rfl, hv⟩ := half_odd_of_sq_emod_eight_eq_four ha4
      exact ⟨b, v, odd_of_sq_emod_eight_eq_one hb1, hv, by linear_combination habc'⟩
  obtain ⟨u, v, hu, hv, huvc⟩ := hnorm
  have htri : ∀ {w : ℤ}, Odd w → ∃ x : ℤ, 8 * genPolygonal 3 x + 1 = w ^ 2 := by
    intro w hw
    rcases hw with ⟨t, rfl⟩
    exact ⟨t, by rw [eight_mul_genPolygonal_three_add_one]⟩
  obtain ⟨x, hx⟩ := htri hu
  obtain ⟨y, hy⟩ := htri hc_odd
  obtain ⟨z, hz⟩ := htri hv
  rw [isPolygonalRepresented_iff]
  refine ⟨![x, y, z], ?_⟩
  rw [weightedPolygonalSum_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    _root_.Nat.cast_one, one_mul, _root_.Nat.cast_ofNat]
  linarith

/-- For every $m, A, k \in \mathbb{N}$, the five-term constant-weight $m$-gonal form
$\sum_{j=0}^{4} A \, P_m(x_j)$ represents $(A : \mathbb{Z})((m : \mathbb{Z}) - 2)(k : \mathbb{Z})$.
-/
theorem isPolygonalRepresented_five_const_mul_sub_two (m A k : ℕ) :
    IsPolygonalRepresented m (fun _ : Fin 5 ↦ A) ((A : ℤ) * ((m : ℤ) - 2) * (k : ℤ)) := by
  obtain ⟨y, hy⟩ := PaperLib.Int.exists_a4QuadForm_eq k
  have hy2 := PaperLib.Int.two_mul_a4QuadForm y
  rw [hy] at hy2
  let x : Fin 5 → ℤ := ![y 0, y 1, y 2, y 3, -(y 0 + y 1 + y 2 + y 3)]
  have hxsum : ∑ j : Fin 5, x j = 0 := by
    rw [Fin.sum_univ_five]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hxsq : ∑ j : Fin 5, x j ^ 2 = 2 * (k : ℤ) := by
    rw [Fin.sum_univ_five]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  have hsum2 :
      2 * ∑ j : Fin 5, genPolygonal m (x j) =
        ((m : ℤ) - 2) * ∑ j : Fin 5, x j ^ 2 - ((m : ℤ) - 4) * ∑ j : Fin 5, x j := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact two_mul_genPolygonal m (x j)
  rw [hxsum, hxsq, mul_zero, sub_zero] at hsum2
  have hsum1 : ∑ j : Fin 5, genPolygonal m (x j) = ((m : ℤ) - 2) * (k : ℤ) := by linarith
  rw [isPolygonalRepresented_iff]
  refine ⟨x, ?_⟩
  rw [weightedPolygonalSum_def, ← Finset.mul_sum, hsum1]
  ring

end ClassicalPrerequisites

section FinitenessThresholds

/-- $N$ is a universality threshold for positive nondecreasing generalized $m$-gonal forms if every
weighted sum $\sum_{j=0}^{\ell-1} a_j P_m(x_j)$ with $0 < a_0 \le \cdots \le a_{\ell-1}$ that
represents every positive integer $n \le N$ is universal. -/
@[expose]
def IsPolygonalThreshold (m N : ℕ) : Prop :=
  ∀ (ℓ : ℕ) (a : Fin ℓ → ℕ),
    (∀ i, 0 < a i) → Monotone a →
    (∀ n : ℕ, 0 < n → n ≤ N → IsPolygonalRepresented m a (n : ℤ)) →
    IsPolygonalUniversal m a

/-- Defining formula for `PaperLib.Nat.IsPolygonalThreshold`. -/
theorem isPolygonalThreshold_def (m N : ℕ) :
    IsPolygonalThreshold m N =
      (∀ (ℓ : ℕ) (a : Fin ℓ → ℕ), (∀ i, 0 < a i) → Monotone a →
        (∀ n : ℕ, 0 < n → n ≤ N → IsPolygonalRepresented m a (n : ℤ)) →
        IsPolygonalUniversal m a) := rfl

/-- Unfolding characterization of `PaperLib.Nat.IsPolygonalThreshold`. -/
@[grind =]
theorem isPolygonalThreshold_iff (m N : ℕ) :
    IsPolygonalThreshold m N ↔
      ∀ (ℓ : ℕ) (a : Fin ℓ → ℕ), (∀ i, 0 < a i) → Monotone a →
        (∀ n : ℕ, 0 < n → n ≤ N → IsPolygonalRepresented m a (n : ℤ)) →
        IsPolygonalUniversal m a := Iff.rfl

/-- Applying a polygonal universality threshold `IsPolygonalThreshold m N` to conclude
universality of a positive nondecreasing $m$-gonal form. -/
theorem IsPolygonalThreshold.universal {m N ℓ : ℕ} (hT : IsPolygonalThreshold m N)
    {a : Fin ℓ → ℕ} (hpos : ∀ i, 0 < a i) (hmono : Monotone a)
    (hrep : ∀ n : ℕ, 0 < n → n ≤ N → IsPolygonalRepresented m a (n : ℤ)) :
    IsPolygonalUniversal m a :=
  hT ℓ a hpos hmono hrep

/-- `PaperLib.Nat.IsPolygonalThreshold` is monotone increasing in the threshold bound $N$. -/
theorem IsPolygonalThreshold.mono {m N₁ N₂ : ℕ} (h : N₁ ≤ N₂)
    (hT : IsPolygonalThreshold m N₁) : IsPolygonalThreshold m N₂ :=
  fun ℓ a hpos hmono hrep ↦ hT ℓ a hpos hmono fun n hn0 hn1 ↦ hrep n hn0 (le_trans hn1 h)

/-- $C$ is a linear universality threshold slope for generalized polygonal forms if for every
$m \ge 3$, $C(m - 2)$ is a universality threshold for positive nondecreasing generalized $m$-gonal
forms. -/
@[expose]
def IsPolygonalLinearThreshold (C : ℕ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → IsPolygonalThreshold m (C * (m - 2))

/-- Defining formula for `PaperLib.Nat.IsPolygonalLinearThreshold`. -/
theorem isPolygonalLinearThreshold_def (C : ℕ) :
    IsPolygonalLinearThreshold C =
      (∀ m : ℕ, 3 ≤ m → IsPolygonalThreshold m (C * (m - 2))) := rfl

/-- Unfolding characterization of `PaperLib.Nat.IsPolygonalLinearThreshold`. -/
@[grind =]
theorem isPolygonalLinearThreshold_iff (C : ℕ) :
    IsPolygonalLinearThreshold C ↔
      ∀ m : ℕ, 3 ≤ m → IsPolygonalThreshold m (C * (m - 2)) := Iff.rfl

/-- Extracting the $m$-gonal threshold from `PaperLib.Nat.IsPolygonalLinearThreshold`. -/
theorem IsPolygonalLinearThreshold.threshold {C : ℕ} (hC : IsPolygonalLinearThreshold C)
    {m : ℕ} (hm : 3 ≤ m) : IsPolygonalThreshold m (C * (m - 2)) :=
  hC m hm

/-- Applying `PaperLib.Nat.IsPolygonalLinearThreshold` directly to conclude universality from
representability up to $C(m - 2)$. -/
theorem IsPolygonalLinearThreshold.universal {C : ℕ} (hC : IsPolygonalLinearThreshold C)
    {m : ℕ} (hm : 3 ≤ m) {ℓ : ℕ} {a : Fin ℓ → ℕ} (hpos : ∀ i, 0 < a i) (hmono : Monotone a)
    (hrep : ∀ n : ℕ, 0 < n → n ≤ C * (m - 2) → IsPolygonalRepresented m a (n : ℤ)) :
    IsPolygonalUniversal m a :=
  (hC m hm).universal hpos hmono hrep

private lemma genPolygonal_five_ge_117_of_lt_neg_eight_or_gt_eight {x : ℤ}
    (hx : x < -8 ∨ 8 < x) : 117 ≤ genPolygonal 5 x := by
  have h5 := two_mul_genPolygonal 5 x
  push_cast at h5
  rcases hx with hlo | hhi <;> nlinarith

private lemma genPolygonal_five_ge_10_of_lt_neg_two_or_gt_two {x : ℤ}
    (hx : x < -2 ∨ 2 < x) : 10 ≤ genPolygonal 5 x := by
  have h5 := two_mul_genPolygonal 5 x
  push_cast at h5
  rcases hx with hlo | hhi <;> nlinarith

private lemma genPolygonal_five_ge_4_of_lt_neg_one_or_gt_one {x : ℤ}
    (hx : x < -1 ∨ 1 < x) : 4 ≤ genPolygonal 5 x := by
  have h5 := two_mul_genPolygonal 5 x
  push_cast at h5
  rcases hx with hlo | hhi <;> nlinarith

private lemma pentagonal_1_1_11_33_not_109 :
    ¬ IsPolygonalRepresented 5 ![1, 1, 11, 33] 109 := by
  rw [isPolygonalRepresented_iff]
  rintro ⟨x, hx⟩
  rw [weightedPolygonalSum_def, Fin.sum_univ_four] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    _root_.Nat.cast_one, one_mul, _root_.Nat.cast_ofNat] at hx
  have hp0 : 0 ≤ genPolygonal 5 (x 0) := genPolygonal_nonneg (by decide) _
  have hp1 : 0 ≤ genPolygonal 5 (x 1) := genPolygonal_nonneg (by decide) _
  have hp2 : 0 ≤ genPolygonal 5 (x 2) := genPolygonal_nonneg (by decide) _
  have hp3 : 0 ≤ genPolygonal 5 (x 3) := genPolygonal_nonneg (by decide) _
  have hx0_le : -8 ≤ x 0 ∧ x 0 ≤ 8 := by
    by_contra h
    have := genPolygonal_five_ge_117_of_lt_neg_eight_or_gt_eight (by omega : x 0 < -8 ∨ 8 < x 0)
    linarith
  have hx1_le : -8 ≤ x 1 ∧ x 1 ≤ 8 := by
    by_contra h
    have := genPolygonal_five_ge_117_of_lt_neg_eight_or_gt_eight (by omega : x 1 < -8 ∨ 8 < x 1)
    linarith
  have hx2_le : -2 ≤ x 2 ∧ x 2 ≤ 2 := by
    by_contra h
    have := genPolygonal_five_ge_10_of_lt_neg_two_or_gt_two (by omega : x 2 < -2 ∨ 2 < x 2)
    linarith
  have hx3_le : -1 ≤ x 3 ∧ x 3 ≤ 1 := by
    by_contra h
    have := genPolygonal_five_ge_4_of_lt_neg_one_or_gt_one (by omega : x 3 < -1 ∨ 1 < x 3)
    linarith
  have hsmall : ∀ t : ℤ, genPolygonal 5 t = (3 * t ^ 2 - t) / 2 := fun t ↦ by
    rw [genPolygonal_five_eq]; ring_nf
  rw [hsmall (x 0), hsmall (x 1), hsmall (x 2), hsmall (x 3)] at hx
  have htail_chk : ∀ a ∈ Finset.Icc (-2 : ℤ) 2, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
      (3 * a ^ 2 - a) / 2 + 3 * ((3 * b ^ 2 - b) / 2) ∈
        ({0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13} : Finset ℤ) := by
    decide
  have htail := htail_chk (x 2) (Finset.mem_Icc.mpr hx2_le) (x 3) (Finset.mem_Icc.mpr hx3_le)
  have hbad_chk : ∀ p ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13} : Finset ℤ),
      109 - 11 * p ∈ ({109, 98, 87, 76, 65, 54, 43, 32, 21} : Finset ℤ) ∨ 109 - 11 * p < 0 := by
    decide
  have hsum_mem :
      (3 * (x 0) ^ 2 - x 0) / 2 + (3 * (x 1) ^ 2 - x 1) / 2 ∈
        ({109, 98, 87, 76, 65, 54, 43, 32, 21} : Finset ℤ) := by
    have h0' : 0 ≤ (3 * (x 0) ^ 2 - x 0) / 2 := by rw [← hsmall (x 0)]; exact hp0
    have h1' : 0 ≤ (3 * (x 1) ^ 2 - x 1) / 2 := by rw [← hsmall (x 1)]; exact hp1
    have heq : (3 * (x 0) ^ 2 - x 0) / 2 + (3 * (x 1) ^ 2 - x 1) / 2 =
        109 - 11 * ((3 * (x 2) ^ 2 - x 2) / 2 + 3 * ((3 * (x 3) ^ 2 - x 3) / 2)) := by
      linarith
    rcases hbad_chk _ htail with hm | hlt
    · rwa [heq]
    · linarith
  have hbox_vals : ∀ t ∈ Finset.Icc (-8 : ℤ) 8,
      (3 * t ^ 2 - t) / 2 ∈
        ({0, 1, 2, 5, 7, 12, 15, 22, 26, 35, 40, 51, 57, 70, 77, 92, 100} : Finset ℤ) := by
    decide
  have ha_mem := hbox_vals (x 0) (Finset.mem_Icc.mpr hx0_le)
  have hb_mem := hbox_vals (x 1) (Finset.mem_Icc.mpr hx1_le)
  have hchk1 : ∀ a ∈ ({0, 1, 2, 5, 7, 12, 15, 22, 26} : Finset ℤ),
      ∀ b ∈ ({0, 1, 2, 5, 7, 12, 15, 22, 26, 35, 40, 51, 57, 70, 77, 92, 100} : Finset ℤ),
        a + b ∉ ({109, 98, 87, 76, 65, 54, 43, 32, 21} : Finset ℤ) := by
    decide
  have hchk2 : ∀ a ∈ ({35, 40, 51, 57, 70, 77, 92, 100} : Finset ℤ),
      ∀ b ∈ ({0, 1, 2, 5, 7, 12, 15, 22, 26, 35, 40, 51, 57, 70, 77, 92, 100} : Finset ℤ),
        a + b ∉ ({109, 98, 87, 76, 65, 54, 43, 32, 21} : Finset ℤ) := by
    decide
  have ha_split :
      (3 * (x 0) ^ 2 - x 0) / 2 ∈ ({0, 1, 2, 5, 7, 12, 15, 22, 26} : Finset ℤ) ∨
      (3 * (x 0) ^ 2 - x 0) / 2 ∈ ({35, 40, 51, 57, 70, 77, 92, 100} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem ⊢
    omega
  rcases ha_split with ha1 | ha2
  · exact hchk1 _ ha1 _ hb_mem hsum_mem
  · exact hchk2 _ ha2 _ hb_mem hsum_mem

private def pentTail11 (q : ℕ) : ℤ × ℤ :=
  match q with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (-1, 0)
  | 3 => (0, 1)
  | 4 => (1, 1)
  | 5 => (-1, 1)
  | 6 => (0, -1)
  | 7 => (-2, 0)
  | 8 => (-1, -1)
  | _ => (0, 0)

private def pentPairRem11 (r : ℕ) : ℤ × ℤ :=
  match r with
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | 3 => (-1, 1)
  | 4 => (-1, -1)
  | 5 => (0, 2)
  | 6 => (1, 2)
  | 7 => (-2, 0)
  | 8 => (-2, 1)
  | 9 => (-2, -1)
  | 10 => (2, 2)
  | 12 => (-2, 2)
  | 13 => (1, 3)
  | 14 => (-2, -2)
  | 15 => (-3, 0)
  | 16 => (-3, 1)
  | 17 => (-3, -1)
  | 19 => (-2, 3)
  | 20 => (-3, 2)
  | 22 => (-3, -2)
  | 29 => (-2, 4)
  | _ => (0, 0)

private lemma pentTail11_spec :
    ∀ q ∈ Finset.range 9,
      genPolygonal 5 (pentTail11 q).1 + 3 * genPolygonal 5 (pentTail11 q).2 = (q : ℤ) := by
  decide

private lemma pentPairRem11_spec :
    ∀ r ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 22, 29} :
        Finset ℕ),
      genPolygonal 5 (pentPairRem11 r).1 + genPolygonal 5 (pentPairRem11 r).2 = (r : ℤ) := by
  decide

private lemma pentagonal_1_1_11_33_rep_le_108 {n : ℕ} (hn1 : n ≤ 108) :
    IsPolygonalRepresented 5 ![1, 1, 11, 33] (n : ℤ) := by
  let q : ℕ := if n = 99 ∨ n = 106 then 7 else if n ≤ 98 then n / 11 else 8
  let r : ℕ := n - 11 * q
  have hq : q ∈ Finset.range 9 := by
    simp only [q, Finset.mem_range]; split_ifs <;> omega
  have hr :
      r ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 22, 29} :
        Finset ℕ) := by
    simp only [q, r, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  have hnr : 11 * (q : ℤ) + (r : ℤ) = (n : ℤ) := by
    simp only [q, r]; split_ifs <;> omega
  have hT := pentTail11_spec q hq
  have hR := pentPairRem11_spec r hr
  rw [isPolygonalRepresented_iff]
  refine ⟨![(pentPairRem11 r).1, (pentPairRem11 r).2, (pentTail11 q).1, (pentTail11 q).2], ?_⟩
  rw [weightedPolygonalSum_def, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    _root_.Nat.cast_one, one_mul, _root_.Nat.cast_ofNat]
  linarith

/-- Every constant $C$ satisfying `PaperLib.Nat.IsPolygonalLinearThreshold C` must satisfy
$37 \le C$, witnessed by the generalized pentagonal form $P_5 + P_5 + 11 P_5 + 33 P_5$ which
represents all positive integers up to $108 = 36 \cdot (5 - 2)$ while omitting $109$. -/
theorem thirty_seven_le_of_isPolygonalLinearThreshold {C : ℕ}
    (hC : IsPolygonalLinearThreshold C) : 37 ≤ C := by
  by_contra hlt
  have hrep : ∀ n : ℕ, 0 < n → n ≤ C * (5 - 2) → IsPolygonalRepresented 5 ![1, 1, 11, 33] n :=
    fun n _ hnC ↦ pentagonal_1_1_11_33_rep_le_108 (by omega)
  have huniv : IsPolygonalUniversal 5 ![1, 1, 11, 33] := by
    refine (hC 5 (by decide)).universal ?_ ?_ hrep
    · intro i; fin_cases i <;> decide
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  exact pentagonal_1_1_11_33_not_109 (huniv 109 (by decide))

end FinitenessThresholds

end PaperLib.Nat
