module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.DiophantineApproximation.BombieriPilaDet
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.NumberTheory.Bertrand

/-!
# Uniform Bombieri--Pila / Heath-Brown Determinant Bound for Affine Plane Curves

This module proves the uniform Bombieri--Pila / Heath-Brown determinant-method upper bound for
integer points in `[0, N]^2` lying on an affine plane curve over `ℚ`, together with the
no-linear-factor corollary and active positive/sharpness witnesses, unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Canonical box-point API (`MvPolynomial`)**:
  - `MvPolynomial.affineBoxPoints`: the finite set of pairs `(x, y) ∈ {0, …, N}^2` satisfying
    `F.eval ![(x : ℚ), (y : ℚ)] = 0`.
  - `MvPolynomial.affineBoxPoints_def`, `MvPolynomial.mem_affineBoxPoints_iff`,
    `MvPolynomial.card_affineBoxPoints_mul_le`, `MvPolynomial.affineBoxPoints_C_mul`.
- **Uniform Bombieri--Pila / Heath-Brown theorems (`MvPolynomial`)**:
  - `MvPolynomial.exists_card_affineBoxPoints_le_of_irreducible`: for every degree `r ≥ 2` and
    every `ε > 0`, there exists `C > 0` (depending **only** on `r` and `ε`) such that for every
    irreducible `F : MvPolynomial (Fin 2) ℚ` with `F.totalDegree = r` and every `N ≥ 1`,
    `((F.affineBoxPoints N).card : ℝ) ≤ C * (N : ℝ) ^ (1 / (r : ℝ) + ε)`.
  - `MvPolynomial.exists_card_affineBoxPoints_le_of_no_linear_factor`: for every degree bound `d`
    and every `ε > 0`, there exists `C > 0` (depending **only** on `d` and `ε`) such that for
    every nonzero `F : MvPolynomial (Fin 2) ℚ` with `F.totalDegree ≤ d` having no degree-1 factor
    in `ℚ[X, Y]` and every `N ≥ 1`,
    `((F.affineBoxPoints N).card : ℝ) ≤ C * (N : ℝ) ^ (1 / (2 : ℝ) + ε)`.
- **Active positive and sharpness witnesses (`MvPolynomial`)**:
  - `MvPolynomial.irreducible_parabola`, `MvPolynomial.totalDegree_parabola`,
    `MvPolynomial.parabola_card_affineBoxPoints_ge`: `X 1 - X 0 ^ 2` is irreducible of total
    degree `2` and has at least `Nat.sqrt N + 1` box points in `[0, N]^2`.
  - `MvPolynomial.irreducible_diagonal`, `MvPolynomial.totalDegree_diagonal`,
    `MvPolynomial.diagonal_card_affineBoxPoints_eq`,
    `MvPolynomial.not_exists_sublinear_bound_diagonal`: `X 0 - X 1` is irreducible of total
    degree `1` with `N + 1` box points in `[0, N]^2`, refuting any `C * N ^ (1 / 2 + 1 / 4)`
    bound and proving sharpness of the `r ≥ 2` / no-linear-factor hypothesis.
-/

@[expose] public section

open scoped Polynomial

namespace MvPolynomial

/-! ### Part 1: Canonical Box-Point API -/

section BoxPointsAPI

/-- The finite set of nonnegative integer lattice points `(x, y) ∈ {0, …, N}^2` lying on the
affine plane curve `F(x, y) = 0`. -/
noncomputable def affineBoxPoints (F : MvPolynomial (Fin 2) ℚ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 0 N ×ˢ Finset.Icc 0 N).filter fun p ↦ F.eval ![(p.1 : ℚ), (p.2 : ℚ)] = 0

/-- Unfolding equation for `MvPolynomial.affineBoxPoints`. -/
theorem affineBoxPoints_def (F : MvPolynomial (Fin 2) ℚ) (N : ℕ) :
    affineBoxPoints F N =
      (Finset.Icc 0 N ×ˢ Finset.Icc 0 N).filter fun p ↦ F.eval ![(p.1 : ℚ), (p.2 : ℚ)] = 0 := rfl

/-- Membership characterization for `MvPolynomial.affineBoxPoints`. -/
@[simp, grind =]
theorem mem_affineBoxPoints_iff {F : MvPolynomial (Fin 2) ℚ} {N : ℕ} {p : ℕ × ℕ} :
    p ∈ affineBoxPoints F N ↔ p.1 ≤ N ∧ p.2 ≤ N ∧ F.eval ![(p.1 : ℚ), (p.2 : ℚ)] = 0 := by
  simp only [affineBoxPoints, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Nat.zero_le, true_and, and_assoc]

/-- Subadditivity of `affineBoxPoints` cardinality under polynomial multiplication. -/
theorem card_affineBoxPoints_mul_le (F G : MvPolynomial (Fin 2) ℚ) (N : ℕ) :
    (affineBoxPoints (F * G) N).card ≤ (affineBoxPoints F N).card + (affineBoxPoints G N).card := by
  classical
  have hsub : affineBoxPoints (F * G) N ⊆ affineBoxPoints F N ∪ affineBoxPoints G N := by
    intro p hp
    rcases mem_affineBoxPoints_iff.mp hp with ⟨h1, h2, hev⟩
    rw [eval_mul, mul_eq_zero] at hev
    rw [Finset.mem_union, mem_affineBoxPoints_iff, mem_affineBoxPoints_iff]
    rcases hev with hF | hG
    · exact Or.inl ⟨h1, h2, hF⟩
    · exact Or.inr ⟨h1, h2, hG⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Invariance of `affineBoxPoints` under multiplication by a nonzero rational scalar. -/
theorem affineBoxPoints_C_mul {c : ℚ} (hc : c ≠ 0) (F : MvPolynomial (Fin 2) ℚ) (N : ℕ) :
    affineBoxPoints (C c * F) N = affineBoxPoints F N := by
  ext p
  simp [mem_affineBoxPoints_iff, eval_mul, eval_C, hc]

end BoxPointsAPI

/-! ### Part 2: Affine Monomial Basis Combinatorics, Bertrand Prime Pool, and Mod-`p` Zeros -/

section MonomialBasisAndPrimes

private noncomputable def affineMonomialBasis (d D : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (NumberField.monomialBox 2 D).filter fun m ↦ m 0 < d

private lemma mem_affineMonomialBasis {d D : ℕ} {m : Fin 2 →₀ ℕ} :
    m ∈ affineMonomialBasis d D ↔ m 0 + m 1 ≤ D ∧ m 0 < d := by
  simp only [affineMonomialBasis, Finset.mem_filter, NumberField.mem_monomialBox,
    Finsupp.degree_eq_sum, Fin.sum_univ_two]

private lemma card_affineMonomialBasis {d D : ℕ} (hdD : d ≤ D) :
    (affineMonomialBasis d D).card = d * (D + 1) - d * (d - 1) / 2 := by
  classical
  have hpart : (affineMonomialBasis d D).card =
      ∑ a ∈ Finset.range d, ((affineMonomialBasis d D).filter fun m ↦ m 0 = a).card :=
    Finset.card_eq_sum_card_fiberwise fun m hm ↦
      Finset.mem_range.mpr (mem_affineMonomialBasis.mp hm).2
  have hfiber : ∀ a ∈ Finset.range d,
      ((affineMonomialBasis d D).filter fun m ↦ m 0 = a).card = D + 1 - a := by
    intro a ha
    have ha_lt : a < d := Finset.mem_range.mp ha
    rw [← Finset.card_range (D + 1 - a)]
    refine Finset.card_bij (fun m _ ↦ m 1) ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmB, hm0⟩
      have hdeg := (mem_affineMonomialBasis.mp hmB).1
      rw [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ hEq
      ext i; fin_cases i
      · exact (Finset.mem_filter.mp hm₁).2.trans (Finset.mem_filter.mp hm₂).2.symm
      · exact hEq
    · intro b hb
      have hb_lt : b < D + 1 - a := Finset.mem_range.mp hb
      refine ⟨Finsupp.single 0 a + Finsupp.single 1 b, ?_, by simp⟩
      rw [Finset.mem_filter, mem_affineMonomialBasis]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
      exact ⟨⟨by omega, ha_lt⟩, trivial⟩
  rw [hpart, Finset.sum_congr rfl hfiber]
  have hsum_add : (∑ a ∈ Finset.range d, (D + 1 - a)) + ∑ a ∈ Finset.range d, a =
      ∑ _a ∈ Finset.range d, (D + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a ha ↦ by have := Finset.mem_range.mp ha; omega
  rw [Finset.sum_range_id, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_add
  exact Nat.eq_sub_of_add_eq hsum_add

private lemma two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (n + 1), by nlinarith⟩
  · exact ⟨n * (k + 1), by nlinarith⟩

private lemma sum_degree_affineMonomialBasis_le (d D : ℕ) :
    ∑ m ∈ affineMonomialBasis d D, (m 0 + m 1) ≤ d * D * (D + 1) / 2 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin 2 →₀ ℕ ↦ m 0)
    (fun m hm ↦ Finset.mem_range.mpr (mem_affineMonomialBasis.mp hm).2)]
  have hfiber : ∀ a ∈ Finset.range d,
      ∑ m ∈ (affineMonomialBasis d D).filter (fun m ↦ m 0 = a), (m 0 + m 1) ≤
        D * (D + 1) / 2 := fun a _ ↦ by
    let fa := (affineMonomialBasis d D).filter (fun m ↦ m 0 = a)
    have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ ↦ m 0 + m 1) (fa : Set (Fin 2 →₀ ℕ)) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h01 := (Finset.mem_filter.mp hm₁).2
      have h02 := (Finset.mem_filter.mp hm₂).2
      have h1 : m₁ 1 = m₂ 1 := by dsimp only at heq; omega
      ext i
      fin_cases i
      · exact h01.trans h02.symm
      · exact h1
    have himg : fa.image (fun m : Fin 2 →₀ ℕ ↦ m 0 + m 1) ⊆ Finset.range (D + 1) := by
      intro k hk; rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
      have hdeg := (mem_affineMonomialBasis.mp (Finset.mem_filter.mp hm).1).1
      rw [Finset.mem_range]; omega
    calc ∑ m ∈ fa, (m 0 + m 1)
      _ = ∑ k ∈ fa.image (fun m : Fin 2 →₀ ℕ ↦ m 0 + m 1), id k :=
          (Finset.sum_image (f := id) hinj).symm
      _ ≤ ∑ k ∈ Finset.range (D + 1), k := Finset.sum_le_sum_of_subset himg
      _ = D * (D + 1) / 2 := by rw [Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  calc ∑ a ∈ Finset.range d,
        ∑ m ∈ (affineMonomialBasis d D).filter (fun m ↦ m 0 = a), (m 0 + m 1)
    _ ≤ ∑ _a ∈ Finset.range d, (D * (D + 1) / 2) := Finset.sum_le_sum hfiber
    _ = d * (D * (D + 1) / 2) := by simp
    _ ≤ d * D * (D + 1) / 2 := by
        rcases two_dvd_mul_succ D with ⟨t, ht⟩
        rw [ht, Nat.mul_div_cancel_left _ (by norm_num)]
        rw [show d * D * (D + 1) = 2 * (d * t) by
          calc d * D * (D + 1) = d * (D * (D + 1)) := by ring
            _ = d * (2 * t) := by rw [ht]
            _ = 2 * (d * t) := by ring, Nat.mul_div_cancel_left _ (by norm_num)]

private lemma exists_affine_aux_degree {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, d ≤ D ∧
      2 ≤ (affineMonomialBasis d D).card ∧
      0 < (affineMonomialBasis d D).card * ((affineMonomialBasis d D).card - 1) / 2 ∧
      ((∑ m ∈ affineMonomialBasis d D, (m 0 + m 1) : ℕ) : ℝ) /
        (((affineMonomialBasis d D).card * ((affineMonomialBasis d D).card - 1) / 2 : ℕ) : ℝ) <
        1 / (d : ℝ) + ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt ((4 * (d : ℝ) + 8) / (ε * (d : ℝ)) + 2 * (d : ℝ) + 4)
  let D : ℕ := max D₀ (2 * d + 4)
  have hD_ge_d : d ≤ D := by omega
  have hD_ge_2d : 2 * d + 4 ≤ D := le_max_right _ _
  have hD_gt : (4 * (d : ℝ) + 8) / (ε * (d : ℝ)) + 2 * (d : ℝ) + 4 < (D : ℝ) :=
    lt_of_lt_of_le hD₀ (by exact_mod_cast le_max_left D₀ (2 * d + 4))
  set s := (affineMonomialBasis d D).card
  have hs_eq : s = d * (D + 1) - d * (d - 1) / 2 := card_affineMonomialBasis hD_ge_d
  have hs_ge : d * (D - d) ≤ s := by
    have h1 : d * (d - 1) / 2 ≤ d * d :=
      (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left d (Nat.sub_le d 1))
    have h2 : d * (D - d) + d * d = d * D := by rw [← Nat.mul_add, Nat.sub_add_cancel hD_ge_d]
    have h3 : d * D ≤ d * (D + 1) := Nat.mul_le_mul_left d (Nat.le_succ D)
    omega
  have hs_ge2 : 2 ≤ s :=
    le_trans (le_trans hd (Nat.le_mul_of_pos_right d (by omega : 1 ≤ D - d))) hs_ge
  have hK_pos : 0 < s * (s - 1) / 2 := by
    have h2 : 2 ≤ s * (s - 1) := le_trans hs_ge2 (Nat.le_mul_of_pos_right s (by omega : 1 ≤ s - 1))
    omega
  refine ⟨D, hD_ge_d, hs_ge2, hK_pos, ?_⟩
  have h2_dvd : 2 ∣ s * (s - 1) := by
    rw [show s * (s - 1) = (s - 1) * ((s - 1) + 1) by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ s), mul_comm]]
    exact two_dvd_mul_succ (s - 1)
  have hK_cast : ((s * (s - 1) / 2 : ℕ) : ℝ) = ((s : ℝ) * ((s : ℝ) - 1)) / 2 := by
    have hcast := congrArg (Nat.cast : ℕ → ℝ) (Nat.mul_div_cancel' h2_dvd)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s)] at hcast
    simp only [Nat.cast_ofNat, Nat.cast_one] at hcast; linarith
  have hE_le : ((∑ m ∈ affineMonomialBasis d D, (m 0 + m 1) : ℕ) : ℝ) ≤
      (d : ℝ) * (D : ℝ) * ((D : ℝ) + 1) / 2 := by
    have h2 : 2 ∣ d * D * (D + 1) := by
      rw [mul_assoc]; exact dvd_mul_of_dvd_right (two_dvd_mul_succ D) d
    have hcast : ((d * D * (D + 1) / 2 : ℕ) : ℝ) = (d : ℝ) * (D : ℝ) * ((D : ℝ) + 1) / 2 := by
      have h3 := congrArg (Nat.cast : ℕ → ℝ) (Nat.mul_div_cancel' h2)
      push_cast at h3; linarith
    rw [← hcast]; exact_mod_cast sum_degree_affineMonomialBasis_le d D
  have hs_real_ge : (d : ℝ) * ((D : ℝ) - (d : ℝ)) ≤ (s : ℝ) := by
    have : ((d * (D - d) : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
    rwa [Nat.cast_mul, Nat.cast_sub hD_ge_d] at this
  have hD_2d : (2 : ℝ) * (d : ℝ) + 4 ≤ (D : ℝ) := by exact_mod_cast hD_ge_2d
  have hD_half : (D : ℝ) / 2 ≤ (D : ℝ) - (d : ℝ) - 1 := by linarith
  have hD_sub_pos : (0 : ℝ) < (D : ℝ) - (d : ℝ) - 1 := by linarith
  have hs1_ge : (d : ℝ) * ((D : ℝ) - (d : ℝ) - 1) ≤ (s : ℝ) - 1 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith
  have hK_posR : (0 : ℝ) < ((s * (s - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hK_pos
  rw [div_lt_iff₀ hK_posR, hK_cast]
  suffices hmain : (d : ℝ) * (D : ℝ) * ((D : ℝ) + 1) <
      (1 / (d : ℝ) + ε) * ((s : ℝ) * ((s : ℝ) - 1)) by linarith
  have hprod_ge : (d : ℝ) ^ 2 * ((D : ℝ) - (d : ℝ) - 1) ^ 2 ≤ (s : ℝ) * ((s : ℝ) - 1) := by
    calc (d : ℝ) ^ 2 * ((D : ℝ) - (d : ℝ) - 1) ^ 2
      _ = ((d : ℝ) * ((D : ℝ) - (d : ℝ) - 1)) * ((d : ℝ) * ((D : ℝ) - (d : ℝ) - 1)) := by ring
      _ ≤ (s : ℝ) * ((s : ℝ) - 1) := mul_le_mul (by linarith) hs1_ge (by positivity) (by linarith)
  have hrhs_ge : (d : ℝ) * ((D : ℝ) - (d : ℝ) - 1) ^ 2 +
      ε * (d : ℝ) ^ 2 * ((D : ℝ) - (d : ℝ) - 1) ^ 2 ≤
      (1 / (d : ℝ) + ε) * ((s : ℝ) * ((s : ℝ) - 1)) := by
    have hrew : (1 / (d : ℝ) + ε) * ((d : ℝ) ^ 2 * ((D : ℝ) - (d : ℝ) - 1) ^ 2) =
        (d : ℝ) * ((D : ℝ) - (d : ℝ) - 1) ^ 2 +
          ε * (d : ℝ) ^ 2 * ((D : ℝ) - (d : ℝ) - 1) ^ 2 := by field_simp [hd_pos.ne']
    rw [← hrew]; exact mul_le_mul_of_nonneg_left hprod_ge (by positivity)
  have hkey : (2 * (d : ℝ) + 4) * (D : ℝ) < ε * (d : ℝ) * ((D : ℝ) - (d : ℝ) - 1) ^ 2 := by
    have h1' := (div_lt_iff₀ (mul_pos hε hd_pos)).mp (by linarith :
      (4 * (d : ℝ) + 8) / (ε * (d : ℝ)) < (D : ℝ) - (d : ℝ) - 1)
    have h2 : (D : ℝ) / 2 * (4 * (d : ℝ) + 8) <
        ((D : ℝ) - (d : ℝ) - 1) * (ε * (d : ℝ) * ((D : ℝ) - (d : ℝ) - 1)) :=
      (mul_le_mul_of_nonneg_right hD_half (by positivity)).trans_lt
        (mul_lt_mul_of_pos_left (by linarith) hD_sub_pos)
    nlinarith
  have hdiff : (d : ℝ) * (D : ℝ) * ((D : ℝ) + 1) - (d : ℝ) * ((D : ℝ) - (d : ℝ) - 1) ^ 2 <
      (d : ℝ) * ((2 * (d : ℝ) + 4) * (D : ℝ)) := by
    rw [show (d : ℝ) * (D : ℝ) * ((D : ℝ) + 1) - (d : ℝ) * ((D : ℝ) - (d : ℝ) - 1) ^ 2 =
        (d : ℝ) * ((2 * (d : ℝ) + 3) * (D : ℝ) - ((d : ℝ) + 1) ^ 2) by ring]
    have : 0 < ((d : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  linarith [mul_lt_mul_of_pos_left hkey hd_pos]

private lemma exists_finset_primes_bertrand (P m : ℕ) (hP : 1 ≤ P) :
    ∃ S : Finset ℕ, S.card = m ∧ ∀ p ∈ S, p.Prime ∧ P < p ∧ p ≤ 2 ^ m * P := by
  induction m with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    rcases ih with ⟨S, hScard, hSprop⟩
    have hpos : 2 ^ m * P ≠ 0 := mul_ne_zero (pow_ne_zero m (by norm_num)) (by omega)
    obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ m * P) hpos
    have hq_not_mem : q ∉ S := fun hmem ↦ by have := (hSprop q hmem).2.2; omega
    refine ⟨insert q S, by rw [Finset.card_insert_of_notMem hq_not_mem, hScard], fun p hp ↦ ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · refine ⟨hq_prime, ?_, ?_⟩
      · have h1 : P ≤ 2 ^ m * P := Nat.le_mul_of_pos_left P (pow_pos (by norm_num) m); omega
      · calc p ≤ 2 * (2 ^ m * P) := hq_le
          _ = 2 ^ (m + 1) * P := by rw [pow_succ']; ring
    · rcases hSprop p hpS with ⟨hp1, hp2, hp3⟩
      exact ⟨hp1, hp2, hp3.trans (Nat.mul_le_mul_right P (Nat.pow_le_pow_right (by norm_num)
        (Nat.le_succ m)))⟩

private lemma totalDegree_map_le' {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) : (p.map f).totalDegree ≤ p.totalDegree := by
  rw [totalDegree]
  refine Finset.sup_le fun m hm ↦ le_totalDegree
    (mem_support_iff.mpr fun h0 ↦ (mem_support_iff.mp hm) (by rw [coeff_map, h0, map_zero]))

/-- Counting zeros of `Fint` mod `p` when `p ∤ Fint.coeff (single 0 d)`: at most `d * p`
residue classes in `(ZMod p) × (ZMod p)`. -/
private lemma card_mod_p_zeros_le {p d : ℕ} (hp : p.Prime)
    (Fint : MvPolynomial (Fin 2) ℤ) (hdeg : Fint.totalDegree = d)
    (hlead : ¬ (p : ℤ) ∣ Fint.coeff (Finsupp.single 0 d)) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
      (Fint.map (Int.castRingHom (ZMod p))).eval ![xy.1, xy.2] = 0).card ≤ d * p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set Fp : MvPolynomial (Fin 2) (ZMod p) := Fint.map (Int.castRingHom (ZMod p))
  set Zp := Finset.univ.filter fun xy : ZMod p × ZMod p ↦ Fp.eval ![xy.1, xy.2] = 0
  have hpart : Zp.card = ∑ y : ZMod p, (Zp.filter fun xy ↦ xy.2 = y).card :=
    Finset.card_eq_sum_card_fiberwise fun xy _ ↦ Finset.mem_univ xy.2
  have hfiber : ∀ y : ZMod p, (Zp.filter fun xy ↦ xy.2 = y).card ≤ d := fun y ↦ by
    let slice : MvPolynomial (Fin 2) (ZMod p) →+* Polynomial (ZMod p) :=
      eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C y]
    set fy : Polynomial (ZMod p) := slice Fp
    have hslice_eval : ∀ (G : MvPolynomial (Fin 2) (ZMod p)) (x : ZMod p),
        (slice G).eval x = G.eval ![x, y] := fun G x ↦ by
      induction G using MvPolynomial.induction_on with
      | C r => simp [slice]
      | add f g hf hg => simp [map_add, hf, hg]
      | mul_X f idx hf =>
        rw [map_mul, Polynomial.eval_mul, eval_mul, hf]
        congr 1; fin_cases idx <;> simp [slice]
    have hfy_sum : fy = ∑ m ∈ Fp.support,
        Polynomial.C (Fp.coeff m * y ^ m 1) * Polynomial.X ^ m 0 := by
      change slice Fp = _; conv_lhs => rw [Fp.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [slice, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_mul, map_pow]
      ring
    have hm_le : ∀ m ∈ Fp.support, m 0 + m 1 ≤ d := fun m hm ↦ by
      have hFdeg : Fp.totalDegree ≤ d := (totalDegree_map_le' _ _).trans hdeg.le
      have hle := le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle; omega
    have hfy_deg : fy.natDegree ≤ d := by
      rw [hfy_sum]
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      change (Polynomial.lcoeff (ZMod p) k) _ = 0; rw [map_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have := hm_le m hm; have hne : k ≠ m 0 := by omega
      simp [hne]
    have hfy_ne : fy ≠ 0 := fun h0 ↦ by
      have hlead_p : Fp.coeff (Finsupp.single 0 d) ≠ 0 := by
        rw [coeff_map]; intro hc0; exact hlead ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc0)
      have hc := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff d) h0
      rw [Polynomial.coeff_zero, hfy_sum] at hc
      change (Polynomial.lcoeff (ZMod p) d) _ = 0 at hc
      rw [map_sum] at hc; simp only [Polynomial.lcoeff_apply] at hc
      have hsingle : ∑ m ∈ Fp.support,
          (Polynomial.C (Fp.coeff m * y ^ m 1) * Polynomial.X ^ m 0).coeff d =
          Fp.coeff (Finsupp.single 0 d) := by
        rw [Finset.sum_eq_single (Finsupp.single 0 d)]
        · simp
        · intro m hm hne
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have := hm_le m hm
          have hd_ne : d ≠ m 0 := fun heq ↦ hne (by
            ext i; fin_cases i
            · change m 0 = (Finsupp.single (0 : Fin 2) d) 0; simp [heq.symm]
            · change m 1 = (Finsupp.single (0 : Fin 2) d) 1; simp; omega)
          simp [hd_ne]
        · intro hnot; exact False.elim (hnot (mem_support_iff.mpr hlead_p))
      rw [hsingle] at hc; exact hlead_p hc
    have hinj : Set.InjOn Prod.fst (Zp.filter fun xy ↦ xy.2 = y : Set (ZMod p × ZMod p)) :=
      fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq
        ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    have hsub : (Zp.filter fun xy ↦ xy.2 = y).image Prod.fst ⊆ fy.roots.toFinset := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨xy, hxy, rfl⟩
      rcases Finset.mem_filter.mp hxy with ⟨hxyZ, hxy2⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfy_ne, Polynomial.IsRoot.def, hslice_eval,
        ← hxy2]
      exact (Finset.mem_filter.mp hxyZ).2
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' fy).trans hfy_deg))
  calc Zp.card
    _ = ∑ y : ZMod p, (Zp.filter fun xy ↦ xy.2 = y).card := hpart
    _ ≤ ∑ _y : ZMod p, d := Finset.sum_le_sum fun y _ ↦ hfiber y
    _ = p * d := by simp [ZMod.card]
    _ = d * p := mul_comm p d

private lemma eval_map_intCast_rat (G : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    (G.map (Int.castRingHom ℚ)).eval ![(x : ℚ), (y : ℚ)] = (G.eval ![x, y] : ℚ) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f idx hf => simp only [map_mul, eval_X, map_X, hf]; fin_cases idx <;> simp

private lemma pderiv_zero_map_intCast_rat (G : MvPolynomial (Fin 2) ℤ) :
    pderiv 0 (G.map (Int.castRingHom ℚ)) = (pderiv 0 G).map (Int.castRingHom ℚ) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f idx hf =>
    rw [map_mul, map_X, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_X, hf]
    fin_cases idx <;> simp

private lemma eval_map_intCast_zmod (p : ℕ) (G : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    (G.map (Int.castRingHom (ZMod p))).eval ![(x : ZMod p), (y : ZMod p)] =
      (G.eval ![x, y] : ZMod p) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f idx hf => simp only [map_mul, eval_X, map_X, hf]; fin_cases idx <;> simp

end MonomialBasisAndPrimes

/-! ### Part 3: Uniform Bombieri--Pila Theorem for Irreducible Curves -/

section UniformBombieriPila

private lemma small_height_bad_prod_lt {r N C_ht e_ht : ℕ} (hN : 1 ≤ N)
    {Fint : MvPolynomial (Fin 2) ℤ} (hFint_deg : Fint.totalDegree = r)
    (hcoeff_le : ∀ m, |Fint.coeff m| ≤ (C_ht : ℤ) * (N : ℤ) ^ e_ht)
    {p : ℤ × ℤ} (hbox : |p.1| ≤ (((r + 1) * N : ℕ) : ℤ) ∧ |p.2| ≤ (((r + 1) * N : ℕ) : ℤ)) :
    (|Fint.coeff (Finsupp.single 0 r) * (pderiv 0 Fint).eval ![p.1, p.2]| : ℤ) <
      (((C_ht * ((NumberField.monomialBox 2 r).card * r * C_ht * (r + 1) ^ r) + 1 : ℕ) : ℤ)) *
        (N : ℤ) ^ (2 * e_ht + r) := by
  classical
  set M_r : ℕ := (NumberField.monomialBox 2 r).card
  set B : ℕ := (r + 1) * N
  have hB_ge1 : 1 ≤ B := Nat.mul_pos (by omega) hN
  have hpderiv_le : |(pderiv 0 Fint).eval ![p.1, p.2]| ≤
      (M_r * r * C_ht * (r + 1) ^ r : ℤ) * (N : ℤ) ^ (e_ht + r) := by
    rw [(pderiv 0 Fint).as_sum, map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hdeg_p : ∀ m ∈ (pderiv 0 Fint).support, m 0 + 1 + m 1 ≤ r := fun m hm ↦ by
      have hne : (pderiv 0 Fint).coeff m ≠ 0 := mem_support_iff.mp hm
      rw [coeff_pderiv] at hne
      have hmem : m + Finsupp.single 0 1 ∈ Fint.support :=
        mem_support_iff.mpr fun h0 ↦ hne (by simp [h0])
      have hle := le_totalDegree hmem
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, hFint_deg] at hle
      simpa [Finsupp.single_apply] using hle
    have hsupp_sub : (pderiv 0 Fint).support ⊆ NumberField.monomialBox 2 r := fun m hm ↦ by
      rw [NumberField.mem_monomialBox, Finsupp.degree_eq_sum, Fin.sum_univ_two]
      have := hdeg_p m hm; omega
    have hterm : ∀ m ∈ (pderiv 0 Fint).support,
        |(monomial m ((pderiv 0 Fint).coeff m)).eval ![p.1, p.2]| ≤
          (r * C_ht * (r + 1) ^ r : ℤ) * (N : ℤ) ^ (e_ht + r) := fun m hm ↦ by
      have hdeg1 := hdeg_p m hm
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, coeff_pderiv,
        abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
      have hm01 : |((m 0 : ℤ) + 1)| ≤ (r : ℤ) := by rw [abs_of_nonneg (by positivity)]; omega
      have hmon : |p.1| ^ m 0 * |p.2| ^ m 1 ≤ (B : ℤ) ^ r := by
        calc |p.1| ^ m 0 * |p.2| ^ m 1
          _ ≤ (B : ℤ) ^ m 0 * (B : ℤ) ^ m 1 :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hbox.1 _)
                (pow_le_pow_left₀ (abs_nonneg _) hbox.2 _) (pow_nonneg (abs_nonneg _) _)
                (pow_nonneg (Nat.cast_nonneg B) _)
          _ = (B : ℤ) ^ (m 0 + m 1) := (pow_add _ _ _).symm
          _ ≤ (B : ℤ) ^ r := pow_le_pow_right₀ (by exact_mod_cast hB_ge1) (by omega)
      have hBr : (B : ℤ) ^ r = ((r + 1 : ℤ) ^ r) * (N : ℤ) ^ r := by
        dsimp only [B]; push_cast; rw [mul_pow]
      have h1 : |Fint.coeff (m + Finsupp.single 0 1)| * |((m 0 : ℤ) + 1)| ≤
          ((C_ht : ℤ) * (N : ℤ) ^ e_ht) * (r : ℤ) :=
        mul_le_mul (hcoeff_le _) hm01 (abs_nonneg _) (by positivity)
      calc |Fint.coeff (m + Finsupp.single 0 1)| * |((m 0 : ℤ) + 1)| * (|p.1| ^ m 0 * |p.2| ^ m 1)
        _ ≤ ((C_ht : ℤ) * (N : ℤ) ^ e_ht * (r : ℤ)) * (B : ℤ) ^ r :=
            mul_le_mul h1 hmon (by positivity) (by positivity)
        _ = (r * C_ht * (r + 1) ^ r : ℤ) * (N : ℤ) ^ (e_ht + r) := by rw [hBr, pow_add]; ring
    have hcard_supp : ((pderiv 0 Fint).support.card : ℤ) ≤ (M_r : ℤ) := by
      exact_mod_cast Finset.card_le_card hsupp_sub
    calc ∑ m ∈ (pderiv 0 Fint).support, |(monomial m ((pderiv 0 Fint).coeff m)).eval ![p.1, p.2]|
      _ ≤ ∑ _m ∈ (pderiv 0 Fint).support,
            (r * C_ht * (r + 1) ^ r : ℤ) * (N : ℤ) ^ (e_ht + r) := Finset.sum_le_sum hterm
      _ = ((pderiv 0 Fint).support.card : ℤ) *
            ((r * C_ht * (r + 1) ^ r : ℤ) * (N : ℤ) ^ (e_ht + r)) := by simp
      _ ≤ (M_r : ℤ) * ((r * C_ht * (r + 1) ^ r : ℤ) * (N : ℤ) ^ (e_ht + r)) :=
          mul_le_mul_of_nonneg_right hcard_supp (by positivity)
      _ = (M_r * r * C_ht * (r + 1) ^ r : ℤ) * (N : ℤ) ^ (e_ht + r) := by ring
  rw [abs_mul]
  have hprod_le := mul_le_mul (hcoeff_le (Finsupp.single 0 r)) hpderiv_le
    (abs_nonneg _) (by positivity)
  have hpow_eq : (N : ℤ) ^ e_ht * (N : ℤ) ^ (e_ht + r) = (N : ℤ) ^ (2 * e_ht + r) := by
    rw [← pow_add]; congr 1; omega
  have hNpow_pos : (0 : ℤ) < (N : ℤ) ^ (2 * e_ht + r) := pow_pos (by exact_mod_cast hN) _
  have hCbad_cast : ((C_ht * (M_r * r * C_ht * (r + 1) ^ r) + 1 : ℕ) : ℤ) =
      (C_ht : ℤ) * (M_r * r * C_ht * (r + 1) ^ r : ℤ) + 1 := by push_cast; ring
  rw [hCbad_cast]; nlinarith [hprod_le, hpow_eq, hNpow_pos]

private lemma smooth_bucket_card_le {r D B p : ℕ} (hr1 : 1 ≤ r) (hp : p.Prime)
    {Fint : MvPolynomial (Fin 2) ℤ} (hFint_deg : Fint.totalDegree = r)
    (hFint_lead : Fint.coeff (Finsupp.single 0 r) ≠ 0)
    (hFint_irr : Irreducible (Fint.map (Int.castRingHom ℚ)))
    (S_b : Finset (ℤ × ℤ))
    (hS_zero : ∀ q ∈ S_b, Fint.eval ![q.1, q.2] = 0)
    (hS_box : ∀ q ∈ S_b, |q.1| ≤ (B : ℤ) ∧ |q.2| ≤ (B : ℤ))
    (xy : ZMod p × ZMod p)
    (hS_res : ∀ q ∈ S_b, (q.1 : ZMod p) = xy.1 ∧ (q.2 : ZMod p) = xy.2 ∧
      ¬ (p : ℤ) ∣ (pderiv 0 Fint).eval ![q.1, q.2])
    (hpK : ((affineMonomialBasis r D).card.factorial : ℤ) *
        (B : ℤ) ^ (∑ m ∈ affineMonomialBasis r D, (m 0 + m 1)) <
        (p : ℤ) ^ ((affineMonomialBasis r D).card * ((affineMonomialBasis r D).card - 1) / 2)) :
    S_b.card ≤ 2 * r ^ 2 * D := by
  classical
  by_cases hemp : S_b = ∅
  · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  set Bset := affineMonomialBasis r D
  set s := Bset.card
  set K := s * (s - 1) / 2
  set E := ∑ m ∈ Bset, (m 0 + m 1)
  let eB : Fin s ≃ Bset := (Fintype.equivFinOfCardEq (Fintype.card_coe Bset)).symm
  have hdet0 : ∀ Q : Fin s → ℤ × ℤ, (∀ i, Q i ∈ S_b) →
      (Matrix.of fun i j ↦ (monomial (eB j).1 (1 : ℤ)).eval ![(Q i).1, (Q i).2]).det = 0 := by
    intro Q hQ
    have hQ_res : ∀ i, (p : ℤ) ∣ (Q i).1 - q₀.1 ∧ (p : ℤ) ∣ (Q i).2 - q₀.2 := fun i ↦
      ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
          (by rw [Int.cast_sub, (hS_res (Q i) (hQ i)).1, (hS_res q₀ hq₀).1, sub_self]),
       (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
          (by rw [Int.cast_sub, (hS_res (Q i) (hQ i)).2.1, (hS_res q₀ hq₀).2.1, sub_self])⟩
    have hdvd := prime_pow_dvd_det_of_smooth_mod hp Fint q₀.1 q₀.2 (hS_res q₀ hq₀).2.2
      Q (fun i ↦ hS_zero (Q i) (hQ i)) hQ_res (fun j ↦ monomial (eB j).1 (1 : ℤ))
    set Mdet := Matrix.of fun i j ↦ (monomial (eB j).1 (1 : ℤ)).eval ![(Q i).1, (Q i).2]
    have hentry : ∀ i j, |Mdet i j| ≤ ((B ^ ((eB j).1 0 + (eB j).1 1) : ℕ) : ℤ) := fun i j ↦ by
      have hbox := hS_box (Q i) (hQ i)
      dsimp only [Mdet]
      rw [Matrix.of_apply, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        one_mul, abs_mul, abs_pow, abs_pow, Nat.cast_pow, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hbox.1 _)
        (pow_le_pow_left₀ (abs_nonneg _) hbox.2 _) (pow_nonneg (abs_nonneg _) _)
        (pow_nonneg (Nat.cast_nonneg B) _)
    have habs_le : |Mdet.det| ≤ (s.factorial : ℤ) * (B : ℤ) ^ E := by
      have h1 := det_int_abs_le Mdet (fun j ↦ B ^ ((eB j).1 0 + (eB j).1 1)) hentry
      have hprod : ∏ j : Fin s, ((B ^ ((eB j).1 0 + (eB j).1 1) : ℕ) : ℤ) = (B : ℤ) ^ E := by
        simp_rw [Nat.cast_pow]; rw [Finset.prod_pow_eq_pow_sum]; congr 1
        rw [Equiv.sum_comp eB (fun m : Bset ↦ m.1 0 + m.1 1)]
        exact Finset.sum_coe_sort Bset (fun m : Fin 2 →₀ ℕ ↦ m 0 + m 1)
      rwa [hprod] at h1
    have hlt : |Mdet.det| < (p : ℤ) ^ K := lt_of_le_of_lt habs_le hpK
    by_contra hne0
    have hdvd_abs : (p : ℤ) ^ K ∣ |Mdet.det| := by
      rcases le_or_gt 0 Mdet.det with h | h
      · rw [abs_of_nonneg h]; exact hdvd
      · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
    linarith [Int.le_of_dvd (abs_pos.mpr hne0) hdvd_abs]
  obtain ⟨G, hG_ne, hG_supp, hG_zero⟩ := exists_aux_poly_of_det_zero eB S_b hdet0
  have hG_deg : G.totalDegree ≤ D := by
    rw [totalDegree]
    refine Finset.sup_le fun m hm ↦ ?_
    have := (mem_affineMonomialBasis.mp (hG_supp hm)).1
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  set Fq : MvPolynomial (Fin 2) ℚ := Fint.map (Int.castRingHom ℚ)
  have hFq_deg : Fq.totalDegree = r := by
    have hsupp : Fq.support = Fint.support := by ext m; simp [Fq, mem_support_iff, coeff_map]
    rw [totalDegree, hsupp, ← totalDegree, hFint_deg]
  have hFq_lead : Fq.coeff (Finsupp.single 0 r) ≠ 0 := by
    rw [coeff_map]; exact Int.cast_ne_zero.mpr hFint_lead
  have hG_ndvd : ¬ Fq ∣ G := not_dvd_of_support_X_zero_lt hFq_lead hG_ne fun m hm ↦
    (mem_affineMonomialBasis.mp (hG_supp hm)).2
  let toQ : ℤ × ℤ → ℚ × ℚ := fun q ↦ ((q.1 : ℚ), (q.2 : ℚ))
  have htoQ_inj : Function.Injective toQ := fun p₁ p₂ h ↦
    Prod.ext (Int.cast_injective (congrArg Prod.fst h)) (Int.cast_injective (congrArg Prod.snd h))
  have hfilt : (S_b.image toQ).filter (fun q ↦ Fq.eval ![q.1, q.2] = 0 ∧ G.eval ![q.1, q.2] = 0) =
      S_b.image toQ := by
    rw [Finset.filter_eq_self]
    intro q hq; rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
    exact ⟨by rw [eval_map_intCast_rat, hS_zero w hw, Int.cast_zero], hG_zero w hw⟩
  have hcard := card_common_zeros_le_of_irreducible_not_dvd hFint_irr hFq_deg hr1 hFq_lead
    hG_deg hG_ndvd (S_b.image toQ)
  rwa [hfilt, Finset.card_image_of_injective _ htoQ_inj] at hcard

private lemma exists_bertrand_pool_for_box {r s K E C_bad e_bad N : ℕ}
    (hr : 2 ≤ r) (hK_pos : 0 < K) (hN : 1 ≤ N) :
    let α : ℝ := max (1 / (r : ℝ)) ((E : ℝ) / (K : ℝ))
    let m_primes : ℕ := e_bad * r + 1
    let C_det : ℝ := ((s.factorial : ℝ) * ((r + 1 : ℝ) ^ E)) ^ (1 / (K : ℝ)) + 1
    let C_P : ℝ := max ((C_bad : ℝ) + 1) C_det
    ∃ (P : ℕ) (Pset : Finset ℕ),
      (P : ℝ) ≤ (C_P + 1) * (N : ℝ) ^ α ∧
      Pset.card = m_primes ∧
      (∀ p ∈ Pset, p.Prime ∧ P < p ∧ p ≤ 2 ^ m_primes * P) ∧
      (C_bad : ℤ) * (N : ℤ) ^ e_bad < ∏ p ∈ Pset, (p : ℤ) ∧
      (∀ p ∈ Pset, (s.factorial : ℤ) * (((r + 1) * N : ℕ) : ℤ) ^ E < (p : ℤ) ^ K) := by
  intro α m_primes C_det C_P
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hα_ge : 1 / (r : ℝ) ≤ α := le_max_left _ _
  have hα_ge_EK : (E : ℝ) / (K : ℝ) ≤ α := le_max_right _ _
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_ge
  have hC_P_ge1 : 1 ≤ C_P :=
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) C_bad]) (le_max_left _ _)
  have hC_P_pos : 0 < C_P := zero_lt_one.trans_le hC_P_ge1
  set P : ℕ := ⌈C_P * (N : ℝ) ^ α⌉₊
  have hP_geR : C_P * (N : ℝ) ^ α ≤ (P : ℝ) := Nat.le_ceil _
  have hP_ge1 : 1 ≤ P := by
    have h1 : (1 : ℝ) ≤ (P : ℝ) :=
      le_trans (by have := Real.one_le_rpow hN_ge1 hα_pos.le; nlinarith) hP_geR
    exact_mod_cast h1
  have hP_leR : (P : ℝ) ≤ (C_P + 1) * (N : ℝ) ^ α := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ C_P * (N : ℝ) ^ α by positivity)
    have hNα : (1 : ℝ) ≤ (N : ℝ) ^ α := Real.one_le_rpow hN_ge1 hα_pos.le
    linarith
  obtain ⟨Pset, hPset_card, hPset_prop⟩ := exists_finset_primes_bertrand P m_primes hP_ge1
  refine ⟨P, Pset, hP_leR, hPset_card, hPset_prop, ?_, ?_⟩
  · have hP_gt_bad : ((C_bad : ℝ) + 1) * (N : ℝ) ^ (1 / (r : ℝ)) ≤ (P : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 hα_ge)
          hC_P_pos.le).trans hP_geR)
    have hPm_gt : ((C_bad : ℝ) * (N : ℝ) ^ e_bad) < (P : ℝ) ^ m_primes := by
      have h1 := pow_le_pow_left₀ (by positivity) hP_gt_bad m_primes
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / (r : ℝ))),
        ← Real.rpow_mul hN_pos.le] at h1
      have hexp_ge : (e_bad : ℝ) ≤ (1 / (r : ℝ)) * (m_primes : ℝ) := by
        have : (1 / (r : ℝ)) * (((e_bad * r + 1 : ℕ) : ℝ)) = (e_bad : ℝ) + 1 / (r : ℝ) := by
          push_cast; field_simp [hr_pos.ne']
        change (e_bad : ℝ) ≤ (1 / (r : ℝ)) * ((e_bad * r + 1 : ℕ) : ℝ)
        rw [this]; linarith [show (0 : ℝ) < 1 / (r : ℝ) by positivity]
      have hNpow : (N : ℝ) ^ e_bad ≤ (N : ℝ) ^ ((1 / (r : ℝ)) * (m_primes : ℝ)) := by
        rw [← Real.rpow_natCast (N : ℝ) e_bad]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_ge
      have hCpow : (C_bad : ℝ) + 1 ≤ ((C_bad : ℝ) + 1) ^ m_primes :=
        le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) C_bad])
          (by dsimp only [m_primes]; omega)
      have hstrict : (C_bad : ℝ) * (N : ℝ) ^ e_bad <
          ((C_bad : ℝ) + 1) ^ m_primes * (N : ℝ) ^ ((1 / (r : ℝ)) * (m_primes : ℝ)) := by
        have hlt1 : (C_bad : ℝ) * (N : ℝ) ^ e_bad < ((C_bad : ℝ) + 1) * (N : ℝ) ^ e_bad := by
          have : (0 : ℝ) < (N : ℝ) ^ e_bad := by positivity
          nlinarith
        exact lt_of_lt_of_le hlt1 (mul_le_mul hCpow hNpow (by positivity) (by positivity))
      exact lt_of_lt_of_le hstrict h1
    have hprod_ge : (P : ℤ) ^ m_primes ≤ ∏ p ∈ Pset, (p : ℤ) := by
      calc (P : ℤ) ^ m_primes = ∏ _p ∈ Pset, (P : ℤ) := by rw [Finset.prod_const, hPset_card]
        _ ≤ ∏ p ∈ Pset, (p : ℤ) := Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg P)
            fun p hp ↦ by exact_mod_cast (hPset_prop p hp).2.1.le
    exact lt_of_lt_of_le (by exact_mod_cast hPm_gt) hprod_ge
  · intro p hp
    have hp_gt_P : (P : ℝ) < (p : ℝ) := by exact_mod_cast (hPset_prop p hp).2.1
    have hPK_gt : (s.factorial : ℝ) * ((((r + 1) * N : ℕ) : ℝ) ^ E) < (p : ℝ) ^ K := by
      have hP_ge_det : C_det * (N : ℝ) ^ ((E : ℝ) / (K : ℝ)) ≤ (P : ℝ) :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
          ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 hα_ge_EK)
            hC_P_pos.le).trans hP_geR)
      have hbase_lt : ((s.factorial : ℝ) * ((r + 1 : ℝ) ^ E)) ^ (1 / (K : ℝ)) *
          (N : ℝ) ^ ((E : ℝ) / (K : ℝ)) < (p : ℝ) := by
        have h1 : ((s.factorial : ℝ) * ((r + 1 : ℝ) ^ E)) ^ (1 / (K : ℝ)) < C_det := by
          dsimp only [C_det]; linarith
        have h2 := mul_lt_mul_of_pos_right h1
          (show (0 : ℝ) < (N : ℝ) ^ ((E : ℝ) / (K : ℝ)) by positivity)
        linarith
      have hpow_lt := pow_lt_pow_left₀ hbase_lt (by positivity) hK_pos.ne'
      rw [mul_pow, ← Real.rpow_natCast _ K, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hK_posR.ne', Real.rpow_one, ← Real.rpow_natCast _ K,
        ← Real.rpow_mul hN_pos.le, div_mul_cancel₀ _ hK_posR.ne', Real.rpow_natCast] at hpow_lt
      have hBE : (((r + 1) * N : ℕ) : ℝ) ^ E = ((r + 1 : ℝ) ^ E) * (N : ℝ) ^ E := by
        push_cast; rw [mul_pow]
      rw [hBE]; linarith
    exact_mod_cast hPK_gt

/-- **Uniform Bombieri--Pila / Heath-Brown Determinant Bound for Irreducible Affine Plane Curves**:
for every degree `r ≥ 2` and every `ε > 0`, there exists a constant `C > 0` (depending **only**
on `r` and `ε`, uniform over all irreducible plane curves of degree `r`) such that for every
irreducible `F : MvPolynomial (Fin 2) ℚ` with `F.totalDegree = r` and every `N ≥ 1`,
`#{(x, y) ∈ {0, …, N}^2 : F(x, y) = 0} ≤ C * N ^ (1 / r + ε)`. -/
theorem exists_card_affineBoxPoints_le_of_irreducible
    {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : MvPolynomial (Fin 2) ℚ), Irreducible F → F.totalDegree = r →
        ∀ N : ℕ, 1 ≤ N →
          ((F.affineBoxPoints N).card : ℝ) ≤ C * (N : ℝ) ^ (1 / (r : ℝ) + ε) := by
  classical
  obtain ⟨D, _, _, hK_pos, hE_ratio⟩ := exists_affine_aux_degree hr hε
  set Bset := affineMonomialBasis r D
  set s := Bset.card
  set K := s * (s - 1) / 2
  set E := ∑ m ∈ Bset, (m 0 + m 1)
  have hr1 : 1 ≤ r := by omega
  set M_r : ℕ := (NumberField.monomialBox 2 r).card
  set C_ht : ℕ := (M_r - 1).factorial * (r + 1) ^ (r * (M_r - 1))
  set e_ht : ℕ := r * (M_r - 1)
  set C_bad : ℕ := C_ht * (M_r * r * C_ht * (r + 1) ^ r) + 1
  set e_bad : ℕ := 2 * e_ht + r
  set α : ℝ := max (1 / (r : ℝ)) ((E : ℝ) / (K : ℝ))
  have hα_lt : α < 1 / (r : ℝ) + ε := max_lt (by linarith) hE_ratio
  set m_primes : ℕ := e_bad * r + 1
  set C_det : ℝ := ((s.factorial : ℝ) * ((r + 1 : ℝ) ^ E)) ^ (1 / (K : ℝ)) + 1
  set C_P : ℝ := max ((C_bad : ℝ) + 1) C_det
  set C_main : ℝ :=
    (2 * r ^ 3 : ℝ) +
      (m_primes : ℝ) * (r : ℝ) * ((2 ^ m_primes : ℕ) : ℝ) * (C_P + 1) * (2 * r ^ 2 * D : ℝ) + 1
  refine ⟨C_main, by positivity, fun F hF_irr hF_deg N hN ↦ ?_⟩
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (1 / (r : ℝ) + ε) := Real.one_le_rpow hN_ge1 (by positivity)
  obtain ⟨c, Fint, hc_le, hFint_deg, hFint_lead, hFint_irr, hFint_prim, hFint_zero⟩ :=
    exists_shear_primitive_int hF_irr hF_deg
  set Fq : MvPolynomial (Fin 2) ℚ := Fint.map (Int.castRingHom ℚ)
  have hFq_deg : Fq.totalDegree = r := by
    have hsupp : Fq.support = Fint.support := by ext m; simp [Fq, mem_support_iff, coeff_map]
    rw [totalDegree, hsupp, ← totalDegree, hFint_deg]
  have hFq_lead : Fq.coeff (Finsupp.single 0 r) ≠ 0 := by
    rw [coeff_map]; exact Int.cast_ne_zero.mpr hFint_lead
  set B : ℕ := (r + 1) * N
  let φ : ℕ × ℕ → ℤ × ℤ := fun p ↦ ((p.1 : ℤ), (p.2 : ℤ) - (c : ℤ) * (p.1 : ℤ))
  have hφ_inj : Function.Injective φ := fun p₁ p₂ heq ↦ by
    have hp1 : p₁.1 = p₂.1 := Int.ofNat.inj (congrArg Prod.fst heq)
    have h2 : (p₁.2 : ℤ) - (c : ℤ) * (p₁.1 : ℤ) = (p₂.2 : ℤ) - (c : ℤ) * (p₂.1 : ℤ) :=
      congrArg Prod.snd heq
    rw [hp1] at h2
    exact Prod.ext hp1 (Int.ofNat.inj (sub_left_inj.mp h2))
  set S_Z : Finset (ℤ × ℤ) := (F.affineBoxPoints N).image φ
  have hcard_eq : (F.affineBoxPoints N).card = S_Z.card :=
    (Finset.card_image_of_injective _ hφ_inj).symm
  have hS_zero : ∀ p ∈ S_Z, Fint.eval ![p.1, p.2] = 0 := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hFq0 := (hFint_zero (q.1 : ℚ) (q.2 : ℚ)).mp (mem_affineBoxPoints_iff.mp hq).2.2
    have hev := eval_map_intCast_rat Fint (q.1 : ℤ) ((q.2 : ℤ) - (c : ℤ) * (q.1 : ℤ))
    have hcast : (((q.2 : ℤ) - (c : ℤ) * (q.1 : ℤ) : ℤ) : ℚ) = (q.2 : ℚ) - (c : ℚ) * (q.1 : ℚ) := by
      simp
    rw [hcast, Int.cast_natCast] at hev
    change Fq.eval ![(q.1 : ℚ), (q.2 : ℚ) - (c : ℚ) * (q.1 : ℚ)] = _ at hev
    rw [hFq0] at hev; exact Int.cast_eq_zero.mp hev.symm
  have hS_box : ∀ p ∈ S_Z, |p.1| ≤ (B : ℤ) ∧ |p.2| ≤ (B : ℤ) := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    rcases mem_affineBoxPoints_iff.mp hq with ⟨hq1, hq2, _⟩
    have hq1Z : (q.1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hq1
    have hq2Z : (q.2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hq2
    have hcZ : (c : ℤ) ≤ (r : ℤ) := by exact_mod_cast hc_le
    have hBN : (B : ℤ) = ((r : ℤ) + 1) * (N : ℤ) := by dsimp only [B]; push_cast; ring
    exact ⟨by rw [abs_of_nonneg (Int.natCast_nonneg q.1), hBN]; nlinarith,
      by rw [abs_le, hBN]; constructor <;> nlinarith⟩
  let toQ : ℤ × ℤ → ℚ × ℚ := fun p ↦ ((p.1 : ℚ), (p.2 : ℚ))
  have htoQ_inj : Function.Injective toQ := fun p₁ p₂ h ↦
    Prod.ext (Int.cast_injective (congrArg Prod.fst h)) (Int.cast_injective (congrArg Prod.snd h))
  -- Large-Height Dichotomy
  by_cases hbig : ∃ m, ((M_r - 1).factorial : ℤ) * (B : ℤ) ^ (r * (M_r - 1)) < |Fint.coeff m|
  · obtain ⟨G, hGdeg, hGndvd, hGzero⟩ :=
      exists_aux_poly_of_large_coeff hFint_deg hr1 (Nat.mul_pos (by omega) hN)
        hFint_prim hFint_irr S_Z hS_zero hS_box hbig
    have hfilt : (S_Z.image toQ).filter (fun q ↦ Fq.eval ![q.1, q.2] = 0 ∧ G.eval ![q.1, q.2] = 0) =
        S_Z.image toQ := by
      rw [Finset.filter_eq_self]
      intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact ⟨by rw [eval_map_intCast_rat, hS_zero p hp, Int.cast_zero], hGzero p hp⟩
    have hSZ_le : S_Z.card ≤ 2 * r ^ 3 := by
      have h1 := card_common_zeros_le_of_irreducible_not_dvd hFint_irr hFq_deg hr1 hFq_lead
        hGdeg hGndvd (S_Z.image toQ)
      rw [hfilt, Finset.card_image_of_injective _ htoQ_inj] at h1
      calc S_Z.card ≤ 2 * r ^ 2 * r := h1
        _ = 2 * r ^ 3 := by ring
    have hC_ge : (2 * r ^ 3 : ℝ) ≤ C_main := by
      have : (0 : ℝ) ≤ (m_primes : ℝ) * (r : ℝ) * ((2 ^ m_primes : ℕ) : ℝ) * (C_P + 1) *
          (2 * r ^ 2 * D : ℝ) + 1 := by positivity
      linarith
    calc ((F.affineBoxPoints N).card : ℝ) = (S_Z.card : ℝ) := by exact_mod_cast hcard_eq
      _ ≤ (2 * r ^ 3 : ℝ) := by exact_mod_cast hSZ_le
      _ ≤ C_main * 1 := by linarith
      _ ≤ C_main * (N : ℝ) ^ (1 / (r : ℝ) + ε) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
  -- Small-Height Regime
  push Not at hbig
  have hcoeff_le : ∀ m, |Fint.coeff m| ≤ (C_ht : ℤ) * (N : ℤ) ^ e_ht := fun m ↦ by
    have h1 := hbig m
    have hB_pow : (B : ℤ) ^ (r * (M_r - 1)) = ((r + 1 : ℤ) ^ (r * (M_r - 1))) * (N : ℤ) ^ e_ht := by
      dsimp only [B, e_ht]; push_cast; rw [mul_pow]
    rw [hB_pow] at h1
    have hCht : (C_ht : ℤ) = ((M_r - 1).factorial : ℤ) * (r + 1 : ℤ) ^ (r * (M_r - 1)) := by
      dsimp only [C_ht]; push_cast; rfl
    rw [hCht]; linarith
  set S_sing := S_Z.filter fun p ↦ (pderiv 0 Fint).eval ![p.1, p.2] = 0
  set S_reg := S_Z.filter fun p ↦ (pderiv 0 Fint).eval ![p.1, p.2] ≠ 0
  have hSZ_split : S_Z.card = S_sing.card + S_reg.card :=
    (Finset.card_filter_add_card_filter_not (s := S_Z)
      (p := fun p ↦ (pderiv 0 Fint).eval ![p.1, p.2] = 0)).symm
  have hsing_le : S_sing.card ≤ 2 * r ^ 3 := by
    have hfilt : (S_sing.image toQ).filter
        (fun q ↦ Fq.eval ![q.1, q.2] = 0 ∧ (pderiv 0 Fq).eval ![q.1, q.2] = 0) =
        S_sing.image toQ := by
      rw [Finset.filter_eq_self]
      intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpZ, hpD⟩
      exact ⟨by rw [eval_map_intCast_rat, hS_zero p hpZ, Int.cast_zero],
        by rw [pderiv_zero_map_intCast_rat, eval_map_intCast_rat, hpD, Int.cast_zero]⟩
    have hcard := card_singular_zeros_le_of_irreducible hFint_irr hFq_deg hr1 hFq_lead
      (S_sing.image toQ)
    rwa [hfilt, Finset.card_image_of_injective _ htoQ_inj] at hcard
  obtain ⟨P, Pset, hP_leR, hPset_card, hPset_prop, hPset_prod_gt, hpK_gt⟩ :=
    exists_bertrand_pool_for_box (s := s) (K := K) (E := E) (C_bad := C_bad) (e_bad := e_bad)
      hr hK_pos hN
  have hreg_cover : ∀ q ∈ S_reg, ∃ p ∈ Pset,
      ¬ (p : ℤ) ∣ Fint.coeff (Finsupp.single 0 r) ∧
      ¬ (p : ℤ) ∣ (pderiv 0 Fint).eval ![q.1, q.2] := by
    intro q hq; by_contra hall; push Not at hall
    set val : ℤ := Fint.coeff (Finsupp.single 0 r) * (pderiv 0 Fint).eval ![q.1, q.2]
    have hval_ne : val ≠ 0 := mul_ne_zero hFint_lead (Finset.mem_filter.mp hq).2
    have hprod_dvd : (∏ p ∈ Pset, p) ∣ val.natAbs :=
      Finset.prod_primes_dvd val.natAbs (fun p hp ↦ (hPset_prop p hp).1.prime) fun p hp ↦
        Int.natCast_dvd.mp (by
          by_cases h1 : (p : ℤ) ∣ Fint.coeff (Finsupp.single 0 r)
          · exact dvd_mul_of_dvd_left h1 _
          · exact dvd_mul_of_dvd_right (hall p hp h1) _)
    have hleZ : (∏ p ∈ Pset, (p : ℤ)) ≤ |val| := by
      have h1 : ((∏ p ∈ Pset, p : ℕ) : ℤ) ≤ (val.natAbs : ℤ) := by
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hval_ne) hprod_dvd
      rwa [Nat.cast_prod, Int.natCast_natAbs] at h1
    linarith [small_height_bad_prod_lt hN hFint_deg hcoeff_le
      (hS_box q (Finset.mem_filter.mp hq).1), hPset_prod_gt]
  let Pgood : Finset ℕ := Pset.filter fun p : ℕ ↦ ¬ (p : ℤ) ∣ Fint.coeff (Finsupp.single 0 r)
  let bucket (p : ℕ) (xy : ZMod p × ZMod p) : Finset (ℤ × ℤ) :=
    S_reg.filter fun q ↦ (q.1 : ZMod p) = xy.1 ∧ (q.2 : ZMod p) = xy.2 ∧
      ¬ (p : ℤ) ∣ (pderiv 0 Fint).eval ![q.1, q.2]
  let ZmodZeros (p : ℕ) : Finset (ZMod p × ZMod p) :=
    if hp : p.Prime then
      let _ : NeZero p := ⟨hp.ne_zero⟩
      Finset.univ.filter fun xy : ZMod p × ZMod p ↦
        (Fint.map (Int.castRingHom (ZMod p))).eval ![xy.1, xy.2] = 0
    else ∅
  have hSreg_bound : S_reg.card ≤ m_primes * (r * (2 ^ m_primes * P)) * (2 * r ^ 2 * D) := by
    have hsub : S_reg ⊆ Pgood.biUnion fun p ↦ (ZmodZeros p).biUnion fun xy ↦ bucket p xy := by
      intro q hq; obtain ⟨p, hp_mem, hp_lead, hp_sm⟩ := hreg_cover q hq
      have hp_prime : p.Prime := (hPset_prop p hp_mem).1
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_mem, hp_lead⟩,
        Finset.mem_biUnion.mpr ⟨((q.1 : ZMod p), (q.2 : ZMod p)), ?_,
          Finset.mem_filter.mpr ⟨hq, rfl, rfl, hp_sm⟩⟩⟩
      simp only [ZmodZeros, hp_prime, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [eval_map_intCast_zmod, hS_zero q (Finset.mem_filter.mp hq).1, Int.cast_zero]
    have hinner : ∀ p ∈ Pgood,
        (∑ xy ∈ ZmodZeros p, (bucket p xy).card) ≤ r * (2 ^ m_primes * P) * (2 * r ^ 2 * D) := by
      intro p hp
      have hp_mem : p ∈ Pset := (Finset.mem_filter.mp hp).1
      have hp_lead : ¬ (p : ℤ) ∣ Fint.coeff (Finsupp.single 0 r) := (Finset.mem_filter.mp hp).2
      have hp_prime : p.Prime := (hPset_prop p hp_mem).1
      have hzp : (ZmodZeros p).card ≤ r * p := by
        simp only [ZmodZeros, hp_prime, ↓reduceDIte]
        exact card_mod_p_zeros_le hp_prime Fint hFint_deg hp_lead
      have hbuck : ∀ xy : ZMod p × ZMod p, (bucket p xy).card ≤ 2 * r ^ 2 * D := fun xy ↦
        smooth_bucket_card_le hr1 hp_prime hFint_deg hFint_lead hFint_irr (bucket p xy)
          (fun q hq ↦ hS_zero q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
          (fun q hq ↦ hS_box q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
          xy (fun q hq ↦ (Finset.mem_filter.mp hq).2) (hpK_gt p hp_mem)
      calc ∑ xy ∈ ZmodZeros p, (bucket p xy).card
        _ ≤ ∑ _xy ∈ ZmodZeros p, (2 * r ^ 2 * D) := Finset.sum_le_sum fun xy _ ↦ hbuck xy
        _ = (ZmodZeros p).card * (2 * r ^ 2 * D) := by simp
        _ ≤ (r * p) * (2 * r ^ 2 * D) := Nat.mul_le_mul_right _ hzp
        _ ≤ (r * (2 ^ m_primes * P)) * (2 * r ^ 2 * D) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r (hPset_prop p hp_mem).2.2)
    have hSreg_le := (Finset.card_le_card hsub).trans
      ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
    calc S_reg.card ≤ ∑ p ∈ Pgood, r * (2 ^ m_primes * P) * (2 * r ^ 2 * D) :=
          hSreg_le.trans (Finset.sum_le_sum hinner)
      _ = Pgood.card * (r * (2 ^ m_primes * P) * (2 * r ^ 2 * D)) := by simp
      _ ≤ m_primes * (r * (2 ^ m_primes * P) * (2 * r ^ 2 * D)) :=
          Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hPset_card.le)
      _ = m_primes * (r * (2 ^ m_primes * P)) * (2 * r ^ 2 * D) := by ring
  have htot_real : ((F.affineBoxPoints N).card : ℝ) ≤
      (2 * r ^ 3 : ℝ) +
        (m_primes : ℝ) * (r : ℝ) * ((2 ^ m_primes : ℕ) : ℝ) * (P : ℝ) * (2 * r ^ 2 * D : ℝ) := by
    have hnat : (F.affineBoxPoints N).card ≤
        2 * r ^ 3 + m_primes * (r * (2 ^ m_primes * P)) * (2 * r ^ 2 * D) := by
      rw [hcard_eq, hSZ_split]; exact Nat.add_le_add hsing_le hSreg_bound
    have hcast : ((2 * r ^ 3 + m_primes * (r * (2 ^ m_primes * P)) * (2 * r ^ 2 * D) : ℕ) : ℝ) =
        (2 * r ^ 3 : ℝ) +
          (m_primes : ℝ) * (r : ℝ) * ((2 ^ m_primes : ℕ) : ℝ) * (P : ℝ) * (2 * r ^ 2 * D : ℝ) := by
      push_cast; ring
    rw [← hcast]; exact_mod_cast hnat
  have hP_bound : (P : ℝ) ≤ (C_P + 1) * (N : ℝ) ^ (1 / (r : ℝ) + ε) :=
    hP_leR.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN_ge1 hα_lt.le) (by positivity))
  calc ((F.affineBoxPoints N).card : ℝ)
    _ ≤ (2 * r ^ 3 : ℝ) +
          (m_primes : ℝ) * (r : ℝ) * ((2 ^ m_primes : ℕ) : ℝ) * (P : ℝ) * (2 * r ^ 2 * D : ℝ) :=
        htot_real
    _ ≤ (2 * r ^ 3 : ℝ) * (N : ℝ) ^ (1 / (r : ℝ) + ε) +
          (m_primes : ℝ) * (r : ℝ) * ((2 ^ m_primes : ℕ) : ℝ) *
            ((C_P + 1) * (N : ℝ) ^ (1 / (r : ℝ) + ε)) * (2 * r ^ 2 * D : ℝ) :=
        add_le_add (le_mul_of_one_le_right (by positivity) h1_le)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hP_bound (by positivity)) (by positivity))
    _ = ((2 * r ^ 3 : ℝ) + (m_primes : ℝ) * (r : ℝ) * ((2 ^ m_primes : ℕ) : ℝ) * (C_P + 1) *
          (2 * r ^ 2 * D : ℝ)) * (N : ℝ) ^ (1 / (r : ℝ) + ε) := by ring
    _ ≤ C_main * (N : ℝ) ^ (1 / (r : ℝ) + ε) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_main]; linarith) (by positivity)

end UniformBombieriPila

/-! ### Part 4: No-Linear-Factor Corollary -/

section NoLinearFactor

/-- **Uniform Bombieri--Pila Bound for Curves Without Linear Factors**: for every degree bound
`d` and every `ε > 0`, there exists `C > 0` (depending **only** on `d` and `ε`) such that for
every nonzero `F : MvPolynomial (Fin 2) ℚ` of total degree `≤ d` having no degree-1 factor in
`ℚ[X, Y]` and every `N ≥ 1`,
`#{(x, y) ∈ {0, …, N}^2 : F(x, y) = 0} ≤ C * N ^ (1 / 2 + ε)`. -/
theorem exists_card_affineBoxPoints_le_of_no_linear_factor
    (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : MvPolynomial (Fin 2) ℚ), F ≠ 0 → F.totalDegree ≤ d →
        (∀ L : MvPolynomial (Fin 2) ℚ, L ∣ F → L.totalDegree ≠ 1) →
        ∀ N : ℕ, 1 ≤ N →
          ((F.affineBoxPoints N).card : ℝ) ≤ C * (N : ℝ) ^ (1 / (2 : ℝ) + ε) := by
  classical
  have hex : ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
      (2 ≤ r → ∀ (F : MvPolynomial (Fin 2) ℚ), Irreducible F → F.totalDegree = r →
        ∀ N : ℕ, 1 ≤ N → ((F.affineBoxPoints N).card : ℝ) ≤ C * (N : ℝ) ^ (1 / (r : ℝ) + ε)) := by
    intro r
    by_cases hr : 2 ≤ r
    · obtain ⟨C, hC, hbound⟩ := exists_card_affineBoxPoints_le_of_irreducible hr hε
      exact ⟨C, hC, fun _ ↦ hbound⟩
    · exact ⟨1, one_pos, fun h ↦ False.elim (hr h)⟩
  let C_deg : ℕ → ℝ := fun r ↦ (hex r).choose
  have hC_deg_pos : ∀ r, 0 < C_deg r := fun r ↦ (hex r).choose_spec.1
  have hC_deg_bound : ∀ r, 2 ≤ r → ∀ (F : MvPolynomial (Fin 2) ℚ),
      Irreducible F → F.totalDegree = r → ∀ N : ℕ, 1 ≤ N →
        ((F.affineBoxPoints N).card : ℝ) ≤ C_deg r * (N : ℝ) ^ (1 / (r : ℝ) + ε) :=
    fun r hr ↦ (hex r).choose_spec.2 hr
  let C_max : ℝ := (Finset.range (d + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos d)⟩ C_deg
  have hC_max_pos : 0 < C_max :=
    lt_of_lt_of_le (hC_deg_pos 0)
      (Finset.le_sup' C_deg (Finset.mem_range.mpr (Nat.succ_pos d)))
  have hC_max_ge : ∀ r ≤ d, C_deg r ≤ C_max := fun r hr ↦
    Finset.le_sup' C_deg (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  have hind : ∀ k : ℕ, k ≤ d →
      ∀ (F : MvPolynomial (Fin 2) ℚ), F ≠ 0 → F.totalDegree = k →
        (∀ L : MvPolynomial (Fin 2) ℚ, L ∣ F → L.totalDegree ≠ 1) →
        ∀ N : ℕ, 1 ≤ N →
          ((F.affineBoxPoints N).card : ℝ) ≤ (k : ℝ) * C_max * (N : ℝ) ^ (1 / (2 : ℝ) + ε) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkd F hF0 hFdeg hno_lin N hN
      by_cases hk0 : k = 0
      · have hC : F = C (F.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (hFdeg.trans hk0)
        have hc0 : F.coeff 0 ≠ 0 := fun h0 ↦ hF0 (by rw [hC, h0, map_zero])
        have hemp : F.affineBoxPoints N = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
          hc0 (by have hev := (mem_affineBoxPoints_iff.mp hp).2.2; rwa [hC, eval_C] at hev)
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      · have hnot_unit : ¬ IsUnit F := by
          rw [isUnit_iff_totalDegree_of_isReduced]; intro h; omega
        by_cases hFirr : Irreducible F
        · have hk2 : 2 ≤ k := by
            by_contra hlt; exact hno_lin F dvd_rfl (hFdeg.trans (by omega))
          have hexp : 1 / (k : ℝ) + ε ≤ 1 / (2 : ℝ) + ε := by
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
              (by exact_mod_cast hk2 : (2 : ℝ) ≤ (k : ℝ))
            linarith
          have hrpow := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ))
            hexp
          have hCk : C_deg k ≤ (k : ℝ) * C_max :=
            (hC_max_ge k hkd).trans (le_mul_of_one_le_left hC_max_pos.le
              (by exact_mod_cast (by omega : 1 ≤ k)))
          calc ((F.affineBoxPoints N).card : ℝ)
            _ ≤ C_deg k * (N : ℝ) ^ (1 / (k : ℝ) + ε) := hC_deg_bound k hk2 F hFirr hFdeg N hN
            _ ≤ ((k : ℝ) * C_max) * (N : ℝ) ^ (1 / (2 : ℝ) + ε) :=
                mul_le_mul hCk hrpow (by positivity) (by positivity)
        · have hfac : ∃ A B, F = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
            rw [irreducible_iff] at hFirr; push Not at hFirr; exact hFirr hnot_unit
          rcases hfac with ⟨A, B, hFAB, hAnu, hBnu⟩
          have hA0 : A ≠ 0 := fun h0 ↦ hF0 (by rw [hFAB, h0, zero_mul])
          have hB0 : B ≠ 0 := fun h0 ↦ hF0 (by rw [hFAB, h0, mul_zero])
          have hA_pos : 0 < A.totalDegree := Nat.pos_of_ne_zero fun h0 ↦
            hAnu ((isUnit_iff_totalDegree_of_isReduced).mpr
              ⟨isUnit_iff_ne_zero.mpr fun hc ↦ hA0 (by
                rw [totalDegree_eq_zero_iff_eq_C.mp h0, hc, map_zero]), h0⟩)
          have hB_pos : 0 < B.totalDegree := Nat.pos_of_ne_zero fun h0 ↦
            hBnu ((isUnit_iff_totalDegree_of_isReduced).mpr
              ⟨isUnit_iff_ne_zero.mpr fun hc ↦ hB0 (by
                rw [totalDegree_eq_zero_iff_eq_C.mp h0, hc, map_zero]), h0⟩)
          have hdeg_sum : A.totalDegree + B.totalDegree = k := by
            rw [← hFdeg, hFAB, totalDegree_mul_of_isDomain hA0 hB0]
          have hA_bd := ih A.totalDegree (by omega) (by omega) A hA0 rfl
            (fun L hL ↦ hno_lin L (hL.trans ⟨B, hFAB⟩)) N hN
          have hB_bd := ih B.totalDegree (by omega) (by omega) B hB0 rfl
            (fun L hL ↦ hno_lin L (hL.trans ⟨A, by rw [hFAB, mul_comm]⟩)) N hN
          have hmul_card : ((F.affineBoxPoints N).card : ℝ) ≤
              ((A.affineBoxPoints N).card : ℝ) + ((B.affineBoxPoints N).card : ℝ) := by
            rw [hFAB]; exact_mod_cast card_affineBoxPoints_mul_le A B N
          have hsum_cast : ((A.totalDegree : ℝ) + (B.totalDegree : ℝ)) = (k : ℝ) := by
            exact_mod_cast hdeg_sum
          calc ((F.affineBoxPoints N).card : ℝ)
            _ ≤ ((A.affineBoxPoints N).card : ℝ) + ((B.affineBoxPoints N).card : ℝ) := hmul_card
            _ ≤ (A.totalDegree : ℝ) * C_max * (N : ℝ) ^ (1 / (2 : ℝ) + ε) +
                  (B.totalDegree : ℝ) * C_max * (N : ℝ) ^ (1 / (2 : ℝ) + ε) :=
                add_le_add hA_bd hB_bd
            _ = ((A.totalDegree : ℝ) + (B.totalDegree : ℝ)) * C_max *
                  (N : ℝ) ^ (1 / (2 : ℝ) + ε) := by ring
            _ = (k : ℝ) * C_max * (N : ℝ) ^ (1 / (2 : ℝ) + ε) := by rw [hsum_cast]
  refine ⟨((d : ℝ) + 1) * C_max, by positivity, fun F hF0 hFdeg hno_lin N hN ↦ ?_⟩
  refine (hind F.totalDegree hFdeg F hF0 rfl hno_lin N hN).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hC_max_pos.le) (by positivity))
  have : (F.totalDegree : ℝ) ≤ (d : ℝ) := by exact_mod_cast hFdeg
  linarith

end NoLinearFactor

/-! ### Part 5: Active Positive and Sharpness Witnesses -/

section Witnesses

/-- Active witness irreducibility: the parabola `X 1 - X 0 ^ 2` is irreducible in `ℚ[X, Y]`. -/
theorem irreducible_parabola :
    Irreducible (X (1 : Fin 2) - X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) := by
  have h := irreducible_X_sub_poly (Polynomial.X ^ 2)
  rwa [map_pow, Polynomial.aeval_X] at h

/-- Active witness degree: the parabola `X 1 - X 0 ^ 2` has total degree `2`. -/
theorem totalDegree_parabola :
    (X (1 : Fin 2) - X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).totalDegree = 2 := by
  refine le_antisymm ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_pow _ _).trans (by simp)
  · have hcoeff : (X (1 : Fin 2) - X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).coeff
        (Finsupp.single 0 2) ≠ 0 := by
      have hsq : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ) =
          monomial (Finsupp.single 0 2) 1 := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]; simp
      have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 2 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
      rw [coeff_sub, hsq, X, coeff_monomial, coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
      norm_num
    have hle := le_totalDegree (mem_support_iff.mpr hcoeff)
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero] at hle

/-- **Positive witness (parabola `Y - X ^ 2`)**: the irreducible degree-2 curve `X 1 - X 0 ^ 2 = 0`
contains at least `Nat.sqrt N + 1` points in `{0, …, N}^2`, matching the `N ^ (1 / 2)` exponent in
`exists_card_affineBoxPoints_le_of_irreducible`. -/
theorem parabola_card_affineBoxPoints_ge (N : ℕ) :
    Nat.sqrt N + 1 ≤
      ((X (1 : Fin 2) - X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).affineBoxPoints N).card := by
  classical
  let f : ℕ → ℕ × ℕ := fun x ↦ (x, x ^ 2)
  have hsub : (Finset.range (Nat.sqrt N + 1)).image f ⊆
      (X (1 : Fin 2) - X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).affineBoxPoints N := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    have hx_le : x ≤ Nat.sqrt N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    rw [mem_affineBoxPoints_iff]
    exact ⟨hx_le.trans (Nat.sqrt_le_self N),
      by dsimp only [f]; rw [sq]; exact (Nat.mul_le_mul hx_le hx_le).trans (Nat.sqrt_le N),
      by simp [f]⟩
  calc Nat.sqrt N + 1 = (Finset.range (Nat.sqrt N + 1)).card := (Finset.card_range _).symm
    _ = ((Finset.range (Nat.sqrt N + 1)).image f).card :=
        (Finset.card_image_of_injective _ fun a b h ↦ congrArg Prod.fst h).symm
    _ ≤ ((X (1 : Fin 2) - X 0 ^ 2 : MvPolynomial (Fin 2) ℚ).affineBoxPoints N).card :=
        Finset.card_le_card hsub

/-- Sharpness witness irreducibility: the diagonal line `X 0 - X 1` is irreducible in `ℚ[X, Y]`. -/
theorem irreducible_diagonal :
    Irreducible (X (0 : Fin 2) - X 1 : MvPolynomial (Fin 2) ℚ) := by
  have h1 : Irreducible (X (1 : Fin 2) - X 0 : MvPolynomial (Fin 2) ℚ) := by
    have h := irreducible_X_sub_poly Polynomial.X
    rwa [Polynomial.aeval_X] at h
  have hmul : (X (0 : Fin 2) - X 1 : MvPolynomial (Fin 2) ℚ) = (X 1 - X 0) * (-1) := by ring
  rw [hmul]
  exact (associated_mul_unit_left _ (-1) isUnit_one.neg).irreducible_iff.mpr h1

/-- Sharpness witness degree: the diagonal line `X 0 - X 1` has total degree `1`. -/
theorem totalDegree_diagonal :
    (X (0 : Fin 2) - X 1 : MvPolynomial (Fin 2) ℚ).totalDegree = 1 := by
  refine le_antisymm ((totalDegree_sub _ _).trans (max_le (by simp) (by simp))) ?_
  have hcoeff : (X (0 : Fin 2) - X 1 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 1) ≠ 0 := by
    have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
    rw [coeff_sub, X, X, coeff_monomial, coeff_monomial,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
    norm_num
  have hle := le_totalDegree (mem_support_iff.mpr hcoeff)
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero] at hle

/-- **Sharpness witness (diagonal line `X - Y`)**: the linear polynomial `X 0 - X 1` has exactly
`N + 1` box points in `{0, …, N}^2`. -/
theorem diagonal_card_affineBoxPoints_eq (N : ℕ) :
    ((X (0 : Fin 2) - X 1 : MvPolynomial (Fin 2) ℚ).affineBoxPoints N).card = N + 1 := by
  classical
  have hEq : (X (0 : Fin 2) - X 1 : MvPolynomial (Fin 2) ℚ).affineBoxPoints N =
      (Finset.range (N + 1)).image (fun x ↦ (x, x)) := by
    ext p
    simp only [mem_affineBoxPoints_iff, Finset.mem_image, Finset.mem_range, map_sub, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_eq_zero,
      Nat.cast_inj]
    exact ⟨fun ⟨h1, _, hEq⟩ ↦ ⟨p.1, by omega, Prod.ext rfl hEq⟩,
      fun ⟨x, hx, h⟩ ↦ h ▸ ⟨by omega, by omega, rfl⟩⟩
  rw [hEq, Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h), Finset.card_range]

/-- **Sharpness of the `r ≥ 2` / no-linear-factor hypothesis**: the irreducible linear curve
`X 0 - X 1 = 0` violates any upper bound of the form `C * N ^ (1 / 2 + 1 / 4)` for all `N ≥ 1`. -/
theorem not_exists_sublinear_bound_diagonal :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (((X (0 : Fin 2) - X 1 : MvPolynomial (Fin 2) ℚ).affineBoxPoints N).card : ℝ) ≤
        C * (N : ℝ) ^ (1 / (2 : ℝ) + 1 / (4 : ℝ)) := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let N : ℕ := (k + 1) ^ 4
  have hb := hbound N (one_le_pow₀ (by omega))
  rw [diagonal_card_affineBoxPoints_eq] at hb
  have hpow : ((N : ℝ) ^ (1 / (2 : ℝ) + 1 / (4 : ℝ))) = ((k : ℝ) + 1) ^ 3 := by
    have hNcast : (N : ℝ) = ((k : ℝ) + 1) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [N]; push_cast; rfl
    rw [hNcast, ← Real.rpow_mul (by positivity),
      show (4 : ℝ) * (1 / 2 + 1 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow, show ((N + 1 : ℕ) : ℝ) = ((k : ℝ) + 1) ^ 4 + 1 by dsimp only [N]; push_cast; ring] at hb
  have hC_lt : C < (k : ℝ) + 1 := by linarith
  have hstrict : C * ((k : ℝ) + 1) ^ 3 < ((k : ℝ) + 1) ^ 4 := by
    calc C * ((k : ℝ) + 1) ^ 3 < ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 3 :=
          mul_lt_mul_of_pos_right hC_lt (by positivity)
      _ = ((k : ℝ) + 1) ^ 4 := by ring
  linarith

end Witnesses

end MvPolynomial
