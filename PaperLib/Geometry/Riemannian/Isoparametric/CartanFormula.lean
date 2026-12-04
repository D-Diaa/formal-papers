/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Cartan's Fundamental Formula for Isoparametric Hypersurfaces

Algebraic and trigonometric foundations of Cartan's fundamental identity for the principal
curvatures $\lambda_1, \dots, \lambda_g$ and multiplicities $m_1, \dots, m_g$ of an
isoparametric hypersurface in a space form of constant sectional curvature $c \in \mathbb{R}$,
proved under standard Lean axioms:

$$\sum_{j \ne i} m_j \frac{c + \lambda_i \lambda_j}{\lambda_i - \lambda_j} = 0
  \qquad (i \in \mathrm{Fin}\ g).$$

1. **Fundamental identity & symmetries**: `PaperLib.Isoparametric.SatisfiesCartanIdentity`
   together with its unfolding equivalence, triviality for $g \le 1$, sign-reversal invariance
   ($\lambda \mapsto -\lambda$), and permutation invariance under
   $\mathrm{Equiv.Perm}\ (\mathrm{Fin}\ g)$.
2. **Euclidean classification ($c = 0$)**:
   `PaperLib.Isoparametric.card_le_two_of_satisfiesCartanIdentity_zero` proves $g \le 2$ for
   distinct principal curvatures with positive multiplicities,
   `PaperLib.Isoparametric.mul_eq_neg_of_satisfiesCartanIdentity_two` proves
   $\lambda_0 \lambda_1 = -c$ for $g = 2$ and arbitrary $c \in \mathbb{R}$, and
   `PaperLib.Isoparametric.mul_eq_zero_of_satisfiesCartanIdentity_zero_two` specializes to $c = 0$.
3. **Hyperbolic and non-positive classification ($c \le 0$)**:
   `PaperLib.Isoparametric.card_le_two_of_satisfiesCartanIdentity_neg` and
   `PaperLib.Isoparametric.card_le_two_of_satisfiesCartanIdentity_nonpos` prove $g \le 2$ for
   $c < 0$ and $c \le 0$, with the $g = 2$ product identity $\lambda_0 \lambda_1 = -c$ (in
   particular $\lambda_0 \lambda_1 = 1$ for $c = -1$).
4. **Spherical equal-multiplicity theorem ($c = 1$)**:
   `PaperLib.Isoparametric.cot_sub_eq_cartanTerm`,
   `PaperLib.Isoparametric.satisfiesCartanIdentity_one_cot_iff_sum_cot_sub`,
   `PaperLib.Isoparametric.cartan_equal_multiplicity_angles` (establishing
   $\theta_i = \theta_0 + i \pi / g$ via a complex polynomial differential equation),
   the converse `PaperLib.Isoparametric.satisfiesCartanIdentity_one_of_arithProg` (establishing
   non-vacuity for every $g \ge 1$), and `PaperLib.Isoparametric.focalAngles` with uniform spacing
   $\pi / g$ over the $2g$ focal angles.

## Main definitions

* `PaperLib.Isoparametric.SatisfiesCartanIdentity`: algebraic Cartan identity for principal
  curvatures `lam : Fin g → ℝ` and multiplicities `m : Fin g → ℕ` in ambient curvature `c`.
* `PaperLib.Isoparametric.focalAngles`: the `2 * g` focal angles along a normal great circle on
  the unit sphere determined by `θ : Fin g → (0, π)`.

## Main results

* `PaperLib.Isoparametric.satisfiesCartanIdentity_iff`,
  `PaperLib.Isoparametric.satisfiesCartanIdentity_of_le_one`,
  `PaperLib.Isoparametric.satisfiesCartanIdentity_neg`,
  `PaperLib.Isoparametric.satisfiesCartanIdentity_comp_equiv`: unfolding and symmetry properties of
  Cartan's fundamental identity.
* `PaperLib.Isoparametric.card_le_two_of_satisfiesCartanIdentity_zero`,
  `PaperLib.Isoparametric.mul_eq_neg_of_satisfiesCartanIdentity_two`,
  `PaperLib.Isoparametric.mul_eq_zero_of_satisfiesCartanIdentity_zero_two`: Euclidean (`c = 0`)
  `g ≤ 2` classification, general `g = 2` curvature product `λ₀ λ₁ = -c`, and vanishing product for
  `c = 0`.
* `PaperLib.Isoparametric.card_le_two_of_satisfiesCartanIdentity_neg`,
  `PaperLib.Isoparametric.card_le_two_of_satisfiesCartanIdentity_nonpos`,
  `PaperLib.Isoparametric.mul_eq_neg_of_satisfiesCartanIdentity_neg_two`: hyperbolic (`c < 0`)
  and non-positive (`c ≤ 0`) `g ≤ 2` classification and curvature product `λ₀ λ₁ = -c` for `g = 2`.
* `PaperLib.Isoparametric.cot_sub_eq_cartanTerm`,
  `PaperLib.Isoparametric.satisfiesCartanIdentity_one_cot_iff_sum_cot_sub`,
  `PaperLib.Isoparametric.cartan_equal_multiplicity_angles`,
  `PaperLib.Isoparametric.satisfiesCartanIdentity_one_of_arithProg`,
  `PaperLib.Isoparametric.focalAngles_of_lt`,
  `PaperLib.Isoparametric.focalAngles_of_ge`,
  `PaperLib.Isoparametric.focalAngles_eq_arithProg`,
  `PaperLib.Isoparametric.focalAngles_succ_sub`: Cartan's spherical (`c = 1`) equal-multiplicity
  classification, converse non-vacuity for all `g ≥ 1`, and uniform focal-angle spacing `π / g`.

## References

* É. Cartan, *Familles de surfaces isoparamétriques dans les espaces à courbure constante*,
  Ann. Mat. Pura Appl. **17** (1938), 177–191, doi:10.1007/bf02410700.
* H. F. Münzner, *Isoparametrische Hyperflächen in Sphären*, Math. Ann. **251** (1980), 57–71,
  doi:10.1007/bf01420281.
* T. E. Cecil and P. J. Ryan, *Geometry of Hypersurfaces*, Springer Monographs in Mathematics,
  Springer, New York, 2015, doi:10.1007/978-1-4939-3246-7.
* G. Thorbergsson, *A Survey on Isoparametric Hypersurfaces and Their Generalizations*, in
  *Handbook of Differential Geometry*, Vol. I, North-Holland, Amsterdam, 2000, 963–995,
  doi:10.1016/s1874-5741(00)80013-8.

## Tags

isoparametric hypersurface, Cartan formula, principal curvatures, focal angles, space form
-/

public section

open scoped BigOperators
open Polynomial

namespace PaperLib.Isoparametric

/-! ### 1. Cartan's Fundamental Identity and Basic Symmetries -/

/-- **Cartan's fundamental identity** for principal curvatures `lam : Fin g → ℝ` and
multiplicities `m : Fin g → ℕ` in a space form of constant sectional curvature `c`:
for every `i : Fin g`,
$\sum_{j \ne i} m_j \frac{c + \lambda_i \lambda_j}{\lambda_i - \lambda_j} = 0$.

In geometric applications the principal curvatures are assumed pairwise distinct
(`Function.Injective lam`), so every denominator `lam i - lam j` with `j ≠ i` is nonzero; without
injectivity, the division follows Lean's total convention `x / 0 = 0`. -/
def SatisfiesCartanIdentity (c : ℝ) {g : ℕ} (lam : Fin g → ℝ) (m : Fin g → ℕ) : Prop :=
  ∀ i : Fin g, ∑ j ∈ Finset.univ.erase i, (m j : ℝ) * ((c + lam i * lam j) / (lam i - lam j)) = 0

/-- Unfolding characterization of `SatisfiesCartanIdentity`. -/
theorem satisfiesCartanIdentity_iff {c : ℝ} {g : ℕ} {lam : Fin g → ℝ} {m : Fin g → ℕ} :
    SatisfiesCartanIdentity c lam m ↔
      ∀ i : Fin g,
        ∑ j ∈ Finset.univ.erase i, (m j : ℝ) * ((c + lam i * lam j) / (lam i - lam j)) = 0 :=
  Iff.rfl

/-- Cartan's identity holds vacuously whenever `g ≤ 1`, since `Finset.univ.erase i` is empty. -/
theorem satisfiesCartanIdentity_of_le_one (c : ℝ) {g : ℕ} (hg : g ≤ 1)
    (lam : Fin g → ℝ) (m : Fin g → ℕ) : SatisfiesCartanIdentity c lam m := by
  intro i
  have hsub : Subsingleton (Fin g) := Fin.subsingleton_iff_le_one.mpr hg
  have hempty : Finset.univ.erase i = ∅ := by ext j; simp [Subsingleton.elim j i]
  rw [hempty, Finset.sum_empty]

/-- Cartan's identity is invariant under reversing the sign of all principal curvatures
`lam ↦ -lam` (corresponding to reversing the unit normal vector). -/
theorem satisfiesCartanIdentity_neg {c : ℝ} {g : ℕ} {lam : Fin g → ℝ} {m : Fin g → ℕ}
    (h : SatisfiesCartanIdentity c lam m) : SatisfiesCartanIdentity c (fun i ↦ -lam i) m := by
  intro i
  have hterm :
      ∑ j ∈ Finset.univ.erase i,
          (m j : ℝ) * ((c + -lam i * -lam j) / (-lam i - -lam j)) =
        -(∑ j ∈ Finset.univ.erase i,
          (m j : ℝ) * ((c + lam i * lam j) / (lam i - lam j))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hden : -lam i - -lam j = -(lam i - lam j) := by ring
    rw [neg_mul_neg, hden, div_neg, mul_neg]
  rw [hterm, h i, neg_zero]

/-- Cartan's identity is invariant under permuting the indices of the principal curvatures
and their multiplicities by `σ : Equiv.Perm (Fin g)`. -/
theorem satisfiesCartanIdentity_comp_equiv {c : ℝ} {g : ℕ} {lam : Fin g → ℝ} {m : Fin g → ℕ}
    (σ : Equiv.Perm (Fin g)) (h : SatisfiesCartanIdentity c lam m) :
    SatisfiesCartanIdentity c (lam ∘ σ) (m ∘ σ) := by
  intro i
  have hsum :
      ∑ j ∈ Finset.univ.erase i,
          ((m ∘ σ) j : ℝ) * ((c + (lam ∘ σ) i * (lam ∘ σ) j) / ((lam ∘ σ) i - (lam ∘ σ) j)) =
        ∑ k ∈ Finset.univ.erase (σ i),
          (m k : ℝ) * ((c + lam (σ i) * lam k) / (lam (σ i) - lam k)) := by
    refine Finset.sum_bij (fun j _ ↦ σ j) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_erase.mpr
        ⟨fun heq ↦ (Finset.mem_erase.mp hj).1 (σ.injective heq), Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ heq
      exact σ.injective heq
    · intro k hk
      refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      exact (Finset.mem_erase.mp hk).1 (by rw [← heq, σ.apply_symm_apply])
    · intro j _
      rfl
  rw [hsum, h (σ i)]

/-! ### 2. Cartan's `g ≤ 2` Theorem for Euclidean Space (`c = 0`) -/

private lemma eq_zero_of_ne_min_pos {g : ℕ} {lam : Fin g → ℝ} {m : Fin g → ℕ}
    (hinj : Function.Injective lam) (hm : ∀ i, 0 < m i)
    (hcartan : SatisfiesCartanIdentity 0 lam m)
    {i : Fin g} (hi_pos : 0 < lam i) (hi_min : ∀ j, 0 < lam j → lam i ≤ lam j) :
    ∀ j, j ≠ i → lam j = 0 := by
  have hnonpos : ∀ j ∈ Finset.univ.erase i,
      (m j : ℝ) * ((0 + lam i * lam j) / (lam i - lam j)) ≤ 0 := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hmpos : (0 : ℝ) < m j := Nat.cast_pos.mpr (hm j)
    refine mul_nonpos_of_nonneg_of_nonpos hmpos.le ?_
    rw [zero_add]
    rcases lt_trichotomy (lam j) 0 with hjneg | hjzero | hjpos
    · exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hi_pos.le hjneg.le) (by linarith)
    · rw [hjzero, mul_zero, zero_div]
    · have hlt : lam i < lam j :=
        lt_of_le_of_ne (hi_min j hjpos) (fun heq ↦ hji (hinj heq.symm))
      exact div_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hi_pos.le hjpos.le) (by linarith)
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp (hcartan i)
  intro j hji
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have hterm := hzero j hjmem
  have hmne : (m j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hm j)).ne'
  have hdiv : (0 + lam i * lam j) / (lam i - lam j) = 0 :=
    (mul_eq_zero.mp hterm).resolve_left hmne
  have hden : lam i - lam j ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hji (hinj heq.symm))
  have hnum : lam i * lam j = 0 := by
    rw [zero_add] at hdiv
    exact (div_eq_zero_iff.mp hdiv).resolve_right hden
  exact (mul_eq_zero.mp hnum).resolve_left hi_pos.ne'

private lemma card_le_two_of_exists_pos_zero {g : ℕ} {lam : Fin g → ℝ} {m : Fin g → ℕ}
    (hinj : Function.Injective lam) (hm : ∀ i, 0 < m i)
    (hcartan : SatisfiesCartanIdentity 0 lam m)
    (hpos : ∃ i : Fin g, 0 < lam i) : g ≤ 2 := by
  classical
  let s : Finset (Fin g) := Finset.univ.filter fun i ↦ 0 < lam i
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i, hi_mem, hi_min⟩ := s.exists_min_image lam hs
  have hi_pos : 0 < lam i := (Finset.mem_filter.mp hi_mem).2
  have hi_min' : ∀ j, 0 < lam j → lam i ≤ lam j := fun j hj ↦
    hi_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have hall := eq_zero_of_ne_min_pos hinj hm hcartan hi_pos hi_min'
  have herase : (Finset.univ.erase i).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro j₁ hj₁ j₂ hj₂
    exact hinj ((hall j₁ (Finset.mem_erase.mp hj₁).1).trans
      (hall j₂ (Finset.mem_erase.mp hj₂).1).symm)
  have hcard : (Finset.univ.erase i).card + 1 = g := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨i⟩).ne')
  omega

private lemma card_le_two_of_no_pos_of_no_neg {g : ℕ} {lam : Fin g → ℝ}
    (hinj : Function.Injective lam) (hpos : ¬ ∃ i : Fin g, 0 < lam i)
    (hneg : ¬ ∃ i : Fin g, lam i < 0) : g ≤ 2 := by
  have hall0 : ∀ i : Fin g, lam i = 0 := fun i ↦ by
    have h1 : ¬ 0 < lam i := fun h ↦ hpos ⟨i, h⟩
    have h2 : ¬ lam i < 0 := fun h ↦ hneg ⟨i, h⟩
    linarith
  have hcard : (Finset.univ : Finset (Fin g)).card ≤ 1 :=
    Finset.card_le_one.mpr fun i _ j _ ↦ hinj ((hall0 i).trans (hall0 j).symm)
  rw [Finset.card_fin] at hcard
  omega

/-- **Cartan's `g ≤ 2` theorem in Euclidean space (`c = 0`)**: an injective family of
principal curvatures with positive multiplicities satisfying Cartan's identity for `c = 0`
has at most `2` distinct principal curvatures. -/
theorem card_le_two_of_satisfiesCartanIdentity_zero {g : ℕ} {lam : Fin g → ℝ} {m : Fin g → ℕ}
    (hinj : Function.Injective lam) (hm : ∀ i, 0 < m i)
    (hcartan : SatisfiesCartanIdentity 0 lam m) : g ≤ 2 := by
  by_cases hpos : ∃ i : Fin g, 0 < lam i
  · exact card_le_two_of_exists_pos_zero hinj hm hcartan hpos
  · by_cases hneg : ∃ i : Fin g, lam i < 0
    · obtain ⟨i, hi⟩ := hneg
      have hinj' : Function.Injective (fun k ↦ -lam k) := neg_injective.comp hinj
      exact card_le_two_of_exists_pos_zero hinj' hm (satisfiesCartanIdentity_neg hcartan)
        ⟨i, neg_pos.mpr hi⟩
    · exact card_le_two_of_no_pos_of_no_neg hinj hpos hneg

/-- For any ambient curvature `c : ℝ`, when `g = 2` Cartan's identity for two distinct principal
curvatures with positive multiplicities forces `lam 0 * lam 1 = -c`. -/
theorem mul_eq_neg_of_satisfiesCartanIdentity_two {c : ℝ} {lam : Fin 2 → ℝ} {m : Fin 2 → ℕ}
    (hinj : Function.Injective lam) (hm : ∀ i, 0 < m i)
    (hcartan : SatisfiesCartanIdentity c lam m) :
    lam 0 * lam 1 = -c := by
  have h0 := hcartan 0
  have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [herase, Finset.sum_singleton] at h0
  have hmne : (m 1 : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hm 1)).ne'
  have hdiv : (c + lam 0 * lam 1) / (lam 0 - lam 1) = 0 :=
    (mul_eq_zero.mp h0).resolve_left hmne
  have hden : lam 0 - lam 1 ≠ 0 :=
    sub_ne_zero.mpr (fun heq ↦ absurd (hinj heq) (by decide))
  have hnum : c + lam 0 * lam 1 = 0 :=
    (div_eq_zero_iff.mp hdiv).resolve_right hden
  linarith

/-- When `g = 2` in Euclidean space (`c = 0`), Cartan's identity forces one of the two
distinct principal curvatures to vanish: `lam 0 * lam 1 = 0`. -/
theorem mul_eq_zero_of_satisfiesCartanIdentity_zero_two {lam : Fin 2 → ℝ} {m : Fin 2 → ℕ}
    (hinj : Function.Injective lam) (hm : ∀ i, 0 < m i)
    (hcartan : SatisfiesCartanIdentity 0 lam m) :
    lam 0 * lam 1 = 0 := by
  simpa using mul_eq_neg_of_satisfiesCartanIdentity_two hinj hm hcartan

/-! ### 3. Cartan's `g ≤ 2` Theorem for Hyperbolic Space (`c < 0`) -/

private lemma mul_eq_neg_of_ne_min_neg {c : ℝ} (hc : c < 0) {g : ℕ}
    {lam : Fin g → ℝ} {m : Fin g → ℕ}
    (hinj : Function.Injective lam) (hm : ∀ i, 0 < m i)
    (hcartan : SatisfiesCartanIdentity c lam m)
    {i : Fin g} (hi_neg : lam i < 0)
    (hi_min : ∀ j, lam j < 0 →
      (-lam i) + (-c) / (-lam i) ≤ (-lam j) + (-c) / (-lam j)) :
    ∀ j, j ≠ i → lam i * lam j = -c := by
  have ht_pos : 0 < -lam i := neg_pos.mpr hi_neg
  have hnonneg : ∀ j ∈ Finset.univ.erase i,
      0 ≤ (m j : ℝ) * ((c + lam i * lam j) / (lam i - lam j)) := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hmpos : (0 : ℝ) < m j := Nat.cast_pos.mpr (hm j)
    refine mul_nonneg hmpos.le ?_
    by_cases hjneg : lam j < 0
    · have hs_pos : 0 < -lam j := neg_pos.mpr hjneg
      have hne : -lam j - -lam i ≠ 0 := by
        intro h
        exact hji (hinj (by linarith))
      have hmin := hi_min j hjneg
      have hprod : 0 ≤ (-lam j - -lam i) * ((-lam j) * (-lam i) - (-c)) := by
        have hdiff : 0 ≤ ((-lam j) + (-c) / (-lam j)) - ((-lam i) + (-c) / (-lam i)) :=
          sub_nonneg.mpr hmin
        have hrew :
            ((-lam j) + (-c) / (-lam j)) - ((-lam i) + (-c) / (-lam i)) =
              ((-lam j - -lam i) * ((-lam j) * (-lam i) - (-c))) / ((-lam j) * (-lam i)) := by
          have hlj : lam j ≠ 0 := hjneg.ne
          have hli : lam i ≠ 0 := hi_neg.ne
          field_simp [hlj, hli]
          ring
        rw [hrew] at hdiff
        have hden : 0 < (-lam j) * (-lam i) := mul_pos hs_pos ht_pos
        exact (div_nonneg_iff.mp hdiff).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le_of_gt hden))
      have hrew2 :
          (c + lam i * lam j) / (lam i - lam j) =
            ((-lam j - -lam i) * ((-lam j) * (-lam i) - (-c))) / (-lam j - -lam i) ^ 2 := by
        have hden_eq : lam i - lam j = -lam j - -lam i := by ring
        rw [hden_eq]
        field_simp [hne]
        ring
      rw [hrew2]
      exact div_nonneg hprod (sq_nonneg _)
    · have hjnonneg : 0 ≤ lam j := not_lt.mp hjneg
      have hnum : c + lam i * lam j < 0 := by
        have hmul : lam i * lam j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hi_neg.le hjnonneg
        linarith
      have hden : lam i - lam j < 0 := by linarith
      exact (div_pos_of_neg_of_neg hnum hden).le
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (hcartan i)
  intro j hji
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have hterm := hzero j hjmem
  have hmne : (m j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hm j)).ne'
  have hdiv : (c + lam i * lam j) / (lam i - lam j) = 0 :=
    (mul_eq_zero.mp hterm).resolve_left hmne
  have hden : lam i - lam j ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hji (hinj heq.symm))
  have hnum : c + lam i * lam j = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hden
  linarith

private lemma card_le_two_of_exists_neg_neg {c : ℝ} (hc : c < 0) {g : ℕ}
    {lam : Fin g → ℝ} {m : Fin g → ℕ}
    (hinj : Function.Injective lam) (hm : ∀ i, 0 < m i)
    (hcartan : SatisfiesCartanIdentity c lam m)
    (hneg : ∃ i : Fin g, lam i < 0) : g ≤ 2 := by
  classical
  let s : Finset (Fin g) := Finset.univ.filter fun i ↦ lam i < 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hneg
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let φ : Fin g → ℝ := fun j ↦ (-lam j) + (-c) / (-lam j)
  obtain ⟨i, hi_mem, hi_min⟩ := s.exists_min_image φ hs
  have hi_neg : lam i < 0 := (Finset.mem_filter.mp hi_mem).2
  have hi_min' : ∀ j, lam j < 0 → φ i ≤ φ j := fun j hj ↦
    hi_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have hall := mul_eq_neg_of_ne_min_neg hc hinj hm hcartan hi_neg hi_min'
  have herase : (Finset.univ.erase i).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro j₁ hj₁ j₂ hj₂
    have h1 := hall j₁ (Finset.mem_erase.mp hj₁).1
    have h2 := hall j₂ (Finset.mem_erase.mp hj₂).1
    exact hinj (mul_left_cancel₀ hi_neg.ne (h1.trans h2.symm))
  have hcard : (Finset.univ.erase i).card + 1 = g := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨i⟩).ne')
  omega

/-- **Cartan's `g ≤ 2` theorem in hyperbolic space (`c < 0`)**: an injective family of
principal curvatures with positive multiplicities satisfying Cartan's identity for `c < 0`
has at most `2` distinct principal curvatures. -/
theorem card_le_two_of_satisfiesCartanIdentity_neg {c : ℝ} (hc : c < 0) {g : ℕ}
    {lam : Fin g → ℝ} {m : Fin g → ℕ}
    (hinj : Function.Injective lam) (hm : ∀ i, 0 < m i)
    (hcartan : SatisfiesCartanIdentity c lam m) : g ≤ 2 := by
  by_cases hneg : ∃ i : Fin g, lam i < 0
  · exact card_le_two_of_exists_neg_neg hc hinj hm hcartan hneg
  · by_cases hpos : ∃ i : Fin g, 0 < lam i
    · obtain ⟨i, hi⟩ := hpos
      have hinj' : Function.Injective (fun k ↦ -lam k) := neg_injective.comp hinj
      exact card_le_two_of_exists_neg_neg hc hinj' hm (satisfiesCartanIdentity_neg hcartan)
        ⟨i, neg_lt_zero.mpr hi⟩
    · exact card_le_two_of_no_pos_of_no_neg hinj hpos hneg

/-- **Cartan's `g ≤ 2` theorem for non-positive ambient curvature (`c ≤ 0`)**: an injective
family of principal curvatures with positive multiplicities satisfying Cartan's identity for
`c ≤ 0` has at most `2` distinct principal curvatures. -/
theorem card_le_two_of_satisfiesCartanIdentity_nonpos {c : ℝ} (hc : c ≤ 0) {g : ℕ}
    {lam : Fin g → ℝ} {m : Fin g → ℕ}
    (hinj : Function.Injective lam) (hm : ∀ i, 0 < m i)
    (hcartan : SatisfiesCartanIdentity c lam m) : g ≤ 2 := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact card_le_two_of_satisfiesCartanIdentity_zero hinj hm hcartan
  · exact card_le_two_of_satisfiesCartanIdentity_neg hlt hinj hm hcartan

/-- Compatibility alias for `mul_eq_neg_of_satisfiesCartanIdentity_two`: when `g = 2`
(in particular in hyperbolic space `c < 0`, e.g. `lam 0 * lam 1 = 1` for `c = -1`), Cartan's
identity forces the two distinct principal curvatures to satisfy `lam 0 * lam 1 = -c`. -/
theorem mul_eq_neg_of_satisfiesCartanIdentity_neg_two {c : ℝ} {lam : Fin 2 → ℝ} {m : Fin 2 → ℕ}
    (hinj : Function.Injective lam) (hm : ∀ i, 0 < m i)
    (hcartan : SatisfiesCartanIdentity c lam m) :
    lam 0 * lam 1 = -c :=
  mul_eq_neg_of_satisfiesCartanIdentity_two hinj hm hcartan

/-! ### 4. Cartan's Equal-Multiplicity Theorem on the Sphere (`c = 1`) -/

/-- Cotangent difference identity in Cartan form: for `a, b ∈ (0, π)` with `a ≠ b`,
`cot (b - a) = (1 + cot a * cot b) / (cot a - cot b)`. -/
theorem cot_sub_eq_cartanTerm {a b : ℝ} (ha0 : 0 < a) (haπ : a < Real.pi)
    (hb0 : 0 < b) (hbπ : b < Real.pi) (hab : a ≠ b) :
    Real.cot (b - a) = (1 + Real.cot a * Real.cot b) / (Real.cot a - Real.cot b) := by
  have hsin_a : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha0 haπ).ne'
  have hsin_b : Real.sin b ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hb0 hbπ).ne'
  have hsin_ba : Real.sin (b - a) ≠ 0 := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    · have hpos : 0 < Real.sin (a - b) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have heq : Real.sin (b - a) = -Real.sin (a - b) := by
        rw [← Real.sin_neg]
        congr 1
        ring
      rw [heq]
      linarith
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.cos_sub, Real.sin_sub]
  have hden : Real.cos a / Real.sin a - Real.cos b / Real.sin b ≠ 0 := by
    have hrew : Real.cos a / Real.sin a - Real.cos b / Real.sin b =
        (Real.sin b * Real.cos a - Real.cos b * Real.sin a) / (Real.sin a * Real.sin b) := by
      field_simp [hsin_a, hsin_b]
    rw [hrew, ← Real.sin_sub]
    exact div_ne_zero hsin_ba (mul_ne_zero hsin_a hsin_b)
  field_simp [hsin_a, hsin_b, hsin_ba, hden]
  ring

/-- On the unit sphere (`c = 1`), for strictly increasing angles `θ : Fin g → (0, π)` and equal
positive multiplicities `m > 0`, Cartan's identity for `λ_i = cot (θ_i)` is equivalent to
$\sum_{j \ne i} \cot(\theta_j - \theta_i) = 0$ for every `i`. -/
theorem satisfiesCartanIdentity_one_cot_iff_sum_cot_sub {g : ℕ} {θ : Fin g → ℝ}
    (hstrict : StrictMono θ) (hrange : ∀ i, 0 < θ i ∧ θ i < Real.pi) {m : ℕ} (hm : 0 < m) :
    SatisfiesCartanIdentity 1 (fun i ↦ Real.cot (θ i)) (fun _ ↦ m) ↔
      ∀ i : Fin g, ∑ j ∈ Finset.univ.erase i, Real.cot (θ j - θ i) = 0 := by
  have hmne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [satisfiesCartanIdentity_iff]
  refine forall_congr' fun i ↦ ?_
  have hcongr :
      ∑ j ∈ Finset.univ.erase i,
          (m : ℝ) * ((1 + Real.cot (θ i) * Real.cot (θ j)) /
            (Real.cot (θ i) - Real.cot (θ j))) =
        (m : ℝ) * ∑ j ∈ Finset.univ.erase i, Real.cot (θ j - θ i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hne : θ i ≠ θ j := fun heq ↦ hji (hstrict.injective heq.symm)
    rw [cot_sub_eq_cartanTerm (hrange i).1 (hrange i).2 (hrange j).1 (hrange j).2 hne]
  rw [hcongr, mul_eq_zero]
  exact or_iff_right hmne

private lemma exp_two_I_mul_injective {g : ℕ} {θ : Fin g → ℝ}
    (hstrict : StrictMono θ) (hrange : ∀ i, 0 < θ i ∧ θ i < Real.pi) :
    Function.Injective (fun k : Fin g ↦ Complex.exp (2 * Complex.I * (θ k : ℂ))) := by
  intro i j hij
  dsimp only at hij
  have hsub : Complex.exp (2 * Complex.I * ((θ i - θ j : ℝ) : ℂ)) = 1 := by
    have harg : 2 * Complex.I * ((θ i - θ j : ℝ) : ℂ) =
        2 * Complex.I * (θ i : ℂ) - 2 * Complex.I * (θ j : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.exp_sub, hij, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hsub
  have hre : θ i - θ j = (n : ℝ) * Real.pi := by
    have hmul : ((2 * (θ i - θ j) : ℝ) : ℂ) * Complex.I =
        (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      calc
        2 * ((θ i : ℂ) - (θ j : ℂ)) * Complex.I =
            2 * Complex.I * ((θ i - θ j : ℝ) : ℂ) := by push_cast; ring
        _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
        _ = (n : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I := by ring
    have hreal : (2 * (θ i - θ j) : ℝ) = (n : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hmul)
    linarith
  have hlt1 : θ i - θ j < Real.pi := by linarith [(hrange i).2, (hrange j).1]
  have hgt1 : -Real.pi < θ i - θ j := by linarith [(hrange i).1, (hrange j).2]
  have hn_lt : (n : ℝ) < 1 := by
    have h1 : (n : ℝ) * Real.pi < 1 * Real.pi := by linarith
    exact lt_of_mul_lt_mul_right h1 Real.pi_pos.le
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by
    have h1 : (-1 : ℝ) * Real.pi < (n : ℝ) * Real.pi := by linarith
    exact lt_of_mul_lt_mul_right h1 Real.pi_pos.le
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hn_lt
    have h2 : -1 < n := by exact_mod_cast hn_gt
    omega
  have heq : θ i = θ j := by
    rw [hn0, Int.cast_zero, zero_mul] at hre
    linarith
  exact hstrict.injective heq

private lemma complex_cot_sub_eq_exp_ratio {a b : ℝ}
    (hne : Complex.exp (2 * Complex.I * (a : ℂ)) ≠ Complex.exp (2 * Complex.I * (b : ℂ))) :
    2 * Complex.exp (2 * Complex.I * (a : ℂ)) /
        (Complex.exp (2 * Complex.I * (a : ℂ)) - Complex.exp (2 * Complex.I * (b : ℂ))) - 1 =
      Complex.I * (Real.cot (b - a) : ℂ) := by
  set za : ℂ := Complex.exp (2 * Complex.I * (a : ℂ))
  set zb : ℂ := Complex.exp (2 * Complex.I * (b : ℂ))
  have hza_ne : za ≠ 0 := Complex.exp_ne_zero _
  have hsub_ne : za - zb ≠ 0 := sub_ne_zero.mpr hne
  have hexp : Complex.exp (2 * Complex.I * ((b - a : ℝ) : ℂ)) = zb / za := by
    have harg : 2 * Complex.I * ((b - a : ℝ) : ℂ) =
        2 * Complex.I * (b : ℂ) - 2 * Complex.I * (a : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.exp_sub]
  have h1sub : 1 - zb / za ≠ 0 := by
    intro h
    have : (za - zb) / za = 0 := by
      rw [sub_div, div_self hza_ne]
      exact h
    exact hsub_ne ((div_eq_zero_iff.mp this).resolve_right hza_ne)
  rw [Complex.ofReal_cot, Complex.cot_eq_exp_ratio, hexp]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hza_ne, hsub_ne, h1sub, hI]
  ring

private lemma eval_derivative_prod_X_sub_C {g : ℕ} (z : Fin g → ℂ) (i : Fin g) :
    (∏ k : Fin g, (X - C (z k))).derivative.eval (z i) =
      ∏ j ∈ Finset.univ.erase i, (z i - z j) := by
  rw [derivative_prod_finset, eval_finsetSum]
  rw [Finset.sum_eq_single i]
  · simp [eval_prod]
  · intro j _ hji
    rw [derivative_X_sub_C, mul_one, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) (by simp)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma eval_second_derivative_prod_X_sub_C {g : ℕ} (z : Fin g → ℂ) (i : Fin g) :
    (∏ k : Fin g, (X - C (z k))).derivative.derivative.eval (z i) =
      2 * ∑ j ∈ Finset.univ.erase i, ∏ k ∈ (Finset.univ.erase i).erase j, (z i - z k) := by
  have hder1 : (∏ k : Fin g, (X - C (z k))).derivative =
      ∑ a : Fin g, ∏ b ∈ Finset.univ.erase a, (X - C (z b)) := by
    rw [derivative_prod_finset]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [derivative_X_sub_C, mul_one]
  rw [hder1, map_sum, eval_finsetSum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 :
      (∏ b ∈ Finset.univ.erase i, (X - C (z b))).derivative.eval (z i) =
        ∑ j ∈ Finset.univ.erase i, ∏ k ∈ (Finset.univ.erase i).erase j, (z i - z k) := by
    rw [derivative_prod_finset, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [derivative_X_sub_C, mul_one, eval_prod]
    simp
  have h2 :
      ∑ a ∈ Finset.univ.erase i,
          (∏ b ∈ Finset.univ.erase a, (X - C (z b))).derivative.eval (z i) =
        ∑ j ∈ Finset.univ.erase i, ∏ k ∈ (Finset.univ.erase i).erase j, (z i - z k) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hai : a ≠ i := (Finset.mem_erase.mp ha).1
    rw [derivative_prod_finset, eval_finsetSum]
    rw [Finset.sum_eq_single i]
    · rw [derivative_X_sub_C, mul_one, eval_prod, Finset.erase_right_comm]
      simp
    · intro b _ hbi
      rw [derivative_X_sub_C, mul_one, eval_prod]
      have himem : i ∈ (Finset.univ.erase a).erase b :=
        Finset.mem_erase.mpr ⟨hbi.symm, Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ i⟩⟩
      exact Finset.prod_eq_zero himem (by simp)
    · intro hi
      exact absurd (Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ i⟩) hi
  rw [h1, h2, two_mul]

private lemma eval_ode_prod_X_sub_C {g : ℕ} (z : Fin g → ℂ) (hinj : Function.Injective z)
    (i : Fin g) :
    let P : ℂ[X] := ∏ k : Fin g, (X - C (z k))
    (X * P.derivative.derivative - C ((g - 1 : ℕ) : ℂ) * P.derivative).eval (z i) =
      (2 * z i * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ - ((g - 1 : ℕ) : ℂ)) *
        ∏ k ∈ Finset.univ.erase i, (z i - z k) := by
  intro P
  rw [eval_sub, eval_mul, eval_X, eval_mul, eval_C,
    eval_derivative_prod_X_sub_C z i, eval_second_derivative_prod_X_sub_C z i]
  have hsum_rew :
      ∑ j ∈ Finset.univ.erase i, ∏ k ∈ (Finset.univ.erase i).erase j, (z i - z k) =
        (∏ k ∈ Finset.univ.erase i, (z i - z k)) *
          ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : z i - z j ≠ 0 :=
      sub_ne_zero.mpr (fun heq ↦ (Finset.mem_erase.mp hj).1 (hinj heq.symm))
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ z i - z k) hj]
    field_simp [hne]
  rw [hsum_rew]
  ring

private lemma complex_I_mul_sum_cot_sub {g : ℕ} {θ : Fin g → ℝ}
    (hstrict : StrictMono θ) (hrange : ∀ i, 0 < θ i ∧ θ i < Real.pi) (i : Fin g) :
    let z : Fin g → ℂ := fun k ↦ Complex.exp (2 * Complex.I * (θ k : ℂ))
    Complex.I * ((∑ j ∈ Finset.univ.erase i, Real.cot (θ j - θ i) : ℝ) : ℂ) =
      2 * z i * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ - ((g - 1 : ℕ) : ℂ) := by
  intro z
  have hz_inj : Function.Injective z := exp_two_I_mul_injective hstrict hrange
  rw [Complex.ofReal_sum, Finset.mul_sum]
  have hcongr :
      ∑ j ∈ Finset.univ.erase i, Complex.I * (Real.cot (θ j - θ i) : ℂ) =
        ∑ j ∈ Finset.univ.erase i, (2 * z i / (z i - z j) - 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : z i ≠ z j := fun heq ↦ (Finset.mem_erase.mp hj).1 (hz_inj heq.symm)
    exact (complex_cot_sub_eq_exp_ratio hne).symm
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul, mul_one]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_eq_mul_inv]

private lemma prod_X_sub_C_ode_eval {g : ℕ} (z : Fin g → ℂ) (hinj : Function.Injective z)
    (hsum : ∀ i : Fin g, 2 * z i * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ = ((g - 1 : ℕ) : ℂ))
    (i : Fin g) :
    let P : ℂ[X] := ∏ k : Fin g, (X - C (z k))
    (X * P.derivative.derivative - C ((g - 1 : ℕ) : ℂ) * P.derivative).eval (z i) = 0 := by
  dsimp only
  rw [eval_ode_prod_X_sub_C z hinj i, hsum i, sub_self, zero_mul]

private lemma ode_coeff_formula (P : ℂ[X]) (g k : ℕ) :
    (X * P.derivative.derivative - C ((g - 1 : ℕ) : ℂ) * P.derivative).coeff k =
      ((k + 1 : ℕ) : ℂ) * ((k : ℂ) - ((g - 1 : ℕ) : ℂ)) * P.coeff (k + 1) := by
  rw [coeff_sub, coeff_C_mul, coeff_derivative]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero]
    simp
  | succ k =>
    rw [coeff_X_mul, coeff_derivative, coeff_derivative]
    push_cast
    ring

private lemma eq_zero_of_natDegree_lt_of_eval_zero {g : ℕ} {z : Fin g → ℂ}
    (hinj : Function.Injective z) {R : ℂ[X]} (hdeg : ∀ n, g ≤ n → R.coeff n = 0)
    (heval : ∀ i : Fin g, R.eval (z i) = 0) : R = 0 := by
  by_contra hRne
  have hR_deg : R.natDegree < g := by
    by_contra hge
    exact leadingCoeff_ne_zero.mpr hRne (hdeg R.natDegree (not_lt.mp hge))
  have hroots_sub : (Finset.univ.image z).val ⊆ R.roots := by
    intro w hw
    rw [Finset.mem_val, Finset.mem_image] at hw
    obtain ⟨i, _, rfl⟩ := hw
    exact (mem_roots hRne).mpr (heval i)
  have hle : (Finset.univ.image z).card ≤ R.roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.image z).nodup).mpr hroots_sub)
  have hcard_img : (Finset.univ.image z).card = g := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hroots_le : R.roots.card ≤ R.natDegree := card_roots' R
  omega

private lemma prod_X_sub_C_eq_X_pow_add_C_of_ode {g : ℕ} (hg : 0 < g) (z : Fin g → ℂ)
    (hinj : Function.Injective z)
    (hsum : ∀ i : Fin g, 2 * z i * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ = ((g - 1 : ℕ) : ℂ)) :
    (∏ k : Fin g, (X - C (z k))) = X ^ g + C ((∏ k : Fin g, (X - C (z k))).coeff 0) := by
  set P : ℂ[X] := ∏ k : Fin g, (X - C (z k))
  set Q : ℂ[X] := X * P.derivative.derivative - C ((g - 1 : ℕ) : ℂ) * P.derivative
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (z k)
  have hP_deg : P.natDegree = g := by
    rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (z k)]
    simp
  have hQ_coeff : ∀ k, Q.coeff k =
      ((k + 1 : ℕ) : ℂ) * ((k : ℂ) - ((g - 1 : ℕ) : ℂ)) * P.coeff (k + 1) :=
    ode_coeff_formula P g
  have hQ_eq_zero : Q = 0 := by
    refine eq_zero_of_natDegree_lt_of_eval_zero hinj ?_ (prod_X_sub_C_ode_eval z hinj hsum)
    intro k hk
    rw [hQ_coeff k, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  ext n
  rw [coeff_add, coeff_X_pow, coeff_C]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hg.ne]
  · rcases eq_or_ne n g with rfl | hng
    · simp only [↓reduceIte, hn0, add_zero]
      rw [← hP_deg, coeff_natDegree, hP_monic.leadingCoeff]
    · simp only [hng, hn0, ↓reduceIte, add_zero]
      rcases lt_or_gt_of_ne hng with hlt | hgt
      · have hq0 : Q.coeff (n - 1) = 0 := by rw [hQ_eq_zero, coeff_zero]
        rw [hQ_coeff (n - 1), Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)] at hq0
        have hfac1 : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have hfac2 : (((n - 1 : ℕ) : ℂ) - ((g - 1 : ℕ) : ℂ)) ≠ 0 := fun h ↦ by
          have : n - 1 = g - 1 := Nat.cast_injective (sub_eq_zero.mp h)
          omega
        exact (mul_eq_zero.mp hq0).resolve_left (mul_ne_zero hfac1 hfac2)
      · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Cartan's equal-multiplicity angle theorem on the unit sphere (`c = 1`)**: if
`0 < θ 0 < ⋯ < θ (g - 1) < π` are strictly increasing angles whose cotangents satisfy
Cartan's identity for `c = 1` with equal positive multiplicities `m > 0`, then the angles
form an arithmetic progression with step `π / g`:
`θ i = θ 0 + i * (π / g)` for every `i : Fin g`. -/
theorem cartan_equal_multiplicity_angles {g : ℕ} (hg : 0 < g) {θ : Fin g → ℝ}
    (hstrict : StrictMono θ) (hrange : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    {m : ℕ} (hm : 0 < m)
    (hcartan : SatisfiesCartanIdentity 1 (fun i ↦ Real.cot (θ i)) (fun _ ↦ m)) :
    ∀ i : Fin g, θ i = θ ⟨0, hg⟩ + (i : ℝ) * (Real.pi / g) := by
  -- Step 1: Rewrite Cartan's identity via cotangent sums and roots z_k = e^{2iθ_k}.
  have hcot_sum : ∀ i : Fin g, ∑ j ∈ Finset.univ.erase i, Real.cot (θ j - θ i) = 0 :=
    (satisfiesCartanIdentity_one_cot_iff_sum_cot_sub hstrict hrange hm).mp hcartan
  let z : Fin g → ℂ := fun k ↦ Complex.exp (2 * Complex.I * (θ k : ℂ))
  have hz_inj : Function.Injective z := exp_two_I_mul_injective hstrict hrange
  have hz_sum : ∀ i : Fin g,
      2 * z i * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ = ((g - 1 : ℕ) : ℂ) := by
    intro i
    have h1 := complex_I_mul_sum_cot_sub hstrict hrange i
    rw [hcot_sum i, Complex.ofReal_zero, mul_zero] at h1
    exact sub_eq_zero.mp h1.symm
  -- Step 2: Solve the polynomial ODE for P(X) = ∏ (X - z_k) to deduce (z_i)^g = (z_0)^g.
  have hP := prod_X_sub_C_eq_X_pow_add_C_of_ode hg z hz_inj hz_sum
  have hpow : ∀ i : Fin g, (z i) ^ g = (z ⟨0, hg⟩) ^ g := by
    intro i
    have heval : ∀ k : Fin g, (∏ j : Fin g, (X - C (z j))).eval (z k) = 0 := fun k ↦ by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    have hki : (z i) ^ g + (∏ j : Fin g, (X - C (z j))).coeff 0 = 0 := by
      have := heval i
      rw [hP, eval_add, eval_pow, eval_X, eval_C] at this
      exact this
    have hk0 : (z ⟨0, hg⟩) ^ g + (∏ j : Fin g, (X - C (z j))).coeff 0 = 0 := by
      have := heval ⟨0, hg⟩
      rw [hP, eval_add, eval_pow, eval_X, eval_C] at this
      exact this
    exact add_right_cancel (hki.trans hk0.symm)
  -- Step 3: Extract integer steps n_i ∈ [0, g) with θ_i - θ_0 = n_i * (π / g).
  have hexists_nat : ∀ i : Fin g, ∃ n : ℕ, n < g ∧
      θ i - θ ⟨0, hg⟩ = (n : ℝ) * (Real.pi / g) := by
    intro i
    have hexp_eq : Complex.exp (2 * Complex.I * (g : ℂ) * ((θ i - θ ⟨0, hg⟩ : ℝ) : ℂ)) = 1 := by
      have harg : 2 * Complex.I * (g : ℂ) * ((θ i - θ ⟨0, hg⟩ : ℝ) : ℂ) =
          (g : ℂ) * (2 * Complex.I * (θ i : ℂ)) - (g : ℂ) * (2 * Complex.I * (θ ⟨0, hg⟩ : ℂ)) := by
        push_cast
        ring
      rw [harg, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul]
      change (z i) ^ g / (z ⟨0, hg⟩) ^ g = 1
      rw [hpow i, div_self (pow_ne_zero g (Complex.exp_ne_zero _))]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp_eq
    have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg
    have hre : (g : ℝ) * (θ i - θ ⟨0, hg⟩) = (n : ℝ) * Real.pi := by
      have hmul : ((2 * (g : ℝ) * (θ i - θ ⟨0, hg⟩) : ℝ) : ℂ) * Complex.I =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast
        calc
          2 * (g : ℂ) * ((θ i : ℂ) - (θ ⟨0, hg⟩ : ℂ)) * Complex.I =
              2 * Complex.I * (g : ℂ) * ((θ i - θ ⟨0, hg⟩ : ℝ) : ℂ) := by push_cast; ring
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
          _ = (n : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I := by ring
      have hreal : (2 * (g : ℝ) * (θ i - θ ⟨0, hg⟩) : ℝ) = (n : ℝ) * (2 * Real.pi) :=
        Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hmul)
      linarith
    have hge0 : 0 ≤ θ i - θ ⟨0, hg⟩ :=
      sub_nonneg.mpr (hstrict.monotone (show (⟨0, hg⟩ : Fin g) ≤ i from Nat.zero_le _))
    have hltπ : θ i - θ ⟨0, hg⟩ < Real.pi := by
      linarith [(hrange i).2, (hrange ⟨0, hg⟩).1]
    have hn_nonneg : 0 ≤ n := by
      have : (0 : ℝ) ≤ (n : ℝ) * Real.pi := by
        rw [← hre]
        exact mul_nonneg hg_pos.le hge0
      have : (0 : ℝ) ≤ (n : ℝ) := nonneg_of_mul_nonneg_left this Real.pi_pos
      exact_mod_cast this
    have hn_lt : n < g := by
      have h1 : (n : ℝ) * Real.pi < (g : ℝ) * Real.pi := by
        rw [← hre]
        exact mul_lt_mul_of_pos_left hltπ hg_pos
      have h2 : (n : ℝ) < (g : ℝ) := lt_of_mul_lt_mul_right h1 Real.pi_pos.le
      exact_mod_cast h2
    refine ⟨n.toNat, by omega, ?_⟩
    have hn_cast : (n.toNat : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn_nonneg
    rw [hn_cast, mul_div_assoc', ← hre, mul_div_cancel_left₀ _ hg_pos.ne']
  -- Step 4: Strict monotonicity forces n_i = i for every i : Fin g.
  choose f hf_lt hf_eq using hexists_nat
  have hf_strict : StrictMono f := by
    intro i j hij
    have hstep_pos : 0 < Real.pi / (g : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr hg)
    have hlt : (f i : ℝ) * (Real.pi / g) < (f j : ℝ) * (Real.pi / g) := by
      rw [← hf_eq i, ← hf_eq j]
      linarith [hstrict hij]
    have hlt' : (f i : ℝ) < (f j : ℝ) := lt_of_mul_lt_mul_right hlt hstep_pos.le
    exact_mod_cast hlt'
  have hf_id : ∀ i : Fin g, f i = i.val := by
    have hge : ∀ k (hk : k < g), k ≤ f ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ :=
          hf_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
    have hle : ∀ d (hd : d < g), f ⟨g - 1 - d, by omega⟩ ≤ g - 1 - d := by
      intro d
      induction d with
      | zero =>
        intro _
        have hlt := hf_lt ⟨g - 1 - 0, by omega⟩
        omega
      | succ d ih =>
        intro hd
        have hlt : f ⟨g - 1 - (d + 1), by omega⟩ < f ⟨g - 1 - d, by omega⟩ :=
          hf_strict (Fin.mk_lt_mk.mpr (by omega))
        have hprev := ih (by omega)
        omega
    intro i
    have h1 : i.val ≤ f i := hge i.val i.isLt
    have h2 : f i ≤ i.val := by
      have hi_eq : (⟨g - 1 - (g - 1 - i.val), by omega⟩ : Fin g) = i := by
        ext; dsimp; omega
      have hbound := hle (g - 1 - i.val) (by omega)
      rw [hi_eq] at hbound
      omega
    exact le_antisymm h2 h1
  intro i
  have hdiff := hf_eq i
  rw [hf_id i] at hdiff
  linarith

/-- **Converse and non-vacuity of Cartan's equal-multiplicity theorem**: for any `g > 0`,
any base angle `0 < θ₀ < π / g`, and any multiplicity `m : ℕ`, the evenly spaced angles
`θ i = θ₀ + i * (π / g)` satisfy Cartan's identity for `c = 1` with constant multiplicity `m`. -/
theorem satisfiesCartanIdentity_one_of_arithProg {g : ℕ} (hg : 0 < g) {θ₀ : ℝ}
    (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / g) (m : ℕ) :
    SatisfiesCartanIdentity 1
      (fun i : Fin g ↦ Real.cot (θ₀ + (i : ℝ) * (Real.pi / g))) (fun _ ↦ m) := by
  -- Step 1: Verify strict monotonicity and (0, π) bounds for the arithmetic progression θ.
  let θ : Fin g → ℝ := fun i ↦ θ₀ + (i : ℝ) * (Real.pi / g)
  have hstep_pos : 0 < Real.pi / (g : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr hg)
  have hstrict : StrictMono θ := by
    intro i j hij
    dsimp only [θ]
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    linarith [mul_lt_mul_of_pos_right hij' hstep_pos]
  have hrange : ∀ i : Fin g, 0 < θ i ∧ θ i < Real.pi := by
    intro i
    dsimp only [θ]
    refine ⟨?_, ?_⟩
    · have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.val
      linarith [mul_nonneg hi0 hstep_pos.le]
    · have hi_le : (i.val + 1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast i.isLt
      have hmul : ((i : ℝ) + 1) * (Real.pi / g) ≤ Real.pi := by
        calc
          ((i : ℝ) + 1) * (Real.pi / g) ≤ (g : ℝ) * (Real.pi / g) :=
            mul_le_mul_of_nonneg_right hi_le hstep_pos.le
          _ = Real.pi := mul_div_cancel₀ Real.pi (Nat.cast_pos.mpr hg).ne'
      linarith
  by_cases hm0 : m = 0
  · subst hm0
    intro i
    simp
  · -- Step 2: Factor ∏ (X - z_k) = X^g - w and verify the polynomial ODE at each root z_i.
    rw [satisfiesCartanIdentity_one_cot_iff_sum_cot_sub hstrict hrange (Nat.pos_of_ne_zero hm0)]
    intro i
    let z : Fin g → ℂ := fun k ↦ Complex.exp (2 * Complex.I * (θ k : ℂ))
    have hz_inj : Function.Injective z := exp_two_I_mul_injective hstrict hrange
    set w : ℂ := (z ⟨0, hg⟩) ^ g
    have hz_pow : ∀ k : Fin g, (z k) ^ g = w := by
      intro k
      dsimp only [z, w, θ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have harg :
          (g : ℂ) * (2 * Complex.I * ((θ₀ + (k : ℝ) * (Real.pi / g) : ℝ) : ℂ)) =
            (g : ℂ) * (2 * Complex.I * ((θ₀ + ((⟨0, hg⟩ : Fin g) : ℝ) * (Real.pi / g) : ℝ) : ℂ)) +
              (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hgne : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
        push_cast
        field_simp [hgne]
        ring
      have hexp_k : Complex.exp ((k.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
        rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      rw [harg, Complex.exp_add, hexp_k, mul_one]
    have hP_eq : (∏ k : Fin g, (X - C (z k))) = X ^ g - C w := by
      set P : ℂ[X] := ∏ k : Fin g, (X - C (z k))
      have hP_monic : P.Monic := monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (z k)
      have hP_deg : P.natDegree = g := by
        rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (z k)]
        simp
      refine sub_eq_zero.mp (eq_zero_of_natDegree_lt_of_eval_zero hz_inj ?_ ?_)
      · intro n hn
        rw [coeff_sub, coeff_sub, coeff_X_pow, coeff_C]
        rcases eq_or_lt_of_le hn with rfl | hgt
        · simp only [↓reduceIte, hg.ne', sub_zero]
          rw [← hP_deg, coeff_natDegree, hP_monic.leadingCoeff, sub_self]
        · have hne_g : n ≠ g := hgt.ne'
          have hne_0 : n ≠ 0 := by omega
          simp only [hne_g, hne_0, ↓reduceIte, sub_zero]
          rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      · intro k
        dsimp only [P]
        rw [eval_sub, eval_sub, eval_pow, eval_X, eval_C, hz_pow k, sub_self, sub_zero, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    have hode_poly :
        X * (X ^ g - C w).derivative.derivative -
          C ((g - 1 : ℕ) : ℂ) * (X ^ g - C w).derivative = 0 := by
      ext k
      rw [ode_coeff_formula (X ^ g - C w) g k, coeff_zero, coeff_sub, coeff_X_pow, coeff_C]
      by_cases hkg : k + 1 = g
      · have hkeq : k = g - 1 := by omega
        subst hkeq
        simp
      · simp [hkg]
    have hode_eval :
        (X * (∏ k : Fin g, (X - C (z k))).derivative.derivative -
          C ((g - 1 : ℕ) : ℂ) * (∏ k : Fin g, (X - C (z k))).derivative).eval (z i) = 0 := by
      rw [hP_eq, hode_poly, eval_zero]
    rw [eval_ode_prod_X_sub_C z hz_inj i] at hode_eval
    have hprod_ne : (∏ k ∈ Finset.univ.erase i, (z i - z k)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
      exact sub_ne_zero.mpr (fun heq ↦ (Finset.mem_erase.mp hk).1 (hz_inj heq.symm))
    have hdiff0 : 2 * z i * ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ - ((g - 1 : ℕ) : ℂ) = 0 :=
      (mul_eq_zero.mp hode_eval).resolve_right hprod_ne
    have hcomplex :
        Complex.I * ((∑ j ∈ Finset.univ.erase i, Real.cot (θ j - θ i) : ℝ) : ℂ) = 0 := by
      rw [complex_I_mul_sum_cot_sub hstrict hrange i, hdiff0]
    exact Complex.ofReal_injective ((mul_eq_zero.mp hcomplex).resolve_left Complex.I_ne_zero)

/-- The `2 * g` focal angles along a normal great circle in `S^{n+1}` determined by the `g`
principal-curvature angles `θ : Fin g → (0, π)`: for `k < g` the focal angle is `θ k`, and
for `g ≤ k < 2 * g` it is the antipodal focal angle `θ (k - g) + π`. -/
noncomputable def focalAngles {g : ℕ} (θ : Fin g → ℝ) (k : Fin (2 * g)) : ℝ :=
  if h : k.val < g then θ ⟨k.val, h⟩ else θ ⟨k.val - g, by omega⟩ + Real.pi

/-- Evaluation of `focalAngles` on the first `g` indices `k < g`. -/
@[simp]
theorem focalAngles_of_lt {g : ℕ} (θ : Fin g → ℝ) {k : Fin (2 * g)} (hk : k.val < g) :
    focalAngles θ k = θ ⟨k.val, hk⟩ := by
  simp [focalAngles, hk]

/-- Evaluation of `focalAngles` on the antipodal indices `g ≤ k < 2 * g`. -/
@[simp]
theorem focalAngles_of_ge {g : ℕ} (θ : Fin g → ℝ) {k : Fin (2 * g)} (hk : g ≤ k.val) :
    focalAngles θ k = θ ⟨k.val - g, by omega⟩ + Real.pi := by
  simp [focalAngles, not_lt.mpr hk]

/-- Under Cartan's equal-multiplicity hypotheses on the unit sphere, all `2 * g` focal angles
along a normal geodesic circle are evenly distributed at intervals of `π / g`:
`focalAngles θ k = θ 0 + k * (π / g)` for every `k : Fin (2 * g)`. -/
theorem focalAngles_eq_arithProg {g : ℕ} (hg : 0 < g) {θ : Fin g → ℝ}
    (hstrict : StrictMono θ) (hrange : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    {m : ℕ} (hm : 0 < m)
    (hcartan : SatisfiesCartanIdentity 1 (fun i ↦ Real.cot (θ i)) (fun _ ↦ m))
    (k : Fin (2 * g)) :
    focalAngles θ k = θ ⟨0, hg⟩ + (k : ℝ) * (Real.pi / g) := by
  have hθ := cartan_equal_multiplicity_angles hg hstrict hrange hm hcartan
  by_cases hk : k.val < g
  · rw [focalAngles_of_lt θ hk]
    exact hθ ⟨k.val, hk⟩
  · have hge : g ≤ k.val := not_lt.mp hk
    rw [focalAngles_of_ge θ hge, hθ ⟨k.val - g, by omega⟩]
    have hsub : ((k.val - g : ℕ) : ℝ) = (k : ℝ) - (g : ℝ) := Nat.cast_sub hge
    have hgne : (g : ℝ) ≠ 0 := (Nat.cast_pos.mpr hg).ne'
    change θ ⟨0, hg⟩ + ((k.val - g : ℕ) : ℝ) * (Real.pi / g) + Real.pi = _
    rw [hsub]
    field_simp [hgne]
    ring

/-- Consecutive focal angles along a normal great circle under Cartan's equal-multiplicity
hypotheses are separated by exactly `π / g`. -/
theorem focalAngles_succ_sub {g : ℕ} (hg : 0 < g) {θ : Fin g → ℝ}
    (hstrict : StrictMono θ) (hrange : ∀ i, 0 < θ i ∧ θ i < Real.pi)
    {m : ℕ} (hm : 0 < m)
    (hcartan : SatisfiesCartanIdentity 1 (fun i ↦ Real.cot (θ i)) (fun _ ↦ m))
    {k : ℕ} (hk : k + 1 < 2 * g) :
    focalAngles θ ⟨k + 1, hk⟩ - focalAngles θ ⟨k, by omega⟩ = Real.pi / g := by
  rw [focalAngles_eq_arithProg hg hstrict hrange hm hcartan ⟨k + 1, hk⟩,
    focalAngles_eq_arithProg hg hstrict hrange hm hcartan ⟨k, by omega⟩]
  push_cast
  ring

end PaperLib.Isoparametric
