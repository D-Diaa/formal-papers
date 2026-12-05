module

public import PaperLib.KnotTheory.FloerHomology.PretzelLSpace.LSpacePoly

import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Satellite Cabling Genus, Hedden's Regime, and Torus / Cable Polynomials

This module formalizes satellite cabling genus, Hedden's positive L-space cabling regime, and the
symmetrized torus and satellite cabling Alexander Laurent polynomial calculus built on
`PaperLib.LaurentPolynomial.expSpan` and `PaperLib.KnotTheory.lspaceAlexanderPoly`:

- `PaperLib.KnotTheory.cableGenus` and `PaperLib.KnotTheory.IsHeddenLSpaceCable`, proving the
  cabling genus lower bound `2 * g + 1 ≤ cableGenus g p q`.
- `PaperLib.KnotTheory.torusAlexanderPoly`, proving the `(p, q)`-torus telescoping identity,
  nonvanishing, and Laurent degree span `(p - 1) * (q - 1) = 2 * cableGenus 0 p q`.
- `PaperLib.KnotTheory.cabledAlexanderPoly`, `PaperLib.KnotTheory.torusAlexanderPoly_two_three`,
  and `PaperLib.KnotTheory.cabledAlexanderPoly_two_three_trefoil`, establishing Hedden's
  `(2, 3)`-trefoil cable identity yielding `PaperLib.KnotTheory.lspaceAlexanderPoly [3, 2, 0]`.

## Main definitions

- `PaperLib.KnotTheory.cableGenus`: satellite cabling genus `p * g + (p - 1) * (q - 1) / 2`.
- `PaperLib.KnotTheory.IsHeddenLSpaceCable`: Hedden's positive L-space cabling regime on
  `(g, p, q)`.
- `PaperLib.KnotTheory.torusAlexanderPoly`: symmetrized `(p, q)`-torus Alexander Laurent
  polynomial in `ℤ[T;T⁻¹]`.
- `PaperLib.KnotTheory.cabledAlexanderPoly`: satellite `(p, q)`-cabling operator on `ℤ[T;T⁻¹]`.

## Main results

- `PaperLib.KnotTheory.two_mul_cableGenus_of_coprime`,
  `PaperLib.KnotTheory.IsHeddenLSpaceCable.two_mul_add_one_le_cableGenus`: doubled cabling genus
  for coprime `p, q ≥ 1` and Hedden's genus bound `2 * g + 1 ≤ cableGenus g p q`.
- `PaperLib.KnotTheory.torusAlexanderPoly_mul_T_sub_one`,
  `PaperLib.KnotTheory.torusAlexanderPoly_ne_zero`,
  `PaperLib.KnotTheory.expSpan_torusAlexanderPoly`,
  `PaperLib.KnotTheory.expSpan_torusAlexanderPoly_eq_two_mul_cableGenus`: `(p, q)`-torus
  telescoping identity, nonvanishing, and `PaperLib.LaurentPolynomial.expSpan` equal to
  `(p - 1) * (q - 1) = 2 * cableGenus 0 p q`.
- `PaperLib.KnotTheory.torusAlexanderPoly_two_three`,
  `PaperLib.KnotTheory.cabledAlexanderPoly_two_three_trefoil`: agreement of `torusAlexanderPoly 2 3`
  with `PaperLib.KnotTheory.lspaceAlexanderPoly [1, 0]` and the `(2, 3)`-cable of `[1, 0]`.

## References

* M. Hedden, *On Knot Floer Homology and Cabling: 2*, Int. Math. Res. Not., 2009,
  doi:10.1093/imrn/rnp015.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics 175,
  Springer-Verlag, New York, 1997, doi:10.1007/978-1-4612-0691-0, ISBN 0-387-98254-X.
* D. Rolfsen, *Knots and Links*, Publish or Perish, 1976, ISBN 0-914098-16-0.

## Tags

knot theory, knot Floer homology, satellite knot, cabling, torus knot, Alexander polynomial,
L-space knot
-/

public section

namespace PaperLib.KnotTheory

open _root_.LaurentPolynomial PaperLib.LaurentPolynomial

/-- Satellite cabling genus `γ(g, p, q) = p * g + (p - 1) * (q - 1) / 2` for `g, p, q : ℕ`. -/
@[expose] def cableGenus (g p q : ℕ) : ℕ := p * g + (p - 1) * (q - 1) / 2

/-- Unfolded definition of `PaperLib.KnotTheory.cableGenus`. -/
theorem cableGenus_def (g p q : ℕ) : cableGenus g p q = p * g + (p - 1) * (q - 1) / 2 := rfl

/-- Cabling genus of a genus-`0` companion equals the `(p, q)`-torus genus. -/
@[simp, grind =] theorem cableGenus_zero_left (p q : ℕ) :
    cableGenus 0 p q = (p - 1) * (q - 1) / 2 := by simp [cableGenus]

/-- Winding-`1` cabling preserves companion genus `g`. -/
@[simp, grind =] theorem cableGenus_one_mid (g q : ℕ) : cableGenus g 1 q = g := by simp [cableGenus]

/-- Slope-`1` cabling multiplies companion genus `g` by `p`. -/
@[simp, grind =] theorem cableGenus_one_right (g p : ℕ) : cableGenus g p 1 = p * g := by
  simp [cableGenus]

/-- Hedden's positive L-space cabling regime on `(g, p, q)`: `1 < p`, `1 < q`, `Nat.Coprime p q`,
and `p * (2 * g - 1) ≤ q`. -/
@[expose] def IsHeddenLSpaceCable (g p q : ℕ) : Prop :=
  1 < p ∧ 1 < q ∧ Nat.Coprime p q ∧ p * (2 * g - 1) ≤ q

/-- Unfolded definition of `PaperLib.KnotTheory.IsHeddenLSpaceCable`. -/
theorem isHeddenLSpaceCable_def (g p q : ℕ) :
    IsHeddenLSpaceCable g p q = (1 < p ∧ 1 < q ∧ Nat.Coprime p q ∧ p * (2 * g - 1) ≤ q) := rfl

/-- Equivalence unfolding `PaperLib.KnotTheory.IsHeddenLSpaceCable`. -/
@[grind =] theorem isHeddenLSpaceCable_iff (g p q : ℕ) :
    IsHeddenLSpaceCable g p q ↔ 1 < p ∧ 1 < q ∧ Nat.Coprime p q ∧ p * (2 * g - 1) ≤ q := Iff.rfl

/-- Decidability of `PaperLib.KnotTheory.IsHeddenLSpaceCable`. -/
instance instDecidableIsHeddenLSpaceCable (g p q : ℕ) :
    Decidable (IsHeddenLSpaceCable g p q) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Positive Hedden cabling witness: `(1, 2, 3)` lies in Hedden's regime. -/
theorem isHeddenLSpaceCable_one_two_three : IsHeddenLSpaceCable 1 2 3 := by decide

/-- Negative non-coprime witness: `(1, 2, 4)` fails `IsHeddenLSpaceCable`. -/
theorem not_isHeddenLSpaceCable_one_two_four : ¬ IsHeddenLSpaceCable 1 2 4 := by decide

/-- Negative slope-`1` witness: `(0, 2, 1)` fails `IsHeddenLSpaceCable`. -/
theorem not_isHeddenLSpaceCable_zero_two_one : ¬ IsHeddenLSpaceCable 0 2 1 := by decide

private lemma even_pred_mul_pred_of_coprime {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) : Even ((p - 1) * (q - 1)) := by
  by_cases hp_ev : Even (p - 1); · exact hp_ev.mul_right (q - 1)
  by_cases hq_ev : Even (q - 1); · exact hq_ev.mul_left (p - 1)
  obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hp_ev
  obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp hq_ev
  have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd ⟨a + 1, by omega⟩ ⟨b + 1, by omega⟩; omega

/-- For coprime `p, q ≥ 1`, `2 * cableGenus g p q = 2 * p * g + (p - 1) * (q - 1)`. -/
theorem two_mul_cableGenus_of_coprime (g : ℕ) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) : 2 * cableGenus g p q = 2 * p * g + (p - 1) * (q - 1) := by
  obtain ⟨k, hk⟩ := even_pred_mul_pred_of_coprime hp hq hcop
  rw [cableGenus, show (p - 1) * (q - 1) / 2 = k by omega, hk]; ring

/-- Every triple `(g, p, q)` in Hedden's positive L-space cabling regime satisfies
`2 * g + 1 ≤ cableGenus g p q`. -/
theorem IsHeddenLSpaceCable.two_mul_add_one_le_cableGenus {g p q : ℕ}
    (h : IsHeddenLSpaceCable g p q) : 2 * g + 1 ≤ cableGenus g p q := by
  obtain ⟨hp, hq, hcop, _⟩ := h
  have h2 := two_mul_cableGenus_of_coprime g (by omega) (by omega) hcop
  have hne : ¬ (p = 2 ∧ q = 2) := fun ⟨hp2, hq2⟩ ↦ absurd (hp2 ▸ hq2 ▸ hcop) (by decide)
  have hprod : 2 ≤ (p - 1) * (q - 1) := by
    rcases eq_or_lt_of_le (show 2 ≤ p by omega) with rfl | hp3
    · simpa using (show 2 ≤ q - 1 by omega)
    · exact le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hpg : 4 * g ≤ 2 * p * g := Nat.mul_le_mul_right g (by omega)
  omega

/-- Symmetrized `(p, q)`-torus Alexander Laurent polynomial `Δ_{T(p, q)}(T)` in `ℤ[T;T⁻¹]`. -/
noncomputable def torusAlexanderPoly (p q : ℕ) : ℤ[T;T⁻¹] :=
  T (-(cableGenus 0 p q : ℤ)) * (1 + (T 1 - 1) * ∑ j ∈ Finset.range q,
    ∑ k ∈ Finset.range (p * j / q), T (((p * j % q + q * k : ℕ) : ℤ)))

/-- Unfolded definition of `PaperLib.KnotTheory.torusAlexanderPoly`. -/
theorem torusAlexanderPoly_def (p q : ℕ) :
    torusAlexanderPoly p q = T (-(cableGenus 0 p q : ℤ)) * (1 + (T 1 - 1) * ∑ j ∈ Finset.range q,
      ∑ k ∈ Finset.range (p * j / q), T (((p * j % q + q * k : ℕ) : ℤ))) := by
  rw [torusAlexanderPoly]

private lemma sum_T_geom_shift (a s n : ℕ) :
    (T (s : ℤ) - 1 : ℤ[T;T⁻¹]) * ∑ k ∈ Finset.range n, T (((a + s * k : ℕ) : ℤ)) =
      T (((a + s * n : ℕ) : ℤ)) - T ((a : ℕ) : ℤ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← T_add,
      show (s : ℤ) + ((a + s * m : ℕ) : ℤ) = ((a + s * (m + 1) : ℕ) : ℤ) by push_cast; ring]; abel

private lemma dvd_sub_of_mod_eq {a b q : ℕ} (hle : a ≤ b) (heq : a % q = b % q) :
    q ∣ b - a := by
  refine ⟨b / q - a / q, ?_⟩; rw [Nat.mul_sub_left_distrib]
  have h1 := Nat.div_add_mod a q; have h2 := Nat.div_add_mod b q; rw [heq] at h1; omega

private lemma mul_mod_injOn {p q : ℕ} (hcop : Nat.Coprime p q) :
    Set.InjOn (fun j ↦ p * j % q) (Finset.range q) := by
  intro j₁ hj₁ j₂ hj₂ heq; dsimp at heq
  have hlt1 := Finset.mem_range.mp hj₁; have hlt2 := Finset.mem_range.mp hj₂
  rcases le_total j₁ j₂ with hle | hle
  · have hdvd := hcop.symm.dvd_of_dvd_mul_left
      (Nat.mul_sub_left_distrib p j₂ j₁ ▸ dvd_sub_of_mod_eq (Nat.mul_le_mul_left p hle) heq)
    rcases eq_or_lt_of_le hle with rfl | hlt; · rfl
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  · have hdvd := hcop.symm.dvd_of_dvd_mul_left
      (Nat.mul_sub_left_distrib p j₁ j₂ ▸ dvd_sub_of_mod_eq (Nat.mul_le_mul_left p hle) heq.symm)
    rcases eq_or_lt_of_le hle with rfl | hlt; · rfl
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

private lemma sum_mod_perm {p q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    (∑ j ∈ Finset.range q, (T ((p * j % q : ℕ) : ℤ) : ℤ[T;T⁻¹])) =
      ∑ r ∈ Finset.range q, T ((r : ℕ) : ℤ) := by
  have himg : (Finset.range q).image (fun j ↦ p * j % q) = Finset.range q := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (by rw [Finset.card_image_of_injOn (mul_mod_injOn hcop)])
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  calc
    (∑ j ∈ Finset.range q, (T ((p * j % q : ℕ) : ℤ) : ℤ[T;T⁻¹]))
      = ∑ r ∈ (Finset.range q).image (fun j ↦ p * j % q), T ((r : ℕ) : ℤ) :=
        (Finset.sum_image (f := fun r : ℕ ↦ (T ((r : ℕ) : ℤ) : ℤ[T;T⁻¹])) (mul_mod_injOn hcop)).symm
    _ = ∑ r ∈ Finset.range q, T ((r : ℕ) : ℤ) := by rw [himg]

/-- Telescoping polynomial identity for the symmetrized `(p, q)`-torus Alexander polynomial when
`q ≥ 1` and `gcd(p, q) = 1`. -/
theorem torusAlexanderPoly_mul_T_sub_one {p q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    torusAlexanderPoly p q * (T (p : ℤ) - 1) * (T (q : ℤ) - 1) =
      (T ((p * q : ℕ) : ℤ) - 1) * (T 1 - 1) * T (-(cableGenus 0 p q : ℤ)) := by
  let Q : ℤ[T;T⁻¹] := ∑ j ∈ Finset.range q,
    ∑ k ∈ Finset.range (p * j / q), T (((p * j % q + q * k : ℕ) : ℤ))
  have hQ_mul : (T (q : ℤ) - 1) * Q =
      (∑ j ∈ Finset.range q, (T (((p * j : ℕ) : ℤ)) : ℤ[T;T⁻¹])) -
        ∑ r ∈ Finset.range q, T ((r : ℕ) : ℤ) := by
    change (T (q : ℤ) - 1 : ℤ[T;T⁻¹]) * (∑ j ∈ Finset.range q,
      ∑ k ∈ Finset.range (p * j / q), T (((p * j % q + q * k : ℕ) : ℤ))) = _
    rw [Finset.mul_sum]
    have hstep : ∀ j ∈ Finset.range q, (T (q : ℤ) - 1 : ℤ[T;T⁻¹]) *
        ∑ k ∈ Finset.range (p * j / q), T (((p * j % q + q * k : ℕ) : ℤ)) =
          T (((p * j : ℕ) : ℤ)) - T ((p * j % q : ℕ) : ℤ) := fun j _ ↦ by
      rw [sum_T_geom_shift, add_comm (p * j % q), Nat.div_add_mod]
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, sum_mod_perm hq hcop]
  have hU_q : (1 + (T 1 - 1) * Q) * (T (q : ℤ) - 1) =
      (T 1 - 1) * ∑ j ∈ Finset.range q, T (((p * j : ℕ) : ℤ)) := by
    calc
      (1 + (T 1 - 1) * Q) * (T (q : ℤ) - 1)
        = (T (q : ℤ) - 1) + (T 1 - 1) * ((T (q : ℤ) - 1) * Q) := by ring
      _ = (T (q : ℤ) - 1) + (T 1 - 1) * (∑ j ∈ Finset.range q, T (((p * j : ℕ) : ℤ))) -
            (T 1 - 1) * ∑ r ∈ Finset.range q, T ((r : ℕ) : ℤ) := by rw [hQ_mul, mul_sub]; abel
      _ = (T 1 - 1) * ∑ j ∈ Finset.range q, T (((p * j : ℕ) : ℤ)) := by
            rw [show (T 1 - 1 : ℤ[T;T⁻¹]) * ∑ r ∈ Finset.range q, T ((r : ℕ) : ℤ) =
              T (q : ℤ) - 1 by simpa using sum_T_geom_shift 0 1 q]; abel
  calc
    torusAlexanderPoly p q * (T (p : ℤ) - 1) * (T (q : ℤ) - 1)
      = ((T (p : ℤ) - 1) * ((1 + (T 1 - 1) * Q) * (T (q : ℤ) - 1))) *
          T (-(cableGenus 0 p q : ℤ)) := by rw [torusAlexanderPoly]; ring
    _ = ((T 1 - 1) * ((T (p : ℤ) - 1) * ∑ j ∈ Finset.range q, T (((p * j : ℕ) : ℤ)))) *
          T (-(cableGenus 0 p q : ℤ)) := by rw [hU_q]; ring
    _ = (T ((p * q : ℕ) : ℤ) - 1) * (T 1 - 1) * T (-(cableGenus 0 p q : ℤ)) := by
          rw [show (T (p : ℤ) - 1 : ℤ[T;T⁻¹]) * ∑ j ∈ Finset.range q, T (((p * j : ℕ) : ℤ)) =
            T (((p * q : ℕ) : ℤ)) - 1 by simpa using sum_T_geom_shift 0 p q]; ring

private lemma T_nat_sub_one_stats {n : ℕ} (hn : 1 ≤ n) :
    (T (n : ℤ) - 1 : ℤ[T;T⁻¹]) ≠ 0 ∧ expSpan (T (n : ℤ) - 1 : ℤ[T;T⁻¹]) = n := by
  have hn0 : n ≠ 0 := by omega
  have hpoly_ne : (T (n : ℤ) - 1 : ℤ[T;T⁻¹]) ≠ 0 :=
    T_zero (R := ℤ) ▸ T_sub_T_ne_zero (by omega : (n : ℤ) ≠ 0)
  have hmax : maxExp (T (n : ℤ) - 1 : ℤ[T;T⁻¹]) = (n : ℤ) :=
    (maxExp_eq_iff hpoly_ne _).mpr ⟨by simp [AddMonoidAlgebra.coeff_sub, T_apply, coeff_one, hn0],
      fun m hm ↦ by simp [AddMonoidAlgebra.coeff_sub, T_apply, coeff_one,
        show (n : ℤ) ≠ m by omega, show m ≠ 0 by omega]⟩
  have hmin : minExp (T (n : ℤ) - 1 : ℤ[T;T⁻¹]) = 0 :=
    (minExp_eq_iff hpoly_ne _).mpr ⟨by simp [AddMonoidAlgebra.coeff_sub, T_apply, hn0],
      fun m hm ↦ by simp [AddMonoidAlgebra.coeff_sub, T_apply, coeff_one,
        show (n : ℤ) ≠ m by omega, show m ≠ 0 by omega]⟩
  exact ⟨hpoly_ne, by rw [expSpan_def, hmax, hmin]; omega⟩

/-- For coprime `p, q ≥ 1`, `torusAlexanderPoly p q` is nonzero in `ℤ[T;T⁻¹]`. -/
theorem torusAlexanderPoly_ne_zero {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) : torusAlexanderPoly p q ≠ 0 := fun h0 ↦ by
  have hid := torusAlexanderPoly_mul_T_sub_one (p := p) hq hcop; rw [h0, zero_mul, zero_mul] at hid
  have h1_ne : (T 1 - 1 : ℤ[T;T⁻¹]) ≠ 0 := (T_nat_sub_one_stats (le_rfl : 1 ≤ 1)).1
  exact mul_ne_zero (mul_ne_zero (T_nat_sub_one_stats (Nat.mul_le_mul hp hq)).1 h1_ne)
    (isUnit_T _).ne_zero hid.symm

/-- For coprime `p, q ≥ 1`, the Laurent span of `torusAlexanderPoly p q` is `(p - 1) * (q - 1)`. -/
theorem expSpan_torusAlexanderPoly {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) : expSpan (torusAlexanderPoly p q) = (p - 1) * (q - 1) := by
  have hid := congrArg expSpan (torusAlexanderPoly_mul_T_sub_one (p := p) hq hcop)
  obtain ⟨hp_ne, hp_span⟩ := T_nat_sub_one_stats hp
  obtain ⟨hq_ne, hq_span⟩ := T_nat_sub_one_stats hq
  obtain ⟨hpq_ne, hpq_span⟩ := T_nat_sub_one_stats (Nat.mul_le_mul hp hq)
  have h1_stats := T_nat_sub_one_stats (le_rfl : 1 ≤ 1)
  have h1_ne : (T 1 - 1 : ℤ[T;T⁻¹]) ≠ 0 := h1_stats.1
  have h1_span : expSpan (T 1 - 1 : ℤ[T;T⁻¹]) = 1 := h1_stats.2
  have ht_ne := torusAlexanderPoly_ne_zero hp hq hcop
  rw [expSpan_mul (mul_ne_zero ht_ne hp_ne) hq_ne, expSpan_mul ht_ne hp_ne, expSpan_mul_T,
    expSpan_mul hpq_ne h1_ne, hp_span, hq_span, hpq_span, h1_span] at hid
  have hpq_id : (p - 1) * (q - 1) + p + q = p * q + 1 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp; obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hq
    simp only [Nat.add_sub_cancel_left]; ring
  omega

/-- For coprime `p, q ≥ 1`, `expSpan (torusAlexanderPoly p q) = 2 * cableGenus 0 p q`. -/
theorem expSpan_torusAlexanderPoly_eq_two_mul_cableGenus {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) : expSpan (torusAlexanderPoly p q) = 2 * cableGenus 0 p q := by
  rw [expSpan_torusAlexanderPoly hp hq hcop, two_mul_cableGenus_of_coprime 0 hp hq hcop]; simp

/-- Satellite `(p, q)`-cabling operator `C_{p, q}(f)(T) = f(T^p) Δ_{T(p, q)}(T)` on `ℤ[T;T⁻¹]`. -/
noncomputable def cabledAlexanderPoly (p q : ℕ) (f : ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (p : ℤ)) f * torusAlexanderPoly p q

/-- Unfolded definition of `PaperLib.KnotTheory.cabledAlexanderPoly`. -/
theorem cabledAlexanderPoly_def (p q : ℕ) (f : ℤ[T;T⁻¹]) :
    cabledAlexanderPoly p q f =
      AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (p : ℤ)) f *
        torusAlexanderPoly p q := by
  rw [cabledAlexanderPoly]

private lemma lspaceAlexanderPoly_one_zero :
    lspaceAlexanderPoly [1, 0] = (T 1 + T (-1) - 1 : ℤ[T;T⁻¹]) := by
  rw [lspaceAlexanderPoly_cons_of_ne_nil 1 (List.cons_ne_nil 0 []), lspaceAlexanderPoly_singleton]
  simp

/-- The `(2, 3)`-torus Alexander polynomial agrees with
`PaperLib.KnotTheory.lspaceAlexanderPoly [1, 0]`. -/
theorem torusAlexanderPoly_two_three :
    torusAlexanderPoly 2 3 = lspaceAlexanderPoly [1, 0] := by
  have hc : (cableGenus 0 2 3 : ℤ) = 1 := rfl
  have hsum : (∑ j ∈ Finset.range 3,
      ∑ k ∈ Finset.range (2 * j / 3), (T (((2 * j % 3 + 3 * k : ℕ) : ℤ)) : ℤ[T;T⁻¹])) = T 1 := by
    simp [Finset.sum_range_succ]
  rw [torusAlexanderPoly, hc, hsum, lspaceAlexanderPoly_one_zero]
  have hT1 : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; norm_num
  calc
    (T (-1) : ℤ[T;T⁻¹]) * (1 + (T 1 - 1) * T 1)
      = (T (-1) : ℤ[T;T⁻¹]) + (T (-1) * T 1) * T 1 - T (-1) * T 1 := by ring
    _ = (T 1 + T (-1) - 1 : ℤ[T;T⁻¹]) := by rw [hT1]; ring

/-- Satellite cabling identity for the `(2, 3)`-cable of `[1, 0]`:
`cabledAlexanderPoly 2 3 (lspaceAlexanderPoly [1, 0]) = lspaceAlexanderPoly [3, 2, 0]`. -/
theorem cabledAlexanderPoly_two_three_trefoil :
    cabledAlexanderPoly 2 3 (lspaceAlexanderPoly [1, 0]) = lspaceAlexanderPoly [3, 2, 0] := by
  have h320 : lspaceAlexanderPoly [3, 2, 0] = (T 3 + T (-3) - T 2 - T (-2) + 1 : ℤ[T;T⁻¹]) := by
    rw [lspaceAlexanderPoly_cons_of_ne_nil 3 (List.cons_ne_nil 2 [0]),
      lspaceAlexanderPoly_cons_of_ne_nil 2 (List.cons_ne_nil 0 []), lspaceAlexanderPoly_singleton]
    push_cast; ring
  rw [cabledAlexanderPoly, torusAlexanderPoly_two_three, lspaceAlexanderPoly_one_zero, h320]
  simp only [map_sub, map_add, map_one, mapDomainAlgHom_mulRight_T]; norm_num
  have m21 : (T 2 : ℤ[T;T⁻¹]) * T 1 = T 3 := by rw [← T_add]; norm_num
  have m2n1 : (T 2 : ℤ[T;T⁻¹]) * T (-1) = T 1 := by rw [← T_add]; norm_num
  have mn21 : (T (-2) : ℤ[T;T⁻¹]) * T 1 = T (-1) := by rw [← T_add]; norm_num
  have mn2n1 : (T (-2) : ℤ[T;T⁻¹]) * T (-1) = T (-3) := by rw [← T_add]; norm_num
  calc
    (T 2 + T (-2) - 1 : ℤ[T;T⁻¹]) * (T 1 + T (-1) - 1)
      = (T 2 : ℤ[T;T⁻¹]) * T 1 + T 2 * T (-1) - T 2 + T (-2) * T 1 + T (-2) * T (-1) - T (-2) -
          T 1 - T (-1) + 1 := by ring
    _ = (T 3 + T (-3) - T 2 - T (-2) + 1 : ℤ[T;T⁻¹]) := by rw [m21, m2n1, mn21, mn2n1]; ring

end PaperLib.KnotTheory
