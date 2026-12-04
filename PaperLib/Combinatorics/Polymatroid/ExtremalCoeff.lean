module

public import PaperLib.Combinatorics.Polymatroid.DeletionContraction
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Extremal Coefficients of Polymatroid Tutte, Interior, and Exterior Polynomials

This module establishes closed-form formulas for the top-degree, sub-top-degree, and codimension-`2`
coefficients of the bivariate polymatroid Tutte polynomial `BasePolymatroid.tuttePoly`, together
with the degree-`2` specializations of the interior polynomial `BasePolymatroid.interiorPoly` and
exterior polynomial `BasePolymatroid.exteriorPoly` on signed integer base polymatroids
`BasePolymatroid α`:

* **Total-degree vanishing and universal top-degree coefficients**: every monomial `x^r y^s` in
  `P.tuttePoly` has `r + s ≤ P.E.card` (`BasePolymatroid.coeff_tuttePoly_eq_zero_of_lt_add`,
  `BasePolymatroid.coeff_tuttePoly_eq_zero_of_card_lt`), and its homogeneous top-degree part equals
  `(x + y) ^ P.E.card`, giving `[x^k y^{n - k}] 𝒯_P(x, y) = n.choose k` independently of `P`
  (`BasePolymatroid.coeff_tuttePoly_of_add_eq_card`, `BasePolymatroid.coeff_tuttePoly_top`).
* **Sub-top-degree coefficients (`r + s = |E| - 1`)**: closed-form expansion of
  `[x^{n - k} y^{k - 1}] 𝒯_P(x, y)` in terms of subset-rank sums over `P.E.powersetCard (k - 1)`
  and `P.E.powersetCard k` (`BasePolymatroid.coeff_tuttePoly_subTop`,
  `BasePolymatroid.coeff_tuttePoly_of_add_eq_card_sub_one`) and pure specializations at `y^0` and
  `x^0` (`BasePolymatroid.coeff_tuttePoly_card_sub_one_zero`,
  `BasePolymatroid.coeff_tuttePoly_zero_card_sub_one`).
* **Codimension-`2` pure coefficients and quadratic interior/exterior coefficients**: generalized
  binomial (`Ring.choose · 2`) formulas over `P.E` and `P.E.powersetCard 2` for
  `[x^{n - 2} y^0] 𝒯_P(x, y)` (`BasePolymatroid.coeff_tuttePoly_card_sub_two_zero`),
  `[x^0 y^{n - 2}] 𝒯_P(x, y)` (`BasePolymatroid.coeff_tuttePoly_zero_card_sub_two`),
  `[x^{n - 2}] 𝒯_P(x, 1) = [x^2] I_P(x)`
  (`BasePolymatroid.coeff_aeval_X_one_tuttePoly_card_sub_two`,
  `BasePolymatroid.coeff_two_interiorPoly`), and `[y^{n - 2}] 𝒯_P(1, y) = [y^2] X_P(y)`
  (`BasePolymatroid.coeff_aeval_one_X_tuttePoly_card_sub_two`,
  `BasePolymatroid.coeff_two_exteriorPoly`), together with sign and asymmetry witnesses
  (`BasePolymatroid.exists_neg_coeff_tuttePoly_card_sub_two_zero`,
  `BasePolymatroid.uniformTop_fin_three_coeff_two`).

## Main declarations
* **Total-degree vanishing and top-degree coefficients**:
  `BasePolymatroid.coeff_tuttePoly_eq_zero_of_lt_add`,
  `BasePolymatroid.coeff_tuttePoly_eq_zero_of_card_lt`,
  `BasePolymatroid.coeff_tuttePoly_of_add_eq_card`, `BasePolymatroid.coeff_tuttePoly_top`.
* **Sub-top-degree coefficients**:
  `BasePolymatroid.coeff_tuttePoly_subTop`,
  `BasePolymatroid.coeff_tuttePoly_of_add_eq_card_sub_one`,
  `BasePolymatroid.coeff_tuttePoly_card_sub_one_zero`,
  `BasePolymatroid.coeff_tuttePoly_zero_card_sub_one`.
* **Codimension-`2` coefficients and interior/exterior specializations**:
  `BasePolymatroid.coeff_tuttePoly_card_sub_two_zero`,
  `BasePolymatroid.coeff_tuttePoly_zero_card_sub_two`,
  `BasePolymatroid.coeff_aeval_X_one_tuttePoly_card_sub_two`,
  `BasePolymatroid.coeff_aeval_one_X_tuttePoly_card_sub_two`,
  `BasePolymatroid.coeff_two_interiorPoly`, `BasePolymatroid.coeff_two_exteriorPoly`,
  `BasePolymatroid.exists_neg_coeff_tuttePoly_card_sub_two_zero`,
  `BasePolymatroid.uniformTop_fin_three_coeff_two`.
-/

@[expose] public section

open scoped BigOperators

namespace BasePolymatroid

section ExtremalCoefficients

variable {α : Type*}

/-! ### 1. Bivariate Monomial, Powerset, and Generalized Binomial Helpers -/

private noncomputable abbrev bivExp (r s : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![r, s]

private lemma bivExp_apply_zero (r s : ℕ) : bivExp r s 0 = r :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply ![r, s]) 0

private lemma bivExp_apply_one (r s : ℕ) : bivExp r s 1 = s :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply ![r, s]) 1

private lemma bivExp_eq_of_apply (d : Fin 2 →₀ ℕ) : bivExp (d 0) (d 1) = d := by
  ext i; fin_cases i
  · exact bivExp_apply_zero (d 0) (d 1)
  · exact bivExp_apply_one (d 0) (d 1)

private lemma bivExp_zero_zero : bivExp 0 0 = 0 := by ext i; fin_cases i <;> simp [bivExp]

private lemma finsSum_fin_two (d : Fin 2 →₀ ℕ) : d.sum (fun _ k ↦ k) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]

private lemma coeff_X_zero_mul (f : MvPolynomial (Fin 2) ℤ) (r s : ℕ) :
    (MvPolynomial.X 0 * f).coeff (bivExp r s) =
      if r = 0 then 0 else f.coeff (bivExp (r - 1) s) := by
  rw [MvPolynomial.coeff_X_mul']
  by_cases hr : r = 0
  · subst hr; simp
  · have hmem : (0 : Fin 2) ∈ (bivExp r s).support := by
      rw [Finsupp.mem_support_iff, bivExp_apply_zero]; exact hr
    simp only [hmem, ↓reduceIte, hr]; congr 1; ext i; fin_cases i <;> simp

private lemma coeff_X_one_mul (f : MvPolynomial (Fin 2) ℤ) (r s : ℕ) :
    (MvPolynomial.X 1 * f).coeff (bivExp r s) =
      if s = 0 then 0 else f.coeff (bivExp r (s - 1)) := by
  rw [MvPolynomial.coeff_X_mul']
  by_cases hs : s = 0
  · subst hs; simp
  · have hmem : (1 : Fin 2) ∈ (bivExp r s).support := by
      rw [Finsupp.mem_support_iff, bivExp_apply_one]; exact hs
    simp only [hmem, ↓reduceIte, hs]; congr 1; ext i; fin_cases i <;> simp

private lemma coeff_deg_step (g : MvPolynomial (Fin 2) ℤ) (r s : ℕ) :
    ((MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * g).coeff (bivExp r s) =
      (if r = 0 then 0 else g.coeff (bivExp (r - 1) s)) +
        (if s = 0 then 0 else g.coeff (bivExp r (s - 1))) - g.coeff (bivExp r s) := by
  have hexp : (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * g =
      MvPolynomial.X 0 * g + MvPolynomial.X 1 * g - g := by ring
  rw [hexp]
  simp [coeff_X_zero_mul, coeff_X_one_mul]

private lemma coeff_nondeg_step (g₁ g₂ h : MvPolynomial (Fin 2) ℤ) (r s : ℕ) :
    (MvPolynomial.X 0 * g₁ + MvPolynomial.X 1 * g₂ + h).coeff (bivExp r s) =
      (if r = 0 then 0 else g₁.coeff (bivExp (r - 1) s)) +
        (if s = 0 then 0 else g₂.coeff (bivExp r (s - 1))) + h.coeff (bivExp r s) := by
  simp [coeff_X_zero_mul, coeff_X_one_mul]

private lemma coeff_neg_tuttePoly_swap (P : BasePolymatroid α) (r s : ℕ) :
    P.tuttePoly.coeff (bivExp r s) = (-P).tuttePoly.coeff (bivExp s r) := by
  have hneg := (-P).neg_tuttePoly
  rw [neg_neg] at hneg
  have hmap : (bivExp s r).mapDomain (Equiv.swap (0 : Fin 2) 1) = bivExp r s := by
    ext i
    fin_cases i <;> simp [bivExp, Finsupp.mapDomain_equiv_apply]
  rw [hneg, ← hmap]
  exact MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _)
    (-P).tuttePoly (bivExp s r)

private lemma sum_powersetCard_one (s : Finset α) (g : Finset α → ℤ) :
    ∑ S ∈ s.powersetCard 1, g S = ∑ e ∈ s, g {e} := by
  rw [Finset.powersetCard_one, Finset.sum_map]
  rfl

private lemma sum_powersetCard_succ_insert [DecidableEq α] {t : α} {E' : Finset α} (ht : t ∉ E')
    (l : ℕ) (g : Finset α → ℤ) :
    ∑ S ∈ (insert t E').powersetCard (l + 1), g S =
      ∑ T ∈ E'.powersetCard (l + 1), g T + ∑ T ∈ E'.powersetCard l, g (insert t T) := by
  have hdisj : Disjoint (E'.powersetCard (l + 1)) ((E'.powersetCard l).image (insert t)) := by
    refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ ?_
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS₂
    exact ht ((Finset.mem_powersetCard.mp hS₁).1 (Finset.mem_insert_self t T))
  have hinj : Set.InjOn (insert t) (E'.powersetCard l : Set (Finset α)) := by
    intro T₁ hT₁ T₂ hT₂ hEq
    have ht₁ : t ∉ T₁ := fun h ↦ ht ((Finset.mem_powersetCard.mp hT₁).1 h)
    have ht₂ : t ∉ T₂ := fun h ↦ ht ((Finset.mem_powersetCard.mp hT₂).1 h)
    have herase := congrArg (fun S : Finset α ↦ S.erase t) hEq
    rwa [Finset.erase_insert ht₁, Finset.erase_insert ht₂] at herase
  rw [Finset.powersetCard_succ_insert ht l, Finset.sum_union hdisj, Finset.sum_image hinj]

private lemma sum_powersetCard_two_sum (s : Finset α) (w : α → ℤ) :
    ∑ S ∈ s.powersetCard 2, ∑ e ∈ S, w e = ((s.card - 1 : ℕ) : ℤ) * ∑ e ∈ s, w e := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.powersetCard_eq_empty.mpr (by simp)]
    simp
  | @insert t E' ht ih =>
    rw [sum_powersetCard_succ_insert ht 1, ih, sum_powersetCard_one,
      Finset.card_insert_of_notMem ht, Nat.add_sub_cancel, Finset.sum_insert ht]
    have hpair : ∑ e ∈ E', ∑ x ∈ insert t {e}, w x = (E'.card : ℤ) * w t + ∑ e ∈ E', w e := by
      have hcongr : ∑ e ∈ E', ∑ x ∈ insert t {e}, w x = ∑ e ∈ E', (w t + w e) :=
        Finset.sum_congr rfl fun e he ↦ by
          have hte : t ≠ e := fun h ↦ ht (h ▸ he)
          rw [Finset.sum_pair hte]
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hpair]
    rcases E'.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hpos : 1 ≤ E'.card := Finset.card_pos.mpr hne
      rw [Nat.cast_sub hpos]
      ring

private lemma choose_add_one_two (m : ℤ) : Ring.choose (m + 1) 2 = Ring.choose m 2 + m := by
  have h := Ring.choose_succ_succ m 1
  rw [Ring.choose_one_right] at h
  change Ring.choose (m + 1) 2 = m + Ring.choose m 2 at h
  linarith

private lemma two_mul_choose_two (m : ℤ) : 2 * Ring.choose m 2 = m * (m - 1) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose m 2
  rw [descPochhammer_succ_left, descPochhammer_one, Polynomial.smeval_mul, Polynomial.smeval_X,
    Polynomial.smeval_comp, Polynomial.smeval_X, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_one, Nat.factorial_two, nsmul_eq_mul] at h
  simp only [pow_one, pow_zero, Nat.cast_one, one_mul, two_smul] at h
  linarith

private lemma sum_Ioo_linear {a b : ℤ} (hab : a < b) (M : ℤ) :
    ∑ j ∈ Finset.Ioo a b, (M + (j - a)) =
      Ring.choose (M + (b - a)) 2 - Ring.choose (M + 1) 2 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b - a - 1 = k := Int.eq_ofNat_of_zero_le (by omega)
  obtain rfl : b = a + k + 1 := by omega
  clear hab hk
  induction k with
  | zero =>
    have hempty : Finset.Ioo a (a + (0 : ℕ) + 1) = ∅ := by
      ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
    have harg : M + (a + (0 : ℕ) + 1 - a) = M + 1 := by ring
    rw [harg, sub_self]
  | succ k ih =>
    have hins : Finset.Ioo a (a + ↑(k + 1) + 1) =
        insert (a + (k : ℤ) + 1) (Finset.Ioo a (a + (k : ℤ) + 1)) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega
    have hnotMem : a + (k : ℤ) + 1 ∉ Finset.Ioo a (a + (k : ℤ) + 1) := by simp
    rw [hins, Finset.sum_insert hnotMem, ih]
    have harg : M + (a + ↑(k + 1) + 1 - a) = M + (a + (k : ℤ) + 1 - a) + 1 := by push_cast; ring
    rw [harg, choose_add_one_two (M + (a + (k : ℤ) + 1 - a))]; ring

private lemma sum_Ioo_max_sub {a b d : ℤ} (hd0 : 0 ≤ d) (hdb : d ≤ b - a) :
    ∑ j ∈ Finset.Ioo a b, max 0 (j - (b - d)) = Ring.choose d 2 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k := Int.eq_ofNat_of_zero_le hd0
  clear hd0
  induction k generalizing a b with
  | zero =>
    have h0 : Ring.choose ((0 : ℕ) : ℤ) 2 = 0 := by rw [Ring.choose_natCast]; rfl
    rw [h0]
    refine Finset.sum_eq_zero fun j hj ↦ max_eq_left ?_
    have hjlt := (Finset.mem_Ioo.mp hj).2; omega
  | succ k ih =>
    rcases eq_or_lt_of_le (show a + 1 ≤ b by omega) with hb1 | hlt
    · obtain rfl : k = 0 := by omega
      have hempty : Finset.Ioo a b = ∅ := by
        ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty]
      have h1 : Ring.choose ((1 : ℕ) : ℤ) 2 = 0 := by rw [Ring.choose_natCast]; rfl
      exact h1.symm
    · have hins : Finset.Ioo a b = insert (b - 1) (Finset.Ioo a (b - 1)) := by
        ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      have hnotMem : b - 1 ∉ Finset.Ioo a (b - 1) := by simp
      rw [hins, Finset.sum_insert hnotMem]
      have hhead : max (0 : ℤ) (b - 1 - (b - ((k + 1 : ℕ) : ℤ))) = (k : ℤ) := by omega
      have htail : ∑ j ∈ Finset.Ioo a (b - 1), max 0 (j - (b - ((k + 1 : ℕ) : ℤ))) =
          ∑ j ∈ Finset.Ioo a (b - 1), max 0 (j - (b - 1 - (k : ℤ))) :=
        Finset.sum_congr rfl fun j _ ↦ by congr 2; push_cast; ring
      rw [hhead, htail, ih (by omega), Nat.cast_add, Nat.cast_one, choose_add_one_two]; ring

/-! ### 2. Total-Degree Vanishing and Universal Top-Degree Coefficients -/

/-- Every monomial `d : Fin 2 →₀ ℕ` with `P.E.card < d 0 + d 1` has coefficient `0` in
`P.tuttePoly`. -/
theorem coeff_tuttePoly_eq_zero_of_lt_add (P : BasePolymatroid α) {d : Fin 2 →₀ ℕ}
    (hd : P.E.card < d 0 + d 1) : P.tuttePoly.coeff d = 0 := by
  by_contra hne
  have hmem : d ∈ P.tuttePoly.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : d.sum (fun _ k ↦ k) ≤ P.tuttePoly.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
  have htot := P.totalDegree_tuttePoly_le
  rw [finsSum_fin_two] at hle
  omega

/-- Every monomial `x^r y^s` with `P.E.card < r + s` has coefficient `0` in `P.tuttePoly`. -/
theorem coeff_tuttePoly_eq_zero_of_card_lt (P : BasePolymatroid α) {r s : ℕ}
    (hrs : P.E.card < r + s) :
    P.tuttePoly.coeff (Finsupp.equivFunOnFinite.symm ![r, s]) = 0 := by
  apply P.coeff_tuttePoly_eq_zero_of_lt_add
  rwa [bivExp_apply_zero, bivExp_apply_one]

/-- **Universal Top-Degree Coefficient Formula**: for every base polymatroid `P` and all
`r, s : ℕ` with `r + s = P.E.card`, the `[x^r y^s]`-coefficient of `P.tuttePoly` equals
`P.E.card.choose r`. -/
theorem coeff_tuttePoly_of_add_eq_card (P : BasePolymatroid α) {r s : ℕ}
    (hrs : r + s = P.E.card) :
    P.tuttePoly.coeff (Finsupp.equivFunOnFinite.symm ![r, s]) = (P.E.card.choose r : ℤ) := by
  classical
  suffices h : ∀ (n : ℕ) (Q : BasePolymatroid α) (r s : ℕ),
      Q.E.card = n → r + s = n → Q.tuttePoly.coeff (bivExp r s) = (n.choose r : ℤ) from
    h P.E.card P r s rfl hrs
  intro n
  induction n with
  | zero =>
    intro Q r s hcard hrs
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
    rw [Q.tuttePoly_of_E_eq_empty (Finset.card_eq_zero.mp hcard), bivExp_zero_zero,
      MvPolynomial.coeff_one]
    simp
  | succ m ih =>
    intro Q r s hcard hrs
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < Q.E.card)
    have hdel_card : (Q.delete {t}).E.card = m := by
      rw [delete_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]; omega
    have hcon_card : (Q.contract {t}).E.card = m := by
      rw [contract_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]; omega
    have hstep_bin :
        (if r = 0 then (0 : ℤ) else (m.choose (r - 1) : ℤ)) +
          (if s = 0 then (0 : ℤ) else (m.choose r : ℤ)) = ((m + 1).choose r : ℤ) := by
      rcases r with _ | r'
      · have hs : s = m + 1 := by omega
        simp [hs]
      · rcases eq_or_ne s 0 with rfl | hs0
        · obtain rfl : r' = m := by omega
          simp
        · simp [hs0, Nat.choose_succ_succ]
    have h1 : (if r = 0 then 0 else (Q.delete {t}).tuttePoly.coeff (bivExp (r - 1) s)) =
        if r = 0 then 0 else (m.choose (r - 1) : ℤ) := by
      split_ifs with hr; · rfl
      exact ih (Q.delete {t}) (r - 1) s hdel_card (by omega)
    rcases eq_or_lt_of_le (Q.minCoord_le_maxCoord ht) with heq | hlt
    · rw [Q.tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord ht heq.symm, coeff_deg_step]
      have h0 : (Q.delete {t}).tuttePoly.coeff (bivExp r s) = 0 :=
        (Q.delete {t}).coeff_tuttePoly_eq_zero_of_card_lt (r := r) (s := s) (by omega)
      have h2 : (if s = 0 then 0 else (Q.delete {t}).tuttePoly.coeff (bivExp r (s - 1))) =
          if s = 0 then 0 else (m.choose r : ℤ) := by
        split_ifs with hs; · rfl
        exact ih (Q.delete {t}) r (s - 1) hdel_card (by omega)
      rw [h0, sub_zero, h1, h2, hstep_bin]
    · rw [Q.tuttePoly_eq_of_minCoord_lt_maxCoord ht hlt, coeff_nondeg_step, MvPolynomial.coeff_sum]
      have hslice : ∑ j ∈ (Finset.Ioo (Q.minCoord t) (Q.maxCoord t)).attach,
          (Q.eraseSlice ht (Q.mem_coordRange_of_mem_Ioo j.2)).tuttePoly.coeff (bivExp r s) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          apply (Q.eraseSlice ht _).coeff_tuttePoly_eq_zero_of_card_lt (r := r) (s := s)
          rw [eraseSlice_E, Finset.card_erase_of_mem ht]; omega
      have h2 : (if s = 0 then 0 else (Q.contract {t}).tuttePoly.coeff (bivExp r (s - 1))) =
          if s = 0 then 0 else (m.choose r : ℤ) := by
        split_ifs with hs; · rfl
        exact ih (Q.contract {t}) r (s - 1) hcon_card (by omega)
      rw [hslice, add_zero, h1, h2, hstep_bin]

/-- For every `k ≤ P.E.card`, `[x^k y^{P.E.card - k}] 𝒯_P(x, y) = P.E.card.choose k`. -/
theorem coeff_tuttePoly_top (P : BasePolymatroid α) {k : ℕ} (hk : k ≤ P.E.card) :
    P.tuttePoly.coeff (Finsupp.equivFunOnFinite.symm ![k, P.E.card - k]) =
      (P.E.card.choose k : ℤ) :=
  P.coeff_tuttePoly_of_add_eq_card (Nat.add_sub_of_le hk)

/-! ### 3. Sub-Top-Degree Coefficients (`r + s = |E| - 1`) -/

private lemma coeff_tuttePoly_subTop_step {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) {m r s : ℕ} (hcard : P.E.card = m + 1) (hrs : r + s = m) :
    P.tuttePoly.coeff (bivExp r s) =
      (if r = 0 then 0 else (P.delete {t}).tuttePoly.coeff (bivExp (r - 1) s)) +
        (if s = 0 then 0 else (P.contract {t}).tuttePoly.coeff (bivExp r (s - 1))) +
        (m.choose r : ℤ) * (P.maxCoord t - P.minCoord t - 1) := by
  classical
  have hdel_card : (P.delete {t}).E.card = m := by
    rw [delete_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]; omega
  rcases eq_or_lt_of_le (P.minCoord_le_maxCoord ht) with heq | hlt
  · have hdc := P.delete_singleton_eq_contract_singleton_of_maxCoord_eq_minCoord ht heq.symm
    rw [P.tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord ht heq.symm, coeff_deg_step, ← hdc]
    have htop := (P.delete {t}).coeff_tuttePoly_of_add_eq_card (r := r) (s := s)
      (hrs.trans hdel_card.symm)
    rw [hdel_card] at htop
    change (P.delete {t}).tuttePoly.coeff (bivExp r s) = (m.choose r : ℤ) at htop
    rw [htop, heq]; ring
  · rw [P.tuttePoly_eq_of_minCoord_lt_maxCoord ht hlt, coeff_nondeg_step, MvPolynomial.coeff_sum]
    have hslice : ∀ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
        (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).tuttePoly.coeff (bivExp r s) =
          (m.choose r : ℤ) := fun j _ ↦ by
      let R := P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)
      have he_card : R.E.card = m := by rw [eraseSlice_E, Finset.card_erase_of_mem ht]; omega
      have htop := R.coeff_tuttePoly_of_add_eq_card (r := r) (s := s) (hrs.trans he_card.symm)
      rwa [he_card] at htop
    rw [Finset.sum_congr rfl hslice, Finset.sum_const, Finset.card_attach, Int.card_Ioo,
      nsmul_eq_mul, Int.toNat_of_nonneg (by omega)]; ring

/-- **Sub-Top-Degree Coefficient Formula**: for a base polymatroid `P` and every
`1 ≤ k ≤ P.E.card` (`n = P.E.card`), `[x^{n - k} y^{k - 1}] 𝒯_P(x, y)` equals
`∑_{|S| = k - 1} P.rk S + ∑_{|S'| = k} P.rk S' - \binom{n}{k - 1} P.rk P.E - k \binom{n}{k}`. -/
theorem coeff_tuttePoly_subTop {P : BasePolymatroid α} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ P.E.card) :
    P.tuttePoly.coeff (Finsupp.equivFunOnFinite.symm ![P.E.card - k, k - 1]) =
      (∑ S ∈ P.E.powersetCard (k - 1), P.rk S) +
        (∑ S ∈ P.E.powersetCard k, P.rk S) -
        (P.E.card.choose (k - 1) : ℤ) * P.rk P.E -
        (k : ℤ) * (P.E.card.choose k : ℤ) := by
  classical
  obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P.E.card ≠ 0)
  suffices h : ∀ (m : ℕ) (Q : BasePolymatroid α) (k : ℕ),
      Q.E.card = m + 1 → 1 ≤ k → k ≤ m + 1 →
      Q.tuttePoly.coeff (bivExp (m + 1 - k) (k - 1)) =
        (∑ S ∈ Q.E.powersetCard (k - 1), Q.rk S) +
          (∑ S ∈ Q.E.powersetCard k, Q.rk S) -
          ((m + 1).choose (k - 1) : ℤ) * Q.rk Q.E -
          (k : ℤ) * ((m + 1).choose k : ℤ) by
    simpa [hm₀] using h m₀ P k hm₀ hk1 (by omega)
  intro m
  induction m with
  | zero =>
    intro Q k hcard hk1 hkn
    obtain rfl : k = 1 := by omega
    obtain ⟨t, htE⟩ := Finset.card_eq_one.mp hcard
    have ht : t ∈ Q.E := htE ▸ Finset.mem_singleton_self t
    rw [coeff_tuttePoly_subTop_step ht hcard (by omega), Q.maxCoord_def, Q.minCoord_eq]
    rw [htE, Finset.erase_singleton, Q.rk_empty, Finset.powersetCard_zero, Finset.sum_singleton,
      Q.rk_empty, sum_powersetCard_one, Finset.sum_singleton]
    norm_num
  | succ m ih =>
    intro Q k hcard hk1 hkn
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < Q.E.card)
    let E' := Q.E.erase t
    have ht' : t ∉ E' := Finset.notMem_erase t Q.E
    have hinsE : insert t E' = Q.E := Finset.insert_erase ht
    have hE'_card : E'.card = m + 1 := by dsimp [E']; rw [Finset.card_erase_of_mem ht]; omega
    have hdel_E : (Q.delete {t}).E = E' := by rw [delete_E, Finset.sdiff_singleton_eq_erase]
    have hcon_E : (Q.contract {t}).E = E' := by rw [contract_E, Finset.sdiff_singleton_eq_erase]
    have hdel_rk : ∀ {T : Finset α}, T ⊆ E' → (Q.delete {t}).rk T = Q.rk T := fun hT ↦
      Q.delete_rk_of_subset {t} (hdel_E ▸ hT)
    have hcon_rk : ∀ {T : Finset α}, T ⊆ E' →
        (Q.contract {t}).rk T = Q.rk (insert t T) - Q.rk {t} :=
      fun _ ↦ by rw [contract_rk, Finset.union_comm, Finset.singleton_union]
    rw [coeff_tuttePoly_subTop_step ht hcard (by omega), Q.maxCoord_def, Q.minCoord_eq]
    have hchoose_symm : ((m + 1).choose (m + 1 + 1 - k) : ℤ) = ((m + 1).choose (k - 1) : ℤ) := by
      have hsub : m + 1 + 1 - k = (m + 1) - (k - 1) := by omega
      rw [hsub, Nat.choose_symm (by omega)]
    rw [hchoose_symm]
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have hr0 : m + 1 + 1 - 1 ≠ 0 := by omega
      simp only [Nat.sub_self, ↓reduceIte, add_zero, hr0]
      have harg : bivExp (m + 1 + 1 - 1 - 1) 0 = bivExp (m + 1 - 1) (1 - 1) := rfl
      rw [harg, ih (Q.delete {t}) 1 (hdel_E ▸ hE'_card) le_rfl (by omega), hdel_E]
      have h0 : ∑ S ∈ E'.powersetCard 0, (Q.delete {t}).rk S = 0 := by
        rw [Finset.powersetCard_zero, Finset.sum_singleton, (Q.delete {t}).rk_empty]
      have h1 : ∑ S ∈ E'.powersetCard 1, (Q.delete {t}).rk S = ∑ e ∈ E', Q.rk {e} := by
        rw [sum_powersetCard_one]
        exact Finset.sum_congr rfl fun e he ↦ hdel_rk (Finset.singleton_subset_iff.mpr he)
      have hQ0 : ∑ S ∈ Q.E.powersetCard 0, Q.rk S = 0 := by
        rw [Finset.powersetCard_zero, Finset.sum_singleton, Q.rk_empty]
      have hQ1 : ∑ S ∈ Q.E.powersetCard 1, Q.rk S = Q.rk {t} + ∑ e ∈ E', Q.rk {e} := by
        rw [sum_powersetCard_one, ← hinsE, Finset.sum_insert ht']
      rw [h0, h1, hdel_rk Finset.Subset.rfl, hQ0, hQ1]
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right]
      dsimp only [E']; push_cast; ring
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := Nat.exists_eq_add_of_le' hk2
      have hd_sum : ∀ r : ℕ, ∑ T ∈ E'.powersetCard r, (Q.delete {t}).rk T =
          ∑ T ∈ E'.powersetCard r, Q.rk T := fun r ↦
        Finset.sum_congr rfl fun T hT ↦ hdel_rk (Finset.mem_powersetCard.mp hT).1
      have hc_sum : ∀ r : ℕ, ∑ T ∈ E'.powersetCard r, (Q.contract {t}).rk T =
          (∑ T ∈ E'.powersetCard r, Q.rk (insert t T)) - ((m + 1).choose r : ℤ) * Q.rk {t} :=
        fun r ↦ by
          rw [Finset.sum_congr rfl fun T hT ↦ hcon_rk (Finset.mem_powersetCard.mp hT).1,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powersetCard, hE'_card,
            nsmul_eq_mul]
      have hdel_term :
          (if m + 1 + 1 - (l + 2) = 0 then 0
            else (Q.delete {t}).tuttePoly.coeff (bivExp (m + 1 + 1 - (l + 2) - 1) (l + 2 - 1))) =
            (∑ T ∈ E'.powersetCard (l + 1), Q.rk T) + (∑ T ∈ E'.powersetCard (l + 2), Q.rk T) -
              ((m + 1).choose (l + 1) : ℤ) * Q.rk E' -
              ((l + 2 : ℕ) : ℤ) * ((m + 1).choose (l + 2) : ℤ) := by
        rcases eq_or_lt_of_le hkn with htop | hlt_top
        · have hl_eq : l + 1 = m + 1 := by omega
          have hsub0 : m + 1 + 1 - (l + 2) = 0 := by omega
          rw [hsub0, hl_eq, ← hE'_card, Finset.powersetCard_self, Finset.sum_singleton,
            Finset.powersetCard_eq_empty.mpr (by omega), Finset.sum_empty, hE'_card,
            Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega)]; simp
        · have hne0 : m + 1 + 1 - (l + 2) ≠ 0 := by omega
          simp only [hne0, ↓reduceIte]
          have hbiv : bivExp (m + 1 + 1 - (l + 2) - 1) (l + 2 - 1) =
              bivExp (m + 1 - (l + 2)) (l + 2 - 1) := by congr 1; omega
          have hsub2 : l + 2 - 1 = l + 1 := rfl
          rw [hbiv, ih (Q.delete {t}) (l + 2) (hdel_E ▸ hE'_card) (by omega) (by omega), hdel_E,
            hdel_rk Finset.Subset.rfl, hsub2, hd_sum (l + 1), hd_sum (l + 2)]
      have hcon_term :
          (if l + 2 - 1 = 0 then 0
            else (Q.contract {t}).tuttePoly.coeff (bivExp (m + 1 + 1 - (l + 2)) (l + 2 - 1 - 1))) =
            (∑ T ∈ E'.powersetCard l, Q.rk (insert t T)) +
              (∑ T ∈ E'.powersetCard (l + 1), Q.rk (insert t T)) -
              ((m + 1).choose (l + 1) : ℤ) * Q.rk {t} - ((m + 1).choose l : ℤ) * Q.rk Q.E -
              ((l + 1 : ℕ) : ℤ) * ((m + 1).choose (l + 1) : ℤ) := by
        have hne0 : l + 2 - 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]
        have hbiv : bivExp (m + 1 + 1 - (l + 2)) (l + 2 - 1 - 1) =
            bivExp (m + 1 - (l + 1)) (l + 1 - 1) := by congr 1; omega
        have hcE : (Q.contract {t}).rk E' = Q.rk Q.E - Q.rk {t} := by
          rw [hcon_rk Finset.Subset.rfl, hinsE]
        have hsub1 : l + 1 - 1 = l := rfl
        rw [hbiv, ih (Q.contract {t}) (l + 1) (hcon_E ▸ hE'_card) (by omega) (by omega), hcon_E,
          hsub1, hc_sum l, hc_sum (l + 1), hcE]; ring
      rw [hdel_term, hcon_term]
      have hp1 : ∑ S ∈ Q.E.powersetCard (l + 1), Q.rk S =
          (∑ T ∈ E'.powersetCard (l + 1), Q.rk T) + ∑ T ∈ E'.powersetCard l, Q.rk (insert t T) := by
        rw [← hinsE, sum_powersetCard_succ_insert ht' l]
      have hp2 : ∑ S ∈ Q.E.powersetCard (l + 2), Q.rk S =
          (∑ T ∈ E'.powersetCard (l + 2), Q.rk T) +
            ∑ T ∈ E'.powersetCard (l + 1), Q.rk (insert t T) := by
        rw [← hinsE, sum_powersetCard_succ_insert ht' (l + 1)]
      have hbin1 : ((m + 1 + 1).choose (l + 1) : ℤ) =
          ((m + 1).choose l : ℤ) + ((m + 1).choose (l + 1) : ℤ) := by
        rw [Nat.choose_succ_succ, Nat.cast_add]
      have hbin2 : ((m + 1 + 1).choose (l + 2) : ℤ) =
          ((m + 1).choose (l + 1) : ℤ) + ((m + 1).choose (l + 2) : ℤ) := by
        rw [Nat.choose_succ_succ, Nat.cast_add]
      have hsub2 : l + 2 - 1 = l + 1 := rfl
      rw [hsub2, hp1, hp2, hbin1, hbin2]; push_cast; ring

/-- Symmetric sub-top-degree coefficient formula indexed by `r + s = P.E.card - 1`
(`P.E.Nonempty`). -/
theorem coeff_tuttePoly_of_add_eq_card_sub_one {P : BasePolymatroid α} (hE : P.E.Nonempty)
    {r s : ℕ} (hrs : r + s = P.E.card - 1) :
    P.tuttePoly.coeff (Finsupp.equivFunOnFinite.symm ![r, s]) =
      (∑ S ∈ P.E.powersetCard s, P.rk S) +
        (∑ S ∈ P.E.powersetCard (s + 1), P.rk S) -
        (P.E.card.choose s : ℤ) * P.rk P.E -
        ((s + 1 : ℕ) : ℤ) * (P.E.card.choose (s + 1) : ℤ) := by
  have hpos : 1 ≤ P.E.card := Finset.card_pos.mpr hE
  have hr : r = P.E.card - (s + 1) := by omega
  subst hr
  simpa using P.coeff_tuttePoly_subTop (k := s + 1) (by omega) (by omega)

/-- Pure sub-top-degree `[x^{|E| - 1} y^0]`-coefficient of `P.tuttePoly` (`P.E.Nonempty`). -/
theorem coeff_tuttePoly_card_sub_one_zero {P : BasePolymatroid α} (hE : P.E.Nonempty) :
    P.tuttePoly.coeff (Finsupp.equivFunOnFinite.symm ![P.E.card - 1, 0]) =
      (∑ e ∈ P.E, P.rk {e}) - P.rk P.E - (P.E.card : ℤ) := by
  have hpos : 1 ≤ P.E.card := Finset.card_pos.mpr hE
  have h := P.coeff_tuttePoly_subTop (k := 1) le_rfl hpos
  rw [Nat.sub_self, Finset.powersetCard_zero, Finset.sum_singleton, P.rk_empty,
    sum_powersetCard_one, Nat.choose_zero_right, Nat.choose_one_right] at h
  push_cast at h
  linarith

/-- Pure sub-top-degree `[x^0 y^{|E| - 1}]`-coefficient of `P.tuttePoly` (`P.E.Nonempty`). -/
theorem coeff_tuttePoly_zero_card_sub_one [DecidableEq α] {P : BasePolymatroid α}
    (hE : P.E.Nonempty) :
    P.tuttePoly.coeff (Finsupp.equivFunOnFinite.symm ![0, P.E.card - 1]) =
      (∑ e ∈ P.E, P.rk (P.E \ {e})) - ((P.E.card : ℤ) - 1) * P.rk P.E - (P.E.card : ℤ) := by
  have hE_neg : (-P).E.Nonempty := by simpa using hE
  rw [P.coeff_neg_tuttePoly_swap 0 (P.E.card - 1)]
  have h := (-P).coeff_tuttePoly_card_sub_one_zero hE_neg
  simp only [neg_E, neg_rk, Finset.sdiff_self, P.rk_empty, zero_sub] at h
  rw [h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### 4. Codimension-`2` Pure Coefficients and Interior/Exterior Specializations -/

private def codimTwoPhi (P : BasePolymatroid α) : ℤ :=
  Ring.choose ((∑ e ∈ P.E, P.rk {e}) - P.rk P.E + 1 - (P.E.card : ℤ)) 2 -
    ∑ S ∈ P.E.powersetCard 2, Ring.choose ((∑ e ∈ S, P.rk {e}) - P.rk S) 2

private lemma coeff_tuttePoly_card_two_zero {Q : BasePolymatroid α} (hQcard : Q.E.card = 2) :
    Q.tuttePoly.coeff (bivExp 0 0) = codimTwoPhi Q := by
  classical
  obtain ⟨t, u, htu, hQE⟩ := Finset.card_eq_two.mp hQcard
  have ht : t ∈ Q.E := hQE ▸ Finset.mem_insert_self t {u}
  have hErase : Q.E.erase t = {u} := by
    rw [hQE, Finset.erase_insert (Finset.notMem_singleton.mpr htu)]
  set r : ℤ := Q.rk {t} + Q.rk {u} - Q.rk Q.E
  have hphi : codimTwoPhi Q = 1 - r := by
    dsimp [codimTwoPhi]
    have hpow2 : Q.E.powersetCard 2 = {Q.E} := by rw [← hQcard, Finset.powersetCard_self]
    have hsumE : ∑ e ∈ Q.E, Q.rk {e} = Q.rk {t} + Q.rk {u} := by rw [hQE, Finset.sum_pair htu]
    rw [hpow2, Finset.sum_singleton, hsumE, hQcard]
    have harg : Q.rk {t} + Q.rk {u} - Q.rk Q.E + 1 - ((2 : ℕ) : ℤ) = r - 1 := by dsimp [r]; ring
    have hstep := choose_add_one_two (r - 1)
    rw [show r - 1 + 1 = r by ring] at hstep
    rw [harg, show Q.rk {t} + Q.rk {u} - Q.rk Q.E = r from rfl, hstep]; ring
  rw [hphi]
  have hcard_one_coeff : ∀ R : BasePolymatroid α, R.E.card = 1 →
      R.tuttePoly.coeff (bivExp 0 0) = -1 := fun R hR1 ↦ by
    obtain ⟨v, hvE⟩ := Finset.card_eq_one.mp hR1
    have h := R.coeff_tuttePoly_card_sub_one_zero ⟨v, hvE ▸ Finset.mem_singleton_self v⟩
    rw [hR1, Nat.sub_self, hvE, Finset.sum_singleton] at h
    dsimp [bivExp]; push_cast at h; linarith
  have hdel1 : (Q.delete {t}).E.card = 1 := by
    rw [delete_E, Finset.sdiff_singleton_eq_erase, hErase, Finset.card_singleton]
  have hr_coord : Q.maxCoord t - Q.minCoord t = r := by
    rw [Q.maxCoord_def, Q.minCoord_eq, hErase]; dsimp [r]; ring
  rcases eq_or_lt_of_le (Q.minCoord_le_maxCoord ht) with heq | hlt
  · have hr0 : r = 0 := by omega
    rw [Q.tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord ht heq.symm, coeff_deg_step,
      hcard_one_coeff (Q.delete {t}) hdel1, hr0]; simp
  · rw [Q.tuttePoly_eq_of_minCoord_lt_maxCoord ht hlt, coeff_nondeg_step, MvPolynomial.coeff_sum]
    have hslice : ∀ j ∈ (Finset.Ioo (Q.minCoord t) (Q.maxCoord t)).attach,
        (Q.eraseSlice ht (Q.mem_coordRange_of_mem_Ioo j.2)).tuttePoly.coeff (bivExp 0 0) = -1 :=
      fun j _ ↦ hcard_one_coeff _ (by rw [eraseSlice_E, hErase, Finset.card_singleton])
    simp only [↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl hslice, Finset.sum_const, Finset.card_attach, Int.card_Ioo,
      nsmul_eq_mul, Int.toNat_of_nonneg (by omega)]; linarith

private lemma codimTwoPhi_sub_delete [DecidableEq α] {Q : BasePolymatroid α} {t : α}
    (ht : t ∈ Q.E) :
    let E' := Q.E.erase t
    let M' : ℤ := (∑ i ∈ E', Q.rk {i}) - Q.rk E' - (E'.card : ℤ)
    let rt : ℤ := Q.maxCoord t - Q.minCoord t
    let d : α → ℤ := fun i ↦ Q.rk {i} + Q.rk {t} - Q.rk (insert t {i})
    codimTwoPhi Q - codimTwoPhi (Q.delete {t}) =
      Ring.choose (M' + rt) 2 - Ring.choose (M' + 1) 2 -
        ∑ i ∈ E', Ring.choose (d i) 2 := by
  dsimp only
  let E' := Q.E.erase t
  have ht' : t ∉ E' := Finset.notMem_erase t Q.E
  have hinsE : insert t E' = Q.E := Finset.insert_erase ht
  have hQcard : Q.E.card = E'.card + 1 := by rw [← hinsE, Finset.card_insert_of_notMem ht']
  have hdel_E : (Q.delete {t}).E = E' := by rw [delete_E, Finset.sdiff_singleton_eq_erase]
  have hdel_rk : ∀ {T : Finset α}, T ⊆ E' → (Q.delete {t}).rk T = Q.rk T := fun hT ↦
    Q.delete_rk_of_subset {t} (hdel_E ▸ hT)
  dsimp [codimTwoPhi]
  rw [hdel_E, hQcard, hdel_rk Finset.Subset.rfl]
  have hsE' : ∑ e ∈ E', (Q.delete {t}).rk {e} = ∑ e ∈ E', Q.rk {e} :=
    Finset.sum_congr rfl fun e he ↦ hdel_rk (Finset.singleton_subset_iff.mpr he)
  have hpE' : ∑ S ∈ E'.powersetCard 2,
      Ring.choose ((∑ e ∈ S, (Q.delete {t}).rk {e}) - (Q.delete {t}).rk S) 2 =
        ∑ S ∈ E'.powersetCard 2, Ring.choose ((∑ e ∈ S, Q.rk {e}) - Q.rk S) 2 :=
    Finset.sum_congr rfl fun S hS ↦ by
      have hSE' := (Finset.mem_powersetCard.mp hS).1
      rw [hdel_rk hSE', Finset.sum_congr rfl fun e he ↦
        hdel_rk (Finset.singleton_subset_iff.mpr (hSE' he))]
  have hsQ : ∑ e ∈ Q.E, Q.rk {e} = Q.rk {t} + ∑ e ∈ E', Q.rk {e} := by
    rw [← hinsE, Finset.sum_insert ht']
  have hpQ : ∑ S ∈ Q.E.powersetCard 2, Ring.choose ((∑ e ∈ S, Q.rk {e}) - Q.rk S) 2 =
      (∑ S ∈ E'.powersetCard 2, Ring.choose ((∑ e ∈ S, Q.rk {e}) - Q.rk S) 2) +
        ∑ i ∈ E', Ring.choose (Q.rk {i} + Q.rk {t} - Q.rk (insert t {i})) 2 := by
    rw [← hinsE, sum_powersetCard_succ_insert ht' 1, sum_powersetCard_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hti : t ≠ i := fun h ↦ ht' (h ▸ hi)
    rw [Finset.sum_pair hti]; ring_nf
  rw [hsE', hpE', hsQ, hpQ, Q.minCoord_eq]
  dsimp only [E']
  have hargQ : Q.rk {t} + (∑ e ∈ Q.E.erase t, Q.rk {e}) - Q.rk Q.E + 1 -
        (((Q.E.erase t).card + 1 : ℕ) : ℤ) =
      (∑ i ∈ Q.E.erase t, Q.rk {i}) - Q.rk (Q.E.erase t) - ((Q.E.erase t).card : ℤ) +
        (Q.rk {t} - (Q.rk Q.E - Q.rk (Q.E.erase t))) := by
    push_cast; ring
  have hargE' : (∑ e ∈ Q.E.erase t, Q.rk {e}) - Q.rk (Q.E.erase t) + 1 -
        ((Q.E.erase t).card : ℤ) =
      (∑ i ∈ Q.E.erase t, Q.rk {i}) - Q.rk (Q.E.erase t) - ((Q.E.erase t).card : ℤ) + 1 := by
    ring
  rw [hargQ, hargE']; ring

/-- **Codimension-`2` Pure `[x^{|E| - 2} y^0]`-Coefficient Formula**: for `2 ≤ P.E.card`,
`[x^{|E| - 2} y^0] 𝒯_P(x, y)` equals `\binom{∑_{e ∈ E} f({e}) - f(E) + 1 - |E|}{2}` minus
`∑_{|S| = 2} \binom{(∑_{e ∈ S} f({e})) - f(S)}{2}`. -/
theorem coeff_tuttePoly_card_sub_two_zero {P : BasePolymatroid α} (hcard : 2 ≤ P.E.card) :
    P.tuttePoly.coeff (Finsupp.equivFunOnFinite.symm ![P.E.card - 2, 0]) =
      Ring.choose ((∑ e ∈ P.E, P.rk {e}) - P.rk P.E + 1 - (P.E.card : ℤ)) 2 -
        ∑ S ∈ P.E.powersetCard 2, Ring.choose ((∑ e ∈ S, P.rk {e}) - P.rk S) 2 := by
  classical
  obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_add_of_le' hcard
  suffices h : ∀ (m : ℕ) (Q : BasePolymatroid α),
      Q.E.card = m + 2 → Q.tuttePoly.coeff (bivExp m 0) = codimTwoPhi Q by
    simpa [hm₀, codimTwoPhi] using h m₀ P hm₀
  intro m
  induction m with
  | zero => intro Q hQcard; exact coeff_tuttePoly_card_two_zero hQcard
  | succ p ih =>
    intro Q hQcard
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < Q.E.card)
    let E' := Q.E.erase t
    have ht' : t ∉ E' := Finset.notMem_erase t Q.E
    have hinsE : insert t E' = Q.E := Finset.insert_erase ht
    have hE'_card : E'.card = p + 2 := by dsimp [E']; rw [Finset.card_erase_of_mem ht]; omega
    have hdel_E : (Q.delete {t}).E = E' := by rw [delete_E, Finset.sdiff_singleton_eq_erase]
    have hdel_rk : ∀ {T : Finset α}, T ⊆ E' → (Q.delete {t}).rk T = Q.rk T := fun hT ↦
      Q.delete_rk_of_subset {t} (hdel_E ▸ hT)
    set rt : ℤ := Q.maxCoord t - Q.minCoord t
    have hrt_eq : rt = Q.rk {t} + Q.rk E' - Q.rk Q.E := by
      change Q.maxCoord t - Q.minCoord t = Q.rk {t} + Q.rk (Q.E.erase t) - Q.rk Q.E
      rw [Q.maxCoord_def, Q.minCoord_eq]; ring
    set M' : ℤ := (∑ i ∈ E', Q.rk {i}) - Q.rk E' - ((p + 2 : ℕ) : ℤ)
    let d : α → ℤ := fun i ↦ Q.rk {i} + Q.rk {t} - Q.rk (insert t {i})
    have hd_nonneg : ∀ {i : α}, i ∈ E' → 0 ≤ d i := fun {i} hi ↦ by
      have hit : i ∉ ({t} : Finset α) := Finset.notMem_singleton.mpr fun h ↦ ht' (h ▸ hi)
      have hsub := Q.rk_submod {i} {t}
      have hint : ({i} : Finset α) ∩ {t} = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr hit)
      have hunion : ({i} : Finset α) ∪ {t} = insert t {i} := by
        rw [Finset.union_comm, Finset.singleton_union]
      rw [hint, Q.rk_empty, zero_add, hunion] at hsub
      dsimp [d]; omega
    have hd_le_rt : ∀ {i : α}, i ∈ E' → d i ≤ rt := fun {i} hi ↦ by
      have hsub := Q.rk_submod (insert t {i}) E'
      have hint : insert t {i} ∩ E' = {i} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hxE'⟩ ↦ hx.resolve_left (fun hxt ↦ ht' (hxt ▸ hxE')),
          fun hxi ↦ ⟨Or.inr hxi, hxi ▸ hi⟩⟩
      have hunion : insert t {i} ∪ E' = Q.E := by
        rw [Finset.insert_union, Finset.singleton_union, Finset.insert_eq_of_mem hi, hinsE]
      rw [hint, hunion] at hsub
      dsimp [d]; omega
    have hphi_diff : codimTwoPhi Q - codimTwoPhi (Q.delete {t}) =
        Ring.choose (M' + rt) 2 - Ring.choose (M' + 1) 2 -
          ∑ i ∈ E', Ring.choose (d i) 2 := by
      simpa [E', M', rt, d, hE'_card] using codimTwoPhi_sub_delete ht
    have hdel_ih : (Q.delete {t}).tuttePoly.coeff (bivExp p 0) = codimTwoPhi (Q.delete {t}) :=
      ih (Q.delete {t}) (hdel_E ▸ hE'_card)
    have hdel_sub : (Q.delete {t}).tuttePoly.coeff (bivExp (p + 1) 0) = M' := by
      have hne' : (Q.delete {t}).E.Nonempty := Finset.card_pos.mp (by rw [hdel_E, hE'_card]; omega)
      have h := (Q.delete {t}).coeff_tuttePoly_card_sub_one_zero hne'
      have hsub1 : (Q.delete {t}).E.card - 1 = p + 1 := by rw [hdel_E, hE'_card]; omega
      rw [hsub1, hdel_E, hE'_card, hdel_rk Finset.Subset.rfl,
        Finset.sum_congr rfl fun i hi ↦ hdel_rk (Finset.singleton_subset_iff.mpr hi)] at h
      exact h
    rcases eq_or_lt_of_le (Q.minCoord_le_maxCoord ht) with heq | hlt
    · have hrt0 : rt = 0 := by change Q.maxCoord t - Q.minCoord t = 0; omega
      have hd0_sum : ∑ i ∈ E', Ring.choose (d i) 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hdi0 : d i = 0 := le_antisymm ((hd_le_rt hi).trans_eq hrt0) (hd_nonneg hi)
          rw [hdi0, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Ring.choose_natCast]; rfl
      rw [Q.tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord ht heq.symm, coeff_deg_step]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero]
      rw [hdel_ih, hdel_sub]
      have hMstep := choose_add_one_two M'
      rw [hrt0, add_zero, hd0_sum, sub_zero, hMstep] at hphi_diff
      linarith
    · rw [Q.tuttePoly_eq_of_minCoord_lt_maxCoord ht hlt, coeff_nondeg_step, MvPolynomial.coeff_sum]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero]
      rw [hdel_ih]
      have hmax_t : Q.maxCoord t = Q.rk {t} := Q.maxCoord_def t
      have hslice_term : ∀ j : {x // x ∈ Finset.Ioo (Q.minCoord t) (Q.maxCoord t)},
          (Q.eraseSlice ht (Q.mem_coordRange_of_mem_Ioo j.2)).tuttePoly.coeff
              (bivExp (p + 1) 0) =
            M' + (j.1 - Q.minCoord t) -
              ∑ i ∈ E', max 0 (j.1 - (Q.maxCoord t - d i)) := fun j ↦ by
        let R := Q.eraseSlice ht (Q.mem_coordRange_of_mem_Ioo j.2)
        have hRE : R.E = E' := Q.eraseSlice_E ht _
        have hRne : R.E.Nonempty := Finset.card_pos.mp (by rw [hRE, hE'_card]; omega)
        have hRsub := R.coeff_tuttePoly_card_sub_one_zero hRne
        have hRcard1 : R.E.card - 1 = p + 1 := by rw [hRE, hE'_card]; omega
        rw [hRcard1, hRE, hE'_card] at hRsub
        have hR_tot : R.rk E' = Q.rk E' - (j.1 - Q.minCoord t) := by
          rw [Q.eraseSlice_rk_of_subset ht _ Finset.Subset.rfl, hinsE]
          have hj1 : Q.minCoord t < j.1 := (Finset.mem_Ioo.mp j.2).1
          have hmin_t : Q.minCoord t = Q.rk Q.E - Q.rk E' := Q.minCoord_eq t
          dsimp only [E'] at hmin_t ⊢; omega
        have hR_sing : ∀ i ∈ E', R.rk {i} = Q.rk {i} - max 0 (j.1 - (Q.maxCoord t - d i)) :=
          fun i hi ↦ by
            rw [Q.eraseSlice_rk_of_subset ht _ (Finset.singleton_subset_iff.mpr hi)]
            dsimp [d]; omega
        dsimp [bivExp]
        rw [hRsub, hR_tot, Finset.sum_congr rfl hR_sing, Finset.sum_sub_distrib]
        dsimp [M']; ring
      have hsum_eq : ∑ j ∈ (Finset.Ioo (Q.minCoord t) (Q.maxCoord t)).attach,
          (Q.eraseSlice ht (Q.mem_coordRange_of_mem_Ioo j.2)).tuttePoly.coeff
              (bivExp (p + 1) 0) =
            ∑ j ∈ Finset.Ioo (Q.minCoord t) (Q.maxCoord t),
              (M' + (j - Q.minCoord t) - ∑ i ∈ E', max 0 (j - (Q.maxCoord t - d i))) := by
        rw [Finset.sum_congr rfl fun j _ ↦ hslice_term j]
        exact Finset.sum_attach (Finset.Ioo (Q.minCoord t) (Q.maxCoord t))
          (fun x ↦ M' + (x - Q.minCoord t) - ∑ i ∈ E', max 0 (x - (Q.maxCoord t - d i)))
      rw [hsum_eq, Finset.sum_sub_distrib, sum_Ioo_linear hlt M', Finset.sum_comm]
      have hmax_sum : ∑ i ∈ E', ∑ j ∈ Finset.Ioo (Q.minCoord t) (Q.maxCoord t),
          max 0 (j - (Q.maxCoord t - d i)) = ∑ i ∈ E', Ring.choose (d i) 2 :=
        Finset.sum_congr rfl fun i hi ↦ sum_Ioo_max_sub (hd_nonneg hi) (hd_le_rt hi)
      rw [hmax_sum]
      change codimTwoPhi (Q.delete {t}) +
          (Ring.choose (M' + rt) 2 - Ring.choose (M' + 1) 2 -
            ∑ i ∈ E', Ring.choose (d i) 2) = codimTwoPhi Q
      linarith

/-- **Codimension-`2` Pure `[x^0 y^{|E| - 2}]`-Coefficient Formula**: for `2 ≤ P.E.card`,
`[x^0 y^{|E| - 2}] 𝒯_P(x, y)` is given by negation duality over `P.E` and `P.E.powersetCard 2`. -/
theorem coeff_tuttePoly_zero_card_sub_two [DecidableEq α] {P : BasePolymatroid α}
    (hcard : 2 ≤ P.E.card) :
    P.tuttePoly.coeff (Finsupp.equivFunOnFinite.symm ![0, P.E.card - 2]) =
      Ring.choose
          ((∑ e ∈ P.E, P.rk (P.E \ {e})) - ((P.E.card : ℤ) - 1) * P.rk P.E + 1 -
            (P.E.card : ℤ)) 2 -
        ∑ S ∈ P.E.powersetCard 2,
          Ring.choose ((∑ e ∈ S, P.rk (P.E \ {e})) - P.rk (P.E \ S) - P.rk P.E) 2 := by
  have hcard_neg : 2 ≤ (-P).E.card := by simpa using hcard
  rw [P.coeff_neg_tuttePoly_swap 0 (P.E.card - 2)]
  have h := (-P).coeff_tuttePoly_card_sub_two_zero hcard_neg
  simp only [neg_E, neg_rk, Finset.sdiff_self, P.rk_empty, zero_sub] at h
  rw [h]
  congr 1
  · congr 1; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hScard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    congr 1; rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul]; ring

private lemma coeff_aeval_X_one_eq_sum {f : MvPolynomial (Fin 2) ℤ} {N m : ℕ}
    (hdeg : f.totalDegree ≤ N) :
    (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] f).coeff m =
      ∑ s ∈ Finset.range (N - m + 1), f.coeff (bivExp m s) := by
  classical
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f]
  rw [map_sum, Polynomial.finsetSum_coeff]
  have hmon : ∀ d : Fin 2 →₀ ℕ,
      (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)]
          (MvPolynomial.monomial d (f.coeff d))).coeff m =
        if d 0 = m then f.coeff d else 0 := fun d ↦ by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_pow, mul_one, ← Polynomial.C_eq_algebraMap, Polynomial.coeff_C_mul_X_pow]
    by_cases h : d 0 = m
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hmon, ← Finset.sum_filter]
  let T : Finset (Fin 2 →₀ ℕ) := (Finset.range (N - m + 1)).image (bivExp m)
  have hinj : Set.InjOn (bivExp m) (Finset.range (N - m + 1) : Set ℕ) := fun s₁ _ s₂ _ hEq ↦ by
    have h := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) hEq
    rwa [bivExp_apply_one, bivExp_apply_one] at h
  rw [← Finset.sum_image hinj]
  refine Finset.sum_subset (fun d hd ↦ ?_) (fun d hdT hdF ↦ ?_)
  · obtain ⟨hd_supp, hd0⟩ := Finset.mem_filter.mp hd
    have hle : d 0 + d 1 ≤ N := by
      have h1 : d.sum (fun _ k ↦ k) ≤ f.totalDegree :=
        Finset.le_sup (f := fun x : Fin 2 →₀ ℕ ↦ x.sum fun _ e ↦ e) hd_supp
      rw [finsSum_fin_two] at h1
      exact h1.trans hdeg
    refine Finset.mem_image.mpr ⟨d 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [← hd0, bivExp_eq_of_apply]
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hdT
    by_contra hne
    exact hdF (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hne, bivExp_apply_zero m s⟩)

/-- **Codimension-`2` Specialization `[x^{|E| - 2}] 𝒯_P(x, 1)`**: for `2 ≤ P.E.card`,
`[x^{|E| - 2}] 𝒯_P(x, 1)` equals
`\binom{∑_{e ∈ E} f({e}) - f(E) + 1}{2} - ∑_{|S| = 2} \binom{(∑_{e ∈ S} f({e})) - f(S) + 1}{2}`. -/
theorem coeff_aeval_X_one_tuttePoly_card_sub_two {P : BasePolymatroid α}
    (hcard : 2 ≤ P.E.card) :
    (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] P.tuttePoly).coeff (P.E.card - 2) =
      Ring.choose ((∑ e ∈ P.E, P.rk {e}) - P.rk P.E + 1) 2 -
        ∑ S ∈ P.E.powersetCard 2, Ring.choose ((∑ e ∈ S, P.rk {e}) - P.rk S + 1) 2 := by
  have hrange : P.E.card - (P.E.card - 2) + 1 = 3 := by omega
  rw [coeff_aeval_X_one_eq_sum P.totalDegree_tuttePoly_le, hrange, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have ht0 := P.coeff_tuttePoly_card_sub_two_zero hcard
  have ht1 := P.coeff_tuttePoly_subTop (k := 2) (by omega) hcard
  have ht2 := P.coeff_tuttePoly_of_add_eq_card (r := P.E.card - 2) (s := 2) (by omega)
  have hsymm : (P.E.card.choose (P.E.card - 2) : ℤ) = (P.E.card.choose 2 : ℤ) :=
    congrArg Nat.cast (Nat.choose_symm hcard)
  dsimp only [Nat.reduceSub] at ht1
  dsimp [bivExp]
  rw [ht0, ht1, ht2, hsymm, sum_powersetCard_one, Nat.choose_one_right]
  set S₁ : ℤ := (∑ e ∈ P.E, P.rk {e}) - P.rk P.E
  have hpair_rk : ∑ S ∈ P.E.powersetCard 2, P.rk S =
      ((P.E.card : ℤ) - 1) * (∑ e ∈ P.E, P.rk {e}) -
        ∑ S ∈ P.E.powersetCard 2, ((∑ e ∈ S, P.rk {e}) - P.rk S) := by
    have hcongr : ∑ S ∈ P.E.powersetCard 2, P.rk S =
        ∑ S ∈ P.E.powersetCard 2, ((∑ e ∈ S, P.rk {e}) - ((∑ e ∈ S, P.rk {e}) - P.rk S)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcongr, Finset.sum_sub_distrib, sum_powersetCard_two_sum,
      Nat.cast_sub (by omega : 1 ≤ P.E.card), Nat.cast_one]
  rw [hpair_rk]
  have hbin_shift :
      Ring.choose (S₁ + 1 - (P.E.card : ℤ)) 2 + (P.E.card : ℤ) * S₁ - (P.E.card.choose 2 : ℤ) =
        Ring.choose (S₁ + 1) 2 := by
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    have h1 := two_mul_choose_two (S₁ + 1 - (P.E.card : ℤ))
    have h2 := two_mul_choose_two (S₁ + 1)
    have h3 := two_mul_choose_two (P.E.card : ℤ)
    rw [Ring.choose_natCast] at h3
    linarith [show (S₁ + 1 - (P.E.card : ℤ)) * (S₁ + 1 - (P.E.card : ℤ) - 1) +
        2 * ((P.E.card : ℤ) * S₁) - (P.E.card : ℤ) * ((P.E.card : ℤ) - 1) =
        (S₁ + 1) * (S₁ + 1 - 1) by ring]
  have hpair_shift :
      (∑ S ∈ P.E.powersetCard 2, Ring.choose ((∑ e ∈ S, P.rk {e}) - P.rk S) 2) +
          (∑ S ∈ P.E.powersetCard 2, ((∑ e ∈ S, P.rk {e}) - P.rk S)) =
        ∑ S ∈ P.E.powersetCard 2, Ring.choose ((∑ e ∈ S, P.rk {e}) - P.rk S + 1) 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ (choose_add_one_two _).symm
  have hlin : (∑ e ∈ P.E, P.rk {e}) + ((P.E.card : ℤ) - 1) * (∑ e ∈ P.E, P.rk {e}) -
      (P.E.card : ℤ) * P.rk P.E = (P.E.card : ℤ) * S₁ := by dsimp [S₁]; ring
  push_cast; linarith

/-- **Quadratic Interior Polynomial Coefficient Formula**: unconditionally for every base
polymatroid `P`, `[x^2] I_P(x)` equals
`\binom{∑_{e ∈ E} f({e}) - f(E) + 1}{2} - ∑_{|S| = 2} \binom{(∑_{e ∈ S} f({e})) - f(S) + 1}{2}`. -/
theorem coeff_two_interiorPoly (P : BasePolymatroid α) :
    P.interiorPoly.coeff 2 =
      Ring.choose ((∑ e ∈ P.E, P.rk {e}) - P.rk P.E + 1) 2 -
        ∑ S ∈ P.E.powersetCard 2, Ring.choose ((∑ e ∈ S, P.rk {e}) - P.rk S + 1) 2 := by
  by_cases hcard : 2 ≤ P.E.card
  · rw [← P.coeff_aeval_X_one_tuttePoly hcard, P.coeff_aeval_X_one_tuttePoly_card_sub_two hcard]
  · have hle1 : P.E.card ≤ 1 := by omega
    have hlhs : P.interiorPoly.coeff 2 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (P.natDegree_interiorPoly_le.trans_lt (by omega))
    have hpow : P.E.powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    have hchoose1 : Ring.choose (1 : ℤ) 2 = 0 := by
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Ring.choose_natCast]; rfl
    have hS1 : (∑ e ∈ P.E, P.rk {e}) - P.rk P.E + 1 = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, P.rk_empty]; ring
      · obtain ⟨t, htE⟩ := Finset.card_eq_one.mp h1; rw [htE, Finset.sum_singleton]; ring
    rw [hlhs, hpow, Finset.sum_empty, hS1, hchoose1, sub_zero]

/-- **Quadratic Exterior Polynomial Coefficient Formula**: unconditionally for every base
polymatroid `P`, `[y^2] X_P(y)` equals `\binom{∑_{e ∈ E} f(E \ {e}) - (|E| - 1) f(E) + 1}{2}` minus
`∑_{|S| = 2} \binom{(∑_{e ∈ S} f(E \ {e})) - f(E \ S) - f(E) + 1}{2}`. -/
theorem coeff_two_exteriorPoly [DecidableEq α] (P : BasePolymatroid α) :
    P.exteriorPoly.coeff 2 =
      Ring.choose ((∑ e ∈ P.E, P.rk (P.E \ {e})) - ((P.E.card : ℤ) - 1) * P.rk P.E + 1) 2 -
        ∑ S ∈ P.E.powersetCard 2,
          Ring.choose ((∑ e ∈ S, P.rk (P.E \ {e})) - P.rk (P.E \ S) - P.rk P.E + 1) 2 := by
  have hneg := (-P).coeff_two_interiorPoly
  rw [P.neg_interiorPoly] at hneg
  simp only [neg_E, neg_rk, Finset.sdiff_self, P.rk_empty, zero_sub] at hneg
  rw [hneg]; congr 1
  · congr 1; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hScard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    congr 1; rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul]; ring

/-- **Codimension-`2` Specialization `[y^{|E| - 2}] 𝒯_P(1, y)`**: for `2 ≤ P.E.card`,
`[y^{|E| - 2}] 𝒯_P(1, y)` coincides with `[y^2] X_P(y)` and equals its generalized binomial
expansion over `P.E` and `P.E.powersetCard 2`. -/
theorem coeff_aeval_one_X_tuttePoly_card_sub_two [DecidableEq α] {P : BasePolymatroid α}
    (hcard : 2 ≤ P.E.card) :
    (MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] P.tuttePoly).coeff (P.E.card - 2) =
      Ring.choose
          ((∑ e ∈ P.E, P.rk (P.E \ {e})) - ((P.E.card : ℤ) - 1) * P.rk P.E + 1) 2 -
        ∑ S ∈ P.E.powersetCard 2,
          Ring.choose ((∑ e ∈ S, P.rk (P.E \ {e})) - P.rk (P.E \ S) - P.rk P.E + 1) 2 := by
  rw [P.coeff_aeval_one_X_tuttePoly hcard, P.coeff_two_exteriorPoly]

/-! ### 5. Sign and Asymmetry Witnesses -/

/-- Witness on any nontrivial ground universe showing that the codimension-`2` pure coefficient
`[x^{|E| - 2} y^0] 𝒯_P(x, y)` can be strictly negative (`-1 < 0` on `uniformTop {x, y} 2`),
whereas every top-degree coefficient `[x^k y^{|E| - k}] 𝒯_P(x, y)` (`k ≤ |E|`) is strictly
positive. -/
theorem exists_neg_coeff_tuttePoly_card_sub_two_zero [Nontrivial α] :
    ∃ P : BasePolymatroid α, 2 ≤ P.E.card ∧
      P.tuttePoly.coeff (Finsupp.equivFunOnFinite.symm ![P.E.card - 2, 0]) < 0 ∧
      ∀ k ≤ P.E.card,
        0 < P.tuttePoly.coeff (Finsupp.equivFunOnFinite.symm ![k, P.E.card - k]) := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let E : Finset α := {x, y}
  have hEcard : E.card = 2 := Finset.card_pair hxy
  have hd : (0 : ℤ) ≤ 2 := by decide
  let P : BasePolymatroid α := uniformTop E 2 hd
  refine ⟨P, by rw [uniformTop_E, hEcard], ?_, fun k hk ↦ ?_⟩
  · have hcardP : 2 ≤ P.E.card := by rw [uniformTop_E, hEcard]
    rw [P.coeff_tuttePoly_card_sub_two_zero hcardP, uniformTop_E]
    have hpow2 : E.powersetCard 2 = {E} := hEcard ▸ Finset.powersetCard_self E
    have hxE : x ∈ E := Finset.mem_insert_self x {y}
    have hyE : y ∈ E := Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hsumE : ∑ e ∈ E, P.rk {e} = 4 := by
      rw [Finset.sum_pair hxy, uniformTop_rk_singleton hd hxE, uniformTop_rk_singleton hd hyE]; rfl
    have hrkE : P.rk E = 2 := uniformTop_rk_of_exists hd ⟨x, hxE, hxE⟩
    rw [hpow2, Finset.sum_singleton, hsumE, hrkE, hEcard]
    have hc1 : Ring.choose ((4 : ℤ) - 2 + 1 - ((2 : ℕ) : ℤ)) 2 = 0 := by
      rw [show (4 : ℤ) - 2 + 1 - ((2 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) from rfl, Ring.choose_natCast]; rfl
    have hc2 : Ring.choose ((4 : ℤ) - 2) 2 = 1 := by
      rw [show (4 : ℤ) - 2 = ((2 : ℕ) : ℤ) from rfl, Ring.choose_natCast]; rfl
    rw [hc1, hc2]; decide
  · rw [P.coeff_tuttePoly_top hk]; exact Nat.cast_pos.mpr (Nat.choose_pos hk)

/-- Concrete evaluation on `uniformTop Finset.univ 2` over `Fin 3` witnessing strict positivity and
asymmetry between the quadratic interior and exterior coefficients:
`[x^2] I_P(x) = 1` whereas `[y^2] X_P(y) = 3`. -/
theorem uniformTop_fin_three_coeff_two :
    let P := uniformTop (Finset.univ : Finset (Fin 3)) 2 (Int.zero_le_ofNat 2)
    P.interiorPoly.coeff 2 = 1 ∧ P.exteriorPoly.coeff 2 = 3 ∧
      P.interiorPoly.coeff 2 ≠ P.exteriorPoly.coeff 2 := by
  intro P
  have hd : (0 : ℤ) ≤ 2 := Int.zero_le_ofNat 2
  have hrk_compl1 : ∀ e : Fin 3, P.rk (Finset.univ \ {e}) = 2 := fun e ↦ by
    have hpos : 0 < (Finset.univ \ {e} : Finset (Fin 3)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
        Finset.card_singleton]; decide
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact uniformTop_rk_of_exists hd ⟨u, Finset.mem_univ u, hu⟩
  have hsum_sing : ∑ e : Fin 3, P.rk {e} = 6 := by
    rw [Finset.sum_congr rfl fun e he ↦ uniformTop_rk_singleton hd he, Finset.sum_const,
      Finset.card_fin]; rfl
  have hrk_univ : P.rk Finset.univ = 2 :=
    uniformTop_rk_of_exists hd ⟨0, Finset.mem_univ 0, Finset.mem_univ 0⟩
  have hint : P.interiorPoly.coeff 2 = 1 := by
    rw [P.coeff_two_interiorPoly, uniformTop_E, hsum_sing, hrk_univ]
    have hpair : ∀ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
        Ring.choose ((∑ e ∈ S, P.rk {e}) - P.rk S + 1) 2 = 3 := fun S hS ↦ by
      have hScard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hrkS : P.rk S = 2 := uniformTop_rk_of_exists hd ⟨u, Finset.mem_univ u, hu⟩
      have hsumS : ∑ e ∈ S, P.rk {e} = 4 := by
        rw [Finset.sum_congr rfl fun e _ ↦ uniformTop_rk_singleton hd (Finset.mem_univ e),
          Finset.sum_const, hScard]; rfl
      rw [hsumS, hrkS, show (4 : ℤ) - 2 + 1 = ((3 : ℕ) : ℤ) by norm_num, Ring.choose_natCast]; rfl
    have hc5 : Ring.choose ((6 : ℤ) - 2 + 1) 2 = 10 := by
      rw [show (6 : ℤ) - 2 + 1 = ((5 : ℕ) : ℤ) by norm_num, Ring.choose_natCast]; rfl
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
      hc5]; decide
  have hext : P.exteriorPoly.coeff 2 = 3 := by
    rw [P.coeff_two_exteriorPoly, uniformTop_E, hrk_univ, Finset.card_fin]
    have hsum_compl1 : ∑ e : Fin 3, P.rk (Finset.univ \ {e}) = 6 := by
      rw [Finset.sum_congr rfl fun e _ ↦ hrk_compl1 e, Finset.sum_const, Finset.card_fin]; rfl
    have hpair : ∀ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
        Ring.choose ((∑ e ∈ S, P.rk (Finset.univ \ {e})) - P.rk (Finset.univ \ S) - 2 + 1) 2 = 0 :=
      fun S hS ↦ by
        obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
        have hsumS : ∑ e ∈ S, P.rk (Finset.univ \ {e}) = 4 := by
          rw [Finset.sum_congr rfl fun e _ ↦ hrk_compl1 e, Finset.sum_const, hScard]; rfl
        have hcompl_card : (Finset.univ \ S).card = 1 := by
          rw [Finset.card_sdiff_of_subset hSsub, Finset.card_fin, hScard]
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S).card)
        rw [hsumS, uniformTop_rk_of_exists hd ⟨u, Finset.mem_univ u, hu⟩,
          show (4 : ℤ) - 2 - 2 + 1 = ((1 : ℕ) : ℤ) by norm_num, Ring.choose_natCast]; rfl
    have hc3 : Ring.choose ((6 : ℤ) - (((3 : ℕ) : ℤ) - 1) * 2 + 1) 2 = 3 := by
      rw [show (6 : ℤ) - (((3 : ℕ) : ℤ) - 1) * 2 + 1 = ((3 : ℕ) : ℤ) by norm_num,
        Ring.choose_natCast]; rfl
    rw [hsum_compl1, Finset.sum_congr rfl hpair, Finset.sum_const_zero, sub_zero, hc3]
  exact ⟨hint, hext, by rw [hint, hext]; decide⟩

end ExtremalCoefficients

end BasePolymatroid
