module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

import Mathlib.Algebra.MvPolynomial.Coeff
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary

/-!
# Signed Vandermonde Polynomials and Universal Recurrence

This module defines the signed Vandermonde polynomial `MvPolynomial.signedVandermonde R k α` in
`k` variables over a commutative ring `R`, establishes its basic algebraic, functorial, evaluation,
and homogeneity API, and proves the polynomial identity and coefficient vanishing lemmas leading
to the universal coefficient recurrence for `signedVandermonde ℤ k α * (∑ i : Fin k, X i) ^ r`.

## Main declarations

- `MvPolynomial.signedVandermonde`: the mixed ordinary-and-even signed Vandermonde polynomial
  `(∏_{0 ≤ i < j < k} (X j - X i)) * (∏_{0 ≤ i < j < k, α ≤ j} (X j + X i))`.
- `MvPolynomial.signedVandermonde_def`, `MvPolynomial.map_signedVandermonde`,
  `MvPolynomial.eval_signedVandermonde`,
  `MvPolynomial.signedVandermonde_eq_prod_lt_mul_prod_sq_sub_sq`: defining equation, ring-map
  commutation, evaluation formula, and difference-of-squares factorization.
- `MvPolynomial.isHomogeneous_signedVandermonde`: homogeneity of degree
  `k * (k - 1) - α * (α - 1) / 2` for `α ≤ k`.
- `MvPolynomial.signedVandermonde_universal_recurrence`: coefficient recurrence relating
  `signedVandermonde ℤ k α * (∑ i, X i) ^ r` to `(α + 1)` and decremented tuples.
-/

@[expose] public section

namespace MvPolynomial

open Finset

/-! ### Signed Vandermonde polynomial and basic API -/

/-- The signed Vandermonde polynomial `V_{k, α}` in `k` variables over a commutative ring `R`,
defined as the product of `(X j - X i)` over `0 ≤ i < j < k` and `(X j + X i)` over
`0 ≤ i < j < k` with `α ≤ j`. -/
noncomputable def signedVandermonde (R : Type*) [CommRing R] (k α : ℕ) :
    MvPolynomial (Fin k) R :=
  (∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2),
    (X p.2 - X p.1)) *
  (∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ α ≤ p.2.1),
    (X p.2 + X p.1))

lemma signedVandermonde_def (R : Type*) [CommRing R] (k α : ℕ) :
    signedVandermonde R k α =
      (∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2),
        (X p.2 - X p.1)) *
      (∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ α ≤ p.2.1),
        (X p.2 + X p.1)) :=
  rfl

@[simp]
lemma map_signedVandermonde {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k α : ℕ) :
    map φ (signedVandermonde R k α) = signedVandermonde S k α := by
  simp [signedVandermonde_def, map_prod]

@[simp]
lemma eval_signedVandermonde {R : Type*} [CommRing R] {k α : ℕ} (x : Fin k → R) :
    eval x (signedVandermonde R k α) =
      (∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2),
        (x p.2 - x p.1)) *
      (∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ α ≤ p.2.1),
        (x p.2 + x p.1)) := by
  simp [signedVandermonde_def, map_prod]

/-- Factorization of `signedVandermonde R k α` into ordinary differences `(X j - X i)` for
`j < α` and differences of squares `(X j ^ 2 - X i ^ 2)` for `α ≤ j`. -/
lemma signedVandermonde_eq_prod_lt_mul_prod_sq_sub_sq (R : Type*) [CommRing R] (k α : ℕ) :
    signedVandermonde R k α =
      (∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ p.2.1 < α),
        (X p.2 - X p.1)) *
      (∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ α ≤ p.2.1),
        (X p.2 ^ 2 - X p.1 ^ 2)) := by
  rw [signedVandermonde_def]
  have hsplit := (Finset.prod_filter_mul_prod_filter_not
    ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2))
    (fun p ↦ p.2.1 < α) (fun p ↦ (X p.2 - X p.1 : MvPolynomial (Fin k) R))).symm
  have hs1 : ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2)).filter
      (fun p ↦ p.2.1 < α) =
      (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ p.2.1 < α) := by
    ext p; simp
  have hs2 : ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2)).filter
      (fun p ↦ ¬ p.2.1 < α) =
      (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ α ≤ p.2.1) := by
    ext p; simp
  rw [hs1, hs2] at hsplit
  rw [hsplit, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by ring)

private lemma nat_two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m - 1), by rw [← two_mul, mul_assoc]⟩
  · refine ⟨(2 * m + 1) * m, ?_⟩; simp; ring

private lemma card_filter_lt_fin (k : ℕ) :
    #((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2)) = k * (k - 1) / 2 := by
  have hbij :
      #((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2)) =
        ∑ j : Fin k, #(Finset.Iio j) := by
    rw [← Finset.card_sigma]
    refine Finset.card_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ (p.2, p.1))
      (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Iio,
        Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Iio,
        Finset.mem_univ, true_and] at hp ⊢
      exact hp
  rw [hbij]
  simp_rw [Fin.card_Iio, Fin.sum_univ_eq_sum_range (f := fun j : ℕ ↦ j), Finset.sum_range_id]

private lemma card_filter_lt_and_le_fin {k α : ℕ} (hα : α ≤ k) :
    #((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ α ≤ p.2.1)) =
      k * (k - 1) / 2 - α * (α - 1) / 2 := by
  have hpart := (Finset.card_filter_add_card_filter_not (s :=
    (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2))
    (p := fun p ↦ p.2.1 < α)).symm
  have hs1 : ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2)).filter
      (fun p ↦ p.2.1 < α) =
      (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ p.2.1 < α) := by
    ext p; simp
  have hs2 : ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2)).filter
      (fun p ↦ ¬ p.2.1 < α) =
      (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ α ≤ p.2.1) := by
    ext p; simp
  rw [hs1, hs2, card_filter_lt_fin] at hpart
  have hlt :
      #((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ p.2.1 < α)) =
        α * (α - 1) / 2 := by
    rw [← card_filter_lt_fin α]
    symm
    refine Finset.card_bij (fun p _ ↦ (Fin.castLE hα p.1, Fin.castLE hα p.2))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp ⊢
      exact ⟨hp, p.2.isLt⟩
    · exact Prod.ext (Fin.castLE_injective hα (Prod.ext_iff.mp h).1)
        (Fin.castLE_injective hα (Prod.ext_iff.mp h).2)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hq
      exact ⟨(⟨q.1.1, lt_trans hq.1 hq.2⟩, ⟨q.2.1, hq.2⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1⟩, by ext <;> rfl⟩
  omega

/-- For `α ≤ k`, `signedVandermonde R k α` is homogeneous of degree
`k * (k - 1) - α * (α - 1) / 2`. -/
theorem isHomogeneous_signedVandermonde {R : Type*} [CommRing R] {k α : ℕ} (hα : α ≤ k) :
    (signedVandermonde R k α).IsHomogeneous (k * (k - 1) - α * (α - 1) / 2) := by
  rw [signedVandermonde_def]
  have h1 := IsHomogeneous.prod
    ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2))
    (fun p ↦ (X p.2 - X p.1 : MvPolynomial (Fin k) R)) (fun _ ↦ 1)
    (fun p _ ↦ (isHomogeneous_X R p.2).sub (isHomogeneous_X R p.1))
  rw [Finset.sum_const, smul_eq_mul, mul_one, card_filter_lt_fin k] at h1
  have h2 := IsHomogeneous.prod
    ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ α ≤ p.2.1))
    (fun p ↦ (X p.2 + X p.1 : MvPolynomial (Fin k) R)) (fun _ ↦ 1)
    (fun p _ ↦ (isHomogeneous_X R p.2).add (isHomogeneous_X R p.1))
  rw [Finset.sum_const, smul_eq_mul, mul_one, card_filter_lt_and_le_fin hα] at h2
  have h2k := Nat.mul_div_cancel' (nat_two_dvd_mul_pred k)
  have hle : α * (α - 1) / 2 ≤ k * (k - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hα (Nat.sub_le_sub_right hα 1))
  have heq : k * (k - 1) / 2 + (k * (k - 1) / 2 - α * (α - 1) / 2) =
      k * (k - 1) - α * (α - 1) / 2 := by omega
  exact heq ▸ h1.mul h2

/-! ### Antisymmetry and step-up recurrence -/

private lemma prod_filter_lt_eq_prod_Ioi {R : Type*} [CommRing R] (k : ℕ)
    (f : Fin k → Fin k → R) :
    (∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2), f p.1 p.2) =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, f i j := by
  rw [← Finset.prod_sigma Finset.univ Finset.Ioi (fun p ↦ f p.1 p.2)]
  refine Finset.prod_nbij' (fun p ↦ ⟨p.1, p.2⟩) (fun p ↦ (p.1, p.2))
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rw [Finset.mem_filter] at hp
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hp.2⟩
  · rw [Finset.mem_sigma] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mp hp.2⟩

private lemma rename_perm_signedVandermonde {R : Type*} [CommRing R] {k α : ℕ}
    (σ : Equiv.Perm (Fin k)) (hσ : ∀ i : Fin k, α ≤ (σ i).1 ↔ α ≤ i.1) :
    rename σ (signedVandermonde R k α) = σ.sign • signedVandermonde R k α := by
  rw [signedVandermonde_def, map_mul, map_prod, map_prod]
  have h1 :
      (∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2),
          rename σ (X p.2 - X p.1 : MvPolynomial (Fin k) R)) =
        σ.sign • ∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2),
          (X p.2 - X p.1 : MvPolynomial (Fin k) R) := by
    simp_rw [map_sub, rename_X]
    rw [prod_filter_lt_eq_prod_Ioi k (fun i j ↦ (X (σ j) - X (σ i) : MvPolynomial (Fin k) R)),
      prod_filter_lt_eq_prod_Ioi k (fun i j ↦ (X j - X i : MvPolynomial (Fin k) R))]
    have hperm := Equiv.Perm.prod_Ioi_comp_eq_sign_mul_prod
      (R := MvPolynomial (Fin k) R) σ (f := fun i j ↦ X j - X i) (fun i j ↦ by ring)
    rw [hperm, Units.smul_def, zsmul_eq_mul]
  have h2 :
      (∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ α ≤ p.2.1),
          rename σ (X p.2 + X p.1 : MvPolynomial (Fin k) R)) =
        ∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ α ≤ p.2.1),
          (X p.2 + X p.1 : MvPolynomial (Fin k) R) := by
    simp_rw [map_add, rename_X]
    refine Finset.prod_nbij'
      (fun p ↦ (σ p.1 ⊓ σ p.2, σ p.1 ⊔ σ p.2))
      (fun p ↦ (σ.symm p.1 ⊓ σ.symm p.2, σ.symm p.1 ⊔ σ.symm p.2))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨inf_le_sup.lt_of_ne (by simp [hp.1.ne]),
        le_trans ((hσ p.2).mpr hp.2) (Fin.le_def.mp le_sup_right)⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hsym : ∀ i : Fin k, α ≤ (σ.symm i).1 ↔ α ≤ i.1 := fun i ↦ by
        simpa using (hσ (σ.symm i)).symm
      exact ⟨inf_le_sup.lt_of_ne (by simp [hp.1.ne]),
        le_trans ((hsym p.2).mpr hp.2) (Fin.le_def.mp le_sup_right)⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases le_total (σ p.1) (σ p.2) with hle | hle
      · simp [inf_eq_left.mpr hle, sup_eq_right.mpr hle, hp.1.le]
      · simp [inf_eq_right.mpr hle, sup_eq_left.mpr hle, hp.1.le]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases le_total (σ.symm p.1) (σ.symm p.2) with hle | hle
      · simp [inf_eq_left.mpr hle, sup_eq_right.mpr hle, hp.1.le]
      · simp [inf_eq_right.mpr hle, sup_eq_left.mpr hle, hp.1.le]
    · intro p _
      rcases le_total (σ p.1) (σ p.2) with hle | hle
      · simp [inf_eq_left.mpr hle, sup_eq_right.mpr hle]
      · simp [inf_eq_right.mpr hle, sup_eq_left.mpr hle, add_comm]
  rw [h1, h2, smul_mul_assoc]

private lemma rename_swap_signedVandermonde_neg {R : Type*} [CommRing R] {k α : ℕ}
    {u v : Fin k} (huv : u ≠ v) (hα : (u.1 < α ∧ v.1 < α) ∨ (α ≤ u.1 ∧ α ≤ v.1)) :
    rename (Equiv.swap u v) (signedVandermonde R k α) = -signedVandermonde R k α := by
  have hσ : ∀ i : Fin k, α ≤ (Equiv.swap u v i).1 ↔ α ≤ i.1 := by
    intro i
    by_cases hiu : i = u
    · subst hiu; simp only [Equiv.swap_apply_left]; rcases hα with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · by_cases hiv : i = v
      · subst hiv; simp only [Equiv.swap_apply_right]; rcases hα with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · simp [Equiv.swap_apply_of_ne_of_ne hiu hiv]
  rw [rename_perm_signedVandermonde (Equiv.swap u v) hσ, Equiv.Perm.sign_swap huv,
    Units.neg_smul, one_smul]

lemma rename_sum_X {R : Type*} [CommRing R] {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    rename σ (∑ i : Fin k, X i : MvPolynomial (Fin k) R) = ∑ i : Fin k, X i := by
  rw [map_sum]
  simp_rw [rename_X]
  exact Equiv.sum_comp σ (X : Fin k → MvPolynomial (Fin k) R)

private lemma coeff_eq_zero_of_rename_swap_neg {k : ℕ} {Q : MvPolynomial (Fin k) ℤ}
    {u v : Fin k} {t : Fin k →₀ ℕ} (hQ : rename (Equiv.swap u v) Q = -Q) (ht : t u = t v) :
    Q.coeff t = 0 := by
  have hmap : t.mapDomain (Equiv.swap u v) = t := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    by_cases hiu : i = u
    · subst hiu; simpa using ht.symm
    · by_cases hiv : i = v
      · subst hiv; simpa using ht
      · simp [Equiv.swap_apply_of_ne_of_ne hiu hiv]
  have h1 : Q.coeff t = (rename (Equiv.swap u v) Q).coeff (t.mapDomain (Equiv.swap u v)) :=
    (coeff_rename_mapDomain _ (Equiv.swap u v).injective Q t).symm
  rw [hmap, hQ, coeff_neg] at h1
  omega

/-- If `P` is invariant under swapping coordinates `u ≠ v` lying on the same side of `α`
and `t u = t v`, then `(signedVandermonde ℤ k α * P).coeff t = 0`. -/
lemma coeff_signedVandermonde_mul_eq_zero_of_eq {k α : ℕ} {u v : Fin k}
    (huv : u ≠ v) (hα : (u.1 < α ∧ v.1 < α) ∨ (α ≤ u.1 ∧ α ≤ v.1))
    {P : MvPolynomial (Fin k) ℤ} (hP : rename (Equiv.swap u v) P = P)
    {t : Fin k →₀ ℕ} (ht : t u = t v) :
    (signedVandermonde ℤ k α * P).coeff t = 0 := by
  refine coeff_eq_zero_of_rename_swap_neg ?_ ht
  rw [map_mul, rename_swap_signedVandermonde_neg huv hα, hP, neg_mul]

private lemma signedVandermonde_zero_right (R : Type*) [CommRing R] (k : ℕ) :
    signedVandermonde R k 0 = signedVandermonde R k 1 := by
  rw [signedVandermonde_def, signedVandermonde_def]
  congr 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, and_true]
  exact ⟨fun h ↦ ⟨h, Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h)⟩, fun h ↦ h.1⟩

private lemma signedVandermonde_step_up (R : Type*) [CommRing R] {k α : ℕ} (hα : α < k) :
    signedVandermonde R k α =
      signedVandermonde R k (α + 1) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < α), (X ⟨α, hα⟩ + X i) := by
  rw [signedVandermonde_def, signedVandermonde_def, mul_assoc]
  congr 1
  have hsplit := (Finset.prod_filter_mul_prod_filter_not
    ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ α ≤ p.2.1))
    (fun p ↦ p.2.1 = α) (fun p ↦ (X p.2 + X p.1 : MvPolynomial (Fin k) R))).symm
  have hs1 : ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ α ≤ p.2.1)).filter
      (fun p ↦ p.2.1 = α) =
      (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ p.2.1 = α) := by
    ext p; simp; omega
  have hs2 : ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ α ≤ p.2.1)).filter
      (fun p ↦ ¬ p.2.1 = α) =
      (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ α + 1 ≤ p.2.1) := by
    ext p; simp; omega
  rw [hs1, hs2] at hsplit
  rw [hsplit, mul_comm]
  congr 1
  refine Finset.prod_nbij' (fun p ↦ p.1) (fun i ↦ (i, ⟨α, hα⟩)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp ⊢
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi ⊢
    exact ⟨hi, trivial⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    ext <;> simp [hp.2]
  · intro _ _; rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [show p.2 = ⟨α, hα⟩ from Fin.ext hp.2]

private lemma prod_add_eq_sum_esymm_aux {A : Type*} [CommRing A] (α : ℕ) (y : A) (f : Fin α → A) :
    (∏ i : Fin α, (y + f i)) =
      ∑ j ∈ Finset.range (α + 1),
        (∑ s ∈ (Finset.univ : Finset (Fin α)).powersetCard j, ∏ i ∈ s, f i) * y ^ (α - j) := by
  simp_rw [add_comm y]
  rw [Finset.prod_add]
  have hmap : ∀ s ∈ (Finset.univ : Finset (Fin α)).powerset, #s ∈ Finset.range (α + 1) :=
    fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  have hfilt : (Finset.univ : Finset (Fin α)).powerset.filter (fun s ↦ #s = j) =
      (Finset.univ : Finset (Fin α)).powersetCard j := by
    ext s; simp [Finset.mem_powersetCard]
  rw [hfilt]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_sub : s ⊆ Finset.univ := Finset.subset_univ s
  rw [Finset.prod_const, Finset.card_sdiff_of_subset hs_sub, Finset.card_univ, Fintype.card_fin,
    (Finset.mem_powersetCard.mp hs).2]

private lemma prod_sub_X_eq_sum_esymm (α : ℕ) (y : MvPolynomial (Fin α) ℤ) :
    (∏ i : Fin α, (y - X i)) =
      ∑ j ∈ Finset.range (α + 1), (-1 : ℤ) ^ j • (esymm (Fin α) ℤ j * y ^ (α - j)) := by
  simp_rw [sub_eq_add_neg]
  rw [prod_add_eq_sum_esymm_aux]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [esymm, ← smul_mul_assoc, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hs).2, zsmul_eq_mul]
  push_cast
  rfl

/-- Diagonal equality `signedVandermonde ℤ α α = TauCeti.alternant (Fin α) ℤ Fin.val`. -/
lemma signedVandermonde_self_eq_alternant (α : ℕ) :
    signedVandermonde ℤ α α = TauCeti.alternant (Fin α) ℤ Fin.val := by
  rw [signedVandermonde_def]
  have hempty :
      (Finset.univ : Finset (Fin α × Fin α)).filter (fun p ↦ p.1 < p.2 ∧ α ≤ p.2.1) = ∅ := by
    ext p; simp [not_le.mpr p.2.isLt]
  rw [hempty, Finset.prod_empty, mul_one,
    prod_filter_lt_eq_prod_Ioi α (fun i j ↦ (X j - X i : MvPolynomial (Fin α) ℤ)),
    TauCeti.alternant_fin_val_eq_vandermonde]

private noncomputable def tailAlternant (α m : ℕ) : MvPolynomial (Fin α) ℤ :=
  TauCeti.alternant (Fin α) ℤ (fun r ↦ if r.1 + 1 < α then r.1 else m)

private lemma tailAlternant_eq_zero_of_lt {α m : ℕ} (hα : 1 ≤ α) (hm : m < α - 1) :
    tailAlternant α m = 0 := by
  refine TauCeti.alternant_eq_zero_of_not_injective fun hinj ↦ ?_
  have heq : (⟨m, by omega⟩ : Fin α) = ⟨α - 1, by omega⟩ := hinj (by simp; omega)
  have hval : m = α - 1 := congrArg Fin.val heq
  omega

private lemma tailAlternant_pred {α : ℕ} (hα : 1 ≤ α) :
    tailAlternant α (α - 1) = signedVandermonde ℤ α α := by
  rw [tailAlternant, signedVandermonde_self_eq_alternant]
  congr 1; ext r; split_ifs <;> omega

private lemma sum_esymm_mul_tailAlternant {α d : ℕ} (hα : 1 ≤ α) (hd : 1 ≤ d) :
    ∑ j ∈ Finset.range (α + 1),
      (-1 : ℤ) ^ j • (esymm (Fin α) ℤ j * tailAlternant α (α - 1 + d - j)) = 0 := by
  let lastIdx : Fin α := ⟨α - 1, by omega⟩
  have htail (m : ℕ) :
      tailAlternant α m = ∑ σ : Equiv.Perm (Fin α), Equiv.Perm.sign σ •
        ((∏ r ∈ Finset.univ.erase lastIdx, (X (σ r) : MvPolynomial (Fin α) ℤ) ^ r.1) *
          (X (σ lastIdx) : MvPolynomial (Fin α) ℤ) ^ m) := by
    rw [tailAlternant, TauCeti.alternant_eq_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastIdx), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hne : r.1 ≠ α - 1 := fun heq ↦ (Finset.mem_erase.mp hr).1 (Fin.ext heq)
      have := r.isLt; simp [show r.1 + 1 < α by omega]
    · have hnot : ¬ (α - 1 + 1 < α) := by omega
      simp [lastIdx, hnot]
  simp_rw [htail, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hterm (j : ℕ) (hj : j ∈ Finset.range (α + 1)) :
      (-1 : ℤ) ^ j • (esymm (Fin α) ℤ j * (Equiv.Perm.sign σ •
        ((∏ r ∈ Finset.univ.erase lastIdx, (X (σ r) : MvPolynomial (Fin α) ℤ) ^ r.1) *
          (X (σ lastIdx) : MvPolynomial (Fin α) ℤ) ^ (α - 1 + d - j)))) =
        Equiv.Perm.sign σ • ((∏ r ∈ Finset.univ.erase lastIdx,
          (X (σ r) : MvPolynomial (Fin α) ℤ) ^ r.1) * X (σ lastIdx) ^ (d - 1) *
            ((-1 : ℤ) ^ j • (esymm (Fin α) ℤ j * X (σ lastIdx) ^ (α - j)))) := by
    have hj_le : j ≤ α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show α - 1 + d - j = (d - 1) + (α - j) by omega, pow_add, mul_smul_comm,
      smul_comm ((-1 : ℤ) ^ j) (Equiv.Perm.sign σ)]
    congr 1; simp only [zsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← Finset.mul_sum, ← prod_sub_X_eq_sum_esymm,
    Finset.prod_eq_zero (Finset.mem_univ (σ lastIdx)) (sub_self _), mul_zero, smul_zero]

private lemma esymm_fin_eq_zero_of_lt {α j : ℕ} (hj : α < j) : esymm (Fin α) ℤ j = 0 := by
  rw [esymm, Finset.powersetCard_eq_empty.mpr (by simpa using hj), Finset.sum_empty]

private lemma sum_esymm_mul_hsymm_eq_zero {α s : ℕ} (hs : 1 ≤ s) :
    ∑ v ∈ Finset.range (s + 1), (-1 : ℤ) ^ v • (esymm (Fin α) ℤ v * hsymm (Fin α) ℤ (s - v)) =
      0 := by
  have hconv := TauCeti.sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin α) ℤ s
  rw [ite_eq_right (by omega)] at hconv
  rw [← hconv]
  refine Finset.sum_nbij' (fun r ↦ s - r) (fun v ↦ s - v)
    (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
    (fun v hv ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hv; omega))
    (fun r hr ↦ by have := Finset.mem_range.mp hr; omega)
    (fun v hv ↦ by have := Finset.mem_range.mp hv; omega)
    (fun r hr ↦ ?_)
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), zsmul_eq_mul]
  push_cast; ring

private lemma signedVandermonde_mul_hsymm_eq_tailAlternant {α : ℕ} (hα : 1 ≤ α) :
    ∀ d : ℕ, signedVandermonde ℤ α α * hsymm (Fin α) ℤ d = tailAlternant α (α - 1 + d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [tailAlternant_pred hα]
    have hmul :
        ∑ j ∈ Finset.range (min α d + 1), (-1 : ℤ) ^ j • (esymm (Fin α) ℤ j *
          (signedVandermonde ℤ α α * hsymm (Fin α) ℤ (d - j))) = 0 := by
      have hcut : ∑ j ∈ Finset.range (min α d + 1),
            (-1 : ℤ) ^ j • (esymm (Fin α) ℤ j * hsymm (Fin α) ℤ (d - j)) = 0 := by
        rw [← sum_esymm_mul_hsymm_eq_zero (α := α) hd]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hjn ↦ ?_
        rw [Finset.mem_range] at hj hjn
        simp [esymm_fin_eq_zero_of_lt (by omega : α < j)]
      have h0 := congrArg (signedVandermonde ℤ α α * ·) hcut
      rw [mul_zero, Finset.mul_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm]; congr 1; ring
    have htail :
        ∑ j ∈ Finset.range (min α d + 1),
          (-1 : ℤ) ^ j • (esymm (Fin α) ℤ j * tailAlternant α (α - 1 + d - j)) = 0 := by
      rw [← sum_esymm_mul_tailAlternant hα hd]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hjn ↦ ?_
      rw [Finset.mem_range] at hj hjn
      rw [tailAlternant_eq_zero_of_lt hα (by omega), mul_zero, smul_zero]
    rw [Finset.sum_range_succ'] at hmul htail
    have hrest :
        (∑ j ∈ Finset.range (min α d), (-1 : ℤ) ^ (j + 1) • (esymm (Fin α) ℤ (j + 1) *
          (signedVandermonde ℤ α α * hsymm (Fin α) ℤ (d - (j + 1))))) =
        ∑ j ∈ Finset.range (min α d), (-1 : ℤ) ^ (j + 1) • (esymm (Fin α) ℤ (j + 1) *
          tailAlternant α (α - 1 + d - (j + 1))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_range.mp hj
      rw [ih (d - (j + 1)) (by omega), show α - 1 + (d - (j + 1)) = α - 1 + d - (j + 1) by omega]
    simp only [pow_zero, one_smul, esymm_zero, one_mul, Nat.sub_zero] at hmul htail
    rw [hrest] at hmul
    linear_combination hmul - htail

private lemma exists_le_of_mem_support_signedVandermonde_mul_hsymm {α d : ℕ} (hα : 1 ≤ α)
    {u : Fin α →₀ ℕ} (hu : u ∈ (signedVandermonde ℤ α α * hsymm (Fin α) ℤ d).support) :
    ∃ i : Fin α, α - 1 + d ≤ u i := by
  rw [signedVandermonde_mul_hsymm_eq_tailAlternant hα d, tailAlternant,
    TauCeti.alternant_eq_sum, mem_support_iff, coeff_sum] at hu
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  let exp : Fin α → ℕ := fun r ↦ if r.1 + 1 < α then r.1 else α - 1 + d
  have hprod : (∏ r : Fin α, (X (σ r) : MvPolynomial (Fin α) ℤ) ^ exp r) =
      monomial (Finsupp.equivFunOnFinite.symm (fun j ↦ exp (σ.symm j))) (1 : ℤ) := by
    have hcomp : ∏ r : Fin α, (X (σ r) : MvPolynomial (Fin α) ℤ) ^ exp r =
        ∏ j : Fin α, (X j : MvPolynomial (Fin α) ℤ) ^ exp (σ.symm j) := by
      rw [← Equiv.prod_comp σ (fun j ↦ (X j : MvPolynomial (Fin α) ℤ) ^ exp (σ.symm j))]
      simp
    rw [hcomp, monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    rfl
  rw [coeff_smul, hprod, coeff_monomial] at hσ
  split_ifs at hσ with heq
  · refine ⟨σ ⟨α - 1, by omega⟩, ?_⟩
    rw [← heq]
    have hnot : ¬ (α - 1 + 1 < α) := by omega
    simp [exp, hnot]
  · simp at hσ

private lemma exists_dvd_signedVandermonde_succ_self {k α : ℕ} (hαk : α < k) :
    ∃ Q : MvPolynomial (Fin k) ℤ,
      signedVandermonde ℤ k (α + 1) =
        rename (Fin.castLE hαk.le) (signedVandermonde ℤ α α) * Q := by
  rw [signedVandermonde_def]
  have hsplit := (Finset.prod_filter_mul_prod_filter_not
    ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2))
    (fun p ↦ p.2.1 < α) (fun p ↦ (X p.2 - X p.1 : MvPolynomial (Fin k) ℤ))).symm
  have hs1 : ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2)).filter
      (fun p ↦ p.2.1 < α) =
      (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ p.2.1 < α) := by
    ext p; simp
  rw [hs1] at hsplit
  have hren :
      (∏ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2 ∧ p.2.1 < α),
          (X p.2 - X p.1 : MvPolynomial (Fin k) ℤ)) =
        rename (Fin.castLE hαk.le) (signedVandermonde ℤ α α) := by
    rw [signedVandermonde_self_eq_alternant, TauCeti.alternant_fin_val_eq_vandermonde,
      ← prod_filter_lt_eq_prod_Ioi α (fun i j ↦ (X j - X i : MvPolynomial (Fin α) ℤ)), map_prod]
    simp_rw [map_sub, rename_X]
    symm
    refine Finset.prod_bij (fun p _ ↦ (Fin.castLE hαk.le p.1, Fin.castLE hαk.le p.2))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp ⊢
      exact ⟨hp, p.2.isLt⟩
    · exact Prod.ext (Fin.castLE_injective hαk.le (Prod.ext_iff.mp h).1)
        (Fin.castLE_injective hαk.le (Prod.ext_iff.mp h).2)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hq
      exact ⟨(⟨q.1.1, lt_trans hq.1 hq.2⟩, ⟨q.2.1, hq.2⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1⟩, by ext <;> rfl⟩
  rw [hsplit, hren, mul_assoc]
  exact ⟨_, rfl⟩

private lemma prod_add_castLE_mul_sum_hsymm_sub_pow {k α : ℕ} (hαk : α < k) :
    let q := k - α
    let iα : Fin k := ⟨α, hαk⟩
    let ι : Fin α → Fin k := Fin.castLE hαk.le
    let e : ℕ → MvPolynomial (Fin k) ℤ := fun j ↦ rename ι (esymm (Fin α) ℤ j)
    let h : ℕ → MvPolynomial (Fin k) ℤ := fun v ↦ rename ι (hsymm (Fin α) ℤ v)
    (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < α), (X iα + X i)) *
        (∑ v ∈ Finset.range (q + 1), (-1 : ℤ) ^ v • (h v * X iα ^ (q - v))) -
        X iα ^ (α + q) =
      ∑ s ∈ Finset.Icc (q + 1) (α + q),
        (-(∑ v ∈ Finset.Icc (q + 1) s, (-1 : ℤ) ^ v • (e (s - v) * h v))) *
          X iα ^ (α + q - s) := by
  intro q iα ι e h
  have hprod_exp :
      (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < α), (X iα + X i : MvPolynomial (Fin k) ℤ)) =
        ∑ j ∈ Finset.range (α + 1), e j * X iα ^ (α - j) := by
    have hbij :
        (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < α),
            (X iα + X i : MvPolynomial (Fin k) ℤ)) =
          ∏ i : Fin α, (X iα + X (ι i)) := by
      symm
      refine Finset.prod_bij (fun i _ ↦ ι i) (fun i _ ↦ by simp [ι])
        (fun _ _ _ _ heq ↦ Fin.castLE_injective hαk.le heq) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      rw [Finset.mem_filter] at hj
      exact ⟨⟨j.1, hj.2⟩, Finset.mem_univ _, by ext; rfl⟩
    rw [hbij, prod_add_eq_sum_esymm_aux]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [e, esymm, map_sum, map_prod, rename_X]
  rw [hprod_exp, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hmap : ∀ p ∈ Finset.range (α + 1) ×ˢ Finset.range (q + 1),
      p.1 + p.2 ∈ Finset.range (α + q + 1) := by
    intro p hp; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hfiber (s : ℕ) (hs : s ∈ Finset.range (α + q + 1)) :
      (∑ p ∈ (Finset.range (α + 1) ×ˢ Finset.range (q + 1)).filter (fun p ↦ p.1 + p.2 = s),
          e p.1 * X iα ^ (α - p.1) * ((-1 : ℤ) ^ p.2 • (h p.2 * X iα ^ (q - p.2)))) =
        (∑ v ∈ Finset.range (min q s + 1), (-1 : ℤ) ^ v • (e (s - v) * h v)) *
          X iα ^ (α + q - s) := by
    rw [Finset.sum_mul]
    have hterm :
        ∀ p ∈ (Finset.range (α + 1) ×ˢ Finset.range (q + 1)).filter (fun p ↦ p.1 + p.2 = s),
          e p.1 * X iα ^ (α - p.1) * ((-1 : ℤ) ^ p.2 • (h p.2 * X iα ^ (q - p.2))) =
            (-1 : ℤ) ^ p.2 • (e p.1 * h p.2) * X iα ^ (α + q - s) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [mul_smul_comm, smul_mul_assoc, ← show (α - p.1) + (q - p.2) = α + q - s by omega, pow_add]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter_of_ne (p := fun v ↦ s - v ≤ α)
      (fun v _ hne ↦ by_contra fun hn ↦ hne (by simp [e, esymm_fin_eq_zero_of_lt (not_le.mp hn)]))]
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_filter, Finset.mem_range]; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂; ext <;> omega
    · intro v hv
      rw [Finset.mem_filter, Finset.mem_range] at hv
      exact ⟨(s - v, v), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
    · intro p hp
      rw [Finset.mem_filter] at hp; rw [show p.1 = s - p.2 by omega]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_range_succ']
  have h0 :
      (∑ v ∈ Finset.range (min q 0 + 1), (-1 : ℤ) ^ v • (e (0 - v) * h v)) * X iα ^ (α + q - 0) =
        X iα ^ (α + q) := by simp [e, h]
  rw [h0, add_sub_cancel_right]
  have hfull (s : ℕ) (hs : 1 ≤ s) :
      ∑ v ∈ Finset.range (s + 1), (-1 : ℤ) ^ v • (e (s - v) * h v) = 0 := by
    have hren := congrArg (rename ι) (sum_esymm_mul_hsymm_eq_zero (α := α) hs)
    rw [map_zero, map_sum] at hren
    have hsmul :
        (∑ v ∈ Finset.range (s + 1), (-1 : ℤ) ^ v • (e (s - v) * h v)) =
          (-1 : ℤ) ^ s • ∑ r ∈ Finset.range (s + 1),
            rename ι ((-1 : ℤ) ^ r • (esymm (Fin α) ℤ r * hsymm (Fin α) ℤ (s - r))) := by
      rw [Finset.smul_sum]
      refine Finset.sum_nbij' (fun v ↦ s - v) (fun r ↦ s - r)
        (fun v hv ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hv; omega))
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
        (fun v hv ↦ by have := Finset.mem_range.mp hv; omega)
        (fun r hr ↦ by have := Finset.mem_range.mp hr; omega)
        (fun v hv ↦ ?_)
      have hvs : v ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      rw [Nat.sub_sub_self hvs, map_zsmul, map_mul, smul_smul, ← pow_add,
        show s + (s - v) = v + 2 * (s - v) by omega, pow_add, pow_mul]
      simp [e, h]
    rw [hsmul, hren, smul_zero]
  have hsplit : Finset.range (α + q) = Finset.Ico 0 q ∪ Finset.Ico q (α + q) := by
    ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 0 q) (Finset.Ico q (α + q)) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    rw [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hlow : (∑ s ∈ Finset.Ico 0 q,
      (∑ v ∈ Finset.range (min q (s + 1) + 1), (-1 : ℤ) ^ v • (e (s + 1 - v) * h v)) *
        X iα ^ (α + q - (s + 1))) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    rw [min_eq_right (by omega), hfull (s + 1) (by omega), zero_mul]
  rw [hlow, zero_add]
  refine Finset.sum_nbij' (fun s ↦ s + 1) (fun s ↦ s - 1)
    (fun s hs ↦ by rw [Finset.mem_Ico] at hs; rw [Finset.mem_Icc]; omega)
    (fun s hs ↦ by rw [Finset.mem_Icc] at hs; rw [Finset.mem_Ico]; omega)
    (fun _ _ ↦ by omega) (fun s hs ↦ by rw [Finset.mem_Icc] at hs; omega) (fun s hs ↦ ?_)
  rw [Finset.mem_Ico] at hs
  have hf := hfull (s + 1) (by omega)
  have hrange : Finset.range (s + 1 + 1) = Finset.range (q + 1) ∪ Finset.Icc (q + 1) (s + 1) := by
    ext v; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj2 : Disjoint (Finset.range (q + 1)) (Finset.Icc (q + 1) (s + 1)) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
  rw [hrange, Finset.sum_union hdisj2] at hf
  rw [min_eq_left (by omega), eq_neg_of_add_eq_zero_left hf]

private lemma coeff_rename_mul_eq_zero_of_lt {k α : ℕ} (hα : 1 ≤ α) (hαk : α ≤ k) (d : ℕ)
    (Q : MvPolynomial (Fin k) ℤ) (t : Fin k →₀ ℕ)
    (ht : ∀ i : Fin k, i.1 < α → t i < α - 1 + d) :
    (rename (Fin.castLE hαk) (signedVandermonde ℤ α α * hsymm (Fin α) ℤ d) * Q).coeff t = 0 := by
  by_contra hne
  obtain ⟨u', hu', z, _, huz⟩ := Finset.mem_add.mp (support_mul _ _ (mem_support_iff.mpr hne))
  rw [support_rename_of_injective (Fin.castLE_injective hαk)] at hu'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
  obtain ⟨i, hi⟩ := exists_le_of_mem_support_signedVandermonde_mul_hsymm hα hu
  have hlt := ht (Fin.castLE hαk i) i.isLt
  have hle : α - 1 + d ≤ t (Fin.castLE hαk i) := by
    have hmap : (Finsupp.mapDomain (Fin.castLE hαk) u) (Fin.castLE hαk i) = u i :=
      Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective hαk) u i
    rw [← huz, Finsupp.add_apply, hmap]
    omega
  omega

private lemma sum_hsymm_pow_split {k α : ℕ} (hαk : α < k) :
    let q := k - α
    let iα : Fin k := ⟨α, hαk⟩
    let h : ℕ → MvPolynomial (Fin k) ℤ := fun v ↦ rename (Fin.castLE hαk.le) (hsymm (Fin α) ℤ v)
    (∑ v ∈ Finset.range (q + 1), (-1 : ℤ) ^ v • (h v * X iα ^ (q - v))) =
      X iα ^ (q - 1) * (X iα - ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < α), X i) +
      ∑ u ∈ Finset.Icc 1 (q - 1), (-1 : ℤ) ^ (u + 1) • (h (u + 1) * X iα ^ (q - 1 - u)) := by
  intro q iα h
  rw [show q + 1 = 2 + (q - 1) by omega, Finset.sum_range_add, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hh1 : h 1 = ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < α), X i := by
    simp only [h, hsymm_one, map_sum, rename_X]
    refine Finset.sum_bij (fun j _ ↦ Fin.castLE hαk.le j) (fun _ _ ↦ by simp)
      (fun _ _ _ _ heq ↦ Fin.castLE_injective hαk.le heq) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    rw [Finset.mem_filter] at hi
    exact ⟨⟨i.1, hi.2⟩, Finset.mem_univ _, by ext; rfl⟩
  have h01 : (-1 : ℤ) ^ 0 • (h 0 * X iα ^ (q - 0)) + (-1 : ℤ) ^ 1 • (h 1 * X iα ^ (q - 1)) =
      X iα ^ (q - 1) * (X iα - ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < α), X i) := by
    have h0 : h 0 = 1 := by simp [h]
    have hq_pow : (X iα : MvPolynomial (Fin k) ℤ) ^ q = X iα ^ (q - 1) * X iα := by
      rw [← pow_succ, show q - 1 + 1 = q by omega]
    rw [h0, hh1, pow_zero, one_smul, pow_one, neg_one_smul, one_mul, Nat.sub_zero, hq_pow]
    ring
  rw [h01]
  congr 1
  refine Finset.sum_nbij' (fun j ↦ j + 1) (fun u ↦ u - 1)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
    (fun u hu ↦ by rw [Finset.mem_Icc] at hu; rw [Finset.mem_range]; omega)
    (fun _ _ ↦ by omega) (fun u hu ↦ by rw [Finset.mem_Icc] at hu; omega) (fun j _ ↦ ?_)
  rw [show 2 + j = (j + 1) + 1 by omega, show q - (j + 1 + 1) = q - 1 - (j + 1) by omega]

private lemma coeff_delta_mul_pow_eq_zero {k α r : ℕ} (hαk : α < k) (t : Fin k →₀ ℕ)
    (ht_head : ∀ i : Fin k, i.1 < α → t i < k)
    (ht_tail : ∀ i : Fin k, α ≤ i.1 → t i = k + i.1) :
    let iα : Fin k := ⟨α, hαk⟩
    let Δ := signedVandermonde ℤ k α *
        (X iα - ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < α), X i) -
      X iα ^ (α + 1) * signedVandermonde ℤ k (α + 1)
    (Δ * (∑ i : Fin k, X i) ^ (r - 1)).coeff t = 0 := by
  intro iα Δ
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · have hfilt : (Finset.univ : Finset (Fin k)).filter (fun i ↦ i.1 < 0) = ∅ := by ext i; simp
    have hΔ : Δ = 0 := by
      dsimp only [Δ]
      rw [hfilt, Finset.sum_empty, sub_zero, signedVandermonde_zero_right, pow_one, mul_comm]
      exact sub_self _
    rw [hΔ, zero_mul]
    simp
  set q := k - α
  let ι : Fin α → Fin k := Fin.castLE hαk.le
  let e : ℕ → MvPolynomial (Fin k) ℤ := fun j ↦ rename ι (esymm (Fin α) ℤ j)
  let h : ℕ → MvPolynomial (Fin k) ℤ := fun v ↦ rename ι (hsymm (Fin α) ℤ v)
  let S : MvPolynomial (Fin k) ℤ := ∑ i : Fin k, X i
  let t' : Fin k →₀ ℕ := t + Finsupp.single iα (q - 1)
  have ht'_head (i : Fin k) (hi : i.1 < α) : t' i < k := by
    have hne : iα ≠ i := fun heq ↦ by have := congrArg Fin.val heq; dsimp [iα] at this; omega
    rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hne, add_zero]
    exact ht_head i hi
  have ht'_α : t' iα = k + α + (q - 1) := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, ht_tail iα (le_refl α)]
  let E : MvPolynomial (Fin k) ℤ := X iα ^ (q - 1) * Δ +
    ∑ u ∈ Finset.Icc 1 (q - 1),
      (-1 : ℤ) ^ (u + 1) • (h (u + 1) * X iα ^ (q - 1 - u) * signedVandermonde ℤ k α)
  have hu_zero (u : ℕ) (hu : u ∈ Finset.Icc 1 (q - 1)) :
      (h (u + 1) * X iα ^ (q - 1 - u) * signedVandermonde ℤ k α * S ^ (r - 1)).coeff t' = 0 := by
    rw [Finset.mem_Icc] at hu
    have hre : h (u + 1) * X iα ^ (q - 1 - u) * signedVandermonde ℤ k α * S ^ (r - 1) =
        X iα ^ (q - 1 - u) * (signedVandermonde ℤ k α * (h (u + 1) * S ^ (r - 1))) := by ring
    have hle : Finsupp.single iα (q - 1 - u) ≤ t' := Finsupp.single_le_iff.mpr (by omega)
    rw [hre, X_pow_eq_monomial, coeff_monomial_mul', ite_eq_left hle, one_mul]
    let iu : Fin k := ⟨α + u, by omega⟩
    have hne : iα ≠ iu := fun heq ↦ by have := congrArg Fin.val heq; dsimp [iα, iu] at this; omega
    have hswap : rename (Equiv.swap iα iu) (h (u + 1) * S ^ (r - 1)) = h (u + 1) * S ^ (r - 1) := by
      rw [map_mul, map_pow, rename_sum_X]
      congr 1; dsimp only [h]; rw [rename_rename]; congr 1; ext j
      have hj1 : ι j ≠ iα := fun heq ↦ by have := congrArg Fin.val heq; simp [ι, iα] at this; omega
      have hj2 : ι j ≠ iu := fun heq ↦ by have := congrArg Fin.val heq; simp [ι, iu] at this; omega
      simp [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    have hcoord : (t' - Finsupp.single iα (q - 1 - u)) iα =
        (t' - Finsupp.single iα (q - 1 - u)) iu := by
      rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.single_apply,
        ite_eq_right hne, tsub_zero, ht'_α, Finsupp.add_apply, Finsupp.single_apply,
        ite_eq_right hne, add_zero, ht_tail iu (by simp [iu])]
      dsimp [iu]; omega
    exact coeff_signedVandermonde_mul_eq_zero_of_eq hne (Or.inr ⟨le_refl α, by simp [iu]⟩)
      hswap hcoord
  have hE_eq : E = signedVandermonde ℤ k (α + 1) *
      ((∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < α), (X iα + X i)) *
        (∑ v ∈ Finset.range (q + 1), (-1 : ℤ) ^ v • (h v * X iα ^ (q - v))) - X iα ^ (α + q)) := by
    rw [sum_hsymm_pow_split hαk]
    have hstep := signedVandermonde_step_up ℤ hαk
    have hpow : (X iα : MvPolynomial (Fin k) ℤ) ^ (α + q) = X iα ^ (q - 1) * X iα ^ (α + 1) := by
      rw [← pow_add, show (q - 1) + (α + 1) = α + q by omega]
    set Pα : MvPolynomial (Fin k) ℤ :=
      ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < α), (X iα + X i)
    set sHead : MvPolynomial (Fin k) ℤ :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < α), X i
    have hstep' : signedVandermonde ℤ k (α + 1) * Pα = signedVandermonde ℤ k α := hstep.symm
    calc E
        = X iα ^ (q - 1) * (signedVandermonde ℤ k α * (X iα - sHead) -
            X iα ^ (α + 1) * signedVandermonde ℤ k (α + 1)) +
          ∑ u ∈ Finset.Icc 1 (q - 1),
            (-1 : ℤ) ^ (u + 1) • (h (u + 1) * X iα ^ (q - 1 - u) * signedVandermonde ℤ k α) := rfl
      _ = (signedVandermonde ℤ k (α + 1) * Pα) * (X iα ^ (q - 1) * (X iα - sHead)) -
            signedVandermonde ℤ k (α + 1) * (X iα ^ (q - 1) * X iα ^ (α + 1)) +
          ∑ u ∈ Finset.Icc 1 (q - 1),
            signedVandermonde ℤ k (α + 1) * Pα *
              ((-1 : ℤ) ^ (u + 1) • (h (u + 1) * X iα ^ (q - 1 - u))) := by
            rw [hstep']; congr 1
            · ring
            · refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [mul_smul_comm]; congr 1; ring
      _ = signedVandermonde ℤ k (α + 1) * (Pα * (X iα ^ (q - 1) * (X iα - sHead) +
            ∑ u ∈ Finset.Icc 1 (q - 1), (-1 : ℤ) ^ (u + 1) • (h (u + 1) * X iα ^ (q - 1 - u))) -
            X iα ^ (α + q)) := by
          rw [hpow]
          have hsum_fac :
              (∑ u ∈ Finset.Icc 1 (q - 1),
                signedVandermonde ℤ k (α + 1) * Pα * (-1 : ℤ) ^ (u + 1) •
                  (h (u + 1) * X iα ^ (q - 1 - u))) =
              signedVandermonde ℤ k (α + 1) * (Pα *
                ∑ u ∈ Finset.Icc 1 (q - 1), (-1 : ℤ) ^ (u + 1) •
                  (h (u + 1) * X iα ^ (q - 1 - u))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ ↦ mul_assoc _ _ _
          rw [hsum_fac]; ring
  have hE_zero : (E * S ^ (r - 1)).coeff t' = 0 := by
    rw [hE_eq, prod_add_castLE_mul_sum_hsymm_sub_pow hαk]
    obtain ⟨Q₀, hQ₀⟩ := exists_dvd_signedVandermonde_succ_self hαk
    rw [hQ₀, Finset.mul_sum, Finset.sum_mul, coeff_sum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [neg_mul, mul_neg, neg_mul, coeff_neg, neg_eq_zero, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_mul, coeff_sum]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [Finset.mem_Icc] at hv
    have hre : rename ι (signedVandermonde ℤ α α) * Q₀ *
        ((-1 : ℤ) ^ v • (e (s - v) * h v) * X iα ^ (α + q - s)) * S ^ (r - 1) =
        rename ι (signedVandermonde ℤ α α * hsymm (Fin α) ℤ v) *
          ((-1 : ℤ) ^ v • (Q₀ * e (s - v) * X iα ^ (α + q - s) * S ^ (r - 1))) := by
      simp only [h, map_mul, zsmul_eq_mul]; ring
    rw [hre]
    exact coeff_rename_mul_eq_zero_of_lt hα hαk.le v _ t' fun i hi ↦
      lt_of_lt_of_le (ht'_head i hi) (by omega)
  have hΔ_coeff : (Δ * S ^ (r - 1)).coeff t = (X iα ^ (q - 1) * Δ * S ^ (r - 1)).coeff t' := by
    have ht'_eq : t' = Finsupp.single iα (q - 1) + t := add_comm _ _
    rw [ht'_eq, mul_assoc, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  rw [hΔ_coeff, ← hE_zero]
  dsimp only [E]
  rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.sum_mul, coeff_sum,
    Finset.sum_eq_zero fun u hu ↦ by rw [smul_mul_assoc, coeff_smul, hu_zero u hu, smul_zero],
    add_zero]

/-- Multi-index encoding `(h 0, …, h (α - 1), k + α, …, 2k - 1)` in `Fin k →₀ ℕ`. -/
noncomputable def tOfTuple (k α : ℕ) (h : Fin α → ℕ) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin k ↦
    if hi : i.1 < α then h ⟨i.1, hi⟩ else k + i.1

@[simp]
lemma tOfTuple_apply (k α : ℕ) (h : Fin α → ℕ) (i : Fin k) :
    tOfTuple k α h i = if hi : i.1 < α then h ⟨i.1, hi⟩ else k + i.1 :=
  rfl

/-- Universal coefficient recurrence for `signedVandermonde ℤ k α * (∑ i, X i) ^ r` on
multi-indices `tOfTuple k α h` with `h i < k`. -/
lemma signedVandermonde_universal_recurrence {k α r : ℕ} (hαk : α < k) (hr : 1 ≤ r)
    (h : Fin α → ℕ) (hh : ∀ i, h i < k) :
    let S : MvPolynomial (Fin k) ℤ := ∑ i : Fin k, X i
    (signedVandermonde ℤ k α * S ^ r).coeff (tOfTuple k α h) =
      (signedVandermonde ℤ k (α + 1) * S ^ (r - 1)).coeff
          (tOfTuple k (α + 1) (Fin.snoc h (k - 1))) +
        2 * ∑ i : Fin α, if 1 ≤ h i then
          (signedVandermonde ℤ k α * S ^ (r - 1)).coeff
            (tOfTuple k α (Function.update h i (h i - 1)))
        else 0 := by
  intro S
  set t := tOfTuple k α h
  let iα : Fin k := ⟨α, hαk⟩
  let headSum : MvPolynomial (Fin k) ℤ := ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < α), X i
  let tailSum : MvPolynomial (Fin k) ℤ :=
    ∑ u ∈ Finset.univ.filter (fun i : Fin k ↦ α + 1 ≤ i.1), X u
  have hS_split : S = 2 • headSum + (X iα - headSum) + tailSum := by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i.1 < α)
      (fun i ↦ (X i : MvPolynomial (Fin k) ℤ))
    have h2 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun i : Fin k ↦ ¬ i.1 < α)) (fun i : Fin k ↦ i = iα)
      (fun i ↦ (X i : MvPolynomial (Fin k) ℤ))
    have hs_eq : (Finset.univ.filter (fun i : Fin k ↦ ¬ i.1 < α)).filter (· = iα) = {iα} := by
      ext i; simp [Fin.ext_iff, iα]; omega
    have hs_gt : (Finset.univ.filter (fun i : Fin k ↦ ¬ i.1 < α)).filter (fun i ↦ ¬ i = iα) =
        Finset.univ.filter (fun i : Fin k ↦ α + 1 ≤ i.1) := by
      ext i; simp [Fin.ext_iff, iα]; omega
    rw [hs_eq, hs_gt, Finset.sum_singleton] at h2
    dsimp only [S, headSum, tailSum]
    rw [← h1, ← h2, two_nsmul]
    ring
  have hexp : signedVandermonde ℤ k α * S ^ r =
      signedVandermonde ℤ k α * (2 • headSum) * S ^ (r - 1) +
        signedVandermonde ℤ k α * (X iα - headSum) * S ^ (r - 1) +
        signedVandermonde ℤ k α * tailSum * S ^ (r - 1) := by
    rw [show S ^ r = S * S ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel hr]]
    nth_rw 1 [hS_split]
    simp only [two_nsmul]; ring
  rw [hexp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply]
  have htail_zero : (signedVandermonde ℤ k α * tailSum * S ^ (r - 1)).coeff t = 0 := by
    rw [Finset.mul_sum, Finset.sum_mul, coeff_sum]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [Finset.mem_filter] at hu
    have hre : signedVandermonde ℤ k α * X u * S ^ (r - 1) =
        X u * (signedVandermonde ℤ k α * S ^ (r - 1)) := by ring
    have husupp : u ∈ t.support := Finsupp.mem_support_iff.mpr (by
      simp [t, dite_eq_right (by omega : ¬ u.1 < α)]; omega)
    rw [hre, coeff_X_mul', ite_eq_left husupp]
    let v : Fin k := ⟨u.1 - 1, by omega⟩
    have huv : u ≠ v := fun heq ↦ by have := congrArg Fin.val heq; dsimp [v] at this; omega
    have hcoord : (t - Finsupp.single u 1 : Fin k →₀ ℕ) u =
        (t - Finsupp.single u 1 : Fin k →₀ ℕ) v := by
      have ht1 : (t - Finsupp.single u 1 : Fin k →₀ ℕ) u = t u - 1 := by simp [Finsupp.tsub_apply]
      have ht2 : (t - Finsupp.single u 1 : Fin k →₀ ℕ) v = t v := by
        simp [Finsupp.tsub_apply, huv.symm]
      rw [ht1, ht2]
      simp only [t, tOfTuple_apply, dite_eq_right (by omega : ¬ u.1 < α),
        dite_eq_right (by dsimp [v]; omega : ¬ v.1 < α)]
      dsimp [v]; omega
    exact coeff_signedVandermonde_mul_eq_zero_of_eq huv (Or.inr ⟨by omega, by dsimp [v]; omega⟩)
      (by rw [map_pow, rename_sum_X]) hcoord
  have hmid : (signedVandermonde ℤ k α * (X iα - headSum) * S ^ (r - 1)).coeff t =
      (signedVandermonde ℤ k (α + 1) * S ^ (r - 1)).coeff
        (tOfTuple k (α + 1) (Fin.snoc h (k - 1))) := by
    let Δ := signedVandermonde ℤ k α * (X iα - headSum) -
      X iα ^ (α + 1) * signedVandermonde ℤ k (α + 1)
    have hΔ0 : (Δ * S ^ (r - 1)).coeff t = 0 :=
      coeff_delta_mul_pow_eq_zero hαk t (fun i hi ↦ by simpa [t, hi] using hh ⟨i.1, hi⟩)
        (fun i hi ↦ by simp [t, dite_eq_right (not_lt.mpr hi)])
    have hsp : signedVandermonde ℤ k α * (X iα - headSum) * S ^ (r - 1) =
        Δ * S ^ (r - 1) + X iα ^ (α + 1) * (signedVandermonde ℤ k (α + 1) * S ^ (r - 1)) := by
      dsimp only [Δ]; ring
    have hle : Finsupp.single iα (α + 1) ≤ t :=
      Finsupp.single_le_iff.mpr (by simp [t, iα]; omega)
    rw [hsp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hΔ0, zero_add, X_pow_eq_monomial,
      coeff_monomial_mul', ite_eq_left hle, one_mul]
    congr 1; ext j
    rw [Finsupp.tsub_apply, Finsupp.single_apply]
    simp only [t, tOfTuple_apply]
    rcases lt_trichotomy j.1 α with hj | hj | hj
    · have hne : iα ≠ j := fun heq ↦ by have := congrArg Fin.val heq; dsimp [iα] at this; omega
      rw [ite_eq_right hne, tsub_zero, dite_eq_left hj, dite_eq_left (by omega)]
      exact (Fin.snoc_castSucc (α := fun _ ↦ ℕ) (k - 1) h ⟨j.1, hj⟩).symm
    · have heq : iα = j := Fin.ext hj.symm
      subst heq
      rw [ite_eq_left rfl, dite_eq_right (by dsimp [iα]; omega),
        dite_eq_left (by dsimp [iα]; omega)]
      simp only [iα, show (⟨α, by omega⟩ : Fin (α + 1)) = Fin.last α from rfl, Fin.snoc_last]
      omega
    · have hne : iα ≠ j := fun heq ↦ by have := congrArg Fin.val heq; dsimp [iα] at this; omega
      rw [ite_eq_right hne, tsub_zero, dite_eq_right (by omega), dite_eq_right (by omega)]
  have hhead : (signedVandermonde ℤ k α * (2 • headSum) * S ^ (r - 1)).coeff t =
      2 * ∑ i : Fin α, if 1 ≤ h i then
        (signedVandermonde ℤ k α * S ^ (r - 1)).coeff
          (tOfTuple k α (Function.update h i (h i - 1))) else 0 := by
    rw [two_nsmul, mul_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← two_mul]
    congr 1; dsimp only [headSum]
    rw [Finset.mul_sum, Finset.sum_mul, coeff_sum]
    symm
    refine Finset.sum_bij (fun i _ ↦ Fin.castLE hαk.le i) (fun i _ ↦ by simp)
      (fun _ _ _ _ heq ↦ Fin.castLE_injective hαk.le heq)
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩) ?_
    intro i _
    let j := Fin.castLE hαk.le i
    have hre : signedVandermonde ℤ k α * X j * S ^ (r - 1) =
        X j * (signedVandermonde ℤ k α * S ^ (r - 1)) := by ring
    rw [hre, coeff_X_mul']
    have hj_eq : t j = h i := by simp [t, j, i.isLt]
    by_cases h1 : 1 ≤ h i
    · rw [ite_eq_left h1, ite_eq_left (Finsupp.mem_support_iff.mpr (by rw [hj_eq]; omega))]
      congr 1; ext u
      rw [Finsupp.tsub_apply, Finsupp.single_apply]
      simp only [t, tOfTuple_apply]
      by_cases hu : u.1 < α
      · rw [dite_eq_left hu, dite_eq_left hu]
        by_cases huj : j = u
        · subst huj; simp [j]
        · have hne : (⟨u.1, hu⟩ : Fin α) ≠ i := fun heq ↦ huj (Fin.ext (congrArg Fin.val heq).symm)
          rw [ite_eq_right huj, tsub_zero, Function.update_of_ne hne]
      · have hne : j ≠ u := fun heq ↦ hu (heq ▸ i.isLt)
        rw [ite_eq_right hne, tsub_zero, dite_eq_right hu, dite_eq_right hu]
    · rw [ite_eq_right h1, ite_eq_right (by simp [Finsupp.mem_support_iff, hj_eq]; omega)]
  rw [htail_zero, add_zero, hmid, hhead, add_comm]

end MvPolynomial
