/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Polynomial Multiplicity Interpolation and Matrix Row-Blend Determinant Identities

This module establishes two general algebraic tools for characteristic polynomials and power-series
minor expansions:

1. **Multiplicity-aware Hermite–Lagrange partial-fraction interpolation**
   (`Polynomial.prodRootPow`, `Polynomial.lagrangeHatFactor`,
   `Polynomial.exists_multiplicityInterpolation`,
   `Polynomial.multiplicityInterpolation_unique`): over any field `K`, given a finite index set `s`,
   pairwise distinct roots `r : ι → K` on `s`, and positive multiplicities `m : ι → ℕ` on `s`,
   every polynomial `c ∈ K[X]` decomposes uniquely as
   `c = ∑_{k ∈ s} A_k * ∏_{j ∈ s \ {k}} (X - C (r j))^{m j} + h * ∏_{j ∈ s} (X - C (r j))^{m j}`
   with `A_k = 0` outside `s` and `(A_k).degree < m k` for `k ∈ s`.
2. **Matrix sum determinant row-blend expansion and vanishing-row root divisibility**
   (`Matrix.rowBlend`, `Matrix.det_add_eq_sum_rowBlend`,
   `Matrix.pow_X_sub_C_dvd_det_of_rows_eval_zero`): over any commutative ring `R`, the determinant
   `det (A + B)` equals the sum over all row subsets `S` of `det (rowBlend S A B)`, and if `Z` rows
   of a polynomial matrix `M : Matrix ι ι R[X]` vanish at `u₀ ∈ R`, then `(X - C u₀) ^ Z.card`
   divides `M.det`.

## Main declarations

* `Polynomial.prodRootPow`, `Polynomial.monic_prodRootPow`, `Polynomial.natDegree_prodRootPow`.
* `Polynomial.lagrangeHatFactor`, `Polynomial.lagrangeHatFactor_mul_pow_eq`,
  `Polynomial.isCoprime_lagrangeHatFactor`.
* `Polynomial.exists_multiplicityInterpolation`, `Polynomial.multiplicityInterpolation_unique`,
  `Polynomial.existsUnique_multiplicityInterpolation`.
* `Matrix.rowBlend`, `Matrix.det_add_eq_sum_rowBlend`,
  `Matrix.pow_X_sub_C_dvd_det_of_rows_eval_zero`.
-/

public section

namespace Polynomial

section MultiplicityInterpolation
variable {K ι : Type*} [Field K]

/-- Product `∏ i ∈ s, (X - C (r i)) ^ (m i)` of linear root factors with multiplicities. -/
noncomputable def prodRootPow (s : Finset ι) (r : ι → K) (m : ι → ℕ) : Polynomial K :=
  ∏ i ∈ s, (X - C (r i)) ^ m i

theorem prodRootPow_eq (s : Finset ι) (r : ι → K) (m : ι → ℕ) :
    prodRootPow s r m = ∏ i ∈ s, (X - C (r i)) ^ m i := by
  rfl

@[simp]
theorem prodRootPow_empty (r : ι → K) (m : ι → ℕ) : prodRootPow (∅ : Finset ι) r m = 1 := by
  simp [prodRootPow]

/-- `prodRootPow s r m` is monic for all `s`, `r`, `m`. -/
theorem monic_prodRootPow (s : Finset ι) (r : ι → K) (m : ι → ℕ) :
    (prodRootPow s r m).Monic := by
  unfold prodRootPow
  exact monic_prod_of_monic s _ fun i _ ↦ (monic_X_sub_C (r i)).pow (m i)

/-- Exact degree `∑ i ∈ s, m i` of `prodRootPow s r m`. -/
@[simp]
theorem natDegree_prodRootPow (s : Finset ι) (r : ι → K) (m : ι → ℕ) :
    (prodRootPow s r m).natDegree = ∑ i ∈ s, m i := by
  unfold prodRootPow
  rw [natDegree_prod_of_monic s _ (fun i _ ↦ (monic_X_sub_C (r i)).pow (m i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]

/-- Complementary factor `∏ i ∈ s.erase k, (X - C (r i)) ^ (m i)` omitting `k`. -/
noncomputable def lagrangeHatFactor [DecidableEq ι] (s : Finset ι) (r : ι → K) (m : ι → ℕ)
    (k : ι) : Polynomial K :=
  ∏ i ∈ s.erase k, (X - C (r i)) ^ m i

theorem lagrangeHatFactor_eq [DecidableEq ι] (s : Finset ι) (r : ι → K) (m : ι → ℕ) (k : ι) :
    lagrangeHatFactor s r m k = ∏ i ∈ s.erase k, (X - C (r i)) ^ m i := by
  rfl

/-- Multiplying `lagrangeHatFactor s r m k` by `(X - C (r k)) ^ (m k)` recovers `prodRootPow`
when `k ∈ s`. -/
theorem lagrangeHatFactor_mul_pow_eq [DecidableEq ι] {s : Finset ι} {r : ι → K} {m : ι → ℕ}
    {k : ι} (hk : k ∈ s) :
    lagrangeHatFactor s r m k * (X - C (r k)) ^ m k = prodRootPow s r m := by
  unfold lagrangeHatFactor prodRootPow
  exact (mul_comm _ _).trans (Finset.mul_prod_erase s (fun i ↦ (X - C (r i)) ^ m i) hk)

private lemma isCoprime_X_sub_C_of_ne {a b : K} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨C (b - a)⁻¹, C (-(b - a)⁻¹), ?_⟩
  calc
    C (b - a)⁻¹ * (X - C a) + C (-(b - a)⁻¹) * (X - C b)
      = C (b - a)⁻¹ * ((X - C a) - (X - C b)) := by
          rw [map_neg]; ring
    _ = C (b - a)⁻¹ * C (b - a) := by
          have hsub : (X - C a : Polynomial K) - (X - C b) = C (b - a) := by
            rw [map_sub]; ring
          rw [hsub]
    _ = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hba, map_one]

/-- When `r` is injective on `s` and `k ∈ s`, `lagrangeHatFactor s r m k` is coprime to
`(X - C (r k)) ^ (m k)`. -/
theorem isCoprime_lagrangeHatFactor [DecidableEq ι] {s : Finset ι} {r : ι → K} (m : ι → ℕ)
    (hr : Set.InjOn r (s : Set ι)) {k : ι} (hk : k ∈ s) :
    IsCoprime (lagrangeHatFactor s r m k) ((X - C (r k)) ^ m k) := by
  unfold lagrangeHatFactor
  refine IsCoprime.prod_left fun i hi ↦ ?_
  have hik : i ≠ k := (Finset.mem_erase.mp hi).1
  have his : i ∈ s := Finset.mem_of_mem_erase hi
  have hrik : r i ≠ r k := fun heq ↦ hik (hr his hk heq)
  exact (isCoprime_X_sub_C_of_ne hrik).pow

/-- Existence of the Hermite–Lagrange partial-fraction decomposition with multiplicities. -/
theorem exists_multiplicityInterpolation [DecidableEq ι] (s : Finset ι) (r : ι → K) (m : ι → ℕ)
    (hr : Set.InjOn r (s : Set ι)) (hm : ∀ k ∈ s, 0 < m k) (c : Polynomial K) :
    ∃ (A : ι → Polynomial K) (h : Polynomial K),
      (∀ k, k ∉ s → A k = 0) ∧
      (∀ k ∈ s, (A k).degree < (m k : WithBot ℕ)) ∧
      c = (∑ k ∈ s, A k * lagrangeHatFactor s r m k) + h * prodRootPow s r m := by
  induction s using Finset.induction_on generalizing c with
  | empty =>
    refine ⟨fun _ ↦ 0, c, fun _ _ ↦ rfl, fun k hk ↦ False.elim (Finset.notMem_empty k hk), ?_⟩
    simp
  | @insert a s has ih =>
    have hrs : Set.InjOn r (s : Set ι) :=
      hr.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hms : ∀ k ∈ s, 0 < m k := fun k hk ↦ hm k (Finset.mem_insert_of_mem hk)
    set Pa : Polynomial K := (X - C (r a)) ^ m a
    have hPa_monic : Pa.Monic := (monic_X_sub_C (r a)).pow (m a)
    have hPa_deg : Pa.degree = (m a : WithBot ℕ) := by
      rw [degree_eq_natDegree hPa_monic.ne_zero, natDegree_pow, natDegree_X_sub_C, mul_one]
    have hcop : IsCoprime (prodRootPow s r m) Pa := by
      have hhat : lagrangeHatFactor (insert a s) r m a = prodRootPow s r m := by
        simp [lagrangeHatFactor, prodRootPow, has]
      rw [← hhat]
      exact isCoprime_lagrangeHatFactor m hr (Finset.mem_insert_self a s)
    rcases hcop with ⟨u, v, huv⟩
    set Aa : Polynomial K := (c * u) %ₘ Pa
    set qa : Polynomial K := (c * u) /ₘ Pa
    have hdiv : Aa + Pa * qa = c * u := modByMonic_add_div (c * u) Pa
    have hAa_deg : Aa.degree < (m a : WithBot ℕ) := by
      rw [← hPa_deg]
      exact degree_modByMonic_lt (c * u) hPa_monic
    set c' : Polynomial K := qa * prodRootPow s r m + c * v
    obtain ⟨As, h, hAs_out, hAs_deg, hc'⟩ := ih hrs hms c'
    refine ⟨fun k ↦ if k = a then Aa else As k, h, ?_, ?_, ?_⟩
    · intro k hk_not
      have hka : k ≠ a := fun h_eq ↦ hk_not (h_eq ▸ Finset.mem_insert_self a s)
      have hks : k ∉ s := fun h_in ↦ hk_not (Finset.mem_insert_of_mem h_in)
      simp [hka, hAs_out k hks]
    · intro k hk_in
      rcases Finset.mem_insert.mp hk_in with rfl | hks
      · simp [hAa_deg]
      · have hka : k ≠ a := fun h_eq ↦ has (h_eq ▸ hks)
        simp [hka, hAs_deg k hks]
    · have hhat_a : lagrangeHatFactor (insert a s) r m a = prodRootPow s r m := by
        simp [lagrangeHatFactor, prodRootPow, has]
      have hhat_s : ∀ k ∈ s, lagrangeHatFactor (insert a s) r m k =
          Pa * lagrangeHatFactor s r m k := by
        intro k hks
        have hka : k ≠ a := fun h_eq ↦ has (h_eq ▸ hks)
        unfold lagrangeHatFactor
        rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert]
        exact fun ha_in ↦ has (Finset.mem_of_mem_erase ha_in)
      have hprod_ins : prodRootPow (insert a s) r m = Pa * prodRootPow s r m := by
        unfold prodRootPow
        exact Finset.prod_insert has
      simp only [Finset.sum_insert has, ↓reduceIte, hhat_a]
      have hsum_s : (∑ k ∈ s, (if k = a then Aa else As k) *
          lagrangeHatFactor (insert a s) r m k) =
          Pa * ∑ k ∈ s, As k * lagrangeHatFactor s r m k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hks ↦ ?_
        have hka : k ≠ a := fun h_eq ↦ has (h_eq ▸ hks)
        simp only [hka, ↓reduceIte, hhat_s k hks]
        ring
      rw [hsum_s, hprod_ins]
      calc
        c = c * (u * prodRootPow s r m + v * Pa) := by rw [huv, mul_one]
        _ = (c * u) * prodRootPow s r m + Pa * (c * v) := by ring
        _ = (Aa + Pa * qa) * prodRootPow s r m + Pa * (c * v) := by rw [hdiv]
        _ = Aa * prodRootPow s r m + Pa * c' := by
              dsimp [c']; ring
        _ = Aa * prodRootPow s r m +
              Pa * ((∑ k ∈ s, As k * lagrangeHatFactor s r m k) + h * prodRootPow s r m) := by
              rw [hc']
        _ = Aa * prodRootPow s r m +
              Pa * (∑ k ∈ s, As k * lagrangeHatFactor s r m k) +
              h * (Pa * prodRootPow s r m) := by ring

/-- Uniqueness of the Hermite–Lagrange partial-fraction decomposition with multiplicities. -/
theorem multiplicityInterpolation_unique [DecidableEq ι] {s : Finset ι} {r : ι → K} {m : ι → ℕ}
    (hr : Set.InjOn r (s : Set ι))
    {A₁ A₂ : ι → Polynomial K} {h₁ h₂ : Polynomial K}
    (hA₁_out : ∀ k, k ∉ s → A₁ k = 0) (hA₂_out : ∀ k, k ∉ s → A₂ k = 0)
    (hA₁_deg : ∀ k ∈ s, (A₁ k).degree < (m k : WithBot ℕ))
    (hA₂_deg : ∀ k ∈ s, (A₂ k).degree < (m k : WithBot ℕ))
    (heq : (∑ k ∈ s, A₁ k * lagrangeHatFactor s r m k) + h₁ * prodRootPow s r m =
      (∑ k ∈ s, A₂ k * lagrangeHatFactor s r m k) + h₂ * prodRootPow s r m) :
    A₁ = A₂ ∧ h₁ = h₂ := by
  have hA_eq : ∀ k, A₁ k = A₂ k := by
    intro k
    by_cases hks : k ∈ s
    · set Pk : Polynomial K := (X - C (r k)) ^ m k
      have hPk_monic : Pk.Monic := (monic_X_sub_C (r k)).pow (m k)
      have hPk_deg : Pk.degree = (m k : WithBot ℕ) := by
        rw [degree_eq_natDegree hPk_monic.ne_zero, natDegree_pow, natDegree_X_sub_C, mul_one]
      have hdiff_zero : (∑ j ∈ s, (A₁ j - A₂ j) * lagrangeHatFactor s r m j) +
          (h₁ - h₂) * prodRootPow s r m = 0 := by
        have hsub := sub_eq_zero.mpr heq
        calc
          (∑ j ∈ s, (A₁ j - A₂ j) * lagrangeHatFactor s r m j) +
              (h₁ - h₂) * prodRootPow s r m
            = ((∑ j ∈ s, A₁ j * lagrangeHatFactor s r m j) + h₁ * prodRootPow s r m) -
                ((∑ j ∈ s, A₂ j * lagrangeHatFactor s r m j) + h₂ * prodRootPow s r m) := by
                simp_rw [sub_mul, Finset.sum_sub_distrib]
                ring
          _ = 0 := hsub
      have hdvd_other : Pk ∣ (∑ j ∈ s.erase k, (A₁ j - A₂ j) * lagrangeHatFactor s r m j) +
          (h₁ - h₂) * prodRootPow s r m := by
        refine dvd_add ?_ ?_
        · refine Finset.dvd_sum fun j hj ↦ ?_
          have hjk : k ∈ s.erase j :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hks⟩
          have hdvd_hat : Pk ∣ lagrangeHatFactor s r m j :=
            Finset.dvd_prod_of_mem _ hjk
          exact dvd_mul_of_dvd_right hdvd_hat _
        · have hdvd_prod : Pk ∣ prodRootPow s r m := by
            rw [← lagrangeHatFactor_mul_pow_eq hks]
            exact dvd_mul_left Pk _
          exact dvd_mul_of_dvd_right hdvd_prod _
      have hsplit : ∑ j ∈ s, (A₁ j - A₂ j) * lagrangeHatFactor s r m j =
          (A₁ k - A₂ k) * lagrangeHatFactor s r m k +
            ∑ j ∈ s.erase k, (A₁ j - A₂ j) * lagrangeHatFactor s r m j := by
        rw [← Finset.add_sum_erase s _ hks]
      rw [hsplit, add_assoc] at hdiff_zero
      have hdvd_term : Pk ∣ (A₁ k - A₂ k) * lagrangeHatFactor s r m k := by
        have hneg : (A₁ k - A₂ k) * lagrangeHatFactor s r m k =
            - ((∑ j ∈ s.erase k, (A₁ j - A₂ j) * lagrangeHatFactor s r m j) +
              (h₁ - h₂) * prodRootPow s r m) := eq_neg_of_add_eq_zero_left hdiff_zero
        rw [hneg]
        exact hdvd_other.neg_right
      have hcop : IsCoprime Pk (lagrangeHatFactor s r m k) :=
        (isCoprime_lagrangeHatFactor m hr hks).symm
      have hdvd_diff : Pk ∣ (A₁ k - A₂ k) := hcop.dvd_of_dvd_mul_right hdvd_term
      by_contra hne
      have hdiff_ne : A₁ k - A₂ k ≠ 0 := sub_ne_zero.mpr hne
      have hdeg_le : Pk.degree ≤ (A₁ k - A₂ k).degree := degree_le_of_dvd hdvd_diff hdiff_ne
      have hdeg_lt : (A₁ k - A₂ k).degree < Pk.degree := by
        rw [hPk_deg]
        exact lt_of_le_of_lt (degree_sub_le (A₁ k) (A₂ k))
          (max_lt (hA₁_deg k hks) (hA₂_deg k hks))
      exact not_lt_of_ge hdeg_le hdeg_lt
    · rw [hA₁_out k hks, hA₂_out k hks]
  have hA_fun : A₁ = A₂ := funext hA_eq
  subst hA_fun
  have hmul : h₁ * prodRootPow s r m = h₂ * prodRootPow s r m :=
    add_left_cancel heq
  exact ⟨rfl, mul_right_cancel₀ (monic_prodRootPow s r m).ne_zero hmul⟩

/-- Combined existence and uniqueness of the Hermite–Lagrange partial-fraction decomposition
`c = ∑_{k ∈ s} A_k * lagrangeHatFactor s r m k + h * prodRootPow s r m`. -/
theorem existsUnique_multiplicityInterpolation [DecidableEq ι] (s : Finset ι) (r : ι → K)
    (m : ι → ℕ) (hr : Set.InjOn r (s : Set ι)) (hm : ∀ k ∈ s, 0 < m k) (c : Polynomial K) :
    ∃! p : (ι → Polynomial K) × Polynomial K,
      (∀ k, k ∉ s → p.1 k = 0) ∧
      (∀ k ∈ s, (p.1 k).degree < (m k : WithBot ℕ)) ∧
      c = (∑ k ∈ s, p.1 k * lagrangeHatFactor s r m k) + p.2 * prodRootPow s r m := by
  obtain ⟨A, h, h1, h2, h3⟩ := exists_multiplicityInterpolation s r m hr hm c
  refine ⟨(A, h), ⟨h1, h2, h3⟩, ?_⟩
  rintro ⟨A', h'⟩ ⟨h1', h2', h3'⟩
  obtain ⟨rfl, rfl⟩ := multiplicityInterpolation_unique hr h1' h1 h2' h2 (h3'.symm.trans h3)
  rfl

end MultiplicityInterpolation

end Polynomial

namespace Matrix

section RowBlendDef
variable {ι R : Type*} [DecidableEq ι]

/-- Matrix choosing row `i` from `A` if `i ∈ S` and from `B` if `i ∉ S`. -/
def rowBlend (S : Finset ι) (A B : Matrix ι ι R) : Matrix ι ι R :=
  fun i j ↦ if i ∈ S then A i j else B i j

@[simp]
theorem rowBlend_apply_of_mem {S : Finset ι} (A B : Matrix ι ι R) {i : ι} (hi : i ∈ S) (j : ι) :
    rowBlend S A B i j = A i j := by
  simp [rowBlend, hi]

@[simp]
theorem rowBlend_apply_of_notMem {S : Finset ι} (A B : Matrix ι ι R) {i : ι} (hi : i ∉ S)
    (j : ι) : rowBlend S A B i j = B i j := by
  simp [rowBlend, hi]

end RowBlendDef

section RowBlendAndCorank
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Determinant expansion of a sum of two matrices over all subsets of rows:
`(A + B).det = ∑ S : Finset ι, (rowBlend S A B).det`. -/
theorem det_add_eq_sum_rowBlend (A B : Matrix ι ι R) :
    (A + B).det = ∑ S : Finset ι, (rowBlend S A B).det := by
  have hgen : ∀ (T : Finset ι) (C : Matrix ι ι R),
      (rowBlend T (A + B) C).det =
        ∑ S ∈ T.powerset, (rowBlend T (rowBlend S A B) C).det := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro C
      simp only [Finset.powerset_empty, Finset.sum_singleton]
      exact congrArg Matrix.det (Matrix.ext fun i j ↦ by simp [rowBlend])
    | @insert a T ha ih =>
      intro C
      have hupd : rowBlend (insert a T) (A + B) C =
          (rowBlend T (A + B) C).updateRow a (A a + B a) := by
        refine Matrix.ext fun i j ↦ ?_
        by_cases hia : i = a
        · subst hia; simp [rowBlend]
        · simp [rowBlend, hia]
      let CA : Matrix ι ι R := fun i j ↦ if i = a then A i j else C i j
      let CB : Matrix ι ι R := fun i j ↦ if i = a then B i j else C i j
      have hA : (rowBlend T (A + B) C).updateRow a (A a) = rowBlend T (A + B) CA := by
        refine Matrix.ext fun i j ↦ ?_
        by_cases hia : i = a
        · subst hia; dsimp [CA]; simp [rowBlend, ha]
        · dsimp [CA]; simp [rowBlend, hia]
      have hB : (rowBlend T (A + B) C).updateRow a (B a) = rowBlend T (A + B) CB := by
        refine Matrix.ext fun i j ↦ ?_
        by_cases hia : i = a
        · subst hia; dsimp [CB]; simp [rowBlend, ha]
        · dsimp [CB]; simp [rowBlend, hia]
      rw [hupd, Matrix.det_updateRow_add, hA, hB, ih CA, ih CB, Finset.powerset_insert,
        Finset.sum_union (Finset.disjoint_iff_ne.mpr fun S₁ hS₁ S₂ hS₂ heq ↦ by
          rcases Finset.mem_image.mp hS₂ with ⟨S₂', _, rfl⟩
          have ha_not : a ∉ S₁ := fun ha_in ↦ ha (Finset.mem_powerset.mp hS₁ ha_in)
          exact ha_not (heq ▸ Finset.mem_insert_self a S₂')),
        Finset.sum_image (fun S₁ hS₁ S₂ hS₂ h_ins ↦ by
          have ha₁ : a ∉ S₁ := fun ha_in ↦ ha (Finset.mem_powerset.mp hS₁ ha_in)
          have ha₂ : a ∉ S₂ := fun ha_in ↦ ha (Finset.mem_powerset.mp hS₂ ha_in)
          have h1 := Finset.erase_insert ha₁
          have h2 := Finset.erase_insert ha₂
          rw [← h1, ← h2, h_ins])]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        have haS : a ∉ S := fun ha_in ↦ ha (Finset.mem_powerset.mp hS ha_in)
        congr 1
        refine Matrix.ext fun i j ↦ ?_
        by_cases hia : i = a
        · subst hia; dsimp [CB]; simp [rowBlend, ha, haS]
        · dsimp [CB]; simp [rowBlend, hia]
      · refine Finset.sum_congr rfl fun S _ ↦ ?_
        congr 1
        refine Matrix.ext fun i j ↦ ?_
        by_cases hia : i = a
        · subst hia; dsimp [CA]; simp [rowBlend, ha]
        · dsimp [CA]; simp [rowBlend, hia]
  have huniv := hgen Finset.univ B
  have hlhs : rowBlend (Finset.univ : Finset ι) (A + B) B = A + B := by
    refine Matrix.ext fun i j ↦ ?_
    simp [rowBlend]
  have hpow : (Finset.univ : Finset ι).powerset = Finset.univ := by
    ext S
    simp
  rw [hlhs, hpow] at huniv
  rw [huniv]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp [rowBlend]

/-- If every entry in rows `Z` of `M : Matrix ι ι (Polynomial R)` vanishes at `u₀ ∈ R`, then
`(X - C u₀) ^ Z.card` divides `M.det` in `Polynomial R`. -/
theorem pow_X_sub_C_dvd_det_of_rows_eval_zero (M : Matrix ι ι (Polynomial R)) (u₀ : R)
    (Z : Finset ι) (hZ : ∀ i ∈ Z, ∀ j : ι, (M i j).eval u₀ = 0) :
    (Polynomial.X - Polynomial.C u₀) ^ Z.card ∣ M.det := by
  induction Z using Finset.induction_on generalizing M with
  | empty => simp
  | @insert a Z ha ih =>
    have ha_dvd : ∀ j : ι, Polynomial.X - Polynomial.C u₀ ∣ M a j := fun j ↦
      Polynomial.dvd_iff_isRoot.mpr (hZ a (Finset.mem_insert_self a Z) j)
    choose q hq using ha_dvd
    let N : Matrix ι ι (Polynomial R) := fun i j ↦ if i = a then q j else M i j
    have hM_eq : M = N.updateRow a (fun j ↦ (Polynomial.X - Polynomial.C u₀) * N a j) := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hia : i = a
      · subst hia
        rw [Matrix.updateRow_self]
        dsimp [N]
        simp [hq]
      · rw [Matrix.updateRow_ne hia]
        dsimp [N]
        simp [hia]
    have hN_det : (N.updateRow a (fun j ↦ (Polynomial.X - Polynomial.C u₀) * N a j)).det =
        (Polynomial.X - Polynomial.C u₀) * N.det := by
      simpa [Pi.smul_def] using
        Matrix.det_updateRow_smul N a (Polynomial.X - Polynomial.C u₀) (N a)
    have hNZ : ∀ i ∈ Z, ∀ j : ι, (N i j).eval u₀ = 0 := by
      intro i hi j
      have hia : i ≠ a := fun h_eq ↦ ha (h_eq ▸ hi)
      dsimp [N]
      simp [hia, hZ i (Finset.mem_insert_of_mem hi) j]
    rw [Finset.card_insert_of_notMem ha, pow_succ', hM_eq, hN_det]
    exact mul_dvd_mul_left (Polynomial.X - Polynomial.C u₀) (ih N hNZ)

end RowBlendAndCorank

end Matrix
