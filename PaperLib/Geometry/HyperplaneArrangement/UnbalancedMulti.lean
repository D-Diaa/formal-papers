/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.TwoDimMulti

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Multiarrangement Exponent Bounds: Unbalanced and Small Multiplicities

Develops exact exponent formulas for central multiarrangements `(A, k)` in two-dimensional vector
spaces `V` over an arbitrary field `K`:

1. **Balanced and unbalanced multiarrangements**: balancedness predicate
   `IsBalancedMultiCentral` and exact Wakefield--Yuzvinsky unbalanced exponents when some
   `|k| ≤ 2 * k H` (`multiExponents_of_unbalanced`, `multiExponentDiff_of_unbalanced`).
2. **Small-multiplicity multiarrangements**: exact Wakefield--Yuzvinsky exponents when
   `|k| ≤ 2 * A.card - 2` (`multiExponents_of_sum_le`).

## Main declarations

* `IsBalancedMultiCentral`, `isBalancedMultiCentral_iff`, `multiExponents_of_unbalanced`,
  `multiExponentDiff_of_unbalanced`.
* `multiExponents_of_sum_le`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open MvPolynomial (C X pderiv)
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  mem_hyperplane_iff_rep)

section UnbalancedHelpers

private lemma fin2_monomial_prod {K : Type*} [CommSemiring K] (n : Fin 2 →₀ ℕ) :
    (n.prod fun i e ↦ (X i : MvPolynomial (Fin 2) K) ^ e) = X 0 ^ n 0 * X 1 ^ n 1 := by
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
    Fin.prod_univ_two]

private lemma linearPoly_fin2_eq {K : Type*} [CommSemiring K] (α : Dual K (Fin 2 → K)) :
    linearPoly α = C (α (Pi.single 0 1)) * X 0 + C (α (Pi.single 1 1)) * X 1 := by
  rw [linearPoly_def, Fin.sum_univ_two]

private lemma fin2_homog_deg {K : Type*} [CommSemiring K] {p : MvPolynomial (Fin 2) K} {d : ℕ}
    (hp : p.IsHomogeneous d) {m : Fin 2 →₀ ℕ} (hm : m ∈ p.support) : m 0 + m 1 = d := by
  have h1 := hp (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
  simpa using h1

private lemma prime_dvd_finset_prod' {R ι : Type*} [CommSemiring R] {p : R} (hp : Prime p)
    (s : Finset ι) (f : ι → R) : p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h)
  | insert a s ha ih => rw [Finset.prod_insert ha, hp.dvd_mul, ih]; simp

private lemma prime_pow_dvd_of_dvd_mul_not_dvd' {R : Type*} [CommRing R] [IsDomain R]
    {p a b : R} (hp : Prime p) (hnb : ¬ p ∣ b) : ∀ {m : ℕ}, p ^ m ∣ a * b → p ^ m ∣ a
  | 0, _ => by simp
  | m + 1, hdvd => by
    obtain ⟨a', rfl⟩ := (hp.dvd_or_dvd (dvd_trans ⟨p ^ m, pow_succ' p m⟩ hdvd)).resolve_right hnb
    obtain ⟨c, hc⟩ := hdvd
    obtain ⟨d, rfl⟩ := prime_pow_dvd_of_dvd_mul_not_dvd' hp hnb (m := m)
      ⟨c, mul_left_cancel₀ hp.ne_zero (by rw [← mul_assoc, hc, pow_succ']; ring)⟩
    exact ⟨d, by rw [pow_succ']; ring⟩

private lemma prod_pow_dvd_of_forall_pow_dvd' {R ι : Type*} [CommRing R] [IsDomain R]
    {s : Finset ι} {f : ι → R} {k : ι → ℕ} {q : R}
    (hp : ∀ i ∈ s, Prime (f i)) (hnd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ f i ∣ f j)
    (hdvd : ∀ i ∈ s, f i ^ k i ∣ q) : (∏ i ∈ s, f i ^ k i) ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨r, rfl⟩ := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij ↦ hnd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    have hap := hp a (Finset.mem_insert_self a s)
    have hna : ¬ f a ∣ ∏ i ∈ s, f i ^ k i := by
      rw [prime_dvd_finset_prod' hap]; rintro ⟨j, hj, hdiv⟩
      exact hnd a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun h ↦ ha (h ▸ hj)) (hap.dvd_of_dvd_pow hdiv)
    obtain ⟨t, rfl⟩ := prime_pow_dvd_of_dvd_mul_not_dvd' hap hna
      (mul_comm (∏ i ∈ s, f i ^ k i) r ▸ hdvd a (Finset.mem_insert_self a s))
    exact ⟨t, by ring⟩

private lemma isHomogeneous_of_dvd_isHomogeneous' {K σ : Type*} [CommRing K]
    {a b : MvPolynomial σ K} {da db : ℕ} (ha : a.IsHomogeneous da) (hb : b.IsHomogeneous db)
    (hdvd : a ∣ b) : ∃ q : MvPolynomial σ K, q.IsHomogeneous (db - da) ∧ b = a * q := by
  classical
  by_cases hb0 : b = 0
  · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, by simp [hb0]⟩
  obtain ⟨r, rfl⟩ := hdvd
  refine ⟨MvPolynomial.homogeneousComponent (db - da) r,
    MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
  have hsum : a * r = ∑ k ∈ Finset.range (r.totalDegree + 1),
      a * MvPolynomial.homogeneousComponent k r := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := r)]
    rw [Finset.mul_sum]
  have hcomp := congrArg (MvPolynomial.homogeneousComponent db) hsum
  rw [MvPolynomial.homogeneousComponent_of_mem hb, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    map_sum] at hcomp
  have hterm : ∀ k ∈ Finset.range (r.totalDegree + 1),
      MvPolynomial.homogeneousComponent db (a * MvPolynomial.homogeneousComponent k r) =
        if k = db - da ∧ da ≤ db then a * MvPolynomial.homogeneousComponent (db - da) r
        else 0 := by
    intro k _
    rw [MvPolynomial.homogeneousComponent_of_mem
      (ha.mul (MvPolynomial.homogeneousComponent_isHomogeneous k r))]
    split_ifs with h1 h2 h2
    · obtain ⟨rfl, _⟩ := h2; rfl
    · exfalso; apply h2; exact ⟨by omega, by omega⟩
    · exfalso; apply h1; omega
    · rfl
  rw [Finset.sum_congr rfl hterm] at hcomp
  by_cases hcond : db - da ∈ Finset.range (r.totalDegree + 1) ∧ da ≤ db
  · rw [Finset.sum_eq_single (db - da)] at hcomp
    · simpa [hcond.1, hcond.2] using hcomp
    · intro k _ hkne; simp [hkne]
    · intro hnot; exact (hnot hcond.1).elim
  · exfalso
    have hzero : (∑ x ∈ Finset.range (r.totalDegree + 1),
        if x = db - da ∧ da ≤ db then a * MvPolynomial.homogeneousComponent (db - da) r else 0) =
        0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr ?_
      rintro ⟨rfl, hda⟩
      exact False.elim (hcond ⟨hk, hda⟩)
    rw [hzero] at hcomp
    exact hb0 hcomp

end UnbalancedHelpers

/-! ### 1. Balanced, Unbalanced, and Small-Multiplicity Multiarrangements -/

section StructureTheorems

variable {K V : Type*} [Field K]

/-- A `2`-dimensional multiarrangement `(A, k)` is *balanced* if every hyperplane satisfies
`2 * k H < ∑ J ∈ A, k J` (strictly less than half the total multiplicity). -/
def IsBalancedMultiCentral [AddCommGroup V] [Module K V]
    (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) : Prop :=
  ∀ H ∈ A, 2 * k H < ∑ J ∈ A, k J

@[simp, grind =]
theorem isBalancedMultiCentral_iff [AddCommGroup V] [Module K V]
    (A : Finset (ℙ K (Dual K V))) (k : ℙ K (Dual K V) → ℕ) :
    IsBalancedMultiCentral A k ↔ ∀ H ∈ A, 2 * k H < ∑ J ∈ A, k J :=
  Iff.rfl

private noncomputable def dehomogFin2 :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 1)

@[simp]
private lemma dehomogFin2_X0 :
    dehomogFin2 (K := K) (X 0) = Polynomial.X := by
  simp [dehomogFin2]

@[simp]
private lemma dehomogFin2_X1 :
    dehomogFin2 (K := K) (X 1) = 1 := by
  simp [dehomogFin2]

private lemma dehomogFin2_C (c : K) :
    dehomogFin2 (K := K) (C c) = Polynomial.C c := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_eq]

private lemma dehomogFin2_eq_zero_of_isHomogeneous
    {p : MvPolynomial (Fin 2) K} {d : ℕ} (hp : p.IsHomogeneous d)
    (h : dehomogFin2 p = 0) : p = 0 := by
  classical
  ext m
  by_cases hm : m 0 + m 1 = d
  · have hcoef : (dehomogFin2 p).coeff (m 0) = p.coeff m := by
      have hterm : ∀ n ∈ p.support,
          (dehomogFin2 (MvPolynomial.monomial n (p.coeff n))).coeff (m 0) =
            if n = m then p.coeff n else 0 := by
        intro n hn
        have hnd : n 0 + n 1 = d := fin2_homog_deg hp hn
        rw [MvPolynomial.monomial_eq, fin2_monomial_prod, map_mul, map_mul, map_pow, map_pow,
          dehomogFin2_C, dehomogFin2_X0, dehomogFin2_X1, one_pow, mul_one,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with h1 h2 h2
        · subst h2; simp
        · exfalso; apply h2
          exact Finsupp.ext fun i ↦ by
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact h1.symm
            · rw [Fin.eq_zero j]; change n 1 = m 1; omega
        · exfalso; apply h1; subst h2; rfl
        · rw [mul_zero]
      rw [MvPolynomial.as_sum p, map_sum, Polynomial.finsetSum_coeff, Finset.sum_congr rfl hterm]
      by_cases hmem : m ∈ p.support
      · simp [hmem]
      · simp [hmem, MvPolynomial.notMem_support_iff.mp hmem]
    rw [h, Polynomial.coeff_zero] at hcoef
    simpa using hcoef.symm
  · rw [AddMonoidAlgebra.coeff_zero]
    by_contra hc
    exact hm (fin2_homog_deg hp (MvPolynomial.mem_support_iff.mpr hc))

private lemma dehomogFin2_natDegree_le {p : MvPolynomial (Fin 2) K} {d : ℕ}
    (hp : p.IsHomogeneous d) : (dehomogFin2 p).natDegree ≤ d := by
  classical
  rw [MvPolynomial.as_sum p, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hmdeg : m 0 + m 1 = d := fin2_homog_deg hp hm
  rw [MvPolynomial.monomial_eq, fin2_monomial_prod, map_mul, map_mul, map_pow, map_pow,
    dehomogFin2_C, dehomogFin2_X0, dehomogFin2_X1, one_pow, mul_one]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  omega

private noncomputable def homogFin2 (d : ℕ) (f : Polynomial K) : MvPolynomial (Fin 2) K :=
  ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * X 0 ^ i * X 1 ^ (d - i)

private lemma isHomogeneous_homogFin2 (d : ℕ) (f : Polynomial K) :
    (homogFin2 d f).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h0 : (C (f.coeff i) * X 0 ^ i : MvPolynomial (Fin 2) K).IsHomogeneous i := by
    simpa [zero_add, one_mul] using
      (MvPolynomial.isHomogeneous_C (Fin 2) (f.coeff i)).mul
        ((MvPolynomial.isHomogeneous_X K (0 : Fin 2)).pow i)
  have h1 : (X 1 ^ (d - i) : MvPolynomial (Fin 2) K).IsHomogeneous (d - i) := by
    simpa [one_mul] using (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).pow (d - i)
  simpa [Nat.add_sub_cancel' hi_le] using h0.mul h1

private lemma dehomogFin2_homogFin2 {d : ℕ} {f : Polynomial K} (hf : f.natDegree ≤ d) :
    dehomogFin2 (homogFin2 d f) = f := by
  rw [homogFin2, map_sum]
  have hterm : ∑ i ∈ Finset.range (d + 1),
      dehomogFin2 (C (f.coeff i) * X 0 ^ i * X 1 ^ (d - i)) =
      ∑ i ∈ Finset.range (d + 1), Polynomial.C (f.coeff i) * Polynomial.X ^ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [map_mul, map_pow]
  rw [hterm]
  ext n
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n < d + 1
  · rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hin
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hin.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hn))
  · have hlt : f.natDegree < n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i ≠ n := by rw [Finset.mem_range] at hi; omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hi'.symm]

private lemma homogFin2_dehomogFin2 {p : MvPolynomial (Fin 2) K} {d : ℕ}
    (hp : p.IsHomogeneous d) : homogFin2 d (dehomogFin2 p) = p := by
  refine sub_eq_zero.mp (dehomogFin2_eq_zero_of_isHomogeneous
    ((isHomogeneous_homogFin2 d _).sub hp) ?_)
  rw [map_sub, dehomogFin2_homogFin2 (dehomogFin2_natDegree_le hp), sub_self]

private lemma homogFin2_mul {da db : ℕ} {a b : Polynomial K}
    (ha : a.natDegree ≤ da) (hb : b.natDegree ≤ db) :
    homogFin2 (da + db) (a * b) = homogFin2 da a * homogFin2 db b := by
  refine sub_eq_zero.mp (dehomogFin2_eq_zero_of_isHomogeneous
    ((isHomogeneous_homogFin2 (da + db) _).sub
      ((isHomogeneous_homogFin2 da a).mul (isHomogeneous_homogFin2 db b))) ?_)
  have hab : (a * b).natDegree ≤ da + db :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ha hb)
  rw [map_sub, map_mul, dehomogFin2_homogFin2 hab, dehomogFin2_homogFin2 ha,
    dehomogFin2_homogFin2 hb, sub_self]

private lemma fin2_homog_dvd_iff_dehomog {a b : MvPolynomial (Fin 2) K} {da db : ℕ}
    (ha : a.IsHomogeneous da) (hb : b.IsHomogeneous db) (hle : da ≤ db)
    (hna : ¬ ((X 1 : MvPolynomial (Fin 2) K) ∣ a)) :
    a ∣ b ↔ dehomogFin2 a ∣ dehomogFin2 b := by
  constructor
  · intro h; exact map_dvd dehomogFin2 h
  · rintro ⟨q, hq⟩
    have ha_deg : (dehomogFin2 a).natDegree = da := by
      refine le_antisymm (dehomogFin2_natDegree_le ha) ?_
      by_contra hlt
      have hex_m : ∃ m ∈ a.support, m 1 = 0 := by
        by_contra hall; push Not at hall
        apply hna
        rw [MvPolynomial.as_sum a]
        refine Finset.dvd_sum fun m hm ↦ ?_
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hall m hm)
        rw [MvPolynomial.monomial_eq, fin2_monomial_prod, hk, pow_succ]
        exact ⟨C (a.coeff m) * X 0 ^ m 0 * X 1 ^ k, by ring⟩
      obtain ⟨m, hm, hm1⟩ := hex_m
      have hm0 : m 0 = da := by have := fin2_homog_deg ha hm; omega
      have hcoeff_da : (dehomogFin2 a).coeff da ≠ 0 := by
        have hterm : ∀ n ∈ a.support,
            (dehomogFin2 (MvPolynomial.monomial n (a.coeff n))).coeff da =
              if n = m then a.coeff n else 0 := by
          intro n hn
          have hnd : n 0 + n 1 = da := fin2_homog_deg ha hn
          rw [MvPolynomial.monomial_eq, fin2_monomial_prod, map_mul, map_mul, map_pow, map_pow,
            dehomogFin2_C, dehomogFin2_X0, dehomogFin2_X1, one_pow, mul_one,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          split_ifs with h1 h2 h2
          · subst h2; simp
          · exfalso; apply h2
            exact Finsupp.ext fun i ↦ by
              rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
              · omega
              · rw [Fin.eq_zero j]; change n 1 = m 1; omega
          · exfalso; apply h1; subst h2; exact hm0.symm
          · rw [mul_zero]
        rw [MvPolynomial.as_sum a, map_sum, Polynomial.finsetSum_coeff,
          Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hm h]
        exact MvPolynomial.mem_support_iff.mp hm
      have hge := Polynomial.le_natDegree_of_ne_zero hcoeff_da
      omega
    have hq_deg : q.natDegree ≤ db - da := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have ha0 : dehomogFin2 a ≠ 0 := fun h0 ↦ hna (by
          have ha_eq := dehomogFin2_eq_zero_of_isHomogeneous ha h0
          rw [ha_eq]; exact dvd_zero _)
        have hbd := congrArg Polynomial.natDegree hq
        rw [Polynomial.natDegree_mul ha0 hq0, ha_deg] at hbd
        have hdb_le := dehomogFin2_natDegree_le hb
        omega
    refine ⟨homogFin2 (db - da) q, ?_⟩
    rw [← homogFin2_dehomogFin2 hb, ← homogFin2_dehomogFin2 ha, hq,
      ← homogFin2_mul (dehomogFin2_natDegree_le ha) hq_deg, Nat.add_sub_cancel' hle]

private lemma dehomogFin2_linearPoly_eq (α : Dual K (Fin 2 → K)) :
    dehomogFin2 (linearPoly α) =
      Polynomial.C (α (Pi.single 0 1)) * Polynomial.X + Polynomial.C (α (Pi.single 1 1)) := by
  rw [linearPoly_fin2_eq, map_add, map_mul, map_mul, dehomogFin2_C, dehomogFin2_C,
    dehomogFin2_X0, dehomogFin2_X1, mul_one]

private lemma linearPoly_X1_ne_zero :
    (LinearMap.proj (R := K) (1 : Fin 2) : Dual K (Fin 2 → K)) ≠ 0 := fun h ↦ by
  have := LinearMap.congr_fun h (Pi.single 1 (1 : K)); simp at this

private lemma not_X1_dvd_linearPoly_of_ne
    {H : ℙ K (Dual K (Fin 2 → K))}
    (hH : H ≠ Projectivization.mk K (LinearMap.proj (R := K) (1 : Fin 2)) linearPoly_X1_ne_zero) :
    ¬ ((X 1 : MvPolynomial (Fin 2) K) ∣ linearPoly H.rep) := by
  rintro ⟨q, hq⟩
  have hirr : Irreducible (X 1 : MvPolynomial (Fin 2) K) := by
    simpa [linearPoly_proj] using irreducible_linearPoly (K := K) (σ := Fin 2) linearPoly_X1_ne_zero
  have hassoc : Associated (linearPoly (LinearMap.proj (R := K) (1 : Fin 2)))
      (linearPoly H.rep) := by
    rw [linearPoly_proj]
    exact hirr.associated_of_dvd (irreducible_linearPoly H.rep_ne_zero) ⟨q, hq⟩
  rw [associated_linearPoly_iff linearPoly_X1_ne_zero H.rep_ne_zero, H.mk_rep] at hassoc
  exact hH hassoc.symm

private lemma dehomogFin2_linearPoly_natDegree_eq_one
    {H : ℙ K (Dual K (Fin 2 → K))}
    (hH : H ≠ Projectivization.mk K (LinearMap.proj (R := K) (1 : Fin 2)) linearPoly_X1_ne_zero) :
    (dehomogFin2 (linearPoly H.rep)).natDegree = 1 := by
  rw [dehomogFin2_linearPoly_eq]
  have ha0 : H.rep (Pi.single 0 1) ≠ 0 := by
    intro h0
    apply not_X1_dvd_linearPoly_of_ne hH
    rw [linearPoly_fin2_eq, h0, map_zero, zero_mul, zero_add]
    exact dvd_mul_left _ _
  have hcdeg : (Polynomial.C (H.rep (Pi.single 1 1))).natDegree <
      (Polynomial.C (H.rep (Pi.single 0 1)) * Polynomial.X).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ ha0]
    exact one_pos
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hcdeg, Polynomial.natDegree_C_mul_X _ ha0]

private lemma dehomogFin2_linearPoly_isCoprime
    {H₁ H₂ : ℙ K (Dual K (Fin 2 → K))} (hne : H₁ ≠ H₂)
    (h1 : H₁ ≠ Projectivization.mk K (LinearMap.proj (R := K) (1 : Fin 2)) linearPoly_X1_ne_zero) :
    IsCoprime (dehomogFin2 (linearPoly H₁.rep)) (dehomogFin2 (linearPoly H₂.rep)) := by
  have hi1 : Irreducible (dehomogFin2 (linearPoly H₁.rep)) :=
    Polynomial.irreducible_of_degree_eq_one
      (Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos |>.mpr
        (dehomogFin2_linearPoly_natDegree_eq_one h1))
  refine hi1.coprime_iff_not_dvd.mpr fun hdvd ↦ hne ?_
  have hdvd_mv : linearPoly H₁.rep ∣ linearPoly H₂.rep :=
    (fin2_homog_dvd_iff_dehomog (isHomogeneous_linearPoly H₁.rep) (isHomogeneous_linearPoly H₂.rep)
      le_rfl (not_X1_dvd_linearPoly_of_ne h1)).mpr hdvd
  have hassoc := (irreducible_linearPoly H₁.rep_ne_zero).associated_of_dvd
    (irreducible_linearPoly H₂.rep_ne_zero) hdvd_mv
  rwa [associated_linearPoly_iff H₁.rep_ne_zero H₂.rep_ne_zero, H₁.mk_rep, H₂.mk_rep] at hassoc

private lemma natDegree_prod_linearPoly_pow
    (s : Finset (ℙ K (Dual K (Fin 2 → K)))) (e : ℙ K (Dual K (Fin 2 → K)) → ℕ)
    (hnot : ∀ H ∈ s,
      H ≠ Projectivization.mk K (LinearMap.proj (R := K) (1 : Fin 2)) linearPoly_X1_ne_zero) :
    (∏ H ∈ s, dehomogFin2 (linearPoly H.rep) ^ e H).natDegree = ∑ H ∈ s, e H := by
  have hne : ∀ H ∈ s, dehomogFin2 (linearPoly H.rep) ^ e H ≠ 0 := fun H hH hpow ↦ by
    have hdeg := dehomogFin2_linearPoly_natDegree_eq_one (hnot H hH)
    rw [eq_zero_of_pow_eq_zero hpow, Polynomial.natDegree_zero] at hdeg
    exact one_ne_zero hdeg.symm
  rw [Polynomial.natDegree_prod s _ hne]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  rw [Polynomial.natDegree_pow, dehomogFin2_linearPoly_natDegree_eq_one (hnot H hH), mul_one]

private lemma poly_crt_finset {R ι : Type*} [EuclideanDomain R]
    (s : Finset ι) (m : ι → R) (r : ι → R)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (m i) (m j)) :
    ∃ x : R, ∀ i ∈ s, m i ∣ x - r i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun i hi ↦ False.elim (Finset.notMem_empty i hi)⟩
  | insert a s ha ih =>
    obtain ⟨x₀, hx₀⟩ := ih fun i hi j hj hij ↦
      hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hcop_prod : IsCoprime (m a) (∏ i ∈ s, m i) :=
      IsCoprime.prod_right fun i hi ↦
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    obtain ⟨u, v, huv⟩ := hcop_prod
    refine ⟨x₀ + (r a - x₀) * (v * ∏ i ∈ s, m i), fun i hi ↦ ?_⟩
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | his
    · have hsub : x₀ + (r i - x₀) * (v * ∏ j ∈ s, m j) - r i =
          (r i - x₀) * (v * ∏ j ∈ s, m j - 1) := by ring
      have hv1 : v * ∏ j ∈ s, m j - 1 = -(u * m i) := by
        calc v * ∏ j ∈ s, m j - 1 = u * m i + v * ∏ j ∈ s, m j - 1 - u * m i := by ring
          _ = 1 - 1 - u * m i := by rw [huv]
          _ = -(u * m i) := by ring
      rw [hsub, hv1]
      exact ⟨-(r i - x₀) * u, by ring⟩
    · have h1 : m i ∣ x₀ - r i := hx₀ i his
      have h2 : m i ∣ (r a - x₀) * (v * ∏ j ∈ s, m j) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m his) _) _
      have heq : x₀ + (r a - x₀) * (v * ∏ j ∈ s, m j) - r i =
          (x₀ - r i) + (r a - x₀) * (v * ∏ j ∈ s, m j) := by ring
      rw [heq]
      exact dvd_add h1 h2

private lemma unbalanced_coord_exponents
    [DecidableEq (ℙ K (Dual K (Fin 2 → K)))]
    (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (k : ℙ K (Dual K (Fin 2 → K)) → ℕ)
    {H₀ : ℙ K (Dual K (Fin 2 → K))} (hH₀ : H₀ ∈ A)
    (hH₀_eq : H₀ = Projectivization.mk K (LinearMap.proj (R := K) (0 : Fin 2)) (fun h ↦ by
      have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp at this))
    (hle : ∑ J ∈ A.erase H₀, k J ≤ k H₀) :
    multiExponents A k = {k H₀, ∑ J ∈ A.erase H₀, k J} := by
  set d₀ : ℕ := k H₀
  set d₁ : ℕ := ∑ J ∈ A.erase H₀, k J
  have hsum_split : ∑ J ∈ A, k J = d₀ + d₁ := by
    rw [← Finset.add_sum_erase A k hH₀]
  have h0ne : (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp at this
  let H₁ : ℙ K (Dual K (Fin 2 → K)) :=
    Projectivization.mk K (LinearMap.proj (R := K) (1 : Fin 2)) linearPoly_X1_ne_zero
  have h0_not_X1 : H₀ ≠ H₁ := by
    intro heq
    have hmem : (Pi.single 1 (1 : K) : Fin 2 → K) ∈ hyperplane H₀ := by
      rw [hH₀_eq, hyperplane_mk, LinearMap.mem_ker, LinearMap.proj_apply]
      simp
    rw [heq, hyperplane_mk, LinearMap.mem_ker, LinearMap.proj_apply] at hmem
    simp at hmem
  let A_rem : Finset (ℙ K (Dual K (Fin 2 → K))) := (A.erase H₀).erase H₁
  have hrem_ne1 : ∀ J ∈ A_rem, J ≠ H₁ := fun J hJ ↦ Finset.ne_of_mem_erase hJ
  have hrem_ne0 : ∀ J ∈ A_rem, J ≠ H₀ := fun J hJ ↦
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hJ)
  set m1 : ℕ := if H₁ ∈ A then k H₁ else 0
  set d_rem : ℕ := ∑ J ∈ A_rem, k J
  have hd₁_eq : d₁ = m1 + d_rem := by
    by_cases hH₁A : H₁ ∈ A
    · have hH₁E : H₁ ∈ A.erase H₀ := Finset.mem_erase.mpr ⟨h0_not_X1.symm, hH₁A⟩
      rw [show d₁ = ∑ J ∈ A.erase H₀, k J from rfl, ← Finset.add_sum_erase (A.erase H₀) k hH₁E]
      simp [m1, hH₁A, A_rem, d_rem]
    · have hArem : A_rem = A.erase H₀ := Finset.erase_eq_of_notMem fun h ↦
        hH₁A (Finset.mem_of_mem_erase h)
      simp [m1, hH₁A, d₁, d_rem, hArem]
  have hQ'_rem_deg : (∏ J ∈ A_rem, dehomogFin2 (linearPoly J.rep) ^ k J).natDegree = d_rem :=
    natDegree_prod_linearPoly_pow A_rem k hrem_ne1
  set P : Polynomial K := ∏ J ∈ A_rem, dehomogFin2 (linearPoly J.rep) ^ k J
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun J hJ hpow ↦ by
    have hd := dehomogFin2_linearPoly_natDegree_eq_one (hrem_ne1 J hJ)
    have h0 : dehomogFin2 (linearPoly J.rep) = 0 := eq_zero_of_pow_eq_zero hpow
    rw [h0, Polynomial.natDegree_zero] at hd; exact one_ne_zero hd.symm
  have hb_ne0 : ∀ J ∈ A_rem, J.rep (Pi.single 1 1) ≠ 0 := by
    intro J hJ h0
    apply hrem_ne0 J hJ
    apply hyperplane_injective; ext w
    have hlin : linearPoly J.rep = C (J.rep (Pi.single 0 1)) * X 0 := by
      rw [linearPoly_fin2_eq, h0, map_zero, zero_mul, add_zero]
    have ha0 : J.rep (Pi.single 0 1) ≠ 0 := fun ha ↦
      J.rep_ne_zero (linearPoly_injective (by rw [hlin, ha, map_zero, zero_mul, linearPoly_zero]))
    have hd1 : J.rep w = J.rep (Pi.single 0 1) * w 0 := by
      have hw : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hw, map_add, map_smul, map_smul, h0]
      simp [mul_comm]
    rw [mem_hyperplane_iff_rep, hd1, mul_eq_zero, or_iff_right ha0,
      hH₀_eq, hyperplane_mk, LinearMap.mem_ker, LinearMap.proj_apply]
  have hcrt : ∃ h : Polynomial K, h.natDegree ≤ d₀ - m1 ∧
      ∀ J ∈ A_rem, dehomogFin2 (linearPoly J.rep) ^ k J ∣
        Polynomial.C (J.rep (Pi.single 0 1)) * Polynomial.X ^ d₀ +
          Polynomial.C (J.rep (Pi.single 1 1)) * h := by
    have hcop_rem : ∀ i ∈ A_rem, ∀ j ∈ A_rem, i ≠ j →
        IsCoprime (dehomogFin2 (linearPoly i.rep) ^ k i)
          (dehomogFin2 (linearPoly j.rep) ^ k j) :=
      fun i hi j hj hij ↦ (dehomogFin2_linearPoly_isCoprime hij (hrem_ne1 i hi)).pow
    obtain ⟨h0, hh0⟩ := poly_crt_finset A_rem
      (fun J ↦ dehomogFin2 (linearPoly J.rep) ^ k J)
      (fun J ↦ Polynomial.C (-(J.rep (Pi.single 0 1)) / (J.rep (Pi.single 1 1))) *
        Polynomial.X ^ d₀)
      hcop_rem
    refine ⟨h0 % P, ?_, fun J hJ ↦ ?_⟩
    · by_cases hdrem0 : d_rem = 0
      · have hPdeg : P.natDegree = 0 := hQ'_rem_deg.trans hdrem0
        have hrem0 : h0 % P = 0 := by
          obtain ⟨c, hPc⟩ := Polynomial.natDegree_eq_zero.mp hPdeg
          rw [← hPc]
          have hC : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
            intro hc; apply hP0; rw [← hPc, hc, map_zero]))
          exact EuclideanDomain.mod_eq_zero.mpr hC.dvd
        rw [hrem0, Polynomial.natDegree_zero]
        exact Nat.zero_le _
      · have hlt : (h0 % P).natDegree < P.natDegree :=
          Polynomial.natDegree_mod_lt h0 (by rw [hQ'_rem_deg]; exact hdrem0)
        omega
    · have hdvd_J : dehomogFin2 (linearPoly J.rep) ^ k J ∣ P := Finset.dvd_prod_of_mem _ hJ
      have hdvd_mod : dehomogFin2 (linearPoly J.rep) ^ k J ∣ (h0 % P) - h0 := by
        have hdivmod := EuclideanDomain.div_add_mod h0 P
        have heq : h0 % P - h0 = -(P * (h0 / P)) := by
          calc h0 % P - h0 = h0 % P - (P * (h0 / P) + h0 % P) := by rw [hdivmod]
            _ = -(P * (h0 / P)) := by ring
        rw [heq]
        exact dvd_neg.mpr (dvd_mul_of_dvd_left hdvd_J _)
      have hh_cong : dehomogFin2 (linearPoly J.rep) ^ k J ∣
          (h0 % P) - Polynomial.C (-(J.rep (Pi.single 0 1)) / (J.rep (Pi.single 1 1))) *
            Polynomial.X ^ d₀ := by
        have hdiff : (h0 % P) -
            Polynomial.C (-(J.rep (Pi.single 0 1)) / (J.rep (Pi.single 1 1))) *
              Polynomial.X ^ d₀ =
            ((h0 % P) - h0) + (h0 -
              Polynomial.C (-(J.rep (Pi.single 0 1)) / (J.rep (Pi.single 1 1))) *
                Polynomial.X ^ d₀) := by ring
        rw [hdiff]
        exact dvd_add hdvd_mod (hh0 J hJ)
      have hmul := dvd_mul_of_dvd_right hh_cong (Polynomial.C (J.rep (Pi.single 1 1)))
      have heq_mul : Polynomial.C (J.rep (Pi.single 1 1)) * ((h0 % P) -
          Polynomial.C (-(J.rep (Pi.single 0 1)) / (J.rep (Pi.single 1 1))) *
            Polynomial.X ^ d₀) =
          Polynomial.C (J.rep (Pi.single 0 1)) * Polynomial.X ^ d₀ +
            Polynomial.C (J.rep (Pi.single 1 1)) * (h0 % P) := by
        rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul,
          mul_div_cancel₀ _ (hb_ne0 J hJ), Polynomial.C_neg, neg_mul, sub_neg_eq_add,
          add_comm]
      rwa [heq_mul] at hmul
  obtain ⟨hpoly, hh_deg, hh_dvd⟩ := hcrt
  have hm1_le_d0 : m1 ≤ d₀ := by omega
  let r : MvPolynomial (Fin 2) K := X 1 ^ m1 * homogFin2 (d₀ - m1) hpoly
  have hr_hom : r.IsHomogeneous d₀ := by
    have h1 : ((X 1 : MvPolynomial (Fin 2) K) ^ m1).IsHomogeneous m1 := by
      simpa [one_mul] using (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).pow m1
    simpa [Nat.add_sub_cancel' hm1_le_d0] using h1.mul (isHomogeneous_homogFin2 (d₀ - m1) hpoly)
  let Q' : MvPolynomial (Fin 2) K := ∏ J ∈ A.erase H₀, linearPoly J.rep ^ k J
  have hQ'_hom : Q'.IsHomogeneous d₁ :=
    MvPolynomial.IsHomogeneous.prod (A.erase H₀) (fun J ↦ linearPoly J.rep ^ k J) k
      fun J _ ↦ by simpa [one_mul] using (isHomogeneous_linearPoly J.rep).pow (k J)
  let θ₀ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    (X 0 ^ d₀ : MvPolynomial (Fin 2) K) • pderiv (R := K) 0 + r • pderiv (R := K) 1
  let θ₁ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    Q' • pderiv (R := K) 1
  have hθ₀_hom : IsHomogeneousDeriv θ₀ d₀ := by
    rw [isHomogeneousDeriv_iff]; intro i
    fin_cases i
    · simpa [θ₀] using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).pow d₀
    · simpa [θ₀] using hr_hom
  have hθ₁_hom : IsHomogeneousDeriv θ₁ d₁ := by
    rw [isHomogeneousDeriv_iff]; intro i
    fin_cases i
    · simpa [θ₁] using MvPolynomial.isHomogeneous_zero (Fin 2) K d₁
    · simpa [θ₁] using hQ'_hom
  have hθ₀_mem : θ₀ ∈ logDerMultiSubmodule A k := by
    rw [mem_logDerMultiSubmodule_iff]; intro J hJ
    by_cases hJH₀ : J = H₀
    · rw [hJH₀]
      rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq h0ne hH₀_eq.symm, linearPoly_proj]
      simp [θ₀, d₀]
    · have hJE : J ∈ A.erase H₀ := Finset.mem_erase.mpr ⟨hJH₀, hJ⟩
      by_cases hJH₁ : J = H₁
      · subst hJH₁
        rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq linearPoly_X1_ne_zero rfl, linearPoly_proj]
        simp only [θ₀, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          MvPolynomial.pderiv_X, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, mul_one, zero_add, r]
        simp only [m1, hJ, ↓reduceIte]
        exact dvd_mul_right _ _
      · have hJrem : J ∈ A_rem := Finset.mem_erase.mpr ⟨hJH₁, hJE⟩
        have hhom_lhs : (linearPoly J.rep ^ k J).IsHomogeneous (k J) := by
          simpa [one_mul] using (isHomogeneous_linearPoly J.rep).pow (k J)
        have h00 : θ₀ (X 0) = X 0 ^ d₀ := by simp [θ₀]
        have h01 : θ₀ (X 1) = r := by simp [θ₀]
        have hlin_θ₀ : θ₀ (linearPoly J.rep) =
            C (J.rep (Pi.single 0 1)) * X 0 ^ d₀ + C (J.rep (Pi.single 1 1)) * r := by
          rw [deriv_apply_linearPoly, Fin.sum_univ_two, h00, h01]
        have hhom_rhs : (θ₀ (linearPoly J.rep)).IsHomogeneous d₀ := by
          rw [hlin_θ₀]
          have h1 : (C (J.rep (Pi.single 0 1)) * X 0 ^ d₀ :
              MvPolynomial (Fin 2) K).IsHomogeneous d₀ := by
            simpa [zero_add, one_mul] using
              (MvPolynomial.isHomogeneous_C (Fin 2) (J.rep (Pi.single 0 1))).mul
                ((MvPolynomial.isHomogeneous_X K (0 : Fin 2)).pow d₀)
          have h2 : (C (J.rep (Pi.single 1 1)) * r :
              MvPolynomial (Fin 2) K).IsHomogeneous d₀ := by
            simpa [zero_add] using
              (MvPolynomial.isHomogeneous_C (Fin 2) (J.rep (Pi.single 1 1))).mul hr_hom
          exact h1.add h2
        have hle_kJ : k J ≤ d₀ :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hJE).trans hle
        have hna_J : ¬ ((X 1 : MvPolynomial (Fin 2) K) ∣ linearPoly J.rep ^ k J) := by
          intro hdiv
          have hprime1 : Prime (X 1 : MvPolynomial (Fin 2) K) := by
            simpa [linearPoly_proj] using
              prime_linearPoly (K := K) (σ := Fin 2) linearPoly_X1_ne_zero
          exact not_X1_dvd_linearPoly_of_ne (hrem_ne1 J hJrem) (hprime1.dvd_of_dvd_pow hdiv)
        rw [fin2_homog_dvd_iff_dehomog hhom_lhs hhom_rhs hle_kJ hna_J]
        have hev_lhs : dehomogFin2 (linearPoly J.rep ^ k J) =
            dehomogFin2 (linearPoly J.rep) ^ k J :=
          map_pow dehomogFin2 _ _
        have hev_rhs : dehomogFin2 (θ₀ (linearPoly J.rep)) =
            Polynomial.C (J.rep (Pi.single 0 1)) * Polynomial.X ^ d₀ +
              Polynomial.C (J.rep (Pi.single 1 1)) * hpoly := by
          rw [hlin_θ₀, map_add, map_mul, map_mul, map_pow, dehomogFin2_C, dehomogFin2_C,
            dehomogFin2_X0]
          have hder : dehomogFin2 r = hpoly := by
            simp only [r, map_mul, map_pow, dehomogFin2_X1, one_pow, one_mul]
            exact dehomogFin2_homogFin2 hh_deg
          rw [hder]
        rw [hev_lhs, hev_rhs]
        exact hh_dvd J hJrem
  have hθ₁_mem : θ₁ ∈ logDerMultiSubmodule A k := by
    rw [mem_logDerMultiSubmodule_iff]; intro J hJ
    by_cases hJH₀ : J = H₀
    · rw [hJH₀]
      rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq h0ne hH₀_eq.symm, linearPoly_proj]
      simp [θ₁]
    · have hJE : J ∈ A.erase H₀ := Finset.mem_erase.mpr ⟨hJH₀, hJ⟩
      have h10 : θ₁ (X 0) = 0 := by simp [θ₁]
      have h11 : θ₁ (X 1) = Q' := by simp [θ₁]
      rw [deriv_apply_linearPoly, Fin.sum_univ_two, h10, h11, mul_zero, zero_add]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun L ↦ linearPoly L.rep ^ k L) hJE) _
  let θ : Fin 2 → Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    ![θ₀, θ₁]
  let d : Fin 2 → ℕ := ![d₀, d₁]
  have hdet_mat : (saitoMatrix θ).det = X 0 ^ d₀ * Q' := by
    rw [Matrix.det_fin_two]
    have h00 : θ 0 (X 0) = X 0 ^ d₀ := by simp [θ, θ₀]
    have h10 : θ 1 (X 0) = 0 := by simp [θ, θ₁]
    have h11 : θ 1 (X 1) = Q' := by simp [θ, θ₁]
    rw [saitoMatrix_apply, saitoMatrix_apply, saitoMatrix_apply, h00, h10, h11]
    ring
  obtain ⟨u₀, hu₀⟩ :=
    (associated_linearPoly_iff H₀.rep_ne_zero h0ne).mpr (by rw [H₀.mk_rep, hH₀_eq])
  rw [linearPoly_proj] at hu₀
  have hdet_assoc : Associated (saitoMatrix θ).det (multiDefiningPoly A k) := by
    rw [hdet_mat, multiDefiningPoly_def,
      ← Finset.mul_prod_erase A (fun J ↦ linearPoly J.rep ^ k J) hH₀]
    refine ⟨(u₀⁻¹) ^ d₀, ?_⟩
    have hinv : ((u₀ : MvPolynomial (Fin 2) K) * ((u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) :
        MvPolynomial (Fin 2) K)) ^ d₀ = 1 := by
      rw [Units.mul_inv, one_pow]
    calc (X 0 : MvPolynomial (Fin 2) K) ^ d₀ * Q' *
          ((u₀⁻¹ ^ d₀ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K)
        = ((linearPoly H₀.rep * (u₀ : MvPolynomial (Fin 2) K)) ^ d₀) *
            (((u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K) ^ d₀) * Q' := by
          rw [hu₀]; push_cast; ring
      _ = linearPoly H₀.rep ^ d₀ *
            ((u₀ : MvPolynomial (Fin 2) K) *
              ((u₀⁻¹ : (MvPolynomial (Fin 2) K)ˣ) : MvPolynomial (Fin 2) K)) ^ d₀ * Q' := by
          ring
      _ = linearPoly H₀.rep ^ k H₀ * Q' := by rw [hinv, mul_one]
  have hexp := multiExponents_eq_of_saitoBasis (LinearEquiv.refl K (Fin 2 → K))
    (θ := θ) (d := d)
    (fun j ↦ by
      simp only [mapCentral_refl, LinearEquiv.refl_symm, mapDual_refl]
      fin_cases j
      · exact ⟨hθ₀_mem, hθ₀_hom⟩
      · exact ⟨hθ₁_mem, hθ₁_hom⟩)
    (by simp only [mapCentral_refl, LinearEquiv.refl_symm, mapDual_refl]; exact hdet_assoc)
  rw [hexp, show (Finset.univ : Finset (Fin 2)).val = {(0 : Fin 2), 1} by decide]
  simp [d, d₀, d₁]

/-- **Wakefield–Yuzvinsky unbalanced exponents**: if a `2`-dimensional central multiarrangement
`(A, k)` is unbalanced with `H ∈ A` and `∑ J ∈ A, k J ≤ 2 * k H`, then its multi-exponents are
`{k H, ∑ J ∈ A, k J - k H}`. -/
theorem multiExponents_of_unbalanced [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    {H : ℙ K (Dual K V)} (hH : H ∈ A) (hunb : ∑ J ∈ A, k J ≤ 2 * k H) :
    multiExponents A k = {k H, ∑ J ∈ A, k J - k H} := by
  classical
  let e₀ : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
  let H' := mapDual e₀ H
  obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero H'.rep_ne_zero
  let e₁ := shearToCoordEquiv H'.rep i₀ hi₀
  let e₂ : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) := LinearEquiv.funCongrLeft K K (Equiv.swap i₀ 0)
  let e : V ≃ₗ[K] (Fin 2 → K) := e₀.trans (e₁.trans e₂)
  have h0ne : (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : K)); simp at this
  let H₀ := Projectivization.mk K (LinearMap.proj (R := K) (0 : Fin 2)) h0ne
  have heH : mapDual e H = H₀ := by
    apply hyperplane_injective; ext w
    rw [show mapDual e H = mapDual e₂ (mapDual e₁ H') by simp [e, H', mapDual_trans],
      hyperplane_mapDual, hyperplane_mapDual, Submodule.mem_map_equiv, Submodule.mem_map_equiv,
      mem_hyperplane_iff_rep, hyperplane_mk,
      LinearMap.mem_ker, LinearMap.proj_apply]
    have hd := LinearMap.congr_fun (shearToCoordEquiv_dual H'.rep i₀ hi₀) (e₂.symm w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.proj_apply] at hd
    rw [show H'.rep (e₁.symm (e₂.symm w)) = (e₂.symm w) i₀ from hd]
    simp [e₂]
  have hk_eq : (k ∘ mapDual e.symm) H₀ = k H := by
    rw [← heH]; simp [← mapDual_symm]
  have hsum_erase : ∑ J ∈ (mapCentral e A).erase H₀, (k ∘ mapDual e.symm) J =
      ∑ J ∈ A.erase H, k J := by
    rw [← heH, ← mapCentral_erase e A H, mapCentral_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    change k (mapDual e.symm (mapDual e J)) = k J
    rw [← mapDual_symm, Equiv.symm_apply_apply]
  have hle_erase : ∑ J ∈ A.erase H, k J ≤ k H := by
    have := Finset.add_sum_erase A k hH
    omega
  have hH₀_mem : H₀ ∈ mapCentral e A := heH ▸ (mem_mapCentral_iff_exists e).mpr ⟨H, hH, rfl⟩
  have hunb_coord := unbalanced_coord_exponents (mapCentral e A) (k ∘ mapDual e.symm)
    hH₀_mem rfl (by rw [hk_eq, hsum_erase]; exact hle_erase)
  rw [← multiExponents_mapCentral e A k, hunb_coord, hk_eq, hsum_erase]
  have heq : ∑ J ∈ A.erase H, k J = ∑ J ∈ A, k J - k H := by
    have := Finset.add_sum_erase A k hH
    omega
  rw [heq]

/-- **Exponent difference in the unbalanced case**:
if `H ∈ A` and `∑ J ∈ A, k J ≤ 2 * k H`, then `Δ(A, k) = 2 * k H - ∑ J ∈ A, k J`. -/
theorem multiExponentDiff_of_unbalanced [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    {H : ℙ K (Dual K V)} (hH : H ∈ A) (hunb : ∑ J ∈ A, k J ≤ 2 * k H) :
    multiExponentDiff A k = 2 * k H - ∑ J ∈ A, k J := by
  classical
  have hle_sum : k H ≤ ∑ J ∈ A, k J :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hH
  set s := ∑ J ∈ A, k J
  let d : Fin 2 → ℕ := ![k H, s - k H]
  have hexp : multiExponents A k = Finset.univ.val.map d := by
    rw [multiExponents_of_unbalanced hdim hH hunb,
      show (Finset.univ : Finset (Fin 2)).val = {(0 : Fin 2), 1} by decide]
    simp [d, s]
  rw [multiExponentDiff_eq_of_degrees hexp]
  have hd0 : d 0 = k H := rfl
  have hd1 : d 1 = s - k H := rfl
  rw [hd0, hd1]
  split_ifs with h <;> omega

private lemma x0_mul_eq_x1_mul_iff {f g : MvPolynomial (Fin 2) K}
    (h : X 0 * g = X 1 * f) : ∃ q : MvPolynomial (Fin 2) K, f = X 0 * q ∧ g = X 1 * q := by
  have h0ne : (LinearMap.proj (R := K) (0 : Fin 2) : Dual K (Fin 2 → K)) ≠ 0 := fun h0 ↦ by
    have := LinearMap.congr_fun h0 (Pi.single 0 (1 : K)); simp at this
  have hp0 : Prime (X 0 : MvPolynomial (Fin 2) K) := by
    simpa [linearPoly_proj] using prime_linearPoly (K := K) (σ := Fin 2) h0ne
  have hnot0 : ¬ ((X 0 : MvPolynomial (Fin 2) K) ∣ X 1) := by
    intro ⟨r, hr⟩
    have := congrArg (MvPolynomial.eval ![0, 1]) hr
    simp at this
  obtain ⟨q, hqf⟩ := (hp0.dvd_or_dvd ⟨g, h.symm⟩).resolve_left hnot0
  refine ⟨q, hqf, mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) (by rw [h, hqf]; ring)⟩

/-- **Wakefield–Yuzvinsky small-multiplicity exponents**: if a `2`-dimensional central
multiarrangement `(A, k)` satisfies `1 ≤ k H` for all `H ∈ A` and `∑ H ∈ A, k H ≤ 2 * A.card - 2`
(with `2 ≤ A.card`), then `multiExponents A k = {∑ H ∈ A, k H - A.card + 1, A.card - 1}`. -/
theorem multiExponents_of_sum_le [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} {k : ℙ K (Dual K V) → ℕ}
    (hkpos : ∀ H ∈ A, 1 ≤ k H) (hcard : 2 ≤ A.card) (hsum : ∑ H ∈ A, k H ≤ 2 * A.card - 2) :
    multiExponents A k = {∑ H ∈ A, k H - A.card + 1, A.card - 1} := by
  classical
  let e : V ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K V hdim).equivFun
  let B := mapCentral e A
  let m := k ∘ mapDual e.symm
  have hmpos : ∀ H ∈ B, 1 ≤ m H := fun H hH ↦ by
    obtain ⟨J, hJ, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH
    simpa [m, ← mapDual_symm] using hkpos J hJ
  have hBcard : B.card = A.card := card_mapCentral e A
  have hm_sum : ∑ H ∈ B, m H = ∑ H ∈ A, k H := by
    dsimp only [B, m]
    rw [mapCentral_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    change k (mapDual e.symm (mapDual e H)) = k H
    rw [← mapDual_symm, Equiv.symm_apply_apply]
  have hA_card_le_sum : A.card ≤ ∑ H ∈ A, k H := by
    simpa using Finset.card_nsmul_le_sum A k 1 fun H hH ↦ hkpos H hH
  set Q₀ : MvPolynomial (Fin 2) K := ∏ H ∈ B, linearPoly H.rep ^ (m H - 1)
  have hQ₀_hom : Q₀.IsHomogeneous (∑ H ∈ B, (m H - 1)) :=
    MvPolynomial.IsHomogeneous.prod B (fun H ↦ linearPoly H.rep ^ (m H - 1))
      (fun H ↦ m H - 1) fun H _ ↦ by
        simpa [one_mul] using (isHomogeneous_linearPoly H.rep).pow (m H - 1)
  have hdegQ₀ : ∑ H ∈ B, (m H - 1) = ∑ H ∈ A, k H - A.card := by
    have hsum1 : ∑ H ∈ B, m H = (∑ H ∈ B, (m H - 1)) + B.card := by
      calc ∑ H ∈ B, m H = ∑ H ∈ B, ((m H - 1) + 1) :=
            Finset.sum_congr rfl fun H hH ↦ (Nat.sub_add_cancel (hmpos H hH)).symm
        _ = (∑ H ∈ B, (m H - 1)) + ∑ _H ∈ B, 1 := Finset.sum_add_distrib
        _ = (∑ H ∈ B, (m H - 1)) + B.card := by simp
    omega
  have hQ₀_ne : Q₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun H _ ↦
    pow_ne_zero _ (mt linearPoly_eq_zero_iff.mp H.rep_ne_zero)
  let θ₀ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
    Q₀ • eulerDeriv K (Fin 2)
  have hθ₀_deg : IsHomogeneousDeriv θ₀ (∑ H ∈ A, k H - A.card + 1) := by
    have hhom := isHomogeneousDeriv_smul hQ₀_hom
      (isHomogeneousDeriv_eulerDeriv (K := K) (σ := Fin 2))
    rwa [hdegQ₀] at hhom
  have hθ₀_mem : θ₀ ∈ logDerMultiSubmodule B m := by
    rw [mem_logDerMultiSubmodule_iff]; intro H hH
    have heul : linearPoly H.rep ^ 1 ∣ eulerDeriv K (Fin 2) (linearPoly H.rep) := by
      rw [pow_one, eulerDeriv_of_isHomogeneous (isHomogeneous_linearPoly H.rep), one_nsmul]
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← Nat.sub_add_cancel (hmpos H hH), pow_add]
    exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun J ↦ linearPoly J.rep ^ (m J - 1)) hH) heul
  obtain ⟨η, d, hηd, hdet, hsum_d⟩ := exists_homogeneous_basis_fin2 B m
  have hexp_A : multiExponents A k = Finset.univ.val.map d :=
    multiExponents_eq_of_saitoBasis e hηd hdet
  have hpair : (Finset.univ : Finset (Fin 2)).val.map d = {d 0, d 1} := by
    rw [show (Finset.univ : Finset (Fin 2)).val = {(0 : Fin 2), 1} by decide]
    simp
  have hsum_A : ∑ H ∈ A, k H = d 0 + d 1 := by omega
  have hmin_le : min (d 0) (d 1) ≤ ∑ H ∈ A, k H - A.card + 1 := by
    rw [min_deg_le_iff_exists_deriv_fin2 B m hηd hdet]
    refine ⟨θ₀, hθ₀_mem, fun h0 ↦ hQ₀_ne ?_, hθ₀_deg⟩
    have hx := congrArg (fun D ↦ D (X 0)) h0
    simp only [θ₀, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zero_apply,
      eulerDeriv_X, mul_eq_zero, MvPolynomial.X_ne_zero, or_false] at hx
    exact hx
  have hmin_ge : ∑ H ∈ A, k H - A.card + 1 ≤ min (d 0) (d 1) := by
    by_contra hlt
    have hlt_lt : min (d 0) (d 1) < ∑ H ∈ A, k H - A.card + 1 := by omega
    have hlt_card : min (d 0) (d 1) < A.card - 1 := by omega
    obtain ⟨θ, dθ, hθ_mem, hlt_dθ, hlt_dθ2, hθ_ne0, hθ_hom⟩ :
        ∃ (θ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) (dθ : ℕ),
          θ ∈ logDerMultiSubmodule B m ∧ dθ < A.card - 1 ∧
            dθ < ∑ H ∈ A, k H - A.card + 1 ∧ θ ≠ 0 ∧ IsHomogeneousDeriv θ dθ := by
      rcases le_or_gt (d 0) (d 1) with h01 | h10
      · exact ⟨η 0, d 0, (hηd 0).1, by rw [min_eq_left h01] at hlt_card; exact hlt_card,
          by rw [min_eq_left h01] at hlt_lt; exact hlt_lt,
          fun h0 ↦ (linearIndependent_of_det_saitoMatrix_ne_zero fun hd0 ↦
            multiDefiningPoly_ne_zero B m (by
              obtain ⟨u, hu⟩ := hdet; rw [hd0, zero_mul] at hu; exact hu.symm)).ne_zero 0 h0,
          (hηd 0).2⟩
      · exact ⟨η 1, d 1, (hηd 1).1, by rw [min_eq_right h10.le] at hlt_card; exact hlt_card,
          by rw [min_eq_right h10.le] at hlt_lt; exact hlt_lt,
          fun h0 ↦ (linearIndependent_of_det_saitoMatrix_ne_zero fun hd0 ↦
            multiDefiningPoly_ne_zero B m (by
              obtain ⟨u, hu⟩ := hdet; rw [hd0, zero_mul] at hu; exact hu.symm)).ne_zero 1 h0,
          (hηd 1).2⟩
    set W : MvPolynomial (Fin 2) K := X 0 * θ (X 1) - X 1 * θ (X 0)
    have hW_hom : W.IsHomogeneous (dθ + 1) := by
      have h1 := (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).mul
        ((isHomogeneousDeriv_iff.mp hθ_hom) 1)
      have h2 := (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).mul
        ((isHomogeneousDeriv_iff.mp hθ_hom) 0)
      simpa [add_comm] using h1.sub h2
    have hW_dvd : (∏ H ∈ B, linearPoly H.rep) ∣ W := by
      simpa using prod_pow_dvd_of_forall_pow_dvd' (k := fun _ ↦ 1) (s := B)
        (f := fun H ↦ linearPoly H.rep)
        (fun H _ ↦ prime_linearPoly H.rep_ne_zero)
        (fun H₁ _ H₂ _ hne hdiv ↦ hne (by
          have ha := (irreducible_linearPoly H₁.rep_ne_zero).associated_of_dvd
            (irreducible_linearPoly H₂.rep_ne_zero) hdiv
          rwa [associated_linearPoly_iff H₁.rep_ne_zero H₂.rep_ne_zero,
            H₁.mk_rep, H₂.mk_rep] at ha))
        fun H hH ↦ by
          have hH_dvd : linearPoly H.rep ∣ θ (linearPoly H.rep) := by
            have h1 := (pow_dvd_pow (linearPoly H.rep) (hmpos H hH)).trans
              ((mem_logDerMultiSubmodule_iff.mp hθ_mem) H hH)
            rwa [pow_one] at h1
          have hlin_val : θ (linearPoly H.rep) =
              C (H.rep (Pi.single 0 1)) * θ (X 0) + C (H.rep (Pi.single 1 1)) * θ (X 1) := by
            rw [deriv_apply_linearPoly, Fin.sum_univ_two]
          have hid1 : C (H.rep (Pi.single 1 1)) * W =
              X 0 * θ (linearPoly H.rep) - θ (X 0) * linearPoly H.rep := by
            rw [hlin_val, linearPoly_fin2_eq]; dsimp only [W]; ring
          have hid0 : C (H.rep (Pi.single 0 1)) * W =
              linearPoly H.rep * θ (X 1) - X 1 * θ (linearPoly H.rep) := by
            rw [hlin_val, linearPoly_fin2_eq]; dsimp only [W]; ring
          have hdiv1 : linearPoly H.rep ∣ C (H.rep (Pi.single 1 1)) * W :=
            hid1 ▸ dvd_sub (dvd_mul_of_dvd_right hH_dvd _) (dvd_mul_left _ _)
          have hdiv0 : linearPoly H.rep ∣ C (H.rep (Pi.single 0 1)) * W :=
            hid0 ▸ dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hH_dvd _)
          have hne01 : H.rep (Pi.single 0 1) ≠ 0 ∨ H.rep (Pi.single 1 1) ≠ 0 := by
            by_contra hall; push Not at hall
            apply H.rep_ne_zero; apply linearPoly_injective
            rw [linearPoly_fin2_eq, hall.1, hall.2, map_zero, zero_mul, zero_mul, add_zero,
              linearPoly_zero]
          rcases hne01 with ha0 | hb0
          · have hcu : IsUnit (C (H.rep (Pi.single 0 1)) : MvPolynomial (Fin 2) K) :=
              (isUnit_iff_ne_zero.mpr ha0).map (C : K →+* MvPolynomial (Fin 2) K)
            simpa [pow_one] using hcu.dvd_mul_left.mp hdiv0
          · have hcu : IsUnit (C (H.rep (Pi.single 1 1)) : MvPolynomial (Fin 2) K) :=
              (isUnit_iff_ne_zero.mpr hb0).map (C : K →+* MvPolynomial (Fin 2) K)
            simpa [pow_one] using hcu.dvd_mul_left.mp hdiv1
    have hW0 : W = 0 := by
      by_contra hWne
      have hdeg_W : W.totalDegree = dθ + 1 := hW_hom.totalDegree hWne
      have hP_ne : (∏ H ∈ B, linearPoly H.rep) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun H _ ↦ mt linearPoly_eq_zero_iff.mp H.rep_ne_zero
      have hP_hom : (∏ H ∈ B, linearPoly H.rep).IsHomogeneous B.card := by
        simpa using MvPolynomial.IsHomogeneous.prod B (fun H ↦ linearPoly H.rep) (fun _ ↦ 1)
          fun H _ ↦ isHomogeneous_linearPoly H.rep
      have hdeg_P : (∏ H ∈ B, linearPoly H.rep).totalDegree = B.card :=
        hP_hom.totalDegree hP_ne
      obtain ⟨r, hr⟩ := hW_dvd
      have hr0 : r ≠ 0 := fun h0 ↦ hWne (by simp [hr, h0])
      have htd := congrArg MvPolynomial.totalDegree hr
      rw [hdeg_W, MvPolynomial.totalDegree_mul_of_isDomain hP_ne hr0, hdeg_P] at htd
      omega
    obtain ⟨f, hf0, hf1⟩ := x0_mul_eq_x1_mul_iff (sub_eq_zero.mp hW0)
    have hθ_eq : θ = f • eulerDeriv K (Fin 2) := deriv_ext_X fun i ↦ by
      fin_cases i
      · simp [hf0, mul_comm]
      · simp [hf1, mul_comm]
    have hf0_ne : f ≠ 0 := fun h0 ↦ hθ_ne0 (by rw [hθ_eq, h0, zero_smul])
    have hX0_hom : (X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X K (0 : Fin 2)
    have hθ0_hom := (isHomogeneousDeriv_iff.mp hθ_hom) 0
    have h1_le_d : 1 ≤ dθ := by
      have hne0 : θ (X 0) ≠ 0 := by
        rw [hf0]; exact mul_ne_zero (MvPolynomial.X_ne_zero 0) hf0_ne
      have ht := hθ0_hom.totalDegree hne0
      rw [hf0, MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero 0) hf0_ne,
        MvPolynomial.totalDegree_X] at ht
      omega
    obtain ⟨f', hf'_hom, hf'_eq⟩ := isHomogeneous_of_dvd_isHomogeneous' hX0_hom hθ0_hom ⟨f, hf0⟩
    have hf_eq : f = f' := mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) (hf0.symm.trans hf'_eq)
    have hf_hom : f.IsHomogeneous (dθ - 1) := hf_eq ▸ hf'_hom
    have hQ₀_dvd : Q₀ ∣ f := by
      refine prod_pow_dvd_of_forall_pow_dvd' (k := fun H ↦ m H - 1) (s := B)
        (f := fun H ↦ linearPoly H.rep)
        (fun H _ ↦ prime_linearPoly H.rep_ne_zero)
        (fun H₁ _ H₂ _ hne hdiv ↦ hne (by
          have ha := (irreducible_linearPoly H₁.rep_ne_zero).associated_of_dvd
            (irreducible_linearPoly H₂.rep_ne_zero) hdiv
          rwa [associated_linearPoly_iff H₁.rep_ne_zero H₂.rep_ne_zero,
            H₁.mk_rep, H₂.mk_rep] at ha))
        fun H hH ↦ ?_
      have hH_mem := (mem_logDerMultiSubmodule_iff.mp hθ_mem) H hH
      rw [hθ_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        eulerDeriv_of_isHomogeneous (isHomogeneous_linearPoly H.rep), one_nsmul,
        ← Nat.sub_add_cancel (hmpos H hH), pow_add, pow_one] at hH_mem
      exact (mul_dvd_mul_iff_right (mt linearPoly_eq_zero_iff.mp H.rep_ne_zero)).mp hH_mem
    obtain ⟨q, hq⟩ := hQ₀_dvd
    have hq0 : q ≠ 0 := fun h0 ↦ hf0_ne (by simp [hq, h0])
    have htd := congrArg MvPolynomial.totalDegree hq
    rw [hf_hom.totalDegree hf0_ne, MvPolynomial.totalDegree_mul_of_isDomain hQ₀_ne hq0,
      hQ₀_hom.totalDegree hQ₀_ne, hdegQ₀] at htd
    have hsum_k := hlt_dθ2
    omega
  rw [hexp_A, hpair]
  rcases le_or_gt (d 0) (d 1) with h01 | h10
  · have hd0 : d 0 = ∑ H ∈ A, k H - A.card + 1 := by
      have : min (d 0) (d 1) = d 0 := min_eq_left h01
      omega
    have hd1 : d 1 = A.card - 1 := by omega
    rw [hd0, hd1]
  · have hd1 : d 1 = ∑ H ∈ A, k H - A.card + 1 := by
      have : min (d 0) (d 1) = d 1 := min_eq_right h10.le
      omega
    have hd0 : d 0 = A.card - 1 := by omega
    rw [hd0, hd1, Multiset.pair_comm]

end StructureTheorems

end HyperplaneArrangement
