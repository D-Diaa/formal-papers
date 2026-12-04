module

public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.MinusculeSatakeTransform
public import Mathlib.Algebra.Polynomial.Reverse

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Eichler–Shimura Characteristic Polynomials, Reciprocity, and Spherical Satake Factorization

Building on `MinusculeSatakeTransform`, this module defines and analyzes the monic degree-$n$
Eichler–Shimura congruence polynomial and its contragredient dual over an arbitrary ring $A$ and
over the spherical Hecke algebra $\mathcal{H}(\mathrm{GL}_n(F), K_F; R)$:

1. **Abstract Eichler–Shimura congruence polynomial** (`AlgebraicGeometry.eichlerShimuraPoly`):
   $H(q, T; X) = \sum_{j=0}^n (-1)^j q^{\binom{j}{2}} T_j X^{n - j}$ together with coefficient,
   degree, monicity, base-change, and small-rank ($n = 0, 1, 2, 3$) formulas, the quadratic
   Satake exponent identity $2\binom{j}{2} + j(n - j) = j(n - 1)$, and the Satake factorization
   `AlgebraicGeometry.evalSatake_eichlerShimuraPoly`.
2. **Contragredient Eichler–Shimura polynomial and exact reciprocity**
   (`AlgebraicGeometry.dualHeckeCoeffs`, `AlgebraicGeometry.dualEichlerShimuraPoly`):
   for $T^\vee_j = T_{\mathrm{top}}^{-1} T_{n - j}$, proves both the cleared-denominator ring
   reciprocity identity `AlgebraicGeometry.dualEichlerShimuraPoly_mul_eq_reflect_scale` and the
   unit-$q$ formula `AlgebraicGeometry.dualEichlerShimuraPoly_eq_reflect_scale`, plus the inverse
   Satake factorization `AlgebraicGeometry.evalSatake_dualEichlerShimuraPoly`.
3. **Spherical Hecke Eichler–Shimura polynomials** (`Matrix.GeneralLinearGroup`):
   `sphericalEichlerShimuraPoly` and `sphericalDualEichlerShimuraPoly`, proving
   $H_\varpi^\vee(X) = \iota_0(H_\varpi)(X)$ and the universal Satake factorizations
   $S(H_\varpi)(X) = \prod_{i=0}^{n-1}(X - (\sqrt{q_F})^{n-1} X_i)$ and
   $S(H_\varpi^\vee)(X) = \prod_{i=0}^{n-1}(X - (\sqrt{q_F})^{n-1} X_i^{-1})$, together with
   non-vacuity witnesses for $n = 2$ and $n = 3$ ($\mathrm{GL}_2(\mathbb{Q}_2)$ and
   $\mathrm{GL}_3(\mathbb{Q}_5)$).

All declarations are proved unconditionally from standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Finset Polynomial

namespace AlgebraicGeometry

section EichlerShimuraPoly

/-- The monic degree-`n` Eichler–Shimura congruence polynomial
`H(q, T; X) = ∑ j ∈ Finset.range (n + 1), ((-1 : A) ^ j * q ^ (j.choose 2) * T j) * X ^ (n - j)`
in `A[X]`. -/
@[expose] noncomputable def eichlerShimuraPoly {A : Type*} [Ring A] (n : ℕ) (q : A)
    (T : ℕ → A) : A[X] :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.monomial (n - j) ((-1 : A) ^ j * q ^ j.choose 2 * T j)

theorem eichlerShimuraPoly_def {A : Type*} [Ring A] (n : ℕ) (q : A) (T : ℕ → A) :
    eichlerShimuraPoly n q T =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.monomial (n - j) ((-1 : A) ^ j * q ^ j.choose 2 * T j) :=
  rfl

@[simp, grind =]
theorem coeff_eichlerShimuraPoly {A : Type*} [Ring A] (n : ℕ) (q : A) (T : ℕ → A) (k : ℕ) :
    (eichlerShimuraPoly n q T).coeff k =
      if k ≤ n then (-1 : A) ^ (n - k) * q ^ (n - k).choose 2 * T (n - k) else 0 := by
  rw [eichlerShimuraPoly_def, Polynomial.finsetSum_coeff]
  split_ifs with hk
  · rw [Finset.sum_eq_single (n - k)]
    · rw [Nat.sub_sub_self hk, Polynomial.coeff_monomial_same]
    · intro j hj hne
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact Polynomial.coeff_monomial_of_ne _ (by omega)
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact Polynomial.coeff_monomial_of_ne _ (by omega)

theorem coeff_sub_eichlerShimuraPoly {A : Type*} [Ring A] (n : ℕ) (q : A) (T : ℕ → A)
    {j : ℕ} (hj : j ≤ n) :
    (eichlerShimuraPoly n q T).coeff (n - j) = (-1 : A) ^ j * q ^ j.choose 2 * T j := by
  simp [Nat.sub_sub_self hj]

@[grind =]
theorem coeff_lead_eichlerShimuraPoly {A : Type*} [Ring A] (n : ℕ) (q : A) (T : ℕ → A) :
    (eichlerShimuraPoly n q T).coeff n = T 0 := by
  simp

theorem coeff_zero_eichlerShimuraPoly {A : Type*} [Ring A] (n : ℕ) (q : A) (T : ℕ → A) :
    (eichlerShimuraPoly n q T).coeff 0 = (-1 : A) ^ n * q ^ n.choose 2 * T n := by
  simp

theorem degree_eichlerShimuraPoly_le {A : Type*} [Ring A] (n : ℕ) (q : A) (T : ℕ → A) :
    (eichlerShimuraPoly n q T).degree ≤ n := by
  rw [eichlerShimuraPoly_def]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  exact (Polynomial.degree_monomial_le (n - j) _).trans
    (WithBot.coe_le_coe.mpr (Nat.sub_le n j))

theorem natDegree_eichlerShimuraPoly_le {A : Type*} [Ring A] (n : ℕ) (q : A) (T : ℕ → A) :
    (eichlerShimuraPoly n q T).natDegree ≤ n :=
  Polynomial.natDegree_le_of_degree_le (degree_eichlerShimuraPoly_le n q T)

private lemma one_ne_zero_of_nontrivial {A : Type*} [Ring A] [Nontrivial A] :
    (1 : A) ≠ 0 := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  exact hxy (by rw [← one_mul x, ← one_mul y, h, zero_mul, zero_mul])

theorem monic_eichlerShimuraPoly {A : Type*} [Ring A] (n : ℕ) (q : A) {T : ℕ → A}
    (hT0 : T 0 = 1) : (eichlerShimuraPoly n q T).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff]
  have hdeg : (eichlerShimuraPoly n q T).natDegree ≤ n := natDegree_eichlerShimuraPoly_le n q T
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  · rcases eq_or_lt_of_le hdeg with h | h
    · rw [h, coeff_lead_eichlerShimuraPoly, hT0]
    · exfalso
      have hn : (eichlerShimuraPoly n q T).coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt h
      rw [coeff_lead_eichlerShimuraPoly, hT0] at hn
      exact one_ne_zero_of_nontrivial hn

theorem natDegree_eichlerShimuraPoly {A : Type*} [Ring A] [Nontrivial A] (n : ℕ) (q : A)
    {T : ℕ → A} (hT0 : T 0 = 1) :
    (eichlerShimuraPoly n q T).natDegree = n := by
  have hdeg : (eichlerShimuraPoly n q T).degree = n :=
    le_antisymm (degree_eichlerShimuraPoly_le n q T) <| Polynomial.le_degree_of_ne_zero <| by
      rw [coeff_lead_eichlerShimuraPoly, hT0]; exact one_ne_zero_of_nontrivial
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

theorem map_eichlerShimuraPoly {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (n : ℕ) (q : A)
    (T : ℕ → A) :
    (eichlerShimuraPoly n q T).map φ = eichlerShimuraPoly n (φ q) (fun j ↦ φ (T j)) := by
  ext k
  rw [Polynomial.coeff_map, coeff_eichlerShimuraPoly, coeff_eichlerShimuraPoly]
  split_ifs <;> simp

@[simp]
theorem eichlerShimuraPoly_zero {A : Type*} [Ring A] (q : A) {T : ℕ → A} (hT0 : T 0 = 1) :
    eichlerShimuraPoly 0 q T = 1 := by
  rw [eichlerShimuraPoly_def, Finset.range_one, Finset.sum_singleton]
  simp [hT0]

theorem eichlerShimuraPoly_one {A : Type*} [Ring A] (q : A) {T : ℕ → A} (hT0 : T 0 = 1) :
    eichlerShimuraPoly 1 q T = Polynomial.X - Polynomial.C (T 1) := by
  rw [eichlerShimuraPoly_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp [hT0, sub_eq_add_neg, Polynomial.monomial_one_right_eq_X_pow]

theorem eichlerShimuraPoly_two {A : Type*} [Ring A] (q : A) {T : ℕ → A} (hT0 : T 0 = 1) :
    eichlerShimuraPoly 2 q T =
      Polynomial.X ^ 2 - Polynomial.C (T 1) * Polynomial.X + Polynomial.C (q * T 2) := by
  rw [eichlerShimuraPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  have h02 : Nat.choose 0 2 = 0 := rfl
  have h12 : Nat.choose 1 2 = 0 := rfl
  have h22 : Nat.choose 2 2 = 1 := rfl
  rw [h02, h12, h22]
  simp only [Nat.reduceSub, pow_zero, one_mul, hT0, pow_one, even_two, Even.neg_pow, one_pow,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_one, mul_one, neg_mul, map_neg, sub_eq_add_neg,
    add_assoc]

theorem eichlerShimuraPoly_three {A : Type*} [Ring A] (q : A) {T : ℕ → A} (hT0 : T 0 = 1) :
    eichlerShimuraPoly 3 q T =
      Polynomial.X ^ 3 - Polynomial.C (T 1) * Polynomial.X ^ 2 +
        Polynomial.C (q * T 2) * Polynomial.X - Polynomial.C (q ^ 3 * T 3) := by
  rw [eichlerShimuraPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  have h02 : Nat.choose 0 2 = 0 := rfl
  have h12 : Nat.choose 1 2 = 0 := rfl
  have h22 : Nat.choose 2 2 = 1 := rfl
  have h32 : Nat.choose 3 2 = 3 := rfl
  have hn3 : (-1 : A) ^ 3 = -1 := by norm_num
  rw [h02, h12, h22, h32, hn3]
  simp only [Nat.reduceSub, pow_zero, one_mul, hT0, pow_one, even_two, Even.neg_pow, one_pow,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_one, mul_one, neg_mul, map_neg, sub_eq_add_neg,
    add_assoc]

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  have hdvd : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact dvd_mul_of_dvd_left ⟨k, by ring⟩ _
    · exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
  rw [Nat.choose_two_right, Nat.mul_div_cancel' hdvd]

/-- Exact quadratic Satake exponent identity: `2 * j.choose 2 + j * (n - j) = j * (n - 1)`
for all `j ≤ n`. -/
theorem satakeExponentIdentity {j n : ℕ} (hj : j ≤ n) :
    2 * j.choose 2 + j * (n - j) = j * (n - 1) := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · rw [two_mul_choose_two j, ← mul_add]
    congr 1; omega

/-- Variant of the quadratic Satake exponent identity without the factor of `2`:
`j * (j - 1) + j * (n - j) = j * (n - 1)` for `j ≤ n`. -/
theorem satakeExponentIdentity_mul {j n : ℕ} (hj : j ≤ n) :
    j * (j - 1) + j * (n - j) = j * (n - 1) := by
  rw [← two_mul_choose_two j]
  exact satakeExponentIdentity hj

/-- Factoring the Eichler–Shimura polynomial when `T j` evaluates to `sqrtQ^(j*(n-j)) * e_j(x)`:
`∑_{j=0}^n (-1)^j q^{\binom{j}{2}} T_j X^{n-j} = ∏_{i=0}^{n-1} (X - sqrtQ^{n-1} x_i)`. -/
theorem evalSatake_eichlerShimuraPoly {A : Type*} [CommRing A] (n : ℕ) (sqrtQ : A)
    (x : Fin n → A) (T : ℕ → A)
    (hT : ∀ j ≤ n, T j = sqrtQ ^ (j * (n - j)) * (Finset.univ.val.map x).esymm j) :
    eichlerShimuraPoly n (sqrtQ ^ 2) T =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (sqrtQ ^ (n - 1) * x i)) := by
  have hprod :
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (sqrtQ ^ (n - 1) * x i)) =
        ((Finset.univ.val.map fun i : Fin n ↦ sqrtQ ^ (n - 1) * x i).map
          fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
  rw [hprod]
  ext k
  rw [coeff_eichlerShimuraPoly]
  have hcard : (Finset.univ.val.map fun i : Fin n ↦ sqrtQ ^ (n - 1) * x i).card = n := by simp
  split_ifs with hk
  · rw [_root_.Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact hk), hcard]
    have hmap : (Finset.univ.val.map fun i : Fin n ↦ sqrtQ ^ (n - 1) * x i) =
        (Finset.univ.val.map x).map (sqrtQ ^ (n - 1) • ·) := by
      rw [Multiset.map_map]; simp
    rw [hmap, ← _root_.Multiset.pow_smul_esymm (sqrtQ ^ (n - 1)) (n - k) (Finset.univ.val.map x),
      hT (n - k) (Nat.sub_le n k), smul_eq_mul, mul_assoc ((-1 : A) ^ (n - k))]
    congr 1; rw [← mul_assoc]; congr 1
    rw [← pow_mul, ← pow_add, satakeExponentIdentity (Nat.sub_le n k),
      mul_comm (n - k) (n - 1), pow_mul]
  · have hdeg :
        (((Finset.univ.val.map fun i : Fin n ↦ sqrtQ ^ (n - 1) * x i).map
          fun t ↦ Polynomial.X - Polynomial.C t).prod).degree ≤ (n : WithBot ℕ) := by
      rw [← hprod]
      refine (Polynomial.degree_prod_le _ _).trans ?_
      simpa using Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) ↦
        Polynomial.degree_X_sub_C_le (sqrtQ ^ (n - 1) * x i)
    have hlt : (((Finset.univ.val.map fun i : Fin n ↦ sqrtQ ^ (n - 1) * x i).map
        fun t ↦ Polynomial.X - Polynomial.C t).prod).degree < (k : WithBot ℕ) :=
      lt_of_le_of_lt hdeg (Nat.cast_lt.mpr (Nat.not_le.mp hk))
    exact (Polynomial.coeff_eq_zero_of_degree_lt hlt).symm

end EichlerShimuraPoly

section DualEichlerShimuraPoly

/-- Dual/contragredient Hecke coefficients `T^∨_j = TtopInv * T (n - j)` for `j ≤ n` and `0`
otherwise. -/
@[expose] def dualHeckeCoeffs {A : Type*} [Ring A] (n : ℕ) (TtopInv : A) (T : ℕ → A)
    (j : ℕ) : A :=
  if j ≤ n then TtopInv * T (n - j) else 0

@[simp, grind =]
theorem dualHeckeCoeffs_of_le {A : Type*} [Ring A] {n j : ℕ} (hj : j ≤ n) (TtopInv : A)
    (T : ℕ → A) :
    dualHeckeCoeffs n TtopInv T j = TtopInv * T (n - j) := by
  simp only [dualHeckeCoeffs, hj, ↓reduceIte]

@[simp]
theorem dualHeckeCoeffs_of_gt {A : Type*} [Ring A] {n j : ℕ} (hj : n < j) (TtopInv : A)
    (T : ℕ → A) :
    dualHeckeCoeffs n TtopInv T j = 0 := by
  simp only [dualHeckeCoeffs, Nat.not_le.mpr hj, ↓reduceIte]

theorem dualHeckeCoeffs_zero {A : Type*} [Ring A] (n : ℕ) {TtopInv : A} {T : ℕ → A}
    (hInv : TtopInv * T n = 1) :
    dualHeckeCoeffs n TtopInv T 0 = 1 := by
  simp [hInv]

/-- The monic degree-`n` dual (contragredient) Eichler–Shimura polynomial attached to
`dualHeckeCoeffs n TtopInv T`. -/
@[expose] noncomputable def dualEichlerShimuraPoly {A : Type*} [Ring A] (n : ℕ) (q TtopInv : A)
    (T : ℕ → A) : A[X] :=
  eichlerShimuraPoly n q (dualHeckeCoeffs n TtopInv T)

theorem dualEichlerShimuraPoly_def {A : Type*} [Ring A] (n : ℕ) (q TtopInv : A) (T : ℕ → A) :
    dualEichlerShimuraPoly n q TtopInv T = eichlerShimuraPoly n q (dualHeckeCoeffs n TtopInv T) :=
  rfl

@[simp, grind =]
theorem coeff_dualEichlerShimuraPoly {A : Type*} [Ring A] (n : ℕ) (q TtopInv : A) (T : ℕ → A)
    (k : ℕ) :
    (dualEichlerShimuraPoly n q TtopInv T).coeff k =
      if k ≤ n then
        (-1 : A) ^ (n - k) * q ^ (n - k).choose 2 * (TtopInv * T k)
      else 0 := by
  rw [dualEichlerShimuraPoly_def, coeff_eichlerShimuraPoly]
  split_ifs with hk
  · rw [dualHeckeCoeffs_of_le (Nat.sub_le n k), Nat.sub_sub_self hk]
  · rfl

theorem monic_dualEichlerShimuraPoly {A : Type*} [Ring A] (n : ℕ) (q : A) {TtopInv : A}
    {T : ℕ → A} (hInv : TtopInv * T n = 1) :
    (dualEichlerShimuraPoly n q TtopInv T).Monic :=
  monic_eichlerShimuraPoly n q (dualHeckeCoeffs_zero n hInv)

theorem natDegree_dualEichlerShimuraPoly {A : Type*} [Ring A] [Nontrivial A] (n : ℕ) (q : A)
    {TtopInv : A} {T : ℕ → A} (hInv : TtopInv * T n = 1) :
    (dualEichlerShimuraPoly n q TtopInv T).natDegree = n :=
  natDegree_eichlerShimuraPoly n q (dualHeckeCoeffs_zero n hInv)

theorem map_dualEichlerShimuraPoly {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (n : ℕ)
    (q TtopInv : A) (T : ℕ → A) :
    (dualEichlerShimuraPoly n q TtopInv T).map φ =
      dualEichlerShimuraPoly n (φ q) (φ TtopInv) (fun j ↦ φ (T j)) := by
  ext k
  rw [Polynomial.coeff_map, coeff_dualEichlerShimuraPoly, coeff_dualEichlerShimuraPoly]
  split_ifs <;> simp

private lemma coeff_comp_C_mul_X {A : Type*} [CommRing A] (H : A[X]) (c : A) (m : ℕ) :
    (H.comp (Polynomial.C c * Polynomial.X)).coeff m = H.coeff m * c ^ m := by
  nth_rw 1 [Polynomial.as_sum_support_C_mul_X_pow H]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ H.support,
      ((Polynomial.C (H.coeff j) * Polynomial.X ^ j).comp
        (Polynomial.C c * Polynomial.X)).coeff m =
        if j = m then H.coeff m * c ^ m else 0 := fun j _ ↦ by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    by_cases hjm : j = m
    · subst hjm; simp
    · simp [hjm, Ne.symm hjm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m ∈ H.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hj; simp [hj]
    · exact fun h ↦ absurd hm h
  · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ m from fun h ↦ hm (h ▸ hj)]]
    rw [Polynomial.notMem_support_iff.mp hm, zero_mul]

private lemma choose_two_reciprocity {k n : ℕ} (hk : k ≤ n) :
    n.choose 2 + (n - k).choose 2 = k.choose 2 + (n - 1) * (n - k) := by
  rcases eq_or_lt_of_le hk with rfl | hklt
  · simp
  · have h1 : 1 ≤ n - k := Nat.sub_pos_of_lt hklt
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hklt
    have h2 : 2 * (n.choose 2 + (n - k).choose 2) =
        2 * (k.choose 2 + (n - 1) * (n - k)) := by
      rw [mul_add, mul_add, two_mul_choose_two, two_mul_choose_two, two_mul_choose_two]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp only [Nat.sub_zero, Nat.zero_mul, zero_add]; zify [hn]; ring
      · zify [hk, hn, h1, hk0]; ring
    omega

/-- **Cleared-denominator polynomial reciprocity**: over any commutative ring `A`, if
`T n * TtopInv = 1`, then
`(-1)^n * q^{n.choose 2} * T n * dualEichlerShimuraPoly n q TtopInv T` equals the degree-`n`
reflection of `H(q, T; q^{n - 1} X)`. -/
theorem dualEichlerShimuraPoly_mul_eq_reflect_scale {A : Type*} [CommRing A] (n : ℕ) (q : A)
    {TtopInv : A} {T : ℕ → A} (hTop : T n * TtopInv = 1) :
    Polynomial.C ((-1 : A) ^ n * q ^ n.choose 2 * T n) *
        dualEichlerShimuraPoly n q TtopInv T =
      ((eichlerShimuraPoly n q T).comp (Polynomial.C (q ^ (n - 1)) * Polynomial.X)).reflect n := by
  ext k
  rw [Polynomial.coeff_C_mul, coeff_dualEichlerShimuraPoly, Polynomial.coeff_reflect]
  by_cases hk : k ≤ n
  · have hnk : n - k ≤ n := Nat.sub_le n k
    simp only [hk, ↓reduceIte]
    rw [Polynomial.revAt_le hk, coeff_comp_C_mul_X, coeff_eichlerShimuraPoly,
      Nat.sub_sub_self hk]
    simp only [hnk, ↓reduceIte]
    have hpow_neg : (-1 : A) ^ n * (-1 : A) ^ (n - k) = (-1 : A) ^ k := by
      rw [← pow_add, show n + (n - k) = 2 * (n - k) + k by omega, pow_add, pow_mul]
      simp
    have hq_exp : q ^ n.choose 2 * q ^ (n - k).choose 2 =
        q ^ k.choose 2 * (q ^ (n - 1)) ^ (n - k) := by
      rw [← pow_add, ← pow_mul, ← pow_add, choose_two_reciprocity hk]
    calc ((-1 : A) ^ n * q ^ n.choose 2 * T n) *
          ((-1 : A) ^ (n - k) * q ^ (n - k).choose 2 * (TtopInv * T k))
        = ((-1 : A) ^ n * (-1 : A) ^ (n - k)) *
            (q ^ n.choose 2 * q ^ (n - k).choose 2) * ((T n * TtopInv) * T k) := by ring
      _ = (-1 : A) ^ k * (q ^ k.choose 2 * (q ^ (n - 1)) ^ (n - k)) * (1 * T k) := by
            rw [hpow_neg, hq_exp, hTop]
      _ = (-1 : A) ^ k * q ^ k.choose 2 * T k * (q ^ (n - 1)) ^ (n - k) := by ring
  · have hrev : Polynomial.revAt n k = k := by
      dsimp only [Polynomial.revAt]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk
    simp only [hk, ↓reduceIte, mul_zero, hrev, coeff_comp_C_mul_X, coeff_eichlerShimuraPoly,
      zero_mul]

/-- **Unit-`q` polynomial reciprocity**: when `q : Aˣ` and `T n * TtopInv = 1`,
`dualEichlerShimuraPoly` equals `C ((-1)^n * (q⁻¹)^binom(n,2) * TtopInv)` times the degree-`n`
reflection of `H(q, T; q^{n - 1} X)`. -/
theorem dualEichlerShimuraPoly_eq_reflect_scale {A : Type*} [CommRing A] (n : ℕ) (q : Aˣ)
    {TtopInv : A} {T : ℕ → A} (hTop : T n * TtopInv = 1) (hTop' : TtopInv * T n = 1) :
    dualEichlerShimuraPoly n (q : A) TtopInv T =
      Polynomial.C ((-1 : A) ^ n * ((q⁻¹ : Aˣ) : A) ^ n.choose 2 * TtopInv) *
        ((eichlerShimuraPoly n (q : A) T).comp
          (Polynomial.C ((q : A) ^ (n - 1)) * Polynomial.X)).reflect n := by
  have hmul := dualEichlerShimuraPoly_mul_eq_reflect_scale n (q : A) hTop
  have hunit : ((-1 : A) ^ n * ((q⁻¹ : Aˣ) : A) ^ n.choose 2 * TtopInv) *
      ((-1 : A) ^ n * (q : A) ^ n.choose 2 * T n) = 1 := by
    calc ((-1 : A) ^ n * ((q⁻¹ : Aˣ) : A) ^ n.choose 2 * TtopInv) *
          ((-1 : A) ^ n * (q : A) ^ n.choose 2 * T n)
        = ((-1 : A) ^ n * (-1 : A) ^ n) *
            (((q⁻¹ : Aˣ) : A) * (q : A)) ^ n.choose 2 * (TtopInv * T n) := by
          rw [mul_pow]; ring
      _ = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, one_pow, hTop']; ring
  calc dualEichlerShimuraPoly n (q : A) TtopInv T
      = Polynomial.C (((-1 : A) ^ n * ((q⁻¹ : Aˣ) : A) ^ n.choose 2 * TtopInv) *
          ((-1 : A) ^ n * (q : A) ^ n.choose 2 * T n)) *
          dualEichlerShimuraPoly n (q : A) TtopInv T := by rw [hunit, map_one, one_mul]
    _ = Polynomial.C ((-1 : A) ^ n * ((q⁻¹ : Aˣ) : A) ^ n.choose 2 * TtopInv) *
          (Polynomial.C ((-1 : A) ^ n * (q : A) ^ n.choose 2 * T n) *
            dualEichlerShimuraPoly n (q : A) TtopInv T) := by rw [map_mul, mul_assoc]
    _ = _ := by rw [hmul]

/-- Multiplying `(∏ i, (x i)⁻¹)` by `e_{n - j}(x)` yields `e_j(x⁻¹)` for `j ≤ n`. -/
theorem prod_inv_mul_esymm_sub {A : Type*} [CommRing A] {n j : ℕ} (hj : j ≤ n) (x : Fin n → Aˣ) :
    (∏ i : Fin n, ((x i)⁻¹ : Aˣ) : A) * (Finset.univ.val.map fun i : Fin n ↦ (x i : A)).esymm
        (n - j) =
      (Finset.univ.val.map fun i : Fin n ↦ (((x i)⁻¹ : Aˣ) : A)).esymm j := by
  rw [Finset.esymm_map_val, Finset.esymm_map_val, Finset.mul_sum]
  refine Finset.sum_bij (fun T _ ↦ Tᶜ)
    (fun T hT ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hT).2]; omega⟩)
    (fun _ _ _ _ h ↦ compl_inj_iff.mp h)
    (fun S hS ↦ ⟨Sᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2]⟩,
      compl_compl S⟩)
    fun T _ ↦ ?_
  have hsplit : (∏ i : Fin n, (((x i)⁻¹ : Aˣ) : A)) =
      (∏ i ∈ Tᶜ, (((x i)⁻¹ : Aˣ) : A)) * ∏ i ∈ T, (((x i)⁻¹ : Aˣ) : A) := by
    rw [mul_comm, ← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit, mul_assoc, ← Finset.prod_mul_distrib]
  have hone : ∏ i ∈ T, (((x i)⁻¹ : Aˣ) : A) * (x i : A) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [hone, mul_one]

/-- Contragredient Satake polynomial factorization for arbitrary inverse parameters
`xInv : Fin n → A`. -/
theorem evalSatake_dualEichlerShimuraPoly {A : Type*} [CommRing A] (n : ℕ) (sqrtQ : A)
    (xInv : Fin n → A) (TtopInv : A) (T : ℕ → A)
    (hTdual : ∀ j ≤ n, dualHeckeCoeffs n TtopInv T j =
      sqrtQ ^ (j * (n - j)) * (Finset.univ.val.map xInv).esymm j) :
    dualEichlerShimuraPoly n (sqrtQ ^ 2) TtopInv T =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (sqrtQ ^ (n - 1) * xInv i)) :=
  evalSatake_eichlerShimuraPoly n sqrtQ xInv (dualHeckeCoeffs n TtopInv T) hTdual

/-- Contragredient Satake polynomial factorization for unit Satake parameters `x : Fin n → Aˣ`
when `T j = sqrtQ^(j*(n-j)) * e_j(x)` and `TtopInv = ∏ i, (x i)⁻¹`. -/
theorem evalSatake_dualEichlerShimuraPoly_of_units {A : Type*} [CommRing A] (n : ℕ) (sqrtQ : A)
    (x : Fin n → Aˣ) (TtopInv : A) (T : ℕ → A)
    (hTop : TtopInv = ∏ i : Fin n, (((x i)⁻¹ : Aˣ) : A))
    (hT : ∀ j ≤ n, T j = sqrtQ ^ (j * (n - j)) *
      (Finset.univ.val.map fun i : Fin n ↦ (x i : A)).esymm j) :
    dualEichlerShimuraPoly n (sqrtQ ^ 2) TtopInv T =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (sqrtQ ^ (n - 1) * (((x i)⁻¹ : Aˣ) : A))) := by
  refine evalSatake_dualEichlerShimuraPoly n sqrtQ (fun i ↦ ((x i)⁻¹ : Aˣ)) TtopInv T ?_
  intro j hj
  rw [dualHeckeCoeffs_of_le hj, hTop, hT (n - j) (Nat.sub_le n j), mul_left_comm,
    prod_inv_mul_esymm_sub hj x, show (n - j) * (n - (n - j)) = j * (n - j) by
      rw [Nat.sub_sub_self hj, mul_comm]]

end DualEichlerShimuraPoly

section AlgebraicWitnesses

/-- Non-vacuity witnesses for `n = 2` and `n = 3` checking `satakeExponentIdentity`,
`evalSatake_eichlerShimuraPoly`, `dualEichlerShimuraPoly_mul_eq_reflect_scale`, and
`evalSatake_dualEichlerShimuraPoly_of_units`. -/
theorem exists_eichlerShimuraPoly_n2_n3_witness :
    (let x2 : Fin 2 → ℚ := ![2, 5]
     let T2 : ℕ → ℚ := fun j ↦ (3 : ℚ) ^ (j * (2 - j)) * (Finset.univ.val.map x2).esymm j
     (eichlerShimuraPoly 2 9 T2).Monic ∧
       (eichlerShimuraPoly 2 9 T2).natDegree = 2 ∧
       eichlerShimuraPoly 2 9 T2 =
         (Polynomial.X - Polynomial.C 6) * (Polynomial.X - Polynomial.C 15)) ∧
    (let x3 : Fin 3 → ℚˣ :=
       ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num), Units.mk0 7 (by norm_num)]
     let sqrt5 : ℝ := Real.sqrt 5
     let T3 : ℕ → ℝ := fun j ↦ sqrt5 ^ (j * (3 - j)) *
       (Finset.univ.val.map fun i : Fin 3 ↦ (x3 i : ℝ)).esymm j
     let TtopInv : ℝ := ∏ i : Fin 3, (((x3 i)⁻¹ : ℚˣ) : ℝ)
     (∀ j : ℕ, j ≤ 3 → j * (j - 1) + j * (3 - j) = 2 * j) ∧
     eichlerShimuraPoly 3 (5 : ℝ) T3 =
       (Polynomial.X - Polynomial.C (10 : ℝ)) *
         (Polynomial.X - Polynomial.C (15 : ℝ)) *
         (Polynomial.X - Polynomial.C (35 : ℝ)) ∧
     dualEichlerShimuraPoly 3 (5 : ℝ) TtopInv T3 =
       (Polynomial.X - Polynomial.C (5 / 2 : ℝ)) *
         (Polynomial.X - Polynomial.C (5 / 3 : ℝ)) *
         (Polynomial.X - Polynomial.C (5 / 7 : ℝ)) ∧
     Polynomial.C ((-1 : ℝ) ^ 3 * (5 : ℝ) ^ (Nat.choose 3 2) * T3 3) *
         dualEichlerShimuraPoly 3 (5 : ℝ) TtopInv T3 =
       ((eichlerShimuraPoly 3 (5 : ℝ) T3).comp
         (Polynomial.C ((5 : ℝ) ^ 2) * Polynomial.X)).reflect 3) := by
  refine ⟨?_, ?_⟩
  · let x2 : Fin 2 → ℚ := ![2, 5]
    let T2 : ℕ → ℚ := fun j ↦ (3 : ℚ) ^ (j * (2 - j)) * (Finset.univ.val.map x2).esymm j
    have hT0 : T2 0 = 1 := by simp [T2]
    have hev := evalSatake_eichlerShimuraPoly 2 (3 : ℚ) x2 T2 (fun _ _ ↦ rfl)
    rw [show (3 : ℚ) ^ 2 = 9 by norm_num] at hev
    refine ⟨monic_eichlerShimuraPoly 2 9 hT0, natDegree_eichlerShimuraPoly 2 9 hT0, ?_⟩
    rw [hev, Fin.prod_univ_two]; norm_num [x2]
  · let x3 : Fin 3 → ℚˣ :=
      ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num), Units.mk0 7 (by norm_num)]
    let x3R : Fin 3 → ℝˣ := fun i ↦ Units.map (algebraMap ℚ ℝ).toMonoidHom (x3 i)
    let sqrt5 : ℝ := Real.sqrt 5
    have hsq5 : sqrt5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    let T3 : ℕ → ℝ := fun j ↦ sqrt5 ^ (j * (3 - j)) *
      (Finset.univ.val.map fun i : Fin 3 ↦ (x3 i : ℝ)).esymm j
    let TtopInv : ℝ := ∏ i : Fin 3, (((x3 i)⁻¹ : ℚˣ) : ℝ)
    have hev3 := evalSatake_eichlerShimuraPoly 3 sqrt5 (fun i ↦ (x3 i : ℝ)) T3 (fun _ _ ↦ rfl)
    have hdual3 := evalSatake_dualEichlerShimuraPoly_of_units 3 sqrt5 x3R TtopInv T3 rfl
      (fun _ _ ↦ rfl)
    rw [hsq5] at hev3 hdual3
    have htop : T3 3 * TtopInv = 1 := by
      simp only [T3, TtopInv, Nat.sub_self, mul_zero, pow_zero, one_mul, Finset.esymm_map_val]
      have hpc : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by
        have hps := Finset.powersetCard_self (Finset.univ : Finset (Fin 3))
        rwa [Finset.card_univ, Fintype.card_fin] at hps
      rw [hpc, Finset.sum_singleton, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ by
        rw [← Rat.cast_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Rat.cast_one]
    refine ⟨fun j hj ↦ by simpa [mul_comm] using satakeExponentIdentity_mul hj, ?_, ?_,
      dualEichlerShimuraPoly_mul_eq_reflect_scale 3 (5 : ℝ) htop⟩
    · rw [hev3, Fin.prod_univ_three]
      norm_num [x3]
    · rw [hdual3, Fin.prod_univ_three]
      simp only [x3R, x3, Units.coe_map, Units.val_inv_eq_inv_val, Fin.isValue,
        Matrix.cons_val_zero, Units.val_mk0, Matrix.cons_val_one, Matrix.cons_val]
      norm_num

end AlgebraicWitnesses

end AlgebraicGeometry

namespace Matrix.GeneralLinearGroup

open ValuativeRel IsNonarchimedeanLocalField
open scoped HeckeCosetModule

section SphericalEichlerShimuraPoly

/-- The spherical Eichler–Shimura Hecke polynomial `H_ϖ(X)` over
`𝕋(⊤, integralSubgroup (Fin n) 𝒪[F], R)`. -/
noncomputable def sphericalEichlerShimuraPoly (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommRing R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    Polynomial (𝕋 (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R) :=
  AlgebraicGeometry.eichlerShimuraPoly n (Nat.card 𝓀[F] : _)
    (minusculeHeckeElem F R (n := n) ϖ)

theorem sphericalEichlerShimuraPoly_def (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommRing R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    sphericalEichlerShimuraPoly F R (n := n) ϖ =
      AlgebraicGeometry.eichlerShimuraPoly n
        (Nat.card 𝓀[F] : 𝕋 (⊤ : Submonoid (GL (Fin n) F))
          (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R)
        (minusculeHeckeElem F R (n := n) ϖ) := by
  unfold sphericalEichlerShimuraPoly; rfl

@[simp, grind =]
theorem coeff_sphericalEichlerShimuraPoly (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommRing R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] (k : ℕ) :
    (sphericalEichlerShimuraPoly F R (n := n) ϖ).coeff k =
      if k ≤ n then
        (-1 : 𝕋 (⊤ : Submonoid (GL (Fin n) F))
          (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R) ^ (n - k) *
          (Nat.card 𝓀[F] : 𝕋 (⊤ : Submonoid (GL (Fin n) F))
            (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R) ^ (n - k).choose 2 *
          minusculeHeckeElem F R (n := n) ϖ (n - k)
      else 0 := by
  rw [sphericalEichlerShimuraPoly_def, AlgebraicGeometry.coeff_eichlerShimuraPoly]

theorem degree_sphericalEichlerShimuraPoly_le (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommRing R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    (sphericalEichlerShimuraPoly F R (n := n) ϖ).degree ≤ n := by
  rw [sphericalEichlerShimuraPoly_def]
  exact AlgebraicGeometry.degree_eichlerShimuraPoly_le n _ _

theorem natDegree_sphericalEichlerShimuraPoly_le (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommRing R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    (sphericalEichlerShimuraPoly F R (n := n) ϖ).natDegree ≤ n := by
  rw [sphericalEichlerShimuraPoly_def]
  exact AlgebraicGeometry.natDegree_eichlerShimuraPoly_le n _ _

theorem monic_sphericalEichlerShimuraPoly (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommRing R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    (sphericalEichlerShimuraPoly F R (n := n) ϖ).Monic := by
  rw [sphericalEichlerShimuraPoly_def]
  exact AlgebraicGeometry.monic_eichlerShimuraPoly n _ (minusculeHeckeElem_zero F R ϖ)

private lemma nontrivial_sphericalHeckeRing (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    Nontrivial (𝕋 (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R) := by
  classical
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun f : 𝕋 (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R ↦
    f (1 : HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)))) h
  have hone : (1 : 𝕋 (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R) =
      HeckeCosetModule.single R (1 : HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
        (integralSubgroup (Fin n) (𝒪[F] : Subring F))
        (integralSubgroup (Fin n) (𝒪[F] : Subring F))) 1 := by
    rw [← map_one (algebraMap R _), HeckeCosetModule.algebraMap_heckeRing_apply]
  simp only [hone, HeckeCosetModule.single_apply, ↓reduceIte] at h0
  exact one_ne_zero h0

theorem natDegree_sphericalEichlerShimuraPoly (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    (sphericalEichlerShimuraPoly F R (n := n) ϖ).natDegree = n := by
  have _ : Nontrivial (𝕋 (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R) :=
    nontrivial_sphericalHeckeRing F R n
  rw [sphericalEichlerShimuraPoly_def]
  exact AlgebraicGeometry.natDegree_eichlerShimuraPoly n _ (minusculeHeckeElem_zero F R ϖ)

theorem map_sphericalEichlerShimuraPoly (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommRing R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))]
    {B : Type*} [Ring B]
    (φ : 𝕋 (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R →+* B) :
    (sphericalEichlerShimuraPoly F R (n := n) ϖ).map φ =
      AlgebraicGeometry.eichlerShimuraPoly n
        (φ (Nat.card 𝓀[F] : 𝕋 (⊤ : Submonoid (GL (Fin n) F))
          (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R))
        (fun j ↦ φ (minusculeHeckeElem F R (n := n) ϖ j)) := by
  rw [sphericalEichlerShimuraPoly_def, AlgebraicGeometry.map_eichlerShimuraPoly]

/-- The spherical contragredient dual Eichler–Shimura Hecke polynomial `H_ϖ^∨(X)` over
`𝕋(⊤, integralSubgroup (Fin n) 𝒪[F], R)`. -/
noncomputable def sphericalDualEichlerShimuraPoly (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommRing R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    Polynomial (𝕋 (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R) :=
  AlgebraicGeometry.dualEichlerShimuraPoly n (Nat.card 𝓀[F] : _)
    (minusculeHeckeElemTopInv F R (n := n) ϖ) (minusculeHeckeElem F R (n := n) ϖ)

theorem sphericalDualEichlerShimuraPoly_def (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommRing R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    sphericalDualEichlerShimuraPoly F R (n := n) ϖ =
      AlgebraicGeometry.dualEichlerShimuraPoly n
        (Nat.card 𝓀[F] : 𝕋 (⊤ : Submonoid (GL (Fin n) F))
          (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R)
        (minusculeHeckeElemTopInv F R (n := n) ϖ) (minusculeHeckeElem F R (n := n) ϖ) := by
  unfold sphericalDualEichlerShimuraPoly; rfl

@[simp, grind =]
theorem coeff_sphericalDualEichlerShimuraPoly (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommRing R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] (k : ℕ) :
    (sphericalDualEichlerShimuraPoly F R (n := n) ϖ).coeff k =
      if k ≤ n then
        (-1 : 𝕋 (⊤ : Submonoid (GL (Fin n) F))
          (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R) ^ (n - k) *
          (Nat.card 𝓀[F] : 𝕋 (⊤ : Submonoid (GL (Fin n) F))
            (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R) ^ (n - k).choose 2 *
          (minusculeHeckeElemTopInv F R (n := n) ϖ *
            minusculeHeckeElem F R (n := n) ϖ k)
      else 0 := by
  rw [sphericalDualEichlerShimuraPoly_def, AlgebraicGeometry.coeff_dualEichlerShimuraPoly]

theorem monic_sphericalDualEichlerShimuraPoly (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommRing R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    (sphericalDualEichlerShimuraPoly F R (n := n) ϖ).Monic := by
  rw [sphericalDualEichlerShimuraPoly_def]
  exact AlgebraicGeometry.monic_dualEichlerShimuraPoly n _
    (minusculeHeckeElem_top_inv_mul F R ϖ)

theorem natDegree_sphericalDualEichlerShimuraPoly (F : Type*) [Field F] [ValuativeRel F]
    (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (ϖ : Fˣ)
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    (sphericalDualEichlerShimuraPoly F R (n := n) ϖ).natDegree = n := by
  have _ : Nontrivial (𝕋 (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R) :=
    nontrivial_sphericalHeckeRing F R n
  rw [sphericalDualEichlerShimuraPoly_def]
  exact AlgebraicGeometry.natDegree_dualEichlerShimuraPoly n _
    (minusculeHeckeElem_top_inv_mul F R ϖ)

theorem sphericalDualEichlerShimuraPoly_eq_map_sphericalInv (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R : Type*) [CommRing R] {n : ℕ}
    (ϖ : Fˣ) [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    (sphericalEichlerShimuraPoly F R (n := n) ϖ).map
        (glSphericalInvRingEquiv F R n).toRingHom =
      sphericalDualEichlerShimuraPoly F R (n := n) ϖ := by
  ext k
  rw [Polynomial.coeff_map, coeff_sphericalEichlerShimuraPoly,
    coeff_sphericalDualEichlerShimuraPoly]
  split_ifs with hk
  · simp only [map_mul, map_pow, map_neg, map_one, map_natCast, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, glSphericalInvRingEquiv_apply,
      sphericalInv_minusculeHeckeElem F R (Nat.sub_le n k) ϖ, Nat.sub_sub_self hk]
  · simp

/-- Universal Satake factorization of `sphericalEichlerShimuraPoly` in
`(MonoidAlgebra R (Multiplicative (Fin n → ℤ)))[X]`:
`S(H_ϖ)(X) = ∏_{i=0}^{n-1} (X - q_F^{(n - 1)/2} X_i)`. -/
theorem satakeTransform_sphericalEichlerShimuraPoly (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R : Type*) [CommRing R] {n : ℕ}
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (sqrtQ : Rˣ)
    (hsqrt : (sqrtQ : R) ^ 2 = (Nat.card 𝓀[F] : R))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    (sphericalEichlerShimuraPoly F R (n := n) ϖ).map
        (glSphericalSatakeTransform F R n sqrtQ).toRingHom =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C
        (MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
          ((sqrtQ : R) ^ (n - 1)))) := by
  let S := glSphericalSatakeTransform F R n sqrtQ
  let qA : MonoidAlgebra R (Multiplicative (Fin n → ℤ)) := algebraMap R _ (sqrtQ : R)
  let X_ : Fin n → MonoidAlgebra R (Multiplicative (Fin n → ℤ)) := fun i ↦
    MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) (1 : R)
  rw [sphericalEichlerShimuraPoly_def, AlgebraicGeometry.map_eichlerShimuraPoly]
  have hq_map : S.toRingHom (Nat.card 𝓀[F] : _) = qA ^ 2 := by
    have hnat : (Nat.card 𝓀[F] :
        𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R) =
        algebraMap R _ (Nat.card 𝓀[F] : R) := by simp
    rw [hnat, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, S.commutes, ← hsqrt, map_pow]
  have hT_map : ∀ j ≤ n, S.toRingHom (minusculeHeckeElem F R (n := n) ϖ j) =
      qA ^ (j * (n - j)) * (Finset.univ.val.map X_).esymm j := fun j _ ↦ by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      satakeTransform_minusculeHeckeElem F R hϖ sqrtQ hsqrt j, ← elemSymmMonoid_eq_esymm,
      Algebra.smul_def, map_pow]
  rw [hq_map, AlgebraicGeometry.evalSatake_eichlerShimuraPoly n qA X_
    (fun j ↦ S.toRingHom (minusculeHeckeElem F R (n := n) ϖ j)) hT_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 2
  change algebraMap R (MonoidAlgebra R (Multiplicative (Fin n → ℤ))) (sqrtQ : R) ^ (n - 1) *
      MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) (1 : R) = _
  rw [← map_pow, ← Algebra.smul_def, MonoidAlgebra.smul_single', mul_one]

/-- Universal contragredient Satake factorization of `sphericalDualEichlerShimuraPoly` in
`(MonoidAlgebra R (Multiplicative (Fin n → ℤ)))[X]`:
`S(H_ϖ^∨)(X) = ∏_{i=0}^{n-1} (X - q_F^{(n - 1)/2} X_i⁻¹)`. -/
theorem satakeTransform_sphericalDualEichlerShimuraPoly (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R : Type*) [CommRing R] {n : ℕ}
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (sqrtQ : Rˣ)
    (hsqrt : (sqrtQ : R) ^ 2 = (Nat.card 𝓀[F] : R))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))] :
    (sphericalDualEichlerShimuraPoly F R (n := n) ϖ).map
        (glSphericalSatakeTransform F R n sqrtQ).toRingHom =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C
        (MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (-1 : ℤ)))
          ((sqrtQ : R) ^ (n - 1)))) := by
  let S := glSphericalSatakeTransform F R n sqrtQ
  let qA : MonoidAlgebra R (Multiplicative (Fin n → ℤ)) := algebraMap R _ (sqrtQ : R)
  let Xinv_ : Fin n → MonoidAlgebra R (Multiplicative (Fin n → ℤ)) := fun i ↦
    MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (-1 : ℤ))) (1 : R)
  rw [sphericalDualEichlerShimuraPoly_def, AlgebraicGeometry.map_dualEichlerShimuraPoly]
  have hq_map : S.toRingHom (Nat.card 𝓀[F] : _) = qA ^ 2 := by
    have hnat : (Nat.card 𝓀[F] :
        𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) (𝒪[F] : Subring F)) R) =
        algebraMap R _ (Nat.card 𝓀[F] : R) := by simp
    rw [hnat, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, S.commutes, ← hsqrt, map_pow]
  have hT_map : ∀ j ≤ n, AlgebraicGeometry.dualHeckeCoeffs n
        (S.toRingHom (minusculeHeckeElemTopInv F R (n := n) ϖ))
        (fun k ↦ S.toRingHom (minusculeHeckeElem F R (n := n) ϖ k)) j =
      qA ^ (j * (n - j)) * (Finset.univ.val.map Xinv_).esymm j := fun j hj ↦ by
    rw [AlgebraicGeometry.dualHeckeCoeffs_of_le hj, ← map_mul, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, (satakeTransform_contragredient_minusculeHeckeElem F R hj hϖ sqrtQ hsqrt).2,
      ← elemSymmInvMonoid_eq_esymm, Algebra.smul_def, map_pow]
  rw [hq_map, AlgebraicGeometry.evalSatake_dualEichlerShimuraPoly n qA Xinv_ _ _ hT_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 2
  change algebraMap R (MonoidAlgebra R (Multiplicative (Fin n → ℤ))) (sqrtQ : R) ^ (n - 1) *
      MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (-1 : ℤ))) (1 : R) = _
  rw [← map_pow, ← Algebra.smul_def, MonoidAlgebra.smul_single', mul_one]

/-- Specialization of `satakeTransform_sphericalEichlerShimuraPoly` along an unramified Satake
character `χ : Multiplicative (Fin n → ℤ) →* Aˣ`. -/
theorem eval_satakeTransform_sphericalEichlerShimuraPoly (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] {n : ℕ} {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (sqrtQ : Rˣ)
    (hsqrt : (sqrtQ : R) ^ 2 = (Nat.card 𝓀[F] : R))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))]
    (χ : Multiplicative (Fin n → ℤ) →* Aˣ) :
    (sphericalEichlerShimuraPoly F R (n := n) ϖ).map
        ((MonoidAlgebra.lift R A (Multiplicative (Fin n → ℤ))
          ((Units.coeHom A).comp χ)).toRingHom.comp
          (glSphericalSatakeTransform F R n sqrtQ).toRingHom) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C
        (algebraMap R A ((sqrtQ : R) ^ (n - 1)) *
          (χ (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) : A))) := by
  let ev := MonoidAlgebra.lift R A (Multiplicative (Fin n → ℤ)) ((Units.coeHom A).comp χ)
  rw [← Polynomial.map_map, satakeTransform_sphericalEichlerShimuraPoly F R hϖ sqrtQ hsqrt,
    Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  congr 2
  have hsingle : (MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
      ((sqrtQ : R) ^ (n - 1)) : MonoidAlgebra R (Multiplicative (Fin n → ℤ))) =
      ((sqrtQ : R) ^ (n - 1)) •
        MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) (1 : R) := by
    rw [MonoidAlgebra.smul_single', mul_one]
  change ev (MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
      ((sqrtQ : R) ^ (n - 1))) = _
  rw [hsingle, map_smul, Algebra.smul_def]
  simp [ev, MonoidAlgebra.lift_single]

/-- Contragredient specialization of `satakeTransform_sphericalDualEichlerShimuraPoly` along an
unramified Satake character `χ : Multiplicative (Fin n → ℤ) →* Aˣ`. -/
theorem eval_satakeTransform_sphericalDualEichlerShimuraPoly (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] {n : ℕ} {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) (sqrtQ : Rˣ)
    (hsqrt : (sqrtQ : R) ^ 2 = (Nat.card 𝓀[F] : R))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))
      (integralSubgroup (Fin n) (𝒪[F] : Subring F))]
    (χ : Multiplicative (Fin n → ℤ) →* Aˣ) :
    (sphericalDualEichlerShimuraPoly F R (n := n) ϖ).map
        ((MonoidAlgebra.lift R A (Multiplicative (Fin n → ℤ))
          ((Units.coeHom A).comp χ)).toRingHom.comp
          (glSphericalSatakeTransform F R n sqrtQ).toRingHom) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C
        (algebraMap R A ((sqrtQ : R) ^ (n - 1)) *
          ((χ (Multiplicative.ofAdd (Pi.single i (1 : ℤ))))⁻¹ : Aˣ))) := by
  let ev := MonoidAlgebra.lift R A (Multiplicative (Fin n → ℤ)) ((Units.coeHom A).comp χ)
  rw [← Polynomial.map_map, satakeTransform_sphericalDualEichlerShimuraPoly F R hϖ sqrtQ hsqrt,
    Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  congr 2
  have hsingle : (MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (-1 : ℤ)))
      ((sqrtQ : R) ^ (n - 1)) : MonoidAlgebra R (Multiplicative (Fin n → ℤ))) =
      ((sqrtQ : R) ^ (n - 1)) •
        MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (-1 : ℤ))) (1 : R) := by
    rw [MonoidAlgebra.smul_single', mul_one]
  change ev (MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i (-1 : ℤ)))
      ((sqrtQ : R) ^ (n - 1))) = _
  rw [hsingle, map_smul, Algebra.smul_def, MonoidAlgebra.lift_single]
  have hneg : Multiplicative.ofAdd (Pi.single i (-1 : ℤ) : Fin n → ℤ) =
      (Multiplicative.ofAdd (Pi.single i (1 : ℤ) : Fin n → ℤ))⁻¹ := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [hneg]
  simp only [MonoidHom.comp_apply, Units.coeHom_apply, map_inv, one_smul]

end SphericalEichlerShimuraPoly

section PadicWitnesses

private noncomputable def tupleSatakeChar {n : ℕ} (u : Fin n → ℝˣ) :
    Multiplicative (Fin n → ℤ) →* ℝˣ where
  toFun lam := ∏ i : Fin n, u i ^ Multiplicative.toAdd lam i
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply]
    simp_rw [_root_.zpow_add, Finset.prod_mul_distrib]

private lemma tupleSatakeChar_single {n : ℕ} (u : Fin n → ℝˣ) (i : Fin n) :
    (tupleSatakeChar u (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) : ℝ) = u i := by
  simp only [tupleSatakeChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Non-vacuity witnesses on `GL_2(ℚ_[2])` and `GL_3(ℚ_[5])` over `ℝ` instantiating
`sphericalEichlerShimuraPoly`, `sphericalDualEichlerShimuraPoly`,
`satakeTransform_minusculeHeckeElem`, and both forward and dual Satake factorizations. -/
theorem exists_sphericalEichlerShimura_gl2_gl3_padic_witness :
    (let ϖ2 : ℚ_[2]ˣ :=
       Units.mk0 (2 : ℚ_[2]) (Nat.cast_ne_zero.2 (Fact.out : (2 : ℕ).Prime).ne_zero)
     let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 2) ℚ_[2]))
         (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2]))
         (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2])) :=
       isHeckeTriple_integralSubgroup (F := ℚ_[2]) 2
     ∃ (sqrt2 : ℝˣ) (χ2 : Multiplicative (Fin 2 → ℤ) →* ℝˣ),
       (sqrt2 : ℝ) ^ 2 = (Nat.card 𝓀[ℚ_[2]] : ℝ) ∧
       let ev2 := (MonoidAlgebra.lift ℝ ℝ (Multiplicative (Fin 2 → ℤ))
         ((Units.coeHom ℝ).comp χ2)).toRingHom.comp
         (glSphericalSatakeTransform ℚ_[2] ℝ 2 sqrt2).toRingHom
       (sphericalEichlerShimuraPoly ℚ_[2] ℝ (n := 2) ϖ2).map ev2 =
         (Polynomial.X - Polynomial.C (3 * (sqrt2 : ℝ))) *
           (Polynomial.X - Polynomial.C (5 * (sqrt2 : ℝ)))) ∧
    (let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
     let ϖ5 : ℚ_[5]ˣ :=
       Units.mk0 (5 : ℚ_[5]) (Nat.cast_ne_zero.2 (by decide : (5 : ℕ) ≠ 0))
     let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 3) ℚ_[5]))
         (integralSubgroup (Fin 3) (𝒪[ℚ_[5]] : Subring ℚ_[5]))
         (integralSubgroup (Fin 3) (𝒪[ℚ_[5]] : Subring ℚ_[5])) :=
       isHeckeTriple_integralSubgroup (F := ℚ_[5]) 3
     ∃ (sqrt5 : ℝˣ) (χ5 : Multiplicative (Fin 3 → ℤ) →* ℝˣ),
       (sqrt5 : ℝ) ^ 2 = (Nat.card 𝓀[ℚ_[5]] : ℝ) ∧
       glSphericalSatakeTransform ℚ_[5] ℝ 3 sqrt5
           (minusculeHeckeElem ℚ_[5] ℝ (n := 3) ϖ5 1) =
         (5 : ℝ) • elemSymmMonoid ℝ 3 1 ∧
       glSphericalSatakeTransform ℚ_[5] ℝ 3 sqrt5
           (minusculeHeckeElem ℚ_[5] ℝ (n := 3) ϖ5 2) =
         (5 : ℝ) • elemSymmMonoid ℝ 3 2 ∧
       let ev5 := (MonoidAlgebra.lift ℝ ℝ (Multiplicative (Fin 3 → ℤ))
         ((Units.coeHom ℝ).comp χ5)).toRingHom.comp
         (glSphericalSatakeTransform ℚ_[5] ℝ 3 sqrt5).toRingHom
       (sphericalEichlerShimuraPoly ℚ_[5] ℝ (n := 3) ϖ5).map ev5 =
         (Polynomial.X - Polynomial.C (10 : ℝ)) *
           (Polynomial.X - Polynomial.C (15 : ℝ)) *
           (Polynomial.X - Polynomial.C (35 : ℝ)) ∧
       (sphericalDualEichlerShimuraPoly ℚ_[5] ℝ (n := 3) ϖ5).map ev5 =
         (Polynomial.X - Polynomial.C (5 / 2 : ℝ)) *
           (Polynomial.X - Polynomial.C (5 / 3 : ℝ)) *
           (Polynomial.X - Polynomial.C (5 / 7 : ℝ))) := by
  refine ⟨?_, ?_⟩
  · let ϖ2 : ℚ_[2]ˣ :=
      Units.mk0 (2 : ℚ_[2]) (Nat.cast_ne_zero.2 (Fact.out : (2 : ℕ).Prime).ne_zero)
    let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 2) ℚ_[2]))
        (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2]))
        (integralSubgroup (Fin 2) (𝒪[ℚ_[2]] : Subring ℚ_[2])) :=
      isHeckeTriple_integralSubgroup (F := ℚ_[2]) 2
    have hϖ2 : TauCeti.IsUniformizer ℚ_[2] ϖ2 := TauCeti.Padic.isUniformizer_natCast_self (p := 2)
    let sqrt2 : ℝˣ := Units.mk0 (Real.sqrt 2) (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hsqrt2 : (sqrt2 : ℝ) ^ 2 = (Nat.card 𝓀[ℚ_[2]] : ℝ) := by
      rw [Padic.natCard_residueField]; change Real.sqrt 2 ^ 2 =
        (2 : ℝ); exact Real.sq_sqrt (by norm_num)
    let u2 : Fin 2 → ℝˣ := ![Units.mk0 3 (by norm_num), Units.mk0 5 (by norm_num)]
    let χ2 := tupleSatakeChar u2
    refine ⟨sqrt2, χ2, hsqrt2, ?_⟩
    dsimp only
    rw [eval_satakeTransform_sphericalEichlerShimuraPoly ℚ_[2] ℝ ℝ hϖ2 sqrt2 hsqrt2 χ2,
      Fin.prod_univ_two, tupleSatakeChar_single, tupleSatakeChar_single]
    simp [u2, mul_comm (sqrt2 : ℝ)]
  · let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let ϖ5 : ℚ_[5]ˣ :=
      Units.mk0 (5 : ℚ_[5]) (Nat.cast_ne_zero.2 (by decide : (5 : ℕ) ≠ 0))
    let _ : IsHeckeTriple (⊤ : Submonoid (GL (Fin 3) ℚ_[5]))
        (integralSubgroup (Fin 3) (𝒪[ℚ_[5]] : Subring ℚ_[5]))
        (integralSubgroup (Fin 3) (𝒪[ℚ_[5]] : Subring ℚ_[5])) :=
      isHeckeTriple_integralSubgroup (F := ℚ_[5]) 3
    have hϖ5 : TauCeti.IsUniformizer ℚ_[5] ϖ5 :=
      @TauCeti.Padic.isUniformizer_natCast_self 5 ⟨by decide⟩
    let sqrt5 : ℝˣ := Units.mk0 (Real.sqrt 5) (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hsq5 : (sqrt5 : ℝ) ^ 2 = (5 : ℝ) := by
      change Real.sqrt 5 ^ 2 = (5 : ℝ); exact Real.sq_sqrt (by norm_num)
    have hsqrt5 : (sqrt5 : ℝ) ^ 2 = (Nat.card 𝓀[ℚ_[5]] : ℝ) := by
      rw [Padic.natCard_residueField]; exact hsq5
    let u5 : Fin 3 → ℝˣ :=
      ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num), Units.mk0 7 (by norm_num)]
    let χ5 := tupleSatakeChar u5
    have h1 := satakeTransform_minusculeHeckeElem ℚ_[5] ℝ (n := 3) hϖ5 sqrt5 hsqrt5 1
    have h2 := satakeTransform_minusculeHeckeElem ℚ_[5] ℝ (n := 3) hϖ5 sqrt5 hsqrt5 2
    rw [show 1 * (3 - 1) = 2 from rfl, hsq5] at h1
    rw [show 2 * (3 - 2) = 2 from rfl, hsq5] at h2
    refine ⟨sqrt5, χ5, hsqrt5, h1, h2, ?_, ?_⟩
    · rw [eval_satakeTransform_sphericalEichlerShimuraPoly ℚ_[5] ℝ ℝ hϖ5 sqrt5 hsqrt5 χ5,
        Fin.prod_univ_three, tupleSatakeChar_single, tupleSatakeChar_single,
        tupleSatakeChar_single]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, show 3 - 1 = 2 from rfl, hsq5]
      norm_num [u5]
    · rw [eval_satakeTransform_sphericalDualEichlerShimuraPoly ℚ_[5] ℝ ℝ hϖ5 sqrt5 hsqrt5 χ5,
        Fin.prod_univ_three]
      simp only [Units.val_inv_eq_inv_val, Algebra.algebraMap_self, RingHom.id_apply,
        show 3 - 1 = 2 from rfl, hsq5]
      rw [tupleSatakeChar_single, tupleSatakeChar_single, tupleSatakeChar_single]
      norm_num [u5]

end PadicWitnesses

end Matrix.GeneralLinearGroup
