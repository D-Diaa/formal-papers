module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombBirkhoffBasis

/-!
# Universal Birkhoff Two-Chart Algebras

For fixed integers `r ≥ 2`, `s ≥ 1` with `d = khoslaDegree r s` and weights
`w = birkhoffWeight r s`, this module defines:

1. **Polynomial reversal** `polyRev n p` of degree-bounded univariate polynomials over any
   commutative ring `R`;
2. **Birkhoff structure constants** `IsBirkhoffConst r s c` and the associated free `R[X]`-algebra
   `BirkhoffAlg hr c hc` of rank `d`, its reversed partner `birkhoffRevConst c` (giving Chart 1
   without duplicating code), functorial base change `birkhoffAlgMap`, and the gluing isomorphism
   `birkhoffGlueEquiv` between their localizations away from `T` and `T'`.
-/

@[expose] public section

open scoped BigOperators Polynomial

universe u

namespace AlgebraicGeometry

section PolyRev

variable {R : Type*} [CommRing R]

/-- Reverse a univariate polynomial `p` with respect to degree bound `n`:
`polyRev n p = ∑ a ≤ n, p.coeff a • X ^ (n - a)`. -/
noncomputable def polyRev (n : ℕ) (p : R[X]) : R[X] :=
  ∑ a ∈ Finset.range (n + 1), Polynomial.C (p.coeff a) * Polynomial.X ^ (n - a)

@[simp]
theorem polyRev_zero (n : ℕ) : polyRev n (0 : R[X]) = 0 := by
  simp [polyRev]

@[simp]
theorem polyRev_one_zero : polyRev 0 (1 : R[X]) = 1 := by
  simp [polyRev]

theorem polyRev_coeff (n : ℕ) (p : R[X]) (m : ℕ) :
    (polyRev n p).coeff m = if m ≤ n then p.coeff (n - m) else 0 := by
  unfold polyRev
  change (Polynomial.lcoeff R m) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hm : m ≤ n
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single (n - m)]
    · have hsub : n - (n - m) = m := Nat.sub_sub_self hm
      simp [hsub]
    · intro a ha hne
      rw [Finset.mem_range] at ha
      have hne' : m ≠ n - a := by omega
      simp [hne']
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mem_range] at ha
    have hne' : m ≠ n - a := by omega
    simp [hne']

theorem natDegree_polyRev_le (n : ℕ) (p : R[X]) : (polyRev n p).natDegree ≤ n := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
  rw [polyRev_coeff]
  simp [show ¬ m ≤ n by omega]

theorem polyRev_add (n : ℕ) (p q : R[X]) : polyRev n (p + q) = polyRev n p + polyRev n q := by
  ext m
  rw [Polynomial.coeff_add, polyRev_coeff, polyRev_coeff, polyRev_coeff]
  split_ifs <;> simp

theorem polyRev_sum {ι : Type*} (t : Finset ι) (n : ℕ) (f : ι → R[X]) :
    polyRev n (∑ i ∈ t, f i) = ∑ i ∈ t, polyRev n (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, polyRev_add, ih]

theorem polyRev_mul {m n : ℕ} {p q : R[X]} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    polyRev (m + n) (p * q) = polyRev m p * polyRev n q := by
  ext k
  rw [polyRev_coeff, Polynomial.coeff_mul]
  by_cases hk : k ≤ m + n
  · simp only [hk, ↓reduceIte, Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ p.coeff a * q.coeff b)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (polyRev m p).coeff a * (polyRev n q).coeff b)]
    have hlhs : ∑ a ∈ Finset.range (m + n - k + 1), p.coeff a * q.coeff (m + n - k - a) =
        ∑ a ∈ Finset.range (m + 1), if a ≤ m + n - k ∧ m + n - k - a ≤ n then
          p.coeff a * q.coeff (m + n - k - a) else 0 := by
      have h1 : ∀ a ∈ Finset.range (m + n - k + 1),
          p.coeff a * q.coeff (m + n - k - a) =
            if a ≤ m ∧ m + n - k - a ≤ n then p.coeff a * q.coeff (m + n - k - a) else 0 := by
        intro a _
        by_cases h : a ≤ m ∧ m + n - k - a ≤ n
        · simp [h]
        · simp only [h, ↓reduceIte]
          by_cases ha : a ≤ m
          · have hgt : n < m + n - k - a := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hgt), mul_zero]
          · have hgt : m < a := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt), zero_mul]
      rw [Finset.sum_congr rfl h1]
      refine Finset.sum_bij_ne_zero (fun a _ _ ↦ a) ?_ ?_ ?_ ?_
      · intro a _ hne
        have hcond : a ≤ m ∧ m + n - k - a ≤ n := by
          by_contra hc; simp only [hc, ↓reduceIte] at hne; exact hne rfl
        exact Finset.mem_range.mpr (by omega)
      · intro a₁ _ _ a₂ _ _ h; exact h
      · intro a ha hne
        rw [Finset.mem_range] at ha
        have hcond : a ≤ m + n - k ∧ m + n - k - a ≤ n := by
          by_contra hc; simp only [hc, ↓reduceIte] at hne; exact hne rfl
        refine ⟨a, Finset.mem_range.mpr (by omega), ?_, rfl⟩
        have hcond' : a ≤ m ∧ m + n - k - a ≤ n := ⟨by omega, hcond.2⟩
        simp only [hcond', and_self, ↓reduceIte]
        simp only [hcond, and_self, ↓reduceIte] at hne
        exact hne
      · intro a ha hne
        rw [Finset.mem_range] at ha
        have hcond : a ≤ m ∧ m + n - k - a ≤ n := by
          by_contra hc; simp only [hc, ↓reduceIte] at hne; exact hne rfl
        have hcond' : a ≤ m + n - k ∧ m + n - k - a ≤ n := ⟨by omega, hcond.2⟩
        simp [hcond, hcond']
    rw [hlhs]
    refine Finset.sum_bij_ne_zero (fun a _ _ ↦ m - a) ?_ ?_ ?_ ?_
    · intro a ha hne
      rw [Finset.mem_range] at ha
      have hcond : a ≤ m + n - k ∧ m + n - k - a ≤ n := by
        by_contra hc; simp only [hc, ↓reduceIte] at hne; exact hne rfl
      exact Finset.mem_range.mpr (by omega)
    · intro a₁ ha₁ _ a₂ ha₂ _ h
      rw [Finset.mem_range] at ha₁ ha₂
      omega
    · intro b hb hne
      rw [Finset.mem_range] at hb
      rw [polyRev_coeff, polyRev_coeff] at hne
      have hbm : b ≤ m := by
        by_contra hc; simp only [hc, ↓reduceIte, zero_mul] at hne; exact hne rfl
      have hkb : k - b ≤ n := by
        by_contra hc; simp only [hc, ↓reduceIte, mul_zero] at hne; exact hne rfl
      refine ⟨m - b, Finset.mem_range.mpr (by omega), ?_, by omega⟩
      have hsub : m + n - k - (m - b) = n - (k - b) := by omega
      have hcond : m - b ≤ m + n - k ∧ n - (k - b) ≤ n := by omega
      simp only [hsub, hcond.1, hcond.2, and_self, ↓reduceIte]
      simp only [hbm, hkb, ↓reduceIte] at hne
      exact hne
    · intro a ha hne
      rw [Finset.mem_range] at ha
      have hcond : a ≤ m + n - k ∧ m + n - k - a ≤ n := by
        by_contra hc; simp only [hc, ↓reduceIte] at hne; exact hne rfl
      have hm1 : m - a ≤ m := by omega
      have hn1 : k - (m - a) ≤ n := by omega
      have h1 : m - (m - a) = a := by omega
      have h2 : n - (k - (m - a)) = m + n - k - a := by omega
      simp [hcond, polyRev_coeff, hm1, hn1, h1, h2]
  · simp only [hk, ↓reduceIte]
    symm
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [polyRev_coeff, polyRev_coeff]
    by_cases h1 : x.1 ≤ m
    · have h2 : ¬ x.2 ≤ n := by omega
      simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

theorem polyRev_polyRev {n : ℕ} {p : R[X]} (hp : p.natDegree ≤ n) :
    polyRev n (polyRev n p) = p := by
  ext m
  rw [polyRev_coeff]
  by_cases hm : m ≤ n
  · have hsub : n - m ≤ n := by omega
    simp only [hm, ↓reduceIte, polyRev_coeff, hsub, Nat.sub_sub_self hm]
  · simp only [hm, ↓reduceIte]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))).symm

theorem polyRev_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (p : R[X]) :
    (polyRev n p).map φ = polyRev n (p.map φ) := by
  ext m
  rw [Polynomial.coeff_map, polyRev_coeff, polyRev_coeff]
  split_ifs
  · rw [Polynomial.coeff_map]
  · exact map_zero φ

theorem aeval_polyRev {A : Type*} [CommRing A] [Algebra R A] {t s : A} (hst : s * t = 1)
    {n : ℕ} {p : R[X]} (hp : p.natDegree ≤ n) :
    Polynomial.aeval s (polyRev n p) = s ^ n * Polynomial.aeval t p := by
  unfold polyRev
  rw [map_sum]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_range] at ha
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  have hst_pow : s ^ n * t ^ a = s ^ (n - a) := by
    have hsplit : n = (n - a) + a := by omega
    calc s ^ n * t ^ a = s ^ ((n - a) + a) * t ^ a := by rw [← hsplit]
      _ = s ^ (n - a) * (s ^ a * t ^ a) := by rw [pow_add, mul_assoc]
      _ = s ^ (n - a) := by rw [← mul_pow, hst, one_pow, mul_one]
  calc algebraMap R A (p.coeff a) * s ^ (n - a)
      = algebraMap R A (p.coeff a) * (s ^ n * t ^ a) := by rw [hst_pow]
    _ = s ^ n * (algebraMap R A (p.coeff a) * t ^ a) := by ring

theorem aeval_polyRev_derivative {A : Type*} [CommRing A] [Algebra R A] {t s : A}
    (hst : s * t = 1) {n : ℕ} {p : R[X]} (hp : p.natDegree ≤ n) :
    s ^ n * Polynomial.aeval t (polyRev n p).derivative =
      (n : A) * s * Polynomial.aeval s p - s ^ 2 * Polynomial.aeval s p.derivative := by
  have hrev : (polyRev n p).derivative =
      ∑ a ∈ Finset.range (n + 1),
        Polynomial.C (p.coeff a) * Polynomial.C ((n - a : ℕ) : R) * Polynomial.X ^ (n - a - 1) := by
    unfold polyRev
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, mul_assoc]
  have hder : p.derivative =
      ∑ a ∈ Finset.range (n + 1),
        Polynomial.C (p.coeff a) * Polynomial.C (a : R) * Polynomial.X ^ (a - 1) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, mul_assoc]
  have hpaev : Polynomial.aeval s p =
      ∑ a ∈ Finset.range (n + 1), algebraMap R A (p.coeff a) * s ^ a := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  rw [hrev, hder, hpaev]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_range] at ha
  simp only [map_mul, map_pow, map_natCast, Polynomial.aeval_C, Polynomial.aeval_X]
  have h1 : s ^ n * ((n - a : ℕ) : A) * t ^ (n - a - 1) =
      (n : A) * s ^ (a + 1) - (a : A) * s ^ (a + 1) := by
    by_cases han : a = n
    · subst han; simp
    · have hlt : a < n := by omega
      have hcast : ((n - a : ℕ) : A) = (n : A) - (a : A) := Nat.cast_sub (le_of_lt hlt)
      have hpow : s ^ n * t ^ (n - a - 1) = s ^ (a + 1) := by
        have hsplit : n = (a + 1) + (n - a - 1) := by omega
        calc s ^ n * t ^ (n - a - 1)
            = s ^ ((a + 1) + (n - a - 1)) * t ^ (n - a - 1) := by rw [← hsplit]
          _ = s ^ (a + 1) * (s ^ (n - a - 1) * t ^ (n - a - 1)) := by rw [pow_add, mul_assoc]
          _ = s ^ (a + 1) := by rw [← mul_pow, hst, one_pow, mul_one]
      rw [hcast]
      calc s ^ n * ((n : A) - (a : A)) * t ^ (n - a - 1)
          = ((n : A) - (a : A)) * (s ^ n * t ^ (n - a - 1)) := by ring
        _ = ((n : A) - (a : A)) * s ^ (a + 1) := by rw [hpow]
        _ = (n : A) * s ^ (a + 1) - (a : A) * s ^ (a + 1) := by ring
  have h2 : s ^ 2 * ((a : A) * s ^ (a - 1)) = (a : A) * s ^ (a + 1) := by
    rcases a with _ | a
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  calc s ^ n * (algebraMap R A (p.coeff a) * ((n - a : ℕ) : A) * t ^ (n - a - 1))
      = algebraMap R A (p.coeff a) * (s ^ n * ((n - a : ℕ) : A) * t ^ (n - a - 1)) := by ring
    _ = algebraMap R A (p.coeff a) * ((n : A) * s ^ (a + 1) - (a : A) * s ^ (a + 1)) := by rw [h1]
    _ = (n : A) * s * (algebraMap R A (p.coeff a) * s ^ a) -
          algebraMap R A (p.coeff a) * ((a : A) * s ^ (a + 1)) := by rw [pow_succ]; ring
    _ = (n : A) * s * (algebraMap R A (p.coeff a) * s ^ a) -
          s ^ 2 * (algebraMap R A (p.coeff a) * (a : A) * s ^ (a - 1)) := by
        rw [← h2]; ring

end PolyRev

section BirkhoffConstants

/-- Axioms for a Birkhoff--Grothendieck multiplication table `c i j l : R[X]` of degree
`khoslaDegree r s` and weights `birkhoffWeight r s`: degree bounds, unitality at index `0`,
commutativity, and associativity. -/
def IsBirkhoffConst {R : Type*} [CommRing R] (r s : ℕ)
    (c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]) : Prop :=
  (∀ i j l, (birkhoffWeight r s i + birkhoffWeight r s j < birkhoffWeight r s l → c i j l = 0) ∧
    (birkhoffWeight r s l ≤ birkhoffWeight r s i + birkhoffWeight r s j →
      (c i j l).natDegree ≤
        birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l)) ∧
  (∀ i j l, i.val = 0 → c i j l = if j = l then 1 else 0) ∧
  (∀ i j l, c i j l = c j i l) ∧
  (∀ i j m n, ∑ l, c i j l * c l m n = ∑ l, c i l n * c j m l)

/-- Reversed Birkhoff structure constants defining Chart 1 (`t⁻¹`-chart). -/
noncomputable def birkhoffRevConst {R : Type*} [CommRing R] {r s : ℕ}
    (c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X])
    (i j l : Fin (khoslaDegree r s)) : R[X] :=
  if birkhoffWeight r s l ≤ birkhoffWeight r s i + birkhoffWeight r s j then
    polyRev (birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l) (c i j l)
  else 0

/-- Base-changed Birkhoff structure constants along a ring homomorphism `φ : R →+* S`. -/
noncomputable def birkhoffMapConst {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {r s : ℕ}
    (c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X])
    (i j l : Fin (khoslaDegree r s)) : S[X] :=
  (c i j l).map φ

@[simp]
theorem birkhoffMapConst_apply {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {r s : ℕ}
    (c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X])
    (i j l : Fin (khoslaDegree r s)) :
    birkhoffMapConst φ c i j l = (c i j l).map φ := rfl

theorem birkhoffRevConst_of_le {R : Type*} [CommRing R] {r s : ℕ}
    (c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X])
    {i j l : Fin (khoslaDegree r s)}
    (hle : birkhoffWeight r s l ≤ birkhoffWeight r s i + birkhoffWeight r s j) :
    birkhoffRevConst c i j l =
      polyRev (birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l) (c i j l) := by
  simp only [birkhoffRevConst, hle, ↓reduceIte]

theorem birkhoffRevConst_of_gt {R : Type*} [CommRing R] {r s : ℕ}
    (c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X])
    {i j l : Fin (khoslaDegree r s)}
    (hlt : birkhoffWeight r s i + birkhoffWeight r s j < birkhoffWeight r s l) :
    birkhoffRevConst c i j l = 0 := by
  have hnot : ¬ birkhoffWeight r s l ≤ birkhoffWeight r s i + birkhoffWeight r s j := by omega
  simp only [birkhoffRevConst, hnot, ↓reduceIte]

theorem IsBirkhoffConst.rev {R : Type*} [CommRing R] {r s : ℕ}
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    IsBirkhoffConst r s (birkhoffRevConst c) := by
  obtain ⟨hdeg, hunit, hcomm, hassoc⟩ := hc
  refine ⟨fun i j l ↦ ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩, fun i j l hi0 ↦ ?_, fun i j l ↦ ?_,
    fun i j m n ↦ ?_⟩
  · unfold birkhoffRevConst; simp [show ¬ birkhoffWeight r s l ≤
      birkhoffWeight r s i + birkhoffWeight r s j by omega]
  · unfold birkhoffRevConst; simp only [hle, ↓reduceIte]; exact natDegree_polyRev_le _ _
  · have hi_eq : i = ⟨0, lt_of_eq_of_lt hi0.symm i.isLt⟩ := Fin.ext hi0
    have hwi : birkhoffWeight r s i = 0 := by rw [hi_eq, birkhoffWeight_zero]
    unfold birkhoffRevConst
    rw [hunit i j l hi0]
    by_cases hjl : j = l
    · subst hjl
      have hle : birkhoffWeight r s j ≤ birkhoffWeight r s i + birkhoffWeight r s j := by omega
      have hsub : birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s j = 0 := by omega
      simp only [hle, ↓reduceIte, hsub, polyRev_one_zero]
    · simp only [hjl, ↓reduceIte]
      split_ifs <;> simp
  · unfold birkhoffRevConst
    rw [hcomm i j l, add_comm (birkhoffWeight r s i) (birkhoffWeight r s j)]
  · by_cases hle : birkhoffWeight r s n ≤
        birkhoffWeight r s i + birkhoffWeight r s j + birkhoffWeight r s m
    · let N : ℕ := birkhoffWeight r s i + birkhoffWeight r s j + birkhoffWeight r s m -
        birkhoffWeight r s n
      have hL : ∀ l, birkhoffRevConst c i j l * birkhoffRevConst c l m n =
          polyRev N (c i j l * c l m n) := fun l ↦ by
        unfold birkhoffRevConst
        by_cases h1 : birkhoffWeight r s l ≤ birkhoffWeight r s i + birkhoffWeight r s j
        · by_cases h2 : birkhoffWeight r s n ≤ birkhoffWeight r s l + birkhoffWeight r s m
          · simp only [h1, h2, ↓reduceIte]
            have hN : (birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l) +
                (birkhoffWeight r s l + birkhoffWeight r s m - birkhoffWeight r s n) = N := by omega
            rw [← polyRev_mul ((hdeg i j l).2 h1) ((hdeg l m n).2 h2), hN]
          · simp only [h1, h2, ↓reduceIte, mul_zero, (hdeg l m n).1 (by omega), polyRev_zero]
        · simp only [h1, ↓reduceIte, zero_mul, (hdeg i j l).1 (by omega), polyRev_zero]
      have hR : ∀ l, birkhoffRevConst c i l n * birkhoffRevConst c j m l =
          polyRev N (c i l n * c j m l) := fun l ↦ by
        unfold birkhoffRevConst
        by_cases h1 : birkhoffWeight r s l ≤ birkhoffWeight r s j + birkhoffWeight r s m
        · by_cases h2 : birkhoffWeight r s n ≤ birkhoffWeight r s i + birkhoffWeight r s l
          · simp only [h1, h2, ↓reduceIte]
            have hN : (birkhoffWeight r s i + birkhoffWeight r s l - birkhoffWeight r s n) +
                (birkhoffWeight r s j + birkhoffWeight r s m - birkhoffWeight r s l) = N := by omega
            rw [← polyRev_mul ((hdeg i l n).2 h2) ((hdeg j m l).2 h1), hN]
          · simp only [h2, ↓reduceIte, zero_mul, (hdeg i l n).1 (by omega), polyRev_zero]
        · simp only [h1, ↓reduceIte, mul_zero, (hdeg j m l).1 (by omega), polyRev_zero]
      simp_rw [hL, hR, ← polyRev_sum, hassoc i j m n]
    · have hL : ∑ l, birkhoffRevConst c i j l * birkhoffRevConst c l m n = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        unfold birkhoffRevConst
        by_cases h1 : birkhoffWeight r s l ≤ birkhoffWeight r s i + birkhoffWeight r s j
        · have h2 : ¬ birkhoffWeight r s n ≤ birkhoffWeight r s l + birkhoffWeight r s m := by omega
          simp only [h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      have hR : ∑ l, birkhoffRevConst c i l n * birkhoffRevConst c j m l = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        unfold birkhoffRevConst
        by_cases h1 : birkhoffWeight r s l ≤ birkhoffWeight r s j + birkhoffWeight r s m
        · have h2 : ¬ birkhoffWeight r s n ≤ birkhoffWeight r s i + birkhoffWeight r s l := by omega
          simp only [h2, ↓reduceIte, zero_mul]
        · simp only [h1, ↓reduceIte, mul_zero]
      rw [hL, hR]

theorem IsBirkhoffConst.rev_rev {R : Type*} [CommRing R] {r s : ℕ}
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    birkhoffRevConst (birkhoffRevConst c) = c := by
  funext i j l
  unfold birkhoffRevConst
  by_cases hle : birkhoffWeight r s l ≤ birkhoffWeight r s i + birkhoffWeight r s j
  · simp only [hle, ↓reduceIte]
    exact polyRev_polyRev ((hc.1 i j l).2 hle)
  · simp only [hle, ↓reduceIte]
    exact (hc.1 i j l).1 (by omega) |>.symm

theorem IsBirkhoffConst.map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {r s : ℕ}
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    IsBirkhoffConst r s (birkhoffMapConst φ c) := by
  obtain ⟨hdeg, hunit, hcomm, hassoc⟩ := hc
  refine ⟨fun i j l ↦ ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩, fun i j l hi0 ↦ ?_, fun i j l ↦ ?_,
    fun i j m n ↦ ?_⟩
  · simp [birkhoffMapConst, (hdeg i j l).1 hlt]
  · exact (Polynomial.natDegree_map_le (f := φ)).trans ((hdeg i j l).2 hle)
  · simp only [birkhoffMapConst, hunit i j l hi0]
    split_ifs <;> simp
  · simp only [birkhoffMapConst, hcomm i j l]
  · simp only [birkhoffMapConst, ← Polynomial.map_mul, ← Polynomial.map_sum, hassoc i j m n]

theorem birkhoffRevConst_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {r s : ℕ}
    (c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]) :
    birkhoffRevConst (birkhoffMapConst φ c) = birkhoffMapConst φ (birkhoffRevConst c) := by
  funext i j l
  unfold birkhoffRevConst birkhoffMapConst
  by_cases hle : birkhoffWeight r s l ≤ birkhoffWeight r s i + birkhoffWeight r s j
  · simp only [hle, ↓reduceIte, polyRev_map]
  · simp only [hle, ↓reduceIte, Polynomial.map_zero]

end BirkhoffConstants

section BirkhoffAlgebraDef

theorem khoslaDegree_pos {r s : ℕ} (hr : 2 ≤ r) : 0 < khoslaDegree r s := by
  rw [khoslaDegree_def]; nlinarith

variable {R : Type u} [CommRing R] {r s : ℕ}

/-- The free `R[X]`-algebra of rank `khoslaDegree r s` defined by Birkhoff structure constants
`c` satisfying `IsBirkhoffConst r s c`. -/
structure BirkhoffAlg (hr : 2 ≤ r)
    (c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X])
    (hc : IsBirkhoffConst r s c) where
  /-- Coordinates in the free `R[X]`-basis `b₀, ..., b_{d-1}`. -/
  coord : Fin (khoslaDegree r s) → R[X]

section BirkhoffRingInst

variable {hr : 2 ≤ r}
  {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
  {hc : IsBirkhoffConst r s c}

theorem BirkhoffAlg.ext {x y : BirkhoffAlg hr c hc}
    (h : ∀ l : Fin (khoslaDegree r s), x.coord l = y.coord l) : x = y := by
  cases x; cases y; congr; exact funext h

noncomputable instance : Zero (BirkhoffAlg hr c hc) := ⟨⟨0⟩⟩

noncomputable instance : One (BirkhoffAlg hr c hc) := ⟨⟨fun l ↦ if l.val = 0 then 1 else 0⟩⟩

noncomputable instance : Add (BirkhoffAlg hr c hc) := ⟨fun x y ↦ ⟨x.coord + y.coord⟩⟩

noncomputable instance : Neg (BirkhoffAlg hr c hc) := ⟨fun x ↦ ⟨-x.coord⟩⟩

noncomputable instance : Sub (BirkhoffAlg hr c hc) := ⟨fun x y ↦ ⟨x.coord - y.coord⟩⟩

noncomputable instance : Mul (BirkhoffAlg hr c hc) :=
  ⟨fun x y ↦ ⟨fun l ↦ ∑ i, ∑ j, x.coord i * y.coord j * c i j l⟩⟩

noncomputable instance : SMul ℕ (BirkhoffAlg hr c hc) := ⟨fun n x ↦ ⟨n • x.coord⟩⟩

noncomputable instance : SMul ℤ (BirkhoffAlg hr c hc) := ⟨fun n x ↦ ⟨n • x.coord⟩⟩

@[simp] theorem BirkhoffAlg.zero_coord (l : Fin (khoslaDegree r s)) :
    (0 : BirkhoffAlg hr c hc).coord l = 0 := rfl

@[simp] theorem BirkhoffAlg.one_coord (l : Fin (khoslaDegree r s)) :
    (1 : BirkhoffAlg hr c hc).coord l = if l.val = 0 then 1 else 0 := rfl

@[simp] theorem BirkhoffAlg.add_coord (x y : BirkhoffAlg hr c hc) (l : Fin (khoslaDegree r s)) :
    (x + y).coord l = x.coord l + y.coord l := rfl

@[simp] theorem BirkhoffAlg.neg_coord (x : BirkhoffAlg hr c hc) (l : Fin (khoslaDegree r s)) :
    (-x).coord l = -x.coord l := rfl

@[simp] theorem BirkhoffAlg.sub_coord (x y : BirkhoffAlg hr c hc) (l : Fin (khoslaDegree r s)) :
    (x - y).coord l = x.coord l - y.coord l := rfl

@[simp] theorem BirkhoffAlg.mul_coord (x y : BirkhoffAlg hr c hc) (l : Fin (khoslaDegree r s)) :
    (x * y).coord l = ∑ i, ∑ j, x.coord i * y.coord j * c i j l := rfl

noncomputable instance : CommRing (BirkhoffAlg hr c hc) where
  add_assoc a b d := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.add_coord, add_assoc]
  zero_add a := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.add_coord, BirkhoffAlg.zero_coord, zero_add]
  add_zero a := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.add_coord, BirkhoffAlg.zero_coord, add_zero]
  nsmul := (· • ·)
  nsmul_zero a := BirkhoffAlg.ext fun l ↦ by
    change (0 • a.coord) l = 0; simp only [Pi.smul_apply, zero_smul]
  nsmul_succ n a := BirkhoffAlg.ext fun l ↦ by
    change ((n + 1) • a.coord) l = (n • a.coord) l + a.coord l
    simp only [Pi.smul_apply, add_smul, one_smul]
  zsmul := (· • ·)
  zsmul_zero' a := BirkhoffAlg.ext fun l ↦ by
    change ((0 : ℤ) • a.coord) l = 0; simp only [Pi.smul_apply, zero_smul]
  zsmul_succ' n a := BirkhoffAlg.ext fun l ↦ by
    change (((n.succ : ℕ) : ℤ) • a.coord) l = ((n : ℤ) • a.coord) l + a.coord l
    simp only [Pi.smul_apply, Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' n a := BirkhoffAlg.ext fun l ↦ by
    change (Int.negSucc n • a.coord) l = -(((n + 1 : ℕ) : ℤ) • a.coord) l
    simp only [Pi.smul_apply, Int.negSucc_eq, neg_smul, Nat.cast_add, Nat.cast_one]
  neg_add_cancel a := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.add_coord, BirkhoffAlg.neg_coord, BirkhoffAlg.zero_coord, neg_add_cancel]
  sub_eq_add_neg a b := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.sub_coord, BirkhoffAlg.add_coord, BirkhoffAlg.neg_coord, sub_eq_add_neg]
  add_comm a b := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.add_coord, add_comm]
  left_distrib a b d := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.mul_coord, BirkhoffAlg.add_coord, mul_add, add_mul,
      Finset.sum_add_distrib]
  right_distrib a b d := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.mul_coord, BirkhoffAlg.add_coord, add_mul, Finset.sum_add_distrib]
  zero_mul a := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.mul_coord, BirkhoffAlg.zero_coord, zero_mul, Finset.sum_const_zero]
  mul_zero a := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.mul_coord, BirkhoffAlg.zero_coord, mul_zero, zero_mul,
      Finset.sum_const_zero]
  one_mul a := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.mul_coord, BirkhoffAlg.one_coord]
    let i0 : Fin (khoslaDegree r s) := ⟨0, khoslaDegree_pos hr⟩
    rw [Finset.sum_eq_single i0]
    · simp only [i0, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single l]
      · rw [hc.2.1 ⟨0, khoslaDegree_pos hr⟩ l l rfl]
        simp only [↓reduceIte, mul_one]
      · intro j _ hjl
        rw [hc.2.1 ⟨0, khoslaDegree_pos hr⟩ j l rfl]
        simp only [hjl, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ l) h
    · intro i _ hi
      have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp only [hi0, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ i0) h
  mul_one a := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.mul_coord, BirkhoffAlg.one_coord]
    let i0 : Fin (khoslaDegree r s) := ⟨0, khoslaDegree_pos hr⟩
    rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single i0]
      · simp only [i0, ↓reduceIte, mul_one]
        rw [hc.2.2.1 l ⟨0, khoslaDegree_pos hr⟩ l, hc.2.1 ⟨0, khoslaDegree_pos hr⟩ l l rfl]
        simp only [↓reduceIte, mul_one]
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp only [hj0, ↓reduceIte, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i0) h
    · intro i _ hil
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j.val = 0
      · simp only [hj, ↓reduceIte, mul_one]
        rw [hc.2.2.1 i j l, hc.2.1 j i l hj]
        simp only [hil, ↓reduceIte, mul_zero]
      · simp only [hj, ↓reduceIte, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ l) h
  mul_comm a b := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.mul_coord]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc.2.2.1 i j l]
    ring
  mul_assoc a b d := BirkhoffAlg.ext fun n ↦ by
    simp only [BirkhoffAlg.mul_coord, Finset.sum_mul, Finset.mul_sum]
    calc ∑ l, ∑ m, ∑ i, ∑ j, a.coord i * b.coord j * c i j l * d.coord m * c l m n
        = ∑ i, ∑ j, ∑ m, a.coord i * b.coord j * d.coord m * (∑ l, c i j l * c l m n) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ i, ∑ j, ∑ m, a.coord i * b.coord j * d.coord m * (∑ l, c i l n * c j m l) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun m _ ↦ by rw [hc.2.2.2 i j m n]
      _ = ∑ i, ∑ l, ∑ j, ∑ m, a.coord i * (b.coord j * d.coord m * c j m l) * c i l n := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.mul_sum]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun m _ ↦ by ring

@[simp]
theorem BirkhoffAlg.sum_coord {ι : Type*} (t : Finset ι) (f : ι → BirkhoffAlg hr c hc)
    (l : Fin (khoslaDegree r s)) :
    (∑ a ∈ t, f a).coord l = ∑ a ∈ t, (f a).coord l := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, BirkhoffAlg.zero_coord]
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha, BirkhoffAlg.add_coord, ih]

end BirkhoffRingInst

/-- Canonical `R[X]`-algebra structure on `BirkhoffAlg hr c hc`. -/
noncomputable def birkhoffPolyHom (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    R[X] →+* BirkhoffAlg hr c hc where
  toFun p := ⟨fun l ↦ if l.val = 0 then p else 0⟩
  map_one' := rfl
  map_mul' p q := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.mul_coord]
    let i0 : Fin (khoslaDegree r s) := ⟨0, khoslaDegree_pos hr⟩
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single i0]
      · simp only [i0, ↓reduceIte]
        rw [hc.2.1 ⟨0, khoslaDegree_pos hr⟩ ⟨0, khoslaDegree_pos hr⟩ l rfl]
        by_cases hl : l.val = 0
        · have hli : (⟨0, khoslaDegree_pos hr⟩ : Fin (khoslaDegree r s)) = l := Fin.ext hl.symm
          simp only [hl, hli, ↓reduceIte, mul_one]
        · have hli : (⟨0, khoslaDegree_pos hr⟩ : Fin (khoslaDegree r s)) ≠ l :=
            fun h ↦ hl (congrArg Fin.val h).symm
          simp only [hl, hli, ↓reduceIte, mul_zero]
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp only [hj0, ↓reduceIte, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i0) h
    · intro i _ hi
      have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp only [hi0, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ i0) h
  map_zero' := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.zero_coord, ite_self]
  map_add' p q := BirkhoffAlg.ext fun l ↦ by
    change (if l.val = 0 then p + q else 0) =
      (if l.val = 0 then p else 0) + (if l.val = 0 then q else 0)
    split_ifs <;> simp

noncomputable instance {hr : 2 ≤ r}
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    {hc : IsBirkhoffConst r s c} : Algebra R[X] (BirkhoffAlg hr c hc) :=
  (birkhoffPolyHom hr hc).toAlgebra

noncomputable instance {hr : 2 ≤ r}
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    {hc : IsBirkhoffConst r s c} : Algebra R (BirkhoffAlg hr c hc) :=
  ((birkhoffPolyHom hr hc).comp Polynomial.C).toAlgebra

instance {hr : 2 ≤ r}
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    {hc : IsBirkhoffConst r s c} : IsScalarTower R R[X] (BirkhoffAlg hr c hc) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

@[simp]
theorem BirkhoffAlg.algebraMap_poly_coord {hr : 2 ≤ r}
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    {hc : IsBirkhoffConst r s c} (p : R[X]) (l : Fin (khoslaDegree r s)) :
    (algebraMap R[X] (BirkhoffAlg hr c hc) p).coord l = if l.val = 0 then p else 0 := rfl

@[simp]
theorem BirkhoffAlg.algebraMap_base_coord {hr : 2 ≤ r}
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    {hc : IsBirkhoffConst r s c} (a : R) (l : Fin (khoslaDegree r s)) :
    (algebraMap R (BirkhoffAlg hr c hc) a).coord l =
      if l.val = 0 then Polynomial.C a else 0 := rfl

/-- The distinguished polynomial variable `T = algebraMap R[X] (BirkhoffAlg hr c hc) X`. -/
noncomputable def birkhoffT (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) : BirkhoffAlg hr c hc :=
  algebraMap R[X] (BirkhoffAlg hr c hc) Polynomial.X

/-- The `i`-th Birkhoff `R[X]`-basis element of `BirkhoffAlg hr c hc`. -/
noncomputable def birkhoffGen (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) (i : Fin (khoslaDegree r s)) : BirkhoffAlg hr c hc :=
  ⟨fun l ↦ if l = i then 1 else 0⟩

section BirkhoffGenLemmas

variable {hr : 2 ≤ r}
  {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
  {hc : IsBirkhoffConst r s c}

@[simp]
theorem birkhoffGen_coord (i l : Fin (khoslaDegree r s)) :
    (birkhoffGen hr hc i).coord l = if l = i then 1 else 0 := rfl

theorem birkhoffGen_zero :
    birkhoffGen hr hc ⟨0, khoslaDegree_pos hr⟩ = 1 := BirkhoffAlg.ext fun l ↦ by
  simp only [birkhoffGen_coord, BirkhoffAlg.one_coord]
  by_cases hl : l.val = 0
  · have hle : l = ⟨0, khoslaDegree_pos hr⟩ := Fin.ext hl
    simp only [hle, ↓reduceIte]
  · have hne : l ≠ ⟨0, khoslaDegree_pos hr⟩ := fun h ↦ hl (congrArg Fin.val h)
    simp only [hl, hne, ↓reduceIte]

theorem birkhoffPoly_mul_coord (p : R[X]) (x : BirkhoffAlg hr c hc)
    (l : Fin (khoslaDegree r s)) :
    (algebraMap R[X] (BirkhoffAlg hr c hc) p * x).coord l = p * x.coord l := by
  simp only [BirkhoffAlg.mul_coord, BirkhoffAlg.algebraMap_poly_coord]
  let i0 : Fin (khoslaDegree r s) := ⟨0, khoslaDegree_pos hr⟩
  rw [Finset.sum_eq_single i0]
  · simp only [i0, ↓reduceIte]
    rw [Finset.sum_eq_single l]
    · rw [hc.2.1 ⟨0, khoslaDegree_pos hr⟩ l l rfl]; simp only [↓reduceIte, mul_one]
    · intro j _ hjl
      rw [hc.2.1 ⟨0, khoslaDegree_pos hr⟩ j l rfl]; simp only [hjl, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ l) h
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp only [hi0, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  · intro h; exact absurd (Finset.mem_univ i0) h

theorem birkhoffAlg_eq_sum (x : BirkhoffAlg hr c hc) :
    x = ∑ i, algebraMap R[X] (BirkhoffAlg hr c hc) (x.coord i) * birkhoffGen hr hc i :=
  BirkhoffAlg.ext fun l ↦ by
  rw [BirkhoffAlg.sum_coord]
  simp only [birkhoffPoly_mul_coord, birkhoffGen_coord]
  rw [Finset.sum_eq_single l]
  · simp only [↓reduceIte, mul_one]
  · intro i _ hil; simp only [Ne.symm hil, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ l) h

theorem birkhoffGen_mul (i j : Fin (khoslaDegree r s)) :
    birkhoffGen hr hc i * birkhoffGen hr hc j =
      ∑ l, algebraMap R[X] (BirkhoffAlg hr c hc) (c i j l) * birkhoffGen hr hc l :=
  BirkhoffAlg.ext fun n ↦ by
  rw [BirkhoffAlg.mul_coord, BirkhoffAlg.sum_coord]
  simp only [birkhoffPoly_mul_coord, birkhoffGen_coord]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single n]
      · simp only [↓reduceIte, one_mul, mul_one]
      · intro l _ hln; simp only [Ne.symm hln, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ n) h
    · intro j' _ hj'; simp only [hj', ↓reduceIte, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'; simp only [hi', ↓reduceIte, zero_mul, Finset.sum_const_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem aeval_birkhoffT (p : R[X]) :
    Polynomial.aeval (birkhoffT hr hc) p = algebraMap R[X] (BirkhoffAlg hr c hc) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rfl

end BirkhoffGenLemmas

/-- Functorial base-change homomorphism `BirkhoffAlg hr c hc →+* BirkhoffAlg hr (map φ c)`
along any ring homomorphism `φ : R →+* S`. -/
noncomputable def birkhoffAlgMap {S : Type*} [CommRing S] (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) (φ : R →+* S) :
    BirkhoffAlg hr c hc →+* BirkhoffAlg hr (birkhoffMapConst φ c) (hc.map φ) where
  toFun x := ⟨fun l ↦ (x.coord l).map φ⟩
  map_one' := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.one_coord]; split_ifs <;> simp
  map_mul' x y := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.mul_coord, birkhoffMapConst_apply, Polynomial.map_sum,
      Polynomial.map_mul]
  map_zero' := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.zero_coord, Polynomial.map_zero]
  map_add' x y := BirkhoffAlg.ext fun l ↦ by
    simp only [BirkhoffAlg.add_coord, Polynomial.map_add]

section BirkhoffMapLemmas

variable {hr : 2 ≤ r}
  {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
  {hc : IsBirkhoffConst r s c}

@[simp]
theorem birkhoffAlgMap_coord {S : Type*} [CommRing S] (φ : R →+* S)
    (x : BirkhoffAlg hr c hc) (l : Fin (khoslaDegree r s)) :
    (birkhoffAlgMap hr hc φ x).coord l = (x.coord l).map φ := rfl

theorem birkhoffAlgMap_birkhoffT {S : Type*} [CommRing S] (φ : R →+* S) :
    birkhoffAlgMap hr hc φ (birkhoffT hr hc) = birkhoffT hr (hc.map φ) :=
  BirkhoffAlg.ext fun l ↦ by
  simp only [birkhoffAlgMap_coord, birkhoffT, BirkhoffAlg.algebraMap_poly_coord]
  split_ifs <;> simp

theorem birkhoffAlgMap_birkhoffGen {S : Type*} [CommRing S] (φ : R →+* S)
    (i : Fin (khoslaDegree r s)) :
    birkhoffAlgMap hr hc φ (birkhoffGen hr hc i) = birkhoffGen hr (hc.map φ) i :=
  BirkhoffAlg.ext fun l ↦ by
  simp only [birkhoffAlgMap_coord, birkhoffGen_coord]
  split_ifs <;> simp

end BirkhoffMapLemmas

/-- Base-change `R`-algebra map `BirkhoffAlg hr c hc →ₐ[R] Localization.Away (birkhoffT hr hc.rev)`
sending `T ↦ T'⁻¹` and `b_i ↦ (T'⁻¹)^{w_i} b'_i`. -/
noncomputable def birkhoffToLocRev (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    BirkhoffAlg hr c hc →ₐ[R] Localization.Away (birkhoffT hr hc.rev) := by
  let A₁ := BirkhoffAlg hr (birkhoffRevConst c) hc.rev
  let L₁ := Localization.Away (birkhoffT hr hc.rev)
  let s₁ : L₁ := IsLocalization.Away.invSelf (birkhoffT hr hc.rev)
  let t₁ : L₁ := algebraMap A₁ L₁ (birkhoffT hr hc.rev)
  have hst : s₁ * t₁ = 1 := by
    rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (birkhoffT hr hc.rev)
  let b₁ : Fin (khoslaDegree r s) → L₁ := fun i ↦
    s₁ ^ (birkhoffWeight r s i) * algebraMap A₁ L₁ (birkhoffGen hr hc.rev i)
  have hb₁_mul : ∀ i j, b₁ i * b₁ j =
      ∑ l, Polynomial.aeval s₁ (c i j l) * b₁ l := fun i j ↦ by
    have hmul : algebraMap A₁ L₁ (birkhoffGen hr hc.rev i) *
        algebraMap A₁ L₁ (birkhoffGen hr hc.rev j) =
        ∑ l, Polynomial.aeval t₁ (birkhoffRevConst c i j l) *
          algebraMap A₁ L₁ (birkhoffGen hr hc.rev l) := by
      rw [← map_mul, birkhoffGen_mul, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, ← aeval_birkhoffT]
      congr 1
      exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom R A₁ L₁)
        (birkhoffT hr hc.rev) (birkhoffRevConst c i j l)).symm
    calc b₁ i * b₁ j
        = s₁ ^ (birkhoffWeight r s i + birkhoffWeight r s j) *
            (algebraMap A₁ L₁ (birkhoffGen hr hc.rev i) *
              algebraMap A₁ L₁ (birkhoffGen hr hc.rev j)) := by
          dsimp only [b₁]; rw [pow_add]; ring
      _ = ∑ l, s₁ ^ (birkhoffWeight r s i + birkhoffWeight r s j) *
            (Polynomial.aeval t₁ (birkhoffRevConst c i j l) *
              algebraMap A₁ L₁ (birkhoffGen hr hc.rev l)) := by
          rw [hmul, Finset.mul_sum]
      _ = ∑ l, Polynomial.aeval s₁ (c i j l) * b₁ l := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          by_cases hle : birkhoffWeight r s l ≤ birkhoffWeight r s i + birkhoffWeight r s j
          · have hrev : birkhoffRevConst c i j l =
                polyRev (birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l)
                  (c i j l) := birkhoffRevConst_of_le c hle
            have haev : Polynomial.aeval t₁ (birkhoffRevConst c i j l) =
                t₁ ^ (birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l) *
                  Polynomial.aeval s₁ (c i j l) := by
              rw [hrev]
              exact aeval_polyRev (by rw [mul_comm]; exact hst) ((hc.1 i j l).2 hle)
            rw [haev]
            have hpow : s₁ ^ (birkhoffWeight r s i + birkhoffWeight r s j) *
                t₁ ^ (birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l) =
                s₁ ^ (birkhoffWeight r s l) := by
              have hsplit : birkhoffWeight r s i + birkhoffWeight r s j =
                  birkhoffWeight r s l +
                    (birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l) := by
                omega
              calc s₁ ^ (birkhoffWeight r s i + birkhoffWeight r s j) *
                    t₁ ^ (birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l)
                  = s₁ ^ (birkhoffWeight r s l +
                      (birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l)) *
                    t₁ ^ (birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l) := by
                    rw [← hsplit]
                _ = s₁ ^ birkhoffWeight r s l *
                    (s₁ ^ (birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l) *
                      t₁ ^ (birkhoffWeight r s i + birkhoffWeight r s j -
                        birkhoffWeight r s l)) := by
                    rw [pow_add, mul_assoc]
                _ = s₁ ^ birkhoffWeight r s l := by rw [← mul_pow, hst, one_pow, mul_one]
            dsimp only [b₁]
            calc s₁ ^ (birkhoffWeight r s i + birkhoffWeight r s j) *
                  (t₁ ^ (birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l) *
                    Polynomial.aeval s₁ (c i j l) *
                    algebraMap A₁ L₁ (birkhoffGen hr hc.rev l))
                = Polynomial.aeval s₁ (c i j l) *
                    ((s₁ ^ (birkhoffWeight r s i + birkhoffWeight r s j) *
                      t₁ ^ (birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l)) *
                      algebraMap A₁ L₁ (birkhoffGen hr hc.rev l)) := by ring
              _ = Polynomial.aeval s₁ (c i j l) *
                    (s₁ ^ birkhoffWeight r s l * algebraMap A₁ L₁ (birkhoffGen hr hc.rev l)) := by
                  rw [hpow]
          · have h0 : c i j l = 0 := (hc.1 i j l).1 (by omega)
            have h0' : birkhoffRevConst c i j l = 0 := birkhoffRevConst_of_gt c (by omega)
            simp only [h0, h0', map_zero, zero_mul, mul_zero]
  refine
    { toFun := fun x ↦ ∑ i, Polynomial.aeval s₁ (x.coord i) * b₁ i
      map_one' := ?_
      map_mul' := ?_
      map_zero' := by
        simp only [BirkhoffAlg.zero_coord, map_zero, zero_mul, Finset.sum_const_zero]
      map_add' := fun x y ↦ by
        simp only [BirkhoffAlg.add_coord, map_add, add_mul, Finset.sum_add_distrib]
      commutes' := ?_ }
  · let i0 : Fin (khoslaDegree r s) := ⟨0, khoslaDegree_pos hr⟩
    rw [Finset.sum_eq_single i0]
    · simp only [BirkhoffAlg.one_coord, i0, ↓reduceIte, map_one, one_mul, b₁, birkhoffWeight_zero,
        pow_zero, birkhoffGen_zero]
    · intro i _ hi
      have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp only [BirkhoffAlg.one_coord, hi0, ↓reduceIte, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i0) h
  · intro x y
    calc ∑ l, Polynomial.aeval s₁ (∑ i, ∑ j, x.coord i * y.coord j * c i j l) * b₁ l
        = ∑ l, ∑ i, ∑ j, Polynomial.aeval s₁ (x.coord i) * Polynomial.aeval s₁ (y.coord j) *
            (Polynomial.aeval s₁ (c i j l) * b₁ l) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]
      _ = ∑ i, ∑ j, Polynomial.aeval s₁ (x.coord i) * Polynomial.aeval s₁ (y.coord j) *
            (∑ l, Polynomial.aeval s₁ (c i j l) * b₁ l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
      _ = (∑ i, Polynomial.aeval s₁ (x.coord i) * b₁ i) *
            (∑ j, Polynomial.aeval s₁ (y.coord j) * b₁ j) := by
          simp_rw [← hb₁_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · intro a
    let i0 : Fin (khoslaDegree r s) := ⟨0, khoslaDegree_pos hr⟩
    rw [Finset.sum_eq_single i0]
    · simp only [BirkhoffAlg.algebraMap_base_coord, i0, ↓reduceIte, Polynomial.aeval_C, b₁,
        birkhoffWeight_zero, pow_zero, birkhoffGen_zero, map_one, mul_one]
      rfl
    · intro i _ hi
      have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp only [BirkhoffAlg.algebraMap_base_coord, hi0, ↓reduceIte, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i0) h

theorem birkhoffToLocRev_apply (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) (x : BirkhoffAlg hr c hc) :
    birkhoffToLocRev hr hc x =
      ∑ i, Polynomial.aeval (IsLocalization.Away.invSelf (birkhoffT hr hc.rev)) (x.coord i) *
        (IsLocalization.Away.invSelf (birkhoffT hr hc.rev) ^ birkhoffWeight r s i *
          algebraMap _ _ (birkhoffGen hr hc.rev i)) := rfl

theorem birkhoffToLocRev_birkhoffT (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    birkhoffToLocRev hr hc (birkhoffT hr hc) =
      IsLocalization.Away.invSelf (birkhoffT hr hc.rev) := by
  rw [birkhoffToLocRev_apply]
  have hcoord : ∀ l, (birkhoffT hr hc).coord l = if l.val = 0 then Polynomial.X else 0 :=
    fun l ↦ BirkhoffAlg.algebraMap_poly_coord Polynomial.X l
  let i0 : Fin (khoslaDegree r s) := ⟨0, khoslaDegree_pos hr⟩
  rw [Finset.sum_eq_single i0]
  · simp only [hcoord, i0, ↓reduceIte, Polynomial.aeval_X, birkhoffWeight_zero, pow_zero,
      birkhoffGen_zero, map_one, mul_one]
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp only [hcoord, hi0, ↓reduceIte, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i0) h

theorem birkhoffToLocRev_birkhoffGen (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) (i : Fin (khoslaDegree r s)) :
    birkhoffToLocRev hr hc (birkhoffGen hr hc i) =
      IsLocalization.Away.invSelf (birkhoffT hr hc.rev) ^ birkhoffWeight r s i *
        algebraMap _ _ (birkhoffGen hr hc.rev i) := by
  rw [birkhoffToLocRev_apply]
  rw [Finset.sum_eq_single i]
  · simp only [birkhoffGen_coord, ↓reduceIte, map_one, one_mul]
  · intro j _ hji
    simp only [birkhoffGen_coord, hji, ↓reduceIte, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Gluing `R`-algebra isomorphism between `BirkhoffAlg hr c hc` localized at `T` and its
reversed partner `BirkhoffAlg hr (birkhoffRevConst c) hc.rev` localized at `T'`. -/
noncomputable def birkhoffGlueEquiv (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    Localization.Away (birkhoffT hr hc) ≃ₐ[R] Localization.Away (birkhoffT hr hc.rev) := by
  let A₀ := BirkhoffAlg hr c hc
  let A₁ := BirkhoffAlg hr (birkhoffRevConst c) hc.rev
  let L₀ := Localization.Away (birkhoffT hr hc)
  let L₁ := Localization.Away (birkhoffT hr hc.rev)
  have hu0 : IsUnit (birkhoffToLocRev hr hc (birkhoffT hr hc)) := by
    rw [birkhoffToLocRev_birkhoffT]
    exact IsUnit.of_mul_eq_one (algebraMap A₁ L₁ (birkhoffT hr hc.rev))
      (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _)
  let fwd : L₀ →ₐ[R] L₁ :=
    IsLocalization.Away.liftAlgHom (f := birkhoffToLocRev hr hc) (birkhoffT hr hc) hu0
  let eRev : BirkhoffAlg hr (birkhoffRevConst (birkhoffRevConst c)) hc.rev.rev ≃ₐ[R] A₀ :=
    { toFun := fun x ↦ ⟨x.coord⟩
      invFun := fun x ↦ ⟨x.coord⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun x y ↦ BirkhoffAlg.ext fun l ↦ by
        change (x * y).coord l =
          (({ coord := x.coord } : BirkhoffAlg hr c hc) * ⟨y.coord⟩).coord l
        simp only [BirkhoffAlg.mul_coord, hc.rev_rev]
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ BirkhoffAlg.ext fun _ ↦ rfl }
  let eLoc : Localization.Away (birkhoffT hr hc.rev.rev) →ₐ[R] L₀ :=
    IsLocalization.Away.liftAlgHom
      (f := (IsScalarTower.toAlgHom R A₀ L₀).comp eRev.toAlgHom) (birkhoffT hr hc.rev.rev)
      (by
        have hT : eRev (birkhoffT hr hc.rev.rev) = birkhoffT hr hc := BirkhoffAlg.ext fun _ ↦ rfl
        simpa [hT] using IsLocalization.Away.algebraMap_isUnit (birkhoffT hr hc))
  let bwdBase : A₁ →ₐ[R] L₀ := eLoc.comp (birkhoffToLocRev hr hc.rev)
  have hbwdBase_T : bwdBase (birkhoffT hr hc.rev) =
      IsLocalization.Away.invSelf (birkhoffT hr hc) := by
    dsimp only [bwdBase]
    rw [AlgHom.comp_apply, birkhoffToLocRev_birkhoffT]
    apply (IsLocalization.Away.algebraMap_isUnit (birkhoffT hr hc)).mul_left_cancel
    rw [IsLocalization.Away.mul_invSelf]
    have hT : algebraMap A₀ L₀ (birkhoffT hr hc) =
        eLoc (algebraMap _ _ (birkhoffT hr hc.rev.rev)) := by
      dsimp only [eLoc]
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      exact congrArg (algebraMap A₀ L₀) (BirkhoffAlg.ext fun _ ↦ rfl)
    rw [hT, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hbwdBase_gen : ∀ i, bwdBase (birkhoffGen hr hc.rev i) =
      IsLocalization.Away.invSelf (birkhoffT hr hc) ^ birkhoffWeight r s i *
        algebraMap A₀ L₀ (birkhoffGen hr hc i) := fun i ↦ by
    dsimp only [bwdBase]
    rw [AlgHom.comp_apply, birkhoffToLocRev_birkhoffGen, map_mul, map_pow]
    congr 1
    · congr 1
      apply (IsLocalization.Away.algebraMap_isUnit (birkhoffT hr hc)).mul_left_cancel
      rw [IsLocalization.Away.mul_invSelf]
      have hT : algebraMap A₀ L₀ (birkhoffT hr hc) =
          eLoc (algebraMap _ _ (birkhoffT hr hc.rev.rev)) := by
        dsimp only [eLoc]
        rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        exact congrArg (algebraMap A₀ L₀) (BirkhoffAlg.ext fun _ ↦ rfl)
      rw [hT, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    · dsimp only [eLoc]
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
      exact congrArg (algebraMap A₀ L₀) (BirkhoffAlg.ext fun _ ↦ rfl)
  have hu1 : IsUnit (bwdBase (birkhoffT hr hc.rev)) := by
    rw [hbwdBase_T]
    exact IsUnit.of_mul_eq_one (algebraMap A₀ L₀ (birkhoffT hr hc))
      (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf _)
  let bwd : L₁ →ₐ[R] L₀ :=
    IsLocalization.Away.liftAlgHom (f := bwdBase) (birkhoffT hr hc.rev) hu1
  have hbwd_eq : ∀ y : A₁, bwd (algebraMap A₁ L₁ y) = bwdBase y := fun y ↦ by
    dsimp only [bwd]
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  have hfwd_eq : ∀ x : A₀, fwd (algebraMap A₀ L₀ x) = birkhoffToLocRev hr hc x := fun x ↦ by
    dsimp only [fwd]
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    rfl
  have hcomp_left : bwd.comp fwd = AlgHom.id R L₀ := by
    apply IsLocalization.algHom_ext (Submonoid.powers (birkhoffT hr hc))
    ext x
    change bwd (fwd (algebraMap A₀ L₀ x)) = algebraMap A₀ L₀ x
    rw [hfwd_eq]
    have hinv : bwd (IsLocalization.Away.invSelf (birkhoffT hr hc.rev)) =
        algebraMap A₀ L₀ (birkhoffT hr hc) := by
      have hu1' : IsUnit (bwd (algebraMap A₁ L₁ (birkhoffT hr hc.rev))) := by
        rw [hbwd_eq]; exact hu1
      apply hu1'.mul_left_cancel
      rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one, hbwd_eq, hbwdBase_T,
        mul_comm, IsLocalization.Away.mul_invSelf]
    have hpoly : ∀ p : R[X],
        bwd (Polynomial.aeval (IsLocalization.Away.invSelf (birkhoffT hr hc.rev)) p) =
          algebraMap A₀ L₀ (algebraMap R[X] A₀ p) := fun p ↦ by
      rw [← Polynomial.aeval_algHom_apply, hinv, ← aeval_birkhoffT]
      exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom R A₀ L₀)
        (birkhoffT hr hc) p
    conv_rhs => rw [birkhoffAlg_eq_sum x]
    rw [map_sum, birkhoffToLocRev_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul, map_pow, hpoly, hinv, hbwd_eq, hbwdBase_gen, map_mul]
    have hcancel : algebraMap A₀ L₀ (birkhoffT hr hc) ^ birkhoffWeight r s i *
        IsLocalization.Away.invSelf (birkhoffT hr hc) ^ birkhoffWeight r s i = 1 := by
      rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
    calc algebraMap A₀ L₀ (algebraMap R[X] A₀ (x.coord i)) *
          (algebraMap A₀ L₀ (birkhoffT hr hc) ^ birkhoffWeight r s i *
            (IsLocalization.Away.invSelf (birkhoffT hr hc) ^ birkhoffWeight r s i *
              algebraMap A₀ L₀ (birkhoffGen hr hc i)))
        = algebraMap A₀ L₀ (algebraMap R[X] A₀ (x.coord i)) *
            ((algebraMap A₀ L₀ (birkhoffT hr hc) ^ birkhoffWeight r s i *
              IsLocalization.Away.invSelf (birkhoffT hr hc) ^ birkhoffWeight r s i) *
              algebraMap A₀ L₀ (birkhoffGen hr hc i)) := by ring
      _ = algebraMap A₀ L₀ (algebraMap R[X] A₀ (x.coord i)) *
            algebraMap A₀ L₀ (birkhoffGen hr hc i) := by rw [hcancel, one_mul]
  have hcomp_right : fwd.comp bwd = AlgHom.id R L₁ := by
    apply IsLocalization.algHom_ext (Submonoid.powers (birkhoffT hr hc.rev))
    ext y
    change fwd (bwd (algebraMap A₁ L₁ y)) = algebraMap A₁ L₁ y
    rw [hbwd_eq]
    have hinv : fwd (IsLocalization.Away.invSelf (birkhoffT hr hc)) =
        algebraMap A₁ L₁ (birkhoffT hr hc.rev) := by
      have hu0' : IsUnit (fwd (algebraMap A₀ L₀ (birkhoffT hr hc))) := by
        rw [hfwd_eq]; exact hu0
      apply hu0'.mul_left_cancel
      rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one, hfwd_eq, birkhoffToLocRev_birkhoffT,
        mul_comm, IsLocalization.Away.mul_invSelf]
    have hpoly : ∀ p : R[X],
        fwd (Polynomial.aeval (IsLocalization.Away.invSelf (birkhoffT hr hc)) p) =
          algebraMap A₁ L₁ (algebraMap R[X] A₁ p) := fun p ↦ by
      rw [← Polynomial.aeval_algHom_apply, hinv, ← aeval_birkhoffT]
      exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom R A₁ L₁)
        (birkhoffT hr hc.rev) p
    conv_rhs => rw [birkhoffAlg_eq_sum y]
    rw [map_sum]
    conv_lhs => rw [birkhoffAlg_eq_sum y]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbwd_poly : bwdBase (algebraMap R[X] A₁ (y.coord i)) =
        Polynomial.aeval (IsLocalization.Away.invSelf (birkhoffT hr hc)) (y.coord i) := by
      rw [← aeval_birkhoffT, ← Polynomial.aeval_algHom_apply, hbwdBase_T]
    rw [map_mul, map_mul, map_mul, hbwd_poly, hpoly, hbwdBase_gen, map_mul, map_pow, hinv,
      hfwd_eq, birkhoffToLocRev_birkhoffGen]
    have hcancel : algebraMap A₁ L₁ (birkhoffT hr hc.rev) ^ birkhoffWeight r s i *
        IsLocalization.Away.invSelf (birkhoffT hr hc.rev) ^ birkhoffWeight r s i = 1 := by
      rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
    calc algebraMap A₁ L₁ (algebraMap R[X] A₁ (y.coord i)) *
          (algebraMap A₁ L₁ (birkhoffT hr hc.rev) ^ birkhoffWeight r s i *
            (IsLocalization.Away.invSelf (birkhoffT hr hc.rev) ^ birkhoffWeight r s i *
              algebraMap A₁ L₁ (birkhoffGen hr hc.rev i)))
        = algebraMap A₁ L₁ (algebraMap R[X] A₁ (y.coord i)) *
            ((algebraMap A₁ L₁ (birkhoffT hr hc.rev) ^ birkhoffWeight r s i *
              IsLocalization.Away.invSelf (birkhoffT hr hc.rev) ^ birkhoffWeight r s i) *
              algebraMap A₁ L₁ (birkhoffGen hr hc.rev i)) := by ring
      _ = algebraMap A₁ L₁ (algebraMap R[X] A₁ (y.coord i)) *
            algebraMap A₁ L₁ (birkhoffGen hr hc.rev i) := by rw [hcancel, one_mul]
  exact AlgEquiv.ofAlgHom fwd bwd hcomp_right hcomp_left

theorem birkhoffGlueEquiv_algebraMap (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) (x : BirkhoffAlg hr c hc) :
    birkhoffGlueEquiv hr hc (algebraMap _ _ x) = birkhoffToLocRev hr hc x := by
  dsimp only [birkhoffGlueEquiv]
  rw [AlgEquiv.ofAlgHom_apply, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

end BirkhoffAlgebraDef

end AlgebraicGeometry
