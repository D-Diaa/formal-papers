module

public import PaperLib.Analysis.OrthogonalPolynomials.FormalFavard

/-!
# Numerator Polynomials and the Canonical Geronimus Transformation

This module develops numerator (associated) polynomials of the first kind and the canonical
Geronimus transformation of a moment functional at a point `a` with mass parameter `M`, proving
quasi-definiteness, monic orthogonality, squared-norm formulas, and the exact three-term recurrence
coefficients of the transformed monic orthogonal polynomial family.

## Main declarations

* `Polynomial.unnormNumeratorPoly`, `Polynomial.unnormNumeratorPoly_def`,
  `Polynomial.unnormNumeratorPoly_coeff`, `Polynomial.eval_unnormNumeratorPoly`,
  `Polynomial.numeratorPoly`, `Polynomial.numeratorPoly_def`,
  `Polynomial.eval_numeratorPoly`, `Polynomial.numeratorPoly_zero`,
  `Polynomial.numeratorPoly_one`, `Polynomial.numeratorPoly_monic_succ`,
  `Polynomial.natDegree_numeratorPoly_succ`, `Polynomial.numeratorPoly_three_term`:
  unnormalized and normalized numerator (associated) polynomials of the first kind.
* `Polynomial.geronimusFunctional`, `Polynomial.geronimusFunctional_def`,
  `Polynomial.geronimusFunctional_apply`, `Polynomial.geronimusFunctional_one`,
  `Polynomial.geronimusFunctional_X_sub_C_mul`: the canonical Geronimus linear functional
  `p ↦ L (p /ₘ (X - C a)) + M * p.eval a`.
* `Polynomial.geronimusChi`, `Polynomial.geronimusChi_def`, `Polynomial.geronimusChi_zero`,
  `Polynomial.geronimusChi_succ`, `Polynomial.geronimusChi_eq_numeratorPoly`,
  `Polynomial.geronimusPoly`, `Polynomial.geronimusPoly_def`, `Polynomial.geronimusPoly_zero`,
  `Polynomial.geronimusPoly_succ`, `Polynomial.geronimusPoly_monic`,
  `Polynomial.natDegree_geronimusPoly`: Geronimus shift ratios and monic Geronimus polynomials.
* `Polynomial.geronimusChi_ne_zero`, `Polynomial.geronimusFunctional_geronimusPoly_eq_zero`,
  `Polynomial.geronimusFunctional_geronimusPoly_sq`,
  `Polynomial.geronimusFunctional_geronimusPoly_mul`,
  `Polynomial.isOrthogonalFamily_geronimusPoly`,
  `Polynomial.isQuasiDefinite_geronimusFunctional`,
  `Polynomial.not_isQuasiDefinite_geronimusFunctional_of_apply_eq_zero`,
  `Polynomial.isQuasiDefinite_geronimusFunctional_iff`,
  `Polynomial.isQuasiDefinite_geronimusFunctional_iff_numeratorPoly`: formal orthogonality and
  quasi-definiteness of the canonical Geronimus transformation.
* `Polynomial.geronimusRecDiag`, `Polynomial.geronimusRecDiag_def`,
  `Polynomial.geronimusRecSub`, `Polynomial.geronimusRecSub_def`,
  `Polynomial.geronimusRecSub_zero`, `Polynomial.geronimusRecSub_one`,
  `Polynomial.geronimusRecSub_add_two`, `Polynomial.monicRecDiag_geronimusFunctional_eq`,
  `Polynomial.monicRecSub_geronimusFunctional_eq`, `Polynomial.geronimusPoly_three_term`:
  exact three-term recurrence coefficients and three-term relation for Geronimus polynomials.
* `Polynomial.geronimusFunctional_formalFavardFunctional_const_one_apply`,
  `Polynomial.isOrthogonalFamily_geronimusPoly_formalFavardFunctional_const_one`,
  `Polynomial.isQuasiDefinite_geronimusFunctional_formalFavardFunctional_const_one`,
  `Polynomial.not_isQuasiDefinite_geronimusFunctional_zero`,
  `Polynomial.not_isQuasiDefinite_geronimusFunctional_formalFavardFunctional_const_one_zero`,
  `Polynomial.not_isQuasiDefinite_geronimusFunctional_formalFavardFunctional_const_one_one`:
  positive and negative non-vacuity witnesses over `ℚ` and arbitrary fields.
-/

@[expose] public section

open PaperLib.Polynomial

noncomputable section

namespace Polynomial

/-! ### 1. Numerator (Associated) Polynomials of the First Kind -/

section CommRingNumerator

variable {R : Type*} [CommRing R]

/-- The unnormalized numerator polynomial attached to `L : R[X] →ₗ[R] R` and `p : R[X]`, whose
evaluation at `a` equals `L (p /ₘ (X - C a))`. -/
def unnormNumeratorPoly (L : R[X] →ₗ[R] R) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range p.natDegree,
    ∑ i ∈ Finset.Icc (k + 1) p.natDegree, C (p.coeff i * L (X ^ k)) * X ^ (i - (k + 1))

/-- Definitional expansion of `unnormNumeratorPoly`. -/
theorem unnormNumeratorPoly_def (L : R[X] →ₗ[R] R) (p : R[X]) :
    unnormNumeratorPoly L p =
      ∑ k ∈ Finset.range p.natDegree,
        ∑ i ∈ Finset.Icc (k + 1) p.natDegree, C (p.coeff i * L (X ^ k)) * X ^ (i - (k + 1)) :=
  rfl

/-- Evaluation identity `(unnormNumeratorPoly L p).eval a = L (p /ₘ (X - C a))`. -/
@[simp, grind =]
theorem eval_unnormNumeratorPoly (L : R[X] →ₗ[R] R) (p : R[X]) (a : R) :
    (unnormNumeratorPoly L p).eval a = L (p /ₘ (X - C a)) := by
  have hsub : (p /ₘ (X - C a)).support ⊆ Finset.range p.natDegree := by
    intro k hk
    rw [mem_support_iff, coeff_divByMonic_X_sub_C] at hk
    by_contra hk_ge
    rw [Finset.mem_range, not_lt] at hk_ge
    have hempty : Finset.Icc (k + 1) p.natDegree = ∅ :=
      Finset.Icc_eq_empty (by omega)
    simp [hempty] at hk
  rw [apply_eq_momentFunctional, momentFunctional_apply]
  have hL :
      ∑ k ∈ (p /ₘ (X - C a)).support, (p /ₘ (X - C a)).coeff k * L (X ^ k) =
        ∑ k ∈ Finset.range p.natDegree, (p /ₘ (X - C a)).coeff k * L (X ^ k) := by
    refine Finset.sum_subset hsub fun k _ hkn ↦ ?_
    rw [notMem_support_iff.mp hkn, zero_mul]
  rw [hL, unnormNumeratorPoly_def, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_divByMonic_X_sub_C, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  ring

private theorem unnormNumeratorPoly_coeff_of_le (L : R[X] →ₗ[R] R) (p : R[X]) (d : ℕ)
    {N : ℕ} (hN : p.natDegree ≤ N) :
    (unnormNumeratorPoly L p).coeff d =
      ∑ k ∈ Finset.range N, p.coeff (k + d + 1) * L (X ^ k) := by
  rw [unnormNumeratorPoly_def, ← lcoeff_apply, map_sum]
  simp only [map_sum, lcoeff_apply, coeff_C_mul, coeff_X_pow]
  have hinner :
      ∀ k ∈ Finset.range p.natDegree,
        (∑ i ∈ Finset.Icc (k + 1) p.natDegree,
          p.coeff i * L (X ^ k) * (if d = i - (k + 1) then 1 else 0)) =
          p.coeff (k + d + 1) * L (X ^ k) := by
    intro k hk
    have hk_lt : k < p.natDegree := Finset.mem_range.mp hk
    by_cases hle : k + d + 1 ≤ p.natDegree
    · rw [Finset.sum_eq_single (k + d + 1)]
      · simp [show k + d + 1 - (k + 1) = d by omega]
      · intro i hi hne
        have hi_mem := Finset.mem_Icc.mp hi
        rw [ite_eq_right (by omega), mul_zero]
      · intro hmem
        exact absurd (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hmem
    · have hzero : p.coeff (k + d + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero, zero_mul]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_mem := Finset.mem_Icc.mp hi
      rw [ite_eq_right (by omega), mul_zero]
  rw [Finset.sum_congr rfl hinner]
  refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk_not ↦ ?_
  rw [Finset.mem_range, not_lt] at hk_not
  rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- Explicit coefficient formula for `unnormNumeratorPoly L p`. -/
theorem unnormNumeratorPoly_coeff (L : R[X] →ₗ[R] R) (p : R[X]) (d : ℕ) :
    (unnormNumeratorPoly L p).coeff d =
      ∑ k ∈ Finset.range (p.natDegree - d), p.coeff (k + d + 1) * L (X ^ k) := by
  rw [unnormNumeratorPoly_coeff_of_le L p d le_rfl]
  refine (Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) fun k _ hk_not ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hk_not
  rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

private theorem unnormNumeratorPoly_add (L : R[X] →ₗ[R] R) (p q : R[X]) :
    unnormNumeratorPoly L (p + q) = unnormNumeratorPoly L p + unnormNumeratorPoly L q := by
  ext d
  let N := max p.natDegree q.natDegree
  rw [coeff_add,
    unnormNumeratorPoly_coeff_of_le L (p + q) d (natDegree_add_le p q),
    unnormNumeratorPoly_coeff_of_le L p d (le_max_left _ _),
    unnormNumeratorPoly_coeff_of_le L q d (le_max_right _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_add, add_mul]

private theorem unnormNumeratorPoly_C_mul (L : R[X] →ₗ[R] R) (c : R) (p : R[X]) :
    unnormNumeratorPoly L (C c * p) = C c * unnormNumeratorPoly L p := by
  ext d
  rw [coeff_C_mul,
    unnormNumeratorPoly_coeff_of_le L (C c * p) d (natDegree_C_mul_le c p),
    unnormNumeratorPoly_coeff_of_le L p d le_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_C_mul]; ring

private theorem unnormNumeratorPoly_sub (L : R[X] →ₗ[R] R) (p q : R[X]) :
    unnormNumeratorPoly L (p - q) = unnormNumeratorPoly L p - unnormNumeratorPoly L q := by
  rw [sub_eq_add_neg, unnormNumeratorPoly_add, show -q = C (-1 : R) * q by simp,
    unnormNumeratorPoly_C_mul, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]

private theorem unnormNumeratorPoly_X_mul (L : R[X] →ₗ[R] R) (q : R[X]) :
    unnormNumeratorPoly L (X * q) = X * unnormNumeratorPoly L q + C (L q) := by
  nontriviality R
  ext d
  have hdeg : (X * q).natDegree ≤ q.natDegree + 1 :=
    (natDegree_mul_le).trans (by rw [natDegree_X]; omega)
  rw [unnormNumeratorPoly_coeff_of_le L (X * q) d hdeg]
  rcases d with _ | m
  · simp only [add_zero, coeff_X_mul_zero, coeff_add, coeff_C_zero, zero_add]
    simp_rw [coeff_X_mul]
    rw [apply_eq_momentFunctional, momentFunctional_apply]
    have hsub : q.support ⊆ Finset.range (q.natDegree + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp _ hk))
    refine (Finset.sum_subset hsub fun k _ hkn ↦ ?_).symm
    rw [notMem_support_iff.mp hkn, zero_mul]
  · rw [coeff_add, coeff_X_mul, coeff_C_succ, add_zero,
      unnormNumeratorPoly_coeff_of_le L q m le_rfl]
    simp_rw [show ∀ k : ℕ, k + (m + 1) + 1 = (k + m + 1) + 1 from fun _ ↦ by omega, coeff_X_mul]
    have hsub : Finset.range q.natDegree ⊆ Finset.range (q.natDegree + 1) :=
      Finset.range_mono (Nat.le_succ _)
    refine (Finset.sum_subset hsub fun k _ hkn ↦ ?_).symm
    rw [Finset.mem_range, not_lt] at hkn
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

private theorem coeff_eq_one_of_monic_of_natDegree {p : R[X]} {n : ℕ}
    (hmon : p.Monic) (hdeg : p.natDegree = n) : p.coeff n = 1 := by
  rw [← hdeg, coeff_natDegree, hmon.leadingCoeff]

private theorem degree_sum_lt_of_forall {ι : Type*} (s : Finset ι) (f : ι → R[X])
    {d : ℕ} (hf : ∀ x ∈ s, (f x).degree < (d : WithBot ℕ)) :
    (∑ x ∈ s, f x).degree < (d : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (degree_add_le _ _).trans_lt
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))

private theorem unnormNumeratorPoly_eq_C_mul_X_pow_add (L : R[X] →ₗ[R] R) {p : R[X]} {n : ℕ}
    (hp_mon : p.Monic) (hp_deg : p.natDegree = n + 1) :
    ∃ r : R[X], r.degree < (n : WithBot ℕ) ∧ unnormNumeratorPoly L p = C (L 1) * X ^ n + r := by
  let term (k i : ℕ) : R[X] := C (p.coeff i * L (X ^ k)) * X ^ (i - (k + 1))
  let r1 : R[X] := ∑ k ∈ Finset.range n, ∑ i ∈ Finset.Icc (k + 2) (n + 1), term (k + 1) i
  let r2 : R[X] := ∑ i ∈ Finset.Icc 1 n, term 0 i
  have hterm_deg : ∀ k i : ℕ, i - (k + 1) < n → (term k i).degree < (n : WithBot ℕ) := by
    intro k i hlt
    refine (degree_mul_le _ _).trans_lt ?_
    calc
      (C (p.coeff i * L (X ^ k))).degree + (X ^ (i - (k + 1))).degree
          ≤ 0 + ((i - (k + 1) : ℕ) : WithBot ℕ) :=
        add_le_add degree_C_le (degree_X_pow_le _)
      _ = ((i - (k + 1) : ℕ) : WithBot ℕ) := zero_add _
      _ < (n : WithBot ℕ) := Nat.cast_lt.mpr hlt
  have hr1 : r1.degree < (n : WithBot ℕ) := by
    refine degree_sum_lt_of_forall _ _ fun k _ ↦ degree_sum_lt_of_forall _ _ fun i hi ↦ ?_
    have hi_mem := Finset.mem_Icc.mp hi
    exact hterm_deg (k + 1) i (by omega)
  have hr2 : r2.degree < (n : WithBot ℕ) := by
    refine degree_sum_lt_of_forall _ _ fun i hi ↦ ?_
    have hi_mem := Finset.mem_Icc.mp hi
    exact hterm_deg 0 i (by omega)
  refine ⟨r1 + r2, (degree_add_le _ _).trans_lt (max_lt hr1 hr2), ?_⟩
  rw [unnormNumeratorPoly_def, hp_deg, Finset.sum_range_succ']
  change (∑ k ∈ Finset.range n, ∑ i ∈ Finset.Icc (k + 1 + 1) (n + 1), term (k + 1) i) +
      ∑ i ∈ Finset.Icc 1 (n + 1), term 0 i =
    C (L 1) * X ^ n + (r1 + r2)
  rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
  have htop : term 0 (n + 1) = C (L 1) * X ^ n := by
    have hcoeff : p.coeff (n + 1) = 1 := coeff_eq_one_of_monic_of_natDegree hp_mon hp_deg
    simp [term, hcoeff]
  rw [htop]
  change r1 + (r2 + C (L 1) * X ^ n) = C (L 1) * X ^ n + (r1 + r2)
  ring

end CommRingNumerator

section FieldNumerator

variable {K : Type*} [Field K]

/-- Normalized numerator (associated) polynomial of the first kind:
`numeratorPoly L P n = C (L 1)⁻¹ * unnormNumeratorPoly L (P n)` (corresponding to `Q_{n-1}` in the
standard indexing where `numeratorPoly L P 0 = 0` and `numeratorPoly L P 1 = 1`). -/
def numeratorPoly (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) : K[X] :=
  C (L 1)⁻¹ * unnormNumeratorPoly L (P n)

/-- Definitional expansion of `numeratorPoly`. -/
theorem numeratorPoly_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) :
    numeratorPoly L P n = C (L 1)⁻¹ * unnormNumeratorPoly L (P n) :=
  rfl

/-- Evaluation formula for `numeratorPoly` when `L 1 ≠ 0`:
`L 1 * (numeratorPoly L P n).eval a = L (P n /ₘ (X - C a))`. -/
theorem eval_numeratorPoly {L : K[X] →ₗ[K] K} (hL1 : L 1 ≠ 0) (P : ℕ → K[X]) (n : ℕ) (a : K) :
    L 1 * (numeratorPoly L P n).eval a = L (P n /ₘ (X - C a)) := by
  rw [numeratorPoly_def, eval_mul, eval_C, eval_unnormNumeratorPoly, ← mul_assoc,
    mul_inv_cancel₀ hL1, one_mul]

/-- The degree-zero numerator polynomial vanishes whenever `(P 0).natDegree = 0`. -/
theorem numeratorPoly_zero (L : K[X] →ₗ[K] K) {P : ℕ → K[X]} (h0 : (P 0).natDegree = 0) :
    numeratorPoly L P 0 = 0 := by
  simp [numeratorPoly_def, unnormNumeratorPoly_def, h0]

/-- Orthogonal-family specialization of `numeratorPoly_zero`. -/
theorem IsOrthogonalFamily.numeratorPoly_zero {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) : numeratorPoly L P 0 = 0 :=
  Polynomial.numeratorPoly_zero L (hO.natDegree_eq 0)

/-- When `L 1 ≠ 0`, `P 1` is monic of `natDegree = 1`, `numeratorPoly L P 1 = 1`. -/
theorem numeratorPoly_one {L : K[X] →ₗ[K] K} {P : ℕ → K[X]} (hL1 : L 1 ≠ 0)
    (h1_mon : (P 1).Monic) (h1_deg : (P 1).natDegree = 1) :
    numeratorPoly L P 1 = 1 := by
  obtain ⟨r, hr_deg, hr_eq⟩ := unnormNumeratorPoly_eq_C_mul_X_pow_add L h1_mon h1_deg
  have hr0 : r = 0 := by
    rw [Nat.cast_zero, Nat.WithBot.lt_zero_iff, degree_eq_bot] at hr_deg
    exact hr_deg
  rw [numeratorPoly_def, hr_eq, hr0, pow_zero, mul_one, add_zero, ← C_mul,
    inv_mul_cancel₀ hL1, C_1]

/-- Orthogonal-family specialization of `numeratorPoly_one`. -/
theorem IsOrthogonalFamily.numeratorPoly_one {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) :
    numeratorPoly L P 1 = 1 :=
  Polynomial.numeratorPoly_one hO.apply_one_ne_zero (hmon 1) (hO.natDegree_eq 1)

private theorem numeratorPoly_succ_eq_X_pow_add {L : K[X] →ₗ[K] K} {P : ℕ → K[X]} {n : ℕ}
    (hL1 : L 1 ≠ 0) (hmon : (P (n + 1)).Monic) (hdeg : (P (n + 1)).natDegree = n + 1) :
    ∃ r : K[X], r.degree < (n : WithBot ℕ) ∧ numeratorPoly L P (n + 1) = X ^ n + r := by
  obtain ⟨r, hr_deg, hr_eq⟩ := unnormNumeratorPoly_eq_C_mul_X_pow_add L hmon hdeg
  refine ⟨C (L 1)⁻¹ * r, (degree_mul_le _ _).trans_lt ?_, ?_⟩
  · calc
      (C (L 1)⁻¹).degree + r.degree ≤ 0 + r.degree := add_le_add degree_C_le le_rfl
      _ = r.degree := zero_add _
      _ < (n : WithBot ℕ) := hr_deg
  rw [numeratorPoly_def, hr_eq, mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hL1, C_1, one_mul]

/-- When `L 1 ≠ 0` and `P (n + 1)` is monic of `natDegree = n + 1`, `numeratorPoly L P (n + 1)` is
monic. -/
theorem numeratorPoly_monic_succ {L : K[X] →ₗ[K] K} {P : ℕ → K[X]} {n : ℕ}
    (hL1 : L 1 ≠ 0) (hmon : (P (n + 1)).Monic) (hdeg : (P (n + 1)).natDegree = n + 1) :
    (numeratorPoly L P (n + 1)).Monic := by
  obtain ⟨r, hr_deg, hr_eq⟩ := numeratorPoly_succ_eq_X_pow_add hL1 hmon hdeg
  rw [hr_eq]
  exact (monic_X_pow n).add_of_left (by simpa [degree_X_pow] using hr_deg)

/-- When `L 1 ≠ 0` and `P (n + 1)` is monic of `natDegree = n + 1`,
`(numeratorPoly L P (n + 1)).natDegree = n`. -/
theorem natDegree_numeratorPoly_succ {L : K[X] →ₗ[K] K} {P : ℕ → K[X]} {n : ℕ}
    (hL1 : L 1 ≠ 0) (hmon : (P (n + 1)).Monic) (hdeg : (P (n + 1)).natDegree = n + 1) :
    (numeratorPoly L P (n + 1)).natDegree = n := by
  obtain ⟨r, hr_deg, hr_eq⟩ := numeratorPoly_succ_eq_X_pow_add hL1 hmon hdeg
  rw [hr_eq, natDegree_add_eq_left_of_degree_lt (by simpa [degree_X_pow] using hr_deg),
    natDegree_X_pow]

/-- Three-term recurrence satisfied by the numerator polynomials `numeratorPoly L P` attached to a
monic formal orthogonal polynomial family `P` for `L`. -/
theorem numeratorPoly_three_term {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) (n : ℕ) :
    numeratorPoly L P (n + 2) =
      (X - C (monicRecDiag L P (n + 1))) * numeratorPoly L P (n + 1) -
        C (monicRecSub L P (n + 1)) * numeratorPoly L P n := by
  have hrec := hO.three_term_recurrence_succ hmon n
  have hP2 :
      P (n + 2) =
        X * P (n + 1) - C (monicRecDiag L P (n + 1)) * P (n + 1) -
          C (monicRecSub L P (n + 1)) * P n := by
    linear_combination -hrec
  have hLP : L (P (n + 1)) = 0 := by
    rw [← mul_one (P (n + 1)), ← hO.poly_zero_eq_one hmon]
    exact hO.apply_mul_eq_zero (Nat.succ_ne_zero n)
  have hun :
      unnormNumeratorPoly L (P (n + 2)) =
        (X - C (monicRecDiag L P (n + 1))) * unnormNumeratorPoly L (P (n + 1)) -
          C (monicRecSub L P (n + 1)) * unnormNumeratorPoly L (P n) := by
    rw [hP2, unnormNumeratorPoly_sub, unnormNumeratorPoly_sub, unnormNumeratorPoly_X_mul, hLP,
      C_0, add_zero, unnormNumeratorPoly_C_mul, unnormNumeratorPoly_C_mul]
    ring
  rw [numeratorPoly_def, numeratorPoly_def, numeratorPoly_def, hun]
  ring

end FieldNumerator

/-! ### 2. Canonical Geronimus Functional, Shift Ratios, and Geronimus Polynomials -/

section CommRingGeronimus

variable {R : Type*} [CommRing R]

/-- The canonical Geronimus transformation of `L : R[X] →ₗ[R] R` at `a` with mass parameter `M`,
defined by `p ↦ L (p /ₘ (X - C a)) + M * p.eval a`. -/
def geronimusFunctional (L : R[X] →ₗ[R] R) (a M : R) : R[X] →ₗ[R] R where
  toFun p := L (p /ₘ (X - C a)) + M * p.eval a
  map_add' p q := by
    rw [add_divByMonic, map_add, eval_add]
    ring
  map_smul' c p := by
    rw [smul_divByMonic, map_smul, smul_eq_mul, smul_eq_C_mul, eval_mul, eval_C,
      RingHom.id_apply, smul_eq_mul]
    ring

/-- Definitional expansion of `geronimusFunctional`. -/
theorem geronimusFunctional_def (L : R[X] →ₗ[R] R) (a M : R) (p : R[X]) :
    geronimusFunctional L a M p = L (p /ₘ (X - C a)) + M * p.eval a :=
  rfl

/-- Application formula for `geronimusFunctional`. -/
@[simp 900, grind =]
theorem geronimusFunctional_apply (L : R[X] →ₗ[R] R) (a M : R) (p : R[X]) :
    geronimusFunctional L a M p = L (p /ₘ (X - C a)) + M * p.eval a :=
  rfl

/-- Normalization of `geronimusFunctional` on `1`: `geronimusFunctional L a M 1 = M`. -/
@[simp, grind =]
theorem geronimusFunctional_one (L : R[X] →ₗ[R] R) (a M : R) :
    geronimusFunctional L a M 1 = M := by
  nontriviality R
  have hdiv : (1 : R[X]) /ₘ (X - C a) = 0 :=
    (divByMonic_eq_zero_iff (monic_X_sub_C a)).mpr (by simp [degree_X_sub_C])
  rw [geronimusFunctional_apply, hdiv, map_zero, zero_add, eval_one, mul_one]

/-- Evaluation of `geronimusFunctional` on multiples of `X - C a`:
`geronimusFunctional L a M ((X - C a) * q) = L q`. -/
@[grind =]
theorem geronimusFunctional_X_sub_C_mul (L : R[X] →ₗ[R] R) (a M : R) (q : R[X]) :
    geronimusFunctional L a M ((X - C a) * q) = L q := by
  rw [geronimusFunctional_apply, mul_divByMonic_cancel_left q (monic_X_sub_C a), eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, mul_zero, add_zero]

end CommRingGeronimus

section FieldGeronimus

variable {K : Type*} [Field K]

/-- Geronimus shift parameter `χ_n(a) = -L^G (P n) / L^G (P (n - 1))` for `n ≥ 1`, with
`χ_0(a) = 0`. -/
def geronimusChi (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) : K :=
  if n = 0 then 0
  else -geronimusFunctional L a M (P n) / geronimusFunctional L a M (P (n - 1))

/-- Definitional expansion of `geronimusChi`. -/
theorem geronimusChi_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) :
    geronimusChi L P a M n =
      if n = 0 then 0
      else -geronimusFunctional L a M (P n) / geronimusFunctional L a M (P (n - 1)) :=
  rfl

/-- Value of `geronimusChi` at `0`. -/
@[simp, grind =]
theorem geronimusChi_zero (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) :
    geronimusChi L P a M 0 = 0 :=
  rfl

/-- Successor formula for `geronimusChi`. -/
@[simp, grind =]
theorem geronimusChi_succ (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) :
    geronimusChi L P a M (n + 1) =
      -geronimusFunctional L a M (P (n + 1)) / geronimusFunctional L a M (P n) := by
  simp [geronimusChi_def]

/-- Expression for `geronimusChi L P a M n` (`1 ≤ n`) in terms of numerator polynomials when
`L 1 ≠ 0`. -/
theorem geronimusChi_eq_numeratorPoly {L : K[X] →ₗ[K] K} (hL1 : L 1 ≠ 0) (P : ℕ → K[X])
    (a M : K) {n : ℕ} (hn : 1 ≤ n) :
    geronimusChi L P a M n =
      -(L 1 * (numeratorPoly L P n).eval a + M * (P n).eval a) /
        (L 1 * (numeratorPoly L P (n - 1)).eval a + M * (P (n - 1)).eval a) := by
  rw [geronimusChi_def, ite_eq_right (by omega), geronimusFunctional_apply,
    geronimusFunctional_apply, eval_numeratorPoly hL1, eval_numeratorPoly hL1]

/-- Monic Geronimus polynomial `G_0 = 1` and `G_n = P_n + χ_n(a) P_{n-1}` for `n ≥ 1`. -/
def geronimusPoly (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) : K[X] :=
  if n = 0 then 1 else P n + C (geronimusChi L P a M n) * P (n - 1)

/-- Definitional expansion of `geronimusPoly`. -/
theorem geronimusPoly_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) :
    geronimusPoly L P a M n =
      if n = 0 then 1 else P n + C (geronimusChi L P a M n) * P (n - 1) :=
  rfl

/-- The degree-`0` Geronimus polynomial is `1`. -/
@[simp, grind =]
theorem geronimusPoly_zero (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) :
    geronimusPoly L P a M 0 = 1 :=
  rfl

/-- Successor formula for `geronimusPoly`. -/
@[simp, grind =]
theorem geronimusPoly_succ (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) :
    geronimusPoly L P a M (n + 1) =
      P (n + 1) + C (geronimusChi L P a M (n + 1)) * P n := by
  simp [geronimusPoly_def]

private theorem geronimusPoly_tail_degree_lt {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (a M : K) (n : ℕ) :
    (C (geronimusChi L P a M (n + 1)) * P n).degree < (P (n + 1)).degree := by
  rw [hO.degree_eq (n + 1)]
  exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
    ((natDegree_C_mul_le _ _).trans_lt (by rw [hO.natDegree_eq n]; omega)))

/-- Every Geronimus polynomial `geronimusPoly L P a M n` is monic when `P` is a monic formal
orthogonal family for `L`. -/
theorem geronimusPoly_monic {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) (a M : K) (n : ℕ) :
    (geronimusPoly L P a M n).Monic := by
  rcases n with _ | m
  · simp [monic_one]
  · rw [geronimusPoly_succ]
    exact (hmon (m + 1)).add_of_left (geronimusPoly_tail_degree_lt hO a M m)

/-- Exact `natDegree` of `geronimusPoly L P a M n` when `P` is a monic formal orthogonal family
for `L`. -/
theorem natDegree_geronimusPoly {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (a M : K) (n : ℕ) :
    (geronimusPoly L P a M n).natDegree = n := by
  rcases n with _ | m
  · simp
  · rw [geronimusPoly_succ,
      natDegree_add_eq_left_of_degree_lt (geronimusPoly_tail_degree_lt hO a M m),
      hO.natDegree_eq (m + 1)]

/-! ### 3. Orthogonality, Quasi-Definiteness, and Squared Norms -/

private theorem geronimusFunctional_apply_P_ne_zero {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K} (hM : M ≠ 0)
    (hG : ∀ k, 1 ≤ k → geronimusFunctional L a M (P k) ≠ 0) (k : ℕ) :
    geronimusFunctional L a M (P k) ≠ 0 := by
  rcases k with _ | m
  · rw [hO.poly_zero_eq_one hmon, geronimusFunctional_one]
    exact hM
  · exact hG (m + 1) (Nat.succ_pos m)

/-- Nonvanishing of `geronimusChi L P a M n` for `1 ≤ n` under `M ≠ 0` and `L^G (P k) ≠ 0` for
`k ≥ 1`. -/
theorem geronimusChi_ne_zero {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K} (hM : M ≠ 0)
    (hG : ∀ k, 1 ≤ k → geronimusFunctional L a M (P k) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    geronimusChi L P a M n ≠ 0 := by
  rw [geronimusChi_def, ite_eq_right (by omega)]
  exact div_ne_zero (neg_ne_zero.mpr (hG n hn))
    (geronimusFunctional_apply_P_ne_zero hO hmon hM hG (n - 1))

/-- Vanishing of `geronimusFunctional L a M (geronimusPoly L P a M n)` for `1 ≤ n`. -/
theorem geronimusFunctional_geronimusPoly_eq_zero {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K} (hM : M ≠ 0)
    (hG : ∀ k, 1 ≤ k → geronimusFunctional L a M (P k) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    geronimusFunctional L a M (geronimusPoly L P a M n) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m, geronimusPoly_succ, map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul,
    geronimusChi_succ, div_mul_cancel₀ _ (geronimusFunctional_apply_P_ne_zero hO hmon hM hG m)]
  ring

private theorem geronimusFunctional_X_pow_mul_geronimusPoly_eq_zero {L : K[X] →ₗ[K] K}
    {P : ℕ → K[X]} (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K} (hM : M ≠ 0)
    (hG : ∀ k, 1 ≤ k → geronimusFunctional L a M (P k) ≠ 0) {k n : ℕ} (hkn : k < n) :
    geronimusFunctional L a M (X ^ k * geronimusPoly L P a M n) = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hG0 := geronimusFunctional_geronimusPoly_eq_zero hO hmon hM hG hn1
  rcases k with _ | m
  · simpa using hG0
  · let q : K[X] := X ^ (m + 1) /ₘ (X - C a)
    have hsplit : X ^ (m + 1) = (X - C a) * q + C (a ^ (m + 1)) := by
      have hdiv := modByMonic_add_div (X ^ (m + 1)) (X - C a)
      rw [modByMonic_X_sub_C_eq_C_eval, eval_pow, eval_X] at hdiv
      linear_combination -hdiv
    have hq_deg : q.degree < ((n - 1 : ℕ) : WithBot ℕ) := by
      have hq_nat : q.natDegree = m := by
        rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_pow, natDegree_X_sub_C]
        omega
      exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by rw [hq_nat]; omega))
    have hq_deg_n : q.degree < (n : WithBot ℕ) :=
      hq_deg.trans_le (Nat.cast_le.mpr (Nat.sub_le n 1))
    rw [hsplit, add_mul, map_add, mul_assoc, geronimusFunctional_X_sub_C_mul,
      ← smul_eq_C_mul, map_smul, smul_eq_mul, hG0, mul_zero, add_zero]
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn1
    rw [add_comm 1 r] at hr
    subst hr
    rw [geronimusPoly_succ, mul_add, map_add,
      show q * (C (geronimusChi L P a M (r + 1)) * P r) =
        geronimusChi L P a M (r + 1) • (P r * q) by rw [smul_eq_C_mul]; ring,
      map_smul, smul_eq_mul, mul_comm q (P (r + 1)),
      hO.apply_mul_eq_zero_of_degree_lt hq_deg_n,
      hO.apply_mul_eq_zero_of_degree_lt (by simpa [Nat.add_sub_cancel] using hq_deg),
      mul_zero, add_zero]

/-- Squared norms of `geronimusPoly L P a M` under `geronimusFunctional L a M`:
`L^G (G_0 ^ 2) = M` and `L^G (G_n ^ 2) = χ_n(a) * L (P_{n-1} ^ 2)` for `1 ≤ n`. -/
theorem geronimusFunctional_geronimusPoly_sq {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K} (hM : M ≠ 0)
    (hG : ∀ k, 1 ≤ k → geronimusFunctional L a M (P k) ≠ 0) (n : ℕ) :
    geronimusFunctional L a M (geronimusPoly L P a M n ^ 2) =
      if n = 0 then M else geronimusChi L P a M n * L (P (n - 1) ^ 2) := by
  rcases n with _ | m
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hG_mon := geronimusPoly_monic hO hmon a M (m + 1)
    have hG_deg := natDegree_geronimusPoly hO a M (m + 1)
    have hdiff_deg : (geronimusPoly L P a M (m + 1) - X ^ (m + 1)).degree <
        ((m + 1 : ℕ) : WithBot ℕ) := by
      by_cases h0 : geronimusPoly L P a M (m + 1) - X ^ (m + 1) = 0
      · rw [h0, degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree h0, Nat.cast_lt]
        have hle : (geronimusPoly L P a M (m + 1) - X ^ (m + 1)).natDegree ≤ m + 1 :=
          (natDegree_sub_le _ _).trans (max_le hG_deg.le (natDegree_X_pow (m + 1)).le)
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hc1 : (geronimusPoly L P a M (m + 1)).coeff (m + 1) = 1 :=
          coeff_eq_one_of_monic_of_natDegree hG_mon hG_deg
        have hc2 : (X ^ (m + 1) : K[X]).coeff (m + 1) = 1 := by simp
        exact (leadingCoeff_ne_zero.mpr h0)
          (by rw [leadingCoeff, heq, coeff_sub, hc1, hc2, sub_self])
    have hrem :
        geronimusFunctional L a M
          (geronimusPoly L P a M (m + 1) * (geronimusPoly L P a M (m + 1) - X ^ (m + 1))) = 0 :=
      apply_mul_eq_zero_of_forall_lt_X_pow
        (fun _ hk ↦ geronimusFunctional_X_pow_mul_geronimusPoly_eq_zero hO hmon hM hG hk)
        hdiff_deg
    have hsq_eq :
        geronimusFunctional L a M (geronimusPoly L P a M (m + 1) ^ 2) =
          geronimusFunctional L a M (X ^ (m + 1) * geronimusPoly L P a M (m + 1)) := by
      rw [mul_sub, map_sub, ← sq, mul_comm (geronimusPoly L P a M (m + 1)) (X ^ (m + 1)),
        sub_eq_zero] at hrem
      exact hrem
    rw [hsq_eq]
    let q : K[X] := X ^ (m + 1) /ₘ (X - C a)
    have hsplit : X ^ (m + 1) = (X - C a) * q + C (a ^ (m + 1)) := by
      have hdiv := modByMonic_add_div (X ^ (m + 1)) (X - C a)
      rw [modByMonic_X_sub_C_eq_C_eval, eval_pow, eval_X] at hdiv
      linear_combination -hdiv
    have hG0 := geronimusFunctional_geronimusPoly_eq_zero hO hmon hM hG (Nat.succ_pos m)
    rw [hsplit, add_mul, map_add, mul_assoc, geronimusFunctional_X_sub_C_mul,
      ← smul_eq_C_mul, map_smul, smul_eq_mul, hG0, mul_zero, add_zero]
    have hq_nat : q.natDegree = m := by
      rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_pow, natDegree_X_sub_C]
      omega
    have hq_mon : q.Monic := by
      dsimp [q]
      rw [Monic, leadingCoeff_divByMonic_X_sub_C _ (by rw [degree_X_pow]; norm_cast),
        (monic_X_pow (m + 1)).leadingCoeff]
    have hq_deg : q.degree < ((m + 1 : ℕ) : WithBot ℕ) :=
      degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by rw [hq_nat]; omega))
    have hqp_deg : (q - P m).degree < (m : WithBot ℕ) := by
      by_cases h0 : q - P m = 0
      · rw [h0, degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree h0, Nat.cast_lt]
        have hle : (q - P m).natDegree ≤ m :=
          (natDegree_sub_le _ _).trans (max_le hq_nat.le (hO.natDegree_eq m).le)
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hqc : q.coeff m = 1 := coeff_eq_one_of_monic_of_natDegree hq_mon hq_nat
        have hPc : (P m).coeff m = 1 :=
          coeff_eq_one_of_monic_of_natDegree (hmon m) (hO.natDegree_eq m)
        exact (leadingCoeff_ne_zero.mpr h0)
          (by rw [leadingCoeff, heq, coeff_sub, hqc, hPc, sub_self])
    rw [geronimusPoly_succ, mul_add, map_add,
      show q * (C (geronimusChi L P a M (m + 1)) * P m) =
        geronimusChi L P a M (m + 1) • (P m * q) by rw [smul_eq_C_mul]; ring,
      map_smul, smul_eq_mul, mul_comm q (P (m + 1)), hO.apply_mul_eq_zero_of_degree_lt hq_deg,
      zero_add, show q = P m + (q - P m) by ring, mul_add, map_add, ← sq,
      hO.apply_mul_eq_zero_of_degree_lt hqp_deg, add_zero]

/-- Pairwise orthogonality of `geronimusPoly L P a M` with respect to `geronimusFunctional L a M`.
-/
theorem geronimusFunctional_geronimusPoly_mul {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K} (hM : M ≠ 0)
    (hG : ∀ k, 1 ≤ k → geronimusFunctional L a M (P k) ≠ 0) {i j : ℕ} (hij : i ≠ j) :
    geronimusFunctional L a M (geronimusPoly L P a M i * geronimusPoly L P a M j) = 0 :=
  pairwise_apply_mul_eq_zero_of_forall_lt_X_pow
    (fun k ↦ (natDegree_geronimusPoly hO a M k).le)
    (fun _ _ hk ↦ geronimusFunctional_X_pow_mul_geronimusPoly_eq_zero hO hmon hM hG hk) hij

/-- Under `M ≠ 0` and `L^G (P k) ≠ 0` for all `k ≥ 1`, `geronimusPoly L P a M` is a monic formal
orthogonal polynomial family for `geronimusFunctional L a M`. -/
theorem isOrthogonalFamily_geronimusPoly {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K} (hM : M ≠ 0)
    (hG : ∀ k, 1 ≤ k → geronimusFunctional L a M (P k) ≠ 0) :
    IsOrthogonalFamily (geronimusFunctional L a M) (geronimusPoly L P a M) := by
  refine ⟨fun i ↦ ⟨natDegree_geronimusPoly hO a M i,
    (geronimusPoly_monic hO hmon a M i).ne_zero⟩,
    fun _ _ hij ↦ geronimusFunctional_geronimusPoly_mul hO hmon hM hG hij, fun i ↦ ?_⟩
  rw [geronimusFunctional_geronimusPoly_sq hO hmon hM hG]
  rcases i with _ | m
  · simp [hM]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact mul_ne_zero (geronimusChi_ne_zero hO hmon hM hG (Nat.succ_pos m))
      (hO.apply_sq_ne_zero m)

/-- Under `M ≠ 0` and `L^G (P k) ≠ 0` for all `k ≥ 1`, the canonical Geronimus transformation
`geronimusFunctional L a M` is quasi-definite. -/
theorem isQuasiDefinite_geronimusFunctional {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K} (hM : M ≠ 0)
    (hG : ∀ k, 1 ≤ k → geronimusFunctional L a M (P k) ≠ 0) :
    IsQuasiDefinite (geronimusFunctional L a M) :=
  (isOrthogonalFamily_geronimusPoly hO hmon hM hG).isQuasiDefinite

/-- Converse degeneracy criterion: if `geronimusFunctional L a M (P n) = 0` for some `n : ℕ`, then
`geronimusFunctional L a M` is not quasi-definite. -/
theorem not_isQuasiDefinite_geronimusFunctional_of_apply_eq_zero {L : K[X] →ₗ[K] K}
    {P : ℕ → K[X]} (hO : IsOrthogonalFamily L P) (n : ℕ) {a M : K}
    (hG : geronimusFunctional L a M (P n) = 0) :
    ¬ IsQuasiDefinite (geronimusFunctional L a M) := by
  intro hQ
  let v : Fin (n + 1) → K := fun j ↦ (P n).coeff j
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hcoeff := congrFun hv0 ⟨n, Nat.lt_succ_self n⟩
    dsimp [v] at hcoeff
    rw [show (P n).coeff n = (P n).leadingCoeff by rw [leadingCoeff, hO.natDegree_eq n]] at hcoeff
    exact hO.leadingCoeff_ne_zero n hcoeff
  have hmul : Matrix.mulVec (hankelMatrix (geronimusFunctional L a M) (n + 1)) v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hankelMatrix_apply, Pi.zero_apply]
    have hP_sum : P n = ∑ j : Fin (n + 1), C ((P n).coeff j) * X ^ (j : ℕ) := by
      have hsum := as_sum_range_C_mul_X_pow' (P n) (n := n + 1)
        (by rw [hO.natDegree_eq n]; exact Nat.lt_succ_self n)
      rwa [← Fin.sum_univ_eq_sum_range] at hsum
    have hrow : ∑ j : Fin (n + 1),
        geronimusFunctional L a M (X ^ ((i : ℕ) + (j : ℕ))) * v j =
        geronimusFunctional L a M (X ^ (i : ℕ) * P n) := by
      conv_rhs => rw [hP_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show X ^ (i : ℕ) * (C ((P n).coeff j) * X ^ (j : ℕ)) =
          (P n).coeff j • X ^ ((i : ℕ) + (j : ℕ)) by rw [smul_eq_C_mul, pow_add]; ring,
        map_smul, smul_eq_mul, mul_comm]
    rw [hrow]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · simpa [hi0] using hG
    · let q : K[X] := X ^ (i : ℕ) /ₘ (X - C a)
      have hsplit : X ^ (i : ℕ) = (X - C a) * q + C (a ^ (i : ℕ)) := by
        have hdiv := modByMonic_add_div (X ^ (i : ℕ)) (X - C a)
        rw [modByMonic_X_sub_C_eq_C_eval, eval_pow, eval_X] at hdiv
        linear_combination -hdiv
      have hq_deg : q.degree < (n : WithBot ℕ) := by
        have hq_nat : q.natDegree = (i : ℕ) - 1 := by
          dsimp [q]
          rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_pow, natDegree_X_sub_C]
        exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by rw [hq_nat]; omega))
      rw [hsplit, add_mul, map_add, mul_assoc, geronimusFunctional_X_sub_C_mul,
        ← smul_eq_C_mul, map_smul, smul_eq_mul, hG, mul_zero, add_zero, mul_comm q (P n)]
      exact hO.apply_mul_eq_zero_of_degree_lt hq_deg
  exact hv_ne (Matrix.eq_zero_of_mulVec_eq_zero (hQ.det_ne_zero (n + 1)) hmul)

/-- **Necessary and sufficient conditions for quasi-definiteness** of the canonical Geronimus
transformation `geronimusFunctional L a M`: `M ≠ 0` and `L^G (P k) ≠ 0` for every `k ≥ 1`. -/
theorem isQuasiDefinite_geronimusFunctional_iff {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K} :
    IsQuasiDefinite (geronimusFunctional L a M) ↔
      M ≠ 0 ∧ ∀ k, 1 ≤ k → geronimusFunctional L a M (P k) ≠ 0 := by
  refine ⟨fun hQ ↦ ⟨?_, fun k _ h0 ↦ ?_⟩, fun ⟨hM, hG⟩ ↦
      isQuasiDefinite_geronimusFunctional hO hmon hM hG⟩
  · simpa using hQ.apply_one_ne_zero
  · exact not_isQuasiDefinite_geronimusFunctional_of_apply_eq_zero hO k h0 hQ

/-- **Numerator-polynomial form** of the necessary and sufficient quasi-definiteness conditions for
`geronimusFunctional L a M`: `M ≠ 0` and `L 1 * Q_{k-1}(a) + M * P_k(a) ≠ 0` for all `k ≥ 1`. -/
theorem isQuasiDefinite_geronimusFunctional_iff_numeratorPoly {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K} :
    IsQuasiDefinite (geronimusFunctional L a M) ↔
      M ≠ 0 ∧ ∀ k, 1 ≤ k → L 1 * (numeratorPoly L P k).eval a + M * (P k).eval a ≠ 0 := by
  rw [isQuasiDefinite_geronimusFunctional_iff hO hmon]
  refine and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ ?_
  rw [geronimusFunctional_apply, eval_numeratorPoly hO.apply_one_ne_zero]

/-! ### 4. Exact Geronimus Three-Term Recurrence -/

/-- Exact diagonal three-term recurrence coefficient of `geronimusPoly L P a M`:
`α_n^G = α_n + χ_n(a) - χ_{n+1}(a)`. -/
def geronimusRecDiag (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) : K :=
  monicRecDiag L P n + geronimusChi L P a M n - geronimusChi L P a M (n + 1)

/-- Definitional expansion of `geronimusRecDiag`. -/
theorem geronimusRecDiag_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) :
    geronimusRecDiag L P a M n =
      monicRecDiag L P n + geronimusChi L P a M n - geronimusChi L P a M (n + 1) :=
  rfl

/-- Exact off-diagonal three-term recurrence coefficient of `geronimusPoly L P a M`:
`β_0^G = M`, `β_1^G = (L 1 / M) * χ_1(a)`, and
`β_{k+2}^G = β_{k+1} * (χ_{k+2}(a) / χ_{k+1}(a))`. -/
def geronimusRecSub (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) : K :=
  match n with
  | 0 => M
  | 1 => (L 1 / M) * geronimusChi L P a M 1
  | k + 2 =>
    monicRecSub L P (k + 1) * (geronimusChi L P a M (k + 2) / geronimusChi L P a M (k + 1))

/-- Definitional expansion of `geronimusRecSub`. -/
theorem geronimusRecSub_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (n : ℕ) :
    geronimusRecSub L P a M n =
      match n with
      | 0 => M
      | 1 => (L 1 / M) * geronimusChi L P a M 1
      | k + 2 =>
        monicRecSub L P (k + 1) *
          (geronimusChi L P a M (k + 2) / geronimusChi L P a M (k + 1)) :=
  rfl

@[simp, grind =]
theorem geronimusRecSub_zero (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) :
    geronimusRecSub L P a M 0 = M :=
  rfl

@[simp, grind =]
theorem geronimusRecSub_one (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) :
    geronimusRecSub L P a M 1 = (L 1 / M) * geronimusChi L P a M 1 :=
  rfl

@[simp, grind =]
theorem geronimusRecSub_add_two (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (a M : K) (k : ℕ) :
    geronimusRecSub L P a M (k + 2) =
      monicRecSub L P (k + 1) * (geronimusChi L P a M (k + 2) / geronimusChi L P a M (k + 1)) :=
  rfl

private theorem monicRecDiag_eq_coeff_sub {L : K[X] →ₗ[K] K} {Q : ℕ → K[X]}
    (hO : IsOrthogonalFamily L Q) (hmon : ∀ k, (Q k).Monic) (n : ℕ) :
    monicRecDiag L Q n = (if n = 0 then 0 else (Q n).coeff (n - 1)) - (Q (n + 1)).coeff n := by
  have hrec := congrArg (fun r : K[X] ↦ r.coeff n) (hO.three_term_recurrence hmon n)
  have hQn : (Q n).coeff n = 1 := coeff_eq_one_of_monic_of_natDegree (hmon n) (hO.natDegree_eq n)
  rcases n with _ | m
  · simp only [coeff_X_mul_zero, ↓reduceIte, mul_zero, add_zero, coeff_add, coeff_C_mul, hQn,
      mul_one] at hrec
    rw [ite_eq_left rfl, zero_sub]
    linear_combination -hrec
  · have hQm : (Q m).coeff (m + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree_eq m]; omega)
    simp only [coeff_X_mul, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, coeff_add, coeff_C_mul, hQn, mul_one, hQm, mul_zero, add_zero] at hrec
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    linear_combination -hrec

/-- Exact formula for the diagonal recurrence coefficients of the Geronimus polynomials:
`monicRecDiag (geronimusFunctional L a M) (geronimusPoly L P a M) n = geronimusRecDiag L P a M n`
for all `n : ℕ`. -/
theorem monicRecDiag_geronimusFunctional_eq {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K} (hM : M ≠ 0)
    (hG : ∀ k, 1 ≤ k → geronimusFunctional L a M (P k) ≠ 0) (n : ℕ) :
    monicRecDiag (geronimusFunctional L a M) (geronimusPoly L P a M) n =
      geronimusRecDiag L P a M n := by
  have hOG := isOrthogonalFamily_geronimusPoly hO hmon hM hG
  have hmonG := geronimusPoly_monic hO hmon a M
  rw [monicRecDiag_eq_coeff_sub hOG hmonG n, geronimusRecDiag_def,
    monicRecDiag_eq_coeff_sub hO hmon n]
  have hsucc :
      (geronimusPoly L P a M (n + 1)).coeff n =
        (P (n + 1)).coeff n + geronimusChi L P a M (n + 1) := by
    have hPn : (P n).coeff n = 1 :=
      coeff_eq_one_of_monic_of_natDegree (hmon n) (hO.natDegree_eq n)
    rw [geronimusPoly_succ, coeff_add, coeff_C_mul, hPn, mul_one]
  rcases n with _ | m
  · rw [ite_eq_left rfl, ite_eq_left rfl, zero_sub, zero_sub, hsucc, geronimusChi_zero, add_zero]
    ring
  · have hcurr :
        (geronimusPoly L P a M (m + 1)).coeff m =
          (P (m + 1)).coeff m + geronimusChi L P a M (m + 1) := by
      have hPm : (P m).coeff m = 1 :=
        coeff_eq_one_of_monic_of_natDegree (hmon m) (hO.natDegree_eq m)
      rw [geronimusPoly_succ, coeff_add, coeff_C_mul, hPm, mul_one]
    rw [ite_eq_right (Nat.succ_ne_zero m), ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel,
      hcurr, hsucc]
    ring

/-- Exact formula for the off-diagonal recurrence coefficients of the Geronimus polynomials:
`monicRecSub (geronimusFunctional L a M) (geronimusPoly L P a M) n = geronimusRecSub L P a M n`
for all `n : ℕ`. -/
theorem monicRecSub_geronimusFunctional_eq {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K} (hM : M ≠ 0)
    (hG : ∀ k, 1 ≤ k → geronimusFunctional L a M (P k) ≠ 0) (n : ℕ) :
    monicRecSub (geronimusFunctional L a M) (geronimusPoly L P a M) n =
      geronimusRecSub L P a M n := by
  rcases n with _ | _ | k
  · simp
  · rw [monicRecSub_succ, geronimusRecSub_one,
      geronimusFunctional_geronimusPoly_sq hO hmon hM hG 1,
      geronimusFunctional_geronimusPoly_sq hO hmon hM hG 0,
      ite_eq_right (Nat.succ_ne_zero 0), ite_eq_left rfl, Nat.sub_self, hO.poly_zero_eq_one hmon,
      one_pow]
    ring
  · rw [monicRecSub_succ, geronimusRecSub_add_two,
      geronimusFunctional_geronimusPoly_sq hO hmon hM hG (k + 2),
      geronimusFunctional_geronimusPoly_sq hO hmon hM hG (k + 1),
      ite_eq_right (Nat.succ_ne_zero (k + 1)), ite_eq_right (Nat.succ_ne_zero k),
      show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel, monicRecSub_succ]
    ring

/-- Exact three-term recurrence for the Geronimus polynomials `geronimusPoly L P a M`. -/
theorem geronimusPoly_three_term {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hO : IsOrthogonalFamily L P) (hmon : ∀ k, (P k).Monic) {a M : K} (hM : M ≠ 0)
    (hG : ∀ k, 1 ≤ k → geronimusFunctional L a M (P k) ≠ 0) (n : ℕ) :
    X * geronimusPoly L P a M n =
      geronimusPoly L P a M (n + 1) + C (geronimusRecDiag L P a M n) * geronimusPoly L P a M n +
        C (geronimusRecSub L P a M n) * (if n = 0 then 0 else geronimusPoly L P a M (n - 1)) := by
  have hrec := (isOrthogonalFamily_geronimusPoly hO hmon hM hG).three_term_recurrence
    (geronimusPoly_monic hO hmon a M) n
  rwa [monicRecDiag_geronimusFunctional_eq hO hmon hM hG n,
    monicRecSub_geronimusFunctional_eq hO hmon hM hG n] at hrec

end FieldGeronimus

/-! ### 5. Non-Vacuity Witnesses over `ℚ` and Sharpness Counterexample -/

section Witnesses

/-- Evaluation of the canonical Geronimus transformation of
`formalFavardFunctional (0 : ℕ → ℚ) 1 1` at `a = 0, M = 1` on `monicThreeTerm 0 1 n` equals
`(-1 : ℚ) ^ (n / 2)`. -/
theorem geronimusFunctional_formalFavardFunctional_const_one_apply (n : ℕ) :
    geronimusFunctional (formalFavardFunctional (0 : ℕ → ℚ) 1 1) 0 1
      (monicThreeTerm (0 : ℕ → ℚ) 1 n) = (-1 : ℚ) ^ (n / 2) := by
  let L := formalFavardFunctional (0 : ℕ → ℚ) 1 1
  let P := monicThreeTerm (0 : ℕ → ℚ) 1
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hP1 : P 1 = (X - C (0 : ℚ)) * 1 := by simp [P]
    rw [show (monicThreeTerm (0 : ℕ → ℚ) 1 1) = P 1 from rfl, hP1,
      geronimusFunctional_X_sub_C_mul, formalFavardFunctional_one]
    norm_num
  | more m ih0 _ =>
    have hstep : P (m + 2) = (X - C (0 : ℚ)) * P (m + 1) - P m := by
      simp [P]
    change geronimusFunctional L 0 1 (P (m + 2)) = (-1 : ℚ) ^ ((m + 2) / 2)
    rw [hstep, map_sub, geronimusFunctional_X_sub_C_mul, formalFavardFunctional_monicThreeTerm_succ,
      zero_sub, ih0, show (m + 2) / 2 = m / 2 + 1 by omega, pow_succ]
    ring

/-- Positive witness over `ℚ`:
`geronimusPoly (formalFavardFunctional 0 1 1) (monicThreeTerm 0 1) 0 1` is a monic formal
orthogonal polynomial family for `geronimusFunctional (formalFavardFunctional 0 1 1) 0 1`. -/
theorem isOrthogonalFamily_geronimusPoly_formalFavardFunctional_const_one :
    IsOrthogonalFamily (geronimusFunctional (formalFavardFunctional (0 : ℕ → ℚ) 1 1) 0 1)
      (geronimusPoly (formalFavardFunctional (0 : ℕ → ℚ) 1 1) (monicThreeTerm (0 : ℕ → ℚ) 1) 0 1) :=
  isOrthogonalFamily_geronimusPoly isOrthogonalFamily_formalFavardFunctional_const_one
    (monic_monicThreeTerm (0 : ℕ → ℚ) 1) one_ne_zero fun k _ ↦ by
      rw [geronimusFunctional_formalFavardFunctional_const_one_apply]
      exact pow_ne_zero _ (by norm_num)

/-- Positive witness over `ℚ`: `geronimusFunctional (formalFavardFunctional 0 1 1) 0 1` is
quasi-definite. -/
theorem isQuasiDefinite_geronimusFunctional_formalFavardFunctional_const_one :
    IsQuasiDefinite (geronimusFunctional (formalFavardFunctional (0 : ℕ → ℚ) 1 1) 0 1) :=
  isOrthogonalFamily_geronimusPoly_formalFavardFunctional_const_one.isQuasiDefinite

/-- Negative sharpness witness over any field: when `M = 0`, `geronimusFunctional L a 0 1 = 0`,
so `geronimusFunctional L a 0` is not quasi-definite. -/
theorem not_isQuasiDefinite_geronimusFunctional_zero {K : Type*} [Field K]
    (L : K[X] →ₗ[K] K) (a : K) :
    ¬ IsQuasiDefinite (geronimusFunctional L a 0) :=
  fun hQ ↦ hQ.apply_one_ne_zero (by simp)

/-- Negative sharpness witness over `ℚ`: `geronimusFunctional (formalFavardFunctional 0 1 1) 0 0`
is not quasi-definite. -/
theorem not_isQuasiDefinite_geronimusFunctional_formalFavardFunctional_const_one_zero :
    ¬ IsQuasiDefinite (geronimusFunctional (formalFavardFunctional (0 : ℕ → ℚ) 1 1) 0 0) :=
  not_isQuasiDefinite_geronimusFunctional_zero (formalFavardFunctional (0 : ℕ → ℚ) 1 1) 0

/-- Negative sharpness witness over `ℚ` with nonzero mass `M = -1`: at `a = 1, M = -1`,
`geronimusFunctional (formalFavardFunctional 0 1 1) 1 (-1) (monicThreeTerm 0 1 1) = 0`, so the
transformed functional is not quasi-definite. -/
theorem not_isQuasiDefinite_geronimusFunctional_formalFavardFunctional_const_one_one :
    ¬ IsQuasiDefinite (geronimusFunctional (formalFavardFunctional (0 : ℕ → ℚ) 1 1) 1 (-1)) := by
  refine not_isQuasiDefinite_geronimusFunctional_of_apply_eq_zero
    isOrthogonalFamily_formalFavardFunctional_const_one 1 (a := 1) (M := -1) ?_
  have hP1 : monicThreeTerm (0 : ℕ → ℚ) 1 1 = (X - C (1 : ℚ)) * 1 + C (1 : ℚ) := by
    simp only [monicThreeTerm_one, Pi.zero_apply, map_zero, sub_zero, map_one, mul_one]
    ring
  rw [hP1, map_add, geronimusFunctional_X_sub_C_mul, formalFavardFunctional_one,
    geronimusFunctional_apply,
    show (C (1 : ℚ)) /ₘ (X - C (1 : ℚ)) = 0 from
      (divByMonic_eq_zero_iff (monic_X_sub_C (1 : ℚ))).mpr (degree_C_le.trans_lt (by
        rw [degree_X_sub_C]; exact zero_lt_one)),
    map_zero, zero_add, eval_C]
  norm_num

end Witnesses

end Polynomial

end
