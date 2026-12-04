module

public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import Mathlib.Algebra.Polynomial.Sequence

/-!
# Favard's Theorem for Formal Moment Functionals

This module develops the direct and converse algebraic Favard theorem for formal moment functionals
and monic orthogonal polynomial families over fields and ordered fields, together with monic
polynomial basis expansions via `Polynomial.Sequence.basis`.

## Main declarations

* `PaperLib.Polynomial.monicRecDiag`, `PaperLib.Polynomial.monicRecSub`,
  `PaperLib.Polynomial.IsOrthogonalFamily.poly_zero_eq_one`,
  `PaperLib.Polynomial.IsOrthogonalFamily.apply_one_ne_zero`,
  `PaperLib.Polynomial.IsOrthogonalFamily.monicRecSub_ne_zero`,
  `PaperLib.Polynomial.IsOrthogonalFamily.apply_sq_eq_prod_monicRecSub`,
  `PaperLib.Polynomial.IsOrthogonalFamily.three_term_recurrence`,
  `PaperLib.Polynomial.IsOrthogonalFamily.three_term_recurrence_zero`,
  `PaperLib.Polynomial.IsOrthogonalFamily.three_term_recurrence_succ`,
  `PaperLib.Polynomial.IsOrthogonalFamily.eq_monicThreeTerm`: canonical three-term recurrence
  coefficients
  and reconstruction of any monic formal orthogonal polynomial family.
* `PaperLib.Polynomial.monicSeq`, `PaperLib.Polynomial.monicBasis`,
  `PaperLib.Polynomial.existsUnique_sum_eq_of_monic`:
  `Polynomial.Sequence`-based basis for `K[X]` attached to any degree-graded monic family and
  unique finite basis expansions.
* `PaperLib.Polynomial.formalFavardFunctional`, `PaperLib.Polynomial.formalFavardFunctional_one`,
  `PaperLib.Polynomial.formalFavardFunctional_monicThreeTerm_zero`,
  `PaperLib.Polynomial.formalFavardFunctional_monicThreeTerm_succ`,
  `PaperLib.Polynomial.formalFavardFunctional_X_pow_mul_monicThreeTerm_eq_zero`,
  `PaperLib.Polynomial.formalFavardFunctional_monicThreeTerm_mul_eq_zero`,
  `PaperLib.Polynomial.formalFavardFunctional_monicThreeTerm_sq`,
  `PaperLib.Polynomial.isOrthogonalFamily_formalFavardFunctional`,
  `PaperLib.Polynomial.isQuasiDefinite_formalFavardFunctional`,
  `PaperLib.Polynomial.eq_formalFavardFunctional_of_isOrthogonal`: construction and uniqueness of
  the Favard
  moment functional attached to an arbitrary monic three-term recurrence.
* `PaperLib.Polynomial.formalFavardFunctional_sq_pos`,
  `PaperLib.Polynomial.formalFavardFunctional_sq_nonneg`:
  positivity and nonnegativity on squares over strict ordered fields.
* `PaperLib.Polynomial.not_isQuasiDefinite_formalFavardFunctional_of_beta_eq_zero`,
  `PaperLib.Polynomial.isOrthogonalFamily_formalFavardFunctional_const_one`,
  `PaperLib.Polynomial.isQuasiDefinite_formalFavardFunctional_const_one`,
  `PaperLib.Polynomial.formalFavardFunctional_const_one_sq_pos`,
  `PaperLib.Polynomial.not_isQuasiDefinite_formalFavardFunctional_zero_beta`: degeneracy converse
  and
  positive/negative non-vacuity witnesses over `ℚ`.
-/

public section

noncomputable section

open Polynomial
namespace PaperLib.Polynomial

/-! ### 1. Canonical Recurrence Coefficients and Direct Favard Theorem -/

section DirectFavard

variable {K : Type*} [Field K] {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}

/-- Canonical diagonal three-term recurrence coefficient `α_n = L (X * P n ^ 2) / L (P n ^ 2)`
of a formal orthogonal polynomial family `P` for `L`. -/
@[expose] def monicRecDiag (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) : K :=
  L (X * P n ^ 2) / L (P n ^ 2)

/-- Definitional expansion of `monicRecDiag`. -/
theorem monicRecDiag_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) :
    monicRecDiag L P n = L (X * P n ^ 2) / L (P n ^ 2) := rfl

/-- Canonical off-diagonal three-term recurrence coefficient of a formal orthogonal polynomial
family `P` for `L`: `β_0 = L 1` and `β_n = L (P n ^ 2) / L (P (n - 1) ^ 2)` for `n ≥ 1`. -/
@[expose] def monicRecSub (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) : K :=
  if n = 0 then L 1 else L (P n ^ 2) / L (P (n - 1) ^ 2)

/-- Definitional expansion of `monicRecSub`. -/
theorem monicRecSub_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) :
    monicRecSub L P n = if n = 0 then L 1 else L (P n ^ 2) / L (P (n - 1) ^ 2) := rfl

@[simp, grind =] theorem monicRecSub_zero (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) :
    monicRecSub L P 0 = L 1 := rfl

@[simp, grind =] theorem monicRecSub_succ (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) :
    monicRecSub L P (n + 1) = L (P (n + 1) ^ 2) / L (P n ^ 2) := by
  simp [monicRecSub_def]

private theorem degree_sub_lt_of_monic_natDegree_eq {p q : K[X]} {m : ℕ}
    (hp_mon : p.Monic) (hp_deg : p.natDegree = m)
    (hq_mon : q.Monic) (hq_deg : q.natDegree = m) :
    (p - q).degree < (m : WithBot ℕ) := by
  by_cases h0 : p - q = 0
  · simp [h0]
  · rw [degree_eq_natDegree h0, Nat.cast_lt]
    refine lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le hp_deg.le hq_deg.le)) fun heq ↦ ?_
    have hp_c : p.coeff m = 1 := by rw [← hp_deg, coeff_natDegree, hp_mon]
    have hq_c : q.coeff m = 1 := by rw [← hq_deg, coeff_natDegree, hq_mon]
    exact (leadingCoeff_ne_zero.mpr h0) (by rw [leadingCoeff, heq, coeff_sub, hp_c, hq_c, sub_self])

private theorem eq_zero_of_degree_lt_of_forall_mul_eq_zero (hO : IsOrthogonalFamily L P)
    {n : ℕ} {r : K[X]} (hr : r.degree < (n : WithBot ℕ)) (horth : ∀ j < n, L (r * P j) = 0) :
    r = 0 := by
  by_contra hr_ne
  let k := r.natDegree
  have hk_lt : k < n := by rwa [degree_eq_natDegree hr_ne, Nat.cast_lt] at hr
  let c : K := r.leadingCoeff / (P k).leadingCoeff
  have hc_ne : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hr_ne) (hO.leadingCoeff_ne_zero k)
  have hrem_deg : (r - C c * P k).degree < (k : WithBot ℕ) := by
    by_cases h0 : r - C c * P k = 0
    · simp [h0]
    · rw [degree_eq_natDegree h0, Nat.cast_lt]
      have hdeg_le : (r - C c * P k).natDegree ≤ k :=
        (natDegree_sub_le _ _).trans
          (max_le le_rfl ((natDegree_C_mul_le _ _).trans (hO.natDegree_eq k).le))
      refine lt_of_le_of_ne hdeg_le fun heq ↦ ?_
      have hPk_coeff : (P k).coeff k = (P k).leadingCoeff := by
        rw [← coeff_natDegree, hO.natDegree_eq k]
      have hc_eq : (r - C c * P k).coeff k = 0 := by
        rw [coeff_sub, coeff_C_mul, hPk_coeff, show c * (P k).leadingCoeff = r.leadingCoeff from
          div_mul_cancel₀ _ (hO.leadingCoeff_ne_zero k), leadingCoeff, sub_self]
      exact (leadingCoeff_ne_zero.mpr h0) (by rw [leadingCoeff, heq, hc_eq])
  have hzero := horth k hk_lt
  have hperp : L (P k * (r - C c * P k)) = 0 := hO.apply_mul_eq_zero_of_degree_lt hrem_deg
  rw [show P k * (r - C c * P k) = r * P k - c • (P k ^ 2) by rw [smul_eq_C_mul]; ring,
    map_sub, map_smul, smul_eq_mul, hzero, zero_sub, neg_eq_zero] at hperp
  exact mul_ne_zero hc_ne (hO.apply_sq_ne_zero k) hperp

/-- In a monic formal orthogonal polynomial family, the degree-zero polynomial is `1`. -/
theorem IsOrthogonalFamily.poly_zero_eq_one (hO : IsOrthogonalFamily L P)
    (hmon : ∀ n, (P n).Monic) : P 0 = 1 :=
  eq_one_of_monic_natDegree_zero (hmon 0) (hO.natDegree_eq 0)

/-- Any functional admitting a formal orthogonal polynomial family satisfies `L 1 ≠ 0`. -/
theorem IsOrthogonalFamily.apply_one_ne_zero (hO : IsOrthogonalFamily L P) : L 1 ≠ 0 :=
  hO.isQuasiDefinite.apply_one_ne_zero

/-- Every off-diagonal recurrence coefficient `monicRecSub L P n` of a formal orthogonal family is
nonzero. -/
theorem IsOrthogonalFamily.monicRecSub_ne_zero (hO : IsOrthogonalFamily L P) (n : ℕ) :
    monicRecSub L P n ≠ 0 := by
  rcases n with _ | k
  · rw [monicRecSub_zero]; exact hO.apply_one_ne_zero
  · rw [monicRecSub_succ]; exact div_ne_zero (hO.apply_sq_ne_zero (k + 1)) (hO.apply_sq_ne_zero k)

/-- Telescoping squared-norm formula `L (P n ^ 2) = ∏ k ∈ Finset.range (n + 1), monicRecSub L P k`
for any monic formal orthogonal polynomial family. -/
theorem IsOrthogonalFamily.apply_sq_eq_prod_monicRecSub (hO : IsOrthogonalFamily L P)
    (hmon : ∀ n, (P n).Monic) (n : ℕ) :
    L (P n ^ 2) = ∏ k ∈ Finset.range (n + 1), monicRecSub L P k := by
  induction n with
  | zero => simp [hO.poly_zero_eq_one hmon]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, monicRecSub_succ,
      mul_div_cancel₀ _ (hO.apply_sq_ne_zero m)]

/-- **Direct Favard Three-Term Recurrence**: every monic formal orthogonal polynomial family `P`
for `L` satisfies `X * P n = P (n + 1) + α_n P n + β_n P (n - 1)` (with `β_0 P (-1) = 0`). -/
theorem IsOrthogonalFamily.three_term_recurrence (hO : IsOrthogonalFamily L P)
    (hmon : ∀ n, (P n).Monic) (n : ℕ) :
    X * P n = P (n + 1) + C (monicRecDiag L P n) * P n +
      C (monicRecSub L P n) * (if n = 0 then 0 else P (n - 1)) := by
  let tail := C (monicRecDiag L P n) * P n +
    C (monicRecSub L P n) * (if n = 0 then 0 else P (n - 1))
  let R := X * P n - (P (n + 1) + tail)
  suffices hR0 : R = 0 by linear_combination hR0
  have hXP_deg : (X * P n).natDegree = n + 1 := by
    rw [monic_X.natDegree_mul (hmon n), natDegree_X, hO.natDegree_eq n, add_comm]
  have hlead_deg : (X * P n - P (n + 1)).degree < ((n + 1 : ℕ) : WithBot ℕ) :=
    degree_sub_lt_of_monic_natDegree_eq (monic_X.mul (hmon n)) hXP_deg (hmon (n + 1))
      (hO.natDegree_eq (n + 1))
  have htail_deg : tail.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
        ((natDegree_C_mul_le _ _).trans_lt (by rw [hO.natDegree_eq n]; omega)))
    · split_ifs with hn
      · simp
      · exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
          ((natDegree_C_mul_le _ _).trans_lt (by rw [hO.natDegree_eq (n - 1)]; omega)))
  have hR_deg : R.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [show R = (X * P n - P (n + 1)) - tail by dsimp [R]; ring]
    exact (degree_sub_le _ _).trans_lt (max_lt hlead_deg htail_deg)
  refine eq_zero_of_degree_lt_of_forall_mul_eq_zero hO hR_deg fun j hj ↦ ?_
  dsimp [R, tail]
  rcases n with _ | m
  · have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    rw [ite_eq_left rfl, mul_zero, add_zero, sub_mul, add_mul, map_sub, map_add,
      hO.apply_mul_eq_zero (by omega : 1 ≠ 0), zero_add,
      mul_assoc (C (monicRecDiag L P 0)), ← smul_eq_C_mul, map_smul,
      smul_eq_mul, ← sq, monicRecDiag_def, div_mul_cancel₀ _ (hO.apply_sq_ne_zero 0),
      show X * P 0 * P 0 = X * P 0 ^ 2 by ring, sub_self]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      sub_mul, add_mul, map_sub, map_add]
    rw [hO.apply_mul_eq_zero (by omega : m + 1 + 1 ≠ j), zero_add,
      mul_assoc (C (monicRecDiag L P (m + 1))), ← smul_eq_C_mul, map_smul, smul_eq_mul,
      mul_assoc (C (monicRecSub L P (m + 1))), ← smul_eq_C_mul, map_smul, smul_eq_mul]
    rcases eq_or_ne j (m + 1) with rfl | hjm1
    · rw [← sq, monicRecDiag_def, div_mul_cancel₀ _ (hO.apply_sq_ne_zero (m + 1)),
        hO.apply_mul_eq_zero (by omega : m ≠ m + 1), mul_zero, add_zero,
        show X * P (m + 1) * P (m + 1) = X * P (m + 1) ^ 2 by ring, sub_self]
    · by_cases hjm : j = m
      · subst hjm
        rw [hO.apply_mul_eq_zero (by omega : j + 1 ≠ j), mul_zero, zero_add, ← sq,
          monicRecSub_succ, div_mul_cancel₀ _ (hO.apply_sq_ne_zero j)]
        have hdiff_deg : (X * P j - P (j + 1)).degree < ((j + 1 : ℕ) : WithBot ℕ) :=
          degree_sub_lt_of_monic_natDegree_eq (monic_X.mul (hmon j))
            (by rw [monic_X.natDegree_mul (hmon j), natDegree_X, hO.natDegree_eq j, add_comm])
            (hmon (j + 1)) (hO.natDegree_eq (j + 1))
        have hX_eval : L (X * P (j + 1) * P j) = L (P (j + 1) ^ 2) := by
          rw [show X * P (j + 1) * P j =
              P (j + 1) * (P (j + 1) + (X * P j - P (j + 1))) by ring,
            mul_add, map_add, hO.apply_mul_eq_zero_of_degree_lt hdiff_deg, add_zero, sq]
        rw [hX_eval, sub_self]
      · rw [hO.apply_mul_eq_zero (by omega : m + 1 ≠ j), mul_zero,
          hO.apply_mul_eq_zero (by omega : m ≠ j), mul_zero, add_zero, sub_zero,
          show X * P (m + 1) * P j = P (m + 1) * (X * P j) by ring]
        refine hO.apply_mul_eq_zero_of_degree_lt ?_
        have hXj_deg : (X * P j).degree < ((m + 1 : ℕ) : WithBot ℕ) :=
          degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by
            have hle : (X * P j).natDegree ≤ 1 + (P j).natDegree := by
              simpa [natDegree_X] using natDegree_mul_le (p := X) (q := P j)
            rw [hO.natDegree_eq j] at hle; omega))
        exact hXj_deg

/-- Base step `n = 0` of the direct Favard three-term recurrence:
`X * P 0 = P 1 + C (monicRecDiag L P 0) * P 0`. -/
theorem IsOrthogonalFamily.three_term_recurrence_zero (hO : IsOrthogonalFamily L P)
    (hmon : ∀ n, (P n).Monic) :
    X * P 0 = P 1 + C (monicRecDiag L P 0) * P 0 := by
  simpa using hO.three_term_recurrence hmon 0

/-- Inductive step `n + 1` of the direct Favard three-term recurrence:
`X * P (n + 1) = P (n + 2) + C (monicRecDiag L P (n + 1)) * P (n + 1) +
C (monicRecSub L P (n + 1)) * P n`. -/
theorem IsOrthogonalFamily.three_term_recurrence_succ (hO : IsOrthogonalFamily L P)
    (hmon : ∀ n, (P n).Monic) (n : ℕ) :
    X * P (n + 1) = P (n + 2) + C (monicRecDiag L P (n + 1)) * P (n + 1) +
      C (monicRecSub L P (n + 1)) * P n := by
  simpa using hO.three_term_recurrence hmon (n + 1)

/-- Every monic formal orthogonal polynomial family `P` coincides with `monicThreeTerm` generated
by its canonical recurrence coefficients `monicRecDiag L P` and `monicRecSub L P`. -/
theorem IsOrthogonalFamily.eq_monicThreeTerm (hO : IsOrthogonalFamily L P)
    (hmon : ∀ n, (P n).Monic) (n : ℕ) :
    P n = monicThreeTerm (monicRecDiag L P) (monicRecSub L P) n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [hO.poly_zero_eq_one hmon, monicThreeTerm_zero]
  | one =>
    have h0 := hO.three_term_recurrence_zero hmon
    rw [hO.poly_zero_eq_one hmon, mul_one, mul_one] at h0
    rw [monicThreeTerm_one]
    linear_combination -h0
  | more m ih0 ih1 =>
    have hm := hO.three_term_recurrence_succ hmon m
    rw [monicThreeTerm_add_two, ← ih0, ← ih1]
    linear_combination -hm

end DirectFavard

/-! ### 2. Monic Basis Expansion and Algebraic Favard Functional -/

section BasisAndFavard

variable {K : Type*} [Field K]

/-- Package a degree-graded monic polynomial family `(P n)_{n ≥ 0}` into a `Polynomial.Sequence`. -/
@[expose] def monicSeq (P : ℕ → K[X]) (hmon : ∀ n, (P n).Monic) (hdeg : ∀ n, (P n).natDegree = n) :
    Sequence K where
  elems' := P
  degree_eq' n := (degree_eq_natDegree (hmon n).ne_zero).trans (congrArg Nat.cast (hdeg n))

/-- Definitional expansion of `monicSeq`. -/
theorem monicSeq_def (P : ℕ → K[X]) (hmon : ∀ n, (P n).Monic)
    (hdeg : ∀ n, (P n).natDegree = n) :
    (monicSeq P hmon hdeg : ℕ → K[X]) = P := rfl

@[simp, grind =] theorem monicSeq_apply (P : ℕ → K[X]) (hmon : ∀ n, (P n).Monic)
    (hdeg : ∀ n, (P n).natDegree = n) (n : ℕ) :
    monicSeq P hmon hdeg n = P n := rfl

/-- The `K`-vector-space basis of `K[X]` attached to a degree-graded monic polynomial family `P`
via `Polynomial.Sequence.basis`. -/
@[expose]
def monicBasis (P : ℕ → K[X]) (hmon : ∀ n, (P n).Monic) (hdeg : ∀ n, (P n).natDegree = n) :
    Module.Basis ℕ K K[X] :=
  (monicSeq P hmon hdeg).basis fun i ↦ by
    rw [monicSeq_apply, (hmon i).leadingCoeff]
    exact isUnit_one

/-- Definitional expansion of `monicBasis`. -/
theorem monicBasis_def (P : ℕ → K[X]) (hmon : ∀ n, (P n).Monic)
    (hdeg : ∀ n, (P n).natDegree = n) :
    monicBasis P hmon hdeg = (monicSeq P hmon hdeg).basis (fun i ↦ by
      rw [monicSeq_apply, (hmon i).leadingCoeff]; exact isUnit_one) := rfl

@[simp, grind =] theorem monicBasis_apply (P : ℕ → K[X]) (hmon : ∀ n, (P n).Monic)
    (hdeg : ∀ n, (P n).natDegree = n) (n : ℕ) :
    monicBasis P hmon hdeg n = P n := by
  rw [monicBasis_def, Sequence.basis_eq_self, monicSeq_apply]

private theorem monicBasis_coord_self (P : ℕ → K[X]) (hmon : ∀ n, (P n).Monic)
    (hdeg : ∀ n, (P n).natDegree = n) (i j : ℕ) :
    (monicBasis P hmon hdeg).coord i (P j) = if j = i then 1 else 0 := by
  rw [← monicBasis_apply P hmon hdeg j, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

/-- Every polynomial `f : K[X]` of `natDegree ≤ d` admits a unique expansion
`f = ∑ j : Fin (d + 1), C (a j) * P j` in any degree-graded monic polynomial family `P`. -/
theorem existsUnique_sum_eq_of_monic {P : ℕ → K[X]} (hmon : ∀ n, (P n).Monic)
    (hdeg : ∀ n, (P n).natDegree = n) {f : K[X]} {d : ℕ} (hf : f.natDegree ≤ d) :
    ∃! a : Fin (d + 1) → K, f = ∑ j : Fin (d + 1), C (a j) * P j := by
  let S := monicSeq P hmon hdeg
  have hspan : Submodule.span K (S '' Set.Iic d) = Polynomial.degreeLE K d :=
    S.span_degreeLE fun i _ ↦ by rw [monicSeq_apply, (hmon i).leadingCoeff]; exact isUnit_one
  have hf_mem : f ∈ Polynomial.degreeLE K d :=
    Polynomial.mem_degreeLE.mpr (degree_le_natDegree.trans (Nat.cast_le.mpr hf))
  have hrange : S '' Set.Iic d = Set.range (fun j : Fin (d + 1) ↦ P j) := by
    ext p
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, Nat.le_of_lt_succ j.isLt, rfl⟩
  rw [← hspan, hrange, Submodule.mem_span_range_iff_exists_fun] at hf_mem
  rcases hf_mem with ⟨a, ha⟩
  have hcoord : ∀ (c : Fin (d + 1) → K) (i : Fin (d + 1)),
      (monicBasis P hmon hdeg).coord (i : ℕ) (∑ j : Fin (d + 1), C (c j) * P j) = c i := by
    intro c i
    rw [map_sum]
    simp_rw [← smul_eq_C_mul, map_smul, smul_eq_mul, monicBasis_coord_self]
    simp [Fin.val_inj]
  refine ⟨a, ?_, fun a' ha' ↦ ?_⟩
  · simpa only [smul_eq_C_mul] using ha.symm
  · ext i
    have hi := congrArg ((monicBasis P hmon hdeg).coord (i : ℕ)) ha'
    rw [hcoord a' i, show f = ∑ j : Fin (d + 1), C (a j) * P j by
      simpa only [smul_eq_C_mul] using ha.symm, hcoord a i] at hi
    exact hi.symm

/-- The canonical Favard moment functional `F : K[X] →ₗ[K] K` attached to recurrence sequences
`α, β : ℕ → K` and zeroth moment `μ₀ : K`, defined as `μ₀` times the degree-`0` coordinate in
the monic three-term polynomial basis `monicThreeTerm α β`. -/
@[expose] def formalFavardFunctional (α β : ℕ → K) (μ₀ : K) : K[X] →ₗ[K] K :=
  μ₀ • (monicBasis (monicThreeTerm α β) (monic_monicThreeTerm α β)
    (natDegree_monicThreeTerm α β)).coord 0

/-- Definitional expansion of `formalFavardFunctional`. -/
theorem formalFavardFunctional_def (α β : ℕ → K) (μ₀ : K) :
    formalFavardFunctional α β μ₀ = μ₀ • (monicBasis (monicThreeTerm α β) (monic_monicThreeTerm α β)
      (natDegree_monicThreeTerm α β)).coord 0 := rfl

/-- Evaluation of `formalFavardFunctional α β μ₀` on `1`. -/
@[simp, grind =] theorem formalFavardFunctional_one (α β : ℕ → K) (μ₀ : K) :
    formalFavardFunctional α β μ₀ 1 = μ₀ := by
  rw [formalFavardFunctional_def, LinearMap.smul_apply, smul_eq_mul, ← monicThreeTerm_zero α β,
    monicBasis_coord_self, ite_eq_left rfl, mul_one]

/-- Evaluation of `formalFavardFunctional α β μ₀` on `monicThreeTerm α β 0`
(also simplified by `monicThreeTerm_zero` and `formalFavardFunctional_one`). -/
@[grind =] theorem formalFavardFunctional_monicThreeTerm_zero (α β : ℕ → K) (μ₀ : K) :
    formalFavardFunctional α β μ₀ (monicThreeTerm α β 0) = μ₀ := by
  rw [monicThreeTerm_zero, formalFavardFunctional_one]

/-- Vanishing of `formalFavardFunctional α β μ₀` on `monicThreeTerm α β (n + 1)`. -/
@[simp, grind =] theorem formalFavardFunctional_monicThreeTerm_succ (α β : ℕ → K) (μ₀ : K) (n : ℕ) :
    formalFavardFunctional α β μ₀ (monicThreeTerm α β (n + 1)) = 0 := by
  rw [formalFavardFunctional_def, LinearMap.smul_apply, smul_eq_mul, monicBasis_coord_self,
    ite_eq_right (Nat.succ_ne_zero n), mul_zero]

private theorem X_mul_monicThreeTerm_succ (α β : ℕ → K) (m : ℕ) :
    X * monicThreeTerm α β (m + 1) = monicThreeTerm α β (m + 2) +
      C (α (m + 1)) * monicThreeTerm α β (m + 1) +
      C (β (m + 1)) * monicThreeTerm α β m := by
  rw [monicThreeTerm_add_two]; ring

/-- Monomial orthogonality: `formalFavardFunctional α β μ₀ (X ^ j * monicThreeTerm α β n) = 0` for
all `j < n`. -/
theorem formalFavardFunctional_X_pow_mul_monicThreeTerm_eq_zero (α β : ℕ → K) (μ₀ : K)
    {j n : ℕ} (hjn : j < n) :
    formalFavardFunctional α β μ₀ (X ^ j * monicThreeTerm α β n) = 0 := by
  induction j generalizing n with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr (by omega : n ≠ 0))
    rw [pow_zero, one_mul, add_comm 1 m, formalFavardFunctional_monicThreeTerm_succ]
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
    rw [add_comm 2 m, show m + 2 = (m + 1) + 1 by omega, pow_succ, mul_assoc,
      X_mul_monicThreeTerm_succ α β (m + 1), mul_add, mul_add,
      show X ^ k * (C (α (m + 2)) * monicThreeTerm α β (m + 2)) =
        α (m + 2) • (X ^ k * monicThreeTerm α β (m + 2)) by rw [smul_eq_C_mul]; ring,
      show X ^ k * (C (β (m + 2)) * monicThreeTerm α β (m + 1)) =
        β (m + 2) • (X ^ k * monicThreeTerm α β (m + 1)) by rw [smul_eq_C_mul]; ring,
      map_add, map_add, map_smul, map_smul, ih (by omega), ih (by omega), ih (by omega),
      smul_zero, smul_zero, add_zero, add_zero]

/-- Pairwise orthogonality of `monicThreeTerm α β` under `formalFavardFunctional α β μ₀`. -/
theorem formalFavardFunctional_monicThreeTerm_mul_eq_zero (α β : ℕ → K) (μ₀ : K)
    {i j : ℕ} (hij : i ≠ j) :
    formalFavardFunctional α β μ₀ (monicThreeTerm α β i * monicThreeTerm α β j) = 0 :=
  pairwise_apply_mul_eq_zero_of_forall_lt_X_pow (fun k ↦ (natDegree_monicThreeTerm α β k).le)
    (fun _ _ hk ↦ formalFavardFunctional_X_pow_mul_monicThreeTerm_eq_zero α β μ₀ hk) hij

/-- Exact squared norm `formalFavardFunctional α β μ₀ (monicThreeTerm α β n ^ 2) =
μ₀ * ∏ k ∈ Finset.range n, β (k + 1)`. -/
theorem formalFavardFunctional_monicThreeTerm_sq (α β : ℕ → K) (μ₀ : K) (n : ℕ) :
    formalFavardFunctional α β μ₀ (monicThreeTerm α β n ^ 2) =
      μ₀ * ∏ k ∈ Finset.range n, β (k + 1) := by
  rw [apply_sq_monicThreeTerm_eq_prod
    (fun _ _ hk ↦ formalFavardFunctional_X_pow_mul_monicThreeTerm_eq_zero α β μ₀ hk),
    formalFavardFunctional_one]

/-- **Converse Favard Theorem (Orthogonal Family)**: when `μ₀ ≠ 0` and `β k ≠ 0` for all `k ≥ 1`,
`monicThreeTerm α β` is a formal orthogonal polynomial family for
`formalFavardFunctional α β μ₀`. -/
theorem isOrthogonalFamily_formalFavardFunctional (α β : ℕ → K) {μ₀ : K} (hμ : μ₀ ≠ 0)
    (hβ : ∀ k, 1 ≤ k → β k ≠ 0) :
    IsOrthogonalFamily (formalFavardFunctional α β μ₀) (monicThreeTerm α β) := by
  refine ⟨fun i ↦ ⟨natDegree_monicThreeTerm α β i, (monic_monicThreeTerm α β i).ne_zero⟩,
    fun _ _ hij ↦ formalFavardFunctional_monicThreeTerm_mul_eq_zero α β μ₀ hij, fun i ↦ ?_⟩
  rw [formalFavardFunctional_monicThreeTerm_sq]
  exact mul_ne_zero hμ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hβ (k + 1) (Nat.succ_pos k))

/-- **Converse Favard Theorem (Quasi-Definiteness)**: when `μ₀ ≠ 0` and `β k ≠ 0` for all `k ≥ 1`,
`formalFavardFunctional α β μ₀` is quasi-definite. -/
theorem isQuasiDefinite_formalFavardFunctional (α β : ℕ → K) {μ₀ : K} (hμ : μ₀ ≠ 0)
    (hβ : ∀ k, 1 ≤ k → β k ≠ 0) :
    IsQuasiDefinite (formalFavardFunctional α β μ₀) :=
  (isOrthogonalFamily_formalFavardFunctional α β hμ hβ).isQuasiDefinite

/-- Uniqueness of the Favard functional: any `K`-linear functional `L` with `L 1 = μ₀` making
`monicThreeTerm α β` pairwise orthogonal coincides with `formalFavardFunctional α β μ₀`. -/
theorem eq_formalFavardFunctional_of_isOrthogonal {L : K[X] →ₗ[K] K} {α β : ℕ → K} {μ₀ : K}
    (h0 : L 1 = μ₀)
    (horth : ∀ i j, i ≠ j → L (monicThreeTerm α β i * monicThreeTerm α β j) = 0) :
    L = formalFavardFunctional α β μ₀ := by
  refine (monicBasis (monicThreeTerm α β) (monic_monicThreeTerm α β)
    (natDegree_monicThreeTerm α β)).ext fun n ↦ ?_
  rw [monicBasis_apply]
  rcases n with _ | k
  · rw [monicThreeTerm_zero, formalFavardFunctional_one, h0]
  · rw [formalFavardFunctional_monicThreeTerm_succ, ← mul_one (monicThreeTerm α β (k + 1)),
      ← monicThreeTerm_zero α β]
    exact horth (k + 1) 0 (Nat.succ_ne_zero k)

private theorem formalFavardFunctional_sq_eq_sum_repr (α β : ℕ → K) (μ₀ : K) (q : K[X]) :
    formalFavardFunctional α β μ₀ (q ^ 2) =
      ∑ i ∈ (monicBasis (monicThreeTerm α β) (monic_monicThreeTerm α β)
        (natDegree_monicThreeTerm α β)).repr q |>.support,
        ((monicBasis (monicThreeTerm α β) (monic_monicThreeTerm α β)
          (natDegree_monicThreeTerm α β)).repr q i) ^ 2 *
          (μ₀ * ∏ k ∈ Finset.range i, β (k + 1)) := by
  let b := monicBasis (monicThreeTerm α β) (monic_monicThreeTerm α β)
    (natDegree_monicThreeTerm α β)
  let c := b.repr q
  have hq : q = ∑ i ∈ c.support, c i • monicThreeTerm α β i := by
    have hlin := (b.linearCombination_repr q).symm
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, b, c] using hlin
  conv_lhs => rw [hq, sq, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single i]
  · rw [smul_mul_smul_comm, ← sq, ← sq, map_smul, smul_eq_mul,
      formalFavardFunctional_monicThreeTerm_sq]
  · intro j _ hji
    rw [smul_mul_smul_comm, map_smul,
      formalFavardFunctional_monicThreeTerm_mul_eq_zero α β μ₀ (Ne.symm hji), smul_zero]
  · intro hni; exact absurd hi hni

end BasisAndFavard

/-! ### 3. Positivity Over Linearly Ordered Fields -/

section OrderedFavard

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over a strict linearly ordered field, if `0 < μ₀` and `0 < β k` for all `k ≥ 1`, then
`formalFavardFunctional α β μ₀` is positive definite on squares of nonzero polynomials. -/
theorem formalFavardFunctional_sq_pos (α β : ℕ → K) {μ₀ : K} (hμ : 0 < μ₀)
    (hβ : ∀ k, 1 ≤ k → 0 < β k) {q : K[X]} (hq : q ≠ 0) :
    0 < formalFavardFunctional α β μ₀ (q ^ 2) := by
  rw [formalFavardFunctional_sq_eq_sum_repr]
  let b := monicBasis (monicThreeTerm α β) (monic_monicThreeTerm α β)
    (natDegree_monicThreeTerm α β)
  let c := b.repr q
  have hc_ne : c ≠ 0 := by
    intro hc0
    exact hq (b.repr.injective (by simpa [c] using hc0))
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hc_ne
  have hnonneg : ∀ i ∈ c.support,
      0 ≤ c i ^ 2 * (μ₀ * ∏ k ∈ Finset.range i, β (k + 1)) := fun i _ ↦
    mul_nonneg (sq_nonneg _)
      (mul_nonneg hμ.le (Finset.prod_nonneg fun k _ ↦ (hβ (k + 1) (Nat.succ_pos k)).le))
  have hpos_i₀ : 0 < c i₀ ^ 2 * (μ₀ * ∏ k ∈ Finset.range i₀, β (k + 1)) :=
    mul_pos (sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀))
      (mul_pos hμ (Finset.prod_pos fun k _ ↦ hβ (k + 1) (Nat.succ_pos k)))
  exact lt_of_lt_of_le hpos_i₀ (Finset.single_le_sum hnonneg hi₀)

/-- Over a strict linearly ordered field, if `0 ≤ μ₀` and `0 ≤ β k` for all `k ≥ 1`, then
`formalFavardFunctional α β μ₀ (q ^ 2) ≥ 0` for every polynomial `q : K[X]`. -/
theorem formalFavardFunctional_sq_nonneg (α β : ℕ → K) {μ₀ : K} (hμ : 0 ≤ μ₀)
    (hβ : ∀ k, 1 ≤ k → 0 ≤ β k) (q : K[X]) :
    0 ≤ formalFavardFunctional α β μ₀ (q ^ 2) := by
  rw [formalFavardFunctional_sq_eq_sum_repr]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _)
    (mul_nonneg hμ (Finset.prod_nonneg fun k _ ↦ hβ (k + 1) (Nat.succ_pos k)))

end OrderedFavard

/-! ### 4. Degeneracy and Non-Vacuity Witnesses -/

section Witnesses

/-- Degeneracy converse over any field: if `β k = 0` for some `k ≥ 1`, then
`formalFavardFunctional α β μ₀` is not quasi-definite. -/
theorem not_isQuasiDefinite_formalFavardFunctional_of_beta_eq_zero {K : Type*} [Field K]
    (α β : ℕ → K) (μ₀ : K) {k : ℕ} (hk : 1 ≤ k) (hβ : β k = 0) :
    ¬ IsQuasiDefinite (formalFavardFunctional α β μ₀) := by
  intro hQ
  have hpref : IsOrthogonalPrefix (formalFavardFunctional α β μ₀) (monicThreeTerm α β) (k + 1) :=
    ⟨fun i _ ↦ ⟨natDegree_monicThreeTerm α β i, (monic_monicThreeTerm α β i).ne_zero⟩,
      fun _ _ _ _ hij ↦ formalFavardFunctional_monicThreeTerm_mul_eq_zero α β μ₀ hij⟩
  have hprod := prod_leadingCoeff_sq_mul_det_hankelMatrix hpref
  have hlc : ∏ i : Fin (k + 1), (monicThreeTerm α β i).leadingCoeff = 1 :=
    Finset.prod_eq_one fun i _ ↦ monic_monicThreeTerm α β i
  rw [hlc, one_pow, one_mul] at hprod
  have hzero_term : formalFavardFunctional α β μ₀ (monicThreeTerm α β k ^ 2) = 0 := by
    rw [formalFavardFunctional_monicThreeTerm_sq]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm 1 m] at hβ ⊢
    rw [Finset.prod_range_succ, hβ, mul_zero, mul_zero]
  have hdet_zero : (hankelMatrix (formalFavardFunctional α β μ₀) (k + 1)).det = 0 := by
    rw [hprod]
    exact Finset.prod_eq_zero
      (f := fun i : Fin (k + 1) ↦ formalFavardFunctional α β μ₀ (monicThreeTerm α β i ^ 2))
      (Finset.mem_univ ⟨k, Nat.lt_succ_self k⟩) (by simpa using hzero_term)
  exact hQ.det_ne_zero (k + 1) hdet_zero

/-- Positive witness over `ℚ`: for `α = 0`, `β = 1`, `μ₀ = 1`, `monicThreeTerm 0 1` is a formal
orthogonal polynomial family for `formalFavardFunctional 0 1 1`. -/
theorem isOrthogonalFamily_formalFavardFunctional_const_one :
    IsOrthogonalFamily (formalFavardFunctional (0 : ℕ → ℚ) 1 1) (monicThreeTerm (0 : ℕ → ℚ) 1) :=
  isOrthogonalFamily_formalFavardFunctional (0 : ℕ → ℚ) 1 one_ne_zero fun _ _ ↦ one_ne_zero

/-- Positive witness over `ℚ`: `formalFavardFunctional 0 1 1` is quasi-definite. -/
theorem isQuasiDefinite_formalFavardFunctional_const_one :
    IsQuasiDefinite (formalFavardFunctional (0 : ℕ → ℚ) 1 1) :=
  isQuasiDefinite_formalFavardFunctional (0 : ℕ → ℚ) 1 one_ne_zero fun _ _ ↦ one_ne_zero

/-- Positive-definiteness witness over `ℚ`: `formalFavardFunctional 0 1 1 (q ^ 2) > 0` for every
nonzero `q : ℚ[X]`. -/
theorem formalFavardFunctional_const_one_sq_pos {q : ℚ[X]} (hq : q ≠ 0) :
    0 < formalFavardFunctional (0 : ℕ → ℚ) 1 1 (q ^ 2) :=
  formalFavardFunctional_sq_pos (0 : ℕ → ℚ) 1 zero_lt_one (fun _ _ ↦ zero_lt_one) hq

/-- Negative witness over `ℚ`: when `α = 0`, `β = 0`, `μ₀ = 1`, `formalFavardFunctional 0 0 1` is
not quasi-definite. -/
theorem not_isQuasiDefinite_formalFavardFunctional_zero_beta :
    ¬ IsQuasiDefinite (formalFavardFunctional (0 : ℕ → ℚ) 0 1) :=
  not_isQuasiDefinite_formalFavardFunctional_of_beta_eq_zero (0 : ℕ → ℚ) 0 1 le_rfl rfl

end Witnesses

end PaperLib.Polynomial

end
