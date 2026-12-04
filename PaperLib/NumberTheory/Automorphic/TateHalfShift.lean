module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Half-Integer Tate Shifts, Regular Cohomological Weights, and Satake Scaling

In the arithmetic theory of automorphic representations on $\mathrm{GL}_n$ over a number field, two
canonical normalizations compete: the unitary (analytic) normalization and the arithmetic
(motivic or Galois) normalization, separated by the half-integer Tate twist
$|\det|^{(1 - n) / 2}$ corresponding to the shift $\delta_n = (n - 1) / 2$. Following
L. Clozel (1990), *Motifs et formes automorphes: applications du principe de fonctorialité*, in
*Automorphic Forms, Shimura Varieties, and L-Functions*, Vol. I (Ann Arbor, 1988), Perspectives in
Mathematics 10, Academic Press, pp. 77–159 (Definitions 1.8 and 3.12), and K. Buzzard and T. Gee
(2014), *The conjectural connections between automorphic representations and Galois
representations*, in *Automorphic Forms and Galois Representations*, Vol. 1, London Mathematical
Society Lecture Note Series 414, Cambridge University Press, pp. 135–187 (Sections 2 and 5), this
module develops the algebraic, combinatorial, spectral, and parity foundations of this dictionary:

1. **Half-integer Tate shift and the $C$-algebraic / $L$-algebraic dictionary**: defines
   `tateHalfShift`, proves its doubling, step, odd-rank, parabolic-induction, and Rankin–Selberg
   defect identities over any characteristic-zero field, establishes the Buzzard–Gee parity
   dichotomy `tateHalfShift_eq_int_iff_odd` and half-integrality for even rank, constructs the
   coordinatewise shift equivalence `tateShiftEquiv` matching `IsCohomAlg` with `IsLanglandsAlg`,
   and proves the Buzzard–Gee Section 5 parity absorption theorem
   `isLanglandsAlg_cmCharTwist_of_even` via unitary half-integral CM Hecke character pairs
   (`cmHalfPair`, `IsUnitaryHalf`, `cmCharTwist`).
2. **Dominant cohomological weights and Hodge–Tate regularity**: defines `IsDominantCohom`, the
   bijection `hodgeTateMap` / `cohomFromHodge` (`hodgeTateEquiv`), and the archimedean bridge
   `harishChandraVec`; proves Clozel's regularity criterion `isDominantCohom_iff_strictAnti`,
   injectivity, image cardinality `n`, determinant weight sum `two_mul_sum_hodgeTateMap`, minimum
   gap bounds, extremal span bounds, and the constant-weight equality characterization.
3. **Conjugate self-duality and cyclotomic Hodge–Tate pairing**: defines `dualCohom`,
   `IsDualCohom`, and `IsCyclotomicHodge`, proves the Clozel–Buzzard–Gee equivalence
   `isDualCohom_iff_cyclotomicHodge` together with the archimedean skew-pairing characterization
   `isDualCohom_iff_harishChandra_zero`, and derives paired trace and purity-weight shift formulas
   from weight `0` to weight `n - 1`.
4. **Unramified Satake matrices, Hecke polynomials, and Weil eigenvalue scaling**: defines
   `satakeLMatrix`, `satakeCMatrix`, `heckePoly`, and `IsWeilEigenvalue`, proves trace,
   determinant, unramified base-change power, conjugation, contragredient-inverse, Hecke polynomial
   composition, reciprocal characteristic-polynomial evaluation, and root scaling identities, and
   shows that unit-circle Satake eigenvectors scale to pure Weil $q$-numbers of weight `n - 1`.
5. **Regular algebraic CM cohomological structures, concrete ground producers, and sharpness**:
   defines `RegularAlgebraicCohom` and `IsCoherentCohom`, constructs explicit rank-`2` modular
   (`ellipticModularTwo` at $q = 5$) and rank-`3` unitary (`regularUnitaryThree` at $q = 3$)
   producers with non-diagonal unitary Satake matrices, establishes standalone non-vacuity
   producers for every custom predicate, and proves sharpness theorems showing each hypothesis and
   shift exponent is indispensable.

## Main declarations

- `tateHalfShift`, `tateShiftEquiv`, `IsCohomAlg`, `IsLanglandsAlg`, `cmHalfPair`, `IsUnitaryHalf`,
  `cmCharTwist`, `tateHalfShift_eq_int_iff_odd`, `rankinSelberg_defect_int_iff`,
  `isLanglandsAlg_cmCharTwist_of_even`.
- `IsDominantCohom`, `hodgeTateMap`, `cohomFromHodge`, `hodgeTateEquiv`, `harishChandraVec`,
  `isDominantCohom_iff_strictAnti`, `injective_hodgeTateMap_of_dominant`,
  `card_image_hodgeTateMap`, `two_mul_sum_hodgeTateMap`, `gap_le_hodgeTateMap_sub`,
  `hodgeTateMap_gap_eq_iff_const`.
- `dualCohom`, `IsDualCohom`, `IsCyclotomicHodge`, `isDualCohom_iff_cyclotomicHodge`,
  `isDualCohom_iff_harishChandra_zero`, `sum_cohom_pair_eq_zero`, `sum_hodge_pair_eq`.
- `satakeLMatrix`, `satakeCMatrix`, `heckePoly`, `IsWeilEigenvalue`, `trace_satakeLMatrix`,
  `det_satakeLMatrix`, `pow_satakeLMatrix`, `heckePoly_satakeLMatrix`,
  `eval_heckePoly_eq_charpoly`, `isWeilEigenvalue_of_unit_norm`, `unitary_eigenvector_lSatake_weil`.
- `RegularAlgebraicCohom`, `IsCoherentCohom`, `modularSatakeMat`, `ellipticModularTwo`,
  `unitarySatakeMat`, `regularUnitaryThree`, `isCoherentCohom_ellipticModularTwo`,
  `isCoherentCohom_regularUnitaryThree`, `sharpness_even_two_tateHalfShift`,
  `sharpness_nonDominant_hodge_collapse`, `sharpness_unshifted_cyclotomic_fails`,
  `sharpness_rankinSelberg_gl2_defect`.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace NumberTheory.Automorphic.TateHalfShift

/-! ### Section 1: Half-Integer Tate Shift and Algebraic Normalization Dictionary -/

/-- The half-integer Tate shift $\delta_n = (n - 1) / 2$ in a characteristic-zero field `K`,
separating Clozel's cohomological ($C$-algebraic) normalization from the Langlands ($L$-algebraic)
normalization on $\mathrm{GL}_n$. -/
noncomputable def tateHalfShift (K : Type*) [Field K] [CharZero K] (n : ℕ) : K :=
  ((n : K) - 1) * (((Units.mk0 (2 : K) two_ne_zero)⁻¹ : Kˣ) : K)

private theorem tateHalfShift_eq_inv (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    tateHalfShift K n = ((n : K) - 1) * (2 : K)⁻¹ := by
  simp [tateHalfShift]
/-- Twice the Tate half-shift equals `n - 1` in any characteristic-zero field `K`. -/
theorem two_mul_tateHalfShift (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    2 * tateHalfShift K n = (n : K) - 1 := by
  rw [tateHalfShift_eq_inv]
  have h2 : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  linear_combination ((n : K) - 1) * h2
/-- On $\mathrm{GL}_1$, the Tate half-shift vanishes (`δ₁ = 0`). -/
@[scoped simp] theorem tateHalfShift_one (K : Type*) [Field K] [CharZero K] :
    tateHalfShift K 1 = 0 := by simp [tateHalfShift]
/-- On $\mathrm{GL}_2$, the Tate half-shift equals `2⁻¹`. -/
theorem tateHalfShift_two (K : Type*) [Field K] [CharZero K] : tateHalfShift K 2 = (2 : K)⁻¹ := by
  rw [tateHalfShift_eq_inv]
  norm_num
/-- On $\mathrm{GL}_3$, the Tate half-shift equals `1`. -/
theorem tateHalfShift_three (K : Type*) [Field K] [CharZero K] : tateHalfShift K 3 = 1 := by
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  rw [two_mul_tateHalfShift]
  norm_num
/-- Closed integer evaluation on odd ranks: `tateHalfShift K (2 * k + 1) = k`. -/
theorem tateHalfShift_odd_rank (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    tateHalfShift K (2 * k + 1) = (k : K) := by
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  rw [two_mul_tateHalfShift]
  push_cast
  ring
/-- Incrementing the rank `n` by `2` shifts `tateHalfShift` by `+1`. -/
theorem tateHalfShift_step_two (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    tateHalfShift K (n + 2) = tateHalfShift K n + 1 := by
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  have h1 := two_mul_tateHalfShift K (n + 2)
  have h2 := two_mul_tateHalfShift K n
  push_cast at h1
  linear_combination h1 - h2
/-- Parabolic induction additivity: `δ_{m + n} = δ_m + δ_n + 2⁻¹`. -/
theorem tateHalfShift_parabolic_add (K : Type*) [Field K] [CharZero K] (m n : ℕ) :
    tateHalfShift K (m + n) = tateHalfShift K m + tateHalfShift K n + (2 : K)⁻¹ := by
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  have hmn := two_mul_tateHalfShift K (m + n)
  have hm := two_mul_tateHalfShift K m
  have hn := two_mul_tateHalfShift K n
  have h2 : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  push_cast at hmn
  linear_combination hmn - hm - hn - h2
/-- Multiplicative Rankin–Selberg tower formula: `δ_{m n} = m * δ_n + δ_m`. -/
theorem tateHalfShift_mul_rank (K : Type*) [Field K] [CharZero K] (m n : ℕ) :
    tateHalfShift K (m * n) = (m : K) * tateHalfShift K n + tateHalfShift K m := by
  rw [tateHalfShift_eq_inv, tateHalfShift_eq_inv, tateHalfShift_eq_inv]
  push_cast
  ring
/-- Buzzard–Gee Rankin–Selberg defect identity (Section 5):
`δ_{m n} - (δ_m + δ_n) = (m - 1)(n - 1) / 2`. -/
theorem tateHalfShift_rankinSelberg_defect (K : Type*) [Field K] [CharZero K] (m n : ℕ) :
    tateHalfShift K (m * n) - (tateHalfShift K m + tateHalfShift K n) =
      ((m : K) - 1) * ((n : K) - 1) * (2 : K)⁻¹ := by
  rw [tateHalfShift_eq_inv, tateHalfShift_eq_inv, tateHalfShift_eq_inv]
  push_cast
  ring
/-- **Buzzard–Gee Parity Dichotomy** over any characteristic-zero field `K`: for `1 ≤ n`, the
Tate half-shift `δ_n` lies in the prime integer subring `ℤ ↪ K` if and only if `n` is odd. -/
theorem tateHalfShift_eq_int_iff_odd (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (∃ m : ℤ, tateHalfShift K n = (m : K)) ↔ Odd n := by
  constructor
  · rintro ⟨m, hm⟩
    have h2 := two_mul_tateHalfShift K n
    rw [hm] at h2
    have hcast : (((2 * m : ℤ) : K)) = (((n : ℤ) - 1 : ℤ) : K) := by
      push_cast
      exact h2
    have hz : 2 * m = (n : ℤ) - 1 := Int.cast_injective hcast
    refine ⟨m.natAbs, ?_⟩
    omega
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℤ), ?_⟩
    push_cast
    exact tateHalfShift_odd_rank K k

private theorem odd_or_even_nat (n : ℕ) : Odd n ∨ Even n := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · exact Or.inr ⟨n / 2, by omega⟩
  · exact Or.inl ⟨n / 2, by omega⟩
/-- Specialization of the Buzzard–Gee parity dichotomy to `ℚ` (`1 ≤ n`). -/
theorem tateHalfShift_rat_int_iff_odd {n : ℕ} (hn : 1 ≤ n) :
    (∃ m : ℤ, tateHalfShift ℚ n = (m : ℚ)) ↔ Odd n := tateHalfShift_eq_int_iff_odd ℚ hn
/-- For even rank `n ≥ 1`, the Tate half-shift `δ_n` is never an integer in `K`. -/
theorem not_exists_int_tateHalfShift_of_even (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (he : Even n) :
    ¬ ∃ m : ℤ, tateHalfShift K n = (m : K) := by
  intro hex
  have hodd : Odd n := (tateHalfShift_eq_int_iff_odd K hn).mp hex
  rcases he with ⟨k, hk⟩
  rcases hodd with ⟨l, hl⟩
  omega
/-- For even rank `n ≥ 1`, `tateHalfShift K n` lies in the nontrivial coset `ℤ + 2⁻¹` in `K`. -/
theorem exists_half_add_tateHalfShift_of_even (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (he : Even n) :
    ∃ m : ℤ, tateHalfShift K n = (m : K) + (2 : K)⁻¹ := by
  rcases he with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by omega
  refine ⟨(k : ℤ) - 1, ?_⟩
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  have h1 := two_mul_tateHalfShift K n
  have h2 : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  rw [hk] at h1 ⊢
  push_cast at h1
  push_cast
  linear_combination h1 - h2
/-- Over `ℚ`, for even `n ≥ 1`, `tateHalfShift ℚ n` equals `m + 1 / 2` for an integer `m : ℤ`. -/
theorem exists_rat_half_tateHalfShift_of_even {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    ∃ m : ℤ, tateHalfShift ℚ n = (m : ℚ) + 1 / 2 := by
  obtain ⟨m, hm⟩ := exists_half_add_tateHalfShift_of_even ℚ hn he
  refine ⟨m, ?_⟩
  rw [one_div]
  exact hm
/-- **Rankin–Selberg Parity Criterion (Buzzard–Gee Section 5)**: for `1 ≤ m` and `1 ≤ n`, the
Rankin–Selberg Tate-shift defect `δ_{m n} - (δ_m + δ_n)` is an integer in `K` if and only if at
least one of `m` or `n` is odd. -/
theorem rankinSelberg_defect_int_iff (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∃ d : ℤ, tateHalfShift K (m * n) - (tateHalfShift K m + tateHalfShift K n) = (d : K)) ↔
      (Odd m ∨ Odd n) := by
  have h2 : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  constructor
  · rintro ⟨d, hd⟩
    rw [tateHalfShift_rankinSelberg_defect] at hd
    have hcast : (((2 * d : ℤ) : K)) = ((((m : ℤ) - 1) * ((n : ℤ) - 1) : ℤ) : K) := by
      push_cast
      linear_combination -2 * hd + ((m : K) - 1) * ((n : K) - 1) * h2
    have hz : 2 * d = ((m : ℤ) - 1) * ((n : ℤ) - 1) := Int.cast_injective hcast
    rcases odd_or_even_nat m with hoddm | ⟨km, hkm⟩
    · exact Or.inl hoddm
    · rcases odd_or_even_nat n with hoddn | ⟨kn, hkn⟩
      · exact Or.inr hoddn
      · exfalso
        rw [hkm, hkn] at hz
        have hlin :
            (((km + km : ℕ) : ℤ) - 1) * (((kn + kn : ℕ) : ℤ) - 1) =
              2 * (2 * (km : ℤ) * (kn : ℤ) - (km : ℤ) - (kn : ℤ)) + 1 := by
          push_cast
          ring
        omega
  · rintro (⟨km, rfl⟩ | ⟨kn, rfl⟩)
    · refine ⟨(km : ℤ) * ((n : ℤ) - 1), ?_⟩
      rw [tateHalfShift_rankinSelberg_defect]
      apply mul_left_cancel₀ (two_ne_zero (α := K))
      push_cast
      linear_combination (((2 * km : ℤ) : K)) * ((n : K) - 1) * h2
    · refine ⟨((m : ℤ) - 1) * (kn : ℤ), ?_⟩
      rw [tateHalfShift_rankinSelberg_defect]
      apply mul_left_cancel₀ (two_ne_zero (α := K))
      push_cast
      linear_combination ((m : K) - 1) * (((2 * kn : ℤ) : K)) * h2
/-- Coordinatewise $C$-to-$L$ shift equivalence `(Fin n → K) ≃ (Fin n → K)` subtracting
`tateHalfShift K n` from each archimedean parameter, modeling $\Pi \mapsto \Pi \otimes
|\det|^{(1 - n) / 2}$ (Buzzard–Gee Section 2). -/
noncomputable def tateShiftEquiv (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Fin n → K) ≃ (Fin n → K) where
  toFun v j := v j - tateHalfShift K n
  invFun w j := w j + tateHalfShift K n
  left_inv v := by
    ext j
    ring
  right_inv w := by
    ext j
    ring
/-- Coordinate evaluation of `tateShiftEquiv K n`. -/
@[scoped simp]
theorem tateShiftEquiv_apply (K : Type*) [Field K] [CharZero K] (n : ℕ) (v : Fin n → K)
    (j : Fin n) :
    tateShiftEquiv K n v j = v j - tateHalfShift K n := rfl
/-- Coordinate evaluation of `(tateShiftEquiv K n).symm`. -/
@[scoped simp]
theorem tateShiftEquiv_symm_apply (K : Type*) [Field K] [CharZero K] (n : ℕ) (w : Fin n → K)
    (j : Fin n) :
    (tateShiftEquiv K n).symm w j = w j + tateHalfShift K n := rfl
/-- A vector `v : Fin n → K` of archimedean infinitesimal-character coordinates is **$C$-algebraic**
(Buzzard–Gee Definition 2.1.1) if every coordinate lies in the coset `ℤ + δ_n`. -/
def IsCohomAlg {K : Type*} [Field K] [CharZero K] {n : ℕ} (v : Fin n → K) : Prop :=
  ∀ j : Fin n, ∃ a : ℤ, v j = (a : K) + tateHalfShift K n
/-- A vector `w : Fin n → K` of archimedean infinitesimal-character coordinates is **$L$-algebraic**
(Buzzard–Gee Definition 2.2.1) if every coordinate is an integer in `K`. -/
def IsLanglandsAlg {K : Type*} [Field K] {n : ℕ} (w : Fin n → K) : Prop :=
  ∀ j : Fin n, ∃ a : ℤ, w j = (a : K)
/-- `tateShiftEquiv` maps $C$-algebraic vectors bijectively onto $L$-algebraic vectors. -/
theorem isLanglandsAlg_tateShiftEquiv_iff {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (v : Fin n → K) :
    IsLanglandsAlg (tateShiftEquiv K n v) ↔ IsCohomAlg v := by
  constructor
  · intro hw j
    obtain ⟨a, ha⟩ := hw j
    refine ⟨a, ?_⟩
    rw [tateShiftEquiv_apply] at ha
    linear_combination ha
  · intro hv j
    obtain ⟨a, ha⟩ := hv j
    refine ⟨a, ?_⟩
    rw [tateShiftEquiv_apply, ha]
    ring
/-- Inverse dictionary: `(tateShiftEquiv K n).symm` maps $L$-algebraic vectors bijectively onto
$C$-algebraic vectors. -/
theorem isCohomAlg_symm_iff {K : Type*} [Field K] [CharZero K] {n : ℕ} (w : Fin n → K) :
    IsCohomAlg ((tateShiftEquiv K n).symm w) ↔ IsLanglandsAlg w := by
  rw [← isLanglandsAlg_tateShiftEquiv_iff]
  simp
/-- When `n` is odd, $C$-algebraicity and $L$-algebraicity coincide directly without twisting. -/
theorem isCohomAlg_iff_isLanglandsAlg_of_odd {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hodd : Odd n) (v : Fin n → K) :
    IsCohomAlg v ↔ IsLanglandsAlg v := by
  have hn : 1 ≤ n := by
    rcases hodd with ⟨k, rfl⟩
    omega
  obtain ⟨m, hm⟩ := (tateHalfShift_eq_int_iff_odd K hn).mpr hodd
  constructor
  · intro hv j
    obtain ⟨a, ha⟩ := hv j
    refine ⟨a + m, ?_⟩
    rw [ha, hm]
    push_cast
    ring
  · intro hv j
    obtain ⟨a, ha⟩ := hv j
    refine ⟨a - m, ?_⟩
    rw [ha, hm]
    push_cast
    ring
/-- When `n ≥ 1` is even, $C$-algebraicity and $L$-algebraicity are strictly disjoint. -/
theorem disjoint_cohomAlg_langlandsAlg_of_even {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (he : Even n) (v : Fin n → K) :
    ¬ (IsCohomAlg v ∧ IsLanglandsAlg v) := by
  rintro ⟨hc, hl⟩
  let j0 : Fin n := ⟨0, by omega⟩
  obtain ⟨a, ha⟩ := hc j0
  obtain ⟨b, hb⟩ := hl j0
  apply not_exists_int_tateHalfShift_of_even K hn he
  refine ⟨b - a, ?_⟩
  push_cast
  linear_combination hb - ha
/-- Unitary half-integral CM Hecke character infinity-type `(m + 1/2, -m - 1/2)` at a pair of
conjugate complex embeddings `(τ, c ∘ τ)` of a CM field (Buzzard–Gee Section 5). -/
noncomputable def cmHalfPair (K : Type*) [Field K] [CharZero K] (m : ℤ) : K × K :=
  ((m : K) + tateHalfShift K 2, -(m : K) - tateHalfShift K 2)
/-- Predicate characterizing unitary half-integral CM Hecke character exponent pairs `(u, v)`:
the purity weight `u + v` vanishes while `u` lies in `ℤ + δ₂`. -/
def IsUnitaryHalf {K : Type*} [Field K] [CharZero K] (uv : K × K) : Prop :=
  uv.1 + uv.2 = 0 ∧ ∃ m : ℤ, uv.1 = (m : K) + tateHalfShift K 2
/-- Every `cmHalfPair K m` satisfies `IsUnitaryHalf`. -/
theorem isUnitaryHalf_cmHalfPair (K : Type*) [Field K] [CharZero K] (m : ℤ) :
    IsUnitaryHalf (cmHalfPair K m) := by
  refine ⟨?_, m, rfl⟩
  rw [cmHalfPair]
  ring
/-- Standalone closed positive producer for `IsUnitaryHalf` over `ℚ` at `m = 0`. -/
theorem isUnitaryHalf_cmHalfPair_zero : IsUnitaryHalf (cmHalfPair ℚ 0) :=
  isUnitaryHalf_cmHalfPair ℚ 0

private theorem inv_two_add_inv_two (K : Type*) [Field K] [CharZero K] :
    (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  have h2 : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  linear_combination 2 * h2
/-- Difference of conjugate exponents in `cmHalfPair K m` is the odd integer `2 m + 1`. -/
theorem cmHalfPair_sub_eq_odd (K : Type*) [Field K] [CharZero K] (m : ℤ) :
    (cmHalfPair K m).1 - (cmHalfPair K m).2 = ((2 * m + 1 : ℤ) : K) := by
  rw [cmHalfPair, tateHalfShift_two]
  have hhalf := inv_two_add_inv_two K
  push_cast
  linear_combination hhalf
/-- Coordinatewise twist of an archimedean parameter vector `v : Fin n → K` by a scalar character
exponent `u : K`, corresponding to $\Pi \mapsto \Pi \otimes \psi$. -/
def cmCharTwist {K : Type*} [Add K] {n : ℕ} (u : K) (v : Fin n → K) (j : Fin n) : K := v j + u
/-- Coordinate evaluation of `cmCharTwist`. -/
@[scoped simp]
theorem cmCharTwist_apply {K : Type*} [Add K] {n : ℕ} (u : K) (v : Fin n → K) (j : Fin n) :
    cmCharTwist u v j = v j + u := rfl
/-- **Even-Rank CM Parity Absorption (Buzzard–Gee Section 5)**: when `n ≥ 1` is even, twisting any
$C$-algebraic vector `v : Fin n → K` by a unitary half-integral CM exponent pair `uv` produces
$L$-algebraic integer vectors at both conjugate embeddings while keeping `uv.1 + uv.2 = 0`. -/
theorem isLanglandsAlg_cmCharTwist_of_even {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (he : Even n) {v : Fin n → K} (hv : IsCohomAlg v) {uv : K × K}
    (huv : IsUnitaryHalf uv) :
    IsLanglandsAlg (cmCharTwist uv.1 v) ∧ IsLanglandsAlg (cmCharTwist uv.2 v) := by
  obtain ⟨d, hd⟩ := exists_half_add_tateHalfShift_of_even K hn he
  obtain ⟨hsum, m, hm⟩ := huv
  rw [tateHalfShift_two] at hm
  have hhalf := inv_two_add_inv_two K
  have huv2 : uv.2 = -(m : K) - (2 : K)⁻¹ := by linear_combination hsum - hm
  constructor
  · intro j
    obtain ⟨a, ha⟩ := hv j
    refine ⟨a + d + m + 1, ?_⟩
    rw [cmCharTwist_apply, ha, hd, hm]
    push_cast
    linear_combination hhalf
  · intro j
    obtain ⟨a, ha⟩ := hv j
    refine ⟨a + d - m, ?_⟩
    rw [cmCharTwist_apply, ha, hd, huv2]
    push_cast
    ring
/-- Unitary purity weight `0` is preserved across conjugate embeddings under `cmCharTwist`. -/
theorem cmCharTwist_unitary_sum_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (v w : Fin n → K) {uv : K × K} (huv : IsUnitaryHalf uv)
    (hvw : ∀ j : Fin n, v j + w (Fin.rev j) = 0) (j : Fin n) :
    cmCharTwist uv.1 v j + cmCharTwist uv.2 w (Fin.rev j) = 0 := by
  rw [cmCharTwist_apply, cmCharTwist_apply]
  linear_combination hvw j + huv.1

/-! ### Section 2: Dominant Cohomological Weights and Regular Hodge–Tate Bijection -/

/-- A cohomological highest-weight tuple `a : Fin n → ℤ` is **dominant** (Clozel Definition 1.8 /
3.12) if it is non-increasing: $a_0 \ge a_1 \ge \dots \ge a_{n - 1}$. -/
def IsDominantCohom {n : ℕ} (a : Fin n → ℤ) : Prop := Antitone a
/-- Domain-safe cast identity for `j : Fin n`: since `j.1 < n` implies `j.1 + 1 ≤ n`, natural
subtraction `n - 1 - j.1` never underflows and casts to `(n : ℤ) - 1 - j.1`. -/
theorem nat_sub_cast_fin {n : ℕ} (j : Fin n) :
    ((n - 1 - j.1 : ℕ) : ℤ) = (n : ℤ) - 1 - (j.1 : ℤ) := by
  have hj : j.1 < n := j.2
  omega
/-- Clozel's cohomological-to-Hodge–Tate map `h_j = a_j + (n - 1 - j)` sending an algebraic
coefficient weight `a : Fin n → ℤ` to its `n` motivic / Galois Hodge–Tate numbers. -/
def hodgeTateMap {n : ℕ} (a : Fin n → ℤ) (j : Fin n) : ℤ := a j + ((n - 1 - j.1 : ℕ) : ℤ)
/-- Inverse Hodge–Tate-to-cohomological map `a_j = h_j - (n - 1 - j)`. -/
def cohomFromHodge {n : ℕ} (h : Fin n → ℤ) (j : Fin n) : ℤ := h j - ((n - 1 - j.1 : ℕ) : ℤ)
/-- Integer linear formula `hodgeTateMap a j = a j + (n : ℤ) - 1 - j.1`. -/
theorem hodgeTateMap_eq_int {n : ℕ} (a : Fin n → ℤ) (j : Fin n) :
    hodgeTateMap a j = a j + (n : ℤ) - 1 - (j.1 : ℤ) := by
  rw [hodgeTateMap, nat_sub_cast_fin]
  ring
/-- Left inverse identity `cohomFromHodge (hodgeTateMap a) = a`. -/
@[scoped simp] theorem cohomFromHodge_hodgeTateMap {n : ℕ} (a : Fin n → ℤ) :
    cohomFromHodge (hodgeTateMap a) = a := by
  ext j
  rw [cohomFromHodge, hodgeTateMap]
  ring
/-- Right inverse identity `hodgeTateMap (cohomFromHodge h) = h`. -/
@[scoped simp] theorem hodgeTateMap_cohomFromHodge {n : ℕ} (h : Fin n → ℤ) :
    hodgeTateMap (cohomFromHodge h) = h := by
  ext j
  rw [hodgeTateMap, cohomFromHodge]
  ring
/-- Equivalence `(Fin n → ℤ) ≃ (Fin n → ℤ)` between cohomological weight tuples and Hodge–Tate
weight tuples. -/
def hodgeTateEquiv (n : ℕ) : (Fin n → ℤ) ≃ (Fin n → ℤ) where
  toFun := hodgeTateMap
  invFun := cohomFromHodge
  left_inv := cohomFromHodge_hodgeTateMap
  right_inv := hodgeTateMap_cohomFromHodge
/-- Evaluation of `hodgeTateEquiv` and its inverse. -/
theorem hodgeTateEquiv_apply_and_symm {n : ℕ} (a h : Fin n → ℤ) :
    hodgeTateEquiv n a = hodgeTateMap a ∧ (hodgeTateEquiv n).symm h = cohomFromHodge h := ⟨rfl, rfl⟩
/-- Archimedean Harish-Chandra parameter `v_j = (a_j - j) + δ_n` of a cohomological weight `a`
in a characteristic-zero field `K` (Clozel Definition 3.12; Buzzard–Gee Section 2.4). -/
noncomputable def harishChandraVec (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (a : Fin n → ℤ) (j : Fin n) : K := ((a j - (j.1 : ℤ) : ℤ) : K) + tateHalfShift K n
/-- Every archimedean Harish-Chandra vector `harishChandraVec K a` is $C$-algebraic. -/
theorem isCohomAlg_harishChandraVec (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (a : Fin n → ℤ) :
    IsCohomAlg (harishChandraVec K a) :=
  fun j ↦ ⟨a j - (j.1 : ℤ), rfl⟩
/-- Adding `tateHalfShift K n` via `(tateShiftEquiv K n).symm` converts `harishChandraVec K a`
into the cast Hodge–Tate tuple `j ↦ (hodgeTateMap a j : K)` via `2 * δ_n = n - 1`. -/
theorem symm_tateShift_harishChandraVec (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (a : Fin n → ℤ) (j : Fin n) :
    (tateShiftEquiv K n).symm (harishChandraVec K a) j = (hodgeTateMap a j : K) := by
  rw [tateShiftEquiv_symm_apply, harishChandraVec, hodgeTateMap_eq_int]
  have h2 := two_mul_tateHalfShift K n
  push_cast
  linear_combination h2

private theorem antitone_adj_of_strictAnti {n : ℕ} {a : Fin n → ℤ}
    (hh : StrictAnti (hodgeTateMap a)) (k : ℕ) (hk : k + 1 < n) :
    a ⟨k + 1, hk⟩ ≤ a ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  have hlt : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) < ⟨k + 1, hk⟩ := by
    change k < k + 1
    omega
  have hmap := hh hlt
  rw [hodgeTateMap_eq_int, hodgeTateMap_eq_int] at hmap
  change a ⟨k + 1, hk⟩ + (n : ℤ) - 1 - ((k + 1 : ℕ) : ℤ) <
    a ⟨k, Nat.lt_of_succ_lt hk⟩ + (n : ℤ) - 1 - (k : ℤ) at hmap
  omega

private theorem antitone_dist_of_strictAnti {n : ℕ} {a : Fin n → ℤ}
    (hh : StrictAnti (hodgeTateMap a)) (d : ℕ) :
    ∀ k : ℕ, ∀ hkd : k + d < n, a ⟨k + d, hkd⟩ ≤ a ⟨k, by omega⟩ := by
  induction d with
  | zero =>
    intro k hkd
    simp
  | succ d ih =>
    intro k hkd
    have hstep := antitone_adj_of_strictAnti hh (k + d) (by omega)
    have hih := ih k (by omega)
    have heq : (⟨(k + d) + 1, by omega⟩ : Fin n) = ⟨k + (d + 1), hkd⟩ := by
      apply Fin.ext
      dsimp
      omega
    rw [heq] at hstep
    exact le_trans hstep hih
/-- **Clozel's Regularity Criterion (Definition 3.12)**: a cohomological weight tuple
`a : Fin n → ℤ` is dominant (`a_0 ≥ a_1 ≥ ⋯ ≥ a_{n-1}`) if and only if its Hodge–Tate tuple
`hodgeTateMap a` is strictly decreasing (`h_0 > h_1 > ⋯ > h_{n-1}`). -/
theorem isDominantCohom_iff_strictAnti {n : ℕ} (a : Fin n → ℤ) :
    IsDominantCohom a ↔ StrictAnti (hodgeTateMap a) := by
  constructor
  · intro ha i j hij
    have haij : a j ≤ a i := ha (le_of_lt hij)
    have hlt : i.1 < j.1 := hij
    rw [hodgeTateMap_eq_int, hodgeTateMap_eq_int]
    omega
  · intro hh i j hij
    have hle : i.1 ≤ j.1 := hij
    have hdist := antitone_dist_of_strictAnti hh (j.1 - i.1) i.1 (by omega)
    have hj : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin n) = j := by
      apply Fin.ext
      dsimp
      omega
    rw [hj] at hdist
    exact hdist
/-- Every dominant cohomological weight produces pairwise distinct (regular) Hodge–Tate weights. -/
theorem injective_hodgeTateMap_of_dominant {n : ℕ} {a : Fin n → ℤ} (ha : IsDominantCohom a) :
    Function.Injective (hodgeTateMap a) := ((isDominantCohom_iff_strictAnti a).mp ha).injective
/-- For any dominant cohomological weight `a : Fin n → ℤ`, the set of Hodge–Tate weights has full
cardinality `n`. -/
theorem card_image_hodgeTateMap {n : ℕ} {a : Fin n → ℤ} (ha : IsDominantCohom a) :
    (Finset.univ.image (hodgeTateMap a)).card = n := by
  rw [Finset.card_image_of_injective Finset.univ (injective_hodgeTateMap_of_dominant ha)]
  exact Finset.card_fin n
/-- Determinant Hodge–Tate weight sum formula (Clozel Section 3.4):
`2 * ∑ j, hodgeTateMap a j = 2 * ∑ j, a j + n * (n - 1)`. -/
theorem two_mul_sum_hodgeTateMap {n : ℕ} (a : Fin n → ℤ) : 2 * (∑ j : Fin n, hodgeTateMap a j) =
      2 * (∑ j : Fin n, a j) + (n : ℤ) * ((n : ℤ) - 1) := by
  have hrev :
      (∑ j : Fin n, ((n - 1 - (Fin.rev j).1 : ℕ) : ℤ)) =
        ∑ j : Fin n, ((n - 1 - j.1 : ℕ) : ℤ) :=
    Equiv.sum_comp Fin.revPerm (fun j : Fin n ↦ ((n - 1 - j.1 : ℕ) : ℤ))
  have hweyl : 2 * (∑ j : Fin n, ((n - 1 - j.1 : ℕ) : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
    calc
      2 * (∑ j : Fin n, ((n - 1 - j.1 : ℕ) : ℤ)) =
          ∑ j : Fin n, (((n - 1 - j.1 : ℕ) : ℤ) + ((n - 1 - (Fin.rev j).1 : ℕ) : ℤ)) := by
        rw [Finset.sum_add_distrib, hrev, two_mul]
      _ = ∑ _ : Fin n, ((n : ℤ) - 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : j.1 < n := j.2
        rw [Fin.val_rev]
        omega
      _ = (n : ℤ) * ((n : ℤ) - 1) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc
    2 * (∑ j : Fin n, hodgeTateMap a j) =
        2 * ((∑ j : Fin n, a j) + ∑ j : Fin n, ((n - 1 - j.1 : ℕ) : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      rfl
    _ = 2 * (∑ j : Fin n, a j) + (n : ℤ) * ((n : ℤ) - 1) := by linarith
/-- Exact difference identity separating `a_i - a_j` and the regular Weyl shift `j - i`. -/
theorem hodgeTateMap_sub_eq {n : ℕ} (a : Fin n → ℤ) {i j : Fin n} (hij : i ≤ j) :
    hodgeTateMap a i - hodgeTateMap a j = (a i - a j) + ((j.1 - i.1 : ℕ) : ℤ) := by
  have hle : i.1 ≤ j.1 := hij
  rw [hodgeTateMap_eq_int, hodgeTateMap_eq_int]
  omega
/-- Minimum gap bound for dominant cohomological weights: for `i ≤ j`, `j - i ≤ h_i - h_j`. -/
theorem gap_le_hodgeTateMap_sub {n : ℕ} {a : Fin n → ℤ} (ha : IsDominantCohom a)
    {i j : Fin n} (hij : i ≤ j) :
    ((j.1 - i.1 : ℕ) : ℤ) ≤ hodgeTateMap a i - hodgeTateMap a j := by
  rw [hodgeTateMap_sub_eq a hij]
  have haij : a j ≤ a i := ha hij
  omega
/-- Strict positive gap `1 ≤ h_i - h_j` for distinct ordered indices `i < j` under dominance. -/
theorem one_le_hodgeTateMap_gap {n : ℕ} {a : Fin n → ℤ} (ha : IsDominantCohom a)
    {i j : Fin n} (hij : i < j) :
    1 ≤ hodgeTateMap a i - hodgeTateMap a j := by
  have hgap := gap_le_hodgeTateMap_sub ha (le_of_lt hij)
  have hlt : i.1 < j.1 := hij
  omega
/-- Extremal window for dominant cohomological weights when `1 ≤ n`: every Hodge–Tate weight `h_j`
lies between `a_{n - 1}` and `a_0 + (n - 1)`. -/
theorem hodgeTateMap_mem_extremal_range {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℤ}
    (ha : IsDominantCohom a) (j : Fin n) :
    a ⟨n - 1, by omega⟩ ≤ hodgeTateMap a j ∧
      hodgeTateMap a j ≤ a ⟨0, by omega⟩ + ((n : ℤ) - 1) := by
  have hj : j.1 < n := j.2
  have hle_last : j ≤ (⟨n - 1, by omega⟩ : Fin n) := Fin.mk_le_mk.mpr (by omega)
  have hzero_le : (⟨0, by omega⟩ : Fin n) ≤ j := Fin.mk_le_mk.mpr (by omega)
  have h1 := ha hle_last
  have h2 := ha hzero_le
  rw [hodgeTateMap_eq_int]
  omega
/-- Equality holds in the minimum Hodge–Tate gap bound across all pairs `i ≤ j` if and only if the
cohomological weight `a` is constant (twisted trivial coefficient system). -/
theorem hodgeTateMap_gap_eq_iff_const {n : ℕ} (a : Fin n → ℤ) :
    (∀ i j : Fin n, i ≤ j → hodgeTateMap a i - hodgeTateMap a j = ((j.1 - i.1 : ℕ) : ℤ)) ↔
      ∀ i j : Fin n, a i = a j := by
  constructor
  · intro hgap i j
    rcases le_total i j with hij | hji
    · have h := hgap i j hij
      rw [hodgeTateMap_sub_eq a hij] at h
      omega
    · have h := hgap j i hji
      rw [hodgeTateMap_sub_eq a hji] at h
      omega
  · intro hconst i j hij
    rw [hodgeTateMap_sub_eq a hij, hconst i j]
    ring
/-- For trivial cohomological weight `a = 0`, the Hodge–Tate set is `{0, 1, ..., n - 1}`. -/
theorem image_hodgeTateMap_zero (n : ℕ) :
    Finset.univ.image (hodgeTateMap (fun _ : Fin n ↦ (0 : ℤ))) =
      (Finset.range n).image (fun k : ℕ ↦ (k : ℤ)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    have hj : j.1 < n := j.2
    refine ⟨n - 1 - j.1, by omega, ?_⟩
    rw [hodgeTateMap]
    ring
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨n - 1 - k, by omega⟩, ?_⟩
    rw [hodgeTateMap]
    change (0 : ℤ) + ((n - 1 - (n - 1 - k) : ℕ) : ℤ) = (k : ℤ)
    omega

/-! ### Section 3: Conjugate Self-Duality and Cyclotomic-$(1 - n)$ Hodge–Tate Pairing -/

/-- Contragredient-conjugate involution on families of cohomological weights indexed by field
embeddings `Emb`, modeling $\Pi^\vee \circ c$ via `-a (conj τ) (Fin.rev j)`. -/
def dualCohom {Emb : Type*} {n : ℕ} (conj : Emb → Emb) (a : Emb → Fin n → ℤ)
    (τ : Emb) (j : Fin n) : ℤ := -a (conj τ) (Fin.rev j)
/-- Pointwise evaluation of `dualCohom`. -/
@[scoped simp]
theorem dualCohom_apply {Emb : Type*} {n : ℕ} (conj : Emb → Emb) (a : Emb → Fin n → ℤ)
    (τ : Emb) (j : Fin n) :
    dualCohom conj a τ j = -a (conj τ) (Fin.rev j) := rfl
/-- `dualCohom` is an involution whenever `conj` is an involution on `Emb`. -/
theorem dualCohom_involutive {Emb : Type*} {n : ℕ} {conj : Emb → Emb}
    (hc : ∀ τ : Emb, conj (conj τ) = τ) (a : Emb → Fin n → ℤ) :
    dualCohom conj (dualCohom conj a) = a := by
  ext τ j
  rw [dualCohom_apply, dualCohom_apply, hc, Fin.rev_rev, neg_neg]
/-- `dualCohom` preserves dominant cohomological weights at every embedding. -/
theorem isDominantCohom_dualCohom {Emb : Type*} {n : ℕ} (conj : Emb → Emb)
    {a : Emb → Fin n → ℤ} (ha : ∀ τ : Emb, IsDominantCohom (a τ)) (τ : Emb) :
    IsDominantCohom (dualCohom conj a τ) := by
  intro i j hij
  rw [dualCohom_apply, dualCohom_apply]
  have hdom : a (conj τ) (Fin.rev i) ≤ a (conj τ) (Fin.rev j) :=
    ha (conj τ) (Fin.rev_le_rev.mpr hij)
  omega
/-- Conjugate self-duality predicate on cohomological weights (`Π^c ≃ Π^∨`, Clozel Section 1.2):
`conj` is an involution and `a (conj τ) j = -a τ (Fin.rev j)` for all `τ` and `j`. -/
def IsDualCohom {Emb : Type*} {n : ℕ} (conj : Emb → Emb) (a : Emb → Fin n → ℤ) : Prop :=
  (∀ τ : Emb, conj (conj τ) = τ) ∧ ∀ τ : Emb, ∀ j : Fin n, a (conj τ) j = -a τ (Fin.rev j)
/-- Cyclotomic-$(1 - n)$ conjugate self-duality predicate on Hodge–Tate weights
(`ρ^c ≃ ρ^∨ ⊗ ε_ℓ^{1 - n}`, Clozel Theorem 3.13 / Buzzard–Gee Section 2): `conj` is an involution
and `h (conj τ) j + h τ (Fin.rev j) = n - 1` for all `τ` and `j`. -/
def IsCyclotomicHodge {Emb : Type*} {n : ℕ} (conj : Emb → Emb) (h : Emb → Fin n → ℤ) : Prop :=
  (∀ τ : Emb, conj (conj τ) = τ) ∧
    ∀ τ : Emb, ∀ j : Fin n, h (conj τ) j + h τ (Fin.rev j) = (n : ℤ) - 1
/-- Fixed-point characterization of `IsDualCohom` in terms of `dualCohom`. -/
theorem isDualCohom_iff_fixed {Emb : Type*} {n : ℕ} (conj : Emb → Emb)
    (a : Emb → Fin n → ℤ) :
    IsDualCohom conj a ↔ (∀ τ : Emb, conj (conj τ) = τ) ∧ dualCohom conj a = a := by
  constructor
  · rintro ⟨hc, ha⟩
    refine ⟨hc, ?_⟩
    ext τ j
    have h1 := ha (conj τ) j
    rw [dualCohom_apply, hc] at *
    omega
  · rintro ⟨hc, hfix⟩
    refine ⟨hc, fun τ j ↦ ?_⟩
    have h1 := congr_fun (congr_fun hfix (conj τ)) j
    rw [dualCohom_apply, hc] at h1
    omega
/-- Reversed-index Weyl sum identity on `Fin n`: `(n - 1 - j) + (n - 1 - rev j) = n - 1`. -/
theorem weyl_shift_add_rev {n : ℕ} (j : Fin n) :
    ((n - 1 - j.1 : ℕ) : ℤ) + ((n - 1 - (Fin.rev j).1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
  have hj : j.1 < n := j.2
  rw [Fin.val_rev]
  omega
/-- Intertwining formula between `hodgeTateMap` and `dualCohom`: contragredient-conjugation on
cohomological weights corresponds to `(n - 1) - h_{c τ, rev j}` on Hodge–Tate weights. -/
theorem hodgeTateMap_dualCohom {Emb : Type*} {n : ℕ} (conj : Emb → Emb)
    (a : Emb → Fin n → ℤ) (τ : Emb) (j : Fin n) :
    hodgeTateMap (dualCohom conj a τ) j =
      (n : ℤ) - 1 - hodgeTateMap (a (conj τ)) (Fin.rev j) := by
  rw [hodgeTateMap, hodgeTateMap, dualCohom_apply]
  linarith [weyl_shift_add_rev j]
/-- **Clozel–Buzzard–Gee Conjugate Self-Duality Equivalence**: a family of cohomological weights
`a` satisfies `IsDualCohom conj a` (`Π^c ≃ Π^∨`) if and only if its Hodge–Tate family
`fun τ ↦ hodgeTateMap (a τ)` satisfies `IsCyclotomicHodge` (`ρ^c ≃ ρ^∨ ⊗ ε_ℓ^{1 - n}`). -/
theorem isDualCohom_iff_cyclotomicHodge {Emb : Type*} {n : ℕ} (conj : Emb → Emb)
    (a : Emb → Fin n → ℤ) :
    IsDualCohom conj a ↔ IsCyclotomicHodge conj (fun τ ↦ hodgeTateMap (a τ)) := by
  constructor
  · rintro ⟨hc, ha⟩
    refine ⟨hc, fun τ j ↦ ?_⟩
    dsimp only
    rw [hodgeTateMap, hodgeTateMap, ha τ j]
    linarith [weyl_shift_add_rev j]
  · rintro ⟨hc, hh⟩
    refine ⟨hc, fun τ j ↦ ?_⟩
    have hsum := hh τ j
    dsimp only at hsum
    rw [hodgeTateMap, hodgeTateMap] at hsum
    linarith [weyl_shift_add_rev j]
/-- Archimedean Harish-Chandra skew-pairing characterization of `IsDualCohom`: in the
$C$-algebraic normalization `harishChandraVec K`, conjugate self-duality holds if and only if
`v_{c τ, j} + v_{τ, rev j} = 0` (purity weight `0`, before the `2 * δ_n = n - 1` Tate shift). -/
theorem isDualCohom_iff_harishChandra_zero (K : Type*) [Field K] [CharZero K]
    {Emb : Type*} {n : ℕ} (conj : Emb → Emb) (a : Emb → Fin n → ℤ) :
    IsDualCohom conj a ↔
      (∀ τ : Emb, conj (conj τ) = τ) ∧
        ∀ τ : Emb, ∀ j : Fin n,
          harishChandraVec K (a (conj τ)) j + harishChandraVec K (a τ) (Fin.rev j) = 0 := by
  rw [isDualCohom_iff_cyclotomicHodge, IsCyclotomicHodge]
  refine and_congr_right fun _ ↦ forall₂_congr fun τ j ↦ ?_
  have hs1 := symm_tateShift_harishChandraVec K (a (conj τ)) j
  have hs2 := symm_tateShift_harishChandraVec K (a τ) (Fin.rev j)
  rw [tateShiftEquiv_symm_apply] at hs1 hs2
  have h2 := two_mul_tateHalfShift K n
  constructor
  · intro hh
    have hcast : ((hodgeTateMap (a (conj τ)) j + hodgeTateMap (a τ) (Fin.rev j) : ℤ) : K) =
        (((n : ℤ) - 1 : ℤ) : K) := by rw [hh]
    push_cast at hcast
    linear_combination hs1 + hs2 - h2 + hcast
  · intro h0
    have hcast : ((hodgeTateMap (a (conj τ)) j + hodgeTateMap (a τ) (Fin.rev j) : ℤ) : K) =
        (((n : ℤ) - 1 : ℤ) : K) := by
      push_cast
      linear_combination -hs1 - hs2 + h0 + h2
    exact Int.cast_injective hcast
/-- Under `IsDualCohom conj a`, the conjugate-paired sum of cohomological weights vanishes at every
embedding `τ` (reflecting $C$-algebraic purity weight `0` on central/determinant characters). -/
theorem sum_cohom_pair_eq_zero {Emb : Type*} {n : ℕ} {conj : Emb → Emb}
    {a : Emb → Fin n → ℤ} (hd : IsDualCohom conj a) (τ : Emb) :
    ∑ j : Fin n, (a (conj τ) j + a τ j) = 0 := by
  have hrev : (∑ j : Fin n, a τ (Fin.rev j)) = ∑ j : Fin n, a τ j :=
    Equiv.sum_comp Fin.revPerm (a τ)
  have hcongr : (∑ j : Fin n, a (conj τ) j) = ∑ j : Fin n, -a τ (Fin.rev j) :=
    Finset.sum_congr rfl fun j _ ↦ hd.2 τ j
  rw [Finset.sum_add_distrib, hcongr, Finset.sum_neg_distrib, hrev, neg_add_cancel]
/-- At any self-conjugate embedding `conj τ = τ`, `IsDualCohom` forces `∑ j, a τ j = 0`. -/
theorem sum_cohom_self_eq_zero {Emb : Type*} {n : ℕ} {conj : Emb → Emb}
    {a : Emb → Fin n → ℤ} (hd : IsDualCohom conj a) {τ : Emb} (hτ : conj τ = τ) :
    ∑ j : Fin n, a τ j = 0 := by
  have hpair := sum_cohom_pair_eq_zero hd τ
  rw [hτ, Finset.sum_add_distrib] at hpair
  omega
/-- Under `IsCyclotomicHodge conj h`, the conjugate-paired sum of all `n` Hodge–Tate weights at
`(conj τ, τ)` equals `n * (n - 1)`. -/
theorem sum_hodge_pair_eq {Emb : Type*} {n : ℕ} {conj : Emb → Emb}
    {h : Emb → Fin n → ℤ} (hh : IsCyclotomicHodge conj h) (τ : Emb) :
    ∑ j : Fin n, (h (conj τ) j + h τ j) = (n : ℤ) * ((n : ℤ) - 1) := by
  have hrev : (∑ j : Fin n, h τ j) = ∑ j : Fin n, h τ (Fin.rev j) :=
    (Equiv.sum_comp Fin.revPerm (h τ)).symm
  calc
    ∑ j : Fin n, (h (conj τ) j + h τ j) =
        ∑ j : Fin n, (h (conj τ) j + h τ (Fin.rev j)) := by
      rw [Finset.sum_add_distrib, hrev, ← Finset.sum_add_distrib]
    _ = ∑ _ : Fin n, ((n : ℤ) - 1) := Finset.sum_congr rfl fun j _ ↦ hh.2 τ j
    _ = (n : ℤ) * ((n : ℤ) - 1) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
/-- At any self-conjugate embedding `conj τ = τ`, `IsCyclotomicHodge` yields the determinant
Hodge–Tate weight `2 * ∑ j, h τ j = n * (n - 1)`. -/
theorem two_mul_sum_hodge_self {Emb : Type*} {n : ℕ} {conj : Emb → Emb}
    {h : Emb → Fin n → ℤ} (hh : IsCyclotomicHodge conj h) {τ : Emb} (hτ : conj τ = τ) :
    2 * (∑ j : Fin n, h τ j) = (n : ℤ) * ((n : ℤ) - 1) := by
  have hpair := sum_hodge_pair_eq hh τ
  rw [hτ, Finset.sum_add_distrib] at hpair
  linarith

/-! ### Section 4: Unramified Satake Matrices, Hecke Polynomials, and Weil Scaling -/

/-- $L$-normalized Satake / Frobenius matrix `S_L = q_w^{(n - 1) / 2} • S_C`, written in terms of
`qHalf = q_w^{1 / 2} ∈ K`. -/
def satakeLMatrix {K : Type*} [CommRing K] {n : ℕ} (qHalf : K)
    (S : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K := (qHalf ^ (n - 1)) • S
/-- Inverse $L$-to-$C$ Satake rescaling `((qHalf⁻¹ : Kˣ) ^ (n - 1)) • T` for `qHalf : Kˣ`. -/
def satakeCMatrix {K : Type*} [CommRing K] {n : ℕ} (qHalf : Kˣ)
    (T : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (((qHalf⁻¹ : Kˣ) : K) ^ (n - 1)) • T
/-- Matrix entry evaluation of `satakeLMatrix`. -/
@[scoped simp] theorem satakeLMatrix_apply {K : Type*} [CommRing K] {n : ℕ} (qHalf : K)
    (S : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    satakeLMatrix qHalf S i j = qHalf ^ (n - 1) * S i j := rfl
/-- Matrix entry evaluation of `satakeCMatrix`. -/
@[scoped simp] theorem satakeCMatrix_apply {K : Type*} [CommRing K] {n : ℕ} (qHalf : Kˣ)
    (T : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    satakeCMatrix qHalf T i j = ((qHalf⁻¹ : Kˣ) : K) ^ (n - 1) * T i j := rfl
/-- Left inverse `satakeCMatrix qHalf (satakeLMatrix (qHalf : K) S) = S` for `qHalf : Kˣ`. -/
theorem satakeCMatrix_satakeLMatrix {K : Type*} [CommRing K] {n : ℕ} (qHalf : Kˣ)
    (S : Matrix (Fin n) (Fin n) K) :
    satakeCMatrix qHalf (satakeLMatrix (qHalf : K) S) = S := by
  ext i j
  rw [satakeCMatrix_apply, satakeLMatrix_apply, ← mul_assoc, ← mul_pow, Units.inv_mul,
    one_pow, one_mul]
/-- Right inverse `satakeLMatrix (qHalf : K) (satakeCMatrix qHalf T) = T` for `qHalf : Kˣ`. -/
theorem satakeLMatrix_satakeCMatrix {K : Type*} [CommRing K] {n : ℕ} (qHalf : Kˣ)
    (T : Matrix (Fin n) (Fin n) K) :
    satakeLMatrix (qHalf : K) (satakeCMatrix qHalf T) = T := by
  ext i j
  rw [satakeLMatrix_apply, satakeCMatrix_apply, ← mul_assoc, ← mul_pow, Units.mul_inv,
    one_pow, one_mul]
/-- Trace scaling: `trace (satakeLMatrix qHalf S) = qHalf ^ (n - 1) * trace S`. -/
theorem trace_satakeLMatrix {K : Type*} [CommRing K] {n : ℕ} (qHalf : K)
    (S : Matrix (Fin n) (Fin n) K) :
    Matrix.trace (satakeLMatrix qHalf S) = qHalf ^ (n - 1) * Matrix.trace S := by
  rw [satakeLMatrix, Matrix.trace_smul, smul_eq_mul]
/-- Determinant scaling: `det (satakeLMatrix qHalf S) = qHalf ^ (n * (n - 1)) * det S`. -/
theorem det_satakeLMatrix {K : Type*} [CommRing K] {n : ℕ} (qHalf : K)
    (S : Matrix (Fin n) (Fin n) K) :
    Matrix.det (satakeLMatrix qHalf S) = qHalf ^ (n * (n - 1)) * Matrix.det S := by
  rw [satakeLMatrix, Matrix.det_smul, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
/-- Unramified degree-`k` base-change compatibility: `(satakeLMatrix qHalf S) ^ k =
satakeLMatrix (qHalf ^ k) (S ^ k)` for every `k : ℕ`. -/
theorem pow_satakeLMatrix {K : Type*} [CommRing K] {n : ℕ} (qHalf : K)
    (S : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (satakeLMatrix qHalf S) ^ k = satakeLMatrix (qHalf ^ k) (S ^ k) := by
  rw [satakeLMatrix, satakeLMatrix, smul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (n - 1) k]
/-- For odd rank `n = 2 k + 1`, `satakeLMatrix qHalf S` depends only on `q = qHalf ^ 2` via
`((qHalf ^ 2) ^ k) • S`. -/
theorem satakeLMatrix_odd_eq_sq_pow {K : Type*} [CommRing K] (k : ℕ) (qHalf : K)
    (S : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) K) :
    satakeLMatrix qHalf S = ((qHalf ^ 2) ^ k) • S := by
  rw [satakeLMatrix, ← pow_mul]
  congr 2
/-- Conjugation equivariance of `satakeLMatrix` under `P : GL (Fin n) K`. -/
theorem satakeLMatrix_conj_units {K : Type*} [CommRing K] {n : ℕ} (qHalf : K)
    (P : GL (Fin n) K) (S : Matrix (Fin n) (Fin n) K) :
    satakeLMatrix qHalf (P.1 * S * (P⁻¹).1) = P.1 * satakeLMatrix qHalf S * (P⁻¹).1 := by
  rw [satakeLMatrix, satakeLMatrix, Matrix.mul_smul, Matrix.smul_mul]
/-- Contragredient inverse scaling: for `qHalf ≠ 0` and nonsingular `S`,
`(satakeLMatrix qHalf S)⁻¹ = (qHalf⁻¹ ^ (n - 1)) • S⁻¹`. -/
theorem inv_satakeLMatrix {K : Type*} [Field K] {n : ℕ} {qHalf : K} (hq : qHalf ≠ 0)
    {S : Matrix (Fin n) (Fin n) K} (hS : IsUnit S.det) :
    (satakeLMatrix qHalf S)⁻¹ = (qHalf⁻¹ ^ (n - 1)) • S⁻¹ := by
  have hL : (satakeLMatrix qHalf S) * ((qHalf⁻¹ ^ (n - 1)) • S⁻¹) = 1 := by
    rw [satakeLMatrix, smul_mul_smul_comm, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_smul,
      Matrix.mul_nonsing_inv S hS]
  have hdetL : IsUnit (satakeLMatrix qHalf S).det := by
    rw [det_satakeLMatrix]
    exact ((IsUnit.mk0 qHalf hq).pow (n * (n - 1))).mul hS
  calc
    (satakeLMatrix qHalf S)⁻¹ =
        ((satakeLMatrix qHalf S)⁻¹ * (satakeLMatrix qHalf S)) * ((qHalf⁻¹ ^ (n - 1)) • S⁻¹) := by
      rw [Matrix.mul_assoc, hL, Matrix.mul_one]
    _ = (qHalf⁻¹ ^ (n - 1)) • S⁻¹ := by
      rw [Matrix.nonsing_inv_mul _ hdetL, Matrix.one_mul]
/-- Cyclotomic-$(1 - n)$ contragredient Satake relation: for `1 ≤ n`, `qHalf ≠ 0`, and nonsingular
`S`, `satakeLMatrix qHalf S⁻¹ = ((qHalf ^ 2) ^ (n - 1)) • (satakeLMatrix qHalf S)⁻¹`, matching the
geometric Frobenius eigenvalue $q_w^{n - 1}$ on $\varepsilon_\ell^{1 - n}$. -/
theorem satakeLMatrix_inv_eq_cyclotomic {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {qHalf : K} (hq : qHalf ≠ 0) {S : Matrix (Fin n) (Fin n) K} (hS : IsUnit S.det) :
    (n - 1) + 1 = n ∧
      satakeLMatrix qHalf S⁻¹ = ((qHalf ^ 2) ^ (n - 1)) • (satakeLMatrix qHalf S)⁻¹ := by
  refine ⟨by omega, ?_⟩
  rw [inv_satakeLMatrix hq hS, satakeLMatrix, smul_smul, ← mul_pow, sq, mul_assoc,
    mul_inv_cancel₀ hq, mul_one]
/-- Unramified local Hecke polynomial $P_S(X) = \det(I_n - X S) \in K[X]$. -/
noncomputable def heckePoly {K : Type*} [CommRing K] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K) : Polynomial K :=
  Matrix.det ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
    (Polynomial.X : Polynomial K) • S.map Polynomial.C)
/-- Pointwise evaluation `Polynomial.eval x (heckePoly S) = det (1 - x • S)`. -/
theorem eval_heckePoly {K : Type*} [CommRing K] {n : ℕ} (S : Matrix (Fin n) (Fin n) K)
    (x : K) :
    Polynomial.eval x (heckePoly S) = Matrix.det (1 - x • S) := by
  rw [heckePoly]
  change Polynomial.evalRingHom x
    (Matrix.det ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
      (Polynomial.X : Polynomial K) • S.map Polynomial.C)) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Polynomial.coe_evalRingHom, Polynomial.eval_sub, smul_eq_mul,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  split_ifs with hij
  · simp
  · simp
/-- Constant term normalization `Polynomial.eval 0 (heckePoly S) = 1`. -/
@[scoped simp]
theorem eval_zero_heckePoly {K : Type*} [CommRing K] {n : ℕ} (S : Matrix (Fin n) (Fin n) K) :
    Polynomial.eval 0 (heckePoly S) = 1 := by
  rw [eval_heckePoly]
  simp
/-- Reciprocal relation between `heckePoly S` and `S.charpoly`: for `x ≠ 0` in `K`,
`eval x (heckePoly S) = x ^ n * eval x⁻¹ S.charpoly`. -/
theorem eval_heckePoly_eq_charpoly {K : Type*} [Field K] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K) {x : K} (hx : x ≠ 0) :
    Polynomial.eval x (heckePoly S) = x ^ n * Polynomial.eval x⁻¹ S.charpoly := by
  rw [eval_heckePoly, Matrix.charpoly]
  change Matrix.det (1 - x • S) =
    x ^ n * Polynomial.evalRingHom x⁻¹ (Matrix.det (Matrix.charmatrix S))
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hmat :
      (1 - x • S) = x • (Matrix.charmatrix S).map (Polynomial.evalRingHom x⁻¹) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply,
      smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C]
    split_ifs with hij
    · rw [Polynomial.eval_X, mul_sub, mul_inv_cancel₀ hx]
    · rw [Polynomial.eval_zero, zero_sub, zero_sub, mul_neg]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
/-- **Hecke Polynomial Shift Law**: `heckePoly (satakeLMatrix qHalf S)` equals `(heckePoly S)`
composed with `qHalf ^ (n - 1) * X`, expressing $L_w(s, \Pi_w \otimes |\det|^{(1 - n)/2}) =
L_w(s - \frac{n - 1}{2}, \Pi_w)$ in `Polynomial K`. -/
theorem heckePoly_satakeLMatrix {K : Type*} [CommRing K] {n : ℕ} (qHalf : K)
    (S : Matrix (Fin n) (Fin n) K) :
    heckePoly (satakeLMatrix qHalf S) =
      (heckePoly S).comp (Polynomial.C (qHalf ^ (n - 1)) * Polynomial.X) := by
  rw [heckePoly, heckePoly, Polynomial.comp]
  let φ : Polynomial K →+* Polynomial K :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (qHalf ^ (n - 1)) * Polynomial.X)
  change Matrix.det _ = φ (Matrix.det ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
    (Polynomial.X : Polynomial K) • S.map Polynomial.C))
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, satakeLMatrix_apply, smul_eq_mul, φ, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Polynomial.C_mul]
  split_ifs with hij
  · rw [Polynomial.eval₂_one, ← mul_assoc, mul_comm Polynomial.X]
  · rw [Polynomial.eval₂_zero, ← mul_assoc, mul_comm Polynomial.X]
/-- Characteristic polynomial root scaling: `(satakeLMatrix qHalf S).charpoly` evaluated at
`qHalf ^ (n - 1) * α` equals `qHalf ^ (n * (n - 1)) * S.charpoly.eval α`. -/
theorem eval_charpoly_satakeLMatrix {K : Type*} [CommRing K] {n : ℕ} (qHalf : K)
    (S : Matrix (Fin n) (Fin n) K) (α : K) :
    Polynomial.eval (qHalf ^ (n - 1) * α) (satakeLMatrix qHalf S).charpoly =
      qHalf ^ (n * (n - 1)) * Polynomial.eval α S.charpoly := by
  rw [Matrix.charpoly, Matrix.charpoly]
  let c : K := qHalf ^ (n - 1)
  change Polynomial.evalRingHom (c * α) (Matrix.det (Matrix.charmatrix (c • S))) =
    qHalf ^ (n * (n - 1)) * Polynomial.evalRingHom α (Matrix.det (Matrix.charmatrix S))
  rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
  have hmat :
      (Matrix.charmatrix (c • S)).map (Polynomial.evalRingHom (c * α)) =
        c • (Matrix.charmatrix S).map (Polynomial.evalRingHom α) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C]
    split_ifs with hij
    · rw [Polynomial.eval_X, Polynomial.eval_X]
      ring
    · rw [Polynomial.eval_zero, Polynomial.eval_zero]
      ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  change c ^ n * _ = _
  rw [← pow_mul, Nat.mul_comm]
/-- Root bijection between Satake eigenvalues `α` of `S` and Frobenius eigenvalues
`qHalf ^ (n - 1) * α` of `satakeLMatrix qHalf S` when `qHalf ≠ 0`. -/
theorem isRoot_charpoly_satakeLMatrix_iff {K : Type*} [Field K] {n : ℕ} {qHalf : K}
    (hq : qHalf ≠ 0) (S : Matrix (Fin n) (Fin n) K) (α : K) :
    Polynomial.IsRoot (satakeLMatrix qHalf S).charpoly (qHalf ^ (n - 1) * α) ↔
      Polynomial.IsRoot S.charpoly α := by
  rw [Polynomial.IsRoot, Polynomial.IsRoot, eval_charpoly_satakeLMatrix]
  exact mul_eq_zero_iff_left (pow_ne_zero _ hq)
/-- Archimedean Weil $q$-number norm predicate of weight `w : ℕ`: `2 ≤ q` and `‖β‖ ^ 2 = q ^ w`. -/
def IsWeilEigenvalue (q : ℕ) (w : ℕ) (β : ℂ) : Prop := 2 ≤ q ∧ ‖β‖ ^ 2 = (q : ℝ) ^ w
/-- **Tempered-to-Weil Purity Shift**: if `2 ≤ q` and `‖α‖ = 1`, then
`β = (√q : ℂ) ^ (n - 1) * α` satisfies `IsWeilEigenvalue q (n - 1) β`. -/
theorem isWeilEigenvalue_of_unit_norm {q n : ℕ} (hq : 2 ≤ q) {α : ℂ} (hα : ‖α‖ = 1) :
    IsWeilEigenvalue q (n - 1) (((Real.sqrt (q : ℝ) : ℂ) ^ (n - 1)) * α) := by
  refine ⟨hq, ?_⟩
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hα, mul_one]
  calc
    (Real.sqrt (q : ℝ) ^ (n - 1)) ^ 2 = (Real.sqrt (q : ℝ) ^ 2) ^ (n - 1) := by ring
    _ = (q : ℝ) ^ (n - 1) := by rw [Real.sq_sqrt (Nat.cast_nonneg q)]
/-- Complex conjugation product form `β * conj β = q ^ (n - 1)` for `‖α‖ = 1`. -/
theorem mul_conj_lSatake_eigenvalue {q n : ℕ} (hq : 2 ≤ q) {α : ℂ} (hα : ‖α‖ = 1) :
    (((Real.sqrt (q : ℝ) : ℂ) ^ (n - 1)) * α) *
        starRingEnd ℂ (((Real.sqrt (q : ℝ) : ℂ) ^ (n - 1)) * α) =
      (q : ℂ) ^ (n - 1) := by
  have hw := (isWeilEigenvalue_of_unit_norm (n := n) hq hα).2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast hw
/-- Every complex eigenvector `v ≠ 0` of a unitary matrix `S` (`S * Sᴴ = 1`) satisfies `‖α‖ = 1`. -/
theorem norm_eigenvalue_eq_one_of_unitary {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hU : S * Sᴴ = 1) {v : Fin n → ℂ} (hv : v ≠ 0) {α : ℂ}
    (heig : S.mulVec v = α • v) :
    ‖α‖ = 1 := by
  have hU' : Sᴴ * S = 1 := mul_eq_one_comm.mp hU
  have hsv : (star v) ᵥ* Sᴴ = star (S.mulVec v) := by
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have hdot : dotProduct (star (S.mulVec v)) (S.mulVec v) = dotProduct (star v) v := by
    rw [← hsv, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
  rw [heig, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc] at hdot
  have hex : ∃ i : Fin n, v i ≠ 0 := by
    by_contra hall
    apply hv
    ext i
    by_contra hi
    exact hall ⟨i, hi⟩
  obtain ⟨i0, hi0⟩ := hex
  have hpos : 0 < ∑ i : Fin n, ‖v i‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi0))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ i0))
  have hv_ne : dotProduct (star v) v ≠ 0 := by
    rw [dotProduct]
    have hsum : (∑ i : Fin n, (star v i) * v i) = ∑ i : Fin n, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum, ← Complex.ofReal_sum]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  have hmul : α * star α = 1 := mul_right_cancel₀ hv_ne (hdot.trans (one_mul _).symm)
  have hsq : ‖α‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← RCLike.star_def]
    exact hmul
  have hn0 : 0 ≤ ‖α‖ := norm_nonneg α
  nlinarith
/-- Combined spectral Ramanujan-to-Weil theorem: any nonzero eigenvector `v` of a unitary Satake
matrix `S` (`S * Sᴴ = 1`) with eigenvalue `α` is an eigenvector of `satakeLMatrix (√q) S` (`2 ≤ q`)
with pure weight-`(n - 1)` Weil $q$-number eigenvalue `(√q) ^ (n - 1) * α`. -/
theorem unitary_eigenvector_lSatake_weil {q n : ℕ} (hq : 2 ≤ q)
    {S : Matrix (Fin n) (Fin n) ℂ} (hU : S * Sᴴ = 1) {v : Fin n → ℂ} (hv : v ≠ 0)
    {α : ℂ} (heig : S.mulVec v = α • v) :
    (satakeLMatrix (Real.sqrt (q : ℝ) : ℂ) S).mulVec v =
        (((Real.sqrt (q : ℝ) : ℂ) ^ (n - 1)) * α) • v ∧
      IsWeilEigenvalue q (n - 1) (((Real.sqrt (q : ℝ) : ℂ) ^ (n - 1)) * α) := by
  refine ⟨?_, isWeilEigenvalue_of_unit_norm hq (norm_eigenvalue_eq_one_of_unitary hU hv heig)⟩
  have hsmul : ∀ (c : ℂ), (c • S).mulVec v = c • S.mulVec v := fun c ↦ by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [satakeLMatrix, hsmul, heig, smul_smul]

/-! ### Section 5: Regular Algebraic CM Cohomological Structures, Ground Producers, and Sharpness -/

/-- Pure-data structure packaging the archimedean and unramified local parameters of a regular
algebraic conjugate-self-dual representation of rank `n` indexed by embeddings `Emb`:
- `conj`: complex conjugation involution on `Emb`;
- `cohomWeight`: family of cohomological highest weights `Emb → Fin n → ℤ`;
- `satakeHalfBase`: complex half-power `q_w^{1/2}` at an unramified split place `w`;
- `satakeMat`: $C$-normalized unramified Satake matrix in `Matrix (Fin n) (Fin n) ℂ`. -/
structure RegularAlgebraicCohom (Emb : Type*) (n : ℕ) where
  /-- Complex conjugation action on the indexing set of field embeddings `Emb`. -/
  conj : Emb → Emb
  /-- Cohomological highest-weight tuple `a_τ ∈ ℤ^n` at each embedding `τ : Emb`. -/
  cohomWeight : Emb → Fin n → ℤ
  /-- Positive real square root `q_w^{1/2}` embedded into `ℂ` at an unramified place `w`. -/
  satakeHalfBase : ℂ
  /-- Tempered $C$-normalized Satake matrix `S_C ∈ M_n(ℂ)` at `w`. -/
  satakeMat : Matrix (Fin n) (Fin n) ℂ
/-- Associated family of motivic / Galois Hodge–Tate weight tuples `h_τ = hodgeTateMap (a_τ)`. -/
def RegularAlgebraicCohom.hodgeWeight {Emb : Type*} {n : ℕ}
    (R : RegularAlgebraicCohom Emb n) (τ : Emb) : Fin n → ℤ := hodgeTateMap (R.cohomWeight τ)
/-- Associated $L$-normalized Frobenius matrix `satakeLMatrix R.satakeHalfBase R.satakeMat`. -/
def RegularAlgebraicCohom.lSatakeMat {Emb : Type*} {n : ℕ}
    (R : RegularAlgebraicCohom Emb n) : Matrix (Fin n) (Fin n) ℂ :=
  satakeLMatrix R.satakeHalfBase R.satakeMat
/-- Four-conjunct coherence predicate exercising every field of `RegularAlgebraicCohom`:
(1) every embedding carries a dominant cohomological weight;
(2) `cohomWeight` is conjugate self-dual under `conj`;
(3) `satakeHalfBase` has real part strictly greater than `1`;
(4) `satakeMat` is unitary (`S * Sᴴ = 1`). -/
def IsCoherentCohom {Emb : Type*} {n : ℕ} (R : RegularAlgebraicCohom Emb n) : Prop :=
  (∀ τ : Emb, IsDominantCohom (R.cohomWeight τ)) ∧
    IsDualCohom R.conj R.cohomWeight ∧
    1 < R.satakeHalfBase.re ∧
    R.satakeMat * R.satakeMatᴴ = 1
/-- Every coherent `RegularAlgebraicCohom` has strictly decreasing (regular, pairwise distinct)
Hodge–Tate weights at every embedding AND satisfies cyclotomic-$(1 - n)$ Hodge–Tate self-duality. -/
theorem regular_and_cyclotomic_of_coherent {Emb : Type*} {n : ℕ}
    {R : RegularAlgebraicCohom Emb n} (hR : IsCoherentCohom R) :
    (∀ τ : Emb, StrictAnti (R.hodgeWeight τ)) ∧
      (∀ τ : Emb, Function.Injective (R.hodgeWeight τ)) ∧
      IsCyclotomicHodge R.conj R.hodgeWeight :=
  ⟨fun τ ↦ (isDominantCohom_iff_strictAnti (R.cohomWeight τ)).mp (hR.1 τ),
    fun τ ↦ injective_hodgeTateMap_of_dominant (hR.1 τ),
    (isDualCohom_iff_cyclotomicHodge R.conj R.cohomWeight).mp hR.2.1⟩
/-- Every coherent `RegularAlgebraicCohom` has `satakeHalfBase ≠ 0` and `‖det R.satakeMat‖ = 1`. -/
theorem satakeHalfBase_ne_zero_and_norm_det {Emb : Type*} {n : ℕ}
    {R : RegularAlgebraicCohom Emb n} (hR : IsCoherentCohom R) :
    R.satakeHalfBase ≠ 0 ∧ ‖Matrix.det R.satakeMat‖ = 1 := by
  constructor
  · intro h0
    have hre : R.satakeHalfBase.re = 0 := by rw [h0, Complex.zero_re]
    linarith [hR.2.2.1]
  · have hdet : Matrix.det (R.satakeMat * R.satakeMatᴴ) = 1 := by rw [hR.2.2.2, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_conjTranspose] at hdet
    have hsq : ‖Matrix.det R.satakeMat‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      exact hdet
    have hn0 : 0 ≤ ‖Matrix.det R.satakeMat‖ := norm_nonneg _
    nlinarith

/-! #### Ground Producer 1: Rank `n = 2` Weight-`2` Modular Motive at $q_w = 5$ -/

/-- Integer Frobenius matrix $\begin{pmatrix} 1 & -2 \\ 2 & 1 \end{pmatrix}$ over `ℂ` of trace `2`
and determinant `5`, with Gaussian-integer Weil $5$-number eigenvalues $1 \pm 2 i$. -/
def gaussianFiveMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), -2], ![2, 1]]
/-- Non-diagonal, non-scalar $2 \times 2$ unitary Satake matrix
$S_2 = \frac{1}{\sqrt{5}} \begin{pmatrix} 1 & -2 \\ 2 & 1 \end{pmatrix}$ over `ℂ` at $q_w = 5$. -/
noncomputable def modularSatakeMat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 5 : ℂ)⁻¹) • gaussianFiveMat
/-- Off-diagonal witness confirming `modularSatakeMat` is neither diagonal nor scalar. -/
theorem modularSatakeMat_offDiag_ne_zero : modularSatakeMat 0 1 ≠ 0 := by
  rw [modularSatakeMat, gaussianFiveMat]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  have hs5 : (Real.sqrt 5 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))
  exact mul_ne_zero (inv_ne_zero hs5) (by norm_num)
/-- Unitarity `modularSatakeMat * modularSatakeMatᴴ = 1`. -/
theorem modularSatakeMat_unitary : modularSatakeMat * modularSatakeMatᴴ = 1 := by
  rw [modularSatakeMat, Matrix.conjTranspose_smul, smul_mul_smul_comm]
  have hstar : star ((Real.sqrt 5 : ℂ)⁻¹) = (Real.sqrt 5 : ℂ)⁻¹ := by
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  have hsq : (Real.sqrt 5 : ℂ) * (Real.sqrt 5 : ℂ) = 5 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  rw [hstar, ← mul_inv, hsq, gaussianFiveMat]
  ext i j
  rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.conjTranspose_apply, smul_eq_mul]
  fin_cases i
  · fin_cases j
    · norm_num [RCLike.star_def]
    · norm_num [RCLike.star_def]
  · fin_cases j
    · norm_num [RCLike.star_def]
    · norm_num [RCLike.star_def]
/-- Closed rank-`2` ground producer modeling a weight-`2` holomorphic modular representation
restricted to an imaginary quadratic CM field (`Emb = Fin 2`, `conj = swap 0 1`) at $q_w = 5$. -/
noncomputable def ellipticModularTwo : RegularAlgebraicCohom (Fin 2) 2 where
  conj := Equiv.swap 0 1
  cohomWeight := fun _ ↦ ![(0 : ℤ), 0]
  satakeHalfBase := (Real.sqrt 5 : ℂ)
  satakeMat := modularSatakeMat
/-- Standalone positive producer for `IsDominantCohom` on `ellipticModularTwo.cohomWeight 0`. -/
theorem isDominantCohom_ellipticTwo : IsDominantCohom (ellipticModularTwo.cohomWeight 0) := by
  rw [IsDominantCohom, ellipticModularTwo]
  decide
/-- Standalone positive producer for `IsDualCohom` on `ellipticModularTwo`. -/
theorem isDualCohom_ellipticModularTwo :
    IsDualCohom ellipticModularTwo.conj ellipticModularTwo.cohomWeight := by
  rw [IsDualCohom, ellipticModularTwo]
  refine ⟨Equiv.swap_apply_self 0 1, ?_⟩
  decide
/-- Standalone positive producer for `IsCoherentCohom` on `ellipticModularTwo`. -/
theorem isCoherentCohom_ellipticModularTwo : IsCoherentCohom ellipticModularTwo := by
  refine ⟨?_, isDualCohom_ellipticModularTwo, ?_, modularSatakeMat_unitary⟩
  · intro τ
    fin_cases τ
    · exact isDominantCohom_ellipticTwo
    · exact isDominantCohom_ellipticTwo
  · change 1 < ((Real.sqrt 5 : ℂ)).re
    rw [Complex.ofReal_re]
    have h1 : Real.sqrt 1 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_one] at h1
/-- Standalone positive producer for `IsCohomAlg` on the Harish-Chandra vector of
`ellipticModularTwo`. -/
theorem isCohomAlg_harishChandra_two :
    IsCohomAlg (harishChandraVec ℚ (ellipticModularTwo.cohomWeight 0)) := by
  intro j
  fin_cases j
  · refine ⟨0, ?_⟩
    rw [harishChandraVec, ellipticModularTwo]
    simp
  · refine ⟨-1, ?_⟩
    rw [harishChandraVec, ellipticModularTwo]
    simp
/-- At `ellipticModularTwo`, `lSatakeMat` absorbs $\sqrt{5}$ to yield the integer matrix
`gaussianFiveMat` with trace `2` and determinant `5`. -/
theorem lSatakeMat_ellipticModularTwo_integral :
    RegularAlgebraicCohom.lSatakeMat ellipticModularTwo = gaussianFiveMat ∧
      Matrix.trace (RegularAlgebraicCohom.lSatakeMat ellipticModularTwo) = 2 ∧
      Matrix.det (RegularAlgebraicCohom.lSatakeMat ellipticModularTwo) = 5 := by
  have hmat : ellipticModularTwo.lSatakeMat = gaussianFiveMat := by
    rw [RegularAlgebraicCohom.lSatakeMat, ellipticModularTwo, satakeLMatrix, modularSatakeMat]
    change ((Real.sqrt 5 : ℂ) ^ 1) • (((Real.sqrt 5 : ℂ)⁻¹) • gaussianFiveMat) = _
    have hs5 : (Real.sqrt 5 : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))
    rw [pow_one, smul_smul, mul_inv_cancel₀ hs5, one_smul]
  refine ⟨hmat, ?_, ?_⟩
  · rw [hmat, gaussianFiveMat]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  · rw [hmat, gaussianFiveMat, Matrix.det_fin_two]
    simp
    norm_num
/-- Standalone positive producer for `IsWeilEigenvalue 5 1 (1 + 2 * Complex.I)`. -/
theorem isWeilEigenvalue_gaussian_five : IsWeilEigenvalue 5 1 (1 + 2 * Complex.I) := by
  refine ⟨by norm_num, ?_⟩
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  norm_num
/-- Verification that `1 + 2 * Complex.I` is a root of `ellipticModularTwo.lSatakeMat.charpoly`
and `heckePoly ellipticModularTwo.lSatakeMat` evaluates at `1` to `4 = 5 + 1 - 2`. -/
theorem charpoly_and_hecke_ellipticModularTwo :
    Polynomial.IsRoot ellipticModularTwo.lSatakeMat.charpoly (1 + 2 * Complex.I) ∧
      Polynomial.eval 1 (heckePoly ellipticModularTwo.lSatakeMat) = 4 := by
  have hmat := lSatakeMat_ellipticModularTwo_integral.1
  constructor
  · rw [hmat, gaussianFiveMat, Polynomial.IsRoot]
    change Polynomial.evalRingHom (1 + 2 * Complex.I)
      (Matrix.det (Matrix.charmatrix (Matrix.of ![![(1 : ℂ), -2], ![2, 1]]))) = 0
    rw [RingHom.map_det, Matrix.det_fin_two]
    simp [Matrix.charmatrix]
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [eval_heckePoly, hmat, gaussianFiveMat, one_smul, Matrix.det_fin_two]
    simp
    norm_num

/-! #### Ground Producer 2: Rank `n = 3` Regular Conjugate-Self-Dual Motive at $q_w = 3$ -/

/-- Non-diagonal, non-scalar $3 \times 3$ block-unitary Satake matrix over `ℂ` with `(3/5, 4/5)`
rotation block and unit third coordinate. -/
noncomputable def unitarySatakeMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(3 : ℂ) / 5, -(4 : ℂ) / 5, 0], ![(4 : ℂ) / 5, (3 : ℂ) / 5, 0], ![0, 0, 1]]
/-- Off-diagonal witness confirming `unitarySatakeMat` is neither diagonal nor scalar. -/
theorem unitarySatakeMat_offDiag_ne_zero : unitarySatakeMat 0 1 ≠ 0 := by
  rw [unitarySatakeMat]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
/-- Unitarity `unitarySatakeMat * unitarySatakeMatᴴ = 1`. -/
theorem unitarySatakeMat_unitary : unitarySatakeMat * unitarySatakeMatᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, unitarySatakeMat]
  fin_cases i
  · fin_cases j
    · norm_num [Matrix.conjTranspose_apply, RCLike.star_def]
    · norm_num [Matrix.conjTranspose_apply, RCLike.star_def]
    · norm_num [Matrix.conjTranspose_apply, RCLike.star_def]
  · fin_cases j
    · norm_num [Matrix.conjTranspose_apply, RCLike.star_def]
    · norm_num [Matrix.conjTranspose_apply, RCLike.star_def]
    · norm_num [Matrix.conjTranspose_apply, RCLike.star_def]
  · fin_cases j
    · norm_num [Matrix.conjTranspose_apply, RCLike.star_def]
    · norm_num [Matrix.conjTranspose_apply, RCLike.star_def]
    · norm_num [Matrix.conjTranspose_apply, RCLike.star_def]
/-- Closed rank-`3` ground producer with asymmetric conjugate-self-dual cohomological weights
`a_0 = (2, 0, -1)` and `a_1 = (1, 0, -2)` and `3 × 3` block-unitary Satake matrix at $q_w = 3$. -/
noncomputable def regularUnitaryThree : RegularAlgebraicCohom (Fin 2) 3 where
  conj := Equiv.swap 0 1
  cohomWeight := ![![(2 : ℤ), 0, -1], ![(1 : ℤ), 0, -2]]
  satakeHalfBase := (Real.sqrt 3 : ℂ)
  satakeMat := unitarySatakeMat
/-- Standalone positive producer for `IsDominantCohom` on `regularUnitaryThree.cohomWeight 0`. -/
theorem isDominantCohom_unitaryThree_zero :
    IsDominantCohom (regularUnitaryThree.cohomWeight 0) := by
  rw [IsDominantCohom, regularUnitaryThree]
  decide

private theorem isDominantCohom_unitaryThree_one :
    IsDominantCohom (regularUnitaryThree.cohomWeight 1) := by
  rw [IsDominantCohom, regularUnitaryThree]
  decide
/-- Standalone positive producer for `IsDualCohom` on `regularUnitaryThree`. -/
theorem isDualCohom_regularUnitaryThree :
    IsDualCohom regularUnitaryThree.conj regularUnitaryThree.cohomWeight := by
  rw [IsDualCohom, regularUnitaryThree]
  refine ⟨Equiv.swap_apply_self 0 1, ?_⟩
  decide
/-- Standalone positive producer for `IsCoherentCohom` on `regularUnitaryThree`. -/
theorem isCoherentCohom_regularUnitaryThree : IsCoherentCohom regularUnitaryThree := by
  refine ⟨?_, isDualCohom_regularUnitaryThree, ?_, unitarySatakeMat_unitary⟩
  · intro τ
    fin_cases τ
    · exact isDominantCohom_unitaryThree_zero
    · exact isDominantCohom_unitaryThree_one
  · change 1 < ((Real.sqrt 3 : ℂ)).re
    rw [Complex.ofReal_re]
    have h1 : Real.sqrt 1 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_one] at h1
/-- Standalone positive producer for `IsCyclotomicHodge` on `regularUnitaryThree.hodgeWeight`. -/
theorem isCyclotomicHodge_regularUnitaryThree :
    IsCyclotomicHodge regularUnitaryThree.conj regularUnitaryThree.hodgeWeight :=
  (regular_and_cyclotomic_of_coherent isCoherentCohom_regularUnitaryThree).2.2
/-- Standalone positive producer for `IsLanglandsAlg` on the Hodge–Tate vector of
`regularUnitaryThree`. -/
theorem isLanglandsAlg_hodge_three :
    IsLanglandsAlg (fun j : Fin 3 ↦ (regularUnitaryThree.hodgeWeight 0 j : ℚ)) := by
  intro j
  fin_cases j
  · refine ⟨4, ?_⟩
    dsimp [RegularAlgebraicCohom.hodgeWeight, hodgeTateMap, regularUnitaryThree]
  · refine ⟨1, ?_⟩
    dsimp [RegularAlgebraicCohom.hodgeWeight, hodgeTateMap, regularUnitaryThree]
  · refine ⟨-1, ?_⟩
    dsimp [RegularAlgebraicCohom.hodgeWeight, hodgeTateMap, regularUnitaryThree]
/-- Explicit evaluation of Hodge–Tate tuples `h_0 = ![4, 1, -1]` and `h_1 = ![3, 1, -2]` and
$L$-normalized Satake trace `33 / 5` and determinant `27 = 3 ^ 3` on `regularUnitaryThree`. -/
theorem hodge_and_satake_regularUnitaryThree :
    RegularAlgebraicCohom.hodgeWeight regularUnitaryThree 0 = ![(4 : ℤ), 1, -1] ∧
      RegularAlgebraicCohom.hodgeWeight regularUnitaryThree 1 = ![(3 : ℤ), 1, -2] ∧
      Matrix.trace (RegularAlgebraicCohom.lSatakeMat regularUnitaryThree) = (33 : ℂ) / 5 ∧
      Matrix.det (RegularAlgebraicCohom.lSatakeMat regularUnitaryThree) = 27 := by
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hpow6 : (Real.sqrt 3 : ℂ) ^ 6 = 27 := by
    calc
      (Real.sqrt 3 : ℂ) ^ 6 = ((Real.sqrt 3 : ℂ) ^ 2) ^ 3 := by ring
      _ = (3 : ℂ) ^ 3 := by rw [hsq3]
      _ = 27 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [RegularAlgebraicCohom.hodgeWeight, regularUnitaryThree]
    decide
  · rw [RegularAlgebraicCohom.hodgeWeight, regularUnitaryThree]
    decide
  · rw [RegularAlgebraicCohom.lSatakeMat, trace_satakeLMatrix, regularUnitaryThree]
    change (Real.sqrt 3 : ℂ) ^ 2 * Matrix.trace unitarySatakeMat = _
    rw [hsq3, unitarySatakeMat]
    simp [Matrix.trace, Fin.sum_univ_three]
    norm_num
  · rw [RegularAlgebraicCohom.lSatakeMat, det_satakeLMatrix, regularUnitaryThree]
    change (Real.sqrt 3 : ℂ) ^ 6 * Matrix.det unitarySatakeMat = _
    rw [hpow6, unitarySatakeMat, Matrix.det_fin_three]
    simp
    norm_num
/-- Weight-`2` Weil $3$-number verification for the complex Frobenius eigenvalue
`9 / 5 + (12 / 5) * I` of `regularUnitaryThree.lSatakeMat`. -/
theorem isWeilEigenvalue_regularUnitaryThree :
    Polynomial.IsRoot regularUnitaryThree.lSatakeMat.charpoly
        ((9 : ℂ) / 5 + (12 : ℂ) / 5 * Complex.I) ∧
      IsWeilEigenvalue 3 2 ((9 : ℂ) / 5 + (12 : ℂ) / 5 * Complex.I) := by
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
  have heig_eq :
      (9 : ℂ) / 5 + (12 : ℂ) / 5 * Complex.I =
        (Real.sqrt 3 : ℂ) ^ (3 - 1) * ((3 : ℂ) / 5 + (4 : ℂ) / 5 * Complex.I) := by
    change _ = (Real.sqrt 3 : ℂ) ^ 2 * _
    rw [hsq3]
    ring
  constructor
  · rw [RegularAlgebraicCohom.lSatakeMat, regularUnitaryThree, heig_eq]
    rw [isRoot_charpoly_satakeLMatrix_iff hs3_ne, Polynomial.IsRoot]
    change Polynomial.evalRingHom ((3 : ℂ) / 5 + (4 : ℂ) / 5 * Complex.I)
      (Matrix.det (Matrix.charmatrix unitarySatakeMat)) = 0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, unitarySatakeMat, Matrix.det_fin_three]
    apply Complex.ext
    · simp [Matrix.charmatrix]
      norm_num
    · simp [Matrix.charmatrix]
      norm_num
  · refine ⟨by norm_num, ?_⟩
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    norm_num

/-! #### Sharpness and Obstruction Theorems -/

/-- **Sharpness 1 (Even Rank `n = 2` Untwisted $C$-Algebraic Parameter Fails $L$-Algebraicity)**:
`tateHalfShift ℚ 2 = 1 / 2` is not an integer, and the weight-`2` modular Harish-Chandra vector
`![1 / 2, -1 / 2]` satisfies `IsCohomAlg` while failing `IsLanglandsAlg` without the half-shift or
unitary CM character twist. -/
theorem sharpness_even_two_tateHalfShift : tateHalfShift ℚ 2 = 1 / 2 ∧
      ¬ (∃ m : ℤ, tateHalfShift ℚ 2 = (m : ℚ)) ∧
      IsCohomAlg ![(1 / 2 : ℚ), -(1 / 2 : ℚ)] ∧
      ¬ IsLanglandsAlg ![(1 / 2 : ℚ), -(1 / 2 : ℚ)] := by
  have ht2 : tateHalfShift ℚ 2 = 1 / 2 := by rw [tateHalfShift_two, one_div]
  have hcohom : IsCohomAlg ![(1 / 2 : ℚ), -(1 / 2 : ℚ)] := by
    intro j
    fin_cases j
    · refine ⟨0, ?_⟩
      rw [ht2]
      norm_num
    · refine ⟨-1, ?_⟩
      rw [ht2]
      norm_num
  refine ⟨ht2, not_exists_int_tateHalfShift_of_even ℚ (by omega) ⟨1, rfl⟩, hcohom, ?_⟩
  intro hlang
  exact disjoint_cohomAlg_langlandsAlg_of_even (n := 2) (by omega) ⟨1, rfl⟩
    ![(1 / 2 : ℚ), -(1 / 2 : ℚ)] ⟨hcohom, hlang⟩
/-- **Sharpness 2 (Non-Dominant Weight `![0, 1]` Collapses Hodge–Tate Regularity)**:
the non-dominant weight tuple `![0, 1]` on $\mathrm{GL}_2$ fails `IsDominantCohom` and sends both
indices `0` and `1` to the same Hodge–Tate weight `1`, losing injectivity. -/
theorem sharpness_nonDominant_hodge_collapse : ¬ IsDominantCohom ![(0 : ℤ), 1] ∧
      hodgeTateMap ![(0 : ℤ), 1] 0 = 1 ∧
      hodgeTateMap ![(0 : ℤ), 1] 1 = 1 ∧
      ¬ Function.Injective (hodgeTateMap ![(0 : ℤ), 1]) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · intro hdom
    have hbad : (![(0 : ℤ), 1] : Fin 2 → ℤ) 1 ≤ (![(0 : ℤ), 1] : Fin 2 → ℤ) 0 :=
      hdom (by decide)
    norm_num at hbad
  · intro hinj
    have h01 : (0 : Fin 2) = 1 := hinj rfl
    omega
/-- Degenerate Hodge–Tate image cardinality `1 < 2` for the non-dominant weight `![0, 1]`. -/
theorem sharpness_nonDominant_card_one :
    (Finset.univ.image (hodgeTateMap ![(0 : ℤ), 1])).card = 1 := by
  decide
/-- **Sharpness 3 (Unshifted Cyclotomic Exponent `0 ≠ n - 1` Fails Conjugate Self-Duality)**:
for rank `n = 2` and `a = fun _ : Fin 2 ↦ ![0, 0]`, `IsDualCohom id a` holds, whereas the paired
Hodge–Tate sum `h 0 + h (rev 0)` equals `1 = 2 - 1 ≠ 0`. -/
theorem sharpness_unshifted_cyclotomic_fails :
    IsDualCohom (id : Fin 2 → Fin 2) (fun _ ↦ ![(0 : ℤ), 0]) ∧
      hodgeTateMap (![(0 : ℤ), 0]) 0 + hodgeTateMap (![(0 : ℤ), 0]) (Fin.rev 0) = 1 ∧
      ¬ (∀ j : Fin 2,
          hodgeTateMap (![(0 : ℤ), 0]) j + hodgeTateMap (![(0 : ℤ), 0]) (Fin.rev j) = 0) := by
  refine ⟨⟨fun _ ↦ rfl, by decide⟩, rfl, fun hall ↦ ?_⟩
  have h0 := hall 0
  change (1 : ℤ) = 0 at h0
  omega
/-- **Sharpness 4 (Rankin–Selberg $\mathrm{GL}_2 \times \mathrm{GL}_2 \to \mathrm{GL}_4$
$C$-Algebraicity Defect, Buzzard–Gee Section 5)**: two even ranks `m = 2` and `n = 2` produce the
non-integral shift discrepancy `δ_4 - (δ_2 + δ_2) = 1 / 2 ∉ ℤ`. -/
theorem sharpness_rankinSelberg_gl2_defect :
    tateHalfShift ℚ (2 * 2) - (tateHalfShift ℚ 2 + tateHalfShift ℚ 2) = 1 / 2 ∧
      ¬ (∃ m : ℤ,
          tateHalfShift ℚ (2 * 2) - (tateHalfShift ℚ 2 + tateHalfShift ℚ 2) = (m : ℚ)) := by
  have hdef : tateHalfShift ℚ (2 * 2) - (tateHalfShift ℚ 2 + tateHalfShift ℚ 2) = 1 / 2 := by
    rw [tateHalfShift_rankinSelberg_defect]
    norm_num
  refine ⟨hdef, fun ⟨m, hm⟩ ↦ ?_⟩
  have h2 : ((1 : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by
    push_cast
    linarith [hdef, hm]
  have hz : (1 : ℤ) = 2 * m := Int.cast_injective h2
  omega

end NumberTheory.Automorphic.TateHalfShift
