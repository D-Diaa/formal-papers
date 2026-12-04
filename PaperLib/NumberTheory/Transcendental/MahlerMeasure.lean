module

public import TauCeti.NumberTheory.Height.MahlerMeasure

import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Mahler Measure of Complex Polynomials and Algebraic Numbers

This module develops the split-polynomial, unit-disk, root-product, reciprocal-polynomial,
root-power degree-scaling, and Smyth–Lehmer gap-transfer theory of the canonical Mahler measure
`Polynomial.mahlerMeasure` and logarithmic Mahler measure `Polynomial.logMahlerMeasure` on `ℂ[X]`,
together with a bundled Kronecker-type `List.TFAE` equivalence for `TauCeti.mahlerMeasure` and the
absolute Weil heights `NumberField.absMulHeight₁` and `NumberField.absLogHeight₁` on algebraic
numbers in any field of characteristic zero.

## Main declarations

- `Polynomial.mahlerMeasure_finset_prod`, `Polynomial.mahlerMeasure_pow`,
  `Polynomial.logMahlerMeasure_pow`: finite-product multiplicativity and power scaling for
  `Polynomial.mahlerMeasure` and `Polynomial.logMahlerMeasure`.
- `Polynomial.mahlerMeasure_prod_X_sub_C`, `Polynomial.mahlerMeasure_C_mul_prod_X_sub_C`,
  `Polynomial.logMahlerMeasure_prod_X_sub_C`, `Polynomial.logMahlerMeasure_C_mul_prod_X_sub_C`,
  `Polynomial.mahlerMeasure_prod_X_sub_C_sumElim`,
  `Polynomial.logMahlerMeasure_prod_X_sub_C_sumElim`,
  `Polynomial.mahlerMeasure_prod_X_sub_C_append`,
  `Polynomial.logMahlerMeasure_prod_X_sub_C_append`: closed-form formulas and disjoint-union /
  concatenation multiplicativity (and logarithmic additivity) on split complex polynomials.
- `Polynomial.logMahlerMeasure_nonneg_of_one_le_norm_leadingCoeff`,
  `Polynomial.Monic.one_le_mahlerMeasure`, `Polynomial.Monic.logMahlerMeasure_nonneg`,
  `Polynomial.mahlerMeasure_eq_norm_leadingCoeff_iff`,
  `Polynomial.mahlerMeasure_eq_one_iff_forall_norm_root_le_one`,
  `Polynomial.logMahlerMeasure_eq_zero_iff_forall_norm_root_le_one`,
  `Polynomial.tfae_mahlerMeasure_eq_one_of_norm_leadingCoeff_eq_one`,
  `Polynomial.one_lt_mahlerMeasure_iff_exists_one_lt_norm_root`,
  `Polynomial.tfae_one_lt_mahlerMeasure_of_norm_leadingCoeff_eq_one`,
  `Polynomial.tfae_mahlerMeasure_prod_X_sub_C_eq_one`: unit-disk `List.TFAE` characterizations
  for polynomials in `ℂ[X]` with unit-modulus leading coefficient and split monic polynomials.
- `Polynomial.norm_leadingCoeff_mul_prod_norm_roots_le_mahlerMeasure`,
  `Polynomial.prod_norm_roots_le_mahlerMeasure`, `Polynomial.norm_coeff_zero_le_mahlerMeasure`,
  `Polynomial.max_one_norm_root_le_mahlerMeasure`, `Polynomial.norm_root_le_mahlerMeasure`,
  `Polynomial.log_le_logMahlerMeasure_of_mem_roots`,
  `Polynomial.mahlerMeasure_reverse`, `Polynomial.logMahlerMeasure_reverse`,
  `Polynomial.mahlerMeasure_prod_X_sub_C_inv`,
  `Polynomial.mahlerMeasure_prod_X_sub_C_inv_eq_of_prod_norm_eq_one`,
  `Polynomial.mahlerMeasure_prod_X_sub_C_pow`, `Polynomial.logMahlerMeasure_prod_X_sub_C_pow`:
  root-product and individual-root lower bounds, reciprocal polynomial invariance, reciprocal root
  scaling, and root-power degree scaling.
- `Polynomial.le_mahlerMeasure_mul_left`, `Polynomial.le_mahlerMeasure_mul_right`,
  `Polynomial.mahlerMeasure_mul_eq_one_iff`, `Polynomial.logMahlerMeasure_mul_eq_zero_iff`,
  `Polynomial.le_mahlerMeasure_mul_of_le_left`, `Polynomial.le_logMahlerMeasure_mul_of_le_left`,
  `Polynomial.mahlerMeasure_mul_eq_one_or_le_of_gap`,
  `Polynomial.mahlerMeasure_finset_prod_eq_one_or_le_of_gap`: product monotonicity and
  Smyth–Lehmer gap transfer across polynomial factorizations.
- `Polynomial.mahlerMeasure_X_sub_C_two`, `Polynomial.mahlerMeasure_X_sq_sub_one`: concrete
  complex-polynomial witnesses separating `M(p) > 1` from `M(p) = 1`.
- `TauCeti.tfae_mahlerMeasure_eq_one`, `TauCeti.tfae_one_lt_mahlerMeasure`: 5-way `List.TFAE`
  characterizations of `TauCeti.mahlerMeasure x = 1` and `1 < TauCeti.mahlerMeasure x` for
  algebraic elements `x` in any field of characteristic zero, bridging `TauCeti.mahlerMeasure`,
  `NumberField.absMulHeight₁`, `NumberField.absLogHeight₁`, and roots of unity.
-/

public section

namespace Polynomial

section SplitPolynomial

/-- Multiplicativity of `Polynomial.mahlerMeasure` over finite products. -/
theorem mahlerMeasure_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    (∏ i ∈ s, f i).mahlerMeasure = ∏ i ∈ s, (f i).mahlerMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, mahlerMeasure_mul, Finset.prod_insert ha, ih]

/-- Power scaling of `Polynomial.mahlerMeasure`: `M(p ^ k) = M(p) ^ k`. -/
@[simp]
theorem mahlerMeasure_pow (p : ℂ[X]) (k : ℕ) :
    (p ^ k).mahlerMeasure = p.mahlerMeasure ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, mahlerMeasure_mul, ih]

/-- Power scaling of `Polynomial.logMahlerMeasure`: `m(p ^ k) = k * m(p)`. -/
@[simp]
theorem logMahlerMeasure_pow (p : ℂ[X]) (k : ℕ) :
    (p ^ k).logMahlerMeasure = k * p.logMahlerMeasure := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure, logMahlerMeasure_eq_log_MahlerMeasure,
    mahlerMeasure_pow, Real.log_pow]

/-- Closed-form Mahler measure of a monic split complex polynomial:
`M(∏ i ∈ s, (X - C (z i))) = ∏ i ∈ s, max 1 ‖z i‖`. -/
theorem mahlerMeasure_prod_X_sub_C {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    (∏ i ∈ s, (X - C (z i))).mahlerMeasure = ∏ i ∈ s, max 1 ‖z i‖ := by
  rw [mahlerMeasure_finset_prod]
  exact Finset.prod_congr rfl fun i _ ↦ mahlerMeasure_X_sub_C (z i)

/-- Closed-form Mahler measure of a scaled split complex polynomial:
`M(C a * ∏ i ∈ s, (X - C (z i))) = ‖a‖ * ∏ i ∈ s, max 1 ‖z i‖`. -/
theorem mahlerMeasure_C_mul_prod_X_sub_C {ι : Type*} (s : Finset ι) (a : ℂ) (z : ι → ℂ) :
    (C a * ∏ i ∈ s, (X - C (z i))).mahlerMeasure = ‖a‖ * ∏ i ∈ s, max 1 ‖z i‖ := by
  rw [mahlerMeasure_mul, mahlerMeasure_const, mahlerMeasure_prod_X_sub_C]

/-- Closed-form logarithmic Mahler measure of a monic split complex polynomial:
`m(∏ i ∈ s, (X - C (z i))) = ∑ i ∈ s, Real.log (max 1 ‖z i‖)`. -/
theorem logMahlerMeasure_prod_X_sub_C {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    (∏ i ∈ s, (X - C (z i))).logMahlerMeasure = ∑ i ∈ s, Real.log (max 1 ‖z i‖) := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure, mahlerMeasure_prod_X_sub_C, Real.log_prod]
  intro i _
  exact (zero_lt_one.trans_le (le_max_left 1 ‖z i‖)).ne'

/-- Closed-form logarithmic Mahler measure of a scaled split complex polynomial with nonzero
leading coefficient `a`. -/
theorem logMahlerMeasure_C_mul_prod_X_sub_C {ι : Type*} (s : Finset ι) {a : ℂ} (ha : a ≠ 0)
    (z : ι → ℂ) :
    (C a * ∏ i ∈ s, (X - C (z i))).logMahlerMeasure =
      Real.log ‖a‖ + ∑ i ∈ s, Real.log (max 1 ‖z i‖) := by
  have hprod : (∏ i ∈ s, (X - C (z i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero (z i)
  rw [logMahlerMeasure_C_mul ha hprod, logMahlerMeasure_prod_X_sub_C]

/-- Multiplicativity of `Polynomial.mahlerMeasure` on split polynomials indexed by a disjoint union
via `Sum.elim`. -/
theorem mahlerMeasure_prod_X_sub_C_sumElim {ι κ : Type*} [Fintype ι] [Fintype κ]
    (z : ι → ℂ) (w : κ → ℂ) :
    (∏ i : ι ⊕ κ, (X - C (Sum.elim z w i))).mahlerMeasure =
      (∏ i : ι, (X - C (z i))).mahlerMeasure * (∏ j : κ, (X - C (w j))).mahlerMeasure := by
  rw [Fintype.prod_sum_type, mahlerMeasure_mul]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- Additivity of `Polynomial.logMahlerMeasure` on split polynomials indexed by a disjoint union
via `Sum.elim`. -/
theorem logMahlerMeasure_prod_X_sub_C_sumElim {ι κ : Type*} [Fintype ι] [Fintype κ]
    (z : ι → ℂ) (w : κ → ℂ) :
    (∏ i : ι ⊕ κ, (X - C (Sum.elim z w i))).logMahlerMeasure =
      (∏ i : ι, (X - C (z i))).logMahlerMeasure + (∏ j : κ, (X - C (w j))).logMahlerMeasure := by
  have hne : (∏ i : ι, (X - C (z i))) * (∏ j : κ, (X - C (w j))) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero (z i))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_sub_C_ne_zero (w j))
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  exact logMahlerMeasure_mul_eq_add_logMahlerMeasure hne

/-- Multiplicativity of `Polynomial.mahlerMeasure` on split polynomials under tuple concatenation
`Fin.append`. -/
theorem mahlerMeasure_prod_X_sub_C_append {m n : ℕ} (z : Fin m → ℂ) (w : Fin n → ℂ) :
    (∏ i : Fin (m + n), (X - C (Fin.append z w i))).mahlerMeasure =
      (∏ i : Fin m, (X - C (z i))).mahlerMeasure * (∏ j : Fin n, (X - C (w j))).mahlerMeasure := by
  rw [Fin.prod_univ_add, mahlerMeasure_mul]
  simp only [Fin.append_left, Fin.append_right]

/-- Additivity of `Polynomial.logMahlerMeasure` on split polynomials under tuple concatenation
`Fin.append`. -/
theorem logMahlerMeasure_prod_X_sub_C_append {m n : ℕ} (z : Fin m → ℂ) (w : Fin n → ℂ) :
    (∏ i : Fin (m + n), (X - C (Fin.append z w i))).logMahlerMeasure =
      (∏ i : Fin m, (X - C (z i))).logMahlerMeasure +
        (∏ j : Fin n, (X - C (w j))).logMahlerMeasure := by
  have hne : (∏ i : Fin m, (X - C (z i))) * (∏ j : Fin n, (X - C (w j))) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero (z i))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_sub_C_ne_zero (w j))
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  exact logMahlerMeasure_mul_eq_add_logMahlerMeasure hne

end SplitPolynomial

section UnitDiskCharacterization

/-- If the leading coefficient of `p : ℂ[X]` has norm at least `1`, then `p.logMahlerMeasure ≥ 0`.
-/
theorem logMahlerMeasure_nonneg_of_one_le_norm_leadingCoeff {p : ℂ[X]}
    (hlc : 1 ≤ ‖p.leadingCoeff‖) : 0 ≤ p.logMahlerMeasure := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure]
  exact Real.log_nonneg (one_le_mahlerMeasure_of_one_le_norm_leadingCoeff hlc)

/-- Every monic complex polynomial has Mahler measure at least `1`. -/
theorem Monic.one_le_mahlerMeasure {p : ℂ[X]} (hp : p.Monic) : 1 ≤ p.mahlerMeasure :=
  one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by simp [hp.leadingCoeff])

/-- Every monic complex polynomial has nonnegative logarithmic Mahler measure. -/
theorem Monic.logMahlerMeasure_nonneg {p : ℂ[X]} (hp : p.Monic) : 0 ≤ p.logMahlerMeasure :=
  logMahlerMeasure_nonneg_of_one_le_norm_leadingCoeff (by simp [hp.leadingCoeff])

private lemma multiset_prod_max_one_norm_eq_one_iff (s : Multiset ℂ) :
    (s.map fun a ↦ max 1 ‖a‖).prod = 1 ↔ ∀ z ∈ s, ‖z‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ max 1 ‖a‖ := le_max_left 1 ‖a‖
    have hs : 1 ≤ (s.map fun b ↦ max 1 ‖b‖).prod :=
      Multiset.one_le_prod fun x hx ↦ by
        obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hx
        exact le_max_left 1 ‖b‖
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.mem_cons, forall_eq_or_imp, ← ih]
    constructor
    · intro h
      have ha1 : max 1 ‖a‖ = 1 :=
        le_antisymm (le_trans (le_mul_of_one_le_right (zero_le_one.trans ha) hs) h.le) ha
      have hs1 : (s.map fun b ↦ max 1 ‖b‖).prod = 1 := by
        simpa [ha1] using h
      exact ⟨max_eq_left_iff.mp ha1, hs1⟩
    · rintro ⟨ha1, hs1⟩
      rw [max_eq_left ha1, hs1, one_mul]

/-- A nonzero complex polynomial `p` satisfies `p.mahlerMeasure = ‖p.leadingCoeff‖` if and only if
every root of `p` lies in the closed unit disk `‖z‖ ≤ 1`. -/
theorem mahlerMeasure_eq_norm_leadingCoeff_iff {p : ℂ[X]} (hp : p ≠ 0) :
    p.mahlerMeasure = ‖p.leadingCoeff‖ ↔ ∀ z ∈ p.roots, ‖z‖ ≤ 1 := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    mul_eq_left₀ (norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hp))]
  exact multiset_prod_max_one_norm_eq_one_iff p.roots

/-- Kronecker-type unit-disk characterization for `Polynomial.mahlerMeasure`: if
`‖p.leadingCoeff‖ = 1`, then `p.mahlerMeasure = 1` if and only if all roots of `p` lie in the
closed unit disk `‖z‖ ≤ 1`. -/
theorem mahlerMeasure_eq_one_iff_forall_norm_root_le_one {p : ℂ[X]}
    (hlc : ‖p.leadingCoeff‖ = 1) :
    p.mahlerMeasure = 1 ↔ ∀ z ∈ p.roots, ‖z‖ ≤ 1 := by
  have hp : p ≠ 0 := by
    intro h
    simp [h] at hlc
  simpa [hlc] using mahlerMeasure_eq_norm_leadingCoeff_iff hp

/-- Kronecker-type unit-disk characterization for `Polynomial.logMahlerMeasure`: if
`‖p.leadingCoeff‖ = 1`, then `p.logMahlerMeasure = 0` if and only if all roots of `p` lie in the
closed unit disk `‖z‖ ≤ 1`. -/
theorem logMahlerMeasure_eq_zero_iff_forall_norm_root_le_one {p : ℂ[X]}
    (hlc : ‖p.leadingCoeff‖ = 1) :
    p.logMahlerMeasure = 0 ↔ ∀ z ∈ p.roots, ‖z‖ ≤ 1 := by
  have h1 : 1 ≤ p.mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff hlc.ge
  rw [logMahlerMeasure_eq_log_MahlerMeasure, Real.log_eq_zero,
    ← mahlerMeasure_eq_one_iff_forall_norm_root_le_one hlc]
  constructor
  · rintro (h | h | h)
    · linarith
    · exact h
    · linarith
  · intro h
    exact Or.inr (Or.inl h)

/-- Bundled 3-way unit-disk characterization (`List.TFAE`) for a complex polynomial `p` with
`‖p.leadingCoeff‖ = 1` (in particular, any monic polynomial): `p.mahlerMeasure = 1`,
`p.logMahlerMeasure = 0`, and `∀ z ∈ p.roots, ‖z‖ ≤ 1` are equivalent. -/
theorem tfae_mahlerMeasure_eq_one_of_norm_leadingCoeff_eq_one {p : ℂ[X]}
    (hlc : ‖p.leadingCoeff‖ = 1) :
    List.TFAE
      [p.mahlerMeasure = 1,
       p.logMahlerMeasure = 0,
       ∀ z ∈ p.roots, ‖z‖ ≤ 1] := by
  tfae_have 1 ↔ 3 := mahlerMeasure_eq_one_iff_forall_norm_root_le_one hlc
  tfae_have 2 ↔ 3 := logMahlerMeasure_eq_zero_iff_forall_norm_root_le_one hlc
  tfae_finish

/-- Strict-positivity unit-disk characterization: if `‖p.leadingCoeff‖ = 1`, then
`1 < p.mahlerMeasure` if and only if `p` has a root strictly outside the closed unit disk. -/
theorem one_lt_mahlerMeasure_iff_exists_one_lt_norm_root {p : ℂ[X]}
    (hlc : ‖p.leadingCoeff‖ = 1) :
    1 < p.mahlerMeasure ↔ ∃ z ∈ p.roots, 1 < ‖z‖ := by
  have h1 : 1 ≤ p.mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff hlc.ge
  rw [lt_iff_le_and_ne, and_iff_right h1, ne_comm, ne_eq,
    mahlerMeasure_eq_one_iff_forall_norm_root_le_one hlc]
  push Not
  rfl

/-- Bundled 3-way strict-positivity characterization (`List.TFAE`) for a complex polynomial `p` with
`‖p.leadingCoeff‖ = 1`: `1 < p.mahlerMeasure`, `0 < p.logMahlerMeasure`, and
`∃ z ∈ p.roots, 1 < ‖z‖` are equivalent. -/
theorem tfae_one_lt_mahlerMeasure_of_norm_leadingCoeff_eq_one {p : ℂ[X]}
    (hlc : ‖p.leadingCoeff‖ = 1) :
    List.TFAE
      [1 < p.mahlerMeasure,
       0 < p.logMahlerMeasure,
       ∃ z ∈ p.roots, 1 < ‖z‖] := by
  have h1 : 1 ≤ p.mahlerMeasure :=
    one_le_mahlerMeasure_of_one_le_norm_leadingCoeff hlc.ge
  tfae_have 1 ↔ 2 := by
    rw [logMahlerMeasure_eq_log_MahlerMeasure, Real.log_pos_iff (zero_le_one.trans h1)]
  tfae_have 1 ↔ 3 := one_lt_mahlerMeasure_iff_exists_one_lt_norm_root hlc
  tfae_finish

/-- Bundled 3-way unit-disk characterization (`List.TFAE`) on a monic split polynomial
`∏ i ∈ s, (X - C (z i))`: its Mahler measure equals `1`, its logarithmic Mahler measure vanishes,
and `‖z i‖ ≤ 1` for every `i ∈ s` are equivalent. -/
theorem tfae_mahlerMeasure_prod_X_sub_C_eq_one {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    List.TFAE
      [(∏ i ∈ s, (X - C (z i))).mahlerMeasure = 1,
       (∏ i ∈ s, (X - C (z i))).logMahlerMeasure = 0,
       ∀ i ∈ s, ‖z i‖ ≤ 1] := by
  have hmon : (∏ i ∈ s, (X - C (z i))).Monic :=
    monic_prod_of_monic s _ fun i _ ↦ monic_X_sub_C (z i)
  have hlc : ‖(∏ i ∈ s, (X - C (z i))).leadingCoeff‖ = 1 := by simp [hmon.leadingCoeff]
  have hiff : (∀ w ∈ (∏ i ∈ s, (X - C (z i))).roots, ‖w‖ ≤ 1) ↔ ∀ i ∈ s, ‖z i‖ ≤ 1 := by
    have hprod_ne : (∏ i ∈ s, (X - C (z i))) ≠ 0 := hmon.ne_zero
    simp only [mem_roots hprod_ne, IsRoot.def, eval_prod, eval_sub, eval_X, eval_C,
      Finset.prod_eq_zero_iff, sub_eq_zero]
    constructor
    · intro h i hi
      exact h (z i) ⟨i, hi, rfl⟩
    · rintro h w ⟨i, hi, rfl⟩
      exact h i hi
  have htfae := tfae_mahlerMeasure_eq_one_of_norm_leadingCoeff_eq_one hlc
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 1 ↔ 3 := (htfae.out 1 3).trans hiff
  tfae_finish

end UnitDiskCharacterization

section RootBoundsReciprocalAndPow

private lemma multiset_prod_norm_le_prod_max_one_norm (s : Multiset ℂ) :
    (s.map norm).prod ≤ (s.map fun a ↦ max 1 ‖a‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine mul_le_mul (le_max_right 1 ‖a‖) ih ?_ (zero_le_one.trans (le_max_left 1 ‖a‖))
    exact Multiset.prod_nonneg fun x hx ↦ by
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hx
      exact norm_nonneg b

/-- Root-product lower bound for `Polynomial.mahlerMeasure`:
`‖p.leadingCoeff‖ * (p.roots.map norm).prod ≤ p.mahlerMeasure`. -/
theorem norm_leadingCoeff_mul_prod_norm_roots_le_mahlerMeasure (p : ℂ[X]) :
    ‖p.leadingCoeff‖ * (p.roots.map norm).prod ≤ p.mahlerMeasure := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  exact mul_le_mul_of_nonneg_left (multiset_prod_norm_le_prod_max_one_norm p.roots)
    (norm_nonneg _)

/-- For a complex polynomial `p` with `1 ≤ ‖p.leadingCoeff‖`, the product of the moduli of its
roots is bounded above by `p.mahlerMeasure`. -/
theorem prod_norm_roots_le_mahlerMeasure {p : ℂ[X]} (hlc : 1 ≤ ‖p.leadingCoeff‖) :
    (p.roots.map norm).prod ≤ p.mahlerMeasure := by
  have hnonneg : 0 ≤ (p.roots.map norm).prod :=
    Multiset.prod_nonneg fun x hx ↦ by
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hx
      exact norm_nonneg b
  exact (le_mul_of_one_le_left hnonneg hlc).trans
    (norm_leadingCoeff_mul_prod_norm_roots_le_mahlerMeasure p)

/-- The modulus of the constant term of any complex polynomial is bounded above by its Mahler
measure. -/
theorem norm_coeff_zero_le_mahlerMeasure (p : ℂ[X]) : ‖p.coeff 0‖ ≤ p.mahlerMeasure := by
  simpa using p.norm_coeff_le_choose_mul_mahlerMeasure 0

/-- For a complex polynomial `p` with `1 ≤ ‖p.leadingCoeff‖` and any root `z ∈ p.roots`,
`max 1 ‖z‖ ≤ p.mahlerMeasure`. -/
theorem max_one_norm_root_le_mahlerMeasure {p : ℂ[X]} (hlc : 1 ≤ ‖p.leadingCoeff‖)
    {z : ℂ} (hz : z ∈ p.roots) : max 1 ‖z‖ ≤ p.mahlerMeasure := by
  have hmem : max 1 ‖z‖ ≤ (p.roots.map fun a ↦ max 1 ‖a‖).prod :=
    Multiset.mem_le_prod_of_one_le (fun a ↦ le_max_left 1 ‖a‖) hz
  exact hmem.trans (prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff hlc)

/-- For a complex polynomial `p` with `1 ≤ ‖p.leadingCoeff‖` and any root `z ∈ p.roots`,
`‖z‖ ≤ p.mahlerMeasure`. -/
theorem norm_root_le_mahlerMeasure {p : ℂ[X]} (hlc : 1 ≤ ‖p.leadingCoeff‖)
    {z : ℂ} (hz : z ∈ p.roots) : ‖z‖ ≤ p.mahlerMeasure :=
  (le_max_right 1 ‖z‖).trans (max_one_norm_root_le_mahlerMeasure hlc hz)

/-- Logarithmic root lower bound: if `1 ≤ ‖p.leadingCoeff‖`, `z ∈ p.roots`, `0 < θ`, and
`θ ≤ ‖z‖`, then `Real.log θ ≤ p.logMahlerMeasure`. -/
theorem log_le_logMahlerMeasure_of_mem_roots {p : ℂ[X]} (hlc : 1 ≤ ‖p.leadingCoeff‖)
    {z : ℂ} (hz : z ∈ p.roots) {θ : ℝ} (hθ : 0 < θ) (hθz : θ ≤ ‖z‖) :
    Real.log θ ≤ p.logMahlerMeasure := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure]
  exact Real.log_le_log hθ (hθz.trans (norm_root_le_mahlerMeasure hlc hz))

private lemma reverse_multiset_prod (s : Multiset ℂ[X]) :
    s.prod.reverse = (s.map Polynomial.reverse).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [Polynomial.reverse]
  | cons a s ih => simp [reverse_mul_of_domain, ih]

private lemma mahlerMeasure_reverse_X_sub_C (z : ℂ) :
    (X - C z).reverse.mahlerMeasure = (X - C z).mahlerMeasure := by
  have hrev : (X - C z).reverse = C (-z) * X + C 1 := by
    rw [sub_eq_add_neg, ← map_neg, reverse_add_C]
    have hX : (X : ℂ[X]).reverse = 1 := by
      rw [← one_mul X, reverse_mul_X, ← C_1, reverse_C, C_1]
    rw [hX, natDegree_X, pow_one, map_one, add_comm]
  rw [hrev, mahlerMeasure_C_mul_X_add_C, mahlerMeasure_X_sub_C, norm_neg, norm_one, max_comm]

/-- Reciprocal-polynomial invariance of `Polynomial.mahlerMeasure`:
`p.reverse.mahlerMeasure = p.mahlerMeasure` for every complex polynomial `p`. -/
@[simp]
theorem mahlerMeasure_reverse (p : ℂ[X]) : p.reverse.mahlerMeasure = p.mahlerMeasure := by
  by_cases hp : p = 0
  · simp [hp]
  · nth_rw 1 2 [(IsAlgClosed.splits p).eq_prod_roots]
    rw [reverse_mul_of_domain, reverse_C, reverse_multiset_prod, mahlerMeasure_mul,
      mahlerMeasure_mul, prod_mahlerMeasure_eq_mahlerMeasure_prod,
      prod_mahlerMeasure_eq_mahlerMeasure_prod, Multiset.map_map, Multiset.map_map,
      Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun z _ ↦ mahlerMeasure_reverse_X_sub_C z

/-- Reciprocal-polynomial invariance of `Polynomial.logMahlerMeasure`:
`p.reverse.logMahlerMeasure = p.logMahlerMeasure` for every complex polynomial `p`. -/
@[simp]
theorem logMahlerMeasure_reverse (p : ℂ[X]) : p.reverse.logMahlerMeasure = p.logMahlerMeasure := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure, logMahlerMeasure_eq_log_MahlerMeasure,
    mahlerMeasure_reverse]

/-- Reciprocal root scaling for monic split polynomials: if `z i ≠ 0` for all `i ∈ s`, then
`(∏ i ∈ s, ‖z i‖) * M(∏ i ∈ s, (X - C (z i)⁻¹)) = M(∏ i ∈ s, (X - C (z i)))`. -/
theorem mahlerMeasure_prod_X_sub_C_inv {ι : Type*} (s : Finset ι) {z : ι → ℂ}
    (hz : ∀ i ∈ s, z i ≠ 0) :
    (∏ i ∈ s, ‖z i‖) * (∏ i ∈ s, (X - C (z i)⁻¹)).mahlerMeasure =
      (∏ i ∈ s, (X - C (z i))).mahlerMeasure := by
  rw [mahlerMeasure_prod_X_sub_C, mahlerMeasure_prod_X_sub_C, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hpos : 0 < ‖z i‖ := norm_pos_iff.mpr (hz i hi)
  rw [norm_inv, mul_max_of_nonneg _ _ hpos.le, mul_one, mul_inv_cancel₀ hpos.ne', max_comm]

/-- Reciprocal root invariance for monic split polynomials whose roots satisfy
`∏ i ∈ s, ‖z i‖ = 1`. -/
theorem mahlerMeasure_prod_X_sub_C_inv_eq_of_prod_norm_eq_one {ι : Type*} (s : Finset ι)
    {z : ι → ℂ} (hprod : ∏ i ∈ s, ‖z i‖ = 1) :
    (∏ i ∈ s, (X - C (z i)⁻¹)).mahlerMeasure = (∏ i ∈ s, (X - C (z i))).mahlerMeasure := by
  have hz : ∀ i ∈ s, z i ≠ 0 := by
    intro i hi hzi
    have h0 : ∏ j ∈ s, ‖z j‖ = 0 := Finset.prod_eq_zero hi (by simp [hzi])
    linarith
  have h := mahlerMeasure_prod_X_sub_C_inv s hz
  rwa [hprod, one_mul] at h

private lemma max_one_norm_pow (z : ℂ) (k : ℕ) : max 1 ‖z ^ k‖ = max 1 ‖z‖ ^ k := by
  rw [norm_pow]
  rcases le_total 1 ‖z‖ with hz | hz
  · rw [max_eq_right hz, max_eq_right (one_le_pow₀ hz)]
  · rw [max_eq_left hz, max_eq_left (pow_le_one₀ (norm_nonneg z) hz), one_pow]

/-- Root-power degree scaling of `Polynomial.mahlerMeasure` on monic split polynomials:
`M(∏ i ∈ s, (X - C (z i ^ k))) = M(∏ i ∈ s, (X - C (z i))) ^ k`. -/
theorem mahlerMeasure_prod_X_sub_C_pow {ι : Type*} (s : Finset ι) (z : ι → ℂ) (k : ℕ) :
    (∏ i ∈ s, (X - C (z i ^ k))).mahlerMeasure =
      (∏ i ∈ s, (X - C (z i))).mahlerMeasure ^ k := by
  rw [mahlerMeasure_prod_X_sub_C, mahlerMeasure_prod_X_sub_C, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ max_one_norm_pow (z i) k

/-- Root-power degree scaling of `Polynomial.logMahlerMeasure` on monic split polynomials:
`m(∏ i ∈ s, (X - C (z i ^ k))) = k * m(∏ i ∈ s, (X - C (z i)))`. -/
theorem logMahlerMeasure_prod_X_sub_C_pow {ι : Type*} (s : Finset ι) (z : ι → ℂ) (k : ℕ) :
    (∏ i ∈ s, (X - C (z i ^ k))).logMahlerMeasure =
      (k : ℝ) * (∏ i ∈ s, (X - C (z i))).logMahlerMeasure := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure, logMahlerMeasure_eq_log_MahlerMeasure,
    mahlerMeasure_prod_X_sub_C_pow, Real.log_pow]

end RootBoundsReciprocalAndPow

section MultiplicativityAndGapTransfer

/-- Monotonicity of `Polynomial.mahlerMeasure` under right multiplication by a factor with
Mahler measure at least `1`. -/
theorem le_mahlerMeasure_mul_left {p q : ℂ[X]} (hq : 1 ≤ q.mahlerMeasure) :
    p.mahlerMeasure ≤ (p * q).mahlerMeasure := by
  rw [mahlerMeasure_mul]
  exact le_mul_of_one_le_right p.mahlerMeasure_nonneg hq

/-- Monotonicity of `Polynomial.mahlerMeasure` under left multiplication by a factor with
Mahler measure at least `1`. -/
theorem le_mahlerMeasure_mul_right {p q : ℂ[X]} (hp : 1 ≤ p.mahlerMeasure) :
    q.mahlerMeasure ≤ (p * q).mahlerMeasure := by
  rw [mahlerMeasure_mul]
  exact le_mul_of_one_le_left q.mahlerMeasure_nonneg hp

/-- A product of two complex polynomials with Mahler measures at least `1` has Mahler measure `1`
if and only if both factors have Mahler measure `1`. -/
theorem mahlerMeasure_mul_eq_one_iff {p q : ℂ[X]}
    (hp : 1 ≤ p.mahlerMeasure) (hq : 1 ≤ q.mahlerMeasure) :
    (p * q).mahlerMeasure = 1 ↔ p.mahlerMeasure = 1 ∧ q.mahlerMeasure = 1 := by
  constructor
  · intro hpq
    exact ⟨le_antisymm ((le_mahlerMeasure_mul_left hq).trans_eq hpq) hp,
      le_antisymm ((le_mahlerMeasure_mul_right hp).trans_eq hpq) hq⟩
  · rintro ⟨hp1, hq1⟩
    rw [mahlerMeasure_mul, hp1, hq1, mul_one]

/-- A product of two complex polynomials with Mahler measures at least `1` has vanishing
logarithmic Mahler measure if and only if both factors have vanishing logarithmic Mahler measure.
-/
theorem logMahlerMeasure_mul_eq_zero_iff {p q : ℂ[X]}
    (hp : 1 ≤ p.mahlerMeasure) (hq : 1 ≤ q.mahlerMeasure) :
    (p * q).logMahlerMeasure = 0 ↔ p.logMahlerMeasure = 0 ∧ q.logMahlerMeasure = 0 := by
  have h1 : ∀ {r : ℂ[X]}, 1 ≤ r.mahlerMeasure → (r.logMahlerMeasure = 0 ↔ r.mahlerMeasure = 1) := by
    intro r hr
    rw [logMahlerMeasure_eq_log_MahlerMeasure, Real.log_eq_zero]
    constructor
    · rintro (h | h | h) <;> linarith
    · intro h; exact Or.inr (Or.inl h)
  have hpq1 : 1 ≤ (p * q).mahlerMeasure := hp.trans (le_mahlerMeasure_mul_left hq)
  rw [h1 hpq1, h1 hp, h1 hq, mahlerMeasure_mul_eq_one_iff hp hq]

/-- Smyth–Lehmer gap transfer under right multiplication: if `θ ≤ p.mahlerMeasure` and
`1 ≤ q.mahlerMeasure`, then `θ ≤ (p * q).mahlerMeasure`. -/
theorem le_mahlerMeasure_mul_of_le_left {p q : ℂ[X]} {θ : ℝ}
    (hθ : θ ≤ p.mahlerMeasure) (hq : 1 ≤ q.mahlerMeasure) :
    θ ≤ (p * q).mahlerMeasure :=
  hθ.trans (le_mahlerMeasure_mul_left hq)

/-- Logarithmic Smyth–Lehmer gap transfer under right multiplication: if
`θ ≤ p.logMahlerMeasure` and `1 ≤ q.mahlerMeasure`, then `θ ≤ (p * q).logMahlerMeasure`. -/
theorem le_logMahlerMeasure_mul_of_le_left {p q : ℂ[X]} {θ : ℝ}
    (hθ : θ ≤ p.logMahlerMeasure) (hq : 1 ≤ q.mahlerMeasure) :
    θ ≤ (p * q).logMahlerMeasure := by
  by_cases hp : p = 0
  · simpa [hp] using hθ
  · have hq_ne : q ≠ 0 := by
      intro h
      rw [h, mahlerMeasure_zero] at hq
      linarith
    have hq_log : 0 ≤ q.logMahlerMeasure := by
      rw [logMahlerMeasure_eq_log_MahlerMeasure]
      exact Real.log_nonneg hq
    rw [logMahlerMeasure_mul_eq_add_logMahlerMeasure (mul_ne_zero hp hq_ne)]
    linarith

/-- Smyth–Lehmer dichotomy transfer across binary products: if `p` and `q` both have Mahler measure
at least `1` and each satisfies the gap dichotomy `M = 1 ∨ θ ≤ M`, then so does `p * q`. -/
theorem mahlerMeasure_mul_eq_one_or_le_of_gap {p q : ℂ[X]} {θ : ℝ}
    (hp : 1 ≤ p.mahlerMeasure) (hq : 1 ≤ q.mahlerMeasure)
    (hpg : p.mahlerMeasure = 1 ∨ θ ≤ p.mahlerMeasure)
    (hqg : q.mahlerMeasure = 1 ∨ θ ≤ q.mahlerMeasure) :
    (p * q).mahlerMeasure = 1 ∨ θ ≤ (p * q).mahlerMeasure := by
  rcases hpg with hp1 | hpθ
  · rcases hqg with hq1 | hqθ
    · exact Or.inl ((mahlerMeasure_mul_eq_one_iff hp hq).mpr ⟨hp1, hq1⟩)
    · exact Or.inr (hqθ.trans (le_mahlerMeasure_mul_right hp))
  · exact Or.inr (le_mahlerMeasure_mul_of_le_left hpθ hq)

/-- Smyth–Lehmer dichotomy transfer across finite products: if every factor `f i` (`i ∈ s`) has
Mahler measure at least `1` and satisfies `M(f i) = 1 ∨ θ ≤ M(f i)`, then so does `∏ i ∈ s, f i`.
-/
theorem mahlerMeasure_finset_prod_eq_one_or_le_of_gap {ι : Type*} (s : Finset ι)
    {f : ι → ℂ[X]} {θ : ℝ}
    (h1 : ∀ i ∈ s, 1 ≤ (f i).mahlerMeasure)
    (hgap : ∀ i ∈ s, (f i).mahlerMeasure = 1 ∨ θ ≤ (f i).mahlerMeasure) :
    (∏ i ∈ s, f i).mahlerMeasure = 1 ∨ θ ≤ (∏ i ∈ s, f i).mahlerMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert a s ha ih =>
    have ha1 : 1 ≤ (f a).mahlerMeasure := h1 a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ (∏ i ∈ s, f i).mahlerMeasure := by
      rw [mahlerMeasure_finset_prod]
      exact Finset.one_le_prod₀ fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)
    have hsgap := ih (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hgap i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha]
    exact mahlerMeasure_mul_eq_one_or_le_of_gap ha1 hs1
      (hgap a (Finset.mem_insert_self a s)) hsgap

end MultiplicativityAndGapTransfer

section Witnesses

/-- Concrete witness of a monic polynomial strictly exceeding Mahler measure `1`:
`(X - C 2).mahlerMeasure = 2`. -/
theorem mahlerMeasure_X_sub_C_two : (X - C (2 : ℂ)).mahlerMeasure = 2 := by
  rw [mahlerMeasure_X_sub_C]
  norm_num

/-- Concrete witness of a nonconstant monic polynomial with unit Mahler measure:
`(X ^ 2 - 1 : ℂ[X]).mahlerMeasure = 1`. -/
theorem mahlerMeasure_X_sq_sub_one : (X ^ 2 - 1 : ℂ[X]).mahlerMeasure = 1 := by
  have hfac : (X ^ 2 - 1 : ℂ[X]) = (X - C 1) * (X + C 1) := by
    simp only [map_one]
    ring
  rw [hfac, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_add_C]
  norm_num

end Witnesses

end Polynomial

namespace TauCeti

open NumberField

/-- **Kronecker 5-way characterization (`List.TFAE`) for algebraic numbers**: for an algebraic
element `x` of any field of characteristic zero, the following five conditions are equivalent:
1. `TauCeti.mahlerMeasure x = 1`;
2. `Real.log (TauCeti.mahlerMeasure x) = 0`;
3. `NumberField.absMulHeight₁ x = 1`;
4. `NumberField.absLogHeight₁ x = 0`;
5. `x = 0` or `x` is a root of unity (`∃ n : ℕ, 0 < n ∧ x ^ n = 1`). -/
theorem tfae_mahlerMeasure_eq_one {F : Type*} [Field F] [CharZero F] {x : F}
    (hx : IsAlgebraic ℚ x) :
    List.TFAE
      [mahlerMeasure x = 1,
       Real.log (mahlerMeasure x) = 0,
       absMulHeight₁ x = 1,
       absLogHeight₁ x = 0,
       x = 0 ∨ ∃ n : ℕ, 0 < n ∧ x ^ n = 1] := by
  have hM1 : 1 ≤ mahlerMeasure x := one_le_mahlerMeasure x
  have hH1 : 1 ≤ absMulHeight₁ x := one_le_absMulHeight₁ x
  have hd : (minpoly ℚ x).natDegree ≠ 0 := (minpoly.natDegree_pos hx.isIntegral).ne'
  tfae_have 1 ↔ 2 := by
    rw [Real.log_eq_zero]
    constructor
    · intro h; exact Or.inr (Or.inl h)
    · rintro (h | h | h) <;> linarith
  tfae_have 1 ↔ 3 := by
    rw [mahlerMeasure_eq_absMulHeight₁_pow]
    constructor
    · intro h
      have h1 : absMulHeight₁ x ^ (minpoly ℚ x).natDegree = 1 ^ (minpoly ℚ x).natDegree := by
        simpa using h
      exact (pow_left_inj₀ (zero_le_one.trans hH1) zero_le_one hd).mp h1
    · intro h
      rw [h, one_pow]
  tfae_have 3 ↔ 4 := by
    rw [absLogHeight₁, Real.log_eq_zero]
    constructor
    · intro h; exact Or.inr (Or.inl h)
    · rintro (h | h | h) <;> linarith
  tfae_have 1 ↔ 5 := mahlerMeasure_eq_one_iff hx
  tfae_finish

/-- Strict-positivity 5-way characterization (`List.TFAE`) for algebraic numbers: for an algebraic
element `x` of any field of characteristic zero, the conditions `1 < TauCeti.mahlerMeasure x`,
`0 < Real.log (TauCeti.mahlerMeasure x)`, `1 < NumberField.absMulHeight₁ x`,
`0 < NumberField.absLogHeight₁ x`, and `x ≠ 0 ∧ ∀ n : ℕ, 0 < n → x ^ n ≠ 1` are equivalent. -/
theorem tfae_one_lt_mahlerMeasure {F : Type*} [Field F] [CharZero F] {x : F}
    (hx : IsAlgebraic ℚ x) :
    List.TFAE
      [1 < mahlerMeasure x,
       0 < Real.log (mahlerMeasure x),
       1 < absMulHeight₁ x,
       0 < absLogHeight₁ x,
       x ≠ 0 ∧ ∀ n : ℕ, 0 < n → x ^ n ≠ 1] := by
  have hM1 : 1 ≤ mahlerMeasure x := one_le_mahlerMeasure x
  have hH1 : 1 ≤ absMulHeight₁ x := one_le_absMulHeight₁ x
  have htfae := tfae_mahlerMeasure_eq_one hx
  have hM_lt : 1 < mahlerMeasure x ↔ mahlerMeasure x ≠ 1 :=
    ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne hM1 h.symm⟩
  have hH_lt : 1 < absMulHeight₁ x ↔ absMulHeight₁ x ≠ 1 :=
    ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne hH1 h.symm⟩
  tfae_have 1 ↔ 2 := (Real.log_pos_iff (zero_le_one.trans hM1)).symm
  tfae_have 1 ↔ 3 := hM_lt.trans ((not_congr (htfae.out 1 3)).trans hH_lt.symm)
  tfae_have 3 ↔ 4 := by
    rw [absLogHeight₁, Real.log_pos_iff (zero_le_one.trans hH1)]
  tfae_have 1 ↔ 5 := by
    rw [hM_lt, ne_eq, mahlerMeasure_eq_one_iff hx]
    push Not
    rfl
  tfae_finish

end TauCeti
