/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.PolycyclicGeneratorMatrix
public import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

import PaperLib.InformationTheory.Coding.SingletonBound

/-!
# Polynomial Multiplicative Orders and Polycyclic Parity-Check Matrices

This module develops the multiplicative order `PaperLib.Polynomial.polyPeriod` of polynomials over
a field, parity-check matrix presentations `PaperLib.Coding.polycyclicParityCheckMatrix` for
polycyclic codes, a parity-check column characterization of exact minimum Hamming distance, and
concrete binary witnesses over `ZMod 2`. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Polynomial.polyPeriod`: multiplicative order of a polynomial `f : F[X]` over a field
  `F` (totalized to `0` at `f = 0`, and factoring out `X ^ f.natTrailingDegree` when `f ≠ 0`).
* `PaperLib.Coding.polycyclicParityCheckMatrix`: the `k × n` parity-check matrix attached to a
  factorization `h * g = X ^ e - 1`.

## Main results

* `PaperLib.Polynomial.polyPeriod_dvd_iff_dvd_X_pow_sub_one`,
  `PaperLib.Polynomial.polyPeriod_eq_iff`,
  `PaperLib.Polynomial.polyPeriod_mul_of_isCoprime`,
  `PaperLib.Polynomial.polyPeriod_pow_of_irreducible`,
  `PaperLib.Polynomial.polyPeriod_pow_prime_pow`: divisibility, least-exponent, coprime-LCM, and
  finite-field prime-power laws for `polyPeriod`.
* `PaperLib.Coding.linearIndependent_row_polycyclicParityCheckMatrix`,
  `PaperLib.Coding.isParityCheckMatrix_polycyclicParityCheckMatrix`,
  `PaperLib.Coding.isParityCheckMatrix_polycyclicParityCheckMatrix_polyPeriod`: row linear
  independence and parity-check matrix characterization for polycyclic codes.
* `PaperLib.LinearCode.hammingMinDist_eq_iff_linearIndependent_col_finset`: parity-check column
  criterion for exact minimum Hamming distance.
* `PaperLib.Coding.isPolycyclicCode_genPoly_X_sq_add_one_zmod_two`,
  `PaperLib.Coding.not_isCyclicCode_genPoly_X_sq_add_one_zmod_two`,
  `PaperLib.Coding.hammingMinDist_genPoly_X_sq_add_one_zmod_two`,
  `PaperLib.Coding.polyPeriod_X_sq_add_one_zmod_two`,
  `PaperLib.Coding.polyPeriod_X_add_one_cube_zmod_two`,
  `PaperLib.Coding.polyPeriod_X_sq_mul_X_add_one_zmod_two`: concrete binary witnesses over `ZMod 2`.

## References

* S. R. López-Permouth, B. R. Parra-Avila, and S. Szabo, *Dual generalizations of the concept of
  cyclicity of codes*, Advances in Mathematics of Communications (2009),
  `doi:10.3934/amc.2009.3.227`.
* A. N. Alahmadi, S. T. Dougherty, A. Leroy, and P. Solé, *On the duality and the direction of
  polycyclic codes*, Advances in Mathematics of Communications (2016),
  `doi:10.3934/amc.2016049`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  Amsterdam, 1977, `doi:10.1016/s0924-6509(08)x7030-8`, ISBN 0-444-85193-3.
* R. M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511808968`, ISBN 0-521-84504-1.

## Tags

coding theory, polycyclic code, parity-check matrix, polynomial multiplicative order, Hamming
distance
-/

public section

open Coding Finset Matrix Polynomial TauCeti

/-! ### 1. Multiplicative order of polynomials over a field -/

namespace PaperLib.Polynomial

section PolyPeriod

private lemma mul_divByMonic_X_pow_natTrailingDegree {F : Type*} [Field F] (f : F[X]) :
    X ^ f.natTrailingDegree * (f /ₘ X ^ f.natTrailingDegree) = f := by
  have hdvd : X ^ f.natTrailingDegree ∣ f :=
    X_pow_dvd_iff.mpr fun _ hi ↦ coeff_eq_zero_of_lt_natTrailingDegree hi
  have hadd := modByMonic_add_div f (X ^ f.natTrailingDegree)
  rwa [(modByMonic_eq_zero_iff_dvd (monic_X_pow _)).mpr hdvd, zero_add] at hadd

/-- For any nonzero `f : F[X]` over a field `F`, `(f /ₘ X ^ f.natTrailingDegree).eval 0 ≠ 0`. -/
theorem eval_zero_divByMonic_X_pow_natTrailingDegree {F : Type*} [Field F] {f : F[X]}
    (hf : f ≠ 0) : (f /ₘ X ^ f.natTrailingDegree).eval 0 ≠ 0 := by
  have htc : f.trailingCoeff =
      (X ^ f.natTrailingDegree * (f /ₘ X ^ f.natTrailingDegree)).coeff f.natTrailingDegree := by
    rw [trailingCoeff, mul_divByMonic_X_pow_natTrailingDegree]
  rw [coeff_X_pow_mul'] at htc
  split_ifs at htc
  · rw [Nat.sub_self, coeff_zero_eq_eval_zero] at htc
    exact htc ▸ trailingCoeff_ne_zero.mpr hf
  · exact absurd le_rfl ‹_›

/-- The **multiplicative order** `polyPeriod f` of `f : F[X]` over a field `F`. -/
@[expose]
noncomputable def polyPeriod {F : Type*} [Field F] (f : F[X]) : ℕ :=
  @dite ℕ (f = 0) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun hf ↦ orderOf (quotientXUnit (f /ₘ X ^ f.natTrailingDegree) 1
      (eval_zero_divByMonic_X_pow_natTrailingDegree hf)))

/-- Defining equation for `PaperLib.Polynomial.polyPeriod`. -/
theorem polyPeriod_def {F : Type*} [Field F] (f : F[X]) :
    polyPeriod f = @dite ℕ (f = 0) (Classical.propDecidable _) (fun _ ↦ 0)
      (fun hf ↦ orderOf (quotientXUnit (f /ₘ X ^ f.natTrailingDegree) 1
        (eval_zero_divByMonic_X_pow_natTrailingDegree hf))) := (rfl)

/-- `polyPeriod 0 = 0`. -/
@[simp]
theorem polyPeriod_zero {F : Type*} [Field F] : polyPeriod (0 : F[X]) = 0 := by
  rw [polyPeriod_def]; exact dite_eq_left (c := (0 : F[X]) = 0) rfl

private lemma polyPeriod_of_ne_zero {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) :
    polyPeriod f = orderOf (quotientXUnit (f /ₘ X ^ f.natTrailingDegree) 1
      (eval_zero_divByMonic_X_pow_natTrailingDegree hf)) := by
  rw [polyPeriod_def]; exact dite_eq_right (c := f = 0) hf

/-- When `f.eval 0 ≠ 0`, `polyPeriod f = orderOf (quotientXUnit f 1 hf0)`. -/
theorem polyPeriod_of_eval_zero_ne_zero {F : Type*} [Field F] {f : F[X]} (hf0 : f.eval 0 ≠ 0) :
    polyPeriod f = orderOf (quotientXUnit f 1 hf0) := by
  have hf : f ≠ 0 := fun h ↦ hf0 (by simp [h])
  have hntd : f.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (coeff_zero_eq_eval_zero f ▸ hf0))
  rw [polyPeriod_of_ne_zero hf]
  refine orderOf_quotientXUnit_one_of_associated (Associated.of_eq ?_) _ hf0
  rw [hntd, pow_zero, divByMonic_one]

/-- Over a finite field `F`, every nonzero polynomial `f : F[X]` has `0 < polyPeriod f`. -/
theorem polyPeriod_pos {F : Type*} [Field F] [Finite F] {f : F[X]} (hf : f ≠ 0) :
    0 < polyPeriod f := by rw [polyPeriod_of_ne_zero hf]; exact orderOf_quotientXUnit_pos 1 _

/-- When `f.eval 0 ≠ 0`, `polyPeriod f ∣ k` if and only if `f ∣ X ^ k - 1`. -/
theorem polyPeriod_dvd_iff_dvd_X_pow_sub_one {F : Type*} [Field F] {f : F[X]}
    (hf0 : f.eval 0 ≠ 0) (k : ℕ) : polyPeriod f ∣ k ↔ f ∣ X ^ k - 1 := by
  rw [polyPeriod_of_eval_zero_ne_zero hf0, orderOf_quotientXUnit_dvd_iff, pow_one]

/-- Every polynomial `f : F[X]` with `f.eval 0 ≠ 0` divides `X ^ polyPeriod f - 1`. -/
theorem dvd_X_pow_polyPeriod_sub_one {F : Type*} [Field F] {f : F[X]} (hf0 : f.eval 0 ≠ 0) :
    f ∣ X ^ polyPeriod f - 1 :=
  (polyPeriod_dvd_iff_dvd_X_pow_sub_one hf0 (polyPeriod f)).mp dvd_rfl

/-- Over a finite field `F`, when `f.eval 0 ≠ 0`, `polyPeriod f = j` if and only if `j` is the
least positive natural number such that `f ∣ X ^ j - 1`. -/
theorem polyPeriod_eq_iff {F : Type*} [Field F] [Finite F] {f : F[X]} (hf0 : f.eval 0 ≠ 0)
    {j : ℕ} :
    polyPeriod f = j ↔ 1 ≤ j ∧ f ∣ X ^ j - 1 ∧ ∀ i, 1 ≤ i → i < j → ¬ f ∣ X ^ i - 1 := by
  rw [polyPeriod_of_eval_zero_ne_zero hf0, orderOf_quotientXUnit_one_eq_iff hf0]
  simp_rw [← neg_sub (X ^ _ : F[X]) 1, dvd_neg]

/-- Multiplying on the left by `X ^ m` preserves `polyPeriod`. -/
@[simp]
theorem polyPeriod_X_pow_mul {F : Type*} [Field F] (m : ℕ) (f : F[X]) :
    polyPeriod (X ^ m * f) = polyPeriod f := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hmf : X ^ m * f ≠ 0 := mul_ne_zero (pow_ne_zero m X_ne_zero) hf
    rw [polyPeriod_of_ne_zero hmf, polyPeriod_of_ne_zero hf]
    refine orderOf_quotientXUnit_one_of_associated (Associated.of_eq ?_) _ _
    have hntd : (X ^ m * f).natTrailingDegree = m + f.natTrailingDegree := by
      apply le_antisymm
      · apply natTrailingDegree_le_of_ne_zero; rw [coeff_X_pow_mul']
        simpa [trailingCoeff] using trailingCoeff_ne_zero.mpr hf
      · apply le_natTrailingDegree hmf; intro d hd; rw [coeff_X_pow_mul']
        split_ifs with hmd
        · exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
        · rfl
    have hmul : 0 + X ^ (m + f.natTrailingDegree) * (f /ₘ X ^ f.natTrailingDegree) =
        X ^ m * f := by rw [zero_add, pow_add, mul_assoc, mul_divByMonic_X_pow_natTrailingDegree]
    have hlt : (0 : F[X]).degree < (X ^ (m + f.natTrailingDegree) : F[X]).degree := by
      rw [degree_zero, degree_X_pow]; exact WithBot.bot_lt_coe _
    rw [hntd]
    exact (div_modByMonic_unique (f /ₘ X ^ f.natTrailingDegree) 0
      (monic_X_pow _) ⟨hmul, hlt⟩).1

/-- Multiplying on the right by `X ^ m` preserves `polyPeriod`. -/
@[simp]
theorem polyPeriod_mul_X_pow {F : Type*} [Field F] (f : F[X]) (m : ℕ) :
    polyPeriod (f * X ^ m) = polyPeriod f := by rw [mul_comm, polyPeriod_X_pow_mul]

/-- `polyPeriod 1 = 1`. -/
@[simp]
theorem polyPeriod_one {F : Type*} [Field F] : polyPeriod (1 : F[X]) = 1 := by
  have h10 : (1 : F[X]).eval 0 ≠ 0 := by simp
  have hC1 : (C (1 : F)).eval 0 ≠ 0 := by simp
  rw [polyPeriod_of_eval_zero_ne_zero h10,
    orderOf_quotientXUnit_one_of_associated (Associated.of_eq C_1.symm) h10 hC1,
    orderOf_quotientXUnit_one_C one_ne_zero]

/-- `polyPeriod (X ^ m) = 1` for every `m : ℕ`. -/
@[simp]
theorem polyPeriod_X_pow {F : Type*} [Field F] (m : ℕ) : polyPeriod (X ^ m : F[X]) = 1 := by
  rw [← mul_one (X ^ m : F[X]), polyPeriod_X_pow_mul, polyPeriod_one]

/-- `polyPeriod X = 1`. -/
@[simp]
theorem polyPeriod_X {F : Type*} [Field F] : polyPeriod (X : F[X]) = 1 := by
  simpa using polyPeriod_X_pow (F := F) 1

/-- Divisibility monotonicity: if `g ∣ f` in `F[X]`, then `polyPeriod g ∣ polyPeriod f`. -/
theorem polyPeriod_dvd_of_dvd {F : Type*} [Field F] {f g : F[X]} (h : g ∣ f) :
    polyPeriod g ∣ polyPeriod f := by
  by_cases hf : f = 0
  · rw [hf, polyPeriod_zero]; exact dvd_zero _
  · have hg : g ≠ 0 := fun h0 ↦ hf (zero_dvd_iff.mp (h0 ▸ h))
    set f₀ := f /ₘ X ^ f.natTrailingDegree; set g₀ := g /ₘ X ^ g.natTrailingDegree
    have hg₀_dvd_f : g₀ ∣ X ^ f.natTrailingDegree * f₀ :=
      (dvd_mul_left g₀ (X ^ g.natTrailingDegree)).trans
        ((mul_divByMonic_X_pow_natTrailingDegree g).symm ▸
          (mul_divByMonic_X_pow_natTrailingDegree f).symm ▸ h)
    have hnot_X_dvd : ¬ (X : F[X]) ∣ g₀ := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact eval_zero_divByMonic_X_pow_natTrailingDegree hg
    have hg₀_dvd_f₀ : g₀ ∣ f₀ :=
      (irreducible_X.coprime_iff_not_dvd.mpr hnot_X_dvd).symm.pow_right.dvd_of_dvd_mul_left
        hg₀_dvd_f
    rw [polyPeriod_of_ne_zero hg, polyPeriod_of_ne_zero hf]
    exact orderOf_quotientXUnit_one_dvd_of_dvd hg₀_dvd_f₀
      (eval_zero_divByMonic_X_pow_natTrailingDegree hf)
      (eval_zero_divByMonic_X_pow_natTrailingDegree hg)

private lemma polyPeriod_eq_one_of_isUnit {F : Type*} [Field F] {u : F[X]} (hu : IsUnit u) :
    polyPeriod u = 1 :=
  Nat.eq_one_of_dvd_one ((polyPeriod_one (F := F)) ▸ polyPeriod_dvd_of_dvd hu.dvd)

/-- Associated polynomials over `F` have the same `polyPeriod`. -/
theorem polyPeriod_of_associated {F : Type*} [Field F] {f g : F[X]} (h : Associated f g) :
    polyPeriod f = polyPeriod g :=
  Nat.dvd_antisymm (polyPeriod_dvd_of_dvd h.dvd) (polyPeriod_dvd_of_dvd h.symm.dvd)

/-- Scaling a polynomial by a nonzero constant `c : F` preserves `polyPeriod`. -/
@[simp]
theorem polyPeriod_C_mul {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (f : F[X]) :
    polyPeriod (C c * f) = polyPeriod f :=
  polyPeriod_of_associated (associated_unit_mul_left f (C c) (isUnit_C.mpr hc.isUnit))

/-- For coprime polynomials `f, g : F[X]`,
`polyPeriod (f * g) = Nat.lcm (polyPeriod f) (polyPeriod g)`. -/
theorem polyPeriod_mul_of_isCoprime {F : Type*} [Field F] {f g : F[X]} (hcop : IsCoprime f g) :
    polyPeriod (f * g) = Nat.lcm (polyPeriod f) (polyPeriod g) := by
  by_cases hf : f = 0
  · subst hf; obtain ⟨u, rfl⟩ := isCoprime_zero_left.mp hcop
    simp [polyPeriod_eq_one_of_isUnit u.isUnit]
  · by_cases hg : g = 0
    · subst hg; obtain ⟨u, rfl⟩ := isCoprime_zero_right.mp hcop
      simp [polyPeriod_eq_one_of_isUnit u.isUnit]
    · set f₀ := f /ₘ X ^ f.natTrailingDegree; set g₀ := g /ₘ X ^ g.natTrailingDegree
      have hf₀_eval := eval_zero_divByMonic_X_pow_natTrailingDegree hf
      have hg₀_eval := eval_zero_divByMonic_X_pow_natTrailingDegree hg
      have hf₀_dvd : f₀ ∣ f := ⟨X ^ f.natTrailingDegree, by
        rw [mul_comm]; exact (mul_divByMonic_X_pow_natTrailingDegree f).symm⟩
      have hg₀_dvd : g₀ ∣ g := ⟨X ^ g.natTrailingDegree, by
        rw [mul_comm]; exact (mul_divByMonic_X_pow_natTrailingDegree g).symm⟩
      have hcop₀ : IsCoprime f₀ g₀ :=
        (hcop.of_isCoprime_of_dvd_left hf₀_dvd).of_isCoprime_of_dvd_right hg₀_dvd
      have hfg_eq : f * g = X ^ (f.natTrailingDegree + g.natTrailingDegree) * (f₀ * g₀) := by
        calc f * g = (X ^ f.natTrailingDegree * f₀) * (X ^ g.natTrailingDegree * g₀) := by
                rw [mul_divByMonic_X_pow_natTrailingDegree, mul_divByMonic_X_pow_natTrailingDegree]
          _ = X ^ (f.natTrailingDegree + g.natTrailingDegree) * (f₀ * g₀) := by
                rw [pow_add]; ring
      have hfg₀_eval : (f₀ * g₀).eval 0 ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hf₀_eval hg₀_eval
      rw [hfg_eq, polyPeriod_X_pow_mul, polyPeriod_of_eval_zero_ne_zero hfg₀_eval,
        orderOf_quotientXUnit_one_mul_of_isCoprime hcop₀ hf₀_eval hg₀_eval,
        polyPeriod_of_ne_zero hf, polyPeriod_of_ne_zero hg]

/-- Over a finite field `F` of characteristic `p`,
`polyPeriod (P ^ e) = polyPeriod P * p ^ Nat.clog p e` for irreducible `P` with `P.eval 0 ≠ 0` and
`0 < e`. -/
theorem polyPeriod_pow_of_irreducible {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {P : F[X]} (hirr : Irreducible P) (hP0 : P.eval 0 ≠ 0) {e : ℕ} (he : 0 < e) :
    polyPeriod (P ^ e) = polyPeriod P * p ^ Nat.clog p e := by
  have hPe0 : (P ^ e).eval 0 ≠ 0 := by rw [eval_pow]; exact pow_ne_zero e hP0
  rw [polyPeriod_of_eval_zero_ne_zero hPe0, polyPeriod_of_eval_zero_ne_zero hP0,
    orderOf_quotientXUnit_one_pow e hP0 hPe0, orderOf_quotientXUnit hirr hP0 he]

/-- Over a finite field `F` of characteristic `p`, `polyPeriod (P ^ (p ^ t)) = polyPeriod P * p ^ t`
for irreducible `P` with `P.eval 0 ≠ 0`. -/
theorem polyPeriod_pow_prime_pow {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [CharP F p] {P : F[X]} (hirr : Irreducible P) (hP0 : P.eval 0 ≠ 0) (t : ℕ) :
    polyPeriod (P ^ (p ^ t)) = polyPeriod P * p ^ t := by
  have hp : p.Prime := Fact.out
  rw [polyPeriod_pow_of_irreducible hirr hP0 (pow_pos hp.pos t), Nat.clog_pow p t hp.one_lt]

end PolyPeriod

end PaperLib.Polynomial

/-! ### 2. Polycyclic parity-check matrices and minimum Hamming distance -/

namespace PaperLib.Coding

noncomputable section PolycyclicParityCheck

/-- The `k × n` parity-check matrix `polycyclicParityCheckMatrix R k n e h` attached to
`h * g = X ^ e - 1` (with `deg g = k`, `deg h = e - k`, and `n ≤ e`). -/
@[expose]
def polycyclicParityCheckMatrix (R : Type*) [Semiring R] (k n e : ℕ) (h : R[X]) :
    Matrix (Fin k) (Fin n) R :=
  Matrix.of fun (r : Fin k) (c : Fin n) ↦
    if (r : ℕ) ≤ (c : ℕ) ∧ (c : ℕ) - (r : ℕ) ≤ e - k then
      h.coeff (e - k - ((c : ℕ) - (r : ℕ))) else 0

/-- Defining equation for `PaperLib.Coding.polycyclicParityCheckMatrix`. -/
theorem polycyclicParityCheckMatrix_def (R : Type*) [Semiring R] (k n e : ℕ) (h : R[X]) :
    polycyclicParityCheckMatrix R k n e h = Matrix.of fun (r : Fin k) (c : Fin n) ↦
      if (r : ℕ) ≤ (c : ℕ) ∧ (c : ℕ) - (r : ℕ) ≤ e - k then
        h.coeff (e - k - ((c : ℕ) - (r : ℕ))) else 0 := (rfl)

/-- Entry evaluation of `polycyclicParityCheckMatrix R k n e h`. -/
@[simp, grind =]
theorem polycyclicParityCheckMatrix_apply {R : Type*} [Semiring R] (k n e : ℕ) (h : R[X])
    (r : Fin k) (c : Fin n) :
    polycyclicParityCheckMatrix R k n e h r c =
      if (r : ℕ) ≤ (c : ℕ) ∧ (c : ℕ) - (r : ℕ) ≤ e - k then
        h.coeff (e - k - ((c : ℕ) - (r : ℕ))) else 0 := (rfl)

private lemma monic_X_pow_sub_one {F : Type*} [Field F] {e : ℕ} (he : 1 ≤ e) :
    (X ^ e - 1 : F[X]).Monic := by
  simpa only [C_1] using monic_X_pow_sub_C (1 : F) (by omega : e ≠ 0)

private lemma natDegree_X_pow_sub_one {F : Type*} [Field F] (e : ℕ) :
    (X ^ e - 1 : F[X]).natDegree = e := by
  rw [← C_1, natDegree_X_pow_sub_C]

/-- Over a field `F`, when `k ≤ n`, `k ≤ e`, and `h.coeff (e - k) ≠ 0`, the rows of
`polycyclicParityCheckMatrix F k n e h` are `F`-linearly independent. -/
theorem linearIndependent_row_polycyclicParityCheckMatrix_of_coeff_ne_zero
    {F : Type*} [Field F] {k n e : ℕ} {h : F[X]} (hkn : k ≤ n) (hke : k ≤ e)
    (hh : h.coeff (e - k) ≠ 0) :
    LinearIndependent F (polycyclicParityCheckMatrix F k n e h).row := by
  rw [Fintype.linearIndependent_iff]; intro a ha; by_contra ha0
  have hex_r : ∃ r : Fin k, a r ≠ 0 := by
    by_contra hnot; exact ha0 fun r ↦ by_contra fun hr ↦ hnot ⟨r, hr⟩
  obtain ⟨r₀, hr₀⟩ := hex_r
  have hex : ∃ m, ∃ hm : m < k, a ⟨m, hm⟩ ≠ 0 := ⟨r₀.1, r₀.2, hr₀⟩
  classical
  let m₀ : ℕ := Nat.find hex
  obtain ⟨hm₀, ham₀⟩ := Nat.find_spec hex
  have hmin : ∀ m < m₀, ∀ hm : m < k, a ⟨m, hm⟩ = 0 := fun m hmm hm ↦
    by_contra fun hm_ne ↦ Nat.find_min hex hmm ⟨hm, hm_ne⟩
  let c₀ : Fin n := ⟨m₀, lt_of_lt_of_le hm₀ hkn⟩
  have hsum_zero : (∑ r : Fin k, a r • (polycyclicParityCheckMatrix F k n e h).row r) c₀ = 0 :=
    congrFun ha c₀
  rw [Finset.sum_apply] at hsum_zero
  have hsingle : (∑ r : Fin k, (a r • (polycyclicParityCheckMatrix F k n e h).row r) c₀) =
      a ⟨m₀, hm₀⟩ * h.coeff (e - k) := by
    rw [Finset.sum_eq_single ⟨m₀, hm₀⟩]
    · rw [Pi.smul_apply, Matrix.row_apply, polycyclicParityCheckMatrix_apply, smul_eq_mul]
      split_ifs with hcond
      · simp [c₀]
      · exact absurd ⟨le_rfl, Nat.le_sub_of_add_le (by
          simp only [c₀, Nat.sub_self, zero_add]; exact hke)⟩ hcond
    · intro r _ hr
      rw [Pi.smul_apply, Matrix.row_apply, polycyclicParityCheckMatrix_apply, smul_eq_mul]
      rcases lt_trichotomy (r : ℕ) m₀ with hlt | heq | hgt
      · rw [hmin r.1 hlt r.2, zero_mul]
      · exact absurd (Fin.ext heq) hr
      · split_ifs with hcond
        · exact absurd hcond.1 (not_le_of_gt hgt)
        · rw [mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  rw [hsingle] at hsum_zero
  exact ham₀ ((mul_eq_zero.mp hsum_zero).resolve_right hh)

/-- Over a field `F`, when `f.Monic`, `f.natDegree = n`, `g ∣ f`, `g.natDegree = k`,
`h * g = X ^ e - 1`, and `1 ≤ e`, the rows of `polycyclicParityCheckMatrix F k n e h` are
`F`-linearly independent. -/
theorem linearIndependent_row_polycyclicParityCheckMatrix {F : Type*} [Field F]
    {f g h : F[X]} {k n e : ℕ} (hf : f.Monic) (hfn : f.natDegree = n)
    (hgf : g ∣ f) (hgk : g.natDegree = k) (hhg : h * g = X ^ e - 1) (he : 1 ≤ e) :
    LinearIndependent F (polycyclicParityCheckMatrix F k n e h).row := by
  have hkn : k ≤ n := hgk ▸ hfn ▸ natDegree_le_of_dvd hgf hf.ne_zero
  have hXe_mon : (X ^ e - 1 : F[X]).Monic := monic_X_pow_sub_one he
  have hh0 : h ≠ 0 := fun h0 ↦ hXe_mon.ne_zero (by simpa [h0] using hhg.symm)
  have hg0 : g ≠ 0 := fun h0 ↦ hXe_mon.ne_zero (by simpa [h0] using hhg.symm)
  have hdeg_sum : h.natDegree + k = e := by
    rw [← hgk, ← natDegree_mul hh0 hg0, hhg, natDegree_X_pow_sub_one]
  exact linearIndependent_row_polycyclicParityCheckMatrix_of_coeff_ne_zero hkn (by omega)
    (by rw [show e - k = h.natDegree by omega]; exact leadingCoeff_ne_zero.mpr hh0)

private lemma mulVec_polycyclicParityCheckMatrix_apply {F : Type*} [Field F]
    {k n e : ℕ} {h : F[X]} (hh_deg : h.natDegree ≤ e - k) (x : Fin n → F) (r : Fin k) :
    (polycyclicParityCheckMatrix F k n e h *ᵥ x) r =
      (h * codewordToPoly x).coeff (e - k + (r : ℕ)) := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
  rw [mul_comm h, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  let fTerm : ℕ → F := fun m ↦
    if hm : m < n then polycyclicParityCheckMatrix F k n e h r ⟨m, hm⟩ * x ⟨m, hm⟩ else 0
  have hterm_eq : ∀ m ∈ Finset.range (e - k + (r : ℕ)).succ,
      (codewordToPoly x).coeff m * h.coeff (e - k + (r : ℕ) - m) = fTerm m := by
    intro m hm; rw [Finset.mem_range] at hm
    by_cases hmn : m < n
    · have hcx : (codewordToPoly x).coeff m = x ⟨m, hmn⟩ := coeff_codewordToPoly x ⟨m, hmn⟩
      rw [hcx]; dsimp only [fTerm]; rw [dite_eq_left hmn, polycyclicParityCheckMatrix_apply]
      dsimp only; split_ifs with hcond
      · rw [mul_comm]; congr 2; omega
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_mul]
    · rw [coeff_codewordToPoly_of_ge x (Nat.not_lt.mp hmn), zero_mul]
      dsimp only [fTerm]; rw [dite_eq_right hmn]
  have hsum_congr :
      (∑ m ∈ Finset.range (e - k + (r : ℕ)).succ,
        (codewordToPoly x).coeff m * h.coeff (e - k + (r : ℕ) - m)) =
      ∑ m ∈ Finset.range (e - k + (r : ℕ)).succ, fTerm m := Finset.sum_congr rfl hterm_eq
  let N := max n (e - k + (r : ℕ)).succ
  have hsum_n : (∑ i : Fin n, polycyclicParityCheckMatrix F k n e h r i * x i) =
      ∑ m ∈ Finset.range N, fTerm m := by
    have h_eq : (∑ i : Fin n, polycyclicParityCheckMatrix F k n e h r i * x i) =
        ∑ i : Fin n, fTerm (i : ℕ) :=
      Finset.sum_congr rfl fun c _ ↦ by dsimp only [fTerm]; rw [dite_eq_left c.2]
    rw [h_eq, Fin.sum_univ_eq_sum_range fTerm n]
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun m _ hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    dsimp only [fTerm]; exact dite_eq_right (Nat.not_lt.mpr hm)
  have hsum_ek : (∑ m ∈ Finset.range (e - k + (r : ℕ)).succ, fTerm m) =
      ∑ m ∈ Finset.range N, fTerm m := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun m _ hm ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hm
    dsimp only [fTerm]; split_ifs with hmn
    · rw [polycyclicParityCheckMatrix_apply]; dsimp only; split_ifs with hcond
      · exact absurd hcond.2 (by omega)
      · exact zero_mul _
    · rfl
  rw [hsum_congr, hsum_n, hsum_ek]

/-- Over a field `F`, when `f.Monic`, `f.natDegree = n`, `1 ≤ n`, `g ∣ f`, `g.natDegree = k`,
`h * g = X ^ e - 1`, `1 ≤ e`, and `n ≤ e`, `polycyclicParityCheckMatrix F k n e h` is a
parity-check matrix for `cyclicCodeOfGenPoly n g`. -/
theorem isParityCheckMatrix_polycyclicParityCheckMatrix {F : Type*} [Field F]
    {f g h : F[X]} {k n e : ℕ} (hf : f.Monic) (hfn : f.natDegree = n) (hn : 1 ≤ n)
    (hgf : g ∣ f) (hgk : g.natDegree = k) (hhg : h * g = X ^ e - 1) (he : 1 ≤ e)
    (hne : n ≤ e) :
    (cyclicCodeOfGenPoly n g).IsParityCheckMatrix (polycyclicParityCheckMatrix F k n e h) := by
  -- Step 1: Establish degree bounds for `g`, `h`, and `X ^ e - 1`.
  have : NeZero n := ⟨by omega⟩
  have hkn : k ≤ n := hgk ▸ hfn ▸ natDegree_le_of_dvd hgf hf.ne_zero
  have hXe_mon : (X ^ e - 1 : F[X]).Monic := monic_X_pow_sub_one he
  have hXe_deg : (X ^ e - 1 : F[X]).natDegree = e := natDegree_X_pow_sub_one e
  have hXe_deg' : (X ^ e - 1 : F[X]).degree = (e : WithBot ℕ) := by
    rw [degree_eq_natDegree hXe_mon.ne_zero, hXe_deg]
  have hh0 : h ≠ 0 := fun h0 ↦ hXe_mon.ne_zero (by simpa [h0] using hhg.symm)
  have hg0 : g ≠ 0 := fun h0 ↦ hXe_mon.ne_zero (by simpa [h0] using hhg.symm)
  have hh_deg : h.natDegree ≤ e - k := by
    have hsum : h.natDegree + k = e := by
      rw [← hgk, ← natDegree_mul hh0 hg0, hhg, hXe_deg]
    omega
  rw [LinearCode.isParityCheckMatrix_iff_mem]; intro x
  rw [mem_cyclicCodeOfGenPoly, funext_iff]
  simp_rw [Pi.zero_apply, mulVec_polycyclicParityCheckMatrix_apply hh_deg]
  constructor
  · -- Step 2: Forward direction from `p(x) = g * q`.
    rintro ⟨q, hq⟩ r
    have hmul : h * codewordToPoly x = X ^ e * q - q := by
      calc h * codewordToPoly x = (h * g) * q := by rw [hq]; ring
        _ = X ^ e * q - q := by rw [hhg]; ring
    rw [hmul, coeff_sub, coeff_X_pow_mul']
    split_ifs with hle
    · exact absurd hle (by omega)
    · rw [zero_sub, neg_eq_zero]
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hx_deg : (g * q).natDegree < n := hq ▸ natDegree_codewordToPoly_lt x
        rw [natDegree_mul hg0 hq0, hgk] at hx_deg
        exact coeff_eq_zero_of_natDegree_lt (by omega)
  · -- Step 3: Converse direction via Euclidean division of `h * p(x)` by `X ^ e - 1`.
    intro hzero
    set s : F[X] := (h * codewordToPoly x) %ₘ (X ^ e - 1)
    set t : F[X] := (h * codewordToPoly x) /ₘ (X ^ e - 1)
    have hdiv : s + (X ^ e - 1) * t = h * codewordToPoly x :=
      modByMonic_add_div (h * codewordToPoly x) (X ^ e - 1)
    have hs_deg_e : s.degree < (e : WithBot ℕ) :=
      hXe_deg' ▸ degree_modByMonic_lt _ hXe_mon
    have ht_zero_coeff : ∀ r : Fin k, ((X ^ e - 1) * t).coeff (e - k + (r : ℕ)) = 0 := by
      intro r; rw [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul']
      split_ifs with hle
      · exact absurd hle (by omega)
      · rw [zero_sub, neg_eq_zero]
        by_cases ht0 : t = 0
        · simp [ht0]
        · have hs_lt_prod : s.degree < ((X ^ e - 1) * t).degree := by
            rw [degree_eq_natDegree (mul_ne_zero hXe_mon.ne_zero ht0),
              natDegree_mul hXe_mon.ne_zero ht0, hXe_deg]
            exact hs_deg_e.trans_le (Nat.cast_le.mpr (Nat.le_add_right e t.natDegree))
          have hdeg_lhs : (s + (X ^ e - 1) * t).natDegree = e + t.natDegree := by
            rw [natDegree_add_eq_right_of_degree_lt hs_lt_prod,
              natDegree_mul hXe_mon.ne_zero ht0, hXe_deg]
          have hdeg_rhs : (h * codewordToPoly x).natDegree ≤ (e - k) + (n - 1) := by
            have hx_deg : (codewordToPoly x).natDegree ≤ n - 1 :=
              Nat.le_sub_one_of_lt (natDegree_codewordToPoly_lt x)
            exact natDegree_mul_le.trans (by omega)
          rw [hdiv] at hdeg_lhs
          exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hs_deg_ek : s.degree < ((e - k : ℕ) : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]; intro m hm
      by_cases hme : m < e
      · have hmk : m - (e - k) < k := by omega
        have hm_eq : e - k + (⟨m - (e - k), hmk⟩ : Fin k).1 = m := by dsimp; omega
        have hcoeff_s : s.coeff m =
            (h * codewordToPoly x).coeff m - ((X ^ e - 1) * t).coeff m := by
          rw [← hdiv, coeff_add]; ring
        rw [hcoeff_s, ← hm_eq, hzero ⟨m - (e - k), hmk⟩, ht_zero_coeff ⟨m - (e - k), hmk⟩,
          sub_self]
      · exact coeff_eq_zero_of_degree_lt
          (hs_deg_e.trans_le (Nat.cast_le.mpr (Nat.not_lt.mp hme)))
    -- Step 4: Degree comparison forces `p(x) = g * t`.
    have hmul_g : (X ^ e - 1) * (codewordToPoly x - g * t) = g * s := by
      calc (X ^ e - 1) * (codewordToPoly x - g * t)
          = (h * g) * codewordToPoly x - g * ((X ^ e - 1) * t) := by rw [hhg]; ring
        _ = g * (h * codewordToPoly x - (X ^ e - 1) * t) := by ring
        _ = g * s := by rw [← hdiv]; ring
    have hsub_zero : codewordToPoly x - g * t = 0 := by
      by_contra hne_sub
      have hgs_ne : g * s ≠ 0 := hmul_g ▸ mul_ne_zero hXe_mon.ne_zero hne_sub
      have hs0 : s ≠ 0 := right_ne_zero_of_mul hgs_ne
      have hdeg_gs : (g * s).degree < (e : WithBot ℕ) := by
        rw [degree_eq_natDegree hgs_ne, natDegree_mul hg0 hs0, hgk]
        exact Nat.cast_lt.mpr (by
          have := (natDegree_lt_iff_degree_lt hs0).mpr hs_deg_ek; omega)
      have hdeg_lhs : (e : WithBot ℕ) ≤ ((X ^ e - 1) * (codewordToPoly x - g * t)).degree := by
        rw [degree_eq_natDegree (mul_ne_zero hXe_mon.ne_zero hne_sub),
          natDegree_mul hXe_mon.ne_zero hne_sub, hXe_deg]
        exact Nat.cast_le.mpr (Nat.le_add_right e _)
      exact not_lt_of_ge hdeg_lhs (hmul_g ▸ hdeg_gs)
    exact ⟨t, sub_eq_zero.mp hsub_zero⟩

/-- Variant of `isParityCheckMatrix_polycyclicParityCheckMatrix` where `n ≤ e` is deduced from
`f ∣ X ^ e - 1`. -/
theorem isParityCheckMatrix_polycyclicParityCheckMatrix_of_dvd {F : Type*} [Field F]
    {f g h : F[X]} {k n e : ℕ} (hf : f.Monic) (hfn : f.natDegree = n) (hn : 1 ≤ n)
    (hgf : g ∣ f) (hgk : g.natDegree = k) (hhg : h * g = X ^ e - 1) (he : 1 ≤ e)
    (hfe : f ∣ X ^ e - 1) :
    (cyclicCodeOfGenPoly n g).IsParityCheckMatrix (polycyclicParityCheckMatrix F k n e h) := by
  have hXe_mon : (X ^ e - 1 : F[X]).Monic := monic_X_pow_sub_one he
  have hne : n ≤ e := by
    calc n = f.natDegree := hfn.symm
      _ ≤ (X ^ e - 1 : F[X]).natDegree := natDegree_le_of_dvd hfe hXe_mon.ne_zero
      _ = e := natDegree_X_pow_sub_one e
  exact isParityCheckMatrix_polycyclicParityCheckMatrix hf hfn hn hgf hgk hhg he hne

/-- Finite-field specialization of `isParityCheckMatrix_polycyclicParityCheckMatrix` using
`e = PaperLib.Polynomial.polyPeriod f` and `h = (X ^ PaperLib.Polynomial.polyPeriod f - 1) / g`. -/
theorem isParityCheckMatrix_polycyclicParityCheckMatrix_polyPeriod {F : Type*} [Field F] [Finite F]
    {f g : F[X]} {k n : ℕ} (hf : f.Monic) (hfn : f.natDegree = n) (hn : 1 ≤ n)
    (hf0 : f.eval 0 ≠ 0) (hgf : g ∣ f) (hgk : g.natDegree = k) :
    (cyclicCodeOfGenPoly n g).IsParityCheckMatrix
      (polycyclicParityCheckMatrix F k n (PaperLib.Polynomial.polyPeriod f)
        ((X ^ PaperLib.Polynomial.polyPeriod f - 1) / g)) := by
  have he : 1 ≤ PaperLib.Polynomial.polyPeriod f :=
    PaperLib.Polynomial.polyPeriod_pos hf.ne_zero
  have hfe : f ∣ X ^ PaperLib.Polynomial.polyPeriod f - 1 :=
    PaperLib.Polynomial.dvd_X_pow_polyPeriod_sub_one hf0
  have hg0 : g ≠ 0 := fun h0 ↦ hf.ne_zero (zero_dvd_iff.mp (h0 ▸ hgf))
  have hhg : ((X ^ PaperLib.Polynomial.polyPeriod f - 1) / g) * g =
      X ^ PaperLib.Polynomial.polyPeriod f - 1 := by
    rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' hg0 (hgf.trans hfe)
  exact isParityCheckMatrix_polycyclicParityCheckMatrix_of_dvd hf hfn hn hgf hgk hhg he hfe

end PolycyclicParityCheck

end PaperLib.Coding

/-! ### 3. Parity-check column criterion for exact minimum Hamming distance -/

namespace PaperLib.LinearCode

/-- For a nonzero linear code `C ≤ ι → F` with parity-check matrix `H`,
`(C : Set (ι → F)).hammingMinDist = d` if and only if `1 ≤ d`, every `d - 1` columns of `H` are
linearly independent, and some `d` columns of `H` are linearly dependent. -/
theorem hammingMinDist_eq_iff_linearIndependent_col_finset
    {F ι ρ : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {H : Matrix ρ ι F}
    (hC : C ≠ ⊥) (hH : C.IsParityCheckMatrix H) {d : ℕ} :
    (C : Set (ι → F)).hammingMinDist = d ↔ 1 ≤ d ∧
      (∀ s : Finset ι, s.card = d - 1 → LinearIndependent F (fun i : s ↦ H.col i)) ∧
      (∃ s : Finset ι, s.card = d ∧ ¬ LinearIndependent F (fun i : s ↦ H.col i)) := by
  set d₀ : ℕ := (C : Set (ι → F)).hammingMinDist
  have hd₀_pos : 1 ≤ d₀ := Set.hammingMinDist_pos_iff.mpr <| by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    exact ⟨x, hx, 0, C.zero_mem, hx0⟩
  constructor
  · rintro rfl
    refine ⟨hd₀_pos, fun s _ ↦
      (TauCeti.LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset hC hH
        hd₀_pos).mp le_rfl s (by omega), ?_⟩
    have hnot : ¬ d₀ + 1 ≤ d₀ := by omega
    rw [TauCeti.LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset hC hH
      (by omega)] at hnot
    push Not at hnot; obtain ⟨s, _, hs_dep⟩ := hnot
    have hs_ge : d₀ ≤ s.card := by
      by_contra hlt
      exact hs_dep ((TauCeti.LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset
        hC hH hd₀_pos).mp le_rfl s (by omega))
    exact ⟨s, by omega, hs_dep⟩
  · rintro ⟨hd1, h_ind, s_dep, hs_card, hs_dep⟩
    refine le_antisymm (by
      by_contra hlt
      have hsucc : d + 1 ≤ d₀ := by omega
      rw [TauCeti.LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset hC hH
        (by omega)] at hsucc
      exact hs_dep (hsucc s_dep (by omega))) ?_
    rw [TauCeti.LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset hC hH hd1]
    intro t ht
    obtain ⟨s, hts, hs_eq⟩ := Finset.exists_superset_card_eq (by omega : t.card ≤ d - 1)
      ((Nat.sub_le d 1).trans (hs_card ▸ Finset.card_le_univ s_dep))
    exact (h_ind s hs_eq).comp (Set.inclusion (Finset.coe_subset.mpr hts))
      (Set.inclusion_injective (Finset.coe_subset.mpr hts))

end PaperLib.LinearCode

/-! ### 4. Concrete `[Nontrivial]` positive and negative witnesses on `ZMod 2` -/

namespace PaperLib.Coding

section ConcreteWitnesses

private lemma codewordToPoly_fin_three {R : Type*} [Semiring R] (a b c : R) :
    codewordToPoly ![a, b, c] = C a + C b * X + C c * X ^ 2 := by
  change (∑ i : Fin 3, monomial (i : ℕ) (![a, b, c] i)) = _
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    ← C_mul_X_pow_eq_monomial]
  simp

private lemma zmod_two_poly_eq_of_two_mul {p q r : (ZMod 2)[X]}
    (h : p - q = C (2 : ZMod 2) * r) : p = q := by
  have h2 : (2 : ZMod 2) = 0 := rfl; rw [h2, map_zero, zero_mul, sub_eq_zero] at h; exact h

private lemma X_add_one_dvd_X_sub_one_zmod_two : (X + 1 : (ZMod 2)[X]) ∣ X ^ 1 - 1 :=
  ⟨1, zmod_two_poly_eq_of_two_mul (r := -1) (by simp only [map_ofNat]; ring)⟩

private lemma natDegree_X_sq_add_one_zmod_two : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := by
  rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]

private lemma X_sq_add_one_dvd_cube_zmod_two :
    (X ^ 2 + 1 : (ZMod 2)[X]) ∣ X ^ 3 - codewordToPoly (![1, 1, 1] : Fin 3 → ZMod 2) := by
  simp only [codewordToPoly_fin_three, map_one, one_mul]
  exact ⟨X + 1, zmod_two_poly_eq_of_two_mul (r := -(X ^ 2 + X + 1))
    (by simp only [map_ofNat]; ring)⟩

private lemma codewordToPoly_one_zero_one :
    codewordToPoly (![1, 0, 1] : Fin 3 → ZMod 2) = X ^ 2 + 1 := by
  rw [codewordToPoly_fin_three, map_one, map_zero, zero_mul, add_zero, one_mul, add_comm]

/-- Positive witness over `ZMod 2`: `cyclicCodeOfGenPoly 3 (X ^ 2 + 1)` is
`![1, 1, 1]`-polycyclic. -/
theorem isPolycyclicCode_genPoly_X_sq_add_one_zmod_two :
    IsPolycyclicCode (![1, 1, 1] : Fin 3 → ZMod 2)
      (cyclicCodeOfGenPoly 3 (X ^ 2 + 1 : (ZMod 2)[X])) :=
  isPolycyclicCode_cyclicCodeOfGenPoly X_sq_add_one_dvd_cube_zmod_two

/-- Separation witness over `ZMod 2`: `cyclicCodeOfGenPoly 3 (X ^ 2 + 1)` is not cyclic. -/
theorem not_isCyclicCode_genPoly_X_sq_add_one_zmod_two :
    ¬ IsCyclicCode (cyclicCodeOfGenPoly 3 (X ^ 2 + 1 : (ZMod 2)[X])) := by
  intro hcyc
  have hshift := hcyc ![1, 0, 1] (by rw [mem_cyclicCodeOfGenPoly, codewordToPoly_one_zero_one])
  rw [mem_cyclicCodeOfGenPoly] at hshift
  have hshift_eq : cyclicShift (ZMod 2) 3 ![1, 0, 1] = ![1, 1, 0] := by decide
  rw [hshift_eq, codewordToPoly_fin_three] at hshift
  simp only [map_one, map_zero, one_mul, zero_mul, add_zero] at hshift
  have hdeg_le := natDegree_le_of_dvd hshift
    (fun h0 ↦ absurd (congrArg (eval (0 : ZMod 2)) h0) (by simp))
  have hd2 : (1 + X : (ZMod 2)[X]).natDegree = 1 := by
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X]
  rw [natDegree_X_sq_add_one_zmod_two, hd2] at hdeg_le; omega

/-- Negative witness over `ZMod 2`: `cyclicCodeOfGenPoly 3 (X ^ 2 + 1)` is not `0`-polycyclic. -/
theorem not_isPolycyclicCode_zero_genPoly_X_sq_add_one_zmod_two :
    ¬ IsPolycyclicCode (0 : Fin 3 → ZMod 2)
      (cyclicCodeOfGenPoly 3 (X ^ 2 + 1 : (ZMod 2)[X])) := by
  intro hpoly
  have hshift := hpoly ![1, 0, 1] (by rw [mem_cyclicCodeOfGenPoly, codewordToPoly_one_zero_one])
  rw [mem_cyclicCodeOfGenPoly] at hshift
  have hshift_eq : polycyclicShift (ZMod 2) 3 0 ![1, 0, 1] = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp
  rw [hshift_eq, codewordToPoly_fin_three] at hshift
  simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero] at hshift
  have hdeg_le := natDegree_le_of_dvd hshift X_ne_zero
  rw [natDegree_X_sq_add_one_zmod_two, natDegree_X] at hdeg_le; omega

/-- Generator matrix witness over `ZMod 2`: `polycyclicGeneratorMatrix (ZMod 2) 3 1 (X ^ 2 + 1)`
is a generator matrix for `cyclicCodeOfGenPoly 3 (X ^ 2 + 1)`. -/
theorem isGeneratorMatrix_polycyclicGeneratorMatrix_zmod_two :
    (cyclicCodeOfGenPoly 3 (X ^ 2 + 1 : (ZMod 2)[X])).IsGeneratorMatrix
      (polycyclicGeneratorMatrix (ZMod 2) 3 1 (X ^ 2 + 1 : (ZMod 2)[X])) :=
  isGeneratorMatrix_polycyclicGeneratorMatrix
    (by rw [natDegree_X_sq_add_one_zmod_two]; decide) (by rw [natDegree_X_sq_add_one_zmod_two])

/-- Parity-check matrix witness over `ZMod 2`:
`polycyclicParityCheckMatrix (ZMod 2) 2 3 4 (X ^ 2 + 1)` is a parity-check matrix for
`cyclicCodeOfGenPoly 3 (X ^ 2 + 1)`. -/
theorem isParityCheckMatrix_polycyclicParityCheckMatrix_zmod_two :
    (cyclicCodeOfGenPoly 3 (X ^ 2 + 1 : (ZMod 2)[X])).IsParityCheckMatrix
      (polycyclicParityCheckMatrix (ZMod 2) 2 3 4 (X ^ 2 + 1 : (ZMod 2)[X])) := by
  have hhg : (X ^ 2 + 1 : (ZMod 2)[X]) * (X ^ 2 + 1) = X ^ 4 - 1 :=
    zmod_two_poly_eq_of_two_mul (r := X ^ 2 + 1) (by simp only [map_ofNat]; ring)
  exact isParityCheckMatrix_polycyclicParityCheckMatrix (monic_X_pow_sub_codewordToPoly _)
    (natDegree_X_pow_sub_codewordToPoly _) (by decide) X_sq_add_one_dvd_cube_zmod_two
    natDegree_X_sq_add_one_zmod_two hhg (by decide) (by decide)

private lemma H_zmod_two_entry (r : Fin 2) (c : Fin 3) :
    polycyclicParityCheckMatrix (ZMod 2) 2 3 4 (X ^ 2 + 1 : (ZMod 2)[X]) r c =
      Matrix.of ![![1, 0, 1], ![0, 1, 0]] r c := by
  fin_cases r <;> fin_cases c <;>
    simp [polycyclicParityCheckMatrix_apply, coeff_X_pow, coeff_one]

/-- Minimum Hamming distance witness over `ZMod 2`: `cyclicCodeOfGenPoly 3 (X ^ 2 + 1)` has
minimum Hamming distance `2`. -/
theorem hammingMinDist_genPoly_X_sq_add_one_zmod_two :
    (cyclicCodeOfGenPoly 3 (X ^ 2 + 1 : (ZMod 2)[X]) : Set (Fin 3 → ZMod 2)).hammingMinDist =
      2 := by
  let C := cyclicCodeOfGenPoly 3 (X ^ 2 + 1 : (ZMod 2)[X])
  let H := polycyclicParityCheckMatrix (ZMod 2) 2 3 4 (X ^ 2 + 1 : (ZMod 2)[X])
  have hH : C.IsParityCheckMatrix H := isParityCheckMatrix_polycyclicParityCheckMatrix_zmod_two
  have hC : C ≠ ⊥ := by
    intro hbot
    have hv : (![1, 0, 1] : Fin 3 → ZMod 2) ∈ C := by
      rw [mem_cyclicCodeOfGenPoly, codewordToPoly_one_zero_one]
    rw [hbot, Submodule.mem_bot] at hv; exact absurd (congrFun hv 0) (by decide)
  have hH_eq : H = Matrix.of ![![1, 0, 1], ![0, 1, 0]] := Matrix.ext H_zmod_two_entry
  rw [PaperLib.LinearCode.hammingMinDist_eq_iff_linearIndependent_col_finset hC hH]
  refine ⟨by decide, fun s hs ↦ ?_, ⟨{0, 2}, by decide, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hs
    rw [linearIndependent_unique_iff, hH_eq]; fin_cases c <;> decide
  · intro hli
    have hcol02 : H.col (0 : Fin 3) = H.col (2 : Fin 3) := by rw [hH_eq]; decide
    have h0_eq_2 := hli.injective (a₁ := ⟨0, by decide⟩) (a₂ := ⟨2, by decide⟩) hcol02
    exact absurd (congrArg Subtype.val h0_eq_2) (by decide)

/-- Positive `polyPeriod` witness over `ZMod 2`: `polyPeriod (X ^ 2 + 1) = 2`. -/
theorem polyPeriod_X_sq_add_one_zmod_two :
    PaperLib.Polynomial.polyPeriod (X ^ 2 + 1 : (ZMod 2)[X]) = 2 := by
  rw [PaperLib.Polynomial.polyPeriod_eq_iff (by simp)]
  refine ⟨by decide, ⟨1, zmod_two_poly_eq_of_two_mul (r := -1)
    (by simp only [map_ofNat]; ring)⟩, fun i hi1 hi2 hdvd ↦ ?_⟩
  obtain rfl : i = 1 := by omega
  have hdeg_le := natDegree_le_of_dvd hdvd
    (fun h0' ↦ absurd (congrArg (eval (0 : ZMod 2)) h0') (by simp))
  have hd2 : (X ^ 1 - 1 : (ZMod 2)[X]).natDegree = 1 := by rw [pow_one, ← C_1, natDegree_X_sub_C]
  rw [natDegree_X_sq_add_one_zmod_two, hd2] at hdeg_le; omega

private lemma order_X_add_one_zmod_two :
    PaperLib.Polynomial.polyPeriod (X + 1 : (ZMod 2)[X]) = 1 := by
  rw [PaperLib.Polynomial.polyPeriod_eq_iff (by simp)]
  exact ⟨by decide, X_add_one_dvd_X_sub_one_zmod_two, fun _ hi1 hi2 ↦ by omega⟩

/-- Prime-power `polyPeriod` witness over `ZMod 2`: `polyPeriod ((X + 1) ^ 3) = 4`. -/
theorem polyPeriod_X_add_one_cube_zmod_two :
    PaperLib.Polynomial.polyPeriod ((X + 1 : (ZMod 2)[X]) ^ 3) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hirr : Irreducible (X + 1 : (ZMod 2)[X]) := by
    rw [zmod_two_poly_eq_of_two_mul (p := X + 1) (q := X - C 1) (r := 1)
      (by simp only [map_ofNat, map_one]; ring)]
    exact irreducible_X_sub_C 1
  rw [PaperLib.Polynomial.polyPeriod_pow_of_irreducible (p := 2) hirr (by simp) (by decide),
    order_X_add_one_zmod_two, Nat.clog_two_three]; decide

/-- Trailing-zero factor witness over `ZMod 2`: `polyPeriod (X ^ 2 * (X + 1)) = 1`. -/
theorem polyPeriod_X_sq_mul_X_add_one_zmod_two :
    PaperLib.Polynomial.polyPeriod (X ^ 2 * (X + 1 : (ZMod 2)[X])) = 1 := by
  rw [PaperLib.Polynomial.polyPeriod_X_pow_mul, order_X_add_one_zmod_two]

end ConcreteWitnesses

end PaperLib.Coding
