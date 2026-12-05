module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.Combinatorics.Enumerative.LucasAnalogue.Basic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Reflect

/-!
# Sagan--Tirrell Lucas Atoms and Cyclotomic Factorization

This module constructs the Sagan--Tirrell Lucas atoms `PaperLib.Combinatorics.lucasAtom` over
arbitrary commutative rings and their universal bivariate polynomial lifts
`PaperLib.Combinatorics.lucasAtomPoly` in `ℤ[s, t]` (`MvPolynomial (Fin 2) ℤ`), proving the exact
divisor-product factorization `{n}_{s, t} = ∏_{d ∣ n, d ≥ 2} P_d(s, t)` and its uniqueness in
`ℤ[s, t]`.

For every `d ≥ 3`, the cyclotomic polynomial `Φ_d(X) ∈ ℤ[X]` is self-reciprocal of even degree
`φ(d) = 2 * m` (`PaperLib.Polynomial.isSelfReciprocal_cyclotomic`), so it lifts uniquely via the
Joukowsky reciprocal trace `Q_d = Polynomial.reciprocalTrace m (Polynomial.cyclotomic d ℤ)`
(`PaperLib.Polynomial.reciprocalLift_reciprocalTrace_cyclotomic`). Substituting the trace
coefficients into `∑_{j ≤ m} (Q_d.coeff j) * (-t)^(m - j) * (s^2 + 2*t)^j` defines `P_d(s, t)`
directly over any commutative ring.

## Main declarations

* `PaperLib.Polynomial.isSelfReciprocal_cyclotomic`,
  `PaperLib.Polynomial.reciprocalLift_reciprocalTrace_cyclotomic`,
  `PaperLib.Polynomial.natDegree_reciprocalTrace_cyclotomic`,
  `PaperLib.Polynomial.monic_reciprocalTrace_cyclotomic`:
  self-reciprocity of `Φ_d` for `d ≠ 1` and Joukowsky trace inversion for `d ≥ 3`.
* `PaperLib.Combinatorics.lucasAtom`, `PaperLib.Combinatorics.lucasAtom_def`,
  `PaperLib.Combinatorics.lucasAtom_zero`, `PaperLib.Combinatorics.lucasAtom_one`,
  `PaperLib.Combinatorics.lucasAtom_two`, `PaperLib.Combinatorics.lucasAtom_of_three_le`,
  `PaperLib.Combinatorics.map_lucasAtom`: Sagan--Tirrell Lucas atoms `P_d(s, t)` over any
  commutative ring and ring-homomorphism functoriality.
* `PaperLib.Combinatorics.lucasAtomPoly`, `PaperLib.Combinatorics.lucasAtomPoly_def`,
  `PaperLib.Combinatorics.lucasAtomPoly_zero`, `PaperLib.Combinatorics.lucasAtomPoly_one`,
  `PaperLib.Combinatorics.lucasAtomPoly_two`, `PaperLib.Combinatorics.aeval_lucasAtomPoly`:
  universal bivariate Lucas atom polynomials in `ℤ[s, t]` and universal specialization.
* `PaperLib.Combinatorics.lucasAtom_three`, `PaperLib.Combinatorics.lucasAtom_four`,
  `PaperLib.Combinatorics.lucasAtom_five`, `PaperLib.Combinatorics.lucasAtom_six`:
  explicit low-index Lucas atoms.
* `PaperLib.Combinatorics.lucasSeq_one_zero`, `PaperLib.Combinatorics.lucasAtom_one_zero`,
  `PaperLib.Combinatorics.lucasAtomPoly_ne_zero`: normalization `{n}_{1, 0} = 1`,
  `P_d(1, 0) = 1`, and nonvanishing of `lucasAtomPoly d` for `d ≥ 1`.
* `PaperLib.Combinatorics.lucasPolyInt_eq_prod_lucasAtomPoly`,
  `PaperLib.Combinatorics.lucasSeq_eq_prod_lucasAtom`,
  `PaperLib.Combinatorics.lucasAtomPoly_unique`,
  `PaperLib.Combinatorics.lucasAtom_one_add_neg`: Sagan--Tirrell divisor-product factorization,
  uniqueness in `ℤ[s, t]`, and cyclotomic specialization at `(s, t) = (1 + q, -q)`.

## References

* B. E. Sagan and J. Tirrell, *Lucas atoms*, Adv. Math. 374 (2020), 107387,
  DOI 10.1016/j.aim.2020.107387.
* B. E. Sagan and C. D. Savage, *Combinatorial interpretations of binomial coefficient analogues
  related to Lucas sequences*, Integers 10 (2010), A52, DOI 10.1515/integ.2010.052.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  DOI 10.1002/9781118033067.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  DOI 10.1017/cbo9780511805967.
-/

public section

namespace PaperLib

namespace Polynomial

open _root_.Polynomial

private lemma two_mul_totient_div_two {d : ℕ} (hd : 3 ≤ d) : 2 * (d.totient / 2) = d.totient :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.totient_even (by omega)))

/-- For every `d ≠ 1` and every commutative ring `R`, the cyclotomic polynomial
`Polynomial.cyclotomic d R` is self-reciprocal. -/
theorem isSelfReciprocal_cyclotomic (R : Type*) [CommRing R] {d : ℕ} (hd : d ≠ 1) :
    (cyclotomic d R).IsSelfReciprocal := by
  nontriviality R
  rw [isSelfReciprocal_iff, reverse, natDegree_cyclotomic]
  exact reflect_cyclotomic hd

/-- For every `d ≥ 3` and every commutative ring `R`, the Joukowsky reciprocal lift of
`Polynomial.reciprocalTrace (d.totient / 2) (Polynomial.cyclotomic d R)` recovers
`Polynomial.cyclotomic d R`. -/
theorem reciprocalLift_reciprocalTrace_cyclotomic (R : Type*) [CommRing R] {d : ℕ} (hd : 3 ≤ d) :
    reciprocalLift (d.totient / 2) (reciprocalTrace (d.totient / 2) (cyclotomic d R)) =
      cyclotomic d R := by
  nontriviality R
  exact reciprocalLift_reciprocalTrace (isSelfReciprocal_cyclotomic R (by omega))
    (by rw [natDegree_cyclotomic, two_mul_totient_div_two hd])

/-- For every `d ≥ 3` and every nontrivial commutative ring `R`, the Joukowsky trace polynomial of
`Polynomial.cyclotomic d R` has degree `d.totient / 2`. -/
theorem natDegree_reciprocalTrace_cyclotomic (R : Type*) [CommRing R] [Nontrivial R] {d : ℕ}
    (hd : 3 ≤ d) :
    (reciprocalTrace (d.totient / 2) (cyclotomic d R)).natDegree = d.totient / 2 :=
  natDegree_reciprocalTrace (by rw [natDegree_cyclotomic, two_mul_totient_div_two hd])

/-- For every `d ≥ 3` and every commutative ring `R`, the Joukowsky trace polynomial of
`Polynomial.cyclotomic d R` is monic. -/
theorem monic_reciprocalTrace_cyclotomic (R : Type*) [CommRing R] {d : ℕ} (hd : 3 ≤ d) :
    (reciprocalTrace (d.totient / 2) (cyclotomic d R)).Monic := by
  nontriviality R
  exact monic_reciprocalTrace (cyclotomic.monic d R)
    (by rw [natDegree_cyclotomic, two_mul_totient_div_two hd])

end Polynomial

namespace Combinatorics

/-! ### Sagan--Tirrell Lucas Atoms and Universal Polynomials -/

section LucasAtomDef

variable {R : Type*} [CommRing R]

/-- The `d`-th Sagan--Tirrell Lucas atom `P_d(s, t)` over a commutative ring `R`:
`P_0 = 0`, `P_1 = 1`, `P_2 = s`, and for `d ≥ 3`,
`P_d(s, t) = ∑ j ≤ m, (Q_d.coeff j) * (-t) ^ (m - j) * (s ^ 2 + 2 * t) ^ j`, where
`m = d.totient / 2` and `Q_d = Polynomial.reciprocalTrace m (Polynomial.cyclotomic d ℤ)`. -/
noncomputable def lucasAtom (s t : R) (d : ℕ) : R :=
  match d with
  | 0 => 0
  | 1 => 1
  | 2 => s
  | n + 3 =>
    let m := (n + 3).totient / 2
    let Q := _root_.Polynomial.reciprocalTrace m (_root_.Polynomial.cyclotomic (n + 3) ℤ)
    ∑ j ∈ Finset.range (m + 1), (Q.coeff j : R) * (-t) ^ (m - j) * (s ^ 2 + 2 * t) ^ j

/-- Definitional unfolding of `PaperLib.Combinatorics.lucasAtom`. -/
theorem lucasAtom_def (s t : R) (d : ℕ) :
    lucasAtom s t d =
      match d with
      | 0 => 0
      | 1 => 1
      | 2 => s
      | n + 3 =>
        let m := (n + 3).totient / 2
        let Q := _root_.Polynomial.reciprocalTrace m (_root_.Polynomial.cyclotomic (n + 3) ℤ)
        ∑ j ∈ Finset.range (m + 1), (Q.coeff j : R) * (-t) ^ (m - j) * (s ^ 2 + 2 * t) ^ j := by
  rfl

@[simp, grind =] theorem lucasAtom_zero (s t : R) : lucasAtom s t 0 = 0 := by rfl

@[simp, grind =] theorem lucasAtom_one (s t : R) : lucasAtom s t 1 = 1 := by rfl

@[simp, grind =] theorem lucasAtom_two (s t : R) : lucasAtom s t 2 = s := by rfl

/-- Explicit sum representation of `PaperLib.Combinatorics.lucasAtom s t d` for `3 ≤ d`. -/
theorem lucasAtom_of_three_le (s t : R) {d : ℕ} (hd : 3 ≤ d) :
    lucasAtom s t d =
      let m := d.totient / 2
      let Q := _root_.Polynomial.reciprocalTrace m (_root_.Polynomial.cyclotomic d ℤ)
      ∑ j ∈ Finset.range (m + 1), (Q.coeff j : R) * (-t) ^ (m - j) * (s ^ 2 + 2 * t) ^ j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rfl

/-- Functoriality of `PaperLib.Combinatorics.lucasAtom` under commutative ring homomorphisms. -/
theorem map_lucasAtom {S : Type*} [CommRing S] (f : R →+* S) (s t : R) (d : ℕ) :
    f (lucasAtom s t d) = lucasAtom (f s) (f t) d := by
  match d with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | n + 3 =>
    simp only [lucasAtom_of_three_le _ _ (by omega : 3 ≤ n + 3), map_sum, map_mul, map_intCast,
      map_pow, map_neg, map_add, map_ofNat]

end LucasAtomDef

section LucasAtomPoly

/-- Universal bivariate Sagan--Tirrell Lucas atom `P_d ∈ ℤ[s, t]`. -/
noncomputable def lucasAtomPoly (d : ℕ) : MvPolynomial (Fin 2) ℤ :=
  lucasAtom (MvPolynomial.X 0) (MvPolynomial.X 1) d

/-- Definitional unfolding of `PaperLib.Combinatorics.lucasAtomPoly`. -/
theorem lucasAtomPoly_def (d : ℕ) :
    lucasAtomPoly d = lucasAtom (MvPolynomial.X 0) (MvPolynomial.X 1) d := by rfl

@[simp, grind =] theorem lucasAtomPoly_zero : lucasAtomPoly 0 = 0 := by rfl

@[simp, grind =] theorem lucasAtomPoly_one : lucasAtomPoly 1 = 1 := by rfl

@[simp, grind =] theorem lucasAtomPoly_two : lucasAtomPoly 2 = MvPolynomial.X 0 := by rfl

/-- Universal algebra evaluation of `PaperLib.Combinatorics.lucasAtomPoly d` at `(s, t)` in any
commutative ring `R`. -/
theorem aeval_lucasAtomPoly {R : Type*} [CommRing R] (s t : R) (d : ℕ) :
    MvPolynomial.aeval ![s, t] (lucasAtomPoly d) = lucasAtom s t d := by
  rw [lucasAtomPoly_def]
  change (MvPolynomial.aeval ![s, t] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] R).toRingHom
      (lucasAtom (MvPolynomial.X 0) (MvPolynomial.X 1) d) = lucasAtom s t d
  rw [map_lucasAtom]
  simp

end LucasAtomPoly

/-! ### Low-Index Explicit Lucas Atoms and `(1, 0)` Normalization -/

section LowIndexAndNormalization

private lemma lucasAtom_of_totient_eq_two {R : Type*} [CommRing R] (s t : R) {d : ℕ}
    (hd : 3 ≤ d) (htot : d.totient = 2) :
    lucasAtom s t d =
      ((_root_.Polynomial.cyclotomic d ℤ).coeff 1 : R) * (-t) +
        ((_root_.Polynomial.cyclotomic d ℤ).coeff 2 : R) * (s ^ 2 + 2 * t) := by
  rw [lucasAtom_of_three_le s t hd]
  have hm : d.totient / 2 = 1 := by omega
  simp only [hm, _root_.Polynomial.reciprocalTrace_one, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, mul_one,
    _root_.Polynomial.coeff_add, _root_.Polynomial.coeff_C_mul, _root_.Polynomial.coeff_X,
    _root_.Polynomial.coeff_C]
  simp only [one_ne_zero, ↓reduceIte, mul_zero, add_zero, mul_one, zero_add]

/-- Explicit evaluation `P_3(s, t) = s ^ 2 + t` over any commutative ring `R`. -/
theorem lucasAtom_three {R : Type*} [CommRing R] (s t : R) :
    lucasAtom s t 3 = s ^ 2 + t := by
  rw [lucasAtom_of_totient_eq_two s t (by omega) (by decide), _root_.Polynomial.cyclotomic_three]
  norm_num [_root_.Polynomial.coeff_X, _root_.Polynomial.coeff_one]
  ring

/-- Explicit evaluation `P_4(s, t) = s ^ 2 + 2 * t` over any commutative ring `R`. -/
theorem lucasAtom_four {R : Type*} [CommRing R] (s t : R) :
    lucasAtom s t 4 = s ^ 2 + 2 * t := by
  have h4 : _root_.Polynomial.cyclotomic 4 ℤ = _root_.Polynomial.X ^ 2 + 1 := by
    have h := _root_.Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
    norm_num [Finset.sum_range_succ] at h
    rw [h]; ring
  rw [lucasAtom_of_totient_eq_two s t (by omega) (by decide), h4]
  norm_num [_root_.Polynomial.coeff_X, _root_.Polynomial.coeff_one]

/-- Explicit evaluation `P_5(s, t) = s ^ 4 + 3 * s ^ 2 * t + t ^ 2` over any commutative ring
`R`. -/
theorem lucasAtom_five {R : Type*} [CommRing R] (s t : R) :
    lucasAtom s t 5 = s ^ 4 + 3 * s ^ 2 * t + t ^ 2 := by
  rw [lucasAtom_of_three_le s t (by omega)]
  have htot : (5 : ℕ).totient / 2 = 2 := by decide
  simp only [htot, _root_.Polynomial.cyclotomic_five, _root_.Polynomial.reciprocalTrace_two,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [_root_.Polynomial.coeff_X, _root_.Polynomial.coeff_one]
  ring

/-- Explicit evaluation `P_6(s, t) = s ^ 2 + 3 * t` over any commutative ring `R`. -/
theorem lucasAtom_six {R : Type*} [CommRing R] (s t : R) :
    lucasAtom s t 6 = s ^ 2 + 3 * t := by
  rw [lucasAtom_of_totient_eq_two s t (by omega) (by decide), _root_.Polynomial.cyclotomic_six]
  norm_num [_root_.Polynomial.coeff_X, _root_.Polynomial.coeff_one]
  ring

/-- Specialization `{n}_{1, 0} = 1` for every `n ≥ 1` over any semiring `R`. -/
theorem lucasSeq_one_zero (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    lucasSeq (1 : R) 0 n = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ k ih => rw [lucasSeq_add_two, one_mul, zero_mul, add_zero, ih (by omega)]

/-- Specialization `P_d(1, 0) = 1` for every `d ≥ 1` over any commutative ring `R`. -/
theorem lucasAtom_one_zero {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    lucasAtom (1 : R) 0 d = 1 := by
  rcases eq_or_lt_of_le hd with rfl | hd1
  · simp
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd1) with rfl | hd2
  · simp
  rw [lucasAtom_of_three_le (1 : R) 0 hd2]
  set m := d.totient / 2
  set Q := _root_.Polynomial.reciprocalTrace m (_root_.Polynomial.cyclotomic d ℤ)
  have hsum : (∑ j ∈ Finset.range (m + 1),
      (Q.coeff j : R) * (-(0 : R)) ^ (m - j) * ((1 : R) ^ 2 + 2 * 0) ^ j) = (Q.coeff m : R) := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro j hj hne
      have hlt : m - j ≠ 0 := by
        have := Finset.mem_range.mp hj
        omega
      simp [hlt]
    · intro hm
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
  have hlead : Q.coeff m = 1 := by
    have hmon := Polynomial.monic_reciprocalTrace_cyclotomic ℤ hd2
    have hdeg := Polynomial.natDegree_reciprocalTrace_cyclotomic ℤ hd2
    have hlead' : (_root_.Polynomial.reciprocalTrace (d.totient / 2)
        (_root_.Polynomial.cyclotomic d ℤ)).leadingCoeff = 1 := hmon
    rw [_root_.Polynomial.leadingCoeff, hdeg] at hlead'
    exact hlead'
  rw [hsum, hlead, Int.cast_one]

/-- Nonvanishing of the universal Lucas atom `lucasAtomPoly d` for every `d ≥ 1`. -/
theorem lucasAtomPoly_ne_zero {d : ℕ} (hd : 1 ≤ d) : lucasAtomPoly d ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.aeval ![(1 : ℤ), 0]) h
  rw [aeval_lucasAtomPoly, lucasAtom_one_zero hd, map_zero] at he
  exact one_ne_zero he

end LowIndexAndNormalization

/-! ### Sagan--Tirrell Divisor-Product Factorization and Uniqueness -/

section FactorizationAndUniqueness

private noncomputable def uvHom :
    MvPolynomial (Fin 2) ℤ →+* _root_.Polynomial (_root_.Polynomial ℤ) :=
  (MvPolynomial.aeval
    ![_root_.Polynomial.X + _root_.Polynomial.C _root_.Polynomial.X,
      -(_root_.Polynomial.X * _root_.Polynomial.C _root_.Polynomial.X)] :
      MvPolynomial (Fin 2) ℤ →ₐ[ℤ] _root_.Polynomial (_root_.Polynomial ℤ)).toRingHom

private lemma uvHom_X_zero :
    uvHom (MvPolynomial.X 0) = _root_.Polynomial.X + _root_.Polynomial.C _root_.Polynomial.X := by
  simp [uvHom]

private lemma uvHom_X_one :
    uvHom (MvPolynomial.X 1) =
      -(_root_.Polynomial.X * _root_.Polynomial.C _root_.Polynomial.X) := by
  simp [uvHom]

private lemma uvHom_apply_symm_finSuccEquiv
    (P : _root_.Polynomial (MvPolynomial (Fin 1) ℤ)) :
    let e : MvPolynomial (Fin 2) ℤ ≃+* _root_.Polynomial (MvPolynomial (Fin 1) ℤ) :=
      ((MvPolynomial.renameEquiv ℤ (Equiv.swap (0 : Fin 2) 1)).trans
        (MvPolynomial.finSuccEquiv ℤ 1)).toRingEquiv
    let g : MvPolynomial (Fin 1) ℤ →+* _root_.Polynomial (_root_.Polynomial ℤ) :=
      (MvPolynomial.aeval ![_root_.Polynomial.X + _root_.Polynomial.C _root_.Polynomial.X] :
        MvPolynomial (Fin 1) ℤ →ₐ[ℤ] _root_.Polynomial (_root_.Polynomial ℤ)).toRingHom
    uvHom (e.symm P) =
      P.eval₂ g
        (-(_root_.Polynomial.X * _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ)))
          := by
  intro e g
  let L : _root_.Polynomial (MvPolynomial (Fin 1) ℤ) →+* _root_.Polynomial (_root_.Polynomial ℤ) :=
    uvHom.comp e.symm.toRingHom
  let R : _root_.Polynomial (MvPolynomial (Fin 1) ℤ) →+* _root_.Polynomial (_root_.Polynomial ℤ) :=
    _root_.Polynomial.eval₂RingHom g
      (-(_root_.Polynomial.X * _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ)))
  have hLR : L = R := by
    refine _root_.Polynomial.ringHom_ext (fun p ↦ ?_) ?_
    · have hp : R (_root_.Polynomial.C p) = g p := by simp [R]
      rw [hp]
      have hC : L.comp _root_.Polynomial.C = g := by
        refine MvPolynomial.ringHom_ext (fun z ↦ ?_) (fun i ↦ ?_)
        · have hz : _root_.Polynomial.C (MvPolynomial.C z : MvPolynomial (Fin 1) ℤ) =
              e (MvPolynomial.C z) := by
            change _ = MvPolynomial.finSuccEquiv ℤ 1
              (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.C z))
            rw [MvPolynomial.rename_C, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
            rfl
          change uvHom (e.symm (_root_.Polynomial.C (MvPolynomial.C z))) = g (MvPolynomial.C z)
          rw [hz, e.symm_apply_apply]
          simp [uvHom, g]
        · fin_cases i
          have h0 : _root_.Polynomial.C (MvPolynomial.X (0 : Fin 1)) = e (MvPolynomial.X 0) := by
            change _ = MvPolynomial.finSuccEquiv ℤ 1
              (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 0))
            rw [MvPolynomial.rename_X]
            exact (MvPolynomial.finSuccEquiv_X_succ (j := 0)).symm
          change uvHom (e.symm (_root_.Polynomial.C (MvPolynomial.X 0))) = g (MvPolynomial.X 0)
          rw [h0, e.symm_apply_apply, uvHom_X_zero]
          simp [g]
      exact DFunLike.congr_fun hC p
    · have h1 : (_root_.Polynomial.X : _root_.Polynomial (MvPolynomial (Fin 1) ℤ)) =
          e (MvPolynomial.X 1) := by
        change _ = MvPolynomial.finSuccEquiv ℤ 1
          (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 1))
        rw [MvPolynomial.rename_X]
        exact (MvPolynomial.finSuccEquiv_X_zero).symm
      have hRX : R _root_.Polynomial.X =
          -(_root_.Polynomial.X * _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ))
            := by
        simp [R]
      rw [hRX]
      change uvHom (e.symm _root_.Polynomial.X) =
        -(_root_.Polynomial.X * _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ))
      rw [h1, e.symm_apply_apply, uvHom_X_one]
  exact DFunLike.congr_fun hLR P

private lemma uvHom_injective : Function.Injective uvHom := by
  rw [injective_iff_map_eq_zero]
  intro F hF
  by_contra hF0
  let e : MvPolynomial (Fin 2) ℤ ≃+* _root_.Polynomial (MvPolynomial (Fin 1) ℤ) :=
    ((MvPolynomial.renameEquiv ℤ (Equiv.swap (0 : Fin 2) 1)).trans
      (MvPolynomial.finSuccEquiv ℤ 1)).toRingEquiv
  let P : _root_.Polynomial (MvPolynomial (Fin 1) ℤ) := e F
  have hP0 : P ≠ 0 := fun h ↦ hF0 (e.injective (by simpa [P] using h))
  let k : ℕ := P.rootMultiplicity 0
  obtain ⟨Q, hPQ, hQdvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP0 0
  rw [_root_.Polynomial.C_0, sub_zero] at hPQ hQdvd
  have hQ0 : Q.coeff 0 ≠ 0 := fun hc ↦ hQdvd (_root_.Polynomial.X_dvd_iff.mpr hc)
  let g : MvPolynomial (Fin 1) ℤ →+* _root_.Polynomial (_root_.Polynomial ℤ) :=
    (MvPolynomial.aeval ![_root_.Polynomial.X + _root_.Polynomial.C _root_.Polynomial.X] :
      MvPolynomial (Fin 1) ℤ →ₐ[ℤ] _root_.Polynomial (_root_.Polynomial ℤ)).toRingHom
  have hFeq : uvHom F =
      (-(_root_.Polynomial.X * _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ))) ^
          k *
        Q.eval₂ g
          (-(_root_.Polynomial.X * _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ)))
            := by
    have hF' : F = e.symm P := (e.symm_apply_apply F).symm
    rw [hF', hPQ, uvHom_apply_symm_finSuccEquiv, _root_.Polynomial.eval₂_mul,
      _root_.Polynomial.eval₂_pow, _root_.Polynomial.eval₂_X]
  have huv_ne :
      -(_root_.Polynomial.X * _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ)) ≠
        0 := by
    intro h
    have hc := congrArg (fun p : _root_.Polynomial (_root_.Polynomial ℤ) ↦ p.coeff 1) h
    simp at hc
  have hQeval : Q.eval₂ g
      (-(_root_.Polynomial.X * _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ))) =
        0 := by
    rw [hF] at hFeq
    exact (mul_eq_zero.mp hFeq.symm).resolve_left (pow_ne_zero k huv_ne)
  let π : _root_.Polynomial (_root_.Polynomial ℤ) →+* _root_.Polynomial ℤ :=
    _root_.Polynomial.mapRingHom (_root_.Polynomial.evalRingHom (0 : ℤ))
  have hπ_uv : π
      (-(_root_.Polynomial.X * _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ))) =
        0 := by
    simp [π]
  have hπ_g : π.comp g =
      (MvPolynomial.aeval ![_root_.Polynomial.X] :
        MvPolynomial (Fin 1) ℤ →ₐ[ℤ] _root_.Polynomial ℤ).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun z ↦ ?_) (fun i ↦ ?_)
    · simp [π, g]
    · fin_cases i
      simp [π, g]
  have hQ0_eval :
      MvPolynomial.aeval ![_root_.Polynomial.X] (Q.coeff 0) = (0 : _root_.Polynomial ℤ) := by
    have h0 := congrArg π hQeval
    rw [map_zero, _root_.Polynomial.hom_eval₂, hπ_uv, _root_.Polynomial.eval₂_at_zero, hπ_g] at h0
    exact h0
  have hcomp : (_root_.Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ)).comp
      (MvPolynomial.aeval ![_root_.Polynomial.X] :
        MvPolynomial (Fin 1) ℤ →ₐ[ℤ] _root_.Polynomial ℤ) =
      AlgHom.id ℤ (MvPolynomial (Fin 1) ℤ) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    fin_cases i
    simp
  have hQ0_eq : Q.coeff 0 = 0 := by
    have h1 := congrArg
      (_root_.Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) :
        _root_.Polynomial ℤ →ₐ[ℤ] MvPolynomial (Fin 1) ℤ) hQ0_eval
    rw [map_zero (_root_.Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ))] at h1
    have h1' := DFunLike.congr_fun hcomp (Q.coeff 0)
    rw [AlgHom.comp_apply, AlgHom.id_apply] at h1'
    exact h1'.symm.trans h1
  exact hQ0 hQ0_eq

private noncomputable def deltaHom :
    _root_.Polynomial (_root_.Polynomial ℤ) →+* _root_.Polynomial (_root_.Polynomial ℤ) :=
  _root_.Polynomial.compRingHom
    (_root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) *
      (_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)))

private lemma deltaHom_injective : Function.Injective deltaHom := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  rw [deltaHom, _root_.Polynomial.coe_compRingHom_apply] at hP
  exact (_root_.Polynomial.comp_C_mul_X_eq_zero_iff
    (mem_nonZeroDivisors_of_ne_zero (_root_.Polynomial.X_ne_zero (R := ℤ)))).mp hP

private noncomputable def phiHom :
    MvPolynomial (Fin 2) ℤ →+* _root_.Polynomial (_root_.Polynomial ℤ) :=
  deltaHom.comp uvHom

private lemma phiHom_injective : Function.Injective phiHom :=
  deltaHom_injective.comp uvHom_injective

private lemma phiHom_X_zero :
    phiHom (MvPolynomial.X 0) =
      _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) *
        ((_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) + 1) := by
  change deltaHom (uvHom (MvPolynomial.X 0)) = _
  rw [uvHom_X_zero, deltaHom, _root_.Polynomial.coe_compRingHom_apply, _root_.Polynomial.add_comp,
    _root_.Polynomial.X_comp, _root_.Polynomial.C_comp]
  ring

private lemma phiHom_X_one :
    phiHom (MvPolynomial.X 1) =
      -(_root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) ^ 2 *
        (_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ))) := by
  change deltaHom (uvHom (MvPolynomial.X 1)) = _
  rw [uvHom_X_one, deltaHom, _root_.Polynomial.coe_compRingHom_apply, _root_.Polynomial.neg_comp,
    _root_.Polynomial.mul_comp, _root_.Polynomial.X_comp, _root_.Polynomial.C_comp]
  ring

private lemma v_mul_X_sub_one_mul_phiHom_lucasPolyInt (n : ℕ) :
    _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) *
        ((_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) - 1) *
        phiHom (lucasPolyInt n) =
      _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) ^ n *
        ((_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) ^ n - 1) := by
  rw [lucasPolyInt_def, map_lucasSeq]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [phiHom_X_zero]
  | more n ih0 ih1 =>
    rw [lucasSeq_add_two, mul_add]
    have hstep :
        _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) *
            ((_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) - 1) *
            (phiHom (MvPolynomial.X 0) *
              lucasSeq (phiHom (MvPolynomial.X 0)) (phiHom (MvPolynomial.X 1)) (n + 1)) +
          _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) *
            ((_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) - 1) *
            (phiHom (MvPolynomial.X 1) *
              lucasSeq (phiHom (MvPolynomial.X 0)) (phiHom (MvPolynomial.X 1)) n) =
        phiHom (MvPolynomial.X 0) *
            (_root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) *
              ((_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) - 1) *
              lucasSeq (phiHom (MvPolynomial.X 0)) (phiHom (MvPolynomial.X 1)) (n + 1)) +
          phiHom (MvPolynomial.X 1) *
            (_root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) *
              ((_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) - 1) *
              lucasSeq (phiHom (MvPolynomial.X 0)) (phiHom (MvPolynomial.X 1)) n) := by
      ring
    rw [hstep, ih1, ih0, phiHom_X_zero, phiHom_X_one]
    ring

private lemma phiHom_lucasAtomPoly {d : ℕ} (hd : 2 ≤ d) :
    phiHom (lucasAtomPoly d) =
      _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) ^ d.totient *
        _root_.Polynomial.cyclotomic d (_root_.Polynomial ℤ) := by
  rw [lucasAtomPoly_def, map_lucasAtom]
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [lucasAtom_two, phiHom_X_zero, Nat.totient_two, pow_one, _root_.Polynomial.cyclotomic_two]
  · rw [lucasAtom_of_three_le _ _ hd2]
    set m := d.totient / 2
    set Q := _root_.Polynomial.reciprocalTrace m (_root_.Polynomial.cyclotomic d ℤ)
    have ht : -(phiHom (MvPolynomial.X 1)) =
        _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) ^ 2 *
          (_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) := by
      rw [phiHom_X_one, neg_neg]
    have hs : (phiHom (MvPolynomial.X 0)) ^ 2 + 2 * phiHom (MvPolynomial.X 1) =
        _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) ^ 2 *
          ((_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) ^ 2 + 1) := by
      rw [phiHom_X_zero, phiHom_X_one]; ring
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (Q.coeff j : _root_.Polynomial (_root_.Polynomial ℤ)) *
            (-(phiHom (MvPolynomial.X 1))) ^ (m - j) *
            ((phiHom (MvPolynomial.X 0)) ^ 2 + 2 * phiHom (MvPolynomial.X 1)) ^ j =
          _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) ^ (2 * m) *
            (_root_.Polynomial.C ((Q.coeff j : ℤ) : _root_.Polynomial ℤ) *
              (_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) ^ (m - j) *
              ((_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) ^ 2 + 1) ^ j) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp : 2 * (m - j) + 2 * j = 2 * m := by omega
      rw [ht, hs, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hC : (Q.coeff j : _root_.Polynomial (_root_.Polynomial ℤ)) =
          _root_.Polynomial.C ((Q.coeff j : ℤ) : _root_.Polynomial ℤ) := by
        simp
      rw [hC]
      calc _root_.Polynomial.C ((Q.coeff j : ℤ) : _root_.Polynomial ℤ) *
              ((_root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ)) ^ (2 * (m - j)) *
                (_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) ^ (m - j)) *
              ((_root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ)) ^ (2 * j) *
                ((_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) ^ 2 + 1) ^ j)
          = (_root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ)) ^
                (2 * (m - j) + 2 * j) *
              (_root_.Polynomial.C ((Q.coeff j : ℤ) : _root_.Polynomial ℤ) *
                (_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) ^ (m - j) *
                ((_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) ^ 2 + 1) ^ j) := by
            rw [pow_add]; ring
        _ = _ := by rw [hexp]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hlift : (∑ j ∈ Finset.range (m + 1),
        _root_.Polynomial.C ((Q.coeff j : ℤ) : _root_.Polynomial ℤ) *
          (_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) ^ (m - j) *
          ((_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) ^ 2 + 1) ^ j) =
        _root_.Polynomial.cyclotomic d (_root_.Polynomial ℤ) := by
      have hcoeff : ∀ j, ((Q.coeff j : ℤ) : _root_.Polynomial ℤ) =
          (Q.map (Int.castRingHom (_root_.Polynomial ℤ))).coeff j := fun j ↦ by
        rw [_root_.Polynomial.coeff_map, Int.coe_castRingHom]
      simp_rw [hcoeff]
      rw [← _root_.Polynomial.reciprocalLift_apply,
        ← _root_.Polynomial.reciprocalLift_map (Int.castRingHom (_root_.Polynomial ℤ)),
        Polynomial.reciprocalLift_reciprocalTrace_cyclotomic ℤ hd2,
        _root_.Polynomial.map_cyclotomic_int]
    have heven : 2 * m = d.totient :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.totient_even (by omega)))
    rw [hlift, heven]

/-- **Sagan--Tirrell divisor-product factorization** in the universal polynomial ring `ℤ[s, t]`:
for every `n ≥ 1`, `{n} = ∏_{d ∣ n, d ≥ 2} P_d`. -/
theorem lucasPolyInt_eq_prod_lucasAtomPoly {n : ℕ} (hn : 1 ≤ n) :
    lucasPolyInt n = ∏ d ∈ n.divisors.filter (2 ≤ ·), lucasAtomPoly d := by
  apply phiHom_injective
  have hne : _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) *
      ((_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) - 1) ≠ 0 :=
    mul_ne_zero (_root_.Polynomial.C_ne_zero.mpr (_root_.Polynomial.X_ne_zero (R := ℤ)))
      (_root_.Polynomial.X_sub_C_ne_zero 1)
  apply mul_left_cancel₀ hne
  rw [v_mul_X_sub_one_mul_phiHom_lucasPolyInt, map_prod]
  have hpart : insert 1 (n.divisors.filter (2 ≤ ·)) = n.divisors := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro (rfl | ⟨⟨hd, hn0⟩, _⟩)
      · exact ⟨one_dvd n, (Nat.succ_le_iff.mp hn).ne'⟩
      · exact ⟨hd, hn0⟩
    · rintro ⟨hd, hn0⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hn
      rcases eq_or_lt_of_le hd1 with rfl | hd2
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hd, hn0⟩, hd2⟩
  have h1not : (1 : ℕ) ∉ n.divisors.filter (2 ≤ ·) := by simp
  have h1 : _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) *
      ((_root_.Polynomial.X : _root_.Polynomial (_root_.Polynomial ℤ)) - 1) =
      _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) ^ (1 : ℕ).totient *
        _root_.Polynomial.cyclotomic 1 (_root_.Polynomial ℤ) := by
    rw [Nat.totient_one, pow_one, _root_.Polynomial.cyclotomic_one]
  have hprod : (∏ d ∈ n.divisors.filter (2 ≤ ·), phiHom (lucasAtomPoly d)) =
      ∏ d ∈ n.divisors.filter (2 ≤ ·),
        _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) ^ d.totient *
          _root_.Polynomial.cyclotomic d (_root_.Polynomial ℤ) :=
    Finset.prod_congr rfl fun d hd ↦ phiHom_lucasAtomPoly (Finset.mem_filter.mp hd).2
  let f : ℕ → _root_.Polynomial (_root_.Polynomial ℤ) := fun d ↦
    _root_.Polynomial.C (_root_.Polynomial.X : _root_.Polynomial ℤ) ^ d.totient *
      _root_.Polynomial.cyclotomic d (_root_.Polynomial ℤ)
  rw [hprod, h1, ← Finset.prod_insert (f := f) h1not, hpart, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Nat.sum_totient,
    _root_.Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn]

/-- **Sagan--Tirrell divisor-product factorization** over any commutative ring `R`: for every
`n ≥ 1`, `{n}_{s, t} = ∏_{d ∣ n, d ≥ 2} P_d(s, t)`. -/
theorem lucasSeq_eq_prod_lucasAtom {R : Type*} [CommRing R] (s t : R) {n : ℕ} (hn : 1 ≤ n) :
    lucasSeq s t n = ∏ d ∈ n.divisors.filter (2 ≤ ·), lucasAtom s t d := by
  have he := congrArg (MvPolynomial.aeval ![s, t] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] R)
    (lucasPolyInt_eq_prod_lucasAtomPoly hn)
  rw [aeval_lucasPolyInt, map_prod] at he
  rw [he]
  exact Finset.prod_congr rfl fun d _ ↦ aeval_lucasAtomPoly s t d

/-- **Uniqueness of Sagan--Tirrell Lucas atoms** in `ℤ[s, t]`: any sequence `Q` in `ℤ[s, t]`
satisfying `{n} = ∏_{d ∣ n, d ≥ 2} Q d` for all `n ≥ 1` agrees with `lucasAtomPoly d` for all
`d ≥ 2`. -/
theorem lucasAtomPoly_unique {Q : ℕ → MvPolynomial (Fin 2) ℤ}
    (hQ : ∀ n, 1 ≤ n → lucasPolyInt n = ∏ d ∈ n.divisors.filter (2 ≤ ·), Q d)
    {d : ℕ} (hd : 2 ≤ d) : Q d = lucasAtomPoly d := by
  induction d using Nat.strong_induction_on with | ind d ih =>
  have h1 : 1 ≤ d := by omega
  have hpart : insert d (d.properDivisors.filter (2 ≤ ·)) = d.divisors.filter (2 ≤ ·) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors, Nat.mem_properDivisors]
    constructor
    · rintro (rfl | ⟨⟨hkd, _⟩, hk2⟩)
      · exact ⟨⟨dvd_rfl, by omega⟩, hd⟩
      · exact ⟨⟨hkd, by omega⟩, hk2⟩
    · rintro ⟨⟨hkd, _⟩, hk2⟩
      rcases eq_or_lt_of_le (Nat.le_of_dvd h1 hkd) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hkd, hlt⟩, hk2⟩
  have hnot : d ∉ d.properDivisors.filter (2 ≤ ·) := by simp
  have hQeq : Q d * ∏ k ∈ d.properDivisors.filter (2 ≤ ·), Q k =
      lucasAtomPoly d * ∏ k ∈ d.properDivisors.filter (2 ≤ ·), lucasAtomPoly k := by
    rw [← Finset.prod_insert hnot, hpart, ← hQ d h1, lucasPolyInt_eq_prod_lucasAtomPoly h1,
      ← hpart, Finset.prod_insert hnot]
  have hsub : ∏ k ∈ d.properDivisors.filter (2 ≤ ·), Q k =
      ∏ k ∈ d.properDivisors.filter (2 ≤ ·), lucasAtomPoly k := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter, Nat.mem_properDivisors] at hk
    exact ih k hk.1.2 hk.2
  have hne : (∏ k ∈ d.properDivisors.filter (2 ≤ ·), lucasAtomPoly k) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    exact lucasAtomPoly_ne_zero (by have := (Finset.mem_filter.mp hk).2; omega)
  rw [hsub] at hQeq
  exact mul_right_cancel₀ hne hQeq

/-- Specialization `(s, t) = (1 + q, -q)` recovers the cyclotomic evaluation
`(Polynomial.cyclotomic d R).eval q` for every `d ≥ 2` over any commutative ring `R`. -/
theorem lucasAtom_one_add_neg {R : Type*} [CommRing R] (q : R) {d : ℕ} (hd : 2 ≤ d) :
    lucasAtom (1 + q) (-q) d = (_root_.Polynomial.cyclotomic d R).eval q := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [lucasAtom_two, _root_.Polynomial.cyclotomic_two, _root_.Polynomial.eval_add,
      _root_.Polynomial.eval_X, _root_.Polynomial.eval_one, add_comm]
  · rw [lucasAtom_of_three_le _ _ hd2]
    set m := d.totient / 2
    set Q := _root_.Polynomial.reciprocalTrace m (_root_.Polynomial.cyclotomic d ℤ)
    have hsq : (1 + q) ^ 2 + 2 * (-q) = q ^ 2 + 1 := by ring
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (Q.coeff j : R) * (-(-q)) ^ (m - j) * ((1 + q) ^ 2 + 2 * (-q)) ^ j =
          (Q.map (Int.castRingHom R)).coeff j * q ^ (m - j) * (q ^ 2 + 1) ^ j := fun j _ ↦ by
      rw [_root_.Polynomial.coeff_map, Int.coe_castRingHom, neg_neg, hsq]
    have heval : (∑ j ∈ Finset.range (m + 1),
        _root_.Polynomial.C ((Q.map (Int.castRingHom R)).coeff j) *
          _root_.Polynomial.X ^ (m - j) * (_root_.Polynomial.X ^ 2 + 1) ^ j).eval q =
        ∑ j ∈ Finset.range (m + 1),
          (Q.map (Int.castRingHom R)).coeff j * q ^ (m - j) * (q ^ 2 + 1) ^ j := by
      change _root_.Polynomial.evalRingHom q _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [_root_.Polynomial.coe_evalRingHom, _root_.Polynomial.eval_mul,
        _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow,
        _root_.Polynomial.eval_X, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_add,
        _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X, _root_.Polynomial.eval_one]
    change ∑ j ∈ Finset.range (m + 1),
        (Q.coeff j : R) * (-(-q)) ^ (m - j) * ((1 + q) ^ 2 + 2 * (-q)) ^ j =
      (_root_.Polynomial.cyclotomic d R).eval q
    rw [Finset.sum_congr rfl hterm, ← heval, ← _root_.Polynomial.reciprocalLift_apply,
      ← _root_.Polynomial.reciprocalLift_map (Int.castRingHom R),
      Polynomial.reciprocalLift_reciprocalTrace_cyclotomic ℤ hd2,
      _root_.Polynomial.map_cyclotomic_int]

end FactorizationAndUniqueness

end Combinatorics

end PaperLib
