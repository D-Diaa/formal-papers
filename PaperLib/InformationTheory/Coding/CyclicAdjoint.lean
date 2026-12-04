module

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.CyclicIdempotent
public import Mathlib.Algebra.Polynomial.Reverse

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Arbitrary-Polynomial Cyclic Codes, Reciprocal Conjugate, and Inner-Product Adjointness

Algebraic theory of arbitrary-polynomial cyclic codes in `R[X] ⧸ Ideal.span {X ^ n - 1}`,
the reciprocal conjugate polynomial `Coding.polyConj`, and cyclic inner-product adjointness on
canonical `TauCeti` and `PaperLib` carriers:

1. Public quotient-polynomial APIs modulo `X ^ n - 1` (`Coding.monic_X_pow_sub_one`,
   `Coding.degree_X_pow_sub_one`, `Coding.natDegree_X_pow_sub_one`,
   `Coding.X_pow_sub_one_ne_zero`, `Coding.codewordToPoly_polyToCodeword_modByMonic`,
   `Coding.codewordToPoly_modByMonic_self`, `Coding.modByMonic_mul_modByMonic_left`,
   `Coding.modByMonic_mul_modByMonic_right`, `Coding.modByMonic_X_pow_sub_one_of_natDegree_lt`).
2. Arbitrary-polynomial cyclic codes `Coding.cyclicCodeMod` via ideals of
   `R[X] ⧸ Ideal.span {X ^ n - 1}`, polynomial-remainder witnesses, cyclicity, GCD reduction,
   dimension, triviality criterion `Coding.cyclicCodeOfGenPoly_eq_bot_iff_dvd`, and meet/join
   lattice identities (`⊓` / `lcm`, `⊔` / `gcd`) over fields.
3. Reciprocal conjugate polynomials `Coding.polyConj`, relation to `Polynomial.reverse`,
   quotient-ring involution properties modulo `X ^ n - 1`, Galindo et al. cyclic inner-product
   adjointness `Coding.dotProduct_polyToCodeword_mul_modByMonic`, and coprimality transfer
   `Coding.isCoprime_polyConj_reverse_iff`.
4. Concrete nontrivial witnesses over `ZMod 2` for `Coding.cyclicCodeMod` intersection and
   `Coding.polyConj` involution.

## Main declarations

* `Coding.monic_X_pow_sub_one`, `Coding.degree_X_pow_sub_one`, `Coding.natDegree_X_pow_sub_one`,
  `Coding.X_pow_sub_one_ne_zero`, `Coding.codewordToPoly_polyToCodeword_modByMonic`,
  `Coding.codewordToPoly_modByMonic_self`, `Coding.modByMonic_mul_modByMonic_left`,
  `Coding.modByMonic_mul_modByMonic_right`, `Coding.modByMonic_X_pow_sub_one_of_natDegree_lt`.
* `Coding.cyclicCodeMod`, `Coding.mem_cyclicCodeMod_iff_mk`, `Coding.mem_cyclicCodeMod_iff_dvd`,
  `Coding.mem_cyclicCodeMod_iff_exists_polyToCodeword`, `Coding.isCyclicCode_cyclicCodeMod`,
  `Coding.cyclicCodeMod_eq_cyclicCodeOfGenPoly`,
  `Coding.cyclicCodeMod_eq_cyclicCodeOfGenPoly_gcd`, `Coding.finrank_cyclicCodeMod`,
  `Coding.cyclicCodeOfGenPoly_inf`, `Coding.cyclicCodeMod_inf`,
  `Coding.cyclicCodeOfGenPoly_eq_bot_iff_dvd`, `Coding.cyclicCodeMod_inf_eq_bot_iff`,
  `Coding.cyclicCodeMod_inf_cyclicCodeOfGenPoly_eq_bot_iff`, `Coding.cyclicCodeMod_sup`,
  `Coding.cyclicCodeOfGenPoly_sup`.
* `Coding.polyConj`, `Coding.polyConj_eq_X_pow_mul_reverse`,
  `Coding.X_pow_sub_one_dvd_polyConj_modByMonic_sub`,
  `Coding.X_pow_sub_one_dvd_polyConj_polyConj_modByMonic`,
  `Coding.dotProduct_polyToCodeword_mul_modByMonic`, `Coding.isCoprime_reverse_iff`,
  `Coding.isCoprime_polyConj_reverse_iff`.
* `Coding.cyclicCodeMod_inf_zmod_two_witness`, `Coding.polyConj_zmod_two_witness`.
-/

public section

open Finset Polynomial Module TauCeti

namespace Coding

/-! ### Quotient-polynomial API modulo `X ^ n - 1` -/

section QuotientPolyAPI

/-- Over any ring `R` and `n ≠ 0`, `X ^ n - 1 : R[X]` is monic. -/
theorem monic_X_pow_sub_one {R : Type*} [Ring R] (n : ℕ) [NeZero n] :
    (X ^ n - 1 : R[X]).Monic := by
  simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne n)

/-- Over a nontrivial ring `R` and `n ≠ 0`, `(X ^ n - 1 : R[X]).degree = n`. -/
theorem degree_X_pow_sub_one {R : Type*} [Ring R] [Nontrivial R] (n : ℕ) [NeZero n] :
    (X ^ n - 1 : R[X]).degree = (n : WithBot ℕ) := by
  simpa only [C_1] using degree_X_pow_sub_C (NeZero.pos n) (1 : R)

/-- Over a nontrivial ring `R`, `(X ^ n - 1 : R[X]).natDegree = n`. -/
theorem natDegree_X_pow_sub_one {R : Type*} [Ring R] [Nontrivial R] (n : ℕ) :
    (X ^ n - 1 : R[X]).natDegree = n := by
  rw [← C_1, natDegree_X_pow_sub_C]

/-- Over a nontrivial ring `R` and `n ≠ 0`, `X ^ n - 1 : R[X]` is nonzero. -/
theorem X_pow_sub_one_ne_zero {R : Type*} [Ring R] [Nontrivial R] (n : ℕ) [NeZero n] :
    (X ^ n - 1 : R[X]) ≠ 0 :=
  (monic_X_pow_sub_one n).ne_zero

/-- Round-tripping `f %ₘ (X ^ n - 1)` through `polyToCodeword` and `codewordToPoly`. -/
theorem codewordToPoly_polyToCodeword_modByMonic {R : Type*} [CommRing R] {n : ℕ}
    [NeZero n] (f : R[X]) :
    codewordToPoly (polyToCodeword n (f %ₘ (X ^ n - 1))) = f %ₘ (X ^ n - 1) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact codewordToPoly_polyToCodeword_of_degree_lt
      (by simpa only [degree_X_pow_sub_one n] using
        degree_modByMonic_lt f (monic_X_pow_sub_one n))

/-- Reducing `codewordToPoly v` modulo `X ^ n - 1` leaves `codewordToPoly v` unchanged. -/
theorem codewordToPoly_modByMonic_self {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (v : Fin n → R) : (codewordToPoly v) %ₘ (X ^ n - 1) = codewordToPoly v := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact (modByMonic_eq_self_iff (monic_X_pow_sub_one n)).mpr
      (by rw [degree_X_pow_sub_one n]; exact degree_codewordToPoly_lt v)

/-- Reducing the left factor modulo `X ^ n - 1` preserves products modulo `X ^ n - 1`. -/
theorem modByMonic_mul_modByMonic_left {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (a b : R[X]) :
    ((a %ₘ (X ^ n - 1)) * b) %ₘ (X ^ n - 1) = (a * b) %ₘ (X ^ n - 1) := by
  refine Polynomial.modByMonic_eq_of_dvd_sub (monic_X_pow_sub_one n) ?_
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (dvd_modByMonic_sub a (X ^ n - 1)) b

/-- Reducing the right factor modulo `X ^ n - 1` preserves products modulo `X ^ n - 1`. -/
theorem modByMonic_mul_modByMonic_right {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (a b : R[X]) :
    (a * (b %ₘ (X ^ n - 1))) %ₘ (X ^ n - 1) = (a * b) %ₘ (X ^ n - 1) := by
  rw [mul_comm, modByMonic_mul_modByMonic_left, mul_comm]

/-- A polynomial of `natDegree < n` is its own remainder modulo `X ^ n - 1`. -/
theorem modByMonic_X_pow_sub_one_of_natDegree_lt {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {f : R[X]} (hf : f.natDegree < n) : f %ₘ (X ^ n - 1) = f := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · refine (modByMonic_eq_self_iff (monic_X_pow_sub_one n)).mpr ?_
    rw [degree_X_pow_sub_one n]
    by_cases h0 : f = 0
    · simp [h0]
    · exact (natDegree_lt_iff_degree_lt h0).mp hf

end QuotientPolyAPI

/-! ### Arbitrary-polynomial cyclic codes in `R[X] ⧸ Ideal.span {X ^ n - 1}` -/

section CyclicCodeMod

noncomputable section RingCyclicCodeMod

variable {R : Type*} [CommRing R]

/-- The cyclic linear code `cyclicCodeMod n p ≤ Fin n → R` defined as the preimage under
`TauCeti.cyclicQuotLinearEquiv R n` of the principal ideal generated by `↑p` in
`R[X] ⧸ Ideal.span {X ^ n - 1}`. -/
def cyclicCodeMod (n : ℕ) [NeZero n] (p : R[X]) : LinearCode R (Fin n) :=
  ((Ideal.span ({Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) p} :
    Set (R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])))).restrictScalars R).comap
      (TauCeti.cyclicQuotLinearEquiv R n).toLinearMap

/-- Defining equation for `cyclicCodeMod`. -/
theorem cyclicCodeMod_def (n : ℕ) [NeZero n] (p : R[X]) :
    cyclicCodeMod n p =
      ((Ideal.span ({Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) p} :
        Set (R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])))).restrictScalars R).comap
          (TauCeti.cyclicQuotLinearEquiv R n).toLinearMap := by rfl

/-- Membership in `cyclicCodeMod n p` in terms of `R[X] ⧸ Ideal.span {X ^ n - 1}`. -/
@[simp]
theorem mem_cyclicCodeMod_iff_mk {n : ℕ} [NeZero n] {p : R[X]} {v : Fin n → R} :
    v ∈ cyclicCodeMod n p ↔
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) (codewordToPoly v) ∈
        Ideal.span ({Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) p} :
          Set (R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X]))) := by rfl

/-- A word belongs to `cyclicCodeMod n p` iff `codewordToPoly v - a * p` is divisible
by `X ^ n - 1` for some `a : R[X]`. -/
theorem mem_cyclicCodeMod_iff_dvd {n : ℕ} [NeZero n] {p : R[X]} {v : Fin n → R} :
    v ∈ cyclicCodeMod n p ↔ ∃ a : R[X], (X ^ n - 1 : R[X]) ∣ codewordToPoly v - a * p := by
  rw [mem_cyclicCodeMod_iff_mk, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨a, ?_⟩
    rw [mul_comm, ← map_mul] at hr
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hr)
  · rintro ⟨a, ha⟩
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [mul_comm, ← map_mul]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ha)

/-- A word belongs to `cyclicCodeMod n p` iff it equals
`polyToCodeword n ((a * p) %ₘ (X ^ n - 1))` for some `a : R[X]`. -/
theorem mem_cyclicCodeMod_iff_exists_polyToCodeword {n : ℕ} [NeZero n] {p : R[X]}
    {v : Fin n → R} :
    v ∈ cyclicCodeMod n p ↔ ∃ a : R[X], v = polyToCodeword n ((a * p) %ₘ (X ^ n - 1)) := by
  rw [mem_cyclicCodeMod_iff_dvd]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
  · have hmod : (codewordToPoly v) %ₘ (X ^ n - 1) = (a * p) %ₘ (X ^ n - 1) :=
      Polynomial.modByMonic_eq_of_dvd_sub (monic_X_pow_sub_one n) ha
    rw [codewordToPoly_modByMonic_self] at hmod
    rw [← polyToCodeword_codewordToPoly v, hmod]
  · rw [ha, codewordToPoly_polyToCodeword_modByMonic]
    exact dvd_modByMonic_sub (a * p) (X ^ n - 1)

/-- Degree-bounded remainder characterization of `cyclicCodeMod n p`: every codeword arises from
some `a : R[X]` with `a.degree < n`. -/
theorem mem_cyclicCodeMod_iff_exists_degree_lt_polyToCodeword {n : ℕ} [NeZero n] {p : R[X]}
    {v : Fin n → R} :
    v ∈ cyclicCodeMod n p ↔
      ∃ a : R[X], a.degree < (n : WithBot ℕ) ∧ v = polyToCodeword n ((a * p) %ₘ (X ^ n - 1)) := by
  rw [mem_cyclicCodeMod_iff_exists_polyToCodeword]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a %ₘ (X ^ n - 1), ?_, ?_⟩, fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩⟩
  · rcases subsingleton_or_nontrivial R with _ | _
    · rw [Subsingleton.elim (a %ₘ (X ^ n - 1)) 0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe n
    · simpa only [degree_X_pow_sub_one n] using degree_modByMonic_lt a (monic_X_pow_sub_one n)
  · rw [modByMonic_mul_modByMonic_left, ha]

/-- Every polynomial multiple reduced modulo `X ^ n - 1` yields a codeword in `cyclicCodeMod n p`.
-/
theorem polyToCodeword_modByMonic_mem_cyclicCodeMod (n : ℕ) [NeZero n] (a p : R[X]) :
    polyToCodeword n ((a * p) %ₘ (X ^ n - 1)) ∈ cyclicCodeMod n p :=
  mem_cyclicCodeMod_iff_exists_polyToCodeword.mpr ⟨a, rfl⟩

/-- `cyclicCodeMod n p` is closed under `TauCeti.cyclicShift R n`. -/
theorem isCyclicCode_cyclicCodeMod (n : ℕ) [NeZero n] (p : R[X]) :
    IsCyclicCode (cyclicCodeMod n p) := by
  intro v hv
  rw [mem_cyclicCodeMod_iff_mk] at hv ⊢
  change cyclicQuotLinearEquiv R n (cyclicShift R n v) ∈ _
  rw [cyclicQuotLinearEquiv_cyclicShift]
  exact Ideal.mul_mem_left _ _ hv

/-- Congruent polynomials modulo `X ^ n - 1` define the same code `cyclicCodeMod`. -/
theorem cyclicCodeMod_congr_of_dvd_sub {n : ℕ} [NeZero n] {p q : R[X]}
    (h : (X ^ n - 1 : R[X]) ∣ p - q) : cyclicCodeMod n p = cyclicCodeMod n q := by
  have hmk : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) p =
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) q :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h)
  rw [cyclicCodeMod_def, cyclicCodeMod_def, hmk]

/-- Reducing the generating polynomial modulo `X ^ n - 1` preserves `cyclicCodeMod`. -/
theorem cyclicCodeMod_modByMonic (n : ℕ) [NeZero n] (p : R[X]) :
    cyclicCodeMod n (p %ₘ (X ^ n - 1)) = cyclicCodeMod n p :=
  cyclicCodeMod_congr_of_dvd_sub (dvd_modByMonic_sub p (X ^ n - 1))

/-- When `g ∣ X ^ n - 1`, `cyclicCodeMod n g` coincides with `cyclicCodeOfGenPoly n g`. -/
theorem cyclicCodeMod_eq_cyclicCodeOfGenPoly {n : ℕ} [NeZero n] {g : R[X]}
    (hg : g ∣ X ^ n - 1) : cyclicCodeMod n g = cyclicCodeOfGenPoly n g := by
  ext v
  have hmap := map_cyclicCodeOfGenPoly_cyclicQuotLinearEquiv hg
  rw [cyclicCodeMod_def, Submodule.mem_comap, LinearEquiv.coe_coe, ← hmap,
    Submodule.mem_map_equiv]
  simp [cyclicQuotLinearEquiv_apply, cyclicQuotLinearEquiv_symm_apply_mk,
    codewordToPoly_modByMonic_self]

end RingCyclicCodeMod

noncomputable section FieldCyclicCodeMod

variable {F : Type*} [Field F]

/-- Criterion for a generator-polynomial cyclic code to be trivial (`⊥`). -/
theorem cyclicCodeOfGenPoly_eq_bot_iff_dvd {n : ℕ} [NeZero n] {d : F[X]}
    (hd : d ∣ X ^ n - 1) : cyclicCodeOfGenPoly n d = ⊥ ↔ (X ^ n - 1 : F[X]) ∣ d := by
  classical
  refine ⟨fun hbot ↦ ?_, fun hXn ↦ ?_⟩
  · have hdim : Module.finrank F (cyclicCodeOfGenPoly n d) = 0 := by rw [hbot, finrank_bot]
    rw [finrank_cyclicCodeOfGenPoly hd] at hdim
    obtain ⟨q, hq⟩ := hd
    have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := X_pow_sub_one_ne_zero n
    have hd0 : d ≠ 0 := ne_zero_of_dvd_X_pow_sub_one ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h ↦ hXn0 (by simpa [h] using hq)
    have hdeg := congrArg natDegree hq
    rw [natDegree_X_pow_sub_one, natDegree_mul hd0 hq0] at hdeg
    have hqdeg : q.natDegree = 0 := by omega
    have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hqdeg
    have hqc0 : q.coeff 0 ≠ 0 := fun h0 ↦ hq0 (by rw [hqC, h0, map_zero])
    refine ⟨C (q.coeff 0)⁻¹, ?_⟩
    calc d = d * (C (q.coeff 0) * C (q.coeff 0)⁻¹) := by
            rw [← map_mul, mul_inv_cancel₀ hqc0, map_one, mul_one]
      _ = (d * q) * C (q.coeff 0)⁻¹ := by
            conv_lhs => rw [← hqC, ← mul_assoc]
      _ = (X ^ n - 1) * C (q.coeff 0)⁻¹ := by rw [hq]
  · exact le_antisymm
      ((cyclicCodeOfGenPoly_antitone hXn).trans_eq cyclicCodeOfGenPoly_X_pow_sub_one) bot_le

section FieldEuclideanCyclicCodeMod

variable [DecidableEq F]

/-- Over a field `F`, `cyclicCodeMod n p` equals `cyclicCodeOfGenPoly n (gcd p (X ^ n - 1))`. -/
theorem cyclicCodeMod_eq_cyclicCodeOfGenPoly_gcd (n : ℕ) [NeZero n] (p : F[X]) :
    cyclicCodeMod n p = cyclicCodeOfGenPoly n (EuclideanDomain.gcd p (X ^ n - 1)) := by
  let J : Ideal F[X] := Ideal.span ({X ^ n - 1} : Set F[X])
  let g : F[X] := EuclideanDomain.gcd p (X ^ n - 1)
  have hspan : (Ideal.span ({Ideal.Quotient.mk J p} : Set (F[X] ⧸ J))) =
      Ideal.span ({Ideal.Quotient.mk J g} : Set (F[X] ⧸ J)) := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left p (X ^ n - 1)
      exact ⟨Ideal.Quotient.mk J q, by rw [hq, map_mul]⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨Ideal.Quotient.mk J (EuclideanDomain.gcdA p (X ^ n - 1)), ?_⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab p (X ^ n - 1)
      rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨EuclideanDomain.gcdB p (X ^ n - 1), by
        dsimp only [g]
        calc EuclideanDomain.gcd p (X ^ n - 1) - p * EuclideanDomain.gcdA p (X ^ n - 1)
            = (X ^ n - 1) * EuclideanDomain.gcdB p (X ^ n - 1) := by rw [hbez]; ring⟩
  have hmod : cyclicCodeMod n p = cyclicCodeMod n g := by
    rw [cyclicCodeMod_def, cyclicCodeMod_def, hspan]
  rw [hmod]
  exact cyclicCodeMod_eq_cyclicCodeOfGenPoly (EuclideanDomain.gcd_dvd_right p (X ^ n - 1))

/-- Dimension of `cyclicCodeMod n p` over a field `F`: `n - deg gcd(p, X ^ n - 1)`. -/
theorem finrank_cyclicCodeMod (n : ℕ) [NeZero n] (p : F[X]) :
    Module.finrank F (cyclicCodeMod n p) = n - (EuclideanDomain.gcd p (X ^ n - 1)).natDegree := by
  rw [cyclicCodeMod_eq_cyclicCodeOfGenPoly_gcd]
  exact finrank_cyclicCodeOfGenPoly (EuclideanDomain.gcd_dvd_right p (X ^ n - 1))

/-- Intersection of generator-polynomial cyclic codes corresponds to polynomial `lcm`. -/
theorem cyclicCodeOfGenPoly_inf (n : ℕ) (g₁ g₂ : F[X]) :
    cyclicCodeOfGenPoly n g₁ ⊓ cyclicCodeOfGenPoly n g₂ =
      cyclicCodeOfGenPoly n (EuclideanDomain.lcm g₁ g₂) := by
  ext v
  simp only [Submodule.mem_inf, mem_cyclicCodeOfGenPoly, EuclideanDomain.lcm_dvd_iff]

/-- Intersection of arbitrary-polynomial cyclic codes in terms of `lcm` and `gcd`. -/
theorem cyclicCodeMod_inf (n : ℕ) [NeZero n] (p₁ p₂ : F[X]) :
    cyclicCodeMod n p₁ ⊓ cyclicCodeMod n p₂ =
      cyclicCodeOfGenPoly n
        (EuclideanDomain.lcm (EuclideanDomain.gcd p₁ (X ^ n - 1))
          (EuclideanDomain.gcd p₂ (X ^ n - 1))) := by
  rw [cyclicCodeMod_eq_cyclicCodeOfGenPoly_gcd, cyclicCodeMod_eq_cyclicCodeOfGenPoly_gcd,
    cyclicCodeOfGenPoly_inf]

private lemma dvd_lcm_gcd_iff_dvd_lcm {f g h : F[X]} (hh : h ≠ 0) :
    h ∣ EuclideanDomain.lcm (EuclideanDomain.gcd f h) g ↔ h ∣ EuclideanDomain.lcm f g := by
  refine ⟨fun hdvd ↦ hdvd.trans ?_, fun hdvd ↦ ?_⟩
  · exact EuclideanDomain.lcm_dvd
      ((EuclideanDomain.gcd_dvd_left f h).trans (EuclideanDomain.dvd_lcm_left f g))
      (EuclideanDomain.dvd_lcm_right f g)
  · let d := EuclideanDomain.gcd f h
    have hd_ne : d ≠ 0 := fun h0 ↦ hh (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right f h))
    obtain ⟨f₀, hf₀⟩ := EuclideanDomain.gcd_dvd_left f h
    obtain ⟨h₀, hh₀⟩ := EuclideanDomain.gcd_dvd_right f h
    have hcop : IsCoprime f₀ h₀ := by
      refine ⟨EuclideanDomain.gcdA f h, EuclideanDomain.gcdB f h, ?_⟩
      apply mul_left_cancel₀ hd_ne
      calc d * (EuclideanDomain.gcdA f h * f₀ + EuclideanDomain.gcdB f h * h₀)
          = (d * f₀) * EuclideanDomain.gcdA f h + (d * h₀) * EuclideanDomain.gcdB f h := by ring
        _ = d := by rw [← hf₀, ← hh₀, ← EuclideanDomain.gcd_eq_gcd_ab]
        _ = d * 1 := (mul_one d).symm
    let m := EuclideanDomain.lcm d g
    obtain ⟨q, hq⟩ := EuclideanDomain.dvd_lcm_left d g
    have hfm : f ∣ m * f₀ := ⟨q, by dsimp only [m]; rw [hq, hf₀]; ring⟩
    have hgm : g ∣ m * f₀ := dvd_mul_of_dvd_left (EuclideanDomain.dvd_lcm_right d g) f₀
    have hhm : h ∣ m * f₀ := hdvd.trans (EuclideanDomain.lcm_dvd hfm hgm)
    obtain ⟨k, hk⟩ := hhm
    have h0_dvd : h₀ ∣ q * f₀ := ⟨k, mul_left_cancel₀ hd_ne (by
      calc d * (q * f₀) = (d * q) * f₀ := by ring
        _ = m * f₀ := by dsimp only [m]; rw [← hq]
        _ = (d * h₀) * k := by rw [hk, hh₀]
        _ = d * (h₀ * k) := by ring)⟩
    have hh₀q : h₀ ∣ q := hcop.symm.dvd_of_dvd_mul_right h0_dvd
    obtain ⟨t, ht⟩ := hh₀q
    exact ⟨t, by rw [hq, ht, hh₀]; ring⟩

/-- Criterion for two arbitrary-polynomial cyclic codes to have trivial intersection. -/
theorem cyclicCodeMod_inf_eq_bot_iff {n : ℕ} [NeZero n] {p₁ p₂ : F[X]} :
    cyclicCodeMod n p₁ ⊓ cyclicCodeMod n p₂ = ⊥ ↔
      (X ^ n - 1 : F[X]) ∣
        EuclideanDomain.lcm (EuclideanDomain.gcd p₁ (X ^ n - 1))
          (EuclideanDomain.gcd p₂ (X ^ n - 1)) := by
  rw [cyclicCodeMod_inf]
  exact cyclicCodeOfGenPoly_eq_bot_iff_dvd
    (EuclideanDomain.lcm_dvd (EuclideanDomain.gcd_dvd_right _ _)
      (EuclideanDomain.gcd_dvd_right _ _))

/-- Criterion for `cyclicCodeMod n f ⊓ cyclicCodeOfGenPoly n g = ⊥` when `g ∣ X ^ n - 1`. -/
theorem cyclicCodeMod_inf_cyclicCodeOfGenPoly_eq_bot_iff {n : ℕ} [NeZero n] {f g : F[X]}
    (hg : g ∣ X ^ n - 1) :
    cyclicCodeMod n f ⊓ cyclicCodeOfGenPoly n g = ⊥ ↔
      (X ^ n - 1 : F[X]) ∣ EuclideanDomain.lcm f g := by
  rw [cyclicCodeMod_eq_cyclicCodeOfGenPoly_gcd, cyclicCodeOfGenPoly_inf,
    cyclicCodeOfGenPoly_eq_bot_iff_dvd
      (EuclideanDomain.lcm_dvd (EuclideanDomain.gcd_dvd_right _ _) hg)]
  exact dvd_lcm_gcd_iff_dvd_lcm (X_pow_sub_one_ne_zero n)

/-- Sum of arbitrary-polynomial cyclic codes corresponds to polynomial `gcd`. -/
theorem cyclicCodeMod_sup (n : ℕ) [NeZero n] (p₁ p₂ : F[X]) :
    cyclicCodeMod n p₁ ⊔ cyclicCodeMod n p₂ = cyclicCodeMod n (EuclideanDomain.gcd p₁ p₂) := by
  let J : Ideal F[X] := Ideal.span ({X ^ n - 1} : Set F[X])
  let d : F[X] := EuclideanDomain.gcd p₁ p₂
  let e := (TauCeti.cyclicQuotLinearEquiv F n).toLinearMap
  have hsup_ideal :
      (Ideal.span ({Ideal.Quotient.mk J p₁} : Set (F[X] ⧸ J)) ⊔
          Ideal.span ({Ideal.Quotient.mk J p₂} : Set (F[X] ⧸ J))) =
        Ideal.span ({Ideal.Quotient.mk J d} : Set (F[X] ⧸ J)) := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left p₁ p₂
      exact ⟨Ideal.Quotient.mk J q, by rw [hq, map_mul]⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right p₁ p₂
      exact ⟨Ideal.Quotient.mk J q, by rw [hq, map_mul]⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have hbez := EuclideanDomain.gcd_eq_gcd_ab p₁ p₂
      dsimp only [d]
      rw [hbez, map_add, map_mul, map_mul]
      exact Ideal.add_mem _
        (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  ext v
  rw [Submodule.mem_sup, cyclicCodeMod_def, cyclicCodeMod_def, cyclicCodeMod_def]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [Submodule.mem_comap, map_add]
    have hmem : e x + e y ∈ (Ideal.span ({Ideal.Quotient.mk J p₁} : Set (F[X] ⧸ J)) ⊔
        Ideal.span ({Ideal.Quotient.mk J p₂} : Set (F[X] ⧸ J))) :=
      Submodule.add_mem _ (Ideal.mem_sup_left hx) (Ideal.mem_sup_right hy)
    rwa [hsup_ideal] at hmem
  · intro hv
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, ← hsup_ideal] at hv
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hv
    refine ⟨(TauCeti.cyclicQuotLinearEquiv F n).symm a, ?_,
      (TauCeti.cyclicQuotLinearEquiv F n).symm b, ?_, ?_⟩
    · simpa [e] using ha
    · simpa [e] using hb
    · apply (TauCeti.cyclicQuotLinearEquiv F n).injective
      change e _ = e v
      rw [map_add]
      simpa [e] using hab

/-- Sum of generator-polynomial cyclic codes (`g₁, g₂ ∣ X ^ n - 1`) corresponds to `gcd`. -/
theorem cyclicCodeOfGenPoly_sup {n : ℕ} [NeZero n] {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1)
    (hg₂ : g₂ ∣ X ^ n - 1) :
    cyclicCodeOfGenPoly n g₁ ⊔ cyclicCodeOfGenPoly n g₂ =
      cyclicCodeOfGenPoly n (EuclideanDomain.gcd g₁ g₂) := by
  rw [← cyclicCodeMod_eq_cyclicCodeOfGenPoly hg₁, ← cyclicCodeMod_eq_cyclicCodeOfGenPoly hg₂,
    cyclicCodeMod_sup]
  exact cyclicCodeMod_eq_cyclicCodeOfGenPoly ((EuclideanDomain.gcd_dvd_left g₁ g₂).trans hg₁)

end FieldEuclideanCyclicCodeMod

end FieldCyclicCodeMod

end CyclicCodeMod

/-! ### Reciprocal conjugate polynomial `polyConj` and cyclic inner-product adjointness -/

noncomputable section PolyConjSection

section SemiringPolyConj

variable {R : Type*} [Semiring R]

/-- The length-`n` reciprocal conjugate polynomial
`∑ i ∈ Finset.range n, C (f.coeff i) * X ^ (n - i)`. -/
def polyConj (n : ℕ) (f : R[X]) : R[X] :=
  ∑ i ∈ Finset.range n, C (f.coeff i) * X ^ (n - i)

/-- Defining equation for `polyConj`. -/
theorem polyConj_def (n : ℕ) (f : R[X]) :
    polyConj n f = ∑ i ∈ Finset.range n, C (f.coeff i) * X ^ (n - i) := by rfl

@[simp]
theorem polyConj_zero (n : ℕ) : polyConj n (0 : R[X]) = 0 := by
  simp [polyConj_def]

@[simp]
theorem polyConj_add (n : ℕ) (f g : R[X]) : polyConj n (f + g) = polyConj n f + polyConj n g := by
  simp only [polyConj_def, coeff_add, map_add, add_mul, Finset.sum_add_distrib]

@[simp]
theorem polyConj_C_mul (n : ℕ) (c : R) (f : R[X]) :
    polyConj n (C c * f) = C c * polyConj n f := by
  simp only [polyConj_def, coeff_C_mul, map_mul, mul_assoc, ← Finset.mul_sum]

/-- For `f` with `f.natDegree < n`, `polyConj n f = X ^ (n - f.natDegree) * f.reverse`. -/
theorem polyConj_eq_X_pow_mul_reverse {n : ℕ} {f : R[X]} (hf : f.natDegree < n) :
    polyConj n f = X ^ (n - f.natDegree) * f.reverse := by
  ext k
  rw [polyConj_def]
  change (Polynomial.lcoeff R k) (∑ i ∈ Finset.range n, C (f.coeff i) * X ^ (n - i)) =
    (X ^ (n - f.natDegree) * f.reverse).coeff k
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow_mul']
  split_ifs with hk
  · rw [Polynomial.coeff_reverse]
    by_cases hkn : k ≤ n
    · have hk1 : 1 ≤ k := Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt hf) hk
      rw [Finset.sum_eq_single (n - k)]
      · have hrev : revAt f.natDegree (k - (n - f.natDegree)) = n - k := by
          rw [revAt_le (by omega)]; omega
        simp [show n - (n - k) = k by omega, hrev]
      · intro i hi hne; split_ifs with heq
        · have hi_lt := Finset.mem_range.mp hi; exact absurd (by omega) hne
        · rfl
      · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
    · have hgt : f.natDegree < k - (n - f.natDegree) := by omega
      rw [revAt_eq_self_of_lt hgt, coeff_eq_zero_of_natDegree_lt hgt]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt := Finset.mem_range.mp hi; split_ifs <;> [omega; rfl]
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt := Finset.mem_range.mp hi
    split_ifs <;> [exact coeff_eq_zero_of_natDegree_lt (by omega); rfl]

end SemiringPolyConj

section RingPolyConj

variable {R : Type*} [Ring R]

@[simp]
theorem polyConj_neg (n : ℕ) (f : R[X]) : polyConj n (-f) = -polyConj n f := by
  simp only [polyConj_def, coeff_neg, map_neg, neg_mul, Finset.sum_neg_distrib]

@[simp]
theorem polyConj_sub (n : ℕ) (f g : R[X]) : polyConj n (f - g) = polyConj n f - polyConj n g := by
  rw [sub_eq_add_neg, polyConj_add, polyConj_neg, ← sub_eq_add_neg]

end RingPolyConj

section CommRingPolyConj

private noncomputable def polyConjQuotAlgHom (R : Type*) [CommRing R] (n : ℕ) :
    (R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])) →ₐ[R]
      (R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])) :=
  Ideal.Quotient.liftₐ (Ideal.span ({X ^ n - 1} : Set R[X]))
    (Polynomial.aeval (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) (X ^ (n - 1))))
    fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      rw [map_mul, map_sub, map_pow, aeval_X, map_one]
      have hXn : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) (X ^ n) = 1 := by
        rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
      rw [← map_pow, ← pow_mul, mul_comm (n - 1) n, pow_mul, map_pow, hXn, one_pow, sub_self,
        zero_mul]

variable {R : Type*} [CommRing R]

private lemma polyConjQuotAlgHom_mk (n : ℕ) (p : R[X]) :
    polyConjQuotAlgHom R n (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) p) =
      Polynomial.aeval
        (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) (X ^ (n - 1))) p :=
  rfl

private lemma polyConjQuotAlgHom_mk_X_pow (n : ℕ) [NeZero n] (i : ℕ) (hi : i < n) :
    polyConjQuotAlgHom R n
        (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) (X ^ i)) =
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) (X ^ (n - i)) := by
  let J : Ideal R[X] := Ideal.span ({X ^ n - 1} : Set R[X])
  let mk := Ideal.Quotient.mk J
  have hXn : mk (X ^ n) = 1 := by
    rw [← map_one mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hhom : polyConjQuotAlgHom R n (mk (X ^ i)) = (mk (X ^ (n - 1))) ^ i := by
    change polyConjQuotAlgHom R n (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X]))
      (X ^ i)) = _
    rw [polyConjQuotAlgHom_mk, map_pow, aeval_X]
  rw [hhom]
  have hinv : mk (X ^ (n - 1)) * mk X = 1 := by
    rw [← map_mul, ← pow_succ, Nat.sub_add_cancel NeZero.one_le, hXn]
  have hprod : (mk (X ^ (n - 1))) ^ i * (mk X) ^ i = 1 := by
    rw [← mul_pow, hinv, one_pow]
  have hprod' : (mk (X ^ (n - 1))) ^ i * mk (X ^ i) = 1 := by
    rwa [map_pow]
  have hprod2 : mk (X ^ (n - i)) * mk (X ^ i) = 1 := by
    rw [← map_mul, ← pow_add, Nat.sub_add_cancel hi.le, hXn]
  calc (mk (X ^ (n - 1))) ^ i
      = (mk (X ^ (n - 1))) ^ i * (mk (X ^ i) * mk (X ^ (n - i))) := by
        rw [mul_comm (mk (X ^ i)), hprod2, mul_one]
    _ = ((mk (X ^ (n - 1))) ^ i * mk (X ^ i)) * mk (X ^ (n - i)) := by rw [mul_assoc]
    _ = mk (X ^ (n - i)) := by rw [hprod', one_mul]

private lemma polyConjQuotAlgHom_invol (n : ℕ) [NeZero n]
    (x : R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])) :
    polyConjQuotAlgHom R n (polyConjQuotAlgHom R n x) = x := by
  let J : Ideal R[X] := Ideal.span ({X ^ n - 1} : Set R[X])
  let mk := Ideal.Quotient.mk J
  have hXn : mk (X ^ n) = 1 := by
    rw [← map_one mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  let u : (R[X] ⧸ J)ˣ := ⟨mk X, mk (X ^ (n - 1)), by
    rw [← map_mul, ← pow_succ', Nat.sub_add_cancel NeZero.one_le, hXn], by
    rw [← map_mul, ← pow_succ, Nat.sub_add_cancel NeZero.one_le, hXn]⟩
  have hφ_u : polyConjQuotAlgHom R n (u : R[X] ⧸ J) = (u⁻¹ : (R[X] ⧸ J)ˣ) := by
    change polyConjQuotAlgHom R n (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) X) =
      mk (X ^ (n - 1))
    rw [polyConjQuotAlgHom_mk, aeval_X]
  have hφ_inv : polyConjQuotAlgHom R n (u⁻¹ : (R[X] ⧸ J)ˣ) = u := by
    have hmul : polyConjQuotAlgHom R n (u⁻¹ : (R[X] ⧸ J)ˣ) * (u⁻¹ : (R[X] ⧸ J)ˣ) = 1 := by
      calc polyConjQuotAlgHom R n (u⁻¹ : (R[X] ⧸ J)ˣ) * (u⁻¹ : (R[X] ⧸ J)ˣ)
          = polyConjQuotAlgHom R n (u⁻¹ : (R[X] ⧸ J)ˣ) *
              polyConjQuotAlgHom R n (u : R[X] ⧸ J) := by rw [hφ_u]
        _ = polyConjQuotAlgHom R n ((u⁻¹ : (R[X] ⧸ J)ˣ) * (u : R[X] ⧸ J)) :=
              (map_mul _ _ _).symm
        _ = polyConjQuotAlgHom R n (1 : R[X] ⧸ J) := by rw [Units.inv_mul]
        _ = 1 := map_one _
    calc polyConjQuotAlgHom R n (u⁻¹ : (R[X] ⧸ J)ˣ)
        = polyConjQuotAlgHom R n (u⁻¹ : (R[X] ⧸ J)ˣ) * ((u⁻¹ : (R[X] ⧸ J)ˣ) * u) := by
          rw [Units.inv_mul, mul_one]
      _ = (polyConjQuotAlgHom R n (u⁻¹ : (R[X] ⧸ J)ˣ) * (u⁻¹ : (R[X] ⧸ J)ˣ)) * u := by
          rw [mul_assoc]
      _ = u := by rw [hmul, one_mul]
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul]
    have hC : mk (C a) = algebraMap R (R[X] ⧸ J) a := rfl
    rw [hC, AlgHom.commutes, AlgHom.commutes, map_pow, map_pow, map_pow]
    change (algebraMap R (R[X] ⧸ J) a) *
        (polyConjQuotAlgHom R n (polyConjQuotAlgHom R n (u : R[X] ⧸ J))) ^ k =
      (algebraMap R (R[X] ⧸ J) a) * (u : R[X] ⧸ J) ^ k
    rw [hφ_u, hφ_inv]

private lemma polyConjQuotAlgHom_mk_of_degree_lt {n : ℕ} [NeZero n] {f : R[X]}
    (hf : f.degree < (n : WithBot ℕ)) :
    polyConjQuotAlgHom R n (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) f) =
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) (polyConj n f) := by
  let J : Ideal R[X] := Ideal.span ({X ^ n - 1} : Set R[X])
  let mk := Ideal.Quotient.mk J
  have hsum : f = ∑ i ∈ Finset.range n, C (f.coeff i) * X ^ i := by
    ext k
    change f.coeff k = (Polynomial.lcoeff R k) (∑ i ∈ Finset.range n, C (f.coeff i) * X ^ i)
    rw [map_sum]; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < n
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hne; simp only [ite_eq_right_iff]; intro heq; exact absurd heq.symm hne
      · intro hm; exact absurd (Finset.mem_range.mpr hk) hm
    · rw [Finset.sum_eq_zero]
      · exact Polynomial.coeff_eq_zero_of_degree_lt
          (hf.trans_le (Nat.cast_le.mpr (Nat.not_lt.mp hk)))
      · intro i hi; simp only [ite_eq_right_iff]; intro heq
        exact absurd (heq ▸ Finset.mem_range.mp hi) hk
  conv_lhs => rw [hsum]
  rw [map_sum, map_sum, polyConj_def, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_mul, map_mul, map_mul]
  have hC : mk (C (f.coeff i)) = algebraMap R (R[X] ⧸ J) (f.coeff i) := rfl
  rw [hC, AlgHom.commutes, polyConjQuotAlgHom_mk_X_pow n i (Finset.mem_range.mp hi)]

private lemma polyConjQuotAlgHom_mk_eq_polyConj_modByMonic {n : ℕ} [NeZero n] (f : R[X]) :
    polyConjQuotAlgHom R n (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) f) =
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X]))
        (polyConj n (f %ₘ (X ^ n - 1))) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hmk : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) f =
        Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) (f %ₘ (X ^ n - 1)) := by
      refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ?_)
      have hd := dvd_neg.mpr (dvd_modByMonic_sub f (X ^ n - 1))
      rwa [neg_sub] at hd
    rw [hmk]
    exact polyConjQuotAlgHom_mk_of_degree_lt
      (by simpa only [degree_X_pow_sub_one n] using
        degree_modByMonic_lt f (monic_X_pow_sub_one n))

/-- Multiplicativity of `polyConj n` on remainders modulo `X ^ n - 1`. -/
theorem X_pow_sub_one_dvd_polyConj_modByMonic_sub {n : ℕ} [NeZero n] (fa fb : R[X]) :
    (X ^ n - 1 : R[X]) ∣
      polyConj n ((fa * fb) %ₘ (X ^ n - 1)) -
        polyConj n (fa %ₘ (X ^ n - 1)) * polyConj n (fb %ₘ (X ^ n - 1)) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  have h1 := polyConjQuotAlgHom_mk_eq_polyConj_modByMonic (R := R) (n := n) (fa * fb)
  have h2 := polyConjQuotAlgHom_mk_eq_polyConj_modByMonic (R := R) (n := n) fa
  have h3 := polyConjQuotAlgHom_mk_eq_polyConj_modByMonic (R := R) (n := n) fb
  rw [map_mul, ← h1, ← h2, ← h3, map_mul, map_mul]

/-- Multiplicativity of `polyConj n` modulo `X ^ n - 1` when `fa.natDegree < n` and
`fb.natDegree < n`. -/
theorem X_pow_sub_one_dvd_polyConj_mul_modByMonic_of_natDegree_lt {n : ℕ} [NeZero n]
    {fa fb : R[X]} (hfa : fa.natDegree < n) (hfb : fb.natDegree < n) :
    (X ^ n - 1 : R[X]) ∣
      polyConj n ((fa * fb) %ₘ (X ^ n - 1)) - polyConj n fa * polyConj n fb := by
  have ha := modByMonic_X_pow_sub_one_of_natDegree_lt (n := n) hfa
  have hb := modByMonic_X_pow_sub_one_of_natDegree_lt (n := n) hfb
  have h := X_pow_sub_one_dvd_polyConj_modByMonic_sub (n := n) fa fb
  rwa [ha, hb] at h

/-- Involution property of `polyConj n` modulo `X ^ n - 1` on arbitrary polynomials. -/
theorem X_pow_sub_one_dvd_polyConj_polyConj_modByMonic {n : ℕ} [NeZero n] (f : R[X]) :
    (X ^ n - 1 : R[X]) ∣
      polyConj n ((polyConj n (f %ₘ (X ^ n - 1))) %ₘ (X ^ n - 1)) - f %ₘ (X ^ n - 1) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  have h1 := polyConjQuotAlgHom_mk_eq_polyConj_modByMonic (R := R) (n := n)
    (polyConj n (f %ₘ (X ^ n - 1)))
  have h2 := polyConjQuotAlgHom_mk_eq_polyConj_modByMonic (R := R) (n := n) f
  rw [← h1, ← h2, polyConjQuotAlgHom_invol, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hd := dvd_neg.mpr (dvd_modByMonic_sub f (X ^ n - 1))
  rwa [neg_sub] at hd

/-- Involution property of `polyConj n` modulo `X ^ n - 1` when `f.natDegree < n`. -/
theorem X_pow_sub_one_dvd_polyConj_polyConj_of_natDegree_lt {n : ℕ} [NeZero n] {f : R[X]}
    (hf : f.natDegree < n) :
    (X ^ n - 1 : R[X]) ∣ polyConj n ((polyConj n f) %ₘ (X ^ n - 1)) - f := by
  have hfmod := modByMonic_X_pow_sub_one_of_natDegree_lt (n := n) hf
  have h := X_pow_sub_one_dvd_polyConj_polyConj_modByMonic (n := n) f
  rwa [hfmod] at h

private lemma C_mul_X_pow_modByMonic_X_pow_sub_one {n : ℕ} [NeZero n] (a : ℕ) (c : R) :
    (C c * X ^ a) %ₘ (X ^ n - 1) = C c * X ^ (a % n) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hdeg_lt : (C c * X ^ (a % n) : R[X]).degree < (X ^ n - 1 : R[X]).degree := by
      rw [degree_X_pow_sub_one n]
      exact (Polynomial.degree_C_mul_X_pow_le (a % n) c).trans_lt
        (Nat.cast_lt.mpr (Nat.mod_lt a (NeZero.pos n)))
    refine (div_modByMonic_unique (C c * X ^ (a % n) * periodicRepeatPoly R n (a / n))
      (C c * X ^ (a % n)) (monic_X_pow_sub_one n) ⟨?_, hdeg_lt⟩).2
    have hmul : C c * X ^ (a % n) +
        (X ^ n - 1) * (C c * X ^ (a % n) * periodicRepeatPoly R n (a / n)) =
        C c * X ^ (a % n) * X ^ (n * (a / n)) := by
      calc _ = C c * X ^ (a % n) +
            C c * X ^ (a % n) * ((X ^ n - 1) * periodicRepeatPoly R n (a / n)) := by ring
        _ = _ := by rw [X_pow_sub_one_mul_periodicRepeatPoly]; ring
    rw [hmul, mul_assoc, ← pow_add, add_comm (a % n), Nat.div_add_mod]

private lemma add_sub_mod_eq_zero_iff {n : ℕ} (i j : Fin n) :
    ((i : ℕ) + (n - (j : ℕ))) % n = 0 ↔ i = j := by
  refine ⟨fun h ↦ Fin.ext ?_, fun hij ↦ by
    subst hij; rw [Nat.add_sub_cancel' i.2.le, Nat.mod_self]⟩
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
  have hi := i.2
  have hj := j.2
  rcases k with _ | _ | k
  · omega
  · omega
  · have : n * 2 ≤ n * (k + 1 + 1) := Nat.mul_le_mul_left n (by omega)
    omega

private lemma coeff_zero_mul_polyConj_modByMonic {n : ℕ} [NeZero n] (u w : Fin n → R) :
    ((codewordToPoly u * polyConj n (codewordToPoly w)) %ₘ (X ^ n - 1)).coeff 0 = u ⬝ᵥ w := by
  have hprod : codewordToPoly u * polyConj n (codewordToPoly w) =
      ∑ i : Fin n, ∑ j : Fin n, C (u i * w j) * X ^ ((i : ℕ) + (n - (j : ℕ))) := by
    rw [polyConj_def, ← Fin.sum_univ_eq_sum_range]
    change (∑ i : Fin n, Polynomial.monomial (i : ℕ) (u i)) *
        (∑ j : Fin n, C ((codewordToPoly w).coeff (j : ℕ)) * X ^ (n - (j : ℕ))) = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_codewordToPoly, ← C_mul_X_pow_eq_monomial, map_mul]; ring
  rw [hprod]
  change (Polynomial.lcoeff R 0) (modByMonicHom (X ^ n - 1) _) = u ⬝ᵥ w
  rw [map_sum]
  have hinner : ∀ i : Fin n,
      (Polynomial.lcoeff R 0)
          (modByMonicHom (X ^ n - 1)
            (∑ j : Fin n, C (u i * w j) * X ^ ((i : ℕ) + (n - (j : ℕ))))) =
        u i * w i := fun i ↦ by
    rw [map_sum]
    have hterm : ∀ j : Fin n,
        (Polynomial.lcoeff R 0)
            (modByMonicHom (X ^ n - 1) (C (u i * w j) * X ^ ((i : ℕ) + (n - (j : ℕ))))) =
          if i = j then u i * w j else 0 := fun j ↦ by
      rw [modByMonicHom_apply, C_mul_X_pow_modByMonic_X_pow_sub_one, Polynomial.lcoeff_apply,
        coeff_C_mul_X_pow]
      have hij : (0 : ℕ) = ((i : ℕ) + (n - (j : ℕ))) % n ↔ i = j :=
        eq_comm.trans (add_sub_mod_eq_zero_iff i j)
      simp only [hij]
    rw [map_sum]
    calc ∑ j : Fin n, (Polynomial.lcoeff R 0)
            (modByMonicHom (X ^ n - 1) (C (u i * w j) * X ^ ((i : ℕ) + (n - (j : ℕ)))))
        = ∑ j : Fin n, (if i = j then u i * w j else 0) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = u i * w i := by
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
            (fun hm ↦ absurd (Finset.mem_univ i) hm)]
          simp
  rw [map_sum]
  calc ∑ i : Fin n, (Polynomial.lcoeff R 0)
          (modByMonicHom (X ^ n - 1)
            (∑ j : Fin n, C (u i * w j) * X ^ ((i : ℕ) + (n - (j : ℕ)))))
      = ∑ i : Fin n, u i * w i := Finset.sum_congr rfl fun i _ ↦ hinner i
    _ = u ⬝ᵥ w := rfl

private lemma dotProduct_polyToCodeword_eq_coeff_zero {n : ℕ} [NeZero n] (p q : R[X]) :
    polyToCodeword n (p %ₘ (X ^ n - 1)) ⬝ᵥ polyToCodeword n (q %ₘ (X ^ n - 1)) =
      ((p * polyConj n (q %ₘ (X ^ n - 1))) %ₘ (X ^ n - 1)).coeff 0 := by
  rw [← coeff_zero_mul_polyConj_modByMonic, codewordToPoly_polyToCodeword_modByMonic,
    codewordToPoly_polyToCodeword_modByMonic, modByMonic_mul_modByMonic_left]

/-- **Galindo et al. cyclic inner-product adjointness**:
`polyToCodeword n ((fa * fb) %ₘ (X ^ n - 1)) ⬝ᵥ polyToCodeword n (fc %ₘ (X ^ n - 1))` equals
`polyToCodeword n (fa %ₘ (X ^ n - 1)) ⬝ᵥ`
`polyToCodeword n ((polyConj n (fb %ₘ (X ^ n - 1)) * fc) %ₘ (X ^ n - 1))`. -/
theorem dotProduct_polyToCodeword_mul_modByMonic {n : ℕ} [NeZero n] (fa fb fc : R[X]) :
    polyToCodeword n ((fa * fb) %ₘ (X ^ n - 1)) ⬝ᵥ polyToCodeword n (fc %ₘ (X ^ n - 1)) =
      polyToCodeword n (fa %ₘ (X ^ n - 1)) ⬝ᵥ
        polyToCodeword n ((polyConj n (fb %ₘ (X ^ n - 1)) * fc) %ₘ (X ^ n - 1)) := by
  rw [dotProduct_polyToCodeword_eq_coeff_zero, dotProduct_polyToCodeword_eq_coeff_zero]
  have hmod :
      (fa * fb * polyConj n (fc %ₘ (X ^ n - 1))) %ₘ (X ^ n - 1) =
        (fa * polyConj n ((polyConj n (fb %ₘ (X ^ n - 1)) * fc) %ₘ (X ^ n - 1))) %ₘ
          (X ^ n - 1) := by
    refine Polynomial.modByMonic_eq_of_dvd_sub (monic_X_pow_sub_one (R := R) n) ?_
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    have hfc := polyConjQuotAlgHom_mk_eq_polyConj_modByMonic (R := R) (n := n) fc
    have hrhs := polyConjQuotAlgHom_mk_eq_polyConj_modByMonic (R := R) (n := n)
      (polyConj n (fb %ₘ (X ^ n - 1)) * fc)
    have hfb := polyConjQuotAlgHom_mk_eq_polyConj_modByMonic (R := R) (n := n) fb
    have hinv_fb :
        polyConjQuotAlgHom R n
            (polyConjQuotAlgHom R n
              (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) fb)) =
          Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) fb :=
      polyConjQuotAlgHom_invol n _
    rw [map_mul, map_mul, map_mul, ← hfc, ← hrhs]
    rw [map_mul (Ideal.Quotient.mk _), map_mul (polyConjQuotAlgHom R n), ← hfb, hinv_fb,
      mul_assoc]
  exact congrArg (fun p : R[X] ↦ p.coeff 0) hmod

/-- Cyclic inner-product adjointness when `fb.natDegree < n`. -/
theorem dotProduct_polyToCodeword_mul_modByMonic_of_natDegree_lt {n : ℕ} [NeZero n] (fa : R[X])
    {fb : R[X]} (hfb : fb.natDegree < n) (fc : R[X]) :
    polyToCodeword n ((fa * fb) %ₘ (X ^ n - 1)) ⬝ᵥ polyToCodeword n (fc %ₘ (X ^ n - 1)) =
      polyToCodeword n (fa %ₘ (X ^ n - 1)) ⬝ᵥ
        polyToCodeword n ((polyConj n fb * fc) %ₘ (X ^ n - 1)) := by
  have hb := modByMonic_X_pow_sub_one_of_natDegree_lt (n := n) hfb
  have h := dotProduct_polyToCodeword_mul_modByMonic (n := n) fa fb fc
  rwa [hb] at h

end CommRingPolyConj

section FieldCoprimePolyConj

private lemma isCoprime_X_of_eval_zero_ne_zero {F : Type*} [Field F] {d : F[X]}
    (hd : d.eval 0 ≠ 0) : IsCoprime (X : F[X]) d := by
  have hc0 : d.coeff 0 ≠ 0 := by simpa only [coeff_zero_eq_eval_zero] using hd
  refine ⟨-(C (d.coeff 0)⁻¹ * d.divX), C (d.coeff 0)⁻¹, ?_⟩
  have hdec := Polynomial.X_mul_divX_add d
  calc -(C (d.coeff 0)⁻¹ * d.divX) * X + C (d.coeff 0)⁻¹ * d
      = C (d.coeff 0)⁻¹ * (d - X * d.divX) := by ring
    _ = C (d.coeff 0)⁻¹ * C (d.coeff 0) := by
        congr 1; nth_rw 1 [← hdec]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]

private lemma X_pow_natTrailingDegree_mul_reverse_reverse {R : Type*} [Semiring R] (f : R[X]) :
    X ^ f.natTrailingDegree * f.reverse.reverse = f := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · ext k
    rw [coeff_X_pow_mul']
    have ht_le := f.natTrailingDegree_le_natDegree
    have hrev_deg := f.reverse_natDegree
    split_ifs with hk
    · rw [coeff_reverse, coeff_reverse, hrev_deg]
      by_cases hkd : k ≤ f.natDegree
      · have hk1 : k - f.natTrailingDegree ≤ f.natDegree - f.natTrailingDegree := by omega
        rw [revAt_le hk1, revAt_le (by omega)]
        congr 1; omega
      · have hgt : f.natDegree - f.natTrailingDegree < k - f.natTrailingDegree := by omega
        have hgt' : f.reverse.natDegree < k - f.natTrailingDegree := by omega
        rw [revAt_eq_self_of_lt hgt]
        have hzero : f.reverse.coeff (k - f.natTrailingDegree) = 0 :=
          coeff_eq_zero_of_natDegree_lt hgt'
        rw [coeff_reverse] at hzero
        have hlt_deg : f.natDegree < k := by omega
        have hzero' : f.coeff (revAt f.natDegree (k - f.natTrailingDegree)) = 0 := by
          rcases lt_or_ge f.natDegree (k - f.natTrailingDegree) with hgt2 | hle2
          · rw [revAt_eq_self_of_lt hgt2] at hzero ⊢; exact hzero
          · rw [revAt_le hle2]
            exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
        rw [hzero', coeff_eq_zero_of_natDegree_lt hlt_deg]
    · exact (coeff_eq_zero_of_lt_natTrailingDegree (Nat.lt_of_not_ge hk)).symm

private lemma reflect_eq_reverse_mul_X_pow_aux {R : Type*} [Semiring R] {N : ℕ} {p : R[X]}
    (hp : p.natDegree ≤ N) : p.reflect N = p.reverse * X ^ (N - p.natDegree) := by
  ext k
  rw [coeff_reflect, coeff_mul_X_pow']
  split_ifs with hk
  · rw [coeff_reverse]
    by_cases hkN : k ≤ N
    · rw [revAt_le hkN, revAt_le (by omega)]; congr 1; omega
    · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hkN), revAt_eq_self_of_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [revAt_le (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma isCoprime_reverse_of_isCoprime {F : Type*} [Field F] {f g : F[X]} (hg0 : g ≠ 0)
    (hcop : IsCoprime f g) : IsCoprime f.reverse g.reverse := by
  classical
  obtain ⟨u, v, huv⟩ := hcop
  let M := max (u.natDegree + f.natDegree) (v.natDegree + g.natDegree)
  have href := congrArg (Polynomial.reflect M) huv
  rw [reflect_add, reflect_one,
    reflect_eq_reverse_mul_X_pow_aux (natDegree_mul_le.trans (le_max_left _ _)),
    reflect_eq_reverse_mul_X_pow_aux (natDegree_mul_le.trans (le_max_right _ _)),
    reverse_mul_of_domain, reverse_mul_of_domain] at href
  rw [← EuclideanDomain.gcd_isUnit_iff]
  let d := EuclideanDomain.gcd f.reverse g.reverse
  have hdf : d ∣ f.reverse := EuclideanDomain.gcd_dvd_left f.reverse g.reverse
  have hdg : d ∣ g.reverse := EuclideanDomain.gcd_dvd_right f.reverse g.reverse
  have hg_rev0 : g.reverse.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, leadingCoeff_ne_zero]; exact hg0
  have hd_eval : d.eval 0 ≠ 0 := fun h0 ↦ hg_rev0 (by
    obtain ⟨r, hr⟩ := hdg; rw [hr, eval_mul, h0, zero_mul])
  have hdM : d ∣ X ^ M := by
    rw [← href]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdf _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdg _) _)
  exact isUnit_of_dvd_one
    ((isCoprime_X_of_eval_zero_ne_zero hd_eval).pow_left.symm.dvd_of_dvd_mul_left
      (by simpa only [mul_one] using hdM))

/-- Over a field `F`, if `g ≠ 0` and `g.eval 0 ≠ 0`, then
`IsCoprime f.reverse g.reverse ↔ IsCoprime f g`. -/
theorem isCoprime_reverse_iff {F : Type*} [Field F] {f g : F[X]} (hg0 : g ≠ 0)
    (hg : g.eval 0 ≠ 0) : IsCoprime f.reverse g.reverse ↔ IsCoprime f g := by
  classical
  refine ⟨fun hrev ↦ ?_, isCoprime_reverse_of_isCoprime hg0⟩
  have hgrev_ne : g.reverse ≠ 0 := by rwa [ne_eq, reverse_eq_zero]
  have hrev2 := isCoprime_reverse_of_isCoprime hgrev_ne hrev
  have hg_rr : g.reverse.reverse = g := by
    have htr : g.natTrailingDegree = 0 :=
      natTrailingDegree_eq_zero.mpr (Or.inr (by simpa only [coeff_zero_eq_eval_zero] using hg))
    simpa [htr] using X_pow_natTrailingDegree_mul_reverse_reverse g
  rw [hg_rr] at hrev2
  have hXcop : IsCoprime (X ^ f.natTrailingDegree : F[X]) g :=
    (isCoprime_X_of_eval_zero_ne_zero hg).pow_left
  rw [← X_pow_natTrailingDegree_mul_reverse_reverse f]
  exact hXcop.mul_left hrev2

/-- Over a field `F`, for `f.natDegree < n` and `g ∣ X ^ n - 1`, `polyConj n f` is coprime to
`g.reverse` iff `f` is coprime to `g`. -/
theorem isCoprime_polyConj_reverse_iff {F : Type*} [Field F] {n : ℕ} [NeZero n] {f g : F[X]}
    (hf : f.natDegree < n) (hg : g ∣ X ^ n - 1) :
    IsCoprime (polyConj n f) g.reverse ↔ IsCoprime f g := by
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  have hg_eval : g.eval 0 ≠ 0 := eval_zero_ne_zero_of_dvd_X_pow_sub_one hg
  have hgrev_eval : g.reverse.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, leadingCoeff_ne_zero]; exact hg0
  have hXcop : IsCoprime (X ^ (n - f.natDegree) : F[X]) g.reverse :=
    (isCoprime_X_of_eval_zero_ne_zero hgrev_eval).pow_left
  rw [polyConj_eq_X_pow_mul_reverse hf]
  refine ⟨fun h ↦ (isCoprime_reverse_iff hg0 hg_eval).mp h.of_mul_left_right,
    fun h ↦ hXcop.mul_left ((isCoprime_reverse_iff hg0 hg_eval).mpr h)⟩

end FieldCoprimePolyConj

end PolyConjSection

/-! ### Concrete `[Nontrivial]` witnesses over `ZMod 2` -/

section ConcreteWitnesses

private lemma poly_two_eq_zero_zmod_two_adj : (2 : (ZMod 2)[X]) = 0 := by
  rw [← map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2]
  simp [show (2 : ZMod 2) = 0 by decide]

/-- Concrete `cyclicCodeMod` intersection witness over `ZMod 2`. -/
theorem cyclicCodeMod_inf_zmod_two_witness :
    cyclicCodeMod 3 (X ^ 2 + X + 1 : (ZMod 2)[X]) ⊓
        cyclicCodeOfGenPoly 3 (X - 1 : (ZMod 2)[X]) = ⊥ := by
  have h2 := poly_two_eq_zero_zmod_two_adj
  have hprod : (X ^ 2 + X + 1 : (ZMod 2)[X]) * (X - 1) = X ^ 3 - 1 := by ring
  have hg : (X - 1 : (ZMod 2)[X]) ∣ X ^ 3 - 1 := ⟨X ^ 2 + X + 1, by rw [mul_comm, hprod]⟩
  rw [cyclicCodeMod_inf_cyclicCodeOfGenPoly_eq_bot_iff hg]
  have hcomm : IsCoprime (X ^ 2 + X + 1 : (ZMod 2)[X]) (X - 1) := by
    refine ⟨(1 : (ZMod 2)[X]), (-X - 2 : (ZMod 2)[X]), ?_⟩
    calc (1 : (ZMod 2)[X]) * (X ^ 2 + X + 1) + (-X - 2 : (ZMod 2)[X]) * (X - 1)
        = (1 + 2 * 1 : (ZMod 2)[X]) := by ring
      _ = 1 := by rw [h2]; ring
  have hdvd_lcm : (X ^ 2 + X + 1 : (ZMod 2)[X]) * (X - 1) ∣
      EuclideanDomain.lcm (X ^ 2 + X + 1) (X - 1) :=
    hcomm.mul_dvd (EuclideanDomain.dvd_lcm_left _ _) (EuclideanDomain.dvd_lcm_right _ _)
  exact hprod ▸ hdvd_lcm

/-- Concrete nontrivial `polyConj` evaluation and involution witness over `ZMod 2`. -/
theorem polyConj_zmod_two_witness :
    polyConj 4 (X ^ 2 + X + 1 : (ZMod 2)[X]) = X ^ 4 + X ^ 3 + X ^ 2 ∧
      (X ^ 4 - 1 : (ZMod 2)[X]) ∣
        polyConj 4 ((polyConj 4 (X ^ 2 + X + 1 : (ZMod 2)[X])) %ₘ (X ^ 4 - 1)) -
          (X ^ 2 + X + 1) := by
  let f : (ZMod 2)[X] := X ^ 2 + X + 1
  have hdeg_le : f.natDegree ≤ 2 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    simp only [f, coeff_add, coeff_X_pow, coeff_X, coeff_one]
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    have hk2 : k ≠ 2 := by omega
    simp [hk0, hk2, hk1.symm]
  have hdeg : f.natDegree < 4 := Nat.lt_of_le_of_lt hdeg_le (by decide)
  refine ⟨?_, X_pow_sub_one_dvd_polyConj_polyConj_of_natDegree_lt hdeg⟩
  rw [polyConj_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : f.coeff 0 = 1 := by
    simp only [f, coeff_add, coeff_X_pow, coeff_X, coeff_one]; decide
  have hc1 : f.coeff 1 = 1 := by
    simp only [f, coeff_add, coeff_X_pow, coeff_X, coeff_one]; decide
  have hc2 : f.coeff 2 = 1 := by
    simp only [f, coeff_add, coeff_X_pow, coeff_X, coeff_one]; decide
  have hc3 : f.coeff 3 = 0 := by
    simp only [f, coeff_add, coeff_X_pow, coeff_X, coeff_one]; decide
  rw [hc0, hc1, hc2, hc3, map_one, map_zero, zero_mul, add_zero, one_mul, one_mul, one_mul]

end ConcreteWitnesses

end Coding
