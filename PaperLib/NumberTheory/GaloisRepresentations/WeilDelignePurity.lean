/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.Algebra.CharZero.Infinite

/-!
# Archimedean Weil $q$-Numbers, Pure Frobenius Spectra, and Weight-Monodromy Calculus

This module develops the Archimedean weight calculus of Weil $q$-numbers, general-weight pure
Frobenius eigenvalue spectra, residue-field norm identities over arbitrary number fields,
monodromy-graded weight purity at ramified places, and sharpness counterexamples, all proved under
standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.IsArchimedeanWeilNumber`,
  `PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.IsArchimedeanWeilOrbit`:
  Archimedean Weil $q$-numbers of integer weight $w \in \mathbb{Z}$ ($q \ge 2$,
  $\|\beta\|^2 = q^w$) and conjugate-stable finite Archimedean Weil orbits.
* `PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.FrobeniusEigenSpectrum`,
  `PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.HasPureWeight`:
  spectral tuples of $n$ complex Frobenius eigenvalues over a residue field of cardinality $q$,
  together with purity of arbitrary integer weight $w \in \mathbb{Z}$, Frobenius traces, Adams
  power-sum traces, determinants, unramified base change, and reverse characteristic polynomials.
* `PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.residueNorm`,
  `PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.primeBelow`,
  `PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.placeInertiaDeg`:
  residue-field cardinality $p^f$ and prime-ideal norm data over arbitrary number fields.
* `PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.MonodromyGradedPiece`,
  `PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.IsMonodromyWeightPure`,
  `PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.HasBalancedMonodromySymmetry`:
  monodromy-graded Frobenius tuples of central integer weight $w$ with shifted weights $w + k_j$
  and balanced monodromy involution symmetry $k_{\sigma(j)} = -k_j$.

## Main results

* Logarithmic weight extraction, integer weight uniqueness, multiplicative, divisive, power, and
  conjugation closure, and Poincaré/Tate-twist duality for `IsArchimedeanWeilNumber`.
* Trace and Adams power-sum bounds, unramified base-change stability, determinant purity,
  Euler-factor non-vanishing for $\Re(s) > w / 2$, critical-circle root localization, and the
  polarized Poincaré-duality purity squeeze for `HasPureWeight`.
* The residue-norm factorization
  `Ideal.absNorm P = residueNorm (primeBelow F P) (placeInertiaDeg F P)` and explicit $p^{fw/2}$
  Frobenius moduli over arbitrary number fields.
* Determinant weight invariance under centered monodromy $\sum_j k_j = 0$ (or balanced symmetry)
  and unramified collapse `HasPureWeight n w M.toFrobeniusSpectrum ↔ M.monodromySteps = 0`.
* Sharpness counterexamples (`reducibleEisensteinSpectrum`, `uncenteredRankTwoPiece`,
  `exists_distinct_weights_at_base_one`, and `HasPureWeight.exists_root_on_critical_circle`).

## References

* P. Deligne, *La conjecture de Weil : II*, Publ. Math. IHÉS 52 (1980), 137–252.
* L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales
  de $\mathrm{GL}(n)$*, Publ. Math. IHÉS 73 (1991), 97–145.
* R. E. Kottwitz, *On the $\lambda$-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) 173 (2011), 1645–1741.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Math. J. 161 (2012), 2311–2413.
-/

public section

namespace PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity

/-! ### 1. Archimedean Weil $q$-Numbers and Logarithmic Weight Calculus -/

/-- A complex number `β` is an Archimedean Weil `q`-number of integer weight `w` if `2 ≤ q` and
`‖β‖ ^ 2 = (q : ℝ) ^ w`. -/
@[expose]
def IsArchimedeanWeilNumber (q : ℕ) (w : ℤ) (β : ℂ) : Prop :=
  2 ≤ q ∧ ‖β‖ ^ 2 = (q : ℝ) ^ w

/-- A nonempty finite set `O : Finset ℂ` is a conjugate-stable Archimedean Weil `q`-orbit of
integer weight `w` if `2 ≤ q`, `O` is conjugation-stable, and every `β ∈ O` is an Archimedean
Weil `q`-number of weight `w`. -/
@[expose]
def IsArchimedeanWeilOrbit (q : ℕ) (w : ℤ) (O : Finset ℂ) : Prop :=
  2 ≤ q ∧ O.Nonempty ∧ (∀ β ∈ O, starRingEnd ℂ β ∈ O) ∧
    ∀ β ∈ O, IsArchimedeanWeilNumber q w β

/-- Base lower bound `2 ≤ q` extracted from `IsArchimedeanWeilNumber q w β`. -/
theorem IsArchimedeanWeilNumber.two_le {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : 2 ≤ q := h.left

/-- Squared modulus identity `‖β‖ ^ 2 = (q : ℝ) ^ w` extracted from
`IsArchimedeanWeilNumber q w β`. -/
theorem IsArchimedeanWeilNumber.norm_sq {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : ‖β‖ ^ 2 = (q : ℝ) ^ w := h.right

/-- Algebraic squared norm `Complex.normSq β = (q : ℝ) ^ w` for an Archimedean Weil `q`-number
of weight `w`. -/
theorem IsArchimedeanWeilNumber.normSq_eq {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : Complex.normSq β = (q : ℝ) ^ w := by
  rw [Complex.normSq_eq_norm_sq]
  exact h.norm_sq

/-- Positivity `(0 : ℝ) < q` of the real-cast base of an Archimedean Weil `q`-number. -/
theorem IsArchimedeanWeilNumber.cast_q_pos {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : (0 : ℝ) < (q : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)

/-- Strict inequality `(1 : ℝ) < q` for the base of an Archimedean Weil `q`-number. -/
theorem IsArchimedeanWeilNumber.one_lt_cast_q {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : (1 : ℝ) < (q : ℝ) :=
  Nat.one_lt_cast.mpr (lt_of_lt_of_le (by decide : 1 < 2) h.two_le)

/-- Strict positivity `0 < Real.log (q : ℝ)` for the base of an Archimedean Weil `q`-number. -/
theorem IsArchimedeanWeilNumber.log_cast_q_pos {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : 0 < Real.log (q : ℝ) :=
  Real.log_pos h.one_lt_cast_q

/-- Nonvanishing `Real.log (q : ℝ) ≠ 0` of the logarithmic base of an Archimedean Weil
`q`-number. -/
theorem IsArchimedeanWeilNumber.log_cast_q_ne_zero {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : Real.log (q : ℝ) ≠ 0 :=
  ne_of_gt h.log_cast_q_pos

/-- Every Archimedean Weil `q`-number has strictly positive modulus `0 < ‖β‖`. -/
theorem IsArchimedeanWeilNumber.norm_pos {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : 0 < ‖β‖ := by
  have hsq_pos : 0 < ‖β‖ ^ 2 := by
    rw [h.norm_sq]
    exact zpow_pos h.cast_q_pos w
  have hne : ‖β‖ ≠ 0 := by
    intro hzero
    rw [hzero] at hsq_pos
    norm_num at hsq_pos
  exact lt_of_le_of_ne (norm_nonneg β) hne.symm

/-- Every Archimedean Weil `q`-number is nonzero in `ℂ`. -/
theorem IsArchimedeanWeilNumber.ne_zero {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : β ≠ 0 :=
  norm_pos_iff.mp h.norm_pos

/-- Exact Archimedean modulus `‖β‖ = (q : ℝ) ^ ((w : ℝ) / 2)` of an Archimedean Weil `q`-number
of weight `w`. -/
theorem IsArchimedeanWeilNumber.norm_eq_rpow {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : ‖β‖ = (q : ℝ) ^ ((w : ℝ) / 2) := by
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := le_of_lt h.cast_q_pos
  have hrhs_nonneg : 0 ≤ (q : ℝ) ^ ((w : ℝ) / 2) := Real.rpow_nonneg hq_nonneg ((w : ℝ) / 2)
  rw [← sq_eq_sq₀ (norm_nonneg β) hrhs_nonneg]
  rw [h.norm_sq, ← Real.rpow_natCast ((q : ℝ) ^ ((w : ℝ) / 2)) 2, ← Real.rpow_mul hq_nonneg]
  have hexp : (w : ℝ) / 2 * ((2 : ℕ) : ℝ) = (w : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_intCast]

/-- For `2 ≤ q`, `IsArchimedeanWeilNumber q w β` is equivalent to
`‖β‖ = (q : ℝ) ^ ((w : ℝ) / 2)`. -/
theorem isArchimedeanWeilNumber_iff_norm_eq_rpow {q : ℕ} (hq : 2 ≤ q) (w : ℤ) (β : ℂ) :
    IsArchimedeanWeilNumber q w β ↔ ‖β‖ = (q : ℝ) ^ ((w : ℝ) / 2) := by
  constructor
  · exact IsArchimedeanWeilNumber.norm_eq_rpow
  · intro hnorm
    refine ⟨hq, ?_⟩
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    rw [hnorm, ← Real.rpow_natCast ((q : ℝ) ^ ((w : ℝ) / 2)) 2, ← Real.rpow_mul hq_nonneg]
    have hexp : (w : ℝ) / 2 * ((2 : ℕ) : ℝ) = (w : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_intCast]

/-- Exact logarithmic modulus `Real.log ‖β‖ = ((w : ℝ) / 2) * Real.log (q : ℝ)`. -/
theorem IsArchimedeanWeilNumber.log_norm {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : Real.log ‖β‖ = ((w : ℝ) / 2) * Real.log (q : ℝ) := by
  rw [h.norm_eq_rpow, Real.log_rpow h.cast_q_pos]

/-- Exact logarithmic weight extraction `2 * Real.log ‖β‖ / Real.log (q : ℝ) = (w : ℝ)`. -/
theorem IsArchimedeanWeilNumber.two_mul_log_norm_div_log {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : 2 * Real.log ‖β‖ / Real.log (q : ℝ) = (w : ℝ) := by
  have hlog_ne : Real.log (q : ℝ) ≠ 0 := h.log_cast_q_ne_zero
  rw [h.log_norm]
  field_simp [hlog_ne]

/-- With explicit domain guards `2 ≤ q` and `β ≠ 0`, `IsArchimedeanWeilNumber q w β` is equivalent
to `Real.log ‖β‖ = ((w : ℝ) / 2) * Real.log (q : ℝ)`. -/
theorem isArchimedeanWeilNumber_iff_log_norm {q : ℕ} (hq : 2 ≤ q) {w : ℤ} {β : ℂ} (hβ : β ≠ 0) :
    IsArchimedeanWeilNumber q w β ↔ Real.log ‖β‖ = ((w : ℝ) / 2) * Real.log (q : ℝ) := by
  constructor
  · exact IsArchimedeanWeilNumber.log_norm
  · intro hlog
    rw [isArchimedeanWeilNumber_iff_norm_eq_rpow hq]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hq)
    have hnorm_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ
    have hrpow_pos : 0 < (q : ℝ) ^ ((w : ℝ) / 2) := Real.rpow_pos_of_pos hq_pos ((w : ℝ) / 2)
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr hnorm_pos) (Set.mem_Ioi.mpr hrpow_pos)
    rw [hlog, Real.log_rpow hq_pos]

/-- With explicit domain guards `2 ≤ q` and `β ≠ 0`, `IsArchimedeanWeilNumber q w β` is equivalent
to `2 * Real.log ‖β‖ / Real.log (q : ℝ) = (w : ℝ)`. -/
theorem isArchimedeanWeilNumber_iff_log_ratio {q : ℕ} (hq : 2 ≤ q) {w : ℤ} {β : ℂ} (hβ : β ≠ 0) :
    IsArchimedeanWeilNumber q w β ↔ 2 * Real.log ‖β‖ / Real.log (q : ℝ) = (w : ℝ) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr (lt_of_lt_of_le (by decide : 1 < 2) hq)
  have hlog_ne : Real.log (q : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hq1)
  rw [isArchimedeanWeilNumber_iff_log_norm hq hβ]
  constructor
  · intro hlog
    rw [hlog]
    field_simp [hlog_ne]
  · intro hrat
    have hmul : 2 * Real.log ‖β‖ = (w : ℝ) * Real.log (q : ℝ) := (div_eq_iff hlog_ne).mp hrat
    linarith

/-- Uniqueness of integer weight: if `IsArchimedeanWeilNumber q w₁ β` and
`IsArchimedeanWeilNumber q w₂ β`, then `w₁ = w₂`. -/
theorem IsArchimedeanWeilNumber.weight_unique {q : ℕ} {w₁ w₂ : ℤ} {β : ℂ}
    (h₁ : IsArchimedeanWeilNumber q w₁ β) (h₂ : IsArchimedeanWeilNumber q w₂ β) : w₁ = w₂ :=
  Int.cast_injective (h₁.two_mul_log_norm_div_log.symm.trans h₂.two_mul_log_norm_div_log)

/-- For `2 ≤ q`, weight-`0` Archimedean Weil `q`-numbers are precisely the unit-modulus complex
numbers. -/
theorem isArchimedeanWeilNumber_zero_iff {q : ℕ} (hq : 2 ≤ q) (β : ℂ) :
    IsArchimedeanWeilNumber q 0 β ↔ ‖β‖ = 1 := by
  rw [isArchimedeanWeilNumber_iff_norm_eq_rpow hq]
  simp

/-- `1 : ℂ` is an Archimedean Weil `q`-number of weight `0` for every `2 ≤ q`. -/
theorem isArchimedeanWeilNumber_one {q : ℕ} (hq : 2 ≤ q) : IsArchimedeanWeilNumber q 0 1 :=
  (isArchimedeanWeilNumber_zero_iff hq 1).mpr norm_one

/-- `-1 : ℂ` is an Archimedean Weil `q`-number of weight `0` for every `2 ≤ q`. -/
theorem isArchimedeanWeilNumber_neg_one {q : ℕ} (hq : 2 ≤ q) : IsArchimedeanWeilNumber q 0 (-1) :=
  (isArchimedeanWeilNumber_zero_iff hq (-1)).mpr (by simp)

/-- The natural cast `(q : ℂ)` is an Archimedean Weil `q`-number of pure weight `2` for every
`2 ≤ q`. -/
theorem isArchimedeanWeilNumber_natCast_self {q : ℕ} (hq : 2 ≤ q) :
    IsArchimedeanWeilNumber q 2 (q : ℂ) := by
  refine ⟨hq, ?_⟩
  rw [Complex.norm_natCast]
  rfl

/-- Every integer power `(q : ℂ) ^ c` (`c : ℤ`) is an Archimedean Weil `q`-number of pure weight
`2 * c`. -/
theorem isArchimedeanWeilNumber_zpow_self {q : ℕ} (hq : 2 ≤ q) (c : ℤ) :
    IsArchimedeanWeilNumber q (2 * c) ((q : ℂ) ^ c) := by
  refine ⟨hq, ?_⟩
  rw [norm_zpow, Complex.norm_natCast, ← zpow_natCast ((q : ℝ) ^ c) 2, ← zpow_mul]
  congr 1
  ring

/-- Product closure: multiplying Archimedean Weil `q`-numbers of weights `w₁` and `w₂` yields
weight `w₁ + w₂`. -/
theorem IsArchimedeanWeilNumber.mul {q : ℕ} {w₁ w₂ : ℤ} {β₁ β₂ : ℂ}
    (h₁ : IsArchimedeanWeilNumber q w₁ β₁) (h₂ : IsArchimedeanWeilNumber q w₂ β₂) :
    IsArchimedeanWeilNumber q (w₁ + w₂) (β₁ * β₂) :=
  ⟨h₁.two_le, by
    rw [norm_mul, mul_pow, h₁.norm_sq, h₂.norm_sq]
    exact (zpow_add₀ (ne_of_gt h₁.cast_q_pos) w₁ w₂).symm⟩

/-- Negation preserves the weight of any Archimedean Weil `q`-number. -/
theorem IsArchimedeanWeilNumber.neg {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : IsArchimedeanWeilNumber q w (-β) :=
  ⟨h.two_le, (norm_neg β).symm ▸ h.norm_sq⟩

/-- Inversion negates the weight of any Archimedean Weil `q`-number. -/
theorem IsArchimedeanWeilNumber.inv {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : IsArchimedeanWeilNumber q (-w) β⁻¹ :=
  ⟨h.two_le, by rw [norm_inv, inv_pow, h.norm_sq, zpow_neg]⟩

/-- Quotient closure: dividing Archimedean Weil `q`-numbers of weights `w₁` and `w₂` yields
weight `w₁ - w₂`. -/
theorem IsArchimedeanWeilNumber.div {q : ℕ} {w₁ w₂ : ℤ} {β₁ β₂ : ℂ}
    (h₁ : IsArchimedeanWeilNumber q w₁ β₁) (h₂ : IsArchimedeanWeilNumber q w₂ β₂) :
    IsArchimedeanWeilNumber q (w₁ - w₂) (β₁ / β₂) := by
  rw [sub_eq_add_neg, div_eq_mul_inv]
  exact h₁.mul h₂.inv

/-- Natural power closure: for every `k : ℕ`, `β ^ k` is an Archimedean Weil `q`-number of weight
`k * w`. -/
theorem IsArchimedeanWeilNumber.pow {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) (k : ℕ) :
    IsArchimedeanWeilNumber q ((k : ℤ) * w) (β ^ k) := by
  refine ⟨h.two_le, ?_⟩
  rw [norm_pow, ← pow_mul, mul_comm k 2, pow_mul, h.norm_sq, ← zpow_natCast ((q : ℝ) ^ w) k,
    ← zpow_mul]
  congr 1
  ring

/-- Integer power closure: for every `m : ℤ`, `β ^ m` is an Archimedean Weil `q`-number of weight
`m * w`. -/
theorem IsArchimedeanWeilNumber.zpow {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) (m : ℤ) :
    IsArchimedeanWeilNumber q (m * w) (β ^ m) := by
  refine ⟨h.two_le, ?_⟩
  rw [norm_zpow, ← zpow_natCast (‖β‖ ^ m) 2, ← zpow_mul, mul_comm m ((2 : ℕ) : ℤ), zpow_mul,
    zpow_natCast, h.norm_sq, ← zpow_mul]
  congr 1
  ring

/-- Complex conjugation preserves the weight of any Archimedean Weil `q`-number. -/
theorem IsArchimedeanWeilNumber.conj {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : IsArchimedeanWeilNumber q w (starRingEnd ℂ β) := by
  refine ⟨h.two_le, ?_⟩
  rw [Complex.norm_conj]
  exact h.norm_sq

/-- Complex conjugation invariance equivalence for `IsArchimedeanWeilNumber`. -/
@[scoped simp]
theorem isArchimedeanWeilNumber_conj_iff {q : ℕ} {w : ℤ} {β : ℂ} :
    IsArchimedeanWeilNumber q w (starRingEnd ℂ β) ↔ IsArchimedeanWeilNumber q w β :=
  ⟨fun h ↦ Complex.conj_conj β ▸ h.conj, IsArchimedeanWeilNumber.conj⟩

/-- Algebraic Weil identity `β * starRingEnd ℂ β = (q : ℂ) ^ w` for any Archimedean Weil
`q`-number. -/
theorem IsArchimedeanWeilNumber.mul_conj_eq_zpow {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : β * starRingEnd ℂ β = (q : ℂ) ^ w := by
  rw [Complex.mul_conj, h.normSq_eq, Complex.ofReal_zpow, Complex.ofReal_natCast]

/-- Poincaré/Tate-twist quotient duality: `(q : ℂ) ^ c / β` has pure weight `2 * c - w`. -/
theorem IsArchimedeanWeilNumber.poincareDual_div {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) (c : ℤ) :
    IsArchimedeanWeilNumber q (2 * c - w) ((q : ℂ) ^ c / β) :=
  (isArchimedeanWeilNumber_zpow_self h.two_le c).div h

/-- Conjugate-inverse Tate-twist duality: `(q : ℂ) ^ c * (starRingEnd ℂ β)⁻¹` has weight
`2 * c - w`. -/
theorem IsArchimedeanWeilNumber.poincareDual_conj_inv {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) (c : ℤ) :
    IsArchimedeanWeilNumber q (2 * c - w) ((q : ℂ) ^ c * (starRingEnd ℂ β)⁻¹) := by
  rw [← div_eq_mul_inv]
  exact (isArchimedeanWeilNumber_zpow_self h.two_le c).div h.conj

/-- Natural-exponent Poincaré conjugate duality: `(q : ℂ) ^ d / starRingEnd ℂ β` has weight
`2 * d - w`. -/
theorem IsArchimedeanWeilNumber.poincareDual_natPow_div_conj {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) (d : ℕ) :
    IsArchimedeanWeilNumber q (2 * (d : ℤ) - w) ((q : ℂ) ^ d / starRingEnd ℂ β) := by
  rw [(zpow_natCast (q : ℂ) d).symm]
  exact (isArchimedeanWeilNumber_zpow_self h.two_le (d : ℤ)).div h.conj

/-- Finite-product weight additivity over `s : Finset ι` (`2 ≤ q`). -/
theorem IsArchimedeanWeilNumber.finset_prod {ι : Type*} (s : Finset ι) {q : ℕ} (hq : 2 ≤ q)
    (w : ι → ℤ) (f : ι → ℂ) (hf : ∀ i ∈ s, IsArchimedeanWeilNumber q (w i) (f i)) :
    IsArchimedeanWeilNumber q (∑ i ∈ s, w i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact isArchimedeanWeilNumber_one hq
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Strict positivity `0 < O.card` for any Archimedean Weil orbit `O`. -/
theorem IsArchimedeanWeilOrbit.card_pos {q : ℕ} {w : ℤ} {O : Finset ℂ}
    (hO : IsArchimedeanWeilOrbit q w O) : 0 < O.card := by
  rcases hO with ⟨_, hne, _, _⟩
  exact Finset.card_pos.mpr hne

/-- The orbit product `∏ β ∈ O, β` of an Archimedean Weil `q`-orbit of weight `w` has weight
`O.card * w`. -/
theorem IsArchimedeanWeilOrbit.prod_isArchimedeanWeilNumber {q : ℕ} {w : ℤ} {O : Finset ℂ}
    (hO : IsArchimedeanWeilOrbit q w O) :
    IsArchimedeanWeilNumber q ((O.card : ℤ) * w) (∏ β ∈ O, β) := by
  rcases hO with ⟨hq, _, _, hmem⟩
  have hprod :=
    IsArchimedeanWeilNumber.finset_prod O hq (fun _ ↦ w) (fun β ↦ β) (fun β hβ ↦ hmem β hβ)
  have hsum : (∑ _ ∈ O, w) = (O.card : ℤ) * w := by simp only [Finset.sum_const, nsmul_eq_mul]
  rwa [hsum] at hprod

/-- Every Archimedean Weil `q`-number `β` generates a conjugate-stable Archimedean Weil `q`-orbit
`{β, starRingEnd ℂ β}`. -/
theorem IsArchimedeanWeilNumber.isArchimedeanWeilOrbit_conjPair {q : ℕ} {w : ℤ} {β : ℂ}
    (h : IsArchimedeanWeilNumber q w β) : IsArchimedeanWeilOrbit q w {β, starRingEnd ℂ β} := by
  refine ⟨h.two_le, ⟨β, by simp⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    exact hz.elim (fun h1 ↦ Or.inr (congrArg (starRingEnd ℂ) h1))
      (fun h2 ↦ Or.inl (h2.symm ▸ Complex.conj_conj β))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz.elim (fun h1 ↦ h1 ▸ h) (fun h2 ↦ h2 ▸ h.conj)

/-! ### 2. Pure Frobenius Eigenvalue Spectra of General Integer Weight -/

/-- Spectral tuple of `n` complex Frobenius eigenvalues over a finite residue field of cardinality
`residueCard`. -/
@[ext]
structure FrobeniusEigenSpectrum (n : ℕ) where
  /-- Cardinality `q` of the finite residue field. -/
  residueCard : ℕ
  /-- Indexed tuple `(β_0, …, β_{n-1})` of Frobenius eigenvalues in `ℂ`. -/
  eigenvalues : Fin n → ℂ

/-- Lefschetz/Kottwitz Frobenius trace `∑ j : Fin n, S.eigenvalues j`. -/
@[expose]
def frobeniusTrace {n : ℕ} (S : FrobeniusEigenSpectrum n) : ℂ := ∑ j : Fin n, S.eigenvalues j

/-- `k`-th Adams/Newton power-sum trace `∑ j : Fin n, S.eigenvalues j ^ k`. -/
@[expose]
def frobeniusAdamsTrace {n : ℕ} (S : FrobeniusEigenSpectrum n) (k : ℕ) : ℂ :=
  ∑ j : Fin n, S.eigenvalues j ^ k

/-- At exponent `0`, `frobeniusAdamsTrace S 0 = (n : ℂ)`. -/
@[scoped simp]
theorem frobeniusAdamsTrace_zero {n : ℕ} (S : FrobeniusEigenSpectrum n) :
    frobeniusAdamsTrace S 0 = (n : ℂ) := by simp [frobeniusAdamsTrace]

/-- At exponent `1`, `frobeniusAdamsTrace S 1 = frobeniusTrace S`. -/
@[scoped simp]
theorem frobeniusAdamsTrace_one {n : ℕ} (S : FrobeniusEigenSpectrum n) :
    frobeniusAdamsTrace S 1 = frobeniusTrace S := by simp [frobeniusAdamsTrace, frobeniusTrace]

/-- Frobenius determinant `∏ j : Fin n, S.eigenvalues j`. -/
@[expose]
def frobeniusDet {n : ℕ} (S : FrobeniusEigenSpectrum n) : ℂ := ∏ j : Fin n, S.eigenvalues j

/-- Degree-`k` unramified base-change Frobenius spectrum replacing `q` by `q ^ k` and `β_j` by
`β_j ^ k`. -/
@[expose]
def frobeniusBaseChange {n : ℕ} (S : FrobeniusEigenSpectrum n) (k : ℕ) :
    FrobeniusEigenSpectrum n where
  residueCard := S.residueCard ^ k
  eigenvalues := fun j ↦ S.eigenvalues j ^ k

/-- Reverse characteristic polynomial `∏ j : Fin n, (1 - S.eigenvalues j * X)`. -/
@[expose]
def frobeniusCharPoly {n : ℕ} (S : FrobeniusEigenSpectrum n) (X : ℂ) : ℂ :=
  ∏ j : Fin n, (1 - S.eigenvalues j * X)

/-- Normalization `frobeniusCharPoly S 0 = 1` at `X = 0`. -/
@[scoped simp]
theorem frobeniusCharPoly_zero {n : ℕ} (S : FrobeniusEigenSpectrum n) :
    frobeniusCharPoly S 0 = 1 := by simp [frobeniusCharPoly]

/-- General-weight Weil purity predicate for a rank-`n` Frobenius eigenvalue spectrum of integer
weight `w`. -/
@[expose]
def HasPureWeight (n : ℕ) (w : ℤ) (S : FrobeniusEigenSpectrum n) : Prop :=
  2 ≤ S.residueCard ∧ ∀ j : Fin n, IsArchimedeanWeilNumber S.residueCard w (S.eigenvalues j)

/-- Primary Gaussian prime `1 + 2i ∈ ℤ[i]` above the split rational prime `5`. -/
@[expose]
def gaussPrimeFive : ℂ := 1 + 2 * Complex.I

/-- Conjugate Gaussian prime `1 - 2i ∈ ℤ[i]` above `5`. -/
@[expose]
def gaussPrimeFiveConj : ℂ := 1 - 2 * Complex.I

/-- Squared modulus `‖1 + 2i‖ ^ 2 = 5`. -/
theorem norm_sq_gaussPrimeFive : ‖gaussPrimeFive‖ ^ 2 = (5 : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [gaussPrimeFive]
  norm_num

/-- Squared modulus `‖1 - 2i‖ ^ 2 = 5`. -/
theorem norm_sq_gaussPrimeFiveConj : ‖gaussPrimeFiveConj‖ ^ 2 = (5 : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [gaussPrimeFiveConj]
  norm_num

/-- Closed ground realization: `1 + 2i` is an Archimedean Weil `5`-number of weight `1`. -/
theorem isArchimedeanWeilNumber_gaussPrimeFive : IsArchimedeanWeilNumber 5 1 gaussPrimeFive :=
  ⟨by decide, by simpa using norm_sq_gaussPrimeFive⟩

/-- Closed higher-weight ground realization: `(1 + 2i) ^ 2` is an Archimedean Weil `5`-number of
weight `2`. -/
theorem isArchimedeanWeilNumber_gaussPrimeFive_sq :
    IsArchimedeanWeilNumber 5 2 (gaussPrimeFive ^ 2) := by
  simpa using isArchimedeanWeilNumber_gaussPrimeFive.pow 2

/-- Closed Archimedean Weil `5`-orbit `{1 + 2i, 1 - 2i}` of weight `1`. -/
theorem isArchimedeanWeilOrbit_gaussFiveOrbit :
    IsArchimedeanWeilOrbit 5 1 {gaussPrimeFive, gaussPrimeFiveConj} := by
  have hconj : starRingEnd ℂ gaussPrimeFive = gaussPrimeFiveConj := by
    simp only [gaussPrimeFive, gaussPrimeFiveConj, map_add, map_one, map_mul, map_ofNat,
      Complex.conj_I]
    ring
  simpa [hconj] using isArchimedeanWeilNumber_gaussPrimeFive.isArchimedeanWeilOrbit_conjPair

/-- Closed Archimedean Weil `5`-orbit `{(1 + 2i) ^ 2, (1 - 2i) ^ 2}` of weight `2`. -/
theorem isArchimedeanWeilOrbit_gaussFiveSqOrbit :
    IsArchimedeanWeilOrbit 5 2 {gaussPrimeFive ^ 2, gaussPrimeFiveConj ^ 2} := by
  have hconj : starRingEnd ℂ (gaussPrimeFive ^ 2) = gaussPrimeFiveConj ^ 2 := by
    simp only [gaussPrimeFive, gaussPrimeFiveConj, map_pow, map_add, map_one, map_mul, map_ofNat,
      Complex.conj_I]
    ring
  simpa [hconj] using isArchimedeanWeilNumber_gaussPrimeFive_sq.isArchimedeanWeilOrbit_conjPair

/-- Closed rank-`2` ground spectrum over `𝔽_5` with eigenvalues `1 + 2i` and `1 - 2i`. -/
@[expose]
def supersingularRankTwoSpectrum : FrobeniusEigenSpectrum 2 where
  residueCard := 5
  eigenvalues := ![gaussPrimeFive, gaussPrimeFiveConj]

/-- Exact Frobenius trace `frobeniusTrace supersingularRankTwoSpectrum = 2`. -/
@[scoped simp]
theorem frobeniusTrace_supersingularRankTwo : frobeniusTrace supersingularRankTwoSpectrum = 2 := by
  simp [frobeniusTrace, supersingularRankTwoSpectrum, Fin.sum_univ_two,
    gaussPrimeFive, gaussPrimeFiveConj]
  ring

/-- Exact Frobenius determinant `frobeniusDet supersingularRankTwoSpectrum = 5`. -/
@[scoped simp]
theorem frobeniusDet_supersingularRankTwo : frobeniusDet supersingularRankTwoSpectrum = 5 := by
  simp only [frobeniusDet, supersingularRankTwoSpectrum, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, gaussPrimeFive, gaussPrimeFiveConj]
  calc
    (1 + 2 * Complex.I) * (1 - 2 * Complex.I) = 1 - 4 * (Complex.I ^ 2) := by ring
    _ = 5 := by
      rw [Complex.I_sq]
      norm_num

/-- Unconditional pure weight-`1` proof for `supersingularRankTwoSpectrum`. -/
theorem hasPureWeight_supersingularRankTwo : HasPureWeight 2 1 supersingularRankTwoSpectrum := by
  refine ⟨by decide, fun j ↦ ?_⟩
  fin_cases j
  · exact ⟨by decide, by simpa [supersingularRankTwoSpectrum] using norm_sq_gaussPrimeFive⟩
  · exact ⟨by decide, by simpa [supersingularRankTwoSpectrum] using norm_sq_gaussPrimeFiveConj⟩

/-- Closed rank-`3` ground spectrum over `𝔽_5` with eigenvalues `(1 + 2i)^2`, `5`, `(1 - 2i)^2`
of pure weight `2`. -/
@[expose]
def gaussianRankThreeSpectrum : FrobeniusEigenSpectrum 3 where
  residueCard := 5
  eigenvalues := ![gaussPrimeFive ^ 2, 5, gaussPrimeFiveConj ^ 2]

/-- Unconditional pure weight-`2` proof for `gaussianRankThreeSpectrum`. -/
theorem hasPureWeight_gaussianRankThree : HasPureWeight 3 2 gaussianRankThreeSpectrum := by
  have hw1 : IsArchimedeanWeilNumber 5 1 gaussPrimeFive :=
    ⟨by decide, by simpa using norm_sq_gaussPrimeFive⟩
  have hw2 : IsArchimedeanWeilNumber 5 1 gaussPrimeFiveConj :=
    ⟨by decide, by simpa using norm_sq_gaussPrimeFiveConj⟩
  refine ⟨by decide, fun j ↦ ?_⟩
  fin_cases j
  · simpa [gaussianRankThreeSpectrum] using hw1.pow 2
  · simpa [gaussianRankThreeSpectrum] using
      isArchimedeanWeilNumber_natCast_self (q := 5) (by decide)
  · simpa [gaussianRankThreeSpectrum] using hw2.pow 2

/-- Closed rank-`4` ground spectrum over `𝔽_5` with eigenvalues `(1 + 2i)^3`, `5(1 + 2i)`,
`5(1 - 2i)`, `(1 - 2i)^3` of pure weight `3`. -/
@[expose]
def eisensteinFreeRankFourSpectrum : FrobeniusEigenSpectrum 4 where
  residueCard := 5
  eigenvalues :=
    ![gaussPrimeFive ^ 3, 5 * gaussPrimeFive, 5 * gaussPrimeFiveConj, gaussPrimeFiveConj ^ 3]

/-- Unconditional pure weight-`3` proof for `eisensteinFreeRankFourSpectrum`. -/
theorem hasPureWeight_eisensteinFreeRankFour :
    HasPureWeight 4 3 eisensteinFreeRankFourSpectrum := by
  have hw1 : IsArchimedeanWeilNumber 5 1 gaussPrimeFive :=
    ⟨by decide, by simpa using norm_sq_gaussPrimeFive⟩
  have hw2 : IsArchimedeanWeilNumber 5 1 gaussPrimeFiveConj :=
    ⟨by decide, by simpa using norm_sq_gaussPrimeFiveConj⟩
  have h5 : IsArchimedeanWeilNumber 5 2 (5 : ℂ) :=
    isArchimedeanWeilNumber_natCast_self (q := 5) (by decide)
  refine ⟨by decide, fun j ↦ ?_⟩
  fin_cases j
  · simpa [eisensteinFreeRankFourSpectrum] using hw1.pow 3
  · simpa [eisensteinFreeRankFourSpectrum] using h5.mul hw1
  · simpa [eisensteinFreeRankFourSpectrum] using h5.mul hw2
  · simpa [eisensteinFreeRankFourSpectrum] using hw2.pow 3

/-- Pure weight-`w` Archimedean Weil property of the `j`-th Frobenius eigenvalue. -/
theorem HasPureWeight.eigenvalue_isArchimedeanWeilNumber {n : ℕ} {w : ℤ}
    {S : FrobeniusEigenSpectrum n} (hS : HasPureWeight n w S) (j : Fin n) :
    IsArchimedeanWeilNumber S.residueCard w (S.eigenvalues j) := hS.right j

/-- Exact Archimedean modulus `‖S.eigenvalues j‖ = q ^ (w / 2)` for every eigenvalue in a pure
weight-`w` Frobenius spectrum. -/
theorem HasPureWeight.eigenvalue_norm {n : ℕ} {w : ℤ} {S : FrobeniusEigenSpectrum n}
    (hS : HasPureWeight n w S) (j : Fin n) :
    ‖S.eigenvalues j‖ = (S.residueCard : ℝ) ^ ((w : ℝ) / 2) :=
  (hS.eigenvalue_isArchimedeanWeilNumber j).norm_eq_rpow

/-- Every eigenvalue in a pure weight-`w` Frobenius spectrum is nonzero. -/
theorem HasPureWeight.eigenvalue_ne_zero {n : ℕ} {w : ℤ} {S : FrobeniusEigenSpectrum n}
    (hS : HasPureWeight n w S) (j : Fin n) : S.eigenvalues j ≠ 0 :=
  (hS.eigenvalue_isArchimedeanWeilNumber j).ne_zero

/-- Conjugate-self-dual product `β_j * conj(β_j) = q ^ w` for every eigenvalue in a pure
weight-`w` Frobenius spectrum. -/
theorem HasPureWeight.mul_conj_eigenvalue {n : ℕ} {w : ℤ} {S : FrobeniusEigenSpectrum n}
    (hS : HasPureWeight n w S) (j : Fin n) :
    S.eigenvalues j * starRingEnd ℂ (S.eigenvalues j) = (S.residueCard : ℂ) ^ w :=
  (hS.eigenvalue_isArchimedeanWeilNumber j).mul_conj_eq_zpow

/-- Lefschetz/Kottwitz Frobenius trace bound `‖frobeniusTrace S‖ ≤ n * q ^ (w / 2)`. -/
theorem HasPureWeight.norm_frobeniusTrace_le {n : ℕ} {w : ℤ} {S : FrobeniusEigenSpectrum n}
    (hS : HasPureWeight n w S) :
    ‖frobeniusTrace S‖ ≤ (n : ℝ) * (S.residueCard : ℝ) ^ ((w : ℝ) / 2) := by
  calc
    ‖frobeniusTrace S‖ = ‖∑ j : Fin n, S.eigenvalues j‖ := rfl
    _ ≤ ∑ j : Fin n, ‖S.eigenvalues j‖ := norm_sum_le Finset.univ S.eigenvalues
    _ = ∑ _ : Fin n, (S.residueCard : ℝ) ^ ((w : ℝ) / 2) :=
      Finset.sum_congr rfl (fun j _ ↦ hS.eigenvalue_norm j)
    _ = (n : ℝ) * (S.residueCard : ℝ) ^ ((w : ℝ) / 2) := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Explicit sum-form Lefschetz/Kottwitz Frobenius trace bound. -/
theorem HasPureWeight.norm_sum_eigenvalues_le {n : ℕ} {w : ℤ} {S : FrobeniusEigenSpectrum n}
    (hS : HasPureWeight n w S) :
    ‖∑ j : Fin n, S.eigenvalues j‖ ≤ (n : ℝ) * (S.residueCard : ℝ) ^ ((w : ℝ) / 2) :=
  hS.norm_frobeniusTrace_le

/-- `k`-th power purity: `S.eigenvalues j ^ k` is an Archimedean Weil `S.residueCard`-number of
weight `k * w`. -/
theorem HasPureWeight.eigenvalue_pow_isArchimedeanWeilNumber {n : ℕ} {w : ℤ}
    {S : FrobeniusEigenSpectrum n} (hS : HasPureWeight n w S) (k : ℕ) (j : Fin n) :
    IsArchimedeanWeilNumber S.residueCard ((k : ℤ) * w) (S.eigenvalues j ^ k) :=
  (hS.eigenvalue_isArchimedeanWeilNumber j).pow k

/-- Base-change Adams/Newton trace bound `‖frobeniusAdamsTrace S k‖ ≤ n * q ^ (k * w / 2)` for
all `k : ℕ`. -/
theorem HasPureWeight.norm_frobeniusAdamsTrace_le {n : ℕ} {w : ℤ}
    {S : FrobeniusEigenSpectrum n} (hS : HasPureWeight n w S) (k : ℕ) :
    ‖frobeniusAdamsTrace S k‖ ≤ (n : ℝ) * (S.residueCard : ℝ) ^ (((k : ℝ) * (w : ℝ)) / 2) := by
  calc
    ‖frobeniusAdamsTrace S k‖ = ‖∑ j : Fin n, S.eigenvalues j ^ k‖ := rfl
    _ ≤ ∑ j : Fin n, ‖S.eigenvalues j ^ k‖ :=
      norm_sum_le Finset.univ (fun j ↦ S.eigenvalues j ^ k)
    _ = ∑ _ : Fin n, (S.residueCard : ℝ) ^ (((k : ℝ) * (w : ℝ)) / 2) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      simpa using (hS.eigenvalue_pow_isArchimedeanWeilNumber k j).norm_eq_rpow
    _ = (n : ℝ) * (S.residueCard : ℝ) ^ (((k : ℝ) * (w : ℝ)) / 2) := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Unramified degree-`k` base-change stability (`1 ≤ k`) for `frobeniusBaseChange S k`. -/
theorem HasPureWeight.baseChange {n : ℕ} {w : ℤ} {S : FrobeniusEigenSpectrum n}
    (hS : HasPureWeight n w S) {k : ℕ} (hk : 1 ≤ k) :
    HasPureWeight n w (frobeniusBaseChange S k) := by
  have hqk : 2 ≤ S.residueCard ^ k := by
    calc
      2 ≤ S.residueCard ^ 1 := by
        rw [pow_one]
        exact hS.left
      _ ≤ S.residueCard ^ k :=
        Nat.pow_le_pow_right (le_trans (by decide : 1 ≤ 2) hS.left) hk
  refine ⟨hqk, fun j ↦ ⟨hqk, ?_⟩⟩
  change ‖S.eigenvalues j ^ k‖ ^ 2 = ((S.residueCard ^ k : ℕ) : ℝ) ^ w
  have hpow := (hS.eigenvalue_pow_isArchimedeanWeilNumber k j).norm_sq
  rw [hpow, Nat.cast_pow, ← zpow_natCast (S.residueCard : ℝ) k, ← zpow_mul]

/-- Determinant character purity: `frobeniusDet S` is an Archimedean Weil `S.residueCard`-number
of pure weight `n * w`. -/
theorem HasPureWeight.frobeniusDet_isArchimedeanWeilNumber {n : ℕ} {w : ℤ}
    {S : FrobeniusEigenSpectrum n} (hS : HasPureWeight n w S) :
    IsArchimedeanWeilNumber S.residueCard ((n : ℤ) * w) (frobeniusDet S) := by
  have hprod :=
    IsArchimedeanWeilNumber.finset_prod Finset.univ hS.left
      (fun _ : Fin n ↦ w) S.eigenvalues (fun j _ ↦ hS.eigenvalue_isArchimedeanWeilNumber j)
  have hsum : (∑ _ : Fin n, w) = (n : ℤ) * w := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rwa [hsum] at hprod

/-- Squared modulus `‖∏ j : Fin n, S.eigenvalues j‖ ^ 2 = q ^ (n * w)` of the Frobenius
determinant. -/
theorem HasPureWeight.norm_sq_prod_eigenvalues {n : ℕ} {w : ℤ} {S : FrobeniusEigenSpectrum n}
    (hS : HasPureWeight n w S) :
    ‖∏ j : Fin n, S.eigenvalues j‖ ^ 2 = (S.residueCard : ℝ) ^ ((n : ℤ) * w) :=
  hS.frobeniusDet_isArchimedeanWeilNumber.norm_sq

/-- Reciprocal-root characterization of `frobeniusCharPoly` when every eigenvalue is nonzero. -/
theorem frobeniusCharPoly_eq_zero_iff {n : ℕ} {S : FrobeniusEigenSpectrum n}
    (hne : ∀ j : Fin n, S.eigenvalues j ≠ 0) (X : ℂ) :
    frobeniusCharPoly S X = 0 ↔ ∃ j : Fin n, X = (S.eigenvalues j)⁻¹ := by
  simp only [frobeniusCharPoly, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, eq_inv_of_mul_eq_one_right hj.symm⟩,
    fun ⟨j, hX⟩ ↦ ⟨j, hX ▸ (mul_inv_cancel₀ (hne j)).symm⟩⟩

/-- Non-vanishing of `frobeniusCharPoly S X` inside the open disk `‖X‖ < q ^ (-(w / 2))`. -/
theorem HasPureWeight.charPoly_ne_zero_of_norm_lt {n : ℕ} {w : ℤ}
    {S : FrobeniusEigenSpectrum n} (hS : HasPureWeight n w S) {X : ℂ}
    (hX : ‖X‖ < (S.residueCard : ℝ) ^ (-((w : ℝ) / 2))) :
    frobeniusCharPoly S X ≠ 0 := by
  rw [frobeniusCharPoly, Finset.prod_ne_zero_iff]
  intro j _
  have hq_pos : (0 : ℝ) < (S.residueCard : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hS.left)
  have hβ_pos : 0 < ‖S.eigenvalues j‖ := (hS.eigenvalue_isArchimedeanWeilNumber j).norm_pos
  have hprod_lt : ‖S.eigenvalues j * X‖ < 1 := by
    rw [norm_mul]
    calc
      ‖S.eigenvalues j‖ * ‖X‖
          < ‖S.eigenvalues j‖ * (S.residueCard : ℝ) ^ (-((w : ℝ) / 2)) :=
        mul_lt_mul_of_pos_left hX hβ_pos
      _ = (S.residueCard : ℝ) ^ ((w : ℝ) / 2) * (S.residueCard : ℝ) ^ (-((w : ℝ) / 2)) := by
        rw [hS.eigenvalue_norm j]
      _ = 1 := by
        rw [← Real.rpow_add hq_pos]
        simp
  intro hsub
  have heq : S.eigenvalues j * X = 1 := (sub_eq_zero.mp hsub).symm
  rw [heq, norm_one] at hprod_lt
  exact lt_irrefl (1 : ℝ) hprod_lt

/-- Non-vanishing of `frobeniusCharPoly S (q ^ (-s))` for `(w : ℝ) / 2 < s.re`. -/
theorem HasPureWeight.eulerFactor_ne_zero_of_re_gt {n : ℕ} {w : ℤ}
    {S : FrobeniusEigenSpectrum n} (hS : HasPureWeight n w S) (s : ℂ)
    (hs : (w : ℝ) / 2 < s.re) :
    frobeniusCharPoly S ((S.residueCard : ℂ) ^ (-s)) ≠ 0 := by
  apply hS.charPoly_ne_zero_of_norm_lt
  have hq_pos_nat : 0 < S.residueCard := lt_of_lt_of_le (by decide : 0 < 2) hS.left
  have hq_gt_one : (1 : ℝ) < (S.residueCard : ℝ) :=
    Nat.one_lt_cast.mpr (lt_of_lt_of_le (by decide : 1 < 2) hS.left)
  rw [Complex.norm_natCast_cpow_of_pos hq_pos_nat (-s), Complex.neg_re]
  exact (Real.rpow_lt_rpow_left_iff hq_gt_one).mpr (neg_lt_neg hs)

/-- Real-axis specialization of Euler-factor non-vanishing for real `s > w / 2`. -/
theorem HasPureWeight.eulerFactor_real_ne_zero {n : ℕ} {w : ℤ}
    {S : FrobeniusEigenSpectrum n} (hS : HasPureWeight n w S) (s : ℝ)
    (hs : (w : ℝ) / 2 < s) :
    frobeniusCharPoly S ((S.residueCard : ℂ) ^ (-(s : ℂ))) ≠ 0 :=
  hS.eulerFactor_ne_zero_of_re_gt (s : ℂ) (by simpa using hs)

/-- Every reciprocal Frobenius root `frobeniusCharPoly S X = 0` of a pure weight-`w` spectrum
lies on the critical circle `‖X‖ = q ^ (-(w / 2))`. -/
theorem HasPureWeight.norm_eq_of_charPoly_eq_zero {n : ℕ} {w : ℤ}
    {S : FrobeniusEigenSpectrum n} (hS : HasPureWeight n w S) {X : ℂ}
    (hzero : frobeniusCharPoly S X = 0) :
    ‖X‖ = (S.residueCard : ℝ) ^ (-((w : ℝ) / 2)) := by
  obtain ⟨j, rfl⟩ := (frobeniusCharPoly_eq_zero_iff hS.eigenvalue_ne_zero X).mp hzero
  rw [norm_inv, hS.eigenvalue_norm j, ← Real.rpow_neg (Nat.cast_nonneg S.residueCard)]

/-- Polarized Poincaré-duality squeeze (multiplicative pairing form): if `σ : Equiv.Perm (Fin n)`
pairs `S.eigenvalues (σ j) * conj(S.eigenvalues j) = q ^ w` and every eigenvalue satisfies
`‖S.eigenvalues j‖ ≤ q ^ (w / 2)` (`2 ≤ q`), then every eigenvalue is an Archimedean Weil
`q`-number of exact pure weight `w`. -/
theorem poincareDuality_purity_of_mul_pairing {n : ℕ} {w : ℤ} (S : FrobeniusEigenSpectrum n)
    (hq : 2 ≤ S.residueCard) (σ : Equiv.Perm (Fin n))
    (hpair : ∀ j : Fin n,
      S.eigenvalues (σ j) * starRingEnd ℂ (S.eigenvalues j) = (S.residueCard : ℂ) ^ w)
    (hbound : ∀ j : Fin n, ‖S.eigenvalues j‖ ≤ (S.residueCard : ℝ) ^ ((w : ℝ) / 2)) :
    ∀ j : Fin n, IsArchimedeanWeilNumber S.residueCard w (S.eigenvalues j) := by
  intro j
  have hq_pos : (0 : ℝ) < (S.residueCard : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hq)
  set B : ℝ := (S.residueCard : ℝ) ^ ((w : ℝ) / 2)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hq_pos ((w : ℝ) / 2)
  have hB_sq : B * B = (S.residueCard : ℝ) ^ w := by
    rw [← Real.rpow_add hq_pos]
    have hexp : (w : ℝ) / 2 + (w : ℝ) / 2 = (w : ℝ) := by ring
    rw [hexp, Real.rpow_intCast]
  have hmul_norm : ‖S.eigenvalues (σ j)‖ * ‖S.eigenvalues j‖ = B * B := by
    have hn_eq := congrArg norm (hpair j)
    rw [norm_mul, Complex.norm_conj, norm_zpow, Complex.norm_natCast] at hn_eq
    exact hn_eq.trans hB_sq.symm
  have hj_le : ‖S.eigenvalues j‖ ≤ B := hbound j
  have hσ_le : ‖S.eigenvalues (σ j)‖ ≤ B := hbound (σ j)
  have hσ_nonneg : 0 ≤ ‖S.eigenvalues (σ j)‖ := norm_nonneg (S.eigenvalues (σ j))
  have hj_eq : ‖S.eigenvalues j‖ = B := by
    by_contra hne
    have hj_lt : ‖S.eigenvalues j‖ < B := lt_of_le_of_ne hj_le hne
    have hprod_lt : ‖S.eigenvalues (σ j)‖ * ‖S.eigenvalues j‖ < B * B := by
      rcases eq_or_lt_of_le hσ_nonneg with h0 | hσ_pos
      · rw [← h0, zero_mul]
        exact mul_pos hB_pos hB_pos
      · calc
          ‖S.eigenvalues (σ j)‖ * ‖S.eigenvalues j‖ < ‖S.eigenvalues (σ j)‖ * B :=
            mul_lt_mul_of_pos_left hj_lt hσ_pos
          _ ≤ B * B := mul_le_mul_of_nonneg_right hσ_le (le_of_lt hB_pos)
    linarith
  rw [isArchimedeanWeilNumber_iff_norm_eq_rpow hq]
  simpa [B] using hj_eq

/-- Polarized Poincaré-duality squeeze (guarded quotient pairing form). -/
theorem poincareDuality_purity_of_div_pairing {n : ℕ} {w : ℤ} (S : FrobeniusEigenSpectrum n)
    (hq : 2 ≤ S.residueCard) (hne : ∀ j : Fin n, S.eigenvalues j ≠ 0) (σ : Equiv.Perm (Fin n))
    (hpair : ∀ j : Fin n,
      S.eigenvalues (σ j) = (S.residueCard : ℂ) ^ w / starRingEnd ℂ (S.eigenvalues j))
    (hbound : ∀ j : Fin n, ‖S.eigenvalues j‖ ≤ (S.residueCard : ℝ) ^ ((w : ℝ) / 2)) :
    ∀ j : Fin n, IsArchimedeanWeilNumber S.residueCard w (S.eigenvalues j) := by
  apply poincareDuality_purity_of_mul_pairing S hq σ _ hbound
  intro j
  rw [hpair j]
  exact div_mul_cancel₀ ((S.residueCard : ℂ) ^ w) ((map_ne_zero (starRingEnd ℂ)).mpr (hne j))

/-- Packaging of the polarized Poincaré-duality squeeze into `HasPureWeight n w S`. -/
theorem hasPureWeight_of_poincareDuality {n : ℕ} {w : ℤ} (S : FrobeniusEigenSpectrum n)
    (hq : 2 ≤ S.residueCard) (hne : ∀ j : Fin n, S.eigenvalues j ≠ 0) (σ : Equiv.Perm (Fin n))
    (hpair : ∀ j : Fin n,
      S.eigenvalues (σ j) = (S.residueCard : ℂ) ^ w / starRingEnd ℂ (S.eigenvalues j))
    (hbound : ∀ j : Fin n, ‖S.eigenvalues j‖ ≤ (S.residueCard : ℝ) ^ ((w : ℝ) / 2)) :
    HasPureWeight n w S :=
  ⟨hq, poincareDuality_purity_of_div_pairing S hq hne σ hpair hbound⟩

/-! ### 3. Number-Field Residue Norms and Monodromy-Graded Weight Purity -/

/-- Residue-field cardinality `p ^ f` of a finite place of residual characteristic `p` and
inertia degree `f`. -/
@[expose]
def residueNorm (p f : ℕ) : ℕ := p ^ f

/-- At split places (`f = 1`), `residueNorm p 1 = p`. -/
@[scoped simp]
theorem residueNorm_one (p : ℕ) : residueNorm p 1 = p := pow_one p

/-- For any prime `p` and inertia degree `1 ≤ f`, `2 ≤ residueNorm p f`. -/
theorem two_le_residueNorm {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) : 2 ≤ residueNorm p f := by
  change 2 ≤ p ^ f
  calc
    2 ≤ p ^ 1 := by
      rw [pow_one]
      exact hp.two_le
    _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf

/-- Rational prime `p = absNorm (Ideal.under ℤ P)` lying below an integral ideal `P` of `𝓞 F`. -/
@[expose]
noncomputable def primeBelow (F : Type*) [Field F]
    (P : Ideal (NumberField.RingOfIntegers F)) : ℕ :=
  Ideal.absNorm (Ideal.under ℤ P)

/-- Absolute inertia degree `f(P / p) = P.inertiaDeg ℤ` of an integral ideal `P` of `𝓞 F`. -/
@[expose]
noncomputable def placeInertiaDeg (F : Type*) [Field F]
    (P : Ideal (NumberField.RingOfIntegers F)) : ℕ :=
  P.inertiaDeg ℤ

/-- For every nonzero prime ideal `P` of `𝓞 F`, `primeBelow F P` is prime. -/
theorem primeBelow_prime (F : Type*) [Field F]
    (P : Ideal (NumberField.RingOfIntegers F)) [P.IsPrime] [NeZero P] :
    (primeBelow F P).Prime := Nat.absNorm_under_prime P

/-- For every prime ideal `P` of `𝓞 F`, `1 ≤ placeInertiaDeg F P`. -/
theorem one_le_placeInertiaDeg (F : Type*) [Field F] [NumberField F]
    (P : Ideal (NumberField.RingOfIntegers F)) [P.IsPrime] :
    1 ≤ placeInertiaDeg F P := Ideal.inertiaDeg_pos P ℤ

/-- Fundamental residue-norm factorization `Ideal.absNorm P = residueNorm p f` (`N(P) = p ^ f`)
for every prime ideal `P` of `𝓞 F` in an arbitrary number field `F`. -/
theorem absNorm_eq_residueNorm (F : Type*) [Field F] [NumberField F]
    (P : Ideal (NumberField.RingOfIntegers F)) [P.IsPrime] :
    Ideal.absNorm P = residueNorm (primeBelow F P) (placeInertiaDeg F P) := by
  rw [residueNorm, primeBelow, placeInertiaDeg]
  exact (Ideal.pow_inertiaDeg (Ideal.absNorm (Ideal.under ℤ P)) P).symm

/-- Every nonzero prime ideal `P` of `𝓞 F` in a number field `F` has `2 ≤ Ideal.absNorm P`. -/
theorem two_le_absNorm_prime (F : Type*) [Field F] [NumberField F]
    (P : Ideal (NumberField.RingOfIntegers F)) [P.IsPrime] [NeZero P] :
    2 ≤ Ideal.absNorm P := by
  rw [absNorm_eq_residueNorm F P]
  exact two_le_residueNorm (primeBelow_prime F P) (one_le_placeInertiaDeg F P)

/-- Equivalence between `IsArchimedeanWeilNumber (Ideal.absNorm P) w β` and
`IsArchimedeanWeilNumber (residueNorm (primeBelow F P) (placeInertiaDeg F P)) w β`. -/
theorem isArchimedeanWeilNumber_absNorm_iff (F : Type*) [Field F] [NumberField F]
    (P : Ideal (NumberField.RingOfIntegers F)) [P.IsPrime] (w : ℤ) (β : ℂ) :
    IsArchimedeanWeilNumber (Ideal.absNorm P) w β ↔
      IsArchimedeanWeilNumber (residueNorm (primeBelow F P) (placeInertiaDeg F P)) w β := by
  rw [absNorm_eq_residueNorm F P]

/-- Explicit `p ^ (f * w / 2)` Frobenius eigenvalue modulus at a prime ideal `P` of a general
number field `F`. -/
theorem HasPureWeight.eigenvalue_norm_of_primeIdeal
    (F : Type*) [Field F] [NumberField F]
    (P : Ideal (NumberField.RingOfIntegers F)) [P.IsPrime]
    {n : ℕ} {w : ℤ} {S : FrobeniusEigenSpectrum n}
    (hS : HasPureWeight n w S) (hcard : S.residueCard = Ideal.absNorm P) (j : Fin n) :
    ‖S.eigenvalues j‖ =
      (primeBelow F P : ℝ) ^ (((placeInertiaDeg F P : ℝ) * (w : ℝ)) / 2) := by
  have hp_nonneg : (0 : ℝ) ≤ (primeBelow F P : ℝ) := Nat.cast_nonneg (primeBelow F P)
  rw [hS.eigenvalue_norm j, hcard, absNorm_eq_residueNorm F P, residueNorm]
  rw [Nat.cast_pow, ← Real.rpow_natCast (primeBelow F P : ℝ) (placeInertiaDeg F P)]
  rw [← Real.rpow_mul hp_nonneg]
  congr 1
  ring

/-- Monodromy-graded Frobenius tuple of rank `n` at a (possibly ramified) finite place. -/
@[ext]
structure MonodromyGradedPiece (n : ℕ) where
  /-- Cardinality `q` of the finite residue field. -/
  residueCard : ℕ
  /-- Integer monodromy weight-filtration grading steps `(k_0, …, k_{n-1})`. -/
  monodromySteps : Fin n → ℤ
  /-- Semisimplified Frobenius eigenvalues `(β_0, …, β_{n-1})`. -/
  eigenvalues : Fin n → ℂ

/-- Underlying `FrobeniusEigenSpectrum n` obtained by forgetting monodromy steps. -/
@[expose]
def MonodromyGradedPiece.toFrobeniusSpectrum {n : ℕ} (M : MonodromyGradedPiece n) :
    FrobeniusEigenSpectrum n where
  residueCard := M.residueCard
  eigenvalues := M.eigenvalues

/-- Monodromy-graded weight purity predicate of central integer weight `w` and shifted weights
`w + k_j`. -/
@[expose]
def IsMonodromyWeightPure (n : ℕ) (w : ℤ) (M : MonodromyGradedPiece n) : Prop :=
  2 ≤ M.residueCard ∧
    ∀ j : Fin n, IsArchimedeanWeilNumber M.residueCard (w + M.monodromySteps j) (M.eigenvalues j)

/-- Monodromy `N^k : Gr_k ≃ Gr_{-k}` grading symmetry mediated by `σ : Equiv.Perm (Fin n)`. -/
@[expose]
def HasBalancedMonodromySymmetry {n : ℕ} (M : MonodromyGradedPiece n)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ j : Fin n, M.monodromySteps (σ j) = -M.monodromySteps j

/-- Closed unramified rank-`2` monodromy-graded ground piece at `q = 5` (`steps = ![0, 0]`). -/
@[expose]
def unramifiedRankTwoPiece : MonodromyGradedPiece 2 where
  residueCard := 5
  monodromySteps := ![0, 0]
  eigenvalues := ![gaussPrimeFive, gaussPrimeFiveConj]

/-- Unconditional weight-monodromy purity at central weight `1` for `unramifiedRankTwoPiece`. -/
theorem isMonodromyWeightPure_unramifiedRankTwoPiece :
    IsMonodromyWeightPure 2 1 unramifiedRankTwoPiece := by
  refine ⟨by decide, fun j ↦ ?_⟩
  fin_cases j
  · refine ⟨by decide, ?_⟩
    simp only [unramifiedRankTwoPiece]
    norm_num [norm_sq_gaussPrimeFive]
  · refine ⟨by decide, ?_⟩
    simp only [unramifiedRankTwoPiece]
    norm_num [norm_sq_gaussPrimeFiveConj]

/-- Balanced monodromy symmetry on `unramifiedRankTwoPiece` via the identity permutation. -/
theorem balancedSymmetry_unramifiedRankTwoPiece :
    HasBalancedMonodromySymmetry unramifiedRankTwoPiece (Equiv.refl (Fin 2)) := by
  intro j
  fin_cases j
  · rfl
  · rfl

/-- Closed Steinberg rank-`2` monodromy-graded ground piece at `q = 5` (`steps = ![-1, 1]`). -/
@[expose]
def steinbergRankTwoPiece : MonodromyGradedPiece 2 where
  residueCard := 5
  monodromySteps := ![-1, 1]
  eigenvalues := ![1, 5]

/-- Centered monodromy step sum `∑ j, steinbergRankTwoPiece.monodromySteps j = 0`. -/
@[scoped simp]
theorem sum_monodromySteps_steinbergRankTwoPiece :
    ∑ j : Fin 2, steinbergRankTwoPiece.monodromySteps j = 0 := by
  simp [steinbergRankTwoPiece, Fin.sum_univ_two]

/-- Unconditional weight-monodromy purity at central weight `1` for `steinbergRankTwoPiece`. -/
theorem isMonodromyWeightPure_steinbergRankTwoPiece :
    IsMonodromyWeightPure 2 1 steinbergRankTwoPiece := by
  refine ⟨by decide, fun j ↦ ?_⟩
  fin_cases j
  · simpa [steinbergRankTwoPiece] using isArchimedeanWeilNumber_one (q := 5) (by decide)
  · simpa [steinbergRankTwoPiece] using isArchimedeanWeilNumber_natCast_self (q := 5) (by decide)

/-- Balanced monodromy symmetry on `steinbergRankTwoPiece` via `Equiv.swap 0 1`. -/
theorem balancedSymmetry_steinbergRankTwoPiece :
    HasBalancedMonodromySymmetry steinbergRankTwoPiece (Equiv.swap 0 1) := by
  intro j
  fin_cases j
  · decide
  · decide

/-- Closed Jordan-type `(2, 1)` rank-`3` monodromy-graded ground piece at `q = 5`
(`steps = ![-1, 0, 1]`, eigenvalues `![1 + 2i, 5, 5(1 - 2i)]` of exact weights `1, 2, 3`). -/
@[expose]
def jordanRankThreePiece : MonodromyGradedPiece 3 where
  residueCard := 5
  monodromySteps := ![-1, 0, 1]
  eigenvalues := ![gaussPrimeFive, 5, 5 * gaussPrimeFiveConj]

/-- Centered monodromy step sum `∑ j, jordanRankThreePiece.monodromySteps j = 0`. -/
@[scoped simp]
theorem sum_monodromySteps_jordanRankThreePiece :
    ∑ j : Fin 3, jordanRankThreePiece.monodromySteps j = 0 := by
  simp [jordanRankThreePiece, Fin.sum_univ_three]

/-- Unconditional weight-monodromy purity at central weight `2` for `jordanRankThreePiece`. -/
theorem isMonodromyWeightPure_jordanRankThreePiece :
    IsMonodromyWeightPure 3 2 jordanRankThreePiece := by
  have hw1 : IsArchimedeanWeilNumber 5 1 gaussPrimeFive :=
    ⟨by decide, by simpa using norm_sq_gaussPrimeFive⟩
  have hw2 : IsArchimedeanWeilNumber 5 1 gaussPrimeFiveConj :=
    ⟨by decide, by simpa using norm_sq_gaussPrimeFiveConj⟩
  have h5 : IsArchimedeanWeilNumber 5 2 (5 : ℂ) :=
    isArchimedeanWeilNumber_natCast_self (q := 5) (by decide)
  refine ⟨by decide, fun j ↦ ?_⟩
  fin_cases j
  · simpa [jordanRankThreePiece] using hw1
  · simpa [jordanRankThreePiece] using h5
  · simpa [jordanRankThreePiece] using h5.mul hw2

/-- Balanced monodromy symmetry on `jordanRankThreePiece` via `Equiv.swap 0 2`. -/
theorem balancedSymmetry_jordanRankThreePiece :
    HasBalancedMonodromySymmetry jordanRankThreePiece (Equiv.swap 0 2) := by
  intro j
  fin_cases j
  · decide
  · decide
  · decide

/-- Closed principal-nilpotent Jordan-type `(4)` rank-`4` monodromy-graded ground piece at `q = 5`
(`steps = ![-3, -1, 1, 3]`, eigenvalues `![1, 5, 25, 125]` of exact weights `0, 2, 4, 6`). -/
@[expose]
def principalNilpotentRankFourPiece : MonodromyGradedPiece 4 where
  residueCard := 5
  monodromySteps := ![-3, -1, 1, 3]
  eigenvalues := ![1, 5, 25, 125]

/-- Centered monodromy step sum `∑ j, principalNilpotentRankFourPiece.monodromySteps j = 0`. -/
@[scoped simp]
theorem sum_monodromySteps_principalNilpotentRankFourPiece :
    ∑ j : Fin 4, principalNilpotentRankFourPiece.monodromySteps j = 0 := by
  simp [principalNilpotentRankFourPiece, Fin.sum_univ_four]

/-- Unconditional weight-monodromy purity at central weight `3` for
`principalNilpotentRankFourPiece`. -/
theorem isMonodromyWeightPure_principalNilpotentRankFourPiece :
    IsMonodromyWeightPure 4 3 principalNilpotentRankFourPiece := by
  have h5 : IsArchimedeanWeilNumber 5 2 (5 : ℂ) :=
    isArchimedeanWeilNumber_natCast_self (q := 5) (by decide)
  refine ⟨by decide, fun j ↦ ?_⟩
  fin_cases j
  · simpa [principalNilpotentRankFourPiece] using isArchimedeanWeilNumber_one (q := 5) (by decide)
  · simpa [principalNilpotentRankFourPiece] using h5
  · have h25 : ((5 : ℂ) ^ 2 : ℂ) = 25 := by norm_num
    simpa [principalNilpotentRankFourPiece, h25] using h5.pow 2
  · have h125 : ((5 : ℂ) ^ 3 : ℂ) = 125 := by norm_num
    simpa [principalNilpotentRankFourPiece, h125] using h5.pow 3

/-- Shifted Archimedean Weil `q`-number property of `M.eigenvalues j` with weight `w + k_j`. -/
theorem IsMonodromyWeightPure.eigenvalue_isArchimedeanWeilNumber {n : ℕ} {w : ℤ}
    {M : MonodromyGradedPiece n} (hM : IsMonodromyWeightPure n w M) (j : Fin n) :
    IsArchimedeanWeilNumber M.residueCard (w + M.monodromySteps j) (M.eigenvalues j) :=
  hM.right j

/-- Exact Archimedean modulus `‖M.eigenvalues j‖ = q ^ ((w + k_j) / 2)` on each step. -/
theorem IsMonodromyWeightPure.eigenvalue_norm {n : ℕ} {w : ℤ} {M : MonodromyGradedPiece n}
    (hM : IsMonodromyWeightPure n w M) (j : Fin n) :
    ‖M.eigenvalues j‖ =
      (M.residueCard : ℝ) ^ (((w : ℝ) + (M.monodromySteps j : ℝ)) / 2) := by
  simpa [Int.cast_add] using (hM.eigenvalue_isArchimedeanWeilNumber j).norm_eq_rpow

/-- Logarithmic formula recovering each integer monodromy step `k_j`. -/
theorem IsMonodromyWeightPure.monodromyStep_eq_log_shift {n : ℕ} {w : ℤ}
    {M : MonodromyGradedPiece n} (hM : IsMonodromyWeightPure n w M) (j : Fin n) :
    (M.monodromySteps j : ℝ) =
      2 * Real.log ‖M.eigenvalues j‖ / Real.log (M.residueCard : ℝ) - (w : ℝ) := by
  have hrat := (hM.eigenvalue_isArchimedeanWeilNumber j).two_mul_log_norm_div_log
  push_cast at hrat
  linarith

/-- Any permutation `σ` satisfying `M.monodromySteps (σ j) = -M.monodromySteps j` forces
`∑ j : Fin n, M.monodromySteps j = 0`. -/
theorem HasBalancedMonodromySymmetry.sum_monodromySteps_eq_zero {n : ℕ}
    {M : MonodromyGradedPiece n} {σ : Equiv.Perm (Fin n)}
    (hσ : HasBalancedMonodromySymmetry M σ) :
    ∑ j : Fin n, M.monodromySteps j = 0 := by
  have hreindex : ∑ j : Fin n, M.monodromySteps (σ j) = ∑ j : Fin n, M.monodromySteps j :=
    Equiv.sum_comp σ M.monodromySteps
  have hneg : ∑ j : Fin n, M.monodromySteps (σ j) = -(∑ j : Fin n, M.monodromySteps j) := by
    calc
      ∑ j : Fin n, M.monodromySteps (σ j) = ∑ j : Fin n, -M.monodromySteps j :=
        Finset.sum_congr rfl (fun j _ ↦ hσ j)
      _ = -(∑ j : Fin n, M.monodromySteps j) := by simp [Finset.sum_neg_distrib]
  omega

/-- General ramified determinant weight `n * w + ∑ j, M.monodromySteps j`. -/
theorem IsMonodromyWeightPure.det_isArchimedeanWeilNumber {n : ℕ} {w : ℤ}
    {M : MonodromyGradedPiece n} (hM : IsMonodromyWeightPure n w M) :
    IsArchimedeanWeilNumber M.residueCard
      ((n : ℤ) * w + ∑ j : Fin n, M.monodromySteps j)
      (∏ j : Fin n, M.eigenvalues j) := by
  have hprod :=
    IsArchimedeanWeilNumber.finset_prod Finset.univ hM.left
      (fun j : Fin n ↦ w + M.monodromySteps j) M.eigenvalues
      (fun j _ ↦ hM.eigenvalue_isArchimedeanWeilNumber j)
  have hsum :
      (∑ j : Fin n, (w + M.monodromySteps j)) =
        (n : ℤ) * w + ∑ j : Fin n, M.monodromySteps j := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rwa [hsum] at hprod

/-- Bad-prime determinant purity invariance under centered monodromy
`∑ j, M.monodromySteps j = 0`. -/
theorem IsMonodromyWeightPure.det_isArchimedeanWeilNumber_of_sum_zero {n : ℕ} {w : ℤ}
    {M : MonodromyGradedPiece n} (hM : IsMonodromyWeightPure n w M)
    (hsum : ∑ j : Fin n, M.monodromySteps j = 0) :
    IsArchimedeanWeilNumber M.residueCard ((n : ℤ) * w) (∏ j : Fin n, M.eigenvalues j) := by
  have hdet := hM.det_isArchimedeanWeilNumber
  rwa [hsum, add_zero] at hdet

/-- Squared determinant norm invariance `‖∏ j, M.eigenvalues j‖ ^ 2 = q ^ (n * w)` at ramified
primes under centered monodromy `∑ j, M.monodromySteps j = 0`. -/
theorem IsMonodromyWeightPure.norm_sq_prod_eq_of_sum_zero {n : ℕ} {w : ℤ}
    {M : MonodromyGradedPiece n} (hM : IsMonodromyWeightPure n w M)
    (hsum : ∑ j : Fin n, M.monodromySteps j = 0) :
    ‖∏ j : Fin n, M.eigenvalues j‖ ^ 2 = (M.residueCard : ℝ) ^ ((n : ℤ) * w) :=
  (hM.det_isArchimedeanWeilNumber_of_sum_zero hsum).norm_sq

/-- Squared determinant norm invariance under `HasBalancedMonodromySymmetry M σ`. -/
theorem IsMonodromyWeightPure.norm_sq_prod_eq_of_symmetry {n : ℕ} {w : ℤ}
    {M : MonodromyGradedPiece n} {σ : Equiv.Perm (Fin n)} (hM : IsMonodromyWeightPure n w M)
    (hσ : HasBalancedMonodromySymmetry M σ) :
    ‖∏ j : Fin n, M.eigenvalues j‖ ^ 2 = (M.residueCard : ℝ) ^ ((n : ℤ) * w) :=
  hM.norm_sq_prod_eq_of_sum_zero hσ.sum_monodromySteps_eq_zero

/-- Unramified collapse criterion: `HasPureWeight n w M.toFrobeniusSpectrum` holds if and only if
`M.monodromySteps = 0`. -/
theorem IsMonodromyWeightPure.pureWeight_toSpectrum_iff {n : ℕ} {w : ℤ}
    {M : MonodromyGradedPiece n} (hM : IsMonodromyWeightPure n w M) :
    HasPureWeight n w M.toFrobeniusSpectrum ↔ M.monodromySteps = 0 := by
  constructor
  · intro hpure
    funext j
    have hw_pure : IsArchimedeanWeilNumber M.residueCard w (M.eigenvalues j) :=
      hpure.eigenvalue_isArchimedeanWeilNumber j
    have heq : w + M.monodromySteps j = w :=
      (hM.eigenvalue_isArchimedeanWeilNumber j).weight_unique hw_pure
    change M.monodromySteps j = 0
    omega
  · intro hzero
    refine ⟨hM.left, fun j ↦ ?_⟩
    have hj : M.monodromySteps j = 0 := congrFun hzero j
    simpa [MonodromyGradedPiece.toFrobeniusSpectrum, hj] using
      hM.eigenvalue_isArchimedeanWeilNumber j

/-! ### 4. Sharpness Counterexamples for Purity and Weight Uniqueness -/

/-- Reducible non-cuspidal Eisenstein Frobenius spectrum `[1, q]` at rank `n = 2`. -/
@[expose]
def reducibleEisensteinSpectrum (q : ℕ) : FrobeniusEigenSpectrum 2 where
  residueCard := q
  eigenvalues := ![1, (q : ℂ)]

/-- Monodromy-graded interpretation of `[1, q]` with Steinberg steps `![-1, 1]`. -/
@[expose]
def reducibleEisensteinPiece (q : ℕ) : MonodromyGradedPiece 2 where
  residueCard := q
  monodromySteps := ![-1, 1]
  eigenvalues := ![1, (q : ℂ)]

/-- Centered monodromy sum `∑ j, (reducibleEisensteinPiece q).monodromySteps j = 0`. -/
@[scoped simp]
theorem sum_monodromySteps_reducibleEisensteinPiece (q : ℕ) :
    ∑ j : Fin 2, (reducibleEisensteinPiece q).monodromySteps j = 0 := by
  simp [reducibleEisensteinPiece, Fin.sum_univ_two]

/-- For every `2 ≤ q`, `reducibleEisensteinPiece q` satisfies `IsMonodromyWeightPure 2 1`. -/
theorem isMonodromyWeightPure_reducibleEisensteinPiece {q : ℕ} (hq : 2 ≤ q) :
    IsMonodromyWeightPure 2 1 (reducibleEisensteinPiece q) := by
  refine ⟨hq, fun j ↦ ?_⟩
  fin_cases j
  · simpa [reducibleEisensteinPiece] using isArchimedeanWeilNumber_one hq
  · simpa [reducibleEisensteinPiece] using isArchimedeanWeilNumber_natCast_self hq

/-- Cuspidality sharpness: for every `q : ℕ` and every integer weight `w : ℤ`,
`reducibleEisensteinSpectrum q` fails `HasPureWeight 2 w`. -/
theorem not_hasPureWeight_reducibleEisensteinSpectrum (q : ℕ) (w : ℤ) :
    ¬ HasPureWeight 2 w (reducibleEisensteinSpectrum q) := by
  intro hpure
  have hw_zero : IsArchimedeanWeilNumber q w (1 : ℂ) := by
    simpa [reducibleEisensteinSpectrum] using hpure.eigenvalue_isArchimedeanWeilNumber 0
  have hw_two : IsArchimedeanWeilNumber q w (q : ℂ) := by
    simpa [reducibleEisensteinSpectrum] using hpure.eigenvalue_isArchimedeanWeilNumber 1
  have h0 : (0 : ℤ) = w := (isArchimedeanWeilNumber_one hpure.left).weight_unique hw_zero
  have h2 : (2 : ℤ) = w := (isArchimedeanWeilNumber_natCast_self hpure.left).weight_unique hw_two
  omega

/-- Trace-bound sharpness: for `2 ≤ q`, the Eisenstein trace `1 + q` strictly exceeds `2 * √q`. -/
theorem frobeniusTrace_reducibleEisenstein_exceeds_weil_bound {q : ℕ} (hq : 2 ≤ q) :
    (2 : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 2) <
      ‖frobeniusTrace (reducibleEisensteinSpectrum q)‖ := by
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr (lt_of_lt_of_le (by decide : 1 < 2) hq)
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans zero_lt_one hq_gt_one
  have htr : ‖frobeniusTrace (reducibleEisensteinSpectrum q)‖ = 1 + (q : ℝ) := by
    have hsum : frobeniusTrace (reducibleEisensteinSpectrum q) = ((1 + (q : ℝ) : ℝ) : ℂ) := by
      simp [frobeniusTrace, reducibleEisensteinSpectrum, Fin.sum_univ_two]
    rw [hsum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [htr]
  set r : ℝ := (q : ℝ) ^ ((1 : ℝ) / 2)
  have hr_sq : r * r = (q : ℝ) := by
    rw [← Real.rpow_add hq_pos]
    have hexp : (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 := by ring
    rw [hexp, Real.rpow_one]
  have hr_ne_one : r ≠ 1 := by
    intro hr1
    rw [hr1, mul_one] at hr_sq
    linarith
  have hsq_pos : 0 < (r - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr_ne_one)
  nlinarith

/-- Closed rank-`2` monodromy-graded piece at `q = 5` with uncentered shift `steps = ![0, 1]`. -/
@[expose]
def uncenteredRankTwoPiece : MonodromyGradedPiece 2 where
  residueCard := 5
  monodromySteps := ![0, 1]
  eigenvalues := ![gaussPrimeFive, 5]

/-- `uncenteredRankTwoPiece` satisfies `IsMonodromyWeightPure 2 1` despite nonzero step sum. -/
theorem isMonodromyWeightPure_uncenteredRankTwoPiece :
    IsMonodromyWeightPure 2 1 uncenteredRankTwoPiece := by
  have hw1 : IsArchimedeanWeilNumber 5 1 gaussPrimeFive :=
    ⟨by decide, by simpa using norm_sq_gaussPrimeFive⟩
  have h5 : IsArchimedeanWeilNumber 5 2 (5 : ℂ) :=
    isArchimedeanWeilNumber_natCast_self (q := 5) (by decide)
  refine ⟨by decide, fun j ↦ ?_⟩
  fin_cases j
  · simpa [uncenteredRankTwoPiece] using hw1
  · simpa [uncenteredRankTwoPiece] using h5

/-- Nonzero total monodromy step sum `∑ j, uncenteredRankTwoPiece.monodromySteps j ≠ 0`. -/
theorem sum_monodromySteps_uncenteredRankTwoPiece_ne_zero :
    ∑ j : Fin 2, uncenteredRankTwoPiece.monodromySteps j ≠ 0 := by
  simp [uncenteredRankTwoPiece, Fin.sum_univ_two]

/-- Sharpness of `∑ j, M.monodromySteps j = 0`: the determinant of `uncenteredRankTwoPiece` is NOT
an Archimedean Weil `5`-number of unramified determinant weight `2 * 1 = 2`. -/
theorem not_det_pureWeight_uncenteredRankTwoPiece :
    ¬ IsArchimedeanWeilNumber uncenteredRankTwoPiece.residueCard 2
        (∏ j : Fin 2, uncenteredRankTwoPiece.eigenvalues j) := by
  intro hdet2
  have hdet3 :
      IsArchimedeanWeilNumber uncenteredRankTwoPiece.residueCard 3
        (∏ j : Fin 2, uncenteredRankTwoPiece.eigenvalues j) := by
    simpa [uncenteredRankTwoPiece, Fin.sum_univ_two] using
      isMonodromyWeightPure_uncenteredRankTwoPiece.det_isArchimedeanWeilNumber
  have h23 : (2 : ℤ) = 3 := hdet2.weight_unique hdet3
  omega

/-- Explicit failure of squared determinant norm invariance on `uncenteredRankTwoPiece`. -/
theorem norm_sq_prod_uncenteredRankTwoPiece_ne :
    ‖∏ j : Fin 2, uncenteredRankTwoPiece.eigenvalues j‖ ^ 2 ≠
      (uncenteredRankTwoPiece.residueCard : ℝ) ^ (2 : ℤ) :=
  fun heq ↦ not_det_pureWeight_uncenteredRankTwoPiece ⟨by decide, heq⟩

/-- No complex number is an Archimedean Weil `q`-number for degenerate bases `q < 2`. -/
theorem not_isArchimedeanWeilNumber_of_lt_two {q : ℕ} (hq : q < 2) (w : ℤ) (β : ℂ) :
    ¬ IsArchimedeanWeilNumber q w β := by
  intro h
  have h2 : 2 ≤ q := h.two_le
  omega

/-- Sharpness of `2 ≤ q` for weight uniqueness at `q = 1`. -/
theorem exists_distinct_weights_at_base_one :
    ∃ w₁ w₂ : ℤ, w₁ ≠ w₂ ∧ ‖(1 : ℂ)‖ ^ 2 = (1 : ℝ) ^ w₁ ∧ ‖(1 : ℂ)‖ ^ 2 = (1 : ℝ) ^ w₂ :=
  ⟨0, 1, by decide, by simp, by simp⟩

/-- Sharpness of `‖X‖ < q ^ (-(w / 2))`: every nonempty (`0 < n`) pure weight-`w` spectrum `S`
has a reciprocal Frobenius zero on the critical circle `‖X‖ = q ^ (-(w / 2))`. -/
theorem HasPureWeight.exists_root_on_critical_circle {n : ℕ} {w : ℤ}
    {S : FrobeniusEigenSpectrum n} (hS : HasPureWeight n w S) (hn : 0 < n) :
    ∃ X : ℂ, ‖X‖ = (S.residueCard : ℝ) ^ (-((w : ℝ) / 2)) ∧ frobeniusCharPoly S X = 0 := by
  let j0 : Fin n := ⟨0, hn⟩
  refine ⟨(S.eigenvalues j0)⁻¹, ?_, ?_⟩
  · rw [norm_inv, hS.eigenvalue_norm j0, ← Real.rpow_neg (Nat.cast_nonneg S.residueCard)]
  · rw [frobeniusCharPoly_eq_zero_iff hS.eigenvalue_ne_zero]
    exact ⟨j0, rfl⟩

end PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity
