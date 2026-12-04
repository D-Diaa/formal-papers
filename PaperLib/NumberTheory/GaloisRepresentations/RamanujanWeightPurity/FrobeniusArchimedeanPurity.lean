module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Archimedean Purity of $q$-Weil Numbers and Deligne Moment Squeezing

This module develops the unconditional archimedean weight calculus of $q$-Weil numbers,
pure Frobenius eigenvalue tuples, Hasse--Weil--Deligne trace and elementary symmetric
coefficient bounds, local Euler factor nonvanishing on the critical disk, Deligne's
high-moment tensor-power amplification bound, and Poincaré duality determinant squeezing.

In the cohomological study of algebraic varieties over finite fields $\mathbb{F}_q$
(Deligne 1974, 1980) and local-global Galois compatibility on unitary Shimura varieties
(Shin 2011, Caraiani 2012), Ramanujan weight purity reduces at the archimedean place to
even-moment amplification $\sum_i \|\beta_i\|^{2r} \le M q^{rw}$ combined with Poincaré
duality determinant modulus $\|\prod_i \beta_i\| = q^{nw/2}$. All results are proved
unconditionally under standard Lean axioms.

## Main declarations

* `IsQWeilPure`, `IsIntWeightWeilPure`: real-weight and integer-weight $q$-Weil purity.
* `PureFrobeniusFamily`: degree-$n$ weight-$w$ $q$-Weil Frobenius eigenvalue tuples,
  with power sums, trace, determinant, characteristic polynomial, and Euler polynomial.
* `norm_le_of_moment_bound`, `norm_eq_of_norm_le_and_det_eq`,
  `pure_of_moment_bound_and_det_eq`: Deligne's high-moment upper bound and Poincaré
  duality determinant squeezing.
* `quadratic_pure_iff_abs_trace_le`: degree-$2$ Ramanujan--Petersson discriminant criterion.
* Concrete producers (`weilNumberTwoPlus`, `weilNumberThreePlus`, `weilNumberFiveGaussian`,
  `ellipticFrobeniusTwo`, `ellipticFrobeniusThree`) and sharpness counterexamples
  (`unpureDetPair`, `subpureMomentPair`).

## Source correspondence

* Companion exposition: `sec:ag05-fap-main` (`def:ag05-fap-qweil`--`prop:ag05-fap-sharpness`).
* Literature: Deligne (1974, 1980), Shin (2011), Caraiani (2012).
-/

@[expose] public section
namespace GaloisRepresentations.RamanujanWeightPurity.FrobeniusArchimedeanPurity
open scoped BigOperators
open Polynomial

/-! ### 1. $q$-Weil Purity Predicates and Archimedean Weight Calculus -/

/-- Archimedean $q$-Weil purity of real weight $w \in \mathbb{R}$ at base $q > 1$:
a complex number $\beta \in \mathbb{C}$ satisfies $1 < q$ and $\|\beta\| = q^{w / 2}$. -/
def IsQWeilPure (q : ℝ) (w : ℝ) (β : ℂ) : Prop :=
  1 < q ∧ ‖β‖ = q ^ (w / 2)

/-- Unfolding characterization of `IsQWeilPure`. -/
theorem isQWeilPure_def (q : ℝ) (w : ℝ) (β : ℂ) :
    IsQWeilPure q w β ↔ 1 < q ∧ ‖β‖ = q ^ (w / 2) := Iff.rfl

/-- Algebraic-conjugation $q$-Weil purity of integer weight $w \in \mathbb{Z}$ at base
$q > 1$, defined by $\beta \overline{\beta} = q^w$ in $\mathbb{C}$. -/
def IsIntWeightWeilPure (q : ℝ) (w : ℤ) (β : ℂ) : Prop :=
  1 < q ∧ β * star β = ((q : ℝ) ^ w : ℂ)

/-- Unfolding characterization of `IsIntWeightWeilPure`. -/
theorem isIntWeightWeilPure_def (q : ℝ) (w : ℤ) (β : ℂ) :
    IsIntWeightWeilPure q w β ↔ 1 < q ∧ β * star β = ((q : ℝ) ^ w : ℂ) := Iff.rfl

/-- Strict positivity $0 < q$ of the base of a $q$-Weil pure number. -/
theorem IsQWeilPure.q_pos {q w : ℝ} {β : ℂ} (h : IsQWeilPure q w β) : 0 < q :=
  zero_lt_one.trans h.1

/-- Squared-norm identity $\|\beta\|^2 = q^w$ for a weight-$w$ $q$-Weil pure number. -/
theorem IsQWeilPure.norm_sq_eq {q w : ℝ} {β : ℂ} (h : IsQWeilPure q w β) :
    ‖β‖ ^ 2 = q ^ w := by
  rw [h.2, ← Real.rpow_natCast (q ^ (w / 2)) 2, ← Real.rpow_mul h.q_pos.le]
  ring_nf

/-- Every $q$-Weil pure complex number is strictly nonzero. -/
theorem IsQWeilPure.ne_zero {q w : ℝ} {β : ℂ} (h : IsQWeilPure q w β) : β ≠ 0 := by
  intro hβ
  have hpos : 0 < q ^ (w / 2) := Real.rpow_pos_of_pos h.q_pos (w / 2)
  rw [← h.2, hβ, norm_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Strict positivity $0 < \|\beta\|$ for a $q$-Weil pure complex number. -/
theorem IsQWeilPure.norm_pos {q w : ℝ} {β : ℂ} (h : IsQWeilPure q w β) : 0 < ‖β‖ :=
  norm_pos_iff.mpr h.ne_zero

/-- Conjugation product identity $\beta \overline{\beta} = q^w$ in $\mathbb{C}$ for a
real-weight $q$-Weil pure number. -/
theorem IsQWeilPure.mul_star_eq {q w : ℝ} {β : ℂ} (h : IsQWeilPure q w β) :
    β * star β = ((q ^ w : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, h.norm_sq_eq]

/-- Characterization of real-weight $q$-Weil purity via $\beta \overline{\beta} = q^w$. -/
theorem isQWeilPure_iff_mul_star_eq {q w : ℝ} {β : ℂ} :
    IsQWeilPure q w β ↔ 1 < q ∧ β * star β = ((q ^ w : ℝ) : ℂ) := by
  refine ⟨fun h ↦ ⟨h.1, h.mul_star_eq⟩, ?_⟩
  rintro ⟨hq, hmul⟩
  refine ⟨hq, ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow] at hmul
  have hsq : ‖β‖ ^ 2 = q ^ w := Complex.ofReal_injective hmul
  have hrhs : q ^ w = (q ^ (w / 2)) ^ 2 := by
    rw [← Real.rpow_natCast (q ^ (w / 2)) 2, ← Real.rpow_mul hq0.le]
    ring_nf
  rw [hrhs] at hsq
  have hpos : 0 ≤ q ^ (w / 2) := (Real.rpow_pos_of_pos hq0 (w / 2)).le
  nlinarith [norm_nonneg β]

/-- Equivalence between integer-weight algebraic purity `IsIntWeightWeilPure q w β` and
real-weight purity `IsQWeilPure q (w : ℝ) β`. -/
theorem isIntWeightWeilPure_iff_isQWeilPure {q : ℝ} {w : ℤ} {β : ℂ} :
    IsIntWeightWeilPure q w β ↔ IsQWeilPure q (w : ℝ) β := by
  rw [IsIntWeightWeilPure, isQWeilPure_iff_mul_star_eq, Real.rpow_intCast]
  simp only [Complex.ofReal_zpow]

/-- Nonvanishing of an integer-weight $q$-Weil pure complex number. -/
theorem IsIntWeightWeilPure.ne_zero {q : ℝ} {w : ℤ} {β : ℂ}
    (h : IsIntWeightWeilPure q w β) : β ≠ 0 :=
  (isIntWeightWeilPure_iff_isQWeilPure.mp h).ne_zero

/-- Uniqueness of the archimedean weight: if $\beta \in \mathbb{C}$ is $q$-Weil pure of
weights $w_1$ and $w_2$, then $w_1 = w_2$ by strict monotonicity of $x \mapsto q^x$. -/
theorem IsQWeilPure.weight_unique {q w₁ w₂ : ℝ} {β : ℂ}
    (h₁ : IsQWeilPure q w₁ β) (h₂ : IsQWeilPure q w₂ β) : w₁ = w₂ := by
  have hinj := (Real.strictMono_rpow_of_base_gt_one h₁.1).injective (h₁.2.symm.trans h₂.2)
  linarith

/-- Uniqueness of integer archimedean weight for `IsIntWeightWeilPure`. -/
theorem IsIntWeightWeilPure.weight_unique {q : ℝ} {w₁ w₂ : ℤ} {β : ℂ}
    (h₁ : IsIntWeightWeilPure q w₁ β) (h₂ : IsIntWeightWeilPure q w₂ β) : w₁ = w₂ := by
  have hreal : (w₁ : ℝ) = (w₂ : ℝ) :=
    (isIntWeightWeilPure_iff_isQWeilPure.mp h₁).weight_unique
      (isIntWeightWeilPure_iff_isQWeilPure.mp h₂)
  exact_mod_cast hreal

/-- $1 \in \mathbb{C}$ is $q$-Weil pure of weight $w$ iff $1 < q$ and $w = 0$. -/
@[simp]
theorem isQWeilPure_one_iff {q w : ℝ} :
    IsQWeilPure q w 1 ↔ 1 < q ∧ w = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hq, hnorm⟩
    rw [norm_one] at hnorm
    have hzero : q ^ (0 : ℝ) = q ^ (w / 2) := (Real.rpow_zero q).trans hnorm
    have hinj := (Real.strictMono_rpow_of_base_gt_one hq).injective hzero
    exact ⟨hq, by linarith⟩
  · rintro ⟨hq, rfl⟩
    exact ⟨hq, by rw [norm_one, zero_div, Real.rpow_zero]⟩

/-- For $1 < q$, $1 \in \mathbb{C}$ is $q$-Weil pure of weight $0$. -/
theorem isQWeilPure_one {q : ℝ} (hq : 1 < q) : IsQWeilPure q 0 1 :=
  isQWeilPure_one_iff.mpr ⟨hq, rfl⟩

/-- Complex conjugation (`starRingEnd ℂ`) preserves $q$-Weil purity and weight. -/
@[simp]
theorem isQWeilPure_conj_iff {q w : ℝ} {β : ℂ} :
    IsQWeilPure q w ((starRingEnd ℂ) β) ↔ IsQWeilPure q w β := by
  simp only [IsQWeilPure, Complex.norm_conj]

/-- Star conjugation preserves $q$-Weil purity and weight. -/
theorem isQWeilPure_star_iff {q w : ℝ} {β : ℂ} :
    IsQWeilPure q w (star β) ↔ IsQWeilPure q w β := by
  simp only [IsQWeilPure, norm_star]

/-- Closure of `IsQWeilPure` under complex conjugation `star β`. -/
theorem IsQWeilPure.star_pure {q w : ℝ} {β : ℂ} (h : IsQWeilPure q w β) :
    IsQWeilPure q w (star β) := isQWeilPure_star_iff.mpr h

/-- Negation preserves $q$-Weil purity and weight. -/
@[simp]
theorem isQWeilPure_neg_iff {q w : ℝ} {β : ℂ} :
    IsQWeilPure q w (-β) ↔ IsQWeilPure q w β := by
  simp only [IsQWeilPure, norm_neg]

/-- Closure of `IsQWeilPure` under negation $-\beta$. -/
theorem IsQWeilPure.neg_pure {q w : ℝ} {β : ℂ} (h : IsQWeilPure q w β) :
    IsQWeilPure q w (-β) := isQWeilPure_neg_iff.mpr h

/-- Closure of `IsQWeilPure` under multiplication: weights add ($w_1 + w_2$). -/
theorem IsQWeilPure.mul {q w₁ w₂ : ℝ} {β₁ β₂ : ℂ} (h₁ : IsQWeilPure q w₁ β₁)
    (h₂ : IsQWeilPure q w₂ β₂) : IsQWeilPure q (w₁ + w₂) (β₁ * β₂) := by
  refine ⟨h₁.1, ?_⟩
  rw [norm_mul, h₁.2, h₂.2, ← Real.rpow_add h₁.q_pos]
  ring_nf

/-- Closure of `IsIntWeightWeilPure` under multiplication: integer weights add. -/
theorem IsIntWeightWeilPure.mul {q : ℝ} {w₁ w₂ : ℤ} {β₁ β₂ : ℂ}
    (h₁ : IsIntWeightWeilPure q w₁ β₁) (h₂ : IsIntWeightWeilPure q w₂ β₂) :
    IsIntWeightWeilPure q (w₁ + w₂) (β₁ * β₂) := by
  rw [isIntWeightWeilPure_iff_isQWeilPure, Int.cast_add]
  exact (isIntWeightWeilPure_iff_isQWeilPure.mp h₁).mul (isIntWeightWeilPure_iff_isQWeilPure.mp h₂)

/-- Closure of `IsQWeilPure` under multiplicative inversion: weight negates ($-w$). -/
theorem IsQWeilPure.inv {q w : ℝ} {β : ℂ} (h : IsQWeilPure q w β) : IsQWeilPure q (-w) β⁻¹ :=
  ⟨h.1, by rw [norm_inv, h.2, neg_div, Real.rpow_neg h.q_pos.le]⟩

/-- Equivalence of $q$-Weil purity for $\beta^{-1}$ at weight $-w$ and $\beta$ at weight $w$. -/
@[simp]
theorem isQWeilPure_inv_iff {q w : ℝ} {β : ℂ} :
    IsQWeilPure q (-w) β⁻¹ ↔ IsQWeilPure q w β := by
  refine ⟨fun h ↦ ?_, IsQWeilPure.inv⟩
  have h' := h.inv
  rwa [neg_neg, inv_inv] at h'

/-- Closure of `IsIntWeightWeilPure` under multiplicative inversion. -/
theorem IsIntWeightWeilPure.inv {q : ℝ} {w : ℤ} {β : ℂ}
    (h : IsIntWeightWeilPure q w β) : IsIntWeightWeilPure q (-w) β⁻¹ := by
  rw [isIntWeightWeilPure_iff_isQWeilPure, Int.cast_neg]
  exact (isIntWeightWeilPure_iff_isQWeilPure.mp h).inv

/-- Closure of `IsQWeilPure` under division: weights subtract ($w_1 - w_2$). -/
theorem IsQWeilPure.div {q w₁ w₂ : ℝ} {β₁ β₂ : ℂ} (h₁ : IsQWeilPure q w₁ β₁)
    (h₂ : IsQWeilPure q w₂ β₂) : IsQWeilPure q (w₁ - w₂) (β₁ / β₂) := by
  rw [sub_eq_add_neg, div_eq_mul_inv]
  exact h₁.mul h₂.inv

/-- Closure of `IsQWeilPure` under natural powers $\beta^r$: weight scales to $r w$. -/
theorem IsQWeilPure.pow {q w : ℝ} {β : ℂ} (h : IsQWeilPure q w β) (r : ℕ) :
    IsQWeilPure q ((r : ℝ) * w) (β ^ r) := by
  refine ⟨h.1, ?_⟩
  rw [norm_pow, h.2, ← Real.rpow_natCast (q ^ (w / 2)) r, ← Real.rpow_mul h.q_pos.le]
  ring_nf

/-- Closure of `IsQWeilPure` under integer powers $\beta^k$: weight scales to $k w$. -/
theorem IsQWeilPure.zpow {q w : ℝ} {β : ℂ} (h : IsQWeilPure q w β) (k : ℤ) :
    IsQWeilPure q ((k : ℝ) * w) (β ^ k) := by
  refine ⟨h.1, ?_⟩
  rw [norm_zpow, h.2, ← Real.rpow_intCast (q ^ (w / 2)) k, ← Real.rpow_mul h.q_pos.le]
  ring_nf

/-- Closure of `IsIntWeightWeilPure` under integer powers $\beta^k$. -/
theorem IsIntWeightWeilPure.zpow {q : ℝ} {w : ℤ} {β : ℂ} (h : IsIntWeightWeilPure q w β)
    (k : ℤ) : IsIntWeightWeilPure q (k * w) (β ^ k) := by
  rw [isIntWeightWeilPure_iff_isQWeilPure, Int.cast_mul]
  exact (isIntWeightWeilPure_iff_isQWeilPure.mp h).zpow k

/-- Real Tate twist: scaling $\beta$ by $q^d$ shifts the weight from $w$ to $w + 2 d$. -/
theorem IsQWeilPure.tateTwist {q w : ℝ} {β : ℂ} (h : IsQWeilPure q w β) (d : ℝ) :
    IsQWeilPure q (w + 2 * d) (((q ^ d : ℝ) : ℂ) * β) := by
  have hqd_nonneg : 0 ≤ q ^ d := (Real.rpow_pos_of_pos h.q_pos d).le
  refine ⟨h.1, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hqd_nonneg, h.2, ← Real.rpow_add h.q_pos]
  ring_nf

/-- Integer Tate twist: scaling $\beta$ by $(q : \mathbb{C})^d$ shifts weight to $w + 2 d$. -/
theorem IsQWeilPure.intTateTwist {q w : ℝ} {β : ℂ} (h : IsQWeilPure q w β) (d : ℤ) :
    IsQWeilPure q (w + 2 * (d : ℝ)) ((q : ℂ) ^ d * β) := by
  have hcast : (q : ℂ) ^ d = ((q ^ (d : ℝ) : ℝ) : ℂ) := by
    rw [Real.rpow_intCast, Complex.ofReal_zpow]
  exact hcast ▸ h.tateTwist (d : ℝ)

/-- Base-change invariance: $\beta^m$ is $q^m$-Weil pure of weight $w$ for $1 \le m$. -/
theorem IsQWeilPure.baseChange_pow {q w : ℝ} {β : ℂ} (h : IsQWeilPure q w β) {m : ℕ}
    (hm : 1 ≤ m) : IsQWeilPure (q ^ m) w (β ^ m) := by
  refine ⟨one_lt_pow₀ h.1 (Nat.one_le_iff_ne_zero.mp hm), ?_⟩
  rw [norm_pow, h.2, ← Real.rpow_natCast q m, ← Real.rpow_mul h.q_pos.le,
    ← Real.rpow_natCast (q ^ (w / 2)) m, ← Real.rpow_mul h.q_pos.le]
  ring_nf

/-- Explicit reciprocal conjugation identity $\beta^{-1} = \overline{\beta} / q^w$. -/
theorem IsQWeilPure.inv_eq_star_div {q w : ℝ} {β : ℂ} (h : IsQWeilPure q w β) :
    β⁻¹ = star β / ((q ^ w : ℝ) : ℂ) := by
  have hqw_ne : ((q ^ w : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h.q_pos w).ne'
  exact inv_eq_of_mul_eq_one_right (by rw [← mul_div_assoc, h.mul_star_eq, div_self hqw_ne])

/-- Equivalent scalar-multiple form $\beta^{-1} = q^{-w} \overline{\beta}$. -/
theorem IsQWeilPure.inv_eq_rpow_neg_mul_star {q w : ℝ} {β : ℂ} (h : IsQWeilPure q w β) :
    β⁻¹ = ((q ^ (-w) : ℝ) : ℂ) * star β := by
  rw [h.inv_eq_star_div, Real.rpow_neg h.q_pos.le, Complex.ofReal_inv, div_eq_inv_mul]

/-- Root-of-unity characterization: $\beta^m = 1$ ($1 \le m$) implies weight-$0$ purity. -/
theorem isQWeilPure_zero_of_pow_eq_one {q : ℝ} {β : ℂ} {m : ℕ} (hq : 1 < q) (hm : 1 ≤ m)
    (hβ : β ^ m = 1) : IsQWeilPure q 0 β := by
  refine ⟨hq, ?_⟩
  rw [zero_div, Real.rpow_zero]
  have hpow : ‖β‖ ^ m = 1 ^ m := by rw [one_pow, ← norm_pow, hβ, norm_one]
  exact (pow_left_inj₀ (norm_nonneg β) zero_le_one (Nat.one_le_iff_ne_zero.mp hm)).mp hpow

/-- Power-to-scalar weight determination: $\beta^m = q^d$ ($1 \le m$) gives weight $2 d / m$. -/
theorem isQWeilPure_of_pow_eq_rpow {q d : ℝ} {β : ℂ} {m : ℕ} (hq : 1 < q) (hm : 1 ≤ m)
    (hβ : β ^ m = ((q ^ d : ℝ) : ℂ)) : IsQWeilPure q (2 * d / (m : ℝ)) β := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  refine ⟨hq, (pow_left_inj₀ (norm_nonneg β) (Real.rpow_pos_of_pos hq0 _).le hm0).mp ?_⟩
  rw [← norm_pow, hβ, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hq0 d).le,
    ← Real.rpow_natCast _ m, ← Real.rpow_mul hq0.le]
  congr 1
  field_simp [hm_pos.ne']

/-! ### 2. Pure Frobenius Eigenvalue Tuples and Hasse--Weil--Deligne Bounds -/

/-- Elementary symmetric polynomial of degree $k$ evaluated on a tuple
$\beta : \mathrm{Fin}\, n \to \mathbb{C}$. -/
def esymmFin {n : ℕ} (β : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, β i

/-- Unfolding characterization of `esymmFin`. -/
theorem esymmFin_def {n : ℕ} (β : Fin n → ℂ) (k : ℕ) :
    esymmFin β k = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, β i := rfl

/-- Agreement of `esymmFin` with Mathlib's `Multiset.esymm` on `Finset.univ`. -/
theorem esymmFin_eq_multiset_esymm {n : ℕ} (β : Fin n → ℂ) (k : ℕ) :
    esymmFin β k = ((Finset.univ : Finset (Fin n)).val.map β).esymm k :=
  (Finset.esymm_map_val β Finset.univ k).symm

/-- Zeroth elementary symmetric coefficient $e_0(\beta) = 1$. -/
@[simp]
theorem esymmFin_zero {n : ℕ} (β : Fin n → ℂ) : esymmFin β 0 = 1 := by simp [esymmFin]

/-- Top elementary symmetric coefficient $e_n(\beta) = \prod_{i : \mathrm{Fin}\, n} \beta_i$. -/
@[simp]
theorem esymmFin_self {n : ℕ} (β : Fin n → ℂ) :
    esymmFin β n = ∏ i : Fin n, β i := by
  rw [esymmFin]
  have hcard : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hs ↦ Finset.eq_univ_of_card s ?_, fun hs ↦ ?_⟩
    · rw [hs, Fintype.card_fin]
    · rw [hs, Finset.card_univ, Fintype.card_fin]
  rw [hcard, Finset.sum_singleton]

/-- Vanishing of `esymmFin β k` for $k > n$. -/
theorem esymmFin_eq_zero_of_gt {n k : ℕ} (β : Fin n → ℂ) (hk : n < k) :
    esymmFin β k = 0 := by
  rw [esymmFin, Finset.powersetCard_eq_empty.mpr, Finset.sum_empty]
  simpa using hk

/-- Commutation of `esymmFin` with complex conjugation `star`. -/
theorem star_esymmFin {n : ℕ} (β : Fin n → ℂ) (k : ℕ) :
    star (esymmFin β k) = esymmFin (fun i ↦ star (β i)) k := by
  simp only [esymmFin, star_sum, star_prod]

/-- A pure Frobenius eigenvalue system of degree $n$, base $q > 1$, and archimedean
weight $w \in \mathbb{R}$, carrying $\beta : \mathrm{Fin}\, n \to \mathbb{C}$ with
$\|\beta_i\| = q^{w / 2}$ for all $i$. -/
@[ext]
structure PureFrobeniusFamily (n : ℕ) (q : ℝ) (w : ℝ) where
  /-- The $n$-tuple of complex Frobenius eigenvalues. -/
  β : Fin n → ℂ
  /-- Strict base inequality $1 < q$. -/
  one_lt_q : 1 < q
  /-- Uniform archimedean weight-$w$ modulus equality $\|\beta_i\| = q^{w / 2}$. -/
  norm_eq : ∀ i : Fin n, ‖β i‖ = q ^ (w / 2)

namespace PureFrobeniusFamily

/-- Simp normal form for the archimedean modulus of each eigenvalue of `S`. -/
theorem norm_β {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) (i : Fin n) :
    ‖S.β i‖ = q ^ (w / 2) := S.norm_eq i

/-- Strict positivity $0 < q$ of the base parameter of a `PureFrobeniusFamily`. -/
theorem q_pos {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) : 0 < q :=
  zero_lt_one.trans S.one_lt_q

/-- Every eigenvalue of a `PureFrobeniusFamily n q w` satisfies `IsQWeilPure q w`. -/
theorem isQWeilPure {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) (i : Fin n) :
    IsQWeilPure q w (S.β i) := ⟨S.one_lt_q, S.norm_eq i⟩

/-- Nonvanishing of every eigenvalue of a `PureFrobeniusFamily`. -/
theorem β_ne_zero {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) (i : Fin n) :
    S.β i ≠ 0 := (S.isQWeilPure i).ne_zero

/-- Constructor building a `PureFrobeniusFamily` from `1 < q` and pointwise purity. -/
def ofIsQWeilPure {n : ℕ} {q w : ℝ} (β : Fin n → ℂ) (hq : 1 < q)
    (hpure : ∀ i : Fin n, IsQWeilPure q w (β i)) : PureFrobeniusFamily n q w :=
  ⟨β, hq, fun i ↦ (hpure i).2⟩

/-- Unfolding characterization of `PureFrobeniusFamily.ofIsQWeilPure`. -/
theorem ofIsQWeilPure_def {n : ℕ} {q w : ℝ} (β : Fin n → ℂ) (hq : 1 < q)
    (hpure : ∀ i : Fin n, IsQWeilPure q w (β i)) :
    ofIsQWeilPure β hq hpure = ⟨β, hq, fun i ↦ (hpure i).2⟩ := rfl

/-- Eigenvalue projection of `PureFrobeniusFamily.ofIsQWeilPure`. -/
@[simp]
theorem ofIsQWeilPure_β {n : ℕ} {q w : ℝ} (β : Fin n → ℂ) (hq : 1 < q)
    (hpure : ∀ i : Fin n, IsQWeilPure q w (β i)) :
    (ofIsQWeilPure β hq hpure).β = β := rfl

/-- Complex-conjugate Frobenius system $\overline{S}$ of the same degree, base, and weight. -/
def conjSystem {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    PureFrobeniusFamily n q w :=
  ⟨fun i ↦ star (S.β i), S.one_lt_q, fun i ↦ by rw [norm_star, S.norm_eq i]⟩

/-- Unfolding characterization of `PureFrobeniusFamily.conjSystem`. -/
theorem conjSystem_def {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    S.conjSystem =
      ⟨fun i ↦ star (S.β i), S.one_lt_q, fun i ↦ by rw [norm_star, S.norm_eq i]⟩ := rfl

/-- Simp projection of eigenvalues of `conjSystem`. -/
@[simp]
theorem conjSystem_β {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) (i : Fin n) :
    S.conjSystem.β i = star (S.β i) := rfl

/-- Frobenius-power system $S^{(r)}$ of weight $r w$ with eigenvalues $\beta_i^r$. -/
def powSystem {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) (r : ℕ) :
    PureFrobeniusFamily n q ((r : ℝ) * w) :=
  ⟨fun i ↦ (S.β i) ^ r, S.one_lt_q, fun i ↦ ((S.isQWeilPure i).pow r).2⟩

/-- Unfolding characterization of `PureFrobeniusFamily.powSystem`. -/
theorem powSystem_def {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) (r : ℕ) :
    S.powSystem r =
      ⟨fun i ↦ (S.β i) ^ r, S.one_lt_q, fun i ↦ ((S.isQWeilPure i).pow r).2⟩ := rfl

/-- Simp projection of eigenvalues of `powSystem`. -/
@[simp]
theorem powSystem_β {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) (r : ℕ)
    (i : Fin n) : (S.powSystem r).β i = (S.β i) ^ r := rfl

/-- Tensor-product Frobenius system $S_1 \otimes S_2$ of degree $n_1 n_2$ and weight $w_1 + w_2$. -/
def tensorSystem {n₁ n₂ : ℕ} {q w₁ w₂ : ℝ}
    (S₁ : PureFrobeniusFamily n₁ q w₁) (S₂ : PureFrobeniusFamily n₂ q w₂) :
    PureFrobeniusFamily (n₁ * n₂) q (w₁ + w₂) :=
  ⟨fun k ↦ S₁.β (finProdFinEquiv.symm k).1 * S₂.β (finProdFinEquiv.symm k).2, S₁.one_lt_q,
    fun k ↦ ((S₁.isQWeilPure (finProdFinEquiv.symm k).1).mul
      (S₂.isQWeilPure (finProdFinEquiv.symm k).2)).2⟩

/-- Unfolding characterization of `PureFrobeniusFamily.tensorSystem`. -/
theorem tensorSystem_def {n₁ n₂ : ℕ} {q w₁ w₂ : ℝ}
    (S₁ : PureFrobeniusFamily n₁ q w₁) (S₂ : PureFrobeniusFamily n₂ q w₂) :
    S₁.tensorSystem S₂ =
      ⟨fun k ↦ S₁.β (finProdFinEquiv.symm k).1 * S₂.β (finProdFinEquiv.symm k).2, S₁.one_lt_q,
        fun k ↦ ((S₁.isQWeilPure (finProdFinEquiv.symm k).1).mul
          (S₂.isQWeilPure (finProdFinEquiv.symm k).2)).2⟩ := rfl

/-- The $r$-th Lefschetz power-sum trace $\sum_{i : \mathrm{Fin}\, n} \beta_i^r$. -/
def powerSum {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) (r : ℕ) : ℂ :=
  ∑ i : Fin n, (S.β i) ^ r

/-- Unfolding characterization of `PureFrobeniusFamily.powerSum`. -/
theorem powerSum_def {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) (r : ℕ) :
    S.powerSum r = ∑ i : Fin n, (S.β i) ^ r := rfl

/-- Linear trace $\mathrm{Tr}(S) = \sum_{i : \mathrm{Fin}\, n} \beta_i$. -/
def trace {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) : ℂ := ∑ i : Fin n, S.β i

/-- Unfolding characterization of `PureFrobeniusFamily.trace`. -/
theorem trace_def {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    S.trace = ∑ i : Fin n, S.β i := rfl

/-- Determinant $\det(S) = \prod_{i : \mathrm{Fin}\, n} \beta_i$. -/
def det {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) : ℂ := ∏ i : Fin n, S.β i

/-- Unfolding characterization of `PureFrobeniusFamily.det`. -/
theorem det_def {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    S.det = ∏ i : Fin n, S.β i := rfl

/-- Monic characteristic polynomial $P_S(X) = \prod_{i : \mathrm{Fin}\, n} (X - \beta_i)$. -/
noncomputable def charPoly {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) : Polynomial ℂ :=
  ∏ i : Fin n, (X - C (S.β i))

/-- Unfolding characterization of `PureFrobeniusFamily.charPoly`. -/
theorem charPoly_def {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    S.charPoly = ∏ i : Fin n, (X - C (S.β i)) := rfl

/-- Local Euler polynomial $L_S(X) = \prod_{i : \mathrm{Fin}\, n} (1 - \beta_i X)$. -/
noncomputable def eulerPoly {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) : Polynomial ℂ :=
  ∏ i : Fin n, (1 - C (S.β i) * X)

/-- Unfolding characterization of `PureFrobeniusFamily.eulerPoly`. -/
theorem eulerPoly_def {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    S.eulerPoly = ∏ i : Fin n, (1 - C (S.β i) * X) := rfl

/-- Agreement of `powerSum 1` with `trace`. -/
@[simp]
theorem powerSum_one {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    S.powerSum 1 = S.trace := by simp only [powerSum, trace, pow_one]

/-- Zeroth power sum equals the degree $n$. -/
@[simp]
theorem powerSum_zero {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    S.powerSum 0 = (n : ℂ) := by simp [powerSum]

/-- Sharp Lefschetz power-sum archimedean trace bound:
$\|\sum_{i : \mathrm{Fin}\, n} \beta_i^r\| \le n \, q^{r w / 2}$ for every $r \in \mathbb{N}$. -/
theorem norm_powerSum_le {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) (r : ℕ) :
    ‖∑ i : Fin n, (S.β i) ^ r‖ ≤ (n : ℝ) * q ^ ((r : ℝ) * w / 2) := by
  calc
    ‖∑ i : Fin n, (S.β i) ^ r‖ ≤ ∑ i : Fin n, ‖(S.β i) ^ r‖ :=
      norm_sum_le Finset.univ (fun i ↦ (S.β i) ^ r)
    _ = ∑ _i : Fin n, q ^ ((r : ℝ) * w / 2) :=
      Finset.sum_congr rfl fun i _ ↦ ((S.isQWeilPure i).pow r).2
    _ = (n : ℝ) * q ^ ((r : ℝ) * w / 2) := by simp [Finset.sum_const]

/-- Hasse--Weil--Deligne linear trace bound $\|\mathrm{Tr}(S)\| \le n q^{w / 2}$. -/
theorem norm_trace_le {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    ‖S.trace‖ ≤ (n : ℝ) * q ^ (w / 2) := by
  simpa [powerSum, trace] using S.norm_powerSum_le 1

/-- Real-part Hasse--Weil--Deligne trace bound $|\mathrm{Re}(\mathrm{Tr}(S))| \le n q^{w / 2}$. -/
theorem abs_re_trace_le {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    |S.trace.re| ≤ (n : ℝ) * q ^ (w / 2) :=
  (Complex.abs_re_le_norm S.trace).trans S.norm_trace_le

/-- Exact determinant modulus identity $\|\prod_{i : \mathrm{Fin}\, n} \beta_i\| = q^{n w / 2}$. -/
theorem norm_det_eq {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    ‖∏ i : Fin n, S.β i‖ = q ^ ((n : ℝ) * w / 2) := by
  rw [Complex.norm_prod]
  calc
    (∏ i : Fin n, ‖S.β i‖) = ∏ _i : Fin n, q ^ (w / 2) :=
      Finset.prod_congr rfl fun i _ ↦ S.norm_eq i
    _ = (q ^ (w / 2)) ^ n := by simp [Finset.prod_const]
    _ = q ^ ((n : ℝ) * w / 2) := by
      rw [← Real.rpow_natCast (q ^ (w / 2)) n, ← Real.rpow_mul S.q_pos.le]
      ring_nf

/-- Purity of the determinant $\det(S)$ of weight $n w$. -/
theorem isQWeilPure_det {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    IsQWeilPure q ((n : ℝ) * w) S.det := ⟨S.one_lt_q, S.norm_det_eq⟩

/-- Nonvanishing of $\det(S)$ for any `PureFrobeniusFamily`. -/
theorem det_ne_zero {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    S.det ≠ 0 := S.isQWeilPure_det.ne_zero

/-- Pointwise reciprocal eigenvalue duality $\beta_i^{-1} = \overline{\beta_i} / q^w$. -/
theorem inv_β_eq_star_div {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) (i : Fin n) :
    (S.β i)⁻¹ = star (S.β i) / ((q ^ w : ℝ) : ℂ) :=
  (S.isQWeilPure i).inv_eq_star_div

/-- Reciprocal trace duality identity:
$\sum_i \beta_i^{-1} = q^{-w} \, \overline{\sum_i \beta_i}$ over `Fin n`. -/
theorem sum_inv_β_eq {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    ∑ i : Fin n, (S.β i)⁻¹ =
      ((q ^ (-w) : ℝ) : ℂ) * star (∑ i : Fin n, S.β i) := by
  rw [star_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (S.isQWeilPure i).inv_eq_rpow_neg_mul_star

/-- Higher-power reciprocal trace duality for $r$-th powers of eigenvalues. -/
theorem sum_inv_pow_β_eq {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) (r : ℕ) :
    ∑ i : Fin n, ((S.β i) ^ r)⁻¹ =
      ((q ^ (-((r : ℝ) * w)) : ℝ) : ℂ) * star (∑ i : Fin n, (S.β i) ^ r) :=
  (S.powSystem r).sum_inv_β_eq

/-- Rankin--Selberg tensor-square trace nonnegativity identity: the $r$-th power trace of
$S \otimes \overline{S}$ equals $\|\sum_i \beta_i^r\|^2 \ge 0$ in $\mathbb{C}$. -/
theorem tensor_conj_powerSum_eq_norm_sq {n : ℕ} {q w : ℝ}
    (S : PureFrobeniusFamily n q w) (r : ℕ) :
    (S.tensorSystem S.conjSystem).powerSum r =
      ((‖S.powerSum r‖ ^ 2 : ℝ) : ℂ) := by
  rw [powerSum, tensorSystem]
  simp only [conjSystem_β]
  have hbij :
      (∑ k : Fin (n * n), (S.β (finProdFinEquiv.symm k).1 *
          star (S.β (finProdFinEquiv.symm k).2)) ^ r) =
      ∑ p : Fin n × Fin n, ((S.β p.1) ^ r * star ((S.β p.2) ^ r)) := by
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ ?_
    rw [mul_pow, star_pow]
  rw [hbij, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← star_sum, ← Finset.sum_mul]
  rw [← powerSum_def, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

/-- Sharp archimedean bound on elementary symmetric coefficients of a `PureFrobeniusFamily`:
$\|e_k(\beta)\| \le \binom{n}{k} q^{k w / 2}$ for every $k \in \mathbb{N}$. -/
theorem norm_esymmFin_le {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) (k : ℕ) :
    ‖esymmFin S.β k‖ ≤ (Nat.choose n k : ℝ) * q ^ ((k : ℝ) * w / 2) := by
  rw [esymmFin]
  calc
    ‖∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, S.β i‖
      ≤ ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ‖∏ i ∈ s, S.β i‖ :=
      norm_sum_le _ _
    _ = ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, q ^ ((k : ℝ) * w / 2) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
      rw [Complex.norm_prod]
      calc
        (∏ i ∈ s, ‖S.β i‖) = ∏ _i ∈ s, q ^ (w / 2) :=
          Finset.prod_congr rfl fun i _ ↦ S.norm_eq i
        _ = (q ^ (w / 2)) ^ k := by rw [Finset.prod_const, hcard]
        _ = q ^ ((k : ℝ) * w / 2) := by
          rw [← Real.rpow_natCast (q ^ (w / 2)) k, ← Real.rpow_mul S.q_pos.le]
          ring_nf
    _ = (Nat.choose n k : ℝ) * q ^ ((k : ℝ) * w / 2) := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]

/-- Poincaré reciprocal symmetry of elementary symmetric coefficients:
for $k \le n$, $e_{n - k}(\beta) = \det(S) \cdot q^{-k w} \cdot \overline{e_k(\beta)}$. -/
theorem esymmFin_sub_eq {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w)
    {k : ℕ} (hk : k ≤ n) :
    esymmFin S.β (n - k) =
      S.det * ((q ^ (-((k : ℝ) * w)) : ℝ) : ℂ) * star (esymmFin S.β k) := by
  symm
  rw [star_esymmFin, esymmFin, esymmFin, mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun s _ ↦ sᶜ) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hs.2]⟩
  · exact fun _ _ _ _ hcomp ↦ compl_inj_iff.mp hcomp
  · intro t ht
    refine ⟨tᶜ, ?_, compl_compl t⟩
    rw [Finset.mem_powersetCard] at ht ⊢
    exact ⟨Finset.subset_univ _, by
      rw [Finset.card_compl, Fintype.card_fin, ht.2, Nat.sub_sub_self hk]⟩
  · intro s hs
    have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    have hdet_split : S.det = (∏ i ∈ sᶜ, S.β i) * (∏ i ∈ s, S.β i) := by
      rw [det, ← Finset.prod_compl_mul_prod s]
    have hprod_ne : (∏ i ∈ s, S.β i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ S.β_ne_zero i
    have hinv_prod :
        ((q ^ (-((k : ℝ) * w)) : ℝ) : ℂ) * (∏ i ∈ s, star (S.β i)) =
          (∏ i ∈ s, S.β i)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      have hqpow :
          ((q ^ (-((k : ℝ) * w)) : ℝ) : ℂ) =
            ∏ _i ∈ s, ((q ^ (-w) : ℝ) : ℂ) := by
        rw [Finset.prod_const, hcard, ← Complex.ofReal_pow,
          ← Real.rpow_natCast (q ^ (-w)) k, ← Real.rpow_mul S.q_pos.le]
        congr 2
        ring
      rw [hqpow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦
        ((S.isQWeilPure i).inv_eq_rpow_neg_mul_star).symm
    rw [hinv_prod, hdet_split, mul_assoc, mul_inv_cancel₀ hprod_ne, mul_one]

/-- Vieta expansion of coefficients of `S.charPoly`: for $k \le n$, the $k$-th coefficient
of $\prod_i (X - \beta_i)$ equals $(-1)^{n - k} e_{n - k}(\beta)$. -/
theorem coeff_charPoly {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w)
    {k : ℕ} (hk : k ≤ n) :
    S.charPoly.coeff k = (-1) ^ (n - k) * esymmFin S.β (n - k) := by
  have hcard : Multiset.card ((Finset.univ : Finset (Fin n)).val.map S.β) = n := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hm := Multiset.prod_X_sub_C_coeff
    ((Finset.univ : Finset (Fin n)).val.map S.β) (k := k) (hcard.symm ▸ hk)
  rw [Multiset.map_map, hcard] at hm
  rw [charPoly, esymmFin_eq_multiset_esymm]
  exact hm

/-- Archimedean coefficient bound for `S.charPoly`: for $k \le n$,
$\|\mathrm{coeff}_k(P_S)\| \le \binom{n}{k} q^{(n - k) w / 2}$. -/
theorem norm_coeff_charPoly_le {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w)
    {k : ℕ} (hk : k ≤ n) :
    ‖S.charPoly.coeff k‖ ≤ (Nat.choose n k : ℝ) * q ^ (((n - k : ℕ) : ℝ) * w / 2) := by
  rw [S.coeff_charPoly hk, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    ← Nat.choose_symm hk]
  exact S.norm_esymmFin_le (n - k)

/-- Product of negated eigenvalues equals $(-1)^n \det(S)$. -/
private lemma prod_neg_β_eq {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    (∏ i : Fin n, -S.β i) = (-1) ^ n * S.det := by
  rw [det]
  calc
    (∏ i : Fin n, -S.β i) = ∏ i : Fin n, ((-1 : ℂ) * S.β i) :=
      Finset.prod_congr rfl fun i _ ↦ by ring
    _ = (∏ _i : Fin n, (-1 : ℂ)) * ∏ i : Fin n, S.β i := Finset.prod_mul_distrib
    _ = (-1) ^ n * ∏ i : Fin n, S.β i := by simp [Finset.prod_const]

/-- Exact polynomial functional equation relating $P_S(X)$ to the conjugate Euler factor:
$P_S(X) = (-1)^n \det(S) \prod_{i : \mathrm{Fin}\, n} (1 - q^{-w} \overline{\beta_i} X)$. -/
theorem charPoly_eq_det_mul_conj_euler {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) :
    S.charPoly = (-1) ^ n * C S.det *
      ∏ i : Fin n, (1 - C (((q ^ (-w) : ℝ) : ℂ) * star (S.β i)) * X) := by
  have hfactor : ∀ i : Fin n,
      X - C (S.β i) = C (-S.β i) * (1 - C (((q ^ (-w) : ℝ) : ℂ) * star (S.β i)) * X) := by
    intro i
    rw [← (S.isQWeilPure i).inv_eq_rpow_neg_mul_star, mul_sub, mul_one, ← mul_assoc,
      ← C_mul, neg_mul, mul_inv_cancel₀ (S.β_ne_zero i)]
    simp only [map_neg, map_one]
    ring
  rw [charPoly]
  calc
    (∏ i : Fin n, (X - C (S.β i)))
      = ∏ i : Fin n, (C (-S.β i) * (1 - C (((q ^ (-w) : ℝ) : ℂ) * star (S.β i)) * X)) :=
      Finset.prod_congr rfl fun i _ ↦ hfactor i
    _ = (∏ i : Fin n, C (-S.β i)) *
          ∏ i : Fin n, (1 - C (((q ^ (-w) : ℝ) : ℂ) * star (S.β i)) * X) := Finset.prod_mul_distrib
    _ = (-1) ^ n * C S.det *
          ∏ i : Fin n, (1 - C (((q ^ (-w) : ℝ) : ℂ) * star (S.β i)) * X) := by
      congr 1
      rw [← map_prod, S.prod_neg_β_eq, map_mul, map_pow, map_neg, map_one]

/-- Pointwise evaluation functional equation of $P_S$: for every $z \ne 0$ in $\mathbb{C}$,
$P_S(q^w / z) = (-1)^n \det(S) z^{-n} P_{\overline{S}}(z)$. -/
theorem eval_charPoly_div_eq {n : ℕ} {q w : ℝ} (S : PureFrobeniusFamily n q w) {z : ℂ}
    (hz : z ≠ 0) : S.charPoly.eval (((q ^ w : ℝ) : ℂ) / z) =
      (-1) ^ n * S.det * (z ^ n)⁻¹ * S.conjSystem.charPoly.eval z := by
  simp only [charPoly, conjSystem_β, eval_prod, eval_sub, eval_X, eval_C]
  have hfac : ∀ i : Fin n,
      ((q ^ w : ℝ) : ℂ) / z - S.β i = (-S.β i) * z⁻¹ * (z - star (S.β i)) := by
    intro i
    rw [← (S.isQWeilPure i).mul_star_eq]
    field_simp [hz]
    ring
  calc
    (∏ i : Fin n, (((q ^ w : ℝ) : ℂ) / z - S.β i))
      = ∏ i : Fin n, ((-S.β i) * z⁻¹ * (z - star (S.β i))) := Finset.prod_congr rfl fun i _ ↦ hfac i
    _ = (∏ i : Fin n, ((-S.β i) * z⁻¹)) * ∏ i : Fin n, (z - star (S.β i)) := Finset.prod_mul_distrib
    _ = (-1) ^ n * S.det * (z ^ n)⁻¹ * ∏ i : Fin n, (z - star (S.β i)) := by
      congr 1
      rw [Finset.prod_mul_distrib, S.prod_neg_β_eq, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, inv_pow]

/-- Local Riemann Hypothesis for the Euler polynomial $L_S(X) = \prod_i (1 - \beta_i X)$:
every zero $z \in \mathbb{C}$ of $L_S$ lies on the critical circle $\|z\| = q^{-w / 2}$. -/
theorem norm_eq_of_eval_eulerPoly_eq_zero {n : ℕ} {q w : ℝ}
    (S : PureFrobeniusFamily n q w) {z : ℂ} (hz : S.eulerPoly.eval z = 0) :
    ‖z‖ = q ^ (-w / 2) := by
  rw [eulerPoly, eval_prod] at hz
  rcases Finset.prod_eq_zero_iff.mp hz with ⟨i, _, hi⟩
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X] at hi
  have hmul : S.β i * z = 1 := (sub_eq_zero.mp hi).symm
  have hz_eq : z = (S.β i)⁻¹ := (inv_eq_of_mul_eq_one_right hmul).symm
  rw [hz_eq, (S.isQWeilPure i).inv.2, neg_div]

/-- Nonvanishing and archimedean sandwich bounds for the local Euler polynomial $L_S(z)$
on the open critical disk $\|z\| < q^{-w / 2}$ (corresponding to $\mathrm{Re}(s) > w / 2$
under $z = q^{-s}$). -/
theorem eulerPoly_ne_zero_and_bounds_of_norm_lt {n : ℕ} {q w : ℝ}
    (S : PureFrobeniusFamily n q w) {z : ℂ} (hz : ‖z‖ < q ^ (-w / 2)) :
    S.eulerPoly.eval z ≠ 0 ∧
      (1 - q ^ (w / 2) * ‖z‖) ^ n ≤ ‖S.eulerPoly.eval z‖ ∧
      ‖S.eulerPoly.eval z‖ ≤ (1 + q ^ (w / 2) * ‖z‖) ^ n := by
  have hqw_pos : 0 < q ^ (w / 2) := Real.rpow_pos_of_pos S.q_pos (w / 2)
  have hprod_lt : q ^ (w / 2) * ‖z‖ < 1 := by
    calc
      q ^ (w / 2) * ‖z‖ < q ^ (w / 2) * q ^ (-w / 2) :=
        mul_lt_mul_of_pos_left hz hqw_pos
      _ = q ^ (w / 2 + -w / 2) := (Real.rpow_add S.q_pos _ _).symm
      _ = 1 := by
        ring_nf
        exact Real.rpow_zero q
  have hsub_pos : 0 < 1 - q ^ (w / 2) * ‖z‖ := sub_pos.mpr hprod_lt
  refine ⟨fun heval ↦ hz.ne (S.norm_eq_of_eval_eulerPoly_eq_zero heval), ?_, ?_⟩
  · rw [eulerPoly, eval_prod, Complex.norm_prod,
      show (1 - q ^ (w / 2) * ‖z‖) ^ n = ∏ _i : Fin n, (1 - q ^ (w / 2) * ‖z‖) by
        simp [Finset.prod_const]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hsub_pos.le) fun i _ ↦ ?_
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    have htri := norm_sub_norm_le (1 : ℂ) (S.β i * z)
    rwa [norm_one, norm_mul, S.norm_eq i] at htri
  · rw [eulerPoly, eval_prod, Complex.norm_prod,
      show (1 + q ^ (w / 2) * ‖z‖) ^ n = ∏ _i : Fin n, (1 + q ^ (w / 2) * ‖z‖) by
        simp [Finset.prod_const]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    have htri := norm_sub_le (1 : ℂ) (S.β i * z)
    rwa [norm_one, norm_mul, S.norm_eq i] at htri

end PureFrobeniusFamily

/-! ### 3. Deligne Moment Amplification and Poincaré Duality Squeezing -/

/-- **Deligne's High-Moment Amplification Upper Bound** (Step A of Weil II):
Suppose $1 < q$ and $\sum_{i : \mathrm{Fin}\, n} \|\beta_i\|^{2r} \le M q^{r w}$ for every
integer $r \ge 1$. Then $\|\beta_i\| \le q^{w / 2}$ for every $i : \mathrm{Fin}\, n$. -/
theorem norm_le_of_moment_bound {n : ℕ} {q w M : ℝ} {β : Fin n → ℂ}
    (hq : 1 < q)
    (hmom : ∀ r : ℕ, 1 ≤ r → ∑ i : Fin n, ‖β i‖ ^ (2 * r) ≤ M * q ^ ((r : ℝ) * w)) :
    ∀ i : Fin n, ‖β i‖ ≤ q ^ (w / 2) := by
  intro i₀
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqw2_pos : 0 < q ^ (w / 2) := Real.rpow_pos_of_pos hq0 (w / 2)
  have hqw_pos : 0 < q ^ w := Real.rpow_pos_of_pos hq0 w
  by_contra hlt
  push Not at hlt
  have hsq_lt : q ^ w < ‖β i₀‖ ^ 2 := by
    have h1 : (q ^ (w / 2)) ^ 2 < ‖β i₀‖ ^ 2 :=
      pow_lt_pow_left₀ hlt hqw2_pos.le (by norm_num)
    have h2 : (q ^ (w / 2)) ^ 2 = q ^ w := by
      rw [← Real.rpow_natCast (q ^ (w / 2)) 2, ← Real.rpow_mul hq0.le]
      ring_nf
    linarith
  set ρ : ℝ := ‖β i₀‖ ^ 2 / q ^ w
  have hρ_gt_one : 1 < ρ := (one_lt_div hqw_pos).mpr hsq_lt
  rcases pow_unbounded_of_one_lt (max M 1) hρ_gt_one with ⟨r, hr_gt⟩
  have hr_ge_one : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := Nat.lt_one_iff.mp (not_le.mp hr0)
    rw [hr_eq, pow_zero] at hr_gt
    exact not_le_of_gt hr_gt (le_max_right M 1)
  have hsingle : ‖β i₀‖ ^ (2 * r) ≤ ∑ i : Fin n, ‖β i‖ ^ (2 * r) :=
    Finset.single_le_sum (fun i _ ↦ pow_nonneg (norm_nonneg (β i)) (2 * r))
      (Finset.mem_univ i₀)
  have hbound := hsingle.trans (hmom r hr_ge_one)
  have hqpow_pos : 0 < (q ^ w) ^ r := pow_pos hqw_pos r
  have hqpow_eq : q ^ ((r : ℝ) * w) = (q ^ w) ^ r := by
    rw [← Real.rpow_natCast (q ^ w) r, ← Real.rpow_mul hq0.le, mul_comm]
  rw [hqpow_eq] at hbound
  have hρ_pow : ρ ^ r ≤ M := by
    rw [div_pow, ← pow_mul]
    exact (div_le_iff₀ hqpow_pos).mpr hbound
  exact not_le_of_gt ((le_max_left M 1).trans_lt hr_gt) hρ_pow

/-- Existential-constant formulation of Deligne's high-moment amplification upper bound. -/
theorem norm_le_of_exists_moment_bound {n : ℕ} {q w : ℝ} {β : Fin n → ℂ}
    (hq : 1 < q)
    (hmom : ∃ M : ℝ, 0 ≤ M ∧
      ∀ r : ℕ, 1 ≤ r → ∑ i : Fin n, ‖β i‖ ^ (2 * r) ≤ M * q ^ ((r : ℝ) * w)) :
    ∀ i : Fin n, ‖β i‖ ≤ q ^ (w / 2) := by
  rcases hmom with ⟨M, _, hM⟩
  exact norm_le_of_moment_bound hq hM

/-- **Poincaré Duality Determinant Squeezing** (Step B of Weil II):
Suppose $1 < q$, every $\beta_i$ satisfies $\|\beta_i\| \le q^{w / 2}$, and
$\|\prod_{i : \mathrm{Fin}\, n} \beta_i\| = q^{n w / 2}$. Then $\|\beta_i\| = q^{w / 2}$
for every $i : \mathrm{Fin}\, n$. -/
theorem norm_eq_of_norm_le_and_det_eq {n : ℕ} {q w : ℝ} {β : Fin n → ℂ}
    (hq : 1 < q)
    (hle : ∀ i : Fin n, ‖β i‖ ≤ q ^ (w / 2))
    (hdet : ‖∏ i : Fin n, β i‖ = q ^ ((n : ℝ) * w / 2)) :
    ∀ i : Fin n, ‖β i‖ = q ^ (w / 2) := by
  intro i₀
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hprod_norm : (∏ i : Fin n, ‖β i‖) = q ^ ((n : ℝ) * w / 2) := by
    rw [← Complex.norm_prod, hdet]
  have hprod_const : (∏ _i : Fin n, q ^ (w / 2)) = q ^ ((n : ℝ) * w / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast (q ^ (w / 2)) n, ← Real.rpow_mul hq0.le]
    ring_nf
  have hpos_all : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < ‖β i‖ := by
    intro i _
    by_contra hnp
    have hz : ‖β i‖ = 0 := le_antisymm (not_lt.mp hnp) (norm_nonneg (β i))
    have hprod_zero : (∏ j : Fin n, ‖β j‖) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    have hdet_pos : 0 < q ^ ((n : ℝ) * w / 2) :=
      Real.rpow_pos_of_pos hq0 ((n : ℝ) * w / 2)
    rw [hprod_norm] at hprod_zero
    exact hdet_pos.ne' hprod_zero
  by_contra hne
  have hlt : ‖β i₀‖ < q ^ (w / 2) := lt_of_le_of_ne (hle i₀) hne
  have hprod_lt : (∏ i : Fin n, ‖β i‖) < ∏ _i : Fin n, q ^ (w / 2) :=
    Finset.prod_lt_prod₀ hpos_all (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
  rw [hprod_norm, hprod_const] at hprod_lt
  exact lt_irrefl _ hprod_lt

/-- `IsQWeilPure` formulation of Poincaré duality determinant squeezing. -/
theorem isQWeilPure_of_norm_le_and_det_eq {n : ℕ} {q w : ℝ} {β : Fin n → ℂ} (hq : 1 < q)
    (hle : ∀ i : Fin n, ‖β i‖ ≤ q ^ (w / 2))
    (hdet : ‖∏ i : Fin n, β i‖ = q ^ ((n : ℝ) * w / 2)) :
    ∀ i : Fin n, IsQWeilPure q w (β i) :=
  fun i ↦ ⟨hq, norm_eq_of_norm_le_and_det_eq hq hle hdet i⟩

/-- **Deligne Moment Amplification and Poincaré Duality Squeezing Theorem**:
If $1 < q$, $\sum_{i : \mathrm{Fin}\, n} \|\beta_i\|^{2r} \le M q^{r w}$ for all $r \ge 1$,
and $\|\prod_{i : \mathrm{Fin}\, n} \beta_i\| = q^{n w / 2}$, then every $\beta_i$ is
$q$-Weil pure of weight $w$. -/
theorem pure_of_moment_bound_and_det_eq {n : ℕ} {q w M : ℝ} {β : Fin n → ℂ} (hq : 1 < q)
    (hmom : ∀ r : ℕ, 1 ≤ r → ∑ i : Fin n, ‖β i‖ ^ (2 * r) ≤ M * q ^ ((r : ℝ) * w))
    (hdet : ‖∏ i : Fin n, β i‖ = q ^ ((n : ℝ) * w / 2)) :
    ∀ i : Fin n, IsQWeilPure q w (β i) :=
  isQWeilPure_of_norm_le_and_det_eq hq (norm_le_of_moment_bound hq hmom) hdet

/-- Bundles `pure_of_moment_bound_and_det_eq` as a `PureFrobeniusFamily n q w`. -/
def pureFrobeniusFamilyOfMomentAndDet {n : ℕ} {q w M : ℝ} (β : Fin n → ℂ) (hq : 1 < q)
    (hmom : ∀ r : ℕ, 1 ≤ r → ∑ i : Fin n, ‖β i‖ ^ (2 * r) ≤ M * q ^ ((r : ℝ) * w))
    (hdet : ‖∏ i : Fin n, β i‖ = q ^ ((n : ℝ) * w / 2)) : PureFrobeniusFamily n q w :=
  PureFrobeniusFamily.ofIsQWeilPure β hq (pure_of_moment_bound_and_det_eq hq hmom hdet)

/-- Unfolding characterization of `pureFrobeniusFamilyOfMomentAndDet`. -/
theorem pureFrobeniusFamilyOfMomentAndDet_def {n : ℕ} {q w M : ℝ} (β : Fin n → ℂ) (hq : 1 < q)
    (hmom : ∀ r : ℕ, 1 ≤ r → ∑ i : Fin n, ‖β i‖ ^ (2 * r) ≤ M * q ^ ((r : ℝ) * w))
    (hdet : ‖∏ i : Fin n, β i‖ = q ^ ((n : ℝ) * w / 2)) :
    pureFrobeniusFamilyOfMomentAndDet β hq hmom hdet =
      PureFrobeniusFamily.ofIsQWeilPure β hq (pure_of_moment_bound_and_det_eq hq hmom hdet) := rfl

/-- Pairwise Poincaré pairing $\|\beta_i \cdot \beta_{\sigma(i)}\| = q^w$ implies exact
determinant modulus $\|\prod_i \beta_i\| = q^{n w / 2}$. -/
theorem norm_det_eq_of_poincare_pairing {n : ℕ} {q w : ℝ} {β : Fin n → ℂ}
    (hq : 1 < q) (σ : Equiv.Perm (Fin n))
    (hpair : ∀ i : Fin n, ‖β i * β (σ i)‖ = q ^ w) :
    ‖∏ i : Fin n, β i‖ = q ^ ((n : ℝ) * w / 2) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hsq : ‖∏ i : Fin n, β i‖ ^ 2 = (q ^ ((n : ℝ) * w / 2)) ^ 2 := by
    rw [Complex.norm_prod, sq]
    have hperm : (∏ i : Fin n, ‖β (σ i)‖) = ∏ i : Fin n, ‖β i‖ :=
      Fintype.prod_equiv σ (fun i ↦ ‖β (σ i)‖) (fun i ↦ ‖β i‖) (fun _ ↦ rfl)
    calc
      (∏ i : Fin n, ‖β i‖) * (∏ i : Fin n, ‖β i‖)
        = (∏ i : Fin n, ‖β i‖) * (∏ i : Fin n, ‖β (σ i)‖) := by rw [hperm]
      _ = ∏ i : Fin n, (‖β i‖ * ‖β (σ i)‖) := Finset.prod_mul_distrib.symm
      _ = ∏ _i : Fin n, q ^ w := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← norm_mul, hpair i]
      _ = (q ^ w) ^ n := by simp [Finset.prod_const]
      _ = (q ^ ((n : ℝ) * w / 2)) ^ 2 := by
        rw [← Real.rpow_natCast (q ^ w) n, ← Real.rpow_mul hq0.le,
          ← Real.rpow_natCast (q ^ ((n : ℝ) * w / 2)) 2, ← Real.rpow_mul hq0.le]
        ring_nf
  have hrhs_pos : 0 ≤ q ^ ((n : ℝ) * w / 2) :=
    (Real.rpow_pos_of_pos hq0 ((n : ℝ) * w / 2)).le
  nlinarith [norm_nonneg (∏ i : Fin n, β i)]

/-- Shin--Caraiani pairwise conjugate-self-dual moment squeezing criterion. -/
theorem pure_of_moment_bound_and_poincare_pairing {n : ℕ} {q w M : ℝ} {β : Fin n → ℂ}
    (hq : 1 < q)
    (hmom : ∀ r : ℕ, 1 ≤ r → ∑ i : Fin n, ‖β i‖ ^ (2 * r) ≤ M * q ^ ((r : ℝ) * w))
    (σ : Equiv.Perm (Fin n))
    (hpair : ∀ i : Fin n, ‖β i * β (σ i)‖ = q ^ w) :
    ∀ i : Fin n, IsQWeilPure q w (β i) :=
  pure_of_moment_bound_and_det_eq hq hmom (norm_det_eq_of_poincare_pairing hq σ hpair)

/-! ### 4. Quadratic Hasse--Weil--Ramanujan Discriminant Criterion -/

/-- **Quadratic Hasse--Weil / Ramanujan--Petersson Discriminant Criterion**:
For $1 < q$, $a \in \mathbb{R}$, and $\beta_1 + \beta_2 = a$, $\beta_1 \beta_2 = q^w$,
both $\beta_1$ and $\beta_2$ are $q$-Weil pure of weight $w$ iff $|a| \le 2 q^{w / 2}$. -/
theorem quadratic_pure_iff_abs_trace_le {q w a : ℝ} {β₁ β₂ : ℂ}
    (hq : 1 < q)
    (hsum : β₁ + β₂ = (a : ℂ))
    (hprod : β₁ * β₂ = ((q ^ w : ℝ) : ℂ)) :
    (IsQWeilPure q w β₁ ∧ IsQWeilPure q w β₂) ↔ |a| ≤ 2 * q ^ (w / 2) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  constructor
  · rintro ⟨h₁, h₂⟩
    have hnorm_a : |a| = ‖(a : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_a, ← hsum]
    calc
      ‖β₁ + β₂‖ ≤ ‖β₁‖ + ‖β₂‖ := norm_add_le β₁ β₂
      _ = 2 * q ^ (w / 2) := by
        rw [h₁.2, h₂.2]
        ring
  · intro habs
    have hqw_eq : q ^ w = (q ^ (w / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (q ^ (w / 2)) 2, ← Real.rpow_mul hq0.le]
      ring_nf
    have ha_sq : a ^ 2 ≤ 4 * q ^ w := by
      have hsq : |a| ^ 2 ≤ (2 * q ^ (w / 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg a) habs 2
      rw [sq_abs] at hsq
      nlinarith [hqw_eq]
    let d : ℝ := q ^ w - a ^ 2 / 4
    have hd_def : d = q ^ w - a ^ 2 / 4 := rfl
    have hd_nonneg : 0 ≤ d := by linarith [hd_def, ha_sq]
    have hquad : (β₁ - ((a / 2 : ℝ) : ℂ)) ^ 2 = (Complex.I * (Real.sqrt d : ℂ)) ^ 2 := by
      have hβ₂ : β₂ = (a : ℂ) - β₁ := eq_sub_of_add_eq' hsum
      rw [hβ₂] at hprod
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hd_nonneg, hd_def]
      push_cast
      linear_combination -hprod
    have h₁ : IsQWeilPure q w β₁ := by
      rw [isQWeilPure_iff_mul_star_eq]
      refine ⟨hq, ?_⟩
      have hsq_d : ((Real.sqrt d : ℂ)) ^ 2 = ((d : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hd_nonneg]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hquad with hpos | hneg
      · have hβ₁ : β₁ = ((a / 2 : ℝ) : ℂ) + Complex.I * (Real.sqrt d : ℂ) := by
          linear_combination hpos
        have hst : star β₁ = ((a / 2 : ℝ) : ℂ) - Complex.I * (Real.sqrt d : ℂ) := by
          rw [hβ₁, Complex.star_def]
          simp only [map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]
          ring
        rw [hst, hβ₁]
        calc
          (((a / 2 : ℝ) : ℂ) + Complex.I * (Real.sqrt d : ℂ)) *
              (((a / 2 : ℝ) : ℂ) - Complex.I * (Real.sqrt d : ℂ))
            = ((a / 2 : ℝ) : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sqrt d : ℂ) ^ 2 := by ring
          _ = ((q ^ w : ℝ) : ℂ) := by
            rw [Complex.I_sq, hsq_d, hd_def]
            push_cast
            ring
      · have hβ₁ : β₁ = ((a / 2 : ℝ) : ℂ) - Complex.I * (Real.sqrt d : ℂ) := by
          linear_combination hneg
        have hst : star β₁ = ((a / 2 : ℝ) : ℂ) + Complex.I * (Real.sqrt d : ℂ) := by
          rw [hβ₁, Complex.star_def]
          simp only [map_sub, Complex.conj_ofReal, map_mul, Complex.conj_I]
          ring
        rw [hst, hβ₁]
        calc
          (((a / 2 : ℝ) : ℂ) - Complex.I * (Real.sqrt d : ℂ)) *
              (((a / 2 : ℝ) : ℂ) + Complex.I * (Real.sqrt d : ℂ))
            = ((a / 2 : ℝ) : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sqrt d : ℂ) ^ 2 := by ring
          _ = ((q ^ w : ℝ) : ℂ) := by
            rw [Complex.I_sq, hsq_d, hd_def]
            push_cast
            ring
    have h₂_eq : β₂ = star β₁ :=
      mul_left_cancel₀ h₁.ne_zero (hprod.trans h₁.mul_star_eq.symm)
    exact ⟨h₁, h₂_eq ▸ h₁.star_pure⟩

/-! ### 5. Concrete $q$-Weil Producers and Sharpness Counterexamples -/

/-- First quadratic $2$-Weil number $\frac{1 + i \sqrt{7}}{2}$ of weight $1$. -/
noncomputable def weilNumberTwoPlus : ℂ := (1 + Complex.I * (Real.sqrt 7 : ℂ)) / 2

/-- Unfolding characterization of `weilNumberTwoPlus`. -/
theorem weilNumberTwoPlus_def :
    weilNumberTwoPlus = (1 + Complex.I * (Real.sqrt 7 : ℂ)) / 2 := rfl

/-- Conjugate quadratic $2$-Weil number $\frac{1 - i \sqrt{7}}{2}$ of weight $1$. -/
noncomputable def weilNumberTwoMinus : ℂ := (1 - Complex.I * (Real.sqrt 7 : ℂ)) / 2

/-- Unfolding characterization of `weilNumberTwoMinus`. -/
theorem weilNumberTwoMinus_def :
    weilNumberTwoMinus = (1 - Complex.I * (Real.sqrt 7 : ℂ)) / 2 := rfl

/-- Trace identity $\frac{1 + i \sqrt{7}}{2} + \frac{1 - i \sqrt{7}}{2} = 1$. -/
theorem weilNumberTwo_add : weilNumberTwoPlus + weilNumberTwoMinus = 1 := by
  rw [weilNumberTwoPlus, weilNumberTwoMinus]
  ring

/-- Product identity $\frac{1 + i \sqrt{7}}{2} \cdot \frac{1 - i \sqrt{7}}{2} = 2$. -/
theorem weilNumberTwo_mul : weilNumberTwoPlus * weilNumberTwoMinus = 2 := by
  rw [weilNumberTwoPlus, weilNumberTwoMinus]
  have hsq : ((Real.sqrt 7 : ℂ)) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  calc
    (1 + Complex.I * (Real.sqrt 7 : ℂ)) / 2 * ((1 - Complex.I * (Real.sqrt 7 : ℂ)) / 2)
      = (1 - Complex.I ^ 2 * (Real.sqrt 7 : ℂ) ^ 2) / 4 := by ring
    _ = 2 := by
      rw [Complex.I_sq, hsq]
      norm_num

/-- Concrete producer 1: `weilNumberTwoPlus` and `weilNumberTwoMinus` satisfy `IsQWeilPure 2 1`. -/
theorem isQWeilPure_weilNumberTwo :
    IsQWeilPure 2 1 weilNumberTwoPlus ∧ IsQWeilPure 2 1 weilNumberTwoMinus := by
  refine (quadratic_pure_iff_abs_trace_le (a := 1) (by norm_num) ?_ ?_).mpr ?_
  · simpa using weilNumberTwo_add
  · rw [Real.rpow_one]
    simpa using weilNumberTwo_mul
  · rw [abs_one, ← Real.sqrt_eq_rpow]
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Exact archimedean moduli $\|\frac{1 \pm i \sqrt{7}}{2}\| = \sqrt{2}$. -/
theorem norm_weilNumberTwo :
    ‖weilNumberTwoPlus‖ = Real.sqrt 2 ∧ ‖weilNumberTwoMinus‖ = Real.sqrt 2 := by
  rw [Real.sqrt_eq_rpow]
  exact ⟨isQWeilPure_weilNumberTwo.1.2, isQWeilPure_weilNumberTwo.2.2⟩

/-- Concrete integer-weight producer 1: `weilNumberTwoPlus` satisfies `IsIntWeightWeilPure 2 1`. -/
theorem isIntWeightWeilPure_weilNumberTwoPlus : IsIntWeightWeilPure 2 1 weilNumberTwoPlus := by
  rw [isIntWeightWeilPure_iff_isQWeilPure, Int.cast_one]
  exact isQWeilPure_weilNumberTwo.1

/-- First quadratic $3$-Weil number $\frac{1 + i \sqrt{11}}{2}$ of weight $1$. -/
noncomputable def weilNumberThreePlus : ℂ := (1 + Complex.I * (Real.sqrt 11 : ℂ)) / 2

/-- Unfolding characterization of `weilNumberThreePlus`. -/
theorem weilNumberThreePlus_def :
    weilNumberThreePlus = (1 + Complex.I * (Real.sqrt 11 : ℂ)) / 2 := rfl

/-- Conjugate quadratic $3$-Weil number $\frac{1 - i \sqrt{11}}{2}$ of weight $1$. -/
noncomputable def weilNumberThreeMinus : ℂ := (1 - Complex.I * (Real.sqrt 11 : ℂ)) / 2

/-- Unfolding characterization of `weilNumberThreeMinus`. -/
theorem weilNumberThreeMinus_def :
    weilNumberThreeMinus = (1 - Complex.I * (Real.sqrt 11 : ℂ)) / 2 := rfl

/-- Trace identity $\frac{1 + i \sqrt{11}}{2} + \frac{1 - i \sqrt{11}}{2} = 1$. -/
theorem weilNumberThree_add : weilNumberThreePlus + weilNumberThreeMinus = 1 := by
  rw [weilNumberThreePlus, weilNumberThreeMinus]
  ring

/-- Product identity $\frac{1 + i \sqrt{11}}{2} \cdot \frac{1 - i \sqrt{11}}{2} = 3$. -/
theorem weilNumberThree_mul : weilNumberThreePlus * weilNumberThreeMinus = 3 := by
  rw [weilNumberThreePlus, weilNumberThreeMinus]
  have hsq : ((Real.sqrt 11 : ℂ)) ^ 2 = 11 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  calc
    (1 + Complex.I * (Real.sqrt 11 : ℂ)) / 2 * ((1 - Complex.I * (Real.sqrt 11 : ℂ)) / 2)
      = (1 - Complex.I ^ 2 * (Real.sqrt 11 : ℂ) ^ 2) / 4 := by ring
    _ = 3 := by
      rw [Complex.I_sq, hsq]
      norm_num

/-- Concrete producer 2: `weilNumberThreePlus` and `weilNumberThreeMinus` are $3$-Weil pure. -/
theorem isQWeilPure_weilNumberThree :
    IsQWeilPure 3 1 weilNumberThreePlus ∧ IsQWeilPure 3 1 weilNumberThreeMinus := by
  refine (quadratic_pure_iff_abs_trace_le (a := 1) (by norm_num) ?_ ?_).mpr ?_
  · simpa using weilNumberThree_add
  · rw [Real.rpow_one]
    simpa using weilNumberThree_mul
  · rw [abs_one, ← Real.sqrt_eq_rpow]
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- Exact archimedean moduli $\|\frac{1 \pm i \sqrt{11}}{2}\| = \sqrt{3}$. -/
theorem norm_weilNumberThree :
    ‖weilNumberThreePlus‖ = Real.sqrt 3 ∧ ‖weilNumberThreeMinus‖ = Real.sqrt 3 := by
  rw [Real.sqrt_eq_rpow]
  exact ⟨isQWeilPure_weilNumberThree.1.2, isQWeilPure_weilNumberThree.2.2⟩

/-- Concrete integer-weight producer 2: `weilNumberThreePlus` has integer weight $1$ at $q = 3$. -/
theorem isIntWeightWeilPure_weilNumberThreePlus : IsIntWeightWeilPure 3 1 weilNumberThreePlus := by
  rw [isIntWeightWeilPure_iff_isQWeilPure, Int.cast_one]
  exact isQWeilPure_weilNumberThree.1

/-- Gaussian $5$-Weil number $3 + 4 i$ of weight $2$ ($\|3 + 4 i\| = 5 = 5^{2 / 2}$). -/
def weilNumberFiveGaussian : ℂ := 3 + 4 * Complex.I

/-- Unfolding characterization of `weilNumberFiveGaussian`. -/
theorem weilNumberFiveGaussian_def : weilNumberFiveGaussian = 3 + 4 * Complex.I := rfl

/-- Concrete producer 3: `weilNumberFiveGaussian` is $5$-Weil pure of weight $2$. -/
theorem isQWeilPure_weilNumberFiveGaussian :
    IsQWeilPure 5 2 weilNumberFiveGaussian ∧
      IsIntWeightWeilPure 5 2 weilNumberFiveGaussian := by
  have hpure : IsQWeilPure 5 2 weilNumberFiveGaussian := by
    rw [isQWeilPure_iff_mul_star_eq]
    refine ⟨by norm_num, ?_⟩
    have hst : star weilNumberFiveGaussian = 3 - 4 * Complex.I := by
      rw [weilNumberFiveGaussian, Complex.star_def]
      simp only [map_add, map_ofNat, map_mul, Complex.conj_I]
      ring
    rw [hst, weilNumberFiveGaussian]
    calc
      ((3 : ℂ) + 4 * Complex.I) * (3 - 4 * Complex.I) = 9 - 16 * Complex.I ^ 2 := by ring
      _ = (((5 : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) := by
        rw [Complex.I_sq]
        norm_num
  refine ⟨hpure, ?_⟩
  rw [isIntWeightWeilPure_iff_isQWeilPure]
  exact_mod_cast hpure

/-- Concrete degree-$2$ `PureFrobeniusFamily` at $q = 2$, $w = 1$. -/
noncomputable def ellipticFrobeniusTwo : PureFrobeniusFamily 2 2 1 where
  β := fun i ↦ if i = 0 then weilNumberTwoPlus else weilNumberTwoMinus
  one_lt_q := by norm_num
  norm_eq := fun i ↦ by
    fin_cases i
    · exact isQWeilPure_weilNumberTwo.1.2
    · exact isQWeilPure_weilNumberTwo.2.2

/-- Unfolding characterization of `ellipticFrobeniusTwo`. -/
theorem ellipticFrobeniusTwo_def :
    ellipticFrobeniusTwo = ⟨fun i ↦ if i = 0 then weilNumberTwoPlus else weilNumberTwoMinus,
      by norm_num, ellipticFrobeniusTwo.norm_eq⟩ := rfl

/-- Exact trace $\mathrm{Tr} = 1$ and determinant $\det = 2$ of `ellipticFrobeniusTwo`. -/
theorem ellipticFrobeniusTwo_trace_and_det :
    ellipticFrobeniusTwo.trace = 1 ∧ ellipticFrobeniusTwo.det = 2 := by
  refine ⟨?_, ?_⟩
  · rw [PureFrobeniusFamily.trace, Fin.sum_univ_two]
    exact weilNumberTwo_add
  · rw [PureFrobeniusFamily.det, Fin.prod_univ_two]
    exact weilNumberTwo_mul

/-- Concrete degree-$2$ `PureFrobeniusFamily` at $q = 3$, $w = 1$. -/
noncomputable def ellipticFrobeniusThree : PureFrobeniusFamily 2 3 1 where
  β := fun i ↦ if i = 0 then weilNumberThreePlus else weilNumberThreeMinus
  one_lt_q := by norm_num
  norm_eq := fun i ↦ by
    fin_cases i
    · exact isQWeilPure_weilNumberThree.1.2
    · exact isQWeilPure_weilNumberThree.2.2

/-- Unfolding characterization of `ellipticFrobeniusThree`. -/
theorem ellipticFrobeniusThree_def :
    ellipticFrobeniusThree = ⟨fun i ↦ if i = 0 then weilNumberThreePlus else weilNumberThreeMinus,
      by norm_num, ellipticFrobeniusThree.norm_eq⟩ := rfl

/-- Exact trace $\mathrm{Tr} = 1$ and determinant $\det = 3$ of `ellipticFrobeniusThree`. -/
theorem ellipticFrobeniusThree_trace_and_det :
    ellipticFrobeniusThree.trace = 1 ∧ ellipticFrobeniusThree.det = 3 := by
  refine ⟨?_, ?_⟩
  · rw [PureFrobeniusFamily.trace, Fin.sum_univ_two]
    exact weilNumberThree_add
  · rw [PureFrobeniusFamily.det, Fin.prod_univ_two]
    exact weilNumberThree_mul

/-- **Sharpness Counterexample 1**: $(\beta_0, \beta_1) = (q, 1)$ at weight $w = 1$. -/
def unpureDetPair (q : ℝ) : Fin 2 → ℂ := fun i ↦ if i = 0 then (q : ℂ) else 1

/-- Unfolding characterization of `unpureDetPair`. -/
theorem unpureDetPair_def (q : ℝ) :
    unpureDetPair q = fun i ↦ if i = 0 then (q : ℂ) else 1 := rfl

/-- For $1 < q$, `unpureDetPair q` has determinant norm $q$, yet fails `IsQWeilPure q 1`
and admits no uniform weight-$1$ moment bound. -/
theorem sharpness_unpureDetPair {q : ℝ} (hq : 1 < q) :
    ‖∏ i : Fin 2, unpureDetPair q i‖ = q ^ ((2 : ℝ) * 1 / 2) ∧
      ‖unpureDetPair q 0‖ = q ∧
      ¬ IsQWeilPure q 1 (unpureDetPair q 0) ∧
      ¬ IsQWeilPure q 1 (unpureDetPair q 1) ∧
      ¬ ∃ M : ℝ, ∀ r : ℕ, 1 ≤ r →
        ∑ i : Fin 2, ‖unpureDetPair q i‖ ^ (2 * r) ≤ M * q ^ ((r : ℝ) * 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hnorm0 : ‖unpureDetPair q 0‖ = q := by
    rw [unpureDetPair]
    simp only [↓reduceIte, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have hnorm1 : ‖unpureDetPair q 1‖ = 1 := by
    rw [unpureDetPair]
    simp
  have hdet : ‖∏ i : Fin 2, unpureDetPair q i‖ = q ^ ((2 : ℝ) * 1 / 2) := by
    rw [Fin.prod_univ_two, norm_mul, hnorm0, hnorm1, mul_one]
    norm_num
  have hnot0 : ¬ IsQWeilPure q 1 (unpureDetPair q 0) := by
    rintro ⟨_, heq⟩
    have hinj := (Real.strictMono_rpow_of_base_gt_one hq).injective
      ((Real.rpow_one q).trans (hnorm0 ▸ heq))
    norm_num at hinj
  have hnot1 : ¬ IsQWeilPure q 1 (unpureDetPair q 1) := by
    rintro ⟨_, heq⟩
    have hinj := (Real.strictMono_rpow_of_base_gt_one hq).injective
      ((Real.rpow_zero q).trans (hnorm1 ▸ heq))
    norm_num at hinj
  refine ⟨hdet, hnorm0, hnot0, hnot1, ?_⟩
  rintro ⟨M, hmom⟩
  exact hnot0 (pure_of_moment_bound_and_det_eq hq hmom hdet 0)

/-- **Sharpness Counterexample 2**: $(\beta_0, \beta_1) = (\sqrt{q}, 1 / 2)$ at weight $w = 1$. -/
noncomputable def subpureMomentPair (q : ℝ) : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then (Real.sqrt q : ℂ) else (1 / 2 : ℂ)

/-- Unfolding characterization of `subpureMomentPair`. -/
theorem subpureMomentPair_def (q : ℝ) :
    subpureMomentPair q = fun i ↦ if i = 0 then (Real.sqrt q : ℂ) else (1 / 2 : ℂ) := rfl

/-- For $1 < q$, `subpureMomentPair q` satisfies $\sum_i \|\beta_i\|^{2 r} \le 2 q^r$, yet
$\|\beta_1\| = 1 / 2 < \sqrt{q}$ so $\beta_1$ fails `IsQWeilPure q 1`. -/
theorem sharpness_subpureMomentPair {q : ℝ} (hq : 1 < q) :
    (∀ r : ℕ, 1 ≤ r →
      ∑ i : Fin 2, ‖subpureMomentPair q i‖ ^ (2 * r) ≤ 2 * q ^ ((r : ℝ) * 1)) ∧
      ‖subpureMomentPair q 1‖ = 1 / 2 ∧
      ‖subpureMomentPair q 1‖ < q ^ ((1 : ℝ) / 2) ∧
      ¬ IsQWeilPure q 1 (subpureMomentPair q 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hnorm0 : ‖subpureMomentPair q 0‖ = Real.sqrt q := by
    rw [subpureMomentPair]
    simp only [↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg q)]
  have hnorm1 : ‖subpureMomentPair q 1‖ = 1 / 2 := by
    rw [subpureMomentPair]
    simp
  have hlt1 : (1 / 2 : ℝ) < q ^ ((1 : ℝ) / 2) := by
    have hgt1 : 1 < q ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_zero q]
      exact (Real.rpow_lt_rpow_left_iff hq).mpr (by norm_num)
    linarith
  refine ⟨?_, hnorm1, hnorm1 ▸ hlt1, fun h ↦ hlt1.ne (hnorm1 ▸ h.2)⟩
  intro r _
  rw [Fin.sum_univ_two, hnorm0, hnorm1, mul_one, Real.rpow_natCast]
  have h0_pow : (Real.sqrt q) ^ (2 * r) = q ^ r := by rw [pow_mul, Real.sq_sqrt hq0.le]
  have h1_pow : (1 / 2 : ℝ) ^ (2 * r) ≤ q ^ r := by
    calc
      (1 / 2 : ℝ) ^ (2 * r) ≤ 1 ^ (2 * r) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ q ^ r := by simpa using one_le_pow₀ hq.le
  linarith

end GaloisRepresentations.RamanujanWeightPurity.FrobeniusArchimedeanPurity

end
