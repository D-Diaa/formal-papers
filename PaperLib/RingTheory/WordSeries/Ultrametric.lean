module

public import TauCeti.RingTheory.WordSeries.Filtration
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Order Filtration, Properness, and Ultrametric Completeness on Word Series

This module develops the order valuation `TauCeti.WordSeries.order`, the proper/non-proper/purely
improper dichotomy, the parameterized ultrametric `TauCeti.WordSeries.kappa`, the bundled complete
ultrametric wrapper `TauCeti.WordSeries.UltrametricWordSeries`, and Banach contraction fixed-point
principles on `TauCeti.WordSeries ι R`.

## Main declarations

- `TauCeti.WordSeries.order`, `order_def`, `order_zero`, `order_eq_top_iff`, `order_ne_top_iff`,
  `le_order_iff`, `natCast_le_order_iff`, `exists_coeff_ne_zero_of_order_eq_coe`,
  `min_order_le_add`, `order_neg`, `order_sub_comm`, `order_add_order_le_mul`, `order_C`,
  `order_one`, `order_X`, `order_monomial`: `ℕ∞`-valued order of a noncommutative word series.
- `TauCeti.WordSeries.properPart`, `TauCeti.WordSeries.IsProper`,
  `TauCeti.WordSeries.IsNonProper`, `TauCeti.WordSeries.IsPurelyImproper`,
  `isProper_properPart`, `constantCoeff_properPart`, `one_le_order_properPart`,
  `isProper_iff_one_le_order`, `isPurelyImproper_pi_iff`,
  `isPurelyImproper_implies_isNonProper`, `isPurelyImproper_iff_isNonProper_of_unique`,
  `exists_isNonProper_not_isPurelyImproper_of_nontrivial`: properness and constant-term units.
- `TauCeti.WordSeries.ultrametricPow`, `TauCeti.WordSeries.kappa`, `ultrametricPow_top`,
  `ultrametricPow_coe`, `ultrametricPow_nonneg`, `ultrametricPow_antitone`, `ultrametricPow_add`,
  `kappa_def`, `kappa_nonneg`, `kappa_self`, `kappa_eq_zero_iff`, `kappa_symm`,
  `kappa_triangle_max`, `kappa_triangle`, `kappa_le_pow_iff`, `kappa_filtration_shift`:
  the order ultrametric `κ_σ(f, g) = σ ^ order (f - g)`.
- `TauCeti.WordSeries.UltrametricWordSeries`, `UltrametricWordSeries.ofWordSeries`,
  `isClosed_isProper`, `completeSpace_isProper`: complete ultrametric space wrapper and closedness
  of the proper subspace.
- `TauCeti.WordSeries.existsUnique_fixedPt_of_kappa_le`,
  `TauCeti.WordSeries.existsUnique_fixedPt_isProper_of_kappa_le`: unbundled Banach fixed-point
  theorems for contractions with respect to `kappa`.
- `TauCeti.WordSeries.order_X_zero`, `TauCeti.WordSeries.kappa_half_X_zero_X_one`,
  `TauCeti.WordSeries.existsUnique_fixedPt_one_add_X_zero_mul`,
  `TauCeti.WordSeries.existsUnique_fixedPt_isProper_X_zero_add_sq`: concrete witnesses on `Fin 2`
  over `ℤ`.
-/

noncomputable section

namespace TauCeti.WordSeries

private theorem coeff_sub {ι R : Type*} [AddCommGroup R] (w : FreeMonoid ι)
    (f g : WordSeries ι R) : coeff w (f - g) = coeff w f - coeff w g := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, sub_eq_add_neg]

/-! ### Order valuation on word series -/

section Order

variable {ι R : Type*}

/-- The order valuation of a word series `f`, defined as the infimum in `ℕ∞` of the lengths of
words at which `f` has a nonzero coefficient (taking value `⊤` when `f = 0`). -/
@[expose] public def order [Zero R] (f : WordSeries ι R) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ w : FreeMonoid ι, coeff w f ≠ 0 ∧ (w.toList.length : ℕ∞) = n}

/-- Definitional unfolding of `order`. -/
public theorem order_def [Zero R] (f : WordSeries ι R) :
    order f = sInf {n : ℕ∞ | ∃ w : FreeMonoid ι, coeff w f ≠ 0 ∧ (w.toList.length : ℕ∞) = n} :=
  rfl

/-- The zero word series has order `⊤`. -/
@[simp, grind =]
public theorem order_zero [Zero R] : order (0 : WordSeries ι R) = ⊤ := by
  rw [order_def]
  have hempty :
      {n : ℕ∞ | ∃ w : FreeMonoid ι, coeff w (0 : WordSeries ι R) ≠ 0 ∧
        (w.toList.length : ℕ∞) = n} = ∅ := by
    ext n
    simp
  rw [hempty, sInf_empty]

/-- If `coeff w f ≠ 0`, then `order f ≤ w.toList.length`. -/
public theorem order_le [Zero R] {f : WordSeries ι R} {w : FreeMonoid ι} (hw : coeff w f ≠ 0) :
    order f ≤ (w.toList.length : ℕ∞) :=
  sInf_le ⟨w, hw, rfl⟩

/-- A word series has order `⊤` if and only if it is zero. -/
public theorem order_eq_top_iff [Zero R] (f : WordSeries ι R) : order f = ⊤ ↔ f = 0 := by
  constructor
  · intro hf
    ext w
    by_contra hw
    rw [coeff_zero] at hw
    have hle : order f ≤ (w.toList.length : ℕ∞) := order_le hw
    rw [hf] at hle
    exact (ENat.natCast_lt_top w.toList.length).not_ge hle
  · rintro rfl
    exact order_zero

/-- A word series has finite order if and only if it is nonzero. -/
public theorem order_ne_top_iff [Zero R] (f : WordSeries ι R) : order f ≠ ⊤ ↔ f ≠ 0 :=
  not_congr (order_eq_top_iff f)

/-- A lower bound `n ≤ order f` holds if and only if every word of length strictly less than `n`
has zero coefficient in `f`. -/
public theorem le_order_iff [Zero R] (f : WordSeries ι R) (n : ℕ∞) :
    n ≤ order f ↔ ∀ w : FreeMonoid ι, (w.toList.length : ℕ∞) < n → coeff w f = 0 := by
  constructor
  · intro hn w hw
    by_contra hc
    exact hw.not_ge (hn.trans (order_le hc))
  · intro h
    refine le_sInf ?_
    rintro m ⟨w, hw, rfl⟩
    by_contra hm
    push Not at hm
    exact hw (h w hm)

/-- Any coefficient at a word of length strictly less than `order f` vanishes. -/
theorem coeff_eq_zero_of_lt_order [Zero R] {f : WordSeries ι R} {w : FreeMonoid ι}
    (hw : (w.toList.length : ℕ∞) < order f) : coeff w f = 0 :=
  (le_order_iff f (order f)).mp le_rfl w hw

/-- Over a semiring, `(n : ℕ∞) ≤ order f` characterizes membership in the `n`-th filtration
ideal `filtration n`. -/
theorem natCast_le_order_iff [Semiring R] (f : WordSeries ι R) (n : ℕ) :
    (n : ℕ∞) ≤ order f ↔ f ∈ filtration n := by
  rw [le_order_iff, mem_filtration]
  refine forall_congr' fun w ↦ ?_
  rw [Nat.cast_lt]

/-- If `order f = n` for a natural number `n`, then `f` has a nonzero coefficient at some word
of length `n`. -/
theorem exists_coeff_ne_zero_of_order_eq_coe [Zero R] {f : WordSeries ι R} {n : ℕ}
    (h : order f = n) : ∃ w : FreeMonoid ι, coeff w f ≠ 0 ∧ w.toList.length = n := by
  have hnot : ¬ ((n + 1 : ℕ) : ℕ∞) ≤ order f := by
    rw [h, Nat.cast_le]
    omega
  rw [le_order_iff] at hnot
  push Not at hnot
  obtain ⟨w, hlt, hne⟩ := hnot
  have hle : n ≤ w.toList.length := by
    have hord : (n : ℕ∞) ≤ (w.toList.length : ℕ∞) := h ▸ order_le hne
    exact Nat.cast_le.mp hord
  rw [Nat.cast_lt] at hlt
  exact ⟨w, hne, by omega⟩

/-- The order of a sum is at least the minimum of the orders of its summands. -/
theorem min_order_le_add [AddCommMonoid R] (f g : WordSeries ι R) :
    min (order f) (order g) ≤ order (f + g) := by
  rw [le_order_iff]
  intro w hw
  rw [lt_min_iff] at hw
  rw [coeff_add, coeff_eq_zero_of_lt_order hw.1, coeff_eq_zero_of_lt_order hw.2, add_zero]

/-- Negation preserves the order of a word series. -/
@[simp]
theorem order_neg [AddCommGroup R] (f : WordSeries ι R) : order (-f) = order f := by
  refine le_antisymm ?_ ?_
  · rw [le_order_iff]
    intro w hw
    have hcoeff : coeff w (-f) = 0 := coeff_eq_zero_of_lt_order hw
    rwa [coeff_neg, neg_eq_zero] at hcoeff
  · rw [le_order_iff]
    intro w hw
    rw [coeff_neg, coeff_eq_zero_of_lt_order hw, neg_zero]

/-- The order of `f - g` equals the order of `g - f`. -/
theorem order_sub_comm [AddCommGroup R] (f g : WordSeries ι R) :
    order (f - g) = order (g - f) := by
  rw [← neg_sub g f, order_neg]

/-- Multiplication is superadditive with respect to `order`. -/
theorem order_add_order_le_mul [Semiring R] (f g : WordSeries ι R) :
    order f + order g ≤ order (f * g) := by
  rw [le_order_iff]
  intro w hw
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlen : p.1.toList.length + p.2.toList.length = w.toList.length := by
    simpa [FreeMonoid.toList_mul, List.length_append] using
      congrArg (fun v : FreeMonoid ι ↦ v.toList.length) (Finset.mem_mulAntidiagonal.mp hp)
  have hsum : (p.1.toList.length : ℕ∞) + (p.2.toList.length : ℕ∞) < order f + order g := by
    rwa [← Nat.cast_add, hlen]
  have hlt : (p.1.toList.length : ℕ∞) < order f ∨ (p.2.toList.length : ℕ∞) < order g := by
    by_contra hnot
    push Not at hnot
    exact hsum.not_ge (add_le_add hnot.1 hnot.2)
  rcases hlt with h1 | h2
  · rw [coeff_eq_zero_of_lt_order h1, zero_mul]
  · rw [coeff_eq_zero_of_lt_order h2, mul_zero]

/-- The order of a nonzero constant series is `0`. -/
theorem order_C_of_ne_zero [Semiring R] {r : R} (hr : r ≠ 0) :
    order (C r : WordSeries ι R) = 0 := by
  refine le_antisymm ?_ bot_le
  have h1 : coeff (1 : FreeMonoid ι) (C r : WordSeries ι R) ≠ 0 := by
    simp [hr]
  simpa using order_le h1

/-- The order of a constant series `C r` is `⊤` when `r = 0` and `0` otherwise. -/
@[simp, grind =]
theorem order_C [Semiring R] (r : R) [Decidable (r = 0)] :
    order (C r : WordSeries ι R) = if r = 0 then ⊤ else 0 := by
  split_ifs with hr
  · rw [hr, map_zero, order_zero]
  · exact order_C_of_ne_zero hr

/-- Over a nontrivial semiring, the multiplicative unit `1` has order `0`. -/
@[simp, grind =]
theorem order_one [Semiring R] [Nontrivial R] : order (1 : WordSeries ι R) = 0 := by
  refine le_antisymm ?_ bot_le
  have h1 : coeff (1 : FreeMonoid ι) (1 : WordSeries ι R) ≠ 0 := by
    simp
  simpa using order_le h1

/-- Over a nontrivial semiring, each single-letter generator `X i` has order `1`. -/
@[simp, grind =]
theorem order_X [Semiring R] [Nontrivial R] (i : ι) :
    order (X i : WordSeries ι R) = 1 := by
  refine le_antisymm ?_ ?_
  · have hi : coeff (FreeMonoid.of i) (X i : WordSeries ι R) ≠ 0 := by
      simp
    simpa using order_le hi
  · rw [le_order_iff]
    intro w hw
    have hlen : w.toList.length = 0 := by
      rw [← Nat.cast_one, Nat.cast_lt] at hw
      omega
    have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp hlen)
    rw [hw1]
    simp [(FreeMonoid.of_ne_one i).symm]

/-- A monomial `monomial w r` with `r ≠ 0` has order equal to the length of `w`. -/
theorem order_monomial_of_ne_zero [Zero R] (w : FreeMonoid ι) {r : R} (hr : r ≠ 0) :
    order (monomial w r : WordSeries ι R) = (w.toList.length : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · have hw : coeff w (monomial w r : WordSeries ι R) ≠ 0 := by
      classical
      simp [hr]
    exact order_le hw
  · rw [le_order_iff]
    intro v hv
    rw [Nat.cast_lt] at hv
    have hne : v ≠ w := by
      intro hvw
      rw [hvw] at hv
      exact hv.false
    classical
    simp [hne]

/-- The order of a monomial `monomial w r` is `⊤` when `r = 0` and `w.toList.length` otherwise. -/
theorem order_monomial [Zero R] (w : FreeMonoid ι) (r : R) [Decidable (r = 0)] :
    order (monomial w r : WordSeries ι R) = if r = 0 then ⊤ else (w.toList.length : ℕ∞) := by
  split_ifs with hr
  · rw [hr, monomial_zero, order_zero]
  · exact order_monomial_of_ne_zero w hr

end Order

/-! ### Proper part, properness, and constant-term units -/

section Proper

variable {ι R : Type*}

/-- The proper part of a word series `f`, obtained by subtracting its constant term. -/
def properPart [Ring R] (f : WordSeries ι R) : WordSeries ι R :=
  f - C (constantCoeff f)

/-- Definitional unfolding of `properPart`. -/
theorem properPart_def [Ring R] (f : WordSeries ι R) :
    properPart f = f - C (constantCoeff f) :=
  rfl

/-- A word series is proper if its constant coefficient vanishes. -/
def IsProper [Semiring R] (f : WordSeries ι R) : Prop :=
  constantCoeff f = 0

/-- Definitional equality for `IsProper`. -/
theorem isProper_def [Semiring R] (f : WordSeries ι R) :
    IsProper f = (constantCoeff f = 0) :=
  rfl

/-- Characterization of `IsProper` by vanishing constant coefficient. -/
@[simp, grind =]
theorem isProper_iff [Semiring R] (f : WordSeries ι R) :
    IsProper f ↔ constantCoeff f = 0 :=
  Iff.rfl

/-- A word series is non-proper if its constant coefficient is nonzero. -/
def IsNonProper [Semiring R] (f : WordSeries ι R) : Prop :=
  constantCoeff f ≠ 0

/-- Definitional equality for `IsNonProper`. -/
theorem isNonProper_def [Semiring R] (f : WordSeries ι R) :
    IsNonProper f = (constantCoeff f ≠ 0) :=
  rfl

/-- Characterization of `IsNonProper` by nonvanishing constant coefficient. -/
@[simp, grind =]
theorem isNonProper_iff [Semiring R] (f : WordSeries ι R) :
    IsNonProper f ↔ constantCoeff f ≠ 0 :=
  Iff.rfl

/-- A word series is purely improper if its constant coefficient is a unit in `R`. -/
def IsPurelyImproper [Semiring R] (f : WordSeries ι R) : Prop :=
  IsUnit (constantCoeff f)

/-- Definitional equality for `IsPurelyImproper`. -/
theorem isPurelyImproper_def [Semiring R] (f : WordSeries ι R) :
    IsPurelyImproper f = IsUnit (constantCoeff f) :=
  rfl

/-- Characterization of `IsPurelyImproper` as unit constant coefficient. -/
@[simp, grind =]
theorem isPurelyImproper_iff [Semiring R] (f : WordSeries ι R) :
    IsPurelyImproper f ↔ IsUnit (constantCoeff f) :=
  Iff.rfl

/-- The proper part of any word series has zero constant coefficient. -/
@[simp, grind =]
theorem constantCoeff_properPart [Ring R] (f : WordSeries ι R) :
    constantCoeff (properPart f) = 0 := by
  rw [properPart_def, map_sub, constantCoeff_C, sub_self]

/-- The proper part of any word series is proper. -/
theorem isProper_properPart [Ring R] (f : WordSeries ι R) : IsProper (properPart f) :=
  constantCoeff_properPart f

/-- A word series is proper if and only if its order is at least `1`. -/
theorem isProper_iff_one_le_order [Semiring R] (f : WordSeries ι R) :
    IsProper f ↔ 1 ≤ order f := by
  rw [isProper_iff, ← RingHom.mem_ker, ← filtration_one, ← natCast_le_order_iff, Nat.cast_one]

/-- The proper part of any word series has order at least `1`. -/
theorem one_le_order_properPart [Ring R] (f : WordSeries ι R) :
    1 ≤ order (properPart f) :=
  (isProper_iff_one_le_order (properPart f)).mp (isProper_properPart f)

/-- For word series with coefficients in `κ → K` over a field `K`, pure improperness means every
component of the constant coefficient is nonzero. -/
theorem isPurelyImproper_pi_iff {κ K : Type*} [Field K] (f : WordSeries ι (κ → K)) :
    IsPurelyImproper f ↔ ∀ k, constantCoeff f k ≠ 0 := by
  rw [isPurelyImproper_iff]
  constructor
  · rintro ⟨u, hu⟩ k
    have hmul : constantCoeff f k * u.inv k = 1 := congrFun hu k ▸ congrFun u.val_inv k
    exact left_ne_zero_of_mul_eq_one hmul
  · intro h
    refine ⟨⟨constantCoeff f, fun k ↦ (constantCoeff f k)⁻¹,
      funext fun k ↦ mul_inv_cancel₀ (h k),
      funext fun k ↦ inv_mul_cancel₀ (h k)⟩, rfl⟩

/-- Over a nontrivial semiring, every purely improper series is non-proper. -/
theorem isPurelyImproper_implies_isNonProper [Semiring R] [Nontrivial R] {f : WordSeries ι R}
    (hf : IsPurelyImproper f) : IsNonProper f :=
  hf.ne_zero

/-- For a one-component coefficient type `κ → K` over a field `K`, pure improperness coincides
with non-properness. -/
theorem isPurelyImproper_iff_isNonProper_of_unique {κ K : Type*} [Field K] [Unique κ]
    (f : WordSeries ι (κ → K)) : IsPurelyImproper f ↔ IsNonProper f := by
  rw [isPurelyImproper_pi_iff, isNonProper_iff, Function.ne_iff]
  refine ⟨fun h ↦ ⟨default, h default⟩, fun ⟨k, hk⟩ j ↦ ?_⟩
  rwa [Unique.eq_default j, ← Unique.eq_default k]

/-- When `κ` is nontrivial and `K` is a field, there exists a word series over `κ → K` that is
non-proper yet not purely improper. -/
theorem exists_isNonProper_not_isPurelyImproper_of_nontrivial {ι κ K : Type*} [Field K]
    [Nontrivial κ] : ∃ f : WordSeries ι (κ → K), IsNonProper f ∧ ¬ IsPurelyImproper f := by
  classical
  obtain ⟨k₀, k₁, hne⟩ := exists_pair_ne κ
  refine ⟨C (fun k ↦ if k = k₀ then (1 : K) else 0), ?_, ?_⟩
  · rw [isNonProper_iff, constantCoeff_C, Function.ne_iff]
    exact ⟨k₀, by simp⟩
  · rw [isPurelyImproper_pi_iff]
    push Not
    exact ⟨k₁, by simp [hne.symm]⟩

end Proper

/-! ### Ultrametric power and `kappa` distance -/

section Kappa

variable {ι R : Type*}

/-- The exponential weight `σ ^ n` on `ℕ∞`, sending `⊤` to `0`. -/
def ultrametricPow (σ : ℝ) : ℕ∞ → ℝ
  | ⊤ => 0
  | (n : ℕ) => σ ^ n

/-- Value of `ultrametricPow` at `⊤`. -/
@[simp]
theorem ultrametricPow_top (σ : ℝ) : ultrametricPow σ ⊤ = 0 :=
  rfl

/-- Value of `ultrametricPow` at a finite natural number `n`. -/
@[simp]
theorem ultrametricPow_coe (σ : ℝ) (n : ℕ) : ultrametricPow σ n = σ ^ n :=
  rfl

/-- When `0 ≤ σ`, `ultrametricPow σ n` is nonnegative for all `n : ℕ∞`. -/
theorem ultrametricPow_nonneg {σ : ℝ} (hσ : 0 ≤ σ) : ∀ n : ℕ∞, 0 ≤ ultrametricPow σ n
  | ⊤ => le_rfl
  | (n : ℕ) => pow_nonneg hσ n

/-- When `0 ≤ σ ≤ 1`, `ultrametricPow σ` is antitone on `ℕ∞`. -/
theorem ultrametricPow_antitone {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    Antitone (ultrametricPow σ) := by
  intro m n hmn
  cases n with
  | top =>
    rw [ultrametricPow_top]
    exact ultrametricPow_nonneg hσ₀ m
  | coe k =>
    cases m with
    | top => exact absurd hmn (not_le_of_gt (ENat.natCast_lt_top k))
    | coe j =>
      rw [ultrametricPow_coe, ultrametricPow_coe]
      exact pow_le_pow_of_le_one hσ₀ hσ₁ (ENat.natCast_le_natCast.mp hmn)

/-- `ultrametricPow σ` converts addition in `ℕ∞` to multiplication in `ℝ`. -/
theorem ultrametricPow_add (σ : ℝ) (m n : ℕ∞) :
    ultrametricPow σ (m + n) = ultrametricPow σ m * ultrametricPow σ n := by
  cases m with
  | top => simp
  | coe j =>
    cases n with
    | top => simp
    | coe k =>
      rw [← ENat.natCast_add, ultrametricPow_coe, ultrametricPow_coe, ultrametricPow_coe, pow_add]

/-- The order-induced ultrametric `κ_σ(f, g) = σ ^ order (f - g)` on word series. -/
def kappa [AddCommGroup R] (σ : ℝ) (f g : WordSeries ι R) : ℝ :=
  ultrametricPow σ (order (f - g))

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def [AddCommGroup R] (σ : ℝ) (f g : WordSeries ι R) :
    kappa σ f g = ultrametricPow σ (order (f - g)) :=
  rfl

/-- Nonnegativity of `kappa` when `0 ≤ σ`. -/
theorem kappa_nonneg [AddCommGroup R] {σ : ℝ} (hσ : 0 ≤ σ) (f g : WordSeries ι R) :
    0 ≤ kappa σ f g :=
  ultrametricPow_nonneg hσ _

/-- Self-distance vanishes for `kappa`. -/
@[simp]
theorem kappa_self [AddCommGroup R] (σ : ℝ) (f : WordSeries ι R) : kappa σ f f = 0 := by
  rw [kappa_def, sub_self, order_zero, ultrametricPow_top]

/-- When `0 < σ`, `kappa σ f g = 0` holds if and only if `f = g`. -/
theorem kappa_eq_zero_iff [AddCommGroup R] {σ : ℝ} (hσ₀ : 0 < σ) (f g : WordSeries ι R) :
    kappa σ f g = 0 ↔ f = g := by
  rw [kappa_def]
  cases h : order (f - g) with
  | top =>
    rw [ultrametricPow_top, eq_self, true_iff]
    exact sub_eq_zero.mp ((order_eq_top_iff (f - g)).mp h)
  | coe n =>
    rw [ultrametricPow_coe]
    have hpos : 0 < σ ^ n := pow_pos hσ₀ n
    constructor
    · intro h0
      exact absurd h0 hpos.ne'
    · rintro rfl
      rw [sub_self, order_zero] at h
      exact absurd h (ENat.top_ne_natCast n)

/-- Symmetry of `kappa`. -/
theorem kappa_symm [AddCommGroup R] (σ : ℝ) (f g : WordSeries ι R) :
    kappa σ f g = kappa σ g f := by
  rw [kappa_def, kappa_def, order_sub_comm]

/-- The strong ultrametric triangle inequality for `kappa` when `0 ≤ σ ≤ 1`. -/
theorem kappa_triangle_max [AddCommGroup R] {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (f g h : WordSeries ι R) : kappa σ f h ≤ max (kappa σ f g) (kappa σ g h) := by
  have hord : min (order (f - g)) (order (g - h)) ≤ order (f - h) := by
    simpa [sub_add_sub_cancel] using min_order_le_add (f - g) (g - h)
  have hpow := ultrametricPow_antitone hσ₀ hσ₁ hord
  rcases le_total (order (f - g)) (order (g - h)) with hle | hle
  · rw [min_eq_left hle] at hpow
    exact hpow.trans (le_max_left _ _)
  · rw [min_eq_right hle] at hpow
    exact hpow.trans (le_max_right _ _)

/-- The additive triangle inequality for `kappa` when `0 ≤ σ ≤ 1`. -/
theorem kappa_triangle [AddCommGroup R] {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (f g h : WordSeries ι R) : kappa σ f h ≤ kappa σ f g + kappa σ g h :=
  (kappa_triangle_max hσ₀ hσ₁ f g h).trans
    (max_le (le_add_of_nonneg_right (kappa_nonneg hσ₀ g h))
      (le_add_of_nonneg_left (kappa_nonneg hσ₀ f g)))

/-- For `0 < σ < 1`, `kappa σ f g ≤ σ ^ n` if and only if `(n : ℕ∞) ≤ order (f - g)`. -/
theorem kappa_le_pow_iff [AddCommGroup R] {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (f g : WordSeries ι R) (n : ℕ) :
    kappa σ f g ≤ σ ^ n ↔ (n : ℕ∞) ≤ order (f - g) := by
  constructor
  · intro hle
    rw [kappa_def] at hle
    cases h : order (f - g) with
    | top => exact le_top
    | coe m =>
      rw [h, ultrametricPow_coe] at hle
      exact ENat.natCast_le_natCast.mpr ((pow_le_pow_iff_right_of_lt_one₀ hσ₀ hσ₁).mp hle)
  · intro hle
    simpa [kappa_def] using ultrametricPow_antitone hσ₀.le hσ₁.le hle

/-- Over a ring, `kappa σ f g ≤ σ ^ n` if and only if `f - g ∈ filtration n`. -/
theorem kappa_le_pow_iff_mem_filtration [Ring R] {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (f g : WordSeries ι R) (n : ℕ) :
    kappa σ f g ≤ σ ^ n ↔ f - g ∈ filtration n :=
  (kappa_le_pow_iff hσ₀ hσ₁ f g n).trans (natCast_le_order_iff (f - g) n)

/-- Over a ring, a uniform filtration shift by `k` contracts `kappa` by a factor of `σ ^ k`. -/
theorem kappa_filtration_shift [Ring R] {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {f g f' g' : WordSeries ι R} (k : ℕ)
    (hshift : ∀ n : ℕ, f - g ∈ filtration n → f' - g' ∈ filtration (n + k)) :
    kappa σ f' g' ≤ σ ^ k * kappa σ f g := by
  have hord : (k : ℕ∞) + order (f - g) ≤ order (f' - g') := by
    cases h : order (f - g) with
    | top =>
      have hfg : f - g = 0 := (order_eq_top_iff (f - g)).mp h
      have hmem : ∀ m : ℕ, f' - g' ∈ filtration m := fun m ↦
        filtration_antitone (Nat.le_add_right m k) (hshift m (hfg ▸ (filtration m).zero_mem))
      have hf'g' : f' - g' = 0 := eq_zero_of_mem_filtration hmem
      simp [hf'g']
    | coe m =>
      have hm : f - g ∈ filtration m := (natCast_le_order_iff (f - g) m).mp (by rw [h])
      have hm' : f' - g' ∈ filtration (m + k) := hshift m hm
      have hle := (natCast_le_order_iff (f' - g') (m + k)).mpr hm'
      simpa [add_comm] using hle
  calc
    kappa σ f' g' = ultrametricPow σ (order (f' - g')) := rfl
    _ ≤ ultrametricPow σ ((k : ℕ∞) + order (f - g)) := ultrametricPow_antitone hσ₀ hσ₁ hord
    _ = σ ^ k * kappa σ f g := by
      rw [ultrametricPow_add, ultrametricPow_coe, kappa_def]

end Kappa

/-! ### Complete ultrametric space wrapper -/

section UltrametricSpace

/-- Type wrapper equipping `WordSeries ι R` with the `σ`-ultrametric distance `kappa σ`. -/
@[ext]
structure UltrametricWordSeries (σ : ℝ) (ι R : Type*) where
  mk ::
  /-- The underlying noncommutative formal word series. -/
  toWordSeries : WordSeries ι R

namespace UltrametricWordSeries

variable {σ : ℝ} {ι R : Type*}

/-- Equivalence between `WordSeries ι R` and `UltrametricWordSeries σ ι R`. -/
def ofWordSeries : WordSeries ι R ≃ UltrametricWordSeries σ ι R where
  toFun := mk
  invFun := toWordSeries
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem ofWordSeries_apply (f : WordSeries ι R) :
    (ofWordSeries (σ := σ) f) = mk f :=
  rfl

@[simp]
theorem ofWordSeries_symm_apply (x : UltrametricWordSeries σ ι R) :
    (ofWordSeries (σ := σ)).symm x = x.toWordSeries :=
  rfl

@[simp]
theorem toWordSeries_mk (f : WordSeries ι R) :
    (mk f : UltrametricWordSeries σ ι R).toWordSeries = f :=
  rfl

@[simp]
theorem mk_toWordSeries (x : UltrametricWordSeries σ ι R) :
    mk x.toWordSeries = x :=
  rfl

/-- Applying `toWordSeries` after `ofWordSeries` recovers the original series. -/
theorem toWordSeries_ofWordSeries (f : WordSeries ι R) :
    (ofWordSeries (σ := σ) f).toWordSeries = f :=
  rfl

/-- Applying `ofWordSeries` after `toWordSeries` recovers the original wrapped element. -/
theorem ofWordSeries_toWordSeries (x : UltrametricWordSeries σ ι R) :
    ofWordSeries x.toWordSeries = x :=
  rfl

/-- Any nonempty coefficient type yields a nonempty ultrametric word-series space. -/
instance instNonempty [Nonempty R] : Nonempty (UltrametricWordSeries σ ι R) :=
  ⟨mk (fun _ ↦ Classical.arbitrary R)⟩

variable (σ : ℝ) [AddCommGroup R] [Fact (0 < σ ∧ σ < 1)]

/-- Metric space structure on `UltrametricWordSeries σ ι R` induced by `kappa σ`. -/
instance instMetricSpace : MetricSpace (UltrametricWordSeries σ ι R) where
  dist x y := kappa σ x.toWordSeries y.toWordSeries
  dist_self x := kappa_self σ x.toWordSeries
  dist_comm x y := kappa_symm σ x.toWordSeries y.toWordSeries
  dist_triangle x y z :=
    kappa_triangle (Fact.out (p := 0 < σ ∧ σ < 1)).1.le
      (Fact.out (p := 0 < σ ∧ σ < 1)).2.le x.toWordSeries y.toWordSeries z.toWordSeries
  eq_of_dist_eq_zero h :=
    UltrametricWordSeries.ext ((kappa_eq_zero_iff (Fact.out (p := 0 < σ ∧ σ < 1)).1 _ _).mp h)

/-- Evaluation of the metric distance on `UltrametricWordSeries σ ι R`. -/
@[simp]
theorem dist_eq (x y : UltrametricWordSeries σ ι R) :
    dist x y = kappa σ x.toWordSeries y.toWordSeries :=
  rfl

/-- Ultrametric inequality instance on `UltrametricWordSeries σ ι R`. -/
instance instIsUltrametricDist : IsUltrametricDist (UltrametricWordSeries σ ι R) where
  dist_triangle_max x y z :=
    kappa_triangle_max (Fact.out (p := 0 < σ ∧ σ < 1)).1.le
      (Fact.out (p := 0 < σ ∧ σ < 1)).2.le x.toWordSeries y.toWordSeries z.toWordSeries

/-- Completeness of `UltrametricWordSeries σ ι R` under `kappa σ`. -/
instance instCompleteSpace : CompleteSpace (UltrametricWordSeries σ ι R) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hσ₀ : 0 < σ := (Fact.out (p := 0 < σ ∧ σ < 1)).1
  have hσ₁ : σ < 1 := (Fact.out (p := 0 < σ ∧ σ < 1)).2
  have hstab : ∀ n : ℕ, ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
      ∀ w : FreeMonoid ι, w.toList.length < n →
        coeff w (u j).toWordSeries = coeff w (u k).toWordSeries := by
    intro n
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (σ ^ n) (pow_pos hσ₀ n)
    refine ⟨N, fun j k hj hk w hw ↦ ?_⟩
    have hdist : kappa σ (u j).toWordSeries (u k).toWordSeries ≤ σ ^ n :=
      (hN j hj k hk).le
    have hord : (n : ℕ∞) ≤ order ((u j).toWordSeries - (u k).toWordSeries) :=
      (kappa_le_pow_iff hσ₀ hσ₁ _ _ n).mp hdist
    have hcoeff : coeff w ((u j).toWordSeries - (u k).toWordSeries) = 0 :=
      (le_order_iff _ _).mp hord w (Nat.cast_lt.mpr hw)
    rw [coeff_sub] at hcoeff
    exact sub_eq_zero.mp hcoeff
  let idx : FreeMonoid ι → ℕ := fun w ↦ Classical.choose (hstab (w.toList.length + 1))
  let lim : WordSeries ι R := WordSeries.mk fun w ↦ coeff w (u (idx w)).toWordSeries
  refine ⟨mk lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hσ₁
  let M := Classical.choose (hstab n)
  refine ⟨M, fun j hj ↦ ?_⟩
  have hM := Classical.choose_spec (hstab n)
  have hord : (n : ℕ∞) ≤ order ((u j).toWordSeries - lim) := by
    rw [le_order_iff]
    intro w hw
    rw [Nat.cast_lt] at hw
    have hidx := Classical.choose_spec (hstab (w.toList.length + 1))
    let k := max M (idx w)
    have hjk : coeff w (u j).toWordSeries = coeff w (u k).toWordSeries :=
      hM j k hj (le_max_left M (idx w)) w hw
    have hkw : coeff w (u k).toWordSeries = coeff w (u (idx w)).toWordSeries :=
      hidx k (idx w) (le_max_right M (idx w)) le_rfl w (Nat.lt_succ_self _)
    rw [coeff_sub, hjk, hkw, coeff_mk, sub_self]
  have hkappa : kappa σ (u j).toWordSeries lim ≤ σ ^ n :=
    (kappa_le_pow_iff hσ₀ hσ₁ _ _ n).mpr hord
  exact lt_of_le_of_lt hkappa hn

end UltrametricWordSeries

/-- The subspace of proper word series is closed in `UltrametricWordSeries σ ι R`. -/
theorem isClosed_isProper (σ : ℝ) {ι R : Type*} [Ring R] [Fact (0 < σ ∧ σ < 1)] :
    IsClosed {x : UltrametricWordSeries σ ι R | IsProper x.toWordSeries} := by
  have heq : {x : UltrametricWordSeries σ ι R | IsProper x.toWordSeries} =
      Metric.ball (UltrametricWordSeries.mk (0 : WordSeries ι R)) 1 := by
    ext x
    rw [Set.mem_ofPred_eq, Metric.mem_ball, UltrametricWordSeries.dist_eq,
      UltrametricWordSeries.toWordSeries_mk, kappa_def, sub_zero, isProper_iff_one_le_order]
    have hσ₀ : 0 < σ := (Fact.out (p := 0 < σ ∧ σ < 1)).1
    have hσ₁ : σ < 1 := (Fact.out (p := 0 < σ ∧ σ < 1)).2
    constructor
    · intro hx
      have hle := ultrametricPow_antitone hσ₀.le hσ₁.le hx
      rw [← Nat.cast_one, ultrametricPow_coe, pow_one] at hle
      exact hle.trans_lt hσ₁
    · intro hx
      by_contra hnot
      have hord : order x.toWordSeries = 0 := by
        cases ho : order x.toWordSeries with
        | top => exact absurd (ho ▸ le_top) hnot
        | coe n =>
          rw [ho, ← Nat.cast_one, Nat.cast_le] at hnot
          have hn : n = 0 := by omega
          rw [hn, Nat.cast_zero]
      rw [hord, ← Nat.cast_zero, ultrametricPow_coe, pow_zero] at hx
      exact hx.false
  rw [heq]
  exact IsUltrametricDist.isClosed_ball _ _

/-- The subtype of proper word series is complete in `UltrametricWordSeries σ ι R`. -/
instance completeSpace_isProper (σ : ℝ) {ι R : Type*} [Ring R] [Fact (0 < σ ∧ σ < 1)] :
    CompleteSpace {x : UltrametricWordSeries σ ι R | IsProper x.toWordSeries} :=
  (isClosed_isProper σ).completeSpace_coe

end UltrametricSpace

/-! ### Unbundled Banach contraction fixed-point theorems -/

section FixedPoints

/-- Every `α`-contraction (`0 ≤ α < 1`) with respect to `kappa σ` (`0 < σ < 1`) on
`WordSeries ι R` admits a unique fixed point. -/
theorem existsUnique_fixedPt_of_kappa_le {σ α : ℝ} {ι R : Type*} [AddCommGroup R]
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {T : WordSeries ι R → WordSeries ι R}
    (hT : ∀ f g, kappa σ (T f) (T g) ≤ α * kappa σ f g) :
    ∃! f : WordSeries ι R, T f = f := by
  have hσFact : Fact (0 < σ ∧ σ < 1) := ⟨⟨hσ₀, hσ₁⟩⟩
  let K : NNReal := ⟨α, hα₀⟩
  let T' : UltrametricWordSeries σ ι R → UltrametricWordSeries σ ι R :=
    fun x ↦ UltrametricWordSeries.mk (T x.toWordSeries)
  have hcontract : ContractingWith K T' := by
    refine ⟨Subtype.mk_lt_mk.mpr hα₁, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    exact hT x.toWordSeries y.toWordSeries
  refine ⟨(hcontract.fixedPoint T').toWordSeries, ?_, ?_⟩
  · exact congrArg UltrametricWordSeries.toWordSeries hcontract.fixedPoint_isFixedPt
  · intro g hg
    have hg' : Function.IsFixedPt T' (UltrametricWordSeries.mk g) := by
      ext w
      exact congrArg (coeff w) hg
    exact congrArg UltrametricWordSeries.toWordSeries (hcontract.fixedPoint_unique hg')

/-- Every `α`-contraction (`0 ≤ α < 1`) with respect to `kappa σ` (`0 < σ < 1`) that preserves
proper word series admits a unique proper fixed point. -/
theorem existsUnique_fixedPt_isProper_of_kappa_le {σ α : ℝ} {ι R : Type*} [Ring R]
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {T : WordSeries ι R → WordSeries ι R}
    (hproper : ∀ f, IsProper f → IsProper (T f))
    (hT : ∀ f g, IsProper f → IsProper g → kappa σ (T f) (T g) ≤ α * kappa σ f g) :
    ∃! f : WordSeries ι R, IsProper f ∧ T f = f := by
  have hσFact : Fact (0 < σ ∧ σ < 1) := ⟨⟨hσ₀, hσ₁⟩⟩
  let S := {x : UltrametricWordSeries σ ι R | IsProper x.toWordSeries}
  have h0 : (UltrametricWordSeries.mk (0 : WordSeries ι R)) ∈ S := by
    simp [S, isProper_iff]
  have hnonempty : Nonempty S := ⟨⟨UltrametricWordSeries.mk 0, h0⟩⟩
  let K : NNReal := ⟨α, hα₀⟩
  let T' : S → S := fun x ↦ ⟨UltrametricWordSeries.mk (T x.1.toWordSeries), hproper _ x.2⟩
  have hcontract : ContractingWith K T' := by
    refine ⟨Subtype.mk_lt_mk.mpr hα₁, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    exact hT x.1.toWordSeries y.1.toWordSeries x.2 y.2
  refine ⟨(hcontract.fixedPoint T').1.toWordSeries, ⟨(hcontract.fixedPoint T').2, ?_⟩, ?_⟩
  · exact congrArg (fun z : S ↦ z.1.toWordSeries) hcontract.fixedPoint_isFixedPt
  · rintro g ⟨hgprop, hgfix⟩
    have hgmem : UltrametricWordSeries.mk g ∈ S := by
      simpa [S] using hgprop
    have hg' : Function.IsFixedPt T' ⟨UltrametricWordSeries.mk g, hgmem⟩ := by
      apply Subtype.ext
      ext w
      exact congrArg (coeff w) hgfix
    exact congrArg (fun z : S ↦ z.1.toWordSeries) (hcontract.fixedPoint_unique hg')

end FixedPoints

/-! ### Concrete witnesses on `Fin 2` over `ℤ` -/

section Witnesses

/-- In `ℤ⟪z₀, z₁⟫`, the generator `X 0` has order `1`. -/
theorem order_X_zero : order (X (0 : Fin 2) : WordSeries (Fin 2) ℤ) = 1 :=
  order_X 0

/-- In `ℤ⟪z₀, z₁⟫`, the `1/2`-ultrametric distance between `X 0` and `X 1` equals `1 / 2`. -/
theorem kappa_half_X_zero_X_one :
    kappa (1 / 2 : ℝ) (X (0 : Fin 2) : WordSeries (Fin 2) ℤ) (X 1) = 1 / 2 := by
  have hord : order ((X (0 : Fin 2) : WordSeries (Fin 2) ℤ) - X 1) = 1 := by
    refine le_antisymm ?_ ?_
    · have hc : coeff (FreeMonoid.of (0 : Fin 2))
          ((X (0 : Fin 2) : WordSeries (Fin 2) ℤ) - X 1) ≠ 0 := by
        rw [coeff_sub, coeff_X, coeff_X]
        simp [FreeMonoid.of_injective.eq_iff]
      simpa using order_le hc
    · rw [le_order_iff]
      intro w hw
      have hlen : w.toList.length = 0 := by
        rw [← Nat.cast_one, Nat.cast_lt] at hw
        omega
      have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp hlen)
      rw [hw1, coeff_sub, coeff_X, coeff_X]
      simp [(FreeMonoid.of_ne_one _).symm]
  rw [kappa_def, hord, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ultrametricPow_coe, pow_one]

/-- The affine left-shift equation `1 + X 0 * f = f` admits a unique solution in `ℤ⟪z₀, z₁⟫`. -/
theorem existsUnique_fixedPt_one_add_X_zero_mul :
    ∃! f : WordSeries (Fin 2) ℤ, 1 + X (0 : Fin 2) * f = f := by
  refine existsUnique_fixedPt_of_kappa_le (σ := (1 / 2 : ℝ)) (α := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun f g ↦ ?_
  have hX0 : (X (0 : Fin 2) : WordSeries (Fin 2) ℤ) ∈ filtration 1 := by
    rw [← natCast_le_order_iff, Nat.cast_one, order_X]
  have hshift := kappa_filtration_shift (σ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (f := f) (g := g) (f' := 1 + X (0 : Fin 2) * f) (g' := 1 + X (0 : Fin 2) * g) 1
    fun n hn ↦ by
      have hsub : (1 + X (0 : Fin 2) * f) - (1 + X (0 : Fin 2) * g) =
          X (0 : Fin 2) * (f - g) := by
        rw [add_sub_add_left_eq_sub, ← mul_sub]
      rw [hsub, add_comm n 1]
      exact mul_mem_filtration hX0 hn
  simpa using hshift

/-- The quadratic Catalan equation `X 0 + f * f = f` admits a unique proper solution in
`ℤ⟪z₀, z₁⟫`. -/
theorem existsUnique_fixedPt_isProper_X_zero_add_sq :
    ∃! f : WordSeries (Fin 2) ℤ, IsProper f ∧ X (0 : Fin 2) + f * f = f := by
  refine existsUnique_fixedPt_isProper_of_kappa_le (σ := (1 / 2 : ℝ)) (α := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun f hf ↦ ?_) (fun f g hf hg ↦ ?_)
  · rw [isProper_iff] at hf ⊢
    rw [map_add, map_mul, constantCoeff_X, hf, mul_zero, zero_add]
  · have hf1 : f ∈ filtration 1 := by
      rw [← natCast_le_order_iff, Nat.cast_one, ← isProper_iff_one_le_order]
      exact hf
    have hg1 : g ∈ filtration 1 := by
      rw [← natCast_le_order_iff, Nat.cast_one, ← isProper_iff_one_le_order]
      exact hg
    have hshift := kappa_filtration_shift (σ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (f := f) (g := g) (f' := X (0 : Fin 2) + f * f) (g' := X (0 : Fin 2) + g * g) 1
      fun n hn ↦ by
        have hsub : (X (0 : Fin 2) + f * f) - (X (0 : Fin 2) + g * g) =
            f * (f - g) + (f - g) * g := by
          rw [add_sub_add_left_eq_sub, mul_sub, sub_mul, sub_add_sub_cancel]
        rw [hsub]
        exact (filtration (n + 1)).add_mem
          (by rw [add_comm n 1]; exact mul_mem_filtration hf1 hn)
          (mul_mem_filtration hn hg1)
    simpa using hshift

end Witnesses

end TauCeti.WordSeries
