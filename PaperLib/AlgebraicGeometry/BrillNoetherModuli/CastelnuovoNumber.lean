module

public import PaperLib.AlgebraicGeometry.Curves.BrillNoether
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import TauCeti.Combinatorics.Young.HookLength.Formula

/-!
# Castelnuovo's Extremal Genus Bound and Rectangular Hook-Length Enumerative Numbers

This module formalizes the extremal and enumerative numerical invariants governing opposite regimes
of Brill–Noether curve geometry:

1. **Castelnuovo's extremal genus number**: Euclidean quotient
   `AlgebraicGeometry.castelnuovoQuotient` and remainder
   `AlgebraicGeometry.castelnuovoRemainder` of `d - 1` upon division by `r - 1`,
   Castelnuovo's piecewise-quadratic genus bound `AlgebraicGeometry.castelnuovoNumber`, its
   Hilbert-function sum and doubled quadratic identities, low-degree vanishing threshold
   `castelnuovoNumber d r = 0 ↔ d ≤ r` (for `2 ≤ r`), plane-curve genus `(d - 1).choose 2`
   (`r = 2`),
   Halphen's space-curve bounds `(k - 1) ^ 2` and `k * (k - 1)` (`r = 3`), unit and `(r - 1)`-period
   step recurrences, monotonicity and discrete convexity in `d`, and antitonicity in `r`.
2. **Rectangular Young-tableau enumerative numbers and Kempf–Kleiman–Laksov degrees**:
   `AlgebraicGeometry.rectBrillNoetherNumber` (counting standard Young tableaux of
   `YoungDiagram.rectangle a b` via `TauCeti.standardCount`), cell arm/leg/hook lengths and the
   division-free superfactorial hook-length product on `YoungDiagram.rectangle`, the division-free
   and characteristic-zero field superfactorial formulas for `rectBrillNoetherNumber`, positivity,
   boundary evaluations, transpose symmetry, `AlgebraicGeometry.kempfKleimanLaksovNumber` with its
   Serre duality invariance at `brillNoetherNumber (g : ℤ) r d = 0`, Catalan specialization for
   `2 × k` and `k × 2` rectangles (minimal pencils `g = 2k, r = 1, d = k + 1`), and the `3 × 3`
   evaluation `rectBrillNoetherNumber 3 3 = 42` (`g = 9, r = 2, d = 8`).

## Main declarations

* `AlgebraicGeometry.castelnuovoQuotient`, `AlgebraicGeometry.castelnuovoRemainder`,
  `AlgebraicGeometry.castelnuovoNumber`: Euclidean parameters $m = \lfloor(d - 1)/(r - 1)\rfloor$,
  $\varepsilon = (d - 1) \bmod (r - 1)$, and Castelnuovo's extremal genus bound
  $\pi(d, r) = \binom{m}{2}(r - 1) + m\varepsilon$.
* `AlgebraicGeometry.castelnuovoNumber_eq_sum_Icc`,
  `AlgebraicGeometry.two_mul_cast_castelnuovoNumber`,
  `AlgebraicGeometry.two_mul_castelnuovoNumber`: Hilbert-function sum and doubled quadratic
  identities in $\mathbb{Z}$ and $\mathbb{N}$.
* `AlgebraicGeometry.castelnuovoNumber_eq_zero_iff`,
  `AlgebraicGeometry.castelnuovoNumber_pos_iff`,
  `AlgebraicGeometry.castelnuovoNumber_two`,
  `AlgebraicGeometry.castelnuovoNumber_two_mul_three`,
  `AlgebraicGeometry.castelnuovoNumber_two_mul_add_one_three`: low-degree vanishing characterization
  and specializations to plane curves ($r = 2$) and space curves ($r = 3$).
* `AlgebraicGeometry.castelnuovoNumber_add_one`,
  `AlgebraicGeometry.castelnuovoNumber_add_pred_rank`,
  `AlgebraicGeometry.monotone_castelnuovoNumber`,
  `AlgebraicGeometry.castelnuovoNumber_convex_diff`,
  `AlgebraicGeometry.castelnuovoNumber_anti_right`: step recurrences, degree monotonicity, discrete
  convexity of first differences, and projective-rank antitonicity.
* `AlgebraicGeometry.rectBrillNoetherNumber`, `AlgebraicGeometry.kempfKleimanLaksovNumber`:
  standard Young tableau count $N_{\mathrm{BN}}(a, b) = f^{\square_{a, b}}$ and Kempf–Kleiman–Laksov
  enumerative degree $N_{\mathrm{BN}}(r + 1, g + r - d)$.
* `AlgebraicGeometry.prod_hookLength_rectangle_mul_prod_factorial`,
  `AlgebraicGeometry.rectBrillNoetherNumber_mul_prod_factorial`,
  `AlgebraicGeometry.cast_rectBrillNoetherNumber_eq_div`: superfactorial hook product and
  superfactorial formulas for $N_{\mathrm{BN}}(a, b)$.
* `AlgebraicGeometry.rectBrillNoetherNumber_symm`,
  `AlgebraicGeometry.kempfKleimanLaksovNumber_serreDual`,
  `AlgebraicGeometry.rectBrillNoetherNumber_two_left`,
  `AlgebraicGeometry.rectBrillNoetherNumber_two_right`,
  `AlgebraicGeometry.kempfKleimanLaksovNumber_pencil_catalan`,
  `AlgebraicGeometry.rectBrillNoetherNumber_three_three`: transpose and Serre-duality symmetries,
  Catalan pencil specialization, and $N_{\mathrm{BN}}(3, 3) = 42$.
-/

@[expose] public section

open Finset

namespace AlgebraicGeometry

/-! ### Castelnuovo's extremal genus number and piecewise-quadratic identities -/

section CastelnuovoNumber

/-- The **Castelnuovo Euclidean quotient** $m(d, r) := \lfloor (d - 1) / (r - 1) \rfloor \in
\mathbb{N}$ associated to degree $d$ and projective rank $r$. Here $2 \le r$ guards positivity of
the divisor $r - 1 > 0$, while $1 \le d$ guards untruncated subtraction $d - 1$ (at $d = 0$,
clamping $0 - 1 = 0$ agrees with the convention $m(0, r) = 0$). -/
def castelnuovoQuotient (d r : ℕ) : ℕ :=
  (d - 1) / (r - 1)

/-- Explicit floor-division formula for `AlgebraicGeometry.castelnuovoQuotient`. -/
theorem castelnuovoQuotient_def (d r : ℕ) :
    castelnuovoQuotient d r = (d - 1) / (r - 1) :=
  rfl

/-- The **Castelnuovo Euclidean remainder** $\varepsilon(d, r) := (d - 1) \bmod (r - 1) \in
\mathbb{N}$ associated to degree $d$ and projective rank $r$. When $2 \le r$, $\varepsilon(d, r)$
lies in $\{0, \dots, r - 2\}$, and at $d = 0$ clamping $0 - 1 = 0$ gives
$\varepsilon(0, r) = 0$. -/
def castelnuovoRemainder (d r : ℕ) : ℕ :=
  (d - 1) % (r - 1)

/-- Explicit modulo formula for `AlgebraicGeometry.castelnuovoRemainder`. -/
theorem castelnuovoRemainder_def (d r : ℕ) :
    castelnuovoRemainder d r = (d - 1) % (r - 1) :=
  rfl

/-- **Castelnuovo's extremal genus number**
$\pi(d, r) := \binom{m}{2}(r - 1) + m\varepsilon \in \mathbb{N}$, where
$m = \lfloor (d - 1)/(r - 1) \rfloor$ and $\varepsilon = (d - 1) \bmod (r - 1)$. For $2 \le r$ and
$d \ge r$, $\pi(d, r)$ bounds the arithmetic genus of any integral nondegenerate curve of degree $d$
in $\mathbb{P}^r$ admitting a birational $g^r_d$. -/
def castelnuovoNumber (d r : ℕ) : ℕ :=
  (castelnuovoQuotient d r).choose 2 * (r - 1) +
    castelnuovoQuotient d r * castelnuovoRemainder d r

/-- Explicit piecewise-quadratic formula for `AlgebraicGeometry.castelnuovoNumber`. -/
theorem castelnuovoNumber_def (d r : ℕ) :
    castelnuovoNumber d r =
      (castelnuovoQuotient d r).choose 2 * (r - 1) +
        castelnuovoQuotient d r * castelnuovoRemainder d r :=
  rfl

@[simp, grind =]
theorem castelnuovoQuotient_zero_left (r : ℕ) :
    castelnuovoQuotient 0 r = 0 := by
  simp [castelnuovoQuotient_def]

@[simp, grind =]
theorem castelnuovoQuotient_one_left (r : ℕ) :
    castelnuovoQuotient 1 r = 0 := by
  simp [castelnuovoQuotient_def]

@[simp, grind =]
theorem castelnuovoRemainder_zero_left (r : ℕ) :
    castelnuovoRemainder 0 r = 0 := by
  simp [castelnuovoRemainder_def]

@[simp, grind =]
theorem castelnuovoRemainder_one_left (r : ℕ) :
    castelnuovoRemainder 1 r = 0 := by
  simp [castelnuovoRemainder_def]

@[simp, grind =]
theorem castelnuovoNumber_zero_left (r : ℕ) :
    castelnuovoNumber 0 r = 0 := by
  simp [castelnuovoNumber_def]

@[simp, grind =]
theorem castelnuovoNumber_one_left (r : ℕ) :
    castelnuovoNumber 1 r = 0 := by
  simp [castelnuovoNumber_def]

/-- For $d < r$ (so $d - 1 < r - 1$ for $d \ge 1$, and $0 - 1 = 0 < r - 1$ for $d = 0$ with
$2 \le r$), the Euclidean quotient $m(d, r) = \lfloor(d - 1)/(r - 1)\rfloor$ vanishes. -/
theorem castelnuovoQuotient_eq_zero_of_lt {d r : ℕ} (hr : 2 ≤ r) (hd : d < r) :
    castelnuovoQuotient d r = 0 := by
  rcases d with _ | d
  · simp
  · rw [castelnuovoQuotient_def, Nat.add_sub_cancel]
    exact Nat.div_eq_of_lt (by omega)

/-- At $d = r$ with $2 \le r$, the Euclidean quotient $m(r, r) = (r - 1)/(r - 1)$ equals $1$ and
the Euclidean remainder $\varepsilon(r, r) = (r - 1) \bmod (r - 1)$ equals $0$. -/
theorem castelnuovoQuotient_self_and_remainder {r : ℕ} (hr : 2 ≤ r) :
    castelnuovoQuotient r r = 1 ∧ castelnuovoRemainder r r = 0 := by
  refine ⟨?_, ?_⟩
  · rw [castelnuovoQuotient_def]
    exact Nat.div_self (by omega)
  · rw [castelnuovoRemainder_def, Nat.mod_self]

/-- For $2 \le r$ and $d < r$, the Euclidean remainder $\varepsilon(d, r)$ equals $d - 1$
(untruncated for $1 \le d < r$, and $0$ at $d = 0$). -/
theorem castelnuovoRemainder_eq_sub_one_of_lt {d r : ℕ} (hr : 2 ≤ r) (hd : d < r) :
    castelnuovoRemainder d r = d - 1 := by
  rcases d with _ | d
  · simp
  · rw [castelnuovoRemainder_def, Nat.add_sub_cancel]
    exact Nat.mod_eq_of_lt (by omega)

/-- **Euclidean division identity** for `castelnuovoQuotient` and `castelnuovoRemainder`:
$d - 1 = m(d, r)(r - 1) + \varepsilon(d, r)$ for all $d, r \in \mathbb{N}$ (when $2 \le r$ and
$1 \le d$, this is the genuine Euclidean decomposition of $d - 1$ upon division by $r - 1 > 0$). -/
theorem castelnuovoQuotient_mul_add_remainder (d r : ℕ) :
    castelnuovoQuotient d r * (r - 1) + castelnuovoRemainder d r = d - 1 := by
  rw [castelnuovoQuotient_def, castelnuovoRemainder_def]
  exact Nat.div_add_mod' (d - 1) (r - 1)

/-- When $2 \le r$ (so the divisor $r - 1$ is strictly positive), the remainder
$\varepsilon(d, r) = (d - 1) \bmod (r - 1)$ satisfies $\varepsilon(d, r) < r - 1$. -/
theorem castelnuovoRemainder_lt (d : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    castelnuovoRemainder d r < r - 1 := by
  rw [castelnuovoRemainder_def]
  exact Nat.mod_lt (d - 1) (by omega)

/-- Combined **Euclidean division specification** for $2 \le r$:
$d - 1 = m(d, r)(r - 1) + \varepsilon(d, r)$ with $0 \le \varepsilon(d, r) < r - 1$. -/
theorem castelnuovoQuotient_mul_add_remainder_and_lt (d : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    castelnuovoQuotient d r * (r - 1) + castelnuovoRemainder d r = d - 1 ∧
      castelnuovoRemainder d r < r - 1 :=
  ⟨castelnuovoQuotient_mul_add_remainder d r, castelnuovoRemainder_lt d hr⟩

private lemma two_mul_choose_two_nat (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_sub_cancel]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel] at ih
      linarith

private lemma sum_Icc_sub (m : ℕ) : ∑ j ∈ Icc 1 m, (m - j) = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [hsplit, sum_insert (by simp)]
    simp only [Nat.sub_self, zero_add]
    have hrew : ∑ j ∈ Icc 1 m, (m + 1 - j) = ∑ j ∈ Icc 1 m, ((m - j) + 1) :=
      sum_congr rfl fun j hj ↦ by
        rw [mem_Icc] at hj
        omega
    rw [hrew, sum_add_distrib, ih, sum_const, Nat.card_Icc, Nat.choose_succ_succ,
      Nat.choose_one_right]
    have hm : m + 1 - 1 = m := by omega
    rw [hm, smul_eq_mul, mul_one, add_comm]

/-- **Hilbert-function sum identity for Castelnuovo's number**: for all $d, r \in \mathbb{N}$
(in particular for $2 \le r$ and $1 \le d$, where $r - 1 > 0$ and $d - 1$ is untruncated),
$\pi(d, r) = \sum_{j = 1}^{m} ((d - 1) - j(r - 1))$, with each summand for $1 \le j \le m$
untruncated since $j(r - 1) \le m(r - 1) \le d - 1$. -/
theorem castelnuovoNumber_eq_sum_Icc (d r : ℕ) :
    castelnuovoNumber d r =
      ∑ j ∈ Icc 1 (castelnuovoQuotient d r), ((d - 1) - j * (r - 1)) := by
  have heuc := castelnuovoQuotient_mul_add_remainder d r
  have hcongr : ∑ j ∈ Icc 1 (castelnuovoQuotient d r), ((d - 1) - j * (r - 1)) =
      ∑ j ∈ Icc 1 (castelnuovoQuotient d r),
        ((castelnuovoQuotient d r - j) * (r - 1) + castelnuovoRemainder d r) := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_Icc] at hj
    have hmul : j * (r - 1) ≤ castelnuovoQuotient d r * (r - 1) :=
      Nat.mul_le_mul_right (r - 1) hj.2
    have hsub : (castelnuovoQuotient d r - j) * (r - 1) =
        castelnuovoQuotient d r * (r - 1) - j * (r - 1) :=
      Nat.sub_mul _ _ _
    omega
  rw [hcongr, sum_add_distrib, ← sum_mul, sum_Icc_sub, sum_const, Nat.card_Icc]
  have hcard : castelnuovoQuotient d r + 1 - 1 = castelnuovoQuotient d r := by omega
  rw [hcard, smul_eq_mul, castelnuovoNumber_def]

/-- **Doubled quadratic identity in $\mathbb{Z}$**: for every $r \ge 2$ and $d \ge 1$,
$2\pi(d, r) = m((d - 1) + \varepsilon - (r - 1))$ in $\mathbb{Z}$ without sign truncation
(including $1 \le d < r$, where $m = 0$ and $(d - 1) + \varepsilon - (r - 1)$ may be negative). -/
theorem two_mul_cast_castelnuovoNumber {d r : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    2 * (castelnuovoNumber d r : ℤ) =
      (castelnuovoQuotient d r : ℤ) *
        ((d : ℤ) - 1 + castelnuovoRemainder d r - (r - 1)) := by
  have heuc := castelnuovoQuotient_mul_add_remainder d r
  have h2 := two_mul_choose_two_nat (castelnuovoQuotient d r)
  have hcast_d : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  have hcast_r : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  have heucZ : (castelnuovoQuotient d r : ℤ) * ((r : ℤ) - 1) + castelnuovoRemainder d r =
      (d : ℤ) - 1 := by
    have h := congrArg (Nat.cast (R := ℤ)) heuc
    push_cast at h
    rw [hcast_r, hcast_d] at h
    exact h
  rw [castelnuovoNumber_def]
  rcases eq_or_lt_of_le (Nat.zero_le (castelnuovoQuotient d r)) with hm0 | hmpos
  · rw [← hm0]
    simp
  · have hcast_m : ((castelnuovoQuotient d r - 1 : ℕ) : ℤ) =
        (castelnuovoQuotient d r : ℤ) - 1 := by omega
    have h2Z : 2 * ((castelnuovoQuotient d r).choose 2 : ℤ) =
        (castelnuovoQuotient d r : ℤ) * ((castelnuovoQuotient d r : ℤ) - 1) := by
      have h := congrArg (Nat.cast (R := ℤ)) h2
      push_cast at h
      rw [hcast_m] at h
      exact h
    push_cast
    rw [hcast_r]
    linear_combination (r - 1 : ℤ) * h2Z + (castelnuovoQuotient d r : ℤ) * heucZ

/-- **Doubled quadratic identity in $\mathbb{N}$**: for $2 \le r$ and $1 \le d$,
$2\pi(d, r) = m((d - 1) + \varepsilon - (r - 1))$ holds in $\mathbb{N}$ (when $d \ge r$, the
second factor $(d - 1) + \varepsilon - (r - 1)$ is untruncated; when $1 \le d < r$, $m = 0$ so both
sides vanish). -/
theorem two_mul_castelnuovoNumber {d r : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    2 * castelnuovoNumber d r =
      castelnuovoQuotient d r * ((d - 1) + castelnuovoRemainder d r - (r - 1)) := by
  by_cases hdr : r ≤ d
  · have hsub : r - 1 ≤ (d - 1) + castelnuovoRemainder d r := by omega
    have hZ := two_mul_cast_castelnuovoNumber hr hd
    have hcast : ((2 * castelnuovoNumber d r : ℕ) : ℤ) =
        ((castelnuovoQuotient d r * ((d - 1) + castelnuovoRemainder d r - (r - 1)) : ℕ) : ℤ) := by
      push_cast [hsub, hd, (by omega : 1 ≤ r)]
      exact hZ
    exact Int.ofNat.inj hcast
  · have hq : castelnuovoQuotient d r = 0 := castelnuovoQuotient_eq_zero_of_lt hr (by omega)
    rw [castelnuovoNumber_def, hq]
    simp

/-- **Low-degree vanishing**: for $2 \le r$ and $d \le r$, $\pi(d, r) = 0$. -/
@[simp, grind =]
theorem castelnuovoNumber_eq_zero_of_le {d r : ℕ} (hr : 2 ≤ r) (hd : d ≤ r) :
    castelnuovoNumber d r = 0 := by
  rcases lt_or_eq_of_le hd with hlt | rfl
  · rw [castelnuovoNumber_def, castelnuovoQuotient_eq_zero_of_lt hr hlt]
    simp
  · obtain ⟨hq, hrem⟩ := castelnuovoQuotient_self_and_remainder hr
    rw [castelnuovoNumber_def, hq, hrem]
    simp

/-- At $d = r$ ($r \ge 2$), $\pi(r, r) = 0$ (rational normal curves of degree $r$ in $\mathbb{P}^r$
have genus $0$). -/
@[grind =]
theorem castelnuovoNumber_self {r : ℕ} (hr : 2 ≤ r) :
    castelnuovoNumber r r = 0 :=
  castelnuovoNumber_eq_zero_of_le hr le_rfl

/-- **Threshold value**: for every $r \ge 2$, $\pi(r + 1, r) = 1$ (elliptic normal curves of degree
$r + 1$ in $\mathbb{P}^r$). -/
@[simp, grind =]
theorem castelnuovoNumber_succ_self {r : ℕ} (hr : 2 ≤ r) :
    castelnuovoNumber (r + 1) r = 1 := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · decide
  · have hsub : r + 1 - 1 = 1 * (r - 1) + 1 := by omega
    have hq : castelnuovoQuotient (r + 1) r = 1 := by
      rw [castelnuovoQuotient_def, hsub, mul_comm,
        Nat.mul_add_div (by omega : 0 < r - 1), Nat.div_eq_of_lt (by omega : 1 < r - 1)]
    have hrem : castelnuovoRemainder (r + 1) r = 1 := by
      rw [castelnuovoRemainder_def, hsub, mul_comm,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < r - 1)]
    rw [castelnuovoNumber_def, hq, hrem]
    simp

/-- **Sharp vanishing criterion**: for $2 \le r$ and any $d \in \mathbb{N}$,
$\pi(d, r) = 0$ if and only if $d \le r$. -/
theorem castelnuovoNumber_eq_zero_iff {d r : ℕ} (hr : 2 ≤ r) :
    castelnuovoNumber d r = 0 ↔ d ≤ r := by
  refine ⟨fun h0 ↦ ?_, castelnuovoNumber_eq_zero_of_le hr⟩
  by_contra hgt
  have hdr : r + 1 ≤ d := by omega
  have heuc := castelnuovoQuotient_mul_add_remainder d r
  have hrem := castelnuovoRemainder_lt d hr
  have hm1 : 1 ≤ castelnuovoQuotient d r := by
    by_contra hm0
    have hmz : castelnuovoQuotient d r = 0 := by omega
    rw [hmz, zero_mul, zero_add] at heuc
    omega
  rcases eq_or_lt_of_le hm1 with hm_eq | hm2
  · rw [castelnuovoNumber_def, ← hm_eq, show (1 : ℕ).choose 2 = 0 from rfl, zero_mul,
      zero_add, one_mul] at h0
    rw [← hm_eq, one_mul, h0, add_zero] at heuc
    omega
  · obtain ⟨k, hk⟩ : ∃ k, castelnuovoQuotient d r = k + 2 := ⟨castelnuovoQuotient d r - 2, by omega⟩
    have hch : 1 ≤ (castelnuovoQuotient d r).choose 2 := by
      rw [hk, Nat.choose_succ_succ, Nat.choose_one_right]
      omega
    have hmul : 1 ≤ (castelnuovoQuotient d r).choose 2 * (r - 1) :=
      Nat.mul_le_mul hch (by omega : 1 ≤ r - 1)
    rw [castelnuovoNumber_def] at h0
    omega

/-- **Strict positivity criterion**: for $2 \le r$ and any $d \in \mathbb{N}$,
$0 < \pi(d, r)$ if and only if $r < d$. -/
theorem castelnuovoNumber_pos_iff {d r : ℕ} (hr : 2 ≤ r) :
    0 < castelnuovoNumber d r ↔ r < d := by
  rw [Nat.pos_iff_ne_zero, not_iff_comm, not_lt]
  exact (castelnuovoNumber_eq_zero_iff hr).symm

/-- At $r = 2$, the Castelnuovo quotient is $m(d, 2) = d - 1$ for every $d \in \mathbb{N}$. -/
@[simp, grind =]
theorem castelnuovoQuotient_two (d : ℕ) :
    castelnuovoQuotient d 2 = d - 1 := by
  simp [castelnuovoQuotient_def]

/-- At $r = 2$, the Castelnuovo remainder $\varepsilon(d, 2)$ vanishes for every
$d \in \mathbb{N}$. -/
@[simp, grind =]
theorem castelnuovoRemainder_two (d : ℕ) :
    castelnuovoRemainder d 2 = 0 := by
  rw [castelnuovoRemainder_def]
  exact Nat.mod_one (d - 1)

/-- **Plane-curve degree–genus specialization**: at projective rank $r = 2$,
$\pi(d, 2) = \binom{d - 1}{2}$ for every $d \in \mathbb{N}$, recovering the arithmetic genus
$\frac{1}{2}(d - 1)(d - 2)$ of a smooth plane curve of degree $d \ge 1$. -/
@[simp, grind =]
theorem castelnuovoNumber_two (d : ℕ) :
    castelnuovoNumber d 2 = (d - 1).choose 2 := by
  simp [castelnuovoNumber_def]

/-- **Halphen's even-degree space-curve bound**: at projective rank $r = 3$, for every $k \ge 1$,
$\pi(2k, 3) = (k - 1)^2$ (while $\pi(0, 3) = 0$ by `castelnuovoNumber_zero_left`, guarding clamping
at $k = 0$). -/
theorem castelnuovoNumber_two_mul_three {k : ℕ} (hk : 1 ≤ k) :
    castelnuovoNumber (2 * k) 3 = (k - 1) ^ 2 := by
  have hd_eq : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  have hq : castelnuovoQuotient (2 * k) 3 = k - 1 := by
    rw [castelnuovoQuotient_def, show (3 : ℕ) - 1 = 2 from rfl, hd_eq,
      Nat.mul_add_div (by omega : 0 < 2), Nat.div_eq_of_lt (by omega : 1 < 2), add_zero]
  have hr : castelnuovoRemainder (2 * k) 3 = 1 := by
    rw [castelnuovoRemainder_def, show (3 : ℕ) - 1 = 2 from rfl, hd_eq,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2)]
  rw [castelnuovoNumber_def, hq, hr, show (3 : ℕ) - 1 = 2 from rfl, mul_comm _ 2,
    two_mul_choose_two_nat, mul_one]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub]
    zify [hk, (by omega : 2 ≤ k)]
    ring

/-- **Halphen's odd-degree space-curve bound**: at projective rank $r = 3$, for every
$k \in \mathbb{N}$, $\pi(2k + 1, 3) = k(k - 1)$. -/
theorem castelnuovoNumber_two_mul_add_one_three (k : ℕ) :
    castelnuovoNumber (2 * k + 1) 3 = k * (k - 1) := by
  have hq : castelnuovoQuotient (2 * k + 1) 3 = k := by
    rw [castelnuovoQuotient_def, Nat.add_sub_cancel, show (3 : ℕ) - 1 = 2 from rfl,
      Nat.mul_div_right k (by omega : 0 < 2)]
  have hr : castelnuovoRemainder (2 * k + 1) 3 = 0 := by
    rw [castelnuovoRemainder_def, Nat.add_sub_cancel, show (3 : ℕ) - 1 = 2 from rfl,
      Nat.mul_mod_right]
  rw [castelnuovoNumber_def, hq, hr, show (3 : ℕ) - 1 = 2 from rfl, mul_zero, add_zero,
    mul_comm _ 2, two_mul_choose_two_nat]

/-- **Unit-step degree recurrence**: for $2 \le r$ and $1 \le d$,
$\pi(d + 1, r) = \pi(d, r) + \lfloor (d - 1) / (r - 1) \rfloor$. -/
theorem castelnuovoNumber_add_one {d r : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    castelnuovoNumber (d + 1) r = castelnuovoNumber d r + castelnuovoQuotient d r := by
  have heuc := castelnuovoQuotient_mul_add_remainder d r
  have hrem_lt := castelnuovoRemainder_lt d hr
  have hd_eq : d + 1 - 1 = castelnuovoQuotient d r * (r - 1) + (castelnuovoRemainder d r + 1) := by
    omega
  have hle : castelnuovoRemainder d r + 1 ≤ r - 1 := hrem_lt
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hq : castelnuovoQuotient (d + 1) r = castelnuovoQuotient d r := by
      rw [castelnuovoQuotient_def, hd_eq, mul_comm,
        Nat.mul_add_div (by omega : 0 < r - 1), Nat.div_eq_of_lt hlt, add_zero]
    have hr' : castelnuovoRemainder (d + 1) r = castelnuovoRemainder d r + 1 := by
      rw [castelnuovoRemainder_def, hd_eq, mul_comm,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [castelnuovoNumber_def, castelnuovoNumber_def, hq, hr']
    ring
  · have hd_mul : d + 1 - 1 = (castelnuovoQuotient d r + 1) * (r - 1) := by
      rw [hd_eq, heq]
      ring
    have hq : castelnuovoQuotient (d + 1) r = castelnuovoQuotient d r + 1 := by
      rw [castelnuovoQuotient_def, hd_mul, Nat.mul_div_cancel _ (by omega : 0 < r - 1)]
    have hr' : castelnuovoRemainder (d + 1) r = 0 := by
      rw [castelnuovoRemainder_def, hd_mul, Nat.mul_mod_left]
    rw [castelnuovoNumber_def, castelnuovoNumber_def, hq, hr', Nat.choose_succ_succ,
      Nat.choose_one_right, mul_zero, add_zero, ← heq]
    ring

/-- **$(r - 1)$-period degree recurrence**: for $2 \le r$ and $1 \le d$,
$\pi(d + (r - 1), r) = \pi(d, r) + (d - 1)$. -/
theorem castelnuovoNumber_add_pred_rank {d r : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    castelnuovoNumber (d + (r - 1)) r = castelnuovoNumber d r + (d - 1) := by
  have heuc := castelnuovoQuotient_mul_add_remainder d r
  have hd_eq : d + (r - 1) - 1 = (d - 1) + (r - 1) := by omega
  have hq : castelnuovoQuotient (d + (r - 1)) r = castelnuovoQuotient d r + 1 := by
    rw [castelnuovoQuotient_def, hd_eq, Nat.add_div_right _ (by omega : 0 < r - 1),
      ← castelnuovoQuotient_def]
  have hr' : castelnuovoRemainder (d + (r - 1)) r = castelnuovoRemainder d r := by
    rw [castelnuovoRemainder_def, hd_eq, Nat.add_mod_right, ← castelnuovoRemainder_def]
  rw [castelnuovoNumber_def, castelnuovoNumber_def, hq, hr', Nat.choose_succ_succ,
    Nat.choose_one_right]
  linarith

/-- Monotonicity of `castelnuovoQuotient · r` in the degree $d$ for every $r \in \mathbb{N}$. -/
theorem monotone_castelnuovoQuotient (r : ℕ) :
    Monotone fun d ↦ castelnuovoQuotient d r :=
  fun d₁ d₂ hd ↦ by
    change castelnuovoQuotient d₁ r ≤ castelnuovoQuotient d₂ r
    rw [castelnuovoQuotient_def, castelnuovoQuotient_def]
    exact Nat.div_le_div_right (by omega)

/-- **Degree monotonicity**: for $2 \le r$, $d \mapsto \pi(d, r)$ is nondecreasing on
$\mathbb{N}$. -/
theorem monotone_castelnuovoNumber {r : ℕ} (hr : 2 ≤ r) :
    Monotone fun d ↦ castelnuovoNumber d r := by
  refine monotone_nat_of_le_succ fun d ↦ ?_
  rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
  · simp
  · rw [castelnuovoNumber_add_one hr hd]
    exact Nat.le_add_right _ _

/-- **First-difference formula**: for $2 \le r$ and $1 \le d$,
$\pi(d + 1, r) - \pi(d, r) = \lfloor (d - 1)/(r - 1) \rfloor$. -/
theorem castelnuovoNumber_add_one_sub {d r : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    castelnuovoNumber (d + 1) r - castelnuovoNumber d r = castelnuovoQuotient d r := by
  rw [castelnuovoNumber_add_one hr hd, Nat.add_sub_cancel_left]

/-- **Discrete convexity of $\pi(d, r)$ in $d$**: for $2 \le r$ and $1 \le d$, the first
differences of $d \mapsto \pi(d, r)$ are nondecreasing:
$\pi(d + 1, r) - \pi(d, r) \le \pi(d + 2, r) - \pi(d + 1, r)$. -/
theorem castelnuovoNumber_convex_diff {d r : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    castelnuovoNumber (d + 1) r - castelnuovoNumber d r ≤
      castelnuovoNumber (d + 2) r - castelnuovoNumber (d + 1) r := by
  rw [castelnuovoNumber_add_one_sub hr hd,
    show d + 2 = (d + 1) + 1 by omega,
    castelnuovoNumber_add_one_sub hr (by omega : 1 ≤ d + 1)]
  exact monotone_castelnuovoQuotient r (Nat.le_succ d)

/-- **Projective-rank antitonicity**: for $2 \le r_1 \le r_2$ and every $d \in \mathbb{N}$,
$\pi(d, r_2) \le \pi(d, r_1)$. -/
theorem castelnuovoNumber_anti_right {d r₁ r₂ : ℕ} (hr₁ : 2 ≤ r₁) (hr : r₁ ≤ r₂) :
    castelnuovoNumber d r₂ ≤ castelnuovoNumber d r₁ := by
  rw [castelnuovoNumber_eq_sum_Icc d r₂, castelnuovoNumber_eq_sum_Icc d r₁]
  have hq : castelnuovoQuotient d r₂ ≤ castelnuovoQuotient d r₁ := by
    rw [castelnuovoQuotient_def, castelnuovoQuotient_def]
    exact Nat.div_le_div_left (by omega : r₁ - 1 ≤ r₂ - 1) (by omega : 0 < r₁ - 1)
  have hsub : Icc 1 (castelnuovoQuotient d r₂) ⊆ Icc 1 (castelnuovoQuotient d r₁) :=
    fun j hj ↦ by
      rw [mem_Icc] at hj ⊢
      exact ⟨hj.1, hj.2.trans hq⟩
  calc
    ∑ j ∈ Icc 1 (castelnuovoQuotient d r₂), ((d - 1) - j * (r₂ - 1))
      ≤ ∑ j ∈ Icc 1 (castelnuovoQuotient d r₂), ((d - 1) - j * (r₁ - 1)) := by
        refine sum_le_sum fun j _ ↦ ?_
        have hmul : j * (r₁ - 1) ≤ j * (r₂ - 1) := Nat.mul_le_mul_left j (by omega)
        omega
    _ ≤ ∑ j ∈ Icc 1 (castelnuovoQuotient d r₁), ((d - 1) - j * (r₁ - 1)) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _

end CastelnuovoNumber

/-! ### Rectangular Young-tableau enumerative numbers and Kempf–Kleiman–Laksov degrees -/

section KempfKleimanLaksov

/-- The **rectangular Brill–Noether enumerative number** $N_{\mathrm{BN}}(a, b) :=
f^{\square_{a, b}} \in \mathbb{N}$, defined as the number `TauCeti.standardCount` of standard Young
tableaux of the $a \times b$ rectangular diagram `YoungDiagram.rectangle a b`. -/
noncomputable def rectBrillNoetherNumber (a b : ℕ) : ℕ :=
  TauCeti.standardCount (YoungDiagram.rectangle a b)

/-- Explicit standard-tableau count formula for `AlgebraicGeometry.rectBrillNoetherNumber`. -/
theorem rectBrillNoetherNumber_def (a b : ℕ) :
    rectBrillNoetherNumber a b = TauCeti.standardCount (YoungDiagram.rectangle a b) :=
  rfl

/-- The **Kempf–Kleiman–Laksov enumerative degree**
$N_{\mathrm{KKL}}(g, r, d) := N_{\mathrm{BN}}(r + 1, g + r - d) \in \mathbb{N}$ of the variety
$G^r_d(X)$ of linear series on a general curve of genus $g$ when $\rho(g, r, d) = 0$ and
$d \le g + r$ (where $d \le g + r$ guards untruncated subtraction $g + r - d$). -/
noncomputable def kempfKleimanLaksovNumber (g r d : ℕ) : ℕ :=
  rectBrillNoetherNumber (r + 1) (g + r - d)

/-- Explicit rectangular Brill–Noether formula for `AlgebraicGeometry.kempfKleimanLaksovNumber`. -/
theorem kempfKleimanLaksovNumber_def (g r d : ℕ) :
    kempfKleimanLaksovNumber g r d = rectBrillNoetherNumber (r + 1) (g + r - d) :=
  rfl

/-- When $d \le g + r$ and $\rho(g, r, d) = 0$, the rectangular shape
$\square_{r + 1,\, g + r - d}$ has size $(r + 1)(g + r - d) = g$. -/
theorem mul_eq_genus_of_brillNoetherNumber_eq_zero {g r d : ℕ}
    (hd : d ≤ g + r) (hrho : brillNoetherNumber (g : ℤ) r d = 0) :
    (r + 1) * (g + r - d) = g := by
  rw [brillNoetherNumber_def] at hrho
  zify [hd]
  linarith

/-- For every cell $c = (i, j) \in \square_{a, b}$, the arm length in `YoungDiagram.rectangle a b`
equals $b - 1 - j$. -/
theorem armLength_rectangle {a b : ℕ} {c : ℕ × ℕ} (hc : c ∈ YoungDiagram.rectangle a b) :
    (YoungDiagram.rectangle a b).armLength c = b - 1 - c.2 := by
  obtain ⟨hi, hj⟩ := YoungDiagram.mem_rectangle_iff.mp hc
  rw [YoungDiagram.armLength_def, YoungDiagram.rowLen_rectangle, ite_eq_left hi]
  omega

/-- For every cell $c = (i, j) \in \square_{a, b}$, the leg length in `YoungDiagram.rectangle a b`
equals $a - 1 - i$. -/
theorem legLength_rectangle {a b : ℕ} {c : ℕ × ℕ} (hc : c ∈ YoungDiagram.rectangle a b) :
    (YoungDiagram.rectangle a b).legLength c = a - 1 - c.1 := by
  obtain ⟨hi, hj⟩ := YoungDiagram.mem_rectangle_iff.mp hc
  rw [YoungDiagram.legLength_def, YoungDiagram.colLen_rectangle,
    YoungDiagram.detColProfile_of_lt hj]
  omega

/-- For every cell $c = (i, j) \in \square_{a, b}$, the hook length in `YoungDiagram.rectangle a b`
equals $a + b - 1 - i - j$. -/
theorem hookLength_rectangle {a b : ℕ} {c : ℕ × ℕ} (hc : c ∈ YoungDiagram.rectangle a b) :
    (YoungDiagram.rectangle a b).hookLength c = a + b - 1 - c.1 - c.2 := by
  obtain ⟨hi, hj⟩ := YoungDiagram.mem_rectangle_iff.mp hc
  rw [YoungDiagram.hookLength_def, armLength_rectangle hc, legLength_rectangle hc]
  omega

private lemma row_hook_prod_mul_factorial (m b : ℕ) :
    (∏ j ∈ range b, (m + b - j)) * m.factorial = (b + m).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [prod_range_succ']
    have hshift : ∏ j ∈ range b, (m + (b + 1) - (j + 1)) = ∏ j ∈ range b, (m + b - j) :=
      prod_congr rfl fun j _ ↦ by omega
    rw [hshift, Nat.sub_zero, mul_right_comm, ih, show b + 1 + m = (b + m) + 1 by omega,
      Nat.factorial_succ]
    ring

/-- **Superfactorial hook-product identity** for the $a \times b$ rectangle $\square_{a, b}$:
$(\prod_{c \in \square_{a, b}} h_{\square_{a, b}}(c)) \cdot \prod_{i = 0}^{a - 1} i! =
\prod_{i = 0}^{a - 1} (b + i)!$. -/
theorem prod_hookLength_rectangle_mul_prod_factorial (a b : ℕ) :
    (∏ c ∈ (YoungDiagram.rectangle a b).cells, (YoungDiagram.rectangle a b).hookLength c) *
      ∏ i ∈ range a, i.factorial =
      ∏ i ∈ range a, (b + i).factorial := by
  have hcells : ∏ c ∈ (YoungDiagram.rectangle a b).cells,
        (YoungDiagram.rectangle a b).hookLength c =
      ∏ i ∈ range a, ∏ j ∈ range b, (a + b - 1 - i - j) := by
    have hcongr : ∏ c ∈ (YoungDiagram.rectangle a b).cells,
          (YoungDiagram.rectangle a b).hookLength c =
        ∏ c ∈ (YoungDiagram.rectangle a b).cells, (a + b - 1 - c.1 - c.2) :=
      prod_congr rfl fun c hc ↦ hookLength_rectangle ((YoungDiagram.mem_cells c).mp hc)
    rw [hcongr, YoungDiagram.cells_rectangle, prod_product]
  rw [hcells, ← prod_range_reflect (fun m ↦ ∏ j ∈ range b, (a + b - 1 - m - j)) a]
  have hrefl : (∏ m ∈ range a, ∏ j ∈ range b, (a + b - 1 - (a - 1 - m) - j)) =
      ∏ m ∈ range a, ∏ j ∈ range b, (m + b - j) :=
    prod_congr rfl fun m hm ↦ prod_congr rfl fun j hj ↦ by
      rw [mem_range] at hm hj
      omega
  rw [hrefl, ← prod_mul_distrib]
  exact prod_congr rfl fun m _ ↦ row_hook_prod_mul_factorial m b

/-- **Division-free Kempf–Kleiman–Laksov superfactorial formula**: for all $a, b \in \mathbb{N}$,
$N_{\mathrm{BN}}(a, b) \cdot \prod_{i = 0}^{a - 1} (b + i)! =
(ab)! \cdot \prod_{i = 0}^{a - 1} i!$. -/
theorem rectBrillNoetherNumber_mul_prod_factorial (a b : ℕ) :
    rectBrillNoetherNumber a b * ∏ i ∈ range a, (b + i).factorial =
      (a * b).factorial * ∏ i ∈ range a, i.factorial := by
  rw [rectBrillNoetherNumber_def, ← prod_hookLength_rectangle_mul_prod_factorial a b, ← mul_assoc,
    TauCeti.standardCount_mul_prod_hookLength, YoungDiagram.card_rectangle]

/-- **Characteristic-zero field quotient formula** for $N_{\mathrm{BN}}(a, b)$: over any field $K$
of characteristic zero,
$N_{\mathrm{BN}}(a, b) =
(ab)! \cdot (\prod_{i = 0}^{a - 1} i!) / \prod_{i = 0}^{a - 1} (b + i)!$. -/
theorem cast_rectBrillNoetherNumber_eq_div {K : Type*} [Field K] [CharZero K] (a b : ℕ) :
    (rectBrillNoetherNumber a b : K) =
      ((a * b).factorial : K) * (∏ i ∈ range a, (i.factorial : K)) /
        ∏ i ∈ range a, ((b + i).factorial : K) := by
  have hden_pos : 0 < ∏ i ∈ range a, (b + i).factorial :=
    prod_pos fun _ _ ↦ Nat.factorial_pos _
  have hden : (∏ i ∈ range a, ((b + i).factorial : K)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact_mod_cast hden_pos.ne'
  rw [eq_div_iff hden, ← Nat.cast_prod, ← Nat.cast_prod, ← Nat.cast_mul, ← Nat.cast_mul,
    rectBrillNoetherNumber_mul_prod_factorial]

/-- Specialization of the division-free superfactorial formula to `kempfKleimanLaksovNumber` when
$\rho(g, r, d) = 0$ and $d \le g + r$. -/
theorem kempfKleimanLaksovNumber_mul_prod_factorial {g r d : ℕ}
    (hd : d ≤ g + r) (hrho : brillNoetherNumber (g : ℤ) r d = 0) :
    kempfKleimanLaksovNumber g r d * ∏ i ∈ range (r + 1), (g + r - d + i).factorial =
      g.factorial * ∏ i ∈ range (r + 1), i.factorial := by
  rw [kempfKleimanLaksovNumber_def, rectBrillNoetherNumber_mul_prod_factorial,
    mul_eq_genus_of_brillNoetherNumber_eq_zero hd hrho]

/-- For all $a, b \in \mathbb{N}$, the rectangular Brill–Noether number is strictly positive:
$0 < N_{\mathrm{BN}}(a, b)$. -/
theorem rectBrillNoetherNumber_pos (a b : ℕ) :
    0 < rectBrillNoetherNumber a b := by
  rw [rectBrillNoetherNumber_def]
  exact TauCeti.standardCount_pos _

/-- **Transpose symmetry** of rectangular Brill–Noether numbers:
$N_{\mathrm{BN}}(a, b) = N_{\mathrm{BN}}(b, a)$ for all $a, b \in \mathbb{N}$. -/
theorem rectBrillNoetherNumber_symm (a b : ℕ) :
    rectBrillNoetherNumber a b = rectBrillNoetherNumber b a := by
  have htr : (YoungDiagram.rectangle a b).transpose = YoungDiagram.rectangle b a := by
    ext ⟨i, j⟩
    simp [YoungDiagram.mem_transpose, and_comm]
  rw [rectBrillNoetherNumber_def, rectBrillNoetherNumber_def, ← htr,
    TauCeti.standardCount_transpose]

/-- For every $b \in \mathbb{N}$, the $0 \times b$ empty rectangle has $N_{\mathrm{BN}}(0, b) = 1$.
-/
@[simp, grind =]
theorem rectBrillNoetherNumber_zero_left (b : ℕ) :
    rectBrillNoetherNumber 0 b = 1 := by
  have h := rectBrillNoetherNumber_mul_prod_factorial 0 b
  simpa using h

/-- For every $a \in \mathbb{N}$, the $a \times 0$ empty rectangle has $N_{\mathrm{BN}}(a, 0) = 1$.
-/
@[simp, grind =]
theorem rectBrillNoetherNumber_zero_right (a : ℕ) :
    rectBrillNoetherNumber a 0 = 1 := by
  rw [rectBrillNoetherNumber_symm, rectBrillNoetherNumber_zero_left]

/-- For every $b \in \mathbb{N}$, the single-row $1 \times b$ rectangle has
$N_{\mathrm{BN}}(1, b) = 1$. -/
@[simp, grind =]
theorem rectBrillNoetherNumber_one_left (b : ℕ) :
    rectBrillNoetherNumber 1 b = 1 := by
  have h := rectBrillNoetherNumber_mul_prod_factorial 1 b
  simp only [prod_range_one, add_zero, one_mul, Nat.factorial_zero, mul_one] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b) (by simpa using h)

/-- For every $a \in \mathbb{N}$, the single-column $a \times 1$ rectangle has
$N_{\mathrm{BN}}(a, 1) = 1$. -/
@[simp, grind =]
theorem rectBrillNoetherNumber_one_right (a : ℕ) :
    rectBrillNoetherNumber a 1 = 1 := by
  rw [rectBrillNoetherNumber_symm, rectBrillNoetherNumber_one_left]

/-- **Serre-duality invariance of the Kempf–Kleiman–Laksov number**: when
$\rho(g, r, d) = 0$ with $d \le g + r$ and $d + 2 \le 2g$ (guarding nonnegativity of the residual
rank $g + r - d - 1$ and residual degree $2g - 2 - d$), passing to $(g + r - d - 1, 2g - 2 - d)$
interchanges $r + 1$ and $g + r - d$ and preserves `kempfKleimanLaksovNumber`. -/
theorem kempfKleimanLaksovNumber_serreDual {g r d : ℕ}
    (hrho : brillNoetherNumber (g : ℤ) r d = 0)
    (hd : d ≤ g + r) (hd2 : d + 2 ≤ 2 * g) :
    kempfKleimanLaksovNumber g (g + r - d - 1) (2 * g - 2 - d) =
      kempfKleimanLaksovNumber g r d := by
  have hgdr : 1 ≤ g + r - d := by
    by_contra hlt
    have hge : d = g + r := by omega
    have hg0 : g = 0 := by
      rw [brillNoetherNumber_def, hge] at hrho
      push_cast at hrho
      linarith
    omega
  rw [kempfKleimanLaksovNumber_def, kempfKleimanLaksovNumber_def]
  have ha : g + r - d - 1 + 1 = g + r - d := by omega
  have hb : g + (g + r - d - 1) - (2 * g - 2 - d) = r + 1 := by omega
  rw [ha, hb, rectBrillNoetherNumber_symm]

/-- **Catalan specialization for $2 \times k$ rectangles**: for every $k \in \mathbb{N}$,
$N_{\mathrm{BN}}(2, k) = C_k$, where $(k + 1) C_k = \binom{2k}{k}$. -/
theorem rectBrillNoetherNumber_two_left (k : ℕ) :
    rectBrillNoetherNumber 2 k = catalan k := by
  have hrect := rectBrillNoetherNumber_mul_prod_factorial 2 k
  simp only [prod_range_succ, prod_range_zero, one_mul, add_zero, Nat.factorial_zero,
    Nat.factorial_one, mul_one] at hrect
  have hcat : catalan k * (k.factorial * (k + 1).factorial) = (2 * k).factorial := by
    calc
      catalan k * (k.factorial * (k + 1).factorial)
        = ((k + 1) * catalan k) * k.factorial * k.factorial := by
          rw [Nat.factorial_succ]
          ring
      _ = (2 * k).choose k * k.factorial * (2 * k - k).factorial := by
          rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
          have hsub : 2 * k - k = k := by omega
          rw [hsub]
      _ = (2 * k).factorial := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
  have hpos : 0 < k.factorial * (k + 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (k + 1))
  exact Nat.eq_of_mul_eq_mul_right hpos (hrect.trans hcat.symm)

/-- **Catalan specialization for $k \times 2$ rectangles**: for every $k \in \mathbb{N}$,
$N_{\mathrm{BN}}(k, 2) = C_k$. -/
theorem rectBrillNoetherNumber_two_right (k : ℕ) :
    rectBrillNoetherNumber k 2 = catalan k := by
  rw [rectBrillNoetherNumber_symm, rectBrillNoetherNumber_two_left]

/-- For minimal pencils of degree $d = k + 1$ on curves of even genus $g = 2k$ ($r = 1$), the
Brill–Noether number vanishes: $\rho(2k, 1, k + 1) = 0$. -/
@[simp, grind =]
theorem brillNoetherNumber_two_mul_one_succ (k : ℤ) :
    brillNoetherNumber (2 * k) 1 (k + 1) = 0 := by
  rw [brillNoetherNumber_def]
  ring

/-- **Catalan degree of minimal pencils**: for every $k \in \mathbb{N}$, at $g = 2k$, $r = 1$, and
$d = k + 1$ ($\rho(2k, 1, k + 1) = 0$), the Kempf–Kleiman–Laksov number of minimal pencils
$g^1_{k+1}$ equals the $k$-th Catalan number $C_k$. -/
@[simp, grind =]
theorem kempfKleimanLaksovNumber_pencil_catalan (k : ℕ) :
    kempfKleimanLaksovNumber (2 * k) 1 (k + 1) = catalan k := by
  rw [kempfKleimanLaksovNumber_def]
  have hsub : 2 * k + 1 - (k + 1) = k := by omega
  rw [hsub, rectBrillNoetherNumber_two_left]

/-- Concrete Catalan evaluations of `rectBrillNoetherNumber 2 k` for $k = 0, 1, 2, 3$:
$C_0 = 1$, $C_1 = 1$, $C_2 = 2$, and $C_3 = 5$. -/
theorem rectBrillNoetherNumber_two_small :
    rectBrillNoetherNumber 2 0 = 1 ∧
      rectBrillNoetherNumber 2 1 = 1 ∧
      rectBrillNoetherNumber 2 2 = 2 ∧
      rectBrillNoetherNumber 2 3 = 5 := by
  refine ⟨rectBrillNoetherNumber_zero_right 2, rectBrillNoetherNumber_one_right 2, ?_, ?_⟩
  · rw [rectBrillNoetherNumber_two_left, catalan_two]
  · rw [rectBrillNoetherNumber_two_left, catalan_three]

/-- **Evaluation of the $3 \times 3$ rectangular Brill–Noether number**:
$N_{\mathrm{BN}}(3, 3) = 42$. -/
@[simp, grind =]
theorem rectBrillNoetherNumber_three_three :
    rectBrillNoetherNumber 3 3 = 42 := by
  have h := rectBrillNoetherNumber_mul_prod_factorial 3 3
  have hp1 : ∏ i ∈ range 3, (3 + i).factorial = 17280 := by decide
  have hp2 : (3 * 3).factorial * ∏ i ∈ range 3, i.factorial = 725760 := by decide
  rw [hp1, hp2] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 17280) h

/-- **Plane-octic model degree in genus $9$**: at $g = 9$, $r = 2$, $d = 8$, the Brill–Noether
number vanishes ($\rho(9, 2, 8) = 0$) and the Kempf–Kleiman–Laksov number of linear series $g^2_8$
on a general curve of genus $9$ equals $42$. -/
theorem kempfKleimanLaksovNumber_nine_two_eight :
    brillNoetherNumber 9 2 8 = 0 ∧ kempfKleimanLaksovNumber 9 2 8 = 42 := by
  refine ⟨?_, ?_⟩
  · rw [brillNoetherNumber_def]
    norm_num
  · rw [kempfKleimanLaksovNumber_def]
    exact rectBrillNoetherNumber_three_three

/-- Concrete Castelnuovo and enumerative separation witnesses:
$\pi(3, 2) = 1$, $\pi(4, 2) = 3$, $\pi(4, 3) = 1$, $\pi(5, 3) = 2$, $\pi(6, 3) = 4$, demonstrating
strict rank drop $\pi(4, 3) < \pi(4, 2)$ and strict convexity jump
$\pi(5, 3) - \pi(4, 3) = 1 < 2 = \pi(6, 3) - \pi(5, 3)$. -/
theorem castelnuovoNumber_small_witnesses :
    castelnuovoNumber 3 2 = 1 ∧
      castelnuovoNumber 4 2 = 3 ∧
      castelnuovoNumber 4 3 = 1 ∧
      castelnuovoNumber 5 3 = 2 ∧
      castelnuovoNumber 6 3 = 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end KempfKleimanLaksov

end AlgebraicGeometry
