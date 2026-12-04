module

public import PaperLib.Combinatorics.Permutation.ShelfShuffle.Machine
public import PaperLib.Combinatorics.Permutation.ShelfShuffle.Valleys
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Diaconis–Fulman–Holmes Distribution Formula and Monotonicity for Shelf Shuffles

This module establishes the closed-form generating-function formula for the unbiased $m$-shelf
shuffling distribution on `Equiv.Perm (Fin n)` (Diaconis–Fulman–Holmes) together with its
exact monotonicity in the interior valley count $v(w)$.

The distribution depends on a permutation $w \in \mathfrak{S}_n$ solely through its number of
interior valleys $v(w)$ via the valley weight
$$q_{n,m}(v) = \frac{4^{v+1}}{2(2m)^n}
  [t^{m - v - 1}] \frac{(1 + t)^{n - 1 - 2v}}{(1 - t)^{n + 1}},$$
equivalently
$$q_{n,m}(v) = \frac{1}{2(2m)^n} [t^m]
  \frac{(1 + t)^{n + 1}}{(1 - t)^{n + 1}} \left(\frac{4t}{(1 + t)^2}\right)^{v + 1}$$
for $n \ge 1$ and $0 \le v \le \lfloor (n - 1) / 2 \rfloor$. We prove this formula unconditionally
by factoring the $2m$-label fiber of $w$ into shelf indices and top/bottom parities, evaluating
the parity generating function via a rank-$1$ transfer-matrix recurrence, and applying
stars-and-bars enumeration of monotone shelf assignments. We then derive the exact adjacent
difference formula for $q_{n,m}(v) - q_{n,m}(v + 1)$ and deduce both antitone and sharp
strictly antitone behavior in $v$.

## Main definitions

- `PaperLib.ShelfShuffle.powerSeriesIntCoeff`: integer-indexed coefficient extraction on
  `PowerSeries ℝ` returning `0` on negative indices.
- `PaperLib.ShelfShuffle.shelfValleyWeight`: the Diaconis–Fulman–Holmes valley weight $q_{n,m}(v)$.

## Main results

- `PaperLib.ShelfShuffle.powerSeriesIntCoeff_def`,
  `PaperLib.ShelfShuffle.powerSeriesIntCoeff_of_neg`,
  `PaperLib.ShelfShuffle.powerSeriesIntCoeff_of_nonneg`,
  `PaperLib.ShelfShuffle.powerSeriesIntCoeff_natCast`,
  `PaperLib.ShelfShuffle.powerSeriesIntCoeff_zero`,
  `PaperLib.ShelfShuffle.powerSeriesIntCoeff_add`,
  `PaperLib.ShelfShuffle.powerSeriesIntCoeff_sub`,
  `PaperLib.ShelfShuffle.powerSeriesIntCoeff_smul`,
  `PaperLib.ShelfShuffle.coeff_X_pow_mul_eq_powerSeriesIntCoeff`,
  `PaperLib.ShelfShuffle.powerSeriesIntCoeff_X_pow_mul`: API for integer-indexed coefficient
  extraction on `PowerSeries ℝ`.
- `PaperLib.ShelfShuffle.coeff_inv_one_sub_X_pow`: explicit negative-binomial expansion
  $[t^r](1 - t)^{-k} = \binom{k + r - 1}{r}$ for $k \ge 1$.
- `PaperLib.ShelfShuffle.shelfValleyWeight_eq_powerSeriesIntCoeff`,
  `PaperLib.ShelfShuffle.shelfValleyWeight_eq_unshifted_coeff`,
  `PaperLib.ShelfShuffle.shelfValleyWeight_nonneg`,
  `PaperLib.ShelfShuffle.shelfValleyWeight_eq_zero_of_lt`: unshifted generating-function form,
  nonnegativity, and vanishing for $m < v + 1$.
- `PaperLib.ShelfShuffle.shelfShufflePMF_apply_toReal_eq_shelfValleyWeight`: unconditional proof
  that `((shelfShufflePMF n m hm) w).toReal = shelfValleyWeight n m (Equiv.Perm.valleyCount w)`
  for all $n \ge 1$, $m \ge 1$, and $w \in \mathfrak{S}_n$.
- `PaperLib.ShelfShuffle.shelfValleyWeight_sub_succ_eq`,
  `PaperLib.ShelfShuffle.shelfValleyWeight_sub_succ_nonneg`,
  `PaperLib.ShelfShuffle.antitoneOn_shelfValleyWeight`,
  `PaperLib.ShelfShuffle.shelfValleyWeight_succ_lt`,
  `PaperLib.ShelfShuffle.strictAntiOn_shelfValleyWeight`: adjacent difference identity, antitone
  monotonicity on $[0, \lfloor (n - 1) / 2 \rfloor]$, and strict antitone monotonicity on
  $[0, \min(\lfloor (n - 1) / 2 \rfloor, m)]$.

## References

- P. Diaconis, J. Fulman, and S. Holmes, *Analysis of casino shelf shuffling machines*,
  Ann. Appl. Probab. 23 (2013), no. 4, 1692–1720, DOI `10.1214/12-aap884`.
- D. Bayer and P. Diaconis, *Trailing the Dovetail Shuffle to its Lair*,
  Ann. Appl. Probab. 2 (1992), no. 2, 294–313, DOI `10.1214/aoap/1177005705`.
- J. Fulman, *Applications of the Brauer Complex: Card Shuffling, Permutation Statistics, and
  Dynamical Systems*, J. Algebra 243 (2001), no. 1, 96–122, DOI `10.1006/jabr.2001.8814`.
- D. Levin, Y. Peres, and E. Wilmer, *Markov Chains and Mixing Times*,
  American Mathematical Society, 2008, DOI `10.1090/mbk/058`.
- T. K. Petersen, *Eulerian Numbers*, Springer, 2015, DOI `10.1007/978-1-4939-3091-3`.
-/

public section

open scoped BigOperators

namespace PaperLib.ShelfShuffle

noncomputable section

/-! ### Integer-indexed formal power series extraction -/

section PowerSeriesIntCoeff

/-- Integer-indexed coefficient extraction on `PowerSeries ℝ`: returns
`PowerSeries.coeff r.toNat F` when `0 ≤ r` and `0` when `r < 0`. -/
@[expose] def powerSeriesIntCoeff (F : PowerSeries ℝ) (r : ℤ) : ℝ :=
  if 0 ≤ r then PowerSeries.coeff r.toNat F else 0

/-- Definitional characterization of `powerSeriesIntCoeff`. -/
lemma powerSeriesIntCoeff_def (F : PowerSeries ℝ) (r : ℤ) :
    powerSeriesIntCoeff F r = if 0 ≤ r then PowerSeries.coeff r.toNat F else 0 :=
  rfl

/-- `powerSeriesIntCoeff` vanishes on strictly negative integer indices. -/
@[simp, grind =]
lemma powerSeriesIntCoeff_of_neg (F : PowerSeries ℝ) {r : ℤ} (hr : r < 0) :
    powerSeriesIntCoeff F r = 0 := by
  rw [powerSeriesIntCoeff_def, ite_eq_right_iff]
  intro h
  omega

/-- On a nonnegative integer index `r`, `powerSeriesIntCoeff F r` agrees with
`PowerSeries.coeff r.toNat F`. -/
lemma powerSeriesIntCoeff_of_nonneg (F : PowerSeries ℝ) {r : ℤ} (hr : 0 ≤ r) :
    powerSeriesIntCoeff F r = PowerSeries.coeff r.toNat F := by
  rw [powerSeriesIntCoeff_def, ite_eq_left_iff]
  intro h
  exact (h hr).elim

/-- On a natural-number index `k`, `powerSeriesIntCoeff F (k : ℤ)` equals
`PowerSeries.coeff k F`. -/
@[simp, grind =]
lemma powerSeriesIntCoeff_natCast (F : PowerSeries ℝ) (k : ℕ) :
    powerSeriesIntCoeff F (k : ℤ) = PowerSeries.coeff k F := by
  rw [powerSeriesIntCoeff_of_nonneg F (Int.natCast_nonneg k), Int.toNat_natCast]

@[simp, grind =]
lemma powerSeriesIntCoeff_zero (F : PowerSeries ℝ) :
    powerSeriesIntCoeff F 0 = PowerSeries.constantCoeff F := by
  simpa using powerSeriesIntCoeff_natCast F 0

@[simp, grind =]
lemma powerSeriesIntCoeff_add (F G : PowerSeries ℝ) (r : ℤ) :
    powerSeriesIntCoeff (F + G) r = powerSeriesIntCoeff F r + powerSeriesIntCoeff G r := by
  by_cases hr : 0 ≤ r <;> simp [powerSeriesIntCoeff_def, hr]

@[simp, grind =]
lemma powerSeriesIntCoeff_sub (F G : PowerSeries ℝ) (r : ℤ) :
    powerSeriesIntCoeff (F - G) r = powerSeriesIntCoeff F r - powerSeriesIntCoeff G r := by
  by_cases hr : 0 ≤ r <;> simp [powerSeriesIntCoeff_def, hr]

@[simp, grind =]
lemma powerSeriesIntCoeff_smul (c : ℝ) (F : PowerSeries ℝ) (r : ℤ) :
    powerSeriesIntCoeff (c • F) r = c * powerSeriesIntCoeff F r := by
  by_cases hr : 0 ≤ r <;> simp [powerSeriesIntCoeff_def, hr]

/-- Shifting a power series by `X ^ d` shifts coefficient extraction at natural index `k` to
integer index `(k : ℤ) - d`. -/
lemma coeff_X_pow_mul_eq_powerSeriesIntCoeff (F : PowerSeries ℝ) (k d : ℕ) :
    PowerSeries.coeff k (PowerSeries.X ^ d * F) = powerSeriesIntCoeff F ((k : ℤ) - d) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · have hsub : (k : ℤ) - (d : ℤ) = ((k - d : ℕ) : ℤ) := by omega
    rw [hsub, powerSeriesIntCoeff_natCast]
  · rw [powerSeriesIntCoeff_of_neg F (by omega)]

/-- Multiplying a power series by `X ^ d` shifts `powerSeriesIntCoeff` by `d`. -/
lemma powerSeriesIntCoeff_X_pow_mul (F : PowerSeries ℝ) (d : ℕ) (r : ℤ) :
    powerSeriesIntCoeff (PowerSeries.X ^ d * F) r = powerSeriesIntCoeff F (r - d) := by
  by_cases hr : 0 ≤ r
  · lift r to ℕ using hr
    rw [powerSeriesIntCoeff_natCast, coeff_X_pow_mul_eq_powerSeriesIntCoeff]
  · have hlt : r < 0 := not_le.mp hr
    rw [powerSeriesIntCoeff_of_neg _ hlt, powerSeriesIntCoeff_of_neg _ (by omega)]

end PowerSeriesIntCoeff

/-! ### Negative-binomial expansion and the Diaconis–Fulman–Holmes valley weight -/

section ValleyWeight

private lemma inv_one_sub_X_eq_mk_one :
    (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ = PowerSeries.mk 1 :=
  (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (PowerSeries.mk_one_mul_one_sub_eq_one ℝ)

private lemma one_sub_X_mul_inv :
    (1 - PowerSeries.X : PowerSeries ℝ) * (1 - PowerSeries.X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

private lemma one_add_X_mul_inv :
    (1 + PowerSeries.X : PowerSeries ℝ) * (1 + PowerSeries.X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- Negative-binomial power series expansion: for $k \ge 1$ and $r \in \mathbb{N}$, the $r$-th
coefficient of $(1 - X)^{-k}$ in `PowerSeries ℝ` is $\binom{k + r - 1}{r}$. -/
theorem coeff_inv_one_sub_X_pow (k r : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff r (((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ k) =
      (Nat.choose (k + r - 1) r : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [inv_one_sub_X_eq_mk_one, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk]
  have hchoose : Nat.choose (d + r) d = Nat.choose (d + 1 + r - 1) r := by
    have hsymm := Nat.choose_symm_of_eq_add (n := d + r) (a := d) (b := r) rfl
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsymm
  exact congrArg (Nat.cast : ℕ → ℝ) hchoose

private lemma coeff_mul_nonneg {F G : PowerSeries ℝ}
    (hF : ∀ k, 0 ≤ PowerSeries.coeff k F) (hG : ∀ k, 0 ≤ PowerSeries.coeff k G) (k : ℕ) :
    0 ≤ PowerSeries.coeff k (F * G) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hF x.1) (hG x.2)

private lemma coeff_one_add_X_pow_nonneg (a k : ℕ) :
    0 ≤ PowerSeries.coeff k ((1 + PowerSeries.X : PowerSeries ℝ) ^ a) := by
  induction a generalizing k with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ a ih =>
    rw [pow_succ]
    refine coeff_mul_nonneg ih (fun j ↦ ?_) k
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
    split_ifs <;> norm_num

private lemma coeff_inv_one_sub_X_pow_nonneg (b k : ℕ) :
    0 ≤ PowerSeries.coeff k (((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ b) := by
  cases b with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ b =>
    rw [coeff_inv_one_sub_X_pow (b + 1) k (Nat.succ_pos b)]
    exact Nat.cast_nonneg _

private lemma powerSeriesIntCoeff_one_add_mul_inv_one_sub_nonneg (a b : ℕ) (r : ℤ) :
    0 ≤ powerSeriesIntCoeff
      ((1 + PowerSeries.X : PowerSeries ℝ) ^ a * ((1 - PowerSeries.X)⁻¹) ^ b) r := by
  by_cases hr : 0 ≤ r
  · rw [powerSeriesIntCoeff_of_nonneg _ hr]
    exact coeff_mul_nonneg (coeff_one_add_X_pow_nonneg a) (coeff_inv_one_sub_X_pow_nonneg b) _
  · rw [powerSeriesIntCoeff_of_neg _ (not_le.mp hr)]

/-- The Diaconis–Fulman–Holmes valley weight $q_{n,m}(v)$ for a deck of $n$ cards, $m$ shelves,
and $v$ interior valleys:
$$q_{n,m}(v) = \frac{4^{v+1}}{2(2m)^n} [t^{m - v - 1}]
  \frac{(1 + t)^{n - 1 - 2v}}{(1 - t)^{n + 1}}.$$ -/
@[expose] def shelfValleyWeight (n m v : ℕ) : ℝ :=
  (4 : ℝ) ^ (v + 1) / (2 * (2 * m : ℝ) ^ n) *
    powerSeriesIntCoeff
      ((1 + PowerSeries.X) ^ (n - 1 - 2 * v) * ((1 - PowerSeries.X)⁻¹) ^ (n + 1))
      ((m : ℤ) - v - 1)

/-- Definitional formula for `shelfValleyWeight` via `powerSeriesIntCoeff`. -/
lemma shelfValleyWeight_eq_powerSeriesIntCoeff (n m v : ℕ) :
    shelfValleyWeight n m v =
      (4 : ℝ) ^ (v + 1) / (2 * (2 * m : ℝ) ^ n) *
        powerSeriesIntCoeff
          ((1 + PowerSeries.X) ^ (n - 1 - 2 * v) * ((1 - PowerSeries.X)⁻¹) ^ (n + 1))
          ((m : ℤ) - v - 1) :=
  rfl

/-- Unshifted Diaconis–Fulman–Holmes generating-function representation of `shelfValleyWeight`:
for $n \ge 1$ and $0 \le v \le \lfloor (n - 1) / 2 \rfloor$,
$$q_{n,m}(v) = \frac{1}{2(2m)^n} [t^m]
  \frac{(1 + t)^{n + 1}}{(1 - t)^{n + 1}} \left(\frac{4t}{(1 + t)^2}\right)^{v + 1}.$$ -/
theorem shelfValleyWeight_eq_unshifted_coeff {n m v : ℕ} (hn : 1 ≤ n)
    (hv : v ≤ (n - 1) / 2) :
    shelfValleyWeight n m v =
      1 / (2 * (2 * m : ℝ) ^ n) *
        PowerSeries.coeff m
          ((1 + PowerSeries.X) ^ (n + 1) * ((1 - PowerSeries.X)⁻¹) ^ (n + 1) *
            (4 * PowerSeries.X * ((1 + PowerSeries.X)⁻¹) ^ 2) ^ (v + 1)) := by
  have hexp : n + 1 = (n - 1 - 2 * v) + 2 * (v + 1) := by omega
  have h4 : (4 : PowerSeries ℝ) ^ (v + 1) = PowerSeries.C ((4 : ℝ) ^ (v + 1)) := by
    rw [map_pow, map_ofNat]
  have hcancel :
      (1 + PowerSeries.X : PowerSeries ℝ) ^ (2 * (v + 1)) *
          (((1 + PowerSeries.X)⁻¹) ^ 2) ^ (v + 1) = 1 := by
    rw [← pow_mul, ← mul_pow, one_add_X_mul_inv, one_pow]
  have hseries :
      (1 + PowerSeries.X : PowerSeries ℝ) ^ (n + 1) * ((1 - PowerSeries.X)⁻¹) ^ (n + 1) *
          (4 * PowerSeries.X * ((1 + PowerSeries.X)⁻¹) ^ 2) ^ (v + 1) =
        PowerSeries.C ((4 : ℝ) ^ (v + 1)) *
          (PowerSeries.X ^ (v + 1) *
            ((1 + PowerSeries.X) ^ (n - 1 - 2 * v) * ((1 - PowerSeries.X)⁻¹) ^ (n + 1))) := by
    calc
      (1 + PowerSeries.X : PowerSeries ℝ) ^ (n + 1) * ((1 - PowerSeries.X)⁻¹) ^ (n + 1) *
            (4 * PowerSeries.X * ((1 + PowerSeries.X)⁻¹) ^ 2) ^ (v + 1)
          = ((1 + PowerSeries.X) ^ (2 * (v + 1)) * (((1 + PowerSeries.X)⁻¹) ^ 2) ^ (v + 1)) *
              ((4 : PowerSeries ℝ) ^ (v + 1) *
                (PowerSeries.X ^ (v + 1) *
                  ((1 + PowerSeries.X) ^ (n - 1 - 2 * v) *
                    ((1 - PowerSeries.X)⁻¹) ^ (n + 1)))) := by
            rw [hexp, pow_add, mul_pow, mul_pow]; ring
      _ = _ := by rw [hcancel, one_mul, h4]
  rw [hseries, PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq_powerSeriesIntCoeff,
    shelfValleyWeight_eq_powerSeriesIntCoeff]
  have hidx : (m : ℤ) - ((v + 1 : ℕ) : ℤ) = (m : ℤ) - v - 1 := by push_cast; ring
  rw [hidx]
  ring

/-- The valley weight `shelfValleyWeight n m v` is always nonnegative. -/
theorem shelfValleyWeight_nonneg (n m v : ℕ) : 0 ≤ shelfValleyWeight n m v := by
  rw [shelfValleyWeight_eq_powerSeriesIntCoeff]
  exact mul_nonneg (by positivity) (powerSeriesIntCoeff_one_add_mul_inv_one_sub_nonneg _ _ _)

/-- Whenever $m < v + 1$, the valley weight `shelfValleyWeight n m v` vanishes. -/
theorem shelfValleyWeight_eq_zero_of_lt (n m v : ℕ) (h : m < v + 1) :
    shelfValleyWeight n m v = 0 := by
  rw [shelfValleyWeight_eq_powerSeriesIntCoeff, powerSeriesIntCoeff_of_neg _ (by omega), mul_zero]

end ValleyWeight

/-! ### Transfer-matrix proof of the shelf-shuffling distribution formula -/

section DistributionProof

/-- Minimum shelf increment forced at an adjacent pair `(i, i + 1)` with ascent indicator `isAsc`
and top/bottom parity bits `e₁, e₂` (`false` = even/top, `true` = odd/bottom). -/
private def stepJump (isAsc e₁ e₂ : Bool) : ℕ :=
  if isAsc then (if e₁ then 1 else 0) else (if e₂ then 0 else 1)

/-- Total shelf increment along an ascent-indicator tuple `a : Fin r → Bool` and parity assignment
`ε : Fin (r + 1) → Bool`. -/
private def totalJump {r : ℕ} (a : Fin r → Bool) (ε : Fin (r + 1) → Bool) : ℕ :=
  ∑ i : Fin r, stepJump (a i) (ε i.castSucc) (ε i.succ)

/-- Generating series $\sum_{\varepsilon : \varepsilon(r) = b} X^{J(a, \varepsilon)}$ in
`PowerSeries ℝ` for parity assignments ending in `b`. -/
private def jumpSeries (r : ℕ) (a : Fin r → Bool) (b : Bool) : PowerSeries ℝ :=
  ∑ ε ∈ Finset.univ.filter (fun ε : Fin (r + 1) → Bool ↦ ε (Fin.last r) = b),
    (PowerSeries.X : PowerSeries ℝ) ^ totalJump a ε

/-- Number of `(false, true)` adjacent transitions in an ascent-indicator tuple
`a : Fin r → Bool`. -/
private def ascValleyCount {r : ℕ} (a : Fin r → Bool) : ℕ :=
  ∑ i : Fin (r - 1),
    if a ⟨i.val, by omega⟩ = false ∧ a ⟨i.val + 1, by omega⟩ = true then 1 else 0

private lemma ascValleyCount_zero (a : Fin 0 → Bool) : ascValleyCount a = 0 := by
  simp [ascValleyCount]

private lemma ascValleyCount_one (a : Fin 1 → Bool) : ascValleyCount a = 0 := by
  simp [ascValleyCount]

private lemma ascValleyCount_succ_succ {r : ℕ} (a : Fin (r + 2) → Bool) :
    ascValleyCount a =
      ascValleyCount (a ∘ Fin.castSucc) +
        if a ⟨r, by omega⟩ = false ∧ a (Fin.last (r + 1)) = true then 1 else 0 := by
  unfold ascValleyCount
  exact Fin.sum_univ_castSucc (n := r) fun i : Fin (r + 1) ↦
    if a ⟨i.val, by omega⟩ = false ∧ a ⟨i.val + 1, by omega⟩ = true then 1 else 0

private lemma sum_eq_filter_false_add_true {r : ℕ}
    (f : (Fin (r + 1) → Bool) → PowerSeries ℝ) :
    (∑ ε : Fin (r + 1) → Bool, f ε) =
      (∑ ε ∈ Finset.univ.filter (fun ε : Fin (r + 1) → Bool ↦ ε (Fin.last r) = false),
          f ε) +
        (∑ ε ∈ Finset.univ.filter (fun ε : Fin (r + 1) → Bool ↦ ε (Fin.last r) = true),
          f ε) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ε : Fin (r + 1) → Bool ↦ ε (Fin.last r) = false)]
  congr 2
  ext ε
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false]

private lemma jumpSeries_zero (a : Fin 0 → Bool) (b : Bool) : jumpSeries 0 a b = 1 := by
  unfold jumpSeries
  have hfilter :
      Finset.univ.filter (fun ε : Fin 1 → Bool ↦ ε (Fin.last 0) = b) = {fun _ ↦ b} := by
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i (Fin.last 0), h],
      fun h ↦ by rw [h]⟩
  rw [hfilter, Finset.sum_singleton]
  simp [totalJump]

private lemma jumpSeries_succ (r : ℕ) (a : Fin (r + 1) → Bool) (b : Bool) :
    jumpSeries (r + 1) a b =
      (PowerSeries.X : PowerSeries ℝ) ^ stepJump (a (Fin.last r)) false b *
          jumpSeries r (a ∘ Fin.castSucc) false +
        (PowerSeries.X : PowerSeries ℝ) ^ stepJump (a (Fin.last r)) true b *
          jumpSeries r (a ∘ Fin.castSucc) true := by
  unfold jumpSeries
  have hsnoc :
      (∑ ε ∈ Finset.univ.filter (fun ε : Fin (r + 2) → Bool ↦ ε (Fin.last (r + 1)) = b),
          (PowerSeries.X : PowerSeries ℝ) ^ totalJump a ε) =
        ∑ ε' : Fin (r + 1) → Bool,
          (PowerSeries.X : PowerSeries ℝ) ^ stepJump (a (Fin.last r)) (ε' (Fin.last r)) b *
            (PowerSeries.X : PowerSeries ℝ) ^ totalJump (a ∘ Fin.castSucc) ε' := by
    refine Finset.sum_bij (fun ε _ ↦ ε ∘ Fin.castSucc)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro ε₁ hε₁ ε₂ hε₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε₁ hε₂
      exact funext fun i ↦ Fin.lastCases (hε₁.trans hε₂.symm) (congrFun hEq) i
    · intro ε' _
      exact ⟨Fin.snoc ε' b, by simp, funext fun j ↦ by simp⟩
    · intro ε hε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
      rw [← pow_add]
      congr 1
      unfold totalJump
      rw [Fin.sum_univ_castSucc, add_comm]
      congr 1
      · simp only [Fin.succ_last, hε]; rfl
  rw [hsnoc, sum_eq_filter_false_add_true, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;>
    refine Finset.sum_congr rfl fun ε' hε' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε'
      rw [hε']

/-- Rank-$1$ transfer-matrix invariant for `jumpSeries`. -/
private theorem jumpSeries_invariant :
    ∀ (r : ℕ) (a : Fin r → Bool),
      (∀ (hr : 0 < r), a ⟨r - 1, by omega⟩ = false →
        2 * ascValleyCount a ≤ r - 1 ∧
        jumpSeries r a false =
          PowerSeries.C (2 * (4 : ℝ) ^ ascValleyCount a) *
            PowerSeries.X ^ (ascValleyCount a + 1) *
            (1 + PowerSeries.X) ^ (r - 1 - 2 * ascValleyCount a) ∧
        jumpSeries r a true =
          PowerSeries.C (2 * (4 : ℝ) ^ ascValleyCount a) *
            PowerSeries.X ^ ascValleyCount a *
            (1 + PowerSeries.X) ^ (r - 1 - 2 * ascValleyCount a)) ∧
      ((r = 0 ∨ ∃ hr : 0 < r, a ⟨r - 1, by omega⟩ = true) →
        2 * ascValleyCount a ≤ r ∧
        jumpSeries r a false =
          PowerSeries.C ((4 : ℝ) ^ ascValleyCount a) *
            PowerSeries.X ^ ascValleyCount a *
            (1 + PowerSeries.X) ^ (r - 2 * ascValleyCount a) ∧
        jumpSeries r a true =
          PowerSeries.C ((4 : ℝ) ^ ascValleyCount a) *
            PowerSeries.X ^ ascValleyCount a *
            (1 + PowerSeries.X) ^ (r - 2 * ascValleyCount a))
  | 0, a =>
    ⟨fun hr _ ↦ absurd hr (by omega),
      fun _ ↦ by simp [ascValleyCount_zero, jumpSeries_zero]⟩
  | r + 1, a => by
    let a' : Fin r → Bool := a ∘ Fin.castSucc
    have ih := jumpSeries_invariant r a'
    have hstepF := jumpSeries_succ r a false
    have hstepT := jumpSeries_succ r a true
    set v' := ascValleyCount a'
    have hlast_eq : (⟨r + 1 - 1, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext (by simp)
    cases hlast : a (Fin.last r)
    · refine ⟨fun _ _ ↦ ?_, fun hc ↦ by
        rcases hc with h0 | ⟨_, hT⟩
        · omega
        · rw [hlast_eq, hlast] at hT; cases hT⟩
      simp only [hlast, stepJump, ite_false, Bool.false_eq_true, ite_true, pow_zero, one_mul,
        pow_one] at hstepF hstepT
      cases r with
      | zero =>
        rw [ascValleyCount_one, hstepF, hstepT, jumpSeries_zero, jumpSeries_zero]
        have hC2 : PowerSeries.C (2 * (4 : ℝ) ^ 0) = (2 : PowerSeries ℝ) := by
          rw [pow_zero, mul_one, map_ofNat]
        refine ⟨by omega, ?_, ?_⟩ <;> (rw [hC2]; simp; ring)
      | succ r' =>
        have hv0 : ascValleyCount a = v' := by
          rw [ascValleyCount_succ_succ a, hlast]; simp [v', a']
        cases hprev : a' ⟨r', by omega⟩
        · have hD := ih.1 (Nat.succ_pos r') hprev
          rw [hv0, hstepF, hstepT, hD.2.1, hD.2.2]
          have hsub : r' + 1 + 1 - 1 - 2 * v' = (r' + 1 - 1 - 2 * v') + 1 := by omega
          refine ⟨by omega, ?_, ?_⟩ <;> (rw [hsub, pow_succ]; ring)
        · have hA := ih.2 (Or.inr ⟨Nat.succ_pos r', hprev⟩)
          rw [hv0, hstepF, hstepT, hA.2.1, hA.2.2]
          have hsub : r' + 1 + 1 - 1 - 2 * v' = r' + 1 - 2 * v' := by omega
          have hC : PowerSeries.C (2 * (4 : ℝ) ^ v') =
              PowerSeries.C ((4 : ℝ) ^ v') + PowerSeries.C ((4 : ℝ) ^ v') := by
            rw [← map_add]; congr 1; ring
          refine ⟨by omega, ?_, ?_⟩ <;> (rw [hsub, hC]; ring)
    · refine ⟨fun _ hF ↦ (by rw [hlast_eq, hlast] at hF; cases hF), fun _ ↦ ?_⟩
      simp only [hlast, stepJump, ite_true, ite_false, Bool.false_eq_true, pow_zero, one_mul,
        pow_one] at hstepF hstepT
      cases r with
      | zero =>
        rw [ascValleyCount_one, hstepF, hstepT, jumpSeries_zero, jumpSeries_zero]
        refine ⟨by omega, ?_, ?_⟩ <;> simp
      | succ r' =>
        cases hprev : a' ⟨r', by omega⟩
        · have hD := ih.1 (Nat.succ_pos r') hprev
          have hprev_a : a ⟨r', by omega⟩ = false := by simpa [a'] using hprev
          have hv1 : ascValleyCount a = v' + 1 := by
            rw [ascValleyCount_succ_succ a, hprev_a, hlast]; simp [v', a']
          rw [hv1, hstepF, hstepT, hD.2.1, hD.2.2]
          have hsub : r' + 1 + 1 - 2 * (v' + 1) = r' + 1 - 1 - 2 * v' := by omega
          have hC : PowerSeries.C ((4 : ℝ) ^ (v' + 1)) =
              PowerSeries.C (2 * (4 : ℝ) ^ v') + PowerSeries.C (2 * (4 : ℝ) ^ v') := by
            rw [← map_add]; congr 1; ring
          refine ⟨by omega, ?_, ?_⟩ <;> (rw [hsub, hC]; ring)
        · have hA := ih.2 (Or.inr ⟨Nat.succ_pos r', hprev⟩)
          have hprev_a : a ⟨r', by omega⟩ = true := by simpa [a'] using hprev
          have hv0 : ascValleyCount a = v' := by
            rw [ascValleyCount_succ_succ a, hprev_a]; simp [v', a']
          rw [hv0, hstepF, hstepT, hA.2.1, hA.2.2]
          have hsub : r' + 1 + 1 - 2 * v' = (r' + 1 - 2 * v') + 1 := by omega
          refine ⟨by omega, ?_, ?_⟩ <;> (rw [hsub, pow_succ]; ring)

private theorem sum_X_pow_totalJump (r : ℕ) (a : Fin r → Bool) :
    (∑ ε : Fin (r + 1) → Bool, (PowerSeries.X : PowerSeries ℝ) ^ totalJump a ε) =
      PowerSeries.C (2 * (4 : ℝ) ^ ascValleyCount a) *
        PowerSeries.X ^ ascValleyCount a *
        (1 + PowerSeries.X) ^ (r - 2 * ascValleyCount a) := by
  rw [sum_eq_filter_false_add_true]
  change jumpSeries r a false + jumpSeries r a true = _
  have hinv := jumpSeries_invariant r a
  have hC : PowerSeries.C (2 * (4 : ℝ) ^ ascValleyCount a) =
      PowerSeries.C ((4 : ℝ) ^ ascValleyCount a) +
        PowerSeries.C ((4 : ℝ) ^ ascValleyCount a) := by
    rw [← map_add]; congr 1; ring
  by_cases hr : r = 0
  · have hA := hinv.2 (Or.inl hr)
    rw [hA.2.1, hA.2.2, hC]; ring
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    cases hlast : a ⟨r - 1, by omega⟩
    · have hD := hinv.1 hrpos hlast
      rw [hD.2.1, hD.2.2]
      have hsub : r - 2 * ascValleyCount a = (r - 1 - 2 * ascValleyCount a) + 1 := by omega
      rw [hsub, pow_succ]; ring
    · have hA := hinv.2 (Or.inr ⟨hrpos, hlast⟩)
      rw [hA.2.1, hA.2.2, hC]; ring

/-- Stars-and-bars count of weakly increasing tuples `Fin n → Fin (j + 1)`. -/
private theorem card_monotone_fin (n j : ℕ) :
    (Finset.univ.filter fun t : Fin n → Fin (j + 1) ↦ Monotone t).card =
      Nat.choose (n + j) n := by
  induction n generalizing j with
  | zero =>
    rw [Finset.filter_eq_self.mpr fun _ _ a _ _ ↦ a.elim0]; simp
  | succ n ihn =>
    induction j with
    | zero =>
      rw [Finset.filter_eq_self.mpr fun t _ a b _ ↦
        Fin.le_def.mpr (by have := (t a).isLt; have := (t b).isLt; omega)]
      simp
    | succ j ihj =>
      let S := Finset.univ.filter fun t : Fin (n + 1) → Fin (j + 2) ↦ Monotone t
      let S₁ := S.filter fun t ↦ t (Fin.last n) = Fin.last (j + 1)
      let S₂ := S.filter fun t ↦ t (Fin.last n) ≠ Fin.last (j + 1)
      have hpart : S.card = S₁.card + S₂.card :=
        (Finset.card_filter_add_card_filter_not (s := S)
          (fun t ↦ t (Fin.last n) = Fin.last (j + 1))).symm
      have hcard1 : S₁.card =
          (Finset.univ.filter fun t : Fin n → Fin (j + 2) ↦ Monotone t).card := by
        refine Finset.card_bij (fun t _ ↦ t ∘ Fin.castSucc) ?_ ?_ ?_
        · intro t ht
          simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact ht.1.comp (fun _ _ h ↦ h)
        · intro t₁ ht₁ t₂ ht₂ hEq
          simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          exact funext fun i ↦ Fin.lastCases (ht₁.2.trans ht₂.2.symm) (congrFun hEq) i
        · intro t' ht'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht'
          refine ⟨Fin.snoc t' (Fin.last (j + 1)), ?_, funext fun _ ↦ by simp⟩
          simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last, and_true]
          intro a b hab
          by_cases hb : b = Fin.last n
          · subst hb; simp [Fin.le_last]
          · have hblt : b.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp b.isLt)
              (fun h ↦ hb (Fin.ext h))
            have halt : a.val < n := lt_of_le_of_lt hab hblt
            have ha' : a = (⟨a.val, halt⟩ : Fin n).castSucc := Fin.ext rfl
            have hb' : b = (⟨b.val, hblt⟩ : Fin n).castSucc := Fin.ext rfl
            rw [ha', hb', Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact ht' hab
      have hcard2 : S₂.card =
          (Finset.univ.filter fun t : Fin (n + 1) → Fin (j + 1) ↦ Monotone t).card := by
        refine Finset.card_bij (fun t ht i ↦ ⟨(t i).val, ?_⟩) ?_ ?_ ?_
        · simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have hle : (t i).val ≤ (t (Fin.last n)).val := ht.1 (Fin.le_last i)
          have hne : (t (Fin.last n)).val ≠ j + 1 := fun h ↦ ht.2 (Fin.ext h)
          have _hlt := (t (Fin.last n)).isLt
          omega
        · intro t ht
          simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact fun _ _ hab ↦ ht.1 hab
        · intro t₁ _ t₂ _ hEq
          exact funext fun i ↦ Fin.ext (congrArg (Fin.val : Fin (j + 1) → ℕ) (congrFun hEq i))
        · intro t' ht'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht'
          refine ⟨fun i ↦ (t' i).castSucc, ?_, funext fun _ ↦ Fin.ext rfl⟩
          simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun _ _ hab ↦ ht' hab, fun h ↦ ?_⟩
          have hval := congrArg Fin.val h
          have _hlt := (t' (Fin.last n)).isLt
          simp only [Fin.val_castSucc, Fin.val_last] at hval
          omega
      change S.card = _
      rw [hpart, hcard1, hcard2, ihn (j + 1), ihj]
      have h1 : n + (j + 1) = n + j + 1 := by omega
      have h2 : n + 1 + j = n + j + 1 := by omega
      have h3 : n + 1 + (j + 1) = (n + j + 1) + 1 := by omega
      rw [h1, h2, h3]
      exact (Nat.choose_succ_succ (n + j + 1) n).symm

/-- Count of shelf assignments `s : Fin (r + 1) → Fin m` satisfying adjacent jump lower bounds
`(s i.castSucc).val + d i ≤ (s i.succ).val`. -/
private theorem card_shelf_assignments {r m : ℕ} (d : Fin r → ℕ) :
    (Finset.univ.filter fun s : Fin (r + 1) → Fin m ↦
        ∀ i : Fin r, (s i.castSucc).val + d i ≤ (s i.succ).val).card =
      if ∑ i : Fin r, d i < m then
        Nat.choose (m - 1 - ∑ i : Fin r, d i + (r + 1)) (r + 1)
      else 0 := by
  let J := ∑ i : Fin r, d i
  let P : Fin (r + 1) → ℕ :=
    fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.val < i.val), d j
  have hP0 : P 0 = 0 := by simp [P]
  have hP_succ : ∀ i : Fin r, P i.succ = P i.castSucc + d i := by
    intro i
    have hset :
        Finset.univ.filter (fun j : Fin r ↦ j.val < i.succ.val) =
          insert i (Finset.univ.filter (fun j : Fin r ↦ j.val < i.castSucc.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    have hnotmem : i ∉ Finset.univ.filter (fun j : Fin r ↦ j.val < i.castSucc.val) := by simp
    simp only [P, hset, Finset.sum_insert hnotmem, add_comm]
  have hP_last : P (Fin.last r) = J := by
    have hset : Finset.univ.filter (fun j : Fin r ↦ j.val < (Fin.last r).val) = Finset.univ := by
      ext j; simp
    simp only [P, J, hset]
  have hP_le : ∀ i : Fin (r + 1), P i ≤ J :=
    fun _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hP_le_s : ∀ {s : Fin (r + 1) → Fin m},
      (∀ i : Fin r, (s i.castSucc).val + d i ≤ (s i.succ).val) →
      ∀ i : Fin (r + 1), P i ≤ (s i).val := by
    intro s hs i
    refine Fin.induction (by rw [hP0]; exact Nat.zero_le _) (fun k ih ↦ ?_) i
    rw [hP_succ k]
    exact le_trans (Nat.add_le_add_right ih (d k)) (hs k)
  have hsub_mono : ∀ {s : Fin (r + 1) → Fin m},
      (∀ i : Fin r, (s i.castSucc).val + d i ≤ (s i.succ).val) →
      Monotone (fun i : Fin (r + 1) ↦ (s i).val - P i) := by
    intro s hs
    refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
    have h1 := hP_le_s hs i.castSucc
    have h2 := hs i
    rw [hP_succ i]
    omega
  split_ifs with hJm
  · let k := m - 1 - J
    have hbij :
        (Finset.univ.filter fun s : Fin (r + 1) → Fin m ↦
            ∀ i : Fin r, (s i.castSucc).val + d i ≤ (s i.succ).val).card =
          (Finset.univ.filter fun t : Fin (r + 1) → Fin (k + 1) ↦ Monotone t).card := by
      refine Finset.card_bij (fun s hs i ↦ ⟨(s i).val - P i, ?_⟩) ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hle : (s i).val - P i ≤ (s (Fin.last r)).val - P (Fin.last r) :=
          hsub_mono hs (Fin.le_last i)
        have hlt := (s (Fin.last r)).isLt
        rw [hP_last] at hle
        omega
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact fun _ _ hab ↦ hsub_mono hs hab
      · intro s₁ hs₁ s₂ hs₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
        refine funext fun i ↦ Fin.ext ?_
        have h1 := hP_le_s hs₁ i
        have h2 := hP_le_s hs₂ i
        have hv : (s₁ i).val - P i = (s₂ i).val - P i := congrArg Fin.val (congrFun hEq i)
        omega
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨fun i ↦ ⟨(t i).val + P i, by have := (t i).isLt; have := hP_le i; omega⟩,
          ?_, funext fun _ ↦ Fin.ext (by simp)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        have hmono : (t i.castSucc).val ≤ (t i.succ).val := ht (Fin.castSucc_le_succ i)
        change (t i.castSucc).val + P i.castSucc + d i ≤ (t i.succ).val + P i.succ
        rw [hP_succ i]
        omega
    rw [hbij, card_monotone_fin (r + 1) k, Nat.add_comm (r + 1) k]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    have h1 : J ≤ (s (Fin.last r)).val := hP_last ▸ hP_le_s hs (Fin.last r)
    have _h2 : (s (Fin.last r)).val < m := (s (Fin.last r)).isLt
    omega

private lemma card_shelf_assignments_eq_coeff {r m : ℕ} (hm : 1 ≤ m) (d : Fin r → ℕ) :
    ((Finset.univ.filter fun s : Fin (r + 1) → Fin m ↦
        ∀ i : Fin r, (s i.castSucc).val + d i ≤ (s i.succ).val).card : ℝ) =
      PowerSeries.coeff (m - 1)
        ((PowerSeries.X : PowerSeries ℝ) ^ (∑ i : Fin r, d i) *
          ((1 - PowerSeries.X)⁻¹) ^ (r + 2)) := by
  rw [card_shelf_assignments d, PowerSeries.coeff_X_pow_mul']
  set J := ∑ i : Fin r, d i
  by_cases hJm : J < m
  · have hle : J ≤ m - 1 := by omega
    simp only [hJm, hle, ite_true, coeff_inv_one_sub_X_pow (r + 2) (m - 1 - J) (by omega)]
    congr 1
    have hsum : (r + 1) + (m - 1 - J) = r + 2 + (m - 1 - J) - 1 := by omega
    have hsymm := Nat.choose_symm_of_eq_add hsum.symm
    simpa [Nat.add_comm] using hsymm
  · have hnotle : ¬ J ≤ m - 1 := by omega
    simp only [hJm, hnotle, ite_false, Nat.cast_zero]

private lemma ascValleyCount_perm_eq {r : ℕ} (w : Equiv.Perm (Fin (r + 1))) :
    ascValleyCount (fun i : Fin r ↦ decide (w i.castSucc < w i.succ)) =
      PaperLib.Equiv.Perm.valleyCount w := by
  rw [PaperLib.Equiv.Perm.valleyCount_eq_card, PaperLib.Equiv.Perm.valleySet_eq_filter]
  unfold ascValleyCount
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun i _ ↦ ⟨i.val + 1, by omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
      decide_eq_true_eq] at hi ⊢
    rcases hi with ⟨hF, hT⟩
    let i₀ : Fin r := ⟨i.val, by omega⟩
    have hne : w i₀.castSucc ≠ w i₀.succ := w.injective.ne (by simp [Fin.ext_iff])
    have hgt : w i₀.succ < w i₀.castSucc := lt_of_le_of_ne (not_lt.mp hF) hne.symm
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
    · convert hgt using 2 <;> exact Fin.ext (by simp [i₀])
    · convert hT using 2 <;> exact Fin.ext (by simp)
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      PaperLib.Equiv.Perm.isValleyAt_iff] at hj
    rcases hj with ⟨h1, h2, hgt, hlt⟩
    refine ⟨⟨j.val - 1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt]
    constructor
    · convert hgt.le using 2
      · exact Fin.ext (by simp only [Fin.val_succ]; omega)
      · exact Fin.ext (by simp only [Fin.val_castSucc])
    · convert hlt using 2
      · exact Fin.ext (by simp only [Fin.val_castSucc]; omega)
      · exact Fin.ext (by simp only [Fin.val_succ]; omega)

private lemma labelCond_iff_stepJump {r m : ℕ} (w : Equiv.Perm (Fin (r + 1)))
    (s : Fin (r + 1) → Fin m) (ε : Fin (r + 1) → Bool) (i : Fin r) :
    let b₁ := choiceEquivLabel m (s i.castSucc, ε i.castSucc)
    let b₂ := choiceEquivLabel m (s i.succ, ε i.succ)
    (b₁ ≤ b₂ ∧ (b₁ = b₂ → if b₁.val % 2 = 0 then w i.castSucc < w i.succ
      else w i.succ < w i.castSucc)) ↔
      (s i.castSucc).val +
          stepJump (decide (w i.castSucc < w i.succ)) (ε i.castSucc) (ε i.succ) ≤
        (s i.succ).val := by
  intro b₁ b₂
  have hne : w i.castSucc ≠ w i.succ := w.injective.ne (by simp [Fin.ext_iff])
  have hb₁ : b₁.val = 2 * (s i.castSucc).val + if ε i.castSucc then 1 else 0 := by
    simp [b₁, choiceEquivLabel_apply]
  have hb₂ : b₂.val = 2 * (s i.succ).val + if ε i.succ then 1 else 0 := by
    simp [b₂, choiceEquivLabel_apply]
  have hmod : b₁.val % 2 = if ε i.castSucc then 1 else 0 :=
    choiceEquivLabel_val_mod_two m (s i.castSucc, ε i.castSucc)
  rw [Fin.le_def, Fin.ext_iff, hmod, hb₁, hb₂]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot : ¬ w i.succ < w i.castSucc := not_lt.mpr hlt.le
    cases hε₁ : ε i.castSucc <;> cases hε₂ : ε i.succ <;>
      simp [stepJump, hlt, hnot] <;> omega
  · have hnot : ¬ w i.castSucc < w i.succ := not_lt.mpr hgt.le
    cases hε₁ : ε i.castSucc <;> cases hε₂ : ε i.succ <;>
      simp [stepJump, hgt, hnot] <;> omega

/-- Diaconis–Fulman–Holmes distribution formula for the unbiased $m$-shelf shuffling machine:
for all $n \ge 1$, $m \ge 1$, and $w \in \mathfrak{S}_n$, the output probability of $w$ depends
only on its interior valley count $v(w)$ and equals
`shelfValleyWeight n m (PaperLib.Equiv.Perm.valleyCount w)`. -/
theorem shelfShufflePMF_apply_toReal_eq_shelfValleyWeight {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (w : Equiv.Perm (Fin n)) :
    ((shelfShufflePMF n m hm) w).toReal =
      shelfValleyWeight n m (PaperLib.Equiv.Perm.valleyCount w) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [shelfShufflePMF_apply_toReal]
  let a : Fin r → Bool := fun i ↦ decide (w i.castSucc < w i.succ)
  have hcard_fiber :
      (Finset.univ.filter fun f : Fin (r + 1) → Fin (2 * m) ↦ labelShufflePerm f = w).card =
        ∑ ε : Fin (r + 1) → Bool,
          (Finset.univ.filter fun s : Fin (r + 1) → Fin m ↦
            ∀ i : Fin r, (s i.castSucc).val + stepJump (a i) (ε i.castSucc) (ε i.succ) ≤
              (s i.succ).val).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
        (fun f _ ↦
          ⟨fun i ↦ ((choiceEquivLabel m).symm (f (w i))).2,
            fun i ↦ ((choiceEquivLabel m).symm (f (w i))).1⟩) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [labelShufflePerm_eq_iff] at hf
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      intro i
      have hi := hf i.castSucc (by simp)
      have hsucc : (⟨i.castSucc.val + 1, by simp⟩ : Fin (r + 1)) = i.succ := Fin.ext (by simp)
      rw [hsucc] at hi
      exact (labelCond_iff_stepJump w (fun k ↦ ((choiceEquivLabel m).symm (f (w k))).1)
        (fun k ↦ ((choiceEquivLabel m).symm (f (w k))).2) i).mp
        (by simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using hi)
    · intro f₁ _ f₂ _ hEq
      have hfst := congrArg Sigma.fst hEq
      have hsnd : (fun i ↦ ((choiceEquivLabel m).symm (f₁ (w i))).1) =
          (fun i ↦ ((choiceEquivLabel m).symm (f₂ (w i))).1) := by
        simpa using congrArg Sigma.snd hEq
      refine funext fun c ↦ (choiceEquivLabel m).symm.injective (Prod.ext ?_ ?_)
      · simpa using congrFun hsnd (w.symm c)
      · simpa using congrFun hfst (w.symm c)
    · rintro ⟨ε, s⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      refine ⟨fun c ↦ choiceEquivLabel m (s (w.symm c), ε (w.symm c)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [labelShufflePerm_eq_iff]
        intro j hj
        let i : Fin r := ⟨j.val, by omega⟩
        have hcond := (labelCond_iff_stepJump w s ε i).mpr (hp i)
        have hj1 : i.castSucc = j := Fin.ext rfl
        have hj2 : i.succ = ⟨j.val + 1, hj⟩ := Fin.ext (by simp [i])
        rw [hj1, hj2] at hcond
        simpa only [Equiv.symm_apply_apply] using hcond
      · refine Sigma.ext (funext fun i ↦ ?_) (heq_of_eq (funext fun i ↦ ?_))
        · simp only [Equiv.symm_apply_apply]
        · simp only [Equiv.symm_apply_apply]
  have hcard_real :
      ((Finset.univ.filter fun f : Fin (r + 1) → Fin (2 * m) ↦
          labelShufflePerm f = w).card : ℝ) =
        2 * (4 : ℝ) ^ (PaperLib.Equiv.Perm.valleyCount w) *
          powerSeriesIntCoeff
            ((1 + PowerSeries.X) ^ (r + 1 - 1 - 2 * PaperLib.Equiv.Perm.valleyCount w) *
              ((1 - PowerSeries.X)⁻¹) ^ (r + 1 + 1))
            ((m : ℤ) - PaperLib.Equiv.Perm.valleyCount w - 1) := by
    rw [hcard_fiber, Nat.cast_sum]
    calc
      ∑ ε : Fin (r + 1) → Bool,
          ((Finset.univ.filter fun s : Fin (r + 1) → Fin m ↦
            ∀ i : Fin r, (s i.castSucc).val + stepJump (a i) (ε i.castSucc) (ε i.succ) ≤
              (s i.succ).val).card : ℝ)
          = ∑ ε : Fin (r + 1) → Bool,
              PowerSeries.coeff (m - 1)
                ((PowerSeries.X : PowerSeries ℝ) ^ totalJump a ε *
                  ((1 - PowerSeries.X)⁻¹) ^ (r + 2)) :=
            Finset.sum_congr rfl fun _ _ ↦ card_shelf_assignments_eq_coeff hm _
      _ = PowerSeries.coeff (m - 1)
            ((∑ ε : Fin (r + 1) → Bool, (PowerSeries.X : PowerSeries ℝ) ^ totalJump a ε) *
              ((1 - PowerSeries.X)⁻¹) ^ (r + 2)) := by
            rw [Finset.sum_mul, map_sum]
      _ = PowerSeries.coeff (m - 1)
            (PowerSeries.C (2 * (4 : ℝ) ^ (PaperLib.Equiv.Perm.valleyCount w)) *
              (PowerSeries.X ^ (PaperLib.Equiv.Perm.valleyCount w) *
                ((1 + PowerSeries.X) ^ (r - 2 * PaperLib.Equiv.Perm.valleyCount w) *
                  ((1 - PowerSeries.X)⁻¹) ^ (r + 2)))) := by
            rw [sum_X_pow_totalJump r a, ascValleyCount_perm_eq w]
            congr 1; ring
      _ = 2 * (4 : ℝ) ^ (PaperLib.Equiv.Perm.valleyCount w) *
            powerSeriesIntCoeff
              ((1 + PowerSeries.X) ^ (r + 1 - 1 - 2 * PaperLib.Equiv.Perm.valleyCount w) *
                ((1 - PowerSeries.X)⁻¹) ^ (r + 1 + 1))
              ((m : ℤ) - PaperLib.Equiv.Perm.valleyCount w - 1) := by
            rw [PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq_powerSeriesIntCoeff]
            have hidx : ((m - 1 : ℕ) : ℤ) - (PaperLib.Equiv.Perm.valleyCount w : ℤ) =
                (m : ℤ) - PaperLib.Equiv.Perm.valleyCount w - 1 := by omega
            have hsub : r + 1 - 1 - 2 * PaperLib.Equiv.Perm.valleyCount w =
                r - 2 * PaperLib.Equiv.Perm.valleyCount w := by omega
            rw [hidx, hsub]
  rw [hcard_real, shelfValleyWeight_eq_powerSeriesIntCoeff]
  ring

end DistributionProof

/-! ### Monotonicity of the valley weight and concrete witnesses -/

section Monotonicity

/-- Exact adjacent difference formula for `shelfValleyWeight`: whenever $v + 1 \le (n - 1) / 2$,
$$q_{n,m}(v) - q_{n,m}(v + 1) =
  \frac{4^{v+1}}{2(2m)^n} [t^{m - v - 1}]
  \frac{(1 + t)^{n - 3 - 2v}}{(1 - t)^{n - 1}}.$$ -/
theorem shelfValleyWeight_sub_succ_eq {n m v : ℕ} (hv : v + 1 ≤ (n - 1) / 2) :
    shelfValleyWeight n m v - shelfValleyWeight n m (v + 1) =
      (4 : ℝ) ^ (v + 1) / (2 * (2 * m : ℝ) ^ n) *
        powerSeriesIntCoeff
          ((1 + PowerSeries.X) ^ (n - 3 - 2 * v) * ((1 - PowerSeries.X)⁻¹) ^ (n - 1))
          ((m : ℤ) - v - 1) := by
  have hexp1 : n - 1 - 2 * v = (n - 3 - 2 * v) + 2 := by omega
  have hexp2 : n - 1 - 2 * (v + 1) = n - 3 - 2 * v := by omega
  have hexp3 : n + 1 = (n - 1) + 2 := by omega
  have hidx : (m : ℤ) - ((v + 1 : ℕ) : ℤ) - 1 = ((m : ℤ) - v - 1) - (1 : ℕ) := by
    push_cast; ring
  rw [shelfValleyWeight_eq_powerSeriesIntCoeff, shelfValleyWeight_eq_powerSeriesIntCoeff,
    hexp1, hexp2, hidx, ← powerSeriesIntCoeff_X_pow_mul _ 1, pow_one]
  have hpref : (4 : ℝ) ^ (v + 1 + 1) / (2 * (2 * m : ℝ) ^ n) =
      (4 : ℝ) ^ (v + 1) / (2 * (2 * m : ℝ) ^ n) * 4 := by ring
  rw [hpref, mul_assoc, ← mul_sub, ← powerSeriesIntCoeff_smul, ← powerSeriesIntCoeff_sub]
  congr 2
  have hsmul :
      (4 : ℝ) • (PowerSeries.X *
        ((1 + PowerSeries.X : PowerSeries ℝ) ^ (n - 3 - 2 * v) *
          ((1 - PowerSeries.X)⁻¹) ^ (n + 1))) =
      4 * PowerSeries.X *
        ((1 + PowerSeries.X : PowerSeries ℝ) ^ (n - 3 - 2 * v) *
          ((1 - PowerSeries.X)⁻¹) ^ (n + 1)) := by
    rw [PowerSeries.smul_eq_C_mul, map_ofNat, mul_assoc]
  rw [hsmul]
  have hdiff :
      (1 + PowerSeries.X : PowerSeries ℝ) ^ ((n - 3 - 2 * v) + 2) *
          ((1 - PowerSeries.X)⁻¹) ^ (n + 1) -
        4 * PowerSeries.X *
          ((1 + PowerSeries.X : PowerSeries ℝ) ^ (n - 3 - 2 * v) *
            ((1 - PowerSeries.X)⁻¹) ^ (n + 1)) =
      (1 + PowerSeries.X : PowerSeries ℝ) ^ (n - 3 - 2 * v) *
        (((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) ^ 2 *
          ((1 - PowerSeries.X)⁻¹) ^ (n - 1)) := by
    rw [pow_add, hexp3, pow_add]; ring
  rw [hdiff, one_sub_X_mul_inv, one_pow, one_mul]

/-- Adjacent valley weights satisfy $q_{n,m}(v + 1) \le q_{n,m}(v)$ whenever
$v + 1 \le (n - 1) / 2$. -/
theorem shelfValleyWeight_sub_succ_nonneg {n m v : ℕ} (hv : v + 1 ≤ (n - 1) / 2) :
    0 ≤ shelfValleyWeight n m v - shelfValleyWeight n m (v + 1) := by
  rw [shelfValleyWeight_sub_succ_eq hv]
  exact mul_nonneg (by positivity) (powerSeriesIntCoeff_one_add_mul_inv_one_sub_nonneg _ _ _)

/-- The Diaconis–Fulman–Holmes valley weight $v \mapsto q_{n,m}(v)$ is antitone on the full
admissible valley-count range $0 \le v \le \lfloor (n - 1) / 2 \rfloor$. -/
theorem antitoneOn_shelfValleyWeight (n m : ℕ) :
    AntitoneOn (shelfValleyWeight n m) (Set.Iic ((n - 1) / 2)) := by
  intro v₁ _ v₂ hv₂ hle
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep : shelfValleyWeight n m (v₁ + k + 1) ≤ shelfValleyWeight n m (v₁ + k) :=
      sub_nonneg.mp (shelfValleyWeight_sub_succ_nonneg (by exact hv₂))
    exact hstep.trans (ih (by simp only [Set.mem_Iic] at hv₂ ⊢; omega) (by omega))

/-- Strict adjacent decrease of `shelfValleyWeight`: whenever $v + 1 \le (n - 1) / 2$ and
$v + 1 \le m$, we have $q_{n,m}(v + 1) < q_{n,m}(v)$. -/
theorem shelfValleyWeight_succ_lt {n m v : ℕ} (hv : v + 1 ≤ (n - 1) / 2) (hm : v + 1 ≤ m) :
    shelfValleyWeight n m (v + 1) < shelfValleyWeight n m v := by
  rw [← sub_pos, shelfValleyWeight_sub_succ_eq hv]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine mul_pos (by positivity) ?_
  have hr : (m : ℤ) - v - 1 = ((m - v - 1 : ℕ) : ℤ) := by omega
  rw [hr, powerSeriesIntCoeff_natCast, PowerSeries.coeff_mul]
  set r := m - v - 1
  have hmem : (0, r) ∈ Finset.antidiagonal r := Finset.mem_antidiagonal.mpr (zero_add r)
  have hterm_pos :
      0 < PowerSeries.coeff 0 ((1 + PowerSeries.X : PowerSeries ℝ) ^ (n - 3 - 2 * v)) *
        PowerSeries.coeff r (((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ (n - 1)) := by
    have h1 :
        PowerSeries.coeff 0 ((1 + PowerSeries.X : PowerSeries ℝ) ^ (n - 3 - 2 * v)) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_add, map_one,
        PowerSeries.constantCoeff_X, add_zero, one_pow]
    have h2 : 0 < PowerSeries.coeff r (((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ (n - 1)) := by
      rw [coeff_inv_one_sub_X_pow (n - 1) r (by omega)]
      exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [h1, one_mul]
    exact h2
  exact lt_of_lt_of_le hterm_pos <|
    Finset.single_le_sum (f := fun x : ℕ × ℕ ↦
      PowerSeries.coeff x.1 ((1 + PowerSeries.X : PowerSeries ℝ) ^ (n - 3 - 2 * v)) *
        PowerSeries.coeff x.2 (((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ (n - 1)))
      (fun x _ ↦ mul_nonneg (coeff_one_add_X_pow_nonneg _ _) (coeff_inv_one_sub_X_pow_nonneg _ _))
      hmem

/-- The valley weight $v \mapsto q_{n,m}(v)$ is strictly antitone on
$[0, \min(\lfloor (n - 1) / 2 \rfloor, m)]$. -/
theorem strictAntiOn_shelfValleyWeight (n m : ℕ) :
    StrictAntiOn (shelfValleyWeight n m) (Set.Iic (min ((n - 1) / 2) m)) := by
  intro v₁ _ v₂ hv₂ hlt
  have hv₂_div : v₂ ≤ (n - 1) / 2 := le_trans hv₂ (min_le_left _ _)
  have hv₂_m : v₂ ≤ m := le_trans hv₂ (min_le_right _ _)
  have hsucc_lt : shelfValleyWeight n m (v₁ + 1) < shelfValleyWeight n m v₁ :=
    shelfValleyWeight_succ_lt (by omega) (by omega)
  have hle : shelfValleyWeight n m v₂ ≤ shelfValleyWeight n m (v₁ + 1) :=
    antitoneOn_shelfValleyWeight n m (by simp only [Set.mem_Iic]; omega) hv₂_div (by omega)
  exact lt_of_le_of_lt hle hsucc_lt

/-- Concrete witness at $(n, m, v) = (4, 2, 1)$: $q_{4, 2}(1) = 1 / 32$. -/
theorem shelfValleyWeight_four_two_one : shelfValleyWeight 4 2 1 = 1 / 32 := by
  rw [shelfValleyWeight_eq_powerSeriesIntCoeff]
  have hidx : ((2 : ℕ) : ℤ) - (1 : ℕ) - 1 = 0 := by norm_num
  rw [hidx, powerSeriesIntCoeff_zero]
  simp only [map_mul, map_pow, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_pow,
    PowerSeries.constantCoeff_inv, map_sub, sub_zero, inv_one, mul_one]
  norm_num

/-- Concrete witness at $(n, m, v) = (4, 2, 0)$: $q_{4, 2}(0) = 1 / 16$. -/
theorem shelfValleyWeight_four_two_zero : shelfValleyWeight 4 2 0 = 1 / 16 := by
  have hdiff := shelfValleyWeight_sub_succ_eq (n := 4) (m := 2) (v := 0) (by norm_num)
  have hidx : ((2 : ℕ) : ℤ) - (0 : ℕ) - 1 = ((1 : ℕ) : ℤ) := by norm_num
  rw [hidx, powerSeriesIntCoeff_natCast] at hdiff
  have hcoeff :
      PowerSeries.coeff 1
        ((1 + PowerSeries.X : PowerSeries ℝ) ^ (4 - 3 - 2 * 0) *
          ((1 - PowerSeries.X)⁻¹) ^ (4 - 1)) = 4 := by
    have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [PowerSeries.coeff_mul, hant]
    simp only [Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)), Nat.reduceSub, Nat.mul_zero,
      pow_one]
    have h10 : PowerSeries.coeff 0 (1 + PowerSeries.X : PowerSeries ℝ) = 1 := by simp
    have h11 : PowerSeries.coeff 1 (1 + PowerSeries.X : PowerSeries ℝ) = 1 := by simp
    have h20 : PowerSeries.coeff 0 (((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 3) = 1 := by
      rw [coeff_inv_one_sub_X_pow 3 0 (by omega)]; norm_num
    have h21 : PowerSeries.coeff 1 (((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 3) = 3 := by
      rw [coeff_inv_one_sub_X_pow 3 1 (by omega)]; norm_num
    rw [h10, h11, h20, h21]
    norm_num
  rw [hcoeff, shelfValleyWeight_four_two_one] at hdiff
  linarith

end Monotonicity

end

end PaperLib.ShelfShuffle
