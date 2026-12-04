module

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Periodic Knot Extensions, Periodic B-Splines, and $L^2$ Realization

Develops periodic extensions of univariate Cox–de Boor B-splines over a strictly increasing knot
sequence `ξ₀ < ξ₁ < ⋯ < ξₙ < ξ_{n+1}` with period `T = ξ_{n+1} - ξ₀` and spline degree `k ≤ n`:

1. **Periodic and extended knot sequences**: `BSpline.periodicKnots ξ m` extends `ξ` to a
   `ℤ`-periodic lattice with shift `periodicKnots ξ m (j + m) = periodicKnots ξ m j + (ξ m - ξ 0)`.
   Restricting to `{-k, …, n + 1 + k}` yields the `n + 2k + 2` extended knots
   `BSpline.extendedKnots ξ n k`.
2. **Extended and periodic B-splines**: `BSpline.extendedBSpline ξ n k ℓ` defines the `n + k + 1`
   Cox–de Boor B-splines over `extendedKnots ξ n k`, satisfying period-shift invariance
   `extendedBSpline_add_nat_add_period`. Wrapping the first and last `k`-tuples gives the `n + 1`
   periodic B-splines `BSpline.periodicBSpline ξ n k`, which are nonnegative, bounded by `2`,
   form a partition of unity on `[ξ₀, ξ_{n+1})`, have localized regular and wrap-around supports,
   extend `T`-periodically via `BSpline.periodicBSplineExtension`, and are `ℝ`-linearly
   independent on `[ξ₀, ξ_{n+1})`.
3. **$L^2$ realization and orthogonality**: `BSpline.periodicBSplineLp` embeds each periodic
   B-spline into `Lp ℝ 2 (volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))`. Continuity on open knot
   spans gives `BSpline.linearIndependent_periodicBSplineLp`, hence
   `Module.finrank ℝ (periodicSplineLpSubspace hξ k) = n + 1` for `k ≤ n`. Support bounds
   `BSpline.periodicBSplineLp_support_ae_subset_regular` and
   `BSpline.periodicBSplineLp_support_ae_subset_extra` combine with
   `BSpline.inner_periodicBSplineLp_eq_zero_of_ae_disjoint` for $L^2$-orthogonality.

## Main declarations

* `BSpline.periodicKnots`, `BSpline.periodicKnots_add_nat`, `BSpline.periodicKnots_sub_nat`,
  `BSpline.periodicKnots_eq_of_le`, `BSpline.strictMono_periodicKnots`,
  `BSpline.monotone_periodicKnots`.
* `BSpline.extendedKnots`, `BSpline.strictMono_extendedKnots`, `BSpline.extendedKnots_interior`,
  `BSpline.extendedKnots_left_extra`, `BSpline.extendedKnots_right_extra`,
  `BSpline.extendedKnots_tail_interval_eq_head`.
* `BSpline.extendedBSpline`, `BSpline.extendedBSpline_eq_zBasis`,
  `BSpline.extendedBSpline_add_nat_add_period`, `BSpline.periodicBSpline`,
  `BSpline.periodicBSpline_regular_eq_basis`, `BSpline.periodicBSpline_nonneg`,
  `BSpline.periodicBSpline_le_two`, `BSpline.sum_periodicBSpline_eq_one`,
  `BSpline.regularPeriodicBSpline_support_subset`, `BSpline.extraPeriodicBSpline_support_subset`,
  `BSpline.periodicBSplineExtension`, `BSpline.periodicBSplineExtension_add_period`,
  `BSpline.periodicBSplineExtension_eq_on_Ico`, `BSpline.linearIndependent_periodicBSpline_on_Ico`.
* `BSpline.periodicBSpline_memLp`, `BSpline.periodicBSplineLp`, `BSpline.coeFn_periodicBSplineLp`,
  `BSpline.linearIndependent_periodicBSplineLp`, `BSpline.periodicSplineLpSubspace`,
  `BSpline.finrank_periodicSplineLpSubspace`,
  `BSpline.inner_periodicBSplineLp_eq_zero_of_ae_disjoint`,
  `BSpline.periodicBSplineLp_support_ae_subset_regular`,
  `BSpline.periodicBSplineLp_support_ae_subset_extra`.
-/

public section

namespace BSpline

open MeasureTheory

/-! ### 1. Periodic `ℤ`-Lattice and Extended Knots -/

/-- Periodic `ℤ`-indexed extension of `ξ : ℕ → ℝ` with `m` subintervals and period `ξ m - ξ 0`. -/
@[expose] noncomputable def periodicKnots (ξ : ℕ → ℝ) (m : ℕ) (j : ℤ) : ℝ :=
  ξ (j % (m : ℤ)).toNat + ((j / (m : ℤ) : ℤ) : ℝ) * (ξ m - ξ 0)

/-- Definitional formula for `BSpline.periodicKnots`. -/
theorem periodicKnots_def (ξ : ℕ → ℝ) (m : ℕ) :
    periodicKnots ξ m =
      fun j ↦ ξ (j % (m : ℤ)).toNat + ((j / (m : ℤ) : ℤ) : ℝ) * (ξ m - ξ 0) :=
  rfl

/-- Pointwise evaluation of `BSpline.periodicKnots`. -/
@[simp]
theorem periodicKnots_apply (ξ : ℕ → ℝ) (m : ℕ) (j : ℤ) :
    periodicKnots ξ m j =
      ξ (j % (m : ℤ)).toNat + ((j / (m : ℤ) : ℤ) : ℝ) * (ξ m - ξ 0) :=
  rfl

/-- Shifting the integer knot index by `+ m` adds the period `ξ m - ξ 0` when `1 ≤ m`. -/
theorem periodicKnots_add_nat (ξ : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (j : ℤ) :
    periodicKnots ξ m (j + (m : ℤ)) = periodicKnots ξ m j + (ξ m - ξ 0) := by
  have hm0 : (m : ℤ) ≠ 0 := by omega
  rw [periodicKnots_apply, periodicKnots_apply, Int.add_emod_right,
    Int.add_ediv_of_dvd_right (dvd_refl (m : ℤ)), Int.ediv_self hm0]
  push_cast
  ring

/-- Shifting the integer knot index by `- m` subtracts the period `ξ m - ξ 0` when `1 ≤ m`. -/
theorem periodicKnots_sub_nat (ξ : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (j : ℤ) :
    periodicKnots ξ m (j - (m : ℤ)) = periodicKnots ξ m j - (ξ m - ξ 0) := by
  have h := periodicKnots_add_nat ξ hm (j - (m : ℤ))
  rw [sub_add_cancel] at h
  linarith

/-- On `0 ≤ i ≤ m` with `1 ≤ m`, `BSpline.periodicKnots ξ m i` recovers `ξ i`. -/
theorem periodicKnots_eq_of_le (ξ : ℕ → ℝ) {m i : ℕ} (hm : 1 ≤ m) (hi : i ≤ m) :
    periodicKnots ξ m (i : ℤ) = ξ i := by
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · rw [periodicKnots_apply, Int.emod_eq_of_lt (by omega) (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    simp
  · rw [periodicKnots_apply, Int.emod_self, Int.ediv_self (by omega)]
    simp

/-- Strict monotonicity of `BSpline.periodicKnots ξ m` on `ℤ`. -/
theorem strictMono_periodicKnots {ξ : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hξ : StrictMonoOn ξ (Set.Iic m)) :
    StrictMono (periodicKnots ξ m) := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
  have h0m : ξ 0 < ξ m := hξ (Set.mem_Iic.mpr (Nat.zero_le m)) (Set.mem_Iic.mpr le_rfl) (by omega)
  intro j₁ j₂ hj
  have hr₁_nonneg : 0 ≤ j₁ % (m : ℤ) := Int.emod_nonneg j₁ hm_pos.ne'
  have hr₂_nonneg : 0 ≤ j₂ % (m : ℤ) := Int.emod_nonneg j₂ hm_pos.ne'
  have hr₁_lt : j₁ % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos j₁ hm_pos
  have hr₂_lt : j₂ % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos j₂ hm_pos
  have hj₁ := Int.mul_ediv_add_emod j₁ (m : ℤ)
  have hj₂ := Int.mul_ediv_add_emod j₂ (m : ℤ)
  have hq_le : j₁ / (m : ℤ) ≤ j₂ / (m : ℤ) := by
    by_contra hgt; push Not at hgt; nlinarith
  rw [periodicKnots_apply, periodicKnots_apply]
  rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
  · have hr_lt : j₁ % (m : ℤ) < j₂ % (m : ℤ) := by nlinarith
    have hξ_lt := hξ (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega))
      (show (j₁ % (m : ℤ)).toNat < (j₂ % (m : ℤ)).toNat by omega)
    rw [hq_eq]; linarith
  · have hξ₁_lt := hξ (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr le_rfl)
      (show (j₁ % (m : ℤ)).toNat < m by omega)
    have hξ₂_ge := hξ.monotoneOn (Set.mem_Iic.mpr (Nat.zero_le m))
      (Set.mem_Iic.mpr (by omega)) (Nat.zero_le (j₂ % (m : ℤ)).toNat)
    have hq_step : ((j₁ / (m : ℤ) : ℤ) : ℝ) + 1 ≤ ((j₂ / (m : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hq_lt
    nlinarith

/-- Monotonicity of `BSpline.periodicKnots ξ m` on `ℤ`. -/
theorem monotone_periodicKnots {ξ : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hξ : StrictMonoOn ξ (Set.Iic m)) :
    Monotone (periodicKnots ξ m) :=
  (strictMono_periodicKnots hm hξ).monotone

/-- Extended sequence of `n + 2k + 2` knots adding `k` left and `k` right periodic knots. -/
@[expose] noncomputable def extendedKnots (ξ : ℕ → ℝ) (n k ℓ : ℕ) : ℝ :=
  periodicKnots ξ (n + 1) ((ℓ : ℤ) - (k : ℤ))

/-- Definitional formula for `BSpline.extendedKnots`. -/
theorem extendedKnots_def (ξ : ℕ → ℝ) (n k : ℕ) :
    extendedKnots ξ n k = fun ℓ : ℕ ↦ periodicKnots ξ (n + 1) ((ℓ : ℤ) - (k : ℤ)) :=
  rfl

/-- Pointwise evaluation of `BSpline.extendedKnots`. -/
@[simp]
theorem extendedKnots_apply (ξ : ℕ → ℝ) (n k ℓ : ℕ) :
    extendedKnots ξ n k ℓ = periodicKnots ξ (n + 1) ((ℓ : ℤ) - (k : ℤ)) :=
  rfl

/-- Strict monotonicity of `BSpline.extendedKnots ξ n k`. -/
theorem strictMono_extendedKnots {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) :
    StrictMono (extendedKnots ξ n k) :=
  fun _ _ hab ↦ strictMono_periodicKnots (Nat.succ_pos n) hξ (by omega)

/-- Interior extended knots `BSpline.extendedKnots ξ n k (k + i)` for `i ≤ n + 1` equal `ξ i`. -/
theorem extendedKnots_interior (ξ : ℕ → ℝ) {n i : ℕ} (k : ℕ) (hi : i ≤ n + 1) :
    extendedKnots ξ n k (k + i) = ξ i := by
  rw [extendedKnots_apply, show ((k + i : ℕ) : ℤ) - (k : ℤ) = (i : ℤ) by omega]
  exact periodicKnots_eq_of_le ξ (Nat.succ_pos n) hi

/-- Left extra knots (`j < k`) equal `ξ (n + 1 - k + j) - (ξ (n + 1) - ξ 0)`. -/
theorem extendedKnots_left_extra (ξ : ℕ → ℝ) {n k j : ℕ} (hkn : k ≤ n + 1) (hj : j < k) :
    extendedKnots ξ n k j = ξ (n + 1 - k + j) - (ξ (n + 1) - ξ 0) := by
  rw [extendedKnots_apply,
    show (j : ℤ) - (k : ℤ) = ((n + 1 - k + j : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) by omega,
    periodicKnots_sub_nat ξ (Nat.succ_pos n), periodicKnots_eq_of_le ξ (Nat.succ_pos n) (by omega)]

/-- Right extra knots (`i ≤ k`) equal `ξ i + (ξ (n + 1) - ξ 0)`. -/
theorem extendedKnots_right_extra (ξ : ℕ → ℝ) {n k i : ℕ} (hkn : k ≤ n + 1) (hi : i ≤ k) :
    extendedKnots ξ n k (k + n + 1 + i) = ξ i + (ξ (n + 1) - ξ 0) := by
  rw [extendedKnots_apply,
    show ((k + n + 1 + i : ℕ) : ℤ) - (k : ℤ) = (i : ℤ) + ((n + 1 : ℕ) : ℤ) by omega,
    periodicKnots_add_nat ξ (Nat.succ_pos n), periodicKnots_eq_of_le ξ (Nat.succ_pos n) (by omega)]

/-- Shifted tail segments of `BSpline.extendedKnots` match head segment lengths identically. -/
theorem extendedKnots_tail_interval_eq_head (ξ : ℕ → ℝ) (n k m : ℕ) :
    extendedKnots ξ n k (n + 1 + m + 1) - extendedKnots ξ n k (n + 1 + m) =
      extendedKnots ξ n k (m + 1) - extendedKnots ξ n k m := by
  rw [extendedKnots_apply, extendedKnots_apply, extendedKnots_apply, extendedKnots_apply,
    show ((n + 1 + m + 1 : ℕ) : ℤ) - (k : ℤ) =
      (((m + 1 : ℕ) : ℤ) - (k : ℤ)) + ((n + 1 : ℕ) : ℤ) by omega,
    show ((n + 1 + m : ℕ) : ℤ) - (k : ℤ) =
      ((m : ℤ) - (k : ℤ)) + ((n + 1 : ℕ) : ℤ) by omega,
    periodicKnots_add_nat ξ (Nat.succ_pos n), periodicKnots_add_nat ξ (Nat.succ_pos n)]
  ring

/-! ### 2. Extended and Periodic Cox–de Boor B-Splines -/

/-- The `ℓ`-th Cox–de Boor B-spline of degree `k` over `BSpline.extendedKnots ξ n k`. -/
@[expose] noncomputable def extendedBSpline (ξ : ℕ → ℝ) (n k ℓ : ℕ) (x : ℝ) : ℝ :=
  BSpline.basis (extendedKnots ξ n k) k ℓ x

/-- Definitional formula for `BSpline.extendedBSpline`. -/
theorem extendedBSpline_def (ξ : ℕ → ℝ) (n k ℓ : ℕ) :
    extendedBSpline ξ n k ℓ = BSpline.basis (extendedKnots ξ n k) k ℓ :=
  rfl

/-- Pointwise evaluation of `BSpline.extendedBSpline`. -/
@[simp]
theorem extendedBSpline_apply (ξ : ℕ → ℝ) (n k ℓ : ℕ) (x : ℝ) :
    extendedBSpline ξ n k ℓ x = BSpline.basis (extendedKnots ξ n k) k ℓ x :=
  rfl

/-- Bridge expressing `BSpline.extendedBSpline ξ n k ℓ x` via `BSpline.zBasis`. -/
theorem extendedBSpline_eq_zBasis (ξ : ℕ → ℝ) (n k ℓ : ℕ) (x : ℝ) :
    extendedBSpline ξ n k ℓ x =
      BSpline.zBasis (periodicKnots ξ (n + 1)) k (1 - (k : ℤ) + (ℓ : ℤ)) x := by
  rw [BSpline.zBasis_eq_basis_shift]
  have hfn : (fun j : ℕ ↦ periodicKnots ξ (n + 1) (1 - (k : ℤ) + (j : ℤ) - 1)) =
      extendedKnots ξ n k := by
    funext j; rw [extendedKnots_apply]; congr 1; omega
  rw [hfn, extendedBSpline_apply]

private lemma zBasis_shift_period {t : ℤ → ℝ} {m : ℤ} {T : ℝ}
    (ht : ∀ i : ℤ, t (i + m) = t i + T) (p : ℕ) (i : ℤ) (x : ℝ) :
    BSpline.zBasis t p (i + m) (x + T) = BSpline.zBasis t p i x := by
  induction p generalizing i with
  | zero =>
    rw [BSpline.zBasis_zero, BSpline.zBasis_zero,
      show i + m - 1 = (i - 1) + m by omega, ht (i - 1), ht i]
    have hiff : t (i - 1) + T ≤ x + T ∧ x + T < t i + T ↔ t (i - 1) ≤ x ∧ x < t i :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    simp only [hiff]
  | succ p ih =>
    rw [BSpline.zBasis_succ, BSpline.zBasis_succ]
    have hk1 : t (i + m - 1) = t (i - 1) + T := by
      rw [show i + m - 1 = (i - 1) + m by omega, ht]
    have hk2 : t (i + m + (p : ℤ)) = t (i + (p : ℤ)) + T := by
      rw [show i + m + (p : ℤ) = (i + (p : ℤ)) + m by omega, ht]
    have hk3 : t (i + m + (p : ℤ) + 1) = t (i + (p : ℤ) + 1) + T := by
      rw [show i + m + (p : ℤ) + 1 = (i + (p : ℤ) + 1) + m by omega, ht]
    have hk4 : t (i + m) = t i + T := ht i
    have hz2 : BSpline.zBasis t p (i + m + 1) (x + T) = BSpline.zBasis t p (i + 1) x := by
      rw [show i + m + 1 = (i + 1) + m by omega, ih (i + 1)]
    rw [hk1, hk2, hk3, hk4, ih i, hz2]
    congr 1
    · by_cases heq : t (i + (p : ℤ)) = t (i - 1)
      · rw [heq]; ring
      · simp
    · by_cases heq : t (i + (p : ℤ) + 1) = t i
      · rw [heq]; ring
      · simp

/-- Exact period-shift invariance of extended B-splines. -/
theorem extendedBSpline_add_nat_add_period (ξ : ℕ → ℝ) (n k j : ℕ) (x : ℝ) :
    extendedBSpline ξ n k (n + 1 + j) (x + (ξ (n + 1) - ξ 0)) =
      extendedBSpline ξ n k j x := by
  rw [extendedBSpline_eq_zBasis, extendedBSpline_eq_zBasis,
    show 1 - (k : ℤ) + ((n + 1 + j : ℕ) : ℤ) =
      (1 - (k : ℤ) + (j : ℤ)) + ((n + 1 : ℕ) : ℤ) by omega]
  exact zBasis_shift_period (periodicKnots_add_nat ξ (Nat.succ_pos n)) k _ x

/-- The `n + 1` periodic B-splines of degree `k` (`k ≤ n + 1`) over `ξ₀ < ⋯ < ξ_{n+1}`. -/
@[expose] noncomputable def periodicBSpline (ξ : ℕ → ℝ) (n k : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    ℝ :=
  if i.1 < n + 1 - k then
    extendedBSpline ξ n k (k + i.1) x
  else
    let j := i.1 - (n + 1 - k)
    extendedBSpline ξ n k j x + extendedBSpline ξ n k (n + 1 + j) x

/-- Definitional formula for `BSpline.periodicBSpline`. -/
theorem periodicBSpline_def (ξ : ℕ → ℝ) (n k : ℕ) (i : Fin (n + 1)) :
    periodicBSpline ξ n k i = fun x ↦
      if i.1 < n + 1 - k then
        extendedBSpline ξ n k (k + i.1) x
      else
        let j := i.1 - (n + 1 - k)
        extendedBSpline ξ n k j x + extendedBSpline ξ n k (n + 1 + j) x :=
  rfl

/-- Pointwise evaluation of `BSpline.periodicBSpline`. -/
@[simp]
theorem periodicBSpline_apply (ξ : ℕ → ℝ) (n k : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    periodicBSpline ξ n k i x =
      if i.1 < n + 1 - k then
        extendedBSpline ξ n k (k + i.1) x
      else
        let j := i.1 - (n + 1 - k)
        extendedBSpline ξ n k j x + extendedBSpline ξ n k (n + 1 + j) x :=
  rfl

/-- Regular interior periodic B-splines (`i.1 < n + 1 - k`) coincide with `BSpline.basis`. -/
theorem periodicBSpline_regular_eq_basis (ξ : ℕ → ℝ) {n k : ℕ} {i : Fin (n + 1)}
    (hi : i.1 < n + 1 - k) (x : ℝ) :
    periodicBSpline ξ n k i x = BSpline.basis ξ k i.1 x := by
  simp only [periodicBSpline_apply, hi, ↓reduceIte]
  rw [extendedBSpline_eq_zBasis,
    show 1 - (k : ℤ) + ((k + i.1 : ℕ) : ℤ) = 1 + (i.1 : ℤ) by omega]
  have hzc := BSpline.zBasis_congr_knots (t₁ := periodicKnots ξ (n + 1))
    (t₂ := fun z : ℤ ↦ ξ z.toNat) k (1 + (i.1 : ℤ)) x fun z hz ↦ by
      rw [Finset.mem_Icc] at hz
      have hzm : z.toNat ≤ n + 1 := by omega
      rw [show z = (z.toNat : ℤ) by omega, periodicKnots_eq_of_le ξ (Nat.succ_pos n) hzm,
        Int.toNat_natCast]
  rw [hzc, BSpline.zBasis_eq_basis_shift]
  congr 1; funext j; congr 1; omega

/-- Global nonnegativity of `BSpline.periodicBSpline`. -/
theorem periodicBSpline_nonneg {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    0 ≤ periodicBSpline ξ n k i x := by
  have hmono : Monotone (extendedKnots ξ n k) := (strictMono_extendedKnots hξ k).monotone
  rw [periodicBSpline_apply]
  split_ifs
  · exact BSpline.basis_nonneg hmono k _ x
  · exact add_nonneg (BSpline.basis_nonneg hmono k _ x) (BSpline.basis_nonneg hmono k _ x)

/-- Global upper bound `periodicBSpline ξ n k i x ≤ 2`. -/
theorem periodicBSpline_le_two {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    periodicBSpline ξ n k i x ≤ 2 := by
  have hmono : Monotone (extendedKnots ξ n k) := (strictMono_extendedKnots hξ k).monotone
  rw [periodicBSpline_apply]
  split_ifs
  · exact (BSpline.basis_le_one hmono k _ x).trans one_le_two
  · dsimp only
    have h1 := BSpline.basis_le_one hmono k (i.1 - (n + 1 - k)) x
    have h2 := BSpline.basis_le_one hmono k (n + 1 + (i.1 - (n + 1 - k))) x
    exact add_le_add h1 h2 |>.trans (by norm_num)

private noncomputable def periodicIdx (n : ℕ) (r : ℤ) : Fin (n + 1) :=
  ⟨((r - 1) % ((n + 1 : ℕ) : ℤ)).toNat, by
    have hm : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
    have h1 := Int.emod_nonneg (r - 1) hm.ne'
    have h2 := Int.emod_lt_of_pos (r - 1) hm
    omega⟩

private lemma periodicIdx_natCast {n i : ℕ} (hi : i < n + 1) :
    periodicIdx n ((i : ℤ) + 1) = ⟨i, hi⟩ := by
  ext
  dsimp [periodicIdx]
  rw [show (i : ℤ) + 1 - 1 = (i : ℤ) by omega, Int.emod_eq_of_lt (by omega) (by omega)]
  simp

private lemma sum_mul_periodicBSpline_eq_sum_zBasis (ξ : ℕ → ℝ) {n k : ℕ} (hkn : k ≤ n + 1)
    (c : Fin (n + 1) → ℝ) (x : ℝ) :
    ∑ i : Fin (n + 1), c i * periodicBSpline ξ n k i x =
      ∑ r ∈ Finset.Icc (1 - (k : ℤ)) (n + 1 : ℤ),
        c (periodicIdx n r) * BSpline.zBasis (periodicKnots ξ (n + 1)) k r x := by
  have hfin : ∑ i : Fin (n + 1), c i * periodicBSpline ξ n k i x =
      ∑ idx ∈ Finset.range ((n + 1 - k) + k),
        if h : idx < n + 1 then c ⟨idx, h⟩ * periodicBSpline ξ n k ⟨idx, h⟩ x else 0 := by
    rw [show (n + 1 - k) + k = n + 1 by omega, ← Fin.sum_univ_eq_sum_range
      (fun idx ↦ if h : idx < n + 1 then c ⟨idx, h⟩ * periodicBSpline ξ n k ⟨idx, h⟩ x else 0)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  have hrhs : ∑ r ∈ Finset.Icc (1 - (k : ℤ)) (n + 1 : ℤ),
        c (periodicIdx n r) * BSpline.zBasis (periodicKnots ξ (n + 1)) k r x =
      ∑ ℓ ∈ Finset.range (k + (n + 1 - k) + k),
        c (periodicIdx n (1 - (k : ℤ) + (ℓ : ℤ))) * extendedBSpline ξ n k ℓ x := by
    rw [show k + (n + 1 - k) + k = n + k + 1 by omega]
    refine Finset.sum_bij (fun r _ ↦ (r + (k : ℤ) - 1).toNat)
      (fun r hr ↦ by rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
      (fun ℓ hℓ ↦ ⟨1 - (k : ℤ) + (ℓ : ℤ),
        Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hℓ; omega⟩, by omega⟩)
      (fun r hr ↦ by
        rw [Finset.mem_Icc] at hr
        rw [extendedBSpline_eq_zBasis,
          show 1 - (k : ℤ) + (((r + (k : ℤ) - 1).toNat : ℕ) : ℤ) = r by omega])
  rw [hfin, Finset.sum_range_add, hrhs, Finset.sum_range_add, Finset.sum_range_add]
  have hmid :
      ∑ i ∈ Finset.range (n + 1 - k),
        (if h : i < n + 1 then c ⟨i, h⟩ * periodicBSpline ξ n k ⟨i, h⟩ x else 0) =
      ∑ i ∈ Finset.range (n + 1 - k),
        c (periodicIdx n (1 - (k : ℤ) + ((k + i : ℕ) : ℤ))) *
          extendedBSpline ξ n k (k + i) x := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < n + 1 - k := Finset.mem_range.mp hi
    have hlt : i < n + 1 := by omega
    rw [show (if h : i < n + 1 then c ⟨i, h⟩ * periodicBSpline ξ n k ⟨i, h⟩ x else 0) =
        c ⟨i, hlt⟩ * periodicBSpline ξ n k ⟨i, hlt⟩ x from dite_eq_left hlt,
      show 1 - (k : ℤ) + ((k + i : ℕ) : ℤ) = (i : ℤ) + 1 by omega,
      periodicIdx_natCast hlt]
    simp [periodicBSpline_apply, hi']
  have hwrap :
      ∑ j ∈ Finset.range k,
        (if h : (n + 1 - k) + j < n + 1 then
          c ⟨(n + 1 - k) + j, h⟩ * periodicBSpline ξ n k ⟨(n + 1 - k) + j, h⟩ x else 0) =
      (∑ j ∈ Finset.range k,
        c (periodicIdx n (1 - (k : ℤ) + (j : ℤ))) * extendedBSpline ξ n k j x) +
      (∑ j ∈ Finset.range k,
        c (periodicIdx n (1 - (k : ℤ) + ((k + (n + 1 - k) + j : ℕ) : ℤ))) *
          extendedBSpline ξ n k (k + (n + 1 - k) + j) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < k := Finset.mem_range.mp hj
    have hlt : (n + 1 - k) + j < n + 1 := by omega
    have hnot : ¬ ((n + 1 - k) + j < n + 1 - k) := by omega
    have hidx1 : periodicIdx n (1 - (k : ℤ) + (j : ℤ)) = ⟨(n + 1 - k) + j, hlt⟩ := by
      ext; dsimp [periodicIdx]
      have hm1 : 1 - (k : ℤ) + (j : ℤ) - 1 =
          (((n + 1 - k + j : ℕ) : ℤ)) - ((n : ℤ) + 1) := by omega
      rw [hm1, Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    have hidx2 : periodicIdx n (1 - (k : ℤ) + ((k + (n + 1 - k) + j : ℕ) : ℤ)) =
        ⟨(n + 1 - k) + j, hlt⟩ := by
      rw [show 1 - (k : ℤ) + ((k + (n + 1 - k) + j : ℕ) : ℤ) =
        (((n + 1 - k) + j : ℕ) : ℤ) + 1 by omega]
      exact periodicIdx_natCast hlt
    rw [show (if h : (n + 1 - k) + j < n + 1 then
          c ⟨(n + 1 - k) + j, h⟩ * periodicBSpline ξ n k ⟨(n + 1 - k) + j, h⟩ x else 0) =
        c ⟨(n + 1 - k) + j, hlt⟩ * periodicBSpline ξ n k ⟨(n + 1 - k) + j, hlt⟩ x
        from dite_eq_left hlt, hidx1, hidx2]
    simp only [periodicBSpline_apply, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [show k + (n + 1 - k) + j = n + 1 + j by omega]; ring
  linarith

/-- **Partition of unity on `[ξ₀, ξ_{n+1})`**: for `k ≤ n + 1`, the `n + 1` periodic B-splines
sum to `1` on `Set.Ico (ξ 0) (ξ (n + 1))`. -/
theorem sum_periodicBSpline_eq_one {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n + 1)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) {x : ℝ} (hx : x ∈ Set.Ico (ξ 0) (ξ (n + 1))) :
    ∑ i : Fin (n + 1), periodicBSpline ξ n k i x = 1 := by
  have hmono : Monotone (periodicKnots ξ (n + 1)) := monotone_periodicKnots (Nat.succ_pos n) hξ
  have hsum := sum_mul_periodicBSpline_eq_sum_zBasis ξ hkn (fun _ ↦ (1 : ℝ)) x
  simp only [one_mul] at hsum
  have hx_t : x ∈ Set.Ico (periodicKnots ξ (n + 1) (0 : ℤ))
      (periodicKnots ξ (n + 1) ((n + 1 : ℕ) : ℤ)) := by
    have h0 : periodicKnots ξ (n + 1) (0 : ℤ) = ξ 0 := by
      simp
    have hn : periodicKnots ξ (n + 1) ((n + 1 : ℕ) : ℤ) = ξ (n + 1) :=
      periodicKnots_eq_of_le ξ (Nat.succ_pos n) le_rfl
    rwa [h0, hn]
  obtain ⟨m, hm, hxm⟩ := BSpline.exists_mem_Ico_knot_span hmono hx_t
  rw [Finset.mem_Icc] at hm
  have htrunc := BSpline.sum_mul_zBasis_Icc_eq_of_mem_Ico hmono (fun _ ↦ (1 : ℝ)) (p := k)
    (l := 1 - (k : ℤ)) (u := (n + 1 : ℤ)) (by omega) (by omega) hxm
  simp only [one_mul] at htrunc
  rw [hsum, htrunc]
  exact BSpline.sum_zBasis_eq_one_of_mem_Ico hmono k m hxm

/-- Support localization of a regular interior periodic B-spline (`i.1 < n + 1 - k`). -/
theorem regularPeriodicBSpline_support_subset {ξ : ℕ → ℝ} {n k : ℕ} {i : Fin (n + 1)}
    (hi : i.1 < n + 1 - k) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) {x : ℝ}
    (hne : periodicBSpline ξ n k i x ≠ 0) :
    x ∈ Set.Ico (ξ i.1) (ξ (i.1 + k + 1)) := by
  have hmono : Monotone (extendedKnots ξ n k) := (strictMono_extendedKnots hξ k).monotone
  simp only [periodicBSpline_apply, hi, ↓reduceIte, extendedBSpline_apply] at hne
  have hmem := BSpline.mem_Ico_of_basis_ne_zero hmono hne
  have hlo : extendedKnots ξ n k (k + i.1) = ξ i.1 := extendedKnots_interior ξ k (by omega)
  have hhi : extendedKnots ξ n k (k + i.1 + k + 1) = ξ (i.1 + k + 1) := by
    rw [show k + i.1 + k + 1 = k + (i.1 + k + 1) by omega]
    exact extendedKnots_interior ξ k (by omega)
  exact ⟨hlo ▸ hmem.1, hhi ▸ hmem.2⟩

/-- Support localization of the `j`-th extra periodic B-spline (`j < k`) on `[ξ₀, ξ_{n+1})`. -/
theorem extraPeriodicBSpline_support_subset {ξ : ℕ → ℝ} {n k j : ℕ} (hkn : k ≤ n + 1)
    (hj : j < k) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) {x : ℝ}
    (hx : x ∈ Set.Ico (ξ 0) (ξ (n + 1)))
    (hne : periodicBSpline ξ n k ⟨(n + 1 - k) + j, by omega⟩ x ≠ 0) :
    x ∈ Set.Ico (ξ 0) (ξ (j + 1)) ∪ Set.Ico (ξ (n + 1 - k + j)) (ξ (n + 1)) := by
  have hmono : Monotone (extendedKnots ξ n k) := (strictMono_extendedKnots hξ k).monotone
  have hnot : ¬ ((n + 1 - k) + j < n + 1 - k) := by omega
  simp only [periodicBSpline_apply, hnot, ↓reduceIte, Nat.add_sub_cancel_left] at hne
  by_cases h1 : extendedBSpline ξ n k j x ≠ 0
  · left
    have hmem := BSpline.mem_Ico_of_basis_ne_zero hmono h1
    have hhi : extendedKnots ξ n k (j + k + 1) = ξ (j + 1) := by
      rw [show j + k + 1 = k + (j + 1) by omega]; exact extendedKnots_interior ξ k (by omega)
    exact ⟨hx.1, hhi ▸ hmem.2⟩
  · push Not at h1
    rw [h1, zero_add] at hne
    right
    have hmem := BSpline.mem_Ico_of_basis_ne_zero hmono hne
    have hlo : extendedKnots ξ n k (n + 1 + j) = ξ (n + 1 - k + j) := by
      rw [show n + 1 + j = k + (n + 1 - k + j) by omega]
      exact extendedKnots_interior ξ k (by omega)
    exact ⟨hlo ▸ hmem.1, hx.2⟩

/-- `T`-periodic extension of the `i`-th periodic B-spline to `ℝ`. -/
@[expose] noncomputable def periodicBSplineExtension (ξ : ℕ → ℝ) (n k : ℕ) (i : Fin (n + 1))
    (x : ℝ) : ℝ :=
  let T := ξ (n + 1) - ξ 0
  periodicBSpline ξ n k i (x - (⌊(x - ξ 0) / T⌋ : ℝ) * T)

/-- Definitional formula for `BSpline.periodicBSplineExtension`. -/
theorem periodicBSplineExtension_def (ξ : ℕ → ℝ) (n k : ℕ) (i : Fin (n + 1)) :
    periodicBSplineExtension ξ n k i = fun x ↦
      let T := ξ (n + 1) - ξ 0
      periodicBSpline ξ n k i (x - (⌊(x - ξ 0) / T⌋ : ℝ) * T) :=
  rfl

/-- Pointwise evaluation of `BSpline.periodicBSplineExtension`. -/
@[simp]
theorem periodicBSplineExtension_apply (ξ : ℕ → ℝ) (n k : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    periodicBSplineExtension ξ n k i x =
      let T := ξ (n + 1) - ξ 0
      periodicBSpline ξ n k i (x - (⌊(x - ξ 0) / T⌋ : ℝ) * T) :=
  rfl

/-- Exact `T`-periodicity of `BSpline.periodicBSplineExtension` for `ξ 0 < ξ (n + 1)`. -/
theorem periodicBSplineExtension_add_period {ξ : ℕ → ℝ} {n : ℕ} (hξ : ξ 0 < ξ (n + 1))
    (k : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    periodicBSplineExtension ξ n k i (x + (ξ (n + 1) - ξ 0)) =
      periodicBSplineExtension ξ n k i x := by
  have hT : 0 < ξ (n + 1) - ξ 0 := sub_pos.mpr hξ
  dsimp only [periodicBSplineExtension]
  have hdiv : (x + (ξ (n + 1) - ξ 0) - ξ 0) / (ξ (n + 1) - ξ 0) =
      (x - ξ 0) / (ξ (n + 1) - ξ 0) + 1 := by field_simp [hT.ne']; ring
  rw [hdiv, Int.floor_add_one]
  push_cast; congr 1; ring

/-- On `[ξ₀, ξ_{n+1})`, `BSpline.periodicBSplineExtension` equals `BSpline.periodicBSpline`. -/
theorem periodicBSplineExtension_eq_on_Ico {ξ : ℕ → ℝ} {n : ℕ} (hξ : ξ 0 < ξ (n + 1))
    (k : ℕ) (i : Fin (n + 1)) {x : ℝ} (hx : x ∈ Set.Ico (ξ 0) (ξ (n + 1))) :
    periodicBSplineExtension ξ n k i x = periodicBSpline ξ n k i x := by
  have hT : 0 < ξ (n + 1) - ξ 0 := sub_pos.mpr hξ
  dsimp only [periodicBSplineExtension]
  have hfl : ⌊(x - ξ 0) / (ξ (n + 1) - ξ 0)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hT.le, (div_lt_one hT).mpr (by linarith [hx.2])⟩
  rw [hfl]; simp

private lemma periodicKnots_Ioo_eq {ξ : ℕ → ℝ} {n s : ℕ} (hs : s ≤ n) :
    Set.Ioo (periodicKnots ξ (n + 1) ((s + 1 : ℤ) - 1))
        (periodicKnots ξ (n + 1) (s + 1 : ℤ)) =
      Set.Ioo (ξ s) (ξ (s + 1)) := by
  have hs0 : periodicKnots ξ (n + 1) ((s + 1 : ℤ) - 1) = ξ s := by
    rw [show (s + 1 : ℤ) - 1 = (s : ℤ) by omega]
    exact periodicKnots_eq_of_le ξ (Nat.succ_pos n) (by omega)
  have hs1 : periodicKnots ξ (n + 1) (s + 1 : ℤ) = ξ (s + 1) := by
    rw [show (s + 1 : ℤ) = ((s + 1 : ℕ) : ℤ) by omega]
    exact periodicKnots_eq_of_le ξ (Nat.succ_pos n) (by omega)
  rw [hs0, hs1]

private lemma eq_zero_of_sum_periodicBSpline_eq_zero_on_Ioo {ξ : ℕ → ℝ} {n k : ℕ}
    (hkn : k ≤ n) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (c : Fin (n + 1) → ℝ)
    (hvanish : ∀ s ≤ n, ∀ x ∈ Set.Ioo (ξ s) (ξ (s + 1)),
      ∑ i : Fin (n + 1), c i * periodicBSpline ξ n k i x = 0) :
    ∀ i : Fin (n + 1), c i = 0 := by
  have hmono_t := monotone_periodicKnots (Nat.succ_pos n) hξ
  intro i
  have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
  have hlt_i : periodicKnots ξ (n + 1) ((i.1 + 1 : ℤ) - 1) <
      periodicKnots ξ (n + 1) (i.1 + 1 : ℤ) := by
    have h1 := hξ (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (Nat.lt_succ_self i.1)
    rwa [← periodicKnots_eq_of_le ξ (Nat.succ_pos n) (by omega : i.1 ≤ n + 1),
      ← periodicKnots_eq_of_le ξ (Nat.succ_pos n) (by omega : i.1 + 1 ≤ n + 1),
      show ((i.1 : ℕ) : ℤ) = (i.1 + 1 : ℤ) - 1 by omega,
      show ((i.1 + 1 : ℕ) : ℤ) = (i.1 + 1 : ℤ) by omega] at h1
  have hzero := BSpline.eq_zero_of_sum_zBasis_eq_zero_on_Ioo hmono_t k (i.1 + 1 : ℤ) hlt_i
    (fun r ↦ c (periodicIdx n r)) (fun x hx ↦ ?_) ((i.1 : ℤ) + 1)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · rwa [periodicIdx_natCast i.2] at hzero
  · have hx_oo : x ∈ Set.Ioo (ξ i.1) (ξ (i.1 + 1)) := by rwa [← periodicKnots_Ioo_eq hi_le]
    have hx_co : x ∈ Set.Ico (periodicKnots ξ (n + 1) ((i.1 + 1 : ℤ) - 1))
        (periodicKnots ξ (n + 1) (i.1 + 1 : ℤ)) := ⟨hx.1.le, hx.2⟩
    rw [← BSpline.sum_mul_zBasis_Icc_eq_of_mem_Ico hmono_t (fun r ↦ c (periodicIdx n r)) (p := k)
      (l := 1 - (k : ℤ)) (u := (n + 1 : ℤ)) (by omega) (by omega) hx_co,
      ← sum_mul_periodicBSpline_eq_sum_zBasis ξ (by omega) c x]
    exact hvanish i.1 hi_le x hx_oo

/-- **Pointwise linear independence on `[ξ₀, ξ_{n+1})`**: for `k ≤ n`, the `n + 1` periodic
B-splines are `ℝ`-linearly independent on `Set.Ico (ξ 0) (ξ (n + 1))`. -/
theorem linearIndependent_periodicBSpline_on_Ico {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    LinearIndependent ℝ
      (fun i : Fin (n + 1) ↦
        fun x : Set.Ico (ξ 0) (ξ (n + 1)) ↦ periodicBSpline ξ n k i x.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  refine eq_zero_of_sum_periodicBSpline_eq_zero_on_Ioo hkn hξ c fun s hs x hx ↦ ?_
  have h0s : ξ 0 ≤ ξ s :=
    hξ.monotoneOn (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr (by omega)) (Nat.zero_le s)
  have hsn : ξ (s + 1) ≤ ξ (n + 1) :=
    hξ.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr le_rfl) (by omega)
  have h0 := congr_fun hc ⟨x, ⟨h0s.trans hx.1.le, hx.2.trans_le hsn⟩⟩
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h0

/-! ### 3. Concrete $L^2$ Realization, Linear Independence, and Orthogonality -/

private lemma continuousOn_zBasis_Ioo {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i m : ℤ) :
    ContinuousOn (BSpline.zBasis t p i) (Set.Ioo (t (m - 1)) (t m)) := by
  intro x hx
  cases p with
  | zero =>
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)] with y hy
    rcases lt_trichotomy i m with hlt | rfl | hgt
    · have hle : t i ≤ t (m - 1) := ht (by omega)
      rw [BSpline.zBasis_zero_of_not_mem_Ico (fun h ↦ not_lt_of_ge hle (hy.1.trans h.2)),
        BSpline.zBasis_zero_of_not_mem_Ico (fun h ↦ not_lt_of_ge hle (hx.1.trans h.2))]
    · rw [BSpline.zBasis_zero_of_mem_Ico ⟨hy.1.le, hy.2⟩,
        BSpline.zBasis_zero_of_mem_Ico ⟨hx.1.le, hx.2⟩]
    · have hle : t m ≤ t (i - 1) := ht (by omega)
      rw [BSpline.zBasis_zero_of_not_mem_Ico (fun h ↦ not_lt_of_ge hle (h.1.trans_lt hy.2)),
        BSpline.zBasis_zero_of_not_mem_Ico (fun h ↦ not_lt_of_ge hle (h.1.trans_lt hx.2))]
  | succ q =>
    exact (BSpline.hasDerivAt_zBasis_succ ht q i hx).continuousAt.continuousWithinAt

/-- Continuity of `BSpline.extendedBSpline ξ n k ℓ` on each open knot span `(ξ s, ξ (s + 1))`. -/
theorem continuousOn_extendedBSpline_Ioo {ξ : ℕ → ℝ} {n k s : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hs : s ≤ n) (ℓ : ℕ) :
    ContinuousOn (extendedBSpline ξ n k ℓ) (Set.Ioo (ξ s) (ξ (s + 1))) := by
  rw [← periodicKnots_Ioo_eq hs]
  exact (continuousOn_zBasis_Ioo (monotone_periodicKnots (Nat.succ_pos n) hξ) k
    (1 - (k : ℤ) + (ℓ : ℤ)) (s + 1 : ℤ)).congr fun x _ ↦ extendedBSpline_eq_zBasis ξ n k ℓ x

/-- Continuity of `BSpline.periodicBSpline ξ n k i` on each open knot span `(ξ s, ξ (s + 1))`. -/
theorem continuousOn_periodicBSpline_Ioo {ξ : ℕ → ℝ} {n k s : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hs : s ≤ n) (i : Fin (n + 1)) :
    ContinuousOn (periodicBSpline ξ n k i) (Set.Ioo (ξ s) (ξ (s + 1))) := by
  by_cases hi : i.1 < n + 1 - k
  · exact (continuousOn_extendedBSpline_Ioo (k := k) hξ hs (k + i.1)).congr fun x _ ↦
      by simp only [periodicBSpline_apply, hi, ↓reduceIte]
  · exact ((continuousOn_extendedBSpline_Ioo (k := k) hξ hs (i.1 - (n + 1 - k))).add
      (continuousOn_extendedBSpline_Ioo (k := k) hξ hs
        (n + 1 + (i.1 - (n + 1 - k))))).congr
      fun x _ ↦ by
        simp only [periodicBSpline_apply, hi, ↓reduceIte]
        exact (Pi.add_apply _ _ x).symm

private lemma measurable_basis (k : ℕ → ℝ) (p i : ℕ) : Measurable (BSpline.basis k p i) := by
  induction p generalizing i with
  | zero =>
    rw [show BSpline.basis k 0 i = fun x ↦ if x ∈ Set.Ico (k i) (k (i + 1)) then 1 else 0 from
      funext (BSpline.basis_zero_apply k i)]
    exact measurable_const.ite measurableSet_Ico measurable_const
  | succ p ih =>
    rw [show BSpline.basis k (p + 1) i =
        (fun x ↦ if k (i + p + 1) = k i then 0 else
          ((x - k i) / (k (i + p + 1) - k i)) * BSpline.basis k p i x) +
        (fun x ↦ if k (i + p + 2) = k (i + 1) then 0 else
          ((k (i + p + 2) - x) / (k (i + p + 2) - k (i + 1))) *
            BSpline.basis k p (i + 1) x) from funext (BSpline.basis_succ_apply k p i)]
    refine Measurable.add ?_ ?_
    · split_ifs
      · exact measurable_const
      · exact ((measurable_id.sub_const _).div_const _).mul (ih i)
    · split_ifs
      · exact measurable_const
      · exact ((measurable_const.sub measurable_id).div_const _).mul (ih (i + 1))

/-- Every extended B-spline `BSpline.extendedBSpline ξ n k ℓ` is Borel measurable. -/
theorem measurable_extendedBSpline (ξ : ℕ → ℝ) (n k ℓ : ℕ) :
    Measurable (extendedBSpline ξ n k ℓ) :=
  measurable_basis (extendedKnots ξ n k) k ℓ

/-- Every periodic B-spline `BSpline.periodicBSpline ξ n k i` is Borel measurable. -/
theorem measurable_periodicBSpline (ξ : ℕ → ℝ) (n k : ℕ) (i : Fin (n + 1)) :
    Measurable (periodicBSpline ξ n k i) := by
  by_cases hi : i.1 < n + 1 - k
  · rw [show periodicBSpline ξ n k i = extendedBSpline ξ n k (k + i.1) from
      funext fun x ↦ by simp [periodicBSpline_apply, hi]]
    exact measurable_extendedBSpline ξ n k (k + i.1)
  · rw [show periodicBSpline ξ n k i = fun x ↦
        extendedBSpline ξ n k (i.1 - (n + 1 - k)) x +
          extendedBSpline ξ n k (n + 1 + (i.1 - (n + 1 - k))) x from
      funext fun x ↦ by simp [periodicBSpline_apply, hi]]
    exact (measurable_extendedBSpline ξ n k (i.1 - (n + 1 - k))).add
      (measurable_extendedBSpline ξ n k (n + 1 + (i.1 - (n + 1 - k))))

/-- Every periodic B-spline lies in `L²` over `Set.Ioc (ξ 0) (ξ (n + 1))`. -/
theorem periodicBSpline_memLp {ξ : ℕ → ℝ} {n : ℕ} (hξ : StrictMonoOn ξ (Set.Iic (n + 1)))
    (k : ℕ) (i : Fin (n + 1)) :
    MeasureTheory.MemLp (periodicBSpline ξ n k i) 2
      (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))) := by
  have : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))) :=
    ⟨by simp⟩
  exact MeasureTheory.memLp_of_bounded
    (Filter.Eventually.of_forall fun x ↦
      ⟨periodicBSpline_nonneg hξ k i x, periodicBSpline_le_two hξ k i x⟩)
    (measurable_periodicBSpline ξ n k i).aestronglyMeasurable 2

/-- Concrete `L²([ξ₀, ξ_{n+1}])` realization of the `i`-th periodic B-spline. -/
@[expose] noncomputable def periodicBSplineLp {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) (i : Fin (n + 1)) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))) :=
  (periodicBSpline_memLp hξ k i).toLp (periodicBSpline ξ n k i)

/-- Definitional formula for `BSpline.periodicBSplineLp`. -/
theorem periodicBSplineLp_def {ξ : ℕ → ℝ} {n : ℕ} (hξ : StrictMonoOn ξ (Set.Iic (n + 1)))
    (k : ℕ) (i : Fin (n + 1)) :
    periodicBSplineLp hξ k i = (periodicBSpline_memLp hξ k i).toLp (periodicBSpline ξ n k i) :=
  rfl

/-- Almost-everywhere representative of `BSpline.periodicBSplineLp`. -/
theorem coeFn_periodicBSplineLp {ξ : ℕ → ℝ} {n : ℕ} (hξ : StrictMonoOn ξ (Set.Iic (n + 1)))
    (k : ℕ) (i : Fin (n + 1)) :
    (periodicBSplineLp hξ k i : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))]
      periodicBSpline ξ n k i :=
  MeasureTheory.MemLp.coeFn_toLp (periodicBSpline_memLp hξ k i)

private lemma coeFn_finset_sum_lp {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → MeasureTheory.Lp ℝ 2 μ) :
    (⇑(∑ i ∈ s, c i • f i) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i * (f i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [Finset.sum_empty, hx]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [MeasureTheory.Lp.coeFn_add (c a • f a) (∑ i ∈ s, c i • f i),
      MeasureTheory.Lp.coeFn_smul (c a) (f a), ih] with x hx_add hx_smul hx_ih
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx_add hx_smul
    rw [hx_add, hx_smul, hx_ih, Finset.sum_insert ha]

/-- **`L²` linear independence of periodic B-splines**: for `k ≤ n` and `ξ` strictly increasing on
`{0, …, n + 1}`, `BSpline.periodicBSplineLp hξ k` is `ℝ`-linearly independent in
`Lp ℝ 2 (volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))`. -/
theorem linearIndependent_periodicBSplineLp {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    LinearIndependent ℝ (fun i : Fin (n + 1) ↦ periodicBSplineLp hξ k i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let μ := MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))
  have hvanish_ae : (fun x ↦ ∑ i : Fin (n + 1), c i * periodicBSpline ξ n k i x) =ᵐ[μ] 0 := by
    have h1 := coeFn_finset_sum_lp Finset.univ c (periodicBSplineLp hξ k)
    have h2 : ∀ᵐ x ∂μ, ∀ i : Fin (n + 1),
        (periodicBSplineLp hξ k i : ℝ → ℝ) x = periodicBSpline ξ n k i x :=
      MeasureTheory.ae_all_iff.mpr fun i ↦ coeFn_periodicBSplineLp hξ k i
    have hz : (⇑(0 : MeasureTheory.Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] 0 :=
      MeasureTheory.Lp.coeFn_zero ℝ 2 μ
    rw [← hc] at hz
    filter_upwards [h1, h2, hz] with x hx1 hx2 hxz
    rw [← hxz, hx1]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hx2 i]
  refine eq_zero_of_sum_periodicBSpline_eq_zero_on_Ioo hkn hξ c fun s hs x hx ↦ ?_
  have h0s : ξ 0 ≤ ξ s :=
    hξ.monotoneOn (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr (by omega)) (Nat.zero_le s)
  have hsn : ξ (s + 1) ≤ ξ (n + 1) :=
    hξ.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr le_rfl) (by omega)
  have hsub : Set.Ioo (ξ s) (ξ (s + 1)) ⊆ Set.Ioc (ξ 0) (ξ (n + 1)) := fun _ hy ↦
    ⟨h0s.trans_lt hy.1, hy.2.le.trans hsn⟩
  have hae_sub :
      (fun y ↦ ∑ i : Fin (n + 1), c i * periodicBSpline ξ n k i y) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (ξ s) (ξ (s + 1)))] 0 :=
    MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hsub le_rfl) hvanish_ae
  have hcont : ContinuousOn (fun y ↦ ∑ i : Fin (n + 1), c i * periodicBSpline ξ n k i y)
      (Set.Ioo (ξ s) (ξ (s + 1))) :=
    continuousOn_finsetSum (X := ℝ) (M := ℝ) Finset.univ fun i _ ↦
      continuousOn_const.mul (continuousOn_periodicBSpline_Ioo hξ hs i)
  exact MeasureTheory.Measure.eqOn_of_ae_eq hae_sub hcont continuousOn_const
    ((isOpen_Ioo (a := ξ s) (b := ξ (s + 1))).interior_eq.symm ▸ subset_closure) hx

/-- The `L²([ξ₀, ξ_{n+1}])` periodic spline subspace spanned by `BSpline.periodicBSplineLp hξ k`. -/
@[expose] noncomputable def periodicSplineLpSubspace {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) :
    Submodule ℝ
      (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))) :=
  Submodule.span ℝ (Set.range (periodicBSplineLp hξ k))

/-- Definitional formula for `BSpline.periodicSplineLpSubspace`. -/
theorem periodicSplineLpSubspace_def {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) :
    periodicSplineLpSubspace hξ k = Submodule.span ℝ (Set.range (periodicBSplineLp hξ k)) :=
  rfl

/-- Membership characterization for `BSpline.periodicSplineLpSubspace`. -/
theorem mem_periodicSplineLpSubspace_iff {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))) :
    f ∈ periodicSplineLpSubspace hξ k ↔
      ∃ c : Fin (n + 1) → ℝ, ∑ i : Fin (n + 1), c i • periodicBSplineLp hξ k i = f := by
  rw [periodicSplineLpSubspace_def, Submodule.mem_span_range_iff_exists_fun]

/-- Every `BSpline.periodicBSplineLp hξ k i` belongs to `BSpline.periodicSplineLpSubspace hξ k`. -/
theorem periodicBSplineLp_mem_periodicSplineLpSubspace {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) (i : Fin (n + 1)) :
    periodicBSplineLp hξ k i ∈ periodicSplineLpSubspace hξ k :=
  Submodule.subset_span ⟨i, rfl⟩

/-- **Dimension of the `L²` periodic spline space**: `finrank = n + 1` whenever `k ≤ n`. -/
theorem finrank_periodicSplineLpSubspace {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    Module.finrank ℝ (periodicSplineLpSubspace hξ k) = n + 1 := by
  rw [periodicSplineLpSubspace_def,
    finrank_span_eq_card (linearIndependent_periodicBSplineLp hkn hξ), Fintype.card_fin]

/-- General `L²` orthogonality when `f` and `g` vanish a.e. in turn. -/
theorem inner_lp_eq_zero_of_ae_disjoint {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {f g : MeasureTheory.Lp ℝ 2 μ}
    (hdisj : ∀ᵐ x ∂μ, (f : α → ℝ) x = 0 ∨ (g : α → ℝ) x = 0) :
    inner ℝ f g = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_eq_zero_of_ae ?_
  filter_upwards [hdisj] with x hx
  rcases hx with h0 | h0 <;> simp [h0]

/-- `L²` orthogonality on `(a, b]` from a.e.-disjoint support sets `S, T`. -/
theorem inner_periodicBSplineLp_eq_zero_of_ae_disjoint {a b : ℝ}
    {f g : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc a b))}
    {S T : Set ℝ}
    (hf : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc a b)), (f : ℝ → ℝ) x ≠ 0 → x ∈ S)
    (hg : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc a b)), (g : ℝ → ℝ) x ≠ 0 → x ∈ T)
    (hdisj : MeasureTheory.AEDisjoint (MeasureTheory.volume.restrict (Set.Ioc a b)) S T) :
    inner ℝ f g = 0 := by
  refine inner_lp_eq_zero_of_ae_disjoint ?_
  have hnot : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc a b)), x ∉ S ∩ T :=
    MeasureTheory.ae_iff.mpr (by simpa [MeasureTheory.AEDisjoint] using hdisj)
  filter_upwards [hf, hg, hnot] with x hfx hgx hxST
  by_contra hne
  rw [not_or] at hne
  exact hxST ⟨hfx hne.1, hgx hne.2⟩

/-- Almost-everywhere support localization in `L²` for a regular interior periodic B-spline
(`i.1 < n + 1 - k`). -/
theorem periodicBSplineLp_support_ae_subset_regular {ξ : ℕ → ℝ} {n k : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) {i : Fin (n + 1)} (hi : i.1 < n + 1 - k) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
      (periodicBSplineLp hξ k i : ℝ → ℝ) x ≠ 0 → x ∈ Set.Ico (ξ i.1) (ξ (i.1 + k + 1)) := by
  filter_upwards [coeFn_periodicBSplineLp hξ k i] with x hx hne
  exact regularPeriodicBSpline_support_subset hi hξ (hx ▸ hne)

/-- Almost-everywhere support localization in `L²` for an extra wrap-around periodic B-spline
(`j < k`). -/
theorem periodicBSplineLp_support_ae_subset_extra {ξ : ℕ → ℝ} {n k j : ℕ} (hkn : k ≤ n + 1)
    (hj : j < k) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
      (periodicBSplineLp hξ k ⟨n + 1 - k + j, by omega⟩ : ℝ → ℝ) x ≠ 0 →
        x ∈ Set.Ico (ξ 0) (ξ (j + 1)) ∪ Set.Ico (ξ (n + 1 - k + j)) (ξ (n + 1)) := by
  have hIoo :
      ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
        x ∈ Set.Ioo (ξ 0) (ξ (n + 1)) := by
    rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    exact MeasureTheory.ae_restrict_mem measurableSet_Ioo
  filter_upwards [coeFn_periodicBSplineLp hξ k ⟨n + 1 - k + j, by omega⟩, hIoo] with x hx hmem hne
  exact extraPeriodicBSpline_support_subset hkn hj hξ ⟨hmem.1.le, hmem.2⟩ (hx ▸ hne)

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

/-- **Cubic periodic B-spline witness**: on uniform knots `ξ j = j` (`n = 4, k = 3`), the `5`
periodic cubic B-splines are nonnegative, form a partition of unity on `[0, 5)`, evaluate to
`2 / 3 > 0` at `x = 2`, are `L²`-linearly independent, and span a `5`-dimensional subspace. -/
theorem exists_periodicBSpline_cubic_witness :
    let ξ : ℕ → ℝ := fun j ↦ (j : ℝ)
    ∃ hξ : StrictMonoOn ξ (Set.Iic 5),
      (∀ (i : Fin 5) (x : ℝ), 0 ≤ periodicBSpline ξ 4 3 i x) ∧
      (∀ x ∈ Set.Ico (ξ 0) (ξ 5), ∑ i : Fin 5, periodicBSpline ξ 4 3 i x = 1) ∧
      periodicBSpline ξ 4 3 0 2 = 2 / 3 ∧
      LinearIndependent ℝ (fun i : Fin 5 ↦ periodicBSplineLp hξ 3 i) ∧
      Module.finrank ℝ (periodicSplineLpSubspace hξ 3) = 5 := by
  intro ξ
  have hξ : StrictMonoOn ξ (Set.Iic 5) := fun _ _ _ _ h ↦ Nat.cast_lt.mpr h
  have heval : periodicBSpline ξ 4 3 0 2 = 2 / 3 := by
    rw [periodicBSpline_regular_eq_basis ξ (by decide)]
    change BSpline.basis ξ 3 0 2 = 2 / 3
    have hb00 : BSpline.basis ξ 0 0 2 = 0 := by rw [BSpline.basis_zero_apply]; norm_num [ξ]
    have hb01 : BSpline.basis ξ 0 1 2 = 0 := by rw [BSpline.basis_zero_apply]; norm_num [ξ]
    have hb02 : BSpline.basis ξ 0 2 2 = 1 := by rw [BSpline.basis_zero_apply]; norm_num [ξ]
    have hb03 : BSpline.basis ξ 0 3 2 = 0 := by rw [BSpline.basis_zero_apply]; norm_num [ξ]
    have hb10 : BSpline.basis ξ 1 0 2 = 0 := by
      rw [BSpline.basis_succ_apply, hb00, hb01]; norm_num
    have hb11 : BSpline.basis ξ 1 1 2 = 1 := by
      rw [BSpline.basis_succ_apply, hb01, hb02]; norm_num [ξ]
    have hb12 : BSpline.basis ξ 1 2 2 = 0 := by
      rw [BSpline.basis_succ_apply, hb02, hb03]; norm_num
    have hb20 : BSpline.basis ξ 2 0 2 = 1 / 2 := by
      rw [BSpline.basis_succ_apply, hb10, hb11]; norm_num [ξ]
    have hb21 : BSpline.basis ξ 2 1 2 = 1 / 2 := by
      rw [BSpline.basis_succ_apply, hb11, hb12]; norm_num [ξ]
    rw [BSpline.basis_succ_apply, hb20, hb21]
    norm_num [ξ]
  exact ⟨hξ, fun i x ↦ periodicBSpline_nonneg hξ 3 i x,
    fun _ hx ↦ sum_periodicBSpline_eq_one (by decide) hξ hx, heval,
    linearIndependent_periodicBSplineLp (by decide) hξ,
    finrank_periodicSplineLpSubspace (by decide) hξ⟩

/-- **Disjoint-support `L²` orthogonality witness**: on uniform knots `ξ j = j` (`n = 7, k = 3`),
`periodicBSplineLp hξ 3 0` and `periodicBSplineLp hξ 3 4` are nonzero and orthogonal in
`L²([0, 8])`. -/
theorem exists_periodicBSplineLp_orthogonal_witness :
    let ξ : ℕ → ℝ := fun j ↦ (j : ℝ)
    ∃ hξ : StrictMonoOn ξ (Set.Iic 8),
      periodicBSplineLp hξ 3 ⟨0, by decide⟩ ≠ 0 ∧
      periodicBSplineLp hξ 3 ⟨4, by decide⟩ ≠ 0 ∧
      inner ℝ (periodicBSplineLp hξ 3 ⟨0, by decide⟩)
        (periodicBSplineLp hξ 3 ⟨4, by decide⟩) = 0 := by
  intro ξ
  have hξ : StrictMonoOn ξ (Set.Iic 8) := fun _ _ _ _ h ↦ Nat.cast_lt.mpr h
  have hli := linearIndependent_periodicBSplineLp (n := 7) (k := 3) (by decide) hξ
  have hf := periodicBSplineLp_support_ae_subset_regular hξ (k := 3) (i :=
    ⟨0, by decide⟩) (by decide)
  have hg := periodicBSplineLp_support_ae_subset_regular hξ (k := 3) (i :=
    ⟨4, by decide⟩) (by decide)
  have hdisj : Disjoint (Set.Ico (ξ 0) (ξ (0 + 3 + 1))) (Set.Ico (ξ 4) (ξ (4 + 3 + 1))) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 : x < 4 := by simpa [ξ] using hx1.2
    have h2 : 4 ≤ x := by simpa [ξ] using hx2.1
    linarith
  exact ⟨hξ, hli.ne_zero ⟨0, by decide⟩, hli.ne_zero ⟨4, by decide⟩,
    inner_periodicBSplineLp_eq_zero_of_ae_disjoint hf hg hdisj.aedisjoint⟩

/-- **Sharpness witness for strict knot monotonicity**: relaxing `StrictMonoOn ξ` to `MonotoneOn ξ`
allows repeated knots (`ξ = (0, 0, 1)`, `n = 1`, `k = 0`) where `periodicBSpline ξ 1 0 0 = 0`. -/
theorem exists_not_linearIndependent_periodicBSpline_of_repeated_knot :
    let ξ : ℕ → ℝ := fun j ↦ if j ≤ 1 then 0 else 1
    MonotoneOn ξ (Set.Iic 2) ∧ ξ 0 < ξ 2 ∧
      ¬ LinearIndependent ℝ
        (fun i : Fin 2 ↦ fun x : Set.Ico (ξ 0) (ξ 2) ↦ periodicBSpline ξ 1 0 i x.1) := by
  intro ξ
  refine ⟨fun a _ b _ hab ↦ ?_, by norm_num [ξ], fun hli ↦ hli.ne_zero 0 ?_⟩
  · simp only [ξ]; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · ext ⟨x, _⟩
    rw [periodicBSpline_regular_eq_basis ξ (by decide), BSpline.basis_zero_apply]
    simp [ξ]

/-- **Sharpness witness for order bound `k ≤ n + 1`**: for `n = 0` and `k = 2 > n + 1`, the
partition-of-unity sum over `Fin 1` at `x = 1 / 2` equals `7 / 8 ≠ 1`. -/
theorem exists_not_sum_periodicBSpline_eq_one_of_order_gt :
    let ξ : ℕ → ℝ := fun j ↦ (j : ℝ)
    StrictMono ξ ∧ (1 / 2 : ℝ) ∈ Set.Ico (ξ 0) (ξ 1) ∧
      ∑ i : Fin 1, periodicBSpline ξ 0 2 i (1 / 2) ≠ 1 := by
  intro ξ
  refine ⟨fun _ _ h ↦ Nat.cast_lt.mpr h, by simp [ξ]; norm_num, ?_⟩
  have hek : extendedKnots ξ 0 2 = fun ℓ : ℕ ↦ ((ℓ : ℝ) - 2) := by
    funext ℓ; rw [extendedKnots_apply, periodicKnots_apply]; simp [ξ]
  have hb00 : BSpline.basis (extendedKnots ξ 0 2) 0 0 (1 / 2) = 0 := by
    rw [BSpline.basis_zero_apply, hek]; norm_num
  have hb01 : BSpline.basis (extendedKnots ξ 0 2) 0 1 (1 / 2) = 0 := by
    rw [BSpline.basis_zero_apply, hek]; norm_num
  have hb02 : BSpline.basis (extendedKnots ξ 0 2) 0 2 (1 / 2) = 1 := by
    rw [BSpline.basis_zero_apply, hek]; norm_num
  have hb03 : BSpline.basis (extendedKnots ξ 0 2) 0 3 (1 / 2) = 0 := by
    rw [BSpline.basis_zero_apply, hek]; norm_num
  have hb10 : BSpline.basis (extendedKnots ξ 0 2) 1 0 (1 / 2) = 0 := by
    rw [BSpline.basis_succ_apply, hb00, hb01]; simp
  have hb11 : BSpline.basis (extendedKnots ξ 0 2) 1 1 (1 / 2) = 1 / 2 := by
    rw [BSpline.basis_succ_apply, hb01, hb02, hek]; norm_num
  have hb12 : BSpline.basis (extendedKnots ξ 0 2) 1 2 (1 / 2) = 1 / 2 := by
    rw [BSpline.basis_succ_apply, hb02, hb03, hek]; norm_num
  have hb20 : BSpline.basis (extendedKnots ξ 0 2) 2 0 (1 / 2) = 1 / 8 := by
    rw [BSpline.basis_succ_apply, hb10, hb11, hek]; norm_num
  have hb21 : BSpline.basis (extendedKnots ξ 0 2) 2 1 (1 / 2) = 3 / 4 := by
    rw [BSpline.basis_succ_apply, hb11, hb12, hek]; norm_num
  have hsum : ∑ i : Fin 1, periodicBSpline ξ 0 2 i (1 / 2) = 7 / 8 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      periodicBSpline_apply, extendedBSpline_apply]
    norm_num [hb20, hb21]
  rw [hsum]; norm_num

end BSpline
