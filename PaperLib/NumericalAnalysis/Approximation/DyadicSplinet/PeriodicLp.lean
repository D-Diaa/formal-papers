module

public import PaperLib.NumericalAnalysis.Approximation.PeriodicBSpline.Basic
public import PaperLib.NumericalAnalysis.Approximation.PeriodicBSpline.Smoothness
public import PaperLib.NumericalAnalysis.Approximation.DyadicSplinet.Basic

import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity, Localization, and $L^2$ Realization of Periodic Dyadic Splinets

Develops the global $C^{k-1}$ regularity theory of periodic B-spline extensions and the concrete
$L^2([ξ_0, ξ_{n+1}])$ realization of periodic dyadic splinets over strictly increasing knot
sequences under standard Lean axioms:

1. **Unit bounds, $C^{k-1}$ smoothness, and endpoint derivatives**: `BSpline.periodicBSpline` is
   bounded by `1` on `[ξ₀, ξ_{n+1})`, so `BSpline.periodicBSplineExtension` takes values in
   `[0, 1]` globally, agrees identically with `BSpline.periodicSplineExtensionOfZBasis`, lies in
   $C^{k-1}(\mathbb{R})$ for $1 \le k \le n + 1$ (sharply failing $C^1$ at $k = 1$), and has
   matching endpoint derivatives of all orders at `ξ 0` and `ξ (n + 1)`. Regular interior
   B-splines `BSpline.basis ξ k i` ($i < n + 1 - k$) agree with `BSpline.zBasis`, lie in
   $C^{k-1}(\mathbb{R})$, and vanish to order $k - 1$ at both domain endpoints.
2. **General-degree dyadic trees and $L^2$ periodic dyadic splinets**:
   `BSpline.dyadicBSplineTreeOfDeg` generalizes `BSpline.dyadicBSplineTree` to arbitrary degree
   $p \le k$ while preserving subtree support containment. Instantiating at degree $k$ on
   $n + 1 = k \cdot 2^N$ knots yields the concrete $L^2$ tree `BSpline.dyadicRegularBSplineTreeLp`
   and extra boundary tuplet `BSpline.dyadicExtraBSplineLp`, proving tree orthogonality, subtree
   support preservation under `BSpline.dyadicOrthogonalize`, joint linear independence,
   orthonormality of `BSpline.periodicDyadicSplinetLp`, span equality with
   `BSpline.periodicSplineLpSubspace`, boundary-chain localization for both internal tree nodes and
   the extra periodic projection, and existence of global $C^{k-1}$ periodic representatives for
   every element of the splinet span.

## Main declarations

* `BSpline.periodicBSpline_le_one_of_mem_Ico`,
  `BSpline.periodicBSplineExtension_mem_Icc_zero_one`,
  `BSpline.periodicBSplineExtension_eq_periodicSplineExtensionOfZBasis`,
  `BSpline.contDiff_periodicBSplineExtension`, `BSpline.continuous_periodicBSplineExtension`,
  `BSpline.iteratedDeriv_periodicBSplineExtension_endpoints`,
  `BSpline.contDiff_sum_periodicBSplineExtension`,
  `BSpline.iteratedDeriv_sum_periodicBSplineExtension_endpoints`.
* `BSpline.regularBSpline_eq_zBasis`, `BSpline.contDiff_regularBSpline`,
  `BSpline.iteratedDeriv_regularBSpline_left_eq_zero`,
  `BSpline.iteratedDeriv_regularBSpline_right_eq_zero`,
  `BSpline.exists_not_contDiff_one_periodicBSplineExtension`.
* `BSpline.dyadicBSplineTreeOfDeg`, `BSpline.dyadicBSplineTreeOfDeg_nodeAt`,
  `BSpline.dyadicBSplineTreeOfDeg_support_subset_subtreeRange`,
  `BSpline.dyadicSubtreeRange_right_le_of_not_isRightmost`,
  `BSpline.dyadicSubtreeRange_one_le_of_not_isLeftmost`,
  `BSpline.dyadicInOrderIdx_mul_add_lt_sub`, `BSpline.dyadicInOrderIdx_mul_add_lt`,
  `BSpline.IsInternalSubtree`.
* `BSpline.dyadicRegularBSplineTreeLp`, `BSpline.dyadicRegularBSplineTreeLp_nodeAt`,
  `BSpline.dyadicExtraBSplineLp`, `BSpline.dyadicRegularBSplineTreeLp_nodeAt_ae_support`,
  `BSpline.dyadicOrthogonalize_dyadicRegularBSplineTreeLp_ae_support`,
  `BSpline.dyadicRegularBSplineTreeLp_isTreeOrtho`,
  `BSpline.linearIndependent_dyadicPeriodicBSplineLp`,
  `BSpline.periodicDyadicSplinetLp`, `BSpline.orthonormal_periodicDyadicSplinetLp`,
  `BSpline.span_periodicDyadicSplinetLp`, `BSpline.finrank_periodicDyadicSplinetLp`,
  `BSpline.dyadicRootProj_periodicBSplineLp_eq_localized`,
  `BSpline.projExtra_periodicBSplineLp_eq_localized`,
  `BSpline.exists_contDiff_rep_of_mem_span_periodicDyadicSplinetLp`,
  `BSpline.exists_periodicDyadicSplinetLp_quadratic_witness`.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff
open MeasureTheory

namespace BSpline

/-! ### 1. Unit Bounds, Global $C^{k-1}$ Smoothness, and Endpoint Derivatives -/

/-- On `[ξ₀, ξ_{n+1})`, every periodic B-spline of degree `k ≤ n + 1` is bounded above by `1`. -/
theorem periodicBSpline_le_one_of_mem_Ico {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n + 1)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (i : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Set.Ico (ξ 0) (ξ (n + 1))) :
    periodicBSpline ξ n k i x ≤ 1 := by
  have hle : periodicBSpline ξ n k i x ≤ ∑ j : Fin (n + 1), periodicBSpline ξ n k j x :=
    Finset.single_le_sum (fun j _ ↦ periodicBSpline_nonneg hξ k j x) (Finset.mem_univ i)
  exact hle.trans_eq (sum_periodicBSpline_eq_one hkn hξ hx)

private lemma sub_floor_mul_period_mem_Ico {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (x : ℝ) :
    let T := ξ (n + 1) - ξ 0
    x - (⌊(x - ξ 0) / T⌋ : ℝ) * T ∈ Set.Ico (ξ 0) (ξ (n + 1)) := by
  have h0n : ξ 0 < ξ (n + 1) :=
    hξ (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr le_rfl) (Nat.succ_pos n)
  have hT : 0 < ξ (n + 1) - ξ 0 := sub_pos.mpr h0n
  have hfl1 : ((⌊(x - ξ 0) / (ξ (n + 1) - ξ 0)⌋ : ℤ) : ℝ) ≤ (x - ξ 0) / (ξ (n + 1) - ξ 0) :=
    Int.floor_le _
  have hfl2 : (x - ξ 0) / (ξ (n + 1) - ξ 0) <
      ((⌊(x - ξ 0) / (ξ (n + 1) - ξ 0)⌋ : ℤ) : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hm1 : ((⌊(x - ξ 0) / (ξ (n + 1) - ξ 0)⌋ : ℤ) : ℝ) * (ξ (n + 1) - ξ 0) ≤ x - ξ 0 :=
    (le_div_iff₀ hT).mp hfl1
  have hm2 : x - ξ 0 <
      (((⌊(x - ξ 0) / (ξ (n + 1) - ξ 0)⌋ : ℤ) : ℝ) + 1) * (ξ (n + 1) - ξ 0) :=
    (div_lt_iff₀ hT).mp hfl2
  exact ⟨by linarith, by linarith⟩

/-- Globally on `ℝ`, every periodic B-spline extension takes values in `Set.Icc 0 1`. -/
theorem periodicBSplineExtension_mem_Icc_zero_one {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n + 1)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (i : Fin (n + 1)) (x : ℝ) :
    periodicBSplineExtension ξ n k i x ∈ Set.Icc 0 1 := by
  rw [periodicBSplineExtension_apply]
  exact ⟨periodicBSpline_nonneg hξ k i _,
    periodicBSpline_le_one_of_mem_Ico hkn hξ i (sub_floor_mul_period_mem_Ico hξ x)⟩

private lemma periodicBSplineExtension_add_zsmul_period {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : ξ 0 < ξ (n + 1)) (k : ℕ) (i : Fin (n + 1)) (y : ℝ) (q : ℤ) :
    periodicBSplineExtension ξ n k i (y + (q : ℝ) * (ξ (n + 1) - ξ 0)) =
      periodicBSplineExtension ξ n k i y := by
  have hper : Function.Periodic (periodicBSplineExtension ξ n k i) (ξ (n + 1) - ξ 0) :=
    periodicBSplineExtension_add_period hξ k i
  simpa [mul_comm, add_comm] using hper.int_mul q y

private lemma periodicSplineExtensionOfZBasis_add_zsmul_period {t : ℤ → ℝ} {m : ℤ} {T : ℝ}
    (ht_shift : ∀ j : ℤ, t (j + m) = t j + T) (k : ℕ) (i : ℤ) (y : ℝ) (q : ℤ) :
    periodicSplineExtensionOfZBasis t k m i (y + (q : ℝ) * T) =
      periodicSplineExtensionOfZBasis t k m i y := by
  have hper : Function.Periodic (periodicSplineExtensionOfZBasis t k m i) T :=
    periodicSplineExtensionOfZBasis_add_period ht_shift k i
  simpa [mul_comm, add_comm] using hper.int_mul q y

private lemma periodicBSpline_eq_periodicSplineExtensionOfZBasis_on_Ico {ξ : ℕ → ℝ} {n k : ℕ}
    (hkn : k ≤ n + 1) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (i : Fin (n + 1)) {y : ℝ}
    (hy : y ∈ Set.Ico (ξ 0) (ξ (n + 1))) :
    periodicBSpline ξ n k i y =
      periodicSplineExtensionOfZBasis (periodicKnots ξ (n + 1)) k ((n + 1 : ℕ) : ℤ)
        ((i.1 : ℤ) + 1) y := by
  let t := periodicKnots ξ (n + 1)
  let m : ℤ := (n + 1 : ℕ)
  have ht_strict : StrictMono t := strictMono_periodicKnots (Nat.succ_pos n) hξ
  have ht_mono : Monotone t := ht_strict.monotone
  have ht0 : t 0 = ξ 0 := periodicKnots_eq_of_le ξ (Nat.succ_pos n) (Nat.zero_le _)
  have htm : t m = ξ (n + 1) := periodicKnots_eq_of_le ξ (Nat.succ_pos n) le_rfl
  have hy0 : t 0 ≤ y := ht0.symm ▸ hy.1
  have hym : y < t m := htm.symm ▸ hy.2
  rw [periodicSplineExtensionOfZBasis_apply]
  have hpos_vanish : ∀ q : ℤ, 1 ≤ q →
      zBasis t k ((i.1 : ℤ) + 1 + q * m) y = 0 := fun q hq ↦ by
    refine zBasis_eq_zero_of_lt_left ht_mono k _ ?_
    have hqm : m ≤ q * m := by
      simpa using Int.mul_le_mul_of_nonneg_right hq (by omega : (0 : ℤ) ≤ m)
    have hidx : m ≤ (i.1 : ℤ) + 1 + q * m - 1 := by omega
    exact hym.trans_le (ht_mono hidx)
  by_cases hi : i.1 < n + 1 - k
  · have hreg : periodicBSpline ξ n k i y = zBasis t k ((i.1 : ℤ) + 1) y := by
      simp only [periodicBSpline_apply, hi, ↓reduceIte, extendedBSpline_eq_zBasis]
      congr 1; omega
    rw [hreg]
    symm
    have hts : (∑' q : ℤ, zBasis t k ((i.1 : ℤ) + 1 + q * m) y) =
        ∑ q ∈ ({0} : Finset ℤ), zBasis t k ((i.1 : ℤ) + 1 + q * m) y :=
      tsum_eq_sum fun q hq ↦ by
        rw [Finset.mem_singleton] at hq
        rcases lt_or_gt_of_ne hq with hlt | hgt
        · refine zBasis_eq_zero_of_right_le ht_mono k _ ?_
          have hqm : q * m ≤ (-1 : ℤ) * m :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega : (0 : ℤ) ≤ m)
          have hidx : (i.1 : ℤ) + 1 + q * m + (k : ℤ) ≤ 0 := by omega
          exact (ht_mono hidx).trans hy0
        · exact hpos_vanish q hgt
    simpa [t, m] using hts
  · push Not at hi
    let j : ℕ := i.1 - (n + 1 - k)
    have hj_lt : j < k := by omega
    have hwrap : periodicBSpline ξ n k i y =
        zBasis t k (1 - (k : ℤ) + (j : ℤ)) y +
          zBasis t k (1 - (k : ℤ) + ((n + 1 + j : ℕ) : ℤ)) y := by
      simp only [periodicBSpline_apply, show ¬ i.1 < n + 1 - k by omega, ↓reduceIte,
        extendedBSpline_eq_zBasis]
      rfl
    have hq_neg1 : ((i.1 : ℤ) + 1 + (-1 : ℤ) * m) = 1 - (k : ℤ) + (j : ℤ) := by omega
    have hq_zero : ((i.1 : ℤ) + 1 + (0 : ℤ) * m) =
        1 - (k : ℤ) + ((n + 1 + j : ℕ) : ℤ) := by omega
    rw [hwrap, ← hq_neg1, ← hq_zero]
    symm
    have hsum : (∑' q : ℤ, zBasis t k ((i.1 : ℤ) + 1 + q * m) y) =
        ∑ q ∈ ({-1, 0} : Finset ℤ), zBasis t k ((i.1 : ℤ) + 1 + q * m) y :=
      tsum_eq_sum fun q hq ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        have hq_cases : q ≤ -2 ∨ 1 ≤ q := by omega
        rcases hq_cases with hle | hge
        · refine zBasis_eq_zero_of_right_le ht_mono k _ ?_
          have hidx : (i.1 : ℤ) + 1 + q * m + (k : ℤ) ≤ 0 := by
            have : q * m ≤ (-2 : ℤ) * m := Int.mul_le_mul_of_nonneg_right hle (by omega)
            omega
          exact (ht_mono hidx).trans hy0
        · exact hpos_vanish q hge
    simpa [t, m, Finset.sum_pair (by omega : (-1 : ℤ) ≠ 0)] using hsum

/-- Exact identification of `BSpline.periodicBSplineExtension` with
`BSpline.periodicSplineExtensionOfZBasis` over the periodic knot lattice. -/
theorem periodicBSplineExtension_eq_periodicSplineExtensionOfZBasis {ξ : ℕ → ℝ} {n k : ℕ}
    (hkn : k ≤ n + 1) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (i : Fin (n + 1)) (x : ℝ) :
    periodicBSplineExtension ξ n k i x =
      periodicSplineExtensionOfZBasis (periodicKnots ξ (n + 1)) k ((n + 1 : ℕ) : ℤ)
        ((i.1 : ℤ) + 1) x := by
  have h0n : ξ 0 < ξ (n + 1) :=
    hξ (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr le_rfl) (Nat.succ_pos n)
  let T := ξ (n + 1) - ξ 0
  let q₀ : ℤ := ⌊(x - ξ 0) / T⌋
  let y : ℝ := x - (q₀ : ℝ) * T
  have hy : y ∈ Set.Ico (ξ 0) (ξ (n + 1)) := sub_floor_mul_period_mem_Ico hξ x
  have hxy : x = y + (q₀ : ℝ) * T := by dsimp [y]; ring
  rw [hxy, periodicBSplineExtension_add_zsmul_period h0n k i y q₀,
    periodicSplineExtensionOfZBasis_add_zsmul_period (periodicKnots_add_nat ξ (Nat.succ_pos n))
      k _ y q₀,
    periodicBSplineExtension_eq_on_Ico h0n k i hy]
  exact periodicBSpline_eq_periodicSplineExtensionOfZBasis_on_Ico hkn hξ i hy

/-- Global `C^(k - 1)` smoothness of `BSpline.periodicBSplineExtension` for `1 ≤ k ≤ n + 1`. -/
theorem contDiff_periodicBSplineExtension {ξ : ℕ → ℝ} {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n + 1) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (i : Fin (n + 1)) :
    ContDiff ℝ (k - 1 : ℕ) (periodicBSplineExtension ξ n k i) := by
  have hfun : periodicBSplineExtension ξ n k i =
      periodicSplineExtensionOfZBasis (periodicKnots ξ (n + 1)) k ((n + 1 : ℕ) : ℤ)
        ((i.1 : ℤ) + 1) :=
    funext (periodicBSplineExtension_eq_periodicSplineExtensionOfZBasis hkn hξ i)
  rw [hfun]
  exact contDiff_periodicSplineExtensionOfZBasis (strictMono_periodicKnots (Nat.succ_pos n) hξ)
    (by omega : (0 : ℤ) < ((n + 1 : ℕ) : ℤ)) (periodicKnots_add_nat ξ (Nat.succ_pos n)) hk _

/-- Global continuity of `BSpline.periodicBSplineExtension` for `1 ≤ k ≤ n + 1`. -/
theorem continuous_periodicBSplineExtension {ξ : ℕ → ℝ} {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n + 1) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (i : Fin (n + 1)) :
    Continuous (periodicBSplineExtension ξ n k i) :=
  (contDiff_periodicBSplineExtension hk hkn hξ i).continuous

/-- All iterated derivatives of `BSpline.periodicBSplineExtension` agree at `ξ 0` and
`ξ (n + 1)`. -/
theorem iteratedDeriv_periodicBSplineExtension_endpoints {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (r k : ℕ) (i : Fin (n + 1)) :
    iteratedDeriv r (periodicBSplineExtension ξ n k i) (ξ (n + 1)) =
      iteratedDeriv r (periodicBSplineExtension ξ n k i) (ξ 0) := by
  have h0n : ξ 0 < ξ (n + 1) :=
    hξ (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr le_rfl) (Nat.succ_pos n)
  have hper := iteratedDeriv_add_period_of_periodic
    (periodicBSplineExtension_add_period h0n k i) r (ξ 0)
  simpa [add_sub_cancel] using hper

/-- Global `C^(k - 1)` smoothness of finite linear combinations of periodic B-spline
extensions. -/
theorem contDiff_sum_periodicBSplineExtension {ξ : ℕ → ℝ} {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n + 1) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (c : Fin (n + 1) → ℝ) :
    ContDiff ℝ (k - 1 : ℕ)
      (fun x ↦ ∑ i : Fin (n + 1), c i * periodicBSplineExtension ξ n k i x) :=
  ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_periodicBSplineExtension hk hkn hξ i)

/-- Matching endpoint derivatives of all orders for finite linear combinations of periodic
B-spline extensions. -/
theorem iteratedDeriv_sum_periodicBSplineExtension_endpoints {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (r k : ℕ) (c : Fin (n + 1) → ℝ) :
    iteratedDeriv r (fun x ↦ ∑ i : Fin (n + 1), c i * periodicBSplineExtension ξ n k i x)
        (ξ (n + 1)) =
      iteratedDeriv r (fun x ↦ ∑ i : Fin (n + 1), c i * periodicBSplineExtension ξ n k i x)
        (ξ 0) := by
  have h0n : ξ 0 < ξ (n + 1) :=
    hξ (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr le_rfl) (Nat.succ_pos n)
  have hper : ∀ x : ℝ,
      (∑ i : Fin (n + 1),
        c i * periodicBSplineExtension ξ n k i (x + (ξ (n + 1) - ξ 0))) =
      ∑ i : Fin (n + 1), c i * periodicBSplineExtension ξ n k i x := fun x ↦
    Finset.sum_congr rfl fun i _ ↦ by
      rw [periodicBSplineExtension_add_period h0n k i x]
  simpa [add_sub_cancel] using iteratedDeriv_add_period_of_periodic
    (f := fun x ↦ ∑ i : Fin (n + 1), c i * periodicBSplineExtension ξ n k i x) hper r (ξ 0)

/-- Bridge expressing a regular interior B-spline `BSpline.basis ξ k i` (`i < n + 1 - k`) in
terms of `BSpline.zBasis` over `BSpline.periodicKnots ξ (n + 1)`. -/
theorem regularBSpline_eq_zBasis (ξ : ℕ → ℝ) {n k i : ℕ} (hi : i < n + 1 - k) (x : ℝ) :
    BSpline.basis ξ k i x = BSpline.zBasis (periodicKnots ξ (n + 1)) k ((i : ℤ) + 1) x := by
  have hzc := BSpline.zBasis_congr_knots (t₁ := periodicKnots ξ (n + 1))
    (t₂ := fun z : ℤ ↦ ξ z.toNat) k ((i : ℤ) + 1) x fun z hz ↦ by
      rw [Finset.mem_Icc] at hz
      have hzm : z.toNat ≤ n + 1 := by omega
      rw [show z = (z.toNat : ℤ) by omega, periodicKnots_eq_of_le ξ (Nat.succ_pos n) hzm,
        Int.toNat_natCast]
  rw [hzc, show (i : ℤ) + 1 = (1 : ℤ) + (i : ℤ) by omega, BSpline.zBasis_eq_basis_shift]
  congr 1
  funext j
  congr 1
  omega

/-- Global `C^(k - 1)` smoothness of a regular interior B-spline `BSpline.basis ξ k i`
(`i < n + 1 - k`, `1 ≤ k`). -/
theorem contDiff_regularBSpline {ξ : ℕ → ℝ} {n k i : ℕ} (hk : 1 ≤ k) (hi : i < n + 1 - k)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    ContDiff ℝ (k - 1 : ℕ) (BSpline.basis ξ k i) := by
  rw [show BSpline.basis ξ k i =
      BSpline.zBasis (periodicKnots ξ (n + 1)) k ((i : ℤ) + 1) from
    funext (regularBSpline_eq_zBasis ξ hi)]
  exact contDiff_zBasis_of_strictMono (strictMono_periodicKnots (Nat.succ_pos n) hξ) hk _

private lemma iteratedDeriv_eq_zero_of_eqOn_nhds {f : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hf : Set.EqOn f 0 S) (r : ℕ) {x : ℝ} (hx : x ∈ S) :
    iteratedDeriv r f x = 0 := by
  have hev : f =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_iff_exists_mem.mpr ⟨S, hS.mem_nhds hx, hf⟩
  rw [hev.iteratedDeriv_eq]
  simp

/-- Every derivative of order `r < k` of a regular interior B-spline `BSpline.basis ξ k i`
vanishes at the left domain endpoint `ξ 0`. -/
theorem iteratedDeriv_regularBSpline_left_eq_zero {ξ : ℕ → ℝ} {n k i r : ℕ}
    (hi : i < n + 1 - k) (hr : r < k) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    iteratedDeriv r (BSpline.basis ξ k i) (ξ 0) = 0 := by
  have hk : 1 ≤ k := by omega
  have hcd : ContDiff ℝ (k - 1 : ℕ) (BSpline.basis ξ k i) :=
    contDiff_regularBSpline hk hi hξ
  have hcont : Continuous (iteratedDeriv r (BSpline.basis ξ k i)) :=
    hcd.continuous_iteratedDeriv (m := r) (by exact_mod_cast (by omega : r ≤ k - 1))
  have hvanish : Set.EqOn (BSpline.basis ξ k i) 0 (Set.Iio (ξ 0)) := fun x hx ↦ by
    rw [regularBSpline_eq_zBasis ξ hi]
    refine zBasis_eq_zero_of_lt_left (monotone_periodicKnots (Nat.succ_pos n) hξ) k _ ?_
    have h0i : ξ 0 ≤ ξ i :=
      hξ.monotoneOn (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr (by omega))
        (Nat.zero_le _)
    have hti : periodicKnots ξ (n + 1) (((i : ℤ) + 1) - 1) = ξ i := by
      rw [show ((i : ℤ) + 1) - 1 = (i : ℤ) by omega]
      exact periodicKnots_eq_of_le ξ (Nat.succ_pos n) (by omega)
    exact hti.symm ▸ (Set.mem_Iio.mp hx).trans_le h0i
  have heqOn : Set.EqOn (iteratedDeriv r (BSpline.basis ξ k i)) 0 (Set.Iio (ξ 0)) :=
    fun x hx ↦ iteratedDeriv_eq_zero_of_eqOn_nhds isOpen_Iio hvanish r hx
  have hcl : Set.EqOn (iteratedDeriv r (BSpline.basis ξ k i)) 0 (closure (Set.Iio (ξ 0))) :=
    heqOn.closure hcont continuous_const
  exact hcl (by rw [closure_Iio]; exact le_rfl)

/-- Every derivative of order `r < k` of a regular interior B-spline `BSpline.basis ξ k i`
vanishes at the right domain endpoint `ξ (n + 1)`. -/
theorem iteratedDeriv_regularBSpline_right_eq_zero {ξ : ℕ → ℝ} {n k i r : ℕ}
    (hi : i < n + 1 - k) (hr : r < k) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    iteratedDeriv r (BSpline.basis ξ k i) (ξ (n + 1)) = 0 := by
  have hk : 1 ≤ k := by omega
  have hcd : ContDiff ℝ (k - 1 : ℕ) (BSpline.basis ξ k i) :=
    contDiff_regularBSpline hk hi hξ
  have hcont : Continuous (iteratedDeriv r (BSpline.basis ξ k i)) :=
    hcd.continuous_iteratedDeriv (m := r) (by exact_mod_cast (by omega : r ≤ k - 1))
  have hvanish : Set.EqOn (BSpline.basis ξ k i) 0 (Set.Ioi (ξ (n + 1))) := fun x hx ↦ by
    rw [regularBSpline_eq_zBasis ξ hi]
    refine zBasis_eq_zero_of_right_le (monotone_periodicKnots (Nat.succ_pos n) hξ) k _ ?_
    have hin : ξ (i + k + 1) ≤ ξ (n + 1) :=
      hξ.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr le_rfl) (by omega)
    have htik : periodicKnots ξ (n + 1) (((i : ℤ) + 1) + (k : ℤ)) = ξ (i + k + 1) := by
      rw [show ((i : ℤ) + 1) + (k : ℤ) = ((i + k + 1 : ℕ) : ℤ) by omega]
      exact periodicKnots_eq_of_le ξ (Nat.succ_pos n) (by omega)
    exact htik.symm ▸ hin.trans (Set.mem_Ioi.mp hx).le
  have heqOn : Set.EqOn (iteratedDeriv r (BSpline.basis ξ k i)) 0 (Set.Ioi (ξ (n + 1))) :=
    fun x hx ↦ iteratedDeriv_eq_zero_of_eqOn_nhds isOpen_Ioi hvanish r hx
  have hcl : Set.EqOn (iteratedDeriv r (BSpline.basis ξ k i)) 0 (closure (Set.Ioi (ξ (n + 1)))) :=
    heqOn.closure hcont continuous_const
  exact hcl (by rw [closure_Ioi]; exact le_rfl)

/-- **Sharpness of `ContDiff ℝ (k - 1 : ℕ)` for periodic B-spline extensions**: on uniform
knots `ξ j = j` with `n = 2` and `k = 1`, `periodicBSplineExtension ξ 2 1 0` is not `C^1`. -/
theorem exists_not_contDiff_one_periodicBSplineExtension :
    let ξ : ℕ → ℝ := fun j ↦ (j : ℝ)
    ¬ ContDiff ℝ 1 (periodicBSplineExtension ξ 2 1 0) := by
  intro ξ hcd
  have hξ : StrictMonoOn ξ (Set.Iic 3) := fun _ _ _ _ h ↦ Nat.cast_lt.mpr h
  have ht : StrictMono (periodicKnots ξ 3) := strictMono_periodicKnots (by omega) hξ
  have hdiff_ext : DifferentiableAt ℝ (periodicBSplineExtension ξ 2 1 0) 1 :=
    (hcd.differentiable one_ne_zero) 1
  have hev : periodicBSplineExtension ξ 2 1 0 =ᶠ[𝓝 (1 : ℝ)]
      zBasis (periodicKnots ξ 3) 1 1 := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo (0 : ℝ) 3, ?_, fun x hx ↦ ?_⟩
    · exact isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
    · have hco : x ∈ Set.Ico (ξ 0) (ξ 3) := by simpa [ξ] using ⟨hx.1.le, hx.2⟩
      rw [periodicBSplineExtension_eq_on_Ico (by norm_num [ξ]) 1 0 hco,
        periodicBSpline_regular_eq_basis ξ (by decide), Fin.val_zero,
        regularBSpline_eq_zBasis ξ (n := 2) (k := 1) (i := 0) (by decide)]
      simp
  have hdiff_z : DifferentiableAt ℝ (zBasis (periodicKnots ξ 3) 1 1)
      (periodicKnots ξ 3 1) := by
    have h1 : periodicKnots ξ 3 1 = 1 := by
      simp [ξ]
    rw [h1]
    exact hev.differentiableAt_iff.mp hdiff_ext
  exact not_differentiableAt_zBasis_one ht 1 hdiff_z

/-! ### 2. General-Degree Dyadic B-Spline Tree and $L^2$ Periodic Dyadic Splinet -/

private theorem nodeAt_root {α : Type*} {m : ℕ}
    (L R : DyadicSplinetTree α m) (C : α) :
    (DyadicSplinetTree.node L C R).nodeAt .root = C :=
  rfl

private theorem nodeAt_left {α : Type*} {m : ℕ}
    (L R : DyadicSplinetTree α m) (C : α) (p : DyadicNodeIdx m) :
    (DyadicSplinetTree.node L C R).nodeAt (.left p) = L.nodeAt p :=
  rfl

private theorem nodeAt_right {α : Type*} {m : ℕ}
    (L R : DyadicSplinetTree α m) (C : α) (p : DyadicNodeIdx m) :
    (DyadicSplinetTree.node L C R).nodeAt (.right p) = R.nodeAt p :=
  rfl

private theorem flatten_apply_eq {H : Type*} {k n : ℕ}
    (t : DyadicSplinetTree (Fin k → H) n) (idx : DyadicNodeIdx n × Fin k) :
    t.flatten idx = t.nodeAt idx.1 idx.2 :=
  rfl

private theorem dyadicInOrderIdx_root (n : ℕ) :
    dyadicInOrderIdx (DyadicNodeIdx.root (n := n)) = 2 ^ n - 1 :=
  rfl

private theorem dyadicInOrderIdx_left {n : ℕ} (p : DyadicNodeIdx n) :
    dyadicInOrderIdx (.left p) = dyadicInOrderIdx p :=
  rfl

private theorem dyadicInOrderIdx_right {n : ℕ} (p : DyadicNodeIdx n) :
    dyadicInOrderIdx (.right p) = 2 ^ n + dyadicInOrderIdx p :=
  rfl

private theorem dyadicSubtreeRange_root (n : ℕ) :
    dyadicSubtreeRange (n + 1) .root = (0, 2 ^ (n + 1)) :=
  rfl

private theorem dyadicSubtreeRange_left {n : ℕ} (p : DyadicNodeIdx n) :
    dyadicSubtreeRange (n + 1) (.left p) = dyadicSubtreeRange n p :=
  rfl

private theorem dyadicSubtreeRange_right {n : ℕ} (p : DyadicNodeIdx n) :
    dyadicSubtreeRange (n + 1) (.right p) =
      (2 ^ n + (dyadicSubtreeRange n p).1, 2 ^ n + (dyadicSubtreeRange n p).2) :=
  rfl

private noncomputable def dyadicBSplineTreeOfDegAux (knots : ℕ → ℝ) (p k off : ℕ) :
    (m : ℕ) → DyadicSplinetTree (Fin k → (ℝ → ℝ)) m
  | 0 => .leaf
  | m + 1 =>
      .node (dyadicBSplineTreeOfDegAux knots p k off m)
        (fun j x ↦ BSpline.basis knots p ((off + (2 ^ m - 1)) * k + j) x)
        (dyadicBSplineTreeOfDegAux knots p k (off + 2 ^ m) m)

/-- Regular dyadic tree of Cox–de Boor B-splines of degree `p` and block size `k` over `knots`. -/
noncomputable def dyadicBSplineTreeOfDeg (knots : ℕ → ℝ) (p k n : ℕ) :
    DyadicSplinetTree (Fin k → (ℝ → ℝ)) n :=
  dyadicBSplineTreeOfDegAux knots p k 0 n

private theorem dyadicBSplineTreeOfDegAux_nodeAt {knots : ℕ → ℝ} {p k : ℕ} (off m : ℕ)
    (q : DyadicNodeIdx m) (j : Fin k) (x : ℝ) :
    (dyadicBSplineTreeOfDegAux knots p k off m).nodeAt q j x =
      BSpline.basis knots p ((off + dyadicInOrderIdx q) * k + j) x := by
  induction q generalizing off with
  | root => rfl
  | left q ih => exact ih off
  | right q ih =>
      rw [dyadicBSplineTreeOfDegAux, nodeAt_right, dyadicInOrderIdx_right]
      rw [ih (off + 2 ^ _), add_assoc]

/-- Exact B-spline formula at each node of `BSpline.dyadicBSplineTreeOfDeg`. -/
@[simp]
theorem dyadicBSplineTreeOfDeg_nodeAt {knots : ℕ → ℝ} {p k n : ℕ}
    (q : DyadicNodeIdx n) (j : Fin k) (x : ℝ) :
    (dyadicBSplineTreeOfDeg knots p k n).nodeAt q j x =
      BSpline.basis knots p (dyadicInOrderIdx q * k + j) x := by
  simpa [dyadicBSplineTreeOfDeg] using dyadicBSplineTreeOfDegAux_nodeAt 0 n q j x

private theorem dyadicSubtreeRange_subset_of_mem {n : ℕ} {u q : DyadicNodeIdx n}
    (hq : q ∈ u.subtreeNodes) :
    (dyadicSubtreeRange n u).1 ≤ (dyadicSubtreeRange n q).1 ∧
      (dyadicSubtreeRange n q).2 ≤ (dyadicSubtreeRange n u).2 := by
  induction u with
  | root =>
      rw [dyadicSubtreeRange_root]
      exact ⟨Nat.zero_le _, (dyadicSubtreeRange_bounds q).2⟩
  | left u ih =>
      rw [DyadicNodeIdx.subtreeNodes_left] at hq
      rcases hq with ⟨q', hq', rfl⟩
      rw [dyadicSubtreeRange_left, dyadicSubtreeRange_left]
      exact ih hq'
  | right u ih =>
      rw [DyadicNodeIdx.subtreeNodes_right] at hq
      rcases hq with ⟨q', hq', rfl⟩
      have h := ih hq'
      rw [dyadicSubtreeRange_right, dyadicSubtreeRange_right]
      exact ⟨Nat.add_le_add_left h.1 _, Nat.add_le_add_left h.2 _⟩

/-- For degree `p ≤ k` and monotone `knots`, every B-spline in the subtree of `u` is
supported inside `[knots (a * k), knots (b * k))`. -/
theorem dyadicBSplineTreeOfDeg_support_subset_subtreeRange {knots : ℕ → ℝ}
    (hmono : Monotone knots) {p k n : ℕ} (hp : p ≤ k)
    {u q : DyadicNodeIdx n} (hq : q ∈ u.subtreeNodes) (j : Fin k) {x : ℝ}
    (hne : (dyadicBSplineTreeOfDeg knots p k n).nodeAt q j x ≠ 0) :
    x ∈ Set.Ico (knots ((dyadicSubtreeRange n u).1 * k))
      (knots ((dyadicSubtreeRange n u).2 * k)) := by
  rw [dyadicBSplineTreeOfDeg_nodeAt] at hne
  have hmem := BSpline.mem_Ico_of_basis_ne_zero hmono hne
  have hsub := dyadicSubtreeRange_subset_of_mem hq
  have hidx := dyadicInOrderIdx_mem_subtreeRange q
  have hleft_idx : (dyadicSubtreeRange n u).1 * k ≤ dyadicInOrderIdx q * k + j := by
    have := Nat.mul_le_mul_right k (hsub.1.trans hidx.1)
    omega
  have hright_idx : dyadicInOrderIdx q * k + j + p + 1 ≤
      (dyadicSubtreeRange n u).2 * k := by
    have hmul := Nat.mul_le_mul_right k (hidx.2.trans hsub.2)
    have hj : (j : ℕ) + 1 ≤ k := j.isLt
    have hp1 : (j : ℕ) + p + 1 ≤ 2 * k := by omega
    nlinarith
  exact ⟨(hmono hleft_idx).trans hmem.1, lt_of_lt_of_le hmem.2 (hmono hright_idx)⟩

/-- Any non-rightmost node `p` has upper subtree range bound at most `2 ^ n - 1`. -/
theorem dyadicSubtreeRange_right_le_of_not_isRightmost {n : ℕ} {p : DyadicNodeIdx n}
    (hp : ¬ p.isRightmost) :
    (dyadicSubtreeRange n p).2 ≤ 2 ^ n - 1 := by
  induction p with
  | root => exact absurd trivial hp
  | @left m p _ =>
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hb := (dyadicSubtreeRange_bounds p).2
      rw [dyadicSubtreeRange_left, pow_succ']
      omega
  | @right m p ih =>
      have hih := ih hp
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [dyadicSubtreeRange_right, pow_succ']
      omega

/-- Any non-leftmost node `p` has lower subtree range bound at least `1`. -/
theorem dyadicSubtreeRange_one_le_of_not_isLeftmost {n : ℕ} {p : DyadicNodeIdx n}
    (hp : ¬ p.isLeftmost) :
    1 ≤ (dyadicSubtreeRange n p).1 := by
  induction p with
  | root => exact absurd trivial hp
  | @left m p ih =>
      rw [dyadicSubtreeRange_left]
      exact ih hp
  | @right m p _ =>
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [dyadicSubtreeRange_right]
      omega

/-- Every regular tree index `dyadicInOrderIdx p * k + j.1` is strictly below `n + 1 - k`
whenever `n + 1 = k * 2 ^ N`. -/
theorem dyadicInOrderIdx_mul_add_lt_sub {n k N : ℕ} (hn : n + 1 = k * 2 ^ N)
    (p : DyadicNodeIdx N) (j : Fin k) :
    dyadicInOrderIdx p * k + j.1 < n + 1 - k := by
  have hidx := (dyadicInOrderIdx_mem_subtreeRange p).2.trans (dyadicSubtreeRange_bounds p).2
  have hmul : (dyadicInOrderIdx p + 2) * k ≤ k * 2 ^ N := by
    rw [mul_comm k (2 ^ N)]
    exact Nat.mul_le_mul_right k hidx
  have hk_le : k ≤ k * 2 ^ N := Nat.le_mul_of_pos_right k (Nat.two_pow_pos N)
  have hj : j.1 < k := j.isLt
  have hlt : dyadicInOrderIdx p * k + j.1 + k < (dyadicInOrderIdx p + 2) * k := by nlinarith
  omega

/-- Every regular tree index `dyadicInOrderIdx p * k + j.1` lies in `Fin (n + 1)` whenever
`n + 1 = k * 2 ^ N`. -/
theorem dyadicInOrderIdx_mul_add_lt {n k N : ℕ} (hn : n + 1 = k * 2 ^ N)
    (p : DyadicNodeIdx N) (j : Fin k) :
    dyadicInOrderIdx p * k + j.1 < n + 1 :=
  (dyadicInOrderIdx_mul_add_lt_sub hn p j).trans_le (Nat.sub_le _ _)

/-- Predicate witnessing that `(L, C, R)` appears as an internal node subtree inside a dyadic
splinet tree `t`. -/
inductive IsInternalSubtree {α : Type*} {m : ℕ}
    (L : DyadicSplinetTree α m) (C : α) (R : DyadicSplinetTree α m) :
    {n : ℕ} → DyadicSplinetTree α n → Prop
  | here : IsInternalSubtree L C R (.node L C R)
  | left {n : ℕ} {L₀ R₀ : DyadicSplinetTree α n} {C₀ : α} :
      IsInternalSubtree L C R L₀ → IsInternalSubtree L C R (.node L₀ C₀ R₀)
  | right {n : ℕ} {L₀ R₀ : DyadicSplinetTree α n} {C₀ : α} :
      IsInternalSubtree L C R R₀ → IsInternalSubtree L C R (.node L₀ C₀ R₀)

private lemma dyadicAux_hoffL {off m k n : ℕ}
    (hoff : (off + 2 ^ (m + 1)) * k ≤ n + 1) :
    (off + 2 ^ m) * k ≤ n + 1 := by
  have hpow : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
  exact (Nat.mul_le_mul_right k (Nat.add_le_add_left hpow off)).trans hoff

private lemma dyadicAux_hoffR {off m k n : ℕ}
    (hoff : (off + 2 ^ (m + 1)) * k ≤ n + 1) :
    (off + 2 ^ m + 2 ^ m) * k ≤ n + 1 := by
  have hpow2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ']; ring
  rwa [Nat.add_assoc, ← hpow2]

private lemma dyadicAux_center_lt {off m k n : ℕ}
    (hoff : (off + 2 ^ (m + 1)) * k ≤ n + 1) (j : Fin k) :
    (off + (2 ^ m - 1)) * k + j.1 < n + 1 := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hle_step : off + (2 ^ m - 1) + 1 ≤ off + 2 ^ (m + 1) := by rw [pow_succ']; omega
  have hj : j.1 < k := j.isLt
  have hlt : (off + (2 ^ m - 1)) * k + j.1 < (off + (2 ^ m - 1) + 1) * k := by nlinarith
  have hmul : (off + (2 ^ m - 1) + 1) * k ≤ (off + 2 ^ (m + 1)) * k :=
    Nat.mul_le_mul_right k hle_step
  exact (hlt.trans_le hmul).trans_le hoff

private noncomputable def dyadicRegularBSplineTreeLpAux {ξ : ℕ → ℝ} {n k : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (off : ℕ) :
    (m : ℕ) → (off + 2 ^ m) * k ≤ n + 1 →
      DyadicSplinetTree
        (Fin k → MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))))
        m
  | 0, _ => .leaf
  | m + 1, hoff =>
      .node
        (dyadicRegularBSplineTreeLpAux hξ off m (dyadicAux_hoffL hoff))
        (fun j ↦ periodicBSplineLp hξ k ⟨(off + (2 ^ m - 1)) * k + j.1,
          dyadicAux_center_lt hoff j⟩)
        (dyadicRegularBSplineTreeLpAux hξ (off + 2 ^ m) m (dyadicAux_hoffR hoff))

/-- Concrete `L²([ξ₀, ξ_{n+1}])` regular dyadic B-spline tree of height `N` and degree `k` for
`n + 1 = k * 2 ^ N`. -/
noncomputable def dyadicRegularBSplineTreeLp {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) :
    DyadicSplinetTree
      (Fin k → MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))))
      N :=
  dyadicRegularBSplineTreeLpAux hξ 0 N (by rw [zero_add, mul_comm, ← hn])

private theorem dyadicRegularBSplineTreeLpAux_nodeAt {ξ : ℕ → ℝ} {n k : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (off m : ℕ) (hoff : (off + 2 ^ m) * k ≤ n + 1)
    (p : DyadicNodeIdx m) (j : Fin k) :
    (dyadicRegularBSplineTreeLpAux hξ off m hoff).nodeAt p j =
      periodicBSplineLp hξ k ⟨(off + dyadicInOrderIdx p) * k + j.1, by
        have hidx := (dyadicInOrderIdx_mem_subtreeRange p).2.trans (dyadicSubtreeRange_bounds p).2
        have hj : j.1 < k := j.isLt
        have hlt : (off + dyadicInOrderIdx p) * k + j.1 < (off + 2 ^ m) * k := by nlinarith
        exact hlt.trans_le hoff⟩ := by
  induction p generalizing off with
  | root => rfl
  | left p ih => exact ih off _
  | right p ih =>
      rw [dyadicRegularBSplineTreeLpAux, nodeAt_right, ih (off + 2 ^ _) _]
      congr 1
      ext
      simp [dyadicInOrderIdx_right, add_assoc]

/-- Exact node evaluation of `BSpline.dyadicRegularBSplineTreeLp`. -/
@[simp]
theorem dyadicRegularBSplineTreeLp_nodeAt {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N)
    (p : DyadicNodeIdx N) (j : Fin k) :
    (dyadicRegularBSplineTreeLp hξ hn).nodeAt p j =
      periodicBSplineLp hξ k ⟨dyadicInOrderIdx p * k +
        j.1, dyadicInOrderIdx_mul_add_lt hn p j⟩ := by
  simpa [dyadicRegularBSplineTreeLp] using
    dyadicRegularBSplineTreeLpAux_nodeAt hξ 0 N (by rw [zero_add, mul_comm, ← hn]) p j

/-- Extra periodic boundary `k`-tuplet in `L²([ξ₀, ξ_{n+1}])` for `n + 1 = k * 2 ^ N`. -/
@[expose] noncomputable def dyadicExtraBSplineLp {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) :
    Fin k → MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))) :=
  fun j ↦ periodicBSplineLp hξ k ⟨n + 1 - k + j.1, by
    have hk_le : k ≤ n + 1 := by
      rw [hn]; exact Nat.le_mul_of_pos_right k (Nat.two_pow_pos N)
    have hj : j.1 < k := j.isLt
    omega⟩

/-- Definitional formula for `BSpline.dyadicExtraBSplineLp`. -/
theorem dyadicExtraBSplineLp_def {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) :
    dyadicExtraBSplineLp hξ hn = fun j ↦
      periodicBSplineLp hξ k ⟨n + 1 - k + j.1, by
        have hk_le : k ≤ n + 1 := by
          rw [hn]; exact Nat.le_mul_of_pos_right k (Nat.two_pow_pos N)
        have hj : j.1 < k := j.isLt
        omega⟩ :=
  rfl

/-- Pointwise evaluation of `BSpline.dyadicExtraBSplineLp`. -/
@[simp]
theorem dyadicExtraBSplineLp_apply {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (j : Fin k) :
    dyadicExtraBSplineLp hξ hn j =
      periodicBSplineLp hξ k ⟨n + 1 - k + j.1, by
        have hk_le : k ≤ n + 1 := by
          rw [hn]; exact Nat.le_mul_of_pos_right k (Nat.two_pow_pos N)
        have hj : j.1 < k := j.isLt
        omega⟩ :=
  rfl

private lemma periodicBSplineLp_regular_ae_Ico_block {ξ : ℕ → ℝ} {n k : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) {a b idx : ℕ}
    (ha : a ≤ idx) (hb : idx + k + 1 ≤ b) (hbn : b ≤ n + 1) (hi : idx < n + 1 - k)
    (hlt : idx < n + 1) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
      (periodicBSplineLp hξ k ⟨idx, hlt⟩ : ℝ → ℝ) x ≠ 0 → x ∈ Set.Ico (ξ a) (ξ b) := by
  filter_upwards [periodicBSplineLp_support_ae_subset_regular hξ (i := ⟨idx, hlt⟩) hi]
    with x hx hne
  have hmem := hx hne
  have hlo : ξ a ≤ ξ idx :=
    hξ.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) ha
  have hhi : ξ (idx + k + 1) ≤ ξ b :=
    hξ.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hbn) hb
  exact ⟨hlo.trans hmem.1, hmem.2.trans_le hhi⟩

/-- Almost-everywhere support localization of every node of `BSpline.dyadicRegularBSplineTreeLp`
to its `dyadicSubtreeRange` knot interval. -/
theorem dyadicRegularBSplineTreeLp_nodeAt_ae_support {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N)
    (p : DyadicNodeIdx N) (j : Fin k) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
      ((dyadicRegularBSplineTreeLp hξ hn).nodeAt p j : ℝ → ℝ) x ≠ 0 →
        x ∈ Set.Ico (ξ ((dyadicSubtreeRange N p).1 * k))
          (ξ ((dyadicSubtreeRange N p).2 * k)) := by
  rw [dyadicRegularBSplineTreeLp_nodeAt]
  have hidx := dyadicInOrderIdx_mem_subtreeRange p
  have hb := (dyadicSubtreeRange_bounds p).2
  have ha : (dyadicSubtreeRange N p).1 * k ≤ dyadicInOrderIdx p * k + j.1 := by
    have := Nat.mul_le_mul_right k hidx.1
    omega
  have hright : dyadicInOrderIdx p * k + j.1 + k + 1 ≤ (dyadicSubtreeRange N p).2 * k := by
    have hmul := Nat.mul_le_mul_right k hidx.2
    have hj : j.1 < k := j.isLt
    nlinarith
  have hbn : (dyadicSubtreeRange N p).2 * k ≤ n + 1 := by
    rw [hn, mul_comm k (2 ^ N)]
    exact Nat.mul_le_mul_right k hb
  exact periodicBSplineLp_regular_ae_Ico_block hξ ha hright hbn
    (dyadicInOrderIdx_mul_add_lt_sub hn p j) (dyadicInOrderIdx_mul_add_lt hn p j)

private lemma ae_support_of_mem_span_lp {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {ι : Type*} {v : ι → MeasureTheory.Lp ℝ 2 μ} {S : Set α}
    (hv : ∀ i, ∀ᵐ x ∂μ, (v i : α → ℝ) x ≠ 0 → x ∈ S)
    {w : MeasureTheory.Lp ℝ 2 μ} (hw : w ∈ Submodule.span ℝ (Set.range v)) :
    ∀ᵐ x ∂μ, (w : α → ℝ) x ≠ 0 → x ∈ S := by
  refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ hv i) ?_ ?_ ?_ hw
  · filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 μ] with x hx hne
    exact absurd hx hne
  · intro u y _ _ hu hy
    filter_upwards [MeasureTheory.Lp.coeFn_add u y, hu, hy] with x hadd hux hyx hne
    rw [hadd, Pi.add_apply] at hne
    by_cases hu0 : (u : α → ℝ) x = 0
    · rw [hu0, zero_add] at hne
      exact hyx hne
    · exact hux hu0
  · intro c u _ hu
    filter_upwards [MeasureTheory.Lp.coeFn_smul c u, hu] with x hsmul hux hne
    rw [hsmul, Pi.smul_apply, smul_eq_mul] at hne
    exact hux (right_ne_zero_of_mul hne)

private lemma ae_support_dyadicOrthogonalize_nodeAt {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {k : ℕ} :
    ∀ {m : ℕ} (t : DyadicSplinetTree (Fin k → MeasureTheory.Lp ℝ 2 μ) m)
      (S : Set α), (∀ q j, ∀ᵐ x ∂μ, (t.nodeAt q j : α → ℝ) x ≠ 0 → x ∈ S) →
      ∀ (p : DyadicNodeIdx m) (j : Fin k),
        ∀ᵐ x ∂μ, ((dyadicOrthogonalize t).nodeAt p j : α → ℝ) x ≠ 0 → x ∈ S
  | 0, .leaf, _, _, p, _ => nomatch p
  | _ + 1, .node L C R, S, ht, p, j => by
      have htL : ∀ q i, ∀ᵐ x ∂μ, (L.nodeAt q i : α → ℝ) x ≠ 0 → x ∈ S :=
        fun q i ↦ ht (.left q) i
      have htR : ∀ q i, ∀ᵐ x ∂μ, (R.nodeAt q i : α → ℝ) x ≠ 0 → x ∈ S :=
        fun q i ↦ ht (.right q) i
      cases p with
      | left p' =>
          rw [dyadicOrthogonalize_node, nodeAt_left]
          exact ae_support_dyadicOrthogonalize_nodeAt L S htL p' j
      | right p' =>
          rw [dyadicOrthogonalize_node, nodeAt_right]
          exact ae_support_dyadicOrthogonalize_nodeAt R S htR p' j
      | root =>
          rw [dyadicOrthogonalize_node, nodeAt_root]
          refine ae_support_of_mem_span_lp (fun i ↦ ?_)
            (InnerProductSpace.lowdinSymm_mem_span (𝕜 := ℝ) _ j)
          rw [dyadicRootProj_apply]
          have hC : ∀ᵐ x ∂μ, (C i : α → ℝ) x ≠ 0 → x ∈ S := ht .root i
          have hLsum : ∀ᵐ x ∂μ,
              ((∑ p', ∑ r, ⟪C i, (dyadicOrthogonalize L).nodeAt p' r⟫ •
                  (dyadicOrthogonalize L).nodeAt p' r : MeasureTheory.Lp ℝ 2 μ) : α → ℝ) x ≠ 0 →
                x ∈ S :=
            ae_support_of_mem_span_lp
              (fun idx : DyadicNodeIdx _ × Fin k ↦
                ae_support_dyadicOrthogonalize_nodeAt L S htL idx.1 idx.2)
              (Submodule.sum_mem _ fun p' _ ↦ Submodule.sum_mem _ fun r _ ↦
                Submodule.smul_mem _ _
                  (Submodule.subset_span ⟨(p', r), rfl⟩))
          have hRsum : ∀ᵐ x ∂μ,
              ((∑ p', ∑ r, ⟪C i, (dyadicOrthogonalize R).nodeAt p' r⟫ •
                  (dyadicOrthogonalize R).nodeAt p' r : MeasureTheory.Lp ℝ 2 μ) : α → ℝ) x ≠ 0 →
                x ∈ S :=
            ae_support_of_mem_span_lp
              (fun idx : DyadicNodeIdx _ × Fin k ↦
                ae_support_dyadicOrthogonalize_nodeAt R S htR idx.1 idx.2)
              (Submodule.sum_mem _ fun p' _ ↦ Submodule.sum_mem _ fun r _ ↦
                Submodule.smul_mem _ _
                  (Submodule.subset_span ⟨(p', r), rfl⟩))
          filter_upwards [MeasureTheory.Lp.coeFn_sub
              (C i - ∑ p', ∑ r, ⟪C i, (dyadicOrthogonalize L).nodeAt p' r⟫ •
                (dyadicOrthogonalize L).nodeAt p' r)
              (∑ p', ∑ r, ⟪C i, (dyadicOrthogonalize R).nodeAt p' r⟫ •
                (dyadicOrthogonalize R).nodeAt p' r),
            MeasureTheory.Lp.coeFn_sub (C i)
              (∑ p', ∑ r, ⟪C i, (dyadicOrthogonalize L).nodeAt p' r⟫ •
                (dyadicOrthogonalize L).nodeAt p' r),
            hC, hLsum, hRsum] with x hsub1 hsub2 hCx hLx hRx hne
          rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply] at hne
          by_contra hx
          have h1 : (C i : α → ℝ) x = 0 := by
            by_contra h; exact hx (hCx h)
          have h2 : ((∑ p', ∑ r, ⟪C i, (dyadicOrthogonalize L).nodeAt p' r⟫ •
              (dyadicOrthogonalize L).nodeAt p' r : MeasureTheory.Lp ℝ 2 μ) : α → ℝ) x = 0 := by
            by_contra h; exact hx (hLx h)
          have h3 : ((∑ p', ∑ r, ⟪C i, (dyadicOrthogonalize R).nodeAt p' r⟫ •
              (dyadicOrthogonalize R).nodeAt p' r : MeasureTheory.Lp ℝ 2 μ) : α → ℝ) x = 0 := by
            by_contra h; exact hx (hRx h)
          apply hne
          rw [h1, h2, h3, sub_zero, sub_zero]

private lemma ae_support_dyadicRegularBSplineTreeLpAux {ξ : ℕ → ℝ} {n k : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (off m : ℕ) (hoff : (off + 2 ^ m) * k ≤ n + 1)
    (p : DyadicNodeIdx m) (j : Fin k) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
      ((dyadicRegularBSplineTreeLpAux hξ off m hoff).nodeAt p j : ℝ → ℝ) x ≠ 0 →
        x ∈ Set.Ico (ξ (off * k)) (ξ ((off + 2 ^ m) * k)) := by
  rw [dyadicRegularBSplineTreeLpAux_nodeAt]
  have hidx := (dyadicInOrderIdx_mem_subtreeRange p).2.trans (dyadicSubtreeRange_bounds p).2
  have ha : off * k ≤ (off + dyadicInOrderIdx p) * k + j.1 := by nlinarith
  have hj : j.1 < k := j.isLt
  have hright : (off + dyadicInOrderIdx p) * k + j.1 + k + 1 ≤ (off + 2 ^ m) * k := by nlinarith
  have hi : (off + dyadicInOrderIdx p) * k + j.1 < n + 1 - k := by omega
  exact periodicBSplineLp_regular_ae_Ico_block hξ ha hright hoff hi _

private lemma ae_support_dyadicOrthogonalize_dyadicRegularBSplineTreeLpAux {ξ : ℕ → ℝ} {n k : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    ∀ (m off : ℕ) (hoff : (off + 2 ^ m) * k ≤ n + 1) (p : DyadicNodeIdx m) (j : Fin k),
      ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
        ((dyadicOrthogonalize (dyadicRegularBSplineTreeLpAux hξ off m hoff)).nodeAt p j :
            ℝ → ℝ) x ≠ 0 →
          x ∈ Set.Ico (ξ ((off + (dyadicSubtreeRange m p).1) * k))
            (ξ ((off + (dyadicSubtreeRange m p).2) * k))
  | 0, _, _, p, _ => nomatch p
  | m + 1, off, hoff, p, j => by
      cases p with
      | left p' =>
          rw [dyadicRegularBSplineTreeLpAux, dyadicOrthogonalize_node, nodeAt_left,
            dyadicSubtreeRange_left]
          exact ae_support_dyadicOrthogonalize_dyadicRegularBSplineTreeLpAux
            hξ m off (dyadicAux_hoffL hoff) p' j
      | right p' =>
          rw [dyadicRegularBSplineTreeLpAux, dyadicOrthogonalize_node, nodeAt_right,
            dyadicSubtreeRange_right]
          have hrec := ae_support_dyadicOrthogonalize_dyadicRegularBSplineTreeLpAux
            hξ m (off + 2 ^ m) (dyadicAux_hoffR hoff) p' j
          simpa [Nat.add_assoc] using hrec
      | root =>
          rw [dyadicSubtreeRange_root, add_zero]
          exact ae_support_dyadicOrthogonalize_nodeAt
            (dyadicRegularBSplineTreeLpAux hξ off (m + 1) hoff)
            (Set.Ico (ξ (off * k)) (ξ ((off + 2 ^ (m + 1)) * k)))
            (ae_support_dyadicRegularBSplineTreeLpAux hξ off (m + 1) hoff) .root j

/-- Subtree support preservation under `BSpline.dyadicOrthogonalize`: every orthogonalized vector
at node `p` vanishes a.e. outside `Set.Ico (ξ ((dyadicSubtreeRange N p).1 * k))
(ξ ((dyadicSubtreeRange N p).2 * k))`. -/
theorem dyadicOrthogonalize_dyadicRegularBSplineTreeLp_ae_support {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N)
    (p : DyadicNodeIdx N) (j : Fin k) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
      ((dyadicOrthogonalize (dyadicRegularBSplineTreeLp hξ hn)).nodeAt p j : ℝ → ℝ) x ≠ 0 →
        x ∈ Set.Ico (ξ ((dyadicSubtreeRange N p).1 * k))
          (ξ ((dyadicSubtreeRange N p).2 * k)) := by
  simpa [dyadicRegularBSplineTreeLp] using
    ae_support_dyadicOrthogonalize_dyadicRegularBSplineTreeLpAux hξ N 0
      (by rw [zero_add, mul_comm, ← hn]) p j

private lemma dyadicRegularBSplineTreeLpAux_isTreeOrtho {ξ : ℕ → ℝ} {n k : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    ∀ (m off : ℕ) (hoff : (off + 2 ^ m) * k ≤ n + 1),
      (dyadicRegularBSplineTreeLpAux hξ off m hoff).IsTreeOrtho
  | 0, _, _ => by
      rw [dyadicRegularBSplineTreeLpAux, DyadicSplinetTree.isTreeOrtho_leaf]
      trivial
  | m + 1, off, hoff => by
      let hoffL := dyadicAux_hoffL hoff
      let hoffR := dyadicAux_hoffR hoff
      rw [dyadicRegularBSplineTreeLpAux, DyadicSplinetTree.isTreeOrtho_node]
      refine ⟨dyadicRegularBSplineTreeLpAux_isTreeOrtho hξ m off hoffL,
        dyadicRegularBSplineTreeLpAux_isTreeOrtho hξ m (off + 2 ^ m) hoffR, ?_⟩
      rw [Submodule.isOrtho_span]
      rintro _ ⟨⟨p₁, j₁⟩, rfl⟩ _ ⟨⟨p₂, j₂⟩, rfl⟩
      have hL := ae_support_dyadicRegularBSplineTreeLpAux hξ off m hoffL p₁ j₁
      have hR := ae_support_dyadicRegularBSplineTreeLpAux hξ (off + 2 ^ m) m hoffR p₂ j₂
      have hdisj : Disjoint
          (Set.Ico (ξ (off * k)) (ξ ((off + 2 ^ m) * k)))
          (Set.Ico (ξ ((off + 2 ^ m) * k)) (ξ ((off + 2 ^ m + 2 ^ m) * k))) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        linarith [hx1.2, hx2.1]
      exact inner_periodicBSplineLp_eq_zero_of_ae_disjoint hL hR hdisj.aedisjoint

/-- The concrete `L²` regular dyadic B-spline tree `BSpline.dyadicRegularBSplineTreeLp` satisfies
`IsTreeOrtho`. -/
theorem dyadicRegularBSplineTreeLp_isTreeOrtho {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) :
    (dyadicRegularBSplineTreeLp hξ hn).IsTreeOrtho :=
  dyadicRegularBSplineTreeLpAux_isTreeOrtho hξ N 0 (by rw [zero_add, mul_comm, ← hn])

private lemma dyadicInOrderIdx_injective :
    ∀ {m : ℕ}, Function.Injective (dyadicInOrderIdx (n := m))
  | 0, p₁, _, _ => nomatch p₁
  | m + 1, .root, .root, _ => rfl
  | m + 1, .root, .left p₂, h => by
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2 := (dyadicInOrderIdx_mem_subtreeRange p₂).2.trans (dyadicSubtreeRange_bounds p₂).2
      rw [dyadicInOrderIdx_root, dyadicInOrderIdx_left] at h
      omega
  | m + 1, .root, .right p₂, h => by
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [dyadicInOrderIdx_root, dyadicInOrderIdx_right] at h
      omega
  | m + 1, .left p₁, .root, h => by
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h1 := (dyadicInOrderIdx_mem_subtreeRange p₁).2.trans (dyadicSubtreeRange_bounds p₁).2
      rw [dyadicInOrderIdx_left, dyadicInOrderIdx_root] at h
      omega
  | m + 1, .right p₁, .root, h => by
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [dyadicInOrderIdx_right, dyadicInOrderIdx_root] at h
      omega
  | m + 1, .left p₁, .left p₂, h => by
      rw [dyadicInOrderIdx_left, dyadicInOrderIdx_left] at h
      exact congrArg DyadicNodeIdx.left (dyadicInOrderIdx_injective h)
  | m + 1, .left p₁, .right p₂, h => by
      have h1 := (dyadicInOrderIdx_mem_subtreeRange p₁).2.trans (dyadicSubtreeRange_bounds p₁).2
      rw [dyadicInOrderIdx_left, dyadicInOrderIdx_right] at h
      omega
  | m + 1, .right p₁, .left p₂, h => by
      have h2 := (dyadicInOrderIdx_mem_subtreeRange p₂).2.trans (dyadicSubtreeRange_bounds p₂).2
      rw [dyadicInOrderIdx_right, dyadicInOrderIdx_left] at h
      omega
  | m + 1, .right p₁, .right p₂, h => by
      rw [dyadicInOrderIdx_right, dyadicInOrderIdx_right] at h
      exact congrArg DyadicNodeIdx.right (dyadicInOrderIdx_injective (Nat.add_left_cancel h))

private def periodicDyadicIdxMap {n k N : ℕ} (hn : n + 1 = k * 2 ^ N) :
    DyadicNodeIdx N × Fin k ⊕ Fin k → Fin (n + 1)
  | .inl (p, j) => ⟨dyadicInOrderIdx p * k + j.1, dyadicInOrderIdx_mul_add_lt hn p j⟩
  | .inr j => ⟨n + 1 - k + j.1, by
      have hk_le : k ≤ n + 1 := by
        rw [hn]; exact Nat.le_mul_of_pos_right k (Nat.two_pow_pos N)
      have hj : j.1 < k := j.isLt
      omega⟩

private lemma periodicDyadicIdxMap_injective {n k N : ℕ} (hn : n + 1 = k * 2 ^ N) :
    Function.Injective (periodicDyadicIdxMap hn) := by
  rintro (⟨p₁, j₁⟩ | j₁) (⟨p₂, j₂⟩ | j₂) h
  · have hval : dyadicInOrderIdx p₁ * k + j₁.1 = dyadicInOrderIdx p₂ * k + j₂.1 :=
      congrArg Fin.val h
    have hj1 : j₁.1 < k := j₁.isLt
    have hj2 : j₂.1 < k := j₂.isLt
    have hq : dyadicInOrderIdx p₁ = dyadicInOrderIdx p₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    have hj : j₁ = j₂ := Fin.ext (by nlinarith)
    exact congrArg Sum.inl (Prod.ext (dyadicInOrderIdx_injective hq) hj)
  · have hval : dyadicInOrderIdx p₁ * k + j₁.1 = n + 1 - k + j₂.1 := congrArg Fin.val h
    have hlt := dyadicInOrderIdx_mul_add_lt_sub hn p₁ j₁
    omega
  · have hval : n + 1 - k + j₁.1 = dyadicInOrderIdx p₂ * k + j₂.1 := congrArg Fin.val h
    have hlt := dyadicInOrderIdx_mul_add_lt_sub hn p₂ j₂
    omega
  · have hval : n + 1 - k + j₁.1 = n + 1 - k + j₂.1 := congrArg Fin.val h
    exact congrArg Sum.inr (Fin.ext (by omega))

private lemma periodicDyadicIdxMap_surjective {n k N : ℕ} (hn : n + 1 = k * 2 ^ N) :
    Function.Surjective (periodicDyadicIdxMap hn) := by
  refine ((Fintype.bijective_iff_injective_and_card (periodicDyadicIdxMap hn)).mpr
    ⟨periodicDyadicIdxMap_injective hn, ?_⟩).2
  simp only [Fintype.card_sum, Fintype.card_prod, card_dyadicNodeIdx, Fintype.card_fin]
  have hpow : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  rw [hn]
  zify [hpow]
  ring

private lemma sum_elim_periodicBSplineLp_eq_comp {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) :
    Sum.elim (dyadicRegularBSplineTreeLp hξ hn).flatten (dyadicExtraBSplineLp hξ hn) =
      (fun i : Fin (n + 1) ↦ periodicBSplineLp hξ k i) ∘ periodicDyadicIdxMap hn := by
  ext (⟨p, j⟩ | j)
  · simp [flatten_apply_eq, periodicDyadicIdxMap]
  · simp [periodicDyadicIdxMap]

/-- **Joint linear independence** of the `L²` regular dyadic tree and the extra periodic
`k`-tuplet whenever `n + 1 = k * 2 ^ N` with `1 ≤ N`. -/
theorem linearIndependent_dyadicPeriodicBSplineLp {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N) :
    LinearIndependent ℝ
      (Sum.elim (dyadicRegularBSplineTreeLp hξ hn).flatten (dyadicExtraBSplineLp hξ hn)) := by
  have hpow : 2 ≤ 2 ^ N := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  have hkn : k ≤ n := by nlinarith
  rw [sum_elim_periodicBSplineLp_eq_comp hξ hn]
  exact (linearIndependent_periodicBSplineLp hkn hξ).comp (periodicDyadicIdxMap hn)
    (periodicDyadicIdxMap_injective hn)

/-- Concrete `L²([ξ₀, ξ_{n+1}])` periodic dyadic splinet of degree `k` and height `N` for
`n + 1 = k * 2 ^ N`. -/
@[expose] noncomputable def periodicDyadicSplinetLp {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) :
    DyadicNodeIdx N × Fin k ⊕ Fin k →
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))) :=
  periodicDyadicSplinet (dyadicRegularBSplineTreeLp hξ hn) (dyadicExtraBSplineLp hξ hn)

/-- Definitional formula for `BSpline.periodicDyadicSplinetLp`. -/
theorem periodicDyadicSplinetLp_def {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) :
    periodicDyadicSplinetLp hξ hn =
      periodicDyadicSplinet (dyadicRegularBSplineTreeLp hξ hn) (dyadicExtraBSplineLp hξ hn) :=
  rfl

/-- Evaluation of `BSpline.periodicDyadicSplinetLp` on regular tree indices. -/
@[simp]
theorem periodicDyadicSplinetLp_apply_inl {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N)
    (idx : DyadicNodeIdx N × Fin k) :
    periodicDyadicSplinetLp hξ hn (Sum.inl idx) =
      (dyadicOrthogonalize (dyadicRegularBSplineTreeLp hξ hn)).flatten idx :=
  periodicDyadicSplinet_apply_inl _ _ idx

/-- Evaluation of `BSpline.periodicDyadicSplinetLp` on extra periodic indices. -/
@[simp]
theorem periodicDyadicSplinetLp_apply_inr {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (j : Fin k) :
    periodicDyadicSplinetLp hξ hn (Sum.inr j) =
      InnerProductSpace.lowdinSymm ℝ
        (projExtra (dyadicOrthogonalize (dyadicRegularBSplineTreeLp hξ hn))
          (dyadicExtraBSplineLp hξ hn)) j :=
  periodicDyadicSplinet_apply_inr _ _ j

/-- **Orthonormality** of `BSpline.periodicDyadicSplinetLp` in `L²([ξ₀, ξ_{n+1}])`. -/
theorem orthonormal_periodicDyadicSplinetLp {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N) :
    Orthonormal ℝ (periodicDyadicSplinetLp hξ hn) :=
  orthonormal_periodicDyadicSplinet
    (linearIndependent_dyadicPeriodicBSplineLp hξ hn hN)
    (dyadicRegularBSplineTreeLp_isTreeOrtho hξ hn)

/-- **Span equality**: `BSpline.periodicDyadicSplinetLp` spans the exact `L²` periodic spline
subspace `BSpline.periodicSplineLpSubspace hξ k`. -/
theorem span_periodicDyadicSplinetLp {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N) :
    Submodule.span ℝ (Set.range (periodicDyadicSplinetLp hξ hn)) =
      periodicSplineLpSubspace hξ k := by
  rw [periodicDyadicSplinetLp_def,
    span_periodicDyadicSplinet
      (linearIndependent_dyadicPeriodicBSplineLp hξ hn hN)
      (dyadicRegularBSplineTreeLp_isTreeOrtho hξ hn),
    sum_elim_periodicBSplineLp_eq_comp hξ hn,
    Set.range_comp, (periodicDyadicIdxMap_surjective hn).range_eq, Set.image_univ,
    periodicSplineLpSubspace_def]

/-- The periodic spline subspace `BSpline.periodicSplineLpSubspace` admits an orthogonal
projection. -/
theorem hasOrthogonalProjection_periodicSplineLpSubspace {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N) :
    (periodicSplineLpSubspace hξ k).HasOrthogonalProjection := by
  rw [← span_periodicDyadicSplinetLp hξ hn hN]
  exact hasOrthogonalProjection_span_orthonormal
    (orthonormal_periodicDyadicSplinetLp hξ hn hN)

/-- Orthogonal projection of any `f ∈ L²([ξ₀, ξ_{n+1}])` onto `BSpline.periodicSplineLpSubspace`
is given by the orthonormal splinet expansion. -/
theorem starProjection_periodicSplineLpSubspace {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N)
    [(periodicSplineLpSubspace hξ k).HasOrthogonalProjection]
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))) :
    (periodicSplineLpSubspace hξ k).starProjection f =
      ∑ idx, ⟪f, periodicDyadicSplinetLp hξ hn idx⟫ • periodicDyadicSplinetLp hξ hn idx := by
  have hspan := span_periodicDyadicSplinetLp hξ hn hN
  have hon := orthonormal_periodicDyadicSplinetLp hξ hn hN
  have hmem : (∑ idx, ⟪f, periodicDyadicSplinetLp hξ hn idx⟫ • periodicDyadicSplinetLp hξ hn idx) ∈
      periodicSplineLpSubspace hξ k := by
    rw [← hspan]
    exact Submodule.sum_mem _ fun idx _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  have horth : ∀ w ∈ periodicSplineLpSubspace hξ k,
      ⟪f - ∑ idx, ⟪f, periodicDyadicSplinetLp hξ hn idx⟫ •
        periodicDyadicSplinetLp hξ hn idx, w⟫ = 0 := by
    intro w hw
    rw [← hspan] at hw
    classical
    refine Submodule.span_induction (fun _ ⟨idx₀, hidx₀⟩ ↦ ?_) (inner_zero_right _)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
    rw [← hidx₀, inner_sub_left, sum_inner]
    simp_rw [inner_smul_left, RCLike.conj_to_real]
    simp [orthonormal_iff_ite.mp hon, Finset.sum_ite_eq']
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth

/-- Dimension of the span of `BSpline.periodicDyadicSplinetLp` equals `n + 1`. -/
theorem finrank_periodicDyadicSplinetLp {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (periodicDyadicSplinetLp hξ hn))) = n + 1 := by
  have hpow : 2 ≤ 2 ^ N := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  have hkn : k ≤ n := by nlinarith
  rw [span_periodicDyadicSplinetLp hξ hn hN]
  exact finrank_periodicSplineLpSubspace hkn hξ

/-- Dimension of the span of `BSpline.periodicDyadicSplinetLp` equals `k * 2 ^ N`. -/
theorem finrank_periodicDyadicSplinetLp_eq_mul {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) (hN : 1 ≤ N) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (periodicDyadicSplinetLp hξ hn))) =
      k * 2 ^ N := by
  rw [finrank_periodicDyadicSplinetLp hξ hn hN, hn]

private lemma dyadicAux_center_ae_support {ξ : ℕ → ℝ} {n k off m : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hoff : (off + 2 ^ (m + 1)) * k ≤ n + 1)
    (j : Fin k) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
      (periodicBSplineLp hξ k
          ⟨(off + (2 ^ m - 1)) * k + j.1, dyadicAux_center_lt hoff j⟩ : ℝ → ℝ) x ≠ 0 →
        x ∈ Set.Ico (ξ ((off + 2 ^ m - 1) * k)) (ξ ((off + 2 ^ m + 1) * k)) := by
  have hoffR := dyadicAux_hoffR hoff
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have ha : (off + 2 ^ m - 1) * k ≤ (off + (2 ^ m - 1)) * k + j.1 := by
    rw [show off + 2 ^ m - 1 = off + (2 ^ m - 1) by omega]; nlinarith
  have hj : j.1 < k := j.isLt
  have hb : (off + (2 ^ m - 1)) * k + j.1 + k + 1 ≤ (off + 2 ^ m + 1) * k := by
    have hsub : off + (2 ^ m - 1) + 2 = off + 2 ^ m + 1 := by omega
    nlinarith
  have hbn : (off + 2 ^ m + 1) * k ≤ n + 1 :=
    (Nat.mul_le_mul_right k (by omega : off + 2 ^ m + 1 ≤ off + 2 ^ m + 2 ^ m)).trans hoffR
  have hi : (off + (2 ^ m - 1)) * k + j.1 < n + 1 - k := by omega
  exact periodicBSplineLp_regular_ae_Ico_block hξ ha hb hbn hi _

private lemma dyadicRootProj_periodicBSplineLpAux_eq_localized {ξ : ℕ → ℝ} {n k : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (off m : ℕ)
    (hoff : (off + 2 ^ (m + 1)) * k ≤ n + 1) :
    let hoffL := dyadicAux_hoffL hoff
    let hoffR := dyadicAux_hoffR hoff
    let L := dyadicRegularBSplineTreeLpAux hξ off m hoffL
    let R := dyadicRegularBSplineTreeLpAux hξ (off + 2 ^ m) m hoffR
    let C : Fin k →
        MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))) :=
      fun j ↦ periodicBSplineLp hξ k ⟨(off + (2 ^ m - 1)) * k + j.1, dyadicAux_center_lt hoff j⟩
    dyadicRootProj (dyadicOrthogonalize L) (dyadicOrthogonalize R) C =
      dyadicRootProjLocalized (dyadicOrthogonalize L) (dyadicOrthogonalize R) C := by
  intro hoffL hoffR L R C
  refine dyadicRootProj_eq_localized L R C (fun p hp i j ↦ ?_) (fun p hp i j ↦ ?_)
  · have hC := dyadicAux_center_ae_support hξ hoff j
    have hL : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
        (L.nodeAt p i : ℝ → ℝ) x ≠ 0 →
          x ∈ Set.Ico (ξ (off * k)) (ξ ((off + 2 ^ m - 1) * k)) := by
      rw [dyadicRegularBSplineTreeLpAux_nodeAt]
      have hidx := (dyadicInOrderIdx_mem_subtreeRange p).2.trans
        (dyadicSubtreeRange_right_le_of_not_isRightmost hp)
      have ha : off * k ≤ (off + dyadicInOrderIdx p) * k + i.1 := by nlinarith
      have hi_lt : i.1 < k := i.isLt
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hb : (off + dyadicInOrderIdx p) * k + i.1 + k + 1 ≤ (off + 2 ^ m - 1) * k := by
        have : off + dyadicInOrderIdx p + 2 ≤ off + 2 ^ m - 1 := by omega
        nlinarith
      have hbn : (off + 2 ^ m - 1) * k ≤ n + 1 :=
        (Nat.mul_le_mul_right k (by omega : off + 2 ^ m - 1 ≤ off + 2 ^ m)).trans hoffL
      have hi : (off + dyadicInOrderIdx p) * k + i.1 < n + 1 - k := by omega
      exact periodicBSplineLp_regular_ae_Ico_block hξ ha hb hbn hi _
    have hdisj : Disjoint
        (Set.Ico (ξ ((off + 2 ^ m - 1) * k)) (ξ ((off + 2 ^ m + 1) * k)))
        (Set.Ico (ξ (off * k)) (ξ ((off + 2 ^ m - 1) * k))) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      linarith [hx1.1, hx2.2]
    exact inner_periodicBSplineLp_eq_zero_of_ae_disjoint hC hL hdisj.aedisjoint
  · have hC := dyadicAux_center_ae_support hξ hoff j
    have hR : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
        (R.nodeAt p i : ℝ → ℝ) x ≠ 0 →
          x ∈ Set.Ico (ξ ((off + 2 ^ m + 1) * k)) (ξ ((off + 2 ^ m + 2 ^ m) * k)) := by
      rw [dyadicRegularBSplineTreeLpAux_nodeAt]
      have h1_idx := (dyadicSubtreeRange_one_le_of_not_isLeftmost hp).trans
        (dyadicInOrderIdx_mem_subtreeRange p).1
      have h2_idx := (dyadicInOrderIdx_mem_subtreeRange p).2.trans (dyadicSubtreeRange_bounds p).2
      have ha : (off + 2 ^ m + 1) * k ≤ (off + 2 ^ m + dyadicInOrderIdx p) * k + i.1 := by
        have : off + 2 ^ m + 1 ≤ off + 2 ^ m + dyadicInOrderIdx p := by omega
        nlinarith
      have hi_lt : i.1 < k := i.isLt
      have hb : (off + 2 ^ m + dyadicInOrderIdx p) * k + i.1 + k + 1 ≤
          (off + 2 ^ m + 2 ^ m) * k := by
        have : off + 2 ^ m + dyadicInOrderIdx p + 2 ≤ off + 2 ^ m + 2 ^ m := by omega
        nlinarith
      have hi : (off + 2 ^ m + dyadicInOrderIdx p) * k + i.1 < n + 1 - k := by omega
      exact periodicBSplineLp_regular_ae_Ico_block hξ ha hb hoffR hi _
    have hdisj : Disjoint
        (Set.Ico (ξ ((off + 2 ^ m - 1) * k)) (ξ ((off + 2 ^ m + 1) * k)))
        (Set.Ico (ξ ((off + 2 ^ m + 1) * k)) (ξ ((off + 2 ^ m + 2 ^ m) * k))) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      linarith [hx1.2, hx2.1]
    exact inner_periodicBSplineLp_eq_zero_of_ae_disjoint hC hR hdisj.aedisjoint

private lemma dyadicRootProj_isInternalSubtree_aux {ξ : ℕ → ℝ} {n k : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) {m : ℕ}
    {L R : DyadicSplinetTree
      (Fin k → MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))))
      m}
    {C : Fin k → MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))} :
    ∀ (N' off : ℕ) (hoff : (off + 2 ^ N') * k ≤ n + 1),
      IsInternalSubtree L C R (dyadicRegularBSplineTreeLpAux hξ off N' hoff) →
      dyadicRootProj (dyadicOrthogonalize L) (dyadicOrthogonalize R) C =
        dyadicRootProjLocalized (dyadicOrthogonalize L) (dyadicOrthogonalize R) C
  | 0, _, _, hsub => by cases hsub
  | N' + 1, off, hoff, hsub => by
      cases hsub with
      | here => exact dyadicRootProj_periodicBSplineLpAux_eq_localized hξ off m hoff
      | left hsubL => exact dyadicRootProj_isInternalSubtree_aux hξ N' off _ hsubL
      | right hsubR => exact dyadicRootProj_isInternalSubtree_aux hξ N' (off + 2 ^ N') _ hsubR

/-- **Boundary-chain localization at every internal node** of
`BSpline.dyadicRegularBSplineTreeLp`: `dyadicRootProj` reduces identically to
`dyadicRootProjLocalized` over the `2 * m` boundary spine nodes. -/
theorem dyadicRootProj_periodicBSplineLp_eq_localized {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) {m : ℕ}
    {L R : DyadicSplinetTree
      (Fin k → MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))))
      m}
    {C : Fin k → MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))}
    (hsub : IsInternalSubtree L C R (dyadicRegularBSplineTreeLp hξ hn)) :
    dyadicRootProj (dyadicOrthogonalize L) (dyadicOrthogonalize R) C =
      dyadicRootProjLocalized (dyadicOrthogonalize L) (dyadicOrthogonalize R) C :=
  dyadicRootProj_isInternalSubtree_aux hξ N 0 (by rw [zero_add, mul_comm, ← hn]) hsub

/-- **Boundary-chain localization for the extra periodic projection**: `projExtra` against
`dyadicOrthogonalize (dyadicRegularBSplineTreeLp hξ hn)` uses only the `2 * N - 1` boundary
nodes. -/
theorem projExtra_periodicBSplineLp_eq_localized {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N) :
    projExtra (dyadicOrthogonalize (dyadicRegularBSplineTreeLp hξ hn))
        (dyadicExtraBSplineLp hξ hn) =
      projExtraLocalized (dyadicOrthogonalize (dyadicRegularBSplineTreeLp hξ hn))
        (dyadicExtraBSplineLp hξ hn) := by
  refine projExtra_eq_localized (dyadicRegularBSplineTreeLp hξ hn)
    (dyadicExtraBSplineLp hξ hn) fun p hpL hpR i j ↦ ?_
  have hk_le : k ≤ n + 1 := by
    rw [hn]; exact Nat.le_mul_of_pos_right k (Nat.two_pow_pos N)
  have hExt : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
      (dyadicExtraBSplineLp hξ hn j : ℝ → ℝ) x ≠ 0 →
        x ∈ Set.Ico (ξ 0) (ξ k) ∪ Set.Ico (ξ (n + 1 - k)) (ξ (n + 1)) := by
    rw [dyadicExtraBSplineLp_apply]
    filter_upwards [periodicBSplineLp_support_ae_subset_extra hk_le j.isLt hξ] with x hx hne
    rcases hx hne with hL | hR
    · left
      have hj1 : ξ (j.1 + 1) ≤ ξ k :=
        hξ.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hk_le) (by omega)
      exact ⟨hL.1, hL.2.trans_le hj1⟩
    · right
      have hlo : ξ (n + 1 - k) ≤ ξ (n + 1 - k + j.1) :=
        hξ.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega))
          (Nat.le_add_right _ _)
      exact ⟨hlo.trans hR.1, hR.2⟩
  have hNode : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
      ((dyadicRegularBSplineTreeLp hξ hn).nodeAt p i : ℝ → ℝ) x ≠ 0 →
        x ∈ Set.Ico (ξ k) (ξ (n + 1 - k)) := by
    have h2 := dyadicSubtreeRange_right_le_of_not_isRightmost hpR
    filter_upwards [dyadicRegularBSplineTreeLp_nodeAt_ae_support hξ hn p i] with x hx hne
    have hmem := hx hne
    have hlo_idx : k ≤ (dyadicSubtreeRange N p).1 * k := by
      have h1 := dyadicSubtreeRange_one_le_of_not_isLeftmost hpL
      nlinarith
    have hhi_idx : (dyadicSubtreeRange N p).2 * k ≤ n + 1 - k := by
      have hpow : 1 ≤ 2 ^ N := Nat.one_le_two_pow
      rw [hn, mul_comm k (2 ^ N), ← Nat.sub_one_mul]
      exact Nat.mul_le_mul_right k h2
    have hlo_le : (dyadicSubtreeRange N p).1 * k ≤ (dyadicSubtreeRange N p).2 * k :=
      Nat.mul_le_mul_right k (dyadicSubtreeRange_bounds p).1.le
    have h1n : (dyadicSubtreeRange N p).1 * k ≤ n + 1 :=
      hlo_le.trans (hhi_idx.trans (Nat.sub_le _ _))
    have hlo : ξ k ≤ ξ ((dyadicSubtreeRange N p).1 * k) :=
      hξ.monotoneOn (Set.mem_Iic.mpr hk_le) (Set.mem_Iic.mpr h1n) hlo_idx
    have hhi : ξ ((dyadicSubtreeRange N p).2 * k) ≤ ξ (n + 1 - k) :=
      hξ.monotoneOn (Set.mem_Iic.mpr (hhi_idx.trans (Nat.sub_le _ _)))
        (Set.mem_Iic.mpr (Nat.sub_le _ _)) hhi_idx
    exact ⟨hlo.trans hmem.1, hmem.2.trans_le hhi⟩
  have hdisj : Disjoint
      (Set.Ico (ξ 0) (ξ k) ∪ Set.Ico (ξ (n + 1 - k)) (ξ (n + 1)))
      (Set.Ico (ξ k) (ξ (n + 1 - k))) := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) hnode <;> linarith [hx.1, hx.2, hnode.1, hnode.2]
  exact inner_periodicBSplineLp_eq_zero_of_ae_disjoint hExt hNode hdisj.aedisjoint

private lemma coeFn_finset_sum_lp_periodic {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → MeasureTheory.Lp ℝ 2 μ) :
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

/-- **Global $C^{k-1}$ periodic representation**: every `f` in the span of
`BSpline.periodicDyadicSplinetLp hξ hn` is the `L²` class of a `T`-periodic
`ContDiff ℝ (k - 1 : ℕ)` linear combination of `BSpline.periodicBSplineExtension` functions whose
iterated derivatives of all orders agree at `ξ 0` and `ξ (n + 1)`. -/
theorem exists_contDiff_rep_of_mem_span_periodicDyadicSplinetLp {ξ : ℕ → ℝ} {n k N : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hn : n + 1 = k * 2 ^ N)
    (hk : 1 ≤ k) (hN : 1 ≤ N)
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))}
    (hf : f ∈ Submodule.span ℝ (Set.range (periodicDyadicSplinetLp hξ hn))) :
    ∃ c : Fin (n + 1) → ℝ,
      let g : ℝ → ℝ := fun x ↦ ∑ i : Fin (n + 1), c i * periodicBSplineExtension ξ n k i x
      ContDiff ℝ (k - 1 : ℕ) g ∧
      (∀ x : ℝ, g (x + (ξ (n + 1) - ξ 0)) = g x) ∧
      (∀ r : ℕ, iteratedDeriv r g (ξ (n + 1)) = iteratedDeriv r g (ξ 0)) ∧
      (f : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))] g ∧
      ∃ hg : MeasureTheory.MemLp g 2
          (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
        hg.toLp g = f := by
  rw [span_periodicDyadicSplinetLp hξ hn hN, mem_periodicSplineLpSubspace_iff] at hf
  obtain ⟨c, hfc⟩ := hf
  have hkn : k ≤ n + 1 := by
    rw [hn]; exact Nat.le_mul_of_pos_right k (Nat.two_pow_pos N)
  have h0n : ξ 0 < ξ (n + 1) :=
    hξ (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr le_rfl) (Nat.succ_pos n)
  let μ := MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))
  let g : ℝ → ℝ := fun x ↦ ∑ i : Fin (n + 1), c i * periodicBSplineExtension ξ n k i x
  have hIoo : ∀ᵐ x ∂μ, x ∈ Set.Ioo (ξ 0) (ξ (n + 1)) := by
    dsimp only [μ]
    rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    exact MeasureTheory.ae_restrict_mem measurableSet_Ioo
  have hae_fg : (f : ℝ → ℝ) =ᵐ[μ] g := by
    have h1 := coeFn_finset_sum_lp_periodic Finset.univ c (periodicBSplineLp hξ k)
    have h2 : ∀ᵐ x ∂μ, ∀ i : Fin (n + 1),
        (periodicBSplineLp hξ k i : ℝ → ℝ) x = periodicBSpline ξ n k i x :=
      MeasureTheory.ae_all_iff.mpr fun i ↦ coeFn_periodicBSplineLp hξ k i
    rw [hfc] at h1
    filter_upwards [h1, h2, hIoo] with x hx1 hx2 hxoo
    rw [hx1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hx2 i, periodicBSplineExtension_eq_on_Ico h0n k i ⟨hxoo.1.le, hxoo.2⟩]
  have hg_memLp : MeasureTheory.MemLp g 2 μ :=
    (MeasureTheory.Lp.memLp f).ae_eq hae_fg
  have htoLp : hg_memLp.toLp g = f := by
    ext1
    filter_upwards [hg_memLp.coeFn_toLp, hae_fg] with x hx1 hx2
    exact hx1.trans hx2.symm
  refine ⟨c, contDiff_sum_periodicBSplineExtension hk hkn hξ c, fun x ↦ ?_,
    fun r ↦ iteratedDeriv_sum_periodicBSplineExtension_endpoints hξ r k c,
    hae_fg, hg_memLp, htoLp⟩
  exact Finset.sum_congr rfl fun i _ ↦ by rw [periodicBSplineExtension_add_period h0n k i x]

/-! ### 3. Non-Vacuity Witness -/

/-- Concrete `k = 2`, `N = 2` (`n = 7`, `8` periodic quadratic splines) witness establishing
orthonormality, exact dimension `8`, boundary localization, and `C^1` periodic representation. -/
theorem exists_periodicDyadicSplinetLp_quadratic_witness :
    let ξ : ℕ → ℝ := fun j ↦ (j : ℝ)
    ∃ hξ : StrictMonoOn ξ (Set.Iic 8),
      Orthonormal ℝ (periodicDyadicSplinetLp (n := 7) (k := 2) (N := 2) hξ (by decide)) ∧
      Module.finrank ℝ
        (Submodule.span ℝ
          (Set.range (periodicDyadicSplinetLp (n := 7) (k := 2) (N := 2) hξ (by decide)))) = 8 ∧
      projExtra (dyadicOrthogonalize (dyadicRegularBSplineTreeLp (n := 7) (k := 2) (N := 2)
          hξ (by decide)))
          (dyadicExtraBSplineLp (n := 7) (k := 2) (N := 2) hξ (by decide)) =
        projExtraLocalized
          (dyadicOrthogonalize (dyadicRegularBSplineTreeLp (n := 7) (k := 2) (N := 2)
            hξ (by decide)))
          (dyadicExtraBSplineLp (n := 7) (k := 2) (N := 2) hξ (by decide)) := by
  intro ξ
  have hξ : StrictMonoOn ξ (Set.Iic 8) := fun _ _ _ _ h ↦ Nat.cast_lt.mpr h
  exact ⟨hξ, orthonormal_periodicDyadicSplinetLp hξ (by decide) (by decide),
    finrank_periodicDyadicSplinetLp hξ (by decide) (by decide),
    projExtra_periodicBSplineLp_eq_localized hξ (by decide)⟩

end BSpline
