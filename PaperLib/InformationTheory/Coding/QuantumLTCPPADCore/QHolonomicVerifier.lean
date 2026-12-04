module

public import PaperLib.Combinatorics.SymmetricFunction.BoxPartition.SymmetricPlanePartition
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.LinearAlgebra.Matrix.GaussBorel
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certified $q$-Holonomic Recurrences, Creative Telescoping, and Cofactor Determinants

Certified algebraic framework for $q$-holonomic linear recurrences and polynomial determinants
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Linear recurrence operators & creative telescoping (`QAnalogue`)**:
   `QAnalogue.LinearRecurrenceOp`, `QAnalogue.eq_of_linearRecurrence_of_base`,
   `QAnalogue.CreativeTelescopingCert`, `QAnalogue.sum_satisfies_recurrence`,
   `QAnalogue.telescope_of_cleared_cert`, `QAnalogue.telescope_of_cleared_mul_cert`, and
   `QAnalogue.sum_eq_of_creativeTelescoping_and_base`.
2. **Matrix determinant by cofactor-vector induction (`Matrix`)**:
   reuses canonical `Matrix.leadingPrincipal` (`PaperLib.LinearAlgebra.Matrix.GaussBorel`)
   with restriction API and cofactor-vector determinant induction
   `Matrix.det_eq_prod_of_cofactorVec` (Koutschan–Kauers–Zeilberger).
3. **Verified $q$-binomial certificates, $q$-Hankel determinants, TSPP, and sharpness**:
   Cauchy–Euler $q$-binomial theorem (`QAnalogue.qBinom_euler_prod`), alternating vanishing
   (`QAnalogue.qBinom_alternating_sum`), order-2 $q$-binomial sum recurrence
   (`QAnalogue.qBinom_sum_recurrence`), cleared-denominator weighted $q$-integer identity
   (`QAnalogue.polyQInt_weighted_sum_eq`), $q$-Chu–Vandermonde identities in `QAnalogue`,
   $q$-Pascal Hankel determinants (`Matrix.det_leadingPrincipal_qBinomHankel`) with a
   $3 \times 3$ polynomial & Dodgson witness, order-1 TSPP base-case compatibility
   (`MultidimYoungDiagram.tsppRecurrenceOp`), and sharpness witnesses in `ZMod 6` and at
   dropped initial values.

## Formalization notes

None.
-/

public section

/-! ### 1. Linear Recurrence Operators & Zeilberger Creative Telescoping -/

namespace QAnalogue

section LinearRecurrence

/-- An order-`order` linear recurrence operator
$(L S)(n) = \sum_{r = 0}^{\mathrm{order}} c_r(n) S(n + r)$ over a commutative ring `R`. -/
@[ext]
structure LinearRecurrenceOp (R : Type*) [CommRing R] (order : ℕ) where
  /-- Coefficient $c_r(n)$ multiplying $S(n + r)$ in the recurrence at index $n$. -/
  coeff : Fin (order + 1) → ℕ → R

/-- Apply a linear recurrence operator `L` to a sequence `S : ℕ → R` at index `n`. -/
def LinearRecurrenceOp.applyRecurrence {R : Type*} [CommRing R] {order : ℕ}
    (L : LinearRecurrenceOp R order) (S : ℕ → R) (n : ℕ) : R :=
  ∑ r : Fin (order + 1), L.coeff r n * S (n + r.1)

/-- Function-level definitional equation for `QAnalogue.LinearRecurrenceOp.applyRecurrence`. -/
theorem LinearRecurrenceOp.applyRecurrence_def {R : Type*} [CommRing R] {order : ℕ}
    (L : LinearRecurrenceOp R order) (S : ℕ → R) :
    L.applyRecurrence S = fun n ↦ ∑ r : Fin (order + 1), L.coeff r n * S (n + r.1) := by rfl

/-- Pointwise evaluation formula for `QAnalogue.LinearRecurrenceOp.applyRecurrence`. -/
@[simp, grind =]
theorem LinearRecurrenceOp.applyRecurrence_apply {R : Type*} [CommRing R] {order : ℕ}
    (L : LinearRecurrenceOp R order) (S : ℕ → R) (n : ℕ) :
    L.applyRecurrence S n = ∑ r : Fin (order + 1), L.coeff r n * S (n + r.1) := by rfl

/-- Applying a linear recurrence operator to the zero sequence yields zero. -/
theorem LinearRecurrenceOp.applyRecurrence_zero {R : Type*} [CommRing R] {order : ℕ}
    (L : LinearRecurrenceOp R order) (n : ℕ) : L.applyRecurrence 0 n = 0 := by simp

/-- Pointwise additivity of `QAnalogue.LinearRecurrenceOp.applyRecurrence`. -/
theorem LinearRecurrenceOp.applyRecurrence_add {R : Type*} [CommRing R] {order : ℕ}
    (L : LinearRecurrenceOp R order) (S T : ℕ → R) (n : ℕ) :
    L.applyRecurrence (S + T) n = L.applyRecurrence S n + L.applyRecurrence T n := by
  simp only [applyRecurrence_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Pointwise negation compatibility of `QAnalogue.LinearRecurrenceOp.applyRecurrence`. -/
theorem LinearRecurrenceOp.applyRecurrence_neg {R : Type*} [CommRing R] {order : ℕ}
    (L : LinearRecurrenceOp R order) (S : ℕ → R) (n : ℕ) :
    L.applyRecurrence (-S) n = -L.applyRecurrence S n := by
  simp only [applyRecurrence_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Pointwise subtraction compatibility of `QAnalogue.LinearRecurrenceOp.applyRecurrence`. -/
theorem LinearRecurrenceOp.applyRecurrence_sub {R : Type*} [CommRing R] {order : ℕ}
    (L : LinearRecurrenceOp R order) (S T : ℕ → R) (n : ℕ) :
    L.applyRecurrence (S - T) n = L.applyRecurrence S n - L.applyRecurrence T n := by
  simp only [applyRecurrence_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Pointwise scalar homogeneity of `QAnalogue.LinearRecurrenceOp.applyRecurrence`. -/
theorem LinearRecurrenceOp.applyRecurrence_smul {R : Type*} [CommRing R] {order : ℕ}
    (L : LinearRecurrenceOp R order) (c : R) (S : ℕ → R) (n : ℕ) :
    L.applyRecurrence (c • S) n = c * L.applyRecurrence S n := by
  simp only [applyRecurrence_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Recurrence Uniqueness Theorem.** Two sequences satisfying
`L.applyRecurrence S = L.applyRecurrence T` with `IsRegular` leading coefficient and agreeing for
`n < order` agree everywhere. -/
theorem eq_of_linearRecurrence_of_base {R : Type*} [CommRing R] {order : ℕ}
    (L : LinearRecurrenceOp R order) {S T : ℕ → R}
    (hrec : ∀ n, L.applyRecurrence S n = L.applyRecurrence T n)
    (hreg : ∀ n, IsRegular (L.coeff ⟨order, Nat.lt_succ_self order⟩ n))
    (hbase : ∀ n < order, S n = T n) : ∀ n, S n = T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n order with hlt | hle
    · exact hbase n hlt
    · set m : ℕ := n - order
      have hdiff : L.applyRecurrence (S - T) m = 0 := by
        rw [L.applyRecurrence_sub, hrec m, sub_self]
      rw [L.applyRecurrence_apply, Fin.sum_univ_castSucc] at hdiff
      have htail : ∑ r : Fin order, L.coeff r.castSucc m * (S - T) (m + r.1) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          simp only [Pi.sub_apply, ih (m + r.1) (by omega), sub_self, mul_zero]
      simp only [Fin.val_castSucc] at hdiff
      rw [htail, zero_add] at hdiff
      have hzero : (S - T) (m + order) = 0 := (hreg m).left (hdiff.trans (mul_zero _).symm)
      rw [Pi.sub_apply, Nat.sub_add_cancel hle, sub_eq_zero] at hzero
      exact hzero

/-- Inhomogeneous variant of `QAnalogue.eq_of_linearRecurrence_of_base` with common `rhs`. -/
theorem eq_of_linearRecurrence_eq_rhs_of_base {R : Type*} [CommRing R] {order : ℕ}
    (L : LinearRecurrenceOp R order) {S T rhs : ℕ → R}
    (hS : ∀ n, L.applyRecurrence S n = rhs n) (hT : ∀ n, L.applyRecurrence T n = rhs n)
    (hreg : ∀ n, IsRegular (L.coeff ⟨order, Nat.lt_succ_self order⟩ n))
    (hbase : ∀ n < order, S n = T n) : ∀ n, S n = T n :=
  eq_of_linearRecurrence_of_base L (fun n ↦ (hS n).trans (hT n).symm) hreg hbase

/-- Integral-domain specialization of `QAnalogue.eq_of_linearRecurrence_of_base`. -/
theorem eq_of_linearRecurrence_of_base_isDomain {R : Type*} [CommRing R] [IsDomain R]
    {order : ℕ} (L : LinearRecurrenceOp R order) {S T : ℕ → R}
    (hrec : ∀ n, L.applyRecurrence S n = L.applyRecurrence T n)
    (hne : ∀ n, L.coeff ⟨order, Nat.lt_succ_self order⟩ n ≠ 0)
    (hbase : ∀ n < order, S n = T n) : ∀ n, S n = T n :=
  eq_of_linearRecurrence_of_base L hrec (fun n ↦ IsRegular.of_ne_zero (hne n)) hbase

end LinearRecurrence

section CreativeTelescoping

/-- Zeilberger creative-telescoping certificate witnessing that
$S(n) = \sum_{k = 0}^{\mathrm{upper}(n)} \mathrm{summand}(n, k)$ satisfies
$(L S)(n) = \mathrm{inhom}(n)$. -/
structure CreativeTelescopingCert {R : Type*} [CommRing R] {order : ℕ}
    (L : LinearRecurrenceOp R order) (summand : ℕ → ℕ → R)
    (upper : ℕ → ℕ) (inhom : ℕ → R) where
  /-- Companion telescoping sequence $G(n, k)$. -/
  companion : ℕ → ℕ → R
  /-- Uniform summation horizon $B(n)$ dominating `upper (n + r)` for all `r ≤ order`. -/
  bound : ℕ → ℕ
  /-- Support domination hypothesis for shifted indices `n + r`. -/
  upper_le_bound : ∀ n (r : Fin (order + 1)), upper (n + r.1) ≤ bound n
  /-- Vanishing of the summand strictly above `upper m`. -/
  vanishes_above : ∀ m k, upper m < k → summand m k = 0
  /-- Pointwise creative-telescoping identity on `0 ≤ k ≤ bound n`. -/
  telescope_eq : ∀ n k, k ≤ bound n →
    ∑ r : Fin (order + 1), L.coeff r n * summand (n + r.1) k =
      companion n (k + 1) - companion n k
  /-- Boundary evaluation of the telescoping companion difference. -/
  boundary_eq : ∀ n, companion n (bound n + 1) - companion n 0 = inhom n

/-- **Zeilberger Recurrence Certification Theorem.** Any finite sum carrying a
`CreativeTelescopingCert` unconditionally satisfies `(L S)(n) = inhom n`. -/
theorem sum_satisfies_recurrence {R : Type*} [CommRing R] {order : ℕ}
    {L : LinearRecurrenceOp R order} {summand : ℕ → ℕ → R} {upper : ℕ → ℕ} {inhom : ℕ → R}
    (cert : CreativeTelescopingCert L summand upper inhom) (n : ℕ) :
    L.applyRecurrence (fun m ↦ ∑ k ∈ Finset.range (upper m + 1), summand m k) n = inhom n := by
  rw [L.applyRecurrence_apply]
  have hsum_ext : ∀ r : Fin (order + 1),
      (∑ k ∈ Finset.range (upper (n + r.1) + 1), summand (n + r.1) k) =
        ∑ k ∈ Finset.range (cert.bound n + 1), summand (n + r.1) k := fun r ↦
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (cert.upper_le_bound n r)))
      fun k _ hnot ↦ cert.vanishes_above (n + r.1) k (not_lt.mp (Finset.mem_range.not.mp hnot))
  calc
    ∑ r : Fin (order + 1),
        L.coeff r n * (∑ k ∈ Finset.range (upper (n + r.1) + 1), summand (n + r.1) k)
      = ∑ r : Fin (order + 1),
          ∑ k ∈ Finset.range (cert.bound n + 1), L.coeff r n * summand (n + r.1) k :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hsum_ext r, Finset.mul_sum]
    _ = ∑ k ∈ Finset.range (cert.bound n + 1),
          ∑ r : Fin (order + 1), L.coeff r n * summand (n + r.1) k := Finset.sum_comm
    _ = ∑ k ∈ Finset.range (cert.bound n + 1), (cert.companion n (k + 1) - cert.companion n k) :=
          Finset.sum_congr rfl fun k hk ↦
            cert.telescope_eq n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = inhom n := by
          rw [Finset.sum_range_sub (fun k ↦ cert.companion n k) (cert.bound n + 1),
            cert.boundary_eq n]

/-- **Cleared-Denominator Telescoping Lift.** A cleared identity against a regular multiplier
`denom n k` implies the exact `telescope_eq` obligation of `CreativeTelescopingCert`. -/
theorem telescope_of_cleared_cert {R : Type*} [CommRing R] {order : ℕ}
    {L : LinearRecurrenceOp R order} {summand companion : ℕ → ℕ → R} {B : ℕ → ℕ}
    (denom : ℕ → ℕ → R) (hreg : ∀ n k, k ≤ B n → IsRegular (denom n k))
    (hcleared : ∀ n k, k ≤ B n →
      ∑ r : Fin (order + 1), L.coeff r n * (denom n k * summand (n + r.1) k) =
        denom n k * companion n (k + 1) - denom n k * companion n k) :
    ∀ n k, k ≤ B n →
      ∑ r : Fin (order + 1), L.coeff r n * summand (n + r.1) k =
        companion n (k + 1) - companion n k := fun n k hk ↦ (hreg n k hk).left <| by
  calc
    denom n k * ∑ r : Fin (order + 1), L.coeff r n * summand (n + r.1) k
      = ∑ r : Fin (order + 1), L.coeff r n * (denom n k * summand (n + r.1) k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = denom n k * (companion n (k + 1) - companion n k) := by
          rw [hcleared n k hk]; ring

/-- **Rational-Certificate Cleared Telescoping Lift.** When `denom n k * companion n k = num n k`
with `denom n k` regular on `k ≤ B n + 1`, clearing by `denom n k * denom n (k + 1)` yields
`telescope_eq`. -/
theorem telescope_of_cleared_mul_cert {R : Type*} [CommRing R] {order : ℕ}
    {L : LinearRecurrenceOp R order} {summand companion denom num : ℕ → ℕ → R} {B : ℕ → ℕ}
    (hreg : ∀ n k, k ≤ B n + 1 → IsRegular (denom n k))
    (hnum : ∀ n k, k ≤ B n + 1 → denom n k * companion n k = num n k)
    (hcleared : ∀ n k, k ≤ B n →
      denom n k * denom n (k + 1) *
          ∑ r : Fin (order + 1), L.coeff r n * summand (n + r.1) k =
        denom n k * num n (k + 1) - denom n (k + 1) * num n k) :
    ∀ n k, k ≤ B n →
      ∑ r : Fin (order + 1), L.coeff r n * summand (n + r.1) k =
        companion n (k + 1) - companion n k := fun n k hk ↦
  ((hreg n k (Nat.le_succ_of_le hk)).mul (hreg n (k + 1) (Nat.succ_le_succ hk))).left <| by
    calc
      denom n k * denom n (k + 1) * ∑ r : Fin (order + 1), L.coeff r n * summand (n + r.1) k
        = denom n k * (denom n (k + 1) * companion n (k + 1)) -
            denom n (k + 1) * (denom n k * companion n k) := by
            rw [hcleared n k hk, hnum n (k + 1) (Nat.succ_le_succ hk),
              hnum n k (Nat.le_succ_of_le hk)]
      _ = denom n k * denom n (k + 1) * (companion n (k + 1) - companion n k) := by ring

/-- **One-Shot Creative-Telescoping Identity Theorem.** Combines `sum_satisfies_recurrence`
with `eq_of_linearRecurrence_of_base` to prove `∑ k, summand n k = T n` for all `n : ℕ`. -/
theorem sum_eq_of_creativeTelescoping_and_base {R : Type*} [CommRing R] {order : ℕ}
    {L : LinearRecurrenceOp R order} {summand : ℕ → ℕ → R} {upper : ℕ → ℕ} {inhom : ℕ → R}
    (cert : CreativeTelescopingCert L summand upper inhom) {T : ℕ → R}
    (hT : ∀ n, L.applyRecurrence T n = inhom n)
    (hreg : ∀ n, IsRegular (L.coeff ⟨order, Nat.lt_succ_self order⟩ n))
    (hbase : ∀ n < order, (∑ k ∈ Finset.range (upper n + 1), summand n k) = T n) :
    ∀ n, (∑ k ∈ Finset.range (upper n + 1), summand n k) = T n :=
  eq_of_linearRecurrence_eq_rhs_of_base L (sum_satisfies_recurrence cert) hT hreg hbase

end CreativeTelescoping

end QAnalogue

/-! ### 2. Matrix Determinant by Cofactor-Vector Induction -/

namespace Matrix

section CofactorInduction

variable {R : Type*}

/-- Restricting `leadingPrincipal A (n + 1)` along `Fin.castSucc` recovers
`leadingPrincipal A n`. -/
@[simp, grind =]
theorem leadingPrincipal_submatrix_castSucc (A : ℕ → ℕ → R) (n : ℕ) :
    (leadingPrincipal A (n + 1)).submatrix Fin.castSucc Fin.castSucc =
      leadingPrincipal A n := by
  ext i j; simp

/-- Deleting the final row and column of `leadingPrincipal A (n + 1)` recovers
`leadingPrincipal A n`. -/
@[grind =]
theorem leadingPrincipal_submatrix_succAbove_last (A : ℕ → ℕ → R) (n : ℕ) :
    (leadingPrincipal A (n + 1)).submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
      leadingPrincipal A n := by
  ext i j; simp

/-- **Single-Step Cofactor-Vector Determinant Recursion.** If `c : Fin (n + 1) → R` with
`c ⟨n, _⟩ = 1` satisfies `(leadingPrincipal A (n + 1)) *ᵥ c = d • Pi.single ⟨n, _⟩ 1`, then
`(leadingPrincipal A (n + 1)).det = d * (leadingPrincipal A n).det`. -/
theorem det_succ_eq_mul_of_cofactorVec [CommRing R] (A : ℕ → ℕ → R) (n : ℕ) (d : R)
    (c : Fin (n + 1) → R) (hc_last : c ⟨n, Nat.lt_succ_self n⟩ = 1)
    (hcol : (leadingPrincipal A (n + 1)) *ᵥ c = d • Pi.single ⟨n, Nat.lt_succ_self n⟩ 1) :
    (leadingPrincipal A (n + 1)).det = d * (leadingPrincipal A n).det := by
  let j₀ : Fin (n + 1) := Fin.last n
  have hj₀ : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j₀ := rfl
  rw [hj₀] at hc_last hcol
  have hcol_sum :
      (fun k ↦ ∑ i : Fin (n + 1), c i • (leadingPrincipal A (n + 1)) k i) =
        d • Pi.single j₀ 1 := by
    rw [← hcol]; ext k
    simp only [mulVec, dotProduct, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    (leadingPrincipal A (n + 1)).updateCol j₀ (d • Pi.single j₀ 1)
  have hdet_eq : M'.det = (leadingPrincipal A (n + 1)).det := by
    have hupd := Matrix.det_updateCol_sum (leadingPrincipal A (n + 1)) j₀ c
    rwa [hcol_sum, hc_last, one_smul] at hupd
  have hsingle :
      (∑ i : Fin (n + 1), (-1 : R) ^ (i + j₀ : ℕ) * M' i j₀ *
          (M'.submatrix i.succAbove j₀.succAbove).det) =
        (-1 : R) ^ (j₀ + j₀ : ℕ) * M' j₀ j₀ *
          (M'.submatrix j₀.succAbove j₀.succAbove).det :=
    Finset.sum_eq_single j₀
      (fun i _ hi ↦ by simp [show M' i j₀ = 0 by simp [M', Matrix.updateCol_self, hi]])
      (fun hnot ↦ absurd (Finset.mem_univ j₀) hnot)
  have hsign : (-1 : R) ^ (j₀ + j₀ : ℕ) = 1 := by
    rw [show (j₀ : ℕ) + (j₀ : ℕ) = 2 * n by simp [j₀, two_mul], pow_mul, neg_one_sq, one_pow]
  rw [← hdet_eq, Matrix.det_succ_column M' j₀, hsingle, hsign, one_mul]
  have hminor : M'.submatrix j₀.succAbove j₀.succAbove = leadingPrincipal A n := by
    ext r s; simp [M', j₀]
  simp [M', Matrix.updateCol_self, hminor]

/-- **Bounded-Horizon Cofactor-Vector Determinant Theorem.** -/
theorem det_eq_prod_of_cofactorVec_upto [CommRing R] (A : ℕ → ℕ → R) (d : ℕ → R) (N : ℕ)
    (hcof : ∀ n < N, ∃ c : Fin (n + 1) → R,
      c ⟨n, Nat.lt_succ_self n⟩ = 1 ∧
      (leadingPrincipal A (n + 1)) *ᵥ c = d n • Pi.single ⟨n, Nat.lt_succ_self n⟩ 1) :
    (leadingPrincipal A N).det = ∏ k ∈ Finset.range N, d k := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨c, hc_last, hcol⟩ := hcof N (Nat.lt_succ_self N)
    rw [det_succ_eq_mul_of_cofactorVec A N (d N) c hc_last hcol,
      ih (fun n hn ↦ hcof n (Nat.lt_succ_of_lt hn)), Finset.prod_range_succ, mul_comm]

/-- **Koutschan–Kauers–Zeilberger Cofactor-Vector Determinant Theorem.** -/
theorem det_eq_prod_of_cofactorVec [CommRing R] (A : ℕ → ℕ → R) (d : ℕ → R)
    (hcof : ∀ n : ℕ, ∃ c : Fin (n + 1) → R,
      c ⟨n, Nat.lt_succ_self n⟩ = 1 ∧
      (leadingPrincipal A (n + 1)) *ᵥ c = d n • Pi.single ⟨n, Nat.lt_succ_self n⟩ 1) :
    ∀ n : ℕ, (leadingPrincipal A n).det = ∏ k ∈ Finset.range n, d k :=
  fun n ↦ det_eq_prod_of_cofactorVec_upto A d n (fun k _ ↦ hcof k)

end CofactorInduction

end Matrix

/-! ### 3. Verified $q$-Binomial Certificates, $q$-Hankel Determinants, TSPP, and Sharpness -/

namespace QAnalogue

section VerifiedCertificates

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Order-1 recurrence operator $S(n + 1) - (1 + a q^n) S(n)$ for Cauchy–Euler $q$-binomial. -/
def qBinomEulerOp {R : Type*} [CommRing R] (a q : R) : LinearRecurrenceOp R 1 where
  coeff r n := if r = 0 then -(1 + a * q ^ n) else 1

/-- Definitional expansion of `QAnalogue.qBinomEulerOp`. -/
theorem qBinomEulerOp_def {R : Type*} [CommRing R] (a q : R) :
    qBinomEulerOp a q = ⟨fun r n ↦ if r = 0 then -(1 + a * q ^ n) else 1⟩ := by rfl

/-- Entrywise coefficient formula for `QAnalogue.qBinomEulerOp`. -/
@[simp, grind =]
theorem qBinomEulerOp_apply {R : Type*} [CommRing R] (a q : R) (r : Fin 2) (n : ℕ) :
    (qBinomEulerOp a q).coeff r n = if r = 0 then -(1 + a * q ^ n) else 1 := by rfl

/-- Creative-telescoping certificate for $F(n, k) = a^k q^{\binom{k}{2}} \binom{n}{k}_q$. -/
def qBinomEulerCert {R : Type*} [CommRing R] (a q : R) :
    CreativeTelescopingCert (qBinomEulerOp a q)
      (fun n k ↦ a ^ k * q ^ (k.choose 2) * qBinom q n k) (fun n ↦ n) 0 where
  companion n k :=
    if k = 0 then 0
    else -((a * q ^ n) * (a ^ (k - 1) * q ^ ((k - 1).choose 2) * qBinom q n (k - 1)))
  bound n := n + 1
  upper_le_bound n r := by omega
  vanishes_above m k hk := by simp [qBinom_eq_zero_of_lt q hk]
  telescope_eq n k hk := by
    rw [Fin.sum_univ_two]
    simp only [qBinomEulerOp_apply, Fin.val_zero, add_zero, Fin.val_one, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, one_mul]
    cases k with
    | zero =>
      simp only [pow_zero, qBinom_zero_right, mul_one, ↓reduceIte, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, Nat.add_sub_cancel, sub_zero]
      ring
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rcases le_or_gt j n with hjn | hnj
      · have hexp : (j + 1).choose 2 + (n - j) = j.choose 2 + n := by
          rw [choose_two_succ]; omega
        have hpow : q ^ ((j + 1).choose 2) * q ^ (n - j) = q ^ n * q ^ (j.choose 2) := by
          rw [← pow_add, hexp, add_comm, pow_add]
        rw [qBinom_succ_succ' q n j, mul_add,
          show a ^ (j + 1) * q ^ ((j + 1).choose 2) * (q ^ (n - j) * qBinom q n j) =
            a ^ (j + 1) * (q ^ ((j + 1).choose 2) * q ^ (n - j)) * qBinom q n j by ring,
          hpow, pow_succ']
        ring
      · simp [qBinom_eq_zero_of_lt q hnj, qBinom_eq_zero_of_lt q (Nat.lt_succ_of_lt hnj),
          qBinom_eq_zero_of_lt q (by omega : n + 1 < j + 1)]
  boundary_eq n := by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      sub_zero, Pi.zero_apply, qBinom_eq_zero_of_lt q (Nat.lt_succ_self n), mul_zero, neg_zero]

/-- **Finite Cauchy–Euler $q$-Binomial Theorem** certified via creative telescoping:
$\sum_{k = 0}^n a^k q^{\binom{k}{2}} \binom{n}{k}_q = (-a; q)_n$. -/
theorem qBinom_euler_prod {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), a ^ k * q ^ (k.choose 2) * qBinom q n k) =
      qPochhammer (-a) q n :=
  sum_eq_of_creativeTelescoping_and_base (qBinomEulerCert a q)
    (fun m ↦ by
      rw [(qBinomEulerOp a q).applyRecurrence_apply, Fin.sum_univ_two]
      simp only [qBinomEulerOp_apply, Fin.val_zero, add_zero, Fin.val_one, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, one_mul, qPochhammer_succ_right, Pi.zero_apply]
      ring)
    (fun _ ↦ by
      simp only [show (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) = 1 from rfl, qBinomEulerOp_apply,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, isRegular_one])
    (fun m hm ↦ by obtain rfl : m = 0 := Nat.lt_one_iff.mp hm; simp) n

/-- Polynomial specialization of `QAnalogue.qBinom_euler_prod` in $\mathbb{Z}[X]$. -/
theorem polyQBinom_euler_prod (a : Polynomial ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        a ^ k * (Polynomial.X : Polynomial ℤ) ^ (k.choose 2) * polyQBinom ℤ n k) =
      qPochhammer (-a) Polynomial.X n := by
  simpa only [polyQBinom_def] using qBinom_euler_prod a (Polynomial.X : Polynomial ℤ) n

/-- **Alternating $q$-Binomial Vanishing Identity**:
$\sum_{k = 0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q = \delta_{n, 0}$. -/
theorem qBinom_alternating_sum {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k) =
      if n = 0 then 1 else 0 := by
  rw [qBinom_euler_prod (-1) q n, neg_neg]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [qPochhammer_succ_left, one_mul, sub_self, zero_mul]

/-- Polynomial specialization of `QAnalogue.qBinom_alternating_sum` in $\mathbb{Z}[X]$. -/
theorem polyQBinom_alternating_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : Polynomial ℤ) ^ k * (Polynomial.X : Polynomial ℤ) ^ (k.choose 2) *
          polyQBinom ℤ n k) = if n = 0 then 1 else 0 := by
  simpa only [polyQBinom_def] using qBinom_alternating_sum (Polynomial.X : Polynomial ℤ) n

/-- Order-2 recurrence operator $S(n + 2) - 2 S(n + 1) + (1 - q^{n + 1}) S(n)$ for
$\sum_{k = 0}^n \binom{n}{k}_q$. -/
def qBinomSumOp {R : Type*} [CommRing R] (q : R) : LinearRecurrenceOp R 2 where
  coeff r n := if r = 0 then 1 - q ^ (n + 1) else if r = 1 then -2 else 1

/-- Definitional expansion of `QAnalogue.qBinomSumOp`. -/
theorem qBinomSumOp_def {R : Type*} [CommRing R] (q : R) :
    qBinomSumOp q = ⟨fun r n ↦ if r = 0 then 1 - q ^ (n + 1) else if r = 1 then -2 else 1⟩ := by
  rfl

/-- Entrywise coefficient formula for `QAnalogue.qBinomSumOp`. -/
@[simp, grind =]
theorem qBinomSumOp_apply {R : Type*} [CommRing R] (q : R) (r : Fin 3) (n : ℕ) :
    (qBinomSumOp q).coeff r n =
      if r = 0 then 1 - q ^ (n + 1) else if r = 1 then -2 else 1 := by rfl

private lemma one_sub_pow_mul_qBinom_succ {R : Type*} [CommRing R] (q : R) (n j : ℕ) :
    (1 - q ^ (n - j)) * qBinom q (n + 1) (j + 1) =
      (1 - q ^ (n + 1)) * qBinom q n (j + 1) := by
  rcases le_or_gt j n with hjn | hnj
  · have hq := congrArg (fun x ↦ (1 - q) * x) (qBinom_mul_qInt_sub q n (j + 1))
    rw [show n + 1 - (j + 1) = n - j by omega] at hq
    calc
      (1 - q ^ (n - j)) * qBinom q (n + 1) (j + 1)
        = (1 - q) * (qBinom q (n + 1) (j + 1) * qInt q (n - j)) := by
            rw [← one_sub_mul_qInt]; ring
      _ = (1 - q ^ (n + 1)) * qBinom q n (j + 1) := by
            rw [hq, ← mul_assoc, one_sub_mul_qInt]
  · rw [qBinom_eq_zero_of_lt q (by omega : n + 1 < j + 1),
      qBinom_eq_zero_of_lt q (Nat.lt_succ_of_lt hnj), mul_zero, mul_zero]

/-- Certified order-2 Zeilberger creative-telescoping certificate for the $q$-binomial sum
$\sum_{k = 0}^n \binom{n}{k}_q$. -/
def qBinomSumCert {R : Type*} [CommRing R] (q : R) :
    CreativeTelescopingCert (qBinomSumOp q) (fun n k ↦ qBinom q n k) (fun n ↦ n) 0 where
  companion n k :=
    if k = 0 then 0 else if k ≤ n + 2 then -(q ^ (n + 2 - k) * qBinom q (n + 1) (k - 1)) else 0
  bound n := n + 2
  upper_le_bound n r := by omega
  vanishes_above m k hk := qBinom_eq_zero_of_lt q hk
  telescope_eq n k hk := by
    rw [Fin.sum_univ_three]
    simp only [qBinomSumOp_apply, Fin.val_zero, add_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, one_mul]
    cases k with
    | zero =>
      simp only [qBinom_zero_right, mul_one, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega,
        show (1 : ℕ) ≤ n + 2 by omega, sub_zero]
      ring
    | succ j =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hjlt
      · simp only [qBinom_eq_zero_of_lt q (by omega : n < n + 2),
          qBinom_eq_zero_of_lt q (by omega : n + 1 < n + 2), qBinom_self, mul_zero, add_zero,
          zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show ¬ n + 3 ≤ n + 2 by omega, show n + 2 ≤ n + 2 from le_rfl, Nat.add_sub_cancel,
          Nat.sub_self, pow_zero, one_mul, sub_neg_eq_add]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show j + 1 ≤ n + 2 by omega, show j + 2 ≤ n + 2 by omega, Nat.add_sub_cancel,
          show n + 2 - (j + 2) = n - j by omega, show n + 2 - (j + 1) = n + 1 - j by omega]
        rw [qBinom_succ_succ' q (n + 1) j]
        have hab := one_sub_pow_mul_qBinom_succ q n j
        calc
          (1 - q ^ (n + 1)) * qBinom q n (j + 1) + -2 * qBinom q (n + 1) (j + 1) +
              (qBinom q (n + 1) (j + 1) + q ^ (n + 1 - j) * qBinom q (n + 1) j)
            = (1 - q ^ (n - j)) * qBinom q (n + 1) (j + 1) - qBinom q (n + 1) (j + 1) +
                q ^ (n + 1 - j) * qBinom q (n + 1) j := by rw [hab]; ring
          _ = -(q ^ (n - j) * qBinom q (n + 1) (j + 1)) -
                -(q ^ (n + 1 - j) * qBinom q (n + 1) j) := by ring
  boundary_eq n := by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      show ¬ n + 3 ≤ n + 2 by omega, sub_self, Pi.zero_apply]

/-- Certified order-2 recurrence $G_q(n + 2) - 2 G_q(n + 1) + (1 - q^{n + 1}) G_q(n) = 0$
for $G_q(n) = \sum_{k = 0}^n \binom{n}{k}_q$. -/
theorem qBinom_sum_recurrence {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (1 - q ^ (n + 1)) * (∑ k ∈ Finset.range (n + 1), qBinom q n k) +
      (-2 : R) * (∑ k ∈ Finset.range (n + 2), qBinom q (n + 1) k) +
      (∑ k ∈ Finset.range (n + 3), qBinom q (n + 2) k) = 0 := by
  have h := sum_satisfies_recurrence (qBinomSumCert q) n
  rw [(qBinomSumOp q).applyRecurrence_apply, Fin.sum_univ_three] at h
  simpa only [qBinomSumOp_apply, Fin.val_zero, add_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, one_mul, Pi.zero_apply] using h

/-- First-order difference operator $S(n + 1) - S(n)$ over `Polynomial ℤ`. -/
noncomputable def polyDiffOp : LinearRecurrenceOp (Polynomial ℤ) 1 where
  coeff r _ := if r = 0 then -1 else 1

/-- Definitional expansion of `QAnalogue.polyDiffOp`. -/
theorem polyDiffOp_def : polyDiffOp = ⟨fun r _ ↦ if r = 0 then -1 else 1⟩ := by rfl

/-- Entrywise coefficient formula for `QAnalogue.polyDiffOp`. -/
@[simp, grind =]
theorem polyDiffOp_apply (r : Fin 2) (n : ℕ) :
    polyDiffOp.coeff r n = if r = 0 then -1 else 1 := by rfl

private lemma isRegular_one_sub_X : IsRegular (1 - (Polynomial.X : Polynomial ℤ)) := by
  have hmon : ((Polynomial.X : Polynomial ℤ) - 1).Monic := by
    rw [← map_one (Polynomial.C : ℤ →+* Polynomial ℤ)]; exact Polynomial.monic_X_sub_C 1
  rw [show 1 - (Polynomial.X : Polynomial ℤ) = (-1) * ((Polynomial.X : Polynomial ℤ) - 1) by ring]
  exact isUnit_one.neg.isRegular.mul hmon.isRegular

/-- Certified cleared-denominator creative-telescoping certificate over `Polynomial ℤ` using
`QAnalogue.telescope_of_cleared_cert` with multiplier `1 - Polynomial.X`. -/
noncomputable def polyQIntWeightedCert :
    CreativeTelescopingCert polyDiffOp
      (fun n k ↦ (Polynomial.X : Polynomial ℤ) ^ k * polyQInt ℤ (n + 1 - k))
      (fun n ↦ n) (fun n ↦ (((n : ℤ) + 2 : ℤ) : Polynomial ℤ) * Polynomial.X ^ (n + 1)) where
  companion n k := (k : Polynomial ℤ) * Polynomial.X ^ (n + 1)
  bound n := n + 1
  upper_le_bound n r := by omega
  vanishes_above m k hk := by rw [show m + 1 - k = 0 by omega, polyQInt_zero, mul_zero]
  telescope_eq := by
    refine telescope_of_cleared_cert (L := polyDiffOp)
      (summand := fun n k ↦ (Polynomial.X : Polynomial ℤ) ^ k * polyQInt ℤ (n + 1 - k))
      (companion := fun n k ↦ (k : Polynomial ℤ) * Polynomial.X ^ (n + 1))
      (B := fun n ↦ n + 1) (fun _ _ ↦ 1 - (Polynomial.X : Polynomial ℤ))
      (fun _ _ _ ↦ isRegular_one_sub_X) (fun n k hk ↦ ?_)
    rw [Fin.sum_univ_two]
    simp only [polyDiffOp_apply, Fin.val_zero, add_zero, Fin.val_one, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, one_mul]
    have hmul : (1 - (Polynomial.X : Polynomial ℤ)) * polyQInt ℤ (n + 2 - k) -
        (1 - (Polynomial.X : Polynomial ℤ)) * polyQInt ℤ (n + 1 - k) =
        Polynomial.X ^ (n + 1 - k) - Polynomial.X ^ (n + 2 - k) := by
      simp only [polyQInt_def, one_sub_mul_qInt]; ring
    calc
      -1 * ((1 - (Polynomial.X : Polynomial ℤ)) * (Polynomial.X ^ k * polyQInt ℤ (n + 1 - k))) +
          (1 - (Polynomial.X : Polynomial ℤ)) * (Polynomial.X ^ k * polyQInt ℤ (n + 2 - k))
        = Polynomial.X ^ k * ((1 - (Polynomial.X : Polynomial ℤ)) * polyQInt ℤ (n + 2 - k) -
            (1 - (Polynomial.X : Polynomial ℤ)) * polyQInt ℤ (n + 1 - k)) := by ring
      _ = Polynomial.X ^ (k + (n + 1 - k)) - Polynomial.X ^ (k + (n + 2 - k)) := by
            rw [hmul, mul_sub, ← pow_add, ← pow_add]
      _ = Polynomial.X ^ (n + 1) - Polynomial.X ^ (n + 2) := by
            rw [show k + (n + 1 - k) = n + 1 by omega, show k + (n + 2 - k) = n + 2 by omega]
      _ = (1 - Polynomial.X) * (((k + 1 : ℕ) : Polynomial ℤ) * Polynomial.X ^ (n + 1)) -
            (1 - Polynomial.X) * ((k : Polynomial ℤ) * Polynomial.X ^ (n + 1)) := by
            push_cast; ring
  boundary_eq n := by push_cast; ring

/-- Certified polynomial identity $\sum_{k = 0}^n X^k [n + 1 - k]_X = \sum_{k = 0}^n (k + 1) X^k$
in $\mathbb{Z}[X]$. -/
theorem polyQInt_weighted_sum_eq (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℤ) ^ k * polyQInt ℤ (n + 1 - k)) =
      ∑ k ∈ Finset.range (n + 1), (((k : ℤ) + 1 : ℤ) : Polynomial ℤ) * Polynomial.X ^ k := by
  refine sum_eq_of_creativeTelescoping_and_base polyQIntWeightedCert
    (T := fun m ↦
      ∑ k ∈ Finset.range (m + 1), (((k : ℤ) + 1 : ℤ) : Polynomial ℤ) * Polynomial.X ^ k)
    (fun m ↦ by
      rw [polyDiffOp.applyRecurrence_apply, Fin.sum_univ_two]
      simp only [polyDiffOp_apply, Fin.val_zero, add_zero, Fin.val_one, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, one_mul]
      rw [Finset.sum_range_succ _ (m + 1)]; push_cast; ring)
    (fun _ ↦ by
      simp only [show (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) = 1 from rfl, polyDiffOp_apply,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, isRegular_one])
    (fun m hm ↦ by obtain rfl : m = 0 := Nat.lt_one_iff.mp hm; simp) n

end VerifiedCertificates

end QAnalogue

/-! ### 4. $q$-Chu–Vandermonde and $q$-Pascal Hankel Determinants via Cofactor Vectors -/

namespace QAnalogue

section QChuVandermonde

private lemma polyQBinom_mul_polyQBinom_add (n r t : ℕ) :
    polyQBinom ℤ n (r + t) * polyQBinom ℤ (r + t) r =
      polyQBinom ℤ n r * polyQBinom ℤ (n - r) t := by
  rcases le_or_gt (r + t) n with hrtn | hgt
  · let D : Polynomial ℤ :=
      polyQFactorial ℤ r * polyQFactorial ℤ t * polyQFactorial ℤ (n - (r + t))
    have hD : IsRegular D :=
      ((isRegular_polyQFactorial ℤ r).mul (isRegular_polyQFactorial ℤ t)).mul
        (isRegular_polyQFactorial ℤ (n - (r + t)))
    refine hD.right ?_
    have h1 := qBinom_mul_qFactorial (Polynomial.X : Polynomial ℤ) hrtn
    have h2 := qBinom_mul_qFactorial (Polynomial.X : Polynomial ℤ) (Nat.le_add_right r t)
    have h3 := qBinom_mul_qFactorial (Polynomial.X : Polynomial ℤ) (by omega : r ≤ n)
    have h4 := qBinom_mul_qFactorial (Polynomial.X : Polynomial ℤ) (by omega : t ≤ n - r)
    simp only [← polyQBinom_def, ← polyQFactorial_def] at h1 h2 h3 h4
    rw [show r + t - r = t by omega] at h2
    rw [show n - r - t = n - (r + t) by omega] at h4
    calc
      polyQBinom ℤ n (r + t) * polyQBinom ℤ (r + t) r * D
        = polyQBinom ℤ n (r + t) *
            (polyQBinom ℤ (r + t) r * (polyQFactorial ℤ r * polyQFactorial ℤ t)) *
            polyQFactorial ℤ (n - (r + t)) := by dsimp [D]; ring
      _ = polyQFactorial ℤ n := by rw [h2, mul_assoc, h1]
      _ = polyQBinom ℤ n r * polyQBinom ℤ (n - r) t * D := by
            rw [← h3, ← h4]; dsimp [D]; ring
  · rcases le_or_gt r n with hrn | hnr
    · simp [polyQBinom_def, qBinom_eq_zero_of_lt _ hgt,
        qBinom_eq_zero_of_lt _ (by omega : n - r < t)]
    · simp [polyQBinom_def, qBinom_eq_zero_of_lt _ (by omega : n < r + t),
        qBinom_eq_zero_of_lt _ hnr]

/-- **$q$-Trinomial Binomial-Product Identity** (unconditional across all `n r t : ℕ`):
$\binom{n}{r + t}_q \binom{r + t}{r}_q = \binom{n}{r}_q \binom{n - r}{t}_q$. -/
theorem qBinom_mul_qBinom_add_uncond {R : Type*} [CommRing R] (q : R) (n r t : ℕ) :
    qBinom q n (r + t) * qBinom q (r + t) r = qBinom q n r * qBinom q (n - r) t := by
  have h := congrArg (Polynomial.aeval q) (polyQBinom_mul_polyQBinom_add n r t)
  simpa only [map_mul, aeval_polyQBinom] using h

/-- **$q$-Chu–Vandermonde Identity**:
$\binom{a + b}{c}_q = \sum_{r = 0}^c q^{(a - r)(c - r)} \binom{a}{r}_q \binom{b}{c - r}_q$. -/
theorem qBinom_chuVandermonde {R : Type*} [CommSemiring R] (q : R) (a b c : ℕ) :
    qBinom q (a + b) c =
      ∑ r ∈ Finset.range (c + 1),
        q ^ ((a - r) * (c - r)) * qBinom q a r * qBinom q b (c - r) := by
  induction a generalizing b c with
  | zero =>
    rw [zero_add, Finset.sum_eq_single (0 : ℕ)]
    · simp
    · intro r _ hne; obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne; simp
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos c)) hnot
  | succ a ih =>
    cases c with
    | zero => simp
    | succ c =>
      rw [Nat.add_right_comm, qBinom_succ_succ, ih b (c + 1), ih b c, Finset.mul_sum,
        Finset.sum_range_succ' _ (c + 1)]
      symm
      rw [Finset.sum_range_succ' _ (c + 1)]
      simp only [Nat.sub_zero, qBinom_zero_right, mul_one, Nat.succ_sub_succ_eq_sub]
      have h0 : q ^ (c + 1) * (q ^ (a * (c + 1)) * qBinom q b (c + 1)) =
          q ^ ((a + 1) * (c + 1)) * qBinom q b (c + 1) := by
        rw [← mul_assoc, ← pow_add, show c + 1 + a * (c + 1) = (a + 1) * (c + 1) by ring]
      have hsplit :
          (∑ s ∈ Finset.range (c + 1),
              q ^ ((a - s) * (c - s)) * qBinom q (a + 1) (s + 1) * qBinom q b (c - s)) =
            (∑ s ∈ Finset.range (c + 1),
                q ^ (c + 1) * (q ^ ((a - (s + 1)) * (c - s)) *
                  qBinom q a (s + 1) * qBinom q b (c - s))) +
              ∑ s ∈ Finset.range (c + 1),
                q ^ ((a - s) * (c - s)) * qBinom q a s * qBinom q b (c - s) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsc : s ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [qBinom_succ_succ]
        rcases le_or_gt (s + 1) a with hsa | has
        · obtain ⟨u, _⟩ := Nat.exists_eq_add_of_le hsa
          have has1 : a - (s + 1) = u := by omega
          have has0 : a - s = u + 1 := by omega
          have hexp : c + 1 + u * (c - s) = (u + 1) * (c - s) + (s + 1) := by zify [hsc]; ring
          rw [has1, has0, mul_add, add_mul, ← mul_assoc _ (q ^ (s + 1)), ← pow_add, ← hexp,
            pow_add]
          ring
        · simp [qBinom_eq_zero_of_lt q has]
      rw [hsplit, ← h0]; ring

/-- Symmetric $q$-Chu–Vandermonde factorization:
$\binom{i + j}{i}_q = \sum_{r = 0}^i q^{r^2} \binom{i}{r}_q \binom{j}{r}_q$. -/
theorem qBinom_add_self_eq_sum {R : Type*} [CommSemiring R] (q : R) (i j : ℕ) :
    qBinom q (i + j) i =
      ∑ r ∈ Finset.range (i + 1), q ^ (r * r) * qBinom q i r * qBinom q j r := by
  rw [qBinom_chuVandermonde]
  refine Finset.sum_bij (fun r _ ↦ i - r)
    (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
    (fun r₁ hr₁ r₂ hr₂ h ↦ by
      have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega)
    (fun r hr ↦ ⟨i - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
      by have := Finset.mem_range.mp hr; omega⟩)
    fun r hr ↦ by rw [qBinom_sub_self q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]

end QChuVandermonde

end QAnalogue

namespace Matrix

section QBinomHankel

/-- Infinite $q$-Pascal Hankel matrix kernel $A_q(i, j) = \binom{i + j}{i}_q$. -/
def qBinomHankelKernel {R : Type*} [CommRing R] (q : R) (i j : ℕ) : R :=
  QAnalogue.qBinom q (i + j) i

/-- Definitional expansion of `Matrix.qBinomHankelKernel`. -/
theorem qBinomHankelKernel_def {R : Type*} [CommRing R] (q : R) :
    qBinomHankelKernel q = fun i j ↦ QAnalogue.qBinom q (i + j) i := by rfl

/-- Entrywise evaluation of `Matrix.qBinomHankelKernel`. -/
@[simp, grind =]
theorem qBinomHankelKernel_apply {R : Type*} [CommRing R] (q : R) (i j : ℕ) :
    qBinomHankelKernel q i j = QAnalogue.qBinom q (i + j) i := by rfl

private lemma qBinomHankel_cofactorVec_mulVec {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    let c : Fin (n + 1) → R := fun j ↦
      (-1 : R) ^ (n - j.1) * q ^ ((n - j.1).choose 2) * QAnalogue.qBinom q n j.1
    (leadingPrincipal (qBinomHankelKernel q) (n + 1)) *ᵥ c =
      q ^ (n * n) • Pi.single ⟨n, Nat.lt_succ_self n⟩ 1 := by
  intro c; ext i
  simp only [mulVec, dotProduct, leadingPrincipal_apply, qBinomHankelKernel_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  have hrange :
      (∑ j : Fin (n + 1),
          QAnalogue.qBinom q (i.1 + j.1) i.1 *
            ((-1 : R) ^ (n - j.1) * q ^ ((n - j.1).choose 2) * QAnalogue.qBinom q n j.1)) =
        ∑ r ∈ Finset.range (i.1 + 1),
          q ^ (r * r) * QAnalogue.qBinom q i.1 r * QAnalogue.qBinom q n r *
            (∑ j ∈ Finset.range (n + 1),
              if r ≤ j then
                (-1 : R) ^ (n - j) * q ^ ((n - j).choose 2) * QAnalogue.qBinom q (n - r) (j - r)
              else 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ QAnalogue.qBinom q (i.1 + j) i.1 *
      ((-1 : R) ^ (n - j) * q ^ ((n - j).choose 2) * QAnalogue.qBinom q n j))]
    calc
      ∑ j ∈ Finset.range (n + 1),
          QAnalogue.qBinom q (i.1 + j) i.1 *
            ((-1 : R) ^ (n - j) * q ^ ((n - j).choose 2) * QAnalogue.qBinom q n j)
        = ∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (i.1 + 1),
            q ^ (r * r) * QAnalogue.qBinom q i.1 r *
              ((-1 : R) ^ (n - j) * q ^ ((n - j).choose 2) *
                (QAnalogue.qBinom q n j * QAnalogue.qBinom q j r)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [QAnalogue.qBinom_add_self_eq_sum q i.1 j, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ r ∈ Finset.range (i.1 + 1), ∑ j ∈ Finset.range (n + 1),
            q ^ (r * r) * QAnalogue.qBinom q i.1 r *
              ((-1 : R) ^ (n - j) * q ^ ((n - j).choose 2) *
                (QAnalogue.qBinom q n j * QAnalogue.qBinom q j r)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun r _ ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hrj
          · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrj
            rw [show r + t - r = t by omega, QAnalogue.qBinom_mul_qBinom_add_uncond q n r t]; ring
          · rw [QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_of_not_ge hrj)]; ring
  have hinner : ∀ r ∈ Finset.range (i.1 + 1),
      (∑ j ∈ Finset.range (n + 1),
          if r ≤ j then
            (-1 : R) ^ (n - j) * q ^ ((n - j).choose 2) * QAnalogue.qBinom q (n - r) (j - r)
          else 0) = if n - r = 0 then 1 else 0 := fun r hr ↦ by
    have hrn : r ≤ n := by have := Finset.mem_range.mp hr; have := i.2; omega
    have hsplit :
        (∑ j ∈ Finset.range (n + 1),
            if r ≤ j then
              (-1 : R) ^ (n - j) * q ^ ((n - j).choose 2) * QAnalogue.qBinom q (n - r) (j - r)
            else 0) =
          ∑ u ∈ Finset.range (n - r + 1),
            (-1 : R) ^ u * q ^ (u.choose 2) * QAnalogue.qBinom q (n - r) u :=
      Finset.sum_bij_ne_zero (fun j _ _ ↦ n - j)
        (fun j hj hne ↦ Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hj
          have : r ≤ j := by by_contra h; simp [h] at hne
          omega))
        (fun j₁ hj₁ _ j₂ hj₂ _ _ ↦ by
          have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
        (fun u hu hne ↦ by
          have hule := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
          refine ⟨n - u, Finset.mem_range.mpr (by omega), ?_, by omega⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : r ≤ n - u) h),
            show n - (n - u) = u by omega, show n - u - r = (n - r) - u by omega,
            QAnalogue.qBinom_sub_self q hule]
          exact hne)
        (fun j hj hne ↦ by
          have := Finset.mem_range.mp hj
          have hrj : r ≤ j := by by_contra h; simp [h] at hne
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrj h),
            show j - r = (n - r) - (n - j) by omega, QAnalogue.qBinom_sub_self q (by omega)])
    rw [hsplit, QAnalogue.qBinom_alternating_sum]
  rw [hrange, Finset.sum_congr rfl fun r hr ↦ by rw [hinner r hr]]
  by_cases hin : i = ⟨n, Nat.lt_succ_self n⟩
  · subst hin
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    refine (Finset.sum_eq_single n (fun r hr hne ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot)).trans (by simp)
    simp [show n - r ≠ 0 by have := Finset.mem_range.mp hr; omega]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hin), mul_zero]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have : i.1 < n := by have := i.2; have : i.1 ≠ n := fun h ↦ hin (Fin.ext h); omega
    simp [show n - r ≠ 0 by have := Finset.mem_range.mp hr; omega]

/-- **$q$-Pascal Hankel Determinant Formula** via `Matrix.det_eq_prod_of_cofactorVec`:
$\det\bigl(\binom{i + j}{i}_q\bigr)_{0 \le i, j < n} = \prod_{k = 0}^{n - 1} q^{k^2}$. -/
theorem det_leadingPrincipal_qBinomHankel {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (leadingPrincipal (qBinomHankelKernel q) n).det = ∏ k ∈ Finset.range n, q ^ (k * k) :=
  det_eq_prod_of_cofactorVec (qBinomHankelKernel q) (fun k ↦ q ^ (k * k))
    (fun m ↦ ⟨fun j ↦ (-1 : R) ^ (m - j.1) * q ^ ((m - j.1).choose 2) * QAnalogue.qBinom q m j.1,
      by simp, qBinomHankel_cofactorVec_mulVec q m⟩) n

/-- **Verified $3 \times 3$ Andrews-Type Polynomial Determinant Witness**: over $\mathbb{Z}[X]$,
the $3 \times 3$ $q$-Pascal Hankel matrix has determinant $X^5$. -/
theorem det_leadingPrincipal_polyQBinomHankel_three :
    (leadingPrincipal (qBinomHankelKernel (Polynomial.X : Polynomial ℤ)) 3).det =
      (Polynomial.X : Polynomial ℤ) ^ 5 := by
  rw [det_leadingPrincipal_qBinomHankel, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one]
  ring

/-- **Verified $3 \times 3$ Dodgson Condensation Witness**: the Dodgson condensation of the
$3 \times 3$ $q$-Pascal Hankel matrix over $\mathbb{Z}[X]$ has determinant $(1 + X) X^5$. -/
theorem det_dodgsonCondensation_polyQBinomHankel_three :
    (dodgsonCondensation
      (leadingPrincipal (qBinomHankelKernel (Polynomial.X : Polynomial ℤ)) 3)).det =
      (1 + Polynomial.X) * (Polynomial.X : Polynomial ℤ) ^ 5 := by
  rw [det_dodgsonCondensation_fin_three, det_leadingPrincipal_polyQBinomHankel_three,
    leadingPrincipal_apply, qBinomHankelKernel_apply]
  have h11 : QAnalogue.qBinom (Polynomial.X : Polynomial ℤ) 2 1 = 1 + Polynomial.X := by
    rw [QAnalogue.qBinom_one_right, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
  simp only [Fin.val_one, h11]

end QBinomHankel

end Matrix

/-! ### 5. TSPP Recurrence Compatibility with `qTSPP_base_zero`..`two` -/

namespace MultidimYoungDiagram

open PaperLib.MultidimYoungDiagram

section TSPPRecurrence

/-- Orbit-counting generating polynomial
$\sum_{D \in \mathcal{T}_3(n)} X^{\mathrm{orb}(D)} \in \mathbb{Z}[X]$. -/
noncomputable def tsppOrbitPoly (n : ℕ) : Polynomial ℤ :=
  ∑ D : {D : BoxMultidimDiagram 3 n // D.1.IsTotallySymmetric},
    (Polynomial.X : Polynomial ℤ) ^ D.1.1.orbitCount

/-- Definitional expansion of `MultidimYoungDiagram.tsppOrbitPoly`. -/
theorem tsppOrbitPoly_def (n : ℕ) :
    tsppOrbitPoly n =
      ∑ D : {D : BoxMultidimDiagram 3 n // D.1.IsTotallySymmetric},
        (Polynomial.X : Polynomial ℤ) ^ D.1.1.orbitCount := by rfl

/-- Denominator $q$-integer product $\prod_{(i,j,k) \in \Delta(n)} [i + j + k - 2]_X$. -/
noncomputable def tsppDenom (n : ℕ) : Polynomial ℤ :=
  ∏ t ∈ tsppTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)

/-- Definitional expansion of `MultidimYoungDiagram.tsppDenom`. -/
theorem tsppDenom_def (n : ℕ) :
    tsppDenom n =
      ∏ t ∈ tsppTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2) := by rfl

/-- Numerator $q$-integer product $\prod_{(i,j,k) \in \Delta(n)} [i + j + k - 1]_X$. -/
noncomputable def tsppNumer (n : ℕ) : Polynomial ℤ :=
  ∏ t ∈ tsppTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1)

/-- Definitional expansion of `MultidimYoungDiagram.tsppNumer`. -/
theorem tsppNumer_def (n : ℕ) :
    tsppNumer n =
      ∏ t ∈ tsppTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1) := by rfl

/-- New boundary layer
$\Delta(n + 1) \setminus \Delta(n) = \{(i, j, n + 1) \mid 1 \le i \le j \le n + 1\}$. -/
def tsppLayerTriples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (tsppTriples (n + 1)).filter fun t ↦ t.2.2 = n + 1

/-- Definitional expansion of `MultidimYoungDiagram.tsppLayerTriples`. -/
theorem tsppLayerTriples_def (n : ℕ) :
    tsppLayerTriples n = (tsppTriples (n + 1)).filter fun t ↦ t.2.2 = n + 1 := by rfl

/-- Membership characterization for `MultidimYoungDiagram.tsppLayerTriples`. -/
@[simp, grind =]
theorem mem_tsppLayerTriples {n : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ tsppLayerTriples n ↔ 1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 = n + 1 := by
  simp only [tsppLayerTriples, Finset.mem_filter, mem_tsppTriples]; omega

/-- Disjoint decomposition $\Delta(n + 1) = \Delta(n) \sqcup \mathrm{tsppLayerTriples}(n)$. -/
theorem tsppTriples_succ_disjointUnion (n : ℕ) :
    tsppTriples (n + 1) = tsppTriples n ∪ tsppLayerTriples n ∧
      Disjoint (tsppTriples n) (tsppLayerTriples n) :=
  ⟨by ext t; simp only [Finset.mem_union, mem_tsppTriples, mem_tsppLayerTriples]; omega,
   Finset.disjoint_left.mpr fun t ht hlt ↦ by
     rw [mem_tsppTriples] at ht; rw [mem_tsppLayerTriples] at hlt; omega⟩

private lemma isRegular_prod_polyQInt_sub_two (S : Finset (ℕ × ℕ × ℕ)) {n : ℕ}
    (hS : S ⊆ tsppTriples n) :
    IsRegular (∏ t ∈ S, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) := by
  induction S using Finset.induction_on with
  | empty => simp [isRegular_one]
  | insert t S hnot ih =>
    rw [Finset.prod_insert hnot]
    exact (QAnalogue.isRegular_polyQInt ℤ
      (one_le_sum_sub_two_of_mem_tsppTriples (hS (Finset.mem_insert_self t S)))).mul
      (ih (Finset.Subset.trans (Finset.subset_insert t S) hS))

/-- Regularity of `MultidimYoungDiagram.tsppDenom n` in $\mathbb{Z}[X]$ for every `n : ℕ`. -/
theorem isRegular_tsppDenom (n : ℕ) : IsRegular (tsppDenom n) :=
  isRegular_prod_polyQInt_sub_two (tsppTriples n) Finset.Subset.rfl

/-- Order-1 linear recurrence operator encoding the single-step $q$-TSPP ratio:
$D_{\mathrm{layer}}(n) S(n + 1) - N_{\mathrm{layer}}(n) S(n) = 0$. -/
noncomputable def tsppRecurrenceOp : QAnalogue.LinearRecurrenceOp (Polynomial ℤ) 1 where
  coeff r n :=
    if r = 0 then -(∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1))
    else ∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)

/-- Definitional expansion of `MultidimYoungDiagram.tsppRecurrenceOp`. -/
theorem tsppRecurrenceOp_def :
    tsppRecurrenceOp =
      ⟨fun r n ↦
        if r = 0 then -(∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1))
        else ∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)⟩ := by
  rfl

/-- Entrywise coefficient formula for `MultidimYoungDiagram.tsppRecurrenceOp`. -/
@[simp, grind =]
theorem tsppRecurrenceOp_apply (r : Fin 2) (n : ℕ) :
    tsppRecurrenceOp.coeff r n =
      if r = 0 then -(∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1))
      else ∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2) := by rfl

/-- Regularity of the leading coefficient of `MultidimYoungDiagram.tsppRecurrenceOp`. -/
theorem isRegular_tsppRecurrenceOp_leading (n : ℕ) :
    IsRegular (tsppRecurrenceOp.coeff ⟨1, Nat.lt_succ_self 1⟩ n) := by
  simp only [show (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) = 1 from rfl, tsppRecurrenceOp_apply,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  exact isRegular_prod_polyQInt_sub_two (tsppLayerTriples n) (Finset.filter_subset _ _)

private lemma tsppDenom_succ (n : ℕ) :
    tsppDenom (n + 1) =
      tsppDenom n * ∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2) := by
  obtain ⟨hun, hdisj⟩ := tsppTriples_succ_disjointUnion n
  simp only [tsppDenom_def, hun, Finset.prod_union hdisj]

private lemma tsppNumer_succ (n : ℕ) :
    tsppNumer (n + 1) =
      tsppNumer n * ∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1) := by
  obtain ⟨hun, hdisj⟩ := tsppTriples_succ_disjointUnion n
  simp only [tsppNumer_def, hun, Finset.prod_union hdisj]

private lemma tspp_step_eq_zero_of_pair (S : ℕ → Polynomial ℤ) {n : ℕ}
    (hn : S n * tsppDenom n = tsppNumer n)
    (hn1 : S (n + 1) * tsppDenom (n + 1) = tsppNumer (n + 1)) :
    tsppRecurrenceOp.applyRecurrence S n = 0 := by
  refine (isRegular_tsppDenom n).left ?_
  rw [tsppRecurrenceOp.applyRecurrence_apply, Fin.sum_univ_two]
  simp only [tsppRecurrenceOp_apply, Fin.val_zero, add_zero, Fin.val_one, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide]
  rw [tsppDenom_succ, tsppNumer_succ] at hn1
  calc
    tsppDenom n *
        (-(∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1)) * S n +
          (∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) *
            S (n + 1))
      = S (n + 1) *
          (tsppDenom n * ∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) -
        (S n * tsppDenom n) *
          ∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1) := by ring
    _ = tsppDenom n * 0 := by rw [hn1, hn, sub_self, mul_zero]

/-- **TSPP Recurrence Equivalence Theorem**: any `S : ℕ → Polynomial ℤ` satisfies
`S n * tsppDenom n = tsppNumer n` for all `n` iff `S 0 = 1` and
`∀ n, tsppRecurrenceOp.applyRecurrence S n = 0`. -/
theorem tspp_identity_of_tsppRecurrenceOp (S : ℕ → Polynomial ℤ) :
    (∀ n, S n * tsppDenom n = tsppNumer n) ↔
      S 0 = 1 ∧ ∀ n, tsppRecurrenceOp.applyRecurrence S n = 0 := by
  refine ⟨fun hS ↦ ⟨by simpa [tsppDenom_def, tsppNumer_def] using hS 0,
    fun n ↦ tspp_step_eq_zero_of_pair S (hS n) (hS (n + 1))⟩, fun ⟨h0, hrec⟩ n ↦ ?_⟩
  induction n with
  | zero => simpa [tsppDenom_def, tsppNumer_def] using h0
  | succ n ih =>
    have hn := hrec n
    rw [tsppRecurrenceOp.applyRecurrence_apply, Fin.sum_univ_two] at hn
    simp only [tsppRecurrenceOp_apply, Fin.val_zero, add_zero, Fin.val_one, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide] at hn
    have hbal :
        (∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) * S (n + 1) =
          (∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1)) * S n :=
      sub_eq_zero.mp (by rw [← hn]; ring)
    rw [tsppDenom_succ, tsppNumer_succ,
      show S (n + 1) *
          (tsppDenom n * ∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) =
        tsppDenom n * ((∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) *
          S (n + 1)) by ring,
      hbal, show tsppDenom n *
          ((∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1)) * S n) =
        (S n * tsppDenom n) *
          ∏ t ∈ tsppLayerTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1) by ring, ih]

/-- Base-case compatibility at $n = 0$ from `qTSPP_base_zero` and `qTSPP_base_one`. -/
theorem tsppRecurrenceOp_orbitPoly_zero :
    tsppRecurrenceOp.applyRecurrence tsppOrbitPoly 0 = 0 :=
  tspp_step_eq_zero_of_pair tsppOrbitPoly qTSPP_base_zero qTSPP_base_one

/-- Base-case compatibility at $n = 1$ from `qTSPP_base_one` and `qTSPP_base_two`. -/
theorem tsppRecurrenceOp_orbitPoly_one :
    tsppRecurrenceOp.applyRecurrence tsppOrbitPoly 1 = 0 :=
  tspp_step_eq_zero_of_pair tsppOrbitPoly qTSPP_base_one qTSPP_base_two

/-- Evaluating `MultidimYoungDiagram.tsppOrbitPoly n` at $X = 1$ yields the TSPP count $T_3(n)$. -/
theorem tsppOrbitPoly_eval_one (n : ℕ) :
    (tsppOrbitPoly n).eval 1 =
      (Fintype.card {D : BoxMultidimDiagram 3 n // D.1.IsTotallySymmetric} : ℤ) := by
  rw [tsppOrbitPoly_def, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Evaluating `MultidimYoungDiagram.tsppDenom n` at $X = 1$ yields the Stembridge denominator. -/
theorem tsppDenom_eval_one (n : ℕ) :
    (tsppDenom n).eval 1 = (∏ t ∈ tsppTriples n, (t.1 + t.2.1 + t.2.2 - 2 : ℕ) : ℤ) := by
  simp [tsppDenom_def, Polynomial.eval_prod]

/-- Evaluating `MultidimYoungDiagram.tsppNumer n` at $X = 1$ yields the Stembridge numerator. -/
theorem tsppNumer_eval_one (n : ℕ) :
    (tsppNumer n).eval 1 = (∏ t ∈ tsppTriples n, (t.1 + t.2.1 + t.2.2 - 1 : ℕ) : ℤ) := by
  simp [tsppNumer_def, Polynomial.eval_prod]

/-- Evaluating `tsppOrbitPoly 2 * tsppDenom 2 = tsppNumer 2` at $X = 1$ recovers the $n = 2$
Stembridge product identity (`MultidimYoungDiagram.stembridge_base_two`). -/
theorem tsppOrbitPoly_eval_one_two :
    (tsppOrbitPoly 2).eval 1 * (tsppDenom 2).eval 1 = (tsppNumer 2).eval 1 := by
  rw [tsppOrbitPoly_eval_one, tsppDenom_eval_one, tsppNumer_eval_one]
  exact_mod_cast stembridge_base_two

end TSPPRecurrence

end MultidimYoungDiagram

/-! ### 6. Hypothesis-Sharpness Counterexamples for Recurrence Uniqueness -/

namespace QAnalogue

section Sharpness

/-- **Sharpness of leading-coefficient regularity**: over `ZMod 6`, $2 S(n + 1) = 0$ admits two
solutions agreeing at $n = 0$ yet differing at $n = 1$. -/
theorem not_eq_of_linearRecurrence_of_not_isRegular_zmod6 :
    ∃ (L : LinearRecurrenceOp (ZMod 6) 1) (S T : ℕ → ZMod 6),
      (∀ n, L.applyRecurrence S n = L.applyRecurrence T n) ∧ (∀ n < 1, S n = T n) ∧
      ¬ IsRegular (L.coeff ⟨1, Nat.lt_succ_self 1⟩ 0) ∧ S 1 ≠ T 1 := by
  let L : LinearRecurrenceOp (ZMod 6) 1 := ⟨fun r _ ↦ if r = 0 then 0 else 2⟩
  let S : ℕ → ZMod 6 := fun _ ↦ 0
  let T : ℕ → ZMod 6 := fun n ↦ if n = 0 then 0 else 3
  refine ⟨L, S, T, fun n ↦ ?_, fun n hn ↦ ?_, fun hreg ↦ ?_, by decide⟩
  · rw [L.applyRecurrence_apply, L.applyRecurrence_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [L, S, T, Fin.val_zero, add_zero, Fin.val_one, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, mul_zero]
    cases n with
    | zero => decide
    | succ k => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; decide
  · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn; simp [S, T]
  · have h30 : (3 : ZMod 6) = 0 := hreg.left (by decide : (2 : ZMod 6) * 3 = (2 : ZMod 6) * 0)
    exact absurd h30 (by decide)

/-- **Sharpness of the full initial-segment hypothesis**: for $S(n + 2) - S(n + 1) = 0$ over
$\mathbb{Z}$, matching only at $n = 0$ (dropping $n = 1$) allows distinct solutions. -/
theorem not_eq_of_linearRecurrence_of_missing_base :
    ∃ (L : LinearRecurrenceOp ℤ 2) (S T : ℕ → ℤ),
      (∀ n, L.applyRecurrence S n = L.applyRecurrence T n) ∧
      (∀ n, IsRegular (L.coeff ⟨2, Nat.lt_succ_self 2⟩ n)) ∧ S 0 = T 0 ∧ S 1 ≠ T 1 := by
  let L : LinearRecurrenceOp ℤ 2 := ⟨fun r _ ↦ if r = 2 then 1 else if r = 1 then -1 else 0⟩
  let T : ℕ → ℤ := fun n ↦ if n = 0 then 0 else 1
  refine ⟨L, 0, T, fun n ↦ ?_, fun _ ↦ by simp [L, isRegular_one], by simp [T], by simp [T]⟩
  rw [L.applyRecurrence_zero, L.applyRecurrence_apply, Fin.sum_univ_three]
  simp only [L, T, Fin.val_zero, add_zero, Fin.val_one, Fin.val_two,
    show (0 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 1 by decide,
    show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, one_mul, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, OfNat.ofNat_ne_zero]
  ring

end Sharpness

end QAnalogue
