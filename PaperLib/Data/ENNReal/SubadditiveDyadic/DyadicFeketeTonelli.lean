module

public import PaperLib.Analysis.Subadditive.DeBruijnErdos
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import PaperLib.Data.EReal.ENNReal
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.OrderClosed

/-!
# Dyadic Truncation, Tonelli Rearrangements, Fekete Limits, and Unit Gauges in `ℝ≥0∞`

This module develops four core tools for extended nonnegative real analysis (`ℝ≥0∞`) under
standard Lean axioms:

1. **Sombrero / dyadic finite-range step truncation** (`ennrealDyadicTrunc` and
   `ennrealDyadicSimpleFunc`): finite-range monotone dyadic approximations
   `x ↦ min (2 ^ n) (⌊2 ^ n * x⌋ / 2 ^ n)` (sending `⊤ ↦ 2 ^ n`), explicit error bounds,
   the supremum identity `⨆ n, ennrealDyadicTrunc n x = x`, convergence to `𝓝 x`, and agreement
   in supremum and Lebesgue integral with `MeasureTheory.SimpleFunc.eapprox`.
2. **Unconditional Tonelli and Cauchy-diagonal `tsum` rearrangements**
   (`ennrealDoubleTsum_diagonal_tonelli`, `ennrealDoubleTsum_comm`, `ennrealDoubleTsum_prod`,
   `ennrealTsum_sigma`, `ennrealTsum_fiberwise`, `ennrealTsum_mul_tsum_cauchy`): order-free
   rearrangement identities for `ℝ≥0∞`-valued series and Cauchy products.
3. **Extended Fekete and de Bruijn–Erdős subadditive limits, discrete Fatou, monotone `tsum`,
   and reverse Fatou** (`ennrealSubadditive_feketeLimit`,
   `isENNRealDeBruijnErdosSubadditive_feketeLimit`, `ennrealQuasiSubadditive_feketeLimit`,
   `ennrealTsum_iSup_of_monotone`, `ennrealTsum_liminf_le_liminf_tsum`,
   `ennrealLimsup_tsum_le_tsum_limsup`, `ennrealTsum_tendsto_of_dominated`): bridging
   `PaperLib.Analysis.Subadditive.DeBruijnErdos`,
   `PaperLib.Analysis.Subadditive.PositiveFekete`, and `PaperLib.Data.EReal.ENNReal` to
   handle both eventually finite and identically infinite subadditive sequences in `ℝ≥0∞`.
4. **Unit gauge transformation** (`ennrealUnitGauge`, `ennrealUnitGaugeOrderIso`,
   `ennrealUnitGaugeHomeomorph`): the bounded subadditive order-isomorphism and homeomorphism
   `x ↦ x / (1 + x)` (with `⊤ ↦ 1`) from `ℝ≥0∞` onto `Set.Icc (0 : ℝ≥0∞) 1`, preserving
   quasimetric and pseudometric triangle inequalities.

The module concludes with explicit non-degenerate witnesses and sharpness examples across all
four topics.
-/

open Filter Topology
open scoped ENNReal NNReal

namespace ENNReal

public section

/-! ## Section 1: Sombrero / Dyadic Finite-Range Step Truncation on `ℝ≥0∞` -/

/-- The `n`-th dyadic step truncation on `ℝ≥0∞`, mapping a finite value `r` to
`min (2 ^ n) (⌊2 ^ n * r⌋ / 2 ^ n)` and `⊤` to `2 ^ n`. -/
noncomputable def ennrealDyadicTrunc (n : ℕ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  match x with
  | ⊤ => (2 : ℝ≥0∞) ^ n
  | (r : ℝ≥0) =>
      min ((2 : ℝ≥0∞) ^ n) ((Nat.floor ((2 : ℝ≥0) ^ n * r) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n)

/-- Definitional characterization of `ennrealDyadicTrunc`. -/
theorem ennrealDyadicTrunc_def (n : ℕ) (x : ℝ≥0∞) :
    ennrealDyadicTrunc n x =
      match x with
      | ⊤ => (2 : ℝ≥0∞) ^ n
      | (r : ℝ≥0) =>
          min ((2 : ℝ≥0∞) ^ n)
            ((Nat.floor ((2 : ℝ≥0) ^ n * r) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) := by
  rfl

/-- Evaluating `ennrealDyadicTrunc` at `⊤`. -/
@[simp]
theorem ennrealDyadicTrunc_top (n : ℕ) : ennrealDyadicTrunc n ⊤ = (2 : ℝ≥0∞) ^ n := by
  rfl

/-- Evaluating `ennrealDyadicTrunc` at a finite value `r : ℝ≥0`. -/
@[simp]
theorem ennrealDyadicTrunc_coe (n : ℕ) (r : ℝ≥0) :
    ennrealDyadicTrunc n (r : ℝ≥0∞) =
      min ((2 : ℝ≥0∞) ^ n)
        ((Nat.floor ((2 : ℝ≥0) ^ n * r) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) := by
  rfl

/-- Evaluating `ennrealDyadicTrunc` at `0`. -/
@[simp]
theorem ennrealDyadicTrunc_zero (n : ℕ) : ennrealDyadicTrunc n 0 = 0 := by
  rw [show (0 : ℝ≥0∞) = ((0 : ℝ≥0) : ℝ≥0∞) from rfl, ennrealDyadicTrunc_coe]
  simp

private theorem two_pow_ne_zero (n : ℕ) : ((2 : ℝ≥0∞) ^ n) ≠ 0 :=
  pow_ne_zero n (by norm_num)

private theorem two_pow_ne_top (n : ℕ) : ((2 : ℝ≥0∞) ^ n) ≠ ⊤ :=
  ENNReal.pow_ne_top ENNReal.ofNat_ne_top

/-- Every dyadic truncation is bounded above by `2 ^ n`. -/
theorem ennrealDyadicTrunc_le_two_pow (n : ℕ) (x : ℝ≥0∞) :
    ennrealDyadicTrunc n x ≤ (2 : ℝ≥0∞) ^ n := by
  cases x with
  | top => simp
  | coe r => exact min_le_left _ _

/-- Every dyadic truncation is strictly finite. -/
theorem ennrealDyadicTrunc_lt_top (n : ℕ) (x : ℝ≥0∞) : ennrealDyadicTrunc n x < ⊤ :=
  lt_of_le_of_lt (ennrealDyadicTrunc_le_two_pow n x) (two_pow_ne_top n).lt_top

/-- Every dyadic truncation is not equal to `⊤`. -/
theorem ennrealDyadicTrunc_ne_top (n : ℕ) (x : ℝ≥0∞) : ennrealDyadicTrunc n x ≠ ⊤ :=
  (ennrealDyadicTrunc_lt_top n x).ne

/-- Every dyadic truncation lies below the input value `x`. -/
theorem ennrealDyadicTrunc_le_self (n : ℕ) (x : ℝ≥0∞) : ennrealDyadicTrunc n x ≤ x := by
  cases x with
  | top => exact le_top
  | coe r =>
    refine (min_le_right _ _).trans ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl (two_pow_ne_zero n)) (Or.inl (two_pow_ne_top n))]
    have hfl : ((Nat.floor ((2 : ℝ≥0) ^ n * r) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * r :=
      Nat.floor_le zero_le
    have hfl' : (Nat.floor ((2 : ℝ≥0) ^ n * r) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ n * (r : ℝ≥0∞) := by
      exact_mod_cast hfl
    simpa [mul_comm] using hfl'

/-- Every dyadic truncation is bounded above by `min (2 ^ n) x`. -/
theorem ennrealDyadicTrunc_le_min (n : ℕ) (x : ℝ≥0∞) :
    ennrealDyadicTrunc n x ≤ min ((2 : ℝ≥0∞) ^ n) x :=
  le_min (ennrealDyadicTrunc_le_two_pow n x) (ennrealDyadicTrunc_le_self n x)

/-- When `x ≤ 2 ^ n`, `ennrealDyadicTrunc n x` simplifies to the floor quotient without `min`. -/
theorem ennrealDyadicTrunc_eq_of_le_two_pow {n : ℕ} {x : ℝ≥0∞} (hx : x ≤ (2 : ℝ≥0∞) ^ n) :
    ennrealDyadicTrunc n x =
      (Nat.floor ((2 : ℝ≥0) ^ n * x.toNNReal) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n := by
  cases x with
  | top => exact absurd (top_le_iff.mp hx) (two_pow_ne_top n)
  | coe r =>
    simp only [ennrealDyadicTrunc_coe, ENNReal.toNNReal_coe]
    refine min_eq_right (le_trans ?_ hx)
    rw [ENNReal.div_le_iff_le_mul (Or.inl (two_pow_ne_zero n)) (Or.inl (two_pow_ne_top n))]
    have hfl : ((Nat.floor ((2 : ℝ≥0) ^ n * r) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * r :=
      Nat.floor_le zero_le
    have hfl' : (Nat.floor ((2 : ℝ≥0) ^ n * r) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ n * (r : ℝ≥0∞) := by
      exact_mod_cast hfl
    simpa [mul_comm] using hfl'

/-- When `2 ^ n ≤ x`, `ennrealDyadicTrunc n x` saturates at `2 ^ n`. -/
theorem ennrealDyadicTrunc_eq_two_pow_of_le {n : ℕ} {x : ℝ≥0∞} (hx : (2 : ℝ≥0∞) ^ n ≤ x) :
    ennrealDyadicTrunc n x = (2 : ℝ≥0∞) ^ n := by
  cases x with
  | top => rfl
  | coe r =>
    simp only [ennrealDyadicTrunc_coe]
    refine min_eq_left ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (two_pow_ne_zero n)) (Or.inl (two_pow_ne_top n))]
    have hr : (2 : ℝ≥0) ^ n ≤ r := by exact_mod_cast hx
    have hmul : (((2 ^ n * 2 ^ n : ℕ) : ℝ≥0)) ≤ (2 : ℝ≥0) ^ n * r := by
      push_cast; gcongr
    have hcast : ((2 ^ n * 2 ^ n : ℕ) : ℝ≥0∞) ≤ (Nat.floor ((2 : ℝ≥0) ^ n * r) : ℝ≥0∞) := by
      exact_mod_cast Nat.le_floor hmul
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast

/-- `ennrealDyadicTrunc n x` is monotone in the resolution index `n`. -/
theorem ennrealDyadicTrunc_mono_left (x : ℝ≥0∞) : Monotone (fun n : ℕ ↦ ennrealDyadicTrunc n x)
    := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  cases x with
  | top =>
    simp only [ennrealDyadicTrunc_top]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  | coe r =>
    simp only [ennrealDyadicTrunc_coe]
    refine le_min
      ((min_le_left _ _).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))) ?_
    refine (min_le_right _ _).trans ?_
    set k : ℕ := Nat.floor ((2 : ℝ≥0) ^ n * r)
    have hk : (k : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * r := Nat.floor_le zero_le
    have h2k : ((2 * k : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ (n + 1) * r := by
      calc
        ((2 * k : ℕ) : ℝ≥0) = 2 * (k : ℝ≥0) := by push_cast; rfl
        _ ≤ 2 * ((2 : ℝ≥0) ^ n * r) := by gcongr
        _ = (2 : ℝ≥0) ^ (n + 1) * r := by rw [pow_succ', mul_assoc]
    have hdiv :
        (k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n = ((2 * k : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ',
        ENNReal.mul_div_mul_left _ _ (by norm_num) ENNReal.ofNat_ne_top]
    rw [hdiv]
    exact ENNReal.div_le_div_right (by exact_mod_cast Nat.le_floor h2k) _

/-- `ennrealDyadicTrunc n x` is monotone in `x`. -/
theorem ennrealDyadicTrunc_mono_right (n : ℕ) : Monotone (ennrealDyadicTrunc n) := by
  intro x y hxy
  cases y with
  | top => simpa [ennrealDyadicTrunc_top] using ennrealDyadicTrunc_le_two_pow n x
  | coe s =>
    cases x with
    | top => exact absurd (top_le_iff.mp hxy) ENNReal.coe_ne_top
    | coe r =>
      have hrs : r ≤ s := by exact_mod_cast hxy
      simp only [ennrealDyadicTrunc_coe]
      refine min_le_min le_rfl (ENNReal.div_le_div_right ?_ _)
      have hfl : Nat.floor ((2 : ℝ≥0) ^ n * r) ≤ Nat.floor ((2 : ℝ≥0) ^ n * s) :=
        Nat.floor_mono (by gcongr)
      exact_mod_cast hfl

/-- Explicit dyadic error bound when `x ≤ 2 ^ n`. -/
theorem ennrealDyadicTrunc_error_le {n : ℕ} {x : ℝ≥0∞} (hx : x ≤ (2 : ℝ≥0∞) ^ n) :
    x ≤ ennrealDyadicTrunc n x + ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [ennrealDyadicTrunc_eq_of_le_two_pow hx]
  cases x with
  | top => exact absurd (top_le_iff.mp hx) (two_pow_ne_top n)
  | coe r =>
    simp only [ENNReal.toNNReal_coe]
    have hle : (2 : ℝ≥0∞) ^ n * (r : ℝ≥0∞) ≤ (Nat.floor ((2 : ℝ≥0) ^ n * r) : ℝ≥0∞) + 1 := by
      exact_mod_cast (Nat.lt_floor_add_one ((2 : ℝ≥0) ^ n * r)).le
    have hdiv :
        ((2 : ℝ≥0∞) ^ n * (r : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ n ≤
          ((Nat.floor ((2 : ℝ≥0) ^ n * r) : ℝ≥0∞) + 1) / (2 : ℝ≥0∞) ^ n :=
      ENNReal.div_le_div_right hle _
    rw [mul_comm, ENNReal.mul_div_cancel_right (two_pow_ne_zero n) (two_pow_ne_top n),
      ENNReal.add_div, one_div] at hdiv
    exact hdiv

/-- Truncated difference bound `x - ennrealDyadicTrunc n x ≤ (2 ^ n)⁻¹` for `x ≤ 2 ^ n`. -/
theorem ennrealDyadicTrunc_sub_le {n : ℕ} {x : ℝ≥0∞} (hx : x ≤ (2 : ℝ≥0∞) ^ n) :
    x - ennrealDyadicTrunc n x ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [tsub_le_iff_left]
  exact ennrealDyadicTrunc_error_le hx

/-- For each `n`, the image of `ennrealDyadicTrunc n` is contained in a finite dyadic grid. -/
theorem ennrealDyadicTrunc_finite_range (n : ℕ) : (Set.range (ennrealDyadicTrunc n)).Finite := by
  let grid : Finset ℝ≥0∞ :=
    (Finset.range (4 ^ n + 1)).image (fun k : ℕ ↦ (k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n)
  refine grid.finite_toSet.subset ?_
  rintro y ⟨x, rfl⟩
  simp only [Finset.mem_coe, grid, Finset.mem_image, Finset.mem_range]
  by_cases hx : (2 : ℝ≥0∞) ^ n ≤ x
  · refine ⟨4 ^ n, Nat.lt_succ_self _, ?_⟩
    rw [ennrealDyadicTrunc_eq_two_pow_of_le hx]
    have h4 : (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [h4, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.mul_div_cancel_right (two_pow_ne_zero n) (two_pow_ne_top n)]
  · push Not at hx
    rw [ennrealDyadicTrunc_eq_of_le_two_pow hx.le]
    cases x with
    | top => exact absurd hx (not_lt_of_ge le_top)
    | coe r =>
      simp only [ENNReal.toNNReal_coe]
      have hr : r < (2 : ℝ≥0) ^ n := by exact_mod_cast hx
      have hmul : (2 : ℝ≥0) ^ n * r < ((4 ^ n : ℕ) : ℝ≥0) := by
        have h4 : ((4 ^ n : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ n := by
          rw [← mul_pow]; norm_num
        rw [h4]
        exact mul_lt_mul_of_pos_left hr (pow_pos (by norm_num) n)
      exact ⟨Nat.floor ((2 : ℝ≥0) ^ n * r),
        Nat.lt_succ_of_lt ((Nat.floor_lt zero_le).2 hmul), rfl⟩

/-- `ennrealDyadicTrunc n` is Borel measurable on `ℝ≥0∞`. -/
theorem ennrealDyadicTrunc_measurable (n : ℕ) : Measurable (ennrealDyadicTrunc n) :=
  (ennrealDyadicTrunc_mono_right n).measurable

/-- Monotone supremum identity: `⨆ n, ennrealDyadicTrunc n x = x` for every `x : ℝ≥0∞`,
including `x = ⊤`. -/
theorem ennrealDyadicTrunc_monotone_iSup (x : ℝ≥0∞) :
    ⨆ n : ℕ, ennrealDyadicTrunc n x = x := by
  refine le_antisymm (iSup_le fun n ↦ ennrealDyadicTrunc_le_self n x) ?_
  cases x with
  | top =>
    simp only [ennrealDyadicTrunc_top]
    rw [top_le_iff, eq_top_iff, ← ENNReal.iSup_natCast]
    refine iSup_le fun n ↦ le_iSup_of_le n ?_
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  | coe r =>
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge r
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge ε⁻¹
    let N : ℕ := max N₁ N₂
    have hpow : (N : ℝ≥0) ≤ (2 : ℝ≥0) ^ N := by
      exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    have hrN : (r : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ N := by
      have h1 : r ≤ (N : ℝ≥0) := hN₁.trans (by exact_mod_cast le_max_left N₁ N₂)
      exact_mod_cast h1.trans hpow
    have hεN : ((2 : ℝ≥0∞) ^ N)⁻¹ ≤ (ε : ℝ≥0∞) := by
      have h1 : ε⁻¹ ≤ (N : ℝ≥0) := hN₂.trans (by exact_mod_cast le_max_right N₁ N₂)
      have h3 : (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ N * ε := by
        calc
          (1 : ℝ≥0) = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
          _ ≤ (2 : ℝ≥0) ^ N * ε := by gcongr; exact h1.trans hpow
      have h4 : ((2 : ℝ≥0) ^ N)⁻¹ ≤ ε :=
        (inv_le_iff_one_le_mul₀' (pow_pos (by norm_num) N)).mpr h3
      have h5 : (((2 : ℝ≥0) ^ N)⁻¹ : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by exact_mod_cast h4
      simpa [ENNReal.coe_inv (pow_ne_zero N (by norm_num : (2 : ℝ≥0) ≠ 0))] using h5
    calc
      (r : ℝ≥0∞) ≤ ennrealDyadicTrunc N (r : ℝ≥0∞) + ((2 : ℝ≥0∞) ^ N)⁻¹ :=
        ennrealDyadicTrunc_error_le hrN
      _ ≤ (⨆ n : ℕ, ennrealDyadicTrunc n (r : ℝ≥0∞)) + (ε : ℝ≥0∞) :=
        add_le_add (le_iSup (fun n : ℕ ↦ ennrealDyadicTrunc n (r : ℝ≥0∞)) N) hεN

/-- Pointwise convergence `ennrealDyadicTrunc n x → x` in `𝓝 x` for every `x : ℝ≥0∞`
(including `𝓝 ⊤` when `x = ⊤`). -/
theorem ennrealDyadicTrunc_tendsto (x : ℝ≥0∞) :
    Tendsto (fun n : ℕ ↦ ennrealDyadicTrunc n x) atTop (𝓝 x) := by
  conv_rhs => rw [← ennrealDyadicTrunc_monotone_iSup x]
  exact tendsto_atTop_iSup (ennrealDyadicTrunc_mono_left x)

/-- The `n`-th dyadic simple-function approximation of a measurable function `f : α → ℝ≥0∞`. -/
noncomputable def ennrealDyadicSimpleFunc {α : Type*} [MeasurableSpace α]
    (f : α → ℝ≥0∞) (hf : Measurable f) (n : ℕ) : MeasureTheory.SimpleFunc α ℝ≥0∞ where
  toFun a := ennrealDyadicTrunc n (f a)
  measurableSet_fiber' y :=
    ((ennrealDyadicTrunc_measurable n).comp hf) (measurableSet_singleton y)
  finite_range' :=
    (ennrealDyadicTrunc_finite_range n).subset
      (Set.range_comp_subset_range f (ennrealDyadicTrunc n))

/-- Pointwise evaluation of `ennrealDyadicSimpleFunc`. -/
@[simp]
theorem ennrealDyadicSimpleFunc_apply {α : Type*} [MeasurableSpace α]
    (f : α → ℝ≥0∞) (hf : Measurable f) (n : ℕ) (a : α) :
    ennrealDyadicSimpleFunc f hf n a = ennrealDyadicTrunc n (f a) := by
  rfl

/-- `ennrealDyadicSimpleFunc f hf` is monotone in `n`. -/
theorem ennrealDyadicSimpleFunc_mono {α : Type*} [MeasurableSpace α]
    (f : α → ℝ≥0∞) (hf : Measurable f) :
    Monotone (ennrealDyadicSimpleFunc f hf) := fun _ _ hmn a ↦
  ennrealDyadicTrunc_mono_left (f a) hmn

/-- Every `ennrealDyadicSimpleFunc f hf n` lies pointwise below `f`. -/
theorem ennrealDyadicSimpleFunc_le {α : Type*} [MeasurableSpace α]
    (f : α → ℝ≥0∞) (hf : Measurable f) (n : ℕ) (a : α) :
    ennrealDyadicSimpleFunc f hf n a ≤ f a :=
  ennrealDyadicTrunc_le_self n (f a)

/-- The pointwise supremum of `ennrealDyadicSimpleFunc f hf` equals `f`. -/
theorem ennrealDyadicSimpleFunc_iSup_eq {α : Type*} [MeasurableSpace α]
    (f : α → ℝ≥0∞) (hf : Measurable f) (a : α) :
    ⨆ n : ℕ, ennrealDyadicSimpleFunc f hf n a = f a :=
  ennrealDyadicTrunc_monotone_iSup (f a)

/-- Pointwise supremum agreement between `ennrealDyadicSimpleFunc` and
`MeasureTheory.SimpleFunc.eapprox`. -/
theorem ennrealDyadicSimpleFunc_iSup_eq_eapprox {α : Type*} [MeasurableSpace α]
    (f : α → ℝ≥0∞) (hf : Measurable f) (a : α) :
    ⨆ n : ℕ, ennrealDyadicSimpleFunc f hf n a =
      ⨆ n : ℕ, MeasureTheory.SimpleFunc.eapprox f n a := by
  rw [ennrealDyadicSimpleFunc_iSup_eq f hf a, MeasureTheory.SimpleFunc.iSup_eapprox_apply hf]

/-- Monotone convergence of simple-function Lebesgue integrals for `ennrealDyadicSimpleFunc`. -/
theorem ennrealDyadicSimpleFunc_lintegral_iSup {α : Type*} [MeasurableSpace α]
    (f : α → ℝ≥0∞) (hf : Measurable f) (μ : MeasureTheory.Measure α) :
    ⨆ n : ℕ, (ennrealDyadicSimpleFunc f hf n).lintegral μ = ∫⁻ a, f a ∂μ := by
  have h1 : ∀ n : ℕ, (ennrealDyadicSimpleFunc f hf n).lintegral μ =
      ∫⁻ a, (ennrealDyadicSimpleFunc f hf n a) ∂μ := fun n ↦
    (MeasureTheory.SimpleFunc.lintegral_eq_lintegral _ _).symm
  simp_rw [h1]
  rw [← MeasureTheory.lintegral_iSup
    (fun n ↦ (ennrealDyadicSimpleFunc f hf n).measurable)
    (fun _ _ hmn a ↦ ennrealDyadicSimpleFunc_mono f hf hmn a)]
  congr 1
  ext a
  exact ennrealDyadicSimpleFunc_iSup_eq f hf a

/-! ## Section 2: Unconditional Tonelli Double and Cauchy-Diagonal `tsum` Rearrangements -/

/-- Unconditional Tonelli swap for double `ℝ≥0∞`-valued sums. -/
theorem ennrealDoubleTsum_comm {ι κ : Type*} (f : ι → κ → ℝ≥0∞) :
    ∑' i : ι, ∑' j : κ, f i j = ∑' j : κ, ∑' i : ι, f i j :=
  tsum_comm

/-- Unconditional Tonelli product-sum identity in `ℝ≥0∞`. -/
theorem ennrealDoubleTsum_prod {ι κ : Type*} (f : ι → κ → ℝ≥0∞) :
    ∑' p : ι × κ, f p.1 p.2 = ∑' i : ι, ∑' j : κ, f i j :=
  tsum_prod'

/-- Unconditional sigma-sum identity in `ℝ≥0∞`. -/
theorem ennrealTsum_sigma {ι : Type*} {α : ι → Type*} (f : (Σ i : ι, α i) → ℝ≥0∞) :
    ∑' s : (Σ i : ι, α i), f s = ∑' i : ι, ∑' a : α i, f ⟨i, a⟩ :=
  tsum_sigma' f

/-- Fiberwise decomposition of a `ℝ≥0∞`-valued `tsum` along any map `g : ι → κ`. -/
theorem ennrealTsum_fiberwise {ι κ : Type*} (g : ι → κ) (f : ι → ℝ≥0∞) :
    ∑' i : ι, f i = ∑' k : κ, ∑' i : {i : ι // g i = k}, f i.1 := by
  rw [← (Equiv.sigmaFiberEquiv g).tsum_eq f, tsum_sigma']
  rfl

private def natDiagEquiv : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ where
  toFun s := (s.2.1, s.1 - s.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv s := by
    rcases s with ⟨k, ⟨i, hi⟩⟩
    have hk : i + (k - i) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)
    refine Sigma.ext hk ?_
    exact (Fin.heq_ext_iff (by dsimp; omega)).mpr rfl
  right_inv p := by rcases p with ⟨i, j⟩; simp

/-- Unconditional Cauchy-diagonal Tonelli rearrangement for double `ℕ`-indexed sums in `ℝ≥0∞`. -/
theorem ennrealDoubleTsum_diagonal_tonelli (f : ℕ → ℕ → ℝ≥0∞) :
    ∑' (i : ℕ), ∑' (j : ℕ), f i j =
      ∑' (k : ℕ), ∑ i ∈ Finset.range (k + 1), f i (k - i) := by
  rw [← tsum_prod' (f := fun p : ℕ × ℕ ↦ f p.1 p.2),
    ← natDiagEquiv.tsum_eq (fun p : ℕ × ℕ ↦ f p.1 p.2), tsum_sigma']
  refine tsum_congr fun k ↦ ?_
  rw [tsum_fintype]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ f i (k - i)) (k + 1)

/-- Antidiagonal Tonelli rearrangement for double `ℕ`-indexed sums in `ℝ≥0∞`. -/
theorem ennrealDoubleTsum_antidiagonal_tonelli (f : ℕ → ℕ → ℝ≥0∞) :
    ∑' (i : ℕ), ∑' (j : ℕ), f i j =
      ∑' (k : ℕ), ∑ p ∈ Finset.antidiagonal k, f p.1 p.2 := by
  rw [ennrealDoubleTsum_diagonal_tonelli f]
  refine tsum_congr fun k ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f i j) k]

/-- Product of two `ℝ≥0∞` series as a single product-indexed `tsum`. -/
theorem ennrealTsum_mul_tsum {ι κ : Type*} (a : ι → ℝ≥0∞) (b : κ → ℝ≥0∞) :
    (∑' i : ι, a i) * (∑' j : κ, b j) = ∑' p : ι × κ, a p.1 * b p.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  exact (tsum_prod' (f := fun p : ι × κ ↦ a p.1 * b p.2)).symm

/-- Unconditional Cauchy product of two `ℝ≥0∞` series. -/
theorem ennrealTsum_mul_tsum_cauchy (a b : ℕ → ℝ≥0∞) :
    (∑' i : ℕ, a i) * (∑' j : ℕ, b j) =
      ∑' k : ℕ, ∑ i ∈ Finset.range (k + 1), a i * b (k - i) := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  exact ennrealDoubleTsum_diagonal_tonelli (fun i j ↦ a i * b j)

/-! ## Section 3: Extended Fekete, de Bruijn–Erdős Limits, and Discrete Fatou in `ℝ≥0∞` -/

/-- Cone-restricted de Bruijn–Erdős subadditivity for sequences `a : ℕ → ℝ≥0∞`. -/
def IsENNRealDeBruijnErdosSubadditive (a : ℕ → ℝ≥0∞) : Prop :=
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n ≤ 2 * m → m ≤ 2 * n → a (n + m) ≤ a n + a m

/-- Definitional unfolding of `IsENNRealDeBruijnErdosSubadditive`. -/
theorem isENNRealDeBruijnErdosSubadditive_def (a : ℕ → ℝ≥0∞) :
    IsENNRealDeBruijnErdosSubadditive a =
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n ≤ 2 * m → m ≤ 2 * n → a (n + m) ≤ a n + a m) := by
  rfl

/-- Characterization of `IsENNRealDeBruijnErdosSubadditive`. -/
@[simp]
theorem isENNRealDeBruijnErdosSubadditive_iff {a : ℕ → ℝ≥0∞} :
    IsENNRealDeBruijnErdosSubadditive a ↔
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n ≤ 2 * m → m ≤ 2 * n → a (n + m) ≤ a n + a m :=
  Iff.rfl

/-- Every positive-index subadditive sequence in `ℝ≥0∞` is de Bruijn–Erdős subadditive. -/
theorem isENNRealDeBruijnErdosSubadditive_of_posSubadditive {a : ℕ → ℝ≥0∞}
    (ha : Subadditive.PosSubadditive a) : IsENNRealDeBruijnErdosSubadditive a :=
  fun n m hn hm _ _ ↦ ha n m hn hm

/-- Every subadditive sequence in `ℝ≥0∞` is de Bruijn–Erdős subadditive. -/
theorem isENNRealDeBruijnErdosSubadditive_of_subadditive {a : ℕ → ℝ≥0∞} (ha : Subadditive a) :
    IsENNRealDeBruijnErdosSubadditive a :=
  fun n m _ _ _ _ ↦ ha n m

/-- Multiple scaling `a (r * k) ≤ r * a k` for cone-restricted subadditive sequences in `ℝ≥0∞`. -/
theorem isENNRealDeBruijnErdosSubadditive_apply_mul_le {a : ℕ → ℝ≥0∞}
    (ha : IsENNRealDeBruijnErdosSubadditive a) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    a (r * k) ≤ (r : ℝ≥0∞) * a k := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hr1 : r = 1
    · subst hr1; simp
    · let r₁ : ℕ := r / 2
      let r₂ : ℕ := r - r₁
      have hr₁_pos : 1 ≤ r₁ := by omega
      have hr₂_pos : 1 ≤ r₂ := by omega
      have hr_sum : r = r₁ + r₂ := by omega
      have hc1 : r₁ * k ≤ 2 * (r₂ * k) := by
        calc
          r₁ * k ≤ (2 * r₂) * k := Nat.mul_le_mul_right k (by omega)
          _ = 2 * (r₂ * k) := Nat.mul_assoc 2 r₂ k
      have hc2 : r₂ * k ≤ 2 * (r₁ * k) := by
        calc
          r₂ * k ≤ (2 * r₁) * k := Nat.mul_le_mul_right k (by omega)
          _ = 2 * (r₁ * k) := Nat.mul_assoc 2 r₁ k
      calc
        a (r * k) = a (r₁ * k + r₂ * k) := by rw [hr_sum, Nat.add_mul]
        _ ≤ a (r₁ * k) + a (r₂ * k) :=
          ha (r₁ * k) (r₂ * k) (Nat.mul_pos hr₁_pos hk) (Nat.mul_pos hr₂_pos hk) hc1 hc2
        _ ≤ (r₁ : ℝ≥0∞) * a k + (r₂ : ℝ≥0∞) * a k :=
          add_le_add (ih r₁ (by omega) hr₁_pos) (ih r₂ (by omega) hr₂_pos)
        _ = (r : ℝ≥0∞) * a k := by rw [← add_mul, ← Nat.cast_add, ← hr_sum]

private theorem isENNRealDeBruijnErdosSubadditive_peel_step {a : ℕ → ℝ≥0∞}
    (ha : IsENNRealDeBruijnErdosSubadditive a) {k N : ℕ} (hk : 1 ≤ k) (hN : 4 * k ≤ N) :
    2 * k ≤ N - (N / (2 * k)) * k ∧
      N - (N / (2 * k)) * k < N ∧
      N = (N / (2 * k)) * k + (N - (N / (2 * k)) * k) ∧
      a N ≤ ((N / (2 * k) : ℕ) : ℝ≥0∞) * a k + a (N - (N / (2 * k)) * k) := by
  set q : ℕ := N / (2 * k)
  set m₁ : ℕ := q * k
  set N' : ℕ := N - m₁
  have h2k_pos : 0 < 2 * k := by omega
  have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le h2k_pos).2 (by omega)
  have hmod_lt : N % (2 * k) < 2 * k := Nat.mod_lt N h2k_pos
  have hdiv : 2 * m₁ + N % (2 * k) = N := by
    have h := Nat.div_add_mod N (2 * k)
    change 2 * k * q + N % (2 * k) = N at h
    have hm : 2 * m₁ = 2 * k * q := by dsimp [m₁]; ring
    omega
  have hm₁_ge : 2 * k ≤ m₁ := Nat.mul_le_mul_right k hq2
  have hsum : N = m₁ + N' := by omega
  have hstep : a N ≤ (q : ℝ≥0∞) * a k + a N' := by
    calc
      a N = a (m₁ + N') := by rw [hsum]
      _ ≤ a m₁ + a N' := ha m₁ N' (by omega) (by omega) (by omega) (by omega)
      _ ≤ (q : ℝ≥0∞) * a k + a N' := by
        gcongr
        exact isENNRealDeBruijnErdosSubadditive_apply_mul_le ha (by omega) hk
  exact ⟨by omega, by omega, hsum, hstep⟩

/-- Iterated dyadic peel reduction in `ℝ≥0∞`: any `N ≥ 4 * k` splits as `N = Q * k + r` with
`2 * k ≤ r < 4 * k` and `a N ≤ Q * a k + a r`. -/
theorem isENNRealDeBruijnErdosSubadditive_exists_mul_add_le {a : ℕ → ℝ≥0∞}
    (ha : IsENNRealDeBruijnErdosSubadditive a) {k N : ℕ} (hk : 1 ≤ k) (hN : 4 * k ≤ N) :
    ∃ Q r : ℕ, 2 * k ≤ r ∧ r < 4 * k ∧ N = Q * k + r ∧
      a N ≤ (Q : ℝ≥0∞) * a k + a r := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    obtain ⟨hN'_ge, hN'_lt, hsum, hstep⟩ :=
      isENNRealDeBruijnErdosSubadditive_peel_step ha hk hN
    set q : ℕ := N / (2 * k)
    set N' : ℕ := N - q * k
    by_cases hlt : N' < 4 * k
    · exact ⟨q, N', hN'_ge, hlt, hsum, hstep⟩
    · obtain ⟨Q', r, hr_ge, hr_lt, hN'_decomp, haN'⟩ := ih N' hN'_lt (by omega)
      refine ⟨q + Q', r, hr_ge, hr_lt, ?_, ?_⟩
      · calc
          N = q * k + N' := hsum
          _ = q * k + (Q' * k + r) := by rw [hN'_decomp]
          _ = (q + Q') * k + r := by ring
      · calc
          a N ≤ (q : ℝ≥0∞) * a k + a N' := hstep
          _ ≤ (q : ℝ≥0∞) * a k + ((Q' : ℝ≥0∞) * a k + a r) := by gcongr
          _ = ((q + Q' : ℕ) : ℝ≥0∞) * a k + a r := by rw [Nat.cast_add, add_mul, add_assoc]

private theorem ennreal_div_nat_tendsto_zero {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    Tendsto (fun N : ℕ ↦ M / (N : ℝ≥0∞)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun N : ℕ ↦ M * (N : ℝ≥0∞)⁻¹) atTop (𝓝 (M * 0)) :=
    ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hM)
  simpa [div_eq_mul_inv] using h2

private theorem isENNRealDeBruijnErdosSubadditive_eventually_div_lt {a : ℕ → ℝ≥0∞}
    (ha : IsENNRealDeBruijnErdosSubadditive a) (hfin : ∀ᶠ n in atTop, a n ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k) {U : ℝ≥0∞} (hU : a k / (k : ℝ≥0∞) < U) :
    ∀ᶠ N : ℕ in atTop, a N / (N : ℝ≥0∞) < U := by
  rw [Filter.eventually_atTop] at hfin
  obtain ⟨N₀, hN₀⟩ := hfin
  let m : ℕ := max 1 N₀
  let k' : ℕ := m * k
  have hm : 1 ≤ m := le_max_left 1 N₀
  have hk' : 1 ≤ k' := Nat.mul_pos hm hk
  have h2k'_ge : N₀ ≤ 2 * k' := by
    have : N₀ ≤ m := le_max_right 1 N₀
    have : m ≤ k' := Nat.le_mul_of_pos_right m hk
    omega
  have hak'_div : a k' / (k' : ℝ≥0∞) ≤ a k / (k : ℝ≥0∞) := by
    have hmul := isENNRealDeBruijnErdosSubadditive_apply_mul_le ha hm hk
    calc
      a k' / (k' : ℝ≥0∞) ≤ ((m : ℝ≥0∞) * a k) / ((m : ℝ≥0∞) * (k : ℝ≥0∞)) := by
        simpa [k', Nat.cast_mul] using ENNReal.div_le_div_right hmul (k' : ℝ≥0∞)
      _ = a k / (k : ℝ≥0∞) := ENNReal.mul_div_mul_left (a k) (k : ℝ≥0∞)
        (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top m)
  let M : ℝ≥0∞ := (Finset.Ico (2 * k') (4 * k')).sup a
  have hM_lt : M < ⊤ := by
    rw [Finset.sup_lt_iff ENNReal.zero_lt_top]
    intro r hr
    exact (hN₀ r (h2k'_ge.trans (Finset.mem_Ico.mp hr).1)).lt_top
  have hbound : ∀ N : ℕ, 4 * k' ≤ N → a N / (N : ℝ≥0∞) ≤ a k / (k : ℝ≥0∞) + M / (N : ℝ≥0∞) := by
    intro N hN
    obtain ⟨Q, r, hr_ge, hr_lt, hN_eq, haN⟩ :=
      isENNRealDeBruijnErdosSubadditive_exists_mul_add_le ha hk' hN
    have hrM : a r ≤ M := Finset.le_sup (f := a) (Finset.mem_Ico.mpr ⟨hr_ge, hr_lt⟩)
    have hQk_le : (Q : ℝ≥0∞) * (k' : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
      have : Q * k' ≤ N := by omega
      exact_mod_cast this
    have hQdiv : (Q : ℝ≥0∞) * a k' / (N : ℝ≥0∞) ≤ a k' / (k' : ℝ≥0∞) := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
        (Or.inl (ENNReal.natCast_ne_top N))]
      calc
        (Q : ℝ≥0∞) * a k' = (Q : ℝ≥0∞) * ((a k' / (k' : ℝ≥0∞)) * (k' : ℝ≥0∞)) := by
          rw [ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top k')]
        _ = (a k' / (k' : ℝ≥0∞)) * ((Q : ℝ≥0∞) * (k' : ℝ≥0∞)) := by ring
        _ ≤ (a k' / (k' : ℝ≥0∞)) * (N : ℝ≥0∞) := by gcongr
    calc
      a N / (N : ℝ≥0∞) ≤ ((Q : ℝ≥0∞) * a k' + M) / (N : ℝ≥0∞) :=
        ENNReal.div_le_div_right (haN.trans (by gcongr)) _
      _ = (Q : ℝ≥0∞) * a k' / (N : ℝ≥0∞) + M / (N : ℝ≥0∞) := ENNReal.add_div
      _ ≤ a k' / (k' : ℝ≥0∞) + M / (N : ℝ≥0∞) := by gcongr
      _ ≤ a k / (k : ℝ≥0∞) + M / (N : ℝ≥0∞) := by gcongr
  have htend : Tendsto (fun N : ℕ ↦ a k / (k : ℝ≥0∞) + M / (N : ℝ≥0∞))
      atTop (𝓝 (a k / (k : ℝ≥0∞))) := by
    simpa using (tendsto_const_nhds.add (ennreal_div_nat_tendsto_zero hM_lt.ne))
  filter_upwards [htend.eventually (Iio_mem_nhds hU), eventually_ge_atTop (4 * k')] with N hNU hN4
  exact lt_of_le_of_lt (hbound N hN4) hNU

/-- Extended Fekete / de Bruijn–Erdős convergence theorem in `ℝ≥0∞`: for any cone-restricted
subadditive sequence `a : ℕ → ℝ≥0∞` that is either identically `⊤` on positive indices or
eventually finite, `a n / n` converges in `ℝ≥0∞` to `⨅ n : ℕ+, a n / n`. -/
theorem isENNRealDeBruijnErdosSubadditive_feketeLimit {a : ℕ → ℝ≥0∞}
    (ha : IsENNRealDeBruijnErdosSubadditive a)
    (hdich : (∀ n : ℕ, 1 ≤ n → a n = ⊤) ∨ (∀ᶠ n : ℕ in atTop, a n ≠ ⊤)) :
    Tendsto (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop (𝓝 (⨅ n : ℕ+, a n / (n : ℝ≥0∞))) := by
  rcases hdich with htop | hfin
  · have hiInf : (⨅ n : ℕ+, a n / (n : ℝ≥0∞)) = ⊤ := by
      simp only [iInf_eq_top]
      intro n
      rw [htop n n.pos, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]
    rw [hiInf]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [htop n hn, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]
  · rw [tendsto_order]
    refine ⟨?_, ?_⟩
    · intro l hl
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact lt_of_lt_of_le hl (iInf_le (fun m : ℕ+ ↦ a m / (m : ℝ≥0∞)) ⟨n, hn⟩)
    · intro U hU
      rw [gt_iff_lt, iInf_lt_iff] at hU
      obtain ⟨k, hk⟩ := hU
      exact isENNRealDeBruijnErdosSubadditive_eventually_div_lt ha hfin k.2 hk

/-- Fekete's subadditive limit theorem in `ℝ≥0∞` for globally subadditive sequences that are
either identically `⊤` on positive indices or eventually finite. -/
theorem ennrealSubadditive_feketeLimit {a : ℕ → ℝ≥0∞} (ha : Subadditive a)
    (hdich : (∀ n : ℕ, 1 ≤ n → a n = ⊤) ∨ (∀ᶠ n : ℕ in atTop, a n ≠ ⊤)) :
    Tendsto (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop (𝓝 (⨅ n : ℕ+, a n / (n : ℝ≥0∞))) :=
  isENNRealDeBruijnErdosSubadditive_feketeLimit
    (isENNRealDeBruijnErdosSubadditive_of_subadditive ha) hdich

/-- Fekete's subadditive limit theorem in `ℝ≥0∞` for positive-index subadditive sequences. -/
theorem ennrealPosSubadditive_feketeLimit {a : ℕ → ℝ≥0∞} (ha : Subadditive.PosSubadditive a)
    (hdich : (∀ n : ℕ, 1 ≤ n → a n = ⊤) ∨ (∀ᶠ n : ℕ in atTop, a n ≠ ⊤)) :
    Tendsto (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop (𝓝 (⨅ n : ℕ+, a n / (n : ℝ≥0∞))) :=
  isENNRealDeBruijnErdosSubadditive_feketeLimit
    (isENNRealDeBruijnErdosSubadditive_of_posSubadditive ha) hdich

/-- Fekete's subadditive limit theorem for finite `ℝ≥0∞` sequences. -/
theorem ennrealSubadditive_feketeLimit_of_finite {a : ℕ → ℝ≥0∞} (ha : Subadditive a)
    (hfin : ∀ n : ℕ, 1 ≤ n → a n ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop (𝓝 (⨅ n : ℕ+, a n / (n : ℝ≥0∞))) :=
  ennrealSubadditive_feketeLimit ha
    (Or.inr (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hfin n hn⟩))

/-- Bridge to `PaperLib.Analysis.Subadditive.DeBruijnErdos`: for a finite cone-restricted
subadditive sequence `a : ℕ → ℝ≥0∞`, the `ℝ≥0∞` limiting infimum matches
`ENNReal.ofReal (Subadditive.deBruijnErdosLim (fun n ↦ (a n).toReal))`. -/
theorem ennrealSubadditive_feketeLimit_eq_deBruijnErdosLim {a : ℕ → ℝ≥0∞}
    (ha : IsENNRealDeBruijnErdosSubadditive a) (hfin : ∀ n : ℕ, 1 ≤ n → a n ≠ ⊤) :
    (⨅ n : ℕ+, a n / (n : ℝ≥0∞)) =
      ENNReal.ofReal (Subadditive.deBruijnErdosLim (fun n ↦ (a n).toReal)) := by
  have hb : Subadditive.IsDeBruijnErdosSubadditive (fun n ↦ (a n).toReal) := by
    intro n m hn hm hnm hmn
    calc
      (a (n + m)).toReal ≤ (a n + a m).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin n hn, hfin m hm⟩)
          (ha n m hn hm hnm hmn)
      _ = (a n).toReal + (a m).toReal := ENNReal.toReal_add (hfin n hn) (hfin m hm)
  have hreal := hb.tendsto_div_of_nonneg (fun n _ ↦ ENNReal.toReal_nonneg)
  have htend1 := isENNRealDeBruijnErdosSubadditive_feketeLimit ha
    (Or.inr (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hfin n hn⟩))
  have htend2 : Tendsto (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop
      (𝓝 (ENNReal.ofReal (Subadditive.deBruijnErdosLim (fun n ↦ (a n).toReal)))) := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp hreal.2).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_apply]
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)),
      ENNReal.ofReal_toReal (hfin n hn), ENNReal.ofReal_natCast]
  exact tendsto_nhds_unique htend1 htend2

/-- Bridge to `PaperLib.Data.EReal.ENNReal` (`EReal.toENNReal_iInf`): casting a finite `ℝ≥0∞`
Fekete infimum through `EReal`. -/
theorem ennrealSubadditive_iInf_eq_toENNReal_ereal {a : ℕ → ℝ≥0∞}
    (hfin : ∀ n : ℕ, 1 ≤ n → a n ≠ ⊤) :
    (⨅ n : ℕ+, a n / (n : ℝ≥0∞)) =
      (⨅ n : ℕ+, (((a n).toReal / (n : ℝ) : ℝ) : EReal)).toENNReal := by
  rw [EReal.toENNReal_iInf]
  refine iInf_congr fun n ↦ ?_
  have hdiv_ne : a n / (n : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (hfin n n.pos) (Nat.cast_ne_zero.mpr n.ne_zero)
  have hcoe : ((((a n).toReal / (n : ℝ) : ℝ) : EReal)) = ((a n / (n : ℝ≥0∞) : ℝ≥0∞) : EReal) := by
    have htr : (a n / (n : ℝ≥0∞)).toReal = (a n).toReal / (n : ℝ) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast]
    rw [← htr]
    cases hx : a n / (n : ℝ≥0∞) with
    | top => exact absurd hx hdiv_ne
    | coe r =>
      simp only [ENNReal.coe_toReal]
      exact (EReal.coe_nnreal_eq_coe_real r).symm
  rw [hcoe, EReal.toENNReal_coe]

/-- Almost-subadditive (additive-error quasi-subadditive) Fekete limit in `ℝ≥0∞`: if
`a (m + n) ≤ a m + a n + c` with finite error `c ≠ ⊤`, then `a n / n` converges to
`⨅ n : ℕ+, (a n + c) / n`. -/
theorem ennrealQuasiSubadditive_feketeLimit {a : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (ha : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n + c)
    (hdich : (∀ n : ℕ, 1 ≤ n → a n = ⊤) ∨ (∀ᶠ n : ℕ in atTop, a n ≠ ⊤)) :
    Tendsto (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop
      (𝓝 (⨅ n : ℕ+, (a n + c) / (n : ℝ≥0∞))) := by
  let b : ℕ → ℝ≥0∞ := fun n ↦ a n + c
  have hb : Subadditive.PosSubadditive b := fun m n hm hn ↦ by
    calc
      a (m + n) + c ≤ (a m + a n + c) + c := by gcongr; exact ha m n hm hn
      _ = (a m + c) + (a n + c) := by ring
  have hbdich : (∀ n : ℕ, 1 ≤ n → b n = ⊤) ∨ (∀ᶠ n : ℕ in atTop, b n ≠ ⊤) := by
    rcases hdich with htop | hfin
    · exact Or.inl fun n hn ↦ by simp [b, htop n hn]
    · exact Or.inr (hfin.mono fun n hn ↦ ENNReal.add_ne_top.mpr ⟨hn, hc⟩)
  have hblim := ennrealPosSubadditive_feketeLimit hb hbdich
  set L : ℝ≥0∞ := ⨅ n : ℕ+, (a n + c) / (n : ℝ≥0∞)
  have hc0 : Tendsto (fun n : ℕ ↦ c / (n : ℝ≥0∞)) atTop (𝓝 0) := ennreal_div_nat_tendsto_zero hc
  rcases eq_or_ne L ⊤ with hL | hL
  · rw [hL] at hblim ⊢
    rw [ENNReal.tendsto_nhds_top_iff_nnreal] at hblim ⊢
    intro M
    filter_upwards [hblim (M + 1), hc0.eventually (Iio_mem_nhds one_pos)] with n hn1 hn2
    by_contra hle
    push Not at hle
    have hsum : (a n + c) / (n : ℝ≥0∞) ≤ (M : ℝ≥0∞) + 1 := by
      rw [ENNReal.add_div]; exact add_le_add hle hn2.le
    exact not_lt_of_ge hsum (by simpa [b] using hn1)
  · rw [tendsto_order]
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨m, hlm, hmL⟩ := exists_between hl
      have hδ_pos : 0 < m - l := tsub_pos_of_lt hlm
      have hδ_lt : l + (m - l) < L := by rwa [add_tsub_cancel_of_le hlm.le]
      filter_upwards [hblim.eventually (Ioi_mem_nhds hδ_lt),
        hc0.eventually (Iio_mem_nhds hδ_pos)] with n hn1 hn2
      by_contra hle
      push Not at hle
      have hsum : (a n + c) / (n : ℝ≥0∞) ≤ l + (m - l) := by
        rw [ENNReal.add_div]; exact add_le_add hle hn2.le
      exact not_lt_of_ge hsum hn1
    · intro U hU
      filter_upwards [hblim.eventually (Iio_mem_nhds hU)] with n hn
      exact lt_of_le_of_lt (ENNReal.div_le_div_right le_self_add _) hn

private theorem ennreal_add_iSup_of_monotone {g h : ℕ → ℝ≥0∞}
    (hg : Monotone g) (hh : Monotone h) :
    (⨆ n : ℕ, g n) + (⨆ n : ℕ, h n) = ⨆ n : ℕ, (g n + h n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ add_le_add (le_iSup g n) (le_iSup h n))
  rw [ENNReal.iSup_add]
  refine iSup_le fun m ↦ ?_
  rw [ENNReal.add_iSup]
  exact iSup_le fun n ↦ le_iSup_of_le (max m n)
    (add_le_add (hg (le_max_left m n)) (hh (le_max_right m n)))

private theorem ennreal_finset_sum_iSup_of_monotone {ι : Type*} (s : Finset ι)
    {f : ℕ → ι → ℝ≥0∞} (hf : ∀ i, Monotone (fun n ↦ f n i)) :
    ∑ i ∈ s, ⨆ n : ℕ, f n i = ⨆ n : ℕ, ∑ i ∈ s, f n i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih]
    have hsum_mono : Monotone (fun n ↦ ∑ i ∈ s, f n i) := fun _ _ hmn ↦
      Finset.sum_le_sum fun i _ ↦ hf i hmn
    rw [ennreal_add_iSup_of_monotone (hf a) hsum_mono]
    exact iSup_congr fun n ↦ (Finset.sum_insert ha).symm

/-- Monotone convergence theorem for `ℝ≥0∞`-valued `tsum`: for any index type `ι` and pointwise
monotone sequence `f : ℕ → ι → ℝ≥0∞`, `∑' i, ⨆ n, f n i = ⨆ n, ∑' i, f n i`. -/
theorem ennrealTsum_iSup_of_monotone {ι : Type*} {f : ℕ → ι → ℝ≥0∞}
    (hf : ∀ i : ι, Monotone (fun n ↦ f n i)) :
    ∑' i : ι, ⨆ n : ℕ, f n i = ⨆ n : ℕ, ∑' i : ι, f n i := by
  refine le_antisymm ?_ (iSup_le fun n ↦ tsum_le_tsum fun i ↦ le_iSup (fun m ↦ f m i) n)
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [ennreal_finset_sum_iSup_of_monotone s hf]
  exact iSup_le fun n ↦ le_iSup_of_le n (sum_le_tsum s)

/-- Generalized discrete Fatou lemma in `ℝ≥0∞` on an arbitrary index type `ι`. -/
theorem ennrealTsum_liminf_le_liminf_tsum {ι : Type*} (f : ℕ → ι → ℝ≥0∞) :
    ∑' i : ι, Filter.liminf (fun n ↦ f n i) atTop ≤
      Filter.liminf (fun n ↦ ∑' i : ι, f n i) atTop := by
  simp_rw [Filter.liminf_eq_iSup_iInf_of_nat]
  have hmono : ∀ i : ι, Monotone (fun k : ℕ ↦ ⨅ n : ℕ, ⨅ (_ : k ≤ n), f n i) :=
    fun i _ _ hk ↦ le_iInf fun n ↦ le_iInf fun hn ↦
      iInf_le_of_le n (iInf_le (fun _ ↦ f n i) (hk.trans hn))
  rw [ennrealTsum_iSup_of_monotone hmono]
  refine iSup_le fun k ↦ le_iSup_of_le k (le_iInf fun n ↦ le_iInf fun hn ↦ ?_)
  exact tsum_le_tsum fun i ↦ iInf_le_of_le n (iInf_le (fun _ ↦ f n i) hn)

private theorem ennreal_sub_iSup_eq_iInf_sub {α : Type*} [Nonempty α] {c : ℝ≥0∞}
    {w : α → ℝ≥0∞} (hc : c ≠ ⊤) (hw : ∀ a, w a ≤ c) :
    c - ⨆ a, w a = ⨅ a, (c - w a) := by
  refine le_antisymm (le_iInf fun a ↦ tsub_le_tsub_left (le_iSup w a) c) ?_
  have hsup_ne : (⨆ a, w a) ≠ ⊤ := ne_top_of_le_ne_top hc (iSup_le hw)
  rw [ENNReal.le_sub_iff_add_le_right hsup_ne (iSup_le hw), ENNReal.add_iSup]
  refine iSup_le fun a ↦ ?_
  exact (ENNReal.le_sub_iff_add_le_right (ne_top_of_le_ne_top hc (hw a)) (hw a)).mp
    (iInf_le (fun b ↦ c - w b) a)

private theorem ennreal_sub_iInf_eq_iSup_sub {α : Type*} {c : ℝ≥0∞}
    {v : α → ℝ≥0∞} : c - ⨅ a, v a = ⨆ a, (c - v a) := by
  refine le_antisymm ?_ (iSup_le fun a ↦ tsub_le_tsub_left (iInf_le v a) c)
  rw [tsub_le_iff_right]
  by_cases htop : (⨆ a, (c - v a)) = ⊤
  · rw [htop]; exact le_top
  · rw [ENNReal.add_iInf]
    exact le_iInf fun a ↦ le_trans le_tsub_add (by gcongr; exact le_iSup (fun b ↦ c - v b) a)

private theorem ennreal_liminf_sub_eq_sub_limsup {c : ℝ≥0∞} {u : ℕ → ℝ≥0∞}
    (hc : c ≠ ⊤) (hu : ∀ n, u n ≤ c) :
    Filter.liminf (fun n ↦ c - u n) atTop = c - Filter.limsup u atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.limsup_eq_iInf_iSup_of_nat]
  have hinner : ∀ k : ℕ, (⨅ n : ℕ, ⨅ (_ : k ≤ n), (c - u n)) =
      c - ⨆ n : ℕ, ⨆ (_ : k ≤ n), u n := by
    intro k
    have h1 : (⨅ n : ℕ, ⨅ (_ : k ≤ n), (c - u n)) = ⨅ n : {n : ℕ // k ≤ n}, (c - u n.1) := by
      simp [iInf_subtype]
    have h2 : (⨆ n : ℕ, ⨆ (_ : k ≤ n), u n) = ⨆ n : {n : ℕ // k ≤ n}, u n.1 := by
      simp [iSup_subtype]
    rw [h1, h2]
    have : Nonempty {n : ℕ // k ≤ n} := ⟨⟨k, le_rfl⟩⟩
    exact (ennreal_sub_iSup_eq_iInf_sub hc (fun n : {n : ℕ // k ≤ n} ↦ hu n.1)).symm
  simp_rw [hinner]
  exact ennreal_sub_iInf_eq_iSup_sub.symm

/-- Reverse Fatou lemma in `ℝ≥0∞` under summable domination `∑' i, g i ≠ ⊤`. -/
theorem ennrealLimsup_tsum_le_tsum_limsup {ι : Type*} {f : ℕ → ι → ℝ≥0∞} {g : ι → ℝ≥0∞}
    (hg : ∑' i : ι, g i ≠ ⊤) (hfg : ∀ n i, f n i ≤ g i) :
    Filter.limsup (fun n ↦ ∑' i : ι, f n i) atTop ≤
      ∑' i : ι, Filter.limsup (fun n ↦ f n i) atTop := by
  have hgi_ne : ∀ i : ι, g i ≠ ⊤ := fun i ↦ ne_top_of_le_ne_top hg (le_tsum g i)
  have hfatou := ennrealTsum_liminf_le_liminf_tsum (fun n i ↦ g i - f n i)
  have hls_le : ∀ i : ι, Filter.limsup (fun n ↦ f n i) atTop ≤ g i := fun i ↦
    Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ hfg n i)
  have hlhs : ∑' i : ι, Filter.liminf (fun n ↦ g i - f n i) atTop =
      (∑' i : ι, g i) - ∑' i : ι, Filter.limsup (fun n ↦ f n i) atTop := by
    simp_rw [fun i ↦ ennreal_liminf_sub_eq_sub_limsup (hgi_ne i) (fun n ↦ hfg n i)]
    have hadd :
        (∑' i : ι, (g i - Filter.limsup (fun n ↦ f n i) atTop)) +
          (∑' i : ι, Filter.limsup (fun n ↦ f n i) atTop) = ∑' i : ι, g i := by
      rw [← tsum_add]
      exact tsum_congr fun i ↦ tsub_add_cancel_of_le (hls_le i)
    exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top hg (tsum_le_tsum hls_le)) hadd
  have hrhs : Filter.liminf (fun n ↦ ∑' i : ι, (g i - f n i)) atTop =
      (∑' i : ι, g i) - Filter.limsup (fun n ↦ ∑' i : ι, f n i) atTop := by
    have hsub : ∀ n : ℕ, ∑' i : ι, (g i - f n i) = (∑' i : ι, g i) - ∑' i : ι, f n i := by
      intro n
      have hadd : (∑' i : ι, (g i - f n i)) + (∑' i : ι, f n i) = ∑' i : ι, g i := by
        rw [← tsum_add]
        exact tsum_congr fun i ↦ tsub_add_cancel_of_le (hfg n i)
      exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top hg (tsum_le_tsum (hfg n))) hadd
    simp_rw [hsub]
    exact ennreal_liminf_sub_eq_sub_limsup hg (fun n ↦ tsum_le_tsum (hfg n))
  rw [hlhs, hrhs] at hfatou
  have hsum_ls_le : Filter.limsup (fun n ↦ ∑' i : ι, f n i) atTop ≤ ∑' i : ι, g i :=
    Filter.limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ tsum_le_tsum (hfg n))
  have h1 : (∑' i : ι, g i) - (∑' i : ι, Filter.limsup (fun n ↦ f n i) atTop) +
      Filter.limsup (fun n ↦ ∑' i : ι, f n i) atTop ≤ ∑' i : ι, g i := by
    calc
      (∑' i : ι, g i) - (∑' i : ι, Filter.limsup (fun n ↦ f n i) atTop) +
          Filter.limsup (fun n ↦ ∑' i : ι, f n i) atTop
        ≤ (∑' i : ι, g i) - Filter.limsup (fun n ↦ ∑' i : ι, f n i) atTop +
            Filter.limsup (fun n ↦ ∑' i : ι, f n i) atTop := by gcongr
      _ = ∑' i : ι, g i := tsub_add_cancel_of_le hsum_ls_le
  have h3 : Filter.limsup (fun n ↦ ∑' i : ι, f n i) atTop ≤
      (∑' i : ι, g i) - ((∑' i : ι, g i) - ∑' i : ι, Filter.limsup (fun n ↦ f n i) atTop) :=
    (ENNReal.le_sub_iff_add_le_left (ne_top_of_le_ne_top hg tsub_le_self) tsub_le_self).mpr h1
  rwa [ENNReal.sub_sub_cancel hg (tsum_le_tsum hls_le)] at h3

/-- Discrete dominated convergence theorem for `ℝ≥0∞`-valued `tsum`. -/
theorem ennrealTsum_tendsto_of_dominated {ι : Type*} {f : ℕ → ι → ℝ≥0∞} {g h : ι → ℝ≥0∞}
    (hg : ∑' i : ι, g i ≠ ⊤) (hfg : ∀ n i, f n i ≤ g i)
    (htend : ∀ i : ι, Tendsto (fun n ↦ f n i) atTop (𝓝 (h i))) :
    Tendsto (fun n ↦ ∑' i : ι, f n i) atTop (𝓝 (∑' i : ι, h i)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · calc
      ∑' i : ι, h i = ∑' i : ι, Filter.liminf (fun n ↦ f n i) atTop :=
        tsum_congr fun i ↦ ((htend i).liminf_eq).symm
      _ ≤ Filter.liminf (fun n ↦ ∑' i : ι, f n i) atTop :=
        ennrealTsum_liminf_le_liminf_tsum f
  · calc
      Filter.limsup (fun n ↦ ∑' i : ι, f n i) atTop
        ≤ ∑' i : ι, Filter.limsup (fun n ↦ f n i) atTop :=
          ennrealLimsup_tsum_le_tsum_limsup hg hfg
      _ = ∑' i : ι, h i := tsum_congr fun i ↦ (htend i).limsup_eq

/-! ## Section 4: Modular / Quasimetric Unit Gauge Transformation `ennrealUnitGauge` -/

/-- The unit gauge transformation `x ↦ x / (1 + x)` on `ℝ≥0∞`, sending `⊤` to `1`. -/
noncomputable def ennrealUnitGauge (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then 1 else x / (1 + x)

/-- Definitional unfolding of `ennrealUnitGauge`. -/
theorem ennrealUnitGauge_def (x : ℝ≥0∞) :
    ennrealUnitGauge x = if x = ⊤ then 1 else x / (1 + x) := by
  rfl

/-- `ennrealUnitGauge 0 = 0`. -/
@[simp]
theorem ennrealUnitGauge_zero : ennrealUnitGauge 0 = 0 := by
  simp [ennrealUnitGauge]

/-- `ennrealUnitGauge ⊤ = 1`. -/
@[simp]
theorem ennrealUnitGauge_top : ennrealUnitGauge ⊤ = 1 := by
  simp [ennrealUnitGauge]

/-- `ennrealUnitGauge 1 = 2⁻¹`. -/
@[simp]
theorem ennrealUnitGauge_one : ennrealUnitGauge 1 = (2 : ℝ≥0∞)⁻¹ := by
  simp [ennrealUnitGauge, one_add_one_eq_two, one_div]

/-- Formula for `ennrealUnitGauge` on finite values. -/
theorem ennrealUnitGauge_of_ne_top {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    ennrealUnitGauge x = x / (1 + x) := by
  rw [ennrealUnitGauge_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hx

/-- Formula for `ennrealUnitGauge` on a coerced `r : ℝ≥0`. -/
@[simp]
theorem ennrealUnitGauge_coe (r : ℝ≥0) :
    ennrealUnitGauge (r : ℝ≥0∞) = (r : ℝ≥0∞) / (1 + (r : ℝ≥0∞)) :=
  ennrealUnitGauge_of_ne_top ENNReal.coe_ne_top

/-- Global rational-inversion identity `ennrealUnitGauge x = (1 + x⁻¹)⁻¹` valid for all
`x : ℝ≥0∞`, including `0` and `⊤`. -/
theorem ennrealUnitGauge_eq_inv_one_add_inv (x : ℝ≥0∞) :
    ennrealUnitGauge x = (1 + x⁻¹)⁻¹ := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hxtop : x = ⊤
    · subst hxtop; simp
    · rw [ennrealUnitGauge_of_ne_top hxtop, div_eq_mul_inv]
      have h1x0 : 1 + x ≠ 0 := by simp
      have h1xtop : 1 + x ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hxtop⟩
      have hprod : (1 + x⁻¹) * (x * (1 + x)⁻¹) = 1 := by
        calc
          (1 + x⁻¹) * (x * (1 + x)⁻¹) = ((1 + x⁻¹) * x) * (1 + x)⁻¹ := by rw [mul_assoc]
          _ = (x + x⁻¹ * x) * (1 + x)⁻¹ := by rw [add_mul, one_mul]
          _ = (1 + x) * (1 + x)⁻¹ := by rw [ENNReal.inv_mul_cancel hx0 hxtop, add_comm]
          _ = 1 := ENNReal.mul_inv_cancel h1x0 h1xtop
      have hnetop : 1 + x⁻¹ ≠ ⊤ := ENNReal.add_ne_top.mpr
        ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hx0⟩
      calc
        x * (1 + x)⁻¹ = (1 + x⁻¹)⁻¹ * ((1 + x⁻¹) * (x * (1 + x)⁻¹)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) hnetop, one_mul]
        _ = (1 + x⁻¹)⁻¹ := by rw [hprod, mul_one]

/-- `ennrealUnitGauge x ≤ 1` for every `x : ℝ≥0∞`. -/
theorem ennrealUnitGauge_le_one (x : ℝ≥0∞) : ennrealUnitGauge x ≤ 1 := by
  rw [ennrealUnitGauge_eq_inv_one_add_inv]
  exact ENNReal.inv_le_one.mpr le_self_add

/-- `ennrealUnitGauge x < 1` if and only if `x ≠ ⊤`. -/
theorem ennrealUnitGauge_lt_one_iff {x : ℝ≥0∞} : ennrealUnitGauge x < 1 ↔ x ≠ ⊤ := by
  by_cases hx : x = ⊤
  · simp [hx]
  · simp only [hx, ne_eq, not_false_eq_true, iff_true]
    rw [ennrealUnitGauge_of_ne_top hx]
    have h1xtop : 1 + x ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hx⟩
    rw [ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl h1xtop), one_mul, add_comm]
    exact ENNReal.lt_add_right hx one_ne_zero

/-- `ennrealUnitGauge x = 1` if and only if `x = ⊤`. -/
theorem ennrealUnitGauge_eq_one_iff {x : ℝ≥0∞} : ennrealUnitGauge x = 1 ↔ x = ⊤ :=
  ⟨fun h ↦ by by_contra hx; exact (ennrealUnitGauge_lt_one_iff.mpr hx).ne h, fun h ↦ by simp [h]⟩

/-- `ennrealUnitGauge x = 0` if and only if `x = 0`. -/
theorem ennrealUnitGauge_eq_zero_iff {x : ℝ≥0∞} : ennrealUnitGauge x = 0 ↔ x = 0 := by
  rw [ennrealUnitGauge_eq_inv_one_add_inv, ENNReal.inv_eq_zero, ENNReal.add_eq_top]
  simp

/-- `ennrealUnitGauge x ≤ x` for all `x : ℝ≥0∞`. -/
theorem ennrealUnitGauge_le_self (x : ℝ≥0∞) : ennrealUnitGauge x ≤ x := by
  by_cases hx : x = ⊤
  · simp [hx]
  · rw [ennrealUnitGauge_of_ne_top hx]
    exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' le_self_add)

/-- `ennrealUnitGauge` is strictly monotone on `ℝ≥0∞`. -/
theorem ennrealUnitGauge_strictMono : StrictMono ennrealUnitGauge := by
  intro x y hxy
  rw [ennrealUnitGauge_eq_inv_one_add_inv, ennrealUnitGauge_eq_inv_one_add_inv]
  exact ENNReal.inv_lt_inv.mpr
    (ENNReal.add_lt_add_left ENNReal.one_ne_top (ENNReal.inv_lt_inv.mpr hxy))

/-- `ennrealUnitGauge` is monotone on `ℝ≥0∞`. -/
theorem ennrealUnitGauge_mono : Monotone ennrealUnitGauge :=
  ennrealUnitGauge_strictMono.monotone

/-- Order reflection for `ennrealUnitGauge`. -/
@[simp]
theorem ennrealUnitGauge_le_iff {x y : ℝ≥0∞} :
    ennrealUnitGauge x ≤ ennrealUnitGauge y ↔ x ≤ y :=
  ennrealUnitGauge_strictMono.le_iff_le

/-- Strict order reflection for `ennrealUnitGauge`. -/
@[simp]
theorem ennrealUnitGauge_lt_iff {x y : ℝ≥0∞} :
    ennrealUnitGauge x < ennrealUnitGauge y ↔ x < y :=
  ennrealUnitGauge_strictMono.lt_iff_lt

/-- `ennrealUnitGauge` is injective. -/
theorem ennrealUnitGauge_injective : Function.Injective ennrealUnitGauge :=
  ennrealUnitGauge_strictMono.injective

/-- Subadditivity of `ennrealUnitGauge`: `g (x + y) ≤ g x + g y` for all `x y : ℝ≥0∞`. -/
theorem ennrealUnitGauge_add_le (x y : ℝ≥0∞) :
    ennrealUnitGauge (x + y) ≤ ennrealUnitGauge x + ennrealUnitGauge y := by
  by_cases hx : x = ⊤
  · subst hx; simp
  · by_cases hy : y = ⊤
    · subst hy; simp
    · rw [ennrealUnitGauge_of_ne_top (ENNReal.add_ne_top.mpr ⟨hx, hy⟩),
        ennrealUnitGauge_of_ne_top hx, ennrealUnitGauge_of_ne_top hy, ENNReal.add_div]
      refine add_le_add ?_ ?_
      · exact ENNReal.div_le_div_left
          (show 1 + x ≤ 1 + (x + y) by rw [← add_assoc]; exact le_self_add) x
      · exact ENNReal.div_le_div_left
          (show 1 + y ≤ 1 + (x + y) by
            calc 1 + y ≤ (1 + y) + x := le_self_add
            _ = 1 + (x + y) := by ring) y

/-- `ennrealUnitGauge` is continuous everywhere on `ℝ≥0∞` (including at `⊤`). -/
theorem ennrealUnitGauge_continuous : Continuous ennrealUnitGauge := by
  have heq : ennrealUnitGauge = fun x : ℝ≥0∞ ↦ (1 + x⁻¹)⁻¹ :=
    funext ennrealUnitGauge_eq_inv_one_add_inv
  rw [heq]
  fun_prop

/-- Inverse of `ennrealUnitGauge` on `Set.Icc (0 : ℝ≥0∞) 1`, sending `y < 1` to `y / (1 - y)` and
`y ≥ 1` to `⊤`. -/
noncomputable def ennrealUnitGaugeInv (y : ℝ≥0∞) : ℝ≥0∞ :=
  if 1 ≤ y then ⊤ else y / (1 - y)

/-- Definitional unfolding of `ennrealUnitGaugeInv`. -/
theorem ennrealUnitGaugeInv_def (y : ℝ≥0∞) :
    ennrealUnitGaugeInv y = if 1 ≤ y then ⊤ else y / (1 - y) := by
  rfl

/-- `ennrealUnitGaugeInv 0 = 0`. -/
@[simp]
theorem ennrealUnitGaugeInv_zero : ennrealUnitGaugeInv 0 = 0 := by
  simp [ennrealUnitGaugeInv]

/-- `ennrealUnitGaugeInv 1 = ⊤`. -/
@[simp]
theorem ennrealUnitGaugeInv_one : ennrealUnitGaugeInv 1 = ⊤ := by
  simp [ennrealUnitGaugeInv]

/-- Left inverse property: `ennrealUnitGaugeInv (ennrealUnitGauge x) = x` for all `x : ℝ≥0∞`. -/
@[simp]
theorem ennrealUnitGaugeInv_leftInverse (x : ℝ≥0∞) :
    ennrealUnitGaugeInv (ennrealUnitGauge x) = x := by
  by_cases hx : x = ⊤
  · subst hx; simp
  · have hlt : ennrealUnitGauge x < 1 := ennrealUnitGauge_lt_one_iff.mpr hx
    rw [ennrealUnitGaugeInv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hlt)),
      ennrealUnitGauge_of_ne_top hx]
    have h1x0 : 1 + x ≠ 0 := by simp
    have h1xtop : 1 + x ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hx⟩
    have hsub : 1 - x / (1 + x) = (1 + x)⁻¹ := by
      have hadd : (1 + x)⁻¹ + x / (1 + x) = 1 := by
        rw [← one_div, ← ENNReal.add_div, ENNReal.div_self h1x0 h1xtop]
      have hxdiv_ne : x / (1 + x) ≠ ⊤ :=
        ne_top_of_lt (lt_of_lt_of_le (by simpa [ennrealUnitGauge_of_ne_top hx] using hlt)
          (le_of_lt ENNReal.one_lt_top))
      exact (ENNReal.eq_sub_of_add_eq hxdiv_ne hadd).symm
    rw [hsub, div_eq_mul_inv, inv_inv, ENNReal.div_mul_cancel h1x0 h1xtop]

/-- Right inverse property: `ennrealUnitGauge (ennrealUnitGaugeInv y) = y` for all `y ≤ 1`. -/
theorem ennrealUnitGaugeInv_rightInverse {y : ℝ≥0∞} (hy : y ≤ 1) :
    ennrealUnitGauge (ennrealUnitGaugeInv y) = y := by
  by_cases hy1 : y = 1
  · subst hy1; simp
  · have hlt : y < 1 := lt_of_le_of_ne hy hy1
    rw [ennrealUnitGaugeInv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hlt))]
    have h1y_ne0 : 1 - y ≠ 0 := (tsub_pos_of_lt hlt).ne'
    have h1y_netop : 1 - y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have hy_netop : y ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt (le_of_lt ENNReal.one_lt_top))
    rw [ennrealUnitGauge_of_ne_top (ENNReal.div_ne_top hy_netop h1y_ne0)]
    have hden : 1 + y / (1 - y) = (1 - y)⁻¹ := by
      calc
        1 + y / (1 - y) = (1 - y) / (1 - y) + y / (1 - y) := by
          rw [ENNReal.div_self h1y_ne0 h1y_netop]
        _ = (1 - y + y) / (1 - y) := ENNReal.add_div.symm
        _ = 1 / (1 - y) := by rw [tsub_add_cancel_of_le hy]
        _ = (1 - y)⁻¹ := one_div _
    rw [hden, div_eq_mul_inv, inv_inv, ENNReal.div_mul_cancel h1y_ne0 h1y_netop]

/-- Order isomorphism `ℝ≥0∞ ≃o Set.Icc (0 : ℝ≥0∞) 1` induced by `ennrealUnitGauge`. -/
noncomputable def ennrealUnitGaugeOrderIso : ℝ≥0∞ ≃o Set.Icc (0 : ℝ≥0∞) 1 where
  toFun x := ⟨ennrealUnitGauge x, zero_le, ennrealUnitGauge_le_one x⟩
  invFun y := ennrealUnitGaugeInv y.1
  left_inv x := ennrealUnitGaugeInv_leftInverse x
  right_inv y := Subtype.ext (ennrealUnitGaugeInv_rightInverse y.2.2)
  map_rel_iff' := by
    intro x y
    change ennrealUnitGauge x ≤ ennrealUnitGauge y ↔ x ≤ y
    exact ennrealUnitGauge_le_iff

/-- Forward evaluation of `ennrealUnitGaugeOrderIso`. -/
@[simp]
theorem ennrealUnitGaugeOrderIso_apply (x : ℝ≥0∞) :
    (ennrealUnitGaugeOrderIso x : ℝ≥0∞) = ennrealUnitGauge x := by
  rfl

/-- Inverse evaluation of `ennrealUnitGaugeOrderIso`. -/
@[simp]
theorem ennrealUnitGaugeOrderIso_symm_apply (y : Set.Icc (0 : ℝ≥0∞) 1) :
    ennrealUnitGaugeOrderIso.symm y = ennrealUnitGaugeInv y.1 := by
  rfl

/-- Homeomorphism `ℝ≥0∞ ≃ₜ Set.Icc (0 : ℝ≥0∞) 1` induced by `ennrealUnitGauge`. -/
noncomputable def ennrealUnitGaugeHomeomorph : ℝ≥0∞ ≃ₜ Set.Icc (0 : ℝ≥0∞) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := ennrealUnitGaugeOrderIso.toEquiv)
    (ennrealUnitGauge_continuous.subtype_mk fun x ↦ ⟨zero_le, ennrealUnitGauge_le_one x⟩)

/-- Forward evaluation of `ennrealUnitGaugeHomeomorph`. -/
@[simp]
theorem ennrealUnitGaugeHomeomorph_apply (x : ℝ≥0∞) :
    (ennrealUnitGaugeHomeomorph x : ℝ≥0∞) = ennrealUnitGauge x := by
  rfl

/-- Inverse evaluation of `ennrealUnitGaugeHomeomorph`. -/
@[simp]
theorem ennrealUnitGaugeHomeomorph_symm_apply (y : Set.Icc (0 : ℝ≥0∞) 1) :
    ennrealUnitGaugeHomeomorph.symm y = ennrealUnitGaugeInv y.1 := by
  rfl

/-- Preservation of quasimetric triangle inequalities under `ennrealUnitGauge`. -/
theorem ennrealUnitGauge_triangle {α : Type*} {d : α → α → ℝ≥0∞}
    (htri : ∀ x y z : α, d x z ≤ d x y + d y z) (x y z : α) :
    ennrealUnitGauge (d x z) ≤ ennrealUnitGauge (d x y) + ennrealUnitGauge (d y z) :=
  (ennrealUnitGauge_mono (htri x y z)).trans (ennrealUnitGauge_add_le (d x y) (d y z))

/-- Bounded pseudometric triangle inequality for `(x, y) ↦ ennrealUnitGauge (edist x y)` on any
`PseudoEMetricSpace`. -/
theorem ennrealUnitGauge_edist_triangle {α : Type*} [PseudoEMetricSpace α] (x y z : α) :
    ennrealUnitGauge (edist x z) ≤
      ennrealUnitGauge (edist x y) + ennrealUnitGauge (edist y z) :=
  ennrealUnitGauge_triangle edist_triangle x y z

/-! ## Section 5: Non-Degenerate Witnesses and Sharpness Examples -/

/-- Explicit witness for `ennrealDyadicTrunc` at `3 / 2`: at `n = 0` it strictly undershoots
(`1 < 3 / 2`), and at `n = 1` it recovers `3 / 2` exactly. -/
theorem ennrealDyadicTrunc_witness_three_halves :
    ennrealDyadicTrunc 0 ((3 : ℝ≥0∞) / 2) = 1 ∧
      ennrealDyadicTrunc 0 ((3 : ℝ≥0∞) / 2) < (3 : ℝ≥0∞) / 2 ∧
      ennrealDyadicTrunc 1 ((3 : ℝ≥0∞) / 2) = (3 : ℝ≥0∞) / 2 := by
  have h32 : ((3 : ℝ≥0∞) / 2) = (((3 : ℝ≥0) / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have hfl0 : Nat.floor ((2 : ℝ≥0) ^ 0 * ((3 : ℝ≥0) / 2)) = 1 := by
    rw [Nat.floor_eq_iff zero_le, pow_zero, one_mul]
    exact ⟨(le_div_iff₀ (by norm_num)).mpr (by norm_num),
      (div_lt_iff₀ (by norm_num)).mpr (by norm_num)⟩
  have hfl1 : Nat.floor ((2 : ℝ≥0) ^ 1 * ((3 : ℝ≥0) / 2)) = 3 := by
    rw [Nat.floor_eq_iff zero_le]; norm_num
  have h0 : ennrealDyadicTrunc 0 ((3 : ℝ≥0∞) / 2) = 1 := by
    rw [h32, ennrealDyadicTrunc_coe, hfl0]; norm_num
  have h1 : ennrealDyadicTrunc 1 ((3 : ℝ≥0∞) / 2) = (3 : ℝ≥0∞) / 2 := by
    conv_lhs => rw [h32]
    rw [ennrealDyadicTrunc_coe, hfl1]
    simp only [pow_one, Nat.cast_ofNat]
    refine min_eq_right ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  refine ⟨h0, ?_, h1⟩
  rw [h0, ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
  norm_num

/-- Explicit witness for `ennrealDyadicTrunc` at `⊤`: `ennrealDyadicTrunc n ⊤ = 2 ^ n` with
supremum `⊤`. -/
theorem ennrealDyadicTrunc_witness_top :
    (∀ n : ℕ, ennrealDyadicTrunc n ⊤ = (2 : ℝ≥0∞) ^ n) ∧
      (⨆ n : ℕ, ennrealDyadicTrunc n ⊤) = ⊤ :=
  ⟨ennrealDyadicTrunc_top, ennrealDyadicTrunc_monotone_iSup ⊤⟩

/-- Explicit non-trivial finite subadditive witness `a n = 2 * n + 1` (for `n ≥ 1`, `a 0 = 0`),
with exact Fekete limit `2`. -/
theorem ennrealSubadditive_witness_linear_shift :
    let a : ℕ → ℝ≥0∞ := fun n ↦ if n = 0 then 0 else 2 * (n : ℝ≥0∞) + 1
    Subadditive a ∧
      (⨅ n : ℕ+, a n / (n : ℝ≥0∞)) = 2 ∧
      Tendsto (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop (𝓝 2) := by
  intro a
  have hsub : Subadditive a := by
    intro m n
    by_cases hm : m = 0
    · subst hm; simp [a]
    · by_cases hn : n = 0
      · subst hn; simp [a]
      · have hmn : m + n ≠ 0 := by omega
        simp only [a, hm, hn, hmn, ↓reduceIte, Nat.cast_add]
        calc
          2 * ((m : ℝ≥0∞) + (n : ℝ≥0∞)) + 1 = 2 * (m : ℝ≥0∞) + 2 * (n : ℝ≥0∞) + 1 := by ring
          _ ≤ 2 * (m : ℝ≥0∞) + 2 * (n : ℝ≥0∞) + 1 + 1 := le_self_add
          _ = (2 * (m : ℝ≥0∞) + 1) + (2 * (n : ℝ≥0∞) + 1) := by ring
  have hfin : ∀ n : ℕ, 1 ≤ n → a n ≠ ⊤ := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    simp only [a, hn0, ↓reduceIte]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top n), ENNReal.one_ne_top⟩
  have hdiv : ∀ n : ℕ, 1 ≤ n → a n / (n : ℝ≥0∞) = 2 + (n : ℝ≥0∞)⁻¹ := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    simp only [a, hn0, ↓reduceIte]
    rw [ENNReal.add_div,
      ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr hn0) (ENNReal.natCast_ne_top n), one_div]
  have htend2 : Tendsto (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop (𝓝 2) := by
    have hbase : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞) + (n : ℝ≥0∞)⁻¹) atTop (𝓝 (2 + 0)) :=
      tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero
    rw [add_zero] at hbase
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hdiv n hn).symm
  exact ⟨hsub, tendsto_nhds_unique (ennrealSubadditive_feketeLimit_of_finite hsub hfin) htend2,
    htend2⟩

/-- Sharpness witness for the dichotomy hypothesis in `ennrealSubadditive_feketeLimit`:
the parity sequence `a n = 0` for even `n` and `⊤` for odd `n` is globally subadditive,
has `⨅ n : ℕ+, a n / n = 0`, yet `a n / n` fails to converge in `ℝ≥0∞`. -/
theorem ennrealSubadditive_not_tendsto_even_odd_witness :
    let a : ℕ → ℝ≥0∞ := fun n ↦ if Even n then 0 else ⊤
    Subadditive a ∧
      (⨅ n : ℕ+, a n / (n : ℝ≥0∞)) = 0 ∧
      ¬ Tendsto (fun n : ℕ ↦ a n / (n : ℝ≥0∞)) atTop (𝓝 (⨅ n : ℕ+, a n / (n : ℝ≥0∞))) := by
  intro a
  have hsub : Subadditive a := by
    intro m n
    by_cases hm : Even m
    · by_cases hn : Even n
      · simp [a, hm, hn, hm.add hn]
      · simp [a, hm, hn]
    · simp [a, hm]
  have hiInf : (⨅ n : ℕ+, a n / (n : ℝ≥0∞)) = 0 := by
    refine le_antisymm ?_ zero_le
    refine (iInf_le (fun n : ℕ+ ↦ a n / (n : ℝ≥0∞)) ⟨2, by omega⟩).trans ?_
    have hev2 : Even (2 : ℕ) := ⟨1, rfl⟩
    simp [a, hev2]
  refine ⟨hsub, hiInf, ?_⟩
  rw [hiInf]
  intro htend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds one_pos))
  have hodd : ¬ Even (2 * N + 1) := by rintro ⟨k, hk⟩; omega
  have hlt := hN (2 * N + 1) (by omega)
  simp only [a, hodd, ↓reduceIte] at hlt
  rw [ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top (2 * N + 1))] at hlt
  exact not_lt_of_ge le_top hlt

/-- Explicit non-trivial Cauchy-product witness using the geometric series `∑' i, (2⁻¹)^i = 2`:
`∑' k, ((k + 1 : ℕ) : ℝ≥0∞) * (2⁻¹) ^ k = 4`. -/
theorem ennrealTsum_cauchy_geometric_witness :
    (∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ i) * (∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ j) = 4 ∧
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k = 4 := by
  have hgeom : ∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ i = 2 := by
    rw [ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      have hadd : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
        rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]
      exact (ENNReal.eq_sub_of_add_eq (by simp) hadd).symm
    rw [hsub, inv_inv]
  have hprod : (∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ i) * (∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ j) = 4 := by
    rw [hgeom]; norm_num
  refine ⟨hprod, ?_⟩
  rw [← hprod, ennrealTsum_mul_tsum_cauchy]
  refine tsum_congr fun k ↦ ?_
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (2 : ℝ≥0∞)⁻¹ ^ i * (2 : ℝ≥0∞)⁻¹ ^ (k - i) = (2 : ℝ≥0∞)⁻¹ ^ k := fun i hi ↦ by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Explicit strict-inequality witness for the discrete Fatou lemma via escaping unit mass
`f n i = if i = n then 1 else 0`: `∑' i, liminf (f · i) = 0 < 1 = liminf (∑' i, f · i)`. -/
theorem ennrealFatou_strict_inequality_witness :
    let f : ℕ → ℕ → ℝ≥0∞ := fun n i ↦ if i = n then 1 else 0
    (∑' i : ℕ, Filter.liminf (fun n ↦ f n i) atTop) = 0 ∧
      Filter.liminf (fun n ↦ ∑' i : ℕ, f n i) atTop = 1 ∧
      (∑' i : ℕ, Filter.liminf (fun n ↦ f n i) atTop) <
        Filter.liminf (fun n ↦ ∑' i : ℕ, f n i) atTop := by
  intro f
  have hpt : ∀ i : ℕ, Filter.liminf (fun n ↦ f n i) atTop = 0 := fun i ↦ by
    have htend : Tendsto (fun n ↦ f n i) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (i + 1)] with n hn
      simp [f, show i ≠ n by omega]
    exact htend.liminf_eq
  have hlhs : (∑' i : ℕ, Filter.liminf (fun n ↦ f n i) atTop) = 0 := by simp [hpt]
  have hrhs : Filter.liminf (fun n ↦ ∑' i : ℕ, f n i) atTop = 1 := by
    simp [show ∀ n : ℕ, (∑' i : ℕ, f n i) = 1 from fun n ↦ by simp [f]]
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; exact one_pos⟩

/-- Explicit non-degenerate witness for strict subadditivity of `ennrealUnitGauge`:
`ennrealUnitGauge 2 = 2 / 3 < 1 = ennrealUnitGauge 1 + ennrealUnitGauge 1`. -/
theorem ennrealUnitGauge_strict_subadditivity_witness :
    ennrealUnitGauge 2 = (2 : ℝ≥0∞) / 3 ∧
      ennrealUnitGauge (1 + 1) < ennrealUnitGauge 1 + ennrealUnitGauge 1 := by
  have h2 : ennrealUnitGauge 2 = (2 : ℝ≥0∞) / 3 := by
    rw [ennrealUnitGauge_of_ne_top ENNReal.ofNat_ne_top]; norm_num
  have h11 : ennrealUnitGauge 1 + ennrealUnitGauge 1 = 1 := by
    rw [ennrealUnitGauge_one, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]
  refine ⟨h2, ?_⟩
  rw [one_add_one_eq_two, h2, h11,
    ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
  norm_num

end

end ENNReal
