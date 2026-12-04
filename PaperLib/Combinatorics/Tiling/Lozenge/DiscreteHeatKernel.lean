module

public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Lagrange

/-!
# Discrete Heat Kernel, Complex Gamma Kernels, and Contour Integral Evaluation

This module develops the discrete Pascal heat kernel `discreteHeatKernel`, the complex Gamma
kernels `gammaKernelP` and `gammaKernelQ` for planar lozenge tilings, their forward/backward
recursions, rational simplification, pole/zero classification, holomorphicity, large-`|z|`
decay, and exact vertical-line Bromwich contour evaluation via partial fractions and the
Chu–Vandermonde identity:

1. **Discrete heat kernel**: defines `discreteHeatKernel ds dx` as $\binom{ds}{dx}$ for
   $0 \le ds, 0 \le dx$ and $0$ otherwise, and proves the unconditional discrete Green identity
   `discreteHeatKernel_pascal` across all $(x, s, y, t) \in \mathbb{Z}^4$.
2. **Complex Gamma kernels $P_m(w, x)$ and $Q_m(z, y)$**: defines `gammaKernelP` and
   `gammaKernelQ`, bridges `gammaKernelP` at integer differences to `discreteHeatKernel`, and
   proves the forward and backward heat-type recursions (`gammaKernelP_succ`,
   `gammaKernelQ_succ`).
3. **Rational representation, poles/zeros, holomorphicity, and asymptotics**: simplifies
   `gammaKernelP ns z nx * gammaKernelQ nt z ny` into the explicit rational function
   `integrandRational ns nt nx ny z` away from the Gamma-pole cancellation rays, classifies
   poles and zeros across all four regimes of $(nx \ge ny)$ and $(ny - nt \ge nx - ns)$, proves
   holomorphicity away from `[nx - ns, ny - nt] ∪ [ny, nx]`, and proves $O(\|z\|^{nt - ns - 2})$
   decay as $\|z\| \to \infty$ (hence $O(\|z\|^{-2})$ and `Complex.VerticalIntegrable` when
   $nt \le ns$).
4. **Vertical-line integral evaluation**: evaluates `verticalLineIntegral E` of
   `gammaKernelP ns z nx * gammaKernelQ nt z ny` for $1 \le nt \le ns$ and
   $\max(nx - ns, ny - nt) < E < \min(nx, ny)$, obtaining $\mathbf{1}_{nx \ge ny}
   \binom{ns - nt}{nx - ny}$ via Lagrange partial fractions, elementary Cauchy vertical
   integrals, and the alternating Chu–Vandermonde identity.

## Main declarations

- `Combinatorics.LozengeTiling.discreteHeatKernel`,
  `Combinatorics.LozengeTiling.discreteHeatKernel_pascal`: binomial discrete heat kernel and
  unconditional Green/Pascal identity.
- `Combinatorics.LozengeTiling.gammaKernelP`, `Combinatorics.LozengeTiling.gammaKernelQ`,
  `Combinatorics.LozengeTiling.gammaKernelP_succ`,
  `Combinatorics.LozengeTiling.gammaKernelQ_succ`: complex Gamma kernels and forward/backward
  recursions.
- `Combinatorics.LozengeTiling.integrandRational`,
  `Combinatorics.LozengeTiling.poleFinset`,
  `Combinatorics.LozengeTiling.gammaKernelP_mul_gammaKernelQ_eq_rational`,
  `Combinatorics.LozengeTiling.differentiableOn_integrandRational`,
  `Combinatorics.LozengeTiling.differentiableOn_gammaKernelP_mul_gammaKernelQ`,
  `Combinatorics.LozengeTiling.isBigO_integrandRational`,
  `Combinatorics.LozengeTiling.isBigO_gammaKernelP_mul_gammaKernelQ`: rational simplification,
  pole/zero classification, holomorphicity, and large-`|z|` bounds.
- `Combinatorics.LozengeTiling.verticalLineIntegral_gammaKernelP_mul_gammaKernelQ`: exact
  Bromwich vertical-line evaluation via Chu–Vandermonde.

## Totalization notes

In `Complex.Gamma`, non-positive integer poles are totalized to `0`. Consequently, the raw
Gamma product `gammaKernelP ns z nx * gammaKernelQ nt z ny` vanishes at the integer points where
both numerator and denominator Gamma arguments lie in `-ℕ` (outside `[nx - ns, ny - nt] ∪
[ny, nx]`), whereas its analytic rational form `integrandRational` is holomorphic away from the
two pole intervals `[nx - ns, ny - nt]` and `[ny, nx]` and agrees with the Gamma product away from
those cancellation rays (in particular everywhere off `ℝ` and on the vertical integration strip).
-/

@[expose] public section

namespace Combinatorics.LozengeTiling

open Complex MeasureTheory Filter Set Topology Asymptotics Polynomial Bornology
open scoped BigOperators

/-! ### 1. Discrete heat kernel and unconditional Green/Pascal identity -/

/-- The discrete Pascal heat kernel $\binom{ds}{dx}$ supported on $0 \le ds$ and $0 \le dx$,
returning $0$ outside that range (and when $ds < dx$). -/
def discreteHeatKernel (ds dx : ℤ) : ℤ :=
  if 0 ≤ ds ∧ 0 ≤ dx then (ds.toNat.choose dx.toNat : ℤ) else 0

/-- Definitional unfolding of `discreteHeatKernel`. -/
lemma discreteHeatKernel_def (ds dx : ℤ) :
    discreteHeatKernel ds dx =
      if 0 ≤ ds ∧ 0 ≤ dx then (ds.toNat.choose dx.toNat : ℤ) else 0 := rfl

@[simp, grind =]
lemma discreteHeatKernel_of_neg_left {ds dx : ℤ} (h : ds < 0) : discreteHeatKernel ds dx = 0 := by
  simp [discreteHeatKernel_def, not_le.mpr h]

@[simp, grind =]
lemma discreteHeatKernel_of_neg_right {ds dx : ℤ} (h : dx < 0) : discreteHeatKernel ds dx = 0 := by
  simp [discreteHeatKernel_def, not_le.mpr h]

@[simp, grind =]
lemma discreteHeatKernel_of_lt {ds dx : ℤ} (h : ds < dx) : discreteHeatKernel ds dx = 0 := by
  rw [discreteHeatKernel_def]; split_ifs
  · simp [Nat.choose_eq_zero_of_lt (by omega : ds.toNat < dx.toNat)]
  · rfl

/-- `discreteHeatKernel 0 0 = 1`. -/
lemma discreteHeatKernel_zero_zero : discreteHeatKernel 0 0 = 1 := by
  simp [discreteHeatKernel_def]

@[simp, grind =]
lemma discreteHeatKernel_zero_left {dx : ℤ} :
    discreteHeatKernel 0 dx = if dx = 0 then 1 else 0 := by
  rcases lt_trichotomy dx 0 with h | rfl | h
  · simp [h, h.ne]
  · simp [discreteHeatKernel_zero_zero]
  · simp [h, h.ne']

@[simp, grind =]
lemma discreteHeatKernel_natCast (n k : ℕ) : discreteHeatKernel n k = (n.choose k : ℤ) := by
  simp [discreteHeatKernel_def]

/-- Nonnegativity of `discreteHeatKernel`. -/
lemma discreteHeatKernel_nonneg (ds dx : ℤ) : 0 ≤ discreteHeatKernel ds dx := by
  rw [discreteHeatKernel_def]; split_ifs <;> positivity

/-- Difference form of the discrete heat-kernel Green identity. -/
lemma discreteHeatKernel_pascal_diff (ds dx : ℤ) :
    discreteHeatKernel ds dx - discreteHeatKernel (ds - 1) dx -
        discreteHeatKernel (ds - 1) (dx - 1) = if ds = 0 ∧ dx = 0 then 1 else 0 := by
  rcases lt_trichotomy ds 0 with hds | rfl | hds
  · simp [hds, (by omega : ds - 1 < 0), hds.ne]
  · simp [discreteHeatKernel_zero_left]
  · simp only [hds.ne', false_and, ↓reduceIte]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ds = n + 1 := ⟨(ds - 1).toNat, by omega⟩
    rw [hn, show ((n : ℤ) + 1) - 1 = n by omega,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
    rcases lt_trichotomy dx 0 with hdx | rfl | hdx
    · simp [hdx, (by omega : dx - 1 < 0)]
    · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, discreteHeatKernel_natCast,
        discreteHeatKernel_natCast, Nat.choose_zero_right, Nat.choose_zero_right]
      norm_num
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, dx = k + 1 := ⟨(dx - 1).toNat, by omega⟩
      rw [hk, show ((k : ℤ) + 1) - 1 = k by omega,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega]
      norm_cast
      simp only [discreteHeatKernel_natCast]
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
      push_cast; ring

/-- **Unconditional discrete heat-kernel Green identity**: for all `x s y t : ℤ`,
`K(s - t, x - y) - K(s - 1 - t, x - y) - K(s - 1 - t, x - 1 - y) = δ_{(x,s)=(y,t)}`. -/
theorem discreteHeatKernel_pascal (x s y t : ℤ) :
    discreteHeatKernel (s - t) (x - y) - discreteHeatKernel (s - 1 - t) (x - y) -
        discreteHeatKernel (s - 1 - t) (x - 1 - y) =
      if x = y ∧ s = t then 1 else 0 := by
  rw [show s - 1 - t = (s - t) - 1 by ring, show x - 1 - y = (x - y) - 1 by ring,
    discreteHeatKernel_pascal_diff]
  congr 1; exact propext ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩

/-! ### 2. Complex Gamma kernels `gammaKernelP` and `gammaKernelQ` and heat recursions -/

/-- Forward complex binomial Gamma kernel
$P_m(w, x) = \frac{\Gamma(m + 1)}{\Gamma(x - w + 1) \Gamma(w - (x - m) + 1)}$. -/
noncomputable def gammaKernelP (m : ℕ) (w x : ℂ) : ℂ :=
  Complex.Gamma ((m : ℂ) + 1) /
    (Complex.Gamma (x - w + 1) * Complex.Gamma (w - (x - (m : ℂ)) + 1))

/-- Definitional unfolding of `gammaKernelP`. -/
lemma gammaKernelP_def (m : ℕ) (w x : ℂ) :
    gammaKernelP m w x = Complex.Gamma ((m : ℂ) + 1) /
      (Complex.Gamma (x - w + 1) * Complex.Gamma (w - (x - (m : ℂ)) + 1)) := rfl

/-- Backward complex Gamma kernel
$Q_m(z, y) = \frac{\Gamma(y - z) \Gamma(z - (y - m))}{\Gamma(m)}$. -/
noncomputable def gammaKernelQ (m : ℕ) (z y : ℂ) : ℂ :=
  Complex.Gamma (y - z) * Complex.Gamma (z - (y - (m : ℂ))) / Complex.Gamma m

/-- Definitional unfolding of `gammaKernelQ`. -/
lemma gammaKernelQ_def (m : ℕ) (z y : ℂ) :
    gammaKernelQ m z y =
      Complex.Gamma (y - z) * Complex.Gamma (z - (y - (m : ℂ))) / Complex.Gamma m := rfl

@[simp, grind =]
lemma gammaKernelQ_zero (z y : ℂ) : gammaKernelQ 0 z y = 0 := by simp [gammaKernelQ_def]

/-- Evaluation of `gammaKernelP m w x` at integer offset `x - w = k`: equals
`(discreteHeatKernel m k : ℂ)` unconditionally for all `k : ℤ`. -/
theorem gammaKernelP_of_sub_eq_intCast (m : ℕ) {w x : ℂ} {k : ℤ} (hk : x - w = k) :
    gammaKernelP m w x = (discreteHeatKernel m k : ℂ) := by
  rw [gammaKernelP_def, show x - w + 1 = ((k + 1 : ℤ) : ℂ) by rw [hk]; push_cast; ring,
    show w - (x - (m : ℂ)) + 1 = (((m : ℤ) - k + 1 : ℤ) : ℂ) by
      have : w - (x - (m : ℂ)) + 1 = (m : ℂ) - (x - w) + 1 := by ring
      rw [this, hk]; push_cast; ring]
  rcases lt_or_ge k 0 with hkneg | hk0
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, k + 1 = -(r : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    rw [hr, Int.cast_neg, Int.cast_natCast, Complex.Gamma_neg_nat_eq_zero, zero_mul, div_zero,
      discreteHeatKernel_of_neg_right hkneg, Int.cast_zero]
  · rcases lt_or_ge (m : ℤ) k with hmk | hkm
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, (m : ℤ) - k + 1 = -(r : ℤ) := ⟨(k - m - 1).toNat, by omega⟩
      rw [hr, Int.cast_neg, Int.cast_natCast, Complex.Gamma_neg_nat_eq_zero, mul_zero, div_zero,
        discreteHeatKernel_of_lt hmk, Int.cast_zero]
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
      rw [show (((j : ℤ) + 1 : ℤ) : ℂ) = ((j : ℂ) + 1) by push_cast; ring,
        show (((m : ℤ) - (j : ℤ) + 1 : ℤ) : ℂ) = (((m - j : ℕ) : ℂ) + 1) by
          rw [show (m : ℤ) - (j : ℤ) + 1 = ((m - j : ℕ) : ℤ) + 1 by omega]; push_cast; ring,
        Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
        Complex.Gamma_nat_eq_factorial, discreteHeatKernel_natCast]
      have hden : (j.factorial : ℂ) * ((m - j).factorial : ℂ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      exact div_eq_of_eq_mul hden (by exact_mod_cast (by
        rw [← mul_assoc]
        exact (Nat.choose_mul_factorial_mul_factorial (by exact_mod_cast hkm : j ≤ m)).symm))

/-- **Forward heat-type recursion for `gammaKernelP`** (unconditional on all of `ℂ`):
$P_{m + 1}(w, x) = P_m(w, x) + P_m(w, x - 1)$. -/
theorem gammaKernelP_succ (m : ℕ) (w x : ℂ) :
    gammaKernelP (m + 1) w x = gammaKernelP m w x + gammaKernelP m w (x - 1) := by
  set u : ℂ := x - w + 1; set v : ℂ := w - (x - (m : ℂ)) + 1
  have hGm : Complex.Gamma (((m + 1 : ℕ) : ℂ) + 1) =
      ((m : ℂ) + 1) * Complex.Gamma ((m : ℂ) + 1) := by
    rw [Nat.cast_succ, Complex.Gamma_add_one _ (by exact_mod_cast Nat.succ_ne_zero m)]
  have hv1 := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one v
  have hu1 : (Complex.Gamma (u - 1))⁻¹ = (u - 1) * (Complex.Gamma u)⁻¹ := by
    simpa [sub_add_cancel] using Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (u - 1)
  rw [gammaKernelP_def, gammaKernelP_def, gammaKernelP_def, hGm,
    show w - (x - ((m + 1 : ℕ) : ℂ)) + 1 = v + 1 by simp only [v, Nat.cast_succ]; ring,
    show (x - 1) - w + 1 = u - 1 by simp only [u]; ring,
    show w - ((x - 1) - (m : ℂ)) + 1 = v + 1 by simp only [v]; ring]
  simp only [div_eq_mul_inv, mul_inv]
  calc ((m : ℂ) + 1) * Complex.Gamma ((m : ℂ) + 1) *
        ((Complex.Gamma u)⁻¹ * (Complex.Gamma (v + 1))⁻¹)
      = (v + (u - 1)) * Complex.Gamma ((m : ℂ) + 1) *
          ((Complex.Gamma u)⁻¹ * (Complex.Gamma (v + 1))⁻¹) := by
        rw [show v + (u - 1) = (m : ℂ) + 1 by simp only [u, v]; ring]
    _ = Complex.Gamma ((m : ℂ) + 1) * ((Complex.Gamma u)⁻¹ * (v * (Complex.Gamma (v + 1))⁻¹)) +
          Complex.Gamma ((m : ℂ) + 1) *
            (((u - 1) * (Complex.Gamma u)⁻¹) * (Complex.Gamma (v + 1))⁻¹) := by ring
    _ = _ := by rw [← hv1, ← hu1]

/-- Strengthened backward heat-type recursion for `gammaKernelQ` requiring only nonvanishing of
`y - z` and `z - (y - m)`. -/
theorem gammaKernelQ_succ_of_ne_zero {m : ℕ} (hm : 1 ≤ m) {z y : ℂ}
    (hyz : y - z ≠ 0) (hzy : z - (y - (m : ℂ)) ≠ 0) :
    gammaKernelQ m z y = gammaKernelQ (m + 1) z y + gammaKernelQ (m + 1) z (y + 1) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [gammaKernelQ_def, gammaKernelQ_def, gammaKernelQ_def,
    show Complex.Gamma ((m + 1 : ℕ) : ℂ) = (m : ℂ) * Complex.Gamma m by
      rw [Nat.cast_succ, Complex.Gamma_add_one _ hm0],
    show z - (y - ((m + 1 : ℕ) : ℂ)) = (z - (y - (m : ℂ))) + 1 by push_cast; ring,
    show z - ((y + 1) - ((m + 1 : ℕ) : ℂ)) = z - (y - (m : ℂ)) by push_cast; ring,
    show (y + 1) - z = (y - z) + 1 by ring,
    Complex.Gamma_add_one _ hzy, Complex.Gamma_add_one _ hyz]
  calc Complex.Gamma (y - z) * Complex.Gamma (z - (y - (m : ℂ))) / Complex.Gamma m
      = ((z - (y - (m : ℂ))) + (y - z)) *
          (Complex.Gamma (y - z) * Complex.Gamma (z - (y - (m : ℂ)))) /
          ((m : ℂ) * Complex.Gamma m) := by
        rw [show (z - (y - (m : ℂ))) + (y - z) = (m : ℂ) by ring, mul_div_mul_left _ _ hm0]
    _ = _ := by ring

/-- **Backward heat-type recursion for `gammaKernelQ`**: for $m \ge 1$ and $y - z, z - (y - m)
\notin -\mathbb{N}$, $Q_m(z, y) = Q_{m + 1}(z, y) + Q_{m + 1}(z, y + 1)$. -/
theorem gammaKernelQ_succ {m : ℕ} (hm : 1 ≤ m) {z y : ℂ}
    (hyz : ∀ k : ℕ, y - z ≠ -(k : ℂ)) (hzy : ∀ k : ℕ, z - (y - (m : ℂ)) ≠ -(k : ℂ)) :
    gammaKernelQ m z y = gammaKernelQ (m + 1) z y + gammaKernelQ (m + 1) z (y + 1) :=
  gammaKernelQ_succ_of_ne_zero hm (by simpa using hyz 0) (by simpa using hzy 0)

/-! ### 3. Rational representation, poles/zeros, holomorphicity, and decay -/

private lemma inv_Gamma_eq_prod_mul_inv_Gamma_add (u : ℂ) (k : ℕ) :
    (Complex.Gamma u)⁻¹ = (∏ j ∈ Finset.range k, (u + j)) * (Complex.Gamma (u + k))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc, Nat.cast_succ, ← add_assoc,
      ← Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (u + k), ih]

private lemma Gamma_mul_inv_Gamma_add_eq (u : ℂ) (k : ℕ) (huk : ∀ r : ℕ, u + k ≠ -(r : ℂ)) :
    Complex.Gamma u * (Complex.Gamma (u + k))⁻¹ = (∏ j ∈ Finset.range k, (u + j))⁻¹ := by
  by_cases hp : ∃ j : ℕ, j < k ∧ u = -(j : ℂ)
  · obtain ⟨j, hj, rfl⟩ := hp
    rw [Complex.Gamma_neg_nat_eq_zero, zero_mul,
      Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by ring), inv_zero]
  · have hu : ∀ r : ℕ, u ≠ -(r : ℂ) := fun r hr ↦ by
      rcases lt_or_ge r k with hrk | hrk
      · exact hp ⟨r, hrk, hr⟩
      · exact huk (r - k) (by rw [hr, Nat.cast_sub hrk]; ring)
    exact eq_inv_of_mul_eq_one_left <| by
      rw [mul_assoc, mul_comm ((Complex.Gamma (u + k))⁻¹), ← inv_Gamma_eq_prod_mul_inv_Gamma_add,
        mul_inv_cancel₀ (Complex.Gamma_ne_zero hu)]

private lemma Gamma_add_mul_inv_Gamma_eq (u : ℂ) (k : ℕ) (huk : ∀ r : ℕ, u + k ≠ -(r : ℂ)) :
    Complex.Gamma (u + k) * (Complex.Gamma u)⁻¹ = ∏ j ∈ Finset.range k, (u + j) := by
  by_cases hp : ∃ j : ℕ, j < k ∧ u = -(j : ℂ)
  · obtain ⟨j, hj, rfl⟩ := hp
    rw [Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero,
      Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by ring)]
  · rw [inv_Gamma_eq_prod_mul_inv_Gamma_add u k, mul_comm (∏ j ∈ Finset.range k, (u + j)),
      ← mul_assoc, mul_inv_cancel₀ (Complex.Gamma_ne_zero huk), one_mul]

/-- Explicit upper Gamma ratio $\Gamma(ny - z) / \Gamma(nx - z + 1)$ in rational form. -/
noncomputable def gammaRatioUpper (nx ny : ℤ) (z : ℂ) : ℂ :=
  if nx ≥ ny then (∏ j ∈ Finset.range ((nx - ny).toNat + 1), ((ny : ℂ) - z + j))⁻¹
  else ∏ j ∈ Finset.range ((ny - nx).toNat - 1), ((nx : ℂ) - z + 1 + j)

/-- Definitional unfolding of `gammaRatioUpper`. -/
lemma gammaRatioUpper_def (nx ny : ℤ) (z : ℂ) :
    gammaRatioUpper nx ny z =
      if nx ≥ ny then (∏ j ∈ Finset.range ((nx - ny).toNat + 1), ((ny : ℂ) - z + j))⁻¹
      else ∏ j ∈ Finset.range ((ny - nx).toNat - 1), ((nx : ℂ) - z + 1 + j) := rfl

/-- Explicit lower Gamma ratio $\Gamma(z - (ny - nt)) / \Gamma(z - (nx - ns) + 1)$ in rational
form. -/
noncomputable def gammaRatioLower (ns nt : ℕ) (nx ny : ℤ) (z : ℂ) : ℂ :=
  if ny - (nt : ℤ) ≥ nx - (ns : ℤ) then
    (∏ j ∈ Finset.range (((ny - (nt : ℤ)) - (nx - (ns : ℤ))).toNat + 1),
      (z - ((ny - (nt : ℤ) : ℤ) : ℂ) + j))⁻¹
  else
    ∏ j ∈ Finset.range (((nx - (ns : ℤ)) - (ny - (nt : ℤ))).toNat - 1),
      (z - ((nx - (ns : ℤ) : ℤ) : ℂ) + 1 + j)

/-- Definitional unfolding of `gammaRatioLower`. -/
lemma gammaRatioLower_def (ns nt : ℕ) (nx ny : ℤ) (z : ℂ) :
    gammaRatioLower ns nt nx ny z =
      if ny - (nt : ℤ) ≥ nx - (ns : ℤ) then
        (∏ j ∈ Finset.range (((ny - (nt : ℤ)) - (nx - (ns : ℤ))).toNat + 1),
          (z - ((ny - (nt : ℤ) : ℤ) : ℂ) + j))⁻¹
      else
        ∏ j ∈ Finset.range (((nx - (ns : ℤ)) - (ny - (nt : ℤ))).toNat - 1),
          (z - ((nx - (ns : ℤ) : ℤ) : ℂ) + 1 + j) := rfl

/-- Explicit rational representation of $P_{ns}(z, nx) Q_{nt}(z, ny)$ for $1 \le nt$. -/
noncomputable def integrandRational (ns nt : ℕ) (nx ny : ℤ) (z : ℂ) : ℂ :=
  ((ns.factorial : ℂ) / ((nt - 1).factorial : ℂ)) *
    gammaRatioUpper nx ny z * gammaRatioLower ns nt nx ny z

/-- Definitional unfolding of `integrandRational`. -/
lemma integrandRational_def (ns nt : ℕ) (nx ny : ℤ) (z : ℂ) :
    integrandRational ns nt nx ny z =
      ((ns.factorial : ℂ) / ((nt - 1).factorial : ℂ)) *
        gammaRatioUpper nx ny z * gammaRatioLower ns nt nx ny z := rfl

/-- The upper integer cancellation ray where `Gamma (ny - z) / Gamma (nx - z + 1)` has
simultaneous Gamma poles in numerator and denominator. -/
def upperCancellationRay (nx ny : ℤ) : Set ℂ :=
  {z | ∃ r : ℕ, if nx ≥ ny then z = ((nx + 1 + r : ℤ) : ℂ) else z = ((ny + r : ℤ) : ℂ)}

/-- The lower integer cancellation ray where `Gamma (z - (ny - nt)) / Gamma (z - (nx - ns) + 1)`
has simultaneous Gamma poles in numerator and denominator. -/
def lowerCancellationRay (ns nt : ℕ) (nx ny : ℤ) : Set ℂ :=
  {z | ∃ r : ℕ,
    if ny - (nt : ℤ) ≥ nx - (ns : ℤ) then z = ((nx - (ns : ℤ) - 1 - r : ℤ) : ℂ)
    else z = ((ny - (nt : ℤ) - r : ℤ) : ℂ)}

/-- Finite set of upper integer poles `[ny, nx] ∩ ℤ` (empty if `nx < ny`). -/
def upperPoleFinset (nx ny : ℤ) : Finset ℤ :=
  if nx ≥ ny then Finset.Icc ny nx else ∅

/-- Finite set of lower integer poles `[nx - ns, ny - nt] ∩ ℤ` (empty if `ny - nt < nx - ns`). -/
def lowerPoleFinset (ns nt : ℕ) (nx ny : ℤ) : Finset ℤ :=
  if ny - (nt : ℤ) ≥ nx - (ns : ℤ) then Finset.Icc (nx - (ns : ℤ)) (ny - (nt : ℤ)) else ∅

/-- Complete finite set of integer poles of `integrandRational ns nt nx ny`. -/
def poleFinset (ns nt : ℕ) (nx ny : ℤ) : Finset ℤ :=
  upperPoleFinset nx ny ∪ lowerPoleFinset ns nt nx ny

/-- Definitional unfolding of `poleFinset`. -/
lemma poleFinset_def (ns nt : ℕ) (nx ny : ℤ) :
    poleFinset ns nt nx ny = upperPoleFinset nx ny ∪ lowerPoleFinset ns nt nx ny := rfl

@[simp, grind =]
lemma mem_upperPoleFinset {nx ny k : ℤ} :
    k ∈ upperPoleFinset nx ny ↔ ny ≤ k ∧ k ≤ nx := by
  rw [upperPoleFinset]; split_ifs
  · simp [Finset.mem_Icc]
  · simp only [Finset.notMem_empty, false_iff, not_and, not_le]; intro; omega

@[simp, grind =]
lemma mem_lowerPoleFinset {ns nt : ℕ} {nx ny k : ℤ} :
    k ∈ lowerPoleFinset ns nt nx ny ↔ nx - (ns : ℤ) ≤ k ∧ k ≤ ny - (nt : ℤ) := by
  rw [lowerPoleFinset]; split_ifs
  · simp [Finset.mem_Icc]
  · simp only [Finset.notMem_empty, false_iff, not_and, not_le]; intro; omega

@[simp, grind =]
lemma mem_poleFinset {ns nt : ℕ} {nx ny k : ℤ} :
    k ∈ poleFinset ns nt nx ny ↔
      (ny ≤ k ∧ k ≤ nx) ∨ (nx - (ns : ℤ) ≤ k ∧ k ≤ ny - (nt : ℤ)) := by
  simp [poleFinset_def]

/-- For `1 ≤ nt`, `upperPoleFinset nx ny` and `lowerPoleFinset ns nt nx ny` are disjoint. -/
lemma disjoint_upperPoleFinset_lowerPoleFinset {ns nt : ℕ} (hnt : 1 ≤ nt) (nx ny : ℤ) :
    Disjoint (upperPoleFinset nx ny) (lowerPoleFinset ns nt nx ny) :=
  Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    rw [mem_upperPoleFinset] at hk1; rw [mem_lowerPoleFinset] at hk2; omega

private lemma card_upperPoleFinset (nx ny : ℤ) :
    (upperPoleFinset nx ny).card = if nx ≥ ny then (nx - ny).toNat + 1 else 0 := by
  rw [upperPoleFinset]; split_ifs with h
  · rw [Int.card_Icc]; omega
  · rfl

private lemma card_lowerPoleFinset (ns nt : ℕ) (nx ny : ℤ) :
    (lowerPoleFinset ns nt nx ny).card =
      if ny - (nt : ℤ) ≥ nx - (ns : ℤ) then
        ((ny - (nt : ℤ)) - (nx - (ns : ℤ))).toNat + 1 else 0 := by
  rw [lowerPoleFinset]; split_ifs with h
  · rw [Int.card_Icc]; omega
  · rfl

private lemma two_le_card_poleFinset {ns nt : ℕ} (hnt : 1 ≤ nt) (hle : nt ≤ ns) (nx ny : ℤ) :
    2 ≤ (poleFinset ns nt nx ny).card := by
  rw [poleFinset_def,
    Finset.card_union_of_disjoint (disjoint_upperPoleFinset_lowerPoleFinset hnt nx ny),
    card_upperPoleFinset, card_lowerPoleFinset]
  split_ifs <;> omega

/-- Exact simplification of `gammaRatioUpper` into products over `upperPoleFinset` when
`nx ≥ ny`. -/
lemma gammaRatioUpper_eq_of_ge {nx ny : ℤ} (h : nx ≥ ny) (z : ℂ) :
    gammaRatioUpper nx ny z =
      ((-1 : ℂ) ^ ((nx - ny).toNat + 1) *
        ∏ k ∈ upperPoleFinset nx ny, (z - (k : ℂ)))⁻¹ := by
  rw [gammaRatioUpper_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']; congr 1
  have hu : upperPoleFinset nx ny =
      (Finset.range ((nx - ny).toNat + 1)).image (fun j : ℕ ↦ ny + (j : ℤ)) := by
    ext k; simp only [mem_upperPoleFinset, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(k - ny).toNat, by omega, by omega⟩,
      fun ⟨j, hj, hk⟩ ↦ by subst hk; omega⟩
  have hpow : (-1 : ℂ) ^ ((nx - ny).toNat + 1) =
      ∏ _j ∈ Finset.range ((nx - ny).toNat + 1), (-1 : ℂ) := by simp
  have heq : ∏ j ∈ Finset.range ((nx - ny).toNat + 1), ((ny : ℂ) - z + j) =
      (-1 : ℂ) ^ ((nx - ny).toNat + 1) *
        ∏ j ∈ Finset.range ((nx - ny).toNat + 1), (z - ((ny + (j : ℤ) : ℤ) : ℂ)) := by
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
  rw [heq, hu, Finset.prod_image (fun a _ b _ hab ↦ by omega)]

/-- Exact simplification of `gammaRatioLower` into products over `lowerPoleFinset` when
`ny - nt ≥ nx - ns`. -/
lemma gammaRatioLower_eq_of_ge {ns nt : ℕ} {nx ny : ℤ}
    (h : ny - (nt : ℤ) ≥ nx - (ns : ℤ)) (z : ℂ) :
    gammaRatioLower ns nt nx ny z = (∏ k ∈ lowerPoleFinset ns nt nx ny, (z - (k : ℂ)))⁻¹ := by
  rw [gammaRatioLower_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']; congr 1
  have hl : lowerPoleFinset ns nt nx ny =
      (Finset.range (((ny - (nt : ℤ)) - (nx - (ns : ℤ))).toNat + 1)).image
        (fun j : ℕ ↦ (ny - (nt : ℤ)) - (j : ℤ)) := by
    ext k; simp only [mem_lowerPoleFinset, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨((ny - (nt : ℤ)) - k).toNat, by omega, by omega⟩,
      fun ⟨j, hj, hk⟩ ↦ by subst hk; omega⟩
  rw [hl, Finset.prod_image (fun a _ b _ hab ↦ by omega)]
  exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring

/-- Polynomial numerator for `integrandRational`: product of linear zero factors
`(X - C (k : ℂ))` with sign `(-1) ^ (ny - nx - 1)` when `nx < ny`. -/
noncomputable def integrandPoly (ns nt : ℕ) (nx ny : ℤ) : ℂ[X] :=
  (if nx < ny then
      Polynomial.C ((-1 : ℂ) ^ ((ny - nx).toNat - 1)) *
        ∏ j ∈ Finset.range ((ny - nx).toNat - 1),
          (Polynomial.X - Polynomial.C (((nx + 1 + (j : ℤ) : ℤ) : ℂ)))
    else 1) *
    (if ny - (nt : ℤ) < nx - (ns : ℤ) then
      ∏ j ∈ Finset.range (((nx - (ns : ℤ)) - (ny - (nt : ℤ))).toNat - 1),
        (Polynomial.X - Polynomial.C (((nx - (ns : ℤ) - 1 - (j : ℤ) : ℤ) : ℂ)))
    else 1)

/-- Exact degree formula for `integrandPoly`: `(poleFinset ns nt nx ny).card - natDegree =
ns - nt + 2` whenever `1 ≤ nt`. -/
lemma poleFinset_card_sub_natDegree {ns nt : ℕ} (hnt : 1 ≤ nt) (nx ny : ℤ) :
    ((poleFinset ns nt nx ny).card : ℤ) - ((integrandPoly ns nt nx ny).natDegree : ℤ) =
      (ns : ℤ) - (nt : ℤ) + 2 := by
  have hcard : (poleFinset ns nt nx ny).card =
      (upperPoleFinset nx ny).card + (lowerPoleFinset ns nt nx ny).card := by
    rw [poleFinset_def,
      Finset.card_union_of_disjoint (disjoint_upperPoleFinset_lowerPoleFinset hnt nx ny)]
  have hmon : ∀ m (f : ℕ → ℂ),
      (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (f j))).Monic :=
    fun m f ↦ Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  have hdeg_p : ∀ m (f : ℕ → ℂ),
      (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (f j))).natDegree = m := fun m f ↦ by
    rw [Polynomial.natDegree_prod (Finset.range m) _
      fun j _ ↦ (Polynomial.monic_X_sub_C (f j)).ne_zero]
    simp
  have hp1 : (if nx < ny then Polynomial.C ((-1 : ℂ) ^ ((ny - nx).toNat - 1)) *
      ∏ j ∈ Finset.range ((ny - nx).toNat - 1),
        (Polynomial.X - Polynomial.C (((nx + 1 + (j : ℤ) : ℤ) : ℂ))) else 1) ≠ 0 := by
    split_ifs <;>
      [exact mul_ne_zero (by simp) (hmon _ _).ne_zero; exact one_ne_zero]
  have hp2 : (if ny - (nt : ℤ) < nx - (ns : ℤ) then
      ∏ j ∈ Finset.range (((nx - (ns : ℤ)) - (ny - (nt : ℤ))).toNat - 1),
        (Polynomial.X - Polynomial.C (((nx - (ns : ℤ) - 1 - (j : ℤ) : ℤ) : ℂ))) else 1) ≠ 0 := by
    split_ifs <;> [exact (hmon _ _).ne_zero; exact one_ne_zero]
  have hdeg : (integrandPoly ns nt nx ny).natDegree =
      (if nx < ny then (ny - nx).toNat - 1 else 0) +
        (if ny - (nt : ℤ) < nx - (ns : ℤ) then
          ((nx - (ns : ℤ)) - (ny - (nt : ℤ))).toNat - 1 else 0) := by
    rw [integrandPoly, Polynomial.natDegree_mul hp1 hp2]; congr 1
    · split_ifs
      · rw [Polynomial.natDegree_C_mul (pow_ne_zero _ (by norm_num)), hdeg_p]
      · simp
    · split_ifs
      · exact hdeg_p _ _
      · simp
  rw [hcard, card_upperPoleFinset, card_lowerPoleFinset, hdeg]; split_ifs <;> omega

/-- Quotient representation of `integrandRational` as a polynomial divided by the monic
pole product $\prod_{k \in \mathrm{poleFinset}} (z - k)$. -/
theorem integrandRational_eq_poly_div_prod {ns nt : ℕ} (hnt : 1 ≤ nt) (nx ny : ℤ) (z : ℂ) :
    integrandRational ns nt nx ny z =
      (((ns.factorial : ℂ) / ((nt - 1).factorial : ℂ)) *
        (if nx ≥ ny then (-1 : ℂ) ^ ((nx - ny).toNat + 1) else 1) *
        (integrandPoly ns nt nx ny).eval z) /
      ∏ k ∈ poleFinset ns nt nx ny, (z - (k : ℂ)) := by
  have hprod_pole : ∏ k ∈ poleFinset ns nt nx ny, (z - (k : ℂ)) =
      (∏ k ∈ upperPoleFinset nx ny, (z - (k : ℂ))) *
        (∏ k ∈ lowerPoleFinset ns nt nx ny, (z - (k : ℂ))) := by
    rw [poleFinset_def, Finset.prod_union (disjoint_upperPoleFinset_lowerPoleFinset hnt nx ny)]
  have hup : gammaRatioUpper nx ny z =
      (if nx ≥ ny then (-1 : ℂ) ^ ((nx - ny).toNat + 1) else 1) *
        (if nx < ny then ((-1 : ℂ) ^ ((ny - nx).toNat - 1) *
          ∏ j ∈ Finset.range ((ny - nx).toNat - 1),
            (z - ((nx + 1 + (j : ℤ) : ℤ) : ℂ))) else 1) /
      ∏ k ∈ upperPoleFinset nx ny, (z - (k : ℂ)) := by
    by_cases h : nx ≥ ny
    · rw [gammaRatioUpper_eq_of_ge h, ite_eq_left_iff.mpr fun h' ↦ absurd h h',
        ite_eq_right_iff.mpr fun h' ↦ absurd h h'.not_ge, mul_one, mul_inv,
        show ((-1 : ℂ) ^ ((nx - ny).toNat + 1))⁻¹ = (-1 : ℂ) ^ ((nx - ny).toNat + 1) by
          rw [← inv_pow, inv_neg, inv_one], div_eq_mul_inv]
    · have hu0 : upperPoleFinset nx ny = ∅ := by
        rw [upperPoleFinset, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      have hpow : (-1 : ℂ) ^ ((ny - nx).toNat - 1) =
          ∏ _j ∈ Finset.range ((ny - nx).toNat - 1), (-1 : ℂ) := by simp
      have hterm : ∏ j ∈ Finset.range ((ny - nx).toNat - 1), ((nx : ℂ) - z + 1 + j) =
          (-1 : ℂ) ^ ((ny - nx).toNat - 1) *
            ∏ j ∈ Finset.range ((ny - nx).toNat - 1), (z - ((nx + 1 + (j : ℤ) : ℤ) : ℂ)) := by
        rw [hpow, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
      rw [gammaRatioUpper_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h, hu0, Finset.prod_empty,
        div_one, ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
        ite_eq_left_iff.mpr fun h' ↦ absurd (lt_of_not_ge h) h', one_mul, hterm]
  have hlow : gammaRatioLower ns nt nx ny z =
      (if ny - (nt : ℤ) < nx - (ns : ℤ) then
        ∏ j ∈ Finset.range (((nx - (ns : ℤ)) - (ny - (nt : ℤ))).toNat - 1),
          (z - ((nx - (ns : ℤ) - 1 - (j : ℤ) : ℤ) : ℂ)) else 1) /
      ∏ k ∈ lowerPoleFinset ns nt nx ny, (z - (k : ℂ)) := by
    by_cases h : ny - (nt : ℤ) ≥ nx - (ns : ℤ)
    · rw [gammaRatioLower_eq_of_ge h, ite_eq_right_iff.mpr fun h' ↦ absurd h h'.not_ge, one_div]
    · have hl0 : lowerPoleFinset ns nt nx ny = ∅ := by
        rw [lowerPoleFinset]; simp only [h, ↓reduceIte]
      rw [gammaRatioLower_def]; simp only [h, ↓reduceIte, hl0, Finset.prod_empty, div_one,
        show ny - (nt : ℤ) < nx - (ns : ℤ) from lt_of_not_ge h]
      exact Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
  rw [integrandRational_def, hup, hlow, hprod_pole]
  dsimp only [integrandPoly]
  rw [Polynomial.eval_mul]
  split_ifs <;>
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] <;>
    ring

/-- Away from the cancellation rays `upperCancellationRay` and `lowerCancellationRay`, the
Gamma kernel product agrees identically with `integrandRational`. -/
theorem gammaKernelP_mul_gammaKernelQ_eq_rational {ns nt : ℕ} (hnt : 1 ≤ nt) (nx ny : ℤ)
    {z : ℂ} (hz1 : z ∉ upperCancellationRay nx ny)
    (hz2 : z ∉ lowerCancellationRay ns nt nx ny) :
    gammaKernelP ns z nx * gammaKernelQ nt z ny = integrandRational ns nt nx ny z := by
  have hGnt : Complex.Gamma (nt : ℂ) = ((nt - 1).factorial : ℂ) := by
    rw [show (nt : ℂ) = ((nt - 1 : ℕ) : ℂ) + 1 by
      have : nt = (nt - 1) + 1 := by omega
      nth_rw 1 [this]; push_cast; ring, Complex.Gamma_nat_eq_factorial]
  have hr1 : Complex.Gamma ((ny : ℂ) - z) * (Complex.Gamma ((nx : ℂ) - z + 1))⁻¹ =
      gammaRatioUpper nx ny z := by
    rw [gammaRatioUpper_def]; by_cases h : nx ≥ ny
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']
      have hnat : ((nx - ny).toNat : ℂ) = (nx : ℂ) - (ny : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr h)
      have hsh : ((ny : ℂ) - z) + ((nx - ny).toNat + 1 : ℕ) = (nx : ℂ) - z + 1 := by
        push_cast; rw [hnat]; ring
      have hres := Gamma_mul_inv_Gamma_add_eq ((ny : ℂ) - z) ((nx - ny).toNat + 1) fun r hr ↦
        hz1 ⟨r, by simp only [h, ↓reduceIte]; rw [hsh] at hr; push_cast; linear_combination -hr⟩
      rwa [hsh] at hres
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      have h1 : 1 ≤ (ny - nx).toNat := by omega
      have hnat : ((ny - nx).toNat : ℂ) = (ny : ℂ) - (nx : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ ny - nx)
      have hsh : ((nx : ℂ) - z + 1) + ((ny - nx).toNat - 1 : ℕ) = (ny : ℂ) - z := by
        rw [Nat.cast_sub h1]; push_cast; rw [hnat]; ring
      have hres := Gamma_add_mul_inv_Gamma_eq ((nx : ℂ) - z + 1) ((ny - nx).toNat - 1) fun r hr ↦
        hz1 ⟨r, by simp only [h, ↓reduceIte]; rw [hsh] at hr; push_cast; linear_combination -hr⟩
      rw [hsh] at hres; exact hres
  have hr2 : Complex.Gamma (z - ((ny - (nt : ℤ) : ℤ) : ℂ)) *
      (Complex.Gamma (z - ((nx - (ns : ℤ) : ℤ) : ℂ) + 1))⁻¹ = gammaRatioLower ns nt nx ny z := by
    rw [gammaRatioLower_def]; by_cases h : ny - (nt : ℤ) ≥ nx - (ns : ℤ)
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']
      have hnat : (((ny - (nt : ℤ)) - (nx - (ns : ℤ))).toNat : ℂ) =
          (ny : ℂ) - (nt : ℂ) - ((nx : ℂ) - (ns : ℂ)) := by
        have h0 : (((ny - (nt : ℤ)) - (nx - (ns : ℤ))).toNat : ℤ) =
            (ny - (nt : ℤ)) - (nx - (ns : ℤ)) := Int.toNat_of_nonneg (sub_nonneg.mpr h)
        have hc := congrArg (Int.cast (R := ℂ)) h0
        push_cast at hc; exact hc
      have hsh : (z - ((ny - (nt : ℤ) : ℤ) : ℂ)) +
          (((ny - (nt : ℤ)) - (nx - (ns : ℤ))).toNat + 1 : ℕ) =
          z - ((nx - (ns : ℤ) : ℤ) : ℂ) + 1 := by
        push_cast; rw [hnat]; ring
      have hres := Gamma_mul_inv_Gamma_add_eq (z - ((ny - (nt : ℤ) : ℤ) : ℂ))
        (((ny - (nt : ℤ)) - (nx - (ns : ℤ))).toNat + 1) fun r hr ↦ by
          apply hz2; refine ⟨r, ?_⟩
          simp only [h, ↓reduceIte]; rw [hsh] at hr; push_cast at hr ⊢; linear_combination hr
      rwa [hsh] at hres
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      have h1 : 1 ≤ ((nx - (ns : ℤ)) - (ny - (nt : ℤ))).toNat := by omega
      have hnat : (((nx - (ns : ℤ)) - (ny - (nt : ℤ))).toNat : ℂ) =
          (nx : ℂ) - (ns : ℂ) - ((ny : ℂ) - (nt : ℂ)) := by
        have h0 : (((nx - (ns : ℤ)) - (ny - (nt : ℤ))).toNat : ℤ) =
            (nx - (ns : ℤ)) - (ny - (nt : ℤ)) :=
          Int.toNat_of_nonneg (by omega : 0 ≤ (nx - (ns : ℤ)) - (ny - (nt : ℤ)))
        have hc := congrArg (Int.cast (R := ℂ)) h0
        push_cast at hc; exact hc
      have hsh : (z - ((nx - (ns : ℤ) : ℤ) : ℂ) + 1) +
          (((nx - (ns : ℤ)) - (ny - (nt : ℤ))).toNat - 1 : ℕ) =
          z - ((ny - (nt : ℤ) : ℤ) : ℂ) := by
        rw [Nat.cast_sub h1]; push_cast; rw [hnat]; ring
      have hres := Gamma_add_mul_inv_Gamma_eq (z - ((nx - (ns : ℤ) : ℤ) : ℂ) + 1)
        (((nx - (ns : ℤ)) - (ny - (nt : ℤ))).toNat - 1) fun r hr ↦ by
          apply hz2; refine ⟨r, ?_⟩
          simp only [h, ↓reduceIte]; rw [hsh] at hr; push_cast at hr ⊢; linear_combination hr
      rw [hsh] at hres; exact hres
  rw [gammaKernelP_def, gammaKernelQ_def, Complex.Gamma_nat_eq_factorial ns, hGnt,
    integrandRational_def, ← hr1, ← hr2,
    show z - ((nx : ℂ) - (ns : ℂ)) + 1 = z - ((nx - (ns : ℤ) : ℤ) : ℂ) + 1 by push_cast; ring,
    show z - ((ny : ℂ) - (nt : ℂ)) = z - ((ny - (nt : ℤ) : ℤ) : ℂ) by push_cast; ring]
  ring_nf

private lemma notMem_cancellationRays_of_im_ne_zero (ns nt : ℕ) (nx ny : ℤ) {z : ℂ}
    (him : z.im ≠ 0) :
    z ∉ upperCancellationRay nx ny ∧ z ∉ lowerCancellationRay ns nt nx ny :=
  ⟨fun ⟨_, hr⟩ ↦ by split_ifs at hr <;> simp [hr] at him,
   fun ⟨_, hr⟩ ↦ by split_ifs at hr <;> simp [hr] at him⟩

/-- On the open vertical strip `max (nx - ns) (ny - nt) < z.re ∧ z.re < min nx ny`,
`gammaKernelP ns z nx * gammaKernelQ nt z ny = integrandRational ns nt nx ny z`. -/
theorem gammaKernelP_mul_gammaKernelQ_eq_rational_of_mem_strip {ns nt : ℕ} (hnt : 1 ≤ nt)
    (nx ny : ℤ) {z : ℂ}
    (hleft : max ((nx - (ns : ℤ) : ℤ) : ℝ) ((ny - (nt : ℤ) : ℤ) : ℝ) < z.re)
    (hright : z.re < min (nx : ℝ) (ny : ℝ)) :
    gammaKernelP ns z nx * gammaKernelQ nt z ny = integrandRational ns nt nx ny z := by
  apply gammaKernelP_mul_gammaKernelQ_eq_rational hnt
  · rintro ⟨r, hr⟩; split_ifs at hr
    · have hre : z.re = (nx : ℝ) + 1 + (r : ℝ) := by rw [hr, Complex.intCast_re]; push_cast; rfl
      exact (by linarith [hre, (Nat.cast_nonneg (α := ℝ) r)] : (nx : ℝ) < z.re).not_ge
        (hright.le.trans (min_le_left _ _))
    · have hre : z.re = (ny : ℝ) + (r : ℝ) := by rw [hr, Complex.intCast_re]; push_cast; rfl
      exact (by linarith [hre, (Nat.cast_nonneg (α := ℝ) r)] : (ny : ℝ) ≤ z.re).not_gt
        (hright.trans_le (min_le_right _ _))
  · rintro ⟨r, hr⟩; split_ifs at hr
    · have hre : z.re = (nx : ℝ) - (ns : ℝ) - 1 - (r : ℝ) := by
        rw [hr, Complex.intCast_re]; push_cast; rfl
      have : z.re < ((nx - (ns : ℤ) : ℤ) : ℝ) := by
        push_cast; linarith [hre, (Nat.cast_nonneg (α := ℝ) r)]
      exact this.not_ge ((le_max_left _ _).trans hleft.le)
    · have hre : z.re = (ny : ℝ) - (nt : ℝ) - (r : ℝ) := by
        rw [hr, Complex.intCast_re]; push_cast; rfl
      have : z.re ≤ ((ny - (nt : ℤ) : ℤ) : ℝ) := by
        push_cast; linarith [hre, (Nat.cast_nonneg (α := ℝ) r)]
      exact this.not_gt ((le_max_right _ _).trans_lt hleft)

/-- Zero classification for `gammaRatioUpper` when `nx < ny`: zeros lie at
`{nx + 1, ..., ny - 1}`. -/
theorem gammaRatioUpper_eq_zero_iff_of_lt {nx ny : ℤ} (h : nx < ny) (z : ℂ) :
    gammaRatioUpper nx ny z = 0 ↔ ∃ k : ℤ, nx + 1 ≤ k ∧ k ≤ ny - 1 ∧ z = (k : ℂ) := by
  rw [gammaRatioUpper_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h.not_ge,
    Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨j, hj, h0⟩ ↦ ⟨nx + 1 + j, by omega, by
    rw [Finset.mem_range] at hj; omega, by push_cast; linear_combination -h0⟩,
    fun ⟨k, hk1, hk2, hzk⟩ ↦ ⟨(k - (nx + 1)).toNat, Finset.mem_range.mpr (by omega), ?_⟩⟩
  have hnat : ((k - (nx + 1)).toNat : ℂ) = (k : ℂ) - ((nx : ℂ) + 1) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k - (nx + 1))
  rw [hzk, hnat]; ring

/-- Zero classification for `gammaRatioLower` when `ny - nt < nx - ns`: zeros lie at
`{ny - nt + 1, ..., nx - ns - 1}`. -/
theorem gammaRatioLower_eq_zero_iff_of_lt {ns nt : ℕ} {nx ny : ℤ}
    (h : ny - (nt : ℤ) < nx - (ns : ℤ)) (z : ℂ) :
    gammaRatioLower ns nt nx ny z = 0 ↔
      ∃ k : ℤ, ny - (nt : ℤ) + 1 ≤ k ∧ k ≤ nx - (ns : ℤ) - 1 ∧ z = (k : ℂ) := by
  rw [gammaRatioLower_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h.not_ge,
    Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨j, hj, h0⟩ ↦ ⟨nx - (ns : ℤ) - 1 - j, by
    rw [Finset.mem_range] at hj; omega, by omega,
    by push_cast at h0 ⊢; linear_combination h0⟩,
    fun ⟨k, hk1, hk2, hzk⟩ ↦ ⟨(nx - (ns : ℤ) - 1 - k).toNat, Finset.mem_range.mpr (by omega), ?_⟩⟩
  have hnat : ((nx - (ns : ℤ) - 1 - k).toNat : ℂ) =
      (nx : ℂ) - (ns : ℂ) - 1 - (k : ℂ) := by
    have h0 := congrArg (Int.cast (R := ℂ))
      (Int.toNat_of_nonneg (by omega : 0 ≤ nx - (ns : ℤ) - 1 - k))
    push_cast at h0; exact h0
  rw [hzk, hnat]; push_cast; ring

/-- `integrandRational ns nt nx ny` is complex-differentiable at every `z` outside
`poleFinset ns nt nx ny`. -/
theorem differentiableAt_integrandRational {ns nt : ℕ} (hnt : 1 ≤ nt) (nx ny : ℤ) {z : ℂ}
    (hz : ∀ k ∈ poleFinset ns nt nx ny, z ≠ (k : ℂ)) :
    DifferentiableAt ℂ (integrandRational ns nt nx ny) z := by
  rw [show integrandRational ns nt nx ny = fun w ↦ _ from
    funext (integrandRational_eq_poly_div_prod hnt nx ny)]
  have hpeq : (fun w : ℂ ↦ (integrandPoly ns nt nx ny).eval w) =
      fun w ↦ ∑ i ∈ Finset.range ((integrandPoly ns nt nx ny).natDegree + 1),
        (integrandPoly ns nt nx ny).coeff i * w ^ i :=
    funext fun w ↦ Polynomial.eval_eq_sum_range _
  have hp : DifferentiableAt ℂ (fun w ↦ (integrandPoly ns nt nx ny).eval w) z := by
    rw [hpeq]; fun_prop
  exact DifferentiableAt.div ((differentiableAt_const _).mul hp) (by fun_prop)
    (Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr (hz k hk))

/-- `integrandRational ns nt nx ny` is holomorphic away from the real intervals
`[nx - ns, ny - nt] ∪ [ny, nx]`. -/
theorem differentiableOn_integrandRational {ns nt : ℕ} (hnt : 1 ≤ nt) (nx ny : ℤ) :
    DifferentiableOn ℂ (integrandRational ns nt nx ny)
      {z : ℂ | z ∉ ((↑) '' (Icc ((nx - (ns : ℤ) : ℤ) : ℝ) (ny - (nt : ℤ)) ∪
        Icc (ny : ℝ) (nx : ℝ)))} := fun z hz ↦
  (differentiableAt_integrandRational hnt nx ny fun k hk hzk ↦ hz <| by
    rw [hzk]; refine ⟨(k : ℝ), ?_, by simp⟩
    rw [mem_poleFinset] at hk
    rcases hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
    · exact Or.inr ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
    · exact Or.inl ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩).differentiableWithinAt

/-- The raw Gamma product `z ↦ gammaKernelP ns z nx * gammaKernelQ nt z ny` is holomorphic on
`ℂ \ ({ny + r | r ∈ ℕ} ∪ {ny - nt - r | r ∈ ℕ})`. -/
theorem differentiableOn_gammaKernelP_mul_gammaKernelQ (ns nt : ℕ) (nx ny : ℤ) :
    DifferentiableOn ℂ (fun z ↦ gammaKernelP ns z nx * gammaKernelQ nt z ny)
      {z : ℂ | (∀ r : ℕ, z ≠ ((ny + (r : ℤ) : ℤ) : ℂ)) ∧
        (∀ r : ℕ, z ≠ ((ny - (nt : ℤ) - (r : ℤ) : ℤ) : ℂ))} := by
  intro z ⟨hz1, hz2⟩
  have hP : DifferentiableAt ℂ (fun w ↦ gammaKernelP ns w nx) z := by
    simp only [gammaKernelP_def, div_eq_mul_inv, mul_inv]
    exact (differentiableAt_const _).mul
      ((Complex.differentiable_one_div_Gamma.differentiableAt.comp z (by fun_prop)).mul
        (Complex.differentiable_one_div_Gamma.differentiableAt.comp z (by fun_prop)))
  have hQ : DifferentiableAt ℂ (fun w ↦ gammaKernelQ nt w ny) z := by
    simp only [gammaKernelQ_def]
    exact ((Complex.differentiableAt_Gamma _
      fun m hm ↦ hz1 m (by push_cast; linear_combination -hm)).comp z (by fun_prop) |>.mul
      ((Complex.differentiableAt_Gamma _
        fun m hm ↦ hz2 m (by push_cast; linear_combination hm)).comp z (by fun_prop))).div_const _
  exact (hP.mul hQ).differentiableWithinAt

private lemma isBigO_polynomial_eval_pow (P : ℂ[X]) :
    (fun z : ℂ ↦ P.eval z) =O[cobounded ℂ] fun z : ℂ ↦ ‖z‖ ^ P.natDegree := by
  refine IsBigO.of_bound (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖) ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hz
  rw [Polynomial.eval_eq_sum_range,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hz (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)

private lemma isBigO_inv_prod_sub_pow (S : Finset ℤ) :
    (fun z : ℂ ↦ (∏ k ∈ S, (z - (k : ℂ)))⁻¹) =O[cobounded ℂ] fun z : ℂ ↦ (‖z‖ ^ S.card)⁻¹ := by
  let M : ℝ := ∑ k ∈ S, (|(k : ℝ)| + 1)
  refine IsBigO.of_bound ((2 : ℝ) ^ S.card) ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (max 1 (2 * M))] with z hz
  have hzM : 2 * M ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hz)
  have hprod : (‖z‖ / 2) ^ S.card ≤ ‖∏ k ∈ S, (z - (k : ℂ))‖ := by
    rw [norm_prod]
    have hT : ∀ T : Finset ℤ, (∀ k ∈ T, ‖z‖ / 2 ≤ ‖z - (k : ℂ)‖) →
        (‖z‖ / 2) ^ T.card ≤ ∏ k ∈ T, ‖z - (k : ℂ)‖ := fun T hsub ↦ by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
        exact mul_le_mul (hsub a (Finset.mem_insert_self _ _))
          (ih fun k hk ↦ hsub k (Finset.mem_insert_of_mem hk)) (by positivity) (by positivity)
    exact hT S fun k hk ↦ by
      have : ‖(k : ℂ)‖ ≤ M := by
        rw [Complex.norm_intCast]
        exact (Finset.single_le_sum (fun j _ ↦ by positivity) hk).trans' (by linarith)
      linarith [norm_sub_norm_le z (k : ℂ)]
  rw [norm_inv, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) _))]
  calc (‖∏ k ∈ S, (z - (k : ℂ))‖)⁻¹ ≤ ((‖z‖ / 2) ^ S.card)⁻¹ := inv_anti₀ (by positivity) hprod
    _ = (2 : ℝ) ^ S.card * (‖z‖ ^ S.card)⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv, mul_comm]

/-- Large-`|z|` decay of `integrandRational`: $O(\|z\|^{nt - ns - 2})$ as $\|z\| \to \infty$. -/
theorem isBigO_integrandRational {ns nt : ℕ} (hnt : 1 ≤ nt) (nx ny : ℤ) :
    integrandRational ns nt nx ny =O[cobounded ℂ]
      fun z : ℂ ↦ ‖z‖ ^ ((nt : ℤ) - (ns : ℤ) - 2) := by
  have heq : integrandRational ns nt nx ny = fun z ↦
      (((ns.factorial : ℂ) / ((nt - 1).factorial : ℂ)) *
        (if nx ≥ ny then (-1 : ℂ) ^ ((nx - ny).toNat + 1) else 1)) *
      ((integrandPoly ns nt nx ny).eval z * (∏ k ∈ poleFinset ns nt nx ny, (z - (k : ℂ)))⁻¹) := by
    ext z; rw [integrandRational_eq_poly_div_prod hnt nx ny, div_eq_mul_inv]; ring
  rw [heq]
  refine (((isBigO_polynomial_eval_pow (integrandPoly ns nt nx ny)).mul
    (isBigO_inv_prod_sub_pow (poleFinset ns nt nx ny))).const_mul_left _).trans
      (IsBigO.of_bound 1 ?_)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz
  have hdeg := poleFinset_card_sub_natDegree (ns := ns) hnt nx ny
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg z) _)
      (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) _))),
    Real.norm_of_nonneg (zpow_nonneg (norm_nonneg z) _), ← zpow_natCast, ← zpow_natCast,
    ← div_eq_mul_inv, ← zpow_sub₀ hz.ne',
    (by omega : ((integrandPoly ns nt nx ny).natDegree : ℤ) -
      ((poleFinset ns nt nx ny).card : ℤ) = (nt : ℤ) - (ns : ℤ) - 2)]

/-- Large-`|z|` decay of `gammaKernelP ns z nx * gammaKernelQ nt z ny`: unconditionally
$O(\|z\|^{nt - ns - 2})$ as $\|z\| \to \infty$ (since values on cancellation rays vanish). -/
theorem isBigO_gammaKernelP_mul_gammaKernelQ {ns nt : ℕ} (hnt : 1 ≤ nt) (nx ny : ℤ) :
    (fun z : ℂ ↦ gammaKernelP ns z nx * gammaKernelQ nt z ny) =O[cobounded ℂ]
      fun z : ℂ ↦ ‖z‖ ^ ((nt : ℤ) - (ns : ℤ) - 2) := by
  obtain ⟨C, hC⟩ := (isBigO_integrandRational hnt nx ny).bound
  refine IsBigO.of_bound (max C 0) ?_
  filter_upwards [hC] with z hz
  by_cases hray : z ∈ upperCancellationRay nx ny ∨ z ∈ lowerCancellationRay ns nt nx ny
  · have hzero : gammaKernelP ns z nx * gammaKernelQ nt z ny = 0 := by
      rcases hray with ⟨r, hr⟩ | ⟨r, hr⟩
      · have h1 : Complex.Gamma ((ny : ℂ) - z) = 0 := by
          split_ifs at hr with h
          · obtain ⟨m, hm⟩ : ∃ m : ℕ, (ny : ℤ) - (nx + 1 + (r : ℤ)) = -(m : ℤ) :=
              ⟨(nx - ny + 1 + r).toNat, by omega⟩
            rw [hr, show (ny : ℂ) - ((nx + 1 + (r : ℤ) : ℤ) : ℂ) = -(m : ℂ) by exact_mod_cast hm,
              Complex.Gamma_neg_nat_eq_zero]
          · rw [hr, show (ny : ℂ) - ((ny + (r : ℤ) : ℤ) : ℂ) = -(r : ℂ) by push_cast; ring,
              Complex.Gamma_neg_nat_eq_zero]
        simp [gammaKernelQ_def, h1]
      · have h2 : Complex.Gamma (z - ((nx : ℂ) - (ns : ℂ)) + 1) = 0 := by
          split_ifs at hr with h
          · rw [hr, show ((nx - (ns : ℤ) - 1 - (r : ℤ) : ℤ) : ℂ) - ((nx : ℂ) - (ns : ℂ)) + 1 =
              -(r : ℂ) by push_cast; ring, Complex.Gamma_neg_nat_eq_zero]
          · obtain ⟨m, hm⟩ : ∃ m : ℕ, (ny - (nt : ℤ) - (r : ℤ)) - (nx - (ns : ℤ)) + 1 = -(m : ℤ) :=
              ⟨((nx - (ns : ℤ)) - (ny - (nt : ℤ)) + r - 1).toNat, by omega⟩
            rw [hr, show ((ny - (nt : ℤ) - (r : ℤ) : ℤ) : ℂ) - ((nx : ℂ) - (ns : ℂ)) + 1 =
              -(m : ℂ) by exact_mod_cast hm, Complex.Gamma_neg_nat_eq_zero]
        simp [gammaKernelP_def, h2]
    rw [hzero, norm_zero]; exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
  · rw [not_or] at hray
    rw [gammaKernelP_mul_gammaKernelQ_eq_rational hnt nx ny hray.1 hray.2]
    exact hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- Quadratic decay $O(\|z\|^{-2})$ when $1 \le nt \le ns$. -/
theorem isBigO_gammaKernelP_mul_gammaKernelQ_inv_sq {ns nt : ℕ} (hnt : 1 ≤ nt) (hle : nt ≤ ns)
    (nx ny : ℤ) :
    (fun z : ℂ ↦ gammaKernelP ns z nx * gammaKernelQ nt z ny) =O[cobounded ℂ]
      fun z : ℂ ↦ ‖z‖ ^ (-2 : ℤ) := by
  refine (isBigO_gammaKernelP_mul_gammaKernelQ hnt nx ny).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hz
  rw [one_mul, Real.norm_of_nonneg (zpow_nonneg (norm_nonneg z) _),
    Real.norm_of_nonneg (zpow_nonneg (norm_nonneg z) _)]
  exact zpow_le_zpow_right₀ hz (by omega)

/-! ### 4. Elementary vertical integrals, partial fractions, and Chu–Vandermonde -/

private lemma inv_add_ofReal_mul_I_eq {w y : ℝ} (hw : w ≠ 0) :
    ((w : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
      ((w / (w ^ 2 + y ^ 2) : ℝ) : ℂ) - ((y / (w ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I := by
  have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
  refine inv_eq_of_mul_eq_one_right ?_; push_cast
  calc ((w : ℂ) + (y : ℂ) * Complex.I) *
        ((w : ℂ) / (w ^ 2 + y ^ 2) - (y : ℂ) / (w ^ 2 + y ^ 2) * Complex.I)
      = ((w : ℂ) ^ 2 + (y : ℂ) ^ 2) / ((w : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
        rw [show ((w : ℂ) + (y : ℂ) * Complex.I) *
          ((w : ℂ) / (w ^ 2 + y ^ 2) - (y : ℂ) / (w ^ 2 + y ^ 2) * Complex.I) =
          ((w : ℂ) ^ 2 - (y : ℂ) ^ 2 * Complex.I ^ 2) / ((w : ℂ) ^ 2 + (y : ℂ) ^ 2) by ring,
          Complex.I_sq]; ring_nf
    _ = 1 := div_self (by exact_mod_cast (by positivity : w ^ 2 + y ^ 2 ≠ 0))

private lemma integrable_and_integral_div_sq_add_sq {w : ℝ} (hw : w ≠ 0) :
    Integrable (fun y : ℝ ↦ w / (w ^ 2 + y ^ 2)) ∧
      (∫ y : ℝ, w / (w ^ 2 + y ^ 2)) = if 0 < w then Real.pi else -Real.pi := by
  have heq : (fun y : ℝ ↦ w / (w ^ 2 + y ^ 2)) = fun y ↦ w⁻¹ * (1 + (w⁻¹ * y) ^ 2)⁻¹ := by
    ext y; field_simp [hw]
  refine ⟨by rw [heq]
             exact (integrable_inv_one_add_mul_sq (inv_ne_zero hw)).const_mul w⁻¹, ?_⟩
  rw [heq, integral_const_mul, integral_univ_inv_one_add_mul_sq w⁻¹, abs_inv, div_inv_eq_mul]
  split_ifs with h
  · rw [abs_of_pos h]; field_simp
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hw)]; field_simp

private lemma integrable_and_integral_im_diff {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Integrable (fun y : ℝ ↦ y / (u ^ 2 + y ^ 2) - y / (v ^ 2 + y ^ 2)) ∧
      (∫ y : ℝ, (y / (u ^ 2 + y ^ 2) - y / (v ^ 2 + y ^ 2))) = 0 := by
  let g : ℝ → ℝ := fun y ↦ y / (u ^ 2 + y ^ 2) - y / (v ^ 2 + y ^ 2)
  set c : ℝ := min |u| |v|
  have hc : 0 < c := lt_min (abs_pos.mpr hu) (abs_pos.mpr hv)
  have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hcu : c ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs u]
    exact sq_le_sq' (by linarith [abs_nonneg u, min_le_left |u| |v|]) (min_le_left _ _)
  have hcv : c ^ 2 ≤ v ^ 2 := by
    rw [← sq_abs v]
    exact sq_le_sq' (by linarith [abs_nonneg v, min_le_right |u| |v|]) (min_le_right _ _)
  have hcont : Continuous g :=
    (continuous_id.div (continuous_const.add (continuous_id.pow 2)) fun y ↦
      (add_pos_of_pos_of_nonneg hu2 (sq_nonneg y)).ne').sub
      (continuous_id.div (continuous_const.add (continuous_id.pow 2)) fun y ↦
        (add_pos_of_pos_of_nonneg hv2 (sq_nonneg y)).ne')
  have hint : Integrable g := by
    refine ((integrable_inv_one_add_mul_sq (inv_ne_zero hc.ne')).const_mul
      (|v ^ 2 - u ^ 2| / (2 * c ^ 3))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    have hg : g y = (v ^ 2 - u ^ 2) * y / ((u ^ 2 + y ^ 2) * (v ^ 2 + y ^ 2)) := by
      dsimp [g]; field_simp [show u ^ 2 + y ^ 2 ≠ 0 by positivity,
        show v ^ 2 + y ^ 2 ≠ 0 by positivity]; ring
    rw [Real.norm_eq_abs, hg, abs_div, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < u ^ 2 + y ^ 2),
      abs_of_pos (by positivity : 0 < v ^ 2 + y ^ 2)]
    have hy_bd : 2 * c * |y| ≤ c ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (c - |y|), sq_abs y]
    have h1 : |y| / (v ^ 2 + y ^ 2) ≤ (2 * c)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      calc |y| = (2 * c)⁻¹ * (2 * c * |y|) := by field_simp [hc.ne']
        _ ≤ (2 * c)⁻¹ * (v ^ 2 + y ^ 2) := by gcongr; linarith
    have h2 : (u ^ 2 + y ^ 2)⁻¹ ≤ (c ^ 2 + y ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    calc |v ^ 2 - u ^ 2| * |y| / ((u ^ 2 + y ^ 2) * (v ^ 2 + y ^ 2))
        = |v ^ 2 - u ^ 2| * (|y| / (v ^ 2 + y ^ 2)) * (u ^ 2 + y ^ 2)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv]; ring
      _ ≤ |v ^ 2 - u ^ 2| * (2 * c)⁻¹ * (c ^ 2 + y ^ 2)⁻¹ := by gcongr
      _ = (|v ^ 2 - u ^ 2| / (2 * c ^ 3)) * (1 + (c⁻¹ * y) ^ 2)⁻¹ := by
          rw [show (c ^ 2 + y ^ 2)⁻¹ = c⁻¹ ^ 2 * (1 + (c⁻¹ * y) ^ 2)⁻¹ by field_simp [hc.ne']]
          field_simp [hc.ne']
  have heq : (∫ y : ℝ, g y) = ∫ y : ℝ, -g y := by
    calc (∫ y : ℝ, g y) = ∫ y : ℝ, g (-y) := (MeasureTheory.integral_neg_eq_self g volume).symm
      _ = ∫ y : ℝ, -g y := integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp [g]; ring)
  rw [integral_neg] at heq; exact ⟨hint, by linarith⟩

private lemma integrable_and_verticalLineIntegral_inv_sub_inv (E a b : ℝ) (ha : a ≠ E)
    (hb : b ≠ E) :
    Complex.VerticalIntegrable (fun z ↦ (z - (a : ℂ))⁻¹ - (z - (b : ℂ))⁻¹) E ∧
      verticalLineIntegral E (fun z ↦ (z - (a : ℂ))⁻¹ - (z - (b : ℂ))⁻¹) =
        if a < E ∧ E < b then 1 else if b < E ∧ E < a then -1 else 0 := by
  set u : ℝ := E - a; set v : ℝ := E - b
  have hu : u ≠ 0 := sub_ne_zero.mpr ha.symm; have hv : v ≠ 0 := sub_ne_zero.mpr hb.symm
  have hfun : (fun y : ℝ ↦ (((E : ℂ) + (y : ℂ) * Complex.I - (a : ℂ))⁻¹ -
      ((E : ℂ) + (y : ℂ) * Complex.I - (b : ℂ))⁻¹)) = fun y : ℝ ↦
        (((u / (u ^ 2 + y ^ 2) - v / (v ^ 2 + y ^ 2) : ℝ) : ℂ) -
          (((y / (u ^ 2 + y ^ 2) - y / (v ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I)) := by
    ext y
    rw [show (E : ℂ) + (y : ℂ) * Complex.I - (a : ℂ) = (u : ℂ) + (y : ℂ) * Complex.I by
        simp only [u]; push_cast; ring,
      show (E : ℂ) + (y : ℂ) * Complex.I - (b : ℂ) = (v : ℂ) + (y : ℂ) * Complex.I by
        simp only [v]; push_cast; ring,
      inv_add_ofReal_mul_I_eq hu, inv_add_ofReal_mul_I_eq hv]; push_cast; ring
  have hre := integrable_and_integral_div_sq_add_sq hu
  have hre2 := integrable_and_integral_div_sq_add_sq hv
  have hre_diff : Integrable (fun y : ℝ ↦ u / (u ^ 2 + y ^ 2) - v / (v ^ 2 + y ^ 2)) :=
    hre.1.sub hre2.1
  obtain ⟨him_int, him_val⟩ := integrable_and_integral_im_diff hu hv
  have hint : Complex.VerticalIntegrable (fun z ↦ (z - (a : ℂ))⁻¹ - (z - (b : ℂ))⁻¹) E := by
    change Integrable _ volume; rw [hfun]
    exact (hre_diff.ofReal).sub ((him_int.ofReal).mul_const Complex.I)
  refine ⟨hint, ?_⟩
  have hint_sub : (∫ y : ℝ, (((u / (u ^ 2 + y ^ 2) - v / (v ^ 2 + y ^ 2) : ℝ) : ℂ) -
      (((y / (u ^ 2 + y ^ 2) - y / (v ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I))) =
      (∫ y : ℝ, ((u / (u ^ 2 + y ^ 2) - v / (v ^ 2 + y ^ 2) : ℝ) : ℂ)) -
      ∫ y : ℝ, (((y / (u ^ 2 + y ^ 2) - y / (v ^ 2 + y ^ 2) : ℝ) : ℂ) * Complex.I) :=
    MeasureTheory.integral_sub (hre_diff.ofReal) ((him_int.ofReal).mul_const Complex.I)
  rw [verticalLineIntegral_def, hfun, hint_sub,
    integral_complex_ofReal, integral_mul_const, integral_complex_ofReal, him_val,
    Complex.ofReal_zero, zero_mul, sub_zero, integral_sub hre.1 hre2.1, hre.2, hre2.2]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases haE : a < E <;> by_cases hbE : b < E
  · have hu0 : 0 < u := sub_pos.mpr haE
    have hv0 : 0 < v := sub_pos.mpr hbE
    have hnot1 : ¬ (b < E ∧ E < a) := fun h ↦ by linarith
    have hnot2 : ¬ (a < E ∧ E < b) := fun h ↦ by linarith
    simp only [hu0, hv0, ↓reduceIte, sub_self, Complex.ofReal_zero, mul_zero, hnot1, hnot2]
  · have hu0 : 0 < u := sub_pos.mpr haE
    have hv0 : ¬ 0 < v := not_lt.mpr (sub_nonpos.mpr (le_of_not_gt hbE))
    have hEb : E < b := lt_of_le_of_ne (not_lt.mp hbE) hb.symm
    simp only [hu0, hv0, ↓reduceIte, haE, hEb, and_self]
    push_cast; field_simp [hpi]; ring
  · have hu0 : ¬ 0 < u := not_lt.mpr (sub_nonpos.mpr (le_of_not_gt haE))
    have hv0 : 0 < v := sub_pos.mpr hbE
    have hEa : E < a := lt_of_le_of_ne (not_lt.mp haE) ha.symm
    simp only [hu0, hv0, ↓reduceIte, haE, false_and, hbE, hEa, and_self]
    push_cast; field_simp [hpi]; ring
  · have hu0 : ¬ 0 < u := not_lt.mpr (sub_nonpos.mpr (le_of_not_gt haE))
    have hv0 : ¬ 0 < v := not_lt.mpr (sub_nonpos.mpr (le_of_not_gt hbE))
    simp only [hu0, hv0, ↓reduceIte, haE, hbE, false_and, sub_self, Complex.ofReal_zero, mul_zero]

private lemma partial_fractions_of_degree_lt (P : ℂ[X]) (S : Finset ℤ) (_hS : 2 ≤ S.card)
    (hdeg : P.degree < ((S.card - 1 : ℕ) : WithBot ℕ)) :
    (∑ k ∈ S, P.eval (k : ℂ) / ∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ))) = 0 ∧
      ∀ k₀ ∈ S, ∀ z : ℂ, (∀ k ∈ S, z ≠ (k : ℂ)) →
        P.eval z / ∏ k ∈ S, (z - (k : ℂ)) =
          ∑ k ∈ S, (P.eval (k : ℂ) / ∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ))) *
            ((z - (k : ℂ))⁻¹ - (z - (k₀ : ℂ))⁻¹) := by
  have hv : Set.InjOn (Int.cast : ℤ → ℂ) S := Int.cast_injective.injOn
  have hdeg_lt : P.degree < (S.card : WithBot ℕ) :=
    lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr (Nat.sub_le S.card 1))
  have hP : P = Lagrange.interpolate S (Int.cast : ℤ → ℂ) (fun k ↦ P.eval (k : ℂ)) :=
    Lagrange.eq_interpolate hv hdeg_lt
  have hsum0 : (∑ k ∈ S, P.eval (k : ℂ) / ∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ))) = 0 := by
    have hrhs : P.coeff (S.card - 1) =
        ∑ k ∈ S, P.eval (k : ℂ) / ∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ)) := by
      nth_rw 1 [hP]; rw [Lagrange.interpolate_apply, ← Polynomial.lcoeff_apply, map_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp only [Polynomial.lcoeff_apply]
        rw [Polynomial.coeff_C_mul, ← Lagrange.natDegree_basis hv hk,
          ← Polynomial.leadingCoeff, Lagrange.leadingCoeff_basis hv hk, div_eq_mul_inv]
    exact hrhs.symm.trans (Polynomial.coeff_eq_zero_of_degree_lt hdeg)
  refine ⟨hsum0, fun k₀ hk₀ z hz ↦ ?_⟩
  have hdiv : P.eval z / ∏ k ∈ S, (z - (k : ℂ)) =
      ∑ k ∈ S, (P.eval (k : ℂ) / ∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ))) * (z - (k : ℂ))⁻¹ := by
    conv_lhs => rw [hP, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hbasis : (Lagrange.basis S (Int.cast : ℤ → ℂ) k).eval z =
        (∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ)))⁻¹ * ∏ j ∈ S.erase k, (z - (j : ℂ)) := by
      simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib]
    rw [Polynomial.eval_mul, Polynomial.eval_C, hbasis,
      ← Finset.mul_prod_erase S (fun j ↦ z - (j : ℂ)) hk]
    have h1 : ∏ j ∈ S.erase k, (z - (j : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hz j (Finset.erase_subset k S hj))
    have h2 : ∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr (Int.cast_injective.ne (Finset.ne_of_mem_erase hj).symm)
    field_simp [h1, h2, sub_ne_zero.mpr (hz k hk)]
  rw [hdiv,
    ← sub_zero (∑ k ∈ S,
      (P.eval (k : ℂ) / ∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ))) * (z - (k : ℂ))⁻¹),
    ← show ∑ k ∈ S,
      (P.eval (k : ℂ) / ∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ))) * (z - (k₀ : ℂ))⁻¹ = 0 by
      rw [← Finset.sum_mul, hsum0, zero_mul],
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma partial_fractions_mul_C_aux (c₀ : ℂ) (P : ℂ[X]) (S : Finset ℤ)
    (hS : 2 ≤ S.card) (hdeg : P.degree < ((S.card - 1 : ℕ) : WithBot ℕ)) :
    ∃ k₀ ∈ S,
      (∑ k ∈ S, c₀ * P.eval (k : ℂ) / ∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ))) = 0 ∧
      ∀ z : ℂ, (∀ k ∈ S, z ≠ (k : ℂ)) →
        (c₀ * P.eval z) / ∏ k ∈ S, (z - (k : ℂ)) =
          ∑ k ∈ S, (c₀ * P.eval (k : ℂ) / ∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ))) *
            ((z - (k : ℂ))⁻¹ - (z - (k₀ : ℂ))⁻¹) := by
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨hsum, hpf⟩ := partial_fractions_of_degree_lt P S hS hdeg
  refine ⟨k₀, hk₀, ?_, fun z hz ↦ ?_⟩
  · have h1 : (∑ k ∈ S, c₀ * (P.eval (k : ℂ) / ∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ)))) = 0 := by
      rw [← Finset.mul_sum, hsum, mul_zero]
    simpa only [mul_div_assoc] using h1
  · have h2 := congrArg (c₀ * ·) (hpf k₀ hk₀ z hz)
    rw [Finset.mul_sum] at h2
    calc (c₀ * P.eval z) / ∏ k ∈ S, (z - (k : ℂ))
        = c₀ * (P.eval z / ∏ k ∈ S, (z - (k : ℂ))) := by rw [mul_div_assoc]
      _ = ∑ k ∈ S, c₀ * ((P.eval (k : ℂ) / ∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ))) *
            ((z - (k : ℂ))⁻¹ - (z - (k₀ : ℂ))⁻¹)) := h2
      _ = ∑ k ∈ S, (c₀ * P.eval (k : ℂ) / ∏ j ∈ S.erase k, ((k : ℂ) - (j : ℂ))) *
            ((z - (k : ℂ))⁻¹ - (z - (k₀ : ℂ))⁻¹) :=
          Finset.sum_congr rfl fun k _ ↦ by ring

private noncomputable def ratLeadCoeff (ns nt : ℕ) (nx ny : ℤ) : ℂ :=
  ((ns.factorial : ℂ) / ((nt - 1).factorial : ℂ)) *
    (if nx ≥ ny then (-1 : ℂ) ^ ((nx - ny).toNat + 1) else 1)

private noncomputable def ratResidue (ns nt : ℕ) (nx ny k : ℤ) : ℂ :=
  ratLeadCoeff ns nt nx ny * (integrandPoly ns nt nx ny).eval (k : ℂ) /
    ∏ j ∈ (poleFinset ns nt nx ny).erase k, ((k : ℂ) - (j : ℂ))

private lemma integrandRational_partial_fractions {ns nt : ℕ} (hnt : 1 ≤ nt) (hle : nt ≤ ns)
    (nx ny : ℤ) :
    let S := poleFinset ns nt nx ny
    ∃ k₀ ∈ S, (∑ k ∈ S, ratResidue ns nt nx ny k = 0) ∧
      ∀ z : ℂ, (∀ k ∈ S, z ≠ (k : ℂ)) →
        integrandRational ns nt nx ny z =
          ∑ k ∈ S, ratResidue ns nt nx ny k * ((z - (k : ℂ))⁻¹ - (z - (k₀ : ℂ))⁻¹) := by
  intro S
  have hS_card : 2 ≤ S.card := two_le_card_poleFinset hnt hle nx ny
  have hdeg : (integrandPoly ns nt nx ny).degree < ((S.card - 1 : ℕ) : WithBot ℕ) := by
    have hsub := poleFinset_card_sub_natDegree (ns := ns) hnt nx ny
    have hle_deg : (integrandPoly ns nt nx ny).natDegree < S.card - 1 := by
      change (integrandPoly ns nt nx ny).natDegree < (poleFinset ns nt nx ny).card - 1; omega
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hle_deg)
  obtain ⟨k₀, hk₀, hsum, hpf⟩ := partial_fractions_mul_C_aux
    (ratLeadCoeff ns nt nx ny) (integrandPoly ns nt nx ny) S hS_card hdeg
  refine ⟨k₀, hk₀, hsum, fun z hz ↦ ?_⟩
  rw [integrandRational_eq_poly_div_prod hnt nx ny]
  change (ratLeadCoeff ns nt nx ny * (integrandPoly ns nt nx ny).eval z) /
      ∏ k ∈ S, (z - (k : ℂ)) = _
  exact hpf z hz

/-- Vertical-line integrability (`Complex.VerticalIntegrable`) along $\mathrm{Re}(z) = E$ for
$1 \le nt \le ns$ and $E$ avoiding `poleFinset`. -/
theorem verticalIntegrable_gammaKernelP_mul_gammaKernelQ {ns nt : ℕ} (hnt : 1 ≤ nt)
    (hle : nt ≤ ns) (nx ny : ℤ) {E : ℝ}
    (hE : ∀ k ∈ poleFinset ns nt nx ny, (k : ℝ) ≠ E) :
    Complex.VerticalIntegrable (fun z ↦ gammaKernelP ns z nx * gammaKernelQ nt z ny) E := by
  let S := poleFinset ns nt nx ny
  obtain ⟨k₀, hk₀, _, hpf⟩ := integrandRational_partial_fractions hnt hle nx ny
  have hint_rat : Complex.VerticalIntegrable (integrandRational ns nt nx ny) E := by
    change Integrable _ volume
    have hint_k : ∀ k ∈ S, Integrable (fun y : ℝ ↦ ratResidue ns nt nx ny k *
        (((E : ℂ) + (y : ℂ) * Complex.I - (k : ℂ))⁻¹ -
          ((E : ℂ) + (y : ℂ) * Complex.I - (k₀ : ℂ))⁻¹)) := fun k hk ↦
      (integrable_and_verticalLineIntegral_inv_sub_inv E k k₀
        (hE k hk) (hE k₀ hk₀)).1.const_mul _
    refine (MeasureTheory.integrable_finsetSum S hint_k).congr (Eventually.of_forall fun y ↦ ?_)
    exact (hpf ((E : ℂ) + (y : ℂ) * Complex.I) fun k hk heq ↦
      hE k hk (by simpa using (congrArg Complex.re heq).symm)).symm
  refine hint_rat.congr ?_
  have hae : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
    rw [ae_iff, show {y : ℝ | ¬ y ≠ 0} = {0} by ext; simp]; simp
  filter_upwards [hae] with y hy
  have hn := notMem_cancellationRays_of_im_ne_zero ns nt nx ny
    (z := (E : ℂ) + (y : ℂ) * Complex.I) (by simpa using hy)
  exact (gammaKernelP_mul_gammaKernelQ_eq_rational hnt nx ny hn.1 hn.2).symm

private lemma chu_vandermonde_neg_binom (ns nt k : ℕ) (hnt : 1 ≤ nt) (hle : nt ≤ ns) :
    (∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ j * (ns.choose (k - j) : ℤ) * ((nt + j - 1).choose j : ℤ)) =
      ((ns - nt).choose k : ℤ) := by
  let G : ℕ → ℤ[X] := fun m ↦ ∑ j ∈ Finset.range (k + 1),
    Polynomial.C ((-1 : ℤ) ^ j * ((m + j - 1).choose j : ℤ)) * Polynomial.X ^ j
  have hGc : ∀ m j, j ≤ k → (G m).coeff j = (-1 : ℤ) ^ j * ((m + j - 1).choose j : ℤ) :=
    fun m j hj ↦ by
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Ne.symm hij])
        (fun hj' ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hj')]
      simp
  have hmulX1 : ∀ (P : ℤ[X]) (i : ℕ),
      (P * (Polynomial.X + 1)).coeff i =
        if i = 0 then P.coeff 0 else P.coeff (i - 1) + P.coeff i := fun P i ↦ by
    rw [mul_add, mul_one, Polynomial.coeff_add]
    rcases i with _ | i
    · simp
    · simp [Polynomial.coeff_mul_X]
  have hstep : ∀ m, 1 ≤ m → ∀ i ≤ k,
      (G (m + 1) * (Polynomial.X + 1)).coeff i = (G m).coeff i := fun m hm i hi ↦ by
    rw [hmulX1]; rcases eq_or_ne i 0 with rfl | hi0
    · simp [hGc _ 0 (Nat.zero_le k)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
        hGc (m + 1) i hi, hGc (m + 1) (i - 1) (by omega), hGc m i hi]
      have hid : i = (i - 1) + 1 := by omega
      have hch := Nat.choose_succ_succ (m + i - 1) (i - 1)
      simp only [Nat.succ_eq_add_one] at hch
      rw [show (m + i - 1) + 1 = m + i by omega, ← hid] at hch
      rw [show (m + 1) + i - 1 = m + i by omega, show (m + 1) + (i - 1) - 1 = m + i - 1 by omega,
        show (-1 : ℤ) ^ (i - 1) = -((-1 : ℤ) ^ i) by nth_rw 2 [hid]; rw [pow_succ]; ring]
      have hchZ : ((m + i).choose i : ℤ) =
          ((m + i - 1).choose (i - 1) : ℤ) + ((m + i - 1).choose i : ℤ) := by
        exact_mod_cast hch
      linear_combination ((-1 : ℤ) ^ i) * hchZ
  have hinv : ∀ m, 1 ≤ m → ∀ i ≤ k,
      (G m * (Polynomial.X + 1) ^ m).coeff i = if i = 0 then 1 else 0 := by
    intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction d with
    | zero =>
      intro i hi; simp only [zero_add, pow_one, hmulX1]
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [hGc 1 0 (Nat.zero_le k)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi0, hGc 1 i hi,
          hGc 1 (i - 1) (by omega), show 1 + i - 1 = i by omega,
          show 1 + (i - 1) - 1 = i - 1 by omega, Nat.choose_self, Nat.choose_self]
        nth_rw 2 [show i = (i - 1) + 1 by omega]; rw [pow_succ]; ring
    | succ d ih =>
      intro i hi
      rw [show G (d + 1 + 1) * (Polynomial.X + 1) ^ (d + 1 + 1) =
          (G (d + 1 + 1) * (Polynomial.X + 1)) * (Polynomial.X + 1) ^ (d + 1) by ring,
        Polynomial.coeff_mul, Finset.sum_congr rfl fun x hx ↦ by
          rw [hstep (d + 1) (by omega) x.1
            ((Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_right _ _).trans hi)],
        ← Polynomial.coeff_mul]
      exact ih (by omega) i hi
  have hL : (G nt * (Polynomial.X + 1) ^ ns).coeff k = ∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ j * (ns.choose (k - j) : ℤ) * ((nt + j - 1).choose j : ℤ) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [hGc nt j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
        Polynomial.coeff_X_add_one_pow]; ring
  have hR : (G nt * (Polynomial.X + 1) ^ ns).coeff k = ((ns - nt).choose k : ℤ) := by
    rw [show (Polynomial.X + 1 : ℤ[X]) ^ ns =
        (Polynomial.X + 1) ^ nt * (Polynomial.X + 1) ^ (ns - nt) by
      rw [← pow_add, Nat.add_sub_of_le hle], ← mul_assoc, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single 0 (fun j hj hj0 ↦ by
        rw [hinv nt hnt j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
          ite_eq_right_iff.mpr fun h ↦ absurd h hj0, zero_mul])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h0)]
    simp [hinv nt hnt 0 (Nat.zero_le k), Polynomial.coeff_X_add_one_pow]
  exact hL.symm.trans hR

private lemma factorial_mul_prod_Ico_eq_factorial {a b : ℕ} (hab : a ≤ b) :
    a.factorial * ∏ m ∈ Finset.Ico (a + 1) (b + 1), m = b.factorial := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.prod_Ico_succ_top (by omega), ← mul_assoc, ih (by omega),
      Nat.factorial_succ, mul_comm]

private lemma neg_residue_upperPole_eq {ns nt : ℕ} (hnt : 1 ≤ nt) (nx ny : ℤ)
    (hxy : nx ≥ ny) (hst : ny - (nt : ℤ) ≥ nx - (ns : ℤ)) {j : ℕ}
    (hj : j ≤ (nx - ny).toNat) :
    -(((ns.factorial : ℂ) / ((nt - 1).factorial : ℂ)) * (-1 : ℂ) ^ ((nx - ny).toNat + 1) /
        ∏ m ∈ (poleFinset ns nt nx ny).erase (ny + (j : ℤ)),
          (((ny + (j : ℤ) : ℤ) : ℂ) - (m : ℂ))) =
      (-1 : ℂ) ^ j * (ns.choose ((nx - ny).toNat - j) : ℂ) * ((nt + j - 1).choose j : ℂ) := by
  set d : ℕ := (nx - ny).toNat; let k : ℤ := ny + (j : ℤ)
  have hfac : ∀ m : ℕ, (m.factorial : ℂ) ≠ 0 :=
    fun m ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hdisj := disjoint_upperPoleFinset_lowerPoleFinset (ns := ns) hnt nx ny
  have hk_up : k ∈ upperPoleFinset nx ny := mem_upperPoleFinset.mpr ⟨by omega, by omega⟩
  have hprod_erase : ∏ m ∈ (poleFinset ns nt nx ny).erase k, ((k : ℂ) - (m : ℂ)) =
      (∏ m ∈ (upperPoleFinset nx ny).erase k, ((k : ℂ) - (m : ℂ))) *
        ∏ m ∈ lowerPoleFinset ns nt nx ny, ((k : ℂ) - (m : ℂ)) := by
    rw [poleFinset_def, Finset.erase_union_distrib,
      Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hdisj hk_up),
      Finset.prod_union (Disjoint.mono_left (Finset.erase_subset _ _) hdisj)]
  have hup_left : (upperPoleFinset nx ny).erase k =
      (Finset.range j).image (fun i : ℕ ↦ k - ((i + 1 : ℕ) : ℤ)) ∪
        (Finset.range (d - j)).image (fun i : ℕ ↦ k + ((i + 1 : ℕ) : ℤ)) := by
    ext m; simp only [Finset.mem_erase, mem_upperPoleFinset, Finset.mem_union,
      Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨hmne, hm1, hm2⟩ ↦ (lt_or_gt_of_ne hmne).imp
      (fun _ ↦ ⟨(k - m - 1).toNat, by omega, by omega⟩)
      (fun _ ↦ ⟨(m - k - 1).toNat, by omega, by omega⟩),
      fun h ↦ by rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
        refine ⟨by omega, by omega, by omega⟩⟩
  have hdisj_ul : Disjoint
      ((Finset.range j).image (fun i : ℕ ↦ k - ((i + 1 : ℕ) : ℤ)))
      ((Finset.range (d - j)).image (fun i : ℕ ↦ k + ((i + 1 : ℕ) : ℤ))) := by
    rw [Finset.disjoint_left]; rintro m hm1 hm2
    simp only [Finset.mem_image, Finset.mem_range] at hm1 hm2
    rcases hm1 with ⟨_, _, rfl⟩; rcases hm2 with ⟨_, _, heq⟩; omega
  have hprod_up : ∏ m ∈ (upperPoleFinset nx ny).erase k, ((k : ℂ) - (m : ℂ)) =
      (j.factorial : ℂ) * ((-1 : ℂ) ^ (d - j) * ((d - j).factorial : ℂ)) := by
    rw [hup_left, Finset.prod_union hdisj_ul, Finset.prod_image (fun a _ b _ hab ↦ by omega),
      Finset.prod_image (fun a _ b _ hab ↦ by omega),
      Finset.prod_congr rfl fun i _ ↦ (by push_cast; ring :
        ((k : ℂ) - ((k - ((i + 1 : ℕ) : ℤ) : ℤ) : ℂ)) = ((i + 1 : ℕ) : ℂ)),
      Finset.prod_congr rfl fun i _ ↦ (by push_cast; ring :
        ((k : ℂ) - ((k + ((i + 1 : ℕ) : ℤ) : ℤ) : ℂ)) = (-1 : ℂ) * ((i + 1 : ℕ) : ℂ)),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Nat.cast_prod,
      ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial,
      Finset.prod_range_add_one_eq_factorial]
  have hlow_eq : lowerPoleFinset ns nt nx ny =
      (Finset.Ico (nt + j) (ns - (d - j) + 1)).image (fun m : ℕ ↦ k - (m : ℤ)) := by
    ext m; simp only [mem_lowerPoleFinset, Finset.mem_image, Finset.mem_Ico]
    exact ⟨fun ⟨hm1, hm2⟩ ↦ ⟨(k - m).toNat, by omega, by omega⟩,
      fun ⟨i, hi, hm⟩ ↦ by subst hm; omega⟩
  have hprod_low : ((nt + j - 1).factorial : ℂ) *
      ∏ m ∈ lowerPoleFinset ns nt nx ny, ((k : ℂ) - (m : ℂ)) = ((ns - (d - j)).factorial : ℂ) := by
    rw [hlow_eq, Finset.prod_image (fun a _ b _ hab ↦ by omega)]
    simp only [Int.cast_sub, Int.cast_natCast, sub_sub_cancel]
    rw [← Nat.cast_prod, ← Nat.cast_mul]
    congr 1; rw [show nt + j = (nt + j - 1) + 1 by omega]
    exact factorial_mul_prod_Ico_eq_factorial (by omega)
  have hlow_val : ∏ m ∈ lowerPoleFinset ns nt nx ny, ((k : ℂ) - (m : ℂ)) =
      ((ns - (d - j)).factorial : ℂ) / ((nt + j - 1).factorial : ℂ) :=
    eq_div_of_mul_eq (hfac _) (by rw [mul_comm]; exact hprod_low)
  have hch1 : ((ns.factorial : ℂ) / (((d - j).factorial : ℂ) * ((ns - (d - j)).factorial : ℂ))) =
      (ns.choose (d - j) : ℂ) :=
    div_eq_of_eq_mul (mul_ne_zero (hfac _) (hfac _)) (by exact_mod_cast (by
      rw [← mul_assoc]
      exact (Nat.choose_mul_factorial_mul_factorial (by omega : d - j ≤ ns)).symm))
  have hch2 : (((nt + j - 1).factorial : ℂ) / ((j.factorial : ℂ) * ((nt - 1).factorial : ℂ))) =
      ((nt + j - 1).choose j : ℂ) :=
    div_eq_of_eq_mul (mul_ne_zero (hfac _) (hfac _)) (by
      have hsub_eq : (nt + j - 1) - j = nt - 1 := by omega
      exact_mod_cast (by rw [← mul_assoc, ← hsub_eq]
                         exact (Nat.choose_mul_factorial_mul_factorial
                           (by omega : j ≤ nt + j - 1)).symm))
  have hpow_sign : -((-1 : ℂ) ^ (d + 1) / (-1 : ℂ) ^ (d - j)) = (-1 : ℂ) ^ j := by
    rw [show d + 1 = (d - j) + j + 1 by omega, pow_add, pow_add, pow_one]
    field_simp [pow_ne_zero (d - j) (by norm_num : (-1 : ℂ) ≠ 0)]
  change -(((ns.factorial : ℂ) / ((nt - 1).factorial : ℂ)) * (-1 : ℂ) ^ (d + 1) /
    ∏ m ∈ (poleFinset ns nt nx ny).erase k, ((k : ℂ) - (m : ℂ))) = _
  rw [hprod_erase, hprod_up, hlow_val, ← hch1, ← hch2, ← hpow_sign]
  field_simp [hfac _, pow_ne_zero (d - j) (by norm_num : (-1 : ℂ) ≠ 0)]

/-- **Exact Bromwich vertical-line evaluation of the discrete heat kernel**:
for $1 \le nt \le ns$, $nx, ny \in \mathbb{Z}$, and $E \in (\max(nx - ns, ny - nt), \min(nx, ny))$,
$\frac{1}{2\pi} \int_{\mathbb{R}} P_{ns}(E + iy, nx) Q_{nt}(E + iy, ny)\,dy =
\mathbf{1}_{nx \ge ny} \binom{ns - nt}{nx - ny}$. -/
theorem verticalLineIntegral_gammaKernelP_mul_gammaKernelQ
    {ns nt : ℕ} (hnt : 1 ≤ nt) (hle : nt ≤ ns) (nx ny : ℤ) {E : ℝ}
    (hleft : max ((nx - (ns : ℤ) : ℤ) : ℝ) ((ny - (nt : ℤ) : ℤ) : ℝ) < E)
    (hright : E < min (nx : ℝ) (ny : ℝ)) :
    verticalLineIntegral E (fun z ↦ gammaKernelP ns z nx * gammaKernelQ nt z ny) =
      if nx ≥ ny then (discreteHeatKernel ((ns : ℤ) - (nt : ℤ)) (nx - ny) : ℂ) else 0 := by
  let S := poleFinset ns nt nx ny
  have hE : ∀ k ∈ S, (k : ℝ) ≠ E := fun k hk heq ↦ by
    rw [mem_poleFinset] at hk
    rcases hk with ⟨hk1, _⟩ | ⟨_, hk2⟩
    · exact ((by linarith [(Int.cast_le (R := ℝ)).mpr hk1] : (ny : ℝ) ≤ E)).not_gt
        (hright.trans_le (min_le_right _ _))
    · exact ((by linarith [(Int.cast_le (R := ℝ)).mpr hk2] :
        E ≤ ((ny - (nt : ℤ) : ℤ) : ℝ))).not_gt ((le_max_right _ _).trans_lt hleft)
  let r : ℤ → ℂ := ratResidue ns nt nx ny
  obtain ⟨k₀, hk₀, hsum_r, hpf⟩ := integrandRational_partial_fractions hnt hle nx ny
  have hstrip : (fun y : ℝ ↦ gammaKernelP ns ((E : ℂ) + (y : ℂ) * Complex.I) nx *
      gammaKernelQ nt ((E : ℂ) + (y : ℂ) * Complex.I) ny) = fun y : ℝ ↦
      ∑ k ∈ S, r k * (((E : ℂ) + (y : ℂ) * Complex.I - (k : ℂ))⁻¹ -
        ((E : ℂ) + (y : ℂ) * Complex.I - (k₀ : ℂ))⁻¹) := funext fun y ↦ by
    rw [gammaKernelP_mul_gammaKernelQ_eq_rational_of_mem_strip hnt nx ny
      (by simpa using hleft) (by simpa using hright)]
    exact hpf _ fun k hk heq ↦ hE k hk (by simpa using (congrArg Complex.re heq).symm)
  have hint_k : ∀ k ∈ S, Integrable (fun y : ℝ ↦ r k *
      (((E : ℂ) + (y : ℂ) * Complex.I - (k : ℂ))⁻¹ -
        ((E : ℂ) + (y : ℂ) * Complex.I - (k₀ : ℂ))⁻¹)) := fun k hk ↦
    (integrable_and_verticalLineIntegral_inv_sub_inv E k k₀
      (hE k hk) (hE k₀ hk₀)).1.const_mul (r k)
  have hv_sum : verticalLineIntegral E (fun z ↦ gammaKernelP ns z nx * gammaKernelQ nt z ny) =
      ∑ k ∈ S, r k * verticalLineIntegral E (fun z ↦ (z - (k : ℂ))⁻¹ - (z - (k₀ : ℂ))⁻¹) := by
    rw [verticalLineIntegral_def, hstrip, MeasureTheory.integral_finsetSum S hint_k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [verticalLineIntegral_def, integral_const_mul]; ring
  have hsign : ∀ a b : ℝ, a ≠ E → b ≠ E →
      (if a < E ∧ E < b then (1 : ℂ) else if b < E ∧ E < a then -1 else 0) =
      (if a < E then (1 : ℂ) else 0) - (if b < E then (1 : ℂ) else 0) := fun a b ha' hb' ↦ by
    rcases lt_or_gt_of_ne ha' with ha1 | ha1 <;> rcases lt_or_gt_of_ne hb' with hb1 | hb1 <;>
      simp [ha1, hb1, ha1.not_gt, hb1.not_gt]
  have hstep1 : (∑ k ∈ S, r k * verticalLineIntegral E
      (fun z ↦ (z - (k : ℂ))⁻¹ - (z - (k₀ : ℂ))⁻¹)) =
      ∑ k ∈ S, if (k : ℝ) < E then r k else 0 := by
    have hcongr : ∀ k ∈ S, r k * verticalLineIntegral E
        (fun z ↦ (z - (k : ℂ))⁻¹ - (z - (k₀ : ℂ))⁻¹) =
        (if (k : ℝ) < E then r k else 0) - r k * (if (k₀ : ℝ) < E then (1 : ℂ) else 0) :=
      fun k hk ↦ by
        have hval := (integrable_and_verticalLineIntegral_inv_sub_inv E k k₀
          (hE k hk) (hE k₀ hk₀)).2
        simp only [Complex.ofReal_intCast] at hval
        rw [hval, hsign (k : ℝ) (k₀ : ℝ) (hE k hk) (hE k₀ hk₀)]
        split_ifs <;> ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_r,
      zero_mul, sub_zero]
  have hstep2 : (∑ k ∈ S, if (k : ℝ) < E then r k else 0) =
      -∑ k ∈ S, if E < (k : ℝ) then r k else 0 :=
    eq_neg_of_add_eq_zero_left <| by
      have hsp : ∀ k ∈ S, (if (k : ℝ) < E then r k else 0) +
          (if E < (k : ℝ) then r k else 0) = r k := fun k hk ↦ by
        rcases lt_or_gt_of_ne (hE k hk) with h | h <;> simp [h, h.not_gt]
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hsp, hsum_r]
  rw [hv_sum, hstep1]
  by_cases hxy : nx ≥ ny
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxy h]
    by_cases hst : ny - (nt : ℤ) ≥ nx - (ns : ℤ)
    · rw [hstep2]
      have hS_split : (∑ k ∈ S, if E < (k : ℝ) then r k else 0) =
          ∑ k ∈ upperPoleFinset nx ny, r k := by
        rw [show S = upperPoleFinset nx ny ∪ lowerPoleFinset ns nt nx ny from rfl,
          Finset.sum_union (disjoint_upperPoleFinset_lowerPoleFinset hnt nx ny),
          Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h' ↦ absurd
            (lt_of_lt_of_le (hright.trans_le (min_le_right _ _))
              (by exact_mod_cast (mem_upperPoleFinset.mp hk).1)) h',
          Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h'
            (lt_of_le_of_lt (by exact_mod_cast (mem_lowerPoleFinset.mp hk).2)
              ((le_max_right _ _).trans_lt hleft)).not_gt, add_zero]
      set d : ℕ := (nx - ny).toNat
      have hup_eq : upperPoleFinset nx ny =
          (Finset.range (d + 1)).image (fun j : ℕ ↦ ny + (j : ℤ)) := by
        ext k; simp only [mem_upperPoleFinset, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(k - ny).toNat, by omega, by omega⟩,
          fun ⟨j, hj, hk⟩ ↦ by subst hk; omega⟩
      rw [hS_split, ← Finset.sum_neg_distrib, hup_eq,
        Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      have hpoly_one : integrandPoly ns nt nx ny = 1 := by
        simp [integrandPoly, not_lt.mpr hxy, not_lt.mpr hst]
      have hr_eval : ∀ j ∈ Finset.range (d + 1), -r (ny + (j : ℤ)) =
          (-1 : ℂ) ^ j * (ns.choose (d - j) : ℂ) * ((nt + j - 1).choose j : ℂ) :=
        fun j hj ↦ by
          dsimp [r, ratResidue, ratLeadCoeff]
          rw [hpoly_one, Polynomial.eval_one, mul_one, ite_eq_left_iff.mpr fun h ↦ absurd hxy h]
          exact neg_residue_upperPole_eq hnt nx ny hxy hst
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      rw [Finset.sum_congr rfl hr_eval]
      have hcv := congrArg (Int.cast (R := ℂ)) (chu_vandermonde_neg_binom ns nt d hnt hle)
      push_cast at hcv; rw [hcv]
      have hdk : discreteHeatKernel ((ns : ℤ) - (nt : ℤ)) (nx - ny) = ((ns - nt).choose d : ℤ) := by
        rw [show ((ns : ℤ) - (nt : ℤ)) = ((ns - nt : ℕ) : ℤ) by omega,
          show nx - ny = (d : ℤ) by omega, discreteHeatKernel_natCast]
      rw [hdk]; push_cast; rfl
    · rw [Finset.sum_eq_zero fun k hk ↦ by
        rw [show S = upperPoleFinset nx ny ∪ lowerPoleFinset ns nt nx ny from rfl,
          Finset.mem_union, mem_upperPoleFinset, mem_lowerPoleFinset] at hk
        rcases hk with ⟨hk1, _⟩ | ⟨hk1, hk2⟩
        · exact ite_eq_right_iff.mpr fun h' ↦ absurd h'
            (lt_of_lt_of_le (hright.trans_le (min_le_right _ _))
              (by exact_mod_cast hk1)).not_gt
        · exfalso; omega, discreteHeatKernel_of_lt (by omega), Int.cast_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy, hstep2, Finset.sum_eq_zero fun k hk ↦ by
      rw [show S = upperPoleFinset nx ny ∪ lowerPoleFinset ns nt nx ny from rfl,
        Finset.mem_union, mem_upperPoleFinset, mem_lowerPoleFinset] at hk
      rcases hk with ⟨hk1, hk2⟩ | ⟨_, hk2⟩
      · exfalso; omega
      · exact ite_eq_right_iff.mpr fun h' ↦ absurd h'
          (lt_of_le_of_lt (by exact_mod_cast hk2)
            ((le_max_right _ _).trans_lt hleft)).not_gt, neg_zero]

/-- Non-vacuity witness for `verticalLineIntegral_gammaKernelP_mul_gammaKernelQ`: for `ns = 4`,
`nt = 2`, `E = -1/2`, the vertical integral yields `2` at `(nx, ny) = (1, 0)` and `0` at
`(nx, ny) = (0, 1)`. -/
theorem verticalLineIntegral_gammaKernelP_mul_gammaKernelQ_witness :
    verticalLineIntegral (-1 / 2 : ℝ) (fun z ↦ gammaKernelP 4 z 1 * gammaKernelQ 2 z 0) = 2 ∧
      verticalLineIntegral (-1 / 2 : ℝ) (fun z ↦ gammaKernelP 4 z 0 * gammaKernelQ 2 z 1) = 0 := by
  have h1 := verticalLineIntegral_gammaKernelP_mul_gammaKernelQ (ns := 4) (nt := 2)
    (by norm_num) (by norm_num) 1 0 (E := -1 / 2) (by norm_num) (by norm_num)
  have h2 := verticalLineIntegral_gammaKernelP_mul_gammaKernelQ (ns := 4) (nt := 2)
    (by norm_num) (by norm_num) 0 1 (E := -1 / 2) (by norm_num) (by norm_num)
  rw [ite_eq_left_iff.mpr (by omega), show ((4 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = (2 : ℕ) by rfl,
    show (1 : ℤ) - 0 = (1 : ℕ) by rfl, discreteHeatKernel_natCast] at h1
  rw [ite_eq_right_iff.mpr (by omega)] at h2
  norm_num at h1
  rw [← neg_div] at h1
  rw [Int.cast_one, Int.cast_zero] at h2
  exact ⟨h1, h2⟩

end Combinatorics.LozengeTiling
