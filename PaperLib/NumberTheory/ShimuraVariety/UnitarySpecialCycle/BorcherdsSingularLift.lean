/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.KudlaRapoportDegree
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SpecialDivisorGreen
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Borcherds Singular Theta Lifts, Regularized Integrals, and CM-Value Decompositions

This module develops the constant-term pairing `CT⟨f, Θ⟩`, the truncated-domain and
Harvey–Moore `s`-Mellin regularized Borcherds singular theta-lift integrals, and the CM-value
decomposition into finite intersection heights plus Archimedean Kudla/Bruinier special-divisor
Green contributions on unitary Shimura varieties, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Principal-Part Fourier Expansions and Constant-Term Pairing `CT⟨f, g⟩`**:
   For weakly holomorphic principal-part inputs `f : ℤ →₀ R` (and vector-valued inputs
   `f : Disc → (ℤ →₀ R)` over any finite discriminant index `Disc`), defines `polarPart`,
   `holoPart`, `borcherdsConstTerm f g = ∑_n f(n) g(-n)`, and `vecBorcherdsConstTerm`, proving
   bilinearity, polar/zero-mode decomposition against holomorphic series, exact cuspidal vanishing,
   adjointness, and exact matching with the `0`-th coefficient of the Laurent convolution product
   in `AddMonoidAlgebra R ℤ`.
2. **Borcherds Truncated-Domain and Harvey–Moore `s`-Mellin Integral Regularizations**:
   Defines the truncated constant and exponential Fourier modes `borcherdsTruncConst`,
   `borcherdsTruncMode`, the full truncated series `borcherdsTruncSeries`, and the `s`-Mellin
   regularized constant mode `borcherdsMellinConst`. Proves that subtracting the logarithmic
   divergence `c₀ log T` as `T → ∞` yields `-c₀ log y₀ + archimedeanGreenTail a y₀` with explicit
   exponential rate bounds, and proves exact equivalence with the `s → 0⁺` Mellin pole subtraction
   `borcherdsMellinConst c₀ y₀ s - c₀ / s → -c₀ log y₀`.
3. **Borcherds Singular Theta-Lift CM-Value Decomposition (Schofer / Bruinier–Yang / BHKRY)**:
   Defines `natExt`, `arithGenSeries`, `borcherdsCMValue`, `borcherdsKRArithLift`, and
   `vecBorcherdsCMValue`, proving exact decomposition of CM-averaged Borcherds lifts into constant
   term plus finite arithmetic intersection pairing plus Archimedean CM-averaged special-divisor
   Green value, exact `U(d, 1)`-transport invariance, strict positivity of finite Kudla–Rapoport
   principal-part pairings, and explicit exponential convergence of `borcherdsKRArithLift` as
   `y → ∞`.

## References

* R. E. Borcherds, *Automorphic forms with singularities on Grassmannians*, Invent. Math. **132**
  (1998), no. 3, 491–562.
* J. H. Bruinier, *Borcherds Products on `O(2, l)` and Chern Classes of Heegner Divisors*,
  Lecture Notes in Mathematics **1780**, Springer, Berlin (2002), Chapters 2–3.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), 631–681.
* J. Schofer, *Borcherds forms and generalizations of singular moduli*, J. Reine Angew. Math.
  **629** (2009), 1–36.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
-/

public noncomputable section

open Complex Filter Finset MeasureTheory Set Topology
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.SpecialDivisorGreen
open scoped BigOperators Matrix Real

namespace PaperLib.BorcherdsSingularLift

/-! ### Section 1: Principal-Part Fourier Expansions and Constant-Term Pairing `CT⟨f, g⟩` -/

section ConstantTermPairing

variable {R : Type*} [CommRing R]

/-- Polar (strictly negative-index) principal part of a Fourier expansion `f : ℤ →₀ R`. -/
@[expose]
def polarPart (f : ℤ →₀ R) : ℤ →₀ R :=
  f.filter (· < 0)

/-- Non-negative (holomorphic) part of a Fourier expansion `f : ℤ →₀ R`. -/
@[expose]
def holoPart (f : ℤ →₀ R) : ℤ →₀ R :=
  f.filter (0 ≤ ·)

/-- Exact splitting `polarPart f + holoPart f = f`. -/
theorem polarPart_add_holoPart (f : ℤ →₀ R) : polarPart f + holoPart f = f := by
  ext n
  unfold polarPart holoPart
  simp only [Finsupp.add_apply, Finsupp.filter_apply]
  by_cases hn : n < 0
  · have hge : ¬ (0 ≤ n) := not_le.mpr hn
    simp [hn, hge]
  · have hge : 0 ≤ n := not_lt.mp hn
    simp [hn, hge]

/-- Pointwise evaluation of `polarPart f` at negative indices `n < 0`. -/
theorem polarPart_apply_of_neg (f : ℤ →₀ R) {n : ℕ} (hn : 0 < n) :
    polarPart f (-(n : ℤ)) = f (-(n : ℤ)) :=
  Finsupp.filter_apply_pos (· < 0) f (by omega)

/-- Vanishing of `polarPart f` at non-negative indices `0 ≤ n`. -/
theorem polarPart_apply_of_nonneg (f : ℤ →₀ R) {n : ℤ} (hn : 0 ≤ n) :
    polarPart f n = 0 := by
  unfold polarPart
  have hnot : ¬ (n < 0) := not_lt.mpr hn
  simp [hnot]

private lemma neg_of_mem_polarPart_support {f : ℤ →₀ R} {n : ℤ}
    (hn : n ∈ (polarPart f).support) : n < 0 := by
  have h := Finsupp.mem_support_iff.mp hn
  unfold polarPart at h
  by_contra hnot
  exact h (by simp [hnot])

/-- Scalar Borcherds constant-term pairing `CT⟨f, g⟩ = ∑_{n ∈ ℤ} f(n) · g(-n)`. -/
@[expose]
def borcherdsConstTerm (f : ℤ →₀ R) (g : ℤ → R) : R :=
  f.sum fun n c ↦ c * g (-n)

/-- Expansion of `borcherdsConstTerm f g` as a finite sum over `f.support`. -/
theorem borcherdsConstTerm_eq_sum (f : ℤ →₀ R) (g : ℤ → R) :
    borcherdsConstTerm f g = ∑ n ∈ f.support, f n * g (-n) :=
  rfl

@[simp]
theorem borcherdsConstTerm_zero_left (g : ℤ → R) : borcherdsConstTerm (0 : ℤ →₀ R) g = 0 := by
  simp [borcherdsConstTerm]

@[simp]
theorem borcherdsConstTerm_zero_right (f : ℤ →₀ R) :
    borcherdsConstTerm f (0 : ℤ → R) = 0 := by
  simp [borcherdsConstTerm]

@[simp]
theorem borcherdsConstTerm_single (n : ℤ) (c : R) (g : ℤ → R) :
    borcherdsConstTerm (Finsupp.single n c) g = c * g (-n) := by
  simp [borcherdsConstTerm]

/-- Left additivity of `borcherdsConstTerm`. -/
theorem borcherdsConstTerm_add_left (f₁ f₂ : ℤ →₀ R) (g : ℤ → R) :
    borcherdsConstTerm (f₁ + f₂) g = borcherdsConstTerm f₁ g + borcherdsConstTerm f₂ g := by
  unfold borcherdsConstTerm
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ a b ↦ add_mul a b _)

/-- Right additivity of `borcherdsConstTerm`. -/
theorem borcherdsConstTerm_add_right (f : ℤ →₀ R) (g₁ g₂ : ℤ → R) :
    borcherdsConstTerm f (fun n ↦ g₁ n + g₂ n) =
      borcherdsConstTerm f g₁ + borcherdsConstTerm f g₂ := by
  simp only [borcherdsConstTerm_eq_sum, mul_add, Finset.sum_add_distrib]

/-- Left scalar linearity of `borcherdsConstTerm`. -/
theorem borcherdsConstTerm_smul_left (a : R) (f : ℤ →₀ R) (g : ℤ → R) :
    borcherdsConstTerm (a • f) g = a * borcherdsConstTerm f g := by
  have h : borcherdsConstTerm (a • f) g =
      ∑ n ∈ f.support, (a * f n) * g (-n) := by
    unfold borcherdsConstTerm
    rw [Finsupp.sum_of_support_subset (a • f) Finsupp.support_smul (fun n c ↦ c * g (-n))
      (fun _ _ ↦ zero_mul _)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [smul_eq_mul]
  rw [h, borcherdsConstTerm_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- Right scalar linearity of `borcherdsConstTerm`. -/
theorem borcherdsConstTerm_smul_right (a : R) (f : ℤ →₀ R) (g : ℤ → R) :
    borcherdsConstTerm f (fun n ↦ a * g n) = a * borcherdsConstTerm f g := by
  rw [borcherdsConstTerm_eq_sum, borcherdsConstTerm_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- **Polar-Plus-Zero Decomposition Against Holomorphic Series**: whenever `g` has no negative
Fourier coefficients (`∀ m < 0, g m = 0`), `CT⟨f, g⟩` depends solely on `f(0)` and `polarPart f`.
-/
theorem borcherdsConstTerm_eq_zero_add_polar (f : ℤ →₀ R) {g : ℤ → R}
    (hg : ∀ m : ℤ, m < 0 → g m = 0) :
    borcherdsConstTerm f g = f 0 * g 0 + borcherdsConstTerm (polarPart f) g := by
  conv_lhs => rw [← polarPart_add_holoPart f]
  rw [borcherdsConstTerm_add_left, add_comm]
  congr 1
  rw [borcherdsConstTerm_eq_sum]
  by_cases h0 : (0 : ℤ) ∈ (holoPart f).support
  · rw [Finset.sum_eq_single (0 : ℤ)]
    · unfold holoPart
      simp
    · intro n hn hne
      have hge : 0 ≤ n := (Finsupp.mem_support_iff.mp hn |> fun h ↦ by
        unfold holoPart at h
        by_contra hlt
        exact h (by simp [hlt]))
      have hpos : 0 < n := lt_of_le_of_ne hge (Ne.symm hne)
      rw [hg (-n) (neg_lt_zero.mpr hpos), mul_zero]
    · intro hnot
      exact absurd h0 hnot
  · have hf0 : f 0 = 0 := by
      have h := Finsupp.notMem_support_iff.mp h0
      unfold holoPart at h
      simpa using h
    rw [hf0, zero_mul]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hne : n ≠ 0 := fun h ↦ h0 (h ▸ hn)
    have hge : 0 ≤ n := by
      have h := Finsupp.mem_support_iff.mp hn
      unfold holoPart at h
      by_contra hlt
      exact h (by simp [hlt])
    have hpos : 0 < n := lt_of_le_of_ne hge (Ne.symm hne)
    rw [hg (-n) (neg_lt_zero.mpr hpos), mul_zero]

/-- **Natural-Index Principal-Part Formula**: for any holomorphic `g` (`∀ m < 0, g m = 0`),
`CT⟨f, g⟩ = f(0) g(0) + ∑_{m ∈ polarIdx(f)} f(-m) g(m)`. -/
theorem borcherdsConstTerm_eq_nat_sum (f : ℤ →₀ R) {g : ℤ → R}
    (hg : ∀ m : ℤ, m < 0 → g m = 0) :
    borcherdsConstTerm f g =
      f 0 * g 0 +
        ∑ m ∈ (polarPart f).support.image Int.natAbs, f (-(m : ℤ)) * g (m : ℤ) := by
  rw [borcherdsConstTerm_eq_zero_add_polar f hg, borcherdsConstTerm_eq_sum]
  congr 1
  symm
  refine Finset.sum_nbij (fun m : ℕ ↦ -(m : ℤ)) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
    have hneg : -(n.natAbs : ℤ) = n := by omega
    rwa [hneg]
  · intro m₁ _ m₂ _ h
    exact Int.ofNat.inj (neg_inj.mp h)
  · intro n hn
    have hn_mem : n ∈ (polarPart f).support := Finset.mem_coe.mp hn
    have hn_neg : n < 0 := neg_of_mem_polarPart_support hn_mem
    refine ⟨n.natAbs, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hn_mem), ?_⟩
    dsimp only
    omega
  · intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
    have hpos : 0 < n.natAbs := by omega
    rw [polarPart_apply_of_neg f hpos, neg_neg]

/-- **Pure Constant-Term Collapse for Holomorphic Inputs**: if `polarPart f = 0` and `g` is
holomorphic, then `CT⟨f, g⟩ = f(0) · g(0)`. -/
theorem borcherdsConstTerm_of_polarPart_zero {f : ℤ →₀ R} (hf : polarPart f = 0)
    {g : ℤ → R} (hg : ∀ m : ℤ, m < 0 → g m = 0) :
    borcherdsConstTerm f g = f 0 * g 0 := by
  rw [borcherdsConstTerm_eq_zero_add_polar f hg, hf, borcherdsConstTerm_zero_left, add_zero]

/-- **Exact Vanishing for Cuspidal Inputs**: if `f(n) = 0` for all `n ≤ 0` and `g` is
holomorphic, then `CT⟨f, g⟩ = 0`. -/
theorem borcherdsConstTerm_of_cuspidal {f : ℤ →₀ R} (hf : ∀ n : ℤ, n ≤ 0 → f n = 0)
    {g : ℤ → R} (hg : ∀ m : ℤ, m < 0 → g m = 0) :
    borcherdsConstTerm f g = 0 := by
  have hpol : polarPart f = 0 := by
    ext n
    unfold polarPart
    by_cases hn : n < 0
    · simp [hn, hf n (le_of_lt hn)]
    · simp [hn]
  rw [borcherdsConstTerm_of_polarPart_zero hpol hg, hf 0 le_rfl, zero_mul]

/-- **Exact Laurent-Product Constant-Term Identification**: in `AddMonoidAlgebra R ℤ`,
`borcherdsConstTerm f.coeff g.coeff` coincides with the `0`-th coefficient `(f * g).coeff 0`. -/
theorem borcherdsConstTerm_eq_mul_zero (f g : AddMonoidAlgebra R ℤ) :
    borcherdsConstTerm f.coeff (fun n ↦ g.coeff n) = (f * g).coeff 0 := by
  rw [AddMonoidAlgebra.coeff_mul, borcherdsConstTerm]
  refine Finsupp.sum_congr fun n _ ↦ ?_
  rw [Finsupp.sum_eq_single (-n)]
  · simp
  · intro m _ hne
    have hadd : n + m ≠ 0 := fun h ↦ hne (eq_neg_of_add_eq_zero_right h)
    simp [hadd]
  · intro _
    simp

/-- Vector-valued Borcherds constant-term pairing `CT⟨f, g⟩ = ∑_{γ : Disc} CT⟨f γ, g γ⟩` over a
finite discriminant group `Disc`. -/
@[expose]
def vecBorcherdsConstTerm {Disc : Type*} [Fintype Disc] (f : Disc → (ℤ →₀ R))
    (g : Disc → ℤ → R) : R :=
  ∑ γ : Disc, borcherdsConstTerm (f γ) (g γ)

/-- Left additivity of `vecBorcherdsConstTerm`. -/
theorem vecBorcherdsConstTerm_add_left {Disc : Type*} [Fintype Disc]
    (f₁ f₂ : Disc → (ℤ →₀ R)) (g : Disc → ℤ → R) :
    vecBorcherdsConstTerm (fun γ ↦ f₁ γ + f₂ γ) g =
      vecBorcherdsConstTerm f₁ g + vecBorcherdsConstTerm f₂ g := by
  unfold vecBorcherdsConstTerm
  simp_rw [borcherdsConstTerm_add_left]
  exact Finset.sum_add_distrib

/-- Right additivity of `vecBorcherdsConstTerm`. -/
theorem vecBorcherdsConstTerm_add_right {Disc : Type*} [Fintype Disc]
    (f : Disc → (ℤ →₀ R)) (g₁ g₂ : Disc → ℤ → R) :
    vecBorcherdsConstTerm f (fun γ n ↦ g₁ γ n + g₂ γ n) =
      vecBorcherdsConstTerm f g₁ + vecBorcherdsConstTerm f g₂ := by
  unfold vecBorcherdsConstTerm
  simp_rw [borcherdsConstTerm_add_right]
  exact Finset.sum_add_distrib

/-- Scalar linearity of `vecBorcherdsConstTerm`. -/
theorem vecBorcherdsConstTerm_smul_left {Disc : Type*} [Fintype Disc] (a : R)
    (f : Disc → (ℤ →₀ R)) (g : Disc → ℤ → R) :
    vecBorcherdsConstTerm (fun γ ↦ a • f γ) g = a * vecBorcherdsConstTerm f g := by
  unfold vecBorcherdsConstTerm
  simp_rw [borcherdsConstTerm_smul_left, ← Finset.mul_sum]

end ConstantTermPairing

/-! ### Section 2: Borcherds Truncated-Domain and Harvey–Moore `s`-Mellin Regularizations -/

section RegularizedThetaIntegral

/-- Truncated fundamental-domain integral of the constant Fourier mode `c₀ / y` over `[y₀, T]`. -/
@[expose]
def borcherdsTruncConst (c₀ y₀ T : ℝ) : ℝ :=
  ∫ y in y₀..T, c₀ / y

/-- **Exact Logarithmic Divergence Subtraction on the Constant Mode**:
`∫_{y₀}^T (c₀ / y) dy - c₀ log T = -c₀ log y₀` for all `0 < y₀` and `0 < T`. -/
theorem borcherdsTruncConst_sub_log (c₀ : ℝ) {y₀ T : ℝ} (hy₀ : 0 < y₀) (hT : 0 < T) :
    borcherdsTruncConst c₀ y₀ T - c₀ * Real.log T = -c₀ * Real.log y₀ := by
  unfold borcherdsTruncConst
  have h0 : (0 : ℝ) ∉ Set.uIcc y₀ T := fun hmem ↦
    absurd (lt_min hy₀ hT) (not_lt.mpr hmem.1)
  have heq : (∫ y in y₀..T, c₀ / y) = c₀ * ∫ y in y₀..T, y⁻¹ := by
    simp_rw [div_eq_mul_inv]
    exact intervalIntegral.integral_const_mul c₀ _
  rw [heq, integral_inv h0, Real.log_div hT.ne' hy₀.ne']
  ring

/-- Truncated fundamental-domain integral of a positive-frequency mode `exp(-α y) / y` over
`[y₀, T]`. -/
@[expose]
def borcherdsTruncMode (α y₀ T : ℝ) : ℝ :=
  ∫ y in y₀..T, Real.exp (-(α * y)) / y

/-- **Exact Kudla Exponential-Integral Evaluation of `borcherdsTruncMode`**:
for `α > 0` and `0 < y₀ ≤ T`, `borcherdsTruncMode α y₀ T = E₁(α y₀) - E₁(α T)`. -/
theorem borcherdsTruncMode_eq_expIntegralOne_sub {α y₀ T : ℝ} (hα : 0 < α) (hy₀ : 0 < y₀)
    (hle : y₀ ≤ T) :
    borcherdsTruncMode α y₀ T = expIntegralOne (α * y₀) - expIntegralOne (α * T) := by
  unfold borcherdsTruncMode
  rw [expIntegralOne_sub_eq_integral_Ioc (mul_pos hα hy₀) (mul_le_mul_of_nonneg_left hle hα.le),
    ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hle hα.le)]
  have hcomp :=
    intervalIntegral.integral_comp_mul_left (fun v : ℝ ↦ Real.exp (-v) / v) (a := y₀) (b := T)
      hα.ne'
  rw [smul_eq_mul] at hcomp
  have hcongr : (∫ y in y₀..T, Real.exp (-(α * y)) / y) =
      α * ∫ y in y₀..T, Real.exp (-(α * y)) / (α * y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    field_simp [hα.ne']
  rw [hcongr, hcomp, mul_inv_cancel_left₀ hα.ne']

/-- Explicit exponential truncation error for a single decaying Fourier mode:
`|borcherdsTruncMode α y₀ T - E₁(α y₀)| ≤ exp(-(α T)) / (α T)`. -/
theorem abs_borcherdsTruncMode_sub_le {α y₀ T : ℝ} (hα : 0 < α) (hy₀ : 0 < y₀) (hle : y₀ ≤ T) :
    |borcherdsTruncMode α y₀ T - expIntegralOne (α * y₀)| ≤
      Real.exp (-(α * T)) / (α * T) := by
  have hT_pos : 0 < α * T := mul_pos hα (lt_of_lt_of_le hy₀ hle)
  rw [borcherdsTruncMode_eq_expIntegralOne_sub hα hy₀ hle, sub_sub_cancel_left, abs_neg,
    abs_of_pos (expIntegralOne_pos hT_pos)]
  exact expIntegralOne_le_exp_div hT_pos

/-- Convergence of the truncated decaying mode `borcherdsTruncMode α y₀ T → E₁(α y₀)` as `T → ∞`. -/
theorem tendsto_borcherdsTruncMode {α y₀ : ℝ} (hα : 0 < α) (hy₀ : 0 < y₀) :
    Tendsto (fun T : ℝ ↦ borcherdsTruncMode α y₀ T) atTop (𝓝 (expIntegralOne (α * y₀))) := by
  have htail : Tendsto (fun T : ℝ ↦ expIntegralOne (α * T)) atTop (𝓝 0) := by
    have hup : Tendsto (fun T : ℝ ↦ Real.exp (-(α * T)) / (α * T)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun T : ℝ ↦ Real.exp (-(α * T))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (by simpa [neg_mul] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
      have hden : Tendsto (fun T : ℝ ↦ α * T) atTop atTop :=
        tendsto_id.const_mul_atTop hα
      simpa [div_zero] using hnum.div_atTop hden
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · exact Eventually.of_forall fun T ↦ expIntegralOne_nonneg (α * T)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact expIntegralOne_le_exp_div (mul_pos hα hT)
  have hlim : Tendsto (fun T : ℝ ↦ expIntegralOne (α * y₀) - expIntegralOne (α * T)) atTop
      (𝓝 (expIntegralOne (α * y₀))) := by
    simpa using tendsto_const_nhds.sub htail
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop y₀] with T hT
  exact (borcherdsTruncMode_eq_expIntegralOne_sub hα hy₀ hT).symm

/-- Truncated Borcherds series integral combining the constant mode `c₀ / y` and exponentially
decaying positive-frequency modes `a(m) exp(-4π m y) / y` over `[y₀, T]`. -/
@[expose]
def borcherdsTruncSeries (c₀ : ℝ) (a : ℕ → ℝ) (y₀ T : ℝ) : ℝ :=
  borcherdsTruncConst c₀ y₀ T +
    ∑' m : ℕ, a (m + 1) * borcherdsTruncMode (4 * Real.pi * ((m + 1 : ℕ) : ℝ)) y₀ T

/-- **Exact Renormalized Series Identity**: for polynomially bounded Fourier coefficients
`|a m| ≤ C m^r` (`m ≥ 1`) and `0 < y₀ ≤ T`,
`borcherdsTruncSeries c₀ a y₀ T - c₀ log T =`
`-c₀ log y₀ + archimedeanGreenTail a y₀ - archimedeanGreenTail a T`. -/
theorem borcherdsTruncSeries_sub_log_eq (c₀ : ℝ) {a : ℕ → ℝ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ r) {y₀ T : ℝ} (hy₀ : 0 < y₀) (hle : y₀ ≤ T) :
    borcherdsTruncSeries c₀ a y₀ T - c₀ * Real.log T =
      -c₀ * Real.log y₀ + archimedeanGreenTail a y₀ - archimedeanGreenTail a T := by
  have hT : 0 < T := lt_of_lt_of_le hy₀ hle
  have hs_y₀ := summable_archimedeanGreenTail ha hy₀
  have hs_T := summable_archimedeanGreenTail ha hT
  have htsum :
      (∑' m : ℕ, a (m + 1) * borcherdsTruncMode (4 * Real.pi * ((m + 1 : ℕ) : ℝ)) y₀ T) =
        archimedeanGreenTail a y₀ - archimedeanGreenTail a T := by
    have hcongr :
        (fun m : ℕ ↦ a (m + 1) * borcherdsTruncMode (4 * Real.pi * ((m + 1 : ℕ) : ℝ)) y₀ T) =
          fun m : ℕ ↦
            a (m + 1) * expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * y₀) -
              a (m + 1) * expIntegralOne (4 * Real.pi * ((m + 1 : ℕ) : ℝ) * T) := by
      ext m
      have hα : 0 < 4 * Real.pi * ((m + 1 : ℕ) : ℝ) := by positivity
      rw [borcherdsTruncMode_eq_expIntegralOne_sub hα hy₀ hle, mul_sub]
    rw [hcongr, hs_y₀.tsum_sub hs_T]
    rfl
  unfold borcherdsTruncSeries
  have hconst := borcherdsTruncConst_sub_log c₀ hy₀ hT
  rw [htsum]
  linarith

/-- **Explicit Exponential Rate Bound for the Borcherds Truncated-Domain Regularization**:
once `T ≥ max y₀ ((r + 1) log 2 / (4π))`, the renormalized integral differs from its limit
`-c₀ log y₀ + archimedeanGreenTail a y₀` by at most `(C / (2π)) * exp(-4π T) / T`. -/
theorem abs_borcherdsTruncSeries_reg_sub_le (c₀ : ℝ) {a : ℕ → ℝ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ r) {y₀ T : ℝ} (hy₀ : 0 < y₀) (hle : y₀ ≤ T)
    (hT_ge : ((r + 1 : ℕ) : ℝ) * Real.log 2 / (4 * Real.pi) ≤ T) :
    |(borcherdsTruncSeries c₀ a y₀ T - c₀ * Real.log T) -
        (-c₀ * Real.log y₀ + archimedeanGreenTail a y₀)| ≤
      (C / (2 * Real.pi)) * (Real.exp (-(4 * Real.pi * T)) / T) := by
  rw [borcherdsTruncSeries_sub_log_eq c₀ ha hy₀ hle]
  have hsub : -c₀ * Real.log y₀ + archimedeanGreenTail a y₀ - archimedeanGreenTail a T -
      (-c₀ * Real.log y₀ + archimedeanGreenTail a y₀) = -archimedeanGreenTail a T := by ring
  rw [hsub, abs_neg]
  exact abs_archimedeanGreenTail_le_of_ge ha hT_ge

/-- **Convergence of the Borcherds Truncated-Domain Regularized Theta-Lift Integral**:
as `T → ∞`, `borcherdsTruncSeries c₀ a y₀ T - c₀ log T → -c₀ log y₀ + archimedeanGreenTail a y₀`.
-/
theorem tendsto_borcherdsTruncSeries_reg (c₀ : ℝ) {a : ℕ → ℝ} {C : ℝ} {r : ℕ}
    (ha : ∀ m : ℕ, 1 ≤ m → |a m| ≤ C * (m : ℝ) ^ r) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    Tendsto (fun T : ℝ ↦ borcherdsTruncSeries c₀ a y₀ T - c₀ * Real.log T)
      atTop (𝓝 (-c₀ * Real.log y₀ + archimedeanGreenTail a y₀)) := by
  have htail : Tendsto (fun T : ℝ ↦ archimedeanGreenTail a T) atTop (𝓝 0) := by
    have hbase : Tendsto (fun T : ℝ ↦ Real.exp (-(4 * Real.pi * T)) / T) atTop (𝓝 0) := by
      have hnum : Tendsto (fun T : ℝ ↦ Real.exp (-(4 * Real.pi * T))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (by
            have h4pi : (0 : ℝ) < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
            simpa [neg_mul] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr h4pi))
      simpa [div_zero] using hnum.div_atTop tendsto_id
    exact (isBigO_archimedeanGreenTail ha).trans_tendsto hbase
  have hlim : Tendsto
      (fun T : ℝ ↦ -c₀ * Real.log y₀ + archimedeanGreenTail a y₀ - archimedeanGreenTail a T)
      atTop (𝓝 (-c₀ * Real.log y₀ + archimedeanGreenTail a y₀)) := by
    simpa using tendsto_const_nhds.sub htail
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop y₀] with T hT
  exact (borcherdsTruncSeries_sub_log_eq c₀ ha hy₀ hT).symm

/-- Harvey–Moore `s`-Mellin regularized constant-mode integral
`∫_{y₀}^∞ c₀ * y^(-s - 1) dy` (`s > 0`, `y₀ > 0`). -/
@[expose]
def borcherdsMellinConst (c₀ y₀ s : ℝ) : ℝ :=
  ∫ y in Set.Ioi y₀, c₀ * y ^ (-s - 1)

/-- Closed-form evaluation `borcherdsMellinConst c₀ y₀ s = c₀ * y₀ ^ (-s) / s` for `y₀ > 0`,
`s > 0`. -/
theorem borcherdsMellinConst_eq (c₀ : ℝ) {y₀ s : ℝ} (hy₀ : 0 < y₀) (hs : 0 < s) :
    borcherdsMellinConst c₀ y₀ s = c₀ * y₀ ^ (-s) / s := by
  unfold borcherdsMellinConst
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hy₀]
  have h1 : -s - 1 + 1 = -s := by ring
  rw [h1]
  field_simp [hs.ne']

/-- **Equivalence of Harvey–Moore `s`-Mellin and Borcherds `T`-Cutoff Regularizations**:
removing the simple pole `c₀ / s` as `s → 0⁺` yields the exact same constant term `-c₀ log y₀`. -/
theorem tendsto_borcherdsMellinConst_sub_pole (c₀ : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    Tendsto (fun s : ℝ ↦ borcherdsMellinConst c₀ y₀ s - c₀ / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (-c₀ * Real.log y₀)) := by
  have hderiv : HasDerivAt (fun s : ℝ ↦ y₀ ^ (-s)) (-Real.log y₀) 0 := by
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).fun_neg
    have hcomp := HasDerivAt.const_rpow hy₀ hneg
    simpa [Real.rpow_zero] using hcomp
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  have hslope_gt : Tendsto (fun s : ℝ ↦ (y₀ ^ (-s) - 1) / s) (𝓝[>] (0 : ℝ)) (𝓝 (-Real.log y₀)) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({(0 : ℝ)}ᶜ : Set ℝ) := fun _ hx ↦ ne_of_gt hx
    have hmono := hslope.mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    refine hmono.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [slope_def_field, Real.rpow_zero]
  have hmul := hslope_gt.const_mul c₀
  have hlim : c₀ * -Real.log y₀ = -c₀ * Real.log y₀ := by ring
  rw [hlim] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [borcherdsMellinConst_eq c₀ hy₀ hs]
  field_simp [ne_of_gt hs]

end RegularizedThetaIntegral

/-! ### Section 3: Borcherds Singular Theta-Lift CM-Value Decomposition & Convergence -/

section CMValueDecomposition

/-- Extend an `ℕ`-indexed generating-series coefficient sequence to `ℤ` by `0` on negative indices.
-/
@[expose]
def natExt {R : Type*} [Zero R] (a : ℕ → R) (n : ℤ) : R :=
  if 0 ≤ n then a n.toNat else 0

@[simp]
theorem natExt_natCast {R : Type*} [Zero R] (a : ℕ → R) (m : ℕ) :
    natExt a (m : ℤ) = a m := by
  simp [natExt]

theorem natExt_of_neg {R : Type*} [Zero R] (a : ℕ → R) {n : ℤ} (hn : n < 0) :
    natExt a n = 0 := by
  have hnot : ¬ (0 ≤ n) := not_le.mpr hn
  simp [natExt, hnot]

/-- Arithmetic generating series `Θ_arith(c₀, finCoeff, archCoeff; y)` on `ℤ`, combining a
constant term `c₀` at `n = 0` with `finCoeff m + archCoeff m y` at `n = m ≥ 1` and `0` on `n < 0`.
-/
@[expose]
def arithGenSeries (c₀ : ℝ) (finCoeff : ℕ → ℝ) (archCoeff : ℕ → ℝ → ℝ) (y : ℝ) (n : ℤ) : ℝ :=
  if n < 0 then 0 else if n = 0 then c₀ else finCoeff n.toNat + archCoeff n.toNat y

theorem arithGenSeries_of_neg (c₀ : ℝ) (finCoeff : ℕ → ℝ) (archCoeff : ℕ → ℝ → ℝ) (y : ℝ)
    {n : ℤ} (hn : n < 0) :
    arithGenSeries c₀ finCoeff archCoeff y n = 0 := by
  simp [arithGenSeries, hn]

@[simp]
theorem arithGenSeries_zero (c₀ : ℝ) (finCoeff : ℕ → ℝ) (archCoeff : ℕ → ℝ → ℝ) (y : ℝ) :
    arithGenSeries c₀ finCoeff archCoeff y 0 = c₀ := by
  simp [arithGenSeries]

theorem arithGenSeries_natCast_of_pos (c₀ : ℝ) (finCoeff : ℕ → ℝ) (archCoeff : ℕ → ℝ → ℝ)
    (y : ℝ) {m : ℕ} (hm : 0 < m) :
    arithGenSeries c₀ finCoeff archCoeff y (m : ℤ) = finCoeff m + archCoeff m y := by
  have hnotneg : ¬ ((m : ℤ) < 0) := not_lt.mpr (Int.natCast_nonneg m)
  simp [arithGenSeries, hnotneg, hm.ne']

/-- **Finite + Archimedean Decomposition of the Borcherds Constant-Term Pairing `CT⟨f, Θ_arith⟩`**:
splits into constant-term contribution `f(0) c₀`, finite intersection pairing
`CT⟨polarPart f, natExt finCoeff⟩`, and Archimedean Green pairing
`CT⟨polarPart f, natExt (fun m ↦ archCoeff m y)⟩`. -/
theorem borcherdsConstTerm_arithGenSeries_decomp (f : ℤ →₀ ℝ) (c₀ : ℝ) (finCoeff : ℕ → ℝ)
    (archCoeff : ℕ → ℝ → ℝ) (y : ℝ) :
    borcherdsConstTerm f (arithGenSeries c₀ finCoeff archCoeff y) =
      f 0 * c₀ +
        borcherdsConstTerm (polarPart f) (natExt finCoeff) +
        borcherdsConstTerm (polarPart f) (natExt fun m ↦ archCoeff m y) := by
  rw [borcherdsConstTerm_eq_zero_add_polar f (fun m hm ↦ arithGenSeries_of_neg _ _ _ _ hm),
    arithGenSeries_zero, add_assoc]
  congr 1
  rw [← borcherdsConstTerm_add_right, borcherdsConstTerm_eq_sum, borcherdsConstTerm_eq_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
  have hpos : 0 < (-n).toNat := by omega
  have heq_n : -n = ((-n).toNat : ℤ) := by omega
  rw [heq_n, arithGenSeries_natCast_of_pos c₀ finCoeff archCoeff y hpos, natExt_natCast,
    natExt_natCast]

/-- Pointwise Borcherds singular theta-lift value at a point `z` of a Hermitian symmetric domain,
pairing `f` against `arithGenSeries c₀ finCoeff (fun m _ ↦ Φ m z) 0`. -/
@[expose]
def borcherdsPointValue {α : Type*} (f : ℤ →₀ ℝ) (c₀ : ℝ) (finCoeff : ℕ → ℝ)
    (Φ : ℕ → α → ℝ) (z : α) : ℝ :=
  borcherdsConstTerm f (arithGenSeries c₀ finCoeff (fun m _ ↦ Φ m z) 0)

/-- **Exact CM-Value Decomposition of the Borcherds Singular Theta Lift**
(Schofer / Bruinier–Yang / BHKRY): averaging `borcherdsPointValue f c₀ finCoeff Φ` over a
nonzero-degree CM zero-cycle `(C, degWt, pts)` splits into the constant term, the finite
intersection pairing, and the principal-part pairing against CM-averaged Green functions! -/
theorem borcherdsCMValue_decomp {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α)
    (hdeg : cmCycleDegree C degWt ≠ 0) (f : ℤ →₀ ℝ) (c₀ : ℝ) (finCoeff : ℕ → ℝ)
    (Φ : ℕ → α → ℝ) :
    cmCycleAvg C degWt pts (borcherdsPointValue f c₀ finCoeff Φ) =
      f 0 * c₀ +
        borcherdsConstTerm (polarPart f) (natExt finCoeff) +
        borcherdsConstTerm (polarPart f) (natExt fun m ↦ cmCycleAvg C degWt pts (Φ m)) := by
  have hfun : borcherdsPointValue f c₀ finCoeff Φ =
      fun z ↦ (f 0 * c₀ + borcherdsConstTerm (polarPart f) (natExt finCoeff)) +
        ∑ n ∈ (polarPart f).support, (polarPart f n) * Φ (-n).toNat z := by
    ext z
    unfold borcherdsPointValue
    rw [borcherdsConstTerm_arithGenSeries_decomp, borcherdsConstTerm_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
    have heq : -n = ((-n).toNat : ℤ) := by omega
    dsimp only
    conv_lhs => rw [heq, natExt_natCast]
  rw [hfun, cmCycleAvg_add, cmCycleAvg_const C degWt pts hdeg, cmCycleAvg_finset_sum]
  congr 1
  rw [borcherdsConstTerm_eq_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
  have heq : -n = ((-n).toNat : ℤ) := by omega
  conv_rhs => rw [heq, natExt_natCast]

/-- Exact `U(d, 1)`-invariance of CM values of the Borcherds lift built from Kudla special-divisor
Green functions `divisorKudlaGreen`. -/
theorem borcherdsCMValue_divisorKudlaGreen_unitary {κ ι : Type*} {d : ℕ} (C : Finset κ)
    (degWt : κ → ℝ) (pts : κ → Fin (d + 1) → ℂ) (S : ℕ → Finset ι) (wt : ℕ → ι → ℝ)
    (vec : ℕ → ι → Fin (d + 1) → ℂ) {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) (f : ℤ →₀ ℝ) (c₀ : ℝ) (finCoeff : ℕ → ℝ) :
    cmCycleAvg C degWt (fun x ↦ g *ᵥ pts x)
        (borcherdsPointValue f c₀ finCoeff
          (fun m ↦ divisorKudlaGreen (S m) (wt m) (fun i ↦ g *ᵥ vec m i))) =
      cmCycleAvg C degWt pts
        (borcherdsPointValue f c₀ finCoeff
          (fun m ↦ divisorKudlaGreen (S m) (wt m) (vec m))) := by
  refine cmCycleAvg_congr C degWt fun x _ ↦ ?_
  unfold borcherdsPointValue
  rw [borcherdsConstTerm_arithGenSeries_decomp, borcherdsConstTerm_arithGenSeries_decomp]
  congr 1
  rw [borcherdsConstTerm_eq_sum, borcherdsConstTerm_eq_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  unfold natExt
  split_ifs with h
  · exact divisorKudlaGreen_mulVec_of_isUnitarySig _ _ _ hg _
  · rfl

/-- Vector-valued Borcherds singular theta-lift CM-value decomposition over a finite discriminant
index `Disc`. -/
theorem vecBorcherdsCMValue_decomp {Disc κ α : Type*} [Fintype Disc] (C : Finset κ)
    (degWt : κ → ℝ) (pts : κ → α) (hdeg : cmCycleDegree C degWt ≠ 0)
    (f : Disc → (ℤ →₀ ℝ)) (c₀ : Disc → ℝ) (finCoeff : Disc → ℕ → ℝ)
    (Φ : Disc → ℕ → α → ℝ) :
    cmCycleAvg C degWt pts (fun z ↦ ∑ γ : Disc, borcherdsPointValue (f γ) (c₀ γ) (finCoeff γ)
        (Φ γ) z) =
      (∑ γ : Disc, f γ 0 * c₀ γ) +
        vecBorcherdsConstTerm (fun γ ↦ polarPart (f γ)) (fun γ ↦ natExt (finCoeff γ)) +
        vecBorcherdsConstTerm (fun γ ↦ polarPart (f γ))
          (fun γ ↦ natExt fun m ↦ cmCycleAvg C degWt pts (Φ γ m)) := by
  have h1 : cmCycleAvg C degWt pts
      (fun z ↦ ∑ γ : Disc, (1 : ℝ) * borcherdsPointValue (f γ) (c₀ γ) (finCoeff γ) (Φ γ) z) =
      ∑ γ : Disc, (1 : ℝ) * cmCycleAvg C degWt pts
        (borcherdsPointValue (f γ) (c₀ γ) (finCoeff γ) (Φ γ)) :=
    cmCycleAvg_finset_sum C degWt pts Finset.univ (fun _ ↦ 1) _
  simp only [one_mul] at h1
  rw [h1]
  simp_rw [borcherdsCMValue_decomp C degWt pts hdeg]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rfl

/-- Borcherds arithmetic Kudla–Rapoport lift pairing `f` against `krArithDegree` with constant
term `c₀`. -/
@[expose]
def borcherdsKRArithLift (f : ℤ →₀ ℝ) (localMult : ℕ → ℕ → ℝ) (archGreenCoeff : ℕ → ℝ)
    (c₀ y : ℝ) : ℝ :=
  borcherdsConstTerm f
    (arithGenSeries c₀ (krFiniteDegree localMult)
      (fun m t ↦ archGreenCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y)

/-- Explicit exponential remainder bound between `borcherdsKRArithLift` and its finite
Kudla–Rapoport intersection pairing for every `y > 0`. -/
theorem abs_borcherdsKRArithLift_sub_finite_le (f : ℤ →₀ ℝ) (localMult : ℕ → ℕ → ℝ)
    (archGreenCoeff : ℕ → ℝ) (c₀ : ℝ) {y : ℝ} (hy : 0 < y) :
    |borcherdsKRArithLift f localMult archGreenCoeff c₀ y -
        (f 0 * c₀ + borcherdsConstTerm (polarPart f) (natExt (krFiniteDegree localMult)))| ≤
      ∑ n ∈ (polarPart f).support,
        |polarPart f n| * |archGreenCoeff (-n).toNat| *
          Real.exp (-(4 * Real.pi * ((-n).toNat : ℝ) * y)) /
            (4 * Real.pi * ((-n).toNat : ℝ) * y) := by
  unfold borcherdsKRArithLift
  rw [borcherdsConstTerm_arithGenSeries_decomp, add_sub_cancel_left, borcherdsConstTerm_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
  have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
  have hpos : 0 < (-n).toNat := by omega
  have heq : -n = ((-n).toNat : ℤ) := by omega
  have hm_rpos : (0 : ℝ) < ((-n).toNat : ℝ) := by exact_mod_cast hpos
  have ht_pos : 0 < 4 * Real.pi * ((-n).toNat : ℝ) * y :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_rpos) hy
  rw [heq, natExt_natCast, abs_mul, abs_mul, abs_of_pos (expIntegralOne_pos ht_pos)]
  have hle := expIntegralOne_le_exp_div ht_pos
  calc |polarPart f n| * (|archGreenCoeff (-n).toNat| *
        expIntegralOne (4 * Real.pi * ((-n).toNat : ℝ) * y))
      ≤ |polarPart f n| * (|archGreenCoeff (-n).toNat| *
          (Real.exp (-(4 * Real.pi * ((-n).toNat : ℝ) * y)) /
            (4 * Real.pi * ((-n).toNat : ℝ) * y))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (abs_nonneg _)) (abs_nonneg _)
    _ = |polarPart f n| * |archGreenCoeff (-n).toNat| *
          Real.exp (-(4 * Real.pi * ((-n).toNat : ℝ) * y)) /
            (4 * Real.pi * ((-n).toNat : ℝ) * y) := by ring

/-- **Large-`y` Convergence of `borcherdsKRArithLift`** to the finite intersection pairing
`f(0) c₀ + CT⟨polarPart f, krFiniteDegree localMult⟩`. -/
theorem tendsto_borcherdsKRArithLift (f : ℤ →₀ ℝ) (localMult : ℕ → ℕ → ℝ)
    (archGreenCoeff : ℕ → ℝ) (c₀ : ℝ) :
    Tendsto (fun y : ℝ ↦ borcherdsKRArithLift f localMult archGreenCoeff c₀ y) atTop
      (𝓝 (f 0 * c₀ + borcherdsConstTerm (polarPart f) (natExt (krFiniteDegree localMult)))) := by
  have harch_zero :
      Tendsto (fun y : ℝ ↦ borcherdsConstTerm (polarPart f)
        (natExt fun m ↦ archGreenCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y)))
        atTop (𝓝 0) := by
    have hsum_zero : ∀ (S : Finset ℤ), (∀ n ∈ S, n < 0) →
        Tendsto (fun y : ℝ ↦ ∑ n ∈ S,
            polarPart f n *
              (archGreenCoeff (-n).toNat * expIntegralOne (4 * Real.pi * ((-n).toNat : ℝ) * y)))
          atTop (𝓝 0) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert n s hns ih =>
        have hfn : (fun y : ℝ ↦ ∑ x ∈ insert n s,
              polarPart f x * (archGreenCoeff (-x).toNat *
                expIntegralOne (4 * Real.pi * ((-x).toNat : ℝ) * y))) =
            fun y : ℝ ↦ polarPart f n * (archGreenCoeff (-n).toNat *
                expIntegralOne (4 * Real.pi * ((-n).toNat : ℝ) * y)) +
              ∑ x ∈ s, polarPart f x * (archGreenCoeff (-x).toNat *
                expIntegralOne (4 * Real.pi * ((-x).toNat : ℝ) * y)) := by
          ext y
          exact Finset.sum_insert hns
        rw [hfn]
        have hn_neg : n < 0 := hS n (Finset.mem_insert_self n s)
        have hpos : 0 < (-n).toNat := by omega
        have hm_pos : (0 : ℝ) < ((-n).toNat : ℝ) := by exact_mod_cast hpos
        have h4pi_pos : (0 : ℝ) < 4 * Real.pi * ((-n).toNat : ℝ) :=
          mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
        have he1_zero : Tendsto
            (fun y : ℝ ↦ expIntegralOne (4 * Real.pi * ((-n).toNat : ℝ) * y)) atTop (𝓝 0) := by
          have hup : Tendsto
              (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * ((-n).toNat : ℝ) * y)) /
                (4 * Real.pi * ((-n).toNat : ℝ) * y)) atTop (𝓝 0) := by
            have hnum : Tendsto (fun y : ℝ ↦ Real.exp (-(4 * Real.pi * ((-n).toNat : ℝ) * y)))
                atTop (𝓝 0) :=
              Real.tendsto_exp_atBot.comp
                (by simpa [neg_mul] using
                  tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr h4pi_pos))
            have hden : Tendsto (fun y : ℝ ↦ 4 * Real.pi * ((-n).toNat : ℝ) * y) atTop atTop :=
              tendsto_id.const_mul_atTop h4pi_pos
            simpa [div_zero] using hnum.div_atTop hden
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
          · exact Eventually.of_forall fun y ↦ expIntegralOne_nonneg _
          · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
            exact expIntegralOne_le_exp_div (mul_pos h4pi_pos hy)
        have hterm : Tendsto
            (fun y : ℝ ↦ polarPart f n * (archGreenCoeff (-n).toNat *
              expIntegralOne (4 * Real.pi * ((-n).toNat : ℝ) * y))) atTop (𝓝 0) := by
          simpa using (he1_zero.const_mul _).const_mul _
        simpa using hterm.add (ih fun x hx ↦ hS x (Finset.mem_insert_of_mem hx))
    have hfun :
        (fun y : ℝ ↦ borcherdsConstTerm (polarPart f)
          (natExt fun m ↦ archGreenCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y))) =
        fun y : ℝ ↦ ∑ n ∈ (polarPart f).support,
          polarPart f n * (archGreenCoeff (-n).toNat *
            expIntegralOne (4 * Real.pi * ((-n).toNat : ℝ) * y)) := by
      ext y
      rw [borcherdsConstTerm_eq_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
      have heq : -n = ((-n).toNat : ℤ) := by omega
      conv_lhs => rw [heq, natExt_natCast]
    rw [hfun]
    exact hsum_zero (polarPart f).support fun _ hn ↦ neg_of_mem_polarPart_support hn
  have hfun : (fun y : ℝ ↦ borcherdsKRArithLift f localMult archGreenCoeff c₀ y) =
      fun y : ℝ ↦ (f 0 * c₀ + borcherdsConstTerm (polarPart f)
        (natExt (krFiniteDegree localMult))) +
        borcherdsConstTerm (polarPart f)
          (natExt fun m ↦ archGreenCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y)) := by
    ext y
    exact borcherdsConstTerm_arithGenSeries_decomp f c₀ _ _ y
  rw [hfun]
  simpa using tendsto_const_nhds.add harch_zero

/-- **Strict Positivity of Finite Kudla–Rapoport Principal-Part Pairings**:
if `f(-m) ≥ 0` for all `m ≥ 1` and `f(-m₀) > 0` for some `m₀ > 1`, then
`0 < borcherdsConstTerm (polarPart f) (natExt krInertFiniteDegree)`. -/
theorem borcherdsConstTerm_krInertFiniteDegree_pos {f : ℤ →₀ ℝ}
    (hnn : ∀ n : ℤ, n < 0 → 0 ≤ f n) {m₀ : ℕ} (hm₀ : 1 < m₀) (hpos : 0 < f (-(m₀ : ℤ))) :
    0 < borcherdsConstTerm (polarPart f) (natExt krInertFiniteDegree) := by
  rw [borcherdsConstTerm_eq_sum]
  have hm₀_mem : (-(m₀ : ℤ)) ∈ (polarPart f).support := by
    rw [Finsupp.mem_support_iff, polarPart_apply_of_neg f (by omega)]
    exact hpos.ne'
  have hterm_nn : ∀ n ∈ (polarPart f).support,
      0 ≤ polarPart f n * natExt krInertFiniteDegree (-n) := by
    intro n hn
    have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
    have heq : -n = ((-n).toNat : ℤ) := by omega
    have hpos_n : 0 < (-n).toNat := by omega
    rw [heq, natExt_natCast]
    have hf_nn : 0 ≤ polarPart f n := by
      unfold polarPart
      simpa [Finsupp.filter_apply, hn_neg] using hnn n hn_neg
    have hkr_nn : 0 ≤ krInertFiniteDegree (-n).toNat :=
      le_trans (Real.log_nonneg (by exact_mod_cast hpos_n)) (log_le_krInertFiniteDegree hpos_n.ne')
    exact mul_nonneg hf_nn hkr_nn
  have hsingle : polarPart f (-(m₀ : ℤ)) * natExt krInertFiniteDegree (-(-(m₀ : ℤ))) ≤
      ∑ n ∈ (polarPart f).support, polarPart f n * natExt krInertFiniteDegree (-n) :=
    Finset.single_le_sum hterm_nn hm₀_mem
  rw [polarPart_apply_of_neg f (by omega), neg_neg, natExt_natCast] at hsingle
  have hkr_pos : 0 < krInertFiniteDegree m₀ :=
    lt_of_lt_of_le (Real.log_pos (by exact_mod_cast hm₀)) (log_le_krInertFiniteDegree (by omega))
  exact lt_of_lt_of_le (mul_pos hpos hkr_pos) hsingle

end CMValueDecomposition

/-! ### Section 4: Closed Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness verifying Borcherds principal-part finite pairing against
`krInertFiniteDegree` (`f = q^{-2} + 2 q^{-3} + 1`), truncated constant-mode regularization,
Mellin constant-mode evaluation, and CM-value decomposition on `B_2`. -/
private example :
    borcherdsConstTerm (Finsupp.single (-2 : ℤ) (1 : ℝ) + Finsupp.single (-3 : ℤ) (2 : ℝ))
      (natExt krInertFiniteDegree) = 4 * Real.log 2 + 10 * Real.log 3 ∧
    borcherdsTruncConst 3 1 2 - 3 * Real.log 2 = 0 ∧
    borcherdsMellinConst 2 1 1 - 2 / 1 = 0 ∧
    cmCycleAvg (Finset.univ : Finset (Fin 2)) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ ballLift ![((1 / 2 : ℝ) : ℂ), 0])
      (borcherdsPointValue (Finsupp.single (-2 : ℤ) (1 : ℝ)) 5 krInertFiniteDegree
        (fun _ ↦ specialHarmonicGreen (stdPosVec (0 : Fin 2)))) =
      4 * Real.log 2 + bruinierHarmonicGreen 2 (1 / 3) := by
  have h1 : borcherdsConstTerm
      (Finsupp.single (-2 : ℤ) (1 : ℝ) + Finsupp.single (-3 : ℤ) (2 : ℝ))
      (natExt krInertFiniteDegree) = 4 * Real.log 2 + 10 * Real.log 3 := by
    rw [borcherdsConstTerm_add_left, borcherdsConstTerm_single, borcherdsConstTerm_single]
    have h2 : (-(-2 : ℤ)) = ((2 : ℕ) : ℤ) := rfl
    have h3 : (-(-3 : ℤ)) = ((3 : ℕ) : ℤ) := rfl
    rw [h2, h3, natExt_natCast, natExt_natCast, krInertFiniteDegree_two, krInertFiniteDegree_three]
    ring
  have h2 : borcherdsTruncConst 3 1 2 - 3 * Real.log 2 = 0 := by
    rw [borcherdsTruncConst_sub_log 3 (by norm_num) (by norm_num), Real.log_one, mul_zero]
  have h3 : borcherdsMellinConst 2 1 1 - 2 / 1 = 0 := by
    rw [borcherdsMellinConst_eq 2 (by norm_num) (by norm_num)]
    norm_num
  have h4 : cmCycleAvg (Finset.univ : Finset (Fin 2)) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ ballLift ![((1 / 2 : ℝ) : ℂ), 0])
      (borcherdsPointValue (Finsupp.single (-2 : ℤ) (1 : ℝ)) 5 krInertFiniteDegree
        (fun _ ↦ specialHarmonicGreen (stdPosVec (0 : Fin 2)))) =
      4 * Real.log 2 + bruinierHarmonicGreen 2 (1 / 3) := by
    have hdeg : cmCycleDegree (Finset.univ : Finset (Fin 2)) (fun _ ↦ (1 : ℝ)) ≠ 0 := by
      rw [cmCycleDegree_eq_sum]
      norm_num
    rw [borcherdsCMValue_decomp _ _ _ hdeg]
    have hpol : polarPart (Finsupp.single (-2 : ℤ) (1 : ℝ)) = Finsupp.single (-2 : ℤ) (1 : ℝ) := by
      ext n
      unfold polarPart
      by_cases h : n = -2
      · subst h; simp
      · simp [h]
    have hzero : (Finsupp.single (-2 : ℤ) (1 : ℝ)) 0 = 0 := by simp
    have hparam : specialCycleParam (stdPosVec (0 : Fin 2))
        (ballLift ![((1 / 2 : ℝ) : ℂ), 0]) = 1 / 3 := by
      rw [specialCycleParam_stdPosVec_ballLift, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    have havg : cmCycleAvg (Finset.univ : Finset (Fin 2)) (fun _ ↦ (1 : ℝ))
        (fun _ ↦ ballLift ![((1 / 2 : ℝ) : ℂ), 0])
        (specialHarmonicGreen (stdPosVec (0 : Fin 2))) = bruinierHarmonicGreen 2 (1 / 3) := by
      rw [cmCycleAvg_eq_div, cmCycleDegree_eq_sum]
      simp only [specialHarmonicGreen_eq, hparam, Fin.sum_univ_two, one_mul]
      ring
    rw [hzero, zero_mul, zero_add, hpol, borcherdsConstTerm_single, borcherdsConstTerm_single]
    have heq2 : (-(-2 : ℤ)) = ((2 : ℕ) : ℤ) := rfl
    rw [heq2, natExt_natCast, natExt_natCast, krInertFiniteDegree_two, havg]
    ring
  exact ⟨h1, h2, h3, h4⟩

end ConcreteWitnesses

end PaperLib.BorcherdsSingularLift
