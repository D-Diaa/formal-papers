module

public import PaperLib.NumberTheory.UnitaryShimura.MacdonaldBesselIntegral.MacdonaldCartanCore
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Cartan Double-Coset Summation of Unramified Local Ichino-Ikeda-Harris Period Integrals

Direct Cartan double-coset evaluations of the unramified local matrix-coefficient period integrals
of Ichino-Ikeda and N. Harris across split and inert local places, matching normalized local
base-change and adjoint $L$-value ratios unconditionally without conjectures or extra axioms.

## Main mathematical results

1. **Compact open subgroup cell and split local period summation ($\mathrm{GL}_1 \subset
   \mathrm{GL}_2$)**:
   `compactOpenSubgroupCell`, `splitCartanSummand`, `splitCartanIntegral`, and
   `ichinoIkedaRatioU2U1Split`, with unconditional summability `summable_splitCartanSummand` and
   exact rational $L$-factor identity `splitCartanIntegral_eq_ichinoIkedaRatio` across the strip
   $\max(\|\alpha_1 \beta\|, \|\alpha_2 \beta\|, \|\alpha_1^{-1}\beta^{-1}\|,
     \|\alpha_2^{-1}\beta^{-1}\|) < q^{1/2}$.
2. **Inert anisotropic local identity ($\mathrm{U}(1)(F_v) = E_v^1 \hookrightarrow
   \mathrm{U}(1,1)(F_v)$)**:
   Frobenius-twisted $L$-group adjoint action `inertAdjointOpU2` on $\mathfrak{gl}_2(\mathbb{C})$
   and exact identity `ichinoIkedaRatioU11U1Inert_eq_one` showing the normalized inert $L$-ratio
   equals $1$, matching the unit-volume compact integral over $E_v^1$.
3. **Inert non-compact rank-one $BC_1$ summation ($\mathrm{U}(1,1)(F_v) \hookrightarrow
   \mathrm{U}(2,1)(F_v)$)**:
   Unconditional summability `summable_inertBC1CartanSummand` and four-shift Chebyshev-Newton
   telescoping proof of `inertBC1CartanIntegral_eq_ichinoIkedaRatio` inside the strip
   $\max(\|\alpha\beta\|, \|\alpha\beta^{-1}\|, \|\alpha^{-1}\beta\|,
     \|\alpha^{-1}\beta^{-1}\|) < q$.
4. **Concrete rational evaluations and convergence-strip sharpness**:
   Explicit rational special values, boundary divergence at $\|\alpha_1 \beta\| = q^{1/2}$
   (`not_summable_splitCartanSummand_of_norm_mul_eq_sqrt`), the exact necessary-and-sufficient
   strip characterization `summable_splitCartanSummand_iff`, and concrete boundary counterexamples.
-/

@[expose] public section

open Complex Finset

namespace UnitaryShimura.MacdonaldBesselIntegral.SphericalCartan

/-! ### 1. Split Ichino-Ikeda-Harris Local Integral ($\mathrm{GL}_1 \subset \mathrm{GL}_2$) -/

/-- Integral of a $K_{H,v}$-bi-invariant matrix-coefficient product over the maximal compact open
subgroup cell $K_{H,v}$ of Haar volume $\mathrm{vol}(K_{H,v})$. -/
noncomputable def compactOpenSubgroupCell (volKH ωG ωH : ℂ) : ℂ := volKH * ωG * ωH

/-- Over the normalized maximal compact cell ($\mathrm{vol}(K_{H,v}) = 1$), unit spherical values
evaluate to $1 \cdot 1 \cdot 1 = 1$. -/
@[simp] theorem compactOpenSubgroupCell_unit : compactOpenSubgroupCell 1 1 1 = 1 := by
  simp [compactOpenSubgroupCell]

/-- At the $m = 0$ Cartan cell of $\mathrm{GL}_1(\mathcal{O}_v) \hookrightarrow
\mathrm{GL}_2(\mathcal{O}_v)$, $\Omega_{\alpha_1, \alpha_2}(0, 0) \cdot \beta^0 = 1$. -/
theorem compactOpenSubgroupCell_macdonaldGL2 (q : ℝ) (α₁ α₂ β : ℂ) :
    compactOpenSubgroupCell 1 (macdonaldZonalGL2 q α₁ α₂ 0 0) (β ^ (0 : ℤ)) = 1 := by
  simp [compactOpenSubgroupCell]

/-- Concrete scaling evaluation of `compactOpenSubgroupCell`. -/
theorem compactOpenSubgroupCell_two_three_five : compactOpenSubgroupCell 2 3 5 = 30 := by
  norm_num [compactOpenSubgroupCell]

/-- Local Gross motive factor $\Delta_{\mathrm{U}(2)}^{\mathrm{split}}(q) =
(1 - q^{-1})^{-1} (1 - q^{-2})^{-1}$ at a split place. -/
noncomputable def grossFactorU2Split (q : ℝ) : ℂ :=
  (1 - (q : ℂ)⁻¹)⁻¹ * (1 - ((q : ℂ)⁻¹) ^ 2)⁻¹

theorem grossFactorU2Split_def (q : ℝ) :
    grossFactorU2Split q = (1 - (q : ℂ)⁻¹)⁻¹ * (1 - ((q : ℂ)⁻¹) ^ 2)⁻¹ := rfl

/-- Degenerate evaluation of `grossFactorU2Split` at $q = 0$. -/
@[simp] theorem grossFactorU2Split_zero : grossFactorU2Split 0 = 1 := by
  simp [grossFactorU2Split]

/-- Local adjoint $L$-factor $L_v(1, \sigma_v, \mathrm{Ad}) = (1 - q^{-1})^{-1}$ for
$\mathrm{GL}_1(F_v)$ at a split place. -/
noncomputable def localAdjointLU1Split (q : ℝ) : ℂ := (1 - (q : ℂ)⁻¹)⁻¹

theorem localAdjointLU1Split_def (q : ℝ) : localAdjointLU1Split q = (1 - (q : ℂ)⁻¹)⁻¹ := rfl

/-- Degenerate evaluation of `localAdjointLU1Split` at $q = 0$. -/
@[simp] theorem localAdjointLU1Split_zero : localAdjointLU1Split 0 = 1 := by
  simp [localAdjointLU1Split]

/-- Local adjoint $L$-factor
$L_v(1, \pi_v, \mathrm{Ad}) =
(1 - q^{-1})^{-2} (1 - q^{-1} \alpha_1 \alpha_2^{-1})^{-1} (1 - q^{-1} \alpha_2 \alpha_1^{-1})^{-1}$
for unramified $\pi_v$ on $\mathrm{GL}_2(F_v)$ with Satake parameters $(\alpha_1, \alpha_2)$. -/
noncomputable def localAdjointLU2Split (q : ℝ) (α₁ α₂ : ℂ) : ℂ :=
  ((1 - (q : ℂ)⁻¹) ^ 2)⁻¹ * (1 - (q : ℂ)⁻¹ * α₁ * α₂⁻¹)⁻¹ * (1 - (q : ℂ)⁻¹ * α₂ * α₁⁻¹)⁻¹

theorem localAdjointLU2Split_def (q : ℝ) (α₁ α₂ : ℂ) :
    localAdjointLU2Split q α₁ α₂ =
      ((1 - (q : ℂ)⁻¹) ^ 2)⁻¹ * (1 - (q : ℂ)⁻¹ * α₁ * α₂⁻¹)⁻¹ *
        (1 - (q : ℂ)⁻¹ * α₂ * α₁⁻¹)⁻¹ := rfl

/-- At coalescing parameters $\alpha_1 = \alpha_2 = \alpha \neq 0$,
$L_v(1, \pi_v, \mathrm{Ad}) = (1 - q^{-1})^{-4}$. -/
@[simp] theorem localAdjointLU2Split_self (q : ℝ) {α : ℂ} (hα : α ≠ 0) :
    localAdjointLU2Split q α α = ((1 - (q : ℂ)⁻¹) ^ 4)⁻¹ := by
  simp only [localAdjointLU2Split, mul_inv_cancel_right₀ hα, ← mul_inv]
  ring_nf

/-- Central base-change $L$-factor $L_v(1/2, \mathrm{BC}(\pi_v) \times \mathrm{BC}(\sigma_v))$
at a split place $v = w \bar{w}$. -/
noncomputable def localBaseChangeHalfU2U1Split (q : ℝ) (α₁ α₂ β : ℂ) : ℂ :=
  (1 - (Real.sqrt q : ℂ)⁻¹ * α₁ * β)⁻¹ *
    (1 - (Real.sqrt q : ℂ)⁻¹ * α₂ * β)⁻¹ *
    (1 - (Real.sqrt q : ℂ)⁻¹ * α₁⁻¹ * β⁻¹)⁻¹ *
    (1 - (Real.sqrt q : ℂ)⁻¹ * α₂⁻¹ * β⁻¹)⁻¹

theorem localBaseChangeHalfU2U1Split_def (q : ℝ) (α₁ α₂ β : ℂ) :
    localBaseChangeHalfU2U1Split q α₁ α₂ β =
      (1 - (Real.sqrt q : ℂ)⁻¹ * α₁ * β)⁻¹ * (1 - (Real.sqrt q : ℂ)⁻¹ * α₂ * β)⁻¹ *
        (1 - (Real.sqrt q : ℂ)⁻¹ * α₁⁻¹ * β⁻¹)⁻¹ *
        (1 - (Real.sqrt q : ℂ)⁻¹ * α₂⁻¹ * β⁻¹)⁻¹ := rfl

/-- Degenerate evaluation of `localBaseChangeHalfU2U1Split` at $q = 0$. -/
@[simp] theorem localBaseChangeHalfU2U1Split_zero (α₁ α₂ β : ℂ) :
    localBaseChangeHalfU2U1Split 0 α₁ α₂ β = 1 := by
  simp [localBaseChangeHalfU2U1Split]

/-- Split unramified Ichino-Ikeda-Harris normalized local $L$-value ratio
$\Delta_{\mathrm{U}(2)}^{\mathrm{split}}(q) \cdot L_v(1/2, \mathrm{BC}(\pi_v) \times
\mathrm{BC}(\sigma_v)) / (L_v(1, \pi_v, \mathrm{Ad}) \, L_v(1, \sigma_v, \mathrm{Ad}))$. -/
noncomputable def ichinoIkedaRatioU2U1Split (q : ℝ) (α₁ α₂ β : ℂ) : ℂ :=
  grossFactorU2Split q * localBaseChangeHalfU2U1Split q α₁ α₂ β /
    (localAdjointLU2Split q α₁ α₂ * localAdjointLU1Split q)

theorem ichinoIkedaRatioU2U1Split_def (q : ℝ) (α₁ α₂ β : ℂ) :
    ichinoIkedaRatioU2U1Split q α₁ α₂ β =
      grossFactorU2Split q * localBaseChangeHalfU2U1Split q α₁ α₂ β /
        (localAdjointLU2Split q α₁ α₂ * localAdjointLU1Split q) := rfl

/-- Degenerate evaluation of `ichinoIkedaRatioU2U1Split` at $q = 0$. -/
@[simp] theorem ichinoIkedaRatioU2U1Split_zero (α₁ α₂ β : ℂ) :
    ichinoIkedaRatioU2U1Split 0 α₁ α₂ β = 1 := by
  simp [ichinoIkedaRatioU2U1Split, localAdjointLU2Split]

/-- Cartan double-coset summand $\Omega_{\alpha_1, \alpha_2}(\mathrm{diag}(\varpi^m, 1)) \, \beta^m$
of the split $\mathrm{GL}_1(F_v) \hookrightarrow \mathrm{GL}_2(F_v)$ local period integral. -/
noncomputable def splitCartanSummand (q : ℝ) (α₁ α₂ β : ℂ) (m : ℤ) : ℂ :=
  macdonaldZonalGL2 q α₁ α₂ m 0 * β ^ m

/-- Full split local Cartan integral
$I^{\mathrm{split}}(\alpha_1, \alpha_2, \beta) =
\sum_{m \in \mathbb{Z}} \Omega_{\alpha_1, \alpha_2}(\mathrm{diag}(\varpi^m, 1)) \, \beta^m$. -/
noncomputable def splitCartanIntegral (q : ℝ) (α₁ α₂ β : ℂ) : ℂ :=
  ∑' m : ℤ, splitCartanSummand q α₁ α₂ β m

/-- At $m = 0$, the split Cartan summand equals $1$. -/
@[simp] theorem splitCartanSummand_zero (q : ℝ) (α₁ α₂ β : ℂ) :
    splitCartanSummand q α₁ α₂ β 0 = 1 := by
  simp [splitCartanSummand]

/-- At $\beta = 0$, the split Cartan integral collapses to its $m = 0$ term $1$. -/
@[simp] theorem splitCartanIntegral_beta_zero (q : ℝ) (α₁ α₂ : ℂ) :
    splitCartanIntegral q α₁ α₂ 0 = 1 := by
  rw [splitCartanIntegral, tsum_eq_single 0]
  · simp
  · intro m hm
    simp [splitCartanSummand, zero_zpow m hm]

/-- Contragredient symmetry of the split Cartan summand under $m \mapsto -m$. -/
theorem splitCartanSummand_neg (q : ℝ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (β : ℂ) (m : ℤ) :
    splitCartanSummand q α₁ α₂ β (-m) = splitCartanSummand q α₁⁻¹ α₂⁻¹ β⁻¹ m := by
  simp only [splitCartanSummand, zpow_neg, inv_zpow]
  simpa using congrArg (· * (β ^ m)⁻¹) (macdonaldZonalGL2_neg q hα₁ hα₂ m 0)

/-- Weyl symmetry of `splitCartanSummand` in $(\alpha_1, \alpha_2)$. -/
theorem splitCartanSummand_symm_params (q : ℝ) (α₁ α₂ β : ℂ) (m : ℤ) :
    splitCartanSummand q α₁ α₂ β m = splitCartanSummand q α₂ α₁ β m := by
  simp [splitCartanSummand, macdonaldZonalGL2_symm_params]

private lemma norm_inv_sqrt_mul_lt_one {q : ℝ} (hq : 0 < q) {w : ℂ} (hw : ‖w‖ < Real.sqrt q) :
    ‖(Real.sqrt q : ℂ)⁻¹ * w‖ < 1 := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsq.le]
  rwa [inv_mul_lt_iff₀ hsq, mul_one]

private lemma hasSum_splitCartanSummand_pos {q : ℝ} (hq : 0 < q) {α₁ α₂ β : ℂ}
    (h₁ : ‖α₁ * β‖ < Real.sqrt q) (h₂ : ‖α₂ * β‖ < Real.sqrt q) :
    let t := (Real.sqrt q : ℂ)⁻¹ * β
    HasSum (fun k : ℕ ↦ splitCartanSummand q α₁ α₂ β ((k + 1 : ℕ) : ℤ))
      ((1 + (q : ℂ)⁻¹)⁻¹ *
        ((1 - (q : ℂ)⁻¹ * α₁ * α₂ * t ^ 2) * (1 - α₁ * t)⁻¹ * (1 - α₂ * t)⁻¹ - 1)) := by
  intro t
  have ht₁ : ‖α₁ * t‖ < 1 := by
    rw [show α₁ * t = (Real.sqrt q : ℂ)⁻¹ * (α₁ * β) by ring]
    exact norm_inv_sqrt_mul_lt_one hq h₁
  have ht₂ : ‖α₂ * t‖ < 1 := by
    rw [show α₂ * t = (Real.sqrt q : ℂ)⁻¹ * (α₂ * β) by ring]
    exact norm_inv_sqrt_mul_lt_one hq h₂
  set g : ℕ → ℂ := fun k ↦ completeHomogSym2 (k : ℤ) α₁ α₂ * t ^ k
  have hg_sum : Summable g := summable_completeHomogSym2_mul_pow ht₁ ht₂
  have hg_val : ∑' k : ℕ, g k = (1 - α₁ * t)⁻¹ * (1 - α₂ * t)⁻¹ :=
    (hasSum_completeHomogSym2_mul_pow ht₁ ht₂).tsum_eq
  have hg_shift : Summable (fun k : ℕ ↦ g (k + 1)) := (summable_nat_add_iff 1).mpr hg_sum
  have hg_shift_val : ∑' k : ℕ, g (k + 1) = (1 - α₁ * t)⁻¹ * (1 - α₂ * t)⁻¹ - 1 := by
    have h0 := hg_sum.tsum_eq_zero_add
    have hg0 : g 0 = 1 := by simp [g]
    rw [hg_val, hg0] at h0
    linear_combination -h0
  set g₂ : ℕ → ℂ := fun k ↦ completeHomogSym2 (((k + 1 : ℕ) : ℤ) - 2) α₁ α₂ * t ^ (k + 1)
  have hg₂_step : ∀ n : ℕ, g₂ (n + 1) = t ^ 2 * g n := fun n ↦ by
    simp only [g₂, g]
    rw [show (((n + 1 + 1 : ℕ) : ℤ) - 2) = (n : ℤ) by omega]
    ring
  have hg₂_sum : Summable g₂ :=
    (summable_nat_add_iff 1).mp ((funext hg₂_step) ▸ hg_sum.mul_left (t ^ 2))
  have hg₂_val : ∑' k : ℕ, g₂ k = t ^ 2 * ((1 - α₁ * t)⁻¹ * (1 - α₂ * t)⁻¹) := by
    rw [hg₂_sum.tsum_eq_zero_add, show g₂ 0 = 0 by simp [g₂], zero_add]
    rw [funext hg₂_step, tsum_mul_left, hg_val]
  have hterm : (fun k : ℕ ↦ splitCartanSummand q α₁ α₂ β ((k + 1 : ℕ) : ℤ)) =
      fun k : ℕ ↦ (1 + (q : ℂ)⁻¹)⁻¹ * (g (k + 1) - (q : ℂ)⁻¹ * α₁ * α₂ * g₂ k) := by
    ext k
    simp only [splitCartanSummand, zpow_natCast, g, g₂, t]
    rw [macdonaldZonalGL2_nat_zero q α₁ α₂ (by omega : 1 ≤ k + 1), div_eq_mul_inv, mul_pow]
    ring
  rw [hterm]
  have hcomb_sum : Summable (fun k : ℕ ↦
      (1 + (q : ℂ)⁻¹)⁻¹ * (g (k + 1) - (q : ℂ)⁻¹ * α₁ * α₂ * g₂ k)) :=
    (hg_shift.sub (hg₂_sum.mul_left ((q : ℂ)⁻¹ * α₁ * α₂))).mul_left (1 + (q : ℂ)⁻¹)⁻¹
  suffices htsum : ∑' k : ℕ,
      (1 + (q : ℂ)⁻¹)⁻¹ * (g (k + 1) - (q : ℂ)⁻¹ * α₁ * α₂ * g₂ k) =
      (1 + (q : ℂ)⁻¹)⁻¹ *
        ((1 - (q : ℂ)⁻¹ * α₁ * α₂ * t ^ 2) * (1 - α₁ * t)⁻¹ * (1 - α₂ * t)⁻¹ - 1) from
    htsum ▸ hcomb_sum.hasSum
  rw [tsum_mul_left, hg_shift.tsum_sub (hg₂_sum.mul_left ((q : ℂ)⁻¹ * α₁ * α₂))]
  rw [tsum_mul_left, hg_shift_val, hg₂_val]
  ring

/-- Unconditional summability of the split Ichino-Ikeda Cartan series over $\mathbb{Z}$ inside the
convergence strip
$\max(\|\alpha_1 \beta\|, \|\alpha_2 \beta\|, \|\alpha_1^{-1}\beta^{-1}\|,
\|\alpha_2^{-1}\beta^{-1}\|) < q^{1/2}$. -/
theorem summable_splitCartanSummand {q : ℝ} (hq : 0 < q)
    {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) {β : ℂ}
    (h₁ : ‖α₁ * β‖ < Real.sqrt q) (h₂ : ‖α₂ * β‖ < Real.sqrt q)
    (h₃ : ‖α₁⁻¹ * β⁻¹‖ < Real.sqrt q) (h₄ : ‖α₂⁻¹ * β⁻¹‖ < Real.sqrt q) :
    Summable (splitCartanSummand q α₁ α₂ β) := by
  have hnat : Summable (fun n : ℕ ↦ splitCartanSummand q α₁ α₂ β (n : ℤ)) :=
    (summable_nat_add_iff 1).mp (hasSum_splitCartanSummand_pos hq h₁ h₂).summable
  have hneg : Summable (fun n : ℕ ↦ splitCartanSummand q α₁ α₂ β (-((n : ℤ) + 1))) := by
    have heq : (fun n : ℕ ↦ splitCartanSummand q α₁ α₂ β (-((n : ℤ) + 1))) =
        fun k : ℕ ↦ splitCartanSummand q α₁⁻¹ α₂⁻¹ β⁻¹ ((k + 1 : ℕ) : ℤ) := funext fun k ↦ by
      rw [show (-((k : ℤ) + 1)) = -((k + 1 : ℕ) : ℤ) by omega]
      exact splitCartanSummand_neg q hα₁ hα₂ β ((k + 1 : ℕ) : ℤ)
    rw [heq]
    exact (hasSum_splitCartanSummand_pos hq h₃ h₄).summable
  exact Summable.of_nat_of_neg_add_one hnat hneg

private lemma sub_inv_q_mul_ne_zero_of_strip {q : ℝ} (hq0 : 0 < q) {u v β : ℂ} (hβ : β ≠ 0)
    (hu : ‖u * β‖ < Real.sqrt q) (hv : ‖v * β⁻¹‖ < Real.sqrt q) :
    1 - (q : ℂ)⁻¹ * u * v ≠ 0 := by
  intro h0
  have hnorm1 : ‖(q : ℂ)⁻¹ * u * v‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
  have hprod : (q : ℂ)⁻¹ * u * v =
      ((Real.sqrt q : ℂ)⁻¹ * (u * β)) * ((Real.sqrt q : ℂ)⁻¹ * (v * β⁻¹)) := by
    have hsq2 : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by exact_mod_cast Real.sq_sqrt hq0.le
    rw [← hsq2, ← inv_pow]
    have hb1 : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ
    linear_combination (Real.sqrt q : ℂ)⁻¹ ^ 2 * u * v * hb1.symm
  have hltu := norm_inv_sqrt_mul_lt_one hq0 hu
  have hltv := norm_inv_sqrt_mul_lt_one hq0 hv
  have hlt_prod : ‖(q : ℂ)⁻¹ * u * v‖ < 1 := by
    rw [hprod, norm_mul]
    exact lt_of_lt_of_eq (mul_lt_mul'' hltu hltv (norm_nonneg _) (norm_nonneg _)) (mul_one 1)
  linarith

/-- Exact rational simplification of `ichinoIkedaRatioU2U1Split` inside the convergence strip. -/
theorem ichinoIkedaRatioU2U1Split_eq_rational {q : ℝ} (hq : 1 < q)
    {α₁ α₂ β : ℂ} (hβ : β ≠ 0)
    (h₁ : ‖α₁ * β‖ < Real.sqrt q) (h₂ : ‖α₂ * β‖ < Real.sqrt q)
    (h₃ : ‖α₁⁻¹ * β⁻¹‖ < Real.sqrt q) (h₄ : ‖α₂⁻¹ * β⁻¹‖ < Real.sqrt q) :
    ichinoIkedaRatioU2U1Split q α₁ α₂ β =
      (1 - (q : ℂ)⁻¹) * (1 - (q : ℂ)⁻¹ * α₁ * α₂⁻¹) * (1 - (q : ℂ)⁻¹ * α₂ * α₁⁻¹) *
        (1 + (q : ℂ)⁻¹)⁻¹ * localBaseChangeHalfU2U1Split q α₁ α₂ β := by
  have hq0 : 0 < q := by linarith
  have hq_sub1 : (1 : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by
    have hpos : 0 < 1 - q⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
    exact_mod_cast hpos.ne'
  have hq_add1 : (1 : ℂ) + (q : ℂ)⁻¹ ≠ 0 := by
    have hpos : 0 < 1 + q⁻¹ := by positivity
    exact_mod_cast hpos.ne'
  have h_ad12 := sub_inv_q_mul_ne_zero_of_strip hq0 hβ h₁ h₄
  have h_ad21 := sub_inv_q_mul_ne_zero_of_strip hq0 hβ h₂ h₃
  have hq_sq : (1 : ℂ) - ((q : ℂ)⁻¹) ^ 2 = (1 - (q : ℂ)⁻¹) * (1 + (q : ℂ)⁻¹) := by ring
  simp only [ichinoIkedaRatioU2U1Split, grossFactorU2Split, localAdjointLU2Split,
    localAdjointLU1Split, hq_sq]
  field_simp [hq_sub1, hq_add1, h_ad12, h_ad21]

private lemma add_two_fracs {Z A P1 P2 B N1 N2 R : ℂ}
    (hZ : Z ≠ 0) (hP1 : P1 ≠ 0) (hP2 : P2 ≠ 0) (hN1 : N1 ≠ 0) (hN2 : N2 ≠ 0)
    (hpoly : Z * P1 * P2 * N1 * N2 + (A - P1 * P2) * N1 * N2 + (B - N1 * N2) * P1 * P2 = R) :
    1 + Z⁻¹ * (A * P1⁻¹ * P2⁻¹ - 1) + Z⁻¹ * (B * N1⁻¹ * N2⁻¹ - 1) =
      R * Z⁻¹ * (P1⁻¹ * P2⁻¹ * N1⁻¹ * N2⁻¹) := by
  simp only [inv_eq_one_div]
  field_simp [hZ, hP1, hP2, hN1, hN2]
  linear_combination hpoly

/-- **Split Unramified Ichino-Ikeda-Harris Local Integral Formula**:
For $q > 1$ and $\alpha_1, \alpha_2, \beta \in \mathbb{C}^\times$ in the convergence strip
$\max(\|\alpha_1\beta\|, \|\alpha_2\beta\|, \|\alpha_1^{-1}\beta^{-1}\|,
\|\alpha_2^{-1}\beta^{-1}\|) < q^{1/2}$,
$$\sum_{m \in \mathbb{Z}} \Omega_{\alpha_1, \alpha_2}(\mathrm{diag}(\varpi^m, 1)) \, \beta^m
  = \Delta_{\mathrm{U}(2)}^{\mathrm{split}}(q) \cdot
    \frac{L_v(1/2, \mathrm{BC}(\pi_v) \times \mathrm{BC}(\sigma_v))}
    {L_v(1, \pi_v, \mathrm{Ad}) \, L_v(1, \sigma_v, \mathrm{Ad})}.$$ -/
theorem splitCartanIntegral_eq_ichinoIkedaRatio {q : ℝ} (hq : 1 < q)
    {α₁ α₂ β : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ : β ≠ 0)
    (h₁ : ‖α₁ * β‖ < Real.sqrt q) (h₂ : ‖α₂ * β‖ < Real.sqrt q)
    (h₃ : ‖α₁⁻¹ * β⁻¹‖ < Real.sqrt q) (h₄ : ‖α₂⁻¹ * β⁻¹‖ < Real.sqrt q) :
    splitCartanIntegral q α₁ α₂ β = ichinoIkedaRatioU2U1Split q α₁ α₂ β := by
  have hq0 : 0 < q := by linarith
  have hsqc : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq0).ne'
  have hsq2 : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by exact_mod_cast Real.sq_sqrt hq0.le
  have h1q : (1 : ℂ) + (q : ℂ)⁻¹ ≠ 0 := by
    have hpos : 0 < 1 + q⁻¹ := by positivity
    exact_mod_cast hpos.ne'
  have hpos_has := hasSum_splitCartanSummand_pos hq0 h₁ h₂
  have hneg_has := hasSum_splitCartanSummand_pos hq0 h₃ h₄
  have hnat_sum : Summable (fun n : ℕ ↦ splitCartanSummand q α₁ α₂ β (n : ℤ)) :=
    (summable_nat_add_iff 1).mp hpos_has.summable
  have hneg_eq : (fun n : ℕ ↦ splitCartanSummand q α₁ α₂ β (-((n : ℤ) + 1))) =
      fun k : ℕ ↦ splitCartanSummand q α₁⁻¹ α₂⁻¹ β⁻¹ ((k + 1 : ℕ) : ℤ) := funext fun k ↦ by
    rw [show (-((k : ℤ) + 1)) = -((k + 1 : ℕ) : ℤ) by omega]
    exact splitCartanSummand_neg q hα₁ hα₂ β ((k + 1 : ℕ) : ℤ)
  have hneg_sum : Summable (fun n : ℕ ↦ splitCartanSummand q α₁ α₂ β (-((n : ℤ) + 1))) :=
    hneg_eq.symm ▸ hneg_has.summable
  rw [splitCartanIntegral, tsum_of_nat_of_neg_add_one hnat_sum hneg_sum]
  rw [hnat_sum.tsum_eq_zero_add, Nat.cast_zero, splitCartanSummand_zero]
  rw [hpos_has.tsum_eq, hneg_eq, hneg_has.tsum_eq]
  rw [ichinoIkedaRatioU2U1Split_eq_rational hq hβ h₁ h₂ h₃ h₄]
  simp only [localBaseChangeHalfU2U1Split]
  have hd_ne {w : ℂ} (hw : ‖w‖ < Real.sqrt q) : 1 - (Real.sqrt q : ℂ)⁻¹ * w ≠ 0 := fun h0 ↦ by
    have hn := norm_inv_sqrt_mul_lt_one hq0 hw
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hn
    exact lt_irrefl 1 hn
  have hrw1 : (Real.sqrt q : ℂ)⁻¹ * α₁ * β = α₁ * ((Real.sqrt q : ℂ)⁻¹ * β) := by ring
  have hrw2 : (Real.sqrt q : ℂ)⁻¹ * α₂ * β = α₂ * ((Real.sqrt q : ℂ)⁻¹ * β) := by ring
  have hrw3 : (Real.sqrt q : ℂ)⁻¹ * α₁⁻¹ * β⁻¹ = α₁⁻¹ * ((Real.sqrt q : ℂ)⁻¹ * β⁻¹) := by ring
  have hrw4 : (Real.sqrt q : ℂ)⁻¹ * α₂⁻¹ * β⁻¹ = α₂⁻¹ * ((Real.sqrt q : ℂ)⁻¹ * β⁻¹) := by ring
  rw [hrw1, hrw2, hrw3, hrw4]
  have hd1 : 1 - α₁ * ((Real.sqrt q : ℂ)⁻¹ * β) ≠ 0 := by
    rw [← hrw1, mul_assoc]
    exact hd_ne h₁
  have hd2 : 1 - α₂ * ((Real.sqrt q : ℂ)⁻¹ * β) ≠ 0 := by
    rw [← hrw2, mul_assoc]
    exact hd_ne h₂
  have hd3 : 1 - α₁⁻¹ * ((Real.sqrt q : ℂ)⁻¹ * β⁻¹) ≠ 0 := by
    rw [← hrw3, mul_assoc]
    exact hd_ne h₃
  have hd4 : 1 - α₂⁻¹ * ((Real.sqrt q : ℂ)⁻¹ * β⁻¹) ≠ 0 := by
    rw [← hrw4, mul_assoc]
    exact hd_ne h₄
  refine add_two_fracs h1q hd1 hd2 hd3 hd4 ?_
  rw [← hsq2, ← inv_pow]
  simp only [inv_eq_one_div]
  field_simp [hα₁, hα₂, hβ, hsqc]
  ring

/-! ### 2. Inert Unramified Cases: Anisotropic $\mathrm{U}(1) \hookrightarrow \mathrm{U}(1,1)$
and $BC_1$ $\mathrm{U}(1,1) \hookrightarrow \mathrm{U}(2,1)$ -/

/-- Antidiagonal symplectic-unitary pinning matrix
$\Phi_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \in \mathrm{Mat}_2(\mathbb{C})$ defining
the non-trivial Frobenius outer automorphism $g \mapsto \Phi_2 \, {}^{t}g^{-1} \Phi_2^{-1}$ of
$\widehat{\mathrm{U}(2)} = \mathrm{GL}_2(\mathbb{C})$. -/
def unitaryPhi2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 1 => 0

/-- Orthogonality $\Phi_2 \Phi_2^{\mathsf{T}} = I_2$. -/
@[scoped simp] theorem unitaryPhi2_mul_transpose : unitaryPhi2 * unitaryPhi2.transpose = 1 := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [unitaryPhi2, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [unitaryPhi2, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases j
    · simp [unitaryPhi2, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [unitaryPhi2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete off-diagonal entry evaluations of `unitaryPhi2`. -/
theorem unitaryPhi2_entries : unitaryPhi2 0 1 = 1 ∧ unitaryPhi2 1 0 = -1 :=
  ⟨rfl, rfl⟩

/-- Frobenius-twisted $L$-group adjoint action
$\mathrm{Ad}(\mathrm{diag}(\gamma, 1) \rtimes \mathrm{Fr}_v)(X) =
\mathrm{diag}(\gamma, 1) \cdot (-\Phi_2 X^{\mathsf{T}} \Phi_2^{\mathsf{T}}) \cdot
\mathrm{diag}(\gamma^{-1}, 1)$ on $\mathfrak{gl}_2(\mathbb{C})$ for unramified $\pi_v$ on
quasi-split $\mathrm{U}(1,1)(F_v)$ at an inert place. -/
noncomputable def inertAdjointOpU2 (γ : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![γ, 1] * (-(unitaryPhi2 * X.transpose * unitaryPhi2.transpose)) *
    Matrix.diagonal ![γ⁻¹, 1]

/-- `inertAdjointOpU2` preserves the zero matrix. -/
@[simp] theorem inertAdjointOpU2_zero (γ : ℂ) : inertAdjointOpU2 γ 0 = 0 := by
  simp [inertAdjointOpU2]

/-- Explicit matrix entries of `inertAdjointOpU2` for $\gamma \neq 0$, exhibiting eigenvalues
$\{+1, -1, \gamma, \gamma^{-1}\}$ on $\{E_{00} - E_{11}, E_{00} + E_{11}, E_{01}, E_{10}\}$. -/
theorem inertAdjointOpU2_apply {γ : ℂ} (hγ : γ ≠ 0) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    inertAdjointOpU2 γ X 0 0 = -X 1 1 ∧
      inertAdjointOpU2 γ X 0 1 = γ * X 0 1 ∧
      inertAdjointOpU2 γ X 1 0 = γ⁻¹ * X 1 0 ∧
      inertAdjointOpU2 γ X 1 1 = -X 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · suffices γ * X 1 1 * γ⁻¹ = X 1 1 by
      simpa [inertAdjointOpU2, unitaryPhi2, Matrix.mul_apply, Fin.sum_univ_two]
    have h1 : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ
    linear_combination X 1 1 * h1
  · simp [inertAdjointOpU2, unitaryPhi2, Matrix.mul_apply, Fin.sum_univ_two]
  · suffices X 1 0 * γ⁻¹ = γ⁻¹ * X 1 0 by
      simpa [inertAdjointOpU2, unitaryPhi2, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [inertAdjointOpU2, unitaryPhi2, Matrix.mul_apply, Fin.sum_univ_two]

/-- On the identity matrix $I_2$, `inertAdjointOpU2` acts by $-1$ for $\gamma \neq 0$. -/
@[simp] theorem inertAdjointOpU2_one {γ : ℂ} (hγ : γ ≠ 0) : inertAdjointOpU2 γ 1 = -1 := by
  obtain ⟨h00, h01, h10, h11⟩ := inertAdjointOpU2_apply hγ 1
  ext i j
  fin_cases i
  · fin_cases j
    · simpa using h00
    · simpa using h01
  · fin_cases j
    · simpa using h10
    · simpa using h11

/-- Concrete witness evaluations of `inertAdjointOpU2` at $\gamma = 1$ and $\gamma = 2$. -/
theorem inertAdjointOpU2_concrete_vals :
    inertAdjointOpU2 1 1 = -1 ∧ inertAdjointOpU2 2 1 = -1 :=
  ⟨inertAdjointOpU2_one one_ne_zero, inertAdjointOpU2_one (by norm_num)⟩

/-- Local Gross motive factor $\Delta_{\mathrm{U}(2)}^{\mathrm{inert}}(q) =
(1 + q^{-1})^{-1} (1 - q^{-2})^{-1}$ at an inert place ($\eta_v(\varpi) = -1$). -/
noncomputable def grossFactorU2Inert (q : ℝ) : ℂ :=
  (1 + (q : ℂ)⁻¹)⁻¹ * (1 - ((q : ℂ)⁻¹) ^ 2)⁻¹

/-- Degenerate evaluation of `grossFactorU2Inert` at $q = 0$. -/
@[simp] theorem grossFactorU2Inert_zero : grossFactorU2Inert 0 = 1 := by
  simp [grossFactorU2Inert]

/-- Local adjoint $L$-factor $L_v(1, \sigma_v, \mathrm{Ad}) = L_v(1, \eta_v) = (1 + q^{-1})^{-1}$
for compact anisotropic $\mathrm{U}(1)(F_v) = E_v^1$ at an inert place. -/
noncomputable def localAdjointLU1Inert (q : ℝ) : ℂ := (1 + (q : ℂ)⁻¹)⁻¹

/-- Degenerate evaluation of `localAdjointLU1Inert` at $q = 0$. -/
@[simp] theorem localAdjointLU1Inert_zero : localAdjointLU1Inert 0 = 1 := by
  simp [localAdjointLU1Inert]

/-- Local adjoint $L$-factor
$L_v(1, \pi_v, \mathrm{Ad}) =
(1 - q^{-2})^{-1} (1 - q^{-1} \gamma)^{-1} (1 - q^{-1} \gamma^{-1})^{-1}$
matching the eigenvalues $\{+1, -1, \gamma, \gamma^{-1}\}$ of `inertAdjointOpU2`. -/
noncomputable def localAdjointLU11Inert (q : ℝ) (γ : ℂ) : ℂ :=
  (1 - ((q : ℂ)⁻¹) ^ 2)⁻¹ * (1 - (q : ℂ)⁻¹ * γ)⁻¹ * (1 - (q : ℂ)⁻¹ * γ⁻¹)⁻¹

theorem localAdjointLU11Inert_def (q : ℝ) (γ : ℂ) :
    localAdjointLU11Inert q γ =
      (1 - ((q : ℂ)⁻¹) ^ 2)⁻¹ * (1 - (q : ℂ)⁻¹ * γ)⁻¹ * (1 - (q : ℂ)⁻¹ * γ⁻¹)⁻¹ := rfl

/-- Degenerate evaluation of `localAdjointLU11Inert` at $q = 0$. -/
@[simp] theorem localAdjointLU11Inert_zero (γ : ℂ) : localAdjointLU11Inert 0 γ = 1 := by
  simp [localAdjointLU11Inert]

/-- Central base-change $L$-factor $L_v(1/2, \mathrm{BC}(\pi_v) \times \mathbf{1}) =
(1 - q^{-1} \gamma)^{-1} (1 - q^{-1} \gamma^{-1})^{-1}$ over $E_v$ ($q_E = q^2$). -/
noncomputable def localBaseChangeHalfU11U1Inert (q : ℝ) (γ : ℂ) : ℂ :=
  (1 - (q : ℂ)⁻¹ * γ)⁻¹ * (1 - (q : ℂ)⁻¹ * γ⁻¹)⁻¹

/-- Degenerate evaluation of `localBaseChangeHalfU11U1Inert` at $q = 0$. -/
@[simp] theorem localBaseChangeHalfU11U1Inert_zero (γ : ℂ) :
    localBaseChangeHalfU11U1Inert 0 γ = 1 := by
  simp [localBaseChangeHalfU11U1Inert]

/-- Inert unramified Ichino-Ikeda-Harris normalized local $L$-value ratio for anisotropic
$\mathrm{U}(1)(F_v) = E_v^1 \hookrightarrow \mathrm{U}(1,1)(F_v)$. -/
noncomputable def ichinoIkedaRatioU11U1Inert (q : ℝ) (γ : ℂ) : ℂ :=
  grossFactorU2Inert q * localBaseChangeHalfU11U1Inert q γ /
    (localAdjointLU11Inert q γ * localAdjointLU1Inert q)

/-- Degenerate evaluation of `ichinoIkedaRatioU11U1Inert` at $q = 0$. -/
@[simp] theorem ichinoIkedaRatioU11U1Inert_zero (γ : ℂ) :
    ichinoIkedaRatioU11U1Inert 0 γ = 1 := by
  simp [ichinoIkedaRatioU11U1Inert]

/-- **Inert Anisotropic Unramified Ichino-Ikeda-Harris Identity ($\mathrm{U}(1) \hookrightarrow
\mathrm{U}(1,1)$)**:
Because $\mathrm{U}(1)(F_v) = E_v^1 = \mathrm{U}(1)(\mathcal{O}_v)$ is already compact of
normalized Haar volume $1$ and acts trivially on the spherical vector, the local integral equals
`compactOpenSubgroupCell 1 1 1 = 1`, and the normalized $L$-ratio equals $1$ identically. -/
theorem ichinoIkedaRatioU11U1Inert_eq_one {q : ℝ} (hq : 1 < q) {γ : ℂ}
    (hγ₁ : 1 - (q : ℂ)⁻¹ * γ ≠ 0) (hγ₂ : 1 - (q : ℂ)⁻¹ * γ⁻¹ ≠ 0) :
    ichinoIkedaRatioU11U1Inert q γ = 1 ∧
      ichinoIkedaRatioU11U1Inert q γ = compactOpenSubgroupCell 1 1 1 := by
  have h1q_add : (1 : ℂ) + (q : ℂ)⁻¹ ≠ 0 := by
    have hpos : 0 < 1 + q⁻¹ := by positivity
    exact_mod_cast hpos.ne'
  have h1q_sq : (1 : ℂ) - ((q : ℂ)⁻¹) ^ 2 ≠ 0 := by
    have hi : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    have hpos : 0 < 1 - q⁻¹ ^ 2 := by nlinarith [inv_pos.mpr (by linarith : 0 < q)]
    exact_mod_cast hpos.ne'
  have hden : localAdjointLU11Inert q γ * localAdjointLU1Inert q ≠ 0 := by
    simp only [localAdjointLU11Inert, localAdjointLU1Inert]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (inv_ne_zero h1q_sq) (inv_ne_zero hγ₁)) (inv_ne_zero hγ₂))
      (inv_ne_zero h1q_add)
  have hnum_eq : grossFactorU2Inert q * localBaseChangeHalfU11U1Inert q γ =
      localAdjointLU11Inert q γ * localAdjointLU1Inert q := by
    simp only [grossFactorU2Inert, localBaseChangeHalfU11U1Inert,
      localAdjointLU11Inert, localAdjointLU1Inert]
    ring
  have heq1 : ichinoIkedaRatioU11U1Inert q γ = 1 := by
    rw [ichinoIkedaRatioU11U1Inert, hnum_eq, div_self hden]
  exact ⟨heq1, heq1.trans compactOpenSubgroupCell_unit.symm⟩

/-- Local Gross motive factor $\Delta_{\mathrm{U}(3)}^{\mathrm{inert}}(q) =
(1 + q^{-1})^{-1} (1 - q^{-2})^{-1} (1 + q^{-3})^{-1}$ at an inert place. -/
noncomputable def grossFactorU3Inert (q : ℝ) : ℂ :=
  (1 + (q : ℂ)⁻¹)⁻¹ * (1 - ((q : ℂ)⁻¹) ^ 2)⁻¹ * (1 + ((q : ℂ)⁻¹) ^ 3)⁻¹

theorem grossFactorU3Inert_def (q : ℝ) :
    grossFactorU3Inert q =
      (1 + (q : ℂ)⁻¹)⁻¹ * (1 - ((q : ℂ)⁻¹) ^ 2)⁻¹ * (1 + ((q : ℂ)⁻¹) ^ 3)⁻¹ := rfl

/-- Degenerate evaluation of `grossFactorU3Inert` at $q = 0$. -/
@[simp] theorem grossFactorU3Inert_zero : grossFactorU3Inert 0 = 1 := by
  simp [grossFactorU3Inert]

/-- Local adjoint $L$-factor $L_v(1, \pi_v, \mathrm{Ad})$ for unramified $\pi_v$ on quasi-split
$\mathrm{U}(2,1)(F_v)$ with Satake parameter $\alpha \in \mathbb{C}^\times$ at an inert place. -/
noncomputable def localAdjointLU21Inert (q : ℝ) (α : ℂ) : ℂ :=
  (1 - ((q : ℂ)⁻¹) ^ 2)⁻¹ * (1 + (q : ℂ)⁻¹)⁻¹ *
    (1 + (q : ℂ)⁻¹ * α)⁻¹ * (1 + (q : ℂ)⁻¹ * α⁻¹)⁻¹ *
    (1 - ((q : ℂ)⁻¹) ^ 2 * α)⁻¹ * (1 - ((q : ℂ)⁻¹) ^ 2 * α⁻¹)⁻¹

theorem localAdjointLU21Inert_def (q : ℝ) (α : ℂ) :
    localAdjointLU21Inert q α =
      (1 - ((q : ℂ)⁻¹) ^ 2)⁻¹ * (1 + (q : ℂ)⁻¹)⁻¹ *
        (1 + (q : ℂ)⁻¹ * α)⁻¹ * (1 + (q : ℂ)⁻¹ * α⁻¹)⁻¹ *
        (1 - ((q : ℂ)⁻¹) ^ 2 * α)⁻¹ * (1 - ((q : ℂ)⁻¹) ^ 2 * α⁻¹)⁻¹ := rfl

/-- Degenerate evaluation of `localAdjointLU21Inert` at $q = 0$. -/
@[simp] theorem localAdjointLU21Inert_zero (α : ℂ) : localAdjointLU21Inert 0 α = 1 := by
  simp [localAdjointLU21Inert]

/-- Central base-change product $L$-factor $L_v(1/2, \mathrm{BC}(\pi_v) \times
\mathrm{BC}(\sigma_v))$ for $(\mathrm{U}(2,1), \mathrm{U}(1,1))$ over $E_v$ ($q_E^{-1/2} = q^{-1}$),
with base-change parameters $(\alpha, 1, \alpha^{-1})$ and $(\beta, \beta^{-1})$. -/
noncomputable def localBaseChangeHalfU21U11Inert (q : ℝ) (α β : ℂ) : ℂ :=
  (1 - (q : ℂ)⁻¹ * α * β)⁻¹ * (1 - (q : ℂ)⁻¹ * α * β⁻¹)⁻¹ *
    (1 - (q : ℂ)⁻¹ * β)⁻¹ * (1 - (q : ℂ)⁻¹ * β⁻¹)⁻¹ *
    (1 - (q : ℂ)⁻¹ * α⁻¹ * β)⁻¹ * (1 - (q : ℂ)⁻¹ * α⁻¹ * β⁻¹)⁻¹

theorem localBaseChangeHalfU21U11Inert_def (q : ℝ) (α β : ℂ) :
    localBaseChangeHalfU21U11Inert q α β =
      (1 - (q : ℂ)⁻¹ * α * β)⁻¹ * (1 - (q : ℂ)⁻¹ * α * β⁻¹)⁻¹ *
        (1 - (q : ℂ)⁻¹ * β)⁻¹ * (1 - (q : ℂ)⁻¹ * β⁻¹)⁻¹ *
        (1 - (q : ℂ)⁻¹ * α⁻¹ * β)⁻¹ * (1 - (q : ℂ)⁻¹ * α⁻¹ * β⁻¹)⁻¹ := rfl

/-- Degenerate evaluation of `localBaseChangeHalfU21U11Inert` at $q = 0$. -/
@[simp] theorem localBaseChangeHalfU21U11Inert_zero (α β : ℂ) :
    localBaseChangeHalfU21U11Inert 0 α β = 1 := by
  simp [localBaseChangeHalfU21U11Inert]

/-- Inert unramified Ichino-Ikeda-Harris normalized local $L$-value ratio for
$\mathrm{U}(1,1)(F_v) \hookrightarrow \mathrm{U}(2,1)(F_v)$. -/
noncomputable def ichinoIkedaRatioU21U11Inert (q : ℝ) (α β : ℂ) : ℂ :=
  grossFactorU3Inert q * localBaseChangeHalfU21U11Inert q α β /
    (localAdjointLU21Inert q α * localAdjointLU11Inert q β)

theorem ichinoIkedaRatioU21U11Inert_def (q : ℝ) (α β : ℂ) :
    ichinoIkedaRatioU21U11Inert q α β =
      grossFactorU3Inert q * localBaseChangeHalfU21U11Inert q α β /
        (localAdjointLU21Inert q α * localAdjointLU11Inert q β) := rfl

/-- Degenerate evaluation of `ichinoIkedaRatioU21U11Inert` at $q = 0$. -/
@[simp] theorem ichinoIkedaRatioU21U11Inert_zero (α β : ℂ) :
    ichinoIkedaRatioU21U11Inert 0 α β = 1 := by
  simp [ichinoIkedaRatioU21U11Inert]

/-- Cartan double-coset summand of the inert $\mathrm{U}(1,1)(F_v) \hookrightarrow
\mathrm{U}(2,1)(F_v)$ local period integral over $H = \bigsqcup_{m=0}^\infty K_H a_m K_H$. -/
noncomputable def inertBC1CartanSummand (q : ℝ) (α β : ℂ) (m : ℕ) : ℂ :=
  cartanDoubleCosetVolU11Inert q m * macdonaldZonalU21Inert q α (m : ℤ) *
    macdonaldZonalU11Inert q β (m : ℤ)

/-- Full inert rank-one $BC_1$ Cartan integral
$I^{\mathrm{inert}}(\alpha, \beta) =
\sum_{m=0}^\infty \frac{\mathrm{vol}(K_H a_m K_H)}{\mathrm{vol}(K_H)} \,
\Omega_\alpha^{\mathrm{U}(2,1)}(a_m) \, \Omega_\beta^{\mathrm{U}(1,1)}(a_m)$. -/
noncomputable def inertBC1CartanIntegral (q : ℝ) (α β : ℂ) : ℂ :=
  ∑' m : ℕ, inertBC1CartanSummand q α β m

/-- At $m = 0$, the inert $BC_1$ Cartan summand equals $1$. -/
@[simp] theorem inertBC1CartanSummand_zero (q : ℝ) (α β : ℂ) :
    inertBC1CartanSummand q α β 0 = 1 := by
  simp [inertBC1CartanSummand]

/-- At $q = 0$, the inert $BC_1$ Cartan integral collapses to its $m = 0$ term $1$. -/
@[simp] theorem inertBC1CartanIntegral_zero_q (α β : ℂ) :
    inertBC1CartanIntegral 0 α β = 1 := by
  rw [inertBC1CartanIntegral, tsum_eq_single 0]
  · simp
  · intro m hm
    simp [inertBC1CartanSummand, cartanDoubleCosetVolU11Inert_def, hm]

private lemma inertBC1CartanSummand_succ {q : ℝ} (hq : 0 < q) (α β : ℂ) (n : ℕ) :
    let z := (q : ℂ)⁻¹
    inertBC1CartanSummand q α β (n + 1) =
      (1 + z ^ 3)⁻¹ * z ^ (n + 1) *
        (completeHomogSym2 ((n + 1 : ℕ) : ℤ) α α⁻¹ +
          (z - z ^ 2) * completeHomogSym2 (n : ℤ) α α⁻¹ -
          z ^ 3 * completeHomogSym2 ((n : ℤ) - 1) α α⁻¹) *
        (completeHomogSym2 ((n + 1 : ℕ) : ℤ) β β⁻¹ +
          (1 - z) * completeHomogSym2 (n : ℤ) β β⁻¹ -
          z * completeHomogSym2 ((n : ℤ) - 1) β β⁻¹) := by
  intro z
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have h1z : (1 : ℂ) + (q : ℂ)⁻¹ ≠ 0 := by
    have hpos : 0 < 1 + q⁻¹ := by positivity
    exact_mod_cast hpos.ne'
  simp only [inertBC1CartanSummand, cartanDoubleCosetVolU11Inert_def, Nat.add_one_ne_zero,
    ↓reduceIte, macdonaldZonalU21Inert_def, macdonaldZonalU11Inert_def]
  rw [macdonaldZonalBC1_nat_pos _ _ _ (by omega : 1 ≤ n + 1)]
  rw [macdonaldZonalBC1_nat_pos _ _ _ (by omega : 1 ≤ n + 1)]
  rw [show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) by omega]
  rw [show (((n + 1 : ℕ) : ℤ) - 2) = (n : ℤ) - 1 by omega]
  have hvol : ((q : ℂ) ^ (2 * (n + 1))) * (1 + z) *
      (((z ^ 2) ^ (n + 1) / (1 + z ^ 2 * z))) * (z ^ (n + 1) / (1 + z * 1)) =
      (1 + z ^ 3)⁻¹ * z ^ (n + 1) := by
    have hpow : (q : ℂ) ^ (2 * (n + 1)) * (z ^ 2) ^ (n + 1) = 1 := by
      simp only [z, ← pow_mul, mul_comm 2 (n + 1), inv_pow]
      exact mul_inv_cancel₀ (pow_ne_zero _ hqc)
    rw [mul_one, show z ^ 2 * z = z ^ 3 by ring, div_eq_mul_inv, div_eq_mul_inv]
    have h1z_inv : (1 + z) * (1 + z)⁻¹ = 1 := mul_inv_cancel₀ h1z
    linear_combination
      z ^ (n + 1) * (1 + z ^ 3)⁻¹ * (1 + z) * (1 + z)⁻¹ * hpow +
        z ^ (n + 1) * (1 + z ^ 3)⁻¹ * h1z_inv
  set PG := completeHomogSym2 ((n + 1 : ℕ) : ℤ) α α⁻¹ +
    (z - z ^ 2) * completeHomogSym2 (n : ℤ) α α⁻¹ -
    z ^ 3 * completeHomogSym2 ((n : ℤ) - 1) α α⁻¹
  set PH := completeHomogSym2 ((n + 1 : ℕ) : ℤ) β β⁻¹ +
    (1 - z) * completeHomogSym2 (n : ℤ) β β⁻¹ -
    z * completeHomogSym2 ((n : ℤ) - 1) β β⁻¹
  have h2 : z ^ 3 = ((q : ℂ)⁻¹) ^ 2 * (q : ℂ)⁻¹ := by ring
  simp only [z] at PG PH hvol h2 ⊢
  rw [← h2, mul_one]
  linear_combination PG * PH * hvol

private lemma one_le_max_norm_inv {x : ℂ} (hx : x ≠ 0) : 1 ≤ max ‖x‖ ‖x⁻¹‖ := by
  by_contra hlt
  have hlt' : max ‖x‖ ‖x⁻¹‖ < 1 := lt_of_not_ge hlt
  have h1 : ‖x‖ < 1 := lt_of_le_of_lt (le_max_left _ _) hlt'
  have h2 : ‖x⁻¹‖ < 1 := lt_of_le_of_lt (le_max_right _ _) hlt'
  have hmul : ‖x * x⁻¹‖ < 1 := by
    rw [norm_mul]
    exact lt_of_lt_of_eq (mul_lt_mul'' h1 h2 (norm_nonneg _) (norm_nonneg _)) (mul_one 1)
  rw [mul_inv_cancel₀ hx, norm_one] at hmul
  exact lt_irrefl 1 hmul

/-- Unconditional summability of `inertBC1CartanSummand` inside the convergence strip
$\max(\|\alpha\beta\|, \|\alpha\beta^{-1}\|, \|\alpha^{-1}\beta\|,
\|\alpha^{-1}\beta^{-1}\|) < q$. -/
theorem summable_inertBC1CartanSummand {q : ℝ} (hq : 1 < q)
    {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h₁ : ‖α * β‖ < q) (h₂ : ‖α * β⁻¹‖ < q)
    (h₃ : ‖α⁻¹ * β‖ < q) (h₄ : ‖α⁻¹ * β⁻¹‖ < q) :
    Summable (inertBC1CartanSummand q α β) := by
  have hq0 : 0 < q := by linarith
  rw [← summable_nat_add_iff 1]
  set Mα := max ‖α‖ ‖α⁻¹‖
  set Mβ := max ‖β‖ ‖β⁻¹‖
  have hMα1 : 1 ≤ Mα := one_le_max_norm_inv hα
  have hMβ1 : 1 ≤ Mβ := one_le_max_norm_inv hβ
  have hprod_lt : Mα * Mβ < q := by
    rw [max_mul_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (norm_nonneg _),
      mul_max_of_nonneg _ _ (norm_nonneg _)]
    simp only [← norm_mul]
    exact max_lt (max_lt h₁ h₂) (max_lt h₃ h₄)
  set r : ℝ := Mα * Mβ * q⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (mul_inv_lt_iff₀ hq0).mpr (by linarith)
  set C : ℝ := ‖(1 + ((q : ℂ)⁻¹) ^ 3)⁻¹‖ * 9
  have hdom : Summable (fun n : ℕ ↦ C * ((n : ℝ) + 2) ^ 2 * r ^ (n + 1)) := by
    have hs2 : Summable (fun m : ℕ ↦ (m : ℝ) ^ 2 * r ^ m) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_of_nonneg hr0])
    have hs2_shift : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ 2 * r ^ (n + 2)) :=
      (summable_nat_add_iff 2).mpr hs2
    by_cases hr_zero : r = 0
    · refine summable_of_ne_finset_zero (s := ∅) fun n _ ↦ ?_
      simp [hr_zero]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      convert hs2_shift.mul_left (C * r⁻¹) using 1
      ext n
      push_cast
      rw [pow_succ _ (n + 1)]
      have hrinv : r⁻¹ * r = 1 := inv_mul_cancel₀ hr_pos.ne'
      linear_combination C * ((n : ℝ) + 2) ^ 2 * r ^ (n + 1) * hrinv.symm
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [inertBC1CartanSummand_succ hq0 α β n]
  have hzp : ‖(q : ℂ)⁻¹‖ = q⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have hle_poly {x : ℂ} {Mx : ℝ} (hMx : Mx = max ‖x‖ ‖x⁻¹‖) (hMx1 : 1 ≤ Mx)
      {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1) :
      ‖completeHomogSym2 ((n + 1 : ℕ) : ℤ) x x⁻¹ + c₁ * completeHomogSym2 (n : ℤ) x x⁻¹ -
        c₂ * completeHomogSym2 ((n : ℤ) - 1) x x⁻¹‖ ≤ 3 * ((n : ℝ) + 2) * Mx ^ (n + 1) := by
    have hb1 : ‖completeHomogSym2 ((n + 1 : ℕ) : ℤ) x x⁻¹‖ ≤ ((n : ℝ) + 2) * Mx ^ (n + 1) := by
      have h := norm_completeHomogSym2_le (n + 1) x x⁻¹
      rw [← hMx] at h
      calc
        ‖completeHomogSym2 ((n + 1 : ℕ) : ℤ) x x⁻¹‖ ≤ ((n + 1 : ℕ) + 1 : ℝ) * Mx ^ (n + 1) := h
        _ = ((n : ℝ) + 2) * Mx ^ (n + 1) := by
            push_cast
            ring
    have hb2 : ‖c₁ * completeHomogSym2 (n : ℤ) x x⁻¹‖ ≤ ((n : ℝ) + 2) * Mx ^ (n + 1) := by
      rw [norm_mul]
      calc
        ‖c₁‖ * ‖completeHomogSym2 (n : ℤ) x x⁻¹‖
          ≤ 1 * (((n : ℝ) + 1) * Mx ^ n) :=
            mul_le_mul hc₁ (hMx ▸ norm_completeHomogSym2_le n x x⁻¹) (norm_nonneg _) zero_le_one
        _ ≤ ((n : ℝ) + 2) * Mx ^ (n + 1) := by
            rw [one_mul]
            refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
            exact pow_le_pow_right₀ hMx1 (Nat.le_succ n)
    have hb3 : ‖c₂ * completeHomogSym2 ((n : ℤ) - 1) x x⁻¹‖ ≤ ((n : ℝ) + 2) * Mx ^ (n + 1) := by
      rw [norm_mul]
      cases n with
      | zero =>
        simp only [Nat.cast_zero, zero_sub, completeHomogSym2_neg_one, norm_zero, mul_zero]
        positivity
      | succ m =>
        rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega]
        calc
          ‖c₂‖ * ‖completeHomogSym2 (m : ℤ) x x⁻¹‖
            ≤ 1 * (((m : ℝ) + 1) * Mx ^ m) :=
              mul_le_mul hc₂ (hMx ▸ norm_completeHomogSym2_le m x x⁻¹) (norm_nonneg _) zero_le_one
          _ ≤ (((m + 1 : ℕ) : ℝ) + 2) * Mx ^ (m + 1 + 1) := by
              rw [one_mul]
              push_cast
              refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
              exact pow_le_pow_right₀ hMx1 (by omega)
    have htri1 := norm_sub_le
      (completeHomogSym2 ((n + 1 : ℕ) : ℤ) x x⁻¹ + c₁ * completeHomogSym2 (n : ℤ) x x⁻¹)
      (c₂ * completeHomogSym2 ((n : ℤ) - 1) x x⁻¹)
    have htri2 := norm_add_le
      (completeHomogSym2 ((n + 1 : ℕ) : ℤ) x x⁻¹) (c₁ * completeHomogSym2 (n : ℤ) x x⁻¹)
    linarith
  have hqi_lt1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hqi_pos : 0 < q⁻¹ := inv_pos.mpr hq0
  have hcG1 : ‖(q : ℂ)⁻¹ - ((q : ℂ)⁻¹) ^ 2‖ ≤ 1 := by
    have heq : (q : ℂ)⁻¹ - ((q : ℂ)⁻¹) ^ 2 = ((q⁻¹ - q⁻¹ ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    nlinarith
  have hcG2 : ‖((q : ℂ)⁻¹) ^ 3‖ ≤ 1 := by
    rw [norm_pow, hzp]
    exact pow_le_one₀ hqi_pos.le hqi_lt1.le
  have hcH1 : ‖(1 : ℂ) - (q : ℂ)⁻¹‖ ≤ 1 := by
    have heq : (1 : ℂ) - (q : ℂ)⁻¹ = ((1 - q⁻¹ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hcH2 : ‖(q : ℂ)⁻¹‖ ≤ 1 := hzp ▸ hqi_lt1.le
  have hbG := hle_poly rfl hMα1 hcG1 hcG2
  have hbH := hle_poly rfl hMβ1 hcH1 hcH2
  rw [norm_mul, norm_mul, norm_mul, norm_pow, hzp]
  calc
    ‖(1 + ((q : ℂ)⁻¹) ^ 3)⁻¹‖ * (q⁻¹) ^ (n + 1) *
        ‖completeHomogSym2 ((n + 1 : ℕ) : ℤ) α α⁻¹ +
          ((q : ℂ)⁻¹ - ((q : ℂ)⁻¹) ^ 2) * completeHomogSym2 (n : ℤ) α α⁻¹ -
          ((q : ℂ)⁻¹) ^ 3 * completeHomogSym2 ((n : ℤ) - 1) α α⁻¹‖ *
        ‖completeHomogSym2 ((n + 1 : ℕ) : ℤ) β β⁻¹ +
          (1 - (q : ℂ)⁻¹) * completeHomogSym2 (n : ℤ) β β⁻¹ -
          (q : ℂ)⁻¹ * completeHomogSym2 ((n : ℤ) - 1) β β⁻¹‖
      ≤ ‖(1 + ((q : ℂ)⁻¹) ^ 3)⁻¹‖ * (q⁻¹) ^ (n + 1) *
          (3 * ((n : ℝ) + 2) * Mα ^ (n + 1)) * (3 * ((n : ℝ) + 2) * Mβ ^ (n + 1)) := by
        refine mul_le_mul ?_ hbH (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hbG (by positivity)
    _ = C * ((n : ℝ) + 2) ^ 2 * r ^ (n + 1) := by
        simp only [C, r, mul_pow]
        ring

private lemma four_shift_tsum {f : ℕ → ℂ} (hf : Summable f) (e₁ e₂ e₃ e₄ : ℂ)
    (hvanish : ∀ m : ℕ,
      f (m + 5) - e₁ * f (m + 4) + e₂ * f (m + 3) - e₃ * f (m + 2) + e₄ * f (m + 1) = 0) :
    (1 - e₁ + e₂ - e₃ + e₄) * ∑' m : ℕ, f m =
      (f 0 + f 1 + f 2 + f 3 + f 4) - e₁ * (f 0 + f 1 + f 2 + f 3) +
        e₂ * (f 0 + f 1 + f 2) - e₃ * (f 0 + f 1) + e₄ * f 0 := by
  have hs (d : ℕ) : Summable (fun m : ℕ ↦ f (m + d)) := (summable_nat_add_iff d).mpr hf
  have h0 : ∑' m : ℕ, f m = f 0 + ∑' m : ℕ, f (m + 1) := hf.tsum_eq_zero_add
  have h1 : ∑' m : ℕ, f (m + 1) = f 1 + ∑' m : ℕ, f (m + 2) := (hs 1).tsum_eq_zero_add
  have h2 : ∑' m : ℕ, f (m + 2) = f 2 + ∑' m : ℕ, f (m + 3) := (hs 2).tsum_eq_zero_add
  have h3 : ∑' m : ℕ, f (m + 3) = f 3 + ∑' m : ℕ, f (m + 4) := (hs 3).tsum_eq_zero_add
  have h4 : ∑' m : ℕ, f (m + 4) = f 4 + ∑' m : ℕ, f (m + 5) := (hs 4).tsum_eq_zero_add
  have htail_sum :
      ∑' m : ℕ, (f (m + 5) - e₁ * f (m + 4) + e₂ * f (m + 3) -
        e₃ * f (m + 2) + e₄ * f (m + 1)) = 0 := by
    rw [funext hvanish, tsum_zero]
  have s54 := (hs 5).tsum_sub ((hs 4).mul_left e₁)
  have s543 := ((hs 5).sub ((hs 4).mul_left e₁)).tsum_add ((hs 3).mul_left e₂)
  have s5432 := (((hs 5).sub ((hs 4).mul_left e₁)).add ((hs 3).mul_left e₂)).tsum_sub
    ((hs 2).mul_left e₃)
  have s_all := ((((hs 5).sub ((hs 4).mul_left e₁)).add ((hs 3).mul_left e₂)).sub
    ((hs 2).mul_left e₃)).tsum_add ((hs 1).mul_left e₄)
  rw [htail_sum] at s_all
  rw [s5432, s543, s54, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left] at s_all
  linear_combination h0 + h1 + h2 + h3 + h4 - e₁ * (h0 + h1 + h2 + h3) +
    e₂ * (h0 + h1 + h2) - e₃ * (h0 + h1) + e₄ * h0 - s_all

private lemma four_shift_cheb_vanish (z ta tb A₀ A₁ B₀ B₁ : ℂ) :
    let A₂ := ta * A₁ - A₀
    let A₃ := ta * A₂ - A₁
    let A₄ := ta * A₃ - A₂
    let B₂ := tb * B₁ - B₀
    let B₃ := tb * B₂ - B₁
    let B₄ := tb * B₃ - B₂
    let e₁ := ta * tb * z
    let e₂ := (ta ^ 2 + tb ^ 2 - 2) * z ^ 2
    let e₃ := ta * tb * z ^ 3
    let e₄ := z ^ 4
    z ^ 4 * A₄ * B₄ - e₁ * (z ^ 3 * A₃ * B₃) + e₂ * (z ^ 2 * A₂ * B₂) -
      e₃ * (z * A₁ * B₁) + e₄ * (A₀ * B₀) = 0 := by
  intro A₂ A₃ A₄ B₂ B₃ B₄ e₁ e₂ e₃ e₄
  ring

private lemma four_shift_init_identity {K : Type*} [CommRing K] (z ta tb D3 : K)
    (hD3 : (1 + z ^ 3) * D3 = 1) :
    let e₁ := ta * tb * z
    let e₂ := (ta ^ 2 + tb ^ 2 - 2) * z ^ 2
    let e₃ := ta * tb * z ^ 3
    let e₄ := z ^ 4
    let f0 : K := 1
    let f1 := D3 * z * (ta + (z - z ^ 2)) * (tb + (1 - z))
    let f2 := D3 * z ^ 2 * (ta ^ 2 - 1 + (z - z ^ 2) * ta - z ^ 3) *
      (tb ^ 2 - 1 + (1 - z) * tb - z)
    let f3 := D3 * z ^ 3 * (ta ^ 3 - 2 * ta + (z - z ^ 2) * (ta ^ 2 - 1) - z ^ 3 * ta) *
      (tb ^ 3 - 2 * tb + (1 - z) * (tb ^ 2 - 1) - z * tb)
    let f4 := D3 * z ^ 4 *
      (ta ^ 4 - 3 * ta ^ 2 + 1 + (z - z ^ 2) * (ta ^ 3 - 2 * ta) - z ^ 3 * (ta ^ 2 - 1)) *
      (tb ^ 4 - 3 * tb ^ 2 + 1 + (1 - z) * (tb ^ 3 - 2 * tb) - z * (tb ^ 2 - 1))
    (f0 + f1 + f2 + f3 + f4) - e₁ * (f0 + f1 + f2 + f3) +
      e₂ * (f0 + f1 + f2) - e₃ * (f0 + f1) + e₄ =
      D3 * ((1 - z ^ 2) * (1 + ta * z + z ^ 2) * (1 - ta * z ^ 2 + z ^ 4)) := by
  intro e₁ e₂ e₃ e₄ f0 f1 f2 f3 f4
  linear_combination (1 - e₁ + e₂ - e₃ + e₄) * hD3.symm

private lemma cheb_sym2_vals {x : ℂ} (hxp : x * x⁻¹ = 1) :
    completeHomogSym2 2 x x⁻¹ = (x + x⁻¹) ^ 2 - 1 ∧
      completeHomogSym2 3 x x⁻¹ = (x + x⁻¹) ^ 3 - 2 * (x + x⁻¹) ∧
      completeHomogSym2 4 x x⁻¹ = (x + x⁻¹) ^ 4 - 3 * (x + x⁻¹) ^ 2 + 1 := by
  have h2 : completeHomogSym2 2 x x⁻¹ = (x + x⁻¹) ^ 2 - 1 := by
    rw [completeHomogSym2_two]
    linear_combination -hxp
  have h3 : completeHomogSym2 3 x x⁻¹ = (x + x⁻¹) ^ 3 - 2 * (x + x⁻¹) := by
    have hr := completeHomogSym2_two_step_recurrence 2 x x⁻¹
    simp only [Nat.cast_ofNat, (by norm_num : (2 : ℤ) + 1 = 3),
      (by norm_num : (2 : ℤ) - 1 = 1), completeHomogSym2_one, h2, hxp, one_mul] at hr
    linear_combination hr
  have h4 : completeHomogSym2 4 x x⁻¹ = (x + x⁻¹) ^ 4 - 3 * (x + x⁻¹) ^ 2 + 1 := by
    have hr := completeHomogSym2_two_step_recurrence 3 x x⁻¹
    simp only [Nat.cast_ofNat, (by norm_num : (3 : ℤ) + 1 = 4),
      (by norm_num : (3 : ℤ) - 1 = 2), h3, h2, hxp, one_mul] at hr
    linear_combination hr
  exact ⟨h2, h3, h4⟩

private lemma sym_prod_four (z α αi β βi : ℂ) (ha : α * αi = 1) (hb : β * βi = 1) :
    (1 - α * β * z) * (1 - α * βi * z) * (1 - αi * β * z) * (1 - αi * βi * z) =
      1 - (α + αi) * (β + βi) * z + ((α + αi) ^ 2 + (β + βi) ^ 2 - 2) * z ^ 2 -
        (α + αi) * (β + βi) * z ^ 3 + z ^ 4 := by
  have h1 : (1 - α * β * z) * (1 - α * βi * z) =
      1 - α * (β + βi) * z + α ^ 2 * z ^ 2 := by
    calc
      (1 - α * β * z) * (1 - α * βi * z) =
          1 - α * (β + βi) * z + α ^ 2 * z ^ 2 * (β * βi) := by ring
      _ = 1 - α * (β + βi) * z + α ^ 2 * z ^ 2 := by rw [hb, mul_one]
  have h2 : (1 - αi * β * z) * (1 - αi * βi * z) =
      1 - αi * (β + βi) * z + αi ^ 2 * z ^ 2 := by
    calc
      (1 - αi * β * z) * (1 - αi * βi * z) =
          1 - αi * (β + βi) * z + αi ^ 2 * z ^ 2 * (β * βi) := by ring
      _ = 1 - αi * (β + βi) * z + αi ^ 2 * z ^ 2 := by rw [hb, mul_one]
  rw [mul_assoc ((1 - α * β * z) * (1 - α * βi * z)), h1, h2]
  calc
    (1 - α * (β + βi) * z + α ^ 2 * z ^ 2) * (1 - αi * (β + βi) * z + αi ^ 2 * z ^ 2) =
        1 - (α + αi) * (β + βi) * z +
          ((α + αi) ^ 2 - 2 * (α * αi) + (α * αi) * (β + βi) ^ 2) * z ^ 2 -
          (α * αi) * (α + αi) * (β + βi) * z ^ 3 + (α * αi) ^ 2 * z ^ 4 := by ring
    _ = 1 - (α + αi) * (β + βi) * z + ((α + αi) ^ 2 + (β + βi) ^ 2 - 2) * z ^ 2 -
          (α + αi) * (β + βi) * z ^ 3 + z ^ 4 := by
        rw [ha]
        ring

private lemma norm_lt_of_sq_mul_lt {q : ℝ} {u v w : ℂ} (hvw : v * w = 1)
    (h1 : ‖u * v‖ < q) (h2 : ‖u * w‖ < q) : ‖u‖ < q := by
  have huvw : u ^ 2 = (u * v) * (u * w) := by linear_combination u ^ 2 * hvw.symm
  have hsq : ‖u‖ ^ 2 < q ^ 2 := by
    rw [← norm_pow, huvw, norm_mul, sq q]
    exact mul_lt_mul'' h1 h2 (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg u, norm_nonneg (u * v)]

private noncomputable def chebCombo (x c₁ c₂ : ℂ) (j : ℕ) : ℂ :=
  completeHomogSym2 ((j + 1 : ℕ) : ℤ) x x⁻¹ +
    c₁ * completeHomogSym2 (j : ℤ) x x⁻¹ - c₂ * completeHomogSym2 ((j : ℤ) - 1) x x⁻¹

private lemma chebCombo_rec {x : ℂ} (hxp : x * x⁻¹ = 1) (c₁ c₂ : ℂ) (k : ℕ) :
    chebCombo x c₁ c₂ (k + 2) =
      (x + x⁻¹) * chebCombo x c₁ c₂ (k + 1) - chebCombo x c₁ c₂ k := by
  simp only [chebCombo]
  have hr2 := completeHomogSym2_two_step_recurrence (k + 2) x x⁻¹
  have hr1 := completeHomogSym2_two_step_recurrence (k + 1) x x⁻¹
  have hr0 := completeHomogSym2_two_step_recurrence k x x⁻¹
  rw [hxp, one_mul] at hr2 hr1 hr0
  rw [show (((k + 2 : ℕ) : ℤ) + 1) = (k : ℤ) + 3 by omega,
    show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega,
    show ((k : ℤ) + 2 - 1) = (k : ℤ) + 1 by omega] at hr2
  rw [show (((k + 1 : ℕ) : ℤ) + 1) = (k : ℤ) + 2 by omega,
    show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega,
    show ((k : ℤ) + 1 - 1) = (k : ℤ) by omega] at hr1
  rw [show ((k + 2 + 1 : ℕ) : ℤ) = (k : ℤ) + 3 by omega,
    show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega,
    show ((k : ℤ) + 2 - 1) = (k : ℤ) + 1 by omega,
    show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega,
    show ((k : ℤ) + 1 - 1) = (k : ℤ) by omega]
  linear_combination hr2 + c₁ * hr1 - c₂ * hr0

private lemma cancel_inert_ratio {K : Type*} [Field K]
    {A B C P1 P2 Q1 Q2 M1 M2 R1 R2 R3 R4 : K}
    (hA : A * A⁻¹ = 1) (hB : B * B⁻¹ = 1) (hM1 : M1 * M1⁻¹ = 1) (hM2 : M2 * M2⁻¹ = 1)
    (hR1 : R1 * R1⁻¹ = 1) (hR2 : R2 * R2⁻¹ = 1) (hR3 : R3 * R3⁻¹ = 1) (hR4 : R4 * R4⁻¹ = 1) :
    R1 * R2 * R3 * R4 *
        ((A⁻¹ * B⁻¹ * C⁻¹) * (R1⁻¹ * R2⁻¹ * M1⁻¹ * M2⁻¹ * R3⁻¹ * R4⁻¹) /
          ((B⁻¹ * A⁻¹ * P1⁻¹ * P2⁻¹ * Q1⁻¹ * Q2⁻¹) * (B⁻¹ * M1⁻¹ * M2⁻¹))) =
      C⁻¹ * (B * (P1 * P2) * (Q1 * Q2)) := by
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  calc
    R1 * R2 * R3 * R4 *
        (A⁻¹ * B⁻¹ * C⁻¹ * (R1⁻¹ * R2⁻¹ * M1⁻¹ * M2⁻¹ * R3⁻¹ * R4⁻¹) *
          (B * A * P1 * P2 * Q1 * Q2 * (B * M1 * M2)))
      = (R1 * R1⁻¹) * (R2 * R2⁻¹) * (R3 * R3⁻¹) * (R4 * R4⁻¹) *
          (A * A⁻¹) * (B * B⁻¹) * (M1 * M1⁻¹) * (M2 * M2⁻¹) *
          (C⁻¹ * (B * (P1 * P2) * (Q1 * Q2))) := by ring
    _ = C⁻¹ * (B * (P1 * P2) * (Q1 * Q2)) := by
        rw [hR1, hR2, hR3, hR4, hA, hB, hM1, hM2]
        ring

/-- **Inert Quasi-Split $BC_1$ Unramified Ichino-Ikeda-Harris Formula ($\mathrm{U}(1,1)
\hookrightarrow \mathrm{U}(2,1)$)**:
For $q > 1$ and $\alpha, \beta \in \mathbb{C}^\times$ in the convergence strip
$\max(\|\alpha\beta\|, \|\alpha\beta^{-1}\|, \|\alpha^{-1}\beta\|,
\|\alpha^{-1}\beta^{-1}\|) < q$,
$$\sum_{m=0}^\infty \frac{\mathrm{vol}(K_H a_m K_H)}{\mathrm{vol}(K_H)} \,
  \Omega_\alpha^{\mathrm{U}(2,1)}(a_m) \, \Omega_\beta^{\mathrm{U}(1,1)}(a_m)
  = \Delta_{\mathrm{U}(3)}^{\mathrm{inert}}(q) \cdot
    \frac{L_v(1/2, \mathrm{BC}(\pi_v) \times \mathrm{BC}(\sigma_v))}
    {L_v(1, \pi_v, \mathrm{Ad}) \, L_v(1, \sigma_v, \mathrm{Ad})}.$$ -/
theorem inertBC1CartanIntegral_eq_ichinoIkedaRatio {q : ℝ} (hq : 1 < q)
    {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (h₁ : ‖α * β‖ < q) (h₂ : ‖α * β⁻¹‖ < q)
    (h₃ : ‖α⁻¹ * β‖ < q) (h₄ : ‖α⁻¹ * β⁻¹‖ < q) :
    inertBC1CartanIntegral q α β = ichinoIkedaRatioU21U11Inert q α β := by
  have hq0 : 0 < q := by linarith
  have hf : Summable (inertBC1CartanSummand q α β) :=
    summable_inertBC1CartanSummand hq hα hβ h₁ h₂ h₃ h₄
  have hαp : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
  have hβp : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ
  have h_norm_lt {w : ℂ} (hw : ‖w‖ < q) : ‖w * (q : ℂ)⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    exact (mul_inv_lt_iff₀ hq0).mpr (by linarith)
  have hr_ne {w : ℂ} (hw : ‖w‖ < q) : 1 - w * (q : ℂ)⁻¹ ≠ 0 := fun h0 ↦ by
    have hn := h_norm_lt hw
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hn
    exact lt_irrefl 1 hn
  have hr₁_ne := hr_ne h₁
  have hr₂_ne := hr_ne h₂
  have hr₃_ne := hr_ne h₃
  have hr₄_ne := hr_ne h₄
  set z : ℂ := (q : ℂ)⁻¹
  set ta : ℂ := α + α⁻¹
  set tb : ℂ := β + β⁻¹
  set e₁ := ta * tb * z
  set e₂ := (ta ^ 2 + tb ^ 2 - 2) * z ^ 2
  set e₃ := ta * tb * z ^ 3
  set e₄ := z ^ 4
  have hf_vanish : ∀ m : ℕ,
      inertBC1CartanSummand q α β (m + 5) - e₁ * inertBC1CartanSummand q α β (m + 4) +
        e₂ * inertBC1CartanSummand q α β (m + 3) - e₃ * inertBC1CartanSummand q α β (m + 2) +
        e₄ * inertBC1CartanSummand q α β (m + 1) = 0 := by
    intro m
    have hs (j : ℕ) : inertBC1CartanSummand q α β (m + j + 1) =
        (1 + z ^ 3)⁻¹ * z ^ (m + 1) *
          (z ^ j * chebCombo α (z - z ^ 2) (z ^ 3) (m + j) *
            chebCombo β (1 - z) z (m + j)) := by
      have heq := inertBC1CartanSummand_succ hq0 α β (m + j)
      simp only [z, chebCombo] at heq ⊢
      rw [heq, show m + j + 1 = (m + 1) + j by omega, pow_add]
      ring
    rw [show m + 5 = m + 4 + 1 by omega, hs 4, show m + 4 = m + 3 + 1 by omega, hs 3]
    rw [show m + 3 = m + 2 + 1 by omega, hs 2, show m + 2 = m + 1 + 1 by omega, hs 1]
    rw [show m + 1 = m + 0 + 1 by omega, hs 0]
    have ha_step (j : ℕ) : chebCombo α (z - z ^ 2) (z ^ 3) (m + (j + 2)) =
        ta * chebCombo α (z - z ^ 2) (z ^ 3) (m + (j + 1)) -
          chebCombo α (z - z ^ 2) (z ^ 3) (m + j) := by
      simpa [ta, Nat.add_assoc] using chebCombo_rec hαp (z - z ^ 2) (z ^ 3) (m + j)
    have hb_step (j : ℕ) : chebCombo β (1 - z) z (m + (j + 2)) =
        tb * chebCombo β (1 - z) z (m + (j + 1)) - chebCombo β (1 - z) z (m + j) := by
      simpa [tb, Nat.add_assoc] using chebCombo_rec hβp (1 - z) z (m + j)
    have ha4 := ha_step 2
    have ha3 := ha_step 1
    have ha2 := ha_step 0
    have hb4 := hb_step 2
    have hb3 := hb_step 1
    have hb2 := hb_step 0
    simp only [Nat.add_zero] at ha2 hb2 ⊢
    rw [ha4, ha3, ha2, hb4, hb3, hb2]
    have hch := four_shift_cheb_vanish z ta tb
      (chebCombo α (z - z ^ 2) (z ^ 3) m) (chebCombo α (z - z ^ 2) (z ^ 3) (m + 1))
      (chebCombo β (1 - z) z m) (chebCombo β (1 - z) z (m + 1))
    simp only [e₁, e₂, e₃, e₄] at hch ⊢
    linear_combination (1 + z ^ 3)⁻¹ * z ^ (m + 1) * hch
  have htsum := four_shift_tsum hf e₁ e₂ e₃ e₄ hf_vanish
  change (1 - e₁ + e₂ - e₃ + e₄) * inertBC1CartanIntegral q α β = _ at htsum
  rw [← sym_prod_four z α α⁻¹ β β⁻¹ hαp hβp] at htsum
  obtain ⟨ha2, ha3, ha4⟩ := cheb_sym2_vals hαp
  obtain ⟨hb2, hb3, hb4⟩ := cheb_sym2_vals hβp
  have h1z_add : (1 : ℂ) + (q : ℂ)⁻¹ ≠ 0 := by
    have hp : 0 < 1 + q⁻¹ := by positivity
    exact_mod_cast hp.ne'
  have h1z_sq : (1 : ℂ) - ((q : ℂ)⁻¹) ^ 2 ≠ 0 := by
    have hp : 0 < 1 - q⁻¹ ^ 2 := by
      have hz_lt1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
      nlinarith [inv_pos.mpr hq0]
    exact_mod_cast hp.ne'
  have h1z_cu : (1 : ℂ) + ((q : ℂ)⁻¹) ^ 3 ≠ 0 := by
    have hp : 0 < 1 + q⁻¹ ^ 3 := by positivity
    exact_mod_cast hp.ne'
  have hβ_lt_q : ‖β‖ < q :=
    norm_lt_of_sq_mul_lt hαp (by rwa [mul_comm]) (by rwa [mul_comm])
  have hβi_lt_q : ‖β⁻¹‖ < q :=
    norm_lt_of_sq_mul_lt hαp (by rwa [mul_comm]) (by rwa [mul_comm])
  have h_one_sub_z_ne {w : ℂ} (hw : ‖w‖ < q) : 1 - (q : ℂ)⁻¹ * w ≠ 0 := fun h0 ↦ by
    have hn := h_norm_lt hw
    rw [mul_comm, (sub_eq_zero.mp h0).symm, norm_one] at hn
    exact lt_irrefl 1 hn
  have hrhs_rat :
      (1 - α * β * z) * (1 - α * β⁻¹ * z) * (1 - α⁻¹ * β * z) * (1 - α⁻¹ * β⁻¹ * z) *
          ichinoIkedaRatioU21U11Inert q α β =
        (1 + z ^ 3)⁻¹ * ((1 - z ^ 2) * (1 + ta * z + z ^ 2) * (1 - ta * z ^ 2 + z ^ 4)) := by
    have hb_ne1 := h_one_sub_z_ne hβ_lt_q
    have hb_ne2 := h_one_sub_z_ne hβi_lt_q
    have hfac1 : (1 + z * α) * (1 + z * α⁻¹) = 1 + ta * z + z ^ 2 := by
      simp only [ta]
      linear_combination z ^ 2 * hαp
    have hfac2 : (1 - z ^ 2 * α) * (1 - z ^ 2 * α⁻¹) = 1 - ta * z ^ 2 + z ^ 4 := by
      simp only [ta]
      linear_combination z ^ 4 * hαp
    have hcore :
        (1 - α * β * (q : ℂ)⁻¹) * (1 - α * β⁻¹ * (q : ℂ)⁻¹) *
            (1 - α⁻¹ * β * (q : ℂ)⁻¹) * (1 - α⁻¹ * β⁻¹ * (q : ℂ)⁻¹) *
            ichinoIkedaRatioU21U11Inert q α β =
          (1 + ((q : ℂ)⁻¹) ^ 3)⁻¹ * ((1 - ((q : ℂ)⁻¹) ^ 2) *
            ((1 + (q : ℂ)⁻¹ * α) * (1 + (q : ℂ)⁻¹ * α⁻¹)) *
            ((1 - ((q : ℂ)⁻¹) ^ 2 * α) * (1 - ((q : ℂ)⁻¹) ^ 2 * α⁻¹))) := by
      simp only [ichinoIkedaRatioU21U11Inert, grossFactorU3Inert, localBaseChangeHalfU21U11Inert,
        localAdjointLU21Inert, localAdjointLU11Inert]
      rw [show (q : ℂ)⁻¹ * α * β = α * β * (q : ℂ)⁻¹ by ring,
        show (q : ℂ)⁻¹ * α * β⁻¹ = α * β⁻¹ * (q : ℂ)⁻¹ by ring,
        show (q : ℂ)⁻¹ * α⁻¹ * β = α⁻¹ * β * (q : ℂ)⁻¹ by ring,
        show (q : ℂ)⁻¹ * α⁻¹ * β⁻¹ = α⁻¹ * β⁻¹ * (q : ℂ)⁻¹ by ring]
      exact cancel_inert_ratio (mul_inv_cancel₀ h1z_add) (mul_inv_cancel₀ h1z_sq)
        (mul_inv_cancel₀ hb_ne1) (mul_inv_cancel₀ hb_ne2) (mul_inv_cancel₀ hr₁_ne)
        (mul_inv_cancel₀ hr₂_ne) (mul_inv_cancel₀ hr₃_ne) (mul_inv_cancel₀ hr₄_ne)
    simp only [z] at hfac1 hfac2 ⊢
    rw [hcore, hfac1, hfac2]
  have hprod_ne :
      (1 - α * β * z) * (1 - α * β⁻¹ * z) * (1 - α⁻¹ * β * z) * (1 - α⁻¹ * β⁻¹ * z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hr₁_ne hr₂_ne) hr₃_ne) hr₄_ne
  apply mul_left_cancel₀ hprod_ne
  rw [htsum, hrhs_rat]
  rw [inertBC1CartanSummand_zero]
  rw [inertBC1CartanSummand_succ hq0 α β 0]
  rw [inertBC1CartanSummand_succ hq0 α β 1]
  rw [inertBC1CartanSummand_succ hq0 α β 2]
  rw [inertBC1CartanSummand_succ hq0 α β 3]
  simp only [Nat.reduceAdd, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_sub, sub_self,
    (by norm_num : (2 : ℤ) - 1 = 1), (by norm_num : (3 : ℤ) - 1 = 2),
    completeHomogSym2_neg_one, completeHomogSym2_zero, completeHomogSym2_one,
    ha2, ha3, ha4, hb2, hb3, hb4, mul_zero, mul_one, sub_zero, pow_one]
  exact four_shift_init_identity z ta tb (1 + z ^ 3)⁻¹ (mul_inv_cancel₀ h1z_cu)

/-! ### 3. Concrete Rational Evaluations and Convergence-Strip Sharpness -/

/-- Explicit rational evaluation of the split local Euler factors and period integral at
$q = 4$, $\alpha_1 = \alpha_2 = 1$, $\beta = 1$ (testing coalescing Satake parameters):
$I^{\mathrm{split}}(1, 1, 1) = 27 / 5$. -/
theorem splitCartanIntegral_four_one_one_one :
    grossFactorU2Split 4 = 64 / 45 ∧
      localAdjointLU1Split 4 = 4 / 3 ∧
      localAdjointLU2Split 4 1 1 = 256 / 81 ∧
      localBaseChangeHalfU2U1Split 4 1 1 1 = 16 ∧
      ichinoIkedaRatioU2U1Split 4 1 1 1 = 27 / 5 ∧
      splitCartanIntegral 4 1 1 1 = 27 / 5 := by
  have hsq : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmain : splitCartanIntegral 4 1 1 1 = ichinoIkedaRatioU2U1Split 4 1 1 1 := by
    apply splitCartanIntegral_eq_ichinoIkedaRatio (by norm_num)
      one_ne_zero one_ne_zero one_ne_zero
    · simp [hsq]
    · simp [hsq]
    · simp [hsq]
    · simp [hsq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [grossFactorU2Split]
  · norm_num [localAdjointLU1Split]
  · norm_num [localAdjointLU2Split]
  · simp [localBaseChangeHalfU2U1Split, hsq]
    norm_num
  · simp [ichinoIkedaRatioU2U1Split, grossFactorU2Split, localAdjointLU1Split,
      localAdjointLU2Split, localBaseChangeHalfU2U1Split, hsq]
    norm_num
  · rw [hmain]
    simp [ichinoIkedaRatioU2U1Split, grossFactorU2Split, localAdjointLU1Split,
      localAdjointLU2Split, localBaseChangeHalfU2U1Split, hsq]
    norm_num

/-- Explicit rational evaluation of the split period integral at distinct Satake parameters
$q = 9$, $\alpha_1 = 2$, $\alpha_2 = 1/2$, $\beta = 1$: $I^{\mathrm{split}}(2, 1/2, 1) = 28 / 5$. -/
theorem splitCartanIntegral_nine_two_half_one :
    grossFactorU2Split 9 = 729 / 640 ∧
      localAdjointLU1Split 9 = 9 / 8 ∧
      localAdjointLU2Split 9 2 (2 : ℂ)⁻¹ = 6561 / 2800 ∧
      localBaseChangeHalfU2U1Split 9 2 (2 : ℂ)⁻¹ 1 = 324 / 25 ∧
      ichinoIkedaRatioU2U1Split 9 2 (2 : ℂ)⁻¹ 1 = 28 / 5 ∧
      splitCartanIntegral 9 2 (2 : ℂ)⁻¹ 1 = 28 / 5 := by
  have hsq : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmain : splitCartanIntegral 9 2 (2 : ℂ)⁻¹ 1 =
      ichinoIkedaRatioU2U1Split 9 2 (2 : ℂ)⁻¹ 1 := by
    apply splitCartanIntegral_eq_ichinoIkedaRatio (by norm_num)
      (by norm_num) (by norm_num) one_ne_zero
    · simp [hsq]
      norm_num
    · simp [hsq]
      norm_num
    · simp [hsq]
      norm_num
    · simp [hsq]
      norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [grossFactorU2Split]
  · norm_num [localAdjointLU1Split]
  · norm_num [localAdjointLU2Split]
  · simp [localBaseChangeHalfU2U1Split, hsq]
    norm_num
  · simp [ichinoIkedaRatioU2U1Split, grossFactorU2Split, localAdjointLU1Split,
      localAdjointLU2Split, localBaseChangeHalfU2U1Split, hsq]
    norm_num
  · rw [hmain]
    simp [ichinoIkedaRatioU2U1Split, grossFactorU2Split, localAdjointLU1Split,
      localAdjointLU2Split, localBaseChangeHalfU2U1Split, hsq]
    norm_num

/-- Concrete evaluations of the inert anisotropic local factors and ratio at $q = 3, \gamma = 1$
and $q = 5, \gamma = 1, 2$. -/
theorem ichinoIkedaRatioU11U1Inert_concrete_vals :
    grossFactorU2Inert 3 = 27 / 32 ∧
      grossFactorU2Inert 5 = 125 / 144 ∧
      localAdjointLU1Inert 3 = 3 / 4 ∧
      localAdjointLU1Inert 5 = 5 / 6 ∧
      localAdjointLU11Inert 3 1 = 81 / 32 ∧
      localBaseChangeHalfU11U1Inert 3 1 = 9 / 4 ∧
      ichinoIkedaRatioU11U1Inert 3 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [grossFactorU2Inert]
  · norm_num [grossFactorU2Inert]
  · norm_num [localAdjointLU1Inert]
  · norm_num [localAdjointLU1Inert]
  · norm_num [localAdjointLU11Inert]
  · norm_num [localBaseChangeHalfU11U1Inert]
  · exact (ichinoIkedaRatioU11U1Inert_eq_one (by norm_num) (by norm_num) (by norm_num)).1

/-- Second concrete witness batch for `localAdjointLU11Inert`, `localBaseChangeHalfU11U1Inert`,
and `ichinoIkedaRatioU11U1Inert` at $q = 5$. -/
theorem ichinoIkedaRatioU11U1Inert_five_vals :
    localAdjointLU11Inert 5 1 = 625 / 384 ∧
      localBaseChangeHalfU11U1Inert 5 1 = 25 / 16 ∧
      ichinoIkedaRatioU11U1Inert 5 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [localAdjointLU11Inert]
  · norm_num [localBaseChangeHalfU11U1Inert]
  · exact (ichinoIkedaRatioU11U1Inert_eq_one (by norm_num) (by norm_num) (by norm_num)).1

/-- Concrete evaluations of the inert $BC_1$ local factors and Cartan period integral at
$q = 3$, $(\alpha, \beta) = (1, 1)$ ($128 / 21$) and $(\alpha, \beta) = (1, -1)$ ($8 / 21$). -/
theorem inertBC1CartanIntegral_three_concrete_vals :
    grossFactorU3Inert 3 = 729 / 896 ∧
      grossFactorU3Inert 2 = 64 / 81 ∧
      localAdjointLU21Inert 3 1 = 19683 / 32768 ∧
      localBaseChangeHalfU21U11Inert 3 1 1 = 729 / 64 ∧
      ichinoIkedaRatioU21U11Inert 3 1 1 = 128 / 21 ∧
      inertBC1CartanIntegral 3 1 1 = 128 / 21 ∧
      inertBC1CartanIntegral 3 1 (-1) = 8 / 21 := by
  have hm1 : inertBC1CartanIntegral 3 1 1 = ichinoIkedaRatioU21U11Inert 3 1 1 :=
    inertBC1CartanIntegral_eq_ichinoIkedaRatio (by norm_num) one_ne_zero one_ne_zero
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm2 : inertBC1CartanIntegral 3 1 (-1) = ichinoIkedaRatioU21U11Inert 3 1 (-1) :=
    inertBC1CartanIntegral_eq_ichinoIkedaRatio (by norm_num) one_ne_zero (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [grossFactorU3Inert]
  · norm_num [grossFactorU3Inert]
  · norm_num [localAdjointLU21Inert]
  · norm_num [localBaseChangeHalfU21U11Inert]
  · norm_num [ichinoIkedaRatioU21U11Inert, grossFactorU3Inert, localBaseChangeHalfU21U11Inert,
      localAdjointLU21Inert, localAdjointLU11Inert]
  · rw [hm1]
    norm_num [ichinoIkedaRatioU21U11Inert, grossFactorU3Inert, localBaseChangeHalfU21U11Inert,
      localAdjointLU21Inert, localAdjointLU11Inert]
  · rw [hm2]
    norm_num [ichinoIkedaRatioU21U11Inert, grossFactorU3Inert, localBaseChangeHalfU21U11Inert,
      localAdjointLU21Inert, localAdjointLU11Inert]

/-- Second concrete witness batch for `localAdjointLU21Inert`, `localBaseChangeHalfU21U11Inert`,
`ichinoIkedaRatioU21U11Inert`, `inertBC1CartanSummand`, and `splitCartanSummand`. -/
theorem summand_and_inert_second_witnesses :
    localAdjointLU21Inert 3 (-1) = 19683 / 12800 ∧
      localBaseChangeHalfU21U11Inert 3 1 (-1) = 729 / 4096 ∧
      ichinoIkedaRatioU21U11Inert 3 1 (-1) = 8 / 21 ∧
      inertBC1CartanSummand 3 1 1 1 = 40 / 21 ∧
      splitCartanSummand 4 1 1 1 1 = 4 / 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [localAdjointLU21Inert]
  · norm_num [localBaseChangeHalfU21U11Inert]
  · norm_num [ichinoIkedaRatioU21U11Inert, grossFactorU3Inert, localBaseChangeHalfU21U11Inert,
      localAdjointLU21Inert, localAdjointLU11Inert]
  · simp [inertBC1CartanSummand, cartanDoubleCosetVolU11Inert_def, macdonaldZonalU11Inert_def,
      macdonaldZonalU21Inert_def, macdonaldZonalBC1_one]
    norm_num
  · simp [splitCartanSummand, macdonaldZonalGL2_four_one_one_one_zero]

private lemma splitCartanSummand_one_step_diff (q : ℝ) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (β : ℂ)
    (k : ℕ) :
    splitCartanSummand q α₁ α₂ β ((k + 2 : ℕ) : ℤ) -
        ((Real.sqrt q : ℂ)⁻¹ * α₂ * β) * splitCartanSummand q α₁ α₂ β ((k + 1 : ℕ) : ℤ) =
      (1 + (q : ℂ)⁻¹)⁻¹ * (1 - (q : ℂ)⁻¹ * α₂ * α₁⁻¹) *
        ((Real.sqrt q : ℂ)⁻¹ * α₁ * β) ^ (k + 2) := by
  simp only [splitCartanSummand, zpow_natCast]
  rw [macdonaldZonalGL2_nat_zero q α₁ α₂ (by omega : 1 ≤ k + 2)]
  rw [macdonaldZonalGL2_nat_zero q α₁ α₂ (by omega : 1 ≤ k + 1)]
  have hr1 := completeHomogSym2_sub_mul_right (k + 2) α₁ α₂
  have hr2 := completeHomogSym2_sub_mul_right k α₁ α₂
  rw [show ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by omega] at hr1
  rw [show ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) by omega]
  rw [show ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 by omega]
  have ha1 : α₁ * α₁⁻¹ = 1 := mul_inv_cancel₀ hα₁
  simp only [div_eq_mul_inv, mul_pow]
  have hpow1 : α₁ ^ (k + 2) = α₁ ^ k * α₁ ^ 2 := by ring
  rw [hpow1] at hr1 ⊢
  linear_combination
    (1 + (q : ℂ)⁻¹)⁻¹ * ((Real.sqrt q : ℂ)⁻¹) ^ (k + 2) * β ^ (k + 2) * hr1 -
      (1 + (q : ℂ)⁻¹)⁻¹ * (q : ℂ)⁻¹ * α₁ * α₂ * ((Real.sqrt q : ℂ)⁻¹) ^ (k + 2) *
        β ^ (k + 2) * hr2 +
      (1 + (q : ℂ)⁻¹)⁻¹ * (q : ℂ)⁻¹ * α₁ ^ k * α₁ * α₂ * ((Real.sqrt q : ℂ)⁻¹) ^ (k + 2) *
        β ^ (k + 2) * ha1

/-- **Sharpness / Divergence Theorem Outside the Convergence Strip**:
If $q > 1$, $\alpha_1, \alpha_2, \beta \in \mathbb{C}^\times$, and
$q^{1/2} \le \|\alpha_1 \beta\|$, then the split Cartan series diverges (`¬ Summable`). -/
theorem not_summable_splitCartanSummand_of_sqrt_le_norm_mul {q : ℝ} (hq : 1 < q)
    {α₁ α₂ β : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ : β ≠ 0)
    (hge : Real.sqrt q ≤ ‖α₁ * β‖) :
    ¬ Summable (splitCartanSummand q α₁ α₂ β) := by
  intro hsum
  have hq0 : 0 < q := by linarith
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsqc : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  have h1q : (1 : ℂ) + (q : ℂ)⁻¹ ≠ 0 := by
    have hpos : 0 < 1 + q⁻¹ := by positivity
    exact_mod_cast hpos.ne'
  have hinj1 : Function.Injective (fun k : ℕ ↦ ((k + 1 : ℕ) : ℤ)) := fun a b h ↦ by
    have hab : a + 1 = b + 1 := Nat.cast_injective h
    omega
  have hinj2 : Function.Injective (fun k : ℕ ↦ ((k + 2 : ℕ) : ℤ)) := fun a b h ↦ by
    have hab : a + 2 = b + 2 := Nat.cast_injective h
    omega
  have hs1 : Summable (fun k : ℕ ↦ splitCartanSummand q α₁ α₂ β ((k + 1 : ℕ) : ℤ)) :=
    hsum.comp_injective hinj1
  have hs2 : Summable (fun k : ℕ ↦ splitCartanSummand q α₁ α₂ β ((k + 2 : ℕ) : ℤ)) :=
    hsum.comp_injective hinj2
  have hnorm_r1 : 1 ≤ ‖(Real.sqrt q : ℂ)⁻¹ * α₁ * β‖ := by
    rw [mul_assoc, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le]
    exact (le_inv_mul_iff₀ hsq_pos).mpr (by linarith)
  have hgeom_of_diff {r C₁ : ℂ} (hC₁ : C₁ ≠ 0) (hr : r ≠ 0)
      (hd : Summable (fun k : ℕ ↦ C₁ * r ^ (k + 2))) : Summable (fun k : ℕ ↦ r ^ k) := by
    have hne : C₁ * r ^ 2 ≠ 0 := mul_ne_zero hC₁ (pow_ne_zero 2 hr)
    convert hd.mul_left (C₁ * r ^ 2)⁻¹ using 1
    ext k
    rw [show r ^ (k + 2) = r ^ 2 * r ^ k by ring, ← mul_assoc C₁ (r ^ 2) (r ^ k)]
    rw [← mul_assoc (C₁ * r ^ 2)⁻¹, inv_mul_cancel₀ hne, one_mul]
  by_cases hc : 1 - (q : ℂ)⁻¹ * α₂ * α₁⁻¹ = 0
  · have hα₂_eq : α₂ = (q : ℂ) * α₁ := by
      have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
      have h1 : (q : ℂ)⁻¹ * α₂ * α₁⁻¹ = 1 := (sub_eq_zero.mp hc).symm
      calc
        α₂ = (q : ℂ) * ((q : ℂ)⁻¹ * α₂ * α₁⁻¹) * α₁ := by
          simp only [inv_eq_one_div]
          field_simp [hqc, hα₁]
        _ = (q : ℂ) * α₁ := by rw [h1, mul_one]
    have hsymm_eq : splitCartanSummand q α₂ α₁ β = splitCartanSummand q α₁ α₂ β :=
      funext (splitCartanSummand_symm_params q α₂ α₁ β)
    have hdiff2 : Summable (fun k : ℕ ↦
        splitCartanSummand q α₂ α₁ β ((k + 2 : ℕ) : ℤ) -
          ((Real.sqrt q : ℂ)⁻¹ * α₁ * β) *
            splitCartanSummand q α₂ α₁ β ((k + 1 : ℕ) : ℤ)) := by
      rw [hsymm_eq]
      exact hs2.sub (hs1.mul_left _)
    rw [funext (splitCartanSummand_one_step_diff q hα₂ β)] at hdiff2
    set r₂ := (Real.sqrt q : ℂ)⁻¹ * α₂ * β
    have hr₂_ne : r₂ ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hsqc) hα₂) hβ
    have hc2_ne : 1 - (q : ℂ)⁻¹ * α₁ * α₂⁻¹ ≠ 0 := by
      have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
      rw [hα₂_eq]
      have hsimpl : 1 - (q : ℂ)⁻¹ * α₁ * ((q : ℂ) * α₁)⁻¹ = 1 - ((q : ℂ)⁻¹) ^ 2 := by
        simp only [inv_eq_one_div]
        field_simp [hqc, hα₁]
      rw [hsimpl]
      have hi : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
      have hpos : 0 < 1 - q⁻¹ ^ 2 := by nlinarith [inv_pos.mpr hq0]
      exact_mod_cast hpos.ne'
    have hgeom := hgeom_of_diff (mul_ne_zero (inv_ne_zero h1q) hc2_ne) hr₂_ne hdiff2
    have hlt1 : ‖r₂‖ < 1 := summable_geometric_iff_norm_lt_one.mp hgeom
    have hge_q : q ≤ ‖r₂‖ := by
      have hr2_eq : r₂ = (q : ℂ) * ((Real.sqrt q : ℂ)⁻¹ * α₁ * β) := by
        simp only [r₂, hα₂_eq]
        ring
      rw [hr2_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      nlinarith
    linarith
  · set r₁ := (Real.sqrt q : ℂ)⁻¹ * α₁ * β
    have hr₁_ne : r₁ ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hsqc) hα₁) hβ
    have hdiff1 : Summable (fun k : ℕ ↦
        splitCartanSummand q α₁ α₂ β ((k + 2 : ℕ) : ℤ) -
          ((Real.sqrt q : ℂ)⁻¹ * α₂ * β) *
            splitCartanSummand q α₁ α₂ β ((k + 1 : ℕ) : ℤ)) := hs2.sub (hs1.mul_left _)
    rw [funext (splitCartanSummand_one_step_diff q hα₁ β)] at hdiff1
    have hgeom := hgeom_of_diff (mul_ne_zero (inv_ne_zero h1q) hc) hr₁_ne hdiff1
    have hlt1 : ‖r₁‖ < 1 := summable_geometric_iff_norm_lt_one.mp hgeom
    linarith

/-- **Boundary Divergence Sharpness**: at the critical boundary $\|\alpha_1 \beta\| = q^{1/2}$ of
the convergence strip, `splitCartanSummand` fails to be summable. -/
theorem not_summable_splitCartanSummand_of_norm_mul_eq_sqrt {q : ℝ} (hq : 1 < q)
    {α₁ α₂ β : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ : β ≠ 0)
    (heq : ‖α₁ * β‖ = Real.sqrt q) :
    ¬ Summable (splitCartanSummand q α₁ α₂ β) :=
  not_summable_splitCartanSummand_of_sqrt_le_norm_mul hq hα₁ hα₂ hβ heq.symm.le

/-- **Exact Necessary-and-Sufficient Convergence Strip Characterization**:
For $q > 1$ and $\alpha_1, \alpha_2, \beta \in \mathbb{C}^\times$, the split Cartan series
converges absolutely if and only if
$\max(\|\alpha_1 \beta\|, \|\alpha_2 \beta\|, \|\alpha_1^{-1}\beta^{-1}\|,
\|\alpha_2^{-1}\beta^{-1}\|) < q^{1/2}$. -/
theorem summable_splitCartanSummand_iff {q : ℝ} (hq : 1 < q)
    {α₁ α₂ β : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ : β ≠ 0) :
    Summable (splitCartanSummand q α₁ α₂ β) ↔
      ‖α₁ * β‖ < Real.sqrt q ∧ ‖α₂ * β‖ < Real.sqrt q ∧
        ‖α₁⁻¹ * β⁻¹‖ < Real.sqrt q ∧ ‖α₂⁻¹ * β⁻¹‖ < Real.sqrt q := by
  refine ⟨fun hsum ↦ ?_, fun ⟨h₁, h₂, h₃, h₄⟩ ↦
    summable_splitCartanSummand (by linarith) hα₁ hα₂ h₁ h₂ h₃ h₄⟩
  have h1 : ‖α₁ * β‖ < Real.sqrt q := by
    by_contra hle
    exact not_summable_splitCartanSummand_of_sqrt_le_norm_mul hq hα₁ hα₂ hβ (not_lt.mp hle) hsum
  have h2 : ‖α₂ * β‖ < Real.sqrt q := by
    by_contra hle
    have hsum_symm : Summable (splitCartanSummand q α₂ α₁ β) :=
      (funext (splitCartanSummand_symm_params q α₂ α₁ β)).symm ▸ hsum
    exact not_summable_splitCartanSummand_of_sqrt_le_norm_mul hq hα₂ hα₁ hβ (not_lt.mp hle)
      hsum_symm
  have hsum_inv : Summable (splitCartanSummand q α₁⁻¹ α₂⁻¹ β⁻¹) := by
    have hcomp := hsum.comp_injective neg_injective
    convert hcomp using 1
    ext m
    exact (splitCartanSummand_neg q hα₁ hα₂ β m).symm
  have h3 : ‖α₁⁻¹ * β⁻¹‖ < Real.sqrt q := by
    by_contra hle
    exact not_summable_splitCartanSummand_of_sqrt_le_norm_mul hq
      (inv_ne_zero hα₁) (inv_ne_zero hα₂) (inv_ne_zero hβ) (not_lt.mp hle) hsum_inv
  have h4 : ‖α₂⁻¹ * β⁻¹‖ < Real.sqrt q := by
    by_contra hle
    have hsum_inv_symm : Summable (splitCartanSummand q α₂⁻¹ α₁⁻¹ β⁻¹) :=
      (funext (splitCartanSummand_symm_params q α₂⁻¹ α₁⁻¹ β⁻¹)).symm ▸ hsum_inv
    exact not_summable_splitCartanSummand_of_sqrt_le_norm_mul hq
      (inv_ne_zero hα₂) (inv_ne_zero hα₁) (inv_ne_zero hβ) (not_lt.mp hle) hsum_inv_symm
  exact ⟨h1, h2, h3, h4⟩

/-- Concrete boundary counterexample 1: at $q = 4$, $\alpha_1 = 2$, $\alpha_2 = 1$, $\beta = 1$
($\|\alpha_1 \beta\| = 2 = \sqrt{4}$), the split Cartan series is not summable. -/
theorem not_summable_splitCartanSummand_four_two_one_one :
    ¬ Summable (splitCartanSummand 4 2 1 1) := by
  apply not_summable_splitCartanSummand_of_norm_mul_eq_sqrt (by norm_num)
    (by norm_num) one_ne_zero one_ne_zero
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete boundary counterexample 2: at $q = 4$, $\alpha_1 = \alpha_2 = 1$, $\beta = 2$
($\|\alpha_1 \beta\| = 2 = \sqrt{4}$, coalescing Satake parameters), the split Cartan series is not
summable. -/
theorem not_summable_splitCartanSummand_four_one_one_two :
    ¬ Summable (splitCartanSummand 4 1 1 2) := by
  apply not_summable_splitCartanSummand_of_norm_mul_eq_sqrt (by norm_num)
    one_ne_zero one_ne_zero (by norm_num)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end UnitaryShimura.MacdonaldBesselIntegral.SphericalCartan
