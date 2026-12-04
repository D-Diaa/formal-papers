module

public import PaperLib.NumberTheory.ModularForms.HeckeTrick
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import PaperLib.NumberTheory.ModularForms.JacobiTheta.TripleProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Quasimodular $E_2^\star$, Jacobi Theta, and Hecke-Trick Interoperability Bridge

This module develops an interoperability bridge connecting level-one weight-$2$ modular symmetry,
Ramanujan's completed Eisenstein series $E_2^\star$, Hecke's radial-damping trick for $G_2^\star$,
Dedekind's $\eta$-function, the modular discriminant $\Delta = \eta^{24}$, and Jacobi's classical
theta function $\vartheta(\tau) = \sum_{n \in \mathbb{Z}} e^{\pi i n^2 \tau}$ on the upper
half-plane $\mathbb{H}$. All proofs use only standard Lean axioms.

## Main definitions

- `rhoHalfPlane`, `halfShift`, `halfOneAddI`: elliptic point $\rho = (-1 + i\sqrt{3})/2$,
  half-shift map, and $(1 + i)/2$ in $\mathbb{H}$.
- `IsWeightTwoSL2ZInvariant`, `IsQuasimodularCompletionPair`: weight-$2$ $\mathrm{SL}_2(\mathbb{Z})$
  invariance and quasimodular completion pair predicates with closure properties and witnesses.

## Main results

- **Elliptic points and modular-symmetry vanishing**: `modularS_smul_I`,
  `eq_zero_at_I_of_slash_S_of_mod_four`, `eq_zero_at_I_of_slash_S_weight_two`,
  `eq_zero_at_rho_of_slash_ST_of_not_dvd_six`, `eq_zero_at_rho_of_slash_weight_two`,
  `e2Star_I_vanishes_modularSymmetry`, `e2Star_rhoHalfPlane`, `e2_rhoHalfPlane`,
  `g2_rhoHalfPlane`, `e2Star_halfOneAddI`, `e2_halfOneAddI`, and `g2_halfOneAddI`.
- **Quasimodular transformation and Hecke-trick bridges**: `e2_S_smul`, `g2_S_smul`, `e2_T_smul`,
  `e2Star_slash_S`, `e2Star_slash_T`, `tendsto_tsum_hecke_G2_eq_e2Star`,
  `tendsto_tsum_hecke_G2_rhoHalfPlane`, `eisensteinS_periodPair_eq_mul_e2Star`, and
  `quasiPeriod_rhoHalfPlane_one_and_coe`.
- **Dedekind $\eta$, Jacobi $\vartheta$, $\Delta$, and $E_2$ logarithmic derivatives**:
  `jacobiTheta_eq_cexp_mul_eta_sq_div_eta`, `jacobiTheta_ne_zero_of_im_pos`,
  `logDeriv_eta_eq_mul_E2`, `logDeriv_eta_eq_E2Star_add`, `logDeriv_eta_I`,
  `discriminant_eq_eta_pow_24`, `logDeriv_eta_pow_24_eq_E2`, `logDeriv_jacobiTheta_eq_E2_sub`,
  `logDeriv_jacobiTheta_I`, `logDeriv_jacobiTheta_I_eq_logDeriv_eta_I`, and
  `deriv_jacobiOddTheta_zero_ne_zero`.

## References

- E. Hecke, *Theorie der Eisensteinschen Reihen höherer Stufe und ihre Anwendung auf
  Funktionentheorie und Arithmetik*, Abh. Math. Sem. Univ. Hamburg 5 (1927), 199–224.
- D. Zagier, *Elliptic Modular Forms and Their Applications*, in *The 1-2-3 of Modular Forms*,
  Universitext, Springer (2008), 1–103.
- N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, Graduate Texts in Mathematics
  97, Springer (1993).
-/

public section

namespace PaperLib.NumberTheory.LevelOnePeriodTauInterop

open scoped Complex UpperHalfPlane ModularForm MatrixGroups
open Complex Filter ModularForm

private theorem im_I_eq_one : UpperHalfPlane.I.im = 1 := by
  simp [UpperHalfPlane.im]

/-! ### Section 1: Elliptic Points, Half-Shifts, and Modular Group Actions -/

/-- The modular inversion matrix `S = !![0, -1; 1, 0]` fixes the Gaussian point `i ∈ ℍ`. -/
theorem modularS_smul_I : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
  ext
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_I]
  simp

/-- The elliptic point of order three `ρ = (-1 + i√3) / 2` in the upper half-plane. -/
noncomputable def rhoHalfPlane : ℍ :=
  UpperHalfPlane.mk ((-1 + Complex.I * Real.sqrt 3) / 2) <| by
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have him : (((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 : ℂ)).im = Real.sqrt 3 / 2 := by simp
    rw [him]; linarith

theorem rhoHalfPlane_def :
    rhoHalfPlane = UpperHalfPlane.mk ((-1 + Complex.I * Real.sqrt 3) / 2)
      (by
        have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have him : (((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 : ℂ)).im = Real.sqrt 3 / 2 := by
          simp
        rw [him]; linarith) := by
  unfold rhoHalfPlane; rfl

@[simp]
theorem coe_rhoHalfPlane :
    (rhoHalfPlane : ℂ) = (-1 + Complex.I * Real.sqrt 3) / 2 := by
  unfold rhoHalfPlane; rfl

@[simp]
theorem re_rhoHalfPlane : rhoHalfPlane.re = -(1 / 2 : ℝ) := by
  rw [UpperHalfPlane.re, coe_rhoHalfPlane]
  simp [div_eq_mul_inv]

@[simp]
theorem im_rhoHalfPlane : rhoHalfPlane.im = Real.sqrt 3 / 2 := by
  rw [UpperHalfPlane.im, coe_rhoHalfPlane]
  simp

/-- The elliptic point `ρ = (-1 + i√3) / 2` satisfies the cyclotomic relation `ρ² + ρ + 1 = 0`. -/
theorem rhoHalfPlane_sq_add_add_one :
    (rhoHalfPlane : ℂ) ^ 2 + (rhoHalfPlane : ℂ) + 1 = 0 := by
  rw [coe_rhoHalfPlane]
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ring_nf; rw [Complex.I_sq, hsq]; ring

/-- The element `S * T ∈ SL(2, ℤ)` fixes the elliptic point `ρ = (-1 + i√3) / 2`. -/
theorem modularST_smul_rhoHalfPlane :
    (ModularGroup.S * ModularGroup.T) • rhoHalfPlane = rhoHalfPlane := by
  rw [mul_smul]
  ext
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, UpperHalfPlane.modular_T_smul,
    UpperHalfPlane.coe_vadd, coe_rhoHalfPlane]
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply inv_eq_of_mul_eq_one_right
  push_cast
  ring_nf
  rw [Complex.I_sq, hsq]
  ring

/-- The automorphy factor `denom (S * T) ρ` equals the primitive sixth root of unity
`(1 + i√3) / 2`. -/
theorem denom_modularST_rhoHalfPlane :
    UpperHalfPlane.denom (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) rhoHalfPlane =
      (1 + Complex.I * Real.sqrt 3) / 2 := by
  rw [ModularGroup.denom_apply]
  have h10 : ((ModularGroup.S * ModularGroup.T : SL(2, ℤ)) 1 0 : ℤ) = 1 := by decide
  have h11 : ((ModularGroup.S * ModularGroup.T : SL(2, ℤ)) 1 1 : ℤ) = 1 := by decide
  rw [h10, h11, coe_rhoHalfPlane]
  push_cast; ring

/-- The sixth power of `denom (S * T) ρ` is `1`. -/
theorem denom_modularST_rhoHalfPlane_pow_six :
    UpperHalfPlane.denom (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) rhoHalfPlane ^ 6 = 1 := by
  rw [denom_modularST_rhoHalfPlane]
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hcu : (((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 : ℂ)) ^ 3 = -1 := by
    ring_nf
    rw [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring,
      show ((Real.sqrt 3 : ℂ)) ^ 3 = 3 * (Real.sqrt 3 : ℂ) by rw [pow_succ, hsq], hsq]
    ring
  rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, hcu]
  norm_num

/-- The affine upper-half-plane half-shift `τ ↦ (τ + 1) / 2`. -/
noncomputable def halfShift (τ : ℍ) : ℍ :=
  UpperHalfPlane.mk (((τ : ℂ) + 1) / 2) <| by
    have him : ((((τ : ℂ) + 1) / 2 : ℂ)).im = τ.im / 2 := by simp
    rw [him]; exact half_pos τ.im_pos

theorem halfShift_def :
    halfShift = fun τ : ℍ ↦ UpperHalfPlane.mk (((τ : ℂ) + 1) / 2)
      (by
        have him : ((((τ : ℂ) + 1) / 2 : ℂ)).im = τ.im / 2 := by simp
        rw [him]; exact half_pos τ.im_pos) := by
  unfold halfShift; rfl

@[simp]
theorem coe_halfShift (τ : ℍ) : (halfShift τ : ℂ) = ((τ : ℂ) + 1) / 2 := by
  unfold halfShift; rfl

@[simp]
theorem re_halfShift (τ : ℍ) : (halfShift τ).re = (τ.re + 1) / 2 := by
  rw [UpperHalfPlane.re, coe_halfShift]; simp

@[simp]
theorem im_halfShift (τ : ℍ) : (halfShift τ).im = τ.im / 2 := by
  rw [UpperHalfPlane.im, coe_halfShift]; simp

/-- The half-shifted Gaussian point `(1 + i) / 2` in the upper half-plane. -/
noncomputable def halfOneAddI : ℍ :=
  UpperHalfPlane.mk ((1 + Complex.I) / 2) <| by
    have him : (((1 + Complex.I) / 2 : ℂ)).im = 1 / 2 := by simp
    rw [him]; norm_num

theorem halfOneAddI_def :
    halfOneAddI = UpperHalfPlane.mk ((1 + Complex.I) / 2)
      (by
        have him : (((1 + Complex.I) / 2 : ℂ)).im = 1 / 2 := by simp
        rw [him]; norm_num) := by
  unfold halfOneAddI; rfl

@[simp]
theorem coe_halfOneAddI : (halfOneAddI : ℂ) = (1 + Complex.I) / 2 := by
  unfold halfOneAddI; rfl

@[simp]
theorem re_halfOneAddI : halfOneAddI.re = 1 / 2 := by
  rw [UpperHalfPlane.re, coe_halfOneAddI]; simp

@[simp]
theorem im_halfOneAddI : halfOneAddI.im = 1 / 2 := by
  rw [UpperHalfPlane.im, coe_halfOneAddI]; simp

/-- Applying `halfShift` to the Gaussian point `i` yields `(1 + i) / 2`. -/
@[simp]
theorem halfShift_I : halfShift UpperHalfPlane.I = halfOneAddI := by
  ext; simp [add_comm]

/-- Modular inversion maps `(1 + i) / 2` to `-1 + i`. -/
theorem modularS_smul_halfOneAddI :
    ((ModularGroup.S • halfOneAddI : ℍ) : ℂ) = -1 + Complex.I := by
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, coe_halfOneAddI]
  apply inv_eq_of_mul_eq_one_right
  ring_nf; rw [Complex.I_sq]; ring

/-- The modular transformation `T * S ∈ SL(2, ℤ)` sends `(1 + i) / 2` to `i`. -/
theorem modularTS_smul_halfOneAddI :
    (ModularGroup.T * ModularGroup.S) • halfOneAddI = UpperHalfPlane.I := by
  rw [mul_smul]
  ext
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, modularS_smul_halfOneAddI,
    UpperHalfPlane.coe_I]
  push_cast; ring

/-! ### Section 2: Modular-Symmetry Fixed-Point Vanishing and CM Evaluations -/

private theorem zpow_I_neg_eq_neg_one_of_mod_four {k : ℤ} (hk : k % 4 = 2) :
    Complex.I ^ (-k) = -1 := by
  have hk_eq : k = 4 * (k / 4) + 2 := by omega
  rw [hk_eq]
  have hneg : -(4 * (k / 4) + 2 : ℤ) = (4 : ℤ) * (-(k / 4)) + (-2 : ℤ) := by ring
  rw [hneg, zpow_add₀ Complex.I_ne_zero, zpow_mul]
  have hI4 : (Complex.I : ℂ) ^ (4 : ℤ) = 1 := by exact_mod_cast Complex.I_pow_four
  have hIneg2 : (Complex.I : ℂ) ^ (-2 : ℤ) = -1 := by
    rw [zpow_neg, show (Complex.I : ℂ) ^ (2 : ℤ) = -1 by exact_mod_cast Complex.I_sq]
    norm_num
  rw [hI4, one_zpow, one_mul, hIneg2]

/-- Any function on `ℍ` invariant under the weight-`k` slash action of `S` with `k ≡ 2 (mod 4)`
must vanish at the Gaussian fixed point `i`. -/
theorem eq_zero_at_I_of_slash_S_of_mod_four {k : ℤ} {F : ℍ → ℂ} (hk : k % 4 = 2)
    (hS : F ∣[k] ModularGroup.S = F) : F UpperHalfPlane.I = 0 := by
  have hval := congrFun hS UpperHalfPlane.I
  rw [ModularForm.SL_slash_apply, modularS_smul_I, ModularGroup.denom_S,
    UpperHalfPlane.coe_I, zpow_I_neg_eq_neg_one_of_mod_four hk] at hval
  linear_combination -(1 / 2 : ℂ) * hval

/-- Any weight-`2` `S`-invariant function on `ℍ` vanishes at `i`. -/
theorem eq_zero_at_I_of_slash_S_weight_two {F : ℍ → ℂ}
    (hS : F ∣[(2 : ℤ)] ModularGroup.S = F) : F UpperHalfPlane.I = 0 :=
  eq_zero_at_I_of_slash_S_of_mod_four (by decide) hS

private theorem zetaSix_pow_ne_one_of_lt_six {r : ℕ} (hr0 : 0 < r) (hr6 : r < 6) :
    (((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 : ℂ)) ^ r ≠ 1 := by
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h2 : (((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 : ℂ)) ^ 2 =
      (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by
    ring_nf; rw [Complex.I_sq, hsq]; ring
  have h3 : (((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 : ℂ)) ^ 3 = -1 := by
    rw [pow_succ, h2]; ring_nf; rw [Complex.I_sq, hsq]; ring
  have h4 : (((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 : ℂ)) ^ 4 =
      (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by
    rw [pow_succ, h3]; ring
  have h5 : (((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 : ℂ)) ^ 5 =
      (1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by
    rw [pow_succ, h4]; ring_nf; rw [Complex.I_sq, hsq]; ring
  interval_cases r
  · intro h; have him := congrArg Complex.im h; simp at him
  · rw [h2]; intro h; have him := congrArg Complex.im h; simp at him
  · rw [h3]; norm_num
  · rw [h4]; intro h; have him := congrArg Complex.im h; simp at him
  · rw [h5]; intro h; have him := congrArg Complex.im h; simp at him

private theorem denom_modularST_rhoHalfPlane_zpow_neg_ne_one {k : ℤ} (hk : ¬ (6 : ℤ) ∣ k) :
    UpperHalfPlane.denom (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) rhoHalfPlane ^ (-k) ≠ 1 := by
  set ζ : ℂ := UpperHalfPlane.denom (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) rhoHalfPlane
  have hζ_ne : ζ ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) rhoHalfPlane
  have hζ6 : ζ ^ (6 : ℤ) = 1 := by exact_mod_cast denom_modularST_rhoHalfPlane_pow_six
  have hrem_pos : 0 < (-k) % 6 := by
    have h0 : 0 ≤ (-k) % 6 := Int.emod_nonneg (-k) (by norm_num)
    have hne : (-k) % 6 ≠ 0 := fun h0' ↦ hk (dvd_neg.mp (Int.dvd_of_emod_eq_zero h0'))
    omega
  have hrem_lt : (-k) % 6 < 6 := Int.emod_lt_of_pos (-k) (by norm_num)
  have hdecomp : -k = 6 * ((-k) / 6) + (-k) % 6 := by omega
  rw [hdecomp, zpow_add₀ hζ_ne, zpow_mul, hζ6, one_zpow, one_mul]
  lift (-k) % 6 to ℕ using (by omega) with r hr
  rw [zpow_natCast]
  have hr0 : 0 < r := by omega
  have hr6 : r < 6 := by omega
  rw [show ζ = (1 + Complex.I * Real.sqrt 3) / 2 from denom_modularST_rhoHalfPlane]
  exact zetaSix_pow_ne_one_of_lt_six hr0 hr6

/-- Any function on `ℍ` invariant under the weight-`k` slash action of `S * T` with `6 ∤ k`
vanishes at the elliptic point `ρ = (-1 + i√3) / 2`. -/
theorem eq_zero_at_rho_of_slash_ST_of_not_dvd_six {k : ℤ} {F : ℍ → ℂ} (hk : ¬ (6 : ℤ) ∣ k)
    (hST : F ∣[k] (ModularGroup.S * ModularGroup.T) = F) : F rhoHalfPlane = 0 := by
  have hval := congrFun hST rhoHalfPlane
  rw [ModularForm.SL_slash_apply, modularST_smul_rhoHalfPlane] at hval
  have hmul :
      F rhoHalfPlane *
        (UpperHalfPlane.denom (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) rhoHalfPlane ^ (-k) -
          1) = 0 := by
    linear_combination hval
  have hne :
      UpperHalfPlane.denom (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) rhoHalfPlane ^ (-k) - 1 ≠
        0 :=
    sub_ne_zero.mpr (denom_modularST_rhoHalfPlane_zpow_neg_ne_one hk)
  exact (mul_eq_zero.mp hmul).resolve_right hne

/-- Any weight-`2` `(S * T)`-invariant function on `ℍ` vanishes at `ρ = (-1 + i√3) / 2`. -/
theorem eq_zero_at_rho_of_slash_weight_two {F : ℍ → ℂ}
    (hST : F ∣[(2 : ℤ)] (ModularGroup.S * ModularGroup.T) = F) : F rhoHalfPlane = 0 :=
  eq_zero_at_rho_of_slash_ST_of_not_dvd_six (by decide) hST

/-- Any `(T * S)`-invariant function vanishing at `i` also vanishes at `(1 + i) / 2`. -/
theorem eq_zero_at_halfOneAddI_of_slash_TS_of_apply_I {k : ℤ} {F : ℍ → ℂ}
    (hTS : F ∣[k] (ModularGroup.T * ModularGroup.S) = F)
    (hI : F UpperHalfPlane.I = 0) : F halfOneAddI = 0 := by
  have hval := congrFun hTS halfOneAddI
  rw [ModularForm.SL_slash_apply, modularTS_smul_halfOneAddI, hI, zero_mul] at hval
  exact hval.symm

/-- Gaussian fixed-point vanishing and quasimodular evaluation derived directly from level-one
weight-`2` modular symmetry of `E₂*` under `S`: `E₂*(i) = 0`, `E₂(i) = 3 / π`, and `G₂(i) = π`. -/
theorem e2Star_I_vanishes_modularSymmetry :
    ModularForm.E2Star UpperHalfPlane.I = 0 ∧
      EisensteinSeries.E2 UpperHalfPlane.I = 3 / Real.pi ∧
      EisensteinSeries.G2 UpperHalfPlane.I = Real.pi := by
  have hE2Star : ModularForm.E2Star UpperHalfPlane.I = 0 :=
    eq_zero_at_I_of_slash_S_weight_two (ModularForm.E2Star_slash_SL ModularGroup.S)
  have hE2 : EisensteinSeries.E2 UpperHalfPlane.I = 3 / Real.pi := by
    have h := ModularForm.E2Star_apply UpperHalfPlane.I
    rw [hE2Star, im_I_eq_one] at h
    push_cast at h; linear_combination -h
  have hG2 : EisensteinSeries.G2 UpperHalfPlane.I = Real.pi := by
    have h := EisensteinSeries.G2_sub_pi_div_im_eq_mul_E2Star UpperHalfPlane.I
    rw [hE2Star, im_I_eq_one] at h
    push_cast at h; linear_combination h
  exact ⟨hE2Star, hE2, hG2⟩

/-- Ramanujan's completed weight-`2` Eisenstein series vanishes at the elliptic point
`ρ = (-1 + i√3) / 2`. -/
theorem e2Star_rhoHalfPlane : ModularForm.E2Star rhoHalfPlane = 0 :=
  eq_zero_at_rho_of_slash_weight_two
    (ModularForm.E2Star_slash_SL (ModularGroup.S * ModularGroup.T))

/-- Exact CM evaluation of the normalized weight-`2` Eisenstein series at `ρ = (-1 + i√3) / 2`:
`E₂(ρ) = 2√3 / π`. -/
theorem e2_rhoHalfPlane :
    EisensteinSeries.E2 rhoHalfPlane = 2 * Real.sqrt 3 / Real.pi := by
  have h := ModularForm.E2Star_apply rhoHalfPlane
  rw [e2Star_rhoHalfPlane, im_rhoHalfPlane] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hE2 : EisensteinSeries.E2 rhoHalfPlane =
      (3 / (Real.pi : ℂ)) * (((Real.sqrt 3 / 2 : ℝ) : ℂ))⁻¹ := by
    linear_combination -h
  rw [hE2]; push_cast; field_simp [hpi, hsqrt]; ring_nf; rw [hsq]

/-- Exact CM evaluation of the unnormalized weight-`2` Eisenstein series at `ρ = (-1 + i√3) / 2`:
`G₂(ρ) = 2π / √3`. -/
theorem g2_rhoHalfPlane :
    EisensteinSeries.G2 rhoHalfPlane = 2 * Real.pi / Real.sqrt 3 := by
  have h := EisensteinSeries.G2_sub_pi_div_im_eq_mul_E2Star rhoHalfPlane
  rw [e2Star_rhoHalfPlane, mul_zero, im_rhoHalfPlane] at h
  have hG2 : EisensteinSeries.G2 rhoHalfPlane = (Real.pi : ℂ) / ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    linear_combination h
  rw [hG2]; push_cast
  have hsqrt : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  field_simp [hsqrt]

/-- `E₂*` vanishes at the `SL(2, ℤ)`-translate `(1 + i) / 2` of `i`. -/
theorem e2Star_halfOneAddI : ModularForm.E2Star halfOneAddI = 0 :=
  eq_zero_at_halfOneAddI_of_slash_TS_of_apply_I
    (ModularForm.E2Star_slash_SL (ModularGroup.T * ModularGroup.S))
    e2Star_I_vanishes_modularSymmetry.1

/-- Exact CM evaluation of `E₂` at `(1 + i) / 2`: `E₂((1 + i) / 2) = 6 / π`. -/
theorem e2_halfOneAddI : EisensteinSeries.E2 halfOneAddI = 6 / Real.pi := by
  have h := ModularForm.E2Star_apply halfOneAddI
  rw [e2Star_halfOneAddI, im_halfOneAddI] at h
  have hE2 : EisensteinSeries.E2 halfOneAddI =
      (3 / (Real.pi : ℂ)) * (((1 / 2 : ℝ) : ℂ))⁻¹ := by
    linear_combination -h
  rw [hE2]; push_cast; ring

/-- Exact CM evaluation of `G₂` at `(1 + i) / 2`: `G₂((1 + i) / 2) = 2π`. -/
theorem g2_halfOneAddI : EisensteinSeries.G2 halfOneAddI = 2 * Real.pi := by
  have h := EisensteinSeries.G2_sub_pi_div_im_eq_mul_E2Star halfOneAddI
  rw [e2Star_halfOneAddI, mul_zero, im_halfOneAddI] at h
  have hG2 : EisensteinSeries.G2 halfOneAddI = (Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ) := by
    linear_combination h
  rw [hG2]; push_cast; ring

/-! ### Section 3: Quasimodular Anomaly Laws and Hecke-Trick Bridges -/

/-- `E₂*` is invariant under the weight-`2` slash action of `S`. -/
theorem e2Star_slash_S :
    ModularForm.E2Star ∣[(2 : ℤ)] ModularGroup.S = ModularForm.E2Star :=
  ModularForm.E2Star_slash_SL ModularGroup.S

/-- `E₂*` is invariant under the weight-`2` slash action of `T`. -/
theorem e2Star_slash_T :
    ModularForm.E2Star ∣[(2 : ℤ)] ModularGroup.T = ModularForm.E2Star :=
  ModularForm.E2Star_slash_SL ModularGroup.T

/-- `E₂*` is `1`-periodic: `E₂*(T • τ) = E₂*(τ)`. -/
theorem e2Star_T_smul (τ : ℍ) :
    ModularForm.E2Star (ModularGroup.T • τ) = ModularForm.E2Star τ := by
  have h := congrFun e2Star_slash_T τ
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_apply] at h
  have h10 : ((ModularGroup.T : SL(2, ℤ)) 1 0 : ℤ) = 0 := by decide
  have h11 : ((ModularGroup.T : SL(2, ℤ)) 1 1 : ℤ) = 1 := by decide
  rw [h10, h11] at h; simpa using h

/-- `E₂` is `1`-periodic: `E₂(T • τ) = E₂(τ)`. -/
theorem e2_T_smul (τ : ℍ) :
    EisensteinSeries.E2 (ModularGroup.T • τ) = EisensteinSeries.E2 τ :=
  EisensteinSeries.E2_T_smul τ

/-- `G₂` is `1`-periodic: `G₂(T • τ) = G₂(τ)`. -/
theorem g2_T_smul (τ : ℍ) :
    EisensteinSeries.G2 (ModularGroup.T • τ) = EisensteinSeries.G2 τ := by
  have h := congrFun EisensteinSeries.G2_T_transform τ
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_apply] at h
  have h10 : ((ModularGroup.T : SL(2, ℤ)) 1 0 : ℤ) = 0 := by decide
  have h11 : ((ModularGroup.T : SL(2, ℤ)) 1 1 : ℤ) = 1 := by decide
  rw [h10, h11] at h; simpa using h

/-- Normalization identity `G₂(τ) = (π² / 3) * E₂(τ)` on the upper half-plane. -/
theorem g2_eq_pi_sq_div_three_mul_e2 (τ : ℍ) :
    EisensteinSeries.G2 τ = ((Real.pi : ℂ) ^ 2 / 3) * EisensteinSeries.E2 τ := by
  have h := EisensteinSeries.G2_sub_pi_div_im_eq_mul_E2Star τ
  rw [ModularForm.E2Star_apply] at h
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcancel :
      ((Real.pi : ℂ) ^ 2 / 3) * ((3 / (Real.pi : ℂ)) * ((τ.im : ℂ))⁻¹) =
        (Real.pi : ℂ) / (τ.im : ℂ) := by
    field_simp [hpi, him]
  linear_combination h - hcancel

/-- Explicit quasimodular `S`-transformation law for `G₂`:
`G₂(S • τ) = τ² G₂(τ) - 2π i τ`. -/
theorem g2_S_smul (τ : ℍ) :
    EisensteinSeries.G2 (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * EisensteinSeries.G2 τ - 2 * Real.pi * Complex.I * (τ : ℂ) := by
  have h := EisensteinSeries.G2_S_transform τ
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hmul := congrArg (fun z : ℂ ↦ (τ : ℂ) ^ 2 * z) h
  field_simp [hτ] at hmul
  linear_combination -hmul

/-- Explicit quasimodular `S`-transformation law for `E₂`:
`E₂(S • τ) = τ² E₂(τ) + 6τ / (π i)`. -/
theorem e2_S_smul (τ : ℍ) :
    EisensteinSeries.E2 (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * EisensteinSeries.E2 τ + 6 * (τ : ℂ) / (Real.pi * Complex.I) := by
  have h := congrFun (EisensteinSeries.E2_slash_action ModularGroup.S) τ
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, EisensteinSeries.D2_S, riemannZeta_two] at h
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul := congrArg (fun z : ℂ ↦ (τ : ℂ) ^ 2 * z) h
  have hzpow : (τ : ℂ) ^ 2 * ((τ : ℂ) ^ (-2 : ℤ)) = 1 := by
    rw [zpow_neg, show (τ : ℂ) ^ (2 : ℤ) = (τ : ℂ) ^ 2 by norm_cast]
    exact mul_inv_cancel₀ (pow_ne_zero 2 hτ)
  have hlhs : (τ : ℂ) ^ 2 * (EisensteinSeries.E2 (ModularGroup.S • τ) * (τ : ℂ) ^ (-2 : ℤ)) =
      EisensteinSeries.E2 (ModularGroup.S • τ) := by
    calc
      (τ : ℂ) ^ 2 * (EisensteinSeries.E2 (ModularGroup.S • τ) * (τ : ℂ) ^ (-2 : ℤ)) =
          EisensteinSeries.E2 (ModularGroup.S • τ) * ((τ : ℂ) ^ 2 * (τ : ℂ) ^ (-2 : ℤ)) := by ring
      _ = EisensteinSeries.E2 (ModularGroup.S • τ) := by rw [hzpow, mul_one]
  rw [hlhs] at hmul
  rw [hmul]
  field_simp [hτ, hpi, Complex.I_ne_zero]
  ring_nf; rw [Complex.I_sq]; ring

/-- Hecke-trick radial-damping limit expressed directly in terms of `E₂*`:
as `s → 0⁺`, the damped lattice series converges to `(π² / 3) * E₂*(τ)`. -/
theorem tendsto_tsum_hecke_G2_eq_e2Star (τ : ℍ) :
    Tendsto
      (fun s : ℝ ↦
        ∑' v : {v : Fin 2 → ℤ // v ≠ 0},
          (((v.1 0 : ℂ) * (τ : ℂ) + v.1 1) ^ 2 *
            ((‖(v.1 0 : ℂ) * (τ : ℂ) + v.1 1‖ ^ s : ℝ) : ℂ))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((Real.pi : ℂ) ^ 2 / 3) * ModularForm.E2Star τ)) := by
  simpa only [EisensteinSeries.G2_sub_pi_div_im_eq_mul_E2Star τ] using
    EisensteinSeries.tendsto_tsum_hecke_G2 τ

/-- At the hexagonal lattice `ρ = (-1 + i√3) / 2`, the Hecke-damped weight-`2` lattice series
converges to `0` as `s → 0⁺`. -/
theorem tendsto_tsum_hecke_G2_rhoHalfPlane :
    Tendsto
      (fun s : ℝ ↦
        ∑' v : {v : Fin 2 → ℤ // v ≠ 0},
          (((v.1 0 : ℂ) * (rhoHalfPlane : ℂ) + v.1 1) ^ 2 *
            ((‖(v.1 0 : ℂ) * (rhoHalfPlane : ℂ) + v.1 1‖ ^ s : ℝ) : ℂ))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  simpa only [e2Star_rhoHalfPlane, mul_zero] using
    tendsto_tsum_hecke_G2_eq_e2Star rhoHalfPlane

/-- At the half-shifted Gaussian point `(1 + i) / 2`, the Hecke-damped weight-`2` lattice series
converges to `0` as `s → 0⁺`. -/
theorem tendsto_tsum_hecke_G2_halfOneAddI :
    Tendsto
      (fun s : ℝ ↦
        ∑' v : {v : Fin 2 → ℤ // v ≠ 0},
          (((v.1 0 : ℂ) * (halfOneAddI : ℂ) + v.1 1) ^ 2 *
            ((‖(v.1 0 : ℂ) * (halfOneAddI : ℂ) + v.1 1‖ ^ s : ℝ) : ℂ))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  simpa only [e2Star_halfOneAddI, mul_zero] using
    tendsto_tsum_hecke_G2_eq_e2Star halfOneAddI

/-- The Weierstrass lattice invariant `eisensteinS` of `τ.periodPair` equals
`(π² / 3) * E₂*(τ)`. -/
theorem eisensteinS_periodPair_eq_mul_e2Star (τ : ℍ) :
    τ.periodPair.eisensteinS = ((Real.pi : ℂ) ^ 2 / 3) * ModularForm.E2Star τ := by
  rw [UpperHalfPlane.eisensteinS_periodPair, EisensteinSeries.G2_sub_pi_div_im_eq_mul_E2Star]

/-- The non-holomorphic Weierstrass invariant `eisensteinS` vanishes at both CM elliptic points
`i` and `ρ = (-1 + i√3) / 2`. -/
theorem eisensteinS_periodPair_I_and_rho :
    UpperHalfPlane.I.periodPair.eisensteinS = 0 ∧
      rhoHalfPlane.periodPair.eisensteinS = 0 := by
  rw [eisensteinS_periodPair_eq_mul_e2Star, eisensteinS_periodPair_eq_mul_e2Star,
    e2Star_I_vanishes_modularSymmetry.1, e2Star_rhoHalfPlane]
  simp

/-- Combined Gaussian lattice quasi-period and Hecke-invariant bridge at `τ = i`. -/
theorem quasiPeriod_I_hecke_eval :
    UpperHalfPlane.I.periodPair.quasiPeriod ⟨1, UpperHalfPlane.I.one_mem_lattice_periodPair⟩ =
        Real.pi ∧
      UpperHalfPlane.I.periodPair.quasiPeriod
          ⟨Complex.I, UpperHalfPlane.I.coe_mem_lattice_periodPair⟩ = -Real.pi * Complex.I ∧
      UpperHalfPlane.I.periodPair.eisensteinS = 0 :=
  ⟨UpperHalfPlane.quasiPeriod_I_one_and_coe.1,
    UpperHalfPlane.quasiPeriod_I_one_and_coe.2,
    eisensteinS_periodPair_I_and_rho.1⟩

/-- Exact Weierstrass quasi-periods at the hexagonal CM point `ρ = (-1 + i√3) / 2`. -/
theorem quasiPeriod_rhoHalfPlane_one_and_coe :
    rhoHalfPlane.periodPair.quasiPeriod ⟨1, rhoHalfPlane.one_mem_lattice_periodPair⟩ =
        2 * Real.pi / Real.sqrt 3 ∧
      rhoHalfPlane.periodPair.quasiPeriod
          ⟨rhoHalfPlane, rhoHalfPlane.coe_mem_lattice_periodPair⟩ =
        (2 * Real.pi / Real.sqrt 3) * (rhoHalfPlane : ℂ) - 2 * Real.pi * Complex.I := by
  constructor
  · rw [UpperHalfPlane.quasiPeriod_one_eq_G2, g2_rhoHalfPlane]
  · rw [UpperHalfPlane.quasiPeriod_coe_eq_G2_mul_sub, g2_rhoHalfPlane]

/-! ### Section 4: Dedekind $\eta$, Jacobi $\vartheta$, Discriminant $\Delta$, and $E_2$ Bridges -/

private theorem norm_cexp_pi_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (Real.pi * Complex.I * τ)‖ < 1 := by
  rw [Complex.norm_exp]
  have hre : (Real.pi * Complex.I * τ).re = -Real.pi * τ.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])

private theorem norm_cexp_two_pi_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ < 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * τ).re = -(2 * Real.pi * τ.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])

private theorem jacobiTheta_eq_cexp_mul_eta_sq_div_eta_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta τ =
      Complex.exp (-(Real.pi * Complex.I / 12)) * ModularForm.eta ((τ + 1) / 2) ^ 2 /
        ModularForm.eta τ := by
  have hq1 : ‖Complex.exp (Real.pi * Complex.I * τ)‖ < 1 := norm_cexp_pi_I_mul_lt_one hτ
  have hq2 : ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ < 1 := norm_cexp_two_pi_I_mul_lt_one hτ
  have hm1 : Multipliable (fun n : ℕ ↦ 1 - Complex.exp (2 * Real.pi * Complex.I * τ) ^ (n + 1)) :=
    ModularForm.multipliable_one_sub_pow hq2
  have hm2 : Multipliable (fun n : ℕ ↦ 1 + Complex.exp (Real.pi * Complex.I * τ) ^ (2 * n + 1)) :=
    TauCeti.multipliable_one_add_pow_odd hq1
  have hm2_sq :
      Multipliable (fun n : ℕ ↦ (1 + Complex.exp (Real.pi * Complex.I * τ) ^ (2 * n + 1)) ^ 2) := by
    simpa only [sq] using hm2.mul hm2
  have htheta :
      jacobiTheta τ =
        (∏' m : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * τ) ^ (m + 1))) *
          (∏' m : ℕ, (1 + Complex.exp (Real.pi * Complex.I * τ) ^ (2 * m + 1))) ^ 2 := by
    rw [Complex.jacobiTheta_eq_tprod hτ, hm1.tprod_mul hm2_sq, hm2.tprod_pow 2]
  have heta_half := TauCeti.ModularForm.eta_add_one_div_two hτ
  have heta := TauCeti.ModularForm.eta_eq_exp_mul_tprod τ
  have heta_ne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  rw [htheta, heta_half]
  have hmul_cancel :
      Complex.exp (-(Real.pi * Complex.I / 12)) *
          (Complex.exp (Real.pi * Complex.I / 24) *
            Complex.exp (-(Real.pi * Complex.I * τ / 24)) * ModularForm.eta τ *
            ∏' n : ℕ, (1 + Complex.exp (Real.pi * Complex.I * τ) ^ (2 * n + 1))) ^ 2 /
          ModularForm.eta τ =
        (Complex.exp (-(Real.pi * Complex.I / 12)) *
          Complex.exp (Real.pi * Complex.I / 24) ^ 2) *
        (Complex.exp (-(Real.pi * Complex.I * τ / 24)) ^ 2 * ModularForm.eta τ) *
        (∏' n : ℕ, (1 + Complex.exp (Real.pi * Complex.I * τ) ^ (2 * n + 1))) ^ 2 := by
    field_simp [heta_ne]
  rw [hmul_cancel, heta]
  have hexp1 :
      Complex.exp (-(Real.pi * Complex.I / 12)) *
        Complex.exp (Real.pi * Complex.I / 24) ^ 2 = 1 := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2; ring
  have hexp2 :
      Complex.exp (-(Real.pi * Complex.I * τ / 24)) ^ 2 *
        Complex.exp (2 * Real.pi * Complex.I * τ / 24) = 1 := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2; ring
  rw [hexp1, one_mul, ← mul_assoc, hexp2, one_mul]

/-- Exact Dedekind-`η` product identity for Jacobi's one-variable theta function on `ℍ`:
`ϑ(τ) = e^{-π i / 12} η((τ + 1) / 2)² / η(τ)`. -/
theorem jacobiTheta_eq_cexp_mul_eta_sq_div_eta (τ : ℍ) :
    jacobiTheta (τ : ℂ) =
      Complex.exp (-(Real.pi * Complex.I / 12)) * ModularForm.eta (halfShift τ : ℂ) ^ 2 /
        ModularForm.eta (τ : ℂ) :=
  jacobiTheta_eq_cexp_mul_eta_sq_div_eta_of_im_pos τ.im_pos

/-- Jacobi's one-variable theta function has no zeros on the upper half-plane. -/
theorem jacobiTheta_ne_zero_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) : jacobiTheta τ ≠ 0 := by
  rw [jacobiTheta_eq_cexp_mul_eta_sq_div_eta_of_im_pos hτ]
  have hhalf : 0 < ((τ + 1) / 2 : ℂ).im := by
    have him : (((τ + 1) / 2 : ℂ)).im = τ.im / 2 := by simp
    rw [him]; exact half_pos hτ
  exact div_ne_zero
    (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero 2 (ModularForm.eta_ne_zero hhalf)))
    (ModularForm.eta_ne_zero hτ)

/-- Zero-freeness of `jacobiTheta` on `UpperHalfPlane`. -/
theorem jacobiTheta_ne_zero (τ : ℍ) : jacobiTheta (τ : ℂ) ≠ 0 :=
  jacobiTheta_ne_zero_of_im_pos τ.im_pos

/-- Evaluation of the `η`-ratio identity for `ϑ` at the Gaussian point `τ = i`. -/
theorem jacobiTheta_I_eq_eta_ratio :
    jacobiTheta (UpperHalfPlane.I : ℂ) =
      Complex.exp (-(Real.pi * Complex.I / 12)) * ModularForm.eta (halfOneAddI : ℂ) ^ 2 /
        ModularForm.eta (UpperHalfPlane.I : ℂ) := by
  simpa only [halfShift_I] using jacobiTheta_eq_cexp_mul_eta_sq_div_eta UpperHalfPlane.I

/-- As `Im τ → +∞`, the shifted `η`-quotient `e^{-π i / 12} η((τ + 1) / 2)² / η(τ)` tends
to `1`. -/
theorem tendsto_eta_sq_halfShift_div_eta_atImInfty :
    Tendsto
      (fun τ : ℂ ↦
        Complex.exp (-(Real.pi * Complex.I / 12)) * ModularForm.eta ((τ + 1) / 2) ^ 2 /
          ModularForm.eta τ)
      (comap Complex.im atTop) (nhds 1) := by
  have hev :
      jacobiTheta =ᶠ[comap Complex.im atTop]
        fun τ : ℂ ↦
          Complex.exp (-(Real.pi * Complex.I / 12)) * ModularForm.eta ((τ + 1) / 2) ^ 2 /
            ModularForm.eta τ := by
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with τ hτ
    exact jacobiTheta_eq_cexp_mul_eta_sq_div_eta_of_im_pos hτ
  exact TauCeti.tendsto_jacobiTheta_comap_im_atTop.congr' hev

/-- Imaginary-axis scaling of the shifted `η`-quotient inherited from `ϑ(iy) = ϑ(i / y) / √y`. -/
theorem eta_sq_halfShift_div_eta_I_mul {y : ℝ} (hy : 0 < y) :
    Complex.exp (-(Real.pi * Complex.I / 12)) *
        ModularForm.eta (((Complex.I * y : ℂ) + 1) / 2) ^ 2 /
        ModularForm.eta (Complex.I * y) =
      (Complex.exp (-(Real.pi * Complex.I / 12)) *
        ModularForm.eta (((Complex.I / y : ℂ) + 1) / 2) ^ 2 /
        ModularForm.eta (Complex.I / y)) / Real.sqrt y := by
  have h1 : 0 < (Complex.I * (y : ℂ)).im := by simp [hy]
  have h2 : 0 < (Complex.I / (y : ℂ)).im := by
    have : (Complex.I / (y : ℂ)).im = 1 / y := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv]; simp
    rw [this]; exact one_div_pos.mpr hy
  rw [← jacobiTheta_eq_cexp_mul_eta_sq_div_eta_of_im_pos h1,
    ← jacobiTheta_eq_cexp_mul_eta_sq_div_eta_of_im_pos h2]
  exact TauCeti.jacobiTheta_I_mul

/-- Logarithmic derivative of Dedekind's `η`-function in terms of `E₂`:
`(log η)'(τ) = (π i / 12) E₂(τ)`. -/
theorem logDeriv_eta_eq_mul_E2 (τ : ℍ) :
    logDeriv ModularForm.eta (τ : ℂ) = (Real.pi * Complex.I / 12) * EisensteinSeries.E2 τ :=
  ModularForm.logDeriv_eta_eq_E2 τ

/-- Decomposition of `(log η)'(τ)` into the modular `E₂*` part plus the non-holomorphic
anomaly `i / (4 Im τ)`. -/
theorem logDeriv_eta_eq_E2Star_add (τ : ℍ) :
    logDeriv ModularForm.eta (τ : ℂ) =
      (Real.pi * Complex.I / 12) * ModularForm.E2Star τ + Complex.I / (4 * (τ.im : ℂ)) := by
  rw [logDeriv_eta_eq_mul_E2, ModularForm.E2Star_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  field_simp [hpi, him]; ring

/-- Exact Gaussian CM value of the logarithmic derivative of Dedekind's `η`:
`(log η)'(i) = i / 4`. -/
theorem logDeriv_eta_I :
    logDeriv ModularForm.eta (UpperHalfPlane.I : ℂ) = Complex.I / 4 := by
  rw [logDeriv_eta_eq_E2Star_add, e2Star_I_vanishes_modularSymmetry.1, im_I_eq_one]
  push_cast; ring

/-- Exact hexagonal CM value of the logarithmic derivative of Dedekind's `η`:
`(log η)'(ρ) = i / (2√3)`. -/
theorem logDeriv_eta_rhoHalfPlane :
    logDeriv ModularForm.eta (rhoHalfPlane : ℂ) = Complex.I / (2 * Real.sqrt 3) := by
  rw [logDeriv_eta_eq_E2Star_add, e2Star_rhoHalfPlane, im_rhoHalfPlane]
  have hsqrt : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  push_cast; field_simp [hsqrt]; ring

/-- Exact value of `(log η)'` at the half-shifted Gaussian point `(1 + i) / 2`:
`(log η)'((1 + i) / 2) = i / 2`. -/
theorem logDeriv_eta_halfOneAddI :
    logDeriv ModularForm.eta (halfOneAddI : ℂ) = Complex.I / 2 := by
  rw [logDeriv_eta_eq_E2Star_add, e2Star_halfOneAddI, im_halfOneAddI]
  push_cast; ring

/-- The modular discriminant equals the `24`th power of Dedekind's `η`-function. -/
theorem discriminant_eq_eta_pow_24 (τ : ℍ) :
    ModularForm.discriminant τ = ModularForm.eta (τ : ℂ) ^ 24 := rfl

/-- Logarithmic derivative of `Δ = η²⁴` equals `2π i E₂(τ)`. -/
theorem logDeriv_eta_pow_24_eq_E2 (τ : ℍ) :
    logDeriv (fun z : ℂ ↦ ModularForm.eta z ^ 24) (τ : ℂ) =
      2 * Real.pi * Complex.I * EisensteinSeries.E2 τ := by
  have hd : DifferentiableAt ℂ ModularForm.eta (τ : ℂ) :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet τ.im_pos
  rw [logDeriv_fun_pow hd 24, logDeriv_eta_eq_mul_E2]
  push_cast; ring

/-- Exact Gaussian CM value of `(log Δ)'`: `(log η²⁴)'(i) = 6i`. -/
theorem logDeriv_eta_pow_24_I :
    logDeriv (fun z : ℂ ↦ ModularForm.eta z ^ 24) (UpperHalfPlane.I : ℂ) = 6 * Complex.I := by
  rw [logDeriv_eta_pow_24_eq_E2, e2Star_I_vanishes_modularSymmetry.2.1]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]; ring

/-- Logarithmic derivative of Jacobi's one-variable theta function in terms of `E₂`:
`(log ϑ)'(τ) = (π i / 12) (E₂((τ + 1) / 2) - E₂(τ))`. -/
theorem logDeriv_jacobiTheta_eq_E2_sub (τ : ℍ) :
    logDeriv jacobiTheta (τ : ℂ) =
      (Real.pi * Complex.I / 12) *
        (EisensteinSeries.E2 (halfShift τ) - EisensteinSeries.E2 τ) := by
  have hnhds :
      jacobiTheta =ᶠ[nhds (τ : ℂ)]
        fun z : ℂ ↦
          Complex.exp (-(Real.pi * Complex.I / 12)) * ModularForm.eta ((z + 1) / 2) ^ 2 /
            ModularForm.eta z := by
    have hmem : UpperHalfPlane.upperHalfPlaneSet ∈ nhds (τ : ℂ) :=
      UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
    filter_upwards [hmem] with z hz
    exact jacobiTheta_eq_cexp_mul_eta_sq_div_eta_of_im_pos hz
  have hcongr :
      logDeriv jacobiTheta (τ : ℂ) =
        logDeriv
          (fun z : ℂ ↦
            Complex.exp (-(Real.pi * Complex.I / 12)) *
              (ModularForm.eta ((z + 1) / 2) ^ 2 / ModularForm.eta z))
          (τ : ℂ) := by
    have h1 := (logDeriv_congr_nhds hnhds).self_of_nhds
    simpa only [mul_div_assoc] using h1
  rw [hcongr, logDeriv_const_mul _ _ (Complex.exp_ne_zero _)]
  have hg_deriv : HasDerivAt (fun z : ℂ ↦ (z + 1) / 2) (1 / 2 : ℂ) (τ : ℂ) :=
    ((hasDerivAt_id (τ : ℂ)).add_const (1 : ℂ)).div_const (2 : ℂ)
  have hg_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (z + 1) / 2) (τ : ℂ) :=
    hg_deriv.differentiableAt
  have heta_half_diff : DifferentiableAt ℂ ModularForm.eta (((τ : ℂ) + 1) / 2) :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (halfShift τ).im_pos
  have heta_comp_diff : DifferentiableAt ℂ (ModularForm.eta ∘ fun z : ℂ ↦ (z + 1) / 2) (τ : ℂ) :=
    heta_half_diff.comp (τ : ℂ) hg_diff
  have heta_sq_diff : DifferentiableAt ℂ (fun z : ℂ ↦ ModularForm.eta ((z + 1) / 2) ^ 2) (τ : ℂ) :=
    heta_comp_diff.pow 2
  have heta_diff : DifferentiableAt ℂ ModularForm.eta (τ : ℂ) :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet τ.im_pos
  have heta_half_ne : ModularForm.eta (((τ : ℂ) + 1) / 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ModularForm.eta_ne_zero (halfShift τ).im_pos)
  have heta_ne : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
  change logDeriv
      ((fun z : ℂ ↦ ModularForm.eta ((z + 1) / 2) ^ 2) / ModularForm.eta) (τ : ℂ) = _
  rw [logDeriv_div (τ : ℂ) heta_half_ne heta_ne heta_sq_diff heta_diff]
  have hpow :
      logDeriv (fun z : ℂ ↦ ModularForm.eta ((z + 1) / 2) ^ 2) (τ : ℂ) =
        2 * logDeriv (ModularForm.eta ∘ fun z : ℂ ↦ (z + 1) / 2) (τ : ℂ) := by
    simpa only [Function.comp_apply, Nat.cast_ofNat] using logDeriv_fun_pow heta_comp_diff 2
  have hcomp :
      logDeriv (ModularForm.eta ∘ fun z : ℂ ↦ (z + 1) / 2) (τ : ℂ) =
        logDeriv ModularForm.eta (((τ : ℂ) + 1) / 2) * deriv (fun z : ℂ ↦ (z + 1) / 2) (τ : ℂ) :=
    logDeriv_comp (f := ModularForm.eta) (g := fun z : ℂ ↦ (z + 1) / 2) heta_half_diff hg_diff
  rw [hpow, hcomp, hg_deriv.deriv]
  change 2 * (logDeriv ModularForm.eta (halfShift τ : ℂ) * (1 / 2 : ℂ)) -
      logDeriv ModularForm.eta (τ : ℂ) = _
  rw [logDeriv_eta_eq_mul_E2 (halfShift τ), logDeriv_eta_eq_mul_E2 τ]
  ring

/-- Decomposition of `(log ϑ)'(τ)` in terms of `E₂*` and the non-holomorphic anomaly
`i / (4 Im τ)`. -/
theorem logDeriv_jacobiTheta_eq_E2Star_sub_add (τ : ℍ) :
    logDeriv jacobiTheta (τ : ℂ) =
      (Real.pi * Complex.I / 12) *
        (ModularForm.E2Star (halfShift τ) - ModularForm.E2Star τ) +
        Complex.I / (4 * (τ.im : ℂ)) := by
  rw [logDeriv_jacobiTheta_eq_E2_sub, ModularForm.E2Star_apply, ModularForm.E2Star_apply,
    im_halfShift]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  push_cast; field_simp [hpi, him]; ring

/-- Exact Gaussian CM value of the logarithmic derivative of Jacobi's theta function:
`(log ϑ)'(i) = i / 4`. -/
theorem logDeriv_jacobiTheta_I :
    logDeriv jacobiTheta (UpperHalfPlane.I : ℂ) = Complex.I / 4 := by
  rw [logDeriv_jacobiTheta_eq_E2Star_sub_add, halfShift_I, e2Star_halfOneAddI,
    e2Star_I_vanishes_modularSymmetry.1, im_I_eq_one]
  push_cast; ring

/-- At `τ = i`, Jacobi's theta function and Dedekind's `η`-function share the exact logarithmic
derivative `i / 4`. -/
theorem logDeriv_jacobiTheta_I_eq_logDeriv_eta_I :
    logDeriv jacobiTheta (UpperHalfPlane.I : ℂ) =
      logDeriv ModularForm.eta (UpperHalfPlane.I : ℂ) := by
  rw [logDeriv_jacobiTheta_I, logDeriv_eta_I]

/-- Nonvanishing of the central derivative `ϑ'(τ, 0) = -2π η(τ)³` of the odd Jacobi theta
function on `ℍ`. -/
theorem deriv_jacobiOddTheta_zero_ne_zero (τ : ℍ) :
    deriv τ.jacobiOddTheta 0 ≠ 0 := by
  rw [UpperHalfPlane.deriv_jacobiOddTheta_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) hpi)
    (pow_ne_zero 3 (ModularForm.eta_ne_zero τ.im_pos))

/-- The eighth power of Jacobi's central derivative `ϑ'(τ, 0)` recovers `(2π)⁸ Δ(τ)`. -/
theorem deriv_jacobiOddTheta_zero_pow_eight_eq_discriminant (τ : ℍ) :
    deriv τ.jacobiOddTheta 0 ^ 8 = (2 * Real.pi : ℂ) ^ 8 * ModularForm.discriminant τ := by
  rw [UpperHalfPlane.deriv_jacobiOddTheta_zero, discriminant_eq_eta_pow_24]
  ring

/-! ### Section 5: Weight-Two Invariance, Quasimodular Completion Pairs, and Witnesses -/

/-- A function `F : ℍ → ℂ` is weight-`2` `SL(2, ℤ)`-invariant if it is fixed by the weight-`2`
slash action of every `γ ∈ SL(2, ℤ)`. -/
def IsWeightTwoSL2ZInvariant (F : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), F ∣[(2 : ℤ)] γ = F

theorem IsWeightTwoSL2ZInvariant_def :
    IsWeightTwoSL2ZInvariant = fun F : ℍ → ℂ ↦ ∀ γ : SL(2, ℤ), F ∣[(2 : ℤ)] γ = F := by
  unfold IsWeightTwoSL2ZInvariant; rfl

theorem isWeightTwoSL2ZInvariant_iff (F : ℍ → ℂ) :
    IsWeightTwoSL2ZInvariant F ↔ ∀ γ : SL(2, ℤ), F ∣[(2 : ℤ)] γ = F := by
  unfold IsWeightTwoSL2ZInvariant; rfl

theorem IsWeightTwoSL2ZInvariant.zero : IsWeightTwoSL2ZInvariant (0 : ℍ → ℂ) :=
  fun γ ↦ SlashAction.zero_slash (2 : ℤ) γ

theorem IsWeightTwoSL2ZInvariant.add {F G : ℍ → ℂ} (hF : IsWeightTwoSL2ZInvariant F)
    (hG : IsWeightTwoSL2ZInvariant G) : IsWeightTwoSL2ZInvariant (F + G) :=
  fun γ ↦ by rw [SlashAction.add_slash, hF γ, hG γ]

theorem IsWeightTwoSL2ZInvariant.smul {F : ℍ → ℂ} (c : ℂ) (hF : IsWeightTwoSL2ZInvariant F) :
    IsWeightTwoSL2ZInvariant (c • F) :=
  fun γ ↦ by rw [ModularForm.SL_smul_slash, hF γ]

theorem IsWeightTwoSL2ZInvariant.neg {F : ℍ → ℂ} (hF : IsWeightTwoSL2ZInvariant F) :
    IsWeightTwoSL2ZInvariant (-F) :=
  fun γ ↦ by rw [SlashAction.neg_slash, hF γ]

theorem IsWeightTwoSL2ZInvariant.sub {F G : ℍ → ℂ} (hF : IsWeightTwoSL2ZInvariant F)
    (hG : IsWeightTwoSL2ZInvariant G) : IsWeightTwoSL2ZInvariant (F - G) :=
  fun γ ↦ by rw [SlashAction.sub_slash, hF γ, hG γ]

/-- Every weight-`2` `SL(2, ℤ)`-invariant function vanishes at the Gaussian point `i`. -/
theorem IsWeightTwoSL2ZInvariant.apply_I_eq_zero {F : ℍ → ℂ}
    (hF : IsWeightTwoSL2ZInvariant F) : F UpperHalfPlane.I = 0 :=
  eq_zero_at_I_of_slash_S_weight_two (hF ModularGroup.S)

/-- Every weight-`2` `SL(2, ℤ)`-invariant function vanishes at the elliptic point
`ρ = (-1 + i√3) / 2`. -/
theorem IsWeightTwoSL2ZInvariant.apply_rhoHalfPlane_eq_zero {F : ℍ → ℂ}
    (hF : IsWeightTwoSL2ZInvariant F) : F rhoHalfPlane = 0 :=
  eq_zero_at_rho_of_slash_weight_two (hF (ModularGroup.S * ModularGroup.T))

/-- Every weight-`2` `SL(2, ℤ)`-invariant function vanishes at `(1 + i) / 2`. -/
theorem IsWeightTwoSL2ZInvariant.apply_halfOneAddI_eq_zero {F : ℍ → ℂ}
    (hF : IsWeightTwoSL2ZInvariant F) : F halfOneAddI = 0 :=
  eq_zero_at_halfOneAddI_of_slash_TS_of_apply_I
    (hF (ModularGroup.T * ModularGroup.S)) hF.apply_I_eq_zero

/-- Positive witness: Ramanujan's completed series `E₂*` is weight-`2` `SL(2, ℤ)`-invariant. -/
theorem isWeightTwoSL2ZInvariant_e2Star :
    IsWeightTwoSL2ZInvariant ModularForm.E2Star :=
  ModularForm.E2Star_slash_SL

/-- Negative witness: the holomorphic quasimodular series `E₂` is NOT weight-`2`
`SL(2, ℤ)`-invariant, witnessed by `E₂(i) = 3 / π ≠ 0`. -/
theorem not_isWeightTwoSL2ZInvariant_e2 :
    ¬ IsWeightTwoSL2ZInvariant EisensteinSeries.E2 := fun h ↦
  EisensteinSeries.E2_I_ne_zero (eq_zero_at_I_of_slash_S_weight_two (h ModularGroup.S))

/-- Negative witness: the unnormalized series `G₂` is NOT weight-`2` `SL(2, ℤ)`-invariant,
witnessed by `G₂(i) = π ≠ 0`. -/
theorem not_isWeightTwoSL2ZInvariant_g2 :
    ¬ IsWeightTwoSL2ZInvariant EisensteinSeries.G2 := fun h ↦ by
  have h0 : EisensteinSeries.G2 UpperHalfPlane.I = 0 :=
    eq_zero_at_I_of_slash_S_weight_two (h ModularGroup.S)
  rw [e2Star_I_vanishes_modularSymmetry.2.2] at h0
  exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero h0

/-- A pair `(f, g)` of `1`-periodic functions on `ℍ` is a weight-`2` quasimodular completion pair
if their sum `f + g` is weight-`2` `SL(2, ℤ)`-invariant. -/
def IsQuasimodularCompletionPair (f g : ℍ → ℂ) : Prop :=
  IsWeightTwoSL2ZInvariant (f + g) ∧
    (∀ τ : ℍ, f (ModularGroup.T • τ) = f τ) ∧
    (∀ τ : ℍ, g (ModularGroup.T • τ) = g τ)

theorem IsQuasimodularCompletionPair_def :
    IsQuasimodularCompletionPair = fun f g : ℍ → ℂ ↦
      IsWeightTwoSL2ZInvariant (f + g) ∧
        (∀ τ : ℍ, f (ModularGroup.T • τ) = f τ) ∧
        (∀ τ : ℍ, g (ModularGroup.T • τ) = g τ) := by
  unfold IsQuasimodularCompletionPair; rfl

theorem isQuasimodularCompletionPair_iff (f g : ℍ → ℂ) :
    IsQuasimodularCompletionPair f g ↔
      IsWeightTwoSL2ZInvariant (f + g) ∧
        (∀ τ : ℍ, f (ModularGroup.T • τ) = f τ) ∧
        (∀ τ : ℍ, g (ModularGroup.T • τ) = g τ) := by
  unfold IsQuasimodularCompletionPair; rfl

theorem IsQuasimodularCompletionPair.add {f₁ g₁ f₂ g₂ : ℍ → ℂ}
    (h₁ : IsQuasimodularCompletionPair f₁ g₁)
    (h₂ : IsQuasimodularCompletionPair f₂ g₂) :
    IsQuasimodularCompletionPair (f₁ + f₂) (g₁ + g₂) := by
  refine ⟨?_, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · have hsum : (f₁ + f₂) + (g₁ + g₂) = (f₁ + g₁) + (f₂ + g₂) := by ext τ; simp; ring
    rw [hsum]; exact h₁.1.add h₂.1
  · simp only [Pi.add_apply, h₁.2.1 τ, h₂.2.1 τ]
  · simp only [Pi.add_apply, h₁.2.2 τ, h₂.2.2 τ]

theorem IsQuasimodularCompletionPair.smul {f g : ℍ → ℂ} (c : ℂ)
    (h : IsQuasimodularCompletionPair f g) :
    IsQuasimodularCompletionPair (c • f) (c • g) := by
  refine ⟨?_, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · rw [← smul_add]; exact h.1.smul c
  · simp only [Pi.smul_apply, h.2.1 τ]
  · simp only [Pi.smul_apply, h.2.2 τ]

/-- For any quasimodular completion pair `(f, g)`, the holomorphic part equals the negative of
the completion at the Gaussian fixed point `i`. -/
theorem IsQuasimodularCompletionPair.apply_I_eq_neg {f g : ℍ → ℂ}
    (h : IsQuasimodularCompletionPair f g) :
    f UpperHalfPlane.I = -g UpperHalfPlane.I := by
  have h0 : (f + g) UpperHalfPlane.I = 0 := h.1.apply_I_eq_zero
  simp only [Pi.add_apply] at h0; linear_combination h0

/-- For any quasimodular completion pair `(f, g)`, `f(ρ) = -g(ρ)`. -/
theorem IsQuasimodularCompletionPair.apply_rhoHalfPlane_eq_neg {f g : ℍ → ℂ}
    (h : IsQuasimodularCompletionPair f g) :
    f rhoHalfPlane = -g rhoHalfPlane := by
  have h0 : (f + g) rhoHalfPlane = 0 := h.1.apply_rhoHalfPlane_eq_zero
  simp only [Pi.add_apply] at h0; linear_combination h0

/-- For any quasimodular completion pair `(f, g)`, `f((1 + i) / 2) = -g((1 + i) / 2)`. -/
theorem IsQuasimodularCompletionPair.apply_halfOneAddI_eq_neg {f g : ℍ → ℂ}
    (h : IsQuasimodularCompletionPair f g) :
    f halfOneAddI = -g halfOneAddI := by
  have h0 : (f + g) halfOneAddI = 0 := h.1.apply_halfOneAddI_eq_zero
  simp only [Pi.add_apply] at h0; linear_combination h0

/-- Positive witness: `(E₂, τ ↦ -(3 / π) (Im τ)⁻¹)` is a weight-`2` quasimodular completion
pair. -/
theorem isQuasimodularCompletionPair_e2 :
    IsQuasimodularCompletionPair EisensteinSeries.E2
      (fun τ : ℍ ↦ -(3 / (Real.pi : ℂ)) * ((τ.im : ℂ))⁻¹) := by
  refine ⟨?_, e2_T_smul, fun τ ↦ ?_⟩
  · have hsum :
        EisensteinSeries.E2 + (fun τ : ℍ ↦ -(3 / (Real.pi : ℂ)) * ((τ.im : ℂ))⁻¹) =
          ModularForm.E2Star := by
      ext τ; simp [ModularForm.E2Star_apply, sub_eq_add_neg]
    rw [hsum]; exact isWeightTwoSL2ZInvariant_e2Star
  · rw [UpperHalfPlane.modular_T_smul]; simp

/-- Positive witness: `(G₂, τ ↦ -π / Im τ)` is a weight-`2` quasimodular completion pair. -/
theorem isQuasimodularCompletionPair_g2 :
    IsQuasimodularCompletionPair EisensteinSeries.G2
      (fun τ : ℍ ↦ -(Real.pi : ℂ) / (τ.im : ℂ)) := by
  have h := isQuasimodularCompletionPair_e2.smul ((Real.pi : ℂ) ^ 2 / 3)
  have hf : ((Real.pi : ℂ) ^ 2 / 3) • EisensteinSeries.E2 = EisensteinSeries.G2 := by
    ext τ; simp [g2_eq_pi_sq_div_three_mul_e2]
  have hg :
      ((Real.pi : ℂ) ^ 2 / 3) • (fun τ : ℍ ↦ -(3 / (Real.pi : ℂ)) * ((τ.im : ℂ))⁻¹) =
        fun τ : ℍ ↦ -(Real.pi : ℂ) / (τ.im : ℂ) := by
    ext τ
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hpi, him]
  rwa [hf, hg] at h

/-- Negative witness: `(E₂, 0)` is NOT a quasimodular completion pair. -/
theorem not_isQuasimodularCompletionPair_e2_zero :
    ¬ IsQuasimodularCompletionPair EisensteinSeries.E2 0 := fun h ↦ by
  have hinv : IsWeightTwoSL2ZInvariant EisensteinSeries.E2 := by
    simpa only [add_zero] using h.1
  exact not_isWeightTwoSL2ZInvariant_e2 hinv

end PaperLib.NumberTheory.LevelOnePeriodTauInterop
