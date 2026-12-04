module

public import PaperLib.Analysis.RadonTransform.BesselZero
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Ordinary Struve Functions and the Bessel–Struve Primitive of `J_0`

Complex and real analytic theory of Struve's function `H_ν` (NIST DLMF §11.2, §11.4, §10.22.2):
power series via the entire regularized `₁F̃₂` core, holomorphy on `Complex.slitPlane` and
entireness at integer orders `n ≥ -1`, real-axis compatibility, Maclaurin series and parity at
orders `0`, `1`, and `-1`, origin values, global `C^∞` smoothness, differentiation identities,
and the closed-form Bessel–Struve antiderivative of `Real.besselJ 0`.

## Main declarations

* `Complex.struveHCore`, `Complex.struveHCore_def`, `Complex.hasSum_struveHCore`,
  `Complex.analyticAt_struveHCore`, `Complex.analyticOnNhd_struveHCore`,
  `Complex.differentiable_struveHCore`, `Complex.hasSum_deriv_struveHCore`,
  `Complex.struveHCore_lowering`, `Complex.struveHCore_raising`, `Complex.mul_struveHCore`:
  entire regularized `₁F̃₂` core, its series, termwise derivative, and differential identities.
* `Complex.struveH`, `Complex.struveH_def`, `Complex.hasSum_struveH`,
  `Complex.struveH_eq_cpow_mul_core`, `Complex.struveH_int_eq_pow_mul_core`,
  `Complex.analyticAt_struveH`, `Complex.analyticOnNhd_struveH`,
  `Complex.analyticAt_struveH_int_of_ge_neg_one`, `Complex.struveH_neg_one_eq`,
  `Complex.hasDerivAt_struveH_zero`, `Complex.hasDerivAt_mul_struveH_one`: complex ordinary Struve
  function, factorizations, holomorphy, and complex derivatives at orders `0` and `1`.
* `Real.struveH`, `Real.struveH_def`, `Complex.struveH_ofReal_re`,
  `Real.ofReal_struveH_of_nonneg`, `Real.ofReal_struveH_int_of_ge_neg_one`, `Real.hasSum_struveH`,
  `Real.hasSum_struveH_zero`, `Real.hasSum_struveH_one`, `Real.hasSum_struveH_neg_one`,
  `Real.struveH_zero_of_gt_neg_one`, `Real.struveH_zero_zero`, `Real.struveH_one_zero`,
  `Real.struveH_neg_one_zero`, `Real.struveH_neg_one_eq`, `Real.struveH_zero_neg`,
  `Real.odd_struveH_zero`, `Real.struveH_one_neg`, `Real.even_struveH_one`,
  `Real.struveH_neg_one_neg`, `Real.even_struveH_neg_one`: real compatibility, power series,
  origin evaluations, and parity.
* `Real.analyticAt_struveH_int_of_ge_neg_one`, `Real.contDiff_struveH_int_of_ge_neg_one`,
  `Real.contDiff_struveH_zero`, `Real.contDiff_struveH_one`, `Real.contDiff_struveH_neg_one`,
  `Real.contDiffOn_struveH_Ioi`, `Real.hasDerivAt_struveH_zero`,
  `Real.hasDerivAt_mul_struveH_one`, `Real.hasDerivAt_struveH_one`,
  `Real.hasDerivAt_besselJ_struveH_primitive`, `Real.integral_besselJ_zero_eq_struveH`:
  analyticity, smoothness, real derivatives, and the Bessel–Struve primitive of `J_0`.
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology Real ContDiff

/-! ### Complex ordinary Struve function `Complex.struveH` and entire core -/

namespace Complex

/-- The entire regularized `₁F̃₂(1; 3 / 2, ν + 3 / 2; -w)` core `Ψ_ν(w)` of the ordinary Struve
function `H_ν`. -/
@[pp_nodot]
def struveHCore (ν w : ℂ) : ℂ := regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-w)

/-- Unfolds `Complex.struveHCore` to `Complex.regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-w)`. -/
theorem struveHCore_def (ν w : ℂ) :
    struveHCore ν w = regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-w) := by rfl

/-- The complex ordinary Struve function `H_ν(z)` (NIST DLMF 11.2.1). -/
@[pp_nodot]
def struveH (ν z : ℂ) : ℂ :=
  ∑' m : ℕ, (-1 : ℂ) ^ m * (z / 2) ^ (2 * (m : ℂ) + ν + 1) /
    (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))

/-- Unfolds `Complex.struveH` to its defining power series. -/
theorem struveH_def (ν z : ℂ) :
    struveH ν z = ∑' m : ℕ, (-1 : ℂ) ^ m * (z / 2) ^ (2 * (m : ℂ) + ν + 1) /
      (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2)) := by rfl

private lemma regularizedHGFunCoeff_struveHCore (ν : ℂ) (m : ℕ) :
    regularizedHGFunCoeff {1} {3 / 2, ν + 3 / 2} m =
      (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))⁻¹ := by
  have hfac : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  simpa [regularizedHGFunCoeff, show (3 / 2 : ℂ) + (m : ℂ) = (m : ℂ) + 3 / 2 by ring,
    show ν + 3 / 2 + (m : ℂ) = (m : ℂ) + ν + 3 / 2 by ring] using
    div_mul_cancel_left₀ hfac (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))

/-- Everywhere-convergent power series of the entire core `Complex.struveHCore ν w`. -/
theorem hasSum_struveHCore (ν w : ℂ) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m * w ^ m /
      (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))) (struveHCore ν w) := by
  rw [struveHCore_def]
  exact (hasSum_regularizedHGFun (by simp) (-w)).congr_fun fun m ↦ by
    rw [regularizedHGFunCoeff_struveHCore, neg_pow, div_eq_mul_inv]; ring

/-- `Complex.struveHCore ν` is complex-analytic at every `w : ℂ`. -/
@[fun_prop]
theorem analyticAt_struveHCore (ν w : ℂ) : AnalyticAt ℂ (struveHCore ν) w := by
  rw [show struveHCore ν = fun u ↦ regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-u) from
    funext fun u ↦ struveHCore_def ν u]
  exact (analyticAt_regularizedHGFun_of_card_le (by simp) (-w)).comp analyticAt_id.neg

/-- `Complex.struveHCore ν` is entire (`AnalyticOnNhd ℂ _ univ`). -/
@[fun_prop]
theorem analyticOnNhd_struveHCore (ν : ℂ) : AnalyticOnNhd ℂ (struveHCore ν) univ :=
  fun w _ ↦ analyticAt_struveHCore ν w

/-- `Complex.struveHCore ν` is complex-differentiable on all of `ℂ`. -/
@[fun_prop]
theorem differentiable_struveHCore (ν : ℂ) : Differentiable ℂ (struveHCore ν) :=
  fun w ↦ (analyticAt_struveHCore ν w).differentiableAt

/-- Termwise power-series expansion of `deriv (Complex.struveHCore ν) w` for all `ν, w : ℂ`. -/
theorem hasSum_deriv_struveHCore (ν w : ℂ) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ (m + 1) * ((m : ℂ) + 1) * w ^ m /
      (Gamma ((m : ℂ) + 5 / 2) * Gamma ((m : ℂ) + ν + 5 / 2)))
      (deriv (struveHCore ν) w) := by
  have hF := (analyticAt_regularizedHGFun_of_card_le
    (a := {1}) (b := {3 / 2, ν + 3 / 2}) (by simp) (-w)).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (struveHCore ν)
      (-deriv (regularizedHGFun {1} {3 / 2, ν + 3 / 2}) (-w)) w := by
    refine ((hF.comp w (hasDerivAt_id' w).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (struveHCore_def ν u).symm)).congr_deriv ?_
    ring
  rw [hcomp.deriv]
  refine (hasSum_deriv_regularizedHGFun (a := {1}) (b := {3 / 2, ν + 3 / 2})
    (by simp) (-w)).neg.congr_fun fun m ↦ ?_
  rw [regularizedHGFunCoeff_struveHCore, neg_pow,
    show ((m + 1 : ℕ) : ℂ) + 3 / 2 = (m : ℂ) + 5 / 2 by push_cast; ring,
    show ((m + 1 : ℕ) : ℂ) + ν + 3 / 2 = (m : ℂ) + ν + 5 / 2 by push_cast; ring,
    div_eq_mul_inv, pow_succ]
  ring

private lemma hasSum_mul_deriv_struveHCore (ν w : ℂ) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m * (m : ℂ) * w ^ m /
      (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2)))
      (w * deriv (struveHCore ν) w) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, sub_zero]
  refine ((hasSum_deriv_struveHCore ν w).mul_left w).congr_fun fun k ↦ ?_
  rw [pow_succ, show ((k + 1 : ℕ) : ℂ) + 3 / 2 = (k : ℂ) + 5 / 2 by push_cast; ring,
    show ((k + 1 : ℕ) : ℂ) + ν + 3 / 2 = (k : ℂ) + ν + 5 / 2 by push_cast; ring]
  push_cast; ring

private lemma self_div_Gamma_add_one (s : ℂ) : s / Gamma (s + 1) = (Gamma s)⁻¹ := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_div, Gamma_zero, inv_zero]
  · rw [Gamma_add_one s hs, div_mul_cancel_left₀ hs]

/-- Order-lowering differential identity `(ν + 1 / 2) Ψ_ν(w) + w Ψ_ν'(w) = Ψ_{ν - 1}(w)` for the
complex entire core `Complex.struveHCore` (`ν, w : ℂ`). -/
theorem struveHCore_lowering (ν w : ℂ) :
    (ν + 1 / 2) * struveHCore ν w + w * deriv (struveHCore ν) w = struveHCore (ν - 1) w := by
  refine (((hasSum_struveHCore ν w).mul_left (ν + 1 / 2)).add
    (hasSum_mul_deriv_struveHCore ν w)).unique
    ((hasSum_struveHCore (ν - 1) w).congr_fun fun m ↦ ?_)
  have hs : ((m : ℂ) + ν + 1 / 2) / Gamma ((m : ℂ) + ν + 3 / 2) =
      (Gamma ((m : ℂ) + (ν - 1) + 3 / 2))⁻¹ := by
    rw [show (m : ℂ) + ν + 3 / 2 = ((m : ℂ) + ν + 1 / 2) + 1 by ring, self_div_Gamma_add_one,
      show (m : ℂ) + (ν - 1) + 3 / 2 = (m : ℂ) + ν + 1 / 2 by ring]
  calc (ν + 1 / 2) * ((-1 : ℂ) ^ m * w ^ m /
          (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))) +
        (-1 : ℂ) ^ m * (m : ℂ) * w ^ m /
          (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))
      = (-1 : ℂ) ^ m * w ^ m / Gamma ((m : ℂ) + 3 / 2) *
          (((m : ℂ) + ν + 1 / 2) / Gamma ((m : ℂ) + ν + 3 / 2)) := by ring
    _ = (-1 : ℂ) ^ m * w ^ m /
          (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + (ν - 1) + 3 / 2)) := by
        rw [hs, div_mul_eq_div_div, ← div_eq_mul_inv]

/-- Order-raising differential identity
`(1 / 2) Ψ_ν(w) + w Ψ_ν'(w) = (√π * Γ(ν + 3 / 2))⁻¹ - w Ψ_{ν + 1}(w)` for the complex entire
core `Complex.struveHCore` (`ν, w : ℂ`). -/
theorem struveHCore_raising (ν w : ℂ) :
    (1 / 2 : ℂ) * struveHCore ν w + w * deriv (struveHCore ν) w =
      ((√Real.pi : ℂ) * Gamma (ν + 3 / 2))⁻¹ - w * struveHCore (ν + 1) w := by
  have hsimp : HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m * w ^ m /
      (Gamma ((m : ℂ) + 1 / 2) * Gamma ((m : ℂ) + ν + 3 / 2)))
      ((1 / 2 : ℂ) * struveHCore ν w + w * deriv (struveHCore ν) w) := by
    refine (((hasSum_struveHCore ν w).mul_left (1 / 2 : ℂ)).add
      (hasSum_mul_deriv_struveHCore ν w)).congr_fun fun m ↦ ?_
    have hs : ((m : ℂ) + 1 / 2) / Gamma ((m : ℂ) + 3 / 2) = (Gamma ((m : ℂ) + 1 / 2))⁻¹ := by
      rw [show (m : ℂ) + 3 / 2 = ((m : ℂ) + 1 / 2) + 1 by ring, self_div_Gamma_add_one]
    exact (calc (1 / 2 : ℂ) * ((-1 : ℂ) ^ m * w ^ m /
            (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))) +
          (-1 : ℂ) ^ m * (m : ℂ) * w ^ m /
            (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))
        = (-1 : ℂ) ^ m * w ^ m / Gamma ((m : ℂ) + ν + 3 / 2) *
            (((m : ℂ) + 1 / 2) / Gamma ((m : ℂ) + 3 / 2)) := by ring
      _ = (-1 : ℂ) ^ m * w ^ m /
            (Gamma ((m : ℂ) + 1 / 2) * Gamma ((m : ℂ) + ν + 3 / 2)) := by
          rw [hs, ← div_eq_mul_inv, div_mul_eq_div_div, div_right_comm]).symm
  have hshift := (hasSum_nat_add_iff' 1).mpr hsimp
  simp only [Finset.sum_range_one, pow_zero, one_mul, Nat.cast_zero, zero_add, one_div] at hshift
  have hg12 : Gamma (1 / 2 : ℂ) = (√Real.pi : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num, Gamma_ofReal,
      Real.Gamma_one_half_eq]
  rw [show (2⁻¹ : ℂ) = 1 / 2 by norm_num, hg12] at hshift
  have htail : HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) * w ^ (k + 1) /
      (Gamma (((k + 1 : ℕ) : ℂ) + 1 / 2) * Gamma (((k + 1 : ℕ) : ℂ) + ν + 3 / 2)))
      (-w * struveHCore (ν + 1) w) :=
    ((hasSum_struveHCore (ν + 1) w).mul_left (-w)).congr_fun fun k ↦ by
      rw [pow_succ, pow_succ w k,
        show ((k + 1 : ℕ) : ℂ) + 1 / 2 = (k : ℂ) + 3 / 2 by push_cast; ring,
        show ((k + 1 : ℕ) : ℂ) + ν + 3 / 2 = (k : ℂ) + (ν + 1) + 3 / 2 by push_cast; ring]
      ring
  linear_combination hshift.unique htail

/-- Contiguous identity
`ν Ψ_ν(w) = Ψ_{ν - 1}(w) + w Ψ_{ν + 1}(w) - (√π * Γ(ν + 3 / 2))⁻¹` for the complex entire core
`Complex.struveHCore` (`ν, w : ℂ`). -/
theorem mul_struveHCore (ν w : ℂ) :
    ν * struveHCore ν w =
      struveHCore (ν - 1) w + w * struveHCore (ν + 1) w -
        ((√Real.pi : ℂ) * Gamma (ν + 3 / 2))⁻¹ := by
  linear_combination struveHCore_lowering ν w - struveHCore_raising ν w

private lemma hasSum_struveH_of_ne_zero (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m * (z / 2) ^ (2 * (m : ℂ) + ν + 1) /
      (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2)))
      ((z / 2) ^ (ν + 1) * struveHCore ν ((z / 2) ^ 2)) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  refine ((hasSum_struveHCore ν ((z / 2) ^ 2)).mul_left ((z / 2) ^ (ν + 1))).congr_fun fun m ↦ ?_
  rw [show 2 * (m : ℂ) + ν + 1 = (ν + 1) + ((2 * m : ℕ) : ℂ) by push_cast; ring,
    cpow_add (ν + 1) ((2 * m : ℕ) : ℂ) hz2, cpow_natCast, pow_mul]; ring

/-- Unconditional convergence of the power series defining `Complex.struveH ν z`. -/
theorem hasSum_struveH (ν z : ℂ) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m * (z / 2) ^ (2 * (m : ℂ) + ν + 1) /
      (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2))) (struveH ν z) := by
  rw [struveH_def]; refine Summable.hasSum ?_
  rcases eq_or_ne z 0 with rfl | hz
  · let s : Set ℕ := {m : ℕ | (-1 : ℂ) ^ m * (0 / 2 : ℂ) ^ (2 * (m : ℂ) + ν + 1) /
      (Gamma ((m : ℂ) + 3 / 2) * Gamma ((m : ℂ) + ν + 3 / 2)) ≠ 0}
    have hsub : s.Subsingleton := fun m₁ hm₁ m₂ hm₂ ↦ by
      have he (m : ℕ) (hm : m ∈ s) : 2 * (m : ℂ) + ν + 1 = 0 := by
        by_contra hne; exact hm (by simp [zero_div, zero_cpow hne])
      exact Nat.cast_injective (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
        (by linear_combination he m₁ hm₁ - he m₂ hm₂))
    exact summable_of_ne_finset_zero (s := hsub.finite.toFinset) fun m hm ↦ by
      by_contra hne; exact hm (hsub.finite.mem_toFinset.mpr hne)
  · exact (hasSum_struveH_of_ne_zero ν hz).summable

/-- Factorization `H_ν(z) = (z / 2)^(ν + 1) * Ψ_ν((z / 2)^2)` for `z ≠ 0`. -/
theorem struveH_eq_cpow_mul_core (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    struveH ν z = (z / 2) ^ (ν + 1) * struveHCore ν ((z / 2) ^ 2) :=
  (hasSum_struveH ν z).unique (hasSum_struveH_of_ne_zero ν hz)

/-- Global factorization `H_n(z) = (z / 2)^(n + 1) * Ψ_n((z / 2)^2)` for integer orders `n ≥ -1`
and all `z : ℂ` (including `z = 0`). -/
theorem struveH_int_eq_pow_mul_core {n : ℤ} (hn : -1 ≤ n) (z : ℂ) :
    struveH (n : ℂ) z = (z / 2) ^ (n + 1).toNat * struveHCore (n : ℂ) ((z / 2) ^ 2) := by
  set k : ℕ := (n + 1).toNat
  have hk : ((k : ℤ) : ℂ) = (n : ℂ) + 1 := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  refine (hasSum_struveH (n : ℂ) z).unique
    (((hasSum_struveHCore (n : ℂ) ((z / 2) ^ 2)).mul_left ((z / 2) ^ k)).congr_fun fun m ↦ ?_)
  rw [show 2 * (m : ℂ) + (n : ℂ) + 1 = ((2 * m + k : ℕ) : ℂ) by push_cast; linear_combination -hk,
    cpow_natCast, pow_add, pow_mul]; ring

private lemma struveH_zero_eq_mul_core (z : ℂ) :
    struveH 0 z = (z / 2) * struveHCore 0 ((z / 2) ^ 2) := by
  simpa using struveH_int_eq_pow_mul_core (n := 0) (by omega) z

private lemma struveH_one_eq_sq_mul_core (z : ℂ) :
    struveH 1 z = (z / 2) ^ 2 * struveHCore 1 ((z / 2) ^ 2) := by
  simpa using struveH_int_eq_pow_mul_core (n := 1) (by omega) z

private lemma struveH_neg_one_eq_core (z : ℂ) :
    struveH (-1) z = struveHCore (-1) ((z / 2) ^ 2) := by
  simpa using struveH_int_eq_pow_mul_core (n := -1) le_rfl z

/-- `Complex.struveH ν` is complex-analytic at every `z ∈ Complex.slitPlane`. -/
@[fun_prop]
theorem analyticAt_struveH (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (struveH ν) z := by
  have h1 : AnalyticAt ℂ (fun w ↦ (w / 2) ^ (ν + 1)) z :=
    (analyticAt_id.div analyticAt_const two_ne_zero).cpow analyticAt_const
      (by simpa [slitPlane] using hz)
  have h2 : AnalyticAt ℂ (fun w ↦ struveHCore ν ((w / 2) ^ 2)) z :=
    (analyticAt_struveHCore ν _).comp
      ((analyticAt_id.div analyticAt_const two_ne_zero).pow 2)
  refine (h1.mul h2).congr ?_
  filter_upwards [eventually_ne_nhds (slitPlane_ne_zero hz)] with w hw
  exact (struveH_eq_cpow_mul_core ν hw).symm

/-- `Complex.struveH ν` is complex-analytic on `Complex.slitPlane`. -/
@[fun_prop]
theorem analyticOnNhd_struveH (ν : ℂ) : AnalyticOnNhd ℂ (struveH ν) slitPlane :=
  fun _ hz ↦ analyticAt_struveH ν hz

/-- For every integer `n ≥ -1`, `Complex.struveH n` is entire on `ℂ`. -/
theorem analyticAt_struveH_int_of_ge_neg_one {n : ℤ} (hn : -1 ≤ n) (z : ℂ) :
    AnalyticAt ℂ (struveH (n : ℂ)) z := by
  rw [funext (struveH_int_eq_pow_mul_core hn)]
  exact ((analyticAt_id.div analyticAt_const two_ne_zero).pow _).mul
    ((analyticAt_struveHCore (n : ℂ) _).comp
      ((analyticAt_id.div analyticAt_const two_ne_zero).pow 2))

private lemma sqrt_pi_mul_Gamma_three_halves :
    (√Real.pi : ℂ) * Gamma (3 / 2 : ℂ) = (Real.pi : ℂ) / 2 := by
  have h32 : Gamma (3 / 2 : ℂ) = ((Real.Gamma (3 / 2) : ℝ) : ℂ) := by
    rw [← Gamma_ofReal]; push_cast; rfl
  have hr : Real.Gamma (3 / 2) = √Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  rw [h32, hr, ← ofReal_mul, show √Real.pi * (√Real.pi / 2) = (√Real.pi) ^ 2 / 2 by ring,
    Real.sq_sqrt Real.pi_pos.le]
  push_cast; rfl

/-- Order-reflection identity `H_{-1}(z) = 2 / π - H_1(z)` on `ℂ` (DLMF 11.4.29). -/
theorem struveH_neg_one_eq (z : ℂ) : struveH (-1) z = 2 / (Real.pi : ℂ) - struveH 1 z := by
  have hm := mul_struveHCore 0 ((z / 2) ^ 2)
  simp only [zero_mul, zero_sub, zero_add] at hm
  rw [sqrt_pi_mul_Gamma_three_halves, inv_div] at hm
  rw [struveH_neg_one_eq_core, struveH_one_eq_sq_mul_core]
  linear_combination -hm

private lemma hasDerivAt_struveHCore_sq (ν z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ struveHCore ν ((w / 2) ^ 2))
      (deriv (struveHCore ν) ((z / 2) ^ 2) * (z / 2)) z := by
  have h1 := (differentiable_struveHCore ν ((z / 2) ^ 2)).hasDerivAt
  have h2 : HasDerivAt (fun w : ℂ ↦ (w / 2) ^ 2) (z / 2) z :=
    (((hasDerivAt_id' z).div_const 2).pow 2).congr_deriv (by ring)
  exact HasDerivAt.comp (h₂ := struveHCore ν) (h := fun w ↦ (w / 2) ^ 2) z h1 h2

/-- Global complex derivative `H_0'(z) = 2 / π - H_1(z)` for every `z : ℂ`. -/
theorem hasDerivAt_struveH_zero (z : ℂ) :
    HasDerivAt (struveH 0) (2 / (Real.pi : ℂ) - struveH 1 z) z := by
  refine ((((hasDerivAt_id' z).div_const 2).mul
    (hasDerivAt_struveHCore_sq 0 z)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ struveH_zero_eq_mul_core w)).congr_deriv ?_
  have hraise := struveHCore_raising 0 ((z / 2) ^ 2)
  simp only [zero_add] at hraise
  rw [sqrt_pi_mul_Gamma_three_halves, inv_div] at hraise
  rw [struveH_one_eq_sq_mul_core]
  linear_combination hraise

/-- Global complex ladder derivative `(d/dz)[z * H_1(z)] = z * H_0(z)` for every `z : ℂ`. -/
theorem hasDerivAt_mul_struveH_one (z : ℂ) :
    HasDerivAt (fun w ↦ w * struveH 1 w) (z * struveH 0 z) z := by
  have hpow : HasDerivAt (fun w : ℂ ↦ 2 * (w / 2) ^ 3) (3 * (z / 2) ^ 2) z := by
    convert ((((hasDerivAt_id' z).div_const 2).pow 3).const_mul (2 : ℂ)) using 1; ring
  refine ((hpow.mul (hasDerivAt_struveHCore_sq 1 z)).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.mul_apply]; rw [struveH_one_eq_sq_mul_core]; ring
  · have hlow := struveHCore_lowering 1 ((z / 2) ^ 2)
    rw [show (1 : ℂ) - 1 = 0 by ring] at hlow
    rw [struveH_zero_eq_mul_core]
    linear_combination 2 * (z / 2) ^ 2 * hlow

end Complex

/-! ### Real ordinary Struve function `Real.struveH`, series, parity, and primitive -/

namespace Real

/-- The real ordinary Struve function `H_ν(x) = (Complex.struveH ν x).re`. -/
@[pp_nodot]
def struveH (ν x : ℝ) : ℝ := (Complex.struveH (ν : ℂ) (x : ℂ)).re

/-- Unfolds `Real.struveH` to `(Complex.struveH (ν : ℂ) (x : ℂ)).re`. -/
theorem struveH_def (ν x : ℝ) :
    struveH ν x = (Complex.struveH (ν : ℂ) (x : ℂ)).re := by rfl

private def realStruveHCore (ν u : ℝ) : ℝ := (Complex.struveHCore (ν : ℂ) (u : ℂ)).re

private lemma hasSum_ofReal_struveHCore (ν u : ℝ) :
    HasSum (fun m : ℕ ↦ (((-1 : ℝ) ^ m * u ^ m /
      (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + ν + 3 / 2)) : ℝ) : ℂ))
      (Complex.struveHCore (ν : ℂ) (u : ℂ)) :=
  (Complex.hasSum_struveHCore (ν : ℂ) (u : ℂ)).congr_fun fun _ ↦ by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
      Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]; push_cast; rfl

private lemma ofReal_realStruveHCore (ν u : ℝ) :
    (realStruveHCore ν u : ℂ) = Complex.struveHCore (ν : ℂ) (u : ℂ) :=
  Complex.ext rfl ((Complex.hasSum_im (hasSum_ofReal_struveHCore ν u)).unique
    (by simpa only [Complex.ofReal_im] using hasSum_zero)).symm

private lemma hasSum_realStruveHCore (ν u : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * u ^ m /
      (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + ν + 3 / 2)))
      (realStruveHCore ν u) := by
  simpa only [realStruveHCore, Complex.ofReal_re] using
    Complex.hasSum_re (hasSum_ofReal_struveHCore ν u)

private lemma realStruveHCore_zero (ν : ℝ) :
    realStruveHCore ν 0 = (Gamma (3 / 2) * Gamma (ν + 3 / 2))⁻¹ := by
  refine (hasSum_realStruveHCore ν 0).unique ?_
  convert hasSum_ite_eq 0 (Gamma (3 / 2) * Gamma (ν + 3 / 2))⁻¹ using 1
  ext m; rcases Nat.eq_zero_or_pos m with rfl | hm <;>
    [simp [one_div]; simp [hm.ne', zero_pow hm.ne']]

private lemma ofReal_struveH_int_eq {n : ℤ} (hn : -1 ≤ n) (x : ℝ) :
    Complex.struveH (n : ℂ) (x : ℂ) =
      (((x / 2) ^ (n + 1).toNat * realStruveHCore n ((x / 2) ^ 2) : ℝ) : ℂ) := by
  rw [Complex.struveH_int_eq_pow_mul_core hn, Complex.ofReal_mul, ofReal_realStruveHCore]
  push_cast; rfl

private lemma struveH_zero_eq_mul_realCore (x : ℝ) :
    struveH 0 x = (x / 2) * realStruveHCore 0 ((x / 2) ^ 2) := by
  have h := congrArg Complex.re (ofReal_struveH_int_eq (n := 0) (by omega) x)
  rw [Complex.ofReal_re] at h; simpa [struveH_def] using h

private lemma struveH_one_eq_sq_mul_realCore (x : ℝ) :
    struveH 1 x = (x / 2) ^ 2 * realStruveHCore 1 ((x / 2) ^ 2) := by
  have h := congrArg Complex.re (ofReal_struveH_int_eq (n := 1) (by omega) x)
  rw [Complex.ofReal_re] at h; simpa [struveH_def] using h

private lemma struveH_neg_one_eq_realCore (x : ℝ) :
    struveH (-1) x = realStruveHCore (-1) ((x / 2) ^ 2) := by
  have h := congrArg Complex.re (ofReal_struveH_int_eq (n := -1) le_rfl x)
  rw [Complex.ofReal_re] at h; simpa [struveH_def] using h

/-- Global real-axis compatibility at integer orders `n ≥ -1`: for every `x : ℝ`,
`(Real.struveH n x : ℂ) = Complex.struveH n x`. -/
theorem ofReal_struveH_int_of_ge_neg_one {n : ℤ} (hn : -1 ≤ n) (x : ℝ) :
    (struveH (n : ℝ) x : ℂ) = Complex.struveH (n : ℂ) (x : ℂ) := by
  rw [struveH_def, Complex.ofReal_intCast, ofReal_struveH_int_eq hn x, Complex.ofReal_re]

private lemma hasSum_ofReal_struveH_of_nonneg (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun m : ℕ ↦ (((-1 : ℝ) ^ m * (x / 2) ^ (2 * (m : ℝ) + ν + 1) /
      (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + ν + 3 / 2)) : ℝ) : ℂ))
      (Complex.struveH (ν : ℂ) (x : ℂ)) :=
  (Complex.hasSum_struveH (ν : ℂ) (x : ℂ)).congr_fun fun _ ↦ by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_cpow (by positivity : 0 ≤ x / 2), Complex.ofReal_mul,
      ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]; push_cast; rfl

/-- Real-axis compatibility: for `0 ≤ x`, `(Real.struveH ν x : ℂ) = Complex.struveH ν x`. -/
theorem ofReal_struveH_of_nonneg (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (struveH ν x : ℂ) = Complex.struveH ν x :=
  Complex.ext (by simp [struveH_def])
    ((Complex.hasSum_im (hasSum_ofReal_struveH_of_nonneg ν hx)).unique
      (by simpa only [Complex.ofReal_im] using hasSum_zero)).symm

/-- Power-series expansion of `Real.struveH ν x` on `[0, ∞)`. -/
theorem hasSum_struveH (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * (x / 2) ^ (2 * (m : ℝ) + ν + 1) /
      (Gamma ((m : ℝ) + 3 / 2) * Gamma ((m : ℝ) + ν + 3 / 2))) (struveH ν x) := by
  simpa only [Complex.ofReal_re, struveH_def] using
    Complex.hasSum_re (hasSum_ofReal_struveH_of_nonneg ν hx)

/-- Globally convergent Maclaurin series of `Real.struveH 0 x` for all `x : ℝ`. -/
theorem hasSum_struveH_zero (x : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * (x / 2) ^ (2 * m + 1) /
      Real.Gamma ((m : ℝ) + 3 / 2) ^ 2) (struveH 0 x) := by
  rw [struveH_zero_eq_mul_realCore]
  exact ((hasSum_realStruveHCore 0 ((x / 2) ^ 2)).mul_left (x / 2)).congr_fun fun m ↦ by
    rw [add_zero, ← sq, pow_succ, pow_mul]; ring

/-- Globally convergent Maclaurin series of `Real.struveH 1 x` for all `x : ℝ`. -/
theorem hasSum_struveH_one (x : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * (x / 2) ^ (2 * m + 2) /
      (Real.Gamma ((m : ℝ) + 3 / 2) * Real.Gamma ((m : ℝ) + 5 / 2))) (struveH 1 x) := by
  rw [struveH_one_eq_sq_mul_realCore]
  exact ((hasSum_realStruveHCore 1 ((x / 2) ^ 2)).mul_left ((x / 2) ^ 2)).congr_fun fun m ↦ by
    rw [show (m : ℝ) + (1 : ℝ) + 3 / 2 = (m : ℝ) + 5 / 2 by ring, pow_add, pow_mul]; ring

/-- Globally convergent Maclaurin series of `Real.struveH (-1) x` for all `x : ℝ`. -/
theorem hasSum_struveH_neg_one (x : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * (x / 2) ^ (2 * m) /
      (Real.Gamma ((m : ℝ) + 3 / 2) * Real.Gamma ((m : ℝ) + 1 / 2))) (struveH (-1) x) := by
  rw [struveH_neg_one_eq_realCore]
  exact (hasSum_realStruveHCore (-1) ((x / 2) ^ 2)).congr_fun fun m ↦ by
    rw [show (m : ℝ) + -1 + 3 / 2 = (m : ℝ) + 1 / 2 by ring, pow_mul]

/-- Origin vanishing `H_ν(0) = 0` for every real order `ν > -1`. -/
theorem struveH_zero_of_gt_neg_one {ν : ℝ} (hν : -1 < ν) : struveH ν 0 = 0 :=
  (hasSum_struveH ν le_rfl).unique (hasSum_zero.congr_fun fun m ↦ by
    rw [zero_div, zero_rpow (by linarith [m.cast_nonneg (α := ℝ)] : 2 * (m : ℝ) + ν + 1 ≠ 0),
      mul_zero, zero_div])

/-- Origin evaluation `H_0(0) = 0`. -/
@[simp, grind =]
theorem struveH_zero_zero : struveH 0 0 = 0 := struveH_zero_of_gt_neg_one (by norm_num)

/-- Origin evaluation `H_1(0) = 0`. -/
@[simp, grind =]
theorem struveH_one_zero : struveH 1 0 = 0 := struveH_zero_of_gt_neg_one (by norm_num)

/-- Origin evaluation `H_{-1}(0) = 2 / π`. -/
@[simp, grind =]
theorem struveH_neg_one_zero : struveH (-1) 0 = 2 / Real.pi := by
  have hgam : Gamma (3 / 2 : ℝ) * Gamma (1 / 2 : ℝ) = π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    calc 1 / 2 * √π * √π = (√π) ^ 2 / 2 := by ring
      _ = π / 2 := by rw [sq_sqrt pi_pos.le]
  rw [struveH_neg_one_eq_realCore, zero_div, sq, mul_zero, realStruveHCore_zero,
    show (-1 : ℝ) + 3 / 2 = 1 / 2 by ring, hgam, inv_div]

/-- Order-reflection identity `H_{-1}(x) = 2 / π - H_1(x)` on `ℝ` (DLMF 11.4.29). -/
theorem struveH_neg_one_eq (x : ℝ) : struveH (-1) x = 2 / Real.pi - struveH 1 x := by
  have hc := congrArg Complex.re (Complex.struveH_neg_one_eq (x : ℂ))
  simpa [struveH_def] using hc

/-- Oddness `H_0(-x) = -H_0(x)` of `Real.struveH 0`. -/
@[simp, grind =]
theorem struveH_zero_neg (x : ℝ) : struveH 0 (-x) = -struveH 0 x := by
  rw [struveH_zero_eq_mul_realCore, struveH_zero_eq_mul_realCore,
    show (-x / 2) ^ 2 = (x / 2) ^ 2 by ring]; ring

/-- `Real.struveH 0` is an odd function on `ℝ`. -/
theorem odd_struveH_zero : Function.Odd (struveH 0) := struveH_zero_neg

/-- Evenness `H_1(-x) = H_1(x)` of `Real.struveH 1`. -/
@[simp, grind =]
theorem struveH_one_neg (x : ℝ) : struveH 1 (-x) = struveH 1 x := by
  rw [struveH_one_eq_sq_mul_realCore, struveH_one_eq_sq_mul_realCore,
    show (-x / 2) ^ 2 = (x / 2) ^ 2 by ring]

/-- `Real.struveH 1` is an even function on `ℝ`. -/
theorem even_struveH_one : Function.Even (struveH 1) := struveH_one_neg

/-- Evenness `H_{-1}(-x) = H_{-1}(x)` of `Real.struveH (-1)`. -/
@[simp, grind =]
theorem struveH_neg_one_neg (x : ℝ) : struveH (-1) (-x) = struveH (-1) x := by
  rw [struveH_neg_one_eq, struveH_neg_one_eq, struveH_one_neg]

/-- `Real.struveH (-1)` is an even function on `ℝ`. -/
theorem even_struveH_neg_one : Function.Even (struveH (-1)) := struveH_neg_one_neg

/-- For every integer `n ≥ -1`, `Real.struveH n` is real-analytic at every `x : ℝ`. -/
theorem analyticAt_struveH_int_of_ge_neg_one {n : ℤ} (hn : -1 ≤ n) (x : ℝ) :
    AnalyticAt ℝ (struveH (n : ℝ)) x := by
  have heq : struveH (n : ℝ) = fun y : ℝ ↦ (Complex.struveH (n : ℂ) (y : ℂ)).re := by
    ext y; rw [struveH_def, Complex.ofReal_intCast]
  rw [heq]
  have hC : AnalyticAt ℝ (Complex.struveH (n : ℂ)) (x : ℂ) :=
    (Complex.analyticAt_struveH_int_of_ge_neg_one hn (x : ℂ)).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (hC.comp (Complex.ofRealCLM.analyticAt x))

/-- For every integer `n ≥ -1`, `Real.struveH n` is `C^∞`-smooth on all of `ℝ`. -/
theorem contDiff_struveH_int_of_ge_neg_one {n : ℤ} (hn : -1 ≤ n) :
    ContDiff ℝ ∞ (struveH (n : ℝ)) :=
  AnalyticOnNhd.contDiff fun x _ ↦ analyticAt_struveH_int_of_ge_neg_one hn x

/-- `Real.struveH 0` is `C^∞`-smooth on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_struveH_zero : ContDiff ℝ ∞ (struveH 0) :=
  AnalyticOnNhd.contDiff fun x _ ↦ by
    simpa using analyticAt_struveH_int_of_ge_neg_one (n := 0) (by omega) x

/-- `Real.struveH 1` is `C^∞`-smooth on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_struveH_one : ContDiff ℝ ∞ (struveH 1) :=
  AnalyticOnNhd.contDiff fun x _ ↦ by
    simpa using analyticAt_struveH_int_of_ge_neg_one (n := 1) (by omega) x

/-- `Real.struveH (-1)` is `C^∞`-smooth on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_struveH_neg_one : ContDiff ℝ ∞ (struveH (-1)) :=
  AnalyticOnNhd.contDiff fun x _ ↦ by
    simpa using analyticAt_struveH_int_of_ge_neg_one (n := -1) le_rfl x

/-- For every `ν : ℝ`, `Real.struveH ν` is `C^∞`-smooth on `(0, ∞)`. -/
@[fun_prop]
theorem contDiffOn_struveH_Ioi (ν : ℝ) : ContDiffOn ℝ ∞ (struveH ν) (Ioi 0) := by
  have hre : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (Complex.struveH (ν : ℂ) (x : ℂ)).re) (Ioi 0) :=
    fun x (hx : 0 < x) ↦
      ((Complex.reCLM.analyticAt _).comp
        (((Complex.analyticAt_struveH (ν : ℂ) (Complex.ofReal_mem_slitPlane.mpr hx)).restrictScalars
          ).comp (Complex.ofRealCLM.analyticAt x))).contDiffAt.contDiffWithinAt
  exact hre.congr fun x _ ↦ struveH_def ν x

/-- Global derivative `H_0'(x) = 2 / π - H_1(x)` for every `x : ℝ`. -/
theorem hasDerivAt_struveH_zero (x : ℝ) :
    HasDerivAt (struveH 0) (2 / Real.pi - struveH 1 x) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (Complex.hasDerivAt_struveH_zero (x : ℂ)).comp_ofReal
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_apply, Complex.reCLM_apply]; rw [struveH_def]; push_cast; rfl
  · dsimp only [Function.comp_apply, Complex.reCLM_apply]; simp [struveH_def]

/-- Global ladder derivative `(d/dx)[x * H_1(x)] = x * H_0(x)` for every `x : ℝ`. -/
theorem hasDerivAt_mul_struveH_one (x : ℝ) :
    HasDerivAt (fun y ↦ y * struveH 1 y) (x * struveH 0 x) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (Complex.hasDerivAt_mul_struveH_one (x : ℂ)).comp_ofReal
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [Complex.re_ofReal_mul, struveH_def]; push_cast; rfl
  · dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [Complex.re_ofReal_mul, struveH_def]; push_cast; rfl

/-- Derivative `H_1'(x) = H_0(x) - H_1(x) / x` for every `x ≠ 0`. -/
theorem hasDerivAt_struveH_one {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (struveH 1) (struveH 0 x - struveH 1 x / x) x := by
  have hd := ((hasDerivAt_id' x).inv hx).mul (hasDerivAt_mul_struveH_one x)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_ne_nhds hx] with y hy
    dsimp only [Pi.mul_apply, Pi.inv_apply]; rw [inv_mul_cancel_left₀ hy]
  · dsimp only [Pi.inv_apply]; field_simp [hx]; ring

/-- **Bessel–Struve primitive of `J_0`** (NIST DLMF 10.22.2): for every `x : ℝ`,
`(d/dx)[x * J_0(x) + (π * x / 2) * (J_1(x) * H_0(x) - J_0(x) * H_1(x))] = J_0(x)`. -/
theorem hasDerivAt_besselJ_struveH_primitive (x : ℝ) :
    HasDerivAt (fun y ↦ y * besselJ 0 y +
      (Real.pi * y / 2) * (besselJ 1 y * struveH 0 y - besselJ 0 y * struveH 1 y))
      (besselJ 0 x) x := by
  have hxJ0 := (hasDerivAt_id' x).mul (hasDerivAt_besselJ_zero x)
  have h1 := (hasDerivAt_mul_besselJ_one x).mul (hasDerivAt_struveH_zero x)
  have h2 := (hasDerivAt_besselJ_zero x).mul (hasDerivAt_mul_struveH_one x)
  have htot := hxJ0.add ((h1.sub h2).const_mul (Real.pi / 2))
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]; ring
  · field_simp [Real.pi_ne_zero]; ring

/-- **Definite Bessel–Struve antiderivative of `J_0`** on `a..b` (NIST DLMF 10.22.2). -/
theorem integral_besselJ_zero_eq_struveH (a b : ℝ) :
    ∫ x in a..b, besselJ 0 x =
      (b * besselJ 0 b +
        (Real.pi * b / 2) * (besselJ 1 b * struveH 0 b - besselJ 0 b * struveH 1 b)) -
      (a * besselJ 0 a +
        (Real.pi * a / 2) * (besselJ 1 a * struveH 0 a - besselJ 0 a * struveH 1 a)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_besselJ_struveH_primitive x)
    ((by simpa using continuous_besselJ_natCast 0 : Continuous (besselJ 0)).intervalIntegrable a b)

end Real

namespace Complex

/-- Along the real axis, `(Complex.struveH ν x).re` coincides with `Real.struveH ν x`. -/
@[simp, grind =]
theorem struveH_ofReal_re (ν x : ℝ) :
    (Complex.struveH (ν : ℂ) (x : ℂ)).re = Real.struveH ν x := by rfl

end Complex

end
