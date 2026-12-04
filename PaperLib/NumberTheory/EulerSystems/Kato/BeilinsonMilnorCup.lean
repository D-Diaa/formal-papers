/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import PaperLib.NumberTheory.EulerSystems.Kato.DedekindEtaSmoothing
public import PaperLib.NumberTheory.EulerSystems.Kato.JacobiThetaPeriodicity
public import PaperLib.NumberTheory.EulerSystems.Kato.SiegelUnitDistribution
public import PaperLib.NumberTheory.EulerSystems.Kato.SiegelUnitInvariance

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Skew-Symmetric Beilinson–Milnor Cup Cocycle, Tame Steinberg Symbols, and Weil Reciprocity

Formalizes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) the holomorphic
Dedekind–Rademacher $\Gamma_0(N)$ winding homomorphism, unconditional cusp valuations of Kato's
$c$-smoothed Siegel modular units (importing `DedekindEtaSmoothing`, `JacobiThetaPeriodicity`,
`SiegelUnitInvariance`, and `SiegelUnitDistribution` directly with zero external `Prop` callbacks),
the skew-symmetric Deligne–Beilinson Wronskian regulator cup 1-cocycle `beilinsonCupCocycle` on
$\Gamma_1(\mathrm{lcm}(M, L))$ satisfying Steinberg diagonal vanishing `{u, u} = 0` and explicit
off-diagonal non-vanishing `-8 ≠ 0` on $\Gamma_1(6)$, and Milnor's multiplicative/logarithmic tame
Steinberg symbol `tameSteinbergSymbol` with Weil's cuspidal residue reciprocity law (K. Kato,
*Astérisque* **295** (2004), §§1.2, 1.9 & Prop. 2.1; J. Milnor, *Introduction to Algebraic
$K$-Theory* (1971), §11; H. Rademacher, *J. Reine Angew. Math.* **167** (1932), 312–336;
A. A. Beilinson, *J. Soviet Math.* **30** (1985), 2036–2070).
-/

public section

noncomputable section

open CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup ModularForm
open _root_.UpperHalfPlane hiding I
open scoped Matrix MatrixGroups ModularForm Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonMilnorCup

/-! ### 1. Congruence Level Arithmetic, Divisibility Calibration, and Trigonometric Nonvanishing -/

private theorem coprime_six_and_level_of_coprime_six_mul {L c : ℕ} (hL : 2 ≤ L)
    (hcop : Nat.Coprime c (6 * L)) :
    1 ≤ c ∧ Nat.Coprime c 6 ∧ Nat.Coprime c L ∧ ¬ (L ∣ c) := by
  have hc1 : 1 ≤ c := by
    by_contra hc0
    have hcz : c = 0 := by omega
    rw [hcz, Nat.coprime_zero_left] at hcop
    omega
  have hcop6 : Nat.Coprime c 6 := Nat.coprime_iff_gcd_eq_one.mpr <| Nat.eq_one_of_dvd_one <|
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left c 6)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right c 6) L)
  have hcopL : Nat.Coprime c L := Nat.coprime_iff_gcd_eq_one.mpr <| Nat.eq_one_of_dvd_one <|
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left c L)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right c L) 6)
  refine ⟨hc1, hcop6, hcopL, fun hdvd ↦ ?_⟩
  have hle1 : L ≤ 1 :=
    Nat.le_of_dvd zero_lt_one (hcopL.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_refl L))
  omega

private theorem natCast_div_twelve_eq_div {c : ℕ} (hc : 1 ≤ c)
    (hdvd : (12 : ℤ) ∣ ((c : ℤ) ^ 2 - 1)) :
    (((c ^ 2 - 1) / 12 : ℕ) : ℝ) = ((c : ℝ) ^ 2 - 1) / 12 ∧
      (((c ^ 2 - 1) / 12 : ℕ) : ℂ) = ((c : ℂ) ^ 2 - 1) / 12 := by
  obtain ⟨k, hk⟩ := hdvd
  have hc_sq : 1 ≤ c ^ 2 := by nlinarith
  have hk_eq : ((c ^ 2 - 1 : ℕ) : ℤ) = 12 * k := by
    rw [Int.ofNat_sub hc_sq, Nat.cast_pow, Nat.cast_one, hk]
  have hreal_sub : ((c ^ 2 - 1 : ℕ) : ℝ) = (c : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub hc_sq, Nat.cast_pow, Nat.cast_one]
  have hreal_mul : ((c ^ 2 - 1 : ℕ) : ℝ) = 12 * (k.toNat : ℝ) := by exact_mod_cast (by omega :
    c ^ 2 - 1 = 12 * k.toNat)
  have hreal : (((c ^ 2 - 1) / 12 : ℕ) : ℝ) = ((c : ℝ) ^ 2 - 1) / 12 := by
    rw [show (c ^ 2 - 1) / 12 = k.toNat by omega]
    linarith
  exact ⟨hreal, by simpa using congrArg (Complex.ofReal : ℝ → ℂ) hreal⟩

/-- Nonvanishing of Kato's trigonometric Fourier–Jacobi leading constant at `∞` for `2 ≤ L` and
`Nat.Coprime c (6 * L)`. -/
theorem siegel_trigonometric_cusp_const_ne_zero {L c : ℕ} (hL : 2 ≤ L)
    (hcop : Nat.Coprime c (6 * L)) :
    (((2 * Real.sin (Real.pi / (L : ℝ)) : ℂ) ^ (c ^ 2)) /
      (2 * Real.sin (Real.pi * (c : ℝ) / (L : ℝ)) : ℂ)) ≠ 0 := by
  obtain ⟨_, _, _, hndvd⟩ := coprime_six_and_level_of_coprime_six_mul hL hcop
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL_ge : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hsin_num_pos : 0 < Real.sin (Real.pi / (L : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hL_pos)
      ((div_lt_iff₀ hL_pos).mpr (by nlinarith [Real.pi_pos]))
  have hnum_ne : ((2 * Real.sin (Real.pi / (L : ℝ)) : ℂ) ^ (c ^ 2)) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hsin_num_pos.ne'))
  have hsin_den_ne : Real.sin (Real.pi * (c : ℝ) / (L : ℝ)) ≠ 0 := fun hzero ↦ by
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hzero
    have hm' : (m : ℝ) * Real.pi * (L : ℝ) = Real.pi * (c : ℝ) := (eq_div_iff hL_pos.ne').mp hm
    have hcancel := mul_right_cancel₀ Real.pi_ne_zero
      (show (m : ℝ) * (L : ℝ) * Real.pi = (c : ℝ) * Real.pi by linarith)
    have hcast_eq : ((m * (L : ℤ) : ℤ) : ℝ) = ((c : ℤ) : ℝ) := by
      push_cast
      linarith
    exact hndvd (Int.ofNat_dvd.mp ⟨m, by linarith [Int.cast_inj.mp hcast_eq]⟩)
  exact div_ne_zero hnum_ne (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hsin_den_ne))

private theorem gamma1_dvd_mul {M : ℕ} {γ₁ γ₂ : SL(2, ℤ)}
    (h10_1 : (M : ℤ) ∣ γ₁.1 1 0) (h11_1 : (M : ℤ) ∣ (γ₁.1 1 1 - 1))
    (h10_2 : (M : ℤ) ∣ γ₂.1 1 0) (h11_2 : (M : ℤ) ∣ (γ₂.1 1 1 - 1)) :
    (M : ℤ) ∣ (γ₁ * γ₂).1 1 0 ∧ (M : ℤ) ∣ ((γ₁ * γ₂).1 1 1 - 1) := by
  have hmul10 : (γ₁ * γ₂).1 1 0 = γ₁.1 1 0 * γ₂.1 0 0 + γ₁.1 1 1 * γ₂.1 1 0 := by
    change (γ₁.1 * γ₂.1) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hmul11 : (γ₁ * γ₂).1 1 1 - 1 =
      γ₁.1 1 0 * γ₂.1 0 1 + (γ₁.1 1 1 - 1) * γ₂.1 1 1 + (γ₂.1 1 1 - 1) := by
    change (γ₁.1 * γ₂.1) 1 1 - 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  exact ⟨hmul10 ▸ dvd_add (dvd_mul_of_dvd_left h10_1 _) (dvd_mul_of_dvd_right h10_2 _),
    hmul11 ▸ dvd_add
      (dvd_add (dvd_mul_of_dvd_left h10_1 _) (dvd_mul_of_dvd_left h11_1 _)) h11_2⟩

private theorem lcm_two_le_and_intCast_dvd_iff {M L : ℕ} (hM : 2 ≤ M) (hL : 2 ≤ L) (x : ℤ) :
    2 ≤ Nat.lcm M L ∧ (((M : ℤ) ∣ x ∧ (L : ℤ) ∣ x) ↔ ((Nat.lcm M L : ℕ) : ℤ) ∣ x) :=
  ⟨le_trans hM (Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_left M L)),
    ⟨fun ⟨hMx, hLx⟩ ↦ Int.natCast_dvd.mpr
      (Nat.lcm_dvd (Int.natCast_dvd.mp hMx) (Int.natCast_dvd.mp hLx)),
    fun hlcm ↦ ⟨dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left M L)) hlcm,
      dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right M L)) hlcm⟩⟩⟩

/-! ### 2. Holomorphic Dedekind Log-Discriminant Branch on $\mathbb{H}$ -/

/-- **Holomorphic Dedekind Log-Discriminant Branch**: for $\tau \in \mathbb{H}$,
$\mathrm{logDiscriminant}(\tau) = 2 \pi i \tau + 24 \sum_{n=0}^{\infty} \log(1 - q^{n+1})$. -/
def logDiscriminant (τ : ℍ) : ℂ :=
  2 * Real.pi * Complex.I * (τ : ℂ) + 24 * ∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n τ)

/-- **Exponential Identity for `logDiscriminant`**: $\exp(\mathrm{logDiscriminant}(\tau)) =
\Delta(\tau)$ for all $\tau \in \mathbb{H}$. -/
@[scoped simp]
theorem exp_logDiscriminant (τ : ℍ) :
    Complex.exp (logDiscriminant τ) = CuspForm.discriminant τ := by
  have hsum : Summable fun n : ℕ ↦ Complex.log (1 - ModularForm.eta_q n τ) :=
    (Complex.summable_log_one_add_of_summable (ModularForm.summable_eta_q τ).of_norm).congr
      fun n ↦ by rw [sub_eq_add_neg]
  unfold logDiscriminant
  rw [Complex.exp_add]
  have h24 : (24 : ℂ) * (∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n τ)) =
      (24 : ℕ) * (∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n τ)) := by norm_num
  rw [h24, Complex.exp_nat_mul,
    Complex.cexp_tsum_eq_tprod (fun n ↦ ModularForm.one_sub_eta_q_ne_zero n τ.2) hsum]
  change Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) *
      (∏' n : ℕ, (1 - ModularForm.eta_q n τ)) ^ 24 = ModularForm.discriminant τ
  rw [ModularForm.discriminant_eq_q_prod τ]
  have hq : Periodic.qParam 1 (τ : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) := by
    simp [Periodic.qParam]
  rw [hq, (ModularForm.multipliableLocallyUniformlyOn_eta.multipliable τ.2).tprod_pow 24]

private theorem norm_eta_q_eq (n : ℕ) (τ : ℍ) :
    ‖ModularForm.eta_q n τ‖ = Real.exp (-2 * Real.pi * ((n : ℝ) + 1) * τ.im) := by
  rw [ModularForm.eta_q_eq_cexp, Complex.norm_exp]
  congr 1
  have hmul : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ) =
      ((2 * Real.pi * ((n : ℝ) + 1) : ℝ) : ℂ) * (Complex.I * (τ : ℂ)) := by
    push_cast
    ring
  rw [hmul, Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
    show (τ : ℂ).im = τ.im from rfl]
  ring

private theorem continuous_log_one_sub_eta_q (n : ℕ) :
    Continuous fun τ : ℍ ↦ Complex.log (1 - ModularForm.eta_q n τ) := by
  rw [continuous_iff_continuousAt]
  intro τ
  have hexp := Complex.continuous_exp.comp
    ((continuous_const (y := 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1))).mul
      UpperHalfPlane.continuous_coe)
  have hg : Continuous fun w : ℍ ↦ 1 - ModularForm.eta_q n w :=
    continuous_const.sub (hexp.congr fun w ↦ (ModularForm.eta_q_eq_cexp n w).symm)
  have hnorm_lt : ‖ModularForm.eta_q n τ‖ < 1 := by
    rw [norm_eta_q_eq, Real.exp_lt_one_iff]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    nlinarith [mul_pos (mul_pos Real.pi_pos hn) τ.im_pos]
  have hslit : 1 - ModularForm.eta_q n τ ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by simpa using hnorm_lt)
  exact ContinuousAt.comp (g := Complex.log) (f := fun w : ℍ ↦ 1 - ModularForm.eta_q n w)
    (continuousAt_clog hslit) hg.continuousAt

/-- **Global Continuity of `logDiscriminant`**: `logDiscriminant : ℍ → ℂ` is continuous on the
entire upper half-plane. -/
theorem continuous_logDiscriminant : Continuous logDiscriminant := by
  unfold logDiscriminant
  refine (continuous_const.mul UpperHalfPlane.continuous_coe).add (continuous_const.mul ?_)
  rw [continuous_iff_continuousAt]
  intro τ₀
  let b : ℝ := τ₀.im / 2
  have hb : 0 < b := half_pos τ₀.im_pos
  let r : ℝ := Real.exp (-2 * Real.pi * b)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hb])
  let C : ℝ := r * (1 - r)⁻¹ / 2 + 1
  have hbound : ∀ (n : ℕ) (x : ℍ), x ∈ {τ : ℍ | b < τ.im} →
      ‖Complex.log (1 - ModularForm.eta_q n x)‖ ≤ C * r ^ (n + 1) := fun n x hx_im ↦ by
    have hnorm_le_rn : ‖ModularForm.eta_q n x‖ ≤ r ^ (n + 1) := by
      rw [norm_eta_q_eq, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hn1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
        push_cast
        ring
      rw [hn1]
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hx_gt : b < x.im := hx_im
      nlinarith [mul_pos Real.pi_pos hn_pos, hx_gt]
    have hqn_le_r : ‖ModularForm.eta_q n x‖ ≤ r := hnorm_le_rn.trans
      ((pow_le_pow_of_le_one hr_pos.le hr_lt.le (Nat.succ_pos n)).trans (pow_one r).le)
    have hlog := Complex.norm_log_one_add_le
      ((norm_neg (ModularForm.eta_q n x)).symm ▸ lt_of_le_of_lt hqn_le_r hr_lt)
    rw [norm_neg, ← sub_eq_add_neg] at hlog
    set qn : ℝ := ‖ModularForm.eta_q n x‖
    have hmul1 : qn * (1 - qn)⁻¹ ≤ r * (1 - r)⁻¹ :=
      mul_le_mul hqn_le_r (inv_anti₀ (sub_pos.mpr hr_lt) (by linarith))
        (inv_nonneg.mpr (by linarith)) hr_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 (norm_nonneg (ModularForm.eta_q n x))
    calc ‖Complex.log (1 - ModularForm.eta_q n x)‖
        ≤ qn ^ 2 * (1 - qn)⁻¹ / 2 + qn := hlog
      _ ≤ (r * (1 - r)⁻¹ / 2) * qn + qn := by linarith
      _ = C * qn := by ring
      _ ≤ C * r ^ (n + 1) := mul_le_mul_of_nonneg_left hnorm_le_rn (by positivity)
  have hu_sum : Summable fun n : ℕ ↦ C * r ^ (n + 1) :=
    ((summable_geometric_of_lt_one hr_pos.le hr_lt).comp_injective Nat.succ_injective).mul_left C
  exact (continuousOn_tsum (fun n ↦ (continuous_log_one_sub_eta_q n).continuousOn)
    hu_sum hbound).continuousAt
      ((isOpen_lt continuous_const UpperHalfPlane.continuous_im).mem_nhds (half_lt_self τ₀.im_pos))

private theorem logDiscriminant_vadd_int (m : ℤ) (τ : ℍ) :
    logDiscriminant ((m : ℝ) +ᵥ τ) = logDiscriminant τ + 2 * Real.pi * Complex.I * (m : ℂ) := by
  unfold logDiscriminant
  have hcoe : (((m : ℝ) +ᵥ τ : ℍ) : ℂ) = (m : ℂ) + (τ : ℂ) := by
    rw [UpperHalfPlane.coe_vadd, Complex.ofReal_intCast]
  have heta : ∀ n : ℕ, ModularForm.eta_q n (((m : ℝ) +ᵥ τ : ℍ) : ℂ) =
      ModularForm.eta_q n (τ : ℂ) := fun n ↦ by
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp, hcoe]
    have hexp_arg : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) * ((m : ℂ) + (τ : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) * (τ : ℂ) +
          ((((n : ℤ) + 1) * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hexp_arg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [tsum_congr fun n ↦ by rw [heta n], hcoe]
  ring

/-- Action of `ModularGroup.T` on `logDiscriminant`:
$\mathrm{logDiscriminant}(T \cdot \tau) = \mathrm{logDiscriminant}(\tau) + 2 \pi i$. -/
@[scoped simp]
theorem logDiscriminant_T_smul (τ : ℍ) :
    logDiscriminant (ModularGroup.T • τ) = logDiscriminant τ + 2 * Real.pi * Complex.I := by
  rw [UpperHalfPlane.modular_T_smul]
  simpa using logDiscriminant_vadd_int 1 τ

/-- Action of integer powers `ModularGroup.T ^ m` on `logDiscriminant`. -/
theorem logDiscriminant_T_zpow_smul (m : ℤ) (τ : ℍ) :
    logDiscriminant ((ModularGroup.T ^ m) • τ) =
      logDiscriminant τ + 2 * Real.pi * Complex.I * (m : ℂ) := by
  rw [UpperHalfPlane.modular_T_zpow_smul]
  exact logDiscriminant_vadd_int m τ

/-! ### 3. Level-$N$ Dedekind–Rademacher Ratio Logarithm and $\Gamma_0(N)$ Winding Homomorphism -/

/-- Positive integer homothety `τ ↦ N τ` on the upper half-plane $\mathbb{H}$. -/
def scaleUpperHalfPlane (N : ℕ) (hN : 0 < N) (τ : ℍ) : ℍ :=
  ⟨(N : ℂ) * (τ : ℂ), by
    have him : ((N : ℂ) * (τ : ℂ)).im = (N : ℝ) * τ.im := by simp
    exact him ▸ mul_pos (Nat.cast_pos.mpr hN) τ.im_pos⟩

private theorem coe_scaleUpperHalfPlane (N : ℕ) (hN : 0 < N) (τ : ℍ) :
    (scaleUpperHalfPlane N hN τ : ℂ) = (N : ℂ) * (τ : ℂ) := by
  unfold scaleUpperHalfPlane
  rfl

/-- Continuity of `scaleUpperHalfPlane N hN : ℍ → ℍ`. -/
theorem continuous_scaleUpperHalfPlane (N : ℕ) (hN : 0 < N) :
    Continuous (scaleUpperHalfPlane N hN) := by
  unfold scaleUpperHalfPlane
  exact (continuous_const.mul UpperHalfPlane.continuous_coe).upperHalfPlaneMk _

private theorem discriminant_smul_eq (g : SL(2, ℤ)) (τ : ℍ) :
    CuspForm.discriminant (g • τ) =
      (((g 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((g 1 1 : ℤ) : ℂ)) ^ (12 : ℤ) *
        CuspForm.discriminant τ :=
  (ModularForm.slash_action_eq'_iff 12 ModularForm.discriminant g τ).mp <| congrFun
    (SlashInvariantForm.slash_action_generators_SL2Z
      ModularForm.discriminant_S_invariant ModularForm.discriminant_T_invariant g) τ

/-- **$\Gamma_0(N)$-Invariance of the Discriminant Quotient**: for every $N \ge 1$ and
$\gamma \in \Gamma_0(N)$, $\Delta(N (\gamma \cdot \tau)) / \Delta(\gamma \cdot \tau) =
\Delta(N \tau) / \Delta(\tau)$. -/
theorem discriminant_scale_div_gamma0_invariant {N : ℕ} (hN : 0 < N) {γ : SL(2, ℤ)}
    (hγ : (N : ℤ) ∣ γ.1 1 0) (τ : ℍ) :
    CuspForm.discriminant (scaleUpperHalfPlane N hN (γ • τ)) / CuspForm.discriminant (γ • τ) =
      CuspForm.discriminant (scaleUpperHalfPlane N hN τ) / CuspForm.discriminant τ := by
  obtain ⟨k, hk⟩ := hγ
  let γ' : SL(2, ℤ) := ⟨Matrix.of ![![γ.1 0 0, (N : ℤ) * γ.1 0 1], ![k, γ.1 1 1]], by
    rw [Matrix.det_fin_two_of]
    have hd := γ.2
    rw [Matrix.det_fin_two] at hd
    linear_combination hd + γ.1 0 1 * hk⟩
  have hsmul : ∀ (g : SL(2, ℤ)) (z : ℍ), ((g • z : ℍ) : ℂ) =
      (((g.1 0 0 : ℤ) : ℂ) * (z : ℂ) + ((g.1 0 1 : ℤ) : ℂ)) /
        (((g.1 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g.1 1 1 : ℤ) : ℂ)) := fun g z ↦ by
    rw [UpperHalfPlane.specialLinearGroup_apply, UpperHalfPlane.coe_mk]
    simp
  have hk_c : ((γ.1 1 0 : ℤ) : ℂ) = (N : ℂ) * (k : ℂ) := by exact_mod_cast hk
  have hscale : scaleUpperHalfPlane N hN (γ • τ) = γ' • scaleUpperHalfPlane N hN τ := by
    ext
    rw [coe_scaleUpperHalfPlane, hsmul, hsmul, coe_scaleUpperHalfPlane]
    simp only [γ', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.cast_mul, Int.cast_natCast]
    rw [hk_c]
    ring
  rw [hscale, discriminant_smul_eq γ' (scaleUpperHalfPlane N hN τ), discriminant_smul_eq γ τ]
  have hden_eq : (((γ' 1 0 : ℤ) : ℂ) * (scaleUpperHalfPlane N hN τ : ℂ) + ((γ' 1 1 : ℤ) : ℂ)) =
      (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) := by
    rw [coe_scaleUpperHalfPlane]
    change (k : ℂ) * ((N : ℂ) * (τ : ℂ)) + ((γ.1 1 1 : ℤ) : ℂ) =
      ((γ.1 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ.1 1 1 : ℤ) : ℂ)
    rw [hk_c]
    ring
  rw [hden_eq]
  exact mul_div_mul_left _ _ fun h0 ↦ ModularForm.discriminant_ne_zero (γ • τ)
    (show CuspForm.discriminant (γ • τ) = 0 by rw [discriminant_smul_eq γ τ, h0, zero_mul])

/-- **Continuous Dedekind–Rademacher Ratio Logarithm Branch**: for $N > 0$,
$F_N(\tau) = \frac{\mathrm{logDiscriminant}(N \tau) - \mathrm{logDiscriminant}(\tau)}{2 \pi i}$
(with $F_0(\tau) = 0$). -/
def dedekindRatioBranch (N : ℕ) (τ : ℍ) : ℂ :=
  if hN : 0 < N then
    (logDiscriminant (scaleUpperHalfPlane N hN τ) - logDiscriminant τ) /
      (2 * Real.pi * Complex.I)
  else 0

/-- Continuity of `dedekindRatioBranch N : ℍ → ℂ` for every $N \in \mathbb{N}$. -/
theorem continuous_dedekindRatioBranch (N : ℕ) : Continuous (dedekindRatioBranch N) := by
  unfold dedekindRatioBranch
  split_ifs with hN
  · exact ((continuous_logDiscriminant.comp (continuous_scaleUpperHalfPlane N hN)).sub
      continuous_logDiscriminant).div_const _
  · exact continuous_const

private theorem two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- Exponential identity $\exp(2 \pi i F_N(\tau)) = \Delta(N \tau) / \Delta(\tau)$ for $N > 0$. -/
theorem exp_two_pi_I_mul_dedekindRatioBranch {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    Complex.exp (2 * Real.pi * Complex.I * dedekindRatioBranch N τ) =
      CuspForm.discriminant (scaleUpperHalfPlane N hN τ) / CuspForm.discriminant τ := by
  have hbranch : 2 * Real.pi * Complex.I * dedekindRatioBranch N τ =
      logDiscriminant (scaleUpperHalfPlane N hN τ) - logDiscriminant τ := by
    unfold dedekindRatioBranch
    simp only [hN, ↓reduceDIte]
    exact mul_div_cancel₀ _ two_pi_I_ne_zero
  rw [hbranch, Complex.exp_sub, exp_logDiscriminant, exp_logDiscriminant]

/-- Translation period shift $F_N(T \cdot \tau) = F_N(\tau) + (N - 1)$ for $N > 0$. -/
theorem dedekindRatioBranch_T_smul {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    dedekindRatioBranch N (ModularGroup.T • τ) = dedekindRatioBranch N τ + ((N : ℂ) - 1) := by
  have hscale_T : scaleUpperHalfPlane N hN (ModularGroup.T • τ) =
      ((N : ℤ) : ℝ) +ᵥ scaleUpperHalfPlane N hN τ := by
    ext
    rw [coe_scaleUpperHalfPlane, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd,
      UpperHalfPlane.coe_vadd, coe_scaleUpperHalfPlane, Complex.ofReal_one, Complex.ofReal_intCast,
      Int.cast_natCast]
    ring
  unfold dedekindRatioBranch
  simp only [hN, ↓reduceDIte]
  rw [hscale_T, logDiscriminant_vadd_int (N : ℤ) (scaleUpperHalfPlane N hN τ),
    logDiscriminant_T_smul τ, Int.cast_natCast]
  field_simp [two_pi_I_ne_zero]
  ring

private theorem isLocallyConstant_of_continuous_int_valued {X : Type*} [TopologicalSpace X]
    {g : X → ℂ} (hcont : Continuous g) (hint : ∀ x : X, ∃ n : ℤ, g x = (n : ℂ)) :
    IsLocallyConstant g := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x₀
  obtain ⟨n₀, hn₀⟩ := hint x₀
  filter_upwards [hcont.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds (g x₀) (by norm_num : (0 : ℝ) < 1 / 2))] with x hx
  obtain ⟨n, hn⟩ := hint x
  have hdist : ‖g x - g x₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  rw [hn, hn₀, ← Int.cast_sub, Complex.norm_intCast] at hdist
  have habs_lt : |(n - n₀ : ℝ)| < 1 := lt_trans (by exact_mod_cast hdist) (by norm_num)
  have habs_z : |(n - n₀ : ℤ)| < 1 := by exact_mod_cast habs_lt
  rw [abs_lt] at habs_z
  rw [hn, hn₀, show n = n₀ by omega]

/-- **Integer Constancy of the $\Gamma_0(N)$ Dedekind–Rademacher Period Shift**: for every
$N \ge 1$ and $\gamma \in \Gamma_0(N)$, $F_N(\gamma \cdot \tau) - F_N(\tau)$ is an integer
constant independent of $\tau \in \mathbb{H}$. -/
theorem dedekindRatioBranch_sub_const_of_dvd {N : ℕ} (hN : 1 ≤ N) {γ : SL(2, ℤ)}
    (hγ : (N : ℤ) ∣ γ.1 1 0) :
    (∀ τ₁ τ₂ : ℍ, dedekindRatioBranch N (γ • τ₁) - dedekindRatioBranch N τ₁ =
        dedekindRatioBranch N (γ • τ₂) - dedekindRatioBranch N τ₂) ∧
      ∃ n : ℤ, ∀ τ : ℍ, dedekindRatioBranch N (γ • τ) - dedekindRatioBranch N τ = (n : ℂ) := by
  have hN_pos : 0 < N := by omega
  let diffFun : ℍ → ℂ := fun τ ↦ dedekindRatioBranch N (γ • τ) - dedekindRatioBranch N τ
  have hsmul_cont : Continuous fun τ : ℍ ↦ γ • τ := by
    change Continuous fun τ : ℍ ↦ (Matrix.GeneralLinearGroup.map (algebraMap ℤ ℝ) γ.toGL) • τ
    exact continuous_const_smul _
  have hdiff_cont : Continuous diffFun :=
    ((continuous_dedekindRatioBranch N).comp hsmul_cont).sub (continuous_dedekindRatioBranch N)
  have hint_pt : ∀ τ : ℍ, ∃ n : ℤ, diffFun τ = (n : ℂ) := fun τ ↦ by
    have hsub : 2 * Real.pi * Complex.I * diffFun τ =
        2 * Real.pi * Complex.I * dedekindRatioBranch N (γ • τ) -
          2 * Real.pi * Complex.I * dedekindRatioBranch N τ := by
      dsimp [diffFun]
      ring
    have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * diffFun τ) = 1 := by
      rw [hsub, Complex.exp_sub, exp_two_pi_I_mul_dedekindRatioBranch hN_pos (γ • τ),
        exp_two_pi_I_mul_dedekindRatioBranch hN_pos τ,
        discriminant_scale_div_gamma0_invariant hN_pos hγ τ]
      exact div_self (div_ne_zero
        (ModularForm.discriminant_ne_zero (scaleUpperHalfPlane N hN_pos τ))
        (ModularForm.discriminant_ne_zero τ))
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp_eq
    exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination hn)⟩
  have hconst : ∀ τ₁ τ₂ : ℍ, diffFun τ₁ = diffFun τ₂ := fun τ₁ τ₂ ↦
    (isLocallyConstant_of_continuous_int_valued hdiff_cont hint_pt).apply_eq_of_preconnectedSpace
      τ₁ τ₂
  obtain ⟨n₀, hn₀⟩ := hint_pt UpperHalfPlane.I
  exact ⟨hconst, ⟨n₀, fun τ ↦ (hconst τ UpperHalfPlane.I).trans hn₀⟩⟩

/-- **Normalized Dedekind–Rademacher Parabolic Cusp-Winding Cocycle**:
$\omega_N(\gamma) = \frac{F_N(\gamma \cdot i) - F_N(i)}{N - 1} \in \mathbb{C}$. -/
def parabolicWindingCocycle (N : ℕ) (γ : SL(2, ℤ)) : ℂ :=
  (dedekindRatioBranch N (γ • UpperHalfPlane.I) - dedekindRatioBranch N UpperHalfPlane.I) /
    ((N : ℂ) - 1)

/-- Identity vanishing `parabolicWindingCocycle N 1 = 0`. -/
@[scoped simp]
theorem parabolicWindingCocycle_one (N : ℕ) : parabolicWindingCocycle N 1 = 0 := by
  unfold parabolicWindingCocycle
  rw [one_smul, sub_self, zero_div]

/-- Exact parabolic normalization `parabolicWindingCocycle N ModularGroup.T = 1` for $N \ge 2$. -/
@[scoped simp]
theorem parabolicWindingCocycle_T {N : ℕ} (hN : 2 ≤ N) :
    parabolicWindingCocycle N ModularGroup.T = 1 := by
  have hN_sub_ne : ((N : ℂ) - 1) ≠ 0 := fun h0 ↦ by
    have hge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [show (N : ℝ) - 1 = 0 by simpa using congrArg Complex.re h0]
  unfold parabolicWindingCocycle
  rw [dedekindRatioBranch_T_smul (by omega) UpperHalfPlane.I, add_sub_cancel_left]
  exact div_self hN_sub_ne

/-- **Homomorphism Additivity of `parabolicWindingCocycle` on $\Gamma_0(N)$**: whenever $N \ge 1$
and $N \mid (\gamma_1)_{1,0}$, $\omega_N(\gamma_1 \gamma_2) = \omega_N(\gamma_1) +
\omega_N(\gamma_2)$. -/
theorem parabolicWindingCocycle_mul_of_dvd {N : ℕ} (hN : 1 ≤ N) {γ₁ γ₂ : SL(2, ℤ)}
    (hγ₁ : (N : ℤ) ∣ γ₁.1 1 0) :
    parabolicWindingCocycle N (γ₁ * γ₂) =
      parabolicWindingCocycle N γ₁ + parabolicWindingCocycle N γ₂ := by
  have hshift := (dedekindRatioBranch_sub_const_of_dvd hN hγ₁).1 (γ₂ • UpperHalfPlane.I)
    UpperHalfPlane.I
  unfold parabolicWindingCocycle
  rw [mul_smul]
  have hnum : dedekindRatioBranch N (γ₁ • (γ₂ • UpperHalfPlane.I)) -
      dedekindRatioBranch N UpperHalfPlane.I =
      (dedekindRatioBranch N (γ₁ • (γ₂ • UpperHalfPlane.I)) -
        dedekindRatioBranch N (γ₂ • UpperHalfPlane.I)) +
      (dedekindRatioBranch N (γ₂ • UpperHalfPlane.I) -
        dedekindRatioBranch N UpperHalfPlane.I) := by ring
  rw [hnum, hshift, add_div]

private theorem parabolicWindingCocycle_pow_of_dvd {N : ℕ} (hN : 1 ≤ N) {γ : SL(2, ℤ)}
    (hγ : (N : ℤ) ∣ γ.1 1 0) (m : ℕ) :
    parabolicWindingCocycle N (γ ^ m) = (m : ℂ) * parabolicWindingCocycle N γ := by
  induction m with
  | zero => rw [pow_zero, parabolicWindingCocycle_one, Nat.cast_zero, zero_mul]
  | succ m ih =>
    rw [pow_succ', parabolicWindingCocycle_mul_of_dvd hN hγ, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Integer-power evaluation `parabolicWindingCocycle N (ModularGroup.T ^ m) = m` for $N \ge 2$. -/
theorem parabolicWindingCocycle_T_zpow {N : ℕ} (hN : 2 ≤ N) (m : ℤ) :
    parabolicWindingCocycle N (ModularGroup.T ^ m) = (m : ℂ) := by
  have hN1 : 1 ≤ N := by omega
  have hT_dvd : (N : ℤ) ∣ ModularGroup.T.1 1 0 := dvd_zero (N : ℤ)
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, parabolicWindingCocycle_pow_of_dvd hN1 hT_dvd k,
      parabolicWindingCocycle_T hN, mul_one, Int.cast_natCast]
  · have hneg_dvd : (N : ℤ) ∣ (ModularGroup.T ^ (-(k : ℤ))).1 1 0 := by
      rw [ModularGroup.coe_T_zpow]
      exact dvd_zero (N : ℤ)
    have hprod : ModularGroup.T ^ (-(k : ℤ)) * ModularGroup.T ^ k = 1 := by group
    have hmul := parabolicWindingCocycle_mul_of_dvd hN1 (γ₂ := ModularGroup.T ^ k) hneg_dvd
    rw [hprod, parabolicWindingCocycle_one, parabolicWindingCocycle_pow_of_dvd hN1 hT_dvd k,
      parabolicWindingCocycle_T hN, mul_one] at hmul
    rw [Int.cast_neg, Int.cast_natCast]
    linear_combination hmul.symm

/-- **Elliptic / Finite-Order Vanishing**: every finite-order element of $\Gamma_0(N)$ ($N \ge 1$)
lies in the kernel of `parabolicWindingCocycle N`. -/
theorem parabolicWindingCocycle_torsion_zero {N : ℕ} (hN : 1 ≤ N) {γ : SL(2, ℤ)}
    (hγ : (N : ℤ) ∣ γ.1 1 0) {m : ℕ} (hm : 1 ≤ m) (hpow : γ ^ m = 1) :
    parabolicWindingCocycle N γ = 0 := by
  have hmul : (m : ℂ) * parabolicWindingCocycle N γ = 0 := by
    rw [← parabolicWindingCocycle_pow_of_dvd hN hγ m, hpow, parabolicWindingCocycle_one]
  exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- Bundled additive group homomorphism on `Additive (CongruenceSubgroup.Gamma0 N)` induced by
`parabolicWindingCocycle N` for $N \ge 1$. -/
def gamma0ParabolicHom (N : ℕ) (hN : 1 ≤ N) : Additive (CongruenceSubgroup.Gamma0 N) →+ ℂ where
  toFun g := parabolicWindingCocycle N (Additive.toMul g).1
  map_zero' := parabolicWindingCocycle_one N
  map_add' g₁ g₂ := by
    have hmem : (Additive.toMul g₁).1 ∈ CongruenceSubgroup.Gamma0 N := (Additive.toMul g₁).2
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hmem
    exact parabolicWindingCocycle_mul_of_dvd hN hmem

/-- Normalization of `gamma0ParabolicHom N` on `ModularGroup.T ∈ Gamma0 N` for $N \ge 2$. -/
theorem gamma0ParabolicHom_T {N : ℕ} (hN : 2 ≤ N) :
    gamma0ParabolicHom N (by omega) (Additive.ofMul ⟨ModularGroup.T,
      (CongruenceSubgroup.Gamma0_mem).mpr (by simp [ModularGroup.coe_T])⟩) = 1 := by
  unfold gamma0ParabolicHom
  exact parabolicWindingCocycle_T hN

/-! ### 4. Asymptotic Cusp Logarithmic Valuation and Raabe–Bernoulli $B_2$ Calibration -/

/-- **Asymptotic Cusp Logarithmic Growth Functional**:
$\mathrm{cuspLogGrowth}(u) = \lim_{\mathrm{Im}(\tau) \to +\infty}
\frac{-\log \|u(\tau)\|}{2 \pi \mathrm{Im}(\tau)} \in \mathbb{R}$. -/
def cuspLogGrowth (u : ℍ → ℂ) : ℝ :=
  Filter.limUnder UpperHalfPlane.atImInfty (fun τ : ℍ ↦ -Real.log ‖u τ‖ / (2 * Real.pi * τ.im))

/-- Exact evaluation `cuspLogGrowth u = α` whenever $u(\tau) / \exp(2 \pi i \alpha \tau) \to C \ne
0$ along `UpperHalfPlane.atImInfty`. -/
theorem cuspLogGrowth_eq_of_tendsto_div_exp {u : ℍ → ℂ} {α : ℝ} {C : ℂ} (hC : C ≠ 0)
    (htend : Filter.Tendsto (fun τ : ℍ ↦
      u τ / Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (τ : ℂ)))
      UpperHalfPlane.atImInfty (𝓝 C)) : cuspLogGrowth u = α := by
  have hnorm_C_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have hnorm_tend : Filter.Tendsto (fun τ : ℍ ↦ ‖u τ‖ * Real.exp (2 * Real.pi * α * τ.im))
      UpperHalfPlane.atImInfty (𝓝 ‖C‖) := by
    refine ((continuous_norm.tendsto C).comp htend).congr fun τ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [norm_div, Complex.norm_exp]
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (τ : ℂ) =
        ((2 * Real.pi * α : ℝ) : ℂ) * (Complex.I * (τ : ℂ)) := by
      push_cast
      ring
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (τ : ℂ)).re =
        -2 * Real.pi * α * τ.im := by
      rw [hmul, Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
        show (τ : ℂ).im = τ.im from rfl]
      ring
    rw [hre, div_eq_mul_inv, ← Real.exp_neg]
    ring_nf
  have hquot_zero := ((Real.continuousAt_log hnorm_C_pos.ne').tendsto.comp hnorm_tend).mul
    (tendsto_inv_atTop_zero.comp
      (Filter.tendsto_comap.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi)))
  rw [mul_zero] at hquot_zero
  have htarget := tendsto_const_nhds (x := α).sub hquot_zero
  rw [sub_zero] at htarget
  refine (htarget.congr' ?_).limUnder_eq
  filter_upwards [hnorm_tend.eventually (Ioi_mem_nhds hnorm_C_pos)] with τ hτ_pos
  have hu_pos : 0 < ‖u τ‖ := pos_of_mul_pos_left hτ_pos (Real.exp_pos _).le
  have h2pi_im_ne : 2 * Real.pi * τ.im ≠ 0 := (mul_pos (by positivity) τ.im_pos).ne'
  dsimp only [Function.comp_apply]
  rw [Real.log_mul hu_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [h2pi_im_ne]
  ring

/-- **Tame Cusp Valuation Product Law**: $\mathrm{cuspLogGrowth}(u \cdot v) =
\mathrm{cuspLogGrowth}(u) + \mathrm{cuspLogGrowth}(v)$ for functions with nonzero leading
$q$-asymptotics. -/
theorem cuspLogGrowth_mul_of_tendsto_div_exp {u v : ℍ → ℂ} {α β : ℝ} {C₁ C₂ : ℂ}
    (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hu : Filter.Tendsto (fun τ : ℍ ↦
      u τ / Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (τ : ℂ)))
      UpperHalfPlane.atImInfty (𝓝 C₁))
    (hv : Filter.Tendsto (fun τ : ℍ ↦
      v τ / Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (τ : ℂ)))
      UpperHalfPlane.atImInfty (𝓝 C₂)) :
    cuspLogGrowth (fun τ : ℍ ↦ u τ * v τ) = cuspLogGrowth u + cuspLogGrowth v := by
  rw [cuspLogGrowth_eq_of_tendsto_div_exp hC₁ hu, cuspLogGrowth_eq_of_tendsto_div_exp hC₂ hv]
  refine cuspLogGrowth_eq_of_tendsto_div_exp (mul_ne_zero hC₁ hC₂) ((hu.mul hv).congr fun τ ↦ ?_)
  have hexp_add : Complex.exp (2 * Real.pi * Complex.I * ((α + β : ℝ) : ℂ) * (τ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (τ : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (τ : ℂ)) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [hexp_add, div_mul_div_comm]

/-- Invariance of `cuspLogGrowth` under `ModularGroup.T`. -/
@[scoped simp]
theorem cuspLogGrowth_T_smul (u : ℍ → ℂ) :
    cuspLogGrowth (fun τ : ℍ ↦ u (ModularGroup.T • τ)) = cuspLogGrowth u := by
  unfold cuspLogGrowth
  let e : ℍ ≃ ℍ := ⟨fun τ ↦ (1 : ℝ) +ᵥ τ, fun τ ↦ (-1 : ℝ) +ᵥ τ,
    fun τ ↦ UpperHalfPlane.ext (by simp), fun τ ↦ UpperHalfPlane.ext (by simp)⟩
  have hmap : Filter.map e UpperHalfPlane.atImInfty = UpperHalfPlane.atImInfty := by
    ext S
    rw [Filter.mem_map, UpperHalfPlane.atImInfty_mem, UpperHalfPlane.atImInfty_mem]
    refine ⟨fun ⟨A, hA⟩ ↦ ⟨A, fun z hz ↦ ?_⟩,
      fun ⟨A, hA⟩ ↦ ⟨A, fun z hz ↦ hA (e z) (by simpa [e] using hz)⟩⟩
    have hmem : e.symm z ∈ e ⁻¹' S := hA (e.symm z) (by simpa [e] using hz)
    rwa [Set.mem_preimage, e.apply_symm_apply z] at hmem
  have hcomp : (fun τ : ℍ ↦ -Real.log ‖u (ModularGroup.T • τ)‖ / (2 * Real.pi * τ.im)) =
      (fun τ : ℍ ↦ -Real.log ‖u τ‖ / (2 * Real.pi * τ.im)) ∘ e := funext fun τ ↦ by
    rw [UpperHalfPlane.modular_T_smul]
    simp [e]
  rw [hcomp]
  change Filter.lim (Filter.map ((fun τ : ℍ ↦ -Real.log ‖u τ‖ / (2 * Real.pi * τ.im)) ∘ e)
    UpperHalfPlane.atImInfty) = _
  rw [← Filter.map_map, hmap]
  rfl

private theorem tendsto_discriminant_div_exp :
    Filter.Tendsto
      (fun τ : ℍ ↦ CuspForm.discriminant τ /
        Complex.exp (2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ) * (τ : ℂ)))
      UpperHalfPlane.atImInfty (𝓝 1) := by
  refine ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.congr fun τ ↦ ?_
  change (∏' n : ℕ, (1 - ModularForm.eta_q n τ) ^ 24) =
    ModularForm.discriminant τ / Complex.exp (2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ) * (τ : ℂ))
  rw [ModularForm.discriminant_eq_q_prod τ]
  have hq : Periodic.qParam 1 (τ : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ) * (τ : ℂ)) := by simp [Periodic.qParam]
  rw [hq, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- **Cusp Order of Ramanujan's Discriminant**: `cuspLogGrowth CuspForm.discriminant = 1`. -/
@[scoped simp]
theorem cuspLogGrowth_discriminant : cuspLogGrowth CuspForm.discriminant = 1 :=
  cuspLogGrowth_eq_of_tendsto_div_exp one_ne_zero tendsto_discriminant_div_exp

/-- **Second Bernoulli Polynomial** $B_2(x) = x^2 - x + 1/6$. -/
@[expose] def bernoulliTwoPoly (x : ℝ) : ℝ :=
  x ^ 2 - x + (1 : ℝ) / 6

/-- **Twelfth-Power Smoothing Divisibility**: for $c \ge 1$ coprime to $6$, $12 \mid (c^2 - 1)$
in $\mathbb{Z}$, proved unconditionally via `DedekindEtaSmoothing.dedekindEta_twelve_smoothing`. -/
theorem twelve_dvd_sq_sub_one_of_coprime_six {c : ℕ} (hc : 1 ≤ c) (hcop : Nat.Coprime c 6) :
    (12 : ℤ) ∣ ((c : ℤ) ^ 2 - 1) :=
  (DedekindEtaSmoothing.dedekindEta_twelve_smoothing c hc hcop).1

/-- **Unconditional Raabe Level-$2$ Bernoulli Calibration of `1 / 12`**: derived directly from
`SiegelUnitDistribution.bernoulliQuad_raabe` at $m = 2, x = 0$. -/
theorem bernoulliTwoPoly_raabe_two_calibration :
    (∑ r ∈ Finset.range 2, bernoulliTwoPoly ((0 + (r : ℝ)) / (2 : ℝ))) = (1 : ℝ) / 12 := by
  have hraabe := SiegelUnitDistribution.bernoulliQuad_raabe (m := 2) (by norm_num) 0
  have hbeq : bernoulliTwoPoly = SiegelUnitDistribution.bernoulliQuad := rfl
  have hsum_eq : (∑ r ∈ Finset.range 2, bernoulliTwoPoly ((0 + (r : ℝ)) / (2 : ℝ))) =
      ∑ r ∈ Finset.range 2,
        SiegelUnitDistribution.bernoulliQuad ((0 + (r : ℝ)) / ((2 : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hbeq]
    push_cast
    rfl
  rw [hsum_eq, hraabe, SiegelUnitDistribution.bernoulliQuad_zero]
  norm_num

/-- **Canonical Odd Jacobi Theta Function**: unconditional entire odd quasi-periodic theta function
from `JacobiThetaPeriodicity.exists_odd_jacobiTheta_quasiPeriodic`. -/
def canonicalJacobiTheta : ℂ → ℍ → ℂ :=
  Classical.choose JacobiThetaPeriodicity.exists_odd_jacobiTheta_quasiPeriodic

/-- **Kato's Concrete $c$-Smoothed Siegel Modular Unit** ${}_c g_{a/L, b/L}(\tau)$ built
unconditionally from `canonicalJacobiTheta` via
`SiegelUnitInvariance.exists_smoothed_siegelUnit_levelInvariant`. -/
def canonicalSiegelUnit : ℕ → ℕ → ℤ → ℤ → ℍ → ℂ :=
  let hθ := Classical.choose_spec JacobiThetaPeriodicity.exists_odd_jacobiTheta_quasiPeriodic
  Classical.choose (SiegelUnitInvariance.exists_smoothed_siegelUnit_levelInvariant
    canonicalJacobiTheta hθ.1 hθ.2.1 hθ.2.2.1 hθ.2.2.2)

/-- **Unconditional Nonvanishing of `canonicalSiegelUnit`** on $\mathbb{H}$ whenever
$\neg (L \mid a \land L \mid b)$. -/
theorem canonicalSiegelUnit_ne_zero {L c : ℕ} {a b : ℤ} (τ : ℍ) (hL : 2 ≤ L)
    (hcop : Nat.Coprime c (6 * L)) (hndvd : ¬ ((L : ℤ) ∣ a ∧ (L : ℤ) ∣ b)) :
    canonicalSiegelUnit L c a b τ ≠ 0 := by
  let hθ := Classical.choose_spec JacobiThetaPeriodicity.exists_odd_jacobiTheta_quasiPeriodic
  exact (Classical.choose_spec (SiegelUnitInvariance.exists_smoothed_siegelUnit_levelInvariant
    canonicalJacobiTheta hθ.1 hθ.2.1 hθ.2.2.1 hθ.2.2.2)).2.1 L c a b τ hL hcop hndvd

/-- **Unconditional $\Gamma_1(L)$-Invariance of `canonicalSiegelUnit L c 0 1`**. -/
theorem canonicalSiegelUnit_gamma1_invariant {L c : ℕ} {γ : SL(2, ℤ)} (τ : ℍ) (hL : 2 ≤ L)
    (hcop : Nat.Coprime c (6 * L)) (h10 : (L : ℤ) ∣ γ.1 1 0) (h11 : (L : ℤ) ∣ (γ.1 1 1 - 1)) :
    canonicalSiegelUnit L c 0 1 (γ • τ) = canonicalSiegelUnit L c 0 1 τ := by
  let hθ := Classical.choose_spec JacobiThetaPeriodicity.exists_odd_jacobiTheta_quasiPeriodic
  exact (Classical.choose_spec (SiegelUnitInvariance.exists_smoothed_siegelUnit_levelInvariant
    canonicalJacobiTheta hθ.1 hθ.2.1 hθ.2.2.1 hθ.2.2.2)).2.2.2.2.1 L c γ τ hL hcop h10 h11

/-- **Unconditional Cusp Asymptotic Limit of `canonicalSiegelUnit L c 0 1` at `atImInfty`**. -/
theorem tendsto_canonicalSiegelUnit_atImInfty {L c : ℕ} (hL : 2 ≤ L)
    (hcop : Nat.Coprime c (6 * L)) :
    Filter.Tendsto
      (fun τ : ℍ ↦
        canonicalSiegelUnit L c 0 1 τ /
          Complex.exp (2 * Real.pi * Complex.I * (((c ^ 2 - 1) / 12 : ℕ) : ℂ) * (τ : ℂ)))
      UpperHalfPlane.atImInfty
      (𝓝 (((2 * Real.sin (Real.pi / (L : ℝ)) : ℂ) ^ (c ^ 2)) /
        (2 * Real.sin (Real.pi * (c : ℝ) / (L : ℝ)) : ℂ))) := by
  let hθ := Classical.choose_spec JacobiThetaPeriodicity.exists_odd_jacobiTheta_quasiPeriodic
  exact (Classical.choose_spec (SiegelUnitInvariance.exists_smoothed_siegelUnit_levelInvariant
    canonicalJacobiTheta hθ.1 hθ.2.1 hθ.2.2.1 hθ.2.2.2)).2.2.2.2.2 L c hL hcop

/-- **Unconditional Cusp Logarithmic Order of Kato's Siegel Unit**: for every $L \ge 2$ and
$\gcd(c, 6L) = 1$, `(cuspLogGrowth (canonicalSiegelUnit L c 0 1) : ℂ) = ((c : ℂ) ^ 2 - 1) / 12`. -/
theorem cuspLogGrowth_canonicalSiegelUnit_eq {L c : ℕ} (hL : 2 ≤ L)
    (hcop : Nat.Coprime c (6 * L)) :
    (cuspLogGrowth (canonicalSiegelUnit L c 0 1) : ℂ) =
      ((c : ℂ) ^ 2 - 1) *
        (((∑ r ∈ Finset.range 2, bernoulliTwoPoly ((0 + (r : ℝ)) / (2 : ℝ))) : ℝ) : ℂ) ∧
      (cuspLogGrowth (canonicalSiegelUnit L c 0 1) : ℂ) = ((c : ℂ) ^ 2 - 1) / 12 := by
  obtain ⟨hc1, hcop6, _, _⟩ := coprime_six_and_level_of_coprime_six_mul hL hcop
  have hdvd := twelve_dvd_sq_sub_one_of_coprime_six hc1 hcop6
  have htend : Filter.Tendsto (fun τ : ℍ ↦ canonicalSiegelUnit L c 0 1 τ /
      Complex.exp (2 * Real.pi * Complex.I * ((((c ^ 2 - 1) / 12 : ℕ) : ℝ) : ℂ) * (τ : ℂ)))
      UpperHalfPlane.atImInfty
      (𝓝 (((2 * Real.sin (Real.pi / (L : ℝ)) : ℂ) ^ (c ^ 2)) /
        (2 * Real.sin (Real.pi * (c : ℝ) / (L : ℝ)) : ℂ))) := by
    simpa using tendsto_canonicalSiegelUnit_atImInfty hL hcop
  have hcplx_div : (cuspLogGrowth (canonicalSiegelUnit L c 0 1) : ℂ) =
      ((c : ℂ) ^ 2 - 1) / 12 := by
    rw [cuspLogGrowth_eq_of_tendsto_div_exp (siegel_trigonometric_cusp_const_ne_zero hL hcop)
      htend, Complex.ofReal_natCast, (natCast_div_twelve_eq_div hc1 hdvd).2]
  have hraabe : (((∑ r ∈ Finset.range 2,
      bernoulliTwoPoly ((0 + (r : ℝ)) / (2 : ℝ))) : ℝ) : ℂ) = (1 : ℂ) / 12 := by
    rw [bernoulliTwoPoly_raabe_two_calibration]
    norm_num
  refine ⟨hcplx_div.trans ?_, hcplx_div⟩
  rw [hraabe]
  ring

/-! ### 5. Skew-Symmetric Deligne–Beilinson Cup 1-Cocycle on $\Gamma_1(\mathrm{lcm}(M, L))$ -/

/-- **Basepoint Modular-Unit Period Ratio**: $u(\gamma \cdot i) / u(i)$ for $u : \mathbb{H} \to
\mathbb{C}$ and $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
@[expose] def basepointUnitRatio (u : ℍ → ℂ) (γ : SL(2, ℤ)) : ℂ :=
  u (γ • UpperHalfPlane.I) / u UpperHalfPlane.I

/-- Whenever $u(\gamma \cdot i) = u(i)$ and $u(i) \ne 0$, `basepointUnitRatio u γ = 1`. -/
theorem basepointUnitRatio_eq_one_of_invariant {u : ℍ → ℂ} {γ : SL(2, ℤ)}
    (hu_ne : u UpperHalfPlane.I ≠ 0) (hu_inv : u (γ • UpperHalfPlane.I) = u UpperHalfPlane.I) :
    basepointUnitRatio u γ = 1 := by
  unfold basepointUnitRatio
  rw [hu_inv]
  exact div_self hu_ne

/-- Basepoint ratio of `canonicalSiegelUnit L c 0 1` equals `1` on $\Gamma_1(L)$. -/
theorem basepointUnitRatio_canonicalSiegelUnit_eq_one {L c : ℕ} {γ : SL(2, ℤ)} (hL : 2 ≤ L)
    (hcop : Nat.Coprime c (6 * L)) (h10 : (L : ℤ) ∣ γ.1 1 0) (h11 : (L : ℤ) ∣ (γ.1 1 1 - 1)) :
    basepointUnitRatio (canonicalSiegelUnit L c 0 1) γ = 1 := by
  have hndvd : ¬ ((L : ℤ) ∣ (0 : ℤ) ∧ (L : ℤ) ∣ (1 : ℤ)) := fun ⟨_, hd1⟩ ↦ by
    have hle : L ≤ 1 := Nat.le_of_dvd zero_lt_one (Int.ofNat_dvd.mp hd1)
    omega
  exact basepointUnitRatio_eq_one_of_invariant
    (canonicalSiegelUnit_ne_zero UpperHalfPlane.I hL hcop hndvd)
    (canonicalSiegelUnit_gamma1_invariant UpperHalfPlane.I hL hcop h10 h11)

/-- **Bundled Modular Unit with Logarithmic Period 1-Cocycle**: pairs a modular unit
$u : \mathbb{H} \to \mathbb{C}$ with its logarithmic period shift cocycle
$\eta_u : \mathrm{SL}_2(\mathbb{Z}) \to \mathbb{C}$. -/
@[ext]
structure ModularUnitCocyclePair where
  /-- Underlying holomorphic modular unit on $\mathbb{H}$. -/
  unit : ℍ → ℂ
  /-- Logarithmic period shift 1-cocycle on $\mathrm{SL}_2(\mathbb{Z})$. -/
  periodCocycle : SL(2, ℤ) → ℂ

/-- Multiplicative composition of `ModularUnitCocyclePair`, multiplying modular units pointwise and
adding logarithmic period cocycles. -/
@[expose] def mulModularUnitPair (u₁ u₂ : ModularUnitCocyclePair) : ModularUnitCocyclePair where
  unit τ := u₁.unit τ * u₂.unit τ
  periodCocycle γ := u₁.periodCocycle γ + u₂.periodCocycle γ

/-- **Concrete $(c, M)$-Smoothed Logarithmic-Period Cocycle**:
$\eta_{M, c}(\gamma) = \nu_\infty({}_c g_{0, 1/M}) \cdot \omega_M(\gamma)$. -/
@[expose] def smoothedLogPeriodCocycle (M c : ℕ) (γ : SL(2, ℤ)) : ℂ :=
  (cuspLogGrowth (canonicalSiegelUnit M c 0 1) : ℂ) * parabolicWindingCocycle M γ

/-- Identity vanishing `smoothedLogPeriodCocycle M c 1 = 0`. -/
@[scoped simp]
theorem smoothedLogPeriodCocycle_one (M c : ℕ) : smoothedLogPeriodCocycle M c 1 = 0 := by
  rw [smoothedLogPeriodCocycle, parabolicWindingCocycle_one, mul_zero]

/-- Calibrated parabolic value `smoothedLogPeriodCocycle M c T = ((c : ℂ) ^ 2 - 1) / 12` for
$M \ge 2$ and $\gcd(c, 6M) = 1$. -/
theorem smoothedLogPeriodCocycle_T {M c : ℕ} (hM : 2 ≤ M) (hcop : Nat.Coprime c (6 * M)) :
    smoothedLogPeriodCocycle M c ModularGroup.T = ((c : ℂ) ^ 2 - 1) / 12 := by
  rw [smoothedLogPeriodCocycle, parabolicWindingCocycle_T hM, mul_one,
    (cuspLogGrowth_canonicalSiegelUnit_eq hM hcop).2]

/-- Additivity of `smoothedLogPeriodCocycle M c` on $\Gamma_0(M)$ ($M \ge 1$). -/
theorem smoothedLogPeriodCocycle_mul_of_dvd {M c : ℕ} (hM : 1 ≤ M) {γ₁ γ₂ : SL(2, ℤ)}
    (hγ₁ : (M : ℤ) ∣ γ₁.1 1 0) :
    smoothedLogPeriodCocycle M c (γ₁ * γ₂) =
      smoothedLogPeriodCocycle M c γ₁ + smoothedLogPeriodCocycle M c γ₂ := by
  rw [smoothedLogPeriodCocycle, smoothedLogPeriodCocycle, smoothedLogPeriodCocycle,
    parabolicWindingCocycle_mul_of_dvd hM hγ₁, mul_add]

/-- Canonical `ModularUnitCocyclePair` attached to level $M$ and smoothing integer $c$. -/
@[expose] def siegelModularUnitPair (M c : ℕ) : ModularUnitCocyclePair where
  unit := canonicalSiegelUnit M c 0 1
  periodCocycle := smoothedLogPeriodCocycle M c

/-- **Deligne–Beilinson Skew-Symmetric Steinberg $K_2$ Cup 1-Cocycle** (*Astérisque* **295**,
§1.9 & Prop. 2.1): antisymmetric Wronskian pairing
$\mathrm{beilinsonCupCocycle}(u, v, \gamma) = \nu_\infty(u)\,\eta_v(\gamma) -
\nu_\infty(v)\,\eta_u(\gamma)$. -/
@[expose] def beilinsonCupCocycle (u v : ModularUnitCocyclePair) (γ : SL(2, ℤ)) : ℂ :=
  (cuspLogGrowth u.unit : ℂ) * v.periodCocycle γ -
    (cuspLogGrowth v.unit : ℂ) * u.periodCocycle γ

/-- **Exact Steinberg Skew-Symmetry**: `{v, u} = -{u, v}` for all `u, v` and `γ`. -/
theorem beilinsonCupCocycle_skew (u v : ModularUnitCocyclePair) (γ : SL(2, ℤ)) :
    beilinsonCupCocycle v u γ = -beilinsonCupCocycle u v γ := by
  unfold beilinsonCupCocycle
  ring

/-- **Exact Steinberg Diagonal Vanishing (`{u, u} = 0`)**: `beilinsonCupCocycle u u γ = 0` for
every `u` and every `γ ∈ SL(2, ℤ)`. -/
@[scoped simp]
theorem beilinsonCupCocycle_diag_zero (u : ModularUnitCocyclePair) (γ : SL(2, ℤ)) :
    beilinsonCupCocycle u u γ = 0 := by
  unfold beilinsonCupCocycle
  ring

/-- **Left Multiplicative-to-Additive Bilinearity** of `beilinsonCupCocycle` on modular units with
convergent leading $q$-asymptotics. -/
theorem beilinsonCupCocycle_mulPair_left {u₁ u₂ v : ModularUnitCocyclePair} {α₁ α₂ : ℝ}
    {C₁ C₂ : ℂ} (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hu₁ : Filter.Tendsto (fun τ : ℍ ↦
      u₁.unit τ / Complex.exp (2 * Real.pi * Complex.I * (α₁ : ℂ) * (τ : ℂ)))
      UpperHalfPlane.atImInfty (𝓝 C₁))
    (hu₂ : Filter.Tendsto (fun τ : ℍ ↦
      u₂.unit τ / Complex.exp (2 * Real.pi * Complex.I * (α₂ : ℂ) * (τ : ℂ)))
      UpperHalfPlane.atImInfty (𝓝 C₂))
    (γ : SL(2, ℤ)) :
    beilinsonCupCocycle (mulModularUnitPair u₁ u₂) v γ =
      beilinsonCupCocycle u₁ v γ + beilinsonCupCocycle u₂ v γ := by
  unfold beilinsonCupCocycle mulModularUnitPair
  dsimp only
  rw [cuspLogGrowth_mul_of_tendsto_div_exp hC₁ hC₂ hu₁ hu₂, Complex.ofReal_add]
  ring

/-- **Right Multiplicative-to-Additive Bilinearity** of `beilinsonCupCocycle` on modular units with
convergent leading $q$-asymptotics. -/
theorem beilinsonCupCocycle_mulPair_right {u v₁ v₂ : ModularUnitCocyclePair} {β₁ β₂ : ℝ}
    {C₁ C₂ : ℂ} (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hv₁ : Filter.Tendsto (fun τ : ℍ ↦
      v₁.unit τ / Complex.exp (2 * Real.pi * Complex.I * (β₁ : ℂ) * (τ : ℂ)))
      UpperHalfPlane.atImInfty (𝓝 C₁))
    (hv₂ : Filter.Tendsto (fun τ : ℍ ↦
      v₂.unit τ / Complex.exp (2 * Real.pi * Complex.I * (β₂ : ℂ) * (τ : ℂ)))
      UpperHalfPlane.atImInfty (𝓝 C₂))
    (γ : SL(2, ℤ)) :
    beilinsonCupCocycle u (mulModularUnitPair v₁ v₂) γ =
      beilinsonCupCocycle u v₁ γ + beilinsonCupCocycle u v₂ γ := by
  rw [beilinsonCupCocycle_skew, beilinsonCupCocycle_mulPair_left hC₁ hC₂ hv₁ hv₂,
    beilinsonCupCocycle_skew u v₁, beilinsonCupCocycle_skew u v₂]
  ring

/-- Closed formula for `beilinsonCupCocycle` on Siegel modular unit pairs `(M, c)` and `(L, d)`. -/
theorem beilinsonCupCocycle_siegel_eq {M c L d : ℕ} (hM : 2 ≤ M) (hL : 2 ≤ L)
    (hcopM : Nat.Coprime c (6 * M)) (hcopL : Nat.Coprime d (6 * L)) (γ : SL(2, ℤ)) :
    beilinsonCupCocycle (siegelModularUnitPair M c) (siegelModularUnitPair L d) γ =
      (((c : ℂ) ^ 2 - 1) / 12) * (((d : ℂ) ^ 2 - 1) / 12) *
        (parabolicWindingCocycle L γ - parabolicWindingCocycle M γ) := by
  unfold beilinsonCupCocycle siegelModularUnitPair smoothedLogPeriodCocycle
  dsimp only
  rw [(cuspLogGrowth_canonicalSiegelUnit_eq hM hcopM).2,
    (cuspLogGrowth_canonicalSiegelUnit_eq hL hcopL).2]
  ring

/-- Identity vanishing of `beilinsonCupCocycle` on Siegel modular unit pairs. -/
@[scoped simp]
theorem beilinsonCupCocycle_siegel_one (M c L d : ℕ) :
    beilinsonCupCocycle (siegelModularUnitPair M c) (siegelModularUnitPair L d) 1 = 0 := by
  unfold beilinsonCupCocycle siegelModularUnitPair
  dsimp only
  rw [smoothedLogPeriodCocycle_one, smoothedLogPeriodCocycle_one, mul_zero, mul_zero, sub_self]

/-- Parabolic stabilizer vanishing at $\infty$: `beilinsonCupCocycle` vanishes at `ModularGroup.T`
for all $M, L \ge 2$ because $\omega_M(T) = \omega_L(T) = 1$. -/
theorem beilinsonCupCocycle_siegel_T {M c L d : ℕ} (hM : 2 ≤ M) (hL : 2 ≤ L) :
    beilinsonCupCocycle (siegelModularUnitPair M c) (siegelModularUnitPair L d)
      ModularGroup.T = 0 := by
  unfold beilinsonCupCocycle siegelModularUnitPair smoothedLogPeriodCocycle
  dsimp only
  rw [parabolicWindingCocycle_T hM, parabolicWindingCocycle_T hL]
  ring

/-- **1-Cocycle / Group Homomorphism Law on $\Gamma_0(\mathrm{lcm}(M, L))$**: whenever $M, L \ge 1$
and $\mathrm{lcm}(M, L) \mid (\gamma_1)_{1, 0}$ (in particular on
$\Gamma_1(\mathrm{lcm}(M, L)) = \Gamma_1(M) \cap \Gamma_1(L)$), the cup cocycle is additive. -/
theorem beilinsonCupCocycle_siegel_mul_of_dvd {M c L d : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    {γ₁ γ₂ : SL(2, ℤ)} (hγ₁ : ((Nat.lcm M L : ℕ) : ℤ) ∣ γ₁.1 1 0) :
    beilinsonCupCocycle (siegelModularUnitPair M c) (siegelModularUnitPair L d) (γ₁ * γ₂) =
      beilinsonCupCocycle (siegelModularUnitPair M c) (siegelModularUnitPair L d) γ₁ +
        beilinsonCupCocycle (siegelModularUnitPair M c) (siegelModularUnitPair L d) γ₂ := by
  have hM_dvd : (M : ℤ) ∣ γ₁.1 1 0 :=
    dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left M L)) hγ₁
  have hL_dvd : (L : ℤ) ∣ γ₁.1 1 0 :=
    dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right M L)) hγ₁
  unfold beilinsonCupCocycle siegelModularUnitPair
  dsimp only
  rw [smoothedLogPeriodCocycle_mul_of_dvd hM hM_dvd,
    smoothedLogPeriodCocycle_mul_of_dvd hL hL_dvd]
  ring

/-- Bundled additive group homomorphism on `Additive (CongruenceSubgroup.Gamma1 (Nat.lcm M L))`
induced by `beilinsonCupCocycle` for $M, L \ge 1$. -/
def beilinsonCupGamma1Hom (M c L d : ℕ) (hM : 1 ≤ M) (hL : 1 ≤ L) :
    Additive (CongruenceSubgroup.Gamma1 (Nat.lcm M L)) →+ ℂ where
  toFun g :=
    beilinsonCupCocycle (siegelModularUnitPair M c) (siegelModularUnitPair L d)
      (Additive.toMul g).1
  map_zero' := beilinsonCupCocycle_siegel_one M c L d
  map_add' g₁ g₂ := by
    have hmem0 : (((Additive.toMul g₁).1.1 1 0 : ℤ) : ZMod (Nat.lcm M L)) = 0 :=
      ((CongruenceSubgroup.Gamma1_mem (Nat.lcm M L) (Additive.toMul g₁).1).mp
        (Additive.toMul g₁).2).2.2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmem0
    exact beilinsonCupCocycle_siegel_mul_of_dvd hM hL hmem0

/-- Underlying function evaluation of `beilinsonCupGamma1Hom` on `Additive (Γ₁(lcm M L))`. -/
@[scoped simp]
theorem beilinsonCupGamma1Hom_apply (M c L d : ℕ) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (g : Additive (CongruenceSubgroup.Gamma1 (Nat.lcm M L))) :
    beilinsonCupGamma1Hom M c L d hM hL g =
      beilinsonCupCocycle (siegelModularUnitPair M c) (siegelModularUnitPair L d)
        (Additive.toMul g).1 := by
  rfl

/-- **$(c, d) \leftrightarrow (c', d')$ Smoothing Equivariance** of `beilinsonCupCocycle`. -/
theorem beilinsonCupCocycle_siegel_smoothing {M L c d c' d' : ℕ} (hM : 2 ≤ M) (hL : 2 ≤ L)
    (hcop_c : Nat.Coprime c (6 * M)) (hcop_c' : Nat.Coprime c' (6 * M))
    (hcop_d : Nat.Coprime d (6 * L)) (hcop_d' : Nat.Coprime d' (6 * L)) (γ : SL(2, ℤ)) :
    ((c' : ℂ) ^ 2 - 1) * ((d' : ℂ) ^ 2 - 1) *
        beilinsonCupCocycle (siegelModularUnitPair M c) (siegelModularUnitPair L d) γ =
      ((c : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 1) *
        beilinsonCupCocycle (siegelModularUnitPair M c') (siegelModularUnitPair L d') γ := by
  rw [beilinsonCupCocycle_siegel_eq hM hL hcop_c hcop_d γ,
    beilinsonCupCocycle_siegel_eq hM hL hcop_c' hcop_d' γ]
  ring

/-! ### 6. Milnor Tame Steinberg Symbol and Weil Cuspidal Residue Reciprocity -/

/-- **Milnor's Multiplicative Tame Steinberg Symbol** $\{u, v\}_x^{\mathrm{tame}} =
(-1)^{a b} C_u^b C_v^{-a} \in F^\times$ attached to local cusp orders $a, b \in \mathbb{Z}$ and
leading Laurent coefficients $C_u, C_v \in F^\times$ (Milnor 1971, §11). -/
@[expose] def tameSteinbergSymbol {F : Type*} [Field F] (a b : ℤ) (Cu Cv : Fˣ) : Fˣ :=
  (-1 : Fˣ) ^ (a * b) * Cu ^ b * Cv ^ (-a)

/-- **Multiplicative Skew-Symmetry of `tameSteinbergSymbol`**:
$\{v, u\}_x^{\mathrm{tame}} = (\{u, v\}_x^{\mathrm{tame}})^{-1}$. -/
theorem tameSteinbergSymbol_skew_inv {F : Type*} [Field F] (a b : ℤ) (Cu Cv : Fˣ) :
    tameSteinbergSymbol b a Cv Cu = (tameSteinbergSymbol a b Cu Cv)⁻¹ := by
  apply Units.ext
  have hneg1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  simp only [tameSteinbergSymbol, Units.val_inv_eq_inv_val, Units.val_mul,
    Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one]
  have hsign : (-1 : F) ^ (b * a) = ((-1 : F) ^ (a * b))⁻¹ := by
    rw [mul_comm b a]
    have h2 : (-1 : F) ^ (a * b) * (-1 : F) ^ (a * b) = 1 := by
      rw [← zpow_add₀ hneg1, ← two_mul, _root_.zpow_mul]
      norm_num
    exact eq_inv_of_mul_eq_one_left h2
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, ← _root_.zpow_neg, ← _root_.zpow_neg, neg_neg, hsign]
  ring

/-- **Exact Milnor–Steinberg Identity $\{u, -u\}_x^{\mathrm{tame}} = 1$**. -/
theorem tameSteinbergSymbol_neg_self_eq_one {F : Type*} [Field F] (a : ℤ) (Cu : Fˣ) :
    tameSteinbergSymbol a a Cu (-Cu) = 1 := by
  apply Units.ext
  have hneg1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  simp only [tameSteinbergSymbol, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_neg,
    Units.val_one]
  have hneg_cu : (-(Cu : F)) ^ (-a) = (-1 : F) ^ (-a) * (Cu : F) ^ (-a) := by
    rw [show -(Cu : F) = (-1 : F) * (Cu : F) by ring, mul_zpow]
  have heven : ∃ k : ℤ, a * a + -a = 2 * k := by
    rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨2 * k ^ 2 - k, by ring⟩
    · exact ⟨2 * k ^ 2 + k, by ring⟩
  obtain ⟨k, hk⟩ := heven
  have hcu_cancel : (Cu : F) ^ a * (Cu : F) ^ (-a) = 1 := by
    rw [← zpow_add₀ Cu.ne_zero, add_neg_cancel, zpow_zero]
  calc
    (-1 : F) ^ (a * a) * (Cu : F) ^ a * (-(Cu : F)) ^ (-a)
        = ((-1 : F) ^ (a * a) * (-1 : F) ^ (-a)) * ((Cu : F) ^ a * (Cu : F) ^ (-a)) := by
          rw [hneg_cu]
          ring
    _ = (-1 : F) ^ (2 * k) := by
          rw [← zpow_add₀ hneg1, hk, hcu_cancel, mul_one]
    _ = 1 := by
          rw [_root_.zpow_mul]
          norm_num

/-- **Diagonal $2$-Torsion of `tameSteinbergSymbol`**: $(\{u, u\}_x^{\mathrm{tame}})^2 = 1$. -/
theorem tameSteinbergSymbol_diag_sq_eq_one {F : Type*} [Field F] (a : ℤ) (Cu : Fˣ) :
    (tameSteinbergSymbol a a Cu Cu) ^ 2 = 1 := by
  rw [sq]
  nth_rw 2 [tameSteinbergSymbol_skew_inv a a Cu Cu]
  exact mul_inv_cancel (tameSteinbergSymbol a a Cu Cu)

/-- **Left Bimultiplicativity of `tameSteinbergSymbol`**. -/
theorem tameSteinbergSymbol_mul_left {F : Type*} [Field F] (a₁ a₂ b : ℤ) (Cu₁ Cu₂ Cv : Fˣ) :
    tameSteinbergSymbol (a₁ + a₂) b (Cu₁ * Cu₂) Cv =
      tameSteinbergSymbol a₁ b Cu₁ Cv * tameSteinbergSymbol a₂ b Cu₂ Cv := by
  unfold tameSteinbergSymbol
  rw [add_mul, _root_.zpow_add, mul_zpow, neg_add, _root_.zpow_add]
  ac_rfl

/-- **Right Bimultiplicativity of `tameSteinbergSymbol`**. -/
theorem tameSteinbergSymbol_mul_right {F : Type*} [Field F] (a b₁ b₂ : ℤ) (Cu Cv₁ Cv₂ : Fˣ) :
    tameSteinbergSymbol a (b₁ + b₂) Cu (Cv₁ * Cv₂) =
      tameSteinbergSymbol a b₁ Cu Cv₁ * tameSteinbergSymbol a b₂ Cu Cv₂ := by
  unfold tameSteinbergSymbol
  rw [mul_add, _root_.zpow_add, _root_.zpow_add, mul_zpow]
  apply Units.ext
  simp only [Units.val_mul]
  ring

/-- **Additive Logarithmic Cuspidal Tame Regulator**:
$\log \|\{u, v\}_x^{\mathrm{tame}}\| = b \log \|C_u\| - a \log \|C_v\| \in \mathbb{R}$. -/
@[expose] def logNormTameSymbol (a b : ℤ) (Cu Cv : ℂˣ) : ℝ :=
  (b : ℝ) * Real.log ‖(Cu : ℂ)‖ - (a : ℝ) * Real.log ‖(Cv : ℂ)‖

/-- Logarithmic norm formula `Real.log ‖(tameSteinbergSymbol a b Cu Cv : ℂ)‖ =
logNormTameSymbol a b Cu Cv`. -/
theorem logNormTameSymbol_eq_log_norm (a b : ℤ) (Cu Cv : ℂˣ) :
    Real.log ‖(tameSteinbergSymbol a b Cu Cv : ℂ)‖ = logNormTameSymbol a b Cu Cv := by
  have hCu : 0 < ‖(Cu : ℂ)‖ := norm_pos_iff.mpr Cu.ne_zero
  have hCv : 0 < ‖(Cv : ℂ)‖ := norm_pos_iff.mpr Cv.ne_zero
  simp only [tameSteinbergSymbol, logNormTameSymbol, Units.val_mul, Units.val_zpow_eq_zpow_val,
    Units.val_neg, Units.val_one, norm_mul, norm_zpow, norm_neg, norm_one, _root_.one_zpow,
    one_mul]
  rw [Real.log_mul (zpow_pos hCu b).ne' (zpow_pos hCv (-a)).ne', Real.log_zpow, Real.log_zpow]
  push_cast
  ring

/-- Skew-symmetry and diagonal vanishing of `logNormTameSymbol`. -/
theorem logNormTameSymbol_skew_and_diag (a b : ℤ) (Cu Cv : ℂˣ) :
    logNormTameSymbol b a Cv Cu = -logNormTameSymbol a b Cu Cv ∧
      logNormTameSymbol a a Cu Cu = 0 := by
  unfold logNormTameSymbol
  exact ⟨by ring, by ring⟩

/-- Local cusp order of the linear unit $z - x$ on $\mathbb{P}^1(F) = \mathrm{Option}\,F$. -/
@[expose] def cuspOrdLinear {F : Type*} [DecidableEq F] (x : F) : Option F → ℤ
  | some v => if v = x then 1 else 0
  | none => -1

/-- Local leading unit of $z - x$ on $\mathbb{P}^1(F) = \mathrm{Option}\,F$ with uniformizer
$z - v$ at `some v` and $z^{-1}$ at `none`. -/
@[expose] def cuspLeadLinear {F : Type*} [Field F] [DecidableEq F] (x : F) : Option F → Fˣ
  | some v => if h : v = x then 1 else Units.mk0 (v - x) (sub_ne_zero.mpr h)
  | none => 1

/-- Local tame Steinberg symbol $\{z - x, z - y\}_p^{\mathrm{tame}}$ at $p \in \mathbb{P}^1(F)$. -/
@[expose] def localLinearTameSymbol {F : Type*} [Field F] [DecidableEq F] (x y : F)
    (p : Option F) : Fˣ :=
  tameSteinbergSymbol (cuspOrdLinear x p) (cuspOrdLinear y p)
    (cuspLeadLinear x p) (cuspLeadLinear y p)

/-- **Weil Cuspidal Residue Reciprocity Law**: over any field $F$ and for any cusps $x, y \in F$
(both when $x \ne y$ and on the diagonal $x = y$), the product of Milnor's tame Steinberg symbols
$\{z - x, z - y\}_p^{\mathrm{tame}}$ across all cusps $p \in \{\mathrm{some}\,x, \mathrm{some}\,y,
\infty\} \subseteq \mathbb{P}^1(F)$ equals `1`. -/
theorem weil_tameSteinberg_reciprocity_linear {F : Type*} [Field F] [DecidableEq F] (x y : F) :
    (∏ p ∈ ({some x, some y, none} : Finset (Option F)), localLinearTameSymbol x y p) = 1 := by
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.insert_idem, Finset.prod_pair (Option.some_ne_none x)]
    apply Units.ext
    simp [localLinearTameSymbol, tameSteinbergSymbol, cuspOrdLinear, cuspLeadLinear]
  · have hx_not : (some x : Option F) ∉ ({some y, none} : Finset (Option F)) := by
      simp [hxy]
    rw [Finset.prod_insert hx_not, Finset.prod_pair (Option.some_ne_none y)]
    apply Units.ext
    have hyx : y ≠ x := Ne.symm hxy
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    simp only [localLinearTameSymbol, tameSteinbergSymbol, cuspOrdLinear, cuspLeadLinear,
      ↓reduceIte, ↓reduceDIte, hxy, hyx, mul_zero, zpow_zero, one_mul, mul_one, zpow_one,
      neg_zero, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one,
      Units.val_mk0, _root_.one_zpow]
    have hneg_sub : y - x = -(x - y) := by ring
    rw [_root_.zpow_neg_one, hneg_sub]
    calc
      (x - y)⁻¹ * (-(x - y) * (-1 : F) ^ ((-1 : ℤ) * -1))
          = (x - y)⁻¹ * (x - y) := by norm_num
      _ = 1 := inv_mul_cancel₀ hsub

/-! ### 7. Level-$2$, Level-$3$, and Level-$6$ Off-Diagonal Nonvanishing and Main Theorem -/

/-- The order-$4$ elliptic element $S_2 = \begin{pmatrix} 1 & -1 \\ 2 & -1 \end{pmatrix} \in
\Gamma_1(2)$ with $S_2^4 = I$ and upper-right entry $-1 \ne 0$. -/
def levelTwoEllipticS2 : SL(2, ℤ) := ⟨Matrix.of ![![(1 : ℤ), -1], ![2, -1]], by
  rw [Matrix.det_fin_two_of]
  norm_num⟩

/-- The lower-triangular parabolic shear $V_2 = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix} \in
\Gamma_1(2)$ with vanishing upper-right entry and parabolic cusp winding $1$. -/
def levelTwoLowerShear : SL(2, ℤ) := ⟨Matrix.of ![![(1 : ℤ), 0], ![2, 1]], by
  rw [Matrix.det_fin_two_of]
  norm_num⟩

/-- The order-$3$ elliptic element $S_3 = \begin{pmatrix} 1 & -1 \\ 3 & -2 \end{pmatrix} \in
\Gamma_0(3)$ satisfying $S_3^3 = I$. -/
def levelThreeEllipticS3 : SL(2, ℤ) := ⟨Matrix.of ![![(1 : ℤ), -1], ![3, -2]], by
  rw [Matrix.det_fin_two_of]
  norm_num⟩

/-- The lower-triangular parabolic shear $V_3 = \begin{pmatrix} 1 & 0 \\ 3 & 1 \end{pmatrix} \in
\Gamma_1(3)$ with $\omega_3(V_3) = 1$. -/
def levelThreeLowerShear : SL(2, ℤ) := ⟨Matrix.of ![![(1 : ℤ), 0], ![3, 1]], by
  rw [Matrix.det_fin_two_of]
  norm_num⟩

/-- The common lower-triangular shear $V_6 = \begin{pmatrix} 1 & 0 \\ 6 & 1 \end{pmatrix} \in
\Gamma_1(6) = \Gamma_1(2) \cap \Gamma_1(3)$ separating $\omega_2(V_6) = 3$ and $\omega_3(V_6) = 2$.
-/
def levelSixLowerShear : SL(2, ℤ) := ⟨Matrix.of ![![(1 : ℤ), 0], ![6, 1]], by
  rw [Matrix.det_fin_two_of]
  norm_num⟩

private theorem mat_fin_two_eq {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext r s
  fin_cases r
  · fin_cases s
    · exact h00
    · exact h01
  · fin_cases s
    · exact h10
    · exact h11

/-- Membership of `levelTwoEllipticS2` in $\Gamma_1(2)$ together with $S_2^4 = 1$ and
$(S_2)_{0, 1} = -1$. -/
theorem levelTwoEllipticS2_properties :
    (2 : ℤ) ∣ levelTwoEllipticS2.1 1 0 ∧ (2 : ℤ) ∣ (levelTwoEllipticS2.1 1 1 - 1) ∧
      levelTwoEllipticS2.1 0 1 = -1 ∧ levelTwoEllipticS2 ^ 4 = 1 := by
  have ⟨h10, h11, h01⟩ : levelTwoEllipticS2.1 1 0 = 2 ∧ levelTwoEllipticS2.1 1 1 - 1 = -2 ∧
      levelTwoEllipticS2.1 0 1 = -1 := ⟨rfl, rfl, rfl⟩
  refine ⟨h10 ▸ ⟨1, by ring⟩, h11 ▸ ⟨-1, by ring⟩, h01, ?_⟩
  have hsq : levelTwoEllipticS2 * levelTwoEllipticS2 = -1 := Subtype.ext <| by
    change levelTwoEllipticS2.1 * levelTwoEllipticS2.1 = (-1 : Matrix (Fin 2) (Fin 2) ℤ)
    exact mat_fin_two_eq (by norm_num [levelTwoEllipticS2, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [levelTwoEllipticS2, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [levelTwoEllipticS2, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [levelTwoEllipticS2, Matrix.mul_apply, Fin.sum_univ_two])
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq, hsq, neg_one_mul, neg_neg]

/-- Factorization `levelTwoLowerShear = levelTwoEllipticS2 * ModularGroup.T` in `SL(2, ℤ)` and
membership in $\Gamma_1(2)$ with vanishing upper-right entry. -/
theorem levelTwoLowerShear_eq_mul_T :
    levelTwoLowerShear = levelTwoEllipticS2 * ModularGroup.T ∧
      (2 : ℤ) ∣ levelTwoLowerShear.1 1 0 ∧ (2 : ℤ) ∣ (levelTwoLowerShear.1 1 1 - 1) ∧
      levelTwoLowerShear.1 0 1 = 0 := by
  have ⟨h10, h11, h01⟩ : levelTwoLowerShear.1 1 0 = 2 ∧ levelTwoLowerShear.1 1 1 - 1 = 0 ∧
      levelTwoLowerShear.1 0 1 = 0 := ⟨rfl, rfl, rfl⟩
  refine ⟨Subtype.ext <| by
    change levelTwoLowerShear.1 = levelTwoEllipticS2.1 * ModularGroup.T.1
    rw [ModularGroup.coe_T]
    exact mat_fin_two_eq
      (by norm_num [levelTwoLowerShear, levelTwoEllipticS2, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [levelTwoLowerShear, levelTwoEllipticS2, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [levelTwoLowerShear, levelTwoEllipticS2, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [levelTwoLowerShear, levelTwoEllipticS2, Matrix.mul_apply, Fin.sum_univ_two]),
    h10 ▸ ⟨1, by ring⟩, h11 ▸ dvd_zero 2, h01⟩

/-- **Sharpness of Parabolic Cusp Winding on $\Gamma_1(2)$**: `parabolicWindingCocycle 2` vanishes
on `levelTwoEllipticS2` (despite $(S_2)_{0,1} = -1 \ne 0$) and equals `1` on `levelTwoLowerShear`
(despite $(V_2)_{0,1} = 0$). -/
theorem sharpness_gamma1_two_winding :
    parabolicWindingCocycle 2 levelTwoEllipticS2 = 0 ∧
      parabolicWindingCocycle 2 levelTwoLowerShear = 1 := by
  obtain ⟨hdvd_s2, _, _, hpow4⟩ := levelTwoEllipticS2_properties
  have hs2_zero : parabolicWindingCocycle 2 levelTwoEllipticS2 = 0 :=
    parabolicWindingCocycle_torsion_zero (by norm_num) hdvd_s2 (by norm_num) hpow4
  refine ⟨hs2_zero, ?_⟩
  rw [levelTwoLowerShear_eq_mul_T.1, parabolicWindingCocycle_mul_of_dvd (by norm_num) hdvd_s2,
    hs2_zero, parabolicWindingCocycle_T (by norm_num), zero_add]

/-- Separation of Dedekind–Rademacher winding characters $\omega_2(V_6) = 3 \ne 2 = \omega_3(V_6)$
on $V_6 \in \Gamma_1(6)$ and **explicit off-diagonal nonvanishing**
`beilinsonCupCocycle (siegelModularUnitPair 2 5) (siegelModularUnitPair 3 7) V_6 = -8 ≠ 0`. -/
theorem beilinsonCupCocycle_two_three_ne_zero :
    (6 : ℤ) ∣ levelSixLowerShear.1 1 0 ∧
      (6 : ℤ) ∣ (levelSixLowerShear.1 1 1 - 1) ∧
      parabolicWindingCocycle 2 levelSixLowerShear = 3 ∧
      parabolicWindingCocycle 3 levelSixLowerShear = 2 ∧
      beilinsonCupCocycle (siegelModularUnitPair 2 5) (siegelModularUnitPair 3 7)
        levelSixLowerShear = -8 ∧
      beilinsonCupCocycle (siegelModularUnitPair 2 5) (siegelModularUnitPair 3 7)
        levelSixLowerShear ≠ 0 := by
  have hs3_dvd : (3 : ℤ) ∣ levelThreeEllipticS3.1 1 0 := ⟨1, rfl⟩
  have hs3_cube : levelThreeEllipticS3 ^ 3 = 1 := by
    rw [pow_three]
    exact Subtype.ext <| by
      change levelThreeEllipticS3.1 * (levelThreeEllipticS3.1 * levelThreeEllipticS3.1) =
        (1 : Matrix (Fin 2) (Fin 2) ℤ)
      exact mat_fin_two_eq
        (by norm_num [levelThreeEllipticS3, Matrix.mul_apply, Fin.sum_univ_two])
        (by norm_num [levelThreeEllipticS3, Matrix.mul_apply, Fin.sum_univ_two])
        (by norm_num [levelThreeEllipticS3, Matrix.mul_apply, Fin.sum_univ_two])
        (by norm_num [levelThreeEllipticS3, Matrix.mul_apply, Fin.sum_univ_two])
  have hs3_zero : parabolicWindingCocycle 3 levelThreeEllipticS3 = 0 :=
    parabolicWindingCocycle_torsion_zero (by norm_num) hs3_dvd (by norm_num) hs3_cube
  have hv3_eq : levelThreeLowerShear = levelThreeEllipticS3 * ModularGroup.T := Subtype.ext <| by
    change levelThreeLowerShear.1 = levelThreeEllipticS3.1 * ModularGroup.T.1
    rw [ModularGroup.coe_T]
    exact mat_fin_two_eq
      (by norm_num [levelThreeLowerShear, levelThreeEllipticS3, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [levelThreeLowerShear, levelThreeEllipticS3, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [levelThreeLowerShear, levelThreeEllipticS3, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [levelThreeLowerShear, levelThreeEllipticS3, Matrix.mul_apply, Fin.sum_univ_two])
  have hv3_one : parabolicWindingCocycle 3 levelThreeLowerShear = 1 := by
    rw [hv3_eq, parabolicWindingCocycle_mul_of_dvd (by norm_num) hs3_dvd, hs3_zero,
      parabolicWindingCocycle_T (by norm_num), zero_add]
  have hv6_v2 : levelSixLowerShear = levelTwoLowerShear ^ 3 := by
    rw [pow_three]
    exact Subtype.ext <| by
      change levelSixLowerShear.1 =
        levelTwoLowerShear.1 * (levelTwoLowerShear.1 * levelTwoLowerShear.1)
      exact mat_fin_two_eq
        (by norm_num [levelSixLowerShear, levelTwoLowerShear, Matrix.mul_apply, Fin.sum_univ_two])
        (by norm_num [levelSixLowerShear, levelTwoLowerShear, Matrix.mul_apply, Fin.sum_univ_two])
        (by norm_num [levelSixLowerShear, levelTwoLowerShear, Matrix.mul_apply, Fin.sum_univ_two])
        (by norm_num [levelSixLowerShear, levelTwoLowerShear, Matrix.mul_apply, Fin.sum_univ_two])
  have hv6_v3 : levelSixLowerShear = levelThreeLowerShear ^ 2 := by
    rw [sq]
    exact Subtype.ext <| by
      change levelSixLowerShear.1 = levelThreeLowerShear.1 * levelThreeLowerShear.1
      exact mat_fin_two_eq
        (by norm_num [levelSixLowerShear, levelThreeLowerShear, Matrix.mul_apply, Fin.sum_univ_two])
        (by norm_num [levelSixLowerShear, levelThreeLowerShear, Matrix.mul_apply, Fin.sum_univ_two])
        (by norm_num [levelSixLowerShear, levelThreeLowerShear, Matrix.mul_apply, Fin.sum_univ_two])
        (by norm_num [levelSixLowerShear, levelThreeLowerShear, Matrix.mul_apply, Fin.sum_univ_two])
  have hw2 : parabolicWindingCocycle 2 levelSixLowerShear = 3 := by
    rw [hv6_v2, parabolicWindingCocycle_pow_of_dvd (by norm_num) levelTwoLowerShear_eq_mul_T.2.1 3,
      sharpness_gamma1_two_winding.2]
    norm_num
  have hw3 : parabolicWindingCocycle 3 levelSixLowerShear = 2 := by
    have hv3_dvd : (3 : ℤ) ∣ levelThreeLowerShear.1 1 0 := ⟨1, rfl⟩
    rw [hv6_v3, parabolicWindingCocycle_pow_of_dvd (by norm_num) hv3_dvd 2, hv3_one]
    norm_num
  have hcup : beilinsonCupCocycle (siegelModularUnitPair 2 5) (siegelModularUnitPair 3 7)
      levelSixLowerShear = -8 := by
    rw [beilinsonCupCocycle_siegel_eq (by norm_num) (by norm_num) (by decide) (by decide),
      hw2, hw3]
    norm_num
  exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩, hw2, hw3, hcup, by rw [hcup]; norm_num⟩

/-- **BeilinsonMilnorCup Main Theorem**: unconditional synthesis of the skew-symmetric
Deligne–Beilinson Steinberg $K_2$ regulator cup 1-cocycle on $\Gamma_1(\mathrm{lcm}(M, L))$ with
zero external `Prop` callbacks, certifying `{v, u} = -{u, v}`, Steinberg diagonal vanishing
`{u, u} = 0`, 1-cocycle additivity, $(c, d)$ smoothing equivariance, and explicit off-diagonal
nonvanishing `-8 ≠ 0` on $\Gamma_1(6)$. -/
theorem exists_beilinsonMilnor_cupCocycle :
    ∃ cup : ModularUnitCocyclePair → ModularUnitCocyclePair → SL(2, ℤ) → ℂ,
      (∀ (u v : ModularUnitCocyclePair) (γ : SL(2, ℤ)), cup v u γ = -cup u v γ) ∧
      (∀ (u : ModularUnitCocyclePair) (γ : SL(2, ℤ)), cup u u γ = 0) ∧
      (∀ (M c L d : ℕ),
        cup (siegelModularUnitPair M c) (siegelModularUnitPair L d) 1 = 0) ∧
      (∀ (M c L d : ℕ) (γ₁ γ₂ : SL(2, ℤ)), 1 ≤ M → 1 ≤ L →
        ((Nat.lcm M L : ℕ) : ℤ) ∣ γ₁.1 1 0 →
        cup (siegelModularUnitPair M c) (siegelModularUnitPair L d) (γ₁ * γ₂) =
          cup (siegelModularUnitPair M c) (siegelModularUnitPair L d) γ₁ +
            cup (siegelModularUnitPair M c) (siegelModularUnitPair L d) γ₂) ∧
      (∀ (M L c d c' d' : ℕ) (γ : SL(2, ℤ)), 2 ≤ M → 2 ≤ L →
        Nat.Coprime c (6 * M) → Nat.Coprime c' (6 * M) →
        Nat.Coprime d (6 * L) → Nat.Coprime d' (6 * L) →
        ((c' : ℂ) ^ 2 - 1) * ((d' : ℂ) ^ 2 - 1) *
          cup (siegelModularUnitPair M c) (siegelModularUnitPair L d) γ =
        ((c : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 1) *
          cup (siegelModularUnitPair M c') (siegelModularUnitPair L d') γ) ∧
      cup (siegelModularUnitPair 2 5) (siegelModularUnitPair 3 7) levelSixLowerShear = -8 :=
  ⟨beilinsonCupCocycle, beilinsonCupCocycle_skew, beilinsonCupCocycle_diag_zero,
    beilinsonCupCocycle_siegel_one,
    fun _ _ _ _ _ _ hM hL hγ₁ ↦ beilinsonCupCocycle_siegel_mul_of_dvd hM hL hγ₁,
    fun _ _ _ _ _ _ γ hM hL hc hc' hd hd' ↦
      beilinsonCupCocycle_siegel_smoothing hM hL hc hc' hd hd' γ,
    beilinsonCupCocycle_two_three_ne_zero.2.2.2.2.1⟩

/-- **Closed Ground Witnesses for Level-$2$, Level-$3$, and Level-$6$ Cup Regulators and Weil
Reciprocity**. -/
theorem ground_witness_cusp_regulator :
    Complex.exp (logDiscriminant UpperHalfPlane.I) = CuspForm.discriminant UpperHalfPlane.I ∧
      parabolicWindingCocycle 6 (ModularGroup.T ^ (3 : ℤ)) = 3 ∧
      parabolicWindingCocycle 2 levelTwoEllipticS2 = 0 ∧
      parabolicWindingCocycle 2 levelTwoLowerShear = 1 ∧
      cuspLogGrowth (canonicalSiegelUnit 2 5 0 1) = 2 ∧
      beilinsonCupCocycle (siegelModularUnitPair 2 5) (siegelModularUnitPair 2 5)
        ModularGroup.T = 0 ∧
      beilinsonCupCocycle (siegelModularUnitPair 2 5) (siegelModularUnitPair 3 7)
        levelSixLowerShear = -8 ∧
      beilinsonCupCocycle (siegelModularUnitPair 3 7) (siegelModularUnitPair 2 5)
        levelSixLowerShear = 8 ∧
      (∏ p ∈ ({some (0 : ℚ), some (1 : ℚ), none} : Finset (Option ℚ)),
        localLinearTameSymbol (0 : ℚ) (1 : ℚ) p) = 1 := by
  have hord25 : (cuspLogGrowth (canonicalSiegelUnit 2 5 0 1) : ℂ) = 2 := by
    rw [(cuspLogGrowth_canonicalSiegelUnit_eq (by norm_num) (by decide)).2]
    norm_num
  have hord25_r : cuspLogGrowth (canonicalSiegelUnit 2 5 0 1) = 2 := by
    exact_mod_cast hord25
  refine ⟨exp_logDiscriminant UpperHalfPlane.I,
    by simpa using parabolicWindingCocycle_T_zpow (N := 6) (by norm_num) 3,
    sharpness_gamma1_two_winding.1, sharpness_gamma1_two_winding.2, hord25_r,
    beilinsonCupCocycle_diag_zero _ _, beilinsonCupCocycle_two_three_ne_zero.2.2.2.2.1,
    by rw [beilinsonCupCocycle_skew, beilinsonCupCocycle_two_three_ne_zero.2.2.2.2.1]; norm_num,
    weil_tameSteinberg_reciprocity_linear (0 : ℚ) (1 : ℚ)⟩

end PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonMilnorCup

end
