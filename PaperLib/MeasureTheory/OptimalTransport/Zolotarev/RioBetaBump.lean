module

public import PaperLib.Analysis.Convolution.HolderMollifier
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.MeasureTheory.OptimalTransport.Zolotarev.HigherOrder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Beta-Bump Functions, Legendre Bounds, and Mollified Higher-Order Test Functions

Establishes the uniform bound $|P_n(x)| \le 1$ on $[-1, 1]$ for classical Legendre polynomials
via the Sturm–Liouville energy functional, develops the symmetric Beta bump
$B_k(u) = u^{k - 1}(1 - u)^{k - 1}$ together with Rodrigues' formula, its unit-interval and
subinterval integral bounds, and packages the rescaled piecewise interval bumps `bumpOn` and
radial mollification regularity lemmas used to construct Zolotarev test functions under standard
Lean axioms.

## Main declarations

* `MeasureTheory.abs_legendre_eval_le_one`: uniform bound $|P_n(x)| \le 1$ on $[-1, 1]$.
* `MeasureTheory.betaBump`, `MeasureTheory.iteratedDeriv_betaBump_eq_legendre`,
  `MeasureTheory.abs_iteratedDeriv_betaBump_le`, `MeasureTheory.integral_betaBump_unit`,
  `MeasureTheory.integral_betaBump_ge`: Beta bump, Rodrigues identity, derivative and integral
  bounds.
* `MeasureTheory.bumpOn`, `MeasureTheory.integral_bumpOn_ge`, `MeasureTheory.contDiff_bumpOn`,
  `MeasureTheory.iteratedDeriv_bumpOn_eq_zero_of_notMem`,
  `MeasureTheory.lipschitzWith_iteratedDeriv_bumpOn`: rescaled interval Beta bumps.
* `MeasureTheory.lipschitzWith_sum_of_disjoint_Ioo`,
  `MeasureTheory.lipschitzWith_radialMollification`,
  `MeasureTheory.isZolotarevTest_mollified_antideriv`: disjoint-sum Lipschitz stability and
  mollified Zolotarev test potentials.
-/

public section

open Filter Set Polynomial
open scoped ENNReal NNReal Topology ContDiff

namespace MeasureTheory

/-! ### Legendre uniform bound on $[-1, 1]$ -/

section LegendreBound

/-- Uniform bound $|P_n(x)| \le 1$ on $[-1, 1]$ for the classical Legendre polynomials. -/
theorem abs_legendre_eval_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.legendre n).eval x| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let P : ℝ[X] := Polynomial.legendre n
  let c : ℝ := (n : ℝ) * ((n : ℝ) + 1)
  have hc : 0 < c := by positivity
  let E : ℝ → ℝ := fun t ↦ (P.eval t) ^ 2 + ((1 - t ^ 2) / c) * ((derivative P).eval t) ^ 2
  have hE_diff : ∀ t : ℝ, HasDerivAt E ((2 * t / c) * ((derivative P).eval t) ^ 2) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ ↦ (P.eval s) ^ 2)
        (2 * P.eval t * (derivative P).eval t) t := by
      simpa [pow_one, mul_comm, mul_assoc, mul_left_comm] using (P.hasDerivAt t).fun_pow 2
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) / c) ((-2 * t) / c) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (0 - (2 * t ^ 1 * 1)) t :=
        (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).fun_pow 2)
      simpa using hsq.div_const c
    have hd3 : HasDerivAt (fun s : ℝ ↦ ((derivative P).eval s) ^ 2)
        (2 * (derivative P).eval t * (derivative^[2] P).eval t) t := by
      have h := ((derivative P).hasDerivAt t).fun_pow 2
      simpa [Function.iterate_succ_apply', Function.iterate_one, pow_one,
        mul_comm, mul_assoc, mul_left_comm] using h
    have hE := hd1.add (hd2.mul hd3)
    have hode := congr_arg (Polynomial.eval t) (Polynomial.legendre_ode n)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero]
      at hode
    refine hE.congr_deriv ?_
    have hc_ne : c ≠ 0 := hc.ne'
    field_simp [hc_ne]
    linear_combination (derivative P).eval t * hode
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun t ↦ (hE_diff t).continuousAt
  have hE_le : E x ≤ 1 := by
    rcases le_total x 0 with hx0 | hx0
    · have hanti : AntitoneOn E (Icc (-1 : ℝ) 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-1 : ℝ) 0)
          hE_cont.continuousOn (fun t _ ↦ (hE_diff t).hasDerivWithinAt) fun t ht ↦ ?_
        have ht_le : t ≤ 0 := (interior_subset ht).2
        exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le)
          (sq_nonneg _)
      have hle := hanti ⟨le_rfl, by norm_num⟩ ⟨hx.1, hx0⟩ hx.1
      have hE_neg : E (-1) = 1 := by
        dsimp [E, P]
        rw [Polynomial.legendre_eval_neg_one n]
        have hsq1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hsq1]
        ring
      rwa [hE_neg] at hle
    · have hmono : MonotoneOn E (Icc (0 : ℝ) 1) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
          hE_cont.continuousOn (fun t _ ↦ (hE_diff t).hasDerivWithinAt) fun t ht ↦ ?_
        have ht_ge : 0 ≤ t := (interior_subset ht).1
        exact mul_nonneg (div_nonneg (by linarith) hc.le) (sq_nonneg _)
      have hle := hmono ⟨hx0, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2
      have hE_pos : E 1 = 1 := by
        dsimp [E, P]
        rw [Polynomial.legendre_eval_one n]
        norm_num
      rwa [hE_pos] at hle
  have hrem_nonneg : 0 ≤ ((1 - x ^ 2) / c) * ((derivative P).eval x) ^ 2 := by
    have hx2 : x ^ 2 ≤ 1 := by
      rw [sq]
      exact abs_le_one_iff_mul_self_le_one.mp (abs_le.mpr hx)
    exact mul_nonneg (div_nonneg (by linarith) hc.le) (sq_nonneg _)
  have hsq : (P.eval x) ^ 2 ≤ 1 := by linarith
  exact abs_le_one_iff_mul_self_le_one.mpr (by rw [← sq]; exact hsq)

end LegendreBound

/-! ### Beta bump, Rodrigues identity, and subinterval integral lower bound -/

section BetaBump

/-- Symmetric Beta bump $B_k(u) = u^{k - 1}(1 - u)^{k - 1}$ on $\mathbb{R}$. -/
def betaBump (k : ℕ) (u : ℝ) : ℝ :=
  u ^ (k - 1) * (1 - u) ^ (k - 1)

/-- Definitional formula for `MeasureTheory.betaBump`. -/
theorem betaBump_def (k : ℕ) :
    betaBump k = fun u ↦ u ^ (k - 1) * (1 - u) ^ (k - 1) := by rfl

/-- Pointwise evaluation of `MeasureTheory.betaBump`. -/
@[simp, grind =] theorem betaBump_apply (k : ℕ) (u : ℝ) :
    betaBump k u = u ^ (k - 1) * (1 - u) ^ (k - 1) := by rfl

/-- Nonnegativity of `MeasureTheory.betaBump` on $[0, 1]$. -/
theorem betaBump_nonneg (k : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ betaBump k u :=
  mul_nonneg (pow_nonneg hu.1 _) (pow_nonneg (sub_nonneg.mpr hu.2) _)

/-- Rodrigues identity connecting the $(k - 1)$-st derivative of `betaBump k` to
`Polynomial.legendre (k - 1)`. -/
theorem iteratedDeriv_betaBump_eq_legendre (k : ℕ) (hk : 1 ≤ k) (u : ℝ) :
    iteratedDeriv (k - 1) (betaBump k) u =
      ((k - 1).factorial : ℝ) * (Polynomial.legendre (k - 1)).eval (1 - 2 * u) := by
  rcases k with _ | m
  · omega
  simp only [Nat.succ_sub_one]
  let pℤ : ℤ[X] := X ^ m * (1 - X) ^ m
  let pℝ : ℝ[X] := X ^ m * (1 - X) ^ m
  have hp_map : pℤ.map (algebraMap ℤ ℝ) = pℝ := by simp [pℤ, pℝ]
  have hrod := congr_arg (Polynomial.aeval (R := ℤ) (A := ℝ) u)
    (Polynomial.factorial_mul_shiftedLegendre_eq m)
  rw [map_mul, map_natCast] at hrod
  have h1 : u = (1 - (1 - 2 * u)) / 2 := by ring
  conv_lhs at hrod => rw [h1]
  rw [← Polynomial.legendre_eval m (1 - 2 * u)] at hrod
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.iterate_derivative_map,
    hp_map] at hrod
  have hbeta : betaBump (m + 1) = fun t ↦ pℝ.eval t := by
    ext t; simp [betaBump_apply, pℝ]
  rw [hbeta, Polynomial.iteratedDeriv]
  dsimp only
  rw [← hrod]

/-- Uniform derivative bound $|B_k^{(k-1)}(u)| \le (k - 1)!$ on $[0, 1]$ for $k \ge 1$. -/
theorem abs_iteratedDeriv_betaBump_le (k : ℕ) (hk : 1 ≤ k) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |iteratedDeriv (k - 1) (betaBump k) u| ≤ ((k - 1).factorial : ℝ) := by
  rw [iteratedDeriv_betaBump_eq_legendre k hk u, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  have hmem : 1 - 2 * u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  simpa using mul_le_mul_of_nonneg_left (abs_legendre_eval_le_one (k - 1) hmem)
    (Nat.cast_nonneg _)

private lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b =
      ((a.factorial * b.factorial : ℕ) : ℝ) / (((a + b + 1).factorial : ℕ) : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, add_zero, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero a), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have ha_ne : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
    have ha1_ne : ((a : ℝ) + 1) ≠ 0 := by positivity
    field_simp [ha_ne, ha1_ne]
  | succ b ih =>
    let uF : ℝ → ℝ := fun t ↦ t ^ (a + 1) / ((a : ℝ) + 1)
    let vF : ℝ → ℝ := fun t ↦ (1 - t) ^ (b + 1)
    let uF' : ℝ → ℝ := fun t ↦ t ^ a
    let vF' : ℝ → ℝ := fun t ↦ -((b : ℝ) + 1) * (1 - t) ^ b
    have hu : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt uF (uF' t) t := fun t _ ↦ by
      have hd := ((hasDerivAt_id t).fun_pow (a + 1)).div_const ((a : ℝ) + 1)
      refine hd.congr_deriv ?_
      have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
      simp only [uF', id_eq, Nat.add_sub_cancel, mul_one]
      push_cast
      field_simp [ha1]
    have hv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt vF (vF' t) t := fun t _ ↦ by
      have hd := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).fun_pow (b + 1)
      refine hd.congr_deriv ?_
      simp [vF']; ring
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((continuous_pow a).intervalIntegrable 0 1)
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow b)).intervalIntegrable 0 1)
    have hleft : ∫ t in (0 : ℝ)..1, uF' t * vF t =
        uF 1 * vF 1 - uF 0 * vF 0 - ∫ t in (0 : ℝ)..1, uF t * vF' t := by
      linarith [hibp]
    have hbdry : uF 1 * vF 1 - uF 0 * vF 0 = 0 := by
      simp [uF, vF, zero_pow (Nat.succ_ne_zero a)]
    have hrhs : ∫ t in (0 : ℝ)..1, uF t * vF' t =
        -(((b : ℝ) + 1) / ((a : ℝ) + 1)) * ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b := by
      have hcongr : (fun t : ℝ ↦ uF t * vF' t) =
          fun t : ℝ ↦ (-(((b : ℝ) + 1) / ((a : ℝ) + 1))) * (t ^ (a + 1) * (1 - t) ^ b) := by
        ext t; simp [uF, vF']; ring
      rw [hcongr, intervalIntegral.integral_const_mul]
    rw [show (fun t : ℝ ↦ t ^ a * (1 - t) ^ (b + 1)) = fun t ↦ uF' t * vF t from rfl, hleft,
      hbdry, zero_sub, hrhs, ih (a + 1)]
    have hpos1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    have hpos3 : (((a + (b + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have heq_fac : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [heq_fac]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hpos1, hpos3]

/-- Unit-interval Beta integral $\int_0^1 B_k(u)\,\mathrm{d}u = (k - 1)!^2 / (2k - 1)!$ for
$k \ge 1$. -/
theorem integral_betaBump_unit (k : ℕ) (hk : 1 ≤ k) :
    ∫ u in (0 : ℝ)..1, betaBump k u =
      ((k - 1).factorial : ℝ) ^ 2 / ((2 * k - 1).factorial : ℝ) := by
  simp only [betaBump_def]
  rw [integral_pow_mul_one_sub_pow (k - 1) (k - 1)]
  have hsum : (k - 1) + (k - 1) + 1 = 2 * k - 1 := by omega
  rw [hsum, Nat.cast_mul, ← sq]

/-- Subinterval lower bound on the symmetric Beta integral for $0 \le x \le y \le 1$ and
$k \ge 1$. -/
theorem integral_betaBump_ge (k : ℕ) (hk : 1 ≤ k) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ((k - 1).factorial : ℝ) ^ 2 / ((2 * k - 1).factorial : ℝ) * (y - x) ^ k ≤
      ∫ u in x..y, betaBump k u := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp [zero_pow (by omega : k ≠ 0)]
  set Δ : ℝ := y - x
  have hΔ : 0 < Δ := sub_pos.mpr hlt
  have hsub : ∫ u in x..y, betaBump k u = Δ * ∫ s in (0 : ℝ)..1, betaBump k (Δ * s + x) := by
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := betaBump k) hΔ.ne' x
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul, Δ] at hcomp ⊢
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hΔ.ne', one_mul]
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      Δ ^ (k - 1) * betaBump k s ≤ betaBump k (Δ * s + x) := by
    intro s hs
    have hprod_nonneg : 0 ≤ Δ * (s * (1 - s)) :=
      mul_nonneg hΔ.le (mul_nonneg hs.1 (sub_nonneg.mpr hs.2))
    have hprod_le : Δ * (s * (1 - s)) ≤ (Δ * s + x) * (1 - (Δ * s + x)) := by
      have ha : 0 ≤ x := hx
      have hb : 0 ≤ 1 - y := sub_nonneg.mpr hy
      have hid : (Δ * s + x) * (1 - (Δ * s + x)) - Δ * (s * (1 - s)) =
          x * (1 - y) + x * Δ * (1 - s) ^ 2 + (1 - y) * Δ * s ^ 2 := by
        dsimp [Δ]; ring
      nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hΔ.le) (sq_nonneg (1 - s)),
        mul_nonneg (mul_nonneg hb hΔ.le) (sq_nonneg s)]
    have hpow := pow_le_pow_left₀ hprod_nonneg hprod_le (k - 1)
    simpa only [betaBump_apply, mul_pow, mul_assoc] using hpow
  have hcont1 : Continuous fun s : ℝ ↦ Δ ^ (k - 1) * betaBump k s := by
    change Continuous fun s : ℝ ↦ Δ ^ (k - 1) * (s ^ (k - 1) * (1 - s) ^ (k - 1))
    fun_prop
  have hcont2 : Continuous fun s : ℝ ↦ betaBump k (Δ * s + x) := by
    change Continuous fun s : ℝ ↦ (Δ * s + x) ^ (k - 1) * (1 - (Δ * s + x)) ^ (k - 1)
    fun_prop
  have hint := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1) hpt
  rw [intervalIntegral.integral_const_mul, integral_betaBump_unit k hk] at hint
  rw [hsub]
  calc ((k - 1).factorial : ℝ) ^ 2 / ((2 * k - 1).factorial : ℝ) * Δ ^ k
      = Δ * (Δ ^ (k - 1) * (((k - 1).factorial : ℝ) ^ 2 / ((2 * k - 1).factorial : ℝ))) := by
        have hkpow : Δ ^ k = Δ * Δ ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        rw [hkpow]; ring
    _ ≤ Δ * ∫ s in (0 : ℝ)..1, betaBump k (Δ * s + x) :=
        mul_le_mul_of_nonneg_left hint hΔ.le

end BetaBump

/-! ### Piecewise interval Beta bumps and mollified Zolotarev test functions -/

section BumpOn

/-- Piecewise rescaled Beta bump supported on $(a, b)$, given by
$(b - a)^{k - 1} B_k((x - a)/(b - a))$ on $(a, b)$ and $0$ elsewhere. -/
noncomputable def bumpOn (k : ℕ) (a b x : ℝ) : ℝ :=
  if x ∈ Ioo a b then (b - a) ^ (k - 1) * betaBump k ((x - a) / (b - a)) else 0

/-- Definitional formula for `MeasureTheory.bumpOn`. -/
theorem bumpOn_def (k : ℕ) (a b : ℝ) :
    bumpOn k a b =
      fun x ↦ if x ∈ Ioo a b then (b - a) ^ (k - 1) * betaBump k ((x - a) / (b - a)) else 0 := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.bumpOn`. -/
@[simp, grind =] theorem bumpOn_apply (k : ℕ) (a b x : ℝ) :
    bumpOn k a b x =
      if x ∈ Ioo a b then (b - a) ^ (k - 1) * betaBump k ((x - a) / (b - a)) else 0 := by
  rfl

/-- Nonnegativity of `MeasureTheory.bumpOn` on $\mathbb{R}$. -/
theorem bumpOn_nonneg (k : ℕ) (a b x : ℝ) : 0 ≤ bumpOn k a b x := by
  rw [bumpOn_apply]
  split_ifs with hx
  · have hba : 0 < b - a := sub_pos.mpr (hx.1.trans hx.2)
    refine mul_nonneg (pow_nonneg hba.le _) (betaBump_nonneg k ?_)
    exact ⟨div_nonneg (sub_nonneg.mpr hx.1.le) hba.le,
      div_le_one_of_le₀ (by linarith [hx.2]) hba.le⟩
  · exact le_rfl

/-- `MeasureTheory.bumpOn` vanishes outside $(a, b)$. -/
theorem bumpOn_eq_zero_of_notMem (k : ℕ) {a b x : ℝ} (hx : x ∉ Ioo a b) :
    bumpOn k a b x = 0 := by
  simp [hx]

/-- `MeasureTheory.bumpOn` vanishes identically when $b \le a$. -/
theorem bumpOn_eq_zero_of_le (k : ℕ) {a b : ℝ} (hba : b ≤ a) : bumpOn k a b = 0 := by
  ext x
  exact bumpOn_eq_zero_of_notMem k fun hx ↦ absurd (hx.1.trans hx.2) (not_lt_of_ge hba)

/-- Upper bound on `MeasureTheory.bumpOn` in terms of the interval length $(b - a)^{k-1}$. -/
theorem bumpOn_le (k : ℕ) {a b : ℝ} (hab : a < b) (x : ℝ) :
    bumpOn k a b x ≤ (b - a) ^ (k - 1) := by
  rw [bumpOn_apply]
  split_ifs with hx
  · have hba : 0 < b - a := sub_pos.mpr hab
    have hu0 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1.le) hba.le
    have hu1 : (x - a) / (b - a) ≤ 1 := div_le_one_of_le₀ (by linarith [hx.2]) hba.le
    have hle1 : betaBump k ((x - a) / (b - a)) ≤ 1 := by
      rw [betaBump_apply]
      exact (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr hu1) _)
        (pow_le_one₀ hu0 hu1)).trans (pow_le_one₀ (sub_nonneg.mpr hu1) (by linarith))
    exact mul_le_of_le_one_right (pow_nonneg hba.le _) hle1
  · exact pow_nonneg (sub_pos.mpr hab).le _

/-- At order $k = 1$, `MeasureTheory.bumpOn 1 a b` is the indicator function of $(a, b)$. -/
theorem bumpOn_one_eq_indicator (a b x : ℝ) :
    bumpOn 1 a b x = (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ Ioo a b <;> simp [bumpOn_apply, hx]

/-- Borel measurability of `MeasureTheory.bumpOn`. -/
theorem measurable_bumpOn (k : ℕ) (a b : ℝ) : Measurable (bumpOn k a b) := by
  rw [bumpOn_def]
  have hpoly : Measurable fun x : ℝ ↦ (b - a) ^ (k - 1) * betaBump k ((x - a) / (b - a)) := by
    simp only [betaBump_apply]
    exact Continuous.measurable (by fun_prop)
  exact hpoly.ite measurableSet_Ioo measurable_const

/-- Subinterval integral lower bound for `MeasureTheory.bumpOn` on $[x, y] \subseteq [a, b]$. -/
theorem integral_bumpOn_ge (k : ℕ) (hk : 1 ≤ k) {a b x y : ℝ} (hab : a < b)
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    ((k - 1).factorial : ℝ) ^ 2 / ((2 * k - 1).factorial : ℝ) * (y - x) ^ k ≤
      ∫ u in x..y, bumpOn k a b u := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let p : ℝ → ℝ := fun u ↦ (b - a) ^ (k - 1) * betaBump k ((u - a) / (b - a))
  have hcongr : ∫ u in x..y, bumpOn k a b u = ∫ u in x..y, p u := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u ∂volume, u ≠ a ∧ u ≠ b :=
      (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
    filter_upwards [hne] with u hu hmem
    rw [uIoc_of_le hxy] at hmem
    have hu_mem : u ∈ Ioo a b := ⟨lt_of_le_of_ne (hax.trans hmem.1.le) hu.1.symm,
      lt_of_le_of_ne (hmem.2.trans hyb) hu.2⟩
    simp [bumpOn_apply, p, hu_mem]
  rw [hcongr]
  have hcomp : ∫ u in x..y, p u =
      (b - a) ^ k * ∫ v in ((x - a) / (b - a))..((y - a) / (b - a)), betaBump k v := by
    have hmul : ∫ u in x..y, p u =
        (b - a) ^ (k - 1) * ∫ u in x..y, betaBump k ((b - a)⁻¹ * u + (-a / (b - a))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp [p]; ring_nf
    have hsub := intervalIntegral.integral_comp_mul_add (a := x) (b := y)
      (f := betaBump k) (inv_ne_zero hba.ne') (-a / (b - a))
    rw [smul_eq_mul, inv_inv] at hsub
    have ha1 : (b - a)⁻¹ * x + -a / (b - a) = (x - a) / (b - a) := by ring
    have ha2 : (b - a)⁻¹ * y + -a / (b - a) = (y - a) / (b - a) := by ring
    rw [ha1, ha2] at hsub
    rw [hmul, hsub, ← mul_assoc, ← pow_succ]
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1]
  rw [hcomp]
  have hx0 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hax) hba.le
  have hxy' : (x - a) / (b - a) ≤ (y - a) / (b - a) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hxy a) hba.le
  have hy1 : (y - a) / (b - a) ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right hyb a) hba.le
  have hge := integral_betaBump_ge k hk hx0 hxy' hy1
  have hmul := mul_le_mul_of_nonneg_left hge (pow_nonneg hba.le k)
  calc ((k - 1).factorial : ℝ) ^ 2 / ((2 * k - 1).factorial : ℝ) * (y - x) ^ k
      = (b - a) ^ k * (((k - 1).factorial : ℝ) ^ 2 / ((2 * k - 1).factorial : ℝ) *
          ((y - a) / (b - a) - (x - a) / (b - a)) ^ k) := by
        have hdiff : (y - a) / (b - a) - (x - a) / (b - a) = (y - x) / (b - a) := by ring
        rw [hdiff, div_pow]
        field_simp [hba.ne']
    _ ≤ (b - a) ^ k * ∫ v in ((x - a) / (b - a))..((y - a) / (b - a)), betaBump k v := hmul

private lemma iteratedDeriv_comp_sub_const_pow (m i : ℕ) (a : ℝ) (hi : i < m) :
    iteratedDeriv i (fun t : ℝ ↦ (t - a) ^ m) a = 0 := by
  have heq : (fun t : ℝ ↦ (t - a) ^ m) = fun t : ℝ ↦ ((fun y : ℝ ↦ y ^ m) (t + (-a))) := by
    ext t; simp [sub_eq_add_neg]
  rw [heq, iteratedDeriv_comp_add_const i (fun y : ℝ ↦ y ^ m) (-a)]
  dsimp only
  rw [iteratedDeriv_pow]
  simp [zero_pow (by omega : m - i ≠ 0)]

private lemma iteratedDeriv_comp_const_sub_pow (m i : ℕ) (b : ℝ) (hi : i < m) :
    iteratedDeriv i (fun t : ℝ ↦ (b - t) ^ m) b = 0 := by
  let g : ℝ → ℝ := fun z ↦ (fun y : ℝ ↦ y ^ m) ((-1 : ℝ) * z)
  have heq : (fun t : ℝ ↦ (b - t) ^ m) = fun t : ℝ ↦ g (t + (-b)) := by ext t; dsimp [g]; ring_nf
  rw [heq, iteratedDeriv_comp_add_const i g (-b)]
  dsimp only [g]
  rw [iteratedDeriv_comp_const_mul (f := fun y : ℝ ↦ y ^ m)
    ((contDiff_id.pow m).of_le (WithTop.coe_le_coe.mpr le_top)) (-1)]
  dsimp only
  rw [iteratedDeriv_pow]
  simp [zero_pow (by omega : m - i ≠ 0)]

private noncomputable def bumpPoly (k : ℕ) (a b x : ℝ) : ℝ :=
  (b - a) ^ (k - 1) * betaBump k ((x - a) / (b - a))

private lemma contDiff_bumpPoly (k : ℕ) (a b : ℝ) : ContDiff ℝ ∞ (bumpPoly k a b) := by
  have heq : bumpPoly k a b = fun x : ℝ ↦ (b - a) ^ (k - 1) *
      (((x - a) / (b - a)) ^ (k - 1) * (1 - (x - a) / (b - a)) ^ (k - 1)) := by
    ext x; simp [bumpPoly, betaBump_apply]
  rw [heq]
  exact contDiff_const.mul ((((contDiff_id.sub contDiff_const).div_const _).pow _).mul
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).div_const _)).pow _))

private lemma bumpPoly_eq_factored (k : ℕ) {a b : ℝ} (hab : a < b) :
    bumpPoly k a b =
      fun x : ℝ ↦ ((b - a) ^ (k - 1))⁻¹ * ((x - a) ^ (k - 1) * (b - x) ^ (k - 1)) := by
  ext x
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [bumpPoly, betaBump_apply]
  have h1 : 1 - (x - a) / (b - a) = (b - x) / (b - a) := by field_simp [hba]; ring
  rw [h1, div_pow, div_pow]
  field_simp [hba]

private lemma iteratedDeriv_bumpPoly_endpoint (k j : ℕ) {a b : ℝ} (hab : a < b)
    (hj : j < k - 1) :
    iteratedDeriv j (bumpPoly k a b) a = 0 ∧ iteratedDeriv j (bumpPoly k a b) b = 0 := by
  rw [bumpPoly_eq_factored k hab]
  set c : ℝ := ((b - a) ^ (k - 1))⁻¹
  let f : ℝ → ℝ := fun t ↦ (t - a) ^ (k - 1)
  let g : ℝ → ℝ := fun t ↦ (b - t) ^ (k - 1)
  have hf : ContDiff ℝ ∞ f := (contDiff_id.sub contDiff_const).pow _
  have hg : ContDiff ℝ ∞ g := (contDiff_const.sub contDiff_id).pow _
  have hfg : (fun t : ℝ ↦ (t - a) ^ (k - 1) * (b - t) ^ (k - 1)) = f * g := rfl
  have hprod : ∀ x : ℝ,
      iteratedDeriv j (fun t ↦ c * ((t - a) ^ (k - 1) * (b - t) ^ (k - 1))) x =
      c * ∑ i ∈ Finset.range (j + 1), ↑(j.choose i) *
        iteratedDeriv i f x * iteratedDeriv (j - i) g x := fun x ↦ by
    rw [iteratedDeriv_const_mul _
      ((hf.mul hg).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt, hfg]
    rw [iteratedDeriv_mul (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      (hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
  constructor
  · rw [hprod a]
    have hzero : ∀ i ∈ Finset.range (j + 1),
        ↑(j.choose i) * iteratedDeriv i f a * iteratedDeriv (j - i) g a = 0 := fun i hi ↦ by
      have him : i < k - 1 := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj
      dsimp only [f]
      rw [iteratedDeriv_comp_sub_const_pow (k - 1) i a him]
      simp
    simp [Finset.sum_eq_zero hzero]
  · rw [hprod b]
    have hzero : ∀ i ∈ Finset.range (j + 1),
        ↑(j.choose i) * iteratedDeriv i f b * iteratedDeriv (j - i) g b = 0 := fun i hi ↦ by
      have him : j - i < k - 1 := Nat.lt_of_le_of_lt (Nat.sub_le j i) hj
      dsimp only [g]
      rw [iteratedDeriv_comp_const_sub_pow (k - 1) (j - i) b him]
      simp
    simp [Finset.sum_eq_zero hzero]

private noncomputable def bumpDeriv (k : ℕ) (a b : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Ioo a b then iteratedDeriv j (bumpPoly k a b) x else 0

private lemma bumpDeriv_eq_comp_clamp (k j : ℕ) {a b : ℝ} (hab : a < b) (hj : j < k - 1) :
    bumpDeriv k a b j = fun x : ℝ ↦ iteratedDeriv j (bumpPoly k a b) (max a (min b x)) := by
  ext x
  have hend := iteratedDeriv_bumpPoly_endpoint k j hab hj
  dsimp [bumpDeriv]
  rcases le_or_gt x a with hxa | hax
  · have hnot : x ∉ Ioo a b := fun hx ↦ absurd hxa (not_le_of_gt hx.1)
    have hcl : max a (min b x) = a := by
      rw [min_eq_right (hxa.trans hab.le), max_eq_left hxa]
    simp [hnot, hcl, hend.1]
  · rcases lt_or_ge x b with hxb | hbx
    · have hmem : x ∈ Ioo a b := ⟨hax, hxb⟩
      have hcl : max a (min b x) = x := by
        rw [min_eq_right hxb.le, max_eq_right hax.le]
      simp [hmem, hcl]
    · have hnot : x ∉ Ioo a b := fun hx ↦ absurd hbx (not_le_of_gt hx.2)
      have hcl : max a (min b x) = b := by
        rw [min_eq_left hbx, max_eq_right hab.le]
      simp [hnot, hcl, hend.2]

private lemma continuous_bumpDeriv (k j : ℕ) {a b : ℝ} (hab : a < b) (hj : j < k - 1) :
    Continuous (bumpDeriv k a b j) := by
  rw [bumpDeriv_eq_comp_clamp k j hab hj]
  have hcont : Continuous (iteratedDeriv j (bumpPoly k a b)) :=
    (contDiff_bumpPoly k a b).continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)
  exact hcont.comp (continuous_const.max (continuous_const.min continuous_id))

private lemma hasDerivAt_bumpDeriv (k j : ℕ) {a b : ℝ} (hab : a < b) (hj : j + 1 < k - 1) :
    ∀ x : ℝ, HasDerivAt (bumpDeriv k a b j) (bumpDeriv k a b (j + 1) x) x := by
  intro x
  have hend0 := iteratedDeriv_bumpPoly_endpoint k j hab (Nat.lt_of_succ_lt hj)
  have hend1 := iteratedDeriv_bumpPoly_endpoint k (j + 1) hab hj
  have hp_diff : ∀ t : ℝ, HasDerivAt (iteratedDeriv j (bumpPoly k a b))
      (iteratedDeriv (j + 1) (bumpPoly k a b) t) t := fun t ↦ by
    rw [iteratedDeriv_succ]
    exact (((contDiff_bumpPoly k a b).differentiable_iteratedDeriv j
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top j))).differentiableAt).hasDerivAt
  rcases lt_trichotomy x a with hxa | hxa_eq | hax
  · have hev : bumpDeriv k a b j =ᶠ[𝓝 x] 0 := by
      filter_upwards [eventually_lt_nhds hxa] with t ht
      have hnot : t ∉ Ioo a b := fun h ↦ absurd ht (not_lt_of_gt h.1)
      simp [bumpDeriv, hnot]
    have hnot : x ∉ Ioo a b := fun h ↦ absurd hxa (not_lt_of_gt h.1)
    simpa [bumpDeriv, hnot] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · have hnot : a ∉ Ioo a b := fun h ↦ lt_irrefl a h.1
    have hleft : HasDerivWithinAt (bumpDeriv k a b j) 0 (Iic a) a := by
      have hev : EqOn (bumpDeriv k a b j) (fun _ ↦ (0 : ℝ)) (Iic a) := fun t ht ↦ by
        have ht_not : t ∉ Ioo a b := fun h ↦ absurd ht (not_le_of_gt h.1)
        simp [bumpDeriv, ht_not]
      exact (hasDerivWithinAt_const a (Iic a) (0 : ℝ)).congr hev (hev le_rfl)
    have hright : HasDerivWithinAt (bumpDeriv k a b j) 0 (Ici a) a := by
      have hnh : Ico a b ∈ 𝓝[Ici a] a := Ico_mem_nhdsGE hab
      have hev : bumpDeriv k a b j =ᶠ[𝓝[Ici a] a] iteratedDeriv j (bumpPoly k a b) := by
        filter_upwards [hnh] with t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hxt
        · simp [bumpDeriv, hnot, hend0.1]
        · have ht_mem : t ∈ Ioo a b := ⟨hxt, ht.2⟩
          simp [bumpDeriv, ht_mem]
      have hhd := (hp_diff a).hasDerivWithinAt.congr_of_eventuallyEq hev
        (by simp [bumpDeriv, hnot, hend0.1])
      simpa [hend1.1] using hhd
    have hunion : HasDerivAt (bumpDeriv k a b j) 0 a := by
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact hleft.union hright
    rw [hxa_eq]
    simpa [bumpDeriv, hnot] using hunion
  · rcases lt_trichotomy x b with hxb | hxb_eq | hbx
    · have hmem : x ∈ Ioo a b := ⟨hax, hxb⟩
      have hev : bumpDeriv k a b j =ᶠ[𝓝 x] iteratedDeriv j (bumpPoly k a b) := by
        filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
        simp [bumpDeriv, ht]
      simpa [bumpDeriv, hmem] using (hp_diff x).congr_of_eventuallyEq hev
    · have hnot : b ∉ Ioo a b := fun h ↦ lt_irrefl b h.2
      have hleft : HasDerivWithinAt (bumpDeriv k a b j) 0 (Iic b) b := by
        have hnh : Ioc a b ∈ 𝓝[Iic b] b := Ioc_mem_nhdsLE hab
        have hev : bumpDeriv k a b j =ᶠ[𝓝[Iic b] b] iteratedDeriv j (bumpPoly k a b) := by
          filter_upwards [hnh] with t ht
          rcases eq_or_lt_of_le ht.2 with rfl | htb
          · simp [bumpDeriv, hnot, hend0.2]
          · have ht_mem : t ∈ Ioo a b := ⟨ht.1, htb⟩
            simp [bumpDeriv, ht_mem]
        have hhd := (hp_diff b).hasDerivWithinAt.congr_of_eventuallyEq hev
          (by simp [bumpDeriv, hnot, hend0.2])
        simpa [hend1.2] using hhd
      have hright : HasDerivWithinAt (bumpDeriv k a b j) 0 (Ici b) b := by
        have hev : EqOn (bumpDeriv k a b j) (fun _ ↦ (0 : ℝ)) (Ici b) := fun t ht ↦ by
          have ht_not : t ∉ Ioo a b := fun h ↦ absurd ht (not_le_of_gt h.2)
          simp [bumpDeriv, ht_not]
        exact (hasDerivWithinAt_const b (Ici b) (0 : ℝ)).congr hev (hev le_rfl)
      have hunion : HasDerivAt (bumpDeriv k a b j) 0 b := by
        rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
        exact hleft.union hright
      rw [hxb_eq]
      simpa [bumpDeriv, hnot] using hunion
    · have hev : bumpDeriv k a b j =ᶠ[𝓝 x] 0 := by
        filter_upwards [eventually_gt_nhds hbx] with t ht
        have ht_not : t ∉ Ioo a b := fun h ↦ absurd ht (not_lt_of_gt h.2)
        simp [bumpDeriv, ht_not]
      have hnot : x ∉ Ioo a b := fun h ↦ absurd hbx (not_lt_of_gt h.2)
      simpa [bumpDeriv, hnot] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private lemma contDiff_and_iteratedDeriv_bumpDeriv (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (hab : a < b) :
    ∀ r m : ℕ, m + r ≤ k - 2 →
      ContDiff ℝ (r : ℕ∞ω) (bumpDeriv k a b m) ∧
        iteratedDeriv r (bumpDeriv k a b m) = bumpDeriv k a b (m + r) := by
  intro r
  induction r with
  | zero =>
    intro m hm
    refine ⟨contDiff_zero.mpr (continuous_bumpDeriv k m hab (by omega)), by simp⟩
  | succ r ih =>
    intro m hm
    have hd := hasDerivAt_bumpDeriv k m hab (by omega)
    have hdiff : Differentiable ℝ (bumpDeriv k a b m) := fun x ↦ (hd x).differentiableAt
    have hderiv : deriv (bumpDeriv k a b m) = bumpDeriv k a b (m + 1) := by
      ext x; exact (hd x).deriv
    have ihr := ih (m + 1) (by omega)
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun hω ↦ absurd hω (WithTop.coe_ne_top), ?_⟩
      rw [hderiv]
      exact ihr.1
    · rw [iteratedDeriv_succ', hderiv, ihr.2, add_assoc, add_comm 1 r]

private lemma contDiff_and_iteratedDeriv_bumpOn (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (hab : a < b) :
    ContDiff ℝ ((k - 2 : ℕ) : ℕ∞ω) (bumpOn k a b) ∧
      iteratedDeriv (k - 2) (bumpOn k a b) = bumpDeriv k a b (k - 2) := by
  have heq : bumpOn k a b = bumpDeriv k a b 0 := by
    ext x; simp [bumpOn_apply, bumpDeriv, bumpPoly]
  rw [heq]
  simpa [zero_add] using contDiff_and_iteratedDeriv_bumpDeriv k hk hab (k - 2) 0 (by omega)

private lemma lipschitzWith_bumpDeriv_last (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (hab : a < b) :
    LipschitzWith ((k - 1).factorial : ℝ≥0) (bumpDeriv k a b (k - 2)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hshift : bumpPoly k a b = fun x : ℝ ↦
      (b - a) ^ (k - 1) * (fun y : ℝ ↦ betaBump k (y + (-a / (b - a)))) ((b - a)⁻¹ * x) := by
    ext x
    simp only [bumpPoly]
    congr 2
    field_simp [hba.ne']
    ring
  have hbeta_cd : ContDiff ℝ ((k - 1 : ℕ) : ℕ∞ω)
      (fun y : ℝ ↦ betaBump k (y + (-a / (b - a)))) := by
    have hcd : ContDiff ℝ ∞ (betaBump k) := by
      change ContDiff ℝ ∞ fun t : ℝ ↦ t ^ (k - 1) * (1 - t) ^ (k - 1)
      exact (contDiff_id.pow _).mul ((contDiff_const.sub contDiff_id).pow _)
    exact (hcd.comp (contDiff_id.add contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hp_deriv : ∀ u ∈ Icc a b,
      ‖deriv (iteratedDeriv (k - 2) (bumpPoly k a b)) u‖ ≤ ((k - 1).factorial : ℝ) := by
    intro u hu
    rw [← iteratedDeriv_succ, show k - 2 + 1 = k - 1 by omega, hshift]
    have hcd2 : ContDiffAt ℝ ((k - 1 : ℕ) : ℕ∞ω)
        (fun x : ℝ ↦ (fun y : ℝ ↦ betaBump k (y + (-a / (b - a)))) ((b - a)⁻¹ * x)) u :=
      (hbeta_cd.comp ((contDiff_const.mul contDiff_id).of_le
        (WithTop.coe_le_coe.mpr le_top))).contDiffAt
    rw [iteratedDeriv_const_mul ((b - a) ^ (k - 1)) hcd2]
    rw [iteratedDeriv_comp_const_mul hbeta_cd (b - a)⁻¹]
    dsimp only
    rw [iteratedDeriv_comp_add_const]
    dsimp only
    have harg : (b - a)⁻¹ * u + -a / (b - a) = (u - a) / (b - a) := by ring
    rw [harg, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hba.ne', one_pow, one_mul]
    rw [Real.norm_eq_abs]
    refine abs_iteratedDeriv_betaBump_le k (by omega) ?_
    exact ⟨div_nonneg (sub_nonneg.mpr hu.1) hba.le,
      div_le_one_of_le₀ (sub_le_sub_right hu.2 a) hba.le⟩
  have hdiff : ∀ u ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv (k - 2) (bumpPoly k a b)) u :=
    fun u _ ↦ ((contDiff_bumpPoly k a b).differentiable_iteratedDeriv (k - 2)
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (k - 2)))).differentiableAt
  have hmvt : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      ‖iteratedDeriv (k - 2) (bumpPoly k a b) v -
        iteratedDeriv (k - 2) (bumpPoly k a b) u‖ ≤ ((k - 1).factorial : ℝ) * ‖v - u‖ :=
    fun u hu v hv ↦ (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hdiff hp_deriv hu hv
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [bumpDeriv_eq_comp_clamp k (k - 2) hab (by omega)]
  set cx := max a (min b x)
  set cy := max a (min b y)
  have hcx : cx ∈ Icc a b := ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hcy : cy ∈ Icc a b := ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hmax : |cx - cy| ≤ |min b x - min b y| := by
    rw [abs_le]; constructor <;> cases max_cases a (min b x) <;> cases max_cases a (min b y) <;>
      linarith [le_abs_self (min b x - min b y), neg_le_abs (min b x - min b y)]
  have hmin : |min b x - min b y| ≤ |x - y| := by
    rw [abs_le]; constructor <;> cases min_cases b x <;> cases min_cases b y <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  have hclamp : ‖cx - cy‖ ≤ ‖x - y‖ := by
    simpa only [Real.norm_eq_abs] using hmax.trans hmin
  calc ‖iteratedDeriv (k - 2) (bumpPoly k a b) cx - iteratedDeriv (k - 2) (bumpPoly k a b) cy‖
      ≤ ((k - 1).factorial : ℝ) * ‖cx - cy‖ := hmvt cy hcy cx hcx
    _ ≤ ((k - 1).factorial : ℝ) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hclamp (Nat.cast_nonneg _)

/-- For $k \ge 2$, `MeasureTheory.bumpOn k a b` belongs to $C^{k - 2}(\mathbb{R})$. -/
theorem contDiff_bumpOn (k : ℕ) (hk : 2 ≤ k) (a b : ℝ) :
    ContDiff ℝ ((k - 2 : ℕ) : ℕ∞ω) (bumpOn k a b) := by
  rcases lt_or_ge a b with hab | hba
  · exact (contDiff_and_iteratedDeriv_bumpOn k hk hab).1
  · rw [bumpOn_eq_zero_of_le k hba]
    exact contDiff_zero_fun

/-- For $k \ge 2$, the $(k - 2)$-nd derivative of `MeasureTheory.bumpOn k a b` vanishes outside
$(a, b)$. -/
theorem iteratedDeriv_bumpOn_eq_zero_of_notMem (k : ℕ) (hk : 2 ≤ k) {a b x : ℝ}
    (hx : x ∉ Ioo a b) : iteratedDeriv (k - 2) (bumpOn k a b) x = 0 := by
  rcases lt_or_ge a b with hab | hba
  · rw [(contDiff_and_iteratedDeriv_bumpOn k hk hab).2]
    simp [bumpDeriv, hx]
  · rw [bumpOn_eq_zero_of_le k hba]
    simp

/-- For $k \ge 2$, the $(k - 2)$-nd derivative of `MeasureTheory.bumpOn k a b` is
$(k - 1)!$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_iteratedDeriv_bumpOn (k : ℕ) (hk : 2 ≤ k) (a b : ℝ) :
    LipschitzWith ((k - 1).factorial : ℝ≥0) (iteratedDeriv (k - 2) (bumpOn k a b)) := by
  rcases lt_or_ge a b with hab | hba
  · rw [(contDiff_and_iteratedDeriv_bumpOn k hk hab).2]
    exact lipschitzWith_bumpDeriv_last k hk hab
  · rw [bumpOn_eq_zero_of_le k hba, show iteratedDeriv (k - 2) (0 : ℝ → ℝ) = fun _ ↦ 0 by
      ext; simp]
    exact (LipschitzWith.const' (0 : ℝ)).weaken zero_le

end BumpOn

/-! ### Disjoint-interval Lipschitz summation and mollified test functions -/

section Mollification

/-- A finite sum of $L$-Lipschitz functions supported on pairwise disjoint open intervals is
$L$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_sum_of_disjoint_Ioo {ι : Type*} (F : Finset ι)
    (a b : ι → ℝ) (g : ι → ℝ → ℝ) (L : ℝ≥0)
    (hdisj : (F : Set ι).PairwiseDisjoint (fun i ↦ Ioo (a i) (b i)))
    (hsupp : ∀ i ∈ F, ∀ x : ℝ, x ∉ Ioo (a i) (b i) → g i x = 0)
    (hlip : ∀ i ∈ F, LipschitzWith L (g i)) :
    LipschitzWith L (fun x : ℝ ↦ ∑ i ∈ F, g i x) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have hval : ∀ z : ℝ, ∀ i ∈ F, z ∈ Ioo (a i) (b i) → (∑ j ∈ F, g j z) = g i z := by
    intro z i hi hzi
    refine Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ ?_
    have hnot : z ∉ Ioo (a j) (b j) := fun hzj ↦
      (hdisj hi hj hji.symm).notMem_of_mem_left hzi hzj
    exact hsupp j hj z hnot
  have hzero : ∀ z : ℝ, (∀ i ∈ F, z ∉ Ioo (a i) (b i)) → (∑ j ∈ F, g j z) = 0 :=
    fun z hz ↦ Finset.sum_eq_zero fun j hj ↦ hsupp j hj z (hz j hj)
  by_cases hx : ∃ i ∈ F, x ∈ Ioo (a i) (b i)
  · rcases hx with ⟨i, hi, hxi⟩
    rw [hval x i hi hxi]
    by_cases hy : ∃ j ∈ F, y ∈ Ioo (a j) (b j)
    · rcases hy with ⟨j, hj, hyj⟩
      rw [hval y j hj hyj]
      rcases eq_or_ne i j with rfl | hij
      · exact (lipschitzWith_iff_norm_sub_le.mp (hlip i hi)) x y
      · have hdj : Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)) := hdisj hi hj hij
        have hsep : b i ≤ a j ∨ b j ≤ a i := by
          by_contra hcon
          push Not at hcon
          let w := (max (a i) (a j) + min (b i) (b j)) / 2
          have hw_lo : max (a i) (a j) < min (b i) (b j) := by
            simp [lt_min_iff, max_lt_iff, hxi.1.trans hxi.2, hyj.1.trans hyj.2, hcon.1, hcon.2]
          have hwi : w ∈ Ioo (a i) (b i) :=
            ⟨lt_of_le_of_lt (le_max_left (a i) (a j)) (by dsimp [w]; linarith),
              lt_of_lt_of_le (by dsimp [w]; linarith) (min_le_left (b i) (b j))⟩
          have hwj : w ∈ Ioo (a j) (b j) :=
            ⟨lt_of_le_of_lt (le_max_right (a i) (a j)) (by dsimp [w]; linarith),
              lt_of_lt_of_le (by dsimp [w]; linarith) (min_le_right (b i) (b j))⟩
          exact hdj.notMem_of_mem_left hwi hwj
        rcases hsep with hle | hle
        · have hgi : g i (b i) = 0 := hsupp i hi (b i) (fun h ↦ lt_irrefl _ h.2)
          have hgj : g j (b i) = 0 := hsupp j hj (b i) (fun h ↦ absurd hle (not_le_of_gt h.1))
          have hi1 := (lipschitzWith_iff_norm_sub_le.mp (hlip i hi)) x (b i)
          have hj1 := (lipschitzWith_iff_norm_sub_le.mp (hlip j hj)) (b i) y
          rw [hgi, sub_zero] at hi1
          rw [hgj, zero_sub, norm_neg] at hj1
          simp_rw [Real.norm_eq_abs] at hi1 hj1 ⊢
          have hmid : |x - b i| + |b i - y| = |x - y| := by
            rw [abs_of_neg (sub_neg.mpr hxi.2), abs_of_neg (sub_neg.mpr (hle.trans_lt hyj.1)),
              abs_of_neg (sub_neg.mpr (hxi.2.trans_le (hle.trans hyj.1.le)))]
            ring
          calc |g i x - g j y| ≤ |g i x| + |g j y| := abs_sub _ _
            _ ≤ (L : ℝ) * |x - b i| + (L : ℝ) * |b i - y| := add_le_add hi1 hj1
            _ = (L : ℝ) * |x - y| := by rw [← mul_add, hmid]
        · have hgi : g i (a i) = 0 := hsupp i hi (a i) (fun h ↦ lt_irrefl _ h.1)
          have hgj : g j (a i) = 0 := hsupp j hj (a i) (fun h ↦ absurd hle (not_le_of_gt h.2))
          have hi1 := (lipschitzWith_iff_norm_sub_le.mp (hlip i hi)) x (a i)
          have hj1 := (lipschitzWith_iff_norm_sub_le.mp (hlip j hj)) (a i) y
          rw [hgi, sub_zero] at hi1
          rw [hgj, zero_sub, norm_neg] at hj1
          simp_rw [Real.norm_eq_abs] at hi1 hj1 ⊢
          have hmid : |x - a i| + |a i - y| = |x - y| := by
            rw [abs_of_pos (sub_pos.mpr hxi.1), abs_of_pos (sub_pos.mpr (hyj.2.trans_le hle)),
              abs_of_pos (sub_pos.mpr (hyj.2.trans_le (hle.trans hxi.1.le)))]
            ring
          calc |g i x - g j y| ≤ |g i x| + |g j y| := abs_sub _ _
            _ ≤ (L : ℝ) * |x - a i| + (L : ℝ) * |a i - y| := add_le_add hi1 hj1
            _ = (L : ℝ) * |x - y| := by rw [← mul_add, hmid]
    · push Not at hy
      rw [hzero y hy, ← hsupp i hi y (hy i hi)]
      exact (lipschitzWith_iff_norm_sub_le.mp (hlip i hi)) x y
  · push Not at hx
    rw [hzero x hx]
    by_cases hy : ∃ j ∈ F, y ∈ Ioo (a j) (b j)
    · rcases hy with ⟨j, hj, hyj⟩
      rw [hval y j hj hyj, ← hsupp j hj x (hx j hj)]
      exact (lipschitzWith_iff_norm_sub_le.mp (hlip j hj)) x y
    · push Not at hy
      rw [hzero y hy, sub_zero, norm_zero]
      exact mul_nonneg L.coe_nonneg (norm_nonneg _)

/-- Radial mollification by `normalizedRadialBump` preserves global Lipschitz constants. -/
theorem lipschitzWith_radialMollification {δ : ℝ} (hδ : 0 < δ) {L : ℝ≥0} {u : ℝ → ℝ}
    (hu : LipschitzWith L u) :
    LipschitzWith L (radialMollification normalizedRadialBump δ u) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have hi : ∀ z : ℝ,
      Integrable (fun w : ℝ ↦ u (z - w) * rescaledMollifier normalizedRadialBump δ w) volume :=
    fun z ↦ integrable_mul_rescaledMollifier_of_locallyIntegrable hδ
      (contDiff_normalizedRadialBump (n := (0 : ℕ∞))).continuous
      (fun _ hw ↦ normalizedRadialBump_eq_zero_of_one_le_norm hw)
      hu.continuous.locallyIntegrable z
  rw [radialMollification_apply, radialMollification_apply, ← integral_sub (hi x) (hi y)]
  calc ‖∫ w : ℝ, (u (x - w) * rescaledMollifier normalizedRadialBump δ w -
          u (y - w) * rescaledMollifier normalizedRadialBump δ w)‖
      ≤ ∫ w : ℝ, ‖u (x - w) * rescaledMollifier normalizedRadialBump δ w -
          u (y - w) * rescaledMollifier normalizedRadialBump δ w‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ w : ℝ, ‖u (x - w) - u (y - w)‖ * rescaledMollifier normalizedRadialBump δ w :=
        integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
          dsimp only
          rw [← sub_mul, norm_mul,
            Real.norm_of_nonneg (rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg w)])
    _ ≤ ∫ w : ℝ, ((L : ℝ) * ‖x - y‖) * rescaledMollifier normalizedRadialBump δ w := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w ↦
          mul_nonneg (norm_nonneg _)
            (rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg w))
          ((integrable_rescaledMollifier hδ integrable_normalizedRadialBump).const_mul _) ?_
        filter_upwards with w
        refine mul_le_mul_of_nonneg_right ?_
          (rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg w)
        simpa using (lipschitzWith_iff_norm_sub_le.mp hu) (x - w) (y - w)
    _ = (L : ℝ) * ‖x - y‖ := by
        rw [integral_const_mul, integral_rescaledMollifier hδ,
          integral_normalizedRadialBump, mul_one]

private lemma hasDerivAt_radialMollification {δ : ℝ} (hδ : 0 < δ) {u u' : ℝ → ℝ}
    (hu : ∀ x : ℝ, HasDerivAt u (u' x) x) (hu' : Continuous u') (x₀ : ℝ) :
    HasDerivAt (radialMollification normalizedRadialBump δ u)
      (radialMollification normalizedRadialBump δ u' x₀) x₀ := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt
  have hφ_cont : Continuous (normalizedRadialBump : ℝ → ℝ) :=
    (contDiff_normalizedRadialBump (n := (0 : ℕ∞))).continuous
  have hφ_supp : ∀ w : ℝ, 1 ≤ ‖w‖ → normalizedRadialBump w = 0 :=
    fun _ hw ↦ normalizedRadialBump_eq_zero_of_one_le_norm hw
  let s : Set ℝ := Ioo (x₀ - 1) (x₀ + 1)
  have hs : s ∈ 𝓝 x₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  let K : Set ℝ := Icc (x₀ - 1 - δ) (x₀ + 1 + δ)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'.continuousOn (s := K)
  let bound : ℝ → ℝ := fun w ↦ M * rescaledMollifier normalizedRadialBump δ w
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable
      (fun w : ℝ ↦ u (x - w) * rescaledMollifier normalizedRadialBump δ w) volume :=
    Filter.Eventually.of_forall fun x ↦ (integrable_mul_rescaledMollifier_of_locallyIntegrable
      hδ hφ_cont hφ_supp hu_cont.locallyIntegrable x).aestronglyMeasurable
  have hF_int := integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont hφ_supp
    hu_cont.locallyIntegrable x₀
  have hF'_int := integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont hφ_supp
    hu'.locallyIntegrable x₀
  have h_bound : ∀ᵐ w ∂volume, ∀ x ∈ s,
      ‖u' (x - w) * rescaledMollifier normalizedRadialBump δ w‖ ≤ bound w := by
    refine Filter.Eventually.of_forall fun w x hx ↦ ?_
    have hnn := rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg w
    rw [norm_mul, Real.norm_of_nonneg hnn]
    rcases le_or_gt δ ‖w‖ with hle | hlt
    · dsimp only [bound]
      rw [rescaledMollifier_eq_zero_of_le_norm hδ hφ_supp hle, mul_zero, mul_zero]
    · rw [Real.norm_eq_abs] at hlt
      exact mul_le_mul_of_nonneg_right (hM (x - w) ⟨by linarith [hx.1, (abs_lt.mp hlt).2],
        by linarith [hx.2, (abs_lt.mp hlt).1]⟩) hnn
  have hbound_int : Integrable bound volume :=
    (integrable_rescaledMollifier hδ integrable_normalizedRadialBump).const_mul M
  have h_diff : ∀ᵐ w ∂volume, ∀ x ∈ s,
      HasDerivAt (fun x ↦ u (x - w) * rescaledMollifier normalizedRadialBump δ w)
        (u' (x - w) * rescaledMollifier normalizedRadialBump δ w) x := by
    refine Filter.Eventually.of_forall fun w x _ ↦ ?_
    have hsub : HasDerivAt (fun t : ℝ ↦ t - w) 1 x := (hasDerivAt_id x).sub_const w
    simpa using ((hu (x - w)).comp x hsub).mul_const (rescaledMollifier normalizedRadialBump δ w)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_int.aestronglyMeasurable h_bound hbound_int h_diff).2
  simpa [radialMollification_def] using hres

private lemma iteratedDeriv_radialMollification {δ : ℝ} (hδ : 0 < δ) :
    ∀ (m : ℕ) {u : ℝ → ℝ}, ContDiff ℝ (m : ℕ∞ω) u →
      iteratedDeriv m (radialMollification normalizedRadialBump δ u) =
        radialMollification normalizedRadialBump δ (iteratedDeriv m u) := by
  intro m
  induction m with
  | zero => intro u _; rfl
  | succ m ih =>
    intro u hu
    have hm : ContDiff ℝ (m : ℕ∞ω) u :=
      hu.of_le (WithTop.coe_le_coe.mpr (by exact_mod_cast Nat.le_succ m))
    have hdiff : ∀ x : ℝ, HasDerivAt (iteratedDeriv m u) (iteratedDeriv (m + 1) u x) x :=
      fun x ↦ by
        rw [iteratedDeriv_succ]
        have hlt : (m : ℕ∞ω) < ((m + 1 : ℕ) : ℕ∞ω) :=
          WithTop.coe_lt_coe.mpr (by exact_mod_cast Nat.lt_succ_self m)
        exact ((hu.differentiable_iteratedDeriv m hlt).differentiableAt).hasDerivAt
    rw [iteratedDeriv_succ, ih hm]
    ext x
    exact (hasDerivAt_radialMollification hδ hdiff
      (hu.continuous_iteratedDeriv (m + 1) le_rfl) x).deriv

/-- Radial mollification of a $C^{k - 1}$ potential whose $(k - 1)$-st derivative is
$(k - 1)!$-Lipschitz, divided by $(k - 1)!$, yields an order-$k$ Zolotarev test function. -/
theorem isZolotarevTest_mollified_antideriv {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    {H : ℝ → ℝ} (hH_cd : ContDiff ℝ ((k - 1 : ℕ) : ℕ∞ω) H)
    (hH_lip : LipschitzWith ((k - 1).factorial : ℝ≥0) (iteratedDeriv (k - 1) H)) :
    IsZolotarevTest k (fun x : ℝ ↦ ((k - 1).factorial : ℝ)⁻¹ *
      radialMollification normalizedRadialBump δ H x) := by
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) (radialMollification normalizedRadialBump δ H) :=
    contDiff_radialMollification hδ (fun _ hw ↦ normalizedRadialBump_eq_zero_of_one_le_norm hw)
      contDiff_normalizedRadialBump hH_cd.continuous.locallyIntegrable
  rw [isZolotarevTest_iff]
  refine ⟨contDiff_const.mul (hu_cd.of_le (WithTop.coe_le_coe.mpr le_top)), fun x ↦ ?_⟩
  rw [iteratedDeriv_const_mul _ ((hu_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  have hk_deriv : iteratedDeriv k (radialMollification normalizedRadialBump δ H) x =
      deriv (radialMollification normalizedRadialBump δ (iteratedDeriv (k - 1) H)) x := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, iteratedDeriv_succ,
      iteratedDeriv_radialMollification hδ (k - 1) hH_cd]
  rw [hk_deriv]
  have hderiv :=
    norm_deriv_le_of_lipschitz (x₀ := x) (lipschitzWith_radialMollification hδ hH_lip)
  rw [Real.norm_eq_abs] at hderiv
  have hfac_pos : (0 : ℝ) < (k - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [abs_mul, abs_inv, abs_of_pos hfac_pos, inv_mul_le_iff₀ hfac_pos, mul_one]
  exact hderiv

end Mollification

end MeasureTheory
