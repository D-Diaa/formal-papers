/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonMilnorCup
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularTowerPushforward
public import PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods
public import PaperLib.NumberTheory.PadicHodge.KatoReciprocity.SiegelLogDifferential
public import PaperLib.NumberTheory.PadicHodge.SyntomicModularDifferential

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tsuji–Kato Syntomic Logarithmic Differentials on $K_2$ and Siegel-Unit Symbols

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module develops the
Tate-curve cusp $q$-unit carrier, logarithmic differential homomorphism, skew-symmetric
bimultiplicative Steinberg–Coleman $K_2$ wedge symbol, Hecke $U_p$-trace compatibility on
$(c, d)$-smoothed Siegel units, and bridges to `SyntomicModularDifferential`,
`BeilinsonMilnorCup`, and `ModularTowerPushforward` for critical integers $1 \le j \le k - 1$
(K. Kato, *Astérisque* **295**, 2004, §§6, 9–11; T. Tsuji, *Invent. Math.* **137**, 1999;
G. Kings, *LMS Lecture Note Ser.* **427**, 2015):

1. **Tate-curve cusp $q$-unit group (`TateCuspUnit`) and logarithmic differential**: packages
   Laurent-shifted formal $q$-expansion units $u = q^{\nu} \cdot U(q) \in R((q))^\times$ at the
   Tate curve cusp as a commutative group with homomorphism `tateCuspDlog` sending
   $q^{\nu} U(q) \mapsto \nu + U^{-1} q U'$ and realizing $(c, d)$-smoothed Siegel units
   `smoothedSiegelTateUnit` whose logarithmic differential equals `smoothedEisensteinTwo`.
2. **Tsuji–Kato $K_2$ Steinberg logarithmic-differential map and Coleman integration**: defines
   `tateCuspSteinbergDlog u v = v_q(u) \, d\log v - v_q(v) \, d\log u`, establishes skew-symmetry,
   Steinberg diagonal vanishing $\{u, u\} = 0$, bimultiplicativity in both factors, cuspidal
   constant-term vanishing, Coleman formal power-series recovery `colemanLogIntegral`, exact
   specialization on smoothed Siegel units, and pro-$p$ Hecke $U_p$-trace compatibility for
   higher-weight critical moments `steinbergCriticalMoment` ($1 \le j \le k - 1$).
3. **Syntomic eigenform pairing, Beilinson–Milnor cup, and critical $L$-period bridge**: couples
   `SyntomicModularDifferential.expDual` with arbitrary $\mathrm{Fil}^1$-eigenform functionals
   $\omega_f$, aligns the $(c, d)$-smoothing factor with `BeilinsonMilnorCup`, connects critical
   winding periods directly to `ModularTowerPushforward.untwistedBasePeriod` and
   `ModularForm.L hk0 f.toCuspForm (j : ℂ)`, and provides concrete `0`-binder witnesses and
   sharpness obstructions.

## Main declarations

* `TateCuspUnit`, `tateCuspDlog`, `smoothedSiegelTateUnit`, `tateCuspDlog_smoothedSiegelTateUnit`
* `tateCuspSteinbergDlog`, `tateCuspSteinbergDlog_eq_dlog_wedge`,
  `tateCuspSteinbergDlog_skew_and_diag`, `tateCuspSteinbergDlog_mul_left`,
  `tateCuspSteinbergDlog_mul_right`, `constantCoeff_tateCuspSteinbergDlog`
* `colemanLogIntegral`, `qDeriv_colemanLogIntegral_of_constantCoeff_zero`,
  `qDeriv_colemanLogIntegral_steinberg`
* `tateCuspSteinbergDlog_smoothedSiegel`, `heckeUp_sum_tateCuspSteinbergDlog_smoothedSiegel`,
  `steinbergCriticalMoment`, `heckeUp_sum_steinbergCriticalMoment`
* `tsujiKato_syntomic_eigenform_pairing`, `siegel_tateCusp_beilinsonCup_smoothing_compat`,
  `criticalWinding_archimedeanPeriod_bridge`
* `tateCuspSteinbergDlog_concrete_ground`, `tateCuspSteinbergDlog_pureUnit_sharpness`
-/

public section
noncomputable section

open CongruenceSubgroup HeckeRing.GL2 ModularForm Submodule TauCeti
open NumberTheory.SiegelLogResidue NumberTheory.SiegelLogDifferential
open NumberTheory.SyntomicLogKernel NumberTheory.SyntomicModularDifferential
open PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonMilnorCup
open PaperLib.NumberTheory.EulerSystems.Kato.ModularTowerPushforward
open PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods
open scoped BigOperators MatrixGroups NumberTheory.SiegelLogResidue.SmoothingPair
open scoped NumberTheory.SiegelLogDifferential NumberTheory.SyntomicLogKernel
open scoped NumberTheory.SyntomicModularDifferential

namespace PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

/-! ### 1. Tate-Curve Cusp $q$-Unit Group and Logarithmic Differential Homomorphism -/

section TateCuspUnitGroup

/-- Laurent-shifted formal $q$-expansion unit $q^{\nu} \cdot U(q) \in R((q))^\times$ at the Tate
curve cusp $\mathrm{Spec}\,R((q))$, carrying its cusp $q$-valuation $\nu \in \mathbb{Z}$ and its
principal unit factor $U \in R[[q]]^\times$. -/
@[ext]
structure TateCuspUnit (R : Type*) [CommRing R] where
  /-- Order of vanishing / pole $\nu = v_q(u) \in \mathbb{Z}$ at the Tate curve cusp. -/
  val : ℤ
  /-- Principal unit $q$-series factor $U(q) \in R[[q]]^\times$. -/
  unit : (PowerSeries R)ˣ

instance instCommGroupTateCuspUnit (R : Type*) [CommRing R] : CommGroup (TateCuspUnit R) where
  one := ⟨0, 1⟩
  mul u v := ⟨u.val + v.val, u.unit * v.unit⟩
  inv u := ⟨-u.val, u.unit⁻¹⟩
  div u v := ⟨u.val - v.val, u.unit / v.unit⟩
  mul_assoc a b c := TateCuspUnit.ext (add_assoc a.val b.val c.val)
    (mul_assoc a.unit b.unit c.unit)
  one_mul a := TateCuspUnit.ext (zero_add a.val) (one_mul a.unit)
  mul_one a := TateCuspUnit.ext (add_zero a.val) (mul_one a.unit)
  inv_mul_cancel a := TateCuspUnit.ext (neg_add_cancel a.val) (inv_mul_cancel a.unit)
  mul_comm a b := TateCuspUnit.ext (add_comm a.val b.val) (mul_comm a.unit b.unit)
  div_eq_mul_inv a b := TateCuspUnit.ext (sub_eq_add_neg a.val b.val)
    (div_eq_mul_inv a.unit b.unit)

/-- Valuation coordinate of the identity Tate cusp unit. -/
@[simp]
theorem tateCuspUnit_one_val {R : Type*} [CommRing R] : (1 : TateCuspUnit R).val = 0 :=
  rfl

/-- Principal unit coordinate of the identity Tate cusp unit. -/
@[simp]
theorem tateCuspUnit_one_unit {R : Type*} [CommRing R] : (1 : TateCuspUnit R).unit = 1 :=
  rfl

/-- Valuation coordinate of a product of Tate cusp units. -/
@[simp]
theorem tateCuspUnit_mul_val {R : Type*} [CommRing R] (u v : TateCuspUnit R) :
    (u * v).val = u.val + v.val :=
  rfl

/-- Principal unit coordinate of a product of Tate cusp units. -/
@[simp]
theorem tateCuspUnit_mul_unit {R : Type*} [CommRing R] (u v : TateCuspUnit R) :
    (u * v).unit = u.unit * v.unit :=
  rfl

/-- Valuation coordinate of the inverse of a Tate cusp unit. -/
@[simp]
theorem tateCuspUnit_inv_val {R : Type*} [CommRing R] (u : TateCuspUnit R) :
    u⁻¹.val = -u.val :=
  rfl

/-- Principal unit coordinate of the inverse of a Tate cusp unit. -/
@[simp]
theorem tateCuspUnit_inv_unit {R : Type*} [CommRing R] (u : TateCuspUnit R) :
    u⁻¹.unit = u.unit⁻¹ :=
  rfl

private theorem tateCuspUnit_npow_coords {R : Type*} [CommRing R] (u : TateCuspUnit R) (n : ℕ) :
    (u ^ n).val = (n : ℤ) * u.val ∧ (u ^ n).unit = u.unit ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, tateCuspUnit_one_val, tateCuspUnit_one_unit, Nat.cast_zero, zero_mul,
      and_self]
  | succ n ih =>
    rw [pow_succ, tateCuspUnit_mul_val, tateCuspUnit_mul_unit, ih.1, ih.2, pow_succ]
    refine ⟨?_, rfl⟩
    push_cast
    ring

/-- Integer-power coordinates of a Tate cusp unit: $(q^\nu U)^e = q^{e\nu} U^e$. -/
theorem tateCuspUnit_zpow_coords {R : Type*} [CommRing R] (u : TateCuspUnit R) (e : ℤ) :
    (u ^ e).val = e * u.val ∧ (u ^ e).unit = u.unit ^ e := by
  cases e with
  | ofNat n =>
    change (u ^ (n : ℤ)).val = (n : ℤ) * u.val ∧ (u ^ (n : ℤ)).unit = u.unit ^ (n : ℤ)
    rw [zpow_natCast, zpow_natCast]
    exact tateCuspUnit_npow_coords u n
  | negSucc n =>
    rw [zpow_negSucc, tateCuspUnit_inv_val, tateCuspUnit_inv_unit,
      (tateCuspUnit_npow_coords u (n + 1)).1, (tateCuspUnit_npow_coords u (n + 1)).2, zpow_negSucc]
    refine ⟨?_, rfl⟩
    rw [Int.negSucc_eq]
    push_cast
    ring

/-- Logarithmic differential homomorphism
$d\log : \mathrm{TateCuspUnit}\,R \to R[[q]]$ sending $q^\nu U(q) \mapsto \nu + U^{-1} q U'$. -/
@[expose]
def tateCuspDlog (R : Type*) [CommRing R] : Additive (TateCuspUnit R) →+ PowerSeries R where
  toFun x := qLogDifferential (Additive.toMul x).val (Additive.toMul x).unit
  map_zero' := qLogDifferential_zero_one
  map_add' x y := qLogDifferential_mul (Additive.toMul x).val (Additive.toMul y).val
    (Additive.toMul x).unit (Additive.toMul y).unit

/-- Evaluation formula for `tateCuspDlog` on `Additive.ofMul u`. -/
@[simp]
theorem tateCuspDlog_apply {R : Type*} [CommRing R] (u : TateCuspUnit R) :
    tateCuspDlog R (Additive.ofMul u) = qLogDifferential u.val u.unit :=
  rfl

/-- Multiplicative-to-additive law $d\log(u \cdot v) = d\log u + d\log v$. -/
theorem tateCuspDlog_mul {R : Type*} [CommRing R] (u v : TateCuspUnit R) :
    tateCuspDlog R (Additive.ofMul (u * v)) =
      tateCuspDlog R (Additive.ofMul u) + tateCuspDlog R (Additive.ofMul v) :=
  (tateCuspDlog R).map_add (Additive.ofMul u) (Additive.ofMul v)

/-- Inversion law $d\log(u^{-1}) = -d\log u$. -/
theorem tateCuspDlog_inv {R : Type*} [CommRing R] (u : TateCuspUnit R) :
    tateCuspDlog R (Additive.ofMul u⁻¹) = -tateCuspDlog R (Additive.ofMul u) :=
  (tateCuspDlog R).map_neg (Additive.ofMul u)

/-- Integer-power law $d\log(u^e) = e \cdot d\log u$. -/
theorem tateCuspDlog_zpow {R : Type*} [CommRing R] (u : TateCuspUnit R) (e : ℤ) :
    tateCuspDlog R (Additive.ofMul (u ^ e)) = e • tateCuspDlog R (Additive.ofMul u) := by
  rw [tateCuspDlog_apply, tateCuspDlog_apply, (tateCuspUnit_zpow_coords u e).1,
    (tateCuspUnit_zpow_coords u e).2, qLogDifferential_zpow]

/-- Constant term ($m = 0$) of `tateCuspDlog` recovers the cusp $q$-valuation $v_q(u)$. -/
theorem constantCoeff_tateCuspDlog {R : Type*} [CommRing R] (u : TateCuspUnit R) :
    PowerSeries.constantCoeff (tateCuspDlog R (Additive.ofMul u)) = (u.val : R) :=
  constantCoeff_qLogDifferential u.val u.unit

/-- Applying $q \frac{d}{dq}$ to `tateCuspDlog u` annihilates the constant valuation shift and
recovers $q \frac{d}{dq}(U^{-1} q U')$. -/
theorem qDeriv_tateCuspDlog_eq_qDeriv_unit {R : Type*} [CommRing R] (u : TateCuspUnit R) :
    qDeriv (tateCuspDlog R (Additive.ofMul u)) = qDeriv (qLogDerivUnit u.unit) := by
  ext m
  cases m with
  | zero =>
    rw [coeff_qDeriv, coeff_qDeriv, Nat.cast_zero, zero_mul, zero_mul]
  | succ k =>
    rw [coeff_qDeriv, coeff_qDeriv, tateCuspDlog_apply, coeff_succ_qLogDifferential]

/-- The $(c, d)$-smoothed Siegel unit ${}_{c, d} g_{0, b/(N p^n)} = q^{\nu_{c,d}} U_{c,d}(q)$
packaged as an element of `TateCuspUnit R`. -/
@[expose]
def smoothedSiegelTateUnit {N p n : ℕ} {R : Type*} [CommRing R]
    (S : SmoothingPair N p n) (ζ : Rˣ) (b : ℤ) : TateCuspUnit R :=
  ⟨S.valuationShift, smoothedSiegelUnitSeries S ζ b⟩

/-- **Kato's Siegel-Unit Logarithmic Differential Identity on `TateCuspUnit`**:
$d\log({}_{c, d} g_{0, b/(N p^n)}) = {}_{c, d} E^{(2)}_{0, b/(N p^n)}$ with cleared constant term
$12 \cdot c_0 = (c^2 - 1)(d^2 - 1)$. -/
theorem tateCuspDlog_smoothedSiegelTateUnit {N p n : ℕ} {R : Type*} [CommRing R]
    (S : SmoothingPair N p n) (ζ : Rˣ) (b : ℤ) :
    tateCuspDlog R (Additive.ofMul (smoothedSiegelTateUnit S ζ b)) =
        smoothedEisensteinTwo S ζ b ∧
      (12 : R) * PowerSeries.constantCoeff
          (tateCuspDlog R (Additive.ofMul (smoothedSiegelTateUnit S ζ b))) =
        (((S.c ^ 2 - 1) * (S.d ^ 2 - 1) : ℤ) : R) := by
  obtain ⟨h1, h2⟩ := qLogDifferential_smoothedSiegelUnit S ζ b
  refine ⟨h1, ?_⟩
  rw [tateCuspDlog_apply, smoothedSiegelTateUnit, h1]
  exact h2

end TateCuspUnitGroup

/-! ### 2. Tsuji–Kato Syntomic $K_2$ Wedge Symbol and Coleman Power-Series Integration -/

section SyntomicK2SteinbergSymbol

/-- **Tsuji–Kato Syntomic $K_2$ Steinberg Logarithmic-Differential Map** at the Tate curve cusp:
assigns to a Milnor $K_2$ symbol $\{u, v\}$ with $u = q^a U(q)$ and $v = q^b V(q)$ the cuspidal
logarithmic differential $a \, d\log(V) - b \, d\log(U) = v_q(u) \, d\log(v) - v_q(v) \, d\log(u)$
in $q R[[q]]$. -/
@[expose]
def tateCuspSteinbergDlog {R : Type*} [CommRing R] (u v : TateCuspUnit R) : PowerSeries R :=
  (u.val : R) • qLogDerivUnit v.unit - (v.val : R) • qLogDerivUnit u.unit

/-- **Wedge Presentation**: `tateCuspSteinbergDlog u v` coincides with
$v_q(u) \cdot d\log v - v_q(v) \cdot d\log u$ because the constant valuation terms
$v_q(u) v_q(v) - v_q(v) v_q(u) = 0$ cancel identically. -/
theorem tateCuspSteinbergDlog_eq_dlog_wedge {R : Type*} [CommRing R] (u v : TateCuspUnit R) :
    tateCuspSteinbergDlog u v =
      (u.val : R) • tateCuspDlog R (Additive.ofMul v) -
        (v.val : R) • tateCuspDlog R (Additive.ofMul u) := by
  ext m
  cases m with
  | zero =>
    unfold tateCuspSteinbergDlog
    simp only [map_sub, map_smul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_qLogDerivUnit, constantCoeff_tateCuspDlog, smul_eq_mul, mul_zero, sub_self]
    ring
  | succ k =>
    unfold tateCuspSteinbergDlog
    simp only [map_sub, map_smul, tateCuspDlog_apply, coeff_succ_qLogDifferential]

/-- Skew-symmetry $\{v, u\} = -\{u, v\}$ and Steinberg diagonal vanishing $\{u, u\} = 0$ of
`tateCuspSteinbergDlog`. -/
theorem tateCuspSteinbergDlog_skew_and_diag {R : Type*} [CommRing R] (u v : TateCuspUnit R) :
    tateCuspSteinbergDlog v u = -tateCuspSteinbergDlog u v ∧
      tateCuspSteinbergDlog u u = 0 := by
  unfold tateCuspSteinbergDlog
  exact ⟨(neg_sub _ _).symm, sub_self _⟩

/-- Left identity law $\{1, v\} = 0$. -/
@[simp]
theorem tateCuspSteinbergDlog_one_left {R : Type*} [CommRing R] (v : TateCuspUnit R) :
    tateCuspSteinbergDlog 1 v = 0 := by
  unfold tateCuspSteinbergDlog
  simp only [tateCuspUnit_one_val, tateCuspUnit_one_unit, Int.cast_zero, zero_smul,
    qLogDerivUnit_one, smul_zero, sub_self]

/-- Right identity law $\{u, 1\} = 0$. -/
@[simp]
theorem tateCuspSteinbergDlog_one_right {R : Type*} [CommRing R] (u : TateCuspUnit R) :
    tateCuspSteinbergDlog u 1 = 0 := by
  rw [(tateCuspSteinbergDlog_skew_and_diag 1 u).1, tateCuspSteinbergDlog_one_left, neg_zero]

/-- Left bimultiplicativity $\{u_1 u_2, v\} = \{u_1, v\} + \{u_2, v\}$. -/
theorem tateCuspSteinbergDlog_mul_left {R : Type*} [CommRing R]
    (u₁ u₂ v : TateCuspUnit R) :
    tateCuspSteinbergDlog (u₁ * u₂) v =
      tateCuspSteinbergDlog u₁ v + tateCuspSteinbergDlog u₂ v := by
  unfold tateCuspSteinbergDlog
  rw [tateCuspUnit_mul_val, tateCuspUnit_mul_unit, Int.cast_add, add_smul,
    qLogDerivUnit_mul, smul_add]
  abel

/-- Right bimultiplicativity $\{u, v_1 v_2\} = \{u, v_1\} + \{u, v_2\}$. -/
theorem tateCuspSteinbergDlog_mul_right {R : Type*} [CommRing R]
    (u v₁ v₂ : TateCuspUnit R) :
    tateCuspSteinbergDlog u (v₁ * v₂) =
      tateCuspSteinbergDlog u v₁ + tateCuspSteinbergDlog u v₂ := by
  rw [(tateCuspSteinbergDlog_skew_and_diag (v₁ * v₂) u).1,
    tateCuspSteinbergDlog_mul_left, neg_add,
    (tateCuspSteinbergDlog_skew_and_diag u v₁).1,
    (tateCuspSteinbergDlog_skew_and_diag u v₂).1, neg_neg, neg_neg]

/-- Left and right inversion laws $\{u^{-1}, v\} = -\{u, v\}$ and $\{u, v^{-1}\} = -\{u, v\}$. -/
theorem tateCuspSteinbergDlog_inv {R : Type*} [CommRing R] (u v : TateCuspUnit R) :
    tateCuspSteinbergDlog u⁻¹ v = -tateCuspSteinbergDlog u v ∧
      tateCuspSteinbergDlog u v⁻¹ = -tateCuspSteinbergDlog u v := by
  refine ⟨eq_neg_of_add_eq_zero_left ?_, eq_neg_of_add_eq_zero_left ?_⟩
  · rw [← tateCuspSteinbergDlog_mul_left, inv_mul_cancel, tateCuspSteinbergDlog_one_left]
  · rw [← tateCuspSteinbergDlog_mul_right, inv_mul_cancel, tateCuspSteinbergDlog_one_right]

/-- Integer-power bilinearity $\{u^a, v^b\} = (a b) \cdot \{u, v\}$. -/
theorem tateCuspSteinbergDlog_zpow {R : Type*} [CommRing R]
    (u v : TateCuspUnit R) (a b : ℤ) :
    tateCuspSteinbergDlog (u ^ a) (v ^ b) =
      ((a * b : ℤ) : R) • tateCuspSteinbergDlog u v := by
  unfold tateCuspSteinbergDlog
  rw [(tateCuspUnit_zpow_coords u a).1, (tateCuspUnit_zpow_coords u a).2,
    (tateCuspUnit_zpow_coords v b).1, (tateCuspUnit_zpow_coords v b).2,
    qLogDerivUnit_zpow, qLogDerivUnit_zpow]
  ext m
  simp only [map_sub, map_smul, map_zsmul]
  simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_mul]
  ring

/-- **Cuspidal Regularity**: for all Tate cusp units $u, v \in \mathrm{TateCuspUnit}\,R$, the
constant term of `tateCuspSteinbergDlog u v` vanishes identically (so the differential lies in
$q R[[q]]$). -/
@[simp]
theorem constantCoeff_tateCuspSteinbergDlog {R : Type*} [CommRing R] (u v : TateCuspUnit R) :
    PowerSeries.constantCoeff (tateCuspSteinbergDlog u v) = 0 := by
  unfold tateCuspSteinbergDlog
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_smul, map_smul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_qLogDerivUnit, constantCoeff_qLogDerivUnit, smul_zero, smul_zero, sub_self]

/-- **Coleman Formal Power-Series Integral** on $K[[q]]$: termwise antiderivative of $q^{-1} F(q)$
sending $\sum_{n \ge 1} a_n q^n \mapsto \sum_{n \ge 1} \frac{a_n}{n} q^n$ with zero constant term.
-/
@[expose]
def colemanLogIntegral {K : Type*} [Field K] (F : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (n : K)⁻¹ * PowerSeries.coeff n F

/-- Fourier coefficient formula for `colemanLogIntegral`. -/
theorem coeff_colemanLogIntegral {K : Type*} [Field K] (F : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (colemanLogIntegral F) =
      if n = 0 then 0 else (n : K)⁻¹ * PowerSeries.coeff n F :=
  PowerSeries.coeff_mk n _

/-- Constant term ($n = 0$) of `colemanLogIntegral F` is $0$. -/
@[simp]
theorem constantCoeff_colemanLogIntegral {K : Type*} [Field K] (F : PowerSeries K) :
    PowerSeries.constantCoeff (colemanLogIntegral F) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_colemanLogIntegral, ite_eq_left rfl]

/-- Additivity and scalar linearity of `colemanLogIntegral`. -/
theorem colemanLogIntegral_add_smul {K : Type*} [Field K]
    (c : K) (F G : PowerSeries K) :
    colemanLogIntegral (F + G) = colemanLogIntegral F + colemanLogIntegral G ∧
      colemanLogIntegral (c • F) = c • colemanLogIntegral F := by
  refine ⟨PowerSeries.ext fun n ↦ ?_, PowerSeries.ext fun n ↦ ?_⟩
  · rw [map_add, coeff_colemanLogIntegral, coeff_colemanLogIntegral, coeff_colemanLogIntegral]
    split_ifs with hn
    · simp only [add_zero]
    · rw [map_add, mul_add]
  · rw [map_smul, coeff_colemanLogIntegral, coeff_colemanLogIntegral, smul_eq_mul]
    split_ifs with hn
    · simp only [mul_zero]
    · rw [map_smul, smul_eq_mul]
      ring

/-- **Fundamental Theorem of Formal Coleman Integration**: in characteristic $0$, whenever
$F \in q K[[q]]$ (`PowerSeries.constantCoeff F = 0`), $q \frac{d}{dq}(\mathrm{colemanLogIntegral}\,
F) = F$. -/
theorem qDeriv_colemanLogIntegral_of_constantCoeff_zero {K : Type*} [Field K] [CharZero K]
    {F : PowerSeries K} (hF : PowerSeries.constantCoeff F = 0) :
    qDeriv (colemanLogIntegral F) = F := by
  ext n
  rw [coeff_qDeriv, coeff_colemanLogIntegral]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hF, Nat.cast_zero, zero_mul]
  | succ m =>
    have hm_ne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hmK : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    simp only [hm_ne, ↓reduceIte]
    rw [← mul_assoc, mul_inv_cancel₀ hmK, one_mul]

/-- Exact Coleman differential recovery on every Tsuji–Kato $K_2$ symbol
`tateCuspSteinbergDlog u v`. -/
theorem qDeriv_colemanLogIntegral_steinberg {K : Type*} [Field K] [CharZero K]
    (u v : TateCuspUnit K) :
    qDeriv (colemanLogIntegral (tateCuspSteinbergDlog u v)) = tateCuspSteinbergDlog u v :=
  qDeriv_colemanLogIntegral_of_constantCoeff_zero (constantCoeff_tateCuspSteinbergDlog u v)

/-- **Smoothed Siegel-Unit Evaluation of `tateCuspSteinbergDlog`**: on any two $(c, d)$-smoothed
Siegel units at cusp parameters $b_1, b_2 \in \mathbb{Z}$, the $K_2$ logarithmic-differential
symbol evaluates to $\nu_{c,d} \cdot ({}_{c,d} E^{(2)}_{0, b_2/(N p^n)} -
{}_{c,d} E^{(2)}_{0, b_1/(N p^n)})$. -/
theorem tateCuspSteinbergDlog_smoothedSiegel {N p n : ℕ} {R : Type*} [CommRing R]
    (S : SmoothingPair N p n) (ζ : Rˣ) (b₁ b₂ : ℤ) :
    tateCuspSteinbergDlog (smoothedSiegelTateUnit S ζ b₁) (smoothedSiegelTateUnit S ζ b₂) =
      (S.valuationShift : R) • (smoothedEisensteinTwo S ζ b₂ - smoothedEisensteinTwo S ζ b₁) := by
  rw [tateCuspSteinbergDlog_eq_dlog_wedge,
    (tateCuspDlog_smoothedSiegelTateUnit S ζ b₁).1,
    (tateCuspDlog_smoothedSiegelTateUnit S ζ b₂).1]
  change (S.valuationShift : R) • smoothedEisensteinTwo S ζ b₂ -
      (S.valuationShift : R) • smoothedEisensteinTwo S ζ b₁ = _
  rw [smul_sub]

/-- **Pro-$p$ Hecke $U_p$-Trace Compatibility on Smoothed Siegel $K_2$ Symbols** across
$N p^{n + 1} \to N p^n$ over any integral domain $R$. -/
theorem heckeUp_sum_tateCuspSteinbergDlog_smoothedSiegel {N p n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] (S : SmoothingPair N p n) {ζ : Rˣ}
    (hζ : IsPrimitiveRoot (↑ζ : R) (towerModulus N p (n + 1))) (b₁ b₂ : ℤ) :
    (∑ j ∈ Finset.range p,
        heckeUp p
          (tateCuspSteinbergDlog
            (smoothedSiegelTateUnit S.liftSucc ζ (b₁ + (j : ℤ) * (towerModulus N p n : ℤ)))
            (smoothedSiegelTateUnit S.liftSucc ζ (b₂ + (j : ℤ) * (towerModulus N p n : ℤ))))) =
      (p : R) • tateCuspSteinbergDlog
        (smoothedSiegelTateUnit S (ζ ^ (p : ℤ)) b₁)
        (smoothedSiegelTateUnit S (ζ ^ (p : ℤ)) b₂) := by
  have hhecke_sub : ∀ A B : PowerSeries R, heckeUp p (A - B) = heckeUp p A - heckeUp p B := by
    intro A B
    ext m
    simp only [coeff_heckeUp, map_sub]
  have hhecke_smul : ∀ (c : R) (A : PowerSeries R), heckeUp p (c • A) = c • heckeUp p A := by
    intro c A
    ext m
    simp only [coeff_heckeUp, map_smul]
  have hterm : ∀ j ∈ Finset.range p,
      heckeUp p
          (tateCuspSteinbergDlog
            (smoothedSiegelTateUnit S.liftSucc ζ (b₁ + (j : ℤ) * (towerModulus N p n : ℤ)))
            (smoothedSiegelTateUnit S.liftSucc ζ (b₂ + (j : ℤ) * (towerModulus N p n : ℤ)))) =
        (S.valuationShift : R) •
          (heckeUp p
              (smoothedEisensteinTwo S.liftSucc ζ (b₂ + (j : ℤ) * (towerModulus N p n : ℤ))) -
            heckeUp p
              (smoothedEisensteinTwo S.liftSucc ζ (b₁ + (j : ℤ) * (towerModulus N p n : ℤ)))) := by
    intro j _
    rw [tateCuspSteinbergDlog_smoothedSiegel, SmoothingPair.valuationShift_liftSucc,
      hhecke_smul, hhecke_sub]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, Finset.sum_sub_distrib,
    heckeUp_sum_smoothedEisensteinTwo S hζ b₂, heckeUp_sum_smoothedEisensteinTwo S hζ b₁,
    ← smul_sub, tateCuspSteinbergDlog_smoothedSiegel, smul_comm]

/-- Higher-weight critical moment ($1 \le j \le k - 1$) attached to the Tsuji–Kato $K_2$
logarithmic-differential symbol of two $(c, d)$-smoothed Siegel units paired against a
weight-$(k - 2)$ Eisenstein $q$-expansion $G$. -/
@[expose]
def steinbergCriticalMoment {N p n : ℕ} {R : Type*} [CommRing R]
    (S : SmoothingPair N p n) (I : CriticalMomentIndex) (ζ : Rˣ) (b₁ b₂ : ℤ)
    (G : PowerSeries R) : PowerSeries R :=
  (I.binomWeight : R) •
    (qDeriv^[I.twist - 1]
      (tateCuspSteinbergDlog
        (smoothedSiegelTateUnit S ζ b₁)
        (smoothedSiegelTateUnit S ζ b₂)) * G)

/-- Decomposition of `steinbergCriticalMoment` into the difference of Kato–Kings cup-product
moments scaled by `S.valuationShift`. -/
theorem steinbergCriticalMoment_eq_sub {N p n : ℕ} {R : Type*} [CommRing R]
    (S : SmoothingPair N p n) (I : CriticalMomentIndex) (ζ : Rˣ) (b₁ b₂ : ℤ)
    (G : PowerSeries R) :
    steinbergCriticalMoment S I ζ b₁ b₂ G =
      (S.valuationShift : R) •
        (cupProductMoment S I ζ b₂ G - cupProductMoment S I ζ b₁ G) := by
  have hiter_smul : ∀ (c : R) (A : PowerSeries R),
      qDeriv^[I.twist - 1] (c • A) = c • qDeriv^[I.twist - 1] A := by
    intro c A
    ext m
    simp only [coeff_iterate_qDeriv, map_smul, smul_eq_mul]
    ring
  have hiter_sub : ∀ A B : PowerSeries R,
      qDeriv^[I.twist - 1] (A - B) = qDeriv^[I.twist - 1] A - qDeriv^[I.twist - 1] B := by
    intro A B
    ext m
    simp only [coeff_iterate_qDeriv, map_sub]
    ring
  have hcup : ∀ b : ℤ, cupProductMoment S I ζ b G =
      (I.binomWeight : R) • (qDeriv^[I.twist - 1] (smoothedEisensteinTwo S ζ b) * G) := fun _ ↦ rfl
  unfold steinbergCriticalMoment
  rw [tateCuspSteinbergDlog_smoothedSiegel, hiter_smul, smul_mul_assoc, hiter_sub, sub_mul,
    smul_comm, smul_sub, ← hcup b₂, ← hcup b₁]

/-- **Pro-$p$ Hecke $U_p$-Trace Compatibility for Critical Steinberg–Siegel Moments** across
$N p^{n + 1} \to N p^n$ for every critical index $(k, j)$ ($k \ge 2$, $1 \le j \le k - 1$). -/
theorem heckeUp_sum_steinbergCriticalMoment {N p n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (S : SmoothingPair N p n) (I : CriticalMomentIndex) {ζ : Rˣ}
    (hζ : IsPrimitiveRoot (↑ζ : R) (towerModulus N p (n + 1))) (b₁ b₂ : ℤ)
    (G : PowerSeries R) :
    (∑ j ∈ Finset.range p,
        heckeUp p
          (steinbergCriticalMoment S.liftSucc I ζ
            (b₁ + (j : ℤ) * (towerModulus N p n : ℤ))
            (b₂ + (j : ℤ) * (towerModulus N p n : ℤ))
            (frobeniusVp p G))) =
      (p : R) ^ I.twist • steinbergCriticalMoment S I (ζ ^ (p : ℤ)) b₁ b₂ G := by
  have hhecke_sub : ∀ A B : PowerSeries R, heckeUp p (A - B) = heckeUp p A - heckeUp p B := by
    intro A B
    ext m
    simp only [coeff_heckeUp, map_sub]
  have hhecke_smul : ∀ (c : R) (A : PowerSeries R), heckeUp p (c • A) = c • heckeUp p A := by
    intro c A
    ext m
    simp only [coeff_heckeUp, map_smul]
  have hterm : ∀ j ∈ Finset.range p,
      heckeUp p
          (steinbergCriticalMoment S.liftSucc I ζ
            (b₁ + (j : ℤ) * (towerModulus N p n : ℤ))
            (b₂ + (j : ℤ) * (towerModulus N p n : ℤ))
            (frobeniusVp p G)) =
        (S.valuationShift : R) •
          (heckeUp p
              (cupProductMoment S.liftSucc I ζ
                (b₂ + (j : ℤ) * (towerModulus N p n : ℤ)) (frobeniusVp p G)) -
            heckeUp p
              (cupProductMoment S.liftSucc I ζ
                (b₁ + (j : ℤ) * (towerModulus N p n : ℤ)) (frobeniusVp p G))) := by
    intro j _
    rw [steinbergCriticalMoment_eq_sub, SmoothingPair.valuationShift_liftSucc,
      hhecke_smul, hhecke_sub]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, Finset.sum_sub_distrib,
    heckeUp_sum_cupProductMoment S I hζ b₂ G, heckeUp_sum_cupProductMoment S I hζ b₁ G,
    ← smul_sub, steinbergCriticalMoment_eq_sub, smul_comm]

end SyntomicK2SteinbergSymbol

/-! ### 3. Syntomic Eigenform Pairing, Beilinson–Milnor Cup, and Critical $L$-Period Bridge -/

section SyntomicPairingAndPeriodBridge

/-- **Tsuji–Kato Syntomic Eigenform Differential Pairing**: pairs the syntomic dual-exponential
image $\exp^*_{p^n, r}({}_{c, d} z_{1, N, p^n}(k, r, r')) \in \mathrm{Fil}^1 D_{2, n}$ against an
arbitrary eigenform linear functional $\ell_{\omega_f} : \mathrm{Fil}^1 D_{2, n} \to_E E$,
yielding the Euler-stabilized Eisenstein period value together with wild $U_p$-trace and diamond
compatibility across every tower depth $n \ge 1$ and critical twist $1 \le r \le k - 1$. -/
theorem tsujiKato_syntomic_eigenform_pairing
    {E D₁ D₂ W : Type*} [Field E] [CharZero E]
    [AddCommGroup D₁] [Module E D₁] [AddCommGroup D₂] [Module E D₂]
    [AddCommGroup W] [Module E W] {p k : ℕ}
    {M₁ : FilteredFrobeniusModule E D₁ p 2}
    {M₂ : FilteredFrobeniusModule E D₂ p k} {frobW : W →ₗ[E] W}
    {P : SyntomicCupPairing M₁ M₂ frobW} {N : ℕ} [NeZero N] [NeZero p]
    (T : SiegelEisensteinTower M₁ M₂ P N) (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ k - 1) (hinv : IsSyntomicInvertible M₂ r)
    (r' c d : ℕ) (hcd : IsAdmissibleSmoothing N p c d)
    (ω_pair : TowerFil M₂ N n 1 →ₗ[E] E) :
    ω_pair (expDual M₂ hk N n r hinv (beilinsonKatoSyntomicElement T n hr1 hr2 r' c d hcd)) =
        ω_pair (towerHodgeProj M₂ hk N n
          (towerCrisEulerOp M₂ N n r (eisensteinHolomorphicDiff T hk n r r' c d hcd).1)) ∧
      ω_pair (traceTowerFil M₂ N n 1
          (expDual M₂ hk N (n + 1) r hinv
            (beilinsonKatoSyntomicElement T (n + 1) hr1 hr2 r' c d hcd))) =
        ω_pair (mapTowerFil T.heckeUp N n 1
          (expDual M₂ hk N n r hinv
            (beilinsonKatoSyntomicElement T n hr1 hr2 r' c d hcd))) ∧
      ∀ a : DiamondUnits N p n,
        ω_pair (expDual M₂ hk N n r hinv
            (diamondSyntomic M₂ N n r a
              (beilinsonKatoSyntomicElement T n hr1 hr2 r' c d hcd))) =
          ω_pair (diamondTowerFil M₂ N n 1 a
            (expDual M₂ hk N n r hinv
              (beilinsonKatoSyntomicElement T n hr1 hr2 r' c d hcd))) := by
  obtain ⟨hexp, htr, hdiam⟩ :=
    kato_expDual_beilinsonKato_tower T hk hn hr1 hr2 hinv r' c d hcd
  exact ⟨congrArg ω_pair hexp, congrArg ω_pair htr, fun a ↦ congrArg ω_pair (hdiam a)⟩

/-- **Siegel-Unit Smoothing Compatibility between Tate-Cusp $d\log$ and `BeilinsonMilnorCup`**:
aligns the cleared constant-term smoothing factor $12 \cdot v_q({}_{c, d} g) = (c^2 - 1)(d^2 - 1)$
with the Deligne–Beilinson $K_2$ cup-cocycle smoothing law and off-diagonal nonvanishing
`beilinsonCupCocycle = -8 ≠ 0` on $\Gamma_1(6)$. -/
theorem siegel_tateCusp_beilinsonCup_smoothing_compat
    {N p n : ℕ} (S : SmoothingPair N p n) (ζ : ℂˣ) (b : ℤ)
    {M L c d c' d' : ℕ} (hM : 2 ≤ M) (hL : 2 ≤ L)
    (hc : Nat.Coprime c (6 * M)) (hc' : Nat.Coprime c' (6 * M))
    (hd : Nat.Coprime d (6 * L)) (hd' : Nat.Coprime d' (6 * L)) (γ : SL(2, ℤ)) :
    (12 : ℂ) * PowerSeries.constantCoeff
          (tateCuspDlog ℂ (Additive.ofMul (smoothedSiegelTateUnit S ζ b))) =
        (((S.c ^ 2 - 1) * (S.d ^ 2 - 1) : ℤ) : ℂ) ∧
      ((c' : ℂ) ^ 2 - 1) * ((d' : ℂ) ^ 2 - 1) *
          beilinsonCupCocycle (siegelModularUnitPair M c) (siegelModularUnitPair L d) γ =
        ((c : ℂ) ^ 2 - 1) * ((d : ℂ) ^ 2 - 1) *
          beilinsonCupCocycle (siegelModularUnitPair M c') (siegelModularUnitPair L d') γ ∧
      beilinsonCupCocycle (siegelModularUnitPair 2 5) (siegelModularUnitPair 3 7)
          levelSixLowerShear = -8 :=
  ⟨(tateCuspDlog_smoothedSiegelTateUnit S ζ b).2,
    beilinsonCupCocycle_siegel_smoothing hM hL hc hc' hd hd' γ,
    beilinsonCupCocycle_two_three_ne_zero.2.2.2.2.1⟩

/-- **Critical Winding-Symbol and Archimedean $L$-Period Bridge** ($1 \le j \le k - 1$): connects
the critical-moment index $(k, j)$, the Birch–Manin winding symbol `towerWindingSymbol`, the
untwisted base period `untwistedBasePeriod`, `ShimuraPeriods.criticalArchimedeanPeriod`, and
`ModularForm.L hk0 f.toCuspForm (j : ℂ)`. -/
theorem criticalWinding_archimedeanPeriod_bridge
    {N : ℕ} [NeZero N] {k : ℕ} (f : Newform N (k : ℤ)) (hk : 2 ≤ k) (hk0 : 0 < (k : ℤ))
    {j : ℕ} (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) :
    let I : CriticalMomentIndex := ⟨k, j, hk, hj_lo, by omega⟩
    0 < I.binomWeight ∧
      ModularSymbols.periodMap ℤ (Gamma1 N) (by omega : (k : ℤ) = (k - 2 : ℕ) + 2)
          f.toCuspForm (towerWindingSymbol N hj_lo hj_hi) =
        untwistedBasePeriod f.toCuspForm j ∧
      untwistedBasePeriod f.toCuspForm j =
        Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j *
          ModularForm.L hk0 f.toCuspForm (j : ℂ) ∧
      untwistedBasePeriod f.toCuspForm j = criticalArchimedeanPeriod f hk0 j ∧
      (untwistedBasePeriod f.toCuspForm j ≠ 0 ↔ ModularForm.L hk0 f.toCuspForm (j : ℂ) ≠ 0) := by
  let I : CriticalMomentIndex := ⟨k, j, hk, hj_lo, by omega⟩
  refine ⟨I.binomWeight_pos,
    periodMap_towerWindingSymbol_eq_untwistedBasePeriod hk f.toCuspForm hj_lo hj_hi,
    untwistedBasePeriod_eq_gamma_div_mul_L hk0 f.toCuspForm hj_lo,
    ?_,
    untwistedBasePeriod_ne_zero_iff hk0 f.toCuspForm hj_lo⟩
  rw [untwistedBasePeriod_eq_gamma_div_mul_L hk0 f.toCuspForm hj_lo, criticalArchimedeanPeriod_def]

end SyntomicPairingAndPeriodBridge

/-! ### 4. Concrete Ground Witnesses and Sharpness Obstructions -/

section GroundWitnessesAndSharpness

/-- **Concrete Ground Witness (`0`-binder)**: certifies nonzero Tate-curve cusp $K_2$ Steinberg
logarithmic differential and Coleman integral recovery on $u = q \cdot (1 - q)$ and
$v = (1 - 2 q)$ over $\mathbb{Q}$, smoothed Siegel constant term $480$ at `smoothingPairFiveOne`,
Beilinson–Milnor cup nonvanishing `-8 ≠ 0`, and both ordinary ($p = 5$, weight $2$) and
supersingular ($p = 3$, weight $4$) syntomic dual-exponential towers. -/
theorem tateCuspSteinbergDlog_concrete_ground :
    let u₁ : TateCuspUnit ℚ := ⟨1, eulerFactorUnit (1 : ℚ) 1 le_rfl⟩
    let v₁ : TateCuspUnit ℚ := ⟨0, eulerFactorUnit (2 : ℚ) 1 le_rfl⟩
    PowerSeries.coeff 1 (tateCuspSteinbergDlog u₁ v₁) = -2 ∧
      tateCuspSteinbergDlog u₁ v₁ ≠ 0 ∧
      tateCuspSteinbergDlog u₁ u₁ = 0 ∧
      qDeriv (colemanLogIntegral (tateCuspSteinbergDlog u₁ v₁)) = tateCuspSteinbergDlog u₁ v₁ ∧
      PowerSeries.constantCoeff
          (tateCuspDlog ℚ (Additive.ofMul (smoothedSiegelTateUnit smoothingPairFiveOne 1 1))) =
        480 ∧
      beilinsonCupCocycle (siegelModularUnitPair 2 5) (siegelModularUnitPair 3 7)
          levelSixLowerShear = -8 ∧
      expDual ordinaryWeight2Mod5 (by norm_num) 11 1 1
          ordinaryWeight2Mod5_matrix_and_invertible.2.2.2
          (beilinsonKatoSyntomicElement ordinarySiegelTowerMod5 1
            le_rfl le_rfl 1 7 13 isAdmissibleSmoothing_mod5_7_13) ≠ 0 ∧
      expDual supersingularWeight4Mod3 (by norm_num) 2 2 2
          (isSyntomicInvertible_supersingularWeight4Mod3 (by norm_num) (by norm_num))
          (beilinsonKatoSyntomicElement supersingularSiegelTowerMod3 2
            (by norm_num) (by norm_num) 1 5 7 isAdmissibleSmoothing_mod3_5_7) ≠ 0 := by
  intro u₁ v₁
  have hcoeff1 : PowerSeries.coeff 1 (tateCuspSteinbergDlog u₁ v₁) = -2 := by
    unfold tateCuspSteinbergDlog
    simp only [u₁, v₁, Int.cast_one, Int.cast_zero, one_smul, zero_smul, sub_zero]
    rw [coeff_qLogDerivUnit_eulerFactorUnit (2 : ℚ) le_rfl le_rfl]
    norm_num
  have hne : tateCuspSteinbergDlog u₁ v₁ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (PowerSeries.coeff 1) h0
    rw [hcoeff1, map_zero] at hc
    norm_num at hc
  have hc480 : PowerSeries.constantCoeff
      (tateCuspDlog ℚ (Additive.ofMul (smoothedSiegelTateUnit smoothingPairFiveOne 1 1))) =
      480 := by
    rw [constantCoeff_tateCuspDlog]
    have hval : smoothingPairFiveOne.valuationShift = 480 := rfl
    change (smoothingPairFiveOne.valuationShift : ℚ) = 480
    rw [hval]
    norm_num
  exact ⟨hcoeff1, hne, (tateCuspSteinbergDlog_skew_and_diag u₁ v₁).2,
    qDeriv_colemanLogIntegral_steinberg u₁ v₁, hc480,
    beilinsonCupCocycle_two_three_ne_zero.2.2.2.2.1,
    ordinarySiegelTowerMod5_expDual_ne_zero.1,
    supersingularSiegelTowerMod3_expDual_ne_zero (by norm_num) (by norm_num)⟩

/-- **Sharpness Obstruction (Necessity of Nonzero Cusp $q$-Valuation for the Tame Wedge Symbol)**:
on any pair of pure unit formal $q$-series ($v_q(u) = v_q(v) = 0$), `tateCuspSteinbergDlog u v`
vanishes identically even when both $d\log u \ne 0$ and $d\log v \ne 0$; similarly, dropping
`constantCoeff F = 0` breaks `qDeriv (colemanLogIntegral F) = F` at $F = 1$. -/
theorem tateCuspSteinbergDlog_pureUnit_sharpness :
    (∀ (R : Type) [CommRing R] (U V : (PowerSeries R)ˣ),
        tateCuspSteinbergDlog (⟨0, U⟩ : TateCuspUnit R) ⟨0, V⟩ = 0) ∧
      (let u₀ : TateCuspUnit ℚ := ⟨0, eulerFactorUnit (1 : ℚ) 1 le_rfl⟩
       let v₀ : TateCuspUnit ℚ := ⟨0, eulerFactorUnit (2 : ℚ) 1 le_rfl⟩
       tateCuspDlog ℚ (Additive.ofMul u₀) ≠ 0 ∧
         tateCuspDlog ℚ (Additive.ofMul v₀) ≠ 0 ∧
         tateCuspSteinbergDlog u₀ v₀ = 0) ∧
      qDeriv (colemanLogIntegral (1 : PowerSeries ℚ)) ≠ (1 : PowerSeries ℚ) := by
  refine ⟨fun R _ U V ↦ ?_, ?_, ?_⟩
  · unfold tateCuspSteinbergDlog
    simp only [Int.cast_zero, zero_smul, sub_self]
  · intro u₀ v₀
    have hu₀ : tateCuspDlog ℚ (Additive.ofMul u₀) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (PowerSeries.coeff 1) h0
      rw [tateCuspDlog_apply, coeff_succ_qLogDifferential 0 _ 0,
        coeff_qLogDerivUnit_eulerFactorUnit (1 : ℚ) le_rfl le_rfl, map_zero] at hc
      norm_num at hc
    have hv₀ : tateCuspDlog ℚ (Additive.ofMul v₀) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (PowerSeries.coeff 1) h0
      rw [tateCuspDlog_apply, coeff_succ_qLogDifferential 0 _ 0,
        coeff_qLogDerivUnit_eulerFactorUnit (2 : ℚ) le_rfl le_rfl, map_zero] at hc
      norm_num at hc
    have hzero : tateCuspSteinbergDlog u₀ v₀ = 0 := by
      unfold tateCuspSteinbergDlog
      simp only [u₀, v₀, Int.cast_zero, zero_smul, sub_self]
    exact ⟨hu₀, hv₀, hzero⟩
  · intro h1
    have hc := congrArg (PowerSeries.coeff 0) h1
    rw [coeff_qDeriv, Nat.cast_zero, zero_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_one] at hc
    exact zero_ne_one hc

end GroundWitnessesAndSharpness

end PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

end
