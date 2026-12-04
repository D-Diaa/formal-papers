module

public import PaperLib.NumberTheory.PadicHodge.KatoReciprocity.SiegelLogResidue
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Lemmas
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Smoothed Siegel Units, Logarithmic Differentials, and Kato-Kings Eisenstein Moments

This module builds on `PaperLib.NumberTheory.PadicHodge.KatoReciprocity.SiegelLogResidue` to
develop formal $q$-series logarithmic differentials, $(c, d)$-smoothed Siegel units, Kato's
Siegel-Eisenstein logarithmic derivative identity, Hecke $U_p$-trace compatibility, diamond
equivariance, higher-weight Eisenstein $q$-expansions, and Kato-Kings symmetric polynomial moments
over arbitrary pro-levels $M_n = N p^n$ ($N \ge 1$, prime $p$, tower depth $n \ge 1$) and weights
$k \ge 2$ ($1 \le r \le k - 1$).
-/

@[expose] public section

open scoped BigOperators
open NumberTheory.SiegelLogResidue
open scoped NumberTheory.SiegelLogResidue NumberTheory.SiegelLogResidue.SmoothingPair

namespace NumberTheory.SiegelLogDifferential

/-! ### Formal $q$-series logarithmic derivative and Laurent-shifted $q$-units -/

/-- The formal $q$-derivation $q \frac{d}{dq} = X \cdot \frac{d}{dX}$ on `PowerSeries R`. -/
noncomputable def qDeriv {R : Type*} [CommRing R] (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.X * PowerSeries.derivative F

/-- Action of `qDeriv` on the $m$-th Fourier coefficient: $\mathrm{coeff}_m(q \frac{d}{dq} F) =
m \cdot \mathrm{coeff}_m(F)$. -/
theorem coeff_qDeriv {R : Type*} [CommRing R] (F : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (qDeriv F) = (m : R) * PowerSeries.coeff m F := by
  cases m with
  | zero => simp [qDeriv]
  | succ n =>
    unfold qDeriv
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- Vanishing of `qDeriv` on $0$. -/
@[scoped simp]
theorem qDeriv_zero {R : Type*} [CommRing R] : qDeriv (0 : PowerSeries R) = 0 := by
  ext m
  simp [coeff_qDeriv]

/-- Vanishing of `qDeriv` on $1$. -/
@[scoped simp]
theorem qDeriv_one {R : Type*} [CommRing R] : qDeriv (1 : PowerSeries R) = 0 := by
  ext m
  rw [coeff_qDeriv, PowerSeries.coeff_one]
  split_ifs with hm
  · subst hm
    simp
  · simp

/-- Vanishing of `qDeriv` on constant power series `PowerSeries.C r`. -/
@[scoped simp]
theorem qDeriv_C {R : Type*} [CommRing R] (r : R) : qDeriv (PowerSeries.C r) = 0 := by
  ext m
  rw [coeff_qDeriv, PowerSeries.coeff_C]
  split_ifs with hm
  · subst hm
    simp
  · simp

/-- Additivity of `qDeriv`. -/
theorem qDeriv_add {R : Type*} [CommRing R] (F G : PowerSeries R) :
    qDeriv (F + G) = qDeriv F + qDeriv G := by
  ext m
  simp [coeff_qDeriv, mul_add]

/-- Leibniz product rule $q \frac{d}{dq}(F \cdot G) = F \cdot q \frac{d}{dq} G + G \cdot
q \frac{d}{dq} F$ on formal $q$-expansions. -/
theorem qDeriv_mul {R : Type*} [CommRing R] (F G : PowerSeries R) :
    qDeriv (F * G) = F * qDeriv G + G * qDeriv F := by
  unfold qDeriv
  rw [(PowerSeries.derivative (R := R)).leibniz F G]
  simp only [smul_eq_mul]
  ring

/-- Coefficient formula for the $s$-fold iterated $q$-derivation $(q \frac{d}{dq})^s$. -/
theorem coeff_iterate_qDeriv {R : Type*} [CommRing R] (s : ℕ) (F : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (qDeriv^[s] F) = (m : R) ^ s * PowerSeries.coeff m F := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', coeff_qDeriv, ih]
    ring

/-- Naturality of iterated `qDeriv` under ring homomorphisms `PowerSeries.map φ`. -/
theorem iterate_qDeriv_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (s : ℕ)
    (F : PowerSeries R) :
    qDeriv^[s] (PowerSeries.map φ F) = PowerSeries.map φ (qDeriv^[s] F) := by
  ext m
  simp [coeff_iterate_qDeriv]

/-- The formal logarithmic $q$-derivative $U^{-1} \cdot q \frac{d}{dq} U$ of a unit formal power
series $U \in R[[q]]^\times$. -/
noncomputable def qLogDerivUnit {R : Type*} [CommRing R] (U : (PowerSeries R)ˣ) : PowerSeries R :=
  (↑U⁻¹ : PowerSeries R) * qDeriv (↑U : PowerSeries R)

/-- Vanishing of `qLogDerivUnit` at the multiplicative identity $1$. -/
@[scoped simp]
theorem qLogDerivUnit_one {R : Type*} [CommRing R] : qLogDerivUnit (1 : (PowerSeries R)ˣ) = 0 := by
  simp [qLogDerivUnit]

/-- Every unit formal $q$-series has zero constant term in its logarithmic $q$-derivative. -/
theorem constantCoeff_qLogDerivUnit {R : Type*} [CommRing R] (U : (PowerSeries R)ˣ) :
    PowerSeries.constantCoeff (qLogDerivUnit U) = 0 := by
  unfold qLogDerivUnit
  have hzero : PowerSeries.constantCoeff (qDeriv (↑U : PowerSeries R)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [coeff_qDeriv]
  rw [map_mul, hzero, mul_zero]

/-- Multiplicative-to-additive homomorphism $q \frac{d}{dq} \log(U \cdot V) =
q \frac{d}{dq} \log U + q \frac{d}{dq} \log V$ on unit formal $q$-series. -/
theorem qLogDerivUnit_mul {R : Type*} [CommRing R] (U V : (PowerSeries R)ˣ) :
    qLogDerivUnit (U * V) = qLogDerivUnit U + qLogDerivUnit V := by
  unfold qLogDerivUnit
  rw [mul_inv_rev, Units.val_mul, Units.val_mul, qDeriv_mul]
  calc
    ((↑V⁻¹ : PowerSeries R) * (↑U⁻¹ : PowerSeries R)) *
        ((↑U : PowerSeries R) * qDeriv (↑V : PowerSeries R) +
          (↑V : PowerSeries R) * qDeriv (↑U : PowerSeries R))
      = (↑V⁻¹ : PowerSeries R) * ((↑U⁻¹ : PowerSeries R) * (↑U : PowerSeries R)) *
          qDeriv (↑V : PowerSeries R) +
        ((↑V⁻¹ : PowerSeries R) * (↑V : PowerSeries R)) *
          ((↑U⁻¹ : PowerSeries R) * qDeriv (↑U : PowerSeries R)) := by ring
    _ = _ := by
      rw [Units.inv_mul, Units.inv_mul]
      ring

/-- Inversion rule $q \frac{d}{dq} \log(U^{-1}) = -q \frac{d}{dq} \log U$. -/
theorem qLogDerivUnit_inv {R : Type*} [CommRing R] (U : (PowerSeries R)ˣ) :
    qLogDerivUnit U⁻¹ = -qLogDerivUnit U :=
  eq_neg_of_add_eq_zero_left (by rw [← qLogDerivUnit_mul, inv_mul_cancel, qLogDerivUnit_one])

private lemma qLogDerivUnit_pow {R : Type*} [CommRing R] (U : (PowerSeries R)ˣ) (m : ℕ) :
    qLogDerivUnit (U ^ m) = m • qLogDerivUnit U := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, qLogDerivUnit_mul, ih, succ_nsmul]

/-- Integer-power linearity $q \frac{d}{dq} \log(U^e) = e \cdot q \frac{d}{dq} \log U$. -/
theorem qLogDerivUnit_zpow {R : Type*} [CommRing R] (U : (PowerSeries R)ˣ) (e : ℤ) :
    qLogDerivUnit (U ^ e) = e • qLogDerivUnit U := by
  cases e with
  | ofNat m => simpa using qLogDerivUnit_pow U m
  | negSucc m => rw [zpow_negSucc, qLogDerivUnit_inv, qLogDerivUnit_pow, negSucc_zsmul]

/-- Finite-product homomorphism $q \frac{d}{dq} \log(\prod_{i \in s} f_i) =
\sum_{i \in s} q \frac{d}{dq} \log(f_i)$. -/
theorem qLogDerivUnit_prod {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → (PowerSeries R)ˣ) :
    qLogDerivUnit (∏ i ∈ s, f i) = ∑ i ∈ s, qLogDerivUnit (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, qLogDerivUnit_mul, ih, Finset.sum_insert ha]

/-- The formal logarithmic differential $q \frac{d}{dq} \log(q^\nu U(q)) = \nu + U^{-1} q U'$ of a
Laurent-shifted $q$-unit with valuation $\nu \in \mathbb{Z}$ and unit factor
$U \in R[[q]]^\times$. -/
noncomputable def qLogDifferential {R : Type*} [CommRing R] (ν : ℤ) (U : (PowerSeries R)ˣ) :
    PowerSeries R :=
  PowerSeries.C (ν : R) + qLogDerivUnit U

/-- Trivial shifted unit $(0, 1)$ has zero `qLogDifferential`. -/
@[scoped simp]
theorem qLogDifferential_zero_one {R : Type*} [CommRing R] :
    qLogDifferential 0 (1 : (PowerSeries R)ˣ) = 0 := by simp [qLogDifferential]

/-- Constant term ($m = 0$) of `qLogDifferential ν U` equals the cast of $\nu$. -/
theorem constantCoeff_qLogDifferential {R : Type*} [CommRing R] (ν : ℤ) (U : (PowerSeries R)ˣ) :
    PowerSeries.constantCoeff (qLogDifferential ν U) = (ν : R) := by
  simp [qLogDifferential, constantCoeff_qLogDerivUnit]

/-- Positive-index Fourier coefficients ($m + 1 \ge 1$) of `qLogDifferential ν U`. -/
theorem coeff_succ_qLogDifferential {R : Type*} [CommRing R] (ν : ℤ) (U : (PowerSeries R)ˣ)
    (m : ℕ) :
    PowerSeries.coeff (m + 1) (qLogDifferential ν U) =
      PowerSeries.coeff (m + 1) (qLogDerivUnit U) := by
  unfold qLogDifferential
  rw [map_add, PowerSeries.coeff_C]
  simp

/-- Multiplicative-to-additive homomorphism of `qLogDifferential` on shifted $q$-units. -/
theorem qLogDifferential_mul {R : Type*} [CommRing R] (ν₁ ν₂ : ℤ) (U V : (PowerSeries R)ˣ) :
    qLogDifferential (ν₁ + ν₂) (U * V) = qLogDifferential ν₁ U + qLogDifferential ν₂ V := by
  unfold qLogDifferential
  rw [Int.cast_add, map_add, qLogDerivUnit_mul]
  ring

/-- Integer-power linearity of `qLogDifferential` on shifted $q$-units. -/
theorem qLogDifferential_zpow {R : Type*} [CommRing R] (ν e : ℤ) (U : (PowerSeries R)ˣ) :
    qLogDifferential (e * ν) (U ^ e) = e • qLogDifferential ν U := by
  ext m
  cases m with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_qLogDifferential, zsmul_eq_mul]
  | succ k =>
    rw [coeff_succ_qLogDifferential, map_zsmul, coeff_succ_qLogDifferential, qLogDerivUnit_zpow,
      map_zsmul]

/-- The elementary formal $q$-Euler factor $1 - a q^m \in R[[q]]$. -/
noncomputable def eulerFactorSeries {R : Type*} [CommRing R] (a : R) (m : ℕ) : PowerSeries R :=
  1 - PowerSeries.C a * PowerSeries.X ^ m

/-- Specialization $1 - 0 \cdot q^m = 1$ of `eulerFactorSeries`. -/
@[scoped simp]
theorem eulerFactorSeries_zero_left {R : Type*} [CommRing R] (m : ℕ) :
    eulerFactorSeries (0 : R) m = 1 := by simp [eulerFactorSeries]

/-- Geometric inverse series $\sum_{r=0}^\infty a^r q^{m r}$ of $1 - a q^m$ for $m \ge 1$. -/
noncomputable def eulerFactorInvSeries {R : Type*} [CommRing R] (a : R) (m : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if m ∣ n then a ^ (n / m) else 0

private lemma coeff_shift_eulerFactorInv {R : Type*} [CommRing R] (a : R) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    a * (if m ≤ n then PowerSeries.coeff (n - m) (eulerFactorInvSeries a m) else 0) =
      if m ∣ n then a ^ (n / m) else 0 := by
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  unfold eulerFactorInvSeries
  simp only [PowerSeries.coeff_mk]
  by_cases hle : m ≤ n
  · simp only [hle, ↓reduceIte]
    by_cases hdvd : m ∣ n
    · obtain ⟨q, rfl⟩ := hdvd
      cases q with
      | zero => omega
      | succ q' =>
        have hdvd_sub : m ∣ m * (q' + 1) - m := ⟨q', by simp [Nat.mul_succ]⟩
        simp only [dvd_mul_right, hdvd_sub, ↓reduceIte]
        rw [Nat.mul_div_right (q' + 1) hm_pos]
        simp [Nat.mul_succ, Nat.mul_div_right _ hm_pos, pow_succ']
    · have hnot_sub : ¬ (m ∣ n - m) := fun hsub ↦
        hdvd (Nat.sub_add_cancel hle ▸ dvd_add hsub (dvd_refl m))
      simp [hdvd, hnot_sub]
  · simp [hle, Nat.not_dvd_of_pos_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      (Nat.lt_of_not_ge hle)]

/-- Exact formal geometric-series inversion $(1 - a q^m) \sum_{r=0}^\infty a^r q^{m r} = 1$ for
$m \ge 1$. -/
theorem eulerFactorSeries_mul_inv {R : Type*} [CommRing R] (a : R) {m : ℕ} (hm : 1 ≤ m) :
    eulerFactorSeries a m * eulerFactorInvSeries a m = 1 := by
  ext n
  unfold eulerFactorSeries
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ (m ≤ 0) := by omega
    simp [eulerFactorInvSeries, hnot]
  · rw [coeff_shift_eulerFactorInv a hm (Nat.pos_of_ne_zero hn0)]
    simp [eulerFactorInvSeries, PowerSeries.coeff_one, hn0]

/-- Elementary Euler factor $1 - a q^m$ ($m \ge 1$) packaged as a unit in `(PowerSeries R)ˣ`. -/
noncomputable def eulerFactorUnit {R : Type*} [CommRing R] (a : R) (m : ℕ) (hm : 1 ≤ m) :
    (PowerSeries R)ˣ :=
  ⟨eulerFactorSeries a m, eulerFactorInvSeries a m, eulerFactorSeries_mul_inv a hm, by
    rw [mul_comm]
    exact eulerFactorSeries_mul_inv a hm⟩

/-- Exact Fourier coefficients of $q \frac{d}{dq} \log(1 - a q^m)$ for $m \ge 1$ and $n \ge 1$. -/
theorem coeff_qLogDerivUnit_eulerFactorUnit {R : Type*} [CommRing R] (a : R) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    PowerSeries.coeff n (qLogDerivUnit (eulerFactorUnit a m hm)) =
      if m ∣ n then -((m : R) * a ^ (n / m)) else 0 := by
  unfold qLogDerivUnit eulerFactorUnit
  dsimp
  have hderiv : qDeriv (eulerFactorSeries a m) =
      -(PowerSeries.C ((m : R) * a) * PowerSeries.X ^ m) := by
    ext k
    rw [coeff_qDeriv]
    unfold eulerFactorSeries
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow, map_neg,
      PowerSeries.coeff_C_mul_X_pow]
    by_cases hk0 : k = 0
    · subst hk0
      have hne : 0 ≠ m := by omega
      simp [hne]
    · simp only [hk0, ↓reduceIte, zero_sub, mul_neg]
      split_ifs with hkm
      · subst hkm
        rfl
      · simp
  rw [hderiv, mul_neg, map_neg, mul_comm (eulerFactorInvSeries a m), mul_assoc]
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', mul_assoc]
  rw [coeff_shift_eulerFactorInv a hm hn]
  split_ifs with hdvd
  · ring
  · simp

/-! ### Smoothed Siegel units and Kato's logarithmic derivative identity -/

/-- Bilateral $m$-th Siegel Euler factor $(1 - \zeta q^m)(1 - \zeta^{-1} q^m)$ ($m \ge 1$). -/
noncomputable def siegelBilateralFactor {R : Type*} [CommRing R] (ζ : Rˣ) (m : ℕ) (hm : 1 ≤ m) :
    (PowerSeries R)ˣ :=
  eulerFactorUnit (↑ζ : R) m hm * eulerFactorUnit (↑ζ⁻¹ : R) m hm

/-- Truncated Siegel unit product $\prod_{j=1}^{M_0} (1 - \zeta q^j)(1 - \zeta^{-1} q^j)$. -/
noncomputable def siegelPartialUnit {R : Type*} [CommRing R] (ζ : Rˣ) : ℕ → (PowerSeries R)ˣ
  | 0 => 1
  | m + 1 => siegelPartialUnit ζ m * siegelBilateralFactor ζ (m + 1) (Nat.le_add_left 1 m)

/-- Empty truncated Siegel product equals $1$. -/
@[scoped simp]
theorem siegelPartialUnit_zero {R : Type*} [CommRing R] (ζ : Rˣ) : siegelPartialUnit ζ 0 = 1 :=
  rfl

private lemma coeff_mul_eq_of_le {R : Type*} [CommRing R] {F₁ F₂ G₁ G₂ : PowerSeries R} {M : ℕ}
    (hF : ∀ k ≤ M, PowerSeries.coeff k F₁ = PowerSeries.coeff k F₂)
    (hG : ∀ k ≤ M, PowerSeries.coeff k G₁ = PowerSeries.coeff k G₂) :
    ∀ k ≤ M, PowerSeries.coeff k (F₁ * G₁) = PowerSeries.coeff k (F₂ * G₂) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl ?_
  intro uv huv
  have huv_eq : uv.1 + uv.2 = k := Finset.mem_antidiagonal.mp huv
  rw [hF uv.1 (by omega), hG uv.2 (by omega)]

private lemma coeff_eulerFactor_of_lt {R : Type*} [CommRing R] (a : R) {m k : ℕ} (hk : k < m) :
    PowerSeries.coeff k (eulerFactorSeries a m) = PowerSeries.coeff k (1 : PowerSeries R) := by
  unfold eulerFactorSeries
  rw [map_sub, PowerSeries.coeff_C_mul_X_pow]
  have hne : k ≠ m := by omega
  simp [hne]

private lemma coeff_siegelPartialUnit_add {R : Type*} [CommRing R] (ζ : Rˣ) (m d : ℕ) :
    ∀ k ≤ m,
      PowerSeries.coeff k (↑(siegelPartialUnit ζ (m + d)) : PowerSeries R) =
        PowerSeries.coeff k (↑(siegelPartialUnit ζ m) : PowerSeries R) := by
  induction d with
  | zero =>
    intro k hk_le
    clear hk_le
    simp
  | succ d ih =>
    intro k hk
    rw [Nat.add_succ, siegelPartialUnit, Units.val_mul, siegelBilateralFactor, Units.val_mul]
    have hbil := coeff_mul_eq_of_le (M := k)
      (fun r hr ↦ coeff_eulerFactor_of_lt (↑ζ : R) (m := m + d + 1) (by omega))
      (fun r hr ↦ coeff_eulerFactor_of_lt (↑ζ⁻¹ : R) (m := m + d + 1) (by omega))
    rw [mul_one] at hbil
    have hself : ∀ r ≤ k,
        PowerSeries.coeff r (↑(siegelPartialUnit ζ (m + d)) : PowerSeries R) =
          PowerSeries.coeff r (↑(siegelPartialUnit ζ (m + d)) : PowerSeries R) := by
      intro r hr_le
      clear hr_le
      rfl
    have hprod := coeff_mul_eq_of_le (M := k) hself hbil k le_rfl
    rw [mul_one] at hprod
    unfold eulerFactorUnit
    dsimp
    rw [hprod, ih k hk]

/-- Underlying formal power series of $\prod_{m=1}^\infty (1 - \zeta q^m)(1 - \zeta^{-1} q^m)$. -/
noncomputable def siegelInfiniteSeries {R : Type*} [CommRing R] (ζ : Rˣ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n (↑(siegelPartialUnit ζ n) : PowerSeries R)

/-- Constant term of `siegelInfiniteSeries ζ` equals $1$. -/
theorem constantCoeff_siegelInfiniteSeries {R : Type*} [CommRing R] (ζ : Rˣ) :
    PowerSeries.constantCoeff (siegelInfiniteSeries ζ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [siegelInfiniteSeries]

/-- Exact formal infinite Siegel unit product
$\prod_{m=1}^\infty (1 - \zeta q^m)(1 - \zeta^{-1} q^m) \in R[[q]]^\times$. -/
noncomputable def siegelUnitProduct {R : Type*} [CommRing R] (ζ : Rˣ) : (PowerSeries R)ˣ :=
  ⟨siegelInfiniteSeries ζ,
    PowerSeries.invOfUnit (siegelInfiniteSeries ζ) 1,
    PowerSeries.mul_invOfUnit (siegelInfiniteSeries ζ) 1 (constantCoeff_siegelInfiniteSeries ζ),
    PowerSeries.invOfUnit_mul (siegelInfiniteSeries ζ) 1 (constantCoeff_siegelInfiniteSeries ζ)⟩

/-- Bilateral root-of-unity trace $\zeta^t + \zeta^{-t} \in R$. -/
def bilateralTrace {R : Type*} [CommRing R] (ζ : Rˣ) (t : ℤ) : R :=
  (↑(ζ ^ t) : R) + (↑(ζ ^ (-t)) : R)

/-- Fourier coefficients of $q \frac{d}{dq} \log$ of `siegelUnitProduct ζ` for $n \ge 1$. -/
theorem coeff_qLogDerivUnit_siegelUnitProduct {R : Type*} [CommRing R] (ζ : Rˣ) {n : ℕ}
    (hn : 1 ≤ n) :
    PowerSeries.coeff n (qLogDerivUnit (siegelUnitProduct ζ)) =
      -∑ d ∈ n.divisors, (d : R) * bilateralTrace ζ (n / d : ℕ) := by
  have hn_ne : n ≠ 0 := by omega
  have hval_eq : ∀ k ≤ n,
      PowerSeries.coeff k (↑(siegelUnitProduct ζ) : PowerSeries R) =
        PowerSeries.coeff k (↑(siegelPartialUnit ζ n) : PowerSeries R) := by
    intro k hk
    unfold siegelUnitProduct siegelInfiniteSeries
    dsimp
    rw [PowerSeries.coeff_mk, ← Nat.add_sub_of_le hk]
    exact (coeff_siegelPartialUnit_add ζ k (n - k) k le_rfl).symm
  have hinv_eq : ∀ k ≤ n,
      PowerSeries.coeff k (↑(siegelUnitProduct ζ)⁻¹ : PowerSeries R) =
        PowerSeries.coeff k (↑(siegelPartialUnit ζ n)⁻¹ : PowerSeries R) := by
    have hmid : ∀ k ≤ n,
        PowerSeries.coeff k ((↑(siegelUnitProduct ζ)⁻¹ : PowerSeries R) *
          (↑(siegelPartialUnit ζ n) : PowerSeries R)) =
        PowerSeries.coeff k (1 : PowerSeries R) := fun k hk ↦ by
      have hself1 : ∀ r ≤ k,
          PowerSeries.coeff r (↑(siegelUnitProduct ζ)⁻¹ : PowerSeries R) =
            PowerSeries.coeff r (↑(siegelUnitProduct ζ)⁻¹ : PowerSeries R) := by
        intro r hr_le
        clear hr_le
        rfl
      have heq := coeff_mul_eq_of_le (M := k) hself1
        (fun r hr ↦ (hval_eq r (le_trans hr hk)).symm) k le_rfl
      rw [heq, Units.inv_mul]
    intro k hk
    have hself2 : ∀ r ≤ n,
        PowerSeries.coeff r (↑(siegelPartialUnit ζ n)⁻¹ : PowerSeries R) =
          PowerSeries.coeff r (↑(siegelPartialUnit ζ n)⁻¹ : PowerSeries R) := by
      intro r hr_le
      clear hr_le
      rfl
    have hright := coeff_mul_eq_of_le hmid hself2 k hk
    rw [one_mul, mul_assoc, Units.mul_inv, mul_one] at hright
    exact hright
  have hlog_eq : PowerSeries.coeff n (qLogDerivUnit (siegelUnitProduct ζ)) =
      PowerSeries.coeff n (qLogDerivUnit (siegelPartialUnit ζ n)) := by
    unfold qLogDerivUnit
    exact coeff_mul_eq_of_le hinv_eq
      (fun k hk ↦ by rw [coeff_qDeriv, coeff_qDeriv, hval_eq k hk]) n le_rfl
  rw [hlog_eq]
  have hpart_sum : ∀ M : ℕ,
      PowerSeries.coeff n (qLogDerivUnit (siegelPartialUnit ζ M)) =
        ∑ j ∈ Finset.range M,
          (if j + 1 ∣ n then -(((j + 1 : ℕ) : R) * bilateralTrace ζ (n / (j + 1) : ℕ))
            else 0) := by
    intro M
    induction M with
    | zero => simp [siegelPartialUnit]
    | succ M ih =>
      rw [siegelPartialUnit, qLogDerivUnit_mul, map_add, ih, Finset.sum_range_succ]
      rw [siegelBilateralFactor, qLogDerivUnit_mul, map_add]
      rw [coeff_qLogDerivUnit_eulerFactorUnit (↑ζ : R) (Nat.le_add_left 1 M) hn]
      rw [coeff_qLogDerivUnit_eulerFactorUnit (↑ζ⁻¹ : R) (Nat.le_add_left 1 M) hn]
      congr 1
      split_ifs with hdvd
      · unfold bilateralTrace
        rw [zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
          Units.val_pow_eq_pow_val]
        ring
      · simp
  rw [hpart_sum n, ← Finset.sum_neg_distrib]
  have hbij :
      (∑ j ∈ Finset.range n,
          (if j + 1 ∣ n then -(((j + 1 : ℕ) : R) * bilateralTrace ζ (n / (j + 1) : ℕ))
            else 0)) =
        ∑ d ∈ (Finset.range n).image (fun j ↦ j + 1),
          (if d ∣ n then -((d : R) * bilateralTrace ζ (n / d : ℕ)) else 0) := by
    symm
    refine Finset.sum_image ?_
    intro a ha_mem b hb_mem hab
    clear ha_mem hb_mem
    exact Nat.add_right_cancel hab
  rw [hbij]
  symm
  have hcongr_div :
      (∑ d ∈ n.divisors, -((d : R) * bilateralTrace ζ (n / d : ℕ))) =
        ∑ d ∈ n.divisors, (if d ∣ n then -((d : R) * bilateralTrace ζ (n / d : ℕ)) else 0) :=
    Finset.sum_congr rfl fun d hd ↦ by simp [Nat.dvd_of_mem_divisors hd]
  rw [hcongr_div]
  refine Finset.sum_subset ?_ ?_
  · intro d hd
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd
    exact Finset.mem_image.mpr ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro d hd_img hnot_div
    clear hd_img
    have hnot_dvd : ¬ (d ∣ n) := fun hdvd ↦ hnot_div (Nat.mem_divisors.mpr ⟨hdvd, hn_ne⟩)
    simp [hnot_dvd]

/-- The $(c, d)$-smoothed weight-$2$ bilateral cyclotomic trace kernel at divisor quotient $v$. -/
def smoothedTraceTwo {N p n : ℕ} {R : Type*} [CommRing R] (S : SmoothingPair N p n) (ζ : Rˣ)
    (b : ℤ) (v : ℕ) : R :=
  ((S.c ^ 2 * S.d ^ 2 : ℤ) : R) * bilateralTrace ζ (b * (v : ℤ)) -
    ((S.d ^ 2 : ℤ) : R) * bilateralTrace ζ (S.c * b * (v : ℤ)) -
    ((S.c ^ 2 : ℤ) : R) * bilateralTrace ζ (S.d * b * (v : ℤ)) +
    bilateralTrace ζ (S.c * S.d * b * (v : ℤ))

/-- Principal unit $q$-series factor of the $(c, d)$-smoothed Siegel unit
${}_{c, d} g_{0, b/(N p^n)} = q^{\nu_{c, d}} \cdot U_{c, d}(q)$. -/
noncomputable def smoothedSiegelUnitSeries {N p n : ℕ} {R : Type*} [CommRing R]
    (S : SmoothingPair N p n) (ζ : Rˣ) (b : ℤ) : (PowerSeries R)ˣ :=
  siegelUnitProduct (ζ ^ b) ^ (S.c ^ 2 * S.d ^ 2) *
    siegelUnitProduct (ζ ^ (S.c * b)) ^ (-S.d ^ 2) *
    siegelUnitProduct (ζ ^ (S.d * b)) ^ (-S.c ^ 2) *
    siegelUnitProduct (ζ ^ (S.c * S.d * b))

/-- The $(c, d)$-smoothed weight-$2$ Eisenstein formal $q$-expansion
${}_{c, d} E^{(2)}_{0, b/(N p^n)} \in R[[q]]$. -/
noncomputable def smoothedEisensteinTwo {N p n : ℕ} {R : Type*} [CommRing R]
    (S : SmoothingPair N p n) (ζ : Rˣ) (b : ℤ) : PowerSeries R :=
  PowerSeries.mk fun m ↦
    if m = 0 then (S.valuationShift : R)
    else -∑ u ∈ m.divisors, (u : R) * smoothedTraceTwo S ζ b (m / u)

/-- Constant term ($m = 0$) of `smoothedEisensteinTwo` equals `S.valuationShift`. -/
theorem constantCoeff_smoothedEisensteinTwo {N p n : ℕ} {R : Type*} [CommRing R]
    (S : SmoothingPair N p n) (ζ : Rˣ) (b : ℤ) :
    PowerSeries.constantCoeff (smoothedEisensteinTwo S ζ b) = (S.valuationShift : R) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [smoothedEisensteinTwo]

private lemma bilateralTrace_zpow {R : Type*} [CommRing R] (ζ : Rˣ) (a : ℤ) (v : ℕ) :
    bilateralTrace (ζ ^ a) (v : ℤ) = bilateralTrace ζ (a * (v : ℤ)) := by
  unfold bilateralTrace
  rw [← zpow_mul, ← zpow_mul, mul_neg]

/-- **Kato's Siegel-Eisenstein Logarithmic Derivative Identity**: the logarithmic differential
$q \frac{d}{dq} \log({}_{c, d} g_{0, b/(N p^n)})$ equals ${}_{c, d} E^{(2)}_{0, b/(N p^n)}$ at
every Fourier index $m \ge 0$ and tower level $n \ge 1$. -/
theorem qLogDifferential_smoothedSiegelUnit {N p n : ℕ} {R : Type*} [CommRing R]
    (S : SmoothingPair N p n) (ζ : Rˣ) (b : ℤ) :
    qLogDifferential S.valuationShift (smoothedSiegelUnitSeries S ζ b) =
        smoothedEisensteinTwo S ζ b ∧
      (12 : R) * PowerSeries.constantCoeff (smoothedEisensteinTwo S ζ b) =
        (((S.c ^ 2 - 1) * (S.d ^ 2 - 1) : ℤ) : R) := by
  refine ⟨?_, ?_⟩
  · ext m
    cases m with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_qLogDifferential,
        constantCoeff_smoothedEisensteinTwo]
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      have hk_ne : k + 1 ≠ 0 := by omega
      rw [coeff_succ_qLogDifferential]
      unfold smoothedSiegelUnitSeries smoothedEisensteinTwo
      simp only [PowerSeries.coeff_mk, hk_ne, ↓reduceIte]
      rw [qLogDerivUnit_mul, qLogDerivUnit_mul, qLogDerivUnit_mul]
      rw [qLogDerivUnit_zpow, qLogDerivUnit_zpow, qLogDerivUnit_zpow]
      simp only [map_add, map_zsmul]
      rw [coeff_qLogDerivUnit_siegelUnitProduct _ hk1]
      rw [coeff_qLogDerivUnit_siegelUnitProduct _ hk1]
      rw [coeff_qLogDerivUnit_siegelUnitProduct _ hk1]
      rw [coeff_qLogDerivUnit_siegelUnitProduct _ hk1]
      simp_rw [zsmul_eq_mul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro u hu_mem
      clear hu_mem
      unfold smoothedTraceTwo
      rw [bilateralTrace_zpow, bilateralTrace_zpow, bilateralTrace_zpow, bilateralTrace_zpow]
      push_cast
      ring
  · rw [constantCoeff_smoothedEisensteinTwo]
    simpa [Int.cast_mul] using (congrArg (Int.cast : ℤ → R) S.twelve_mul_valuationShift)

/-- Formal Hecke $U_p$ operator $\sum_m a_{p m} q^m$ on `PowerSeries R`. -/
noncomputable def heckeUp {R : Type*} [CommRing R] (p : ℕ) (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun m ↦ PowerSeries.coeff (p * m) F

/-- Vanishing of `heckeUp` on $0$. -/
@[scoped simp]
theorem heckeUp_zero {R : Type*} [CommRing R] (p : ℕ) : heckeUp p (0 : PowerSeries R) = 0 := by
  ext m
  simp [heckeUp]

/-- Formal Frobenius $V_p$ operator $F(q^p)$ on `PowerSeries R`. -/
noncomputable def frobeniusVp {R : Type*} [CommRing R] (p : ℕ) (F : PowerSeries R) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦ if p ∣ n then PowerSeries.coeff (n / p) F else 0

/-- Coefficient formula for `heckeUp`. -/
theorem coeff_heckeUp {R : Type*} [CommRing R] (p : ℕ) (F : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (heckeUp p F) = PowerSeries.coeff (p * m) F := by simp [heckeUp]

/-- Commutation relation $U_p \circ (q \frac{d}{dq})^s = p^s (q \frac{d}{dq})^s \circ U_p$. -/
theorem heckeUp_iterate_qDeriv {R : Type*} [CommRing R] (p s : ℕ) (F : PowerSeries R) :
    heckeUp p (qDeriv^[s] F) = (p : R) ^ s • qDeriv^[s] (heckeUp p F) := by
  ext m
  simp only [coeff_heckeUp, coeff_iterate_qDeriv, map_smul, smul_eq_mul]
  push_cast
  rw [mul_pow]
  ring

/-- Projection formula $U_p(A \cdot V_p(B)) = (U_p A) \cdot B$ ($p \ge 1$). -/
theorem heckeUp_mul_frobeniusVp {R : Type*} [CommRing R] {p : ℕ} (hp : 1 ≤ p)
    (A B : PowerSeries R) :
    heckeUp p (A * frobeniusVp p B) = heckeUp p A * B := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le Nat.zero_lt_one hp
  ext m
  rw [coeff_heckeUp, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  unfold frobeniusVp
  simp only [PowerSeries.coeff_mk]
  let emb : ℕ × ℕ ↪ ℕ × ℕ :=
    ⟨fun uv ↦ (p * uv.1, p * uv.2), fun u₁ u₂ hEq ↦
      Prod.ext (Nat.eq_of_mul_eq_mul_left hp_pos (congrArg Prod.fst hEq))
        (Nat.eq_of_mul_eq_mul_left hp_pos (congrArg Prod.snd hEq))⟩
  have hsub : (Finset.antidiagonal m).map emb ⊆ Finset.antidiagonal (p * m) := by
    intro xy hxy
    rcases Finset.mem_map.mp hxy with ⟨uv, huv, rfl⟩
    have heq : uv.1 + uv.2 = m := Finset.mem_antidiagonal.mp huv
    rw [Finset.mem_antidiagonal]
    change p * uv.1 + p * uv.2 = p * m
    rw [← mul_add, heq]
  have hzero : ∀ xy ∈ Finset.antidiagonal (p * m),
      xy ∉ (Finset.antidiagonal m).map emb →
        PowerSeries.coeff xy.1 A *
          (if p ∣ xy.2 then PowerSeries.coeff (xy.2 / p) B else 0) = 0 := by
    intro xy hxy hnot
    have hsum : xy.1 + xy.2 = p * m := Finset.mem_antidiagonal.mp hxy
    by_cases hdvd2 : p ∣ xy.2
    · obtain ⟨q2, hq2⟩ := hdvd2
      have hle : q2 ≤ m := by nlinarith
      have hq1 : xy.1 = p * (m - q2) := by
        zify [hle]
        linarith
      exact False.elim (hnot (Finset.mem_map.mpr
        ⟨(m - q2, q2), Finset.mem_antidiagonal.mpr (by omega), Prod.ext hq1.symm hq2.symm⟩))
    · simp [hdvd2]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
  refine Finset.sum_congr rfl ?_
  intro uv huv
  clear huv
  have hemb : emb uv = (p * uv.1, p * uv.2) := rfl
  rw [hemb]
  simp [Nat.mul_div_right _ hp_pos, coeff_heckeUp]

private lemma isPrimitiveRoot_zpow_of_coprime {p : ℕ} {R : Type*} [CommRing R]
    (hp : Nat.Prime p) {ω : Rˣ} (hω : IsPrimitiveRoot (↑ω : R) p) {a : ℤ}
    (ha : IsCoprime a (p : ℤ)) {v : ℕ} (hv : ¬ (p ∣ v)) :
    IsPrimitiveRoot (↑(ω ^ (a * (v : ℤ))) : R) p := by
  have hωpZ : ω ^ (p : ℤ) = 1 := by
    rw [zpow_natCast]
    ext
    push_cast
    exact hω.pow_eq_one
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm _ (p : ℤ),
      zpow_mul, hωpZ, one_zpow, Units.val_one]
  · intro l hl
    obtain ⟨u, w, huw⟩ := ha
    have hl_unit : (ω ^ (a * (v : ℤ))) ^ (l : ℤ) = 1 := by
      ext
      simpa [zpow_natCast, Units.val_pow_eq_pow_val] using hl
    have hexp : ((v * l : ℕ) : ℤ) =
        ((a * (v : ℤ)) * (l : ℤ)) * u + (p : ℤ) * (w * (v : ℤ) * (l : ℤ)) := by
      push_cast
      linear_combination ((v : ℤ) * (l : ℤ)) * huw.symm
    have hvl : ω ^ ((v * l : ℕ) : ℤ) = 1 := by
      rw [hexp, zpow_add, zpow_mul ω ((a * (v : ℤ)) * (l : ℤ)) u,
        zpow_mul ω (a * (v : ℤ)) (l : ℤ), hl_unit, one_zpow,
        zpow_mul ω (p : ℤ), hωpZ, one_zpow, mul_one]
    rw [zpow_natCast] at hvl
    have hvlR : (↑ω : R) ^ (v * l) = 1 := by
      rw [← Units.val_pow_eq_pow_val, hvl, Units.val_one]
    exact (hp.dvd_mul.mp ((hω.pow_eq_one_iff_dvd (v * l)).mp hvlR)).resolve_left hv

private lemma sum_zpow_scaled_step {N p n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (hN : 1 ≤ N) (hp : Nat.Prime p) {ζ : Rˣ}
    (hζ : IsPrimitiveRoot (↑ζ : R) (towerModulus N p (n + 1))) {a : ℤ}
    (ha : IsCoprime a (p : ℤ)) (b : ℤ) (v : ℕ) :
    (∑ j ∈ Finset.range p,
        (↑(ζ ^ (a * (b + (j : ℤ) * (towerModulus N p n : ℤ)) * (v : ℤ))) : R)) =
      if p ∣ v then (p : R) * (↑((ζ ^ (p : ℤ)) ^ (a * b * ((v / p : ℕ) : ℤ))) : R) else 0 := by
  let ω : Rˣ := ζ ^ towerModulus N p n
  have hω : IsPrimitiveRoot (↑ω : R) p := by
    rw [Units.val_pow_eq_pow_val ζ]
    exact hζ.pow (towerModulus_pos hN hp (n + 1)) (towerModulus_succ N p n)
  by_cases hdvd : p ∣ v
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hdvd
    rw [Nat.mul_div_right q hp.pos]
    have hunit1 : ζ ^ towerModulus N p (n + 1) = 1 := by
      ext
      push_cast
      exact hζ.pow_eq_one
    have hterm : ∀ j ∈ Finset.range p,
        (↑(ζ ^ (a * (b + (j : ℤ) * (towerModulus N p n : ℤ)) * ((p * q : ℕ) : ℤ))) : R) =
          (↑((ζ ^ (p : ℤ)) ^ (a * b * (q : ℤ))) : R) := by
      intro j hj_mem
      clear hj_mem
      have hexp : a * (b + (j : ℤ) * (towerModulus N p n : ℤ)) * ((p * q : ℕ) : ℤ) =
          (p : ℤ) * (a * b * (q : ℤ)) +
            ((towerModulus N p (n + 1) : ℕ) : ℤ) * (a * (j : ℤ) * (q : ℤ)) := by
        rw [towerModulus_succ]
        push_cast
        ring
      rw [hexp, zpow_add, zpow_mul ζ (p : ℤ),
        zpow_mul ζ ((towerModulus N p (n + 1) : ℕ) : ℤ),
        zpow_natCast ζ (towerModulus N p (n + 1)), hunit1, one_zpow, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · simp only [hdvd, ↓reduceIte]
    have hterm : ∀ j ∈ Finset.range p,
        (↑(ζ ^ (a * (b + (j : ℤ) * (towerModulus N p n : ℤ)) * (v : ℤ))) : R) =
          (↑(ζ ^ (a * b * (v : ℤ))) : R) * (↑(ω ^ (a * (v : ℤ))) : R) ^ j := by
      intro j hj_mem
      clear hj_mem
      have hexp : a * (b + (j : ℤ) * (towerModulus N p n : ℤ)) * (v : ℤ) =
          a * b * (v : ℤ) + (((towerModulus N p n : ℕ) : ℤ) * (a * (v : ℤ))) * (j : ℤ) := by ring
      rw [hexp, zpow_add, Units.val_mul,
        zpow_mul ζ (((towerModulus N p n : ℕ) : ℤ) * (a * (v : ℤ))) (j : ℤ),
        zpow_natCast _ j, Units.val_pow_eq_pow_val,
        zpow_mul ζ ((towerModulus N p n : ℕ) : ℤ) (a * (v : ℤ)), zpow_natCast ζ]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [(isPrimitiveRoot_zpow_of_coprime hp hω ha hdvd).geom_sum_eq_zero hp.one_lt, mul_zero]

private lemma sum_bilateralTrace_step {N p n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (hN : 1 ≤ N) (hp : Nat.Prime p) {ζ : Rˣ}
    (hζ : IsPrimitiveRoot (↑ζ : R) (towerModulus N p (n + 1))) {a : ℤ}
    (ha : IsCoprime a (p : ℤ)) (b : ℤ) (v : ℕ) :
    (∑ j ∈ Finset.range p,
        bilateralTrace ζ (a * (b + (j : ℤ) * (towerModulus N p n : ℤ)) * (v : ℤ))) =
      if p ∣ v then (p : R) * bilateralTrace (ζ ^ (p : ℤ)) (a * b * ((v / p : ℕ) : ℤ)) else 0 := by
  unfold bilateralTrace
  have hneg : ∀ j : ℤ, -(a * (b + j * (towerModulus N p n : ℤ)) * (v : ℤ)) =
      (-a) * (b + j * (towerModulus N p n : ℤ)) * (v : ℤ) := fun j ↦ by ring
  simp only [hneg, Finset.sum_add_distrib]
  rw [sum_zpow_scaled_step hN hp hζ ha b v, sum_zpow_scaled_step hN hp hζ ha.neg_left b v]
  split_ifs with hdvd
  · have hneg2 : (-a) * b * ((v / p : ℕ) : ℤ) = -(a * b * ((v / p : ℕ) : ℤ)) := by ring
    rw [hneg2, ← mul_add]
  · simp

private lemma coprime_prime_of_smoothing {x : ℤ} {N p n : ℕ} (hn : 1 ≤ n)
    (hx : IsCoprime x (6 * (towerModulus N p n : ℤ))) : IsCoprime x (p : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmod : IsCoprime x ((towerModulus N p m : ℤ) * (p : ℤ)) := by
    simpa [towerModulus_succ] using hx.of_mul_right_right
  exact hmod.of_mul_right_right

/-- **Integral Hecke $U_p$-Trace Compatibility** of ${}_{c, d} E^{(2)}_{0, b/(N p^n)}$ from level
$N p^{n + 1}$ to $N p^n$ for all $n \ge 1$ over any integral domain $R$. -/
theorem heckeUp_sum_smoothedEisensteinTwo {N p n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (S : SmoothingPair N p n) {ζ : Rˣ}
    (hζ : IsPrimitiveRoot (↑ζ : R) (towerModulus N p (n + 1))) (b : ℤ) :
    (∑ j ∈ Finset.range p,
        heckeUp p
          (smoothedEisensteinTwo S.liftSucc ζ (b + (j : ℤ) * (towerModulus N p n : ℤ)))) =
      (p : R) • smoothedEisensteinTwo S (ζ ^ (p : ℤ)) b := by
  have hc_p : IsCoprime S.c (p : ℤ) := coprime_prime_of_smoothing S.tower_pos S.coprime_c
  have hd_p : IsCoprime S.d (p : ℤ) := coprime_prime_of_smoothing S.tower_pos S.coprime_d
  ext m
  simp only [map_sum, coeff_heckeUp, map_smul, smul_eq_mul]
  cases m with
  | zero => simp [smoothedEisensteinTwo]
  | succ k =>
    have hpm_ne : p * (k + 1) ≠ 0 := Nat.mul_ne_zero S.prime_p.ne_zero (by omega)
    have hm_ne : k + 1 ≠ 0 := by omega
    unfold smoothedEisensteinTwo
    simp only [PowerSeries.coeff_mk, hpm_ne, hm_ne, ↓reduceIte, Finset.sum_neg_distrib, mul_neg,
      neg_inj]
    rw [Finset.sum_comm]
    have htrace_sum : ∀ u ∈ (p * (k + 1)).divisors,
        (∑ x ∈ Finset.range p, (u : R) *
            smoothedTraceTwo S.liftSucc ζ (b + (x : ℤ) * (towerModulus N p n : ℤ))
              (p * (k + 1) / u)) =
          if p ∣ (p * (k + 1) / u) then
            (p : R) * ((u : R) * smoothedTraceTwo S (ζ ^ (p : ℤ)) b ((p * (k + 1) / u) / p))
          else 0 := by
      intro u hu_mem
      clear hu_mem
      rw [← Finset.mul_sum]
      unfold smoothedTraceTwo
      simp only [SmoothingPair.liftSucc_c, SmoothingPair.liftSucc_d, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h_b1 : ∀ j : ℤ, (b + j * (towerModulus N p n : ℤ)) * ((p * (k + 1) / u : ℕ) : ℤ) =
          1 * (b + j * (towerModulus N p n : ℤ)) * ((p * (k + 1) / u : ℕ) : ℤ) := fun j ↦ by ring
      simp only [h_b1]
      rw [sum_bilateralTrace_step S.level_pos S.prime_p hζ isCoprime_one_left b]
      rw [sum_bilateralTrace_step S.level_pos S.prime_p hζ hc_p b]
      rw [sum_bilateralTrace_step S.level_pos S.prime_p hζ hd_p b]
      rw [sum_bilateralTrace_step S.level_pos S.prime_p hζ (hc_p.mul_left hd_p) b]
      split_ifs with hdvd
      · simp only [one_mul]
        ring
      · simp
    rw [Finset.sum_congr rfl htrace_sum, Finset.mul_sum]
    have hsub_div : (k + 1).divisors ⊆ (p * (k + 1)).divisors := fun u hu ↦
      Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors hu) p, hpm_ne⟩
    have hzero_div : ∀ u ∈ (p * (k + 1)).divisors, u ∉ (k + 1).divisors →
        (if p ∣ (p * (k + 1) / u) then
          (p : R) * ((u : R) * smoothedTraceTwo S (ζ ^ (p : ℤ)) b ((p * (k + 1) / u) / p))
        else 0) = 0 := by
      intro u hu_pm hu_not
      have hnot_p : ¬ (p ∣ (p * (k + 1) / u)) := by
        intro hp_div
        obtain ⟨q, hq⟩ := hp_div
        have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu_pm)
        rw [hq] at hmul
        exact hu_not (Nat.mem_divisors.mpr ⟨⟨q, by nlinarith [S.prime_p.pos]⟩, hm_ne⟩)
      simp [hnot_p]
    rw [← Finset.sum_subset hsub_div hzero_div]
    refine Finset.sum_congr rfl ?_
    intro u hu
    obtain ⟨q, hq⟩ := Nat.dvd_of_mem_divisors hu
    have hu_pos : 0 < u := Nat.pos_of_mem_divisors hu
    have hpm_eq : p * (k + 1) = (p * q) * u := by
      rw [hq]
      ring
    have hdiv1 : p * (k + 1) / u = p * q := by rw [hpm_eq, Nat.mul_div_left _ hu_pos]
    have hdiv2 : (k + 1) / u = q := by rw [hq, mul_comm u, Nat.mul_div_left _ hu_pos]
    rw [hdiv1, hdiv2]
    simp [Nat.mul_div_right q S.prime_p.pos]

/-- Normalized Hecke trace $\frac{1}{p} U_p$ over a field $K$. -/
noncomputable def modularTraceUp {K : Type*} [Field K] (p : ℕ)
    (F : PowerSeries K) : PowerSeries K :=
  (p : K)⁻¹ • heckeUp p F

/-- **Normalized Cyclotomic-Field $U_p$-Trace Compatibility** across $N p^{n + 1} \to N p^n$. -/
theorem modularTraceUp_sum_smoothedEisensteinTwo {N p n : ℕ} {K : Type*} [Field K] [CharZero K]
    (S : SmoothingPair N p n) {ζ : Kˣ}
    (hζ : IsPrimitiveRoot (↑ζ : K) (towerModulus N p (n + 1))) (b : ℤ) :
    (∑ j ∈ Finset.range p,
        modularTraceUp p
          (smoothedEisensteinTwo S.liftSucc ζ (b + (j : ℤ) * (towerModulus N p n : ℤ)))) =
      smoothedEisensteinTwo S (ζ ^ (p : ℤ)) b := by
  unfold modularTraceUp
  rw [← Finset.smul_sum, heckeUp_sum_smoothedEisensteinTwo S hζ b, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr S.prime_p.ne_zero), one_smul]

/-- Diamond operator $\langle u \rangle$ ($u \in (\mathbb{Z}/N p^n \mathbb{Z})^\times$) acting on
${}_{c, d} E^{(2)}_{0, b/(N p^n)}$. -/
noncomputable def diamondActTwo {N p n : ℕ} {R : Type*} [CommRing R] (S : SmoothingPair N p n)
    (ζ : Rˣ) (u : (ZMod (towerModulus N p n))ˣ) (b : ℤ) : PowerSeries R :=
  smoothedEisensteinTwo S ζ (((u : ZMod (towerModulus N p n)).val : ℤ) * b)

/-- Periodicity of `smoothedEisensteinTwo` modulo $N p^n$ when $\zeta^{N p^n} = 1$. -/
theorem smoothedEisensteinTwo_congr {N p n : ℕ} {R : Type*} [CommRing R]
    (S : SmoothingPair N p n) {ζ : Rˣ} (hζ : ζ ^ towerModulus N p n = 1) {b₁ b₂ : ℤ}
    (hb : b₁ ≡ b₂ [ZMOD (towerModulus N p n : ℤ)]) :
    smoothedEisensteinTwo S ζ b₁ = smoothedEisensteinTwo S ζ b₂ := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hb.symm
  have hb_eq : b₁ = b₂ + (towerModulus N p n : ℤ) * q := by linarith
  have hzpow_eq : ∀ a : ℤ, ∀ v : ℕ,
      bilateralTrace ζ (a * b₁ * (v : ℤ)) = bilateralTrace ζ (a * b₂ * (v : ℤ)) := by
    intro a v
    unfold bilateralTrace
    have hexp1 : a * b₁ * (v : ℤ) =
        a * b₂ * (v : ℤ) + ((towerModulus N p n : ℕ) : ℤ) * (a * q * (v : ℤ)) := by
      rw [hb_eq]
      ring
    have hneg_add : -(a * b₂ * (v : ℤ) + ((towerModulus N p n : ℕ) : ℤ) * (a * q * (v : ℤ))) =
        -(a * b₂ * (v : ℤ)) + ((towerModulus N p n : ℕ) : ℤ) * (-(a * q * (v : ℤ))) := by ring
    rw [hexp1, hneg_add, zpow_add, zpow_add, zpow_mul ζ ((towerModulus N p n : ℕ) : ℤ),
      zpow_mul ζ ((towerModulus N p n : ℕ) : ℤ), zpow_natCast ζ, hζ]
    simp
  ext m
  unfold smoothedEisensteinTwo
  simp only [PowerSeries.coeff_mk]
  split_ifs with hm0
  · rfl
  · congr 1
    refine Finset.sum_congr rfl ?_
    intro u hu_mem
    clear hu_mem
    unfold smoothedTraceTwo
    have h1 := hzpow_eq 1 (m / u)
    simp only [one_mul] at h1
    rw [h1, hzpow_eq S.c (m / u), hzpow_eq S.d (m / u), hzpow_eq (S.c * S.d) (m / u)]

/-- Associativity and identity laws for `diamondActTwo`. -/
theorem diamondActTwo_mul {N p n : ℕ} {R : Type*} [CommRing R] (S : SmoothingPair N p n)
    {ζ : Rˣ} (hζ : ζ ^ towerModulus N p n = 1)
    (u₁ u₂ : (ZMod (towerModulus N p n))ˣ) (b : ℤ) :
    diamondActTwo S ζ (u₁ * u₂) b =
      diamondActTwo S ζ u₁ (((u₂ : ZMod (towerModulus N p n)).val : ℤ) * b) ∧
      diamondActTwo S ζ 1 b = smoothedEisensteinTwo S ζ b := by
  have hM2 : 2 ≤ towerModulus N p n := two_le_towerModulus S.level_pos S.prime_p S.tower_pos
  refine ⟨?_, ?_⟩
  · unfold diamondActTwo
    apply smoothedEisensteinTwo_congr S hζ
    rw [Units.val_mul, ZMod.val_mul]
    have hmod : ((((u₁ : ZMod (towerModulus N p n)).val *
          (u₂ : ZMod (towerModulus N p n)).val) % towerModulus N p n : ℕ) : ℤ) ≡
        (((u₁ : ZMod (towerModulus N p n)).val : ℤ) *
          ((u₂ : ZMod (towerModulus N p n)).val : ℤ)) [ZMOD (towerModulus N p n : ℤ)] := by
      rw [← Nat.cast_mul]
      exact_mod_cast Nat.mod_modEq _ (towerModulus N p n)
    simpa [mul_assoc] using hmod.mul_right b
  · unfold diamondActTwo
    rw [Units.val_one, ZMod.val_one'' (by omega)]
    simp

private lemma ringHom_apply_zpow {R : Type*} [CommRing R] (ζ : Rˣ) (e : ℤ) (σ : R →+* R)
    (hσ_pos : σ (↑ζ : R) = (↑(ζ ^ e) : R))
    (hσ_neg : σ (↑ζ⁻¹ : R) = (↑((ζ ^ e)⁻¹) : R)) (t : ℤ) :
    σ (↑(ζ ^ t) : R) = (↑(ζ ^ (e * t)) : R) := by
  cases t with
  | ofNat m =>
    change σ (↑(ζ ^ (m : ℤ)) : R) = (↑(ζ ^ (e * (m : ℤ))) : R)
    rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow, hσ_pos, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast, ← zpow_mul]
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, map_pow, hσ_neg,
      ← Units.val_pow_eq_pow_val, inv_pow, ← zpow_negSucc, ← zpow_mul]

/-- **Galois-Diamond Equivariance** of ${}_{c, d} E^{(2)}_{0, b/(N p^n)}$. -/
theorem map_smoothedEisensteinTwo_eq_diamond {N p n : ℕ} {R : Type*} [CommRing R]
    (S : SmoothingPair N p n) (ζ : Rˣ) (u : (ZMod (towerModulus N p n))ˣ) (σ : R →+* R)
    (hσ_pos : σ (↑ζ : R) = (↑(ζ ^ ((u : ZMod (towerModulus N p n)).val : ℤ)) : R))
    (hσ_neg : σ (↑ζ⁻¹ : R) = (↑((ζ ^ ((u : ZMod (towerModulus N p n)).val : ℤ))⁻¹) : R))
    (b : ℤ) :
    PowerSeries.map σ (smoothedEisensteinTwo S ζ b) = diamondActTwo S ζ u b := by
  let e : ℤ := ((u : ZMod (towerModulus N p n)).val : ℤ)
  have hσ_bil : ∀ t : ℤ, σ (bilateralTrace ζ t) = bilateralTrace ζ (e * t) := by
    intro t
    unfold bilateralTrace
    rw [map_add, ringHom_apply_zpow ζ e σ hσ_pos hσ_neg t,
      ringHom_apply_zpow ζ e σ hσ_pos hσ_neg (-t), mul_neg]
  ext m
  rw [PowerSeries.coeff_map]
  unfold diamondActTwo smoothedEisensteinTwo
  simp only [PowerSeries.coeff_mk]
  split_ifs with hm0
  · simp
  · simp only [map_neg, map_sum, map_mul, map_natCast, neg_inj]
    refine Finset.sum_congr rfl ?_
    intro d₀ hd₀
    clear hd₀
    congr 1
    unfold smoothedTraceTwo
    simp only [map_add, map_sub, map_mul, map_intCast, hσ_bil]
    have hmul : ∀ α : ℤ, e * (α * b * ((m / d₀ : ℕ) : ℤ)) = α * (e * b) * ((m / d₀ : ℕ) : ℤ) :=
      fun α ↦ by ring
    have hb1 : e * (b * ((m / d₀ : ℕ) : ℤ)) = (e * b) * ((m / d₀ : ℕ) : ℤ) := by ring
    dsimp [e] at hmul hb1 ⊢
    rw [hb1, hmul S.c, hmul S.d, hmul (S.c * S.d)]

/-! ### Higher-weight smoothed Eisenstein series and cup-product polynomial moments -/

/-- Critical modular twist index $(k, r)$ with weight $k \ge 2$ and twist $1 \le r \le k - 1$. -/
structure CriticalMomentIndex where
  /-- Modular weight $k \ge 2$. -/
  weight : ℕ
  /-- Critical $L$-value twist integer $r$. -/
  twist : ℕ
  /-- Weight lower bound $k \ge 2$. -/
  two_le_weight : 2 ≤ weight
  /-- Critical range lower bound $1 \le r$. -/
  one_le_twist : 1 ≤ twist
  /-- Critical range upper bound $r + 1 \le k$ (equivalently $r \le k - 1$). -/
  twist_lt_weight : twist + 1 ≤ weight

/-- Symmetric-power binomial moment weight $\binom{k - 2}{r - 1}$. -/
def CriticalMomentIndex.binomWeight (I : CriticalMomentIndex) : ℕ :=
  (I.weight - 2).choose (I.twist - 1)

/-- Strict positivity $\binom{k - 2}{r - 1} > 0$ for every `CriticalMomentIndex`. -/
theorem CriticalMomentIndex.binomWeight_pos (I : CriticalMomentIndex) : 0 < I.binomWeight := by
  apply Nat.choose_pos
  have h1 := I.one_le_twist
  have h2 := I.twist_lt_weight
  omega

/-- Parity-signed bilateral trace $\zeta^t + (-1)^k \zeta^{-t}$ of weight $k$. -/
def bilateralSignedTrace {R : Type*} [CommRing R] (k : ℕ) (ζ : Rˣ) (t : ℤ) : R :=
  (↑(ζ ^ t) : R) + (-1 : R) ^ k * (↑(ζ ^ (-t)) : R)

/-- Higher-weight $(c, d)$-smoothed signed cyclotomic kernel for weight $k \ge 2$. -/
def smoothedSignedTrace {N p n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : SmoothingPair N p n) (k : ℕ) (ζ : Rˣ) (a b : ℤ) (u v : ℕ) : R :=
  let cFactor : ℚ := (S.c : ℚ) ^ (2 - (k : ℤ))
  let dFactor : ℚ := (S.d : ℚ) ^ (2 - (k : ℤ))
  let t : ℤ := a * (u : ℤ) + b * (v : ℤ)
  algebraMap ℚ R ((S.c : ℚ) ^ 2 * (S.d : ℚ) ^ 2) * bilateralSignedTrace k ζ t -
    algebraMap ℚ R (cFactor * (S.d : ℚ) ^ 2) * bilateralSignedTrace k ζ (S.c * t) -
    algebraMap ℚ R ((S.c : ℚ) ^ 2 * dFactor) * bilateralSignedTrace k ζ (S.d * t) +
    algebraMap ℚ R (cFactor * dFactor) * bilateralSignedTrace k ζ (S.c * S.d * t)

/-- Higher-weight $(c, d)$-smoothed holomorphic Eisenstein $q$-expansion
${}_{c, d} F^{(k)}_{a/(N p^n), b/(N p^n)} \in R[[q]]$ for $k \ge 2$. -/
noncomputable def smoothedEisensteinHigher {N p n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : SmoothingPair N p n) (k : ℕ) (ζ : Rˣ) (a b : ℤ) : PowerSeries R :=
  PowerSeries.mk fun m ↦
    if m = 0 then
      if (towerModulus N p n : ℤ) ∣ a then
        algebraMap ℚ R
          (-(bernoulli k / (k : ℚ)) *
            (((S.c : ℚ) ^ 2 - (S.c : ℚ) ^ (2 - (k : ℤ))) *
              ((S.d : ℚ) ^ 2 - (S.d : ℚ) ^ (2 - (k : ℤ)))))
      else 0
    else
      ∑ u ∈ m.divisors, (u : R) ^ (k - 1) * smoothedSignedTrace S k ζ a b u (m / u)

/-- Exact specialization ${}_{c, d} F^{(2)}_{0, b/(N p^n)} = -{}_{c, d} E^{(2)}_{0, b/(N p^n)}$ at
every Fourier index $m \ge 0$. -/
theorem smoothedEisensteinHigher_two_zero {N p n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : SmoothingPair N p n) (ζ : Rˣ) (b : ℤ) :
    smoothedEisensteinHigher S 2 ζ 0 b = -smoothedEisensteinTwo S ζ b := by
  ext m
  unfold smoothedEisensteinHigher smoothedEisensteinTwo
  rw [map_neg, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hm0 : m = 0
  · subst hm0
    simp only [↓reduceIte, dvd_zero, bernoulli_two]
    have hshiftQ : (S.valuationShift : ℚ) = ((S.c : ℚ) ^ 2 - 1) / 12 * ((S.d : ℚ) ^ 2 - 1) := by
      have h12 :
          (12 : ℚ) * (S.valuationShift : ℚ) = ((S.c : ℚ) ^ 2 - 1) * ((S.d : ℚ) ^ 2 - 1) := by
        exact_mod_cast S.twelve_mul_valuationShift
      linarith
    have hvalR : (S.valuationShift : R) = algebraMap ℚ R (S.valuationShift : ℚ) := by simp
    rw [hvalR, hshiftQ, ← map_neg]
    congr 1
    norm_num
    ring
  · simp only [hm0, ↓reduceIte, neg_neg]
    refine Finset.sum_congr rfl ?_
    intro u hu_mem
    clear hu_mem
    rw [pow_one]
    congr 1
    unfold smoothedSignedTrace smoothedTraceTwo bilateralSignedTrace bilateralTrace
    dsimp only
    norm_num
    simp only [← mul_assoc]

/-- **Galois-Diamond Equivariance** of higher-weight Eisenstein series
${}_{c, d} F^{(k)}_{a/(N p^n), b/(N p^n)}$ under $\mathbb{Q}$-algebra endomorphisms. -/
theorem map_smoothedEisensteinHigher_eq_diamond {N p n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (S : SmoothingPair N p n) (k : ℕ) (ζ : Rˣ) (u : (ZMod (towerModulus N p n))ˣ)
    (σ : R →ₐ[ℚ] R)
    (hσ_pos : σ (↑ζ : R) = (↑(ζ ^ ((u : ZMod (towerModulus N p n)).val : ℤ)) : R))
    (hσ_neg : σ (↑ζ⁻¹ : R) = (↑((ζ ^ ((u : ZMod (towerModulus N p n)).val : ℤ))⁻¹) : R))
    (a b : ℤ) :
    PowerSeries.map σ.toRingHom (smoothedEisensteinHigher S k ζ a b) =
      smoothedEisensteinHigher S k ζ
        (((u : ZMod (towerModulus N p n)).val : ℤ) * a)
        (((u : ZMod (towerModulus N p n)).val : ℤ) * b) := by
  let e : ℤ := ((u : ZMod (towerModulus N p n)).val : ℤ)
  have he_cop : IsCoprime e (towerModulus N p n : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime u)
  have hdvd_iff : (towerModulus N p n : ℤ) ∣ a ↔ (towerModulus N p n : ℤ) ∣ e * a :=
    ⟨fun h ↦ dvd_mul_of_dvd_right h e, fun h ↦ he_cop.symm.dvd_of_dvd_mul_left h⟩
  have hσ_sgn : ∀ t : ℤ, σ (bilateralSignedTrace k ζ t) = bilateralSignedTrace k ζ (e * t) := by
    intro t
    unfold bilateralSignedTrace
    have hpos := ringHom_apply_zpow ζ e σ.toRingHom hσ_pos hσ_neg t
    have hneg := ringHom_apply_zpow ζ e σ.toRingHom hσ_pos hσ_neg (-t)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hpos hneg
    rw [map_add, map_mul, map_pow, map_neg, map_one, hpos, hneg, mul_neg]
  ext m
  rw [PowerSeries.coeff_map]
  unfold smoothedEisensteinHigher
  simp only [PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  split_ifs with hm0 hdvd1 hdvd2 hdvd2
  · simp [AlgHom.commutes]
  · exact False.elim (hdvd2 (hdvd_iff.mp hdvd1))
  · exact False.elim (hdvd1 (hdvd_iff.mpr hdvd2))
  · simp
  · simp only [map_sum, map_mul, map_pow, map_natCast]
    refine Finset.sum_congr rfl ?_
    intro d₀ hd₀
    clear hd₀
    congr 1
    unfold smoothedSignedTrace
    dsimp only
    simp only [map_add, map_sub, map_mul, AlgHom.commutes, hσ_sgn]
    have ht1 : e * (a * (d₀ : ℤ) + b * ((m / d₀ : ℕ) : ℤ)) =
        (e * a) * (d₀ : ℤ) + (e * b) * ((m / d₀ : ℕ) : ℤ) := by ring
    have ht2 : ∀ α : ℤ, e * (α * (a * (d₀ : ℤ) + b * ((m / d₀ : ℕ) : ℤ))) =
        α * ((e * a) * (d₀ : ℤ) + (e * b) * ((m / d₀ : ℕ) : ℤ)) := fun α ↦ by ring
    dsimp [e] at ht1 ht2 ⊢
    rw [ht1, ht2 S.c, ht2 S.d, ht2 (S.c * S.d)]

/-- Kato-Kings cup-product symmetric polynomial moment pairing weight-$2$ ${}_{c, d} E^{(2)}$
against a weight-$(k - 2)$ Eisenstein series $G$ at critical twist $1 \le r \le k - 1$. -/
noncomputable def cupProductMoment {N p n : ℕ} {R : Type*} [CommRing R]
    (S : SmoothingPair N p n) (I : CriticalMomentIndex) (ζ : Rˣ) (b : ℤ)
    (G : PowerSeries R) : PowerSeries R :=
  (I.binomWeight : R) • (qDeriv^[I.twist - 1] (smoothedEisensteinTwo S ζ b) * G)

/-- **Galois-Diamond Equivariance of Cup-Product Polynomial Moments** ($1 \le r \le k - 1$). -/
theorem map_cupProductMoment_eq_diamond {N p n : ℕ} {R : Type*} [CommRing R]
    (S : SmoothingPair N p n) (I : CriticalMomentIndex) (ζ : Rˣ)
    (u : (ZMod (towerModulus N p n))ˣ) (σ : R →+* R)
    (hσ_pos : σ (↑ζ : R) = (↑(ζ ^ ((u : ZMod (towerModulus N p n)).val : ℤ)) : R))
    (hσ_neg : σ (↑ζ⁻¹ : R) = (↑((ζ ^ ((u : ZMod (towerModulus N p n)).val : ℤ))⁻¹) : R))
    (b : ℤ) (G : PowerSeries R) :
    PowerSeries.map σ (cupProductMoment S I ζ b G) =
      cupProductMoment S I ζ (((u : ZMod (towerModulus N p n)).val : ℤ) * b)
        (PowerSeries.map σ G) := by
  unfold cupProductMoment
  have hmap_smul : ∀ (r : ℕ) (X : PowerSeries R),
      PowerSeries.map σ ((r : R) • X) = (r : R) • PowerSeries.map σ X := by
    intro r X
    ext m
    simp
  rw [hmap_smul, map_mul, ← iterate_qDeriv_map σ (I.twist - 1)]
  rw [map_smoothedEisensteinTwo_eq_diamond S ζ u σ hσ_pos hσ_neg b]
  rfl

/-- **$p$-Power Norm-Tower Compatibility of Kato-Kings Cup-Product Moments** for all $n \ge 1$ and
critical twists $1 \le r \le k - 1$. -/
theorem heckeUp_sum_cupProductMoment {N p n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (S : SmoothingPair N p n) (I : CriticalMomentIndex) {ζ : Rˣ}
    (hζ : IsPrimitiveRoot (↑ζ : R) (towerModulus N p (n + 1))) (b : ℤ) (G : PowerSeries R) :
    (∑ j ∈ Finset.range p,
        heckeUp p
          (cupProductMoment S.liftSucc I ζ (b + (j : ℤ) * (towerModulus N p n : ℤ))
            (frobeniusVp p G))) =
      (p : R) ^ I.twist • cupProductMoment S I (ζ ^ (p : ℤ)) b G := by
  have hp1 : 1 ≤ p := S.prime_p.one_lt.le
  have hsmul : ∀ (r : R) (X : PowerSeries R), heckeUp p (r • X) = r • heckeUp p X := by
    intro r X
    ext m
    simp [coeff_heckeUp]
  have hterm : ∀ j ∈ Finset.range p,
      heckeUp p
          (cupProductMoment S.liftSucc I ζ (b + (j : ℤ) * (towerModulus N p n : ℤ))
            (frobeniusVp p G)) =
        (I.binomWeight : R) •
          ((p : R) ^ (I.twist - 1) •
            (qDeriv^[I.twist - 1]
              (heckeUp p
                (smoothedEisensteinTwo S.liftSucc ζ
                  (b + (j : ℤ) * (towerModulus N p n : ℤ)))) * G)) := by
    intro j hj_mem
    clear hj_mem
    unfold cupProductMoment
    rw [hsmul, heckeUp_mul_frobeniusVp hp1, heckeUp_iterate_qDeriv, smul_mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.sum_mul]
  have hiter_sum :
      (∑ x ∈ Finset.range p,
          qDeriv^[I.twist - 1]
            (heckeUp p
              (smoothedEisensteinTwo S.liftSucc ζ (b + (x : ℤ) * (towerModulus N p n : ℤ))))) =
        qDeriv^[I.twist - 1]
          (∑ x ∈ Finset.range p,
            heckeUp p
              (smoothedEisensteinTwo S.liftSucc ζ (b + (x : ℤ) * (towerModulus N p n : ℤ)))) := by
    ext m
    simp [coeff_iterate_qDeriv, Finset.mul_sum]
  have hiter_smul :
      qDeriv^[I.twist - 1] ((p : R) • smoothedEisensteinTwo S (ζ ^ (p : ℤ)) b) =
        (p : R) • qDeriv^[I.twist - 1] (smoothedEisensteinTwo S (ζ ^ (p : ℤ)) b) := by
    ext m
    simp [coeff_iterate_qDeriv, mul_left_comm]
  have hpow : (p : R) ^ (I.twist - 1) * (p : R) = (p : R) ^ I.twist := by
    rw [← pow_succ]
    congr 1
    have hr1 := I.one_le_twist
    omega
  rw [hiter_sum, heckeUp_sum_smoothedEisensteinTwo S hζ b, hiter_smul, smul_mul_assoc]
  rw [smul_smul ((p : R) ^ (I.twist - 1)) (p : R), hpow]
  unfold cupProductMoment
  rw [smul_comm]

/-! ### Concrete `0`-axiom moment producers and $q$-series sharpness counterexamples -/

/-- First concrete `0`-axiom `CriticalMomentIndex` at weight $k = 2$, critical twist $r = 1$. -/
def criticalMomentWtTwo : CriticalMomentIndex := ⟨2, 1, le_rfl, le_rfl, le_rfl⟩

/-- Second concrete `0`-axiom `CriticalMomentIndex` at weight $k = 4$, critical twist $r = 2$. -/
def criticalMomentWtFourTwistTwo : CriticalMomentIndex :=
  ⟨4, 2, by decide, by decide, by decide⟩

/-- Third concrete `0`-axiom `CriticalMomentIndex` at weight $k = 4$, critical twist $r = 3$. -/
def criticalMomentWtFourTwistThree : CriticalMomentIndex :=
  ⟨4, 3, by decide, by decide, by decide⟩

/-- Exact `0`-axiom evaluation of symmetric-power binomial moment weights at $(k = 2, r = 1)$,
$(k = 4, r = 2)$, and $(k = 4, r = 3)$ paired with $(N = 1, p = 5, n = 1, 2)$ and
$(N = 3, p = 7, n = 2)$. -/
theorem concrete_criticalMoment_evaluations :
    criticalMomentWtTwo.binomWeight = 1 ∧
      criticalMomentWtFourTwistTwo.binomWeight = 2 ∧
      criticalMomentWtFourTwistThree.binomWeight = 1 ∧
      (criticalMomentWtTwo.binomWeight : ℤ) * smoothingPairFiveTwo.valuationShift = 480 ∧
      (criticalMomentWtFourTwistTwo.binomWeight : ℤ) *
          smoothingPairThreeSevenTwo.valuationShift = 672 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Sharpness Counterexample 1 ($q$-valuation non-vanishing)**: unlike `qLogDerivUnit` on pure
unit series, `qLogDifferential` on any smoothed Siegel unit over $\mathbb{Q}$ has strictly positive
constant term (`480` at `smoothingPairFiveOne` and `336` at `smoothingPairThreeSevenTwo`). -/
theorem sharpness_qLogDifferential_constantCoeff_ne_zero (ζ : ℚˣ) (b : ℤ) :
    PowerSeries.constantCoeff
        (qLogDifferential smoothingPairFiveOne.valuationShift
          (smoothedSiegelUnitSeries smoothingPairFiveOne ζ b)) = 480 ∧
      PowerSeries.constantCoeff
        (qLogDifferential smoothingPairThreeSevenTwo.valuationShift
          (smoothedSiegelUnitSeries smoothingPairThreeSevenTwo ζ b)) = 336 ∧
      PowerSeries.constantCoeff
        (qLogDifferential smoothingPairFiveOne.valuationShift
          (smoothedSiegelUnitSeries smoothingPairFiveOne ζ b)) ≠ 0 := by
  rw [constantCoeff_qLogDifferential, constantCoeff_qLogDifferential]
  have h1 : smoothingPairFiveOne.valuationShift = 480 := rfl
  have h2 : smoothingPairThreeSevenTwo.valuationShift = 336 := rfl
  rw [h1, h2]
  norm_num

/-- **Sharpness Counterexample 2 (necessity of $p^s$ in Hecke-$q$-derivation commutation)**: for
every prime $p$, $U_p(q \frac{d}{dq} q^p)$ and $q \frac{d}{dq}(U_p q^p)$ differ at index $m = 1$
over $\mathbb{Q}$ ($p \neq 1$), so the factor $p^s$ in `heckeUp_iterate_qDeriv` cannot be
dropped. -/
theorem sharpness_heckeUp_qDeriv_scaling {p : ℕ} (hp : Nat.Prime p) :
    heckeUp p (qDeriv ((PowerSeries.X : PowerSeries ℚ) ^ p)) ≠
      qDeriv (heckeUp p ((PowerSeries.X : PowerSeries ℚ) ^ p)) := by
  intro hEq
  have hcoeff := congrArg (PowerSeries.coeff 1) hEq
  rw [coeff_heckeUp, coeff_qDeriv, coeff_qDeriv, coeff_heckeUp, mul_one] at hcoeff
  rw [PowerSeries.coeff_X_pow_self] at hcoeff
  push_cast at hcoeff
  have hp_ne : (p : ℚ) ≠ 1 := by exact_mod_cast hp.ne_one
  exact hp_ne (by linarith)

end NumberTheory.SiegelLogDifferential
