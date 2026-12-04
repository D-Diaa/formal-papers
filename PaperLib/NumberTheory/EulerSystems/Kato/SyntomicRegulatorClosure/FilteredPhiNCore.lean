/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularTowerPushforward
public import PaperLib.NumberTheory.EulerSystems.Kato.RankinSelbergNonvanishing
public import PaperLib.NumberTheory.ModularForms.BeilinsonZeta.RankinUnfolding
public import PaperLib.NumberTheory.PadicHodge.SyntomicModularDifferential
public import TauCeti.NumberTheory.ModularForms.Newforms.Twist

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Filtered $(\varphi, N)$-Modules, Critical Syntomic Smoothing, and Steinberg Monodromy

Textbook linear-algebraic and syntomic-cohomology core for modular eigenform filtered
$(\varphi, N)$-modules across good and bad primes:
1. Kato's admissible $(c, d)$-smoothing integers and characteristic-zero non-vanishing of the
   smoothing factor $\eta_{c, d}(j, k) = (c^2 - c^{2 - j})(d^2 - d^{2 - (k - j)})$.
2. Critical-twist $(c, d)$-smoothing operators on syntomic cohomology and Hodge filtrations,
   diamond-equivariant Hodge functionals, and canonical good-prime companion modules.
3. Filtered $(\varphi, N)$-modules, Steinberg monodromy operators ($N \circ \varphi =
   p\,\varphi \circ N$), $\ker N$ log-syntomic mapping-cone determinants, and supercuspidal
   $D_{\mathrm{st}} = 0$ modules (`\label{sec:esk-src-fpnc}`).
-/

public section
noncomputable section

open Complex CongruenceSubgroup HeckeRing.GL2 IsDedekindDomain Matrix Matrix.GeneralLinearGroup
open ModularForm NumberField Submodule TauCeti UpperHalfPlane
open NumberTheory.SyntomicLogKernel NumberTheory.SyntomicModularDifferential
open PaperLib.NumberTheory.EulerSystems.Kato
open PaperLib.NumberTheory.EulerSystems.Kato.ModularTowerPushforward hiding canonicalSmoothingInt
open scoped Matrix MatrixGroups ModularForm NumberField

namespace PaperLib.NumberTheory.EulerSystems.Kato.SyntomicRegulatorClosure.FilteredPhiNCore

local notation "EKf[" f ", " 𝔭 "]" => HeightOneSpectrum.adicCompletion (CoefficientField f) 𝔭
local notation "ιKf[" f ", " 𝔭 "]" =>
  algebraMap (CoefficientField f) (HeightOneSpectrum.adicCompletion (CoefficientField f) 𝔭)

/-! ### 1. Admissible Smoothing Integers and Kato Smoothing Factors -/

section CanonicalSmoothingAndFactors

/-- Canonical primary admissible Kato smoothing integer $c = 1 + 6 p N$, satisfying
$\gcd(c, 6 p N) = 1$, $c \equiv 1 \pmod N$, and $c \ge 7$ whenever $N \ge 1$ and $p$ is prime. -/
@[expose] def canonicalSmoothingInt (N p : ℕ) : ℕ :=
  1 + 6 * p * N

/-- Canonical secondary admissible Kato smoothing integer $d = 1 + 12 p N$, distinct from
`canonicalSmoothingInt N p` and satisfying $\gcd(d, 6 p N) = 1$, $d \equiv 1 \pmod N$, and
$d \ge 13$ whenever $N \ge 1$ and $p$ is prime. -/
@[expose] def canonicalSecondSmoothingInt (N p : ℕ) : ℕ :=
  1 + 12 * p * N

private theorem coprime_one_add_mul_right (a b : ℕ) : Nat.Coprime (1 + a * b) b := by
  simpa only [mul_comm a b] using (Nat.coprime_add_mul_left_left 1 b a).mpr (Nat.coprime_one_left b)

/-- **Unconditional Admissibility of the Canonical Smoothing Pair**: for every $N \ge 1$ and prime
$p$, the pair `(canonicalSmoothingInt N p, canonicalSecondSmoothingInt N p)` is distinct, satisfies
$2 \le c < d$, $\gcd(c, 6 p N) = \gcd(d, 6 p N) = 1$, $c \equiv d \equiv 1 \pmod N$, and both
`IsAdmissibleSmoothing N p c d` and `IsAdmissibleSmoothing N p c c`. -/
theorem canonicalSmoothingInt_admissible {N p : ℕ} (hN : 1 ≤ N) (hp : p.Prime) :
    let c := canonicalSmoothingInt N p
    let d := canonicalSecondSmoothingInt N p
    2 ≤ c ∧ 2 ≤ d ∧ c < d ∧
      Nat.Coprime c (6 * p * N) ∧ Nat.Coprime d (6 * p * N) ∧
      c ≡ 1 [MOD N] ∧ d ≡ 1 [MOD N] ∧
      IsAdmissibleSmoothing N p c d ∧ IsAdmissibleSmoothing N p c c := by
  intro c d
  have hp2 : 2 ≤ p := hp.two_le
  have hc2 : 2 ≤ c := by dsimp only [c, canonicalSmoothingInt]; nlinarith
  have hd2 : 2 ≤ d := by dsimp only [d, canonicalSecondSmoothingInt]; nlinarith
  have hcd_lt : c < d := by
    dsimp only [c, d, canonicalSmoothingInt, canonicalSecondSmoothingInt]; nlinarith
  have hc_cop : Nat.Coprime c (6 * p * N) := by
    change Nat.Coprime (1 + 6 * p * N) (6 * p * N)
    simpa only [one_mul] using coprime_one_add_mul_right 1 (6 * p * N)
  have hd_cop : Nat.Coprime d (6 * p * N) := by
    change Nat.Coprime (1 + 12 * p * N) (6 * p * N)
    simpa only [show 2 * (6 * p * N) = 12 * p * N by ring] using
      coprime_one_add_mul_right 2 (6 * p * N)
  have hc_cop' : Nat.Coprime c (6 * N * p) := by rwa [show 6 * p * N = 6 * N * p by ring] at hc_cop
  have hd_cop' : Nat.Coprime d (6 * N * p) := by rwa [show 6 * p * N = 6 * N * p by ring] at hd_cop
  have hc_mod : c ≡ 1 [MOD N] := by
    rw [Nat.ModEq]; change (1 + (6 * p) * N) % N = 1 % N; rw [Nat.add_mul_mod_self_right]
  have hd_mod : d ≡ 1 [MOD N] := by
    rw [Nat.ModEq]; change (1 + (12 * p) * N) % N = 1 % N; rw [Nat.add_mul_mod_self_right]
  exact ⟨hc2, hd2, hcd_lt, hc_cop, hd_cop, hc_mod, hd_mod,
    ⟨by omega, by omega, hc_cop', hd_cop'⟩, ⟨by omega, by omega, hc_cop', hc_cop'⟩⟩

/-- Character-twisted algebraic Kato $(c, d)$-smoothing factor
$\eta_{c, d}(\varepsilon_1, \varepsilon_2; j, k) =
(c^2 - c^{2 - j} \varepsilon_1)(d^2 - d^{2 - (k - j)} \varepsilon_2)$
for weight-$k$ Rankin–Selberg Eisenstein products of weights $j$ and $k - j$ (Kato, *Astérisque*
**295**, §§3.8, 5.2, 8.12). -/
@[expose] def katoSmoothingFactorTwisted (K : Type*) [Field K] (c d j k : ℕ)
    (ε₁ ε₂ : K) : K :=
  ((c : K) ^ (2 : ℤ) - (c : K) ^ (2 - (j : ℤ)) * ε₁) *
    ((d : K) ^ (2 : ℤ) - (d : K) ^ (2 - ((k : ℤ) - (j : ℤ))) * ε₂)

/-- Untwisted algebraic Kato $(c, d)$-smoothing factor
$\eta_{c, d}(j, k) = (c^2 - c^{2 - j})(d^2 - d^{2 - (k - j)})$ over any field $K$. -/
@[expose] def katoSmoothingFactor (K : Type*) [Field K] (c d j k : ℕ) : K :=
  katoSmoothingFactorTwisted K c d j k 1 1

/-- Algebraic Kato smoothing factor in the Hecke coefficient field `CoefficientField f`. -/
@[expose] def katoSmoothingFactorAlg {N : ℕ} [NeZero N] {k : ℕ}
    (f : Newform N (k : ℤ)) (c d j : ℕ) : CoefficientField f :=
  katoSmoothingFactor (CoefficientField f) c d j k


/-- Functoriality of `katoSmoothingFactor` under arbitrary field homomorphisms $\varphi : K \to L$.
-/
theorem map_katoSmoothingFactor {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (c d j k : ℕ) :
    φ (katoSmoothingFactor K c d j k) = katoSmoothingFactor L c d j k := by
  unfold katoSmoothingFactor katoSmoothingFactorTwisted
  simp only [map_mul, map_sub, map_zpow₀, map_natCast, mul_one]

/-- Functional-equation symmetry $\eta_{c, d}(j, k) = \eta_{d, c}(k - j, k)$ for $j \le k$. -/
theorem katoSmoothingFactor_swap (K : Type*) [Field K] (c d j k : ℕ) (hjk : j ≤ k) :
    katoSmoothingFactor K c d j k = katoSmoothingFactor K d c (k - j) k := by
  unfold katoSmoothingFactor katoSmoothingFactorTwisted
  rw [Int.ofNat_sub hjk, sub_sub_cancel, mul_comm]

/-- Weight-$2$ and weight-$4$ closed-form evaluations of `katoSmoothingFactor`:
$\eta_{c, d}(1, 2) = (c^2 - c)(d^2 - d)$ and $\eta_{c, d}(2, 4) = (c^2 - 1)(d^2 - 1)$. -/
theorem katoSmoothingFactor_weight2_weight4 (K : Type*) [Field K] (c d : ℕ) :
    katoSmoothingFactor K c d 1 2 = ((c : K) ^ 2 - (c : K)) * ((d : K) ^ 2 - (d : K)) ∧
      katoSmoothingFactor K c d 2 4 = ((c : K) ^ 2 - 1) * ((d : K) ^ 2 - 1) := by
  unfold katoSmoothingFactor katoSmoothingFactorTwisted
  exact ⟨by norm_num, by norm_num⟩

/-- Trivial left smoothing integer $c = 1$ annihilates `katoSmoothingFactor`. -/
@[simp] theorem katoSmoothingFactor_one_left (K : Type*) [Field K] (d j k : ℕ) :
    katoSmoothingFactor K 1 d j k = 0 := by
  unfold katoSmoothingFactor katoSmoothingFactorTwisted
  simp [_root_.one_zpow]

/-- Trivial right smoothing integer $d = 1$ annihilates `katoSmoothingFactor`. -/
@[simp] theorem katoSmoothingFactor_one_right (K : Type*) [Field K] (c j k : ℕ) :
    katoSmoothingFactor K c 1 j k = 0 := by
  unfold katoSmoothingFactor katoSmoothingFactorTwisted
  simp [_root_.one_zpow]

/-- Lower non-critical boundary $j = 0$ annihilates `katoSmoothingFactor`. -/
@[simp] theorem katoSmoothingFactor_zero_j (K : Type*) [Field K] (c d k : ℕ) :
    katoSmoothingFactor K c d 0 k = 0 := by
  unfold katoSmoothingFactor katoSmoothingFactorTwisted
  simp

/-- Upper non-critical boundary $j = k$ annihilates `katoSmoothingFactor`. -/
@[simp] theorem katoSmoothingFactor_eq_k_j (K : Type*) [Field K] (c d k : ℕ) :
    katoSmoothingFactor K c d k k = 0 := by
  unfold katoSmoothingFactor katoSmoothingFactorTwisted
  simp

/-- **Strict Positivity of Kato's Smoothing Factor in $\mathbb{Q}$**: for all $c, d \ge 2$ and
critical $1 \le j \le k - 1$, $\eta_{c, d}(j, k) > 0$ in $\mathbb{Q}$. -/
theorem katoSmoothingFactor_pos_rat {c d k j : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) :
    0 < katoSmoothingFactor ℚ c d j k := by
  unfold katoSmoothingFactor katoSmoothingFactorTwisted
  simp only [mul_one]
  have hc1 : (1 : ℚ) < (c : ℚ) := by exact_mod_cast (by omega : 1 < c)
  have hd1 : (1 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 1 < d)
  exact mul_pos
    (sub_pos.mpr (zpow_lt_zpow_right₀ hc1 (by omega : 2 - (j : ℤ) < 2)))
    (sub_pos.mpr (zpow_lt_zpow_right₀ hd1 (by omega : 2 - ((k : ℤ) - (j : ℤ)) < 2)))

/-- **Universal Characteristic-Zero Non-Vanishing of `katoSmoothingFactor`**: for every
characteristic-zero field $K$, $c, d \ge 2$, and $1 \le j \le k - 1$, $\eta_{c, d}(j, k) \ne 0$
in $K$. -/
theorem katoSmoothingFactor_ne_zero_of_charZero (K : Type*) [Field K] [CharZero K]
    {c d k j : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) :
    katoSmoothingFactor K c d j k ≠ 0 := by
  rw [← map_katoSmoothingFactor (algebraMap ℚ K)]
  exact (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr
    (katoSmoothingFactor_pos_rat hc hd hj_lo hj_hi).ne'

/-- Algebraic $(c, d)$-smoothed local Rankin–Selberg period ratio
$\eta_{c, d}(j, k) \cdot E_p(f, j) \cdot l_{\mathrm{alg}} \in K_f$. -/
@[expose] def smoothedRankinPeriodAlg {N : ℕ} [NeZero N] {k : ℕ}
    (f : Newform N (k : ℤ)) (hk : 2 ≤ k) (p c d j : ℕ) (l_alg : CoefficientField f) :
    CoefficientField f :=
  katoSmoothingFactorAlg f c d j * localPushforwardFactorAlg f hk p j * l_alg

/-- Vanishing of `smoothedRankinPeriodAlg` when the algebraic critical $L$-ratio vanishes. -/
@[simp] theorem smoothedRankinPeriodAlg_zero {N : ℕ} [NeZero N] {k : ℕ}
    (f : Newform N (k : ℤ)) (hk : 2 ≤ k) (p c d j : ℕ) :
    smoothedRankinPeriodAlg f hk p c d j 0 = 0 := by
  rw [smoothedRankinPeriodAlg, mul_zero]

end CanonicalSmoothingAndFactors

/-! ### 2. Critical-Twist Syntomic Smoothing Operators and Hodge Functionals -/

local notation "sm2[" E "; " c ", " d ", " k ", " j "; " T ", " S "]" =>
  LinearMap.comp (((c : E) ^ (2 : ℤ)) • LinearMap.id - ((c : E) ^ (2 - (j : ℤ))) • T)
    (((d : E) ^ (2 : ℤ)) • LinearMap.id - ((d : E) ^ (2 - ((k : ℤ) - (j : ℤ)))) • S)
section KatoCriticalSmoothing
variable {E D₁ D₂ W : Type*} [Field E] [AddCommGroup D₁] [Module E D₁]
  [AddCommGroup D₂] [Module E D₂] [AddCommGroup W] [Module E W]
/-- **Kato's Critical-Twist $(c, d)$-Smoothing Operator**
$(c^2 - c^{2 - j} \langle c \rangle_n)(d^2 - d^{2 - (k - j)} \langle d \rangle_n)$ on towers. -/
@[expose] def katoCriticalSmoothingTower (N p n k j c d : ℕ)
    (hcd : IsAdmissibleSmoothing N p c d) : TowerSpace D₂ N p n →ₗ[E] TowerSpace D₂ N p n :=
  sm2[E; c, d, k, j; diamondTower (E := E) N p n (smoothingUnit n hcd.2.2.1),
    diamondTower (E := E) N p n (smoothingUnit n hcd.2.2.2)]
section WithModuleParams
variable {p k : ℕ}
/-- **Kato's Exact Critical-Twist $(c, d)$-Smoothing Operator** on $\mathrm{Fil}^i D_{2, n}$. -/
@[expose] def katoCriticalSmoothingFil (M : FilteredFrobeniusModule E D₂ p k) (N n j c d : ℕ)
    (hcd : IsAdmissibleSmoothing N p c d) (i : ℤ) : TowerFil M N n i →ₗ[E] TowerFil M N n i :=
  sm2[E; c, d, k, j; diamondTowerFil M N n i (smoothingUnit n hcd.2.2.1),
    diamondTowerFil M N n i (smoothingUnit n hcd.2.2.2)]
/-- **Kato's Critical-Twist $(c, d)$-Smoothing Operator** on $H^1_{\mathrm{syn}}(D_{2, n}, s)$. -/
@[expose] def katoCriticalSmoothingSyntomic (M : FilteredFrobeniusModule E D₂ p k)
    (N n s j c d : ℕ) (hcd : IsAdmissibleSmoothing N p c d) :
    SyntomicCohomology M N n s →ₗ[E] SyntomicCohomology M N n s :=
  sm2[E; c, d, k, j; diamondSyntomic M N n s (smoothingUnit n hcd.2.2.1),
    diamondSyntomic M N n s (smoothingUnit n hcd.2.2.2)]
/-- **Tame-Level Trace Hodge Functional** $\sum_a \omega_0(\xi(a))$ over `DiamondUnits N p n`. -/
@[expose] def tameTraceHodgeFunctional (M₂ : FilteredFrobeniusModule E D₂ p k) (N n : ℕ) [NeZero N]
    [NeZero p] (ω₀ : D₂ →ₗ[E] E) : TowerFil M₂ N n 1 →ₗ[E] E where
  toFun ξ := ∑ a : DiamondUnits N p n, ω₀ (ξ.1 a)
  map_add' _ _ := by simp [map_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [map_smul, Finset.mul_sum]
/-- `tameTraceHodgeFunctional` is invariant under every diamond operator $\langle a \rangle_n$. -/
theorem tameTraceHodgeFunctional_diamond (M₂ : FilteredFrobeniusModule E D₂ p k) (N n : ℕ)
    [NeZero N] [NeZero p] (ω₀ : D₂ →ₗ[E] E) (a : DiamondUnits N p n) (ξ : TowerFil M₂ N n 1) :
    tameTraceHodgeFunctional M₂ N n ω₀ (diamondTowerFil M₂ N n 1 a ξ) =
      tameTraceHodgeFunctional M₂ N n ω₀ ξ :=
  Equiv.sum_comp (Equiv.mulLeft a⁻¹) (fun u ↦ ω₀ (ξ.1 u))
private lemma linearMap_comm_twoFactor {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E V₁]
    [AddCommGroup V₂] [Module E V₂] (g : V₁ →ₗ[E] V₂) (a₁ b₁ a₂ b₂ : E)
    (T₁ S₁ : V₁ →ₗ[E] V₁) (T₂ S₂ : V₂ →ₗ[E] V₂) (hT : ∀ x, g (T₁ x) = T₂ (g x))
    (hS : ∀ x, g (S₁ x) = S₂ (g x)) (x : V₁) :
    g (((a₁ • LinearMap.id - b₁ • T₁).comp (a₂ • LinearMap.id - b₂ • S₁)) x) =
      ((a₁ • LinearMap.id - b₁ • T₂).comp (a₂ • LinearMap.id - b₂ • S₂)) (g x) := by
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul, hT, hS]
private lemma compLeft_katoCriticalSmoothingTower {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E V₁]
    [AddCommGroup V₂] [Module E V₂] (g : V₁ →ₗ[E] V₂) (N n j c d : ℕ)
    (hcd : IsAdmissibleSmoothing N p c d) (ξ : TowerSpace V₁ N p n) :
    g.compLeft (DiamondUnits N p n) (katoCriticalSmoothingTower (E := E) N p n k j c d hcd ξ) =
      katoCriticalSmoothingTower (E := E) N p n k j c d hcd (g.compLeft (DiamondUnits N p n) ξ) :=
  linearMap_comm_twoFactor (g.compLeft (DiamondUnits N p n)) _ _ _ _ _ _ _ _
    (fun _ ↦ rfl) (fun _ ↦ rfl) ξ
/-- **Exact Commutation of Kato's Critical-Twist Smoothing** with `synDeRhamMap`, `expDual`,
`coresSyntomic`, `traceTower`, `towerCrisEulerOp`, and `towerHodgeProj`. -/
theorem katoCriticalSmoothing_comm (M₂ : FilteredFrobeniusModule E D₂ p k) (hk : 2 ≤ k)
    (N n s j c d : ℕ) [NeZero N] [NeZero p] (hinv : IsSyntomicInvertible M₂ s)
    (hcd : IsAdmissibleSmoothing N p c d) :
    let smT m := katoCriticalSmoothingTower (E := E) (D₂ := D₂) N p m k j c d hcd
    let smS m := katoCriticalSmoothingSyntomic M₂ N m s j c d hcd
    (∀ z, synDeRhamMap M₂ N n s hinv (smS n z) = smT n (synDeRhamMap M₂ N n s hinv z)) ∧
    (∀ z, expDual M₂ hk N n s hinv (smS n z) =
        katoCriticalSmoothingFil M₂ N n j c d hcd 1 (expDual M₂ hk N n s hinv z)) ∧
    (∀ z, coresSyntomic M₂ N n s (smS (n + 1) z) = smS n (coresSyntomic M₂ N n s z)) ∧
    (∀ ξ, traceTower (E := E) N p n (smT (n + 1) ξ) = smT n (traceTower (E := E) N p n ξ)) ∧
    (∀ ξ, towerCrisEulerOp M₂ N n s (smT n ξ) = smT n (towerCrisEulerOp M₂ N n s ξ)) ∧
    (∀ ξ, towerHodgeProj M₂ hk N n (smT n ξ) =
        katoCriticalSmoothingFil M₂ N n j c d hcd 1 (towerHodgeProj M₂ hk N n ξ)) := by
  intro smT smS
  have hsdr : ∀ z, synDeRhamMap M₂ N n s hinv (smS n z) = smT n (synDeRhamMap M₂ N n s hinv z) :=
    fun z ↦ linearMap_comm_twoFactor _ _ _ _ _ _ _ _ _
      (synDeRhamMap_diamondSyntomic M₂ N n s hinv _)
      (synDeRhamMap_diamondSyntomic M₂ N n s hinv _) z
  have htr : ∀ ξ : TowerSpace D₂ N p (n + 1),
      traceTower (E := E) N p n (smT (n + 1) ξ) = smT n (traceTower (E := E) N p n ξ) :=
    fun ξ ↦ linearMap_comm_twoFactor (traceTower (E := E) N p n) _ _ _ _ _ _ _ _
      (fun x ↦ (traceTower_diamondTower N p n _ x).trans (by rw [diamondStepHom_smoothingUnit]))
      (fun x ↦ (traceTower_diamondTower N p n _ x).trans (by rw [diamondStepHom_smoothingUnit])) ξ
  have hh : ∀ ξ, towerHodgeProj M₂ hk N n (smT n ξ) =
      katoCriticalSmoothingFil M₂ N n j c d hcd 1 (towerHodgeProj M₂ hk N n ξ) := fun ξ ↦
    Subtype.ext (compLeft_katoCriticalSmoothingTower (p := p) (k := k) M₂.hodgeProj N n j c d hcd ξ)
  exact ⟨hsdr, fun z ↦ by
      change towerHodgeProj M₂ hk N n (synDeRhamMap M₂ N n s hinv _) = _; rw [hsdr, hh]; rfl,
    fun z ↦ Submodule.Quotient.induction_on _ z fun q ↦
      congrArg (mkSyntomicClass M₂ N n s) (Prod.ext (htr q.1) (htr q.2)), htr,
    fun ξ ↦ compLeft_katoCriticalSmoothingTower (p := p) (k := k) (crisEulerOp M₂ s) N n j c d hcd
      ξ, hh⟩
section WithTower
variable {M₁ : FilteredFrobeniusModule E D₁ p 2} {M₂ : FilteredFrobeniusModule E D₂ p k}
  {frobW : W →ₗ[E] W} {P : SyntomicCupPairing M₁ M₂ frobW} {N : ℕ} [NeZero N] [NeZero p]
  (T : SiegelEisensteinTower M₁ M₂ P N)
/-- Unsmoothed Eisenstein differential $d\log(g_n) \cup e_j$ in $\mathrm{Fil}^1 D_{2, n}$. -/
@[expose] def rawEisensteinDiff (hk : 2 ≤ k) (n j : ℕ) : TowerFil M₂ N n 1 :=
  ⟨fun v ↦ P.cup ((T.siegelLogDiff n).1 v) (T.eisensteinSym j),
   fun v ↦ M₂.fil_antitone (by omega) (P.fil_cup (T.eisensteinSym j) ((T.siegelLogDiff n).2 v))⟩
/-- **Kato's Critical-Twist $(c, d)$-Smoothed Eisenstein Differential** in $\mathrm{Fil}^1$. -/
@[expose] def katoCriticalEisensteinDiff (hk : 2 ≤ k) (n j c d : ℕ)
    (hcd : IsAdmissibleSmoothing N p c d) : TowerFil M₂ N n 1 :=
  katoCriticalSmoothingFil M₂ N n j c d hcd 1 (rawEisensteinDiff T hk n j)
/-- **Kato's Critical-Twist $(c, d)$-Smoothed Beilinson–Kato Syntomic Element**. -/
@[expose] def katoCriticalSyntomicElement [CharZero E] (n : ℕ) {j : ℕ} (hj_lo : 1 ≤ j)
    (hj_hi : j ≤ k - 1) (c d : ℕ) (hcd : IsAdmissibleSmoothing N p c d) :
    SyntomicCohomology M₂ N n j :=
  katoCriticalSmoothingSyntomic M₂ N n j j c d hcd
    (syntomicCup P N n hj_lo hj_hi (T.eisensteinSym j) (T.frob_eisensteinSym j hj_lo hj_hi)
      (dlogSynClass M₁ N n (T.siegelLogDiff n)))
/-- **Critical-Twist Syntomic-to-de Rham Comparison, Wild $U_p$-Trace, and Diamond Equivariance**
on `katoCriticalSyntomicElement` and `katoCriticalEisensteinDiff`. -/
theorem katoCritical_expDual_beilinsonKato_tower [CharZero E] (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    {j : ℕ} (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) (hinv : IsSyntomicInvertible M₂ j)
    (c d : ℕ) (hcd : IsAdmissibleSmoothing N p c d) :
    let z m := katoCriticalSyntomicElement T m hj_lo hj_hi c d hcd
    expDual M₂ hk N n j hinv (z n) = towerHodgeProj M₂ hk N n
        (towerCrisEulerOp M₂ N n j (katoCriticalEisensteinDiff T hk n j c d hcd).1) ∧
      traceTowerFil M₂ N n 1 (expDual M₂ hk N (n + 1) j hinv (z (n + 1))) =
        mapTowerFil T.heckeUp N n 1 (expDual M₂ hk N n j hinv (z n)) ∧
      ∀ a : DiamondUnits N p n, expDual M₂ hk N n j hinv (diamondSyntomic M₂ N n j a (z n)) =
        diamondTowerFil M₂ N n 1 a (expDual M₂ hk N n j hinv (z n)) := by
  intro z; have hcomm := katoCriticalSmoothing_comm M₂ hk N n j j c d hinv hcd
  refine ⟨?_, ?_, fun a ↦ expDual_diamondSyntomic M₂ hk N n j hinv a _⟩
  · dsimp only [z]; change towerHodgeProj M₂ hk N n (synDeRhamMap M₂ N n j hinv _) = _
    rw [katoCriticalSyntomicElement, hcomm.1,
      show (katoCriticalEisensteinDiff T hk n j c d hcd).1 =
        katoCriticalSmoothingTower (E := E) N p n k j c d hcd (rawEisensteinDiff T hk n j).1 from
        rfl, hcomm.2.2.2.2.1]; congr 2; funext v
    let ω_v : D₂ := P.cup ((T.siegelLogDiff n).1 v) (T.eisensteinSym j)
    change ω_v - synResolvent M₂ j hinv (P.cup (M₁.frob.symm ((T.siegelLogDiff n).1 v) -
      (p : E)⁻¹ • (T.siegelLogDiff n).1 v) (T.eisensteinSym j)) = crisEulerOp M₂ j ω_v
    have hcup : P.cup (M₁.frob.symm ((T.siegelLogDiff n).1 v) - (p : E)⁻¹ • (T.siegelLogDiff n).1 v)
        (T.eisensteinSym j) = synConeOp M₂ j (((p : E) ^ (j - 1)) • M₂.frob.symm ω_v) := by
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
        P.frob_symm_cup_of_eigen (T.frob_eisensteinSym j hj_lo hj_hi),
        synConeOp_frob_symm_pow M₂ hj_lo ω_v]
    rw [hcup, synResolvent_synConeOp, crisEulerOp_apply]
  · dsimp only [z]; refine traceTowerFil_expDual_eq_heckeUp M₂ hk N n j hinv T.heckeUp _ _ ?_
    rw [katoCriticalSyntomicElement, katoCriticalSyntomicElement, hcomm.2.2.1]
    have hmap : ∀ w, katoCriticalSmoothingSyntomic M₂ N n j j c d hcd (mapSyntomic T.heckeUp N n j
        w) = mapSyntomic T.heckeUp N n j (katoCriticalSmoothingSyntomic M₂ N n j j c d hcd w) :=
      fun w ↦ (linearMap_comm_twoFactor (mapSyntomic T.heckeUp N n j) _ _ _ _ _ _ _ _
        (fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl)
        (fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl) w).symm
    have hcc : coresSyntomic M₂ N n j (syntomicCup P N (n + 1) hj_lo hj_hi (T.eisensteinSym j)
        (T.frob_eisensteinSym j hj_lo hj_hi) (dlogSynClass M₁ N (n + 1) (T.siegelLogDiff (n + 1))))
        = syntomicCup P N n hj_lo hj_hi (T.eisensteinSym j) (T.frob_eisensteinSym j hj_lo hj_hi)
          (coresSyntomic M₁ N n 1 (dlogSynClass M₁ N (n + 1) (T.siegelLogDiff (n + 1)))) :=
      congrArg (mkSyntomicClass M₂ N n j) (Prod.ext (funext fun _ ↦ (map_sum (P.cup.flip _) _
        _).symm) (funext fun _ ↦ (map_sum (P.cup.flip _) _ _).symm))
    rw [hcc, coresSyntomic_dlogSynClass, T.trace_siegelLogDiff n hn, ← hmap]
    refine congrArg (katoCriticalSmoothingSyntomic M₂ N n j j c d hcd)
      (congrArg (mkSyntomicClass M₂ N n j) (Prod.ext (funext fun v ↦ ?_)
        (funext fun v ↦ (T.heckeUp_cup ((T.siegelLogDiff n).1 v) j).symm)))
    change P.cup (M₁.frob.symm (T.heckeUpSource.toLinearMap _) - (p : E)⁻¹ •
      T.heckeUpSource.toLinearMap _) _ = T.heckeUp.toLinearMap (P.cup (M₁.frob.symm _ - (p : E)⁻¹ •
      _) _)
    rw [← T.heckeUpSource.comm_frob_symm, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      map_sub, map_smul, T.heckeUp_cup, T.heckeUp_cup]; rfl
/-- **Universal Tame-Level Non-Vanishing Evaluation**: every diamond-invariant Hodge functional
$\ell$ on $\mathrm{Fil}^1 D_{2, n}$ extracts the exact nonzero `katoSmoothingFactor`. -/
theorem diamondInvariant_eval_katoCriticalEisenstein [CharZero E] (hk : 2 ≤ k) (n : ℕ) {j : ℕ}
    (hj_lo : 1 ≤ j) (hj_hi : j ≤ k - 1) (c d : ℕ) (hcd : IsAdmissibleSmoothing N p c d)
    (ℓ : TowerFil M₂ N n 1 →ₗ[E] E)
    (hℓ : ∀ (a : DiamondUnits N p n) (ξ : TowerFil M₂ N n 1),
      ℓ (diamondTowerFil M₂ N n 1 a ξ) = ℓ ξ) :
    let fac : E := katoSmoothingFactor E c d j k
    let raw := rawEisensteinDiff T hk n j; let crit := katoCriticalEisensteinDiff T hk n j c d hcd
    let eval (ξ : TowerFil M₂ N n 1) := ℓ (towerHodgeProj M₂ hk N n (towerCrisEulerOp M₂ N n j ξ.1))
    (∀ ξ, ℓ (katoCriticalSmoothingFil M₂ N n j c d hcd 1 ξ) = fac * ℓ ξ) ∧
      ℓ crit = fac * ℓ raw ∧ eval crit = fac * eval raw ∧
      fac = ((c : E) ^ (2 : ℤ) - (c : E) ^ (2 - (j : ℤ))) *
        ((d : E) ^ (2 : ℤ) - (d : E) ^ (2 - ((k : ℤ) - (j : ℤ)))) ∧ fac ≠ 0 ∧
      (ℓ crit ≠ 0 ↔ ℓ raw ≠ 0) ∧ (eval crit ≠ 0 ↔ eval raw ≠ 0) := by
  intro fac raw crit eval
  have hfac_eq : fac = ((c : E) ^ (2 : ℤ) - (c : E) ^ (2 - (j : ℤ))) *
      ((d : E) ^ (2 : ℤ) - (d : E) ^ (2 - ((k : ℤ) - (j : ℤ)))) := by
    simp [fac, katoSmoothingFactor, katoSmoothingFactorTwisted]
  have hfil : ∀ ξ, ℓ (katoCriticalSmoothingFil M₂ N n j c d hcd 1 ξ) = fac * ℓ ξ := fun _ ↦ by
    dsimp only [katoCriticalSmoothingFil, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    simp only [map_sub, map_smul, hℓ, smul_eq_mul, hfac_eq]; ring
  have heul : towerHodgeProj M₂ hk N n (towerCrisEulerOp M₂ N n j crit.1) =
      katoCriticalSmoothingFil M₂ N n j c d hcd 1 (towerHodgeProj M₂ hk N n (towerCrisEulerOp M₂ N n
        j raw.1)) := Subtype.ext ((congrArg (M₂.hodgeProj.compLeft (DiamondUnits N p n))
    (compLeft_katoCriticalSmoothingTower (p := p) (k := k) (crisEulerOp M₂ j) N n j c d hcd raw.1))
    |>.trans (compLeft_katoCriticalSmoothingTower (p := p) (k := k) M₂.hodgeProj N n j c d hcd _))
  have hne : fac ≠ 0 := katoSmoothingFactor_ne_zero_of_charZero E hcd.1 hcd.2.1 hj_lo hj_hi
  exact ⟨hfil, hfil _, by dsimp only [eval]; rw [heul, hfil], hfac_eq, hne,
    by rw [show crit = katoCriticalSmoothingFil M₂ N n j c d hcd 1 raw from rfl, hfil,
      mul_ne_zero_iff, and_iff_right hne],
    by dsimp only [eval]; rw [heul, hfil, mul_ne_zero_iff, and_iff_right hne]⟩
end WithTower
end WithModuleParams
end KatoCriticalSmoothing

section GoodPrimeEigenformModule
variable (p : ℕ) [hp : Fact p.Prime] {N : ℕ} [NeZero N] {k : ℕ}
  (f : Newform N (k : ℤ)) (hk : 2 ≤ k) [NumberField (CoefficientField f)]
  (𝔭 : HeightOneSpectrum (𝓞 (CoefficientField f)))

/-- **Eigenform-Compatible Filtered Frobenius Module Predicate**: $\dim_E D_2 = 2$,
$\dim_E \mathrm{Fil}^1 = 1$, $\mathrm{Fil}^0 = \top$, $\mathrm{Fil}^k = \bot$, Hecke quadratic. -/
@[expose] def IsEigenformFilteredModule {D₂ : Type*} [AddCommGroup D₂] [Module EKf[f, 𝔭] D₂]
    (M₂ : FilteredFrobeniusModule EKf[f, 𝔭] D₂ p k) : Prop :=
  let E := EKf[f, 𝔭]; let a_p : E := ιKf[f, 𝔭] (newformCoeffInt f hk p : CoefficientField f)
  let χ_p : E := ιKf[f, 𝔭] (newformCharAlg f p)
  Module.finrank E D₂ = 2 ∧ Module.finrank E (M₂.fil 1) = 1 ∧ M₂.fil 0 = ⊤ ∧ M₂.fil (k : ℤ) = ⊥ ∧
    (Nat.Coprime p N →
      ∀ x : D₂, M₂.frob (M₂.frob x) - a_p • M₂.frob x + (χ_p * (p : E) ^ (k - 1)) • x = 0)
/-- **Canonical Good-Prime Companion Eigenform Filtered Frobenius Module** on $E^2$ for $f$ at
$\gcd(p, N) = 1$ with Frobenius polynomial $X^2 - a_p(f) X + \chi_f(p) p^{k-1}$. -/
@[expose] def canonicalEigenformFilteredModule (hcop : Nat.Coprime p N) :
    FilteredFrobeniusModule EKf[f, 𝔭] (Fin 2 → EKf[f, 𝔭]) p k :=
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : CharZero EKf[f, 𝔭] := charZero_of_injective_algebraMap (ιKf[f, 𝔭]).injective
  eigenformFilteredModule EKf[f, 𝔭] p k hk (ιKf[f, 𝔭] (newformCoeffInt f hk p : CoefficientField f))
    (ιKf[f, 𝔭] (newformCharAlg f p))
    ((map_ne_zero_iff _ (ιKf[f, 𝔭]).injective).mpr fun h0 ↦ by
      have hc : ((newformCharAlg f p : CoefficientField f) : ℂ) = 0 := by rw [h0]; rfl
      rw [coe_newformCharAlg_eq_dirichletLift, f.dirichletLift_apply_of_coprime hcop] at hc
      exact Units.ne_zero _ hc)
/-- `canonicalEigenformFilteredModule` satisfies `IsEigenformFilteredModule`. -/
theorem isEigenformFilteredModule_canonical (hcop : Nat.Coprime p N) :
    IsEigenformFilteredModule p f hk 𝔭 (canonicalEigenformFilteredModule p f hk 𝔭 hcop) := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩; let E := EKf[f, 𝔭]
  let _ : CharZero E := charZero_of_injective_algebraMap (ιKf[f, 𝔭]).injective
  let S : Submodule E (Fin 2 → E) := LinearMap.ker (LinearMap.proj (R := E) 1)
  have hfil1 : (canonicalEigenformFilteredModule p f hk 𝔭 hcop).fil 1 = S := by
    ext v; exact mem_twoStepFil_iff _ k (by omega) (by omega) v
  let e : S ≃ₗ[E] E :=
    { toFun := fun v ↦ v.1 0
      invFun := fun a ↦ ⟨![a, 0], by simp [S]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ Subtype.ext (funext fun i ↦ by
        have hv1 : v.1 1 = 0 := LinearMap.mem_ker.mp v.2
        fin_cases i <;> simp [hv1])
      right_inv := fun _ ↦ rfl }
  refine ⟨Module.finrank_fin_fun E,
    by rw [hfil1]; exact e.finrank_eq.trans (Module.finrank_self E),
    by change (if (0 : ℤ) ≤ 0 then ⊤ else if (0 : ℤ) ≤ (k : ℤ) - 1 then S else ⊥) = ⊤; simp,
    by change (if (k : ℤ) ≤ 0 then ⊤ else if (k : ℤ) ≤ (k : ℤ) - 1 then S else ⊥) = ⊥
       simp [show k ≠ 0 by omega, show ¬ ((k : ℤ) ≤ (k : ℤ) - 1) by omega],
    fun _ v ↦ by
      dsimp only [canonicalEigenformFilteredModule]
      exact eigenformFilteredModule_quad_hecke _ p k hk _ _ _ v⟩


end GoodPrimeEigenformModule

/-! ### 3. Symplectic Pairing, Diamond Functionals, and Steinberg $(\varphi, N)$-Modules -/

/-- Canonical symplectic Poincaré duality pairing $B(u, v) = u_0 v_1 - u_1 v_0$ on $E^2$. -/
@[expose] def companionPoincarePairing (E : Type*) [Field E] :
    (Fin 2 → E) →ₗ[E] (Fin 2 → E) →ₗ[E] E :=
  LinearMap.mk₂ E (fun u v ↦ u 0 * v 1 - u 1 * v 0) (fun _ _ _ ↦ by dsimp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by dsimp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; ring)


/-- Diagonal Frobenius $\varphi_W(w)_i = p^i w_i$ on `Fin (k - 1) → E`. -/
@[expose] def symChannelFrob (E : Type*) [Field E] (p k : ℕ) :
    (Fin (k - 1) → E) →ₗ[E] (Fin (k - 1) → E) where
  toFun w i := (p : E) ^ i.val * w i; map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring


section DiamondFunctionals
variable {E D₂ : Type*} [Field E] [AddCommGroup D₂] [Module E D₂] {N p k : ℕ}
/-- Diamond-equivariant Hodge functional $\ell_{\varepsilon,\psi}$ on `TowerFil M₂ N n 1`. -/
@[expose] def diamondEigenFunctional [NeZero N] [NeZero p] (M₂ : FilteredFrobeniusModule E D₂ p k)
    (n : ℕ) (ε : DiamondUnits N p n →* E) (ℓ : D₂ →ₗ[E] E) : TowerFil M₂ N n 1 →ₗ[E] E where
  toFun x := ∑ u : DiamondUnits N p n, ε u * ℓ (x.1 u)
  map_add' _ _ := by simp [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [SetLike.val_smul, Pi.smul_apply, map_smul, smul_eq_mul,
    RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Exact Diamond Equivariance** of `diamondEigenFunctional` under `diamondTowerFil`. -/
theorem diamondEigenFunctional_diamond [NeZero N] [NeZero p] (M₂ : FilteredFrobeniusModule E D₂ p k)
    (n : ℕ) (ε : DiamondUnits N p n →* E) (ℓ : D₂ →ₗ[E] E) (a : DiamondUnits N p n)
    (x : TowerFil M₂ N n 1) :
    diamondEigenFunctional M₂ n ε ℓ (diamondTowerFil M₂ N n 1 a x) =
      ε a * diamondEigenFunctional M₂ n ε ℓ x := by
  change ∑ u, ε u * ℓ (x.1 (a⁻¹ * u)) = ε a * ∑ u, ε u * ℓ (x.1 u)
  rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun u ↦ ?_
  change ε u * ℓ (x.1 (a⁻¹ * u)) = ε a * (ε (a⁻¹ * u) * ℓ (x.1 (a⁻¹ * u)))
  rw [← mul_assoc, ← map_mul, mul_inv_cancel_left]
end DiamondFunctionals

/-- Lower-triangular bad-prime log-syntomic mapping-cone matrix with det $1 - a_p p^{-j}$. -/
@[expose] def badPrimeLogSynConeMatrix (E : Type*) [Field E] (p j : ℕ) (a_p : E) :
    Matrix (Fin 2) (Fin 2) E :=
  Matrix.of ![![1, 0], ![-((p : E) ^ j)⁻¹, 1 - a_p * ((p : E) ^ j)⁻¹]]

/-- Determinant of the bad-prime log-syntomic mapping-cone matrix `badPrimeLogSynConeMatrix`. -/
@[simp] theorem badPrimeLogSynConeMatrix_det (E : Type*) [Field E] (p j : ℕ) (a_p : E) :
    (badPrimeLogSynConeMatrix E p j a_p).det = 1 - a_p * ((p : E) ^ j)⁻¹ := by
  rw [Matrix.det_fin_two]; dsimp only [badPrimeLogSynConeMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
private theorem badPrime_localPushforwardFactorAlg_eq {N : ℕ} [NeZero N] {k : ℕ}
    (f : Newform N (k : ℤ)) (hk : 2 ≤ k) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ N) (j : ℕ) :
    localPushforwardFactorAlg f hk p j =
      1 - (newformCoeffInt f hk p : CoefficientField f) * ((p : CoefficientField f) ^ j)⁻¹ :=
  Subtype.ext <| by rw [coe_localPushforwardFactorAlg,
    localPushforwardFactor_of_dvd_level f hk hp hdvd j]; push_cast; rfl

/-- Pure-data filtered $(\varphi, N)$-module with linear monodromy $N : D \to_E D$. -/
structure FilteredPhiNModule (E D : Type*) [Field E] [AddCommGroup D] [Module E D] (p k : ℕ) where
  /-- Underlying filtered Frobenius module. -/
  toFilteredFrobeniusModule : FilteredFrobeniusModule E D p k
  /-- Linear monodromy operator $N : D \to_E D$. -/
  monodromy : D →ₗ[E] D

/-- Semistable monodromy laws: $N \ne 0$, $N^2 = 0$, and $N \circ \varphi = p(\varphi \circ N)$. -/
@[expose] def IsSteinbergPhiNModule {E D : Type*} [Field E] [AddCommGroup D] [Module E D]
    {p k : ℕ} (M : FilteredPhiNModule E D p k) : Prop :=
  M.monodromy ≠ 0 ∧ M.monodromy.comp M.monodromy = 0 ∧
    M.monodromy.comp M.toFilteredFrobeniusModule.frob.toLinearMap =
      (p : E) • (M.toFilteredFrobeniusModule.frob.toLinearMap.comp M.monodromy)

/-- Standard nilpotent monodromy operator $N(v_0, v_1) = (v_1, 0)$ on $E^2$. -/
@[expose] def steinbergMonodromyOp (E : Type*) [Field E] : (Fin 2 → E) →ₗ[E] (Fin 2 → E) where
  toFun v := ![v 1, 0]; map_add' _ _ := funext fun i ↦ by fin_cases i <;> simp
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> simp

/-- Semistable Steinberg $(\varphi, N)$-module on $E^2$ with eigenvalues $\{a_p, p a_p\}$. -/
@[expose] def steinbergPhiNModule (E : Type*) [Field E] [CharZero E] (p k : ℕ) [NeZero p]
    (hk : 2 ≤ k) (a_p : E) (ha_p : a_p ≠ 0) (L : E) : FilteredPhiNModule E (Fin 2 → E) p k where
  toFilteredFrobeniusModule :=
    let hpE : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    { frob := {
        toFun := fun v ↦ ![a_p * v 0, ((p : E) * a_p) * v 1]
        map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [mul_add]
        map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [mul_left_comm]
        invFun := fun w ↦ ![a_p⁻¹ * w 0, ((p : E) * a_p)⁻¹ * w 1]
        left_inv := fun _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> field_simp [ha_p, hpE]
        right_inv := fun _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> field_simp [ha_p, hpE] }
      fil := twoStepFil (LinearMap.ker ({
        toFun := fun v : Fin 2 → E ↦ v 0 + L * v 1
        map_add' := fun _ _ ↦ by simp; ring
        map_smul' := fun _ _ ↦ by simp; ring } : (Fin 2 → E) →ₗ[E] E)) k
      fil_antitone := twoStepFil_antitone _ k
      hodgeProj := {
        toFun := fun v ↦ ![-L * v 1, v 1]
        map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [mul_add]
        map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [mul_left_comm] }
      hodgeProj_mem_fil v := (mem_twoStepFil_iff _ k (by omega) le_rfl _).mpr
        (by change -L * v 1 + L * v 1 = 0; ring)
      hodgeProj_eq_self {v} hv := by
        have h := (mem_twoStepFil_iff _ k (by omega) (by omega) _).mp hv
        change v 0 + L * v 1 = 0 at h; funext i; fin_cases i
        · change -L * v 1 = v 0; linear_combination -h
        · rfl }
  monodromy := steinbergMonodromyOp E

/-- **Exact Semistable $(\varphi, N)$-Structure of `steinbergPhiNModule`**. -/
theorem steinbergPhiNModule_frob_and_monodromy (E : Type*) [Field E] [CharZero E] (p k : ℕ)
    [NeZero p] (hk : 2 ≤ k) (a_p : E) (ha_p : a_p ≠ 0) (L : E) :
    let M := steinbergPhiNModule E p k hk a_p ha_p L
    IsSteinbergPhiNModule M ∧
      LinearMap.trace E (Fin 2 → E) M.toFilteredFrobeniusModule.frob.toLinearMap =
        ((p : E) + 1) * a_p ∧
      LinearMap.det M.toFilteredFrobeniusModule.frob.toLinearMap = (p : E) * a_p ^ 2 ∧
      (a_p ^ 2 = (p : E) ^ (k - 2) →
        LinearMap.det M.toFilteredFrobeniusModule.frob.toLinearMap = (p : E) ^ (k - 1)) ∧
      LinearMap.ker M.monodromy = Submodule.span E {![(1 : E), 0]} ∧
      Module.finrank E (LinearMap.ker M.monodromy) = 1 ∧
      LinearMap.ker M.monodromy ⊓ M.toFilteredFrobeniusModule.fil ((k : ℤ) - 1) = ⊥ ∧
      ∀ v : Fin 2 → E, v ∈ LinearMap.ker M.monodromy →
        M.toFilteredFrobeniusModule.frob v = a_p • v := by
  intro M
  have hmat : LinearMap.toMatrix (Pi.basisFun E (Fin 2)) (Pi.basisFun E (Fin 2))
      M.toFilteredFrobeniusModule.frob.toLinearMap = Matrix.diagonal ![a_p, (p : E) * a_p] := by
    ext i j; rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    fin_cases i <;> fin_cases j <;> simp [M, steinbergPhiNModule, Matrix.diagonal]
  have hdet : LinearMap.det M.toFilteredFrobeniusModule.frob.toLinearMap = (p : E) * a_p ^ 2 := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun E (Fin 2)), hmat, Matrix.det_diagonal,
      Fin.prod_univ_two]; simp; ring
  have hker : LinearMap.ker M.monodromy = Submodule.span E {![(1 : E), 0]} := by
    ext v; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    exact ⟨fun hv ↦ ⟨v 0, funext fun i ↦ by have hv1 : v 1 = 0 := congrFun hv 0; fin_cases i <;>
        simp [hv1]⟩, fun ⟨c, hc⟩ ↦ by rw [← hc]; funext i; fin_cases i <;>
        simp [M, steinbergPhiNModule, steinbergMonodromyOp]⟩
  refine ⟨⟨fun h0 ↦ by
        have h1 := congrFun (LinearMap.congr_fun h0 ![0, 1]) 0
        simp [M, steinbergPhiNModule, steinbergMonodromyOp] at h1,
      LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl,
      LinearMap.ext fun v ↦ funext fun i ↦ by
        fin_cases i
        · change ((p : E) * a_p) * v 1 = (p : E) * (a_p * v 1); ring
        · change (0 : E) = (p : E) * (((p : E) * a_p) * 0); ring⟩,
    by rw [LinearMap.trace_eq_matrix_trace E (Pi.basisFun E (Fin 2)), hmat, Matrix.trace_diagonal,
        Fin.sum_univ_two]; simp; ring,
    hdet, fun hsq ↦ by rw [hdet, hsq, ← pow_succ', show k - 2 + 1 = k - 1 by omega],
    hker, by rw [hker]; exact finrank_span_singleton fun h0 ↦ one_ne_zero (congrFun h0 0),
    eq_bot_iff.mpr fun v ⟨hvN, hvF⟩ ↦ by
      have hv1 : v 1 = 0 := congrFun (LinearMap.mem_ker.mp hvN) 0
      have hv0 := (mem_twoStepFil_iff _ k (by omega) le_rfl _).mp hvF
      change v 0 + L * v 1 = 0 at hv0; rw [Submodule.mem_bot]
      funext i; fin_cases i
      · change v 0 = 0; linear_combination hv0 - L * hv1
      · exact hv1,
    fun v hv ↦ funext fun i ↦ by
      have hv1 : v 1 = 0 := congrFun (LinearMap.mem_ker.mp hv) 0
      fin_cases i <;> simp [M, steinbergPhiNModule, hv1]⟩

/-- Log-syntomic mapping-cone operator $1 - p^{-j}\varphi$ restricted to $\ker N$. -/
@[expose] def kerNSynConeOp {E D : Type*} [Field E] [AddCommGroup D] [Module E D] {p k : ℕ}
    (M : FilteredPhiNModule E D p k) (hM : IsSteinbergPhiNModule M) (j : ℕ) :
    LinearMap.ker M.monodromy →ₗ[E] LinearMap.ker M.monodromy :=
  (synConeOp M.toFilteredFrobeniusModule j).restrict fun v hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢; rw [synConeOp_apply, map_sub, map_smul, hv]
    have hNv := LinearMap.congr_fun hM.2.2 v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, hv, map_zero,
      smul_zero] at hNv; rw [hNv, smul_zero, sub_self]

/-- **Steinberg $\ker N$ Log-Syntomic Cone Determinant, Invertibility, and Non-Exceptionality**. -/
theorem steinbergPhiNModule_synConeOp_and_kerN_invertible_iff (E : Type*) [Field E] [CharZero E]
    (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a_p : E) (ha_p : a_p ≠ 0) (L : E) (j : ℕ) :
    let M := steinbergPhiNModule E p k hk a_p ha_p L
    let hM := (steinbergPhiNModule_frob_and_monodromy E p k hk a_p ha_p L).1
    (∀ v : LinearMap.ker M.monodromy, kerNSynConeOp M hM j v = (1 - a_p * ((p : E) ^ j)⁻¹) • v) ∧
    LinearMap.det (kerNSynConeOp M hM j) = 1 - a_p * ((p : E) ^ j)⁻¹ ∧
    LinearMap.det (kerNSynConeOp M hM j) = (badPrimeLogSynConeMatrix E p j a_p).det ∧
    (Function.Bijective (kerNSynConeOp M hM j) ↔ 1 - a_p * ((p : E) ^ j)⁻¹ ≠ 0) ∧
    (1 ≤ j → LinearMap.det (synConeOp M.toFilteredFrobeniusModule j) =
        (1 - a_p * ((p : E) ^ j)⁻¹) * (1 - a_p * ((p : E) ^ (j - 1))⁻¹) ∧
      (IsSyntomicInvertible M.toFilteredFrobeniusModule j ↔
        1 - a_p * ((p : E) ^ j)⁻¹ ≠ 0 ∧ 1 - a_p * ((p : E) ^ (j - 1))⁻¹ ≠ 0)) ∧
    (2 ≤ p → 1 ≤ j → k ≤ 2 * j → a_p ^ 2 = (p : E) ^ (k - 2) →
      1 - a_p * ((p : E) ^ j)⁻¹ ≠ 0 ∧ Function.Bijective (kerNSynConeOp M hM j)) := by
  intro M hM; have hp_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  let c0 : E := 1 - a_p * ((p : E) ^ j)⁻¹; let c1 : E := 1 - a_p * ((p : E) ^ (j - 1))⁻¹
  have hker_eq (v : LinearMap.ker M.monodromy) : kerNSynConeOp M hM j v = c0 • v :=
    Subtype.ext <| by
      change v.1 - ((p : E) ^ j)⁻¹ • M.toFilteredFrobeniusModule.frob v.1 = c0 • v.1
      rw [(steinbergPhiNModule_frob_and_monodromy E p k hk a_p ha_p L).2.2.2.2.2.2.2 v.1 v.2,
        smul_smul, mul_comm ((p : E) ^ j)⁻¹ a_p, sub_smul, one_smul]
  have hdet_ker : LinearMap.det (kerNSynConeOp M hM j) = c0 := by
    rw [show kerNSynConeOp M hM j = c0 • LinearMap.id from LinearMap.ext hker_eq,
      LinearMap.det_smul, LinearMap.det_id, mul_one,
      (steinbergPhiNModule_frob_and_monodromy E p k hk a_p ha_p L).2.2.2.2.2.1, pow_one]
  have hbij_ker : Function.Bijective (kerNSynConeOp M hM j) ↔ c0 ≠ 0 := ⟨fun hb h0 ↦ by
      have he0 : (![(1 : E), 0]) ∈ LinearMap.ker M.monodromy := LinearMap.mem_ker.mpr <|
        funext fun i ↦ by fin_cases i <;> simp [M, steinbergPhiNModule, steinbergMonodromyOp]
      exact one_ne_zero (congrFun (congrArg Subtype.val (hb.1 (a₁ := ⟨![1, 0], he0⟩) (a₂ := 0)
        (by rw [hker_eq, h0, zero_smul, map_zero]))) 0),
    fun hne ↦ ⟨fun _ _ hxy ↦ smul_right_injective _ hne ((hker_eq _).symm.trans (hxy.trans
        (hker_eq _))), fun y ↦ ⟨c0⁻¹ • y, by rw [hker_eq, smul_smul, mul_inv_cancel₀ hne, one_smul]⟩
      ⟩⟩
  refine ⟨hker_eq, hdet_ker, hdet_ker.trans (badPrimeLogSynConeMatrix_det E p j a_p).symm,
    hbij_ker, fun hj1 ↦ ?_, fun hp2 _ hk2j hsq ↦ ?_⟩
  · have hfull (v : Fin 2 → E) :
        synConeOp M.toFilteredFrobeniusModule j v = ![c0 * v 0, c1 * v 1] := by
      rw [synConeOp_apply]; funext i; fin_cases i
      · change v 0 - ((p : E) ^ j)⁻¹ * (a_p * v 0) = c0 * v 0; dsimp only [c0]; ring
      · change v 1 - ((p : E) ^ j)⁻¹ * (((p : E) * a_p) * v 1) = c1 * v 1
        dsimp only [c1]; rw [show (p : E) ^ j = (p : E) * (p : E) ^ (j - 1) by
          rw [← pow_succ', show j - 1 + 1 = j by omega]]
        field_simp [hp_ne, pow_ne_zero (j - 1) hp_ne]
    refine ⟨by rw [← LinearMap.det_toMatrix (Pi.basisFun E (Fin 2)),
        show LinearMap.toMatrix (Pi.basisFun E (Fin 2)) (Pi.basisFun E (Fin 2))
          (synConeOp M.toFilteredFrobeniusModule j) = Matrix.diagonal ![c0, c1] by
            ext r c; rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, hfull]
            fin_cases r <;> fin_cases c <;> simp [Matrix.diagonal],
        Matrix.det_diagonal, Fin.prod_univ_two]; rfl,
      ⟨fun hb ↦ ⟨fun h0 ↦ one_ne_zero (congrFun (hb.1 (a₁ := ![1, 0]) (a₂ := 0) (by
          rw [hfull, show c0 = 0 from h0, map_zero]; funext i; fin_cases i <;> simp)) 0),
        fun h0 ↦ one_ne_zero (congrFun (hb.1 (a₁ := ![0, 1]) (a₂ := 0) (by
          rw [hfull, show c1 = 0 from h0, map_zero]; funext i; fin_cases i <;> simp)) 1)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun u v huv ↦ funext fun i ↦ by
          rw [hfull, hfull] at huv; fin_cases i
          · exact mul_left_cancel₀ h1 (congrFun huv 0)
          · exact mul_left_cancel₀ h2 (congrFun huv 1),
        fun w ↦ ⟨![c0⁻¹ * w 0, c1⁻¹ * w 1], by
          rw [hfull]; funext i; fin_cases i
          · change c0 * (c0⁻¹ * w 0) = w 0; rw [mul_inv_cancel_left₀ h1]
          · change c1 * (c1⁻¹ * w 1) = w 1; rw [mul_inv_cancel_left₀ h2]⟩⟩⟩⟩
  · have hne : c0 ≠ 0 := fun h0 ↦ by
      have hap : a_p = (p : E) ^ j := by
        have h1 : a_p * ((p : E) ^ j)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
        linear_combination (p : E) ^ j * h1 - a_p * (inv_mul_cancel₀ (pow_ne_zero j hp_ne))
      have hexp := Nat.pow_right_injective hp2 <| Nat.cast_injective (R := E) (a₁ := p ^ (2 * j))
        (a₂ := p ^ (k - 2)) <| by push_cast; rw [two_mul, pow_add, ← sq, ← hap, hsq]
      omega
    exact ⟨hne, hbij_ker.mpr hne⟩

/-- Zero-dimensional module $D_{\mathrm{st}} = 0$ on `Fin 0 → E` ($p \mid N$, $a_p(f) = 0$). -/
@[expose] def zeroSemistableModule (E : Type*) [Field E] (p k : ℕ) :
    FilteredFrobeniusModule E (Fin 0 → E) p k where
  frob := LinearEquiv.refl E (Fin 0 → E); fil _ := ⊥; fil_antitone _ _ _ := le_rfl
  hodgeProj := 0; hodgeProj_mem_fil _ := Submodule.zero_mem _
  hodgeProj_eq_self hx := ((Submodule.mem_bot E).mp hx).symm

section BadPrimeNewforms
variable (p : ℕ) [hp : Fact p.Prime] {N : ℕ} [NeZero N] {k : ℕ} (f : Newform N (k : ℤ))
  (hk : 2 ≤ k) [NumberField (CoefficientField f)] (𝔭 : HeightOneSpectrum (𝓞 (CoefficientField f)))

/-- Bad-prime Steinberg ($p \mid N$, $a_p(f) \ne 0$) semistable $(\varphi, N)$-module for $f$. -/
@[expose] def badPrimeSteinbergPhiNModule (_hdvd : p ∣ N)
    (ha_p : (qExpansion 1 f.toCuspForm).coeff p ≠ 0) (L : 𝔭.adicCompletion (CoefficientField f)) :
    FilteredPhiNModule (𝔭.adicCompletion (CoefficientField f))
      (Fin 2 → 𝔭.adicCompletion (CoefficientField f)) p k :=
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : CharZero (𝔭.adicCompletion (CoefficientField f)) :=
    charZero_of_injective_algebraMap
      (algebraMap (CoefficientField f) (𝔭.adicCompletion (CoefficientField f))).injective
  steinbergPhiNModule (𝔭.adicCompletion (CoefficientField f)) p k hk
    (algebraMap (CoefficientField f) _ (newformCoeffInt f hk p : CoefficientField f))
    ((map_ne_zero_iff (algebraMap (CoefficientField f) _)
      (algebraMap (CoefficientField f) _).injective).mpr fun h0 ↦
        ha_p (by rw [← coe_newformCoeffInt f hk p, h0, ZeroMemClass.coe_zero])) L

/-- **Bad-Prime Steinberg $\ker N$ Log-Syntomic Determinant and Invertibility Equivalence**. -/
theorem det_kerNSynConeOp_badPrimeSteinberg_and_invertible_iff (hdvd : p ∣ N)
    (ha_p : (qExpansion 1 f.toCuspForm).coeff p ≠ 0) (L : 𝔭.adicCompletion (CoefficientField f))
    (j : ℕ) :
    let E := 𝔭.adicCompletion (CoefficientField f)
    let a_p : E := algebraMap (CoefficientField f) E (newformCoeffInt f hk p : CoefficientField f)
    let M := badPrimeSteinbergPhiNModule p f hk 𝔭 hdvd ha_p L
    ∃ hM : IsSteinbergPhiNModule M,
      LinearMap.det (kerNSynConeOp M hM j) =
        algebraMap (CoefficientField f) E (localPushforwardFactorAlg f hk p j) ∧
      LinearMap.det (kerNSynConeOp M hM j) = (badPrimeLogSynConeMatrix E p j a_p).det ∧
      (Function.Bijective (kerNSynConeOp M hM j) ↔ localPushforwardFactor f hk p j ≠ 0) := by
  intro E a_p M; let _ : NeZero p := ⟨hp.out.ne_zero⟩
  have _ : CharZero E :=
    charZero_of_injective_algebraMap (algebraMap (CoefficientField f) E).injective
  have haE : a_p ≠ 0 := (map_ne_zero_iff (algebraMap (CoefficientField f) E)
    (algebraMap (CoefficientField f) E).injective).mpr fun h0 ↦
      ha_p (by rw [← coe_newformCoeffInt f hk p, h0, ZeroMemClass.coe_zero])
  have hst := steinbergPhiNModule_synConeOp_and_kerN_invertible_iff E p k hk a_p haE L j
  have hEp_eq : 1 - a_p * ((p : E) ^ j)⁻¹ =
      algebraMap (CoefficientField f) E (localPushforwardFactorAlg f hk p j) := by
    rw [badPrime_localPushforwardFactorAlg_eq f hk hp.out hdvd j]
    simp only [map_sub, map_one, map_mul, map_inv₀, map_pow, map_natCast, a_p]
  exact ⟨(steinbergPhiNModule_frob_and_monodromy E p k hk a_p haE L).1, hst.2.1.trans hEp_eq,
    hst.2.2.1, hst.2.2.2.1.trans <| by
      rw [hEp_eq, map_ne_zero_iff (algebraMap (CoefficientField f) E)
        (algebraMap (CoefficientField f) E).injective, ← coe_localPushforwardFactorAlg]
      exact ⟨fun h0 hc ↦ h0 (Subtype.ext hc), fun h0 hc ↦ h0 (by rw [hc]; rfl)⟩⟩

/-- **Supercuspidal / Additive $D_{\mathrm{st}} = 0$ Module and Trivial Euler Factor**. -/
theorem supercuspidal_zeroSemistableModule_and_euler_eq_one (hdvd : p ∣ N)
    (hap0 : (qExpansion 1 f.toCuspForm).coeff p = 0) (j : ℕ) :
    let E := 𝔭.adicCompletion (CoefficientField f)
    Module.finrank E (Fin 0 → E) = 0 ∧
      localPushforwardFactorAlg f hk p j = 1 ∧ localPushforwardFactor f hk p j = 1 ∧
      localPushforwardFactor f hk p j ≠ 0 ∧
      LinearMap.det (synConeOp (zeroSemistableModule E p k) j) =
        algebraMap (CoefficientField f) E (localPushforwardFactorAlg f hk p j) ∧
      IsSyntomicInvertible (zeroSemistableModule E p k) j := by
  intro E; have hEp1 : localPushforwardFactorAlg f hk p j = 1 := by
    rw [badPrime_localPushforwardFactorAlg_eq f hk hp.out hdvd j,
      show (newformCoeffInt f hk p : CoefficientField f) = 0 from Subtype.ext (by
        rw [coe_newformCoeffInt, ZeroMemClass.coe_zero, hap0]), zero_mul, sub_zero]
  have hEpC : localPushforwardFactor f hk p j = 1 := by
    rw [← coe_localPushforwardFactorAlg, hEp1]; rfl
  exact ⟨by simp, hEp1, hEpC, by rw [hEpC]; exact one_ne_zero,
    by rw [hEp1, map_one, ← LinearMap.det_toMatrix (Pi.basisFun E (Fin 0))]
       exact Matrix.det_isEmpty,
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩⟩
end BadPrimeNewforms

end PaperLib.NumberTheory.EulerSystems.Kato.SyntomicRegulatorClosure.FilteredPhiNCore
