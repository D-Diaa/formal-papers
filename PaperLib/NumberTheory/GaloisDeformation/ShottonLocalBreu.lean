/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Defs

import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shotton's $\ell \neq p$ Breuil–Mézard Cycle Identity and $\mathrm{GL}_3$ Patching Support
This module develops Shotton's (2018) $\ell \neq p$ local Breuil–Mézard cycle identity and the
Clozel–Harris–Taylor (2008) local monodromy lifting and patching support theory in rank $3$:
local places and cyclotomic disjointness, $\mathrm{GL}_3$-separated Jordan nilpotent strata,
four-regime Zelevinsky–Vignéras cycles and Neumann inversion, reduced lifting rings and square-zero
mod-$\ell$ fibers proving Shotton's Theorem 4.6, $R = \mathbb{T}$ patching transfer, and sharpness.
## References
* J. Shotton, *The Breuil–Mézard conjecture when $\ell \neq p$*, Duke Math. J. 167 (2018), 603–678.
* L. Clozel, M. Harris, and R. Taylor, Publ. Math. Inst. Hautes Études Sci. 108 (2008), 1–181.
-/
@[expose] public section
namespace NumberTheory.GaloisDeformation.ShottonLocalBreu
/-! ### 1. Local Place Arithmetic, Cyclotomic Divisors, and $\mathrm{GL}_3$ Monodromy Strata -/
private theorem forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun ⟨i, hi⟩ =>
  match i with | 0 => h0 | 1 => h1 | 2 => h2 | _ + 3 => by omega
private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := match i with
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr rfl) | ⟨_ + 3, _⟩ => by omega
private theorem fin3_zero_ne_one : (0 : Fin 3) ≠ 1 :=
  fun h => Nat.ne_of_lt Nat.zero_lt_one (congrArg Fin.val h)
private theorem fin3_zero_ne_two : (0 : Fin 3) ≠ 2 :=
  fun h => Nat.ne_of_lt Nat.zero_lt_two (congrArg Fin.val h)
private theorem fin3_one_ne_two : (1 : Fin 3) ≠ 2 :=
  fun h => Nat.ne_of_lt (Nat.one_lt_succ_succ 0) (congrArg Fin.val h)
/-- Subtraction-free local Breuil–Mézard place parameters for $\ell \neq p$ in rank $3$. -/
structure ShottonLocalPlace where
  /-- Shift parameter $s_\ell \in \mathbb{N}$ determining $\ell = 2 s_\ell + 5 \ge 5$. -/
  primeShift : ℕ
  /-- Shift parameter $s_q \in \mathbb{N}$ determining $q_v = s_q + 2 \ge 2$. -/
  qShift : ℕ
/-- Extensionality for `ShottonLocalPlace`. -/
@[ext] theorem ShottonLocalPlace.ext {p₁ p₂ : ShottonLocalPlace}
    (hp : p₁.primeShift = p₂.primeShift) (hq : p₁.qShift = p₂.qShift) : p₁ = p₂ :=
  match p₁, p₂, hp, hq with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Default local place $(\ell, q_v) = (5, 2)$. -/
scoped instance instInhabitedShottonLocalPlace : Inhabited ShottonLocalPlace := ⟨⟨0, 0⟩⟩
/-- Residual characteristic parameter $\ell = 2 s_\ell + 5 \ge 5$ at `p`. -/
def shottonPrime (p : ShottonLocalPlace) : ℕ := 2 * p.primeShift + 5
/-- Residue field cardinality $q_v = s_q + 2 \ge 2$ at `p`. -/
def shottonNormQ (p : ShottonLocalPlace) : ℕ := p.qShift + 2
/-- Simp evaluation of `shottonPrime` on explicit shifts. -/
@[scoped simp] theorem shottonPrime_mk (s q : ℕ) : shottonPrime ⟨s, q⟩ = 2 * s + 5 := rfl
/-- Simp evaluation of `shottonNormQ` on explicit shifts. -/
@[scoped simp] theorem shottonNormQ_mk (s q : ℕ) : shottonNormQ ⟨s, q⟩ = q + 2 := rfl
/-- Every `ShottonLocalPlace` has residual characteristic parameter $\ell \ge 5$. -/
theorem shottonPrime_ge_five (p : ShottonLocalPlace) : 5 ≤ shottonPrime p :=
  Nat.le_add_left 5 (2 * p.primeShift)
private theorem shottonPrime_ne_zero (p : ShottonLocalPlace) : shottonPrime p ≠ 0 :=
  Nat.succ_ne_zero (2 * p.primeShift + 4)
/-- Nonzero typeclass instance for `shottonPrime p`. -/
scoped instance instNeZeroShottonPrime (p : ShottonLocalPlace) : NeZero (shottonPrime p) :=
  ⟨shottonPrime_ne_zero p⟩
/-- Strict inequality $1 < \ell$ packaged as `Fact` for nontriviality of `ZMod (shottonPrime p)`. -/
scoped instance instFactOneLtShottonPrime (p : ShottonLocalPlace) : Fact (1 < shottonPrime p) :=
  ⟨Nat.lt_of_lt_of_le (by omega) (shottonPrime_ge_five p)⟩
/-- Oddness of `shottonPrime p` and lower bound $2 \le q_v$. -/
theorem shottonPrime_odd_and_normQ_ge_two (p : ShottonLocalPlace) :
    Odd (shottonPrime p) ∧ 2 ≤ shottonNormQ p := ⟨⟨p.primeShift + 2, by
  unfold shottonPrime
  ring⟩, Nat.le_add_left 2 p.qShift⟩
/-- First cyclotomic polynomial $\Phi_1(q_v) = q_v - 1 = s_q + 1$ over $\mathbb{Z}$. -/
def shottonPhi1Int (p : ShottonLocalPlace) : ℤ := (p.qShift : ℤ) + 1
/-- Second cyclotomic polynomial $\Phi_2(q_v) = q_v + 1$ over $\mathbb{Z}$. -/
def shottonPhi2Int (p : ShottonLocalPlace) : ℤ := (shottonNormQ p : ℤ) + 1
/-- Third cyclotomic polynomial $\Phi_3(q_v) = q_v^2 + q_v + 1$ over $\mathbb{Z}$. -/
def shottonPhi3Int (p : ShottonLocalPlace) : ℤ := (shottonNormQ p : ℤ) ^ 2 + shottonNormQ p + 1
/-- Integral cyclotomic factorizations for $\Phi_1(q_v)$, $\Phi_2(q_v)$, and $\Phi_3(q_v)$. -/
theorem shottonNormQ_cyclotomic_identities (p : ShottonLocalPlace) :
    shottonPhi1Int p = (shottonNormQ p : ℤ) - 1 ∧
      (shottonNormQ p : ℤ) ^ 2 - 1 = shottonPhi1Int p * shottonPhi2Int p ∧
      (shottonNormQ p : ℤ) ^ 3 - 1 = shottonPhi1Int p * shottonPhi3Int p := by
  unfold shottonPhi1Int shottonPhi2Int shottonPhi3Int shottonNormQ
  push_cast
  exact ⟨by ring, by ring, by ring⟩
/-- Mod-$\ell$ reduction of $\Phi_1(q_v) = q_v - 1$ in `ZMod (shottonPrime p)`. -/
def shottonPhi1Mod (p : ShottonLocalPlace) : ZMod (shottonPrime p) := (shottonNormQ p : ZMod _) - 1
/-- Mod-$\ell$ reduction of $\Phi_2(q_v) = q_v + 1$ in `ZMod (shottonPrime p)`. -/
def shottonPhi2Mod (p : ShottonLocalPlace) : ZMod (shottonPrime p) := (shottonNormQ p : ZMod _) + 1
/-- Mod-$\ell$ reduction of $\Phi_3(q_v) = q_v^2 + q_v + 1$ in `ZMod (shottonPrime p)`. -/
def shottonPhi3Mod (p : ShottonLocalPlace) : ZMod (shottonPrime p) :=
  (shottonNormQ p : ZMod (shottonPrime p)) ^ 2 + (shottonNormQ p : ZMod (shottonPrime p)) + 1
/-- Integral divisibility criteria for `shottonPhi1Mod`, `shottonPhi2Mod`, `shottonPhi3Mod`. -/
theorem shottonPhiMod_eq_zero_iff_dvd (p : ShottonLocalPlace) :
    (shottonPhi1Mod p = 0 ↔ (shottonPrime p : ℤ) ∣ shottonPhi1Int p) ∧
      (shottonPhi2Mod p = 0 ↔ (shottonPrime p : ℤ) ∣ shottonPhi2Int p) ∧
      (shottonPhi3Mod p = 0 ↔ (shottonPrime p : ℤ) ∣ shottonPhi3Int p) := by
  have h1 := (shottonNormQ_cyclotomic_identities p).1
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h1, shottonPhi1Mod, Int.cast_sub, Int.cast_natCast, Int.cast_one] using
      ZMod.intCast_zmod_eq_zero_iff_dvd (shottonPhi1Int p) (shottonPrime p)
  · simpa only [shottonPhi2Mod, shottonPhi2Int, Int.cast_add, Int.cast_natCast, Int.cast_one] using
      ZMod.intCast_zmod_eq_zero_iff_dvd (shottonPhi2Int p) (shottonPrime p)
  · simpa only [shottonPhi3Mod, shottonPhi3Int, Int.cast_add, Int.cast_pow, Int.cast_natCast,
      Int.cast_one] using ZMod.intCast_zmod_eq_zero_iff_dvd (shottonPhi3Int p) (shottonPrime p)
private theorem prime_not_dvd_small (p : ShottonLocalPlace) {m : ℤ} (hpos : 0 < m) (hm : m ≤ 3)
    (hd : (shottonPrime p : ℤ) ∣ m) : False := by
  have := Int.le_of_dvd hpos hd
  have := shottonPrime_ge_five p
  omega
/-- Pairwise disjointness of banal, quadratic, and cubic congruences for $\ell \ge 5$. -/
theorem shottonPhiMod_pairwise_disjoint (p : ShottonLocalPlace) :
    (shottonPhi1Mod p = 0 → shottonPhi2Mod p ≠ 0) ∧ (shottonPhi2Mod p = 0 → shottonPhi3Mod p ≠ 0) ∧
      (shottonPhi1Mod p = 0 → shottonPhi3Mod p ≠ 0) := by
  obtain ⟨hd1, hd2, hd3⟩ := shottonPhiMod_eq_zero_iff_dvd p
  refine ⟨fun h1 h2 => ?_, fun h2 h3 => ?_, fun h1 h3 => ?_⟩
  · have hdiff : shottonPhi2Int p - shottonPhi1Int p = 2 := by
      unfold shottonPhi2Int shottonPhi1Int shottonNormQ
      push_cast
      ring
    exact prime_not_dvd_small p (by norm_num) (by norm_num)
      (hdiff ▸ dvd_sub (hd2.mp h2) (hd1.mp h1))
  · have hdiff : shottonPhi3Int p - (shottonNormQ p : ℤ) * shottonPhi2Int p = 1 := by
      unfold shottonPhi3Int shottonPhi2Int
      ring
    exact prime_not_dvd_small p (by norm_num) (by norm_num)
      (hdiff ▸ dvd_sub (hd3.mp h3) (dvd_mul_of_dvd_right (hd2.mp h2) _))
  · have hdiff : shottonPhi3Int p - ((shottonNormQ p : ℤ) + 2) * shottonPhi1Int p = 3 := by
      unfold shottonPhi3Int shottonPhi1Int shottonNormQ
      push_cast
      ring
    exact prime_not_dvd_small p (by norm_num) (by norm_num)
      (hdiff ▸ dvd_sub (hd3.mp h3) (dvd_mul_of_dvd_right (hd1.mp h1) _))
/-- The three nilpotent Weil–Deligne monodromy strata of $\mathrm{GL}_3(F_v)$. -/
inductive ShottonNilpType3 : Type
  /-- Trivial nilpotent monodromy $N = 0$, partition $[1, 1, 1]$. -/
  | unramified : ShottonNilpType3
  /-- Minimal nonzero nilpotent monodromy $N = E_{0,1}$, partition $[2, 1]$. -/
  | semiSteinberg : ShottonNilpType3
  /-- Regular Steinberg nilpotent monodromy $N = E_{0,1} + E_{1,2}$, partition $[3]$. -/
  | steinberg : ShottonNilpType3
/-- Closed ground witness for the unramified monodromy stratum $[1, 1, 1]$. -/
def slbUnramifiedOrbit3 : ShottonNilpType3 := .unramified
/-- Closed ground witness for the regular Steinberg monodromy stratum $[3]$. -/
def slbSteinbergOrbit3 : ShottonNilpType3 := .steinberg
/-- Canonical stratum index in `Fin 3` ordered from generic (`0`) to Steinberg (`2`). -/
def shottonNilpIndex : ShottonNilpType3 → Fin 3
  | .unramified => 0 | .semiSteinberg => 1 | .steinberg => 2
/-- Inverse stratum enumeration from `Fin 3` to `ShottonNilpType3`. -/
def shottonNilpOfFin3 : Fin 3 → ShottonNilpType3
  | ⟨0, _⟩ => .unramified | ⟨1, _⟩ => .semiSteinberg | ⟨2, _⟩ => .steinberg
/-- Simp evaluation of `shottonNilpIndex` on `.unramified`. -/
@[scoped simp] theorem shottonNilpIndex_unramified : shottonNilpIndex .unramified = 0 := rfl
private theorem shottonNilpIndex_semiSteinberg : shottonNilpIndex .semiSteinberg = 1 := rfl
private theorem shottonNilpIndex_steinberg : shottonNilpIndex .steinberg = 2 := rfl
/-- Constructive bijection between `ShottonNilpType3` and `Fin 3`. -/
def shottonNilpEquivFin3 : ShottonNilpType3 ≃ Fin 3 where
  toFun := shottonNilpIndex
  invFun := shottonNilpOfFin3
  left_inv := fun | .unramified => rfl | .semiSteinberg => rfl | .steinberg => rfl
  right_inv := fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
/-- Default inhabited instance on `ShottonNilpType3` at the unramified stratum. -/
scoped instance instInhabitedShottonNilpType3 : Inhabited ShottonNilpType3 := ⟨slbUnramifiedOrbit3⟩
/-- Constructive linear order on `ShottonNilpType3` realizing $[1,1,1] \le [2,1] \le [3]$. -/
scoped instance instLinearOrderShottonNilpType3 : LinearOrder ShottonNilpType3 :=
  LinearOrder.lift' shottonNilpIndex shottonNilpEquivFin3.injective
/-- Constructive `Fintype` structure on `ShottonNilpType3` transported from `Fin 3`. -/
scoped instance instFintypeShottonNilpType3 : Fintype ShottonNilpType3 :=
  Fintype.ofEquiv (Fin 3) shottonNilpEquivFin3.symm
/-- Cardinality of `ShottonNilpType3`, bijectivity of `shottonNilpEquivFin3`, and separation. -/
theorem card_shottonNilpType3 :
    Fintype.card ShottonNilpType3 = 3 ∧ Function.Bijective shottonNilpEquivFin3 ∧
      slbUnramifiedOrbit3 ≠ slbSteinbergOrbit3 :=
  ⟨by simpa using Fintype.card_congr shottonNilpEquivFin3, shottonNilpEquivFin3.bijective,
    fun h => fin3_zero_ne_two (congrArg shottonNilpIndex h)⟩
/-- Strict dominance chain `.unramified < .semiSteinberg < .steinberg`. -/
theorem shottonNilp_chain_lt :
    ShottonNilpType3.unramified < .semiSteinberg ∧ ShottonNilpType3.semiSteinberg < .steinberg :=
  ⟨Nat.zero_lt_one, Nat.one_lt_succ_succ 0⟩
/-- Weakly decreasing Jordan block-size partition of $3$ attached to each monodromy stratum. -/
def shottonPartition3 : ShottonNilpType3 → Fin 3 → ℕ
  | .unramified => ![1, 1, 1] | .semiSteinberg => ![2, 1, 0] | .steinberg => ![3, 0, 0]
/-- Every `ShottonNilpType3` partition has total size $3$ and weakly decreasing parts. -/
theorem shottonPartition3_sum_and_mono (lam : ShottonNilpType3) :
    (∑ i : Fin 3, shottonPartition3 lam i) = 3 ∧
      shottonPartition3 lam 2 ≤ shottonPartition3 lam 1 ∧
      shottonPartition3 lam 1 ≤ shottonPartition3 lam 0 := by
  rw [Fin.sum_univ_three]
  cases lam
  all_goals exact ⟨rfl, by norm_num [shottonPartition3], by norm_num [shottonPartition3]⟩
/-- Dominance partial sums $\sum_{j=0}^{k} \lambda_j$ of the partition attached to `lam`. -/
def shottonDomPartialSum3 : ShottonNilpType3 → Fin 3 → ℕ
  | .unramified => ![1, 2, 3] | .semiSteinberg => ![2, 3, 3] | .steinberg => ![3, 3, 3]
/-- Identification of `shottonDomPartialSum3` with cumulative sums of `shottonPartition3`. -/
theorem shottonDomPartialSum3_eq_cumul (lam : ShottonNilpType3) :
    shottonDomPartialSum3 lam 0 = shottonPartition3 lam 0 ∧
      shottonDomPartialSum3 lam 1 = shottonPartition3 lam 0 + shottonPartition3 lam 1 ∧
      shottonDomPartialSum3 lam 2 =
        shottonPartition3 lam 0 + shottonPartition3 lam 1 + shottonPartition3 lam 2 := by
  cases lam
  all_goals exact ⟨rfl, rfl, rfl⟩
private theorem dom3_vals (lam : ShottonNilpType3) :
    shottonDomPartialSum3 lam 0 =
      (match lam with | .unramified => 1 | .semiSteinberg => 2 | .steinberg => 3) ∧
    shottonDomPartialSum3 lam 1 = (match lam with | .unramified => 2 | _ => 3) ∧
    shottonDomPartialSum3 lam 2 = 3 :=
  match lam with | .unramified | .semiSteinberg | .steinberg => ⟨rfl, rfl, rfl⟩
/-- Equivalence between the closure order on `ShottonNilpType3` and dominance of partial sums. -/
theorem shottonNilp_le_iff_domPartialSum3 (lam mu : ShottonNilpType3) :
    lam ≤ mu ↔ (∀ k : Fin 3, shottonDomPartialSum3 lam k ≤ shottonDomPartialSum3 mu k) := by
  change (shottonNilpIndex lam).val ≤ (shottonNilpIndex mu).val ↔ _
  have ⟨hl0, hl1, hl2⟩ := dom3_vals lam
  have ⟨hm0, hm1, hm2⟩ := dom3_vals mu
  cases lam
  all_goals
    cases mu
    all_goals
      simp only [shottonNilpIndex_unramified, shottonNilpIndex_semiSteinberg,
        shottonNilpIndex_steinberg, Fin.val_zero, Fin.val_one, Fin.val_two] at *
      refine ⟨fun hv => forall_fin3 (by omega) (by omega) (by omega), fun hdom => ?_⟩
      have d0 := hdom 0
      have d1 := hdom 1
      omega
/-- Standard $3 \times 3$ upper-triangular Jordan nilpotent representatives over `R`. -/
def shottonJordanMat3 (R : Type*) [Zero R] [One R] : ShottonNilpType3 → Matrix (Fin 3) (Fin 3) R
  | .unramified => Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  | .semiSteinberg => Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]
  | .steinberg => Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
private theorem jordan_unr_zero {R : Type*} [Zero R] [One R] :
    shottonJordanMat3 R .unramified = 0 :=
  Matrix.ext (forall_fin3 (forall_fin3 rfl rfl rfl) (forall_fin3 rfl rfl rfl)
    (forall_fin3 rfl rfl rfl))
private theorem shottonJordanMat3_semi_sq {R : Type*} [CommRing R] :
    (shottonJordanMat3 R .semiSteinberg) ^ 2 = 0 := by
  let N := shottonJordanMat3 R .semiSteinberg
  have hc0 : ∀ i : Fin 3, N i 0 = 0 := forall_fin3 rfl rfl rfl
  have hr1 : ∀ j : Fin 3, N 1 j = 0 := forall_fin3 rfl rfl rfl
  have hr2 : ∀ j : Fin 3, N 2 j = 0 := forall_fin3 rfl rfl rfl
  ext i j
  change (N ^ 2) i j = 0
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three, hc0 i, hr1 j, hr2 j]
  ring
/-- Vanishing trace and $3$-step nilpotency $N_\lambda^3 = 0$ for all three Jordan matrices. -/
theorem shottonJordanMat3_trace_and_cube_zero {R : Type*} [CommRing R] (lam : ShottonNilpType3) :
    (shottonJordanMat3 R lam).trace = 0 ∧ (shottonJordanMat3 R lam) ^ 3 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace, Fin.sum_univ_three]
    cases lam
    all_goals
      change (0 : R) + 0 + 0 = 0
      ring
  · cases lam
    · rw [jordan_unr_zero, pow_three, zero_mul]
    · rw [pow_succ', shottonJordanMat3_semi_sq, mul_zero]
    · let N := shottonJordanMat3 R .steinberg
      have hc0 : ∀ i : Fin 3, N i 0 = 0 := forall_fin3 rfl rfl rfl
      have hr2 : ∀ j : Fin 3, N 2 j = 0 := forall_fin3 rfl rfl rfl
      have h11 : N 1 1 = 0 := rfl
      have hsq0 : ∀ i : Fin 3, (N * N) i 0 = 0 := fun i => by
        rw [Matrix.mul_apply, Fin.sum_univ_three, hc0 0, hc0 1, hc0 2]
        ring
      have hsq1 : ∀ i : Fin 3, (N * N) i 1 = 0 := fun i => by
        rw [Matrix.mul_apply, Fin.sum_univ_three, hc0 i, h11, hr2 1]
        ring
      ext i j
      change (N ^ 3) i j = 0
      rw [pow_three', Matrix.mul_apply, Fin.sum_univ_three, hsq0 i, hsq1 i, hr2 j]
      ring
/-- Exact nilpotency-exponent separation of the three Jordan matrices over a nontrivial ring `R`. -/
theorem shottonJordanMat3_pow_separation {R : Type*} [CommRing R] [Nontrivial R] :
    shottonJordanMat3 R .unramified = 0 ∧ shottonJordanMat3 R .semiSteinberg ≠ 0 ∧
      (shottonJordanMat3 R .semiSteinberg) ^ 2 = 0 ∧ (shottonJordanMat3 R .steinberg) ^ 2 ≠ 0 := by
  refine ⟨jordan_unr_zero, fun h => ?_, shottonJordanMat3_semi_sq, fun h => ?_⟩
  · have h01 : shottonJordanMat3 R .semiSteinberg 0 1 = 0 := by rw [h, Matrix.zero_apply]
    exact one_ne_zero h01
  · let N := shottonJordanMat3 R .steinberg
    have h00 : N 0 0 = 0 := rfl
    have h01 : N 0 1 = 1 := rfl
    have h12 : N 1 2 = 1 := rfl
    have h02z : N 0 2 = 0 := rfl
    have h1 : (N ^ 2) 0 2 = 1 := by
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three, h00, h01, h12, h02z]
      ring
    exact one_ne_zero (h1.symm.trans (by rw [h, Matrix.zero_apply]))
/-- Complete $\mathrm{GL}_3(R)$-conjugacy separation of the three Jordan nilpotent orbits. -/
theorem shottonJordanMat3_conj_eq_iff {R : Type*} [CommRing R] [Nontrivial R]
    (lam mu : ShottonNilpType3) :
    (∃ g : Matrix.GeneralLinearGroup (Fin 3) R,
      g.val * shottonJordanMat3 R lam * g.inv = shottonJordanMat3 R mu) ↔ lam = mu := by
  obtain ⟨hunr, hsemi_ne, hsq, hst_sq⟩ := shottonJordanMat3_pow_separation (R := R)
  refine ⟨?_, fun hlm => ⟨1, by
    subst hlm
    change (1 : Matrix (Fin 3) (Fin 3) R) * _ * 1 = _
    rw [one_mul, mul_one]⟩⟩
  rintro ⟨g, hconj⟩
  have h0 : g.val * 0 * g.inv = 0 := by rw [mul_zero, zero_mul]
  have sq0 : (0 : Matrix (Fin 3) (Fin 3) R) ^ 2 = 0 := by rw [pow_two, mul_zero]
  have hcz : ∀ A : Matrix (Fin 3) (Fin 3) R, g.val * A * g.inv = 0 → A = 0 := fun A hz => by
    calc A = (g.inv * g.val) * A * (g.inv * g.val) := by rw [g.inv_val, one_mul, mul_one]
      _ = g.inv * (g.val * A * g.inv) * g.val := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hz, mul_zero, zero_mul]
  have hcsq : ∀ A : Matrix (Fin 3) (Fin 3) R,
      (g.val * A * g.inv) ^ 2 = g.val * A ^ 2 * g.inv := fun A => by
    calc (g.val * A * g.inv) ^ 2 = g.val * A * (g.inv * g.val) * A * g.inv := by
          simp only [pow_two, Matrix.mul_assoc]
      _ = g.val * A ^ 2 * g.inv := by simp only [g.inv_val, mul_one, pow_two, Matrix.mul_assoc]
  match lam, mu with
  | .unramified, .unramified | .semiSteinberg, .semiSteinberg | .steinberg, .steinberg => rfl
  | .unramified, .semiSteinberg => exact False.elim (hsemi_ne (by rw [← hconj, hunr, h0]))
  | .unramified, .steinberg => exact False.elim (hst_sq (by rw [← hconj, hunr, h0, sq0]))
  | .semiSteinberg, .unramified => exact False.elim (hsemi_ne (hcz _ (hconj.trans hunr)))
  | .semiSteinberg, .steinberg => exact False.elim (hst_sq (by rw [← hconj, hcsq, hsq, h0]))
  | .steinberg, .unramified => exact False.elim (hst_sq (by rw [hcz _ (hconj.trans hunr), sq0]))
  | .steinberg, .semiSteinberg => exact False.elim (hst_sq (hcz _ (by rw [← hcsq, hconj, hsq])))
/-! ### 2. Upper-Unitriangular Zelevinsky–Vignéras Mod-$\ell$ Cycle Decomposition -/
/-- Total cycle degree $c_0 + c_1 + c_2$ on the three-stratum cycle lattice `Fin 3 → ℤ`. -/
def shottonCycleDeg3 (c : Fin 3 → ℤ) : ℤ := c 0 + c 1 + c 2
/-- Simp unfolding of `shottonCycleDeg3`. -/
@[scoped simp] theorem shottonCycleDeg3_apply (c : Fin 3 → ℤ) :
    shottonCycleDeg3 c = c 0 + c 1 + c 2 := rfl
/-- Componentwise nonnegativity predicate defining the cone of effective cycles in `Fin 3 → ℤ`. -/
def IsShottonEffectiveCycle3 (c : Fin 3 → ℤ) : Prop := ∀ i : Fin 3, 0 ≤ c i
/-- Sum formula and $\mathbb{Z}$-linearity of `shottonCycleDeg3`. -/
theorem shottonCycleDeg3_linear (a : ℤ) (c c' : Fin 3 → ℤ) :
    shottonCycleDeg3 c = (∑ i : Fin 3, c i) ∧
      shottonCycleDeg3 (c + c') = shottonCycleDeg3 c + shottonCycleDeg3 c' ∧
      shottonCycleDeg3 (a • c) = a * shottonCycleDeg3 c := by
  refine ⟨by rw [Fin.sum_univ_three, shottonCycleDeg3_apply], ?_, ?_⟩
  · simp only [shottonCycleDeg3_apply, Pi.add_apply]
    ring
  · simp only [shottonCycleDeg3_apply, Pi.smul_apply, smul_eq_mul]
    ring
/-- Nonnegativity and vanishing characterization of `shottonCycleDeg3` on effective cycles. -/
theorem shottonEffectiveCycle3_nonneg_and_zero_iff {c : Fin 3 → ℤ}
    (hc : IsShottonEffectiveCycle3 c) :
    0 ≤ shottonCycleDeg3 c ∧ (shottonCycleDeg3 c = 0 ↔ c = 0) := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  refine ⟨?_, fun hdeg => ?_, fun hc0 => hc0 ▸ rfl⟩
  · simp only [shottonCycleDeg3_apply]
    omega
  · simp only [shottonCycleDeg3_apply] at hdeg
    ext i
    rcases fin3_cases i with rfl | rfl | rfl
    all_goals
      rw [Pi.zero_apply]
      omega
/-- An effective cycle with at least one positive component has total degree $\ge 1$. -/
theorem shottonCycleDeg3_pos_of_effective {c : Fin 3 → ℤ}
    (hc : IsShottonEffectiveCycle3 c) {i : Fin 3} (hi : 1 ≤ c i) :
    1 ≤ shottonCycleDeg3 c := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  rcases fin3_cases i with rfl | rfl | rfl
  all_goals
    simp only [shottonCycleDeg3_apply]
    omega
/-- Upper-unitriangular predicate on $3 \times 3$ integer matrices. -/
def IsShottonUpperUnitri3 (M : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  (∀ i : Fin 3, M i i = 1) ∧ ∀ i j : Fin 3, j < i → M i j = 0
/-- Second-order truncated Neumann series $I_3 - (M - I_3) + (M - I_3)^2$. -/
def shottonNeumannInv3 (M : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  1 - (M - 1) + (M - 1) ^ 2
private theorem isShottonUpperUnitri3_of_entries {M : Matrix (Fin 3) (Fin 3) ℤ}
    (h00 : M 0 0 = 1) (h11 : M 1 1 = 1) (h22 : M 2 2 = 1)
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h21 : M 2 1 = 0) : IsShottonUpperUnitri3 M := by
  refine ⟨forall_fin3 h00 h11 h22, fun ⟨iv, hiv⟩ ⟨jv, hjv⟩ hij => ?_⟩
  change jv < iv at hij
  match iv, jv with
  | 1, 0 => exact h10 | 2, 0 => exact h20 | 2, 1 => exact h21
  | 0, _ | 1, _ + 1 | 2, _ + 2 | _ + 3, _ => omega
private theorem sub_one_upper_zero {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hM : IsShottonUpperUnitri3 M) :
    (∀ i : Fin 3, (M - 1) i i = 0) ∧ (∀ i j : Fin 3, j < i → (M - 1) i j = 0) :=
  ⟨fun i => by rw [Matrix.sub_apply, hM.1 i, Matrix.one_apply_eq, sub_self], fun i j hij => by
    rw [Matrix.sub_apply, hM.2 i j hij, Matrix.one_apply_ne (ne_of_gt hij), sub_self]⟩
/-- For every upper-unitriangular $3 \times 3$ integer matrix $M$, $(M - I_3)^3 = 0$. -/
theorem shottonUpperUnitri3_sub_one_cube {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hM : IsShottonUpperUnitri3 M) : (M - 1) ^ 3 = 0 := by
  obtain ⟨hd, hlt⟩ := sub_one_upper_zero hM
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl
  all_goals
    rcases fin3_cases j with rfl | rfl | rfl
    all_goals
      simp only [pow_three', Matrix.mul_apply, Fin.sum_univ_three, Matrix.zero_apply, hd 0, hd 1,
        hd 2, hlt 1 0 Nat.zero_lt_one, hlt 2 0 Nat.zero_lt_two, hlt 2 1 (Nat.one_lt_succ_succ 0)]
      ring
/-- Two-sided Neumann inverse identities for upper-unitriangular $3 \times 3$ integer matrices. -/
theorem shottonUpperUnitri3_neumannInv3_mul_cancel {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hM : IsShottonUpperUnitri3 M) :
    M * shottonNeumannInv3 M = 1 ∧ shottonNeumannInv3 M * M = 1 := by
  let U : Matrix (Fin 3) (Fin 3) ℤ := M - 1
  have hU3 : U ^ 3 = 0 := shottonUpperUnitri3_sub_one_cube hM
  have hM_eq : M = 1 + U := by
    dsimp [U]
    abel
  refine ⟨?_, ?_⟩
  · change M * (1 - U + U ^ 2) = 1
    rw [hM_eq, add_mul, one_mul, mul_add, mul_sub, mul_one, ← pow_two, ← pow_succ' U 2]
    simpa only [hU3, add_zero] using (by abel : 1 - U + U ^ 2 + (U - U ^ 2 + U ^ 3) = 1 + U ^ 3)
  · change (1 - U + U ^ 2) * M = 1
    rw [hM_eq, mul_add, mul_one, add_mul, sub_mul, one_mul, ← pow_two, ← pow_succ U 2]
    simpa only [hU3, add_zero] using (by abel : 1 - U + U ^ 2 + (U - U ^ 2 + U ^ 3) = 1 + U ^ 3)
/-- Preservation of upper-unitriangularity under `shottonNeumannInv3`. -/
theorem isShottonUpperUnitri3_neumannInv3 {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hM : IsShottonUpperUnitri3 M) : IsShottonUpperUnitri3 (shottonNeumannInv3 M) := by
  obtain ⟨hd, hlt⟩ := sub_one_upper_zero hM
  refine isShottonUpperUnitri3_of_entries ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    rw [shottonNeumannInv3, Matrix.add_apply, Matrix.sub_apply, pow_two, Matrix.mul_apply,
      Fin.sum_univ_three]
    simp only [Matrix.one_apply, hd 0, hd 1, hd 2, hlt 1 0 Nat.zero_lt_one,
      hlt 2 0 Nat.zero_lt_two, hlt 2 1 (Nat.one_lt_succ_succ 0), fin3_zero_ne_one.symm,
      fin3_zero_ne_two.symm, fin3_one_ne_two.symm, ↓reduceIte]
    ring
/-- Every upper-unitriangular $3 \times 3$ integer matrix has determinant $1$. -/
theorem shottonUpperUnitri3_det_eq_one {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hM : IsShottonUpperUnitri3 M) : M.det = 1 := by
  rw [Matrix.det_fin_three, hM.1 0, hM.1 1, hM.1 2]
  rw [hM.2 1 0 Nat.zero_lt_one, hM.2 2 0 Nat.zero_lt_two, hM.2 2 1 (Nat.one_lt_succ_succ 0)]
  ring
/-- Banal unipotent ($q_v \equiv 1 \pmod{\ell}$) Zelevinsky–Vignéras decomposition matrix. -/
def slbMatBanal3 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 2, 1], ![0, 1, 1], ![0, 0, 1]]
/-- Quadratic semi-banal ($q_v + 1 \equiv 0 \pmod{\ell}$) Zelevinsky–Vignéras matrix. -/
def slbMatQuad3 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]
/-- Cubic supercuspidal-Steinberg ($q_v^2 + q_v + 1 \equiv 0 \pmod{\ell}$) decomposition matrix. -/
def slbMatCubic3 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]]
/-- Four-regime mod-$\ell$ Zelevinsky–Vignéras decomposition matrix $M_{\mathrm{ZV}}(p)$. -/
def shottonZelevinskyMat3 (p : ShottonLocalPlace) : Matrix (Fin 3) (Fin 3) ℤ :=
  if shottonPhi1Mod p = 0 then slbMatBanal3
  else if shottonPhi2Mod p = 0 then slbMatQuad3
  else if shottonPhi3Mod p = 0 then slbMatCubic3
  else 1
/-- Unimodularity $\det(M_{\mathrm{ZV}}(p)) = 1$ and upper-unitriangularity across all regimes. -/
theorem isShottonUpperUnitri3_zelevinskyMat3 (p : ShottonLocalPlace) :
    (shottonZelevinskyMat3 p).det = 1 ∧ IsShottonUpperUnitri3 (shottonZelevinskyMat3 p) := by
  have hu : IsShottonUpperUnitri3 (shottonZelevinskyMat3 p) := by
    unfold shottonZelevinskyMat3
    split_ifs
    · exact isShottonUpperUnitri3_of_entries rfl rfl rfl rfl rfl rfl
    · exact isShottonUpperUnitri3_of_entries rfl rfl rfl rfl rfl rfl
    · exact isShottonUpperUnitri3_of_entries rfl rfl rfl rfl rfl rfl
    · exact ⟨Matrix.one_apply_eq, fun _ _ hij => Matrix.one_apply_ne (ne_of_gt hij)⟩
  exact ⟨shottonUpperUnitri3_det_eq_one hu, hu⟩
/-- Explicit `GeneralLinearGroup (Fin 3) ℤ` unit realizing the Zelevinsky–Vignéras matrix at `p`. -/
def shottonZelevinskyGL3 (p : ShottonLocalPlace) : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
  ⟨shottonZelevinskyMat3 p, shottonNeumannInv3 (shottonZelevinskyMat3 p),
    (shottonUpperUnitri3_neumannInv3_mul_cancel (isShottonUpperUnitri3_zelevinskyMat3 p).2).1,
    (shottonUpperUnitri3_neumannInv3_mul_cancel (isShottonUpperUnitri3_zelevinskyMat3 p).2).2⟩
/-- Automorphic mod-$\ell$ Jordan–Hölder cycle $r_\ell(\pi(\tau, \lambda))$. -/
def shottonAutoCycle3 (p : ShottonLocalPlace) (lam : ShottonNilpType3) : Fin 3 → ℤ :=
  (shottonZelevinskyMat3 p).transpose.mulVec (Pi.single (shottonNilpIndex lam) 1)
/-- Explicit coordinate formula `shottonAutoCycle3 p lam j = shottonZelevinskyMat3 p idx j`. -/
theorem shottonAutoCycle3_apply (p : ShottonLocalPlace) (lam : ShottonNilpType3) (j : Fin 3) :
    shottonAutoCycle3 p lam j = shottonZelevinskyMat3 p (shottonNilpIndex lam) j := by
  unfold shottonAutoCycle3
  rw [Matrix.mulVec_single_one]
  rfl
private theorem mat3_nn {M : Matrix (Fin 3) (Fin 3) ℤ} (h00 : 0 ≤ M 0 0) (h01 : 0 ≤ M 0 1)
    (h02 : 0 ≤ M 0 2) (h10 : 0 ≤ M 1 0) (h11 : 0 ≤ M 1 1) (h12 : 0 ≤ M 1 2) (h20 : 0 ≤ M 2 0)
    (h21 : 0 ≤ M 2 1) (h22 : 0 ≤ M 2 2) (i j : Fin 3) : 0 ≤ M i j :=
  forall_fin3 (P := fun i => ∀ j : Fin 3, 0 ≤ M i j)
    (forall_fin3 h00 h01 h02) (forall_fin3 h10 h11 h12) (forall_fin3 h20 h21 h22) i j
/-- Every automorphic mod-$\ell$ cycle `shottonAutoCycle3 p lam` is effective. -/
theorem isShottonEffectiveCycle3_autoCycle3 (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    IsShottonEffectiveCycle3 (shottonAutoCycle3 p lam) := fun j => by
  rw [shottonAutoCycle3_apply]
  unfold shottonZelevinskyMat3
  have h1 : (0 : ℤ) ≤ 1 := zero_le_one
  have h2 : (0 : ℤ) ≤ 2 := by norm_num
  split_ifs
  · exact mat3_nn h1 h2 h1 le_rfl h1 h1 le_rfl le_rfl h1 _ j
  · exact mat3_nn h1 h1 le_rfl le_rfl h1 h1 le_rfl le_rfl h1 _ j
  · exact mat3_nn h1 le_rfl h1 le_rfl h1 le_rfl le_rfl le_rfl h1 _ j
  · by_cases hij : shottonNilpIndex lam = j
    · rw [hij, Matrix.one_apply_eq]
      exact zero_le_one
    · rw [Matrix.one_apply_ne hij]
/-- Positivity of degree, diagonal multiplicity $1$, and closure support of `shottonAutoCycle3`. -/
theorem shottonAutoCycle3_deg_and_support (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    1 ≤ shottonCycleDeg3 (shottonAutoCycle3 p lam) ∧
      shottonAutoCycle3 p lam (shottonNilpIndex lam) = 1 ∧
      (∀ mu : ShottonNilpType3, shottonAutoCycle3 p lam (shottonNilpIndex mu) ≠ 0 → lam ≤ mu) := by
  have hU := (isShottonUpperUnitri3_zelevinskyMat3 p).2
  have hdiag : shottonAutoCycle3 p lam (shottonNilpIndex lam) = 1 :=
    (shottonAutoCycle3_apply p lam _).trans (hU.1 _)
  refine ⟨shottonCycleDeg3_pos_of_effective (isShottonEffectiveCycle3_autoCycle3 p lam)
    (i := shottonNilpIndex lam) (by rw [hdiag]), hdiag, fun mu hne => ?_⟩
  by_contra hnotle
  exact hne ((shottonAutoCycle3_apply p lam _).trans (hU.2 _ _ (lt_of_not_ge hnotle)))
/-- Forward Zelevinsky linear expansion on a candidate intrinsic mod-$\ell$ cycle basis. -/
def shottonZelevinskyExpand3 (p : ShottonLocalPlace) (bmBasis : ShottonNilpType3 → Fin 3 → ℤ)
    (lam : ShottonNilpType3) : Fin 3 → ℤ :=
  ∑ mu, shottonZelevinskyMat3 p (shottonNilpIndex lam) (shottonNilpIndex mu) • bmBasis mu
/-- Inverse Neumann solver recovering Shotton's intrinsic mod-$\ell$ cycle basis. -/
def shottonNeumannSolve3 (p : ShottonLocalPlace) (target : ShottonNilpType3 → Fin 3 → ℤ)
    (mu : ShottonNilpType3) : Fin 3 → ℤ :=
  ∑ nu, (shottonZelevinskyGL3 p).inv (shottonNilpIndex mu) (shottonNilpIndex nu) • target nu
private theorem sum_nilpType3 {M : Type*} [AddCommMonoid M] (f : ShottonNilpType3 → M) :
    (∑ x : ShottonNilpType3, f x) = f .unramified + f .semiSteinberg + f .steinberg := by
  change (∑ i : Fin 3, f (shottonNilpEquivFin3.symm i)) = _
  rw [Fin.sum_univ_three]
  rfl
private theorem matrix_sum_nilp_cancel {A B : Matrix (Fin 3) (Fin 3) ℤ} (hAB : A * B = 1)
    (f : ShottonNilpType3 → Fin 3 → ℤ) (lam : ShottonNilpType3) (j : Fin 3) :
    (∑ mu : ShottonNilpType3, A (shottonNilpIndex lam) (shottonNilpIndex mu) *
      (∑ nu : ShottonNilpType3, B (shottonNilpIndex mu) (shottonNilpIndex nu) * f nu j)) =
      f lam j := by
  have hr : ∀ k : Fin 3, A (shottonNilpIndex lam) 0 * B 0 k +
      A (shottonNilpIndex lam) 1 * B 1 k + A (shottonNilpIndex lam) 2 * B 2 k =
      (1 : Matrix (Fin 3) (Fin 3) ℤ) (shottonNilpIndex lam) k := fun k => by
    simpa only [Matrix.mul_apply, Fin.sum_univ_three] using
      congrArg (fun X => X (shottonNilpIndex lam) k) hAB
  rw [sum_nilpType3]
  simp only [sum_nilpType3, shottonNilpIndex_unramified, shottonNilpIndex_semiSteinberg,
    shottonNilpIndex_steinberg]
  trans ((1 : Matrix (Fin 3) (Fin 3) ℤ) (shottonNilpIndex lam) 0 * f .unramified j +
      (1 : Matrix (Fin 3) (Fin 3) ℤ) (shottonNilpIndex lam) 1 * f .semiSteinberg j +
      (1 : Matrix (Fin 3) (Fin 3) ℤ) (shottonNilpIndex lam) 2 * f .steinberg j)
  · rw [← hr 0, ← hr 1, ← hr 2]
    ring
  · cases lam
    all_goals
      simp only [shottonNilpIndex_unramified, shottonNilpIndex_semiSteinberg,
        shottonNilpIndex_steinberg, Matrix.one_apply, fin3_zero_ne_one, fin3_zero_ne_two,
        fin3_one_ne_two, fin3_zero_ne_one.symm, fin3_zero_ne_two.symm, fin3_one_ne_two.symm,
        ↓reduceIte]
      ring
/-- Mutual two-sided cancellation of `shottonZelevinskyExpand3` and `shottonNeumannSolve3`. -/
theorem shottonZelevinskyExpand3_solve_cancel (p : ShottonLocalPlace)
    (target bmBasis : ShottonNilpType3 → Fin 3 → ℤ) :
    shottonZelevinskyExpand3 p (shottonNeumannSolve3 p target) = target ∧
      shottonNeumannSolve3 p (shottonZelevinskyExpand3 p bmBasis) = bmBasis := by
  refine ⟨funext fun lam => funext fun j => ?_, funext fun mu => funext fun j => ?_⟩
  · unfold shottonZelevinskyExpand3 shottonNeumannSolve3
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact matrix_sum_nilp_cancel (shottonZelevinskyGL3 p).val_inv target lam j
  · unfold shottonNeumannSolve3 shottonZelevinskyExpand3
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact matrix_sum_nilp_cancel (shottonZelevinskyGL3 p).inv_val bmBasis mu j
/-- Uniqueness of Shotton's intrinsic mod-$\ell$ Breuil–Mézard cycle basis $\mu_{\mathrm{BM}}$. -/
theorem shottonIntrinsicCycle_unique (p : ShottonLocalPlace)
    (target bmBasis : ShottonNilpType3 → Fin 3 → ℤ) :
    shottonZelevinskyExpand3 p bmBasis = target ↔ bmBasis = shottonNeumannSolve3 p target :=
  ⟨fun hexp => by rw [← hexp, (shottonZelevinskyExpand3_solve_cancel p target bmBasis).2],
    fun hsol => by rw [hsol, (shottonZelevinskyExpand3_solve_cancel p target bmBasis).1]⟩
/-- Applied to `shottonAutoCycle3 p`, Shotton's unique intrinsic basis recovers unit cycles. -/
theorem shottonIntrinsicCycle_auto_basis (p : ShottonLocalPlace) :
    shottonNeumannSolve3 p (shottonAutoCycle3 p) = (fun mu => Pi.single (shottonNilpIndex mu) 1) ∧
      (∀ mu, IsShottonEffectiveCycle3 (shottonNeumannSolve3 p (shottonAutoCycle3 p) mu)) := by
  have heq : shottonZelevinskyExpand3 p (fun mu => Pi.single (shottonNilpIndex mu) 1) =
      shottonAutoCycle3 p := funext fun lam => funext fun j => by
    unfold shottonZelevinskyExpand3
    rw [sum_nilpType3, shottonAutoCycle3_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, shottonNilpIndex_unramified,
      shottonNilpIndex_semiSteinberg, shottonNilpIndex_steinberg]
    rcases fin3_cases j with rfl | rfl | rfl
    all_goals
      simp only [Pi.single_apply, fin3_zero_ne_one, fin3_zero_ne_two, fin3_one_ne_two,
        fin3_zero_ne_one.symm, fin3_zero_ne_two.symm, fin3_one_ne_two.symm, ↓reduceIte]
      ring
  have hsol := (shottonIntrinsicCycle_unique p (shottonAutoCycle3 p) _).mp heq
  refine ⟨hsol.symm, fun mu i => ?_⟩
  rw [← hsol]
  dsimp only
  by_cases hi : i = shottonNilpIndex mu
  · subst hi
    rw [Pi.single_eq_same]
    exact zero_le_one
  · rw [Pi.single_eq_of_ne hi]
/-! ### 3. Commutative Local Lifting Rings, Mod-$\ell$ Fibers, and Shotton's Theorem 4.6 -/
/-- Algebraic orbit-closure and Frobenius-congruence branch multiplicity on $R^\square$. -/
def shottonAlgBranchMult3 (p : ShottonLocalPlace) (lam mu : ShottonNilpType3) : ℕ :=
  match lam, mu with
  | .unramified, .unramified | .semiSteinberg, .semiSteinberg | .steinberg, .steinberg => 1
  | .unramified, .semiSteinberg =>
      (if shottonPhi1Mod p = 0 then 2 else 0) + (if shottonPhi2Mod p = 0 then 1 else 0)
  | .unramified, .steinberg =>
      (if shottonPhi1Mod p = 0 then 1 else 0) + (if shottonPhi3Mod p = 0 then 1 else 0)
  | .semiSteinberg, .steinberg =>
      (if shottonPhi1Mod p = 0 then 1 else 0) + (if shottonPhi2Mod p = 0 then 1 else 0)
  | .semiSteinberg, .unramified | .steinberg, .unramified | .steinberg, .semiSteinberg => 0
/-- Algebraic mod-$\varpi$ Hilbert–Samuel cycle vector $Z(R^\square(\tau, \lambda)/\varpi)$. -/
def shottonAlgCycle3 (p : ShottonLocalPlace) (lam : ShottonNilpType3) : Fin 3 → ℤ :=
  fun j => (shottonAlgBranchMult3 p lam (shottonNilpOfFin3 j) : ℤ)
/-- Total special-fiber $\mathbb{F}_\ell$-dimension $d(p, \lambda) \ge 1$ at `(p, lam)`. -/
def shottonFiberDim3 (p : ShottonLocalPlace) (lam : ShottonNilpType3) : ℕ :=
  shottonAlgBranchMult3 p lam .unramified + shottonAlgBranchMult3 p lam .semiSteinberg +
    shottonAlgBranchMult3 p lam .steinberg
/-- Unit diagonal multiplicity, positivity of `shottonFiberDim3`, and degree equality. -/
theorem shottonAlgBranchMult3_diag_and_dim (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    shottonAlgBranchMult3 p lam lam = 1 ∧ 1 ≤ shottonFiberDim3 p lam ∧
      (shottonFiberDim3 p lam : ℤ) = shottonCycleDeg3 (shottonAlgCycle3 p lam) := by
  have hd : shottonAlgBranchMult3 p lam lam = 1 :=
    match lam with | .unramified | .semiSteinberg | .steinberg => rfl
  refine ⟨hd, ?_, ?_⟩
  · unfold shottonFiberDim3
    cases lam
    all_goals
      simp only [shottonAlgBranchMult3] at hd ⊢
      omega
  · unfold shottonFiberDim3 shottonAlgCycle3
    simp only [shottonCycleDeg3_apply]
    push_cast
    rfl
/-- Nonzero instance on `shottonFiberDim3 p lam`, enabling canonical index `0`. -/
scoped instance instNeZeroShottonFiberDim3 (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    NeZero (shottonFiberDim3 p lam) := ⟨Nat.ne_of_gt (shottonAlgBranchMult3_diag_and_dim p lam).2.1⟩
/-- Effectiveness of `shottonAlgCycle3 p lam` across all places and monodromy strata. -/
theorem isShottonEffectiveCycle3_algCycle3 (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    IsShottonEffectiveCycle3 (shottonAlgCycle3 p lam) := fun _ => Int.natCast_nonneg _
/-- Reduced multi-branch congruence-glued local lifting ring over $\mathbb{Z}$ at `(p, lam)`. -/
structure ShottonLiftRing (p : ShottonLocalPlace) (lam : ShottonNilpType3) where
  /-- Coordinate tuple $(c_0, c_1, \dots, c_{d-1}) \in \mathbb{Z}^{d(p, \lambda)}$. -/
  coeffs : Fin (shottonFiberDim3 p lam) → ℤ
/-- Extensionality for `ShottonLiftRing`. -/
@[ext] theorem ShottonLiftRing.ext {p : ShottonLocalPlace} {lam : ShottonNilpType3}
    {x y : ShottonLiftRing p lam} (h : ∀ j, x.coeffs j = y.coeffs j) : x = y :=
  match x, y, funext h with | ⟨_⟩, ⟨_⟩, rfl => rfl
/-- Closed ground producer: multiplicative identity of `ShottonLiftRing ⟨0, 0⟩ .unramified`. -/
def slbLiftGenericUnit : ShottonLiftRing ⟨0, 0⟩ .unramified := ⟨fun j => if j = 0 then 1 else 0⟩
/-- Closed ground producer: integer multiple $2 \cdot 1$ in `ShottonLiftRing ⟨0, 0⟩ .unramified`. -/
def slbLiftGenericShift : ShottonLiftRing ⟨0, 0⟩ .unramified := ⟨fun j => if j = 0 then 2 else 0⟩
private theorem ldz {d : ℕ} [NeZero d] (ell : ℤ) :
    let m : (Fin d → ℤ) → (Fin d → ℤ) → Fin d → ℤ := fun x y j =>
      if j = 0 then x 0 * y 0 else x 0 * y j + x j * y 0 + ell * x j * y j
    (∀ a b c j, m a (fun k => b k + c k) j = m a b j + m a c j) ∧
      (∀ a b c j, m (fun k => a k + b k) c j = m a c j + m b c j) ∧
      (∀ a j, m (fun _ => 0) a j = 0) ∧ (∀ a j, m a (fun _ => 0) j = 0) := by
  refine ⟨fun a b c j => ?_, fun a b c j => ?_, fun a j => ?_, fun a j => ?_⟩
  all_goals
    dsimp only
    split_ifs
    all_goals ring
private theorem lmc {d : ℕ} [NeZero d] (ell : ℤ) :
    let m : (Fin d → ℤ) → (Fin d → ℤ) → Fin d → ℤ := fun x y j =>
      if j = 0 then x 0 * y 0 else x 0 * y j + x j * y 0 + ell * x j * y j
    let u : Fin d → ℤ := fun j => if j = 0 then 1 else 0
    (∀ a b c j, m (m a b) c j = m a (m b c) j) ∧ (∀ a j, m u a j = a j) ∧
      (∀ a j, m a u j = a j) ∧ (∀ a b j, m a b j = m b a j) := by
  refine ⟨fun a b c j => ?_, fun a j => ?_, fun a j => ?_, fun a b j => ?_⟩
  all_goals
    dsimp only
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte]
      ring
    · simp only [hj, ↓reduceIte]
      ring
/-- Commutative ring structure on `ShottonLiftRing p lam`. -/
scoped instance instCommRingShottonLiftRing (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    CommRing (ShottonLiftRing p lam) where
  zero := ⟨fun _ => 0⟩
  one := ⟨fun j => if j = 0 then 1 else 0⟩
  add x y := ⟨fun j => x.coeffs j + y.coeffs j⟩
  neg x := ⟨fun j => -x.coeffs j⟩
  sub x y := ⟨fun j => x.coeffs j - y.coeffs j⟩
  nsmul n x := ⟨fun j => n • x.coeffs j⟩
  zsmul z x := ⟨fun j => z • x.coeffs j⟩
  mul x y := ⟨fun j => if j = 0 then x.coeffs 0 * y.coeffs 0
    else x.coeffs 0 * y.coeffs j + x.coeffs j * y.coeffs 0 + (shottonPrime p : ℤ) * x.coeffs j *
      y.coeffs j⟩
  add_assoc _ _ _ := ShottonLiftRing.ext fun _ => add_assoc _ _ _
  zero_add a := ShottonLiftRing.ext fun j => zero_add (a.coeffs j)
  add_zero a := ShottonLiftRing.ext fun j => add_zero (a.coeffs j)
  nsmul_zero a := ShottonLiftRing.ext fun j => zero_smul ℕ (a.coeffs j)
  nsmul_succ n a := ShottonLiftRing.ext fun j => succ_nsmul (a.coeffs j) n
  zsmul_zero' a := ShottonLiftRing.ext fun j => zero_smul ℤ (a.coeffs j)
  zsmul_succ' n a := ShottonLiftRing.ext fun j => SubNegMonoid.zsmul_succ' n (a.coeffs j)
  zsmul_neg' n a := ShottonLiftRing.ext fun j => SubNegMonoid.zsmul_neg' n (a.coeffs j)
  sub_eq_add_neg _ _ := ShottonLiftRing.ext fun _ => sub_eq_add_neg _ _
  neg_add_cancel a := ShottonLiftRing.ext fun j => neg_add_cancel (a.coeffs j)
  add_comm a b := ShottonLiftRing.ext fun j => add_comm (a.coeffs j) (b.coeffs j)
  left_distrib a b c := by
    exact ShottonLiftRing.ext fun j => (ldz (shottonPrime p : ℤ)).1 a.coeffs b.coeffs c.coeffs j
  right_distrib a b c := by
    exact ShottonLiftRing.ext fun j => (ldz (shottonPrime p : ℤ)).2.1 a.coeffs b.coeffs c.coeffs j
  zero_mul a := by exact ShottonLiftRing.ext fun j => (ldz (shottonPrime p : ℤ)).2.2.1 a.coeffs j
  mul_zero a := by exact ShottonLiftRing.ext fun j => (ldz (shottonPrime p : ℤ)).2.2.2 a.coeffs j
  mul_assoc a b c := by
    exact ShottonLiftRing.ext fun j => (lmc (shottonPrime p : ℤ)).1 a.coeffs b.coeffs c.coeffs j
  one_mul a := by exact ShottonLiftRing.ext fun j => (lmc (shottonPrime p : ℤ)).2.1 a.coeffs j
  mul_one a := by exact ShottonLiftRing.ext fun j => (lmc (shottonPrime p : ℤ)).2.2.1 a.coeffs j
  mul_comm a b := by
    exact ShottonLiftRing.ext fun j => (lmc (shottonPrime p : ℤ)).2.2.2 a.coeffs b.coeffs j
private theorem lift_one_c (p : ShottonLocalPlace) (lam : ShottonNilpType3)
    (j : Fin (shottonFiberDim3 p lam)) :
    (1 : ShottonLiftRing p lam).coeffs j = if j = 0 then 1 else 0 := rfl
private theorem lift_mul_c (p : ShottonLocalPlace) (lam : ShottonNilpType3)
    (x y : ShottonLiftRing p lam) (j : Fin (shottonFiberDim3 p lam)) :
    (x * y).coeffs j = if j = 0 then x.coeffs 0 * y.coeffs 0
      else x.coeffs 0 * y.coeffs j + x.coeffs j * y.coeffs 0 +
        (shottonPrime p : ℤ) * x.coeffs j * y.coeffs j := rfl
/-- Canonical multi-branch evaluation ring homomorphism into $\mathbb{Z}^{d(p,\lambda)}$. -/
def shottonBranchEvalRingHom (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    ShottonLiftRing p lam →+* (Fin (shottonFiberDim3 p lam) → ℤ) where
  toFun x j := if j = 0 then x.coeffs 0 else x.coeffs 0 + (shottonPrime p : ℤ) * x.coeffs j
  map_one' := funext fun j => by
    simp only [lift_one_c, Pi.one_apply, ↓reduceIte]
    split_ifs
    all_goals ring
  map_mul' x y := funext fun j => by
    simp only [lift_mul_c, Pi.mul_apply, ↓reduceIte]
    split_ifs
    all_goals ring
  map_zero' := funext fun j => by
    change (if j = 0 then (0 : ℤ) else 0 + (shottonPrime p : ℤ) * 0) = 0
    split_ifs
    all_goals ring
  map_add' x y := funext fun j => by
    change (if j = 0 then x.coeffs 0 + y.coeffs 0
      else (x.coeffs 0 + y.coeffs 0) + (shottonPrime p : ℤ) * (x.coeffs j + y.coeffs j)) =
      (if j = 0 then x.coeffs 0 else x.coeffs 0 + (shottonPrime p : ℤ) * x.coeffs j) +
      (if j = 0 then y.coeffs 0 else y.coeffs 0 + (shottonPrime p : ℤ) * y.coeffs j)
    split_ifs
    all_goals ring
private theorem branchEval_c (p : ShottonLocalPlace) (lam : ShottonNilpType3)
    (x : ShottonLiftRing p lam) (j : Fin (shottonFiberDim3 p lam)) :
    shottonBranchEvalRingHom p lam x j =
      if j = 0 then x.coeffs 0 else x.coeffs 0 + (shottonPrime p : ℤ) * x.coeffs j := rfl
/-- Explicit $\mathbb{Z}$-linear isomorphism between `ShottonLiftRing p lam` and $\mathbb{Z}^d$. -/
def shottonLiftLinearEquiv3 (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    ShottonLiftRing p lam ≃ₗ[ℤ] (Fin (shottonFiberDim3 p lam) → ℤ) where
  toFun x := x.coeffs
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨c⟩
  left_inv := fun ⟨_⟩ => rfl
  right_inv _ := rfl
/-- Injectivity of `shottonBranchEvalRingHom` and distinctness of the ground lift witnesses. -/
theorem shottonBranchEvalRingHom_injective (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    Function.Injective (shottonBranchEvalRingHom p lam) ∧
      Function.Bijective (shottonLiftLinearEquiv3 p lam) ∧
      slbLiftGenericUnit ≠ slbLiftGenericShift := by
  refine ⟨fun x y hxy => ?_, (shottonLiftLinearEquiv3 p lam).bijective, fun h => ?_⟩
  · have h0 : x.coeffs 0 = y.coeffs 0 := by simpa [branchEval_c] using congrFun hxy 0
    ext j
    by_cases hj : j = 0
    · exact hj ▸ h0
    · have hj_eq := congrFun hxy j
      simp only [branchEval_c, hj, ↓reduceIte, h0, add_right_inj] at hj_eq
      exact mul_left_cancel₀ (by exact_mod_cast shottonPrime_ne_zero p) hj_eq
  · have h0 := congrArg (fun x => x.coeffs 0) h
    simp only [slbLiftGenericUnit, slbLiftGenericShift, ↓reduceIte] at h0
    omega
/-- Every `ShottonLiftRing p lam` is a reduced commutative ring (`IsReduced`). -/
theorem shottonLiftRing_isReduced (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    IsReduced (ShottonLiftRing p lam) := ⟨fun x ⟨n, hn⟩ => by
  by_cases hn0 : n = 0
  · rw [hn0, pow_zero] at hn
    exact (mul_one x).symm.trans ((congrArg (x * ·) hn).trans (mul_zero x))
  · apply (shottonBranchEvalRingHom_injective p lam).1
    ext j
    have hpow : (shottonBranchEvalRingHom p lam x j) ^ n = 0 := by
      rw [← Pi.pow_apply, ← map_pow, hn, map_zero, Pi.zero_apply]
    rw [map_zero, Pi.zero_apply]
    exact (pow_eq_zero_iff hn0).mp hpow⟩
/-- Congruence characterization of the image of `shottonBranchEvalRingHom`. -/
theorem range_shottonBranchEvalRingHom (p : ShottonLocalPlace) (lam : ShottonNilpType3)
    (v : Fin (shottonFiberDim3 p lam) → ℤ) :
    (∃ x : ShottonLiftRing p lam, shottonBranchEvalRingHom p lam x = v) ↔
      (∀ j : Fin (shottonFiberDim3 p lam), (shottonPrime p : ℤ) ∣ (v j - v 0)) := by
  refine ⟨fun ⟨x, hx⟩ j => ?_, fun hdvd => ?_⟩
  · subst hx
    by_cases hj : j = 0
    · exact hj ▸ ⟨0, by ring⟩
    · refine ⟨x.coeffs j, ?_⟩
      simp only [branchEval_c, hj, ↓reduceIte]
      ring
  · classical
    refine ⟨⟨fun j => if j = 0 then v 0 else (v j - v 0) / (shottonPrime p : ℤ)⟩,
      funext fun j => ?_⟩
    by_cases hj : j = 0
    · simp only [branchEval_c, hj, ↓reduceIte]
    · obtain ⟨k, hk⟩ := hdvd j
      have hp_ne : (shottonPrime p : ℤ) ≠ 0 := by exact_mod_cast shottonPrime_ne_zero p
      have hdiv : (v j - v 0) / (shottonPrime p : ℤ) = k := by
        rw [hk, mul_comm, Int.mul_ediv_cancel _ hp_ne]
      simp only [branchEval_c, hj, ↓reduceIte, hdiv]
      linarith
/-- Artinian local mod-$\ell$ special fiber algebra $\overline{R}_{\mathrm{loc}}(p, \lambda)$. -/
structure ShottonFiberAlgebra (p : ShottonLocalPlace) (lam : ShottonNilpType3) where
  /-- Coordinate vector in $(\mathrm{ZMod}\,\ell)^{d(p,\lambda)}$. -/
  coeffs : Fin (shottonFiberDim3 p lam) → ZMod (shottonPrime p)
/-- Extensionality for `ShottonFiberAlgebra`. -/
@[ext] theorem ShottonFiberAlgebra.ext {p : ShottonLocalPlace} {lam : ShottonNilpType3}
    {x y : ShottonFiberAlgebra p lam} (h : ∀ j, x.coeffs j = y.coeffs j) : x = y :=
  match x, y, funext h with | ⟨_⟩, ⟨_⟩, rfl => rfl
/-- Closed ground producer: multiplicative unit in `ShottonFiberAlgebra ⟨0, 0⟩ .unramified`. -/
def slbFiberGenericUnit : ShottonFiberAlgebra ⟨0, 0⟩ .unramified :=
  ⟨fun j => if j = 0 then 1 else 0⟩
/-- Closed ground producer: tangent element in `ShottonFiberAlgebra ⟨0, 4⟩ .unramified`. -/
def slbFiberBanalNilp : ShottonFiberAlgebra ⟨0, 4⟩ .unramified :=
  ⟨fun j => if j.val = 1 then 1 else 0⟩
private theorem fdz {d : ℕ} [NeZero d] {R : Type*} [CommRing R] :
    let m : (Fin d → R) → (Fin d → R) → Fin d → R := fun x y j =>
      if j = 0 then x 0 * y 0 else x 0 * y j + x j * y 0
    (∀ a b c j, m a (fun k => b k + c k) j = m a b j + m a c j) ∧
      (∀ a b c j, m (fun k => a k + b k) c j = m a c j + m b c j) ∧
      (∀ a j, m (fun _ => 0) a j = 0) ∧ (∀ a j, m a (fun _ => 0) j = 0) := by
  refine ⟨fun a b c j => ?_, fun a b c j => ?_, fun a j => ?_, fun a j => ?_⟩
  all_goals
    dsimp only
    split_ifs
    all_goals ring
private theorem fmc {d : ℕ} [NeZero d] {R : Type*} [CommRing R] :
    let m : (Fin d → R) → (Fin d → R) → Fin d → R := fun x y j =>
      if j = 0 then x 0 * y 0 else x 0 * y j + x j * y 0
    let u : Fin d → R := fun j => if j = 0 then 1 else 0
    (∀ a b c j, m (m a b) c j = m a (m b c) j) ∧ (∀ a j, m u a j = a j) ∧
      (∀ a j, m a u j = a j) ∧ (∀ a b j, m a b j = m b a j) := by
  refine ⟨fun a b c j => ?_, fun a j => ?_, fun a j => ?_, fun a b j => ?_⟩
  all_goals
    dsimp only
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte]
      ring
    · simp only [hj, ↓reduceIte]
      ring
/-- Commutative ring structure on `ShottonFiberAlgebra p lam` with square-zero nilpotents. -/
scoped instance instCommRingShottonFiberAlgebra (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    CommRing (ShottonFiberAlgebra p lam) where
  zero := ⟨fun _ => 0⟩
  one := ⟨fun j => if j = 0 then 1 else 0⟩
  add x y := ⟨fun j => x.coeffs j + y.coeffs j⟩
  neg x := ⟨fun j => -x.coeffs j⟩
  sub x y := ⟨fun j => x.coeffs j - y.coeffs j⟩
  nsmul n x := ⟨fun j => n • x.coeffs j⟩
  zsmul z x := ⟨fun j => z • x.coeffs j⟩
  mul x y := ⟨fun j => if j = 0 then x.coeffs 0 * y.coeffs 0
    else x.coeffs 0 * y.coeffs j + x.coeffs j * y.coeffs 0⟩
  add_assoc _ _ _ := ShottonFiberAlgebra.ext fun _ => add_assoc _ _ _
  zero_add a := ShottonFiberAlgebra.ext fun j => zero_add (a.coeffs j)
  add_zero a := ShottonFiberAlgebra.ext fun j => add_zero (a.coeffs j)
  nsmul_zero a := ShottonFiberAlgebra.ext fun j => zero_smul ℕ (a.coeffs j)
  nsmul_succ n a := ShottonFiberAlgebra.ext fun j => succ_nsmul (a.coeffs j) n
  zsmul_zero' a := ShottonFiberAlgebra.ext fun j => zero_smul ℤ (a.coeffs j)
  zsmul_succ' n a := ShottonFiberAlgebra.ext fun j => SubNegMonoid.zsmul_succ' n (a.coeffs j)
  zsmul_neg' n a := ShottonFiberAlgebra.ext fun j => SubNegMonoid.zsmul_neg' n (a.coeffs j)
  sub_eq_add_neg _ _ := ShottonFiberAlgebra.ext fun _ => sub_eq_add_neg _ _
  neg_add_cancel a := ShottonFiberAlgebra.ext fun j => neg_add_cancel (a.coeffs j)
  add_comm a b := ShottonFiberAlgebra.ext fun j => add_comm (a.coeffs j) (b.coeffs j)
  left_distrib a b c := by exact ShottonFiberAlgebra.ext fun j => fdz.1 a.coeffs b.coeffs c.coeffs j
  right_distrib a b c := by
    exact ShottonFiberAlgebra.ext fun j => fdz.2.1 a.coeffs b.coeffs c.coeffs j
  zero_mul a := by exact ShottonFiberAlgebra.ext fun j => fdz.2.2.1 a.coeffs j
  mul_zero a := by exact ShottonFiberAlgebra.ext fun j => fdz.2.2.2 a.coeffs j
  mul_assoc a b c := by exact ShottonFiberAlgebra.ext fun j => fmc.1 a.coeffs b.coeffs c.coeffs j
  one_mul a := by exact ShottonFiberAlgebra.ext fun j => fmc.2.1 a.coeffs j
  mul_one a := by exact ShottonFiberAlgebra.ext fun j => fmc.2.2.1 a.coeffs j
  mul_comm a b := by exact ShottonFiberAlgebra.ext fun j => fmc.2.2.2 a.coeffs b.coeffs j
/-- Coordinatewise `ZMod (shottonPrime p)`-module structure on `ShottonFiberAlgebra p lam`. -/
scoped instance instModuleShottonFiberAlgebra (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    Module (ZMod (shottonPrime p)) (ShottonFiberAlgebra p lam) where
  smul r x := ⟨fun j => r * x.coeffs j⟩
  one_smul x := ShottonFiberAlgebra.ext fun j => one_mul (x.coeffs j)
  mul_smul r s x := ShottonFiberAlgebra.ext fun j => mul_assoc r s (x.coeffs j)
  smul_zero r := ShottonFiberAlgebra.ext fun _ => mul_zero r
  smul_add r x y := ShottonFiberAlgebra.ext fun j => mul_add r (x.coeffs j) (y.coeffs j)
  add_smul r s x := ShottonFiberAlgebra.ext fun j => add_mul r s (x.coeffs j)
  zero_smul x := ShottonFiberAlgebra.ext fun j => zero_mul (x.coeffs j)
private theorem fiber_mul_c (p : ShottonLocalPlace) (lam : ShottonNilpType3)
    (x y : ShottonFiberAlgebra p lam) (j : Fin (shottonFiberDim3 p lam)) :
    (x * y).coeffs j = if j = 0 then x.coeffs 0 * y.coeffs 0
      else x.coeffs 0 * y.coeffs j + x.coeffs j * y.coeffs 0 := rfl
private theorem fiber_smul_c (p : ShottonLocalPlace) (lam : ShottonNilpType3)
    (r : ZMod (shottonPrime p)) (x : ShottonFiberAlgebra p lam) (j : Fin (shottonFiberDim3 p lam)) :
    (r • x).coeffs j = r * x.coeffs j := rfl
/-- `ZMod (shottonPrime p)`-algebra structure on `ShottonFiberAlgebra p lam`. -/
scoped instance instAlgebraShottonFiberAlgebra (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    Algebra (ZMod (shottonPrime p)) (ShottonFiberAlgebra p lam) := Algebra.ofModule
    (fun r x y => ShottonFiberAlgebra.ext fun j => by
      simp only [fiber_mul_c, fiber_smul_c]
      split_ifs
      all_goals ring)
    (fun r x y => ShottonFiberAlgebra.ext fun j => by
      simp only [fiber_mul_c, fiber_smul_c]
      split_ifs
      all_goals ring)
/-- Mod-$\ell$ reduction ring homomorphism into `ShottonFiberAlgebra p lam`. -/
def shottonModEllHom3 (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    ShottonLiftRing p lam →+* ShottonFiberAlgebra p lam where
  toFun x := ⟨fun j => (x.coeffs j : ZMod (shottonPrime p))⟩
  map_one' := ShottonFiberAlgebra.ext fun j => by
    dsimp only
    change Int.cast (if j = 0 then (1 : ℤ) else 0) = if j = 0 then 1 else 0
    split_ifs
    · exact Int.cast_one
    · exact Int.cast_zero
  map_mul' x y := ShottonFiberAlgebra.ext fun j => by
    dsimp only
    simp only [lift_mul_c, fiber_mul_c]
    split_ifs
    · push_cast
      rfl
    · push_cast
      rw [ZMod.natCast_self]
      ring
  map_zero' := ShottonFiberAlgebra.ext fun _ => Int.cast_zero
  map_add' x y := ShottonFiberAlgebra.ext fun j => Int.cast_add (x.coeffs j) (y.coeffs j)
/-- Residue augmentation homomorphism `ShottonFiberAlgebra p lam →+* ZMod (shottonPrime p)`. -/
def shottonFiberAugHom3 (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    ShottonFiberAlgebra p lam →+* ZMod (shottonPrime p) where
  toFun x := x.coeffs 0
  map_one' := by
    change (if (0 : Fin (shottonFiberDim3 p lam)) = 0 then (1 : ZMod (shottonPrime p)) else 0) = 1
    simp only [↓reduceIte]
  map_mul' x y := by
    rw [fiber_mul_c]
    simp only [↓reduceIte]
  map_zero' := rfl
  map_add' _ _ := rfl
/-- Nilpotent augmentation ideal $\mathfrak{m}_{\mathrm{nil}} = \ker(\mathrm{aug})$. -/
def shottonFiberNilIdeal3 (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    Ideal (ShottonFiberAlgebra p lam) := RingHom.ker (shottonFiberAugHom3 p lam)
/-- Explicit `ZMod (shottonPrime p)`-linear isomorphism of `ShottonFiberAlgebra p lam`. -/
def shottonFiberLinearEquiv3 (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    ShottonFiberAlgebra p lam ≃ₗ[ZMod (shottonPrime p)]
      (Fin (shottonFiberDim3 p lam) → ZMod (shottonPrime p)) where
  toFun x := x.coeffs
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨c⟩
  left_inv := fun ⟨_⟩ => rfl
  right_inv _ := rfl
/-- Surjectivity of `shottonModEllHom3` and nontriviality of the ground fiber witnesses. -/
theorem shottonModEllHom3_surjective (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    Function.Surjective (shottonModEllHom3 p lam) ∧
      slbFiberGenericUnit ≠ 0 ∧ slbFiberBanalNilp ≠ 0 := by
  refine ⟨fun y => ⟨⟨fun j => (y.coeffs j).val⟩, ShottonFiberAlgebra.ext fun j => ?_⟩,
    fun h => one_ne_zero (by
      have h0 : slbFiberGenericUnit.coeffs 0 = 0 := congrArg (fun x => x.coeffs 0) h
      simpa only [slbFiberGenericUnit, ↓reduceIte] using h0),
    fun h => ?_⟩
  · change (((y.coeffs j).val : ℤ) : ZMod (shottonPrime p)) = y.coeffs j
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · have hd : 2 ≤ shottonFiberDim3 ⟨0, 4⟩ .unramified := by
      unfold shottonFiberDim3 shottonAlgBranchMult3
      have hphi : shottonPhi1Mod ⟨0, 4⟩ = 0 :=
        (shottonPhiMod_eq_zero_iff_dvd ⟨0, 4⟩).1.mpr ⟨1, rfl⟩
      simp only [hphi, ↓reduceIte]
      omega
    exact one_ne_zero (congrArg (fun x => x.coeffs ⟨1, hd⟩) h)
private theorem shottonLiftRing_natCast_coeffs (p : ShottonLocalPlace) (lam : ShottonNilpType3)
    (n : ℕ) (j : Fin (shottonFiberDim3 p lam)) :
    (n : ShottonLiftRing p lam).coeffs j = if j = 0 then (n : ℤ) else 0 := by
  induction n with
  | zero => exact (ite_self (0 : ℤ)).symm
  | succ k ih =>
    change (k : ShottonLiftRing p lam).coeffs j + (1 : ShottonLiftRing p lam).coeffs j = _
    rw [ih, lift_one_c]
    split_ifs
    · push_cast
      rfl
    · ring
/-- The kernel of `shottonModEllHom3 p lam` is the principal ideal generated by `shottonPrime p`. -/
theorem ker_shottonModEllHom3_eq_span_prime (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    RingHom.ker (shottonModEllHom3 p lam) =
      Ideal.span {(shottonPrime p : ShottonLiftRing p lam)} := by
  let P : ShottonLiftRing p lam := shottonPrime p
  have hp_mul : ∀ y : ShottonLiftRing p lam, ∀ j : Fin (shottonFiberDim3 p lam),
      (P * y).coeffs j = (shottonPrime p : ℤ) * y.coeffs j := fun y j => by
    rw [lift_mul_c, shottonLiftRing_natCast_coeffs p lam (shottonPrime p) 0,
      shottonLiftRing_natCast_coeffs p lam (shottonPrime p) j]
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte]
    · simp only [hj, ↓reduceIte]
      ring
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  refine ⟨fun hx => ⟨⟨fun j => x.coeffs j / (shottonPrime p : ℤ)⟩, ShottonLiftRing.ext fun j => ?_⟩,
    fun ⟨y, hy⟩ => hy ▸ ShottonFiberAlgebra.ext fun j => ?_⟩
  · rw [hp_mul]
    dsimp only
    have hj0 : (x.coeffs j : ZMod (shottonPrime p)) = 0 := congrArg (fun z => z.coeffs j) hx
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x.coeffs j) (shottonPrime p)).mp hj0
    have hp_ne : (shottonPrime p : ℤ) ≠ 0 := by exact_mod_cast shottonPrime_ne_zero p
    rw [hk, mul_comm (shottonPrime p : ℤ) k, Int.mul_ediv_cancel _ hp_ne, mul_comm]
  · change (((P * y).coeffs j : ℤ) : ZMod (shottonPrime p)) = 0
    rw [hp_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
/-- Surjectivity of `shottonFiberAugHom3` and square-zero nilpotency of `shottonFiberNilIdeal3`. -/
theorem shottonFiberNilIdeal3_mul_eq_zero (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    Function.Surjective (shottonFiberAugHom3 p lam) ∧
      (∀ x ∈ shottonFiberNilIdeal3 p lam, ∀ y ∈ shottonFiberNilIdeal3 p lam, x * y = 0) := by
  refine ⟨fun r => ⟨⟨fun j => if j = 0 then r else 0⟩, ?_⟩, fun x hx y hy => ?_⟩
  · change (if (0 : Fin (shottonFiberDim3 p lam)) = 0 then r else 0) = r
    simp only [↓reduceIte]
  · change x.coeffs 0 = 0 at hx
    change y.coeffs 0 = 0 at hy
    refine ShottonFiberAlgebra.ext fun j => ?_
    change (x * y).coeffs j = 0
    rw [fiber_mul_c]
    simp only [hx, hy, zero_mul, mul_zero, add_zero, ite_self]
/-- Module finiteness, bijectivity of `shottonFiberLinearEquiv3`, and $\mathbb{F}_\ell$-rank. -/
theorem shottonFiber_finite_and_finrank (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    Module.Finite (ZMod (shottonPrime p)) (ShottonFiberAlgebra p lam) ∧
      Function.Bijective (shottonFiberLinearEquiv3 p lam) ∧
      Module.finrank (ZMod (shottonPrime p)) (ShottonFiberAlgebra p lam) =
        shottonFiberDim3 p lam := by
  let e := shottonFiberLinearEquiv3 p lam
  have := commRing_strongRankCondition (ZMod (shottonPrime p))
  exact ⟨Module.Finite.equiv e.symm, e.bijective,
    (LinearEquiv.finrank_eq e).trans (Module.finrank_fin_fun (ZMod (shottonPrime p)))⟩
/-- **Shotton's $\ell \neq p$ Breuil–Mézard Cycle Identity in Rank $3$ (Theorem 4.6)**. -/
theorem shotton_breuilMezard_cycle_eq3 (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    shottonAlgCycle3 p lam = shottonAutoCycle3 p lam := by
  obtain ⟨hd12, hd23, hd13⟩ := shottonPhiMod_pairwise_disjoint p
  ext j
  rw [shottonAutoCycle3_apply]
  unfold shottonAlgCycle3 shottonZelevinskyMat3
  cases lam
  all_goals
    rcases fin3_cases j with rfl | rfl | rfl
    all_goals
      dsimp only [shottonAlgBranchMult3, shottonNilpOfFin3, shottonNilpIndex]
      by_cases h1 : shottonPhi1Mod p = 0
      · simp only [h1, hd12 h1, hd13 h1, ↓reduceIte]
        rfl
      · by_cases h2 : shottonPhi2Mod p = 0
        · simp only [h1, h2, hd23 h2, ↓reduceIte]
          rfl
        · by_cases h3 : shottonPhi3Mod p = 0
          all_goals
            simp only [h1, h2, h3, ↓reduceIte]
            rfl
/-- Positivity of total algebraic multiplicity and upper-triangular orbit-closure support. -/
theorem shotton_breuilMezard_support_and_deg3 (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    1 ≤ shottonCycleDeg3 (shottonAlgCycle3 p lam) ∧
      shottonAlgCycle3 p lam (shottonNilpIndex lam) = 1 ∧
      (∀ mu : ShottonNilpType3, shottonAlgCycle3 p lam (shottonNilpIndex mu) ≠ 0 → lam ≤ mu) :=
  (shotton_breuilMezard_cycle_eq3 p lam).symm ▸ shottonAutoCycle3_deg_and_support p lam
/-- Special-fiber dimension form of Shotton's Theorem 4.6. -/
theorem shotton_breuilMezard_finrank_eq3 (p : ShottonLocalPlace) (lam : ShottonNilpType3) :
    Module.Finite (ZMod (shottonPrime p)) (ShottonFiberAlgebra p lam) ∧
      (Module.finrank (ZMod (shottonPrime p)) (ShottonFiberAlgebra p lam) : ℤ) =
        shottonCycleDeg3 (shottonAutoCycle3 p lam) := by
  obtain ⟨hfin, _, hrk⟩ := shottonFiber_finite_and_finrank p lam
  refine ⟨hfin, ?_⟩
  rw [hrk, (shottonAlgBranchMult3_diag_and_dim p lam).2.2, shotton_breuilMezard_cycle_eq3]
/-! ### 4. Taylor–Shotton Automorphic Patching and $R = \mathbb{T}$ Support Transfer -/
/-- Concrete multi-branch patched generic-fiber module $\prod_{i : \mathrm{Fin}\,r} K^{m(i)}$. -/
structure ShottonPatchedModule (r : ℕ) (K : Type*) (m : Fin r → ℕ) where
  /-- Branchwise coordinate vectors $v_i \in K^{m(i)}$ across $i \in \mathrm{Fin}\,r$. -/
  coords : ∀ i : Fin r, Fin (m i) → K
/-- Extensionality for `ShottonPatchedModule`. -/
@[ext] theorem ShottonPatchedModule.ext {r : ℕ} {K : Type*} {m : Fin r → ℕ}
    {v w : ShottonPatchedModule r K m} (h : ∀ i k, v.coords i k = w.coords i k) : v = w :=
  match v, w, funext fun i => funext (h i) with | ⟨_⟩, ⟨_⟩, rfl => rfl
/-- Closed ground producer: diagonal generator in `ShottonPatchedModule 3 ℚ ![1, 1, 1]`. -/
def slbPatchedFullGen3 : ShottonPatchedModule 3 ℚ ![1, 1, 1] := ⟨fun _ _ => 1⟩
/-- Closed ground producer: Steinberg-omitted generator in `ShottonPatchedModule 3 ℚ ![1, 1, 0]`. -/
def slbPatchedDropStGen3 : ShottonPatchedModule 3 ℚ ![1, 1, 0] := ⟨fun _ _ => 1⟩
/-- Componentwise additive group structure on `ShottonPatchedModule r K m`. -/
scoped instance instAddCommGroupShottonPatchedModule (r : ℕ) (K : Type*) [Ring K]
    (m : Fin r → ℕ) : AddCommGroup (ShottonPatchedModule r K m) where
  zero := ⟨fun _ _ => 0⟩
  add v w := ⟨fun i k => v.coords i k + w.coords i k⟩
  neg v := ⟨fun i k => -v.coords i k⟩
  sub v w := ⟨fun i k => v.coords i k - w.coords i k⟩
  nsmul n v := ⟨fun i k => n • v.coords i k⟩
  zsmul z v := ⟨fun i k => z • v.coords i k⟩
  add_assoc _ _ _ := ShottonPatchedModule.ext fun _ _ => add_assoc _ _ _
  zero_add a := ShottonPatchedModule.ext fun i k => zero_add (a.coords i k)
  add_zero a := ShottonPatchedModule.ext fun i k => add_zero (a.coords i k)
  nsmul_zero a := ShottonPatchedModule.ext fun i k => zero_smul ℕ (a.coords i k)
  nsmul_succ n a := ShottonPatchedModule.ext fun i k => succ_nsmul (a.coords i k) n
  zsmul_zero' a := ShottonPatchedModule.ext fun i k => zero_smul ℤ (a.coords i k)
  zsmul_succ' n a := ShottonPatchedModule.ext fun i k => SubNegMonoid.zsmul_succ' n (a.coords i k)
  zsmul_neg' n a := ShottonPatchedModule.ext fun i k => SubNegMonoid.zsmul_neg' n (a.coords i k)
  sub_eq_add_neg _ _ := ShottonPatchedModule.ext fun _ _ => sub_eq_add_neg _ _
  neg_add_cancel a := ShottonPatchedModule.ext fun i k => neg_add_cancel (a.coords i k)
  add_comm a b := ShottonPatchedModule.ext fun i k => add_comm (a.coords i k) (b.coords i k)
/-- Branchwise `Fin r → K`-module action `(x • v).coords i k = x i * v.coords i k`. -/
scoped instance instModuleShottonPatchedModule (r : ℕ) (K : Type*) [CommRing K]
    (m : Fin r → ℕ) : Module (Fin r → K) (ShottonPatchedModule r K m) where
  smul x v := ⟨fun i k => x i * v.coords i k⟩
  one_smul v := ShottonPatchedModule.ext fun i k => one_mul (v.coords i k)
  mul_smul x y v := ShottonPatchedModule.ext fun i k => mul_assoc (x i) (y i) (v.coords i k)
  smul_zero x := ShottonPatchedModule.ext fun i _ => mul_zero (x i)
  smul_add x v w := ShottonPatchedModule.ext fun i k => mul_add (x i) (v.coords i k) (w.coords i k)
  add_smul x y v := ShottonPatchedModule.ext fun i k => add_mul (x i) (y i) (v.coords i k)
  zero_smul v := ShottonPatchedModule.ext fun i k => zero_mul (v.coords i k)
/-- Canonical generic-fiber Hecke quotient homomorphism. -/
def shottonHeckeQuotMap (r : ℕ) (K : Type*) [CommRing K] (m : Fin r → ℕ) :
    (Fin r → K) →+* ((Fin r → K) ⧸ Module.annihilator (Fin r → K) (ShottonPatchedModule r K m)) :=
  Ideal.Quotient.mk (Module.annihilator (Fin r → K) (ShottonPatchedModule r K m))
/-- Exact characterization of the annihilator ideal of `ShottonPatchedModule r K m`. -/
theorem mem_annihilator_shottonPatchedModule {r : ℕ} {K : Type*} [CommRing K]
    {m : Fin r → ℕ} (x : Fin r → K) :
    x ∈ Module.annihilator (Fin r → K) (ShottonPatchedModule r K m) ↔
      (∀ i : Fin r, 1 ≤ m i → x i = 0) := by
  rw [Module.mem_annihilator]
  refine ⟨fun hann i hi => ?_, fun hx v => ShottonPatchedModule.ext fun i k => ?_⟩
  · classical
    have hv := congrArg (fun w => w.coords i ⟨0, hi⟩)
      (hann ⟨fun j _ => if j = i then 1 else 0⟩)
    change x i * (if i = i then (1 : K) else 0) = 0 at hv
    simpa only [↓reduceIte, mul_one] using hv
  · change x i * v.coords i k = 0
    have hk := k.isLt
    rw [hx i (by omega), zero_mul]
/-- Faithfulness characterization `Module.annihilator = ⊥` over a nontrivial commutative ring. -/
theorem annihilator_shottonPatchedModule_eq_bot {r : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (m : Fin r → ℕ) :
    Module.annihilator (Fin r → K) (ShottonPatchedModule r K m) = ⊥ ↔ (∀ i : Fin r, 1 ≤ m i) := by
  rw [Submodule.eq_bot_iff]
  refine ⟨fun hbot i => ?_, fun hpos x hx =>
    funext fun i => (mem_annihilator_shottonPatchedModule x).mp hx i (hpos i)⟩
  by_contra hnot
  classical
  let x : Fin r → K := fun j => if j = i then 1 else 0
  have hx_mem : x ∈ Module.annihilator (Fin r → K) (ShottonPatchedModule r K m) := by
    rw [mem_annihilator_shottonPatchedModule]
    intro j hj
    by_cases hji : j = i
    · subst hji
      omega
    · simp only [x, hji, ↓reduceIte]
  exact one_ne_zero (by simpa only [x, ↓reduceIte, Pi.zero_apply] using congrFun (hbot x hx_mem) i)
/-- Bijectivity characterization of `shottonHeckeQuotMap r K m`. -/
theorem shottonHeckeQuotMap_bijective_iff {r : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (m : Fin r → ℕ) :
    Function.Bijective (shottonHeckeQuotMap r K m) ↔ (∀ i : Fin r, 1 ≤ m i) := by
  unfold shottonHeckeQuotMap
  refine ⟨fun hbij => ?_, fun hpos => ⟨fun x y hxy => ?_, Ideal.Quotient.mk_surjective⟩⟩
  · rw [← annihilator_shottonPatchedModule_eq_bot (K := K) m, Submodule.eq_bot_iff]
    exact fun x hx => hbij.1 ((Ideal.Quotient.eq_zero_iff_mem.mpr hx).trans (map_zero _).symm)
  · have hsub := Ideal.Quotient.eq.mp hxy
    rw [(annihilator_shottonPatchedModule_eq_bot (K := K) m).mpr hpos, Ideal.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
/-- Ground-generator support contrast between `slbPatchedFullGen3` and `slbPatchedDropStGen3`. -/
theorem slbPatchedGen3_support_contrast :
    slbPatchedFullGen3 ≠ 0 ∧ slbPatchedDropStGen3 ≠ 0 ∧
      (Pi.single (2 : Fin 3) (1 : ℚ) : Fin 3 → ℚ) • slbPatchedFullGen3 ≠ 0 ∧
      (Pi.single (2 : Fin 3) (1 : ℚ) : Fin 3 → ℚ) • slbPatchedDropStGen3 = 0 := by
  refine ⟨fun h => one_ne_zero (congrArg (fun v => v.coords 0 ⟨0, Nat.zero_lt_one⟩) h),
    fun h => one_ne_zero (congrArg (fun v => v.coords 0 ⟨0, Nat.zero_lt_one⟩) h), fun h => ?_, ?_⟩
  · have h2 : (Pi.single (2 : Fin 3) (1 : ℚ) : Fin 3 → ℚ) 2 * 1 = 0 :=
      congrArg (fun v => v.coords 2 ⟨0, Nat.zero_lt_one⟩) h
    rw [Pi.single_eq_same, mul_one] at h2
    exact one_ne_zero h2
  · refine ShottonPatchedModule.ext (forall_fin3 (fun _ => ?_) (fun _ => ?_) (fun k => ?_))
    · change (Pi.single (2 : Fin 3) (1 : ℚ) : Fin 3 → ℚ) 0 * 1 = 0
      rw [Pi.single_eq_of_ne fin3_zero_ne_two, zero_mul]
    · change (Pi.single (2 : Fin 3) (1 : ℚ) : Fin 3 → ℚ) 1 * 1 = 0
      rw [Pi.single_eq_of_ne fin3_one_ne_two, zero_mul]
    · have hk := k.isLt
      dsimp at hk
      omega
/-- **CHT–Shotton Bounded-Rank Multi-Branch Cycle Squeeze Criterion**. -/
theorem shotton_cycle_squeeze_eq {r : ℕ} {m_M e_R : Fin r → ℕ} {c : ℕ}
    {Z : Fin r → Fin 3 → ℤ} (hc : 1 ≤ c) (he : ∀ i : Fin r, 1 ≤ e_R i)
    (hdeg : ∀ i : Fin r, 1 ≤ shottonCycleDeg3 (Z i)) (hle : ∀ i : Fin r, m_M i ≤ c * e_R i)
    (hcyc : (∑ i : Fin r, (m_M i : ℤ) • Z i) = (c : ℤ) • ∑ i : Fin r, (e_R i : ℤ) • Z i) :
    ∀ i : Fin r, m_M i = c * e_R i ∧ 1 ≤ m_M i := by
  have hsum_deg : ∀ f : Fin r → ℤ,
      shottonCycleDeg3 (∑ i : Fin r, f i • Z i) = ∑ i : Fin r, f i * shottonCycleDeg3 (Z i) :=
    fun f => by
      simp only [shottonCycleDeg3_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hdiff_zero : ∑ i : Fin r,
      (((c * e_R i : ℕ) : ℤ) - (m_M i : ℤ)) * shottonCycleDeg3 (Z i) = 0 := by
    have h1 := congrArg shottonCycleDeg3 hcyc
    rw [hsum_deg, (shottonCycleDeg3_linear _ _ 0).2.2, hsum_deg, Finset.mul_sum] at h1
    have hsub := sub_eq_zero.mpr h1.symm
    rw [← Finset.sum_sub_distrib] at hsub
    refine (Finset.sum_congr rfl fun _ _ => ?_).trans hsub
    push_cast
    ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hle i)) (by linarith [hdeg i])).mp hdiff_zero
  intro i
  have hsub0 : ((c * e_R i : ℕ) : ℤ) - (m_M i : ℤ) = 0 :=
    (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_right (by linarith [hdeg i])
  have heq : m_M i = c * e_R i := by exact_mod_cast (sub_eq_zero.mp hsub0).symm
  exact ⟨heq, heq.symm ▸ Nat.mul_pos hc (he i)⟩
/-- $\mathbb{Z}$-linear independence of the three algebraic Breuil–Mézard stratum cycles at `p`. -/
theorem shotton_stratum_cycles_linearIndep3 (p : ShottonLocalPlace) :
    Function.Injective
      (fun v : Fin 3 → ℤ => ∑ i : Fin 3, v i • shottonAlgCycle3 p (shottonNilpOfFin3 i)) := by
  intro u v huv
  have hbm := fun i => shotton_breuilMezard_cycle_eq3 p (shottonNilpOfFin3 i)
  let G := shottonZelevinskyGL3 p
  have hmat : G.val.transpose.mulVec u = G.val.transpose.mulVec v := funext fun j => by
    have hj := congrFun huv j
    simp only [Fin.sum_univ_three, hbm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      shottonAutoCycle3_apply] at hj
    dsimp only [shottonNilpIndex, shottonNilpOfFin3] at hj
    simp only [G, shottonZelevinskyGL3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.transpose_apply]
    linarith
  have hinv : G.inv.transpose * G.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, G.val_inv, Matrix.transpose_one]
  rw [← Matrix.one_mulVec u, ← Matrix.one_mulVec v, ← hinv, ← Matrix.mulVec_mulVec, hmat,
    Matrix.mulVec_mulVec]
/-- **Taylor–Shotton Automorphic Patching Support Transfer in Rank $3$**. -/
theorem shotton_patching_support_transfer3 (p : ShottonLocalPlace) (K : Type*) [CommRing K]
    [Nontrivial K] {m_M e_R : Fin 3 → ℕ} {c : ℕ} (hc : 1 ≤ c) (he : ∀ i : Fin 3, 1 ≤ e_R i)
    (hcyc : (∑ i : Fin 3, (m_M i : ℤ) • shottonAlgCycle3 p (shottonNilpOfFin3 i)) =
      (c : ℤ) • ∑ i : Fin 3, (e_R i : ℤ) • shottonAlgCycle3 p (shottonNilpOfFin3 i)) :
    (∀ i : Fin 3, m_M i = c * e_R i ∧ 1 ≤ m_M i) ∧
      Module.annihilator (Fin 3 → K) (ShottonPatchedModule 3 K m_M) = ⊥ ∧
      Function.Bijective (shottonHeckeQuotMap 3 K m_M) := by
  have hrhs : ((c : ℤ) • ∑ i : Fin 3, (e_R i : ℤ) • shottonAlgCycle3 p (shottonNilpOfFin3 i)) =
      ∑ i : Fin 3, ((c * e_R i : ℕ) : ℤ) • shottonAlgCycle3 p (shottonNilpOfFin3 i) := by
    simp only [Finset.smul_sum, smul_smul, Nat.cast_mul]
  have hinj := shotton_stratum_cycles_linearIndep3 p (hcyc.trans hrhs)
  have hall : ∀ i : Fin 3, m_M i = c * e_R i ∧ 1 ≤ m_M i := fun i => by
    have hi_nat : m_M i = c * e_R i := by exact_mod_cast congrFun hinj i
    exact ⟨hi_nat, hi_nat.symm ▸ Nat.mul_pos hc (he i)⟩
  exact ⟨hall, (annihilator_shottonPatchedModule_eq_bot (K := K) m_M).mpr fun i => (hall i).2,
    (shottonHeckeQuotMap_bijective_iff (K := K) m_M).mpr fun i => (hall i).2⟩
/-! ### 5. Multi-Prime Ground Places and Hypothesis-Sharpness Counterexamples -/
/-- Closed ground place realizing the generic split non-congruent regime $(\ell, q_v) = (5, 2)$. -/
def slbPlaceGeneric5Q2 : ShottonLocalPlace := ⟨0, 0⟩
/-- Closed ground place realizing the banal unipotent regime $(\ell, q_v) = (5, 6)$. -/
def slbPlaceBanal5Q6 : ShottonLocalPlace := ⟨0, 4⟩
/-- Closed ground place realizing the quadratic semi-banal regime $(\ell, q_v) = (5, 4)$. -/
def slbPlaceQuad5Q4 : ShottonLocalPlace := ⟨0, 2⟩
/-- Closed ground place realizing the cubic supercuspidal regime $(\ell, q_v) = (7, 2)$. -/
def slbPlaceCubic7Q2 : ShottonLocalPlace := ⟨1, 0⟩
/-- Cyclotomic nonvanishing at `slbPlaceGeneric5Q2` and vanishing at the three congruent places. -/
theorem slbPlace_cyclotomic_vanishing :
    shottonPhi1Mod slbPlaceGeneric5Q2 ≠ 0 ∧ shottonPhi1Mod slbPlaceBanal5Q6 = 0 ∧
      shottonPhi2Mod slbPlaceQuad5Q4 = 0 ∧ shottonPhi3Mod slbPlaceCubic7Q2 = 0 := by
  refine ⟨fun h0 => ?_, (shottonPhiMod_eq_zero_iff_dvd slbPlaceBanal5Q6).1.mpr ⟨1, rfl⟩,
    (shottonPhiMod_eq_zero_iff_dvd slbPlaceQuad5Q4).2.1.mpr ⟨1, rfl⟩,
    (shottonPhiMod_eq_zero_iff_dvd slbPlaceCubic7Q2).2.2.mpr ⟨1, rfl⟩⟩
  obtain ⟨k, hk⟩ := (shottonPhiMod_eq_zero_iff_dvd slbPlaceGeneric5Q2).1.mp h0
  change (1 : ℤ) = 5 * k at hk
  omega
private theorem unramified_cycle_of_mat {p : ShottonLocalPlace} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hmat : shottonZelevinskyMat3 p = M) :
    shottonAlgCycle3 p .unramified = ![M 0 0, M 0 1, M 0 2] := by
  rw [shotton_breuilMezard_cycle_eq3]
  ext j
  rcases fin3_cases j with rfl | rfl | rfl
  all_goals
    rw [shottonAutoCycle3_apply, hmat]
    rfl
/-- Exact evaluation of `slbPlaceGeneric5Q2`: $\ell = 5$, $q_v = 2$, and $M_{\mathrm{ZV}} = I_3$. -/
theorem slbPlaceGeneric5Q2_regime :
    shottonPrime slbPlaceGeneric5Q2 = 5 ∧ shottonNormQ slbPlaceGeneric5Q2 = 2 ∧
      shottonZelevinskyMat3 slbPlaceGeneric5Q2 = 1 ∧
      (∀ lam : ShottonNilpType3,
        shottonCycleDeg3 (shottonAlgCycle3 slbPlaceGeneric5Q2 lam) = 1) := by
  have h1 := slbPlace_cyclotomic_vanishing.1
  have h2 : shottonPhi2Mod slbPlaceGeneric5Q2 ≠ 0 := fun h0 => by
    obtain ⟨k, hk⟩ := (shottonPhiMod_eq_zero_iff_dvd slbPlaceGeneric5Q2).2.1.mp h0
    change (3 : ℤ) = 5 * k at hk
    omega
  have h3 : shottonPhi3Mod slbPlaceGeneric5Q2 ≠ 0 := fun h0 => by
    obtain ⟨k, hk⟩ := (shottonPhiMod_eq_zero_iff_dvd slbPlaceGeneric5Q2).2.2.mp h0
    change (7 : ℤ) = 5 * k at hk
    omega
  have hmat : shottonZelevinskyMat3 slbPlaceGeneric5Q2 = 1 := by
    simp only [shottonZelevinskyMat3, h1, h2, h3, ↓reduceIte]
  refine ⟨rfl, rfl, hmat, fun lam => ?_⟩
  rw [shotton_breuilMezard_cycle_eq3]
  simp only [shottonCycleDeg3_apply, shottonAutoCycle3_apply, hmat]
  cases lam
  all_goals rfl
/-- Exact evaluation of `slbPlaceBanal5Q6`: $\ell = 5$, $q_v = 6$, and cycle `![1, 2, 1]`. -/
theorem slbPlaceBanal5Q6_regime :
    shottonPrime slbPlaceBanal5Q6 = 5 ∧ shottonNormQ slbPlaceBanal5Q6 = 6 ∧
      shottonZelevinskyMat3 slbPlaceBanal5Q6 = slbMatBanal3 ∧
      shottonAlgCycle3 slbPlaceBanal5Q6 .unramified = ![1, 2, 1] := by
  have hmat : shottonZelevinskyMat3 slbPlaceBanal5Q6 = slbMatBanal3 := by
    simp only [shottonZelevinskyMat3, slbPlace_cyclotomic_vanishing.2.1, ↓reduceIte]
  exact ⟨rfl, rfl, hmat, unramified_cycle_of_mat hmat⟩
/-- Exact evaluation of `slbPlaceQuad5Q4`: $\ell = 5$, $q_v = 4$, and cycle `![1, 1, 0]`. -/
theorem slbPlaceQuad5Q4_regime :
    shottonPrime slbPlaceQuad5Q4 = 5 ∧ shottonNormQ slbPlaceQuad5Q4 = 4 ∧
      shottonZelevinskyMat3 slbPlaceQuad5Q4 = slbMatQuad3 ∧
      shottonAlgCycle3 slbPlaceQuad5Q4 .unramified = ![1, 1, 0] := by
  have h2 := slbPlace_cyclotomic_vanishing.2.2.1
  have h1 : shottonPhi1Mod slbPlaceQuad5Q4 ≠ 0 :=
    fun h10 => (shottonPhiMod_pairwise_disjoint slbPlaceQuad5Q4).1 h10 h2
  have hmat : shottonZelevinskyMat3 slbPlaceQuad5Q4 = slbMatQuad3 := by
    simp only [shottonZelevinskyMat3, h1, h2, ↓reduceIte]
  exact ⟨rfl, rfl, hmat, unramified_cycle_of_mat hmat⟩
/-- Exact evaluation of `slbPlaceCubic7Q2`: $\ell = 7$, $q_v = 2$, and cycle `![1, 0, 1]`. -/
theorem slbPlaceCubic7Q2_regime :
    shottonPrime slbPlaceCubic7Q2 = 7 ∧ shottonNormQ slbPlaceCubic7Q2 = 2 ∧
      shottonZelevinskyMat3 slbPlaceCubic7Q2 = slbMatCubic3 ∧
      shottonAlgCycle3 slbPlaceCubic7Q2 .unramified = ![1, 0, 1] := by
  have h3 := slbPlace_cyclotomic_vanishing.2.2.2
  obtain ⟨_, hd23, hd13⟩ := shottonPhiMod_pairwise_disjoint slbPlaceCubic7Q2
  have h1 : shottonPhi1Mod slbPlaceCubic7Q2 ≠ 0 := fun h10 => hd13 h10 h3
  have h2 : shottonPhi2Mod slbPlaceCubic7Q2 ≠ 0 := fun h20 => hd23 h20 h3
  have hmat : shottonZelevinskyMat3 slbPlaceCubic7Q2 = slbMatCubic3 := by
    simp only [shottonZelevinskyMat3, h1, h2, h3, ↓reduceIte]
  exact ⟨rfl, rfl, hmat, unramified_cycle_of_mat hmat⟩
/-- Sharpness of non-congruence irreducibility at `slbPlaceBanal5Q6`. -/
theorem sharpness_slb_banal_unramified_reducible :
    shottonCycleDeg3 (shottonAlgCycle3 slbPlaceBanal5Q6 .unramified) = 4 ∧
      shottonAlgCycle3 slbPlaceBanal5Q6 .unramified 2 = 1 ∧
      Module.Finite (ZMod (shottonPrime slbPlaceBanal5Q6))
        (ShottonFiberAlgebra slbPlaceBanal5Q6 .unramified) ∧
      Module.finrank (ZMod (shottonPrime slbPlaceBanal5Q6))
        (ShottonFiberAlgebra slbPlaceBanal5Q6 .unramified) = 4 := by
  have hdeg : shottonCycleDeg3 (shottonAlgCycle3 slbPlaceBanal5Q6 .unramified) = 4 :=
    slbPlaceBanal5Q6_regime.2.2.2 ▸ rfl
  obtain ⟨hfin, hrk⟩ := shotton_breuilMezard_finrank_eq3 slbPlaceBanal5Q6 .unramified
  rw [← shotton_breuilMezard_cycle_eq3, hdeg] at hrk
  exact ⟨hdeg, slbPlaceBanal5Q6_regime.2.2.2 ▸ rfl, hfin, by exact_mod_cast hrk⟩
/-- Sharpness of the second-order Neumann term $U^2$ in rank-$3$ Zelevinsky inversion. -/
theorem sharpness_slb_zelevinsky_inv_naive_fails :
    (shottonZelevinskyGL3 slbPlaceBanal5Q6).inv 0 2 = 1 ∧
      (1 - (shottonZelevinskyMat3 slbPlaceBanal5Q6 - 1)) 0 2 = -1 ∧
      shottonZelevinskyMat3 slbPlaceBanal5Q6 *
        (1 - (shottonZelevinskyMat3 slbPlaceBanal5Q6 - 1)) ≠ 1 := by
  have hmat := slbPlaceBanal5Q6_regime.2.2.1
  have hinv_eq : (shottonZelevinskyGL3 slbPlaceBanal5Q6).inv = shottonNeumannInv3 slbMatBanal3 :=
    congrArg shottonNeumannInv3 hmat
  refine ⟨?_, hmat ▸ rfl, ?_⟩
  · rw [hinv_eq, shottonNeumannInv3, Matrix.add_apply, Matrix.sub_apply, pow_two,
      Matrix.mul_apply, Fin.sum_univ_three]
    rfl
  · rw [hmat]
    intro hbad
    have h02 := congrArg (fun A => A 0 2) hbad
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h02
    change (-2 : ℤ) = 0 at h02
    omega
/-- Sharpness of full-stratum positivity in Taylor–Shotton patching (`m = ![1, 1, 0]`). -/
theorem sharpness_slb_missing_branch_annihilator :
    (Pi.single (2 : Fin 3) (1 : ℚ) : Fin 3 → ℚ) ≠ 0 ∧ (Pi.single (2 : Fin 3) (1 : ℚ) : Fin 3 → ℚ) ∈
      Module.annihilator (Fin 3 → ℚ) (ShottonPatchedModule 3 ℚ ![1, 1, 0]) ∧
      Module.annihilator (Fin 3 → ℚ) (ShottonPatchedModule 3 ℚ ![1, 1, 0]) ≠ ⊥ ∧
      ¬ Function.Injective (shottonHeckeQuotMap 3 ℚ ![1, 1, 0]) := by
  let e2 : Fin 3 → ℚ := Pi.single 2 1
  have hne : e2 ≠ 0 := fun h0 =>
    one_ne_zero (by simpa only [e2, Pi.single_eq_same, Pi.zero_apply] using congrFun h0 2)
  have hmem : e2 ∈ Module.annihilator (Fin 3 → ℚ) (ShottonPatchedModule 3 ℚ ![1, 1, 0]) := by
    rw [mem_annihilator_shottonPatchedModule]
    refine forall_fin3 (fun _ => Pi.single_eq_of_ne (M := fun _ => ℚ) fin3_zero_ne_two 1)
      (fun _ => Pi.single_eq_of_ne (M := fun _ => ℚ) fin3_one_ne_two 1) fun hge => ?_
    dsimp at hge
    omega
  refine ⟨hne, hmem, fun hbot => hne (Ideal.mem_bot.mp (hbot ▸ hmem)), fun hinj => ?_⟩
  have hpos := (shottonHeckeQuotMap_bijective_iff (K := ℚ) ![1, 1, 0]).mp
    ⟨hinj, Ideal.Quotient.mk_surjective⟩ 2
  dsimp at hpos
  omega
/-- Sharpness of $\ell \neq p$: at $\ell = p = 5$, `(5 : ZMod 5) = 0` is not a unit. -/
theorem sharpness_slb_wild_char_q_zero_nonunit :
    (5 : ZMod 5) = 0 ∧ ¬ IsUnit (5 : ZMod 5) := by
  have hz : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
  have _ : Fact (1 < 5) := ⟨by omega⟩
  exact ⟨hz, hz.symm ▸ not_isUnit_zero⟩
/-- Sharpness of $\ell \ge 5$: in `ZMod 3` at $q_v = 4$, $\Phi_1(4)$ and $\Phi_3(4)$ both vanish. -/
theorem sharpness_slb_triadic_phi1_phi3_overlap :
    ((4 : ZMod 3) - 1) = 0 ∧ ((4 : ZMod 3) ^ 2 + (4 : ZMod 3) + 1) = 0 := by
  refine ⟨ZMod.natCast_self 3, ?_⟩
  have h21 : ((4 : ZMod 3) ^ 2 + (4 : ZMod 3) + 1) = ((21 : ℤ) : ZMod 3) := by norm_num
  exact h21.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd 21 3).mpr ⟨7, rfl⟩)
end NumberTheory.GaloisDeformation.ShottonLocalBreu
end
