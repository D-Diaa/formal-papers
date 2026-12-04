module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unramified Spherical Bessel Functional and Matrix-Coefficient Identity on `U_{n+1} × U_n`

This module formalizes the unramified spherical Bessel functional and matrix-coefficient period
identity of Ichino and Ikeda (2010) and N. H. Harris (2014) in the spherical-variety framework of
Sakellaridis and Venkatesh for `G_v = U_{n+1}(F_v) × U_n(F_v)` and `H_v = U_n(F_v)` (`q_v ≥ 2`):

1. **Unramified unitary local factor `Δ_{U_{n+1}, v}`**: Guarded `residueUnit`, `signTwistFactor`,
   characteristic-zero nonvanishing, `unitaryDeltaUnit`, and `unitaryDeltaInv`.
2. **Satake pairs and local `L`-factors**: Concrete `BesselPair`, `S_{n+1} × S_n` Weyl symmetry,
   `IsTemperedSatake`, `IsConjSelfDual`, `baseChangeLUnit`, `adjointLUnit`, and `asaiTwistedInv`.
3. **Casselman–Shalika evaluation**: Regular torus guard `IsRegularSatake`, `weylDenom`, Schur
   alternant `schurAlternantMatrix`, `casselmanShalikaVal`, and `macdonaldShellVal`.
4. **Ichino–Ikeda–Harris period identity**: Rank-one algebraic clearing and infinite `Summable`
   `tsum` Whittaker–Bessel evaluation over `ℂ`, plus all-rank `besselPeriodAlg` and
   `ichinoIkedaPeriod` Weyl symmetry, contragredient duality, scaling, reality, and positivity.
5. **Ground realizations and sharpness**: Closed evaluations at `q_v = 4` (`r = 2`) in ranks `1`
   and `2` and five sharpness counterexamples (`q_v = 1`, untempered pole, non-summable shell,
   colliding Satake parameters, and `ZMod 2`).
-/

@[expose] public section

namespace RepresentationTheory.PAdicGroups.UnramifiedBesselEq

/-! ### 1. Unramified Unitary Local Factor `Δ_{U_{n+1}, v}` (`2 ≤ q_v`) -/
/-- Guarded unit in `Kˣ` for local residue cardinality `q ≥ 2` over a characteristic-zero field
`K`. -/
def residueUnit (K : Type*) [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) : Kˣ :=
  Units.mk0 (q : K) (Nat.cast_ne_zero.mpr (by omega))
/-- Coercion of `residueUnit K q hq` to `K` recovers the natural cast `(q : K)`. -/
@[scoped simp] theorem val_residueUnit (K : Type*) [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) :
    ((residueUnit K q hq : Kˣ) : K) = (q : K) := rfl
/-- Coercion of the inverse of `residueUnit K q hq` multiplies `(q : K)` to `1`. -/
theorem inv_residueUnit_mul (K : Type*) [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) :
    (((residueUnit K q hq)⁻¹ : Kˣ) : K) * (q : K) = 1 := Units.inv_mul (residueUnit K q hq)
private theorem coe_inv_mk0 {K : Type*} [Field K] (x : K) (hx : x ≠ 0) :
    (((Units.mk0 x hx)⁻¹ : Kˣ) : K) = x⁻¹ := Units.val_inv_eq_inv_val (Units.mk0 x hx)
/-- Degree-`j` alternating sign-twist inverse Euler factor `1 - (-1)^j u^{-j}` of the unramified
quasi-split unitary group over a commutative ring `K` at residue unit `u : Kˣ`. -/
def signTwistFactor {K : Type*} [CommRing K] (u : Kˣ) (j : ℕ) : K :=
  1 - (-1 : K) ^ j * (((u ^ j)⁻¹ : Kˣ) : K)
/-- At degree `j = 0`, the alternating sign-twist factor vanishes identically. -/
@[scoped simp] theorem signTwistFactor_zero {K : Type*} [CommRing K] (u : Kˣ) :
    signTwistFactor u 0 = 0 := by simp [signTwistFactor]
/-- At degree `j = 1`, the unramified quadratic twist satisfies `1 - (-1)^1 u^{-1} = 1 + u^{-1}`. -/
theorem signTwistFactor_one {K : Type*} [CommRing K] (u : Kˣ) :
    signTwistFactor u 1 = 1 + ((u⁻¹ : Kˣ) : K) := by
  unfold signTwistFactor
  simp only [pow_one]
  ring
/-- At degree `j = 2`, the alternating twist coincides with the split Euler factor `1 - u^{-2}`. -/
theorem signTwistFactor_two {K : Type*} [CommRing K] (u : Kˣ) :
    signTwistFactor u 2 = 1 - (((u ^ 2)⁻¹ : Kˣ) : K) := by
  unfold signTwistFactor
  have hsq : (-1 : K) ^ 2 = 1 := by ring
  rw [hsq, one_mul]
/-- For every even degree `2 * k`, `signTwistFactor u (2 * k)` equals `1 - u^{-(2k)}`. -/
theorem signTwistFactor_even {K : Type*} [CommRing K] (u : Kˣ) (k : ℕ) :
    signTwistFactor u (2 * k) = 1 - (((u ^ (2 * k))⁻¹ : Kˣ) : K) := by
  unfold signTwistFactor
  have hev : (-1 : K) ^ (2 * k) = 1 := by
    rw [pow_mul]
    norm_num
  rw [hev, one_mul]
/-- For every odd degree `2 * k + 1`, `signTwistFactor u (2 * k + 1)` equals `1 + u^{-(2k+1)}`. -/
theorem signTwistFactor_odd {K : Type*} [CommRing K] (u : Kˣ) (k : ℕ) :
    signTwistFactor u (2 * k + 1) = 1 + (((u ^ (2 * k + 1))⁻¹ : Kˣ) : K) := by
  unfold signTwistFactor
  have hodd : (-1 : K) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hodd]
  ring
/-- Clearing the unit power `u^j` from `signTwistFactor u j` yields `(u : K)^j - (-1)^j`. -/
theorem signTwistFactor_mul_pow {K : Type*} [CommRing K] (u : Kˣ) (j : ℕ) :
    signTwistFactor u j * (u : K) ^ j = (u : K) ^ j - (-1 : K) ^ j := by
  unfold signTwistFactor
  have hpow : ((u ^ j : Kˣ) : K) = (u : K) ^ j := Units.val_pow_eq_pow_val u j
  have hinv : (((u ^ j)⁻¹ : Kˣ) : K) * (u : K) ^ j = 1 := by
    rw [← hpow]
    exact Units.inv_mul (u ^ j)
  linear_combination -(-1 : K) ^ j * hinv
/-- Every degree-`j` unitary sign-twist factor (`j ≥ 1`) at residue cardinality `q ≥ 2` is strictly
nonzero. -/
private theorem one_le_pow_sub_sign {q j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) :
    (1 : ℤ) ≤ (q : ℤ) ^ j - (-1 : ℤ) ^ j := by
  have hge2 : (2 : ℤ) ≤ (q : ℤ) ^ j := le_trans
    ((pow_one (2 : ℤ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hj))
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) j)
  have hle1 : (-1 : ℤ) ^ j ≤ 1 := (le_abs_self _).trans_eq (by
    rw [abs_pow]
    norm_num)
  linarith
theorem signTwistFactor_ne_zero (K : Type*) [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q)
    {j : ℕ} (hj : 1 ≤ j) : signTwistFactor (residueUnit K q hq) j ≠ 0 := by
  intro hzero
  have hmul := signTwistFactor_mul_pow (residueUnit K q hq) j
  rw [val_residueUnit, hzero, zero_mul] at hmul
  have hint : (((q : ℤ) ^ j - (-1 : ℤ) ^ j : ℤ) : K) = ((0 : ℤ) : K) := by
    push_cast
    linear_combination -hmul
  have heqZ := Int.cast_injective hint
  linarith [one_le_pow_sub_sign hq hj]
/-- Guarded unit in `Kˣ` for the single degree-`j` unitary Euler factor (`q ≥ 2`, `j ≥ 1`). -/
def signTwistUnit (K : Type*) [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q) {j : ℕ}
    (hj : 1 ≤ j) : Kˣ :=
  Units.mk0 (signTwistFactor (residueUnit K q hq) j) (signTwistFactor_ne_zero K hq hj)
/-- Over `ℝ`, every unitary Euler factor (`q ≥ 2`, `j ≥ 1`) is strictly positive. -/
theorem signTwistFactor_real_pos {q : ℕ} (hq : 2 ≤ q) {j : ℕ} (hj : 1 ≤ j) :
    0 < signTwistFactor (residueUnit ℝ q hq) j := by
  have hqpos : (0 : ℝ) < (q : ℝ) ^ j := pow_pos (by exact_mod_cast (by omega : 0 < q)) j
  have hmul := signTwistFactor_mul_pow (residueUnit ℝ q hq) j
  rw [val_residueUnit] at hmul
  have hge1 : (1 : ℝ) ≤ ((q : ℤ) ^ j - (-1 : ℤ) ^ j : ℤ) := by
    exact_mod_cast one_le_pow_sub_sign hq hj
  push_cast at hge1
  exact pos_of_mul_pos_left (by linarith) hqpos.le
/-- Unramified unitary volume polynomial `∏_{j=1}^m (1 - (-1)^j u^{-j})` in `u⁻¹` of rank `m`. -/
def unitaryDelta {K : Type*} [CommRing K] (u : Kˣ) (m : ℕ) : K :=
  ∏ j ∈ Finset.Icc 1 m, signTwistFactor u j
/-- At rank `m = 0`, the empty Euler product `unitaryDelta u 0` equals `1`. -/
@[scoped simp] theorem unitaryDelta_zero {K : Type*} [CommRing K] (u : Kˣ) :
    unitaryDelta u 0 = 1 := by simp [unitaryDelta]
/-- Inductive step splitting off the top degree `m + 1` in `unitaryDelta u (m + 1)`. -/
theorem unitaryDelta_succ {K : Type*} [CommRing K] (u : Kˣ) (m : ℕ) :
    unitaryDelta u (m + 1) = unitaryDelta u m * signTwistFactor u (m + 1) := by
  unfold unitaryDelta
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.prod_insert]
  · ring
  · simp
/-- Rank-one evaluation `unitaryDelta u 1 = 1 + u⁻¹` for `U_1`. -/
theorem unitaryDelta_one {K : Type*} [CommRing K] (u : Kˣ) :
    unitaryDelta u 1 = 1 + ((u⁻¹ : Kˣ) : K) := by
  rw [unitaryDelta_succ, unitaryDelta_zero, one_mul, signTwistFactor_one]
/-- Rank-two evaluation `unitaryDelta u 2 = (1 + u⁻¹)(1 - u⁻²)` for `U_2`. -/
theorem unitaryDelta_two {K : Type*} [CommRing K] (u : Kˣ) :
    unitaryDelta u 2 = (1 + ((u⁻¹ : Kˣ) : K)) * (1 - (((u ^ 2)⁻¹ : Kˣ) : K)) := by
  rw [unitaryDelta_succ, unitaryDelta_one, signTwistFactor_two]
/-- Strict nonvanishing of `unitaryDelta (residueUnit K q hq) m` for every `m` and `q ≥ 2` over any
characteristic-zero field `K`. -/
theorem unitaryDelta_ne_zero (K : Type*) [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    unitaryDelta (residueUnit K q hq) m ≠ 0 := by
  induction m with
  | zero =>
    rw [unitaryDelta_zero]
    exact one_ne_zero
  | succ m ih =>
    rw [unitaryDelta_succ]
    exact mul_ne_zero ih (signTwistFactor_ne_zero K hq (by omega))
/-- Guarded unit `Δ_{U_{n+1}, v}(q)` in `Kˣ` for unramified `U_{n+1}` (`q ≥ 2`). -/
def unitaryDeltaUnit (K : Type*) [Field K] [CharZero K] (n q : ℕ) (hq : 2 ≤ q) : Kˣ :=
  Units.mk0 (unitaryDelta (residueUnit K q hq) (n + 1)) (unitaryDelta_ne_zero K hq (n + 1))
/-- Guarded inverse local factor `Δ_{U_{n+1}, v}(q)⁻¹ = ∏_{j=1}^{n+1} (1 - (-1)^j q^{-j})⁻¹` in `K`
via `Kˣ` inversion. -/
def unitaryDeltaInv (K : Type*) [Field K] [CharZero K] (n q : ℕ) (hq : 2 ≤ q) : K :=
  (((unitaryDeltaUnit K n q hq)⁻¹ : Kˣ) : K)
/-- Exact multiplicative cancellation `Δ_{U_{n+1}, v}(q) * Δ_{U_{n+1}, v}(q)⁻¹ = 1`. -/
@[scoped simp]
theorem unitaryDelta_mul_inv (K : Type*) [Field K] [CharZero K] (n q : ℕ) (hq : 2 ≤ q) :
    unitaryDelta (residueUnit K q hq) (n + 1) * unitaryDeltaInv K n q hq = 1 :=
  Units.mul_inv (unitaryDeltaUnit K n q hq)
/-- Nonvanishing of the inverse unitary local factor `unitaryDeltaInv K n q hq`. -/
theorem unitaryDeltaInv_ne_zero (K : Type*) [Field K] [CharZero K] (n q : ℕ) (hq : 2 ≤ q) :
    unitaryDeltaInv K n q hq ≠ 0 := Units.ne_zero (unitaryDeltaUnit K n q hq)⁻¹
/-- Step recurrence relating `unitaryDeltaInv K (n + 1) q hq` to `unitaryDeltaInv K n q hq`. -/
theorem unitaryDeltaInv_succ (K : Type*) [Field K] [CharZero K] (n q : ℕ) (hq : 2 ≤ q) :
    unitaryDeltaInv K (n + 1) q hq * signTwistFactor (residueUnit K q hq) (n + 2) =
      unitaryDeltaInv K n q hq := by
  apply mul_left_cancel₀ (unitaryDelta_ne_zero K hq (n + 1))
  have h1 := unitaryDelta_mul_inv K (n + 1) q hq
  rw [unitaryDelta_succ] at h1
  linear_combination h1 - unitaryDelta_mul_inv K n q hq
/-- Over `ℝ`, both `unitaryDelta` and `unitaryDeltaInv` are strictly positive for `q ≥ 2`. -/
theorem unitaryDelta_real_pos (n q : ℕ) (hq : 2 ≤ q) :
    0 < unitaryDelta (residueUnit ℝ q hq) (n + 1) ∧ 0 < unitaryDeltaInv ℝ n q hq := by
  have hpos : ∀ m : ℕ, 0 < unitaryDelta (residueUnit ℝ q hq) m := by
    intro m
    induction m with
    | zero =>
      rw [unitaryDelta_zero]
      exact one_pos
    | succ m ih =>
      rw [unitaryDelta_succ]
      exact mul_pos ih (signTwistFactor_real_pos hq (by omega))
  have hd : 0 < unitaryDelta (residueUnit ℝ q hq) (n + 1) := hpos (n + 1)
  refine ⟨hd, ?_⟩
  have hmul := unitaryDelta_mul_inv ℝ n q hq
  exact pos_of_mul_pos_right (hmul.symm ▸ one_pos) hd.le
/-- Compatibility of `unitaryDelta` at `(t ^ 2)⁻¹` when `q = r ^ 2` (`r ≥ 2`) and `t = r⁻¹`. -/
theorem unitaryDelta_halfStep_sq (K : Type*) [Field K] [CharZero K] {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    unitaryDelta ((((residueUnit K r hr)⁻¹) ^ 2)⁻¹) m =
      unitaryDelta (residueUnit K (r ^ 2) (by nlinarith)) m := by
  congr 1
  ext
  simp [residueUnit, inv_pow]

/-! ### 2. Unramified Satake Pairs, Conjugate-Self-Duality, and Local `L`-Factors -/
/-- Unramified Satake and volume parameters for the Gan–Gross–Prasad unitary pair `U_{n+1}(F_v) ×
U_n(F_v)` over a commutative ring `K`, packaging the Satake tuples `bigSatake : Fin (n + 1) → Kˣ`
and `smallSatake : Fin n → Kˣ`, the central half-step unit `halfStep : Kˣ` (`q_v^{-1/2}`), and the
compact parahoric volume `compactVol : K`. -/
structure BesselPair (K : Type*) [CommRing K] (n : ℕ) where
  /-- Unramified Satake parameter tuple `α : Fin (n + 1) → Kˣ` of `π_{n+1, v}`. -/
  bigSatake : Fin (n + 1) → Kˣ
  /-- Unramified Satake parameter tuple `β : Fin n → Kˣ` of `π_{n, v}`. -/
  smallSatake : Fin n → Kˣ
  /-- Central half-step parameter `t = q_v^{-1/2} ∈ Kˣ` with `t^2 = q_v⁻¹`. -/
  halfStep : Kˣ
  /-- Normalized volume `vol(U_n(O_v)) ∈ K` of the hyperspecial compact subgroup. -/
  compactVol : K
/-- Flat extensionality theorem for `BesselPair K n`. -/
@[scoped ext] theorem besselPair_ext {K : Type*} [CommRing K] {n : ℕ} {P Q : BesselPair K n}
    (hbig : P.bigSatake = Q.bigSatake) (hsmall : P.smallSatake = Q.smallSatake)
    (hhalf : P.halfStep = Q.halfStep) (hvol : P.compactVol = Q.compactVol) : P = Q := by
  rcases P with ⟨_, _, _, _⟩
  rcases Q with ⟨_, _, _, _⟩
  subst hbig hsmall hhalf hvol
  rfl
/-- Canonical non-constant `Inhabited` instance on `BesselPair K n` over any characteristic-zero
field `K`, assigning distinct positive integer units `(i + 1)` and `(j + 2)` and `t = 2⁻¹`. -/
scoped instance instInhabitedBesselPair (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Inhabited (BesselPair K n) :=
  ⟨{ bigSatake := fun i => Units.mk0 ((i.val + 1 : ℕ) : K) (Nat.cast_ne_zero.mpr (by omega))
     smallSatake := fun j => Units.mk0 ((j.val + 2 : ℕ) : K) (Nat.cast_ne_zero.mpr (by omega))
     halfStep := (residueUnit K 2 (le_refl 2))⁻¹
     compactVol := 1 }⟩
/-- Action of the product Weyl group `S_{n+1} × S_n` on `BesselPair K n`. -/
def permuteBesselPair {K : Type*} [CommRing K] {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (τ : Equiv.Perm (Fin n)) (P : BesselPair K n) : BesselPair K n where
  bigSatake := P.bigSatake ∘ σ
  smallSatake := P.smallSatake ∘ τ
  halfStep := P.halfStep
  compactVol := P.compactVol
/-- Contragredient Satake involution `(α, β) ↦ (α⁻¹, β⁻¹)` on `BesselPair K n`. -/
def dualBesselPair {K : Type*} [CommRing K] {n : ℕ} (P : BesselPair K n) : BesselPair K n where
  bigSatake := fun i => (P.bigSatake i)⁻¹
  smallSatake := fun j => (P.smallSatake j)⁻¹
  halfStep := P.halfStep
  compactVol := P.compactVol
/-- Contragredient duality on `BesselPair K n` is strictly involutive. -/
@[scoped simp]
theorem dualBesselPair_involutive {K : Type*} [CommRing K] {n : ℕ} (P : BesselPair K n) :
    dualBesselPair (dualBesselPair P) = P := by
  apply besselPair_ext
  · ext i
    simp [dualBesselPair]
  · ext j
    simp [dualBesselPair]
  · rfl
  · rfl
/-- Rescaling of the hyperspecial compact volume `compactVol` of `BesselPair K n` by `c : K`. -/
def scaleBesselVol {K : Type*} [CommRing K] {n : ℕ} (c : K) (P : BesselPair K n) :
    BesselPair K n where
  bigSatake := P.bigSatake
  smallSatake := P.smallSatake
  halfStep := P.halfStep
  compactVol := c * P.compactVol
/-- Degree-`m` Euler symmetric characteristic polynomial `∏_i (1 - α_i X)` of a Satake tuple. -/
def eulerSymProd {K : Type*} [CommRing K] {m : ℕ} (α : Fin m → Kˣ) (X : K) : K :=
  ∏ i : Fin m, (1 - (α i : K) * X)
/-- Central character Satake invariant `∏_i α_i ∈ Kˣ` of a Satake tuple. -/
def satakeCentralChar {K : Type*} [CommRing K] {m : ℕ} (α : Fin m → Kˣ) : Kˣ := ∏ i : Fin m, α i
/-- Full `S_m` Weyl permutation invariance of `eulerSymProd` and `satakeCentralChar`. -/
theorem eulerSymProd_perm {K : Type*} [CommRing K] {m : ℕ} (σ : Equiv.Perm (Fin m))
    (α : Fin m → Kˣ) (X : K) : eulerSymProd (α ∘ σ) X = eulerSymProd α X ∧
      satakeCentralChar (α ∘ σ) = satakeCentralChar α := by
  refine ⟨?_, ?_⟩
  · unfold eulerSymProd
    exact Equiv.prod_comp σ fun i => 1 - (α i : K) * X
  · unfold satakeCentralChar
    exact Equiv.prod_comp σ α
/-- Temperedness predicate requiring every Satake parameter `α_i ∈ ℂˣ` to lie on the unit circle
`‖(α i : ℂ)‖ = 1`. -/
def IsTemperedSatake (m : ℕ) (α : Fin m → ℂˣ) : Prop := ∀ i : Fin m, ‖(α i : ℂ)‖ = 1
/-- Conjugate-self-duality predicate on `α : Fin m → ℂˣ` requiring `conj(α_{σ(i)}) = α_i⁻¹` for
some Weyl permutation `σ ∈ S_m`. -/
def IsConjSelfDual (m : ℕ) (α : Fin m → ℂˣ) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, starRingEnd ℂ (α (σ i) : ℂ) = (((α i)⁻¹ : ℂˣ) : ℂ)
/-- Joint temperedness and real-normalization predicate on a complex `BesselPair ℂ n`, exercising
all four structure fields `bigSatake`, `smallSatake`, `halfStep`, and `compactVol`. -/
def IsTemperedPair {n : ℕ} (P : BesselPair ℂ n) : Prop :=
  IsTemperedSatake (n + 1) P.bigSatake ∧ IsTemperedSatake n P.smallSatake ∧
    (P.halfStep : ℂ).im = 0 ∧ P.compactVol.im = 0
/-- Every unit-norm complex unit `u : ℂˣ` satisfies `conj(u) = u⁻¹`. -/
theorem conj_eq_inv_of_unit_norm {u : ℂˣ} (hu : ‖(u : ℂ)‖ = 1) :
    starRingEnd ℂ (u : ℂ) = ((u⁻¹ : ℂˣ) : ℂ) := by
  apply mul_left_cancel₀ (Units.ne_zero u)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one, Units.mul_inv]
/-- Every tempered Satake tuple `α : Fin m → ℂˣ` is automatically conjugate-self-dual via the
identity Weyl element. -/
theorem isConjSelfDual_of_tempered {m : ℕ} {α : Fin m → ℂˣ} (hα : IsTemperedSatake m α) :
    IsConjSelfDual m α := ⟨Equiv.refl (Fin m), fun i => conj_eq_inv_of_unit_norm (hα i)⟩
/-- Temperedness of Satake tuples is preserved under both `S_m` Weyl permutations and
contragredient inversion. -/
theorem isTemperedSatake_symm {m : ℕ} {α : Fin m → ℂˣ} (hα : IsTemperedSatake m α)
    (σ : Equiv.Perm (Fin m)) :
    IsTemperedSatake m (α ∘ σ) ∧ IsTemperedSatake m (fun i => (α i)⁻¹) := by
  refine ⟨fun i => hα (σ i), fun i => ?_⟩
  rw [Units.val_inv_eq_inv_val, norm_inv, hα i, inv_one]
private theorem unit_mul_real_lt_one {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : |t| < 1) :
    ‖z * (t : ℂ)‖ < 1 ∧ 1 - z * (t : ℂ) ≠ 0 := by
  have hn : ‖z * (t : ℂ)‖ < 1 := by
    rwa [norm_mul, hz, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨hn, fun h0 => ?_⟩
  have h1 : z * (t : ℂ) = 1 := by linear_combination -h0
  have heq : ‖z * (t : ℂ)‖ = 1 := by rw [h1, norm_one]
  linarith
private theorem inv_q_lt_one_and_cast {q : ℕ} (hq : 2 ≤ q) :
    |(q : ℝ)⁻¹| < 1 ∧ (((residueUnit ℂ q hq)⁻¹ : ℂˣ) : ℂ) = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q))]
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hq : (2 : ℝ) ≤ q)]
  · rw [Units.val_inv_eq_inv_val, val_residueUnit]
    push_cast
    rfl
/-- Chiral Rankin–Selberg inverse `L`-factor `∏_{i, j} (1 - α_i β_j t)` at half-step `t`. -/
def rankinSelbergInv {K : Type*} [CommRing K] {n : ℕ} (α : Fin (n + 1) → Kˣ)
    (β : Fin n → Kˣ) (t : K) : K := ∏ i : Fin (n + 1), ∏ j : Fin n, (1 - (α i : K) * (β j : K) * t)
/-- Base-Change central Rankin–Selberg inverse `L`-factor `L(1/2, BC(π_{n+1,v}) × BC(π_{n,v}))⁻¹ =
∏_{i,j} (1 - α_i β_j t)(1 - α_i⁻¹ β_j⁻¹ t)`. -/
def baseChangeCentralInv {K : Type*} [CommRing K] {n : ℕ} (α : Fin (n + 1) → Kˣ)
    (β : Fin n → Kˣ) (t : K) : K :=
  rankinSelbergInv α β t * rankinSelbergInv (fun i => (α i)⁻¹) (fun j => (β j)⁻¹) t
/-- Full `S_{n+1} × S_n` Weyl invariance and contragredient `(α, β) ↦ (α⁻¹, β⁻¹)` symmetry of
`baseChangeCentralInv`. -/
theorem baseChangeCentralInv_symm {K : Type*} [CommRing K] {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin n))
    (α : Fin (n + 1) → Kˣ) (β : Fin n → Kˣ) (t : K) :
    baseChangeCentralInv (α ∘ σ) (β ∘ τ) t = baseChangeCentralInv α β t ∧
      baseChangeCentralInv (fun i => (α i)⁻¹) (fun j => (β j)⁻¹) t =
        baseChangeCentralInv α β t := by
  have hperm : ∀ (γ : Fin (n + 1) → Kˣ) (δ : Fin n → Kˣ),
      rankinSelbergInv (γ ∘ σ) (δ ∘ τ) t = rankinSelbergInv γ δ t := by
    intro γ δ
    unfold rankinSelbergInv
    calc
      (∏ i : Fin (n + 1), ∏ j : Fin n, (1 - (γ (σ i) : K) * (δ (τ j) : K) * t))
          = ∏ i : Fin (n + 1), ∏ j : Fin n, (1 - (γ (σ i) : K) * (δ j : K) * t) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            exact Equiv.prod_comp τ fun j => 1 - (γ (σ i) : K) * (δ j : K) * t
      _ = ∏ i : Fin (n + 1), ∏ j : Fin n, (1 - (γ i : K) * (δ j : K) * t) :=
            Equiv.prod_comp σ fun i => ∏ j : Fin n, (1 - (γ i : K) * (δ j : K) * t)
  refine ⟨?_, ?_⟩
  · unfold baseChangeCentralInv
    have h1 := hperm α β
    have h2 := hperm (fun i => (α i)⁻¹) (fun j => (β j)⁻¹)
    exact congrArg₂ (· * ·) h1 h2
  · unfold baseChangeCentralInv
    simp only [inv_inv]
    ring
/-- Guarded `Units.mk0` chiral Rankin–Selberg `L`-factor in `Kˣ` on the non-polar locus. -/
def rankinSelbergLUnit {K : Type*} [Field K] {n : ℕ} (α : Fin (n + 1) → Kˣ)
    (β : Fin n → Kˣ) (t : K) (hne : rankinSelbergInv α β t ≠ 0) : Kˣ :=
  (Units.mk0 (rankinSelbergInv α β t) hne)⁻¹
/-- Guarded `Units.mk0` central Base-Change `L`-factor `L(1/2, BC(π_{n+1,v}) × BC(π_{n,v}))` in
`Kˣ` on the non-polar locus. -/
def baseChangeLUnit {K : Type*} [Field K] {n : ℕ} (α : Fin (n + 1) → Kˣ)
    (β : Fin n → Kˣ) (t : K) (hne : baseChangeCentralInv α β t ≠ 0) : Kˣ :=
  (Units.mk0 (baseChangeCentralInv α β t) hne)⁻¹
/-- On the tempered locus `|α_i| = |β_j| = 1` with real `|t| < 1`, every chiral Rankin–Selberg
monomial `α_i β_j t` has norm `|t| < 1` and `rankinSelbergInv α β t ≠ 0`. -/
theorem rankinSelbergInv_tempered_ne_zero {n : ℕ} {α : Fin (n + 1) → ℂˣ}
    (hα : IsTemperedSatake (n + 1) α) {β : Fin n → ℂˣ} (hβ : IsTemperedSatake n β)
    {t : ℝ} (ht : |t| < 1) : rankinSelbergInv α β (t : ℂ) ≠ 0 := by
  unfold rankinSelbergInv
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  exact (unit_mul_real_lt_one (by rw [norm_mul, hα i, hβ j, one_mul]) ht).2
/-- On the tempered locus `|α_i| = |β_j| = 1` with real `|t| < 1`, `baseChangeCentralInv` equals a
strictly positive real number, hence is strictly nonzero. -/
theorem baseChangeCentralInv_real_pos {n : ℕ} {α : Fin (n + 1) → ℂˣ}
    (hα : IsTemperedSatake (n + 1) α) {β : Fin n → ℂˣ} (hβ : IsTemperedSatake n β)
    {t : ℝ} (ht : |t| < 1) : ∃ r : ℝ, 0 < r ∧ baseChangeCentralInv α β (t : ℂ) = (r : ℂ) := by
  let f : Fin (n + 1) → Fin n → ℝ := fun i j =>
    Complex.normSq (1 - (α i : ℂ) * (β j : ℂ) * (t : ℂ))
  have hf_pos : ∀ i j, 0 < f i j := fun i j =>
    Complex.normSq_pos.mpr (unit_mul_real_lt_one (by rw [norm_mul, hα i, hβ j, one_mul]) ht).2
  have hf_eq : ∀ i j, (1 - (α i : ℂ) * (β j : ℂ) * (t : ℂ)) *
        (1 - (((α i)⁻¹ : ℂˣ) : ℂ) * (((β j)⁻¹ : ℂˣ) : ℂ) * (t : ℂ)) = (f i j : ℂ) := by
    intro i j
    dsimp [f]
    rw [← Complex.mul_conj]
    congr 1
    simp only [map_sub, map_one, map_mul, Complex.conj_ofReal,
      conj_eq_inv_of_unit_norm (hα i), conj_eq_inv_of_unit_norm (hβ j)]
  refine ⟨∏ i : Fin (n + 1), ∏ j : Fin n, f i j,
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hf_pos i j, ?_⟩
  unfold baseChangeCentralInv rankinSelbergInv
  rw [← Finset.prod_mul_distrib]
  have hprod : (∏ x : Fin (n + 1), (∏ j : Fin n, (1 - (α x : ℂ) * (β j : ℂ) * (t : ℂ))) *
      ∏ j : Fin n, (1 - (((α x)⁻¹ : ℂˣ) : ℂ) * (((β j)⁻¹ : ℂˣ) : ℂ) * (t : ℂ))) =
      ∏ i : Fin (n + 1), ∏ j : Fin n, (f i j : ℂ) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hf_eq i j
  rw [hprod]
  push_cast
  rfl
/-- Nonvanishing of `baseChangeCentralInv` on the tempered locus for `|t| < 1`. -/
theorem baseChangeCentralInv_tempered_ne_zero {n : ℕ} {α : Fin (n + 1) → ℂˣ}
    (hα : IsTemperedSatake (n + 1) α) {β : Fin n → ℂˣ} (hβ : IsTemperedSatake n β)
    {t : ℝ} (ht : |t| < 1) : baseChangeCentralInv α β (t : ℂ) ≠ 0 := by
  obtain ⟨r, hr_pos, hr_eq⟩ := baseChangeCentralInv_real_pos hα hβ ht
  rw [hr_eq]
  exact Complex.ofReal_ne_zero.mpr hr_pos.ne'
/-- Adjoint inverse `L`-factor `∏_{i, j} (1 - α_i α_j⁻¹ x)` for `GL_m` / base-changed `U_m`. -/
def adjointInv {K : Type*} [CommRing K] {m : ℕ} (α : Fin m → Kˣ) (x : K) : K :=
  ∏ i : Fin m, ∏ j : Fin m, (1 - (α i : K) * (((α j)⁻¹ : Kˣ) : K) * x)
/-- Explicit product expansion of `adjointInv`. -/
theorem adjointInv_def {K : Type*} [CommRing K] {m : ℕ} (α : Fin m → Kˣ) (x : K) :
    adjointInv α x = ∏ i : Fin m, ∏ j : Fin m, (1 - (α i : K) * (((α j)⁻¹ : Kˣ) : K) * x) :=
  rfl
/-- Sign-twisted Asai inverse `L`-factor `∏_{i, j} (1 - ε α_i α_j⁻¹ x)` with sign twist `ε`. -/
def asaiTwistedInv {K : Type*} [CommRing K] {m : ℕ} (α : Fin m → Kˣ) (ε x : K) : K :=
  ∏ i : Fin m, ∏ j : Fin m, (1 - ε * (α i : K) * (((α j)⁻¹ : Kˣ) : K) * x)
/-- At `ε = 1`, `asaiTwistedInv α 1 x` reduces identically to `adjointInv α x`. -/
@[scoped simp]
theorem asaiTwistedInv_one {K : Type*} [CommRing K] {m : ℕ} (α : Fin m → Kˣ) (x : K) :
    asaiTwistedInv α 1 x = adjointInv α x := by
  unfold asaiTwistedInv adjointInv
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  ring
/-- Full `S_m` Weyl invariance and contragredient `α ↦ α⁻¹` invariance of `adjointInv`. -/
theorem adjointInv_symm {K : Type*} [CommRing K] {m : ℕ} (σ : Equiv.Perm (Fin m))
    (α : Fin m → Kˣ) (x : K) : adjointInv (α ∘ σ) x = adjointInv α x ∧
      adjointInv (fun i => (α i)⁻¹) x = adjointInv α x := by
  refine ⟨?_, ?_⟩
  · unfold adjointInv
    calc
      (∏ i : Fin m, ∏ j : Fin m, (1 - (α (σ i) : K) * (((α (σ j))⁻¹ : Kˣ) : K) * x))
          = ∏ i : Fin m, ∏ j : Fin m, (1 - (α (σ i) : K) * (((α j)⁻¹ : Kˣ) : K) * x) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            exact Equiv.prod_comp σ fun j => 1 - (α (σ i) : K) * (((α j)⁻¹ : Kˣ) : K) * x
      _ = ∏ i : Fin m, ∏ j : Fin m, (1 - (α i : K) * (((α j)⁻¹ : Kˣ) : K) * x) :=
            Equiv.prod_comp σ fun i => ∏ j : Fin m, (1 - (α i : K) * (((α j)⁻¹ : Kˣ) : K) * x)
  · unfold adjointInv
    simp only [inv_inv]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    ring
/-- Guarded `Units.mk0` Adjoint `L`-factor `L(1, π_v, Ad)` in `Kˣ` on the non-polar locus. -/
def adjointLUnit {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) (x : K)
    (hne : adjointInv α x ≠ 0) : Kˣ := (Units.mk0 (adjointInv α x) hne)⁻¹
/-- Explicit norm bound on the tempered locus at `q_v⁻¹` (`q_v ≥ 2`): every Adjoint root term has
exact norm `‖α_i α_j⁻¹ q_v⁻¹‖ = q_v⁻¹ ≤ 1 / 2 < 1`. -/
theorem norm_adjoint_term_inv_q {m q : ℕ} (hq : 2 ≤ q) {α : Fin m → ℂˣ}
    (hα : IsTemperedSatake m α) (i j : Fin m) :
    ‖(α i : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) * (((residueUnit ℂ q hq)⁻¹ : ℂˣ) : ℂ)‖ = (q : ℝ)⁻¹ ∧
      (q : ℝ)⁻¹ ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by
  have hinv_j : ‖(((α j)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv, hα j, inv_one]
  have hinv_q : ‖(((residueUnit ℂ q hq)⁻¹ : ℂˣ) : ℂ)‖ = (q : ℝ)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, val_residueUnit, norm_inv, Complex.norm_natCast]
  have hle : (q : ℝ)⁻¹ ≤ 1 / 2 := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [one_div]
    exact inv_anti₀ (by norm_num) hq2
  refine ⟨?_, hle, by norm_num⟩
  rw [norm_mul, norm_mul, hα i, hinv_j, hinv_q, one_mul, one_mul]
/-- On the tempered locus `|α_i| = 1` with real `|x| < 1`, `adjointInv α x` equals a strictly
positive real number. -/
theorem adjointInv_real_pos {m : ℕ} {α : Fin m → ℂˣ} (hα : IsTemperedSatake m α)
    {x : ℝ} (hx_lt : |x| < 1) : ∃ r : ℝ, 0 < r ∧ adjointInv α (x : ℂ) = (r : ℂ) := by
  induction m with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    simp [adjointInv]
  | succ m ih =>
    obtain ⟨rtail, hrtail_pos, hrtail_eq⟩ := ih (hα := fun i => hα i.succ)
    have hdiag_pos : 0 < 1 - x := by linarith [abs_lt.mp hx_lt]
    have hdiag : (1 - (α 0 : ℂ) * (((α 0)⁻¹ : ℂˣ) : ℂ) * (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by
      rw [Units.mul_inv, one_mul]
      push_cast
      ring
    let pairReal : Fin m → ℝ := fun j =>
      Complex.normSq (1 - (α 0 : ℂ) * (((α j.succ)⁻¹ : ℂˣ) : ℂ) * (x : ℂ))
    have hpair_pos : ∀ j : Fin m, 0 < pairReal j := fun j =>
      Complex.normSq_pos.mpr (unit_mul_real_lt_one (by
        rw [norm_mul, hα 0, Units.val_inv_eq_inv_val, norm_inv, hα j.succ, inv_one, one_mul])
        hx_lt).2
    have hpair_eq : ∀ j : Fin m, (1 - (α 0 : ℂ) * (((α j.succ)⁻¹ : ℂˣ) : ℂ) * (x : ℂ)) *
        (1 - (α j.succ : ℂ) * (((α 0)⁻¹ : ℂˣ) : ℂ) * (x : ℂ)) = (pairReal j : ℂ) := by
      intro j
      dsimp [pairReal]
      rw [← Complex.mul_conj]
      congr 1
      have hc0 := conj_eq_inv_of_unit_norm (hα 0)
      have hcj := conj_eq_inv_of_unit_norm (hα j.succ)
      have hcinv : starRingEnd ℂ (((α j.succ)⁻¹ : ℂˣ) : ℂ) = (α j.succ : ℂ) := by
        have h1 := congrArg (starRingEnd ℂ) hcj
        rw [RingHomCompTriple.comp_apply, RingHom.id_apply] at h1
        exact h1.symm
      simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, hc0, hcinv]
      ring
    refine ⟨(1 - x) * (∏ j : Fin m, pairReal j) * rtail,
      mul_pos (mul_pos hdiag_pos (Finset.prod_pos fun j _ => hpair_pos j)) hrtail_pos, ?_⟩
    unfold adjointInv
    rw [Fin.prod_univ_succ]
    simp only [Fin.prod_univ_succ]
    rw [Finset.prod_mul_distrib]
    have htail : (∏ i : Fin m, ∏ j : Fin m,
        (1 - (α i.succ : ℂ) * (((α j.succ)⁻¹ : ℂˣ) : ℂ) * (x : ℂ))) = (rtail : ℂ) := hrtail_eq
    have hp : (∏ j : Fin m, (1 - (α 0 : ℂ) * (((α j.succ)⁻¹ : ℂˣ) : ℂ) * (x : ℂ))) *
        (∏ j : Fin m, (1 - (α j.succ : ℂ) * (((α 0)⁻¹ : ℂˣ) : ℂ) * (x : ℂ))) =
        ∏ j : Fin m, (pairReal j : ℂ) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => hpair_eq j
    rw [htail, hdiag]
    have hcast_r : (((1 - x) * (∏ j : Fin m, pairReal j) * rtail : ℝ) : ℂ) =
        ((1 - x : ℝ) : ℂ) * (∏ j : Fin m, (pairReal j : ℂ)) * (rtail : ℂ) := by
      push_cast
      ring
    rw [hcast_r]
    linear_combination ((1 - x : ℝ) : ℂ) * (rtail : ℂ) * hp
/-- Nonvanishing of `adjointInv` and `asaiTwistedInv` (for `‖ε‖ = 1`) on the tempered locus at
`q_v⁻¹` (`q_v ≥ 2`). -/
theorem adjointInv_tempered_ne_zero {m q : ℕ} (hq : 2 ≤ q) {α : Fin m → ℂˣ}
    (hα : IsTemperedSatake m α) {ε : ℂ} (hε : ‖ε‖ = 1) :
    adjointInv α (((residueUnit ℂ q hq)⁻¹ : ℂˣ) : ℂ) ≠ 0 ∧
      asaiTwistedInv α ε (((residueUnit ℂ q hq)⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
  obtain ⟨hlt, hcast⟩ := inv_q_lt_one_and_cast hq
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr_pos, hr_eq⟩ := adjointInv_real_pos hα hlt
    rw [hcast, hr_eq]
    exact Complex.ofReal_ne_zero.mpr hr_pos.ne'
  · unfold asaiTwistedInv
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    rw [hcast]
    exact (unit_mul_real_lt_one (by
      rw [norm_mul, norm_mul, hε, hα i, Units.val_inv_eq_inv_val, norm_inv, hα j, inv_one]
      norm_num) hlt).2

/-! ### 3. Casselman–Shalika Unramified Whittaker–Bessel Evaluation -/
/-- Regular torus injectivity predicate requiring distinct Satake eigenvalues `(α i : K)`. -/
def IsRegularSatake {K : Type*} [CommRing K] (m : ℕ) (α : Fin m → Kˣ) : Prop :=
  Function.Injective (fun i : Fin m => (α i : K))
/-- Weyl Vandermonde denominator `∏_{i < j} (α_i - α_j)` of a Satake tuple `α : Fin m → Kˣ`. -/
def weylDenom {K : Type*} [CommRing K] (m : ℕ) (α : Fin m → Kˣ) : K :=
  ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((α i : K) - (α j : K))
/-- Schur alternant matrix `(α_i^{λ_j + m - 1 - j})_{i, j}` attached to a coweight `lam`, written
via `Fin.rev j`. -/
def schurAlternantMatrix {K : Type*} [CommRing K] (m : ℕ) (α : Fin m → Kˣ)
    (lam : Fin m → ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => (α i : K) ^ (lam j + (Fin.rev j : ℕ))
/-- Total coweight degree `|λ| = ∑_j λ_j` governing the modulus half-shift `t^{|λ|}`. -/
def coweightDeg {m : ℕ} (lam : Fin m → ℕ) : ℕ := ∑ j : Fin m, lam j
/-- At the zero coweight `lam = 0`, `schurAlternantMatrix m α 0` coincides with Mathlib's
projective Vandermonde matrix `Matrix.projVandermonde 1 (fun i => (α i : K))`. -/
theorem schurAlternantMatrix_zero_eq {K : Type*} [CommRing K] (m : ℕ) (α : Fin m → Kˣ) :
    schurAlternantMatrix m α 0 = Matrix.projVandermonde 1 (fun i => (α i : K)) := by
  ext i j
  simp [schurAlternantMatrix, Matrix.projVandermonde_apply]
/-- Determinant evaluation `det(schurAlternantMatrix m α 0) = weylDenom m α` via
`Matrix.det_projVandermonde`. -/
theorem det_schurAlternantMatrix_zero {K : Type*} [CommRing K] (m : ℕ) (α : Fin m → Kˣ) :
    (schurAlternantMatrix m α 0).det = weylDenom m α := by
  rw [schurAlternantMatrix_zero_eq, Matrix.det_projVandermonde]
  unfold weylDenom
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp
/-- Strict nonvanishing of the Weyl Vandermonde denominator on the regular torus locus over an
integral domain. -/
theorem weylDenom_ne_zero_of_regular {K : Type*} [CommRing K] [IsDomain K] {m : ℕ}
    {α : Fin m → Kˣ} (hreg : IsRegularSatake m α) : weylDenom m α ≠ 0 := by
  unfold weylDenom
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
  exact sub_ne_zero.mpr fun heq => hij (hreg heq)
/-- Guarded unit in `Kˣ` for the Weyl Vandermonde denominator on `IsRegularSatake m α`. -/
def weylDenomUnit {K : Type*} [Field K] (m : ℕ) (α : Fin m → Kˣ)
    (hreg : IsRegularSatake m α) : Kˣ :=
  Units.mk0 (weylDenom m α) (weylDenom_ne_zero_of_regular hreg)
/-- Row-permutation sign-equivariance of `schurAlternantMatrix` and `weylDenom` under `S_m`. -/
theorem det_schurAlternantMatrix_perm {K : Type*} [CommRing K] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (α : Fin m → Kˣ) (lam : Fin m → ℕ) :
    (schurAlternantMatrix m (α ∘ σ) lam).det =
        (Equiv.Perm.sign σ : K) * (schurAlternantMatrix m α lam).det ∧
      weylDenom m (α ∘ σ) = (Equiv.Perm.sign σ : K) * weylDenom m α := by
  have hmat : ∀ μ : Fin m → ℕ,
      schurAlternantMatrix m (α ∘ σ) μ = (schurAlternantMatrix m α μ).submatrix σ id := by
    intro μ
    ext i j
    rfl
  refine ⟨?_, ?_⟩
  · rw [hmat lam, Matrix.det_permute]
  · rw [← det_schurAlternantMatrix_zero, ← det_schurAlternantMatrix_zero, hmat 0,
      Matrix.det_permute]
/-- Unshifted Schur character value `s_λ(α) = det(α_i^{λ_j + m - 1 - j}) · Δ(α)⁻¹` on regular
Satake tuples. -/
def schurCharVal {K : Type*} [Field K] (m : ℕ) (α : Fin m → Kˣ) (hreg : IsRegularSatake m α)
    (lam : Fin m → ℕ) : K :=
  (schurAlternantMatrix m α lam).det * (((weylDenomUnit m α hreg)⁻¹ : Kˣ) : K)
/-- Unramified Casselman–Shalika Whittaker–Bessel evaluation `W_α(ϖ^λ) = t^{|λ|} s_λ(α)` on regular
Satake tuples at dominant coweight `lam`. -/
def casselmanShalikaVal {K : Type*} [Field K] (m : ℕ) (α : Fin m → Kˣ)
    (hreg : IsRegularSatake m α) (t : K) (lam : Fin m → ℕ) : K :=
  t ^ coweightDeg lam * schurCharVal m α hreg lam
/-- Identity-coweight (`lam = 0`) specialization `schurCharVal m α hreg 0 = 1`. -/
@[scoped simp] theorem schurCharVal_zero {K : Type*} [Field K] (m : ℕ) (α : Fin m → Kˣ)
    (hreg : IsRegularSatake m α) : schurCharVal m α hreg 0 = 1 := by
  unfold schurCharVal
  rw [det_schurAlternantMatrix_zero]
  exact Units.mul_inv (weylDenomUnit m α hreg)
/-- Identity-coweight (`lam = 0`) specialization `casselmanShalikaVal m α hreg t 0 = 1`. -/
@[scoped simp] theorem casselmanShalikaVal_zero {K : Type*} [Field K] (m : ℕ) (α : Fin m → Kˣ)
    (hreg : IsRegularSatake m α) (t : K) : casselmanShalikaVal m α hreg t 0 = 1 := by
  unfold casselmanShalikaVal coweightDeg
  simp [schurCharVal_zero]
/-- Full `S_m` Weyl permutation invariance of `schurCharVal` and `casselmanShalikaVal`. -/
theorem casselmanShalikaVal_perm {K : Type*} [Field K] {m : ℕ} (σ : Equiv.Perm (Fin m))
    (α : Fin m → Kˣ) (hreg : IsRegularSatake m α) (t : K) (lam : Fin m → ℕ) :
    schurCharVal m (α ∘ σ) (hreg.comp σ.injective) lam = schurCharVal m α hreg lam ∧
      casselmanShalikaVal m (α ∘ σ) (hreg.comp σ.injective) t lam =
        casselmanShalikaVal m α hreg t lam := by
  obtain ⟨hdet, hden⟩ := det_schurAlternantMatrix_perm σ α lam
  have hreg_comp : IsRegularSatake m (α ∘ σ) := hreg.comp σ.injective
  have hne := weylDenom_ne_zero_of_regular hreg
  have hcomp_ne := weylDenom_ne_zero_of_regular hreg_comp
  have hschur : schurCharVal m (α ∘ σ) hreg_comp lam = schurCharVal m α hreg lam := by
    unfold schurCharVal weylDenomUnit
    rw [coe_inv_mk0, coe_inv_mk0, hdet]
    field_simp [hne, hcomp_ne]
    rw [hden]
    ring
  refine ⟨hschur, ?_⟩
  unfold casselmanShalikaVal
  rw [hschur]
/-- Degree-`k` homogeneous complete symmetric sum `∑_{r=0}^k α_0^r α_1^{k-r}` in two variables
written via `Fin.rev` without natural subtraction. -/
def homogSymTwo {K : Type*} [CommRing K] (α : Fin 2 → Kˣ) (k : ℕ) : K :=
  ∑ r : Fin (k + 1), (α 0 : K) ^ (r : ℕ) * (α 1 : K) ^ (Fin.rev r : ℕ)
/-- Explicit `2 × 2` Weyl denominator `weylDenom 2 α = α_0 - α_1` and Schur alternant determinant
`α_0^{k+1} - α_1^{k+1}` at dominant shell coweight `![k, 0]`. -/
theorem det_schurAlternant_two_shell {K : Type*} [CommRing K] (α : Fin 2 → Kˣ) (k : ℕ) :
    weylDenom 2 α = (α 0 : K) - (α 1 : K) ∧ (schurAlternantMatrix 2 α ![k, 0]).det =
        (α 0 : K) ^ (k + 1) - (α 1 : K) ^ (k + 1) := by
  refine ⟨?_, ?_⟩
  · unfold weylDenom
    rw [Fin.prod_univ_two]
    have hI0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have hI1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [hI0, hI1]
    simp
  · rw [Matrix.det_fin_two]
    unfold schurAlternantMatrix
    have hr0 : (Fin.rev (0 : Fin 2) : ℕ) = 1 := rfl
    have hr1 : (Fin.rev (1 : Fin 2) : ℕ) = 0 := rfl
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hr0, hr1, add_zero, pow_zero]
    ring
/-- Telescoping identity `(α_0 - α_1) * homogSymTwo α k = α_0^{k+1} - α_1^{k+1}` and rank-one
Casselman–Shalika formula `casselmanShalikaVal 2 α hreg t ![k, 0] = t^k homogSymTwo α k`. -/
theorem casselmanShalikaVal_two_shell {K : Type*} [Field K] (α : Fin 2 → Kˣ)
    (hreg : IsRegularSatake 2 α) (t : K) (k : ℕ) :
    weylDenom 2 α * homogSymTwo α k = (α 0 : K) ^ (k + 1) - (α 1 : K) ^ (k + 1) ∧
      schurCharVal 2 α hreg ![k, 0] = homogSymTwo α k ∧
      casselmanShalikaVal 2 α hreg t ![k, 0] = t ^ k * homogSymTwo α k := by
  obtain ⟨hden, hdet⟩ := det_schurAlternant_two_shell α k
  have htel : ∀ d : ℕ, ((α 0 : K) - (α 1 : K)) * homogSymTwo α d =
      (α 0 : K) ^ (d + 1) - (α 1 : K) ^ (d + 1) := by
    intro d
    induction d with
    | zero =>
      unfold homogSymTwo
      rw [Fin.sum_univ_one]
      have hr : (Fin.rev (0 : Fin (0 + 1)) : ℕ) = 0 := rfl
      rw [Fin.val_zero, hr]
      ring
    | succ d ih =>
      unfold homogSymTwo at ih ⊢
      rw [Fin.sum_univ_castSucc]
      have hrl : (Fin.rev (Fin.last (d + 1)) : ℕ) = 0 := by simp
      simp only [Fin.val_castSucc, Fin.rev_castSucc, Fin.val_succ, Fin.val_last]
      rw [hrl, pow_zero, mul_one]
      have hfactor : (∑ x : Fin (d + 1), (α 0 : K) ^ (x : ℕ) * (α 1 : K) ^ ((Fin.rev x : ℕ) + 1)) =
          (α 1 : K) * ∑ x : Fin (d + 1), (α 0 : K) ^ (x : ℕ) * (α 1 : K) ^ (Fin.rev x : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [pow_succ]
        ring
      rw [hfactor]
      linear_combination (α 1 : K) * ih
  have hmul : weylDenom 2 α * homogSymTwo α k = (α 0 : K) ^ (k + 1) - (α 1 : K) ^ (k + 1) := by
    rw [hden]
    exact htel k
  have hschur : schurCharVal 2 α hreg ![k, 0] = homogSymTwo α k := by
    apply mul_right_cancel₀ (weylDenom_ne_zero_of_regular hreg)
    unfold schurCharVal
    rw [mul_assoc]
    have hinv := Units.inv_mul (weylDenomUnit 2 α hreg)
    change (((weylDenomUnit 2 α hreg)⁻¹ : Kˣ) : K) * weylDenom 2 α = 1 at hinv
    rw [hinv, mul_one, hdet, ← hmul, mul_comm]
  refine ⟨hmul, hschur, ?_⟩
  unfold casselmanShalikaVal coweightDeg
  rw [Fin.sum_univ_two, hschur]
  simp
/-- Macdonald spherical matrix-coefficient shell weight `Φ_α(diag(ϖ^k, 1))` in rank one (`m = 2`)
at `x = t^2 = q_v⁻¹`, guarded by `1 + t^2 ≠ 0` and `IsRegularSatake 2 α`. -/
def macdonaldShellVal {K : Type*} [Field K] (α : Fin 2 → Kˣ) (hreg : IsRegularSatake 2 α)
    (t : K) (ht : 1 + t ^ 2 ≠ 0) (k : ℕ) : K :=
  t ^ k * ((α 0 : K) ^ (k + 1) - (α 1 : K) ^ (k + 1) -
    t ^ 2 * (α 0 : K) * (α 1 : K) * ((α 0 : K) ^ k * (((α 0)⁻¹ : Kˣ) : K) -
      (α 1 : K) ^ k * (((α 1)⁻¹ : Kˣ) : K))) *
    (((weylDenomUnit 2 α hreg)⁻¹ : Kˣ) : K) * (((Units.mk0 (1 + t ^ 2) ht)⁻¹ : Kˣ) : K)
/-- Identity-shell (`k = 0`) normalization `macdonaldShellVal α hreg t ht 0 = 1`. -/
@[scoped simp] theorem macdonaldShellVal_zero {K : Type*} [Field K] (α : Fin 2 → Kˣ)
    (hreg : IsRegularSatake 2 α) (t : K) (ht : 1 + t ^ 2 ≠ 0) :
    macdonaldShellVal α hreg t ht 0 = 1 := by
  unfold macdonaldShellVal weylDenomUnit
  obtain ⟨hden, _⟩ := det_schurAlternant_two_shell α 0
  have hu0 : (α 0 : K) * (((α 0)⁻¹ : Kˣ) : K) = 1 := Units.mul_inv (α 0)
  have hu1 : (α 1 : K) * (((α 1)⁻¹ : Kˣ) : K) = 1 := Units.mul_inv (α 1)
  have hw := weylDenom_ne_zero_of_regular hreg
  simp only [pow_zero, one_mul, coe_inv_mk0]
  field_simp [hw, ht]
  rw [hden]
  linear_combination -t ^ 2 * (α 1 : K) * hu0 + t ^ 2 * (α 0 : K) * hu1

/-! ### 4. Exact Ichino–Ikeda–Harris Unramified Spherical Matrix-Coefficient Identity -/
/-- Exact polynomial partial-fraction clearing identity for the rank-one Casselman–Shalika
Whittaker–Bessel geometric series over any commutative ring `K`. -/
theorem whittakerShell_clearing {K : Type*} [CommRing K] (α : Fin 2 → Kˣ) (β₀ : Kˣ) (t : K) :
    (α 0 : K) * (1 - (α 1 : K) * (β₀ : K) * t) -
      (α 1 : K) * (1 - (α 0 : K) * (β₀ : K) * t) = weylDenom 2 α := by
  obtain ⟨hden, _⟩ := det_schurAlternant_two_shell α 0
  rw [hden]
  ring
/-- Exact algebraic rational evaluation of the partial-fraction Whittaker–Bessel sum over any
field `K` on the regular non-polar locus. -/
theorem whittakerPartialFraction_eq {K : Type*} [Field K] (α : Fin 2 → Kˣ)
    (hreg : IsRegularSatake 2 α) (β₀ : Kˣ) (t : K)
    (h0 : 1 - (α 0 : K) * (β₀ : K) * t ≠ 0) (h1 : 1 - (α 1 : K) * (β₀ : K) * t ≠ 0) :
    ((α 0 : K) * (((Units.mk0 (1 - (α 0 : K) * (β₀ : K) * t) h0)⁻¹ : Kˣ) : K) -
        (α 1 : K) * (((Units.mk0 (1 - (α 1 : K) * (β₀ : K) * t) h1)⁻¹ : Kˣ) : K)) *
      (((weylDenomUnit 2 α hreg)⁻¹ : Kˣ) : K) =
      (((Units.mk0 ((1 - (α 0 : K) * (β₀ : K) * t) * (1 - (α 1 : K) * (β₀ : K) * t))
        (mul_ne_zero h0 h1))⁻¹ : Kˣ) : K) := by
  have hw := weylDenom_ne_zero_of_regular hreg
  have h1' : 1 - (β₀ : K) * t * (α 1 : K) ≠ 0 := fun h => h1 (by linear_combination h)
  unfold weylDenomUnit
  simp only [coe_inv_mk0]
  have hclear := whittakerShell_clearing α β₀ t
  field_simp [h0, h1, h1', hw]
  linear_combination hclear
/-- Real central half-residue parameter `t = (√q)⁻¹ = q^{-1/2}` attached to `q : ℕ`. -/
noncomputable def halfResidueReal (q : ℕ) : ℝ := (Real.sqrt (q : ℝ))⁻¹
/-- For `q ≥ 2`, `halfResidueReal q` satisfies `0 < t`, `t ≤ (√2)⁻¹`, `t < 1`, and `t^2 = q⁻¹`. -/
theorem halfResidueReal_bounds {q : ℕ} (hq : 2 ≤ q) :
    0 < halfResidueReal q ∧ halfResidueReal q ≤ (Real.sqrt 2)⁻¹ ∧
      halfResidueReal q < 1 ∧ (halfResidueReal q) ^ 2 = (q : ℝ)⁻¹ := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsq_le : Real.sqrt 2 ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt hq2
  have hpos : 0 < halfResidueReal q := inv_pos.mpr hsqq_pos
  have hle : halfResidueReal q ≤ (Real.sqrt 2)⁻¹ := inv_anti₀ hsq2_pos hsq_le
  have hgt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt1 : halfResidueReal q < 1 := by
    have hlt_inv : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
    exact lt_of_le_of_lt hle hlt_inv
  have hsq : (halfResidueReal q) ^ 2 = (q : ℝ)⁻¹ := by
    unfold halfResidueReal
    rw [inv_pow, Real.sq_sqrt (by linarith)]
  exact ⟨hpos, hle, hlt1, hsq⟩
/-- Iwasawa-shell Whittaker–Bessel integrand `β_0^m W_α(diag(ϖ^m, 1))` in rank one (`m : ℕ`). -/
def besselWhittakerShell {K : Type*} [Field K] (α : Fin 2 → Kˣ) (hreg : IsRegularSatake 2 α)
    (β₀ : Kˣ) (t : K) (m : ℕ) : K := (β₀ : K) ^ m * casselmanShalikaVal 2 α hreg t ![m, 0]
/-- Pointwise geometric decomposition of `besselWhittakerShell` into two damped eigenmodes. -/
theorem besselWhittakerShell_decomp {K : Type*} [Field K] (α : Fin 2 → Kˣ)
    (hreg : IsRegularSatake 2 α) (β₀ : Kˣ) (t : K) (m : ℕ) : besselWhittakerShell α hreg β₀ t m =
      ((α 0 : K) * ((α 0 : K) * (β₀ : K) * t) ^ m -
        (α 1 : K) * ((α 1 : K) * (β₀ : K) * t) ^ m) * (((weylDenomUnit 2 α hreg)⁻¹ : Kˣ) : K) := by
  unfold besselWhittakerShell casselmanShalikaVal schurCharVal coweightDeg
  obtain ⟨_, hdet⟩ := det_schurAlternant_two_shell α m
  rw [Fin.sum_univ_two, hdet]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
  ring
/-- Unconditional `Summable` convergence of the Iwasawa-shell Whittaker–Bessel series over `ℂ` for
tempered regular `α`, unit-norm `β₀`, and `q ≥ 2` (`t = halfResidueReal q`). -/
theorem summable_besselWhittakerShell {q : ℕ} (hq : 2 ≤ q) {α : Fin 2 → ℂˣ}
    (hreg : IsRegularSatake 2 α) (hα : IsTemperedSatake 2 α) {β₀ : ℂˣ} (hβ : ‖(β₀ : ℂ)‖ = 1) :
    Summable (besselWhittakerShell α hreg β₀ (halfResidueReal q : ℂ)) := by
  obtain ⟨hpos, _, hlt1, _⟩ := halfResidueReal_bounds hq
  have hnorm : ∀ i : Fin 2, ‖(α i : ℂ) * (β₀ : ℂ) * (halfResidueReal q : ℂ)‖ < 1 := by
    intro i
    rw [norm_mul, norm_mul, hα i, hβ, one_mul, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
    exact hlt1
  have hs0 := (summable_geometric_of_norm_lt_one (hnorm 0)).mul_left (α 0 : ℂ)
  have hs1 := (summable_geometric_of_norm_lt_one (hnorm 1)).mul_left (α 1 : ℂ)
  have hsub := (hs0.sub hs1).mul_right (((weylDenomUnit 2 α hreg)⁻¹ : ℂˣ) : ℂ)
  refine hsub.congr fun m => ?_
  exact (besselWhittakerShell_decomp α hreg β₀ (halfResidueReal q : ℂ) m).symm
/-- Exact closed geometric `tsum` evaluation of the rank-one Iwasawa-shell Whittaker–Bessel
integral over `ℂ` to the guarded central Rankin–Selberg `L(1/2)` factor. -/
theorem tsum_besselWhittakerShell_eq {q : ℕ} (hq : 2 ≤ q) {α : Fin 2 → ℂˣ}
    (hreg : IsRegularSatake 2 α) (hα : IsTemperedSatake 2 α) {β₀ : ℂˣ} (hβ : ‖(β₀ : ℂ)‖ = 1) :
    (∑' m : ℕ, besselWhittakerShell α hreg β₀ (halfResidueReal q : ℂ) m) *
        ((1 - (α 0 : ℂ) * (β₀ : ℂ) * (halfResidueReal q : ℂ)) *
          (1 - (α 1 : ℂ) * (β₀ : ℂ) * (halfResidueReal q : ℂ))) = 1 := by
  obtain ⟨hpos, _, _, _⟩ := halfResidueReal_bounds hq
  have habs : |halfResidueReal q| < 1 := by rwa [abs_of_pos hpos]
  have hbd : ∀ i : Fin 2, ‖(α i : ℂ) * (β₀ : ℂ) * (halfResidueReal q : ℂ)‖ < 1 ∧
      1 - (α i : ℂ) * (β₀ : ℂ) * (halfResidueReal q : ℂ) ≠ 0 := fun i =>
    unit_mul_real_lt_one (by rw [norm_mul, hα i, hβ, one_mul]) habs
  have hs0 := (summable_geometric_of_norm_lt_one (hbd 0).1).mul_left (α 0 : ℂ)
  have hs1 := (summable_geometric_of_norm_lt_one (hbd 1).1).mul_left (α 1 : ℂ)
  have hfun : besselWhittakerShell α hreg β₀ (halfResidueReal q : ℂ) =
      fun m => ((α 0 : ℂ) * ((α 0 : ℂ) * (β₀ : ℂ) * (halfResidueReal q : ℂ)) ^ m -
        (α 1 : ℂ) * ((α 1 : ℂ) * (β₀ : ℂ) * (halfResidueReal q : ℂ)) ^ m) *
        (((weylDenomUnit 2 α hreg)⁻¹ : ℂˣ) : ℂ) := funext fun m =>
    besselWhittakerShell_decomp α hreg β₀ (halfResidueReal q : ℂ) m
  rw [hfun, tsum_mul_right, Summable.tsum_sub hs0 hs1, tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_norm_lt_one (hbd 0).1, tsum_geometric_of_norm_lt_one (hbd 1).1]
  have hi0 := inv_mul_cancel₀ (hbd 0).2
  have hi1 := inv_mul_cancel₀ (hbd 1).2
  have hwu := Units.inv_mul (weylDenomUnit 2 α hreg)
  change (((weylDenomUnit 2 α hreg)⁻¹ : ℂˣ) : ℂ) * weylDenom 2 α = 1 at hwu
  have hclear := whittakerShell_clearing α β₀ (halfResidueReal q : ℂ)
  linear_combination
    (((weylDenomUnit 2 α hreg)⁻¹ : ℂˣ) : ℂ) * (α 0 : ℂ) *
      (1 - (α 1 : ℂ) * (β₀ : ℂ) * (halfResidueReal q : ℂ)) * hi0 -
    (((weylDenomUnit 2 α hreg)⁻¹ : ℂˣ) : ℂ) * (α 1 : ℂ) *
      (1 - (α 0 : ℂ) * (β₀ : ℂ) * (halfResidueReal q : ℂ)) * hi1 -
    -(((weylDenomUnit 2 α hreg)⁻¹ : ℂˣ) : ℂ) * hclear + hwu
/-- Hermitian squared modulus of the rank-one Whittaker–Bessel `tsum` recovers the central
Base-Change `L(1/2)` factor on `U_2(F_v) × U_1(F_v)`. -/
theorem normSq_tsum_besselWhittakerShell {q : ℕ} (hq : 2 ≤ q) {α : Fin 2 → ℂˣ}
    (hreg : IsRegularSatake 2 α) (hα : IsTemperedSatake 2 α) {β₀ : ℂˣ} (hβ : ‖(β₀ : ℂ)‖ = 1) :
    (Complex.normSq (∑' m : ℕ, besselWhittakerShell α hreg β₀ (halfResidueReal q : ℂ) m) : ℂ) *
      ((1 - (α 0 : ℂ) * (β₀ : ℂ) * (halfResidueReal q : ℂ)) *
        (1 - (α 1 : ℂ) * (β₀ : ℂ) * (halfResidueReal q : ℂ)) *
        (1 - (((α 0)⁻¹ : ℂˣ) : ℂ) * ((β₀⁻¹ : ℂˣ) : ℂ) * (halfResidueReal q : ℂ)) *
        (1 - (((α 1)⁻¹ : ℂˣ) : ℂ) * ((β₀⁻¹ : ℂˣ) : ℂ) * (halfResidueReal q : ℂ))) = 1 := by
  set S := ∑' m : ℕ, besselWhittakerShell α hreg β₀ (halfResidueReal q : ℂ) m
  have hS := tsum_besselWhittakerShell_eq hq hreg hα hβ
  have hSconj : starRingEnd ℂ S *
      ((1 - (((α 0)⁻¹ : ℂˣ) : ℂ) * ((β₀⁻¹ : ℂˣ) : ℂ) * (halfResidueReal q : ℂ)) *
        (1 - (((α 1)⁻¹ : ℂˣ) : ℂ) * ((β₀⁻¹ : ℂˣ) : ℂ) * (halfResidueReal q : ℂ))) = 1 := by
    have hc := congrArg (starRingEnd ℂ) hS
    simp only [map_mul, map_sub, map_one, Complex.conj_ofReal,
      conj_eq_inv_of_unit_norm (hα 0), conj_eq_inv_of_unit_norm (hα 1),
      conj_eq_inv_of_unit_norm hβ] at hc
    exact hc
  rw [← Complex.mul_conj]
  linear_combination (starRingEnd ℂ S *
    ((1 - (((α 0)⁻¹ : ℂˣ) : ℂ) * ((β₀⁻¹ : ℂˣ) : ℂ) * (halfResidueReal q : ℂ)) *
      (1 - (((α 1)⁻¹ : ℂˣ) : ℂ) * ((β₀⁻¹ : ℂˣ) : ℂ) * (halfResidueReal q : ℂ)))) * hS + hSconj
/-- Algebraic all-rank Ichino–Ikeda–Harris spherical Bessel period ratio on `P : BesselPair K n`
over any field `K`, guarded by explicit nonvanishing of `unitaryDelta` and
`baseChangeCentralInv` (`0` unguarded field division). -/
def besselPeriodAlg {K : Type*} [Field K] {n : ℕ} (P : BesselPair K n)
    (hDelta : unitaryDelta ((P.halfStep ^ 2)⁻¹) (n + 1) ≠ 0)
    (hRS : baseChangeCentralInv P.bigSatake P.smallSatake (P.halfStep : K) ≠ 0) : K :=
  P.compactVol * (((Units.mk0 (unitaryDelta ((P.halfStep ^ 2)⁻¹) (n + 1)) hDelta)⁻¹ : Kˣ) : K) *
    ((baseChangeLUnit P.bigSatake P.smallSatake (P.halfStep : K) hRS : Kˣ) : K) *
    adjointInv P.bigSatake ((P.halfStep : K) ^ 2) * adjointInv P.smallSatake ((P.halfStep : K) ^ 2)
/-- Explicit Euler-product expansion of `besselPeriodAlg` via inverse central factors. -/
theorem besselPeriodAlg_euler_def {K : Type*} [Field K] {n : ℕ} (P : BesselPair K n)
    (hDelta : unitaryDelta ((P.halfStep ^ 2)⁻¹) (n + 1) ≠ 0)
    (hRS : baseChangeCentralInv P.bigSatake P.smallSatake (P.halfStep : K) ≠ 0) :
    besselPeriodAlg P hDelta hRS =
      P.compactVol *
        (((Units.mk0 (unitaryDelta ((P.halfStep ^ 2)⁻¹) (n + 1)) hDelta)⁻¹ : Kˣ) : K) *
        ((∏ i : Fin (n + 1), ∏ j : Fin n,
            (1 - (P.bigSatake i : K) * (P.smallSatake j : K) * (P.halfStep : K))) *
          ∏ i : Fin (n + 1), ∏ j : Fin n,
            (1 - (((P.bigSatake i)⁻¹ : Kˣ) : K) * (((P.smallSatake j)⁻¹ : Kˣ) : K) *
              (P.halfStep : K)))⁻¹ *
        adjointInv P.bigSatake ((P.halfStep : K) ^ 2) *
        adjointInv P.smallSatake ((P.halfStep : K) ^ 2) := by
  unfold besselPeriodAlg baseChangeLUnit baseChangeCentralInv rankinSelbergInv
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
/-- Exact factorization of `besselPeriodAlg` via the guarded Adjoint `L`-units `adjointLUnit` in
the denominator when both Adjoint factors are non-polar. -/
theorem besselPeriodAlg_eq_div_adjoint {K : Type*} [Field K] {n : ℕ}
    (P : BesselPair K n) (hDelta : unitaryDelta ((P.halfStep ^ 2)⁻¹) (n + 1) ≠ 0)
    (hRS : baseChangeCentralInv P.bigSatake P.smallSatake (P.halfStep : K) ≠ 0)
    (hAdBig : adjointInv P.bigSatake ((P.halfStep : K) ^ 2) ≠ 0)
    (hAdSmall : adjointInv P.smallSatake ((P.halfStep : K) ^ 2) ≠ 0) :
    besselPeriodAlg P hDelta hRS *
        ((adjointLUnit P.bigSatake ((P.halfStep : K) ^ 2) hAdBig : Kˣ) : K) *
        ((adjointLUnit P.smallSatake ((P.halfStep : K) ^ 2) hAdSmall : Kˣ) : K) =
      P.compactVol *
        (((Units.mk0 (unitaryDelta ((P.halfStep ^ 2)⁻¹) (n + 1)) hDelta)⁻¹ : Kˣ) : K) *
        ((baseChangeLUnit P.bigSatake P.smallSatake (P.halfStep : K) hRS : Kˣ) : K) := by
  unfold besselPeriodAlg adjointLUnit
  simp only [coe_inv_mk0]
  field_simp
/-- Full `S_{n+1} × S_n` Weyl invariance, contragredient duality symmetry, and compact-volume
linearity of `besselPeriodAlg`. -/
theorem besselPeriodAlg_invariance {K : Type*} [Field K] {n : ℕ}
    (P : BesselPair K n) (σ : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin n)) (c : K)
    (hDelta : unitaryDelta ((P.halfStep ^ 2)⁻¹) (n + 1) ≠ 0)
    (hRS : baseChangeCentralInv P.bigSatake P.smallSatake (P.halfStep : K) ≠ 0) :
    besselPeriodAlg (permuteBesselPair σ τ P) hDelta
        ((baseChangeCentralInv_symm σ τ P.bigSatake P.smallSatake (P.halfStep : K)).1.symm ▸ hRS) =
      besselPeriodAlg P hDelta hRS ∧ besselPeriodAlg (dualBesselPair P) hDelta
        ((baseChangeCentralInv_symm 1 1 P.bigSatake P.smallSatake (P.halfStep : K)).2.symm ▸ hRS) =
      besselPeriodAlg P hDelta hRS ∧
      besselPeriodAlg (scaleBesselVol c P) hDelta hRS = c * besselPeriodAlg P hDelta hRS := by
  obtain ⟨hRS_perm, hRS_dual⟩ :=
    baseChangeCentralInv_symm σ τ P.bigSatake P.smallSatake (P.halfStep : K)
  obtain ⟨hAdBig_perm, hAdBig_dual⟩ := adjointInv_symm σ P.bigSatake ((P.halfStep : K) ^ 2)
  obtain ⟨hAdSm_perm, hAdSm_dual⟩ := adjointInv_symm τ P.smallSatake ((P.halfStep : K) ^ 2)
  have hbc_perm : ((baseChangeLUnit (P.bigSatake ∘ σ) (P.smallSatake ∘ τ) (P.halfStep : K)
      (hRS_perm.symm ▸ hRS) : Kˣ) : K) =
      ((baseChangeLUnit P.bigSatake P.smallSatake (P.halfStep : K) hRS : Kˣ) : K) := by
    simp only [baseChangeLUnit, coe_inv_mk0, hRS_perm]
  have hbc_dual : ((baseChangeLUnit (fun i => (P.bigSatake i)⁻¹) (fun j => (P.smallSatake j)⁻¹)
      (P.halfStep : K)
      ((baseChangeCentralInv_symm 1 1 P.bigSatake P.smallSatake
        (P.halfStep : K)).2.symm ▸ hRS) : Kˣ) : K) =
      ((baseChangeLUnit P.bigSatake P.smallSatake (P.halfStep : K) hRS : Kˣ) : K) := by
    simp only [baseChangeLUnit, coe_inv_mk0, hRS_dual]
  refine ⟨?_, ?_, ?_⟩
  · unfold besselPeriodAlg permuteBesselPair
    dsimp only
    rw [hbc_perm, hAdBig_perm, hAdSm_perm]
  · unfold besselPeriodAlg dualBesselPair
    dsimp only
    rw [hbc_dual, hAdBig_dual, hAdSm_dual]
  · unfold besselPeriodAlg scaleBesselVol
    dsimp only
    ring
/-- Analytic Ichino–Ikeda–Harris unramified spherical Bessel period `vol₀ · Δ_{U_{n+1},v}(q)⁻¹ ·
L(1/2, BC(π_{n+1,v}) × BC(π_{n,v})) / (L(1, Ad) L(1, Ad))` over `ℂ` for tempered Satake tuples (`n
≥ 1`, `q ≥ 2`, `0` unguarded division). -/
noncomputable def ichinoIkedaPeriod (n q : ℕ) (hq : 2 ≤ q)
    (α : Fin (n + 1) → ℂˣ) (hα : IsTemperedSatake (n + 1) α)
    (β : Fin n → ℂˣ) (hβ : IsTemperedSatake n β) (vol₀ : ℝ) : ℂ :=
  (vol₀ : ℂ) * unitaryDeltaInv ℂ n q hq * ((baseChangeLUnit α β (halfResidueReal q : ℂ)
      (baseChangeCentralInv_tempered_ne_zero hα hβ
        (by
          obtain ⟨hpos, _, hlt1, _⟩ := halfResidueReal_bounds hq
          rwa [abs_of_pos hpos])) : ℂˣ) : ℂ) *
    (((adjointLUnit α (((residueUnit ℂ q hq)⁻¹ : ℂˣ) : ℂ)
      (adjointInv_tempered_ne_zero hq hα norm_one).1)⁻¹ : ℂˣ) : ℂ) *
    (((adjointLUnit β (((residueUnit ℂ q hq)⁻¹ : ℂˣ) : ℂ)
      (adjointInv_tempered_ne_zero hq hβ norm_one).1)⁻¹ : ℂˣ) : ℂ)
/-- Full `S_{n+1} × S_n` Weyl invariance, contragredient symmetry, and compact-volume linearity of
`ichinoIkedaPeriod` over `ℂ`. -/
theorem ichinoIkedaPeriod_symm (n q : ℕ) (hq : 2 ≤ q)
    (α : Fin (n + 1) → ℂˣ) (hα : IsTemperedSatake (n + 1) α)
    (β : Fin n → ℂˣ) (hβ : IsTemperedSatake n β)
    (σ : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin n)) (c vol₀ : ℝ) :
    ichinoIkedaPeriod n q hq (α ∘ σ) (isTemperedSatake_symm hα σ).1
        (β ∘ τ) (isTemperedSatake_symm hβ τ).1 vol₀ =
      ichinoIkedaPeriod n q hq α hα β hβ vol₀ ∧
      ichinoIkedaPeriod n q hq (fun i => (α i)⁻¹) (isTemperedSatake_symm hα 1).2
        (fun j => (β j)⁻¹) (isTemperedSatake_symm hβ 1).2 vol₀ =
      ichinoIkedaPeriod n q hq α hα β hβ vol₀ ∧ ichinoIkedaPeriod n q hq α hα β hβ (c * vol₀) =
        (c : ℂ) * ichinoIkedaPeriod n q hq α hα β hβ vol₀ := by
  have had_inv : ∀ {m : ℕ} (γ : Fin m → ℂˣ)
      (hne : adjointInv γ (((residueUnit ℂ q hq)⁻¹ : ℂˣ) : ℂ) ≠ 0),
      (((adjointLUnit γ (((residueUnit ℂ q hq)⁻¹ : ℂˣ) : ℂ) hne)⁻¹ : ℂˣ) : ℂ) =
        adjointInv γ (((residueUnit ℂ q hq)⁻¹ : ℂˣ) : ℂ) := by
    intro m γ hne
    unfold adjointLUnit
    rw [inv_inv]
    rfl
  obtain ⟨hRS_perm, hRS_dual⟩ := baseChangeCentralInv_symm σ τ α β (halfResidueReal q : ℂ)
  obtain ⟨hAdBig_perm, hAdBig_dual⟩ := adjointInv_symm σ α (((residueUnit ℂ q hq)⁻¹ : ℂˣ) : ℂ)
  obtain ⟨hAdSm_perm, hAdSm_dual⟩ := adjointInv_symm τ β (((residueUnit ℂ q hq)⁻¹ : ℂˣ) : ℂ)
  refine ⟨?_, ?_, ?_⟩
  · unfold ichinoIkedaPeriod
    rw [had_inv, had_inv, had_inv, had_inv, hAdBig_perm, hAdSm_perm]
    simp only [baseChangeLUnit, coe_inv_mk0, hRS_perm]
  · unfold ichinoIkedaPeriod
    rw [had_inv, had_inv, had_inv, had_inv, hAdBig_dual, hAdSm_dual]
    simp only [baseChangeLUnit, coe_inv_mk0, hRS_dual]
  · unfold ichinoIkedaPeriod
    push_cast
    ring
/-- Reality (`im = 0`) and strict positivity (`0 < re`) of `ichinoIkedaPeriod` on the tempered
unitary locus over `ℂ` whenever `vol₀ > 0` and `q ≥ 2`. -/
theorem ichinoIkedaPeriod_re_pos (n q : ℕ) (hq : 2 ≤ q)
    (α : Fin (n + 1) → ℂˣ) (hα : IsTemperedSatake (n + 1) α)
    (β : Fin n → ℂˣ) (hβ : IsTemperedSatake n β) {vol₀ : ℝ} (hvol : 0 < vol₀) :
    (ichinoIkedaPeriod n q hq α hα β hβ vol₀).im = 0 ∧
      0 < (ichinoIkedaPeriod n q hq α hα β hβ vol₀).re := by
  obtain ⟨hpos_t, _, hlt1_t, _⟩ := halfResidueReal_bounds hq
  have habs_t : |halfResidueReal q| < 1 := by rwa [abs_of_pos hpos_t]
  obtain ⟨habs_q, hq_cast⟩ := inv_q_lt_one_and_cast hq
  obtain ⟨rRS, hrRS_pos, hrRS_eq⟩ := baseChangeCentralInv_real_pos hα hβ habs_t
  obtain ⟨rAdA, hrAdA_pos, hrAdA_eq⟩ := adjointInv_real_pos hα habs_q
  obtain ⟨rAdB, hrAdB_pos, hrAdB_eq⟩ := adjointInv_real_pos hβ habs_q
  obtain ⟨_, hDelta_pos⟩ := unitaryDelta_real_pos n q hq
  have hDelta_cpx : unitaryDeltaInv ℂ n q hq = ((unitaryDeltaInv ℝ n q hq : ℝ) : ℂ) := by
    apply mul_left_cancel₀ (unitaryDelta_ne_zero ℂ hq (n + 1))
    rw [unitaryDelta_mul_inv]
    have hR := unitaryDelta_mul_inv ℝ n q hq
    have hcast : unitaryDelta (residueUnit ℂ q hq) (n + 1) =
        ((unitaryDelta (residueUnit ℝ q hq) (n + 1) : ℝ) : ℂ) := by
      unfold unitaryDelta signTwistFactor
      push_cast
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [residueUnit]
    rw [hcast, ← Complex.ofReal_mul, hR, Complex.ofReal_one]
  have hRS_cpx : ((baseChangeLUnit α β (halfResidueReal q : ℂ)
      (baseChangeCentralInv_tempered_ne_zero hα hβ habs_t) : ℂˣ) : ℂ) = ((rRS⁻¹ : ℝ) : ℂ) := by
    unfold baseChangeLUnit
    rw [Units.val_inv_eq_inv_val]
    change (baseChangeCentralInv α β (halfResidueReal q : ℂ))⁻¹ = ((rRS⁻¹ : ℝ) : ℂ)
    rw [hrRS_eq, Complex.ofReal_inv]
  let rTot : ℝ := vol₀ * unitaryDeltaInv ℝ n q hq * rRS⁻¹ * rAdA * rAdB
  have hrTot_pos : 0 < rTot :=
    mul_pos (mul_pos (mul_pos (mul_pos hvol hDelta_pos) (inv_pos.mpr hrRS_pos)) hrAdA_pos)
      hrAdB_pos
  have heq : ichinoIkedaPeriod n q hq α hα β hβ vol₀ = (rTot : ℂ) := by
    unfold ichinoIkedaPeriod adjointLUnit
    simp only [inv_inv]
    change (vol₀ : ℂ) * unitaryDeltaInv ℂ n q hq *
      ((baseChangeLUnit α β (halfResidueReal q : ℂ) _ : ℂˣ) : ℂ) *
      adjointInv α (((residueUnit ℂ q hq)⁻¹ : ℂˣ) : ℂ) *
      adjointInv β (((residueUnit ℂ q hq)⁻¹ : ℂˣ) : ℂ) = (rTot : ℂ)
    rw [hDelta_cpx, hRS_cpx, hq_cast, hrAdA_eq, hrAdB_eq]
    dsimp [rTot]
    push_cast
    ring
  rw [heq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, hrTot_pos⟩

/-! ### 5. Ground Realizations at `q_v = 4` (`r = 2`) and Sharpness Counterexamples -/
/-- Imaginary unit `i ∈ ℂˣ` constructed via `Units.mk0`. -/
noncomputable def imagUnitCpx : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
/-- Pythagorean unit-circle element `(3 + 4i) / 5 ∈ ℂˣ` constructed via `Units.mk0`. -/
noncomputable def pythagUnitPos : ℂˣ :=
  Units.mk0 ((3 + 4 * Complex.I) / 5) (by norm_num [Complex.ext_iff])
/-- Conjugate Pythagorean unit-circle element `(3 - 4i) / 5 ∈ ℂˣ` constructed via `Units.mk0`. -/
noncomputable def pythagUnitNeg : ℂˣ :=
  Units.mk0 ((3 - 4 * Complex.I) / 5) (by norm_num [Complex.ext_iff])
/-- Ground unit-norm verification for `imagUnitCpx`, `pythagUnitPos`, and `pythagUnitNeg`. -/
theorem pythagUnits_norm_eq_one :
    ‖(imagUnitCpx : ℂ)‖ = 1 ∧ ‖(pythagUnitPos : ℂ)‖ = 1 ∧ ‖(pythagUnitNeg : ℂ)‖ = 1 := by
  have hsq_pos : Complex.normSq ((3 + 4 * Complex.I) / 5) = 1 := by
    rw [Complex.normSq_apply]
    norm_num
  have hsq_neg : Complex.normSq ((3 - 4 * Complex.I) / 5) = 1 := by
    rw [Complex.normSq_apply]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · change ‖Complex.I‖ = 1
    exact Complex.norm_I
  · change ‖(3 + 4 * Complex.I) / 5‖ = 1
    rw [Complex.norm_def, hsq_pos, Real.sqrt_one]
  · change ‖(3 - 4 * Complex.I) / 5‖ = 1
    rw [Complex.norm_def, hsq_neg, Real.sqrt_one]
/-- Rank-one (`U_2 × U_1`) regular Satake tuple `![1, -1]` over `ℚ`. -/
def rankOneAlphaRat : Fin 2 → ℚˣ := ![1, -1]
/-- Rank-one (`U_2 × U_1`) regular tempered Satake tuple `![1, -1]` over `ℂ`. -/
noncomputable def rankOneAlphaCpx : Fin 2 → ℂˣ := ![1, -1]
/-- Non-tempered conjugate-self-dual complementary-series tuple `![2, 2⁻¹]` over `ℂ`. -/
noncomputable def complementaryAlphaCpx : Fin 2 → ℂˣ :=
  ![residueUnit ℂ 2 (le_refl 2), (residueUnit ℂ 2 (le_refl 2))⁻¹]
/-- Ground producer 1 for `BesselPair`: rational rank-two (`U_3 × U_2`) pair at `q_v = 4`
(`r = 2`, `t = 1/2`, `vol₀ = 75/64`) with pairwise distinct Satake entries. -/
def besselPairRatTwo : BesselPair ℚ 2 where
  bigSatake := ![1, -1, Units.mk0 (3 / 2 : ℚ) (by norm_num)]
  smallSatake := ![Units.mk0 (2 / 3 : ℚ) (by norm_num), Units.mk0 (-2 / 3 : ℚ) (by norm_num)]
  halfStep := Units.mk0 (1 / 2 : ℚ) (by norm_num)
  compactVol := 75 / 64
/-- Ground producer 2 for `BesselPair`: tempered unitary rank-two (`U_3 × U_2`) pair over
`ℂ` at `q_v = 4` (`t = 1/2`, `vol₀ = 1`) with Gaussian and Pythagorean eigenvalues. -/
noncomputable def besselPairCpxTwoA : BesselPair ℂ 2 where
  bigSatake := ![1, imagUnitCpx, -imagUnitCpx]
  smallSatake := ![pythagUnitPos, pythagUnitNeg]
  halfStep := Units.mk0 (1 / 2 : ℂ) (by norm_num)
  compactVol := 1
/-- Ground producer 3 for `BesselPair`: distinct tempered unitary rank-two (`U_3 × U_2`)
pair over `ℂ` at `q_v = 4` (`t = 1/2`, `vol₀ = 75/64`). -/
noncomputable def besselPairCpxTwoB : BesselPair ℂ 2 where
  bigSatake := ![-1, pythagUnitPos, pythagUnitNeg]
  smallSatake := ![imagUnitCpx, -imagUnitCpx]
  halfStep := Units.mk0 (1 / 2 : ℂ) (by norm_num)
  compactVol := 75 / 64
private theorem isRegular_two {K : Type*} [CommRing K] {u₀ u₁ : Kˣ}
    (hne : (u₀ : K) ≠ (u₁ : K)) : IsRegularSatake 2 ![u₀, u₁] := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · rfl
    · exact absurd hij hne
  · fin_cases j
    · exact absurd hij.symm hne
    · rfl
/-- Ground regularity witness for `rankOneAlphaRat`, `rankOneAlphaCpx`, and `besselPairRatTwo`. -/
theorem isRegularSatake_ground :
    IsRegularSatake 2 rankOneAlphaRat ∧ IsRegularSatake 2 rankOneAlphaCpx ∧
      IsRegularSatake 3 besselPairRatTwo.bigSatake ∧
      IsRegularSatake 2 besselPairRatTwo.smallSatake := by
  refine ⟨isRegular_two (by norm_num), isRegular_two (by norm_num), ?_,
    isRegular_two (by norm_num)⟩
  intro i j hij
  fin_cases i
  · fin_cases j
    · rfl
    · norm_num [besselPairRatTwo] at hij
    · norm_num [besselPairRatTwo] at hij
  · fin_cases j
    · norm_num [besselPairRatTwo] at hij
    · rfl
    · norm_num [besselPairRatTwo] at hij
  · fin_cases j
    · norm_num [besselPairRatTwo] at hij
    · norm_num [besselPairRatTwo] at hij
    · rfl
/-- Ground temperedness witness for `rankOneAlphaCpx`, `besselPairCpxTwoA`, and
`besselPairCpxTwoB`, exercising all four fields of `BesselPair`. -/
theorem isTemperedPair_ground :
    IsTemperedSatake 2 rankOneAlphaCpx ∧ IsTemperedPair besselPairCpxTwoA ∧
      IsTemperedPair besselPairCpxTwoB := by
  obtain ⟨hi, hp, hn⟩ := pythagUnits_norm_eq_one
  refine ⟨Fin.forall_fin_two.mpr ⟨by simp [rankOneAlphaCpx], by simp [rankOneAlphaCpx]⟩,
    ⟨Fin.forall_fin_succ.mpr ⟨by simp [besselPairCpxTwoA],
      Fin.forall_fin_two.mpr ⟨by simpa [besselPairCpxTwoA] using hi,
        by simp [besselPairCpxTwoA, hi]⟩⟩,
      Fin.forall_fin_two.mpr ⟨by simpa [besselPairCpxTwoA] using hp,
        by simpa [besselPairCpxTwoA] using hn⟩,
      by norm_num [besselPairCpxTwoA], by norm_num [besselPairCpxTwoA]⟩,
    ⟨Fin.forall_fin_succ.mpr ⟨by simp [besselPairCpxTwoB],
      Fin.forall_fin_two.mpr ⟨by simpa [besselPairCpxTwoB] using hp,
        by simpa [besselPairCpxTwoB] using hn⟩⟩,
      Fin.forall_fin_two.mpr ⟨by simpa [besselPairCpxTwoB] using hi,
        by simp [besselPairCpxTwoB, hi]⟩,
      by norm_num [besselPairCpxTwoB], by norm_num [besselPairCpxTwoB]⟩⟩
/-- Ground witness that `complementaryAlphaCpx = ![2, 2⁻¹]` satisfies `IsConjSelfDual 2` via the
Weyl transposition `Equiv.swap 0 1`. -/
theorem isConjSelfDual_complementary : IsConjSelfDual 2 complementaryAlphaCpx := by
  refine ⟨Equiv.swap 0 1, fun i => ?_⟩
  fin_cases i
  · simp [complementaryAlphaCpx, residueUnit, map_ofNat]
  · simp [complementaryAlphaCpx, residueUnit, map_ofNat]
/-- Ground rational evaluations of `residueUnit`, `signTwistFactor`, `signTwistUnit`,
`unitaryDelta`, `unitaryDeltaUnit`, and `unitaryDeltaInv` at `q_v = 4` (`U_2` and `U_3`). -/
theorem unitaryFactors_rat_four_eval :
    ((signTwistUnit ℚ (by omega : 2 ≤ 4) (by omega : 1 ≤ 1) : ℚˣ) : ℚ) = 5 / 4 ∧
      unitaryDelta (residueUnit ℚ 4 (by omega)) 2 = 75 / 64 ∧
      ((unitaryDeltaUnit ℚ 2 4 (by omega) : ℚˣ) : ℚ) = 4875 / 4096 ∧
      unitaryDeltaInv ℚ 1 4 (by omega) = 64 / 75 := by
  have hd2 : unitaryDelta (residueUnit ℚ 4 (by omega)) 2 = 75 / 64 := by
    rw [unitaryDelta_two]
    norm_num [residueUnit]
  refine ⟨?_, hd2, ?_, ?_⟩
  · change signTwistFactor (residueUnit ℚ 4 (by omega)) 1 = 5 / 4
    rw [signTwistFactor_one]
    norm_num [residueUnit]
  · change unitaryDelta (residueUnit ℚ 4 (by omega)) 3 = 4875 / 4096
    rw [unitaryDelta_succ, hd2, signTwistFactor]
    norm_num [residueUnit]
  · apply mul_left_cancel₀ (unitaryDelta_ne_zero ℚ (by omega : 2 ≤ 4) 2)
    rw [unitaryDelta_mul_inv ℚ 1 4 (by omega), hd2]
    norm_num
/-- Ground evaluations of `permuteBesselPair`, `dualBesselPair`, `scaleBesselVol`, `eulerSymProd`,
and `satakeCentralChar` on `besselPairRatTwo`, reading all four structure fields. -/
theorem besselPairRatTwo_ops_eval :
    ((permuteBesselPair (Equiv.swap 0 2) (Equiv.swap 0 1) besselPairRatTwo).bigSatake 0 : ℚ) =
        3 / 2 ∧
      ((dualBesselPair besselPairRatTwo).smallSatake 0 : ℚ) = 3 / 2 ∧
      (scaleBesselVol 4 besselPairRatTwo).compactVol * (besselPairRatTwo.halfStep : ℚ) = 75 / 32 ∧
      eulerSymProd besselPairRatTwo.bigSatake (1 / 2 : ℚ) *
          (satakeCentralChar besselPairRatTwo.bigSatake : ℚ) = -9 / 32 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [permuteBesselPair, besselPairRatTwo]
  · norm_num [dualBesselPair, besselPairRatTwo]
  · norm_num [scaleBesselVol, besselPairRatTwo]
  · unfold eulerSymProd satakeCentralChar
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    norm_num [besselPairRatTwo]
/-- Explicit field projections of the ground rational pair `besselPairRatTwo`. -/
theorem besselPairRatTwo_fields :
    (besselPairRatTwo.halfStep : ℚ) = 1 / 2 ∧
      (besselPairRatTwo.bigSatake 2 : ℚ) = 3 / 2 ∧
      (besselPairRatTwo.smallSatake 0 : ℚ) = 2 / 3 := by
  norm_num [besselPairRatTwo]
/-- Ground evaluations of `rankinSelbergInv`, `rankinSelbergLUnit`, `baseChangeCentralInv`,
`baseChangeLUnit`, `adjointInv`, `asaiTwistedInv`, and `adjointLUnit` on `besselPairRatTwo`. -/
private theorem ratTwo_inv_vals :
    rankinSelbergInv besselPairRatTwo.bigSatake besselPairRatTwo.smallSatake
        (besselPairRatTwo.halfStep : ℚ) = 16 / 27 ∧
      adjointInv besselPairRatTwo.smallSatake
        ((besselPairRatTwo.halfStep : ℚ) ^ 2) = 225 / 256 := by
  refine ⟨?_, ?_⟩
  · simp only [rankinSelbergInv, Fin.prod_univ_succ, Fin.prod_univ_zero]
    norm_num [besselPairRatTwo]
  · simp only [adjointInv, Fin.prod_univ_succ, Fin.prod_univ_zero]
    norm_num [besselPairRatTwo]
theorem lFactors_ratTwo_eval :
    ((rankinSelbergLUnit besselPairRatTwo.bigSatake besselPairRatTwo.smallSatake
        (besselPairRatTwo.halfStep : ℚ) (by
          rw [ratTwo_inv_vals.1]
          norm_num) : ℚˣ) : ℚ) = 27 / 16 ∧
      baseChangeCentralInv besselPairRatTwo.bigSatake besselPairRatTwo.smallSatake
        (besselPairRatTwo.halfStep : ℚ) = 49 / 576 ∧
      asaiTwistedInv besselPairRatTwo.smallSatake (-1 : ℚ)
        ((besselPairRatTwo.halfStep : ℚ) ^ 2) = 225 / 256 ∧
      ((adjointLUnit besselPairRatTwo.smallSatake ((besselPairRatTwo.halfStep : ℚ) ^ 2) (by
          rw [ratTwo_inv_vals.2]
          norm_num) : ℚˣ) : ℚ) = 256 / 225 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rankinSelbergLUnit
    rw [coe_inv_mk0, ratTwo_inv_vals.1]
    norm_num
  · simp only [baseChangeCentralInv, rankinSelbergInv, Fin.prod_univ_succ, Fin.prod_univ_zero]
    norm_num [besselPairRatTwo]
  · simp only [asaiTwistedInv, Fin.prod_univ_succ, Fin.prod_univ_zero]
    norm_num [besselPairRatTwo]
  · unfold adjointLUnit
    rw [coe_inv_mk0, ratTwo_inv_vals.2]
    norm_num
/-- Ground Casselman–Shalika, Vandermonde, Schur, and Macdonald shell evaluations on
`rankOneAlphaRat = ![1, -1]` at `q_v = 4` (`t = 1/2`). -/
theorem casselmanMacdonald_rat_four_eval :
    ((weylDenomUnit 2 rankOneAlphaRat isRegularSatake_ground.1 : ℚˣ) : ℚ) = 2 ∧
      coweightDeg (![2, 0] : Fin 2 → ℕ) * 1 + homogSymTwo rankOneAlphaRat 2 = 3 ∧
      casselmanShalikaVal 2 rankOneAlphaRat isRegularSatake_ground.1 (1 / 2 : ℚ) ![2, 0] = 1 / 4 ∧
      macdonaldShellVal rankOneAlphaRat isRegularSatake_ground.1 (1 / 2 : ℚ) (by norm_num) 2 =
        1 / 4 := by
  have hw : weylDenom 2 rankOneAlphaRat = 2 := by
    rw [(det_schurAlternant_two_shell rankOneAlphaRat 0).1]
    norm_num [rankOneAlphaRat]
  have hh : homogSymTwo rankOneAlphaRat 2 = 1 := by
    unfold homogSymTwo
    rw [Fin.sum_univ_three]
    have hr0 : (Fin.rev (0 : Fin 3) : ℕ) = 2 := rfl
    have hr1 : (Fin.rev (1 : Fin 3) : ℕ) = 1 := rfl
    have hr2 : (Fin.rev (2 : Fin 3) : ℕ) = 0 := rfl
    rw [hr0, hr1, hr2]
    norm_num [rankOneAlphaRat]
  refine ⟨hw, ?_, ?_, ?_⟩
  · unfold coweightDeg
    rw [Fin.sum_univ_two, hh]
    norm_num
  · rw [(casselmanShalikaVal_two_shell rankOneAlphaRat isRegularSatake_ground.1 (1 / 2 : ℚ) 2).2.2,
      hh]
    norm_num
  · unfold macdonaldShellVal weylDenomUnit
    rw [coe_inv_mk0, coe_inv_mk0, hw]
    norm_num [rankOneAlphaRat]
private theorem ratTwo_delta_val :
    unitaryDelta ((besselPairRatTwo.halfStep ^ 2)⁻¹) 3 = 4875 / 4096 := by
  have hq : ((besselPairRatTwo.halfStep ^ 2)⁻¹ : ℚˣ) = residueUnit ℚ 4 (by omega) := by
    ext
    norm_num [besselPairRatTwo, residueUnit]
  rw [hq]
  exact unitaryFactors_rat_four_eval.2.2.1
/-- Ground evaluation of `besselPeriodAlg` on `besselPairRatTwo` (`U_3 × U_2` at `q_v = 4`),
yielding the exact rational period `8353125 / 1490944`. -/
theorem besselPairRatTwo_period_eval : besselPeriodAlg besselPairRatTwo
      (by
        rw [ratTwo_delta_val]
        norm_num)
      (by
        rw [lFactors_ratTwo_eval.2.1]
        norm_num) = 8353125 / 1490944 := by
  unfold besselPeriodAlg baseChangeLUnit
  have hdel := ratTwo_delta_val
  have had_big : adjointInv besselPairRatTwo.bigSatake ((besselPairRatTwo.halfStep : ℚ) ^ 2) =
      144375 / 262144 := by
    unfold adjointInv
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
    norm_num [besselPairRatTwo]
  have had_sm := ratTwo_inv_vals.2
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
  change besselPairRatTwo.compactVol * (unitaryDelta ((besselPairRatTwo.halfStep ^ 2)⁻¹) 3)⁻¹ *
    (baseChangeCentralInv besselPairRatTwo.bigSatake besselPairRatTwo.smallSatake
      (besselPairRatTwo.halfStep : ℚ))⁻¹ *
    adjointInv besselPairRatTwo.bigSatake ((besselPairRatTwo.halfStep : ℚ) ^ 2) *
    adjointInv besselPairRatTwo.smallSatake ((besselPairRatTwo.halfStep : ℚ) ^ 2) =
    8353125 / 1490944
  rw [hdel, lFactors_ratTwo_eval.2.1, had_big, had_sm]
  have hvol : besselPairRatTwo.compactVol = 75 / 64 := rfl
  rw [hvol]
  norm_num
/-- Ground evaluations over `ℂ` at `q_v = 4` (`halfResidueReal 4 = 1/2`), proving the rank-one
Whittaker–Bessel infinite `tsum` equals `4 / 5` and strict positivity of `ichinoIkedaPeriod` on
both `besselPairCpxTwoA` and `besselPairCpxTwoB`. -/
theorem cpxGround_whittaker_and_period_eval : halfResidueReal 4 = 1 / 2 ∧
      (∑' m : ℕ, besselWhittakerShell rankOneAlphaCpx isRegularSatake_ground.2.1
        imagUnitCpx (halfResidueReal 4 : ℂ) m) = 4 / 5 ∧
      0 < (ichinoIkedaPeriod 2 4 (by omega) besselPairCpxTwoA.bigSatake
        isTemperedPair_ground.2.1.1 besselPairCpxTwoA.smallSatake
        isTemperedPair_ground.2.1.2.1 1).re ∧
      0 < (ichinoIkedaPeriod 2 4 (by omega) besselPairCpxTwoB.bigSatake
        isTemperedPair_ground.2.2.1 besselPairCpxTwoB.smallSatake
        isTemperedPair_ground.2.2.2.1 (75 / 64 : ℝ)).re := by
  have hhalf : halfResidueReal 4 = 1 / 2 := by
    unfold halfResidueReal
    push_cast
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hhalf, ?_, ?_, ?_⟩
  · have htsum := tsum_besselWhittakerShell_eq (by omega : 2 ≤ 4) isRegularSatake_ground.2.1
      isTemperedPair_ground.1 pythagUnits_norm_eq_one.1
    have hfac : (1 - (rankOneAlphaCpx 0 : ℂ) * (imagUnitCpx : ℂ) * (halfResidueReal 4 : ℂ)) *
        (1 - (rankOneAlphaCpx 1 : ℂ) * (imagUnitCpx : ℂ) * (halfResidueReal 4 : ℂ)) = 5 / 4 := by
      rw [hhalf]
      change (1 - (1 : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ)) *
        (1 - (-1 : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ)) = 5 / 4
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(1 / 4 : ℂ) * hI2
    rw [hfac] at htsum
    linear_combination (4 / 5 : ℂ) * htsum
  · exact (ichinoIkedaPeriod_re_pos 2 4 (by omega) besselPairCpxTwoA.bigSatake
      isTemperedPair_ground.2.1.1 besselPairCpxTwoA.smallSatake
      isTemperedPair_ground.2.1.2.1 one_pos).2
  · exact (ichinoIkedaPeriod_re_pos 2 4 (by omega) besselPairCpxTwoB.bigSatake
      isTemperedPair_ground.2.2.1 besselPairCpxTwoB.smallSatake
      isTemperedPair_ground.2.2.2.1 (by norm_num)).2
/-- **Sharpness 1 (`q_v = 1` collapse)**: Dropping `2 ≤ q_v` to `q_v = 1` (`u = 1`) causes the
degree-two unitary Euler factor `1 - (-1)^2 · 1^{-2}` to vanish and collapses `unitaryDelta 1 2`. -/
theorem sharpness_q_eq_one_delta_zero :
    signTwistFactor (1 : ℚˣ) 2 = 0 ∧ unitaryDelta (1 : ℚˣ) 2 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [signTwistFactor_two]
    norm_num
  · rw [unitaryDelta_two]
    norm_num
/-- Regularity of `complementaryAlphaCpx = ![2, 2⁻¹]`. -/
theorem isRegular_complementaryAlpha : IsRegularSatake 2 complementaryAlphaCpx :=
  isRegular_two (by norm_num [residueUnit])
/-- **Sharpness 2 (Non-tempered central `L(1/2)` pole)**: For `r ≥ 2`, an untempered Satake entry
`α_0 = r` paired with `β_0 = 1` at `t = r⁻¹` hits the central pole `1 - α_0 β_0 r⁻¹ = 0` and
annihilates both `rankinSelbergInv` and `baseChangeCentralInv`. -/
theorem sharpness_nontempered_pole {r n : ℕ} (hr : 2 ≤ r)
    (α : Fin (n + 2) → ℂˣ) (hα0 : α 0 = residueUnit ℂ r hr)
    (β : Fin (n + 1) → ℂˣ) (hβ0 : β 0 = 1) :
    1 - (α 0 : ℂ) * (β 0 : ℂ) * (((residueUnit ℂ r hr)⁻¹ : ℂˣ) : ℂ) = 0 ∧
      rankinSelbergInv α β (((residueUnit ℂ r hr)⁻¹ : ℂˣ) : ℂ) = 0 ∧
      baseChangeCentralInv α β (((residueUnit ℂ r hr)⁻¹ : ℂˣ) : ℂ) = 0 := by
  have hpole : 1 - (α 0 : ℂ) * (β 0 : ℂ) * (((residueUnit ℂ r hr)⁻¹ : ℂˣ) : ℂ) = 0 := by
    rw [hα0, hβ0, Units.val_one, mul_one, Units.mul_inv, sub_self]
  have hrs : rankinSelbergInv α β (((residueUnit ℂ r hr)⁻¹ : ℂˣ) : ℂ) = 0 := by
    unfold rankinSelbergInv
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 2))) ?_
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) hpole
  refine ⟨hpole, hrs, ?_⟩
  unfold baseChangeCentralInv
  rw [hrs]
  ring
/-- **Sharpness 3 (Non-tempered shell series divergence)**: At `q_v = 4` (`r = 2`, `t = 1/2`), the
untempered conjugate-self-dual tuple `complementaryAlphaCpx = ![2, 2⁻¹]` fails `IsTemperedSatake`
and renders `besselWhittakerShell` non-summable (`¬ Summable`). -/
theorem sharpness_nontempered_not_summable : ¬ IsTemperedSatake 2 complementaryAlphaCpx ∧
      ¬ Summable (besselWhittakerShell complementaryAlphaCpx isRegular_complementaryAlpha
        1 (1 / 2 : ℂ)) := by
  refine ⟨?_, ?_⟩
  · intro htemp
    have h0 := htemp 0
    have hval : (complementaryAlphaCpx 0 : ℂ) = 2 := by simp [complementaryAlphaCpx, residueUnit]
    rw [hval] at h0
    norm_num at h0
  · intro hs
    have hlim : Filter.Tendsto
        (fun m : ℕ => (besselWhittakerShell complementaryAlphaCpx
          isRegular_complementaryAlpha 1 (1 / 2 : ℂ) m).re)
        Filter.atTop (nhds ((0 : ℂ).re)) :=
      (Complex.continuous_re.tendsto 0).comp hs.tendsto_atTop_zero
    have hge1 : ∀ m : ℕ, 1 ≤ (besselWhittakerShell complementaryAlphaCpx
        isRegular_complementaryAlpha 1 (1 / 2 : ℂ) m).re := by
      intro m
      rw [besselWhittakerShell_decomp]
      have hw : (((weylDenomUnit 2 complementaryAlphaCpx
          isRegular_complementaryAlpha)⁻¹ : ℂˣ) : ℂ) = 2 / 3 := by
        unfold weylDenomUnit
        rw [coe_inv_mk0, (det_schurAlternant_two_shell complementaryAlphaCpx 0).1]
        norm_num [complementaryAlphaCpx, residueUnit]
      have hc0 : (complementaryAlphaCpx 0 : ℂ) = 2 := by simp [complementaryAlphaCpx, residueUnit]
      have hc1 : (complementaryAlphaCpx 1 : ℂ) = (2 : ℂ)⁻¹ := by
        simp [complementaryAlphaCpx, residueUnit]
      rw [hw, hc0, hc1, Units.val_one]
      have hterm : ((2 : ℂ) * ((2 : ℂ) * 1 * (1 / 2 : ℂ)) ^ m -
          (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * 1 * (1 / 2 : ℂ)) ^ m) * (2 / 3 : ℂ) =
          (((4 / 3 : ℝ) - (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ m : ℝ) : ℂ) := by
        have h1 : (2 : ℂ) * 1 * (1 / 2 : ℂ) = 1 := by norm_num
        have h2 : (2 : ℂ)⁻¹ * 1 * (1 / 2 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by
          push_cast
          norm_num
        rw [h1, one_pow, h2]
        push_cast
        ring
      rw [hterm, Complex.ofReal_re]
      have hpow_le : (1 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hbad : (1 : ℝ) ≤ (0 : ℂ).re := ge_of_tendsto' hlim hge1
    rw [Complex.zero_re] at hbad
    linarith
/-- **Sharpness 4 (Colliding Satake parameters)**: Whenever `i ≠ j` satisfy `α i = α j`,
`IsRegularSatake` fails and both `weylDenom m α` and `(schurAlternantMatrix m α lam).det` vanish. -/
theorem sharpness_colliding_satake {K : Type*} [CommRing K] {m : ℕ} (α : Fin m → Kˣ)
    (lam : Fin m → ℕ) {i j : Fin m} (hij : i ≠ j) (heq : α i = α j) :
    ¬ IsRegularSatake m α ∧ weylDenom m α = 0 ∧ (schurAlternantMatrix m α lam).det = 0 := by
  have hdet : ∀ μ : Fin m → ℕ, (schurAlternantMatrix m α μ).det = 0 := by
    intro μ
    refine Matrix.det_zero_of_row_eq hij ?_
    ext k
    simp [schurAlternantMatrix, heq]
  refine ⟨fun hreg => hij (hreg (congrArg Units.val heq)), ?_, hdet lam⟩
  rw [← det_schurAlternantMatrix_zero]
  exact hdet 0
/-- **Sharpness 5 (Characteristic-two `ZMod 2` collapse)**: Over `ZMod 2`, the alternating sign
`(-1 : ZMod 2) = 1` collapses, `signTwistFactor 1 1 = 0`, and the dyadic residue `(2 : ZMod 2)` is
zero and non-invertible. -/
theorem sharpness_zmod_two_collapse :
    (-1 : ZMod 2) = 1 ∧ signTwistFactor (1 : (ZMod 2)ˣ) 1 = 0 ∧ (2 : ZMod 2) = 0 := by
  refine ⟨by decide, ?_, by decide⟩
  rw [signTwistFactor_one]
  decide

end RepresentationTheory.PAdicGroups.UnramifiedBesselEq
