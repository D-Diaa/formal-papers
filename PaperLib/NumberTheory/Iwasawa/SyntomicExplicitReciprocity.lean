module

public import PaperLib.NumberTheory.Iwasawa.AlgebraicSiegelSymbol
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.HurwitzBernoulliStep
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.CyclotomicNormUnit
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.CuspDivisorLattice
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.SiegelFormalUnit
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.SteinbergNormTower
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.EtaleChernCocycle
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.SchollKugaProjector
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.ModularCriticalPeriod
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.ColemanLogDerivative
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.KatoSyntomicCone
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.KatoDualExponential
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.PerrinRiouSeries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fontaine–Messing Syntomic Regulators and Kato's Explicit Reciprocity Law

Under standard Lean axioms, this capstone module synthesizes the modular-curve Siegel–Steinberg
tower (`HurwitzBernoulliStep`, `CyclotomicNormUnit`, `CuspDivisorLattice`, `SiegelFormalUnit`,
`SteinbergNormTower`, `EtaleChernCocycle`) with Scholl's Kuga–Sato parabolic cohomology, Manin
critical modular periods, Coleman logarithmic derivatives, Fontaine–Messing syntomic mapping cones,
Bloch–Kato dual-exponential pairings, and Perrin-Riou's big logarithm (`SchollKugaProjector`,
`ModularCriticalPeriod`, `ColemanLogDerivative`, `KatoSyntomicCone`, `KatoDualExponential`,
`PerrinRiouSeries`) to establish Kato's syntomic explicit reciprocity law (Kato 2004,
*Astérisque* **295**, Theorems 12.5, 14.2, 16.6, Scholl 1990, *Invent. Math.* **100**, 419–430).
-/

@[expose] public section

open Polynomial NumberTheory.Iwasawa.KatoSyntomic
open scoped PowerSeries
  HurwitzBernoulliStep CyclotomicNormUnit CuspDivisorLattice SiegelFormalUnit
  SteinbergNormTower EtaleChernCocycle SchollKugaProjector ModularCriticalPeriod
  ColemanLogDerivative KatoSyntomicCone KatoDualExponential PerrinRiouSeries
open HurwitzBernoulliStep CuspDivisorLattice SteinbergNormTower EtaleChernCocycle
  SchollKugaProjector ModularCriticalPeriod ColemanLogDerivative KatoSyntomicCone
  KatoDualExponential PerrinRiouSeries

namespace NumberTheory.Iwasawa.SyntomicExplicitReciprocity

/-! ### 1. Siegel–Steinberg Zeta Inputs and Coleman–Bernoulli Twist Specialization -/

section SiegelColemanSpecialization

/-- Embedding of a local Coleman unit `u ∈ (R⟦X⟧)ˣ` along `v ∈ D` as `((1 + X) dlog u) ⊗ v`. -/
noncomputable def dlogShiftDSeries (R D : Type*) [CommRing R] [AddCommGroup D] [Module R D]
    (u : (PowerSeries R)ˣ) (v : D) : FormalDSeries D :=
  pureSeries R D (colemanInvDlog u) v

/-- Equality of Coleman's `mahlerDiffOp` and Perrin-Riou's `scalarTateDiff` on `R⟦X⟧`. -/
theorem mahlerDiffOp_eq_scalarTateDiff (R : Type*) [CommRing R] :
    mahlerDiffOp R = scalarTateDiff R := by
  ext f n
  rfl

/-- Iterated action of `tateDiffOp` on `pureSeries R D f v` pushes forward `mahlerDiffOp`. -/
theorem iterate_tateDiffOp_pureSeries {R D : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    (m : ℕ) (f : R⟦X⟧) (v : D) :
    ((tateDiffOp R D)^[m]) (pureSeries R D f v) =
      pureSeries R D (((mahlerDiffOp R)^[m]) f) v := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, tateDiffOp_pureSeries,
      ← mahlerDiffOp_eq_scalarTateDiff, ih]

/-- Multiplicativity of `dlogShiftDSeries` with respect to multiplication in `(PowerSeries R)ˣ`. -/
theorem dlogShiftDSeries_mul {R D : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    (u₁ u₂ : (PowerSeries R)ˣ) (v : D) :
    dlogShiftDSeries R D (u₁ * u₂) v = dlogShiftDSeries R D u₁ v + dlogShiftDSeries R D u₂ v := by
  dsimp only [dlogShiftDSeries]
  rw [colemanInvDlog_mul, map_add, LinearMap.add_apply]

/-- Evaluating `dlogShiftDSeries R D u v` at twist `j - 1` recovers `coatesWilesHom R j u • v`. -/
theorem evalTwist_dlogShiftDSeries {R D : Type*} [CommRing R] [AddCommGroup D] [Module R D]
    (j : ℕ) (u : (PowerSeries R)ˣ) (v : D) :
    evalTwist R D (j - 1) (dlogShiftDSeries R D u v) =
      coatesWilesHom R j (Additive.ofMul u) • v := by
  rw [evalTwist_apply, dlogShiftDSeries, iterate_tateDiffOp_pureSeries, coeff_pureSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rfl

/-- Frobenius Euler-depletion scaling `(1 - p^(j - 1))` on `dlogShiftDSeries` at twist `j - 1`. -/
theorem evalTwist_dlogShiftDSeries_eulerDepletedUnit {R D : Type*} [CommRing R] [AddCommGroup D]
    [Module R D] (p : ℕ) {j : ℕ} (hj : 1 ≤ j) (u : (PowerSeries R)ˣ) (v : D) :
    evalTwist R D (j - 1) (dlogShiftDSeries R D (eulerDepletedUnit p u) v) =
      ((p : R) * (1 - (p : R) ^ (j - 1)) * coatesWilesHom R j (Additive.ofMul u)) • v := by
  rw [evalTwist_dlogShiftDSeries j, coatesWilesHom_eulerDepletedUnit p hj]

/-- Algebraic decomposition relating `colemanDlog`, `colemanInvDlog`, and `qLogDeriv`. -/
theorem qLogDeriv_eq_X_mul_colemanDlog {R : Type*} [CommRing R] (u : (PowerSeries R)ˣ) :
    SiegelFormalUnit.qLogDeriv u = PowerSeries.X * colemanDlog u ∧
      colemanInvDlog u = colemanDlog u + SiegelFormalUnit.qLogDeriv u := by
  have hq : SiegelFormalUnit.qLogDeriv u = PowerSeries.X * colemanDlog u := by
    rw [SiegelFormalUnit.qLogDeriv_def, colemanDlog_def]
    ring
  refine ⟨hq, ?_⟩
  rw [colemanInvDlog_def, hq]
  ring

/-- Formal power series integrating `colemanDlog u` termwise with constant term `0`. -/
noncomputable def formalColemanLogSeries (u : (PowerSeries ℚ)ˣ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else (n : ℚ)⁻¹ * PowerSeries.coeff (n - 1) (colemanDlog u)

/-- Formal Coleman logarithm homomorphism `Additive (PowerSeries ℚ)ˣ →+ PowerSeries ℚ`. -/
noncomputable def formalColemanLog : Additive (PowerSeries ℚ)ˣ →+ PowerSeries ℚ where
  toFun x := formalColemanLogSeries (Additive.toMul x)
  map_zero' := by
    ext n
    change PowerSeries.coeff n (formalColemanLogSeries 1) = PowerSeries.coeff n 0
    rw [formalColemanLogSeries, PowerSeries.coeff_mk, colemanDlog_one, map_zero, mul_zero,
      ite_self, map_zero]
  map_add' x y := by
    ext n
    change PowerSeries.coeff n (formalColemanLogSeries (Additive.toMul x * Additive.toMul y)) =
      PowerSeries.coeff n (formalColemanLogSeries (Additive.toMul x) +
        formalColemanLogSeries (Additive.toMul y))
    rw [map_add, formalColemanLogSeries, formalColemanLogSeries, formalColemanLogSeries,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, colemanDlog_mul]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, add_zero]
    · simp only [hn, ↓reduceIte, map_add, mul_add]

/-- Explicit `n`-th coefficient formula for `formalColemanLog`. -/
theorem coeff_formalColemanLog (u : (PowerSeries ℚ)ˣ) (n : ℕ) :
    PowerSeries.coeff n (formalColemanLog (Additive.ofMul u)) =
      if n = 0 then 0 else (n : ℚ)⁻¹ * PowerSeries.coeff (n - 1) (colemanDlog u) := by
  change PowerSeries.coeff n (formalColemanLogSeries u) = _
  rw [formalColemanLogSeries, PowerSeries.coeff_mk]

/-- The constant coefficient of `formalColemanLog` vanishes on every unit in `(PowerSeries ℚ)ˣ`. -/
@[scoped simp]
theorem constantCoeff_formalColemanLog (u : (PowerSeries ℚ)ˣ) :
    PowerSeries.constantCoeff (formalColemanLog (Additive.ofMul u)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalColemanLog, ite_eq_left rfl]

/-- Positive-degree coefficients of `formalColemanLog` integrate `qLogDeriv` and recover
`-smoothedDivisorSum c n / n` on `smoothedEulerProduct ℚ c 1`. -/
theorem coeff_formalColemanLog_smoothedEulerProduct {c n : ℕ} (hc : 0 < c) (hn : 1 ≤ n)
    (u : (PowerSeries ℚ)ˣ) :
    PowerSeries.coeff n (formalColemanLog (Additive.ofMul u)) =
        (n : ℚ)⁻¹ * PowerSeries.coeff n (SiegelFormalUnit.qLogDeriv u) ∧
      PowerSeries.coeff n
          (formalColemanLog (Additive.ofMul (SiegelFormalUnit.smoothedEulerProduct ℚ c 1))) =
        -(SiegelFormalUnit.smoothedDivisorSum c n : ℚ) / (n : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m]
  have hgen : ∀ w : (PowerSeries ℚ)ˣ,
      PowerSeries.coeff (m + 1) (formalColemanLog (Additive.ofMul w)) =
        ((m + 1 : ℕ) : ℚ)⁻¹ * PowerSeries.coeff (m + 1) (SiegelFormalUnit.qLogDeriv w) := by
    intro w
    rw [coeff_formalColemanLog, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel,
      (qLogDeriv_eq_X_mul_colemanDlog w).1, PowerSeries.coeff_succ_X_mul]
  refine ⟨hgen u, ?_⟩
  rw [hgen, SiegelFormalUnit.coeff_qLogDeriv_smoothedEulerProduct_one ℚ hc (Nat.succ_pos m)]
  ring

/-- Formal derivative of `formalColemanLog u` recovers `colemanDlog u`. -/
theorem derivative_formalColemanLog (u : (PowerSeries ℚ)ˣ) :
    PowerSeries.derivative (formalColemanLog (Additive.ofMul u)) = colemanDlog u := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_formalColemanLog, ite_eq_right (Nat.succ_ne_zero n),
    Nat.add_sub_cancel]
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hcast : (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ) := by
    push_cast
    rfl
  rw [hcast, mul_comm, ← mul_assoc, mul_inv_cancel₀ hn1, one_mul]

/-- Scalar Mahler–Tate derivative `(1 + X) d/dX` of `formalColemanLog u` equals `colemanInvDlog`. -/
theorem scalarTateDiff_formalColemanLog (u : (PowerSeries ℚ)ˣ) :
    scalarTateDiff ℚ (formalColemanLog (Additive.ofMul u)) = colemanInvDlog u := by
  change (1 + PowerSeries.X) * PowerSeries.derivative (formalColemanLog (Additive.ofMul u)) = _
  rw [derivative_formalColemanLog]
  rfl

/-- Formal `D`-series `formalColemanLog u ⊗ v` attached to `u ∈ (ℚ⟦X⟧)ˣ` and `v ∈ D`. -/
noncomputable def colemanLogDSeries (D : Type*) [AddCommGroup D] [Module ℚ D]
    (u : (PowerSeries ℚ)ˣ) (v : D) : FormalDSeries D :=
  pureSeries ℚ D (formalColemanLog (Additive.ofMul u)) v

/-- Multiplicativity of `colemanLogDSeries` in `u ∈ (PowerSeries ℚ)ˣ`. -/
theorem colemanLogDSeries_mul {D : Type*} [AddCommGroup D] [Module ℚ D]
    (u₁ u₂ : (PowerSeries ℚ)ˣ) (v : D) :
    colemanLogDSeries D (u₁ * u₂) v = colemanLogDSeries D u₁ v + colemanLogDSeries D u₂ v := by
  dsimp only [colemanLogDSeries]
  have hmul : Additive.ofMul (u₁ * u₂) = Additive.ofMul u₁ + Additive.ofMul u₂ := rfl
  rw [hmul, formalColemanLog.map_add, map_add, LinearMap.add_apply]

/-- `colemanLogDSeries` is fixed by `augmentSeries` and maps under `tateDiffOp` to `dlogShift`. -/
theorem tateDiffOp_and_augment_colemanLogDSeries {D : Type*} [AddCommGroup D] [Module ℚ D]
    (u : (PowerSeries ℚ)ˣ) (v : D) :
    tateDiffOp ℚ D (colemanLogDSeries D u v) = dlogShiftDSeries ℚ D u v ∧
      augmentSeries ℚ D (colemanLogDSeries D u v) = colemanLogDSeries D u v := by
  refine ⟨?_, FormalDSeries.ext fun n ↦ ?_⟩
  · rw [colemanLogDSeries, tateDiffOp_pureSeries, scalarTateDiff_formalColemanLog, dlogShiftDSeries]
  · cases n with
    | zero =>
      rw [coeff_zero_augmentSeries, colemanLogDSeries, coeff_pureSeries,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_formalColemanLog, zero_smul]
    | succ m =>
      change (if m + 1 = 0 then 0 else (colemanLogDSeries D u v).coeff (m + 1)) = _
      rw [ite_eq_right (Nat.succ_ne_zero m)]

/-- **Coleman–Perrin-Riou Twist Moment Theorem**: for `j ≥ 1`, evaluating `colemanLogDSeries` at
twist `j` recovers `coatesWilesHom ℚ j u • v`. -/
theorem evalTwist_colemanLogDSeries {D : Type*} [AddCommGroup D] [Module ℚ D]
    {j : ℕ} (hj : 1 ≤ j) (u : (PowerSeries ℚ)ˣ) (v : D) :
    evalTwist ℚ D j (colemanLogDSeries D u v) = coatesWilesHom ℚ j (Additive.ofMul u) • v := by
  have hj_eq : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
  conv_lhs => rw [hj_eq]
  rw [evalTwist_add (j - 1) 1, Function.iterate_one,
    (tateDiffOp_and_augment_colemanLogDSeries u v).1, evalTwist_dlogShiftDSeries j]

/-- **Circular Coleman–Siegel–Bernoulli Identity**: at `j = 1, 2`, the moments of
`colemanLogDSeries D (circularColemanUnit c) v` match `katoBernoulli1`, `katoSiegelBernoulli2`, and
the cuspidal order of `smoothedSiegelQUnit`. -/
theorem evalTwist_circularColemanLog_bernoulli {D : Type*} [AddCommGroup D] [Module ℚ D]
    (c : ℕ) [NeZero c] (N : ℕ) (v : D) :
    evalTwist ℚ D 1 (colemanLogDSeries D (circularColemanUnit c) v) =
      (-katoBernoulli1 c (0 : ZMod N)) • v ∧
    evalTwist ℚ D 2 (colemanLogDSeries D (circularColemanUnit c) v) =
      ((1 / 2 : ℚ) * katoSiegelBernoulli2 c (0 : ZMod N)) • v ∧
    (Nat.Coprime c 6 → 1 ≤ N →
      ((SiegelFormalUnit.smoothedSiegelQUnit ℤ c N 0).ord : ℚ) =
        (1 / 2 : ℚ) * katoSiegelDist2 c (0 : ZMod N)) := by
  refine ⟨?_, ?_, fun hc6 hN ↦ ?_⟩
  · rw [evalTwist_colemanLogDSeries le_rfl, (coatesWilesHom_one_circularColemanUnit c).1,
      katoBernoulli1_zero_arg]
    congr 1
    ring
  · rw [evalTwist_colemanLogDSeries (by decide : 1 ≤ 2),
      (coatesWilesHom_two_circularColemanUnit c).1, katoSiegelBernoulli2_zero_arg]
    congr 1
    ring
  · have hN0 : N ≠ 0 := by omega
    obtain ⟨m, hm⟩ := (SiegelFormalUnit.twelve_dvd_sq_sub_one_iff_coprime_six c).mpr hc6
    have hnum : SiegelFormalUnit.siegelSmoothedOrdNum c N 0 = (12 * (N : ℤ)) * (m * (N : ℤ)) := by
      change 6 * ((c : ℤ) ^ 2 * (0 : ℤ) ^ 2 - (((c * 0) % N : ℕ) : ℤ) ^ 2) -
          6 * (N : ℤ) * ((c : ℤ) ^ 2 * (0 : ℤ) - (((c * 0) % N : ℕ) : ℤ)) +
          ((c : ℤ) ^ 2 - 1) * (N : ℤ) ^ 2 = _
      rw [Nat.mul_zero, Nat.zero_mod, Nat.cast_zero]
      linear_combination (N : ℤ) ^ 2 * hm
    have h12N : (12 : ℤ) * (N : ℤ) ≠ 0 := by positivity
    have hord : (SiegelFormalUnit.smoothedSiegelQUnit ℤ c N 0).ord = m * (N : ℤ) := by
      change (if N = 0 then 0 else SiegelFormalUnit.siegelSmoothedOrdNum c N 0 / (12 * (N : ℤ))) =
        m * (N : ℤ)
      rw [ite_eq_right hN0, hnum, Int.mul_ediv_cancel_left _ h12N]
    rw [hord, katoSiegelDist2, katoSiegelBernoulli2_zero_arg]
    have hm_q : ((c : ℚ) ^ 2 - 1) = 12 * (m : ℚ) := by exact_mod_cast hm
    rw [hm_q]
    push_cast
    ring

/-- **Cuspidal Divisor & Steinberg Symbol Smoothing Compatibility**: `katoSmoothingOp` on
point-mass cusps has degree `c^2 - 1` and linear regulators intertwine `smoothedSiegelPair`. -/
theorem cusp_and_steinberg_smoothing_compatibility {N : ℕ} [NeZero N]
    {R G₁ G₂ M₁ M₂ K D : Type*} [CommRing R] [CommGroup G₁] [CommGroup G₂]
    [AddCommGroup M₁] [Module R M₁] [DistribMulAction G₁ M₁]
    [AddCommGroup M₂] [Module R M₂] [DistribMulAction G₂ M₂]
    [AddCommGroup K] [Module R K] [DistribMulAction (G₁ × G₂) K] [SMulCommClass (G₁ × G₂) R K]
    [AddCommGroup D] [Module R D] (c_unit : (ZMod N)ˣ) (c_int : ℤ) (v : PrimCuspVec N)
    {B : M₁ →ₗ[R] M₂ →ₗ[R] K} (hB : IsDiamondEquivariantSymbol G₁ G₂ B)
    (c : G₁) (α_c : R) (d : G₂) (β_d : R) (x : M₁) (y : M₂) (Λ : K →ₗ[R] D) :
    cuspDivisorDeg N R (katoSmoothingOp N R c_unit c_int (cuspDelta R v)) = (c_int : R) ^ 2 - 1 ∧
      Λ (smoothedSiegelPair B c α_c d β_d x y) =
        Λ (leftDiamondSmoothingOp R G₂ K α_c c (rightDiamondSmoothingOp R G₁ K β_d d (B x y))) ∧
      ∀ (F : Type*) [Field F] (f g : Fˣ),
        @milnorSymbolTwoBilin F _ (Additive.ofMul f) (Additive.ofMul g) =
          TauCeti.milnorSymbolTwo F f g := by
  refine ⟨?_, ?_, fun F _ f g ↦ rfl⟩
  · rw [katoSmoothingOp_cuspDelta, map_sub, map_smul, cuspDivisorDeg_cuspDelta,
      cuspDivisorDeg_cuspDelta, smul_eq_mul, mul_one]
  · rw [hB.smoothedSiegelPair_eq_diamond_ops]

/-- **Finite-Layer Iwasawa Quotient, Cyclotomic Ratio Unit, and Soulé Twist Compatibility**. -/
theorem finiteLayer_cyclotomic_and_soule_compatibility {K L G M : Type*}
    [CommRing K] [CommRing L] [IsDomain L] [Algebra K L] [Group G]
    [AddCommGroup M] [Module K M] [DistribMulAction G M] [SMulCommClass G K M]
    (p n : ℕ) {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ n)) {c a : ℕ}
    (hc : Nat.Coprime c (p ^ n)) (ha : ¬ p ^ n ∣ a) (χ : G →* Kˣ) (j : ℤ)
    (z : EtaleCocycle K G M) :
    finiteLayerEvalAlgHom p n ζ hζ.pow_eq_one (layerMk K p n (1 - (1 + Polynomial.X) ^ a)) =
      CyclotomicNormUnit.circularElem ζ a ∧
    finiteLayerEvalAlgHom p n ζ hζ.pow_eq_one
        (layerMk L p n ((CyclotomicNormUnit.cyclotomicGeomPoly L c a).comp (1 + Polynomial.X))) =
      (CyclotomicNormUnit.cyclotomicRatioUnit hζ hc ha : L) ∧
    souleKerCohomologyEquiv χ j M (souleRestrictedTwistMap χ j M (cohomologyMk K G M z)) =
      subgroupResCohomology K χ.ker M (cohomologyMk K G M z) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [layerMk, finiteLayerEvalAlgHom_mk, evalAtCyclotomicShift, map_sub, map_one, map_pow,
      map_add, map_one, Polynomial.aeval_X, add_sub_cancel]
    rfl
  · rw [layerMk, finiteLayerEvalAlgHom_mk, evalAtCyclotomicShift, Polynomial.aeval_comp,
      map_add, map_one, Polynomial.aeval_X, add_sub_cancel, Polynomial.coe_aeval_eq_eval,
      CyclotomicNormUnit.eval_cyclotomicGeomPoly, CyclotomicNormUnit.val_cyclotomicRatioUnit]
  · rw [souleRestrictedTwistMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]

end SiegelColemanSpecialization

/-! ### 2. Filtered Crystalline Dualities and Perrin-Riou–Bloch–Kato Syntomic Adjointness -/

/-- A weight-`weightNat` filtered crystalline Poincaré duality on `(D, D')` over `K` at residue
prime `primeNat`, equipping a `CrystallineDualPair` with antitone orthogonal Hodge filtrations. -/
structure FilteredCrystallineDuality (K D D' : Type*) [CommRing K]
    [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D'] where
  /-- Underlying paired crystalline Dieudonné module with Frobenius similitude. -/
  pair : CrystallineDualPair K D D'
  /-- Residue characteristic `p ∈ ℕ`. -/
  primeNat : ℕ
  prime_coe_eq : (primeNat : K) = pair.pUnit.val
  /-- Non-negative motivic weight `k ∈ ℕ`. -/
  weightNat : ℕ
  weight_coe_eq : pair.weight = (weightNat : ℤ)
  /-- Decreasing Hodge filtration `Fil^r D ⊆ D`. -/
  filD : ℤ → Submodule K D
  filD_antitone : Antitone filD
  /-- Decreasing contragredient Hodge filtration `Fil^s D' ⊆ D'`. -/
  filDual : ℤ → Submodule K D'
  filDual_antitone : Antitone filDual
  fil_orthogonal : ∀ r : ℤ,
    IsOrthogonalFiltration pair.deRhamPair (filD r) (filDual (pair.dualTwist r))

section FilteredCrystallineAdjointness

variable {K D D' : Type*} [CommRing K] [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D']

/-- Contragredient symmetry swapping `(D, filD)` and `(D', filDual)`. -/
def FilteredCrystallineDuality.symm
    (P : FilteredCrystallineDuality K D D') : FilteredCrystallineDuality K D' D where
  pair := P.pair.symm
  primeNat := P.primeNat
  prime_coe_eq := P.prime_coe_eq
  weightNat := P.weightNat
  weight_coe_eq := P.weight_coe_eq
  filD := P.filDual
  filD_antitone := P.filDual_antitone
  filDual := P.filD
  filDual_antitone := P.filD_antitone
  fil_orthogonal s y hy x hx := by
    have hs : s = P.pair.dualTwist (P.pair.symm.dualTwist s) := by
      dsimp only [CrystallineDualPair.dualTwist, CrystallineDualPair.symm]
      ring
    rw [hs] at hy
    exact P.fil_orthogonal (P.pair.symm.dualTwist s) x hx y hy

/-- Double contragredient symmetry on `FilteredCrystallineDuality` is the identity. -/
@[scoped simp]
theorem FilteredCrystallineDuality.symm_symm (P : FilteredCrystallineDuality K D D') :
    P.symm.symm = P := rfl

/-- Underlying invertible `CrystallinePhiModule` on `D`. -/
def FilteredCrystallineDuality.toCrystallinePhiModule
    (P : FilteredCrystallineDuality K D D') : CrystallinePhiModule K D :=
  ⟨P.pair.phi, P.primeNat, P.pair.pUnit, P.prime_coe_eq⟩

/-- Underlying contragredient `CrystallinePhiModule` on `D'`. -/
def FilteredCrystallineDuality.toDualPhiModule
    (P : FilteredCrystallineDuality K D D') : CrystallinePhiModule K D' :=
  P.symm.toCrystallinePhiModule

/-- Underlying `FilteredFrobeniusModule` on `D`. -/
def FilteredCrystallineDuality.toFilteredFrobeniusModule
    (P : FilteredCrystallineDuality K D D') : FilteredFrobeniusModule K D :=
  ⟨P.filD, P.filD_antitone, P.pair.phi.toLinearMap, P.pair.pUnit⟩

/-- Underlying contragredient `FilteredFrobeniusModule` on `D'`. -/
def FilteredCrystallineDuality.toDualFilteredFrobeniusModule
    (P : FilteredCrystallineDuality K D D') : FilteredFrobeniusModule K D' :=
  P.symm.toFilteredFrobeniusModule

private theorem primeUnit_inv_pow_eq_zpow_neg (u : Kˣ) (j : ℕ) :
    (u⁻¹ : Kˣ).val ^ j = ((u ^ (-(j : ℤ)) : Kˣ) : K) := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]

/-- Operator identification of `eulerDenomEnd` with both `frobSub` and `ambientSyntomicOp`. -/
theorem eulerDenomEnd_eq_frobSub_and_ambient (P : FilteredCrystallineDuality K D D') (j : ℕ) :
    eulerDenomEnd P.toCrystallinePhiModule j = frobSub P.pair (j : ℤ) ∧
      eulerDenomEnd P.toCrystallinePhiModule j =
        P.toFilteredFrobeniusModule.ambientSyntomicOp (j : ℤ) := by
  have hp := primeUnit_inv_pow_eq_zpow_neg P.pair.pUnit j
  refine ⟨?_, ?_⟩
  · ext x
    simp only [eulerDenomEnd, frobSub_apply, FilteredCrystallineDuality.toCrystallinePhiModule,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, hp]
  · ext x
    simp only [eulerDenomEnd, FilteredFrobeniusModule.ambientSyntomicOp_apply,
      FilteredCrystallineDuality.toCrystallinePhiModule,
      FilteredCrystallineDuality.toFilteredFrobeniusModule, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, hp]

/-- Operator identification of `eulerNumerEnd` with `frobInvSub` and `syntomicTwistRegulator`
with Kato's `bkDualExp`. -/
theorem syntomicTwistRegulator_eq_bkDualExp (P : FilteredCrystallineDuality K D D') (j : ℕ)
    (u_j : D ≃ₗ[K] D) :
    eulerNumerEnd P.toCrystallinePhiModule j = frobInvSub P.pair (j : ℤ) ∧
      syntomicTwistRegulator P.toCrystallinePhiModule j u_j = bkDualExp P.pair (j : ℤ) u_j := by
  have hnum : eulerNumerEnd P.toCrystallinePhiModule j = frobInvSub P.pair (j : ℤ) := rfl
  refine ⟨hnum, ?_⟩
  dsimp only [syntomicTwistRegulator, bkDualExp]
  rw [hnum]

/-- Independence of `criticalRegulator` from equal crystalline modules and `eulerDenomEnd` lifts. -/
theorem criticalRegulator_congr_equiv {F_K V : Type*} [Field F_K] [AddCommGroup V] [Module F_K V]
    {M₁ M₂ : CrystallinePhiModule F_K V} (hM : M₁ = M₂) (j : ℕ) (u₁ u₂ : V ≃ₗ[F_K] V)
    (hu₁ : u₁.toLinearMap = eulerDenomEnd M₁ j) (hu₂ : u₂.toLinearMap = eulerDenomEnd M₂ j)
    (v : V) : criticalRegulator M₁ j u₁ v = criticalRegulator M₂ j u₂ v := by
  subst hM
  have hsymm : ∀ w : V, u₁.symm w = u₂.symm w := fun w ↦
    u₁.injective (by
      have h1 : u₁ (u₂.symm w) = u₂ (u₂.symm w) :=
        LinearMap.congr_fun (hu₁.trans hu₂.symm) (u₂.symm w)
      rw [u₁.apply_symm_apply, h1, u₂.apply_symm_apply])
  rw [criticalRegulator, criticalRegulator, LinearMap.smul_apply, LinearMap.smul_apply,
    syntomicTwistRegulator, syntomicTwistRegulator, LinearMap.coe_comp, LinearMap.coe_comp,
    Function.comp_apply, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, hsymm]

/-- Equivalence between `IsEulerRegularAt j` and `IsFrobeniusNonresonant (j : ℤ)`. -/
theorem isEulerRegularAt_iff_isFrobeniusNonresonant (P : FilteredCrystallineDuality K D D')
    (j : ℕ) :
    P.toCrystallinePhiModule.IsEulerRegularAt j ↔
      P.toFilteredFrobeniusModule.IsFrobeniusNonresonant (j : ℤ) := by
  rw [CrystallinePhiModule.IsEulerRegularAt, (eulerDenomEnd_eq_frobSub_and_ambient P j).2,
    FilteredFrobeniusModule.isFrobeniusNonresonant_iff, Module.End.isUnit_iff]

/-- Canonical `K`-linear comparison isomorphism between the two `SyntomicH1` models. -/
def syntomicH1ComparisonEquiv (P : FilteredCrystallineDuality K D D') (j : ℕ)
    (u_j : D ≃ₗ[K] D) (hu : u_j.toLinearMap = eulerDenomEnd P.toCrystallinePhiModule j) :
    P.toFilteredFrobeniusModule.SyntomicH1 (j : ℤ) ≃ₗ[K]
      SyntomicH1 P.pair (j : ℤ) (P.filD (j : ℤ)) :=
  (P.toFilteredFrobeniusModule.fontaineMessingExpOfEquiv (j : ℤ) u_j
    (hu.trans (eulerDenomEnd_eq_frobSub_and_ambient P j).2)).trans
    (syntomicTangentEquiv P.pair (j : ℤ) (P.filD (j : ℤ)) u_j
      (hu.trans (eulerDenomEnd_eq_frobSub_and_ambient P j).1))

/-- `fontaineMessingExpOfEquiv` on the syntomic class of `colemanStabilize` recovers the tangent
quotient class of `evalTwist K D j (bigLogarithm ... F)` in `D ⧸ P.filD j`. -/
theorem fontaineMessingExp_colemanStabilize_eq_bigLogarithm (P : FilteredCrystallineDuality K D D')
    (hSlope : P.toCrystallinePhiModule.IsSlopeRegular) {j : ℕ} (hj : 1 ≤ j) (u_j : D ≃ₗ[K] D)
    (hu : u_j.toLinearMap = eulerDenomEnd P.toCrystallinePhiModule j) (F : FormalDSeries D) :
    P.toFilteredFrobeniusModule.fontaineMessingExpOfEquiv (j : ℤ) u_j
        (hu.trans (eulerDenomEnd_eq_frobSub_and_ambient P j).2)
        (P.toFilteredFrobeniusModule.syntomicH1Mk (j : ℤ)
          (evalTwist K D j (colemanStabilize P.toCrystallinePhiModule F))) =
      (Submodule.Quotient.mk
        (evalTwist K D j (bigLogarithm P.toCrystallinePhiModule hSlope F)) :
        D ⧸ P.filD (j : ℤ)) := by
  rw [FilteredFrobeniusModule.fontaineMessingExpOfEquiv_mk, evalTwist_colemanStabilize,
    evalTwist_bigLogarithm P.toCrystallinePhiModule hSlope hj u_j hu F]
  rfl

/-- **Perrin-Riou–Fontaine–Messing–Bloch–Kato Adjointness Theorem**: for `1 ≤ j` and
`j + 1 ≤ P.weightNat`, pairing `evalTwist K D j (bigLogarithm ... F)` against `ω ∈ Fil^(k - j) D'`
simultaneously equals the Fontaine–Messing tangent pairing, Kato's `bkDualExp` pairing, and Herr's
`localTatePair` on `bkExp`. -/
theorem bigLogarithm_syntomic_dualExp_adjointness (P : FilteredCrystallineDuality K D D')
    (hSlope : P.toCrystallinePhiModule.IsSlopeRegular) {j : ℕ} (hj : 1 ≤ j)
    (hjk : j + 1 ≤ P.weightNat) (u_j : D ≃ₗ[K] D)
    (hu : u_j.toLinearMap = eulerDenomEnd P.toCrystallinePhiModule j) (eDual : D' ≃ₗ[K] D')
    (heDual : eDual.toLinearMap = dualFrobInvSub P.pair (j : ℤ))
    (F : FormalDSeries D) (ω : P.filDual (P.pair.dualTwist (j : ℤ))) :
    P.pair.deRhamPair (evalTwist K D j (bigLogarithm P.toCrystallinePhiModule hSlope F)) ω.1 =
      inducedTangentPairing P.pair (P.filD (j : ℤ)) (P.filDual (P.pair.dualTwist (j : ℤ)))
        (P.fil_orthogonal (j : ℤ))
        (P.toFilteredFrobeniusModule.fontaineMessingExpOfEquiv (j : ℤ) u_j
          (hu.trans (eulerDenomEnd_eq_frobSub_and_ambient P j).2)
          (P.toFilteredFrobeniusModule.syntomicH1Mk (j : ℤ)
            (evalTwist K D j (colemanStabilize P.toCrystallinePhiModule F)))) ω ∧
    P.pair.deRhamPair (evalTwist K D j (bigLogarithm P.toCrystallinePhiModule hSlope F)) ω.1 =
      P.pair.deRhamPair (bkDualExp P.pair (j : ℤ) u_j (evalTwist K D j F)) ω.1 ∧
    P.pair.deRhamPair (evalTwist K D j (bigLogarithm P.toCrystallinePhiModule hSlope F)) ω.1 =
      localTatePair P.pair (j : ℤ) (evalTwist K D j F)
        (bkExp P.pair (j : ℤ) (P.filDual (P.pair.dualTwist (j : ℤ))) eDual ω) ∧
    1 ≤ P.pair.dualTwist (j : ℤ) := by
  have hdual_pos : 1 ≤ P.pair.dualTwist (j : ℤ) := by
    dsimp only [CrystallineDualPair.dualTwist]
    rw [P.weight_coe_eq]
    omega
  have hbk :
      P.pair.deRhamPair (evalTwist K D j (bigLogarithm P.toCrystallinePhiModule hSlope F)) ω.1 =
        P.pair.deRhamPair (bkDualExp P.pair (j : ℤ) u_j (evalTwist K D j F)) ω.1 := by
    rw [evalTwist_bigLogarithm P.toCrystallinePhiModule hSlope hj u_j hu F,
      (syntomicTwistRegulator_eq_bkDualExp P j u_j).2]
  refine ⟨?_, hbk, ?_, hdual_pos⟩
  · rw [fontaineMessingExp_colemanStabilize_eq_bigLogarithm P hSlope hj u_j hu F]
    rfl
  · rw [hbk, deRhamPair_bkDualExp_eq_localTatePair_bkExp P.pair (j : ℤ)
      (P.filDual (P.pair.dualTwist (j : ℤ))) u_j
      (hu.trans (eulerDenomEnd_eq_frobSub_and_ambient P j).1) eDual heDual]

end FilteredCrystallineAdjointness

/-! ### 3. Scholl–Manin Parabolic Isolation and Kato's Syntomic Explicit Reciprocity Law -/

section SchollManinAndKatoReciprocity

/-- `R`-linear isomorphism identifying `symmH1Submodule m R` with `HomogeneousPoly R m`. -/
noncomputable def schollKugaPolyEquiv (m : ℕ) (R : Type*) [CommRing R] :
    symmH1Submodule m R ≃ₗ[R] HomogeneousPoly R m :=
  (symmH1EquivFin m R).trans (homogeneousPolyEquivVec R m).symm

/-- `schollKugaPolyEquiv` maps `symmH1Basis` to `basisMonomial` and `criticalMonomial`. -/
theorem schollKugaPolyEquiv_symmH1Basis (R : Type*) [CommRing R] {k j : ℕ}
    (_hk : 2 ≤ k) (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) :
    (∀ (m : ℕ) (i : Fin (m + 1)),
      schollKugaPolyEquiv m R (symmH1Basis m R i) = basisMonomial R m i) ∧
    schollKugaPolyEquiv (k - 2) R (symmH1Basis (k - 2) R ⟨j - 1, by omega⟩) =
      criticalMonomial R k j hj₁ hj₂ := by
  have hbasis : ∀ (m : ℕ) (i : Fin (m + 1)),
      schollKugaPolyEquiv m R (symmH1Basis m R i) = basisMonomial R m i := by
    intro m i
    dsimp only [schollKugaPolyEquiv, LinearEquiv.trans_apply]
    have hpi : symmH1EquivFin m R (symmH1Basis m R i) = Pi.single i 1 := by
      ext r
      simp [symmH1Basis, Pi.single_apply]
    rw [hpi, homogeneousPolyEquivVec_symm_apply, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_smul]
    · intro b _ hbi
      rw [Pi.single_eq_of_ne hbi, zero_smul]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  exact ⟨hbasis, hbasis (k - 2) ⟨j - 1, by omega⟩⟩

/-- Scholl projection restricted to its image `symmH1Submodule (k - 2) R`. -/
def kugaToSymmH1 {R : Type*} [CommRing R] (N : ℕ) [NeZero N] (k : ℕ) (uCard : Rˣ)
    (huCard : (uCard : R) = (Fintype.card (SchollKugaGroup (k - 2) N) : R)) :
    KugaCohomologySpace (k - 2) R →ₗ[R] symmH1Submodule (k - 2) R :=
  LinearMap.codRestrict (symmH1Submodule (k - 2) R)
    (schollProjector (k - 2) N (KugaCohomologySpace (k - 2) R) uCard)
    (fun W ↦ by
      rw [← range_schollProjector_eq_symmH1Submodule (k - 2) N uCard huCard]
      exact LinearMap.mem_range_self _ W)

/-- Kuga–Sato parabolic modular period functional on `KugaCohomologySpace (k - 2) R`. -/
noncomputable def kugaParabolicLFunctional {R : Type*} [CommRing R] {M : ℕ} [NeZero M]
    (N : ℕ) [NeZero N] (k : ℕ) (uCard : Rˣ)
    (huCard : (uCard : R) = (Fintype.card (SchollKugaGroup (k - 2) N) : R))
    (χ : DirichletCharacter R M) (ξ : ModularSymbol R M (k - 2)) :
    KugaCohomologySpace (k - 2) R →ₗ[R] R :=
  (∑ a : ZMod M, χ a • ξ (cuspResidueVec M a)) ∘ₗ
    (schollKugaPolyEquiv (k - 2) R).toLinearMap ∘ₗ kugaToSymmH1 N k uCard huCard

/-- **Scholl–Manin Parabolic Isolation Theorem**: `kugaParabolicLFunctional` annihilates all
boundary Künneth classes and evaluates on `symmH1Basis (k - 2) R i` (`i = j - 1`) to
`criticalLValue`. -/
theorem kugaParabolicLFunctional_boundary_and_criticalLValue {R : Type*} [CommRing R] {M : ℕ}
    [NeZero M] (N : ℕ) [NeZero N] {k j : ℕ} (hk : 2 ≤ k) (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1)
    {i : Fin ((k - 2) + 1)} (hi : i.val = j - 1)
    (uCard : Rˣ) (huCard : (uCard : R) = (Fintype.card (SchollKugaGroup (k - 2) N) : R))
    (χ : DirichletCharacter R M) (ξ : ModularSymbol R M (k - 2))
    {B_bdry : KugaCohomologySpace (k - 2) R}
    (hB : B_bdry ∈ boundaryKunnethSubmodule (k - 2) R) :
    kugaParabolicLFunctional N k uCard huCard χ ξ B_bdry = 0 ∧
      kugaParabolicLFunctional N k uCard huCard χ ξ (symmH1Basis (k - 2) R i).1 =
        criticalLValue χ k j hj₁ hj₂ ξ := by
  refine ⟨?_, ?_⟩
  · have hcod : kugaToSymmH1 N k uCard huCard B_bdry = 0 :=
      Subtype.ext (schollProjector_eq_zero_of_mem_boundary (k - 2) N uCard hB)
    dsimp only [kugaParabolicLFunctional, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe]
    rw [hcod, map_zero, map_zero]
  · let b := symmH1Basis (k - 2) R i
    have hmem : b.1 ∈ schollIsotypicSubmodule (k - 2) N R (KugaCohomologySpace (k - 2) R) := by
      rw [schollIsotypicSubmodule_eq_symmH1Submodule (k - 2) N uCard huCard]
      exact b.2
    have hcod : kugaToSymmH1 N k uCard huCard b.1 = b :=
      Subtype.ext (charProjector_eq_self_of_mem (SchollKugaGroup (k - 2) N)
        (KugaCohomologySpace (k - 2) R) uCard huCard
        (intUnitCharToRing R (schollCharacter (k - 2) N)) hmem)
    have hi_eq : i = ⟨j - 1, by omega⟩ := Fin.ext hi
    dsimp only [kugaParabolicLFunctional, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe]
    rw [hcod]
    change (∑ a : ZMod M, χ a • ξ (cuspResidueVec M a))
      (schollKugaPolyEquiv (k - 2) R (symmH1Basis (k - 2) R i)) = _
    rw [hi_eq, (schollKugaPolyEquiv_symmH1Basis R hk hj₁ hj₂).2, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, criticalLValue_apply, cuspEval]

/-- A critical modular motive realization of weight `k ≥ 2` and symbol modulus `M` over `K`. -/
structure CriticalMotiveRealization (K D D' : Type*) [CommRing K]
    [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D'] (M : ℕ) [NeZero M] where
  /-- Filtered crystalline Poincaré duality of weight `k ≥ 2`. -/
  duality : FilteredCrystallineDuality K D D'
  two_le_weight : 2 ≤ duality.weightNat
  slope_regular : duality.toCrystallinePhiModule.IsSlopeRegular
  /-- Hecke Frobenius trace `a_p ∈ K`. -/
  heckeTrace : K
  /-- Invertible Hecke Frobenius determinant `d_p ∈ Kˣ`. -/
  heckeDet : Kˣ
  is_hecke : IsHeckeQuadratic duality.pair.phi.toLinearMap heckeTrace (heckeDet : K)
  /-- Algebraic modular symbol of weight `k` (`m = k - 2`) and level `M`. -/
  maninSymbol : ModularSymbol K M (duality.weightNat - 2)
  is_manin : IsManinSymbol maninSymbol

/-- Twisted algebraic critical $L$-value `L_alg(maninSymbol, χ, j)` at `1 ≤ j ≤ k - 1`. -/
noncomputable def CriticalMotiveRealization.algebraicLValue {K D D' : Type*} [CommRing K]
    [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D'] {M : ℕ} [NeZero M]
    (R_mot : CriticalMotiveRealization K D D' M) (χ : DirichletCharacter K M)
    (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ R_mot.duality.weightNat - 1) : K :=
  criticalLValue χ R_mot.duality.weightNat j hj₁ hj₂ R_mot.maninSymbol

/-- Divided-power Perrin-Riou–Fontaine–Messing syntomic regulator pairing on `FormalDSeries D`
against a dual Hodge differential `ω ∈ Fil^(k - j) D'` over a field `K`. -/
noncomputable def syntomicRegulatorPairing {K D D' : Type*} [Field K]
    [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D'] {M : ℕ} [NeZero M]
    (R_mot : CriticalMotiveRealization K D D' M) (j : ℕ) (F : FormalDSeries D)
    (ω : R_mot.duality.filDual (R_mot.duality.pair.dualTwist (j : ℤ))) : K :=
  (((j - 1).factorial : K)⁻¹) *
    R_mot.duality.pair.deRhamPair
      (evalTwist K D j (bigLogarithm R_mot.duality.toCrystallinePhiModule R_mot.slope_regular F))
      ω.1

/-- Local Coleman-unit-modulated Siegel–Iwasawa zeta series in `FormalDSeries D` over `ℚ`. -/
noncomputable def modularColemanZetaSeries {D D' : Type*} [AddCommGroup D] [Module ℚ D]
    [AddCommGroup D'] [Module ℚ D'] {M : ℕ} [NeZero M]
    (R_mot : CriticalMotiveRealization ℚ D D' M) (χ : DirichletCharacter ℚ M)
    (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ R_mot.duality.weightNat - 1)
    (u : (PowerSeries ℚ)ˣ) (γ : D) : FormalDSeries D :=
  R_mot.algebraicLValue χ j hj₁ hj₂ • colemanLogDSeries D u γ

/-- Soulé group-like local zeta series `L_alg(ξ, χ, j) • ((1 + X)^a ⊗ γ)` in `FormalDSeries D`. -/
noncomputable def modularTwistedZetaSeries {K D D' : Type*} [CommRing K]
    [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D'] {M : ℕ} [NeZero M]
    (R_mot : CriticalMotiveRealization K D D' M) (χ : DirichletCharacter K M)
    (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ R_mot.duality.weightNat - 1)
    (a : ℕ) (γ : D) : FormalDSeries D :=
  R_mot.algebraicLValue χ j hj₁ hj₂ • groupLikeDSeries K D a γ

/-- **Critical Syntomic Regulator & Rational Hecke Expansion Theorem**: over a characteristic-zero
field `K`, `syntomicRegulatorPairing` equals the `criticalRegulator` de Rham pairing and expands
explicitly in the `{id, φ}` Hecke basis via `heckeEulerFactor`. -/
theorem syntomicRegulatorPairing_critical_and_hecke {K D D' : Type*} [Field K] [CharZero K]
    [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D'] {M : ℕ} [NeZero M]
    (R_mot : CriticalMotiveRealization K D D' M) {j : ℕ} (hj : 1 ≤ j)
    (hjk : j + 1 ≤ R_mot.duality.weightNat) (eUnit : Kˣ)
    (heUnit : (eUnit : K) = heckeEulerFactor R_mot.duality.pair.pUnit
      R_mot.heckeTrace (R_mot.heckeDet : K) (j : ℤ))
    (F : FormalDSeries D) (ω : R_mot.duality.filDual (R_mot.duality.pair.dualTwist (j : ℤ))) :
    syntomicRegulatorPairing R_mot j F ω =
      R_mot.duality.pair.deRhamPair
        (criticalRegulator R_mot.duality.toCrystallinePhiModule j
          (R_mot.slope_regular j hj).equiv (evalTwist K D j F)) ω.1 ∧
    ((j - 1).factorial : K) * syntomicRegulatorPairing R_mot j F ω =
      ((eUnit⁻¹ : Kˣ) : K) *
        (heckeDualExpIdCoeff R_mot.duality.pair.pUnit R_mot.heckeTrace R_mot.heckeDet (j : ℤ) *
            R_mot.duality.pair.deRhamPair (evalTwist K D j F) ω.1 +
          heckeDualExpPhiCoeff R_mot.duality.pair.pUnit R_mot.heckeTrace R_mot.heckeDet (j : ℤ) *
            R_mot.duality.pair.deRhamPair (R_mot.duality.pair.phi (evalTwist K D j F)) ω.1) := by
  have hcrit := (criticalRegulator_bigLogarithm_eq R_mot.duality.toCrystallinePhiModule
    R_mot.slope_regular hj hjk (R_mot.slope_regular j hj).equiv rfl F).1
  have h1 : syntomicRegulatorPairing R_mot j F ω =
      R_mot.duality.pair.deRhamPair
        (criticalRegulator R_mot.duality.toCrystallinePhiModule j
          (R_mot.slope_regular j hj).equiv (evalTwist K D j F)) ω.1 := by
    dsimp only [syntomicRegulatorPairing]
    rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, hcrit]
  refine ⟨h1, ?_⟩
  have hfac_ne : ((j - 1).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - 1))
  dsimp only [syntomicRegulatorPairing]
  rw [← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul,
    evalTwist_bigLogarithm R_mot.duality.toCrystallinePhiModule R_mot.slope_regular hj
      (R_mot.slope_regular j hj).equiv rfl F,
    (syntomicTwistRegulator_eq_bkDualExp R_mot.duality j (R_mot.slope_regular j hj).equiv).2,
    bkDualExp_eq_hecke_basis R_mot.duality.pair R_mot.heckeTrace R_mot.heckeDet (j : ℤ)
      R_mot.is_hecke (R_mot.slope_regular j hj).equiv
      (eulerDenomEnd_eq_frobSub_and_ambient R_mot.duality j).1 eUnit heUnit (evalTwist K D j F)]
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]

private theorem units_mul_inv_mul_cancel {K : Type*} [CommRing K] (u : Kˣ) (x : K) :
    (u : K) * (((u⁻¹ : Kˣ) : K) * x) = x := by
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- **Critical Twist Reflection Duality (`j ↔ k - j`)**: when `d_p = p^(k - 1)`, the Euler-cleared
regulator pairings at complementary twists `j` and `k - j` agree on matching moment inputs. -/
theorem syntomicRegulatorPairing_twist_reflection_symm {K D D' : Type*} [Field K] [CharZero K]
    [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D'] {M : ℕ} [NeZero M]
    (R_mot : CriticalMotiveRealization K D D' M)
    (hdet : R_mot.heckeDet = R_mot.duality.pair.pUnit ^ ((R_mot.duality.weightNat : ℤ) - 1))
    {j : ℕ} (hj : 1 ≤ j) (hjk : j + 1 ≤ R_mot.duality.weightNat) (eUnit : Kˣ)
    (heUnit : (eUnit : K) = heckeEulerFactor R_mot.duality.pair.pUnit
      R_mot.heckeTrace (R_mot.heckeDet : K) (j : ℤ))
    (eUnitDual : Kˣ)
    (heUnitDual : (eUnitDual : K) = heckeEulerFactor R_mot.duality.pair.pUnit
      R_mot.heckeTrace (R_mot.heckeDet : K) ((R_mot.duality.weightNat - j : ℕ) : ℤ))
    (F F' : FormalDSeries D)
    (hmom : evalTwist K D j F = evalTwist K D (R_mot.duality.weightNat - j) F')
    (ω : R_mot.duality.filDual (R_mot.duality.pair.dualTwist (j : ℤ)))
    (ω' : R_mot.duality.filDual
      (R_mot.duality.pair.dualTwist ((R_mot.duality.weightNat - j : ℕ) : ℤ)))
    (hω : ω.1 = ω'.1) :
    (eUnit : K) * ((j - 1).factorial : K) * syntomicRegulatorPairing R_mot j F ω =
      (eUnitDual : K) * ((R_mot.duality.weightNat - j - 1).factorial : K) *
        syntomicRegulatorPairing R_mot (R_mot.duality.weightNat - j) F' ω' := by
  have hj_eq := (syntomicRegulatorPairing_critical_and_hecke R_mot hj hjk eUnit heUnit F ω).2
  have hkj_eq := (syntomicRegulatorPairing_critical_and_hecke R_mot (by omega) (by omega)
    eUnitDual heUnitDual F' ω').2
  have hcast : ((R_mot.duality.weightNat - j : ℕ) : ℤ) =
      (R_mot.duality.weightNat : ℤ) - (j : ℤ) := by omega
  obtain ⟨hid_symm, hphi_symm⟩ := heckeDualExpCoeffs_functional_symm R_mot.duality.pair.pUnit
    R_mot.heckeTrace (R_mot.duality.weightNat : ℤ) (j : ℤ)
  rw [mul_assoc (eUnit : K), hj_eq, units_mul_inv_mul_cancel,
    mul_assoc (eUnitDual : K), hkj_eq, units_mul_inv_mul_cancel,
    ← hω, ← hmom, hcast, hdet, hid_symm, hphi_symm]

/-- **Kato's Syntomic Explicit Reciprocity Law** (Kato 2004, Theorems 12.5, 14.2, and 16.6):
evaluating `syntomicRegulatorPairing` on `modularColemanZetaSeries` and `modularTwistedZetaSeries`
recovers the algebraic Manin critical $L$-value times the Coates–Wiles / Soulé moment and the local
Bloch–Kato crystalline period. -/
theorem kato_syntomic_explicit_reciprocity {D D' : Type*} [AddCommGroup D] [Module ℚ D]
    [AddCommGroup D'] [Module ℚ D'] {M : ℕ} [NeZero M]
    (R_mot : CriticalMotiveRealization ℚ D D' M) (χ : DirichletCharacter ℚ M)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ R_mot.duality.weightNat - 1)
    (u : (PowerSeries ℚ)ˣ) (a : ℕ) (γ : D)
    (ω : R_mot.duality.filDual (R_mot.duality.pair.dualTwist (j : ℤ))) :
    syntomicRegulatorPairing R_mot j (modularColemanZetaSeries R_mot χ j hj₁ hj₂ u γ) ω =
      coatesWilesHom ℚ j (Additive.ofMul u) *
        R_mot.duality.pair.deRhamPair
          (criticalRegulator R_mot.duality.toCrystallinePhiModule j
            (R_mot.slope_regular j hj₁).equiv γ) ω.1 *
        R_mot.algebraicLValue χ j hj₁ hj₂ ∧
    syntomicRegulatorPairing R_mot j (modularTwistedZetaSeries R_mot χ j hj₁ hj₂ a γ) ω =
      ((a : ℚ) ^ j) *
        R_mot.duality.pair.deRhamPair
          (criticalRegulator R_mot.duality.toCrystallinePhiModule j
            (R_mot.slope_regular j hj₁).equiv γ) ω.1 *
        R_mot.algebraicLValue χ j hj₁ hj₂ := by
  have hk2 := R_mot.two_le_weight
  have hjk : j + 1 ≤ R_mot.duality.weightNat := by omega
  have hcrit_id := fun (F : FormalDSeries D) ↦
    (criticalRegulator_bigLogarithm_eq R_mot.duality.toCrystallinePhiModule R_mot.slope_regular
      hj₁ hjk (R_mot.slope_regular j hj₁).equiv rfl F).1
  refine ⟨?_, ?_⟩
  · dsimp only [syntomicRegulatorPairing]
    rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul,
      hcrit_id (modularColemanZetaSeries R_mot χ j hj₁ hj₂ u γ)]
    simp only [modularColemanZetaSeries, map_smul, evalTwist_colemanLogDSeries hj₁,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  · dsimp only [syntomicRegulatorPairing]
    rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul,
      hcrit_id (modularTwistedZetaSeries R_mot χ j hj₁ hj₂ a γ)]
    simp only [modularTwistedZetaSeries, map_smul, evalTwist_groupLikeDSeries,
      LinearMap.smul_apply, smul_eq_mul]
    ring

/-- **Kato's Non-Vanishing Syntomic & Local-Tate Localization Criterion**: non-vanishing of
`algebraicLValue` and the local period `η` forces simultaneous non-vanishing of `Z`, its
`bigLogarithm`, its `j`-th twist moment, its `criticalRegulator`, its Fontaine–Messing
`SyntomicH1` class, and its Herr `localTatePair` against `bkExp`. -/
theorem kato_nonvanishing_localization_of_criticalLValue {K D D' : Type*} [Field K] [CharZero K]
    [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D'] {M : ℕ} [NeZero M]
    (R_mot : CriticalMotiveRealization K D D' M) (χ : DirichletCharacter K M)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ R_mot.duality.weightNat - 1) (eDual : D' ≃ₗ[K] D')
    (heDual : eDual.toLinearMap = dualFrobInvSub R_mot.duality.pair (j : ℤ))
    (Z : FormalDSeries D) (ω : R_mot.duality.filDual (R_mot.duality.pair.dualTwist (j : ℤ)))
    {η : K} (hrec : syntomicRegulatorPairing R_mot j Z ω =
      η * R_mot.algebraicLValue χ j hj₁ hj₂)
    (hη : η ≠ 0) (hL : R_mot.algebraicLValue χ j hj₁ hj₂ ≠ 0) :
    Z ≠ 0 ∧
      bigLogarithm R_mot.duality.toCrystallinePhiModule R_mot.slope_regular Z ≠ 0 ∧
      evalTwist K D j Z ≠ 0 ∧
      criticalRegulator R_mot.duality.toCrystallinePhiModule j
        (R_mot.slope_regular j hj₁).equiv (evalTwist K D j Z) ≠ 0 ∧
      R_mot.duality.toFilteredFrobeniusModule.syntomicH1Mk (j : ℤ)
        (evalTwist K D j (colemanStabilize R_mot.duality.toCrystallinePhiModule Z)) ≠ 0 ∧
      localTatePair R_mot.duality.pair (j : ℤ) (evalTwist K D j Z)
        (bkExp R_mot.duality.pair (j : ℤ)
          (R_mot.duality.filDual (R_mot.duality.pair.dualTwist (j : ℤ))) eDual ω) ≠ 0 := by
  have hk2 := R_mot.two_le_weight
  have hjk : j + 1 ≤ R_mot.duality.weightNat := by omega
  have hpair_ne : syntomicRegulatorPairing R_mot j Z ω ≠ 0 := by
    rw [hrec]
    exact mul_ne_zero hη hL
  have hbig_pair_ne : R_mot.duality.pair.deRhamPair
      (evalTwist K D j
        (bigLogarithm R_mot.duality.toCrystallinePhiModule R_mot.slope_regular Z)) ω.1 ≠ 0 := by
    intro h0
    apply hpair_ne
    dsimp only [syntomicRegulatorPairing]
    rw [h0, mul_zero]
  have hadj := bigLogarithm_syntomic_dualExp_adjointness R_mot.duality R_mot.slope_regular hj₁ hjk
    (R_mot.slope_regular j hj₁).equiv rfl eDual heDual Z ω
  have hcrit_eq := (criticalRegulator_bigLogarithm_eq R_mot.duality.toCrystallinePhiModule
    R_mot.slope_regular hj₁ hjk (R_mot.slope_regular j hj₁).equiv rfl Z).1
  refine ⟨fun hZ ↦ hbig_pair_ne (by rw [hZ, map_zero, map_zero, map_zero, LinearMap.zero_apply]),
    fun hBL ↦ hbig_pair_ne (by rw [hBL, map_zero, map_zero, LinearMap.zero_apply]),
    fun hev ↦ hpair_ne ?_, fun hcr ↦ hpair_ne ?_, fun hsyn ↦ hbig_pair_ne ?_,
    fun htate ↦ hbig_pair_ne (by rw [hadj.2.2.1, htate])⟩
  · dsimp only [syntomicRegulatorPairing]
    rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, hcrit_eq, hev, map_zero, map_zero,
      LinearMap.zero_apply]
  · dsimp only [syntomicRegulatorPairing]
    rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, hcrit_eq, hcr, map_zero,
      LinearMap.zero_apply]
  · rw [hadj.1, hsyn, map_zero]
    change inducedTangentPairing R_mot.duality.pair (R_mot.duality.filD (j : ℤ))
      (R_mot.duality.filDual (R_mot.duality.pair.dualTwist (j : ℤ)))
      (R_mot.duality.fil_orthogonal (j : ℤ)) 0 ω = 0
    rw [map_zero, LinearMap.zero_apply]

end SchollManinAndKatoReciprocity

/-! ### 4. Concrete Ground Producers ($p = 5$, $X_0(11)$ at $p = 3$, Weight-$4$ CM at $p = 3$) -/

section ConcreteGroundProducers

/-- Decreasing two-step Hodge filtration equal to `⊤` for `r ≤ 0`, `L` on `1 ≤ r ≤ w`, else `⊥`. -/
def criticalStripFiltration {K D : Type*} [CommRing K] [AddCommGroup D] [Module K D]
    (w : ℤ) (L : Submodule K D) : ℤ → Submodule K D :=
  fun r ↦ if r ≤ 0 then ⊤ else if r ≤ w then L else ⊥

/-- Antitonicity of `criticalStripFiltration w L` for every `w ∈ ℤ` and submodule `L`. -/
theorem criticalStripFiltration_antitone {K D : Type*} [CommRing K] [AddCommGroup D] [Module K D]
    (w : ℤ) (L : Submodule K D) : Antitone (criticalStripFiltration w L) := by
  intro r s hrs
  dsimp only [criticalStripFiltration]
  by_cases hs0 : s ≤ 0
  · have hr0 : r ≤ 0 := le_trans hrs hs0
    simp only [hr0, hs0, ↓reduceIte, le_rfl]
  · by_cases hsw : s ≤ w
    · by_cases hr0 : r ≤ 0
      · simp only [hr0, ↓reduceIte, le_top]
      · have hrw : r ≤ w := le_trans hrs hsw
        simp only [hr0, hrw, hs0, hsw, ↓reduceIte, le_rfl]
    · simp only [hs0, hsw, ↓reduceIte, bot_le]

/-- Self-orthogonality of `criticalStripFiltration w L` under `r ↦ (w + 1) - r` for `0 ≤ w`. -/
theorem criticalStripFiltration_orthogonal {K D : Type*} [CommRing K] [AddCommGroup D]
    [Module K D] {B : D →ₗ[K] D →ₗ[K] K} {L : Submodule K D}
    (hIso : IsOrthogonalFiltration B L L) {w : ℤ} (hw : 0 ≤ w) (r : ℤ) :
    IsOrthogonalFiltration B (criticalStripFiltration w L r)
      (criticalStripFiltration w L ((w + 1) - r)) := by
  intro x hx y hy
  change x ∈ (if r ≤ 0 then ⊤ else if r ≤ w then L else ⊥) at hx
  change y ∈ (if (w + 1) - r ≤ 0 then ⊤ else if (w + 1) - r ≤ w then L else ⊥) at hy
  by_cases hr0 : r ≤ 0
  · have hd0 : ¬ ((w + 1) - r ≤ 0) := by omega
    have hdw : ¬ ((w + 1) - r ≤ w) := by omega
    rw [ite_eq_right hd0, ite_eq_right hdw, Submodule.mem_bot] at hy
    rw [hy, map_zero]
  · by_cases hrw : r ≤ w
    · have hd0 : ¬ ((w + 1) - r ≤ 0) := by omega
      have hdw : (w + 1) - r ≤ w := by omega
      rw [ite_eq_right hr0, ite_eq_left hrw] at hx
      rw [ite_eq_right hd0, ite_eq_left hdw] at hy
      exact hIso x hx y hy
    · rw [ite_eq_right hr0, ite_eq_right hrw, Submodule.mem_bot] at hx
      rw [hx, map_zero, LinearMap.zero_apply]

/-- **Duality Producer #1**: Rank-`1` weight-`2` cyclotomic/Eisenstein duality at `p = 5`. -/
def cyclotomicDualityFive : FilteredCrystallineDuality ℚ ℚ ℚ :=
  ⟨cyclotomicPairQ5, 5, rfl, 2, rfl, criticalStripFiltration 0 ⊥,
    criticalStripFiltration_antitone 0 ⊥, criticalStripFiltration 1 ⊤,
    criticalStripFiltration_antitone 1 ⊤, fun r x hx y hy ↦ by
      change x ∈ (if r ≤ 0 then ⊤ else if r ≤ 0 then (⊥ : Submodule ℚ ℚ) else ⊥) at hx
      change y ∈ (if 2 - r ≤ 0 then ⊤ else if 2 - r ≤ 1 then (⊤ : Submodule ℚ ℚ) else ⊥) at hy
      by_cases hr : r ≤ 0
      · have hd0 : ¬ (2 - r ≤ 0) := by omega
        have hd1 : ¬ (2 - r ≤ 1) := by omega
        rw [ite_eq_right hd0, ite_eq_right hd1, Submodule.mem_bot] at hy
        rw [hy, map_zero]
      · rw [ite_eq_right hr, ite_eq_right hr, Submodule.mem_bot] at hx
        rw [hx, map_zero, LinearMap.zero_apply]⟩

/-- Slope regularity of `cyclotomicDualityFive.toCrystallinePhiModule` across all `n ≥ 1`. -/
theorem isSlopeRegular_cyclotomicDualityFive :
    cyclotomicDualityFive.toCrystallinePhiModule.IsSlopeRegular := fun n hn ↦ by
  let c : ℚ := 1 - ((5 : ℚ)⁻¹ ^ n) * (1 / 5 : ℚ)
  have hc_pos : 0 < c := by
    have hpow : (5 : ℚ) ≤ (5 : ℚ) ^ n := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 5) hn
    have hinv_le : (5 : ℚ)⁻¹ ^ n ≤ (1 / 5 : ℚ) := by
      rw [inv_pow, one_div]
      exact inv_anti₀ (by norm_num : (0 : ℚ) < 5) hpow
    have hnonneg : 0 ≤ (5 : ℚ)⁻¹ ^ n := pow_nonneg (by norm_num) n
    dsimp only [c]
    nlinarith
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hend : eulerDenomEnd cyclotomicDualityFive.toCrystallinePhiModule n = c • LinearMap.id :=
    LinearMap.ext fun x ↦ by
      change x - ((5 : ℚ)⁻¹ ^ n) * ((1 / 5 : ℚ) * x) = c * x
      dsimp only [c]
      ring
  refine ⟨⟨c • LinearMap.id, c⁻¹ • LinearMap.id, LinearMap.ext fun x ↦ ?_,
    LinearMap.ext fun x ↦ ?_⟩, hend.symm⟩
  · change c * (c⁻¹ * x) = x
    rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  · change c⁻¹ * (c * x) = x
    rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]

/-- **Realization Producer #1**: Rank-`1` weight-`2` cyclotomic realization at `p = 5`. -/
noncomputable def cyclotomicEisensteinRealizationFive : CriticalMotiveRealization ℚ ℚ ℚ 5 where
  duality := cyclotomicDualityFive
  two_le_weight := le_rfl
  slope_regular := isSlopeRegular_cyclotomicDualityFive
  heckeTrace := 2 / 5
  heckeDet := Units.mk0 (1 / 25 : ℚ) (by norm_num)
  is_hecke := cyclotomicQ5_isHeckeQuadratic
  maninSymbol := weight2PlusSymbol ℚ
  is_manin := isManinSymbol_weight2PlusSymbol ℚ

/-- Explicit non-zero reciprocity verification on `cyclotomicEisensteinRealizationFive` at `j = 1`
with `circularColemanUnitSevenRat` (`coatesWilesHom = 3`, `Reg_1 = -25/6`, `L_alg = 2`, `-25`). -/
theorem cyclotomicEisensteinRealizationFive_reciprocity :
    let ω : cyclotomicDualityFive.filDual (cyclotomicDualityFive.pair.dualTwist 1) :=
      ⟨1, Submodule.mem_top⟩
    cyclotomicEisensteinRealizationFive.algebraicLValue (quadCharMod5 ℚ) 1 le_rfl le_rfl = 2 ∧
      syntomicRegulatorPairing cyclotomicEisensteinRealizationFive 1
        (modularColemanZetaSeries cyclotomicEisensteinRealizationFive (quadCharMod5 ℚ) 1
          le_rfl le_rfl circularColemanUnitSevenRat 1) ω = -25 ∧
      (-25 : ℚ) ≠ 0 := by
  intro ω
  have hL :
      cyclotomicEisensteinRealizationFive.algebraicLValue (quadCharMod5 ℚ) 1 le_rfl le_rfl = 2 :=
    criticalLValue_weight2PlusSymbol ℚ
  have hM : cyclotomicEisensteinRealizationFive.duality.toCrystallinePhiModule =
      cyclotomicDualityFive.toCrystallinePhiModule := rfl
  have hcr : criticalRegulator cyclotomicEisensteinRealizationFive.duality.toCrystallinePhiModule 1
      (cyclotomicEisensteinRealizationFive.slope_regular 1 le_rfl).equiv 1 = -(25 / 6 : ℚ) := by
    rw [criticalRegulator_congr_equiv hM 1
      (cyclotomicEisensteinRealizationFive.slope_regular 1 le_rfl).equiv cyclotomicQ5EulerEquiv rfl
      (eulerDenomEnd_eq_frobSub_and_ambient cyclotomicDualityFive 1).1.symm 1]
    have hf1 : (((1 - 1).factorial : ℚ)⁻¹) = 1 := by norm_num
    rw [criticalRegulator, LinearMap.smul_apply, hf1, one_smul,
      (syntomicTwistRegulator_eq_bkDualExp cyclotomicDualityFive 1 cyclotomicQ5EulerEquiv).2]
    change bkDualExp cyclotomicPairQ5 1 cyclotomicQ5EulerEquiv 1 = -(25 / 6)
    rw [cyclotomicQ5_bkDualExp_apply]
    norm_num
  refine ⟨hL, ?_, by norm_num⟩
  rw [(kato_syntomic_explicit_reciprocity cyclotomicEisensteinRealizationFive (quadCharMod5 ℚ)
    le_rfl le_rfl circularColemanUnitSevenRat 1 1 ω).1, hL,
    coatesWilesHom_circularColemanUnitSevenRat.1, hcr]
  change (3 : ℚ) * (-(25 / 6 : ℚ) * 1) * 2 = -25
  norm_num

/-- **Duality Producer #2 (Weight `k = 2`, Elliptic Newform `X_0(11)` at `p = 3`)**. -/
def x0ElevenDualityThree : FilteredCrystallineDuality ℚ (ℚ × ℚ) (ℚ × ℚ) :=
  ⟨modularX011PairQ3, 3, rfl, 2, rfl, criticalStripFiltration 1 modularX011Fil,
    criticalStripFiltration_antitone 1 modularX011Fil, criticalStripFiltration 1 modularX011Fil,
    criticalStripFiltration_antitone 1 modularX011Fil,
    criticalStripFiltration_orthogonal modularX011Q3_isOrthogonalFiltration (by decide)⟩

/-- Filtered Dieudonné identification `x0ElevenDualityThree.toFilteredFrobeniusModule =
x0ElevenProdQ`. -/
theorem toFilteredFrobeniusModule_x0ElevenDualityThree :
    x0ElevenDualityThree.toFilteredFrobeniusModule = x0ElevenProdQ := by
  apply FilteredFrobeniusModule.ext
  · intro r
    have hline : Submodule.map finTwoProdEquiv.toLinearMap modularHodgeLine = modularX011Fil := by
      rw [modularHodgeLine, modularX011Fil, Submodule.map_span, Set.image_singleton]
      rfl
    change (if r ≤ 0 then ⊤ else if r ≤ 1 then modularX011Fil else ⊥) =
      Submodule.map finTwoProdEquiv.toLinearMap
        (if r ≤ 0 then ⊤ else if r = 1 then modularHodgeLine else ⊥)
    by_cases hr0 : r ≤ 0
    · simp only [hr0, ↓reduceIte, Submodule.map_top, LinearEquiv.range]
    · by_cases hr1 : r = 1
      · subst hr1
        simp only [hr0, le_rfl, ↓reduceIte, hline]
      · have hnot1 : ¬ (r ≤ 1) := by omega
        simp only [hr0, hr1, hnot1, ↓reduceIte, Submodule.map_bot]
  · refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
    · change -((1 * Units.mk0 (3 : ℚ) (by norm_num) ^ ((2 : ℤ) - 1) : ℚˣ) : ℚ) * y =
        (Matrix.toLin' (modularFrobeniusMatrix 3 (-1)) ![x, y]) 0
      simp only [Matrix.toLin'_apply, modularFrobeniusMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · change x + (-1 : ℚ) * y = (Matrix.toLin' (modularFrobeniusMatrix 3 (-1)) ![x, y]) 1
      simp only [Matrix.toLin'_apply, modularFrobeniusMatrix, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  · rfl

/-- Slope regularity of `x0ElevenDualityThree.toCrystallinePhiModule` across all `n ≥ 1`. -/
theorem isSlopeRegular_x0ElevenDualityThree :
    x0ElevenDualityThree.toCrystallinePhiModule.IsSlopeRegular := fun n _ ↦ by
  let eVal : ℚ := heckeEulerFactor modularX011PairQ3.pUnit (-1 : ℚ) (3 : ℚ) (n : ℤ)
  have he_pos : 0 < eVal := by
    dsimp only [eVal, heckeEulerFactor, modularX011PairQ3, modularSymplecticPair]
    have h1 : 0 ≤ ((Units.mk0 (3 : ℚ) (by norm_num) ^ (-(n : ℤ)) : ℚˣ) : ℚ) := by
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
      positivity
    have h2 : 0 ≤ ((Units.mk0 (3 : ℚ) (by norm_num) ^ (-2 * (n : ℤ)) : ℚˣ) : ℚ) := by
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
      positivity
    linarith
  let eqv := heckeFrobSubEquiv modularX011PairQ3 (-1 : ℚ) (3 : ℚ) (n : ℤ)
    modularX011Q3_isHeckeQuadratic (Units.mk0 eVal (ne_of_gt he_pos)) (Units.val_mk0 _)
  rw [CrystallinePhiModule.IsEulerRegularAt,
    (eulerDenomEnd_eq_frobSub_and_ambient x0ElevenDualityThree n).1]
  exact ⟨⟨eqv.toLinearMap, eqv.symm.toLinearMap, LinearMap.ext eqv.apply_symm_apply,
    LinearMap.ext eqv.symm_apply_apply⟩, rfl⟩

/-- **Realization Producer #2 (Weight `k = 2`, Irreducible `X_0(11)` at `p = 3`)**. -/
noncomputable def x0ElevenRealizationThree : CriticalMotiveRealization ℚ (ℚ × ℚ) (ℚ × ℚ) 5 where
  duality := x0ElevenDualityThree
  two_le_weight := le_rfl
  slope_regular := isSlopeRegular_x0ElevenDualityThree
  heckeTrace := -1
  heckeDet := Units.mk0 (3 : ℚ) (by norm_num)
  is_hecke := modularX011Q3_isHeckeQuadratic
  maninSymbol := weight2PlusSymbol ℚ
  is_manin := isManinSymbol_weight2PlusSymbol ℚ

/-- **Explicit Reciprocity & Non-Vanishing Witness for `X_0(11)` at `p = 3, j = 1`**: exact
pairing `-8 / 5 ≠ 0` and simultaneous non-vanishing of `Z`, `bigLogarithm`, `SyntomicH1`, and
`localTatePair`. -/
theorem x0ElevenRealizationThree_reciprocity_and_nonvanishing :
    let ω : x0ElevenDualityThree.filDual (x0ElevenDualityThree.pair.dualTwist 1) :=
      ⟨(1, 0), Submodule.subset_span (Set.mem_singleton (1, 0))⟩
    let Z := modularColemanZetaSeries x0ElevenRealizationThree (quadCharMod5 ℚ) 1 le_rfl le_rfl
      circularColemanUnitFiveRat (0, 1)
    syntomicRegulatorPairing x0ElevenRealizationThree 1
        (groupLikeDSeries ℚ (ℚ × ℚ) 1 (0, 1)) ω = -(2 / 5 : ℚ) ∧
      syntomicRegulatorPairing x0ElevenRealizationThree 1 Z ω = -(8 / 5 : ℚ) ∧
      Z ≠ 0 ∧
      bigLogarithm x0ElevenDualityThree.toCrystallinePhiModule
        isSlopeRegular_x0ElevenDualityThree Z ≠ 0 ∧
      x0ElevenDualityThree.toFilteredFrobeniusModule.syntomicH1Mk 1
        (evalTwist ℚ (ℚ × ℚ) 1
          (colemanStabilize x0ElevenDualityThree.toCrystallinePhiModule Z)) ≠ 0 ∧
      localTatePair x0ElevenDualityThree.pair 1 (evalTwist ℚ (ℚ × ℚ) 1 Z)
        (bkExp x0ElevenDualityThree.pair 1
          (x0ElevenDualityThree.filDual (x0ElevenDualityThree.pair.dualTwist 1))
          modularX011Q3DualInvEquiv ω) ≠ 0 := by
  intro ω Z
  have hM : x0ElevenRealizationThree.duality.toCrystallinePhiModule =
      x0ElevenDualityThree.toCrystallinePhiModule := rfl
  have hcr_pair : x0ElevenRealizationThree.duality.pair.deRhamPair
      (criticalRegulator x0ElevenRealizationThree.duality.toCrystallinePhiModule 1
        (x0ElevenRealizationThree.slope_regular 1 le_rfl).equiv (0, 1)) ω.1 = -(2 / 5 : ℚ) := by
    rw [criticalRegulator_congr_equiv hM 1
      (x0ElevenRealizationThree.slope_regular 1 le_rfl).equiv modularX011Q3EulerEquiv rfl
      (eulerDenomEnd_eq_frobSub_and_ambient x0ElevenDualityThree 1).1.symm (0, 1)]
    have hf1 : (((1 - 1).factorial : ℚ)⁻¹) = 1 := by norm_num
    rw [criticalRegulator, LinearMap.smul_apply, hf1, one_smul,
      (syntomicTwistRegulator_eq_bkDualExp x0ElevenDualityThree 1 modularX011Q3EulerEquiv).2]
    exact modularX011Q3_bkDualExp_pairing_basis.1
  have hgl : syntomicRegulatorPairing x0ElevenRealizationThree 1
      (groupLikeDSeries ℚ (ℚ × ℚ) 1 (0, 1)) ω = -(2 / 5 : ℚ) := by
    rw [(syntomicRegulatorPairing_critical_and_hecke x0ElevenRealizationThree le_rfl le_rfl
      (Units.mk0 (5 / 3 : ℚ) (by norm_num)) modularX011Q3_eulerFactor_eq.1.symm _ ω).1,
      evalTwist_groupLikeDSeries, Nat.cast_one, one_pow, one_smul, hcr_pair]
  have hL : x0ElevenRealizationThree.algebraicLValue (quadCharMod5 ℚ) 1 le_rfl le_rfl = 2 :=
    criticalLValue_weight2PlusSymbol ℚ
  have hrec := (kato_syntomic_explicit_reciprocity x0ElevenRealizationThree (quadCharMod5 ℚ)
    le_rfl le_rfl circularColemanUnitFiveRat 1 (0, 1) ω).1
  rw [coatesWilesHom_circularColemanUnitFiveRat.1, hcr_pair] at hrec
  have hZ_val : syntomicRegulatorPairing x0ElevenRealizationThree 1 Z ω = -(8 / 5 : ℚ) := by
    change syntomicRegulatorPairing x0ElevenRealizationThree 1
      (modularColemanZetaSeries _ _ 1 le_rfl le_rfl _ _) ω = -(8 / 5 : ℚ)
    rw [hrec, hL]
    norm_num
  have hnv := kato_nonvanishing_localization_of_criticalLValue x0ElevenRealizationThree
    (quadCharMod5 ℚ) le_rfl le_rfl modularX011Q3DualInvEquiv rfl Z ω hrec (by norm_num)
    (by
      rw [hL]
      norm_num)
  exact ⟨hgl, hZ_val, hnv.1, hnv.2.1, hnv.2.2.2.2.1, hnv.2.2.2.2.2⟩

/-- **Duality Producer #3 (Higher Weight `k = 4`, Irreducible Supersingular CM at `p = 3`)**. -/
def weightFourCMDualityThree : FilteredCrystallineDuality ℚ (ℚ × ℚ) (ℚ × ℚ) :=
  ⟨modularSymplecticPair (Units.mk0 (3 : ℚ) (by norm_num)) 1 4 0, 3, rfl, 4, rfl,
    criticalStripFiltration 3 modularX011Fil, criticalStripFiltration_antitone 3 modularX011Fil,
    criticalStripFiltration 3 modularX011Fil, criticalStripFiltration_antitone 3 modularX011Fil,
    criticalStripFiltration_orthogonal modularX011Q3_isOrthogonalFiltration (by decide)⟩

/-- Crystalline `φ`-module identification `weightFourCMDualityThree.toCrystallinePhiModule =
ratWeightFourCMThree`. -/
theorem toCrystallinePhiModule_weightFourCMDualityThree :
    weightFourCMDualityThree.toCrystallinePhiModule = ratWeightFourCMThree := by
  refine congrArg (fun f ↦
    CrystallinePhiModule.mk f 3 (Units.mk0 (3 : ℚ) (by norm_num)) rfl) ?_
  ext ⟨x, y⟩
  · change -((1 * Units.mk0 (3 : ℚ) (by norm_num) ^ ((4 : ℤ) - 1) : ℚˣ) : ℚ) * y = -27 * y
    norm_num
  · change x + (0 : ℚ) * y = x
    ring

/-- Slope regularity of `weightFourCMDualityThree.toCrystallinePhiModule`. -/
theorem isSlopeRegular_weightFourCMDualityThree :
    weightFourCMDualityThree.toCrystallinePhiModule.IsSlopeRegular := by
  rw [toCrystallinePhiModule_weightFourCMDualityThree]
  exact isSlopeRegular_ratWeightFourCMThree

/-- Quadratic CM Frobenius relation `φ² + 27 id = 0` on `weightFourCMDualityThree`. -/
theorem isHeckeQuadratic_weightFourCMDualityThree :
    IsHeckeQuadratic weightFourCMDualityThree.pair.phi.toLinearMap (0 : ℚ) (27 : ℚ) := by
  intro ⟨x, y⟩
  have hphi : ∀ a b : ℚ, weightFourCMDualityThree.pair.phi (a, b) = (-27 * b, a) := fun a b ↦
    congrArg (fun M ↦ M.frobenius (a, b)) toCrystallinePhiModule_weightFourCMDualityThree
  simp only [LinearEquiv.coe_coe, hphi]
  ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Prod.fst_zero, smul_eq_mul]
    ring
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
    ring

/-- **Realization Producer #3 (Higher Weight `k = 4`, Irreducible CM Kuga–Sato Newform)**. -/
noncomputable def weightFourCMRealizationThree :
    CriticalMotiveRealization ℚ (ℚ × ℚ) (ℚ × ℚ) 5 where
  duality := weightFourCMDualityThree
  two_le_weight := by decide
  slope_regular := isSlopeRegular_weightFourCMDualityThree
  heckeTrace := 0
  heckeDet := Units.mk0 (27 : ℚ) (by norm_num)
  is_hecke := isHeckeQuadratic_weightFourCMDualityThree
  maninSymbol := weight4ManinSymbol ℚ
  is_manin := isManinSymbol_weight4ManinSymbol ℚ

/-- Cardinality witness `(unitCardWeight4Level3 : ℚ) = card (SchollKugaGroup 2 3)` (`= 648`). -/
theorem card_weight4Level3_eq :
    (unitCardWeight4Level3 : ℚ) = (Fintype.card (SchollKugaGroup (4 - 2) 3) : ℚ) := by
  have hc : Fintype.card (SchollKugaGroup 2 3) = 648 := weight4Level3_scholl_isolation.1
  rw [hc]
  rfl

/-- **All-Twists Weight-`4` CM Syntomic Reciprocity, `j ↔ 4 - j` Symmetry, & Kuga–Sato Period
Theorem**: across `j ∈ {1, 2, 3}`, `syntomicRegulatorPairing` evaluates to `1 / 6`, `1 / 2`, and
`9 / 28`, satisfies `1 ↔ 3` reflection symmetry, and matches `kugaParabolicLFunctional = 10`. -/
theorem weightFourCMRealizationThree_all_critical_twists :
    let ω₁ : weightFourCMDualityThree.filDual (weightFourCMDualityThree.pair.dualTwist 1) :=
      ⟨(1, 0), Submodule.subset_span (Set.mem_singleton (1, 0))⟩
    let ω₂ : weightFourCMDualityThree.filDual (weightFourCMDualityThree.pair.dualTwist 2) :=
      ⟨(1, 0), Submodule.subset_span (Set.mem_singleton (1, 0))⟩
    let ω₃ : weightFourCMDualityThree.filDual (weightFourCMDualityThree.pair.dualTwist 3) :=
      ⟨(1, 0), Submodule.subset_span (Set.mem_singleton (1, 0))⟩
    let γSeries := groupLikeDSeries ℚ (ℚ × ℚ) 1 (0, -1)
    let i₂ : Fin ((4 - 2) + 1) := ⟨1, by decide⟩
    syntomicRegulatorPairing weightFourCMRealizationThree 1 γSeries ω₁ = 1 / 6 ∧
      syntomicRegulatorPairing weightFourCMRealizationThree 2 γSeries ω₂ = 1 / 2 ∧
      syntomicRegulatorPairing weightFourCMRealizationThree 3 γSeries ω₃ = 9 / 28 ∧
      (4 : ℚ) * ((1 - 1).factorial : ℚ) *
          syntomicRegulatorPairing weightFourCMRealizationThree 1 γSeries ω₁ =
        (28 / 27 : ℚ) * ((3 - 1).factorial : ℚ) *
          syntomicRegulatorPairing weightFourCMRealizationThree 3 γSeries ω₃ ∧
      syntomicRegulatorPairing weightFourCMRealizationThree 2
          (modularColemanZetaSeries weightFourCMRealizationThree (quadCharMod5 ℚ) 2
            (by decide) (by decide) circularColemanUnitFiveRat (0, -1)) ω₂ = 10 ∧
      kugaParabolicLFunctional 3 4 unitCardWeight4Level3 card_weight4Level3_eq
          (quadCharMod5 ℚ) (weight4ManinSymbol ℚ)
          (symmH1Basis (4 - 2) ℚ i₂).1 = 10 := by
  intro ω₁ ω₂ ω₃ γSeries i₂
  obtain ⟨hc1, hc2, hc3⟩ := criticalRegulator_ratWeightFourCMThree_all_critical 0 (-1)
  have hcr_eq : ∀ (j : ℕ) (hj : 1 ≤ j),
      criticalRegulator weightFourCMRealizationThree.duality.toCrystallinePhiModule j
        (weightFourCMRealizationThree.slope_regular j hj).equiv (0, -1) =
      criticalRegulator ratWeightFourCMThree j
        (isSlopeRegular_ratWeightFourCMThree j hj).equiv (0, -1) := fun j hj ↦
    criticalRegulator_congr_equiv toCrystallinePhiModule_weightFourCMDualityThree j
      (weightFourCMRealizationThree.slope_regular j hj).equiv
      (isSlopeRegular_ratWeightFourCMThree j hj).equiv rfl rfl (0, -1)
  have he1 : heckeEulerFactor weightFourCMDualityThree.pair.pUnit 0 27 1 = 4 := by
    simp only [heckeEulerFactor, weightFourCMDualityThree, modularSymplecticPair]
    norm_num
  have he2 : heckeEulerFactor weightFourCMDualityThree.pair.pUnit 0 27 2 = 4 / 3 := by
    simp only [heckeEulerFactor, weightFourCMDualityThree, modularSymplecticPair]
    norm_num
  have he3 : heckeEulerFactor weightFourCMDualityThree.pair.pUnit 0 27 3 = 28 / 27 := by
    simp only [heckeEulerFactor, weightFourCMDualityThree, modularSymplecticPair]
    norm_num
  have hp1 : syntomicRegulatorPairing weightFourCMRealizationThree 1 γSeries ω₁ = 1 / 6 := by
    rw [(syntomicRegulatorPairing_critical_and_hecke weightFourCMRealizationThree le_rfl
      (by decide) (Units.mk0 4 (by norm_num)) he1.symm γSeries ω₁).1,
      evalTwist_groupLikeDSeries, Nat.cast_one, one_pow, one_smul, hcr_eq 1 le_rfl, hc1]
    change symplecticPair ℚ _ (1, 0) = 1 / 6
    simp only [symplecticPair, LinearMap.mk₂_apply]
    norm_num
  have hp2 : syntomicRegulatorPairing weightFourCMRealizationThree 2 γSeries ω₂ = 1 / 2 := by
    rw [(syntomicRegulatorPairing_critical_and_hecke weightFourCMRealizationThree (by decide)
      (by decide) (Units.mk0 (4 / 3) (by norm_num)) he2.symm γSeries ω₂).1,
      evalTwist_groupLikeDSeries, Nat.cast_one, one_pow, one_smul, hcr_eq 2 (by decide), hc2]
    change symplecticPair ℚ _ (1, 0) = 1 / 2
    simp only [symplecticPair, LinearMap.mk₂_apply]
    norm_num
  have hp3 : syntomicRegulatorPairing weightFourCMRealizationThree 3 γSeries ω₃ = 9 / 28 := by
    rw [(syntomicRegulatorPairing_critical_and_hecke weightFourCMRealizationThree (by decide)
      le_rfl (Units.mk0 (28 / 27) (by norm_num)) he3.symm γSeries ω₃).1,
      evalTwist_groupLikeDSeries, Nat.cast_one, one_pow, one_smul, hcr_eq 3 (by decide), hc3]
    change symplecticPair ℚ _ (1, 0) = 9 / 28
    simp only [symplecticPair, LinearMap.mk₂_apply]
    norm_num
  have hsymm : (4 : ℚ) * ((1 - 1).factorial : ℚ) *
      syntomicRegulatorPairing weightFourCMRealizationThree 1 γSeries ω₁ =
      (28 / 27 : ℚ) * ((3 - 1).factorial : ℚ) *
        syntomicRegulatorPairing weightFourCMRealizationThree 3 γSeries ω₃ :=
    syntomicRegulatorPairing_twist_reflection_symm weightFourCMRealizationThree
      (Units.ext (by
        change (27 : ℚ) = ((Units.mk0 (3 : ℚ) (by norm_num) ^ ((4 : ℤ) - 1) : ℚˣ) : ℚ)
        norm_num))
      le_rfl (by decide) (Units.mk0 4 (by norm_num)) he1.symm
      (Units.mk0 (28 / 27) (by norm_num)) he3.symm γSeries γSeries
      (by
        rw [evalTwist_groupLikeDSeries, evalTwist_groupLikeDSeries]
        norm_num)
      ω₁ ω₃ rfl
  have hcol : syntomicRegulatorPairing weightFourCMRealizationThree 2
      (modularColemanZetaSeries weightFourCMRealizationThree (quadCharMod5 ℚ) 2
        (by decide) (by decide) circularColemanUnitFiveRat (0, -1)) ω₂ = 10 := by
    rw [(kato_syntomic_explicit_reciprocity weightFourCMRealizationThree (quadCharMod5 ℚ)
      (by decide) (by decide) circularColemanUnitFiveRat 1 (0, -1) ω₂).1,
      coatesWilesHom_circularColemanUnitFiveRat.2.1, hcr_eq 2 (by decide), hc2]
    have hL4 : weightFourCMRealizationThree.algebraicLValue (quadCharMod5 ℚ) 2
        (by decide) (by decide) = 10 := criticalLValue_weight4ManinSymbol_quadCharMod5 ℚ
    rw [hL4]
    change (2 : ℚ) * symplecticPair ℚ _ (1, 0) * 10 = 10
    simp only [symplecticPair, LinearMap.mk₂_apply]
    norm_num
  have hkuga : kugaParabolicLFunctional 3 4 unitCardWeight4Level3 card_weight4Level3_eq
      (quadCharMod5 ℚ) (weight4ManinSymbol ℚ)
      (symmH1Basis (4 - 2) ℚ i₂).1 = 10 := by
    have hiso := (kugaParabolicLFunctional_boundary_and_criticalLValue 3
      (by decide : 2 ≤ 4) (by decide : 1 ≤ 2) (by decide : 2 ≤ 4 - 1) (i := i₂) rfl
      unitCardWeight4Level3 card_weight4Level3_eq (quadCharMod5 ℚ) (weight4ManinSymbol ℚ)
      (Submodule.zero_mem (boundaryKunnethSubmodule 2 ℚ))).2
    exact hiso.trans (criticalLValue_weight4ManinSymbol_quadCharMod5 ℚ)
  exact ⟨hp1, hp2, hp3, hsymm, hcol, hkuga⟩

end ConcreteGroundProducers

/-! ### 5. Sharpness and Obstruction Theorems -/

section SharpnessAndObstructions

/-- **Sharpness #1a (Mazur–Tate–Teitelbaum Trivial-Zero Regulator Vanishing)**: when
`φ(evalTwist K D j F) = p^(j - 1) • evalTwist K D j F`, `bigLogarithm` twist specialization and
its de Rham pairing vanish even on non-zero zeta inputs (`ratCyclotomicFiveTrivial`). -/
theorem sharpness_trivial_zero_regulator_vanishing {K D D' : Type*} [CommRing K]
    [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D']
    (P : FilteredCrystallineDuality K D D') (hSlope : P.toCrystallinePhiModule.IsSlopeRegular)
    {j : ℕ} (hj : 1 ≤ j) (F : FormalDSeries D)
    (hEigen : P.pair.phi (evalTwist K D j F) =
      (P.pair.pUnit ^ ((j : ℤ) - 1) : Kˣ).val • evalTwist K D j F)
    (ω : P.filDual (P.pair.dualTwist (j : ℤ))) :
    evalTwist K D j (bigLogarithm P.toCrystallinePhiModule hSlope F) = 0 ∧
      P.pair.deRhamPair (evalTwist K D j (bigLogarithm P.toCrystallinePhiModule hSlope F)) ω.1 =
        0 ∧
      evalTwist ℚ ℚ 1 (groupLikeDSeries ℚ ℚ 1 1) = 1 ∧
      evalTwist ℚ ℚ 1 (bigLogarithm ratCyclotomicFiveTrivial
        isSlopeRegular_ratCyclotomicFiveTrivial (groupLikeDSeries ℚ ℚ 1 1)) = 0 := by
  have htz := (syntomicTwistRegulator_eq_zero_of_eigenvalue P.toCrystallinePhiModule j
    (hSlope j hj).equiv hEigen).2
  have hbl : evalTwist K D j (bigLogarithm P.toCrystallinePhiModule hSlope F) = 0 := by
    rw [evalTwist_bigLogarithm P.toCrystallinePhiModule hSlope hj (hSlope j hj).equiv rfl F, htz]
  have h5_bl : evalTwist ℚ ℚ 1 (bigLogarithm ratCyclotomicFiveTrivial
      isSlopeRegular_ratCyclotomicFiveTrivial (groupLikeDSeries ℚ ℚ 1 1)) = 0 := by
    rw [evalTwist_bigLogarithm ratCyclotomicFiveTrivial isSlopeRegular_ratCyclotomicFiveTrivial
      le_rfl (isSlopeRegular_ratCyclotomicFiveTrivial 1 le_rfl).equiv rfl _,
      evalTwist_groupLikeDSeries, Nat.cast_one, one_pow, one_smul]
    exact (syntomicTwistRegulator_eq_zero_of_eigenvalue ratCyclotomicFiveTrivial 1
      (isSlopeRegular_ratCyclotomicFiveTrivial 1 le_rfl).equiv rfl).2
  refine ⟨hbl, ?_, ?_, h5_bl⟩
  · rw [hbl, map_zero, LinearMap.zero_apply]
  · rw [evalTwist_groupLikeDSeries]
    norm_num

/-- **Sharpness #1b (Split-Multiplicative Crystalline Pole & Fontaine–Messing Resonance)**. -/
theorem sharpness_split_multiplicative_and_crystalline_pole :
    heckeEulerFactor splitMultPairQ3.pUnit (4 : ℚ) (3 : ℚ) 1 = 0 ∧
      ¬ Function.Bijective (frobSub splitMultPairQ3 1) ∧
      ¬ resonantModularAtThree.IsFrobeniusNonresonant 1 ∧
      resonantModularAtThree.tangentToSyntomicH1 1 = 0 ∧
      ¬ ratSingularFiveAtOne.IsEulerRegularAt 1 :=
  ⟨splitMultQ3_eulerFactor_eq_zero, splitMultQ3_frobSub_not_bijective,
    not_isFrobeniusNonresonant_resonantModular_one,
    tangentToSyntomicH1_resonantModular_one_eq_zero,
    not_isEulerRegularAt_ratSingularFiveAtOne.1⟩

/-- **Sharpness #2a (Sign-Parity Mismatch & Odd-Weight Untwisted Coleman Moment Vanishing)**. -/
theorem sharpness_opposite_parity_and_odd_coleman_vanishing (c : ℕ) [NeZero c] :
    mod4PlusSymbol ℚ ≠ 0 ∧
      criticalLValue (oddCharMod4 ℚ) 2 1 le_rfl le_rfl (mod4PlusSymbol ℚ) = 0 ∧
      syntomicRegulatorPairing weightFourCMRealizationThree 3
        (colemanLogDSeries (ℚ × ℚ) (circularColemanUnit c) (0, -1))
        ⟨(1, 0), Submodule.subset_span (Set.mem_singleton (1, 0))⟩ = 0 ∧
      syntomicRegulatorPairing weightFourCMRealizationThree 3
        (groupLikeDSeries ℚ (ℚ × ℚ) 1 (0, -1))
        ⟨(1, 0), Submodule.subset_span (Set.mem_singleton (1, 0))⟩ = 9 / 28 := by
  obtain ⟨_, hmod4_ne, _, hmod4_zero⟩ := sharpness_opposite_parity_mod4 (R := ℚ)
  refine ⟨hmod4_ne, hmod4_zero, ?_, weightFourCMRealizationThree_all_critical_twists.2.2.1⟩
  have he3 : heckeEulerFactor weightFourCMDualityThree.pair.pUnit 0 27 3 = 28 / 27 := by
    simp only [heckeEulerFactor, weightFourCMDualityThree, modularSymplecticPair]
    norm_num
  rw [(syntomicRegulatorPairing_critical_and_hecke weightFourCMRealizationThree (by decide)
    le_rfl (Units.mk0 (28 / 27) (by norm_num)) he3.symm _ _).1,
    evalTwist_colemanLogDSeries (by decide : 1 ≤ 3),
    (coatesWilesHom_three_circularColemanUnit c).1, zero_smul, map_zero, map_zero,
    LinearMap.zero_apply]

/-- **Sharpness #2b (Characteristic-`p` Factorial, Kuga–Sato Order, & Smoothing Obstructions)**. -/
theorem sharpness_positive_characteristic_and_smoothing_obstructions
    (p : ℕ) [Fact p.Prime] {j : ℕ} (hj : p + 1 ≤ j) (M m : ℕ) :
    ((j - 1).factorial : ZMod p) = 0 ∧
      (∀ G : (ZMod p)⟦X⟧, PowerSeries.constantCoeff ((PowerSeries.derivative)^[j - 1] G) = 0) ∧
      ¬ IsUnit ((Fintype.card (SchollKugaGroup 3 2) : ℕ) : ZMod 3) ∧
      ¬ IsCompl (plusSubspace (ZMod 2) M m) (minusSubspace (ZMod 2) M m) ∧
      ¬ IsUnit (circularColemanSeries (ZMod 11) 11) := by
  have hfac := factorial_obstruction_zmod p hj
  exact ⟨hfac.1, hfac.2.2, not_isUnit_card_weight5Level2_zmod_three,
    not_isCompl_plusSubspace_minusSubspace_zmod_two M m,
    not_isUnit_circularColemanSeries_eleven_zmod11.2⟩

end SharpnessAndObstructions

end NumberTheory.Iwasawa.SyntomicExplicitReciprocity
