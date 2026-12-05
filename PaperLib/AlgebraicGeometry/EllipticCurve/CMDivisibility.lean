/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.EllipticCurve.CMFiltration
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.NegOne.Ramification

import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Evaluation

/-!
# Streng's CM Module Filtration, Valuation Lemma, and Local Divisibility

For an integral Weierstrass curve `W : WeierstrassCurve 𝒪[K]` over a characteristic-zero
nonarchimedean local field `K` whose generic fiber `W.baseChange K` is elliptic, this module
establishes the module-theoretic, valuation-theoretic, and ideal-divisibility properties of
Streng's filtration `E_n(K) = W.localFieldFiltration n`:

1. **Streng's CM module filtration and graded isomorphism**:
   - The endomorphisms with integral formal series form a subring `W.integralEndSubring` of
     `Hom (W.baseChange K).toAffine (W.baseChange K).toAffine` containing `ℤ` and every quadratic
     CM endomorphism (`mem_integralEndSubring_of_quadratic_le_zero`).
   - For every `n ≥ 1`, `W.localFieldFiltration n` is closed under `φ.pointMap` for any `φ` with
     `W.HasIntegralFormalSeries φ`, hence forms a submodule over `W.integralEndSubring` (and over
     any ring `R` acting via `R →+* W.integralEndSubring`).
   - Under `W.localFieldFiltrationGradedEquiv π hπ hn : E_n(K) / E_{n+1}(K) ≃+ 𝓀[K]`, the induced
     action of `φ` is multiplication by `residue 𝒪[K] (coeff 1 (W.integralFormalSeries hφ))`,
     packaged as a `W.integralEndSubring`-linear isomorphism `localFieldFiltrationGradedLinearEquiv`
     (and `R`-linear isomorphism for any integral ring action).
   - At `n = 0`, `E_0(K)` is `⊤` under good reduction (`localFieldFiltration_zero_eq_top`) and
     forms an `R`-submodule whenever `R` preserves nonsingular reduction.
2. **Local CM Valuation Lemma**:
   - Unconditional bound on `E_1(K)`:
     `min (W.filtrationVal P + addVal 𝒪[K] c₁) (2 * W.filtrationVal P) ≤ W.filtrationVal (φ P)`.
   - Equality for unit differential scale (`IsUnit c₁`, equivalently
     `valuation K (homDifferentialScale φ) = 1`):
     `W.filtrationVal (φ.pointMap P) = W.filtrationVal P`.
   - Strict jump `W.filtrationVal P + 1 ≤ W.filtrationVal (φ.pointMap P)` whenever `c₁ ∈ 𝓂[K]`.
   - Additive lower bound `W.filtrationVal P + addVal 𝒪[K] c₁ ≤ W.filtrationVal (φ.pointMap P)`
     whenever `addVal 𝒪[K] c₁ ≤ W.filtrationVal P` (in particular whenever `addVal 𝒪[K] c₁ ≤ 1`),
     with **exact equality** `W.filtrationVal (φ.pointMap P) = W.filtrationVal P + addVal 𝒪[K] c₁`
     whenever `addVal 𝒪[K] c₁ < W.filtrationVal P`.
3. **Local Weak and Strong Divisibility**:
   - Monotonicity `W.filtrationVal P ≤ W.filtrationVal (φ.pointMap P)` for all `P ∈ W(K)`.
   - Weak divisibility `W.filtrationVal ((ι α).pointMap P) ≤ W.filtrationVal ((ι β).pointMap P)`
     whenever `α ∣ β`, and principal-ideal valuation `idealFiltrationVal_span_singleton`.
   - Strong divisibility `W.idealFiltrationVal ι (I ⊔ J) P = min (W.idealFiltrationVal ι I P)
     (W.idealFiltrationVal ι J P)` for arbitrary ideals `I, J` of `R`.
4. **Concrete `[Nontrivial]` non-vacuity witnesses**:
   - Explicit Gaussian-integer CM action on `y² = x³ - x` over `ℚ₂(i)` exhibiting integral formal
     series for all `z ∈ ℤ[i]`, valuation preservation under `[i]`, and strict valuation jump
     `2 → 3` under the ramified endomorphism `[1 + i]`.

## Main declarations

* `WeierstrassCurve.integralEndSubring`, `WeierstrassCurve.integralEndScaleHom`,
  `WeierstrassCurve.integralEndResidueHom`.
* `WeierstrassCurve.mem_localFieldFiltration_pointMap_of_hasIntegralFormalSeries`,
  `WeierstrassCurve.localFieldFiltrationGradedEquiv_pointMap`,
  `WeierstrassCurve.localFieldFiltrationSubmodule`,
  `WeierstrassCurve.localFieldFiltrationGradedLinearEquiv`,
  `WeierstrassCurve.localFieldFiltrationZeroSubmoduleOfGoodReduction`.
* `WeierstrassCurve.filtrationVal_pointMap_eq_of_isUnit`,
  `WeierstrassCurve.filtrationVal_pointMap_eq_of_valuation_eq_one`,
  `WeierstrassCurve.filtrationVal_add_addVal_le_of_addVal_le`,
  `WeierstrassCurve.filtrationVal_pointMap_eq_add_addVal_of_addVal_lt`.
* `WeierstrassCurve.filtrationVal_pointMap_le_of_dvd`,
  `WeierstrassCurve.idealFiltrationVal`, `WeierstrassCurve.idealFiltrationVal_span_singleton`,
  `WeierstrassCurve.idealFiltrationVal_sup`.
* `WeierstrassCurve.CMDivisibilityWitness.filtrationVal_oneAddI_pointMap_witnessPoint`.
-/

public section

noncomputable section

open Polynomial PowerSeries IsLocalRing ValuativeRel TauCeti TauCeti.Isogeny
open scoped PowerSeries

namespace WeierstrassCurve

/-! ### Part 1: Power-series Taylor congruence and Streng's CM module filtration -/

/-- Any power series `f ∈ R⟦X⟧` with zero constant term decomposes as
`C (coeff 1 f) * X + X ^ 2 * h`. -/
private theorem exists_eq_C_coeff_one_mul_X_add_X_sq_mul {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) :
    ∃ h : R⟦X⟧, f = PowerSeries.C (PowerSeries.coeff 1 f) * PowerSeries.X +
      PowerSeries.X ^ 2 * h := by
  have hg0 : PowerSeries.constantCoeff (f - PowerSeries.C (PowerSeries.coeff 1 f) * PowerSeries.X) =
      0 := by simp [hf0]
  obtain ⟨g₁, hg₁⟩ := PowerSeries.X_dvd_iff.mpr hg0
  have hg₁0 : PowerSeries.constantCoeff g₁ = 0 := by
    have h1 := congrArg (PowerSeries.coeff 1) hg₁
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one, sub_self,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff] at h1
    exact h1.symm
  obtain ⟨h, rfl⟩ := PowerSeries.X_dvd_iff.mpr hg₁0
  exact ⟨h, eq_add_of_sub_eq' (hg₁.trans (by ring))⟩

/-- Scoped `Module` structure on `E.Point` over its endomorphism ring `Hom E E` via
`φ • P = φ.pointMap P`. -/
@[instance_reducible]
def _root_.TauCeti.Isogeny.Hom.pointModule {F : Type*} [Field F] [DecidableEq F]
    (E : Affine F) [E.IsElliptic] : Module (Hom E E) E.Point where
  smul φ P := φ.pointMap P
  one_smul P := by
    change (1 : Hom E E).pointMap P = P
    rw [Hom.one_def, Hom.id_pointMap]
  mul_smul φ ψ P := by
    change (φ * ψ).pointMap P = φ.pointMap (ψ.pointMap P)
    rw [Hom.mul_def, Hom.comp_pointMap]
  smul_zero φ := Hom.pointMap_zero φ
  smul_add φ P Q := Hom.pointMap_add φ P Q
  add_smul φ ψ P := Hom.add_pointMap φ ψ P
  zero_smul P := Hom.zero_pointMap P

/-- **Endomorphism ring action on `E.Point` as a ring homomorphism into `AddMonoid.End E.Point`.**
-/
def _root_.TauCeti.Isogeny.Hom.pointMapEndRingHom {F : Type*} [Field F] [DecidableEq F]
    (E : Affine F) [E.IsElliptic] : Hom E E →+* AddMonoid.End E.Point :=
  let _ := Hom.pointModule E
  Module.toAddMonoidEnd (Hom E E) E.Point

@[simp]
theorem _root_.TauCeti.Isogeny.Hom.pointMapEndRingHom_apply {F : Type*} [Field F] [DecidableEq F]
    (E : Affine F) [E.IsElliptic] (φ : Hom E E) (P : E.Point) :
    Hom.pointMapEndRingHom E φ P = φ.pointMap P := by
  change φ.pointMap P = _
  rfl

section PowerSeriesLocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Right topological-group uniform space on `K` for local power-series evaluation. -/
local instance instUniformSpacePowerSeries : UniformSpace K :=
  IsTopologicalAddGroup.rightUniformSpace K

local instance instIsUniformAddGroupPowerSeries : IsUniformAddGroup K :=
  isUniformAddGroup_of_addCommGroup

/-- Right topological-group uniform space on `𝒪[K]` for local power-series evaluation. -/
local instance instUniformSpaceValRingPowerSeries : UniformSpace 𝒪[K] :=
  IsTopologicalAddGroup.rightUniformSpace 𝒪[K]

local instance instIsUniformAddGroupValRingPowerSeries : IsUniformAddGroup 𝒪[K] :=
  isUniformAddGroup_of_addCommGroup

local instance instIsLinearTopologyValRingPowerSeries : IsLinearTopology 𝒪[K] 𝒪[K] :=
  (TauCeti.isAdic_maximalIdeal K).isLinearTopology

local instance instFactIsAdicMaximalIdealPowerSeries : Fact (IsAdic 𝓂[K]) :=
  ⟨TauCeti.isAdic_maximalIdeal K⟩

/-- Evaluating `f ∈ 𝒪[K]⟦X⟧` (`constantCoeff f = 0`) at `t ∈ 𝓂[K]` gives `c₁ * t + t² * u` for some
`u ∈ 𝒪[K]`. -/
private theorem exists_eval₂_eq_coeff_one_mul_add_sq_mul {f : 𝒪[K]⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) {t : 𝒪[K]} (ht : t ∈ 𝓂[K]) :
    ∃ u : 𝒪[K], PowerSeries.eval₂ (RingHom.id 𝒪[K]) t f =
      PowerSeries.coeff 1 f * t + t ^ 2 * u := by
  obtain ⟨h, hfh⟩ := exists_eq_C_coeff_one_mul_X_add_X_sq_mul hf0
  have hEt : PowerSeries.HasEval t :=
    (TauCeti.isAdic_maximalIdeal K).isTopologicallyNilpotent_of_mem ht
  refine ⟨PowerSeries.aeval (R := 𝒪[K]) hEt h, ?_⟩
  have hev := congrArg (PowerSeries.aeval (R := 𝒪[K]) hEt) hfh
  rw [map_add, map_mul, map_mul, map_pow, PowerSeries.aeval_C, PowerSeries.aeval_X] at hev
  simpa only [PowerSeries.coe_aeval, Algebra.algebraMap_self, RingHom.id_apply] using hev

/-- For `t ∈ 𝓂[K] ^ n` (`n ≥ 1`) and `constantCoeff f = 0`,
`eval₂ id t f - coeff 1 f * t ∈ 𝓂[K] ^ (n + 1)`. -/
private theorem eval₂_sub_coeff_one_mul_mem_pow {f : 𝒪[K]⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) {n : ℕ} (hn : n ≠ 0) {t : 𝒪[K]}
    (ht : t ∈ 𝓂[K] ^ n) :
    PowerSeries.eval₂ (RingHom.id 𝒪[K]) t f - PowerSeries.coeff 1 f * t ∈ 𝓂[K] ^ (n + 1) := by
  obtain ⟨u, hu⟩ := exists_eval₂_eq_coeff_one_mul_add_sq_mul hf0 (Ideal.pow_le_self hn ht)
  rw [hu, add_sub_cancel_left, sq]
  have h2n : n + 1 ≤ n + n := by omega
  exact Ideal.pow_le_pow_right h2n
    (Ideal.mul_mem_right u _ (pow_add 𝓂[K] n n ▸ Ideal.mul_mem_mul ht ht))

/-- **Good reduction (`n = 0`).** If the integral model of `W.baseChange K` over `𝒪[K]` is elliptic,
then `W.localFieldFiltration 0 = ⊤`. -/
theorem localFieldFiltration_zero_eq_top_of_goodReduction [DecidableEq K]
    (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic]
    [(integralModel (valuation K).valuationSubring (W.baseChange K)).IsElliptic] :
    W.localFieldFiltration (K := K) 0 = ⊤ := by
  rw [W.localFieldFiltration_zero]
  exact Affine.nonsingularReduction_eq_top (valuation K)

/-- At good reduction, `E_0(K)` is closed under **every** endomorphism `φ` of `W.baseChange K`. -/
theorem mem_localFieldFiltration_zero_pointMap_of_goodReduction [DecidableEq K]
    (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic]
    [(integralModel (valuation K).valuationSubring (W.baseChange K)).IsElliptic]
    (φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    {P : (W.baseChange K).toAffine.Point} (hP : P ∈ W.localFieldFiltration 0) :
    φ.pointMap P ∈ W.localFieldFiltration 0 := by
  have htop := W.localFieldFiltration_zero_eq_top_of_goodReduction
  rw [htop] at hP ⊢
  exact hP

end PowerSeriesLocalField

section IntegralEndSubring

variable {K : Type*} [Field K] [ValuativeRel K] [CharZero K]

/-- **The subring of endomorphisms of `W.baseChange K` with integral formal series in `𝒪[K]⟦X⟧`.**
-/
def integralEndSubring (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic] :
    Subring (Hom (W.baseChange K).toAffine (W.baseChange K).toAffine) where
  carrier := {φ | W.HasIntegralFormalSeries φ}
  mul_mem' hφ hψ := hasIntegralFormalSeries_mul hφ hψ
  one_mem' := hasIntegralFormalSeries_one W
  add_mem' hφ hψ := hasIntegralFormalSeries_add hφ hψ
  zero_mem' := hasIntegralFormalSeries_zero W
  neg_mem' hφ := hasIntegralFormalSeries_neg hφ

@[simp]
theorem mem_integralEndSubring_iff {W : WeierstrassCurve 𝒪[K]} [(W.baseChange K).IsElliptic]
    {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine} :
    φ ∈ W.integralEndSubring ↔ W.HasIntegralFormalSeries φ :=
  Iff.rfl

/-- Every element of `W.integralEndSubring` has an integral formal series over `𝒪[K]`. -/
theorem hasIntegralFormalSeries_of_mem {W : WeierstrassCurve 𝒪[K]} [(W.baseChange K).IsElliptic]
    (φ : W.integralEndSubring) : W.HasIntegralFormalSeries φ.1 :=
  φ.2

/-- **Integral differential-scale ring homomorphism** `W.integralEndSubring →+* 𝒪[K]`, sending
`φ` to `coeff 1 (W.integralFormalSeries φ.hasIntegralFormalSeries_of_mem)`. -/
def integralEndScaleHom (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic] :
    W.integralEndSubring →+* 𝒪[K] where
  toFun φ := PowerSeries.coeff 1 (W.integralFormalSeries (W.hasIntegralFormalSeries_of_mem φ))
  map_one' := Subtype.ext <| by
    rw [W.coe_coeff_one_integralFormalSeries, Subring.coe_one, homDifferentialScale_one,
      OneMemClass.coe_one]
  map_mul' φ ψ := Subtype.ext <| by
    rw [W.coe_coeff_one_integralFormalSeries, Subring.coe_mul, Subring.coe_mul,
      W.coe_coeff_one_integralFormalSeries, W.coe_coeff_one_integralFormalSeries,
      homDifferentialScale_mul]
  map_zero' := Subtype.ext <| by
    rw [W.coe_coeff_one_integralFormalSeries, ZeroMemClass.coe_zero, homDifferentialScale_zero,
      ZeroMemClass.coe_zero]
  map_add' φ ψ := Subtype.ext <| by
    rw [W.coe_coeff_one_integralFormalSeries, Subring.coe_add, Subring.coe_add,
      W.coe_coeff_one_integralFormalSeries, W.coe_coeff_one_integralFormalSeries,
      homDifferentialScale_add]

@[simp]
theorem integralEndScaleHom_apply {W : WeierstrassCurve 𝒪[K]} [(W.baseChange K).IsElliptic]
    (φ : W.integralEndSubring) :
    W.integralEndScaleHom φ =
      PowerSeries.coeff 1 (W.integralFormalSeries (W.hasIntegralFormalSeries_of_mem φ)) := by
  change PowerSeries.coeff 1 (W.integralFormalSeries (W.hasIntegralFormalSeries_of_mem φ)) = _
  rfl

theorem coe_integralEndScaleHom {W : WeierstrassCurve 𝒪[K]} [(W.baseChange K).IsElliptic]
    (φ : W.integralEndSubring) :
    (W.integralEndScaleHom φ : K) = homDifferentialScale φ.1 :=
  W.coe_coeff_one_integralFormalSeries (W.hasIntegralFormalSeries_of_mem φ)

/-- **Residue differential-scale ring homomorphism** `W.integralEndSubring →+* 𝓀[K]`, sending
`φ` to the residue class of `coeff 1 (W.integralFormalSeries ...)` modulo `𝓂[K]`. -/
def integralEndResidueHom (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic] :
    W.integralEndSubring →+* 𝓀[K] :=
  (residue 𝒪[K]).comp W.integralEndScaleHom

@[simp]
theorem integralEndResidueHom_apply {W : WeierstrassCurve 𝒪[K]} [(W.baseChange K).IsElliptic]
    (φ : W.integralEndSubring) :
    W.integralEndResidueHom φ =
      residue 𝒪[K]
        (PowerSeries.coeff 1 (W.integralFormalSeries (W.hasIntegralFormalSeries_of_mem φ))) := by
  change residue 𝒪[K] (W.integralEndScaleHom φ) = _
  rw [W.integralEndScaleHom_apply]

/-- `IsUnit (coeff 1 (integralFormalSeries hφ))` iff `valuation K (homDifferentialScale φ) = 1`. -/
theorem isUnit_coeff_one_integralFormalSeries_iff (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) :
    IsUnit (PowerSeries.coeff 1 (W.integralFormalSeries hφ)) ↔
      valuation K (homDifferentialScale φ) = 1 := by
  rw [(Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one]
  change valuation K ((PowerSeries.coeff 1 (W.integralFormalSeries hφ) : 𝒪[K]) : K) = 1 ↔ _
  rw [W.coe_coeff_one_integralFormalSeries hφ]

/-- Scoped `Module` structure on `𝓀[K]` over `W.integralEndSubring` via
`φ • x = W.integralEndResidueHom φ * x`. -/
@[instance_reducible]
def integralEndResidueModule (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic] :
    Module W.integralEndSubring 𝓀[K] :=
  Module.compHom 𝓀[K] W.integralEndResidueHom

attribute [local instance] integralEndResidueModule

@[simp]
theorem integralEndSubring_smul_residue_def (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] (φ : W.integralEndSubring) (x : 𝓀[K]) :
    φ • x = W.integralEndResidueHom φ * x := by
  change W.integralEndResidueHom φ • x = W.integralEndResidueHom φ * x
  exact smul_eq_mul _ _

end IntegralEndSubring

section StrengModuleFiltration

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]

/-- Right topological-group uniform space on `K` in `StrengModuleFiltration`. -/
local instance instUniformSpaceStreng : UniformSpace K :=
  IsTopologicalAddGroup.rightUniformSpace K

local instance instIsUniformAddGroupStreng : IsUniformAddGroup K :=
  isUniformAddGroup_of_addCommGroup

/-- Right topological-group uniform space on `𝒪[K]` in `StrengModuleFiltration`. -/
local instance instUniformSpaceValRingStreng : UniformSpace 𝒪[K] :=
  IsTopologicalAddGroup.rightUniformSpace 𝒪[K]

local instance instIsUniformAddGroupValRingStreng : IsUniformAddGroup 𝒪[K] :=
  isUniformAddGroup_of_addCommGroup

local instance instIsLinearTopologyValRingStreng : IsLinearTopology 𝒪[K] 𝒪[K] :=
  (TauCeti.isAdic_maximalIdeal K).isLinearTopology

local instance instFactIsAdicMaximalIdealStreng : Fact (IsAdic 𝓂[K]) :=
  ⟨TauCeti.isAdic_maximalIdeal K⟩

/-- Every quadratic CM endomorphism (`φ² - b φ + c = 0` with `b² - 4 c ≤ 0`) belongs to
`W.integralEndSubring`. -/
theorem mem_integralEndSubring_of_quadratic_le_zero {W : WeierstrassCurve 𝒪[K]}
    [(W.baseChange K).IsElliptic] {b c : ℤ} (hdisc : b ^ 2 - 4 * c ≤ 0)
    (φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    (hφ : φ ^ 2 - b • φ + c • 1 = 0) : φ ∈ W.integralEndSubring :=
  hasIntegralFormalSeries_of_quadratic_le_zero hdisc φ hφ

section WithDecidableEq

variable [DecidableEq K] (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic]

/-- **Streng's filtration invariance (`n ≥ 1`).** Every endomorphism `φ` with an integral formal
series maps `W.localFieldFiltration n` into itself. -/
theorem mem_localFieldFiltration_pointMap_of_hasIntegralFormalSeries
    {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) {n : ℕ} (hn : n ≠ 0)
    {P : (W.baseChange K).toAffine.Point} (hP : P ∈ W.localFieldFiltration n) :
    φ.pointMap P ∈ W.localFieldFiltration n := by
  obtain ⟨t, ht, rfl⟩ := (W.mem_localFieldFiltration_pos_iff hn).mp hP
  have htm : t ∈ 𝓂[K] := Ideal.pow_le_self hn ht
  rw [W.pointMap_formalPointLocalField_eq φ hφ htm]
  refine (W.mem_localFieldFiltration_pos_iff hn).mpr ⟨_, ?_, rfl⟩
  have hEt : PowerSeries.HasEval t :=
    (TauCeti.isAdic_maximalIdeal K).isTopologicallyNilpotent_of_mem htm
  simpa only [PowerSeries.coe_aeval, Algebra.algebraMap_self] using
    PowerSeries.aeval_mem_of_constantCoeff_eq_zero hEt (W.constantCoeff_integralFormalSeries hφ) ht

/-- Formal-parameter formula for `φ.pointMap P` (`P ∈ E_1(K)`): the formal parameter of `φ(P)` is
`eval₂ id (formalParamLocalField P) (integralFormalSeries hφ)`. -/
theorem formalParamLocalField_pointMap_eq
    {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) {P : (W.baseChange K).toAffine.Point}
    (hP : P ∈ W.localFieldFiltration 1) :
    W.formalParamLocalField (φ.pointMap P)
      (W.mem_localFieldFiltration_pointMap_of_hasIntegralFormalSeries hφ one_ne_zero hP) =
      PowerSeries.eval₂ (RingHom.id 𝒪[K]) (W.formalParamLocalField P hP)
        (W.integralFormalSeries hφ) := by
  have heq := W.pointMap_formalPointLocalField_eq φ hφ (W.formalParamLocalField_mem P hP)
  rw [W.formalPointLocalField_formalParamLocalField P hP] at heq
  exact W.formalPointLocalField_injective (W.formalParamLocalField_mem _ _) _
    ((W.formalPointLocalField_formalParamLocalField _ _).trans heq)

omit [CharZero K] in
private theorem sub_mem_localFieldFiltration_succ_of_formalParam_sub_mem
    {n : ℕ} (hn : n ≠ 0) {A B : W.localFieldFiltration n}
    (hcong : W.formalParamLocalField A.1
        (W.localFieldFiltration_antitone (Nat.one_le_iff_ne_zero.mpr hn) A.2) -
      W.formalParamLocalField B.1
        (W.localFieldFiltration_antitone (Nat.one_le_iff_ne_zero.mpr hn) B.2) ∈
      𝓂[K] ^ (n + 1)) :
    (A - B).1 ∈ W.localFieldFiltration (n + 1) := by
  have hle1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  let D : W.localFieldFiltration n := A - B
  have hA1 : A.1 ∈ W.localFieldFiltration 1 := W.localFieldFiltration_antitone hle1 A.2
  have hB1 : B.1 ∈ W.localFieldFiltration 1 := W.localFieldFiltration_antitone hle1 B.2
  have hD1 : D.1 ∈ W.localFieldFiltration 1 := W.localFieldFiltration_antitone hle1 D.2
  let tA := W.formalParamLocalField A.1 hA1
  let tB := W.formalParamLocalField B.1 hB1
  let tD := W.formalParamLocalField D.1 hD1
  have htB_n : tB ∈ 𝓂[K] ^ n :=
    (W.mem_localFieldFiltration_pos_iff_formalParamLocalField_mem hn hB1).mp B.2
  have htD_n : tD ∈ 𝓂[K] ^ n :=
    (W.mem_localFieldFiltration_pos_iff_formalParamLocalField_mem hn hD1).mp D.2
  have hA_eq : tA = W.formalAddEval tD tB := by
    have hadd := W.formalPointLocalField_add (W.formalParamLocalField_mem D.1 hD1)
      (W.formalParamLocalField_mem B.1 hB1)
    rw [W.formalPointLocalField_formalParamLocalField D.1 hD1,
      W.formalPointLocalField_formalParamLocalField B.1 hB1] at hadd
    have hDB : D.1 + B.1 = A.1 := sub_add_cancel A.1 B.1
    rw [hDB] at hadd
    exact W.formalPointLocalField_injective (W.formalParamLocalField_mem A.1 hA1) _
      ((W.formalPointLocalField_formalParamLocalField A.1 hA1).trans hadd.symm)
  have hadd_cong : W.formalAddEval tD tB - (tD + tB) ∈ 𝓂[K] ^ (n + 1) :=
    Ideal.pow_le_pow_right (by omega)
      (W.formalAddEval_sub_add_mem (TauCeti.isAdic_maximalIdeal K) htD_n htB_n)
  rw [← hA_eq] at hadd_cong
  have hdiff := Ideal.sub_mem _ (show tA - tB ∈ 𝓂[K] ^ (n + 1) from hcong) hadd_cong
  rw [show (tA - tB) - (tA - (tD + tB)) = tD by ring] at hdiff
  exact (W.mem_localFieldFiltration_pos_iff_formalParamLocalField_mem (Nat.succ_ne_zero n) hD1).mpr
    hdiff

/-- **Streng's graded equivariance (`n ≥ 1`).** Under `W.localFieldFiltrationGradedEquiv π hπ hn`,
`φ.pointMap` acts on `E_n(K) / E_{n+1}(K)` as multiplication by
`residue 𝒪[K] (coeff 1 (W.integralFormalSeries hφ))`. -/
theorem localFieldFiltrationGradedEquiv_pointMap (π : 𝒪[K]) (hπ : Irreducible π)
    {n : ℕ} (hn : n ≠ 0) {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) (P : W.localFieldFiltration n) :
    W.localFieldFiltrationGradedEquiv π hπ hn
      (QuotientAddGroup.mk ⟨φ.pointMap P.1,
        W.mem_localFieldFiltration_pointMap_of_hasIntegralFormalSeries hφ hn P.2⟩) =
      residue 𝒪[K] (PowerSeries.coeff 1 (W.integralFormalSeries hφ)) *
        W.localFieldFiltrationGradedEquiv π hπ hn (QuotientAddGroup.mk P) := by
  set r : 𝓀[K] := W.localFieldFiltrationGradedEquiv π hπ hn (QuotientAddGroup.mk P)
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective r
  have hπm : π ∈ 𝓂[K] := (mem_maximalIdeal π).2 hπ.not_isUnit
  let Q : W.localFieldFiltration n :=
    ⟨W.formalPointLocalField (Ideal.pow_le_self hn (Ideal.mul_pow_mem_pow hπm n x)),
      (W.mem_localFieldFiltration_pos_iff hn).mpr ⟨x * π ^ n, Ideal.mul_pow_mem_pow hπm n x, rfl⟩⟩
  have hPQ_sub : (P - Q).1 ∈ W.localFieldFiltration (n + 1) := by
    have hQ_eq : QuotientAddGroup.mk P =
        (QuotientAddGroup.mk Q :
          W.localFieldFiltration n ⧸
            (W.localFieldFiltration (n + 1)).addSubgroupOf (W.localFieldFiltration n)) := by
      apply (W.localFieldFiltrationGradedEquiv π hπ hn).injective
      rw [W.localFieldFiltrationGradedEquiv_mk_mul_pow π hπ hn x]
      exact hx.symm
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at hQ_eq
    exact hQ_eq
  let φP : W.localFieldFiltration n :=
    ⟨φ.pointMap P.1, W.mem_localFieldFiltration_pointMap_of_hasIntegralFormalSeries hφ hn P.2⟩
  let φQ : W.localFieldFiltration n :=
    ⟨φ.pointMap Q.1, W.mem_localFieldFiltration_pointMap_of_hasIntegralFormalSeries hφ hn Q.2⟩
  have hφ_quot : (QuotientAddGroup.mk φP :
      W.localFieldFiltration n ⧸
        (W.localFieldFiltration (n + 1)).addSubgroupOf (W.localFieldFiltration n)) =
      QuotientAddGroup.mk φQ := by
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf]
    have hcoe : (φP - φQ).1 = φ.pointMap (P - Q).1 := by
      change φ.pointMap P.1 - φ.pointMap Q.1 = φ.pointMap (P.1 - Q.1)
      rw [Hom.pointMap_sub]
    rw [hcoe]
    exact W.mem_localFieldFiltration_pointMap_of_hasIntegralFormalSeries hφ (Nat.succ_ne_zero n)
      hPQ_sub
  let c₁ := PowerSeries.coeff 1 (W.integralFormalSeries hφ)
  let Rpt : W.localFieldFiltration n :=
    ⟨W.formalPointLocalField (Ideal.pow_le_self hn (Ideal.mul_pow_mem_pow hπm n (c₁ * x))),
      (W.mem_localFieldFiltration_pos_iff hn).mpr
        ⟨(c₁ * x) * π ^ n, Ideal.mul_pow_mem_pow hπm n (c₁ * x), rfl⟩⟩
  have hφQ_Rpt : (QuotientAddGroup.mk φQ :
      W.localFieldFiltration n ⧸
        (W.localFieldFiltration (n + 1)).addSubgroupOf (W.localFieldFiltration n)) =
      QuotientAddGroup.mk Rpt := by
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf]
    refine W.sub_mem_localFieldFiltration_succ_of_formalParam_sub_mem hn ?_
    have hle1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hQ1 : Q.1 ∈ W.localFieldFiltration 1 := W.localFieldFiltration_antitone hle1 Q.2
    have hparam_φQ : W.formalParamLocalField φQ.1 (W.localFieldFiltration_antitone hle1 φQ.2) =
        PowerSeries.eval₂ (RingHom.id 𝒪[K]) (x * π ^ n) (W.integralFormalSeries hφ) := by
      rw [W.formalParamLocalField_pointMap_eq hφ hQ1]
      congr 1
      exact W.formalParamLocalField_formalPointLocalField _
    have hparam_R : W.formalParamLocalField Rpt.1 (W.localFieldFiltration_antitone hle1 Rpt.2) =
        (c₁ * x) * π ^ n :=
      W.formalParamLocalField_formalPointLocalField _
    rw [hparam_φQ, hparam_R, mul_assoc]
    exact eval₂_sub_coeff_one_mul_mem_pow (W.constantCoeff_integralFormalSeries hφ) hn
      (Ideal.mul_pow_mem_pow hπm n x)
  change W.localFieldFiltrationGradedEquiv π hπ hn (QuotientAddGroup.mk φP) = residue 𝒪[K] c₁ * r
  rw [hφ_quot, hφQ_Rpt, W.localFieldFiltrationGradedEquiv_mk_mul_pow π hπ hn (c₁ * x), map_mul, hx]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Scoped `Module` structure on `(W.baseChange K).toAffine.Point` over `W.integralEndSubring` via
`φ • P = φ.1.pointMap P`. -/
@[instance_reducible]
def integralEndPointModule : Module W.integralEndSubring (W.baseChange K).toAffine.Point :=
  Module.compHom (W.baseChange K).toAffine.Point
    ((Hom.pointMapEndRingHom (W.baseChange K).toAffine).comp W.integralEndSubring.subtype)

attribute [local instance] integralEndPointModule integralEndResidueModule

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
@[simp]
theorem integralEndSubring_smul_point_def (φ : W.integralEndSubring)
    (P : (W.baseChange K).toAffine.Point) : φ • P = φ.1.pointMap P := by
  change Hom.pointMapEndRingHom (W.baseChange K).toAffine φ.1 P = φ.1.pointMap P
  exact Hom.pointMapEndRingHom_apply _ φ.1 P

/-- **Streng's CM filtration submodule (`n ≥ 1`).** For every `n ≠ 0`, `W.localFieldFiltration n` is
a `W.integralEndSubring`-submodule of `(W.baseChange K).toAffine.Point`. -/
def localFieldFiltrationSubmodule {n : ℕ} (hn : n ≠ 0) :
    Submodule W.integralEndSubring (W.baseChange K).toAffine.Point where
  __ := W.localFieldFiltration n
  smul_mem' φ Q hQ := by
    change (φ • Q) ∈ W.localFieldFiltration n
    rw [W.integralEndSubring_smul_point_def]
    exact W.mem_localFieldFiltration_pointMap_of_hasIntegralFormalSeries
      (W.hasIntegralFormalSeries_of_mem φ) hn hQ

@[simp]
theorem mem_localFieldFiltrationSubmodule_iff {n : ℕ} (hn : n ≠ 0)
    {P : (W.baseChange K).toAffine.Point} :
    P ∈ W.localFieldFiltrationSubmodule hn ↔ P ∈ W.localFieldFiltration n :=
  Iff.rfl

/-- **Streng's graded `W.integralEndSubring`-linear isomorphism**
`E_n(K) / E_{n+1}(K) ≃ₗ[W.integralEndSubring] 𝓀[K]` (`n ≥ 1`). -/
def localFieldFiltrationGradedLinearEquiv (π : 𝒪[K]) (hπ : Irreducible π) {n : ℕ} (hn : n ≠ 0) :
    (W.localFieldFiltrationSubmodule hn ⧸
      (W.localFieldFiltrationSubmodule (Nat.succ_ne_zero n)).comap
        (W.localFieldFiltrationSubmodule hn).subtype) ≃ₗ[W.integralEndSubring] 𝓀[K] :=
  { __ := W.localFieldFiltrationGradedEquiv π hπ hn
    map_smul' := fun φ x ↦ by
      obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← Submodule.Quotient.mk_smul, RingHom.id_apply, W.integralEndSubring_smul_residue_def,
        W.integralEndResidueHom_apply]
      have hsmul : φ • P =
          ⟨φ.1.pointMap P.1, W.mem_localFieldFiltration_pointMap_of_hasIntegralFormalSeries
            (W.hasIntegralFormalSeries_of_mem φ) hn P.2⟩ := by
        apply Subtype.ext
        change (φ • P.1) = φ.1.pointMap P.1
        exact W.integralEndSubring_smul_point_def φ P.1
      rw [hsmul]
      exact W.localFieldFiltrationGradedEquiv_pointMap π hπ hn
        (W.hasIntegralFormalSeries_of_mem φ) P }

/-- At good reduction, `E_0(K)` is a `W.integralEndSubring`-submodule of `W(K)` (equal to `⊤`). -/
def localFieldFiltrationZeroSubmoduleOfGoodReduction
    [(integralModel (valuation K).valuationSubring (W.baseChange K)).IsElliptic] :
    Submodule W.integralEndSubring (W.baseChange K).toAffine.Point where
  __ := W.localFieldFiltration 0
  smul_mem' φ Q hQ := by
    change (φ • Q) ∈ W.localFieldFiltration 0
    rw [W.integralEndSubring_smul_point_def]
    exact W.mem_localFieldFiltration_zero_pointMap_of_goodReduction φ.1 hQ

/-- More generally, if every element of a subring `S ≤ W.integralEndSubring` preserves nonsingular
reduction `E_0(K)`, then `E_0(K)` is an `S`-submodule of `W(K)`. -/
def localFieldFiltrationZeroSubmoduleOfMapsTo (S : Subring W.integralEndSubring)
    (hS : ∀ φ : S, ∀ {P}, P ∈ W.localFieldFiltration 0 →
      φ.1.1.pointMap P ∈ W.localFieldFiltration 0) :
    @Submodule S (W.baseChange K).toAffine.Point _ _
      (Module.compHom _ (((Hom.pointMapEndRingHom _).comp W.integralEndSubring.subtype).comp
        S.subtype)) :=
  let instMod : Module S (W.baseChange K).toAffine.Point :=
    Module.compHom _ (((Hom.pointMapEndRingHom _).comp W.integralEndSubring.subtype).comp S.subtype)
  { __ := W.localFieldFiltration 0
    smul_mem' := fun φ Q hQ ↦ by
      have heq : @SMul.smul S _ instMod.toSMul φ Q = φ.1.1.pointMap Q :=
        Hom.pointMapEndRingHom_apply _ φ.1.1 Q
      change @SMul.smul S _ instMod.toSMul φ Q ∈ W.localFieldFiltration 0
      rw [heq]; exact hS φ hQ }

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [DecidableEq K] in
/-- Any ring action `ι : R →+* Hom (W.baseChange K).toAffine (W.baseChange K).toAffine` whose image
has integral formal series restricts to a ring homomorphism `R →+* W.integralEndSubring`. -/
def integralEndOrderHom {R : Type*} [Ring R]
    (ι : R →+* Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    (hι : ∀ r : R, W.HasIntegralFormalSeries (ι r)) : R →+* W.integralEndSubring :=
  RingHom.codRestrict ι W.integralEndSubring hι

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Scoped `Module R (W.baseChange K).toAffine.Point` induced by an endomorphism ring action
`ι : R →+* Hom (W.baseChange K).toAffine (W.baseChange K).toAffine`. -/
@[instance_reducible]
def integralEndOrderPointModule {R : Type*} [Ring R]
    (ι : R →+* Hom (W.baseChange K).toAffine (W.baseChange K).toAffine) :
    Module R (W.baseChange K).toAffine.Point :=
  Module.compHom (W.baseChange K).toAffine.Point
    ((Hom.pointMapEndRingHom (W.baseChange K).toAffine).comp ι)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [DecidableEq K] in
/-- Scoped `Module R 𝓀[K]` induced by the differential-scale residue character of an integral
endomorphism ring action `ι`. -/
@[instance_reducible]
def integralEndOrderResidueModule {R : Type*} [Ring R]
    (ι : R →+* Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    (hι : ∀ r : R, W.HasIntegralFormalSeries (ι r)) : Module R 𝓀[K] :=
  Module.compHom 𝓀[K] (W.integralEndResidueHom.comp (W.integralEndOrderHom ι hι))

/-- **Streng's `R`-order submodule (`n ≥ 1`).** For any commutative semiring `R` with
`Algebra R W.integralEndSubring` (e.g., `(W.integralEndOrderHom ι hι).toAlgebra` for a CM order),
`W.localFieldFiltration n` is an `R`-submodule of `W(K)`. -/
def localFieldFiltrationOrderSubmodule (R : Type*) [CommSemiring R]
    [Algebra R W.integralEndSubring] {n : ℕ} (hn : n ≠ 0) :
    let _ : Module R (W.baseChange K).toAffine.Point :=
      Module.compHom _ (algebraMap R W.integralEndSubring)
    Submodule R (W.baseChange K).toAffine.Point :=
  let _ : Module R (W.baseChange K).toAffine.Point :=
    Module.compHom _ (algebraMap R W.integralEndSubring)
  have : IsScalarTower R W.integralEndSubring (W.baseChange K).toAffine.Point :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  (W.localFieldFiltrationSubmodule hn).restrictScalars R

/-- **Streng's graded `R`-linear isomorphism (`n ≥ 1`).** For any commutative semiring `R` with
`Algebra R W.integralEndSubring` (in particular any quadratic CM order `𝒪` via
`(W.integralEndOrderHom ι hι).toAlgebra`), `E_n(K) / E_{n+1}(K) ≃ₗ[R] 𝓀[K]`. -/
def localFieldFiltrationGradedOrderLinearEquiv (R : Type*) [CommSemiring R]
    [Algebra R W.integralEndSubring] (π : 𝒪[K]) (hπ : Irreducible π)
    {n : ℕ} (hn : n ≠ 0) :
    let _ : Module R
      (W.localFieldFiltrationSubmodule hn ⧸
        (W.localFieldFiltrationSubmodule (Nat.succ_ne_zero n)).comap
          (W.localFieldFiltrationSubmodule hn).subtype) :=
      Module.compHom _ (algebraMap R W.integralEndSubring)
    let _ : Module R 𝓀[K] := Module.compHom _ (algebraMap R W.integralEndSubring)
    (W.localFieldFiltrationSubmodule hn ⧸
      (W.localFieldFiltrationSubmodule (Nat.succ_ne_zero n)).comap
        (W.localFieldFiltrationSubmodule hn).subtype) ≃ₗ[R] 𝓀[K] :=
  let _ : Module R
    (W.localFieldFiltrationSubmodule hn ⧸
      (W.localFieldFiltrationSubmodule (Nat.succ_ne_zero n)).comap
        (W.localFieldFiltrationSubmodule hn).subtype) :=
    Module.compHom _ (algebraMap R W.integralEndSubring)
  let _ : Module R 𝓀[K] := Module.compHom _ (algebraMap R W.integralEndSubring)
  have : IsScalarTower R W.integralEndSubring
      (W.localFieldFiltrationSubmodule hn ⧸
        (W.localFieldFiltrationSubmodule (Nat.succ_ne_zero n)).comap
          (W.localFieldFiltrationSubmodule hn).subtype) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R W.integralEndSubring 𝓀[K] :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  (W.localFieldFiltrationGradedLinearEquiv π hπ hn).restrictScalars R

end WithDecidableEq

end StrengModuleFiltration

/-! ### Part 2: Local CM Valuation Lemma -/

section ValuationLemma

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K] [DecidableEq K]

/-- Right additive-group uniform structure on a local field `K`. -/
local instance instUniformSpaceLocalFieldVal : UniformSpace K :=
  IsTopologicalAddGroup.rightUniformSpace K

local instance instIsUniformAddGroupLocalFieldVal : IsUniformAddGroup K :=
  isUniformAddGroup_of_addCommGroup

/-- Right additive-group uniform structure on `𝒪[K]`. -/
local instance instUniformSpaceValuationRingVal : UniformSpace 𝒪[K] :=
  IsTopologicalAddGroup.rightUniformSpace 𝒪[K]

local instance instIsUniformAddGroupValuationRingVal : IsUniformAddGroup 𝒪[K] :=
  isUniformAddGroup_of_addCommGroup

local instance instIsLinearTopologyValuationRingVal : IsLinearTopology 𝒪[K] 𝒪[K] :=
  (TauCeti.isAdic_maximalIdeal K).isLinearTopology

local instance instFactIsAdicMaximalIdealVal : Fact (IsAdic 𝓂[K]) := ⟨TauCeti.isAdic_maximalIdeal K⟩

/-- **Unconditional Taylor lower bound for `filtrationVal (φ.pointMap P)` on `E_1(K)`**:
`min (ν(P) + addVal c₁) (2 ν(P)) ≤ ν(φ(P))`. -/
theorem min_filtrationVal_add_addVal_le_filtrationVal_pointMap (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) {P : (W.baseChange K).toAffine.Point}
    (hP : P ∈ W.localFieldFiltration 1) :
    min (W.filtrationVal P +
        IsDiscreteValuationRing.addVal 𝒪[K] (PowerSeries.coeff 1 (W.integralFormalSeries hφ)))
      (2 * W.filtrationVal P) ≤ W.filtrationVal (φ.pointMap P) := by
  have hφP : φ.pointMap P ∈ W.localFieldFiltration 1 :=
    W.mem_localFieldFiltration_pointMap_of_hasIntegralFormalSeries hφ one_ne_zero hP
  rw [W.filtrationVal_of_mem hP, W.filtrationVal_of_mem hφP,
    W.formalParamLocalField_pointMap_eq hφ hP]
  obtain ⟨u, hu⟩ := exists_eval₂_eq_coeff_one_mul_add_sq_mul
    (W.constantCoeff_integralFormalSeries hφ) (W.formalParamLocalField_mem P hP)
  rw [hu]
  refine (min_le_min ?_ ?_).trans ((IsDiscreteValuationRing.addVal 𝒪[K]).map_add _ _)
  · rw [AddValuation.map_mul, add_comm]
  · rw [AddValuation.map_mul, AddValuation.map_pow, two_mul, two_nsmul]
    exact le_self_add

/-- **Valuation Lemma — Unit Case.**
If `P ∈ E_1(K)` and `coeff 1 (W.integralFormalSeries hφ)` is a unit in `𝒪[K]`, then
`W.filtrationVal (φ.pointMap P) = W.filtrationVal P`. -/
theorem filtrationVal_pointMap_eq_of_isUnit (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) {P : (W.baseChange K).toAffine.Point}
    (hP : P ∈ W.localFieldFiltration 1)
    (hunit : IsUnit (PowerSeries.coeff 1 (W.integralFormalSeries hφ))) :
    W.filtrationVal (φ.pointMap P) = W.filtrationVal P := by
  have hφP : φ.pointMap P ∈ W.localFieldFiltration 1 :=
    W.mem_localFieldFiltration_pointMap_of_hasIntegralFormalSeries hφ one_ne_zero hP
  rw [W.filtrationVal_of_mem hP, W.filtrationVal_of_mem hφP,
    W.formalParamLocalField_pointMap_eq hφ hP]
  let t := W.formalParamLocalField P hP
  have htm : t ∈ 𝓂[K] := W.formalParamLocalField_mem P hP
  obtain ⟨u, hu⟩ := exists_eval₂_eq_coeff_one_mul_add_sq_mul
    (W.constantCoeff_integralFormalSeries hφ) htm
  have hfac : PowerSeries.coeff 1 (W.integralFormalSeries hφ) * t + t ^ 2 * u =
      t * (PowerSeries.coeff 1 (W.integralFormalSeries hφ) + t * u) := by ring
  obtain ⟨v, hv⟩ : IsUnit (PowerSeries.coeff 1 (W.integralFormalSeries hφ) + t * u) := by
    rw [← notMem_maximalIdeal]
    intro hmem
    have hc1_mem : PowerSeries.coeff 1 (W.integralFormalSeries hφ) ∈ 𝓂[K] := by
      simpa [add_sub_cancel_right] using 𝓂[K].sub_mem hmem (𝓂[K].mul_mem_right u htm)
    exact (notMem_maximalIdeal.mpr hunit) hc1_mem
  rw [hu, hfac, ← hv, AddValuation.map_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit v,
    add_zero]

/-- **Valuation Lemma — Unit Scale Form.**
If `P ∈ E_1(K)` and `valuation K (homDifferentialScale φ) = 1`, then
`W.filtrationVal (φ.pointMap P) = W.filtrationVal P`. -/
theorem filtrationVal_pointMap_eq_of_valuation_eq_one (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) {P : (W.baseChange K).toAffine.Point}
    (hP : P ∈ W.localFieldFiltration 1) (hval : valuation K (homDifferentialScale φ) = 1) :
    W.filtrationVal (φ.pointMap P) = W.filtrationVal P :=
  W.filtrationVal_pointMap_eq_of_isUnit hφ hP
    ((W.isUnit_coeff_one_integralFormalSeries_iff hφ).mpr hval)

/-- **Strict filtration jump for non-unit differential scale**: if `P ∈ E_1(K)` and
`coeff 1 (W.integralFormalSeries hφ) ∈ 𝓂[K]`, then
`W.filtrationVal P + 1 ≤ W.filtrationVal (φ.pointMap P)`. -/
theorem filtrationVal_add_one_le_of_mem_maximalIdeal (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) {P : (W.baseChange K).toAffine.Point}
    (hP : P ∈ W.localFieldFiltration 1)
    (hm : PowerSeries.coeff 1 (W.integralFormalSeries hφ) ∈ 𝓂[K]) :
    W.filtrationVal P + 1 ≤ W.filtrationVal (φ.pointMap P) := by
  have h1le_P : 1 ≤ W.filtrationVal P := W.one_le_filtrationVal_iff.mpr hP
  have h1le_c : 1 ≤ IsDiscreteValuationRing.addVal 𝒪[K]
      (PowerSeries.coeff 1 (W.integralFormalSeries hφ)) := by
    simpa using (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal (n := 1)).mp
      (by simpa using hm)
  refine (le_min (add_le_add_right h1le_c _) ?_).trans
    (W.min_filtrationVal_add_addVal_le_filtrationVal_pointMap hφ hP)
  rw [two_mul]
  exact add_le_add_right h1le_P _

/-- **Additive Valuation Lower Bound (`addVal c₁ ≤ filtrationVal P`).**
Whenever `addVal 𝒪[K] (coeff 1 f) ≤ W.filtrationVal P` (which holds automatically for all
`P ∈ E_1(K)` when `addVal 𝒪[K] (coeff 1 f) ≤ 1`),
`W.filtrationVal P + addVal 𝒪[K] (coeff 1 f) ≤ W.filtrationVal (φ.pointMap P)`. -/
theorem filtrationVal_add_addVal_le_of_addVal_le (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) {P : (W.baseChange K).toAffine.Point}
    (hP : P ∈ W.localFieldFiltration 1)
    (hle : IsDiscreteValuationRing.addVal 𝒪[K] (PowerSeries.coeff 1 (W.integralFormalSeries hφ)) ≤
      W.filtrationVal P) :
    W.filtrationVal P +
        IsDiscreteValuationRing.addVal 𝒪[K] (PowerSeries.coeff 1 (W.integralFormalSeries hφ)) ≤
      W.filtrationVal (φ.pointMap P) := by
  refine (le_min le_rfl ?_).trans (W.min_filtrationVal_add_addVal_le_filtrationVal_pointMap hφ hP)
  rw [two_mul]
  exact add_le_add_right hle _

/-- In particular, whenever `addVal 𝒪[K] (coeff 1 f) ≤ 1` (e.g. unit or uniformizer differential
scale), `W.filtrationVal P + addVal 𝒪[K] (coeff 1 f) ≤ W.filtrationVal (φ.pointMap P)` holds for
every `P ∈ E_1(K)`. -/
theorem filtrationVal_add_addVal_le_of_addVal_le_one (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) {P : (W.baseChange K).toAffine.Point}
    (hP : P ∈ W.localFieldFiltration 1)
    (hc : IsDiscreteValuationRing.addVal 𝒪[K]
      (PowerSeries.coeff 1 (W.integralFormalSeries hφ)) ≤ 1) :
    W.filtrationVal P +
        IsDiscreteValuationRing.addVal 𝒪[K] (PowerSeries.coeff 1 (W.integralFormalSeries hφ)) ≤
      W.filtrationVal (φ.pointMap P) :=
  W.filtrationVal_add_addVal_le_of_addVal_le hφ hP (hc.trans (W.one_le_filtrationVal_iff.mpr hP))

/-- **Exact Valuation Equality (`addVal c₁ < filtrationVal P`).**
Whenever `addVal 𝒪[K] (coeff 1 f) < W.filtrationVal P` on `E_1(K)`, the linear term strictly
dominates all higher-order terms of `f(t)` and
`W.filtrationVal (φ.pointMap P) = W.filtrationVal P + addVal 𝒪[K] (coeff 1 f)`. -/
theorem filtrationVal_pointMap_eq_add_addVal_of_addVal_lt (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) {P : (W.baseChange K).toAffine.Point}
    (hP : P ∈ W.localFieldFiltration 1)
    (hlt : IsDiscreteValuationRing.addVal 𝒪[K] (PowerSeries.coeff 1 (W.integralFormalSeries hφ)) <
      W.filtrationVal P) :
    W.filtrationVal (φ.pointMap P) =
      W.filtrationVal P +
        IsDiscreteValuationRing.addVal 𝒪[K] (PowerSeries.coeff 1 (W.integralFormalSeries hφ)) := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  have hφP : φ.pointMap P ∈ W.localFieldFiltration 1 :=
    W.mem_localFieldFiltration_pointMap_of_hasIntegralFormalSeries hφ one_ne_zero hP
  rw [W.filtrationVal_of_mem hP] at hlt ⊢
  rw [W.filtrationVal_of_mem hφP, W.formalParamLocalField_pointMap_eq hφ hP]
  let t := W.formalParamLocalField P hP
  let c₁ := PowerSeries.coeff 1 (W.integralFormalSeries hφ)
  have ht_top : IsDiscreteValuationRing.addVal 𝒪[K] t ≠ ⊤ := by
    rw [← W.filtrationVal_of_mem hP]
    exact W.filtrationVal_eq_top_iff.not.mpr hP0
  obtain ⟨u, hu⟩ := exists_eval₂_eq_coeff_one_mul_add_sq_mul
    (W.constantCoeff_integralFormalSeries hφ) (W.formalParamLocalField_mem P hP)
  have hstrict : IsDiscreteValuationRing.addVal 𝒪[K] (c₁ * t) <
      IsDiscreteValuationRing.addVal 𝒪[K] (t ^ 2 * u) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, two_nsmul]
    have hadd_lt : IsDiscreteValuationRing.addVal 𝒪[K] c₁ + IsDiscreteValuationRing.addVal 𝒪[K] t <
        IsDiscreteValuationRing.addVal 𝒪[K] t + IsDiscreteValuationRing.addVal 𝒪[K] t := by
      cases hvt : IsDiscreteValuationRing.addVal 𝒪[K] t with
      | top => exact (ht_top hvt).elim
      | coe m =>
        rw [hvt] at hlt
        cases hvc : IsDiscreteValuationRing.addVal 𝒪[K] c₁ with
        | top => rw [hvc] at hlt; exact absurd hlt (not_top_lt)
        | coe e =>
          rw [hvc] at hlt
          exact_mod_cast Nat.add_lt_add_right (ENat.natCast_lt_natCast.mp hlt) m
    exact hadd_lt.trans_le le_self_add
  rw [hu, AddValuation.map_add_of_distinct_val _ hstrict.ne, min_eq_left hstrict.le,
    AddValuation.map_mul, add_comm]

end ValuationLemma

/-! ### Part 3: Local Weak and Strong Divisibility -/

section IdealFiltrationValGeneral

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DecidableEq K]

/-- **Ideal filtration valuation `ν_I(P) = ⨅ α ∈ I, ν([α] P) ∈ ℕ∞`** associated to a ring action
`ι : R →+* Hom (W.baseChange K).toAffine (W.baseChange K).toAffine` and an ideal `I : Ideal R`. -/
@[expose]
def idealFiltrationVal {R : Type*} [Semiring R] (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic]
    (ι : R →+* Hom (W.baseChange K).toAffine (W.baseChange K).toAffine) (I : Ideal R)
    (P : (W.baseChange K).toAffine.Point) : ℕ∞ :=
  ⨅ α ∈ I, W.filtrationVal ((ι α).pointMap P)

theorem idealFiltrationVal_def {R : Type*} [Semiring R] (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic]
    (ι : R →+* Hom (W.baseChange K).toAffine (W.baseChange K).toAffine) (I : Ideal R)
    (P : (W.baseChange K).toAffine.Point) :
    W.idealFiltrationVal ι I P = ⨅ α ∈ I, W.filtrationVal ((ι α).pointMap P) :=
  rfl

@[simp]
theorem idealFiltrationVal_bot {R : Type*} [Semiring R] (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic]
    (ι : R →+* Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    (P : (W.baseChange K).toAffine.Point) :
    W.idealFiltrationVal ι ⊥ P = ⊤ := by
  simp [idealFiltrationVal]

@[simp]
theorem idealFiltrationVal_zero {R : Type*} [Semiring R] (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic]
    (ι : R →+* Hom (W.baseChange K).toAffine (W.baseChange K).toAffine) (I : Ideal R) :
    W.idealFiltrationVal ι I 0 = ⊤ := by
  simp [idealFiltrationVal]

/-- Larger ideals have smaller or equal `idealFiltrationVal`. -/
theorem idealFiltrationVal_antitone {R : Type*} [Semiring R] (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic]
    (ι : R →+* Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    (P : (W.baseChange K).toAffine.Point) :
    Antitone (fun I : Ideal R ↦ W.idealFiltrationVal ι I P) := fun _ _ hIJ ↦
  biInf_mono hIJ

/-- **Strong Divisibility.**
For any ideals `I, J` of `R` and any point `P ∈ W(K)`,
`W.idealFiltrationVal ι (I ⊔ J) P = min (W.idealFiltrationVal ι I P) (W.idealFiltrationVal ι J P)`.
-/
theorem idealFiltrationVal_sup {R : Type*} [Ring R] (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic]
    (ι : R →+* Hom (W.baseChange K).toAffine (W.baseChange K).toAffine) (I J : Ideal R)
    (P : (W.baseChange K).toAffine.Point) :
    W.idealFiltrationVal ι (I ⊔ J) P =
      min (W.idealFiltrationVal ι I P) (W.idealFiltrationVal ι J P) := by
  apply le_antisymm
  · exact le_min (W.idealFiltrationVal_antitone ι P le_sup_left)
      (W.idealFiltrationVal_antitone ι P le_sup_right)
  · refine le_iInf₂ fun γ hγ ↦ ?_
    obtain ⟨α, hα, β, hβ, rfl⟩ := Submodule.mem_sup.mp hγ
    rw [map_add, Hom.add_pointMap]
    exact (min_le_min (iInf₂_le α hα) (iInf₂_le β hβ)).trans
      (W.min_le_filtrationVal_add ((ι α).pointMap P) ((ι β).pointMap P))

end IdealFiltrationValGeneral

section WeakDivisibility

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K] [DecidableEq K]

/-- **Unconditional monotonicity of `filtrationVal` under integral-series endomorphisms**:
for **every** point `P ∈ W(K)` (inside or outside `E_1(K)`),
`W.filtrationVal P ≤ W.filtrationVal (φ.pointMap P)`. -/
theorem filtrationVal_le_pointMap_of_hasIntegralFormalSeries (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] {φ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hφ : W.HasIntegralFormalSeries φ) (P : (W.baseChange K).toAffine.Point) :
    W.filtrationVal P ≤ W.filtrationVal (φ.pointMap P) := by
  by_cases hP : P ∈ W.localFieldFiltration 1
  · refine le_trans ?_ (W.min_filtrationVal_add_addVal_le_filtrationVal_pointMap hφ hP)
    refine le_min le_self_add ?_
    rw [two_mul]
    exact le_self_add
  · rw [W.filtrationVal_of_notMem hP]
    exact bot_le

/-- **Weak Divisibility (factor form).** If `γ` has an integral formal series, then
`W.filtrationVal (ψ.pointMap P) ≤ W.filtrationVal ((γ * ψ).pointMap P)`. -/
theorem filtrationVal_pointMap_le_mul_left (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic] {γ ψ : Hom (W.baseChange K).toAffine (W.baseChange K).toAffine}
    (hγ : W.HasIntegralFormalSeries γ) (P : (W.baseChange K).toAffine.Point) :
    W.filtrationVal (ψ.pointMap P) ≤ W.filtrationVal ((γ * ψ).pointMap P) := by
  rw [Hom.mul_def, Hom.comp_pointMap]
  exact W.filtrationVal_le_pointMap_of_hasIntegralFormalSeries hγ (ψ.pointMap P)

/-- **Weak Divisibility (order form).**
Let `R` be a commutative ring acting on `(W.baseChange K).toAffine` via `ι : R →+* Hom _ _` such
that every `ι r` has an integral formal series. Whenever `α ∣ β` in `R`,
`W.filtrationVal ((ι α).pointMap P) ≤ W.filtrationVal ((ι β).pointMap P)`. -/
theorem filtrationVal_pointMap_le_of_dvd {R : Type*} [CommRing R] (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic]
    (ι : R →+* Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    (hι : ∀ r : R, W.HasIntegralFormalSeries (ι r)) {α β : R} (hdvd : α ∣ β)
    (P : (W.baseChange K).toAffine.Point) :
    W.filtrationVal ((ι α).pointMap P) ≤ W.filtrationVal ((ι β).pointMap P) := by
  obtain ⟨γ, rfl⟩ := hdvd
  rw [mul_comm, map_mul]
  exact W.filtrationVal_pointMap_le_mul_left (hι γ) P

/-- **Principal-ideal filtration valuation (`D_{(α)} = D_α`).** When every `ι r` has an integral
formal series, `W.idealFiltrationVal ι (Ideal.span {α}) P = W.filtrationVal ((ι α).pointMap P)`. -/
@[simp]
theorem idealFiltrationVal_span_singleton {R : Type*} [CommRing R] (W : WeierstrassCurve 𝒪[K])
    [(W.baseChange K).IsElliptic]
    (ι : R →+* Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    (hι : ∀ r : R, W.HasIntegralFormalSeries (ι r)) (α : R)
    (P : (W.baseChange K).toAffine.Point) :
    W.idealFiltrationVal ι (Ideal.span {α}) P = W.filtrationVal ((ι α).pointMap P) := by
  apply le_antisymm
  · exact iInf₂_le α (Ideal.subset_span rfl)
  · refine le_iInf₂ fun β hβ ↦ ?_
    exact W.filtrationVal_pointMap_le_of_dvd ι hι (Ideal.mem_span_singleton.mp hβ) P

end WeakDivisibility

/-! ### Part 4: Concrete `[Nontrivial]` Non-Vacuity Witnesses on `y² = x³ - x` over `ℚ₂(i)` -/

namespace CMDivisibilityWitness

/-- The integral Weierstrass model `y² = x³ - x` over `𝒪[ℚ₂(i)]`. -/
abbrev witnessCurve : WeierstrassCurve 𝒪[TauCeti.DyadicSqrtNegOne] :=
  TauCeti.CurveX3SubX.curve 𝒪[TauCeti.DyadicSqrtNegOne]

private instance instIsShortNFWitnessCurveBaseChange :
    (witnessCurve.baseChange TauCeti.DyadicSqrtNegOne).IsShortNF :=
  ⟨by simp [witnessCurve, WeierstrassCurve.baseChange],
   by simp [witnessCurve, WeierstrassCurve.baseChange],
   by simp [witnessCurve, WeierstrassCurve.baseChange]⟩

/-- The generic fiber of `witnessCurve` over `ℚ₂(i)` is an elliptic curve. -/
instance instIsEllipticWitnessCurveBaseChange :
    (witnessCurve.baseChange TauCeti.DyadicSqrtNegOne).IsElliptic := by
  have h : witnessCurve.baseChange TauCeti.DyadicSqrtNegOne =
      TauCeti.CurveX3SubX.curve TauCeti.DyadicSqrtNegOne := by
    simp [witnessCurve, WeierstrassCurve.baseChange]
  rw [h]
  infer_instance

private theorem a₆_witnessCurve_baseChange :
    (witnessCurve.baseChange TauCeti.DyadicSqrtNegOne).toAffine.a₆ = 0 := by
  simp [witnessCurve, WeierstrassCurve.baseChange]

private theorem sq_i_dyadic : (TauCeti.DyadicSqrtNegOne.i) ^ 2 = -1 := by
  simp [TauCeti.DyadicSqrtNegOne.i, QuadraticAlgebra.omega_pow_two_eq_add]

/-- The faithful `ℤ[i]`-CM action on `y² = x³ - x` over `ℚ₂(i)`. -/
def witnessCMAction :
    TauCeti.CMAction GaussianInt (witnessCurve.baseChange TauCeti.DyadicSqrtNegOne).toAffine :=
  WeierstrassCurve.gaussianIntCMAction
    (witnessCurve.baseChange TauCeti.DyadicSqrtNegOne).toAffine
    a₆_witnessCurve_baseChange
    TauCeti.DyadicSqrtNegOne.i sq_i_dyadic

/-- Every Gaussian integer `z ∈ ℤ[i]` acts on `witnessCurve` over `ℚ₂(i)` with an integral formal
power series in `𝒪[ℚ₂(i)]⟦X⟧`. -/
theorem hasIntegralFormalSeries_witnessCMAction (z : GaussianInt) :
    witnessCurve.HasIntegralFormalSeries (witnessCMAction z) := by
  have hi_int : witnessCurve.HasIntegralFormalSeries (witnessCMAction Zsqrtd.sqrtd) := by
    refine hasIntegralFormalSeries_of_quadratic_le_zero (b := 0) (c := 1) (by norm_num) _ ?_
    have hsq : Zsqrtd.sqrtd ^ 2 + (1 : GaussianInt) = 0 := by decide
    have hm := congrArg witnessCMAction hsq
    rw [map_add, map_pow, map_one, map_zero] at hm
    simpa using hm
  have hz : z = (z.re : GaussianInt) + (z.im : GaussianInt) * Zsqrtd.sqrtd := by
    ext <;> simp
  rw [hz, map_add, map_mul, map_intCast, map_intCast]
  refine hasIntegralFormalSeries_add ?_ (hasIntegralFormalSeries_mul ?_ hi_int)
  · have hre : (z.re : Hom (witnessCurve.baseChange TauCeti.DyadicSqrtNegOne).toAffine
        (witnessCurve.baseChange TauCeti.DyadicSqrtNegOne).toAffine) =
        z.re • Hom.id _ := by rw [← zsmul_one, Hom.one_def]
    rw [hre]
    exact hasIntegralFormalSeries_zsmul_id witnessCurve z.re
  · have him : (z.im : Hom (witnessCurve.baseChange TauCeti.DyadicSqrtNegOne).toAffine
        (witnessCurve.baseChange TauCeti.DyadicSqrtNegOne).toAffine) =
        z.im • Hom.id _ := by rw [← zsmul_one, Hom.one_def]
    rw [him]
    exact hasIntegralFormalSeries_zsmul_id witnessCurve z.im

private theorem homDifferentialScale_witnessCMAction (z : GaussianInt) :
    homDifferentialScale (W₁ := witnessCurve.baseChange TauCeti.DyadicSqrtNegOne)
      (W₂ := witnessCurve.baseChange TauCeti.DyadicSqrtNegOne) (witnessCMAction z) =
      (z.re : TauCeti.DyadicSqrtNegOne) + z.im * TauCeti.DyadicSqrtNegOne.i :=
  homDifferentialScale_eq_of_smul _ <|
    WeierstrassCurve.pullbackDifferential_gaussianIntCMAction_invariantDifferential
      (witnessCurve.baseChange TauCeti.DyadicSqrtNegOne).toAffine
      a₆_witnessCurve_baseChange sq_i_dyadic z

private theorem sq_mem_maximalIdeal_dyadic :
    (TauCeti.DyadicSqrtNegOne.integerOneAddI ^ 2 : 𝒪[TauCeti.DyadicSqrtNegOne]) ∈
      𝓂[TauCeti.DyadicSqrtNegOne] :=
  Ideal.pow_le_self (by decide)
    (Ideal.pow_mem_pow ((mem_maximalIdeal _).2
      TauCeti.DyadicSqrtNegOne.irreducible_integerOneAddI.not_isUnit) 2)

/-- The concrete formal point `P = formalPointLocalField ((1 + i)²)` in
`E_2(ℚ₂(i)) \ E_3(ℚ₂(i))`. -/
def witnessPoint : (witnessCurve.baseChange TauCeti.DyadicSqrtNegOne).toAffine.Point :=
  witnessCurve.formalPointLocalField sq_mem_maximalIdeal_dyadic

/-- Concrete `[Nontrivial]` instance on `(witnessCurve.baseChange ℚ₂(i)).toAffine.Point`. -/
instance instNontrivialWitnessCurvePoint :
    Nontrivial (witnessCurve.baseChange TauCeti.DyadicSqrtNegOne).toAffine.Point := by
  refine ⟨witnessPoint, 0, fun h ↦ ?_⟩
  have ht0 := (witnessCurve.formalPointLocalField_eq_zero_iff sq_mem_maximalIdeal_dyadic).mp h
  exact pow_ne_zero 2 TauCeti.DyadicSqrtNegOne.irreducible_integerOneAddI.ne_zero ht0

section WithDecidableEqWitness

variable [DecidableEq TauCeti.DyadicSqrtNegOne]

/-- Non-vacuity: `witnessPoint` has exact filtration valuation `2` (`witnessPoint ∈ E_2 \ E_3`). -/
theorem filtrationVal_witnessPoint : witnessCurve.filtrationVal witnessPoint = 2 := by
  change witnessCurve.filtrationVal
    (witnessCurve.formalPointLocalField sq_mem_maximalIdeal_dyadic) = 2
  rw [witnessCurve.filtrationVal_formalPointLocalField, AddValuation.map_pow,
    IsDiscreteValuationRing.addVal_uniformizer
      TauCeti.DyadicSqrtNegOne.irreducible_integerOneAddI]
  rfl

/-- Non-vacuity of the unit-scale Valuation Lemma: `[i]` preserves `filtrationVal = 2`. -/
theorem filtrationVal_i_pointMap_witnessPoint :
    witnessCurve.filtrationVal ((witnessCMAction Zsqrtd.sqrtd).pointMap witnessPoint) = 2 := by
  have hP1 : witnessPoint ∈ witnessCurve.localFieldFiltration 1 :=
    witnessCurve.one_le_filtrationVal_iff.mp (by rw [filtrationVal_witnessPoint]; norm_num)
  have hscale : homDifferentialScale (witnessCMAction Zsqrtd.sqrtd) =
      TauCeti.DyadicSqrtNegOne.i := by
    simpa using homDifferentialScale_witnessCMAction Zsqrtd.sqrtd
  have hval : valuation TauCeti.DyadicSqrtNegOne
      (homDifferentialScale (witnessCMAction Zsqrtd.sqrtd)) = 1 := by
    rw [hscale]
    have hsq := congrArg (valuation TauCeti.DyadicSqrtNegOne) sq_i_dyadic
    rw [map_pow, Valuation.map_neg, map_one, sq] at hsq
    have hle : valuation TauCeti.DyadicSqrtNegOne TauCeti.DyadicSqrtNegOne.i ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hgt1 : 1 < valuation TauCeti.DyadicSqrtNegOne TauCeti.DyadicSqrtNegOne.i *
          valuation TauCeti.DyadicSqrtNegOne TauCeti.DyadicSqrtNegOne.i := by
        calc (1 : ValueGroupWithZero TauCeti.DyadicSqrtNegOne) = 1 * 1 := (mul_one 1).symm
          _ < valuation TauCeti.DyadicSqrtNegOne TauCeti.DyadicSqrtNegOne.i * 1 :=
              mul_lt_mul_of_pos_right hgt zero_lt_one
          _ ≤ _ := mul_le_mul' le_rfl hgt.le
      exact hgt1.ne' hsq
    have hge : 1 ≤ valuation TauCeti.DyadicSqrtNegOne TauCeti.DyadicSqrtNegOne.i := by
      by_contra hlt
      push Not at hlt
      have hlt1 : valuation TauCeti.DyadicSqrtNegOne TauCeti.DyadicSqrtNegOne.i *
          valuation TauCeti.DyadicSqrtNegOne TauCeti.DyadicSqrtNegOne.i < 1 :=
        (mul_le_mul' hlt.le le_rfl).trans_lt (by simpa only [one_mul] using hlt)
      exact hlt1.ne hsq
    exact le_antisymm hle hge
  rw [witnessCurve.filtrationVal_pointMap_eq_of_valuation_eq_one
    (hasIntegralFormalSeries_witnessCMAction Zsqrtd.sqrtd) hP1 hval, filtrationVal_witnessPoint]

/-- Non-vacuity of the ramified Valuation Lemma: the Gaussian prime `1 + i` jumps `filtrationVal`
strictly from `2` to `3` on `witnessPoint`. -/
theorem filtrationVal_oneAddI_pointMap_witnessPoint :
    witnessCurve.filtrationVal
      ((witnessCMAction (1 + Zsqrtd.sqrtd)).pointMap witnessPoint) = 3 := by
  have hP1 : witnessPoint ∈ witnessCurve.localFieldFiltration 1 :=
    witnessCurve.one_le_filtrationVal_iff.mp (by rw [filtrationVal_witnessPoint]; norm_num)
  have hφ := hasIntegralFormalSeries_witnessCMAction (1 + Zsqrtd.sqrtd)
  have hc1_eq : PowerSeries.coeff 1 (witnessCurve.integralFormalSeries hφ) =
      TauCeti.DyadicSqrtNegOne.integerOneAddI := by
    apply Subtype.ext
    rw [witnessCurve.coe_coeff_one_integralFormalSeries hφ,
      homDifferentialScale_witnessCMAction, TauCeti.DyadicSqrtNegOne.coe_integerOneAddI]
    simp
  have haddVal : IsDiscreteValuationRing.addVal 𝒪[TauCeti.DyadicSqrtNegOne]
      (PowerSeries.coeff 1 (witnessCurve.integralFormalSeries hφ)) = 1 := by
    rw [hc1_eq]
    exact IsDiscreteValuationRing.addVal_uniformizer
      TauCeti.DyadicSqrtNegOne.irreducible_integerOneAddI
  rw [witnessCurve.filtrationVal_pointMap_eq_add_addVal_of_addVal_lt hφ hP1
    (by rw [haddVal, filtrationVal_witnessPoint]; norm_num),
    filtrationVal_witnessPoint, haddVal]
  rfl

end WithDecidableEqWitness

end CMDivisibilityWitness

end WeierstrassCurve

end
