module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MordellWeil
public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.X3SubXAddOne.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples

import PaperLib.NumberTheory.ModularityLifting.EllipticModularityCorollaries
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Sha
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.PointModTorsion.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.Curve37a1
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.X3SubXAddOne.Rank

/-!
# Birch–Swinnerton-Dyer Conjecture and the Gross–Zagier–Kolyvagin Theorem

This module builds on TauCeti's canonical formulation of the Birch–Swinnerton-Dyer conjecture
(`WeierstrassCurve.BirchSwinnertonDyer` and `TauCeti.BirchSwinnertonDyerConjecture` in
`TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement`) and the canonical proved
Gross–Zagier–Kolyvagin megatheorem `WeierstrassCurve.gross_zagier_kolyvagin` (imported from
`PaperLib.NumberTheory.ModularityLifting.EllipticModularityCorollaries`), strictly respecting
the open-conjecture boundary:

1. **Conditional consequences of full Birch–Swinnerton-Dyer (proved under standard Lean axioms)**:
   The full Birch–Swinnerton-Dyer conjecture remains open and is never declared as a `megatheorem`.
   We establish characterizations under standard Lean axioms relating finiteness of the
   Mordell–Weil group `E(K)` over
   arbitrary number fields `K` to vanishing of its `ℤ`-rank, analytic-order characterizations at
   `s = 1` for continuations `LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U`, and unmarked
   conditional consequences of `E.BirchSwinnertonDyer` and `TauCeti.BirchSwinnertonDyerConjecture`
   (infinitude of `E(ℚ)`, positivity of the real part of the leading Taylor coefficient
   `L^{(r)}(E, 1) / r!`, transport to `RationalPoints E.toAbelianVariety`, and isogeny invariance
   of the BSD rank identity).
2. **Gross–Zagier–Kolyvagin abelian-variety transfers and bundled consequences**:
   Using `WeierstrassCurve.gross_zagier_kolyvagin` (Gross–Zagier 1986; Kolyvagin 1988, 1990;
   Wiles 1995; Breuil–Conrad–Diamond–Taylor 2001), we prove (under standard Lean axioms) transfer
   theorems deriving
   finiteness of `E(ℚ)` in rank `0`, infinitude in rank `1`, transport to
   `RationalPoints E.toAbelianVariety`, and isogeny transfer of `Sha` and rank from any
   rank-and-`Sha` equality, and derive the bundled `@[megatheorem_corollary]` analytic rank `0`
   and rank `1` consequences (`gross_zagier_kolyvagin_consequences`).
3. **Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples**:
   We prove unmarked witnesses under standard Lean axioms for concrete positive-rank elliptic
   curves over `ℚ`
   (`y² = x³ - x + 1` of rank `1` and Cremona `37a1` of positive rank) and analytic-order bounds,
   together with counterexamples showing that dropping the `LSeries.IsContinuationOn` hypothesis,
   taking the identically zero function, or dropping `[E.IsElliptic]` makes the hypotheses or
   conclusions fail.

## Main declarations

* `WeierstrassCurve.finite_point_iff_finrank_eq_zero_of_numberField`,
  `WeierstrassCurve.infinite_point_iff_finrank_pos_of_numberField`,
  `WeierstrassCurve.finrank_rationalPoints_toAbelianVariety`,
  `WeierstrassCurve.finrank_point_eq_of_isogeny`,
  `WeierstrassCurve.analyticOrderAt_eq_zero_iff_apply_ne_zero`,
  `WeierstrassCurve.analyticOrderAt_eq_one_iff_apply_zero_deriv_ne_zero`, and
  `WeierstrassCurve.analyticOrderAt_le_one_iff_ne_zero_or_deriv_ne_zero`: proved in Lean with
  standard axioms, Mordell–Weil rank, isogeny, and analytic-order characterizations.
* `WeierstrassCurve.BirchSwinnertonDyer.infinite_point_iff_apply_one_eq_zero`,
  `WeierstrassCurve.BirchSwinnertonDyer.apply_one_eq_zero_iff_pos_finrank`,
  `WeierstrassCurve.BirchSwinnertonDyer.iteratedDeriv_finrank_div_factorial_re_pos`,
  `WeierstrassCurve.BirchSwinnertonDyer.analyticOrderAt_eq_finrank_toAbelianVariety`,
  `WeierstrassCurve.BirchSwinnertonDyer.analyticOrderAt_eq_finrank_of_isogeny`, and
  `TauCeti.BirchSwinnertonDyerConjecture.infinite_point_iff_apply_one_eq_zero`:
  unmarked (under standard Lean axioms) conditional consequences of full Birch–Swinnerton-Dyer
  (supplementing
  `finite_point_iff_apply_one_ne_zero` and `re_apply_one_pos_of_finrank_eq_zero` imported from
  `EllipticModularityCorollaries`).
* `WeierstrassCurve.rank_and_sha_consequences_of_analyticOrderAt_eq_finrank`,
  `WeierstrassCurve.rank_zero_and_finite_point_of_analyticOrderAt_eq_finrank`,
  `WeierstrassCurve.rank_one_and_infinite_point_of_analyticOrderAt_eq_finrank`, and
  `WeierstrassCurve.gross_zagier_kolyvagin_consequences`: proved under standard Lean axioms,
  rank/Sha transfer theorems and bundled `@[megatheorem_corollary]` consequences of
  `WeierstrassCurve.gross_zagier_kolyvagin`.
* `WeierstrassCurve.finrank_and_infinite_curveX3SubXAddOne`,
  `WeierstrassCurve.pos_finrank_and_infinite_curve37a1`,
  `WeierstrassCurve.analyticOrderAt_le_one_of_ne_zero_or_deriv_ne_zero`,
  `WeierstrassCurve.not_rank_eq_for_arbitrary_analytic_function`,
  `WeierstrassCurve.not_isContinuationOn_zero_LFunction`,
  `WeierstrassCurve.not_isElliptic_singular_cubic`, and
  `WeierstrassCurve.infinite_point_singular_cubic`: proved under standard Lean axioms, base-case
  witnesses and hypothesis-sharpness counterexamples.
-/

public section

open TauCeti.AlgebraicGeometry.AbelianVariety
open PaperLib.AlgebraicGeometry.AbelianVariety

namespace WeierstrassCurve

/-! ### Section 1 (under standard Lean axioms): Mordell–Weil rank, analytic order, and conditional
BSD -/

section RankAndAnalyticOrder

/-- For an elliptic curve `E` over an arbitrary number field `K`, the Mordell–Weil group `E(K)` is
finite if and only if its `ℤ`-rank vanishes. -/
theorem finite_point_iff_finrank_eq_zero_of_numberField {K : Type*} [Field K] [NumberField K]
    [DecidableEq K] (E : WeierstrassCurve K) [E.IsElliptic] :
    Finite E.toAffine.Point ↔ Module.finrank ℤ E.toAffine.Point = 0 := by
  have hfg : AddGroup.FG E.toAffine.Point :=
    WeierstrassCurve.Affine.fg_point_of_numberField (W := E.toAffine)
  have hfin : Module.Finite ℤ E.toAffine.Point := Module.Finite.iff_addGroup_fg.mpr hfg
  rw [Module.finrank_eq_zero_iff_isTorsion]
  refine ⟨fun hFinite ↦ ?_, fun hTor ↦ Module.finite_of_fg_torsion E.toAffine.Point hTor⟩
  intro P
  obtain ⟨n, hn, hP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite P)
  refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')⟩, ?_⟩
  change (n : ℤ) • P = 0
  rwa [natCast_zsmul]

/-- For an elliptic curve `E` over an arbitrary number field `K`, the Mordell–Weil group `E(K)` is
infinite if and only if its `ℤ`-rank is strictly positive. -/
theorem infinite_point_iff_finrank_pos_of_numberField {K : Type*} [Field K] [NumberField K]
    [DecidableEq K] (E : WeierstrassCurve K) [E.IsElliptic] :
    Infinite E.toAffine.Point ↔ 0 < Module.finrank ℤ E.toAffine.Point := by
  rw [← not_finite_iff_infinite, E.finite_point_iff_finrank_eq_zero_of_numberField,
    Nat.pos_iff_ne_zero]

/-- The `ℤ`-rank of the `K`-rational points of the abelian variety `E.toAbelianVariety` equals the
`ℤ`-rank of Mathlib's affine point group `E.toAffine.Point`. -/
theorem finrank_rationalPoints_toAbelianVariety {K : Type*} [Field K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic] :
    Module.finrank ℤ (RationalPoints E.toAbelianVariety) = Module.finrank ℤ E.toAffine.Point :=
  (toAbelianVarietyRationalPointsAddEquiv E).toIntLinearEquiv.finrank_eq

/-- Isogenous elliptic curves over a number field have the same Mordell–Weil rank. -/
theorem finrank_point_eq_of_isogeny {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {E₁ E₂ : WeierstrassCurve K} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : TauCeti.Isogeny E₁.toAffine E₂.toAffine) :
    Module.finrank ℤ E₁.toAffine.Point = Module.finrank ℤ E₂.toAffine.Point := by
  have h1 : Module.finrank ℤ (WeierstrassCurve.Affine.PointModTorsion E₁.toAffine) =
      Module.finrank ℤ E₁.toAffine.Point :=
    finrank_quotient_eq_of_le_torsion le_rfl
  have h2 : Module.finrank ℤ (WeierstrassCurve.Affine.PointModTorsion E₂.toAffine) =
      Module.finrank ℤ E₂.toAffine.Point :=
    finrank_quotient_eq_of_le_torsion le_rfl
  have hfin2 : Module.Finite ℤ E₂.toAffine.Point :=
    WeierstrassCurve.Affine.moduleFinite_point_of_numberField (W := E₂.toAffine)
  have hmod2 : Module.Finite ℤ (WeierstrassCurve.Affine.PointModTorsion E₂.toAffine) :=
    Module.Finite.quotient ℤ (Submodule.torsion ℤ E₂.toAffine.Point)
  rw [← h1, ← h2]
  exact TauCeti.Isogeny.Hom.finrank_pointModTorsion_eq
    (f := TauCeti.Isogeny.Hom.ofIsogeny φ) (TauCeti.Isogeny.Hom.ofIsogeny_ne_zero φ)

/-- A continuation `F` of the `L`-series of a Weierstrass curve `E` over a number field vanishes
to order `0` at `s = 1` if and only if `F 1 ≠ 0`. -/
theorem analyticOrderAt_eq_zero_iff_apply_ne_zero {K : Type*} [Field K] [NumberField K]
    {E : WeierstrassCurve K} {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    analyticOrderAt F 1 = 0 ↔ F 1 ≠ 0 :=
  (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero

/-- A continuation `F` of the `L`-series of a Weierstrass curve `E` over a number field vanishes
to order `1` at `s = 1` if and only if `F 1 = 0` and `deriv F 1 ≠ 0`. -/
theorem analyticOrderAt_eq_one_iff_apply_zero_deriv_ne_zero {K : Type*} [Field K] [NumberField K]
    {E : WeierstrassCurve K} {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    analyticOrderAt F 1 = 1 ↔ F 1 = 0 ∧ deriv F 1 ≠ 0 := by
  have hAn : AnalyticAt ℂ F 1 := hF.analyticOnNhd 1 h₁
  refine ⟨fun hord ↦ ?_,
    fun ⟨h0, hderiv⟩ ↦ hAn.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hderiv⟩
  have hzero : F 1 = 0 :=
    hAn.analyticOrderAt_ne_zero.mp (by rw [hord]; exact one_ne_zero)
  have hdord : analyticOrderAt (deriv F) 1 = 0 := by
    simpa using analyticOrderAt_deriv_of_pos (n := 0) hAn (by simpa using hord)
  exact ⟨hzero, hAn.deriv.analyticOrderAt_eq_zero.mp hdord⟩

/-- A continuation `F` of the `L`-series of a Weierstrass curve `E` over a number field has order
of vanishing at most `1` at `s = 1` if and only if either `F 1 ≠ 0` or `deriv F 1 ≠ 0`. -/
theorem analyticOrderAt_le_one_iff_ne_zero_or_deriv_ne_zero {K : Type*} [Field K] [NumberField K]
    {E : WeierstrassCurve K} {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    analyticOrderAt F 1 ≤ 1 ↔ F 1 ≠ 0 ∨ deriv F 1 ≠ 0 := by
  constructor
  · intro hle
    have hneTop : analyticOrderAt F 1 ≠ ⊤ := E.analyticOrderAt_ne_top_of_isContinuationOn hF h₁
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hneTop
    have hnle : n ≤ 1 := by
      have : (n : ℕ∞) ≤ (1 : ℕ) := by simpa [hn] using hle
      exact Nat.cast_le.mp this
    interval_cases n
    · exact Or.inl ((analyticOrderAt_eq_zero_iff_apply_ne_zero hF h₁).mp hn.symm)
    · exact Or.inr ((analyticOrderAt_eq_one_iff_apply_zero_deriv_ne_zero hF h₁).mp
        (by simpa using hn.symm)).2
  · intro h
    by_cases h0 : F 1 = 0
    · have hderiv : deriv F 1 ≠ 0 := h.resolve_left (not_not.mpr h0)
      rw [(analyticOrderAt_eq_one_iff_apply_zero_deriv_ne_zero hF h₁).mpr ⟨h0, hderiv⟩]
    · rw [(analyticOrderAt_eq_zero_iff_apply_ne_zero hF h₁).mpr h0]
      exact zero_le_one

end RankAndAnalyticOrder

namespace BirchSwinnertonDyer

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {F : ℂ → ℂ} {U : Set ℂ}

/-- Under the Birch–Swinnerton-Dyer conjecture for `E`, the Mordell–Weil group `E(ℚ)` is infinite
if and only if `F 1 = 0`. -/
theorem infinite_point_iff_apply_one_eq_zero (h : E.BirchSwinnertonDyer)
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    Infinite E.toAffine.Point ↔ F 1 = 0 := by
  rw [← not_finite_iff_infinite, h.finite_point_iff_apply_one_ne_zero hF h₁, not_not]

/-- Under the Birch–Swinnerton-Dyer conjecture for `E`, the `L`-function vanishes at `s = 1` if
and only if `E(ℚ)` has strictly positive rank. -/
theorem apply_one_eq_zero_iff_pos_finrank (h : E.BirchSwinnertonDyer)
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    F 1 = 0 ↔ 0 < Module.finrank ℤ E.toAffine.Point := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ← (h.apply_one_ne_zero_iff hF h₁).not, not_not]

/-- Under the Birch–Swinnerton-Dyer conjecture for `E` and finiteness of `Sha(E/ℚ)`, the leading
Taylor coefficient `F^{(r)}(1) / r!` (with `r = rank E(ℚ)`) has strictly positive real part. -/
theorem iteratedDeriv_finrank_div_factorial_re_pos (h : E.BirchSwinnertonDyer) [Finite E.sha]
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    0 < (iteratedDeriv (Module.finrank ℤ E.toAffine.Point) F 1 /
      (Module.finrank ℤ E.toAffine.Point).factorial).re := by
  rw [h.iteratedDeriv_finrank_div_factorial hF h₁, Complex.ofReal_re]
  exact E.bsdQuotient_pos

/-- Under the Birch–Swinnerton-Dyer conjecture for `E`, the analytic order of vanishing at `s = 1`
equals the `ℤ`-rank of `RationalPoints E.toAbelianVariety`. -/
theorem analyticOrderAt_eq_finrank_toAbelianVariety (h : E.BirchSwinnertonDyer)
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    analyticOrderAt F 1 =
      Module.finrank ℤ (RationalPoints E.toAbelianVariety) := by
  rw [E.finrank_rationalPoints_toAbelianVariety]
  exact h.analyticOrderAt_eq_finrank hF h₁

/-- **Isogeny invariance of the BSD rank identity**: if `E₁` satisfies the Birch–Swinnerton-Dyer
conjecture and `φ : E₁ → E₂` is an isogeny over `ℚ`, then every analytic continuation `F` of
`E₂.LFunction` to a connected open set `U` containing `1` vanishes at `s = 1` to order equal to
the Mordell–Weil rank of `E₂(ℚ)`. -/
theorem analyticOrderAt_eq_finrank_of_isogeny {E₁ E₂ : WeierstrassCurve ℚ}
    [E₁.IsElliptic] [E₂.IsElliptic] (h : E₁.BirchSwinnertonDyer)
    (φ : TauCeti.Isogeny E₁.toAffine E₂.toAffine)
    (hF : LSeries.IsContinuationOn ((↑) ∘ E₂.LFunction) F U) (h₁ : 1 ∈ U) :
    analyticOrderAt F 1 = Module.finrank ℤ E₂.toAffine.Point := by
  have hF₁ : LSeries.IsContinuationOn ((↑) ∘ E₁.LFunction) F U := by
    rwa [φ.LFunction_eq]
  rw [← finrank_point_eq_of_isogeny φ]
  exact h.analyticOrderAt_eq_finrank hF₁ h₁

end BirchSwinnertonDyer

/-! ### Section 2: Gross–Zagier–Kolyvagin Transfers and Bundled Corollaries -/

section GrossZagierKolyvagin

/-- Under standard Lean axioms, structural deduction from the Gross–Zagier–Kolyvagin rank-and-Sha
conclusion:
whenever `analyticOrderAt F 1 ≤ 1`, `analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point`,
and `Finite E.sha`, the natural-number order equals the rank, the rank is at most `1`, the rank
transfers to `RationalPoints E.toAbelianVariety`, and both the rank identity and finiteness of
`Sha` transfer along every `ℚ`-isogeny `φ : E → E₂`. -/
theorem rank_and_sha_consequences_of_analyticOrderAt_eq_finrank (E : WeierstrassCurve ℚ)
    [E.IsElliptic] {F : ℂ → ℂ} (hord : analyticOrderAt F 1 ≤ 1)
    (hgzk : analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point ∧ Finite E.sha) :
    analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point ∧
    analyticOrderNatAt F 1 = Module.finrank ℤ E.toAffine.Point ∧
    Finite E.sha ∧
    Module.finrank ℤ E.toAffine.Point ≤ 1 ∧
    analyticOrderAt F 1 = Module.finrank ℤ (RationalPoints E.toAbelianVariety) ∧
    ∀ {E₂ : WeierstrassCurve ℚ} [E₂.IsElliptic],
      TauCeti.Isogeny E.toAffine E₂.toAffine →
        Finite E₂.sha ∧ analyticOrderAt F 1 = Module.finrank ℤ E₂.toAffine.Point := by
  refine ⟨hgzk.1, ?_, hgzk.2, ?_, ?_, fun {E₂ _} φ ↦ ?_⟩
  · rw [analyticOrderNatAt, hgzk.1, ENat.toNat_natCast]
  · simpa [hgzk.1] using hord
  · rw [E.finrank_rationalPoints_toAbelianVariety]
    exact hgzk.1
  · exact ⟨((TauCeti.Isogeny.Hom.ofIsogeny φ).finite_sha_iff
        (TauCeti.Isogeny.Hom.ofIsogeny_ne_zero φ)).mp hgzk.2,
      by rw [← finrank_point_eq_of_isogeny φ]; exact hgzk.1⟩

/-- Under standard Lean axioms, rank-zero deduction: if `F 1 ≠ 0` for a continuation `F` of
`E.LFunction` and
`analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point ∧ Finite E.sha`, then `E(ℚ)` has rank
`0`, `E(ℚ)` is finite, and `Sha(E/ℚ)` is finite. -/
theorem rank_zero_and_finite_point_of_analyticOrderAt_eq_finrank (E : WeierstrassCurve ℚ)
    [E.IsElliptic] {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) (h0 : F 1 ≠ 0)
    (hgzk : analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point ∧ Finite E.sha) :
    Module.finrank ℤ E.toAffine.Point = 0 ∧ Finite E.toAffine.Point ∧ Finite E.sha := by
  have hord0 : analyticOrderAt F 1 = 0 :=
    (analyticOrderAt_eq_zero_iff_apply_ne_zero hF h₁).mpr h0
  have hrk : Module.finrank ℤ E.toAffine.Point = 0 :=
    Nat.cast_eq_zero.mp (hgzk.1.symm.trans hord0)
  exact ⟨hrk, E.finite_point_iff_finrank_eq_zero.mpr hrk, hgzk.2⟩

/-- Under standard Lean axioms, rank-one deduction: if `F 1 = 0` and `deriv F 1 ≠ 0` for a
continuation `F` of
`E.LFunction` and `analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point ∧ Finite E.sha`, then
`E(ℚ)` has rank `1`, `E(ℚ)` is infinite, and `Sha(E/ℚ)` is finite. -/
theorem rank_one_and_infinite_point_of_analyticOrderAt_eq_finrank (E : WeierstrassCurve ℚ)
    [E.IsElliptic] {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U)
    (h0 : F 1 = 0) (h1 : deriv F 1 ≠ 0)
    (hgzk : analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point ∧ Finite E.sha) :
    Module.finrank ℤ E.toAffine.Point = 1 ∧ Infinite E.toAffine.Point ∧ Finite E.sha := by
  have hord1 : analyticOrderAt F 1 = 1 :=
    (analyticOrderAt_eq_one_iff_apply_zero_deriv_ne_zero hF h₁).mpr ⟨h0, h1⟩
  have hrk : Module.finrank ℤ E.toAffine.Point = 1 := by
    simpa using hgzk.1.symm.trans hord1
  exact ⟨hrk, by rw [E.infinite_point_iff_finrank_pos, hrk]; exact Nat.one_pos, hgzk.2⟩

/-- Bundled `@[megatheorem_corollary]` consequences of `gross_zagier_kolyvagin` for an elliptic
curve `E` over `ℚ` and an analytic continuation `F` of `E.LFunction` around `s = 1`:
1. whenever `analyticOrderAt F 1 ≤ 1`: equality with `Module.finrank ℤ E.toAffine.Point` (in
   both `ℕ∞` and `ℕ`), `Finite E.sha`, and `Module.finrank ℤ E.toAffine.Point ≤ 1`;
2. Kolyvagin's rank-zero consequence: `F 1 ≠ 0` implies `finrank = 0` and `Finite E.sha`;
3. Gross–Zagier–Kolyvagin rank-one consequence: `F 1 = 0` and `deriv F 1 ≠ 0` imply
   `finrank = 1` and `Finite E.sha`.
Combined with the standalone (under standard Lean axioms) transfer theorems
`rank_and_sha_consequences_of_analyticOrderAt_eq_finrank`,
`rank_zero_and_finite_point_of_analyticOrderAt_eq_finrank`, and
`rank_one_and_infinite_point_of_analyticOrderAt_eq_finrank` directly above, these yield
finiteness/infinitude of `E(ℚ)`, transport to `RationalPoints E.toAbelianVariety`, and
`ℚ`-isogeny transfer of `Finite E₂.sha` and rank. -/
@[megatheorem_corollary]
theorem gross_zagier_kolyvagin_consequences (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    (analyticOrderAt F 1 ≤ 1 →
      analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point ∧
      analyticOrderNatAt F 1 = Module.finrank ℤ E.toAffine.Point ∧
      Finite E.sha ∧
      Module.finrank ℤ E.toAffine.Point ≤ 1) ∧
    (F 1 ≠ 0 →
      Module.finrank ℤ E.toAffine.Point = 0 ∧ Finite E.sha) ∧
    (F 1 = 0 → deriv F 1 ≠ 0 →
      Module.finrank ℤ E.toAffine.Point = 1 ∧ Finite E.sha) :=
  ⟨fun hord ↦
    let hgzk := gross_zagier_kolyvagin E hF h₁ hord
    ⟨hgzk.1,
     by rw [analyticOrderNatAt, hgzk.1, ENat.toNat_natCast],
     hgzk.2,
     by simpa [hgzk.1] using hord⟩,
   fun h0 ↦
    let hord0 : analyticOrderAt F 1 = 0 :=
      (analyticOrderAt_eq_zero_iff_apply_ne_zero hF h₁).mpr h0
    let hgzk := gross_zagier_kolyvagin E hF h₁ (by rw [hord0]; exact zero_le_one)
    ⟨Nat.cast_eq_zero.mp (hgzk.1.symm.trans hord0), hgzk.2⟩,
   fun h0 h1 ↦
    let hord1 : analyticOrderAt F 1 = 1 :=
      (analyticOrderAt_eq_one_iff_apply_zero_deriv_ne_zero hF h₁).mpr ⟨h0, h1⟩
    let hgzk := gross_zagier_kolyvagin E hF h₁ hord1.le
    ⟨by simpa using hgzk.1.symm.trans hord1, hgzk.2⟩⟩

end GrossZagierKolyvagin

/-! ### Section 3 (under standard Lean axioms): Base-Case Witnesses and Hypothesis-Sharpness
Counterexamples -/

section BaseCasesAndSharpness

/-- **Base-case (under standard Lean axioms) witness 1**: the elliptic curve `y² = x³ - x + 1` over
`ℚ` has
Mordell–Weil rank `1` and hence infinitely many rational points. -/
theorem finrank_and_infinite_curveX3SubXAddOne :
    Module.finrank ℤ (TauCeti.WorkedExamples.curveX3SubXAddOne.baseChange ℚ).toAffine.Point = 1 ∧
      Infinite (TauCeti.WorkedExamples.curveX3SubXAddOne.baseChange ℚ).toAffine.Point := by
  have hrank :
      Module.finrank ℤ (TauCeti.WorkedExamples.curveX3SubXAddOne.baseChange ℚ).toAffine.Point = 1 :=
    TauCeti.WorkedExamples.finrank_point_curveX3SubXAddOne
  refine ⟨hrank, ?_⟩
  rw [(TauCeti.WorkedExamples.curveX3SubXAddOne.baseChange ℚ).infinite_point_iff_finrank_pos, hrank]
  exact Nat.one_pos

/-- **Base-case (under standard Lean axioms) witness 2**: the elliptic curve `37a1` (`y² + y = x³ -
x`) over `ℚ` has
strictly positive Mordell–Weil rank and infinitely many rational points. -/
theorem pos_finrank_and_infinite_curve37a1 :
    0 < Module.finrank ℤ (TauCeti.WorkedExamples.curve37a1.baseChange ℚ).toAffine.Point ∧
      Infinite (TauCeti.WorkedExamples.curve37a1.baseChange ℚ).toAffine.Point := by
  have hpos :
      0 < Module.finrank ℤ (TauCeti.WorkedExamples.curve37a1.baseChange ℚ).toAffine.Point :=
    TauCeti.WorkedExamples.finrank_point_curve37a1_pos
  exact ⟨hpos,
    (TauCeti.WorkedExamples.curve37a1.baseChange ℚ).infinite_point_iff_finrank_pos.mpr hpos⟩

/-- **Base-case (under standard Lean axioms) witness 3**: for any continuation `F` of the `L`-series
of a Weierstrass
curve over a number field, nonvanishing of either `F 1` or `deriv F 1` guarantees the
Gross–Zagier–Kolyvagin analytic-order bound `analyticOrderAt F 1 ≤ 1`. -/
theorem analyticOrderAt_le_one_of_ne_zero_or_deriv_ne_zero {K : Type*} [Field K] [NumberField K]
    {E : WeierstrassCurve K} {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U)
    (h : F 1 ≠ 0 ∨ deriv F 1 ≠ 0) :
    analyticOrderAt F 1 ≤ 1 :=
  (analyticOrderAt_le_one_iff_ne_zero_or_deriv_ne_zero hF h₁).mpr h

/-- **Under standard Lean axioms, hypothesis-sharpness counterexample 1**: dropping
`LSeries.IsContinuationOn` makes
the rank equality fail — the constant entire function `1` has `analyticOrderAt 1 = 0 ≤ 1`, whereas
the elliptic curve `y² = x³ - x + 1` over `ℚ` has Mordell–Weil rank `1`. -/
theorem not_rank_eq_for_arbitrary_analytic_function :
    ∃ (E : WeierstrassCurve ℚ) (F : ℂ → ℂ),
      E.IsElliptic ∧ AnalyticOnNhd ℂ F Set.univ ∧ analyticOrderAt F 1 ≤ 1 ∧
        analyticOrderAt F 1 ≠ Module.finrank ℤ E.toAffine.Point := by
  refine ⟨TauCeti.WorkedExamples.curveX3SubXAddOne.baseChange ℚ, fun _ ↦ (1 : ℂ), inferInstance,
    analyticOnNhd_const, ?_, ?_⟩
  · have h0 : analyticOrderAt (fun _ : ℂ ↦ (1 : ℂ)) 1 = 0 :=
      (analyticAt_const.analyticOrderAt_eq_zero).mpr one_ne_zero
    rw [h0]
    exact zero_le_one
  · have h0 : analyticOrderAt (fun _ : ℂ ↦ (1 : ℂ)) 1 = 0 :=
      (analyticAt_const.analyticOrderAt_eq_zero).mpr one_ne_zero
    rw [h0, TauCeti.WorkedExamples.finrank_point_curveX3SubXAddOne]
    simp

/-- **Under standard Lean axioms, hypothesis-sharpness counterexample 2**: the identically zero
function `0 : ℂ → ℂ`
has infinite analytic order `⊤` at `s = 1` (violating `analyticOrderAt F 1 ≤ 1`) and can never be
an analytic continuation of `E.LFunction` on any set `U`. -/
theorem not_isContinuationOn_zero_LFunction {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (U : Set ℂ) :
    analyticOrderAt (0 : ℂ → ℂ) 1 = ⊤ ∧
      ¬ LSeries.IsContinuationOn ((↑) ∘ E.LFunction) (0 : ℂ → ℂ) U := by
  refine ⟨analyticOrderAt_zero, fun hF ↦ ?_⟩
  obtain ⟨s, hs, -⟩ := hF.exists_mem_abscissaOfAbsConv_lt_re
  exact E.analyticOrderAt_ne_top_of_isContinuationOn hF hs analyticOrderAt_zero

/-- **Under standard Lean axioms, hypothesis-sharpness counterexample 3**: the singular cuspidal
cubic `y² = x³`
(`⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve ℚ`) fails the smoothness hypothesis `IsElliptic`. -/
theorem not_isElliptic_singular_cubic :
    ¬ (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [isElliptic_iff]
  simp [Δ, b₂, b₄, b₆, b₈]

/-- The singular cuspidal cubic `y² = x³` over `ℚ` still admits infinitely many nonsingular
rational points `((n + 1)², (n + 1)³)`, illustrating that the `[E.IsElliptic]` hypothesis cannot
be deduced from the presence of rational points. -/
theorem infinite_point_singular_cubic :
    Infinite (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve ℚ).toAffine.Point := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 0⟩
  have hns : ∀ n : ℕ, W.toAffine.Nonsingular (((n : ℚ) + 1) ^ 2) (((n : ℚ) + 1) ^ 3) := by
    intro n
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    refine ⟨?_, Or.inr ?_⟩
    · dsimp [W]
      ring
    · dsimp [W]
      have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      intro hzero
      linarith [pow_pos hpos 3]
  refine Infinite.of_injective (fun n : ℕ ↦
    WeierstrassCurve.Affine.Point.some (((n : ℚ) + 1) ^ 2) (((n : ℚ) + 1) ^ 3) (hns n)) ?_
  intro m n hmn
  have hx : ((m : ℚ) + 1) ^ 2 = ((n : ℚ) + 1) ^ 2 := by
    injection hmn with hx _
  have hm : (0 : ℚ) ≤ (m : ℚ) + 1 := by positivity
  have hn : (0 : ℚ) ≤ (n : ℚ) + 1 := by positivity
  have hsq : ((m : ℚ) + 1) = ((n : ℚ) + 1) := by
    nlinarith
  exact_mod_cast add_right_cancel hsq

end BaseCasesAndSharpness

end WeierstrassCurve

namespace TauCeti

/-! ### Global Conditional Consequences of `TauCeti.BirchSwinnertonDyerConjecture` (in Lean with
standard axioms) -/

/-- Under the global Birch–Swinnerton-Dyer conjecture over `ℚ`, the Mordell–Weil group `E(ℚ)` of
any elliptic curve `E` over `ℚ` is infinite if and only if its continued `L`-function vanishes at
`s = 1`. -/
theorem BirchSwinnertonDyerConjecture.infinite_point_iff_apply_one_eq_zero
    (h : BirchSwinnertonDyerConjecture) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : 1 ∈ U) :
    Infinite E.toAffine.Point ↔ F 1 = 0 :=
  (birchSwinnertonDyerConjecture_iff.mp h E).infinite_point_iff_apply_one_eq_zero hF h₁

end TauCeti
