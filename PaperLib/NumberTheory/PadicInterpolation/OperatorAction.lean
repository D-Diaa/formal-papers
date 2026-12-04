/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PadicInterpolation.EpsAnalytic
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Continuous, `ε`-Analytic, and Locally Analytic Operator Actions

This module characterizes continuous, `ε`-analytic, and locally analytic actions of `p`-adic
function algebras on Banach modules over Tate rings, establishes their Mahler series expansions,
uniqueness, intertwining propagation under `compMul`, colimit uniqueness on filtered direct
limits, truncated Legendre valuation bounds for multinomial coefficients, and perturbation
stability under `p ^ N • T₂`. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.ContinuousLinearMap.HasContinuousAction`,
  `PaperLib.ContinuousLinearMap.HasEpsAnalyticAction`,
  `PaperLib.ContinuousLinearMap.HasLocallyAnalyticAction`: predicates asserting that an operator
  extends to a continuous algebra action of `C(ℤ_[p], R)`, `PadicInt.EpsAnalytic p ε R`, or the
  compatible system over all `ε > 0`.
* `PaperLib.ContinuousLinearMap.epsAnalyticAction_hasSum`,
  `PaperLib.ContinuousLinearMap.epsAnalyticAction_eq_tsum`,
  `PaperLib.ContinuousLinearMap.epsAnalyticAction_unique`,
  `PaperLib.ContinuousLinearMap.continuousAction_hasSum`,
  `PaperLib.ContinuousLinearMap.continuousAction_eq_tsum`,
  `PaperLib.ContinuousLinearMap.continuousAction_unique`: Mahler series expansions and uniqueness.
* `PaperLib.ContinuousLinearMap.epsAnalyticAction_comp_eq_comp_compMul`,
  `PaperLib.ContinuousLinearMap.comp_epsAnalyticAction_eq_compMul_comp`: intertwining propagation
  under dilation `compMul`.
* `PaperLib.ContinuousLinearMap.hasEpsAnalyticAction_iff`,
  `PaperLib.ContinuousLinearMap.hasContinuousAction_iff`,
  `PaperLib.ContinuousLinearMap.hasLocallyAnalyticAction_iff`: Mahler polynomial growth
  characterizations.
* `PaperLib.PadicInt.directLimit_epsAnalytic_eq_of_ofPolynomial`,
  `PaperLib.PadicInt.directLimit_epsAnalyticAction_stage_unique`,
  `PaperLib.PadicInt.directLimit_epsAnalyticAction_unique`,
  `PaperLib.PadicInt.directLimit_locallyAnalyticAction_unique`: colimit uniqueness for filtered
  direct limits of Hausdorff topological modules.
* `PaperLib.Padic.padicTruncVal`, `PaperLib.Padic.multiplicity_factorial_eq_padicTruncVal_add`,
  `PaperLib.Padic.multiplicity_factorial_le_padicTruncVal_add_div`,
  `PaperLib.Padic.padicTruncVal_sum_le`, `PaperLib.Padic.multiplicity_multinomial_add`,
  `PaperLib.Padic.multiplicity_multinomial_le`,
  `PaperLib.Padic.multiplicity_factorial_sub_sum_sub_le`: truncated Legendre valuation and
  `p`-adic valuation bounds for multinomial coefficients and factorial quotients.
* `PaperLib.ContinuousLinearMap.HasLocallyAnalyticAction.hasEpsAnalyticAction_add_pow_p_smul`:
  perturbation stability of locally analytic actions under `T₁ + (p : R) ^ N • T₂` for `‖T₂‖ ≤ 1`.
* Nontrivial witnesses on `ℚ_[p]` (`PaperLib.ContinuousLinearMap.hasContinuousAction_id_padic`,
  `PaperLib.ContinuousLinearMap.not_hasLocallyAnalyticAction_inv_p_smul_padic`,
  `PaperLib.ContinuousLinearMap.not_hasContinuousAction_inv_p_smul_padic`).

## Source correspondence

* `\label{thm:operator-extension}`: `PaperLib.ContinuousLinearMap.hasContinuousAction_iff`,
  `PaperLib.ContinuousLinearMap.hasEpsAnalyticAction_iff`,
  `PaperLib.ContinuousLinearMap.hasLocallyAnalyticAction_iff`
* `\label{lem:action-intertwining}`:
  `PaperLib.ContinuousLinearMap.epsAnalyticAction_comp_eq_comp_compMul`,
  `PaperLib.ContinuousLinearMap.comp_epsAnalyticAction_eq_compMul_comp`
* `\label{lem:colimit-action-uniqueness}`:
  `PaperLib.PadicInt.directLimit_epsAnalyticAction_stage_unique`,
  `PaperLib.PadicInt.directLimit_epsAnalyticAction_unique`,
  `PaperLib.PadicInt.directLimit_locallyAnalyticAction_unique`
* `\label{lem:multinomial-padic-bound}`: `PaperLib.Padic.padicTruncVal`,
  `PaperLib.Padic.multiplicity_factorial_eq_padicTruncVal_add`,
  `PaperLib.Padic.multiplicity_factorial_le_padicTruncVal_add_div`,
  `PaperLib.Padic.padicTruncVal_sum_le`, `PaperLib.Padic.multiplicity_multinomial_add`,
  `PaperLib.Padic.multiplicity_multinomial_le`,
  `PaperLib.Padic.multiplicity_factorial_sub_sum_sub_le`
* `\label{prop:perturbation-eps-analytic}`:
  `PaperLib.ContinuousLinearMap.HasLocallyAnalyticAction.hasEpsAnalyticAction_add_pow_p_smul`

## References

* K. Mahler, *An Interpolation Series for Continuous Functions of a p-adic Variable*,
  J. Reine Angew. Math. (1958). DOI: `10.1515/crll.1958.199.23`.
* Y. Amice, *Interpolation p-adique*, Bull. Soc. Math. France (1964).
  DOI: `10.24033/bsmf.1606`.
* P. Schneider and J. Teitelbaum, *Locally analytic distributions and p-adic representation theory,
  with applications to GL2*, J. Amer. Math. Soc. (2001).
  DOI: `10.1090/s0894-0347-01-00377-0`.
* P. Schneider, *Nonarchimedean Functional Analysis*, Springer, 2002.
  DOI: `10.1007/978-3-662-04728-6`.
* P. Schneider, *p-Adic Lie Groups*, Springer, 2011. DOI: `10.1007/978-3-642-21147-8`.
* W. H. Schikhof, *Ultrametric Calculus*, Cambridge University Press, 1985.
  DOI: `10.1017/cbo9780511623844`.
* A. M. Robert, *A Course in p-adic Analysis*, Springer, 2000.
  DOI: `10.1007/978-1-4757-3254-2`.
-/

public section

open Filter Topology Finset

/-! ### Section 1: Continuous, `ε`-analytic, and locally analytic operator actions -/

section OperatorActions

open scoped TauCeti.RingOpNorm
open ContinuousLinearMap

namespace PaperLib.ContinuousLinearMap

section Defs

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [TauCeti.NormedRing.IsTate R]
variable {V : Type*} [NormedAddCommGroup V] [Module R V] [IsBoundedSMul R V]

variable (p) in
/-- `T : V →L[R] V` extends to a continuous action if there exists a continuous `R`-algebra
homomorphism `C(ℤ_[p], R) →A[R] (V →L[R] V)` sending `idContinuousMap p R` to `T`. -/
def HasContinuousAction (T : V →L[R] V) : Prop :=
  ∃ Φ : C(ℤ_[p], R) →A[R] (V →L[R] V), Φ (PadicInt.idContinuousMap p R) = T

theorem hasContinuousAction_def (T : V →L[R] V) :
    HasContinuousAction p T ↔
      ∃ Φ : C(ℤ_[p], R) →A[R] (V →L[R] V), Φ (PadicInt.idContinuousMap p R) = T := Iff.rfl

variable [IsUltrametricDist R] [CompleteSpace R]

variable (p) in
/-- `T : V →L[R] V` extends to an `ε`-analytic action if there exists a continuous `R`-algebra
homomorphism `EpsAnalytic p ε R →A[R] (V →L[R] V)` sending `idFun p ε R` to `T`. -/
def HasEpsAnalyticAction (ε : ℝ) (T : V →L[R] V) : Prop :=
  ∃ Φ : PadicInt.EpsAnalytic p ε R →A[R] (V →L[R] V),
    Φ (PadicInt.EpsAnalytic.idFun p ε R) = T

theorem hasEpsAnalyticAction_def (ε : ℝ) (T : V →L[R] V) :
    HasEpsAnalyticAction p ε T ↔
      ∃ Φ : PadicInt.EpsAnalytic p ε R →A[R] (V →L[R] V),
        Φ (PadicInt.EpsAnalytic.idFun p ε R) = T := Iff.rfl

variable (p) in
/-- `T : V →L[R] V` extends to a locally analytic action if there exists a compatible family of
continuous `R`-algebra homomorphisms `EpsAnalytic p ε R →A[R] (V →L[R] V)` over all `ε > 0`
sending `idFun` to `T`. -/
def HasLocallyAnalyticAction (T : V →L[R] V) : Prop :=
  ∃ Φ : ∀ (ε : ℝ) (_ : 0 < ε), PadicInt.EpsAnalytic p ε R →A[R] (V →L[R] V),
    (∀ ε (hε : 0 < ε), Φ ε hε (PadicInt.EpsAnalytic.idFun p ε R) = T) ∧
    (∀ ε₁ ε₂ (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) (f : PadicInt.EpsAnalytic p ε₂ R),
      Φ ε₁ hε₁ (PadicInt.EpsAnalytic.mono hle f) = Φ ε₂ (hε₁.trans_le hle) f)

theorem hasLocallyAnalyticAction_def (T : V →L[R] V) :
    HasLocallyAnalyticAction p T ↔
      ∃ Φ : ∀ (ε : ℝ) (_ : 0 < ε), PadicInt.EpsAnalytic p ε R →A[R] (V →L[R] V),
        (∀ ε (hε : 0 < ε), Φ ε hε (PadicInt.EpsAnalytic.idFun p ε R) = T) ∧
        (∀ ε₁ ε₂ (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) (f : PadicInt.EpsAnalytic p ε₂ R),
          Φ ε₁ hε₁ (PadicInt.EpsAnalytic.mono hle f) = Φ ε₂ (hε₁.trans_le hle) f) :=
  Iff.rfl

/-- Any continuous endomorphism extending `C(ℤ_[p], R)` restricts to `EpsAnalytic p ε R`
for `0 ≤ ε`. -/
theorem HasContinuousAction.hasEpsAnalyticAction {T : V →L[R] V}
    (h : HasContinuousAction p T) {ε : ℝ} (hε : 0 ≤ ε) : HasEpsAnalyticAction p ε T := by
  obtain ⟨Φ, hT⟩ := h
  exact ⟨(Φ.comp (PadicInt.EpsAnalytic.toContinuousMapZero p R)).comp
    (PadicInt.EpsAnalytic.mono hε), by simpa using hT⟩

omit [IsUltrametricDist R] [CompleteSpace R] in
/-- The zero endomorphism extends to a continuous action via evaluation at `0 : ℤ_[p]`. -/
@[simp] theorem hasContinuousAction_zero : HasContinuousAction p (0 : V →L[R] V) := by
  let g : C(ℤ_[p], R) →+ (V →L[R] V) :=
    { toFun f := f 0 • _root_.ContinuousLinearMap.id R V
      map_zero' := by simp
      map_add' _ _ := by simp [add_smul] }
  have hcont : Continuous g :=
    AddMonoidHomClass.continuous_of_bound g ‖_root_.ContinuousLinearMap.id R V‖ fun f ↦
      (ringOpNorm_smul_le (f 0) (_root_.ContinuousLinearMap.id R V)).trans <| by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm 0) (norm_nonneg _)
  exact ⟨{ toFun := g
           map_one' := by simp [g, one_def]
           map_mul' _ _ := by simp [g, _root_.ContinuousLinearMap.mul_def, smul_smul, mul_comm]
           map_zero' := by simp [g]
           map_add' _ _ := by simp [g, add_smul]
           commutes' _ := by simp [g, Algebra.algebraMap_eq_smul_one, one_def]
           cont := hcont }, by simp [g]⟩

/-- The zero endomorphism extends to an `ε`-analytic action for every `0 ≤ ε`. -/
theorem hasEpsAnalyticAction_zero {ε : ℝ} (hε : 0 ≤ ε) :
    HasEpsAnalyticAction p ε (0 : V →L[R] V) :=
  hasContinuousAction_zero.hasEpsAnalyticAction hε

/-- The zero endomorphism extends to a locally analytic action. -/
@[simp] theorem hasLocallyAnalyticAction_zero : HasLocallyAnalyticAction p (0 : V →L[R] V) := by
  obtain ⟨Φ₀, hΦ₀⟩ := hasContinuousAction_zero (p := p) (R := R) (V := V)
  exact ⟨fun ε hε ↦ (Φ₀.comp (PadicInt.EpsAnalytic.toContinuousMapZero p R)).comp
      (PadicInt.EpsAnalytic.mono hε.le),
    fun ε hε ↦ by simpa using hΦ₀, fun ε₁ ε₂ hε₁ hle f ↦ by simp⟩

/-- An `ε`-analytic action evaluates `ofPolynomial p ε R P` as `Polynomial.aeval T P`. -/
theorem epsAnalyticAction_ofPolynomial {ε : ℝ} {T : V →L[R] V}
    (Φ : PadicInt.EpsAnalytic p ε R →A[R] (V →L[R] V))
    (hT : Φ (PadicInt.EpsAnalytic.idFun p ε R) = T) (P : Polynomial R) :
    Φ (PadicInt.EpsAnalytic.ofPolynomial p ε R P) = Polynomial.aeval T P := by
  rw [PadicInt.EpsAnalytic.ofPolynomial_def]
  change Φ.toAlgHom (Polynomial.aeval (PadicInt.EpsAnalytic.idFun p ε R) P) = _
  rw [← Polynomial.aeval_algHom_apply]
  exact congrArg (fun X ↦ Polynomial.aeval X P) hT

private lemma epsAnalyticAction_compMul_ofPolynomial {ε : ℝ} (hε : 0 ≤ ε) {T : V →L[R] V}
    (Φ : PadicInt.EpsAnalytic p ε R →A[R] (V →L[R] V))
    (hT : Φ (PadicInt.EpsAnalytic.idFun p ε R) = T) (c : ℤ_[p]) (P : Polynomial R) :
    Φ (PadicInt.EpsAnalytic.compMul hε c (PadicInt.EpsAnalytic.ofPolynomial p ε R P)) =
      Polynomial.aeval (algebraMap ℤ_[p] R c • T) P := by
  rw [PadicInt.EpsAnalytic.ofPolynomial_def]
  change Φ.toAlgHom ((PadicInt.EpsAnalytic.compMul hε c).toAlgHom
    (Polynomial.aeval (PadicInt.EpsAnalytic.idFun p ε R) P)) = _
  rw [← Polynomial.aeval_algHom_apply]
  change Φ.toAlgHom (Polynomial.aeval
    (PadicInt.EpsAnalytic.compMul hε c (PadicInt.EpsAnalytic.idFun p ε R)) P) = _
  rw [PadicInt.EpsAnalytic.compMul_idFun, ← Polynomial.aeval_algHom_apply]
  change Polynomial.aeval (Φ (algebraMap ℤ_[p] R c • PadicInt.EpsAnalytic.idFun p ε R)) P = _
  rw [map_smul, hT]

omit [IsBoundedSMul ℤ_[p] R] [TauCeti.NormedRing.IsTate R]
    [IsUltrametricDist R] [CompleteSpace R] in
private lemma comp_pow_eq_pow_smul_comp {T A : V →L[R] V} {c : ℤ_[p]}
    (hAT : A.comp T = algebraMap ℤ_[p] R c • (T.comp A)) (n : ℕ) :
    A.comp (T ^ n) = ((algebraMap ℤ_[p] R c • T) ^ n).comp A := by
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [pow_succ', pow_succ', _root_.ContinuousLinearMap.mul_def,
      _root_.ContinuousLinearMap.mul_def, ← comp_assoc, hAT, smul_comp, comp_assoc, ih,
      ← comp_assoc, ← smul_comp, ← smul_comp]

omit [IsBoundedSMul ℤ_[p] R] [TauCeti.NormedRing.IsTate R]
    [IsUltrametricDist R] [CompleteSpace R] in
private lemma pow_comp_eq_comp_pow_smul {T A : V →L[R] V} {c : ℤ_[p]}
    (hTA : T.comp A = algebraMap ℤ_[p] R c • (A.comp T)) (n : ℕ) :
    (T ^ n).comp A = A.comp ((algebraMap ℤ_[p] R c • T) ^ n) := by
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [pow_succ, pow_succ, _root_.ContinuousLinearMap.mul_def,
      _root_.ContinuousLinearMap.mul_def, comp_assoc, hTA, comp_smul, ← comp_assoc, ih,
      comp_assoc, ← comp_smul, ← comp_smul]

/-! #### Intertwining propagation under dilation `compMul` -/

/-- **Left intertwining propagation (`\label{lem:action-intertwining}`)**: if
`A ∘ T = c • (T ∘ A)` for `c : ℤ_[p]`, then `A ∘ Φ f = Φ (compMul c f) ∘ A`. -/
theorem epsAnalyticAction_comp_eq_comp_compMul [Algebra ℚ_[p] R]
    {ε : ℝ} (hε : 0 ≤ ε) {T A : V →L[R] V}
    {Φ : PadicInt.EpsAnalytic p ε R →A[R] (V →L[R] V)}
    (hT : Φ (PadicInt.EpsAnalytic.idFun p ε R) = T) {c : ℤ_[p]}
    (hAT : A.comp T = algebraMap ℤ_[p] R c • (T.comp A)) (f : PadicInt.EpsAnalytic p ε R) :
    A.comp (Φ f) = (Φ (PadicInt.EpsAnalytic.compMul hε c f)).comp A := by
  refine congrFun (PadicInt.EpsAnalytic.denseRange_ofPolynomial.equalizer
    (continuous_const.mul Φ.continuous)
    ((Φ.continuous.comp (PadicInt.EpsAnalytic.compMul hε c).continuous).mul continuous_const)
    (funext fun P ↦ ?_)) f
  change A.comp (Φ (PadicInt.EpsAnalytic.ofPolynomial p ε R P)) =
    (Φ (PadicInt.EpsAnalytic.compMul hε c (PadicInt.EpsAnalytic.ofPolynomial p ε R P))).comp A
  rw [epsAnalyticAction_ofPolynomial Φ hT, epsAnalyticAction_compMul_ofPolynomial hε Φ hT]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [map_add, comp_add, add_comp, hP, hQ]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one (R := R) (A := V →L[R] V),
      smul_mul_assoc, one_mul, comp_smul, smul_comp]
    congr 1
    exact comp_pow_eq_pow_smul_comp hAT n

/-- **Right intertwining propagation (`\label{lem:action-intertwining}`)**: if
`T ∘ A = c • (A ∘ T)` for `c : ℤ_[p]`, then `Φ f ∘ A = A ∘ Φ (compMul c f)`. -/
theorem comp_epsAnalyticAction_eq_compMul_comp [Algebra ℚ_[p] R]
    {ε : ℝ} (hε : 0 ≤ ε) {T A : V →L[R] V}
    {Φ : PadicInt.EpsAnalytic p ε R →A[R] (V →L[R] V)}
    (hT : Φ (PadicInt.EpsAnalytic.idFun p ε R) = T) {c : ℤ_[p]}
    (hTA : T.comp A = algebraMap ℤ_[p] R c • (A.comp T)) (f : PadicInt.EpsAnalytic p ε R) :
    (Φ f).comp A = A.comp (Φ (PadicInt.EpsAnalytic.compMul hε c f)) := by
  refine congrFun (PadicInt.EpsAnalytic.denseRange_ofPolynomial.equalizer
    (Φ.continuous.mul continuous_const)
    (continuous_const.mul (Φ.continuous.comp (PadicInt.EpsAnalytic.compMul hε c).continuous))
    (funext fun P ↦ ?_)) f
  change (Φ (PadicInt.EpsAnalytic.ofPolynomial p ε R P)).comp A =
    A.comp (Φ (PadicInt.EpsAnalytic.compMul hε c (PadicInt.EpsAnalytic.ofPolynomial p ε R P)))
  rw [epsAnalyticAction_ofPolynomial Φ hT, epsAnalyticAction_compMul_ofPolynomial hε Φ hT]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [map_add, comp_add, add_comp, hP, hQ]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one (R := R) (A := V →L[R] V),
      smul_mul_assoc, one_mul, comp_smul, smul_comp]
    congr 1
    exact pow_comp_eq_comp_pow_smul hTA n

end Defs

variable {p : ℕ} [hp : Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [NormedAlgebra ℚ_[p] R] [TauCeti.NormedRing.IsTate R]
  [IsUltrametricDist R] [CompleteSpace R]
variable {V : Type*} [NormedAddCommGroup V] [Module R V] [IsBoundedSMul R V]

theorem epsAnalyticAction_mahlerBasis {ε : ℝ} {T : V →L[R] V}
    (Φ : PadicInt.EpsAnalytic p ε R →A[R] (V →L[R] V))
    (hT : Φ (PadicInt.EpsAnalytic.idFun p ε R) = T) (k : ℕ) :
    Φ (PadicInt.EpsAnalytic.mahlerBasis p ε R k) = mahlerPoly p T k := by
  have hk : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h1 := congrArg Φ
    (PadicInt.EpsAnalytic.factorial_smul_mahlerBasis (p := p) (ε := ε) (R := R) k)
  rw [map_nsmul, epsAnalyticAction_ofPolynomial Φ hT] at h1
  rw [mahlerPoly_def, ← h1, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    ← map_natCast (algebraMap ℚ_[p] R), ← map_mul, inv_mul_cancel₀ hk, map_one, one_smul]

/-- **Unconditional Mahler series convergence for an `ε`-analytic action**. -/
theorem epsAnalyticAction_hasSum {ε : ℝ} {T : V →L[R] V}
    (Φ : PadicInt.EpsAnalytic p ε R →A[R] (V →L[R] V))
    (hT : Φ (PadicInt.EpsAnalytic.idFun p ε R) = T) (f : PadicInt.EpsAnalytic p ε R) :
    HasSum (fun k : ℕ ↦ f.mahlerCoeff k • mahlerPoly p T k) (Φ f) := by
  let ΦL : PadicInt.EpsAnalytic p ε R →L[R] (V →L[R] V) :=
    { toFun := Φ, map_add' := map_add Φ, map_smul' r x := map_smul Φ r x, cont := Φ.continuous }
  have hsum := (PadicInt.EpsAnalytic.hasSum_mahlerBasis f).mapL ΦL
  have heq : (fun k ↦ ΦL (f.mahlerCoeff k • PadicInt.EpsAnalytic.mahlerBasis p ε R k)) =
      fun k ↦ f.mahlerCoeff k • mahlerPoly p T k := by
    ext k; simp [ΦL, map_smul, epsAnalyticAction_mahlerBasis Φ hT]
  rwa [heq] at hsum

/-- **Mahler series expansion of an `ε`-analytic action**: `Φ f = ∑' k, a_k • mahlerPoly p T k`. -/
theorem epsAnalyticAction_eq_tsum {ε : ℝ} {T : V →L[R] V}
    (Φ : PadicInt.EpsAnalytic p ε R →A[R] (V →L[R] V))
    (hT : Φ (PadicInt.EpsAnalytic.idFun p ε R) = T) (f : PadicInt.EpsAnalytic p ε R) :
    Φ f = ∑' k : ℕ, f.mahlerCoeff k • mahlerPoly p T k :=
  (epsAnalyticAction_hasSum Φ hT f).tsum_eq.symm

/-- **Uniqueness of `ε`-analytic actions**. -/
theorem epsAnalyticAction_unique {ε : ℝ} {T : V →L[R] V}
    {Φ Ψ : PadicInt.EpsAnalytic p ε R →A[R] (V →L[R] V)}
    (hΦ : Φ (PadicInt.EpsAnalytic.idFun p ε R) = T)
    (hΨ : Ψ (PadicInt.EpsAnalytic.idFun p ε R) = T) : Φ = Ψ := by
  ext f; rw [epsAnalyticAction_eq_tsum Φ hΦ, epsAnalyticAction_eq_tsum Ψ hΨ]

/-- **Unconditional Mahler series convergence for a continuous action**. -/
theorem continuousAction_hasSum {T : V →L[R] V}
    (Φ : C(ℤ_[p], R) →A[R] (V →L[R] V))
    (hT : Φ (PadicInt.idContinuousMap p R) = T) (f : C(ℤ_[p], R)) :
    HasSum (fun k : ℕ ↦ PadicInt.mahlerEquiv R f k • mahlerPoly p T k) (Φ f) := by
  let Φ₀ := Φ.comp (PadicInt.EpsAnalytic.toContinuousMapZero p R)
  have h := epsAnalyticAction_hasSum Φ₀ (by simpa [Φ₀] using hT)
    (PadicInt.EpsAnalytic.ofContinuousMapZero p R f)
  simpa [Φ₀] using h

/-- **Mahler series expansion of a continuous action**. -/
theorem continuousAction_eq_tsum {T : V →L[R] V}
    (Φ : C(ℤ_[p], R) →A[R] (V →L[R] V))
    (hT : Φ (PadicInt.idContinuousMap p R) = T) (f : C(ℤ_[p], R)) :
    Φ f = ∑' k : ℕ, PadicInt.mahlerEquiv R f k • mahlerPoly p T k :=
  (continuousAction_hasSum Φ hT f).tsum_eq.symm

/-- **Uniqueness of continuous actions**. -/
theorem continuousAction_unique {T : V →L[R] V}
    {Φ Ψ : C(ℤ_[p], R) →A[R] (V →L[R] V)}
    (hΦ : Φ (PadicInt.idContinuousMap p R) = T)
    (hΨ : Ψ (PadicInt.idContinuousMap p R) = T) : Φ = Ψ := by
  ext f; rw [continuousAction_eq_tsum Φ hΦ, continuousAction_eq_tsum Ψ hΨ]

theorem hasLocallyAnalyticAction_iff_forall_hasEpsAnalyticAction (T : V →L[R] V) :
    HasLocallyAnalyticAction p T ↔ ∀ ε : ℝ, 0 < ε → HasEpsAnalyticAction p ε T := by
  constructor
  · rintro ⟨Φ, hT, _⟩ ε hε; exact ⟨Φ ε hε, hT ε hε⟩
  · intro h
    choose Φ hΦ using h
    refine ⟨Φ, hΦ, fun ε₁ ε₂ hε₁ hle f ↦ ?_⟩
    have hcomp : (Φ ε₁ hε₁).comp (PadicInt.EpsAnalytic.mono hle) = Φ ε₂ (hε₁.trans_le hle) :=
      epsAnalyticAction_unique
        (by rw [ContinuousAlgHom.comp_apply, PadicInt.EpsAnalytic.mono_idFun, hΦ ε₁ hε₁])
        (hΦ ε₂ (hε₁.trans_le hle))
    exact DFunLike.congr_fun hcomp f

theorem HasContinuousAction.hasLocallyAnalyticAction {T : V →L[R] V}
    (h : HasContinuousAction p T) : HasLocallyAnalyticAction p T :=
  (hasLocallyAnalyticAction_iff_forall_hasEpsAnalyticAction T).mpr fun _ hε ↦
    h.hasEpsAnalyticAction hε.le

theorem HasLocallyAnalyticAction.hasEpsAnalyticAction {T : V →L[R] V}
    (h : HasLocallyAnalyticAction p T) {ε : ℝ} (hε : 0 < ε) : HasEpsAnalyticAction p ε T :=
  (hasLocallyAnalyticAction_iff_forall_hasEpsAnalyticAction T).mp h ε hε

/-! #### Extension characterizations on complete ultrametric modules -/

section Complete

variable [IsUltrametricDist V] [CompleteSpace V]

/-- **Characterization of `ε`-analytic actions (`\label{thm:operator-extension}`)**: for `0 ≤ ε`,
`T` extends to an `ε`-analytic action iff `p ^ (-k * ε) * ‖mahlerPoly p T k‖` is bounded. -/
theorem hasEpsAnalyticAction_iff {ε : ℝ} (hε : 0 ≤ ε) (T : V →L[R] V) :
    HasEpsAnalyticAction p ε T ↔
      ∃ C : ℝ, ∀ k : ℕ, (p : ℝ) ^ (-(k : ℝ) * ε) * ‖mahlerPoly p T k‖ ≤ C := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  constructor
  · rintro ⟨Φ, hT⟩
    obtain ⟨C, _, hC⟩ :=
      TauCeti.NormedRing.IsTate.bound_of_continuous (R := R) Φ.toAlgHom.toLinearMap Φ.continuous
    refine ⟨C, fun k ↦ ?_⟩
    have hnorm := hC (PadicInt.EpsAnalytic.mahlerBasis p ε R k)
    change ‖Φ (PadicInt.EpsAnalytic.mahlerBasis p ε R k)‖ ≤
      C * ‖PadicInt.EpsAnalytic.mahlerBasis p ε R k‖ at hnorm
    rw [epsAnalyticAction_mahlerBasis Φ hT,
      PadicInt.EpsAnalytic.norm_mahlerBasis_of_normOneClass] at hnorm
    calc (p : ℝ) ^ (-(k : ℝ) * ε) * ‖mahlerPoly p T k‖
        ≤ C * ((p : ℝ) ^ (-(k : ℝ) * ε) * (p : ℝ) ^ ((k : ℝ) * ε)) := by
          have h1 := mul_le_mul_of_nonneg_left hnorm
            (Real.rpow_pos_of_pos hp0 (-(k : ℝ) * ε)).le
          linarith
      _ = C := by
          rw [← Real.rpow_add hp0, show -(k : ℝ) * ε + (k : ℝ) * ε = 0 by ring,
            Real.rpow_zero, mul_one]
  · rintro ⟨C, hC⟩
    have hC0 : 0 ≤ C := by
      have h0 := hC 0
      simp only [Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, one_mul] at h0
      exact (norm_nonneg _).trans h0
    have hterm_le (f : PadicInt.EpsAnalytic p ε R) (k : ℕ) :
        ‖f.mahlerCoeff k • mahlerPoly p T k‖ ≤
          ((p : ℝ) ^ ((k : ℝ) * ε) * ‖f.mahlerCoeff k‖) * C := by
      have hcancel : (p : ℝ) ^ ((k : ℝ) * ε) * (p : ℝ) ^ (-(k : ℝ) * ε) = 1 := by
        rw [← Real.rpow_add hp0, show (k : ℝ) * ε + -(k : ℝ) * ε = 0 by ring, Real.rpow_zero]
      calc ‖f.mahlerCoeff k • mahlerPoly p T k‖
          ≤ ‖f.mahlerCoeff k‖ * ‖mahlerPoly p T k‖ := ringOpNorm_smul_le _ _
        _ = ((p : ℝ) ^ ((k : ℝ) * ε) * ‖f.mahlerCoeff k‖) *
            ((p : ℝ) ^ (-(k : ℝ) * ε) * ‖mahlerPoly p T k‖) := by
            calc _ = ((p : ℝ) ^ ((k : ℝ) * ε) * (p : ℝ) ^ (-(k : ℝ) * ε)) *
                    (‖f.mahlerCoeff k‖ * ‖mahlerPoly p T k‖) := by rw [hcancel, one_mul]
              _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hC k) (by positivity)
    have hsumm (f : PadicInt.EpsAnalytic p ε R) :
        Summable fun k : ℕ ↦ f.mahlerCoeff k • mahlerPoly p T k := by
      apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      rw [Nat.cofinite_eq_atTop]
      refine squeeze_zero_norm (hterm_le f) ?_
      have hlim := f.isEpsAnalytic.mul_const C
      rw [zero_mul] at hlim
      exact hlim
    let ΦL : PadicInt.EpsAnalytic p ε R →L[R] (V →L[R] V) :=
      LinearMap.mkContinuous
        { toFun f := ∑' k : ℕ, f.mahlerCoeff k • mahlerPoly p T k
          map_add' f g := by
            simp only [PadicInt.EpsAnalytic.mahlerCoeff_add, add_smul]
            exact (hsumm f).tsum_add (hsumm g)
          map_smul' r f := by
            simp only [PadicInt.EpsAnalytic.mahlerCoeff_smul, smul_eq_mul, mul_smul,
              RingHom.id_apply]
            exact (hsumm f).tsum_const_smul r }
        C fun f ↦ IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
          (mul_nonneg hC0 (norm_nonneg f)) fun k ↦ (hterm_le f k).trans <| by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left
              (PadicInt.EpsAnalytic.weight_mul_norm_mahlerCoeff_le f k) hC0
    have hbasis (k : ℕ) : ΦL (PadicInt.EpsAnalytic.mahlerBasis p ε R k) = mahlerPoly p T k := by
      change ∑' n : ℕ, (PadicInt.EpsAnalytic.mahlerBasis p ε R k).mahlerCoeff n •
        mahlerPoly p T n = mahlerPoly p T k
      rw [tsum_eq_single k fun n hn ↦ by simp [hn]]; simp
    have hone : ΦL 1 = 1 := by
      rw [← PadicInt.EpsAnalytic.mahlerBasis_zero, hbasis, mahlerPoly_zero, one_def]
    have hmul_basis (m n : ℕ) :
        ΦL (PadicInt.EpsAnalytic.mahlerBasis p ε R m * PadicInt.EpsAnalytic.mahlerBasis p ε R n) =
        ΦL (PadicInt.EpsAnalytic.mahlerBasis p ε R m) *
        ΦL (PadicInt.EpsAnalytic.mahlerBasis p ε R n) := by
      rw [PadicInt.EpsAnalytic.mahlerBasis_mul_mahlerBasis, map_sum, hbasis, hbasis,
        _root_.ContinuousLinearMap.mul_def, mahlerPoly_comp_mahlerPoly]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_nsmul, hbasis]
    have hmul_left (n : ℕ) (f : PadicInt.EpsAnalytic p ε R) :
        ΦL (f * PadicInt.EpsAnalytic.mahlerBasis p ε R n) =
          ΦL f * ΦL (PadicInt.EpsAnalytic.mahlerBasis p ε R n) := by
      let mulR : PadicInt.EpsAnalytic p ε R →+ PadicInt.EpsAnalytic p ε R :=
        { toFun f := f * PadicInt.EpsAnalytic.mahlerBasis p ε R n
          map_zero' := zero_mul _
          map_add' _ _ := add_mul _ _ _ }
      let L₁ : PadicInt.EpsAnalytic p ε R →L[R] (V →L[R] V) :=
        { toFun f := ΦL (f * PadicInt.EpsAnalytic.mahlerBasis p ε R n)
          map_add' _ _ := by rw [add_mul, map_add]
          map_smul' _ _ := by simp
          cont := ΦL.continuous.comp <| AddMonoidHomClass.continuous_of_bound mulR
            ‖PadicInt.EpsAnalytic.mahlerBasis p ε R n‖ fun f ↦ by
              rw [mul_comm]; exact PadicInt.EpsAnalytic.norm_mul_le' hε f _ }
      let L₂ : PadicInt.EpsAnalytic p ε R →L[R] (V →L[R] V) :=
        { toFun f := ΦL f * ΦL (PadicInt.EpsAnalytic.mahlerBasis p ε R n)
          map_add' _ _ := by rw [map_add, add_mul]
          map_smul' _ _ := by simp
          cont := ΦL.continuous.mul continuous_const }
      have hL : L₁ = L₂ :=
        PadicInt.EpsAnalytic.continuousLinearMap_ext_mahlerBasis fun m ↦ hmul_basis m n
      exact DFunLike.congr_fun hL f
    have hmul (f g : PadicInt.EpsAnalytic p ε R) : ΦL (f * g) = ΦL f * ΦL g := by
      let mulL : PadicInt.EpsAnalytic p ε R →+ PadicInt.EpsAnalytic p ε R :=
        { toFun g := f * g
          map_zero' := mul_zero _
          map_add' _ _ := mul_add _ _ _ }
      let R₁ : PadicInt.EpsAnalytic p ε R →L[R] (V →L[R] V) :=
        { toFun g := ΦL (f * g)
          map_add' _ _ := by rw [mul_add, map_add]
          map_smul' _ _ := by simp
          cont := ΦL.continuous.comp <| AddMonoidHomClass.continuous_of_bound mulL
            ‖f‖ fun g ↦ PadicInt.EpsAnalytic.norm_mul_le' hε f g }
      let R₂ : PadicInt.EpsAnalytic p ε R →L[R] (V →L[R] V) :=
        { toFun g := ΦL f * ΦL g
          map_add' _ _ := by rw [map_add, mul_add]
          map_smul' _ _ := by simp
          cont := continuous_const.mul ΦL.continuous }
      have hR : R₁ = R₂ :=
        PadicInt.EpsAnalytic.continuousLinearMap_ext_mahlerBasis fun n ↦ hmul_left n f
      exact DFunLike.congr_fun hR g
    refine ⟨{ toFun := ΦL, map_one' := hone, map_mul' := hmul, map_zero' := map_zero ΦL
              map_add' := map_add ΦL
              commutes' r := by
                rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hone]
              cont := ΦL.continuous }, ?_⟩
    simpa [PadicInt.EpsAnalytic.idFun_def, mahlerPoly_one] using hbasis 1

/-- **Characterization of continuous actions (`\label{thm:operator-extension}`)**: `T` extends
to a continuous action iff `‖mahlerPoly p T k‖` is uniformly bounded in `k`. -/
theorem hasContinuousAction_iff (T : V →L[R] V) :
    HasContinuousAction p T ↔ ∃ C : ℝ, ∀ k : ℕ, ‖mahlerPoly p T k‖ ≤ C := by
  have h0 : HasContinuousAction p T ↔ HasEpsAnalyticAction p 0 T :=
    ⟨fun ⟨Φ, hT⟩ ↦ ⟨Φ.comp (PadicInt.EpsAnalytic.toContinuousMapZero p R), by simpa using hT⟩,
     fun ⟨Φ, hT⟩ ↦ ⟨Φ.comp (PadicInt.EpsAnalytic.ofContinuousMapZero p R), by simpa using hT⟩⟩
  simpa using h0.trans (hasEpsAnalyticAction_iff le_rfl T)

/-- **Characterization of locally analytic actions (`\label{thm:operator-extension}`)**: `T`
extends to a locally analytic action iff for every `ε > 0`, `p ^ (-k * ε) * ‖mahlerPoly p T k‖`
is uniformly bounded in `k`. -/
theorem hasLocallyAnalyticAction_iff (T : V →L[R] V) :
    HasLocallyAnalyticAction p T ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k : ℕ, (p : ℝ) ^ (-(k : ℝ) * ε) * ‖mahlerPoly p T k‖ ≤ C := by
  rw [hasLocallyAnalyticAction_iff_forall_hasEpsAnalyticAction]
  exact forall₂_congr fun _ hε ↦ hasEpsAnalyticAction_iff hε.le T

end Complete

end PaperLib.ContinuousLinearMap

end OperatorActions

/-! ### Section 2: Colimit uniqueness for filtered direct limits -/

section ColimitUniqueness

open PadicInt

namespace PaperLib.PadicInt

private lemma directLimit_of_injective {R ι : Type*} [CommRing R] [DecidableEq ι] [Preorder ι]
    [IsDirectedOrder ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    {f : ∀ i j, i ≤ j → V i →ₗ[R] V j} [DirectedSystem V (fun i j h ↦ f i j h)]
    (hf_inj : ∀ i j (h : i ≤ j), Function.Injective (f i j h)) (i : ι) :
    Function.Injective (Module.DirectLimit.of R ι V (fun i j h ↦ f i j h) i) := fun _ _ hxy ↦ by
  obtain ⟨k, hik, hfx⟩ := Module.DirectLimit.exists_eq_of_of_eq hxy
  exact hf_inj i k hik hfx

variable {p : ℕ} [Fact p.Prime] {ε : ℝ}
variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [Algebra ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
variable {ι : Type*} [DecidableEq ι] [Preorder ι] [IsDirectedOrder ι]
variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [∀ i, TopologicalSpace (V i)] [∀ i, T2Space (V i)]
variable {f : ∀ i j, i ≤ j → V i →ₗ[R] V j} [DirectedSystem V (fun i j h ↦ f i j h)]

/-- Core colimit uniqueness: two maps from `EpsAnalytic p ε R` into a directed limit of Hausdorff
topological `R`-modules with injective continuous transitions that each factor continuously through
some stage and agree on all polynomial functions are equal. -/
theorem directLimit_epsAnalytic_eq_of_ofPolynomial
    (hf_inj : ∀ i j (h : i ≤ j), Function.Injective (f i j h))
    (hf_cont : ∀ i j (h : i ≤ j), Continuous (f i j h))
    {Φ Ψ : EpsAnalytic p ε R → Module.DirectLimit V (fun i j h ↦ f i j h)}
    (hΦ : ∃ (i : ι) (φ : EpsAnalytic p ε R → V i),
      Continuous φ ∧ ∀ g, Φ g = Module.DirectLimit.of R ι V (fun i j h ↦ f i j h) i (φ g))
    (hΨ : ∃ (i : ι) (ψ : EpsAnalytic p ε R → V i),
      Continuous ψ ∧ ∀ g, Ψ g = Module.DirectLimit.of R ι V (fun i j h ↦ f i j h) i (ψ g))
    (hpoly : ∀ P : Polynomial R,
      Φ (EpsAnalytic.ofPolynomial p ε R P) = Ψ (EpsAnalytic.ofPolynomial p ε R P)) :
    Φ = Ψ := by
  obtain ⟨i₁, φ, hφ_cont, hφ⟩ := hΦ
  obtain ⟨i₂, ψ, hψ_cont, hψ⟩ := hΨ
  obtain ⟨k, h₁, h₂⟩ := directed_of (· ≤ ·) i₁ i₂
  let φ' : EpsAnalytic p ε R → V k := fun g ↦ f i₁ k h₁ (φ g)
  let ψ' : EpsAnalytic p ε R → V k := fun g ↦ f i₂ k h₂ (ψ g)
  have hφ'_eq (g) : Φ g = Module.DirectLimit.of R ι V (fun i j h ↦ f i j h) k (φ' g) := by
    rw [hφ g, ← Module.DirectLimit.of_f (G := V) (f := fun i j h ↦ f i j h) (hij := h₁)]
  have hψ'_eq (g) : Ψ g = Module.DirectLimit.of R ι V (fun i j h ↦ f i j h) k (ψ' g) := by
    rw [hψ g, ← Module.DirectLimit.of_f (G := V) (f := fun i j h ↦ f i j h) (hij := h₂)]
  have heq : φ' = ψ' := EpsAnalytic.denseRange_ofPolynomial.equalizer
    ((hf_cont i₁ k h₁).comp hφ_cont) ((hf_cont i₂ k h₂).comp hψ_cont)
    (funext fun P ↦ directLimit_of_injective hf_inj k (by
      dsimp only [Function.comp_apply]
      rw [← hφ'_eq, ← hψ'_eq, hpoly P]))
  ext g; rw [hφ'_eq g, hψ'_eq g, heq]

/-- **Colimit uniqueness, stage form (`\label{lem:colimit-action-uniqueness}`)**. -/
theorem directLimit_epsAnalyticAction_stage_unique
    (hf_inj : ∀ i j (h : i ≤ j), Function.Injective (f i j h))
    (hf_cont : ∀ i j (h : i ≤ j), Continuous (f i j h)) {j : ι}
    {Φ Ψ : EpsAnalytic p ε R →ₗ[R] (V j →ₗ[R] Module.DirectLimit V (fun i j h ↦ f i j h))}
    (hΦ : ∀ v : V j, ∃ (i : ι) (φ : EpsAnalytic p ε R → V i),
      Continuous φ ∧ ∀ g, Φ g v = Module.DirectLimit.of R ι V (fun i j h ↦ f i j h) i (φ g))
    (hΨ : ∀ v : V j, ∃ (i : ι) (ψ : EpsAnalytic p ε R → V i),
      Continuous ψ ∧ ∀ g, Ψ g v = Module.DirectLimit.of R ι V (fun i j h ↦ f i j h) i (ψ g))
    (hpoly : ∀ P : Polynomial R,
      Φ (EpsAnalytic.ofPolynomial p ε R P) = Ψ (EpsAnalytic.ofPolynomial p ε R P)) :
    Φ = Ψ :=
  LinearMap.ext fun g ↦ LinearMap.ext fun v ↦
    congrFun (directLimit_epsAnalytic_eq_of_ofPolynomial (p := p) (ε := ε) (R := R)
      hf_inj hf_cont (hΦ v) (hΨ v) fun P ↦ by rw [hpoly P]) g

/-- **Colimit uniqueness, `ε`-analytic form (`\label{lem:colimit-action-uniqueness}`)**. -/
theorem directLimit_epsAnalyticAction_unique
    (hf_inj : ∀ i j (h : i ≤ j), Function.Injective (f i j h))
    (hf_cont : ∀ i j (h : i ≤ j), Continuous (f i j h))
    {Φ Ψ : EpsAnalytic p ε R →ₐ[R] Module.End R (Module.DirectLimit V (fun i j h ↦ f i j h))}
    (hΦ : ∀ v, ∃ (i : ι) (φ : EpsAnalytic p ε R → V i),
      Continuous φ ∧ ∀ g, Φ g v = Module.DirectLimit.of R ι V (fun i j h ↦ f i j h) i (φ g))
    (hΨ : ∀ v, ∃ (i : ι) (ψ : EpsAnalytic p ε R → V i),
      Continuous ψ ∧ ∀ g, Ψ g v = Module.DirectLimit.of R ι V (fun i j h ↦ f i j h) i (ψ g))
    (hid : Φ (EpsAnalytic.idFun p ε R) = Ψ (EpsAnalytic.idFun p ε R)) :
    Φ = Ψ :=
  AlgHom.ext fun g ↦ LinearMap.ext fun v ↦
    congrFun (directLimit_epsAnalytic_eq_of_ofPolynomial (p := p) (ε := ε) (R := R)
      hf_inj hf_cont (hΦ v) (hΨ v) fun P ↦ by
        have hP : Φ (EpsAnalytic.ofPolynomial p ε R P) = Ψ (EpsAnalytic.ofPolynomial p ε R P) := by
          rw [EpsAnalytic.ofPolynomial_def, ← Polynomial.aeval_algHom_apply Φ,
            ← Polynomial.aeval_algHom_apply Ψ, hid]
        rw [hP]) g

/-- **Colimit uniqueness, locally analytic form (`\label{lem:colimit-action-uniqueness}`)**. -/
theorem directLimit_locallyAnalyticAction_unique
    (hf_inj : ∀ i j (h : i ≤ j), Function.Injective (f i j h))
    (hf_cont : ∀ i j (h : i ≤ j), Continuous (f i j h))
    {Φ Ψ : ∀ (ε : ℝ) (_ : 0 < ε),
      EpsAnalytic p ε R →ₐ[R] Module.End R (Module.DirectLimit V (fun i j h ↦ f i j h))}
    (hΦ : ∀ ε (hε : 0 < ε) v, ∃ (i : ι) (φ : EpsAnalytic p ε R → V i), Continuous φ ∧
      ∀ g, Φ ε hε g v = Module.DirectLimit.of R ι V (fun i j h ↦ f i j h) i (φ g))
    (hΨ : ∀ ε (hε : 0 < ε) v, ∃ (i : ι) (ψ : EpsAnalytic p ε R → V i), Continuous ψ ∧
      ∀ g, Ψ ε hε g v = Module.DirectLimit.of R ι V (fun i j h ↦ f i j h) i (ψ g))
    (hid : ∀ ε (hε : 0 < ε),
      Φ ε hε (EpsAnalytic.idFun p ε R) = Ψ ε hε (EpsAnalytic.idFun p ε R)) :
    ∀ ε (hε : 0 < ε), Φ ε hε = Ψ ε hε := fun ε hε ↦
  directLimit_epsAnalyticAction_unique hf_inj hf_cont (hΦ ε hε) (hΨ ε hε) (hid ε hε)

end PaperLib.PadicInt

end ColimitUniqueness

/-! ### Section 3: Perturbation stability of locally analytic actions -/

section Perturbation

namespace PaperLib.Padic

/-- Truncated Legendre valuation `∑_{s=1}^H ⌊n / p^s⌋` approximating `v_p(n!)` up to height `H`. -/
def padicTruncVal (p H n : ℕ) : ℕ :=
  ∑ s ∈ Finset.Ico 1 (H + 1), n / p ^ s

/-- Definitional expansion of `PaperLib.Padic.padicTruncVal`. -/
theorem padicTruncVal_def (p H n : ℕ) :
    padicTruncVal p H n = ∑ s ∈ Finset.Ico 1 (H + 1), n / p ^ s := by rfl

/-- At truncation height `0`, the truncated Legendre valuation vanishes. -/
@[simp]
theorem padicTruncVal_zero_height (p n : ℕ) : padicTruncVal p 0 n = 0 := by
  simp [padicTruncVal_def]

/-- The truncated Legendre valuation of `0` is `0`. -/
@[simp]
theorem padicTruncVal_zero (p H : ℕ) : padicTruncVal p H 0 = 0 := by
  simp [padicTruncVal_def]

/-- For prime `p`, the truncated Legendre valuation of `1` is `0`. -/
theorem padicTruncVal_one {p : ℕ} [hp : Fact p.Prime] (H : ℕ) : padicTruncVal p H 1 = 0 := by
  rw [padicTruncVal_def]
  refine Finset.sum_eq_zero fun s hs ↦ Nat.div_eq_of_lt ?_
  rw [Finset.mem_Ico] at hs
  exact one_lt_pow₀ hp.out.one_lt (by omega)

/-- Exact truncated Legendre decomposition `v_p(n!) = padicTruncVal p H n + v_p(⌊n / p^H⌋!)`. -/
theorem multiplicity_factorial_eq_padicTruncVal_add (p : ℕ) [Fact p.Prime] (H n : ℕ) :
    multiplicity p n.factorial = padicTruncVal p H n + multiplicity p (n / p ^ H).factorial := by
  induction H with
  | zero => simp [padicTruncVal_def]
  | succ H ih =>
    rw [padicTruncVal_def, Finset.sum_Ico_succ_top (by omega : 1 ≤ H + 1)]
    change multiplicity p n.factorial = (padicTruncVal p H n + n / p ^ (H + 1)) +
      multiplicity p (n / p ^ (H + 1)).factorial
    rw [ih, add_assoc]
    congr 1
    have hdiv : n / p ^ (H + 1) = (n / p ^ H) / p := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv, add_comm, ← multiplicity_factorial_mul (p := p) ((n / p ^ H) / p),
      multiplicity_mul_div_factorial (p := p) (n / p ^ H)]

/-- The truncated Legendre valuation is a lower bound for `v_p(n!)`. -/
theorem padicTruncVal_le_multiplicity_factorial (p : ℕ) [Fact p.Prime] (H n : ℕ) :
    padicTruncVal p H n ≤ multiplicity p n.factorial := by
  rw [multiplicity_factorial_eq_padicTruncVal_add p H n]
  exact Nat.le_add_right _ _

private lemma mul_multiplicity_factorial_le (p m : ℕ) [hp : Fact p.Prime] :
    (p - 1) * multiplicity p m.factorial ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hrec : multiplicity p m.factorial = m / p + multiplicity p (m / p).factorial := by
        rw [add_comm, ← multiplicity_factorial_mul (p := p) (m / p),
          multiplicity_mul_div_factorial (p := p) m]
      have hih := ih (m / p) (Nat.div_lt_self hm hp.out.one_lt)
      calc (p - 1) * multiplicity p m.factorial
          = (p - 1) * (m / p) + (p - 1) * multiplicity p (m / p).factorial := by
            rw [hrec, mul_add]
        _ ≤ (p - 1) * (m / p) + m / p := Nat.add_le_add_left hih _
        _ = p * (m / p) := by zify [hp.out.one_le]; ring
        _ ≤ m := Nat.mul_div_le m p

/-- Geometric-tail upper bound `v_p(n!) ≤ padicTruncVal p H n + n / (p^H (p - 1))`. -/
theorem multiplicity_factorial_le_padicTruncVal_add_div (p : ℕ) [hp : Fact p.Prime] (H n : ℕ) :
    (multiplicity p n.factorial : ℝ) ≤
      padicTruncVal p H n + (n : ℝ) / ((p : ℝ) ^ H * ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have h1 : ((p : ℝ) - 1) * (multiplicity p (n / p ^ H).factorial : ℝ) ≤
      ((n / p ^ H : ℕ) : ℝ) := by
    have h' : ((p - 1 : ℕ) : ℝ) * (multiplicity p (n / p ^ H).factorial : ℝ) ≤
        ((n / p ^ H : ℕ) : ℝ) := by
      exact_mod_cast mul_multiplicity_factorial_le p (n / p ^ H)
    rwa [Nat.cast_sub hp.out.one_le, Nat.cast_one] at h'
  have h2 : ((n / p ^ H : ℕ) : ℝ) * (p : ℝ) ^ H ≤ (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self n (p ^ H)
  have htail : (multiplicity p (n / p ^ H).factorial : ℝ) ≤
      (n : ℝ) / ((p : ℝ) ^ H * ((p : ℝ) - 1)) := by
    rw [le_div_iff₀ (mul_pos (pow_pos hp0 H) (sub_pos.mpr hp1))]
    calc (multiplicity p (n / p ^ H).factorial : ℝ) * ((p : ℝ) ^ H * ((p : ℝ) - 1))
        = (((p : ℝ) - 1) * (multiplicity p (n / p ^ H).factorial : ℝ)) * (p : ℝ) ^ H := by ring
      _ ≤ ((n / p ^ H : ℕ) : ℝ) * (p : ℝ) ^ H :=
          mul_le_mul_of_nonneg_right h1 (pow_pos hp0 H).le
      _ ≤ (n : ℝ) := h2
  rw [multiplicity_factorial_eq_padicTruncVal_add p H n, Nat.cast_add]
  exact add_le_add le_rfl htail

/-- Coarse integer upper bound `v_p(n!) ≤ padicTruncVal p H n + ⌊n / p^H⌋`. -/
theorem multiplicity_factorial_le_padicTruncVal_add (p : ℕ) [Fact p.Prime] (H n : ℕ) :
    multiplicity p n.factorial ≤ padicTruncVal p H n + n / p ^ H := by
  rw [multiplicity_factorial_eq_padicTruncVal_add p H n]
  exact Nat.add_le_add_left (multiplicity_factorial_le p _) _

/-- Subadditivity of `padicTruncVal p H` up to an additive error of at most `H`. -/
theorem padicTruncVal_add_le (p : ℕ) [hp : Fact p.Prime] (H a c : ℕ) :
    padicTruncVal p H (a + c) ≤ padicTruncVal p H a + padicTruncVal p H c + H := by
  rw [padicTruncVal_def, padicTruncVal_def, padicTruncVal_def, ← Finset.sum_add_distrib]
  have hle : ∑ s ∈ Finset.Ico 1 (H + 1), (a + c) / p ^ s ≤
      ∑ s ∈ Finset.Ico 1 (H + 1), (a / p ^ s + c / p ^ s + 1) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hq : 0 < p ^ s := pow_pos hp.out.pos s
    have ha : a < p ^ s * (a / p ^ s + 1) := Nat.lt_mul_div_succ a hq
    have hc : c < p ^ s * (c / p ^ s + 1) := Nat.lt_mul_div_succ c hq
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith))
  simpa [Finset.sum_add_distrib] using hle

/-- Iterated subadditivity of `padicTruncVal p H` over a finite sum. -/
theorem padicTruncVal_sum_le {ι : Type*} (p : ℕ) [Fact p.Prime] (H : ℕ) (s : Finset ι)
    (k : ι → ℕ) :
    padicTruncVal p H (∑ i ∈ s, k i) ≤
      (∑ i ∈ s, padicTruncVal p H (k i)) + H * (s.card - 1) := by
  by_cases hs : s.Nonempty
  · induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simp
    | cons a s ha hs ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Finset.card_cons]
      have hcard : 1 ≤ s.card := hs.card_pos
      calc padicTruncVal p H (k a + ∑ i ∈ s, k i)
          ≤ padicTruncVal p H (k a) + padicTruncVal p H (∑ i ∈ s, k i) + H :=
            padicTruncVal_add_le p H _ _
        _ ≤ padicTruncVal p H (k a) + ((∑ i ∈ s, padicTruncVal p H (k i)) + H * (s.card - 1)) +
              H := by gcongr
        _ = (padicTruncVal p H (k a) + ∑ i ∈ s, padicTruncVal p H (k i)) +
              H * (s.card + 1 - 1) := by
            have h1 : H * (s.card - 1) + H = H * (s.card + 1 - 1) := by
              rw [Nat.add_sub_cancel]
              calc H * (s.card - 1) + H = H * (s.card - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
                _ = H * s.card := by rw [Nat.sub_add_cancel hcard]
            omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- Additive factorial valuation identity for multinomial coefficients. -/
theorem multiplicity_multinomial_add {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι)
    (k : ι → ℕ) :
    multiplicity p (Nat.multinomial s k) + ∑ i ∈ s, multiplicity p (k i).factorial =
      multiplicity p (∑ i ∈ s, k i).factorial := by
  have hprod_ne : ∀ t : Finset ι, ∏ i ∈ t, (k i).factorial ≠ 0 := fun t ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (k i).factorial_ne_zero
  have hprod_mult : ∀ t : Finset ι,
      multiplicity p (∏ i ∈ t, (k i).factorial) = ∑ i ∈ t, multiplicity p (k i).factorial := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons,
        Nat.multiplicity_mul (k a).factorial_ne_zero (hprod_ne t), ih]
  rw [← Nat.multinomial_spec s k,
    Nat.multiplicity_mul (hprod_ne s) (Nat.multinomial_pos s k).ne', hprod_mult, add_comm]

/-- **Multinomial `p`-adic valuation bound (`\label{lem:multinomial-padic-bound}`)**:
`v_p(multinomial s k) ≤ H * (s.card - 1) + (∑ i ∈ s, k i) / (p^H (p - 1))`. -/
theorem multiplicity_multinomial_le {ι : Type*} (p : ℕ) [hp : Fact p.Prime] (H : ℕ)
    (s : Finset ι) (k : ι → ℕ) :
    (multiplicity p (Nat.multinomial s k) : ℝ) ≤
      ((H * (s.card - 1) : ℕ) : ℝ) +
        ((∑ i ∈ s, k i : ℕ) : ℝ) / ((p : ℝ) ^ H * ((p : ℝ) - 1)) := by
  have hadd : (multiplicity p (Nat.multinomial s k) : ℝ) +
      ∑ i ∈ s, (multiplicity p (k i).factorial : ℝ) =
      (multiplicity p (∑ i ∈ s, k i).factorial : ℝ) := by
    exact_mod_cast multiplicity_multinomial_add p s k
  have hsum_le : (padicTruncVal p H (∑ i ∈ s, k i) : ℝ) ≤
      (∑ i ∈ s, (padicTruncVal p H (k i) : ℝ)) + ((H * (s.card - 1) : ℕ) : ℝ) := by
    exact_mod_cast padicTruncVal_sum_le p H s k
  have hterm_le : ∑ i ∈ s, (padicTruncVal p H (k i) : ℝ) ≤
      ∑ i ∈ s, (multiplicity p (k i).factorial : ℝ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact_mod_cast padicTruncVal_le_multiplicity_factorial p H (k i)
  have htop := multiplicity_factorial_le_padicTruncVal_add_div p H (∑ i ∈ s, k i)
  linarith

/-- **Factorial-quotient `p`-adic valuation bound (`\label{lem:multinomial-padic-bound}`)**:
if `∑ i ∈ s, k i + b = n`, then
`v_p(n!) - ∑ i ∈ s, v_p((k i)!) - v_p(b!) ≤ H * s.card + n / (p^H (p - 1))`. -/
theorem multiplicity_factorial_sub_sum_sub_le {ι : Type*} (p : ℕ) [hp : Fact p.Prime] (H : ℕ)
    (s : Finset ι) (k : ι → ℕ) (b n : ℕ) (hsum : (∑ i ∈ s, k i) + b = n) :
    (multiplicity p n.factorial : ℝ) - (∑ i ∈ s, (multiplicity p (k i).factorial : ℝ)) -
        (multiplicity p b.factorial : ℝ) ≤
      ((H * s.card : ℕ) : ℝ) + (n : ℝ) / ((p : ℝ) ^ H * ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.sum_empty, zero_add] at hsum
    subst hsum
    simp only [Finset.sum_empty, sub_zero, sub_self, Finset.card_empty, mul_zero, Nat.cast_zero,
      zero_add]
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_pos hp0 H).le (sub_pos.mpr hp1).le)
  · have htr : padicTruncVal p H n ≤
        (∑ i ∈ s, padicTruncVal p H (k i)) + padicTruncVal p H b + H * s.card := by
      have h1 : padicTruncVal p H n ≤
          padicTruncVal p H (∑ i ∈ s, k i) + padicTruncVal p H b + H := by
        rw [← hsum]; exact padicTruncVal_add_le p H (∑ i ∈ s, k i) b
      have h2 := padicTruncVal_sum_le p H s k
      have hcard : 1 ≤ s.card := hs.card_pos
      have hH : H * (s.card - 1) + H = H * s.card := by
        calc H * (s.card - 1) + H = H * (s.card - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = H * s.card := by rw [Nat.sub_add_cancel hcard]
      omega
    have htr' : (padicTruncVal p H n : ℝ) ≤
        (∑ i ∈ s, (padicTruncVal p H (k i) : ℝ)) + (padicTruncVal p H b : ℝ) +
          ((H * s.card : ℕ) : ℝ) := by
      exact_mod_cast htr
    have hterm_le : ∑ i ∈ s, (padicTruncVal p H (k i) : ℝ) ≤
        ∑ i ∈ s, (multiplicity p (k i).factorial : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact_mod_cast padicTruncVal_le_multiplicity_factorial p H (k i)
    have hb_le : (padicTruncVal p H b : ℝ) ≤ (multiplicity p b.factorial : ℝ) := by
      exact_mod_cast padicTruncVal_le_multiplicity_factorial p H b
    have htop := multiplicity_factorial_le_padicTruncVal_add_div p H n
    linarith

end PaperLib.Padic

open scoped TauCeti.RingOpNorm
open ContinuousLinearMap
open PaperLib.Padic

namespace PaperLib.ContinuousLinearMap

private lemma padicTruncVal_add_one_add_le (p : ℕ) [hp : Fact p.Prime] (H m₁ m₂ : ℕ) :
    padicTruncVal p H (m₁ + 1 + m₂) ≤ padicTruncVal p H m₁ + padicTruncVal p H m₂ + 2 * H := by
  calc padicTruncVal p H (m₁ + 1 + m₂)
      = padicTruncVal p H (m₁ + (1 + m₂)) := by rw [add_assoc]
    _ ≤ padicTruncVal p H m₁ + padicTruncVal p H (1 + m₂) + H :=
        padicTruncVal_add_le p H m₁ (1 + m₂)
    _ ≤ padicTruncVal p H m₁ + (padicTruncVal p H 1 + padicTruncVal p H m₂ + H) + H := by
        gcongr
        exact padicTruncVal_add_le p H 1 m₂
    _ = padicTruncVal p H m₁ + padicTruncVal p H m₂ + 2 * H := by
        rw [padicTruncVal_one (p := p) H]; omega

private def seqProd {A : Type*} [Ring A] (a : ℕ → A) (i : ℕ) : ℕ → A
  | 0 => 1
  | m + 1 => seqProd a i m * a (i + m)

private def wordProd {A : Type*} [Ring A] (f g : ℕ → A) (i : ℕ) : ℕ → (ℕ → Bool) → A
  | 0, _ => 1
  | m + 1, w => wordProd f g i m w * if w (i + m) then f (i + m) else g (i + m)

private def falseCount (w : ℕ → Bool) (i m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, if w (i + j) = false then 1 else 0

private lemma wordProd_add {A : Type*} [Ring A] (f g : ℕ → A) (i k d : ℕ) (w : ℕ → Bool) :
    wordProd f g i (k + d) w = wordProd f g i k w * wordProd f g (i + k) d w := by
  induction d with
  | zero => simp [wordProd]
  | succ d ih => rw [← add_assoc, wordProd, ih, wordProd, mul_assoc, add_assoc]

private lemma wordProd_congr {A : Type*} [Ring A] (f g : ℕ → A) (i m : ℕ)
    (w₁ w₂ : ℕ → Bool) (h : ∀ j < m, w₁ (i + j) = w₂ (i + j)) :
    wordProd f g i m w₁ = wordProd f g i m w₂ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [wordProd, wordProd, ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h m (Nat.lt_succ_self m)]

private lemma wordProd_eq_seqProd {A : Type*} [Ring A] (f g : ℕ → A) (i m : ℕ)
    (w : ℕ → Bool) (h : ∀ j < m, w (i + j) = true) :
    wordProd f g i m w = seqProd f i m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [wordProd, seqProd, ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj),
      h m (Nat.lt_succ_self m), ite_eq_left rfl]

private lemma falseCount_add (w : ℕ → Bool) (i k d : ℕ) :
    falseCount w i (k + d) = falseCount w i k + falseCount w (i + k) d := by
  simp only [falseCount, Finset.sum_range_add, add_assoc]

private lemma eq_true_of_falseCount_eq_zero (w : ℕ → Bool) (i m : ℕ)
    (h : falseCount w i m = 0) : ∀ j < m, w (i + j) = true := by
  intro j hj
  have hsum : ∑ x ∈ Finset.range m, (if w (i + x) = false then 1 else 0) = 0 := h
  rw [Finset.sum_eq_zero_iff] at hsum
  have hj0 := hsum j (Finset.mem_range.mpr hj)
  cases hwij : w (i + j) with
  | true => rfl
  | false => simp [hwij] at hj0

private lemma exists_first_false_of_falseCount_ne_zero (w : ℕ → Bool) (i m : ℕ)
    (h : falseCount w i m ≠ 0) : ∃ k < m, w (i + k) = false ∧ ∀ j < k, w (i + j) = true := by
  let S := (Finset.range m).filter (fun j ↦ w (i + j) = false)
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    exact h (Finset.sum_eq_zero fun j hj ↦ ite_eq_right (hne hj))
  have hmin_lt : S.min' hS < m := Finset.mem_range.mp (Finset.mem_filter.mp (S.min'_mem hS)).1
  refine ⟨S.min' hS, hmin_lt, (Finset.mem_filter.mp (S.min'_mem hS)).2, fun j hj ↦ ?_⟩
  have hmem : j ∈ Finset.range m := Finset.mem_range.mpr (hj.trans hmin_lt)
  have hnot : j ∉ S := fun hjs ↦ Nat.not_lt_of_ge (S.min'_le j hjs) hj
  rw [Finset.mem_filter, not_and] at hnot
  cases hwij : w (i + j) with
  | true => rfl
  | false => exact absurd hwij (hnot hmem)

private lemma seqProd_add_eq_sum {A : Type*} [Ring A] (f g : ℕ → A) (i m : ℕ) :
    seqProd (fun j ↦ f j + g j) i m =
      ∑ u : Fin m → Bool,
        wordProd f g i m (fun n ↦ if h : n - i < m then u ⟨n - i, h⟩ else true) := by
  induction m with
  | zero => simp [seqProd, wordProd]
  | succ m ih =>
    rw [seqProd, ih, Finset.sum_mul]
    let e : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
      { toFun p := Fin.snoc (α := fun _ ↦ Bool) p.1 p.2
        invFun u := (fun j ↦ u j.castSucc, u (Fin.last m))
        left_inv p := by ext <;> simp
        right_inv u := by
          ext j
          refine Fin.lastCases ?_ ?_ j <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcongr (b : Bool) :
        wordProd f g i (m + 1)
          (fun n ↦ if h : n - i < m + 1 then e (u, b) ⟨n - i, h⟩ else true) =
        wordProd f g i m (fun n ↦ if h : n - i < m then u ⟨n - i, h⟩ else true) *
          (if b then f (i + m) else g (i + m)) := by
      rw [wordProd]
      congr 1
      · refine wordProd_congr f g i m _ _ fun j hj ↦ ?_
        have h1 : i + j - i < m + 1 := by omega
        have h2 : i + j - i < m := by omega
        rw [dite_eq_left h1, dite_eq_left h2]
        have hidx : (⟨i + j - i, h1⟩ : Fin (m + 1)) = (⟨j, hj⟩ : Fin m).castSucc := by
          ext; simp
        have hidx2 : (⟨i + j - i, h2⟩ : Fin m) = ⟨j, hj⟩ := by ext; simp
        change Fin.snoc (α := fun _ ↦ Bool) u b ⟨i + j - i, h1⟩ = u ⟨i + j - i, h2⟩
        rw [hidx, hidx2, Fin.snoc_castSucc]
      · have h1 : i + m - i < m + 1 := by omega
        rw [dite_eq_left h1]
        have hidx : (⟨i + m - i, h1⟩ : Fin (m + 1)) = Fin.last m := by
          ext; simp
        have hsnoc : e (u, b) ⟨i + m - i, h1⟩ = b := by
          change Fin.snoc (α := fun _ ↦ Bool) u b ⟨i + m - i, h1⟩ = b
          rw [hidx, Fin.snoc_last]
        rw [hsnoc]
    rw [hcongr true, hcongr false, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, ← mul_add]

private lemma seqProd_eq_aeval_descPochhammer {R V : Type*}
    [CommRing R] [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [Module R V] [ContinuousConstSMul R V] (T : V →L[R] V) (i m : ℕ) :
    seqProd (fun j ↦ T - (j : R) • _root_.ContinuousLinearMap.id R V) i m =
      Polynomial.aeval (T - (i : R) • _root_.ContinuousLinearMap.id R V) (descPochhammer R m) := by
  induction m with
  | zero => simp [seqProd]
  | succ m ih =>
    rw [seqProd, ih, descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X, map_natCast]
    congr 1
    have hm : (m : V →L[R] V) = (m : R) • _root_.ContinuousLinearMap.id R V := by
      ext v; simp [Nat.cast_smul_eq_nsmul]
    rw [hm, sub_sub, ← add_smul, ← Nat.cast_add]

variable {p : ℕ} [hp : Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [NormedAlgebra ℚ_[p] R]
  [IsScalarTower ℤ_[p] ℚ_[p] R] [TauCeti.NormedRing.IsTate R]
variable {V : Type*} [NormedAddCommGroup V] [Module R V] [IsBoundedSMul R V]
  [IsUltrametricDist V]

private lemma norm_seqProd_le {T₁ : V →L[R] V} {C ε₁ : ℝ} (hC : 0 ≤ C) (hε₁ : 0 ≤ ε₁)
    (hT₁ : ∀ n : ℕ, (p : ℝ) ^ (-(n : ℝ) * ε₁) * ‖mahlerPoly p T₁ n‖ ≤ C) (H i m : ℕ) :
    ‖seqProd (fun j ↦ T₁ - (j : R) • _root_.ContinuousLinearMap.id R V) i m‖ ≤
      C * (p : ℝ) ^ (-(padicTruncVal p H m : ℤ)) * (p : ℝ) ^ ((m : ℝ) * ε₁) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [seqProd_eq_aeval_descPochhammer, ← factorial_smul_mahlerPoly (p := p)]
  have hsmul : m.factorial • mahlerPoly p (T₁ - (i : R) • _root_.ContinuousLinearMap.id R V) m =
      algebraMap ℚ_[p] R (m.factorial : ℚ_[p]) •
        mahlerPoly p (T₁ - (i : R) • _root_.ContinuousLinearMap.id R V) m := by
    rw [← Nat.cast_smul_eq_nsmul R, ← map_natCast (algebraMap ℚ_[p] R)]
  rw [hsmul]
  have h1 := ringOpNorm_smul_le (algebraMap ℚ_[p] R (m.factorial : ℚ_[p]))
    (mahlerPoly p (T₁ - (i : R) • _root_.ContinuousLinearMap.id R V) m)
  rw [norm_algebraMap'] at h1
  have hfac_ne : (m.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hfac_norm : ‖(m.factorial : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(padicTruncVal p H m : ℤ)) := by
    rw [_root_.Padic.norm_eq_zpow_neg_valuation hfac_ne, _root_.Padic.valuation_natCast]
    exact zpow_le_zpow_right₀ hp1
      (neg_le_neg (Int.ofNat_le.mpr (padicTruncVal_le_multiplicity_factorial p H m)))
  have hmp_norm : ‖mahlerPoly p (T₁ - (i : R) • _root_.ContinuousLinearMap.id R V) m‖ ≤
      C * (p : ℝ) ^ ((m : ℝ) * ε₁) := by
    have hshift := norm_mahlerPoly_sub_intCast_le (k := m) hε₁ hC (fun n _ ↦ hT₁ n) (i : ℤ)
    have hwm : 0 < (p : ℝ) ^ ((m : ℝ) * ε₁) := Real.rpow_pos_of_pos hp0 _
    have hwm_neg : (p : ℝ) ^ (-(m : ℝ) * ε₁) = ((p : ℝ) ^ ((m : ℝ) * ε₁))⁻¹ := by
      rw [← Real.rpow_neg hp0.le]; congr 1; ring
    rw [Int.cast_natCast] at hshift
    rw [hwm_neg, inv_mul_le_iff₀ hwm, mul_comm] at hshift
    exact hshift
  calc ‖algebraMap ℚ_[p] R (m.factorial : ℚ_[p]) •
          mahlerPoly p (T₁ - (i : R) • _root_.ContinuousLinearMap.id R V) m‖
      ≤ ‖(m.factorial : ℚ_[p])‖ *
          ‖mahlerPoly p (T₁ - (i : R) • _root_.ContinuousLinearMap.id R V) m‖ := h1
    _ ≤ (p : ℝ) ^ (-(padicTruncVal p H m : ℤ)) * (C * (p : ℝ) ^ ((m : ℝ) * ε₁)) :=
        mul_le_mul hfac_norm hmp_norm (norm_nonneg _) (by positivity)
    _ = C * (p : ℝ) ^ (-(padicTruncVal p H m : ℤ)) * (p : ℝ) ^ ((m : ℝ) * ε₁) := by ring

omit [Algebra ℤ_[p] R] [NormedAlgebra ℚ_[p] R] [IsScalarTower ℤ_[p] ℚ_[p] R] in
private lemma norm_wordProd_le {T₁ U : V →L[R] V} {C ε₁ : ℝ} {H N : ℕ}
    (hC : 0 ≤ C) (hε₁ : 0 < ε₁)
    (hseq : ∀ i m : ℕ,
      ‖seqProd (fun j ↦ T₁ - (j : R) • _root_.ContinuousLinearMap.id R V) i m‖ ≤
        C * (p : ℝ) ^ (-(padicTruncVal p H m : ℤ)) * (p : ℝ) ^ ((m : ℝ) * ε₁))
    (hU : ‖U‖ ≤ ((p : ℝ)⁻¹) ^ N)
    (hα : C * (p : ℝ) ^ (2 * H) * ((p : ℝ)⁻¹) ^ N ≤ 1)
    (w : ℕ → Bool) (m i : ℕ) :
    ‖wordProd (fun j ↦ T₁ - (j : R) • _root_.ContinuousLinearMap.id R V) (fun _ ↦ U) i m w‖ ≤
      C * (p : ℝ) ^ (-(padicTruncVal p H m : ℤ)) * (p : ℝ) ^ ((m : ℝ) * ε₁) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  set α : ℝ := C * (p : ℝ) ^ (2 * H) * ((p : ℝ)⁻¹) ^ N
  have hα0 : 0 ≤ α := by positivity
  suffices hmain : ∀ m i : ℕ,
      ‖wordProd (fun j ↦ T₁ - (j : R) • _root_.ContinuousLinearMap.id R V) (fun _ ↦ U) i m w‖ ≤
        C * α ^ falseCount w i m *
          (p : ℝ) ^ (-(padicTruncVal p H m : ℤ)) * (p : ℝ) ^ ((m : ℝ) * ε₁) by
    refine (hmain m i).trans ?_
    have hpow1 : α ^ falseCount w i m ≤ 1 := pow_le_one₀ hα0 hα
    calc C * α ^ falseCount w i m *
          (p : ℝ) ^ (-(padicTruncVal p H m : ℤ)) * (p : ℝ) ^ ((m : ℝ) * ε₁)
        ≤ C * 1 * (p : ℝ) ^ (-(padicTruncVal p H m : ℤ)) * (p : ℝ) ^ ((m : ℝ) * ε₁) := by
          gcongr
      _ = _ := by rw [mul_one]
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i
    by_cases hfc : falseCount w i m = 0
    · rw [hfc, pow_zero, mul_one,
        wordProd_eq_seqProd _ _ i m w (eq_true_of_falseCount_eq_zero w i m hfc)]
      exact hseq i m
    · obtain ⟨k, hkm, hwk, hlt⟩ := exists_first_false_of_falseCount_ne_zero w i m hfc
      set m₂ := m - k - 1
      have hm_eq : m = (k + 1) + m₂ := by omega
      have hm₂_lt : m₂ < m := by omega
      have hsplit : wordProd (fun j ↦ T₁ - (j : R) • _root_.ContinuousLinearMap.id R V)
          (fun _ ↦ U) i m w =
          seqProd (fun j ↦ T₁ - (j : R) • _root_.ContinuousLinearMap.id R V) i k * U *
            wordProd (fun j ↦ T₁ - (j : R) • _root_.ContinuousLinearMap.id R V)
              (fun _ ↦ U) (i + (k + 1)) m₂ w := by
        rw [hm_eq, wordProd_add, wordProd_add, wordProd, wordProd, one_mul,
          ite_eq_right (by simp [hwk]), wordProd_eq_seqProd _ _ i k w hlt]
      have hfc_eq : falseCount w i m = falseCount w (i + (k + 1)) m₂ + 1 := by
        rw [hm_eq, falseCount_add, falseCount_add]
        have hfc1 : falseCount w i k = 0 :=
          Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by simp [hlt j (Finset.mem_range.mp hj)])
        have hfc2 : falseCount w (i + k) 1 = 1 := by
          rw [falseCount, Finset.sum_range_one, add_zero, hwk, ite_eq_left rfl]
        omega
      have hih := ih m₂ hm₂_lt (i + (k + 1))
      have hseq_ik := hseq i k
      have htrunc : (p : ℝ) ^ (-(padicTruncVal p H k : ℤ)) *
          (p : ℝ) ^ (-(padicTruncVal p H m₂ : ℤ)) ≤
          (p : ℝ) ^ (-(padicTruncVal p H m : ℤ)) * (p : ℝ) ^ (2 * H) := by
        rw [← zpow_add₀ hp0.ne', ← zpow_natCast (p : ℝ) (2 * H), ← zpow_add₀ hp0.ne']
        refine zpow_le_zpow_right₀ hp1 ?_
        have hle := padicTruncVal_add_one_add_le p H k m₂
        rw [← hm_eq] at hle
        omega
      have hrpow : (p : ℝ) ^ ((k : ℝ) * ε₁) * (p : ℝ) ^ ((m₂ : ℝ) * ε₁) ≤
          (p : ℝ) ^ ((m : ℝ) * ε₁) := by
        rw [← Real.rpow_add hp0, ← add_mul]
        refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
        have hkm₂ : (k : ℝ) + (m₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k + m₂ ≤ m)
        exact mul_le_mul_of_nonneg_right hkm₂ hε₁.le
      calc ‖wordProd (fun j ↦ T₁ - (j : R) • _root_.ContinuousLinearMap.id R V)
             (fun _ ↦ U) i m w‖
          ≤ ‖seqProd (fun j ↦ T₁ - (j : R) • _root_.ContinuousLinearMap.id R V) i k‖ * ‖U‖ *
             ‖wordProd (fun j ↦ T₁ - (j : R) • _root_.ContinuousLinearMap.id R V)
               (fun _ ↦ U) (i + (k + 1)) m₂ w‖ := by
            rw [hsplit]
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
              (norm_nonneg _))
        _ ≤ (C * (p : ℝ) ^ (-(padicTruncVal p H k : ℤ)) * (p : ℝ) ^ ((k : ℝ) * ε₁)) *
             ((p : ℝ)⁻¹) ^ N *
             (C * α ^ falseCount w (i + (k + 1)) m₂ *
               (p : ℝ) ^ (-(padicTruncVal p H m₂ : ℤ)) * (p : ℝ) ^ ((m₂ : ℝ) * ε₁)) :=
            mul_le_mul (mul_le_mul hseq_ik hU (norm_nonneg _) (by positivity))
              hih (norm_nonneg _) (by positivity)
        _ = C * (α * α ^ falseCount w (i + (k + 1)) m₂) *
             ((p : ℝ) ^ (-(padicTruncVal p H k : ℤ)) *
               (p : ℝ) ^ (-(padicTruncVal p H m₂ : ℤ))) *
             ((p : ℝ) ^ ((k : ℝ) * ε₁) * (p : ℝ) ^ ((m₂ : ℝ) * ε₁)) *
             ((p : ℝ) ^ (2 * H))⁻¹ := by
            have hp2H : (p : ℝ) ^ (2 * H) ≠ 0 := pow_ne_zero _ hp0.ne'
            simp only [α]
            field_simp
        _ ≤ C * (α * α ^ falseCount w (i + (k + 1)) m₂) *
             ((p : ℝ) ^ (-(padicTruncVal p H m : ℤ)) * (p : ℝ) ^ (2 * H)) *
             (p : ℝ) ^ ((m : ℝ) * ε₁) * ((p : ℝ) ^ (2 * H))⁻¹ := by
            gcongr
        _ = C * α ^ falseCount w i m *
             (p : ℝ) ^ (-(padicTruncVal p H m : ℤ)) * (p : ℝ) ^ ((m : ℝ) * ε₁) := by
            have hp2H : (p : ℝ) ^ (2 * H) ≠ 0 := pow_ne_zero _ hp0.ne'
            rw [hfc_eq, pow_succ']
            field_simp

/-- **Perturbation stability (`\label{prop:perturbation-eps-analytic}`)**: if `T₁ : V →L[R] V`
extends to a locally analytic action and `0 < ε`, there exists `N ≥ 1` depending only on `T₁` and
`ε` such that `T₁ + (p : R) ^ N • T₂` extends to an `ε`-analytic action for every `T₂ : V →L[R] V`
with `‖T₂‖ ≤ 1`. -/
theorem HasLocallyAnalyticAction.hasEpsAnalyticAction_add_pow_p_smul
    [IsBoundedSMul ℤ_[p] R] [IsUltrametricDist R] [CompleteSpace R] [CompleteSpace V]
    {T₁ : V →L[R] V} (hT₁ : HasLocallyAnalyticAction p T₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ T₂ : V →L[R] V, ‖T₂‖ ≤ 1 →
      HasEpsAnalyticAction p ε (T₁ + (p : R) ^ N • T₂) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hpinv0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp0.le
  have hpinv1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨C₀, hC₀⟩ := (hasLocallyAnalyticAction_iff T₁).mp hT₁ (ε / 4) hε4
  set C : ℝ := max C₀ 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC : ∀ n : ℕ, (p : ℝ) ^ (-(n : ℝ) * (ε / 4)) * ‖mahlerPoly p T₁ n‖ ≤ C :=
    fun n ↦ (hC₀ n).trans (le_max_left _ _)
  obtain ⟨H, hH⟩ := exists_pow_lt_of_lt_one hε4 hpinv1
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one
    (div_pos one_pos (mul_pos hCpos (pow_pos hp0 (2 * H)))) hpinv1
  refine ⟨N₀ + 1, Nat.le_add_left 1 N₀, fun T₂ hT₂ ↦ ?_⟩
  rw [hasEpsAnalyticAction_iff hε.le]
  refine ⟨C, fun k ↦ ?_⟩
  set N : ℕ := N₀ + 1
  set U : V →L[R] V := (p : R) ^ N • T₂
  have hU : ‖U‖ ≤ ((p : ℝ)⁻¹) ^ N := by
    have hpR : (p : R) ^ N = algebraMap ℚ_[p] R ((p : ℚ_[p]) ^ N) := by
      rw [map_pow, map_natCast]
    calc ‖U‖ = ‖algebraMap ℚ_[p] R ((p : ℚ_[p]) ^ N) • T₂‖ := by rw [← hpR]
      _ ≤ ‖algebraMap ℚ_[p] R ((p : ℚ_[p]) ^ N)‖ * ‖T₂‖ := ringOpNorm_smul_le _ _
      _ = ((p : ℝ)⁻¹) ^ N * ‖T₂‖ := by
        rw [norm_algebraMap', _root_.Padic.norm_p_pow, zpow_neg, zpow_natCast, inv_pow]
      _ ≤ ((p : ℝ)⁻¹) ^ N * 1 := mul_le_mul_of_nonneg_left hT₂ (by positivity)
      _ = ((p : ℝ)⁻¹) ^ N := mul_one _
  have hα : C * (p : ℝ) ^ (2 * H) * ((p : ℝ)⁻¹) ^ N ≤ 1 := by
    have hpow_le : ((p : ℝ)⁻¹) ^ N ≤ ((p : ℝ)⁻¹) ^ N₀ :=
      pow_le_pow_of_le_one hpinv0 hpinv1.le (Nat.le_succ N₀)
    calc C * (p : ℝ) ^ (2 * H) * ((p : ℝ)⁻¹) ^ N
        ≤ C * (p : ℝ) ^ (2 * H) * ((p : ℝ)⁻¹) ^ N₀ := by gcongr
      _ ≤ C * (p : ℝ) ^ (2 * H) * (1 / (C * (p : ℝ) ^ (2 * H))) := by gcongr
      _ = 1 := by field_simp
  have hseq : ∀ i m : ℕ,
      ‖seqProd (fun j ↦ T₁ - (j : R) • _root_.ContinuousLinearMap.id R V) i m‖ ≤
        C * (p : ℝ) ^ (-(padicTruncVal p H m : ℤ)) * (p : ℝ) ^ ((m : ℝ) * (ε / 4)) :=
    norm_seqProd_le hCpos.le hε4.le hC H
  have haeval_eq : Polynomial.aeval (T₁ + U) (descPochhammer R k) =
      ∑ u : Fin k → Bool,
        wordProd (fun j ↦ T₁ - (j : R) • _root_.ContinuousLinearMap.id R V) (fun _ ↦ U) 0 k
          (fun n ↦ if h : n < k then u ⟨n, h⟩ else true) := by
    have h0 : Polynomial.aeval (T₁ + U) (descPochhammer R k) =
        Polynomial.aeval ((T₁ + U) - ((0 : ℕ) : R) • _root_.ContinuousLinearMap.id R V)
          (descPochhammer R k) := by
      simp
    rw [h0, ← seqProd_eq_aeval_descPochhammer]
    have hfun : (fun j : ℕ ↦ (T₁ + U) - (j : R) • _root_.ContinuousLinearMap.id R V) =
        fun j : ℕ ↦ (T₁ - (j : R) • _root_.ContinuousLinearMap.id R V) + U := by
      ext j v; simp [sub_add_eq_add_sub]
    rw [hfun, seqProd_add_eq_sum]
    simp only [Nat.sub_zero]
  have haeval_norm : ‖Polynomial.aeval (T₁ + U) (descPochhammer R k)‖ ≤
      C * (p : ℝ) ^ (-(padicTruncVal p H k : ℤ)) * (p : ℝ) ^ ((k : ℝ) * (ε / 4)) := by
    rw [haeval_eq]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun u _ ↦
      norm_wordProd_le hCpos.le hε4 hseq hU hα _ k 0
  have hfac_ne : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hdivH : ((k / p ^ H : ℕ) : ℝ) ≤ (k : ℝ) * (ε / 4) := by
    have h1 : ((k / p ^ H : ℕ) : ℝ) * (p : ℝ) ^ H ≤ (k : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self k (p ^ H)
    have h2 : ((k / p ^ H : ℕ) : ℝ) ≤ (k : ℝ) * ((p : ℝ)⁻¹) ^ H := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp0 H)]
      exact h1
    exact h2.trans (mul_le_mul_of_nonneg_left hH.le (Nat.cast_nonneg k))
  have hfac_inv : ‖algebraMap ℚ_[p] R ((k.factorial : ℚ_[p])⁻¹)‖ ≤
      (p : ℝ) ^ (padicTruncVal p H k : ℤ) * (p : ℝ) ^ ((k / p ^ H : ℕ) : ℝ) := by
    rw [norm_algebraMap', norm_inv, _root_.Padic.norm_eq_zpow_neg_valuation hfac_ne,
      _root_.Padic.valuation_natCast, zpow_neg, inv_inv]
    calc (p : ℝ) ^ (multiplicity p k.factorial : ℤ)
        ≤ (p : ℝ) ^ ((padicTruncVal p H k : ℤ) + ((k / p ^ H : ℕ) : ℤ)) := by
          refine zpow_le_zpow_right₀ hp1.le ?_
          exact_mod_cast multiplicity_factorial_le_padicTruncVal_add p H k
      _ = (p : ℝ) ^ (padicTruncVal p H k : ℤ) * (p : ℝ) ^ ((k / p ^ H : ℕ) : ℝ) := by
          rw [zpow_add₀ hp0.ne', zpow_natCast (p : ℝ) (k / p ^ H), ← Real.rpow_natCast]
  have hfac_inv' : ‖algebraMap ℚ_[p] R ((k.factorial : ℚ_[p])⁻¹)‖ ≤
      (p : ℝ) ^ (padicTruncVal p H k : ℤ) * (p : ℝ) ^ ((k : ℝ) * (ε / 4)) :=
    hfac_inv.trans (by gcongr; exact hp1.le)
  rw [mahlerPoly_def]
  calc (p : ℝ) ^ (-(k : ℝ) * ε) *
        ‖algebraMap ℚ_[p] R ((k.factorial : ℚ_[p])⁻¹) •
          Polynomial.aeval (T₁ + U) (descPochhammer R k)‖
      ≤ (p : ℝ) ^ (-(k : ℝ) * ε) *
        (‖algebraMap ℚ_[p] R ((k.factorial : ℚ_[p])⁻¹)‖ *
          ‖Polynomial.aeval (T₁ + U) (descPochhammer R k)‖) := by
        gcongr
        exact ringOpNorm_smul_le _ _
    _ ≤ (p : ℝ) ^ (-(k : ℝ) * ε) *
        (((p : ℝ) ^ (padicTruncVal p H k : ℤ) * (p : ℝ) ^ ((k : ℝ) * (ε / 4))) *
          (C * (p : ℝ) ^ (-(padicTruncVal p H k : ℤ)) * (p : ℝ) ^ ((k : ℝ) * (ε / 4)))) := by
        gcongr
    _ = C * ((p : ℝ) ^ (-(k : ℝ) * ε) * (p : ℝ) ^ ((k : ℝ) * (ε / 4)) *
          (p : ℝ) ^ ((k : ℝ) * (ε / 4))) *
          ((p : ℝ) ^ (padicTruncVal p H k : ℤ) * (p : ℝ) ^ (-(padicTruncVal p H k : ℤ))) := by
        ring
    _ = C * (p : ℝ) ^ (-(k : ℝ) * (ε / 2)) * 1 := by
        rw [← zpow_add₀ hp0.ne', add_neg_cancel, zpow_zero, ← Real.rpow_add hp0,
          ← Real.rpow_add hp0]
        congr 3
        ring
    _ ≤ C * 1 * 1 := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by nlinarith)
    _ = C := by ring

end PaperLib.ContinuousLinearMap

end Perturbation

/-! ### Section 4: Nontrivial positive and negative witnesses on `ℚ_[p]` -/

section OperatorWitnesses

open scoped TauCeti.RingOpNorm
open ContinuousLinearMap

namespace PaperLib.ContinuousLinearMap

variable (p : ℕ) [hp : Fact p.Prime]

/-- Positive witness: `ContinuousLinearMap.id ℚ_[p] ℚ_[p]` extends to a continuous action. -/
theorem hasContinuousAction_id_padic :
    HasContinuousAction p (_root_.ContinuousLinearMap.id ℚ_[p] ℚ_[p]) := by
  rw [hasContinuousAction_iff]
  refine ⟨1, fun k ↦ ?_⟩
  match k with
  | 0 => simp [mahlerPoly_zero]
  | 1 => simp [mahlerPoly_one]
  | k + 2 =>
    have h1 : Polynomial.aeval (_root_.ContinuousLinearMap.id ℚ_[p] ℚ_[p])
        (descPochhammer ℚ_[p] (k + 2)) = 0 := by
      induction k with
      | zero => simp [descPochhammer_succ_right, one_def]
      | succ k ih => rw [descPochhammer_succ_right, map_mul, ih, zero_mul]
    rw [mahlerPoly_def, h1, smul_zero, norm_zero]
    exact zero_le_one

theorem hasEpsAnalyticAction_id_padic {ε : ℝ} (hε : 0 ≤ ε) :
    HasEpsAnalyticAction p ε (_root_.ContinuousLinearMap.id ℚ_[p] ℚ_[p]) :=
  (hasContinuousAction_id_padic p).hasEpsAnalyticAction hε

theorem hasLocallyAnalyticAction_id_padic :
    HasLocallyAnalyticAction p (_root_.ContinuousLinearMap.id ℚ_[p] ℚ_[p]) :=
  (hasContinuousAction_id_padic p).hasLocallyAnalyticAction

private lemma norm_mahlerPoly_inv_p_smul_ge (k : ℕ) :
    (p : ℝ) ^ k ≤
      ‖mahlerPoly p (((p : ℚ_[p])⁻¹) • _root_.ContinuousLinearMap.id ℚ_[p] ℚ_[p]) k‖ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hnat (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
    simpa [_root_.PadicInt.norm_def] using _root_.PadicInt.norm_le_one (n : ℤ_[p])
  have haeval (P : Polynomial ℚ_[p]) :
      Polynomial.aeval (((p : ℚ_[p])⁻¹) • _root_.ContinuousLinearMap.id ℚ_[p] ℚ_[p]) P =
        (P.eval (p : ℚ_[p])⁻¹) • _root_.ContinuousLinearMap.id ℚ_[p] ℚ_[p] := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      rw [map_add, hP, hQ, Polynomial.eval_add]
      ext
      simp
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
        Algebra.algebraMap_eq_smul_one, one_def]
      rw [smul_pow, ← one_def, one_pow, smul_mul_assoc, one_mul, smul_smul, one_def]
  have hnorm_smul (c : ℚ_[p]) : ‖c • _root_.ContinuousLinearMap.id ℚ_[p] ℚ_[p]‖ = ‖c‖ :=
    le_antisymm (by simpa using ringOpNorm_smul_le c (_root_.ContinuousLinearMap.id ℚ_[p] ℚ_[p]))
      (by
        have h := _root_.ContinuousLinearMap.le_ringOpNorm
          (c • _root_.ContinuousLinearMap.id ℚ_[p] ℚ_[p]) (1 : ℚ_[p])
        simpa using h)
  rw [mahlerPoly_def, Algebra.algebraMap_self, RingHom.id_apply, haeval, smul_smul, hnorm_smul,
    norm_mul, norm_inv]
  have hpoch (m : ℕ) : ‖(descPochhammer ℚ_[p] m).eval (p : ℚ_[p])⁻¹‖ = (p : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_eval, norm_mul, ih, pow_succ]
      congr 1
      have hne : ‖(p : ℚ_[p])⁻¹‖ ≠ ‖-(m : ℚ_[p])‖ := by
        rw [norm_inv, _root_.Padic.norm_p, inv_inv, norm_neg]
        exact ne_of_gt ((hnat m).trans_lt hp1)
      have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
      rw [← sub_eq_add_neg, norm_inv, _root_.Padic.norm_p, inv_inv, norm_neg] at hmax
      rw [hmax, max_eq_left ((hnat m).trans hp1.le)]
  have hfac : 1 ≤ ‖(k.factorial : ℚ_[p])‖⁻¹ :=
    (one_le_inv₀ (norm_pos_iff.mpr (by exact_mod_cast k.factorial_ne_zero))).mpr (hnat k.factorial)
  rw [hpoch k]
  exact le_mul_of_one_le_left (by positivity) hfac

/-- Negative witness: `p⁻¹ • id` on `ℚ_[p]` does not extend to a locally analytic action. -/
theorem not_hasLocallyAnalyticAction_inv_p_smul_padic :
    ¬ HasLocallyAnalyticAction p
        (((p : ℚ_[p])⁻¹) • _root_.ContinuousLinearMap.id ℚ_[p] ℚ_[p]) := by
  rw [hasLocallyAnalyticAction_iff]; push Not
  refine ⟨1 / 2, by norm_num, fun C ↦ ?_⟩
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt
    (Real.one_lt_rpow hp1 (by norm_num : (0 : ℝ) < 1 / 2))).eventually_gt_atTop C |>.exists
  refine ⟨k, hk.trans_le ?_⟩
  calc ((p : ℝ) ^ (1 / 2 : ℝ)) ^ k
      = (p : ℝ) ^ (-(k : ℝ) * (1 / 2 : ℝ)) * (p : ℝ) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_natCast (p : ℝ) k,
          ← Real.rpow_add hp0]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_mahlerPoly_inv_p_smul_ge p k)
        (Real.rpow_pos_of_pos hp0 _).le

/-- Negative witness: `p⁻¹ • id` on `ℚ_[p]` does not extend to a continuous action. -/
theorem not_hasContinuousAction_inv_p_smul_padic :
    ¬ HasContinuousAction p
        (((p : ℚ_[p])⁻¹) • _root_.ContinuousLinearMap.id ℚ_[p] ℚ_[p]) :=
  fun h ↦ not_hasLocallyAnalyticAction_inv_p_smul_padic p h.hasLocallyAnalyticAction

end PaperLib.ContinuousLinearMap

end OperatorWitnesses
